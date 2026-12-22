module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.ZMod.Basic

/-!
# Admissible Squarefree Tuples, Local Modulo-$p^2$ Density, and Subset Möbius Inversion

This module develops foundational combinatorial and arithmetic tools for squarefree tuple
parametrizations and subset-lattice sieves:
* **Admissible squarefree tuples and multiplicative fiber counting**: pairwise coprime squarefree
  tuples (`Nat.IsAdmissibleSquarefreeTuple`), squarefree products of pairwise coprime families
  (`squarefree_prod_of_pairwise_coprime`), the squarefree-supported multiplicative fiber-counting
  arithmetic function (`Nat.tupleCountArith`, `Nat.tupleCountArithHom`), the canonical prime-factor
  assignment bijection (`Nat.admissibleTupleFiberEquiv`), and exact fiber cardinality
  (`Nat.card_admissibleTupleFiber`);
* **Local modulo-$p^2$ squarefree sieve densities**: residue-class images of finite integer shift
  sets modulo $p^2$ (`Int.modSqImage`, `Int.modSqCount`), modulo-$p^2$ squarefree admissibility
  (`Int.IsSquarefreeAdmissibleModSq`), and positivity of the local squarefree sieve density
  `Int.localSquarefreeDensity`;
* **Upward subset Möbius inversion and inclusion–exclusion**: `Finset.supersetSum`, alternating
  interval identities on finite subset lattices, upward subset Möbius inversion in additive groups
  and rings (`Finset.eq_sum_zsmul_supersetSum`, `Finset.eq_sum_supersetSum`), and main-term
  isolation via `Finset.inclusionExclusionCoeff` (`Finset.sum_filter_eq_supersetSum_empty_add`).

## Main declarations

- `Nat.IsAdmissibleSquarefreeTuple`, `Nat.squarefree_prod_of_pairwise_coprime`,
  `Nat.tupleCountArith`, `Nat.tupleCountArithHom`,
  `Nat.isMultiplicative_tupleCountArithHom`, `Nat.admissibleTupleFiberEquiv`,
  `Nat.card_admissibleTupleFiber`: admissible squarefree tuples, pairwise-coprime squarefree
  products, multiplicative fiber-counting arithmetic function, canonical prime-assignment
  equivalence, and exact fiber cardinality
- `Int.modSqImage`, `Int.modSqCount`, `Int.IsSquarefreeAdmissibleModSq`,
  `Int.localSquarefreeDensity`, `Int.localSquarefreeDensity_pos`: modulo-$p^2$ shift-set occupancy
  and local squarefree sieve density
- `Finset.supersetSum`, `Finset.eq_sum_zsmul_supersetSum`, `Finset.eq_sum_supersetSum`,
  `Finset.inclusionExclusionCoeff`, `Finset.sum_filter_eq_sum_supersetSum`,
  `Finset.sum_filter_eq_supersetSum_empty_add`: upward subset Möbius inversion and main-term
  extraction

## References

* Quan-Hui Yang, Lilu Zhao, *Products of Two Integers Avoiding Perfect Powers*, arXiv:2608.11921
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Admissible Squarefree Tuples and Multiplicative Fiber Counting -/

namespace Nat

section AdmissibleSquarefreeTuple

variable {ι : Type*} {P : ι → ℕ → Prop} {v : ι → ℕ}

/-- A family $v : \iota \to \mathbb{N}$ is an *admissible squarefree tuple* for
$P : \iota \to \mathbb{N} \to \mathrm{Prop}$ if every $v(i)$ is squarefree, distinct coordinates
are coprime, and every prime $p \mid v(i)$ satisfies $P(i, p)$. -/
def IsAdmissibleSquarefreeTuple (P : ι → ℕ → Prop) (v : ι → ℕ) : Prop :=
  (∀ i, Squarefree (v i)) ∧ Pairwise (fun i j ↦ (v i).Coprime (v j)) ∧
    (∀ i p, p.Prime → p ∣ v i → P i p)

/-- Unfolding characterization of `Nat.IsAdmissibleSquarefreeTuple`. -/
@[simp, grind =]
theorem isAdmissibleSquarefreeTuple_iff :
    IsAdmissibleSquarefreeTuple P v ↔
      (∀ i, Squarefree (v i)) ∧ Pairwise (fun i j ↦ (v i).Coprime (v j)) ∧
        (∀ i p, p.Prime → p ∣ v i → P i p) := Iff.rfl

/-- Every coordinate of an admissible squarefree tuple is squarefree. -/
theorem IsAdmissibleSquarefreeTuple.squarefree (hv : IsAdmissibleSquarefreeTuple P v) (i : ι) :
    Squarefree (v i) := hv.1 i

/-- Distinct coordinates of an admissible squarefree tuple are coprime. -/
theorem IsAdmissibleSquarefreeTuple.coprime (hv : IsAdmissibleSquarefreeTuple P v) {i j : ι}
    (hij : i ≠ j) : (v i).Coprime (v j) := hv.2.1 hij

/-- Every prime divisor $p \mid v(i)$ of an admissible squarefree tuple satisfies $P(i, p)$. -/
theorem IsAdmissibleSquarefreeTuple.prime_dvd_imp (hv : IsAdmissibleSquarefreeTuple P v) {i : ι}
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ v i) : P i p := hv.2.2 i p hp hdvd

/-- Every coordinate of an admissible squarefree tuple is nonzero. -/
theorem IsAdmissibleSquarefreeTuple.ne_zero (hv : IsAdmissibleSquarefreeTuple P v) (i : ι) :
    v i ≠ 0 := (hv.squarefree i).ne_zero

/-- Monotonicity of `Nat.IsAdmissibleSquarefreeTuple` in the prime-eligibility relation $P$. -/
theorem IsAdmissibleSquarefreeTuple.mono {Q : ι → ℕ → Prop} (hv : IsAdmissibleSquarefreeTuple P v)
    (hPQ : ∀ i p, p.Prime → P i p → Q i p) : IsAdmissibleSquarefreeTuple Q v :=
  ⟨hv.1, hv.2.1, fun i p hp hdvd ↦ hPQ i p hp (hv.2.2 i p hp hdvd)⟩

/-- Reindexing an admissible squarefree tuple along $e : \iota' \simeq \iota$ preserves
admissibility. -/
theorem IsAdmissibleSquarefreeTuple.comp_equiv {ι' : Type*} (hv : IsAdmissibleSquarefreeTuple P v)
    (e : ι' ≃ ι) : IsAdmissibleSquarefreeTuple (fun i' ↦ P (e i')) (v ∘ e) :=
  ⟨fun i' ↦ hv.1 (e i'), fun _ _ hij ↦ hv.2.1 (e.injective.ne hij),
    fun i' p hp hdvd ↦ hv.2.2 (e i') p hp hdvd⟩

/-- Equivalence of `Nat.IsAdmissibleSquarefreeTuple` under reindexing along a bijection
$e : \iota' \simeq \iota$. -/
theorem isAdmissibleSquarefreeTuple_comp_equiv {ι' : Type*} (e : ι' ≃ ι) :
    IsAdmissibleSquarefreeTuple (fun i' ↦ P (e i')) (v ∘ e) ↔ IsAdmissibleSquarefreeTuple P v :=
  ⟨fun h ↦ ⟨fun i ↦ by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h.1 (e.symm i),
    fun _ _ hij ↦ by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        h.2.1 (e.symm.injective.ne hij),
    fun i p hp hdvd ↦ by
      simpa only [Equiv.apply_symm_apply] using h.2.2 (e.symm i) p hp
        (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hdvd)⟩,
    fun h ↦ h.comp_equiv e⟩

/-- Concrete positive witness on `Fin 2`: `![3, 2]` is admissible for the prime-eligibility
relation assigning $3$ to coordinate $0$ and $2$ to coordinate $1$. -/
theorem isAdmissibleSquarefreeTuple_fin2_three_two :
    IsAdmissibleSquarefreeTuple (fun i p ↦ if i = 0 then p = 3 else p = 2)
      (![3, 2] : Fin 2 → ℕ) := by
  rw [isAdmissibleSquarefreeTuple_iff]
  refine ⟨fun i ↦ ?_,
    fun i₁ i₂ hi ↦ by fin_cases i₁ <;> fin_cases i₂ <;> first | exact absurd rfl hi | decide,
    fun i p hp hdvd ↦ ?_⟩
  · fin_cases i
    · exact Nat.prime_three.squarefree
    · exact Nat.prime_two.squarefree
  · fin_cases i
    · exact ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp hdvd).symm
    · exact ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hdvd).symm

/-- Non-vacuity witness on a finite nontrivial index type $\iota$. -/
theorem exists_isAdmissibleSquarefreeTuple :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nontrivial ι) (P : ι → ℕ → Prop) (v : ι → ℕ),
      IsAdmissibleSquarefreeTuple P v :=
  ⟨Fin 2, inferInstance, inferInstance, fun i p ↦ if i = 0 then p = 3 else p = 2,
    ![3, 2], isAdmissibleSquarefreeTuple_fin2_three_two⟩

/-- Negative witness: on any nonempty index type $\iota$, the zero tuple $0 : \iota \to \mathbb{N}$
is not admissible. -/
theorem not_isAdmissibleSquarefreeTuple_zero [Nonempty ι] :
    ¬ IsAdmissibleSquarefreeTuple P 0 := fun hv ↦
  let ⟨i⟩ := ‹Nonempty ι›; not_squarefree_zero (hv.squarefree i)

/-- On any nonempty index type $\iota$, there exists a tuple $v : \iota \to \mathbb{N}$ that is not
admissible. -/
theorem exists_not_isAdmissibleSquarefreeTuple [Nonempty ι] :
    ∃ v : ι → ℕ, ¬ IsAdmissibleSquarefreeTuple P v := ⟨0, not_isAdmissibleSquarefreeTuple_zero⟩

end AdmissibleSquarefreeTuple

section TupleCountArith

/-- If $f : \alpha \to \mathbb{N}$ takes pairwise coprime squarefree values on a finite set $s$,
then $\prod_{a \in s} f(a)$ is squarefree. -/
theorem squarefree_prod_of_pairwise_coprime {α : Type*} {s : Finset α} {f : α → ℕ}
    (hsq : ∀ a ∈ s, Squarefree (f a))
    (hcop : (s : Set α).Pairwise (fun a b ↦ (f a).Coprime (f b))) :
    Squarefree (∏ a ∈ s, f a) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun _ ha _ hb hab ↦ coprime_iff_isRelPrime.mp (hcop ha hb hab)) hsq

private lemma squarefree_prod_primes {α : Type*} {s : Finset α} {f : α → ℕ}
    (hp : ∀ a ∈ s, (f a).Prime) (hinj : Set.InjOn f s) : Squarefree (∏ a ∈ s, f a) :=
  squarefree_prod_of_pairwise_coprime (fun a ha ↦ (hp a ha).squarefree) fun _ ha _ hb hab ↦
    (Nat.coprime_primes (hp _ ha) (hp _ hb)).mpr (hinj.ne ha hb hab)

private lemma exists_eq_of_prime_dvd_prod_primes {α : Type*} {s : Finset α} {f : α → ℕ}
    (hf : ∀ a ∈ s, (f a).Prime) {p : ℕ} (hp : p.Prime) (hdvd : p ∣ ∏ a ∈ s, f a) :
    ∃ a ∈ s, p = f a := by
  obtain ⟨a, ha, hpa⟩ := (hp.prime.dvd_finsetProd_iff f).mp hdvd
  exact ⟨a, ha, (((hf a ha).dvd_iff_eq hp.ne_one).mp hpa).symm⟩

/-- The coordinate product of an admissible squarefree tuple on a finite index type is
squarefree. -/
theorem IsAdmissibleSquarefreeTuple.squarefree_prod {ι : Type*} [Fintype ι]
    {P : ι → ℕ → Prop} {v : ι → ℕ} (hv : IsAdmissibleSquarefreeTuple P v) :
    Squarefree (∏ i, v i) :=
  squarefree_prod_of_pairwise_coprime (fun i _ ↦ hv.squarefree i) fun _ _ _ _ hij ↦ hv.coprime hij

/-- The coordinate product of an admissible squarefree tuple on a finite index type is positive. -/
theorem IsAdmissibleSquarefreeTuple.prod_pos {ι : Type*} [Fintype ι]
    {P : ι → ℕ → Prop} {v : ι → ℕ} (hv : IsAdmissibleSquarefreeTuple P v) : 0 < ∏ i, v i :=
  Finset.prod_pos fun i _ ↦ Nat.pos_of_ne_zero (hv.ne_zero i)

variable {ι : Type*} [Fintype ι] (P : ι → ℕ → Prop) [∀ i p, Decidable (P i p)]

/-- Squarefree-supported tuple-counting arithmetic function $\tau_P(m)$, equal to
$\prod_{p \in m.\mathrm{primeFactors}} \#\{i \in \iota : P(i, p)\}$ if $m$ is squarefree and $0$
otherwise. -/
def tupleCountArith (m : ℕ) : ℕ :=
  if Squarefree m then ∏ p ∈ m.primeFactors, (Finset.univ.filter (fun i ↦ P i p)).card else 0

/-- Explicit definition of `Nat.tupleCountArith`. -/
theorem tupleCountArith_def (m : ℕ) :
    tupleCountArith P m =
      if Squarefree m then ∏ p ∈ m.primeFactors, (Finset.univ.filter (fun i ↦ P i p)).card
      else 0 := rfl

/-- Evaluation of `Nat.tupleCountArith` on a squarefree natural number $m$. -/
theorem tupleCountArith_of_squarefree {m : ℕ} (hm : Squarefree m) :
    tupleCountArith P m = ∏ p ∈ m.primeFactors, (Finset.univ.filter (fun i ↦ P i p)).card := by
  simp [tupleCountArith_def, hm]

/-- Evaluation of `Nat.tupleCountArith` when $m$ is not squarefree. -/
theorem tupleCountArith_of_not_squarefree {m : ℕ} (hm : ¬ Squarefree m) :
    tupleCountArith P m = 0 := by simp [tupleCountArith_def, hm]

/-- At $m = 0$, `Nat.tupleCountArith` vanishes. -/
@[simp, grind =]
theorem tupleCountArith_zero : tupleCountArith P 0 = 0 :=
  tupleCountArith_of_not_squarefree P not_squarefree_zero

/-- At $m = 1$, `Nat.tupleCountArith` evaluates to $1$. -/
@[simp, grind =]
theorem tupleCountArith_one : tupleCountArith P 1 = 1 := by
  rw [tupleCountArith_of_squarefree P squarefree_one, Nat.primeFactors_one, Finset.prod_empty]

/-- `Nat.tupleCountArith P` is multiplicative on coprime arguments. -/
theorem tupleCountArith_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    tupleCountArith P (a * b) = tupleCountArith P a * tupleCountArith P b := by
  by_cases ha : Squarefree a
  · by_cases hb : Squarefree b
    · rw [tupleCountArith_of_squarefree P ((Nat.squarefree_mul hab).mpr ⟨ha, hb⟩),
        tupleCountArith_of_squarefree P ha, tupleCountArith_of_squarefree P hb,
        hab.primeFactors_mul, Finset.prod_union hab.disjoint_primeFactors]
    · rw [tupleCountArith_of_not_squarefree P fun h ↦ hb ((Nat.squarefree_mul hab).mp h).2,
        tupleCountArith_of_not_squarefree P hb, mul_zero]
  · rw [tupleCountArith_of_not_squarefree P fun h ↦ ha ((Nat.squarefree_mul hab).mp h).1,
      tupleCountArith_of_not_squarefree P ha, zero_mul]

/-- Bundled `ArithmeticFunction ℕ` attached to `Nat.tupleCountArith P`. -/
def tupleCountArithHom : ArithmeticFunction ℕ := ⟨tupleCountArith P, tupleCountArith_zero P⟩

/-- Explicit definition of `Nat.tupleCountArithHom`. -/
theorem tupleCountArithHom_def :
    tupleCountArithHom P = ⟨tupleCountArith P, tupleCountArith_zero P⟩ := rfl

/-- Coercion evaluation of `Nat.tupleCountArithHom`. -/
@[simp, grind =]
theorem tupleCountArithHom_apply (m : ℕ) :
    tupleCountArithHom P m = tupleCountArith P m := rfl

/-- The bundled arithmetic function `Nat.tupleCountArithHom P` is multiplicative. -/
theorem isMultiplicative_tupleCountArithHom : (tupleCountArithHom P).IsMultiplicative :=
  ⟨tupleCountArith_one P, fun hab ↦ tupleCountArith_mul_of_coprime P hab⟩

end TupleCountArith

section AdmissibleTupleFiberEquiv

variable {ι : Type*} {P : ι → ℕ → Prop}

/-- Every prime factor $p \in m.\mathrm{primeFactors}$ of the product $m = \prod_{i \in \iota} v(i)$
of an admissible squarefree tuple divides $v(i)$ for a unique coordinate $i \in \iota$. -/
theorem existsUnique_dvd_of_isAdmissibleSquarefreeTuple [Fintype ι] {v : ι → ℕ} {m : ℕ}
    (hv : IsAdmissibleSquarefreeTuple P v) (hprod : ∏ i, v i = m) {p : ℕ}
    (hp : p ∈ m.primeFactors) : ∃! i : ι, p ∣ v i := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨i, _, hi⟩ := (hp_prime.prime.dvd_finsetProd_iff v).mp
    (hprod ▸ Nat.dvd_of_mem_primeFactors hp)
  exact ⟨i, hi, fun j hj ↦ by_contra fun hji ↦
    hp_prime.not_dvd_one ((hv.coprime hji).gcd_eq_one ▸ Nat.dvd_gcd hj hi)⟩

/-- Forward prime-assignment map $\Phi_m$ sending each $p \in m.\mathrm{primeFactors}$ to the unique
index $i \in \iota$ such that $p \mid v(i)$. -/
noncomputable def admissibleTupleToPrimeAssign [Fintype ι] {v : ι → ℕ} {m : ℕ}
    (hv : IsAdmissibleSquarefreeTuple P v) (hprod : ∏ i, v i = m)
    (p : m.primeFactors) : {i : ι // P i p.val} :=
  let huniq := (existsUnique_dvd_of_isAdmissibleSquarefreeTuple hv hprod p.property).exists
  ⟨huniq.choose, hv.prime_dvd_imp (Nat.prime_of_mem_primeFactors p.property) huniq.choose_spec⟩

/-- Explicit definition of `Nat.admissibleTupleToPrimeAssign`. -/
theorem admissibleTupleToPrimeAssign_def [Fintype ι] {v : ι → ℕ} {m : ℕ}
    (hv : IsAdmissibleSquarefreeTuple P v) (hprod : ∏ i, v i = m)
    (p : m.primeFactors) :
    admissibleTupleToPrimeAssign hv hprod p =
      let huniq := (existsUnique_dvd_of_isAdmissibleSquarefreeTuple hv hprod p.property).exists
      ⟨huniq.choose,
        hv.prime_dvd_imp (Nat.prime_of_mem_primeFactors p.property) huniq.choose_spec⟩ := by
  rfl

/-- Characterization of the underlying index assigned by `Nat.admissibleTupleToPrimeAssign` via
divisibility $p \mid v(i)$. -/
@[simp]
theorem admissibleTupleToPrimeAssign_val_eq_iff [Fintype ι] {v : ι → ℕ} {m : ℕ}
    (hv : IsAdmissibleSquarefreeTuple P v) (hprod : ∏ i, v i = m)
    (p : m.primeFactors) (i : ι) :
    (admissibleTupleToPrimeAssign hv hprod p).val = i ↔ p.val ∣ v i :=
  let hspec : p.val ∣ v (admissibleTupleToPrimeAssign hv hprod p).val :=
    (existsUnique_dvd_of_isAdmissibleSquarefreeTuple hv hprod p.property).exists.choose_spec
  ⟨fun h ↦ h ▸ hspec,
    fun hdvd ↦
      (existsUnique_dvd_of_isAdmissibleSquarefreeTuple hv hprod p.property).unique hspec hdvd⟩

/-- Backward tuple-reconstruction map $\Psi_m(\sigma)$ assigning to $i \in \iota$ the product of all
$p \in m.\mathrm{primeFactors}$ with $\sigma(p) = i$. -/
def primeAssignToTuple [DecidableEq ι] {m : ℕ}
    (idx : ∀ p : m.primeFactors, {i : ι // P i p.val}) (i : ι) : ℕ :=
  ∏ p ∈ Finset.univ.filter (fun p : m.primeFactors ↦ (idx p).val = i), p.val

/-- Explicit definition of `Nat.primeAssignToTuple`. -/
theorem primeAssignToTuple_def [DecidableEq ι] {m : ℕ}
    (idx : ∀ p : m.primeFactors, {i : ι // P i p.val}) (i : ι) :
    primeAssignToTuple idx i =
      ∏ p ∈ Finset.univ.filter (fun p : m.primeFactors ↦ (idx p).val = i), p.val := rfl

/-- Prime divisibility into `Nat.primeAssignToTuple idx i` is equivalent to `(idx p).1 = i`. -/
@[simp]
theorem dvd_primeAssignToTuple_iff [DecidableEq ι] {m : ℕ}
    (idx : ∀ p : m.primeFactors, {i : ι // P i p.val}) (p : m.primeFactors) (i : ι) :
    p.val ∣ primeAssignToTuple idx i ↔ (idx p).val = i := by
  refine ⟨fun hdvd ↦ ?_, fun hi ↦ Finset.dvd_prod_of_mem (fun q : m.primeFactors ↦ q.val)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hi⟩)⟩
  obtain ⟨q, hq, hpq⟩ := exists_eq_of_prime_dvd_prod_primes
    (fun q _ ↦ Nat.prime_of_mem_primeFactors q.property)
      (Nat.prime_of_mem_primeFactors p.property) hdvd
  exact Subtype.ext hpq ▸ (Finset.mem_filter.mp hq).2

variable (P) in
/-- Canonical fiber bijection for squarefree $m$ between $P$-admissible squarefree tuples with
product $m$ and prime-factor assignments $\prod_{p \in m.\mathrm{primeFactors}} \{i \in \iota :
P(i, p)\}$. -/
noncomputable def admissibleTupleFiberEquiv [Fintype ι] [DecidableEq ι] {m : ℕ}
    (hm : Squarefree m) :
    {v : ι → ℕ // IsAdmissibleSquarefreeTuple P v ∧ ∏ i, v i = m} ≃
      ∀ p : m.primeFactors, {i : ι // P i p.val} where
  toFun v := admissibleTupleToPrimeAssign v.property.1 v.property.2
  invFun idx := ⟨primeAssignToTuple idx, by
    refine ⟨fun i ↦ squarefree_prod_primes (fun p _ ↦ Nat.prime_of_mem_primeFactors p.property)
      (fun _ _ _ _ h ↦ Subtype.ext h), fun i j hij ↦ Nat.coprime_of_dvd fun p hp hpi hpj ↦ hij ?_,
      fun i p hp hdvd ↦ ?_⟩
    · obtain ⟨q, hq, rfl⟩ := exists_eq_of_prime_dvd_prod_primes
        (fun q _ ↦ Nat.prime_of_mem_primeFactors q.property) hp hpi
      exact ((Finset.mem_filter.mp hq).2).symm.trans ((dvd_primeAssignToTuple_iff idx q j).mp hpj)
    · obtain ⟨q, hq, rfl⟩ := exists_eq_of_prime_dvd_prod_primes
        (fun q _ ↦ Nat.prime_of_mem_primeFactors q.property) hp hdvd
      exact (Finset.mem_filter.mp hq).2 ▸ (idx q).property, by
    simp only [primeAssignToTuple_def]
    rw [Finset.prod_fiberwise Finset.univ (fun p : m.primeFactors ↦ (idx p).val)
      (fun p : m.primeFactors ↦ p.val), Finset.prod_coe_sort m.primeFactors (fun p ↦ (p : ℕ))]
    exact Nat.prod_primeFactors_of_squarefree hm⟩
  left_inv := by
    rintro ⟨v, hv, hprod⟩; ext i; dsimp only
    rw [← Nat.prod_primeFactors_of_squarefree (hv.squarefree i), primeAssignToTuple_def]
    refine Finset.prod_bij (fun (p : m.primeFactors) _ ↦ p.val)
      (fun p hp ↦ Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors p.property,
        (admissibleTupleToPrimeAssign_val_eq_iff hv hprod p i).mp (Finset.mem_filter.mp hp).2,
        hv.ne_zero i⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
    have hp_dvd : p ∣ v i := Nat.dvd_of_mem_primeFactors hp
    have hp_m : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp,
        hprod ▸ dvd_trans hp_dvd (Finset.dvd_prod_of_mem v (Finset.mem_univ i)),
        hprod ▸ hv.prod_pos.ne'⟩
    exact ⟨⟨p, hp_m⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (admissibleTupleToPrimeAssign_val_eq_iff hv hprod ⟨p, hp_m⟩ i).mpr hp_dvd⟩, rfl⟩
  right_inv idx := funext fun p ↦ Subtype.ext <| by
    rw [admissibleTupleToPrimeAssign_val_eq_iff, dvd_primeAssignToTuple_iff]

variable (P) in
/-- Forward evaluation of `Nat.admissibleTupleFiberEquiv`. -/
@[simp, grind =]
theorem admissibleTupleFiberEquiv_apply [Fintype ι] [DecidableEq ι] {m : ℕ}
    (hm : Squarefree m) (v : {v : ι → ℕ // IsAdmissibleSquarefreeTuple P v ∧ ∏ i, v i = m})
    (p : m.primeFactors) :
    admissibleTupleFiberEquiv P hm v p = admissibleTupleToPrimeAssign v.property.1 v.property.2 p :=
      rfl

variable (P) in
/-- Inverse evaluation of `Nat.admissibleTupleFiberEquiv`. -/
@[simp, grind =]
theorem admissibleTupleFiberEquiv_symm_apply [Fintype ι] [DecidableEq ι] {m : ℕ}
    (hm : Squarefree m) (idx : ∀ p : m.primeFactors, {i : ι // P i p.val}) (i : ι) :
    ((admissibleTupleFiberEquiv P hm).symm idx).val i = primeAssignToTuple idx i := rfl

variable (P) in
/-- Exact fiber-counting formula: for every $m \in \mathbb{N}$ (squarefree or not), the cardinality
of the fiber of $P$-admissible squarefree tuples $v : \iota \to \mathbb{N}$ with
$\prod_{i \in \iota} v(i) = m$ equals `Nat.tupleCountArith P m`. -/
theorem card_admissibleTupleFiber [Fintype ι] [∀ i p, Decidable (P i p)] (m : ℕ) :
    Nat.card {v : ι → ℕ // IsAdmissibleSquarefreeTuple P v ∧ ∏ i, v i = m} =
      tupleCountArith P m := by
  classical
  by_cases hm : Squarefree m
  · rw [Nat.card_congr (admissibleTupleFiberEquiv P hm), Nat.card_eq_fintype_card,
      Fintype.card_pi, tupleCountArith_of_squarefree P hm, ← Finset.prod_coe_sort m.primeFactors]
    exact Finset.prod_congr rfl fun p _ ↦ Fintype.card_subtype (fun i ↦ P i p.val)
  · have : IsEmpty {v : ι → ℕ // IsAdmissibleSquarefreeTuple P v ∧ ∏ i, v i = m} :=
      ⟨fun ⟨_, hv, hprod⟩ ↦ hm (hprod ▸ hv.squarefree_prod)⟩
    rw [tupleCountArith_of_not_squarefree P hm, Nat.card_of_isEmpty]

end AdmissibleTupleFiberEquiv

end Nat

/-! ### Local Modulo-$p^2$ Squarefree Sieve Density -/

namespace Int

/-- Image $H \bmod p^2 \subseteq \mathbb{Z}/p^2\mathbb{Z}$ of a finite shift set
$H \subset \mathbb{Z}$ modulo $p^2$. -/
def modSqImage (H : Finset ℤ) (p : ℕ) : Finset (ZMod (p ^ 2)) :=
  H.image (Int.cast : ℤ → ZMod (p ^ 2))

/-- Explicit definition of `Int.modSqImage`. -/
theorem modSqImage_def (H : Finset ℤ) (p : ℕ) :
    modSqImage H p = H.image (Int.cast : ℤ → ZMod (p ^ 2)) := rfl

/-- Membership characterization for `Int.modSqImage`. -/
@[simp, grind =]
theorem mem_modSqImage {H : Finset ℤ} {p : ℕ} {x : ZMod (p ^ 2)} :
    x ∈ modSqImage H p ↔ ∃ h ∈ H, (h : ZMod (p ^ 2)) = x := Finset.mem_image

/-- For the empty shift set, `Int.modSqImage` is empty. -/
@[simp, grind =]
theorem modSqImage_empty (p : ℕ) : modSqImage ∅ p = ∅ := Finset.image_empty _

/-- Number $\nu_H(p) = |H \bmod p^2|$ of distinct residue classes modulo $p^2$ occupied by $H$. -/
def modSqCount (H : Finset ℤ) (p : ℕ) : ℕ := (modSqImage H p).card

/-- Explicit definition of `Int.modSqCount`. -/
theorem modSqCount_def (H : Finset ℤ) (p : ℕ) : modSqCount H p = (modSqImage H p).card := rfl

/-- For the empty shift set, `Int.modSqCount` vanishes. -/
@[simp, grind =]
theorem modSqCount_empty (p : ℕ) : modSqCount ∅ p = 0 := by simp [modSqCount_def]

/-- For every finite shift set $H \subset \mathbb{Z}$ and $0 < p$, $\nu_H(p) \le p^2$. -/
theorem modSqCount_le_sq (H : Finset ℤ) {p : ℕ} (hp : 0 < p) : modSqCount H p ≤ p ^ 2 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne'⟩
  exact (Finset.card_le_univ _).trans_eq (ZMod.card (p ^ 2))

/-- A finite shift set $H \subset \mathbb{Z}$ is *squarefree-admissible modulo $p^2$* if
$\nu_H(p) < p^2$. -/
def IsSquarefreeAdmissibleModSq (H : Finset ℤ) (p : ℕ) : Prop := modSqCount H p < p ^ 2

/-- Unfolding characterization of `Int.IsSquarefreeAdmissibleModSq`. -/
@[simp, grind =]
theorem isSquarefreeAdmissibleModSq_iff {H : Finset ℤ} {p : ℕ} :
    IsSquarefreeAdmissibleModSq H p ↔ modSqCount H p < p ^ 2 := Iff.rfl

/-- Any modulus $p$ for which $H$ is squarefree-admissible modulo $p^2$ satisfies $0 < p$. -/
theorem IsSquarefreeAdmissibleModSq.pos {H : Finset ℤ} {p : ℕ}
    (hH : IsSquarefreeAdmissibleModSq H p) : 0 < p := by
  rw [isSquarefreeAdmissibleModSq_iff] at hH
  by_contra hp; have hp0 : p = 0 := by omega
  subst hp0; omega

/-- Downward closure of modulo-$p^2$ squarefree admissibility under subset inclusion. -/
theorem IsSquarefreeAdmissibleModSq.mono {H₁ H₂ : Finset ℤ} {p : ℕ}
    (hH : IsSquarefreeAdmissibleModSq H₂ p) (hsub : H₁ ⊆ H₂) :
    IsSquarefreeAdmissibleModSq H₁ p :=
  lt_of_le_of_lt (Finset.card_le_card (Finset.image_subset_image hsub)) hH

/-- Concrete positive witness: $\{0\}$ is squarefree-admissible modulo $2^2 = 4$. -/
theorem isSquarefreeAdmissibleModSq_singleton_zero_two :
    IsSquarefreeAdmissibleModSq ({0} : Finset ℤ) 2 := by
  rw [isSquarefreeAdmissibleModSq_iff, modSqCount_def, modSqImage_def]; decide

/-- Concrete positive witness: $\{0, 1\}$ is squarefree-admissible modulo $2^2 = 4$. -/
theorem isSquarefreeAdmissibleModSq_zero_one_two :
    IsSquarefreeAdmissibleModSq ({0, 1} : Finset ℤ) 2 := by
  rw [isSquarefreeAdmissibleModSq_iff, modSqCount_def, modSqImage_def]; decide

/-- Nontrivial positive witness for `Int.IsSquarefreeAdmissibleModSq` at $p = 2$. -/
theorem exists_isSquarefreeAdmissibleModSq :
    ∃ (H : Finset ℤ) (_ : Nontrivial H), IsSquarefreeAdmissibleModSq H 2 :=
  ⟨{0, 1}, ⟨⟨0, by simp⟩, ⟨1, by simp⟩, by decide⟩, isSquarefreeAdmissibleModSq_zero_one_two⟩

/-- Concrete negative witness: $\{0, 1, 2, 3\}$ covers all residue classes modulo $2^2 = 4$. -/
theorem not_isSquarefreeAdmissibleModSq_zero_one_two_three :
    ¬ IsSquarefreeAdmissibleModSq ({0, 1, 2, 3} : Finset ℤ) 2 := by
  rw [isSquarefreeAdmissibleModSq_iff, modSqCount_def, modSqImage_def]; decide

/-- Nontrivial negative witness for `Int.IsSquarefreeAdmissibleModSq` at $p = 2$. -/
theorem exists_not_isSquarefreeAdmissibleModSq :
    ∃ (H : Finset ℤ) (_ : Nontrivial H), ¬ IsSquarefreeAdmissibleModSq H 2 :=
  ⟨{0, 1, 2, 3}, ⟨⟨0, by simp⟩, ⟨1, by simp⟩, by decide⟩,
    not_isSquarefreeAdmissibleModSq_zero_one_two_three⟩

/-- Local squarefree sieve density $\delta_H(p) = 1 - \nu_H(p) / p^2$ of $H$ at $p$. -/
noncomputable def localSquarefreeDensity (H : Finset ℤ) (p : ℕ) : ℝ :=
  1 - (modSqCount H p : ℝ) / ((p : ℝ) ^ 2)

/-- Pointwise evaluation of `Int.localSquarefreeDensity`. -/
@[simp, grind =]
theorem localSquarefreeDensity_apply (H : Finset ℤ) (p : ℕ) :
    localSquarefreeDensity H p = 1 - (modSqCount H p : ℝ) / ((p : ℝ) ^ 2) := rfl

/-- For every finite shift set $H \subset \mathbb{Z}$ and $0 < p$, $0 \le \delta_H(p)$. -/
theorem localSquarefreeDensity_nonneg (H : Finset ℤ) {p : ℕ} (hp : 0 < p) :
    0 ≤ localSquarefreeDensity H p := by
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hp) 2
  rw [localSquarefreeDensity_apply, sub_nonneg, div_le_one hp2]
  exact_mod_cast modSqCount_le_sq H hp

/-- Whenever $H$ is squarefree-admissible modulo $p^2$, $\delta_H(p) > 0$. -/
theorem localSquarefreeDensity_pos {H : Finset ℤ} {p : ℕ}
    (hH : IsSquarefreeAdmissibleModSq H p) : 0 < localSquarefreeDensity H p := by
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hH.pos) 2
  rw [localSquarefreeDensity_apply, sub_pos, div_lt_one hp2]
  exact_mod_cast hH

end Int

/-! ### Upward Subset Möbius Inversion and Inclusion–Exclusion -/

namespace Finset

section SubsetMoebiusInversion

/-- In any ring $R$, $\sum_{A \subseteq X} (-1)^{|A|} = 1$ if $X = \varnothing$ and $0$
otherwise. -/
theorem sum_powerset_neg_one_pow_card_ring {ι R : Type*} [DecidableEq ι] [Ring R] (X : Finset ι) :
    (∑ A ∈ X.powerset, (-1 : R) ^ A.card) = if X = ∅ then 1 else 0 := by
  simpa only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one, apply_ite Int.cast,
    Int.cast_zero] using congr_arg (Int.cast : ℤ → R) X.sum_powerset_neg_one_pow_card

/-- Alternating interval identity on `Finset ι`: for $S, T \subseteq \iota$ and any ring $R$,
$\sum_{S \subseteq S' \subseteq T} (-1)^{|S'| - |S|} = 1$ if $S = T$ and $0$ otherwise. -/
theorem sum_filter_subset_subset_neg_one_pow_eq_ite {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Ring R] (S T : Finset ι) :
    (∑ S' ∈ Finset.univ.filter (fun S' ↦ S ⊆ S' ∧ S' ⊆ T), (-1 : R) ^ (S'.card - S.card)) =
      if S = T then 1 else 0 := by
  by_cases hST : S ⊆ T
  · have hbij :
        (∑ S' ∈ Finset.univ.filter (fun S' ↦ S ⊆ S' ∧ S' ⊆ T), (-1 : R) ^ (S'.card - S.card)) =
          ∑ A ∈ (T \ S).powerset, (-1 : R) ^ A.card := by
      refine Finset.sum_bij (fun S' _ ↦ S' \ S)
        (fun S' hS' ↦ Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff (Finset.mem_filter.mp hS').2.2 (Finset.Subset.refl S)))
        (fun S₁ hS₁ S₂ hS₂ hEq ↦ by
          rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS₁).2.1, hEq,
            Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS₂).2.1]) ?_
        (fun S' hS' ↦ by rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hS').2.1])
      intro A hA; rw [Finset.mem_powerset] at hA
      exact ⟨S ∪ A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left,
        Finset.union_subset hST (hA.trans Finset.sdiff_subset)⟩,
        Finset.union_sdiff_cancel_left
          (Finset.disjoint_left.mpr fun x hxS hxA ↦ (Finset.mem_sdiff.mp (hA hxA)).2 hxS)⟩
    rw [hbij, sum_powerset_neg_one_pow_card_ring]
    have heq : (T \ S = ∅) ↔ S = T := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun hTS ↦ Finset.Subset.antisymm hST hTS, fun h ↦ h ▸ Finset.Subset.refl T⟩
    simp only [heq]
  · simp only [show S ≠ T from fun h ↦ hST (h ▸ Finset.Subset.refl T), ↓reduceIte]
    exact Finset.sum_eq_zero fun S' hS' ↦
      False.elim (hST ((Finset.mem_filter.mp hS').2.1.trans (Finset.mem_filter.mp hS').2.2))

/-- Upward superset sum $\Sigma_{\supseteq}(N_1, S) = \sum_{S \subseteq S'} N_1(S')$. -/
def supersetSum {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (N₁ : Finset ι → M) (S : Finset ι) : M :=
  ∑ S' ∈ Finset.univ.filter (fun S' ↦ S ⊆ S'), N₁ S'

/-- Explicit definition of `Finset.supersetSum`. -/
theorem supersetSum_def {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (N₁ : Finset ι → M) (S : Finset ι) :
    supersetSum N₁ S = ∑ S' ∈ Finset.univ.filter (fun S' ↦ S ⊆ S'), N₁ S' := rfl

/-- At $S = \varnothing$, `Finset.supersetSum` sums over all subsets of $\iota$. -/
@[simp, grind =]
theorem supersetSum_empty {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] (N₁ : Finset ι → M) : supersetSum N₁ ∅ = ∑ S' : Finset ι, N₁ S' := by
  simp [supersetSum_def]

/-- Upward subset Möbius inversion in any additive commutative group $M$:
$N_1(S) = \sum_{S \subseteq S'} (-1)^{|S'| - |S|} \cdot \Sigma_{\supseteq}(N_1, S')$. -/
theorem eq_sum_zsmul_supersetSum {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M]
    (N₁ : Finset ι → M) (S : Finset ι) :
    N₁ S = ∑ S' ∈ Finset.univ.filter (fun S' ↦ S ⊆ S'),
      (-1 : ℤ) ^ (S'.card - S.card) • supersetSum N₁ S' := by
  symm
  calc ∑ S' ∈ Finset.univ.filter (fun S' ↦ S ⊆ S'),
        (-1 : ℤ) ^ (S'.card - S.card) • supersetSum N₁ S'
    _ = ∑ S' : Finset ι, ∑ T : Finset ι,
          if S ⊆ S' ∧ S' ⊆ T then (-1 : ℤ) ^ (S'.card - S.card) • N₁ T else 0 := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun S' _ ↦ ?_
      by_cases hS' : S ⊆ S'
      · simp only [supersetSum_def, hS', ↓reduceIte, true_and, Finset.smul_sum,
          Finset.sum_filter, smul_ite, smul_zero]
      · simp only [hS', false_and, ↓reduceIte, Finset.sum_const_zero]
    _ = ∑ T : Finset ι, (∑ S' ∈ Finset.univ.filter (fun S' ↦ S ⊆ S' ∧ S' ⊆ T),
          (-1 : ℤ) ^ (S'.card - S.card)) • N₁ T := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [Finset.sum_smul, Finset.sum_filter]
    _ = ∑ T : Finset ι, (if S = T then (1 : ℤ) else 0) • N₁ T :=
      Finset.sum_congr rfl fun T _ ↦ by rw [sum_filter_subset_subset_neg_one_pow_eq_ite]
    _ = N₁ S := by simp

/-- Upward subset Möbius inversion in any ring $R$:
$N_1(S) = \sum_{S \subseteq S'} (-1)^{|S'| - |S|} \Sigma_{\supseteq}(N_1, S')$. -/
theorem eq_sum_supersetSum {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (N₁ : Finset ι → R) (S : Finset ι) :
    N₁ S = ∑ S' ∈ Finset.univ.filter (fun S' ↦ S ⊆ S'),
      (-1 : R) ^ (S'.card - S.card) * supersetSum N₁ S' := by
  rw [eq_sum_zsmul_supersetSum N₁ S]
  refine Finset.sum_congr rfl fun S' _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul R, smul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- Inclusion–exclusion coefficient
$\mu_Q(S') = \sum_{S \subseteq S',\, Q(S)} (-1)^{|S'| - |S|}$. -/
def inclusionExclusionCoeff {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (Q : Finset ι → Prop) [DecidablePred Q] (S' : Finset ι) : R :=
  ∑ S ∈ Finset.univ.filter (fun S ↦ S ⊆ S' ∧ Q S), (-1 : R) ^ (S'.card - S.card)

/-- Explicit definition of `Finset.inclusionExclusionCoeff`. -/
theorem inclusionExclusionCoeff_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (Q : Finset ι → Prop) [DecidablePred Q] (S' : Finset ι) :
    inclusionExclusionCoeff Q S' =
      ∑ S ∈ Finset.univ.filter (fun S ↦ S ⊆ S' ∧ Q S), (-1 : R) ^ (S'.card - S.card) := rfl

/-- When $Q(\varnothing)$ holds, `Finset.inclusionExclusionCoeff Q ∅` equals $1$. -/
@[simp]
theorem inclusionExclusionCoeff_empty {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    {Q : Finset ι → Prop} [DecidablePred Q] (hQ : Q ∅) :
    (inclusionExclusionCoeff Q (∅ : Finset ι) : R) = 1 := by
  rw [inclusionExclusionCoeff_def]
  have hfilter : Finset.univ.filter (fun S : Finset ι ↦ S ⊆ ∅ ∧ Q S) = {∅} := by
    ext S; rw [Finset.mem_filter, Finset.mem_singleton, Finset.subset_empty]
    exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨Finset.mem_univ _, h, h ▸ hQ⟩⟩
  rw [hfilter, Finset.sum_singleton, Finset.card_empty, Nat.sub_self, pow_zero]

/-- Filtered sum identity via inclusion–exclusion coefficients and upward superset sums:
$\sum_{Q(S)} N_1(S) = \sum_{S'} \mu_Q(S') \Sigma_{\supseteq}(N_1, S')$. -/
theorem sum_filter_eq_sum_supersetSum {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (Q : Finset ι → Prop) [DecidablePred Q] (N₁ : Finset ι → R) :
    ∑ S ∈ Finset.univ.filter Q, N₁ S =
      ∑ S' : Finset ι, inclusionExclusionCoeff Q S' * supersetSum N₁ S' := by
  calc ∑ S ∈ Finset.univ.filter Q, N₁ S
    _ = ∑ S : Finset ι, ∑ S' : Finset ι,
          if S ⊆ S' ∧ Q S then (-1 : R) ^ (S'.card - S.card) * supersetSum N₁ S' else 0 := by
      rw [Finset.sum_congr rfl fun S _ ↦ eq_sum_supersetSum N₁ S, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hQ : Q S <;> simp [hQ, Finset.sum_filter]
    _ = ∑ S' : Finset ι, inclusionExclusionCoeff Q S' * supersetSum N₁ S' := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S' _ ↦ ?_
      rw [inclusionExclusionCoeff_def, Finset.sum_mul, Finset.sum_filter]

/-- Main-term isolation when $Q(\varnothing)$ holds:
$\sum_{Q(S)} N_1(S) = \Sigma_{\supseteq}(N_1, \varnothing)
  + \sum_{S' \neq \varnothing} \mu_Q(S') \Sigma_{\supseteq}(N_1, S')$. -/
theorem sum_filter_eq_supersetSum_empty_add {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (Q : Finset ι → Prop) [DecidablePred Q] (hQ : Q ∅) (N₁ : Finset ι → R) :
    ∑ S ∈ Finset.univ.filter Q, N₁ S =
      supersetSum N₁ ∅ +
        ∑ S' ∈ Finset.univ.erase ∅, inclusionExclusionCoeff Q S' * supersetSum N₁ S' := by
  rw [sum_filter_eq_sum_supersetSum Q N₁,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅),
    inclusionExclusionCoeff_empty hQ, one_mul]

end SubsetMoebiusInversion

end Finset
