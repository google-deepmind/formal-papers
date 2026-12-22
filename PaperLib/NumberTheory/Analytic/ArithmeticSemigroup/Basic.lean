module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Prime

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Arithmetic Semigroups, Counting Functions, and Knopfmacher's Axiom A

This module develops the foundational carrier and counting theory of arithmetic semigroups with
real-valued norms and Knopfmacher's Axiom A following J. Knopfmacher,
*Abstract Analytic Number Theory* (Chapters 1 and 4):

1. **Arithmetic semigroups (`NumberTheory.ArithmeticSemigroup`)**: a commutative monoid `G`
   equipped with a subset `primes : Set G` of prime generators and a multiplicative norm
   `norm : G → ℝ` such that `norm 1 = 1`, `1 < norm p` for `p ∈ primes`, `{g : G | norm g ≤ x}`
   is finite for every `x : ℝ`, and the canonical factorization homomorphism
   `Multiplicative (primes →₀ ℕ) →* G` is bijective (proved equivalent to unique finite prime
   factorization $g = \prod_{p \in s} p^{a(p)}$ for every $g \ne 1$).
2. **Counting functions and prime-norm multiplicities**: defines `elemCount` ($N_G(x)$),
   `primeCount` ($\pi_G(x)$), `primeNormFinset`, and `primeMultiplicity`
   ($d_t = \#\{p \in P : |p| = t\}$), proves countability of `primes`, and establishes the fiber
   partition $\sum_{t \le y} d_t = \pi_G(y)$.
3. **Knopfmacher's Axiom A (`SatisfiesAxiomA`) and canonical witness `pnatArithmeticSemigroup`**:
   defines $N_G(x) = A x^\delta + O(x^\eta)$ ($A > 0$, $\delta > 0$, $0 \le \eta < \delta$), proves
   $N_G(x) = O(x^\delta)$, nonemptiness of primes, and existence of a strict lower bound $q_0 > 1$
   on prime norms, and instantiates the structure on `ℕ+`.

## Main declarations

- `NumberTheory.ArithmeticSemigroup`: structure of an arithmetic semigroup on a commutative monoid
- `NumberTheory.ArithmeticSemigroup.bijective_factorization_iff_unique_prime_prod`: equivalence
  between bijectivity of `Multiplicative (primes →₀ ℕ) →* G` and unique prime-power
  factorization of elements $g \ne 1$
- `NumberTheory.ArithmeticSemigroup.elemCount`, `NumberTheory.ArithmeticSemigroup.primeCount`,
  `NumberTheory.ArithmeticSemigroup.primeNormFinset`,
  `NumberTheory.ArithmeticSemigroup.primeMultiplicity`: element, prime, and prime-norm counting
  functions
- `NumberTheory.ArithmeticSemigroup.SatisfiesAxiomA`, `NumberTheory.pnatArithmeticSemigroup`,
  `NumberTheory.satisfiesAxiomA_pnat`: Knopfmacher's Axiom A and the positive integer witness

## References

* Giovanna De Lauri, Dan Fretwell, Jack Ye, *On smooth elements in arithmetic semigroups*,
  arXiv:2609.29748 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NumberTheory

open Filter
open scoped Asymptotics Topology

/-! ### Arithmetic Semigroup Structure and Unique Factorization -/

section Structure

/-- Canonical multiplicative homomorphism `Multiplicative (P →₀ ℕ) →* G` sending an exponent
vector `m : P →₀ ℕ` to the finite product `∏ p ∈ m.support, (p : G) ^ m p`. -/
noncomputable def primeFactorizationHom {G : Type*} [CommMonoid G] (P : Set G) :
    Multiplicative (P →₀ ℕ) →* G where
  toFun m := m.toAdd.prod fun p k ↦ (p : G) ^ k
  map_one' := by simp
  map_mul' m₁ m₂ := by
    change (m₁.toAdd + m₂.toAdd).prod (fun p k ↦ (p : G) ^ k) =
      (m₁.toAdd.prod fun p k ↦ (p : G) ^ k) * (m₂.toAdd.prod fun p k ↦ (p : G) ^ k)
    exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

/-- Evaluation of `primeFactorizationHom` on an exponent vector. -/
theorem primeFactorizationHom_apply {G : Type*} [CommMonoid G] (P : Set G) (m : P →₀ ℕ) :
    primeFactorizationHom P (Multiplicative.ofAdd m) = m.prod fun p k ↦ (p : G) ^ k :=
  rfl

private theorem norm_prod_of_mul {G : Type*} [CommMonoid G] (norm : G → ℝ)
    (h1 : norm 1 = 1) (hmul : ∀ f g : G, norm (f * g) = norm f * norm g)
    {ι : Type*} (s : Finset ι) (f : ι → G) :
    norm (∏ i ∈ s, f i) = ∏ i ∈ s, norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h1]
  | @insert a s ha ih => rw [Finset.prod_insert ha, hmul, ih, Finset.prod_insert ha]

private theorem real_one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private theorem real_single_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) {z : ι} (hz : z ∈ s) : f z ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hz (Finset.notMem_empty z)
  | insert z s hy ih =>
    rw [Finset.prod_insert hy]
    rcases Finset.mem_insert.mp hz with rfl | hzs
    · have hs1 : 1 ≤ ∏ i ∈ s, f i :=
        real_one_le_prod s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hy1 : 1 ≤ f z := hf z (Finset.mem_insert_self z s)
      nlinarith
    · have hy1 : 1 ≤ f z := hf z (Finset.mem_insert_self z s)
      have hih := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hzs
      have hfz : 1 ≤ f _ := hf _ (Finset.mem_insert_of_mem (b := z) hzs)
      nlinarith

/-- **Arithmetic semigroup** (Knopfmacher, *Abstract Analytic Number Theory*, Chapter 1): a
commutative monoid `G` with a subset `primes : Set G` of prime elements and a real-valued
multiplicative norm `norm : G → ℝ` satisfying `norm 1 = 1`, `1 < norm p` for `p ∈ primes`,
finiteness of `{g : G | norm g ≤ x}` for every real `x`, and bijectivity of the prime
factorization homomorphism `Multiplicative (primes →₀ ℕ) →* G`. -/
structure ArithmeticSemigroup (G : Type*) [CommMonoid G] where
  /-- The subset of prime elements of `G`. -/
  primes : Set G
  /-- The real-valued norm mapping `|·| : G → [1, ∞)`. -/
  norm : G → ℝ
  /-- The identity element has norm `1`. -/
  norm_one : norm 1 = 1
  /-- Every prime element has norm strictly greater than `1`. -/
  one_lt_norm_prime : ∀ {p : G}, p ∈ primes → 1 < norm p
  /-- The norm is completely multiplicative: `|f * g| = |f| * |g|`. -/
  norm_mul : ∀ f g : G, norm (f * g) = norm f * norm g
  /-- Local finiteness: for every real `x`, only finitely many elements have norm at most `x`. -/
  finite_norm_le : ∀ x : ℝ, {g : G | norm g ≤ x}.Finite
  /-- Unique prime factorization: `Multiplicative (primes →₀ ℕ) →* G` is bijective. -/
  bijective_factorization : Function.Bijective (primeFactorizationHom primes)

namespace ArithmeticSemigroup

section

variable {G : Type*} [CommMonoid G] (A : ArithmeticSemigroup G)

/-- Bundled multiplicative isomorphism `G ≃* Multiplicative (A.primes →₀ ℕ)`. -/
noncomputable def factorizationMulEquiv : G ≃* Multiplicative (A.primes →₀ ℕ) :=
  (MulEquiv.ofBijective (primeFactorizationHom A.primes) A.bijective_factorization).symm

/-- Exponent vector `(A.primes →₀ ℕ)` attached to `g : G`. -/
noncomputable def factorization (g : G) : A.primes →₀ ℕ :=
  (A.factorizationMulEquiv g).toAdd

/-- The `p`-adic exponent `v_p(g) : ℕ` of a prime `p ∈ A.primes` in `g : G`. -/
noncomputable def primeExponent (g : G) (p : A.primes) : ℕ :=
  A.factorization g p

/-- Unfolding definition of `primeExponent`. -/
theorem primeExponent_def (g : G) (p : A.primes) :
    A.primeExponent g p = A.factorization g p :=
  rfl

/-- Evaluation of `A.factorization g` at a prime `p` equals `A.primeExponent g p`. -/
theorem factorization_apply (g : G) (p : A.primes) :
    A.factorization g p = A.primeExponent g p :=
  rfl

@[simp]
theorem primeFactorizationHom_factorization (g : G) :
    primeFactorizationHom A.primes (Multiplicative.ofAdd (A.factorization g)) = g :=
  (MulEquiv.ofBijective (primeFactorizationHom A.primes)
    A.bijective_factorization).apply_symm_apply g

@[simp]
theorem factorization_primeFactorizationHom (m : A.primes →₀ ℕ) :
    A.factorization (primeFactorizationHom A.primes (Multiplicative.ofAdd m)) = m := by
  unfold factorization factorizationMulEquiv
  exact congrArg Multiplicative.toAdd
    ((MulEquiv.ofBijective (primeFactorizationHom A.primes)
      A.bijective_factorization).symm_apply_apply (Multiplicative.ofAdd m))

@[simp]
theorem factorization_one : A.factorization 1 = 0 := by
  simp [factorization]

@[simp]
theorem factorization_mul (f g : G) :
    A.factorization (f * g) = A.factorization f + A.factorization g := by
  simp [factorization]

@[simp]
theorem factorization_pow (g : G) (k : ℕ) :
    A.factorization (g ^ k) = k • A.factorization g := by
  simp [factorization]

@[simp]
theorem primeExponent_one (p : A.primes) : A.primeExponent 1 p = 0 := by
  simp [primeExponent]

@[simp]
theorem primeExponent_mul (f g : G) (p : A.primes) :
    A.primeExponent (f * g) p = A.primeExponent f p + A.primeExponent g p := by
  simp [primeExponent]

@[simp]
theorem primeExponent_pow (g : G) (k : ℕ) (p : A.primes) :
    A.primeExponent (g ^ k) p = k * A.primeExponent g p := by
  simp [primeExponent]

/-- Prime exponent of a prime `p ∈ A.primes` at `q : A.primes` (`1` if `p = q`, else `0`). -/
theorem primeExponent_single {p : G} (hp : p ∈ A.primes) (q : A.primes) [DecidableEq A.primes] :
    A.primeExponent p q = if (⟨p, hp⟩ : A.primes) = q then 1 else 0 := by
  have hsingle :
      primeFactorizationHom A.primes (Multiplicative.ofAdd (Finsupp.single ⟨p, hp⟩ 1)) = p := by
    simp [primeFactorizationHom_apply]
  conv_lhs => rw [primeExponent, ← hsingle]
  rw [factorization_primeFactorizationHom, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- Every element `g : G` is the finite product of `p ^ A.primeExponent g p` over the support of
`A.factorization g`. -/
theorem prod_prime_pow_primeExponent (g : G) :
    (∏ p ∈ (A.factorization g).support, (p : G) ^ A.primeExponent g p) = g := by
  simpa [primeFactorizationHom_apply, Finsupp.prod, primeExponent] using
    A.primeFactorizationHom_factorization g

/-- `A.norm (g ^ k) = (A.norm g) ^ k`. -/
@[simp]
theorem norm_pow (g : G) (k : ℕ) : A.norm (g ^ k) = (A.norm g) ^ k := by
  induction k with
  | zero => simp [A.norm_one]
  | succ k ih => rw [pow_succ, A.norm_mul, ih, pow_succ]

/-- `A.norm (∏ i ∈ s, f i) = ∏ i ∈ s, A.norm (f i)`. -/
theorem norm_prod {ι : Type*} (s : Finset ι) (f : ι → G) :
    A.norm (∏ i ∈ s, f i) = ∏ i ∈ s, A.norm (f i) :=
  norm_prod_of_mul A.norm A.norm_one A.norm_mul s f

/-- Explicit norm factorization `|g| = ∏_{p ∣ g} |p|^{v_p(g)}`. -/
theorem norm_eq_prod_prime_pow (g : G) :
    A.norm g = ∏ p ∈ (A.factorization g).support, (A.norm (p : G)) ^ A.primeExponent g p := by
  conv_lhs => rw [← A.prod_prime_pow_primeExponent g]
  rw [A.norm_prod]
  exact Finset.prod_congr rfl fun p _ ↦ A.norm_pow (p : G) _

/-- Every element `g : G` satisfies `1 ≤ A.norm g`. -/
theorem one_le_norm (g : G) : 1 ≤ A.norm g := by
  rw [A.norm_eq_prod_prime_pow]
  exact real_one_le_prod _ _ fun p _ ↦ one_le_pow₀ (A.one_lt_norm_prime p.property).le

/-- Every element `g : G` has strictly positive norm `0 < A.norm g`. -/
theorem norm_pos (g : G) : 0 < A.norm g :=
  zero_lt_one.trans_le (A.one_le_norm g)

/-- `A.norm g = 1` if and only if `g = 1`. -/
theorem norm_eq_one_iff (g : G) : A.norm g = 1 ↔ g = 1 := by
  refine ⟨fun hnorm ↦ ?_, fun hg ↦ hg ▸ A.norm_one⟩
  have hsupp : (A.factorization g).support = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hk : 1 ≤ A.primeExponent g p :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
    have hgt : 1 < (A.norm (p : G)) ^ A.primeExponent g p :=
      one_lt_pow₀ (A.one_lt_norm_prime p.property) (by omega)
    have hprod_gt : 1 < ∏ q ∈ (A.factorization g).support,
        (A.norm (q : G)) ^ A.primeExponent g q := by
      calc (1 : ℝ) < (A.norm (p : G)) ^ A.primeExponent g p := hgt
        _ ≤ ∏ q ∈ (A.factorization g).support,
              (A.norm (q : G)) ^ A.primeExponent g q :=
          real_single_le_prod _ _ (fun q _ ↦ one_le_pow₀ (A.one_lt_norm_prime q.property).le) hp
    linarith [A.norm_eq_prod_prime_pow g]
  have hm0 : A.factorization g = 0 := Finsupp.support_eq_empty.mp hsupp
  rw [← A.primeFactorizationHom_factorization g, hm0, ofAdd_zero, map_one]

/-- No prime element equals `1`. -/
theorem prime_ne_one {p : G} (hp : p ∈ A.primes) : p ≠ 1 := by
  intro h1
  have h := A.one_lt_norm_prime hp
  rw [h1, A.norm_one] at h
  exact lt_irrefl 1 h

/-- Divisibility in `G` is characterized pointwise by prime exponents. -/
theorem dvd_iff_forall_primeExponent_le (f g : G) :
    f ∣ g ↔ ∀ p : A.primes, A.primeExponent f p ≤ A.primeExponent g p := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩ p
    rw [A.primeExponent_mul]
    exact Nat.le_add_right _ _
  · intro hle
    refine ⟨primeFactorizationHom A.primes
      (Multiplicative.ofAdd (A.factorization g - A.factorization f)), ?_⟩
    apply MulEquiv.injective (ArithmeticSemigroup.factorizationMulEquiv A)
    rw [map_mul]
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul]
    ext p
    have hfac : ∀ x : G, (A.factorizationMulEquiv x).toAdd p = A.factorization x p := fun _ ↦ rfl
    rw [add_apply, hfac, hfac, hfac, factorization_primeFactorizationHom,
      Finsupp.tsub_apply]
    exact (Nat.add_sub_of_le (hle p)).symm

/-- Cancellation in `G`: if `c * f = c * g`, then `f = g`. -/
theorem mul_left_cancel (A : ArithmeticSemigroup G) {c f g : G} (h : c * f = c * g) : f = g := by
  apply MulEquiv.injective (ArithmeticSemigroup.factorizationMulEquiv A)
  apply Multiplicative.toAdd.injective
  ext p
  have hp := congrArg (fun x ↦ A.primeExponent x p) h
  rw [A.primeExponent_mul, A.primeExponent_mul] at hp
  exact Nat.add_left_cancel hp

/-- A prime `p ∈ A.primes` divides `g` if and only if its exponent in `g` is positive. -/
theorem prime_dvd_iff_primeExponent_pos {p : G} (hp : p ∈ A.primes) (g : G) :
    p ∣ g ↔ 0 < A.primeExponent g ⟨p, hp⟩ := by
  classical
  rw [A.dvd_iff_forall_primeExponent_le]
  refine ⟨fun h ↦ ?_, fun h q ↦ ?_⟩
  · have hq := h ⟨p, hp⟩
    rw [A.primeExponent_single hp] at hq
    simp only [↓reduceIte] at hq
    omega
  · rw [A.primeExponent_single hp]
    split_ifs with heq
    · subst heq; exact h
    · exact Nat.zero_le _

end

/-- Equivalence between bijectivity of `primeFactorizationHom P` (under `norm 1 = 1` and
`1 < norm p` for `p ∈ P`) and unique finite prime-power factorization for every `g ≠ 1`. -/
theorem bijective_factorization_iff_unique_prime_prod {G : Type*} [CommMonoid G] (P : Set G)
    (norm : G → ℝ) (h1 : norm 1 = 1) (hp1 : ∀ {p : G}, p ∈ P → 1 < norm p)
    (hmul : ∀ f g : G, norm (f * g) = norm f * norm g) :
    Function.Bijective (primeFactorizationHom P) ↔
      ∀ g : G, g ≠ 1 →
        ∃ (s : Finset P) (a : P → ℕ),
          s.Nonempty ∧ (∀ p ∈ s, 1 ≤ a p) ∧ (∀ p ∉ s, a p = 0) ∧
            (∏ p ∈ s, (p : G) ^ a p) = g ∧
            ∀ (s' : Finset P) (a' : P → ℕ),
              s'.Nonempty → (∀ p ∈ s', 1 ≤ a' p) → (∀ p ∉ s', a' p = 0) →
                (∏ p ∈ s', (p : G) ^ a' p) = g → s' = s ∧ a' = a := by
  have hnorm_pow : ∀ (x : G) (k : ℕ), norm (x ^ k) = (norm x) ^ k := fun x k ↦ by
    induction k with
    | zero => simp [h1]
    | succ k ih => rw [pow_succ, hmul, ih, pow_succ]
  refine ⟨fun hbij g hg1 ↦ ?_, fun huniq ↦ ?_⟩
  · obtain ⟨m_mul, hm⟩ := hbij.2 g
    set m : P →₀ ℕ := m_mul.toAdd
    refine ⟨m.support, fun p ↦ m p, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← Finset.ne_empty_iff_nonempty]
      intro hemp
      apply hg1
      rw [← hm]
      change (m.prod fun p k ↦ (p : G) ^ k) = 1
      rw [Finsupp.prod, hemp, Finset.prod_empty]
    · intro p hp
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
    · intro p hp
      exact Finsupp.notMem_support_iff.mp hp
    · simpa [primeFactorizationHom, Finsupp.prod, m] using hm
    · intro s' a' _ ha1 ha0 hprod
      let m' : P →₀ ℕ :=
        { support := s'
          toFun := a'
          mem_support_toFun := fun p ↦ ⟨fun hp ↦ Nat.ne_of_gt (ha1 p hp),
            fun hne ↦ Classical.byContradiction fun hns ↦ hne (ha0 p hns)⟩ }
      have hm' : primeFactorizationHom P (Multiplicative.ofAdd m') = g := by
        simpa [primeFactorizationHom_apply, Finsupp.prod, m'] using hprod
      have heq_mul : Multiplicative.ofAdd m' = m_mul := hbij.1 (hm'.trans hm.symm)
      have heq : m' = m := congrArg Multiplicative.toAdd heq_mul
      exact ⟨congrArg Finsupp.support heq, funext fun p ↦ DFunLike.congr_fun heq p⟩
  · refine ⟨fun m₁_mul m₂_mul heq ↦ ?_, fun g ↦ ?_⟩
    · set m₁ : P →₀ ℕ := m₁_mul.toAdd
      set m₂ : P →₀ ℕ := m₂_mul.toAdd
      have hprod_gt1 : ∀ m : P →₀ ℕ, m ≠ 0 →
          1 < norm (primeFactorizationHom P (Multiplicative.ofAdd m)) := by
        intro m hm0
        obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr hm0
        rw [primeFactorizationHom_apply, Finsupp.prod, norm_prod_of_mul norm h1 hmul]
        simp_rw [hnorm_pow]
        calc (1 : ℝ) < (norm (p : G)) ^ m p :=
              one_lt_pow₀ (hp1 p.property) (Finsupp.mem_support_iff.mp hp)
          _ ≤ ∏ q ∈ m.support, (norm (q : G)) ^ m q :=
              real_single_le_prod _ _ (fun q _ ↦ one_le_pow₀ (hp1 q.property).le) hp
      by_cases hm1 : m₁ = 0
      · by_contra hm2_mul
        have hm2 : m₂ ≠ 0 := fun h0 ↦ hm2_mul (by
          apply Multiplicative.toAdd.injective
          change m₁ = m₂
          rw [hm1, h0])
        have hgt := hprod_gt1 m₂ hm2
        have h1_eq : primeFactorizationHom P m₁_mul = 1 := by
          have : m₁_mul = 1 := Multiplicative.toAdd.injective (by simp [m₁, hm1])
          rw [this, map_one]
        rw [ofAdd_toAdd, ← heq, h1_eq, h1] at hgt
        exact lt_irrefl 1 hgt
      · have hg1 : primeFactorizationHom P m₁_mul ≠ 1 := fun h0 ↦ by
          have hgt := hprod_gt1 m₁ hm1
          rw [ofAdd_toAdd, h0, h1] at hgt
          exact lt_irrefl 1 hgt
        obtain ⟨s₀, a₀, _, _, _, _, huniq_g⟩ := huniq (primeFactorizationHom P m₁_mul) hg1
        have hm2 : m₂ ≠ 0 := fun h0 ↦ by
          apply hg1
          have : m₂_mul = 1 := Multiplicative.toAdd.injective (by simp [m₂, h0])
          rw [heq, this, map_one]
        have h1_eq := huniq_g m₁.support ⇑m₁ (Finsupp.support_nonempty_iff.mpr hm1)
          (fun p hp ↦ Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp))
          (fun p hp ↦ Finsupp.notMem_support_iff.mp hp) rfl
        have h2_eq := huniq_g m₂.support ⇑m₂ (Finsupp.support_nonempty_iff.mpr hm2)
          (fun p hp ↦ Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp))
          (fun p hp ↦ Finsupp.notMem_support_iff.mp hp)
          (by
            change ((Multiplicative.toAdd m₂_mul).prod fun p k ↦ (p : G) ^ k) =
              primeFactorizationHom P m₁_mul
            exact heq.symm)
        apply Multiplicative.toAdd.injective
        ext p
        exact congrFun (h1_eq.2.trans h2_eq.2.symm) p
    · by_cases hg1 : g = 1
      · exact ⟨1, by simp [hg1]⟩
      · obtain ⟨s, a, _, _, _, hprod, _⟩ := huniq g hg1
        classical
        refine ⟨Multiplicative.ofAdd (∑ p ∈ s, Finsupp.single p (a p)), ?_⟩
        rw [ofAdd_sum, map_prod]
        have hterm : ∀ p ∈ s,
            primeFactorizationHom P (Multiplicative.ofAdd (Finsupp.single p (a p))) =
              (p : G) ^ a p := by
          intro p _
          simp [primeFactorizationHom_apply]
        rw [Finset.prod_congr rfl hterm]
        exact hprod

/-! ### Counting Functions and Prime-Norm Multiplicities -/

section

variable {G : Type*} [CommMonoid G] (A : ArithmeticSemigroup G)

/-- The finite set `{g ∈ G | |g| ≤ x}` of elements of `G` with norm at most `x`. -/
noncomputable def elemFinset (x : ℝ) : Finset G :=
  (A.finite_norm_le x).toFinset

@[simp]
theorem mem_elemFinset {x : ℝ} {g : G} : g ∈ A.elemFinset x ↔ A.norm g ≤ x :=
  Set.Finite.mem_toFinset _

/-- The element counting function `N_G(x) = #{g ∈ G | |g| ≤ x}`. -/
noncomputable def elemCount (x : ℝ) : ℕ :=
  (A.elemFinset x).card

/-- Unfolding definition of `elemCount`. -/
theorem elemCount_def (x : ℝ) : A.elemCount x = (A.elemFinset x).card :=
  rfl

/-- For `x < 1`, `N_G(x) = 0`. -/
theorem elemCount_eq_zero_of_lt_one {x : ℝ} (hx : x < 1) : A.elemCount x = 0 := by
  rw [elemCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro g hg
  linarith [A.one_le_norm g, A.mem_elemFinset.mp hg]

/-- For `1 ≤ x`, `1 ∈ A.elemFinset x` and `1 ≤ N_G(x)`. -/
theorem one_mem_elemFinset {x : ℝ} (hx : 1 ≤ x) : (1 : G) ∈ A.elemFinset x :=
  A.mem_elemFinset.mpr (by simpa [A.norm_one] using hx)

/-- For `1 ≤ x`, `1 ≤ N_G(x)`. -/
theorem one_le_elemCount {x : ℝ} (hx : 1 ≤ x) : 1 ≤ A.elemCount x :=
  Finset.card_pos.mpr ⟨1, A.one_mem_elemFinset hx⟩

/-- Monotonicity of `N_G(x)`. -/
theorem elemCount_mono {x y : ℝ} (hxy : x ≤ y) : A.elemCount x ≤ A.elemCount y :=
  Finset.card_le_card fun _ hg ↦ A.mem_elemFinset.mpr ((A.mem_elemFinset.mp hg).trans hxy)

/-- The finite set `{p ∈ A.primes | |p| ≤ x}` of prime elements with norm at most `x`. -/
noncomputable def primeFinset (x : ℝ) : Finset G :=
  by classical exact (A.elemFinset x).filter (· ∈ A.primes)

@[simp]
theorem mem_primeFinset {x : ℝ} {p : G} :
    p ∈ A.primeFinset x ↔ p ∈ A.primes ∧ A.norm p ≤ x := by
  classical
  simp [primeFinset, and_comm]

/-- The prime counting function `π_G(x) = #{p ∈ A.primes | |p| ≤ x}`. -/
noncomputable def primeCount (x : ℝ) : ℕ :=
  (A.primeFinset x).card

/-- Unfolding definition of `primeCount`. -/
theorem primeCount_def (x : ℝ) : A.primeCount x = (A.primeFinset x).card :=
  rfl

/-- For `x ≤ 1`, `π_G(x) = 0`. -/
theorem primeCount_eq_zero_of_le_one {x : ℝ} (hx : x ≤ 1) : A.primeCount x = 0 := by
  rw [primeCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨hpp, _⟩ := A.mem_primeFinset.mp hp
  linarith [A.one_lt_norm_prime hpp]

/-- Monotonicity of `π_G(x)`. -/
theorem primeCount_mono {x y : ℝ} (hxy : x ≤ y) : A.primeCount x ≤ A.primeCount y :=
  Finset.card_le_card fun _ hp ↦
    let ⟨hpp, hpx⟩ := A.mem_primeFinset.mp hp
    A.mem_primeFinset.mpr ⟨hpp, hpx.trans hxy⟩

/-- `π_G(x) ≤ N_G(x)` for all `x : ℝ`. -/
theorem primeCount_le_elemCount (x : ℝ) : A.primeCount x ≤ A.elemCount x :=
  Finset.card_le_card fun _ hp ↦ A.mem_elemFinset.mpr (A.mem_primeFinset.mp hp).2

/-- The set of prime elements `A.primes` is countable. -/
theorem countable_primes : A.primes.Countable := by
  have hunion : A.primes = ⋃ n : ℕ, (A.primeFinset (n + 1 : ℝ) : Set G) := by
    ext p
    simp only [Set.mem_iUnion, Finset.mem_coe, mem_primeFinset]
    refine ⟨fun hp ↦ ?_, fun ⟨_, hp, _⟩ ↦ hp⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (A.norm p)
    exact ⟨n, hp, hn.trans (by linarith)⟩
  rw [hunion]
  exact Set.countable_iUnion fun n ↦ (A.primeFinset (n + 1 : ℝ)).countable_toSet

/-- The finite set of distinct norms `|p|` of prime elements `p ∈ A.primes` with `|p| ≤ y`. -/
noncomputable def primeNormFinset (y : ℝ) : Finset ℝ :=
  by classical exact (A.primeFinset y).image A.norm

@[simp]
theorem mem_primeNormFinset {y t : ℝ} :
    t ∈ A.primeNormFinset y ↔ ∃ p ∈ A.primes, A.norm p ≤ y ∧ A.norm p = t := by
  classical
  simp only [primeNormFinset, Finset.mem_image, mem_primeFinset]
  exact ⟨fun ⟨p, ⟨hp, hpy⟩, hpt⟩ ↦ ⟨p, hp, hpy, hpt⟩, fun ⟨p, hp, hpy, hpt⟩ ↦ ⟨p, ⟨hp, hpy⟩, hpt⟩⟩

/-- Every `t ∈ A.primeNormFinset y` satisfies `1 < t` and `t ≤ y`. -/
theorem one_lt_and_le_of_mem_primeNormFinset {y t : ℝ} (ht : t ∈ A.primeNormFinset y) :
    1 < t ∧ t ≤ y := by
  obtain ⟨p, hp, hpy, rfl⟩ := A.mem_primeNormFinset.mp ht
  exact ⟨A.one_lt_norm_prime hp, hpy⟩

/-- The finite set `{p ∈ A.primes | |p| = t}` of prime elements having norm `t`. -/
noncomputable def primeNormFiber (t : ℝ) : Finset G :=
  by classical exact (A.primeFinset t).filter fun p ↦ A.norm p = t

@[simp]
theorem mem_primeNormFiber {t : ℝ} {p : G} :
    p ∈ A.primeNormFiber t ↔ p ∈ A.primes ∧ A.norm p = t := by
  classical
  simp only [primeNormFiber, Finset.mem_filter, mem_primeFinset]
  exact ⟨fun ⟨⟨hp, _⟩, hpt⟩ ↦ ⟨hp, hpt⟩, fun ⟨hp, hpt⟩ ↦ ⟨⟨hp, hpt.le⟩, hpt⟩⟩

/-- The prime-norm multiplicity `d_t = #{p ∈ A.primes | |p| = t}`. -/
noncomputable def primeMultiplicity (t : ℝ) : ℕ :=
  (A.primeNormFiber t).card

/-- Unfolding definition of `primeMultiplicity`. -/
theorem primeMultiplicity_def (t : ℝ) : A.primeMultiplicity t = (A.primeNormFiber t).card :=
  rfl

/-- `1 ≤ d_t` for every `t ∈ A.primeNormFinset y`. -/
theorem one_le_primeMultiplicity_of_mem_primeNormFinset {y t : ℝ}
    (ht : t ∈ A.primeNormFinset y) : 1 ≤ A.primeMultiplicity t := by
  obtain ⟨p, hp, _, hpt⟩ := A.mem_primeNormFinset.mp ht
  exact Finset.card_pos.mpr ⟨p, A.mem_primeNormFiber.mpr ⟨hp, hpt⟩⟩

/-- Partitioning primes by norm: `∑ t ∈ A.primeNormFinset y, d_t = π_G(y)`. -/
theorem sum_primeMultiplicity_eq_primeCount (y : ℝ) :
    ∑ t ∈ A.primeNormFinset y, A.primeMultiplicity t = A.primeCount y := by
  classical
  rw [primeCount_def, Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
    (g := A.norm) (t := A.primeNormFinset y)
    (fun p hp ↦ Finset.mem_image_of_mem A.norm hp)]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [primeMultiplicity_def, Finset.card_eq_sum_ones]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [Finset.mem_filter, mem_primeFinset, mem_primeNormFiber]
  exact ⟨fun ⟨hp, hpt⟩ ↦ ⟨⟨hp, hpt ▸ (A.one_lt_and_le_of_mem_primeNormFinset ht).2⟩, hpt⟩,
    fun ⟨⟨hp, _⟩, hpt⟩ ↦ ⟨hp, hpt⟩⟩

/-! ### Knopfmacher's Axiom A -/

/-- **Knopfmacher's Axiom A**: an arithmetic semigroup `G` satisfies Axiom A with constants
`A₀ > 0`, `δ > 0`, and `0 ≤ η < δ` if `N_G(x) = A₀ x^δ + O(x^η)` as `x → ∞`. -/
def SatisfiesAxiomA (A₀ δ η : ℝ) : Prop :=
  0 < A₀ ∧ 0 < δ ∧ 0 ≤ η ∧ η < δ ∧
    (fun x : ℝ ↦ (A.elemCount x : ℝ) - A₀ * x ^ δ) =O[atTop] fun x ↦ x ^ η

/-- Unfolding characterization of `SatisfiesAxiomA`. -/
theorem satisfiesAxiomA_def (A₀ δ η : ℝ) :
    A.SatisfiesAxiomA A₀ δ η =
      (0 < A₀ ∧ 0 < δ ∧ 0 ≤ η ∧ η < δ ∧
        (fun x : ℝ ↦ (A.elemCount x : ℝ) - A₀ * x ^ δ) =O[atTop] fun x ↦ x ^ η) :=
  rfl

@[simp, grind =]
theorem satisfiesAxiomA_iff (A₀ δ η : ℝ) :
    A.SatisfiesAxiomA A₀ δ η ↔
      0 < A₀ ∧ 0 < δ ∧ 0 ≤ η ∧ η < δ ∧
        (fun x : ℝ ↦ (A.elemCount x : ℝ) - A₀ * x ^ δ) =O[atTop] fun x ↦ x ^ η :=
  Iff.rfl

private lemma isLittleO_rpow_rpow_atTop {η δ : ℝ} (hηδ : η < δ) :
    (fun x : ℝ ↦ x ^ η) =o[atTop] fun x ↦ x ^ δ := by
  refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx h0
    exact absurd h0 (Real.rpow_pos_of_pos hx δ).ne'
  · refine (tendsto_rpow_neg_atTop (sub_pos.mpr hηδ)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_sub hx, neg_sub]

/-- Under Axiom A, `N_G(x) / x^δ → A₀` as `x → ∞`. -/
theorem SatisfiesAxiomA.tendsto_elemCount_div_rpow {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η) :
    Tendsto (fun x : ℝ ↦ (A.elemCount x : ℝ) / x ^ δ) atTop (𝓝 A₀) := by
  obtain ⟨_, _, _, hηδ, hO⟩ := h
  have ho : (fun x : ℝ ↦ (A.elemCount x : ℝ) - A₀ * x ^ δ) =o[atTop] fun x ↦ x ^ δ :=
    hO.trans_isLittleO (isLittleO_rpow_rpow_atTop hηδ)
  have hzero : Tendsto (fun x : ℝ ↦ ((A.elemCount x : ℝ) - A₀ * x ^ δ) / x ^ δ) atTop (𝓝 0) :=
    ho.tendsto_div_nhds_zero
  have hsub : Tendsto (fun x : ℝ ↦ (A.elemCount x : ℝ) / x ^ δ - A₀) atTop (𝓝 0) := by
    refine hzero.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [sub_div, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hx δ).ne']
  simpa using hsub.add_const A₀

/-- Under Axiom A, there is a uniform error constant `C ≥ 0` on `[1, ∞)` such that
`|N_G(y) - A₀ y^δ| ≤ C y^η` for all `y ≥ 1`. -/
theorem SatisfiesAxiomA.exists_abs_elemCount_sub_le {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η) :
    ∃ C, 0 ≤ C ∧ ∀ y ≥ 1, |(A.elemCount y : ℝ) - A₀ * y ^ δ| ≤ C * y ^ η := by
  obtain ⟨hA₀, hδ, hη0, hηδ, hO⟩ := h
  obtain ⟨c, hc0, hc⟩ := hO.exists_nonneg
  rw [Asymptotics.isBigOWith_iff, eventually_atTop] at hc
  obtain ⟨X, hX⟩ := hc
  set Y : ℝ := max X 1
  set M : ℝ := (A.elemCount Y : ℝ) + A₀ * Y ^ δ
  have hM : 0 ≤ M := by positivity
  refine ⟨max c M, le_max_of_le_left hc0, fun y hy ↦ ?_⟩
  have hy_pow_ge1 : 1 ≤ y ^ η := Real.one_le_rpow hy hη0
  have hy_pow_nonneg : 0 ≤ y ^ η := zero_le_one.trans hy_pow_ge1
  rcases le_or_gt Y y with hYy | hyY
  · have hbound := hX y ((le_max_left X 1).trans hYy)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hy_pow_nonneg] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left c M) hy_pow_nonneg)
  · have hcard : (A.elemCount y : ℝ) ≤ (A.elemCount Y : ℝ) := by
      exact_mod_cast A.elemCount_mono hyY.le
    have hyδ : y ^ δ ≤ Y ^ δ := Real.rpow_le_rpow (zero_le_one.trans hy) hyY.le hδ.le
    have habs : |(A.elemCount y : ℝ) - A₀ * y ^ δ| ≤ M := by
      rw [abs_le]
      have h1 : 0 ≤ (A.elemCount y : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ A₀ * y ^ δ := mul_nonneg hA₀.le (Real.rpow_nonneg (zero_le_one.trans hy) _)
      have h3 : A₀ * y ^ δ ≤ A₀ * Y ^ δ := mul_le_mul_of_nonneg_left hyδ hA₀.le
      constructor <;> linarith
    calc |(A.elemCount y : ℝ) - A₀ * y ^ δ|
        ≤ M := habs
      _ ≤ M * y ^ η := le_mul_of_one_le_right hM hy_pow_ge1
      _ ≤ max c M * y ^ η := mul_le_mul_of_nonneg_right (le_max_right c M) hy_pow_nonneg

/-- Under Axiom A, `N_G(x) = O(x^δ)` as `x → ∞`. -/
theorem SatisfiesAxiomA.elemCount_isBigO_rpow {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η) :
    (fun x : ℝ ↦ (A.elemCount x : ℝ)) =O[atTop] fun x ↦ x ^ δ := by
  obtain ⟨C, hC0, hC⟩ := h.exists_abs_elemCount_sub_le
  obtain ⟨hA₀, _, _, hηδ, _⟩ := h
  refine Asymptotics.IsBigO.of_bound (C + A₀) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hxδ : 0 ≤ x ^ δ := Real.rpow_nonneg hx0 δ
  have hxη : x ^ η ≤ x ^ δ := Real.rpow_le_rpow_of_exponent_le hx hηδ.le
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hxδ]
  have htri : (A.elemCount x : ℝ) ≤
      |(A.elemCount x : ℝ) - A₀ * x ^ δ| + A₀ * x ^ δ := by
    linarith [le_abs_self ((A.elemCount x : ℝ) - A₀ * x ^ δ)]
  calc (A.elemCount x : ℝ)
      ≤ |(A.elemCount x : ℝ) - A₀ * x ^ δ| + A₀ * x ^ δ := htri
    _ ≤ C * x ^ η + A₀ * x ^ δ := by gcongr; exact hC x hx
    _ ≤ C * x ^ δ + A₀ * x ^ δ := by gcongr
    _ = (C + A₀) * x ^ δ := by ring

/-- Under Axiom A, there is a constant `C ≥ 0` such that `N_G(t) ≤ C t^δ` for all `t ≥ 1`. -/
theorem SatisfiesAxiomA.exists_elemCount_le_mul_rpow {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η) :
    ∃ C, 0 ≤ C ∧ ∀ t ≥ 1, (A.elemCount t : ℝ) ≤ C * t ^ δ := by
  obtain ⟨C, hC0, hC⟩ := h.exists_abs_elemCount_sub_le
  obtain ⟨hA₀, _, _, hηδ, _⟩ := h
  refine ⟨C + A₀, by positivity, fun t ht ↦ ?_⟩
  have htη : t ^ η ≤ t ^ δ := Real.rpow_le_rpow_of_exponent_le ht hηδ.le
  have htri : (A.elemCount t : ℝ) ≤ |(A.elemCount t : ℝ) - A₀ * t ^ δ| + A₀ * t ^ δ := by
    linarith [le_abs_self ((A.elemCount t : ℝ) - A₀ * t ^ δ)]
  calc (A.elemCount t : ℝ)
      ≤ |(A.elemCount t : ℝ) - A₀ * t ^ δ| + A₀ * t ^ δ := htri
    _ ≤ C * t ^ η + A₀ * t ^ δ := by gcongr; exact hC t ht
    _ ≤ C * t ^ δ + A₀ * t ^ δ := by gcongr
    _ = (C + A₀) * t ^ δ := by ring

/-- Under Axiom A, the set of prime elements `A.primes` is nonempty. -/
theorem SatisfiesAxiomA.nonempty_primes {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η) :
    A.primes.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hcount : ∀ x ≥ (1 : ℝ), A.elemCount x = 1 := by
    intro x hx
    rw [elemCount_def]
    have heq : A.elemFinset x = {1} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨A.one_mem_elemFinset hx, ?_⟩
      intro g _
      have hsupp : (A.factorization g).support = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p _
        exact Set.notMem_empty p.val (hemp ▸ p.property)
      have hm0 : A.factorization g = 0 := Finsupp.support_eq_empty.mp hsupp
      rw [← A.primeFactorizationHom_factorization g, hm0, ofAdd_zero, map_one]
    rw [heq, Finset.card_singleton]
  have ⟨hA₀, hδ, _⟩ := h
  have htend0 : Tendsto (fun x : ℝ ↦ (A.elemCount x : ℝ) / x ^ δ) atTop (𝓝 0) := by
    have hinv : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x ^ δ) atTop (𝓝 0) :=
      ((tendsto_rpow_atTop hδ).inv_tendsto_atTop).congr fun x ↦ (one_div _).symm
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [hcount x hx, Nat.cast_one]
  exact hA₀.ne' (tendsto_nhds_unique
    (ArithmeticSemigroup.SatisfiesAxiomA.tendsto_elemCount_div_rpow A h) htend0)

/-- Under Axiom A, there exists `q₀ > 1` strictly below every prime norm `|p|` (`p ∈ A.primes`). -/
theorem SatisfiesAxiomA.exists_lower_prime_norm {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η) :
    ∃ q₀ : ℝ, 1 < q₀ ∧ ∀ p ∈ A.primes, q₀ < A.norm p := by
  obtain ⟨p₀, hp₀⟩ := ArithmeticSemigroup.SatisfiesAxiomA.nonempty_primes A h
  let S := A.primeFinset (A.norm p₀)
  have hSne : S.Nonempty := ⟨p₀, A.mem_primeFinset.mpr ⟨hp₀, le_rfl⟩⟩
  let m := S.inf' hSne A.norm
  obtain ⟨p₁, hp₁S, hp₁m⟩ := Finset.exists_mem_eq_inf' hSne A.norm
  have hm1 : 1 < m := by
    change 1 < S.inf' hSne A.norm
    rw [hp₁m]
    exact A.one_lt_norm_prime (A.mem_primeFinset.mp hp₁S).1
  refine ⟨(1 + m) / 2, by linarith, fun p hp ↦ ?_⟩
  by_cases hle : A.norm p ≤ A.norm p₀
  · have hm_le : m ≤ A.norm p :=
      Finset.inf'_le A.norm (A.mem_primeFinset.mpr ⟨hp, hle⟩)
    linarith
  · have hm_le0 : m ≤ A.norm p₀ :=
      Finset.inf'_le A.norm (A.mem_primeFinset.mpr ⟨hp₀, le_rfl⟩)
    linarith

end

end ArithmeticSemigroup

end Structure

/-! ### Canonical Witness: Positive Integers `ℕ+` -/

private lemma pnat_primeFactorizationHom_val
    (m : {n : ℕ+ | (n : ℕ).Prime} →₀ ℕ) :
    ((primeFactorizationHom {n : ℕ+ | (n : ℕ).Prime} (Multiplicative.ofAdd m) : ℕ+) : ℕ) =
      m.prod fun p k ↦ ((p : ℕ+) : ℕ) ^ k := by
  induction m using Finsupp.induction with
  | zero => rfl
  | single_add a b f ha hb ih =>
    rw [ofAdd_add, map_mul, PNat.mul_coe, ih,
      Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
    congr 1
    simp [primeFactorizationHom_apply]

/-- The positive integers `ℕ+` under multiplication form an arithmetic semigroup with primes
`{n : ℕ+ | (n : ℕ).Prime}` and standard norm `|n| = n`. -/
noncomputable def pnatArithmeticSemigroup : ArithmeticSemigroup ℕ+ where
  primes := {n : ℕ+ | (n : ℕ).Prime}
  norm n := (n : ℝ)
  norm_one := by simp
  one_lt_norm_prime {p} hp := Nat.one_lt_cast.mpr (hp : (p : ℕ).Prime).one_lt
  norm_mul f g := by
    change (((f * g : ℕ+) : ℕ) : ℝ) = ((f : ℕ) : ℝ) * ((g : ℕ) : ℝ)
    simp
  finite_norm_le x := by
    let f : ℕ → ℕ+ := fun k ↦ ⟨max k 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right k 1)⟩
    refine Set.Finite.subset ((Finset.Icc 1 ⌊x⌋₊).image f).finite_toSet ?_
    intro n hn
    change ((n : ℕ) : ℝ) ≤ x at hn
    simp only [Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc]
    refine ⟨(n : ℕ), ⟨n.property, Nat.le_floor hn⟩, PNat.eq ?_⟩
    dsimp only [f]
    exact Nat.max_eq_left n.property
  bijective_factorization := by
    classical
    refine ⟨fun m₁_mul m₂_mul heq ↦ ?_, fun n ↦ ?_⟩
    · set m₁ : {n : ℕ+ | (n : ℕ).Prime} →₀ ℕ := m₁_mul.toAdd
      set m₂ : {n : ℕ+ | (n : ℕ).Prime} →₀ ℕ := m₂_mul.toAdd
      have hnat : ((primeFactorizationHom {n : ℕ+ | (n : ℕ).Prime} m₁_mul : ℕ+) : ℕ) =
          ((primeFactorizationHom {n : ℕ+ | (n : ℕ).Prime} m₂_mul : ℕ+) : ℕ) :=
        congrArg PNat.val heq
      have h1' := pnat_primeFactorizationHom_val m₁
      have h2' := pnat_primeFactorizationHom_val m₂
      rw [ofAdd_toAdd] at h1' h2'
      rw [h1', h2'] at hnat
      apply Multiplicative.toAdd.injective
      ext ⟨p, hp⟩
      have hfac := congrArg (fun k : ℕ ↦ k.factorization (p : ℕ)) hnat
      have hfac_prod (m : {n : ℕ+ | (n : ℕ).Prime} →₀ ℕ) :
          (m.prod fun q k ↦ ((q : ℕ+) : ℕ) ^ k).factorization (p : ℕ) = m ⟨p, hp⟩ := by
        induction m using Finsupp.induction with
        | zero => simp
        | single_add a b f ha hb ih =>
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
            Finsupp.prod_single_index
              (h := fun (q : {n : ℕ+ | (n : ℕ).Prime}) (k : ℕ) ↦ ((q : ℕ+) : ℕ) ^ k)
              (pow_zero _)]
          have hne1 : ((a : ℕ+) : ℕ) ^ b ≠ 0 := pow_ne_zero _ a.val.property.ne'
          have hne2 : (f.prod fun q k ↦ ((q : ℕ+) : ℕ) ^ k) ≠ 0 := by
            rw [Finsupp.prod]
            exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ r.val.property.ne'
          rw [Nat.factorization_mul hne1 hne2, FunLike.coe_add, Pi.add_apply, ih,
            Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
            (a.property : ((a : ℕ+) : ℕ).Prime).factorization, Finsupp.single_apply,
            add_apply, Finsupp.single_apply]
          split_ifs with h1 h2 h2
          · ring
          · exact absurd (Subtype.ext (PNat.eq h1)) h2
          · exact absurd (congrArg (fun x : {n : ℕ+ | (n : ℕ).Prime} ↦ ((x : ℕ+) : ℕ)) h2) h1
          · ring
      rw [hfac_prod, hfac_prod] at hfac
      exact hfac
    · let f := (n : ℕ).factorization
      have hq_prime_of_mem : ∀ q ∈ f.support, q.Prime := fun q hq ↦ by
        by_contra hnp
        exact Finsupp.mem_support_iff.mp hq (Nat.factorization_eq_zero_of_not_prime _ hnp)
      let m : {p : ℕ+ | (p : ℕ).Prime} →₀ ℕ :=
        { support := f.support.attach.image fun q ↦
            ⟨⟨q.val, (hq_prime_of_mem q.val q.property).pos⟩, hq_prime_of_mem q.val q.property⟩
          toFun := fun p ↦ f (p : ℕ)
          mem_support_toFun := fun p ↦ by
            simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
              Finsupp.mem_support_iff, f]
            refine ⟨?_, fun hne ↦ ⟨(p : ℕ), hne, rfl⟩⟩
            rintro ⟨q, hq, hqp⟩
            have hval_eq : (p : ℕ) = q :=
              congrArg (fun x : {p : ℕ+ | (p : ℕ).Prime} ↦ ((x : ℕ+) : ℕ)) hqp.symm
            rwa [hval_eq] }
      refine ⟨Multiplicative.ofAdd m, PNat.eq ?_⟩
      rw [pnat_primeFactorizationHom_val]
      have hbij : (m.prod fun p k ↦ ((p : ℕ+) : ℕ) ^ k) = f.prod fun p k ↦ p ^ k := by
        rw [Finsupp.prod, Finsupp.prod]
        refine Finset.prod_bij (fun p _ ↦ (p : ℕ)) ?_ ?_ ?_ fun _ _ ↦ rfl
        · intro p hp
          exact Finsupp.mem_support_iff.mpr ((m.mem_support_toFun p).mp hp)
        · intro p₁ _ p₂ _ h
          exact Subtype.ext (PNat.eq h)
        · intro q hq
          let q' : {p : ℕ+ | (p : ℕ).Prime} :=
            ⟨⟨q, (hq_prime_of_mem q hq).pos⟩, hq_prime_of_mem q hq⟩
          refine ⟨q', ?_, rfl⟩
          exact (m.mem_support_toFun q').mpr ((Finsupp.mem_support_iff (f := f)).mp hq)
      rw [hbij]
      exact Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt n.property)

/-- `pnatArithmeticSemigroup` satisfies Knopfmacher's Axiom A with `A = 1`, `δ = 1`, `η = 0`. -/
theorem satisfiesAxiomA_pnat : pnatArithmeticSemigroup.SatisfiesAxiomA 1 1 0 := by
  refine ⟨zero_lt_one, zero_lt_one, le_rfl, zero_lt_one, ?_⟩
  have hcount : ∀ x ≥ (0 : ℝ), pnatArithmeticSemigroup.elemCount x = ⌊x⌋₊ := by
    intro x hx
    rw [ArithmeticSemigroup.elemCount_def]
    refine Finset.card_eq_of_bijective
      (fun k (_ : k < ⌊x⌋₊) ↦ (⟨k + 1, Nat.succ_pos k⟩ : ℕ+)) ?_ ?_ ?_
    · intro n hn
      have hn_le : ((n : ℕ) : ℝ) ≤ x :=
        (ArithmeticSemigroup.mem_elemFinset (A := pnatArithmeticSemigroup)).mp hn
      have hle : (n : ℕ) ≤ ⌊x⌋₊ := Nat.le_floor hn_le
      have hpos : 1 ≤ (n : ℕ) := n.property
      refine ⟨(n : ℕ) - 1, by omega, PNat.eq ?_⟩
      change (n : ℕ) - 1 + 1 = (n : ℕ)
      omega
    · intro k hk
      refine (ArithmeticSemigroup.mem_elemFinset (A := pnatArithmeticSemigroup)).mpr ?_
      change ((k + 1 : ℕ) : ℝ) ≤ x
      exact (Nat.cast_le.mpr (by omega : k + 1 ≤ ⌊x⌋₊)).trans (Nat.floor_le hx)
    · intro i j _ _ hij
      have hval := congrArg PNat.val hij
      change i + 1 = j + 1 at hval
      omega
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  rw [hcount x hx0, one_mul, Real.rpow_one, Real.rpow_zero, norm_one, mul_one,
    Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hx0))]
  linarith [Nat.lt_floor_add_one x]

end NumberTheory
