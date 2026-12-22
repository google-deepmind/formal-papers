module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Nat.Squarefree

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Squarefree $P$-Smooth Rankin Tail Bounds, Malle Counting Models, and Local Euler Factors

This module establishes multiplicative Euler product identities, Rankin exponential tail bounds on
squarefree $P$-smooth integers, Malle discriminant asymptotic models, and Granville–Koukoulopoulos
local Euler factors:
* **Squarefree $P$-smooth multiplicative weights and Rankin tail bounds**: `Nat.squarefreePrimeSet`,
  `Nat.primeSetFactorCount`, `Nat.squarefreePrimeSetEquiv`, and `Nat.squarefreeSmoothWeight`, with
  linear, twisted quadratic, finite quadratic, and infinite-series Euler product identities together
  with Rankin's exponential lower-tail and upper-tail bounds;
* **Coprime residue-class averages**: `Nat.coprimeResidueAvg`, nonnegativity, and constant-function
  evaluation;
* **Malle counting models and Granville–Koukoulopoulos local Euler factors**: `Real.malleModel` and
  `Real.mallePowModel`, derivative and `atTop` asymptotic dominance / equivalence laws, and
  positivity of the local Euler factors `Real.gkEulerFactor` and `Real.gkEulerFactorAt`.

## Main declarations

- `Nat.squarefreePrimeSet`, `Nat.primeSetFactorCount`, `Nat.squarefreePrimeSetEquiv`,
  `Nat.squarefreeSmoothWeight`, `Nat.sum_squarefreeSmoothWeight`,
  `Nat.tsum_sq_squarefreeSmoothWeight`,
  `Nat.div_prod_sum_sq_squarefreeSmoothWeight_le_exp_of_le`,
  `Nat.div_prod_sum_sq_squarefreeSmoothWeight_le_exp_of_ge`: squarefree $P$-smooth weights, Euler
  products, and exponential Rankin tail bounds
- `Real.malleModel`, `Real.mallePowModel`, `Real.hasDerivAt_malleModel_one`,
  `Real.isLittleO_mallePowModel_of_lt_exp`, `Real.isLittleO_mallePowModel_of_lt_log`,
  `Real.isLittleO_malleModel_of_lt`, `Real.isEquivalent_malleModel_iff`, `Real.gkEulerFactor`,
  `Real.gkEulerFactorAt`, `Nat.coprimeResidueAvg`: Malle asymptotic models, Granville–Koukoulopoulos
  Euler factors, and coprime residue averages

## References

* Xiangyu Wang, *A Short Proof of a Theorem of Pan and Zhang*, arXiv:2609.37508 (2026) (source
  licensed under CC0 1.0).
-/

@[expose] public section

/-! ### Squarefree $P$-Smooth Numbers, Euler Products, and Rankin Tail Bounds -/

namespace Nat

section SquarefreePrimeSet

/-- Finite set $\mathcal{S}_{\mathrm{sf}}(P)$ of squarefree $P$-smooth numbers
$\{\prod_{p \in S} p : S \subseteq P\}$. -/
def squarefreePrimeSet (P : Finset ℕ) : Finset ℕ := P.powerset.image (fun S ↦ ∏ p ∈ S, p)

/-- Explicit definition of `Nat.squarefreePrimeSet`. -/
theorem squarefreePrimeSet_def (P : Finset ℕ) :
    squarefreePrimeSet P = P.powerset.image (fun S ↦ ∏ p ∈ S, p) := rfl

/-- Over the empty prime set, `Nat.squarefreePrimeSet` consists solely of $1$. -/
@[simp, grind =]
theorem squarefreePrimeSet_empty : squarefreePrimeSet ∅ = {1} := by
  simp [squarefreePrimeSet_def]

/-- Number $\omega_P(m) = |m.\mathrm{primeFactors} \cap P|$ of prime factors of $m$ in $P$. -/
def primeSetFactorCount (P : Finset ℕ) (m : ℕ) : ℕ := (m.primeFactors ∩ P).card

/-- Explicit definition of `Nat.primeSetFactorCount`. -/
theorem primeSetFactorCount_def (P : Finset ℕ) (m : ℕ) :
    primeSetFactorCount P m = (m.primeFactors ∩ P).card := rfl

/-- At $m = 0$, `Nat.primeSetFactorCount` vanishes. -/
@[simp, grind =]
theorem primeSetFactorCount_zero (P : Finset ℕ) : primeSetFactorCount P 0 = 0 := by
  simp [primeSetFactorCount_def]

/-- At $m = 1$, `Nat.primeSetFactorCount` vanishes. -/
@[simp, grind =]
theorem primeSetFactorCount_one (P : Finset ℕ) : primeSetFactorCount P 1 = 0 := by
  simp [primeSetFactorCount_def]

/-- For every subset $S \subseteq P$, $\prod_{p \in S} p \in \mathcal{S}_{\mathrm{sf}}(P)$. -/
theorem prod_mem_squarefreePrimeSet {P S : Finset ℕ} (hS : S ⊆ P) :
    (∏ p ∈ S, p) ∈ squarefreePrimeSet P :=
  Finset.mem_image.mpr ⟨S, Finset.mem_powerset.mpr hS, rfl⟩

/-- Injectivity of $S \mapsto \prod_{p \in S} p$ on `P.powerset` when $P$ consists of primes. -/
theorem injOn_prod_powerset {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun S : Finset ℕ ↦ ∏ p ∈ S, p) P.powerset := by
  intro S₁ hS₁ S₂ hS₂ h_eq; dsimp only at h_eq
  rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
  have h1 := Nat.primeFactors_prod (fun p hp ↦ hP p (hS₁ hp))
  have h2 := Nat.primeFactors_prod (fun p hp ↦ hP p (hS₂ hp))
  rw [← h1, ← h2, h_eq]

/-- When every $p \in P$ is prime, $m \in \mathcal{S}_{\mathrm{sf}}(P)$ if and only if $m \neq 0$,
`Squarefree m`, and all prime factors of $m$ belong to $P$. -/
theorem mem_squarefreePrimeSet_iff {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {m : ℕ} :
    m ∈ squarefreePrimeSet P ↔ m ≠ 0 ∧ Squarefree m ∧ ∀ p ∈ m.primeFactors, p ∈ P := by
  refine ⟨fun hm ↦ ?_, fun ⟨_, hm_sq, hm_sub⟩ ↦ Finset.mem_image.mpr
    ⟨m.primeFactors, Finset.mem_powerset.mpr hm_sub, Nat.prod_primeFactors_of_squarefree hm_sq⟩⟩
  rcases Finset.mem_image.mp hm with ⟨S, hS, rfl⟩
  rw [Finset.mem_powerset] at hS
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦ hP p (hS hp)
  refine ⟨Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hS_prime p hp).ne_zero,
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq hpq ↦ coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hS_prime p hp) (hS_prime q hq)).mpr hpq))
      (fun p hp ↦ (hS_prime p hp).squarefree), ?_⟩
  rw [Nat.primeFactors_prod hS_prime]; exact fun p hp ↦ hS hp

/-- Canonical bijection between `P.powerset` and `Nat.squarefreePrimeSet P` when $P$ consists of
primes. -/
def squarefreePrimeSetEquiv (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    P.powerset ≃ squarefreePrimeSet P where
  toFun S := ⟨∏ p ∈ S.val, p, prod_mem_squarefreePrimeSet (Finset.mem_powerset.mp S.property)⟩
  invFun m := ⟨m.val.primeFactors,
    Finset.mem_powerset.mpr ((mem_squarefreePrimeSet_iff hP).mp m.property).2.2⟩
  left_inv S := by
    ext p; simp [Nat.primeFactors_prod (fun q hq ↦ hP q (Finset.mem_powerset.mp S.property hq))]
  right_inv m := Subtype.ext <|
    Nat.prod_primeFactors_of_squarefree ((mem_squarefreePrimeSet_iff hP).mp m.property).2.1

/-- Forward evaluation of `Nat.squarefreePrimeSetEquiv`. -/
@[simp, grind =]
theorem squarefreePrimeSetEquiv_apply {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (S : P.powerset) : (squarefreePrimeSetEquiv P hP S : ℕ) = ∏ p ∈ S.val, p := rfl

/-- Inverse evaluation of `Nat.squarefreePrimeSetEquiv`. -/
@[simp, grind =]
theorem squarefreePrimeSetEquiv_symm_apply {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (m : squarefreePrimeSet P) :
    ((squarefreePrimeSetEquiv P hP).symm m : Finset ℕ) = m.val.primeFactors := rfl

/-- On $\prod_{p \in S} p$ for $S \subseteq P$ with $P$ prime, `Nat.primeSetFactorCount` equals
$|S|$. -/
@[simp]
theorem primeSetFactorCount_prod {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hS : S ⊆ P) :
    primeSetFactorCount P (∏ p ∈ S, p) = S.card := by
  rw [primeSetFactorCount_def, Nat.primeFactors_prod (fun p hp ↦ hP p (hS hp)),
    Finset.inter_eq_left.mpr hS]

/-- Squarefree $P$-smooth multiplicative weight $W_{P, w}(n)$, equal to
$\prod_{p \in n.\mathrm{primeFactors}} w(p)$ if $n \in \mathcal{S}_{\mathrm{sf}}(P)$ and $0$
otherwise. -/
def squarefreeSmoothWeight (P : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n ∈ squarefreePrimeSet P then ∏ p ∈ n.primeFactors, w p else 0

/-- Explicit definition of `Nat.squarefreeSmoothWeight`. -/
theorem squarefreeSmoothWeight_def (P : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) :
    squarefreeSmoothWeight P w n =
      if n ∈ squarefreePrimeSet P then ∏ p ∈ n.primeFactors, w p else 0 := rfl

/-- Evaluation of `Nat.squarefreeSmoothWeight` on $n \in \mathcal{S}_{\mathrm{sf}}(P)$. -/
theorem squarefreeSmoothWeight_of_mem {P : Finset ℕ} {w : ℕ → ℝ} {n : ℕ}
    (hn : n ∈ squarefreePrimeSet P) :
    squarefreeSmoothWeight P w n = ∏ p ∈ n.primeFactors, w p := by
  simp [squarefreeSmoothWeight_def, hn]

/-- Evaluation of `Nat.squarefreeSmoothWeight` outside $\mathcal{S}_{\mathrm{sf}}(P)$. -/
theorem squarefreeSmoothWeight_of_notMem {P : Finset ℕ} {w : ℕ → ℝ} {n : ℕ}
    (hn : n ∉ squarefreePrimeSet P) : squarefreeSmoothWeight P w n = 0 := by
  simp [squarefreeSmoothWeight_def, hn]

/-- Product evaluation of `Nat.squarefreeSmoothWeight` on $\prod_{p \in S} p$ for
$S \subseteq P$. -/
@[simp]
theorem squarefreeSmoothWeight_prod {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (w : ℕ → ℝ) (hS : S ⊆ P) :
    squarefreeSmoothWeight P w (∏ p ∈ S, p) = ∏ p ∈ S, w p := by
  rw [squarefreeSmoothWeight_of_mem (prod_mem_squarefreePrimeSet hS),
    Nat.primeFactors_prod (fun p hp ↦ hP p (hS hp))]

/-- Closure of `Nat.squarefreePrimeSet P` under coprime multiplication. -/
theorem mul_mem_squarefreePrimeSet_of_coprime {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {m n : ℕ} (hm : m ∈ squarefreePrimeSet P) (hn : n ∈ squarefreePrimeSet P)
    (hcop : m.Coprime n) : m * n ∈ squarefreePrimeSet P := by
  rcases (mem_squarefreePrimeSet_iff hP).mp hm with ⟨hm_ne, hm_sq, hm_sub⟩
  rcases (mem_squarefreePrimeSet_iff hP).mp hn with ⟨hn_ne, hn_sq, hn_sub⟩
  rw [mem_squarefreePrimeSet_iff hP]
  refine ⟨mul_ne_zero hm_ne hn_ne, (Nat.squarefree_mul hcop).mpr ⟨hm_sq, hn_sq⟩, ?_⟩
  rw [Nat.primeFactors_mul hm_ne hn_ne]
  exact fun p hp ↦ (Finset.mem_union.mp hp).elim (hm_sub p) (hn_sub p)

/-- Multiplicativity of `Nat.squarefreeSmoothWeight` on coprime elements of
`Nat.squarefreePrimeSet P`. -/
theorem squarefreeSmoothWeight_mul_of_coprime {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (w : ℕ → ℝ) {m n : ℕ} (hm : m ∈ squarefreePrimeSet P) (hn : n ∈ squarefreePrimeSet P)
    (hcop : m.Coprime n) :
    squarefreeSmoothWeight P w (m * n) =
      squarefreeSmoothWeight P w m * squarefreeSmoothWeight P w n := by
  rw [squarefreeSmoothWeight_of_mem (mul_mem_squarefreePrimeSet_of_coprime hP hm hn hcop),
    squarefreeSmoothWeight_of_mem hm, squarefreeSmoothWeight_of_mem hn,
    Nat.primeFactors_mul ((mem_squarefreePrimeSet_iff hP).mp hm).1
      ((mem_squarefreePrimeSet_iff hP).mp hn).1]
  exact Finset.prod_union hcop.disjoint_primeFactors

/-- Linear finite Euler product identity:
$\sum_{n \in \mathcal{S}_{\mathrm{sf}}(P)} W_{P, w}(n) = \prod_{p \in P} (1 + w(p))$. -/
theorem sum_squarefreeSmoothWeight {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (w : ℕ → ℝ) :
    (∑ n ∈ squarefreePrimeSet P, squarefreeSmoothWeight P w n) = ∏ p ∈ P, (1 + w p) := by
  rw [squarefreePrimeSet_def, Finset.sum_image (injOn_prod_powerset hP), Finset.prod_one_add]
  exact Finset.sum_congr rfl fun S hS ↦
    squarefreeSmoothWeight_prod hP w (Finset.mem_powerset.mp hS)

/-- Twisted quadratic finite Euler product identity:
$\sum_{n \in \mathcal{S}_{\mathrm{sf}}(P)} b^{\omega_P(n)} W_{P, w}(n)^2
  = \prod_{p \in P} (1 + b w(p)^2)$. -/
theorem sum_pow_primeSetFactorCount_mul_sq_squarefreeSmoothWeight {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (w : ℕ → ℝ) (b : ℝ) :
    (∑ n ∈ squarefreePrimeSet P,
        b ^ primeSetFactorCount P n * squarefreeSmoothWeight P w n ^ 2) =
      ∏ p ∈ P, (1 + b * w p ^ 2) := by
  rw [squarefreePrimeSet_def, Finset.sum_image (injOn_prod_powerset hP), Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.mem_powerset] at hS
  rw [primeSetFactorCount_prod hP hS, squarefreeSmoothWeight_prod hP w hS,
    ← Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const]

/-- Finite quadratic Euler product identity:
$\sum_{n \in \mathcal{S}_{\mathrm{sf}}(P)} W_{P, w}(n)^2 = \prod_{p \in P} (1 + w(p)^2)$. -/
theorem sum_sq_squarefreeSmoothWeight {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (w : ℕ → ℝ) :
    (∑ n ∈ squarefreePrimeSet P, squarefreeSmoothWeight P w n ^ 2) = ∏ p ∈ P, (1 + w p ^ 2) := by
  simpa only [one_pow, one_mul] using
    sum_pow_primeSetFactorCount_mul_sq_squarefreeSmoothWeight hP w 1

/-- Summability of `fun n : ℕ ↦ squarefreeSmoothWeight P w n ^ 2` (finitely supported on
`Nat.squarefreePrimeSet P`). -/
theorem summable_sq_squarefreeSmoothWeight (P : Finset ℕ) (w : ℕ → ℝ) :
    Summable (fun n : ℕ ↦ squarefreeSmoothWeight P w n ^ 2) :=
  summable_of_ne_finset_zero (s := squarefreePrimeSet P) fun n hn ↦ by
    simp [squarefreeSmoothWeight_of_notMem hn]

/-- Infinite-series quadratic Euler product identity:
$\sum_{n=0}^{\infty} W_{P, w}(n)^2 = \prod_{p \in P} (1 + w(p)^2)$. -/
theorem tsum_sq_squarefreeSmoothWeight {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (w : ℕ → ℝ) :
    (∑' n : ℕ, squarefreeSmoothWeight P w n ^ 2) = ∏ p ∈ P, (1 + w p ^ 2) := by
  rw [tsum_eq_sum (s := squarefreePrimeSet P) fun n hn ↦ by
    simp [squarefreeSmoothWeight_of_notMem hn]]
  exact sum_sq_squarefreeSmoothWeight hP w

private lemma sum_sq_squarefreeSmoothWeight_filter_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (w : ℕ → ℝ) {c : ℝ} (hc0 : 0 < c) (K : ℝ) (q : ℕ → Prop) [DecidablePred q]
    (hq : ∀ n, q n → c ^ K ≤ c ^ (primeSetFactorCount P n : ℝ)) :
    (∑ n ∈ (squarefreePrimeSet P).filter q, squarefreeSmoothWeight P w n ^ 2) ≤
      c ^ (-K) * ∏ p ∈ P, (1 + c * w p ^ 2) := by
  rw [← sum_pow_primeSetFactorCount_mul_sq_squarefreeSmoothWeight hP w c, Finset.mul_sum]
  refine (Finset.sum_le_sum fun n hn ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity)
  have h_rpow : c ^ K ≤ c ^ primeSetFactorCount P n := by
    simpa only [Real.rpow_natCast] using hq n (Finset.mem_filter.mp hn).2
  have h_one : 1 ≤ c ^ (-K) * c ^ primeSetFactorCount P n := by
    rw [show (1 : ℝ) = c ^ (-K) * c ^ K by
      rw [← Real.rpow_add hc0, neg_add_cancel, Real.rpow_zero]]
    exact mul_le_mul_of_nonneg_left h_rpow (Real.rpow_nonneg hc0.le _)
  nlinarith [sq_nonneg (squarefreeSmoothWeight P w n)]

private lemma div_prod_sum_sq_squarefreeSmoothWeight_filter_le_exp {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (w : ℕ → ℝ) {c : ℝ} (hc0 : 0 < c) (K : ℝ) (q : ℕ → Prop)
    [DecidablePred q] (hq : ∀ n, q n → c ^ K ≤ c ^ (primeSetFactorCount P n : ℝ)) :
    (∑ n ∈ (squarefreePrimeSet P).filter q, squarefreeSmoothWeight P w n ^ 2) /
      (∏ p ∈ P, (1 + w p ^ 2)) ≤
      Real.exp (-K * Real.log c + ∑ p ∈ P, (c - 1) * w p ^ 2 / (1 + w p ^ 2)) := by
  have h_prod_pos : 0 < ∏ p ∈ P, (1 + w p ^ 2) := Finset.prod_pos fun _ _ ↦ by positivity
  calc (∑ n ∈ (squarefreePrimeSet P).filter q, squarefreeSmoothWeight P w n ^ 2) /
          (∏ p ∈ P, (1 + w p ^ 2))
    _ ≤ (c ^ (-K) * ∏ p ∈ P, (1 + c * w p ^ 2)) / (∏ p ∈ P, (1 + w p ^ 2)) :=
      div_le_div_of_nonneg_right (sum_sq_squarefreeSmoothWeight_filter_le hP w hc0 K q hq)
        h_prod_pos.le
    _ = c ^ (-K) * ∏ p ∈ P, ((1 + c * w p ^ 2) / (1 + w p ^ 2)) := by
      rw [mul_div_assoc, Finset.prod_div_distrib]
    _ ≤ Real.exp (-K * Real.log c) * ∏ p ∈ P, Real.exp ((c - 1) * w p ^ 2 / (1 + w p ^ 2)) := by
      rw [Real.rpow_def_of_pos hc0, mul_comm (Real.log c)]
      refine mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p _ ↦ ?_) (Real.exp_pos _).le
      have h_den : 1 + w p ^ 2 ≠ 0 := by positivity
      exact (show (1 + c * w p ^ 2) / (1 + w p ^ 2) = (c - 1) * w p ^ 2 / (1 + w p ^ 2) + 1 by
        field_simp [h_den]; ring) ▸ Real.add_one_le_exp _
    _ = Real.exp (-K * Real.log c + ∑ p ∈ P, (c - 1) * w p ^ 2 / (1 + w p ^ 2)) := by
      rw [← Real.exp_sum, ← Real.exp_add]

/-- Rankin unnormalized lower-tail bound: for $0 < b \le 1$ and $K \in \mathbb{R}$,
$\sum_{\omega_P(n) \le K} W_{P, w}(n)^2 \le b^{-K} \prod_{p \in P} (1 + b w(p)^2)$. -/
theorem sum_sq_squarefreeSmoothWeight_le_of_primeSetFactorCount_le {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (w : ℕ → ℝ) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (K : ℝ) :
    (∑ n ∈ (squarefreePrimeSet P).filter (fun n ↦ (primeSetFactorCount P n : ℝ) ≤ K),
        squarefreeSmoothWeight P w n ^ 2) ≤ b ^ (-K) * ∏ p ∈ P, (1 + b * w p ^ 2) :=
  sum_sq_squarefreeSmoothWeight_filter_le hP w hb0 K _ fun _ ↦
    Real.rpow_le_rpow_of_exponent_ge hb0 hb1

/-- Rankin exponential lower-tail bound: for $0 < b \le 1$ and $K \in \mathbb{R}$,
$\frac{\sum_{\omega_P(n) \le K} W_{P, w}(n)^2}{\prod_{p \in P} (1 + w(p)^2)}
  \le \exp(-K \log b + \sum_{p \in P} \frac{(b - 1) w(p)^2}{1 + w(p)^2})$. -/
theorem div_prod_sum_sq_squarefreeSmoothWeight_le_exp_of_le {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (w : ℕ → ℝ) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (K : ℝ) :
    (∑ n ∈ (squarefreePrimeSet P).filter (fun n ↦ (primeSetFactorCount P n : ℝ) ≤ K),
        squarefreeSmoothWeight P w n ^ 2) / (∏ p ∈ P, (1 + w p ^ 2)) ≤
      Real.exp (-K * Real.log b + ∑ p ∈ P, (b - 1) * w p ^ 2 / (1 + w p ^ 2)) :=
  div_prod_sum_sq_squarefreeSmoothWeight_filter_le_exp hP w hb0 K _ fun _ ↦
    Real.rpow_le_rpow_of_exponent_ge hb0 hb1

/-- Rankin unnormalized upper-tail bound: for $1 \le B$ and $K \in \mathbb{R}$,
$\sum_{\omega_P(n) \ge K} W_{P, w}(n)^2 \le B^{-K} \prod_{p \in P} (1 + B w(p)^2)$. -/
theorem sum_sq_squarefreeSmoothWeight_le_of_primeSetFactorCount_ge {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (w : ℕ → ℝ) {B : ℝ} (hB1 : 1 ≤ B) (K : ℝ) :
    (∑ n ∈ (squarefreePrimeSet P).filter (fun n ↦ K ≤ (primeSetFactorCount P n : ℝ)),
        squarefreeSmoothWeight P w n ^ 2) ≤ B ^ (-K) * ∏ p ∈ P, (1 + B * w p ^ 2) :=
  sum_sq_squarefreeSmoothWeight_filter_le hP w (zero_lt_one.trans_le hB1) K _ fun _ ↦
    Real.rpow_le_rpow_of_exponent_le hB1

/-- Rankin exponential upper-tail bound: for $1 \le B$ and $K \in \mathbb{R}$,
$\frac{\sum_{\omega_P(n) \ge K} W_{P, w}(n)^2}{\prod_{p \in P} (1 + w(p)^2)}
  \le \exp(-K \log B + \sum_{p \in P} \frac{(B - 1) w(p)^2}{1 + w(p)^2})$. -/
theorem div_prod_sum_sq_squarefreeSmoothWeight_le_exp_of_ge {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (w : ℕ → ℝ) {B : ℝ} (hB1 : 1 ≤ B) (K : ℝ) :
    (∑ n ∈ (squarefreePrimeSet P).filter (fun n ↦ K ≤ (primeSetFactorCount P n : ℝ)),
        squarefreeSmoothWeight P w n ^ 2) / (∏ p ∈ P, (1 + w p ^ 2)) ≤
      Real.exp (-K * Real.log B + ∑ p ∈ P, (B - 1) * w p ^ 2 / (1 + w p ^ 2)) :=
  div_prod_sum_sq_squarefreeSmoothWeight_filter_le_exp hP w (zero_lt_one.trans_le hB1) K _ fun _ ↦
    Real.rpow_le_rpow_of_exponent_le hB1

end SquarefreePrimeSet

/-! ### Coprime Residue-Class Average -/

/-- Coprime residue-class average
$A(f, q) = \frac{1}{\varphi(q)} \sum_{0 \le r < q,\, \gcd(r, q) = 1} f(r)$. -/
noncomputable def coprimeResidueAvg (f : ℕ → ℝ) (q : ℕ) : ℝ :=
  (q.totient : ℝ)⁻¹ * ∑ r ∈ (Finset.range q).filter (·.Coprime q), f r

/-- Pointwise evaluation of `Nat.coprimeResidueAvg`. -/
@[simp, grind =]
theorem coprimeResidueAvg_apply (f : ℕ → ℝ) (q : ℕ) :
    coprimeResidueAvg f q =
      (q.totient : ℝ)⁻¹ * ∑ r ∈ (Finset.range q).filter (·.Coprime q), f r := rfl

/-- Nonnegativity of `Nat.coprimeResidueAvg` when $f$ is nonnegative on coprime residue classes
modulo $q$. -/
theorem coprimeResidueAvg_nonneg {f : ℕ → ℝ} {q : ℕ}
    (hf : ∀ r ∈ (Finset.range q).filter (·.Coprime q), 0 ≤ f r) :
    0 ≤ coprimeResidueAvg f q :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg hf)

/-- For any constant $c \in \mathbb{R}$ and $0 < q$, `Nat.coprimeResidueAvg (fun _ ↦ c) q = c`. -/
theorem coprimeResidueAvg_const (c : ℝ) {q : ℕ} (hq : 0 < q) :
    coprimeResidueAvg (fun _ ↦ c) q = c := by
  rw [coprimeResidueAvg_apply]
  have hcard : ((Finset.range q).filter (·.Coprime q)).card = q.totient := by
    rw [Nat.totient_eq_card_coprime]; congr 2; ext r; exact Nat.coprime_comm
  have htot_ne : (q.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
  rw [Finset.sum_const, hcard, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ htot_ne, one_mul]

end Nat

/-! ### Malle Counting Models and Granville–Koukoulopoulos Local Euler Factors -/

namespace Real

open Asymptotics Filter

/-- Malle discriminant counting model $M(C, \alpha, X) = C X (\log X)^{\alpha - 1}$. -/
noncomputable def malleModel (C α X : ℝ) : ℝ := C * X * (Real.log X) ^ (α - 1)

/-- Pointwise evaluation of `Real.malleModel`. -/
@[simp, grind =]
theorem malleModel_apply (C α X : ℝ) :
    malleModel C α X = C * X * (Real.log X) ^ (α - 1) := rfl

/-- Two-exponent Malle power model $M_{\mathrm{pow}}(a, b, X) = X^a (\log X)^b$. -/
noncomputable def mallePowModel (a b X : ℝ) : ℝ := X ^ a * (Real.log X) ^ b

/-- Pointwise evaluation of `Real.mallePowModel`. -/
@[simp, grind =]
theorem mallePowModel_apply (a b X : ℝ) :
    mallePowModel a b X = X ^ a * (Real.log X) ^ b := rfl

private lemma malleModel_eq_const_mul_mallePowModel (C α X : ℝ) :
    malleModel C α X = C * mallePowModel 1 (α - 1) X := by
  simp [malleModel_apply, mallePowModel_apply, mul_assoc]

/-- For $1 < X$ and any real exponents $a, b$, $0 < M_{\mathrm{pow}}(a, b, X)$. -/
theorem mallePowModel_pos {a b X : ℝ} (hX : 1 < X) : 0 < mallePowModel a b X :=
  mul_pos (rpow_pos_of_pos (zero_lt_one.trans hX) a) (rpow_pos_of_pos (log_pos hX) b)

/-- For $1 < X$ and any real exponents $a, b$, $M_{\mathrm{pow}}(a, b, X) \neq 0$. -/
theorem mallePowModel_ne_zero {a b X : ℝ} (hX : 1 < X) : mallePowModel a b X ≠ 0 :=
  (mallePowModel_pos hX).ne'

/-- For $0 < C$, $\alpha \in \mathbb{R}$, and $1 < X$, $0 < M(C, \alpha, X)$. -/
theorem malleModel_pos {C : ℝ} (hC : 0 < C) (α : ℝ) {X : ℝ} (hX : 1 < X) :
    0 < malleModel C α X := by
  rw [malleModel_eq_const_mul_mallePowModel]; exact mul_pos hC (mallePowModel_pos hX)

/-- For $C \neq 0$, $\alpha \in \mathbb{R}$, and $1 < X$, $M(C, \alpha, X) \neq 0$. -/
theorem malleModel_ne_zero {C : ℝ} (hC : C ≠ 0) (α : ℝ) {X : ℝ} (hX : 1 < X) :
    malleModel C α X ≠ 0 := by
  rw [malleModel_eq_const_mul_mallePowModel]; exact mul_ne_zero hC (mallePowModel_ne_zero hX)

/-- Derivative of `Real.malleModel 1 α` ($X (\log X)^{\alpha - 1}$) at any $X > 1$. -/
theorem hasDerivAt_malleModel_one (α : ℝ) {X : ℝ} (hX : 1 < X) :
    HasDerivAt (malleModel 1 α)
      ((log X) ^ (α - 1) + (α - 1) * (log X) ^ (α - 2)) X := by
  have hX_pos : 0 < X := zero_lt_one.trans hX
  have hmul : HasDerivAt (fun t : ℝ ↦ t * (log t) ^ (α - 1))
      (1 * (log X) ^ (α - 1) + X * (X⁻¹ * (α - 1) * (log X) ^ (α - 1 - 1))) X :=
    (hasDerivAt_id X).mul ((hasDerivAt_log hX_pos.ne').rpow_const (Or.inl (log_pos hX).ne'))
  have hfn : malleModel 1 α = fun t : ℝ ↦ t * (log t) ^ (α - 1) := by ext t; simp
  have hval : 1 * (log X) ^ (α - 1) + X * (X⁻¹ * (α - 1) * (log X) ^ (α - 1 - 1)) =
      (log X) ^ (α - 1) + (α - 1) * (log X) ^ (α - 2) := by
    rw [show α - 1 - 1 = α - 2 by ring, one_mul, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ hX_pos.ne', one_mul]
  exact hfn ▸ hval ▸ hmul

/-- Explicit `deriv` formula for `Real.malleModel 1 α` at any $X > 1$. -/
theorem deriv_malleModel_one (α : ℝ) {X : ℝ} (hX : 1 < X) :
    deriv (malleModel 1 α) X = (log X) ^ (α - 1) + (α - 1) * (log X) ^ (α - 2) :=
  (hasDerivAt_malleModel_one α hX).deriv

/-- Power dominance for `Real.mallePowModel`: if $a_1 < a_2$, then
`mallePowModel a₁ b₁ =o[atTop] mallePowModel a₂ b₂`. -/
theorem isLittleO_mallePowModel_of_lt_exp {a₁ a₂ : ℝ} (ha : a₁ < a₂) (b₁ b₂ : ℝ) :
    mallePowModel a₁ b₁ =o[atTop] mallePowModel a₂ b₂ := by
  refine isLittleO_of_tendsto' ?_ <|
    (isLittleO_log_rpow_rpow_atTop (b₁ - b₂) (sub_pos.mpr ha)).tendsto_div_nhds_zero.congr' ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX h0
    exact False.elim (mallePowModel_ne_zero hX h0)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    dsimp only [mallePowModel_apply]
    rw [rpow_sub (log_pos hX), rpow_sub (zero_lt_one.trans hX)]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring

/-- Logarithmic-exponent dominance for `Real.mallePowModel`: if $b_1 < b_2$, then
`mallePowModel a b₁ =o[atTop] mallePowModel a b₂`. -/
theorem isLittleO_mallePowModel_of_lt_log (a : ℝ) {b₁ b₂ : ℝ} (hb : b₁ < b₂) :
    mallePowModel a b₁ =o[atTop] mallePowModel a b₂ := by
  refine isLittleO_of_tendsto' ?_ <|
    ((tendsto_rpow_neg_atTop (sub_pos.mpr hb)).comp tendsto_log_atTop).congr' ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX h0
    exact False.elim (mallePowModel_ne_zero hX h0)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    have hXa_ne : X ^ a ≠ 0 := (rpow_pos_of_pos (zero_lt_one.trans hX) a).ne'
    dsimp only [Function.comp_apply, mallePowModel_apply]
    rw [neg_sub, rpow_sub (log_pos hX), mul_div_mul_left _ _ hXa_ne]

/-- If $\alpha' < \alpha$ and $C \neq 0$, then `malleModel C' α' =o[atTop] malleModel C α`. -/
theorem isLittleO_malleModel_of_lt (C' : ℝ) {C α' α : ℝ} (hC : C ≠ 0) (hα : α' < α) :
    malleModel C' α' =o[atTop] malleModel C α := by
  have hmul : (fun X ↦ C' * mallePowModel 1 (α' - 1) X) =o[atTop]
      (fun X ↦ C * mallePowModel 1 (α - 1) X) :=
    ((isLittleO_mallePowModel_of_lt_log 1 (sub_lt_sub_right hα 1)).const_mul_left
      C').const_mul_right hC
  have h1 : malleModel C' α' = fun X ↦ C' * mallePowModel 1 (α' - 1) X :=
    funext (malleModel_eq_const_mul_mallePowModel C' α')
  have h2 : malleModel C α = fun X ↦ C * mallePowModel 1 (α - 1) X :=
    funext (malleModel_eq_const_mul_mallePowModel C α)
  rwa [h1, h2]

/-- For $C_2 \neq 0$, `malleModel C₁ α ~[atTop] malleModel C₂ α` if and only if $C_1 = C_2$. -/
theorem isEquivalent_malleModel_iff {C₁ C₂ : ℝ} (hC₂ : C₂ ≠ 0) (α : ℝ) :
    malleModel C₁ α ~[atTop] malleModel C₂ α ↔ C₁ = C₂ := by
  have hne : ∀ᶠ X in atTop, malleModel C₂ α X ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX using malleModel_ne_zero hC₂ α hX
  rw [isEquivalent_iff_tendsto_one hne]
  have hratio : (malleModel C₁ α / malleModel C₂ α) =ᶠ[atTop] fun _ : ℝ ↦ C₁ / C₂ := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    have hm1 : malleModel 1 α X ≠ 0 := malleModel_ne_zero one_ne_zero α hX
    have hc1 : malleModel C₁ α X = C₁ * malleModel 1 α X := by simp [mul_assoc]
    have hc2 : malleModel C₂ α X = C₂ * malleModel 1 α X := by simp [mul_assoc]
    rw [Pi.div_apply, hc1, hc2, mul_div_mul_right C₁ C₂ hm1]
  rw [tendsto_congr' hratio, tendsto_const_nhds_iff, div_eq_one_iff_eq hC₂]

/-- Granville–Koukoulopoulos local Euler factor
$\mathcal{E}(f, \alpha, p) = (1 + f(p)/p)(1 - 1/p)^{\alpha}$ at $s = 1$. -/
noncomputable def gkEulerFactor (f : ℕ → ℝ) (α : ℝ) (p : ℕ) : ℝ :=
  (1 + f p / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ α

/-- Pointwise evaluation of `Real.gkEulerFactor`. -/
@[simp, grind =]
theorem gkEulerFactor_apply (f : ℕ → ℝ) (α : ℝ) (p : ℕ) :
    gkEulerFactor f α p = (1 + f p / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ α := rfl

/-- For $1 < p$ and $-p < f(p)$, $0 < \mathcal{E}(f, \alpha, p)$. -/
theorem gkEulerFactor_pos {f : ℕ → ℝ} (α : ℝ) {p : ℕ} (hp : 1 < p) (hfp : -(p : ℝ) < f p) :
    0 < gkEulerFactor f α p := by
  have hp_real : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp_real
  rw [gkEulerFactor_apply]
  exact mul_pos (by rw [one_add_div hp_pos.ne']; exact div_pos (by linarith) hp_pos)
    (rpow_pos_of_pos (by rw [sub_pos, div_lt_iff₀ hp_pos, one_mul]; exact hp_real) α)

/-- For any prime $p$ and $0 \le f(p)$, $0 < \mathcal{E}(f, \alpha, p)$. -/
theorem gkEulerFactor_pos_of_prime {f : ℕ → ℝ} (α : ℝ) {p : ℕ} (hp : p.Prime) (hfp : 0 ≤ f p) :
    0 < gkEulerFactor f α p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  exact gkEulerFactor_pos α hp.one_lt (by linarith)

/-- Granville–Koukoulopoulos local Euler factor
$\mathcal{E}_s(f, \alpha, p) = (1 + f(p)/p^s)(1 - 1/p^s)^{\alpha}$ at $s \in \mathbb{R}$. -/
noncomputable def gkEulerFactorAt (f : ℕ → ℝ) (α s : ℝ) (p : ℕ) : ℝ :=
  (1 + f p / (p : ℝ) ^ s) * (1 - 1 / (p : ℝ) ^ s) ^ α

/-- Pointwise evaluation of `Real.gkEulerFactorAt`. -/
@[simp, grind =]
theorem gkEulerFactorAt_apply (f : ℕ → ℝ) (α s : ℝ) (p : ℕ) :
    gkEulerFactorAt f α s p = (1 + f p / (p : ℝ) ^ s) * (1 - 1 / (p : ℝ) ^ s) ^ α := rfl

/-- For $p \neq 0$, `Real.gkEulerFactorAt f α 1 p = Real.gkEulerFactor f α p`. -/
theorem gkEulerFactorAt_one (f : ℕ → ℝ) (α : ℝ) {p : ℕ} (hp : p ≠ 0) :
    gkEulerFactorAt f α 1 p = gkEulerFactor f α p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  rw [gkEulerFactorAt_apply, gkEulerFactor_apply,
    rpow_def_of_pos hp_pos, mul_one, exp_log hp_pos]

/-- For $0 < p$, $p\,\mathcal{E}_1(f, \alpha, p) = (p + f(p))(1 - 1/p)^{\alpha}$. -/
theorem mul_gkEulerFactorAt_one (f : ℕ → ℝ) (α : ℝ) {p : ℕ} (hp : 0 < p) :
    (p : ℝ) * gkEulerFactorAt f α 1 p = ((p : ℝ) + f p) * (1 - 1 / (p : ℝ)) ^ α := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [gkEulerFactorAt_one f α hp.ne', gkEulerFactor_apply, ← mul_assoc, mul_add, mul_one,
    mul_div_cancel₀ _ hp0]

/-- For $1 \le s$, any prime $p$, and $0 \le f(p)$, $0 < \mathcal{E}_s(f, \alpha, p)$. -/
theorem gkEulerFactorAt_pos_of_prime {f : ℕ → ℝ} (α : ℝ) {s : ℝ} (hs : 1 ≤ s)
    {p : ℕ} (hp : p.Prime) (hfp : 0 ≤ f p) : 0 < gkEulerFactorAt f α s p := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hps2 : (2 : ℝ) ≤ (p : ℝ) ^ s :=
    (show (2 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) by simpa only [rpow_one] using hp2).trans
      (rpow_le_rpow_of_exponent_le (by linarith) hs)
  have hps_pos : (0 : ℝ) < (p : ℝ) ^ s := by linarith
  exact mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hfp hps_pos.le))
    (rpow_pos_of_pos (by rw [sub_pos, div_lt_iff₀ hps_pos, one_mul]; linarith) α)

end Real
