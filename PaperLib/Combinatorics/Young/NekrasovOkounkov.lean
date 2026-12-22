module

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.NumberTheory.QSeries.QPochhammerSeries
public import PaperLib.RingTheory.PowerSeries.BinomialEuler
public import TauCeti.Combinatorics.Young.HookLength.Basic

import PaperLib.Combinatorics.Young.NekrasovOkounkovFormula

/-!
# Generalized Euler Products and the Nekrasov--Okounkov Hook-Length Identity

Over any commutative binomial ring $R$, generalized binomial Euler factors
$(1 - X^k)^w \in R\llbracket X \rrbracket$ (`PowerSeries.oneSubXPowBinom`) and their convergent
infinite product $\prod_{k = 1}^\infty (1 - X^k)^w$ (`PowerSeries.eulerPowerSeries`) specialize
`PowerSeries.invOneSubXPowBinomial` and `PowerSeries.eulerProdBinomial` from
`PaperLib.RingTheory.PowerSeries.BinomialEuler` at negated exponents. Specializing $w$ to
nonnegative integers recovers powers of Euler's pentagonal series $(X; X)_\infty^m$, while $w = -1$
recovers the integer partition generating series $\sum_{n = 0}^\infty p(n) X^n$.

Specializing `Nat.Partition.eval_nekrasovOkounkovPoly_eq_coeff_eulerProdBinomial` from
`PaperLib.Combinatorics.Young.NekrasovOkounkovFormula` at $-z$ yields the Nekrasov--Okounkov
hook-length formula over any field $K$ of characteristic zero under standard Lean axioms:
$$\sum_{n = 0}^\infty \left( \sum_{\lambda \vdash n}
  \prod_{h \in \mathcal{H}(\lambda)} \left(1 - \frac{z}{h^2}\right) \right) X^n
  = \prod_{k = 1}^\infty (1 - X^k)^{z - 1}.$$

## Main declarations

- `PowerSeries.oneSubXPowBinom`, `PowerSeries.oneSubXPowBinom_eq_invOneSubXPowBinomial`,
  `PowerSeries.eulerPowerSeries`, `PowerSeries.eulerPowerSeries_eq_eulerProdBinomial`,
  `PowerSeries.hasProd_eulerPowerSeries`: binomial Euler factors $(1 - X^k)^w$, the generalized
  Euler power series $E(w; X) = \prod_{k = 1}^\infty (1 - X^k)^w$, finite-cutoff stabilization,
  functoriality under ring homomorphisms, and infinite-product convergence in the coefficientwise
  topology.
- `PowerSeries.oneSubXPowBinom_zero`, `PowerSeries.oneSubXPowBinom_natCast`,
  `PowerSeries.oneSubXPowBinom_neg_one`, `PowerSeries.eulerPowerSeries_zero`,
  `PowerSeries.eulerPowerSeries_natCast`,
  `PowerSeries.eulerPowerSeries_natCast_eq_pentagonalSeries_pow`,
  `PowerSeries.eulerPowerSeries_neg_one`: specializations at $w = 0$, $w = m \in \mathbb{N}$, and
  $w = -1$.
- `YoungDiagram.hookMultiset`, `Nat.Partition.hookMultiset`: hook-length multisets of Young
  diagrams and integer partitions.
- `YoungDiagram.nekrasov_okounkov_coeff`, `YoungDiagram.nekrasov_okounkov`,
  `Nat.Partition.nekrasov_okounkov`, `Nat.Partition.nekrasov_okounkov_zero`,
  `Nat.Partition.nekrasov_okounkov_one`, `Nat.Partition.nekrasov_okounkov_four_coeff_three`: the
  Nekrasov--Okounkov hook-length identity over any characteristic-zero field together with the
  specializations at $z = 0, 1, 4$.

## References

* Alexander Berkovich, Aritram Dhar, *Finite analogs of partition bias related to hook length
  two and a variant of Sylvester's map*, arXiv:2503.17571 (2025) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators PowerSeries PowerSeries.WithPiTopology

namespace PowerSeries

section EulerPowerSeries

variable {R : Type*} [CommRing R] [BinomialRing R]

/-- The **binomial Euler factor** $E_k(w; X) \in R\llbracket X \rrbracket$ representing
$(1 - X^k)^w$, with $n$-th coefficient $(-1)^{n/k} \binom{w}{n/k}$ when $k \ne 0$ and $k \mid n$,
and $0$ otherwise. -/
noncomputable def oneSubXPowBinom (k : ℕ) (w : R) : R⟦X⟧ :=
  if hk : k = 0 then 0 else invOneSubXPowBinomial k hk (-w)

/-- For $k \ne 0$, `PowerSeries.oneSubXPowBinom k w` coincides with
`PowerSeries.invOneSubXPowBinomial k hk (-w)`. -/
theorem oneSubXPowBinom_eq_invOneSubXPowBinomial {k : ℕ} (hk : k ≠ 0) (w : R) :
    oneSubXPowBinom k w = invOneSubXPowBinomial k hk (-w) := by
  simp [oneSubXPowBinom, hk]

private theorem oneSubXPowBinom_zero_left (w : R) : oneSubXPowBinom 0 w = 0 := by
  simp [oneSubXPowBinom]

/-- Definitional formula for `PowerSeries.oneSubXPowBinom`. -/
theorem oneSubXPowBinom_def (k : ℕ) (w : R) :
    oneSubXPowBinom k w =
      PowerSeries.mk fun n ↦
        if k ≠ 0 ∧ k ∣ n then (-1 : R) ^ (n / k) * Ring.choose w (n / k) else 0 := by
  ext n
  rcases eq_or_ne k 0 with rfl | hk
  · simp [oneSubXPowBinom_zero_left]
  · rw [oneSubXPowBinom_eq_invOneSubXPowBinomial hk, coeff_invOneSubXPowBinomial, coeff_mk]
    by_cases hd : k ∣ n
    · simp only [hd, ↓reduceIte, hk, ne_eq, not_false_eq_true, and_self]
      have hch := Ring.choose_neg' (-w) (n / k)
      rw [neg_neg, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast] at hch
      rw [hch, ← mul_assoc, ← mul_pow]
      ring
    · simp [hk, hd]

/-- Coefficient formula for `PowerSeries.oneSubXPowBinom`. -/
theorem coeff_oneSubXPowBinom (k : ℕ) (w : R) (n : ℕ) :
    coeff n (oneSubXPowBinom k w) =
      if k ≠ 0 ∧ k ∣ n then (-1 : R) ^ (n / k) * Ring.choose w (n / k) else 0 := by
  rw [oneSubXPowBinom_def, coeff_mk]

/-- For $1 \le k$, the constant coefficient of `PowerSeries.oneSubXPowBinom k w` equals $1$. -/
theorem constantCoeff_oneSubXPowBinom {k : ℕ} (hk : 1 ≤ k) (w : R) :
    constantCoeff (oneSubXPowBinom k w) = 1 := by
  rw [oneSubXPowBinom_eq_invOneSubXPowBinomial (Nat.ne_of_gt hk),
    constantCoeff_invOneSubXPowBinomial]

/-- For $1 \le k$, $X^k$ divides `oneSubXPowBinom k w - 1` in $R\llbracket X \rrbracket$. -/
theorem X_pow_dvd_oneSubXPowBinom_sub_one {k : ℕ} (hk : 1 ≤ k) (w : R) :
    X ^ k ∣ oneSubXPowBinom k w - 1 := by
  rw [oneSubXPowBinom_eq_invOneSubXPowBinomial (Nat.ne_of_gt hk)]
  exact X_pow_dvd_invOneSubXPowBinomial_sub_one k (Nat.ne_of_gt hk) (-w)

/-- Ring homomorphisms between binomial commutative rings commute with
`PowerSeries.oneSubXPowBinom`. -/
theorem map_oneSubXPowBinom {S : Type*} [CommRing S] [BinomialRing S] (φ : R →+* S)
    (k : ℕ) (w : R) :
    PowerSeries.map φ (oneSubXPowBinom k w) = oneSubXPowBinom k (φ w) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [oneSubXPowBinom_zero_left]
  · rw [oneSubXPowBinom_eq_invOneSubXPowBinomial hk, oneSubXPowBinom_eq_invOneSubXPowBinomial hk,
      map_invOneSubXPowBinomial, map_neg]

/-- The **generalized Euler power series** $E(w; X) = \prod_{k = 1}^\infty (1 - X^k)^w \in
R\llbracket X \rrbracket$, factored onto `PowerSeries.eulerProdBinomial (fun _ ↦ -w)`. -/
noncomputable def eulerPowerSeries (w : R) : R⟦X⟧ :=
  eulerProdBinomial (fun _ ↦ -w)

/-- `PowerSeries.eulerPowerSeries w` equals `PowerSeries.eulerProdBinomial (fun _ ↦ -w)`. -/
theorem eulerPowerSeries_eq_eulerProdBinomial (w : R) :
    eulerPowerSeries w = eulerProdBinomial (fun _ ↦ -w) := by
  rfl

private theorem prod_Icc_oneSubXPowBinom_eq_prod_range (w : R) (M : ℕ) :
    (∏ k ∈ Finset.Icc 1 M, oneSubXPowBinom k w) =
      ∏ j ∈ Finset.range M,
        invOneSubXPowBinomial (j + 1) (Nat.succ_ne_zero j) (-w) := by
  symm
  refine Finset.prod_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos j, Finset.mem_range.mp hj⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
      by have := Finset.mem_Icc.mp hk; omega⟩)
    (fun j _ ↦ (oneSubXPowBinom_eq_invOneSubXPowBinomial (Nat.succ_ne_zero j) w).symm)

/-- Definitional formula for `PowerSeries.eulerPowerSeries`. -/
theorem eulerPowerSeries_def (w : R) :
    eulerPowerSeries w =
      PowerSeries.mk fun n ↦ PowerSeries.coeff n (∏ k ∈ Finset.Icc 1 n, oneSubXPowBinom k w) := by
  rw [eulerPowerSeries_eq_eulerProdBinomial, eulerProdBinomial_def]
  congr 1
  funext n
  rw [prod_Icc_oneSubXPowBinom_eq_prod_range]

/-- Finite-cutoff stabilization: for $n \le M$, the $n$-th coefficient of
`PowerSeries.eulerPowerSeries w` agrees with that of $\prod_{k = 1}^M E_k(w; X)$. -/
theorem coeff_eulerPowerSeries_eq_of_le (w : R) {n M : ℕ} (hM : n ≤ M) :
    coeff n (eulerPowerSeries w) = coeff n (∏ k ∈ Finset.Icc 1 M, oneSubXPowBinom k w) := by
  rw [eulerPowerSeries_eq_eulerProdBinomial, coeff_eulerProdBinomial_eq_coeff_prod _ hM,
    prod_Icc_oneSubXPowBinom_eq_prod_range]

/-- For $n \le M$, $X^{n + 1}$ divides `eulerPowerSeries w - ∏ k ∈ Finset.Icc 1 M,
oneSubXPowBinom k w`. -/
theorem X_pow_dvd_eulerPowerSeries_sub (w : R) {n M : ℕ} (hM : n ≤ M) :
    X ^ (n + 1) ∣ eulerPowerSeries w - ∏ k ∈ Finset.Icc 1 M, oneSubXPowBinom k w := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, coeff_eulerPowerSeries_eq_of_le w (by omega : m ≤ M), sub_self]

/-- The constant coefficient of `PowerSeries.eulerPowerSeries w` equals $1$. -/
@[simp]
theorem constantCoeff_eulerPowerSeries (w : R) :
    constantCoeff (eulerPowerSeries w) = 1 :=
  constantCoeff_eulerProdBinomial _

/-- Ring homomorphisms between binomial commutative rings commute with
`PowerSeries.eulerPowerSeries`. -/
theorem map_eulerPowerSeries {S : Type*} [CommRing S] [BinomialRing S] (φ : R →+* S) (w : R) :
    PowerSeries.map φ (eulerPowerSeries w) = eulerPowerSeries (φ w) := by
  rw [eulerPowerSeries_eq_eulerProdBinomial, eulerPowerSeries_eq_eulerProdBinomial,
    map_eulerProdBinomial]
  exact congrArg eulerProdBinomial (funext fun _ ↦ map_neg φ w)

/-- Infinite-product convergence: $\prod_{k = 0}^\infty E_{k + 1}(w; X)$ converges to
`PowerSeries.eulerPowerSeries w` in the coefficientwise topology on $R\llbracket X \rrbracket$. -/
theorem hasProd_eulerPowerSeries [TopologicalSpace R] (w : R) :
    HasProd (fun k : ℕ ↦ oneSubXPowBinom (k + 1) w) (eulerPowerSeries w) := by
  have hp := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (g := fun k : ℕ ↦ oneSubXPowBinom (k + 1) w) Finset.range fun n i hi ↦ by
      rw [Finset.mem_range, not_lt] at hi
      exact (pow_dvd_pow (X : R⟦X⟧) (Nat.succ_le_succ hi)).trans
        (X_pow_dvd_oneSubXPowBinom_sub_one (Nat.succ_pos i) w)
  have heq : mk (fun n ↦ coeff n (∏ i ∈ Finset.range n, oneSubXPowBinom (i + 1) w)) =
      eulerPowerSeries w := by
    ext n
    rw [coeff_mk, coeff_eulerPowerSeries_eq_of_le w le_rfl]
    congr 1
    refine Finset.prod_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      (fun _ _ ↦ rfl)
  rwa [heq] at hp

/-- At $w = 0$, the binomial Euler factor `PowerSeries.oneSubXPowBinom k 0` equals $1$ for
$1 \le k$. -/
theorem oneSubXPowBinom_zero {k : ℕ} (hk : 1 ≤ k) :
    oneSubXPowBinom k (0 : R) = 1 := by
  rw [oneSubXPowBinom_eq_invOneSubXPowBinomial (Nat.ne_of_gt hk), neg_zero,
    invOneSubXPowBinomial_zero]

/-- For $1 \le k$ and $m \in \mathbb{N}$, `PowerSeries.oneSubXPowBinom k (m : R)` equals
$(1 - X^k)^m$. -/
theorem oneSubXPowBinom_natCast {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    oneSubXPowBinom k (m : R) = (1 - X ^ k) ^ m := by
  rw [oneSubXPowBinom_eq_invOneSubXPowBinomial (Nat.ne_of_gt hk), invOneSubXPowBinomial_neg_natCast]

/-- For $1 \le k$, $(1 - X^k) \cdot E_k(-1; X) = 1$ in $R\llbracket X \rrbracket$. -/
theorem oneSubXPowBinom_neg_one {k : ℕ} (hk : 1 ≤ k) :
    (1 - X ^ k) * oneSubXPowBinom k (-1 : R) = 1 := by
  rw [oneSubXPowBinom_eq_invOneSubXPowBinomial (Nat.ne_of_gt hk), neg_neg, mul_comm,
    invOneSubXPowBinomial_one]

/-- At $w = 0$, the generalized Euler power series `PowerSeries.eulerPowerSeries 0` equals $1$. -/
@[simp]
theorem eulerPowerSeries_zero : eulerPowerSeries (0 : R) = 1 := by
  rw [eulerPowerSeries_eq_eulerProdBinomial, neg_zero]
  exact eulerProdBinomial_zero

/-- At $w = -1$, `PowerSeries.eulerPowerSeries (-1 : R)` equals the partition generating series
`Nat.Partition.partitionSeries R`. -/
theorem eulerPowerSeries_neg_one :
    eulerPowerSeries (-1 : R) = Nat.Partition.partitionSeries R := by
  ext n
  rw [eulerPowerSeries_eq_eulerProdBinomial, neg_neg, coeff_eulerProdBinomial_one,
    Nat.Partition.coeff_partitionSeries]

private theorem pentagonalSeries_eq_qPochhammerInfSeries (S : Type*) [CommRing S] :
    pentagonalSeries S = qPochhammerInfSeries (X : S⟦X⟧) 1 := by
  let _ : TopologicalSpace S := ⊥
  have _ : DiscreteTopology S := ⟨rfl⟩
  let _ : TopologicalSpace S⟦X⟧ := PowerSeries.WithPiTopology.instTopologicalSpace S
  have h1 := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow S
  have h2 : HasProd (fun k : ℕ ↦ 1 - (X : S⟦X⟧) ^ (k + 1))
      (qPochhammerInfSeries (X : S⟦X⟧) 1) := by
    simpa [pow_one, ← pow_succ'] using
      hasProd_qPochhammerInfSeries (R := S) (X : S⟦X⟧) 1 (by decide)
  ext n
  exact tendsto_nhds_unique
    ((PowerSeries.WithPiTopology.continuous_coeff S n).continuousAt.tendsto.comp h1)
    ((PowerSeries.WithPiTopology.continuous_coeff S n).continuousAt.tendsto.comp h2)

/-- For $m \in \mathbb{N}$, `PowerSeries.eulerPowerSeries (m : R)` equals the $m$-th power of
Euler's pentagonal series `PowerSeries.pentagonalSeries R`. -/
theorem eulerPowerSeries_natCast_eq_pentagonalSeries_pow (m : ℕ) :
    eulerPowerSeries (m : R) = pentagonalSeries R ^ m := by
  have hone : eulerPowerSeries (1 : R) = pentagonalSeries R := by
    have hmul : eulerPowerSeries (1 : R) * Nat.Partition.partitionSeries R = 1 := by
      rw [← eulerPowerSeries_neg_one, eulerPowerSeries_eq_eulerProdBinomial,
        eulerPowerSeries_eq_eulerProdBinomial]
      simpa [Pi.neg_def] using eulerProdBinomial_neg_mul (fun _ : ℕ ↦ (1 : R))
    calc eulerPowerSeries (1 : R)
        = eulerPowerSeries (1 : R) *
            (Nat.Partition.partitionSeries R * pentagonalSeries R) := by
          rw [Nat.Partition.partitionSeries_mul_pentagonalSeries, mul_one]
      _ = (eulerPowerSeries (1 : R) * Nat.Partition.partitionSeries R) *
            pentagonalSeries R := (mul_assoc _ _ _).symm
      _ = pentagonalSeries R := by rw [hmul, one_mul]
  induction m with
  | zero => simp
  | succ m ih =>
    have hfun : (fun _ : ℕ ↦ -((m + 1 : ℕ) : R)) =
        (fun _ : ℕ ↦ -(m : R)) + (fun _ : ℕ ↦ (-1 : R)) := by
      ext _
      simp only [Pi.add_apply, Nat.cast_succ]
      ring
    rw [eulerPowerSeries_eq_eulerProdBinomial, hfun, eulerProdBinomial_add]
    change eulerPowerSeries (m : R) * eulerPowerSeries (1 : R) = _
    rw [ih, hone, pow_succ]

/-- For $m \in \mathbb{N}$, `PowerSeries.eulerPowerSeries (m : R)` equals $(X; X)_\infty^m$. -/
theorem eulerPowerSeries_natCast (m : ℕ) :
    eulerPowerSeries (m : R) = qPochhammerInfSeries (X : R⟦X⟧) 1 ^ m := by
  rw [eulerPowerSeries_natCast_eq_pentagonalSeries_pow, pentagonalSeries_eq_qPochhammerInfSeries]

end EulerPowerSeries

end PowerSeries

/-! ### Hook-length multisets -/

namespace YoungDiagram

/-- The **hook-length multiset** $\mathcal{H}(\mu)$ of a Young diagram `μ`, obtained by mapping
`YoungDiagram.hookLength` over `μ.cells.val`. -/
def hookMultiset (μ : YoungDiagram) : Multiset ℕ :=
  μ.cells.val.map μ.hookLength

/-- Definitional formula for `YoungDiagram.hookMultiset`. -/
theorem hookMultiset_def (μ : YoungDiagram) :
    μ.hookMultiset = μ.cells.val.map μ.hookLength := by
  rfl

/-- Product of `f` over `μ.hookMultiset` equals the `Finset` product over `μ.cells`. -/
theorem prod_hookMultiset {M : Type*} [CommMonoid M] (μ : YoungDiagram) (f : ℕ → M) :
    (μ.hookMultiset.map f).prod = ∏ c ∈ μ.cells, f (μ.hookLength c) := by
  rw [hookMultiset_def, Multiset.map_map, Finset.prod_eq_multiset_prod]
  rfl

end YoungDiagram

namespace Nat.Partition

/-- The **hook-length multiset** $\mathcal{H}(p)$ of an integer partition `p`, defined as
`(YoungDiagram.ofPartition p).hookMultiset`. -/
def hookMultiset {n : ℕ} (p : n.Partition) : Multiset ℕ :=
  (YoungDiagram.ofPartition p).hookMultiset

/-- Definitional formula for `Nat.Partition.hookMultiset`. -/
theorem hookMultiset_def {n : ℕ} (p : n.Partition) :
    p.hookMultiset = (YoungDiagram.ofPartition p).hookMultiset := by
  rfl

end Nat.Partition

/-! ### The Nekrasov--Okounkov hook-length identity -/

namespace YoungDiagram

/-- **Nekrasov--Okounkov hook-length identity (coefficient form)**: for any characteristic-zero
field `K`, any $z \in K$, and every $n \in \mathbb{N}$, the $X^n$ coefficient of
`PowerSeries.eulerPowerSeries (z - 1)` equals
$\sum_{\lambda \vdash n} \prod_{c \in \mu(\lambda)} (1 - z / h_{\mu(\lambda)}(c)^2)$. -/
theorem nekrasov_okounkov_coeff {K : Type*} [Field K] [CharZero K] (z : K) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.eulerPowerSeries (z - 1)) =
      ∑ p : n.Partition, ∏ c ∈ (YoungDiagram.ofPartition p).cells,
        (1 - z / ((YoungDiagram.ofPartition p).hookLength c : K) ^ 2) := by
  have h := Nat.Partition.eval_nekrasovOkounkovPoly_eq_coeff_eulerProdBinomial K n (-z)
  rw [Nat.Partition.eval_nekrasovOkounkovPoly] at h
  have h_exp : (fun _ : ℕ ↦ -z + (1 : K)) = fun _ : ℕ ↦ -(z - 1) := by
    ext _; ring
  rw [h_exp, ← PowerSeries.eulerPowerSeries_eq_eulerProdBinomial] at h
  rw [← h]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun c _ ↦ ?_
  simp only [map_inv₀, map_pow, map_natCast]
  ring

/-- **Nekrasov--Okounkov hook-length identity (power-series form, `YoungDiagram`)**: over any
characteristic-zero field `K` and for any $z \in K$,
$\sum_{n = 0}^\infty \bigl(\sum_{p \vdash n} \prod_{c \in \mu(p)} (1 - z / h(c)^2)\bigr) X^n =
E(z - 1; X)$. -/
theorem nekrasov_okounkov {K : Type*} [Field K] [CharZero K] (z : K) :
    PowerSeries.mk (fun n ↦ ∑ p : n.Partition, ∏ c ∈ (YoungDiagram.ofPartition p).cells,
        (1 - z / ((YoungDiagram.ofPartition p).hookLength c : K) ^ 2)) =
      PowerSeries.eulerPowerSeries (z - 1) := by
  ext n
  rw [PowerSeries.coeff_mk, nekrasov_okounkov_coeff]

end YoungDiagram

namespace Nat.Partition

/-- **Nekrasov--Okounkov hook-length identity (power-series form, `Nat.Partition`)**: over any
characteristic-zero field `K` and for any $z \in K$,
$\sum_{n = 0}^\infty \bigl(\sum_{p \vdash n} \prod_{h \in \mathcal{H}(p)}
(1 - z / h^2)\bigr) X^n = E(z - 1; X)$. -/
theorem nekrasov_okounkov {K : Type*} [Field K] [CharZero K] (z : K) :
    PowerSeries.mk (fun n ↦ ∑ p : n.Partition,
        (p.hookMultiset.map fun h : ℕ ↦ 1 - z / (h : K) ^ 2).prod) =
      PowerSeries.eulerPowerSeries (z - 1) := by
  rw [← YoungDiagram.nekrasov_okounkov z]
  ext n
  simp [Nat.Partition.hookMultiset_def, YoungDiagram.prod_hookMultiset]

/-- Specialization of `Nat.Partition.nekrasov_okounkov` at $z = 0$, recovering the partition
generating series `Nat.Partition.partitionSeries K`. -/
theorem nekrasov_okounkov_zero {K : Type*} [Field K] [CharZero K] :
    PowerSeries.mk (fun n ↦ ∑ p : n.Partition,
        (p.hookMultiset.map fun h : ℕ ↦ 1 - (0 : K) / (h : K) ^ 2).prod) =
      Nat.Partition.partitionSeries K := by
  rw [nekrasov_okounkov (0 : K), zero_sub, PowerSeries.eulerPowerSeries_neg_one]

/-- Specialization of `Nat.Partition.nekrasov_okounkov` at $z = 1$, evaluating to $1$. -/
theorem nekrasov_okounkov_one {K : Type*} [Field K] [CharZero K] :
    PowerSeries.mk (fun n ↦ ∑ p : n.Partition,
        (p.hookMultiset.map fun h : ℕ ↦ 1 - (1 : K) / (h : K) ^ 2).prod) = 1 := by
  rw [nekrasov_okounkov (1 : K), sub_self, PowerSeries.eulerPowerSeries_zero]

/-- Specialization of `Nat.Partition.nekrasov_okounkov` at $z = 4$ and degree $n = 3$: the $X^3$
coefficient equals $5$. -/
theorem nekrasov_okounkov_four_coeff_three {K : Type*} [Field K] [CharZero K] :
    PowerSeries.coeff 3 (PowerSeries.mk (fun n ↦ ∑ p : n.Partition,
        (p.hookMultiset.map fun h : ℕ ↦ 1 - (4 : K) / (h : K) ^ 2).prod)) = 5 := by
  rw [nekrasov_okounkov (4 : K), show (4 : K) - 1 = ((3 : ℕ) : K) by norm_num,
    PowerSeries.eulerPowerSeries_eq_eulerProdBinomial,
    PowerSeries.coeff_eulerProdBinomial_eq_coeff_prod _ (le_refl 3),
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
  simp only [PowerSeries.invOneSubXPowBinomial_neg_natCast]
  have h1 : (1 - (PowerSeries.X : K⟦X⟧) ^ 1) ^ 3 =
      1 - PowerSeries.C (3 : K) * PowerSeries.X +
        PowerSeries.C (3 : K) * PowerSeries.X ^ 2 - PowerSeries.X ^ 3 := by
    rw [map_ofNat]; ring
  have h2 : (1 - (PowerSeries.X : K⟦X⟧) ^ 2) ^ 3 =
      1 - PowerSeries.C (3 : K) * PowerSeries.X ^ 2 +
        PowerSeries.C (3 : K) * PowerSeries.X ^ 4 - PowerSeries.X ^ 6 := by
    rw [map_ofNat]; ring
  have h3 : (1 - (PowerSeries.X : K⟦X⟧) ^ 3) ^ 3 =
      1 - PowerSeries.C (3 : K) * PowerSeries.X ^ 3 +
        PowerSeries.C (3 : K) * PowerSeries.X ^ 6 - PowerSeries.X ^ 9 := by
    rw [map_ofNat]; ring
  rw [h1, h2, h3]
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_sub, map_add,
    PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  norm_num

end Nat.Partition

end
