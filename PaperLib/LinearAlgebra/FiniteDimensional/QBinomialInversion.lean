/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

import Mathlib.FieldTheory.Finiteness
import PaperLib.LinearAlgebra.FiniteDimensional.MatrixRankCount

/-!
# Gaussian Binomial Inversion and Projective Spanning Subset Enumeration

This module develops $q$-binomial inversion over arbitrary commutative rings, Möbius inversion on
the subspace lattice of a finite-dimensional left vector space over a finite division ring, and
the exact enumeration of $s$-element spanning subsets of finite projective spaces, all proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Algebraic $q$-binomial identities and inversion**: the product identity
  $\binom{n}{k}_q \prod_{j=0}^{k-1} (q^{j+1} - 1) = \prod_{j=0}^{k-1} (q^{n-j} - 1)$ over any
  commutative ring, the subset-chain identity
  $\binom{r}{t}_q \binom{t}{u}_q = \binom{r}{u}_q \binom{r - u}{t - u}_q$ ($u \le t \le r$) over
  any commutative semiring, alternating $q$-binomial orthogonality
  $\sum_{d=0}^m (-1)^{m-d} q^{\binom{m-d}{2}} \binom{m}{d}_q = \delta_{m, 0}$, and the Gaussian
  $q$-binomial inversion equivalence.
- **Subspace-lattice Möbius inversion over finite division rings**: locally finite order structure
  on `Submodule F V`, interval orthogonality
  $\sum_{T \in [U, W]} (-1)^{\dim_F W - \dim_F T} q^{\binom{\dim_F W - \dim_F T}{2}} =
  \delta_{U, W}$ for $U \le W$, and Möbius inversion on intervals $[U, W]$ and at $\top = V$.
- **Projective spanning-subset enumeration**: finite-type instance and point count
  $|\mathbb{P}(V)| = \binom{\dim_F V}{1}_q$, the count `Projectivization.spanningSubsetCount` of
  $s$-element spanning subsets of $\mathbb{P}(V)$, its closed alternating $q$-binomial formula,
  dimension invariance, and concrete Fano-plane $\mathbb{P}(\mathbb{F}_2^3)$ witnesses.

## Main definitions

- `Projectivization.spanningSubsetCount`: the number of $s$-element subsets
  $S \subseteq \mathbb{P}(V)$ whose projective span equals $\top = \mathbb{P}(V)$.

## Main results

- `qBinom.mul_prod_pow_sub_one`, `qBinom.mul_qBinom_eq`,
  `qBinom.alternating_sum_pow_choose_two`, `qBinom.inversion`, `qBinom.inversion_iff`: algebraic
  $q$-binomial identities and inversion over commutative semirings and rings.
- `Submodule.instLocallyFiniteOrder`, `Submodule.sum_Icc_neg_one_pow_mul_qBinom`,
  `Submodule.mobius_inversion_interval`, `Submodule.mobius_inversion_top`: subspace-lattice
  Möbius orthogonality and inversion over finite division rings.
- `Projectivization.instFintype`, `Projectivization.card_projectivization_eq_qBinom`,
  `Projectivization.spanningSubsetCount_def`, `Projectivization.spanningSubsetCount_zero`,
  `Projectivization.spanningSubsetCount_eq_of_finrank_eq`,
  `Projectivization.spanningSubsetCount_eq_sum`: projective point count, spanning-subset
  enumeration, and closed inversion formula.
- `Projectivization.spanningSubsetCount_zmod_two_fin_three_three`,
  `Projectivization.spanningSubsetCount_zmod_two_fin_three_two`: Fano-plane
  $\mathbb{P}(\mathbb{F}_2^3)$ witnesses ($28$ spanning triples and $0$ spanning pairs).

## References

- G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius Functions*,
  Z. Wahrscheinlichkeitstheorie und Verwandte Gebiete **2** (1964), 340–368,
  doi:10.1007/bf00531932.
- R. P. Stanley, *Binomial posets, Möbius inversion, and permutation enumeration*,
  J. Combin. Theory Ser. A **20** (1976), 336–356, doi:10.1016/0097-3165(76)90028-5.
- [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012], 2nd ed., Cambridge Studies
  in Advanced Mathematics **49**, Cambridge University Press (2012), ISBN 978-1-107-60262-5.
* Anina Gruica, Antonio Petrillo, Ferdinando Zullo, *The Generalized Random Access Problem for
  Linear Codes*, arXiv:2608.20152 (2026) (source licensed under CC BY 4.0).

## Tags

Gaussian binomial, q-binomial inversion, subspace lattice, Möbius inversion, projective space
-/

public section

namespace qBinom

section QBinomialInversionAlgebra

/-- Over any commutative ring $R$, for all $q \in R$ and $n, k \in \mathbb{N}$,
$\binom{n}{k}_q \prod_{j=0}^{k-1} (q^{j+1} - 1) = \prod_{j=0}^{k-1} (q^{n-j} - 1)$. -/
theorem mul_prod_pow_sub_one {R : Type*} [CommRing R] (q : R) (n k : ℕ) :
    qBinom q n k * (∏ j ∈ Finset.range k, (q ^ (j + 1) - 1)) =
      ∏ j ∈ Finset.range k, (q ^ (n - j) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    calc qBinom q n (k + 1) * ((∏ j ∈ Finset.range k, (q ^ (j + 1) - 1)) * (q ^ (k + 1) - 1))
        = (qBinom q n (k + 1) * (q ^ (k + 1) - 1)) *
            ∏ j ∈ Finset.range k, (q ^ (j + 1) - 1) := by ring
      _ = (qBinom q n k * (q ^ (n - k) - 1)) * ∏ j ∈ Finset.range k, (q ^ (j + 1) - 1) := by
            rw [qBinom_mul_pow_sub_one_ring]
      _ = (qBinom q n k * ∏ j ∈ Finset.range k, (q ^ (j + 1) - 1)) * (q ^ (n - k) - 1) := by ring
      _ = (∏ j ∈ Finset.range k, (q ^ (n - j) - 1)) * (q ^ (n - k) - 1) := by rw [ih]
      _ = ∏ j ∈ Finset.range (k + 1), (q ^ (n - j) - 1) := (Finset.prod_range_succ _ k).symm

private lemma qBinom_mul_qBinom_poly_int {r t u : ℕ} (hut : u ≤ t) (htr : t ≤ r) :
    qBinom (Polynomial.X : Polynomial ℤ) r t * qBinom Polynomial.X t u =
      qBinom Polynomial.X r u * qBinom Polynomial.X (r - u) (t - u) := by
  let X : Polynomial ℤ := Polynomial.X
  let P : ℕ → Polynomial ℤ := fun m ↦ ∏ j ∈ Finset.range m, (X ^ (j + 1) - 1)
  have hP_ne : ∀ m : ℕ, P m ≠ 0 := fun m ↦ by
    rw [Finset.prod_ne_zero_iff]
    intro j _ hzero
    have hev := congrArg (Polynomial.eval (0 : ℤ)) hzero
    simp [X, zero_pow (Nat.succ_ne_zero j)] at hev
  apply mul_right_cancel₀ (mul_ne_zero (hP_ne t) (hP_ne u))
  have hPt : P t = P (t - u) * ∏ j ∈ Finset.range u, (X ^ (t - j) - 1) := by
    dsimp only [P]
    conv_lhs => rw [← Nat.sub_add_cancel hut, Finset.prod_range_add]
    congr 1
    rw [← Finset.prod_range_reflect (fun j ↦ X ^ (t - j) - 1) u]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hju : j < u := Finset.mem_range.mp hj
    have hexp : t - (u - 1 - j) = t - u + j + 1 := by omega
    rw [hexp]
  have hnum :
      (∏ j ∈ Finset.range t, (X ^ (r - j) - 1)) =
        (∏ j ∈ Finset.range u, (X ^ (r - j) - 1)) *
          ∏ j ∈ Finset.range (t - u), (X ^ ((r - u) - j) - 1) := by
    conv_lhs => rw [← Nat.add_sub_of_le hut, Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjt : j < t - u := Finset.mem_range.mp hj
    have h1 : r - (u + j) = (t - u - j) + (r - t) := by omega
    have h2 : (r - u) - j = (t - u - j) + (r - t) := by omega
    rw [h1, ← h2]
  calc (qBinom X r t * qBinom X t u) * (P t * P u)
      = (qBinom X r t * P t) * (qBinom X t u * P u) := by ring
    _ = (∏ j ∈ Finset.range t, (X ^ (r - j) - 1)) *
          (∏ j ∈ Finset.range u, (X ^ (t - j) - 1)) := by
        rw [mul_prod_pow_sub_one, mul_prod_pow_sub_one]
    _ = (∏ j ∈ Finset.range u, (X ^ (r - j) - 1)) *
          (∏ j ∈ Finset.range (t - u), (X ^ ((r - u) - j) - 1)) *
          (∏ j ∈ Finset.range u, (X ^ (t - j) - 1)) := by rw [hnum]
    _ = (qBinom X r u * P u) * (qBinom X (r - u) (t - u) * P (t - u)) *
          (∏ j ∈ Finset.range u, (X ^ (t - j) - 1)) := by
        rw [mul_prod_pow_sub_one, mul_prod_pow_sub_one]
    _ = (qBinom X r u * qBinom X (r - u) (t - u)) *
          ((P (t - u) * ∏ j ∈ Finset.range u, (X ^ (t - j) - 1)) * P u) := by ring
    _ = (qBinom X r u * qBinom X (r - u) (t - u)) * (P t * P u) := by rw [← hPt]

/-- Multiplicative subset-chain identity for Gaussian $q$-binomial coefficients over any
commutative semiring $R$: for all $q \in R$ and $u \le t \le r$,
$\binom{r}{t}_q \binom{t}{u}_q = \binom{r}{u}_q \binom{r - u}{t - u}_q$. -/
theorem mul_qBinom_eq {R : Type*} [CommSemiring R] (q : R) {r t u : ℕ}
    (hut : u ≤ t) (htr : t ≤ r) :
    qBinom q r t * qBinom q t u = qBinom q r u * qBinom q (r - u) (t - u) := by
  have hnat :
      qBinom (Polynomial.X : Polynomial ℕ) r t * qBinom Polynomial.X t u =
        qBinom Polynomial.X r u * qBinom Polynomial.X (r - u) (t - u) := by
    apply Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    let ι : Polynomial ℕ →+* Polynomial ℤ := Polynomial.mapRingHom (Nat.castRingHom ℤ)
    have hX : ι Polynomial.X = Polynomial.X := Polynomial.map_X _
    change ι (qBinom Polynomial.X r t * qBinom Polynomial.X t u) =
      ι (qBinom Polynomial.X r u * qBinom Polynomial.X (r - u) (t - u))
    rw [map_mul, RingHom.map_qBinom, RingHom.map_qBinom, map_mul, RingHom.map_qBinom,
      RingHom.map_qBinom, hX]
    exact qBinom_mul_qBinom_poly_int hut htr
  have hev := congrArg (Polynomial.eval₂RingHom (Nat.castRingHom R) q) hnat
  have hXq : (Polynomial.eval₂RingHom (Nat.castRingHom R) q) Polynomial.X = q :=
    Polynomial.eval₂_X _ _
  rw [map_mul, RingHom.map_qBinom, RingHom.map_qBinom, map_mul, RingHom.map_qBinom,
    RingHom.map_qBinom, hXq] at hev
  exact hev

private lemma sum_neg_one_pow_mul_qBinom {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    ∑ d ∈ Finset.range (m + 1), (-1 : R) ^ d * q ^ (d.choose 2) * qBinom q m d =
      if m = 0 then 1 else 0 := by
  have h := (prod_sub_mul_pow_eq_sum_qBinom (1 : R) (1 : R) q m).symm
  simp only [one_pow, mul_one] at h
  rw [h]
  cases m with
  | zero => simp
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ n)) (by simp)

/-- Alternating $q$-binomial identity over any commutative ring $R$: for all $q \in R$ and
$m \in \mathbb{N}$,
$\sum_{d=0}^m (-1)^{m-d} q^{\binom{m-d}{2}} \binom{m}{d}_q = \delta_{m, 0}$. -/
theorem alternating_sum_pow_choose_two {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    ∑ d ∈ Finset.range (m + 1),
        (-1 : R) ^ (m - d) * q ^ ((m - d).choose 2) * qBinom q m d =
      if m = 0 then 1 else 0 := by
  rw [← sum_neg_one_pow_mul_qBinom q m,
    ← Finset.sum_range_reflect (fun d ↦ (-1 : R) ^ d * q ^ (d.choose 2) * qBinom q m d) (m + 1)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdm : d ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have hsub : m + 1 - 1 - d = m - d := by omega
  rw [hsub, qBinom_symm q hdm]

private lemma sum_range_sum_range_succ_eq {R : Type*} [AddCommMonoid R] (F : ℕ → ℕ → R)
    (r : ℕ) :
    ∑ t ∈ Finset.range (r + 1), ∑ u ∈ Finset.range (t + 1), F t u =
      ∑ u ∈ Finset.range (r + 1), ∑ d ∈ Finset.range (r - u + 1), F (u + d) u := by
  have hcomm :
      ∀ t u : ℕ,
        (t ∈ Finset.range (r + 1) ∧ u ∈ Finset.range (t + 1)) ↔
          (t ∈ Finset.Icc u r ∧ u ∈ Finset.range (r + 1)) := fun t u ↦ by
    simp only [Finset.mem_range, Finset.mem_Icc]
    omega
  rw [Finset.sum_comm' hcomm]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hur : u ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  refine Finset.sum_bij' (fun t _ ↦ t - u) (fun d _ ↦ u + d) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_Icc] at ht
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.sub_le_sub_right ht.2 u
  · intro d hd
    rw [Finset.mem_range, Nat.lt_succ_iff] at hd
    rw [Finset.mem_Icc]
    exact ⟨Nat.le_add_right u d, by omega⟩
  · intro t ht
    exact Nat.add_sub_of_le (Finset.mem_Icc.mp ht).1
  · intro d _
    exact Nat.add_sub_cancel_left u d
  · intro t ht
    rw [Nat.add_sub_of_le (Finset.mem_Icc.mp ht).1]

private lemma sum_range_sub_eq_zero_ite {R : Type*} [Semiring R] (q : R) (h : ℕ → R) (r : ℕ) :
    ∑ u ∈ Finset.range (r + 1),
        (if r - u = 0 then (1 : R) else 0) * (qBinom q r u * h u) =
      h r := by
  have heq :
      (∑ u ∈ Finset.range (r + 1),
        (if r - u = 0 then (1 : R) else 0) * (qBinom q r u * h u)) =
        ∑ u ∈ Finset.range (r + 1), if u = r then qBinom q r u * h u else 0 := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hur : u ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    by_cases hru : u = r
    · subst hru
      simp
    · have hne : r - u ≠ 0 := by omega
      simp [hne, hru]
  rw [heq, Finset.sum_ite_eq']
  simp

/-- **Gaussian $q$-Binomial Inversion Theorem**: over any commutative ring $R$, if
$g(r) = \sum_{t=0}^r \binom{r}{t}_q f(t)$ for all $r \in \mathbb{N}$, then
$f(r) = \sum_{t=0}^r (-1)^{r-t} q^{\binom{r-t}{2}} \binom{r}{t}_q g(t)$ for all
$r \in \mathbb{N}$. -/
theorem inversion {R : Type*} [CommRing R] (q : R) (f g : ℕ → R)
    (hg : ∀ r : ℕ, g r = ∑ t ∈ Finset.range (r + 1), qBinom q r t * f t) (r : ℕ) :
    f r =
      ∑ t ∈ Finset.range (r + 1),
        (-1 : R) ^ (r - t) * q ^ ((r - t).choose 2) * qBinom q r t * g t := by
  symm
  calc ∑ t ∈ Finset.range (r + 1),
        (-1 : R) ^ (r - t) * q ^ ((r - t).choose 2) * qBinom q r t * g t
      = ∑ t ∈ Finset.range (r + 1),
          ∑ u ∈ Finset.range (t + 1),
            (-1 : R) ^ (r - t) * q ^ ((r - t).choose 2) *
              qBinom q r t * (qBinom q t u * f u) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hg t, Finset.mul_sum]
    _ = ∑ u ∈ Finset.range (r + 1),
          ∑ d ∈ Finset.range (r - u + 1),
            (-1 : R) ^ (r - (u + d)) * q ^ ((r - (u + d)).choose 2) *
              qBinom q r (u + d) * (qBinom q (u + d) u * f u) :=
        sum_range_sum_range_succ_eq _ r
    _ = ∑ u ∈ Finset.range (r + 1),
          (∑ d ∈ Finset.range (r - u + 1),
            (-1 : R) ^ ((r - u) - d) * q ^ (((r - u) - d).choose 2) * qBinom q (r - u) d) *
            (qBinom q r u * f u) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hur : u ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hdr : d ≤ r - u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        have hud : u ≤ u + d := Nat.le_add_right u d
        have hudr : u + d ≤ r := by omega
        have hmul := mul_qBinom_eq q hud hudr
        rw [Nat.add_sub_cancel_left] at hmul
        rw [Nat.sub_add_eq]
        calc (-1 : R) ^ (r - u - d) * q ^ ((r - u - d).choose 2) *
              qBinom q r (u + d) * (qBinom q (u + d) u * f u)
            = (-1 : R) ^ (r - u - d) * q ^ ((r - u - d).choose 2) *
                (qBinom q r (u + d) * qBinom q (u + d) u) * f u := by ring
          _ = (-1 : R) ^ (r - u - d) * q ^ ((r - u - d).choose 2) *
                (qBinom q r u * qBinom q (r - u) d) * f u := by rw [hmul]
          _ = (-1 : R) ^ (r - u - d) * q ^ ((r - u - d).choose 2) *
                qBinom q (r - u) d * (qBinom q r u * f u) := by ring
    _ = ∑ u ∈ Finset.range (r + 1),
          (if r - u = 0 then (1 : R) else 0) * (qBinom q r u * f u) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [alternating_sum_pow_choose_two]
    _ = f r := sum_range_sub_eq_zero_ite q f r

/-- **Gaussian $q$-Binomial Inversion Equivalence**: over any commutative ring $R$,
$g(r) = \sum_{t=0}^r \binom{r}{t}_q f(t)$ for all $r \in \mathbb{N}$ if and only if
$f(r) = \sum_{t=0}^r (-1)^{r-t} q^{\binom{r-t}{2}} \binom{r}{t}_q g(t)$ for all
$r \in \mathbb{N}$. -/
theorem inversion_iff {R : Type*} [CommRing R] (q : R) (f g : ℕ → R) :
    (∀ r : ℕ, g r = ∑ t ∈ Finset.range (r + 1), qBinom q r t * f t) ↔
      (∀ r : ℕ, f r = ∑ t ∈ Finset.range (r + 1),
        (-1 : R) ^ (r - t) * q ^ ((r - t).choose 2) * qBinom q r t * g t) := by
  refine ⟨inversion q f g, fun hf r ↦ ?_⟩
  symm
  calc ∑ t ∈ Finset.range (r + 1), qBinom q r t * f t
      = ∑ t ∈ Finset.range (r + 1),
          ∑ u ∈ Finset.range (t + 1),
            qBinom q r t *
              ((-1 : R) ^ (t - u) * q ^ ((t - u).choose 2) * qBinom q t u * g u) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hf t, Finset.mul_sum]
    _ = ∑ u ∈ Finset.range (r + 1),
          ∑ d ∈ Finset.range (r - u + 1),
            qBinom q r (u + d) *
              ((-1 : R) ^ ((u + d) - u) * q ^ (((u + d) - u).choose 2) *
                qBinom q (u + d) u * g u) :=
        sum_range_sum_range_succ_eq _ r
    _ = ∑ u ∈ Finset.range (r + 1),
          (∑ d ∈ Finset.range (r - u + 1),
            (-1 : R) ^ d * q ^ (d.choose 2) * qBinom q (r - u) d) *
            (qBinom q r u * g u) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hur : u ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hdr : d ≤ r - u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        have hud : u ≤ u + d := Nat.le_add_right u d
        have hudr : u + d ≤ r := by omega
        have hmul := mul_qBinom_eq q hud hudr
        rw [Nat.add_sub_cancel_left] at hmul ⊢
        calc qBinom q r (u + d) *
              ((-1 : R) ^ d * q ^ (d.choose 2) * qBinom q (u + d) u * g u)
            = (-1 : R) ^ d * q ^ (d.choose 2) *
                (qBinom q r (u + d) * qBinom q (u + d) u) * g u := by ring
          _ = (-1 : R) ^ d * q ^ (d.choose 2) *
                (qBinom q r u * qBinom q (r - u) d) * g u := by rw [hmul]
          _ = (-1 : R) ^ d * q ^ (d.choose 2) * qBinom q (r - u) d * (qBinom q r u * g u) := by
              ring
    _ = ∑ u ∈ Finset.range (r + 1),
          (if r - u = 0 then (1 : R) else 0) * (qBinom q r u * g u) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [sum_neg_one_pow_mul_qBinom]
    _ = g r := sum_range_sub_eq_zero_ite q g r

end QBinomialInversionAlgebra

end qBinom

section SubspaceMobiusInversion

namespace Submodule

noncomputable section

/-- Locally finite order structure on the subspace lattice of a finite-dimensional left vector
space over a finite division ring. -/
scoped instance instLocallyFiniteOrder {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    LocallyFiniteOrder (Submodule F V) := by
  classical
  have : Finite V := Module.finite_of_finite F
  let _ : Fintype (Submodule F V) := Fintype.ofFinite (Submodule F V)
  exact Fintype.toLocallyFiniteOrder

end

/-- **Subspace-Lattice Interval Orthogonality**: for nested subspaces $U \le W \le V$ of a
finite-dimensional left vector space $V$ over a finite division ring $F$ of cardinality
$q = \mathrm{Nat.card}\, F$ and any commutative ring $R$,
$\sum_{T \in [U, W]} (-1)^{\dim_F W - \dim_F T} q^{\binom{\dim_F W - \dim_F T}{2}} =
\delta_{U, W}$. -/
theorem sum_Icc_neg_one_pow_mul_qBinom {F V R : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [CommRing R]
    (U W : Submodule F V) (hUW : U ≤ W) :
    ∑ T ∈ Finset.Icc U W,
        (-1 : R) ^ (Module.finrank F W - Module.finrank F T) *
          (Nat.card F : R) ^ ((Module.finrank F W - Module.finrank F T).choose 2) =
      if U = W then 1 else 0 := by
  classical
  have : Finite V := Module.finite_of_finite F
  let _ : Fintype V := Fintype.ofFinite V
  have hdimUW : Module.finrank F U ≤ Module.finrank F W := Submodule.finrank_mono hUW
  set m : ℕ := Module.finrank F W - Module.finrank F U
  have hmaps :
      Set.MapsTo (fun T : Submodule F V ↦ Module.finrank F T - Module.finrank F U)
        (Finset.Icc U W : Set (Submodule F V)) (Finset.range (m + 1) : Set ℕ) := by
    intro T hT
    rw [Finset.mem_coe, Finset.mem_Icc] at hT
    have hTW : Module.finrank F T ≤ Module.finrank F W := Submodule.finrank_mono hT.2
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.sub_le_sub_right hTW _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
    (fun T : Submodule F V ↦
      (-1 : R) ^ (Module.finrank F W - Module.finrank F T) *
        (Nat.card F : R) ^ ((Module.finrank F W - Module.finrank F T).choose 2))]
  have hfib :
      (∑ d ∈ Finset.range (m + 1),
        ∑ T ∈ (Finset.Icc U W).filter
            (fun T : Submodule F V ↦ Module.finrank F T - Module.finrank F U = d),
          (-1 : R) ^ (Module.finrank F W - Module.finrank F T) *
            (Nat.card F : R) ^ ((Module.finrank F W - Module.finrank F T).choose 2)) =
        ∑ d ∈ Finset.range (m + 1),
          (-1 : R) ^ (m - d) * (Nat.card F : R) ^ ((m - d).choose 2) *
            qBinom (Nat.card F : R) m d := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hconst :
        (∑ T ∈ (Finset.Icc U W).filter
            (fun T : Submodule F V ↦ Module.finrank F T - Module.finrank F U = d),
          (-1 : R) ^ (Module.finrank F W - Module.finrank F T) *
            (Nat.card F : R) ^ ((Module.finrank F W - Module.finrank F T).choose 2)) =
          ((Finset.Icc U W).filter
              (fun T : Submodule F V ↦ Module.finrank F T - Module.finrank F U = d)).card •
            ((-1 : R) ^ (m - d) * (Nat.card F : R) ^ ((m - d).choose 2)) := by
      rw [← Finset.sum_const]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hT
      have hUT : Module.finrank F U ≤ Module.finrank F T := Submodule.finrank_mono hT.1.1
      have hTW : Module.finrank F T ≤ Module.finrank F W := Submodule.finrank_mono hT.1.2
      have hsub : Module.finrank F W - Module.finrank F T = m - d := by omega
      rw [hsub]
    rw [hconst, nsmul_eq_mul]
    have hcard_fib :
        ((Finset.Icc U W).filter
            (fun T : Submodule F V ↦ Module.finrank F T - Module.finrank F U = d)).card =
          qBinom (Nat.card F) m d := by
      rw [← natCard_le_and_le_and_finrank_eq hUW d, Nat.card_eq_fintype_card,
        ← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun T ↦ ⟨T.val, ?_⟩, fun b ↦ ⟨b.val, ?_⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
      · have hT := Finset.mem_filter.mp T.property
        have hIcc := Finset.mem_Icc.mp hT.1
        have hUT : Module.finrank F U ≤ Module.finrank F T.val := Submodule.finrank_mono hIcc.1
        exact ⟨hIcc.1, hIcc.2, by omega⟩
      · obtain ⟨hb1, hb2, hb3⟩ := b.property
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hb2⟩, by omega⟩
    have hcast :
        ((qBinom (Nat.card F) m d : ℕ) : R) = qBinom (Nat.card F : R) m d := by
      simpa using RingHom.map_qBinom (Nat.castRingHom R) (Nat.card F) m d
    rw [hcard_fib, hcast, mul_comm]
  rw [hfib, qBinom.alternating_sum_pow_choose_two]
  have hiff : m = 0 ↔ U = W := by
    refine ⟨fun hm ↦ ?_, fun h ↦ by dsimp only [m]; rw [h, Nat.sub_self]⟩
    have hdim_eq : Module.finrank F U = Module.finrank F W := by omega
    exact Submodule.eq_of_le_of_finrank_eq hUW hdim_eq
  simp only [hiff]

/-- **Subspace-Lattice Möbius Inversion on an Interval**: let $V$ be a finite-dimensional left
vector space over a finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\, F$, let $R$ be
a commutative ring, and let $U \le W \le V$ be subspaces. If $f, g : \mathrm{Submodule}\, F\, V
\to R$ satisfy $g(T) = \sum_{S \in [U, T]} f(S)$ for all $T \in [U, W]$, then
$f(W) = \sum_{T \in [U, W]} (-1)^{\dim_F W - \dim_F T} q^{\binom{\dim_F W - \dim_F T}{2}} g(T)$.
-/
theorem mobius_inversion_interval {F V R : Type*} [DivisionRing F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] [CommRing R] (f g : Submodule F V → R)
    {U W : Submodule F V} (hUW : U ≤ W)
    (hg : ∀ T ∈ Finset.Icc U W, g T = ∑ S ∈ Finset.Icc U T, f S) :
    f W =
      ∑ T ∈ Finset.Icc U W,
        (-1 : R) ^ (Module.finrank F W - Module.finrank F T) *
          (Nat.card F : R) ^ ((Module.finrank F W - Module.finrank F T).choose 2) * g T := by
  classical
  symm
  let μ : Submodule F V → Submodule F V → R := fun T B ↦
    (-1 : R) ^ (Module.finrank F B - Module.finrank F T) *
      (Nat.card F : R) ^ ((Module.finrank F B - Module.finrank F T).choose 2)
  change ∑ T ∈ Finset.Icc U W, μ T W * g T = f W
  have hsub :
      ∑ T ∈ Finset.Icc U W, μ T W * g T =
        ∑ T ∈ Finset.Icc U W, ∑ S ∈ Finset.Icc U T, μ T W * f S := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [hg T hT, Finset.mul_sum]
  have hcomm :
      ∀ T S : Submodule F V,
        (T ∈ Finset.Icc U W ∧ S ∈ Finset.Icc U T) ↔
          (T ∈ Finset.Icc S W ∧ S ∈ Finset.Icc U W) := fun T S ↦ by
    simp only [Finset.mem_Icc]
    exact ⟨fun ⟨⟨_, hTW⟩, ⟨hUS, hST⟩⟩ ↦ ⟨⟨hST, hTW⟩, ⟨hUS, hST.trans hTW⟩⟩,
      fun ⟨⟨hST, hTW⟩, ⟨hUS, _⟩⟩ ↦ ⟨⟨hUS.trans hST, hTW⟩, ⟨hUS, hST⟩⟩⟩
  rw [hsub, Finset.sum_comm' hcomm]
  have hinner :
      (∑ S ∈ Finset.Icc U W, ∑ T ∈ Finset.Icc S W, μ T W * f S) =
        ∑ S ∈ Finset.Icc U W, if S = W then f W else 0 := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hSW : S ≤ W := (Finset.mem_Icc.mp hS).2
    rw [← Finset.sum_mul, sum_Icc_neg_one_pow_mul_qBinom S W hSW]
    split_ifs with h1
    · subst h1
      exact one_mul _
    · exact zero_mul _
  rw [hinner, Finset.sum_ite_eq']
  simp [hUW]

/-- **Subspace-Lattice Möbius Inversion at Top**: let $V$ be a finite-dimensional left vector
space over a finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\, F$, and let $R$ be a
commutative ring. If $f, g : \mathrm{Submodule}\, F\, V \to R$ satisfy
$g(T) = \sum_{S \in [\bot, T]} f(S)$ for all subspaces $T \le V$, then
$f(\top) = \sum_{T \in [\bot, \top]} (-1)^{\dim_F V - \dim_F T}
q^{\binom{\dim_F V - \dim_F T}{2}} g(T)$. -/
theorem mobius_inversion_top {F V R : Type*} [DivisionRing F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] [CommRing R] (f g : Submodule F V → R)
    (hg : ∀ T : Submodule F V, g T = ∑ S ∈ Finset.Icc (⊥ : Submodule F V) T, f S) :
    f ⊤ =
      ∑ T ∈ Finset.Icc (⊥ : Submodule F V) ⊤,
        (-1 : R) ^ (Module.finrank F V - Module.finrank F T) *
          (Nat.card F : R) ^ ((Module.finrank F V - Module.finrank F T).choose 2) * g T := by
  have h := mobius_inversion_interval f g (bot_le : (⊥ : Submodule F V) ≤ ⊤) fun T _ ↦ hg T
  simpa only [finrank_top] using h

end Submodule

end SubspaceMobiusInversion

section ProjectiveSpanningCount

namespace Projectivization

open scoped LinearAlgebra.Projectivization Submodule

noncomputable section

/-- Canonical finite-type instance on `Projectivization F V` when $F$ is a finite division ring
and $V$ is a finite-dimensional left $F$-vector space. -/
scoped instance instFintype {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    Fintype (Projectivization F V) := by
  let _ : Finite V := Module.finite_of_finite F
  have : Finite (ℙ F V) := Projectivization.finite_of_finite F V
  exact Fintype.ofFinite (Projectivization F V)

end

private lemma card_filter_mem_projectivization {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (T : Submodule F V)
    [DecidablePred fun x : Projectivization F V ↦ x ∈ T.projectivization] :
    (Finset.univ.filter (fun x : Projectivization F V ↦ x ∈ T.projectivization)).card =
      qBinom (Fintype.card F) (Module.finrank F T) 1 := by
  classical
  rw [Finset.filter_congr_decidable]
  have : Finite V := Module.finite_of_finite F
  let _ : Fintype V := Fintype.ofFinite V
  rw [← Fintype.card_subtype]
  let e : { x : Projectivization F V // x ∈ T.projectivization } ≃
      { H : Submodule F V // H ≤ T ∧ Module.finrank F H = 1 } :=
    { toFun := fun x ↦
        ⟨x.val.submodule, (Submodule.mem_projectivization_iff_submodule_le T x.val).mp x.property,
          x.val.finrank_submodule⟩
      invFun := fun H ↦
        ⟨Projectivization.mk'' H.val H.property.2,
          (Submodule.mem_projectivization_iff_submodule_le T _).mpr
            (by rw [Projectivization.submodule_mk'']; exact H.property.1)⟩
      left_inv := fun x ↦ Subtype.ext (Projectivization.mk''_submodule x.val)
      right_inv := fun H ↦ Subtype.ext (Projectivization.submodule_mk'' H.val H.property.2) }
  rw [Fintype.card_congr e, Fintype.card_subtype, Submodule.card_le_and_finrank_eq T 1]

/-- Over a finite division ring $F$ of cardinality $q = |F|$, the number of points in the
projectivization $\mathbb{P}(V)$ of a finite-dimensional left $F$-vector space $V$ is
$\binom{\dim_F V}{1}_q$. -/
theorem card_projectivization_eq_qBinom {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    Fintype.card (Projectivization F V) = qBinom (Fintype.card F) (Module.finrank F V) 1 := by
  classical
  have huniv :
      (Finset.univ : Finset (Projectivization F V)) =
        Finset.univ.filter
          (fun x : Projectivization F V ↦ x ∈ (⊤ : Submodule F V).projectivization) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
    rw [Submodule.mem_projectivization_iff_submodule_le]
    exact le_top
  rw [← Finset.card_univ, huniv, card_filter_mem_projectivization (⊤ : Submodule F V), finrank_top]

/-- The number of $s$-element subsets $S \subseteq \mathbb{P}(V)$ whose projective span equals
the entire projective space $\mathbb{P}(V)$. -/
noncomputable def spanningSubsetCount (F V : Type*) [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (s : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun S : Finset (Projectivization F V) ↦
    S.card = s ∧ Subspace.span (S : Set (Projectivization F V)) = ⊤)).card

/-- Definitional unfolding of `Projectivization.spanningSubsetCount`. -/
theorem spanningSubsetCount_def (F V : Type*) [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (s : ℕ)
    [DecidablePred fun S : Finset (Projectivization F V) ↦
      S.card = s ∧ Subspace.span (S : Set (Projectivization F V)) = ⊤] :
    spanningSubsetCount F V s =
      (Finset.univ.filter (fun S : Finset (Projectivization F V) ↦
        S.card = s ∧ Subspace.span (S : Set (Projectivization F V)) = ⊤)).card := by
  classical
  rw [spanningSubsetCount, Finset.filter_congr_decidable]

/-- For $s = 0$, the empty subset spans $\mathbb{P}(V)$ if and only if $\dim_F V = 0$; hence
`Projectivization.spanningSubsetCount F V 0` equals $1$ when $\dim_F V = 0$ and $0$ otherwise. -/
@[simp]
theorem spanningSubsetCount_zero (F V : Type*) [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    spanningSubsetCount F V 0 = if Module.finrank F V = 0 then 1 else 0 := by
  classical
  rw [spanningSubsetCount_def]
  have htop_iff : (⊥ : Subspace F V) = ⊤ ↔ Module.finrank F V = 0 := by
    rw [← Subspace.submodule.injective.eq_iff, Subspace.submodule.map_bot,
      Subspace.submodule.map_top]
    refine ⟨fun hbot ↦ ?_, fun hdim ↦ ?_⟩
    · rw [← finrank_top F V, ← hbot, finrank_bot]
    · have : Subsingleton V := Module.finrank_zero_iff.mp hdim
      exact Subsingleton.elim _ _
  split_ifs with hdim
  · have hbot : (⊥ : Subspace F V) = ⊤ := htop_iff.mpr hdim
    have heq :
        Finset.univ.filter (fun S : Finset (Projectivization F V) ↦
          S.card = 0 ∧ Subspace.span (S : Set (Projectivization F V)) = ⊤) = {∅} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨hS, _⟩ ↦ Finset.card_eq_zero.mp hS, fun h ↦ ?_⟩
      subst h
      simp [hbot]
    rw [heq, Finset.card_singleton]
  · have hne : (⊥ : Subspace F V) ≠ ⊤ := fun h ↦ hdim (htop_iff.mp h)
    have heq :
        Finset.univ.filter (fun S : Finset (Projectivization F V) ↦
          S.card = 0 ∧ Subspace.span (S : Set (Projectivization F V)) = ⊤) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro S _ ⟨hS, hspan⟩
      obtain rfl : S = ∅ := Finset.card_eq_zero.mp hS
      simp only [Finset.coe_empty, Subspace.span_empty] at hspan
      exact hne hspan
    rw [heq, Finset.card_empty]

private lemma card_filter_span_le_projectivization {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (T : Submodule F V) (s : ℕ)
    [DecidablePred fun S : Finset (Projectivization F V) ↦
      S.card = s ∧ (Subspace.span (S : Set (Projectivization F V))).submodule ≤ T] :
    (Finset.univ.filter (fun S : Finset (Projectivization F V) ↦
      S.card = s ∧ (Subspace.span (S : Set (Projectivization F V))).submodule ≤ T)).card =
      (qBinom (Fintype.card F) (Module.finrank F T) 1).choose s := by
  classical
  rw [Finset.filter_congr_decidable]
  let P : Finset (Projectivization F V) :=
    Finset.univ.filter (fun x : Projectivization F V ↦ x ∈ T.projectivization)
  have heq :
      Finset.univ.filter (fun S : Finset (Projectivization F V) ↦
        S.card = s ∧ (Subspace.span (S : Set (Projectivization F V))).submodule ≤ T) =
        P.powersetCard s := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_iff, P]
    rw [and_comm (a := S.card = s)]
    refine and_congr ?_ Iff.rfl
    have hle :
        (Subspace.span (S : Set (Projectivization F V))).submodule ≤ T ↔
          Subspace.span (S : Set (Projectivization F V)) ≤ T.projectivization := by
      conv_lhs => rw [← Subspace.submodule.apply_symm_apply T]
      exact Subspace.submodule.le_iff_le
    rw [hle, Subspace.span_le_subspace_iff]
    rfl
  rw [heq, Finset.card_powersetCard, card_filter_mem_projectivization T]

/-- **Projective Spanning-Subset Enumeration Formula**: over a finite division ring $F$ of
cardinality $q = |F|$, for any finite-dimensional left $F$-vector space $V$ of dimension
$n = \dim_F V$ and any $s \in \mathbb{N}$, the number of $s$-element subsets of $\mathbb{P}(V)$
spanning $\mathbb{P}(V)$ satisfies
\[
  \mathrm{spanningSubsetCount}(F, V, s)
  = \sum_{t=0}^n (-1)^{n-t} q^{\binom{n-t}{2}} \binom{n}{t}_q \binom{\binom{t}{1}_q}{s}
\]
in $\mathbb{Z}$. -/
theorem spanningSubsetCount_eq_sum (F V : Type*) [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (s : ℕ) :
    ((spanningSubsetCount F V s : ℕ) : ℤ) =
      ∑ t ∈ Finset.range (Module.finrank F V + 1),
        (-1 : ℤ) ^ (Module.finrank F V - t) *
          (Fintype.card F : ℤ) ^ ((Module.finrank F V - t).choose 2) *
          (qBinom (Fintype.card F) (Module.finrank F V) t : ℤ) *
          ((qBinom (Fintype.card F) t 1).choose s : ℤ) := by
  classical
  have : Finite V := Module.finite_of_finite F
  let _ : Fintype V := Fintype.ofFinite V
  let f : Submodule F V → ℤ := fun T ↦
    ((Finset.univ.filter (fun S : Finset (Projectivization F V) ↦
      S.card = s ∧ (Subspace.span (S : Set (Projectivization F V))).submodule = T)).card : ℤ)
  let g : Submodule F V → ℤ := fun T ↦
    ((qBinom (Fintype.card F) (Module.finrank F T) 1).choose s : ℤ)
  -- Step 1: Verify the top value `f ⊤` and the lower-sum relation `g T = ∑ W ∈ [⊥, T], f W`.
  have hf_top : f ⊤ = ((spanningSubsetCount F V s : ℕ) : ℤ) := by
    dsimp only [f]
    rw [spanningSubsetCount_def]
    congr 2
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr Iff.rfl ?_
    rw [← Subspace.submodule.map_top]
    exact Subspace.submodule.injective.eq_iff
  have hg : ∀ T : Submodule F V, g T = ∑ W ∈ Finset.Icc (⊥ : Submodule F V) T, f W := fun T ↦ by
    dsimp only [g, f]
    rw [← Nat.cast_sum, Nat.cast_inj, ← card_filter_span_le_projectivization T s,
      Finset.card_eq_sum_card_fiberwise
        (f := fun S : Finset (Projectivization F V) ↦
          (Subspace.span (S : Set (Projectivization F V))).submodule)
        (t := Finset.Icc (⊥ : Submodule F V) T) (fun S hS ↦ by
          rw [Finset.mem_coe, Finset.mem_filter] at hS
          exact Finset.mem_Icc.mpr ⟨bot_le, hS.2.2⟩)]
    refine Finset.sum_congr rfl fun W hW ↦ ?_
    have hWT : W ≤ T := (Finset.mem_Icc.mp hW).2
    congr 1
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨hcard, _⟩, heq⟩ ↦ ⟨hcard, heq⟩,
      fun ⟨hcard, heq⟩ ↦ ⟨⟨hcard, heq ▸ hWT⟩, heq⟩⟩
  -- Step 2: Apply subspace-lattice Möbius inversion at `⊤`.
  have hinv := Submodule.mobius_inversion_top f g hg
  rw [hf_top] at hinv
  rw [hinv]
  -- Step 3: Group the Möbius sum fiberwise by `t = dim_F T` and count each fiber via `qBinom`.
  have hmaps :
      Set.MapsTo (fun T : Submodule F V ↦ Module.finrank F T)
        (Finset.Icc (⊥ : Submodule F V) ⊤ : Set (Submodule F V))
        (Finset.range (Module.finrank F V + 1) : Set ℕ) := by
    intro T _
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    exact Submodule.finrank_le T
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
    (fun T : Submodule F V ↦
      (-1 : ℤ) ^ (Module.finrank F V - Module.finrank F T) *
        (Nat.card F : ℤ) ^ ((Module.finrank F V - Module.finrank F T).choose 2) * g T)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hconst :
      (∑ T ∈ (Finset.Icc (⊥ : Submodule F V) ⊤).filter
          (fun T : Submodule F V ↦ Module.finrank F T = t),
        (-1 : ℤ) ^ (Module.finrank F V - Module.finrank F T) *
          (Nat.card F : ℤ) ^ ((Module.finrank F V - Module.finrank F T).choose 2) * g T) =
        ((Finset.Icc (⊥ : Submodule F V) ⊤).filter
            (fun T : Submodule F V ↦ Module.finrank F T = t)).card •
          ((-1 : ℤ) ^ (Module.finrank F V - t) *
            (Fintype.card F : ℤ) ^ ((Module.finrank F V - t).choose 2) *
            ((qBinom (Fintype.card F) t 1).choose s : ℤ)) := by
    rw [← Finset.sum_const]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hdimT : Module.finrank F T = t := (Finset.mem_filter.mp hT).2
    dsimp only [g]
    rw [hdimT, Nat.card_eq_fintype_card]
  have hfib_card :
      ((Finset.Icc (⊥ : Submodule F V) ⊤).filter
          (fun T : Submodule F V ↦ Module.finrank F T = t)).card =
        qBinom (Fintype.card F) (Module.finrank F V) t := by
    have heq :
        (Finset.Icc (⊥ : Submodule F V) ⊤).filter
            (fun T : Submodule F V ↦ Module.finrank F T = t) =
          Finset.univ.filter (fun T : Submodule F V ↦ Module.finrank F T = t) := by
      ext T
      simp
    rw [heq, Submodule.card_finrank_eq t]
  have hcast_q :
      ((qBinom (Fintype.card F) (Module.finrank F V) t : ℕ) : ℤ) =
        qBinom (Fintype.card F : ℤ) (Module.finrank F V) t := by
    simpa using
      RingHom.map_qBinom (Nat.castRingHom ℤ) (Fintype.card F) (Module.finrank F V) t
  rw [hconst, hfib_card, nsmul_eq_mul, hcast_q]
  ring

/-- Dimension-invariance of `Projectivization.spanningSubsetCount`: if $V_1$ and $V_2$ are
finite-dimensional left vector spaces over a finite division ring $F$ with
$\dim_F V_1 = \dim_F V_2$, then `spanningSubsetCount F V₁ s = spanningSubsetCount F V₂ s` for
every $s \in \mathbb{N}$. -/
theorem spanningSubsetCount_eq_of_finrank_eq {F V₁ V₂ : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁]
    [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]
    (h : Module.finrank F V₁ = Module.finrank F V₂) (s : ℕ) :
    spanningSubsetCount F V₁ s = spanningSubsetCount F V₂ s := by
  rw [← Int.natCast_inj, spanningSubsetCount_eq_sum, spanningSubsetCount_eq_sum, h]

/-- Concrete Fano-plane witness: out of the $\binom{7}{3} = 35$ triples of points in
$\mathbb{P}(\mathbb{F}_2^3)$, $7$ are collinear and $28$ span $\mathbb{P}(\mathbb{F}_2^3)$. -/
theorem spanningSubsetCount_zmod_two_fin_three_three :
    spanningSubsetCount (ZMod 2) (Fin 3 → ZMod 2) 3 = 28 := by
  rw [← Int.natCast_inj, spanningSubsetCount_eq_sum, ZMod.card, Module.finrank_fin_fun]
  decide

/-- Concrete Fano-plane witness: no $2$-element subset of $\mathbb{P}(\mathbb{F}_2^3)$ spans the
full projective plane $\mathbb{P}(\mathbb{F}_2^3)$. -/
theorem spanningSubsetCount_zmod_two_fin_three_two :
    spanningSubsetCount (ZMod 2) (Fin 3 → ZMod 2) 2 = 0 := by
  rw [← Int.natCast_inj, spanningSubsetCount_eq_sum, ZMod.card, Module.finrank_fin_fun]
  decide

end Projectivization

end ProjectiveSpanningCount
