module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.PowerSeries.PiTopology

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# Positivity of Formal $q$-Series, Frobenius Coin Lemmas, and Restricted-Partition Products

Reusable positivity and partition-generating-function infrastructure in `ℤ⟦X⟧` and
arithmetic coprime-pair pigeonhole lemmas for $q$-series dissections and partition inequalities:

1. **Formal geometric inverses and Frobenius coin positivity** (`PowerSeries.invOneSubXPowInt`
   and `PowerSeries.coeff_mul_invOneSubXPowInt_pos`):
   for $s > 0$, $(1 - X^s)^{-1} = \sum_{k \ge 0} X^{sk}$ in `ℤ⟦X⟧`, its multiplicative inverse
   identities, coefficient nonnegativity, and Sylvester--Frobenius positivity: whenever
   $\gcd(x, y) = 1$ with $x, y > 0$ and $xy < n + x + y$, the $n$-th coefficient of
   $(1 - X^x)^{-1} (1 - X^y)^{-1}$ is strictly positive.
2. **Nonnegative power series convolution preservation**:
   closure of coefficientwise nonnegativity and eventual strict positivity under multiplication
   in `ℤ⟦X⟧` (`PowerSeries.coeff_mul_nonneg`, `PowerSeries.coeff_mul_pos_of_pos_of_nonneg`,
   `PowerSeries.eventually_coeff_mul_pos`, `PowerSeries.eventually_coeff_mul_pos_of_pos_both`).
3. **Infinite inverse $q$-Pochhammer products and restricted/distinct partition generating series**:
   topology-free definitions of `PowerSeries.invQPochInfSeries`,
   `PowerSeries.restrictedPartitionSeries`, `PowerSeries.distinctSignedPartitionSeries`, and
   `PowerSeries.distinctPartitionSeries`, their infinite-product identities via
   `Nat.Partition.hasProd_genFun` and `PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one`,
   disjoint-union/congruence/cancellation identities, and the general Frobenius eventual positivity
   theorem `PowerSeries.eventually_coeff_restrictedPartitionSeries_pos`.
4. **Coprime-pair pigeonhole lemmas in $\{1, \dots, p - 1\}$** (`QSeries` namespace):
   `QSeries.exists_consecutive_not_mem_four`, `QSeries.exists_coprime_not_mem_four`, and
   `QSeries.exists_coprime_not_mem_pair`, guaranteeing coprime parts after deleting excluded
   residue classes.
5. **Non-vacuity witnesses**:
   explicit coefficient evaluations of `restrictedPartitionSeries`, `distinctPartitionSeries`, and
   `distinctSignedPartitionSeries` on concrete predicates.

## Main declarations

* `PowerSeries.invOneSubXPowInt`, `PowerSeries.invOneSubXPowInt_def`,
  `PowerSeries.coeff_invOneSubXPowInt`, `PowerSeries.invOneSubXPowInt_mul_one_sub`,
  `PowerSeries.one_sub_mul_invOneSubXPowInt`, `PowerSeries.coeff_invOneSubXPowInt_nonneg`,
  `PowerSeries.coeff_mul_invOneSubXPowInt_pos`.
* `PowerSeries.coeff_mul_nonneg`, `PowerSeries.coeff_mul_pos_of_pos_of_nonneg`,
  `PowerSeries.eventually_coeff_mul_pos`, `PowerSeries.eventually_coeff_mul_pos_of_pos_both`.
* `PowerSeries.invQPochInfSeries`, `PowerSeries.invQPochInfSeries_def`,
  `PowerSeries.coeff_invQPochInfSeries_nonneg`, `PowerSeries.constantCoeff_invQPochInfSeries`,
  `PowerSeries.invQPochInfSeries_eq_invOneSubXPowInt_mul`,
  `PowerSeries.invQPochInfSeries_mul_tprod_one_sub`,
  `PowerSeries.invQPochInfSeries_eq_restrictedPartitionSeries`,
  `PowerSeries.invQPochInfSeries_mul_distinctSigned_arith`,
  `PowerSeries.coeff_invQPochInfSeries_eq_card_restricted`.
* `PowerSeries.restrictedPartitionSeries`, `PowerSeries.distinctSignedPartitionSeries`,
  `PowerSeries.distinctPartitionSeries`,
  `PowerSeries.restrictedPartitionSeries_mul_tprod_one_sub`,
  `PowerSeries.distinctSignedPartitionSeries_eq_tprod`,
  `PowerSeries.distinctPartitionSeries_eq_tprod`,
  `PowerSeries.restrictedPartitionSeries_congr`, `PowerSeries.distinctSignedPartitionSeries_congr`,
  `PowerSeries.distinctPartitionSeries_congr`,
  `PowerSeries.restrictedPartitionSeries_or_of_disjoint`,
  `PowerSeries.distinctSignedPartitionSeries_or_of_disjoint`,
  `PowerSeries.distinctPartitionSeries_or_of_disjoint`,
  `PowerSeries.restrictedPartitionSeries_eq_invOneSubXPowInt`,
  `PowerSeries.distinctSignedPartitionSeries_eq_one_sub`,
  `PowerSeries.distinctPartitionSeries_eq_one_add`,
  `PowerSeries.distinctSignedPartitionSeries_mul_restrictedPartitionSeries_of_imp`,
  `PowerSeries.distinctSignedPartitionSeries_eq_prod_of_finite`,
  `PowerSeries.distinctPartitionSeries_eq_prod_of_finite`,
  `PowerSeries.restrictedPartitionSeries_eq_prod_of_finite`,
  `PowerSeries.eventually_coeff_restrictedPartitionSeries_pos`.
* `QSeries.exists_consecutive_not_mem_four`, `QSeries.exists_coprime_not_mem_four`,
  `QSeries.exists_coprime_not_mem_pair`.
* `PowerSeries.restrictedPartitionSeries_witness`,
  `PowerSeries.distinctPartitionSeries_witness`,
  `PowerSeries.distinctSignedPartitionSeries_witness`.

## References

* Taylor Daniels, Timothy Huber, James McLaughlin, Dongxi Ye, *The $p$-Dissection of a Product
  of Quintuple Products*, arXiv:2603.04666 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace PowerSeries

/-! ### Part 1: Formal geometric inverse $(1 - X^s)^{-1}$ in `ℤ⟦X⟧` and Frobenius positivity -/

section InvOneSubXPowInt

/-- For $s \in \mathbb{N}$, the formal power series $\sum_{k \ge 0} X^{sk}$ in `ℤ⟦X⟧`, whose
$n$-th coefficient is `1` when $s \mid n$ and `0` otherwise. When $s > 0$, this is the
multiplicative inverse of $1 - X^s$ in `ℤ⟦X⟧`. -/
noncomputable def invOneSubXPowInt (s : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if s ∣ n then 1 else 0

lemma invOneSubXPowInt_def (s : ℕ) :
    invOneSubXPowInt s = PowerSeries.mk fun n ↦ if s ∣ n then 1 else 0 :=
  rfl

@[simp, grind =]
theorem coeff_invOneSubXPowInt (s n : ℕ) :
    coeff n (invOneSubXPowInt s) = if s ∣ n then 1 else 0 :=
  coeff_mk n _

@[simp, grind =]
theorem constantCoeff_invOneSubXPowInt (s : ℕ) :
    constantCoeff (invOneSubXPowInt s) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_invOneSubXPowInt]
  simp

/-- Every coefficient of `invOneSubXPowInt s` is nonnegative. -/
theorem coeff_invOneSubXPowInt_nonneg (s n : ℕ) :
    0 ≤ coeff n (invOneSubXPowInt s) := by
  rw [coeff_invOneSubXPowInt]
  split_ifs <;> decide

/-- For $s > 0$, `invOneSubXPowInt s` is a right inverse of $1 - X^s$ in `ℤ⟦X⟧`. -/
theorem invOneSubXPowInt_mul_one_sub {s : ℕ} (hs : 0 < s) :
    invOneSubXPowInt s * (1 - X ^ s) = 1 := by
  rw [mul_sub, mul_one]
  ext n
  rw [map_sub, coeff_mul_X_pow', coeff_invOneSubXPowInt, coeff_one]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.not_le.mpr hs]
  · simp only [hn, ↓reduceIte]
    by_cases hsn : s ≤ n
    · have hdvd : s ∣ n - s ↔ s ∣ n := by
        conv_rhs => rw [← Nat.sub_add_cancel hsn]
        exact Nat.dvd_add_self_right.symm
      simp [hsn, hdvd]
    · have hndvd : ¬ s ∣ n :=
        Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) (Nat.not_le.mp hsn)
      simp [hsn, hndvd]

/-- For $s > 0$, `invOneSubXPowInt s` is a left inverse of $1 - X^s$ in `ℤ⟦X⟧`. -/
theorem one_sub_mul_invOneSubXPowInt {s : ℕ} (hs : 0 < s) :
    (1 - X ^ s) * invOneSubXPowInt s = 1 := by
  rw [mul_comm, invOneSubXPowInt_mul_one_sub hs]

/-- **Sylvester--Frobenius coin positivity.** If $x, y > 0$ are coprime and $xy < n + x + y$,
then $n$ can be written as $a x + b y$ with $a, b \in \mathbb{N}$, so the $n$-th coefficient of
`invOneSubXPowInt x * invOneSubXPowInt y` is strictly positive. -/
theorem coeff_mul_invOneSubXPowInt_pos {x y n : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hcop : Nat.Coprime x y) (hn : x * y < n + x + y) :
    0 < coeff n (invOneSubXPowInt x * invOneSubXPowInt y) := by
  have hyZ : (0 : ℤ) < (y : ℤ) := Int.natCast_pos.mpr hy
  have hbez : (1 : ℤ) = (x : ℤ) * Nat.gcdA x y + (y : ℤ) * Nat.gcdB x y := by
    have h := Nat.gcd_eq_gcd_ab x y
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h
  set aZ : ℤ := ((n : ℤ) * Nat.gcdA x y) % (y : ℤ)
  have haZ_nonneg : 0 ≤ aZ := Int.emod_nonneg _ (ne_of_gt hyZ)
  have haZ_lt : aZ < (y : ℤ) := Int.emod_lt_of_pos _ hyZ
  set a : ℕ := aZ.toNat
  have ha_cast : (a : ℤ) = aZ := Int.toNat_of_nonneg haZ_nonneg
  have ha_lt : a < y := by omega
  have hmod : (y : ℤ) ∣ ((n : ℤ) - (a : ℤ) * (x : ℤ)) := by
    have hq : (y : ℤ) * (((n : ℤ) * Nat.gcdA x y) / (y : ℤ)) + aZ = (n : ℤ) * Nat.gcdA x y :=
      Int.mul_ediv_add_emod _ _
    refine ⟨(n : ℤ) * Nat.gcdB x y + (x : ℤ) * (((n : ℤ) * Nat.gcdA x y) / (y : ℤ)), ?_⟩
    have hmul : (n : ℤ) = (n : ℤ) * ((x : ℤ) * Nat.gcdA x y + (y : ℤ) * Nat.gcdB x y) := by
      rw [← hbez, mul_one]
    have ha_eq : (a : ℤ) = (n : ℤ) * Nat.gcdA x y -
        (y : ℤ) * (((n : ℤ) * Nat.gcdA x y) / (y : ℤ)) := by
      rw [ha_cast]
      exact eq_sub_of_add_eq' hq
    rw [ha_eq]
    nth_rw 1 [hmul]
    ring
  obtain ⟨bZ, hbZ⟩ := hmod
  have hax_le_n : a * x ≤ n := by
    have hbound : (a : ℤ) * (x : ℤ) < (n : ℤ) + (y : ℤ) := by
      have hxZ : (0 : ℤ) < (x : ℤ) := Int.natCast_pos.mpr hx
      have h1 : (a : ℤ) ≤ (y : ℤ) - 1 := by omega
      have h2 : (a : ℤ) * (x : ℤ) ≤ ((y : ℤ) - 1) * (x : ℤ) :=
        mul_le_mul_of_nonneg_right h1 hxZ.le
      have h3 : (x : ℤ) * (y : ℤ) < (n : ℤ) + (x : ℤ) + (y : ℤ) := by exact_mod_cast hn
      linarith
    have hbZ_gt : -1 < bZ := by nlinarith
    have hbZ_nonneg : 0 ≤ bZ := by omega
    have hleZ : (a : ℤ) * (x : ℤ) ≤ (n : ℤ) := by nlinarith
    exact_mod_cast hleZ
  have hy_dvd : y ∣ n - a * x := by
    refine ⟨bZ.toNat, ?_⟩
    have hbZ_nonneg : 0 ≤ bZ := by
      have : (0 : ℤ) ≤ (y : ℤ) * bZ := by
        rw [← hbZ]
        have : (a : ℤ) * (x : ℤ) ≤ (n : ℤ) := by exact_mod_cast hax_le_n
        linarith
      nlinarith
    have hsubZ : ((n - a * x : ℕ) : ℤ) = (y : ℤ) * (bZ.toNat : ℤ) := by
      rw [Int.ofNat_sub hax_le_n, Nat.cast_mul, hbZ, Int.toNat_of_nonneg hbZ_nonneg]
    exact_mod_cast hsubZ
  rw [coeff_mul]
  have hmem : (a * x, n - a * x) ∈ Finset.antidiagonal n := by
    rw [Finset.mem_antidiagonal]
    exact Nat.add_sub_of_le hax_le_n
  have hterm :
      coeff (a * x) (invOneSubXPowInt x) * coeff (n - a * x) (invOneSubXPowInt y) = 1 := by
    rw [coeff_invOneSubXPowInt, coeff_invOneSubXPowInt]
    simp [dvd_mul_left, hy_dvd]
  have hge :
      coeff (a * x) (invOneSubXPowInt x) * coeff (n - a * x) (invOneSubXPowInt y) ≤
        ∑ p ∈ Finset.antidiagonal n,
          coeff p.1 (invOneSubXPowInt x) * coeff p.2 (invOneSubXPowInt y) :=
    Finset.single_le_sum
      (fun p _ ↦ mul_nonneg (coeff_invOneSubXPowInt_nonneg x p.1)
        (coeff_invOneSubXPowInt_nonneg y p.2))
      hmem
  linarith [hx]

end InvOneSubXPowInt

/-! ### Part 2: Nonnegative power series convolution preservation -/

section NonnegConvolution

/-- The product of two formal power series in `ℤ⟦X⟧` with nonnegative coefficients has nonnegative
coefficients. -/
theorem coeff_mul_nonneg {f g : ℤ⟦X⟧} (hf : ∀ k, 0 ≤ coeff k f) (hg : ∀ k, 0 ≤ coeff k g)
    (n : ℕ) : 0 ≤ coeff n (f * g) := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hf p.1) (hg p.2)

/-- If $f$ and $g$ have nonnegative coefficients, $[X^n] f > 0$, and $[X^0] g > 0$, then
$[X^n](fg) > 0$. -/
theorem coeff_mul_pos_of_pos_of_nonneg {f g : ℤ⟦X⟧} {n : ℕ}
    (hf : ∀ k, 0 ≤ coeff k f) (hfn : 0 < coeff n f)
    (hg : ∀ k, 0 ≤ coeff k g) (hg0 : 0 < coeff 0 g) :
    0 < coeff n (f * g) := by
  rw [coeff_mul]
  have hmem : (n, 0) ∈ Finset.antidiagonal n := by
    rw [Finset.mem_antidiagonal, add_zero]
  have hge : coeff n f * coeff 0 g ≤
      ∑ p ∈ Finset.antidiagonal n, coeff p.1 f * coeff p.2 g :=
    Finset.single_le_sum (fun p _ ↦ mul_nonneg (hf p.1) (hg p.2)) hmem
  exact lt_of_lt_of_le (mul_pos hfn hg0) hge

/-- Multiplying a nonnegative series with eventually positive coefficients by a nonnegative series
with positive constant term preserves eventual strict positivity of coefficients. -/
theorem eventually_coeff_mul_pos {f g : ℤ⟦X⟧}
    (hf : ∀ k, 0 ≤ coeff k f) (hfev : ∃ N, ∀ n ≥ N, 0 < coeff n f)
    (hg : ∀ k, 0 ≤ coeff k g) (hg0 : 0 < coeff 0 g) :
    ∃ N, ∀ n ≥ N, 0 < coeff n (f * g) := by
  obtain ⟨N, hN⟩ := hfev
  exact ⟨N, fun n hn ↦ coeff_mul_pos_of_pos_of_nonneg hf (hN n hn) hg hg0⟩

/-- Multiplying two nonnegative series whose coefficients are eventually strictly positive yields a
series whose coefficients are eventually strictly positive. -/
theorem eventually_coeff_mul_pos_of_pos_both {f g : ℤ⟦X⟧}
    (hf : ∀ k, 0 ≤ coeff k f) (hfev : ∃ N₁, ∀ n ≥ N₁, 0 < coeff n f)
    (hg : ∀ k, 0 ≤ coeff k g) (hgev : ∃ N₂, ∀ n ≥ N₂, 0 < coeff n g) :
    ∃ N, ∀ n ≥ N, 0 < coeff n (f * g) := by
  obtain ⟨N₁, hN₁⟩ := hfev
  obtain ⟨N₂, hN₂⟩ := hgev
  refine ⟨N₁ + N₂, fun n hn ↦ ?_⟩
  rw [coeff_mul]
  have hmem : (N₁, n - N₁) ∈ Finset.antidiagonal n := by
    rw [Finset.mem_antidiagonal]
    omega
  have hpos : 0 < coeff N₁ f * coeff (n - N₁) g :=
    mul_pos (hN₁ N₁ le_rfl) (hN₂ (n - N₁) (by omega))
  have hge : coeff N₁ f * coeff (n - N₁) g ≤
      ∑ p ∈ Finset.antidiagonal n, coeff p.1 f * coeff p.2 g :=
    Finset.single_le_sum (fun p _ ↦ mul_nonneg (hf p.1) (hg p.2)) hmem
  exact lt_of_lt_of_le hpos hge

/-- A finite product of formal power series in `ℤ⟦X⟧` with nonnegative coefficients has nonnegative
coefficients. -/
theorem coeff_prod_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℤ⟦X⟧}
    (hf : ∀ i ∈ s, ∀ k, 0 ≤ coeff k (f i)) (n : ℕ) :
    0 ≤ coeff n (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> decide
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeff_mul_nonneg (hf a (Finset.mem_insert_self a s))
      (fun k ↦ ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) k) n

end NonnegConvolution

/-! ### Part 3: Restricted and distinct partition generating series and `invQPochInfSeries` -/

section PartitionSeries

/-- Generating series $\sum_{n \ge 0} |\{ \pi \vdash n \mid \forall i \in \pi,\; P(i) \}| X^n$ in
`ℤ⟦X⟧` for partitions into parts satisfying $P$. -/
noncomputable def restrictedPartitionSeries (P : ℕ → Prop) [DecidablePred P] : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((Nat.Partition.restricted n P).card : ℤ)

lemma restrictedPartitionSeries_def (P : ℕ → Prop) [DecidablePred P] :
    restrictedPartitionSeries P =
      PowerSeries.mk fun n ↦ ((Nat.Partition.restricted n P).card : ℤ) :=
  rfl

@[simp, grind =]
theorem coeff_restrictedPartitionSeries (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    coeff n (restrictedPartitionSeries P) = ((Nat.Partition.restricted n P).card : ℤ) :=
  coeff_mk n _

/-- Every coefficient of `restrictedPartitionSeries P` is nonnegative. -/
theorem coeff_restrictedPartitionSeries_nonneg (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    0 ≤ coeff n (restrictedPartitionSeries P) := by
  rw [coeff_restrictedPartitionSeries]
  exact Nat.cast_nonneg _

@[simp, grind =]
theorem constantCoeff_restrictedPartitionSeries (P : ℕ → Prop) [DecidablePred P] :
    constantCoeff (restrictedPartitionSeries P) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_restrictedPartitionSeries]
  have h : Nat.Partition.restricted 0 P = Finset.univ := by
    ext π
    simp [Nat.Partition.restricted]
  rw [h, Finset.card_univ, Fintype.card_unique]
  rfl

/-- Signed generating series $\sum_{n \ge 0} \bigl(\sum_{\pi} (-1)^{|\pi|}\bigr) X^n$ in `ℤ⟦X⟧`
for partitions of $n$ into distinct parts satisfying $P$. -/
noncomputable def distinctSignedPartitionSeries (P : ℕ → Prop) [DecidablePred P] : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ π ∈ Nat.Partition.distincts n ∩ Nat.Partition.restricted n P, (-1 : ℤ) ^ π.parts.card

lemma distinctSignedPartitionSeries_def (P : ℕ → Prop) [DecidablePred P] :
    distinctSignedPartitionSeries P =
      PowerSeries.mk fun n ↦
        ∑ π ∈ Nat.Partition.distincts n ∩ Nat.Partition.restricted n P,
          (-1 : ℤ) ^ π.parts.card :=
  rfl

@[simp, grind =]
theorem coeff_distinctSignedPartitionSeries (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    coeff n (distinctSignedPartitionSeries P) =
      ∑ π ∈ Nat.Partition.distincts n ∩ Nat.Partition.restricted n P, (-1 : ℤ) ^ π.parts.card :=
  coeff_mk n _

@[simp, grind =]
theorem constantCoeff_distinctSignedPartitionSeries (P : ℕ → Prop) [DecidablePred P] :
    constantCoeff (distinctSignedPartitionSeries P) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_distinctSignedPartitionSeries]
  have h : Nat.Partition.distincts 0 ∩ Nat.Partition.restricted 0 P = Finset.univ := by
    ext π
    simp [Nat.Partition.distincts, Nat.Partition.restricted]
  rw [h, Fintype.sum_unique]
  simp

/-- Generating series $\sum_{n \ge 0} |\{ \pi \vdash n \text{ distinct} \mid \forall i \in \pi,\;
P(i) \}| X^n$ in `ℤ⟦X⟧` for partitions into distinct parts satisfying $P$. -/
noncomputable def distinctPartitionSeries (P : ℕ → Prop) [DecidablePred P] : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((Nat.Partition.distincts n ∩ Nat.Partition.restricted n P).card : ℤ)

lemma distinctPartitionSeries_def (P : ℕ → Prop) [DecidablePred P] :
    distinctPartitionSeries P =
      PowerSeries.mk fun n ↦
        ((Nat.Partition.distincts n ∩ Nat.Partition.restricted n P).card : ℤ) :=
  rfl

@[simp, grind =]
theorem coeff_distinctPartitionSeries (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    coeff n (distinctPartitionSeries P) =
      ((Nat.Partition.distincts n ∩ Nat.Partition.restricted n P).card : ℤ) :=
  coeff_mk n _

/-- Every coefficient of `distinctPartitionSeries P` is nonnegative. -/
theorem coeff_distinctPartitionSeries_nonneg (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    0 ≤ coeff n (distinctPartitionSeries P) := by
  rw [coeff_distinctPartitionSeries]
  exact Nat.cast_nonneg _

@[simp, grind =]
theorem constantCoeff_distinctPartitionSeries (P : ℕ → Prop) [DecidablePred P] :
    constantCoeff (distinctPartitionSeries P) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_distinctPartitionSeries]
  have h : Nat.Partition.distincts 0 ∩ Nat.Partition.restricted 0 P = Finset.univ := by
    ext π
    simp [Nat.Partition.distincts, Nat.Partition.restricted]
  rw [h, Finset.card_univ, Fintype.card_unique]
  rfl

private lemma X_pow_dvd_invOneSubXPowInt_sub_one {s n : ℕ} (hs : n < s) :
    (X : ℤ⟦X⟧) ^ (n + 1) ∣ invOneSubXPowInt s - 1 := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [map_sub, coeff_invOneSubXPowInt, coeff_one]
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · have hndvd : ¬ s ∣ d := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hd0) (by omega)
    simp [hd0, hndvd]

section WithPiTopology

open scoped PowerSeries.WithPiTopology

private lemma tsum_X_pow_mul_eq_invOneSubXPowInt (m : ℕ) :
    (∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((m + 1) * j)) = invOneSubXPowInt (m + 1) := by
  have hsum : Summable (fun j : ℕ ↦ ((X : ℤ⟦X⟧) ^ (m + 1)) ^ j) :=
    WithPiTopology.summable_pow_of_constantCoeff_eq_zero (by simp)
  have hmul : (∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((m + 1) * j)) * (1 - X ^ (m + 1)) = 1 := by
    simp_rw [pow_mul]
    exact hsum.tsum_pow_mul_one_sub
  have hinv : (1 - X ^ (m + 1)) * invOneSubXPowInt (m + 1) = 1 :=
    one_sub_mul_invOneSubXPowInt (Nat.succ_pos m)
  exact left_inv_eq_right_inv hmul hinv

private lemma hasProd_distinctWeighted (P : ℕ → Prop) [DecidablePred P] (c : ℤ) :
    HasProd (fun m : ℕ ↦ if P (m + 1) then (1 + C c * (X : ℤ⟦X⟧) ^ (m + 1)) else 1)
      (PowerSeries.mk fun n ↦
        ∑ π ∈ Nat.Partition.distincts n ∩ Nat.Partition.restricted n P, c ^ π.parts.card) := by
  let f : ℕ → ℕ → ℤ := fun i k ↦ if P i ∧ k = 1 then c else 0
  have hgen := Nat.Partition.hasProd_genFun (R := ℤ) f
  convert hgen using 1
  · ext1 m
    by_cases hP : P (m + 1)
    · simp only [hP, ↓reduceIte]
      congr 1
      symm
      rw [tsum_eq_single 0]
      · simp [f, hP, PowerSeries.smul_eq_C_mul]
      · intro j hj
        simp [f, hj, PowerSeries.smul_eq_C_mul]
    · simp only [hP, ↓reduceIte]
      simp [f, hP, PowerSeries.smul_eq_C_mul]
  · ext n
    rw [Nat.Partition.coeff_genFun, coeff_mk]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun π : n.Partition ↦ π ∈ Nat.Partition.distincts n ∩ Nat.Partition.restricted n P)]
    have hzero :
        ∑ π ∈ Finset.univ.filter
            (fun π : n.Partition ↦ π ∉ Nat.Partition.distincts n ∩ Nat.Partition.restricted n P),
          π.parts.toFinsupp.prod f = 0 := by
      refine Finset.sum_eq_zero fun π hπ ↦ ?_
      rw [Finset.mem_filter] at hπ
      have hnot : ¬ (π.parts.Nodup ∧ ∀ i ∈ π.parts, P i) := by
        simpa [Nat.Partition.distincts, Nat.Partition.restricted] using hπ.2
      rw [Finsupp.prod]
      refine Finset.prod_eq_zero_iff.mpr ?_
      by_cases hP : ∀ i ∈ π.parts, P i
      · have hnd : ¬ π.parts.Nodup := fun h ↦ hnot ⟨h, hP⟩
        rw [Multiset.nodup_iff_count_le_one] at hnd
        push Not at hnd
        obtain ⟨i, hi⟩ := hnd
        have himem : i ∈ π.parts := Multiset.count_pos.mp (by omega)
        refine ⟨i, by simpa using himem, ?_⟩
        have hne1 : π.parts.count i ≠ 1 := by omega
        simp [f, hne1]
      · push Not at hP
        obtain ⟨i, himem, hiP⟩ := hP
        refine ⟨i, by simpa using himem, ?_⟩
        simp [f, hiP]
    rw [hzero, add_zero]
    have hfilt :
        Finset.univ.filter
            (fun π : n.Partition ↦ π ∈ Nat.Partition.distincts n ∩ Nat.Partition.restricted n P) =
          Nat.Partition.distincts n ∩ Nat.Partition.restricted n P := by
      ext π; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun π hπ ↦ ?_
    simp only [Finset.mem_inter, Nat.Partition.distincts, Nat.Partition.restricted,
      Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    rw [Finsupp.prod, Multiset.toFinsupp_support]
    have hprod :
        ∏ i ∈ π.parts.toFinset, f i (π.parts.toFinsupp i) = ∏ _i ∈ π.parts.toFinset, c := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have himem : i ∈ π.parts := Multiset.mem_toFinset.mp hi
      have hcnt1 : π.parts.count i = 1 :=
        le_antisymm (Multiset.nodup_iff_count_le_one.mp hπ.1 i)
          (Multiset.one_le_count_iff_mem.mpr himem)
      simp [f, hπ.2 i himem, hcnt1]
    rw [hprod, Finset.prod_const, Multiset.toFinset_card_of_nodup hπ.1]

/-- In `PowerSeries.WithPiTopology`, the signed distinct-partition series equals the infinite
product $\prod_{m \ge 1,\, P(m)} (1 - X^m)$. -/
theorem hasProd_distinctSignedPartitionSeries (P : ℕ → Prop) [DecidablePred P] :
    HasProd (fun m : ℕ ↦ if P (m + 1) then (1 - (X : ℤ⟦X⟧) ^ (m + 1)) else 1)
      (distinctSignedPartitionSeries P) := by
  have h := hasProd_distinctWeighted P (-1)
  rw [distinctSignedPartitionSeries_def]
  convert h using 1
  ext1 m
  by_cases hP : P (m + 1) <;> simp [hP, sub_eq_add_neg]

/-- In `PowerSeries.WithPiTopology`, `distinctSignedPartitionSeries P` equals the infinite product
$\prod_{m \ge 1,\, P(m)} (1 - X^m)$. -/
theorem distinctSignedPartitionSeries_eq_tprod (P : ℕ → Prop) [DecidablePred P] :
    distinctSignedPartitionSeries P =
      ∏' m : ℕ, if P (m + 1) then (1 - (X : ℤ⟦X⟧) ^ (m + 1)) else 1 :=
  (hasProd_distinctSignedPartitionSeries P).tprod_eq.symm

/-- In `PowerSeries.WithPiTopology`, the distinct-partition series equals the infinite product
$\prod_{m \ge 1,\, P(m)} (1 + X^m)$. -/
theorem hasProd_distinctPartitionSeries (P : ℕ → Prop) [DecidablePred P] :
    HasProd (fun m : ℕ ↦ if P (m + 1) then (1 + (X : ℤ⟦X⟧) ^ (m + 1)) else 1)
      (distinctPartitionSeries P) := by
  have h := hasProd_distinctWeighted P 1
  rw [distinctPartitionSeries_def]
  convert h using 1
  · ext1 m
    by_cases hP : P (m + 1) <;> simp [hP]
  · ext n
    simp

/-- In `PowerSeries.WithPiTopology`, `distinctPartitionSeries P` equals the infinite product
$\prod_{m \ge 1,\, P(m)} (1 + X^m)$. -/
theorem distinctPartitionSeries_eq_tprod (P : ℕ → Prop) [DecidablePred P] :
    distinctPartitionSeries P =
      ∏' m : ℕ, if P (m + 1) then (1 + (X : ℤ⟦X⟧) ^ (m + 1)) else 1 :=
  (hasProd_distinctPartitionSeries P).tprod_eq.symm

/-- In `PowerSeries.WithPiTopology`, `restrictedPartitionSeries P` equals the infinite product
$\prod_{m \ge 1,\, P(m)} (1 - X^m)^{-1}$. -/
theorem hasProd_restrictedPartitionSeries (P : ℕ → Prop) [DecidablePred P] :
    HasProd (fun m : ℕ ↦ if P (m + 1) then invOneSubXPowInt (m + 1) else 1)
      (restrictedPartitionSeries P) := by
  have h := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ P
  rw [restrictedPartitionSeries_def]
  convert h using 1
  ext1 m
  by_cases hP : P (m + 1)
  · simp [hP, tsum_X_pow_mul_eq_invOneSubXPowInt]
  · simp [hP]

/-- In `PowerSeries.WithPiTopology`, the product of `restrictedPartitionSeries P` with
$\prod_{m \ge 1,\, P(m)} (1 - X^m)$ equals `1`. -/
theorem restrictedPartitionSeries_mul_tprod_one_sub (P : ℕ → Prop) [DecidablePred P] :
    restrictedPartitionSeries P *
        (∏' m : ℕ, if P (m + 1) then (1 - (X : ℤ⟦X⟧) ^ (m + 1)) else 1) = 1 := by
  have h₁ := hasProd_restrictedPartitionSeries P
  have h₂ := hasProd_distinctSignedPartitionSeries P
  rw [← h₁.tprod_eq, ← h₁.multipliable.tprod_mul h₂.multipliable]
  have hterm :
      (fun m : ℕ ↦ (if P (m + 1) then invOneSubXPowInt (m + 1) else 1) *
        (if P (m + 1) then (1 - (X : ℤ⟦X⟧) ^ (m + 1)) else 1)) = fun _ ↦ 1 := by
    ext m
    by_cases hP : P (m + 1)
    · simp [hP, invOneSubXPowInt_mul_one_sub (Nat.succ_pos m)]
    · simp [hP]
  rw [hterm, tprod_one]

end WithPiTopology

/-- Topology-free identity: `restrictedPartitionSeries P * distinctSignedPartitionSeries P = 1`. -/
theorem restrictedPartitionSeries_mul_distinctSignedPartitionSeries
    (P : ℕ → Prop) [DecidablePred P] :
    restrictedPartitionSeries P * distinctSignedPartitionSeries P = 1 := by
  open scoped PowerSeries.WithPiTopology in
  rw [distinctSignedPartitionSeries_eq_tprod]
  exact restrictedPartitionSeries_mul_tprod_one_sub P

private lemma restricted_congr {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ m, 1 ≤ m → (P m ↔ Q m)) (n : ℕ) :
    Nat.Partition.restricted n P = Nat.Partition.restricted n Q := by
  ext π
  simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
  exact forall₂_congr fun i hi ↦ h i (π.parts_pos hi)

/-- Two predicates that agree on all positive integers define the same `restrictedPartitionSeries`
(since `0` is never a part of a partition). -/
theorem restrictedPartitionSeries_congr {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ m, 1 ≤ m → (P m ↔ Q m)) :
    restrictedPartitionSeries P = restrictedPartitionSeries Q := by
  ext n
  rw [coeff_restrictedPartitionSeries, coeff_restrictedPartitionSeries, restricted_congr h n]

/-- Two predicates that agree on all positive integers define the same
`distinctSignedPartitionSeries`. -/
theorem distinctSignedPartitionSeries_congr {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ m, 1 ≤ m → (P m ↔ Q m)) :
    distinctSignedPartitionSeries P = distinctSignedPartitionSeries Q := by
  ext n
  rw [coeff_distinctSignedPartitionSeries, coeff_distinctSignedPartitionSeries,
    restricted_congr h n]

/-- Two predicates that agree on all positive integers define the same `distinctPartitionSeries`. -/
theorem distinctPartitionSeries_congr {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ m, 1 ≤ m → (P m ↔ Q m)) :
    distinctPartitionSeries P = distinctPartitionSeries Q := by
  ext n
  rw [coeff_distinctPartitionSeries, coeff_distinctPartitionSeries, restricted_congr h n]

/-- For $a > 0$, `restrictedPartitionSeries (fun m ↦ m = a)` equals `invOneSubXPowInt a`. -/
theorem restrictedPartitionSeries_eq_invOneSubXPowInt {a : ℕ} (ha : 0 < a) :
    restrictedPartitionSeries (fun m ↦ m = a) = invOneSubXPowInt a := by
  open scoped PowerSeries.WithPiTopology in
  have h₁ := hasProd_restrictedPartitionSeries (fun m ↦ m = a)
  have h₂ : HasProd (fun m : ℕ ↦ if m + 1 = a then invOneSubXPowInt (m + 1) else 1)
      (invOneSubXPowInt a) := by
    convert hasProd_ite_eq (a - 1) (invOneSubXPowInt a) using 1
    ext m
    by_cases hma : m = a - 1
    · subst hma
      simp [Nat.sub_add_cancel ha]
    · have hma' : m + 1 ≠ a := by omega
      simp [hma, hma']
  exact h₁.unique h₂

/-- For $a > 0$, `distinctSignedPartitionSeries (fun m ↦ m = a)` equals `1 - X ^ a`. -/
theorem distinctSignedPartitionSeries_eq_one_sub {a : ℕ} (ha : 0 < a) :
    distinctSignedPartitionSeries (fun m ↦ m = a) = 1 - (X : ℤ⟦X⟧) ^ a := by
  open scoped PowerSeries.WithPiTopology in
  have h₁ := hasProd_distinctSignedPartitionSeries (fun m ↦ m = a)
  have h₂ : HasProd (fun m : ℕ ↦ if m + 1 = a then (1 - (X : ℤ⟦X⟧) ^ (m + 1)) else 1)
      (1 - (X : ℤ⟦X⟧) ^ a) := by
    convert hasProd_ite_eq (a - 1) (1 - (X : ℤ⟦X⟧) ^ a) using 1
    ext m
    by_cases hma : m = a - 1
    · subst hma
      simp [Nat.sub_add_cancel ha]
    · have hma' : m + 1 ≠ a := by omega
      simp [hma, hma']
  exact h₁.unique h₂

/-- For $a > 0$, `distinctPartitionSeries (fun m ↦ m = a)` equals `1 + X ^ a`. -/
theorem distinctPartitionSeries_eq_one_add {a : ℕ} (ha : 0 < a) :
    distinctPartitionSeries (fun m ↦ m = a) = 1 + (X : ℤ⟦X⟧) ^ a := by
  open scoped PowerSeries.WithPiTopology in
  have h₁ := hasProd_distinctPartitionSeries (fun m ↦ m = a)
  have h₂ : HasProd (fun m : ℕ ↦ if m + 1 = a then (1 + (X : ℤ⟦X⟧) ^ (m + 1)) else 1)
      (1 + (X : ℤ⟦X⟧) ^ a) := by
    convert hasProd_ite_eq (a - 1) (1 + (X : ℤ⟦X⟧) ^ a) using 1
    ext m
    by_cases hma : m = a - 1
    · subst hma
      simp [Nat.sub_add_cancel ha]
    · have hma' : m + 1 ≠ a := by omega
      simp [hma, hma']
  exact h₁.unique h₂

/-- Disjoint union splitting for `distinctSignedPartitionSeries`: if $P$ and $Q$ never hold
simultaneously, then `distinctSignedPartitionSeries (fun m ↦ P m ∨ Q m)` splits as a product. -/
theorem distinctSignedPartitionSeries_or_of_disjoint {P Q : ℕ → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ m, ¬ (P m ∧ Q m)) :
    distinctSignedPartitionSeries (fun m ↦ P m ∨ Q m) =
      distinctSignedPartitionSeries P * distinctSignedPartitionSeries Q := by
  open scoped PowerSeries.WithPiTopology in
  have hP := hasProd_distinctSignedPartitionSeries P
  have hQ := hasProd_distinctSignedPartitionSeries Q
  have hPQ := hasProd_distinctSignedPartitionSeries (fun m ↦ P m ∨ Q m)
  have hmul := hP.mul hQ
  have heq :
      (fun m : ℕ ↦
          (if P (m + 1) then (1 - (X : ℤ⟦X⟧) ^ (m + 1)) else 1) *
          (if Q (m + 1) then (1 - (X : ℤ⟦X⟧) ^ (m + 1)) else 1)) =
        (fun m : ℕ ↦ if P (m + 1) ∨ Q (m + 1) then (1 - (X : ℤ⟦X⟧) ^ (m + 1)) else 1) := by
    ext m
    have hdisj := h (m + 1)
    by_cases hPm : P (m + 1) <;> by_cases hQm : Q (m + 1) <;> simp_all
  rw [heq] at hmul
  exact hPQ.unique hmul

/-- Disjoint union splitting for `distinctPartitionSeries`: if $P$ and $Q$ never hold
simultaneously, then `distinctPartitionSeries (fun m ↦ P m ∨ Q m)` splits as a product. -/
theorem distinctPartitionSeries_or_of_disjoint {P Q : ℕ → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ m, ¬ (P m ∧ Q m)) :
    distinctPartitionSeries (fun m ↦ P m ∨ Q m) =
      distinctPartitionSeries P * distinctPartitionSeries Q := by
  open scoped PowerSeries.WithPiTopology in
  have hP := hasProd_distinctPartitionSeries P
  have hQ := hasProd_distinctPartitionSeries Q
  have hPQ := hasProd_distinctPartitionSeries (fun m ↦ P m ∨ Q m)
  have hmul := hP.mul hQ
  have heq :
      (fun m : ℕ ↦
          (if P (m + 1) then (1 + (X : ℤ⟦X⟧) ^ (m + 1)) else 1) *
          (if Q (m + 1) then (1 + (X : ℤ⟦X⟧) ^ (m + 1)) else 1)) =
        (fun m : ℕ ↦ if P (m + 1) ∨ Q (m + 1) then (1 + (X : ℤ⟦X⟧) ^ (m + 1)) else 1) := by
    ext m
    have hdisj := h (m + 1)
    by_cases hPm : P (m + 1) <;> by_cases hQm : Q (m + 1) <;> simp_all
  rw [heq] at hmul
  exact hPQ.unique hmul

/-- Disjoint union splitting for `restrictedPartitionSeries`: if $P$ and $Q$ never hold
simultaneously, then `restrictedPartitionSeries (fun m ↦ P m ∨ Q m)` splits as a product. -/
theorem restrictedPartitionSeries_or_of_disjoint {P Q : ℕ → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ m, ¬ (P m ∧ Q m)) :
    restrictedPartitionSeries (fun m ↦ P m ∨ Q m) =
      restrictedPartitionSeries P * restrictedPartitionSeries Q := by
  open scoped PowerSeries.WithPiTopology in
  have hP := hasProd_restrictedPartitionSeries P
  have hQ := hasProd_restrictedPartitionSeries Q
  have hPQ := hasProd_restrictedPartitionSeries (fun m ↦ P m ∨ Q m)
  have hmul := hP.mul hQ
  have heq :
      (fun m : ℕ ↦
          (if P (m + 1) then invOneSubXPowInt (m + 1) else 1) *
          (if Q (m + 1) then invOneSubXPowInt (m + 1) else 1)) =
        (fun m : ℕ ↦ if P (m + 1) ∨ Q (m + 1) then invOneSubXPowInt (m + 1) else 1) := by
    ext m
    have hdisj := h (m + 1)
    by_cases hPm : P (m + 1) <;> by_cases hQm : Q (m + 1) <;> simp_all
  rw [heq] at hmul
  exact hPQ.unique hmul

/-- Cancellation law: whenever $P(m) \implies Q(m)$ for all $m \ge 1$, multiplying
`distinctSignedPartitionSeries P` by `restrictedPartitionSeries Q` cancels the $P$-factors,
yielding `restrictedPartitionSeries (fun m ↦ Q m ∧ ¬ P m)`. -/
theorem distinctSignedPartitionSeries_mul_restrictedPartitionSeries_of_imp
    {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ m, 1 ≤ m → P m → Q m) :
    distinctSignedPartitionSeries P * restrictedPartitionSeries Q =
      restrictedPartitionSeries (fun m ↦ Q m ∧ ¬ P m) := by
  have hcongr :
      restrictedPartitionSeries Q =
        restrictedPartitionSeries (fun m ↦ P m ∨ (Q m ∧ ¬ P m)) := by
    refine restrictedPartitionSeries_congr fun m hm ↦ ⟨fun hQ ↦ ?_, fun hPQ ↦ ?_⟩
    · by_cases hP : P m
      · exact Or.inl hP
      · exact Or.inr ⟨hQ, hP⟩
    · rcases hPQ with hP | hQ
      · exact h m hm hP
      · exact hQ.1
  have hdisj : ∀ m, ¬ (P m ∧ (Q m ∧ ¬ P m)) := by
    rintro m ⟨hP, _, hnP⟩
    exact hnP hP
  rw [hcongr, restrictedPartitionSeries_or_of_disjoint hdisj, ← mul_assoc,
    mul_comm (distinctSignedPartitionSeries P) (restrictedPartitionSeries P),
    restrictedPartitionSeries_mul_distinctSignedPartitionSeries P, one_mul]

private lemma restricted_eq_empty_of_forall_not {n : ℕ} (hn : 0 < n) {P : ℕ → Prop}
    [DecidablePred P] (hP : ∀ m, 1 ≤ m → m ≤ n → ¬ P m) :
    Nat.Partition.restricted n P = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro π hπ
  simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
  have hne : π.parts ≠ 0 := by
    intro h0
    have hsum := π.parts_sum
    rw [h0, Multiset.sum_zero] at hsum
    omega
  obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hne
  exact hP i (π.parts_pos hi) (Nat.Partition.le_of_mem_parts hi) (hπ i hi)

/-- If $P$ fails on $\{1, \dots, N\}$, then
$X^{N+1} \mid \mathrm{restrictedPartitionSeries}(P) - 1$. -/
theorem X_pow_dvd_restrictedPartitionSeries_sub_one {P : ℕ → Prop} [DecidablePred P] {N : ℕ}
    (hP : ∀ m, 1 ≤ m → m ≤ N → ¬ P m) :
    (X : ℤ⟦X⟧) ^ (N + 1) ∣ restrictedPartitionSeries P - 1 := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [map_sub, coeff_restrictedPartitionSeries, coeff_one]
  rcases eq_or_ne d 0 with rfl | hd0
  · have h0 : Nat.Partition.restricted 0 P = Finset.univ := by
      ext π; simp [Nat.Partition.restricted]
    simp [h0]
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    have hemp := restricted_eq_empty_of_forall_not hdpos fun m hm1 hmd ↦ hP m hm1 (by omega)
    simp [hd0, hemp]

/-- If $P$ fails on $\{1, \dots, N\}$, then $X^{N+1} \mid \mathrm{distinctPartitionSeries}(P) - 1$.
-/
theorem X_pow_dvd_distinctPartitionSeries_sub_one {P : ℕ → Prop} [DecidablePred P] {N : ℕ}
    (hP : ∀ m, 1 ≤ m → m ≤ N → ¬ P m) :
    (X : ℤ⟦X⟧) ^ (N + 1) ∣ distinctPartitionSeries P - 1 := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [map_sub, coeff_distinctPartitionSeries, coeff_one]
  rcases eq_or_ne d 0 with rfl | hd0
  · have h0 : Nat.Partition.distincts 0 ∩ Nat.Partition.restricted 0 P = Finset.univ := by
      ext π; simp [Nat.Partition.distincts, Nat.Partition.restricted]
    simp [h0]
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    have hemp := restricted_eq_empty_of_forall_not hdpos fun m hm1 hmd ↦ hP m hm1 (by omega)
    simp [hd0, hemp]

/-- If $P$ fails on $\{1, \dots, N\}$, then
$X^{N+1} \mid \mathrm{distinctSignedPartitionSeries}(P) - 1$. -/
theorem X_pow_dvd_distinctSignedPartitionSeries_sub_one {P : ℕ → Prop} [DecidablePred P] {N : ℕ}
    (hP : ∀ m, 1 ≤ m → m ≤ N → ¬ P m) :
    (X : ℤ⟦X⟧) ^ (N + 1) ∣ distinctSignedPartitionSeries P - 1 := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [map_sub, coeff_distinctSignedPartitionSeries, coeff_one]
  rcases eq_or_ne d 0 with rfl | hd0
  · have h0 : Nat.Partition.distincts 0 ∩ Nat.Partition.restricted 0 P = Finset.univ := by
      ext π; simp [Nat.Partition.distincts, Nat.Partition.restricted]
    simp [h0]
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    have hemp := restricted_eq_empty_of_forall_not hdpos fun m hm1 hmd ↦ hP m hm1 (by omega)
    simp [hd0, hemp]

/-- If $P$ holds at no positive integer, then `restrictedPartitionSeries P = 1`. -/
theorem restrictedPartitionSeries_eq_one_of_forall_not {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ m, 1 ≤ m → ¬ P m) :
    restrictedPartitionSeries P = 1 := by
  ext n
  have hdvd := X_pow_dvd_restrictedPartitionSeries_sub_one (P := P) (N := n) fun m hm _ ↦ hP m hm
  have h0 := X_pow_dvd_iff.mp hdvd n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at h0

/-- If $P$ holds at no positive integer, then `distinctPartitionSeries P = 1`. -/
theorem distinctPartitionSeries_eq_one_of_forall_not {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ m, 1 ≤ m → ¬ P m) :
    distinctPartitionSeries P = 1 := by
  ext n
  have hdvd := X_pow_dvd_distinctPartitionSeries_sub_one (P := P) (N := n) fun m hm _ ↦ hP m hm
  have h0 := X_pow_dvd_iff.mp hdvd n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at h0

/-- If $P$ holds at no positive integer, then `distinctSignedPartitionSeries P = 1`. -/
theorem distinctSignedPartitionSeries_eq_one_of_forall_not {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ m, 1 ≤ m → ¬ P m) :
    distinctSignedPartitionSeries P = 1 := by
  ext n
  have hdvd :=
    X_pow_dvd_distinctSignedPartitionSeries_sub_one (P := P) (N := n) fun m hm _ ↦ hP m hm
  have h0 := X_pow_dvd_iff.mp hdvd n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at h0

/-- Finite product formula for `distinctSignedPartitionSeries` on a finite set of positive parts.
-/
theorem distinctSignedPartitionSeries_eq_prod_of_finite {P : ℕ → Prop} [DecidablePred P]
    {s : Finset ℕ} (hs0 : ∀ m ∈ s, 1 ≤ m) (hs : ∀ m, 1 ≤ m → (P m ↔ m ∈ s)) :
    distinctSignedPartitionSeries P = ∏ m ∈ s, (1 - (X : ℤ⟦X⟧) ^ m) := by
  rw [distinctSignedPartitionSeries_congr hs]
  classical
  have hmem : ∀ t : Finset ℕ, (∀ m ∈ t, 1 ≤ m) →
      distinctSignedPartitionSeries (fun m ↦ m ∈ t) = ∏ m ∈ t, (1 - (X : ℤ⟦X⟧) ^ m) := by
    intro t ht
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      exact distinctSignedPartitionSeries_eq_one_of_forall_not fun m _ ↦ by simp
    | insert a t ha ih =>
      have ha1 : 0 < a := ht a (Finset.mem_insert_self a t)
      have hcongr :
          distinctSignedPartitionSeries (fun m ↦ m ∈ insert a t) =
            distinctSignedPartitionSeries (fun m ↦ m = a ∨ m ∈ t) :=
        distinctSignedPartitionSeries_congr fun m _ ↦ Finset.mem_insert
      have hdisj : ∀ m, ¬ (m = a ∧ m ∈ t) := by
        rintro m ⟨rfl, hmt⟩
        exact ha hmt
      rw [hcongr, distinctSignedPartitionSeries_or_of_disjoint hdisj,
        distinctSignedPartitionSeries_eq_one_sub ha1,
        ih fun m hm ↦ ht m (Finset.mem_insert_of_mem hm), Finset.prod_insert ha]
  exact hmem s hs0

/-- Finite product formula for `distinctPartitionSeries` on a finite set of positive parts. -/
theorem distinctPartitionSeries_eq_prod_of_finite {P : ℕ → Prop} [DecidablePred P]
    {s : Finset ℕ} (hs0 : ∀ m ∈ s, 1 ≤ m) (hs : ∀ m, 1 ≤ m → (P m ↔ m ∈ s)) :
    distinctPartitionSeries P = ∏ m ∈ s, (1 + (X : ℤ⟦X⟧) ^ m) := by
  rw [distinctPartitionSeries_congr hs]
  classical
  have hmem : ∀ t : Finset ℕ, (∀ m ∈ t, 1 ≤ m) →
      distinctPartitionSeries (fun m ↦ m ∈ t) = ∏ m ∈ t, (1 + (X : ℤ⟦X⟧) ^ m) := by
    intro t ht
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      exact distinctPartitionSeries_eq_one_of_forall_not fun m _ ↦ by simp
    | insert a t ha ih =>
      have ha1 : 0 < a := ht a (Finset.mem_insert_self a t)
      have hcongr :
          distinctPartitionSeries (fun m ↦ m ∈ insert a t) =
            distinctPartitionSeries (fun m ↦ m = a ∨ m ∈ t) :=
        distinctPartitionSeries_congr fun m _ ↦ Finset.mem_insert
      have hdisj : ∀ m, ¬ (m = a ∧ m ∈ t) := by
        rintro m ⟨rfl, hmt⟩
        exact ha hmt
      rw [hcongr, distinctPartitionSeries_or_of_disjoint hdisj,
        distinctPartitionSeries_eq_one_add ha1,
        ih fun m hm ↦ ht m (Finset.mem_insert_of_mem hm), Finset.prod_insert ha]
  exact hmem s hs0

/-- Finite product formula for `restrictedPartitionSeries` on a finite set of positive parts. -/
theorem restrictedPartitionSeries_eq_prod_of_finite {P : ℕ → Prop} [DecidablePred P]
    {s : Finset ℕ} (hs0 : ∀ m ∈ s, 1 ≤ m) (hs : ∀ m, 1 ≤ m → (P m ↔ m ∈ s)) :
    restrictedPartitionSeries P = ∏ m ∈ s, invOneSubXPowInt m := by
  rw [restrictedPartitionSeries_congr hs]
  classical
  have hmem : ∀ t : Finset ℕ, (∀ m ∈ t, 1 ≤ m) →
      restrictedPartitionSeries (fun m ↦ m ∈ t) = ∏ m ∈ t, invOneSubXPowInt m := by
    intro t ht
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      exact restrictedPartitionSeries_eq_one_of_forall_not fun m _ ↦ by simp
    | insert a t ha ih =>
      have ha1 : 0 < a := ht a (Finset.mem_insert_self a t)
      have hcongr :
          restrictedPartitionSeries (fun m ↦ m ∈ insert a t) =
            restrictedPartitionSeries (fun m ↦ m = a ∨ m ∈ t) :=
        restrictedPartitionSeries_congr fun m _ ↦ Finset.mem_insert
      have hdisj : ∀ m, ¬ (m = a ∧ m ∈ t) := by
        rintro m ⟨rfl, hmt⟩
        exact ha hmt
      rw [hcongr, restrictedPartitionSeries_or_of_disjoint hdisj,
        restrictedPartitionSeries_eq_invOneSubXPowInt ha1,
        ih fun m hm ↦ ht m (Finset.mem_insert_of_mem hm), Finset.prod_insert ha]
  exact hmem s hs0

/-- **Frobenius eventual positivity for restricted partitions.** If $P$ holds at two coprime
positive integers $x, y$, then for every $n$ with $xy < n + x + y$, the $n$-th coefficient of
`restrictedPartitionSeries P` is strictly positive. -/
theorem eventually_coeff_restrictedPartitionSeries_pos (P : ℕ → Prop) [DecidablePred P]
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hcop : Nat.Coprime x y) (hPx : P x) (hPy : P y) :
    ∀ n : ℕ, x * y < n + x + y → 0 < coeff n (restrictedPartitionSeries P) := by
  intro n hn
  by_cases hxy : x = y
  · subst hxy
    have hx1 : x = 1 := by simpa using hcop
    subst hx1
    rw [coeff_restrictedPartitionSeries]
    have h1mem :
        Nat.Partition.ofSums n (Multiset.replicate n 1) (by simp) ∈
          Nat.Partition.restricted n P := by
      simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi
      have hi1 : i = 1 := Multiset.eq_of_mem_replicate (Multiset.mem_of_mem_filter hi)
      exact hi1 ▸ hPx
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, h1mem⟩)
  · have hpos : 0 < coeff n (invOneSubXPowInt x * invOneSubXPowInt y) :=
      coeff_mul_invOneSubXPowInt_pos hx hy hcop hn
    let Q : ℕ → Prop := fun m ↦ P m ∧ m ≠ x ∧ m ≠ y
    have hfactor :
        restrictedPartitionSeries P =
          invOneSubXPowInt x * invOneSubXPowInt y * restrictedPartitionSeries Q := by
      have hcongr :
          restrictedPartitionSeries P =
            restrictedPartitionSeries (fun m ↦ (m = x ∨ m = y) ∨ Q m) := by
        refine restrictedPartitionSeries_congr fun m _ ↦ ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
        · by_cases hmx : m = x
          · exact Or.inl (Or.inl hmx)
          · by_cases hmy : m = y
            · exact Or.inl (Or.inr hmy)
            · exact Or.inr ⟨hm, hmx, hmy⟩
        · rcases hm with (rfl | rfl) | hm
          · exact hPx
          · exact hPy
          · exact hm.1
      have hdisj₁ : ∀ m, ¬ ((m = x ∨ m = y) ∧ Q m) := by
        rintro m ⟨hxy_m, _, hnx, hny⟩
        rcases hxy_m with rfl | rfl <;> contradiction
      have hdisj₂ : ∀ m, ¬ (m = x ∧ m = y) := by
        rintro m ⟨rfl, rfl⟩
        exact hxy rfl
      rw [hcongr, restrictedPartitionSeries_or_of_disjoint hdisj₁,
        restrictedPartitionSeries_or_of_disjoint hdisj₂,
        restrictedPartitionSeries_eq_invOneSubXPowInt hx,
        restrictedPartitionSeries_eq_invOneSubXPowInt hy]
    rw [hfactor]
    exact coeff_mul_pos_of_pos_of_nonneg
      (fun k ↦ coeff_mul_nonneg (coeff_invOneSubXPowInt_nonneg x)
        (coeff_invOneSubXPowInt_nonneg y) k)
      hpos
      (coeff_restrictedPartitionSeries_nonneg Q)
      (by rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_restrictedPartitionSeries]; norm_num)

/-- Topology-free definition of the infinite inverse $q$-Pochhammer product
$(X^a; X^p)_\infty^{-1} = \prod_{k \ge 0} (1 - X^{a + pk})^{-1}$ in `ℤ⟦X⟧`, given at degree $n$
by the $n$-th coefficient of the finite product over $k < n + 1$. -/
noncomputable def invQPochInfSeries (a p : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ coeff n (∏ k ∈ Finset.range (n + 1), invOneSubXPowInt (a + p * k))

lemma invQPochInfSeries_def (a p : ℕ) :
    invQPochInfSeries a p =
      PowerSeries.mk fun n ↦ coeff n (∏ k ∈ Finset.range (n + 1), invOneSubXPowInt (a + p * k)) :=
  rfl

@[simp, grind =]
theorem coeff_invQPochInfSeries (a p n : ℕ) :
    coeff n (invQPochInfSeries a p) =
      coeff n (∏ k ∈ Finset.range (n + 1), invOneSubXPowInt (a + p * k)) :=
  coeff_mk n _

/-- Every coefficient of `invQPochInfSeries a p` is nonnegative. -/
theorem coeff_invQPochInfSeries_nonneg (a p n : ℕ) :
    0 ≤ coeff n (invQPochInfSeries a p) := by
  rw [coeff_invQPochInfSeries]
  exact coeff_prod_nonneg _ (fun k _ m ↦ coeff_invOneSubXPowInt_nonneg (a + p * k) m) n

@[simp, grind =]
theorem constantCoeff_invQPochInfSeries (a p : ℕ) :
    constantCoeff (invQPochInfSeries a p) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_invQPochInfSeries]
  simp

section InvQPochTopology

open scoped PowerSeries.WithPiTopology

/-- For $a > 0$ and $p > 0$, `invQPochInfSeries a p` is the infinite product
$\prod_{k=0}^\infty (1 - X^{a + pk})^{-1}$ in `PowerSeries.WithPiTopology`. -/
theorem hasProd_invQPochInfSeries {a p : ℕ} (ha : 0 < a) (hp : 0 < p) :
    HasProd (fun k : ℕ ↦ invOneSubXPowInt (a + p * k)) (invQPochInfSeries a p) := by
  rw [invQPochInfSeries_def]
  refine WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ Finset.range (n + 1)) fun n k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  have hlt : n < a + p * k := by nlinarith
  exact X_pow_dvd_invOneSubXPowInt_sub_one hlt

/-- For $a > 0$ and $p > 0$, the product $\prod_{k=0}^\infty (1 - X^{a + pk})$ converges in
`PowerSeries.WithPiTopology`. -/
theorem multipliable_one_sub_X_pow_arith {a p : ℕ} (ha : 0 < a) (hp : 0 < p) :
    Multipliable (fun k : ℕ ↦ (1 - (X : ℤ⟦X⟧) ^ (a + p * k))) := by
  refine (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ Finset.range (n + 1))
    fun n k hk ↦ ?_).multipliable
  rw [Finset.mem_range, not_lt] at hk
  have hle : n + 1 ≤ a + p * k := by nlinarith
  refine ⟨-(X : ℤ⟦X⟧) ^ (a + p * k - (n + 1)), ?_⟩
  rw [mul_neg, ← pow_add, Nat.add_sub_of_le hle]
  ring

/-- For $a > 0$ and $p > 0$, `invQPochInfSeries a p` is the inverse of the infinite $q$-Pochhammer
product $\prod_{k=0}^\infty (1 - X^{a + pk})$ in `PowerSeries.WithPiTopology`. -/
theorem invQPochInfSeries_mul_tprod_one_sub {a p : ℕ} (ha : 0 < a) (hp : 0 < p) :
    invQPochInfSeries a p * (∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (a + p * k))) = 1 := by
  have h₁ := hasProd_invQPochInfSeries ha hp
  have h₂ := multipliable_one_sub_X_pow_arith ha hp
  rw [← h₁.tprod_eq, ← h₁.multipliable.tprod_mul h₂]
  have hterm :
      (fun k : ℕ ↦ invOneSubXPowInt (a + p * k) * (1 - (X : ℤ⟦X⟧) ^ (a + p * k))) = fun _ ↦ 1 := by
    funext k
    exact invOneSubXPowInt_mul_one_sub (by omega)
  rw [hterm, tprod_one]

end InvQPochTopology

/-- Shifting law for `invQPochInfSeries`: for $a > 0$ and $p > 0$,
$(X^a; X^p)_\infty^{-1} = (1 - X^a)^{-1} (X^{a+p}; X^p)_\infty^{-1}$. -/
theorem invQPochInfSeries_eq_invOneSubXPowInt_mul {a p : ℕ} (ha : 0 < a) (hp : 0 < p) :
    invQPochInfSeries a p = invOneSubXPowInt a * invQPochInfSeries (a + p) p := by
  open scoped PowerSeries.WithPiTopology in
  have h₁ := hasProd_invQPochInfSeries ha hp
  have h₂ := hasProd_invQPochInfSeries (a := a + p) (p := p) (by omega) hp
  have heq : (fun k : ℕ ↦ invOneSubXPowInt (a + p * (k + 1))) =
      fun k : ℕ ↦ invOneSubXPowInt (a + p + p * k) :=
    funext fun k ↦ congrArg invOneSubXPowInt (by ring)
  have hshift :
      HasProd (fun k : ℕ ↦ invOneSubXPowInt (a + p * (k + 1))) (invQPochInfSeries (a + p) p) := by
    rw [heq]
    exact h₂
  have h0 : invOneSubXPowInt (a + p * 0) = invOneSubXPowInt a := by simp
  rw [← h₁.tprod_eq, tprod_eq_zero_mul' hshift.multipliable, h0, hshift.tprod_eq]

/-- Connection between `invQPochInfSeries a p` and `restrictedPartitionSeries`: for $a > 0$ and
$p > 0$, `invQPochInfSeries a p` is the generating series of partitions into parts of the form
$a + pk$ ($k \in \mathbb{N}$). -/
theorem invQPochInfSeries_eq_restrictedPartitionSeries {a p : ℕ} (ha : 0 < a) (hp : 0 < p) :
    invQPochInfSeries a p = restrictedPartitionSeries (fun m ↦ a ≤ m ∧ p ∣ m - a) := by
  open scoped PowerSeries.WithPiTopology in
  have h₁ := hasProd_invQPochInfSeries ha hp
  have h₂ := hasProd_restrictedPartitionSeries (fun m ↦ a ≤ m ∧ p ∣ m - a)
  symm
  rw [← h₁.tprod_eq, ← h₂.tprod_eq]
  refine tprod_eq_tprod_of_ne_one_bij (fun k ↦ a + p * k.val - 1) ?_ ?_ ?_
  · intro i j hij
    dsimp only at hij
    have hi : 1 ≤ a + p * i.val := by omega
    have hj : 1 ≤ a + p * j.val := by omega
    have hEq : a + p * i.val = a + p * j.val := by omega
    exact Subtype.ext (mul_left_cancel₀ (Nat.ne_of_gt hp) (Nat.add_left_cancel hEq))
  · intro m hm
    simp only [Function.mem_mulSupport, ne_eq, ite_eq_right_iff, not_forall] at hm
    obtain ⟨hcond, hne1⟩ := hm
    obtain ⟨k, hk⟩ := hcond.2
    have hmk : m + 1 = a + p * k := by omega
    have hne' : invOneSubXPowInt (a + p * k) ≠ 1 := by rwa [← hmk]
    refine ⟨⟨k, hne'⟩, ?_⟩
    dsimp only
    omega
  · intro k
    have h1 : a + p * k.val - 1 + 1 = a + p * k.val := by omega
    have hcond : a ≤ a + p * k.val ∧ p ∣ a + p * k.val - a := ⟨by omega, by simp⟩
    simp [h1, hcond]

/-- For $a > 0$ and $p > 0$, `invQPochInfSeries a p` is inverse to
`distinctSignedPartitionSeries (fun m ↦ a ≤ m ∧ p ∣ m - a)`. -/
theorem invQPochInfSeries_mul_distinctSigned_arith {a p : ℕ} (ha : 0 < a) (hp : 0 < p) :
    invQPochInfSeries a p * distinctSignedPartitionSeries (fun m ↦ a ≤ m ∧ p ∣ m - a) = 1 := by
  rw [invQPochInfSeries_eq_restrictedPartitionSeries ha hp]
  exact restrictedPartitionSeries_mul_distinctSignedPartitionSeries _

/-- For $a > 0$ and $p > 0$, the $n$-th coefficient of `invQPochInfSeries a p` equals the number of
partitions of $n$ into parts of the form $a + pk$ ($k \in \mathbb{N}$). -/
theorem coeff_invQPochInfSeries_eq_card_restricted {a p : ℕ} (ha : 0 < a) (hp : 0 < p) (n : ℕ) :
    coeff n (invQPochInfSeries a p) =
      ((Nat.Partition.restricted n (fun m ↦ a ≤ m ∧ p ∣ m - a)).card : ℤ) := by
  rw [invQPochInfSeries_eq_restrictedPartitionSeries ha hp, coeff_restrictedPartitionSeries]

end PartitionSeries

/-! ### Part 4: Non-vacuity witnesses for partition generating series -/

section Witnesses

private lemma coeff_mul_eq_of_X_pow_dvd_sub_one {f g : ℤ⟦X⟧} {n : ℕ}
    (hg : (X : ℤ⟦X⟧) ^ (n + 1) ∣ g - 1) :
    coeff n (f * g) = coeff n f := by
  have hfg : f * g = f + f * (g - 1) := by ring
  rw [hfg, map_add, X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hg f) n (Nat.lt_succ_self n), add_zero]

private lemma coeff_mul_invOneSubXPowInt (f : ℤ⟦X⟧) (s n : ℕ) :
    coeff n (f * invOneSubXPowInt s) =
      ∑ k ∈ Finset.range (n + 1), coeff k f * (if s ∣ n - k then 1 else 0) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_invOneSubXPowInt]

private lemma coeff_mul_one_add_X_pow (f : ℤ⟦X⟧) (k n : ℕ) :
    coeff n (f * (1 + (X : ℤ⟦X⟧) ^ k)) = coeff n f + (if k ≤ n then coeff (n - k) f else 0) := by
  rw [mul_add, mul_one, map_add, coeff_mul_X_pow']

private lemma coeff_mul_one_sub_X_pow (f : ℤ⟦X⟧) (k n : ℕ) :
    coeff n (f * (1 - (X : ℤ⟦X⟧) ^ k)) = coeff n f - (if k ≤ n then coeff (n - k) f else 0) := by
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow']

/-- Concrete non-vacuity witness for `restrictedPartitionSeries` on parts $\ge 2$:
the partitions of $4$ into parts $\ge 2$ are $\{4\}$ and $\{2, 2\}$, so the $4$-th coefficient is
`2`. -/
theorem restrictedPartitionSeries_witness :
    coeff 4 (restrictedPartitionSeries (fun m ↦ 2 ≤ m)) = 2 := by
  have hsplit :
      restrictedPartitionSeries (fun m ↦ 2 ≤ m) =
        (invOneSubXPowInt 2 * invOneSubXPowInt 3 * invOneSubXPowInt 4) *
          restrictedPartitionSeries (fun m ↦ 5 ≤ m) := by
    have hcongr :
        restrictedPartitionSeries (fun m ↦ 2 ≤ m) =
          restrictedPartitionSeries (fun m ↦ (m = 2 ∨ m = 3 ∨ m = 4) ∨ 5 ≤ m) :=
      restrictedPartitionSeries_congr fun m _ ↦ by omega
    have hdisj₁ : ∀ m, ¬ ((m = 2 ∨ m = 3 ∨ m = 4) ∧ 5 ≤ m) := by omega
    have hdisj₂ : ∀ m, ¬ (m = 2 ∧ (m = 3 ∨ m = 4)) := by omega
    have hdisj₃ : ∀ m, ¬ (m = 3 ∧ m = 4) := by omega
    rw [hcongr, restrictedPartitionSeries_or_of_disjoint hdisj₁,
      restrictedPartitionSeries_or_of_disjoint hdisj₂,
      restrictedPartitionSeries_or_of_disjoint hdisj₃,
      restrictedPartitionSeries_eq_invOneSubXPowInt (by omega),
      restrictedPartitionSeries_eq_invOneSubXPowInt (by omega),
      restrictedPartitionSeries_eq_invOneSubXPowInt (by omega)]
    ring
  rw [hsplit, coeff_mul_eq_of_X_pow_dvd_sub_one
    (X_pow_dvd_restrictedPartitionSeries_sub_one fun m _ hm ↦ by omega)]
  simp only [coeff_mul_invOneSubXPowInt, Finset.sum_range_succ, Finset.sum_range_zero,
    coeff_invOneSubXPowInt]
  decide

/-- Concrete non-vacuity witness for `distinctPartitionSeries` on positive parts:
the distinct partitions of $4$ are $\{4\}$ and $\{3, 1\}$, so the $4$-th coefficient is `2`. -/
theorem distinctPartitionSeries_witness :
    coeff 4 (distinctPartitionSeries (fun _ ↦ True)) = 2 := by
  have hsplit :
      distinctPartitionSeries (fun _ ↦ True) =
        (1 * (1 + (X : ℤ⟦X⟧) ^ 1) * (1 + (X : ℤ⟦X⟧) ^ 2) *
          (1 + (X : ℤ⟦X⟧) ^ 3) * (1 + (X : ℤ⟦X⟧) ^ 4)) *
          distinctPartitionSeries (fun m ↦ 5 ≤ m) := by
    have hcongr :
        distinctPartitionSeries (fun _ ↦ True) =
          distinctPartitionSeries (fun m ↦ (m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) ∨ 5 ≤ m) :=
      distinctPartitionSeries_congr fun m _ ↦ ⟨fun _ ↦ by omega, fun _ ↦ trivial⟩
    have hdisj₁ : ∀ m, ¬ ((m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) ∧ 5 ≤ m) := by omega
    have hdisj₂ : ∀ m, ¬ (m = 1 ∧ (m = 2 ∨ m = 3 ∨ m = 4)) := by omega
    have hdisj₃ : ∀ m, ¬ (m = 2 ∧ (m = 3 ∨ m = 4)) := by omega
    have hdisj₄ : ∀ m, ¬ (m = 3 ∧ m = 4) := by omega
    rw [hcongr, distinctPartitionSeries_or_of_disjoint hdisj₁,
      distinctPartitionSeries_or_of_disjoint hdisj₂,
      distinctPartitionSeries_or_of_disjoint hdisj₃,
      distinctPartitionSeries_or_of_disjoint hdisj₄,
      distinctPartitionSeries_eq_one_add (by omega),
      distinctPartitionSeries_eq_one_add (by omega),
      distinctPartitionSeries_eq_one_add (by omega),
      distinctPartitionSeries_eq_one_add (by omega), one_mul]
    ring
  rw [hsplit, coeff_mul_eq_of_X_pow_dvd_sub_one
    (X_pow_dvd_distinctPartitionSeries_sub_one fun m _ hm ↦ by omega)]
  simp only [coeff_mul_one_add_X_pow, coeff_one]
  norm_num

/-- Concrete non-vacuity witness for `distinctSignedPartitionSeries` on positive parts:
the distinct partitions of $4$ are $\{4\}$ (length $1$, sign $-1$) and $\{3, 1\}$ (length $2$,
sign $+1$), so the $4$-th coefficient is `0`, while at $n = 2$ the unique distinct partition is
$\{2\}$ giving coefficient `-1`. -/
theorem distinctSignedPartitionSeries_witness :
    coeff 2 (distinctSignedPartitionSeries (fun _ ↦ True)) = -1 ∧
      coeff 4 (distinctSignedPartitionSeries (fun _ ↦ True)) = 0 := by
  have hsplit :
      distinctSignedPartitionSeries (fun _ ↦ True) =
        (1 * (1 - (X : ℤ⟦X⟧) ^ 1) * (1 - (X : ℤ⟦X⟧) ^ 2) *
          (1 - (X : ℤ⟦X⟧) ^ 3) * (1 - (X : ℤ⟦X⟧) ^ 4)) *
          distinctSignedPartitionSeries (fun m ↦ 5 ≤ m) := by
    have hcongr :
        distinctSignedPartitionSeries (fun _ ↦ True) =
          distinctSignedPartitionSeries (fun m ↦ (m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) ∨ 5 ≤ m) :=
      distinctSignedPartitionSeries_congr fun m _ ↦ ⟨fun _ ↦ by omega, fun _ ↦ trivial⟩
    have hdisj₁ : ∀ m, ¬ ((m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) ∧ 5 ≤ m) := by omega
    have hdisj₂ : ∀ m, ¬ (m = 1 ∧ (m = 2 ∨ m = 3 ∨ m = 4)) := by omega
    have hdisj₃ : ∀ m, ¬ (m = 2 ∧ (m = 3 ∨ m = 4)) := by omega
    have hdisj₄ : ∀ m, ¬ (m = 3 ∧ m = 4) := by omega
    rw [hcongr, distinctSignedPartitionSeries_or_of_disjoint hdisj₁,
      distinctSignedPartitionSeries_or_of_disjoint hdisj₂,
      distinctSignedPartitionSeries_or_of_disjoint hdisj₃,
      distinctSignedPartitionSeries_or_of_disjoint hdisj₄,
      distinctSignedPartitionSeries_eq_one_sub (by omega),
      distinctSignedPartitionSeries_eq_one_sub (by omega),
      distinctSignedPartitionSeries_eq_one_sub (by omega),
      distinctSignedPartitionSeries_eq_one_sub (by omega), one_mul]
    ring
  rw [hsplit,
    coeff_mul_eq_of_X_pow_dvd_sub_one
      (X_pow_dvd_distinctSignedPartitionSeries_sub_one fun m _ hm ↦ by omega),
    coeff_mul_eq_of_X_pow_dvd_sub_one
      (X_pow_dvd_distinctSignedPartitionSeries_sub_one fun m _ hm ↦ by omega)]
  simp only [coeff_mul_one_sub_X_pow, coeff_one]
  norm_num

end Witnesses

end PowerSeries

/-! ### Part 5: Coprime-pair pigeonhole lemmas in $\{1, \dots, p - 1\}$ -/

namespace QSeries

/-- If $p \ge 11$, deleting any four natural numbers $a_1, a_2, a_3, a_4$ from $\{1, \dots, p - 1\}$
still leaves a consecutive pair $(x, x + 1)$ inside $\{1, \dots, p - 1\}$. -/
theorem exists_consecutive_not_mem_four {p : ℕ} (hp : 11 ≤ p) (a₁ a₂ a₃ a₄ : ℕ) :
    ∃ x : ℕ, 1 ≤ x ∧ x + 1 ≤ p - 1 ∧
      x ∉ ({a₁, a₂, a₃, a₄} : Finset ℕ) ∧ x + 1 ∉ ({a₁, a₂, a₃, a₄} : Finset ℕ) := by
  by_contra h
  push Not at h
  have h1 : 1 ∈ ({a₁, a₂, a₃, a₄} : Finset ℕ) ∨ 2 ∈ ({a₁, a₂, a₃, a₄} : Finset ℕ) := by
    by_contra h12; push Not at h12; exact h12.2 (h 1 (by omega) (by omega) h12.1)
  have h3 : 3 ∈ ({a₁, a₂, a₃, a₄} : Finset ℕ) ∨ 4 ∈ ({a₁, a₂, a₃, a₄} : Finset ℕ) := by
    by_contra h34; push Not at h34; exact h34.2 (h 3 (by omega) (by omega) h34.1)
  have h5 : 5 ∈ ({a₁, a₂, a₃, a₄} : Finset ℕ) ∨ 6 ∈ ({a₁, a₂, a₃, a₄} : Finset ℕ) := by
    by_contra h56; push Not at h56; exact h56.2 (h 5 (by omega) (by omega) h56.1)
  have h7 : 7 ∈ ({a₁, a₂, a₃, a₄} : Finset ℕ) ∨ 8 ∈ ({a₁, a₂, a₃, a₄} : Finset ℕ) := by
    by_contra h78; push Not at h78; exact h78.2 (h 7 (by omega) (by omega) h78.1)
  have h9 : 9 ∈ ({a₁, a₂, a₃, a₄} : Finset ℕ) ∨ 10 ∈ ({a₁, a₂, a₃, a₄} : Finset ℕ) := by
    by_contra h90; push Not at h90; exact h90.2 (h 9 (by omega) (by omega) h90.1)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h3 h5 h7 h9
  omega

/-- If $p \ge 11$, deleting any four natural numbers $a_1, a_2, a_3, a_4$ from $\{1, \dots, p - 1\}$
leaves two coprime elements $x, y \in \{1, \dots, p - 1\}$. -/
theorem exists_coprime_not_mem_four {p : ℕ} (hp : 11 ≤ p) (a₁ a₂ a₃ a₄ : ℕ) :
    ∃ x y : ℕ, 1 ≤ x ∧ x < p ∧ 1 ≤ y ∧ y < p ∧
      x ∉ ({a₁, a₂, a₃, a₄} : Finset ℕ) ∧ y ∉ ({a₁, a₂, a₃, a₄} : Finset ℕ) ∧
      Nat.Coprime x y := by
  obtain ⟨x, hx1, hx2, hnx, hnx1⟩ := exists_consecutive_not_mem_four hp a₁ a₂ a₃ a₄
  refine ⟨x, x + 1, hx1, by omega, by omega, by omega, hnx, hnx1, ?_⟩
  simp [Nat.coprime_self_add_right]

/-- If $p \ge 5$ and $0 < l < p$, deleting $\{l, p - l\}$ from $\{1, \dots, p - 1\}$ always
leaves two coprime elements $x, y \in \{1, \dots, p - 1\}$. -/
theorem exists_coprime_not_mem_pair {p l : ℕ} (hp : 5 ≤ p) (hl0 : 0 < l) (hlp : l < p) :
    ∃ x y : ℕ, 1 ≤ x ∧ x < p ∧ 1 ≤ y ∧ y < p ∧
      x ≠ l ∧ x ≠ p - l ∧ y ≠ l ∧ y ≠ p - l ∧ Nat.Coprime x y := by
  by_cases hp5 : p = 5
  · subst hp5
    by_cases hl : l = 1 ∨ l = 4
    · exact ⟨2, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by decide⟩
    · exact ⟨1, 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by decide⟩
  · by_cases hp6 : p = 6
    · subst hp6
      by_cases hl : l = 1 ∨ l = 5
      · exact ⟨2, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          by decide⟩
      · exact ⟨1, 5, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          by decide⟩
    · have hp7 : 7 ≤ p := by omega
      by_cases h12 : (1 ≠ l ∧ 1 ≠ p - l) ∧ (2 ≠ l ∧ 2 ≠ p - l)
      · exact ⟨1, 2, by omega, by omega, by omega, by omega,
          h12.1.1, h12.1.2, h12.2.1, h12.2.2, by decide⟩
      · by_cases h34 : (3 ≠ l ∧ 3 ≠ p - l) ∧ (4 ≠ l ∧ 4 ≠ p - l)
        · exact ⟨3, 4, by omega, by omega, by omega, by omega,
            h34.1.1, h34.1.2, h34.2.1, h34.2.2, by decide⟩
        · refine ⟨5, 6, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, by decide⟩ <;>
            omega

end QSeries
