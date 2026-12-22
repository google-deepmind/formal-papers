module

public import PaperLib.Combinatorics.IntegerTiling.Periodicity
public import PaperLib.Combinatorics.IntegerTiling.StandardSet

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integer Tilings: Shift-Normalized Mask Polynomials and the Coven–Meyerowitz Theorem on `ℤ`

This module extends the periodic tiling theory of $\mathbb{Z}/M\mathbb{Z}$ to arbitrary finite
subsets $A \subset \mathbb{Z}$ (including sets with negative elements and the empty set). By
normalizing $A$ via its minimum element to obtain `Finset.intShiftMaskPoly A`, we define the
prime-power cyclotomic divisor set `Finset.intPrimePowDivisors A` and the Coven–Meyerowitz
conditions `Finset.IntSatisfiesT1 A` and `Finset.IntSatisfiesT2 A`, establish the exact bridge to
cyclic tilings of $\mathbb{Z}/M\mathbb{Z}$, and prove the Coven–Meyerowitz theorem on
$\mathbb{Z}$: sufficiency of `(T1) ∧ (T2)` for translational tiling $A \oplus T = \mathbb{Z}$,
necessity of `(T1)` for all finite tiles, necessity of `(T2)` whenever $|A|$ has at most two
distinct prime factors, equivalence of `Finset.IntCovenMeyerowitzConjecture` with
`ZMod.CovenMeyerowitzConjecture`, and concrete `[Nontrivial]` witnesses on `Finset ℤ`.

## Main declarations

* `Finset.intShiftMaskPoly`, `Finset.intShiftMaskPoly_vadd`,
  `Finset.maskPoly_eq_X_pow_mul_intShiftMaskPoly`,
  `Finset.cyclotomic_dvd_maskPoly_iff_intShiftMaskPoly`: shift-normalized integer mask polynomial
  for arbitrary $A \subset \mathbb{Z}$, translation invariance, and cyclotomic equivalence with
  `Int.maskPoly`.
* `Finset.intPrimePowDivisors`, `Finset.mem_intPrimePowDivisors_iff`,
  `Finset.IntSatisfiesT1`, `Finset.IntSatisfiesT2`,
  `Finset.intSatisfiesT2_of_card_primeFactors_le_one`: prime-power cyclotomic divisor spectrum
  $S_A \subset \mathbb{N}$ and the Coven–Meyerowitz conditions `(T1)` and `(T2)` on `Finset ℤ`.
* `Finset.intPrimePowDivisors_eq_zmod`, `Finset.intSatisfiesT1_iff_zmod`,
  `Finset.intSatisfiesT2_iff_zmod`: exact correspondence between the integer and cyclic
  Coven–Meyerowitz spectra and conditions for periodic tilings.
* `Finset.coven_meyerowitz_int_sufficient`, `Finset.coven_meyerowitz_int_t1_of_isComplement`,
  `Finset.coven_meyerowitz_int_t2_of_card_primeFactors_le_two`,
  `Finset.isComplement_int_iff_intSatisfiesT1_of_card_primeFactors_le_one`: the Coven–Meyerowitz
  theorem on `Finset ℤ`.
* `Finset.IntCovenMeyerowitzConjecture`, `Finset.intCovenMeyerowitzConjecture_iff_zmod`:
  the Coven–Meyerowitz `(T2)` conjecture on $\mathbb{Z}$ and its equivalence with the cyclic
  formulation.
* `Finset.empty_intSatisfiesT2_and_not_intSatisfiesT1_and_not_isComplement`,
  `Finset.exists_isComplement_int_neg_pair`, `Finset.exists_isComplement_int_diam_gt_lcm`,
  `Finset.exists_not_intSatisfiesT1_and_not_isComplement_int`,
  `Finset.exists_intSatisfiesT1_and_not_intSatisfiesT2`: concrete `[Nontrivial]` positive,
  negative, large-diameter, and `(T1) ∧ ¬(T2)` witnesses on `Finset ℤ`.

## References

* Gergely Kiss, Itay Londner, Máté Matolcsi, Gábor Somlai, *Functional tilings and the
  Coven-Meyerowitz tiling conditions*, arXiv:2411.03854 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Polynomial
open scoped Pointwise

namespace Finset

/-! ### Shift-Normalized Integer Mask Polynomial -/

section ShiftMaskPoly

/-- The shift-normalized mask polynomial $A_0(X) = \sum_{a \in A} X^{a - \min A} \in \mathbb{Z}[X]$
of a finite subset $A \subset \mathbb{Z}$, defined as `Int.maskPoly ((-(A.min' h)) +ᵥ A)` when
`h : A.Nonempty` and $0$ when $A = \emptyset$. -/
noncomputable def intShiftMaskPoly (A : Finset ℤ) : Polynomial ℤ :=
  if h : A.Nonempty then Int.maskPoly ((-(A.min' h)) +ᵥ A) else 0

theorem intShiftMaskPoly_def (A : Finset ℤ) :
    intShiftMaskPoly A =
      if h : A.Nonempty then Int.maskPoly ((-(A.min' h)) +ᵥ A) else 0 := by
  rfl

@[simp, grind =]
theorem intShiftMaskPoly_empty : intShiftMaskPoly ∅ = 0 := by
  rw [intShiftMaskPoly_def, dite_eq_right_iff]
  intro h
  exact absurd h Finset.not_nonempty_empty

/-- Unfolding `intShiftMaskPoly A` on a nonempty finite set $A \subset \mathbb{Z}$. -/
theorem intShiftMaskPoly_of_nonempty {A : Finset ℤ} (h : A.Nonempty) :
    intShiftMaskPoly A = Int.maskPoly ((-(A.min' h)) +ᵥ A) := by
  rw [intShiftMaskPoly_def]
  simp only [h, ↓reduceDIte]

private lemma min'_vadd_int (c : ℤ) {A : Finset ℤ} (h : A.Nonempty) :
    (c +ᵥ A).min' h.vadd_finset = c + A.min' h := by
  refine le_antisymm ?_ ?_
  · exact Finset.min'_le _ _ (Finset.vadd_mem_vadd_finset (A.min'_mem h))
  · refine Finset.le_min' _ _ _ fun x hx ↦ ?_
    rcases Finset.mem_vadd_finset.mp hx with ⟨a, ha, rfl⟩
    dsimp only [vadd_eq_add]
    linarith [A.min'_le a ha]

private lemma neg_min'_vadd_nonneg {A : Finset ℤ} (h : A.Nonempty) :
    ∀ x ∈ (-(A.min' h)) +ᵥ A, 0 ≤ x := by
  intro x hx
  rcases Finset.mem_vadd_finset.mp hx with ⟨a, ha, rfl⟩
  have hle := A.min'_le a ha
  dsimp only [vadd_eq_add]
  linarith

@[simp, grind =]
theorem intShiftMaskPoly_singleton (a : ℤ) : intShiftMaskPoly {a} = 1 := by
  have hne : ({a} : Finset ℤ).Nonempty := Finset.singleton_nonempty a
  rw [intShiftMaskPoly_of_nonempty hne]
  have hmin : ({a} : Finset ℤ).min' hne = a := Finset.min'_singleton a
  have hset : ((-({a} : Finset ℤ).min' hne) +ᵥ ({a} : Finset ℤ)) = {0} := by
    rw [hmin]
    ext x
    simp only [Finset.mem_vadd_finset, Finset.mem_singleton, vadd_eq_add]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by subst hy hyx; ring,
      fun hx ↦ ⟨a, rfl, by rw [hx]; ring⟩⟩
  rw [hset, Int.maskPoly_singleton]
  simp

@[simp, grind =]
theorem eval_one_intShiftMaskPoly (A : Finset ℤ) :
    (intShiftMaskPoly A).eval 1 = (A.card : ℤ) := by
  by_cases h : A.Nonempty
  · rw [intShiftMaskPoly_of_nonempty h, Int.eval_one_maskPoly, Finset.card_vadd_finset]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, intShiftMaskPoly_empty]
    simp

@[simp, grind =]
theorem intShiftMaskPoly_eq_zero_iff {A : Finset ℤ} :
    intShiftMaskPoly A = 0 ↔ A = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ intShiftMaskPoly_empty⟩
  by_contra hne
  have hpos : (0 : ℤ) < (A.card : ℤ) :=
    Nat.cast_pos.mpr (Finset.ne_empty_iff_nonempty.mp hne).card_pos
  have heval := eval_one_intShiftMaskPoly A
  rw [h, eval_zero] at heval
  linarith

/-- `intShiftMaskPoly A` is nonzero if and only if $A$ is nonempty. -/
theorem intShiftMaskPoly_ne_zero_iff {A : Finset ℤ} :
    intShiftMaskPoly A ≠ 0 ↔ A.Nonempty := by
  rw [ne_eq, intShiftMaskPoly_eq_zero_iff]
  exact Finset.ne_empty_iff_nonempty

@[simp, grind =]
theorem intShiftMaskPoly_vadd (c : ℤ) (A : Finset ℤ) :
    intShiftMaskPoly (c +ᵥ A) = intShiftMaskPoly A := by
  by_cases h : A.Nonempty
  · have hc : (c +ᵥ A).Nonempty := h.vadd_finset
    rw [intShiftMaskPoly_of_nonempty hc, intShiftMaskPoly_of_nonempty h]
    congr 1
    rw [min'_vadd_int c h, vadd_vadd]
    congr 1
    ring
  · have hemp : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    subst hemp
    simp

/-- For a nonempty nonnegative finite set $A \subset \mathbb{Z}_{\ge 0}$, `Int.maskPoly A` factors
as $X^{\min A}$ times `intShiftMaskPoly A`. -/
theorem maskPoly_eq_X_pow_mul_intShiftMaskPoly {A : Finset ℤ}
    (hA : ∀ a ∈ A, 0 ≤ a) (h : A.Nonempty) :
    Int.maskPoly A = Polynomial.X ^ (A.min' h).toNat * intShiftMaskPoly A := by
  have hmin_nonneg : 0 ≤ A.min' h := hA (A.min' h) (A.min'_mem h)
  have hmin_cast : ((A.min' h).toNat : ℤ) = A.min' h := Int.toNat_of_nonneg hmin_nonneg
  have hrecover : (((A.min' h).toNat : ℤ) +ᵥ ((-(A.min' h)) +ᵥ A)) = A := by
    rw [hmin_cast, vadd_vadd, add_neg_cancel, zero_vadd]
  rw [intShiftMaskPoly_of_nonempty h, ← Int.maskPoly_vadd_nat (neg_min'_vadd_nonneg h), hrecover]

private lemma not_cyclotomic_dvd_X_pow {s : ℕ} (hs : 0 < s) (k : ℕ) :
    ¬ Polynomial.cyclotomic s ℤ ∣ (X : Polynomial ℤ) ^ k := by
  have hnotX : ¬ Polynomial.cyclotomic s ℤ ∣ (X : Polynomial ℤ) := by
    rintro ⟨Q, hQ⟩
    have hQ0 : Q ≠ 0 := fun h0 ↦ by simp [h0] at hQ
    have hdeg := congrArg natDegree hQ
    rw [natDegree_X, natDegree_mul (cyclotomic_ne_zero s ℤ) hQ0,
      natDegree_cyclotomic] at hdeg
    have htot : 0 < s.totient := Nat.totient_pos.mpr hs
    have hQdeg : Q.natDegree = 0 := by omega
    have hc := congrArg (fun P : Polynomial ℤ ↦ P.coeff 0) hQ
    rw [coeff_X_zero, mul_coeff_zero] at hc
    have hcyc0 : (Polynomial.cyclotomic s ℤ).coeff 0 ≠ 0 := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hs) with rfl | hs1
      · rw [cyclotomic_one]; norm_num
      · rw [cyclotomic_coeff_zero ℤ hs1]; norm_num
    have hQc0 : Q.coeff 0 = 0 := (mul_eq_zero.mp hc.symm).resolve_left hcyc0
    have hQ_eq : Q = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hQdeg, hQc0, map_zero]
    exact hQ0 hQ_eq
  induction k with
  | zero =>
    rintro ⟨Q, hQ⟩
    have hQ0 : Q ≠ 0 := fun h0 ↦ by simp [h0] at hQ
    have hdeg := congrArg natDegree hQ
    rw [pow_zero, natDegree_one, natDegree_mul (cyclotomic_ne_zero s ℤ) hQ0,
      natDegree_cyclotomic] at hdeg
    have htot : 0 < s.totient := Nat.totient_pos.mpr hs
    omega
  | succ k ih =>
    rw [pow_succ, ZMod.cyclotomic_dvd_mul_iff hs]
    exact fun h ↦ h.elim ih hnotX

/-- For any $s > 0$ and nonnegative $A \subset \mathbb{Z}_{\ge 0}$, $\Phi_s(X)$ divides
`Int.maskPoly A` in $\mathbb{Z}[X]$ if and only if $\Phi_s(X)$ divides `intShiftMaskPoly A`. -/
theorem cyclotomic_dvd_maskPoly_iff_intShiftMaskPoly {A : Finset ℤ}
    (hA : ∀ a ∈ A, 0 ≤ a) {s : ℕ} (hs : 0 < s) :
    Polynomial.cyclotomic s ℤ ∣ Int.maskPoly A ↔
      Polynomial.cyclotomic s ℤ ∣ intShiftMaskPoly A := by
  by_cases h : A.Nonempty
  · rw [maskPoly_eq_X_pow_mul_intShiftMaskPoly hA h, ZMod.cyclotomic_dvd_mul_iff hs]
    exact ⟨fun hd ↦ hd.resolve_left (not_cyclotomic_dvd_X_pow hs _), Or.inr⟩
  · have hemp : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    subst hemp
    simp

end ShiftMaskPoly

/-! ### Prime-Power Cyclotomic Divisors and `(T1)`, `(T2)` on `Finset ℤ` -/

section PrimePowerCyclotomicAndConditions

/-- The finite set $S_A$ of prime powers $s \ge 1$ whose cyclotomic polynomial $\Phi_s(X)$
divides `intShiftMaskPoly A` in $\mathbb{Z}[X]$. -/
noncomputable def intPrimePowDivisors (A : Finset ℤ) : Finset ℕ :=
  @Finset.filter ℕ
    (fun s ↦ IsPrimePow s ∧ Polynomial.cyclotomic s ℤ ∣ intShiftMaskPoly A)
    (Classical.decPred _)
    (Finset.Icc 1 (2 * (intShiftMaskPoly A).natDegree))

theorem intPrimePowDivisors_def (A : Finset ℤ) :
    intPrimePowDivisors A =
      @Finset.filter ℕ
        (fun s ↦ IsPrimePow s ∧ Polynomial.cyclotomic s ℤ ∣ intShiftMaskPoly A)
        (Classical.decPred _)
        (Finset.Icc 1 (2 * (intShiftMaskPoly A).natDegree)) := by
  rfl

@[simp, grind =]
theorem intPrimePowDivisors_empty : intPrimePowDivisors ∅ = ∅ := by
  simp [intPrimePowDivisors_def]

private lemma le_two_mul_totient_of_isPrimePow {s : ℕ} (hs : IsPrimePow s) :
    s ≤ 2 * s.totient := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff s).mp hs
  rw [Nat.totient_prime_pow hp hk]
  have hp2 : 2 ≤ p := hp.two_le
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  conv_lhs => rw [hk_eq, pow_succ]
  calc p ^ (k - 1) * p ≤ p ^ (k - 1) * (2 * (p - 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (p ^ (k - 1) * (p - 1)) := by ring

@[simp, grind =]
theorem mem_intPrimePowDivisors_iff {A : Finset ℤ} (hA : A.Nonempty) {s : ℕ} :
    s ∈ intPrimePowDivisors A ↔
      IsPrimePow s ∧ Polynomial.cyclotomic s ℤ ∣ intShiftMaskPoly A := by
  rw [intPrimePowDivisors_def, @Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨_, hsP, hdvd⟩ ↦ ⟨hsP, hdvd⟩, fun ⟨hsP, hdvd⟩ ↦ ⟨⟨hsP.pos, ?_⟩, hsP, hdvd⟩⟩
  have hne : intShiftMaskPoly A ≠ 0 := intShiftMaskPoly_ne_zero_iff.mpr hA
  have hdeg : s.totient ≤ (intShiftMaskPoly A).natDegree := by
    rw [← Polynomial.natDegree_cyclotomic s ℤ]
    exact Polynomial.natDegree_le_of_dvd hdvd hne
  exact (le_two_mul_totient_of_isPrimePow hsP).trans (Nat.mul_le_mul_left 2 hdeg)

/-- Every element of `intPrimePowDivisors A` is a prime power. -/
theorem isPrimePow_of_mem_intPrimePowDivisors {A : Finset ℤ} {s : ℕ}
    (hs : s ∈ intPrimePowDivisors A) : IsPrimePow s := by
  rw [intPrimePowDivisors_def, @Finset.mem_filter] at hs
  exact hs.2.1

/-- For every $s \in \mathrm{intPrimePowDivisors}(A)$, $\Phi_s(X) \mid \mathrm{intShiftMaskPoly}(A)$
in $\mathbb{Z}[X]$. -/
theorem cyclotomic_dvd_of_mem_intPrimePowDivisors {A : Finset ℤ} {s : ℕ}
    (hs : s ∈ intPrimePowDivisors A) :
    Polynomial.cyclotomic s ℤ ∣ intShiftMaskPoly A := by
  rw [intPrimePowDivisors_def, @Finset.mem_filter] at hs
  exact hs.2.2

@[simp, grind =]
theorem intPrimePowDivisors_vadd (c : ℤ) (A : Finset ℤ) :
    intPrimePowDivisors (c +ᵥ A) = intPrimePowDivisors A := by
  by_cases hA : A.Nonempty
  · have hc : (c +ᵥ A).Nonempty := hA.vadd_finset
    ext s
    rw [mem_intPrimePowDivisors_iff hc, mem_intPrimePowDivisors_iff hA, intShiftMaskPoly_vadd]
  · have hemp : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst hemp
    simp

/-- The Coven–Meyerowitz counting condition `(T1)` on `Finset ℤ`:
$A_0(1) = \prod_{s \in S_A} \Phi_s(1)$. -/
def IntSatisfiesT1 (A : Finset ℤ) : Prop :=
  (intShiftMaskPoly A).eval 1 =
    ∏ s ∈ intPrimePowDivisors A, (Polynomial.cyclotomic s ℤ).eval 1

theorem intSatisfiesT1_def (A : Finset ℤ) :
    IntSatisfiesT1 A =
      ((intShiftMaskPoly A).eval 1 =
        ∏ s ∈ intPrimePowDivisors A, (Polynomial.cyclotomic s ℤ).eval 1) := by
  rfl

@[grind =]
theorem intSatisfiesT1_iff {A : Finset ℤ} :
    IntSatisfiesT1 A ↔
      (intShiftMaskPoly A).eval 1 =
        ∏ s ∈ intPrimePowDivisors A, (Polynomial.cyclotomic s ℤ).eval 1 := by
  rfl

private lemma eval_one_cyclotomic_primePow {s : ℕ} (hs : IsPrimePow s) :
    (Polynomial.cyclotomic s ℤ).eval 1 = (s.minFac : ℤ) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff s).mp hs
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have : Fact p.Prime := ⟨hp⟩
  rw [eval_one_cyclotomic_prime_pow, hp.pow_minFac hk.ne']

/-- Natural-number formulation of `(T1)` on `Finset ℤ`:
$|A| = \prod_{s \in S_A} \mathrm{minFac}(s)$. -/
theorem intSatisfiesT1_iff_nat {A : Finset ℤ} :
    IntSatisfiesT1 A ↔ A.card = ∏ s ∈ intPrimePowDivisors A, s.minFac := by
  rw [intSatisfiesT1_iff, eval_one_intShiftMaskPoly]
  have hprod : (∏ s ∈ intPrimePowDivisors A, (Polynomial.cyclotomic s ℤ).eval 1) =
      ↑(∏ s ∈ intPrimePowDivisors A, s.minFac) := by
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun s hs ↦
      eval_one_cyclotomic_primePow (isPrimePow_of_mem_intPrimePowDivisors hs)
  rw [hprod, Nat.cast_inj]

/-- Any finite subset $A \subset \mathbb{Z}$ satisfying `IntSatisfiesT1 A` is nonempty. -/
theorem IntSatisfiesT1.nonempty {A : Finset ℤ} (h : IntSatisfiesT1 A) : A.Nonempty := by
  rw [← Finset.ne_empty_iff_nonempty]
  rintro rfl
  rw [intSatisfiesT1_iff, eval_one_intShiftMaskPoly, intPrimePowDivisors_empty] at h
  simp at h

@[simp]
theorem not_intSatisfiesT1_empty : ¬ IntSatisfiesT1 ∅ :=
  fun h ↦ Finset.not_nonempty_empty h.nonempty

@[simp, grind =]
theorem intSatisfiesT1_vadd_iff (c : ℤ) (A : Finset ℤ) :
    IntSatisfiesT1 (c +ᵥ A) ↔ IntSatisfiesT1 A := by
  simp [intSatisfiesT1_iff, intShiftMaskPoly_vadd, intPrimePowDivisors_vadd]

/-- The Coven–Meyerowitz prime-power combination condition `(T2)` on `Finset ℤ`: for every
nonempty pairwise coprime subset $S \subseteq S_A$, $\Phi_{\prod_{s \in S} s}(X)$ divides
`intShiftMaskPoly A` in $\mathbb{Z}[X]$. -/
def IntSatisfiesT2 (A : Finset ℤ) : Prop :=
  ∀ S ⊆ intPrimePowDivisors A,
    (S : Set ℕ).Pairwise Nat.Coprime → S.Nonempty →
      Polynomial.cyclotomic (∏ s ∈ S, s) ℤ ∣ intShiftMaskPoly A

theorem intSatisfiesT2_def (A : Finset ℤ) :
    IntSatisfiesT2 A =
      (∀ S ⊆ intPrimePowDivisors A,
        (S : Set ℕ).Pairwise Nat.Coprime → S.Nonempty →
          Polynomial.cyclotomic (∏ s ∈ S, s) ℤ ∣ intShiftMaskPoly A) := by
  rfl

@[grind =]
theorem intSatisfiesT2_iff {A : Finset ℤ} :
    IntSatisfiesT2 A ↔
      ∀ S ⊆ intPrimePowDivisors A,
        (S : Set ℕ).Pairwise Nat.Coprime → S.Nonempty →
          Polynomial.cyclotomic (∏ s ∈ S, s) ℤ ∣ intShiftMaskPoly A := by
  rfl

@[simp]
theorem intSatisfiesT2_empty : IntSatisfiesT2 ∅ := by
  rw [intSatisfiesT2_iff, intPrimePowDivisors_empty]
  intro S hS _ ⟨s, hs⟩
  exact absurd (hS hs) (Finset.notMem_empty s)

@[simp, grind =]
theorem intSatisfiesT2_vadd_iff (c : ℤ) (A : Finset ℤ) :
    IntSatisfiesT2 (c +ᵥ A) ↔ IntSatisfiesT2 A := by
  simp only [intSatisfiesT2_iff, intPrimePowDivisors_vadd, intShiftMaskPoly_vadd]

/-- Unconditional prime-power base case of `(T2)` on `Finset ℤ`: if $|A|$ has at most one prime
factor, then `IntSatisfiesT2 A` holds unconditionally. -/
theorem intSatisfiesT2_of_card_primeFactors_le_one {A : Finset ℤ}
    (hpf : A.card.primeFactors.card ≤ 1) : IntSatisfiesT2 A := by
  by_cases hAne : A.Nonempty
  · rw [intSatisfiesT2_iff]
    intro S hS hcop hne
    have hsub : (S : Set ℕ).Subsingleton := by
      intro s₁ hs₁ s₂ hs₂
      by_contra hne_s
      have hs₁P := isPrimePow_of_mem_intPrimePowDivisors (hS hs₁)
      have hs₂P := isPrimePow_of_mem_intPrimePowDivisors (hS hs₂)
      have hdvd₁ := cyclotomic_dvd_of_mem_intPrimePowDivisors (hS hs₁)
      have hdvd₂ := cyclotomic_dvd_of_mem_intPrimePowDivisors (hS hs₂)
      have hprim : (Polynomial.cyclotomic s₁ ℤ * Polynomial.cyclotomic s₂ ℤ).IsPrimitive :=
        ((Polynomial.cyclotomic.monic s₁ ℤ).mul (Polynomial.cyclotomic.monic s₂ ℤ)).isPrimitive
      have hmul_dvd : Polynomial.cyclotomic s₁ ℤ * Polynomial.cyclotomic s₂ ℤ ∣
          intShiftMaskPoly A := by
        refine (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hprim).mpr ?_
        rw [Polynomial.map_mul]
        refine IsCoprime.mul_dvd ?_ (map_dvd (Int.castRingHom ℚ) hdvd₁)
          (map_dvd (Int.castRingHom ℚ) hdvd₂)
        simpa [Polynomial.map_cyclotomic] using Polynomial.cyclotomic.isCoprime_rat hne_s
      obtain ⟨Q, hQ⟩ := hmul_dvd
      have heval := congrArg (eval 1) hQ
      rw [eval_one_intShiftMaskPoly, eval_mul, eval_mul, eval_one_cyclotomic_primePow hs₁P,
        eval_one_cyclotomic_primePow hs₂P, ← Nat.cast_mul] at heval
      have hdvd_card : s₁.minFac * s₂.minFac ∣ A.card :=
        Int.ofNat_dvd.mp ⟨Q.eval 1, heval⟩
      have hp₁ : s₁.minFac ∈ A.card.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hs₁P.ne_one,
          (dvd_mul_right _ _).trans hdvd_card, hAne.card_pos.ne'⟩
      have hp₂ : s₂.minFac ∈ A.card.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hs₂P.ne_one,
          (dvd_mul_left _ _).trans hdvd_card, hAne.card_pos.ne'⟩
      have hp_eq : s₁.minFac = s₂.minFac := Finset.card_le_one_iff.mp hpf hp₁ hp₂
      have hg : s₁.minFac ∣ Nat.gcd s₁ s₂ :=
        Nat.dvd_gcd (Nat.minFac_dvd s₁) (hp_eq ▸ Nat.minFac_dvd s₂)
      rw [hcop hs₁ hs₂ hne_s] at hg
      exact (Nat.minFac_prime hs₁P.ne_one).not_dvd_one hg
    obtain ⟨s₀, hs₀⟩ := hne
    have hS_eq : S = {s₀} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hs₀, fun s hs ↦ hsub hs hs₀⟩
    rw [hS_eq, Finset.prod_singleton]
    exact cyclotomic_dvd_of_mem_intPrimePowDivisors (hS hs₀)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne]
    exact intSatisfiesT2_empty

end PrimePowerCyclotomicAndConditions

/-! ### Exact Bridge Between `Finset ℤ` and `ZMod M` Cyclotomic Conditions -/

section CyclicBridge

/-- For an $M$-periodic tiling $A \oplus T = \mathbb{Z}$ with $A \subset \mathbb{Z}_{\ge 0}$,
`intPrimePowDivisors A` coincides with `ZMod.primePowCyclotomicDivisors (A.image Int.cast)`. -/
theorem intPrimePowDivisors_eq_zmod {M : ℕ} [NeZero M] {A : Finset ℤ} {T : Set ℤ}
    (hA : ∀ a ∈ A, 0 ≤ a) (hcomp : AddSubgroup.IsComplement (A : Set ℤ) T)
    (hper : Int.IsPeriod T M) :
    intPrimePowDivisors A =
      ZMod.primePowCyclotomicDivisors (A.image fun a : ℤ ↦ (a : ZMod M)) := by
  have hAne : A.Nonempty := Finset.coe_nonempty.mp hcomp.nonempty_left
  ext s
  rw [mem_intPrimePowDivisors_iff hAne, Int.mem_primePowCyclotomicDivisors_image_iff hA hcomp hper]
  exact and_congr_right fun hsP ↦ (cyclotomic_dvd_maskPoly_iff_intShiftMaskPoly hA hsP.pos).symm

/-- For an $M$-periodic tiling $A \oplus T = \mathbb{Z}$ with $A \subset \mathbb{Z}_{\ge 0}$,
`IntSatisfiesT1 A` is equivalent to `ZMod.SatisfiesT1 (A.image Int.cast)`. -/
theorem intSatisfiesT1_iff_zmod {M : ℕ} [NeZero M] {A : Finset ℤ} {T : Set ℤ}
    (hA : ∀ a ∈ A, 0 ≤ a) (hcomp : AddSubgroup.IsComplement (A : Set ℤ) T)
    (hper : Int.IsPeriod T M) :
    IntSatisfiesT1 A ↔
      ZMod.SatisfiesT1 (A.image fun a : ℤ ↦ (a : ZMod M)) := by
  obtain ⟨hinj, _⟩ := ZMod.exists_isTiling_of_isComplement_periodic hper.2 hcomp
  rw [intSatisfiesT1_iff, ZMod.satisfiesT1_iff, eval_one_intShiftMaskPoly,
    Finset.card_image_of_injOn hinj, intPrimePowDivisors_eq_zmod hA hcomp hper]

/-- For an $M$-periodic tiling $A \oplus T = \mathbb{Z}$ with $A \subset \mathbb{Z}_{\ge 0}$,
`IntSatisfiesT2 A` is equivalent to `ZMod.SatisfiesT2 (A.image Int.cast)`. -/
theorem intSatisfiesT2_iff_zmod {M : ℕ} [NeZero M] {A : Finset ℤ} {T : Set ℤ}
    (hA : ∀ a ∈ A, 0 ≤ a) (hcomp : AddSubgroup.IsComplement (A : Set ℤ) T)
    (hper : Int.IsPeriod T M) :
    IntSatisfiesT2 A ↔
      ZMod.SatisfiesT2 (A.image fun a : ℤ ↦ (a : ZMod M)) := by
  obtain ⟨hinj, _⟩ := ZMod.exists_isTiling_of_isComplement_periodic hper.2 hcomp
  rw [intSatisfiesT2_iff, ZMod.satisfiesT2_iff, ← intPrimePowDivisors_eq_zmod hA hcomp hper]
  refine forall_congr' fun S ↦ imp_congr_right fun hS ↦ imp_congr_right fun hcop ↦
    imp_congr_right fun _ ↦ ?_
  have hmM : (∏ s ∈ S, s) ∣ M :=
    ZMod.prod_dvd_of_pairwise_coprime hcop fun s hs ↦ by
      have hsZ : s ∈ ZMod.primePowCyclotomicDivisors (A.image fun a : ℤ ↦ (a : ZMod M)) :=
        intPrimePowDivisors_eq_zmod hA hcomp hper ▸ hS hs
      exact (ZMod.mem_primePowCyclotomicDivisors_iff.mp hsZ).1
  have hm_pos : 0 < ∏ s ∈ S, s := Nat.pos_of_dvd_of_pos hmM (NeZero.pos M)
  rw [← cyclotomic_dvd_maskPoly_iff_intShiftMaskPoly hA hm_pos,
    Int.cyclotomic_dvd_maskPoly_iff_setMaskPoly hA hinj hmM]

end CyclicBridge

/-! ### The Coven–Meyerowitz Theorem and Conjecture on `Finset ℤ` -/

section CovenMeyerowitzInteger

private lemma coven_meyerowitz_int_sufficient_of_nonneg {A₀ : Finset ℤ}
    (hA₀ : ∀ a ∈ A₀, 0 ≤ a) (hAne : A₀.Nonempty)
    (h1 : IntSatisfiesT1 A₀) (h2 : IntSatisfiesT2 A₀) :
    ∃ T : Set ℤ, AddSubgroup.IsComplement (A₀ : Set ℤ) T := by
  set S₀ := intPrimePowDivisors A₀
  set L : ℕ := S₀.lcm id
  have hL_ne : L ≠ 0 := by
    intro h0
    rcases Finset.lcm_eq_zero_iff.mp h0 with ⟨s, hs, hs0⟩
    exact (isPrimePow_of_mem_intPrimePowDivisors hs).ne_zero hs0
  have hL_pos : 0 < L := Nat.pos_of_ne_zero hL_ne
  set K : ℕ := (A₀.max' hAne).toNat + 1
  set M : ℕ := L * K
  have hM_pos : 0 < M := Nat.mul_pos hL_pos (Nat.succ_pos _)
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hlt_M : ∀ a ∈ A₀, a.toNat < M := fun a ha ↦ by
    have ha_le : a.toNat ≤ (A₀.max' hAne).toNat :=
      Int.toNat_le_toNat (A₀.le_max' a ha)
    have hK_le : K ≤ M := by
      calc K = 1 * K := (one_mul K).symm
        _ ≤ L * K := Nat.mul_le_mul_right K (Nat.succ_le_of_lt hL_pos)
    omega
  have hinj : Set.InjOn (fun a : ℤ ↦ (a : ZMod M)) A₀ := by
    intro a₁ ha₁ a₂ ha₂ heq
    have ha₁_cast : a₁ = (a₁.toNat : ℤ) := (Int.toNat_of_nonneg (hA₀ a₁ ha₁)).symm
    have ha₂_cast : a₂ = (a₂.toNat : ℤ) := (Int.toNat_of_nonneg (hA₀ a₂ ha₂)).symm
    have hnat_eq : ((a₁.toNat : ℕ) : ZMod M) = ((a₂.toNat : ℕ) : ZMod M) := by
      dsimp only at heq
      rw [ha₁_cast, ha₂_cast, Int.cast_natCast, Int.cast_natCast] at heq
      exact heq
    have hmod : a₁.toNat ≡ a₂.toNat [MOD M] := (ZMod.natCast_eq_natCast_iff _ _ M).mp hnat_eq
    have htoNat : a₁.toNat = a₂.toNat := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt (hlt_M a₁ ha₁), Nat.mod_eq_of_lt (hlt_M a₂ ha₂)] at hmod
      exact hmod
    rw [ha₁_cast, ha₂_cast, htoNat]
  set Abar : Finset (ZMod M) := A₀.image fun a : ℤ ↦ (a : ZMod M)
  have hS_eq : ZMod.primePowCyclotomicDivisors Abar = S₀ := by
    ext s
    rw [ZMod.mem_primePowCyclotomicDivisors_iff, mem_intPrimePowDivisors_iff hAne]
    refine ⟨fun ⟨hsM, hsP, hdvd⟩ ↦ ⟨hsP, ?_⟩, fun ⟨hsP, hdvd⟩ ↦ ?_⟩
    · exact (cyclotomic_dvd_maskPoly_iff_intShiftMaskPoly hA₀ hsP.pos).mp
        ((Int.cyclotomic_dvd_maskPoly_iff_setMaskPoly hA₀ hinj hsM).mpr hdvd)
    · have hsL : s ∣ L := Finset.dvd_lcm
        ((mem_intPrimePowDivisors_iff hAne).mpr ⟨hsP, hdvd⟩)
      have hsM : s ∣ M := hsL.trans (dvd_mul_right L K)
      exact ⟨hsM, hsP, (Int.cyclotomic_dvd_maskPoly_iff_setMaskPoly hA₀ hinj hsM).mp
        ((cyclotomic_dvd_maskPoly_iff_intShiftMaskPoly hA₀ hsP.pos).mpr hdvd)⟩
  have hT1_bar : ZMod.SatisfiesT1 Abar := by
    rw [ZMod.satisfiesT1_iff, hS_eq, Finset.card_image_of_injOn hinj,
      ← eval_one_intShiftMaskPoly A₀]
    exact intSatisfiesT1_iff.mp h1
  have hT2_bar : ZMod.SatisfiesT2 Abar := by
    rw [ZMod.satisfiesT2_iff, hS_eq]
    intro S hS hcop hne
    have hmM : (∏ s ∈ S, s) ∣ M :=
      ZMod.prod_dvd_of_pairwise_coprime hcop fun s hs ↦
        (Finset.dvd_lcm (hS hs)).trans (dvd_mul_right L K)
    have hm_pos : 0 < ∏ s ∈ S, s := Nat.pos_of_dvd_of_pos hmM hM_pos
    exact (Int.cyclotomic_dvd_maskPoly_iff_setMaskPoly hA₀ hinj hmM).mp
      ((cyclotomic_dvd_maskPoly_iff_intShiftMaskPoly hA₀ hm_pos).mpr
        (intSatisfiesT2_iff.mp h2 S hS hcop hne))
  have htil : ZMod.IsTiling Abar (ZMod.complementStandardSet Abar) :=
    ZMod.isTiling_complementStandardSet_of_satisfiesT1_of_satisfiesT2 hT1_bar hT2_bar
  exact ⟨ZMod.periodicComplement M (ZMod.complementStandardSet Abar),
    htil.isComplement_of_injOn_periodicComplement hinj⟩

/-- **Coven–Meyerowitz `(T1) ∧ (T2)` Sufficiency on `ℤ`**: every finite subset
$A \subset \mathbb{Z}$ satisfying both `IntSatisfiesT1 A` and `IntSatisfiesT2 A` tiles
$\mathbb{Z}$ by translation with a periodic complement $T \subseteq \mathbb{Z}$. -/
theorem coven_meyerowitz_int_sufficient {A : Finset ℤ}
    (h1 : IntSatisfiesT1 A) (h2 : IntSatisfiesT2 A) :
    ∃ T : Set ℤ, AddSubgroup.IsComplement (A : Set ℤ) T := by
  have hAne : A.Nonempty := h1.nonempty
  set aMin : ℤ := A.min' hAne
  set A₀ : Finset ℤ := (-aMin) +ᵥ A
  have h1₀ : IntSatisfiesT1 A₀ := (intSatisfiesT1_vadd_iff (-aMin) A).mpr h1
  have h2₀ : IntSatisfiesT2 A₀ := (intSatisfiesT2_vadd_iff (-aMin) A).mpr h2
  obtain ⟨T, hT⟩ := coven_meyerowitz_int_sufficient_of_nonneg
    (neg_min'_vadd_nonneg hAne) hAne.vadd_finset h1₀ h2₀
  refine ⟨T, ?_⟩
  have hrecover : ((aMin +ᵥ A₀ : Finset ℤ) : Set ℤ) = (A : Set ℤ) := by
    rw [vadd_vadd, add_neg_cancel, zero_vadd]
  rw [← hrecover, Finset.coe_vadd_finset]
  exact hT.vadd_left aMin

/-- **Coven–Meyerowitz Necessity of `(T1)` on `ℤ`**: every finite subset $A \subset \mathbb{Z}$
that admits a translational tiling complement $T \subseteq \mathbb{Z}$ satisfies
`IntSatisfiesT1 A`. -/
theorem coven_meyerowitz_int_t1_of_isComplement {A : Finset ℤ} {T : Set ℤ}
    (h : AddSubgroup.IsComplement (A : Set ℤ) T) : IntSatisfiesT1 A := by
  have hAne : A.Nonempty := Finset.coe_nonempty.mp h.nonempty_left
  set aMin : ℤ := A.min' hAne
  set A₀ : Finset ℤ := (-aMin) +ᵥ A
  have h₀ : AddSubgroup.IsComplement (A₀ : Set ℤ) T := by
    rw [Finset.coe_vadd_finset]
    exact h.vadd_left (-aMin)
  obtain ⟨M, hper⟩ := h₀.exists_isPeriod_of_finset
  have : NeZero M := ⟨hper.1.ne'⟩
  obtain ⟨_, B, _, htil⟩ := ZMod.exists_isTiling_of_isComplement_periodic hper.2 h₀
  rw [← intSatisfiesT1_vadd_iff (-aMin) A]
  exact (intSatisfiesT1_iff_zmod (neg_min'_vadd_nonneg hAne) h₀ hper).mpr htil.satisfiesT1_left

/-- **Coven–Meyerowitz Two-Prime `(T2)` Theorem on `ℤ`**: if $A \subset \mathbb{Z}$ tiles
$\mathbb{Z}$ by translation ($A \oplus T = \mathbb{Z}$) and $|A|$ has at most two distinct prime
factors, then $A$ satisfies `IntSatisfiesT2 A`. -/
theorem coven_meyerowitz_int_t2_of_card_primeFactors_le_two {A : Finset ℤ} {T : Set ℤ}
    (h : AddSubgroup.IsComplement (A : Set ℤ) T) (hpf : A.card.primeFactors.card ≤ 2) :
    IntSatisfiesT2 A := by
  have hAne : A.Nonempty := Finset.coe_nonempty.mp h.nonempty_left
  set aMin : ℤ := A.min' hAne
  set A₀ : Finset ℤ := (-aMin) +ᵥ A
  have h₀ : AddSubgroup.IsComplement (A₀ : Set ℤ) T := by
    rw [Finset.coe_vadd_finset]
    exact h.vadd_left (-aMin)
  obtain ⟨M, hper⟩ := h₀.exists_isPeriod_of_finset
  have : NeZero M := ⟨hper.1.ne'⟩
  obtain ⟨hinj, B, _, htil⟩ := ZMod.exists_isTiling_of_isComplement_periodic hper.2 h₀
  have hpf₀ : (A₀.image fun a : ℤ ↦ (a : ZMod M)).card.primeFactors.card ≤ 2 := by
    rwa [Finset.card_image_of_injOn hinj, Finset.card_vadd_finset]
  rw [← intSatisfiesT2_vadd_iff (-aMin) A]
  exact (intSatisfiesT2_iff_zmod (neg_min'_vadd_nonneg hAne) h₀ hper).mpr
    (htil.satisfiesT2_of_card_primeFactors_le_two hpf₀)

/-- If $A \subset \mathbb{Z}$ tiles $\mathbb{Z}$ and $|A|$ has at most one prime factor, then
`IntSatisfiesT2 A` holds. -/
theorem coven_meyerowitz_int_t2_of_card_primeFactors_le_one {A : Finset ℤ} {T : Set ℤ}
    (_h : AddSubgroup.IsComplement (A : Set ℤ) T) (hpf : A.card.primeFactors.card ≤ 1) :
    IntSatisfiesT2 A :=
  intSatisfiesT2_of_card_primeFactors_le_one hpf

/-- If $A \subset \mathbb{Z}$ tiles $\mathbb{Z}$ and $|A|$ is a prime power, then
`IntSatisfiesT2 A` holds. -/
theorem coven_meyerowitz_int_t2_of_isPrimePow_card {A : Finset ℤ} {T : Set ℤ}
    (h : AddSubgroup.IsComplement (A : Set ℤ) T) (hp : IsPrimePow A.card) :
    IntSatisfiesT2 A := by
  obtain ⟨p, k, hp', hk, hcard⟩ := (isPrimePow_nat_iff A.card).mp hp
  have hpf : A.card.primeFactors.card ≤ 2 := by
    rw [← hcard, Nat.primeFactors_prime_pow hk.ne' hp', Finset.card_singleton]
    omega
  exact coven_meyerowitz_int_t2_of_card_primeFactors_le_two h hpf

/-- Complete characterization of prime-power integer tiles: when $|A|$ has at most one prime
factor, $A \subset \mathbb{Z}$ tiles $\mathbb{Z}$ by translation if and only if
`IntSatisfiesT1 A`. -/
theorem isComplement_int_iff_intSatisfiesT1_of_card_primeFactors_le_one {A : Finset ℤ}
    (hpf : A.card.primeFactors.card ≤ 1) :
    (∃ T : Set ℤ, AddSubgroup.IsComplement (A : Set ℤ) T) ↔ IntSatisfiesT1 A :=
  ⟨fun ⟨_, h⟩ ↦ coven_meyerowitz_int_t1_of_isComplement h,
    fun h1 ↦ coven_meyerowitz_int_sufficient h1 (intSatisfiesT2_of_card_primeFactors_le_one hpf)⟩

/-- The **Coven–Meyerowitz `(T2)` Conjecture on $\mathbb{Z}$**: for every finite subset
$A \subset \mathbb{Z}$ that admits a translational tiling complement $T \subseteq \mathbb{Z}$
($A \oplus T = \mathbb{Z}$), $A$ satisfies `IntSatisfiesT2 A`. -/
def IntCovenMeyerowitzConjecture : Prop :=
  ∀ (A : Finset ℤ) (T : Set ℤ), AddSubgroup.IsComplement (A : Set ℤ) T → IntSatisfiesT2 A

theorem intCovenMeyerowitzConjecture_def :
    IntCovenMeyerowitzConjecture =
      ∀ (A : Finset ℤ) (T : Set ℤ), AddSubgroup.IsComplement (A : Set ℤ) T → IntSatisfiesT2 A := by
  rfl

@[simp, grind =]
theorem intCovenMeyerowitzConjecture_iff :
    IntCovenMeyerowitzConjecture ↔
      ∀ (A : Finset ℤ) (T : Set ℤ), AddSubgroup.IsComplement (A : Set ℤ) T → IntSatisfiesT2 A := by
  rfl

/-- Exact equivalence between the Coven–Meyerowitz `(T2)` conjecture on `Finset ℤ` and the
cyclic Coven–Meyerowitz conjecture on `Finset (ZMod M)`. -/
theorem intCovenMeyerowitzConjecture_iff_zmod :
    IntCovenMeyerowitzConjecture ↔ ZMod.CovenMeyerowitzConjecture := by
  refine ⟨fun hInt M _ A B htil ↦ ?_, fun hZMod A T hcomp ↦ ?_⟩
  · set Aint : Finset ℤ := ZMod.liftToInt A
    set T : Set ℤ := ZMod.periodicComplement M B
    have hcomp : AddSubgroup.IsComplement (Aint : Set ℤ) T :=
      htil.isComplement_liftToInt_periodicComplement
    have hAint : ∀ z ∈ Aint, 0 ≤ z := fun _ hz ↦ ZMod.liftToInt_nonneg hz
    have hper : Int.IsPeriod T M := ZMod.isPeriod_periodicComplement B
    have hT2 := (intSatisfiesT2_iff_zmod hAint hcomp hper).mp (hInt Aint T hcomp)
    have himg : (Aint.image fun z : ℤ ↦ (z : ZMod M)) = A := by
      ext a
      simp only [Aint, Finset.mem_image, ZMod.mem_liftToInt_iff]
      refine ⟨?_, fun ha ↦ ⟨(a.val : ℤ), ⟨a, ha, rfl⟩,
        by rw [Int.cast_natCast, ZMod.natCast_zmod_val]⟩⟩
      rintro ⟨z, ⟨a', ha', rfl⟩, rfl⟩
      rwa [Int.cast_natCast, ZMod.natCast_zmod_val]
    rwa [himg] at hT2
  · have hAne : A.Nonempty := Finset.coe_nonempty.mp hcomp.nonempty_left
    set aMin : ℤ := A.min' hAne
    set A₀ : Finset ℤ := (-aMin) +ᵥ A
    have h₀ : AddSubgroup.IsComplement (A₀ : Set ℤ) T := by
      rw [Finset.coe_vadd_finset]
      exact hcomp.vadd_left (-aMin)
    obtain ⟨M, hper⟩ := h₀.exists_isPeriod_of_finset
    have : NeZero M := ⟨hper.1.ne'⟩
    obtain ⟨_, B, _, htil⟩ := ZMod.exists_isTiling_of_isComplement_periodic hper.2 h₀
    rw [← intSatisfiesT2_vadd_iff (-aMin) A]
    exact (intSatisfiesT2_iff_zmod (neg_min'_vadd_nonneg hAne) h₀ hper).mpr
      (hZMod M (A₀.image fun a : ℤ ↦ (a : ZMod M)) B htil)

end CovenMeyerowitzInteger

/-! ### Concrete `[Nontrivial]` Witnesses on `Finset ℤ` -/

section Witnesses

private lemma not_dvd_of_eq_mul_add_rem {D P Q R : Polynomial ℤ}
    (heq : P = D * Q + R) (hR0 : R ≠ 0) (hdeg : R.natDegree < D.natDegree) :
    ¬ D ∣ P := by
  intro hdvd
  have hdvdR : D ∣ R := by
    have hsub := dvd_sub hdvd (dvd_mul_right D Q)
    rwa [heq, add_sub_cancel_left] at hsub
  exact absurd (Polynomial.natDegree_le_of_dvd hdvdR hR0) (not_le.mpr hdeg)

private lemma prime_pow_eq_of_minFac_dvd {s : ℕ} (hs : IsPrimePow s) {p : ℕ} (hp : p.Prime)
    (hmin : s.minFac = p) : ∃ k : ℕ, 0 < k ∧ s = p ^ k := by
  obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff s).mp hs
  rw [hq.pow_minFac hk.ne'] at hmin
  subst hmin
  exact ⟨k, hk, rfl⟩

/-- Empty-set boundary witness: `∅ : Finset ℤ` fails `(T1)`, satisfies `(T2)` vacuously, and
cannot tile `ℤ`. -/
theorem empty_intSatisfiesT2_and_not_intSatisfiesT1_and_not_isComplement :
    ¬ IntSatisfiesT1 ∅ ∧ IntSatisfiesT2 ∅ ∧
      ∀ T : Set ℤ, ¬ AddSubgroup.IsComplement (∅ : Set ℤ) T :=
  ⟨not_intSatisfiesT1_empty, intSatisfiesT2_empty, fun _ h ↦ by
    obtain ⟨_, hx⟩ := h.nonempty_left
    simp at hx⟩

/-- Concrete `[Nontrivial]` positive witness with negative integers: $A = \{-1, 1\}$ has
`intShiftMaskPoly A = 1 + X^2 = \Phi_4(X)`, satisfies `(T1)` and `(T2)` with $S_A = \{4\}$, and
tiles $\mathbb{Z}$ with $T = 4\mathbb{Z} \cup (1 + 4\mathbb{Z})$. -/
theorem exists_isComplement_int_neg_pair :
    ∃ (A : Finset ℤ) (T : Set ℤ),
      (∃ a ∈ A, a < 0) ∧
      A.card = 2 ∧
      IntSatisfiesT1 A ∧
      IntSatisfiesT2 A ∧
      AddSubgroup.IsComplement (A : Set ℤ) T := by
  let A : Finset ℤ := {-1, 1}
  have hneg : ∃ a ∈ A, a < 0 := ⟨-1, by decide, by decide⟩
  have hcard : A.card = 2 := by decide
  have hAne : A.Nonempty := ⟨-1, by decide⟩
  have hmin : A.min' hAne = -1 := (Finset.min'_eq_iff A hAne (-1)).mpr ⟨by decide, by decide⟩
  have hshift_set : ((-(A.min' hAne)) +ᵥ A) = ({0, 2} : Finset ℤ) := by
    rw [hmin]; decide
  have hpoly : intShiftMaskPoly A = 1 + X ^ 2 := by
    rw [intShiftMaskPoly_of_nonempty hAne, hshift_set, Int.maskPoly_def]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num
  have h4eq : Polynomial.cyclotomic 4 ℤ = 1 + X ^ 2 := by
    have h4 := cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1) Nat.prime_two
    norm_num [Finset.sum_range_succ] at h4
    exact h4
  have h4P : IsPrimePow 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl]
    exact Nat.prime_two.isPrimePow.pow (by decide)
  have hdvd4 : Polynomial.cyclotomic 4 ℤ ∣ intShiftMaskPoly A := ⟨1, by rw [hpoly, h4eq]; ring⟩
  have hSA : intPrimePowDivisors A = {4} := by
    ext s
    rw [mem_intPrimePowDivisors_iff hAne, Finset.mem_singleton]
    refine ⟨fun ⟨hsP, hdvd⟩ ↦ ?_, by rintro rfl; exact ⟨h4P, hdvd4⟩⟩
    obtain ⟨Q, hQ⟩ := hdvd
    have heval := congrArg (eval 1) hQ
    rw [eval_one_intShiftMaskPoly, hcard, eval_mul, eval_one_cyclotomic_primePow hsP] at heval
    have hmin_dvd : s.minFac ∣ 2 := Int.ofNat_dvd.mp ⟨Q.eval 1, heval⟩
    have hmin2 : s.minFac = 2 :=
      ((Nat.prime_two.dvd_iff_eq (Nat.minFac_prime hsP.ne_one).ne_one).mp hmin_dvd).symm
    obtain ⟨k, hk, rfl⟩ := prime_pow_eq_of_minFac_dvd hsP Nat.prime_two hmin2
    have hdeg_le : (2 ^ k).totient ≤ (intShiftMaskPoly A).natDegree := by
      rw [← Polynomial.natDegree_cyclotomic (2 ^ k) ℤ]
      exact Polynomial.natDegree_le_of_dvd ⟨Q, hQ⟩ (intShiftMaskPoly_ne_zero_iff.mpr hAne)
    have hdegA : (intShiftMaskPoly A).natDegree = 2 := by rw [hpoly]; compute_degree!
    rw [Nat.totient_prime_pow Nat.prime_two hk, hdegA] at hdeg_le
    have hk_le : k ≤ 2 := by
      by_contra hgt
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k - 1)
      omega
    interval_cases k
    · exfalso
      have h2eq : Polynomial.cyclotomic 2 ℤ = 1 + X := by rw [cyclotomic_two]; ring
      have hev := congrArg (eval (-1)) hQ
      rw [hpoly, pow_one, h2eq] at hev
      norm_num at hev
    · rfl
  have hT1 : IntSatisfiesT1 A := by
    rw [intSatisfiesT1_iff, eval_one_intShiftMaskPoly, hcard, hSA, Finset.prod_singleton, h4eq]
    norm_num
  have hT2 : IntSatisfiesT2 A :=
    intSatisfiesT2_of_card_primeFactors_le_one (by
      rw [hcard, Nat.Prime.primeFactors Nat.prime_two, Finset.card_singleton])
  obtain ⟨T, hT⟩ := coven_meyerowitz_int_sufficient hT1 hT2
  exact ⟨A, T, hneg, hcard, hT1, hT2, hT⟩

/-- Concrete `[Nontrivial]` witness whose diameter exceeds $\mathrm{lcm}(S_A)$: for
$A = \{-1, 2\}$, $S_A = \{2\}$ has $\mathrm{lcm}(S_A) = 2 < 3 = \max A - \min A$, yet $A$
satisfies `(T1)` and `(T2)` and tiles $\mathbb{Z}$. -/
theorem exists_isComplement_int_diam_gt_lcm :
    ∃ (A : Finset ℤ) (T : Set ℤ) (hAne : A.Nonempty),
      (∃ a ∈ A, a < 0) ∧
      (intPrimePowDivisors A).lcm id < (A.max' hAne - A.min' hAne).toNat ∧
      IntSatisfiesT1 A ∧
      IntSatisfiesT2 A ∧
      AddSubgroup.IsComplement (A : Set ℤ) T := by
  let A : Finset ℤ := {-1, 2}
  have hAne : A.Nonempty := ⟨-1, by decide⟩
  have hneg : ∃ a ∈ A, a < 0 := ⟨-1, by decide, by decide⟩
  have hcard : A.card = 2 := by decide
  have hmin : A.min' hAne = -1 := (Finset.min'_eq_iff A hAne (-1)).mpr ⟨by decide, by decide⟩
  have hmax : A.max' hAne = 2 := (Finset.max'_eq_iff A hAne 2).mpr ⟨by decide, by decide⟩
  have hshift_set : ((-(A.min' hAne)) +ᵥ A) = ({0, 3} : Finset ℤ) := by
    rw [hmin]; decide
  have hpoly : intShiftMaskPoly A = 1 + X ^ 3 := by
    rw [intShiftMaskPoly_of_nonempty hAne, hshift_set, Int.maskPoly_def]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num
  have hdvd2 : Polynomial.cyclotomic 2 ℤ ∣ intShiftMaskPoly A := by
    refine ⟨1 - X + X ^ 2, ?_⟩
    rw [hpoly, cyclotomic_two]; ring
  have hnot4 : ¬ Polynomial.cyclotomic 4 ℤ ∣ intShiftMaskPoly A := by
    have h4eq : Polynomial.cyclotomic 4 ℤ = 1 + X ^ 2 := by
      have h4 := cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1) Nat.prime_two
      norm_num [Finset.sum_range_succ] at h4
      exact h4
    rw [h4eq]
    refine not_dvd_of_eq_mul_add_rem (Q := X) (R := 1 - X) (by rw [hpoly]; ring) ?_ ?_
    · intro h0
      have hc := congrArg (fun P : Polynomial ℤ ↦ P.coeff 0) h0
      norm_num at hc
    · have hd1 : (1 - X : Polynomial ℤ).natDegree = 1 := by compute_degree!
      have hd2 : (1 + X ^ 2 : Polynomial ℤ).natDegree = 2 := by compute_degree!
      omega
  have hSA : intPrimePowDivisors A = {2} := by
    ext s
    rw [mem_intPrimePowDivisors_iff hAne, Finset.mem_singleton]
    refine ⟨fun ⟨hsP, hdvd⟩ ↦ ?_, by rintro rfl; exact ⟨Nat.prime_two.isPrimePow, hdvd2⟩⟩
    obtain ⟨Q, hQ⟩ := hdvd
    have heval := congrArg (eval 1) hQ
    rw [eval_one_intShiftMaskPoly, hcard, eval_mul, eval_one_cyclotomic_primePow hsP] at heval
    have hmin_dvd : s.minFac ∣ 2 := Int.ofNat_dvd.mp ⟨Q.eval 1, heval⟩
    have hmin2 : s.minFac = 2 :=
      ((Nat.prime_two.dvd_iff_eq (Nat.minFac_prime hsP.ne_one).ne_one).mp hmin_dvd).symm
    obtain ⟨k, hk, rfl⟩ := prime_pow_eq_of_minFac_dvd hsP Nat.prime_two hmin2
    have hdeg_le : (2 ^ k).totient ≤ (intShiftMaskPoly A).natDegree := by
      rw [← Polynomial.natDegree_cyclotomic (2 ^ k) ℤ]
      exact Polynomial.natDegree_le_of_dvd ⟨Q, hQ⟩ (intShiftMaskPoly_ne_zero_iff.mpr hAne)
    have hdegA : (intShiftMaskPoly A).natDegree = 3 := by rw [hpoly]; compute_degree!
    rw [Nat.totient_prime_pow Nat.prime_two hk, hdegA] at hdeg_le
    have hk_le : k ≤ 2 := by
      by_contra hgt
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k - 1)
      omega
    interval_cases k
    · rfl
    · exact absurd ⟨Q, hQ⟩ hnot4
  have hT1 : IntSatisfiesT1 A := by
    rw [intSatisfiesT1_iff, eval_one_intShiftMaskPoly, hcard, hSA, Finset.prod_singleton,
      cyclotomic_two]
    norm_num
  have hT2 : IntSatisfiesT2 A :=
    intSatisfiesT2_of_card_primeFactors_le_one (by
      rw [hcard, Nat.Prime.primeFactors Nat.prime_two, Finset.card_singleton])
  obtain ⟨T, hT⟩ := coven_meyerowitz_int_sufficient hT1 hT2
  have hlt : (intPrimePowDivisors A).lcm id < (A.max' hAne - A.min' hAne).toNat := by
    rw [hSA, hmax, hmin]
    decide
  exact ⟨A, T, hAne, hneg, hlt, hT1, hT2, hT⟩

/-- Concrete `[Nontrivial]` negative witness on `Finset ℤ`: $A = \{-1, 0, 2\}$ has $|A| = 3$,
fails `IntSatisfiesT1 A` (with $S_A = \emptyset$), and cannot tile $\mathbb{Z}$. -/
theorem exists_not_intSatisfiesT1_and_not_isComplement_int :
    ∃ A : Finset ℤ,
      (∃ a ∈ A, a < 0) ∧
      A.card = 3 ∧
      ¬ IntSatisfiesT1 A ∧
      ∀ T : Set ℤ, ¬ AddSubgroup.IsComplement (A : Set ℤ) T := by
  let A : Finset ℤ := {-1, 0, 2}
  have hneg : ∃ a ∈ A, a < 0 := ⟨-1, by decide, by decide⟩
  have hcard : A.card = 3 := by decide
  have hAne : A.Nonempty := ⟨-1, by decide⟩
  have hmin : A.min' hAne = -1 := (Finset.min'_eq_iff A hAne (-1)).mpr ⟨by decide, by decide⟩
  have hshift_set : ((-(A.min' hAne)) +ᵥ A) = ({0, 1, 3} : Finset ℤ) := by
    rw [hmin]; decide
  have hpoly : intShiftMaskPoly A = 1 + X + X ^ 3 := by
    rw [intShiftMaskPoly_of_nonempty hAne, hshift_set, Int.maskPoly_def]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num; ring
  have hnot3 : ¬ Polynomial.cyclotomic 3 ℤ ∣ intShiftMaskPoly A := by
    rw [cyclotomic_three]
    refine not_dvd_of_eq_mul_add_rem (Q := X - 1) (R := X + 2) (by rw [hpoly]; ring) ?_ ?_
    · intro h0
      have hc := congrArg (fun P : Polynomial ℤ ↦ P.coeff 0) h0
      norm_num at hc
    · have hd1 : (X + 2 : Polynomial ℤ).natDegree = 1 := by compute_degree!
      have hd2 : (X ^ 2 + X + 1 : Polynomial ℤ).natDegree = 2 := by compute_degree!
      omega
  have hSA : intPrimePowDivisors A = ∅ := by
    ext s
    rw [mem_intPrimePowDivisors_iff hAne]
    refine ⟨fun ⟨hsP, hdvd⟩ ↦ ?_, fun h ↦ absurd h (Finset.notMem_empty s)⟩
    obtain ⟨Q, hQ⟩ := hdvd
    have heval := congrArg (eval 1) hQ
    rw [eval_one_intShiftMaskPoly, hcard, eval_mul, eval_one_cyclotomic_primePow hsP] at heval
    have hmin_dvd : s.minFac ∣ 3 := Int.ofNat_dvd.mp ⟨Q.eval 1, heval⟩
    have h3 : Nat.Prime 3 := by decide
    have hmin3 : s.minFac = 3 :=
      ((h3.dvd_iff_eq (Nat.minFac_prime hsP.ne_one).ne_one).mp hmin_dvd).symm
    obtain ⟨k, hk, rfl⟩ := prime_pow_eq_of_minFac_dvd hsP h3 hmin3
    have hdeg_le : (3 ^ k).totient ≤ (intShiftMaskPoly A).natDegree := by
      rw [← Polynomial.natDegree_cyclotomic (3 ^ k) ℤ]
      exact Polynomial.natDegree_le_of_dvd ⟨Q, hQ⟩ (intShiftMaskPoly_ne_zero_iff.mpr hAne)
    have hdegA : (intShiftMaskPoly A).natDegree = 3 := by rw [hpoly]; compute_degree!
    rw [Nat.totient_prime_pow h3 hk, hdegA] at hdeg_le
    have hk1 : k = 1 := by
      by_contra hne1
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ k - 1)
      omega
    subst hk1
    rw [pow_one] at hQ
    exact absurd ⟨Q, hQ⟩ hnot3
  have hnotT1 : ¬ IntSatisfiesT1 A := by
    rw [intSatisfiesT1_iff, eval_one_intShiftMaskPoly, hcard, hSA]
    simp
  exact ⟨A, hneg, hcard, hnotT1, fun T hT ↦ hnotT1 (coven_meyerowitz_int_t1_of_isComplement hT)⟩

/-- Concrete `[Nontrivial]` non-tautology witness on `Finset ℤ`: $A = \{-3, -2, -1, 0, 4, 5\}$
(a translate of $\{0, 1, 2, 3, 7, 8\}$) has $|A| = 6$, satisfies `IntSatisfiesT1 A` with
$S_A = \{2, 3\}$, yet fails `IntSatisfiesT2 A` and hence cannot tile $\mathbb{Z}$. -/
theorem exists_intSatisfiesT1_and_not_intSatisfiesT2 :
    ∃ A : Finset ℤ,
      (∃ a ∈ A, a < 0) ∧
      A.card = 6 ∧
      IntSatisfiesT1 A ∧
      ¬ IntSatisfiesT2 A ∧
      ∀ T : Set ℤ, ¬ AddSubgroup.IsComplement (A : Set ℤ) T := by
  let A₀ : Finset ℤ := {0, 1, 2, 3, 7, 8}
  let A : Finset ℤ := (-3 : ℤ) +ᵥ A₀
  have hneg : ∃ a ∈ A, a < 0 := ⟨-3, Finset.mem_vadd_finset.mpr ⟨0, by decide, by decide⟩,
    by decide⟩
  have hcard₀ : A₀.card = 6 := by decide
  have hcard : A.card = 6 := by rw [Finset.card_vadd_finset, hcard₀]
  have hAne₀ : A₀.Nonempty := ⟨0, by decide⟩
  have hmin₀ : A₀.min' hAne₀ = 0 :=
    (Finset.min'_eq_iff A₀ hAne₀ 0).mpr ⟨by decide, by decide⟩
  have hpoly₀ : intShiftMaskPoly A₀ = 1 + X + X ^ 2 + X ^ 3 + X ^ 7 + X ^ 8 := by
    rw [intShiftMaskPoly_of_nonempty hAne₀, hmin₀, neg_zero, zero_vadd, Int.maskPoly_def]
    change (∑ a ∈ insert (0 : ℤ) (insert 1 (insert 2 (insert 3 (insert 7 ({8} : Finset ℤ))))),
      X ^ a.toNat) = _
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    norm_num; ring
  have hdvd2 : Polynomial.cyclotomic 2 ℤ ∣ intShiftMaskPoly A₀ :=
    ⟨1 + X ^ 2 + X ^ 7, by rw [hpoly₀, cyclotomic_two]; ring⟩
  have hdvd3 : Polynomial.cyclotomic 3 ℤ ∣ intShiftMaskPoly A₀ :=
    ⟨1 + X ^ 3 - X ^ 4 + X ^ 6, by rw [hpoly₀, cyclotomic_three]; ring⟩
  have hnot4 : ¬ Polynomial.cyclotomic 4 ℤ ∣ intShiftMaskPoly A₀ := by
    have h4eq : Polynomial.cyclotomic 4 ℤ = 1 + X ^ 2 := by
      have h4 := cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1) Nat.prime_two
      norm_num [Finset.sum_range_succ] at h4
      exact h4
    rw [h4eq]
    refine not_dvd_of_eq_mul_add_rem
      (Q := X ^ 6 + X ^ 5 - X ^ 4 - X ^ 3 + X ^ 2 + 2 * X) (R := 1 - X)
      (by rw [hpoly₀]; ring) ?_ ?_
    · intro h0
      have hc := congrArg (fun P : Polynomial ℤ ↦ P.coeff 0) h0
      norm_num at hc
    · have hd1 : (1 - X : Polynomial ℤ).natDegree = 1 := by compute_degree!
      have hd2 : (1 + X ^ 2 : Polynomial ℤ).natDegree = 2 := by compute_degree!
      omega
  have hnot8 : ¬ Polynomial.cyclotomic 8 ℤ ∣ intShiftMaskPoly A₀ := by
    have h8eq : Polynomial.cyclotomic 8 ℤ = 1 + X ^ 4 := by
      have h8 := cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 2) Nat.prime_two
      norm_num [Finset.sum_range_succ] at h8
      exact h8
    rw [h8eq]
    refine not_dvd_of_eq_mul_add_rem (Q := X ^ 4 + X ^ 3 - 1) (R := X ^ 2 + X + 2)
      (by rw [hpoly₀]; ring) ?_ ?_
    · intro h0
      have hc := congrArg (fun P : Polynomial ℤ ↦ P.coeff 0) h0
      norm_num at hc
    · have hd1 : (X ^ 2 + X + 2 : Polynomial ℤ).natDegree = 2 := by compute_degree!
      have hd2 : (1 + X ^ 4 : Polynomial ℤ).natDegree = 4 := by compute_degree!
      omega
  have hnot9 : ¬ Polynomial.cyclotomic 9 ℤ ∣ intShiftMaskPoly A₀ := by
    have h9eq : Polynomial.cyclotomic 9 ℤ = 1 + X ^ 3 + X ^ 6 := by
      have h9 := cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1) (by decide : Nat.Prime 3)
      norm_num [Finset.sum_range_succ] at h9
      rw [h9]; ring
    rw [h9eq]
    refine not_dvd_of_eq_mul_add_rem (Q := X ^ 2 + X) (R := -X ^ 5 - X ^ 4 + X ^ 3 + 1)
      (by rw [hpoly₀]; ring) ?_ ?_
    · intro h0
      have hc := congrArg (fun P : Polynomial ℤ ↦ P.coeff 0) h0
      norm_num at hc
    · have hd1 : (-X ^ 5 - X ^ 4 + X ^ 3 + 1 : Polynomial ℤ).natDegree = 5 := by compute_degree!
      have hd2 : (1 + X ^ 3 + X ^ 6 : Polynomial ℤ).natDegree = 6 := by compute_degree!
      omega
  have hnot16 : ¬ Polynomial.cyclotomic 16 ℤ ∣ intShiftMaskPoly A₀ := by
    have h16eq : Polynomial.cyclotomic 16 ℤ = 1 + X ^ 8 := by
      have h16 := cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 3) Nat.prime_two
      norm_num [Finset.sum_range_succ] at h16
      exact h16
    rw [h16eq]
    refine not_dvd_of_eq_mul_add_rem (Q := 1) (R := X ^ 7 + X ^ 3 + X ^ 2 + X)
      (by rw [hpoly₀]; ring) ?_ ?_
    · intro h0
      have hc := congrArg (fun P : Polynomial ℤ ↦ P.coeff 1) h0
      norm_num at hc
    · have hd1 : (X ^ 7 + X ^ 3 + X ^ 2 + X : Polynomial ℤ).natDegree = 7 := by compute_degree!
      have hd2 : (1 + X ^ 8 : Polynomial ℤ).natDegree = 8 := by compute_degree!
      omega
  have hSA₀ : intPrimePowDivisors A₀ = {2, 3} := by
    ext s
    rw [mem_intPrimePowDivisors_iff hAne₀, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hsP, hdvd⟩ ↦ ?_, ?_⟩
    · obtain ⟨Q, hQ⟩ := hdvd
      have heval := congrArg (eval 1) hQ
      rw [eval_one_intShiftMaskPoly, hcard₀, eval_mul, eval_one_cyclotomic_primePow hsP] at heval
      have hmin_dvd : s.minFac ∣ 6 := Int.ofNat_dvd.mp ⟨Q.eval 1, heval⟩
      have hmem6 : s.minFac ∈ (6 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hmin_dvd, by decide⟩
      have hall6 : ∀ q ∈ (6 : ℕ).divisors, q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 6 := by decide
      have hdeg_le : s.totient ≤ (intShiftMaskPoly A₀).natDegree := by
        rw [← Polynomial.natDegree_cyclotomic s ℤ]
        exact Polynomial.natDegree_le_of_dvd ⟨Q, hQ⟩ (intShiftMaskPoly_ne_zero_iff.mpr hAne₀)
      have hdegA : (intShiftMaskPoly A₀).natDegree = 8 := by rw [hpoly₀]; compute_degree!
      rcases hall6 s.minFac hmem6 with h1 | h2 | h3 | h6
      · exact absurd h1 (Nat.minFac_prime hsP.ne_one).ne_one
      · obtain ⟨k, hk, rfl⟩ := prime_pow_eq_of_minFac_dvd hsP Nat.prime_two h2
        rw [Nat.totient_prime_pow Nat.prime_two hk, hdegA] at hdeg_le
        have hk_le : k ≤ 4 := by
          by_contra hgt
          have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ k - 1)
          omega
        interval_cases k
        · exact Or.inl rfl
        · exact absurd ⟨Q, hQ⟩ hnot4
        · exact absurd ⟨Q, hQ⟩ hnot8
        · exact absurd ⟨Q, hQ⟩ hnot16
      · have hp3 : Nat.Prime 3 := by decide
        obtain ⟨k, hk, rfl⟩ := prime_pow_eq_of_minFac_dvd hsP hp3 h3
        rw [Nat.totient_prime_pow hp3 hk, hdegA] at hdeg_le
        have hk_le : k ≤ 2 := by
          by_contra hgt
          have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ k - 1)
          omega
        interval_cases k
        · exact Or.inr rfl
        · exact absurd ⟨Q, hQ⟩ hnot9
      · exact absurd (h6 ▸ Nat.minFac_prime hsP.ne_one) (by decide)
    · rintro (rfl | rfl)
      · exact ⟨Nat.prime_two.isPrimePow, hdvd2⟩
      · exact ⟨(by decide : Nat.Prime 3).isPrimePow, hdvd3⟩
  have hT1₀ : IntSatisfiesT1 A₀ := by
    rw [intSatisfiesT1_iff, eval_one_intShiftMaskPoly, hcard₀, hSA₀,
      Finset.prod_pair (by decide), cyclotomic_two, cyclotomic_three]
    norm_num
  have hnotT2₀ : ¬ IntSatisfiesT2 A₀ := by
    rw [intSatisfiesT2_iff]
    intro hT2
    have hcop : (({2, 3} : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · decide
      · decide
      · exact absurd rfl hxy
    have hdvd6 : Polynomial.cyclotomic 6 ℤ ∣ intShiftMaskPoly A₀ := by
      have h6 := hT2 {2, 3} (by rw [hSA₀]) hcop ⟨2, by simp⟩
      rwa [Finset.prod_pair (by decide)] at h6
    have h6eq : Polynomial.cyclotomic 6 ℤ = X ^ 2 - X + 1 := by
      have hprod6 := prod_cyclotomic_eq_X_pow_sub_one (by decide : 0 < 6) ℤ
      have hdiv6 : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
      rw [hdiv6] at hprod6
      change (∏ s ∈ insert 1 (insert 2 (insert 3 ({6} : Finset ℕ))),
        Polynomial.cyclotomic s ℤ) = X ^ 6 - 1 at hprod6
      repeat rw [Finset.prod_insert (by decide)] at hprod6
      rw [Finset.prod_singleton, cyclotomic_one, cyclotomic_two, cyclotomic_three] at hprod6
      have hfactor : (X ^ 6 - 1 : Polynomial ℤ) =
          (X - 1) * ((X + 1) * ((X ^ 2 + X + 1) * (X ^ 2 - X + 1))) := by ring
      rw [hfactor] at hprod6
      have hne1 : (X - 1 : Polynomial ℤ) ≠ 0 := X_sub_C_ne_zero 1
      have hne2 : (X + 1 : Polynomial ℤ) ≠ 0 := by
        simpa [sub_neg_eq_add] using X_sub_C_ne_zero (-1 : ℤ)
      have hne3 : (X ^ 2 + X + 1 : Polynomial ℤ) ≠ 0 := by
        rw [← cyclotomic_three]; exact cyclotomic_ne_zero 3 ℤ
      exact mul_left_cancel₀ hne3 (mul_left_cancel₀ hne2 (mul_left_cancel₀ hne1 hprod6))
    rw [h6eq] at hdvd6
    refine not_dvd_of_eq_mul_add_rem
      (Q := X ^ 6 + 2 * X ^ 5 + X ^ 4 - X ^ 3 - 2 * X ^ 2 + 3)
      (R := 4 * X - 2) (by rw [hpoly₀]; ring) ?_ ?_ hdvd6
    · intro h0
      have hc := congrArg (fun P : Polynomial ℤ ↦ P.coeff 0) h0
      norm_num at hc
    · have hd1 : (4 * X - 2 : Polynomial ℤ).natDegree = 1 := by compute_degree!
      have hd2 : (X ^ 2 - X + 1 : Polynomial ℤ).natDegree = 2 := by compute_degree!
      omega
  have hT1 : IntSatisfiesT1 A := (intSatisfiesT1_vadd_iff (-3) A₀).mpr hT1₀
  have hnotT2 : ¬ IntSatisfiesT2 A := fun h ↦ hnotT2₀ ((intSatisfiesT2_vadd_iff (-3) A₀).mp h)
  have hpf : A.card.primeFactors.card ≤ 2 := by
    rw [hcard, show (6 : ℕ) = 2 * 3 from rfl,
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.Prime.primeFactors Nat.prime_two,
      Nat.Prime.primeFactors (by decide : Nat.Prime 3)]
    exact (Finset.card_union_le _ _).trans (by decide)
  exact ⟨A, hneg, hcard, hT1, hnotT2,
    fun T hT ↦ hnotT2 (coven_meyerowitz_int_t2_of_card_primeFactors_le_two hT hpf)⟩

end Witnesses

end Finset
