module

public import PaperLib.Algebra.MonoidAlgebra.ClassTrace
public import PaperLib.GroupTheory.Order.Spectrum
public import PaperLib.NumberTheory.TwoPowerCyclotomic.GroupRingUnit
public import TauCeti.Algebra.Group.Conj

import PaperLib.Algebra.MonoidAlgebra.BermanHigman
import PaperLib.Algebra.MonoidAlgebra.TorsionUnitSupport
import TauCeti.GroupTheory.OrderOfElement.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Partial Augmentation Power Formula and Prime Spectrum of Normalized Units

For a finite group `G` and torsion units in the integral group ring `ℤ[G]`, this module establishes
three foundational results on conjugacy-class partial augmentations
`MonoidAlgebra.classTraceLinearMap ℤ G`:

1. **Integer powers of conjugacy classes**: `ConjClasses.zpow` lifts `g ↦ g ^ k` (`k : ℤ`) to
   `ConjClasses G`, extending `ConjClasses.pow` and preserving element orders `orderOf C.out`.
2. **Prime-order partial augmentations and the prime spectrum of `V(ℤ[G])`**: for a normalized
   torsion unit `u ∈ normalizedUnits ℤ G` of prime order `p`, partial augmentations vanish off
   conjugacy classes of order `p` and sum to `1` over classes of order `p`, yielding
   `Monoid.primeSpectrum (normalizedUnits ℤ G) = Monoid.primeSpectrum G`.
3. **Coprime-power partial augmentation formula (Margolis–del Río)**: for a torsion unit `u`
   satisfying `u ^ n = 1` (`0 < n`) and any `r` coprime to `n` (in `ℕ` or `ℤ`), the partial
   augmentation of `u ^ r` at a conjugacy class `C` equals the sum of the partial augmentations of
   `u` over all conjugacy classes `D` whose `r`-th power equals `C`. The proof proceeds directly
   under standard Lean axioms via the Galois action of `CyclotomicField (n * Nat.card G) ℚ` on
   Fourier projections of the bimodule endomorphism `L_u R_{g⁻¹}`.

## Main declarations

* `ConjClasses.zpow`, `ConjClasses.zpow_def`, `ConjClasses.zpow_mk`, `ConjClasses.zpow_natCast`,
  `ConjClasses.zpow_zero`, `ConjClasses.zpow_one`, `ConjClasses.zpow_neg_one`,
  `ConjClasses.zpow_mul`, `ConjClasses.zpow_eq_of_modEq_orderOf`,
  `ConjClasses.orderOf_zpow_of_coprime`: integer-power operations on conjugacy classes.
* `MonoidAlgebra.sum_classTraceLinearMap_finset_eq_augmentation`: finite-sum augmentation identity.
* `MonoidAlgebra.classTraceLinearMap_eq_zero_of_prime_order_ne`,
  `MonoidAlgebra.sum_classTraceLinearMap_prime_order_eq_one`,
  `MonoidAlgebra.primeSpectrum_normalizedUnits`: prime-order vanishing, unit-sum identity, and
  equality of prime spectra between `normalizedUnits ℤ G` and `G`.
* `MonoidAlgebra.classTraceLinearMap_pow_eq_sum_of_coprime`,
  `MonoidAlgebra.classTraceLinearMap_zpow_eq_sum_of_coprime`: coprime-power partial augmentation
  formulas for natural and integer exponents.
* `MonoidAlgebra.partialAugmentationPower_perm_fin_three_witness`: concrete non-vacuity witness
  in `ℤ[Equiv.Perm (Fin 3)]`.

## References

* Brecht F. Verbeken, *The N-Prime Graph Question is equivalent to the Prime Graph Question*,
  arXiv:2607.29105 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Integer Powers of Conjugacy Classes -/

namespace ConjClasses

section ZPow

variable {G : Type*} [Group G]

/-- Integer power `C.zpow k` of a conjugacy class `C : ConjClasses G`, defined on representatives
by `ConjClasses.mk g ↦ ConjClasses.mk (g ^ k)`. -/
def zpow (C : ConjClasses G) (k : ℤ) : ConjClasses G :=
  Quotient.lift (fun g : G ↦ ConjClasses.mk (g ^ k))
    (fun _ _ h ↦ ConjClasses.mk_eq_mk_iff_isConj.mpr (IsConj.zpow k h)) C

/-- Explicit quotient-lift definition of `ConjClasses.zpow`. -/
theorem zpow_def (C : ConjClasses G) (k : ℤ) :
    C.zpow k = Quotient.lift (fun g : G ↦ ConjClasses.mk (g ^ k))
      (fun _ _ h ↦ ConjClasses.mk_eq_mk_iff_isConj.mpr <| by
        obtain ⟨u, rfl⟩ := isConj_iff.mp h
        exact isConj_iff.mpr ⟨u, by simp⟩) C := by
  rw [zpow]

/-- Evaluation of `ConjClasses.zpow` on a representative `ConjClasses.mk g`. -/
@[simp]
theorem zpow_mk (g : G) (k : ℤ) : (ConjClasses.mk g).zpow k = ConjClasses.mk (g ^ k) := by
  rw [zpow]
  rfl

/-- Compatibility of `ConjClasses.zpow` with natural-number powers `ConjClasses.pow`. -/
@[simp]
theorem zpow_natCast (C : ConjClasses G) (k : ℕ) : C.zpow (k : ℤ) = C ^ k := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  rw [zpow_mk, _root_.zpow_natCast, ConjClasses.mk_pow]

/-- Raising a conjugacy class to the integer power `0` yields the identity class `1`. -/
@[simp]
theorem zpow_zero (C : ConjClasses G) : C.zpow 0 = 1 := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  rw [zpow_mk, _root_.zpow_zero, ← ConjClasses.one_eq_mk_one]

/-- Raising a conjugacy class to the integer power `1` leaves it unchanged. -/
@[simp]
theorem zpow_one (C : ConjClasses G) : C.zpow 1 = C := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  rw [zpow_mk, _root_.zpow_one]

/-- Raising a conjugacy class to the integer power `-1` yields the inverse conjugacy class. -/
theorem zpow_neg_one (C : ConjClasses G) : C.zpow (-1) = C⁻¹ := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  rw [zpow_mk, _root_.zpow_neg_one, ConjClasses.inv_mk]

/-- Multiplicativity of `ConjClasses.zpow` in the exponent. -/
theorem zpow_mul (C : ConjClasses G) (k l : ℤ) : (C.zpow k).zpow l = C.zpow (k * l) := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  rw [zpow_mk, zpow_mk, zpow_mk, ← _root_.zpow_mul]

private theorem orderOf_out_mk (g : G) :
    _root_.orderOf (ConjClasses.mk g).out = _root_.orderOf g :=
  (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mk_out (ConjClasses.mk g))).orderOf_eq

/-- Integer powers of a conjugacy class depend only on the exponent modulo `orderOf C.out`. -/
theorem zpow_eq_of_modEq_orderOf {C : ConjClasses G} {k₁ k₂ : ℤ}
    (h : k₁ ≡ k₂ [ZMOD (_root_.orderOf C.out : ℤ)]) : C.zpow k₁ = C.zpow k₂ := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  rw [orderOf_out_mk] at h
  rw [zpow_mk, zpow_mk]
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp h.symm
  have hk : k₁ = k₂ + (_root_.orderOf g : ℤ) * t := by omega
  rw [hk, zpow_add, _root_.zpow_mul, _root_.zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]

/-- Raising a conjugacy class to an integer power coprime to its order preserves its order. -/
theorem orderOf_zpow_of_coprime {C : ConjClasses G} {k : ℤ}
    (hcop : IsCoprime k (_root_.orderOf C.out : ℤ)) :
    _root_.orderOf (C.zpow k).out = _root_.orderOf C.out := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  rw [orderOf_out_mk] at hcop ⊢
  rw [zpow_mk, orderOf_out_mk]
  have hnat : Nat.Coprime k.natAbs (_root_.orderOf g) := by
    have h1 : IsCoprime (k.natAbs : ℤ) (_root_.orderOf g : ℤ) := by
      rcases Int.natAbs_eq k with hk | hk
      · rwa [← hk]
      · rw [hk] at hcop
        exact (IsCoprime.neg_left_iff (k.natAbs : ℤ) (_root_.orderOf g : ℤ)).mp hcop
    exact Int.isCoprime_iff_nat_coprime.mp h1
  by_cases hknz : k.natAbs = 0
  · have hk0 : k = 0 := Int.natAbs_eq_zero.mp hknz
    have hg1 : _root_.orderOf g = 1 := (Nat.coprime_zero_left (_root_.orderOf g)).mp (hknz ▸ hnat)
    rw [hk0, _root_.zpow_zero, orderOf_one, hg1]
  · have hord_abs : _root_.orderOf (g ^ k) = _root_.orderOf (g ^ k.natAbs) := by
      rcases Int.natAbs_eq k with hk | hk
      · conv_lhs => rw [hk, _root_.zpow_natCast]
      · conv_lhs => rw [hk, zpow_neg, _root_.zpow_natCast, orderOf_inv]
    rw [hord_abs, orderOf_pow' g hknz, Nat.gcd_comm, hnat.gcd_eq_one, Nat.div_one]

end ZPow

end ConjClasses

/-! ### 2. Augmentation Sum, Prime-Order Vanishing, and Prime Spectrum -/

namespace MonoidAlgebra

section PrimeSpectrum

/-- Summing the universal class trace `classTraceLinearMap R G x` over any `Finset` covering all
conjugacy classes of `G` recovers `TauCeti.MonoidAlgebra.augmentation R G x`. -/
theorem sum_classTraceLinearMap_finset_eq_augmentation {R G : Type*} [CommSemiring R] [Group G]
    (x : MonoidAlgebra R G) (S : Finset (ConjClasses G)) (hS : ∀ C, C ∈ S) :
    ∑ C ∈ S, classTraceLinearMap R G x C = MonoidAlgebra.augmentation R G x := by
  rw [← sum_classTraceLinearMap_eq_augmentation x, Finsupp.sum]
  symm
  exact Finset.sum_subset (fun C _ ↦ hS C) (fun C _ hC ↦ Finsupp.notMem_support_iff.mp hC)

/-- For a normalized torsion unit `u ∈ normalizedUnits ℤ G` of prime order `p`, the partial
augmentation of `u` vanishes on every conjugacy class whose order differs from `p`. -/
theorem classTraceLinearMap_eq_zero_of_prime_order_ne {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) {u : (MonoidAlgebra ℤ G)ˣ} (hu : u ∈ normalizedUnits ℤ G)
    (hord : orderOf u = p) {C : ConjClasses G} (hC : orderOf C.out ≠ p) :
    classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) C = 0 := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  rw [ConjClasses.orderOf_out_mk] at hC
  have hfin : IsOfFinOrder u := orderOf_pos_iff.mp (hord ▸ hp.pos)
  by_cases hg : g = 1
  · subst hg
    have hne : u ≠ 1 := fun h ↦ hp.ne_one (by rw [← hord, h, orderOf_one])
    exact classTraceLinearMap_mk_one_eq_zero_of_isOfFinOrder hu hfin hne
  · have hg1 : orderOf g ≠ 1 := fun h ↦ hg (orderOf_eq_one_iff.mp h)
    have hndvd : ¬ orderOf g ∣ p := fun hd ↦ (hp.eq_one_or_self_of_dvd _ hd).elim hg1 hC
    have hun : u ^ p = 1 := hord ▸ pow_orderOf_eq_one u
    exact classTraceLinearMap_eq_zero_of_not_orderOf_dvd hp.pos hun hndvd

/-- For a normalized torsion unit `u ∈ normalizedUnits ℤ G` of prime order `p`, the partial
augmentations of `u` over all conjugacy classes of order `p` sum to `1`. -/
theorem sum_classTraceLinearMap_prime_order_eq_one {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) {u : (MonoidAlgebra ℤ G)ˣ} (hu : u ∈ normalizedUnits ℤ G)
    (hord : orderOf u = p) (S : Finset (ConjClasses G))
    (hS : ∀ C, C ∈ S ↔ orderOf C.out = p) :
    ∑ C ∈ S, classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) C = 1 := by
  classical
  have : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  have htot := sum_classTraceLinearMap_finset_eq_augmentation (R := ℤ)
    (u : MonoidAlgebra ℤ G) Finset.univ (fun _ ↦ Finset.mem_univ _)
  rw [mem_normalizedUnits_iff.mp hu] at htot
  rw [← htot]
  exact Finset.sum_subset (fun _ _ ↦ Finset.mem_univ _) fun C _ hC ↦
    classTraceLinearMap_eq_zero_of_prime_order_ne hp hu hord (fun h ↦ hC ((hS C).mpr h))

/-- The group of normalized units `normalizedUnits ℤ G` of a finite group `G` has the same prime
spectrum as `G`. -/
theorem primeSpectrum_normalizedUnits {G : Type*} [Group G] [Finite G] :
    Monoid.primeSpectrum (normalizedUnits ℤ G) = Monoid.primeSpectrum G := by
  ext p
  constructor
  · intro hp
    rw [Monoid.mem_primeSpectrum_iff, Monoid.mem_orderSpectrum_iff] at hp
    obtain ⟨⟨⟨u, hu⟩, _, hord⟩, hpPrime⟩ := hp
    have hord_u : orderOf u = p := by simpa [Subgroup.orderOf_coe] using hord
    classical
    have : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
    let S : Finset (ConjClasses G) := Finset.univ.filter fun C : ConjClasses G ↦ orderOf C.out = p
    have hsum : ∑ C ∈ S, classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) C = 1 :=
      sum_classTraceLinearMap_prime_order_eq_one hpPrime hu hord_u S (fun C ↦ by simp [S])
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hsum
      exact zero_ne_one hsum
    obtain ⟨C, hCS⟩ := hne
    have hCord : orderOf C.out = p := (Finset.mem_filter.mp hCS).2
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    rw [ConjClasses.orderOf_out_mk] at hCord
    exact Monoid.mem_primeSpectrum_iff.mpr
      ⟨Monoid.mem_orderSpectrum_iff.mpr ⟨g, orderOf_pos_iff.mp (hCord ▸ hpPrime.pos), hCord⟩,
        hpPrime⟩
  · intro hp
    let ι : G →* normalizedUnits ℤ G :=
      MonoidHom.codRestrict (of ℤ G).toHomUnits (normalizedUnits ℤ G) of_mem_normalizedUnits
    have hι : Function.Injective ι := fun g₁ g₂ h ↦ by
      have h1 : single g₁ (1 : ℤ) = single g₂ (1 : ℤ) := by
        have hval := congrArg
          (fun x : normalizedUnits ℤ G ↦
            ((x : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G)) h
        simpa [ι, of_apply] using hval
      by_contra hne
      have h2 := congrArg (fun f : MonoidAlgebra ℤ G ↦ f.coeff g₁) h1
      rw [coeff_single, coeff_single, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hne] at h2
      exact one_ne_zero h2
    exact Monoid.primeSpectrum_subset_of_injective ι hι hp

end PrimeSpectrum

/-! ### 3. Fourier Projections and Bimodule Trace over a Cyclotomic Field -/

section CoprimePower

private noncomputable def fourierProj {E R : Type*} [Field E] [Ring R] [Algebra E R]
    {m : ℕ} (ζ : E) (A : R) (k : Fin m) : R :=
  (m : E)⁻¹ • ∑ j : Fin m, (ζ⁻¹ ^ (k.val * j.val)) • A ^ j.val

private lemma sum_fin_pow_eq_zero_of_ne_one {E : Type*} [Field E] {m : ℕ} {w : E}
    (hwm : w ^ m = 1) (hw : w ≠ 1) : ∑ k : Fin m, w ^ k.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ w ^ k)]
  have hmul : (∑ i ∈ Finset.range m, w ^ i) * (w - 1) = 0 := by
    rw [geom_sum_mul, hwm, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hw)

private lemma fourierProj_sum_eq_one {E R : Type*} [Field E] [CharZero E] [Ring R] [Algebra E R]
    {m : ℕ} (hm : 0 < m) {ζ : E} (hζ : IsPrimitiveRoot ζ m) (A : R) :
    ∑ k : Fin m, fourierProj ζ A k = 1 := by
  simp only [fourierProj, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hinner (j : Fin m) :
      (∑ k : Fin m, (ζ⁻¹ ^ (k.val * j.val)) • A ^ j.val) =
        if j.val = 0 then (m : E) • (1 : R) else 0 := by
    have hpull : (∑ k : Fin m, (ζ⁻¹ ^ (k.val * j.val)) • A ^ j.val) =
        (∑ k : Fin m, (ζ⁻¹ ^ j.val) ^ k.val) • A ^ j.val := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm k.val j.val, pow_mul]
    rw [hpull]
    by_cases hj : j.val = 0
    · simp [hj]
    · have hw1 : ζ⁻¹ ^ j.val ≠ 1 := by
        rw [inv_pow, inv_ne_one]
        exact hζ.pow_ne_one_of_pos_of_lt hj j.isLt
      have hwm : (ζ⁻¹ ^ j.val) ^ m = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, inv_pow, hζ.pow_eq_one, inv_one, one_pow]
      rw [sum_fin_pow_eq_zero_of_ne_one hwm hw1, zero_smul]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hj).symm
  simp_rw [hinner]
  have hm0 : (m : E) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let k0 : Fin m := ⟨0, hm⟩
  rw [Finset.sum_eq_single k0]
  · simp [k0, smul_smul, hm0]
  · intro j _ hj0
    have hjval : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
    simp [hjval]
  · intro hmem
    exact absurd (Finset.mem_univ k0) hmem

private lemma mul_fourierProj_eq {E R : Type*} [Field E] [Ring R] [Algebra E R]
    {m : ℕ} (hm : 0 < m) {ζ : E} (hζ : IsPrimitiveRoot ζ m) {A : R} (hAm : A ^ m = 1)
    (k : Fin m) :
    A * fourierProj ζ A k = (ζ ^ k.val) • fourierProj ζ A k := by
  have : NeZero m := ⟨hm.ne'⟩
  have hζinv_m : ζ⁻¹ ^ m = 1 := by rw [inv_pow, hζ.pow_eq_one, inv_one]
  have hζk_inv_m : (ζ⁻¹ ^ k.val) ^ m = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζinv_m, one_pow]
  have hval_add (j : Fin m) : (j + 1 : Fin m).val = (j.val + 1) % m := by
    rw [Fin.val_add, Fin.val_one']
    exact Nat.add_mod_mod j.val 1 m
  have hlhs : A * fourierProj ζ A k =
      (m : E)⁻¹ • ∑ j : Fin m, (ζ⁻¹ ^ (k.val * j.val)) • A ^ (j.val + 1) := by
    simp only [fourierProj, Algebra.mul_smul_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pow_succ']
  have hrhs : (ζ ^ k.val) • fourierProj ζ A k =
      (m : E)⁻¹ • ∑ j : Fin m, (ζ ^ k.val * ζ⁻¹ ^ (k.val * j.val)) • A ^ j.val := by
    rw [fourierProj, smul_comm, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]
  rw [hlhs, hrhs]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight (1 : Fin m)) _ _ fun j ↦ ?_
  change (ζ⁻¹ ^ (k.val * j.val)) • A ^ (j.val + 1) =
    (ζ ^ k.val * ζ⁻¹ ^ (k.val * (j + 1 : Fin m).val)) • A ^ (j + 1 : Fin m).val
  have hApow : A ^ (j + 1 : Fin m).val = A ^ (j.val + 1) := by
    rw [hval_add, ← pow_eq_pow_mod _ hAm]
  have hζpow : ζ⁻¹ ^ (k.val * (j + 1 : Fin m).val) = ζ⁻¹ ^ (k.val * (j.val + 1)) := by
    rw [hval_add, pow_mul, ← pow_eq_pow_mod _ hζk_inv_m, ← pow_mul]
  have hcoeff : ζ ^ k.val * ζ⁻¹ ^ (k.val * (j.val + 1)) = ζ⁻¹ ^ (k.val * j.val) := by
    rw [mul_add, mul_one, pow_add, ← mul_assoc]
    have h1 : ζ ^ k.val * ζ⁻¹ ^ (k.val * j.val) * ζ⁻¹ ^ k.val =
        (ζ * ζ⁻¹) ^ k.val * ζ⁻¹ ^ (k.val * j.val) := by
      rw [mul_pow, mul_right_comm]
    rw [h1, mul_inv_cancel₀ (hζ.ne_zero hm.ne'), one_pow, one_mul]
  rw [hApow, hζpow, hcoeff]

private lemma pow_mul_fourierProj_eq {E R : Type*} [Field E] [Ring R] [Algebra E R]
    {m : ℕ} (hm : 0 < m) {ζ : E} (hζ : IsPrimitiveRoot ζ m) {A : R} (hAm : A ^ m = 1)
    (k : Fin m) (r : ℕ) :
    A ^ r * fourierProj ζ A k = ((ζ ^ k.val) ^ r) • fourierProj ζ A k := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, mul_assoc, mul_fourierProj_eq hm hζ hAm k, Algebra.mul_smul_comm, ih,
      smul_smul, ← pow_succ']

private lemma fourierProj_isIdempotentElem {E R : Type*} [Field E] [CharZero E] [Ring R]
    [Algebra E R] {m : ℕ} (hm : 0 < m) {ζ : E} (hζ : IsPrimitiveRoot ζ m)
    {A : R} (hAm : A ^ m = 1) (k : Fin m) :
    IsIdempotentElem (fourierProj ζ A k) := by
  rw [IsIdempotentElem]
  nth_rw 1 [fourierProj]
  rw [Algebra.smul_mul_assoc, Finset.sum_mul]
  have hterm (j : Fin m) :
      ((ζ⁻¹ ^ (k.val * j.val)) • A ^ j.val) * fourierProj ζ A k = fourierProj ζ A k := by
    rw [Algebra.smul_mul_assoc, pow_mul_fourierProj_eq hm hζ hAm k j.val, smul_smul, pow_mul,
      ← mul_pow, ← mul_pow, inv_mul_cancel₀ (hζ.ne_zero hm.ne'), one_pow, one_pow, one_smul]
  have hm0 : (m : E) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul E m, smul_smul]
  rw [inv_mul_cancel₀ hm0, one_smul]

private lemma pow_eq_sum_smul_fourierProj {E R : Type*} [Field E] [CharZero E] [Ring R]
    [Algebra E R] {m : ℕ} (hm : 0 < m) {ζ : E} (hζ : IsPrimitiveRoot ζ m)
    {A : R} (hAm : A ^ m = 1) (r : ℕ) :
    A ^ r = ∑ k : Fin m, ((ζ ^ k.val) ^ r) • fourierProj ζ A k := by
  calc
    A ^ r = A ^ r * 1 := (mul_one _).symm
    _ = A ^ r * ∑ k : Fin m, fourierProj ζ A k := by rw [fourierProj_sum_eq_one hm hζ A]
    _ = ∑ k : Fin m, A ^ r * fourierProj ζ A k := Finset.mul_sum _ _ _
    _ = ∑ k : Fin m, ((ζ ^ k.val) ^ r) • fourierProj ζ A k :=
        Finset.sum_congr rfl fun k _ ↦ pow_mul_fourierProj_eq hm hζ hAm k r

private lemma mulLeft_pow {A G : Type*} [CommRing A] [Group G] (u : MonoidAlgebra A G) (k : ℕ) :
    (LinearMap.mulLeft A u) ^ k = LinearMap.mulLeft A (u ^ k) := by
  induction k with
  | zero => exact LinearMap.ext fun _ ↦ by simp [Module.End.one_eq_id]
  | succ k ih =>
    exact LinearMap.ext fun _ ↦ by
      rw [pow_succ, mul_apply_eq_comp, ih, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
        LinearMap.mulLeft_apply, pow_succ, mul_assoc]

private lemma mulRight_single_pow {A G : Type*} [CommRing A] [Group G] (h : G) (k : ℕ) :
    (LinearMap.mulRight A (single h (1 : A))) ^ k =
      LinearMap.mulRight A (single (h ^ k) (1 : A)) := by
  induction k with
  | zero => exact LinearMap.ext fun _ ↦ by simp [Module.End.one_eq_id, ← one_def]
  | succ k ih =>
    exact LinearMap.ext fun _ ↦ by
      rw [pow_succ, mul_apply_eq_comp, ih, LinearMap.mulRight_apply, LinearMap.mulRight_apply,
        mul_assoc, single_mul_single, one_mul, pow_succ']
      rfl

private lemma coeff_mul_single_one_eq {A G : Type*} [CommRing A] [Group G]
    (z : MonoidAlgebra A G) (k h : G) :
    (z * single k (1 : A)).coeff h = z.coeff (h * k⁻¹) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [add_mul, h₁, h₂]
  | single g r =>
    classical
    rw [single_mul_single, mul_one, coeff_single, coeff_single, Finsupp.single_apply,
      Finsupp.single_apply, mul_inv_eq_iff_eq_mul]

private lemma trace_mulLeft_mul_mulRight_eq_cast {A G : Type*} [CommRing A] [Group G] [Finite G]
    (x : MonoidAlgebra ℤ G) (g : G) :
    let xA := mapRingHom G (Int.castRingHom A) x
    LinearMap.trace A (MonoidAlgebra A G)
      (LinearMap.mulLeft A xA * LinearMap.mulRight A (single g⁻¹ (1 : A))) =
      (((Nat.card (Subgroup.centralizer ({g} : Set G)) : ℤ) *
        classTraceLinearMap ℤ G x (ConjClasses.mk g) : ℤ) : A) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  intro xA
  have htr : LinearMap.trace A (MonoidAlgebra A G)
      (LinearMap.mulLeft A xA * LinearMap.mulRight A (single g⁻¹ (1 : A))) =
      ∑ h : G, (x.coeff (h * g * h⁻¹) : A) := by
    rw [LinearMap.trace_eq_matrix_trace A (MonoidAlgebra.basis G A) _, Matrix.trace]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    change ((LinearMap.mulLeft A xA * LinearMap.mulRight A (single g⁻¹ (1 : A)))
      (MonoidAlgebra.basis G A h)).coeff h = _
    rw [MonoidAlgebra.basis_apply]
    change (xA * (single h (1 : A) * single g⁻¹ (1 : A))).coeff h = _
    rw [single_mul_single, mul_one, coeff_mul_single_one_eq, mul_inv_rev, inv_inv, ← mul_assoc]
    simp [xA]
  rw [htr, ← Int.cast_sum]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun h : G ↦ h * g * h⁻¹) (fun _ _ ↦ Finset.mem_univ _)
    (fun h : G ↦ x.coeff (h * g * h⁻¹))]
  have hfib : ∀ y : G, (∑ h ∈ Finset.univ with h * g * h⁻¹ = y, x.coeff (h * g * h⁻¹)) =
      if ConjClasses.mk y = ConjClasses.mk g then
        (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℤ) * x.coeff y else 0 := fun y ↦ by
    rw [Finset.sum_congr rfl fun h hh ↦ by rw [(Finset.mem_filter.mp hh).2]]
    by_cases hy : ConjClasses.mk y = ConjClasses.mk g
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h), Finset.sum_const, nsmul_eq_mul]
      congr 2
      obtain ⟨h₀, hh₀⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hy).symm
      rw [← Fintype.card_coe (Finset.univ.filter (fun h : G ↦ h * g * h⁻¹ = y)),
        ← Nat.card_eq_fintype_card]
      refine Nat.card_congr
        { toFun := fun h ↦ ⟨h₀⁻¹ * h.val, Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
            rw [Set.mem_singleton_iff.mp hz]
            have hhy := (Finset.mem_filter.mp h.property).2.trans hh₀.symm
            calc g * (h₀⁻¹ * h.val) = h₀⁻¹ * (h₀ * g * h₀⁻¹ * h.val) := by simp [mul_assoc]
              _ = (h₀⁻¹ * h.val) * g := by
                  rw [← hhy, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, mul_assoc]⟩
          invFun := fun c ↦ ⟨h₀ * c.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hc := (Subgroup.mem_centralizer_iff.mp c.property g (Set.mem_singleton g)).symm
            calc (h₀ * c.val) * g * (h₀ * c.val)⁻¹ = h₀ * (c.val * g) * c.val⁻¹ * h₀⁻¹ := by
                  simp [mul_assoc]
              _ = y := by rw [hc]; simp [mul_assoc, hh₀]⟩⟩
          left_inv := fun h ↦ Subtype.ext (mul_inv_cancel_left h₀ h.val)
          right_inv := fun c ↦ Subtype.ext (inv_mul_cancel_left h₀ c.val) }
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy)]
      exact Finset.sum_eq_zero fun h hh ↦ False.elim <| hy
        (ConjClasses.mk_eq_mk_iff_isConj.mpr
          (isConj_iff.mpr ⟨h, (Finset.mem_filter.mp hh).2⟩).symm)
  simp_rw [hfib, Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  congr 1
  rw [classTraceLinearMap_apply]
  symm
  refine Finset.sum_subset (fun y hy ↦ by simp_all) (fun y hy hny ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finsupp.mem_support_iff,
      not_and] at hy hny
    by_contra hne
    exact hny hne hy)

private lemma centralizer_pow_eq_of_coprime {G : Type*} [Group G] [Finite G] (g : G) {r' : ℕ}
    (hcop : Nat.Coprime r' (Nat.card G)) :
    Subgroup.centralizer ({g ^ r'} : Set G) = Subgroup.centralizer ({g} : Set G) := by
  have : Fintype G := Fintype.ofFinite G
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  have hg_card : g ^ Nat.card G = 1 := by
    rw [Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  let u := ZMod.unitOfCoprime r' hcop
  let s : ℕ := (u⁻¹ : (ZMod (Nat.card G))ˣ).val.val
  have hrs : r' * s ≡ 1 [MOD Nat.card G] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one,
      show (s : ZMod (Nat.card G)) = ((u⁻¹ : (ZMod (Nat.card G))ˣ) : ZMod (Nat.card G)) from by
        simp [s],
      ← ZMod.coe_unitOfCoprime r' hcop, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hpow : (g ^ r') ^ s = g := by
    rw [← pow_mul, pow_eq_pow_mod (r' * s) hg_card, hrs, ← pow_eq_pow_mod 1 hg_card, pow_one]
  ext x
  simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  constructor
  · intro hx
    have hxs : Commute (g ^ r') x := hx
    have h1 := (hxs.pow_left s).eq
    rwa [hpow] at h1
  · intro hx
    have hxg : Commute g x := hx
    exact (hxg.pow_left r').eq

private lemma classTraceLinearMap_pow_mk_eq_of_coprime_mul {G : Type*} [Group G] [Finite G]
    {u : (MonoidAlgebra ℤ G)ˣ} {n r' : ℕ} (hn : 0 < n) (hun : u ^ n = 1)
    (hcop : Nat.Coprime r' (n * Nat.card G)) (g : G) :
    classTraceLinearMap ℤ G ((u ^ r' : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G)
      (ConjClasses.mk g ^ r') =
      classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) (ConjClasses.mk g) := by
  have : Fintype G := Fintype.ofFinite G
  let m : ℕ := n * Nat.card G
  have hm : 0 < m := Nat.mul_pos hn Nat.card_pos
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero ((m : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
  let E := CyclotomicField m ℚ
  have : IsCyclotomicExtension {m} ℚ E := CyclotomicField.isCyclotomicExtension m ℚ
  let ζ : E := IsCyclotomicExtension.zeta m ℚ E
  have hζ : IsPrimitiveRoot ζ m := IsCyclotomicExtension.zeta_spec m ℚ E
  let σ : E ≃ₐ[ℚ] E :=
    (IsCyclotomicExtension.autEquivPow E (Polynomial.cyclotomic.irreducible_rat hm)).symm
      (ZMod.unitOfCoprime r' hcop)
  have hσζ : σ ζ = ζ ^ r' := by
    have h1 := IsCyclotomicExtension.autEquivPow_symm_apply_zeta
      (L := E) (Polynomial.cyclotomic.irreducible_rat hm) (ZMod.unitOfCoprime r' hcop)
    change σ ζ = ζ ^ (ZMod.unitOfCoprime r' hcop : ZMod m).val at h1
    rw [h1, ZMod.coe_unitOfCoprime, ZMod.val_natCast, ← pow_eq_pow_mod r' hζ.pow_eq_one]
  let V := MonoidAlgebra E G
  have : Module.Finite E V := Module.Finite.of_basis (MonoidAlgebra.basis G E)
  let φ : MonoidAlgebra ℤ G →+* MonoidAlgebra E G := mapRingHom G (Int.castRingHom E)
  let uE : MonoidAlgebra E G := φ (u : MonoidAlgebra ℤ G)
  let L : Module.End E V := LinearMap.mulLeft E uE
  let R : Module.End E V := LinearMap.mulRight E (single g⁻¹ (1 : E))
  let T : Module.End E V := L * R
  have hcomm : Commute L R := by
    refine LinearMap.ext fun x ↦ ?_
    change uE * (x * single g⁻¹ (1 : E)) = (uE * x) * single g⁻¹ (1 : E)
    rw [mul_assoc]
  have hTpow (k : ℕ) :
      T ^ k = LinearMap.mulLeft E (uE ^ k) * LinearMap.mulRight E (single ((g ^ k)⁻¹) (1 : E)) := by
    rw [hcomm.mul_pow, mulLeft_pow, mulRight_single_pow, inv_pow]
  have hTm : T ^ m = 1 := by
    rw [hTpow m]
    have huEm : uE ^ m = 1 := by
      dsimp [uE, m]
      rw [pow_mul, ← map_pow, ← Units.val_pow_eq_pow_val, hun, Units.val_one, map_one, one_pow]
    have hgm : g ^ m = 1 := by
      dsimp [m]
      rw [mul_comm, pow_mul, Nat.card_eq_fintype_card, pow_card_eq_one, one_pow]
    rw [huEm, hgm, inv_one, ← one_def]
    exact LinearMap.ext fun x ↦ by simp [Module.End.one_eq_id]
  let P : Fin m → Module.End E V := fourierProj ζ T
  let d : Fin m → ℕ := fun k ↦ Module.finrank E (LinearMap.range (P k))
  have hP_tr (k : Fin m) : LinearMap.trace E V (P k) = (d k : E) :=
    (LinearMap.IsIdempotentElem.isProj_range (P k)
      (fourierProj_isIdempotentElem hm hζ hTm k)).trace
  have htr_pow (k : ℕ) :
      LinearMap.trace E V (T ^ k) = ∑ j : Fin m, ((ζ ^ j.val) ^ k) * (d j : E) := by
    rw [pow_eq_sum_smul_fourierProj hm hζ hTm k, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.map_smul, hP_tr, smul_eq_mul]
  have htr_eq : LinearMap.trace E V (T ^ r') = σ (LinearMap.trace E V T) := by
    have h1 := htr_pow 1
    rw [pow_one] at h1
    rw [htr_pow r', h1, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_one, map_mul, map_pow, hσζ, map_natCast, ← pow_mul, mul_comm j.val r', pow_mul]
  have htr_T : LinearMap.trace E V T =
      (((Nat.card (Subgroup.centralizer ({g} : Set G)) : ℤ) *
        classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) (ConjClasses.mk g) : ℤ) : E) :=
    trace_mulLeft_mul_mulRight_eq_cast (u : MonoidAlgebra ℤ G) g
  have htr_Tr' : LinearMap.trace E V (T ^ r') =
      (((Nat.card (Subgroup.centralizer ({g ^ r'} : Set G)) : ℤ) *
        classTraceLinearMap ℤ G ((u ^ r' : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G)
          (ConjClasses.mk (g ^ r')) : ℤ) : E) := by
    rw [hTpow r']
    have huEr' : uE ^ r' = φ ((u ^ r' : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) := by
      rw [Units.val_pow_eq_pow_val, map_pow]
    rw [huEr']
    exact trace_mulLeft_mul_mulRight_eq_cast ((u ^ r' : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G)
      (g ^ r')
  have hσ_fix : σ (LinearMap.trace E V T) = LinearMap.trace E V T := by
    rw [htr_T, map_intCast]
  rw [hσ_fix, htr_Tr', htr_T] at htr_eq
  have hint : (Nat.card (Subgroup.centralizer ({g ^ r'} : Set G)) : ℤ) *
      classTraceLinearMap ℤ G ((u ^ r' : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G)
        (ConjClasses.mk (g ^ r')) =
      (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℤ) *
        classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) (ConjClasses.mk g) :=
    Int.cast_injective htr_eq
  rw [centralizer_pow_eq_of_coprime g
    (Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hcop)] at hint
  have hcent_ne : (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr Nat.card_pos.ne'
  rw [ConjClasses.mk_pow]
  exact mul_left_cancel₀ hcent_ne hint

private lemma exists_modEq_coprime_mul {n M r : ℕ} (_hn : 0 < n) (hM : 0 < M)
    (hcop : Nat.Coprime r n) :
    ∃ r' : ℕ, r' ≡ r [MOD n] ∧ Nat.Coprime r' (n * M) := by
  let S : Finset ℕ := M.primeFactors.filter fun q ↦ ¬ q ∣ n
  let B : ℕ := ∏ q ∈ S, q
  have hcop_nB : Nat.Coprime n B := by
    refine Nat.Coprime.prod_right fun q hq ↦ ?_
    have hq_mem := Finset.mem_filter.mp hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
    exact (hq_prime.coprime_iff_not_dvd.mpr hq_mem.2).symm
  let cr := Nat.chineseRemainder hcop_nB r 1
  refine ⟨cr.val, cr.property.1, ?_⟩
  have hr'_n : Nat.Coprime cr.val n := by
    rw [Nat.Coprime, cr.property.1.gcd_eq]
    exact hcop
  have hr'_M : Nat.Coprime cr.val M := by
    by_contra hnot
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hnot
    have hq_r' : q ∣ cr.val := dvd_trans hq_dvd (Nat.gcd_dvd_left _ _)
    have hq_M : q ∣ M := dvd_trans hq_dvd (Nat.gcd_dvd_right _ _)
    by_cases hq_n : q ∣ n
    · exact hq_prime.ne_one (Nat.dvd_one.mp (hr'_n ▸ Nat.dvd_gcd hq_r' hq_n))
    · have hqS : q ∈ S :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq_prime, hq_M, hM.ne'⟩, hq_n⟩
      have hqB : q ∣ B := Finset.dvd_prod_of_mem _ hqS
      have hmod_q : cr.val ≡ 1 [MOD q] := cr.property.2.of_dvd hqB
      have h1 : 1 % q = 0 := by
        rw [← hmod_q, Nat.mod_eq_zero_of_dvd hq_r']
      exact hq_prime.ne_one (Nat.dvd_one.mp (Nat.dvd_of_mod_eq_zero h1))
  exact hr'_n.mul_right hr'_M

/-- **Margolis–del Río coprime-power formula** (natural-number exponents): if `u ∈ (ℤ[G])ˣ`
satisfies `u ^ n = 1` with `0 < n` and `Nat.Coprime r n`, then for every conjugacy class `C` of
the finite group `G`, the partial augmentation of `u ^ r` at `C` equals the sum of the partial
augmentations of `u` over all conjugacy classes `D` with `D ^ r = C`. -/
theorem classTraceLinearMap_pow_eq_sum_of_coprime {G : Type*} [Group G] [Finite G]
    {u : (MonoidAlgebra ℤ G)ˣ} {n r : ℕ} (hn : 0 < n) (hun : u ^ n = 1)
    (hcop : Nat.Coprime r n) (C : ConjClasses G) (S : Finset (ConjClasses G))
    (hS : ∀ D, D ∈ S ↔ D ^ r = C) :
    classTraceLinearMap ℤ G ((u ^ r : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) C =
      ∑ D ∈ S, classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) D := by
  obtain ⟨r', hr'_mod, hr'_cop⟩ := exists_modEq_coprime_mul hn (Nat.card_pos (α := G)) hcop
  have hur' : u ^ r' = u ^ r := by
    rw [pow_eq_pow_mod r' hun, pow_eq_pow_mod r hun, hr'_mod]
  have hcopG : Nat.Coprime r' (Nat.card G) :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hr'_cop
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  let v := ZMod.unitOfCoprime r' hcopG
  let s : ℕ := (v⁻¹ : (ZMod (Nat.card G))ˣ).val.val
  have hrs : r' * s ≡ 1 [MOD Nat.card G] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one,
      show (s : ZMod (Nat.card G)) = ((v⁻¹ : (ZMod (Nat.card G))ˣ) : ZMod (Nat.card G)) by simp [s],
      ← ZMod.coe_unitOfCoprime r' hcopG, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hpow_rs (D : ConjClasses G) : (D ^ r') ^ s = D := by
    have : Fintype G := Fintype.ofFinite G
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep D
    have hg_card : g ^ Nat.card G = 1 := by
      rw [Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    rw [ConjClasses.pow_mul, ConjClasses.mk_pow,
      pow_eq_pow_mod (r' * s) hg_card, hrs,
      ← pow_eq_pow_mod 1 hg_card, pow_one]
  have hpow_sr (D : ConjClasses G) : (D ^ s) ^ r' = D := by
    rw [ConjClasses.pow_mul, mul_comm, ← ConjClasses.pow_mul, hpow_rs]
  let D₀ : ConjClasses G := C ^ s
  have hD₀_r' : D₀ ^ r' = C := hpow_sr C
  have hzero_of_not_dvd {D : ConjClasses G} (hd : ¬ orderOf D.out ∣ n) :
      classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) D = 0 := by
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep D
    rw [ConjClasses.orderOf_out_mk] at hd
    exact classTraceLinearMap_eq_zero_of_not_orderOf_dvd hn hun hd
  have hpow_eq_of_dvd {D : ConjClasses G} (hd : orderOf D.out ∣ n) : D ^ r' = D ^ r := by
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep D
    rw [ConjClasses.orderOf_out_mk] at hd
    rw [ConjClasses.mk_pow, ConjClasses.mk_pow,
      pow_eq_pow_mod r' (pow_orderOf_eq_one g), pow_eq_pow_mod r (pow_orderOf_eq_one g),
      hr'_mod.of_dvd hd]
  have hD₀_eq : classTraceLinearMap ℤ G ((u ^ r : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) C =
      classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) D₀ := by
    rw [← hur', ← hD₀_r']
    obtain ⟨g₀, hg₀⟩ := ConjClasses.exists_rep D₀
    rw [← hg₀]
    exact classTraceLinearMap_pow_mk_eq_of_coprime_mul hn hun hr'_cop g₀
  rw [hD₀_eq]
  have hne_zero : ∀ D ∈ S, D ≠ D₀ → classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) D = 0 := by
    intro D hDS hne
    refine hzero_of_not_dvd fun hd ↦ hne ?_
    have hDr' : D ^ r' = C := (hpow_eq_of_dvd hd).trans ((hS D).mp hDS)
    rw [← hpow_rs D, hDr']
  by_cases hmem : D₀ ∈ S
  · symm
    exact Finset.sum_eq_single D₀ hne_zero (fun h ↦ absurd hmem h)
  · have hD₀_zero : classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) D₀ = 0 :=
      hzero_of_not_dvd fun hd ↦ hmem ((hS D₀).mpr ((hpow_eq_of_dvd hd).symm.trans hD₀_r'))
    rw [hD₀_zero]
    symm
    exact Finset.sum_eq_zero fun D hDS ↦ hne_zero D hDS (fun h ↦ hmem (h ▸ hDS))

/-- **Margolis–del Río coprime-power formula** (integer exponents): if `u ∈ (ℤ[G])ˣ` satisfies
`u ^ n = 1` with `0 < n` and `IsCoprime r (n : ℤ)`, then for every conjugacy class `C` of the
finite group `G`, the partial augmentation of `u ^ r` at `C` equals the sum of the partial
augmentations of `u` over all conjugacy classes `D` with `D.zpow r = C`. -/
theorem classTraceLinearMap_zpow_eq_sum_of_coprime {G : Type*} [Group G] [Finite G]
    {u : (MonoidAlgebra ℤ G)ˣ} {n : ℕ} {r : ℤ} (hn : 0 < n) (hun : u ^ n = 1)
    (hcop : IsCoprime r (n : ℤ)) (C : ConjClasses G) (S : Finset (ConjClasses G))
    (hS : ∀ D, D ∈ S ↔ D.zpow r = C) :
    classTraceLinearMap ℤ G ((u ^ r : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) C =
      ∑ D ∈ S, classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) D := by
  classical
  have : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  have hnZ : (0 : ℤ) < n := Int.natCast_pos.mpr hn
  let r₀ : ℕ := (r % (n : ℤ)).toNat
  have hr₀_eq : (r₀ : ℤ) = r % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg r hnZ.ne')
  have hmod : (r₀ : ℤ) ≡ r [ZMOD (n : ℤ)] := by
    rw [hr₀_eq]
    exact Int.mod_modEq r (n : ℤ)
  have hr₀_cop : Nat.Coprime r₀ n := by
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod.symm
    obtain ⟨a, b, hab⟩ := hcop
    have his : IsCoprime (r₀ : ℤ) (n : ℤ) := by
      refine ⟨a, b - a * t, ?_⟩
      calc
        a * (r₀ : ℤ) + (b - a * t) * (n : ℤ)
            = a * r + b * (n : ℤ) + a * ((r₀ : ℤ) - r - (n : ℤ) * t) := by ring
        _ = 1 + a * 0 := by rw [hab, ht, sub_self]
        _ = 1 := by ring
    exact Int.isCoprime_iff_nat_coprime.mp his
  have hur : u ^ r = u ^ r₀ := by
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod
    have hr_eq : r = (r₀ : ℤ) + (n : ℤ) * t := by linarith
    rw [hr_eq, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, hun, one_zpow, mul_one]
  let S₀ : Finset (ConjClasses G) := Finset.univ.filter fun D : ConjClasses G ↦ D ^ r₀ = C
  rw [hur, classTraceLinearMap_pow_eq_sum_of_coprime hn hun hr₀_cop C S₀ (fun D ↦ by simp [S₀])]
  have hrewrite (T : Finset (ConjClasses G)) :
      ∑ D ∈ T, classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) D =
        ∑ D : ConjClasses G,
          if D ∈ T then classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) D else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hrewrite S₀, hrewrite S]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  by_cases hd : orderOf D.out ∣ n
  · have hmodD : (r₀ : ℤ) ≡ r [ZMOD (orderOf D.out : ℤ)] :=
      hmod.of_dvd (Int.natCast_dvd_natCast.mpr hd)
    have hpowD : D ^ r₀ = D.zpow r := by
      rw [← ConjClasses.zpow_natCast, ConjClasses.zpow_eq_of_modEq_orderOf hmodD]
    have hiff : D ∈ S₀ ↔ D ∈ S := by
      rw [Finset.mem_filter, hS, hpowD]
      simp
    by_cases hD : D ∈ S₀
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hD h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mp hD) h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hD),
        ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mpr h) hD)]
  · have hzero : classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) D = 0 := by
      obtain ⟨g, rfl⟩ := ConjClasses.exists_rep D
      rw [ConjClasses.orderOf_out_mk] at hd
      exact classTraceLinearMap_eq_zero_of_not_orderOf_dvd hn hun hd
    simp [hzero]

end CoprimePower

/-! ### 4. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness in `ℤ[Equiv.Perm (Fin 3)]`: a `3`-cycle embeds as a normalized
unit `u` of order `3` whose partial augmentation vanishes on the transposition class, equals `1`
on its own class (which is fixed by `ConjClasses.zpow (-1)`), and witnesses
`Monoid.primeSpectrum (normalizedUnits ℤ (Equiv.Perm (Fin 3))) = {2, 3}`. -/
theorem partialAugmentationPower_perm_fin_three_witness :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let τ : Equiv.Perm (Fin 3) := σ * Equiv.swap 1 2
    let u : (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))ˣ := (of ℤ (Equiv.Perm (Fin 3))).toHomUnits τ
    u ∈ normalizedUnits ℤ (Equiv.Perm (Fin 3)) ∧
      orderOf u = 3 ∧
      (ConjClasses.mk τ).zpow (-1) = ConjClasses.mk τ ∧
      classTraceLinearMap ℤ (Equiv.Perm (Fin 3)) (u : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))
        (ConjClasses.mk σ) = 0 ∧
      classTraceLinearMap ℤ (Equiv.Perm (Fin 3))
        ((u ^ (-1 : ℤ) : (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))ˣ) :
          MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))
        (ConjClasses.mk τ) = 1 ∧
      Monoid.primeSpectrum (normalizedUnits ℤ (Equiv.Perm (Fin 3))) = {2, 3} := by
  intro σ τ u
  have hσ_ord : orderOf σ = 2 := by
    refine orderOf_eq_prime (by decide) (by decide)
  have hτ_ord : orderOf τ = 3 := by
    refine orderOf_eq_prime (by decide) (by decide)
  have hu_mem : u ∈ normalizedUnits ℤ (Equiv.Perm (Fin 3)) := of_mem_normalizedUnits τ
  have hu3 : u ^ 3 = 1 := by
    rw [← map_pow, show τ ^ 3 = 1 by decide, map_one]
  have hu_ne1 : u ≠ 1 := by
    intro h
    have h1 := congrArg (fun w : (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))ˣ ↦
      ((w : MonoidAlgebra ℤ (Equiv.Perm (Fin 3))).coeff τ)) h
    have hτ1 : τ ≠ 1 := by decide
    simp [u, of_apply, one_def, hτ1] at h1
  have hu_ord : orderOf u = 3 := orderOf_eq_prime hu3 hu_ne1
  have hτ_real : (ConjClasses.mk τ).zpow (-1) = ConjClasses.mk τ := by
    rw [ConjClasses.zpow_mk, zpow_neg_one]
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr
      (isConj_iff.mpr ⟨σ, by decide⟩)
  have hσ_zero : classTraceLinearMap ℤ (Equiv.Perm (Fin 3))
      (u : MonoidAlgebra ℤ (Equiv.Perm (Fin 3))) (ConjClasses.mk σ) = 0 :=
    classTraceLinearMap_eq_zero_of_prime_order_ne Nat.prime_three hu_mem hu_ord
      (by rw [ConjClasses.orderOf_out_mk, hσ_ord]; decide)
  have hu_inv : classTraceLinearMap ℤ (Equiv.Perm (Fin 3))
      ((u ^ (-1 : ℤ) : (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))ˣ) :
        MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))
      (ConjClasses.mk τ) = 1 := by
    have hval : ((u ^ (-1 : ℤ) : (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))ˣ) :
        MonoidAlgebra ℤ (Equiv.Perm (Fin 3))) = single τ⁻¹ (1 : ℤ) := by
      rw [zpow_neg_one, ← map_inv]
      rfl
    rw [hval, classTraceLinearMap_single,
      show ConjClasses.mk τ⁻¹ = ConjClasses.mk τ from by
        simpa [ConjClasses.zpow_mk, zpow_neg_one] using hτ_real,
      Finsupp.single_eq_same]
  have hspec : Monoid.primeSpectrum (normalizedUnits ℤ (Equiv.Perm (Fin 3))) = {2, 3} := by
    rw [primeSpectrum_normalizedUnits, primeSpectrum_perm_fin_three]
  exact ⟨hu_mem, hu_ord, hτ_real, hσ_zero, hu_inv, hspec⟩

end Witness

end MonoidAlgebra
