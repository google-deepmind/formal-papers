module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.Ring

/-!
# Linear Congruential Generators and the Hull--Dobell Theorem

This module develops the exact modular arithmetic, dynamical reversibility, and full-period
classification of linear congruential generators (LCGs) on $\mathbb{Z}/m\mathbb{Z}$:

* `ZMod.lcgStep m a c x`: one affine step $x \mapsto a x + c \pmod{m}$ on `ZMod m`.
* `ZMod.lcgOrbit m a c x k`: $k$-fold forward iteration $(a x + c \bmod m)^k$ with its additive
  composition law and geometric-series closed form
  `a^k * x + c * ∑ i ∈ Finset.range k, a^i`.
* `ZMod.IsFullPeriodLCG m a c`: full-period predicate asserting that
  `k : Fin m ↦ lcgOrbit m a c x k` surjects onto `ZMod m` from every seed `x : ZMod m`, together
  with bijectivity/injectivity equivalences for `1 ≤ m` and boundary evaluations at `m = 0, 1`.
* `ZMod.isFullPeriodLCG_iff_hullDobell`: the **Hull--Dobell theorem** for all `1 ≤ m`,
  characterizing full period by $\gcd(c, m) = 1$, $a \equiv 1 \pmod{p}$ for every prime $p \mid m$,
  and $a \equiv 1 \pmod{4}$ whenever $4 \mid m$.
* `ZMod.coprime_mul_of_isFullPeriodLCG`: full-period generators necessarily satisfy
  `Nat.Coprime a m`.
* `ZMod.lcgPrev`, `ZMod.lcgEquiv`, `ZMod.lcgIter`,
  `ZMod.lcgOrbit_sub_one_eq_lcgPrev_of_isFullPeriodLCG`:
  exact backward step $y \mapsto a^{-1}(y - c) \pmod{m}$, bundled permutation equivalence
  `ZMod m ≃ ZMod m`, bidirectional $\mathbb{Z}$-indexed orbit action when `Nat.Coprime a m`, and
  wraparound equivalence with `m - 1` forward steps on full-period generators.
* `ZMod.unitOfCoprime_inv_eq_pow_totient_sub_one`, `ZMod.unitOfCoprime_inv_eq_pow_sub_two_of_prime`,
  `ZMod.isFullPeriodLCG_two_pow_iff`: Euler-totient and prime Fermat modular inverse formulas,
  the power-of-two specialization ($2 \le w$), the 64-bit PCG full-period witness, and composite
  and Hull--Dobell sharpness counterexamples.

## Main declarations

* `ZMod.lcgStep`, `ZMod.lcgStep_def`, `ZMod.lcgStep_apply`: single affine congruential step.
* `ZMod.lcgOrbit`, `ZMod.lcgOrbit_def`, `ZMod.lcgOrbit_zero`, `ZMod.lcgOrbit_succ`,
  `ZMod.lcgOrbit_add`, `ZMod.lcgOrbit_eq_geom_sum`: forward iteration and geometric-sum closed
  form.
* `ZMod.IsFullPeriodLCG`, `ZMod.isFullPeriodLCG_def`, `ZMod.isFullPeriodLCG_iff`,
  `ZMod.isFullPeriodLCG_iff_bijective`, `ZMod.isFullPeriodLCG_iff_injective`: full-period
  predicate on `ZMod m`.
* `ZMod.isFullPeriodLCG_iff_hullDobell`, `ZMod.coprime_mul_of_isFullPeriodLCG`: the Hull--Dobell
  characterization and multiplier coprimality.
* `ZMod.lcgPrev`, `ZMod.lcgPrev_def`, `ZMod.lcgPrev_apply`, `ZMod.lcgPrev_lcgStep`,
  `ZMod.lcgStep_lcgPrev`, `ZMod.lcgEquiv`, `ZMod.lcgEquiv_apply`, `ZMod.lcgEquiv_symm_apply`:
  exact backward step and bijection on `ZMod m`.
* `ZMod.lcgIter`, `ZMod.lcgIter_def`, `ZMod.lcgIter_zero`, `ZMod.lcgIter_one`,
  `ZMod.lcgIter_neg_one`, `ZMod.lcgIter_ofNat`, `ZMod.lcgIter_negSucc`, `ZMod.lcgIter_add`,
  `ZMod.lcgIter_sub_add`, `ZMod.lcgIter_bijective`,
  `ZMod.lcgOrbit_period_of_isFullPeriodLCG`,
  `ZMod.lcgOrbit_sub_one_eq_lcgPrev_of_isFullPeriodLCG`: bidirectional $\mathbb{Z}$-indexed step
  action and full-period wraparound reversal.
* `ZMod.unitOfCoprime_inv_eq_pow_totient_sub_one`, `ZMod.lcgPrev_eq_pow_totient_sub_one`,
  `ZMod.unitOfCoprime_inv_eq_pow_sub_two_of_prime`, `ZMod.isFullPeriodLCG_two_pow_iff`,
  `ZMod.isFullPeriodLCG_two_pow_64_pcg`, `ZMod.pow_sub_two_ne_inv_eight`: totient inverse
  formulas, power-of-two criterion, 64-bit PCG witness, and sharpness counterexamples.

## References

* Emil Løvbak, Frédéric Blondeel, Adam Lee, Lander Vanroye, Andreas Van Barel, et al.,
  *Reversible random number generation for adjoint Monte Carlo simulation of the heat equation*,
  arXiv:2302.02778 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ZMod

/-! ### Affine Congruential Step and Forward Orbit -/

/-- One step of the linear congruential generator $x \mapsto a x + c \pmod{m}$ on `ZMod m`. -/
def lcgStep (m a c : ℕ) (x : ZMod m) : ZMod m :=
  (a : ZMod m) * x + (c : ZMod m)

/-- Definitional formula for `ZMod.lcgStep`. -/
theorem lcgStep_def (m a c : ℕ) (x : ZMod m) :
    lcgStep m a c x = (a : ZMod m) * x + (c : ZMod m) :=
  rfl

/-- Evaluation of `ZMod.lcgStep` on `x : ZMod m`. -/
@[simp, grind =]
theorem lcgStep_apply (m a c : ℕ) (x : ZMod m) :
    lcgStep m a c x = (a : ZMod m) * x + (c : ZMod m) :=
  rfl

/-- `k`-fold forward orbit of `ZMod.lcgStep m a c` starting from initial seed `x : ZMod m`. -/
def lcgOrbit (m a c : ℕ) (x : ZMod m) (k : ℕ) : ZMod m :=
  (lcgStep m a c)^[k] x

/-- Definitional formula for `ZMod.lcgOrbit`. -/
theorem lcgOrbit_def (m a c : ℕ) (x : ZMod m) (k : ℕ) :
    lcgOrbit m a c x k = (lcgStep m a c)^[k] x :=
  rfl

/-- Zero-step evaluation of `ZMod.lcgOrbit`. -/
@[simp, grind =]
theorem lcgOrbit_zero (m a c : ℕ) (x : ZMod m) :
    lcgOrbit m a c x 0 = x :=
  rfl

/-- Successor recurrence for `ZMod.lcgOrbit`. -/
@[simp, grind =]
theorem lcgOrbit_succ (m a c : ℕ) (x : ZMod m) (k : ℕ) :
    lcgOrbit m a c x (k + 1) = (a : ZMod m) * lcgOrbit m a c x k + (c : ZMod m) := by
  rw [lcgOrbit_def, Function.iterate_succ_apply', ← lcgOrbit_def, lcgStep_apply]

/-- Semigroup composition law for forward LCG orbits: `j + k` steps decompose into `j` steps
followed by `k` steps. -/
theorem lcgOrbit_add (m a c : ℕ) (x : ZMod m) (j k : ℕ) :
    lcgOrbit m a c x (j + k) = lcgOrbit m a c (lcgOrbit m a c x j) k := by
  rw [lcgOrbit_def, lcgOrbit_def, lcgOrbit_def, add_comm j k, Function.iterate_add_apply]

/-- Closed-form geometric-series expansion for `k` steps of a linear congruential generator. -/
theorem lcgOrbit_eq_geom_sum (m a c : ℕ) (x : ZMod m) (k : ℕ) :
    lcgOrbit m a c x k =
      (a : ZMod m) ^ k * x + (c : ZMod m) * ∑ i ∈ Finset.range k, (a : ZMod m) ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [lcgOrbit_succ, ih, Finset.sum_range_succ']
    simp only [pow_zero, pow_succ]
    rw [← Finset.sum_mul]
    ring

/-! ### Full-Period Predicate -/

/-- A linear congruential generator `(m, a, c)` has **full period** if from every seed `x : ZMod m`,
its first `m` iterates `k : Fin m ↦ lcgOrbit m a c x k` surject onto `ZMod m`. -/
def IsFullPeriodLCG (m a c : ℕ) : Prop :=
  ∀ x : ZMod m, Function.Surjective (fun k : Fin m ↦ lcgOrbit m a c x k)

/-- Definitional formula for `ZMod.IsFullPeriodLCG`. -/
theorem isFullPeriodLCG_def (m a c : ℕ) :
    IsFullPeriodLCG m a c =
      ∀ x : ZMod m, Function.Surjective (fun k : Fin m ↦ lcgOrbit m a c x k) :=
  rfl

/-- Characterization of `ZMod.IsFullPeriodLCG`. -/
@[simp]
theorem isFullPeriodLCG_iff (m a c : ℕ) :
    IsFullPeriodLCG m a c ↔
      ∀ x : ZMod m, Function.Surjective (fun k : Fin m ↦ lcgOrbit m a c x k) :=
  Iff.rfl

/-- For `1 ≤ m`, full period is equivalent to bijectivity of `k : Fin m ↦ lcgOrbit m a c x k`
from every seed `x : ZMod m`. -/
theorem isFullPeriodLCG_iff_bijective {m a c : ℕ} (hm : 1 ≤ m) :
    IsFullPeriodLCG m a c ↔
      ∀ x : ZMod m, Function.Bijective (fun k : Fin m ↦ lcgOrbit m a c x k) := by
  have : NeZero m := ⟨by omega⟩
  exact forall_congr' fun _ ↦
    ((Fintype.bijective_iff_surjective_and_card _).trans (and_iff_left (by simp))).symm

/-- For `1 ≤ m`, full period is equivalent to injectivity of `k : Fin m ↦ lcgOrbit m a c x k`
from every seed `x : ZMod m`. -/
theorem isFullPeriodLCG_iff_injective {m a c : ℕ} (hm : 1 ≤ m) :
    IsFullPeriodLCG m a c ↔
      ∀ x : ZMod m, Function.Injective (fun k : Fin m ↦ lcgOrbit m a c x k) := by
  have : NeZero m := ⟨by omega⟩
  exact (isFullPeriodLCG_iff_bijective hm).trans
    (forall_congr' fun _ ↦ (Fintype.bijective_iff_injective_and_card _).trans
      (and_iff_left (by simp)))

/-- At the degenerate modulus `m = 0`, no LCG has full period because `Fin 0` is empty while
`ZMod 0` is nonempty. -/
theorem not_isFullPeriodLCG_zero (a c : ℕ) : ¬ IsFullPeriodLCG 0 a c := by
  intro h
  obtain ⟨k, _⟩ := h 0 0
  exact k.elim0

/-! ### The Hull--Dobell Theorem -/

private lemma castHom_lcgOrbit_eq {m n a c : ℕ} (hnm : n ∣ m) (x : ZMod m) (k : ℕ) :
    ZMod.castHom hnm (ZMod n) (lcgOrbit m a c x k) =
      lcgOrbit n a c (ZMod.castHom hnm (ZMod n) x) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [lcgOrbit_succ, lcgOrbit_succ, map_add, map_mul, map_natCast, map_natCast, ih]

private lemma prime_dvd_modEq_one_of_isFullPeriodLCG {m a c p : ℕ}
    (hfull : IsFullPeriodLCG m a c) (hp : p.Prime) (hpm : p ∣ m) :
    a ≡ 1 [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hmod
  have ha1 : (a : ZMod p) ≠ 1 := fun h ↦
    hmod ((ZMod.natCast_eq_natCast_iff a 1 p).mp (by simpa using h))
  have hsub : 1 - (a : ZMod p) ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
  let z₀ : ZMod p := (1 - (a : ZMod p))⁻¹ * (c : ZMod p)
  have hz₀ : (a : ZMod p) * z₀ + (c : ZMod p) = z₀ := by
    calc
      (a : ZMod p) * z₀ + (c : ZMod p)
          = (a : ZMod p) * z₀ + (1 - (a : ZMod p)) * z₀ := by
            rw [mul_inv_cancel_left₀ hsub]
      _ = z₀ := by ring
  let φ : ZMod m →+* ZMod p := ZMod.castHom hpm (ZMod p)
  let x₀ : ZMod m := (z₀.val : ZMod m)
  have hx₀ : φ x₀ = z₀ := by simp [φ, x₀]
  have horbit : ∀ k : ℕ, φ (lcgOrbit m a c x₀ k) = z₀ := by
    intro k
    rw [castHom_lcgOrbit_eq hpm x₀ k, hx₀]
    induction k with
    | zero => rfl
    | succ k ih => rw [lcgOrbit_succ, ih, hz₀]
  obtain ⟨k, hk⟩ := hfull x₀ (((z₀ + 1).val : ZMod m))
  dsimp only at hk
  have hcongr := congrArg φ hk
  rw [horbit k.val] at hcongr
  have hy : φ (((z₀ + 1).val : ZMod m)) = z₀ + 1 := by simp [φ]
  rw [hy] at hcongr
  exact one_ne_zero (add_left_cancel (hcongr.symm.trans (add_zero z₀).symm))

private lemma hullDobell_of_isFullPeriodLCG {m a c : ℕ} (hfull : IsFullPeriodLCG m a c) :
    Nat.Coprime c m ∧
      (∀ p : ℕ, p.Prime → p ∣ m → a ≡ 1 [MOD p]) ∧
      (4 ∣ m → a ≡ 1 [MOD 4]) := by
  refine ⟨?_, fun p hp hpm ↦ prime_dvd_modEq_one_of_isFullPeriodLCG hfull hp hpm, ?_⟩
  · obtain ⟨k, hk⟩ := hfull 0 1
    dsimp only at hk
    rw [lcgOrbit_eq_geom_sum, mul_zero, zero_add] at hk
    exact (ZMod.isUnit_iff_coprime c m).mp (isUnit_iff_exists_inv.mpr ⟨_, hk⟩)
  · intro h4m
    have ha2 : a ≡ 1 [MOD 2] :=
      prime_dvd_modEq_one_of_isFullPeriodLCG hfull Nat.prime_two
        (dvd_trans (by decide : 2 ∣ 4) h4m)
    have hmod2 : a % 2 = 1 := ha2
    have hcases : a % 4 = 1 ∨ a % 4 = 3 := by omega
    rcases hcases with h1 | h3
    · exact h1
    · exfalso
      have ha4 : (a : ZMod 4) = 3 := by
        rw [← ZMod.natCast_mod a 4, h3]
        rfl
      let ψ : ZMod m →+* ZMod 4 := ZMod.castHom h4m (ZMod 4)
      have horbit : ∀ k : ℕ,
          ψ (lcgOrbit m a c 0 k) = 0 ∨ ψ (lcgOrbit m a c 0 k) = (c : ZMod 4) := by
        intro k
        rw [castHom_lcgOrbit_eq h4m 0 k, map_zero]
        induction k with
        | zero => exact Or.inl rfl
        | succ k ih =>
          rw [lcgOrbit_succ, ha4]
          rcases ih with h0 | hc4
          · rw [h0, mul_zero, zero_add]
            exact Or.inr rfl
          · rw [hc4]
            have h4c : (3 : ZMod 4) * (c : ZMod 4) + (c : ZMod 4) = 0 := by
              rw [show (3 : ZMod 4) * (c : ZMod 4) + (c : ZMod 4) =
                  (3 + 1 : ZMod 4) * (c : ZMod 4) by ring,
                show (3 + 1 : ZMod 4) = 0 by decide, zero_mul]
            exact Or.inl h4c
      let w : ZMod 4 := if (c : ZMod 4) = 1 then 2 else 1
      have hw0 : w ≠ 0 := by
        dsimp only [w]
        split_ifs <;> decide
      have hwc : w ≠ (c : ZMod 4) := by
        dsimp only [w]
        split_ifs with h
        · rw [h]; decide
        · exact Ne.symm h
      obtain ⟨k, hk⟩ := hfull 0 ((w.val : ZMod m))
      dsimp only at hk
      have hcongr := congrArg ψ hk
      have hy : ψ ((w.val : ZMod m)) = w := by simp [ψ]
      rw [hy] at hcongr
      rcases horbit k.val with h0 | hc4
      · exact hw0 (hcongr.symm.trans h0)
      · exact hwc (hcongr.symm.trans hc4)

private lemma prime_pow_dvd_of_dvd_geom_sum {p e a n : ℕ} (hp : p.Prime)
    (hpa : a ≡ 1 [MOD p]) (h4a : p = 2 → 2 ≤ e → a ≡ 1 [MOD 4])
    (hdvd : p ^ e ∣ ∑ i ∈ Finset.range n, a ^ i) : p ^ e ∣ n := by
  rcases eq_or_ne e 0 with rfl | he0
  · simp
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have ha0 : a ≠ 0 := by
    rintro rfl
    have hp1 : p ∣ 1 := Nat.modEq_zero_iff_dvd.mp hpa.symm
    exact hp.ne_one (Nat.dvd_one.mp hp1)
  rcases eq_or_ne a 1 with rfl | ha1
  · simp only [one_pow, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hdvd
    exact hdvd
  have ha2 : 2 ≤ a := by omega
  let S : ℕ := ∑ i ∈ Finset.range n, a ^ i
  by_cases hp2e1 : p = 2 ∧ e = 1
  · rcases hp2e1 with ⟨rfl, rfl⟩
    simp only [pow_one] at hdvd ⊢
    have ha_zmod : (a : ZMod 2) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff a 1 2).mpr hpa
    have hS_zmod : (S : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff S 2).mpr hdvd
    have hn_zmod : (n : ZMod 2) = 0 := by
      calc
        (n : ZMod 2) = ∑ _i ∈ Finset.range n, (1 : ZMod 2) := by simp
        _ = ∑ i ∈ Finset.range n, (a : ZMod 2) ^ i := by simp [ha_zmod]
        _ = (S : ZMod 2) := by push_cast [S]; rfl
        _ = 0 := hS_zmod
    exact (ZMod.natCast_eq_zero_iff n 2).mp hn_zmod
  · have hgeom : ((a : ℤ) - 1) * (S : ℤ) = (a : ℤ) ^ n - 1 := by
      push_cast [S]
      rw [mul_comm]
      exact geom_sum_mul (a : ℤ) n
    have h_pow :
        emultiplicity (p : ℤ) ((a : ℤ) ^ n - 1) =
          emultiplicity (p : ℤ) ((a : ℤ) - 1) + emultiplicity (p : ℤ) (n : ℤ) := by
      by_cases hp2 : p = 2
      · subst hp2
        have he2 : 2 ≤ e := by omega
        have ha4 : a ≡ 1 [MOD 4] := h4a rfl he2
        have h4_nat : 4 ∣ a - 1 := (Nat.modEq_iff_dvd' (by omega)).mp ha4.symm
        have h4_int : (4 : ℤ) ∣ (a : ℤ) - 1 := by
          simpa [Int.ofNat_sub (by omega : 1 ≤ a)] using Int.natCast_dvd_natCast.mpr h4_nat
        have h2_int : ¬ (2 : ℤ) ∣ (a : ℤ) := by
          intro h2
          have h2_nat : 2 ∣ a := Int.natCast_dvd_natCast.mp (by simpa using h2)
          have h2_1 : 2 ∣ a - (a - 1) := Nat.dvd_sub h2_nat (dvd_trans (by decide : 2 ∣ 4) h4_nat)
          rw [Nat.sub_sub_self (by omega)] at h2_1
          omega
        simpa [Int.natCast_emultiplicity] using Int.two_pow_sub_pow' n h4_int h2_int
      · have hodd : Odd p := hp.odd_of_ne_two hp2
        have hp_nat : p ∣ a - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hpa.symm
        have hp_int : (p : ℤ) ∣ (a : ℤ) - 1 := by
          simpa [Int.ofNat_sub (by omega : 1 ≤ a)] using Int.natCast_dvd_natCast.mpr hp_nat
        have ha_int : ¬ (p : ℤ) ∣ (a : ℤ) := by
          intro hdiv
          have ha_nat : p ∣ a := Int.natCast_dvd_natCast.mp (by simpa using hdiv)
          have hp_one : p ∣ a - (a - 1) := Nat.dvd_sub ha_nat hp_nat
          rw [Nat.sub_sub_self (by omega)] at hp_one
          exact hp.ne_one (Nat.dvd_one.mp hp_one)
        simpa [Int.natCast_emultiplicity] using
          Int.emultiplicity_pow_sub_pow hp hodd hp_int ha_int n
    have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hmul :
        emultiplicity (p : ℤ) ((a : ℤ) - 1) + emultiplicity (p : ℤ) (S : ℤ) =
          emultiplicity (p : ℤ) ((a : ℤ) - 1) + emultiplicity (p : ℤ) (n : ℤ) := by
      rw [← emultiplicity_mul hp_prime_int, hgeom, h_pow]
    have hfin : FiniteMultiplicity (p : ℤ) ((a : ℤ) - 1) :=
      Int.finiteMultiplicity_iff.mpr ⟨by exact_mod_cast hp.ne_one, by omega⟩
    have h_emult_eq : emultiplicity (p : ℤ) (S : ℤ) = emultiplicity (p : ℤ) (n : ℤ) :=
      WithTop.add_left_cancel (finiteMultiplicity_iff_emultiplicity_ne_top.mp hfin) hmul
    have hdvd_int : ((p : ℤ) ^ e) ∣ (S : ℤ) := by exact_mod_cast hdvd
    rw [pow_dvd_iff_le_emultiplicity, h_emult_eq, ← pow_dvd_iff_le_emultiplicity] at hdvd_int
    exact Int.natCast_dvd_natCast.mp hdvd_int

private lemma dvd_of_dvd_geom_sum {m a n : ℕ} (hm : 1 ≤ m)
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → a ≡ 1 [MOD p])
    (h4 : 4 ∣ m → a ≡ 1 [MOD 4])
    (hdvd : m ∣ ∑ i ∈ Finset.range n, a ^ i) : m ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact dvd_zero m
  have hm0 : m ≠ 0 := by omega
  refine (Nat.factorization_le_iff_dvd hm0 hn0).mp fun p ↦ ?_
  by_cases hfp : m.factorization p = 0
  · omega
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hfp)
  set e := m.factorization p
  have hpe_m : p ^ e ∣ m := Nat.ordProj_dvd m p
  have hp_m : p ∣ m := dvd_trans (dvd_pow_self p hfp) hpe_m
  have hpe_n : p ^ e ∣ n :=
    prime_pow_dvd_of_dvd_geom_sum hp_prime (hp p hp_prime hp_m)
      (fun hp2 he2 ↦ h4 (by subst hp2; exact dvd_trans (pow_dvd_pow 2 he2) hpe_m))
      (dvd_trans hpe_m hdvd)
  exact (hp_prime.pow_dvd_iff_le_factorization hn0).mp hpe_n

private lemma coprime_of_forall_prime_dvd_modEq_one {m a : ℕ}
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → a ≡ 1 [MOD p]) : Nat.Coprime a m := by
  refine Nat.coprime_of_dvd fun p hp_prime hpa hpm ↦ ?_
  have : Fact p.Prime := ⟨hp_prime⟩
  have h1 : (a : ZMod p) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff a 1 p).mpr (hp p hp_prime hpm)
  have h0 : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr hpa
  exact one_ne_zero (h1.symm.trans h0)

private lemma surjective_orbit_of_injective_step {α : Type*} [Fintype α] {f : α → α}
    (hf : Function.Injective f) {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card α = m)
    {x₀ : α} (hsurj : Function.Surjective (fun k : Fin m ↦ f^[k] x₀)) :
    ∀ x : α, Function.Surjective (fun k : Fin m ↦ f^[k] x) := by
  have hinj : Function.Injective (fun k : Fin m ↦ f^[k] x₀) :=
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, by simp [hcard]⟩).1
  have hperiod : f^[m] x₀ = x₀ := by
    obtain ⟨r, hr⟩ := hsurj (f^[m] x₀)
    dsimp only at hr
    rcases eq_or_ne r.val 0 with hr0 | hr0
    · simpa [hr0] using hr.symm
    · exfalso
      obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hstep : f (f^[r'] x₀) = f (f^[m'] x₀) := by
        rw [← Function.iterate_succ_apply' f r' x₀, ← hr',
          ← Function.iterate_succ_apply' f m' x₀, ← hm']
        exact hr
      have hprev := hf hstep
      have heq_fin : (⟨r', by omega⟩ : Fin m) = ⟨m', by omega⟩ := hinj hprev
      have heq_val : r' = m' := congrArg Fin.val heq_fin
      omega
  have hiter_mul : ∀ n q : ℕ, f^[n + m * q] x₀ = f^[n] x₀ := by
    intro n q
    induction q with
    | zero => simp
    | succ q ih =>
      have hadd : n + m * (q + 1) = (n + m * q) + m := by ring
      rw [hadd, Function.iterate_add_apply, hperiod, ih]
  intro x y
  obtain ⟨j, rfl⟩ := hsurj x
  obtain ⟨i, rfl⟩ := hsurj y
  refine ⟨⟨(i.val + (m - j.val)) % m, Nat.mod_lt _ hm⟩, ?_⟩
  dsimp only
  rw [← Function.iterate_add_apply]
  set q := (i.val + (m - j.val)) / m
  have hmod : (i.val + (m - j.val)) % m + m * q = i.val + (m - j.val) :=
    Nat.mod_add_div _ m
  have hidx : (i.val + (m - j.val)) % m + j.val + m * q = i.val + m * 1 := by omega
  rw [← hiter_mul _ q, hidx, hiter_mul _ 1]

/-- **Hull--Dobell Theorem**: For any positive modulus `1 ≤ m`, the linear congruential generator
$x \mapsto a x + c \pmod{m}$ has full period `m` from every seed if and only if:
1. `Nat.Coprime c m` ($\gcd(c, m) = 1$),
2. `a ≡ 1 [MOD p]` for every prime `p ∣ m`, and
3. `a ≡ 1 [MOD 4]` whenever `4 ∣ m`. -/
theorem isFullPeriodLCG_iff_hullDobell {m a c : ℕ} (hm : 1 ≤ m) :
    IsFullPeriodLCG m a c ↔
      Nat.Coprime c m ∧
        (∀ p : ℕ, p.Prime → p ∣ m → a ≡ 1 [MOD p]) ∧
        (4 ∣ m → a ≡ 1 [MOD 4]) := by
  refine ⟨hullDobell_of_isFullPeriodLCG, ?_⟩
  rintro ⟨hc, hp, h4⟩
  have ha : Nat.Coprime a m := coprime_of_forall_prime_dvd_modEq_one hp
  have : NeZero m := ⟨by omega⟩
  have hinj_sum :
      Function.Injective (fun k : Fin m ↦ ∑ i ∈ Finset.range k.val, (a : ZMod m) ^ i) := by
    intro j k hjk_eq
    wlog hjk : j.val ≤ k.val generalizing j k
    · exact (this (j := k) (k := j) hjk_eq.symm (by omega)).symm
    have hsplit : k.val = j.val + (k.val - j.val) := (Nat.add_sub_of_le hjk).symm
    have hsum :
        (∑ i ∈ Finset.range j.val, (a : ZMod m) ^ i) +
            ∑ i ∈ Finset.range (k.val - j.val), (a : ZMod m) ^ (j.val + i) =
          ∑ i ∈ Finset.range j.val, (a : ZMod m) ^ i := by
      rw [← Finset.sum_range_add (fun i ↦ (a : ZMod m) ^ i) j.val (k.val - j.val), ← hsplit]
      exact hjk_eq.symm
    have htail : ∑ i ∈ Finset.range (k.val - j.val), (a : ZMod m) ^ (j.val + i) = 0 :=
      add_left_cancel (hsum.trans (add_zero _).symm)
    have hfac :
        (a : ZMod m) ^ j.val * ∑ i ∈ Finset.range (k.val - j.val), (a : ZMod m) ^ i = 0 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans htail
      rw [← pow_add]
    have hunit : IsUnit ((a : ZMod m) ^ j.val) := by
      rw [← ZMod.coe_unitOfCoprime a ha, ← Units.val_pow_eq_pow_val]
      exact Units.isUnit _
    have hgeom0 : ∑ i ∈ Finset.range (k.val - j.val), (a : ZMod m) ^ i = 0 :=
      hunit.mul_right_eq_zero.mp hfac
    have hdvd_m : m ∣ ∑ i ∈ Finset.range (k.val - j.val), a ^ i := by
      refine (ZMod.natCast_eq_zero_iff _ m).mp ?_
      push_cast
      exact hgeom0
    have hdvd_diff : m ∣ k.val - j.val := dvd_of_dvd_geom_sum hm hp h4 hdvd_m
    have hdiff0 : k.val - j.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff (by omega)
    exact Fin.ext (by omega)
  have hsurj_sum :
      Function.Surjective (fun k : Fin m ↦ ∑ i ∈ Finset.range k.val, (a : ZMod m) ^ i) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj_sum, by simp⟩).surjective
  have hsurj0 : Function.Surjective (fun k : Fin m ↦ lcgOrbit m a c 0 k) := by
    intro y
    obtain ⟨k, hk⟩ := hsurj_sum (((ZMod.unitOfCoprime c hc : (ZMod m)ˣ)⁻¹ : (ZMod m)ˣ) * y)
    dsimp only at hk
    refine ⟨k, ?_⟩
    dsimp only
    rw [lcgOrbit_eq_geom_sum, mul_zero, zero_add, hk, ← mul_assoc,
      ← ZMod.coe_unitOfCoprime c hc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hstep_inj : Function.Injective (lcgStep m a c) := by
    intro x₁ x₂ hx
    have hx' : (a : ZMod m) * x₁ = (a : ZMod m) * x₂ :=
      add_right_cancel (b := (c : ZMod m)) (by simpa [lcgStep_apply] using hx)
    have hunit : IsUnit (a : ZMod m) := (ZMod.isUnit_iff_coprime a m).mpr ha
    exact hunit.mul_left_cancel hx'
  exact surjective_orbit_of_injective_step hstep_inj hm (ZMod.card m) hsurj0

/-- At the trivial modulus `m = 1`, every linear congruential generator has full period `1`. -/
theorem isFullPeriodLCG_one (a c : ℕ) : IsFullPeriodLCG 1 a c := by
  rw [isFullPeriodLCG_iff_hullDobell le_rfl]
  exact ⟨Nat.coprime_one_right c, fun p hp hpdvd ↦ absurd (Nat.dvd_one.mp hpdvd) hp.ne_one,
    fun h4 ↦ absurd h4 (by decide)⟩

/-- Any full-period linear congruential generator modulo `1 ≤ m` has multiplier `a` coprime
to `m`. -/
theorem coprime_mul_of_isFullPeriodLCG {m a c : ℕ} (hm : 1 ≤ m)
    (hfull : IsFullPeriodLCG m a c) : Nat.Coprime a m := by
  obtain ⟨_, hp, _⟩ := (isFullPeriodLCG_iff_hullDobell hm).mp hfull
  exact coprime_of_forall_prime_dvd_modEq_one hp

/-! ### Exact Reversal, Equivalence, and Bidirectional Iteration -/

/-- Exact backward step $y \mapsto a^{-1}(y - c) \pmod{m}$ inverting `ZMod.lcgStep m a c` when
`ha : Nat.Coprime a m`. -/
def lcgPrev (m a c : ℕ) (ha : Nat.Coprime a m) (y : ZMod m) : ZMod m :=
  ((ZMod.unitOfCoprime a ha : (ZMod m)ˣ)⁻¹ : ZMod m) * (y - (c : ZMod m))

/-- Definitional formula for `ZMod.lcgPrev`. -/
theorem lcgPrev_def (m a c : ℕ) (ha : Nat.Coprime a m) (y : ZMod m) :
    lcgPrev m a c ha y =
      ((ZMod.unitOfCoprime a ha : (ZMod m)ˣ)⁻¹ : ZMod m) * (y - (c : ZMod m)) :=
  rfl

/-- Evaluation of `ZMod.lcgPrev` on `y : ZMod m`. -/
@[simp, grind =]
theorem lcgPrev_apply (m a c : ℕ) (ha : Nat.Coprime a m) (y : ZMod m) :
    lcgPrev m a c ha y =
      ((ZMod.unitOfCoprime a ha : (ZMod m)ˣ)⁻¹ : ZMod m) * (y - (c : ZMod m)) :=
  rfl

/-- `ZMod.lcgPrev` is a left inverse to `ZMod.lcgStep`. -/
theorem lcgPrev_lcgStep (m a c : ℕ) (ha : Nat.Coprime a m) (x : ZMod m) :
    lcgPrev m a c ha (lcgStep m a c x) = x := by
  have hunit : IsUnit (a : ZMod m) := (ZMod.isUnit_iff_coprime a m).mpr ha
  have hinv : ((ZMod.unitOfCoprime a ha : (ZMod m)ˣ)⁻¹ : ZMod m) * (a : ZMod m) = 1 := by
    rw [ZMod.coe_unitOfCoprime a ha, mul_comm, ZMod.mul_inv_of_unit (a : ZMod m) hunit]
  rw [lcgStep_apply, lcgPrev_apply, add_sub_cancel_right, ← mul_assoc, hinv, one_mul]

/-- `ZMod.lcgPrev` is a right inverse to `ZMod.lcgStep`. -/
theorem lcgStep_lcgPrev (m a c : ℕ) (ha : Nat.Coprime a m) (y : ZMod m) :
    lcgStep m a c (lcgPrev m a c ha y) = y := by
  have hunit : IsUnit (a : ZMod m) := (ZMod.isUnit_iff_coprime a m).mpr ha
  have hinv : (a : ZMod m) * ((ZMod.unitOfCoprime a ha : (ZMod m)ˣ)⁻¹ : ZMod m) = 1 := by
    rw [ZMod.coe_unitOfCoprime a ha, ZMod.mul_inv_of_unit (a : ZMod m) hunit]
  rw [lcgPrev_apply, lcgStep_apply, ← mul_assoc, hinv, one_mul, sub_add_cancel]

/-- Bundled bijection `ZMod m ≃ ZMod m` induced by an invertible linear congruential generator. -/
def lcgEquiv (m a c : ℕ) (ha : Nat.Coprime a m) : ZMod m ≃ ZMod m where
  toFun := lcgStep m a c
  invFun := lcgPrev m a c ha
  left_inv := lcgPrev_lcgStep m a c ha
  right_inv := lcgStep_lcgPrev m a c ha

/-- Forward evaluation of `ZMod.lcgEquiv`. -/
@[simp]
theorem lcgEquiv_apply (m a c : ℕ) (ha : Nat.Coprime a m) (x : ZMod m) :
    lcgEquiv m a c ha x = (a : ZMod m) * x + (c : ZMod m) :=
  rfl

/-- Inverse evaluation of `ZMod.lcgEquiv`. -/
@[simp]
theorem lcgEquiv_symm_apply (m a c : ℕ) (ha : Nat.Coprime a m) (y : ZMod m) :
    (lcgEquiv m a c ha).symm y =
      ((ZMod.unitOfCoprime a ha : (ZMod m)ˣ)⁻¹ : ZMod m) * (y - (c : ZMod m)) :=
  rfl

/-- Bidirectional `ℤ`-indexed iteration of an invertible linear congruential generator
on `ZMod m`. -/
def lcgIter (m a c : ℕ) (ha : Nat.Coprime a m) (k : ℤ) (x : ZMod m) : ZMod m :=
  ((lcgEquiv m a c ha : Equiv.Perm (ZMod m)) ^ k) x

/-- Definitional formula for `ZMod.lcgIter`. -/
theorem lcgIter_def (m a c : ℕ) (ha : Nat.Coprime a m) (k : ℤ) (x : ZMod m) :
    lcgIter m a c ha k x = ((lcgEquiv m a c ha : Equiv.Perm (ZMod m)) ^ k) x :=
  rfl

/-- Zero-step evaluation of `ZMod.lcgIter`. -/
@[simp]
theorem lcgIter_zero (m a c : ℕ) (ha : Nat.Coprime a m) (x : ZMod m) :
    lcgIter m a c ha 0 x = x := by
  simp [lcgIter]

/-- Single forward step evaluation of `ZMod.lcgIter`. -/
@[simp]
theorem lcgIter_one (m a c : ℕ) (ha : Nat.Coprime a m) (x : ZMod m) :
    lcgIter m a c ha 1 x = (a : ZMod m) * x + (c : ZMod m) := by
  simp [lcgIter]

/-- Single backward step evaluation of `ZMod.lcgIter`. -/
@[simp]
theorem lcgIter_neg_one (m a c : ℕ) (ha : Nat.Coprime a m) (x : ZMod m) :
    lcgIter m a c ha (-1) x =
      ((ZMod.unitOfCoprime a ha : (ZMod m)ˣ)⁻¹ : ZMod m) * (x - (c : ZMod m)) := by
  simp [lcgIter]

/-- Nonnegative integer evaluation of `ZMod.lcgIter` coincides with `ZMod.lcgOrbit`. -/
theorem lcgIter_ofNat (m a c : ℕ) (ha : Nat.Coprime a m) (n : ℕ) (x : ZMod m) :
    lcgIter m a c ha (n : ℤ) x = lcgOrbit m a c x n := by
  rw [lcgIter, zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
  rfl

/-- Negative integer evaluation of `ZMod.lcgIter` iterates `ZMod.lcgPrev`. -/
theorem lcgIter_negSucc (m a c : ℕ) (ha : Nat.Coprime a m) (n : ℕ) (x : ZMod m) :
    lcgIter m a c ha (Int.negSucc n) x = (lcgPrev m a c ha)^[n + 1] x := by
  rw [lcgIter, zpow_negSucc, ← inv_pow, ← Equiv.Perm.iterate_eq_pow]
  rfl

/-- Additive group action law for bidirectional LCG iteration `ZMod.lcgIter`. -/
theorem lcgIter_add (m a c : ℕ) (ha : Nat.Coprime a m) (j k : ℤ) (x : ZMod m) :
    lcgIter m a c ha (j + k) x = lcgIter m a c ha j (lcgIter m a c ha k x) := by
  rw [lcgIter, zpow_add, Equiv.Perm.mul_apply, ← lcgIter, ← lcgIter]

/-- Difference-plus-offset cancellation for bidirectional LCG iteration `ZMod.lcgIter`. -/
theorem lcgIter_sub_add (m a c : ℕ) (ha : Nat.Coprime a m) (j k : ℤ) (x : ZMod m) :
    lcgIter m a c ha (j - k) (lcgIter m a c ha k x) = lcgIter m a c ha j x := by
  rw [← lcgIter_add, sub_add_cancel]

/-- For every `k : ℤ`, `ZMod.lcgIter m a c ha k` is a bijection on `ZMod m`. -/
theorem lcgIter_bijective (m a c : ℕ) (ha : Nat.Coprime a m) (k : ℤ) :
    Function.Bijective (lcgIter m a c ha k) :=
  ((lcgEquiv m a c ha : Equiv.Perm (ZMod m)) ^ k).bijective

/-- Every seed of a full-period linear congruential generator modulo `1 ≤ m` returns to itself
after `m` forward steps. -/
theorem lcgOrbit_period_of_isFullPeriodLCG {m a c : ℕ} (hm : 1 ≤ m)
    (hfull : IsFullPeriodLCG m a c) (x : ZMod m) :
    lcgOrbit m a c x m = x := by
  have ha : Nat.Coprime a m := coprime_mul_of_isFullPeriodLCG hm hfull
  have hsurj : Function.Surjective (fun k : Fin m ↦ lcgOrbit m a c x k) := hfull x
  have hinj : Function.Injective (fun k : Fin m ↦ lcgOrbit m a c x k) :=
    (isFullPeriodLCG_iff_injective hm).mp hfull x
  have hstep_inj : Function.Injective (lcgStep m a c) := (lcgEquiv m a c ha).injective
  obtain ⟨r, hr⟩ := hsurj (lcgOrbit m a c x m)
  dsimp only at hr
  rcases eq_or_ne r.val 0 with hr0 | hr0
  · simpa [hr0] using hr.symm
  · exfalso
    obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hstep : lcgStep m a c (lcgOrbit m a c x r') = lcgStep m a c (lcgOrbit m a c x m') := by
      rw [lcgOrbit_def m a c x r', ← Function.iterate_succ_apply' (lcgStep m a c) r' x, ← hr',
        ← lcgOrbit_def m a c x r.val, lcgOrbit_def m a c x m',
        ← Function.iterate_succ_apply' (lcgStep m a c) m' x, ← hm', ← lcgOrbit_def m a c x m]
      exact hr
    have heq_fin : (⟨r', by omega⟩ : Fin m) = ⟨m', by omega⟩ := hinj (hstep_inj hstep)
    have heq_val : r' = m' := congrArg Fin.val heq_fin
    omega

/-- For a full-period linear congruential generator modulo `1 ≤ m`, advancing `m - 1` forward
steps from `y` equals taking a single backward step `ZMod.lcgPrev m a c ha y`. -/
theorem lcgOrbit_sub_one_eq_lcgPrev_of_isFullPeriodLCG {m a c : ℕ} (hm : 1 ≤ m)
    (hfull : IsFullPeriodLCG m a c) (ha : Nat.Coprime a m) (y : ZMod m) :
    lcgOrbit m a c y (m - 1) = lcgPrev m a c ha y := by
  have hm_sub : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  have hstep : lcgStep m a c (lcgOrbit m a c y (m - 1)) = y := by
    rw [lcgOrbit_def m a c y (m - 1), ← Function.iterate_succ_apply' (lcgStep m a c) (m - 1) y,
      Nat.succ_eq_add_one, ← hm_sub, ← lcgOrbit_def m a c y m]
    exact lcgOrbit_period_of_isFullPeriodLCG hm hfull y
  have hres := congrArg (lcgPrev m a c ha) hstep
  rw [lcgPrev_lcgStep] at hres
  exact hres

/-! ### Euler-Totient Inverse Formula and Power-of-Two Specialization -/

/-- For any positive modulus `1 ≤ m` and `ha : Nat.Coprime a m`, the modular inverse of `a` in
`ZMod m` equals `a ^ (Nat.totient m - 1)`. -/
theorem unitOfCoprime_inv_eq_pow_totient_sub_one {m a : ℕ} (hm : 1 ≤ m) (ha : Nat.Coprime a m) :
    ((ZMod.unitOfCoprime a ha : (ZMod m)ˣ)⁻¹ : ZMod m) = (a : ZMod m) ^ (Nat.totient m - 1) := by
  have hpos : 1 ≤ Nat.totient m := Nat.totient_pos.mpr hm
  have hsplit : (Nat.totient m - 1) + 1 = Nat.totient m := Nat.sub_add_cancel hpos
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime a ha
  have hu_pow : u ^ Nat.totient m = 1 := ZMod.pow_totient u
  have hu_inv : u⁻¹ = u ^ (Nat.totient m - 1) := by
    refine inv_eq_of_mul_eq_one_left ?_
    rw [← pow_succ, hsplit, hu_pow]
  change ((u⁻¹ : (ZMod m)ˣ) : ZMod m) = (a : ZMod m) ^ (Nat.totient m - 1)
  rw [hu_inv, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]

/-- Explicit Euler-totient power formula for `ZMod.lcgPrev` when `1 ≤ m`. -/
theorem lcgPrev_eq_pow_totient_sub_one {m a c : ℕ} (hm : 1 ≤ m) (ha : Nat.Coprime a m)
    (y : ZMod m) :
    lcgPrev m a c ha y = (a : ZMod m) ^ (Nat.totient m - 1) * (y - (c : ZMod m)) := by
  rw [lcgPrev_apply, unitOfCoprime_inv_eq_pow_totient_sub_one hm ha]

/-- For a prime modulus `m.Prime` and `ha : Nat.Coprime a m`, Fermat's little theorem yields
`a⁻¹ = a ^ (m - 2)` in `ZMod m`. -/
theorem unitOfCoprime_inv_eq_pow_sub_two_of_prime {m a : ℕ} (hm : m.Prime)
    (ha : Nat.Coprime a m) :
    ((ZMod.unitOfCoprime a ha : (ZMod m)ˣ)⁻¹ : ZMod m) = (a : ZMod m) ^ (m - 2) := by
  rw [unitOfCoprime_inv_eq_pow_totient_sub_one hm.one_lt.le ha, Nat.totient_prime hm, Nat.sub_sub]

/-- Power-of-two specialization of the Hull--Dobell theorem: for `2 ≤ w`, an LCG modulo `2 ^ w`
has full period if and only if `c` is odd and `a ≡ 1 [MOD 4]`. -/
theorem isFullPeriodLCG_two_pow_iff {w a c : ℕ} (hw : 2 ≤ w) :
    IsFullPeriodLCG (2 ^ w) a c ↔ Odd c ∧ a ≡ 1 [MOD 4] := by
  rw [isFullPeriodLCG_iff_hullDobell Nat.one_le_two_pow]
  have h4 : 4 ∣ 2 ^ w := by
    have h4eq : (4 : ℕ) = 2 ^ 2 := by decide
    rw [h4eq]
    exact Nat.pow_dvd_pow 2 hw
  have hcop_iff : Nat.Coprime c (2 ^ w) ↔ Odd c := by
    rw [Nat.coprime_pow_right_iff (by omega) c 2, Nat.coprime_two_right, Nat.odd_iff]
  constructor
  · rintro ⟨hc, _, ha4⟩
    exact ⟨hcop_iff.mp hc, ha4 h4⟩
  · rintro ⟨hcodd, ha4⟩
    refine ⟨hcop_iff.mpr hcodd, ?_, fun _ ↦ ha4⟩
    intro p hp hpdvd
    have hp2 : p = 2 :=
      ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hpdvd)).resolve_left hp.ne_one
    subst hp2
    exact ha4.of_dvd (by decide)

/-! ### Concrete Benchmarks and Sharpness Counterexamples -/

/-- Concrete 64-bit PCG full-period witness: `(m, a, c) = (2 ^ 64, 6364136223846793005, 1)` has
full period `2 ^ 64`. -/
theorem isFullPeriodLCG_two_pow_64_pcg :
    IsFullPeriodLCG (2 ^ 64) 6364136223846793005 1 := by
  rw [isFullPeriodLCG_two_pow_iff (by decide)]
  exact ⟨by decide, by decide⟩

/-- Composite-modulus sharpness counterexample: Fermat's formula `a ^ (m - 2)` fails at `m = 8`
and `a = 5`, where `5 ^ 6 ≡ 1 ≠ 5 ≡ 5⁻¹ [MOD 8]`. -/
theorem pow_sub_two_ne_inv_eight :
    (5 : ZMod 8) ^ (8 - 2) ≠ ((ZMod.unitOfCoprime 5 (by decide) : (ZMod 8)ˣ)⁻¹ : ZMod 8) := by
  rw [unitOfCoprime_inv_eq_pow_totient_sub_one (by decide) (by decide)]
  decide

/-- Positive mixed-radix Hull--Dobell witness: `(m, a, c) = (12, 13, 5)` has full period `12`. -/
theorem isFullPeriodLCG_twelve_thirteen_five :
    IsFullPeriodLCG 12 13 5 := by
  rw [isFullPeriodLCG_iff_hullDobell (by decide)]
  refine ⟨by decide, fun p hp hpm ↦ ?_, by decide⟩
  have hle : p ≤ 12 := Nat.le_of_dvd (by decide) hpm
  interval_cases p <;>
    first | exact absurd hp (by decide) | exact absurd hpm (by decide) | decide

/-- Negative Hull--Dobell sharpness witness for `Nat.Coprime c m`: at `(m, a, c) = (9, 4, 3)`,
`4 ≡ 1 [MOD 3]` and `4 ∤ 9` hold, yet `gcd(3, 9) = 3 ≠ 1`, so full period fails. -/
theorem not_isFullPeriodLCG_coprime_fail :
    ¬ IsFullPeriodLCG 9 4 3 := by
  rw [isFullPeriodLCG_iff_hullDobell (by decide)]
  rintro ⟨hc, _⟩
  exact absurd hc (by decide)

/-- Negative Hull--Dobell sharpness witness for prime congruences: at `(m, a, c) = (10, 3, 7)`,
`gcd(7, 10) = 1`, `3 ≡ 1 [MOD 2]`, and `4 ∤ 10` hold, yet `3 ≢ 1 [MOD 5]`, so full period fails. -/
theorem not_isFullPeriodLCG_prime_fail :
    ¬ IsFullPeriodLCG 10 3 7 := by
  rw [isFullPeriodLCG_iff_hullDobell (by decide)]
  rintro ⟨_, hp, _⟩
  have h5 : 3 ≡ 1 [MOD 5] := hp 5 (by decide) (by decide)
  exact absurd h5 (by decide)

/-- Negative Hull--Dobell sharpness witness for `4 ∣ m`: at `(m, a, c) = (12, 7, 5)`,
`gcd(5, 12) = 1`, `7 ≡ 1 [MOD 2]`, and `7 ≡ 1 [MOD 3]` hold, yet `7 ≢ 1 [MOD 4]`, so full
period fails. -/
theorem not_isFullPeriodLCG_four_fail :
    ¬ IsFullPeriodLCG 12 7 5 := by
  rw [isFullPeriodLCG_iff_hullDobell (by decide)]
  rintro ⟨_, _, h4⟩
  have hmod : 7 ≡ 1 [MOD 4] := h4 (by decide)
  exact absurd hmod (by decide)

end ZMod
