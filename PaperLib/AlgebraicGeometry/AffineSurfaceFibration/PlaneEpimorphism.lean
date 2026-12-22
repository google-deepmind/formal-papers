module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.LaurentSeries.Rescale
import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneApproxRoot
import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LaurentUniformizer

/-!
# Abhyankar–Moh–Suzuki Degree Divisibility Theorem

This module proves the characteristic-zero Abhyankar–Moh–Suzuki degree divisibility theorem
(`Polynomial.PlaneEpimorphism.exists_dvd_natDegree_of_adjoin_eq_top`): if `f, g : Polynomial k`
generate `Polynomial k` as a `k`-algebra (`Algebra.adjoin k {f, g} = ⊤`) over a characteristic-zero
field `k` and both have positive degree, then `f.natDegree ∣ g.natDegree` or
`g.natDegree ∣ f.natDegree`. As an immediate corollary over an algebraically closed
characteristic-zero field, a non-dividing pair `(f, g)` must admit either a common root of
`(f', g')` (cusp) or a double point `a ≠ b` with `f(a) = f(b)` and `g(a) = g(b)`.
-/

@[expose] public section

open scoped LaurentSeries PowerSeries Polynomial WithZero
open Polynomial
open Polynomial.PlaneApproxRoot

namespace Polynomial.PlaneEpimorphism

/-! ### 3. Characteristic exponents, approximate-root contradiction, and AMS divisibility -/

section CharacteristicExponents

private theorem zpow_eq_one_iff_dvd {F : Type*} [Field F] {m : ℕ} (hm : 0 < m)
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (ζu : Fˣ) (hζu : (ζu : F) = ζ) (t : ℤ) :
    ζu ^ t = 1 ↔ (m : ℤ) ∣ t := by
  have hmZ : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
  have hpowm : ζu ^ m = 1 := by
    ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, hζu, hζ.pow_eq_one]
  constructor
  · intro ht
    set r : ℤ := t % (m : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg t (ne_of_gt hmZ)
    have hrm : r < (m : ℤ) := Int.emod_lt_of_pos t hmZ
    have hdiv : t = (m : ℤ) * (t / (m : ℤ)) + r := by
      have := Int.emod_add_mul_ediv t (m : ℤ)
      linarith
    have hzr : ζu ^ r = 1 := by
      have h1 : ζu ^ t = (ζu ^ (m : ℤ)) ^ (t / (m : ℤ)) * ζu ^ r := by
        rw [← zpow_mul, ← zpow_add, ← hdiv]
      rw [zpow_natCast, hpowm, one_zpow, one_mul] at h1
      exact h1.symm.trans ht
    set rn : ℕ := r.toNat
    have hrn : (rn : ℤ) = r := Int.toNat_of_nonneg hr0
    have hζrn : ζ ^ rn = 1 := by
      have h2 := congrArg (fun u : Fˣ ↦ (u : F)) (show ζu ^ rn = 1 by
        rw [← zpow_natCast, hrn]; exact hzr)
      simpa [hζu] using h2
    have hdvd : m ∣ rn := hζ.dvd_of_pow_eq_one rn hζrn
    have hrn_lt : rn < m := by omega
    have hrn0 : rn = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hrn_lt
    have hr_zero : t % (m : ℤ) = 0 := by omega
    exact Int.dvd_of_emod_eq_zero hr_zero
  · rintro ⟨c, rfl⟩
    rw [zpow_mul, zpow_natCast, hpowm, one_zpow]

private theorem coeff_sub_rescale {F : Type*} [Field F] (u : Fˣ) (g₀ : F⸨X⸩) (s : ℤ) :
    (g₀ - TauCeti.LaurentSeries.rescale u g₀).coeff s =
      (1 - ((u ^ s : Fˣ) : F)) * g₀.coeff s := by
  rw [HahnSeries.coeff_sub, TauCeti.LaurentSeries.coeff_rescale]
  ring

private theorem exists_min_not_dvd_coeff {F : Type*} [Field F] {g₀ : F⸨X⸩} {e : ℕ}
    (hex : ∃ s : ℤ, g₀.coeff s ≠ 0 ∧ ¬ ((e : ℤ) ∣ s)) :
    ∃ q : ℤ, g₀.coeff q ≠ 0 ∧ ¬ ((e : ℤ) ∣ q) ∧
      ∀ s : ℤ, s < q → g₀.coeff s ≠ 0 → (e : ℤ) ∣ s := by
  classical
  set S : Set ℤ := {s | g₀.coeff s ≠ 0 ∧ ¬ ((e : ℤ) ∣ s)}
  have hS_ne : S.Nonempty := hex
  have hS_sub : S ⊆ g₀.support := fun s hs ↦ hs.1
  have hwf : S.IsWF := g₀.isPWO_support.isWF.mono hS_sub
  refine ⟨hwf.min hS_ne, (hwf.min_mem hS_ne).1, (hwf.min_mem hS_ne).2, fun s hs hc ↦ ?_⟩
  by_contra hndvd
  exact (hwf.min_le hS_ne (show s ∈ S from ⟨hc, hndvd⟩)).not_gt hs

/-- Strong descent through the characteristic exponents of `g₀`, stopping at the last divisor
`d ≥ 2` whose next characteristic exponent `q_h` is coprime to `d`. -/
private theorem exists_last_char_exponent {F : Type*} [Field F] {m n : ℕ}
    (hm : 2 ≤ m)
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (ζu : Fˣ) (hζu : (ζu : F) = ζ)
    {g₀ : F⸨X⸩} (hg₀_ne : g₀ ≠ 0) (hg₀_ord : g₀.order = -(n : ℤ))
    (hinj : Function.Injective (fun k : Fin m ↦ TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) g₀))
    (he₁ : 2 ≤ Nat.gcd m n) :
    ∃ (d : ℕ) (q_h : ℤ),
      2 ≤ d ∧ d ∣ m ∧ d ≤ Nat.gcd m n ∧
      g₀.coeff q_h ≠ 0 ∧ ¬ ((d : ℤ) ∣ q_h) ∧ Nat.gcd d q_h.natAbs = 1 ∧
      (∀ s : ℤ, s < q_h → g₀.coeff s ≠ 0 → (d : ℤ) ∣ s) ∧
      (∀ k : Fin m, ¬ ((m / d) ∣ (k : ℕ)) →
        ∃ s : ℤ, s < q_h ∧ g₀.coeff s ≠ 0 ∧ ¬ ((m : ℤ) ∣ (k : ℤ) * s)) := by
  have hmpos : 0 < m := by omega
  -- Helper: any `e ∣ m` with `2 ≤ e` cannot divide every exponent in `g₀.support`.
  have hex_not_dvd : ∀ e : ℕ, 2 ≤ e → e ∣ m → ∃ s : ℤ, g₀.coeff s ≠ 0 ∧ ¬ ((e : ℤ) ∣ s) := by
    intro e he hedvd
    by_contra hall
    push Not at hall
    have hlt : m / e < m := Nat.div_lt_self hmpos (by omega)
    have hpos : 0 < m / e := Nat.div_pos (Nat.le_of_dvd hmpos hedvd) (by omega)
    let k0 : Fin m := ⟨0, hmpos⟩
    let k1 : Fin m := ⟨m / e, hlt⟩
    have hres_eq : TauCeti.LaurentSeries.rescale (ζu ^ (k1 : ℕ)) g₀ =
        TauCeti.LaurentSeries.rescale (ζu ^ (k0 : ℕ)) g₀ := by
      ext s
      rw [TauCeti.LaurentSeries.coeff_rescale, TauCeti.LaurentSeries.coeff_rescale]
      by_cases hc : g₀.coeff s = 0
      · simp [hc]
      · have hds : (e : ℤ) ∣ s := hall s hc
        have hms : (m : ℤ) ∣ ((m / e : ℕ) : ℤ) * s := by
          obtain ⟨t, rfl⟩ := hds
          have hmul : (m / e) * e = m := Nat.div_mul_cancel hedvd
          refine ⟨t, ?_⟩
          have hmulZ : ((m / e : ℕ) : ℤ) * (e : ℤ) = (m : ℤ) := by exact_mod_cast hmul
          rw [← mul_assoc, hmulZ]
        have h1 : (ζu ^ (k1 : ℕ)) ^ s = 1 := by
          rw [← zpow_natCast, ← zpow_mul, zpow_eq_one_iff_dvd hmpos hζ ζu hζu]
          simpa [k1] using hms
        have h0 : (ζu ^ (k0 : ℕ)) ^ s = 1 := by simp [k0]
        rw [h1, h0]
    have hk_eq := hinj hres_eq
    have hval := congrArg Fin.val hk_eq
    simp only [k0, k1] at hval
    omega
  -- Strong induction on `e` satisfying our loop invariant.
  suffices hstep : ∀ e : ℕ,
      2 ≤ e → e ∣ m → e ≤ Nat.gcd m n →
      ∀ q_e : ℤ,
        g₀.coeff q_e ≠ 0 → ¬ ((e : ℤ) ∣ q_e) →
        (∀ s : ℤ, s < q_e → g₀.coeff s ≠ 0 → (e : ℤ) ∣ s) →
        (∀ k : Fin m, ¬ ((m / e) ∣ (k : ℕ)) →
          ∃ s : ℤ, s < q_e ∧ g₀.coeff s ≠ 0 ∧ ¬ ((m : ℤ) ∣ (k : ℤ) * s)) →
      ∃ (d : ℕ) (q_h : ℤ),
        2 ≤ d ∧ d ∣ m ∧ d ≤ Nat.gcd m n ∧
        g₀.coeff q_h ≠ 0 ∧ ¬ ((d : ℤ) ∣ q_h) ∧ Nat.gcd d q_h.natAbs = 1 ∧
        (∀ s : ℤ, s < q_h → g₀.coeff s ≠ 0 → (d : ℤ) ∣ s) ∧
        (∀ k : Fin m, ¬ ((m / d) ∣ (k : ℕ)) →
          ∃ s : ℤ, s < q_h ∧ g₀.coeff s ≠ 0 ∧ ¬ ((m : ℤ) ∣ (k : ℤ) * s)) by
    set e₁ := Nat.gcd m n
    have he₁_dvd : e₁ ∣ m := Nat.gcd_dvd_left m n
    obtain ⟨q₁, hq₁c, hq₁nd, hq₁min⟩ := exists_min_not_dvd_coeff (hex_not_dvd e₁ he₁ he₁_dvd)
    refine hstep e₁ he₁ he₁_dvd le_rfl q₁ hq₁c hq₁nd hq₁min ?_
    intro k hknd
    refine ⟨-(n : ℤ), ?_, ?_, ?_⟩
    · have hle : -(n : ℤ) ≤ q₁ := by
        rw [← hg₀_ord]
        exact HahnSeries.order_le_of_coeff_ne_zero hq₁c
      refine lt_of_le_of_ne hle fun heq ↦ hq₁nd ?_
      rw [← heq]
      exact dvd_neg.mpr (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right m n))
    · rw [← hg₀_ord]
      exact HahnSeries.coeff_order_eq_zero.not.mpr hg₀_ne
    · intro hdvd
      apply hknd
      have hmdvd : m ∣ (k : ℕ) * n := by
        have h1 : (m : ℤ) ∣ ((k : ℕ) * n : ℕ) := by
          have h2 : (m : ℤ) ∣ -((k : ℤ) * -(n : ℤ)) := dvd_neg.mpr hdvd
          simpa [Int.natCast_mul] using h2
        exact Int.ofNat_dvd.mp h1
      have hcop : Nat.Coprime (m / e₁) (n / e₁) := Nat.coprime_div_gcd_div_gcd (by omega)
      have hmul1 : e₁ * (m / e₁) = m := Nat.mul_div_cancel' he₁_dvd
      have hmul2 : e₁ * (n / e₁) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
      have hdiv2 : m / e₁ ∣ (k : ℕ) * (n / e₁) := by
        obtain ⟨t, ht⟩ := hmdvd
        refine ⟨t, ?_⟩
        have he₁_pos : 0 < e₁ := by omega
        have h3 : e₁ * ((k : ℕ) * (n / e₁)) = e₁ * ((m / e₁) * t) := by
          calc e₁ * ((k : ℕ) * (n / e₁)) = (k : ℕ) * (e₁ * (n / e₁)) := by ring
            _ = (k : ℕ) * n := by rw [hmul2]
            _ = m * t := ht
            _ = (e₁ * (m / e₁)) * t := congrArg (· * t) hmul1.symm
            _ = e₁ * ((m / e₁) * t) := by ring
        exact Nat.eq_of_mul_eq_mul_left he₁_pos h3
      exact hcop.dvd_of_dvd_mul_right hdiv2
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro he hedvd hele q_e hqc hqnd hqmin hkinv
    set e' := Nat.gcd e q_e.natAbs
    by_cases he'1 : e' = 1
    · exact ⟨e, q_e, he, hedvd, hele, hqc, hqnd, he'1, hqmin, hkinv⟩
    · have he'_dvd_e : e' ∣ e := Nat.gcd_dvd_left e q_e.natAbs
      have he'_dvd_q : e' ∣ q_e.natAbs := Nat.gcd_dvd_right e q_e.natAbs
      have he'_pos : 0 < e' := Nat.gcd_pos_of_pos_left _ (by omega)
      have he'_ge2 : 2 ≤ e' := by omega
      have he'_lt : e' < e := by
        refine lt_of_le_of_ne (Nat.le_of_dvd (by omega) he'_dvd_e) fun heq ↦ hqnd ?_
        rw [← heq]
        exact Int.ofNat_dvd_left.mpr he'_dvd_q
      have he'_dvd_m : e' ∣ m := dvd_trans he'_dvd_e hedvd
      obtain ⟨q', hq'c, hq'nd, hq'min⟩ :=
        exists_min_not_dvd_coeff (hex_not_dvd e' he'_ge2 he'_dvd_m)
      have hqe_lt_q' : q_e < q' := by
        by_contra hnot
        push Not at hnot
        rcases lt_or_eq_of_le hnot with hlt | heq
        · exact hq'nd (dvd_trans (Int.ofNat_dvd.mpr he'_dvd_e) (hqmin q' hlt hq'c))
        · exact hq'nd (heq ▸ Int.ofNat_dvd_left.mpr he'_dvd_q)
      refine ih e' he'_lt he'_ge2 he'_dvd_m (le_trans (le_of_lt he'_lt) hele)
        q' hq'c hq'nd hq'min ?_
      intro k hknd'
      by_cases hknd : ¬ ((m / e) ∣ (k : ℕ))
      · obtain ⟨s, hs_lt, hsc, hsnd⟩ := hkinv k hknd
        exact ⟨s, lt_trans hs_lt hqe_lt_q', hsc, hsnd⟩
      · push Not at hknd
        obtain ⟨t, ht⟩ := hknd
        refine ⟨q_e, hqe_lt_q', hqc, fun hmdvd ↦ hknd' ?_⟩
        have hme_pos : 0 < m / e := Nat.div_pos (Nat.le_of_dvd hmpos hedvd) (by omega)
        have hmul_me : (m / e) * e = m := Nat.div_mul_cancel hedvd
        have hmul_ee' : e' * (e / e') = e := Nat.mul_div_cancel' he'_dvd_e
        have hmul_me' : m / e' = (m / e) * (e / e') := by
          apply Nat.eq_of_mul_eq_mul_right he'_pos
          calc (m / e') * e' = m := Nat.div_mul_cancel he'_dvd_m
            _ = (m / e) * e := hmul_me.symm
            _ = (m / e) * (e' * (e / e')) := by rw [hmul_ee']
            _ = (m / e) * (e / e') * e' := by ring
        have hedvd_tq : (e : ℤ) ∣ (t : ℤ) * q_e := by
          obtain ⟨u, hu⟩ := hmdvd
          refine ⟨u, ?_⟩
          have h1 : ((m / e : ℕ) : ℤ) * ((t : ℤ) * q_e) =
              ((m / e : ℕ) : ℤ) * ((e : ℤ) * u) := by
            have hkt : ((k : ℕ) : ℤ) = ((m / e : ℕ) : ℤ) * (t : ℤ) := by exact_mod_cast ht
            have hmeZ : ((m / e : ℕ) : ℤ) * (e : ℤ) = (m : ℤ) := by exact_mod_cast hmul_me
            calc ((m / e : ℕ) : ℤ) * ((t : ℤ) * q_e) = ((k : ℕ) : ℤ) * q_e := by rw [hkt]; ring
              _ = (m : ℤ) * u := hu
              _ = (((m / e : ℕ) : ℤ) * (e : ℤ)) * u := congrArg (· * u) hmeZ.symm
              _ = ((m / e : ℕ) : ℤ) * ((e : ℤ) * u) := by ring
          exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hme_pos)) h1
        have hedvd_nat : e ∣ t * q_e.natAbs := by
          have h1 : (e : ℤ) ∣ ((t * q_e.natAbs : ℕ) : ℤ) := by
            rcases Int.natAbs_eq q_e with hpos | hneg
            · have : ((t * q_e.natAbs : ℕ) : ℤ) = (t : ℤ) * q_e := by
                rw [Nat.cast_mul, ← hpos]
              rw [this]; exact hedvd_tq
            · have : ((t * q_e.natAbs : ℕ) : ℤ) = -((t : ℤ) * q_e) := by
                rw [Nat.cast_mul]
                calc (t : ℤ) * (q_e.natAbs : ℤ) = -((t : ℤ) * -(q_e.natAbs : ℤ)) := by ring
                  _ = -((t : ℤ) * q_e) := by rw [← hneg]
              rw [this]; exact dvd_neg.mpr hedvd_tq
          exact Int.ofNat_dvd.mp h1
        have hcop : Nat.Coprime (e / e') (q_e.natAbs / e') :=
          Nat.coprime_div_gcd_div_gcd he'_pos
        have hmul_qe' : e' * (q_e.natAbs / e') = q_e.natAbs := Nat.mul_div_cancel' he'_dvd_q
        have hdiv_t : e / e' ∣ t * (q_e.natAbs / e') := by
          obtain ⟨u, hu⟩ := hedvd_nat
          refine ⟨u, ?_⟩
          have h2 : e' * (t * (q_e.natAbs / e')) = e' * ((e / e') * u) := by
            calc e' * (t * (q_e.natAbs / e')) = t * (e' * (q_e.natAbs / e')) := by ring
              _ = t * q_e.natAbs := by rw [hmul_qe']
              _ = e * u := hu
              _ = (e' * (e / e')) * u := congrArg (· * u) hmul_ee'.symm
              _ = e' * ((e / e') * u) := by ring
          exact Nat.eq_of_mul_eq_mul_left he'_pos h2
        obtain ⟨v, hv⟩ := hcop.dvd_of_dvd_mul_right hdiv_t
        exact ⟨v, by rw [ht, hv, hmul_me']; ring⟩

private theorem fin_val_dvd_card {m a b : ℕ} (hab : a * b = m) (ha : 0 < a) :
    (Finset.univ.filter (fun k : Fin m ↦ a ∣ (k : ℕ))).card = b := by
  let f : Fin b ↪ Fin m :=
    ⟨fun r ↦ ⟨a * (r : ℕ), by
        have hlt : a * (r : ℕ) < a * b := Nat.mul_lt_mul_of_pos_left r.isLt ha
        omega⟩,
      fun r₁ r₂ h ↦ Fin.ext (Nat.eq_of_mul_eq_mul_left ha (congrArg Fin.val h))⟩
  have hmap : Finset.univ.map f = Finset.univ.filter (fun k : Fin m ↦ a ∣ (k : ℕ)) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, f]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r, rfl⟩
    · rintro ⟨r, hr⟩
      have hrb : r < b := by
        have hk : a * r < a * b := by rw [← hr, hab]; exact k.isLt
        exact Nat.lt_of_mul_lt_mul_left hk
      exact ⟨⟨r, hrb⟩, Fin.ext hr.symm⟩
  rw [← hmap, Finset.card_map, Finset.card_fin]

private theorem exp_sum_eq_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    WithZero.exp (∑ i ∈ s, f i) = ∏ i ∈ s, WithZero.exp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, WithZero.exp_add, ih]

private theorem coeff_finset_sum {F ι : Type*} [Field F] (S : Finset ι) (h : ι → F⸨X⸩) (s : ℤ) :
    (∑ r ∈ S, h r).coeff s = ∑ r ∈ S, (h r).coeff s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, HahnSeries.coeff_add, ih]

private theorem cluster_approxRoot_val {F : Type*} [Field F] [CharZero F]
    {m d q : ℕ} (hmpos : 0 < m) (hd2 : 2 ≤ d) (hq2 : 2 ≤ q) (hdq : d * q = m)
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (ζu : Fˣ) (hζu_val : (ζu : F) = ζ)
    {g₀ : F⸨X⸩} {q_h : ℤ}
    (hq_coeff : g₀.coeff q_h ≠ 0) (hq_ndvd : ¬ ((d : ℤ) ∣ q_h))
    (hq_min : ∀ s < q_h, g₀.coeff s ≠ 0 → (d : ℤ) ∣ s)
    (hkinv : ∀ k : Fin m, ¬ (q ∣ (k : ℕ)) →
      ∃ s < q_h, g₀.coeff s ≠ 0 ∧ ¬ ((m : ℤ) ∣ (k : ℤ) * s))
    (hval_ge_exp_neg_qh : ∀ k : Fin m, k ≠ ⟨0, hmpos⟩ →
      WithZero.exp (-q_h) ≤ Valued.v (g₀ - TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) g₀))
    {Φ G : (F[X])[X]} (evX : F[X] →+* F⸨X⸩)
    (hfac : Φ.map evX = ∏ k : Fin m, (X - C (TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) g₀)))
    (hGm : G.Monic) (hGd : G.natDegree = q)
    (hGapx : (Φ - G ^ d).degree < ((d - 1) * q : ℕ)) :
    Valued.v ((G.map evX).eval g₀) ^ d =
      WithZero.exp (-q_h) *
        ∏ k ∈ Finset.univ.erase (⟨0, hmpos⟩ : Fin m),
          Valued.v (g₀ - TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) g₀) := by
  classical
  have hd_pos : 0 < d := by omega
  have hq_pos : 0 < q := by omega
  have hCharZeroL : CharZero F⸨X⸩ :=
    charZero_of_injective_algebraMap (algebraMap F F⸨X⸩).injective
  let g_arr : Fin q → Fin d → F⸨X⸩ := fun i r ↦
    TauCeti.LaurentSeries.rescale (ζu ^ ((i : ℕ) + q * (r : ℕ))) g₀
  let α : Fin q → F⸨X⸩ := fun i ↦ (d : F⸨X⸩)⁻¹ * ∑ r : Fin d, g_arr i r
  have hdF_ne : (d : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdL_ne : (d : F⸨X⸩) ≠ 0 := by
    rw [← map_natCast (algebraMap F F⸨X⸩)]
    exact (map_ne_zero_iff _ (algebraMap F F⸨X⸩).injective).mpr hdF_ne
  have hqdZ : (q : ℤ) * (d : ℤ) = (m : ℤ) := by
    have : q * d = m := by rw [mul_comm]; exact hdq
    exact_mod_cast this
  have hα_coeff : ∀ (i : Fin q) (s : ℤ),
      (α i).coeff s =
        if (d : ℤ) ∣ s then
          (TauCeti.LaurentSeries.rescale (ζu ^ (i : ℕ)) g₀).coeff s
        else 0 := by
    intro i s
    have hinv : (d : F⸨X⸩)⁻¹ = algebraMap F F⸨X⸩ (d : F)⁻¹ := by
      rw [map_inv₀, map_natCast]
    have hcoeff_mul : ∀ t : F⸨X⸩, ((d : F⸨X⸩)⁻¹ * t).coeff s = (d : F)⁻¹ * t.coeff s := by
      intro t
      rw [hinv, TauCeti.laurentSeries_algebraMap_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    rw [show α i = (d : F⸨X⸩)⁻¹ * ∑ r : Fin d, g_arr i r from rfl, hcoeff_mul, coeff_finset_sum]
    set w : F := (((ζu ^ q) ^ s : Fˣ) : F)
    have hterm : ∀ r : Fin d, (g_arr i r).coeff s =
        (TauCeti.LaurentSeries.rescale (ζu ^ (i : ℕ)) g₀).coeff s * w ^ (r : ℕ) := by
      intro r
      simp only [g_arr, TauCeti.LaurentSeries.coeff_rescale]
      have hpow : (((ζu ^ ((i : ℕ) + q * (r : ℕ))) ^ s : Fˣ) : F) =
          (((ζu ^ (i : ℕ)) ^ s : Fˣ) : F) * w ^ (r : ℕ) := by
        have h1 : (ζu ^ ((i : ℕ) + q * (r : ℕ))) ^ s =
            (ζu ^ (i : ℕ)) ^ s * ((ζu ^ q) ^ s) ^ (r : ℕ) := by
          rw [pow_add, mul_zpow, pow_mul]
          congr 1
          rw [← zpow_natCast, ← zpow_mul, mul_comm ((r : ℕ) : ℤ) s, zpow_mul, zpow_natCast]
        have h2 := congrArg (fun u : Fˣ ↦ (u : F)) h1
        simpa [w] using h2
      rw [hpow]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hwd : w ^ d = 1 := by
      have h1 : ((ζu ^ q) ^ s) ^ d = 1 := by
        rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul,
          zpow_eq_one_iff_dvd hmpos hζ ζu hζu_val]
        refine ⟨s, ?_⟩
        calc (q : ℤ) * (s * (d : ℤ)) = (q : ℤ) * (d : ℤ) * s := by ring
          _ = (m : ℤ) * s := by rw [hqdZ]
      have h2 := congrArg (fun u : Fˣ ↦ (u : F)) h1
      simpa [w] using h2
    have hw_eq1 : w = 1 ↔ (d : ℤ) ∣ s := by
      constructor
      · intro hw1
        have hu1 : (ζu ^ q) ^ s = 1 := by ext; exact hw1
        rw [← zpow_natCast, ← zpow_mul, zpow_eq_one_iff_dvd hmpos hζ ζu hζu_val] at hu1
        obtain ⟨u, hu⟩ := hu1
        refine ⟨u, ?_⟩
        have hmul : (q : ℤ) * s = (q : ℤ) * ((d : ℤ) * u) := by
          calc (q : ℤ) * s = (m : ℤ) * u := hu
            _ = (q : ℤ) * ((d : ℤ) * u) := by rw [← hqdZ]; ring
        exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq_pos)) hmul
      · rintro ⟨u, rfl⟩
        have hu1 : (ζu ^ q) ^ ((d : ℤ) * u) = 1 := by
          rw [← zpow_natCast, ← zpow_mul, zpow_eq_one_iff_dvd hmpos hζ ζu hζu_val]
          refine ⟨u, ?_⟩
          calc (q : ℤ) * ((d : ℤ) * u) = (q : ℤ) * (d : ℤ) * u := by ring
            _ = (m : ℤ) * u := by rw [hqdZ]
        have h2 := congrArg (fun u : Fˣ ↦ (u : F)) hu1
        simpa [w] using h2
    split_ifs with hds
    · have hw1 : w = 1 := hw_eq1.mpr hds
      simp [hw1, inv_mul_cancel_left₀ hdF_ne, mul_comm]
    · have hwne : w ≠ 1 := fun h ↦ hds (hw_eq1.mp h)
      have hgeom : ∑ r : Fin d, w ^ (r : ℕ) = 0 := by
        have h1 : (w - 1) * ∑ r : Fin d, w ^ (r : ℕ) = w ^ d - 1 := by
          rw [Fin.sum_univ_eq_sum_range (fun r ↦ w ^ r)]
          exact mul_comm (w - 1) _ ▸ geom_sum_mul w d
        rw [hwd, sub_self] at h1
        exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hwne)
      rw [hgeom, mul_zero, mul_zero]
  set ε : ℤᵐ⁰ := WithZero.exp (-q_h)
  set δ : ℤᵐ⁰ := WithZero.exp (-(q_h - 1))
  have hε0 : 0 < ε := WithZero.exp_pos
  have hεδ : ε < δ := WithZero.exp_lt_exp.mpr (by omega)
  have hg_sub_α_val : ∀ (i : Fin q) (r : Fin d), Valued.v (g_arr i r - α i) = ε := by
    intro i r
    have hlt0 : ∀ s < q_h, (g_arr i r - α i).coeff s = 0 := by
      intro s hs
      rw [HahnSeries.coeff_sub, hα_coeff]
      by_cases hc : g₀.coeff s = 0
      · simp only [g_arr, TauCeti.LaurentSeries.coeff_rescale, hc, mul_zero, ite_self, sub_self]
      · have hds : (d : ℤ) ∣ s := hq_min s hs hc
        simp only [hds, ↓reduceIte, g_arr, TauCeti.LaurentSeries.coeff_rescale]
        have hqr1 : (ζu ^ (q * (r : ℕ))) ^ s = 1 := by
          rw [← zpow_natCast, ← zpow_mul, zpow_eq_one_iff_dvd hmpos hζ ζu hζu_val]
          obtain ⟨u, rfl⟩ := hds
          refine ⟨(r : ℤ) * u, ?_⟩
          push_cast
          calc (q : ℤ) * (r : ℤ) * ((d : ℤ) * u) = (q : ℤ) * (d : ℤ) * ((r : ℤ) * u) := by ring
            _ = (m : ℤ) * ((r : ℤ) * u) := by rw [hqdZ]
        have hpow : (ζu ^ ((i : ℕ) + q * (r : ℕ))) ^ s = (ζu ^ (i : ℕ)) ^ s := by
          rw [pow_add, mul_zpow, hqr1, mul_one]
        rw [hpow, sub_self]
    have hcqh : (g_arr i r - α i).coeff q_h ≠ 0 := by
      rw [HahnSeries.coeff_sub, hα_coeff]
      simp only [hq_ndvd, ↓reduceIte, sub_zero, g_arr, TauCeti.LaurentSeries.coeff_rescale]
      exact mul_ne_zero (Units.ne_zero _) hq_coeff
    have hne : g_arr i r - α i ≠ 0 := fun h0 ↦ hcqh (by simp [h0])
    have hord : (g_arr i r - α i).order = q_h := by
      refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hcqh) ?_
      refine le_of_not_gt fun hlt ↦ ?_
      exact HahnSeries.coeff_order_eq_zero.not.mpr hne (hlt0 _ hlt)
    rw [TauCeti.LaurentSeries.valuation_eq_exp_neg_order hne, hord]
  have hg_dist : ∀ i r, Valued.v (g_arr i r - α i) ≤ ε := fun i r ↦ (hg_sub_α_val i r).le
  have hg_sum : ∀ i, ∑ r : Fin d, (g_arr i r - α i) = 0 := by
    intro i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    simp only [α]
    rw [← mul_assoc, mul_inv_cancel₀ hdL_ne, one_mul, sub_self]
  have hα_dist : ∀ i j : Fin q, i ≠ j → δ ≤ Valued.v (α i - α j) := by
    intro i j hij
    have hne_val : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    set k_nat : ℕ := if (j : ℕ) ≤ (i : ℕ) then (i : ℕ) - (j : ℕ) else (j : ℕ) - (i : ℕ)
    have hk_pos : 0 < k_nat := by
      by_cases hji : (j : ℕ) ≤ (i : ℕ) <;> simp only [k_nat, hji, ↓reduceIte] <;> omega
    have hk_lt_q : k_nat < q := by
      have hi := i.isLt; have hj := j.isLt
      by_cases hji : (j : ℕ) ≤ (i : ℕ) <;> simp only [k_nat, hji, ↓reduceIte] <;> omega
    have hk_lt_m : k_nat < m := lt_of_lt_of_le hk_lt_q (by nlinarith)
    have hk_ndvd_q : ¬ (q ∣ k_nat) := fun h ↦
      absurd (Nat.eq_zero_of_dvd_of_lt h hk_lt_q) (by omega)
    obtain ⟨s, hs_lt, hsc, hsnd⟩ := hkinv ⟨k_nat, hk_lt_m⟩ hk_ndvd_q
    have hds : (d : ℤ) ∣ s := hq_min s hs_lt hsc
    have hcs : (α i - α j).coeff s ≠ 0 := by
      rw [HahnSeries.coeff_sub, hα_coeff, hα_coeff]
      simp only [hds, ↓reduceIte, TauCeti.LaurentSeries.coeff_rescale]
      rw [← sub_mul]
      refine mul_ne_zero (fun h0 ↦ ?_) hsc
      have heq_u : (ζu ^ (i : ℕ)) ^ s = (ζu ^ (j : ℕ)) ^ s := by
        ext; exact sub_eq_zero.mp h0
      have hu1 : (ζu ^ k_nat) ^ s = 1 := by
        by_cases hji : (j : ℕ) ≤ (i : ℕ)
        · have hk_eq : k_nat = (i : ℕ) - (j : ℕ) := by simp only [k_nat, hji, ↓reduceIte]
          rw [hk_eq]
          have hpow : ζu ^ (i : ℕ) = ζu ^ ((i : ℕ) - (j : ℕ)) * ζu ^ (j : ℕ) := by
            rw [← pow_add, Nat.sub_add_cancel hji]
          rw [hpow, mul_zpow] at heq_u
          exact mul_right_cancel (heq_u.trans (one_mul _).symm)
        · have hk_eq : k_nat = (j : ℕ) - (i : ℕ) := by simp only [k_nat, hji, ↓reduceIte]
          rw [hk_eq]
          have hpow : ζu ^ (j : ℕ) = ζu ^ ((j : ℕ) - (i : ℕ)) * ζu ^ (i : ℕ) := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [hpow, mul_zpow] at heq_u
          exact mul_right_cancel (heq_u.symm.trans (one_mul _).symm)
      rw [← zpow_natCast, ← zpow_mul, zpow_eq_one_iff_dvd hmpos hζ ζu hζu_val] at hu1
      exact hsnd hu1
    have hne : α i - α j ≠ 0 := fun h0 ↦ hcs (by simp [h0])
    have hord_le : (α i - α j).order ≤ q_h - 1 :=
      le_trans (HahnSeries.order_le_of_coeff_ne_zero hcs) (by omega)
    rw [TauCeti.LaurentSeries.valuation_eq_exp_neg_order hne, WithZero.exp_le_exp]
    omega
  have hα_res : ∀ i : Fin q,
      α i = TauCeti.LaurentSeries.rescale (ζu ^ (i : ℕ)) (α ⟨0, hq_pos⟩) := by
    intro i
    ext s
    simp only [TauCeti.LaurentSeries.coeff_rescale, hα_coeff]
    split_ifs <;> simp
  have hα_per : TauCeti.LaurentSeries.rescale (ζu ^ q) (α ⟨0, hq_pos⟩) = α ⟨0, hq_pos⟩ := by
    ext s
    rw [TauCeti.LaurentSeries.coeff_rescale, hα_coeff]
    split_ifs with hds
    · have hu1 : (ζu ^ q) ^ s = 1 := by
        rw [← zpow_natCast, ← zpow_mul, zpow_eq_one_iff_dvd hmpos hζ ζu hζu_val]
        obtain ⟨u, rfl⟩ := hds
        refine ⟨u, ?_⟩
        calc (q : ℤ) * ((d : ℤ) * u) = (q : ℤ) * (d : ℤ) * u := by ring
          _ = (m : ℤ) * u := by rw [hqdZ]
      simp [hu1]
    · simp
  have hα_zpow : ∀ t : ℤ,
      TauCeti.LaurentSeries.rescale (ζu ^ t) (α ⟨0, hq_pos⟩) =
        α ⟨(t % (q : ℤ)).toNat, by
          have hlt := Int.emod_lt_of_pos t (Nat.cast_pos.mpr hq_pos)
          have hnn := Int.emod_nonneg t (ne_of_gt (Nat.cast_pos.mpr hq_pos))
          omega⟩ := by
    intro t
    have hdiv : t = (q : ℤ) * (t / (q : ℤ)) + t % (q : ℤ) := by
      have := Int.emod_add_mul_ediv t (q : ℤ)
      linarith
    set r := (t % (q : ℤ)).toNat
    have hr : (r : ℤ) = t % (q : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg t (ne_of_gt (Nat.cast_pos.mpr hq_pos)))
    have hper_zpow : ∀ c : ℤ,
        TauCeti.LaurentSeries.rescale ((ζu ^ q) ^ c) (α ⟨0, hq_pos⟩) = α ⟨0, hq_pos⟩ := by
      intro c
      induction c using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [zpow_add_one, MonoidHom.map_mul TauCeti.LaurentSeries.rescale, AlgEquiv.mul_apply,
          hα_per, ih]
      | pred k ih =>
        rw [zpow_sub_one, MonoidHom.map_mul TauCeti.LaurentSeries.rescale, AlgEquiv.mul_apply]
        have hinv : TauCeti.LaurentSeries.rescale (ζu ^ q)⁻¹ (α ⟨0, hq_pos⟩) = α ⟨0, hq_pos⟩ := by
          have h1 := congrArg (TauCeti.LaurentSeries.rescale (ζu ^ q)⁻¹) hα_per
          rw [← AlgEquiv.mul_apply, ← MonoidHom.map_mul TauCeti.LaurentSeries.rescale,
            inv_mul_cancel, map_one, AlgEquiv.one_apply] at h1
          exact h1.symm
        rw [hinv, ih]
    rw [hα_res ⟨r, by
      have hlt := Int.emod_lt_of_pos t (Nat.cast_pos.mpr hq_pos)
      have hnn := Int.emod_nonneg t (ne_of_gt (Nat.cast_pos.mpr hq_pos))
      omega⟩]
    have hpow : ζu ^ t = ζu ^ r * (ζu ^ q) ^ (t / (q : ℤ)) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add, hr, add_comm, ← hdiv]
    rw [hpow, MonoidHom.map_mul TauCeti.LaurentSeries.rescale, AlgEquiv.mul_apply, hper_zpow]
  set σ₀ : ℤᵐ⁰ :=
    ∏ j ∈ Finset.univ.erase (⟨0, hq_pos⟩ : Fin q), Valued.v (α ⟨0, hq_pos⟩ - α j)
  have hσ₀ : ∀ i : Fin q, ∏ j ∈ Finset.univ.erase i, Valued.v (α i - α j) = σ₀ := by
    intro i
    let rot : Fin q → Fin q := fun j ↦
      ⟨((((j : ℤ) - (i : ℤ)) % (q : ℤ)).toNat), by
        have hlt := Int.emod_lt_of_pos ((j : ℤ) - (i : ℤ)) (Nat.cast_pos.mpr hq_pos)
        have hnn := Int.emod_nonneg ((j : ℤ) - (i : ℤ)) (ne_of_gt (Nat.cast_pos.mpr hq_pos))
        omega⟩
    have hrot_inj : Function.Injective rot := by
      intro j₁ j₂ heq
      have hval := congrArg Fin.val heq
      have hnn₁ := Int.emod_nonneg ((j₁ : ℤ) - (i : ℤ)) (ne_of_gt (Nat.cast_pos.mpr hq_pos))
      have hnn₂ := Int.emod_nonneg ((j₂ : ℤ) - (i : ℤ)) (ne_of_gt (Nat.cast_pos.mpr hq_pos))
      have hmod : ((j₁ : ℤ) - (i : ℤ)) % (q : ℤ) = ((j₂ : ℤ) - (i : ℤ)) % (q : ℤ) := by
        have h1 : (((((j₁ : ℤ) - (i : ℤ)) % (q : ℤ)).toNat : ℤ)) =
            (((((j₂ : ℤ) - (i : ℤ)) % (q : ℤ)).toNat : ℤ)) := congrArg Nat.cast hval
        rwa [Int.toNat_of_nonneg hnn₁, Int.toNat_of_nonneg hnn₂] at h1
      have hdvd : (q : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) := by
        have h1 := Int.emod_add_mul_ediv ((j₁ : ℤ) - (i : ℤ)) (q : ℤ)
        have h2 := Int.emod_add_mul_ediv ((j₂ : ℤ) - (i : ℤ)) (q : ℤ)
        refine ⟨((j₁ : ℤ) - (i : ℤ)) / (q : ℤ) - ((j₂ : ℤ) - (i : ℤ)) / (q : ℤ), ?_⟩
        linarith
      have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
      obtain ⟨c, hc⟩ := hdvd
      have hc0 : c = 0 := by nlinarith
      rw [hc0, mul_zero] at hc
      exact Fin.ext (by omega)
    have hrot_val : ∀ j : Fin q, Valued.v (α i - α j) = Valued.v (α ⟨0, hq_pos⟩ - α (rot j)) := by
      intro j
      have h1 : TauCeti.LaurentSeries.rescale (ζu ^ (i : ℕ))⁻¹ (α i - α j) =
          α ⟨0, hq_pos⟩ - α (rot j) := by
        rw [map_sub, hα_res i, hα_res j, ← AlgEquiv.mul_apply,
          ← MonoidHom.map_mul TauCeti.LaurentSeries.rescale, inv_mul_cancel,
          map_one, AlgEquiv.one_apply, ← AlgEquiv.mul_apply,
          ← MonoidHom.map_mul TauCeti.LaurentSeries.rescale]
        have hpow : (ζu ^ (i : ℕ))⁻¹ * ζu ^ (j : ℕ) = ζu ^ ((j : ℤ) - (i : ℤ)) := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, add_comm, sub_eq_add_neg]
        rw [hpow, hα_zpow]
      rw [← h1, TauCeti.LaurentSeries.valuation_rescale]
    refine Finset.prod_bij (fun j _ ↦ rot j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_erase] at hj ⊢
      refine ⟨fun h0 ↦ hj.1 (hrot_inj (h0.trans ?_)), Finset.mem_univ _⟩
      exact Fin.ext (by simp [rot])
    · intro j₁ _ j₂ _ h; exact hrot_inj h
    · intro k hk
      have hsurj : Function.Surjective rot := Finite.injective_iff_surjective.mp hrot_inj
      obtain ⟨j, rfl⟩ := hsurj k
      refine ⟨j, Finset.mem_erase.mpr ⟨fun hji ↦ ?_, Finset.mem_univ _⟩, rfl⟩
      subst hji
      exact (Finset.mem_erase.mp hk).1 (Fin.ext (by simp [rot]))
    · intro j _; exact hrot_val j
  let idxEquiv : Fin q × Fin d ≃ Fin m :=
    { toFun := fun p ↦ ⟨(p.1 : ℕ) + q * (p.2 : ℕ), by
        have h1 := p.1.isLt; have h2 := p.2.isLt; nlinarith [hdq]⟩
      invFun := fun k ↦ (⟨(k : ℕ) % q, Nat.mod_lt _ hq_pos⟩,
        ⟨(k : ℕ) / q, Nat.div_lt_of_lt_mul (by rw [mul_comm, hdq]; exact k.isLt)⟩)
      left_inv := fun ⟨i, r⟩ ↦ by
        ext
        · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
        · simp [Nat.add_mul_div_left _ _ hq_pos, Nat.div_eq_of_lt i.isLt]
      right_inv := fun k ↦ Fin.ext (by simp [Nat.mod_add_div]) }
  have hΦ_prod_eq : Φ.map evX = ∏ i : Fin q, ∏ r : Fin d, (X - C (g_arr i r)) := by
    rw [hfac, ← Fintype.prod_prod_type']
    exact (Fintype.prod_equiv idxEquiv _ _ fun ⟨i, r⟩ ↦ rfl).symm
  have hv_nat : ∀ k : ℕ, (Valued.v (k : F⸨X⸩) : ℤᵐ⁰) ≤ 1 := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · have hkF : (k : F) ≠ 0 := Nat.cast_ne_zero.mpr hk
      have hcast : (k : F⸨X⸩) = algebraMap F F⸨X⸩ (k : F) := by simp
      have hunit : IsUnit (PowerSeries.C (k : F)) :=
        PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa using isUnit_iff_ne_zero.mpr hkF)
      have hcoe : (k : F⸨X⸩) = ((PowerSeries.C (k : F) : F⟦X⟧) : F⸨X⸩) := by
        rw [hcast, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply]; rfl
      rw [hcoe, TauCeti.LaurentSeries.valuation_coe_of_isUnit hunit]
  have hv_pos : ∀ k : ℕ, k ≠ 0 → (Valued.v (k : F⸨X⸩) : ℤᵐ⁰) = 1 := by
    intro k hk
    have hkF : (k : F) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have hunit : IsUnit (PowerSeries.C (k : F)) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa using isUnit_iff_ne_zero.mpr hkF)
    have hcoe : (k : F⸨X⸩) = ((PowerSeries.C (k : F) : F⟦X⟧) : F⸨X⸩) := by
      rw [show (k : F⸨X⸩) = algebraMap F F⸨X⸩ (k : F) by simp,
        HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply]; rfl
    rw [hcoe, TauCeti.LaurentSeries.valuation_coe_of_isUnit hunit]
  have hGapx_map :
      (∏ i : Fin q, ∏ r : Fin d, (X - C (g_arr i r)) - (G.map evX) ^ d).degree <
        ((d - 1) * q : ℕ) := by
    rw [← hΦ_prod_eq, ← Polynomial.map_pow, ← Polynomial.map_sub]
    exact lt_of_le_of_lt Polynomial.degree_map_le hGapx
  have hbound := @approxRoot_eval_bound F⸨X⸩ _ hCharZeroL (Valued.v : Valuation F⸨X⸩ ℤᵐ⁰)
    hv_nat hv_pos d q hd2 hq2 g_arr α ε δ σ₀ hε0 hεδ hg_dist hg_sum hα_dist hσ₀
    (G.map evX) (hGm.map evX) (by rw [hGm.natDegree_map, hGd]) hGapx_map
  set Gstar : (F⸨X⸩)[X] := ∏ i : Fin q, (X - C (α i))
  have hg₀_eq : g_arr ⟨0, hq_pos⟩ ⟨0, hd_pos⟩ = g₀ := by simp [g_arr]
  have hGstar_val : Valued.v (Gstar.eval g₀) = σ₀ * ε := by
    rw [Polynomial.eval_prod, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ ⟨0, hq_pos⟩)]
    have h0 : Valued.v ((X - C (α ⟨0, hq_pos⟩)).eval g₀) = ε := by
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ← hg₀_eq]
      exact hg_sub_α_val ⟨0, hq_pos⟩ ⟨0, hd_pos⟩
    have hrest : ∏ i ∈ Finset.univ.erase (⟨0, hq_pos⟩ : Fin q),
        Valued.v ((X - C (α i)).eval g₀) = σ₀ := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi0 : (⟨0, hq_pos⟩ : Fin q) ≠ i := (Finset.mem_erase.mp hi).1.symm
      have hsplit : g₀ - α i = (α ⟨0, hq_pos⟩ - α i) + (g₀ - α ⟨0, hq_pos⟩) := by ring
      have hlt : Valued.v (g₀ - α ⟨0, hq_pos⟩) < Valued.v (α ⟨0, hq_pos⟩ - α i) := by
        have h1 : Valued.v (g₀ - α ⟨0, hq_pos⟩) = ε := by
          rw [← hg₀_eq]; exact hg_sub_α_val ⟨0, hq_pos⟩ ⟨0, hd_pos⟩
        rw [h1]
        exact lt_of_lt_of_le hεδ (hα_dist ⟨0, hq_pos⟩ i hi0)
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hsplit]
      exact Valuation.map_add_eq_of_lt_left (Valued.v : Valuation F⸨X⸩ ℤᵐ⁰) hlt
    rw [h0, hrest, mul_comm]
  have hG_eval_val : Valued.v ((G.map evX).eval g₀) = σ₀ * ε := by
    have hsplit : (G.map evX).eval g₀ =
        Gstar.eval g₀ + ((G.map evX).eval g₀ - Gstar.eval g₀) := by ring
    have hlt : Valued.v ((G.map evX).eval g₀ - Gstar.eval g₀) < Valued.v (Gstar.eval g₀) := by
      rw [hGstar_val]
      change Valued.v ((G.map evX).eval (g_arr ⟨0, hq_pos⟩ ⟨0, hd_pos⟩) -
        Gstar.eval (g_arr ⟨0, hq_pos⟩ ⟨0, hd_pos⟩)) < σ₀ * ε at hbound
      rwa [hg₀_eq] at hbound
    rw [hsplit, Valuation.map_add_eq_of_lt_left (Valued.v : Valuation F⸨X⸩ ℤᵐ⁰) hlt, hGstar_val]
  rw [hG_eval_val]
  symm
  have hprod_idx :
      ∏ k ∈ Finset.univ.erase (⟨0, hmpos⟩ : Fin m),
        Valued.v (g₀ - TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) g₀) =
      ∏ p ∈ Finset.univ.erase ((⟨0, hq_pos⟩ : Fin q), (⟨0, hd_pos⟩ : Fin d)),
        Valued.v (g₀ - g_arr p.1 p.2) := by
    refine (Finset.prod_bij (fun p _ ↦ idxEquiv p) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rw [Finset.mem_erase] at hp ⊢
      refine ⟨fun h0 ↦ hp.1 ?_, Finset.mem_univ _⟩
      exact idxEquiv.injective (h0.trans (Fin.ext (by simp [idxEquiv])))
    · intro p₁ _ p₂ _ h; exact idxEquiv.injective h
    · intro k hk
      refine ⟨idxEquiv.symm k, Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, Finset.mem_univ _⟩,
        idxEquiv.apply_symm_apply k⟩
      have h1 : k = idxEquiv (⟨0, hq_pos⟩, ⟨0, hd_pos⟩) := by
        rw [← idxEquiv.apply_symm_apply k, h0]
      exact (Finset.mem_erase.mp hk).1 (h1.trans (Fin.ext (by simp [idxEquiv])))
    · intro p _; rfl
  rw [hprod_idx]
  set S₀ : Finset (Fin q × Fin d) :=
    ({⟨0, hq_pos⟩} : Finset (Fin q)) ×ˢ (Finset.univ.erase ⟨0, hd_pos⟩)
  set S₁ : Finset (Fin q × Fin d) :=
    (Finset.univ.erase ⟨0, hq_pos⟩) ×ˢ (Finset.univ : Finset (Fin d))
  have hS_union : Finset.univ.erase ((⟨0, hq_pos⟩ : Fin q), (⟨0, hd_pos⟩ : Fin d)) = S₀ ∪ S₁ := by
    ext ⟨i, r⟩
    simp only [S₀, S₁, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_product, Finset.mem_singleton]
    by_cases hi : i = ⟨0, hq_pos⟩ <;> simp [hi]
  have hS_disj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro ⟨i, r⟩ h0 h1
    have hi0 := Finset.mem_singleton.mp (Finset.mem_product.mp h0).1
    exact (Finset.mem_erase.mp (Finset.mem_product.mp h1).1).1 hi0
  rw [hS_union, Finset.prod_union hS_disj]
  have hS₀_val : ∏ p ∈ S₀, Valued.v (g₀ - g_arr p.1 p.2) = ε ^ (d - 1) := by
    rw [Finset.prod_product, Finset.prod_singleton]
    have hterm : ∀ r ∈ Finset.univ.erase (⟨0, hd_pos⟩ : Fin d),
        Valued.v (g₀ - g_arr ⟨0, hq_pos⟩ r) = ε := by
      intro r hr
      have hr0 : r ≠ ⟨0, hd_pos⟩ := (Finset.mem_erase.mp hr).1
      have hlt_qr : q * (r : ℕ) < m := by nlinarith [r.isLt, hdq]
      set k : Fin m := ⟨q * (r : ℕ), hlt_qr⟩
      have hk0 : k ≠ ⟨0, hmpos⟩ := fun h ↦ hr0 (Fin.ext (by
        have hv := congrArg Fin.val h
        simp only [k] at hv
        exact (mul_eq_zero.mp hv).resolve_left (by omega)))
      have hge := hval_ge_exp_neg_qh k hk0
      have hle : Valued.v (g₀ - g_arr ⟨0, hq_pos⟩ r) ≤ ε := by
        have hsp : g₀ - g_arr ⟨0, hq_pos⟩ r =
            (g_arr ⟨0, hq_pos⟩ ⟨0, hd_pos⟩ - α ⟨0, hq_pos⟩) +
              (-(g_arr ⟨0, hq_pos⟩ r - α ⟨0, hq_pos⟩)) := by rw [hg₀_eq]; ring
        rw [hsp]
        refine le_trans (Valuation.map_add (Valued.v : Valuation F⸨X⸩ ℤᵐ⁰) _ _) ?_
        rw [Valuation.map_neg]
        exact max_le (hg_dist _ _) (hg_dist _ _)
      have heq_arr : g_arr ⟨0, hq_pos⟩ r = TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) g₀ := by
        simp [g_arr, k]
      exact le_antisymm hle (by rwa [heq_arr])
    rw [Finset.prod_congr rfl hterm, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hS₁_val : ∏ p ∈ S₁, Valued.v (g₀ - g_arr p.1 p.2) = σ₀ ^ d := by
    rw [Finset.prod_product]
    have hterm : ∀ i ∈ Finset.univ.erase (⟨0, hq_pos⟩ : Fin q), ∀ r : Fin d,
        Valued.v (g₀ - g_arr i r) = Valued.v (α ⟨0, hq_pos⟩ - α i) := by
      intro i hi r
      have hi0 : (⟨0, hq_pos⟩ : Fin q) ≠ i := (Finset.mem_erase.mp hi).1.symm
      have hsp : g₀ - g_arr i r =
          (α ⟨0, hq_pos⟩ - α i) +
            ((g_arr ⟨0, hq_pos⟩ ⟨0, hd_pos⟩ - α ⟨0, hq_pos⟩) + (-(g_arr i r - α i))) := by
        rw [hg₀_eq]; ring
      have hlt : Valued.v ((g_arr ⟨0, hq_pos⟩ ⟨0, hd_pos⟩ - α ⟨0, hq_pos⟩) +
          (-(g_arr i r - α i))) < Valued.v (α ⟨0, hq_pos⟩ - α i) := by
        have hle1 : Valued.v ((g_arr ⟨0, hq_pos⟩ ⟨0, hd_pos⟩ - α ⟨0, hq_pos⟩) +
            (-(g_arr i r - α i))) ≤ ε := by
          refine le_trans (Valuation.map_add (Valued.v : Valuation F⸨X⸩ ℤᵐ⁰) _ _) ?_
          rw [Valuation.map_neg]
          exact max_le (hg_dist _ _) (hg_dist _ _)
        exact lt_of_le_of_lt hle1 (lt_of_lt_of_le hεδ (hα_dist ⟨0, hq_pos⟩ i hi0))
      rw [hsp, Valuation.map_add_eq_of_lt_left (Valued.v : Valuation F⸨X⸩ ℤᵐ⁰) hlt]
    calc ∏ i ∈ Finset.univ.erase (⟨0, hq_pos⟩ : Fin q),
          ∏ r : Fin d, Valued.v (g₀ - g_arr i r)
        = ∏ i ∈ Finset.univ.erase (⟨0, hq_pos⟩ : Fin q),
          ∏ _r : Fin d, Valued.v (α ⟨0, hq_pos⟩ - α i) :=
            Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun r _ ↦ hterm i hi r
      _ = ∏ i ∈ Finset.univ.erase (⟨0, hq_pos⟩ : Fin q),
          (Valued.v (α ⟨0, hq_pos⟩ - α i)) ^ d := by
            simp [Finset.prod_const]
      _ = σ₀ ^ d := by rw [Finset.prod_pow]
  rw [hS₀_val, hS₁_val, mul_pow]
  have hpow_d : ε * ε ^ (d - 1) = ε ^ d := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [← mul_assoc, hpow_d, mul_comm]

/-- Core contradiction over an algebraically closed characteristic-zero field:
if `2 ≤ f.natDegree < g.natDegree` and `¬ f.natDegree ∣ g.natDegree`, then `f` and `g` cannot
generate `F[X]`. -/
private theorem not_adjoin_eq_top_of_lt_not_dvd {F : Type*} [Field F] [IsAlgClosed F]
    [CharZero F] {f g : F[X]} (hm : 2 ≤ f.natDegree) (hmn : f.natDegree < g.natDegree)
    (hndvd : ¬ f.natDegree ∣ g.natDegree) (hgen : Algebra.adjoin F ({f, g} : Set F[X]) = ⊤) :
    False := by
  classical
  set m := f.natDegree
  set n := g.natDegree
  have hmpos : 0 < m := by omega
  have hm0 : m ≠ 0 := by omega
  have hgpos : 0 < n := by omega
  obtain ⟨ι, hιf, hιord⟩ := exists_uniformizing_laurent_hom hmpos
  obtain ⟨ζ, hζ⟩ := (@IsSepClosed.hasEnoughRootsOfUnity F _ m ⟨Nat.cast_ne_zero.mpr hm0⟩ _).prim
  obtain ⟨Φ, hΦm, hΦd, hΦ0⟩ := exists_charPoly_rel f g hmpos
  set ζu : Fˣ := (hζ.isUnit hm0).unit
  have hζu_val : (ζu : F) = ζ := (hζ.isUnit hm0).unit_spec
  set evX : F[X] →+* F⸨X⸩ :=
    (Polynomial.aeval (R := F) (A := F⸨X⸩) (HahnSeries.single (-(m : ℤ)) (1 : F))).toRingHom
  obtain ⟨hfac, ⟨Qderiv, hQderiv⟩, hker, heval_transport, hinj_roots⟩ :=
    charPoly_factorization_and_deriv_dvd hmpos hgen hιf hιord hΦm hΦd hΦ0 hζ
  set g₀ : F⸨X⸩ := ι g
  have hgne : g ≠ 0 := fun h0 ↦ by simp [h0, n] at hgpos
  have hg₀_ne : g₀ ≠ 0 := (hιord g hgne).1
  have hg₀_ord : g₀.order = -(n : ℤ) := (hιord g hgne).2
  set Φderiv_val : F[X] := Polynomial.eval₂ (Polynomial.aeval f).toRingHom g Φ.derivative
  have hderiv_eval : ι Φderiv_val =
      ∏ k ∈ Finset.univ.erase (⟨0, hmpos⟩ : Fin m),
        (g₀ - TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) g₀) := by
    have htr := heval_transport ⟨0, hmpos⟩ Φ.derivative
    simp only [pow_zero, map_one, AlgEquiv.one_apply] at htr
    rw [← htr, ← Polynomial.derivative_map, hfac]
    have hdp := Polynomial.derivative_prod_finset
      (s := (Finset.univ : Finset (Fin m)))
      (f := fun k : Fin m ↦ X - C (TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) g₀))
    rw [hdp, ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom]
    rw [Finset.sum_eq_single (⟨0, hmpos⟩ : Fin m)]
    · rw [Polynomial.eval_mul, Polynomial.derivative_X_sub_C, Polynomial.eval_one, mul_one,
        Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp [g₀]
    · intro k _ hk0
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have h0mem : (⟨0, hmpos⟩ : Fin m) ∈ Finset.univ.erase k :=
        Finset.mem_erase.mpr ⟨hk0.symm, Finset.mem_univ _⟩
      have hprod0 : ∏ j ∈ Finset.univ.erase k,
          (X - C (TauCeti.LaurentSeries.rescale (ζu ^ (j : ℕ)) g₀)).eval g₀ = 0 := by
        refine Finset.prod_eq_zero h0mem ?_
        simp [g₀]
      rw [hprod0, zero_mul]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hval_deriv_eq : (Valued.v (ι Φderiv_val) : ℤᵐ⁰) =
      ∏ k ∈ Finset.univ.erase (⟨0, hmpos⟩ : Fin m),
        Valued.v (g₀ - TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) g₀) := by
    rw [hderiv_eval, map_prod]
  have hf'_ne : f.derivative ≠ 0 := by
    intro h0
    have hcd : f.derivative.coeff (m - 1) ≠ 0 := by
      rw [Polynomial.coeff_derivative]
      have h1 : m - 1 + 1 = m := by omega
      have hcast : ((m - 1 : ℕ) : F) + 1 = (m : F) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, sub_add_cancel]
      rw [h1, hcast]
      have hlc : f.leadingCoeff ≠ 0 :=
        leadingCoeff_ne_zero.mpr (fun h ↦ by simp [h, m] at hmpos)
      simpa [m, Polynomial.coeff_natDegree] using mul_ne_zero hlc (Nat.cast_ne_zero.mpr hm0)
    exact hcd (by simp [h0])
  have hf'_deg : f.derivative.natDegree ≤ m - 1 := Polynomial.natDegree_derivative_le f
  have hval_poly_ge_one : ∀ p : F[X], p ≠ 0 → (1 : ℤᵐ⁰) ≤ Valued.v (ι p) := by
    intro p hp
    rw [TauCeti.LaurentSeries.valuation_eq_exp_neg_order (hιord p hp).1, (hιord p hp).2, neg_neg,
      ← WithZero.exp_zero, WithZero.exp_le_exp]
    exact Int.natCast_nonneg _
  have hval_deriv_le : (Valued.v (ι Φderiv_val) : ℤᵐ⁰) ≤ WithZero.exp ((m : ℤ) - 1) := by
    have hQne : Qderiv ≠ 0 := fun h0 ↦ hf'_ne (by rw [hQderiv, h0, zero_mul])
    have h1 : Valued.v (ι Φderiv_val) ≤ Valued.v (ι f.derivative) := by
      have hmul : Valued.v (ι f.derivative) = Valued.v (ι Qderiv) * Valued.v (ι Φderiv_val) := by
        rw [hQderiv, map_mul, map_mul]
      rw [hmul]
      exact le_mul_of_one_le_left' (hval_poly_ge_one Qderiv hQne)
    refine le_trans h1 ?_
    rw [TauCeti.LaurentSeries.valuation_eq_exp_neg_order (hιord _ hf'_ne).1,
      (hιord _ hf'_ne).2, neg_neg, WithZero.exp_le_exp]
    omega
  set e₁ := Nat.gcd m n
  have he₁_pos : 0 < e₁ := Nat.gcd_pos_of_pos_left _ hmpos
  have he₁_dvd_m : e₁ ∣ m := Nat.gcd_dvd_left m n
  have he₁_dvd_n : e₁ ∣ n := Nat.gcd_dvd_right m n
  have hval_not_dvd_e₁ : ∀ k : Fin m, ¬ ((m / e₁) ∣ (k : ℕ)) →
      (Valued.v (g₀ - TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) g₀) : ℤᵐ⁰) =
        WithZero.exp (n : ℤ) := by
    intro k hknd
    set diff := g₀ - TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) g₀
    have hndvd_kn : ¬ ((m : ℤ) ∣ (k : ℤ) * -(n : ℤ)) := by
      intro hdvd
      apply hknd
      have hmdvd : m ∣ (k : ℕ) * n := by
        have h1 : (m : ℤ) ∣ ((k : ℕ) * n : ℕ) := by
          have h2 : (m : ℤ) ∣ -((k : ℤ) * -(n : ℤ)) := dvd_neg.mpr hdvd
          simpa [Int.natCast_mul] using h2
        exact Int.ofNat_dvd.mp h1
      have hcop : Nat.Coprime (m / e₁) (n / e₁) := Nat.coprime_div_gcd_div_gcd he₁_pos
      have hmul1 : e₁ * (m / e₁) = m := Nat.mul_div_cancel' he₁_dvd_m
      have hmul2 : e₁ * (n / e₁) = n := Nat.mul_div_cancel' he₁_dvd_n
      have hdiv2 : m / e₁ ∣ (k : ℕ) * (n / e₁) := by
        obtain ⟨t, ht⟩ := hmdvd
        refine ⟨t, Nat.eq_of_mul_eq_mul_left he₁_pos ?_⟩
        calc e₁ * ((k : ℕ) * (n / e₁)) = (k : ℕ) * (e₁ * (n / e₁)) := by ring
          _ = (k : ℕ) * n := by rw [hmul2]
          _ = m * t := ht
          _ = (e₁ * (m / e₁)) * t := congrArg (· * t) hmul1.symm
          _ = e₁ * ((m / e₁) * t) := by ring
      exact hcop.dvd_of_dvd_mul_right hdiv2
    have hcoeff_ne : diff.coeff (-(n : ℤ)) ≠ 0 := by
      rw [coeff_sub_rescale]
      refine mul_ne_zero ?_ ?_
      · intro h0
        have hu1 : (ζu ^ (k : ℕ)) ^ (-(n : ℤ)) = 1 := by
          ext; exact (sub_eq_zero.mp h0).symm
        rw [← zpow_natCast, ← zpow_mul, zpow_eq_one_iff_dvd hmpos hζ ζu hζu_val] at hu1
        exact hndvd_kn hu1
      · rw [← hg₀_ord]; exact HahnSeries.coeff_order_eq_zero.not.mpr hg₀_ne
    have hdiff_ne : diff ≠ 0 := fun h0 ↦ hcoeff_ne (by simp [h0])
    have hord_eq : diff.order = -(n : ℤ) := by
      refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hcoeff_ne) ?_
      refine le_of_not_gt fun hlt ↦ ?_
      have hc0 := HahnSeries.coeff_eq_zero_of_lt_order (show diff.order < g₀.order by
        rw [hg₀_ord]; exact hlt)
      have hc_diff : diff.coeff diff.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hdiff_ne
      rw [coeff_sub_rescale, hc0, mul_zero] at hc_diff
      exact hc_diff rfl
    rw [TauCeti.LaurentSeries.valuation_eq_exp_neg_order hdiff_ne, hord_eq, neg_neg]
  by_cases he₁_lt2 : e₁ < 2
  · have he₁_eq1 : e₁ = 1 := by omega
    have hprod_eq : (Valued.v (ι Φderiv_val) : ℤᵐ⁰) =
        ∏ _k ∈ Finset.univ.erase (⟨0, hmpos⟩ : Fin m), WithZero.exp (n : ℤ) := by
      rw [hval_deriv_eq]
      refine Finset.prod_congr rfl fun k hk ↦ hval_not_dvd_e₁ k ?_
      rw [he₁_eq1, Nat.div_one]
      intro hmk
      have hk0 : (k : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hmk k.isLt
      exact (Finset.mem_erase.mp hk).1 (Fin.ext hk0)
    rw [← exp_sum_eq_prod, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_fin, nsmul_eq_mul] at hprod_eq
    rw [hprod_eq, WithZero.exp_le_exp] at hval_deriv_le
    have hmul_le : ((m - 1 : ℕ) : ℤ) * (n : ℤ) ≤ (m : ℤ) - 1 := hval_deriv_le
    have hcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [hcast] at hmul_le
    nlinarith
  have he₁_ge2 : 2 ≤ e₁ := by omega
  obtain ⟨d, q_h, hd2, hd_dvd_m, hd_le_e₁, hq_coeff, hq_ndvd, hq_cop, hq_min, hkinv⟩ :=
    exists_last_char_exponent hm hζ ζu hζu_val hg₀_ne hg₀_ord hinj_roots he₁_ge2
  set q := m / d
  have hd_pos : 0 < d := by omega
  have he₁_lt_m : e₁ < m :=
    lt_of_le_of_ne (Nat.le_of_dvd hmpos he₁_dvd_m) fun heq ↦ hndvd (heq ▸ he₁_dvd_n)
  have h2e₁_le_m : 2 * e₁ ≤ m := by
    obtain ⟨c, hc⟩ := he₁_dvd_m
    have hc2 : 2 ≤ c := by
      by_contra hlt
      have : c = 0 ∨ c = 1 := by omega
      rcases this with rfl | rfl <;> omega
    nlinarith
  have hdq : d * q = m := Nat.mul_div_cancel' hd_dvd_m
  have hq2 : 2 ≤ q := by
    have : d < m := lt_of_le_of_lt hd_le_e₁ he₁_lt_m
    nlinarith
  have hq_pos : 0 < q := by omega
  have hval_ge_exp_neg_qh : ∀ k : Fin m, k ≠ ⟨0, hmpos⟩ →
      WithZero.exp (-q_h) ≤ Valued.v (g₀ - TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) g₀) := by
    intro k hk0
    set diff := g₀ - TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) g₀
    have hdiff_ne : diff ≠ 0 := by
      intro h0
      have hres := sub_eq_zero.mp h0
      have hk_eq := hinj_roots (by simpa [g₀] using hres.symm :
        TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) g₀ =
          TauCeti.LaurentSeries.rescale (ζu ^ ((⟨0, hmpos⟩ : Fin m) : ℕ)) g₀)
      exact hk0 hk_eq
    rw [TauCeti.LaurentSeries.valuation_eq_exp_neg_order hdiff_ne, WithZero.exp_le_exp]
    suffices diff.order ≤ q_h by omega
    by_cases hqk : q ∣ (k : ℕ)
    · obtain ⟨r, hr⟩ := hqk
      have hr_pos : 0 < r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        exact hk0 (Fin.ext (by simp [hr, hr0]))
      have hr_lt_d : r < d := by nlinarith [k.isLt, hdq]
      have hcoeff_qh : diff.coeff q_h ≠ 0 := by
        rw [coeff_sub_rescale]
        refine mul_ne_zero (fun h0 ↦ ?_) hq_coeff
        have hu1 : (ζu ^ (k : ℕ)) ^ q_h = 1 := by
          ext; exact (sub_eq_zero.mp h0).symm
        rw [← zpow_natCast, ← zpow_mul, zpow_eq_one_iff_dvd hmpos hζ ζu hζu_val] at hu1
        have hddvd : (d : ℤ) ∣ (r : ℤ) * q_h := by
          obtain ⟨u, hu⟩ := hu1
          refine ⟨u, ?_⟩
          have h1 : (q : ℤ) * ((r : ℤ) * q_h) = (q : ℤ) * ((d : ℤ) * u) := by
            have hkr : ((k : ℕ) : ℤ) = (q : ℤ) * (r : ℤ) := by exact_mod_cast hr
            have hqd : (q : ℤ) * (d : ℤ) = (m : ℤ) := by
              have : q * d = m := by rw [mul_comm]; exact hdq
              exact_mod_cast this
            calc (q : ℤ) * ((r : ℤ) * q_h) = ((k : ℕ) : ℤ) * q_h := by rw [hkr]; ring
              _ = (m : ℤ) * u := hu
              _ = (q : ℤ) * ((d : ℤ) * u) := by rw [← hqd]; ring
          exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq_pos)) h1
        have hd_dvd_r : d ∣ r := by
          have hd_dvd_nat : d ∣ r * q_h.natAbs := by
            have h1 : (d : ℤ) ∣ ((r * q_h.natAbs : ℕ) : ℤ) := by
              rcases Int.natAbs_eq q_h with hpos | hneg
              · have : ((r * q_h.natAbs : ℕ) : ℤ) = (r : ℤ) * q_h := by
                  rw [Nat.cast_mul, ← hpos]
                rw [this]; exact hddvd
              · have : ((r * q_h.natAbs : ℕ) : ℤ) = -((r : ℤ) * q_h) := by
                  rw [Nat.cast_mul]
                  calc (r : ℤ) * (q_h.natAbs : ℤ) = -((r : ℤ) * -(q_h.natAbs : ℤ)) := by ring
                    _ = -((r : ℤ) * q_h) := by rw [← hneg]
                rw [this]; exact dvd_neg.mpr hddvd
            exact Int.ofNat_dvd.mp h1
          exact (show Nat.Coprime d q_h.natAbs from hq_cop).dvd_of_dvd_mul_right hd_dvd_nat
        exact absurd (Nat.eq_zero_of_dvd_of_lt hd_dvd_r hr_lt_d) (by omega)
      exact HahnSeries.order_le_of_coeff_ne_zero hcoeff_qh
    · obtain ⟨s, hs_lt, hsc, hsnd⟩ := hkinv k hqk
      have hcoeff_s : diff.coeff s ≠ 0 := by
        rw [coeff_sub_rescale]
        refine mul_ne_zero (fun h0 ↦ ?_) hsc
        have hu1 : (ζu ^ (k : ℕ)) ^ s = 1 := by
          ext; exact (sub_eq_zero.mp h0).symm
        rw [← zpow_natCast, ← zpow_mul, zpow_eq_one_iff_dvd hmpos hζ ζu hζu_val] at hu1
        exact hsnd hu1
      exact le_trans (HahnSeries.order_le_of_coeff_ne_zero hcoeff_s) (le_of_lt hs_lt)
  have hqh_gt : (m : ℤ) - 1 < q_h := by
    by_contra hle
    push Not at hle
    set U := Finset.univ.erase (⟨0, hmpos⟩ : Fin m)
    set A := U.filter (fun k : Fin m ↦ ¬ ((m / e₁) ∣ (k : ℕ)))
    set B := U.filter (fun k : Fin m ↦ (m / e₁) ∣ (k : ℕ))
    have hAB : A ∪ B = U := by
      ext x
      simp only [A, B, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro k hkA hkB
      exact (Finset.mem_filter.mp hkA).2 (Finset.mem_filter.mp hkB).2
    have hBcard : B.card = e₁ - 1 := by
      have h0mem : (⟨0, hmpos⟩ : Fin m) ∈
          Finset.univ.filter (fun k : Fin m ↦ (m / e₁) ∣ (k : ℕ)) := by
        simp
      have hBeq : B = (Finset.univ.filter (fun k : Fin m ↦ (m / e₁) ∣ (k : ℕ))).erase
          ⟨0, hmpos⟩ := by
        ext k
        simp only [B, U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        tauto
      rw [hBeq, Finset.card_erase_of_mem h0mem]
      have htot := fin_val_dvd_card (Nat.div_mul_cancel he₁_dvd_m)
        (Nat.div_pos (Nat.le_of_dvd hmpos he₁_dvd_m) he₁_pos)
      rw [htot]
    have hAcard : A.card = m - e₁ := by
      have hUcard : U.card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hAB, hUcard, hBcard] at hsum
      omega
    have hprod_split : (Valued.v (ι Φderiv_val) : ℤᵐ⁰) =
        (∏ k ∈ A, Valued.v (g₀ - TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) g₀)) *
        (∏ k ∈ B, Valued.v (g₀ - TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) g₀)) := by
      rw [hval_deriv_eq, ← Finset.prod_union hdisj, hAB]
    have hA_lb : WithZero.exp (((m - e₁ : ℕ) : ℤ) * ((m : ℤ) + 1)) ≤
        ∏ k ∈ A, Valued.v (g₀ - TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) g₀) := by
      have h1 : ∏ _k ∈ A, WithZero.exp ((m : ℤ) + 1) ≤
          ∏ k ∈ A, Valued.v (g₀ - TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) g₀) := by
        refine Finset.prod_le_prod fun k hk ↦ ?_
        rw [hval_not_dvd_e₁ k (Finset.mem_filter.mp hk).2, WithZero.exp_le_exp]
        omega
      rwa [← exp_sum_eq_prod, Finset.sum_const, hAcard, nsmul_eq_mul] at h1
    have hB_lb : WithZero.exp (((e₁ - 1 : ℕ) : ℤ) * (1 - (m : ℤ))) ≤
        ∏ k ∈ B, Valued.v (g₀ - TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) g₀) := by
      have h1 : ∏ _k ∈ B, WithZero.exp (1 - (m : ℤ)) ≤
          ∏ k ∈ B, Valued.v (g₀ - TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) g₀) := by
        refine Finset.prod_le_prod fun k hk ↦ ?_
        have hkU := (Finset.mem_filter.mp hk).1
        refine le_trans ?_ (hval_ge_exp_neg_qh k (Finset.mem_erase.mp hkU).1)
        rw [WithZero.exp_le_exp]
        omega
      rwa [← exp_sum_eq_prod, Finset.sum_const, hBcard, nsmul_eq_mul] at h1
    have htot_lb := mul_le_mul' hA_lb hB_lb
    rw [← WithZero.exp_add, ← hprod_split] at htot_lb
    have hineq := WithZero.exp_le_exp.mp (le_trans htot_lb hval_deriv_le)
    have hc1 : ((m - e₁ : ℕ) : ℤ) = (m : ℤ) - (e₁ : ℤ) := by omega
    have hc2 : ((e₁ - 1 : ℕ) : ℤ) = (e₁ : ℤ) - 1 := by omega
    rw [hc1, hc2] at hineq
    have hmZ : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have h2e₁Z : 2 * (e₁ : ℤ) ≤ (m : ℤ) := by exact_mod_cast h2e₁_le_m
    nlinarith
  have hd_unit : IsUnit (d : F[X]) := by
    have hne : (d : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (d : F[X]) = C (d : F) by simp]
    exact (IsUnit.mk0 (d : F) hne).map Polynomial.C
  obtain ⟨G, hGm, hGd, hGapx⟩ :=
    exists_approxRoot hd_pos hd_unit hΦm (hΦd.trans hdq.symm)
  have hcluster := cluster_approxRoot_val hmpos hd2 hq2 hdq hζ ζu hζu_val
    hq_coeff hq_ndvd hq_min hkinv hval_ge_exp_neg_qh evX hfac hGm hGd hGapx
  set h_poly : F[X] := Polynomial.eval₂ (Polynomial.aeval f).toRingHom g G
  have hh_ne : h_poly ≠ 0 := by
    intro h0
    have hdvd : Φ ∣ G := hker G h0
    have hle : m ≤ q := by
      change f.natDegree ≤ q
      rw [← hΦd, ← hGd]
      exact Polynomial.natDegree_le_of_dvd hdvd hGm.ne_zero
    nlinarith [hdq]
  have hιh_eq : ι h_poly = (G.map evX).eval g₀ := by
    have htr := heval_transport ⟨0, hmpos⟩ G
    simp only [pow_zero, map_one, AlgEquiv.one_apply] at htr
    exact htr.symm
  have h1_le : (1 : ℤᵐ⁰) ≤ (Valued.v (ι h_poly)) ^ d :=
    one_le_pow₀ (hval_poly_ge_one h_poly hh_ne)
  have hlt_one : (Valued.v (ι h_poly)) ^ d < 1 := by
    rw [hιh_eq, hcluster, ← hval_deriv_eq]
    refine lt_of_le_of_lt (mul_le_mul' (le_refl (WithZero.exp (-q_h))) hval_deriv_le) ?_
    rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  exact not_lt_of_ge h1_le hlt_one

/-- **Abhyankar–Moh–Suzuki Degree Divisibility Theorem** (characteristic zero):
if `f, g : k[X]` have positive degrees and generate `k[X]` as a `k`-algebra, then one of their
degrees divides the other. -/
theorem exists_dvd_natDegree_of_adjoin_eq_top {k : Type*} [Field k] [CharZero k]
    {f g : k[X]} (hf : 0 < f.natDegree) (hg : 0 < g.natDegree)
    (hgen : Algebra.adjoin k ({f, g} : Set k[X]) = ⊤) :
    f.natDegree ∣ g.natDegree ∨ g.natDegree ∣ f.natDegree := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hnd1, hnd2⟩ := hnot
  let F := AlgebraicClosure k
  let φ : k →+* F := algebraMap k F
  have hφ_inj : Function.Injective φ := φ.injective
  let fF : F[X] := f.map φ
  let gF : F[X] := g.map φ
  have hfF_deg : fF.natDegree = f.natDegree := Polynomial.natDegree_map_eq_of_injective hφ_inj _
  have hgF_deg : gF.natDegree = g.natDegree := Polynomial.natDegree_map_eq_of_injective hφ_inj _
  have hgenF : Algebra.adjoin F ({fF, gF} : Set F[X]) = ⊤ := by
    have hX : (X : k[X]) ∈ Algebra.adjoin k ({f, g} : Set k[X]) := by rw [hgen]; trivial
    have hX_F : (X : F[X]) ∈ Algebra.adjoin F ({fF, gF} : Set F[X]) := by
      have hmap_mem : ∀ p ∈ Algebra.adjoin k ({f, g} : Set k[X]),
          p.map φ ∈ Algebra.adjoin F ({fF, gF} : Set F[X]) := by
        intro p hp
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
        · rintro x (rfl | rfl)
          · exact Algebra.subset_adjoin (Set.mem_insert fF {gF})
          · exact Algebra.subset_adjoin (Set.mem_insert_of_mem fF (Set.mem_singleton gF))
        · intro r
          rw [show algebraMap k k[X] r = C r from rfl, Polynomial.map_C]
          exact Subalgebra.algebraMap_mem _ (φ r)
        · intro x y _ _ hx hy
          rw [Polynomial.map_add]
          exact Subalgebra.add_mem _ hx hy
        · intro x y _ _ hx hy
          rw [Polynomial.map_mul]
          exact Subalgebra.mul_mem _ hx hy
      simpa using hmap_mem X hX
    rw [eq_top_iff]
    rintro p -
    induction p using Polynomial.induction_on' with
    | add a b ha hb => exact Subalgebra.add_mem _ ha hb
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) (Subalgebra.pow_mem _ hX_F n)
  rcases lt_trichotomy f.natDegree g.natDegree with hlt | heq | hgt
  · have hm2 : 2 ≤ fF.natDegree := by
      rw [hfF_deg]
      by_contra h1
      have hfeq1 : f.natDegree = 1 := by omega
      exact hnd1 (hfeq1 ▸ one_dvd _)
    exact not_adjoin_eq_top_of_lt_not_dvd hm2 (by omega) (by rwa [hfF_deg, hgF_deg]) hgenF
  · exact hnd1 (heq ▸ dvd_refl _)
  · have hm2 : 2 ≤ gF.natDegree := by
      rw [hgF_deg]
      by_contra h1
      have hgeq1 : g.natDegree = 1 := by omega
      exact hnd2 (hgeq1 ▸ one_dvd _)
    have hgenF' : Algebra.adjoin F ({gF, fF} : Set F[X]) = ⊤ := by
      rwa [Set.pair_comm]
    exact not_adjoin_eq_top_of_lt_not_dvd hm2 (by omega) (by rwa [hfF_deg, hgF_deg]) hgenF'

/-- Over an algebraically closed characteristic-zero field `K`, any pair `(f, g)` of positive-degree
polynomials with `¬ f.natDegree ∣ g.natDegree` and `¬ g.natDegree ∣ f.natDegree` must either have a
common root of `(f', g')` (a cusp) or a double point `a ≠ b` with `f(a) = f(b)` and
`g(a) = g(b)`. -/
theorem exists_common_root_deriv_or_double_point {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] {f g : K[X]} (hf : 0 < f.natDegree) (hg : 0 < g.natDegree)
    (hnd1 : ¬ f.natDegree ∣ g.natDegree) (hnd2 : ¬ g.natDegree ∣ f.natDegree) :
    (∃ a : K, f.derivative.eval a = 0 ∧ g.derivative.eval a = 0) ∨
      (∃ a b : K, a ≠ b ∧ f.eval a = f.eval b ∧ g.eval a = g.eval b) := by
  classical
  set A : Subalgebra K K[X] := Algebra.adjoin K ({f, g} : Set K[X])
  have hA_ne_top : A ≠ ⊤ := fun htop ↦ by
    rcases exists_dvd_natDegree_of_adjoin_eq_top hf hg htop with h1 | h2
    · exact hnd1 h1
    · exact hnd2 h2
  by_contra hno
  push Not at hno
  obtain ⟨hno_cusp, hno_dp⟩ := hno
  -- `K[X]` is finitely generated and integral as an `A`-algebra.
  have hfA : f ∈ A := Algebra.subset_adjoin (Set.mem_insert f {g})
  have hgA : g ∈ A := Algebra.subset_adjoin (Set.mem_insert_of_mem f (Set.mem_singleton g))
  have hK_fg : (⊤ : Submodule A K[X]).FG := by
    refine ⟨Finset.image (fun j : ℕ ↦ (X : K[X]) ^ j) (Finset.range f.natDegree), ?_⟩
    rw [eq_top_iff]
    rintro p -
    suffices hdeg : ∀ N : ℕ, ∀ p : K[X], p.natDegree ≤ N →
        p ∈ Submodule.span A
          (Finset.image (fun j : ℕ ↦ (X : K[X]) ^ j) (Finset.range f.natDegree) : Set K[X]) from
      hdeg p.natDegree p le_rfl
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
      intro p hpN
      by_cases hlt : p.natDegree < f.natDegree
      · rw [Polynomial.as_sum_range_C_mul_X_pow p]
        refine Submodule.sum_mem _ fun j hj ↦ ?_
        have hjlt : j < f.natDegree := lt_of_lt_of_le (Finset.mem_range.mp hj) (by omega)
        have hsmul : C (p.coeff j) * X ^ j =
            (⟨C (p.coeff j), Subalgebra.algebraMap_mem A (p.coeff j)⟩ : A) • (X : K[X]) ^ j := rfl
        rw [hsmul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span
          (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hjlt, rfl⟩)))
      · push Not at hlt
        set q := p.natDegree - f.natDegree
        set c : K := p.leadingCoeff * f.leadingCoeff⁻¹
        set r : K[X] := p - C c * X ^ q * f
        have hr_deg : r = 0 ∨ r.natDegree < p.natDegree := by
          by_cases hr0 : r = 0
          · exact Or.inl hr0
          · refine Or.inr ?_
            have hle : r.natDegree ≤ p.natDegree := by
              refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le le_rfl ?_)
              have h1 : (C c * X ^ q * f).natDegree ≤ (C c * X ^ q).natDegree + f.natDegree :=
                Polynomial.natDegree_mul_le
              have h2 : (C c * X ^ q).natDegree ≤ q := by
                simpa using Polynomial.natDegree_C_mul_X_pow_le c q
              omega
            refine lt_of_le_of_ne hle fun heq ↦ ?_
            have hlc_ne : r.coeff p.natDegree ≠ 0 := by
              rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr hr0
            have hfne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
            have hcoeff : r.coeff p.natDegree = 0 := by
              simp only [r, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
              rw [Polynomial.coeff_X_pow_mul']
              have hqle : q ≤ p.natDegree := by omega
              simp only [hqle, ↓reduceIte]
              have hsub : p.natDegree - q = f.natDegree := by omega
              rw [hsub, Polynomial.coeff_natDegree, Polynomial.coeff_natDegree]
              simp only [c]
              rw [mul_assoc, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hfne), mul_one,
                sub_self]
            exact hlc_ne hcoeff
        have hr_mem : r ∈ Submodule.span A
            (Finset.image (fun j : ℕ ↦ (X : K[X]) ^ j) (Finset.range f.natDegree) : Set K[X]) := by
          rcases hr_deg with hr0 | hrlt
          · rw [hr0]; exact Submodule.zero_mem _
          · exact ih r.natDegree (lt_of_lt_of_le hrlt hpN) r le_rfl
        have hxq_mem : C c * X ^ q ∈ Submodule.span A
            (Finset.image (fun j : ℕ ↦ (X : K[X]) ^ j) (Finset.range f.natDegree) : Set K[X]) := by
          by_cases hq0 : C c * X ^ q = 0
          · rw [hq0]; exact Submodule.zero_mem _
          · have hle : (C c * X ^ q).natDegree ≤ q := by
              simpa using Polynomial.natDegree_C_mul_X_pow_le c q
            exact ih (C c * X ^ q).natDegree (by omega) (C c * X ^ q) le_rfl
        have hterm : C c * X ^ q * f = (⟨f, hfA⟩ : A) • (C c * X ^ q) := by
          change C c * X ^ q * f = f * (C c * X ^ q)
          ring
        have hp_eq : p = r + (⟨f, hfA⟩ : A) • (C c * X ^ q) := by
          rw [← hterm]; simp [r]
        rw [hp_eq]
        exact Submodule.add_mem _ hr_mem (Submodule.smul_mem _ _ hxq_mem)
  have hInt : Algebra.IsIntegral A K[X] := by
    have hFin : Module.Finite A K[X] := Module.finite_def.mpr hK_fg
    exact @Algebra.IsIntegral.of_finite A K[X] _ _ _ hFin
  -- Form the nonzero f.g. `A`-module `M := K[X] ⧸ A_sub` and pick a maximal ideal `𝔪 ⊇ Ann_A(M)`.
  let A_sub : Submodule A K[X] := Submodule.span A {(1 : K[X])}
  have hmem_A_sub : ∀ p : K[X], p ∈ A_sub ↔ p ∈ A := by
    intro p
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      change (a : K[X]) * 1 ∈ A
      rw [mul_one]
      exact a.property
    · intro hp
      exact ⟨⟨p, hp⟩, by change p * 1 = p; ring⟩
  let M := K[X] ⧸ A_sub
  let I_ann : Ideal A :=
    { carrier := {a : A | ∀ p : K[X], (a : K[X]) * p ∈ A}
      add_mem' := fun {a b} ha hb p ↦ by
        simpa [add_mul] using Subalgebra.add_mem A (ha p) (hb p)
      zero_mem' := fun p ↦ by simp
      smul_mem' := fun c {a} ha p ↦ by
        change ((c : K[X]) * (a : K[X])) * p ∈ A
        rw [mul_assoc]
        exact Subalgebra.mul_mem A c.property (ha p) }
  have hI_ann_ne_top : I_ann ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ I_ann := by rw [htop]; trivial
    apply hA_ne_top
    rw [eq_top_iff]
    intro p _
    simpa using h1 p
  obtain ⟨𝔪, h𝔪_max, hI_le_𝔪⟩ := Ideal.exists_le_maximal I_ann hI_ann_ne_top
  -- Lying Over: lift `𝔪` to a maximal ideal `𝔓 = (X - C a)` of `K[X]`.
  have hker_le : RingHom.ker (algebraMap A K[X]) ≤ 𝔪 := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective]
    exact bot_le
  obtain ⟨𝔓, h𝔓_max, h𝔓_under⟩ :=
    @Ideal.exists_ideal_over_maximal_of_isIntegral A _ K[X] _ _ hInt 𝔪 h𝔪_max hker_le
  obtain ⟨q, hq_gen⟩ := IsPrincipalIdealRing.principal 𝔓
  have hq0 : q ≠ 0 := by
    intro hq0
    have h𝔓bot : 𝔓 = ⊥ := by rw [hq_gen, hq0, Ideal.span_singleton_eq_bot]
    have h𝔪bot : 𝔪 = ⊥ := by
      rw [← h𝔓_under, h𝔓bot]
      ext a
      simp
    have hf_ne0 : (⟨f, hfA⟩ : A) ≠ 0 := fun h0 ↦ by
      have : f = 0 := congrArg Subtype.val h0
      simp [this] at hf
    have hf_unit : IsUnit (⟨f, hfA⟩ : A) := by
      by_contra hnu
      have hspan_ne_top : Ideal.span ({⟨f, hfA⟩} : Set A) ≠ ⊤ :=
        Ideal.span_singleton_ne_top hnu
      have hbot : 𝔪 = Ideal.span ({⟨f, hfA⟩} : Set A) :=
        h𝔪_max.eq_of_le hspan_ne_top (by rw [h𝔪bot]; exact bot_le)
      exact hf_ne0 (Ideal.mem_bot.mp (h𝔪bot ▸ hbot.symm ▸ Ideal.mem_span_singleton_self _))
    obtain ⟨u, hu⟩ := hf_unit
    have hdeg0 : f.natDegree = 0 := by
      have hmul : f * ((u⁻¹ : Aˣ) : A) = 1 := by
        have := congrArg Subtype.val (show (⟨f, hfA⟩ : A) * (u⁻¹ : Aˣ) = 1 by rw [← hu]; simp)
        simpa using this
      have hdeg := congrArg Polynomial.natDegree hmul
      rw [Polynomial.natDegree_mul (fun h0 ↦ by simp [h0] at hf) (fun h0 ↦ by
        simp [h0] at hmul), Polynomial.natDegree_one] at hdeg
      omega
    omega
  have hq_eq : 𝔓 = Ideal.span {q} := hq_gen
  have hsp : (Ideal.span {q}).IsPrime := by
    rw [← hq_eq]
    exact h𝔓_max.isPrime
  have hq_irred : Irreducible q := ((Ideal.span_singleton_prime hq0).mp hsp).irreducible
  have hq_deg_ne0 : q.degree ≠ 0 := fun h0 ↦ by
    have hnd : q.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    have hc : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hnd
    have hc0 : q.coeff 0 ≠ 0 := fun h ↦ hq0 (by rw [hc, h, map_zero])
    exact hq_irred.not_isUnit (hc ▸ (IsUnit.mk0 _ hc0).map C)
  obtain ⟨a, ha_root⟩ := IsAlgClosed.exists_root q hq_deg_ne0
  have hXa_mem_𝔓 : X - C a ∈ 𝔓 := by
    have hdvd : X - C a ∣ q := Polynomial.dvd_iff_isRoot.mpr ha_root
    have hassoc : Associated (X - C a) q :=
      (Polynomial.irreducible_X_sub_C a).associated_of_dvd hq_irred hdvd
    obtain ⟨u, hu⟩ := hassoc
    rw [hq_gen, Ideal.mem_span_singleton]
    exact ⟨(u⁻¹ : K[X]ˣ), by rw [← hu, mul_assoc, Units.mul_inv, mul_one]⟩
  -- `f - C (f.eval a)` and `g - C (g.eval a)` belong to `𝔪`.
  set f₁ : K[X] := f - C (f.eval a)
  set g₁ : K[X] := g - C (g.eval a)
  have hf₁A : f₁ ∈ A := Subalgebra.sub_mem A hfA (Subalgebra.algebraMap_mem A _)
  have hg₁A : g₁ ∈ A := Subalgebra.sub_mem A hgA (Subalgebra.algebraMap_mem A _)
  have hf₁_mem_𝔪 : (⟨f₁, hf₁A⟩ : A) ∈ 𝔪 := by
    rw [← h𝔓_under, Ideal.mem_comap]
    have hdvd : X - C a ∣ f₁ := Polynomial.dvd_iff_isRoot.mpr (by simp [f₁])
    obtain ⟨t, ht⟩ := hdvd
    change f₁ ∈ 𝔓
    rw [ht]
    exact 𝔓.mul_mem_right t hXa_mem_𝔓
  have hg₁_mem_𝔪 : (⟨g₁, hg₁A⟩ : A) ∈ 𝔪 := by
    rw [← h𝔓_under, Ideal.mem_comap]
    have hdvd : X - C a ∣ g₁ := Polynomial.dvd_iff_isRoot.mpr (by simp [g₁])
    obtain ⟨t, ht⟩ := hdvd
    change g₁ ∈ 𝔓
    rw [ht]
    exact 𝔓.mul_mem_right t hXa_mem_𝔓
  -- `gcd(f₁, g₁)` is a nonzero scalar multiple of `X - C a` (since no cusp and no double point).
  set d_poly : K[X] := EuclideanDomain.gcd f₁ g₁
  have hf₁_ne0 : f₁ ≠ 0 := by
    intro h0
    have hfeq : f = C (f.eval a) := sub_eq_zero.mp h0
    have : f.natDegree = 0 := by rw [hfeq]; exact Polynomial.natDegree_C _
    omega
  have hd_ne0 : d_poly ≠ 0 := fun h0 ↦ hf₁_ne0 (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  have hXa_dvd_d : X - C a ∣ d_poly :=
    EuclideanDomain.dvd_gcd (Polynomial.dvd_iff_isRoot.mpr (by simp [f₁]))
      (Polynomial.dvd_iff_isRoot.mpr (by simp [g₁]))
  obtain ⟨r_poly, hr_poly⟩ := hXa_dvd_d
  have hr_ne0 : r_poly ≠ 0 := fun h0 ↦ hd_ne0 (by rw [hr_poly, h0, mul_zero])
  have hr_deg0 : r_poly.natDegree = 0 := by
    by_contra hpos
    have hdeg_ne0 : r_poly.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hr_ne0]
      exact_mod_cast hpos
    obtain ⟨b, hb_root⟩ := IsAlgClosed.exists_root r_poly hdeg_ne0
    by_cases hba : b = a
    · subst hba
      have hXa_dvd_r : X - C b ∣ r_poly := Polynomial.dvd_iff_isRoot.mpr hb_root
      obtain ⟨s_poly, hs_poly⟩ := hXa_dvd_r
      have hsq_dvd_d : (X - C b) ^ 2 ∣ d_poly := ⟨s_poly, by rw [hr_poly, hs_poly]; ring⟩
      have hderiv_zero : ∀ h : K[X], (X - C b) ^ 2 ∣ h → h.derivative.eval b = 0 := by
        rintro h ⟨t, rfl⟩
        simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
      have hfd0 : f.derivative.eval b = 0 := by
        have := hderiv_zero f₁ (dvd_trans hsq_dvd_d (EuclideanDomain.gcd_dvd_left f₁ g₁))
        simpa [f₁] using this
      have hgd0 : g.derivative.eval b = 0 := by
        have := hderiv_zero g₁ (dvd_trans hsq_dvd_d (EuclideanDomain.gcd_dvd_right f₁ g₁))
        simpa [g₁] using this
      exact hno_cusp b hfd0 hgd0
    · have hd_root : d_poly.eval b = 0 := by
        rw [hr_poly, Polynomial.eval_mul, hb_root.eq_zero, mul_zero]
      have hf₁_b : f₁.eval b = 0 := by
        obtain ⟨t, ht⟩ := EuclideanDomain.gcd_dvd_left f₁ g₁
        rw [ht, Polynomial.eval_mul, show (EuclideanDomain.gcd f₁ g₁).eval b = 0 from hd_root,
          zero_mul]
      have hg₁_b : g₁.eval b = 0 := by
        obtain ⟨t, ht⟩ := EuclideanDomain.gcd_dvd_right f₁ g₁
        rw [ht, Polynomial.eval_mul, show (EuclideanDomain.gcd f₁ g₁).eval b = 0 from hd_root,
          zero_mul]
      have hfeq : f.eval b = f.eval a := sub_eq_zero.mp (by simpa [f₁] using hf₁_b)
      have hgeq : g.eval b = g.eval a := sub_eq_zero.mp (by simpa [g₁] using hg₁_b)
      exact hno_dp b a hba hfeq hgeq
  set rc : K := r_poly.coeff 0
  have hr_const : r_poly = C rc := Polynomial.eq_C_of_natDegree_eq_zero hr_deg0
  have hrc0 : rc ≠ 0 := fun h ↦ hr_ne0 (by rw [hr_const, h, map_zero])
  have hXa_bezout : ∃ u v : K[X], X - C a = f₁ * u + g₁ * v := by
    refine ⟨C rc⁻¹ * EuclideanDomain.gcdA f₁ g₁,
      C rc⁻¹ * EuclideanDomain.gcdB f₁ g₁, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab f₁ g₁
    have hmul : C rc⁻¹ * d_poly = X - C a := by
      rw [hr_poly, hr_const]
      have h1 : C rc⁻¹ * C rc = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hrc0, map_one]
      calc C rc⁻¹ * ((X - C a) * C rc)
          = (C rc⁻¹ * C rc) * (X - C a) := by ring
        _ = X - C a := by rw [h1, one_mul]
    rw [← hmul]
    change C rc⁻¹ * EuclideanDomain.gcd f₁ g₁ = _
    rw [hbez]
    ring
  obtain ⟨u_bez, v_bez, hXa_eq⟩ := hXa_bezout
  -- Show `⊤ ≤ 𝔪 • (⊤ : Submodule A M)` and conclude by Nakayama's lemma.
  have hM_fg : (⊤ : Submodule A M).FG := by
    have hmap : Submodule.map (Submodule.mkQ A_sub) (⊤ : Submodule A K[X]) = ⊤ := by
      rw [Submodule.map_top, LinearMap.range_eq_top]
      exact Submodule.mkQ_surjective A_sub
    rw [← hmap]
    exact hK_fg.map (Submodule.mkQ A_sub)
  have hM_le : (⊤ : Submodule A M) ≤ 𝔪 • (⊤ : Submodule A M) := by
    intro x _
    obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective A_sub x
    set pa : K := p.eval a
    have hdvd : X - C a ∣ p - C pa := Polynomial.dvd_iff_isRoot.mpr (by simp [pa])
    obtain ⟨t, ht⟩ := hdvd
    have hp_eq : p = C pa + (⟨f₁, hf₁A⟩ : A) • (u_bez * t) +
        (⟨g₁, hg₁A⟩ : A) • (v_bez * t) := by
      have h1 : p = C pa + (X - C a) * t := by rw [← ht]; ring
      rw [h1, hXa_eq]
      change C pa + (f₁ * u_bez + g₁ * v_bez) * t =
        C pa + f₁ * (u_bez * t) + g₁ * (v_bez * t)
      ring
    have hmkC : Submodule.mkQ A_sub (C pa) = 0 :=
      (Submodule.Quotient.mk_eq_zero A_sub).mpr
        ((hmem_A_sub _).mpr (Subalgebra.algebraMap_mem A _))
    rw [hp_eq, map_add, map_add, hmkC, zero_add, map_smul, map_smul]
    exact Submodule.add_mem _
      (Submodule.smul_mem_smul hf₁_mem_𝔪 trivial)
      (Submodule.smul_mem_smul hg₁_mem_𝔪 trivial)
  obtain ⟨r, hr_sub, hr_ann⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul 𝔪 (⊤ : Submodule A M) hM_fg hM_le
  have hr_mem_ann : r ∈ I_ann := by
    intro p
    have h0 := hr_ann (Submodule.mkQ A_sub p) trivial
    rw [← map_smul] at h0
    exact (hmem_A_sub _).mp ((Submodule.Quotient.mk_eq_zero A_sub).mp h0)
  have h1_mem_𝔪 : (1 : A) ∈ 𝔪 := by
    have := 𝔪.sub_mem (hI_le_𝔪 hr_mem_ann) hr_sub
    simpa using this
  exact h𝔪_max.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 h1_mem_𝔪 isUnit_one)

end CharacteristicExponents

end Polynomial.PlaneEpimorphism
