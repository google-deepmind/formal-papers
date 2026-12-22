module

public import PaperLib.Combinatorics.Analytic.Hayman
public import PaperLib.Combinatorics.Analytic.LagrangeRadius
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.PowerSeries.Cartier

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval
import TauCeti.RingTheory.PowerSeries.Restricted

/-!
# Coefficient Periodicity, Deperiodization, and the Otter–Meir–Moon Theorem

This module formalizes the coefficient period $Q_\psi = \gcd\{n \ge 1 : [X^n] \psi \ne 0\}$ of a
formal power series, deperiodization $\psi(X) = \psi_1(X^{Q_\psi})$ via the residue-zero Cartier
operator `PowerSeries.cartier`, the transformation laws for Hayman's tilted mean and tilted
variance under Cartier deperiodization, complex analyticity and derivatives on open discs, and the
Otter–Meir–Moon asymptotic formula for the coefficients $A_n = [X^n] g(X)$ of the solution to
Lagrange's equation $g(X) = X \psi(g(X))$ at the apex $\tau$ ($m_\psi(\tau) = 1$).

## Main declarations

* Coefficient periodicity and Cartier deperiodization:
  `PowerSeries.coeffPeriod`, `PowerSeries.coeffPeriod_def`, `PowerSeries.coeffPeriod_eq_zero_iff`,
  `PowerSeries.coeffPeriod_pos_iff`, `PowerSeries.coeffPeriod_dvd_of_coeff_ne_zero`,
  `PowerSeries.dvd_coeffPeriod`, `PowerSeries.exists_finset_gcd_eq_coeffPeriod`,
  `PowerSeries.eventually_finset_Icc_gcd_eq_coeffPeriod`,
  `PowerSeries.expand_cartier_coeffPeriod`, `PowerSeries.coeffPeriod_cartier_coeffPeriod_eq_one`,
  `PowerSeries.hasTwoPosCoeffs_cartier_coeffPeriod`.
* Analyticity, derivatives, and cumulant scaling under Cartier deperiodization:
  `PowerSeries.OnOpenDisc.cartier`, `PowerSeries.OnOpenDisc.analyticOnNhd_evalAt`,
  `PowerSeries.OnOpenDisc.hasDerivAt_evalAt_complex`, `PowerSeries.evalAt_cartier_coeffPeriod_pow`,
  `PowerSeries.evalAt_cartier_coeffPeriod_pow_real`,
  `PowerSeries.tiltedMean_cartier_coeffPeriod_pow`,
  `PowerSeries.tiltedVar_cartier_coeffPeriod_pow`.
* Otter–Meir–Moon asymptotic formula:
  `PowerSeries.coeff_lagrangeSeries_eq_zero_of_not_dvd`,
  `PowerSeries.coeff_lagrangeSeries_eq_zero_of_not_modEq`,
  `PowerSeries.isEquivalent_coeff_lagrangeSeries_subseq`,
  `PowerSeries.isEquivalent_coeff_lagrangeSeries_mod_coeffPeriod`,
  `PowerSeries.isEquivalent_coeff_lagrangeSeries_mul_rho_pow`.
* Witnesses:
  `PowerSeries.coeffPeriod_one_add_X_sq`, `PowerSeries.coeffPeriod_one_add_X_pow_two`,
  `PowerSeries.isEquivalent_coeff_lagrangeSeries_one_add_X`,
  `PowerSeries.isEquivalent_coeff_lagrangeSeries_one_add_X_sq`.

## References

* Víctor J. Maciá, *Galton-Watson processes, simple varieties of trees and Khinchin families*,
  arXiv:2506.18370 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal PowerSeries Topology
open Asymptotics Filter MeasureTheory

namespace PowerSeries

/-! ### Coefficient Periodicity and Deperiodization -/

section CoeffPeriod

variable {R : Type*} [Semiring R]

/-- The **coefficient period** $Q_f := \gcd\{n \ge 1 : [X^n] f \ne 0\}$ of a formal power series
`f : R⟦X⟧`, defined as `0` when all positive-degree coefficients vanish. -/
noncomputable def coeffPeriod (f : R⟦X⟧) : ℕ :=
  let _ := Classical.propDecidable
  if ∃ n : ℕ, 1 ≤ n ∧ coeff n f ≠ 0 then
    sSup { d : ℕ | ∀ n : ℕ, 1 ≤ n → coeff n f ≠ 0 → d ∣ n }
  else 0

/-- Unfolding formula for `PowerSeries.coeffPeriod`. -/
theorem coeffPeriod_def (f : R⟦X⟧) :
    f.coeffPeriod =
      let _ := Classical.propDecidable
      if ∃ n : ℕ, 1 ≤ n ∧ coeff n f ≠ 0 then
        sSup { d : ℕ | ∀ n : ℕ, 1 ≤ n → coeff n f ≠ 0 → d ∣ n }
      else 0 :=
  (rfl)

/-- `f.coeffPeriod = 0` if and only if every positive-degree coefficient of `f` vanishes. -/
@[simp, grind =]
theorem coeffPeriod_eq_zero_iff (f : R⟦X⟧) :
    f.coeffPeriod = 0 ↔ ∀ n : ℕ, 1 ≤ n → coeff n f = 0 := by
  classical
  rw [coeffPeriod_def]
  split_ifs with h
  · obtain ⟨n₀, hn₀, hcn₀⟩ := h
    set S : Set ℕ := { d : ℕ | ∀ n : ℕ, 1 ≤ n → coeff n f ≠ 0 → d ∣ n }
    have h1 : 1 ∈ S := fun _ _ _ ↦ one_dvd _
    have hbdd : BddAbove S := ⟨n₀, fun d hd ↦ Nat.le_of_dvd hn₀ (hd n₀ hn₀ hcn₀)⟩
    have hpos : 0 < sSup S := Nat.succ_le_iff.mp (le_csSup hbdd h1)
    exact ⟨fun hs ↦ absurd hs hpos.ne', fun h0 ↦ absurd (h0 n₀ hn₀) hcn₀⟩
  · push Not at h
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- `0 < f.coeffPeriod` if and only if `f` has at least one nonzero coefficient of degree `≥ 1`. -/
@[simp, grind =]
theorem coeffPeriod_pos_iff (f : R⟦X⟧) :
    0 < f.coeffPeriod ↔ ∃ n : ℕ, 1 ≤ n ∧ coeff n f ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, coeffPeriod_eq_zero_iff]
  push Not
  rfl

/-- The coefficient period `f.coeffPeriod` divides every index `n ≥ 1` with `coeff n f ≠ 0`. -/
theorem coeffPeriod_dvd_of_coeff_ne_zero (f : R⟦X⟧) {n : ℕ} (hn : 1 ≤ n) (hcn : coeff n f ≠ 0) :
    f.coeffPeriod ∣ n := by
  have hex : ∃ m : ℕ, 1 ≤ m ∧ coeff m f ≠ 0 := ⟨n, hn, hcn⟩
  rw [coeffPeriod_def]
  split_ifs
  set S : Set ℕ := { d : ℕ | ∀ m : ℕ, 1 ≤ m → coeff m f ≠ 0 → d ∣ m }
  have hne : S.Nonempty := ⟨1, fun _ _ _ ↦ one_dvd _⟩
  have hbdd : BddAbove S := ⟨n, fun d hd ↦ Nat.le_of_dvd hn (hd n hn hcn)⟩
  exact (Nat.sSup_mem hne hbdd) n hn hcn

/-- Any common divisor of all positive-degree indices `n ≥ 1` with `coeff n f ≠ 0` divides
`f.coeffPeriod`. -/
theorem dvd_coeffPeriod {f : R⟦X⟧} {d : ℕ}
    (hd : ∀ n : ℕ, 1 ≤ n → coeff n f ≠ 0 → d ∣ n) : d ∣ f.coeffPeriod := by
  by_cases hex : ∃ n : ℕ, 1 ≤ n ∧ coeff n f ≠ 0
  · obtain ⟨n₀, hn₀, hcn₀⟩ := hex
    rw [coeffPeriod_def]
    split_ifs with h
    · set S : Set ℕ := { k : ℕ | ∀ n : ℕ, 1 ≤ n → coeff n f ≠ 0 → k ∣ n }
      have hne : S.Nonempty := ⟨1, fun _ _ _ ↦ one_dvd _⟩
      have hbdd : BddAbove S := ⟨n₀, fun k hk ↦ Nat.le_of_dvd hn₀ (hk n₀ hn₀ hcn₀)⟩
      set q := sSup S
      have hq_mem : q ∈ S := Nat.sSup_mem hne hbdd
      have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by
        have := hq_mem n₀ hn₀ hcn₀
        rw [hq0, zero_dvd_iff] at this
        omega
      have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by
        have := hd n₀ hn₀ hcn₀
        rw [hd0, zero_dvd_iff] at this
        omega
      have hlcm_mem : Nat.lcm d q ∈ S := fun n hn hcn ↦
        Nat.lcm_dvd (hd n hn hcn) (hq_mem n hn hcn)
      have hlcm_le : Nat.lcm d q ≤ q := le_csSup hbdd hlcm_mem
      have hq_dvd_lcm : q ∣ Nat.lcm d q := Nat.dvd_lcm_right d q
      have hlcm_eq : Nat.lcm d q = q :=
        Nat.le_antisymm hlcm_le (Nat.le_of_dvd (Nat.lcm_pos hd_pos hq_pos) hq_dvd_lcm)
      exact hlcm_eq ▸ Nat.dvd_lcm_left d q
    · exact absurd ⟨n₀, hn₀, hcn₀⟩ h
  · have h0 : f.coeffPeriod = 0 := (coeffPeriod_eq_zero_iff f).mpr (by push Not at hex; exact hex)
    rw [h0]
    exact dvd_zero d

/-- Whenever `0 < f.coeffPeriod`, there exists a finite set of positive-degree support indices
whose greatest common divisor equals `f.coeffPeriod`. -/
theorem exists_finset_gcd_eq_coeffPeriod {f : R⟦X⟧} (hf : 0 < f.coeffPeriod) :
    ∃ s : Finset ℕ, s.Nonempty ∧ (∀ n ∈ s, 1 ≤ n ∧ coeff n f ≠ 0) ∧
      s.gcd id = f.coeffPeriod := by
  obtain ⟨n₀, hn₀, hcn₀⟩ := (coeffPeriod_pos_iff f).mp hf
  have hstep : ∀ k : ℕ, ∀ s : Finset ℕ, s.Nonempty → (∀ n ∈ s, 1 ≤ n ∧ coeff n f ≠ 0) →
      s.gcd id = k → ∃ t : Finset ℕ, t.Nonempty ∧ (∀ n ∈ t, 1 ≤ n ∧ coeff n f ≠ 0) ∧
        t.gcd id = f.coeffPeriod := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro s hs hsmem hsgcd
      by_cases hdiv : ∀ n : ℕ, 1 ≤ n → coeff n f ≠ 0 → k ∣ n
      · refine ⟨s, hs, hsmem, hsgcd.trans ?_⟩
        exact Nat.dvd_antisymm (dvd_coeffPeriod (hsgcd ▸ hdiv))
          (hsgcd ▸ Finset.dvd_gcd fun n hn ↦
            coeffPeriod_dvd_of_coeff_ne_zero f (hsmem n hn).1 (hsmem n hn).2)
      · push Not at hdiv
        obtain ⟨m, hm1, hmne, hndiv⟩ := hdiv
        have hkpos : 0 < k := by
          rw [← hsgcd]
          exact Nat.pos_of_ne_zero fun hz ↦ by
            rw [Finset.gcd_eq_zero_iff] at hz
            obtain ⟨x, hxs⟩ := hs
            have hx1 := (hsmem x hxs).1
            have := hz x hxs
            simp at this
            omega
        let t := insert m s
        have htgcd : t.gcd id = Nat.gcd m k := by
          rw [Finset.gcd_insert, id_eq, hsgcd]
          rfl
        have hlt : t.gcd id < k := by
          rw [htgcd]
          refine lt_of_le_of_ne (Nat.gcd_le_right m hkpos) fun heq ↦ hndiv ?_
          rw [← heq]
          exact Nat.gcd_dvd_left m k
        exact ih (t.gcd id) hlt t (Finset.insert_nonempty m s)
          (fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun hxm ↦ hxm ▸ ⟨hm1, hmne⟩) (hsmem x))
          rfl
  exact hstep n₀ {n₀} (Finset.singleton_nonempty n₀)
    (fun x hx ↦ (Finset.mem_singleton.mp hx) ▸ ⟨hn₀, hcn₀⟩) (by simp)

/-- Tail-stabilization characterization: when `0 < f.coeffPeriod`,
`gcd {1 ≤ n ≤ M : coeff n f ≠ 0}` stabilizes at `f.coeffPeriod` for all sufficiently large `M`. -/
theorem eventually_finset_Icc_gcd_eq_coeffPeriod {f : R⟦X⟧} (hf : 0 < f.coeffPeriod) :
    ∀ᶠ M : ℕ in Filter.atTop,
      let _ := Classical.propDecidable
      ((Finset.Icc 1 M).filter (fun n ↦ coeff n f ≠ 0)).gcd id = f.coeffPeriod := by
  obtain ⟨s, -, hsmem, hsgcd⟩ := exists_finset_gcd_eq_coeffPeriod hf
  refine Filter.eventually_atTop.mpr ⟨s.sup id, fun M hM ↦ ?_⟩
  let _ := Classical.propDecidable
  have hsA : s ⊆ (Finset.Icc 1 M).filter (fun n ↦ coeff n f ≠ 0) := fun n hn ↦
    Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(hsmem n hn).1, (Finset.le_sup (f := id) hn).trans hM⟩,
        (hsmem n hn).2⟩
  refine Nat.dvd_antisymm ?_ ?_
  · rw [← hsgcd]
    exact Finset.dvd_gcd fun n hn ↦ Finset.gcd_dvd (hsA hn)
  · exact Finset.dvd_gcd fun n hn ↦ by
      have hn' := Finset.mem_filter.mp hn
      exact coeffPeriod_dvd_of_coeff_ne_zero f (Finset.mem_Icc.mp hn'.1).1 hn'.2

end CoeffPeriod

/-- Expanding `cartier R f.coeffPeriod 0 f` by `f.coeffPeriod` recovers `f` whenever
`0 < f.coeffPeriod`. -/
theorem expand_cartier_coeffPeriod {R : Type*} [CommRing R] (f : R⟦X⟧)
    (hf : 0 < f.coeffPeriod) :
    PowerSeries.expand f.coeffPeriod hf.ne' (cartier R f.coeffPeriod 0 f) = f :=
  expand_cartier_zero_of_coeff_eq_zero f.coeffPeriod hf.ne' fun n hn ↦ by
    by_cases hn0 : n = 0
    · exact absurd (hn0 ▸ dvd_zero _) hn
    · by_contra hne
      exact hn (coeffPeriod_dvd_of_coeff_ne_zero f (Nat.pos_of_ne_zero hn0) hne)

/-- Applying `cartier R f.coeffPeriod 0` to `f` with positive period `f.coeffPeriod` produces a
series of period `1`. -/
@[simp]
theorem coeffPeriod_cartier_coeffPeriod_eq_one {R : Type*} [Semiring R] (f : R⟦X⟧)
    (hf : 0 < f.coeffPeriod) :
    (cartier R f.coeffPeriod 0 f).coeffPeriod = 1 := by
  have hdvd_one : (cartier R f.coeffPeriod 0 f).coeffPeriod ∣ 1 := by
    have hmul : (cartier R f.coeffPeriod 0 f).coeffPeriod * f.coeffPeriod ∣ f.coeffPeriod :=
      dvd_coeffPeriod fun n hn hcn ↦ by
        by_cases hdn : f.coeffPeriod ∣ n
        · obtain ⟨k, rfl⟩ := hdn
          have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hn
          have hdvd_k := coeffPeriod_dvd_of_coeff_ne_zero (cartier R f.coeffPeriod 0 f) hk_pos
            (by rwa [coeff_cartier, add_zero])
          rcases hdvd_k with ⟨t, ht⟩
          exact ⟨t, by rw [ht]; ring⟩
        · exact absurd (coeffPeriod_dvd_of_coeff_ne_zero f hn hcn) hdn
    rcases hmul with ⟨t, ht⟩
    have ht_eq : f.coeffPeriod * (t * (cartier R f.coeffPeriod 0 f).coeffPeriod) =
        f.coeffPeriod * 1 := by
      calc f.coeffPeriod * (t * (cartier R f.coeffPeriod 0 f).coeffPeriod)
          = (cartier R f.coeffPeriod 0 f).coeffPeriod * f.coeffPeriod * t := by ring
        _ = f.coeffPeriod * 1 := by rw [← ht, mul_one]
    have h1 : t * (cartier R f.coeffPeriod 0 f).coeffPeriod = 1 :=
      mul_left_cancel₀ hf.ne' ht_eq
    exact ⟨t, by rw [mul_comm, h1]⟩
  exact Nat.dvd_antisymm hdvd_one (one_dvd _)

/-- Nonnegative coefficients are preserved under `PowerSeries.cartier`. -/
instance instHasNonnegCoeffsCartier {R : Type*} [Semiring R] [LE R]
    (f : R⟦X⟧) [HasNonnegCoeffs f] (q r : ℕ) : HasNonnegCoeffs (cartier R q r f) := by
  rw [hasNonnegCoeffs_iff]
  intro n
  rw [coeff_cartier]
  exact coeff_nonneg f (q * n + r)

/-- If `f` has nonnegative coefficients, `0 < coeff 0 f`, and `0 < f.coeffPeriod`, then
`cartier R f.coeffPeriod 0 f` has at least two positive coefficients. -/
theorem hasTwoPosCoeffs_cartier_coeffPeriod {R : Type*} [Semiring R] [PartialOrder R]
    {f : R⟦X⟧} [HasNonnegCoeffs f] (h0 : 0 < coeff 0 f) (hf : 0 < f.coeffPeriod) :
    HasTwoPosCoeffs (cartier R f.coeffPeriod 0 f) := by
  obtain ⟨n₀, hn₀, hcn₀⟩ := (coeffPeriod_pos_iff f).mp hf
  obtain ⟨k₀, hk₀⟩ := coeffPeriod_dvd_of_coeff_ne_zero f hn₀ hcn₀
  have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk₀; omega
  rw [hasTwoPosCoeffs_iff]
  refine ⟨inferInstance, 0, k₀, hk₀_pos.ne, by simpa using h0, ?_⟩
  rw [coeff_cartier, add_zero, ← hk₀]
  exact lt_of_le_of_ne (coeff_nonneg f n₀) hcn₀.symm

section CartierAnalytic

/-- If `f : R⟦X⟧` lies on the open disc of radius `R₀` (`0 < R₀`) and `0 < q`, then
`cartier R q r f` lies on the open disc of radius `R₀ ^ q`. -/
theorem OnOpenDisc.cartier {R : Type*} [NormedRing R] {f : R⟦X⟧} {R₀ : ℝ}
    (hf : f.OnOpenDisc R₀) (hR₀ : 0 < R₀) {q : ℕ} (hq : 0 < q) (r : ℕ) :
    (PowerSeries.cartier R q r f).OnOpenDisc (R₀ ^ q) := by
  rw [onOpenDisc_iff]
  intro s hs0 hsR
  let t : ℝ := s ^ ((q : ℝ)⁻¹)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hs0 _
  have htq : t ^ q = s := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq.ne'), Real.rpow_one]
  have hrest := onOpenDisc_iff.mp hf t ht_pos
    (lt_of_pow_lt_pow_left₀ q hR₀.le (htq.trans_lt hsR))
  rw [isRestricted_iff'] at hrest ⊢
  have hcomp := (hrest.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦
    ⟨b, fun n hn ↦ (hn.trans (Nat.le_mul_of_pos_left n hq)).trans (Nat.le_add_right _ r)⟩)
    ).mul_const ((t ^ r)⁻¹)
  rw [zero_mul] at hcomp
  refine hcomp.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [coeff_cartier, pow_add, pow_mul, htq, mul_assoc, mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero r ht_pos.ne'), mul_one]

private lemma tsum_cartier_zero_mul_pow {f : ℝ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀)
    {q : ℕ} (hq : 1 ≤ q) (hq_div : ∀ n : ℕ, 1 ≤ n → coeff n f ≠ 0 → q ∣ n)
    {z : ℂ} (hz : ‖z‖ < R₀) :
    ∑' n : ℕ, ((coeff (q * n) f : ℝ) : ℂ) * (z ^ q) ^ n = f.evalAt z := by
  have hsumm : Summable fun m : ℕ ↦ coeff m f • z ^ m :=
    (hf.hasSum_evalAt hz).summable
  have hinj : Function.Injective (fun n : ℕ ↦ q * n) := fun a b h ↦ mul_left_cancel₀ (by omega) h
  have hzero :
      Function.support (fun m : ℕ ↦ coeff m f • z ^ m) ⊆ Set.range (fun n : ℕ ↦ q * n) := by
    intro m hm
    rw [Function.mem_support] at hm
    by_cases hm0 : m = 0
    · exact ⟨0, by simp [hm0]⟩
    · have hcm : coeff m f ≠ 0 := fun h ↦ hm (by simp [h])
      obtain ⟨k, hk⟩ := hq_div m (Nat.pos_of_ne_zero hm0) hcm
      exact ⟨k, hk.symm⟩
  rw [evalAt_def, ← hinj.tsum_eq hzero]
  refine tsum_congr fun n ↦ ?_
  rw [Algebra.smul_def, Complex.coe_algebraMap, ← pow_mul]

/-- Evaluating `cartier ℝ f.coeffPeriod 0 f` at `z ^ f.coeffPeriod` recovers `f.evalAt z` on
the open disc `‖z‖ < R₀`. -/
theorem evalAt_cartier_coeffPeriod_pow {f : ℝ⟦X⟧} {R₀ : ℝ} (hR₀ : 0 < R₀) (hf : f.OnOpenDisc R₀)
    (hQ : 0 < f.coeffPeriod) {z : ℂ} (hz : ‖z‖ < R₀) :
    (cartier ℝ f.coeffPeriod 0 f).evalAt (z ^ f.coeffPeriod) = f.evalAt z := by
  have hnorm : ‖z ^ f.coeffPeriod‖ < R₀ ^ f.coeffPeriod := by
    rw [norm_pow]
    exact pow_lt_pow_left₀ hz (norm_nonneg z) hQ.ne'
  rw [((hf.cartier hR₀ hQ 0).hasSum_evalAt hnorm).tsum_eq.symm]
  simpa only [Algebra.smul_def, Complex.coe_algebraMap, coeff_cartier, add_zero] using
    tsum_cartier_zero_mul_pow hf hQ (fun _ hn hcn ↦ coeffPeriod_dvd_of_coeff_ne_zero f hn hcn) hz

/-- Real evaluation form of `PowerSeries.evalAt_cartier_coeffPeriod_pow`. -/
theorem evalAt_cartier_coeffPeriod_pow_real {f : ℝ⟦X⟧} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hf : f.OnOpenDisc R₀) (hQ : 0 < f.coeffPeriod) {r : ℝ} (hr : |r| < R₀) :
    (cartier ℝ f.coeffPeriod 0 f).evalAt (r ^ f.coeffPeriod) = f.evalAt r := by
  have hc := evalAt_cartier_coeffPeriod_pow hR₀ hf hQ (z := (r : ℂ)) (by simpa using hr)
  rw [← Complex.ofReal_pow, evalAt_complex_ofReal, evalAt_complex_ofReal] at hc
  exact Complex.ofReal_inj.mp hc

/-- Tilted-mean scaling under Cartier deperiodization:
`(cartier ℝ f.coeffPeriod 0 f).tiltedMean (r ^ f.coeffPeriod) = f.tiltedMean r / f.coeffPeriod`. -/
theorem tiltedMean_cartier_coeffPeriod_pow {f : ℝ⟦X⟧} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hf : f.OnOpenDisc R₀) (hQ : 0 < f.coeffPeriod) {r : ℝ} (hr0 : 0 < r) (hr : r < R₀) :
    (cartier ℝ f.coeffPeriod 0 f).tiltedMean (r ^ f.coeffPeriod) =
      f.tiltedMean r / f.coeffPeriod := by
  set Q := f.coeffPeriod
  have hr_abs : |r| < R₀ := by rwa [abs_of_pos hr0]
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hpow_pos : 0 < r ^ Q := pow_pos hr0 Q
  have hpow_lt : r ^ Q < R₀ ^ Q := pow_lt_pow_left₀ hr hr0.le hQ.ne'
  have hf₁ := hf.cartier hR₀ hQ 0
  have h1 := (hf₁.hasSum_mul_evalAt_derivative (by rwa [abs_of_pos hpow_pos])).mul_left (Q : ℝ)
  have h2 := hf.hasSum_mul_evalAt_derivative hr_abs
  have heq : (Q : ℝ) * (r ^ Q * (d⁄dX (cartier ℝ Q 0 f)).evalAt (r ^ Q)) =
      r * (d⁄dX f).evalAt r := by
    have hinj : Function.Injective (fun n : ℕ ↦ Q * n) := fun a b h ↦ mul_left_cancel₀ hQ.ne' h
    have hzero : Function.support (fun m : ℕ ↦ (m : ℝ) * coeff m f * r ^ m) ⊆
        Set.range (fun n : ℕ ↦ Q * n) := by
      intro m hm
      rw [Function.mem_support] at hm
      by_cases hm0 : m = 0
      · exact ⟨0, by simp [hm0]⟩
      · have hcm : coeff m f ≠ 0 := fun h ↦ hm (by simp [h])
        obtain ⟨k, hk⟩ := coeffPeriod_dvd_of_coeff_ne_zero f (Nat.pos_of_ne_zero hm0) hcm
        exact ⟨k, hk.symm⟩
    rw [← h1.tsum_eq, ← h2.tsum_eq, ← hinj.tsum_eq hzero]
    refine tsum_congr fun n ↦ ?_
    rw [coeff_cartier, add_zero, ← pow_mul, Nat.cast_mul]
    ring
  rw [tiltedMean_def, tiltedMean_def, evalAt_cartier_coeffPeriod_pow_real hR₀ hf hQ hr_abs,
    ← heq, div_right_comm, mul_div_cancel_left₀ _ hQ_pos.ne']

/-- Tilted-variance scaling under Cartier deperiodization:
`(cartier ℝ f.coeffPeriod 0 f).tiltedVar (r ^ f.coeffPeriod) =`
`f.tiltedVar r / f.coeffPeriod ^ 2`. -/
theorem tiltedVar_cartier_coeffPeriod_pow {f : ℝ⟦X⟧} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hf : f.OnOpenDisc R₀) (hQ : 0 < f.coeffPeriod) {r : ℝ} (hr0 : 0 < r) (hr : r < R₀) :
    (cartier ℝ f.coeffPeriod 0 f).tiltedVar (r ^ f.coeffPeriod) =
      f.tiltedVar r / (f.coeffPeriod : ℝ) ^ 2 := by
  set Q := f.coeffPeriod
  have hr_abs : |r| < R₀ := by rwa [abs_of_pos hr0]
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hpow_pos : 0 < r ^ Q := pow_pos hr0 Q
  have hpow_lt : r ^ Q < R₀ ^ Q := pow_lt_pow_left₀ hr hr0.le hQ.ne'
  have hf₁ := hf.cartier hR₀ hQ 0
  have h1 := (hf₁.hasSum_sq_mul_evalAt_derivative (by rwa [abs_of_pos hpow_pos])).mul_left
    ((Q : ℝ) ^ 2)
  have h2 := hf.hasSum_sq_mul_evalAt_derivative hr_abs
  have heq : (Q : ℝ) ^ 2 * ((r ^ Q) ^ 2 * (d⁄dX (d⁄dX (cartier ℝ Q 0 f))).evalAt (r ^ Q) +
      r ^ Q * (d⁄dX (cartier ℝ Q 0 f)).evalAt (r ^ Q)) =
      r ^ 2 * (d⁄dX (d⁄dX f)).evalAt r + r * (d⁄dX f).evalAt r := by
    have hinj : Function.Injective (fun n : ℕ ↦ Q * n) := fun a b h ↦ mul_left_cancel₀ hQ.ne' h
    have hzero : Function.support (fun m : ℕ ↦ (m : ℝ) ^ 2 * coeff m f * r ^ m) ⊆
        Set.range (fun n : ℕ ↦ Q * n) := by
      intro m hm
      rw [Function.mem_support] at hm
      by_cases hm0 : m = 0
      · exact ⟨0, by simp [hm0]⟩
      · have hcm : coeff m f ≠ 0 := fun h ↦ hm (by simp [h])
        obtain ⟨k, hk⟩ := coeffPeriod_dvd_of_coeff_ne_zero f (Nat.pos_of_ne_zero hm0) hcm
        exact ⟨k, hk.symm⟩
    rw [← h1.tsum_eq, ← h2.tsum_eq, ← hinj.tsum_eq hzero]
    refine tsum_congr fun n ↦ ?_
    rw [coeff_cartier, add_zero, ← pow_mul, Nat.cast_mul]
    ring
  rw [tiltedVar_def, tiltedVar_def, tiltedMean_cartier_coeffPeriod_pow hR₀ hf hQ hr0 hr,
    evalAt_cartier_coeffPeriod_pow_real hR₀ hf hQ hr_abs, div_pow, ← heq, sub_div, div_right_comm,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hQ_pos.ne')]

end CartierAnalytic

/-! ### Local Logarithmic Expansion and Minor-Arc Estimates for Otter–Meir–Moon -/

section OtterMeirMoonProof

private lemma evalAt_pow_of_onOpenDisc {f : ℝ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀)
    {z : ℂ} (hz : ‖z‖ < R₀) (k : ℕ) : (f ^ k).evalAt z = f.evalAt z ^ k := by
  induction k with
  | zero => simp [evalAt_one]
  | succ k ih => rw [pow_succ, pow_succ, (hf.pow k).evalAt_mul hf hz, ih]

private lemma evalAt_pow_real_of_onOpenDisc {f : ℝ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀)
    {r : ℝ} (hr : |r| < R₀) (k : ℕ) : (f ^ k).evalAt r = f.evalAt r ^ k := by
  have hc := evalAt_pow_of_onOpenDisc hf (z := (r : ℂ)) (by simpa using hr) k
  rw [evalAt_complex_ofReal, evalAt_complex_ofReal, ← Complex.ofReal_pow] at hc
  exact Complex.ofReal_inj.mp hc

private lemma tiltedMean_pow_real {f : ℝ⟦X⟧} {R₀ r : ℝ} (hf : f.OnOpenDisc R₀)
    (hr : |r| < R₀) (hfr : f.evalAt r ≠ 0) (k : ℕ) :
    (f ^ k).tiltedMean r = (k : ℝ) * f.tiltedMean r := by
  cases k with
  | zero => simp [tiltedMean_def]
  | succ m =>
    have hd : d⁄dX (f ^ (m + 1)) = ((m + 1 : ℕ) : ℝ) • (f ^ m * d⁄dX f) := by
      rw [derivative_pow, Nat.add_sub_cancel, Algebra.smul_def, PowerSeries.algebraMap_eq,
        map_natCast]
      ring
    have hf_pow : (f ^ (m + 1)).evalAt r = f.evalAt r ^ (m + 1) :=
      evalAt_pow_real_of_onOpenDisc hf hr (m + 1)
    have hdf_prod : (f ^ m * d⁄dX f).evalAt r = f.evalAt r ^ m * (d⁄dX f).evalAt r := by
      rw [(hf.pow m).evalAt_mul hf.derivative (by rwa [Real.norm_eq_abs]),
        evalAt_pow_real_of_onOpenDisc hf hr m]
    rw [tiltedMean_def, hd, ((hf.pow m).mul hf.derivative).evalAt_smul _
      (by rwa [Real.norm_eq_abs]), smul_eq_mul, hdf_prod, hf_pow, tiltedMean_def, pow_succ]
    field_simp [pow_ne_zero m hfr, hfr]

private lemma tiltedVar_pow_real {f : ℝ⟦X⟧} {R₀ r : ℝ} (hf : f.OnOpenDisc R₀)
    (hr0 : 0 < r) (hr : r < R₀) (hfr : f.evalAt r ≠ 0) (k : ℕ) :
    (f ^ k).tiltedVar r = (k : ℝ) * f.tiltedVar r := by
  have hr_abs : |r| < R₀ := by rwa [abs_of_pos hr0]
  have hderiv1 : HasDerivAt (f ^ k).tiltedMean ((f ^ k).tiltedVar r / r) r :=
    hasDerivAt_tiltedMean (hf.pow k) hr0 hr
      (by rw [evalAt_pow_real_of_onOpenDisc hf hr_abs k]; exact pow_ne_zero k hfr)
  have hderiv2 : HasDerivAt (fun x ↦ (k : ℝ) * f.tiltedMean x)
      ((k : ℝ) * (f.tiltedVar r / r)) r :=
    (hasDerivAt_tiltedMean hf hr0 hr hfr).const_mul (k : ℝ)
  have hev : (fun x ↦ (k : ℝ) * f.tiltedMean x) =ᶠ[𝓝 r] (f ^ k).tiltedMean := by
    filter_upwards [Ioo_mem_nhds hr0 hr,
      (hf.hasDerivAt_evalAt hr_abs).continuousAt.eventually_ne hfr] with x hx hfx
    exact (tiltedMean_pow_real hf (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩) hfx k).symm
  have huniq := (hderiv2.congr_of_eventuallyEq hev.symm).unique hderiv1
  rw [mul_div_assoc', div_eq_div_iff hr0.ne' hr0.ne'] at huniq
  exact (mul_right_cancel₀ hr0.ne' huniq).symm

private lemma ofReal_le_radius_of_onOpenDisc {f : ℝ⟦X⟧} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hf : f.OnOpenDisc R₀) : ENNReal.ofReal R₀ ≤ f.radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have hr_lt : (r : ℝ) < R₀ := by
    rw [← ENNReal.ofReal_coe_nnreal] at hr
    exact (ENNReal.ofReal_lt_ofReal_iff hR₀).mp hr
  have hres : f.IsRestricted (r : ℝ) :=
    hf.isRestricted (by simpa only [abs_of_nonneg r.coe_nonneg] using hr_lt)
  simpa [Real.eNorm_eq_ofReal r.val_nonneg] using le_radius_of_isRestricted hres

/-- Complex analyticity of `PowerSeries.evalAt` on `Metric.ball 0 R₀` for `f : ℝ⟦X⟧` satisfying
`f.OnOpenDisc R₀` (`0 < R₀`). -/
private theorem OnOpenDisc.analyticOnNhd_evalAt {f : ℝ⟦X⟧} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hf : f.OnOpenDisc R₀) : AnalyticOnNhd ℂ (fun z : ℂ ↦ f.evalAt z) (Metric.ball (0 : ℂ) R₀) := by
  let fc : ℂ⟦X⟧ := f.map (algebraMap ℝ ℂ)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n fc
  have hfc_rad : fc.radius = f.radius := radius_map _ Complex.norm_real
  have hp_rad : p.radius = f.radius := by rw [← radius_eq_radius_ofScalars ℂ fc, hfc_rad]
  have hR₀_le : ENNReal.ofReal R₀ ≤ p.radius := hp_rad ▸ ofReal_le_radius_of_onOpenDisc hR₀ hf
  have hp_pos : 0 < p.radius := (ENNReal.ofReal_pos.mpr hR₀).trans_le hR₀_le
  have hsum : (fun z : ℂ ↦ f.evalAt z) = p.sum := funext fun z ↦ by
    rw [← evalAt_map_algebraMap (S := ℂ) f z, evalAt_eq_ofScalarsSum fc z]; rfl
  rw [hsum]
  refine (p.hasFPowerSeriesOnBall hp_pos).analyticOnNhd.mono fun z hz ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
  exact ((ENNReal.ofReal_lt_ofReal_iff hR₀).mpr hz).trans_le hR₀_le

/-- Complex termwise differentiation of `PowerSeries.evalAt` on `Metric.ball 0 R₀` for `f : ℝ⟦X⟧`
satisfying `f.OnOpenDisc R₀`. -/
theorem OnOpenDisc.hasDerivAt_evalAt_complex {f : ℝ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀)
    {z : ℂ} (hz : ‖z‖ < R₀) : HasDerivAt (fun w : ℂ ↦ f.evalAt w) ((d⁄dX f).evalAt z) z := by
  have hR₀ : 0 < R₀ := (norm_nonneg z).trans_lt hz
  let fc : ℂ⟦X⟧ := f.map (algebraMap ℝ ℂ)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n fc
  have hfc_rad : fc.radius = f.radius := radius_map _ Complex.norm_real
  have hp_rad : p.radius = f.radius := by rw [← radius_eq_radius_ofScalars ℂ fc, hfc_rad]
  have hR₀_le : ENNReal.ofReal R₀ ≤ f.radius := ofReal_le_radius_of_onOpenDisc hR₀ hf
  have hp_pos : 0 < p.radius := (ENNReal.ofReal_pos.mpr hR₀).trans_le (hp_rad ▸ hR₀_le)
  have hfp := p.hasFPowerSeriesOnBall hp_pos
  have hz_rad : ‖z‖ₑ < p.radius := by
    rw [← ofReal_norm, hp_rad]
    exact ((ENNReal.ofReal_lt_ofReal_iff hR₀).mpr hz).trans_le hR₀_le
  have hsum : (fun w : ℂ ↦ f.evalAt w) = p.sum := funext fun w ↦ by
    rw [← evalAt_map_algebraMap (S := ℂ) f w, evalAt_eq_ofScalarsSum fc w]; rfl
  have hdiff : HasDerivAt p.sum (deriv p.sum z) z :=
    (hfp.analyticOnNhd _ (by rwa [Metric.mem_eball, edist_zero_right])).differentiableAt.hasDerivAt
  rw [hsum]
  convert hdiff using 1
  rw [← iteratedDeriv_one, hfp.iteratedDeriv_eq_tsum_descFactorial_mul_pow hz_rad 1, evalAt_def]
  have hsum_d : Summable fun n : ℕ ↦ coeff n (d⁄dX f) • z ^ n :=
    Summable.of_norm (hf.derivative.summable_norm_smul_pow hz)
  have hterm : ∀ n : ℕ,
      ((n + 1 : ℕ).descFactorial 1 : ℂ) * coeff (n + 1) fc * z ^ (n + 1 - 1) =
        coeff n (d⁄dX f) • z ^ n := fun n ↦ by
    rw [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.add_sub_cancel,
      coeff_derivative, Algebra.smul_def, Complex.coe_algebraMap]
    simp only [fc, coeff_map, Complex.coe_algebraMap]
    push_cast
    ring
  have hsum_k : Summable fun k : ℕ ↦ (k.descFactorial 1 : ℂ) * coeff k fc * z ^ (k - 1) := by
    rw [← summable_nat_add_iff 1]
    exact hsum_d.congr fun n ↦ (hterm n).symm
  rw [hsum_k.tsum_eq_zero_add, Nat.descFactorial_of_lt (by omega : 0 < 1), Nat.cast_zero,
    zero_mul, zero_mul, zero_add]
  exact (tsum_congr hterm).symm

private lemma coeff_lagrangeSeries_mul_add_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (ψ : R⟦X⟧) (hψ₀ : IsUnit (constantCoeff ψ)) (hQ : 0 < ψ.coeffPeriod) (m : ℕ) :
    coeff (ψ.coeffPeriod * m + 1) (lagrangeSeries ψ hψ₀) =
      algebraMap ℚ R (1 / (ψ.coeffPeriod * m + 1 : ℚ)) *
        coeff m ((cartier R ψ.coeffPeriod 0 ψ) ^ (ψ.coeffPeriod * m + 1)) := by
  have hpow : ψ ^ (ψ.coeffPeriod * m + 1) =
      (PowerSeries.expand ψ.coeffPeriod hQ.ne' (cartier R ψ.coeffPeriod 0 ψ)) ^
        (ψ.coeffPeriod * m + 1) := by
    rw [expand_cartier_coeffPeriod ψ hQ]
  rw [coeff_succ_lagrangeSeries, hpow, ← map_pow, coeff_expand,
    ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hQ]
  push_cast
  rfl

private lemma cexp_I_mul_gcd_eq_one {θ : ℝ} :
    ∀ a b : ℕ, Complex.exp (Complex.I * (a : ℂ) * θ) = 1 →
      Complex.exp (Complex.I * (b : ℂ) * θ) = 1 →
      Complex.exp (Complex.I * ((Nat.gcd a b : ℕ) : ℂ) * θ) = 1 := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b ha hb
    rcases eq_or_ne a 0 with rfl | ha0
    · simpa using hb
    · have hmod_lt : b % a < a := Nat.mod_lt b (Nat.pos_of_ne_zero ha0)
      have hdecomp : (b : ℂ) = (a : ℂ) * ((b / a : ℕ) : ℂ) + ((b % a : ℕ) : ℂ) := by
        exact_mod_cast (Nat.div_add_mod b a).symm
      have hpow : Complex.exp (Complex.I * (a : ℂ) * ((b / a : ℕ) : ℂ) * θ) = 1 := by
        rw [show Complex.I * (a : ℂ) * ((b / a : ℕ) : ℂ) * θ =
          ((b / a : ℕ) : ℂ) * (Complex.I *
              (a : ℂ) * θ) by ring, Complex.exp_natCast_mul, ha, one_pow]
      have hmod_eq : Complex.exp (Complex.I * ((b % a : ℕ) : ℂ) * θ) = 1 := by
        have hsum : Complex.I * (b : ℂ) * θ =
            Complex.I * (a : ℂ) * ((b / a : ℕ) : ℂ) * θ +
              Complex.I * ((b % a : ℕ) : ℂ) * θ := by
          rw [hdecomp]; ring
        rw [hsum, Complex.exp_add, hpow, one_mul] at hb
        exact hb
      rw [Nat.gcd_rec]
      exact ih (b % a) hmod_lt a hmod_eq ha

private lemma cexp_I_mul_finset_gcd_eq_one {θ : ℝ} (s : Finset ℕ)
    (hs : ∀ n ∈ s, Complex.exp (Complex.I * (n : ℂ) * θ) = 1) :
    Complex.exp (Complex.I * ((s.gcd id : ℕ) : ℂ) * θ) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.gcd_insert, id_eq]
    exact cexp_I_mul_gcd_eq_one a (s.gcd id)
      (hs a (Finset.mem_insert_self a s))
      (ih fun n hn ↦ hs n (Finset.mem_insert_of_mem hn))

private lemma norm_evalAt_complex_lt_of_coeffPeriod_eq_one {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    {R₀ r : ℝ} (hf : f.OnOpenDisc R₀) (hr0 : 0 < r) (hr : r < R₀) (hf0 : 0 < coeff 0 f)
    (hQ : f.coeffPeriod = 1) {θ : ℝ} (hθ0 : θ ≠ 0) (hθpi : |θ| ≤ Real.pi) :
    ‖f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ))‖ < f.evalAt r := by
  obtain ⟨s, -, hsmem, hsgcd⟩ := exists_finset_gcd_eq_coeffPeriod (f := f) (hQ ▸ one_pos)
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
  have hznorm : ‖z‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, Complex.norm_exp_I_mul_ofReal,
      mul_one]
  by_contra hnot
  have hunit : ∀ n ∈ s, Complex.exp (Complex.I * (n : ℂ) * θ) = 1 := by
    intro n hn
    by_contra hne
    have hcn : 0 < coeff n f := lt_of_le_of_ne (coeff_nonneg f n) (hsmem n hn).2.symm
    have hpow_ne : z ^ 0 / (‖z‖ : ℂ) ^ 0 ≠ z ^ n / (‖z‖ : ℂ) ^ n := by
      have hr0C : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
      rw [hznorm, pow_zero, pow_zero, div_one, mul_pow, ← Complex.exp_natCast_mul]
      have hdiv : ((r : ℂ) ^ n * Complex.exp ((n : ℂ) * (Complex.I * (θ : ℂ)))) / (r : ℂ) ^ n =
          Complex.exp (Complex.I * (n : ℂ) * θ) := by
        rw [mul_div_cancel_left₀ _ (pow_ne_zero n hr0C)]
        congr 1; ring
      rw [hdiv]
      exact fun heq ↦ hne heq.symm
    have hlt := norm_evalAt_complex_lt_of_unit_pow_ne hf (hznorm.symm ▸ hr0) (hznorm.symm ▸ hr)
      hf0 hcn hpow_ne
    rw [hznorm] at hlt
    exact hnot hlt
  have hgcd_one := cexp_I_mul_finset_gcd_eq_one s hunit
  rw [hsgcd, hQ, Nat.cast_one, mul_one] at hgcd_one
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hgcd_one
  have hθ_eq : θ = (k : ℝ) * (2 * Real.pi) := by
    have hk' := congrArg (fun w : ℂ ↦ (w / Complex.I).re) hk
    have h1 : ((Complex.I * (θ : ℂ)) / Complex.I).re = θ := by
      rw [mul_div_cancel_left₀ _ Complex.I_ne_zero, Complex.ofReal_re]
    have h2 : (((k : ℂ) * (2 * Real.pi * Complex.I)) / Complex.I).re =
        (k : ℝ) * (2 * Real.pi) := by
      have hcast : (k : ℂ) * (2 * (Real.pi : ℂ)) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [← mul_assoc, mul_div_cancel_right₀ _ Complex.I_ne_zero, hcast, Complex.ofReal_re]
    exact h1 ▸ h2 ▸ hk'
  have hk0 : k = 0 := by
    have habs : |(k : ℝ)| * (2 * Real.pi) ≤ Real.pi := by
      rw [hθ_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hθpi
      exact hθpi
    have hle : |(k : ℝ)| ≤ 1 / 2 := by nlinarith [Real.pi_pos]
    have hlt1 : |(k : ℤ)| < 1 := by
      have : ((|(k : ℤ)| : ℝ)) < 1 := by simpa [Int.cast_abs] using hle.trans_lt (by norm_num)
      exact_mod_cast this
    rcases abs_lt.mp hlt1 with ⟨_, _⟩
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hθ_eq
  exact hθ0 hθ_eq

private lemma exists_quad_taylor_bound_on_circle {f : ℝ⟦X⟧} {R₀ r₀ : ℝ} (hf : f.OnOpenDisc R₀)
    (hr₀0 : 0 < r₀) (hr₀R₀ : r₀ < R₀) (hfr₀ : 0 < f.evalAt r₀) :
    ∃ δ₁ M₃ : ℝ, 0 < δ₁ ∧ δ₁ < Real.pi ∧ 0 ≤ M₃ ∧
      ∀ θ ∈ Set.Icc (-δ₁) δ₁,
        f.evalAt ((r₀ : ℂ) * Complex.exp (Complex.I * θ)) =
          ((f.evalAt r₀ : ℝ) : ℂ) *
            Complex.exp (Complex.I * (θ : ℂ) * (f.tiltedMean r₀ : ℂ) -
              (θ : ℂ) ^ 2 * (f.tiltedVar r₀ : ℂ) / 2 +
              (Complex.log (f.evalAt ((r₀ : ℂ) * Complex.exp (Complex.I * θ)) /
                ((f.evalAt r₀ : ℝ) : ℂ)) -
                (Complex.I * (θ : ℂ) * (f.tiltedMean r₀ : ℂ) -
                  (θ : ℂ) ^ 2 * (f.tiltedVar r₀ : ℂ) / 2))) ∧
          ‖Complex.log (f.evalAt ((r₀ : ℂ) * Complex.exp (Complex.I * θ)) /
              ((f.evalAt r₀ : ℝ) : ℂ)) -
            (Complex.I * (θ : ℂ) * (f.tiltedMean r₀ : ℂ) -
              (θ : ℂ) ^ 2 * (f.tiltedVar r₀ : ℂ) / 2)‖ ≤ M₃ * |θ| ^ 3 := by
  have hR₀ : 0 < R₀ := hr₀0.trans hr₀R₀
  have hfc_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ f.evalAt z) (Metric.ball (0 : ℂ) R₀) :=
    hf.analyticOnNhd_evalAt hR₀
  let F : ℂ → ℂ := fun z ↦ f.evalAt z / ((f.evalAt r₀ : ℝ) : ℂ)
  have hF_an : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) R₀) :=
    hfc_an.div analyticOnNhd_const fun _ _ ↦ Complex.ofReal_ne_zero.mpr hfr₀.ne'
  have hr₀_mem : (r₀ : ℂ) ∈ Metric.ball (0 : ℂ) R₀ := by
    rwa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr₀0.le]
  have hFr₀ : F (r₀ : ℂ) = 1 := by
    dsimp only [F]
    rw [evalAt_complex_ofReal, div_self (Complex.ofReal_ne_zero.mpr hfr₀.ne')]
  have hnhds : Metric.ball (0 : ℂ) R₀ ∩ F ⁻¹' Complex.slitPlane ∈ 𝓝 (r₀ : ℂ) :=
    Filter.inter_mem (Metric.isOpen_ball.mem_nhds hr₀_mem)
      ((hF_an _ hr₀_mem).continuousAt.preimage_mem_nhds
        (Complex.isOpen_slitPlane.mem_nhds (hFr₀.symm ▸ Complex.one_mem_slitPlane)))
  obtain ⟨δ_c, hδ_c, hball_c⟩ := Metric.mem_nhds_iff.mp hnhds
  let z : ℂ → ℂ := fun w ↦ (r₀ : ℂ) * Complex.exp (Complex.I * w)
  have hz_cont : ContinuousAt z 0 := by fun_prop
  have hz_nhds : z ⁻¹' Metric.ball (r₀ : ℂ) δ_c ∈ 𝓝 (0 : ℂ) :=
    hz_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
      (by rw [show z 0 = (r₀ : ℂ) by simp [z]]; exact Metric.mem_ball_self hδ_c))
  obtain ⟨δ₀', hδ₀', hball_0⟩ := Metric.mem_nhds_iff.mp hz_nhds
  let δ₀ : ℝ := min δ₀' 1
  have hδ₀ : 0 < δ₀ := lt_min hδ₀' one_pos
  let δ₁ : ℝ := δ₀ / 2
  have hδ₁ : 0 < δ₁ := half_pos hδ₀
  have hδ₁_lt_δ₀ : δ₁ < δ₀ := half_lt_self hδ₀
  have hδ₁_pi : δ₁ < Real.pi := by
    have : δ₁ < 1 := hδ₁_lt_δ₀.trans_le (min_le_right _ _)
    linarith [Real.two_le_pi]
  have hw_ball : ∀ w ∈ Metric.ball (0 : ℂ) δ₀,
      z w ∈ Metric.ball (r₀ : ℂ) δ_c ∧ z w ∈ Metric.ball (0 : ℂ) R₀ ∧
        F (z w) ∈ Complex.slitPlane := fun w hw ↦ by
    have hw' : w ∈ Metric.ball (0 : ℂ) δ₀' :=
      Metric.ball_subset_ball (min_le_left _ _) hw
    have hzc : z w ∈ Metric.ball (r₀ : ℂ) δ_c := hball_0 hw'
    have hzs := hball_c hzc
    exact ⟨hzc, hzs.1, hzs.2⟩
  let Φ : ℂ → ℂ := fun w ↦ Complex.log (F (z w))
  have hΦ_an : AnalyticOnNhd ℂ Φ (Metric.ball (0 : ℂ) δ₀) := fun w hw ↦ by
    obtain ⟨_, hzR₀, hzslit⟩ := hw_ball w hw
    have hz_an : AnalyticAt ℂ z w :=
      analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cexp)
    exact ((hF_an _ hzR₀).comp hz_an).clog hzslit
  have hΦ0 : Φ 0 = 0 := by
    simp only [Φ, z, mul_zero, Complex.exp_zero, mul_one, hFr₀, Complex.log_one]
  let H : ℂ → ℂ := fun w ↦ f.evalAt (z w)
  let G : ℂ → ℂ := fun w ↦ ((f.evalAt r₀ : ℝ) : ℂ) * Complex.exp (Φ w)
  have hH_eq_G : ∀ w ∈ Metric.ball (0 : ℂ) δ₀, H w = G w := fun w hw ↦ by
    obtain ⟨_, _, hzslit⟩ := hw_ball w hw
    dsimp only [H, G, Φ, F]
    rw [Complex.exp_log (Complex.slitPlane_ne_zero hzslit),
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hfr₀.ne')]
  have hz_deriv : ∀ w : ℂ, HasDerivAt z (Complex.I * z w) w := fun w ↦ by
    have h := ((Complex.hasDerivAt_exp (Complex.I * w)).comp w
      ((hasDerivAt_id' w).const_mul Complex.I)).const_mul (r₀ : ℂ)
    exact h.congr_deriv (by dsimp [z]; ring)
  have hH_deriv : ∀ w ∈ Metric.ball (0 : ℂ) δ₀,
      HasDerivAt H (Complex.I * z w * (d⁄dX f).evalAt (z w)) w := fun w hw ↦ by
    obtain ⟨_, hzR₀, _⟩ := hw_ball w hw
    rw [Metric.mem_ball, dist_zero_right] at hzR₀
    simpa only [Function.comp_def, mul_comm] using
      (hf.hasDerivAt_evalAt_complex hzR₀).comp w (hz_deriv w)
  have hG_deriv : ∀ w ∈ Metric.ball (0 : ℂ) δ₀,
      HasDerivAt G (((f.evalAt r₀ : ℝ) : ℂ) * (Complex.exp (Φ w) * deriv Φ w)) w := fun w hw ↦ by
    have hΦw : HasDerivAt Φ (deriv Φ w) w := (hΦ_an w hw).differentiableAt.hasDerivAt
    simpa only [mul_comm (Complex.exp (Φ w))] using (hΦw.cexp).const_mul ((f.evalAt r₀ : ℝ) : ℂ)
  have hHG_nhds : H =ᶠ[𝓝 (0 : ℂ)] G :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀)) hH_eq_G
  have hd1_0 : deriv Φ 0 = Complex.I * (f.tiltedMean r₀ : ℂ) := by
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) δ₀ := Metric.mem_ball_self hδ₀
    have heq := (hHG_nhds.deriv_eq).symm.trans ((hH_deriv 0 h0_mem).deriv)
    rw [(hG_deriv 0 h0_mem).deriv, hΦ0, Complex.exp_zero, one_mul] at heq
    have hz0_eq : z 0 = (r₀ : ℂ) := by simp [z]
    rw [hz0_eq, evalAt_complex_ofReal] at heq
    have hfrC : ((f.evalAt r₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfr₀.ne'
    have hdiv := congrArg (· / ((f.evalAt r₀ : ℝ) : ℂ)) heq
    rw [mul_div_cancel_left₀ _ hfrC] at hdiv
    rw [hdiv, tiltedMean_def]
    push_cast
    ring
  have hd2_0 : iteratedDeriv 2 Φ 0 = -((f.tiltedVar r₀ : ℝ) : ℂ) := by
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) δ₀ := Metric.mem_ball_self hδ₀
    have hder_H : deriv H =ᶠ[𝓝 (0 : ℂ)] fun w ↦ Complex.I * z w * (d⁄dX f).evalAt (z w) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀))
        fun w hw ↦ (hH_deriv w hw).deriv
    have hder_G : deriv G =ᶠ[𝓝 (0 : ℂ)]
        fun w ↦ ((f.evalAt r₀ : ℝ) : ℂ) * (Complex.exp (Φ w) * deriv Φ w) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀))
        fun w hw ↦ (hG_deriv w hw).deriv
    have hder_H0 : HasDerivAt (fun w ↦ Complex.I * z w * (d⁄dX f).evalAt (z w))
        (-(((r₀ : ℂ) * (((d⁄dX f).evalAt r₀ : ℝ) : ℂ) +
          (r₀ : ℂ) ^ 2 * (((d⁄dX (d⁄dX f)).evalAt r₀ : ℝ) : ℂ)))) 0 := by
      have hz0_norm : ‖(r₀ : ℂ)‖ < R₀ := by
        rwa [Complex.norm_real, Real.norm_of_nonneg hr₀0.le]
      have hdz : HasDerivAt (fun w ↦ Complex.I * z w) (Complex.I * (Complex.I * z 0)) 0 :=
        (hz_deriv 0).const_mul Complex.I
      have hdf : HasDerivAt (fun w ↦ (d⁄dX f).evalAt (z w))
          ((d⁄dX (d⁄dX f)).evalAt (z 0) * (Complex.I * z 0)) 0 := by
        have hzd := (hf.derivative.hasDerivAt_evalAt_complex
          (by simpa [z] using hz0_norm)).comp 0 (hz_deriv 0)
        simpa only [Function.comp_def] using hzd
      convert hdz.mul hdf using 1
      have hz0_eq : z 0 = (r₀ : ℂ) := by simp [z]
      rw [hz0_eq, evalAt_complex_ofReal, evalAt_complex_ofReal]
      symm
      calc Complex.I * (Complex.I * (r₀ : ℂ)) * (((d⁄dX f).evalAt r₀ : ℝ) : ℂ) +
              Complex.I * (r₀ : ℂ) *
                ((((d⁄dX (d⁄dX f)).evalAt r₀ : ℝ) : ℂ) * (Complex.I * (r₀ : ℂ)))
          = Complex.I ^ 2 * ((r₀ : ℂ) * (((d⁄dX f).evalAt r₀ : ℝ) : ℂ) +
              (r₀ : ℂ) ^ 2 * (((d⁄dX (d⁄dX f)).evalAt r₀ : ℝ) : ℂ)) := by ring
        _ = -(((r₀ : ℂ) * (((d⁄dX f).evalAt r₀ : ℝ) : ℂ) +
              (r₀ : ℂ) ^ 2 * (((d⁄dX (d⁄dX f)).evalAt r₀ : ℝ) : ℂ))) := by
            rw [Complex.I_sq]; ring
    have hder_G0 : HasDerivAt (fun w ↦ ((f.evalAt r₀ : ℝ) : ℂ) * (Complex.exp (Φ w) * deriv Φ w))
        (((f.evalAt r₀ : ℝ) : ℂ) * (deriv Φ 0 * deriv Φ 0 + iteratedDeriv 2 Φ 0)) 0 := by
      have h1 : HasDerivAt (fun w ↦ Complex.exp (Φ w)) (Complex.exp (Φ 0) * deriv Φ 0) 0 :=
        ((hΦ_an 0 h0_mem).differentiableAt.hasDerivAt).cexp
      have h2 : HasDerivAt (deriv Φ) (iteratedDeriv 2 Φ 0) 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact ((hΦ_an.deriv 0 h0_mem).differentiableAt.hasDerivAt)
      convert (h1.mul h2).const_mul ((f.evalAt r₀ : ℝ) : ℂ) using 1
      rw [hΦ0, Complex.exp_zero, one_mul, one_mul]
    have hder_eq : deriv (deriv H) 0 = deriv (deriv G) 0 :=
      Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.deriv hHG_nhds)
    have heq_LHS : deriv (deriv H) 0 = -(((r₀ : ℂ) * (((d⁄dX f).evalAt r₀ : ℝ) : ℂ) +
        (r₀ : ℂ) ^ 2 * (((d⁄dX (d⁄dX f)).evalAt r₀ : ℝ) : ℂ))) :=
      (hder_H.deriv_eq).trans hder_H0.deriv
    have heq_RHS : deriv (deriv G) 0 =
        ((f.evalAt r₀ : ℝ) : ℂ) * (deriv Φ 0 * deriv Φ 0 + iteratedDeriv 2 Φ 0) :=
      (hder_G.deriv_eq).trans hder_G0.deriv
    have hfrC : ((f.evalAt r₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfr₀.ne'
    have hdiv := congrArg (· / ((f.evalAt r₀ : ℝ) : ℂ))
      (heq_RHS.symm.trans (hder_eq.symm.trans heq_LHS))
    rw [mul_div_cancel_left₀ _ hfrC, hd1_0] at hdiv
    have hsub := congrArg (· -
      (Complex.I * (f.tiltedMean r₀ : ℂ)) * (Complex.I * (f.tiltedMean r₀ : ℂ))) hdiv
    rw [add_sub_cancel_left] at hsub
    rw [hsub, tiltedVar_def]
    push_cast
    linear_combination -((f.tiltedMean r₀ : ℂ) ^ 2) * Complex.I_sq
  have hIcc_sub : ∀ t ∈ Set.Icc (-δ₁) δ₁, (t : ℂ) ∈ Metric.ball (0 : ℂ) δ₀ := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.mpr ht).trans_lt hδ₁_lt_δ₀
  have hcont_d3 : ContinuousOn (fun t : ℝ ↦ ‖iteratedDeriv 3 Φ (t : ℂ)‖) (Set.Icc (-δ₁) δ₁) := by
    have han3 : AnalyticOnNhd ℂ (iteratedDeriv 3 Φ) (Metric.ball (0 : ℂ) δ₀) := by
      rw [iteratedDeriv_eq_iterate]
      exact hΦ_an.iterated_deriv 3
    exact continuous_norm.comp_continuousOn
      (han3.continuousOn.comp Complex.continuous_ofReal.continuousOn hIcc_sub)
  obtain ⟨tmax, _, htmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, neg_nonpos.mpr hδ₁.le, hδ₁.le⟩ hcont_d3
  let M₃ : ℝ := ‖iteratedDeriv 3 Φ (tmax : ℂ)‖
  have hM₃_nonneg : 0 ≤ M₃ := norm_nonneg _
  have hM₃_bound : ∀ t ∈ Set.Icc (-δ₁) δ₁, ‖iteratedDeriv 3 Φ (t : ℂ)‖ ≤ M₃ :=
    fun t ht ↦ htmax ht
  refine ⟨δ₁, M₃, hδ₁, hδ₁_pi, hM₃_nonneg, fun θ hθ ↦ ?_⟩
  have hθ_ball : (θ : ℂ) ∈ Metric.ball (0 : ℂ) δ₀ := hIcc_sub θ hθ
  have hΦθ_eq : H (θ : ℂ) = G (θ : ℂ) := hH_eq_G (θ : ℂ) hθ_ball
  refine ⟨?_, ?_⟩
  · dsimp only [H, G, Φ, F, z] at hΦθ_eq
    conv_lhs => rw [hΦθ_eq]
    exact congrArg (fun w ↦ ((f.evalAt r₀ : ℝ) : ℂ) * Complex.exp w) (by ring)
  · let T : ℝ → ℂ := fun t ↦ Φ (t : ℂ) + ((θ : ℂ) - t) * deriv Φ t +
      (((θ : ℂ) - t) ^ 2 / 2) * iteratedDeriv 2 Φ t
    have hT_deriv : ∀ t ∈ Set.Icc (min 0 θ) (max 0 θ),
        HasDerivAt T ((((θ : ℂ) - t) ^ 2 / 2) * iteratedDeriv 3 Φ t) t := fun t ht ↦ by
      have htIcc : t ∈ Set.Icc (-δ₁) δ₁ := Set.Icc_subset_Icc
        (le_min (neg_nonpos.mpr hδ₁.le) hθ.1) (max_le hδ₁.le hθ.2) ht
      have htB : (t : ℂ) ∈ Metric.ball (0 : ℂ) δ₀ := hIcc_sub t htIcc
      have h1 : HasDerivAt (fun s : ℝ ↦ Φ (s : ℂ)) (deriv Φ t) t :=
        ((hΦ_an _ htB).differentiableAt.hasDerivAt).comp_ofReal
      have h2 : HasDerivAt (fun s : ℝ ↦ deriv Φ s) (iteratedDeriv 2 Φ t) t := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact ((hΦ_an.deriv _ htB).differentiableAt.hasDerivAt).comp_ofReal
      have h3 : HasDerivAt (fun s : ℝ ↦ iteratedDeriv 2 Φ s) (iteratedDeriv 3 Φ t) t := by
        have han2 : AnalyticOnNhd ℂ (iteratedDeriv 2 Φ) (Metric.ball (0 : ℂ) δ₀) := by
          rw [iteratedDeriv_eq_iterate]
          exact hΦ_an.iterated_deriv 2
        have h3' : HasDerivAt (fun s : ℝ ↦ iteratedDeriv 2 Φ s)
            (deriv (iteratedDeriv 2 Φ) t) t :=
          ((han2 _ htB).differentiableAt.hasDerivAt).comp_ofReal
        simpa only [← iteratedDeriv_succ] using h3'
      have hsub : HasDerivAt (fun u : ℝ ↦ (θ : ℂ) - u) (-1) t := by
        simpa only [zero_sub, Complex.ofReal_one] using
          (hasDerivAt_const t (θ : ℂ)).fun_sub (hasDerivAt_id' t).ofReal_comp
      convert (h1.fun_add (hsub.mul h2)).fun_add (((hsub.fun_pow 2).div_const 2).mul h3) using 1
      ring
    have hmvt := (convex_Icc (min 0 θ) (max 0 θ)).norm_image_sub_le_of_norm_deriv_le
      (C := M₃ * |θ| ^ 2) (fun t ht ↦ (hT_deriv t ht).differentiableAt)
      (fun t ht ↦ by
        rw [(hT_deriv t ht).deriv, norm_mul, norm_div, norm_pow, Complex.norm_ofNat,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have ht1 : |θ - t| ≤ |θ| := by
          rcases le_total 0 θ with h | h
          · simp only [min_eq_left h, max_eq_right h] at ht
            rw [abs_of_nonneg h, abs_le]; exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
          · simp only [min_eq_right h, max_eq_left h] at ht
            rw [abs_of_nonpos h, abs_le]; exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
        have ht2 : t ∈ Set.Icc (-δ₁) δ₁ := Set.Icc_subset_Icc
          (le_min (neg_nonpos.mpr hδ₁.le) hθ.1) (max_le hδ₁.le hθ.2) ht
        have h1 := mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht1 2)
          zero_le_two) (hM₃_bound t ht2) (norm_nonneg _) (by positivity)
        nlinarith [sq_nonneg |θ|])
      ⟨min_le_left 0 θ, le_max_left 0 θ⟩ ⟨min_le_right 0 θ, le_max_right 0 θ⟩
    have hTθ : T θ = Φ (θ : ℂ) := by simp [T]
    have hT0 : T 0 = Complex.I * (θ : ℂ) * (f.tiltedMean r₀ : ℂ) -
        (θ : ℂ) ^ 2 * (f.tiltedVar r₀ : ℂ) / 2 := by
      simp only [T, Complex.ofReal_zero, sub_zero, hΦ0, zero_add, hd1_0, hd2_0]
      ring
    simp only [sub_zero] at hmvt
    rw [hTθ, hT0, Real.norm_eq_abs] at hmvt
    exact hmvt.trans_eq (by ring)

private lemma tendsto_sqrt_mul_exp_neg_rpow_one_fifth {Q : ℕ} (hQ : 0 < Q) {b c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℕ ↦ Real.sqrt (((Q * m + 1 : ℕ) : ℝ) * b) *
      Real.exp (-c * ((Q * m + 1 : ℕ) : ℝ) ^ (1 / 5 : ℝ))) atTop (𝓝 0) := by
  have hN : Tendsto (fun m : ℕ ↦ ((Q * m + 1 : ℕ) : ℝ)) atTop atTop := by
    have hm : Tendsto (fun m : ℕ ↦ (Q : ℝ) * (m : ℝ) + 1) atTop atTop :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
        (Nat.cast_pos.mpr hQ)).atTop_add tendsto_const_nhds
    exact hm.congr fun m ↦ by push_cast; rfl
  have hy : Tendsto (fun m : ℕ ↦ (((Q * m + 1 : ℕ) : ℝ)) ^ (1 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp hN
  have hcore := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5 / 2 : ℝ) c hc).comp hy).const_mul
    (Real.sqrt b)
  rw [mul_zero] at hcore
  refine hcore.congr' ?_
  filter_upwards with m
  have hx_pos : (0 : ℝ) < ((Q * m + 1 : ℕ) : ℝ) := by positivity
  rw [Function.comp_apply, Real.sqrt_mul hx_pos.le, mul_comm (Real.sqrt _) (Real.sqrt b),
    ← mul_assoc, Real.sqrt_eq_rpow ((Q * m + 1 : ℕ) : ℝ), ← Real.rpow_mul hx_pos.le]
  norm_num

private lemma tendsto_sqrt_mul_pow_atTop {Q : ℕ} (hQ : 0 < Q) {b η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η < 1) :
    Tendsto (fun m : ℕ ↦ Real.sqrt (((Q * m + 1 : ℕ) : ℝ) * b) * η ^ (Q * m + 1)) atTop (𝓝 0) := by
  rcases hη0.eq_or_lt with rfl | hη_pos
  · exact tendsto_const_nhds.congr fun m ↦ by simp [zero_pow (Nat.succ_ne_zero _)]
  have hN : Tendsto (fun m : ℕ ↦ ((Q * m + 1 : ℕ) : ℝ)) atTop atTop := by
    have hm : Tendsto (fun m : ℕ ↦ (Q : ℝ) * (m : ℝ) + 1) atTop atTop :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
        (Nat.cast_pos.mpr hQ)).atTop_add tendsto_const_nhds
    exact hm.congr fun m ↦ by push_cast; rfl
  have hc : 0 < -Real.log η := neg_pos.mpr (Real.log_neg hη_pos hη1)
  have hcore := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2 : ℝ) (-Real.log η) hc).comp
    hN).const_mul (Real.sqrt b)
  rw [mul_zero] at hcore
  refine hcore.congr' ?_
  filter_upwards with m
  have hx_pos : (0 : ℝ) < ((Q * m + 1 : ℕ) : ℝ) := by positivity
  rw [Function.comp_apply, Real.sqrt_mul hx_pos.le, Real.sqrt_eq_rpow ((Q * m + 1 : ℕ) : ℝ),
    neg_neg, ← Real.rpow_def_of_pos hη_pos, Real.rpow_natCast]
  ring

end OtterMeirMoonProof

/-! ### The Otter–Meir–Moon Theorem -/

section OtterMeirMoonTheorem

/-- **Coefficient vanishing off the residue class `1 mod Q_ψ`**: whenever `0 < ψ.coeffPeriod` and
`¬ ψ.coeffPeriod ∣ m`, `[X^(m + 1)] lagrangeSeries ψ hψ₀ = 0`. -/
theorem coeff_lagrangeSeries_eq_zero_of_not_dvd {R : Type*} [CommRing R] [Algebra ℚ R]
    (ψ : R⟦X⟧) (hψ₀ : IsUnit (constantCoeff ψ)) (hQ : 0 < ψ.coeffPeriod)
    {m : ℕ} (hm : ¬ ψ.coeffPeriod ∣ m) :
    coeff (m + 1) (lagrangeSeries ψ hψ₀) = 0 := by
  have hpow : ψ ^ (m + 1) =
      (PowerSeries.expand ψ.coeffPeriod hQ.ne' (cartier R ψ.coeffPeriod 0 ψ)) ^ (m + 1) := by
    rw [expand_cartier_coeffPeriod ψ hQ]
  rw [coeff_succ_lagrangeSeries, hpow, ← map_pow, coeff_expand, ite_eq_right hm, mul_zero]

/-- **Coefficient vanishing off `n ≡ 1 [MOD Q_ψ]`**: if `0 < ψ.coeffPeriod` and either `n = 0` or
`¬ n ≡ 1 [MOD ψ.coeffPeriod]`, then `[X^n] lagrangeSeries ψ hψ₀ = 0`. -/
theorem coeff_lagrangeSeries_eq_zero_of_not_modEq {R : Type*} [CommRing R] [Algebra ℚ R]
    (ψ : R⟦X⟧) (hψ₀ : IsUnit (constantCoeff ψ)) (hQ : 0 < ψ.coeffPeriod)
    {n : ℕ} (hn : n = 0 ∨ ¬ n ≡ 1 [MOD ψ.coeffPeriod]) :
    coeff n (lagrangeSeries ψ hψ₀) = 0 := by
  rcases hn with rfl | hmod
  · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_lagrangeSeries]
  · cases n with
    | zero => rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_lagrangeSeries]
    | succ m =>
      refine coeff_lagrangeSeries_eq_zero_of_not_dvd ψ hψ₀ hQ fun hdvd ↦ hmod ?_
      exact (Nat.modEq_iff_dvd.mpr
        (by simpa using Int.natCast_dvd_natCast.mpr hdvd :
          ((ψ.coeffPeriod : ℤ) ∣ ((m + 1 : ℕ) : ℤ) - 1))).symm

private lemma exists_gt_ofReal_le_radius_aux {f : ℝ⟦X⟧} {t : ℝ} (ht : ENNReal.ofReal t < f.radius) :
    ∃ s : ℝ, t < s ∧ ENNReal.ofReal s ≤ f.radius := by
  rcases eq_or_ne f.radius ⊤ with htop | hfin
  · exact ⟨t + 1, lt_add_one t, htop ▸ le_top⟩
  · have hpos : 0 < f.radius.toReal := ENNReal.toReal_pos ((zero_le.trans_lt ht).ne') hfin
    refine ⟨f.radius.toReal, ?_, (ENNReal.ofReal_toReal hfin).le⟩
    rw [← ENNReal.ofReal_lt_ofReal_iff hpos, ENNReal.ofReal_toReal hfin]
    exact ht

/-- **Otter–Meir–Moon asymptotic formula (periodic subsequence form)**: if `ψ : ℝ⟦X⟧` has
nonnegative coefficients, invertible constant term `hψ₀`, and interior apex `τ > 0` with
`ENNReal.ofReal τ < ψ.radius` and `ψ.tiltedMean τ = 1`, then along `n = Q_ψ * m + 1` as
`m → ∞`, `[X^(Q_ψ * m + 1)] lagrangeSeries ψ hψ₀ ~`
`Q_ψ / √(2π ψ.tiltedVar τ) * (ψ(τ)^(Q_ψ * m + 1) / τ^(Q_ψ * m)) / (Q_ψ * m + 1)^(3/2)`. -/
theorem isEquivalent_coeff_lagrangeSeries_subseq {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : ENNReal.ofReal τ < ψ.radius) (hmean : ψ.tiltedMean τ = 1) :
    (fun m : ℕ ↦ coeff (ψ.coeffPeriod * m + 1) (lagrangeSeries ψ hψ₀)) ~[atTop] fun m : ℕ ↦
      (ψ.coeffPeriod : ℝ) / Real.sqrt (2 * Real.pi * ψ.tiltedVar τ) *
        (ψ.evalAt τ ^ (ψ.coeffPeriod * m + 1) / τ ^ (ψ.coeffPeriod * m)) /
        (((ψ.coeffPeriod * m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
  obtain ⟨R₀, hτR₀, hR₀_rad⟩ := exists_gt_ofReal_le_radius_aux hτ
  have hψ_disc : ψ.OnOpenDisc R₀ := onOpenDisc_of_ofReal_le_radius hR₀_rad
  have htwo : HasTwoPosCoeffs ψ := hasTwoPosCoeffs_of_tiltedMean_eq hψ₀ hψ_disc hτ0 hτR₀ hmean
  have h0 : 0 < coeff 0 ψ := coeff_zero_pos_of_isUnit hψ₀
  have hQ : 0 < ψ.coeffPeriod := by
    rw [coeffPeriod_pos_iff]
    obtain ⟨_, i, j, hij, hi, hj⟩ := hasTwoPosCoeffs_iff.mp htwo
    rcases eq_or_ne i 0 with rfl | hi0
    · exact ⟨j, Nat.pos_of_ne_zero hij.symm, hj.ne'⟩
    · exact ⟨i, Nat.pos_of_ne_zero hi0, hi.ne'⟩
  have hψτ_pos : 0 < ψ.evalAt τ := evalAt_pos_of_hasTwoPosCoeffs hψ_disc hτ0 hτR₀
  have hvarτ_pos : 0 < ψ.tiltedVar τ := tiltedVar_pos_of_hasTwoPosCoeffs hψ_disc hτ0 hτR₀
  set Q : ℕ := ψ.coeffPeriod
  set ψ₁ : ℝ⟦X⟧ := cartier ℝ Q 0 ψ
  have hψ₁_nonneg : HasNonnegCoeffs ψ₁ := instHasNonnegCoeffsCartier ψ Q 0
  have hψ₁_two : HasTwoPosCoeffs ψ₁ := hasTwoPosCoeffs_cartier_coeffPeriod h0 hQ
  have hψ₁_Q : ψ₁.coeffPeriod = 1 := coeffPeriod_cartier_coeffPeriod_eq_one ψ hQ
  have hψ₁_0 : 0 < coeff 0 ψ₁ := by simpa [ψ₁] using h0
  set R₁ : ℝ := R₀ ^ Q
  set r₀ : ℝ := τ ^ Q
  have hR₀_pos : 0 < R₀ := hτ0.trans hτR₀
  have hr₀0 : 0 < r₀ := pow_pos hτ0 Q
  have hr₀R₁ : r₀ < R₁ := pow_lt_pow_left₀ hτR₀ hτ0.le hQ.ne'
  have hr₀_abs : |r₀| < R₁ := by rwa [abs_of_pos hr₀0]
  have hψ₁_disc : ψ₁.OnOpenDisc R₁ := hψ_disc.cartier hR₀_pos hQ 0
  have hψ₁_r₀_pos : 0 < ψ₁.evalAt r₀ := by
    rw [evalAt_cartier_coeffPeriod_pow_real hR₀_pos hψ_disc hQ (by rwa [abs_of_pos hτ0])]
    exact hψτ_pos
  have hmean₁ : ψ₁.tiltedMean r₀ = 1 / Q := by
    rw [tiltedMean_cartier_coeffPeriod_pow hR₀_pos hψ_disc hQ hτ0 hτR₀, hmean]
  have hvar₁_eq : ψ₁.tiltedVar r₀ = ψ.tiltedVar τ / (Q : ℝ) ^ 2 :=
    tiltedVar_cartier_coeffPeriod_pow hR₀_pos hψ_disc hQ hτ0 hτR₀
  have hvar₁_pos : 0 < ψ₁.tiltedVar r₀ := by rw [hvar₁_eq]; positivity
  let N : ℕ → ℕ := fun m ↦ Q * m + 1
  let f : ℕ → ℝ⟦X⟧ := fun m ↦ ψ₁ ^ (N m)
  let θ₀ : ℕ → ℝ := fun m ↦ ((N m : ℝ)) ^ (-(2 / 5 : ℝ))
  have hN_ge : ∀ m : ℕ, (1 : ℝ) ≤ (N m : ℝ) := fun m ↦ by
    dsimp only [N]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hN_tend : Tendsto (fun m : ℕ ↦ (N m : ℝ)) atTop atTop := by
    have hm : Tendsto (fun m : ℕ ↦ (Q : ℝ) * (m : ℝ) + 1) atTop atTop :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
        (Nat.cast_pos.mpr hQ)).atTop_add tendsto_const_nhds
    exact hm.congr fun m ↦ by dsimp only [N]; push_cast; rfl
  obtain ⟨δ₁, M₃, hδ₁, hδ₁_pi, hM₃_nn, hquad⟩ :=
    exists_quad_taylor_bound_on_circle hψ₁_disc hr₀0 hr₀R₁ hψ₁_r₀_pos
  have hdisc_seq : ∀ᶠ m in atTop, (f m).OnOpenDisc R₁ :=
    Eventually.of_forall fun m ↦ hψ₁_disc.pow (N m)
  have hfr_seq : ∀ᶠ m in atTop, 0 < (f m).evalAt r₀ := Eventually.of_forall fun m ↦ by
    dsimp only [f]
    rw [evalAt_pow_real_of_onOpenDisc hψ₁_disc hr₀_abs (N m)]
    exact pow_pos hψ₁_r₀_pos (N m)
  have hb0_seq : ∀ᶠ m in atTop, 0 < (f m).tiltedVar r₀ := Eventually.of_forall fun m ↦ by
    dsimp only [f]
    rw [tiltedVar_pow_real hψ₁_disc hr₀0 hr₀R₁ hψ₁_r₀_pos.ne' (N m)]
    exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hvar₁_pos
  have hθpos : ∀ᶠ m in atTop, 0 < θ₀ m :=
    Eventually.of_forall fun m ↦ Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (hN_ge m)) _
  have hθpi : ∀ᶠ m in atTop, θ₀ m < Real.pi := Eventually.of_forall fun m ↦ by
    have hle1 : θ₀ m ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hN_ge m) (by norm_num)
    linarith [Real.two_le_pi]
  have hscale : Tendsto (fun m ↦ θ₀ m * Real.sqrt ((f m).tiltedVar r₀)) atTop atTop := by
    have hcore :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hN_tend).atTop_mul_const
        (Real.sqrt_pos.mpr hvar₁_pos)
    refine hcore.congr fun m ↦ ?_
    dsimp only [Function.comp_apply, f, θ₀]
    rw [tiltedVar_pow_real hψ₁_disc hr₀0 hr₀R₁ hψ₁_r₀_pos.ne' (N m),
      Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow (N m : ℝ), ← mul_assoc,
      ← Real.rpow_add (lt_of_lt_of_le zero_lt_one (hN_ge m))]
    norm_num
  have hloc : ∀ ε > 0, ∀ᶠ m in atTop, ∀ θ : ℝ, |θ| ≤ θ₀ m →
      ‖(f m).evalAt ((r₀ : ℂ) * Complex.exp (Complex.I * θ)) /
        ((((f m).evalAt r₀ : ℝ) : ℂ) * Complex.exp (Complex.I * θ *
          ((f m).tiltedMean r₀ : ℂ) - (θ : ℂ) ^ 2 * ((f m).tiltedVar r₀ : ℂ) / 2)) - 1‖ ≤ ε := by
    intro ε hε
    have hδ_ev : ∀ᶠ m : ℕ in atTop, θ₀ m ≤ δ₁ :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp
        hN_tend).eventually_le_const hδ₁
    have hrem_tend : Tendsto (fun m : ℕ ↦ M₃ * ((N m : ℝ)) ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp hN_tend).const_mul M₃
    filter_upwards [hδ_ev,
      hrem_tend.eventually (Metric.ball_mem_nhds 0 (lt_min one_pos (half_pos hε)))] with
      m hmδ hball θ hθ
    have hθ_Icc : θ ∈ Set.Icc (-δ₁) δ₁ := abs_le.mp (hθ.trans hmδ)
    obtain ⟨heq, hrem⟩ := hquad θ hθ_Icc
    set err : ℂ := Complex.log (ψ₁.evalAt ((r₀ : ℂ) * Complex.exp (Complex.I * θ)) /
      ((ψ₁.evalAt r₀ : ℝ) : ℂ)) - (Complex.I * (θ : ℂ) * (ψ₁.tiltedMean r₀ : ℂ) -
        (θ : ℂ) ^ 2 * (ψ₁.tiltedVar r₀ : ℂ) / 2)
    have hratio : (f m).evalAt ((r₀ : ℂ) * Complex.exp (Complex.I * θ)) /
        ((((f m).evalAt r₀ : ℝ) : ℂ) * Complex.exp (Complex.I * θ *
          ((f m).tiltedMean r₀ : ℂ) - (θ : ℂ) ^ 2 * ((f m).tiltedVar r₀ : ℂ) / 2)) =
        Complex.exp (((N m : ℝ) : ℂ) * err) := by
      dsimp only [f]
      rw [evalAt_pow_of_onOpenDisc hψ₁_disc (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀0.le,
          Complex.norm_exp_I_mul_ofReal, mul_one]; exact hr₀R₁) (N m),
        evalAt_pow_real_of_onOpenDisc hψ₁_disc hr₀_abs (N m),
        tiltedMean_pow_real hψ₁_disc hr₀_abs hψ₁_r₀_pos.ne' (N m),
        tiltedVar_pow_real hψ₁_disc hr₀0 hr₀R₁ hψ₁_r₀_pos.ne' (N m), heq, mul_pow,
        Complex.ofReal_pow, ← Complex.exp_natCast_mul]
      have hne : ((ψ₁.evalAt r₀ : ℝ) : ℂ) ^ N m *
          Complex.exp (((N m : ℕ) : ℂ) * (Complex.I * (θ : ℂ) * (ψ₁.tiltedMean r₀ : ℂ) -
            (θ : ℂ) ^ 2 * (ψ₁.tiltedVar r₀ : ℂ) / 2)) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hψ₁_r₀_pos.ne'))
          (Complex.exp_ne_zero _)
      rw [show Complex.exp (((N m : ℕ) : ℂ) * (Complex.I * (θ : ℂ) * (ψ₁.tiltedMean r₀ : ℂ) -
          (θ : ℂ) ^ 2 * (ψ₁.tiltedVar r₀ : ℂ) / 2 + err)) =
          Complex.exp (((N m : ℕ) : ℂ) * (Complex.I * (θ : ℂ) * (ψ₁.tiltedMean r₀ : ℂ) -
            (θ : ℂ) ^ 2 * (ψ₁.tiltedVar r₀ : ℂ) / 2)) *
            Complex.exp (((N m : ℕ) : ℂ) * err) by rw [← Complex.exp_add]; congr 1; ring,
        ← mul_assoc]
      have harg : (Complex.I * (θ : ℂ) * (((N m : ℝ) * ψ₁.tiltedMean r₀ : ℝ) : ℂ) -
          (θ : ℂ) ^ 2 * (((N m : ℝ) * ψ₁.tiltedVar r₀ : ℝ) : ℂ) / 2) =
          ((N m : ℕ) : ℂ) * (Complex.I * (θ : ℂ) * (ψ₁.tiltedMean r₀ : ℂ) -
            (θ : ℂ) ^ 2 * (ψ₁.tiltedVar r₀ : ℂ) / 2) := by
        push_cast; ring
      rw [harg, mul_div_cancel_left₀ _ hne, Complex.ofReal_natCast]
    have hN_nonneg : 0 ≤ ((N m : ℝ)) := by positivity
    have hbound : ‖((N m : ℝ) : ℂ) * err‖ ≤ M₃ * ((N m : ℝ)) ^ (-(1 / 5 : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hN_nonneg]
      have hpow : |θ| ^ 3 ≤ ((N m : ℝ)) ^ (-(6 / 5 : ℝ)) := by
        have h1 : |θ| ^ 3 ≤ (θ₀ m) ^ 3 := pow_le_pow_left₀ (abs_nonneg θ) hθ 3
        refine h1.trans_eq ?_
        dsimp only [θ₀]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_nonneg]
        norm_num
      have hm1 : (N m : ℝ) * ‖err‖ ≤ (N m : ℝ) * (M₃ * (N m : ℝ) ^ (-(6 / 5 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hrem.trans (mul_le_mul_of_nonneg_left hpow hM₃_nn)) hN_nonneg
      refine hm1.trans_eq ?_
      rw [mul_left_comm, ← Real.rpow_one_add' hN_nonneg (by norm_num : (1 : ℝ) + -(6 / 5 : ℝ) ≠ 0)]
      norm_num
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hM₃_nn (Real.rpow_nonneg hN_nonneg _))]
      at hball
    rw [hratio]
    exact (Complex.norm_exp_sub_one_le (hbound.trans (lt_min_iff.mp hball).1.le)).trans
      (by linarith [hbound, (lt_min_iff.mp hball).2])
  have hdec : ∀ ε > 0, ∀ᶠ m in atTop, ∀ θ : ℝ, θ₀ m ≤ |θ| → |θ| ≤ Real.pi →
      Real.sqrt ((f m).tiltedVar r₀) *
        ‖(f m).evalAt ((r₀ : ℂ) * Complex.exp (Complex.I * θ))‖ ≤ ε * (f m).evalAt r₀ := by
    intro ε hε
    let δ₂ : ℝ := min δ₁ (ψ₁.tiltedVar r₀ / (4 * M₃ + 1))
    have hδ₂_pos : 0 < δ₂ := lt_min hδ₁ (div_pos hvar₁_pos (by linarith))
    have hδ₂_le_δ₁ : δ₂ ≤ δ₁ := min_le_left _ _
    have hδ₂_le_pi : δ₂ ≤ Real.pi := hδ₂_le_δ₁.trans hδ₁_pi.le
    let K : Set ℝ := Set.Icc (-Real.pi) (-δ₂) ∪ Set.Icc δ₂ Real.pi
    have hK_comp : IsCompact K := isCompact_Icc.union isCompact_Icc
    have hK_ne : K.Nonempty := ⟨Real.pi, Or.inr ⟨hδ₂_le_pi, le_rfl⟩⟩
    have hnorm_cont : ContinuousOn
        (fun θ : ℝ ↦ ‖ψ₁.evalAt ((r₀ : ℂ) * Complex.exp (Complex.I * θ))‖ / ψ₁.evalAt r₀) K :=
      ((hψ₁_disc.continuous_evalAt_circle hr₀0.le hr₀R₁).norm.div_const _).continuousOn
    obtain ⟨θmax, hθmax_mem, hθmax⟩ := hK_comp.exists_isMaxOn hK_ne hnorm_cont
    let η : ℝ := ‖ψ₁.evalAt ((r₀ : ℂ) * Complex.exp (Complex.I * θmax))‖ / ψ₁.evalAt r₀
    have hη_nonneg : 0 ≤ η := div_nonneg (norm_nonneg _) hψ₁_r₀_pos.le
    have hθmax_ne : θmax ≠ 0 := by
      rcases hθmax_mem with hL | hR
      · linarith [hL.2]
      · linarith [hR.1]
    have hθmax_abs : |θmax| ≤ Real.pi := by
      rcases hθmax_mem with hL | hR
      · exact abs_le.mpr ⟨hL.1, by linarith [hL.2, hδ₂_pos]⟩
      · exact abs_le.mpr ⟨by linarith [hR.1, hδ₂_pos], hR.2⟩
    have hη_lt_one : η < 1 := (div_lt_one hψ₁_r₀_pos).mpr
      (norm_evalAt_complex_lt_of_coeffPeriod_eq_one hψ₁_disc hr₀0 hr₀R₁ hψ₁_0 hψ₁_Q
        hθmax_ne hθmax_abs)
    have hδ_ev : ∀ᶠ m : ℕ in atTop, θ₀ m ≤ δ₂ :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp hN_tend).eventually_le_const
        hδ₂_pos
    have hnear_tend := tendsto_sqrt_mul_exp_neg_rpow_one_fifth hQ (b := ψ₁.tiltedVar r₀)
      (div_pos hvar₁_pos (by norm_num : (0 : ℝ) < 4))
    have hfar_tend := tendsto_sqrt_mul_pow_atTop hQ (b := ψ₁.tiltedVar r₀) hη_nonneg hη_lt_one
    filter_upwards [hδ_ev, hnear_tend.eventually_le_const hε, hfar_tend.eventually_le_const hε]
      with m _ hnear hfar θ hθ₀ hθpi
    have hpow_norm :
        ‖(f m).evalAt ((r₀ : ℂ) * Complex.exp (Complex.I * θ))‖ / (f m).evalAt r₀ =
          (‖ψ₁.evalAt ((r₀ : ℂ) * Complex.exp (Complex.I * θ))‖ / ψ₁.evalAt r₀) ^ N m := by
      dsimp only [f]
      rw [evalAt_pow_of_onOpenDisc hψ₁_disc (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀0.le,
          Complex.norm_exp_I_mul_ofReal, mul_one]; exact hr₀R₁) (N m),
        evalAt_pow_real_of_onOpenDisc hψ₁_disc hr₀_abs (N m), norm_pow, div_pow]
    have hvar_eq : (f m).tiltedVar r₀ = ((N m : ℕ) : ℝ) * ψ₁.tiltedVar r₀ :=
      tiltedVar_pow_real hψ₁_disc hr₀0 hr₀R₁ hψ₁_r₀_pos.ne' (N m)
    have hf_pos : 0 < (f m).evalAt r₀ := by
      dsimp only [f]
      rw [evalAt_pow_real_of_onOpenDisc hψ₁_disc hr₀_abs (N m)]
      exact pow_pos hψ₁_r₀_pos (N m)
    rw [← div_le_iff₀ hf_pos, mul_div_assoc, hpow_norm, hvar_eq]
    by_cases hle : |θ| ≤ δ₂
    · have hθ_Icc : θ ∈ Set.Icc (-δ₁) δ₁ := abs_le.mp (hle.trans hδ₂_le_δ₁)
      obtain ⟨heq, hrem⟩ := hquad θ hθ_Icc
      set err : ℂ := Complex.log (ψ₁.evalAt ((r₀ : ℂ) * Complex.exp (Complex.I * θ)) /
        ((ψ₁.evalAt r₀ : ℝ) : ℂ)) - (Complex.I * (θ : ℂ) * (ψ₁.tiltedMean r₀ : ℂ) -
          (θ : ℂ) ^ 2 * (ψ₁.tiltedVar r₀ : ℂ) / 2)
      have hratio_u : ‖ψ₁.evalAt ((r₀ : ℂ) * Complex.exp (Complex.I * θ))‖ / ψ₁.evalAt r₀ =
          Real.exp (-((ψ₁.tiltedVar r₀) * θ ^ 2 / 2) + err.re) := by
        rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hψ₁_r₀_pos.le,
          Complex.norm_exp, mul_div_cancel_left₀ _ hψ₁_r₀_pos.ne']
        congr 1
        rw [sq]
        simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re]
        ring
      have hre_le : err.re ≤ M₃ * |θ| ^ 3 :=
        (Complex.re_le_norm err).trans hrem
      have hM₃_mul : M₃ * |θ| ≤ ψ₁.tiltedVar r₀ / 4 := by
        have h1 : M₃ * |θ| ≤ M₃ * δ₂ := mul_le_mul_of_nonneg_left hle hM₃_nn
        have h2 : δ₂ ≤ ψ₁.tiltedVar r₀ / (4 * M₃ + 1) := min_le_right _ _
        calc M₃ * |θ| ≤ M₃ * δ₂ := h1
          _ ≤ M₃ * (ψ₁.tiltedVar r₀ / (4 * M₃ + 1)) := mul_le_mul_of_nonneg_left h2 hM₃_nn
          _ = (M₃ / (4 * M₃ + 1)) * ψ₁.tiltedVar r₀ := by ring
          _ ≤ (1 / 4 : ℝ) * ψ₁.tiltedVar r₀ := by
              refine mul_le_mul_of_nonneg_right ?_ hvar₁_pos.le
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]
              linarith
          _ = ψ₁.tiltedVar r₀ / 4 := by ring
      have hquad_re : -(ψ₁.tiltedVar r₀ * θ ^ 2 / 2) + err.re ≤ -(ψ₁.tiltedVar r₀ / 4) * θ ^ 2 := by
        have hcub : M₃ * |θ| ^ 3 = (M₃ * |θ|) * θ ^ 2 := by rw [pow_succ', sq_abs]; ring
        nlinarith [sq_nonneg θ, hre_le, hM₃_mul, hcub]
      have hpow_le : (‖ψ₁.evalAt ((r₀ : ℂ) * Complex.exp (Complex.I * θ))‖ / ψ₁.evalAt r₀) ^ N m ≤
          Real.exp (-(ψ₁.tiltedVar r₀ / 4) * ((N m : ℕ) : ℝ) ^ (1 / 5 : ℝ)) := by
        rw [hratio_u, ← Real.exp_natCast_mul]
        refine Real.exp_le_exp.mpr ?_
        have h1 : ((N m : ℕ) : ℝ) * (-(ψ₁.tiltedVar r₀ * θ ^ 2 / 2) + err.re) ≤
            ((N m : ℕ) : ℝ) * (-(ψ₁.tiltedVar r₀ / 4) * θ ^ 2) :=
          mul_le_mul_of_nonneg_left hquad_re (Nat.cast_nonneg _)
        refine h1.trans ?_
        have hθ_sq : ((N m : ℝ)) ^ (-(4 / 5 : ℝ)) ≤ θ ^ 2 := by
          have h1' : (θ₀ m) ^ 2 ≤ θ ^ 2 := by
            rw [← sq_abs θ]
            exact pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) hθ₀ 2
          refine h1'.trans_eq' ?_
          dsimp only [θ₀]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
          norm_num
        have hNθ : ((N m : ℝ)) ^ (1 / 5 : ℝ) ≤ ((N m : ℕ) : ℝ) * θ ^ 2 := by
          have := mul_le_mul_of_nonneg_left hθ_sq (by positivity : (0 : ℝ) ≤ (N m : ℝ))
          refine this.trans_eq' ?_
          rw [← Real.rpow_one_add' (Nat.cast_nonneg _) (by norm_num : (1 : ℝ) + -(4 / 5 : ℝ) ≠ 0)]
          norm_num
        nlinarith
      exact (mul_le_mul_of_nonneg_left hpow_le (Real.sqrt_nonneg _)).trans hnear
    · push Not at hle
      have hθK : θ ∈ K := by
        rcases le_total 0 θ with h | h
        · rw [abs_of_nonneg h] at hle hθpi; exact Or.inr ⟨hle.le, hθpi⟩
        · rw [abs_of_nonpos h] at hle hθpi; exact Or.inl ⟨by linarith, by linarith⟩
      have hle_η : ‖ψ₁.evalAt ((r₀ : ℂ) * Complex.exp (Complex.I * θ))‖ / ψ₁.evalAt r₀ ≤ η :=
        hθmax hθK
      have hpow_le : (‖ψ₁.evalAt ((r₀ : ℂ) * Complex.exp (Complex.I * θ))‖ / ψ₁.evalAt r₀) ^ N m ≤
          η ^ N m :=
        pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hψ₁_r₀_pos.le) hle_η (N m)
      exact (mul_le_mul_of_nonneg_left hpow_le (Real.sqrt_nonneg _)).trans hfar
  have hsq : Tendsto (fun m : ℕ ↦ ((f m).tiltedMean r₀ - (m : ℝ)) ^ 2 / (f m).tiltedVar r₀)
      atTop (𝓝 0) := by
    have htend : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((N m : ℝ) * ψ.tiltedVar τ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hN_tend.atTop_mul_const hvarτ_pos)
    refine htend.congr' ?_
    filter_upwards with m
    dsimp only [f]
    rw [tiltedMean_pow_real hψ₁_disc hr₀_abs hψ₁_r₀_pos.ne' (N m),
      tiltedVar_pow_real hψ₁_disc hr₀0 hr₀R₁ hψ₁_r₀_pos.ne' (N m), hmean₁, hvar₁_eq]
    have hQpos : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
    have hN_eq : ((N m : ℕ) : ℝ) = (Q : ℝ) * (m : ℝ) + 1 := by dsimp only [N]; push_cast; rfl
    rw [hN_eq]
    field_simp [hQpos, hvarτ_pos.ne']
    ring
  have hhayman := isEquivalent_coeff_seq_of_bounds hdisc_seq (Eventually.of_forall fun _ ↦ hr₀0)
    (Eventually.of_forall fun _ ↦ hr₀R₁) hfr_seq hb0_seq hθpos hθpi hscale hloc hdec hsq
  have hmul := (Asymptotics.IsEquivalent.refl (u := fun m : ℕ ↦ ((N m : ℝ))⁻¹)
    (l := atTop)).mul hhayman
  refine (EventuallyEq.isEquivalent ?_).trans (hmul.trans (EventuallyEq.isEquivalent ?_))
  · filter_upwards with m
    rw [coeff_lagrangeSeries_mul_add_one ψ hψ₀ hQ m, Pi.mul_apply]
    dsimp only [f, N, Q, ψ₁]
    simp only [eq_ratCast, one_div]
    push_cast
    rfl
  · filter_upwards with m
    dsimp only [Pi.mul_apply, f, N]
    rw [evalAt_pow_real_of_onOpenDisc hψ₁_disc hr₀_abs (Q * m + 1),
      evalAt_cartier_coeffPeriod_pow_real hR₀_pos hψ_disc hQ (by rwa [abs_of_pos hτ0]),
      tiltedVar_pow_real hψ₁_disc hr₀0 hr₀R₁ hψ₁_r₀_pos.ne' (Q * m + 1), hvar₁_eq]
    have hN_pos : (0 : ℝ) < ((Q * m + 1 : ℕ) : ℝ) := by positivity
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    have hsqrt_eq :
        Real.sqrt (2 * Real.pi * (((Q * m + 1 : ℕ) : ℝ) * (ψ.tiltedVar τ / (Q : ℝ) ^ 2))) =
          Real.sqrt (2 * Real.pi * ψ.tiltedVar τ) / (Q : ℝ) *
            Real.sqrt ((Q * m + 1 : ℕ) : ℝ) := by
      rw [show 2 * Real.pi * (((Q * m + 1 : ℕ) : ℝ) * (ψ.tiltedVar τ / (Q : ℝ) ^ 2)) =
        (2 * Real.pi * ψ.tiltedVar τ / (Q : ℝ) ^ 2) * ((Q * m + 1 : ℕ) : ℝ) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), Real.sqrt_sq hQ_pos.le]
    have hrpow_eq : ((Q * m + 1 : ℕ) : ℝ) * Real.sqrt ((Q * m + 1 : ℕ) : ℝ) =
        ((Q * m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hN_pos.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]
      norm_num
    have hpow_r₀ : (r₀ ^ m)⁻¹ = (τ ^ (Q * m))⁻¹ := by dsimp only [r₀]; rw [← pow_mul]
    rw [hsqrt_eq, hpow_r₀, ← hrpow_eq]
    have hs1 : Real.sqrt (2 * Real.pi * ψ.tiltedVar τ) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs2 : Real.sqrt ((Q * m + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    have hτ_pow : τ ^ (Q * m) ≠ 0 := pow_ne_zero _ hτ0.ne'
    field_simp [hN_pos.ne', hQ_pos.ne', hs1, hs2, hτ_pow]

/-- **Otter–Meir–Moon asymptotic formula (congruence-filter form)**: along the filter
`atTop ⊓ Filter.principal {n : ℕ | n ≡ 1 [MOD ψ.coeffPeriod]}`, the Lagrange coefficients satisfy
`coeff n (lagrangeSeries ψ hψ₀) ~ Q_ψ / √(2π ψ.tiltedVar τ) * (ψ(τ)^n / τ^(n - 1)) / n^(3/2)`. -/
theorem isEquivalent_coeff_lagrangeSeries_mod_coeffPeriod {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : ENNReal.ofReal τ < ψ.radius) (hmean : ψ.tiltedMean τ = 1) :
    (fun n : ℕ ↦ coeff n (lagrangeSeries ψ hψ₀)) ~[atTop ⊓
        Filter.principal {n : ℕ | n ≡ 1 [MOD ψ.coeffPeriod]}] fun n : ℕ ↦
      (ψ.coeffPeriod : ℝ) / Real.sqrt (2 * Real.pi * ψ.tiltedVar τ) *
        (ψ.evalAt τ ^ n / τ ^ (n - 1)) / ((n : ℝ) ^ (3 / 2 : ℝ)) := by
  obtain ⟨R₀, hτR₀, hR₀_rad⟩ := exists_gt_ofReal_le_radius_aux hτ
  have hψ_disc : ψ.OnOpenDisc R₀ := onOpenDisc_of_ofReal_le_radius hR₀_rad
  have htwo : HasTwoPosCoeffs ψ := hasTwoPosCoeffs_of_tiltedMean_eq hψ₀ hψ_disc hτ0 hτR₀ hmean
  have hQ : 0 < ψ.coeffPeriod := by
    rw [coeffPeriod_pos_iff]
    obtain ⟨_, i, j, hij, hi, hj⟩ := hasTwoPosCoeffs_iff.mp htwo
    rcases eq_or_ne i 0 with rfl | hi0
    · exact ⟨j, Nat.pos_of_ne_zero hij.symm, hj.ne'⟩
    · exact ⟨i, Nat.pos_of_ne_zero hi0, hi.ne'⟩
  have hψτ_pos : 0 < ψ.evalAt τ := evalAt_pos_of_hasTwoPosCoeffs hψ_disc hτ0 hτR₀
  have hvarτ_pos : 0 < ψ.tiltedVar τ := tiltedVar_pos_of_hasTwoPosCoeffs hψ_disc hτ0 hτR₀
  have hsub := isEquivalent_coeff_lagrangeSeries_subseq hψ₀ hτ0 hτ hmean
  have hdiv_one : Tendsto (fun m : ℕ ↦ coeff (ψ.coeffPeriod * m + 1) (lagrangeSeries ψ hψ₀) /
      ((ψ.coeffPeriod : ℝ) / Real.sqrt (2 * Real.pi * ψ.tiltedVar τ) *
        (ψ.evalAt τ ^ (ψ.coeffPeriod * m + 1) / τ ^ (ψ.coeffPeriod * m)) /
        (((ψ.coeffPeriod * m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)))) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one
      (Eventually.of_forall fun m ↦ by positivity)).mp hsub
  have hquot : Tendsto (fun n : ℕ ↦ (n - 1) / ψ.coeffPeriod)
      (atTop ⊓ Filter.principal {n : ℕ | n ≡ 1 [MOD ψ.coeffPeriod]}) atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    refine Filter.mem_inf_of_left
      (Filter.eventually_atTop.mpr ⟨ψ.coeffPeriod * B + 1, fun n hn ↦ ?_⟩)
    exact Nat.le_div_iff_mul_le hQ |>.mpr (by rw [mul_comm]; omega)
  have hcomp := hdiv_one.comp hquot
  refine Asymptotics.isEquivalent_of_tendsto_one (hcomp.congr' ?_)
  filter_upwards [Filter.mem_inf_of_left (Filter.eventually_ge_atTop 1),
    Filter.mem_inf_of_right (Filter.mem_principal_self _)] with n hn1 hmod
  have hdvd : ψ.coeffPeriod ∣ n - 1 := by
    rw [Nat.modEq_iff_dvd] at hmod
    exact_mod_cast (by simpa [Int.natCast_sub hn1] using dvd_sub_comm.mp hmod :
      ((ψ.coeffPeriod : ℤ) ∣ ((n - 1 : ℕ) : ℤ)))
  have hnm1 : ψ.coeffPeriod * ((n - 1) / ψ.coeffPeriod) = n - 1 := Nat.mul_div_cancel' hdvd
  simp only [Function.comp_apply, Pi.div_apply, hnm1, Nat.sub_add_cancel hn1]

/-- **Otter–Meir–Moon asymptotic formula (rescaled by `ρ^n`)**: with `ρ = τ / ψ(τ)`,
along `n ≡ 1 [MOD Q_ψ]` one has
`coeff n (lagrangeSeries ψ hψ₀) * ρ^n ~ (Q_ψ * τ) / √(2π ψ.tiltedVar τ) / n^(3/2)`. -/
theorem isEquivalent_coeff_lagrangeSeries_mul_rho_pow {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : ENNReal.ofReal τ < ψ.radius) (hmean : ψ.tiltedMean τ = 1) :
    (fun n : ℕ ↦ coeff n (lagrangeSeries ψ hψ₀) * (τ / ψ.evalAt τ) ^ n) ~[atTop ⊓
        Filter.principal {n : ℕ | n ≡ 1 [MOD ψ.coeffPeriod]}] fun n : ℕ ↦
      (ψ.coeffPeriod : ℝ) * τ / Real.sqrt (2 * Real.pi * ψ.tiltedVar τ) /
        ((n : ℝ) ^ (3 / 2 : ℝ)) := by
  obtain ⟨R₀, hτR₀, hR₀_rad⟩ := exists_gt_ofReal_le_radius_aux hτ
  have hψ_disc : ψ.OnOpenDisc R₀ := onOpenDisc_of_ofReal_le_radius hR₀_rad
  have : HasTwoPosCoeffs ψ := hasTwoPosCoeffs_of_tiltedMean_eq hψ₀ hψ_disc hτ0 hτR₀ hmean
  have hψτ_pos : 0 < ψ.evalAt τ := evalAt_pos_of_hasTwoPosCoeffs hψ_disc hτ0 hτR₀
  have hmain := isEquivalent_coeff_lagrangeSeries_mod_coeffPeriod hψ₀ hτ0 hτ hmean
  have hmul := hmain.mul (Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ (τ / ψ.evalAt τ) ^ n))
  refine hmul.congr_right ?_
  filter_upwards [Filter.mem_inf_of_left (Filter.eventually_ge_atTop 1)] with n hn1
  dsimp only [Pi.mul_apply]
  have hpow : τ ^ n = τ ^ (n - 1) * τ := by
    conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
  rw [div_pow, hpow]
  field_simp [hψτ_pos.ne', hτ0.ne']

end OtterMeirMoonTheorem

/-! ### Concrete Non-Vacuity and Periodic Witnesses -/

section Witnesses

/-- Periodicity witness: `coeffPeriod (1 + X ^ 2 : ℝ⟦X⟧) = 2`. -/
theorem coeffPeriod_one_add_X_sq : coeffPeriod (1 + X ^ 2 : ℝ⟦X⟧) = 2 := by
  have hd2 : ∀ n : ℕ, 1 ≤ n → coeff n (1 + X ^ 2 : ℝ⟦X⟧) ≠ 0 → 2 ∣ n := by
    intro n hn hcn
    simp only [map_add, coeff_one, coeff_X_pow] at hcn
    rcases eq_or_ne n 2 with rfl | hn2
    · exact dvd_refl 2
    · have hn0 : n ≠ 0 := by omega
      simp [hn0, hn2] at hcn
  have hc2 : coeff 2 (1 + X ^ 2 : ℝ⟦X⟧) ≠ 0 := by simp [coeff_one, coeff_X_pow]
  exact Nat.dvd_antisymm (coeffPeriod_dvd_of_coeff_ne_zero _ (by omega) hc2) (dvd_coeffPeriod hd2)

/-- Aperiodicity witness: `coeffPeriod ((1 + X : ℝ⟦X⟧) ^ 2) = 1`. -/
theorem coeffPeriod_one_add_X_pow_two : coeffPeriod ((1 + X : ℝ⟦X⟧) ^ 2) = 1 := by
  have hc1 : coeff 1 ((1 + X : ℝ⟦X⟧) ^ 2) ≠ 0 := by
    rw [add_sq', one_pow, two_mul, add_assoc]
    simp [coeff_one, coeff_X_pow]
  exact Nat.dvd_antisymm (coeffPeriod_dvd_of_coeff_ne_zero _ le_rfl hc1)
    (dvd_coeffPeriod fun _ _ _ ↦ one_dvd _)

/-- Periodic Otter–Meir–Moon witness (`ψ = 1 + X ^ 2`, `Q_ψ = 2`, `τ = 1`, `ρ = 1 / 2`):
even-degree coefficients vanish and odd-degree coefficients satisfy
`coeff (2 * m + 1) g ~ 2 / √(2π) * 2^(2 * m + 1) / (2 * m + 1)^(3/2)`. -/
theorem isEquivalent_coeff_lagrangeSeries_one_add_X_sq :
    let ψ : ℝ⟦X⟧ := 1 + X ^ 2
    let hψ₀ : IsUnit (constantCoeff ψ) := by simp [ψ]
    (∀ m : ℕ, ¬ 2 ∣ m → coeff (m + 1) (lagrangeSeries ψ hψ₀) = 0) ∧
      (fun m : ℕ ↦ coeff (2 * m + 1) (lagrangeSeries ψ hψ₀)) ~[atTop] fun m : ℕ ↦
        (2 : ℝ) / Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ (2 * m + 1) /
          (((2 * m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
  intro ψ hψ₀
  have hQ : ψ.coeffPeriod = 2 := coeffPeriod_one_add_X_sq
  have hpoly : ψ = ((1 + Polynomial.X ^ 2 : Polynomial ℝ) : ℝ⟦X⟧) := by simp [ψ]
  have hrad : ENNReal.ofReal (1 : ℝ) < ψ.radius := by
    rw [hpoly, radius_coe]; exact ENNReal.ofReal_lt_top
  have heval1 : ψ.evalAt (1 : ℝ) = 2 := by rw [hpoly, evalAt_coe]; norm_num
  have hder : d⁄dX ψ = (((2 : Polynomial ℝ) * Polynomial.X : Polynomial ℝ) : ℝ⟦X⟧) := by
    rw [hpoly, derivative_coe]; congr 1; simp; norm_num
  have hder2 : d⁄dX (d⁄dX ψ) = C (2 : ℝ) := by
    rw [hder, derivative_coe, ← Polynomial.coe_C]; congr 1
    simp [map_ofNat]
  have hdeval1 : (d⁄dX ψ).evalAt (1 : ℝ) = 2 := by
    rw [hder, evalAt_coe]; norm_num
  have hd2eval1 : (d⁄dX (d⁄dX ψ)).evalAt (1 : ℝ) = 2 := by rw [hder2, evalAt_C]; norm_num
  have hmean : ψ.tiltedMean 1 = 1 := by rw [tiltedMean_def, heval1, hdeval1]; norm_num
  have hvar : ψ.tiltedVar 1 = 1 := by rw [tiltedVar_def, heval1, hdeval1, hd2eval1, hmean]; norm_num
  refine ⟨fun m hm ↦ coeff_lagrangeSeries_eq_zero_of_not_dvd ψ hψ₀ (hQ ▸ by omega) (hQ ▸ hm), ?_⟩
  have hsub := isEquivalent_coeff_lagrangeSeries_subseq hψ₀ one_pos hrad hmean
  simpa only [hQ, Nat.cast_ofNat, hvar, mul_one, heval1, one_pow, div_one] using hsub

/-- Aperiodic Catalan witness (`ψ = (1 + X)^2`, `Q_ψ = 1`, `τ = 1`, `ρ = 1 / 4`):
`coeff (n + 1) (lagrangeSeries ((1 + X)^2) _) ~ 4^(n+1) / √π / (n+1)^(3/2)`. -/
theorem isEquivalent_coeff_lagrangeSeries_one_add_X :
    let ψ : ℝ⟦X⟧ := (1 + X : ℝ⟦X⟧) ^ 2
    let hψ₀ : IsUnit (constantCoeff ψ) := by simp [ψ]
    (fun m : ℕ ↦ coeff (m + 1) (lagrangeSeries ψ hψ₀)) ~[atTop] fun m : ℕ ↦
      (1 : ℝ) / Real.sqrt (Real.pi) * (4 : ℝ) ^ (m + 1) /
        (((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
  intro ψ hψ₀
  have hQ : ψ.coeffPeriod = 1 := coeffPeriod_one_add_X_pow_two
  have hpoly : ψ = (((1 + Polynomial.X : Polynomial ℝ) ^ 2 : Polynomial ℝ) : ℝ⟦X⟧) := by
    simp [ψ]
  have hrad : ENNReal.ofReal (1 : ℝ) < ψ.radius := by
    rw [hpoly, radius_coe]; exact ENNReal.ofReal_lt_top
  have hmean : ψ.tiltedMean 1 = 1 := by
    rw [tiltedMean_one_add_X_pow 2 (by norm_num : (-1 : ℝ) < 1)]; norm_num
  have heval1 : ψ.evalAt (1 : ℝ) = 4 := by rw [evalAt_one_add_X_pow 2 1]; norm_num
  have hvar1 : ψ.tiltedVar 1 = 1 / 2 := by
    have hd : d⁄dX ψ = (((2 : Polynomial ℝ) * (1 + Polynomial.X) : Polynomial ℝ) : ℝ⟦X⟧) := by
      rw [hpoly, derivative_coe]; congr 1; simp [Polynomial.derivative_pow, map_ofNat]
    have hd2 : d⁄dX (d⁄dX ψ) = C (2 : ℝ) := by
      rw [hd, derivative_coe, ← Polynomial.coe_C]; congr 1
      simp [map_ofNat]
    have hde1 : (d⁄dX ψ).evalAt (1 : ℝ) = 4 := by
      rw [hd, evalAt_coe]; norm_num
    have hd2e1 : (d⁄dX (d⁄dX ψ)).evalAt (1 : ℝ) = 2 := by rw [hd2, evalAt_C]; norm_num
    rw [tiltedVar_def, heval1, hde1, hd2e1, hmean]; norm_num
  have hsub := isEquivalent_coeff_lagrangeSeries_subseq hψ₀ one_pos hrad hmean
  simpa only [hQ, one_mul, Nat.cast_one, hvar1,
    show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, heval1, one_pow, div_one] using hsub

end Witnesses

end PowerSeries
