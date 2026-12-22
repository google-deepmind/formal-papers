module

public import PaperLib.NumberTheory.QSeries.RamanujanTheta

import Mathlib.Data.Nat.Choose.Dvd

/-!
# Scaled Euler Factors, Prime-Power Frobenius Congruences, and Inverse $2$-Dissections

Formal power-series infrastructure for $\eta$-quotients and $q$-series congruences over arbitrary
commutative rings and modular residue rings:

1. **Scaled Euler/Dedekind factors and units**: `PaperLib.PowerSeries.etaFactor`,
   `PaperLib.PowerSeries.etaUnit`, and `PaperLib.PowerSeries.invEtaFactor` modeling
   $f_m(X) = (X^m; X^m)_\infty$ and $1 / f_m(X)$ in $R[\![X]\!]$, together with ring-homomorphism
   functoriality (`map`) and dilation (`expand`).
2. **Prime-power Frobenius congruences**: for prime $p$, $k \ge 1$, and any
   $g \in \mathbb{Z}[\![X]\!]$ or $f \in (\mathbb{Z} / p^k \mathbb{Z})[\![X]\!]$,
   $g(X)^{p^k} \equiv g(X^p)^{p^{k - 1}} \pmod{p^k}$ and $f(X)^{p^k} = f(X^p)^{p^{k - 1}}$,
   specialized to `etaFactor`, `invEtaFactor`, and `etaUnit`.
3. **Denominator-free $2$-dissections of $1 / f_1^2$, $1 / f_1^4$, and $1 / f_1^8$**: proved over
   every commutative ring `R` via $\varphi(X)^2 = \varphi(X^2)^2 + 4 X \psi(X^4)^2$, together with
   explicit `PowerSeries.dissect` components and concrete sharpness witnesses.

## Main declarations

* `PaperLib.PowerSeries.etaFactor`, `PaperLib.PowerSeries.etaUnit`,
  `PaperLib.PowerSeries.invEtaFactor`, `PaperLib.PowerSeries.expand_etaFactor`,
  `PaperLib.PowerSeries.expand_invEtaFactor`, `PaperLib.PowerSeries.map_etaUnit_zpow`,
  `PaperLib.PowerSeries.expand_etaUnit_zpow`.
* `PaperLib.PowerSeries.pow_prime_eq_expand_zmod`,
  `PaperLib.PowerSeries.dvd_coeff_pow_prime_pow_sub_expand_pow`,
  `PaperLib.PowerSeries.pow_prime_pow_eq_expand_pow_zmod`,
  `PaperLib.PowerSeries.etaFactor_pow_prime_pow_zmod`,
  `PaperLib.PowerSeries.invEtaFactor_pow_prime_pow_zmod`,
  `PaperLib.PowerSeries.etaUnit_zpow_prime_pow_zmod`,
  `PaperLib.PowerSeries.dvd_coeff_etaFactor_pow_prime_pow_sub`,
  `PaperLib.PowerSeries.coeff_etaFactor_pow_prime_pow_modEq`.
* `PaperLib.PowerSeries.ramanujanPhi_eq_etaFactor_mul_invEtaFactor`,
  `PaperLib.PowerSeries.rescale_neg_one_ramanujanPhi_mul_etaFactor_two`,
  `PaperLib.PowerSeries.ramanujanPsi_eq_etaFactor_sq_mul_invEtaFactor`,
  `PaperLib.PowerSeries.ramanujanPhi_sq_eq`, `PaperLib.PowerSeries.invEtaFactor_sq_eq`,
  `PaperLib.PowerSeries.invEtaFactor_pow_four_eq`,
  `PaperLib.PowerSeries.invEtaFactor_pow_eight_eq`,
  `PaperLib.PowerSeries.dissect_two_zero_invEtaFactor_sq`,
  `PaperLib.PowerSeries.dissect_two_one_invEtaFactor_sq`,
  `PaperLib.PowerSeries.dissect_two_zero_invEtaFactor_pow_four`,
  `PaperLib.PowerSeries.dissect_two_one_invEtaFactor_pow_four`,
  `PaperLib.PowerSeries.dissect_two_zero_invEtaFactor_pow_eight`,
  `PaperLib.PowerSeries.dissect_two_one_invEtaFactor_pow_eight`.
* `PaperLib.PowerSeries.coeff_one_etaFactor_one`, `PaperLib.PowerSeries.coeff_one_invEtaFactor_sq`,
  `PaperLib.PowerSeries.etaFactor_sq_ne_etaFactor_two_zmod_four`,
  `PaperLib.PowerSeries.etaFactor_pow_four_ne_etaFactor_four_zmod_four`.

## References

* M. P. Thejitha, S. N. Fathima, *Arithmetic Properties of Overcolored Odd Partitions*,
  arXiv:2605.21321 (2026) (source licensed under CC BY 4.0).
-/

public section

open _root_.PowerSeries
open scoped _root_.PowerSeries.WithPiTopology

namespace PaperLib.PowerSeries

/-! ### Scaled Euler Factors and Units -/

section EtaFactorAPI

private lemma map_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (pentagonalSeries R) = pentagonalSeries S := by
  ext n; rw [coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn; simp [coeff_pentagonalSeries_pentagonal]
  · rw [coeff_pentagonalSeries_eq_zero R hn, coeff_pentagonalSeries_eq_zero S hn, map_zero]

/-- Scaled Euler $q$-Pochhammer factor $f_m(X) = (X^m; X^m)_\infty \in R[\![X]\!]$ for $m \ge 1$,
defined as `expand m hm (pentagonalSeries R)` and normalized to $1$ at $m = 0$. -/
@[expose] noncomputable def etaFactor (R : Type*) [CommRing R] (m : ℕ) : R⟦X⟧ :=
  if hm : m = 0 then 1 else expand m hm (pentagonalSeries R)

lemma etaFactor_def (R : Type*) [CommRing R] (m : ℕ) :
    etaFactor R m = if hm : m = 0 then 1 else expand m hm (pentagonalSeries R) := rfl

section CommRing
variable {R S : Type*} [CommRing R] [CommRing S]

@[simp, grind =] lemma etaFactor_zero : etaFactor R 0 = 1 := by simp [etaFactor_def]

@[simp, grind =] lemma etaFactor_one : etaFactor R 1 = pentagonalSeries R := by simp [etaFactor_def]

/-- For $m \ne 0$, `etaFactor R m` agrees with `expand m hm (pentagonalSeries R)`. -/
theorem etaFactor_eq_expand {m : ℕ} (hm : m ≠ 0) :
    etaFactor R m = expand m hm (pentagonalSeries R) := by simp [etaFactor_def, hm]

@[simp, grind =] lemma constantCoeff_etaFactor (m : ℕ) : constantCoeff (etaFactor R m) = 1 := by
  by_cases hm : m = 0
  · simp [hm]
  · rw [etaFactor_eq_expand hm, constantCoeff_expand, constantCoeff_pentagonalSeries]

@[simp, grind =] lemma map_etaFactor (φ : R →+* S) (m : ℕ) :
    map φ (etaFactor R m) = etaFactor S m := by
  by_cases hm : m = 0
  · simp [hm]
  · rw [etaFactor_eq_expand hm, etaFactor_eq_expand hm, map_expand, map_pentagonalSeries]

/-- Expanding `etaFactor R m` by a nonzero factor $k$ multiplies the scale index:
$f_m(X^k) = f_{k m}(X)$. -/
theorem expand_etaFactor {k m : ℕ} (hk : k ≠ 0) :
    expand k hk (etaFactor R m) = etaFactor R (k * m) := by
  by_cases hm : m = 0
  · simp [hm]
  · rw [etaFactor_eq_expand hm, etaFactor_eq_expand (mul_ne_zero hk hm), ← expand_mul k hk m hm]

/-- Commuted-index form $f_m(X^k) = f_{m k}(X)$ of `PaperLib.PowerSeries.expand_etaFactor`. -/
theorem expand_etaFactor_mul_comm {k m : ℕ} (hk : k ≠ 0) :
    expand k hk (etaFactor R m) = etaFactor R (m * k) := by rw [expand_etaFactor hk, mul_comm]
end CommRing

/-- Every `etaFactor R m` has constant coefficient $1$ and is therefore a unit in `R⟦X⟧`. -/
theorem isUnit_etaFactor (R : Type*) [CommRing R] (m : ℕ) : IsUnit (etaFactor R m) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_etaFactor]; exact isUnit_one

/-- Bundled unit in $(R[\![X]\!])^\times$ attached to `PaperLib.PowerSeries.etaFactor`. -/
@[expose] noncomputable def etaUnit (R : Type*) [CommRing R] (m : ℕ) : (R⟦X⟧)ˣ :=
  (isUnit_etaFactor R m).unit

lemma etaUnit_def (R : Type*) [CommRing R] (m : ℕ) :
    etaUnit R m = (isUnit_etaFactor R m).unit := rfl

/-- Inverse scaled Euler factor $1 / f_m(X) \in R[\![X]\!]$, defined as the inverse of
`PaperLib.PowerSeries.etaUnit`. -/
@[expose] noncomputable def invEtaFactor (R : Type*) [CommRing R] (m : ℕ) : R⟦X⟧ := ↑(etaUnit R m)⁻¹

lemma invEtaFactor_def (R : Type*) [CommRing R] (m : ℕ) :
    invEtaFactor R m = ↑(etaUnit R m)⁻¹ := rfl

/-- Every `invEtaFactor R m` is a unit in `R⟦X⟧`. -/
theorem isUnit_invEtaFactor (R : Type*) [CommRing R] (m : ℕ) : IsUnit (invEtaFactor R m) :=
  (etaUnit R m)⁻¹.isUnit

section UnitAPI
variable {R S : Type*} [CommRing R] [CommRing S]

@[simp, grind =] lemma val_etaUnit (m : ℕ) : (↑(etaUnit R m) : R⟦X⟧) = etaFactor R m :=
  IsUnit.unit_spec _

@[simp, grind =] lemma val_inv_etaUnit (m : ℕ) :
    (↑(etaUnit R m)⁻¹ : R⟦X⟧) = invEtaFactor R m := rfl

@[simp, grind =] lemma etaFactor_mul_invEtaFactor (m : ℕ) :
    etaFactor R m * invEtaFactor R m = 1 := by
  rw [← val_etaUnit, ← val_inv_etaUnit, ← Units.val_mul, mul_inv_cancel, Units.val_one]

@[simp, grind =] lemma invEtaFactor_mul_etaFactor (m : ℕ) :
    invEtaFactor R m * etaFactor R m = 1 := by rw [mul_comm, etaFactor_mul_invEtaFactor]

@[simp, grind =] lemma etaFactor_pow_mul_invEtaFactor_pow (m n : ℕ) :
    etaFactor R m ^ n * invEtaFactor R m ^ n = 1 := by
  rw [← mul_pow, etaFactor_mul_invEtaFactor, one_pow]

@[simp, grind =] lemma invEtaFactor_pow_mul_etaFactor_pow (m n : ℕ) :
    invEtaFactor R m ^ n * etaFactor R m ^ n = 1 := by
  rw [mul_comm, etaFactor_pow_mul_invEtaFactor_pow]

@[simp, grind =] lemma invEtaFactor_zero : invEtaFactor R 0 = 1 := by
  simpa using etaFactor_mul_invEtaFactor (R := R) 0

@[simp, grind =] lemma constantCoeff_invEtaFactor (m : ℕ) :
    constantCoeff (invEtaFactor R m) = 1 := by
  have h := congrArg constantCoeff (etaFactor_mul_invEtaFactor (R := R) m)
  rwa [map_mul, constantCoeff_etaFactor, one_mul, map_one] at h

@[simp, grind =] lemma map_invEtaFactor (φ : R →+* S) (m : ℕ) :
    map φ (invEtaFactor R m) = invEtaFactor S m := by
  refine (isUnit_etaFactor S m).mul_left_cancel ?_
  rw [etaFactor_mul_invEtaFactor, ← map_etaFactor φ, ← map_mul, etaFactor_mul_invEtaFactor, map_one]

/-- Expanding `invEtaFactor R m` by a nonzero factor $k$ multiplies the scale index:
$(1 / f_m)(X^k) = 1 / f_{k m}(X)$. -/
theorem expand_invEtaFactor {k m : ℕ} (hk : k ≠ 0) :
    expand k hk (invEtaFactor R m) = invEtaFactor R (k * m) := by
  refine (isUnit_etaFactor R (k * m)).mul_left_cancel ?_
  rw [etaFactor_mul_invEtaFactor, ← expand_etaFactor hk, ← map_mul, etaFactor_mul_invEtaFactor,
    map_one]

/-- Commuted-index form $(1 / f_m)(X^k) = 1 / f_{m k}(X)$ of
`PaperLib.PowerSeries.expand_invEtaFactor`. -/
theorem expand_invEtaFactor_mul_comm {k m : ℕ} (hk : k ≠ 0) :
    expand k hk (invEtaFactor R m) = invEtaFactor R (m * k) := by
  rw [expand_invEtaFactor hk, mul_comm]

@[simp, grind =] lemma map_etaUnit_zpow (φ : R →+* S) (m : ℕ) (z : ℤ) :
    map φ ↑(etaUnit R m ^ z) = ↑(etaUnit S m ^ z) := by
  cases z with | ofNat n => simp | negSucc n => simp [← inv_pow]

/-- Expanding an integer power of `etaUnit R m` multiplies the scale index by $k$. -/
theorem expand_etaUnit_zpow {k m : ℕ} (hk : k ≠ 0) (z : ℤ) :
    expand k hk (Units.val (etaUnit R m ^ z)) = Units.val (etaUnit R (k * m) ^ z) := by
  cases z with
  | ofNat n => simp [expand_etaFactor hk]
  | negSucc n => simp [← inv_pow, expand_invEtaFactor hk]

end UnitAPI
end EtaFactorAPI

/-! ### Prime-Power Frobenius Congruences -/

section FrobeniusCongruence

/-- Over $\mathbb{Z} / p \mathbb{Z}$ for prime $p$, raising any power series $f$ to the $p$-th
power agrees with expanding $f$ by $p$: $f(X)^p = f(X^p)$. -/
theorem pow_prime_eq_expand_zmod {p : ℕ} (hp : p.Prime) (f : (ZMod p)⟦X⟧) :
    f ^ p = expand p hp.ne_zero f := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← map_frobenius_expand p hp.ne_zero]; ext n; simp

private lemma C_dvd_iff_forall_dvd_coeff (m : ℤ) (h : ℤ⟦X⟧) :
    C m ∣ h ↔ ∀ n : ℕ, m ∣ coeff n h := by
  refine ⟨fun ⟨q, hq⟩ n ↦ by rw [hq, coeff_C_mul]; exact dvd_mul_right m _, fun hd ↦ ?_⟩
  refine ⟨mk fun n ↦ coeff n h / m, ?_⟩
  ext n; rw [coeff_C_mul, coeff_mk, Int.mul_ediv_cancel' (hd n)]

private lemma C_pow_succ_dvd_pow_prime_sub {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) {a b : ℤ⟦X⟧}
    (h : (C ((p : ℤ) ^ k) : ℤ⟦X⟧) ∣ a - b) :
    (C ((p : ℤ) ^ (k + 1)) : ℤ⟦X⟧) ∣ a ^ p - b ^ p := by
  obtain ⟨d, hd⟩ := h; set π : ℤ⟦X⟧ := C ((p : ℤ) ^ k); set c : ℤ⟦X⟧ := π * d
  rw [show a = c + b by linear_combination hd, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    add_sub_cancel_right]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm⟩
  rw [hm, Finset.sum_range_succ, ← hm]
  refine dvd_add (Finset.dvd_sum fun j hj ↦ ?_) ?_
  · obtain ⟨q, hq⟩ :=
      hp.dvd_choose_self (Nat.succ_ne_zero j) (by rw [Finset.mem_range] at hj; omega)
    have hchoose : ((p.choose (j + 1) : ℕ) : ℤ⟦X⟧) = C (p : ℤ) * C (q : ℤ) := by
      rw [hq, ← map_mul]; simp
    rw [show c ^ (j + 1) = π * (π ^ j * d ^ (j + 1)) by simp only [c, mul_pow, pow_succ']; ring,
      hchoose, show C ((p : ℤ) ^ (k + 1)) = π * C (p : ℤ) by simp only [π, pow_succ, map_mul]]
    exact ⟨π ^ j * d ^ (j + 1) * b ^ (p - (j + 1)) * C (q : ℤ), by ring⟩
  · rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]
    obtain ⟨r, hr⟩ := pow_dvd_pow (p : ℤ) (show k + 1 ≤ k * p by have := hp.two_le; nlinarith)
    rw [show c ^ p = π ^ p * d ^ p by simp only [c, mul_pow],
      show π ^ p = C ((p : ℤ) ^ (k + 1)) * C r by simp only [π, ← map_pow, ← pow_mul, hr, map_mul],
      mul_assoc]
    exact dvd_mul_right _ _

/-- Prime-power Frobenius divisibility in $\mathbb{Z}[\![X]\!]$: for any prime $p$, integer
$k \ge 1$, and $g \in \mathbb{Z}[\![X]\!]$, every coefficient of
$g(X)^{p^k} - g(X^p)^{p^{k - 1}}$ is divisible by $p^k$. -/
theorem dvd_coeff_pow_prime_pow_sub_expand_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (g : ℤ⟦X⟧) (n : ℕ) :
    (p : ℤ) ^ k ∣ coeff n (g ^ p ^ k - expand p hp.ne_zero g ^ p ^ (k - 1)) := by
  revert n; rw [← C_dvd_iff_forall_dvd_coeff]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction j with
  | zero =>
    simp only [zero_add, Nat.sub_self, pow_zero, pow_one, C_dvd_iff_forall_dvd_coeff]
    intro n; rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change Int.castRingHom (ZMod p) (coeff n (g ^ p - expand p hp.ne_zero g)) = 0
    rw [← coeff_map, map_sub, map_pow, map_expand, pow_prime_eq_expand_zmod hp, sub_self, map_zero]
  | succ j ih =>
    have hj1 : 1 ≤ j + 1 := Nat.le_add_left 1 j
    simpa only [Nat.add_sub_cancel, ← pow_mul, ← pow_succ] using
      C_pow_succ_dvd_pow_prime_sub hp hj1 (ih hj1)

/-- Prime-power Frobenius identity in $(\mathbb{Z} / p^k \mathbb{Z})[\![X]\!]$: for any prime $p$,
integer $k \ge 1$, and $f \in (\mathbb{Z} / p^k \mathbb{Z})[\![X]\!]$,
$f(X)^{p^k} = f(X^p)^{p^{k - 1}}$. -/
theorem pow_prime_pow_eq_expand_pow_zmod {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (f : (ZMod (p ^ k))⟦X⟧) :
    f ^ p ^ k = expand p hp.ne_zero f ^ p ^ (k - 1) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let g : ℤ⟦X⟧ := mk fun n ↦ (ZMod.val (coeff n f) : ℤ)
  have hgf : map (Int.castRingHom (ZMod (p ^ k))) g = f := by ext n; simp [g]
  rw [← sub_eq_zero, ← hgf, ← map_pow, ← map_expand, ← map_pow, ← map_sub]
  ext n; rw [coeff_map, map_zero, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_pow]
  exact dvd_coeff_pow_prime_pow_sub_expand_pow hp hk g n

/-- For prime $p$ and $k \ge 1$, $f_m^{p^k} = f_{m p}^{p^{k - 1}}$ in
$(\mathbb{Z} / p^k \mathbb{Z})[\![X]\!]$. -/
theorem etaFactor_pow_prime_pow_zmod {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (m : ℕ) :
    etaFactor (ZMod (p ^ k)) m ^ p ^ k = etaFactor (ZMod (p ^ k)) (m * p) ^ p ^ (k - 1) := by
  rw [pow_prime_pow_eq_expand_pow_zmod hp hk, expand_etaFactor_mul_comm hp.ne_zero]

/-- For prime $p$ and $k \ge 1$, $(1 / f_m)^{p^k} = (1 / f_{m p})^{p^{k - 1}}$ in
$(\mathbb{Z} / p^k \mathbb{Z})[\![X]\!]$. -/
theorem invEtaFactor_pow_prime_pow_zmod {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (m : ℕ) :
    invEtaFactor (ZMod (p ^ k)) m ^ p ^ k =
      invEtaFactor (ZMod (p ^ k)) (m * p) ^ p ^ (k - 1) := by
  rw [pow_prime_pow_eq_expand_pow_zmod hp hk, expand_invEtaFactor_mul_comm hp.ne_zero]

/-- Unit-group Frobenius identity `etaUnit (ZMod (p ^ k)) m ^ (p ^ k : ℤ) =
etaUnit (ZMod (p ^ k)) (m * p) ^ (p ^ (k - 1) : ℤ)` for prime $p$ and $k \ge 1$. -/
theorem etaUnit_zpow_prime_pow_zmod {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (m : ℕ) :
    etaUnit (ZMod (p ^ k)) m ^ ((p ^ k : ℕ) : ℤ) =
      etaUnit (ZMod (p ^ k)) (m * p) ^ ((p ^ (k - 1) : ℕ) : ℤ) :=
  Units.ext <| by
    rw [zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      val_etaUnit, val_etaUnit, etaFactor_pow_prime_pow_zmod hp hk m]

/-- General signed-exponent Frobenius identity for `etaUnit` over `ZMod (p ^ k)`: for any integer
$d \in \mathbb{Z}$, $f_m^{d p^k} = f_{m p}^{d p^{k - 1}}$. -/
theorem etaUnit_zpow_mul_prime_pow_zmod {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (m : ℕ) (d : ℤ) :
    etaUnit (ZMod (p ^ k)) m ^ (d * (p ^ k : ℕ)) =
      etaUnit (ZMod (p ^ k)) (m * p) ^ (d * (p ^ (k - 1) : ℕ)) := by
  rw [mul_comm d, mul_comm d, zpow_mul, zpow_mul, etaUnit_zpow_prime_pow_zmod hp hk m]

/-- Integer coefficient divisibility $p^k \mid [X^n](f_m^{p^k} - f_{m p}^{p^{k - 1}})$ in
$\mathbb{Z}[\![X]\!]$ for prime $p$ and $k \ge 1$. -/
theorem dvd_coeff_etaFactor_pow_prime_pow_sub {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (m n : ℕ) :
    (p : ℤ) ^ k ∣ coeff n (etaFactor ℤ m ^ p ^ k - etaFactor ℤ (m * p) ^ p ^ (k - 1)) := by
  simpa only [expand_etaFactor_mul_comm hp.ne_zero] using
    dvd_coeff_pow_prime_pow_sub_expand_pow hp hk (etaFactor ℤ m) n

/-- Coefficientwise `Int.ModEq` form $[X^n] f_m^{p^k} \equiv [X^n] f_{m p}^{p^{k - 1}}
\pmod{p^k}$ for prime $p$ and $k \ge 1$. -/
theorem coeff_etaFactor_pow_prime_pow_modEq {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (m n : ℕ) :
    coeff n (etaFactor ℤ m ^ p ^ k) ≡ coeff n (etaFactor ℤ (m * p) ^ p ^ (k - 1))
      [ZMOD (p : ℤ) ^ k] := by
  symm; rw [Int.modEq_iff_dvd, ← map_sub]; exact dvd_coeff_etaFactor_pow_prime_pow_sub hp hk m n

/-- Integer coefficient divisibility $p^k \mid [X^n]((1 / f_m)^{p^k} - (1 / f_{m p})^{p^{k - 1}})$
in $\mathbb{Z}[\![X]\!]$ for prime $p$ and $k \ge 1$. -/
theorem dvd_coeff_invEtaFactor_pow_prime_pow_sub {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (m n : ℕ) :
    (p : ℤ) ^ k ∣ coeff n (invEtaFactor ℤ m ^ p ^ k - invEtaFactor ℤ (m * p) ^ p ^ (k - 1)) := by
  simpa only [expand_invEtaFactor_mul_comm hp.ne_zero] using
    dvd_coeff_pow_prime_pow_sub_expand_pow hp hk (invEtaFactor ℤ m) n

/-- Coefficientwise `Int.ModEq` form $[X^n] (1 / f_m)^{p^k} \equiv [X^n] (1 / f_{m p})^{p^{k - 1}}
\pmod{p^k}$ for prime $p$ and $k \ge 1$. -/
theorem coeff_invEtaFactor_pow_prime_pow_modEq {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (m n : ℕ) :
    coeff n (invEtaFactor ℤ m ^ p ^ k) ≡ coeff n (invEtaFactor ℤ (m * p) ^ p ^ (k - 1))
      [ZMOD (p : ℤ) ^ k] := by
  symm; rw [Int.modEq_iff_dvd, ← map_sub]; exact dvd_coeff_invEtaFactor_pow_prime_pow_sub hp hk m n

end FrobeniusCongruence

/-! ### $2$-Dissections of $\varphi(X)^2$, $1 / f_1^2$, $1 / f_1^4$, and $1 / f_1^8$ -/

section TwoDissections
variable {R : Type*} [CommRing R]

private lemma rescale_neg_one_expand_even {k : ℕ} (hk : k ≠ 0) (he : Even k) (f : R⟦X⟧) :
    rescale (-1) (expand k hk f) = expand k hk f := by
  ext n; rw [coeff_rescale]
  by_cases hd : k ∣ n
  · obtain ⟨m, rfl⟩ := hd; rw [(he.mul_right m).neg_one_pow, one_mul]
  · rw [coeff_expand_of_not_dvd k hk f hd, mul_zero]

private lemma rescale_neg_one_involutive (f : R⟦X⟧) :
    rescale (-1) (rescale (-1) f) = f := by
  ext n; rw [coeff_rescale, coeff_rescale, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_mul]

/-- Eta-quotient representation $\varphi(X) = f_2^5 / (f_1^2 f_4^2)$ over any commutative ring. -/
theorem ramanujanPhi_eq_etaFactor_mul_invEtaFactor :
    ramanujanPhi R = etaFactor R 2 ^ 5 * invEtaFactor R 1 ^ 2 * invEtaFactor R 4 ^ 2 := by
  have h := ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := R)
  rw [← etaFactor_eq_expand (NeZero.ne 4), ← etaFactor_eq_expand (NeZero.ne 2), ← etaFactor_one]
    at h
  calc ramanujanPhi R
      = ramanujanPhi R * (etaFactor R 1 ^ 2 * invEtaFactor R 1 ^ 2) *
          (etaFactor R 4 ^ 2 * invEtaFactor R 4 ^ 2) := by
          rw [etaFactor_pow_mul_invEtaFactor_pow, etaFactor_pow_mul_invEtaFactor_pow, mul_one,
            mul_one]
    _ = (ramanujanPhi R * etaFactor R 1 ^ 2 * etaFactor R 4 ^ 2) *
          invEtaFactor R 1 ^ 2 * invEtaFactor R 4 ^ 2 := by ring
    _ = etaFactor R 2 ^ 5 * invEtaFactor R 1 ^ 2 * invEtaFactor R 4 ^ 2 := by rw [h]

/-- Gauss's theta-eta identity $\varphi(-X) f_2 = f_1^2$ over any commutative ring. -/
theorem rescale_neg_one_ramanujanPhi_mul_etaFactor_two :
    rescale (-1) (ramanujanPhi R) * etaFactor R 2 = etaFactor R 1 ^ 2 := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  rw [rescale_neg_one_ramanujanPhi_eq_tprod, etaFactor_eq_expand (NeZero.ne 2), etaFactor_one]
  calc (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R)
      = ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 2 := by ring
    _ = pentagonalSeries R ^ 2 := by rw [tprod_one_sub_odd_mul_expand_two]

/-- Eta-quotient representation $\varphi(-X) = f_1^2 / f_2$ over any commutative ring. -/
theorem rescale_neg_one_ramanujanPhi_eq_etaFactor_sq_mul_invEtaFactor :
    rescale (-1) (ramanujanPhi R) = etaFactor R 1 ^ 2 * invEtaFactor R 2 := by
  calc rescale (-1) (ramanujanPhi R)
      = rescale (-1) (ramanujanPhi R) * (etaFactor R 2 * invEtaFactor R 2) := by
          rw [etaFactor_mul_invEtaFactor, mul_one]
    _ = (rescale (-1) (ramanujanPhi R) * etaFactor R 2) * invEtaFactor R 2 := by ring
    _ = etaFactor R 1 ^ 2 * invEtaFactor R 2 := by
          rw [rescale_neg_one_ramanujanPhi_mul_etaFactor_two]

/-- Eta-quotient representation $\psi(X) = f_2^2 / f_1$ over any commutative ring. -/
theorem ramanujanPsi_eq_etaFactor_sq_mul_invEtaFactor :
    ramanujanPsi R = etaFactor R 2 ^ 2 * invEtaFactor R 1 := by
  have h := pentagonalSeries_mul_ramanujanPsi (R := R)
  rw [← etaFactor_eq_expand (NeZero.ne 2), ← etaFactor_one] at h
  calc ramanujanPsi R
      = (invEtaFactor R 1 * etaFactor R 1) * ramanujanPsi R := by
          rw [invEtaFactor_mul_etaFactor, one_mul]
    _ = (etaFactor R 1 * ramanujanPsi R) * invEtaFactor R 1 := by ring
    _ = etaFactor R 2 ^ 2 * invEtaFactor R 1 := by rw [h]

private lemma ramanujanPhi_mul_rescale_neg_one :
    ramanujanPhi R * rescale (-1) (ramanujanPhi R) =
      expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi R) ^ 2) := by
  have h2 : expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi R)) =
      etaFactor R 2 ^ 2 * invEtaFactor R 4 := by
    rw [rescale_neg_one_ramanujanPhi_eq_etaFactor_sq_mul_invEtaFactor, map_mul, map_pow,
      expand_etaFactor (NeZero.ne 2), expand_invEtaFactor (NeZero.ne 2)]
  rw [map_pow, h2, rescale_neg_one_ramanujanPhi_eq_etaFactor_sq_mul_invEtaFactor,
    ramanujanPhi_eq_etaFactor_mul_invEtaFactor]
  calc etaFactor R 2 ^ 5 * invEtaFactor R 1 ^ 2 * invEtaFactor R 4 ^ 2 *
        (etaFactor R 1 ^ 2 * invEtaFactor R 2)
      = etaFactor R 2 ^ 4 * (etaFactor R 2 * invEtaFactor R 2) *
          (etaFactor R 1 ^ 2 * invEtaFactor R 1 ^ 2) * invEtaFactor R 4 ^ 2 := by ring
    _ = (etaFactor R 2 ^ 2 * invEtaFactor R 4) ^ 2 := by
        rw [etaFactor_mul_invEtaFactor, etaFactor_pow_mul_invEtaFactor_pow]; ring

/-- Ramanujan's theta-square $2$-dissection $\varphi(X)^2 = \varphi(X^2)^2 + 4 X \psi(X^4)^2$ in
`R⟦X⟧` over any commutative ring `R`. -/
theorem ramanujanPhi_sq_eq :
    ramanujanPhi R ^ 2 = expand 2 (NeZero.ne 2) (ramanujanPhi R) ^ 2 +
      4 * X * expand 4 (NeZero.ne 4) (ramanujanPsi R) ^ 2 := by
  have hpos : ramanujanPhi R = expand 4 (NeZero.ne 4) (ramanujanPhi R) +
      2 * (X * expand 8 (NeZero.ne 8) (ramanujanPsi R)) := by
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using ramanujanPhi_eq_expand_four_add (R := R)
  have hneg : rescale (-1) (ramanujanPhi R) = expand 4 (NeZero.ne 4) (ramanujanPhi R) -
      2 * (X * expand 8 (NeZero.ne 8) (ramanujanPsi R)) := by
    have h := congrArg (rescale (-1 : R)) hpos
    rw [map_add, rescale_neg_one_expand_even (NeZero.ne 4) ⟨2, rfl⟩, map_mul, map_ofNat,
      map_mul, rescale_X, map_neg, map_one,
      rescale_neg_one_expand_even (NeZero.ne 8) ⟨4, rfl⟩] at h
    linear_combination h
  have hexp : expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi R) ^ 2) =
      expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) (ramanujanPhi R) ^ 2 -
        4 * X * expand 4 (NeZero.ne 4) (ramanujanPsi R) ^ 2) := by
    rw [← ramanujanPhi_mul_rescale_neg_one, hneg]; nth_rw 1 [hpos]
    rw [map_sub, map_pow, map_mul, map_mul, map_ofNat, expand_X, map_pow,
      ← expand_mul 2 (NeZero.ne 2) 2 (NeZero.ne 2),
      ← expand_mul 2 (NeZero.ne 2) 4 (NeZero.ne 4)]; ring
  have hdis := congrArg (dissect 2 0) hexp
  rw [dissect_expand_zero, dissect_expand_zero] at hdis
  have hres := congrArg (rescale (-1 : R)) hdis
  rw [← map_pow, rescale_neg_one_involutive, map_sub, map_pow,
    rescale_neg_one_expand_even (NeZero.ne 2) ⟨1, rfl⟩, map_mul, map_mul, map_ofNat, rescale_X,
    map_neg, map_one, map_pow, rescale_neg_one_expand_even (NeZero.ne 4) ⟨2, rfl⟩] at hres
  linear_combination hres

private lemma invEtaFactor_one_sq_eq_ramanujanPhi_mul :
    invEtaFactor R 1 ^ 2 = ramanujanPhi R * etaFactor R 4 ^ 2 * invEtaFactor R 2 ^ 5 := by
  rw [ramanujanPhi_eq_etaFactor_mul_invEtaFactor]; symm
  calc etaFactor R 2 ^ 5 * invEtaFactor R 1 ^ 2 * invEtaFactor R 4 ^ 2 *
        etaFactor R 4 ^ 2 * invEtaFactor R 2 ^ 5
      = invEtaFactor R 1 ^ 2 * (etaFactor R 2 ^ 5 * invEtaFactor R 2 ^ 5) *
          (etaFactor R 4 ^ 2 * invEtaFactor R 4 ^ 2) := by ring
    _ = invEtaFactor R 1 ^ 2 := by
        rw [etaFactor_pow_mul_invEtaFactor_pow, etaFactor_pow_mul_invEtaFactor_pow]; ring

/-- Complete $2$-dissection of $1 / f_1^2$ over any commutative ring `R`:
$\frac{1}{f_1^2} = \frac{f_8^5}{f_2^5 f_{16}^2} + 2 X \frac{f_4^2 f_{16}^2}{f_2^5 f_8}$. -/
theorem invEtaFactor_sq_eq :
    invEtaFactor R 1 ^ 2 = etaFactor R 8 ^ 5 * invEtaFactor R 2 ^ 5 * invEtaFactor R 16 ^ 2 +
      2 * X *
        (etaFactor R 4 ^ 2 * etaFactor R 16 ^ 2 * invEtaFactor R 2 ^ 5 * invEtaFactor R 8) := by
  have hphi4 : expand 4 (NeZero.ne 4) (ramanujanPhi R) =
      etaFactor R 8 ^ 5 * invEtaFactor R 4 ^ 2 * invEtaFactor R 16 ^ 2 := by
    rw [ramanujanPhi_eq_etaFactor_mul_invEtaFactor, map_mul, map_mul, map_pow, map_pow, map_pow,
      expand_etaFactor (NeZero.ne 4), expand_invEtaFactor (NeZero.ne 4),
      expand_invEtaFactor (NeZero.ne 4)]
  have hpsi8 : expand 8 (NeZero.ne 8) (ramanujanPsi R) =
      etaFactor R 16 ^ 2 * invEtaFactor R 8 := by
    rw [ramanujanPsi_eq_etaFactor_sq_mul_invEtaFactor, map_mul, map_pow,
      expand_etaFactor (NeZero.ne 8), expand_invEtaFactor (NeZero.ne 8)]
  rw [invEtaFactor_one_sq_eq_ramanujanPhi_mul, ramanujanPhi_eq_expand_four_add, nsmul_eq_mul,
    Nat.cast_ofNat, hphi4, hpsi8]
  calc (etaFactor R 8 ^ 5 * invEtaFactor R 4 ^ 2 * invEtaFactor R 16 ^ 2 +
        2 * (X * (etaFactor R 16 ^ 2 * invEtaFactor R 8))) *
        etaFactor R 4 ^ 2 * invEtaFactor R 2 ^ 5
      = etaFactor R 8 ^ 5 * invEtaFactor R 2 ^ 5 * invEtaFactor R 16 ^ 2 *
          (etaFactor R 4 ^ 2 * invEtaFactor R 4 ^ 2) +
        2 * X * (etaFactor R 4 ^ 2 * etaFactor R 16 ^ 2 * invEtaFactor R 2 ^ 5 *
          invEtaFactor R 8) := by ring
    _ = _ := by rw [etaFactor_pow_mul_invEtaFactor_pow, mul_one]

/-- Even $2$-dissection component of $1 / f_1^2$:
$\mathrm{dissect}_{2, 0}(1 / f_1^2) = f_4^5 / (f_1^5 f_8^2)$. -/
theorem dissect_two_zero_invEtaFactor_sq :
    dissect 2 0 (invEtaFactor R 1 ^ 2) =
      etaFactor R 4 ^ 5 * invEtaFactor R 1 ^ 5 * invEtaFactor R 8 ^ 2 := by
  refine dissect_two_zero_of_eq
    (h := 2 * (etaFactor R 2 ^ 2 * etaFactor R 8 ^ 2 * invEtaFactor R 1 ^ 5 * invEtaFactor R 4)) ?_
  rw [invEtaFactor_sq_eq]
  simp only [map_mul, map_pow, map_ofNat, expand_etaFactor (NeZero.ne 2),
    expand_invEtaFactor (NeZero.ne 2)]; ring

/-- Odd $2$-dissection component of $1 / f_1^2$:
$\mathrm{dissect}_{2, 1}(1 / f_1^2) = 2 f_2^2 f_8^2 / (f_1^5 f_4)$. -/
theorem dissect_two_one_invEtaFactor_sq :
    dissect 2 1 (invEtaFactor R 1 ^ 2) =
      2 * (etaFactor R 2 ^ 2 * etaFactor R 8 ^ 2 * invEtaFactor R 1 ^ 5 * invEtaFactor R 4) := by
  refine dissect_two_one_of_eq
    (g := etaFactor R 4 ^ 5 * invEtaFactor R 1 ^ 5 * invEtaFactor R 8 ^ 2) ?_
  rw [invEtaFactor_sq_eq]
  simp only [map_mul, map_pow, map_ofNat, expand_etaFactor (NeZero.ne 2),
    expand_invEtaFactor (NeZero.ne 2)]; ring

/-- Complete $2$-dissection of $1 / f_1^4$ over any commutative ring `R`:
$\frac{1}{f_1^4} = \frac{f_4^{14}}{f_2^{14} f_8^4} + 4 X \frac{f_4^2 f_8^4}{f_2^{10}}$. -/
theorem invEtaFactor_pow_four_eq :
    invEtaFactor R 1 ^ 4 = etaFactor R 4 ^ 14 * invEtaFactor R 2 ^ 14 * invEtaFactor R 8 ^ 4 +
      4 * X * (etaFactor R 4 ^ 2 * etaFactor R 8 ^ 4 * invEtaFactor R 2 ^ 10) := by
  have hphi2 : expand 2 (NeZero.ne 2) (ramanujanPhi R) =
      etaFactor R 4 ^ 5 * invEtaFactor R 2 ^ 2 * invEtaFactor R 8 ^ 2 := by
    rw [ramanujanPhi_eq_etaFactor_mul_invEtaFactor, map_mul, map_mul, map_pow, map_pow, map_pow,
      expand_etaFactor (NeZero.ne 2), expand_invEtaFactor (NeZero.ne 2),
      expand_invEtaFactor (NeZero.ne 2)]
  have hpsi4 : expand 4 (NeZero.ne 4) (ramanujanPsi R) =
      etaFactor R 8 ^ 2 * invEtaFactor R 4 := by
    rw [ramanujanPsi_eq_etaFactor_sq_mul_invEtaFactor, map_mul, map_pow,
      expand_etaFactor (NeZero.ne 4), expand_invEtaFactor (NeZero.ne 4)]
  calc invEtaFactor R 1 ^ 4
      = (invEtaFactor R 1 ^ 2) ^ 2 := by ring
    _ = ramanujanPhi R ^ 2 * etaFactor R 4 ^ 4 * invEtaFactor R 2 ^ 10 := by
        rw [invEtaFactor_one_sq_eq_ramanujanPhi_mul]; ring
    _ = (etaFactor R 4 ^ 14 * invEtaFactor R 2 ^ 14 * invEtaFactor R 8 ^ 4) +
        4 * X * (etaFactor R 4 ^ 2 * etaFactor R 8 ^ 4 * invEtaFactor R 2 ^ 10) *
          (etaFactor R 4 ^ 2 * invEtaFactor R 4 ^ 2) := by
        rw [ramanujanPhi_sq_eq, hphi2, hpsi4]; ring
    _ = _ := by rw [etaFactor_pow_mul_invEtaFactor_pow, mul_one]

/-- Even $2$-dissection component of $1 / f_1^4$:
$\mathrm{dissect}_{2, 0}(1 / f_1^4) = f_2^{14} / (f_1^{14} f_4^4)$. -/
theorem dissect_two_zero_invEtaFactor_pow_four :
    dissect 2 0 (invEtaFactor R 1 ^ 4) =
      etaFactor R 2 ^ 14 * invEtaFactor R 1 ^ 14 * invEtaFactor R 4 ^ 4 := by
  refine dissect_two_zero_of_eq
    (h := 4 * (etaFactor R 2 ^ 2 * etaFactor R 4 ^ 4 * invEtaFactor R 1 ^ 10)) ?_
  rw [invEtaFactor_pow_four_eq]
  simp only [map_mul, map_pow, map_ofNat, expand_etaFactor (NeZero.ne 2),
    expand_invEtaFactor (NeZero.ne 2)]; ring

/-- Odd $2$-dissection component of $1 / f_1^4$:
$\mathrm{dissect}_{2, 1}(1 / f_1^4) = 4 f_2^2 f_4^4 / f_1^{10}$. -/
theorem dissect_two_one_invEtaFactor_pow_four :
    dissect 2 1 (invEtaFactor R 1 ^ 4) =
      4 * (etaFactor R 2 ^ 2 * etaFactor R 4 ^ 4 * invEtaFactor R 1 ^ 10) := by
  refine dissect_two_one_of_eq
    (g := etaFactor R 2 ^ 14 * invEtaFactor R 1 ^ 14 * invEtaFactor R 4 ^ 4) ?_
  rw [invEtaFactor_pow_four_eq]
  simp only [map_mul, map_pow, map_ofNat, expand_etaFactor (NeZero.ne 2),
    expand_invEtaFactor (NeZero.ne 2)]; ring

/-- Expansion of $1 / f_1^8$ in powers of $X$ and even-index Euler factors over any commutative
ring `R`:
$\frac{1}{f_1^8} = \frac{f_4^{28}}{f_2^{28} f_8^8} + 8 X \frac{f_4^{16}}{f_2^{24}} +
16 X^2 \frac{f_4^4 f_8^8}{f_2^{20}}$. -/
theorem invEtaFactor_pow_eight_eq :
    invEtaFactor R 1 ^ 8 = etaFactor R 4 ^ 28 * invEtaFactor R 2 ^ 28 * invEtaFactor R 8 ^ 8 +
      8 * X * (etaFactor R 4 ^ 16 * invEtaFactor R 2 ^ 24) +
      16 * X ^ 2 * (etaFactor R 4 ^ 4 * etaFactor R 8 ^ 8 * invEtaFactor R 2 ^ 20) := by
  calc invEtaFactor R 1 ^ 8
      = (invEtaFactor R 1 ^ 4) ^ 2 := by ring
    _ = etaFactor R 4 ^ 28 * invEtaFactor R 2 ^ 28 * invEtaFactor R 8 ^ 8 +
        8 * X * (etaFactor R 4 ^ 16 * invEtaFactor R 2 ^ 24) *
          (etaFactor R 8 ^ 4 * invEtaFactor R 8 ^ 4) +
        16 * X ^ 2 * (etaFactor R 4 ^ 4 * etaFactor R 8 ^ 8 * invEtaFactor R 2 ^ 20) := by
        rw [invEtaFactor_pow_four_eq]; ring
    _ = _ := by rw [etaFactor_pow_mul_invEtaFactor_pow, mul_one]

/-- Even $2$-dissection component of $1 / f_1^8$:
$\mathrm{dissect}_{2, 0}(1 / f_1^8) = \frac{f_2^{28}}{f_1^{28} f_4^8} +
16 X \frac{f_2^4 f_4^8}{f_1^{20}}$. -/
theorem dissect_two_zero_invEtaFactor_pow_eight :
    dissect 2 0 (invEtaFactor R 1 ^ 8) =
      etaFactor R 2 ^ 28 * invEtaFactor R 1 ^ 28 * invEtaFactor R 4 ^ 8 +
        16 * X * (etaFactor R 2 ^ 4 * etaFactor R 4 ^ 8 * invEtaFactor R 1 ^ 20) := by
  refine dissect_two_zero_of_eq (h := 8 * (etaFactor R 2 ^ 16 * invEtaFactor R 1 ^ 24)) ?_
  rw [invEtaFactor_pow_eight_eq]
  simp only [map_add, map_mul, map_pow, map_ofNat, expand_X, expand_etaFactor (NeZero.ne 2),
    expand_invEtaFactor (NeZero.ne 2)]; ring

/-- Odd $2$-dissection component of $1 / f_1^8$:
$\mathrm{dissect}_{2, 1}(1 / f_1^8) = 8 f_2^{16} / f_1^{24}$. -/
theorem dissect_two_one_invEtaFactor_pow_eight :
    dissect 2 1 (invEtaFactor R 1 ^ 8) = 8 * (etaFactor R 2 ^ 16 * invEtaFactor R 1 ^ 24) := by
  refine dissect_two_one_of_eq
    (g := etaFactor R 2 ^ 28 * invEtaFactor R 1 ^ 28 * invEtaFactor R 4 ^ 8 +
      16 * X * (etaFactor R 2 ^ 4 * etaFactor R 4 ^ 8 * invEtaFactor R 1 ^ 20)) ?_
  rw [invEtaFactor_pow_eight_eq]
  simp only [map_add, map_mul, map_pow, map_ofNat, expand_X, expand_etaFactor (NeZero.ne 2),
    expand_invEtaFactor (NeZero.ne 2)]; ring

end TwoDissections

/-! ### Concrete Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Benchmarks

/-- Linear coefficient $[X^1] f_1(X) = -1$ over any commutative ring `R`. -/
theorem coeff_one_etaFactor_one (R : Type*) [CommRing R] :
    coeff 1 (etaFactor R 1) = -1 := by
  rw [etaFactor_one, show (1 : ℕ) = pentagonal 1 by simp [pentagonal_def],
    coeff_pentagonalSeries_pentagonal]; simp

/-- Linear coefficient $[X^1](1 / f_1(X)^2) = 2$ over any commutative ring `R`. -/
theorem coeff_one_invEtaFactor_sq (R : Type*) [CommRing R] :
    coeff 1 (invEtaFactor R 1 ^ 2) = 2 := by
  simpa [coeff_zero_eq_constantCoeff] using
    congrArg (coeff 0) (dissect_two_one_invEtaFactor_sq (R := R))

/-- Linear coefficient $[X^1](1 / f_1(X)^4) = 4$ over any commutative ring `R`. -/
theorem coeff_one_invEtaFactor_pow_four (R : Type*) [CommRing R] :
    coeff 1 (invEtaFactor R 1 ^ 4) = 4 := by
  simpa [coeff_zero_eq_constantCoeff] using
    congrArg (coeff 0) (dissect_two_one_invEtaFactor_pow_four (R := R))

/-- Linear coefficient $[X^1](1 / f_1(X)^8) = 8$ over any commutative ring `R`. -/
theorem coeff_one_invEtaFactor_pow_eight (R : Type*) [CommRing R] :
    coeff 1 (invEtaFactor R 1 ^ 8) = 8 := by
  simpa [coeff_zero_eq_constantCoeff] using
    congrArg (coeff 0) (dissect_two_one_invEtaFactor_pow_eight (R := R))

/-- Modulus sharpness of `etaFactor_pow_prime_pow_zmod`: at $p = 2, k = 1$, the identity
$f_1^2 = f_2$ holds over $\mathbb{Z} / 2 \mathbb{Z}$ but fails modulo $p^{k + 1} = 4$. -/
theorem etaFactor_sq_ne_etaFactor_two_zmod_four :
    etaFactor (ZMod 4) 1 ^ 2 ≠ etaFactor (ZMod 4) 2 := by
  intro h; have hc := congrArg (coeff 1) h
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, coeff_zero_eq_constantCoeff_apply, constantCoeff_etaFactor,
    coeff_one_etaFactor_one, etaFactor_eq_expand (NeZero.ne 2),
    coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by decide)] at hc
  revert hc; decide

/-- Primality sharpness of `pow_prime_eq_expand_zmod`: for the composite modulus $n = 4$,
$f_1^4 \ne f_4$ in $(\mathbb{Z} / 4 \mathbb{Z})[\![X]\!]$ (their $X^2$-coefficients are $2$ and $0$
modulo $4$). -/
theorem etaFactor_pow_four_ne_etaFactor_four_zmod_four :
    etaFactor (ZMod 4) 1 ^ 4 ≠ etaFactor (ZMod 4) 4 := by
  intro h
  have hc2 : coeff 2 (etaFactor (ZMod 4) 1) = -1 := by
    rw [etaFactor_one, show (2 : ℕ) = pentagonal (-1) by simp [pentagonal_def],
      coeff_pentagonalSeries_pentagonal]; simp
  have hsq1 : coeff 1 (etaFactor (ZMod 4) 1 ^ 2) = 2 := by
    rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, coeff_zero_eq_constantCoeff_apply, constantCoeff_etaFactor,
      coeff_one_etaFactor_one]; decide
  have hsq2 : coeff 2 (etaFactor (ZMod 4) 1 ^ 2) = -1 := by
    rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_etaFactor, coeff_one_etaFactor_one, hc2]; decide
  have h4 := congrArg (coeff 2) h
  rw [show etaFactor (ZMod 4) 1 ^ 4 = (etaFactor (ZMod 4) 1 ^ 2) ^ 2 by ring, sq, coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h4
  dsimp only at h4
  rw [coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_etaFactor, hsq1, hsq2,
    etaFactor_eq_expand (NeZero.ne 4), coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by decide)] at h4
  revert h4; decide

end Benchmarks

end PaperLib.PowerSeries
