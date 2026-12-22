module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.NumberTheory.NewtonPolygon.Multiplicity
public import TauCeti.NumberTheory.NewtonPolygon.Radius
public import TauCeti.NumberTheory.Padics.LogGauge

import Mathlib.Algebra.Polynomial.Eval.Irreducible
import TauCeti.NumberTheory.NewtonPolygon.Irreducible
import TauCeti.NumberTheory.Padics.PadicVal.Nat
import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow

/-!
# Newton Polygons of Prime-Power Cyclotomic Shifts and $p$-adic Exponential and Logarithmic Series

Newton polygons, slope multisets, irreducibility, and convergence radii of $\Phi_{p^k}(X + 1)$,
$(X + 1)^{p^k} - 1$, $\exp(X) = \sum X^n / n!$, prime-power exponential truncations
$\sum_{n=0}^{p^m} X^n / n!$, and $\log(1 + X) = \sum_{n=1}^\infty (-1)^{n-1} X^n / n$ over
$\mathbb{Q}_p$ via `Polynomial.newtonPolygon`, `Polynomial.newtonSlopes`,
`PowerSeries.newtonPolygon`, `PowerSeries.newtonSlopeMultiplicity`, `PowerSeries.radius`, and
`TauCeti.padicRealValuation`.

## Main declarations

- `Nat.padicValNat_choose_prime_pow`,
  `Polynomial.irreducible_cyclotomic_prime_pow_comp_X_add_one_padic`,
  `Polynomial.newtonSlopes_cyclotomic_prime_pow_comp_X_add_one_padic`,
  `Polynomial.newtonSlopes_X_add_one_pow_prime_pow_sub_one`: Kummer binomial valuations, Eisenstein
  irreducibility of $\Phi_{p^k}(X + 1)$, and slopes of $(X + 1)^{p^k} - 1$ over $\mathbb{Q}_p$.
- `PowerSeries.newtonPolygon_exp_padic`, `PowerSeries.radius_exp_padic`,
  `PowerSeries.newtonSlopes_trunc_exp_prime_pow_padic`,
  `PowerSeries.irreducible_trunc_exp_prime_pow_padic`,
  `PowerSeries.irreducible_trunc_exp_prime_pow_rat`,
  `PowerSeries.newtonSlopes_trunc_four_exp_two_padic`: Newton polygon and radius of $\exp(X)$,
  Coleman--Schur irreducibility over $\mathbb{Q}_p$ and $\mathbb{Q}$, and degree-$3$ non-purity.
- `PowerSeries.newtonPolygon_log_padic_of_mem_Icc`,
  `PowerSeries.isFiniteFace_newtonPolygon_log_padic`,
  `PowerSeries.newtonSlopeMultiplicity_log_padic`, `PowerSeries.radius_log_padic`: piecewise-linear
  Newton polygon, finite faces, slope multiplicities, and radius of $\log(1 + X)$.
-/

public section

open TauCeti Filter Topology LinearGrowth
open scoped Polynomial ENNReal

/-! ### Prime-power Kummer binomial valuation and shared slope-data infrastructure -/

namespace Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-- Kummer's valuation formula for prime-power binomial coefficients: for every prime $p$ and
every integer $1 \le n \le p^k$, the $p$-adic valuation of $\binom{p^k}{n}$ equals $k - v_p(n)$. -/
theorem padicValNat_choose_prime_pow {k n : ℕ} (hn1 : 1 ≤ n) (hnk : n ≤ p ^ k) :
    padicValNat p ((p ^ k).choose n) = k - padicValNat p n := by
  have h := hp.out.emultiplicity_choose_prime_pow hnk (by omega)
  have hfin : FiniteMultiplicity p ((p ^ k).choose n) :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.out.ne_one, Nat.choose_pos hnk⟩
  rw [hfin.emultiplicity_eq_multiplicity] at h
  simp only [Nat.padicValNat_def]; exact ENat.natCast_inj.mp h

end Nat

section SharedSlopeInfrastructure

variable {p : ℕ} [hp : Fact p.Prime]

private lemma padicRealValuation_natCast_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    padicRealValuation p (n : ℚ_[p]) = ((padicValNat p n : ℝ) : WithTop ℝ) := by
  rw [← Rat.cast_natCast, padicRealValuation_eq_map,
    Padic.addValuation.apply (Rat.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)),
    WithTop.map_coe, Padic.valuation_ratCast, padicValRat.of_nat, ← Nat.padicValNat_def,
    Int.cast_natCast]

private lemma totient_prime_pow_succ_eq_sub (i : ℕ) :
    (p ^ (i + 1)).totient = p ^ (i + 1) - p ^ i := by
  rw [Nat.totient_prime_pow_succ hp.out i, mul_tsub, mul_one, ← pow_succ]

private lemma prime_pow_succ_sub_pos (i : ℕ) : 0 < p ^ (i + 1) - p ^ i :=
  Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self i))

private lemma prime_pow_succ_sub_lt (j : ℕ) :
    ((p ^ (j + 1) - p ^ j : ℕ) : ℝ) < ((p ^ (j + 1 + 1) - p ^ (j + 1) : ℕ) : ℝ) := by
  exact_mod_cast (by
    simp only [pow_succ, ← Nat.mul_sub_one]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self j))
      (Nat.sub_pos_of_lt hp.out.one_lt))

private lemma padicValNat_prime_pow_self (k : ℕ) : padicValNat p (p ^ k) = k := by
  have h : (padicValNat p (p ^ k) : ℤ) = k := by
    rw [Nat.padicValNat_def, ← padicValRat.of_nat, Nat.cast_pow, padicValRat.pow,
      padicValRat.self hp.out.one_lt, mul_one]
  exact_mod_cast h

private noncomputable def padicLogSlopeData (p : ℕ) (hp1 : 1 < p) : InfiniteSlopeData ℝ where
  start := 1
  initialHeight := 0
  slope j := -1 / ((p ^ (Nat.log p (j + 1) + 1) - p ^ Nat.log p (j + 1) : ℕ) : ℝ)
  monotone i j hij := by
    dsimp only; rw [neg_div, neg_div, neg_le_neg_iff]
    refine one_div_le_one_div_of_le
      (by exact_mod_cast Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hp1 (Nat.lt_succ_self _))) ?_
    exact_mod_cast (by
      simp only [pow_succ, ← Nat.mul_sub_one]
      exact Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by omega) (Nat.log_mono_right (by omega))))

private lemma padicLogSlopeData_heights_pos {n : ℕ} (hn : 1 ≤ n) :
    (padicLogSlopeData p hp.out.one_lt).heights n =
      ((∑ i ∈ Finset.range (n - 1),
        (padicLogSlopeData p hp.out.one_lt).slope i : ℝ) : WithTop ℝ) := by
  have h := (padicLogSlopeData p hp.out.one_lt).heights_start_add (n - 1)
  change (padicLogSlopeData p hp.out.one_lt).heights (1 + (n - 1)) =
    ((0 + ∑ i ∈ Finset.range (n - 1),
      (padicLogSlopeData p hp.out.one_lt).slope i : ℝ) : WithTop ℝ) at h
  rwa [Nat.add_sub_of_le hn, zero_add] at h

private lemma sum_Ico_padicLogSlopeData_slope {k m : ℕ} (hm : m ∈ Set.Icc (p ^ k) (p ^ (k + 1))) :
    ∑ i ∈ Finset.Ico (p ^ k - 1) (m - 1), (padicLogSlopeData p hp.out.one_lt).slope i =
      -((m : ℝ) - p ^ k) / ((p ^ (k + 1) - p ^ k : ℕ) : ℝ) := by
  have hp1 : 1 < p := hp.out.one_lt
  have hcongr : ∀ i ∈ Finset.Ico (p ^ k - 1) (m - 1),
      (padicLogSlopeData p hp1).slope i = -1 / ((p ^ (k + 1) - p ^ k : ℕ) : ℝ) := fun i hi ↦ by
    rw [Finset.mem_Ico] at hi; have hm2 := hm.2
    have hlog : Nat.log p (i + 1) = k :=
      (Nat.log_eq_iff (Or.inr ⟨hp1, by omega⟩)).mpr ⟨by omega, by omega⟩
    simp [padicLogSlopeData, hlog]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    show m - 1 - (p ^ k - 1) = m - p ^ k by have := Nat.one_le_pow k p hp.out.pos; omega,
    Nat.cast_sub hm.1, Nat.cast_pow]; ring

private lemma padicLogSlopeData_heights_prime_pow (k : ℕ) :
    (padicLogSlopeData p hp.out.one_lt).heights (p ^ k) = ((-(k : ℝ) : ℝ) : WithTop ℝ) := by
  induction k with
  | zero => simpa [padicLogSlopeData] using (padicLogSlopeData p hp.out.one_lt).heights_start
  | succ k ih =>
    have h1 := WithTop.coe_injective
      ((padicLogSlopeData_heights_pos (p := p) (Nat.one_le_pow k p hp.out.pos)).symm.trans ih)
    have hmem : p ^ (k + 1) ∈ Set.Icc (p ^ k) (p ^ (k + 1)) :=
      ⟨Nat.pow_le_pow_right hp.out.pos (Nat.le_succ k), le_rfl⟩
    have hpos : ((p ^ (k + 1) - p ^ k : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (prime_pow_succ_sub_pos (p := p) k).ne'
    rw [padicLogSlopeData_heights_pos (p := p) (Nat.one_le_pow (k + 1) p hp.out.pos),
      WithTop.coe_eq_coe, ← Finset.sum_range_add_sum_Ico _ (Nat.sub_le_sub_right hmem.1 1), h1,
      sum_Ico_padicLogSlopeData_slope hmem, Nat.cast_pow,
      ← show ((p ^ (k + 1) - p ^ k : ℕ) : ℝ) = (p ^ (k + 1) : ℝ) - p ^ k by
        exact_mod_cast Nat.cast_sub hmem.1]
    field_simp; push_cast; ring

private lemma padicLogSlopeData_heights_of_mem_Icc {k n : ℕ}
    (hn : n ∈ Set.Icc (p ^ k) (p ^ (k + 1))) :
    (padicLogSlopeData p hp.out.one_lt).heights n =
      ((-(k : ℝ) - ((n : ℝ) - p ^ k) / ((p ^ (k + 1) - p ^ k : ℕ) : ℝ) : ℝ) : WithTop ℝ) := by
  have h1 := padicLogSlopeData_heights_pos (p := p) (Nat.one_le_pow k p hp.out.pos)
  have h2 := padicLogSlopeData_heights_pos (p := p) ((Nat.one_le_pow k p hp.out.pos).trans hn.1)
  have h1' := WithTop.coe_injective (h1.symm.trans (padicLogSlopeData_heights_prime_pow k))
  rw [h2, WithTop.coe_eq_coe, ← Finset.sum_range_add_sum_Ico _ (Nat.sub_le_sub_right hn.1 1),
    h1', sum_Ico_padicLogSlopeData_slope hn]; ring

private lemma padicLogSlopeData_heights_le_neg_padicValNat {n : ℕ} (hn : 1 ≤ n) :
    (padicLogSlopeData p hp.out.one_lt).heights n ≤
      ((-(padicValNat p n : ℝ) : ℝ) : WithTop ℝ) := by
  have hp1 : 1 < p := hp.out.one_lt; set k := Nat.log p n
  have hk_mem : n ∈ Set.Icc (p ^ k) (p ^ (k + 1)) :=
    ⟨Nat.pow_log_le_self p (by omega), (Nat.lt_pow_succ_log_self hp1 n).le⟩
  rw [padicLogSlopeData_heights_of_mem_Icc hk_mem, WithTop.coe_le_coe]
  have hj_dvd : p ^ padicValNat p n ∣ n := by
    rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p n
  have hjk : (padicValNat p n : ℝ) ≤ k :=
    Nat.cast_le.mpr ((Nat.le_log_iff_pow_le hp1 (by omega)).mpr (Nat.le_of_dvd hn hj_dvd))
  have hnonneg : (0 : ℝ) ≤ ((n : ℝ) - p ^ k) / ((p ^ (k + 1) - p ^ k : ℕ) : ℝ) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast hk_mem.1))
      (by exact_mod_cast (prime_pow_succ_sub_pos (p := p) k).le)
  linarith

private lemma convex_eq_prime_pow_chord {H : ℕ → WithTop ℝ} (hconv : IsConvexSeq H) {i n : ℕ}
    {a : ℝ} (hn : n ∈ Set.Icc (p ^ i) (p ^ (i + 1))) (hleft : H (p ^ i) = (a : WithTop ℝ))
    (hright : H (p ^ (i + 1)) = ((a - 1 : ℝ) : WithTop ℝ))
    (hlower : ((a - ((n : ℝ) - p ^ i) / ((p ^ (i + 1) - p ^ i : ℕ) : ℝ) : ℝ) : WithTop ℝ) ≤ H n) :
    H n = ((a - ((n : ℝ) - p ^ i) / ((p ^ (i + 1) - p ^ i : ℕ) : ℝ) : ℝ) : WithTop ℝ) := by
  set σ : ℝ := -1 / ((p ^ (i + 1) - p ^ i : ℕ) : ℝ); set c : ℝ := a - σ * (p ^ i : ℝ)
  have hr : H (p ^ (i + 1)) = ((c + σ * (p ^ (i + 1) : ℕ) : ℝ) : WithTop ℝ) := by
    rw [hright, WithTop.coe_eq_coe]; dsimp [c, σ]
    have hpos : ((p ^ (i + 1) - p ^ i : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (prime_pow_succ_sub_pos (p := p) i).ne'
    have hmul : (-1 / ((p ^ (i + 1) - p ^ i : ℕ) : ℝ)) * ((p ^ (i + 1) : ℝ) - p ^ i) = -1 := by
      rw [← show ((p ^ (i + 1) - p ^ i : ℕ) : ℝ) = (p ^ (i + 1) : ℝ) - p ^ i by
        exact_mod_cast Nat.cast_sub (Nat.pow_le_pow_right hp.out.pos (Nat.le_succ i))]; field_simp
    push_cast at hmul ⊢; linarith
  rw [hconv.eq_affine_of_affine_le
    (by rw [hleft, WithTop.coe_eq_coe]; dsimp [c]; push_cast; ring) hr hn.1 hn.2
    ((WithTop.coe_le_coe.mpr (le_of_eq (by dsimp [c, σ]; ring))).trans hlower), WithTop.coe_eq_coe]
  dsimp [c, σ]; ring

end SharedSlopeInfrastructure

/-! ### Prime-power cyclotomic and binomial shifts over $\mathbb{Q}_p$ -/

namespace Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

/-- Over $\mathbb{Q}_p$, $\Phi_{p^k}(X + 1)$ is monic. -/
theorem monic_cyclotomic_prime_pow_comp_X_add_one_padic (k : ℕ) :
    ((cyclotomic (p ^ k) ℚ_[p]).comp (X + 1)).Monic :=
  monic_cyclotomic_comp_X_add_one (p ^ k)

/-- For $k \ge 1$, $\Phi_{p^k}(X + 1)$ over $\mathbb{Q}_p$ has degree $p^k - p^{k-1}$. -/
theorem natDegree_cyclotomic_prime_pow_comp_X_add_one_padic {k : ℕ} (hk : 1 ≤ k) :
    ((cyclotomic (p ^ k) ℚ_[p]).comp (X + 1)).natDegree = p ^ k - p ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [natDegree_cyclotomic_comp_X_add_one, Nat.add_sub_cancel, totient_prime_pow_succ_eq_sub]

/-- For $k \ge 1$, the constant coefficient of $\Phi_{p^k}(X + 1)$ over $\mathbb{Q}_p$ is $p$. -/
theorem coeff_zero_cyclotomic_prime_pow_comp_X_add_one_padic {k : ℕ} (hk : 1 ≤ k) :
    ((cyclotomic (p ^ k) ℚ_[p]).comp (X + 1)).coeff 0 = p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact coeff_zero_cyclotomic_prime_pow_comp_X_add_one p m

/-- The leading coefficient of $\Phi_{p^k}(X + 1) \in \mathbb{Q}_p[X]$ has valuation $0$. -/
@[simp]
theorem padicRealValuation_leadingCoeff_cyclotomic_prime_pow_comp_X_add_one (k : ℕ) :
    padicRealValuation p ((cyclotomic (p ^ k) ℚ_[p]).comp (X + 1)).leadingCoeff = 0 := by
  rw [(monic_cyclotomic_comp_X_add_one (p ^ k)).leadingCoeff, AddValuation.map_one]

/-- For $k \ge 1$, the constant coefficient of $\Phi_{p^k}(X + 1)$ over $\mathbb{Q}_p$ has $p$-adic
valuation $1$. -/
theorem padicRealValuation_coeff_zero_cyclotomic_prime_pow_comp_X_add_one {k : ℕ} (hk : 1 ≤ k) :
    padicRealValuation p (((cyclotomic (p ^ k) ℚ_[p]).comp (X + 1)).coeff 0) = 1 := by
  rw [coeff_zero_cyclotomic_prime_pow_comp_X_add_one_padic hk, padicRealValuation_p]

/-- For $k \ge 1$, every intermediate coefficient of $\Phi_{p^k}(X + 1)$ over $\mathbb{Q}_p$ below
degree $\varphi(p^k)$ has $p$-adic valuation at least $1$. -/
theorem one_le_padicRealValuation_coeff_cyclotomic_prime_pow_comp_X_add_one {k n : ℕ} (hk : 1 ≤ k)
    (hn : 0 < n) (hnd : n < ((cyclotomic (p ^ k) ℚ_[p]).comp (X + 1)).natDegree) :
    1 ≤ padicRealValuation p (((cyclotomic (p ^ k) ℚ_[p]).comp (X + 1)).coeff n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hZ := cyclotomic_prime_pow_comp_X_add_one_isDistinguishedAt p
    (Ideal.mem_span_singleton_self (p : ℤ)) (m + 1)
  rw [natDegree_cyclotomic_comp_X_add_one] at hnd
  have hnpos : 1 ≤ n := hn
  have hdegZ : ((cyclotomic (p ^ (m + 1)) ℤ).comp (X + 1)).natDegree = (p ^ (m + 1)).totient :=
    natDegree_cyclotomic_comp_X_add_one _
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hZ.mem (hdegZ.symm ▸ hnd))
  have hmap : ((cyclotomic (p ^ (m + 1)) ℚ_[p]).comp (X + 1)).coeff n =
      (((cyclotomic (p ^ (m + 1)) ℤ).comp (X + 1)).coeff n : ℚ_[p]) := by
    rw [← show ((cyclotomic (p ^ (m + 1)) ℤ).comp (X + 1)).map (Int.castRingHom ℚ_[p]) =
      (cyclotomic (p ^ (m + 1)) ℚ_[p]).comp (X + 1) by simp [Polynomial.map_comp],
      Polynomial.coeff_map, Int.coe_castRingHom]
  rw [hmap, hc, Int.cast_mul, Int.cast_natCast, AddValuation.map_mul, padicRealValuation_p]
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  · rw [padicRealValuation_eq_map, Padic.addValuation.apply (Int.cast_ne_zero.mpr hc0),
      WithTop.map_coe, Padic.valuation_intCast, Int.cast_natCast, ← WithTop.coe_one,
      ← WithTop.coe_add, WithTop.coe_le_coe]
    linarith [Nat.cast_nonneg (α := ℝ) (padicValInt p c)]

/-- For $k \ge 1$, $\Phi_{p^k}(X + 1)$ is irreducible in $\mathbb{Q}_p[X]$ by the Eisenstein
Newton-polygon criterion. -/
theorem irreducible_cyclotomic_prime_pow_comp_X_add_one_padic {k : ℕ} (hk : 1 ≤ k) :
    Irreducible ((cyclotomic (p ^ k) ℚ_[p]).comp (X + 1)) :=
  irreducible_of_eisenstein (fun _ hx ↦ exists_int_padicRealValuation hx)
    (padicRealValuation_leadingCoeff_cyclotomic_prime_pow_comp_X_add_one k)
    (padicRealValuation_coeff_zero_cyclotomic_prime_pow_comp_X_add_one hk)
    (fun _ hn hnd ↦ one_le_padicRealValuation_coeff_cyclotomic_prime_pow_comp_X_add_one hk hn hnd)

/-- For $k \ge 1$, $\Phi_{p^k}(X + 1)$ over $\mathbb{Q}_p$ is pure of slope $-1 / \varphi(p^k)$ with
multiplicity $\varphi(p^k)$. -/
theorem newtonSlopes_cyclotomic_prime_pow_comp_X_add_one_padic {k : ℕ} (hk : 1 ≤ k) :
    ((cyclotomic (p ^ k) ℚ_[p]).comp (X + 1)).newtonSlopes (padicRealValuation p) =
      Multiset.replicate (p ^ k).totient (-1 / ((p ^ k).totient : ℝ)) := by
  have heis := newtonSlopes_eq_replicate_of_eisenstein
    (padicRealValuation_leadingCoeff_cyclotomic_prime_pow_comp_X_add_one (p := p) k)
    (padicRealValuation_coeff_zero_cyclotomic_prime_pow_comp_X_add_one hk)
    (fun _ hn hnd ↦ one_le_padicRealValuation_coeff_cyclotomic_prime_pow_comp_X_add_one hk hn hnd)
  rw [natDegree_cyclotomic_comp_X_add_one] at heis; rw [heis, neg_div, one_div]

/-- The finite slope multiset of $(X + 1)^{p^k} - 1$ over $\mathbb{Q}_p$ is the sum over
$0 \le i < k$ of $p^{i+1} - p^i$ copies of $-1 / (p^{i+1} - p^i)$. -/
theorem newtonSlopes_X_add_one_pow_prime_pow_sub_one (k : ℕ) :
    ((X + 1 : ℚ_[p][X]) ^ (p ^ k) - 1).newtonSlopes (padicRealValuation p) =
      ∑ i ∈ Finset.range k,
        Multiset.replicate (p ^ (i + 1) - p ^ i) (-1 / ((p ^ (i + 1) - p ^ i : ℕ) : ℝ)) := by
  rw [show ((X + 1 : ℚ_[p][X]) ^ (p ^ k) - 1) =
      ∏ m ∈ Finset.range (k + 1), (cyclotomic (p ^ m) ℚ_[p]).comp (X + 1) by
    simpa [add_comm] using (prod_range_cyclotomic_prime_pow_comp_X_add_one (R := ℚ_[p]) p k).symm,
    newtonSlopes_prod (padicRealValuation p) (Finset.range (k + 1)) _
      (fun m _ ↦ (monic_cyclotomic_comp_X_add_one (p ^ m)).newtonPolygon_ne_top _),
    Finset.sum_range_succ', show ((cyclotomic (p ^ 0) ℚ_[p]).comp (X + 1)).newtonSlopes
      (padicRealValuation p) = 0 by
    rw [show (cyclotomic (p ^ 0) ℚ_[p]).comp (X + 1) = X by simp, ← monomial_one_one_eq_X,
      newtonSlopes_monomial], add_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [newtonSlopes_cyclotomic_prime_pow_comp_X_add_one_padic (Nat.succ_pos i),
      totient_prime_pow_succ_eq_sub]

private lemma padicRealValuation_coeff_X_add_one_pow_prime_pow_sub_one (k n : ℕ) :
    padicRealValuation p (((X + 1 : ℚ_[p][X]) ^ (p ^ k) - 1).coeff n) =
      if 1 ≤ n ∧ n ≤ p ^ k then (((k - padicValNat p n : ℕ) : ℝ) : WithTop ℝ) else ⊤ := by
  have hexp : (X + 1 : ℚ_[p][X]) ^ (p ^ k) =
      ∑ m ∈ Finset.range (p ^ k + 1), C (((p ^ k).choose m : ℕ) : ℚ_[p]) * X ^ m := by
    rw [add_pow]; exact Finset.sum_congr rfl fun m _ ↦ by simp [mul_comm]
  rw [coeff_sub, hexp, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range, coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [AddValuation.map_zero]
  · rw [ite_eq_right hn.ne', sub_zero]
    by_cases hnk : n ≤ p ^ k
    · rw [ite_eq_left (Nat.lt_succ_of_le hnk), ite_eq_left ⟨hn, hnk⟩,
        padicRealValuation_natCast_of_ne_zero (Nat.choose_pos hnk).ne',
        Nat.padicValNat_choose_prime_pow hn hnk]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), AddValuation.map_zero]

private lemma newtonPolygon_X_add_one_pow_prime_pow_sub_one_apply (k n : ℕ) :
    ((X + 1 : ℚ_[p][X]) ^ (p ^ k) - 1).newtonPolygon (padicRealValuation p) n =
      if n ≤ p ^ k then
        ((k : ℝ) : WithTop ℝ) + (padicLogSlopeData p hp.out.one_lt).heights n
      else ⊤ := by
  have hp1 : 1 < p := hp.out.one_lt; have h1pk : 1 ≤ p ^ k := Nat.one_le_pow k p hp.out.pos
  let d : FiniteSlopeData ℝ :=
    { start := 1, initialHeight := k, length := p ^ k - 1
      slope := fun j ↦ (padicLogSlopeData p hp1).slope j
      monotone := fun _ _ hij ↦ (padicLogSlopeData p hp1).monotone hij }
  have hd_eq : (fun m ↦ if m ≤ p ^ k then
      ((k : ℝ) : WithTop ℝ) + (padicLogSlopeData p hp1).heights m else ⊤) = d.heights := by
    funext m
    by_cases hm_in : 1 ≤ m ∧ m ≤ p ^ k
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm_in.1; have hj : j ≤ p ^ k - 1 := by omega
      have h1 := d.heights_start_add (k := j) hj
      change d.heights (1 + j) = ((k + prefixSum j d.slope : ℝ) : WithTop ℝ) at h1
      rw [ite_eq_left hm_in.2, padicLogSlopeData_heights_pos hm_in.1, Nat.add_sub_cancel_left,
        h1, prefixSum_eq_sum_range, min_eq_left hj, ← WithTop.coe_add]
    · rw [d.heights_eq_top_iff.mpr (by dsimp [d]; omega)]
      split_ifs with hle
      · obtain rfl : m = 0 := by omega
        rw [(padicLogSlopeData p hp1).heights_eq_top_iff.mpr (by simp [padicLogSlopeData]),
          add_top]
      · rfl
  have hminor : d.heights ≤ fun m ↦
      padicRealValuation p (((X + 1 : ℚ_[p][X]) ^ (p ^ k) - 1).coeff m) := hd_eq ▸ fun m ↦ by
    dsimp only; rw [padicRealValuation_coeff_X_add_one_pow_prime_pow_sub_one]
    by_cases hm_in : 1 ≤ m ∧ m ≤ p ^ k
    · rw [ite_eq_left hm_in.2, ite_eq_left hm_in]
      refine (add_le_add_right (padicLogSlopeData_heights_le_neg_padicValNat hm_in.1) _).trans ?_
      have hj_dvd : p ^ padicValNat p m ∣ m := Nat.padicValNat_def ▸ pow_multiplicity_dvd p m
      have hjk := (Nat.pow_le_pow_iff_right hp1).mp ((Nat.le_of_dvd hm_in.1 hj_dvd).trans hm_in.2)
      rw [← WithTop.coe_add, WithTop.coe_le_coe, Nat.cast_sub hjk]; linarith
    · rw [ite_eq_right hm_in]; exact le_top
  have hle_np : (fun m ↦ if m ≤ p ^ k then ((k : ℝ) : WithTop ℝ) +
      (padicLogSlopeData p hp1).heights m else ⊤) ≤ _ :=
    hd_eq.symm ▸ Polynomial.le_newtonPolygon d.isConvexSeq_heights hminor
  refine le_antisymm ?_ (hle_np n)
  by_cases hn_in : 1 ≤ n ∧ n ≤ p ^ k
  · have hpi_eq (i : ℕ) (hik : i ≤ k) :
        ((X + 1 : ℚ_[p][X]) ^ (p ^ k) - 1).newtonPolygon (padicRealValuation p) (p ^ i) =
          (((k - i : ℕ) : ℝ) : WithTop ℝ) := by
      refine le_antisymm ((Polynomial.newtonPolygon_le _ _ (p ^ i)).trans ?_)
        (le_trans ?_ (hle_np (p ^ i)))
      · rw [padicRealValuation_coeff_X_add_one_pow_prime_pow_sub_one,
          ite_eq_left ⟨Nat.one_le_pow i p hp.out.pos, Nat.pow_le_pow_right hp.out.pos hik⟩,
          padicValNat_prime_pow_self]
      · dsimp only; rw [ite_eq_left (Nat.pow_le_pow_right hp.out.pos hik),
          padicLogSlopeData_heights_prime_pow, ← WithTop.coe_add, WithTop.coe_le_coe,
          Nat.cast_sub hik]; linarith
    rcases eq_or_lt_of_le hn_in.2 with rfl | hlt_pk
    · rw [hpi_eq k le_rfl, ite_eq_left le_rfl, padicLogSlopeData_heights_prime_pow,
        ← WithTop.coe_add, WithTop.coe_le_coe]; simp
    · set i := Nat.log p n
      have hik : i < k := (Nat.log_lt_iff_lt_pow hp1 (by omega)).mpr hlt_pk
      have hn_mem : n ∈ Set.Icc (p ^ i) (p ^ (i + 1)) :=
        ⟨Nat.pow_log_le_self p (by omega), (Nat.lt_pow_succ_log_self hp1 n).le⟩
      have hright : ((X + 1 : ℚ_[p][X]) ^ (p ^ k) - 1).newtonPolygon
          (padicRealValuation p) (p ^ (i + 1)) = ((((k - i : ℕ) : ℝ) - 1 : ℝ) : WithTop ℝ) := by
        rw [hpi_eq (i + 1) hik, WithTop.coe_eq_coe, Nat.cast_sub hik, Nat.cast_sub hik.le]
        push_cast; ring
      have hlow : ((((k - i : ℕ) : ℝ) - ((n : ℝ) - p ^ i) /
          ((p ^ (i + 1) - p ^ i : ℕ) : ℝ) : ℝ) : WithTop ℝ) =
          if n ≤ p ^ k then ((k : ℝ) : WithTop ℝ) + (padicLogSlopeData p hp1).heights n else ⊤ := by
        rw [ite_eq_left hn_in.2, padicLogSlopeData_heights_of_mem_Icc hn_mem, ← WithTop.coe_add,
          WithTop.coe_eq_coe, Nat.cast_sub hik.le]; ring
      exact (convex_eq_prime_pow_chord
        (((X + 1 : ℚ_[p][X]) ^ (p ^ k) - 1).isConvexSeq_newtonPolygon (padicRealValuation p))
        hn_mem (hpi_eq i hik.le) hright (hlow.trans_le (hle_np n))).trans_le hlow.le
  · split_ifs with hle
    · obtain rfl : n = 0 := by omega
      rw [(padicLogSlopeData p hp1).heights_eq_top_iff.mpr (by simp [padicLogSlopeData]), add_top]
      exact le_top
    · exact le_top

/-- At every prime power $p^i$ ($0 \le i \le k$), the Newton polygon of $(X + 1)^{p^k} - 1$ over
$\mathbb{Q}_p$ has exact height $k - i$ (including $k = 0$, $i = 0$ where $(X + 1) - 1 = X$ has
height $0$ at $1$). -/
theorem newtonPolygon_X_add_one_pow_prime_pow_sub_one_prime_pow {k i : ℕ} (hik : i ≤ k) :
    ((X + 1 : ℚ_[p][X]) ^ (p ^ k) - 1).newtonPolygon (padicRealValuation p) (p ^ i) =
      ((k - i : ℕ) : WithTop ℝ) := by
  rw [newtonPolygon_X_add_one_pow_prime_pow_sub_one_apply,
    ite_eq_left (Nat.pow_le_pow_right hp.out.pos hik), padicLogSlopeData_heights_prime_pow,
    ← WithTop.coe_add, ← WithTop.coe_natCast, WithTop.coe_eq_coe, Nat.cast_sub hik]; ring

/-- On each prime-power interval $p^i \le n \le p^{i+1}$ ($0 \le i < k$), the Newton polygon of
$(X + 1)^{p^k} - 1$ over $\mathbb{Q}_p$ is given by linear interpolation of slope
$-1 / (p^{i+1} - p^i)$ from $(p^i, k - i)$ to $(p^{i+1}, k - i - 1)$. -/
theorem newtonPolygon_X_add_one_pow_prime_pow_sub_one_of_mem_Icc {k i n : ℕ} (hik : i < k)
    (hn : n ∈ Set.Icc (p ^ i) (p ^ (i + 1))) :
    ((X + 1 : ℚ_[p][X]) ^ (p ^ k) - 1).newtonPolygon (padicRealValuation p) n =
      (((k - i : ℕ) - (n - p ^ i : ℝ) / (p ^ (i + 1) - p ^ i : ℕ) : ℝ) : WithTop ℝ) := by
  have hnk : n ≤ p ^ k := hn.2.trans (Nat.pow_le_pow_right hp.out.pos hik)
  rw [newtonPolygon_X_add_one_pow_prime_pow_sub_one_apply, ite_eq_left hnk,
    padicLogSlopeData_heights_of_mem_Icc hn, ← WithTop.coe_add, WithTop.coe_eq_coe,
    Nat.cast_sub hik.le]; ring

end Polynomial

/-! ### Formal $p$-adic exponential series and prime-power truncated exponentials -/

namespace PowerSeries

section ExpPadic

variable {p : ℕ} [hp : Fact p.Prime]

/-- By Legendre's digit-sum formula, the $n$-th coefficient $1 / n!$ of `PowerSeries.exp ℚ_[p]` has
$p$-adic valuation $-(n - s_p(n)) / (p - 1)$, where $s_p(n)$ is the sum of the base-$p$ digits of
$n$. -/
theorem padicRealValuation_coeff_exp (n : ℕ) :
    padicRealValuation p ((PowerSeries.exp ℚ_[p]).coeff n) =
      ((-(n - (p.digits n).sum : ℝ) / (p - 1 : ℕ) : ℝ) : WithTop ℝ) := by
  have hpnz : (algebraMap ℚ ℚ_[p] (1 / (n.factorial : ℚ))) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ ℚ_[p]).injective).mpr
      (one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
  rw [coeff_exp, padicRealValuation_eq_map, Padic.addValuation.apply hpnz, WithTop.map_coe,
    Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Padic.valuation_ratCast, one_div,
    padicValRat.inv, padicValRat.of_nat, Int.cast_neg, Int.cast_natCast, WithTop.coe_eq_coe,
    eq_div_iff (by exact_mod_cast (Nat.sub_pos_of_lt hp.out.one_lt).ne' : ((p - 1 : ℕ) : ℝ) ≠ 0)]
  have h1 := congrArg (Nat.cast (R := ℝ)) (hp.out.sub_one_mul_multiplicity_factorial (n := n))
  rw [Nat.cast_mul, Nat.cast_sub (Nat.digit_sum_le p n)] at h1; linarith

private lemma padicRealValuation_coeff_exp_prime_pow (k : ℕ) :
    padicRealValuation p ((PowerSeries.exp ℚ_[p]).coeff (p ^ k)) =
      ((-(p ^ k - 1 : ℝ) / (p - 1 : ℕ) : ℝ) : WithTop ℝ) := by
  have hsum : (p.digits (p ^ k)).sum = 1 := by
    rw [← mul_one (p ^ k), Nat.digits_base_pow_mul hp.out.one_lt one_pos,
      Nat.digits_of_lt p 1 one_ne_zero hp.out.one_lt]; simp
  rw [padicRealValuation_coeff_exp, hsum, Nat.cast_one, Nat.cast_pow]

private lemma exp_affine_minorant (m : ℕ) :
    ((0 + (-1 / ((p - 1 : ℕ) : ℝ)) * m : ℝ) : WithTop ℝ) ≤
      padicRealValuation p ((PowerSeries.exp ℚ_[p]).coeff m) := by
  have hp1 : (0 : ℝ) < (p - 1 : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hp.out.one_lt
  rw [padicRealValuation_coeff_exp, WithTop.coe_le_coe,
    show 0 + -1 / ((p - 1 : ℕ) : ℝ) * m = -(m : ℝ) / (p - 1 : ℕ) by ring,
    div_le_div_iff_of_pos_right hp1]
  linarith [Nat.cast_nonneg (α := ℝ) (p.digits m).sum]

/-- The Newton polygon of `PowerSeries.exp ℚ_[p]` with respect to `padicRealValuation p` is the
exact linear ray $n \mapsto -n / (p - 1)$. -/
@[simp]
theorem newtonPolygon_exp_padic (n : ℕ) :
    (PowerSeries.exp ℚ_[p]).newtonPolygon (padicRealValuation p) n =
      ((-(n : ℝ) / (p - 1 : ℕ) : ℝ) : WithTop ℝ) := by
  have hH_le := PowerSeries.le_newtonPolygon
    (isConvexSeq_affine 0 (-1 / ((p - 1 : ℕ) : ℝ))) (exp_affine_minorant (p := p))
  have hadm : IsAdmissible fun m ↦ padicRealValuation p ((PowerSeries.exp ℚ_[p]).coeff m) :=
    (isConvexSeq_affine 0 (-1 / ((p - 1 : ℕ) : ℝ))).isAdmissible.mono exp_affine_minorant
  have h0 : (PowerSeries.exp ℚ_[p]).newtonPolygon (padicRealValuation p) 0 = 0 := by
    rw [PowerSeries.newtonPolygon_eq_of_order_eq (v := padicRealValuation p) hadm
      (by simp [PowerSeries.order_exp]), coeff_zero_eq_constantCoeff, constantCoeff_exp,
      AddValuation.map_one]
  refine le_antisymm ?_ (by convert hH_le n using 2; ring)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h0]
  have hfin (m : ℕ) : (PowerSeries.exp ℚ_[p]).newtonPolygon (padicRealValuation p) m ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [padicRealValuation_coeff_exp]; exact WithTop.coe_ne_top)
      (PowerSeries.newtonPolygon_le hadm m)
  rw [← WithTop.coe_untop₀_of_ne_top (hfin n), WithTop.coe_le_coe]
  by_contra hgt; push Not at hgt
  set ε := ((PowerSeries.exp ℚ_[p]).newtonPolygon (padicRealValuation p) n).untop₀ -
    (-(n : ℝ) / (p - 1 : ℕ))
  have htend : Tendsto (fun k : ℕ ↦ ((p : ℝ) ^ k) * (ε / n)) atTop atTop :=
    Tendsto.atTop_mul_const (div_pos (sub_pos.mpr hgt) (Nat.cast_pos.mpr hn))
      (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.out.one_lt))
  obtain ⟨k, hk1, hk2⟩ := ((eventually_gt_atTop n).and
    (htend.eventually_gt_atTop (1 / ((p - 1 : ℕ) : ℝ)))).exists
  have hk1' : n < p ^ k := lt_of_lt_of_le hk1 (Nat.lt_pow_self hp.out.one_lt).le
  have hchord := ((PowerSeries.exp ℚ_[p]).isConvexSeq_newtonPolygon
    (padicRealValuation p)).chord_inequality (hfin 0) (hfin (p ^ k)) (Nat.zero_le n) hk1'.le
  have hle_pk := PowerSeries.newtonPolygon_le hadm (p ^ k)
  rw [padicRealValuation_coeff_exp_prime_pow, ← WithTop.coe_untop₀_of_ne_top (hfin (p ^ k)),
    WithTop.coe_le_coe] at hle_pk
  rw [h0, WithTop.untop₀_zero, Nat.cast_zero, sub_zero, mul_zero, zero_add, sub_zero, Nat.cast_pow,
    show ((PowerSeries.exp ℚ_[p]).newtonPolygon (padicRealValuation p) n).untop₀ =
      -(n : ℝ) / (p - 1 : ℕ) + ε by dsimp [ε]; ring] at hchord
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiv : ((p : ℝ) ^ k) * (-(n : ℝ) / (p - 1 : ℕ) + ε) / n ≤ -(p ^ k - 1 : ℝ) / (p - 1 : ℕ) :=
    (div_le_iff₀ hnR).mpr (by linarith [hchord.trans (mul_le_mul_of_nonneg_left hle_pk hnR.le)])
  rw [show ((p : ℝ) ^ k) * (-(n : ℝ) / (p - 1 : ℕ) + ε) / n =
    -((p : ℝ) ^ k) / (p - 1 : ℕ) + ((p : ℝ) ^ k) * (ε / n) by field_simp] at hdiv
  linarith [show -(p ^ k - 1 : ℝ) / (p - 1 : ℕ) =
    -((p : ℝ) ^ k) / (p - 1 : ℕ) + 1 / ((p - 1 : ℕ) : ℝ) by ring]

/-- The convergence radius of `PowerSeries.exp ℚ_[p]` over $\mathbb{Q}_p$ is $p^{-1 / (p - 1)}$. -/
@[simp]
theorem radius_exp_padic :
    (PowerSeries.exp ℚ_[p]).radius = ENNReal.ofReal ((p : ℝ) ^ (-1 / ((p : ℝ) - 1))) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hadm : IsAdmissible fun m ↦ padicRealValuation p ((PowerSeries.exp ℚ_[p]).coeff m) :=
    (isConvexSeq_affine 0 (-1 / ((p - 1 : ℕ) : ℝ))).isAdmissible.mono exp_affine_minorant
  have hlin : (linearGrowthInf fun n ↦
      (padicRealValuation p ((PowerSeries.exp ℚ_[p]).coeff n)).toEReal) =
      ((-1 / ((p : ℝ) - 1) : ℝ) : EReal) := by
    rw [← (PowerSeries.isLowerConvexEnvelope_newtonPolygon hadm).linearGrowthInf_eq]
    have hfun : (fun n : ℕ ↦ ((PowerSeries.exp ℚ_[p]).newtonPolygon
        (padicRealValuation p) n).toEReal) =
        fun n : ℕ ↦ ((-1 / ((p : ℝ) - 1) : ℝ) : EReal) * n := funext fun n ↦ by
      rw [newtonPolygon_exp_padic, WithTop.toEReal_coe, Nat.cast_sub hp.out.one_le, Nat.cast_one,
        ← EReal.coe_natCast, ← EReal.coe_mul]; congr 1; ring
    rw [hfun, linearGrowthInf_const_mul_self]
  exact PowerSeries.radius_eq_ofReal_rpow (PowerSeries.exp ℚ_[p]) (padicRealValuation p) hp1
    (fun _ hx ↦ norm_eq_rpow_neg_padicRealValuation hx) hlin

end ExpPadic

section TruncExpGeneral

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Over any nontrivial $\mathbb{Q}$-algebra $A$, `PowerSeries.trunc (N + 1) (PowerSeries.exp A)`
has natural degree $N$. -/
@[simp]
theorem natDegree_trunc_exp [Nontrivial A] (N : ℕ) :
    (PowerSeries.trunc (N + 1) (PowerSeries.exp A)).natDegree = N := by
  refine le_antisymm (Nat.lt_succ_iff.mp (PowerSeries.natDegree_trunc_lt _ N))
    (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [PowerSeries.coeff_trunc, ite_eq_left (Nat.lt_succ_self N), PowerSeries.coeff_exp]
  exact (map_ne_zero_iff (algebraMap ℚ A) (RingHom.injective (algebraMap ℚ A))).mpr
    (one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)))

/-- Over any $\mathbb{Q}$-algebra $A$, the constant coefficient of
`PowerSeries.trunc (N + 1) (PowerSeries.exp A)` equals $1$. -/
@[simp]
theorem coeff_zero_trunc_exp (N : ℕ) :
    (PowerSeries.trunc (N + 1) (PowerSeries.exp A)).coeff 0 = 1 := by
  rw [PowerSeries.coeff_trunc, ite_eq_left (Nat.succ_pos N),
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp]

end TruncExpGeneral

section TruncExpPrimePow

variable {p : ℕ} [hp : Fact p.Prime]

/-- The leading coefficient $1 / (p^m)!$ of `PowerSeries.trunc (p ^ m + 1) (PowerSeries.exp ℚ_[p])`
has $p$-adic valuation $-(p^m - 1) / (p - 1)$. -/
theorem padicRealValuation_leadingCoeff_trunc_exp_prime_pow (m : ℕ) :
    padicRealValuation p (PowerSeries.trunc (p ^ m + 1) (PowerSeries.exp ℚ_[p])).leadingCoeff =
      ((-((p ^ m - 1 : ℕ) : ℝ) / (p - 1 : ℕ) : ℝ) : WithTop ℝ) := by
  rw [Polynomial.leadingCoeff, natDegree_trunc_exp, PowerSeries.coeff_trunc,
    ite_eq_left (Nat.lt_succ_self _), padicRealValuation_coeff_exp_prime_pow,
    Nat.cast_sub (Nat.one_le_pow m p hp.out.pos), Nat.cast_pow, Nat.cast_one]

/-- For every $m \in \mathbb{N}$, `PowerSeries.trunc (p ^ m + 1) (PowerSeries.exp ℚ_[p])` is pure of
slope $-(p^m - 1) / ((p - 1) p^m)$ with multiplicity $p^m$. -/
theorem newtonSlopes_trunc_exp_prime_pow_padic (m : ℕ) :
    (PowerSeries.trunc (p ^ m + 1) (PowerSeries.exp ℚ_[p])).newtonSlopes (padicRealValuation p) =
      Multiset.replicate (p ^ m) (-((p ^ m - 1 : ℕ) : ℝ) / (((p - 1) * p ^ m : ℕ) : ℝ)) := by
  set E : ℚ_[p][X] := PowerSeries.trunc (p ^ m + 1) (PowerSeries.exp ℚ_[p])
  set μ : ℝ := -((p ^ m - 1 : ℕ) : ℝ) / (((p - 1) * p ^ m : ℕ) : ℝ)
  have ha : E.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero
      (by rw [Polynomial.constantCoeff_apply, coeff_zero_trunc_exp]; exact one_ne_zero)
  have hdeg : E.natDegree = p ^ m := natDegree_trunc_exp (p ^ m)
  have htr_val : padicRealValuation p E.trailingCoeff = 0 := by
    rw [Polynomial.trailingCoeff, ha, coeff_zero_trunc_exp, AddValuation.map_one]
  have hld_val := padicRealValuation_leadingCoeff_trunc_exp_prime_pow (p := p) m
  have hp1_pos : (0 : ℝ) < (p - 1 : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hp.out.one_lt
  have hpm_pos : (0 : ℝ) < (p ^ m : ℕ) := by exact_mod_cast pow_pos hp.out.pos m
  refine Multiset.eq_replicate.mpr ⟨?_, ?_⟩
  · rw [Polynomial.card_newtonSlopes _ _ (fun x hx ↦ by
        by_contra hx0; obtain ⟨z, hz⟩ := exists_int_padicRealValuation hx0
        exact WithTop.coe_ne_top (hz.symm.trans hx)), hdeg, ha, Nat.sub_zero]
  · refine (Polynomial.forall_mem_newtonSlopes_eq_iff (htr_val ▸ WithTop.zero_ne_top)
      (hld_val ▸ WithTop.coe_ne_top)).mpr ⟨?_, fun n ↦ ?_⟩
    · rw [hld_val, htr_val, hdeg, ha, WithTop.untop₀_coe, WithTop.untop₀_zero, Nat.cast_zero,
        sub_zero, zero_add]; dsimp [μ]; rw [Nat.cast_mul]; field_simp
    · rw [htr_val, WithTop.untop₀_zero, ha, Nat.cast_zero, sub_zero, zero_add]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [E, coeff_zero_trunc_exp]
      · by_cases hnm : n ≤ p ^ m
        · rw [PowerSeries.coeff_trunc, ite_eq_left (Nat.lt_succ_of_le hnm),
            padicRealValuation_coeff_exp, WithTop.coe_le_coe]
          have hsR : (1 : ℝ) ≤ (p.digits n).sum := by
            exact_mod_cast (by
              have := Nat.getLast_digit_ne_zero p hn.ne'
              have := List.le_sum_of_mem
                (List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero (b := p).mpr hn.ne'))
              omega : 1 ≤ (p.digits n).sum)
          have hnR : (n : ℝ) ≤ (p ^ m : ℕ) := by exact_mod_cast hnm
          dsimp [μ]
          rw [Nat.cast_sub (Nat.one_le_pow m p hp.out.pos), Nat.cast_one, Nat.cast_mul,
            div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hp1_pos hpm_pos) hp1_pos]
          nlinarith [mul_nonneg hpm_pos.le (sub_nonneg.mpr hsR)]
        · rw [PowerSeries.coeff_trunc, ite_eq_right (by omega), AddValuation.map_zero]; exact le_top

private lemma geom_sum_prime_pow_mul (j : ℕ) :
    (∑ i ∈ Finset.range (j + 1), p ^ i) * (p - 1) = p ^ (j + 1) - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_tsub, mul_one, ← pow_succ]
    have hle1 : 1 ≤ p ^ (j + 1) := Nat.one_le_pow (j + 1) p hp.out.pos
    have hle2 : p ^ (j + 1) ≤ p ^ (j + 1 + 1) :=
      Nat.pow_le_pow_right hp.out.pos (Nat.le_succ (j + 1))
    omega

private lemma geom_sum_coprime_prime_pow {m : ℕ} (hm : 1 ≤ m) :
    ((p ^ m - 1) / (p - 1)).Coprime (p ^ m) := by
  rw [Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hdiv : (p ^ (k + 1) - 1) / (p - 1) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
    rw [← geom_sum_prime_pow_mul (p := p) k, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp.out.one_lt)]
  rw [hdiv, Finset.sum_range_succ', pow_zero]
  exact fun h ↦ hp.out.not_dvd_one
    ((Nat.dvd_add_right (Finset.dvd_sum fun i _ ↦ dvd_pow_self p (Nat.succ_ne_zero i))).mp h)

/-- **Coleman--Schur $p$-adic exponential truncation irreducibility**: for every prime $p$ and
$m \ge 1$, `PowerSeries.trunc (p ^ m + 1) (PowerSeries.exp ℚ_[p])` is irreducible in
$\mathbb{Q}_p[X]$. -/
theorem irreducible_trunc_exp_prime_pow_padic {m : ℕ} (hm : 1 ≤ m) :
    Irreducible (PowerSeries.trunc (p ^ m + 1) (PowerSeries.exp ℚ_[p])) := by
  set E : ℚ_[p][X] := PowerSeries.trunc (p ^ m + 1) (PowerSeries.exp ℚ_[p])
  set g : ℕ := (p ^ m - 1) / (p - 1)
  have hdeg : E.natDegree = p ^ m := natDegree_trunc_exp (p ^ m)
  have hg_mul : (p - 1) * g = p ^ m - 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact Nat.mul_div_cancel' ⟨∑ i ∈ Finset.range (k + 1), p ^ i, by
      rw [mul_comm]; exact (geom_sum_prime_pow_mul (p := p) k).symm⟩
  refine Polynomial.irreducible_of_forall_mem_newtonSlopes_eq_div
    (a := -(g : ℤ))
    (fun _ hx ↦ exists_int_padicRealValuation hx)
    (by rw [coeff_zero_trunc_exp]; exact one_ne_zero) (hdeg ▸ pow_pos hp.out.pos m)
    (by rw [Int.natAbs_neg, Int.natAbs_natCast, hdeg]; exact geom_sum_coprime_prime_pow hm)
    fun s hs ↦ ?_
  rw [newtonSlopes_trunc_exp_prime_pow_padic m] at hs; rw [Multiset.eq_of_mem_replicate hs, hdeg]
  have hgR : ((p - 1 : ℕ) : ℝ) * (g : ℝ) = ((p ^ m - 1 : ℕ) : ℝ) := by exact_mod_cast hg_mul
  have hp1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hp.out.one_lt).ne'
  rw [← hgR, Nat.cast_mul, Int.cast_neg, Int.cast_natCast]; field_simp

/-- **Schur's prime-power exponential truncation theorem over $\mathbb{Q}$**: for every prime $p$
and $m \ge 1$, `PowerSeries.trunc (p ^ m + 1) (PowerSeries.exp ℚ)` is irreducible in
$\mathbb{Q}[X]$. -/
theorem irreducible_trunc_exp_prime_pow_rat {m : ℕ} (hm : 1 ≤ m) :
    Irreducible (PowerSeries.trunc (p ^ m + 1) (PowerSeries.exp ℚ)) := by
  set f : ℚ[X] := PowerSeries.trunc (p ^ m + 1) (PowerSeries.exp ℚ)
  have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr
    (Polynomial.ne_zero_of_natDegree_gt (by rw [natDegree_trunc_exp]; exact pow_pos hp.out.pos m))
  have hmon : (Polynomial.C f.leadingCoeff⁻¹ * f).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc]
  have hu_padic : IsUnit (Polynomial.C (algebraMap ℚ ℚ_[p] f.leadingCoeff⁻¹)) :=
    Polynomial.isUnit_C.mpr (IsUnit.mk0 _
      ((map_ne_zero_iff _ (algebraMap ℚ ℚ_[p]).injective).mpr (inv_ne_zero hlc)))
  have hirr_map : Irreducible ((Polynomial.C f.leadingCoeff⁻¹ * f).map (algebraMap ℚ ℚ_[p])) := by
    rw [Polynomial.map_mul, Polynomial.map_C, ← PowerSeries.trunc_map, PowerSeries.map_exp]
    exact (associated_unit_mul_left _ _ hu_padic).symm.irreducible
      (irreducible_trunc_exp_prime_pow_padic (p := p) hm)
  have hassoc : Associated (Polynomial.C f.leadingCoeff⁻¹ * f) f :=
    ⟨(Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hlc)).unit, by
      rw [IsUnit.unit_spec, mul_comm _ (Polynomial.C f.leadingCoeff), ← mul_assoc,
        ← Polynomial.C_mul, mul_inv_cancel₀ hlc, Polynomial.C_1, one_mul]⟩
  exact hassoc.irreducible (hmon.irreducible_of_irreducible_map (algebraMap ℚ ℚ_[p]) _ hirr_map)

end TruncExpPrimePow

section NonPrimePowerContrast

/-- Sharpness witness for the prime-power hypothesis $N = p^m$: at $p = 2$ and non-prime-power
degree $N = 3$, the cubic truncation $1 + X + X^2 / 2 + X^3 / 6 \in \mathbb{Q}_2[X]$ has finite
slope multiset $\{-1/2, -1/2, 0\}$. -/
theorem newtonSlopes_trunc_four_exp_two_padic :
    (PowerSeries.trunc (3 + 1) (PowerSeries.exp ℚ_[2])).newtonSlopes (padicRealValuation 2) =
      {-1 / 2, -1 / 2, 0} := by
  set E : ℚ_[2][X] := PowerSeries.trunc (3 + 1) (PowerSeries.exp ℚ_[2])
  have hc (n : ℕ) (hn : n < 4) : padicRealValuation 2 (E.coeff n) =
      ((-(n - (Nat.digits 2 n).sum : ℝ) : ℝ) : WithTop ℝ) := by
    rw [PowerSeries.coeff_trunc, ite_eq_left hn, padicRealValuation_coeff_exp]; norm_num
  have hc0 : padicRealValuation 2 (E.coeff 0) = 0 := by simp [E, coeff_zero_trunc_exp]
  have hc2 : padicRealValuation 2 (E.coeff 2) = ((-1 : ℝ) : WithTop ℝ) := by
    rw [hc 2 (by decide), show (Nat.digits 2 2).sum = 1 by decide]; norm_num
  have hc3 : padicRealValuation 2 (E.coeff 3) = ((-1 : ℝ) : WithTop ℝ) := by
    rw [hc 3 (by decide), show (Nat.digits 2 3).sum = 2 by decide]; norm_num
  have hminor (c σ : ℝ) (h0 : c ≤ 0) (h1 : c + σ ≤ 0) (h2 : c + 2 * σ ≤ -1) (h3 : c + 3 * σ ≤ -1) :
      (fun n : ℕ ↦ ((c + σ * n : ℝ) : WithTop ℝ)) ≤ E.newtonPolygon (padicRealValuation 2) :=
    Polynomial.le_newtonPolygon (isConvexSeq_affine c σ) fun n ↦ by
      rcases n with _ | _ | _ | _ | n
      · rw [hc0, ← WithTop.coe_zero, WithTop.coe_le_coe]; push_cast; linarith
      · rw [hc 1 (by decide), show (Nat.digits 2 1).sum = 1 by decide, WithTop.coe_le_coe]
        push_cast; linarith
      · rw [hc2, WithTop.coe_le_coe]; push_cast; linarith
      · rw [hc3, WithTop.coe_le_coe]; push_cast; linarith
      · rw [PowerSeries.coeff_trunc, ite_eq_right (by omega), AddValuation.map_zero]; exact le_top
  have hline1 := hminor 0 (-1 / 2) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hline2 := hminor (-1) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnp0 : E.newtonPolygon (padicRealValuation 2) 0 = 0 :=
    (Polynomial.newtonPolygon_apply_zero E _).trans hc0
  have hnp2 : E.newtonPolygon (padicRealValuation 2) 2 = ((-1 : ℝ) : WithTop ℝ) :=
    le_antisymm ((E.newtonPolygon_le _ 2).trans_eq hc2) (by simpa using hline2 2)
  have hdeg : E.natDegree = 3 := natDegree_trunc_exp 3
  have hnp3 : E.newtonPolygon (padicRealValuation 2) 3 = ((-1 : ℝ) : WithTop ℝ) := by
    rw [← hdeg, Polynomial.newtonPolygon_natDegree, Polynomial.leadingCoeff, hdeg, hc3]
  have hnp1 : E.newtonPolygon (padicRealValuation 2) 1 = ((-1 / 2 : ℝ) : WithTop ℝ) := by
    have hl : E.newtonPolygon (padicRealValuation 2) 0 =
        ((0 + (-1 / 2) * (0 : ℕ) : ℝ) : WithTop ℝ) := by simp [hnp0]
    have hr : E.newtonPolygon (padicRealValuation 2) 2 =
        ((0 + (-1 / 2) * (2 : ℕ) : ℝ) : WithTop ℝ) := by rw [hnp2, WithTop.coe_eq_coe]; norm_num
    simpa using (E.isConvexSeq_newtonPolygon (padicRealValuation 2)).eq_affine_of_affine_le
      hl hr (by omega) (by omega) (hline1 1)
  have ha : E.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero
    (by rw [Polynomial.constantCoeff_apply, coeff_zero_trunc_exp]; exact one_ne_zero)
  have htr : padicRealValuation 2 E.trailingCoeff ≠ ⊤ := by
    rw [Polynomial.trailingCoeff, ha, hc0]; exact WithTop.zero_ne_top
  have hld : padicRealValuation 2 E.leadingCoeff ≠ ⊤ := by
    rw [Polynomial.leadingCoeff, hdeg, hc3]; exact WithTop.coe_ne_top
  have hfin : (E.finite_finiteEdges_newtonPolygon (padicRealValuation 2)).toFinset =
      Finset.Ico 0 3 := by
    ext n; simp [Polynomial.finiteEdges_newtonPolygon_of_ne_top E _ htr hld, ha, hdeg]
  have hval : (Finset.Ico 0 3).val = (0 : ℕ) ::ₘ 1 ::ₘ {2} := by decide
  rw [Polynomial.newtonSlopes_def, hfin, hval, Multiset.map_cons, Multiset.map_cons,
    Multiset.map_singleton, unitSlope_def, unitSlope_def, unitSlope_def, zero_add, hnp0, hnp1,
    hnp2, hnp3, WithTop.untop₀_zero, WithTop.untop₀_coe, WithTop.untop₀_coe]; norm_num

/-- Non-purity witness at non-prime-power degree $N = 3$ over $\mathbb{Q}_2$: the cubic exponential
truncation `PowerSeries.trunc (3 + 1) (PowerSeries.exp ℚ_[2])` has two distinct finite Newton
slopes $-1/2 \ne 0$. -/
theorem exists_ne_mem_newtonSlopes_trunc_four_exp_two_padic :
    ∃ s₁ ∈ (PowerSeries.trunc (3 + 1) (PowerSeries.exp ℚ_[2])).newtonSlopes (padicRealValuation 2),
      ∃ s₂ ∈ (PowerSeries.trunc (3 + 1) (PowerSeries.exp ℚ_[2])).newtonSlopes
        (padicRealValuation 2), s₁ ≠ s₂ := by
  refine ⟨-1 / 2, ?_, 0, ?_, by norm_num⟩ <;> simp [newtonSlopes_trunc_four_exp_two_padic]

end NonPrimePowerContrast

/-! ### Formal $p$-adic logarithmic series `PowerSeries.log ℚ_[p]` -/

section LogPadic

variable {p : ℕ} [hp : Fact p.Prime]

/-- At $n = 0$, the constant coefficient of `PowerSeries.log ℚ_[p]` vanishes and has $p$-adic
valuation $\top$. -/
theorem padicRealValuation_coeff_log_zero :
    padicRealValuation p ((PowerSeries.log ℚ_[p]).coeff 0) = ⊤ := by
  simp [coeff_log, AddValuation.map_zero]

/-- For every $n \ge 1$, the $n$-th coefficient $(-1)^{n-1} / n$ of `PowerSeries.log ℚ_[p]` has
$p$-adic valuation $-v_p(n)$. -/
theorem padicRealValuation_coeff_log {n : ℕ} (hn : 1 ≤ n) :
    padicRealValuation p ((PowerSeries.log ℚ_[p]).coeff n) =
      (-(padicValNat p n : ℝ) : WithTop ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hpnz : (algebraMap ℚ ℚ_[p] ((-1 : ℚ) ^ (n + 1) / n)) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ ℚ_[p]).injective).mpr
      (div_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr hn0))
  rw [coeff_log, ite_eq_right hn0, padicRealValuation_eq_map, Padic.addValuation.apply hpnz,
    WithTop.map_coe, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Padic.valuation_ratCast,
    div_eq_mul_inv,
    padicValRat.mul (pow_ne_zero _ (by norm_num)) (inv_ne_zero (Nat.cast_ne_zero.mpr hn0)),
    padicValRat.pow, padicValRat.neg, padicValRat.one, mul_zero, zero_add, padicValRat.inv,
    padicValRat.of_nat, ← Nat.padicValNat_def, Int.cast_neg, Int.cast_natCast]; norm_cast

private lemma newtonPolygon_log_padic_eq_heights :
    (PowerSeries.log ℚ_[p]).newtonPolygon (padicRealValuation p) =
      (padicLogSlopeData p hp.out.one_lt).heights := by
  have hp1 : 1 < p := hp.out.one_lt
  have hminor : (padicLogSlopeData p hp1).heights ≤
      fun n ↦ padicRealValuation p ((PowerSeries.log ℚ_[p]).coeff n) := fun n ↦ by
    dsimp only; rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [coeff_log, AddValuation.map_zero]
    · rw [padicRealValuation_coeff_log hn]
      exact (padicLogSlopeData_heights_le_neg_padicValNat hn).trans_eq (by norm_cast)
  have hle_np := PowerSeries.le_newtonPolygon (padicLogSlopeData p hp1).isConvexSeq_heights hminor
  have hadm := (padicLogSlopeData p hp1).isConvexSeq_heights.isAdmissible.mono hminor
  apply le_antisymm (fun n ↦ ?_) hle_np
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [(padicLogSlopeData p hp1).heights_eq_top_iff.mpr (by simp [padicLogSlopeData])]
    exact le_top
  set k := Nat.log p n
  have hk_mem : n ∈ Set.Icc (p ^ k) (p ^ (k + 1)) :=
    ⟨Nat.pow_log_le_self p hn.ne', (Nat.lt_pow_succ_log_self hp1 n).le⟩
  have hpk_eq (m : ℕ) : (PowerSeries.log ℚ_[p]).newtonPolygon (padicRealValuation p) (p ^ m) =
      ((-(m : ℝ) : ℝ) : WithTop ℝ) := le_antisymm
    ((PowerSeries.newtonPolygon_le hadm (p ^ m)).trans_eq (by
      rw [padicRealValuation_coeff_log (Nat.one_le_pow m p hp.out.pos),
        padicValNat_prime_pow_self]; norm_cast))
    ((padicLogSlopeData_heights_prime_pow m).symm.trans_le (hle_np (p ^ m)))
  exact ((convex_eq_prime_pow_chord
    ((PowerSeries.log ℚ_[p]).isConvexSeq_newtonPolygon (padicRealValuation p)) hk_mem (hpk_eq k)
    (by rw [hpk_eq (k + 1), WithTop.coe_eq_coe]; push_cast; ring)
    ((padicLogSlopeData_heights_of_mem_Icc hk_mem).symm.trans_le (hle_np n))).trans
    (padicLogSlopeData_heights_of_mem_Icc hk_mem).symm).le

/-- At $n = 0$, the Newton polygon of `PowerSeries.log ℚ_[p]` has height $\top$. -/
@[simp]
theorem newtonPolygon_log_padic_zero :
    (PowerSeries.log ℚ_[p]).newtonPolygon (padicRealValuation p) 0 = ⊤ := by
  rw [newtonPolygon_log_padic_eq_heights, InfiniteSlopeData.heights_eq_top_iff]
  simp [padicLogSlopeData]

/-- At every prime power $p^k$ ($k \in \mathbb{N}$), the Newton polygon of `PowerSeries.log ℚ_[p]`
has exact height $-k$. -/
theorem newtonPolygon_log_padic_prime_pow (k : ℕ) :
    (PowerSeries.log ℚ_[p]).newtonPolygon (padicRealValuation p) (p ^ k) =
      (-(k : ℝ) : WithTop ℝ) := by
  rw [newtonPolygon_log_padic_eq_heights, padicLogSlopeData_heights_prime_pow]; norm_cast

/-- On each prime-power interval $p^k \le n \le p^{k+1}$ ($k \in \mathbb{N}$), the Newton polygon
of `PowerSeries.log ℚ_[p]` is given by linear interpolation of slope $-1 / (p^{k+1} - p^k)$ from
$(p^k, -k)$ to $(p^{k+1}, -k - 1)$. -/
theorem newtonPolygon_log_padic_of_mem_Icc {k n : ℕ} (hn : n ∈ Set.Icc (p ^ k) (p ^ (k + 1))) :
    (PowerSeries.log ℚ_[p]).newtonPolygon (padicRealValuation p) n =
      ((-(k : ℝ) - (n - p ^ k : ℝ) / (p ^ (k + 1) - p ^ k : ℕ) : ℝ) : WithTop ℝ) := by
  rw [newtonPolygon_log_padic_eq_heights, padicLogSlopeData_heights_of_mem_Icc hn]

/-- For every $k \in \mathbb{N}$, $[p^k, p^{k+1}]$ is the finite face of the Newton polygon of
`PowerSeries.log ℚ_[p]` of slope $-1 / (p^{k+1} - p^k)$. -/
theorem isFiniteFace_newtonPolygon_log_padic (k : ℕ) :
    IsFiniteFace ((PowerSeries.log ℚ_[p]).newtonPolygon (padicRealValuation p))
      (-1 / ((p ^ (k + 1) - p ^ k : ℕ) : ℝ)) (p ^ k) (p ^ (k + 1)) := by
  have hp1 : 1 < p := hp.out.one_lt
  set d := padicLogSlopeData p hp1
  set σ : ℝ := -1 / ((p ^ (k + 1) - p ^ k : ℕ) : ℝ); set c : ℝ := -(k : ℝ) - σ * (p ^ k : ℕ)
  rw [newtonPolygon_log_padic_eq_heights]
  have hle : p ^ k ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp.out.pos (Nat.le_succ k)
  have hpk (m : ℕ) : 1 ≤ p ^ m := Nat.one_le_pow m p hp.out.pos
  have hslope_pow (m : ℕ) : unitSlope d.heights (p ^ m) =
      -1 / ((p ^ (m + 1) - p ^ m : ℕ) : ℝ) := by
    have hu := d.unitSlope_heights (p ^ m - 1)
    change unitSlope d.heights (1 + (p ^ m - 1)) = d.slope (p ^ m - 1) at hu
    rw [Nat.add_sub_of_le (hpk m)] at hu
    rw [hu]; simp [d, padicLogSlopeData, Nat.sub_add_cancel (hpk m), Nat.log_pow hp1]
  have hedge_pow (m : ℕ) : p ^ m ∈ finiteEdges d.heights := by
    rw [mem_finiteEdges, d.heights_ne_top_iff, d.heights_ne_top_iff]
    exact ⟨hpk m, by dsimp [d, padicLogSlopeData]; have := hpk m; omega⟩
  have hc_supp : IsSupportingLine d.heights σ c := isSupportingLine_iff_forall.mpr fun m ↦ by
    obtain ⟨h1, h2⟩ := mem_finiteEdges.mp (hedge_pow k)
    have hl := d.isConvexSeq_heights.supportingLine_le h1 h2 m
    rw [padicLogSlopeData_heights_prime_pow, WithTop.untop₀_coe, hslope_pow k] at hl
    convert hl using 2; dsimp [c, σ]; ring
  refine isFiniteFace_iff.mpr ⟨hle, c, hc_supp, Set.Subset.antisymm (fun m hm ↦ ?_) fun m hm ↦ ?_⟩
  · have hslope_pk1 : σ < unitSlope d.heights (p ^ (k + 1)) := by
      rw [hslope_pow (k + 1)]; dsimp [σ]; rw [neg_div, neg_div, neg_lt_neg_iff]
      exact one_div_lt_one_div_of_lt (by exact_mod_cast prime_pow_succ_sub_pos (p := p) k)
        (prime_pow_succ_sub_lt k)
    refine ⟨?_, d.isConvexSeq_heights.supportingFace_subset_Iic_of_lt_unitSlope hc_supp
      (hedge_pow (k + 1)) hslope_pk1 hm⟩
    by_contra hlt_pk; have hm_lt : m < p ^ k := not_le.mp hlt_pk; rw [mem_supportingFace] at hm
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have htop : d.heights 0 = ⊤ := d.heights_eq_top_iff.mpr (by simp [d, padicLogSlopeData])
      exact WithTop.top_ne_coe (htop ▸ hm)
    · have hk_pos : 1 ≤ k := by rcases k with _ | k <;> [rw [pow_zero] at hm_lt; skip] <;> omega
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk_pos
      have h2le : 2 ≤ p ^ (j + 1) := (show 2 ≤ p ^ 1 by simpa using hp.out.two_le).trans
        (Nat.pow_le_pow_right hp.out.pos (by omega))
      have hfin_pk : d.heights ((p ^ (j + 1) - 1) + 1) ≠ ⊤ := by
        rw [Nat.sub_add_cancel (hpk (j + 1))]; exact d.heights_ne_top_iff.mpr (hpk (j + 1))
      have hs := d.isConvexSeq_heights.sub_le_mul_slope (m := p ^ (j + 1) - 1)
        (d.heights_ne_top_iff.mpr hm_pos) hfin_pk hm_lt.le (by omega)
      have hslope_pred : unitSlope d.heights (p ^ (j + 1) - 1) < σ := by
        have hu := d.unitSlope_heights (p ^ (j + 1) - 2)
        change unitSlope d.heights (1 + (p ^ (j + 1) - 2)) = d.slope (p ^ (j + 1) - 2) at hu
        rw [show 1 + (p ^ (j + 1) - 2) = p ^ (j + 1) - 1 by omega] at hu; rw [hu]
        have hlt_pow : p ^ j < p ^ (j + 1) := Nat.pow_lt_pow_right hp1 (Nat.lt_succ_self j)
        have hlog : Nat.log p (p ^ (j + 1) - 2 + 1) = j :=
          (Nat.log_eq_iff (Or.inr ⟨hp1, by omega⟩)).mpr ⟨by omega, by omega⟩
        simp only [d, padicLogSlopeData, hlog, σ]; rw [neg_div, neg_div, neg_lt_neg_iff]
        exact one_div_lt_one_div_of_lt (by exact_mod_cast prime_pow_succ_sub_pos (p := p) j)
          (prime_pow_succ_sub_lt j)
      rw [hm, WithTop.untop₀_coe, padicLogSlopeData_heights_prime_pow, WithTop.untop₀_coe,
        Nat.cast_sub hm_lt.le, show -(↑(j + 1) : ℝ) = c + σ * (p ^ (j + 1) : ℕ) by
          dsimp [c]; ring] at hs
      nlinarith [sub_pos.mpr (Nat.cast_lt.mpr hm_lt : (m : ℝ) < (p ^ (j + 1) : ℕ))]
  · rw [mem_supportingFace, padicLogSlopeData_heights_of_mem_Icc hm, WithTop.coe_eq_coe]
    dsimp [c, σ]; push_cast; ring

/-- For every $k \in \mathbb{N}$, the power-series slope multiplicity of $-1 / (p^{k+1} - p^k)$ in
the Newton polygon of `PowerSeries.log ℚ_[p]` equals $\varphi(p^{k+1})$. -/
theorem newtonSlopeMultiplicity_log_padic (k : ℕ) :
    (PowerSeries.log ℚ_[p]).newtonSlopeMultiplicity (padicRealValuation p)
      (-1 / ((p ^ (k + 1) - p ^ k : ℕ) : ℝ)) = (p ^ (k + 1)).totient := by
  rw [PowerSeries.newtonSlopeMultiplicity_eq_of_isFiniteFace
    (isFiniteFace_newtonPolygon_log_padic k), totient_prime_pow_succ_eq_sub]

/-- The convergence radius of `PowerSeries.log ℚ_[p]` over $\mathbb{Q}_p$ equals $1$. -/
@[simp]
theorem radius_log_padic : (PowerSeries.log ℚ_[p]).radius = 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hcoe_neg (m : ℕ) : (-(padicValNat p m : ℝ) : WithTop ℝ).toEReal =
      ((-(padicValNat p m : ℝ) : ℝ) : EReal) := by
    rw [show (-(padicValNat p m : ℝ) : WithTop ℝ) = ((-(padicValNat p m : ℝ) : ℝ) : WithTop ℝ) by
      norm_cast, WithTop.toEReal_coe]
  have hlin : (linearGrowthInf fun n ↦
      (padicRealValuation p ((PowerSeries.log ℚ_[p]).coeff n)).toEReal) = (0 : ℝ) := by
    refine le_antisymm (Frequently.linearGrowthInf_le (frequently_atTop.mpr fun N ↦
      ⟨N + 1, by omega, ?_⟩)) (le_linearGrowthInf_iff.mpr fun b hb ↦ ?_)
    · rw [padicRealValuation_coeff_log (by omega : 1 ≤ N + 1), hcoe_neg, EReal.coe_zero, zero_mul,
        ← EReal.coe_zero, EReal.coe_le_coe_iff]
      linarith [Nat.cast_nonneg (α := ℝ) (padicValNat p (N + 1))]
    · obtain ⟨q, hbq, hq0⟩ := EReal.exists_between_coe_real hb
      set m : ℕ := ⌈(-q)⁻¹⌉₊ + 1; have hm_pos : (0 : ℝ) < m := by positivity
      have hmq : q < -(m : ℝ)⁻¹ := by
        have h1 : (-q)⁻¹ < m := by dsimp [m]; push_cast; linarith [Nat.le_ceil (-q)⁻¹]
        linarith [(inv_lt_comm₀ (neg_pos.mpr (EReal.coe_lt_coe_iff.mp hq0)) hm_pos).mp h1]
      filter_upwards [eventually_gt_atTop 0,
        TauCeti.eventually_add_mul_padicValNat_le p 0 m] with n hn hpadic
      rw [zero_add] at hpadic; rw [padicRealValuation_coeff_log hn, hcoe_neg]
      have hqn : q * (n : ℝ) ≤ -(padicValNat p n : ℝ) :=
        (mul_le_mul_of_nonneg_right hmq.le (Nat.cast_nonneg n)).trans (by
          rw [neg_mul, inv_mul_eq_div, neg_le_neg_iff, le_div_iff₀ hm_pos]
          linarith [show (m : ℝ) * (padicValNat p n : ℝ) ≤ n by exact_mod_cast hpadic])
      exact (mul_le_mul_of_nonneg_right hbq.le (Nat.cast_nonneg' n)).trans
        (by rw [← EReal.coe_natCast, ← EReal.coe_mul]; exact EReal.coe_le_coe_iff.mpr hqn)
  rw [PowerSeries.radius_eq_ofReal_rpow (PowerSeries.log ℚ_[p]) (padicRealValuation p) hp1
    (fun _ hx ↦ norm_eq_rpow_neg_padicRealValuation hx) hlin, Real.rpow_zero, ENNReal.ofReal_one]

end LogPadic

end PowerSeries

end
