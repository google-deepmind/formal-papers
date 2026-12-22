module

public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum

/-!
# Prime-Power Evaluation, Triangle Bounds, and $p$-Euler Factor Series for Ramanujan Sums

Develops triangle and Euler-totient bounds, exact prime-power evaluations via $p$-adic valuations,
and general $p$-Euler factor telescoping sums and infinite series for `ZMod.ramanujanSum` and
`ZMod.intRamanujanSum`:

1. **Triangle and totient bounds**: `‖ZMod.ramanujanSum N a‖ ≤ N.totient` (hence `≤ N`) and
   `|ZMod.intRamanujanSum N a| ≤ N.totient` (hence `≤ N`), with explicit equality and strict
   witnesses at `N = 4` and nonzero strict witness at `N = 12`.
2. **Prime-power evaluation and $p$-adic invariance**: divisibility evaluation of `c_{p^k}(a)` for
   all `a : ℤ` (`k ≥ 1`), $p$-adic invariance `c_{p^k}(a) = c_{p^k}(p^{v_p(a)})`, the
   `padicValNat` Hölder formula, and the three valuation regimes `k ≤ v_p(a)`, `k = v_p(a) + 1`,
   and `v_p(a) + 1 < k` for `a ≠ 0`.
3. **General $p$-Euler factor telescoping sums and infinite series**: for any ring `R`,
   `f : ℕ → R`, prime `p`, and `a ≠ 0`, `f (p ^ k) * c_{p^k}(a)` vanishes for `k > v_p(a) + 1`
   and telescopes via $\varphi(p^{k+1}) + p^k = p^{k+1}$ to
   `∑ k ∈ Finset.Iic (padicValNat p a), (p ^ k : R) * (f (p ^ k) - f (p ^ (k + 1)))`, yielding
   unconditional `HasSum`, `Summable`, `tsum`, and `Tendsto` formulas over topological rings `R`
   (plus `ℂ` specializations) and `a = 0` divergence in `ℂ`.

## Main declarations

* Bounds & witnesses: `ZMod.norm_ramanujanSum_le_totient`, `ZMod.norm_ramanujanSum_le`,
  `ZMod.abs_intRamanujanSum_le_totient`, `ZMod.abs_intRamanujanSum_le`,
  `ZMod.exists_norm_ramanujanSum_eq_totient_and_lt_totient`,
  `ZMod.exists_abs_intRamanujanSum_eq_totient_and_lt_totient`, `ZMod.norm_ramanujanSum_twelve_two`.
* Prime-power formulas: `ZMod.intRamanujanSum_prime_pow_ite_dvd`,
  `ZMod.ramanujanSum_prime_pow_ite_dvd`, `ZMod.intRamanujanSum_prime_pow_eq_padicValNat`,
  `ZMod.intRamanujanSum_prime_pow_eq_holder_padicValNat`,
  `ZMod.intRamanujanSum_prime_pow_of_le_padicValNat`,
  `ZMod.intRamanujanSum_prime_pow_succ_padicValNat`,
  `ZMod.intRamanujanSum_prime_pow_of_gt_succ_padicValNat`,
  `ZMod.intRamanujanSum_prime_pow_ite_padicValNat` (and `ZMod.ramanujanSum_prime_pow_*`).
* Euler-factor series: `ZMod.mul_intRamanujanSum_prime_pow_eq_zero_of_gt`,
  `ZMod.sum_Iic_mul_intRamanujanSum_prime_pow_eq_*`,
  `ZMod.sum_range_mul_intRamanujanSum_prime_pow_eq_*`, `ZMod.hasSum_mul_intRamanujanSum_prime_pow`,
  `ZMod.summable_mul_intRamanujanSum_prime_pow`, `ZMod.tsum_mul_intRamanujanSum_prime_pow_*`,
  `ZMod.tendsto_sum_range_mul_intRamanujanSum_prime_pow` (with `ZMod.ramanujanSum` complex
  corollaries), and `ZMod.not_summable_intRamanujanSum_prime_pow_zero`,
  `ZMod.not_summable_ramanujanSum_prime_pow_zero`.
-/

public section

namespace ZMod

open Filter Finset
open scoped ArithmeticFunction.Moebius Topology

/-! ### Triangle and Euler-totient bounds -/

section TriangleBounds

/-- **Triangle bound for Ramanujan sums**: for $N \ge 1$ and $a \in \mathbb{Z}/N\mathbb{Z}$,
$\lVert c_N(a) \rVert \le \varphi(N)$. -/
theorem norm_ramanujanSum_le_totient (N : ℕ) [NeZero N] (a : ZMod N) :
    ‖ramanujanSum N a‖ ≤ N.totient := by
  rw [ramanujanSum_eq_sum_units]
  refine (norm_sum_le _ _).trans_eq ?_
  have hunit : ∀ u : (ZMod N)ˣ, ‖ZMod.stdAddChar (a * (u : ZMod N))‖ = 1 := fun u ↦ by
    rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  simp_rw [hunit]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]

/-- **Coarse triangle bound for Ramanujan sums**: $\lVert c_N(a) \rVert \le N$. -/
theorem norm_ramanujanSum_le (N : ℕ) [NeZero N] (a : ZMod N) :
    ‖ramanujanSum N a‖ ≤ N :=
  (norm_ramanujanSum_le_totient N a).trans (Nat.cast_le.mpr N.totient_le)

/-- **Integer triangle bound for Ramanujan sums**: for all $N \in \mathbb{N}$ and
$a \in \mathbb{Z}$, $\lvert c_N^{\mathbb{Z}}(a) \rvert \le \varphi(N)$. -/
theorem abs_intRamanujanSum_le_totient (N : ℕ) (a : ℤ) :
    |intRamanujanSum N a| ≤ N.totient := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have : NeZero N := ⟨hN⟩
    have hnorm := norm_ramanujanSum_le_totient N (a : ZMod N)
    rw [ramanujanSum_intCast_eq_intRamanujanSum, Complex.norm_intCast] at hnorm
    exact_mod_cast hnorm

/-- **Coarse integer triangle bound for Ramanujan sums**:
$\lvert c_N^{\mathbb{Z}}(a) \rvert \le N$. -/
theorem abs_intRamanujanSum_le (N : ℕ) (a : ℤ) :
    |intRamanujanSum N a| ≤ N :=
  (abs_intRamanujanSum_le_totient N a).trans (Int.ofNat_le.mpr N.totient_le)

/-- Equality witness for the triangle bound at modulus `N = 4` and shift `0`. -/
theorem norm_ramanujanSum_four_zero : ‖ramanujanSum 4 0‖ = (4 : ℕ).totient := by
  have hphi4 : (4 : ℕ).totient = 2 := by decide
  rw [ramanujanSum_zero, hphi4, norm_natCast]

/-- Strict-inequality witness for the triangle bound at modulus `N = 4` and shift `1`. -/
theorem norm_ramanujanSum_four_one : ‖ramanujanSum 4 1‖ < (4 : ℕ).totient := by
  have hphi4 : (4 : ℕ).totient = 2 := by decide
  have hnsq : ¬Squarefree (4 : ℕ) := by decide
  rw [ramanujanSum_one, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq,
    Int.cast_zero, norm_zero, hphi4]
  norm_num

/-- Nonzero strict-inequality witness at composite modulus `N = 12` and shift `2`:
`0 < ‖c_{12}(2)‖ < φ(12)`. -/
theorem norm_ramanujanSum_twelve_two :
    0 < ‖ramanujanSum 12 2‖ ∧ ‖ramanujanSum 12 2‖ < (12 : ℕ).totient := by
  have hphi12 : (12 : ℕ).totient = 4 := by decide
  rw [ramanujanSum_twelve_two, hphi12]
  norm_num

/-- Integer equality witness for the triangle bound at modulus `N = 4` and shift `0`. -/
theorem abs_intRamanujanSum_four_zero : |intRamanujanSum 4 0| = (4 : ℕ).totient := by
  have hphi4 : (4 : ℕ).totient = 2 := by decide
  rw [intRamanujanSum_zero_right, hphi4]
  norm_num

/-- Integer strict-inequality witness for the triangle bound at modulus `N = 4` and shift `1`. -/
theorem abs_intRamanujanSum_four_one : |intRamanujanSum 4 1| < (4 : ℕ).totient := by
  have hphi4 : (4 : ℕ).totient = 2 := by decide
  have hnsq : ¬Squarefree (4 : ℕ) := by decide
  rw [intRamanujanSum_one_right, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq,
    abs_zero, hphi4]
  norm_num

/-- Non-vacuity witness on `ZMod 4`: `‖ramanujanSum 4 _‖` attains both equality and strict
inequality in the totient bound. -/
theorem exists_norm_ramanujanSum_eq_totient_and_lt_totient :
    (∃ a : ZMod 4, ‖ramanujanSum 4 a‖ = (4 : ℕ).totient) ∧
      (∃ a : ZMod 4, ‖ramanujanSum 4 a‖ < (4 : ℕ).totient) :=
  ⟨⟨0, norm_ramanujanSum_four_zero⟩, ⟨1, norm_ramanujanSum_four_one⟩⟩

/-- Integer non-vacuity witness at `N = 4`: `|intRamanujanSum 4 _|` attains both equality and
strict inequality in the totient bound. -/
theorem exists_abs_intRamanujanSum_eq_totient_and_lt_totient :
    (∃ a : ℤ, |intRamanujanSum 4 a| = (4 : ℕ).totient) ∧
      (∃ a : ℤ, |intRamanujanSum 4 a| < (4 : ℕ).totient) :=
  ⟨⟨0, abs_intRamanujanSum_four_zero⟩, ⟨1, abs_intRamanujanSum_four_one⟩⟩

end TriangleBounds

/-! ### Prime-power evaluation and $p$-adic invariance -/

section PrimePowerEval

private lemma pow_dvd_iff_le_multiplicity {p k a : ℕ} (hp : p.Prime) (ha : a ≠ 0) :
    p ^ k ∣ a ↔ k ≤ padicValNat p a := by
  rw [Nat.padicValNat_def]
  exact Nat.pow_dvd_iff_le_multiplicity hp.ne_one ha

private lemma gcd_prime_pow_eq_pow_min {p : ℕ} (hp : p.Prime) (k : ℕ) {a : ℕ} (ha : a ≠ 0) :
    Nat.gcd a (p ^ k) = p ^ min k (padicValNat p a) := by
  obtain ⟨r, _, hgcd⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right a (p ^ k))
  have hiff : ∀ j : ℕ, j ≤ r ↔ j ≤ min k (padicValNat p a) := fun j ↦ by
    rw [← Nat.pow_dvd_pow_iff_le_right hp.one_lt, ← hgcd, Nat.dvd_gcd_iff,
      pow_dvd_iff_le_multiplicity hp ha, Nat.pow_dvd_pow_iff_le_right hp.one_lt, le_min_iff,
      and_comm]
  rw [hgcd, le_antisymm ((hiff r).mp le_rfl) ((hiff _).mpr le_rfl)]

private lemma totient_prime_pow_div_prime {p v : ℕ} (hp : p.Prime) :
    (p ^ (v + 1)).totient / p.totient = p ^ v := by
  rw [Nat.totient_prime_pow_succ hp v, Nat.totient_prime hp,
    Nat.mul_div_left _ (Nat.sub_pos_of_lt hp.one_lt)]

/-- **Prime-power divisibility evaluation of `ZMod.intRamanujanSum`**: for prime `p`, `k ≥ 1`,
and any `a : ℤ` (including `a = 0`), `c_{p^k}^ℤ(a)` equals `φ(p^k)` if `p^k ∣ a`,
`-p^{k-1}` if `p^{k-1} ∣ a` and `p^k ∤ a`, and `0` otherwise. -/
theorem intRamanujanSum_prime_pow_ite_dvd {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (a : ℤ) :
    intRamanujanSum (p ^ k) a =
      if (p ^ k : ℤ) ∣ a then ((p ^ k).totient : ℤ)
      else if (p ^ (k - 1) : ℤ) ∣ a then -(p ^ (k - 1) : ℤ)
      else 0 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hgcd_dvd : Int.gcd a ((p ^ k : ℕ) : ℤ) ∣ p ^ k :=
    Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a ((p ^ k : ℕ) : ℤ))
  obtain ⟨r, hr_le, hgcd⟩ := (Nat.dvd_prime_pow hp).mp hgcd_dvd
  have hdvd_iff : ∀ j ≤ k, (p ^ j : ℤ) ∣ a ↔ j ≤ r := fun j hj ↦ by
    have hpk_dvd : ((p ^ j : ℕ) : ℤ) ∣ ((p ^ k : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hj)
    constructor
    · intro h
      rw [← Nat.cast_pow] at h
      have hdiv_nat : p ^ j ∣ Int.gcd a ((p ^ k : ℕ) : ℤ) := Int.dvd_gcd h hpk_dvd
      rwa [hgcd, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hdiv_nat
    · intro h
      have hdiv_nat : p ^ j ∣ Int.gcd a ((p ^ k : ℕ) : ℤ) := by
        rw [hgcd, Nat.pow_dvd_pow_iff_le_right hp.one_lt]
        exact h
      rw [← Nat.cast_pow]
      exact (Int.natCast_dvd_natCast.mpr hdiv_nat).trans (Int.gcd_dvd_left _ _)
  rw [intRamanujanSum_eq_holder, hgcd, Nat.pow_div hr_le hp.pos]
  rcases Nat.lt_or_eq_of_le hr_le with hr_lt | rfl
  · rcases Nat.lt_or_eq_of_le (Nat.lt_iff_add_one_le.mp hr_lt) with hr_lt2 | rfl
    · have hk_ndvd : ¬(p ^ k : ℤ) ∣ a := by rw [hdvd_iff k le_rfl]; omega
      have hk1_ndvd : ¬(p ^ (k - 1) : ℤ) ∣ a := by
        rw [hdvd_iff (k - 1) (Nat.sub_le k 1)]; omega
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega),
        zero_mul, ite_eq_right hk_ndvd, ite_eq_right hk1_ndvd]
    · have hk_ndvd : ¬(p ^ (r + 1) : ℤ) ∣ a := by rw [hdvd_iff (r + 1) le_rfl]; omega
      have hk1_dvd : (p ^ (r + 1 - 1) : ℤ) ∣ a := by
        rw [hdvd_iff (r + 1 - 1) (Nat.sub_le _ 1)]; omega
      rw [Nat.add_sub_cancel_left, pow_one, ArithmeticFunction.moebius_apply_prime hp,
        totient_prime_pow_div_prime hp, ite_eq_right hk_ndvd, ite_eq_left hk1_dvd]
      simp only [Nat.add_sub_cancel, Nat.cast_pow]
      ring
  · have hk_dvd : (p ^ r : ℤ) ∣ a := (hdvd_iff r le_rfl).mpr le_rfl
    rw [Nat.sub_self, pow_zero, ArithmeticFunction.moebius_apply_one, Nat.totient_one,
      Nat.div_one, one_mul, ite_eq_left hk_dvd]

/-- **Prime-power divisibility evaluation of `ZMod.ramanujanSum`**: complex `ZMod (p ^ k)` cast
version of `ZMod.intRamanujanSum_prime_pow_ite_dvd`. -/
theorem ramanujanSum_prime_pow_ite_dvd {p k : ℕ} (hp : p.Prime) [NeZero (p ^ k)]
    (hk : 1 ≤ k) (a : ℤ) :
    ramanujanSum (p ^ k) (a : ZMod (p ^ k)) =
      if (p ^ k : ℤ) ∣ a then ((p ^ k).totient : ℂ)
      else if (p ^ (k - 1) : ℤ) ∣ a then -(p ^ (k - 1) : ℂ)
      else 0 := by
  rw [ramanujanSum_intCast_eq_intRamanujanSum, intRamanujanSum_prime_pow_ite_dvd hp hk a]
  split_ifs <;> push_cast <;> rfl

/-- **$p$-adic invariance of prime-power Ramanujan sums**: for prime `p`, `k : ℕ`, and `a ≠ 0`,
`intRamanujanSum (p ^ k) a` depends on `a` only through `p ^ padicValNat p a`. -/
theorem intRamanujanSum_prime_pow_eq_padicValNat {p : ℕ} (hp : p.Prime) (k : ℕ)
    {a : ℕ} (ha : a ≠ 0) :
    intRamanujanSum (p ^ k) a = intRamanujanSum (p ^ k) (p ^ padicValNat p a) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hpv_ne : p ^ padicValNat p a ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hv_pow : padicValNat p (p ^ padicValNat p a) = padicValNat p a := by
    rw [Nat.padicValNat_def, multiplicity_base_pow hp.one_lt]
  have hgcd_eq : Int.gcd (a : ℤ) ((p ^ k : ℕ) : ℤ) =
      Int.gcd (p ^ padicValNat p a : ℤ) ((p ^ k : ℕ) : ℤ) := by
    rw [← Nat.cast_pow]
    simp only [Int.gcd_natCast_natCast, gcd_prime_pow_eq_pow_min hp k ha,
      gcd_prime_pow_eq_pow_min hp k hpv_ne, hv_pow]
  rw [intRamanujanSum_eq_holder, intRamanujanSum_eq_holder, hgcd_eq]

/-- **$p$-adic Hölder formula for prime-power integer Ramanujan sums** (`a ≠ 0`). -/
theorem intRamanujanSum_prime_pow_eq_holder_padicValNat {p : ℕ} (hp : p.Prime) (k : ℕ)
    {a : ℕ} (ha : a ≠ 0) :
    intRamanujanSum (p ^ k) a =
      μ (p ^ (k - min k (padicValNat p a))) *
        (((p ^ k).totient / (p ^ (k - min k (padicValNat p a))).totient : ℕ) : ℤ) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hgcd : Int.gcd (a : ℤ) ((p ^ k : ℕ) : ℤ) = p ^ min k (padicValNat p a) := by
    rw [Int.gcd_natCast_natCast, gcd_prime_pow_eq_pow_min hp k ha]
  rw [intRamanujanSum_eq_holder, hgcd, Nat.pow_div (min_le_left k (padicValNat p a)) hp.pos]

/-- **Low-exponent regime (`k ≤ v_p(a)`)**: `intRamanujanSum (p ^ k) a = (p ^ k).totient`. -/
theorem intRamanujanSum_prime_pow_of_le_padicValNat {p k : ℕ} (hp : p.Prime)
    {a : ℕ} (ha : a ≠ 0) (hk : k ≤ padicValNat p a) :
    intRamanujanSum (p ^ k) a = ((p ^ k).totient : ℤ) := by
  rw [intRamanujanSum_prime_pow_eq_holder_padicValNat hp k ha, min_eq_left hk, Nat.sub_self,
    pow_zero, ArithmeticFunction.moebius_apply_one, Nat.totient_one, Nat.div_one, one_mul]

/-- **Threshold-exponent regime (`k = v_p(a) + 1`)**:
`intRamanujanSum (p ^ k) a = -(p ^ padicValNat p a : ℤ)`. -/
theorem intRamanujanSum_prime_pow_succ_padicValNat {p k : ℕ} (hp : p.Prime)
    {a : ℕ} (ha : a ≠ 0) (hk : k = padicValNat p a + 1) :
    intRamanujanSum (p ^ k) a = -(p ^ padicValNat p a : ℤ) := by
  subst hk
  rw [intRamanujanSum_prime_pow_eq_holder_padicValNat hp _ ha, min_eq_right (Nat.le_succ _),
    Nat.add_sub_cancel_left, pow_one, ArithmeticFunction.moebius_apply_prime hp,
    totient_prime_pow_div_prime hp]
  push_cast
  ring

/-- **Vanishing regime (`v_p(a) + 1 < k`)**: `intRamanujanSum (p ^ k) a = 0`. -/
theorem intRamanujanSum_prime_pow_of_gt_succ_padicValNat {p k : ℕ} (hp : p.Prime)
    {a : ℕ} (ha : a ≠ 0) (hk : padicValNat p a + 1 < k) :
    intRamanujanSum (p ^ k) a = 0 := by
  rw [intRamanujanSum_prime_pow_eq_holder_padicValNat hp k ha,
    min_eq_right (by omega : padicValNat p a ≤ k),
    ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega), zero_mul]

/-- **Unified `padicValNat` evaluation of `ZMod.intRamanujanSum`** across the three regimes
(`a ≠ 0`). -/
theorem intRamanujanSum_prime_pow_ite_padicValNat {p : ℕ} (hp : p.Prime) (k : ℕ)
    {a : ℕ} (ha : a ≠ 0) :
    intRamanujanSum (p ^ k) a =
      if k ≤ padicValNat p a then ((p ^ k).totient : ℤ)
      else if k = padicValNat p a + 1 then -(p ^ padicValNat p a : ℤ)
      else 0 := by
  split_ifs with hk1 hk2
  · exact intRamanujanSum_prime_pow_of_le_padicValNat hp ha hk1
  · exact intRamanujanSum_prime_pow_succ_padicValNat hp ha hk2
  · exact intRamanujanSum_prime_pow_of_gt_succ_padicValNat hp ha (by omega)

/-- **$p$-adic invariance of complex prime-power Ramanujan sums** (`a ≠ 0`). -/
theorem ramanujanSum_prime_pow_eq_padicValNat {p k : ℕ} (hp : p.Prime) [NeZero (p ^ k)]
    {a : ℕ} (ha : a ≠ 0) :
    ramanujanSum (p ^ k) (a : ZMod (p ^ k)) =
      ramanujanSum (p ^ k) ((p ^ padicValNat p a : ℕ) : ZMod (p ^ k)) := by
  rw [ramanujanSum_natCast_eq_intRamanujanSum, ramanujanSum_natCast_eq_intRamanujanSum,
    intRamanujanSum_prime_pow_eq_padicValNat hp k ha, Nat.cast_pow]

/-- **$p$-adic Hölder formula for complex prime-power Ramanujan sums** (`a ≠ 0`). -/
theorem ramanujanSum_prime_pow_eq_holder_padicValNat {p k : ℕ} (hp : p.Prime) [NeZero (p ^ k)]
    {a : ℕ} (ha : a ≠ 0) :
    ramanujanSum (p ^ k) (a : ZMod (p ^ k)) =
      μ (p ^ (k - min k (padicValNat p a))) *
        (((p ^ k).totient / (p ^ (k - min k (padicValNat p a))).totient : ℕ) : ℂ) := by
  rw [ramanujanSum_natCast_eq_intRamanujanSum,
    intRamanujanSum_prime_pow_eq_holder_padicValNat hp k ha]
  push_cast
  rfl

/-- **Complex low-exponent regime (`k ≤ v_p(a)`)**:
`ramanujanSum (p ^ k) (a : ZMod (p ^ k)) = (p ^ k).totient`. -/
theorem ramanujanSum_prime_pow_of_le_padicValNat {p k : ℕ} (hp : p.Prime) [NeZero (p ^ k)]
    {a : ℕ} (ha : a ≠ 0) (hk : k ≤ padicValNat p a) :
    ramanujanSum (p ^ k) (a : ZMod (p ^ k)) = ((p ^ k).totient : ℂ) := by
  rw [ramanujanSum_natCast_eq_intRamanujanSum,
    intRamanujanSum_prime_pow_of_le_padicValNat hp ha hk]
  push_cast
  rfl

/-- **Complex threshold-exponent regime (`k = v_p(a) + 1`)**:
`ramanujanSum (p ^ k) (a : ZMod (p ^ k)) = -(p ^ v_p(a))`. -/
theorem ramanujanSum_prime_pow_succ_padicValNat {p k : ℕ} (hp : p.Prime) [NeZero (p ^ k)]
    {a : ℕ} (ha : a ≠ 0) (hk : k = padicValNat p a + 1) :
    ramanujanSum (p ^ k) (a : ZMod (p ^ k)) = -(p ^ padicValNat p a : ℂ) := by
  rw [ramanujanSum_natCast_eq_intRamanujanSum,
    intRamanujanSum_prime_pow_succ_padicValNat hp ha hk]
  push_cast
  rfl

/-- **Complex vanishing regime (`v_p(a) + 1 < k`)**:
`ramanujanSum (p ^ k) (a : ZMod (p ^ k)) = 0`. -/
theorem ramanujanSum_prime_pow_of_gt_succ_padicValNat {p k : ℕ} (hp : p.Prime) [NeZero (p ^ k)]
    {a : ℕ} (ha : a ≠ 0) (hk : padicValNat p a + 1 < k) :
    ramanujanSum (p ^ k) (a : ZMod (p ^ k)) = 0 := by
  rw [ramanujanSum_natCast_eq_intRamanujanSum,
    intRamanujanSum_prime_pow_of_gt_succ_padicValNat hp ha hk, Int.cast_zero]

/-- **Unified `padicValNat` evaluation of complex `ZMod.ramanujanSum`** (`a ≠ 0`). -/
theorem ramanujanSum_prime_pow_ite_padicValNat {p k : ℕ} (hp : p.Prime) [NeZero (p ^ k)]
    {a : ℕ} (ha : a ≠ 0) :
    ramanujanSum (p ^ k) (a : ZMod (p ^ k)) =
      if k ≤ padicValNat p a then ((p ^ k).totient : ℂ)
      else if k = padicValNat p a + 1 then -(p ^ padicValNat p a : ℂ)
      else 0 := by
  rw [ramanujanSum_natCast_eq_intRamanujanSum,
    intRamanujanSum_prime_pow_ite_padicValNat hp k ha]
  split_ifs <;> push_cast <;> rfl

end PrimePowerEval

/-! ### General $p$-Euler factor telescoping sums and infinite series -/

section EulerFactorSeries

private lemma totient_prime_pow_succ_add_pow {p k : ℕ} (hp : p.Prime) :
    (p ^ (k + 1)).totient + p ^ k = p ^ (k + 1) := by
  rw [Nat.totient_prime_pow_succ hp k, ← mul_add_one, Nat.sub_add_cancel hp.one_le, pow_succ]

private lemma sum_Iic_succ {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.Iic (n + 1), g k = (∑ k ∈ Finset.Iic n, g k) + g (n + 1) := by
  rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Nat.range_succ_eq_Iic]

private lemma sum_Iic_totient_sub_eq_sum_sub {R : Type*} [Ring R] {p : ℕ} (hp : p.Prime)
    (v : ℕ) (f : ℕ → R) :
    (∑ k ∈ Finset.Iic v, f (p ^ k) * ((p ^ k).totient : R)) - f (p ^ (v + 1)) * (p ^ v : R) =
      ∑ k ∈ Finset.Iic v, (p ^ k : R) * (f (p ^ k) - f (p ^ (k + 1))) := by
  induction v with
  | zero =>
    rw [← Nat.range_succ_eq_Iic, Finset.sum_range_one]
    simp [pow_zero]
  | succ v ih =>
    rw [sum_Iic_succ, sum_Iic_succ, ← ih]
    have hphi : ((p ^ (v + 1)).totient : R) + (p ^ v : R) = (p ^ (v + 1) : R) := by
      rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_add, totient_prime_pow_succ_add_pow hp]
    have hc1 : f (p ^ (v + 1)) * ((p ^ (v + 1)).totient : R) =
        ((p ^ (v + 1)).totient : R) * f (p ^ (v + 1)) := (Nat.cast_comm _ _).symm
    have hc2 : f (p ^ (v + 1)) * (p ^ v : R) = (p ^ v : R) * f (p ^ (v + 1)) := by
      rw [← Nat.cast_pow]; exact (Nat.cast_comm _ _).symm
    have hc3 : f (p ^ (v + 2)) * (p ^ (v + 1) : R) = (p ^ (v + 1) : R) * f (p ^ (v + 2)) := by
      rw [← Nat.cast_pow]; exact (Nat.cast_comm _ _).symm
    rw [hc1, hc2, hc3]
    calc
      _ = (∑ k ∈ Finset.Iic v, f (p ^ k) * ((p ^ k).totient : R)) -
            (p ^ v : R) * f (p ^ (v + 1)) +
          ((((p ^ (v + 1)).totient : R) + (p ^ v : R)) * f (p ^ (v + 1)) -
            (p ^ (v + 1) : R) * f (p ^ (v + 2))) := by
        rw [add_mul]; abel
      _ = _ := by rw [hphi, mul_sub]

/-- **Tail vanishing in the $p$-Euler factor series**: for any ring `R`, `f : ℕ → R`, prime `p`,
and `a ≠ 0`, `f (p ^ k) * (intRamanujanSum (p ^ k) a : R) = 0` for `padicValNat p a + 1 < k`. -/
theorem mul_intRamanujanSum_prime_pow_eq_zero_of_gt {R : Type*} [Ring R]
    {p k : ℕ} (hp : p.Prime) {a : ℕ} (ha : a ≠ 0) (hk : padicValNat p a + 1 < k)
    (f : ℕ → R) :
    f (p ^ k) * (intRamanujanSum (p ^ k) a : R) = 0 := by
  rw [intRamanujanSum_prime_pow_of_gt_succ_padicValNat hp ha hk, Int.cast_zero, mul_zero]

/-- **Finite $p$-Euler factor sum (totient-minus-tail form)** over an arbitrary ring `R`. -/
theorem sum_Iic_mul_intRamanujanSum_prime_pow_eq_sum_totient_sub {R : Type*} [Ring R]
    {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : a ≠ 0) (f : ℕ → R) :
    ∑ k ∈ Finset.Iic (padicValNat p a + 1),
        f (p ^ k) * (intRamanujanSum (p ^ k) a : R) =
      (∑ k ∈ Finset.Iic (padicValNat p a), f (p ^ k) * ((p ^ k).totient : R)) -
        f (p ^ (padicValNat p a + 1)) * (p ^ padicValNat p a : R) := by
  rw [sum_Iic_succ, intRamanujanSum_prime_pow_succ_padicValNat hp ha rfl, Int.cast_neg,
    Int.cast_pow, Int.cast_natCast, mul_neg, ← sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [intRamanujanSum_prime_pow_of_le_padicValNat hp ha (Finset.mem_Iic.mp hk), Int.cast_natCast]

/-- **Finite $p$-Euler factor telescoping identity** over an arbitrary ring `R`. -/
theorem sum_Iic_mul_intRamanujanSum_prime_pow_eq_sum_sub {R : Type*} [Ring R]
    {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : a ≠ 0) (f : ℕ → R) :
    ∑ k ∈ Finset.Iic (padicValNat p a + 1),
        f (p ^ k) * (intRamanujanSum (p ^ k) a : R) =
      ∑ k ∈ Finset.Iic (padicValNat p a), (p ^ k : R) * (f (p ^ k) - f (p ^ (k + 1))) :=
  (sum_Iic_mul_intRamanujanSum_prime_pow_eq_sum_totient_sub hp ha f).trans
    (sum_Iic_totient_sub_eq_sum_sub hp _ f)

private lemma sum_range_mul_intRamanujanSum_prime_pow_eq_Iic {R : Type*} [Ring R]
    {p M : ℕ} (hp : p.Prime) {a : ℕ} (ha : a ≠ 0) (hM : padicValNat p a + 2 ≤ M)
    (f : ℕ → R) :
    ∑ k ∈ Finset.range M, f (p ^ k) * (intRamanujanSum (p ^ k) a : R) =
      ∑ k ∈ Finset.Iic (padicValNat p a + 1), f (p ^ k) * (intRamanujanSum (p ^ k) a : R) := by
  symm
  refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr ?_) fun k _ hnot ↦ ?_
  · exact lt_of_le_of_lt (Finset.mem_Iic.mp hk) (Nat.lt_of_succ_le hM)
  · exact mul_intRamanujanSum_prime_pow_eq_zero_of_gt hp ha
      (by have : ¬k ≤ padicValNat p a + 1 := fun h ↦ hnot (Finset.mem_Iic.mpr h); omega) f

/-- **Stabilized partial sum of the $p$-Euler factor series (totient-minus-tail form)** for
`padicValNat p a + 2 ≤ M`. -/
theorem sum_range_mul_intRamanujanSum_prime_pow_eq_sum_totient_sub {R : Type*} [Ring R]
    {p M : ℕ} (hp : p.Prime) {a : ℕ} (ha : a ≠ 0) (hM : padicValNat p a + 2 ≤ M)
    (f : ℕ → R) :
    ∑ k ∈ Finset.range M, f (p ^ k) * (intRamanujanSum (p ^ k) a : R) =
      (∑ k ∈ Finset.Iic (padicValNat p a), f (p ^ k) * ((p ^ k).totient : R)) -
        f (p ^ (padicValNat p a + 1)) * (p ^ padicValNat p a : R) :=
  (sum_range_mul_intRamanujanSum_prime_pow_eq_Iic hp ha hM f).trans
    (sum_Iic_mul_intRamanujanSum_prime_pow_eq_sum_totient_sub hp ha f)

/-- **Stabilized partial sum of the $p$-Euler factor series (telescoped form)** for
`padicValNat p a + 2 ≤ M`. -/
theorem sum_range_mul_intRamanujanSum_prime_pow_eq_sum_sub {R : Type*} [Ring R]
    {p M : ℕ} (hp : p.Prime) {a : ℕ} (ha : a ≠ 0) (hM : padicValNat p a + 2 ≤ M)
    (f : ℕ → R) :
    ∑ k ∈ Finset.range M, f (p ^ k) * (intRamanujanSum (p ^ k) a : R) =
      ∑ k ∈ Finset.Iic (padicValNat p a), (p ^ k : R) * (f (p ^ k) - f (p ^ (k + 1))) :=
  (sum_range_mul_intRamanujanSum_prime_pow_eq_Iic hp ha hM f).trans
    (sum_Iic_mul_intRamanujanSum_prime_pow_eq_sum_sub hp ha f)

/-- **Unconditional `HasSum` for the $p$-Euler factor series** in any topological ring `R`. -/
theorem hasSum_mul_intRamanujanSum_prime_pow {R : Type*} [Ring R] [TopologicalSpace R]
    {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : a ≠ 0) (f : ℕ → R) :
    HasSum (fun k : ℕ ↦ f (p ^ k) * (intRamanujanSum (p ^ k) a : R))
      (∑ k ∈ Finset.Iic (padicValNat p a), (p ^ k : R) * (f (p ^ k) - f (p ^ (k + 1)))) := by
  rw [← sum_Iic_mul_intRamanujanSum_prime_pow_eq_sum_sub hp ha f]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  have hgt : padicValNat p a + 1 < k := by
    have : ¬k ≤ padicValNat p a + 1 := fun h ↦ hk (Finset.mem_Iic.mpr h)
    omega
  exact mul_intRamanujanSum_prime_pow_eq_zero_of_gt hp ha hgt f

/-- **Unconditional summability of the $p$-Euler factor series** in any topological ring `R`. -/
theorem summable_mul_intRamanujanSum_prime_pow {R : Type*} [Ring R] [TopologicalSpace R]
    {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : a ≠ 0) (f : ℕ → R) :
    Summable (fun k : ℕ ↦ f (p ^ k) * (intRamanujanSum (p ^ k) a : R)) :=
  (hasSum_mul_intRamanujanSum_prime_pow hp ha f).summable

/-- **Infinite $p$-Euler factor series (`tsum`, totient-minus-tail form)** in any Hausdorff
topological ring `R`. -/
theorem tsum_mul_intRamanujanSum_prime_pow_eq_sum_totient_sub
    {R : Type*} [Ring R] [TopologicalSpace R] [T2Space R]
    {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : a ≠ 0) (f : ℕ → R) :
    ∑' k : ℕ, f (p ^ k) * (intRamanujanSum (p ^ k) a : R) =
      (∑ k ∈ Finset.Iic (padicValNat p a), f (p ^ k) * ((p ^ k).totient : R)) -
        f (p ^ (padicValNat p a + 1)) * (p ^ padicValNat p a : R) := by
  rw [(hasSum_mul_intRamanujanSum_prime_pow hp ha f).tsum_eq,
    sum_Iic_totient_sub_eq_sum_sub hp _ f]

/-- **Infinite $p$-Euler factor telescoping identity (`tsum`)** in any Hausdorff topological
ring `R`. -/
theorem tsum_mul_intRamanujanSum_prime_pow_eq_sum_sub
    {R : Type*} [Ring R] [TopologicalSpace R] [T2Space R]
    {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : a ≠ 0) (f : ℕ → R) :
    ∑' k : ℕ, f (p ^ k) * (intRamanujanSum (p ^ k) a : R) =
      ∑ k ∈ Finset.Iic (padicValNat p a), (p ^ k : R) * (f (p ^ k) - f (p ^ (k + 1))) :=
  (hasSum_mul_intRamanujanSum_prime_pow hp ha f).tsum_eq

/-- **Partial-sum limit of the $p$-Euler factor series** over `Finset.range M` as `M → ∞`. -/
theorem tendsto_sum_range_mul_intRamanujanSum_prime_pow
    {R : Type*} [Ring R] [TopologicalSpace R]
    {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : a ≠ 0) (f : ℕ → R) :
    Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, f (p ^ k) * (intRamanujanSum (p ^ k) a : R))
      atTop
      (𝓝 (∑ k ∈ Finset.Iic (padicValNat p a),
        (p ^ k : R) * (f (p ^ k) - f (p ^ (k + 1))))) :=
  (hasSum_mul_intRamanujanSum_prime_pow hp ha f).tendsto_sum_nat

/-- **Coprime $p$-Euler factor specialization (`p ∤ a`)**: evaluates the infinite sum to
`f 1 - f p`. -/
theorem tsum_mul_intRamanujanSum_prime_pow_of_not_dvd
    {R : Type*} [Ring R] [TopologicalSpace R] [T2Space R]
    {p : ℕ} (hp : p.Prime) {a : ℕ} (hpa : ¬ p ∣ a) (f : ℕ → R) :
    ∑' k : ℕ, f (p ^ k) * (intRamanujanSum (p ^ k) a : R) = f 1 - f p := by
  have ha : a ≠ 0 := fun h ↦ hpa (h ▸ dvd_zero p)
  have hv0 : padicValNat p a = 0 := by
    rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hpa]
  rw [tsum_mul_intRamanujanSum_prime_pow_eq_sum_sub hp ha f, hv0,
    ← Nat.range_succ_eq_Iic, Finset.sum_range_one]
  simp

/-! #### Complex `ZMod.ramanujanSum` specializations -/

/-- **Complex tail vanishing in the $p$-Euler factor series** (`padicValNat p a + 1 < k`). -/
theorem mul_ramanujanSum_prime_pow_eq_zero_of_gt {p k : ℕ} (hp : p.Prime) [NeZero (p ^ k)]
    {a : ℕ} (ha : a ≠ 0) (hk : padicValNat p a + 1 < k) (f : ℕ → ℂ) :
    f (p ^ k) * ramanujanSum (p ^ k) (a : ZMod (p ^ k)) = 0 := by
  rw [ramanujanSum_prime_pow_of_gt_succ_padicValNat hp ha hk, mul_zero]

/-- **Complex finite $p$-Euler factor sum (totient-minus-tail form)**. -/
theorem sum_Iic_mul_ramanujanSum_prime_pow_eq_sum_totient_sub {p : ℕ} [Fact p.Prime]
    {a : ℕ} (ha : a ≠ 0) (f : ℕ → ℂ) :
    ∑ k ∈ Finset.Iic (padicValNat p a + 1),
        f (p ^ k) * ramanujanSum (p ^ k) (a : ZMod (p ^ k)) =
      (∑ k ∈ Finset.Iic (padicValNat p a), f (p ^ k) * ((p ^ k).totient : ℂ)) -
        f (p ^ (padicValNat p a + 1)) * (p ^ padicValNat p a : ℂ) := by
  simp_rw [ramanujanSum_natCast_eq_intRamanujanSum]
  exact_mod_cast sum_Iic_mul_intRamanujanSum_prime_pow_eq_sum_totient_sub Fact.out ha f

/-- **Complex finite $p$-Euler factor telescoping identity**. -/
theorem sum_Iic_mul_ramanujanSum_prime_pow_eq_sum_sub {p : ℕ} [Fact p.Prime]
    {a : ℕ} (ha : a ≠ 0) (f : ℕ → ℂ) :
    ∑ k ∈ Finset.Iic (padicValNat p a + 1),
        f (p ^ k) * ramanujanSum (p ^ k) (a : ZMod (p ^ k)) =
      ∑ k ∈ Finset.Iic (padicValNat p a), (p ^ k : ℂ) * (f (p ^ k) - f (p ^ (k + 1))) := by
  simp_rw [ramanujanSum_natCast_eq_intRamanujanSum]
  exact_mod_cast sum_Iic_mul_intRamanujanSum_prime_pow_eq_sum_sub Fact.out ha f

/-- **Complex stabilized partial sum (totient-minus-tail form)**. -/
theorem sum_range_mul_ramanujanSum_prime_pow_eq_sum_totient_sub {p M : ℕ} [Fact p.Prime]
    {a : ℕ} (ha : a ≠ 0) (hM : padicValNat p a + 2 ≤ M) (f : ℕ → ℂ) :
    ∑ k ∈ Finset.range M, f (p ^ k) * ramanujanSum (p ^ k) (a : ZMod (p ^ k)) =
      (∑ k ∈ Finset.Iic (padicValNat p a), f (p ^ k) * ((p ^ k).totient : ℂ)) -
        f (p ^ (padicValNat p a + 1)) * (p ^ padicValNat p a : ℂ) := by
  simp_rw [ramanujanSum_natCast_eq_intRamanujanSum]
  exact_mod_cast sum_range_mul_intRamanujanSum_prime_pow_eq_sum_totient_sub Fact.out ha hM f

/-- **Complex stabilized partial sum of the $p$-Euler factor series**. -/
theorem sum_range_mul_ramanujanSum_prime_pow_eq_sum_sub {p M : ℕ} [Fact p.Prime]
    {a : ℕ} (ha : a ≠ 0) (hM : padicValNat p a + 2 ≤ M) (f : ℕ → ℂ) :
    ∑ k ∈ Finset.range M, f (p ^ k) * ramanujanSum (p ^ k) (a : ZMod (p ^ k)) =
      ∑ k ∈ Finset.Iic (padicValNat p a), (p ^ k : ℂ) * (f (p ^ k) - f (p ^ (k + 1))) := by
  simp_rw [ramanujanSum_natCast_eq_intRamanujanSum]
  exact_mod_cast sum_range_mul_intRamanujanSum_prime_pow_eq_sum_sub Fact.out ha hM f

/-- **Unconditional `HasSum` for the complex $p$-Euler factor series**. -/
theorem hasSum_mul_ramanujanSum_prime_pow {p : ℕ} [Fact p.Prime] {a : ℕ} (ha : a ≠ 0)
    (f : ℕ → ℂ) :
    HasSum (fun k : ℕ ↦ f (p ^ k) * ramanujanSum (p ^ k) (a : ZMod (p ^ k)))
      (∑ k ∈ Finset.Iic (padicValNat p a), (p ^ k : ℂ) * (f (p ^ k) - f (p ^ (k + 1)))) := by
  simpa only [ramanujanSum_natCast_eq_intRamanujanSum] using
    hasSum_mul_intRamanujanSum_prime_pow Fact.out ha f

/-- **Unconditional summability of the complex $p$-Euler factor series**. -/
theorem summable_mul_ramanujanSum_prime_pow {p : ℕ} [Fact p.Prime] {a : ℕ} (ha : a ≠ 0)
    (f : ℕ → ℂ) :
    Summable (fun k : ℕ ↦ f (p ^ k) * ramanujanSum (p ^ k) (a : ZMod (p ^ k))) :=
  (hasSum_mul_ramanujanSum_prime_pow ha f).summable

/-- **Infinite complex $p$-Euler factor series (`tsum`, totient-minus-tail form)**. -/
theorem tsum_mul_ramanujanSum_prime_pow_eq_sum_totient_sub {p : ℕ} [Fact p.Prime]
    {a : ℕ} (ha : a ≠ 0) (f : ℕ → ℂ) :
    ∑' k : ℕ, f (p ^ k) * ramanujanSum (p ^ k) (a : ZMod (p ^ k)) =
      (∑ k ∈ Finset.Iic (padicValNat p a), f (p ^ k) * ((p ^ k).totient : ℂ)) -
        f (p ^ (padicValNat p a + 1)) * (p ^ padicValNat p a : ℂ) := by
  simpa only [ramanujanSum_natCast_eq_intRamanujanSum] using
    tsum_mul_intRamanujanSum_prime_pow_eq_sum_totient_sub Fact.out ha f

/-- **Infinite complex $p$-Euler factor telescoping identity (`tsum`)**. -/
theorem tsum_mul_ramanujanSum_prime_pow_eq_sum_sub {p : ℕ} [Fact p.Prime]
    {a : ℕ} (ha : a ≠ 0) (f : ℕ → ℂ) :
    ∑' k : ℕ, f (p ^ k) * ramanujanSum (p ^ k) (a : ZMod (p ^ k)) =
      ∑ k ∈ Finset.Iic (padicValNat p a), (p ^ k : ℂ) * (f (p ^ k) - f (p ^ (k + 1))) :=
  (hasSum_mul_ramanujanSum_prime_pow ha f).tsum_eq

/-- **Partial-sum limit of the complex $p$-Euler factor series**. -/
theorem tendsto_sum_range_mul_ramanujanSum_prime_pow {p : ℕ} [Fact p.Prime]
    {a : ℕ} (ha : a ≠ 0) (f : ℕ → ℂ) :
    Tendsto (fun M : ℕ ↦
        ∑ k ∈ Finset.range M, f (p ^ k) * ramanujanSum (p ^ k) (a : ZMod (p ^ k)))
      atTop
      (𝓝 (∑ k ∈ Finset.Iic (padicValNat p a),
        (p ^ k : ℂ) * (f (p ^ k) - f (p ^ (k + 1))))) :=
  (hasSum_mul_ramanujanSum_prime_pow ha f).tendsto_sum_nat

/-- **Coprime complex $p$-Euler factor specialization (`p ∤ a`)**:
`∑' k, f (p ^ k) * ramanujanSum (p ^ k) (a : ZMod (p ^ k)) = f 1 - f p`. -/
theorem tsum_mul_ramanujanSum_prime_pow_of_not_dvd {p : ℕ} [Fact p.Prime]
    {a : ℕ} (hpa : ¬ p ∣ a) (f : ℕ → ℂ) :
    ∑' k : ℕ, f (p ^ k) * ramanujanSum (p ^ k) (a : ZMod (p ^ k)) = f 1 - f p := by
  simpa only [ramanujanSum_natCast_eq_intRamanujanSum] using
    tsum_mul_intRamanujanSum_prime_pow_of_not_dvd Fact.out hpa f

/-! #### Domain-sharpness counterexamples at `a = 0` -/

/-- **Domain-sharpness witness (`a = 0`)**: the hypothesis `a ≠ 0` in
`ZMod.summable_mul_intRamanujanSum_prime_pow` is sharp over `ℂ` (with `f = 1`), since
`c_{p^k}^ℤ(0) = φ(p^k) ≥ 1` does not tend to `0` as `k → ∞`. -/
theorem not_summable_intRamanujanSum_prime_pow_zero {p : ℕ} (hp : p.Prime) :
    ¬ Summable (fun k : ℕ ↦ (intRamanujanSum (p ^ k) 0 : ℂ)) := by
  intro hsum
  have htend :
      Tendsto (fun k : ℕ ↦ ‖(intRamanujanSum (p ^ k) 0 : ℂ)‖) atTop (𝓝 0) := by
    have h0 := hsum.tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at h0
    simpa only [norm_zero] using h0.norm
  have hge : ∀ k : ℕ, (1 : ℝ) ≤ ‖(intRamanujanSum (p ^ k) 0 : ℂ)‖ := fun k ↦ by
    rw [intRamanujanSum_zero_right, Int.cast_natCast, norm_natCast]
    exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hle : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (Eventually.of_forall hge)
  norm_num at hle

/-- **Domain-sharpness witness (`a = 0`, complex `ZMod.ramanujanSum` form)**:
`k ↦ ramanujanSum (p ^ k) 0` is not summable in `ℂ`. -/
theorem not_summable_ramanujanSum_prime_pow_zero {p : ℕ} [Fact p.Prime] :
    ¬ Summable (fun k : ℕ ↦ ramanujanSum (p ^ k) (0 : ZMod (p ^ k))) := by
  have heq : (fun k : ℕ ↦ ramanujanSum (p ^ k) (0 : ZMod (p ^ k))) =
      fun k : ℕ ↦ (intRamanujanSum (p ^ k) 0 : ℂ) := funext fun k ↦ by
    rw [ramanujanSum_zero, intRamanujanSum_zero_right, Int.cast_natCast]
  rw [heq]
  exact not_summable_intRamanujanSum_prime_pow_zero Fact.out

end EulerFactorSeries

end ZMod
