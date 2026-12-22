module

public import PaperLib.NumberTheory.ArithmeticFunction.MultiplicativeRing
public import PaperLib.NumberTheory.ArithmeticFunction.UnitaryDivisors
public import PaperLib.NumberTheory.ArithmeticFunction.BellSeries
public import PaperLib.NumberTheory.LSeries.Classical
public import Mathlib.NumberTheory.ArithmeticFunction.LFunction
public import TauCeti.NumberTheory.ArithmeticFunction.DedekindPsi
public import TauCeti.NumberTheory.ArithmeticFunction.DilateSq

import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Bell Series of Arithmetic Functions, Rational Local Factors, and Global Convolution Identities

Building on `PaperLib.NumberTheory.ArithmeticFunction.BellSeries`, this module
(`PaperLib.NumberTheory.ArithmeticFunction.BellSeriesIdentities`) develops further Bell-series
identities: for $f : \mathbb{N} \to R$ and $p \in \mathbb{N}$, E. T. Bell's formal power series
$f_p(X) = \sum_{n=0}^\infty f(p^n) X^n \in R\llbracket X \rrbracket$ converts Dirichlet convolution
into power-series multiplication at every prime and reduces global nonlinear convolution identities
among multiplicative arithmetic functions to polynomial algebra in $X$:
1. **Bell series linearity, `ofPowerSeries` bridge, and square dilation**:
   `PaperLib.ArithmeticFunction.bellSeriesLinearMap`,
   `PaperLib.ArithmeticFunction.bellSeries_ofPowerSeries`, and
   `ArithmeticFunction.dilateSq` packaged as
   `PaperLib.ArithmeticFunction.dilateSqRingHom` with multiplicativity preservation and
   $X^2$-substitution.
2. **Finite convolution products and Euler product reconstruction**:
   `PaperLib.ArithmeticFunction.bellSeries_prod`,
   `PaperLib.ArithmeticFunction.IsMultiplicative.eulerProduct_ofPowerSeries_bellSeries`, and
   inverse Bell series identities for `PaperLib.ArithmeticFunction.IsMultiplicative.inv`.
3. **Geometric Bell series, Dedekind's $\psi$, and rational local factors**: twist rescaling and
   rational Bell-series identities for $\mu^2$, $\sigma_k$, $\varphi$, Dedekind's $\psi$, $\mu^*$,
   $\tau^*$, and square dilations.
4. **Classical global convolution identities via Bell series**: Liouville, Gegenbauer, Dedekind,
   unitary divisor-count, and Ramanujan's 1916 divisor-product convolution identities.

## Main declarations

- `PaperLib.ArithmeticFunction.bellSeriesLinearMap`,
  `PaperLib.ArithmeticFunction.bellSeries_ofPowerSeries`:
  $S$-linear Bell series map and `ofPowerSeries` bridge.
- `PaperLib.ArithmeticFunction.dilateSqRingHom`,
  `PaperLib.ArithmeticFunction.IsMultiplicative.dilateSq`,
  `PaperLib.ArithmeticFunction.bellSeries_dilateSq`: square dilation (`ArithmeticFunction.dilateSq`)
  as a Dirichlet ring endomorphism, multiplicativity preservation, and $X^2$-substitution.
- `PaperLib.ArithmeticFunction.bellSeries_prod`,
  `PaperLib.ArithmeticFunction.IsMultiplicative.eulerProduct_ofPowerSeries_bellSeries`: finite
  Dirichlet products and formal Euler product reconstruction.
- `PaperLib.ArithmeticFunction.IsCompletelyMultiplicative.bellSeries_mul_one_sub_C_mul_X`,
  `PaperLib.ArithmeticFunction.bellSeries_pmul_of_isCompletelyMultiplicative`,
  `PaperLib.ArithmeticFunction.mul_bellSeries_dedekindPsi`: right geometric Bell series, twist
  rescaling, and rational local factors.
- `PaperLib.ArithmeticFunction.zeta_mul_liouville`,
  `PaperLib.ArithmeticFunction.pmul_moebius_self_eq_zeta_mul_dilateSq_moebius`,
  `PaperLib.ArithmeticFunction.dedekindPsi_mul_dilateSq_zeta`,
  `PaperLib.ArithmeticFunction.unitaryDivisorCount_mul_dilateSq_zeta`,
  `PaperLib.ArithmeticFunction.pmul_sigma_mul_dilateSq_pow`,
  `PaperLib.ArithmeticFunction.pmul_sigma_zero_self_mul_dilateSq_zeta`,
  `PaperLib.ArithmeticFunction.coe_pmul_sigma_eq`: classical global convolution identities via Bell
  series.
-/

public section

namespace PaperLib.ArithmeticFunction

open _root_.ArithmeticFunction
open scoped zeta Moebius sigma

/-! ### Bell formal power series and square dilation -/

/-- Forming the Bell series commutes with casting from `ArithmeticFunction ℕ` into `R`. -/
theorem bellSeries_natCoe {R : Type*} [Semiring R] (f : ArithmeticFunction ℕ) (p : ℕ) :
    bellSeries p (f : ArithmeticFunction R) = (bellSeries p f).map (Nat.castRingHom R) := by
  ext n; simp

/-- Evaluation of the Bell series at $p \in \mathbb{N}$ packaged as an $S$-linear map. -/
@[expose] def bellSeriesLinearMap (S R : Type*) [Semiring S] [Semiring R] [Module S R] (p : ℕ) :
    ArithmeticFunction R →ₗ[S] PowerSeries R where
  toFun := bellSeries p
  map_add' := bellSeries_add p
  map_smul' := bellSeries_smul p

/-- Unfolded `LinearMap` definition of `PaperLib.ArithmeticFunction.bellSeriesLinearMap`. -/
theorem bellSeriesLinearMap_def (S R : Type*) [Semiring S] [Semiring R] [Module S R] (p : ℕ) :
    bellSeriesLinearMap S R p =
      { toFun := bellSeries p, map_add' := bellSeries_add p,
        map_smul' := bellSeries_smul p } := rfl

/-- Evaluation of `PaperLib.ArithmeticFunction.bellSeriesLinearMap` on `f`. -/
@[simp, grind =] theorem bellSeriesLinearMap_apply (S R : Type*) [Semiring S] [Semiring R]
    [Module S R] (p : ℕ) (f : ArithmeticFunction R) :
    bellSeriesLinearMap S R p f = bellSeries p f := rfl

/-- Forming the Bell series commutes with casting from `ArithmeticFunction ℤ` into `R`. -/
theorem bellSeries_intCoe {R : Type*} [Ring R] (f : ArithmeticFunction ℤ) (p : ℕ) :
    bellSeries p (f : ArithmeticFunction R) = (bellSeries p f).map (Int.castRingHom R) := by
  ext n; simp

section OfPowerSeries
variable {R : Type*} [CommSemiring R]
/-- For $q > 1$, taking the Bell series at $q$ is a left inverse to `ofPowerSeries q`. -/
@[simp] theorem bellSeries_ofPowerSeries {q : ℕ} (hq : 1 < q) (F : PowerSeries R) :
    bellSeries q (ofPowerSeries q F) = F := by
  ext k; rw [coeff_bellSeries, ofPowerSeries_apply_pow hq]

/-- For $q > 1$, `ofPowerSeries q (bellSeries q f)` agrees with $f$ on all powers $q^k$. -/
theorem ofPowerSeries_bellSeries_apply_pow {q : ℕ} (hq : 1 < q) (f : ArithmeticFunction R)
    (k : ℕ) : ofPowerSeries q (bellSeries q f) (q ^ k) = f (q ^ k) := by
  rw [ofPowerSeries_apply_pow hq, coeff_bellSeries]
end OfPowerSeries

section Zero
variable {R : Type*} [Zero R]

/-- On any self-product $m \cdot m$, `f.dilateSq` evaluates to $f(m)$. -/
@[simp, grind =] theorem dilateSq_apply_mul_self (f : ArithmeticFunction R) (m : ℕ) :
    f.dilateSq (m * m) = f m := by rw [← sq, dilateSq_apply_sq]

/-- `dilateSq` maps `0` to `0`. -/
@[simp] theorem dilateSq_zero : (0 : ArithmeticFunction R).dilateSq = 0 := by
  ext n; simp [dilateSq_apply]
end Zero

/-- `dilateSq` commutes with pointwise addition. -/
@[simp] theorem dilateSq_add {R : Type*} [AddCommMonoid R] (f g : ArithmeticFunction R) :
    (f + g).dilateSq = f.dilateSq + g.dilateSq := by
  ext n; simp only [dilateSq_apply, add_apply]; split_ifs <;> simp

/-- `dilateSq` commutes with pointwise negation. -/
@[simp] theorem dilateSq_neg {R : Type*} [AddCommGroup R] (f : ArithmeticFunction R) :
    (-f).dilateSq = -f.dilateSq := by
  ext n; simp only [dilateSq_apply, neg_apply]; split_ifs <;> simp

/-- `dilateSq` commutes with pointwise subtraction. -/
@[simp] theorem dilateSq_sub {R : Type*} [AddCommGroup R] (f g : ArithmeticFunction R) :
    (f - g).dilateSq = f.dilateSq - g.dilateSq := by
  ext n; simp only [dilateSq_apply, sub_apply]; split_ifs <;> simp

/-- `dilateSq` commutes with casting from `ArithmeticFunction ℕ` into a semiring `R`. -/
theorem dilateSq_natCoe {R : Type*} [Semiring R] (f : ArithmeticFunction ℕ) :
    ((f.dilateSq : ArithmeticFunction ℕ) : ArithmeticFunction R) =
      (f : ArithmeticFunction R).dilateSq := by
  ext n; by_cases h : IsSquare n <;> simp [dilateSq_apply, h]

/-- `dilateSq` commutes with casting from `ArithmeticFunction ℤ` into a ring `R`. -/
theorem dilateSq_intCoe {R : Type*} [Ring R] (f : ArithmeticFunction ℤ) :
    ((f.dilateSq : ArithmeticFunction ℤ) : ArithmeticFunction R) =
      (f : ArithmeticFunction R).dilateSq := by
  ext n; by_cases h : IsSquare n <;> simp [dilateSq_apply, h]

/-- `dilateSq` distributes over pointwise multiplication `ArithmeticFunction.pmul`. -/
theorem dilateSq_pmul {R : Type*} [MulZeroClass R] (f g : ArithmeticFunction R) :
    (f.pmul g).dilateSq = f.dilateSq.pmul g.dilateSq := by
  ext n; simp only [dilateSq_apply, pmul_apply]; split_ifs <;> simp

/-- `ArithmeticFunction.dilateSq` packaged as a ring endomorphism under Dirichlet
convolution. -/
@[expose] def dilateSqRingHom (R : Type*) [Semiring R] :
    ArithmeticFunction R →+* ArithmeticFunction R :=
  { toFun := fun f ↦ f.dilateSq, map_one' := dilateSq_one, map_mul' := dilateSq_mul,
    map_zero' := dilateSq_zero, map_add' := dilateSq_add }

/-- Unfolded `RingHom` definition of `PaperLib.ArithmeticFunction.dilateSqRingHom`. -/
theorem dilateSqRingHom_def (R : Type*) [Semiring R] : dilateSqRingHom R =
    { toFun := fun f ↦ f.dilateSq, map_one' := dilateSq_one, map_mul' := dilateSq_mul,
      map_zero' := dilateSq_zero, map_add' := dilateSq_add } := rfl

/-- Evaluation of `PaperLib.ArithmeticFunction.dilateSqRingHom` on `f`. -/
@[simp] theorem dilateSqRingHom_apply (R : Type*) [Semiring R] (f : ArithmeticFunction R) :
    dilateSqRingHom R f = f.dilateSq := by ext n; rfl

/-- `dilateSq` preserves coprime multiplicativity over any monoid with zero. -/
@[arith_mult] theorem IsMultiplicative.dilateSq {R : Type*} [MonoidWithZero R]
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) :
    f.dilateSq.IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]; refine ⟨by simp [hf.map_one], fun {a b} ha hb hcop ↦ ?_⟩
  by_cases h : IsSquare a ∧ IsSquare b
  · rcases h with ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
    have huv := (hcop.coprime_dvd_left (dvd_mul_right u u)).coprime_dvd_right (dvd_mul_right v v)
    rw [show u * u * (v * v) = (u * v) * (u * v) by ring, dilateSq_apply_mul_self,
      dilateSq_apply_mul_self, dilateSq_apply_mul_self, hf.map_mul_of_coprime huv]
  · have hnab : ¬ IsSquare (a * b) := fun ⟨c, hc⟩ ↦ by
      have hsq : ∀ {x y : ℕ}, x.Coprime y → x * y = c ^ 2 → IsSquare x := fun hxy hmul ↦
        let ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hxy.gcd_eq_one) hmul
        ⟨d, sq d ▸ hd⟩
      exact h ⟨hsq hcop (sq c ▸ hc), hsq hcop.symm (mul_comm a b ▸ sq c ▸ hc)⟩
    rw [dilateSq_apply_of_not_isSquare f hnab]; rcases not_and_or.mp h with ha_ns | hb_ns
    · rw [dilateSq_apply_of_not_isSquare f ha_ns, zero_mul]
    · rw [dilateSq_apply_of_not_isSquare f hb_ns, mul_zero]

/-- If $f$ is completely multiplicative and vanishes on all $m \ge 2$, then `f.dilateSq` is
completely multiplicative. -/
theorem IsCompletelyMultiplicative.dilateSq {R : Type*} [MonoidWithZero R]
    {f : ArithmeticFunction R} (hf : f.IsCompletelyMultiplicative) (h1 : ∀ m : ℕ, 2 ≤ m → f m = 0) :
    f.dilateSq.IsCompletelyMultiplicative := by
  have heq : f.dilateSq = 1 := by
    ext m; rw [dilateSq_apply]; split_ifs with hm
    · obtain ⟨k, rfl⟩ := hm; rw [Nat.sqrt_eq]
      rcases eq_or_ne k 0 with rfl | hk0; · simp
      rcases eq_or_ne k 1 with rfl | hk1; · simpa using hf.map_one
      rw [h1 k (by omega), one_apply_ne (fun h ↦ hk1 (Nat.eq_one_of_mul_eq_one_right h))]
    · rw [one_apply_ne (fun h ↦ hm (by rw [h]; exact IsSquare.one))]
  rw [heq]
  exact isCompletelyMultiplicative_one

/-- Even-degree coefficients of the Bell series of `f.dilateSq` equal $f(p^k)$. -/
theorem coeff_bellSeries_dilateSq_mul_two {R : Type*} [Semiring R] (f : ArithmeticFunction R)
    (p k : ℕ) : (bellSeries p f.dilateSq).coeff (2 * k) = f (p ^ k) := by
  rw [coeff_bellSeries, mul_comm 2 k, pow_mul, dilateSq_apply_sq]

/-- At any non-square $p$, odd-degree coefficients of `bellSeries p f.dilateSq` vanish. -/
theorem coeff_bellSeries_dilateSq_mul_two_add_one_of_not_isSquare {R : Type*} [Semiring R]
    (f : ArithmeticFunction R) {p : ℕ} (hp : ¬ IsSquare p) (k : ℕ) :
    (bellSeries p f.dilateSq).coeff (2 * k + 1) = 0 := by
  rw [coeff_bellSeries]; apply dilateSq_apply_of_not_isSquare; intro hsq; apply hp
  rw [Nat.isSquare_iff_even_factorization] at hsq ⊢; intro q hq; have hqp := hsq q hq
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul, Nat.even_mul] at hqp
  exact hqp.resolve_left fun ⟨r, hr⟩ ↦ by omega

/-- At any prime $p$, odd-degree coefficients of the Bell series of `f.dilateSq` vanish. -/
theorem coeff_bellSeries_dilateSq_mul_two_add_one {R : Type*} [Semiring R]
    (f : ArithmeticFunction R) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (bellSeries p f.dilateSq).coeff (2 * k + 1) = 0 :=
  coeff_bellSeries_dilateSq_mul_two_add_one_of_not_isSquare f hp.prime.not_isSquare k

/-- For non-square $p$, `bellSeries p f.dilateSq` equals `(bellSeries p f).subst (X ^ 2)`. -/
theorem bellSeries_dilateSq_of_not_isSquare {R : Type*} [CommRing R] (f : ArithmeticFunction R)
    {p : ℕ} (hp : ¬ IsSquare p) :
    bellSeries p f.dilateSq = (bellSeries p f).subst (PowerSeries.X ^ 2) := by
  ext n; rw [PowerSeries.coeff_subst_X_pow two_ne_zero, Algebra.algebraMap_self, RingHom.id_apply]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, ite_eq_left ⟨k, rfl⟩, Nat.mul_div_right k two_pos,
      coeff_bellSeries_dilateSq_mul_two, coeff_bellSeries]
  · rw [ite_eq_right (by omega), coeff_bellSeries_dilateSq_mul_two_add_one_of_not_isSquare f hp k]

/-- At any prime $p$, `bellSeries p f.dilateSq = (bellSeries p f).subst (PowerSeries.X ^ 2)`. -/
theorem bellSeries_dilateSq {R : Type*} [CommRing R] (f : ArithmeticFunction R) {p : ℕ}
    (hp : p.Prime) : bellSeries p f.dilateSq = (bellSeries p f).subst (PowerSeries.X ^ 2) :=
  bellSeries_dilateSq_of_not_isSquare f hp.prime.not_isSquare

/-! ### Finite convolution products and Euler product reconstruction -/

/-- At any prime $p$, the Bell series commutes with finite Dirichlet convolution products. -/
theorem bellSeries_prod {R : Type*} [CommSemiring R] {ι : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ArithmeticFunction R) :
    bellSeries p (∏ i ∈ s, f i) = ∏ i ∈ s, bellSeries p (f i) := by
  simpa only [bellSeriesRingHom_apply] using map_prod (bellSeriesRingHom R hp) f s

section CommRing
variable {R : Type*} [CommRing R]
private lemma finsetProd_ofPowerSeries_apply_prime_pow_eq_zero (G : Nat.Primes → PowerSeries R)
    {p : ℕ} (hp : p.Prime) (t : Finset Nat.Primes) (ht : (⟨p, hp⟩ : Nat.Primes) ∉ t) {j : ℕ}
    (hj : j ≠ 0) : (∏ q ∈ t, ofPowerSeries (q : ℕ) (G q)) (p ^ j) = 0 := by
  classical
  induction t using Finset.induction_on generalizing j with
  | empty => simpa using one_apply_ne (R := R) (Nat.one_lt_pow hj hp.one_lt).ne'
  | insert q s hqs ih =>
    have hq_ne : (q : ℕ) ≠ p := fun h ↦
      ht ((Subtype.ext h : q = ⟨p, hp⟩) ▸ Finset.mem_insert_self q s)
    rw [Finset.prod_insert hqs, _root_.ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun x y ↦ ofPowerSeries (q : ℕ) (G q) x *
        (∏ r ∈ s, ofPowerSeries (r : ℕ) (G r)) y), Nat.sum_divisors_prime_pow hp]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)) hp.pos]
    rcases eq_or_ne u 0 with rfl | hu0
    · rw [Nat.sub_zero, ih (fun h ↦ ht (Finset.mem_insert_of_mem h)) hj, mul_zero]
    · have hnot_pow : ¬ ∃ m : ℕ, (q : ℕ) ^ m = p ^ u := fun ⟨m, hm⟩ ↦ hq_ne
        ((Nat.prime_dvd_prime_iff_eq hp q.prop).mp
          (hp.dvd_of_dvd_pow (hm ▸ dvd_pow_self p hu0))).symm
      rw [ofPowerSeries_apply q.prop.one_lt, Function.extend_apply' _ _ _ hnot_pow,
        Pi.zero_apply, zero_mul]

/-- **Formal Euler Product Reconstruction via Bell Series**: every multiplicative arithmetic
function over a commutative ring equals the formal Euler product over `Nat.Primes` of
`ofPowerSeries p (bellSeries p f)`. -/
theorem IsMultiplicative.eulerProduct_ofPowerSeries_bellSeries {f : ArithmeticFunction R}
    (hf : f.IsMultiplicative) :
    _root_.ArithmeticFunction.eulerProduct
      (fun p : Nat.Primes ↦ ofPowerSeries (p : ℕ) (bellSeries (p : ℕ) f)) = f := by
  classical
  let F : Nat.Primes → ArithmeticFunction R := fun p ↦ ofPowerSeries (p : ℕ) (bellSeries (p : ℕ) f)
  have hconst : ∀ p : Nat.Primes, (bellSeries (p : ℕ) f).constantCoeff = 1 :=
    fun p ↦ (constantCoeff_bellSeries (p : ℕ) f).trans hf.map_one
  have hmultF : ∀ p : Nat.Primes, (F p).IsMultiplicative := fun p ↦
    isMultiplicative_ofPowerSeries_of_isPrimePow (p : ℕ) p.prop.isPrimePow (bellSeries (p : ℕ) f)
      (hconst p)
  have hmultE : (_root_.ArithmeticFunction.eulerProduct F).IsMultiplicative :=
    isMultiplicative_eulerProduct F hmultF
  have : Northcott (fun p : Nat.Primes ↦ (p : ℕ)) :=
    ⟨fun b ↦ (Set.finite_Iic b).preimage Subtype.val_injective.injOn⟩
  rw [hmultE.eq_iff_eq_on_prime_powers _ _ hf]; intro p k hp
  rcases eq_or_ne k 0 with rfl | hk; · rw [pow_zero, hmultE.map_one, hf.map_one]
  let p₀ : Nat.Primes := ⟨p, hp⟩
  have hev1 := tendsTo_eulerProduct_ofPowerSeries (fun q : Nat.Primes ↦ (q : ℕ))
    (fun q ↦ bellSeries (q : ℕ) f) hconst (p ^ k)
  have hev2 : ∀ᶠ s : Finset Nat.Primes in Filter.atTop, p₀ ∈ s :=
    Filter.eventually_atTop.mpr ⟨{p₀}, fun _ hs ↦ hs (Finset.mem_singleton_self p₀)⟩
  obtain ⟨s, heq, hp₀s⟩ := (hev1.and hev2).exists
  rw [← heq, ← Finset.insert_erase hp₀s, Finset.prod_insert (Finset.notMem_erase p₀ s),
    _root_.ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun x y ↦ F p₀ x * (∏ q ∈ s.erase p₀, F q) y),
    Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ']
  have htail : ∑ i ∈ Finset.range k,
      F p₀ (p ^ k / p ^ (i + 1)) * (∏ q ∈ s.erase p₀, F q) (p ^ (i + 1)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [finsetProd_ofPowerSeries_apply_prime_pow_eq_zero (fun q ↦ bellSeries (q : ℕ) f) hp
        (s.erase p₀) (Finset.notMem_erase p₀ s) (Nat.succ_ne_zero i), mul_zero]
  rw [htail, zero_add, pow_zero, Nat.div_one,
    (isMultiplicative_finsetProd F (s.erase p₀) fun q _ ↦ hmultF q).map_one, mul_one]
  exact ofPowerSeries_bellSeries_apply_pow hp.one_lt f k

/-- Left formal power-series inverse identity for `IsMultiplicative.inv hf` at any prime $p$. -/
theorem IsMultiplicative.bellSeries_inv_mul {f : ArithmeticFunction R} (hf : f.IsMultiplicative)
    {p : ℕ} (hp : p.Prime) : bellSeries p (IsMultiplicative.inv hf) * bellSeries p f = 1 := by
  rw [← bellSeries_mul hp, IsMultiplicative.inv_mul hf, bellSeries_one hp]

/-- Right formal power-series inverse identity for `IsMultiplicative.inv hf` at any prime $p$. -/
theorem IsMultiplicative.mul_bellSeries_inv {f : ArithmeticFunction R} (hf : f.IsMultiplicative)
    {p : ℕ} (hp : p.Prime) : bellSeries p f * bellSeries p (IsMultiplicative.inv hf) = 1 := by
  rw [← bellSeries_mul hp, IsMultiplicative.mul_inv hf, bellSeries_one hp]
end CommRing

/-! ### Geometric Bell series, Dedekind's $\psi$ function, and rational local factors -/

section RingHelpers
variable {R : Type*} [Ring R]
private lemma coeff_zero_one_sub_C_mul_X_mul (r : R) (F : PowerSeries R) :
    ((1 - PowerSeries.C r * PowerSeries.X) * F).coeff 0 = F.coeff 0 := by
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero]

private lemma coeff_succ_one_sub_C_mul_X_mul (r : R) (F : PowerSeries R) (n : ℕ) :
    ((1 - PowerSeries.C r * PowerSeries.X) * F).coeff (n + 1) =
      F.coeff (n + 1) - r * F.coeff n := by
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

/-- Right-multiplied geometric Bell series identity $f_p(X) (1 - f(p) X) = 1$. -/
theorem IsCompletelyMultiplicative.bellSeries_mul_one_sub_C_mul_X {f : ArithmeticFunction R}
    (hf : f.IsCompletelyMultiplicative) (p : ℕ) :
    bellSeries p f * (1 - PowerSeries.C (f p) * PowerSeries.X) = 1 := by
  ext n; cases n with
  | zero => rw [mul_sub, mul_one, ← mul_assoc, map_sub, PowerSeries.coeff_zero_mul_X, sub_zero,
      coeff_bellSeries, pow_zero, hf.map_one, PowerSeries.coeff_zero_one]
  | succ n => rw [mul_sub, mul_one, ← mul_assoc, map_sub, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_mul_C, coeff_bellSeries, coeff_bellSeries, pow_succ,
      hf.map_mul (p ^ n) p, sub_self, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n)]
end RingHelpers

/-- Twisting $f$ by completely multiplicative $h$ rescales $(f \cdot h)_p(X) = f_p(h(p) X)$. -/
theorem bellSeries_pmul_of_isCompletelyMultiplicative {R : Type*} [CommSemiring R]
    (f : ArithmeticFunction R) {h : ArithmeticFunction R} (hh : h.IsCompletelyMultiplicative)
    (p : ℕ) : bellSeries p (f.pmul h) = PowerSeries.rescale (h p) (bellSeries p f) := by
  ext n
  rw [coeff_bellSeries, pmul_apply, PowerSeries.coeff_rescale, coeff_bellSeries,
    hh.map_pow p n, mul_comm]

/-- For every natural number $n$, $n \le \psi(n)$. -/
theorem le_dedekindPsi (n : ℕ) : (n : ℤ) ≤ dedekindPsi n := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  have hterm : (n : ℤ) = μ 1 ^ 2 * ((n / 1 : ℕ) : ℤ) := by simp
  have hnonneg : ∀ d ∈ n.divisors, (0 : ℤ) ≤ μ d ^ 2 * ((n / d : ℕ) : ℤ) :=
    fun d _ ↦ mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  exact hterm.trans_le ((Finset.single_le_sum hnonneg (Nat.one_mem_divisors.mpr hn)).trans_eq
    (dedekindPsi_apply n).symm)

/-- Concrete prime-square evaluation: $\psi(4) = 4 + 2 = 6$. -/
theorem dedekindPsi_four : dedekindPsi 4 = 6 := by
  have h := dedekindPsi_apply_prime_pow (p := 2) (k := 2) Nat.prime_two (by decide)
  norm_num at h
  exact h

section RationalLocalFactors
variable {R : Type*} [CommRing R]

/-- At any prime $p$, the Bell series of $\mu^2 = \mu \cdot \mu$ is $1 + X$. -/
@[simp] theorem bellSeries_pmul_moebius_self {p : ℕ} (hp : p.Prime) :
    bellSeries p ((pmul μ μ : ArithmeticFunction ℤ) : ArithmeticFunction R) =
      1 + PowerSeries.X := by
  have hpmul : (pmul μ μ : ArithmeticFunction ℤ) = pmul μ liouville := by
    ext n; rw [pmul_apply, pmul_apply]; rcases eq_or_ne n 0 with rfl | hn; · simp
    by_cases hsq : Squarefree n <;> simp [hsq, liouville_apply hn]
  have hμ : bellSeries p (μ : ArithmeticFunction ℤ) = (1 - PowerSeries.X : PowerSeries ℤ) :=
    bellSeries_moebius (R := ℤ) hp
  have hint : bellSeries p (pmul μ μ : ArithmeticFunction ℤ) = 1 + PowerSeries.X := by
    rw [hpmul, bellSeries_pmul_of_isCompletelyMultiplicative μ isCompletelyMultiplicative_liouville,
      hμ, liouville_apply hp.ne_zero, cardFactors_apply_prime hp, pow_one, map_sub, map_one,
      PowerSeries.rescale_neg_one_X, sub_neg_eq_add]
  rw [bellSeries_intCoe, hint, map_add, map_one, PowerSeries.map_X]

/-- At any prime $p$, $(1 - X)(1 - p^k X)(\sigma_k)_p(X) = 1$ in $R\llbracket X \rrbracket$. -/
theorem mul_bellSeries_sigma (k : ℕ) {p : ℕ} (hp : p.Prime) :
    (1 - PowerSeries.X) * (1 - PowerSeries.C ((p ^ k : ℕ) : R) * PowerSeries.X) *
      bellSeries p (σ k : ArithmeticFunction R) = 1 := by
  have hsig : (σ k : ArithmeticFunction R) =
      (ζ : ArithmeticFunction R) * (pow k : ArithmeticFunction R) := by
    rw [← zeta_mul_pow_eq_sigma, natCoe_mul]
  have hpow : (1 - PowerSeries.C ((p ^ k : ℕ) : R) * PowerSeries.X) *
      bellSeries p (pow k : ArithmeticFunction R) = 1 := by
    simpa [hp.ne_zero] using
      ((isCompletelyMultiplicative_pow k).natCast (R := R)).one_sub_C_mul_X_mul_bellSeries p
  calc (1 - PowerSeries.X) * (1 - PowerSeries.C ((p ^ k : ℕ) : R) * PowerSeries.X) *
          bellSeries p (σ k : ArithmeticFunction R)
      = ((1 - PowerSeries.X) * bellSeries p (ζ : ArithmeticFunction R)) *
          ((1 - PowerSeries.C ((p ^ k : ℕ) : R) * PowerSeries.X) *
            bellSeries p (pow k : ArithmeticFunction R)) := by rw [hsig, bellSeries_mul hp]; ring
    _ = 1 := by rw [one_sub_X_mul_bellSeries_zeta hp, hpow, mul_one]

/-- At any prime $p$, $(1 - p X) \varphi_p(X) = 1 - X$ in $R\llbracket X \rrbracket$. -/
theorem mul_bellSeries_totient {p : ℕ} (hp : p.Prime) :
    (1 - PowerSeries.C (p : R) * PowerSeries.X) *
      bellSeries p (totient : ArithmeticFunction R) = 1 - PowerSeries.X := by
  have htot_R : (totient : ArithmeticFunction R) =
      (_root_.ArithmeticFunction.id : ArithmeticFunction R) * (μ : ArithmeticFunction R) := by
    rw [← mul_one (totient : ArithmeticFunction R), ← coe_zeta_mul_coe_moebius, ← mul_assoc,
      ← natCoe_mul, totient_mul_zeta]
  have hid := (isCompletelyMultiplicative_id.natCast (R := R)).one_sub_C_mul_X_mul_bellSeries p
  rw [natCoe_apply, id_apply] at hid
  rw [htot_R, bellSeries_mul hp, ← mul_assoc, hid, one_mul, bellSeries_moebius hp]

/-- At any prime $p$, $(1 - p X) \psi_p(X) = 1 + X$ in $R\llbracket X \rrbracket$. -/
theorem mul_bellSeries_dedekindPsi {p : ℕ} (hp : p.Prime) :
    (1 - PowerSeries.C (p : R) * PowerSeries.X) *
      bellSeries p (dedekindPsi : ArithmeticFunction R) = 1 + PowerSeries.X := by
  have hpsi_R : (dedekindPsi : ArithmeticFunction R) =
      (_root_.ArithmeticFunction.id : ArithmeticFunction R) *
        ((pmul μ μ : ArithmeticFunction ℤ) : ArithmeticFunction R) := by
    rw [dedekindPsi_def, mul_comm, intCoe_mul, coe_coe]
  have hid := (isCompletelyMultiplicative_id.natCast (R := R)).one_sub_C_mul_X_mul_bellSeries p
  rw [natCoe_apply, id_apply] at hid
  rw [hpsi_R, bellSeries_mul hp, ← mul_assoc, hid, one_mul, bellSeries_pmul_moebius_self hp]

/-- At any prime $p$, $(1 - X) \mu^*_p(X) = 1 - 2 X$ in $R\llbracket X \rrbracket$. -/
theorem one_sub_X_mul_bellSeries_unitaryMoebius {p : ℕ} (hp : p.Prime) :
    (1 - PowerSeries.X) * bellSeries p (unitaryMoebius : ArithmeticFunction R) =
      1 - 2 * PowerSeries.X := by
  have hrel : bellSeries p (unitaryMoebius : ArithmeticFunction R) =
      2 - bellSeries p (ζ : ArithmeticFunction R) := by
    ext n; rw [coeff_bellSeries, map_sub, coeff_bellSeries, intCoe_apply, natCoe_apply,
      show (2 : PowerSeries R) = 1 + 1 by norm_num, map_add]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [pow_zero, unitaryMoebius_one, zeta_apply_ne one_ne_zero, PowerSeries.coeff_zero_one]
      norm_num
    · rw [unitaryMoebius_apply_prime_pow hp hn, zeta_apply_ne (pow_ne_zero n hp.ne_zero),
        PowerSeries.coeff_one, ite_eq_right hn]; norm_num
  calc (1 - PowerSeries.X) * bellSeries p (unitaryMoebius : ArithmeticFunction R)
      = 2 * (1 - PowerSeries.X) -
          (1 - PowerSeries.X) * bellSeries p (ζ : ArithmeticFunction R) := by rw [hrel]; ring
    _ = 1 - 2 * PowerSeries.X := by rw [one_sub_X_mul_bellSeries_zeta hp]; ring

/-- At any prime $p$, $(1 - X) \tau^*_p(X) = 1 + X$ in $R\llbracket X \rrbracket$. -/
theorem one_sub_X_mul_bellSeries_unitaryDivisorCount {p : ℕ} (hp : p.Prime) :
    (1 - PowerSeries.X) * bellSeries p (unitaryDivisorCount : ArithmeticFunction R) =
      1 + PowerSeries.X := by
  have hrel : bellSeries p (unitaryDivisorCount : ArithmeticFunction R) =
      bellSeries p (ζ : ArithmeticFunction R) + bellSeries p (ζ : ArithmeticFunction R) - 1 := by
    ext n; simp only [coeff_bellSeries, map_sub, map_add, natCoe_apply]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [pow_zero, unitaryDivisorCount_one, zeta_apply_ne one_ne_zero, PowerSeries.coeff_zero_one]
      norm_num
    · rw [unitaryDivisorCount_prime_pow hp hn, zeta_apply_ne (pow_ne_zero n hp.ne_zero),
        PowerSeries.coeff_one, ite_eq_right hn]; norm_num
  calc (1 - PowerSeries.X) * bellSeries p (unitaryDivisorCount : ArithmeticFunction R)
      = 2 * ((1 - PowerSeries.X) * bellSeries p (ζ : ArithmeticFunction R)) -
          (1 - PowerSeries.X) := by rw [hrel]; ring
    _ = 1 + PowerSeries.X := by rw [one_sub_X_mul_bellSeries_zeta hp]; ring

/-- If $(1 - r X) f_p(X) = 1$ at prime $p$, then $(1 - r X^2) (f_{\square})_p(X) = 1$. -/
theorem one_sub_C_mul_X_sq_mul_bellSeries_dilateSq (f : ArithmeticFunction R) (r : R)
    {p : ℕ} (hp : p.Prime) (hf : (1 - PowerSeries.C r * PowerSeries.X) * bellSeries p f = 1) :
    (1 - PowerSeries.C r * PowerSeries.X ^ 2) * bellSeries p f.dilateSq = 1 := by
  have hs : PowerSeries.HasSubst (PowerSeries.X ^ 2 : PowerSeries R) := .X_pow two_ne_zero
  have h := congrArg (PowerSeries.substAlgHom (R := R) hs) hf
  rwa [map_mul, map_sub, map_one, map_mul, PowerSeries.C_eq_algebraMap, AlgHom.commutes,
    ← PowerSeries.C_eq_algebraMap, PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom,
    ← bellSeries_dilateSq f hp] at h

/-- At any prime $p$, $(1 - X^2) (\zeta_{\square})_p(X) = 1$. -/
theorem one_sub_X_sq_mul_bellSeries_dilateSq_zeta {p : ℕ} (hp : p.Prime) :
    (1 - PowerSeries.X ^ 2) * bellSeries p (ζ : ArithmeticFunction R).dilateSq = 1 := by
  simpa using one_sub_C_mul_X_sq_mul_bellSeries_dilateSq
    (ζ : ArithmeticFunction R) 1 hp (by simpa using one_sub_X_mul_bellSeries_zeta (R := R) hp)

/-- At any prime $p$, the Bell series of `dilateSq μ` is $1 - X^2$. -/
@[simp] theorem bellSeries_dilateSq_moebius {p : ℕ} (hp : p.Prime) :
    bellSeries p (μ : ArithmeticFunction R).dilateSq = 1 - PowerSeries.X ^ 2 := by
  have hs : PowerSeries.HasSubst (PowerSeries.X ^ 2 : PowerSeries R) := .X_pow two_ne_zero
  rw [bellSeries_dilateSq _ hp, bellSeries_moebius hp, ← PowerSeries.coe_substAlgHom hs,
    map_sub, map_one, PowerSeries.substAlgHom_X]
end RationalLocalFactors

/-! ### Classical global convolution identities proved via Bell series -/

section ClassicalIdentities

private lemma eq_of_mul_eq_of_constantCoeff_eq_one {R : Type*} [CommRing R]
    {u a b : PowerSeries R} (hu : u.constantCoeff = 1) (h : u * a = u * b) : a = b :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (hu ▸ isUnit_one)).mul_left_cancel h

private lemma natCoe_int_injective :
    Function.Injective ((↑) : ArithmeticFunction ℕ → ArithmeticFunction ℤ) :=
  fun _ _ h ↦ ext fun n ↦ Int.ofNat.inj (DFunLike.congr_fun h n)

private lemma dilateSq_zeta_mul_dilateSq_moebius :
    (ζ : ArithmeticFunction ℤ).dilateSq * dilateSq μ = 1 := by
  rw [← dilateSq_mul, coe_zeta_mul_moebius, dilateSq_one]

private lemma coe_mul_moebius {f g : ArithmeticFunction ℕ} (h : f * dilateSq ζ = g) :
    (f : ArithmeticFunction ℤ) = (g : ArithmeticFunction ℤ) * dilateSq μ := by
  rw [← mul_one (f : ArithmeticFunction ℤ), ← dilateSq_zeta_mul_dilateSq_moebius, ← mul_assoc,
    ← dilateSq_natCoe (R := ℤ) ζ, ← natCoe_mul (f := f) (g := dilateSq ζ), h]

/-- **Liouville's Square-Divisor Identity**: $\zeta * \lambda = \zeta_{\square}$. -/
theorem zeta_mul_liouville :
    (ζ : ArithmeticFunction ℤ) * liouville = (ζ : ArithmeticFunction ℤ).dilateSq := by
  rw [(isMultiplicative_zeta.natCast.mul isMultiplicative_liouville).eq_iff_bellSeries_eq
    (IsMultiplicative.dilateSq isMultiplicative_zeta.natCast)]; intro p hp
  have hliouv : (1 + PowerSeries.X) * bellSeries p liouville = 1 := by
    simpa using one_add_X_mul_bellSeries_liouville (R := ℤ) hp
  refine eq_of_mul_eq_of_constantCoeff_eq_one (u := 1 - PowerSeries.X ^ 2) (by simp) ?_
  calc (1 - PowerSeries.X ^ 2) * bellSeries p ((ζ : ArithmeticFunction ℤ) * liouville)
      = ((1 - PowerSeries.X) * bellSeries p (ζ : ArithmeticFunction ℤ)) *
          ((1 + PowerSeries.X) * bellSeries p liouville) := by rw [bellSeries_mul hp]; ring
    _ = (1 - PowerSeries.X ^ 2) * bellSeries p (ζ : ArithmeticFunction ℤ).dilateSq := by
      rw [one_sub_X_mul_bellSeries_zeta hp, hliouv, mul_one,
        one_sub_X_sq_mul_bellSeries_dilateSq_zeta hp]

/-- Möbius-inverted Liouville identity: $\lambda = \zeta_{\square} * \mu$. -/
theorem liouville_eq_dilateSq_zeta_mul_moebius :
    liouville = (ζ : ArithmeticFunction ℤ).dilateSq * μ := by
  rw [← zeta_mul_liouville, mul_comm (ζ : ArithmeticFunction ℤ) liouville, mul_assoc,
    coe_zeta_mul_moebius, mul_one]

/-- **Gegenbauer's Squarefree-Indicator Identity**: $\mu^2 = \zeta * \mu_{\square}$. -/
theorem pmul_moebius_self_eq_zeta_mul_dilateSq_moebius :
    pmul μ μ = (ζ : ArithmeticFunction ℤ) * dilateSq μ := by
  rw [(isMultiplicative_moebius.pmul isMultiplicative_moebius).eq_iff_bellSeries_eq
    (isMultiplicative_zeta.natCast.mul (IsMultiplicative.dilateSq isMultiplicative_moebius))]
  intro p hp
  have hμ2 : bellSeries p (pmul μ μ) = (1 + PowerSeries.X : PowerSeries ℤ) := by
    simpa using bellSeries_pmul_moebius_self (R := ℤ) hp
  have hsqμ : bellSeries p (dilateSq μ) = (1 - PowerSeries.X ^ 2 : PowerSeries ℤ) :=
    bellSeries_dilateSq_moebius (R := ℤ) hp
  refine eq_of_mul_eq_of_constantCoeff_eq_one (u := 1 - PowerSeries.X) (by simp) ?_
  calc (1 - PowerSeries.X) * bellSeries p (pmul μ μ)
      = 1 - PowerSeries.X ^ 2 := by rw [hμ2]; ring
    _ = ((1 - PowerSeries.X) * bellSeries p (ζ : ArithmeticFunction ℤ)) *
          bellSeries p (dilateSq μ) := by rw [one_sub_X_mul_bellSeries_zeta hp, hsqμ, one_mul]
    _ = (1 - PowerSeries.X) * bellSeries p ((ζ : ArithmeticFunction ℤ) * dilateSq μ) := by
      rw [bellSeries_mul hp, mul_assoc]

/-- Squarefree-core factorization identity $\mu^2 * \zeta_{\square} = \zeta$. -/
theorem pmul_moebius_self_mul_dilateSq_zeta :
    pmul μ μ * (ζ : ArithmeticFunction ℤ).dilateSq = (ζ : ArithmeticFunction ℤ) := by
  rw [pmul_moebius_self_eq_zeta_mul_dilateSq_moebius, mul_assoc,
    mul_comm (dilateSq μ) (ζ : ArithmeticFunction ℤ).dilateSq,
    dilateSq_zeta_mul_dilateSq_moebius, mul_one]

/-- **Dedekind $\psi$ Square-Divisor Identity**: $\psi * \zeta_{\square} = \sigma_1$. -/
theorem dedekindPsi_mul_dilateSq_zeta :
    dedekindPsi * (ζ : ArithmeticFunction ℤ).dilateSq = (σ 1 : ArithmeticFunction ℤ) := by
  rw [(isMultiplicative_dedekindPsi.mul
    (IsMultiplicative.dilateSq isMultiplicative_zeta.natCast)).eq_iff_bellSeries_eq
    isMultiplicative_sigma.natCast]
  intro p hp; set u : PowerSeries ℤ :=
    (1 - PowerSeries.X) * (1 - PowerSeries.C (p : ℤ) * PowerSeries.X) * (1 - PowerSeries.X ^ 2)
  refine eq_of_mul_eq_of_constantCoeff_eq_one (u := u) (by simp [u]) ?_
  have hsig := mul_bellSeries_sigma (R := ℤ) 1 hp; rw [pow_one] at hsig
  have hpsi : (1 - PowerSeries.C (p : ℤ) * PowerSeries.X) * bellSeries p dedekindPsi =
      1 + PowerSeries.X := by
    simpa using mul_bellSeries_dedekindPsi (R := ℤ) hp
  calc u * bellSeries p (dedekindPsi * (ζ : ArithmeticFunction ℤ).dilateSq)
      = (1 - PowerSeries.X) * ((1 - PowerSeries.C (p : ℤ) * PowerSeries.X) *
          bellSeries p dedekindPsi) *
          ((1 - PowerSeries.X ^ 2) * bellSeries p (ζ : ArithmeticFunction ℤ).dilateSq) := by
            rw [bellSeries_mul hp]; dsimp only [u]; ring
    _ = ((1 - PowerSeries.X) * (1 - PowerSeries.C (p : ℤ) * PowerSeries.X) *
          bellSeries p (σ 1 : ArithmeticFunction ℤ)) * (1 - PowerSeries.X ^ 2) := by
            rw [hpsi, one_sub_X_sq_mul_bellSeries_dilateSq_zeta hp, hsig]; ring
    _ = u * bellSeries p (σ 1 : ArithmeticFunction ℤ) := by dsimp only [u]; ring

/-- Möbius-inverted Dedekind $\psi$ identity: $\psi = \sigma_1 * \mu_{\square}$. -/
theorem dedekindPsi_eq_sigma_one_mul_dilateSq_moebius :
    dedekindPsi = (σ 1 : ArithmeticFunction ℤ) * dilateSq μ := by
  rw [← mul_one dedekindPsi, ← dilateSq_zeta_mul_dilateSq_moebius, ← mul_assoc,
    dedekindPsi_mul_dilateSq_zeta]

/-- **Unitary Divisor-Count Identity**: $\tau^* * \zeta_{\square} = \sigma_0$. -/
theorem unitaryDivisorCount_mul_dilateSq_zeta : unitaryDivisorCount * dilateSq ζ = σ 0 := by
  apply natCoe_int_injective; rw [natCoe_mul, dilateSq_natCoe (R := ℤ) ζ,
    (isMultiplicative_unitaryDivisorCount.natCast.mul
      (IsMultiplicative.dilateSq isMultiplicative_zeta.natCast)).eq_iff_bellSeries_eq
      isMultiplicative_sigma.natCast]
  intro p hp; set u : PowerSeries ℤ := (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2)
  refine eq_of_mul_eq_of_constantCoeff_eq_one (u := u) (by simp [u]) ?_
  have hsig := mul_bellSeries_sigma (R := ℤ) 0 hp
  rw [pow_zero, Nat.cast_one, map_one, one_mul, ← sq] at hsig
  calc u * bellSeries p ((unitaryDivisorCount : ArithmeticFunction ℤ) *
          (ζ : ArithmeticFunction ℤ).dilateSq)
      = (1 - PowerSeries.X) * ((1 - PowerSeries.X) *
          bellSeries p (unitaryDivisorCount : ArithmeticFunction ℤ)) *
          ((1 - PowerSeries.X ^ 2) * bellSeries p (ζ : ArithmeticFunction ℤ).dilateSq) := by
            rw [bellSeries_mul hp]; dsimp only [u]; ring
    _ = ((1 - PowerSeries.X) ^ 2 * bellSeries p (σ 0 : ArithmeticFunction ℤ)) *
          (1 - PowerSeries.X ^ 2) := by
            rw [one_sub_X_mul_bellSeries_unitaryDivisorCount hp,
              one_sub_X_sq_mul_bellSeries_dilateSq_zeta hp, hsig]; ring
    _ = u * bellSeries p (σ 0 : ArithmeticFunction ℤ) := by dsimp only [u]; ring

/-- Möbius-inverted unitary divisor-count: $\tau^* = \sigma_0 * \mu_{\square}$. -/
theorem coe_unitaryDivisorCount_eq_sigma_zero_mul_dilateSq_moebius :
    (unitaryDivisorCount : ArithmeticFunction ℤ) =
      (σ 0 : ArithmeticFunction ℤ) * dilateSq μ :=
  coe_mul_moebius unitaryDivisorCount_mul_dilateSq_zeta

/-- **Ramanujan's Divisor-Product Convolution Identity (1916)**: for all $a, b \in \mathbb{N}$,
$(\sigma_a \cdot \sigma_b) * (\mathrm{pow}_{a+b})_{\square} =
\zeta * \mathrm{pow}_a * \mathrm{pow}_b * \mathrm{pow}_{a+b}$ in `ArithmeticFunction ℕ`. -/
theorem pmul_sigma_mul_dilateSq_pow (a b : ℕ) :
    pmul (σ a) (σ b) * (pow (a + b)).dilateSq = ζ * pow a * pow b * pow (a + b) := by
  apply natCoe_int_injective
  have hmult_lhs := (((isMultiplicative_sigma (k := a)).pmul
    (isMultiplicative_sigma (k := b))).mul
    (IsMultiplicative.dilateSq (isMultiplicative_pow (k := a + b)))).natCast (R := ℤ)
  have hmult_rhs := (((isMultiplicative_zeta.mul (isMultiplicative_pow (k := a))).mul
    (isMultiplicative_pow (k := b))).mul (isMultiplicative_pow (k := a + b))).natCast (R := ℤ)
  rw [hmult_lhs.eq_iff_bellSeries_eq hmult_rhs]; intro p hp
  let lin (r : ℤ) : PowerSeries ℤ := 1 - PowerSeries.C r * PowerSeries.X
  set pa : ℤ := ((p ^ a : ℕ) : ℤ); set pb : ℤ := ((p ^ b : ℕ) : ℤ)
  set pab : ℤ := ((p ^ (a + b) : ℕ) : ℤ)
  set F := bellSeries p ((pmul (σ a) (σ b) : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)
  have hpab : pab = pa * pb := by simp [pab, pa, pb, pow_add]
  have hlin : lin pab * F = bellSeries p (ζ : ArithmeticFunction ℤ) +
      PowerSeries.C pa * PowerSeries.X * bellSeries p (σ a : ArithmeticFunction ℤ) +
      PowerSeries.C pb * PowerSeries.X * bellSeries p (σ b : ArithmeticFunction ℤ) := by
    ext m; cases m with
    | zero => rw [coeff_zero_one_sub_C_mul_X_mul]; simp [F]
    | succ n =>
      rw [coeff_succ_one_sub_C_mul_X_mul, map_add, map_add,
        mul_assoc (PowerSeries.C pa), PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        mul_assoc (PowerSeries.C pb), PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      simp only [F, coeff_bellSeries, natCoe_apply, pmul_apply,
        zeta_apply_ne (pow_ne_zero (n + 1) hp.ne_zero), sigma_prime_pow_succ hp n,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [hpab]; dsimp only [pa, pb]; ring
  have hram : (1 - PowerSeries.X) * lin pa * lin pb * lin pab * F =
      1 - PowerSeries.C pab * PowerSeries.X ^ 2 := by
    calc (1 - PowerSeries.X) * lin pa * lin pb * lin pab * F
        = lin pa * lin pb * ((1 - PowerSeries.X) * bellSeries p (ζ : ArithmeticFunction ℤ)) +
          PowerSeries.C pa * PowerSeries.X * lin pb *
            ((1 - PowerSeries.X) * lin pa * bellSeries p (σ a : ArithmeticFunction ℤ)) +
          PowerSeries.C pb * PowerSeries.X * lin pa *
            ((1 - PowerSeries.X) * lin pb * bellSeries p (σ b : ArithmeticFunction ℤ)) := by
            rw [mul_assoc _ (lin pab) F, hlin]; dsimp only [lin]; ring
      _ = 1 - PowerSeries.C pab * PowerSeries.X ^ 2 := by
            rw [one_sub_X_mul_bellSeries_zeta hp, mul_bellSeries_sigma a hp,
              mul_bellSeries_sigma b hp, hpab, map_mul PowerSeries.C pa pb]; dsimp only [lin]; ring
  set u : PowerSeries ℤ :=
    (1 - PowerSeries.X) * lin pa * lin pb * lin pab * (1 - PowerSeries.C pab * PowerSeries.X ^ 2)
  refine eq_of_mul_eq_of_constantCoeff_eq_one (u := u) (by simp [u, lin]) ?_
  have hZ := one_sub_X_mul_bellSeries_zeta (R := ℤ) hp
  have hpow_local : ∀ c : ℕ, lin ((p ^ c : ℕ) : ℤ) * bellSeries p (pow c : ArithmeticFunction ℤ) =
      1 := fun c ↦ by
    simpa [lin, hp.ne_zero] using
      ((isCompletelyMultiplicative_pow c).natCast (R := ℤ)).one_sub_C_mul_X_mul_bellSeries p
  have hsq := one_sub_C_mul_X_sq_mul_bellSeries_dilateSq _ pab hp (hpow_local (a + b))
  calc u * bellSeries p ((pmul (σ a) (σ b) * (pow (a + b)).dilateSq : ArithmeticFunction ℕ) :
          ArithmeticFunction ℤ)
      = ((1 - PowerSeries.X) * lin pa * lin pb * lin pab * F) *
        ((1 - PowerSeries.C pab * PowerSeries.X ^ 2) *
          bellSeries p (pow (a + b) : ArithmeticFunction ℤ).dilateSq) := by
          rw [natCoe_mul, dilateSq_natCoe (R := ℤ) (pow (a + b)), bellSeries_mul hp]
          dsimp only [u, F]; ring
    _ = ((1 - PowerSeries.X) * bellSeries p (ζ : ArithmeticFunction ℤ)) *
          (lin pa * bellSeries p (pow a : ArithmeticFunction ℤ)) *
          (lin pb * bellSeries p (pow b : ArithmeticFunction ℤ)) *
          (lin pab * bellSeries p (pow (a + b) : ArithmeticFunction ℤ)) *
          (1 - PowerSeries.C pab * PowerSeries.X ^ 2) := by
          rw [hram, hsq, hZ, hpow_local a, hpow_local b, hpow_local (a + b)]; ring
    _ = u * bellSeries p ((ζ * pow a * pow b * pow (a + b) : ArithmeticFunction ℕ) :
          ArithmeticFunction ℤ) := by
          rw [natCoe_mul, natCoe_mul, natCoe_mul, bellSeries_mul hp, bellSeries_mul hp,
            bellSeries_mul hp]; dsimp only [u]; ring

/-- Specialization of Ramanujan's divisor-product identity at $a = b = 0$:
$(\sigma_0 \cdot \sigma_0) * \zeta_{\square} = \zeta^4$ in `ArithmeticFunction ℕ`. -/
theorem pmul_sigma_zero_self_mul_dilateSq_zeta : pmul (σ 0) (σ 0) * dilateSq ζ = ζ ^ 4 := by
  have h := pmul_sigma_mul_dilateSq_pow 0 0; rw [zero_add, pow_zero_eq_zeta] at h
  exact h.trans (by ring)

/-- Möbius-inverted form of Ramanujan's 1916 divisor-product identity in `ArithmeticFunction ℤ`. -/
theorem coe_pmul_sigma_eq (a b : ℕ) :
    ((pmul (σ a) (σ b) : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) =
      (ζ : ArithmeticFunction ℤ) * (pow a : ArithmeticFunction ℤ) *
        (pow b : ArithmeticFunction ℤ) * (pow (a + b) : ArithmeticFunction ℤ) *
        ((μ : ArithmeticFunction ℤ).pmul (pow (a + b) : ArithmeticFunction ℤ)).dilateSq := by
  have hinv : (pow (a + b) : ArithmeticFunction ℤ).dilateSq *
      ((μ : ArithmeticFunction ℤ).pmul (pow (a + b) : ArithmeticFunction ℤ)).dilateSq = 1 := by
    have hm : (pow (a + b) : ArithmeticFunction ℤ) *
        pmul μ (pow (a + b) : ArithmeticFunction ℤ) = 1 := by
      simpa [zeta_pmul] using zeta_pmul_mul_moebius_pmul
        ((isCompletelyMultiplicative_pow (a + b)).natCast (R := ℤ))
    rw [← dilateSq_mul, hm, dilateSq_one]
  rw [← mul_one ((pmul (σ a) (σ b) : ArithmeticFunction ℕ) : ArithmeticFunction ℤ), ← hinv,
    ← mul_assoc, ← dilateSq_natCoe (R := ℤ) (pow (a + b)),
    ← natCoe_mul (f := pmul (σ a) (σ b)) (g := (pow (a + b)).dilateSq),
    pmul_sigma_mul_dilateSq_pow, natCoe_mul, natCoe_mul, natCoe_mul]
end ClassicalIdentities

end PaperLib.ArithmeticFunction
