module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.HahnSeries.Map

import Mathlib.RingTheory.Noetherian.Nilpotent
import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# Units of Formal Laurent Series, Birkhoff Factorization, and Logarithmic Derivatives
Over an integral domain `R`, `f : R⸨X⸩` is invertible iff its leading coefficient is a unit
(`HahnSeries.isUnit_iff`). Over a general commutative ring `R`, nilpotents allow poles with
non-unit coefficients (`1 + ε X⁻¹` over `DualNumber ℤ`) and nontrivial idempotents allow units
without any unit coefficient (`(1, 0) X + (0, 1) X⁻¹` over `ℤ × ℤ`). We establish the clopen
minimal-exponent partition on `PrimeSpectrum R`, the sharp connected-spectrum unit theorem and
winding-number homomorphism, the subgroups `U₁⁺(R)` and `U₁⁻(R)`, the logarithmic derivative
`dlog`, the unconditional four-factor Birkhoff group isomorphism over connected bases, its reduced
three-factor collapse, and `[X⁻¹] dlog u = (windingNumber u : R)` in all characteristics.

## Main declarations
* `LaurentSeries.singleUnit`, `LaurentSeries.constUnit`: monomial and constant units in `R⸨X⸩ˣ`.
* `LaurentSeries.isNilpotent_of_forall_nonneg_coeff_eq_zero`,
  `LaurentSeries.isUnit_of_isUnit_coeff_of_forall_lt_isNilpotent`: nilpotency of polar nilpotent
  series and sufficiency of the unit-plus-nilpotent-tail criterion over arbitrary commutative rings.
* `LaurentSeries.primeOrder`, `LaurentSeries.isClopen_primeOrder_eq`: minimal-exponent profile on
  `PrimeSpectrum R` and clopenness of its fibers.
* `LaurentSeries.isUnit_iff_exists_isUnit_coeff_forall_lt_isNilpotent`,
  `LaurentSeries.existsUnique_isUnit_coeff_forall_lt_isNilpotent`, `LaurentSeries.windingNumber`,
  `LaurentSeries.windingNumberHom`: sharp connected-spectrum unit criterion and winding number.
* `LaurentSeries.posPrincipalUnits`, `LaurentSeries.negNilpotentUnits`,
  `LaurentSeries.mkPosPrincipalUnit`, `LaurentSeries.mkNegNilpotentUnit`: principal subgroups
  `U₁⁺(R)` and `U₁⁻(R)` of `R⸨X⸩ˣ`.
* `LaurentSeries.dlog`, `LaurentSeries.dlogAddHom`, `LaurentSeries.coeff_neg_one_dlog`: logarithmic
  derivative `(D u) u⁻¹` and its characteristic-free residue formula.
* `LaurentSeries.birkhoffDecompMulEquiv`, `LaurentSeries.birkhoffNeg`,
  `LaurentSeries.birkhoffConst`, `LaurentSeries.birkhoffPos`,
  `LaurentSeries.reducedBirkhoffMulEquiv`: four-factor and reduced three-factor Birkhoff group
  isomorphisms.
-/

public section

open HahnSeries
open scoped LaurentSeries PowerSeries

namespace LaurentSeries

/-- Any Laurent series whose coefficients vanish at all exponents `m ≥ a` equals the finite sum of
its monomials over `Finset.Ico p.order a`. -/
theorem eq_sum_Ico_of_forall_ge_coeff_eq_zero {R : Type*} [AddCommMonoid R] {p : R⸨X⸩} {a : ℤ}
    (hge : ∀ m ≥ a, p.coeff m = 0) :
    p = ∑ m ∈ Finset.Ico p.order a, single m (p.coeff m) := by
  ext k; rw [coeff_sum]
  by_cases hk : k ∈ Finset.Ico p.order a
  · rw [Finset.sum_eq_single k (fun m _ hm ↦ coeff_single_of_ne hm.symm)
      (fun h ↦ (h hk).elim), coeff_single_same]
  · rw [Finset.sum_eq_zero fun m hm ↦ coeff_single_of_ne fun hmk ↦ hk (by rwa [hmk])]
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
    exact hk.elim coeff_eq_zero_of_lt_order (hge k)

section BasicUnits
variable (R : Type*) [Semiring R]
/-- The Laurent monomial `Xⁿ = single n 1` bundled as a unit of `R⸨X⸩` with inverse `X⁻ⁿ`. -/
noncomputable def singleUnit (n : ℤ) : R⸨X⸩ˣ where
  val := single n 1
  inv := single (-n) 1
  val_inv := by rw [single_mul_single, add_neg_cancel, one_mul, single_zero_one]
  inv_val := by rw [single_mul_single, neg_add_cancel, one_mul, single_zero_one]

/-- The underlying Laurent series of `singleUnit R n` is `single n 1`. -/
@[simp, grind =] theorem val_singleUnit (n : ℤ) : ((singleUnit R n : R⸨X⸩ˣ) : R⸨X⸩) = single n 1 :=
  by rfl

/-- The inverse of the monomial unit `X^n` is `X^{-n}`. -/
@[simp, grind =] theorem inv_singleUnit (n : ℤ) : (singleUnit R n)⁻¹ = singleUnit R (-n) := by
  apply Units.ext; rfl

/-- The degree-`0` monomial unit `singleUnit R 0` is `1`. -/
@[simp, grind =] theorem singleUnit_zero : singleUnit R 0 = 1 := by ext; simp

/-- Addition of exponents corresponds to multiplication of monomial units. -/
theorem singleUnit_add (m n : ℤ) : singleUnit R (m + n) = singleUnit R m * singleUnit R n := by
  ext; simp [single_mul_single]

/-- Natural-number powers of `singleUnit R m` scale the exponent by `k`. -/
@[simp, grind =] theorem singleUnit_pow (m : ℤ) (k : ℕ) :
    singleUnit R m ^ k = singleUnit R (k * m) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← singleUnit_add]; congr 1; push_cast; ring

/-- Integer powers of `singleUnit R m` scale the exponent by `k`. -/
@[simp, grind =] theorem singleUnit_zpow (m k : ℤ) : singleUnit R m ^ k = singleUnit R (k * m) := by
  cases k with
  | ofNat k => simp
  | negSucc k =>
    rw [zpow_negSucc, singleUnit_pow, inv_singleUnit, Int.negSucc_eq]; congr 1; push_cast; ring

/-- Over a nontrivial semiring, `singleUnit R : ℤ → R⸨X⸩ˣ` is injective. -/
theorem singleUnit_injective [Nontrivial R] : Function.Injective (singleUnit R) := fun m n h ↦ by
  by_contra hmn
  have h1 := congrArg (fun u : R⸨X⸩ˣ ↦ (u : R⸨X⸩).coeff m) h
  simp [coeff_single_of_ne hmn] at h1
variable {R}
/-- Constant embedding `Rˣ →* R⸨X⸩ˣ` induced by `HahnSeries.C : R →+* R⸨X⸩`. -/
noncomputable def constUnit : Rˣ →* R⸨X⸩ˣ :=
  Units.map (HahnSeries.C : R →+* R⸨X⸩).toMonoidHom

/-- Definitional unfolding of `constUnit c` via `Units.map HahnSeries.C`. -/
theorem constUnit_def (c : Rˣ) :
    constUnit c = Units.map (HahnSeries.C : R →+* R⸨X⸩).toMonoidHom c := by rfl

/-- The underlying Laurent series of `constUnit c` is `single 0 c`. -/
@[simp, grind =] theorem val_constUnit (c : Rˣ) :
    ((constUnit c : R⸨X⸩ˣ) : R⸨X⸩) = single 0 (c : R) := by rfl

variable (R) in
/-- The constant unit homomorphism `constUnit : Rˣ →* R⸨X⸩ˣ` is injective. -/
theorem constUnit_injective : Function.Injective (constUnit (R := R)) := fun _ _ h ↦ by
  ext; simpa using congrArg (fun u : R⸨X⸩ˣ ↦ (u : R⸨X⸩).coeff 0) h
end BasicUnits

/-- Over a commutative semiring, `constUnit` agrees with `Units.map (algebraMap R R⸨X⸩)`. -/
theorem constUnit_eq_map_algebraMap {R : Type*} [CommSemiring R] (c : Rˣ) :
    constUnit c = Units.map (algebraMap R R⸨X⸩).toMonoidHom c := by
  ext n; simp [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]

section Sufficiency
variable {R : Type*} [CommRing R]
private noncomputable def posTrunc (f : R⸨X⸩) : R⟦X⟧ := PowerSeries.mk fun k ↦ f.coeff k

private theorem constantCoeff_posTrunc (f : R⸨X⸩) :
    PowerSeries.constantCoeff (posTrunc f) = f.coeff 0 := by simp [posTrunc]

private theorem coeff_sub_posTrunc_of_nonneg (f : R⸨X⸩) {m : ℤ} (hm : 0 ≤ m) :
    (f - (posTrunc f : R⸨X⸩)).coeff m = 0 := by
  simp [posTrunc, PowerSeries.coeff_coe, show ¬m < 0 by omega, Int.natAbs_of_nonneg hm]

private theorem coeff_sub_posTrunc_of_neg (f : R⸨X⸩) {m : ℤ} (hm : m < 0) :
    (f - (posTrunc f : R⸨X⸩)).coeff m = f.coeff m := by simp [posTrunc, PowerSeries.coeff_coe, hm]

/-- A Laurent series whose coefficients vanish at nonnegative exponents and are nilpotent at
negative exponents is nilpotent in `R⸨X⸩`. -/
theorem isNilpotent_of_forall_nonneg_coeff_eq_zero {p : R⸨X⸩}
    (hnonneg : ∀ m ≥ 0, p.coeff m = 0) (hnil : ∀ m < 0, IsNilpotent (p.coeff m)) :
    IsNilpotent p := by
  rw [eq_sum_Ico_of_forall_ge_coeff_eq_zero hnonneg]
  refine Commute.isNilpotent_sum (fun m hm ↦ ?_) (fun _ _ _ _ ↦ Commute.all _ _)
  obtain ⟨k, hk⟩ := hnil m (Finset.mem_Ico.mp hm).2
  exact ⟨k, by rw [single_pow, hk, single_eq_zero]⟩

/-- Over any commutative ring `R`, if `f : R⸨X⸩` has a unit coefficient at exponent `n` and
nilpotent coefficients strictly below `n`, then `f` is a unit in `R⸨X⸩`. -/
theorem isUnit_of_isUnit_coeff_of_forall_lt_isNilpotent {f : R⸨X⸩} {n : ℤ}
    (hu : IsUnit (f.coeff n)) (hnil : ∀ m < n, IsNilpotent (f.coeff m)) : IsUnit f := by
  set g : R⸨X⸩ := single (-n) 1 * f
  rw [show f = (singleUnit R n : R⸨X⸩) * g by simp [g, ← mul_assoc, single_mul_single]]
  refine (singleUnit R n).isUnit.mul ?_
  have hgPos : IsUnit (posTrunc g) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_posTrunc]
    simpa [g, coeff_single_mul] using hu
  have hgNeg : IsNilpotent (g - (posTrunc g : R⸨X⸩)) :=
    isNilpotent_of_forall_nonneg_coeff_eq_zero (fun _ hm ↦ coeff_sub_posTrunc_of_nonneg g hm)
      fun m hm ↦ by
        rw [coeff_sub_posTrunc_of_neg g hm]
        simpa [g, coeff_single_mul] using hnil (m + n) (by omega)
  rw [show g = (posTrunc g : R⸨X⸩) + (g - (posTrunc g : R⸨X⸩)) by abel]
  exact hgNeg.isUnit_add_left_of_commute (hgPos.map (HahnSeries.ofPowerSeries ℤ R))
    (Commute.all _ _)
end Sufficiency

section PrimeOrder
variable {R : Type*} [CommRing R]
private instance instIsDomainQuotientPrime (p : PrimeSpectrum R) : IsDomain (R ⧸ p.asIdeal) :=
  let _ := p.isPrime; Ideal.Quotient.isDomain p.asIdeal

/-- Minimal exponent of `u : R⸨X⸩ˣ` modulo `p : PrimeSpectrum R` in `(R ⧸ p.asIdeal)⸨X⸩`. -/
noncomputable def primeOrder (u : R⸨X⸩ˣ) (p : PrimeSpectrum R) : ℤ :=
  (HahnSeries.mapRingHom (Ideal.Quotient.mk p.asIdeal) (u : R⸨X⸩)).order

/-- Definitional unfolding of `primeOrder u p` as the Hahn-series order modulo `p.asIdeal`. -/
theorem primeOrder_def (u : R⸨X⸩ˣ) (p : PrimeSpectrum R) :
    primeOrder u p = (HahnSeries.mapRingHom (Ideal.Quotient.mk p.asIdeal) (u : R⸨X⸩)).order := by
  rfl

private theorem mapRingHom_quotient_isUnit (u : R⸨X⸩ˣ) (p : PrimeSpectrum R) :
    IsUnit (HahnSeries.mapRingHom (Ideal.Quotient.mk p.asIdeal) (u : R⸨X⸩)) :=
  u.isUnit.map (HahnSeries.mapRingHom (Ideal.Quotient.mk p.asIdeal))

private theorem mapRingHom_quotient_ne_zero (u : R⸨X⸩ˣ) (p : PrimeSpectrum R) :
    HahnSeries.mapRingHom (Ideal.Quotient.mk p.asIdeal) (u : R⸨X⸩) ≠ 0 :=
  (mapRingHom_quotient_isUnit u p).ne_zero

/-- Modulo `p.asIdeal`, the coefficient of `u` at `primeOrder u p` is a unit of `R ⧸ p.asIdeal`. -/
theorem isUnit_quotient_mk_coeff_primeOrder (u : R⸨X⸩ˣ) (p : PrimeSpectrum R) :
    IsUnit (Ideal.Quotient.mk p.asIdeal ((u : R⸨X⸩).coeff (primeOrder u p))) := by
  have hu := HahnSeries.isUnit_iff.mp (mapRingHom_quotient_isUnit u p)
  rwa [HahnSeries.leadingCoeff_eq, HahnSeries.coeff_mapRingHom] at hu

/-- The coefficient of `u` at `primeOrder u p` does not belong to `p.asIdeal`. -/
theorem coeff_primeOrder_notMem (u : R⸨X⸩ˣ) (p : PrimeSpectrum R) :
    (u : R⸨X⸩).coeff (primeOrder u p) ∉ p.asIdeal :=
  Ideal.Quotient.eq_zero_iff_mem.not.mp (isUnit_quotient_mk_coeff_primeOrder u p).ne_zero

/-- Every coefficient of `u` strictly below `primeOrder u p` lies in `p.asIdeal`. -/
theorem coeff_mem_of_lt_primeOrder (u : R⸨X⸩ˣ) (p : PrimeSpectrum R) {m : ℤ}
    (hm : m < primeOrder u p) : (u : R⸨X⸩).coeff m ∈ p.asIdeal := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← HahnSeries.coeff_mapRingHom]
  exact HahnSeries.coeff_eq_zero_of_lt_order hm

/-- Pointwise characterization of `primeOrder u p = n` modulo `p.asIdeal`. -/
theorem primeOrder_eq_iff (u : R⸨X⸩ˣ) (p : PrimeSpectrum R) (n : ℤ) :
    primeOrder u p = n ↔
      (u : R⸨X⸩).coeff n ∉ p.asIdeal ∧ ∀ m < n, (u : R⸨X⸩).coeff m ∈ p.asIdeal := by
  refine ⟨fun h ↦ h ▸ ⟨coeff_primeOrder_notMem u p, fun _ hm ↦ coeff_mem_of_lt_primeOrder u p hm⟩,
    fun ⟨hn, hlt⟩ ↦ by_contra fun hne ↦ ?_⟩
  exact (lt_or_gt_of_ne hne).elim (fun h ↦ coeff_primeOrder_notMem u p (hlt _ h))
    (fun h ↦ hn (coeff_mem_of_lt_primeOrder u p h))

/-- Unique minimal-exponent characterization of a Laurent unit modulo any prime ideal `p`. -/
theorem existsUnique_isUnit_quotient_coeff_forall_lt_mem (u : R⸨X⸩ˣ) (p : PrimeSpectrum R) :
    ∃! n : ℤ, IsUnit (Ideal.Quotient.mk p.asIdeal ((u : R⸨X⸩).coeff n)) ∧
      ∀ m < n, (u : R⸨X⸩).coeff m ∈ p.asIdeal :=
  ⟨primeOrder u p,
    ⟨isUnit_quotient_mk_coeff_primeOrder u p, fun _ hm ↦ coeff_mem_of_lt_primeOrder u p hm⟩,
    fun n ⟨hu, hlt⟩ ↦
      ((primeOrder_eq_iff u p n).mpr ⟨Ideal.Quotient.eq_zero_iff_mem.not.mp hu.ne_zero, hlt⟩).symm⟩

/-- The prime order of `1 : R⸨X⸩ˣ` at every prime `p` is `0`. -/
@[simp, grind =] theorem primeOrder_one (p : PrimeSpectrum R) : primeOrder (1 : R⸨X⸩ˣ) p = 0 := by
  simp [primeOrder]

/-- Prime order converts multiplication of Laurent units into addition in `ℤ`. -/
@[simp, grind =] theorem primeOrder_mul (u v : R⸨X⸩ˣ) (p : PrimeSpectrum R) :
    primeOrder (u * v) p = primeOrder u p + primeOrder v p := by
  rw [primeOrder_def, Units.val_mul, map_mul,
    HahnSeries.order_mul (mapRingHom_quotient_ne_zero u p) (mapRingHom_quotient_ne_zero v p)]; rfl

/-- Prime order negates under inversion in `R⸨X⸩ˣ`. -/
@[simp, grind =] theorem primeOrder_inv (u : R⸨X⸩ˣ) (p : PrimeSpectrum R) :
    primeOrder u⁻¹ p = -primeOrder u p := by
  have h := primeOrder_mul u u⁻¹ p; rw [mul_inv_cancel, primeOrder_one] at h; omega

/-- Prime order of a natural-number power scales by the exponent. -/
@[simp, grind =] theorem primeOrder_pow (u : R⸨X⸩ˣ) (k : ℕ) (p : PrimeSpectrum R) :
    primeOrder (u ^ k) p = k * primeOrder u p := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, primeOrder_mul, ih]; push_cast; ring

/-- Prime order of an integer power scales by the exponent. -/
@[simp, grind =] theorem primeOrder_zpow (u : R⸨X⸩ˣ) (k : ℤ) (p : PrimeSpectrum R) :
    primeOrder (u ^ k) p = k * primeOrder u p := by
  cases k with
  | ofNat k => simp
  | negSucc k => rw [zpow_negSucc, primeOrder_inv, primeOrder_pow, Int.negSucc_eq]; push_cast; ring

/-- The prime order of the monomial unit `X^n` at every prime `p` is `n`. -/
@[simp, grind =] theorem primeOrder_singleUnit (n : ℤ) (p : PrimeSpectrum R) :
    primeOrder (singleUnit R n) p = n :=
  (primeOrder_eq_iff (singleUnit R n) p n).mpr
    ⟨by simp [p.isPrime.one_notMem], fun _ hm ↦ by simp [coeff_single_of_ne hm.ne]⟩

/-- The prime order of a constant unit `c : Rˣ` at every prime `p` is `0`. -/
@[simp, grind =] theorem primeOrder_constUnit (c : Rˣ) (p : PrimeSpectrum R) :
    primeOrder (constUnit c) p = 0 :=
  (primeOrder_eq_iff (constUnit c) p 0).mpr
    ⟨by rw [val_constUnit, coeff_single_same, ← Ideal.Quotient.eq_zero_iff_mem]
        exact (c.isUnit.map (Ideal.Quotient.mk p.asIdeal)).ne_zero,
      fun _ hm ↦ by simp [coeff_single_of_ne hm.ne]⟩

private theorem isOpen_primeOrder_le (u : R⸨X⸩ˣ) (n : ℤ) :
    IsOpen {p : PrimeSpectrum R | primeOrder u p ≤ n} := by
  have heq : {p : PrimeSpectrum R | primeOrder u p ≤ n} =
      ⋃ m ∈ Finset.Icc (u : R⸨X⸩).order n,
        (PrimeSpectrum.basicOpen ((u : R⸨X⸩).coeff m) : Set (PrimeSpectrum R)) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen,
      Finset.mem_Icc]
    exact ⟨fun h ↦ ⟨primeOrder u p, ⟨HahnSeries.order_le_of_coeff_ne_zero fun h0 ↦
        coeff_primeOrder_notMem u p (h0 ▸ p.asIdeal.zero_mem), h⟩, coeff_primeOrder_notMem u p⟩,
      fun ⟨m, ⟨_, hmn⟩, hm⟩ ↦ le_of_not_gt fun hlt ↦
        hm (coeff_mem_of_lt_primeOrder u p (hmn.trans_lt hlt))⟩
  exact heq ▸ isOpen_biUnion fun _ _ ↦ PrimeSpectrum.isOpen_basicOpen

private theorem isOpen_primeOrder_eq (u : R⸨X⸩ˣ) (n : ℤ) :
    IsOpen {p : PrimeSpectrum R | primeOrder u p = n} := by
  have hge : IsOpen {p : PrimeSpectrum R | n ≤ primeOrder u p} := by
    convert isOpen_primeOrder_le u⁻¹ (-n) using 1
    ext p; simp only [Set.mem_ofPred_eq, primeOrder_inv]; omega
  convert (isOpen_primeOrder_le u n).inter hge using 1
  ext p; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]; omega

/-- Every level set `{p : PrimeSpectrum R | primeOrder u p = n}` is clopen in `PrimeSpectrum R`. -/
theorem isClopen_primeOrder_eq (u : R⸨X⸩ˣ) (n : ℤ) :
    IsClopen {p : PrimeSpectrum R | primeOrder u p = n} := by
  refine isClopen_of_disjoint_cover_open
    (b := ⋃ m : {m : ℤ // m ≠ n}, {p : PrimeSpectrum R | primeOrder u p = m.val}) ?_
    (isOpen_primeOrder_eq u n) (isOpen_iUnion fun m ↦ isOpen_primeOrder_eq u m.val) ?_
  · exact fun p _ ↦ (eq_or_ne (primeOrder u p) n).imp id fun h ↦ Set.mem_iUnion.mpr ⟨⟨_, h⟩, rfl⟩
  · rw [Set.disjoint_left]
    exact fun _ hn hp ↦ let ⟨m, hm⟩ := Set.mem_iUnion.mp hp; m.property (hm.symm.trans hn)

/-- The clopen loci `{p | primeOrder u p = n}` are pairwise disjoint as `n` ranges over `ℤ`. -/
theorem pairwise_disjoint_primeOrder_eq (u : R⸨X⸩ˣ) :
    Pairwise fun m n : ℤ ↦
      Disjoint {p : PrimeSpectrum R | primeOrder u p = m}
        {p : PrimeSpectrum R | primeOrder u p = n} :=
  fun _ _ hmn ↦ Set.disjoint_left.mpr fun _ hm hn ↦ hmn (hm.symm.trans hn)

/-- The clopen loci `{p | primeOrder u p = n}` cover `PrimeSpectrum R`. -/
theorem iUnion_primeOrder_eq (u : R⸨X⸩ˣ) :
    (⋃ n : ℤ, {p : PrimeSpectrum R | primeOrder u p = n}) = Set.univ := by ext; simp
end PrimeOrder

section PreconnectedSpectrum
variable {R : Type*} [CommRing R] [PreconnectedSpace (PrimeSpectrum R)]
/-- Over a ring with preconnected spectrum, `primeOrder u` is constant on `PrimeSpectrum R`. -/
theorem primeOrder_eq_primeOrder (u : R⸨X⸩ˣ) (p q : PrimeSpectrum R) :
    primeOrder u p = primeOrder u q := by
  have huniv := (isClopen_primeOrder_eq u (primeOrder u p)).eq_univ ⟨p, rfl⟩
  have hq : q ∈ {r : PrimeSpectrum R | primeOrder u r = primeOrder u p} := huniv ▸ Set.mem_univ q
  exact hq.symm

private theorem isUnit_and_forall_lt_isNilpotent_primeOrder (u : R⸨X⸩ˣ) (p : PrimeSpectrum R) :
    IsUnit ((u : R⸨X⸩).coeff (primeOrder u p)) ∧
      ∀ m < primeOrder u p, IsNilpotent ((u : R⸨X⸩).coeff m) := by
  refine ⟨?_, fun m hm ↦ nilpotent_iff_mem_prime.mpr fun I hI ↦
    coeff_mem_of_lt_primeOrder u ⟨I, hI⟩ (primeOrder_eq_primeOrder u p ⟨I, hI⟩ ▸ hm)⟩
  rw [← Ideal.span_singleton_eq_top, ← PrimeSpectrum.zeroLocus_empty_iff_eq_top,
    PrimeSpectrum.zeroLocus_span]
  exact Set.eq_empty_iff_forall_notMem.mpr fun q hq ↦
    coeff_primeOrder_notMem u q (primeOrder_eq_primeOrder u p q ▸ hq (Set.mem_singleton _))

/-- **Preconnected-Spectrum Laurent Unit Theorem**: when `PrimeSpectrum R` is preconnected, `f` is
a unit in `R⸨X⸩` iff some `f.coeff n` is a unit and `f.coeff m` is nilpotent for every `m < n`. -/
theorem isUnit_iff_exists_isUnit_coeff_forall_lt_isNilpotent {f : R⸨X⸩} :
    IsUnit f ↔ ∃ n : ℤ, IsUnit (f.coeff n) ∧ ∀ m < n, IsNilpotent (f.coeff m) := by
  refine ⟨fun hf ↦ ?_,
    fun ⟨_, hu, hnil⟩ ↦ isUnit_of_isUnit_coeff_of_forall_lt_isNilpotent hu hnil⟩
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨0, isUnit_of_subsingleton _, fun _ _ ↦ ⟨1, Subsingleton.elim _ _⟩⟩
  · obtain ⟨p⟩ := (PrimeSpectrum.nonempty_iff_nontrivial (R := R)).mpr inferInstance
    exact ⟨primeOrder hf.unit p, isUnit_and_forall_lt_isNilpotent_primeOrder hf.unit p⟩
end PreconnectedSpectrum

/-- Over any nontrivial commutative ring, at most one exponent `n : ℤ` of `f : R⸨X⸩` can have a
unit coefficient while all lower coefficients are nilpotent. -/
theorem eq_of_isUnit_coeff_of_forall_lt_isNilpotent {R : Type*} [CommRing R] [Nontrivial R]
    {f : R⸨X⸩} {n₁ n₂ : ℤ} (hu₁ : IsUnit (f.coeff n₁)) (hnil₁ : ∀ m < n₁, IsNilpotent (f.coeff m))
    (hu₂ : IsUnit (f.coeff n₂)) (hnil₂ : ∀ m < n₂, IsNilpotent (f.coeff m)) : n₁ = n₂ := by
  rcases lt_trichotomy n₁ n₂ with h | rfl | h
  · exact (hu₁.not_isNilpotent (hnil₂ n₁ h)).elim
  · rfl
  · exact (hu₂.not_isNilpotent (hnil₁ n₂ h)).elim

section ConnectedSpectrum
variable {R : Type*} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
/-- Over a commutative ring with connected prime spectrum, every Laurent unit `u : R⸨X⸩ˣ` admits a
unique exponent `n : ℤ` with unit coefficient and nilpotent lower tail. -/
theorem existsUnique_isUnit_coeff_forall_lt_isNilpotent (u : R⸨X⸩ˣ) :
    ∃! n : ℤ, IsUnit ((u : R⸨X⸩).coeff n) ∧ ∀ m < n, IsNilpotent ((u : R⸨X⸩).coeff m) := by
  have _ : Nontrivial R := (PrimeSpectrum.nonempty_iff_nontrivial (R := R)).mp inferInstance
  obtain ⟨n, hu, hnil⟩ := isUnit_iff_exists_isUnit_coeff_forall_lt_isNilpotent.mp u.isUnit
  exact ⟨n, ⟨hu, hnil⟩, fun _ ⟨hum, hnilm⟩ ↦
    eq_of_isUnit_coeff_of_forall_lt_isNilpotent hum hnilm hu hnil⟩

/-- Winding number `ν(u) ∈ ℤ` of `u : R⸨X⸩ˣ` over a commutative ring with connected spectrum. -/
noncomputable def windingNumber (u : R⸨X⸩ˣ) : ℤ := primeOrder u (Classical.choice inferInstance)

/-- Definitional unfolding of `windingNumber u` via `primeOrder`. -/
theorem windingNumber_def (u : R⸨X⸩ˣ) :
    windingNumber u = primeOrder u (Classical.choice inferInstance) := by rfl

/-- Over a ring with connected spectrum, `primeOrder u p` equals `windingNumber u` at every `p`. -/
@[simp, grind =] theorem primeOrder_eq_windingNumber (u : R⸨X⸩ˣ) (p : PrimeSpectrum R) :
    primeOrder u p = windingNumber u :=
  primeOrder_eq_primeOrder u p (Classical.choice inferInstance)

/-- The coefficient of `u` at `windingNumber u` is a unit of `R`. -/
theorem isUnit_coeff_windingNumber (u : R⸨X⸩ˣ) : IsUnit ((u : R⸨X⸩).coeff (windingNumber u)) :=
  (isUnit_and_forall_lt_isNilpotent_primeOrder u (Classical.choice inferInstance)).1

/-- Every coefficient of `u` strictly below `windingNumber u` is nilpotent in `R`. -/
theorem isNilpotent_coeff_of_lt_windingNumber (u : R⸨X⸩ˣ) {m : ℤ} (hm : m < windingNumber u) :
    IsNilpotent ((u : R⸨X⸩).coeff m) :=
  (isUnit_and_forall_lt_isNilpotent_primeOrder u (Classical.choice inferInstance)).2 m hm

/-- Characterization of `windingNumber u = n` by invertibility at `n` and nilpotency below `n`. -/
theorem windingNumber_eq_iff (u : R⸨X⸩ˣ) (n : ℤ) :
    windingNumber u = n ↔
      IsUnit ((u : R⸨X⸩).coeff n) ∧ ∀ m < n, IsNilpotent ((u : R⸨X⸩).coeff m) := by
  have _ : Nontrivial R := (PrimeSpectrum.nonempty_iff_nontrivial (R := R)).mp inferInstance
  refine ⟨fun h ↦ h ▸ ⟨isUnit_coeff_windingNumber u,
    fun _ hm ↦ isNilpotent_coeff_of_lt_windingNumber u hm⟩, fun ⟨hu, hnil⟩ ↦ ?_⟩
  exact eq_of_isUnit_coeff_of_forall_lt_isNilpotent
    (isUnit_coeff_windingNumber u) (fun _ hm ↦ isNilpotent_coeff_of_lt_windingNumber u hm) hu hnil

/-- The winding number of `1 : R⸨X⸩ˣ` is `0`. -/
@[simp, grind =] theorem windingNumber_one : windingNumber (1 : R⸨X⸩ˣ) = 0 := primeOrder_one _

/-- Winding number converts multiplication of Laurent units into addition in `ℤ`. -/
@[simp, grind =] theorem windingNumber_mul (u v : R⸨X⸩ˣ) :
    windingNumber (u * v) = windingNumber u + windingNumber v := primeOrder_mul u v _

/-- Winding number negates under inversion in `R⸨X⸩ˣ`. -/
@[simp, grind =] theorem windingNumber_inv (u : R⸨X⸩ˣ) :
    windingNumber u⁻¹ = -windingNumber u := primeOrder_inv u _

/-- Winding number of a natural-number power scales by the exponent. -/
@[simp, grind =] theorem windingNumber_pow (u : R⸨X⸩ˣ) (k : ℕ) :
    windingNumber (u ^ k) = k * windingNumber u := primeOrder_pow u k _

/-- Winding number of an integer power scales by the exponent. -/
@[simp, grind =] theorem windingNumber_zpow (u : R⸨X⸩ˣ) (k : ℤ) :
    windingNumber (u ^ k) = k * windingNumber u := primeOrder_zpow u k _

/-- The winding number of the monomial unit `X^n` is `n`. -/
@[simp, grind =] theorem windingNumber_singleUnit (n : ℤ) :
    windingNumber (singleUnit R n) = n := primeOrder_singleUnit n _

/-- The winding number of a constant unit `c : Rˣ` is `0`. -/
@[simp, grind =] theorem windingNumber_constUnit (c : Rˣ) :
    windingNumber (constUnit c) = 0 := primeOrder_constUnit c _

/-- Every unit coerced from `R⟦X⟧ˣ` has winding number `0`. -/
@[simp, grind =] theorem windingNumber_ofPowerSeries_units (g : R⟦X⟧ˣ) :
    windingNumber (Units.map (HahnSeries.ofPowerSeries ℤ R : R⟦X⟧ →* R⸨X⸩) g) = 0 := by
  refine (windingNumber_eq_iff _ 0).mpr ⟨?_, fun m hm ↦ ?_⟩
  · have h0 : ((Units.map (HahnSeries.ofPowerSeries ℤ R : R⟦X⟧ →* R⸨X⸩) g : R⸨X⸩ˣ) : R⸨X⸩).coeff 0 =
        PowerSeries.constantCoeff (g : R⟦X⟧) := by simpa using coeff_coe_powerSeries (g : R⟦X⟧) 0
    exact h0 ▸ PowerSeries.isUnit_iff_constantCoeff.mp g.isUnit
  · simp [PowerSeries.coeff_coe, hm, IsNilpotent.zero]

/-- The winding number bundled as a group homomorphism `R⸨X⸩ˣ →* Multiplicative ℤ`. -/
noncomputable def windingNumberHom : R⸨X⸩ˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (windingNumber u)
  map_one' := by rw [windingNumber_one, ofAdd_zero]
  map_mul' u v := by rw [windingNumber_mul, ofAdd_add]

/-- Evaluating `windingNumberHom` at `u` returns `Multiplicative.ofAdd (windingNumber u)`. -/
@[simp, grind =] theorem windingNumberHom_apply (u : R⸨X⸩ˣ) :
    windingNumberHom u = Multiplicative.ofAdd (windingNumber u) := by rfl

variable (R) in
/-- Surjectivity of `windingNumber : R⸨X⸩ˣ → ℤ` via monomial units `singleUnit R n`. -/
theorem windingNumber_surjective : Function.Surjective (windingNumber (R := R)) :=
  fun n ↦ ⟨singleUnit R n, windingNumber_singleUnit n⟩

variable (R) in
/-- Surjectivity of the bundled homomorphism `windingNumberHom : R⸨X⸩ˣ →* Multiplicative ℤ`. -/
theorem windingNumberHom_surjective : Function.Surjective (windingNumberHom (R := R)) :=
  fun m ↦ ⟨singleUnit R (Multiplicative.toAdd m), by simp⟩
end ConnectedSpectrum

/-- Over a reduced commutative ring with connected prime spectrum, `windingNumber u` coincides with
the Hahn-series order `(u : R⸨X⸩).order`. -/
theorem windingNumber_eq_order_of_isReduced {R : Type*} [CommRing R] [IsReduced R]
    [ConnectedSpace (PrimeSpectrum R)] (u : R⸨X⸩ˣ) : windingNumber u = (u : R⸨X⸩).order := by
  have _ : Nontrivial R := (PrimeSpectrum.nonempty_iff_nontrivial (R := R)).mp inferInstance
  exact (le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (isUnit_coeff_windingNumber u).ne_zero)
    (le_of_not_gt fun hlt ↦ (HahnSeries.coeff_order_eq_zero.not.mpr u.isUnit.ne_zero)
      (isNilpotent_coeff_of_lt_windingNumber u hlt).eq_zero)).symm

/-- Over an integral domain `R`, `windingNumber u` equals `(u : R⸨X⸩).order`. -/
theorem windingNumber_eq_order {R : Type*} [CommRing R] [IsDomain R] (u : R⸨X⸩ˣ) :
    windingNumber u = (u : R⸨X⸩).order := windingNumber_eq_order_of_isReduced u

section SeparatingWitnesses
private theorem dualNumber_eps_ne_zero : (DualNumber.eps : DualNumber ℤ) ≠ 0 := fun h ↦ by
  simpa using congrArg TrivSqZeroExt.snd h

/-- Over `DualNumber ℤ`, the Laurent series `1 + ε X⁻¹` is a unit in `(DualNumber ℤ)⸨X⸩`. -/
theorem isUnit_one_add_single_neg_one_eps :
    IsUnit (1 + single (-1) (DualNumber.eps : DualNumber ℤ) : (DualNumber ℤ)⸨X⸩) := by
  refine isUnit_iff_exists_inv.mpr ⟨1 - single (-1) (DualNumber.eps : DualNumber ℤ), ?_⟩
  have hsq : (single (-1) (DualNumber.eps : DualNumber ℤ) : (DualNumber ℤ)⸨X⸩) *
      single (-1) DualNumber.eps = 0 := by
    rw [single_mul_single, DualNumber.eps_mul_eps, single_eq_zero]
  calc (1 + single (-1) (DualNumber.eps : DualNumber ℤ)) *
        (1 - single (-1) (DualNumber.eps : DualNumber ℤ))
      = 1 - single (-1) DualNumber.eps * single (-1) DualNumber.eps := by ring
    _ = 1 := by rw [hsq, sub_zero]

/-- The dual-number unit `1 + ε X⁻¹` has Hahn-series order `-1`. -/
theorem order_one_add_single_neg_one_eps :
    (1 + single (-1) (DualNumber.eps : DualNumber ℤ) : (DualNumber ℤ)⸨X⸩).order = -1 := by
  set f : (DualNumber ℤ)⸨X⸩ := 1 + single (-1) (DualNumber.eps : DualNumber ℤ)
  have hf_ne : f.coeff (-1) ≠ 0 := by simpa [f] using dualNumber_eps_ne_zero
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hf_ne) (le_of_not_gt fun hlt ↦ ?_)
  have hne : f ≠ 0 := fun h0 ↦ hf_ne (by simp [h0])
  exact HahnSeries.coeff_order_eq_zero.not.mpr hne
    (by simp [f, show f.order ≠ 0 by omega, coeff_single_of_ne (show f.order ≠ -1 by omega)])

/-- Leading coefficient of `1 + ε X⁻¹` in `(DualNumber ℤ)⸨X⸩` is not a unit in `DualNumber ℤ`. -/
theorem not_isUnit_leadingCoeff_one_add_single_neg_one_eps :
    ¬ IsUnit
      (1 + single (-1) (DualNumber.eps : DualNumber ℤ) : (DualNumber ℤ)⸨X⸩).leadingCoeff := by
  rw [HahnSeries.leadingCoeff_eq, order_one_add_single_neg_one_eps,
    show (1 + single (-1) (DualNumber.eps : DualNumber ℤ) : (DualNumber ℤ)⸨X⸩).coeff (-1) =
      DualNumber.eps by simp]
  have _ : Nontrivial (DualNumber ℤ) := ⟨⟨DualNumber.eps, 0, dualNumber_eps_ne_zero⟩⟩
  exact fun hu ↦ hu.not_isNilpotent ⟨2, DualNumber.eps_pow_two⟩

/-- Over `ℤ × ℤ`, `(1, 0) X + (0, 1) X⁻¹` is a unit in `(ℤ × ℤ)⸨X⸩`. -/
theorem isUnit_prod_int_witness :
    IsUnit (single 1 ((1, 0) : ℤ × ℤ) + single (-1) (0, 1) : (ℤ × ℤ)⸨X⸩) := by
  refine isUnit_iff_exists_inv.mpr ⟨single (-1) ((1, 0) : ℤ × ℤ) + single 1 (0, 1), ?_⟩
  rw [add_mul, mul_add, mul_add, single_mul_single, single_mul_single, single_mul_single,
    single_mul_single]
  ext n <;> (by_cases hn : n = 0 <;> simp [hn, Prod.mk_zero_zero])

/-- Every coefficient of `(1, 0) X + (0, 1) X⁻¹` in `(ℤ × ℤ)⸨X⸩` fails to be a unit in `ℤ × ℤ`. -/
theorem forall_not_isUnit_coeff_prod_int_witness (n : ℤ) :
    ¬ IsUnit ((single 1 ((1, 0) : ℤ × ℤ) + single (-1) (0, 1) : (ℤ × ℤ)⸨X⸩).coeff n) := by
  rcases eq_or_ne n 1 with rfl | hn1
  · simp [Prod.isUnit_iff]
  rcases eq_or_ne n (-1) with rfl | hnm1
  · simp [Prod.isUnit_iff]
  · simp [coeff_single_of_ne hn1, coeff_single_of_ne hnm1]
end SeparatingWitnesses

section BirkhoffSubgroups
variable {R : Type*} [CommRing R]
private theorem val_inv_eq_of_mul_eq_one {u : R⸨X⸩ˣ} {x : R⸨X⸩} (h : (u : R⸨X⸩) * x = 1) :
    ((u⁻¹ : R⸨X⸩ˣ) : R⸨X⸩) = x := by
  calc ((u⁻¹ : R⸨X⸩ˣ) : R⸨X⸩) = ↑u⁻¹ * ((u : R⸨X⸩) * x) := by rw [h, mul_one]
    _ = (↑u⁻¹ * ↑u) * x := by ring
    _ = x := by rw [Units.inv_mul, one_mul]

private theorem exists_powerSeries_of_forall_neg_eq_zero {f : R⸨X⸩}
    (hneg : ∀ m < 0, f.coeff m = 0) (h0 : f.coeff 0 = 1) :
    ∃ g : R⟦X⟧, PowerSeries.constantCoeff g = 1 ∧ (g : R⸨X⸩) = f := by
  obtain ⟨g, hg⟩ := TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mpr hneg
  have hc : (g : R⸨X⸩).coeff 0 = PowerSeries.constantCoeff g := by
    simpa using coeff_coe_powerSeries g 0
  exact ⟨g, hc.symm.trans (hg.symm ▸ h0), hg⟩

private theorem isPosPrincipal_of_powerSeries {g : R⟦X⟧} {f : R⸨X⸩}
    (hg0 : PowerSeries.constantCoeff g = 1) (hg : (g : R⸨X⸩) = f) :
    (∀ m < 0, f.coeff m = 0) ∧ f.coeff 0 = 1 := by
  refine ⟨fun m hm ↦ by rw [← hg, PowerSeries.coeff_coe, ite_eq_left hm], ?_⟩
  have hc : (g : R⸨X⸩).coeff 0 = PowerSeries.constantCoeff g := by
    simpa using coeff_coe_powerSeries g 0
  rw [← hg, hc, hg0]

variable (R) in
/-- Principal power-series unit subgroup `U₁⁺(R) ≤ R⸨X⸩ˣ` (`[X^0] u = 1`, vanishing for `m < 0`). -/
noncomputable def posPrincipalUnits : Subgroup R⸨X⸩ˣ where
  carrier := {u | (∀ m < 0, (u : R⸨X⸩).coeff m = 0) ∧ (u : R⸨X⸩).coeff 0 = 1}
  one_mem' := ⟨fun _ hm ↦ by simp [hm.ne], by simp⟩
  mul_mem' {u v} hu hv := by
    obtain ⟨g, hg0, hg⟩ := exists_powerSeries_of_forall_neg_eq_zero hu.1 hu.2
    obtain ⟨h, hh0, hh⟩ := exists_powerSeries_of_forall_neg_eq_zero hv.1 hv.2
    exact isPosPrincipal_of_powerSeries (g := g * h) (by simp [hg0, hh0])
      (by rw [PowerSeries.coe_mul, hg, hh, Units.val_mul])
  inv_mem' {u} hu := by
    obtain ⟨g, hg0, hg⟩ := exists_powerSeries_of_forall_neg_eq_zero hu.1 hu.2
    exact isPosPrincipal_of_powerSeries (g := PowerSeries.invOfUnit g 1) (by simp)
      (val_inv_eq_of_mul_eq_one <| by
        rw [← hg, ← PowerSeries.coe_mul, PowerSeries.mul_invOfUnit g 1 (by simpa using hg0),
          PowerSeries.coe_one]).symm

/-- Membership in `posPrincipalUnits R` holds iff all negative coefficients vanish and the constant
coefficient equals `1`. -/
@[simp, grind =] theorem mem_posPrincipalUnits_iff {u : R⸨X⸩ˣ} :
    u ∈ posPrincipalUnits R ↔
      (∀ m < 0, (u : R⸨X⸩).coeff m = 0) ∧ (u : R⸨X⸩).coeff 0 = 1 := by rfl

/-- A unit lies in `posPrincipalUnits R` iff coerced from `g : R⟦X⟧` with constant term `1`. -/
theorem mem_posPrincipalUnits_iff_exists_powerSeries {u : R⸨X⸩ˣ} :
    u ∈ posPrincipalUnits R ↔ ∃ g : R⟦X⟧, PowerSeries.constantCoeff g = 1 ∧ (g : R⸨X⸩) = u :=
  ⟨fun ⟨hneg, h0⟩ ↦ exists_powerSeries_of_forall_neg_eq_zero hneg h0,
    fun ⟨_, hg0, hg⟩ ↦ isPosPrincipal_of_powerSeries hg0 hg⟩

/-- Constructor building an element of `posPrincipalUnits R` from `g : R⟦X⟧` with constant
coefficient `1`. -/
noncomputable def mkPosPrincipalUnit (g : R⟦X⟧) (hg : PowerSeries.constantCoeff g = 1) :
    posPrincipalUnits R :=
  ⟨⟨(g : R⸨X⸩), (PowerSeries.invOfUnit g 1 : R⸨X⸩),
    by rw [← PowerSeries.coe_mul, PowerSeries.mul_invOfUnit g 1 (by simpa using hg),
      PowerSeries.coe_one],
    by rw [← PowerSeries.coe_mul, PowerSeries.invOfUnit_mul g 1 (by simpa using hg),
      PowerSeries.coe_one]⟩,
    mem_posPrincipalUnits_iff_exists_powerSeries.mpr ⟨g, hg, rfl⟩⟩

/-- The underlying Laurent series of `mkPosPrincipalUnit g hg` is `(g : R⸨X⸩)`. -/
@[simp, grind =] theorem val_mkPosPrincipalUnit (g : R⟦X⟧) (hg : PowerSeries.constantCoeff g = 1) :
    (((mkPosPrincipalUnit g hg : posPrincipalUnits R) : R⸨X⸩ˣ) : R⸨X⸩) = g := by rfl

private def IsPolarNilpotent (p : R⸨X⸩) : Prop :=
  (∀ m ≥ 0, p.coeff m = 0) ∧ ∀ m < 0, IsNilpotent (p.coeff m)

private def polarNilpotentSubring : NonUnitalSubring R⸨X⸩ where
  carrier := {p | IsPolarNilpotent p}
  zero_mem' := ⟨fun _ _ ↦ coeff_zero, fun _ _ ↦ IsNilpotent.zero⟩
  add_mem' hp hq := ⟨fun m hm ↦ by rw [coeff_add, hp.1 m hm, hq.1 m hm, add_zero],
    fun m hm ↦ (Commute.all _ _).isNilpotent_add (hp.2 m hm) (hq.2 m hm)⟩
  neg_mem' hp := ⟨fun m hm ↦ by rw [coeff_neg, hp.1 m hm, neg_zero],
    fun m hm ↦ by rw [coeff_neg, isNilpotent_neg_iff]; exact hp.2 m hm⟩
  mul_mem' hp hq := ⟨fun m hm ↦ by
      rw [coeff_mul]; refine Finset.sum_eq_zero fun ij hij ↦ ?_
      have hsum : ij.1 + ij.2 = m := (Finset.mem_antidiagonal.mp hij).2.2
      by_cases hi : 0 ≤ ij.1
      · rw [hp.1 ij.1 hi, zero_mul]
      · rw [hq.1 ij.2 (by omega), mul_zero],
    fun m _ ↦ by
      rw [coeff_mul]; refine Commute.isNilpotent_sum (fun ij _ ↦ ?_) (fun _ _ _ _ ↦ Commute.all _ _)
      by_cases hi : 0 ≤ ij.1
      · rw [hp.1 ij.1 hi, zero_mul]; exact IsNilpotent.zero
      · exact (Commute.all _ _).isNilpotent_mul_right (hp.2 ij.1 (by omega))⟩

private theorem pow_succ_mem_polarNilpotent {p : R⸨X⸩} (hp : p ∈ polarNilpotentSubring) (k : ℕ) :
    p ^ (k + 1) ∈ polarNilpotentSubring := by
  induction k with
  | zero => simpa using hp
  | succ k ih => rw [_root_.pow_succ]; exact polarNilpotentSubring.mul_mem ih hp

private theorem one_sub_mul_one_add_geom_sum (x : R⸨X⸩) (M : ℕ) :
    (1 - x) * (1 + ∑ j ∈ Finset.range M, x ^ (j + 1)) = 1 - x ^ (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ← add_assoc, mul_add, ih]; ring

private theorem exists_polarNilpotent_inv {p : R⸨X⸩} (hp : IsPolarNilpotent p) :
    ∃ q : R⸨X⸩, IsPolarNilpotent q ∧ (1 + p) * (1 + q) = 1 ∧ (1 + q) * (1 + p) = 1 := by
  obtain ⟨M, hM⟩ := isNilpotent_neg_iff.mpr (isNilpotent_of_forall_nonneg_coeff_eq_zero hp.1 hp.2)
  have hM1 : (-p) ^ (M + 1) = 0 := by rw [_root_.pow_succ, hM, zero_mul]
  let q : R⸨X⸩ := ∑ j ∈ Finset.range M, (-p) ^ (j + 1)
  have hmul : (1 + p) * (1 + q) = 1 := by
    simpa [q, sub_neg_eq_add, hM1] using one_sub_mul_one_add_geom_sum (-p) M
  exact ⟨q, polarNilpotentSubring.sum_mem fun j _ ↦
    pow_succ_mem_polarNilpotent (polarNilpotentSubring.neg_mem hp) j, hmul,
    mul_comm (1 + p) (1 + q) ▸ hmul⟩

private theorem isPolarNilpotent_sub_one_iff {u : R⸨X⸩} :
    IsPolarNilpotent (u - 1) ↔
      (∀ m ≥ 0, (u - 1).coeff m = 0) ∧ ∀ m < 0, IsNilpotent (u.coeff m) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun m hm ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun m hm ↦ ?_⟩⟩ <;>
    (have hc : (u - 1).coeff m = u.coeff m := by simp [hm.ne]
     simpa [hc] using h2 m hm)

variable (R) in
/-- Principal polar nilpotent unit subgroup `U₁⁻(R) ≤ R⸨X⸩ˣ`, consisting of Laurent units `u` such
that `u - 1` vanishes at nonnegative exponents and `u` has nilpotent negative coefficients. -/
noncomputable def negNilpotentUnits : Subgroup R⸨X⸩ˣ where
  carrier := {u | (∀ m ≥ 0, ((u : R⸨X⸩) - 1).coeff m = 0) ∧
    ∀ m < 0, IsNilpotent ((u : R⸨X⸩).coeff m)}
  one_mem' := ⟨fun _ _ ↦ by simp, fun _ hm ↦ by simp [hm.ne, IsNilpotent.zero]⟩
  mul_mem' {u v} hu hv := by
    apply isPolarNilpotent_sub_one_iff.mp
    have hp := isPolarNilpotent_sub_one_iff.mpr hu
    have hq := isPolarNilpotent_sub_one_iff.mpr hv
    have hid : ((u * v : R⸨X⸩ˣ) : R⸨X⸩) - 1 =
        ((u : R⸨X⸩) - 1) + ((v : R⸨X⸩) - 1) + ((u : R⸨X⸩) - 1) * ((v : R⸨X⸩) - 1) := by
      rw [Units.val_mul]; ring
    exact hid ▸ polarNilpotentSubring.add_mem (polarNilpotentSubring.add_mem hp hq)
      (polarNilpotentSubring.mul_mem hp hq)
  inv_mem' {u} hu := by
    apply isPolarNilpotent_sub_one_iff.mp
    obtain ⟨q, hq, hmul, _⟩ := exists_polarNilpotent_inv (isPolarNilpotent_sub_one_iff.mpr hu)
    have hinv : ((u⁻¹ : R⸨X⸩ˣ) : R⸨X⸩) = 1 + q :=
      val_inv_eq_of_mul_eq_one (by simpa [add_sub_cancel] using hmul)
    simpa [hinv] using hq

/-- Membership in `negNilpotentUnits R` holds iff `u - 1` vanishes at nonnegative exponents and
`u` has nilpotent coefficients at all negative exponents. -/
@[simp, grind =] theorem mem_negNilpotentUnits_iff {u : R⸨X⸩ˣ} :
    u ∈ negNilpotentUnits R ↔
      (∀ m ≥ 0, ((u : R⸨X⸩) - 1).coeff m = 0) ∧
        ∀ m < 0, IsNilpotent ((u : R⸨X⸩).coeff m) := by rfl

/-- Constructor building `1 + p ∈ negNilpotentUnits R` from a polar nilpotent series `p : R⸨X⸩`. -/
noncomputable def mkNegNilpotentUnit (p : R⸨X⸩)
    (hp_nonneg : ∀ m ≥ 0, p.coeff m = 0) (hp_nil : ∀ m < 0, IsNilpotent (p.coeff m)) :
    negNilpotentUnits R :=
  let hp : IsPolarNilpotent p := ⟨hp_nonneg, hp_nil⟩
  ⟨⟨1 + p, 1 + Classical.choose (exists_polarNilpotent_inv hp),
    (Classical.choose_spec (exists_polarNilpotent_inv hp)).2.1,
    (Classical.choose_spec (exists_polarNilpotent_inv hp)).2.2⟩,
    isPolarNilpotent_sub_one_iff.mp (by simpa using hp)⟩

/-- The underlying Laurent series of `mkNegNilpotentUnit p hp_nonneg hp_nil` is `1 + p`. -/
@[simp, grind =] theorem val_mkNegNilpotentUnit (p : R⸨X⸩)
    (hp_nonneg : ∀ m ≥ 0, p.coeff m = 0) (hp_nil : ∀ m < 0, IsNilpotent (p.coeff m)) :
    (((mkNegNilpotentUnit p hp_nonneg hp_nil : negNilpotentUnits R) : R⸨X⸩ˣ) : R⸨X⸩) = 1 + p := by
  rfl

/-- Every unit in `negNilpotentUnits R` has constant coefficient `1`. -/
theorem coeff_zero_of_mem_negNilpotentUnits {u : R⸨X⸩ˣ} (hu : u ∈ negNilpotentUnits R) :
    (u : R⸨X⸩).coeff 0 = 1 := by
  have h0 := hu.1 0 le_rfl; rw [coeff_sub] at h0; simpa using sub_eq_zero.mp h0

/-- Every unit in `negNilpotentUnits R` has vanishing coefficients at positive exponents. -/
theorem coeff_of_pos_of_mem_negNilpotentUnits {u : R⸨X⸩ˣ} (hu : u ∈ negNilpotentUnits R)
    {m : ℤ} (hm : 0 < m) : (u : R⸨X⸩).coeff m = 0 := by
  have hm0 := hu.1 m hm.le; rw [coeff_sub] at hm0; simpa [hm.ne'] using sub_eq_zero.mp hm0

private theorem eq_one_of_mem_negNilpotentUnits_of_forall_neg_eq_zero {u : R⸨X⸩ˣ}
    (hu : u ∈ negNilpotentUnits R) (hneg : ∀ m < 0, (u : R⸨X⸩).coeff m = 0) : u = 1 := by
  ext m
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · simp [hneg m hm, hm.ne]
  · simp [coeff_zero_of_mem_negNilpotentUnits hu]
  · simp [coeff_of_pos_of_mem_negNilpotentUnits hu hm, hm.ne']

/-- Over any commutative ring `R`, `negNilpotentUnits R ⊓ posPrincipalUnits R = ⊥`. -/
theorem inf_negNilpotentUnits_posPrincipalUnits :
    negNilpotentUnits R ⊓ posPrincipalUnits R = ⊥ :=
  eq_bot_iff.mpr fun _ ⟨hu_neg, hu_pos⟩ ↦
    Subgroup.mem_bot.mpr (eq_one_of_mem_negNilpotentUnits_of_forall_neg_eq_zero hu_neg hu_pos.1)
end BirkhoffSubgroups

section Dlog
variable {R : Type*} [CommRing R]
/-- Formal logarithmic derivative `dlog u = (D u) * u⁻¹` of a Laurent series unit `u : R⸨X⸩ˣ`. -/
noncomputable def dlog (u : R⸨X⸩ˣ) : R⸨X⸩ := derivative R (u : R⸨X⸩) * ↑(u⁻¹)

/-- Definitional formula `dlog u = derivative R u * u⁻¹`. -/
theorem dlog_def (u : R⸨X⸩ˣ) : dlog u = derivative R (u : R⸨X⸩) * ↑(u⁻¹) := by rfl

/-- The logarithmic derivative of `1 : R⸨X⸩ˣ` is `0`. -/
@[simp, grind =] theorem dlog_one : dlog (1 : R⸨X⸩ˣ) = 0 := by
  rw [dlog_def, inv_one, Units.val_one, mul_one, ← single_zero_one, derivative_apply,
    hasseDeriv_single]; simp

/-- Logarithmic derivative converts multiplication in `R⸨X⸩ˣ` into addition in `R⸨X⸩`. -/
@[simp, grind =] theorem dlog_mul (u v : R⸨X⸩ˣ) : dlog (u * v) = dlog u + dlog v := by
  calc dlog (u * v)
      = (derivative R (u : R⸨X⸩) * (v : R⸨X⸩) + (u : R⸨X⸩) * derivative R (v : R⸨X⸩)) *
          (↑(v⁻¹) * ↑(u⁻¹)) := by
        rw [dlog_def, Units.val_mul, derivative_mul, mul_inv_rev, Units.val_mul]
    _ = derivative R (u : R⸨X⸩) * ((v : R⸨X⸩) * ↑(v⁻¹)) * ↑(u⁻¹) +
          ((u : R⸨X⸩) * ↑(u⁻¹)) * (derivative R (v : R⸨X⸩) * ↑(v⁻¹)) := by ring
    _ = dlog u + dlog v := by
        rw [Units.mul_inv, Units.mul_inv, mul_one, one_mul, dlog_def, dlog_def]

/-- Formal logarithmic derivative bundled as an additive homomorphism `Additive R⸨X⸩ˣ →+ R⸨X⸩`. -/
noncomputable def dlogAddHom : Additive R⸨X⸩ˣ →+ R⸨X⸩ where
  toFun x := dlog (Additive.toMul x)
  map_zero' := dlog_one
  map_add' x y := dlog_mul (Additive.toMul x) (Additive.toMul y)

/-- Evaluating `dlogAddHom x` applies `dlog` to `Additive.toMul x`. -/
@[simp, grind =] theorem dlogAddHom_apply (x : Additive R⸨X⸩ˣ) :
    dlogAddHom x = dlog (Additive.toMul x) := by rfl

/-- The logarithmic derivative negates under inversion in `R⸨X⸩ˣ`. -/
@[simp, grind =] theorem dlog_inv (u : R⸨X⸩ˣ) : dlog u⁻¹ = -dlog u :=
  eq_neg_of_add_eq_zero_left (by rw [← dlog_mul, inv_mul_cancel, dlog_one])

/-- The logarithmic derivative of `u ^ k` (`k : ℕ`) is `k • dlog u`. -/
@[simp, grind =] theorem dlog_pow (u : R⸨X⸩ˣ) (k : ℕ) : dlog (u ^ k) = k • dlog u := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, dlog_mul, ih, succ_nsmul]

/-- The logarithmic derivative of `u ^ k` (`k : ℤ`) is `k • dlog u`. -/
@[simp, grind =] theorem dlog_zpow (u : R⸨X⸩ˣ) (k : ℤ) : dlog (u ^ k) = k • dlog u := by
  cases k with
  | ofNat k => simp
  | negSucc k => rw [zpow_negSucc, dlog_inv, dlog_pow, negSucc_zsmul]

/-- The logarithmic derivative of the monomial unit `X^n` is `n X⁻¹`. -/
@[simp, grind =] theorem dlog_singleUnit (n : ℤ) : dlog (singleUnit R n) = single (-1) (n : R) := by
  have hexp : n - (1 : ℕ) + -n = -1 := by omega
  rw [dlog_def, inv_singleUnit, val_singleUnit, val_singleUnit, derivative_apply,
    hasseDeriv_single, Ring.choose_one_right, zsmul_one, single_mul_single, mul_one, hexp]

/-- The logarithmic derivative of a constant unit `c : Rˣ` vanishes. -/
@[simp, grind =] theorem dlog_constUnit (c : Rˣ) : dlog (constUnit c) = 0 := by
  rw [dlog_def, val_constUnit, derivative_apply, hasseDeriv_single]; simp

/-- The residue `[X⁻¹] dlog u` vanishes for every `u ∈ posPrincipalUnits R`. -/
theorem coeff_neg_one_dlog_posPrincipalUnits {u : R⸨X⸩ˣ} (hu : u ∈ posPrincipalUnits R) :
    (dlog u).coeff (-1) = 0 := by
  obtain ⟨g, -, hg⟩ := mem_posPrincipalUnits_iff_exists_powerSeries.mp hu
  obtain ⟨h, -, hh⟩ := mem_posPrincipalUnits_iff_exists_powerSeries.mp (inv_mem hu)
  rw [dlog_def, ← hg, ← hh, ← PowerSeries.coe_derivative, ← PowerSeries.coe_mul,
    PowerSeries.coeff_coe]; simp

/-- The residue `[X⁻¹] dlog u` vanishes for any `u : posPrincipalUnits R`. -/
@[simp, grind =] theorem coeff_neg_one_dlog_coe_posPrincipalUnits (u : posPrincipalUnits R) :
    (dlog (u : R⸨X⸩ˣ)).coeff (-1) = 0 := coeff_neg_one_dlog_posPrincipalUnits u.property

/-- The residue `[X⁻¹] dlog u` vanishes in every characteristic for `u ∈ negNilpotentUnits R`. -/
theorem coeff_neg_one_dlog_negNilpotentUnits {u : R⸨X⸩ˣ} (hu : u ∈ negNilpotentUnits R) :
    (dlog u).coeff (-1) = 0 := by
  rw [dlog_def, coeff_mul]; refine Finset.sum_eq_zero fun ij hij ↦ ?_
  have hsum : ij.1 + ij.2 = -1 := (Finset.mem_antidiagonal.mp hij).2.2
  by_cases hi : -1 ≤ ij.1
  · have hder : (derivative R (u : R⸨X⸩)).coeff ij.1 = 0 := by
      rw [coeff_derivative]
      rcases eq_or_lt_of_le hi with h1 | hlt
      · rw [← h1]; simp
      · rw [coeff_of_pos_of_mem_negNilpotentUnits hu (by omega), smul_zero]
    rw [hder, zero_mul]
  · rw [coeff_of_pos_of_mem_negNilpotentUnits (inv_mem hu) (by omega), mul_zero]

/-- The residue `[X⁻¹] dlog u` vanishes in every characteristic for `u : negNilpotentUnits R`. -/
@[simp, grind =] theorem coeff_neg_one_dlog_coe_negNilpotentUnits (u : negNilpotentUnits R) :
    (dlog (u : R⸨X⸩ˣ)).coeff (-1) = 0 := coeff_neg_one_dlog_negNilpotentUnits u.property
end Dlog

private noncomputable def birkhoffMulHom (R : Type*) [CommRing R] :
    negNilpotentUnits R × Multiplicative ℤ × Rˣ × posPrincipalUnits R →* R⸨X⸩ˣ where
  toFun x := (x.1 : R⸨X⸩ˣ) * singleUnit R (Multiplicative.toAdd x.2.1) *
    constUnit x.2.2.1 * (x.2.2.2 : R⸨X⸩ˣ)
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, toAdd_mul, singleUnit_add, map_mul]
    ac_rfl

section BirkhoffConnected
variable {R : Type*} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
/-- Every unit in `posPrincipalUnits R` has winding number `0`. -/
theorem windingNumber_of_mem_posPrincipalUnits {u : R⸨X⸩ˣ}
    (hu : u ∈ posPrincipalUnits R) : windingNumber u = 0 :=
  (windingNumber_eq_iff u 0).mpr ⟨hu.2 ▸ isUnit_one, fun m hm ↦ hu.1 m hm ▸ IsNilpotent.zero⟩

/-- Any `u : posPrincipalUnits R` has winding number `0`. -/
@[simp, grind =] theorem windingNumber_coe_posPrincipalUnits (u : posPrincipalUnits R) :
    windingNumber (u : R⸨X⸩ˣ) = 0 := windingNumber_of_mem_posPrincipalUnits u.property

/-- Every unit in `negNilpotentUnits R` has winding number `0`. -/
theorem windingNumber_of_mem_negNilpotentUnits {u : R⸨X⸩ˣ}
    (hu : u ∈ negNilpotentUnits R) : windingNumber u = 0 :=
  (windingNumber_eq_iff u 0).mpr
    ⟨coeff_zero_of_mem_negNilpotentUnits hu ▸ isUnit_one, fun m hm ↦ hu.2 m hm⟩

/-- Any `u : negNilpotentUnits R` has winding number `0`. -/
@[simp, grind =] theorem windingNumber_coe_negNilpotentUnits (u : negNilpotentUnits R) :
    windingNumber (u : R⸨X⸩ˣ) = 0 := windingNumber_of_mem_negNilpotentUnits u.property

private theorem birkhoffMulHom_injective : Function.Injective (birkhoffMulHom R) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨uNeg, n, c, uPos⟩ h
  have hwn : windingNumber (birkhoffMulHom R (uNeg, n, c, uPos)) = 0 := by rw [h, windingNumber_one]
  simp only [birkhoffMulHom, MonoidHom.coe_mk, OneHom.coe_mk, windingNumber_mul,
    windingNumber_coe_negNilpotentUnits, windingNumber_singleUnit, windingNumber_constUnit,
    windingNumber_coe_posPrincipalUnits, zero_add, add_zero] at hwn
  have hn : n = 1 := Multiplicative.toAdd.injective hwn
  subst hn
  simp only [birkhoffMulHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_one, singleUnit_zero,
    mul_one] at h
  have huNeg_eq : (uNeg : R⸨X⸩ˣ) = constUnit c⁻¹ * (uPos⁻¹ : posPrincipalUnits R) := by
    calc (uNeg : R⸨X⸩ˣ)
        = (constUnit c * (uPos : R⸨X⸩ˣ))⁻¹ :=
          eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using h)
      _ = constUnit c⁻¹ * (uPos⁻¹ : posPrincipalUnits R) := by
          rw [mul_inv_rev, map_inv, Subgroup.coe_inv, mul_comm]
  have huNeg_one : uNeg = 1 := Subtype.ext <|
    eq_one_of_mem_negNilpotentUnits_of_forall_neg_eq_zero uNeg.property fun m hm ↦ by
      rw [huNeg_eq, Units.val_mul, val_constUnit, coeff_single_mul, sub_zero,
        (uPos⁻¹).property.1 m hm, mul_zero]
  subst huNeg_one; simp only [OneMemClass.coe_one, one_mul] at h
  have hc_one : c = 1 := Units.ext <| by
    simpa [coeff_single_mul, uPos.property.2] using congrArg (fun u : R⸨X⸩ˣ ↦ (u : R⸨X⸩).coeff 0) h
  subst hc_one; simp only [map_one, one_mul] at h
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subtype.ext h)))

private theorem polar_kill_step {J : Ideal R} (hJ_nil : J ≤ nilradical R) {h : R⸨X⸩ˣ}
    (hh0 : windingNumber h = 0) (hhJ : ∀ m < 0, (h : R⸨X⸩).coeff m ∈ J) :
    ∃ d : negNilpotentUnits R,
      windingNumber ((d : R⸨X⸩ˣ) * h) = 0 ∧
        ∀ m < 0, (((d : R⸨X⸩ˣ) * h : R⸨X⸩ˣ) : R⸨X⸩).coeff m ∈ J ^ 2 := by
  let rPs : R⟦X⟧ := posTrunc (h : R⸨X⸩)
  let r : R⸨X⸩ := (rPs : R⸨X⸩)
  let p : R⸨X⸩ := (h : R⸨X⸩) - r
  have hp_all (m : ℤ) : p.coeff m ∈ J := by
    by_cases hm : m < 0
    · exact coeff_sub_posTrunc_of_neg (h : R⸨X⸩) hm ▸ hhJ m hm
    · rw [coeff_sub_posTrunc_of_nonneg (h : R⸨X⸩) (by omega)]; exact J.zero_mem
  have hr0_unit : IsUnit (PowerSeries.constantCoeff rPs) :=
    constantCoeff_posTrunc (h : R⸨X⸩) ▸ hh0 ▸ isUnit_coeff_windingNumber h
  let rInv : R⸨X⸩ := (PowerSeries.invOfUnit rPs hr0_unit.unit : R⸨X⸩)
  have hr_cancel : rInv * r = 1 := by
    rw [← PowerSeries.coe_mul, PowerSeries.invOfUnit_mul rPs hr0_unit.unit hr0_unit.unit_spec.symm,
      PowerSeries.coe_one]
  let q : R⸨X⸩ := p * rInv
  have hq_all (m : ℤ) : q.coeff m ∈ J := by
    rw [coeff_mul]; exact Submodule.sum_mem J fun ij _ ↦ J.mul_mem_right _ (hp_all ij.1)
  let δ : R⸨X⸩ := -(q - (posTrunc q : R⸨X⸩))
  have hδ_nonneg (m : ℤ) (hm : 0 ≤ m) : δ.coeff m = 0 := by
    rw [coeff_neg, coeff_sub_posTrunc_of_nonneg q hm, neg_zero]
  have hδ_all (m : ℤ) : δ.coeff m ∈ J := by
    by_cases hm : m < 0
    · rw [coeff_neg, coeff_sub_posTrunc_of_neg q hm]; exact J.neg_mem (hq_all m)
    · rw [hδ_nonneg m (by omega)]; exact J.zero_mem
  let d : negNilpotentUnits R :=
    mkNegNilpotentUnit δ hδ_nonneg fun m _ ↦ mem_nilradical.mp (hJ_nil (hδ_all m))
  refine ⟨d, by simp [hh0], fun m hm ↦ ?_⟩
  have hprod : (((d : R⸨X⸩ˣ) * h : R⸨X⸩ˣ) : R⸨X⸩) =
      ((posTrunc q * rPs : R⟦X⟧) : R⸨X⸩) + r + δ * p := by
    have hp_eq : p = q * r := by
      calc p = p * (rInv * r) := by rw [hr_cancel, mul_one]
        _ = q * r := (mul_assoc p rInv r).symm
    rw [Units.val_mul, val_mkNegNilpotentUnit, show (h : R⸨X⸩) = p + r by simp [p],
      PowerSeries.coe_mul]
    have hdr : p + δ * r = (posTrunc q : R⸨X⸩) * r := by
      dsimp only [δ]; rw [neg_sub, sub_mul, ← hp_eq, add_sub_cancel]
    calc (1 + δ) * (p + r) = (p + δ * r) + r + δ * p := by ring
      _ = ((posTrunc q : R⸨X⸩) * r) + r + δ * p := by rw [hdr]
  rw [hprod, coeff_add, coeff_add, PowerSeries.coeff_coe, ite_eq_left hm,
    show r.coeff m = 0 by simp [r, PowerSeries.coeff_coe, hm], zero_add, zero_add, coeff_mul, sq]
  exact Submodule.sum_mem (J * J) fun ij _ ↦ Ideal.mul_mem_mul (hδ_all ij.1) (hp_all ij.2)

private theorem exists_negNilpotentUnit_mul_mem_pow {I : Ideal R} (hI_nil : I ≤ nilradical R)
    {g : R⸨X⸩ˣ} (hg0 : windingNumber g = 0) (hgI : ∀ m < 0, (g : R⸨X⸩).coeff m ∈ I) :
    ∀ s : ℕ, ∃ w : negNilpotentUnits R,
      windingNumber ((w : R⸨X⸩ˣ) * g) = 0 ∧
        ∀ m < 0, (((w : R⸨X⸩ˣ) * g : R⸨X⸩ˣ) : R⸨X⸩).coeff m ∈ I ^ (s + 1)
  | 0 => ⟨1, by simpa using hg0, fun m hm ↦ by simpa using hgI m hm⟩
  | s + 1 => by
    obtain ⟨w, hw0, hwI⟩ := exists_negNilpotentUnit_mul_mem_pow hI_nil hg0 hgI s
    obtain ⟨d, hd0, hdI⟩ :=
      polar_kill_step ((Ideal.pow_le_self (by omega)).trans hI_nil) hw0 hwI
    refine ⟨d * w, by simpa [mul_assoc] using hd0, fun m hm ↦ ?_⟩
    have hle : (I ^ (s + 1)) ^ 2 ≤ I ^ (s + 2) := by
      rw [← pow_mul]; exact Ideal.pow_le_pow_right (by omega)
    simpa [Subgroup.coe_mul, mul_assoc] using hle (hdI m hm)

private theorem birkhoffMulHom_surjective : Function.Surjective (birkhoffMulHom R) := by
  classical
  intro u
  set n := windingNumber u
  let g : R⸨X⸩ˣ := singleUnit R (-n) * u
  have hg0 : windingNumber g = 0 := by simp [g, n]
  let S : Finset R := (Finset.Ico (g : R⸨X⸩).order 0).image fun m ↦ (g : R⸨X⸩).coeff m
  let I : Ideal R := Ideal.span (S : Set R)
  have hI_nil : I ≤ nilradical R := Ideal.span_le.mpr fun x hx ↦ by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact mem_nilradical.mpr
      (isNilpotent_coeff_of_lt_windingNumber g (hg0.symm ▸ (Finset.mem_Ico.mp hm).2))
  have hgI (m : ℤ) (hm : m < 0) : (g : R⸨X⸩).coeff m ∈ I := by
    by_cases hord : m < (g : R⸨X⸩).order
    · exact HahnSeries.coeff_eq_zero_of_lt_order hord ▸ I.zero_mem
    · exact Ideal.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨m, Finset.mem_Ico.mpr ⟨by omega, hm⟩, rfl⟩))
  obtain ⟨N, hIN⟩ := (Ideal.FG.isNilpotent_iff_le_nilradical ⟨S, rfl⟩).mpr hI_nil
  obtain ⟨w, hw0, hwN⟩ := exists_negNilpotentUnit_mul_mem_pow hI_nil hg0 hgI N
  have hpow_bot : I ^ (N + 1) = ⊥ := by rw [pow_succ, hIN, zero_mul, Ideal.zero_eq_bot]
  let q : R⸨X⸩ˣ := (w : R⸨X⸩ˣ) * g
  have hq0_unit : IsUnit ((q : R⸨X⸩).coeff 0) := hw0 ▸ isUnit_coeff_windingNumber q
  let c : Rˣ := hq0_unit.unit
  let uPosUnit : R⸨X⸩ˣ := constUnit c⁻¹ * q
  have huPos_mem : uPosUnit ∈ posPrincipalUnits R :=
    ⟨fun m hm ↦ by
      have hq0 : (q : R⸨X⸩).coeff m = 0 := Ideal.mem_bot.mp (hpow_bot ▸ hwN m hm)
      rw [Units.val_mul, val_constUnit, coeff_single_mul, sub_zero, hq0, mul_zero],
     by rw [Units.val_mul, val_constUnit, coeff_single_mul, sub_zero,
          ← hq0_unit.unit_spec, Units.inv_mul]⟩
  refine ⟨(w⁻¹, Multiplicative.ofAdd n, c, ⟨uPosUnit, huPos_mem⟩), ?_⟩
  simp only [birkhoffMulHom, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_inv, toAdd_ofAdd,
    uPosUnit, q, g]
  calc (w : R⸨X⸩ˣ)⁻¹ * singleUnit R n * constUnit c *
        (constUnit c⁻¹ * ((w : R⸨X⸩ˣ) * (singleUnit R (-n) * u)))
      = ((w : R⸨X⸩ˣ)⁻¹ * (w : R⸨X⸩ˣ)) * (constUnit c * constUnit c⁻¹) *
          (singleUnit R n * singleUnit R (-n)) * u := by ac_rfl
    _ = u := by
        rw [inv_mul_cancel, ← map_mul, mul_inv_cancel, map_one, ← singleUnit_add,
          add_neg_cancel, singleUnit_zero, one_mul, one_mul, one_mul]

variable (R) in
/-- **Unconditional Four-Factor Birkhoff Group Isomorphism**: over any commutative ring `R` with
connected prime spectrum, multiplication gives a canonical isomorphism
`negNilpotentUnits R × Multiplicative ℤ × Rˣ × posPrincipalUnits R ≃* R⸨X⸩ˣ`. -/
noncomputable def birkhoffDecompMulEquiv :
    negNilpotentUnits R × Multiplicative ℤ × Rˣ × posPrincipalUnits R ≃* R⸨X⸩ˣ :=
  MulEquiv.ofBijective (birkhoffMulHom R) ⟨birkhoffMulHom_injective, birkhoffMulHom_surjective⟩

/-- Evaluating `birkhoffDecompMulEquiv R` multiplies the four Birkhoff factors. -/
@[simp, grind =] theorem birkhoffDecompMulEquiv_apply
    (x : negNilpotentUnits R × Multiplicative ℤ × Rˣ × posPrincipalUnits R) :
    birkhoffDecompMulEquiv R x =
      (x.1 : R⸨X⸩ˣ) * singleUnit R (Multiplicative.toAdd x.2.1) *
        constUnit x.2.2.1 * (x.2.2.2 : R⸨X⸩ˣ) := by rfl

/-- Polar nilpotent unit projection `R⸨X⸩ˣ →* negNilpotentUnits R` of the Birkhoff decomposition. -/
noncomputable def birkhoffNeg : R⸨X⸩ˣ →* negNilpotentUnits R :=
  (MonoidHom.fst _ _).comp (birkhoffDecompMulEquiv R).symm.toMonoidHom

/-- Constant unit projection `R⸨X⸩ˣ →* Rˣ` of the Birkhoff decomposition. -/
noncomputable def birkhoffConst : R⸨X⸩ˣ →* Rˣ :=
  (MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp
    ((MonoidHom.snd _ _).comp (birkhoffDecompMulEquiv R).symm.toMonoidHom))

/-- Principal power-series unit projection `R⸨X⸩ˣ →* posPrincipalUnits R`. -/
noncomputable def birkhoffPos : R⸨X⸩ˣ →* posPrincipalUnits R :=
  (MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp
    ((MonoidHom.snd _ _).comp (birkhoffDecompMulEquiv R).symm.toMonoidHom))

/-- Definitional unfolding of `birkhoffNeg u` as the first component of
`(birkhoffDecompMulEquiv R).symm u`. -/
theorem birkhoffNeg_def (u : R⸨X⸩ˣ) : birkhoffNeg u = ((birkhoffDecompMulEquiv R).symm u).1 := by
  rfl

/-- Definitional unfolding of `birkhoffConst u` as the third component of
`(birkhoffDecompMulEquiv R).symm u`. -/
theorem birkhoffConst_def (u : R⸨X⸩ˣ) :
    birkhoffConst u = ((birkhoffDecompMulEquiv R).symm u).2.2.1 := by rfl

/-- Definitional unfolding of `birkhoffPos u` as the fourth component of
`(birkhoffDecompMulEquiv R).symm u`. -/
theorem birkhoffPos_def (u : R⸨X⸩ˣ) :
    birkhoffPos u = ((birkhoffDecompMulEquiv R).symm u).2.2.2 := by rfl

private theorem snd_fst_birkhoffDecompMulEquiv_symm (u : R⸨X⸩ˣ) :
    ((birkhoffDecompMulEquiv R).symm u).2.1 = windingNumberHom u := by
  apply Multiplicative.toAdd.injective
  have h := congrArg windingNumber ((birkhoffDecompMulEquiv R).apply_symm_apply u)
  rw [birkhoffDecompMulEquiv_apply] at h; simpa using h

/-- Evaluating `(birkhoffDecompMulEquiv R).symm u` yields the tuple of Birkhoff projections. -/
@[simp, grind =] theorem birkhoffDecompMulEquiv_symm_apply (u : R⸨X⸩ˣ) :
    (birkhoffDecompMulEquiv R).symm u =
      (birkhoffNeg u, windingNumberHom u, birkhoffConst u, birkhoffPos u) := by
  ext <;> simp [birkhoffNeg_def, birkhoffConst_def, birkhoffPos_def,
    snd_fst_birkhoffDecompMulEquiv_symm]

/-- Canonical four-factor Birkhoff factorization identity `u = u₋ · X^{ν(u)} · c · u₊`. -/
theorem birkhoff_factorization (u : R⸨X⸩ˣ) :
    (birkhoffNeg u : R⸨X⸩ˣ) * singleUnit R (windingNumber u) *
      constUnit (birkhoffConst u) * (birkhoffPos u : R⸨X⸩ˣ) = u := by
  have h := (birkhoffDecompMulEquiv R).apply_symm_apply u
  rwa [birkhoffDecompMulEquiv_symm_apply, birkhoffDecompMulEquiv_apply] at h

private theorem birkhoff_proj_eq (u : negNilpotentUnits R) (n : ℤ) (c : Rˣ)
    (v : posPrincipalUnits R) :
    let w := (u : R⸨X⸩ˣ) * singleUnit R n * constUnit c * (v : R⸨X⸩ˣ)
    birkhoffNeg w = u ∧ birkhoffConst w = c ∧ birkhoffPos w = v := by
  have h := (birkhoffDecompMulEquiv R).symm_apply_apply (u, Multiplicative.ofAdd n, c, v)
  exact ⟨congrArg Prod.fst h, congrArg (fun x ↦ x.2.2.1) h, congrArg (fun x ↦ x.2.2.2) h⟩

/-- `birkhoffNeg` fixes every polar nilpotent unit `u : negNilpotentUnits R`. -/
@[simp, grind =] theorem birkhoffNeg_coe_negNilpotentUnits (u : negNilpotentUnits R) :
    birkhoffNeg (u : R⸨X⸩ˣ) = u := by simpa using (birkhoff_proj_eq u 0 1 1).1

/-- `birkhoffConst` sends every polar nilpotent unit to `1`. -/
@[simp, grind =] theorem birkhoffConst_coe_negNilpotentUnits (u : negNilpotentUnits R) :
    birkhoffConst (u : R⸨X⸩ˣ) = 1 := by simpa using (birkhoff_proj_eq u 0 1 1).2.1

/-- `birkhoffPos` sends every polar nilpotent unit to `1`. -/
@[simp, grind =] theorem birkhoffPos_coe_negNilpotentUnits (u : negNilpotentUnits R) :
    birkhoffPos (u : R⸨X⸩ˣ) = 1 := by simpa using (birkhoff_proj_eq u 0 1 1).2.2

/-- `birkhoffNeg` sends every monomial unit `X^n` to `1`. -/
@[simp, grind =] theorem birkhoffNeg_singleUnit (n : ℤ) : birkhoffNeg (singleUnit R n) = 1 := by
  simpa using (birkhoff_proj_eq (R := R) 1 n 1 1).1

/-- `birkhoffConst` sends every monomial unit `X^n` to `1`. -/
@[simp, grind =] theorem birkhoffConst_singleUnit (n : ℤ) :
    birkhoffConst (singleUnit R n) = 1 := by simpa using (birkhoff_proj_eq (R := R) 1 n 1 1).2.1

/-- `birkhoffPos` sends every monomial unit `X^n` to `1`. -/
@[simp, grind =] theorem birkhoffPos_singleUnit (n : ℤ) : birkhoffPos (singleUnit R n) = 1 := by
  simpa using (birkhoff_proj_eq (R := R) 1 n 1 1).2.2

/-- `birkhoffNeg` sends every constant unit `c : Rˣ` to `1`. -/
@[simp, grind =] theorem birkhoffNeg_constUnit (c : Rˣ) : birkhoffNeg (constUnit c) = 1 := by
  simpa using (birkhoff_proj_eq 1 0 c 1).1

/-- `birkhoffConst` recovers `c` on the constant unit `constUnit c`. -/
@[simp, grind =] theorem birkhoffConst_constUnit (c : Rˣ) : birkhoffConst (constUnit c) = c := by
  simpa using (birkhoff_proj_eq 1 0 c 1).2.1

/-- `birkhoffPos` sends every constant unit `c : Rˣ` to `1`. -/
@[simp, grind =] theorem birkhoffPos_constUnit (c : Rˣ) : birkhoffPos (constUnit c) = 1 := by
  simpa using (birkhoff_proj_eq 1 0 c 1).2.2

/-- `birkhoffNeg` sends every principal power-series unit to `1`. -/
@[simp, grind =] theorem birkhoffNeg_coe_posPrincipalUnits (u : posPrincipalUnits R) :
    birkhoffNeg (u : R⸨X⸩ˣ) = 1 := by simpa using (birkhoff_proj_eq 1 0 1 u).1

/-- `birkhoffConst` sends every principal power-series unit to `1`. -/
@[simp, grind =] theorem birkhoffConst_coe_posPrincipalUnits (u : posPrincipalUnits R) :
    birkhoffConst (u : R⸨X⸩ˣ) = 1 := by simpa using (birkhoff_proj_eq 1 0 1 u).2.1

/-- `birkhoffPos` fixes every principal power-series unit `u : posPrincipalUnits R`. -/
@[simp, grind =] theorem birkhoffPos_coe_posPrincipalUnits (u : posPrincipalUnits R) :
    birkhoffPos (u : R⸨X⸩ˣ) = u := by simpa using (birkhoff_proj_eq 1 0 1 u).2.2

/-- **Characteristic-Free Residue Formula for `dlog`**: over any commutative ring `R` with connected
prime spectrum, `[X⁻¹] dlog u = (windingNumber u : R)` in every characteristic. -/
@[simp, grind =] theorem coeff_neg_one_dlog (u : R⸨X⸩ˣ) :
    (dlog u).coeff (-1) = (windingNumber u : R) := by
  conv_lhs => rw [← birkhoff_factorization u]
  simp only [dlog_mul, coeff_add, coeff_neg_one_dlog_coe_negNilpotentUnits,
    dlog_singleUnit, coeff_single_same, dlog_constUnit,
    coeff_neg_one_dlog_coe_posPrincipalUnits, zero_add, add_zero]
end BirkhoffConnected

section ReducedBirkhoff
/-- Over a reduced commutative ring `R`, `negNilpotentUnits R` is the trivial subgroup `⊥`. -/
theorem negNilpotentUnits_eq_bot (R : Type*) [CommRing R] [IsReduced R] :
    negNilpotentUnits R = ⊥ :=
  eq_bot_iff.mpr fun _ hu ↦ Subgroup.mem_bot.mpr
    (eq_one_of_mem_negNilpotentUnits_of_forall_neg_eq_zero hu fun m hm ↦ (hu.2 m hm).eq_zero)

/-- Over a reduced commutative ring `R`, `negNilpotentUnits R` is a subsingleton. -/
instance instSubsingletonNegNilpotentUnits {R : Type*} [CommRing R] [IsReduced R] :
    Subsingleton (negNilpotentUnits R) where
  allEq u v := by
    have hu : u.val ∈ (⊥ : Subgroup R⸨X⸩ˣ) := negNilpotentUnits_eq_bot R ▸ u.property
    have hv : v.val ∈ (⊥ : Subgroup R⸨X⸩ˣ) := negNilpotentUnits_eq_bot R ▸ v.property
    exact Subtype.ext ((Subgroup.mem_bot.mp hu).trans (Subgroup.mem_bot.mp hv).symm)

/-- **Reduced Three-Factor Birkhoff Group Isomorphism**: over a reduced commutative ring `R` with
connected prime spectrum, `(n, c, u₊) ↦ Xⁿ · c · u₊` gives a canonical isomorphism
`Multiplicative ℤ × Rˣ × posPrincipalUnits R ≃* R⸨X⸩ˣ`. -/
noncomputable def reducedBirkhoffMulEquiv (R : Type*) [CommRing R] [IsReduced R]
    [ConnectedSpace (PrimeSpectrum R)] :
    Multiplicative ℤ × Rˣ × posPrincipalUnits R ≃* R⸨X⸩ˣ where
  toFun x := singleUnit R (Multiplicative.toAdd x.1) * constUnit x.2.1 * (x.2.2 : R⸨X⸩ˣ)
  invFun u := (windingNumberHom u, birkhoffConst u, birkhoffPos u)
  left_inv x := by simp
  right_inv u := by
    have h := birkhoff_factorization u
    rwa [Subsingleton.elim (birkhoffNeg u) 1, OneMemClass.coe_one, one_mul] at h
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, singleUnit_add, map_mul, Subgroup.coe_mul]
    ac_rfl

/-- Evaluating `reducedBirkhoffMulEquiv R` multiplies the three reduced Birkhoff factors. -/
@[simp, grind =] theorem reducedBirkhoffMulEquiv_apply {R : Type*} [CommRing R] [IsReduced R]
    [ConnectedSpace (PrimeSpectrum R)] (x : Multiplicative ℤ × Rˣ × posPrincipalUnits R) :
    reducedBirkhoffMulEquiv R x =
      singleUnit R (Multiplicative.toAdd x.1) * constUnit x.2.1 * (x.2.2 : R⸨X⸩ˣ) := by rfl

/-- Evaluating `(reducedBirkhoffMulEquiv R).symm u` yields the three Birkhoff projections. -/
@[simp, grind =] theorem reducedBirkhoffMulEquiv_symm_apply {R : Type*} [CommRing R] [IsReduced R]
    [ConnectedSpace (PrimeSpectrum R)] (u : R⸨X⸩ˣ) :
    (reducedBirkhoffMulEquiv R).symm u =
      (windingNumberHom u, birkhoffConst u, birkhoffPos u) := by rfl
end ReducedBirkhoff

section NonVacuityWitnesses
/-- Positive and negative `[Nontrivial]` witnesses for `posPrincipalUnits ℤ`. -/
theorem nontrivial_posPrincipalUnits_int :
    Nontrivial (posPrincipalUnits ℤ) ∧ singleUnit ℤ 1 ∉ posPrincipalUnits ℤ := by
  refine ⟨⟨⟨mkPosPrincipalUnit (1 + PowerSeries.X : ℤ⟦X⟧) (by simp), 1, fun h ↦ ?_⟩⟩,
    fun ⟨_, h0⟩ ↦ by simp at h0⟩
  have hc := congrArg (fun v : posPrincipalUnits ℤ ↦ ((v : ℤ⸨X⸩ˣ) : ℤ⸨X⸩).coeff 1) h
  simp [PowerSeries.coe_add, PowerSeries.coe_one] at hc

/-- Over `DualNumber ℤ`, `negNilpotentUnits (DualNumber ℤ)` is nontrivial (`1 + ε X⁻¹ ≠ 1`). -/
theorem nontrivial_negNilpotentUnits_dualNumber_int :
    Nontrivial (negNilpotentUnits (DualNumber ℤ)) := by
  let p : (DualNumber ℤ)⸨X⸩ := single (-1) (DualNumber.eps : DualNumber ℤ)
  have hp_nonneg (m : ℤ) (hm : 0 ≤ m) : p.coeff m = 0 := coeff_single_of_ne (by omega)
  have hp_nil (m : ℤ) (_ : m < 0) : IsNilpotent (p.coeff m) := by
    rcases eq_or_ne m (-1) with rfl | hm1
    · exact (show p.coeff (-1) = DualNumber.eps by simp [p]) ▸ ⟨2, DualNumber.eps_pow_two⟩
    · simp [p, coeff_single_of_ne hm1, IsNilpotent.zero]
  refine ⟨⟨mkNegNilpotentUnit p hp_nonneg hp_nil, 1, fun h ↦ ?_⟩⟩
  have hc := congrArg
    (fun v : negNilpotentUnits (DualNumber ℤ) ↦
      (((v : (DualNumber ℤ)⸨X⸩ˣ) : (DualNumber ℤ)⸨X⸩).coeff (-1)).snd) h
  simp [p] at hc
end NonVacuityWitnesses

end LaurentSeries
