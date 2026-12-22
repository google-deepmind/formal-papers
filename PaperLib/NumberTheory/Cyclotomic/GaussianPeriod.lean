module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.ZMod.UnitsCyclic

import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.RamificationInertia.HilbertTheory.Compositum

/-!
# General Gaussian Periods, Cyclic Cyclotomic Subfields, and Prime Splitting

For a prime $r$, $k \mid r - 1$, a level-$r$ cyclotomic extension $K/\mathbb{Q}$
(`IsCyclotomicExtension {r} ℚ K`), a primitive $r$-th root $\zeta \in K$, and a primitive root
$m \in (\mathbb{Z}/r\mathbb{Z})^\times$ ($\mathrm{ord}(m) = r - 1$), this module develops Gaussian
periods $\delta_k(r) = \sum_{j=0}^{(r-1)/k - 1} \zeta^{\widetilde{m^{jk}}}$ and their cyclic
degree-$k$ subfields $\mathbb{Q}(\delta_k(r)) \subseteq K$, proving integrality, primitive-root
independence, $\mathbb{Q}$-linear independence of $\{\zeta^{\widetilde{u}}\}_{u \in
(\mathbb{Z}/r\mathbb{Z})^\times}$, $\mathbb{Q}(\delta_k(r)) = K^{\langle \sigma^k \rangle}$,
$\mathrm{Tr}_{K/\mathbb{Q}(\delta_k(r))}(\zeta) = \delta_k(r)$,
$\mathrm{Gal}(\mathbb{Q}(\delta_k(r))/\mathbb{Q}) \simeq^*
\mathrm{Multiplicative}(\mathbb{Z}/k\mathbb{Z})$, the splitting criterion $q^{(r-1)/k} \equiv 1
\pmod r$, and concrete witnesses.

## Main declarations

- `ZMod.gaussianPeriod`, `ZMod.gaussianPeriodField`, `ZMod.isIntegral_gaussianPeriod`,
  `ZMod.gaussianPeriod_eq_sum_pow_natCast`, `ZMod.gaussianPeriod_eq_sum_zpowers`,
  `ZMod.gaussianPeriod_eq_sum_pow_eq_one`, `ZMod.gaussianPeriod_eq_of_orderOf_eq`.
- `ZMod.linearIndependent_pow_units_zmod`, `ZMod.aut_gaussianPeriod_eq_self_iff`,
  `ZMod.fixingSubgroup_gaussianPeriodField`, `ZMod.gaussianPeriodField_eq_fixedField`,
  `ZMod.algebraMap_trace_fixedField_zeta`, `ZMod.algebraMap_trace_gaussianPeriodField_zeta`,
  `ZMod.isGalois_gaussianPeriodField`, `ZMod.finrank_gaussianPeriodField`,
  `ZMod.finrank_gaussianPeriodField_top`, `ZMod.isCyclic_aut_gaussianPeriodField`,
  `ZMod.natCard_aut_gaussianPeriodField`, `ZMod.orderOf_restrictNormal_gaussianPeriodField`,
  `ZMod.gaussianPeriodFieldAutEquiv`.
- `ZMod.ncard_primesOver_gaussianPeriodField_iff_pow_eq_one`,
  `ZMod.ncard_primesOver_gaussianPeriodField_iff_exists_pow_eq`,
  `ZMod.gaussianPeriod_cyclotomicField_seven_witness`,
  `ZMod.gaussianPeriod_cyclotomicField_eleven_witness`,
  `ZMod.gaussianPeriod_cyclotomicField_seven_nonPrimitive_witness`.
-/

@[expose] public section

open scoped Finset NumberField Pointwise Polynomial
open IntermediateField IsCyclotomicExtension Polynomial

namespace ZMod

private lemma pow_mod_eq_pow {M : Type*} [Monoid M] {ζ : M} {r : ℕ} (hζ : ζ ^ r = 1) (n : ℕ) :
    ζ ^ (n % r) = ζ ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n r, pow_add, pow_mul, hζ, one_pow, one_mul]

section Definitions

/-- The **Gaussian period** $\delta_k(r) = \sum_{j=0}^{\lfloor (r - 1)/k \rfloor - 1}
\zeta^{\widetilde{m^{jk}}}$ for $\zeta \in R$, $r, k \in \mathbb{N}$, and
$m \in (\mathbb{Z}/r\mathbb{Z})^\times$. -/
def gaussianPeriod {R : Type*} [Semiring R] (ζ : R) (r k : ℕ) (m : (ZMod r)ˣ) : R :=
  ∑ j ∈ Finset.range ((r - 1) / k), ζ ^ ((m ^ (j * k) : (ZMod r)ˣ).val.val)

/-- Definitional unfolding of `ZMod.gaussianPeriod`. -/
theorem gaussianPeriod_def {R : Type*} [Semiring R] (ζ : R) (r k : ℕ) (m : (ZMod r)ˣ) :
    gaussianPeriod ζ r k m =
      ∑ j ∈ Finset.range ((r - 1) / k), ζ ^ ((m ^ (j * k) : (ZMod r)ˣ).val.val) := rfl

@[simp, grind =] theorem gaussianPeriod_zero_left {R : Type*} [Semiring R] (ζ : R) (k : ℕ)
    (m : (ZMod 0)ˣ) : gaussianPeriod ζ 0 k m = 0 := by simp [gaussianPeriod_def]

@[simp, grind =] theorem gaussianPeriod_one_left {R : Type*} [Semiring R] (ζ : R) (k : ℕ)
    (m : (ZMod 1)ˣ) : gaussianPeriod ζ 1 k m = 0 := by simp [gaussianPeriod_def]

@[simp, grind =] theorem gaussianPeriod_zero_mid {R : Type*} [Semiring R] (ζ : R) (r : ℕ)
    (m : (ZMod r)ˣ) : gaussianPeriod ζ r 0 m = 0 := by simp [gaussianPeriod_def]

/-- At $k = r - 1$ for $r > 1$, the Gaussian period collapses to $\zeta$. -/
@[simp, grind =] theorem gaussianPeriod_self_pred {R : Type*} [Semiring R] (ζ : R) {r : ℕ}
    (hr : 1 < r) (m : (ZMod r)ˣ) : gaussianPeriod ζ r (r - 1) m = ζ := by
  have : Fact (1 < r) := ⟨hr⟩; rw [gaussianPeriod_def, Nat.div_self (by omega)]; simp [ZMod.val_one]

/-- Any ring homomorphism commutes with `ZMod.gaussianPeriod`. -/
theorem map_gaussianPeriod {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (ζ : R)
    (r k : ℕ) (m : (ZMod r)ˣ) : f (gaussianPeriod ζ r k m) = gaussianPeriod (f ζ) r k m := by
  simp [gaussianPeriod_def, map_sum, map_pow]

/-- Natural-number exponent bridge when $\zeta^r = 1$ and $(u : \mathbb{Z}/r\mathbb{Z}) = m$. -/
theorem gaussianPeriod_eq_sum_pow_natCast {R : Type*} [Semiring R] {ζ : R} {r : ℕ}
    (hζ : ζ ^ r = 1) (k : ℕ) {m : ℕ} {u : (ZMod r)ˣ} (hu : (u : ZMod r) = (m : ZMod r)) :
    gaussianPeriod ζ r k u = ∑ j ∈ Finset.range ((r - 1) / k), ζ ^ (m ^ (j * k)) := by
  rw [gaussianPeriod_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Units.val_pow_eq_pow_val, hu, ← Nat.cast_pow, ZMod.val_natCast, pow_mod_eq_pow hζ]

/-- If $\zeta$ is integral over $\mathbb{Z}$, so is `ZMod.gaussianPeriod ζ r k m`. -/
theorem isIntegral_gaussianPeriod_of_isIntegral {R : Type*} [CommRing R] {ζ : R}
    (hζ : IsIntegral ℤ ζ) (r k : ℕ) (m : (ZMod r)ˣ) : IsIntegral ℤ (gaussianPeriod ζ r k m) := by
  rw [gaussianPeriod_def]; exact IsIntegral.sum _ fun _ _ ↦ hζ.pow _

/-- Every Gaussian period of a primitive $r$-th root ($r > 0$) is integral over $\mathbb{Z}$. -/
theorem isIntegral_gaussianPeriod {R : Type*} [CommRing R] {r : ℕ} (hr : 0 < r) {ζ : R}
    (hζ : IsPrimitiveRoot ζ r) (k : ℕ) (m : (ZMod r)ˣ) : IsIntegral ℤ (gaussianPeriod ζ r k m) :=
  isIntegral_gaussianPeriod_of_isIntegral (hζ.isIntegral hr) r k m

/-- The **Gaussian period intermediate field** $\mathbb{Q}(\delta_k(r)) \subseteq K$ generated over
$\mathbb{Q}$ by `ZMod.gaussianPeriod ζ r k m`. -/
noncomputable def gaussianPeriodField {K : Type*} [Field K] [Algebra ℚ K] (ζ : K) (r k : ℕ)
    (m : (ZMod r)ˣ) : IntermediateField ℚ K := IntermediateField.adjoin ℚ {gaussianPeriod ζ r k m}

/-- Definitional unfolding of `ZMod.gaussianPeriodField`. -/
theorem gaussianPeriodField_def {K : Type*} [Field K] [Algebra ℚ K] (ζ : K) (r k : ℕ)
    (m : (ZMod r)ˣ) :
    gaussianPeriodField ζ r k m = IntermediateField.adjoin ℚ {gaussianPeriod ζ r k m} := rfl

/-- `ZMod.gaussianPeriod ζ r k m` belongs to `ZMod.gaussianPeriodField ζ r k m`. -/
theorem gaussianPeriod_mem_gaussianPeriodField {K : Type*} [Field K] [Algebra ℚ K] (ζ : K)
    (r k : ℕ) (m : (ZMod r)ˣ) : gaussianPeriod ζ r k m ∈ gaussianPeriodField ζ r k m :=
  IntermediateField.mem_adjoin_simple_self ℚ (gaussianPeriod ζ r k m)

end Definitions

section PrimitiveRootCharacterization

/-- If $r$ is prime and $\mathrm{ord}(m \bmod r) = r - 1$, then $(m : \mathbb{Z}/r\mathbb{Z})$ is a
unit. -/
theorem isUnit_natCast_of_orderOf_eq_pred {r m : ℕ} [Fact r.Prime]
    (hm : orderOf (m : ZMod r) = r - 1) : IsUnit (m : ZMod r) := by
  refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
  rw [h0, orderOf_zero] at hm; have := (Fact.out : r.Prime).two_le; omega

/-- `(isUnit_natCast_of_orderOf_eq_pred hm).unit` has multiplicative order $r - 1$ in
$(\mathbb{Z}/r\mathbb{Z})^\times$. -/
theorem orderOf_unit_eq_pred_of_natCast {r m : ℕ} [Fact r.Prime]
    (hm : orderOf (m : ZMod r) = r - 1) :
    orderOf (isUnit_natCast_of_orderOf_eq_pred hm).unit = r - 1 := by
  rw [← orderOf_injective (Units.coeHom (ZMod r)) Units.coeHom_injective, Units.coeHom_apply,
    IsUnit.unit_spec, hm]

/-- For prime $r$, $m \in (\mathbb{Z}/r\mathbb{Z})^\times$ has order $r - 1$ iff it generates
$(\mathbb{Z}/r\mathbb{Z})^\times$. -/
theorem orderOf_eq_pred_iff_zpowers_eq_top {r : ℕ} [Fact r.Prime] (m : (ZMod r)ˣ) :
    orderOf m = r - 1 ↔ Subgroup.zpowers m = ⊤ := by
  have hcard : Nat.card (ZMod r)ˣ = r - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  rw [← hcard, ← Nat.card_zpowers]
  exact ⟨fun h ↦ Subgroup.eq_top_of_card_eq _ h, fun h ↦ by rw [h, Subgroup.card_top]⟩

/-- For prime $r$, $k \mid r - 1$, and primitive root $m \in (\mathbb{Z}/r\mathbb{Z})^\times$,
$\mathrm{ord}(m^k) = (r - 1) / k$. -/
theorem orderOf_pow_of_orderOf_eq_pred {r k : ℕ} [Fact r.Prime] (hk : k ∣ r - 1)
    {m : (ZMod r)ˣ} (hm : orderOf m = r - 1) : orderOf (m ^ k) = (r - 1) / k := by
  rw [orderOf_pow, hm, Nat.gcd_eq_right hk]

/-- For prime $r$, $k \mid r - 1$, and primitive root $m$, $u \in \langle m^k \rangle \iff
u^{(r - 1)/k} = 1$. -/
theorem mem_zpowers_pow_iff_pow_div_eq_one {r k : ℕ} [Fact r.Prime] (hk : k ∣ r - 1)
    {m : (ZMod r)ˣ} (hm : orderOf m = r - 1) (u : (ZMod r)ˣ) :
    u ∈ Subgroup.zpowers (m ^ k) ↔ u ^ ((r - 1) / k) = 1 := by
  have hr : r.Prime := Fact.out
  have hr1 : 0 < r - 1 := Nat.sub_pos_of_lt hr.one_lt
  have hord : orderOf (m ^ k) = (r - 1) / k := orderOf_pow_of_orderOf_eq_pred hk hm
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hord, pow_orderOf_eq_one,
      one_zpow]
  · obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp
      ((orderOf_eq_pred_iff_zpowers_eq_top m).mp hm ▸ Subgroup.mem_top u)
    have ha : ((orderOf m : ℕ) : ℤ) ∣ a * ((r - 1) / k : ℕ) := by
      rw [orderOf_dvd_iff_zpow_eq_one, zpow_mul, zpow_natCast]; exact hu
    rw [hm, show ((r - 1 : ℕ) : ℤ) = (k : ℤ) * ((r - 1) / k : ℕ) from
      by exact_mod_cast (Nat.mul_div_cancel' hk).symm] at ha
    have hdivpos : (0 : ℤ) < ((r - 1) / k : ℕ) :=
      by exact_mod_cast Nat.div_pos (Nat.le_of_dvd hr1 hk) (Nat.pos_of_dvd_of_pos hk hr1)
    obtain ⟨b, rfl⟩ := (mul_dvd_mul_iff_right hdivpos.ne').mp ha
    exact Subgroup.mem_zpowers_iff.mpr ⟨b, by rw [← zpow_natCast, ← zpow_mul]⟩

/-- For prime $r$ and $k \mid r - 1$, $u^{(r - 1)/k} = 1 \iff \exists v,\, v^k = u$ in
$(\mathbb{Z}/r\mathbb{Z})^\times$. -/
theorem pow_div_eq_one_iff_exists_pow_eq {r k : ℕ} [Fact r.Prime] (hk : k ∣ r - 1)
    (u : (ZMod r)ˣ) : u ^ ((r - 1) / k) = 1 ↔ ∃ v : (ZMod r)ˣ, v ^ k = u := by
  obtain ⟨m, hm⟩ := IsCyclic.exists_generator (α := (ZMod r)ˣ)
  have hm_ord : orderOf m = r - 1 :=
    (orderOf_eq_pred_iff_zpowers_eq_top m).mpr <| by ext x; simpa using hm x
  rw [← mem_zpowers_pow_iff_pow_div_eq_one hk hm_ord]
  refine ⟨fun hu ↦ ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    exact ⟨m ^ a, by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]⟩
  · rintro ⟨v, rfl⟩; obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hm v)
    exact Subgroup.mem_zpowers_iff.mpr
      ⟨a, by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]⟩

/-- For prime $r$, $k \mid r - 1$, and primitive root $m$, `gaussianPeriod ζ r k m` sums
$\zeta^{\widetilde{u}}$ over $\langle m^k \rangle$. -/
theorem gaussianPeriod_eq_sum_zpowers {R : Type*} [Semiring R] (ζ : R) {r k : ℕ} [Fact r.Prime]
    (hk : k ∣ r - 1) {m : (ZMod r)ˣ} (hm : orderOf m = r - 1) :
    gaussianPeriod ζ r k m =
      ∑ u : Subgroup.zpowers (m ^ k), ζ ^ ((u : (ZMod r)ˣ) : ZMod r).val := by
  have hord : orderOf (m ^ k) = (r - 1) / k := orderOf_pow_of_orderOf_eq_pred hk hm
  rw [gaussianPeriod_def]
  refine Finset.sum_bij
    (fun j _ ↦ ⟨m ^ (j * k), Subgroup.mem_zpowers_iff.mpr
      ⟨(j : ℤ), by rw [zpow_natCast, ← pow_mul, mul_comm]⟩⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i hi j hj hij ↦ pow_injOn_Iio_orderOf (hord.symm ▸ Finset.mem_range.mp hi)
      (hord.symm ▸ Finset.mem_range.mp hj)
      (by simpa [pow_mul, mul_comm] using congrArg Subtype.val hij))
    ?_ (fun _ _ ↦ rfl)
  rintro ⟨u, hu⟩ _; obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  have hpos : 0 < orderOf (m ^ k) := orderOf_pos (m ^ k)
  have hnn : 0 ≤ a % (orderOf (m ^ k) : ℤ) := Int.emod_nonneg a (Nat.cast_ne_zero.mpr hpos.ne')
  refine ⟨(a % (orderOf (m ^ k) : ℤ)).toNat, Finset.mem_range.mpr ?_, Subtype.ext ?_⟩
  · rw [← hord]; exact (Int.toNat_lt hnn).mpr (Int.emod_lt_of_pos a (Nat.cast_pos.mpr hpos))
  · dsimp only; rw [mul_comm, pow_mul, ← zpow_natCast, Int.toNat_of_nonneg hnn, zpow_mod_orderOf]

/-- For prime $r$, $k \mid r - 1$, and primitive root $m$, `gaussianPeriod ζ r k m` sums over
$\{u \in (\mathbb{Z}/r\mathbb{Z})^\times : u^{(r - 1)/k} = 1\}$. -/
theorem gaussianPeriod_eq_sum_pow_eq_one {R : Type*} [Semiring R] (ζ : R) {r k : ℕ} [Fact r.Prime]
    (hk : k ∣ r - 1) {m : (ZMod r)ˣ} (hm : orderOf m = r - 1) :
    gaussianPeriod ζ r k m =
      ∑ u ∈ Finset.univ.filter (fun u : (ZMod r)ˣ ↦ u ^ ((r - 1) / k) = 1),
        ζ ^ (u : ZMod r).val := by
  rw [gaussianPeriod_eq_sum_zpowers ζ hk hm]
  exact Finset.sum_bij (fun u _ ↦ (u : (ZMod r)ˣ))
    (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (mem_zpowers_pow_iff_pow_div_eq_one hk hm u.val).mp u.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun u hu ↦ ⟨⟨u, (mem_zpowers_pow_iff_pow_div_eq_one hk hm u).mpr (Finset.mem_filter.mp hu).2⟩,
      Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- **Primitive-root independence of Gaussian periods** for prime $r$ and $k \mid r - 1$. -/
theorem gaussianPeriod_eq_of_orderOf_eq {R : Type*} [Semiring R] (ζ : R) {r k : ℕ} [Fact r.Prime]
    (hk : k ∣ r - 1) {m₁ m₂ : (ZMod r)ˣ} (hm₁ : orderOf m₁ = r - 1) (hm₂ : orderOf m₂ = r - 1) :
    gaussianPeriod ζ r k m₁ = gaussianPeriod ζ r k m₂ := by
  rw [gaussianPeriod_eq_sum_pow_eq_one ζ hk hm₁, gaussianPeriod_eq_sum_pow_eq_one ζ hk hm₂]

/-- **Primitive-root independence of Gaussian period fields** for prime $r$ and $k \mid r - 1$. -/
theorem gaussianPeriodField_eq_of_orderOf_eq {K : Type*} [Field K] [Algebra ℚ K] (ζ : K)
    {r k : ℕ} [Fact r.Prime] (hk : k ∣ r - 1) {m₁ m₂ : (ZMod r)ˣ} (hm₁ : orderOf m₁ = r - 1)
    (hm₂ : orderOf m₂ = r - 1) : gaussianPeriodField ζ r k m₁ = gaussianPeriodField ζ r k m₂ := by
  rw [gaussianPeriodField_def, gaussianPeriodField_def,
    gaussianPeriod_eq_of_orderOf_eq ζ hk hm₁ hm₂]

private lemma val_unit_ne_zero {r : ℕ} [Fact r.Prime] (u : (ZMod r)ˣ) : (u : ZMod r).val ≠ 0 :=
  fun h ↦ u.ne_zero ((ZMod.val_eq_zero _).mp h)

/-- At $k = 1$ for prime $r$, primitive $r$-th root $\zeta$ in an integral domain $R$, and primitive
root $m \in (\mathbb{Z}/r\mathbb{Z})^\times$, `gaussianPeriod ζ r 1 m = -1`. -/
theorem gaussianPeriod_one_mid {R : Type*} [CommRing R] [IsDomain R] {r : ℕ} [Fact r.Prime]
    {ζ : R} (hζ : IsPrimitiveRoot ζ r) {m : (ZMod r)ˣ} (hm : orderOf m = r - 1) :
    gaussianPeriod ζ r 1 m = -1 := by
  have hr : r.Prime := Fact.out
  rw [gaussianPeriod_eq_sum_pow_eq_one ζ (one_dvd _) hm, Nat.div_one]
  have hfilt : Finset.univ.filter (fun u : (ZMod r)ˣ ↦ u ^ (r - 1) = 1) = Finset.univ := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [show r - 1 = Fintype.card (ZMod r)ˣ by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hr]]; exact pow_card_eq_one (x := u)
  rw [hfilt]
  have hgeom := hζ.geom_sum_eq_zero hr.one_lt
  rw [show r = (r - 1) + 1 by have := hr.two_le; omega, Finset.sum_range_succ', pow_zero] at hgeom
  have hbij : ∑ u : (ZMod r)ˣ, ζ ^ (u : ZMod r).val = ∑ k ∈ Finset.range (r - 1), ζ ^ (k + 1) := by
    refine Finset.sum_bij (fun u _ ↦ (u : ZMod r).val - 1) (fun u _ ↦ ?_) ?_ ?_ ?_
    · have := ZMod.val_lt (u : ZMod r); have := val_unit_ne_zero u
      exact Finset.mem_range.mpr (by omega)
    · intro u _ v _ huv; have := val_unit_ne_zero u; have := val_unit_ne_zero v
      exact Units.ext (ZMod.val_injective r (by omega))
    · intro j hj; have hj' : j + 1 < r := by have := Finset.mem_range.mp hj; omega
      exact ⟨Units.mk0 ((j + 1 : ℕ) : ZMod r) (fun h0 ↦ Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j)
        hj' ((ZMod.natCast_eq_zero_iff (j + 1) r).mp h0)), Finset.mem_univ _, by
        simp only [Units.val_mk0, ZMod.val_natCast_of_lt hj', Nat.add_sub_cancel]⟩
    · intro u _; rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero (val_unit_ne_zero u))]
  rw [hbij]; linear_combination hgeom

end PrimitiveRootCharacterization

section LinearIndependenceAndGalois

variable {r k : ℕ} [Fact r.Prime] {K : Type*} [Field K] [CharZero K]
  [IsCyclotomicExtension {r} ℚ K] {ζ : K} {m : (ZMod r)ˣ}

/-- For prime $r$, `IsCyclotomicExtension {r} ℚ K`, and primitive $r$-th root $\zeta \in K$, the
nonzero powers `fun u : (ZMod r)ˣ ↦ ζ ^ (u : ZMod r).val` are $\mathbb{Q}$-linearly independent. -/
theorem linearIndependent_pow_units_zmod (hζ : IsPrimitiveRoot ζ r) :
    LinearIndependent ℚ (fun u : (ZMod r)ˣ ↦ ζ ^ (u : ZMod r).val) := by
  have hr : r.Prime := Fact.out
  have : NeZero (r : K) := ⟨Nat.cast_ne_zero.mpr hr.ne_zero⟩
  let pb := hζ.powerBasis ℚ
  have hdim : pb.dim = r - 1 := by
    rw [hζ.powerBasis_dim ℚ,
      ← hζ.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hr.pos),
      Polynomial.natDegree_cyclotomic, Nat.totient_prime hr]
  have hmul : LinearIndependent ℚ (fun i : Fin pb.dim ↦ ζ ^ ((i : ℕ) + 1)) := by
    have hlin := pb.basis.linearIndependent.map' (LinearMap.mulLeft ℚ ζ)
      (LinearMap.ker_eq_bot.mpr fun _ _ hab ↦ mul_left_cancel₀ (hζ.ne_zero hr.ne_zero) hab)
    have heq : (fun i : Fin pb.dim ↦ ζ ^ ((i : ℕ) + 1)) = LinearMap.mulLeft ℚ ζ ∘ pb.basis :=
      funext fun i ↦ by simp [pb, PowerBasis.coe_basis, pow_succ']
    exact heq ▸ hlin
  let f : (ZMod r)ˣ → Fin pb.dim := fun u ↦ ⟨(u : ZMod r).val - 1, by
    have := ZMod.val_lt (u : ZMod r); have := val_unit_ne_zero u; omega⟩
  have hf : Function.Injective f := fun u v huv ↦ by
    have hval : (u : ZMod r).val - 1 = (v : ZMod r).val - 1 := congrArg Fin.val huv
    have := val_unit_ne_zero u; have := val_unit_ne_zero v
    exact Units.ext (ZMod.val_injective r (by omega))
  have heq : (fun u : (ZMod r)ˣ ↦ ζ ^ (u : ZMod r).val) =
      (fun i : Fin pb.dim ↦ ζ ^ ((i : ℕ) + 1)) ∘ f :=
    funext fun u ↦ by simp [f, Nat.sub_add_cancel (Nat.pos_of_ne_zero (val_unit_ne_zero u))]
  exact heq ▸ hmul.comp f hf

private lemma pow_val_mul_eq {M : Type*} [Monoid M] {z : M} (hz : z ^ r = 1) (u v : (ZMod r)ˣ) :
    (z ^ (u : ZMod r).val) ^ (v : ZMod r).val = z ^ ((v * u : (ZMod r)ˣ) : ZMod r).val := by
  rw [← pow_mul, mul_comm (u : ZMod r).val, Units.val_mul, ZMod.val_mul, pow_mod_eq_pow hz]

private lemma isGalois_congr_rat {E : Type*} [Field E] {a₁ a₂ : Algebra ℚ E}
    (h : @IsGalois ℚ _ E _ a₁) : @IsGalois ℚ _ E _ a₂ := by
  obtain rfl : a₁ = a₂ := Subsingleton.elim _ _; exact h

/-- **Galois stabilizer of a Gaussian period**: $\tau \in \mathrm{Gal}(K/\mathbb{Q})$ fixes
`gaussianPeriod ζ r k m` iff $\tau \in \langle \sigma^k \rangle$. -/
theorem aut_gaussianPeriod_eq_self_iff (hk : k ∣ r - 1) (hζ : IsPrimitiveRoot ζ r)
    (hm : orderOf m = r - 1) (τ : Gal(K/ℚ)) :
    τ (gaussianPeriod ζ r k m) = gaussianPeriod ζ r k m ↔
      τ ∈ Subgroup.zpowers (((autEquivPow K
        (Polynomial.cyclotomic.irreducible_rat (Fact.out : r.Prime).pos)).symm m) ^ k) := by
  have hirr := Polynomial.cyclotomic.irreducible_rat (Fact.out : r.Prime).pos
  let χ := autEquivPow K hirr
  set v : (ZMod r)ˣ := χ τ with hv_def
  let d : ℕ := (r - 1) / k
  have hmem_zpow : τ ∈ Subgroup.zpowers ((χ.symm m) ^ k) ↔ v ^ d = 1 := by
    have hmap : Subgroup.map χ.symm.toMonoidHom (Subgroup.zpowers (m ^ k)) =
        Subgroup.zpowers ((χ.symm m) ^ k) := by
      rw [MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, map_pow]
    rw [← mem_zpowers_pow_iff_pow_div_eq_one hk hm v, ← hmap, Subgroup.mem_map_equiv,
      MulEquiv.symm_symm]
  rw [hmem_zpow]
  have hgp : gaussianPeriod ζ r k m =
      ∑ u : (ZMod r)ˣ, (if u ^ d = 1 then (1 : ℚ) else 0) • ζ ^ (u : ZMod r).val := by
    rw [gaussianPeriod_eq_sum_pow_eq_one ζ hk hm]
    simp only [ite_smul, one_smul, zero_smul, ← Finset.sum_filter, d]
  have hτgp : τ (gaussianPeriod ζ r k m) =
      ∑ w : (ZMod r)ˣ, (if (v⁻¹ * w) ^ d = 1 then (1 : ℚ) else 0) • ζ ^ (w : ZMod r).val := by
    rw [gaussianPeriod_eq_sum_pow_eq_one ζ hk hm, map_sum]
    simp only [ite_smul, one_smul, zero_smul, ← Finset.sum_filter, d]
    refine Finset.sum_bij (fun u _ ↦ v * u)
      (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [mul_inv_cancel_left] using (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun w hw ↦ ⟨v⁻¹ * w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hw).2⟩, mul_inv_cancel_left v w⟩) fun u _ ↦ ?_
    have hpow : (ζ ^ (u : ZMod r).val) ^ r = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [autEquivPow_apply_of_pow_eq_one K hirr τ hpow, ← hv_def, pow_val_mul_eq hζ.pow_eq_one u v]
  refine ⟨fun hfix ↦ ?_, fun hv1 ↦ ?_⟩
  · rw [hτgp, hgp] at hfix
    let c : (ZMod r)ˣ → ℚ :=
      fun w ↦ (if (v⁻¹ * w) ^ d = 1 then 1 else 0) - (if w ^ d = 1 then 1 else 0)
    have hsub : ∑ w ∈ (Finset.univ : Finset (ZMod r)ˣ), c w • ζ ^ (w : ZMod r).val = 0 := by
      simp_rw [c, sub_smul, Finset.sum_sub_distrib, hfix, sub_self]
    have hli0 : LinearIndependent ℚ (fun u : (ZMod r)ˣ ↦ ζ ^ (u : ZMod r).val) :=
      linearIndependent_pow_units_zmod hζ
    have hzero : c 1 = 0 :=
      linearIndependent_iff'.mp hli0 Finset.univ c hsub 1 (Finset.mem_univ 1)
    by_contra hv1; simp [c, hv1] at hzero
  · rw [hτgp, hgp]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hiff : (v⁻¹ * w) ^ d = 1 ↔ w ^ d = 1 := by rw [mul_pow, inv_pow, hv1, inv_one, one_mul]
    simp [hiff]

/-- The fixing subgroup of `ZMod.gaussianPeriodField ζ r k m` in $\mathrm{Gal}(K/\mathbb{Q})$ is
$\langle \sigma^k \rangle$. -/
theorem fixingSubgroup_gaussianPeriodField (hk : k ∣ r - 1) (hζ : IsPrimitiveRoot ζ r)
    (hm : orderOf m = r - 1) :
    (gaussianPeriodField ζ r k m).fixingSubgroup = Subgroup.zpowers
      (((autEquivPow K (Polynomial.cyclotomic.irreducible_rat (Fact.out : r.Prime).pos)).symm
        m) ^ k) := by
  ext τ; rw [gaussianPeriodField_def, IntermediateField.mem_fixingSubgroup_iff]
  simp only [← AlgEquiv.smul_def, IntermediateField.forall_mem_adjoin_smul_eq_self_iff,
    Set.mem_singleton_iff, forall_eq]
  exact aut_gaussianPeriod_eq_self_iff hk hζ hm τ

/-- **Fixed-field theorem for Gaussian periods**: `ZMod.gaussianPeriodField ζ r k m` equals the
fixed field $K^{\langle \sigma^k \rangle}$. -/
theorem gaussianPeriodField_eq_fixedField (hk : k ∣ r - 1) (hζ : IsPrimitiveRoot ζ r)
    (hm : orderOf m = r - 1) :
    gaussianPeriodField ζ r k m = IntermediateField.fixedField (Subgroup.zpowers
      (((autEquivPow K (Polynomial.cyclotomic.irreducible_rat (Fact.out : r.Prime).pos)).symm
        m) ^ k)) := by
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {r} ℚ K
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {r} ℚ K
  rw [← fixingSubgroup_gaussianPeriodField hk hζ hm, IsGalois.fixedField_fixingSubgroup]

/-- **Relative trace from $K$ to $K^{\langle \sigma^k \rangle}$**:
$\mathrm{Tr}_{K/K^{\langle \sigma^k \rangle}}(\zeta) = \delta_k(r)$ inside $K$. -/
theorem algebraMap_trace_fixedField_zeta (hk : k ∣ r - 1) (hζ : IsPrimitiveRoot ζ r)
    (hm : orderOf m = r - 1) :
    let σ :=
      (autEquivPow K (Polynomial.cyclotomic.irreducible_rat (Fact.out : r.Prime).pos)).symm m
    algebraMap (IntermediateField.fixedField (Subgroup.zpowers (σ ^ k))) K
      (Algebra.trace (IntermediateField.fixedField (Subgroup.zpowers (σ ^ k))) K ζ) =
      gaussianPeriod ζ r k m := by
  intro σ
  have hirr := Polynomial.cyclotomic.irreducible_rat (Fact.out : r.Prime).pos
  let χ := autEquivPow K hirr
  let H : Subgroup Gal(K/ℚ) := Subgroup.zpowers (σ ^ k)
  let F := IntermediateField.fixedField H
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {r} ℚ K
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {r} ℚ K
  have : FiniteDimensional F K := Module.Finite.right ℚ F K
  have : IsGalois F K := IsGalois.tower_top_of_isGalois ℚ F K
  rw [trace_eq_sum_automorphisms, gaussianPeriod_eq_sum_zpowers ζ hk hm]
  let e : Gal(K/F) ≃* Subgroup.zpowers (m ^ k) :=
    F.fixingSubgroupEquiv.symm.trans <|
      (MulEquiv.subgroupCongr (IntermediateField.fixingSubgroup_fixedField H)).trans <|
        (χ.subgroupMap H).trans <| MulEquiv.subgroupCongr <| by
          rw [show H = Subgroup.zpowers (σ ^ k) from rfl, MonoidHom.map_zpowers, map_pow]
          simp [σ, χ]
  refine Finset.sum_bij (fun τ _ ↦ e τ) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ e.injective h) (fun u _ ↦ ⟨e.symm u, Finset.mem_univ _, e.apply_symm_apply u⟩)
    fun τ _ ↦ ?_
  have hτ := autEquivPow_apply_of_pow_eq_one K hirr (F.fixingSubgroupEquiv.symm τ).val hζ.pow_eq_one
  rwa [IntermediateField.coe_fixingSubgroupEquiv_symm_apply] at hτ

/-- **Relative trace from $K$ to `ZMod.gaussianPeriodField ζ r k m`**:
$\mathrm{Tr}_{K/\mathbb{Q}(\delta_k(r))}(\zeta) = \delta_k(r)$ inside $K$. -/
theorem algebraMap_trace_gaussianPeriodField_zeta (hk : k ∣ r - 1) (hζ : IsPrimitiveRoot ζ r)
    (hm : orderOf m = r - 1) :
    algebraMap (gaussianPeriodField ζ r k m) K
      (Algebra.trace (gaussianPeriodField ζ r k m) K ζ) = gaussianPeriod ζ r k m :=
  gaussianPeriodField_eq_fixedField hk hζ hm ▸ algebraMap_trace_fixedField_zeta hk hζ hm

/-- The Gaussian period subfield $\mathbb{Q}(\delta_k(r))/\mathbb{Q}$ is Galois. -/
theorem isGalois_gaussianPeriodField (hk : k ∣ r - 1) (hζ : IsPrimitiveRoot ζ r)
    (hm : orderOf m = r - 1) : IsGalois ℚ (gaussianPeriodField ζ r k m) := by
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {r} ℚ K
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {r} ℚ K
  let χ := autEquivPow K (Polynomial.cyclotomic.irreducible_rat (Fact.out : r.Prime).pos)
  have : (gaussianPeriodField ζ r k m).fixingSubgroup.Normal := ⟨fun g hg x ↦ by
    have : x * g * x⁻¹ = g := by
      rw [show x * g = g * x from χ.injective (by rw [map_mul, map_mul, mul_comm]),
        mul_assoc, mul_inv_cancel, mul_one]
    rwa [this]⟩
  rw [gaussianPeriodField_eq_fixedField hk hζ hm, ← fixingSubgroup_gaussianPeriodField hk hζ hm]
  exact isGalois_congr_rat
    (IsGalois.of_fixedField_normal_subgroup (gaussianPeriodField ζ r k m).fixingSubgroup)

/-- The relative degree $[K : \mathbb{Q}(\delta_k(r))]$ equals $(r - 1)/k$. -/
theorem finrank_gaussianPeriodField_top (hk : k ∣ r - 1) (hζ : IsPrimitiveRoot ζ r)
    (hm : orderOf m = r - 1) : Module.finrank (gaussianPeriodField ζ r k m) K = (r - 1) / k := by
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {r} ℚ K
  let χ := autEquivPow K (Polynomial.cyclotomic.irreducible_rat (Fact.out : r.Prime).pos)
  rw [gaussianPeriodField_eq_fixedField hk hζ hm, IntermediateField.finrank_fixedField_eq_card,
    Nat.card_zpowers, orderOf_pow, ← orderOf_injective χ.toMonoidHom χ.injective,
    MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, hm, Nat.gcd_eq_right hk]

/-- **Degree of the Gaussian period subfield**: $[\mathbb{Q}(\delta_k(r)) : \mathbb{Q}] = k$. -/
theorem finrank_gaussianPeriodField (hk : k ∣ r - 1) (hζ : IsPrimitiveRoot ζ r)
    (hm : orderOf m = r - 1) : Module.finrank ℚ (gaussianPeriodField ζ r k m) = k := by
  have hr : r.Prime := Fact.out
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {r} ℚ K
  have hmul := Module.finrank_mul_finrank ℚ (gaussianPeriodField ζ r k m) K
  rw [IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat hr.pos),
    Nat.totient_prime hr, finrank_gaussianPeriodField_top hk hζ hm] at hmul
  have hdiv : 0 < (r - 1) / k := Nat.div_pos
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hk)
    (Nat.pos_of_dvd_of_pos hk (Nat.sub_pos_of_lt hr.one_lt))
  exact Nat.eq_of_mul_eq_mul_right hdiv (hmul.trans (Nat.mul_div_cancel' hk).symm)

/-- The Galois group $\mathrm{Gal}(\mathbb{Q}(\delta_k(r))/\mathbb{Q})$ has cardinality $k$. -/
theorem natCard_aut_gaussianPeriodField (hk : k ∣ r - 1) (hζ : IsPrimitiveRoot ζ r)
    (hm : orderOf m = r - 1) :
    Nat.card (gaussianPeriodField ζ r k m ≃ₐ[ℚ] gaussianPeriodField ζ r k m) = k := by
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {r} ℚ K
  have : FiniteDimensional ℚ (gaussianPeriodField ζ r k m) :=
    Module.Finite.left ℚ (gaussianPeriodField ζ r k m) K
  have : IsGalois ℚ (gaussianPeriodField ζ r k m) := isGalois_gaussianPeriodField hk hζ hm
  rw [IsGalois.card_aut_eq_finrank, finrank_gaussianPeriodField hk hζ hm]

/-- The restricted automorphism $\sigma|_{\mathbb{Q}(\delta_k(r))}$ has exact order $k$. -/
theorem orderOf_restrictNormal_gaussianPeriodField (hk : k ∣ r - 1) (hζ : IsPrimitiveRoot ζ r)
    (hm : orderOf m = r - 1) [Normal ℚ (gaussianPeriodField ζ r k m)] :
    orderOf (((autEquivPow K (Polynomial.cyclotomic.irreducible_rat
      (Fact.out : r.Prime).pos)).symm m).restrictNormal (gaussianPeriodField ζ r k m)) = k := by
  have hr : r.Prime := Fact.out
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hk (Nat.sub_pos_of_lt hr.one_lt)
  let χ := autEquivPow K (Polynomial.cyclotomic.irreducible_rat hr.pos)
  let σ := χ.symm m
  have hpow_eq_one : ∀ n : ℕ, (σ.restrictNormal (gaussianPeriodField ζ r k m)) ^ n = 1 ↔ k ∣ n := by
    intro n
    change ((AlgEquiv.restrictNormalHom (gaussianPeriodField ζ r k m)) σ) ^ n = 1 ↔ k ∣ n
    rw [← map_pow]
    change (σ ^ n).restrictNormal (gaussianPeriodField ζ r k m) = 1 ↔ k ∣ n
    rw [AlgEquiv.restrictNormal_eq_one_iff, ← IntermediateField.mem_fixingSubgroup_iff,
      fixingSubgroup_gaussianPeriodField hk hζ hm]
    have hmap : Subgroup.map χ.symm.toMonoidHom (Subgroup.zpowers (m ^ k)) =
        Subgroup.zpowers (σ ^ k) := by
      rw [MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, map_pow]
    rw [← hmap, show σ = χ.symm m from rfl, ← map_pow, Subgroup.mem_map_equiv,
      MulEquiv.symm_apply_apply, mem_zpowers_pow_iff_pow_div_eq_one hk hm, ← pow_mul,
      ← orderOf_dvd_iff_pow_eq_one, hm]
    have hdiv : 0 < (r - 1) / k := Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hk) hk0
    nth_rw 1 [← Nat.mul_div_cancel' hk]; exact Nat.mul_dvd_mul_iff_right hdiv
  dsimp only [σ, χ] at hpow_eq_one; rw [orderOf_eq_iff hk0]
  exact ⟨(hpow_eq_one k).mpr dvd_rfl, fun d hd h0 h ↦
    Nat.not_dvd_of_pos_of_lt h0 hd ((hpow_eq_one d).mp h)⟩

/-- The restricted automorphism $\sigma|_{\mathbb{Q}(\delta_k(r))}$ generates
$\mathrm{Gal}(\mathbb{Q}(\delta_k(r))/\mathbb{Q})$. -/
theorem zpowers_restrictNormal_gaussianPeriodField (hk : k ∣ r - 1) (hζ : IsPrimitiveRoot ζ r)
    (hm : orderOf m = r - 1) [Normal ℚ (gaussianPeriodField ζ r k m)] :
    Subgroup.zpowers (((autEquivPow K (Polynomial.cyclotomic.irreducible_rat
      (Fact.out : r.Prime).pos)).symm m).restrictNormal (gaussianPeriodField ζ r k m)) = ⊤ := by
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {r} ℚ K
  have : FiniteDimensional ℚ (gaussianPeriodField ζ r k m) :=
    Module.Finite.left ℚ (gaussianPeriodField ζ r k m) K
  have : IsGalois ℚ (gaussianPeriodField ζ r k m) := isGalois_gaussianPeriodField hk hζ hm
  exact Subgroup.eq_top_of_card_eq _ <| by
    rw [Nat.card_zpowers, orderOf_restrictNormal_gaussianPeriodField hk hζ hm,
      natCard_aut_gaussianPeriodField hk hζ hm]

/-- **Cyclic $C_k$-extension theorem**: $\mathrm{Gal}(\mathbb{Q}(\delta_k(r))/\mathbb{Q})$ is
cyclic (of order $k$). -/
theorem isCyclic_aut_gaussianPeriodField (hk : k ∣ r - 1) (hζ : IsPrimitiveRoot ζ r)
    (hm : orderOf m = r - 1) :
    IsCyclic (gaussianPeriodField ζ r k m ≃ₐ[ℚ] gaussianPeriodField ζ r k m) := by
  have : Normal ℚ (gaussianPeriodField ζ r k m) :=
    (isGalois_gaussianPeriodField hk hζ hm).to_normal
  exact ⟨((autEquivPow K (Polynomial.cyclotomic.irreducible_rat
    (Fact.out : r.Prime).pos)).symm m).restrictNormal (gaussianPeriodField ζ r k m), fun g ↦
    Subgroup.mem_zpowers_iff.mp
      (zpowers_restrictNormal_gaussianPeriodField hk hζ hm ▸ Subgroup.mem_top g)⟩

/-- Explicit group isomorphism $\mathrm{Gal}(\mathbb{Q}(\delta_k(r))/\mathbb{Q}) \simeq^*
\mathrm{Multiplicative}(\mathbb{Z}/k\mathbb{Z})$ whose inverse sends $a \bmod k$ to
$(\sigma|_{\mathbb{Q}(\delta_k(r))})^{\widetilde{a}}$. -/
noncomputable def gaussianPeriodFieldAutEquiv (hk : k ∣ r - 1) (hζ : IsPrimitiveRoot ζ r)
    (hm : orderOf m = r - 1) :
    (gaussianPeriodField ζ r k m ≃ₐ[ℚ] gaussianPeriodField ζ r k m) ≃* Multiplicative (ZMod k) :=
  let hr : r.Prime := Fact.out
  let _ : NeZero k := ⟨(Nat.pos_of_dvd_of_pos hk (Nat.sub_pos_of_lt hr.one_lt)).ne'⟩
  let _ : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {r} ℚ K
  let _ : FiniteDimensional ℚ (gaussianPeriodField ζ r k m) :=
    Module.Finite.left ℚ (gaussianPeriodField ζ r k m) K
  let _ : Normal ℚ (gaussianPeriodField ζ r k m) :=
    (isGalois_gaussianPeriodField hk hζ hm).to_normal
  let τ := ((autEquivPow K (Polynomial.cyclotomic.irreducible_rat hr.pos)).symm m).restrictNormal
    (gaussianPeriodField ζ r k m)
  let hord : orderOf τ = k := orderOf_restrictNormal_gaussianPeriodField hk hζ hm
  let hτk : τ ^ k = 1 := (congrArg (fun n ↦ τ ^ n = 1) hord).mp (pow_orderOf_eq_one τ)
  let f : Multiplicative (ZMod k) →*
      (gaussianPeriodField ζ r k m ≃ₐ[ℚ] gaussianPeriodField ζ r k m) :=
    { toFun := fun x ↦ τ ^ (Multiplicative.toAdd x).val, map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [toAdd_mul, ZMod.val_add, ← pow_add]; exact pow_mod_eq_pow hτk _ }
  have hbij : Function.Bijective f := by
    have hinj : Function.Injective f := fun x y hxy ↦
      Multiplicative.toAdd.injective <| ZMod.val_injective k <| pow_injOn_Iio_orderOf
        (hord.symm ▸ ZMod.val_lt (Multiplicative.toAdd x))
        (hord.symm ▸ ZMod.val_lt (Multiplicative.toAdd y)) hxy
    let _ := Fintype.ofFinite (gaussianPeriodField ζ r k m ≃ₐ[ℚ] gaussianPeriodField ζ r k m)
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      natCard_aut_gaussianPeriodField hk hζ hm, Nat.card_eq_fintype_card,
      Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  (MulEquiv.ofBijective f hbij).symm

@[simp, grind =]
theorem gaussianPeriodFieldAutEquiv_symm_apply (hk : k ∣ r - 1) (hζ : IsPrimitiveRoot ζ r)
    (hm : orderOf m = r - 1) [Normal ℚ (gaussianPeriodField ζ r k m)]
    (a : Multiplicative (ZMod k)) :
    (gaussianPeriodFieldAutEquiv hk hζ hm).symm a =
      (((autEquivPow K (Polynomial.cyclotomic.irreducible_rat (Fact.out : r.Prime).pos)).symm
        m).restrictNormal (gaussianPeriodField ζ r k m)) ^ (Multiplicative.toAdd a).val := rfl

@[simp, grind =]
theorem gaussianPeriodFieldAutEquiv_restrictNormal (hk : k ∣ r - 1) (hζ : IsPrimitiveRoot ζ r)
    (hm : orderOf m = r - 1) [Normal ℚ (gaussianPeriodField ζ r k m)] :
    gaussianPeriodFieldAutEquiv hk hζ hm
      (((autEquivPow K (Polynomial.cyclotomic.irreducible_rat (Fact.out : r.Prime).pos)).symm
        m).restrictNormal (gaussianPeriodField ζ r k m)) =
      Multiplicative.ofAdd (1 : ZMod k) := by
  have hr : r.Prime := Fact.out
  have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hk (Nat.sub_pos_of_lt hr.one_lt)
  rw [← MulEquiv.eq_symm_apply, gaussianPeriodFieldAutEquiv_symm_apply, toAdd_ofAdd]
  by_cases hk1 : k = 1
  · subst hk1; have hord := orderOf_restrictNormal_gaussianPeriodField hk hζ hm
    rw [orderOf_eq_one_iff] at hord; simp [hord]
  · have : Fact (1 < k) := ⟨by omega⟩
    rw [ZMod.val_one, pow_one]

end LinearIndependenceAndGalois

section PrimeSplitting

variable {r k q : ℕ} [Fact r.Prime] [Fact q.Prime] {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {r} ℚ K] {ζ : K} {m : (ZMod r)ˣ}

/-- **Prime splitting criterion in Gaussian period fields**: a rational prime $q \ne r$ splits
completely in $\mathbb{Q}(\delta_k(r))$ iff $q^{(r - 1)/k} \equiv 1 \pmod r$. -/
theorem ncard_primesOver_gaussianPeriodField_iff_pow_eq_one (hk : k ∣ r - 1)
    (hζ : IsPrimitiveRoot ζ r) (hm : orderOf m = r - 1) (hqr : q ≠ r) :
    ((Ideal.span {(q : ℤ)}).primesOver (𝓞 (gaussianPeriodField ζ r k m))).ncard = k ↔
      (q : ZMod r) ^ ((r - 1) / k) = 1 := by
  have hr : r.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {r} ℚ K
  have hcop : q.Coprime r :=
    hq.coprime_iff_not_dvd.mpr fun h ↦ hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp h)
  have hirr := Polynomial.cyclotomic.irreducible_rat hr.pos
  let H : Subgroup Gal(K/ℚ) := Subgroup.zpowers (((autEquivPow K hirr).symm m) ^ k)
  have hfield : gaussianPeriodField ζ r k m = IntermediateField.fixedField H :=
    gaussianPeriodField_eq_fixedField hk hζ hm
  have hdeg : Module.finrank ℤ (𝓞 (IntermediateField.fixedField H)) = k := by
    rw [NumberField.RingOfIntegers.rank, ← hfield, finrank_gaussianPeriodField hk hζ hm]
  have : (Ideal.span {(q : ℤ)} : Ideal ℤ).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
  have hsplit := Ideal.ncard_primesOver_eq_finrank_iff_forall_stabilizer_le_of_isIntegralClosure
    (A := ℤ) (K := ℚ) (M := K) (B := 𝓞 K) H (𝓞 (IntermediateField.fixedField H))
    (Ideal.span {(q : ℤ)})
  rw [hdeg] at hsplit; rw [hfield, hsplit]
  let uq : (ZMod r)ˣ := ZMod.unitOfCoprime q hcop
  have hpow_iff : (q : ZMod r) ^ ((r - 1) / k) = 1 ↔ uq ∈ Subgroup.zpowers (m ^ k) := by
    rw [mem_zpowers_pow_iff_pow_div_eq_one hk hm, Units.ext_iff, Units.val_pow_eq_pow_val,
      Units.val_one, ZMod.coe_unitOfCoprime]
  rw [hpow_iff]
  have hQ_stab : ∀ Q ∈ (Ideal.span {(q : ℤ)}).primesOver (𝓞 K),
      MulAction.stabilizer Gal(K/ℚ) Q ≤ H ↔ uq ∈ Subgroup.zpowers (m ^ k) := fun Q hQ ↦ by
    have : Q.IsPrime := hQ.1
    have : Q.LiesOver (Ideal.span {(q : ℤ)}) := hQ.2
    have : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q (Ideal.span {(q : ℤ)})
    let χ := IsCyclotomicExtension.Rat.galEquivZMod r K
    have hmapH : χ.mapSubgroup H = Subgroup.zpowers (m ^ k) := by
      change Subgroup.map (autEquivPow K hirr).toMonoidHom
        (Subgroup.zpowers (((autEquivPow K hirr).symm m) ^ k)) = Subgroup.zpowers (m ^ k)
      rw [MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, map_pow, MulEquiv.apply_symm_apply]
    rw [← χ.mapSubgroup.le_iff_le, IsCyclotomicExtension.Rat.galEquivZMod_stabilizer r K q Q hcop,
      hmapH, Subgroup.zpowers_le]
  obtain ⟨⟨Q₀, hQ₀p, hQ₀o⟩⟩ := (Ideal.span {(q : ℤ)}).nonempty_primesOver (S := 𝓞 K)
  exact ⟨fun h ↦ (hQ_stab Q₀ ⟨hQ₀p, hQ₀o⟩).mp (h Q₀ ⟨hQ₀p, hQ₀o⟩),
    fun h Q hQ ↦ (hQ_stab Q hQ).mpr h⟩

/-- **Power-residue form of the prime splitting criterion**: a rational prime $q \ne r$ splits
completely in $\mathbb{Q}(\delta_k(r))$ iff $q \bmod r \in (\mathbb{Z}/r\mathbb{Z})^{\times k}$. -/
theorem ncard_primesOver_gaussianPeriodField_iff_exists_pow_eq (hk : k ∣ r - 1)
    (hζ : IsPrimitiveRoot ζ r) (hm : orderOf m = r - 1) (hqr : q ≠ r) :
    ((Ideal.span {(q : ℤ)}).primesOver (𝓞 (gaussianPeriodField ζ r k m))).ncard = k ↔
      ∃ u : (ZMod r)ˣ, (u : ZMod r) ^ k = (q : ZMod r) := by
  have hcop : q.Coprime r := (Fact.out : q.Prime).coprime_iff_not_dvd.mpr fun h ↦
    hqr ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp h)
  let uq : (ZMod r)ˣ := ZMod.unitOfCoprime q hcop
  have huq : (uq : ZMod r) = (q : ZMod r) := ZMod.coe_unitOfCoprime q hcop
  rw [ncard_primesOver_gaussianPeriodField_iff_pow_eq_one hk hζ hm hqr, ← huq,
    ← Units.val_pow_eq_pow_val,
    show ((uq ^ ((r - 1) / k) : (ZMod r)ˣ) : ZMod r) = 1 ↔ uq ^ ((r - 1) / k) = 1 by
      rw [Units.ext_iff, Units.val_one], pow_div_eq_one_iff_exists_pow_eq hk uq]
  simp only [Units.ext_iff, Units.val_pow_eq_pow_val]

end PrimeSplitting

section Witnesses

private lemma orderOf_three_zmod_seven : orderOf (3 : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by decide)]; refine ⟨by decide, fun d hd h0 ↦ ?_⟩; interval_cases d <;> decide

private lemma orderOf_two_zmod_eleven : orderOf (2 : ZMod 11) = 10 := by
  rw [orderOf_eq_iff (by decide)]; refine ⟨by decide, fun d hd h0 ↦ ?_⟩; interval_cases d <;> decide

private lemma thirteen_pow_zmod_seven : (13 : ZMod 7) ^ ((7 - 1) / 3) = 1 := by decide

/-- Concrete `[Nontrivial]` cubic witness on `CyclotomicField 7 ℚ`: at $(r, k, m) = (7, 3, 3)$,
$\delta_3(7) = \zeta_7 + \zeta_7^{-1}$ has degree $3$ and minimal polynomial $X^3 + X^2 - 2X - 1$,
and $13$ splits completely in $\mathbb{Q}(\delta_3(7))$. -/
theorem gaussianPeriod_cyclotomicField_seven_witness :
    ∃ (ζ : CyclotomicField 7 ℚ) (m : (ZMod 7)ˣ),
      IsPrimitiveRoot ζ 7 ∧ (m : ZMod 7) = 3 ∧ orderOf m = 6 ∧
      gaussianPeriod ζ 7 3 m = ζ + ζ⁻¹ ∧ Module.finrank ℚ (gaussianPeriodField ζ 7 3 m) = 3 ∧
      minpoly ℚ (gaussianPeriod ζ 7 3 m) = X ^ 3 + X ^ 2 - 2 * X - 1 ∧
      ((Ideal.span {(13 : ℤ)}).primesOver (𝓞 (gaussianPeriodField ζ 7 3 m))).ncard = 3 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩; have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have : IsCyclotomicExtension {7} ℚ (CyclotomicField 7 ℚ) :=
    CyclotomicField.isCyclotomicExtension 7 ℚ
  let ζ := IsCyclotomicExtension.zeta 7 ℚ (CyclotomicField 7 ℚ)
  have hζ : IsPrimitiveRoot ζ 7 := IsCyclotomicExtension.zeta_spec 7 ℚ (CyclotomicField 7 ℚ)
  let m : (ZMod 7)ˣ := (isUnit_natCast_of_orderOf_eq_pred orderOf_three_zmod_seven).unit
  have hm_val : (m : ZMod 7) = 3 := IsUnit.unit_spec _
  have hm_ord : orderOf m = 6 := orderOf_unit_eq_pred_of_natCast orderOf_three_zmod_seven
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero (by decide)
  have hζ6 : ζ ^ 6 = ζ⁻¹ :=
    mul_left_cancel₀ hζ_ne (by rw [← pow_succ', hζ.pow_eq_one, mul_inv_cancel₀ hζ_ne])
  have hgp : gaussianPeriod ζ 7 3 m = ζ + ζ⁻¹ := by
    rw [gaussianPeriod_eq_sum_pow_natCast hζ.pow_eq_one 3 hm_val,
      show (7 - 1) / 3 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one]
    have h27 : ζ ^ 27 = ζ ^ 6 := (pow_mod_eq_pow hζ.pow_eq_one 27).symm; norm_num [h27, hζ6]
  have hfin : Module.finrank ℚ (gaussianPeriodField ζ 7 3 m) = 3 :=
    finrank_gaussianPeriodField (r := 7) (k := 3) (by decide) hζ hm_ord
  have hmin : minpoly ℚ (gaussianPeriod ζ 7 3 m) = X ^ 3 + X ^ 2 - 2 * X - 1 := by
    have hPmonic : (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]).Monic :=
      (by ring : (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]) = X ^ 3 + (X ^ 2 - 2 * X - 1)) ▸
        Polynomial.monic_X_pow_add (by compute_degree!)
    have hint := (isIntegral_gaussianPeriod (by decide) hζ 3 m).tower_top (A := ℚ)
    have hmindeg : (minpoly ℚ (gaussianPeriod ζ 7 3 m)).natDegree = 3 := by
      rw [← IntermediateField.adjoin.finrank hint, ← gaussianPeriodField_def, hfin]
    have hgeom := hζ.geom_sum_eq_zero (by decide)
    iterate 6 rw [Finset.sum_range_succ] at hgeom
    rw [Finset.sum_range_one, pow_zero, pow_one] at hgeom
    have haeval : aeval (gaussianPeriod ζ 7 3 m) (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]) = 0 := by
      rw [hgp]; simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, aeval_X]
      have hmul : ζ ^ 3 * ((ζ + ζ⁻¹) ^ 3 + (ζ + ζ⁻¹) ^ 2 - 2 * (ζ + ζ⁻¹) - 1) = 0 :=
        (by field_simp [hζ_ne]; ring : ζ ^ 3 * ((ζ + ζ⁻¹) ^ 3 + (ζ + ζ⁻¹) ^ 2 - 2 * (ζ + ζ⁻¹) - 1)
          = 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6).trans hgeom
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hζ_ne)
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hPmonic
      (minpoly.dvd ℚ _ haeval) ((by compute_degree! :
        (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]).natDegree = 3).trans_le hmindeg.ge)).symm
  exact ⟨ζ, m, hζ, hm_val, hm_ord, hgp, hfin, hmin,
    (ncard_primesOver_gaussianPeriodField_iff_pow_eq_one (r := 7) (k := 3) (by decide) hζ hm_ord
      (q := 13) (by decide)).mpr thirteen_pow_zmod_seven⟩

/-- Concrete `[Nontrivial]` quintic witness on `CyclotomicField 11 ℚ`: at $(r, k, m) = (11, 5, 2)$,
$\delta_5(11) = \zeta_{11} + \zeta_{11}^{-1}$ generates a cyclic degree-$5$ subfield. -/
theorem gaussianPeriod_cyclotomicField_eleven_witness :
    ∃ (ζ : CyclotomicField 11 ℚ) (m : (ZMod 11)ˣ), IsPrimitiveRoot ζ 11 ∧ (m : ZMod 11) = 2 ∧
      orderOf m = 10 ∧ gaussianPeriod ζ 11 5 m = ζ + ζ⁻¹ ∧
      Module.finrank ℚ (gaussianPeriodField ζ 11 5 m) = 5 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : IsCyclotomicExtension {11} ℚ (CyclotomicField 11 ℚ) :=
    CyclotomicField.isCyclotomicExtension 11 ℚ
  let ζ := IsCyclotomicExtension.zeta 11 ℚ (CyclotomicField 11 ℚ)
  have hζ : IsPrimitiveRoot ζ 11 := IsCyclotomicExtension.zeta_spec 11 ℚ (CyclotomicField 11 ℚ)
  let m : (ZMod 11)ˣ := (isUnit_natCast_of_orderOf_eq_pred orderOf_two_zmod_eleven).unit
  have hm_ord : orderOf m = 10 := orderOf_unit_eq_pred_of_natCast orderOf_two_zmod_eleven
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero (by decide)
  have hζ10 : ζ ^ 10 = ζ⁻¹ :=
    mul_left_cancel₀ hζ_ne (by rw [← pow_succ', hζ.pow_eq_one, mul_inv_cancel₀ hζ_ne])
  have hgp : gaussianPeriod ζ 11 5 m = ζ + ζ⁻¹ := by
    rw [gaussianPeriod_eq_sum_pow_natCast hζ.pow_eq_one 5 (IsUnit.unit_spec _),
      show (11 - 1) / 5 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one]
    have h32 : ζ ^ 32 = ζ ^ 10 := (pow_mod_eq_pow hζ.pow_eq_one 32).symm; norm_num [h32, hζ10]
  exact ⟨ζ, m, hζ, IsUnit.unit_spec _, hm_ord, hgp,
    finrank_gaussianPeriodField (r := 11) (k := 5) (by decide) hζ hm_ord⟩

/-- Concrete `[Nontrivial]` sharpness witness on `CyclotomicField 7 ℚ`: at non-primitive
$m = 1 \in (\mathbb{Z}/7\mathbb{Z})^\times$ and $k = 3$, `gaussianPeriod ζ 7 3 1 = 2 * ζ` generates
all of `CyclotomicField 7 ℚ` of degree $6 \ne 3$. -/
theorem gaussianPeriod_cyclotomicField_seven_nonPrimitive_witness :
    ∃ ζ : CyclotomicField 7 ℚ,
      IsPrimitiveRoot ζ 7 ∧ orderOf (1 : (ZMod 7)ˣ) ≠ 6 ∧ gaussianPeriod ζ 7 3 1 = 2 * ζ ∧
      gaussianPeriodField ζ 7 3 1 = ⊤ ∧ Module.finrank ℚ (gaussianPeriodField ζ 7 3 1) = 6 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : IsCyclotomicExtension {7} ℚ (CyclotomicField 7 ℚ) :=
    CyclotomicField.isCyclotomicExtension 7 ℚ
  let ζ := IsCyclotomicExtension.zeta 7 ℚ (CyclotomicField 7 ℚ)
  have hζ : IsPrimitiveRoot ζ 7 := IsCyclotomicExtension.zeta_spec 7 ℚ (CyclotomicField 7 ℚ)
  have hgp : gaussianPeriod ζ 7 3 1 = 2 * ζ := by
    rw [gaussianPeriod_eq_sum_pow_natCast hζ.pow_eq_one 3 (by simp : ((1 : (ZMod 7)ˣ) : ZMod 7) =
      (1 : ℕ)), show (7 - 1) / 3 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one]
    simp [two_mul]
  have htop : gaussianPeriodField ζ 7 3 1 = ⊤ := by
    rw [gaussianPeriodField_def, hgp, eq_top_iff]
    have hζ_mem : ζ ∈ IntermediateField.adjoin ℚ {2 * ζ} := by
      have hdiv : (2 * ζ) / 2 ∈ IntermediateField.adjoin ℚ {2 * ζ} :=
        div_mem (IntermediateField.mem_adjoin_simple_self ℚ (2 * ζ)) (_root_.natCast_mem _ 2)
      rwa [mul_div_cancel_left₀ ζ (by norm_num : (2 : CyclotomicField 7 ℚ) ≠ 0)] at hdiv
    intro x _; have hx : x ∈ Algebra.adjoin ℚ {ζ} := by
      rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ]; trivial
    exact Algebra.adjoin_le (fun y hy ↦ Set.mem_singleton_iff.mp hy ▸ hζ_mem) hx
  have hfin : Module.finrank ℚ (gaussianPeriodField ζ 7 3 1) = 6 := by
    rw [htop, IntermediateField.finrank_top', IsCyclotomicExtension.finrank (n := 7)
      (CyclotomicField 7 ℚ) (Polynomial.cyclotomic.irreducible_rat (by decide))]; decide
  exact ⟨ζ, hζ, by simp, hgp, htop, hfin⟩

end Witnesses

end ZMod
