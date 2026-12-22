module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.IndexPeriod
public import TauCeti.Algebra.BrauerGroup.TwoTorsionBaseChange
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Torsion

/-!
# Torsion and Primary Brauer Subgroups, Coprime Base Change, and Kummer Comparison

This module develops the torsion and `p`-primary subgroup lattice of the Brauer group
`BrauerGroup K` of an arbitrary field `K`, coprime and odd-degree torsion base-change injectivity,
and the general Kummer `n`-torsion cohomology comparison, following:

1. **Torsion and `p`-primary Brauer subgroups** (`TauCeti.BrauerGroup.torsion`,
   `TauCeti.BrauerGroup.primaryComponent`): divisibility monotonicity, agreement with
   `TauCeti.BrauerGroup.twoTorsion`, restricted base change (`torsionBaseChange`) and its
   functoriality, exhaustion `⨆ n > 0, torsion K n = ⊤`, prime-power period and Schur-index
   characterizations of `primaryComponent K p`, and disjointness for distinct primes.
2. **Coprime and odd-degree torsion base-change injectivity**
   (`TauCeti.BrauerGroup.torsionBaseChange_injective_of_coprime`,
   `TauCeti.BrauerGroup.twoTorsionBaseChange_injective_of_odd`): injectivity of scalar extension on
   `m`-torsion across any finite (not necessarily separable) extension `L/K` with
   `Nat.Coprime m [L : K]`, and on `2`-torsion across odd-degree extensions.
3. **General Kummer `n`-torsion cohomology comparison**
   (`TauCeti.ClassFieldTheory.torsionEquivH2MuN`): for `IsUnit (n : K)`, the canonical additive
   isomorphism `Additive (BrauerGroup.torsion K n) ≃+ continuousCohomology 2 (muNRep n K)` (and its
   multiplicative counterpart `torsionMulEquivH2MuN`), uniquely determined by compatibility with
   `h2MuToBr` and `brauerGroupEquivBr`.

## Main declarations

* `TauCeti.BrauerGroup.torsion`, `TauCeti.BrauerGroup.torsionBaseChange`,
  `TauCeti.BrauerGroup.iSup_torsion_pos_eq_top`: `n`-torsion Brauer subgroups, scalar-extension
  functoriality, and torsion exhaustion.
* `TauCeti.BrauerGroup.primaryComponent`,
  `TauCeti.BrauerGroup.mem_primaryComponent_iff_exists_orderOf_eq_pow`,
  `TauCeti.BrauerGroup.mem_primaryComponent_iff_exists_index_eq_pow`,
  `TauCeti.BrauerGroup.primaryComponent_inf_eq_bot`: `p`-primary Brauer subgroups, period/index
  prime-power criteria, and disjointness.
* `TauCeti.BrauerGroup.torsionBaseChange_injective_of_coprime`,
  `TauCeti.BrauerGroup.twoTorsionBaseChange_injective_of_odd`,
  `TauCeti.BrauerGroup.torsionBaseChange_two_injective_of_odd`: coprime and odd-degree torsion
  base-change injectivity.
* `TauCeti.ClassFieldTheory.torsionEquivH2MuN`, `TauCeti.ClassFieldTheory.torsionMulEquivH2MuN`,
  `TauCeti.ClassFieldTheory.h2MuToBr_torsionEquivH2MuN`,
  `TauCeti.ClassFieldTheory.torsionEquivH2MuN_unique`: general Kummer `n`-torsion comparison.
-/

public section

open Module

universe u

namespace TauCeti.BrauerGroup

/-! ### 1. Torsion and `p`-primary Brauer subgroups -/

section TorsionAndPrimary

variable (K : Type u) [Field K]

/-- The `n`-torsion subgroup `Br(K)[n] = {x ∈ Br(K) | x ^ n = 1}` of the Brauer group of `K`,
defined as the kernel of `powMonoidHom n`. -/
def torsion (n : ℕ) : Subgroup (BrauerGroup.{u, u} K) :=
  (powMonoidHom n : BrauerGroup.{u, u} K →* BrauerGroup.{u, u} K).ker

/-- Definitional unfolding of `TauCeti.BrauerGroup.torsion`. -/
theorem torsion_def (n : ℕ) :
    torsion K n = (powMonoidHom n : BrauerGroup.{u, u} K →* BrauerGroup.{u, u} K).ker :=
  (rfl)

variable {K} in
/-- A Brauer class `x` belongs to `torsion K n` if and only if `x ^ n = 1`. -/
@[simp, grind =]
theorem mem_torsion_iff {n : ℕ} {x : BrauerGroup.{u, u} K} :
    x ∈ torsion K n ↔ x ^ n = 1 :=
  MonoidHom.mem_ker

variable {K} in
/-- A Brauer class `x` lies in `torsion K n` if and only if its period `orderOf x` divides `n`. -/
theorem mem_torsion_iff_orderOf_dvd {n : ℕ} {x : BrauerGroup.{u, u} K} :
    x ∈ torsion K n ↔ _root_.orderOf x ∣ n := by
  rw [mem_torsion_iff, orderOf_dvd_iff_pow_eq_one]

variable {K} in
/-- If `m ∣ n`, then `Br(K)[m] ≤ Br(K)[n]`. -/
theorem torsion_le_torsion_of_dvd {m n : ℕ} (h : m ∣ n) :
    torsion K m ≤ torsion K n := by
  intro x hx
  rw [mem_torsion_iff_orderOf_dvd] at hx ⊢
  exact hx.trans h

/-- The `1`-torsion subgroup `Br(K)[1]` is the trivial subgroup `⊥`. -/
@[simp, grind =]
theorem torsion_one : torsion K 1 = ⊥ := by
  ext x
  simp

/-- The `2`-torsion subgroup `torsion K 2` agrees with `TauCeti.BrauerGroup.twoTorsion K`. -/
@[simp, grind =]
theorem torsion_two : torsion K 2 = twoTorsion K := by
  ext x
  simp

/-- Restriction of Brauer-group scalar extension `baseChange K L` to the `n`-torsion subgroups. -/
def torsionBaseChange (L : Type u) [Field L] [Algebra K L] (n : ℕ) :
    torsion K n →* torsion L n where
  toFun x := ⟨baseChange K L x, mem_torsion_iff.mpr <| by
    rw [← map_pow, mem_torsion_iff.mp x.property, map_one]⟩
  map_one' := Subtype.ext (map_one (baseChange K L))
  map_mul' x y := Subtype.ext (map_mul (baseChange K L) (x : BrauerGroup K) (y : BrauerGroup K))

/-- Coercing `torsionBaseChange K L n x` to `BrauerGroup L` yields `baseChange K L x`. -/
@[simp, grind =]
theorem coe_torsionBaseChange (L : Type u) [Field L] [Algebra K L] (n : ℕ) (x : torsion K n) :
    ((torsionBaseChange K L n x : torsion L n) : BrauerGroup.{u, u} L) = baseChange K L x :=
  (rfl)

/-- Restricted `n`-torsion base change along the identity extension `K / K` is the identity. -/
@[simp, grind =]
theorem torsionBaseChange_self (n : ℕ) :
    torsionBaseChange K K n = MonoidHom.id (torsion K n) := by
  ext x
  rw [coe_torsionBaseChange, baseChange_self]
  rfl

/-- Restricted `n`-torsion base change composes functorially along any field tower `K → L → M`. -/
@[simp, grind =]
theorem torsionBaseChange_comp (L M : Type u) [Field L] [Field M] [Algebra K L] [Algebra L M]
    [Algebra K M] [IsScalarTower K L M] (n : ℕ) :
    (torsionBaseChange L M n).comp (torsionBaseChange K L n) = torsionBaseChange K M n := by
  ext x
  simp only [MonoidHom.comp_apply, coe_torsionBaseChange]
  exact DFunLike.congr_fun (baseChange_comp K L M) (x : BrauerGroup K)

/-- The Brauer group is exhausted by its positive `n`-torsion subgroups:
`⨆ n > 0, Br(K)[n] = ⊤`. -/
theorem iSup_torsion_pos_eq_top :
    (⨆ (n : ℕ) (_ : 0 < n), torsion K n) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hmem : x ∈ torsion K (_root_.orderOf x) := mem_torsion_iff.mpr (pow_orderOf_eq_one x)
  exact Subgroup.mem_iSup_of_mem (_root_.orderOf x)
    (Subgroup.mem_iSup_of_mem (orderOf_pos x) hmem)

/-- The `p`-primary subgroup `Br(K){p} = {x ∈ Br(K) | ∃ k : ℕ, x ^ (p ^ k) = 1}` of the Brauer
group of `K`. -/
def primaryComponent (p : ℕ) : Subgroup (BrauerGroup.{u, u} K) :=
  ⨆ k : ℕ, torsion K (p ^ k)

/-- Definitional unfolding of `TauCeti.BrauerGroup.primaryComponent` as `⨆ k, torsion K (p ^ k)`. -/
theorem primaryComponent_def (p : ℕ) :
    primaryComponent K p = ⨆ k : ℕ, torsion K (p ^ k) :=
  (rfl)

variable {K} in
/-- A Brauer class `x` belongs to `primaryComponent K p` if and only if `x ^ (p ^ k) = 1` for some
`k : ℕ`. -/
@[grind =]
theorem mem_primaryComponent_iff {p : ℕ} {x : BrauerGroup.{u, u} K} :
    x ∈ primaryComponent K p ↔ ∃ k : ℕ, x ^ (p ^ k) = 1 := by
  let H : Subgroup (BrauerGroup.{u, u} K) :=
    { carrier := {y | ∃ k : ℕ, y ^ (p ^ k) = 1}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := fun {y z} ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦
        ⟨k₁ + k₂, by
          rw [mul_pow, pow_add, pow_mul, hk₁, one_pow, one_mul, pow_mul', hk₂, one_pow]⟩
      inv_mem' := fun {y} ⟨k, hk⟩ ↦ ⟨k, by rw [inv_pow, hk, inv_one]⟩ }
  have hle : primaryComponent K p ≤ H :=
    iSup_le fun k y hy ↦ ⟨k, mem_torsion_iff.mp hy⟩
  refine ⟨fun hx ↦ hle hx, fun ⟨k, hk⟩ ↦ ?_⟩
  exact Subgroup.mem_iSup_of_mem k (mem_torsion_iff.mpr hk)

variable {K} in
/-- For a prime `p`, a Brauer class `x` lies in `primaryComponent K p` if and only if its period
`orderOf x` is a power of `p`. -/
theorem mem_primaryComponent_iff_exists_orderOf_eq_pow {p : ℕ} (hp : p.Prime)
    {x : BrauerGroup.{u, u} K} :
    x ∈ primaryComponent K p ↔ ∃ k : ℕ, _root_.orderOf x = p ^ k := by
  rw [mem_primaryComponent_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hk, pow_orderOf_eq_one]⟩⟩
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hk)
  exact ⟨j, hj⟩

variable {K} in
/-- For a prime `p`, Brauer's prime-divisor theorem implies that `x` lies in
`primaryComponent K p` if and only if its Schur index `index x` is a power of `p`. -/
theorem mem_primaryComponent_iff_exists_index_eq_pow {p : ℕ} (hp : p.Prime)
    {x : BrauerGroup.{u, u} K} :
    x ∈ primaryComponent K p ↔ ∃ k : ℕ, PaperLib.BrauerGroup.index x = p ^ k := by
  rw [mem_primaryComponent_iff_exists_orderOf_eq_pow hp]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · refine ⟨(PaperLib.BrauerGroup.index x).factorization p, ?_⟩
    have hprod_idx : PaperLib.BrauerGroup.index x =
        ∏ q ∈ (PaperLib.BrauerGroup.index x).primeFactors,
          q ^ (PaperLib.BrauerGroup.index x).factorization q :=
      Nat.prod_primeFactors_pow_factorization (PaperLib.BrauerGroup.index_ne_zero x)
    refine hprod_idx.trans ?_
    by_cases hmem : p ∈ (PaperLib.BrauerGroup.index x).primeFactors
    · rw [Finset.prod_eq_single p]
      · intro q hq hqp
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hq_dvd_idx : q ∣ PaperLib.BrauerGroup.index x := Nat.dvd_of_mem_primeFactors hq
        have hq_dvd_ord : q ∣ p ^ k := hk ▸ (prime_dvd_index_iff_dvd_orderOf hq_prime x).mp
          hq_dvd_idx
        exact False.elim (hqp ((Nat.Prime.dvd_iff_eq hp hq_prime.ne_one).mp
          (hq_prime.dvd_of_dvd_pow hq_dvd_ord)).symm)
      · exact fun hnot ↦ False.elim (hnot hmem)
    · have hp_ndvd : ¬ p ∣ PaperLib.BrauerGroup.index x := fun hdvd ↦
        hmem (Nat.mem_primeFactors.mpr ⟨hp, hdvd, PaperLib.BrauerGroup.index_ne_zero x⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hp_ndvd, pow_zero]
      refine Finset.prod_eq_one fun q hq ↦ ?_
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd_ord : q ∣ p ^ k := hk ▸ (prime_dvd_index_iff_dvd_orderOf hq_prime x).mp
        (Nat.dvd_of_mem_primeFactors hq)
      have hqp : q = p := ((Nat.Prime.dvd_iff_eq hp hq_prime.ne_one).mp
        (hq_prime.dvd_of_dvd_pow hq_dvd_ord)).symm
      exact False.elim (hmem (hqp ▸ hq))
  · have hdvd : _root_.orderOf x ∣ p ^ k := hk ▸ orderOf_dvd_index x
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    exact ⟨j, hj⟩

/-- For distinct primes `p ≠ q`, the primary subgroups `Br(K){p}` and `Br(K){q}` have trivial
intersection. -/
theorem primaryComponent_inf_eq_bot {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    primaryComponent K p ⊓ primaryComponent K q = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hxp, hxq⟩
  obtain ⟨a, ha⟩ := (mem_primaryComponent_iff_exists_orderOf_eq_pow hp).mp hxp
  obtain ⟨b, hb⟩ := (mem_primaryComponent_iff_exists_orderOf_eq_pow hq).mp hxq
  have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
    ((Nat.coprime_primes hp hq).mpr hne).pow a b
  have h1 : _root_.orderOf x ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd (ha ▸ dvd_rfl) (hb ▸ dvd_rfl)
  exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1))

end TorsionAndPrimary

/-! ### 2. Coprime and odd-degree torsion base-change injectivity -/

section CoprimeTorsionBaseChange

private lemma eq_one_of_baseChange_eq_one_of_coprime_orderOf
    {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    {x : BrauerGroup.{u, u} K} (hcop : Nat.Coprime (_root_.orderOf x) (finrank K L))
    (hsplit : baseChange K L x = 1) : x = 1 := by
  have hdvd : PaperLib.BrauerGroup.index x ∣ finrank K L :=
    PaperLib.BrauerGroup.index_dvd_finrank_of_baseChange_eq_one hsplit
  by_contra hx
  have hne1 : PaperLib.BrauerGroup.index x ≠ 1 := mt PaperLib.BrauerGroup.index_eq_one_iff.mp hx
  obtain ⟨p, hp, hp_idx⟩ := Nat.exists_prime_and_dvd hne1
  have hp_ord : p ∣ _root_.orderOf x := (prime_dvd_index_iff_dvd_orderOf hp x).mp hp_idx
  have hp_deg : p ∣ finrank K L := hp_idx.trans hdvd
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_ord hp_deg)

/-- For any finite field extension `L / K` (not assumed separable) and any `m : ℕ` coprime to
`[L : K]`, the restricted base-change homomorphism `torsionBaseChange K L m : Br(K)[m] →* Br(L)[m]`
is injective. -/
theorem torsionBaseChange_injective_of_coprime
    (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    {m : ℕ} (hm : Nat.Coprime m (finrank K L)) :
    Function.Injective (torsionBaseChange K L m) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  have hsplit : baseChange K L (x : BrauerGroup K) = 1 := by
    have h0 : torsionBaseChange K L m x = 1 := MonoidHom.mem_ker.mp hx
    exact congrArg Subtype.val h0
  have hdvd : _root_.orderOf (x : BrauerGroup K) ∣ m :=
    mem_torsion_iff_orderOf_dvd.mp x.property
  have hcop : Nat.Coprime (_root_.orderOf (x : BrauerGroup K)) (finrank K L) :=
    hm.coprime_dvd_left hdvd
  exact Subgroup.mem_bot.mpr (Subtype.ext
    (eq_one_of_baseChange_eq_one_of_coprime_orderOf hcop hsplit))

/-- Odd-degree injectivity phrased directly for `torsionBaseChange K L 2`. -/
theorem torsionBaseChange_two_injective_of_odd
    (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (hodd : Odd (finrank K L)) :
    Function.Injective (torsionBaseChange K L 2) :=
  torsionBaseChange_injective_of_coprime K L (Nat.coprime_two_left.mpr hodd)

/-- For any odd-degree finite field extension `L / K` (not assumed separable), the `2`-torsion
base-change homomorphism `twoTorsionBaseChange K L : Br(K)[2] →* Br(L)[2]` is injective. -/
theorem twoTorsionBaseChange_injective_of_odd
    (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (hodd : Odd (finrank K L)) :
    Function.Injective (twoTorsionBaseChange K L) := by
  intro x y hxy
  have hcoe := congrArg (fun z : twoTorsion L ↦ (z : BrauerGroup L)) hxy
  simp only [coe_twoTorsionBaseChange] at hcoe
  let x' : torsion K 2 := ⟨x.val, mem_torsion_iff.mpr (mem_twoTorsion.mp x.property)⟩
  let y' : torsion K 2 := ⟨y.val, mem_torsion_iff.mpr (mem_twoTorsion.mp y.property)⟩
  have hxy' : torsionBaseChange K L 2 x' = torsionBaseChange K L 2 y' := Subtype.ext hcoe
  have heq := torsionBaseChange_two_injective_of_odd K L hodd hxy'
  have hval : x.val = y.val := congrArg (fun z : torsion K 2 ↦ (z : BrauerGroup K)) heq
  exact Subtype.ext hval

end CoprimeTorsionBaseChange

end TauCeti.BrauerGroup

/-! ### 3. General Kummer `n`-torsion cohomology comparison -/

namespace TauCeti.ClassFieldTheory

section KummerComparison

open ContCohomology

private lemma mem_torsion_iff_nsmul_brauerGroupEquivBr_eq_zero
    {K : Type u} [Field K] (n : ℕ) (x : BrauerGroup.{u, u} K) :
    x ∈ BrauerGroup.torsion K n ↔ n • brauerGroupEquivBr K (Additive.ofMul x) = 0 := by
  rw [BrauerGroup.mem_torsion_iff, ← ofMul_eq_zero, ofMul_pow,
    ← (brauerGroupEquivBr K).map_eq_zero_iff, map_nsmul]

private noncomputable def h2MuNToTorsion (K : Type u) [Field K] {n : ℕ} (hn : IsUnit (n : K)) :
    continuousCohomology 2 (muNRep n K) →+ Additive (BrauerGroup.torsion K n) where
  toFun y := Additive.ofMul ⟨((brauerGroupEquivBr K).symm (h2MuToBr n K y)).toMul,
    (mem_torsion_iff_nsmul_brauerGroupEquivBr_eq_zero n _).mpr <| by
      rw [ofMul_toMul, AddEquiv.apply_symm_apply]
      exact (h2MuToBr_range n K hn _).mp ⟨y, rfl⟩⟩
  map_zero' := by
    apply Additive.toMul.injective
    ext
    simp
  map_add' y₁ y₂ := by
    apply Additive.toMul.injective
    ext
    simp [map_add, toMul_add]

private lemma h2MuNToTorsion_bijective (K : Type u) [Field K] {n : ℕ} (hn : IsUnit (n : K)) :
    Function.Bijective (h2MuNToTorsion K hn) := by
  refine ⟨fun y₁ y₂ h ↦ ?_, fun x ↦ ?_⟩
  · apply h2MuToBr_injective n K hn
    apply (brauerGroupEquivBr K).symm.injective
    have hval := congrArg (fun z ↦ ((Additive.toMul z : BrauerGroup.torsion K n) : BrauerGroup K)) h
    simpa [h2MuNToTorsion] using hval
  · have hnsmul : n • brauerGroupEquivBr K (Additive.ofMul (x.toMul : BrauerGroup K)) = 0 :=
      (mem_torsion_iff_nsmul_brauerGroupEquivBr_eq_zero n _).mp x.toMul.property
    obtain ⟨y, hy⟩ := (h2MuToBr_range n K hn _).mpr hnsmul
    refine ⟨y, ?_⟩
    apply Additive.toMul.injective
    ext
    simp [h2MuNToTorsion, hy]

/-- **General Kummer `n`-torsion comparison**: for a field `K` and `n : ℕ` invertible in `K`, the
Kummer exact sequence and the cohomological Brauer comparison induce a canonical additive group
isomorphism `Additive (BrauerGroup.torsion K n) ≃+ continuousCohomology 2 (muNRep n K)`. -/
noncomputable def torsionEquivH2MuN (K : Type u) [Field K] {n : ℕ} (hn : IsUnit (n : K)) :
    Additive (BrauerGroup.torsion K n) ≃+ continuousCohomology 2 (muNRep n K) :=
  (AddEquiv.ofBijective (h2MuNToTorsion K hn) (h2MuNToTorsion_bijective K hn)).symm

/-- Multiplicative form of the general Kummer `n`-torsion comparison:
`BrauerGroup.torsion K n ≃* Multiplicative (continuousCohomology 2 (muNRep n K))`. -/
noncomputable def torsionMulEquivH2MuN (K : Type u) [Field K] {n : ℕ} (hn : IsUnit (n : K)) :
    BrauerGroup.torsion K n ≃* Multiplicative (continuousCohomology 2 (muNRep n K)) where
  toFun x := Multiplicative.ofAdd (torsionEquivH2MuN K hn (Additive.ofMul x))
  invFun y := Additive.toMul ((torsionEquivH2MuN K hn).symm (Multiplicative.toAdd y))
  left_inv x := by simp
  right_inv y := by simp
  map_mul' x y := by
    change Multiplicative.ofAdd (torsionEquivH2MuN K hn (Additive.ofMul x + Additive.ofMul y)) = _
    rw [map_add, ofAdd_add]

/-- Forward evaluation of `TauCeti.ClassFieldTheory.torsionMulEquivH2MuN`. -/
@[simp, grind =]
theorem torsionMulEquivH2MuN_apply (K : Type u) [Field K] {n : ℕ} (hn : IsUnit (n : K))
    (x : BrauerGroup.torsion K n) :
    torsionMulEquivH2MuN K hn x =
      Multiplicative.ofAdd (torsionEquivH2MuN K hn (Additive.ofMul x)) :=
  (rfl)

/-- Inverse evaluation of `TauCeti.ClassFieldTheory.torsionMulEquivH2MuN`. -/
@[simp, grind =]
theorem torsionMulEquivH2MuN_symm_apply (K : Type u) [Field K] {n : ℕ} (hn : IsUnit (n : K))
    (y : Multiplicative (continuousCohomology 2 (muNRep n K))) :
    (torsionMulEquivH2MuN K hn).symm y =
      Additive.toMul ((torsionEquivH2MuN K hn).symm (Multiplicative.toAdd y)) :=
  (rfl)

/-- The inverse of `torsionEquivH2MuN K hn` sends `y : H²(G_K, μ_n)` to the `n`-torsion Brauer
class matching `h2MuToBr n K y` under `brauerGroupEquivBr K`. -/
@[simp, grind =]
theorem torsionEquivH2MuN_symm_apply (K : Type u) [Field K] {n : ℕ} (hn : IsUnit (n : K))
    (y : continuousCohomology 2 (muNRep n K)) :
    (((torsionEquivH2MuN K hn).symm y).toMul : BrauerGroup.{u, u} K) =
      ((brauerGroupEquivBr K).symm (h2MuToBr n K y)).toMul :=
  (rfl)

/-- Characterizing commuting square for `torsionEquivH2MuN`: composing `torsionEquivH2MuN K hn`
with `h2MuToBr n K` agrees with the subgroup inclusion into `BrauerGroup K` followed by
`brauerGroupEquivBr K`. -/
@[simp, grind =]
theorem h2MuToBr_torsionEquivH2MuN (K : Type u) [Field K] {n : ℕ} (hn : IsUnit (n : K))
    (x : BrauerGroup.torsion K n) :
    h2MuToBr n K (torsionEquivH2MuN K hn (Additive.ofMul x)) =
      brauerGroupEquivBr K (Additive.ofMul (x : BrauerGroup.{u, u} K)) := by
  have h := torsionEquivH2MuN_symm_apply K hn (torsionEquivH2MuN K hn (Additive.ofMul x))
  rw [AddEquiv.symm_apply_apply, toMul_ofMul] at h
  rw [h, ofMul_toMul, AddEquiv.apply_symm_apply]

/-- Uniqueness of the Kummer `n`-torsion comparison: `torsionEquivH2MuN K hn` is the unique
additive equivalence making the Kummer-to-Brauer square commute. -/
theorem torsionEquivH2MuN_unique {K : Type u} [Field K] {n : ℕ} (hn : IsUnit (n : K))
    (e : Additive (BrauerGroup.torsion K n) ≃+ continuousCohomology 2 (muNRep n K))
    (h : ∀ x : BrauerGroup.torsion K n,
      h2MuToBr n K (e (Additive.ofMul x)) =
        brauerGroupEquivBr K (Additive.ofMul (x : BrauerGroup.{u, u} K))) :
    e = torsionEquivH2MuN K hn :=
  AddEquiv.ext fun x ↦ h2MuToBr_injective n K hn
    ((h x.toMul).trans (h2MuToBr_torsionEquivH2MuN K hn x.toMul).symm)

end KummerComparison

end TauCeti.ClassFieldTheory

namespace TauCeti.BrauerGroup

section RealWitnesses

open scoped _root_.Quaternion

/-- Active nontrivial witness: the `2`-torsion Brauer subgroup `torsion ℝ 2` is nontrivial,
witnessed by Hamilton's real quaternion algebra `ℍ[ℝ]`. -/
theorem nontrivial_torsion_two_real : Nontrivial (torsion ℝ 2) := by
  have hmem : mk (CSA.of ℝ ℍ[ℝ]) ∈ torsion ℝ 2 := by
    rw [mem_torsion_iff, ← TauCeti.Quaternion.orderOf_mk_eq_two]
    exact pow_orderOf_eq_one _
  refine ⟨⟨⟨mk (CSA.of ℝ ℍ[ℝ]), hmem⟩, 1, fun h ↦ ?_⟩⟩
  exact TauCeti.Quaternion.mk_ne_one (congrArg Subtype.val h)

/-- Active nontrivial witness: the `2`-primary Brauer subgroup `primaryComponent ℝ 2` is nontrivial,
witnessed by Hamilton's real quaternion algebra `ℍ[ℝ]`. -/
theorem nontrivial_primaryComponent_two_real : Nontrivial (primaryComponent ℝ 2) := by
  have hmem : mk (CSA.of ℝ ℍ[ℝ]) ∈ primaryComponent ℝ 2 := by
    rw [mem_primaryComponent_iff]
    refine ⟨1, ?_⟩
    rw [pow_one, ← TauCeti.Quaternion.orderOf_mk_eq_two]
    exact pow_orderOf_eq_one _
  refine ⟨⟨⟨mk (CSA.of ℝ ℍ[ℝ]), hmem⟩, 1, fun h ↦ ?_⟩⟩
  exact TauCeti.Quaternion.mk_ne_one (congrArg Subtype.val h)

end RealWitnesses

end TauCeti.BrauerGroup
