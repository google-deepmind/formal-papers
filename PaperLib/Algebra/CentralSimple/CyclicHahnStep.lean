module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.IndexPeriod

import PaperLib.Algebra.CentralSimple.GeneralizedCyclic
import Mathlib.LinearAlgebra.TensorProduct.Free
import Mathlib.RingTheory.HahnSeries.Summable
import TauCeti.Algebra.BrauerGroup.Division
import TauCeti.Algebra.CrossedProduct.BaseChange.Algebra
import TauCeti.Algebra.CrossedProduct.Comap
import TauCeti.Algebra.CrossedProduct.Injectivity
import TauCeti.Data.Nat.Carry
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Log
import TauCeti.RingTheory.HahnSeries.Map

/-!
# Unconditional Cyclic Hahn-Series Division Algebra Step

This module constructs the Merkurjev--Hahn cyclic division algebra step in arbitrary characteristic,
together with the polynomial and fraction-field `NoZeroDivisors` transfer lemmas under tensor
products.

## Main declarations

* `TauCeti.Algebra.noZeroDivisors_mvPolynomial_tensorProduct`,
  `TauCeti.Algebra.noZeroDivisors_fractionRing_tensorProduct`: polynomial and fraction-field
  `NoZeroDivisors` transfer under tensor products.
* `TauCeti.Algebra.exists_cyclicHahnDivisionRing_step`: unconditional cyclic Hahn-series division
  step over any base field `k: Type u` and any positive integer `m: ℕ`, producing a field
  extension `K / k` and a central division `K`-algebra `ε` of degree, Schur index, and period `m`
  that remains a division algebra after tensoring with any central division `k`-algebra `D` and
  satisfies `BrauerGroup.index (baseChange k K [D] * [ε] ^ e) = deg k D * (m / gcd m |e|)`.
-/

open scoped TensorProduct

universe u

namespace TauCeti.Algebra

private lemma zpow_fixed_of_fixed {G α : Type*} [Group G] [MulAction G α] {g : G} {x : α}
    (hx : g • x = x) (n : ℤ) : g ^ n • x = x := by
  have hinv : g⁻¹ • x = x := by conv_lhs => rw [← hx]; rw [inv_smul_smul]
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add, zpow_one, mul_smul, hx, ih]
  | pred n ih => rw [sub_eq_add_neg, zpow_add, zpow_neg_one, mul_smul, hinv, ih]

/-! ### 1. Universe-polymorphic cyclic carry cocycles and subfield reduction -/

section CarryCocycle

open TauCeti (cyclicLog pow_cyclicLog cyclicLog_lt cyclicLog_pow cyclicLog_mul cyclicLog_map)

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

private lemma crossedProductClass_zpow [FiniteDimensional K L] [IsGalois K L]
    (c : TwoCocycle K L) (e : ℤ) :
    BrauerGroup.crossedProductClass (c ^ e) = BrauerGroup.crossedProductClass c ^ e :=
  map_zpow ({ toFun := BrauerGroup.crossedProductClass
              map_one' := BrauerGroup.crossedProductClass_one
              map_mul' := BrauerGroup.crossedProductClass_mul } :
    TwoCocycle K L →* BrauerGroup K) c e

private lemma innerOrder_algEquiv_eq_orderOf (σ : L ≃ₐ[K] L) :
    σ.toRingEquiv.innerOrder = orderOf σ := by
  rw [innerOrder_eq_orderOf_center L σ.toRingEquiv,
    show centerRestrict L σ.toRingEquiv = σ.toRingEquiv from
      RingEquiv.ext fun x ↦ (centerRestrict_eq_iff L σ.toRingEquiv x _).mpr rfl]
  exact orderOf_injective
    ({ toFun := AlgEquiv.toRingEquiv, map_one' := rfl, map_mul' := fun _ _ ↦ rfl } :
      (L ≃ₐ[K] L) →* (L ≃+* L))
    (fun _ _ h ↦ AlgEquiv.ext (RingEquiv.congr_fun h)) σ

private lemma orderOf_restrictNormalHom_zpowers [FiniteDimensional K L] [IsGalois K L]
    {σ : L ≃ₐ[K] L} (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) {g m' : ℕ} (hg : 0 < g)
    (hm' : 0 < m') (hmg : orderOf σ = g * m') :
    let instCyc : IsCyclic (L ≃ₐ[K] L) :=
      ⟨σ, fun τ ↦ Subgroup.mem_zpowers_iff.mp (hσ τ)⟩
    let _ := @IsCyclic.commGroup (L ≃ₐ[K] L) _ instCyc
    let M := IntermediateField.fixedField (Subgroup.zpowers (σ ^ m'))
    orderOf (AlgEquiv.restrictNormalHom M σ) = m' := by
  intro instCyc _ M
  let π : (L ≃ₐ[K] L) →* (M ≃ₐ[K] M) := AlgEquiv.restrictNormalHom M
  rw [orderOf_eq_iff hm']; refine ⟨?_, fun k hk0 hkm' hpow ↦ ?_⟩
  · rw [← map_pow, AlgEquiv.ext_iff]; intro x; apply Subtype.ext
    change algebraMap M L (((σ ^ m').restrictNormal M) x) = algebraMap M L x
    rw [AlgEquiv.restrictNormal_commutes]; exact x.property ⟨σ ^ m', Subgroup.mem_zpowers _⟩
  · have hker : σ ^ k ∈ π.ker := by rw [MonoidHom.mem_ker, map_pow]; exact hpow
    rw [IntermediateField.restrictNormalHom_ker,
      IntermediateField.fixingSubgroup_fixedField] at hker
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hker
    have hpow_g : (σ ^ m') ^ g = 1 := by rw [← pow_mul, mul_comm, ← hmg, pow_orderOf_eq_one]
    let r : ℕ := (t % (g : ℤ)).toNat
    have hr_eq : (r : ℤ) = t % (g : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg t (by omega))
    have hr_lt : r < g := by have := Int.emod_lt_of_pos t (show (0 : ℤ) < g by omega); omega
    have ht_eq : t = (r : ℤ) + (g : ℤ) * (t / (g : ℤ)) := by
      linarith [Int.emod_add_mul_ediv t (g : ℤ)]
    have hpow_eq : (σ ^ m') ^ t = (σ ^ m') ^ r := by
      rw [ht_eq, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, hpow_g, one_zpow, mul_one]
    have hmod : k ≡ m' * r [MOD orderOf σ] :=
      pow_eq_pow_iff_modEq.mp (by rw [← ht, hpow_eq, ← pow_mul])
    rw [Nat.ModEq, Nat.mod_eq_of_lt (hmg ▸ lt_of_lt_of_le hk0 (Nat.le_mul_of_pos_left m' hg)),
      Nat.mod_eq_of_lt (hmg ▸ mul_comm m' g ▸ Nat.mul_lt_mul_of_pos_left hr_lt hm')] at hmod
    rcases r with _ | r <;> [omega; nlinarith]

private noncomputable def carryTwoCocycle [FiniteDimensional K L] {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) (a : Kˣ) : TwoCocycle K L where
  toFun τ ρ :=
    if orderOf σ ≤ cyclicLog σ hσ τ + cyclicLog σ hσ ρ then
      Units.map (algebraMap K L : K →* L) a
    else 1
  isMulCocycle₂ τ ρ γ := by
    have h := Nat.carry_add_carry (cyclicLog_lt σ hσ τ) (cyclicLog_lt σ hσ ρ)
      (cyclicLog_lt σ hσ γ)
    have hfix (δ : L ≃ₐ[K] L) :
        δ • Units.map (algebraMap K L : K →* L) a = Units.map (algebraMap K L : K →* L) a :=
      Units.ext (AlgEquiv.commutes δ a)
    dsimp only; rw [cyclicLog_mul, cyclicLog_mul]; split_ifs at h ⊢ <;> simp_all

private lemma carryTwoCocycle_toFun_pow [FiniteDimensional K L] {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) (a : Kˣ) {i j : ℕ}
    (hi : i < orderOf σ) (hj : j < orderOf σ) :
    (carryTwoCocycle hσ a).toFun (σ ^ i) (σ ^ j) =
      if orderOf σ ≤ i + j then Units.map (algebraMap K L : K →* L) a else 1 := by
  simp only [carryTwoCocycle, cyclicLog_pow, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

private lemma carryTwoCocycle_zpow [FiniteDimensional K L] {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) (a : Kˣ) (e : ℤ) :
    carryTwoCocycle hσ a ^ e = carryTwoCocycle hσ (a ^ e) := by
  ext τ ρ; simp only [TwoCocycle.toFun_zpow, carryTwoCocycle]; split_ifs <;> simp [map_zpow]

private lemma generalizedCyclicAlgebra_algEquiv_crossedProduct [FiniteDimensional K L]
    [IsGalois K L] {σ : L ≃ₐ[K] L} (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) (a : Kˣ)
    (hm1 : 1 < Module.finrank K L) :
    Nonempty (GeneralizedCyclicAlgebra σ (Module.finrank K L)
      (Units.map (algebraMap K L : K →* L) a) ≃ₐ[K]
        CrossedProduct (carryTwoCocycle hσ a)) := by
  classical
  set m := Module.finrank K L; set c := carryTwoCocycle hσ a
  set aL : Lˣ := Units.map (algebraMap K L : K →* L) a
  have hord : orderOf σ = m :=
    (orderOf_eq_card_of_forall_mem_zpowers hσ).trans (IsGalois.card_aut_eq_finrank K L)
  have hc11 : c.toFun 1 1 = 1 := by
    simpa [pow_zero, hord, show ¬(m ≤ 0 + 0) by omega] using
      carryTwoCocycle_toFun_pow hσ a (i := 0) (j := 0) (by omega) (by omega)
  have hpow_lt : ∀ k < m, (CrossedProduct.basis c σ) ^ k = CrossedProduct.basis c (σ ^ k) := by
    intro k hk; induction k with
    | zero =>
      rw [pow_zero, pow_zero, CrossedProduct.one_def, hc11, inv_one, Units.val_one, one_smul]
    | succ k ih =>
      have hck : c.toFun (σ ^ k) σ = 1 := by
        simpa [pow_one, hord, show ¬(m ≤ k + 1) by omega] using
          carryTwoCocycle_toFun_pow hσ a (i := k) (j := 1) (by omega) (by omega)
      rw [pow_succ, ih (by omega), CrossedProduct.basis_mul_basis, pow_succ, hck, Units.val_one,
        map_one, one_mul]
  have hpow_m : (CrossedProduct.basis c σ) ^ m = CrossedProduct.inc c (aL : L) := by
    have hcm : c.toFun (σ ^ (m - 1)) σ = aL := by
      simpa [pow_one, hord, show m ≤ m - 1 + 1 by omega] using
        carryTwoCocycle_toFun_pow hσ a (i := m - 1) (j := 1) (by omega) (by omega)
    have hσm : σ ^ (m - 1) * σ = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), ← hord, pow_orderOf_eq_one]
    rw [show m = (m - 1) + 1 by omega, pow_succ, hpow_lt (m - 1) (by omega),
      CrossedProduct.basis_mul_basis, hcm, hσm, CrossedProduct.basis_one, hc11, Units.val_one,
      map_one, mul_one]
  let Φ := GeneralizedCyclicAlgebra.lift σ m aL (CrossedProduct.inc c) (CrossedProduct.basis c σ)
    (fun s ↦ CrossedProduct.basis_mul_inc σ s) hpow_m
  have hinner : σ.toRingEquiv.innerOrder = m := (innerOrder_algEquiv_eq_orderOf σ).trans hord
  have ha_fix : σ (aL : L) = (aL : L) := by simp [aL, AlgEquiv.commutes]
  have ha_conj (x : L) : (σ ^ m) x = (aL : L) * x * ((aL⁻¹ : Lˣ) : L) := by
    rw [← hord, pow_orderOf_eq_one, AlgEquiv.one_apply, mul_comm _ x, mul_assoc, Units.mul_inv,
      mul_one]
  have _ := isSimpleRing_generalizedCyclicAlgebra L σ m aL (by omega) hinner ha_fix ha_conj
  have _ := GeneralizedCyclicAlgebra.finiteDimensional_of_finiteDimensional σ m aL (by omega)
    ha_fix ha_conj
  have hdim : Module.finrank K (GeneralizedCyclicAlgebra σ m aL) =
      Module.finrank K (CrossedProduct c) := by
    rw [GeneralizedCyclicAlgebra.finrank_over_base σ m aL (by omega) ha_fix ha_conj,
      CrossedProduct.finrank_eq_finrank_sq, sq]
  exact ⟨AlgEquiv.ofBijective Φ ⟨Φ.toRingHom.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Φ.toLinearMap) hdim).mp
      Φ.toRingHom.injective⟩⟩

private lemma carryTwoCocycle_comap_cohomologous_pow [FiniteDimensional K L] [IsGalois K L]
    {σ : L ≃ₐ[K] L} (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) {g m' : ℕ} (hg : 0 < g)
    (hm' : 0 < m') (hmg : orderOf σ = g * m') (b : Kˣ) :
    let instCyc : IsCyclic (L ≃ₐ[K] L) :=
      ⟨σ, fun τ ↦ Subgroup.mem_zpowers_iff.mp (hσ τ)⟩
    let _ := @IsCyclic.commGroup (L ≃ₐ[K] L) _ instCyc
    let M := IntermediateField.fixedField (Subgroup.zpowers (σ ^ m'))
    let π : (L ≃ₐ[K] L) →* (M ≃ₐ[K] M) := AlgEquiv.restrictNormalHom M
    let σM : M ≃ₐ[K] M := π σ
    have hσM : ∀ τ, τ ∈ Subgroup.zpowers σM := fun τ ↦ by
      obtain ⟨γ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := M) (E := L) τ
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hσ γ)
      exact Subgroup.mem_zpowers_iff.mpr ⟨n, (map_zpow π σ n).symm⟩
    have hπ : ∀ (γ : L ≃ₐ[K] L) (x : M), IsScalarTower.toAlgHom K M L (π γ x) =
        γ (IsScalarTower.toAlgHom K M L x) := fun γ x ↦ AlgEquiv.restrictNormal_commutes γ M x
    ((carryTwoCocycle hσM b).comap π (IsScalarTower.toAlgHom K M L) hπ).Cohomologous
      (carryTwoCocycle hσ b ^ g) := by
  intro instCyc _ M π σM hσM hπ
  have hordM : orderOf σM = m' := orderOf_restrictNormalHom_zpowers hσ hg hm' hmg
  let u : Lˣ := Units.map (algebraMap K L : K →* L) b
  refine TwoCocycle.cohomologous_iff.mpr
    ⟨fun γ ↦ u ^ (cyclicLog σ hσ γ / m'), fun γ δ ↦ ?_⟩
  set i := cyclicLog σ hσ γ; set j := cyclicLog σ hσ δ
  have hi_lt : i < g * m' := hmg ▸ cyclicLog_lt σ hσ γ
  have hj_lt : j < g * m' := hmg ▸ cyclicLog_lt σ hσ δ
  have hlog_π (τ : L ≃ₐ[K] L) : cyclicLog σM hσM (π τ) = cyclicLog σ hσ τ % m' := by
    simpa [hordM, one_mul] using cyclicLog_map σ hσ π hσM (d := 1) (by simp [σM]) τ
  have hfix_pow (n : ℕ) : γ ((u ^ n : Lˣ) : L) = ((u ^ n : Lˣ) : L) := by
    rw [Units.val_pow_eq_pow_val, map_pow]; exact congrArg (· ^ n) (AlgEquiv.commutes γ b)
  have hLHS : ((carryTwoCocycle hσ b ^ g).toFun γ δ : L) =
      ((u ^ (if g * m' ≤ i + j then g else 0) : Lˣ) : L) := by
    simp only [TwoCocycle.toFun_pow, carryTwoCocycle, hmg]
    change (((if g * m' ≤ i + j then u else 1) ^ g : Lˣ) : L) = _; split_ifs <;> simp
  have hComap :
      (((carryTwoCocycle hσM b).comap π (IsScalarTower.toAlgHom K M L) hπ).toFun γ δ : L) =
        ((u ^ (if m' ≤ i % m' + j % m' then 1 else 0) : Lˣ) : L) := by
    simp only [TwoCocycle.comap_toFun, carryTwoCocycle, hordM, hlog_π]
    change (IsScalarTower.toAlgHom K M L
      ((if m' ≤ i % m' + j % m' then
        Units.map (algebraMap K M : K →* M) b else 1 : Mˣ) : M)) = _
    split_ifs <;> simp [u]
  have harith : (if m' ≤ i % m' + j % m' then 1 else 0) + j / m' + i / m' =
      (if g * m' ≤ i + j then g else 0) + (i + j) % (g * m') / m' := by
    have hdi := Nat.div_add_mod i m'; have hdj := Nat.div_add_mod j m'
    have hri := Nat.mod_lt i hm'; have hrj := Nat.mod_lt j hm'
    have hdiv_ij : (i + j) / m' = i / m' + j / m' + (if m' ≤ i % m' + j % m' then 1 else 0) := by
      rw [show i + j = m' * (i / m' + j / m') + (i % m' + j % m') by rw [mul_add]; omega,
        Nat.mul_add_div hm']
      split_ifs with h
      · have : (i % m' + j % m') / m' = 1 :=
          le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))) (Nat.div_pos h hm')
        omega
      · rw [Nat.div_eq_of_lt (Nat.lt_of_not_ge h)]
    rw [show (if m' ≤ i % m' + j % m' then 1 else 0) + j / m' + i / m' = (i + j) / m' by omega]
    split_ifs with hgm_le
    · rw [Nat.mod_eq_sub_mod hgm_le, Nat.mod_eq_of_lt (by omega)]
      conv_lhs => rw [show i + j = m' * g + (i + j - g * m') by rw [mul_comm]; omega,
        Nat.mul_add_div hm']
    · rw [Nat.mod_eq_of_lt (by omega), zero_add]
  dsimp only
  rw [hLHS, hComap, hfix_pow, show cyclicLog σ hσ γ = i from rfl,
    show cyclicLog σ hσ δ = j from rfl, cyclicLog_mul, hmg]
  have hunit_eq : u ^ (if g * m' ≤ i + j then g else 0) =
      u ^ (if m' ≤ i % m' + j % m' then 1 else 0) * u ^ (j / m') *
        (u ^ ((i + j) % (g * m') / m'))⁻¹ * u ^ (i / m') := by
    apply mul_right_cancel (b := u ^ ((i + j) % (g * m') / m'))
    rw [← pow_add, mul_assoc _ _ (u ^ _), mul_comm (u ^ (i / m')), ← mul_assoc,
      inv_mul_cancel_right, ← pow_add, ← pow_add, harith]
  simpa only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] using
    congrArg Units.val hunit_eq

private lemma crossedProductClass_carryTwoCocycle_zpow_eq [FiniteDimensional K L] [IsGalois K L]
    {σL : L ≃ₐ[K] L} (hσL : ∀ τ, τ ∈ Subgroup.zpowers σL) {g m' : ℕ} (hg : 0 < g)
    (hm'1 : 1 < m') (hmg : orderOf σL = g * m') (a : Kˣ) (e' : ℤ) :
    let instCyc : IsCyclic (L ≃ₐ[K] L) :=
      ⟨σL, fun τ ↦ Subgroup.mem_zpowers_iff.mp (hσL τ)⟩
    let _ := @IsCyclic.commGroup (L ≃ₐ[K] L) _ instCyc
    let M := IntermediateField.fixedField (Subgroup.zpowers (σL ^ m'))
    let σM : M ≃ₐ[K] M := AlgEquiv.restrictNormalHom M σL
    let tM : Mˣ := Units.map (algebraMap K M : K →* M) a
    ∃ (_ : Algebra.IsCentral K (GeneralizedCyclicAlgebra σM m' (tM ^ e')))
      (_ : IsSimpleRing (GeneralizedCyclicAlgebra σM m' (tM ^ e')))
      (_ : FiniteDimensional K (GeneralizedCyclicAlgebra σM m' (tM ^ e'))),
      orderOf σM = m' ∧
      deg K (GeneralizedCyclicAlgebra σM m' (tM ^ e')) = m' ∧
      BrauerGroup.crossedProductClass (carryTwoCocycle hσL a) ^ ((g : ℤ) * e') =
        BrauerGroup.mk (CSA.of K (GeneralizedCyclicAlgebra σM m' (tM ^ e'))) := by
  intro instCyc _ M σM tM
  have hm'_pos : 0 < m' := by omega
  let π : (L ≃ₐ[K] L) →* (M ≃ₐ[K] M) := AlgEquiv.restrictNormalHom M
  have _ : Normal K M := IsGalois.to_normal; have _ : IsGalois K M := inferInstance
  have hσM_gen : ∀ τ : M ≃ₐ[K] M, τ ∈ Subgroup.zpowers σM := fun τ ↦ by
    obtain ⟨γ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := M) (E := L) τ
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hσL γ)
    exact Subgroup.mem_zpowers_iff.mpr ⟨n, (map_zpow π σL n).symm⟩
  have hordM : orderOf σM = m' := orderOf_restrictNormalHom_zpowers hσL hg hm'_pos hmg
  have hfinKM : Module.finrank K M = m' := by
    rw [← IsGalois.card_aut_eq_finrank K M,
      ← orderOf_eq_card_of_forall_mem_zpowers hσM_gen, hordM]
  have hinnerM : σM.toRingEquiv.innerOrder = m' := (innerOrder_algEquiv_eq_orderOf σM).trans hordM
  have htM_fix : σM (((tM ^ e' : Mˣ) : M)) = ((tM ^ e' : Mˣ) : M) := by
    rw [show ((tM ^ e' : Mˣ) : M) = algebraMap K M ((a ^ e' : Kˣ) : K) by rw [← map_zpow]; rfl,
      σM.commutes]
  have htM_conj (y : M) : (σM ^ m') y = ((tM ^ e' : Mˣ) : M) * y * ((↑(tM ^ e')⁻¹ : M)) := by
    rw [← hordM, pow_orderOf_eq_one, AlgEquiv.one_apply, mul_comm _ y, mul_assoc, Units.mul_inv,
      mul_one]
  have hfixM (x : M) : σM (algebraMap M M x) = algebraMap M M x ↔
      x ∈ Set.range (algebraMap K M) :=
    ⟨fun hx ↦ (IsGalois.mem_range_algebraMap_iff_fixed x).mpr fun τ ↦ by
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hσM_gen τ)
      exact zpow_fixed_of_fixed (G := M ≃ₐ[K] M) hx n,
     fun ⟨c, hc⟩ ↦ hc ▸ σM.commutes c⟩
  have instC := isCentral_generalizedCyclicAlgebra σM m' (tM ^ e') hm'_pos hfixM hinnerM
    htM_fix htM_conj
  have instS := isSimpleRing_generalizedCyclicAlgebra M σM m' (tM ^ e') hm'_pos hinnerM
    htM_fix htM_conj
  have instFin := GeneralizedCyclicAlgebra.finiteDimensional_of_finiteDimensional σM m' (tM ^ e')
    hm'_pos htM_fix htM_conj
  have hdegM : deg K (GeneralizedCyclicAlgebra σM m' (tM ^ e')) = m' :=
    (deg_generalizedCyclicAlgebra (C := M) σM m' (tM ^ e') hm'_pos hfixM hinnerM htM_fix
      htM_conj).trans (by rw [deg_self, mul_one])
  have hπ (γ : L ≃ₐ[K] L) (x : M) : IsScalarTower.toAlgHom K M L (π γ x) =
      γ (IsScalarTower.toAlgHom K M L x) := AlgEquiv.restrictNormal_commutes γ M x
  refine ⟨instC, instS, instFin, hordM, hdegM, ?_⟩
  rw [mul_comm, zpow_mul, ← crossedProductClass_zpow, carryTwoCocycle_zpow,
    ← crossedProductClass_zpow, zpow_natCast]
  have hcoh := carryTwoCocycle_comap_cohomologous_pow hσL hg hm'_pos hmg (a ^ e')
  have hcomap := BrauerGroup.crossedProductClass_comap π (IsScalarTower.toAlgHom K M L) hπ
    (carryTwoCocycle hσM_gen (a ^ e'))
  obtain ⟨eCP⟩ := generalizedCyclicAlgebra_algEquiv_crossedProduct hσM_gen (a ^ e')
    (hfinKM ▸ hm'1)
  rw [hfinKM, map_zpow _ a e'] at eCP
  refine (BrauerGroup.crossedProductClass_eq_of_cohomologous hcoh).symm.trans (hcomap.trans ?_)
  rw [BrauerGroup.crossedProductClass_def]; exact (BrauerGroup.mk_eq_mk_of_algEquiv eCP).symm

end CarryCocycle

/-! ### 2. Polynomial, fraction-field, and Hahn-series `NoZeroDivisors` lemmas -/

@[expose] public section

/-- Tensoring `MvPolynomial σ k` over a field `k` with a `k`-algebra `D` having `NoZeroDivisors`
yields a ring with `NoZeroDivisors`. -/
theorem noZeroDivisors_mvPolynomial_tensorProduct {k : Type*} (σ : Type*) {D : Type*}
    [Field k] [Ring D] [Algebra k D] [NoZeroDivisors D] :
    NoZeroDivisors (MvPolynomial σ k ⊗[k] D) := by
  classical
  let R := MvPolynomial σ k; let A := AddMonoidAlgebra D (σ →₀ ℕ)
  let b := Module.Free.chooseBasis k D
  let leftHom : R →ₐ[k] A := AddMonoidAlgebra.mapAlgHom (σ →₀ ℕ) (Algebra.ofId k D)
  let rightHom : D →ₐ[k] A :=
    { toFun := AddMonoidAlgebra.single 0, map_one' := rfl
      map_mul' := fun _ _ ↦ by rw [AddMonoidAlgebra.single_mul_single, add_zero]
      map_zero' := AddMonoidAlgebra.single_zero 0, map_add' := AddMonoidAlgebra.single_add 0
      commutes' := fun c ↦ by
        change AddMonoidAlgebra.single 0 (algebraMap k D c) = algebraMap k A c
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single] }
  let φ : R ⊗[k] D →ₐ[k] A := Algebra.TensorProduct.lift leftHom rightHom fun p d ↦ by
    ext m
    change AddMonoidAlgebra.coeff (leftHom p * AddMonoidAlgebra.single 0 d) m =
      AddMonoidAlgebra.coeff (AddMonoidAlgebra.single 0 d * leftHom p) m
    rw [AddMonoidAlgebra.coeff_mul_single_zero, AddMonoidAlgebra.coeff_single_zero_mul,
      AddMonoidAlgebra.coeff_mapAlgHom, Algebra.ofId_apply]
    exact _root_.Algebra.commutes (p.coeff m) d
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]; intro z hz
    let e := TensorProduct.equivFinsuppOfBasisRight (M := R) b
    have hz_sum : z = ∑ i ∈ (e z).support, e z i ⊗ₜ[k] b i := by
      conv_lhs => rw [← e.symm_apply_apply z, ← (e z).sum_single, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum_single_index (by simp)]
    have hzero : ∀ i ∈ (e z).support, e z i = 0 := fun i hi ↦ by
      ext m
      have hm := congrArg (fun a : A ↦ a.coeff m) hz
      rw [hz_sum, map_sum, AddMonoidAlgebra.coeff_sum] at hm
      have hterm (j) : (φ (e z j ⊗ₜ[k] b j)).coeff m = (e z j).coeff m • b j := by
        rw [show φ (e z j ⊗ₜ[k] b j) = leftHom (e z j) * rightHom (b j) from
          Algebra.TensorProduct.lift_tmul _ _ _ _ _]
        change AddMonoidAlgebra.coeff (leftHom (e z j) * AddMonoidAlgebra.single 0 (b j)) m = _
        rw [AddMonoidAlgebra.coeff_mul_single_zero, AddMonoidAlgebra.coeff_mapAlgHom,
          Algebra.ofId_apply, _root_.Algebra.smul_def]
      have hcoeff : ∑ j ∈ (e z).support, (e z j).coeff m • b j = 0 := by
        simpa [Finset.sum_apply, hterm] using hm
      let l : Module.Free.ChooseBasisIndex k D →₀ k :=
        ∑ j ∈ (e z).support, Finsupp.single j ((e z j).coeff m)
      have hcomb : Finsupp.linearCombination k b l = 0 := by
        simp only [l, map_sum, Finsupp.linearCombination_single]; exact hcoeff
      simpa [l, Finsupp.sum_apply, Finsupp.single_apply, hi] using
        congrArg (fun f : _ →₀ k ↦ f i) (linearIndependent_iff.mp b.linearIndependent l hcomb)
    rw [hz_sum]; exact Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, TensorProduct.zero_tmul]
  exact Function.Injective.noZeroDivisors φ hφ_inj (map_zero _) (map_mul _)

/-- If `A` is an integral domain `k`-algebra over a field `k` and `A ⊗[k] D` has `NoZeroDivisors`,
then `FractionRing A ⊗[k] D` also has `NoZeroDivisors`. -/
theorem noZeroDivisors_fractionRing_tensorProduct {k A D : Type*} [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Ring D] [Algebra k D] [NoZeroDivisors (A ⊗[k] D)] :
    NoZeroDivisors (FractionRing A ⊗[k] D) := by
  classical
  let F := FractionRing A; let ι : A →ₐ[k] F := IsScalarTower.toAlgHom k A F
  let mapAD : A ⊗[k] D →ₐ[k] F ⊗[k] D := Algebra.TensorProduct.map ι (AlgHom.id k D)
  have hι_inj : Function.Injective ι := IsFractionRing.injective A F
  have hmap_inj : Function.Injective mapAD :=
    Module.Flat.rTensor_preserves_injective_linearMap ι.toLinearMap hι_inj
  have hclear : ∀ z : F ⊗[k] D, ∃ (r : A) (w : A ⊗[k] D),
      r ≠ 0 ∧ (algebraMap A F r ⊗ₜ[k] (1 : D)) * z = mapAD w := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul f d =>
      obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective A f
      refine ⟨s, a ⊗ₜ[k] d, nonZeroDivisors.ne_zero hs, ?_⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs)]; rfl
    | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨r₁, w₁, hr₁, h₁⟩ := ih₁; obtain ⟨r₂, w₂, hr₂, h₂⟩ := ih₂
      refine ⟨r₁ * r₂, (r₂ ⊗ₜ[k] 1) * w₁ + (r₁ ⊗ₜ[k] 1) * w₂, mul_ne_zero hr₁ hr₂, ?_⟩
      have hmul (x y : A) : mapAD (x ⊗ₜ[k] 1) * (algebraMap A F y ⊗ₜ[k] (1 : D)) =
          algebraMap A F (x * y) ⊗ₜ[k] (1 : D) := by
        change (algebraMap A F x ⊗ₜ[k] (1 : D)) * (algebraMap A F y ⊗ₜ[k] (1 : D)) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_mul]
      rw [mul_add, map_add, map_mul mapAD, map_mul mapAD, ← h₁, ← h₂, ← mul_assoc,
        ← mul_assoc, hmul r₂ r₁, hmul r₁ r₂, mul_comm r₂ r₁]
  refine ⟨fun {z₁ z₂} hz ↦ ?_⟩; by_contra hne; push Not at hne
  obtain ⟨r₁, w₁, hr₁, hw₁⟩ := hclear z₁; obtain ⟨r₂, w₂, hr₂, hw₂⟩ := hclear z₂
  have hunit (r : A) (hr : r ≠ 0) : IsUnit (algebraMap A F r ⊗ₜ[k] (1 : D)) := by
    have hf : algebraMap A F r ≠ 0 :=
      fun h ↦ hr (hι_inj (show ι r = ι 0 from h.trans (map_zero ι).symm))
    exact ⟨⟨algebraMap A F r ⊗ₜ[k] 1, (algebraMap A F r)⁻¹ ⊗ₜ[k] 1,
      by simp [Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ hf,
        Algebra.TensorProduct.one_def],
      by simp [Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hf,
        Algebra.TensorProduct.one_def]⟩, rfl⟩
  have hw₁_ne : w₁ ≠ 0 :=
    fun h ↦ hne.1 <| (hunit r₁ hr₁).mul_right_eq_zero.mp (by rw [hw₁, h, map_zero])
  have hw₂_ne : w₂ ≠ 0 :=
    fun h ↦ hne.2 <| (hunit r₂ hr₂).mul_right_eq_zero.mp (by rw [hw₂, h, map_zero])
  have hprod : mapAD (w₁ * w₂) = 0 := by
    rw [map_mul, ← hw₁, ← hw₂]
    have hc : ∀ x : F ⊗[k] D, Commute x (algebraMap A F r₂ ⊗ₜ[k] (1 : D)) := fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul f _ => simp [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul, mul_comm f]
      | add _ _ ha hb => exact ha.add_left hb
    rw [mul_assoc, ← mul_assoc z₁, (hc z₁).eq, mul_assoc, ← mul_assoc _ _ (z₁ * z₂),
      hz, mul_zero]
  exact mul_ne_zero hw₁_ne hw₂_ne (hmap_inj (hprod.trans (map_zero mapAD).symm))

end

section HahnHelpers

private def HahnField (F : Type u) [Zero F] : Type u := HahnSeries ℤ F

private noncomputable instance {F : Type u} [Field F] : Field (HahnField F) :=
  inferInstanceAs (Field (HahnSeries ℤ F))

private noncomputable instance {F : Type u} [Field F] : Algebra F (HahnField F) :=
  HahnSeries.instAlgebra (Γ := ℤ) (R := F) (A := F)

private noncomputable def hahnFieldEquiv (F : Type u) [Field F] :
    HahnField F ≃+* HahnSeries ℤ F := RingEquiv.refl _

private lemma hahnFieldEquiv_algebraMap {F : Type u} [Field F] (c : F) :
    hahnFieldEquiv F (algebraMap F (HahnField F) c) = HahnSeries.C c := rfl

private noncomputable def hahnFieldTensorHom (F D : Type u) [Field F] [Ring D] [Algebra F D] :
    HahnField F ⊗[F] D →+* HahnSeries ℤ D :=
  let leftH : HahnField F →ₐ[F] HahnSeries ℤ D :=
    { (HahnSeries.mapRingHom (algebraMap F D)).comp (hahnFieldEquiv F).toRingHom with
      commutes' := fun c ↦ by
        ext g
        change (HahnSeries.mapRingHom (algebraMap F D) (HahnSeries.C c)).coeff g =
          (HahnSeries.C (algebraMap F D c)).coeff g
        rw [HahnSeries.coeff_mapRingHom, HahnSeries.C_apply, HahnSeries.C_apply,
          HahnSeries.coeff_single, HahnSeries.coeff_single]; split_ifs <;> simp }
  let rightH : D →ₐ[F] HahnSeries ℤ D := { HahnSeries.C with commutes' := fun _ ↦ rfl }
  (Algebra.TensorProduct.lift leftH rightH fun s d ↦ by
    change HahnSeries.mapRingHom (algebraMap F D) (hahnFieldEquiv F s) * HahnSeries.C d =
      HahnSeries.C d * HahnSeries.mapRingHom (algebraMap F D) (hahnFieldEquiv F s)
    ext g
    rw [HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero, HahnSeries.coeff_single_zero_mul,
      HahnSeries.coeff_mapRingHom]
    exact _root_.Algebra.commutes _ d).toRingHom

private lemma hahnFieldTensorHom_tmul {F D : Type u} [Field F] [Ring D] [Algebra F D]
    (s : HahnField F) (d : D) :
    hahnFieldTensorHom F D (s ⊗ₜ[F] d) =
      HahnSeries.mapRingHom (algebraMap F D) (hahnFieldEquiv F s) * HahnSeries.C d :=
  Algebra.TensorProduct.lift_tmul _ _ _ s d

private lemma hahnFieldTensorHom_injective (F D : Type u) [Field F] [Ring D] [Algebra F D]
    [FiniteDimensional F D] : Function.Injective (hahnFieldTensorHom F D) := by
  rw [injective_iff_map_eq_zero]; intro z hz
  let b := Module.finBasis F D; let bL := b.baseChange (HahnField F)
  have hz_sum : z = ∑ i, bL.repr z i ⊗ₜ[F] b i := by
    conv_lhs => rw [← bL.sum_repr z]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hzero (i) : bL.repr z i = 0 := (hahnFieldEquiv F).injective <| by
    rw [map_zero]; ext g
    have h0 := congrArg (fun s : HahnSeries ℤ D ↦ s.coeff g) hz
    rw [hz_sum, map_sum, HahnSeries.coeff_sum, HahnSeries.coeff_zero] at h0
    have hcoeff : ∑ j, (hahnFieldEquiv F (bL.repr z j)).coeff g • b j = 0 :=
      (Finset.sum_congr rfl fun j _ ↦ by
        rw [hahnFieldTensorHom_tmul, HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero,
          HahnSeries.coeff_mapRingHom, _root_.Algebra.smul_def]).symm.trans h0
    exact Fintype.linearIndependent_iff.mp b.linearIndependent _ hcoeff i
  rw [hz_sum]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hzero i, TensorProduct.zero_tmul]

private lemma hahnSeries_sum_ne_zero {Γ D ι : Type*} [LinearOrder Γ] [Ring D] {s : Finset ι}
    {f : ι → HahnSeries Γ D} {r : ι} (hr : r ∈ s) (hr_ne : (f r).orderTop ≠ ⊤)
    (hlt : ∀ i ∈ s, i ≠ r → (f r).orderTop < (f i).orderTop) : ∑ i ∈ s, f i ≠ 0 := by
  classical
  have htail : ∀ t : Finset ι, (∀ i ∈ t, (f r).orderTop < (f i).orderTop) →
      (f r).orderTop < (∑ i ∈ t, f i).orderTop := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _; simpa using lt_top_iff_ne_top.mpr hr_ne
    | insert a t ha ih =>
      intro h'; rw [Finset.sum_insert ha]
      exact lt_of_lt_of_le (lt_min (h' a (Finset.mem_insert_self a t))
        (ih fun i hi ↦ h' i (Finset.mem_insert_of_mem hi)))
        HahnSeries.min_orderTop_le_orderTop_add
  have hlt_rest := htail (s.erase r) fun i hi ↦
    hlt i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  intro hsum; rw [← Finset.add_sum_erase s f hr] at hsum
  exact hlt_rest.ne (by rw [eq_neg_of_add_eq_zero_left hsum, HahnSeries.orderTop_neg])

end HahnHelpers

/-! ### 3. Unconditional cyclic Hahn division algebra step -/

section CyclicHahnStep

private lemma hahnSeries_single_one_zpow {R : Type*} [Field R] (e : ℤ) :
    (HahnSeries.single (1 : ℤ) (1 : R)) ^ e = HahnSeries.single e (1 : R) := by
  have hne : HahnSeries.single (1 : ℤ) (1 : R) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  induction e using Int.induction_on with
  | zero => simp [HahnSeries.single_zero_one]
  | succ n ih => rw [zpow_add₀ hne, zpow_one, ih, HahnSeries.single_mul_single, one_mul]
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add₀ hne, zpow_neg_one]
    apply mul_right_cancel₀ hne
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one, ih, HahnSeries.single_mul_single, one_mul,
      neg_add_cancel_right]

private lemma withTop_coprime_strict_min_unique {m' : ℕ} (hm' : 0 < m') (e' : ℤ)
    (hcop : Nat.Coprime m' e'.natAbs) {R : Type*} [Ring R]
    {a : Fin m' → HahnSeries ℤ R} (hne : ∃ i : Fin m', a i ≠ 0) :
    let w : Fin m' → WithTop ℤ := fun i ↦ (m' : ℕ) • (a i).orderTop + ↑((i : ℤ) * e')
    ∃ r : Fin m', w r ≠ ⊤ ∧ ∀ s : Fin m', s ≠ r → w r < w s := by
  intro w; obtain ⟨i₀, hi₀⟩ := hne
  have hne_top (i : Fin m') (ha : a i ≠ 0) : ∃ g : ℤ, w i = ↑((m' : ℤ) * g + (i : ℤ) * e') := by
    obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_eq_top.not.mpr ha)
    exact ⟨g, by change (m' : ℕ) • (a i).orderTop + _ = _; rw [← hg, ← WithTop.coe_nsmul,
      ← WithTop.coe_add, nsmul_eq_mul]⟩
  obtain ⟨g₀, hg₀⟩ := hne_top i₀ hi₀; have _ : Nonempty (Fin m') := ⟨⟨0, hm'⟩⟩
  obtain ⟨r, -, hr_min⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  have hr_ne : w r ≠ ⊤ :=
    ne_top_of_le_ne_top (hg₀ ▸ WithTop.coe_ne_top) (hr_min i₀ (Finset.mem_univ _))
  refine ⟨r, hr_ne, fun s hsr ↦ lt_of_le_of_ne (hr_min s (Finset.mem_univ _)) fun heq ↦ ?_⟩
  have hnsmul_top : (m' : ℕ) • (⊤ : WithTop ℤ) = ⊤ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm'.ne'; simp [succ_nsmul]
  have ha_ne (i : Fin m') (hi : w i ≠ ⊤) : a i ≠ 0 := fun h0 ↦ hi <| by
    change (m' : ℕ) • (a i).orderTop + _ = ⊤
    rw [h0, HahnSeries.orderTop_zero, hnsmul_top, WithTop.top_add]
  obtain ⟨g₁, hg₁⟩ := hne_top r (ha_ne r hr_ne)
  obtain ⟨g₂, hg₂⟩ := hne_top s (ha_ne s (heq ▸ hr_ne))
  have hcoe := WithTop.coe_injective (hg₁.symm.trans (heq.trans hg₂))
  have hcopZ : IsCoprime (m' : ℤ) e' := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]; exact hcop
  have hdvd : (m' : ℤ) ∣ ((r : ℤ) - (s : ℤ)) :=
    hcopZ.dvd_of_dvd_mul_right ⟨g₂ - g₁, by linarith⟩
  obtain ⟨q, hq⟩ := hdvd; have hr_bd := r.isLt; have hs_bd := s.isLt
  have hq0 : q = 0 := by by_contra hqn; rcases Int.lt_or_gt_of_ne hqn with _ | _ <;> nlinarith
  have hrs : (r : ℤ) = (s : ℤ) := sub_eq_zero.mp (hq.trans (by simp [hq0]))
  exact hsr (Fin.ext (by omega))

private noncomputable def cyclicShiftPerm (m : ℕ) [NeZero m] : Equiv.Perm (Fin m) :=
  Equiv.addRight (1 : Fin m)

private lemma cyclicShiftPerm_pow {m : ℕ} (hm1 : 1 < m) (i : ℕ) (j : Fin m) :
    have _ : NeZero m := ⟨by omega⟩
    (cyclicShiftPerm m ^ i) j = j + ⟨i % m, Nat.mod_lt i (by omega)⟩ := by
  intro _; induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Fin.ext_iff]
    change (((j + ⟨i % m, Nat.mod_lt i (by omega)⟩ : Fin m) + (1 : Fin m) : Fin m) : ℕ) =
      ((j + ⟨(i + 1) % m, Nat.mod_lt (i + 1) (by omega)⟩ : Fin m) : ℕ)
    rw [Fin.val_add, Fin.val_add, Fin.val_add, show ((1 : Fin m) : ℕ) = 1 % m from rfl,
      Nat.mod_eq_of_lt hm1]; simp only [Nat.add_mod_mod, Nat.mod_add_mod, add_assoc]

private lemma orderOf_cyclicShift_aut (k : Type u) [Field k] {m : ℕ} (hm1 : 1 < m) :
    have _ : NeZero m := ⟨by omega⟩
    let ρR : MvPolynomial (Fin m) k ≃ₐ[k] MvPolynomial (Fin m) k :=
      MvPolynomial.renameEquiv k (cyclicShiftPerm m)
    let σF := IsFractionRing.ringEquivOfRingEquivHom
      (MvPolynomial (Fin m) k) (FractionRing (MvPolynomial (Fin m) k)) ρR.toRingEquiv
    orderOf σF = m := by
  intro _ ρR σF; have hm : 0 < m := by omega
  let toR : (MvPolynomial (Fin m) k ≃ₐ[k] MvPolynomial (Fin m) k) →*
      (MvPolynomial (Fin m) k ≃+* MvPolynomial (Fin m) k) :=
    { toFun := AlgEquiv.toRingEquiv, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hρR_pow (n : ℕ) : ρR ^ n = MvPolynomial.renameEquiv k (cyclicShiftPerm m ^ n) := by
    induction n with
    | zero => apply AlgEquiv.coe_toAlgHom_injective; apply MvPolynomial.algHom_ext; intro i; simp
    | succ n ih =>
      rw [pow_succ', ih]; apply AlgEquiv.coe_toAlgHom_injective; apply MvPolynomial.algHom_ext
      intro i; simp [pow_succ', ρR]
  rw [orderOf_injective (IsFractionRing.ringEquivOfRingEquivHom _ _)
    (IsFractionRing.ringEquivOfRingEquivHom_injective _ _) ρR.toRingEquiv, orderOf_eq_iff hm]
  refine ⟨?_, fun i hi hi0 hpow ↦ ?_⟩
  · have hpow_alg : ρR ^ m = 1 := by
      rw [hρR_pow m, show cyclicShiftPerm m ^ m = 1 from
        Equiv.Perm.ext fun j ↦ by simp [cyclicShiftPerm_pow hm1]]
      apply AlgEquiv.coe_toAlgHom_injective; apply MvPolynomial.algHom_ext; intro i; simp
    exact (map_pow toR ρR m).symm.trans (congrArg toR hpow_alg)
  · have hp := congrArg (fun f : MvPolynomial (Fin m) k ≃+* MvPolynomial (Fin m) k ↦
      MvPolynomial.eval (fun j : Fin m ↦ if j = 0 then (1 : k) else 0)
        (f (MvPolynomial.X (0 : Fin m)))) hpow
    have hlhs : (ρR.toRingEquiv ^ i) (MvPolynomial.X (0 : Fin m)) =
        MvPolynomial.X ((cyclicShiftPerm m ^ i) (0 : Fin m)) := by
      rw [show ρR.toRingEquiv ^ i = (ρR ^ i).toRingEquiv from (map_pow toR ρR i).symm, hρR_pow]
      exact MvPolynomial.rename_X _ 0
    rw [hlhs, show (1 : MvPolynomial (Fin m) k ≃+* MvPolynomial (Fin m) k)
        (MvPolynomial.X (0 : Fin m)) = MvPolynomial.X 0 from rfl,
      MvPolynomial.eval_X, MvPolynomial.eval_X, cyclicShiftPerm_pow hm1, zero_add] at hp
    have hne0 : (⟨i % m, Nat.mod_lt i hm⟩ : Fin m) ≠ 0 := fun h ↦
      hi0.ne' ((Nat.mod_eq_of_lt hi).symm.trans (congrArg Fin.val h))
    simp [hne0] at hp

private lemma generalizedCyclicAlgebra_leftBasis_mul {K M : Type u} [Field K] [Field M]
    [Algebra K M] (σM : M ≃ₐ[K] M) (m' : ℕ) (tM : Mˣ) (hm' : 0 < m')
    (htM_fix : σM (tM : M) = (tM : M))
    (htM_conj : ∀ y : M, (σM ^ m') y = (tM : M) * y * ((tM⁻¹ : Mˣ) : M))
    (A : Type u) [Ring A] [Algebra K A] :
    let εM := GeneralizedCyclicAlgebra σM m' tM
    let A_M := A ⊗[K] M
    let σM_A : A_M ≃ₐ[K] A_M := Algebra.TensorProduct.congr AlgEquiv.refl σM
    let tM_A : A_M := (1 : A) ⊗ₜ[K] (tM : M)
    ∃ eM : A ⊗[K] εM ≃ₗ[K] (Fin m' → A_M),
      ∀ (x y : A ⊗[K] εM) (t : Fin m'),
        eM (x * y) t = ∑ p : Fin m', eM x p * (σM_A ^ (p : ℕ)) (eM y (t - p)) *
          (if m' ≤ (p : ℕ) + ((t - p : Fin m') : ℕ) then tM_A else 1) := by
  intro εM A_M σM_A tM_A; have _ : NeZero m' := ⟨hm'.ne'⟩
  let inc := GeneralizedCyclicAlgebra.inc σM m' tM
  let gen := GeneralizedCyclicAlgebra.gen σM m' tM
  let eB := GeneralizedCyclicAlgebra.leftBasisEquiv σM m' tM hm' htM_fix htM_conj
  let ins (i : Fin m') : A_M →ₗ[K] A ⊗[K] εM := TensorProduct.lift <| LinearMap.mk₂ K
    (fun u y ↦ u ⊗ₜ[K] (inc y * gen ^ (i : ℕ)))
    (fun _ _ _ ↦ by simp [TensorProduct.add_tmul])
    (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul'])
    (fun _ _ _ ↦ by simp [map_add, add_mul, TensorProduct.tmul_add])
    (fun _ _ _ ↦ by simp [map_smul, TensorProduct.tmul_smul])
  let fwd : A ⊗[K] εM →ₗ[K] (Fin m' → A_M) := TensorProduct.lift <| LinearMap.mk₂ K
    (fun u z i ↦ u ⊗ₜ[K] (eB.symm z i))
    (fun _ _ _ ↦ by ext i; simp [TensorProduct.add_tmul])
    (fun _ _ _ ↦ by ext i; simp [TensorProduct.smul_tmul'])
    (fun _ _ _ ↦ by ext i; simp [map_add, TensorProduct.tmul_add])
    (fun _ _ _ ↦ by ext i; simp [map_smul, TensorProduct.tmul_smul])
  have hins_eval (i j : Fin m') (w : A_M) : fwd (ins i w) j = if j = i then w else 0 := by
    induction w using TensorProduct.inductionOn with
    | tmul u y =>
      let c : Fin m' → M := fun t ↦ if t = i then y else 0
      have hgen_sym : eB c = inc y * gen ^ (i : ℕ) := by
        rw [GeneralizedCyclicAlgebra.leftBasisEquiv_apply, Finset.sum_eq_single i]
        · simp [c, inc, gen]
        · intro t _ hti; simp [c, hti]
        · exact fun h ↦ absurd (Finset.mem_univ i) h
      change u ⊗ₜ[K] (eB.symm (inc y * gen ^ (i : ℕ)) j) = _
      rw [← hgen_sym, eB.symm_apply_apply]; dsimp only [c]; split_ifs <;> simp
    | add _ _ h₁ h₂ =>
      rw [map_add (ins i), map_add fwd, Pi.add_apply, h₁, h₂]; split_ifs <;> simp
  let eM : A ⊗[K] εM ≃ₗ[K] (Fin m' → A_M) := LinearEquiv.ofLinearMap fwd
    { toFun := fun v ↦ ∑ i : Fin m', ins i (v i)
      map_add' := fun _ _ ↦ by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [map_smul, Finset.smul_sum] }
    (LinearMap.ext fun v ↦ funext fun j ↦ by
      change fwd (∑ i : Fin m', ins i (v i)) j = v j
      rw [map_sum, Finset.sum_apply]; simp_rw [hins_eval]
      rw [Finset.sum_ite_eq Finset.univ j v]; split_ifs <;> simp_all)
    (TensorProduct.ext' fun u z ↦ by
      have hz_eq : z = ∑ i : Fin m', inc (eB.symm z i) * gen ^ (i : ℕ) := by
        have h0 := (eB.apply_symm_apply z).symm
        rwa [GeneralizedCyclicAlgebra.leftBasisEquiv_apply] at h0
      change (∑ i : Fin m', u ⊗ₜ[K] (inc (eB.symm z i) * gen ^ (i : ℕ))) = u ⊗ₜ[K] z
      rw [← TensorProduct.tmul_sum, ← hz_eq])
  refine ⟨eM, fun x y t ↦ ?_⟩
  have hins_tm (p : Fin m') (u : A) (y : M) :
      ins p (u ⊗ₜ[K] y) = u ⊗ₜ[K] (inc y * gen ^ (p : ℕ)) := rfl
  have hins_mul (p q : Fin m') (a b : A_M) : ins p a * ins q b = ins (p + q)
      (a * (σM_A ^ (p : ℕ)) b * (if m' ≤ (p : ℕ) + (q : ℕ) then tM_A else 1)) := by
    induction a using TensorProduct.inductionOn with
    | tmul u₁ y₁ =>
      induction b using TensorProduct.inductionOn with
      | tmul u₂ y₂ =>
        have hσp : (σM_A ^ (p : ℕ)) (u₂ ⊗ₜ[K] y₂) = u₂ ⊗ₜ[K] (σM ^ (p : ℕ)) y₂ := by
          induction (p : ℕ) with
          | zero => rfl
          | succ n ih =>
            rw [pow_succ', AlgEquiv.mul_apply, ih, pow_succ', AlgEquiv.mul_apply]
            dsimp only [σM_A]
            rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]; rfl
        have hwrap : gen ^ ((p : ℕ) + (q : ℕ)) =
            inc (if m' ≤ (p : ℕ) + (q : ℕ) then (tM : M) else 1) *
              gen ^ ((p + q : Fin m') : ℕ) := by
          change gen ^ _ = _ * gen ^ (((p : ℕ) + (q : ℕ)) % m'); split_ifs with hle
          · rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega),
              ← GeneralizedCyclicAlgebra.gen_pow_eq, ← pow_add, Nat.add_sub_cancel' hle]
          · rw [Nat.mod_eq_of_lt (by omega), map_one, one_mul]
        rw [hins_tm, hins_tm, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc (inc y₁),
          ← mul_assoc (gen ^ (p : ℕ)), GeneralizedCyclicAlgebra.gen_pow_mul_inc, mul_assoc,
          ← pow_add, hwrap, hσp]
        split_ifs with hle
        · rw [show (u₁ ⊗ₜ[K] y₁) * (u₂ ⊗ₜ[K] (σM ^ (p : ℕ)) y₂) * tM_A =
              (u₁ * u₂) ⊗ₜ[K] (y₁ * (σM ^ (p : ℕ)) y₂ * (tM : M)) by
            dsimp only [tM_A]
            rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one],
            hins_tm, map_mul, map_mul]; simp only [mul_assoc]; rfl
        · rw [mul_one, Algebra.TensorProduct.tmul_mul_tmul, hins_tm, map_one, one_mul, map_mul,
            mul_assoc]
      | add _ _ h₁ h₂ => simp only [map_add, mul_add, add_mul, h₁, h₂]
    | add _ _ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
  conv_lhs => rw [(eM.symm_apply_apply x).symm, (eM.symm_apply_apply y).symm]
  change eM ((∑ p : Fin m', ins p (eM x p)) * (∑ q : Fin m', ins q (eM y q))) t = _
  rw [Finset.sum_mul, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single (t - p)]
  · rw [hins_mul]; exact (hins_eval _ _ _).trans (ite_eq_left (add_sub_cancel p t).symm)
  · intro q _ hq; rw [hins_mul]
    exact (hins_eval _ _ _).trans (ite_eq_right fun h ↦ hq (eq_sub_of_add_eq' h.symm))
  · exact fun h ↦ absurd (Finset.mem_univ _) h

section HahnSwap

variable {k K₀ F D : Type u} [Field k] [Field K₀] [Field F]
  [Algebra k F] [Algebra K₀ F] [Ring D] [Algebra k D]

private noncomputable def hahnSwapCoeffEmb : HahnField K₀ →+* HahnSeries ℤ (F ⊗[k] D) :=
  (HahnSeries.mapRingHom
    ((Algebra.TensorProduct.includeLeftRingHom (R := k) (A := F) (B := D)).comp
      (algebraMap K₀ F))).comp (hahnFieldEquiv K₀).toRingHom

private abbrev IsHahnSwapHom [Algebra k (HahnField K₀)]
    (φ : (HahnField K₀ ⊗[k] D) ⊗[HahnField K₀]
      (HahnField K₀ ⊗[K₀] F) →+* HahnSeries ℤ (F ⊗[k] D)) : Prop :=
  ∀ (c : HahnField K₀) (d : D) (s : HahnField K₀) (f : F),
    φ ((c ⊗ₜ[k] d) ⊗ₜ[HahnField K₀] (s ⊗ₜ[K₀] f)) =
      hahnSwapCoeffEmb (k := k) (K₀ := K₀) (F := F) (D := D) (c * s) *
        HahnSeries.C (f ⊗ₜ[k] d)

private lemma hahnSwapCoeffEmb_comm_series (s : HahnField K₀) (x : HahnSeries ℤ (F ⊗[k] D)) :
    hahnSwapCoeffEmb (k := k) (K₀ := K₀) (F := F) (D := D) s * x =
      x * hahnSwapCoeffEmb (k := k) (K₀ := K₀) (F := F) (D := D) s := by
  have hcomm (c : K₀) (z : F ⊗[k] D) :
      (algebraMap K₀ F c ⊗ₜ[k] (1 : D)) * z = z * (algebraMap K₀ F c ⊗ₜ[k] (1 : D)) := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_comm]
    | add _ _ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂]
  ext g; rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul]
  refine Finset.sum_equiv (Equiv.prodComm _ _)
    (fun _ ↦ Finset.swap_mem_antidiagonal.symm) fun ij _ ↦ ?_
  simpa [hahnSwapCoeffEmb] using hcomm ((hahnFieldEquiv K₀ s).coeff ij.1) (x.coeff ij.2)

private lemma hahnSwapCoeffEmb_K₀ (r : K₀) :
    hahnSwapCoeffEmb (k := k) (K₀ := K₀) (F := F) (D := D)
        (algebraMap K₀ (HahnField K₀) r) =
      HahnSeries.C (algebraMap K₀ F r ⊗ₜ[k] 1) := by
  ext g
  simp only [hahnSwapCoeffEmb, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    hahnFieldEquiv_algebraMap, HahnSeries.coeff_mapRingHom, HahnSeries.C_apply,
    HahnSeries.coeff_single]; split_ifs <;> simp

private lemma hahnSwapToHahn_injective [Algebra k K₀] [IsScalarTower k K₀ F]
    [Algebra k (HahnField K₀)] [FiniteDimensional K₀ F] [FiniteDimensional k D]
    {φ} (hφ : IsHahnSwapHom (k := k) (K₀ := K₀) (F := F) (D := D) φ) :
    Function.Injective φ := by
  let K := HahnField K₀; rw [injective_iff_map_eq_zero]; intro z hz
  let bD := Module.finBasis k D; let bF := Module.finBasis K₀ F
  let bProd := (bD.baseChange K).tensorProduct (bF.baseChange K)
  have hz_sum :
      z = ∑ p, ((bProd.repr z p) ⊗ₜ[k] bD p.1) ⊗ₜ[K] ((1 : K) ⊗ₜ[K₀] bF p.2) := by
    conv_lhs => rw [← bProd.sum_repr z]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [Module.Basis.tensorProduct_apply, Module.Basis.baseChange_apply,
        Module.Basis.baseChange_apply, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]
  have hzero (p) : bProd.repr z p = 0 := (hahnFieldEquiv K₀).injective <| by
    rw [map_zero]; ext g
    have h0 := congrArg (fun s : HahnSeries ℤ (F ⊗[k] D) ↦ s.coeff g) hz
    rw [hz_sum, map_sum, HahnSeries.coeff_sum, HahnSeries.coeff_zero] at h0
    let a := fun q ↦ (hahnFieldEquiv K₀ (bProd.repr z q)).coeff g
    have hsum : ∑ q, (a q • bF q.2) ⊗ₜ[k] bD q.1 = 0 :=
      (Finset.sum_congr rfl fun q _ ↦ by
        rw [hφ, mul_one, HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero,
          hahnSwapCoeffEmb, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          HahnSeries.coeff_mapRingHom, RingHom.comp_apply,
          Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, ← Algebra.smul_def]).trans h0
    let proj : F ⊗[k] D →ₗ[k] K₀ := (TensorProduct.rid k K₀).toLinearMap.comp
      (TensorProduct.map ((bF.coord p.2).restrictScalars k) (bD.coord p.1))
    have hproj := congrArg proj hsum; rw [map_sum, map_zero] at hproj
    have hev (q) : proj ((a q • bF q.2) ⊗ₜ[k] bD q.1) = if q = p then a q else 0 := by
      simp only [proj, LinearMap.comp_apply, TensorProduct.map_tmul,
        LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul,
        map_smul, bF.coord_apply, bD.coord_apply]
      split_ifs with hq
      · subst hq; simp [Module.Basis.repr_self]
      · by_cases h1 : q.1 = p.1
        · have h2 : q.2 ≠ p.2 := fun h ↦ hq (Prod.ext h1 h)
          simp [Module.Basis.repr_self, h2]
        · simp [Module.Basis.repr_self, h1]
    simp_rw [hev] at hproj; rw [Finset.sum_ite_eq' Finset.univ p a] at hproj
    simpa [a] using hproj
  rw [hz_sum]
  exact Finset.sum_eq_zero fun p _ ↦ by
    rw [hzero p, TensorProduct.zero_tmul, TensorProduct.zero_tmul]

private lemma hahnSwapToHahn_congr_σ [Algebra k K₀] [IsScalarTower k K₀ F]
    [Algebra k (HahnField K₀)] (σF : F ≃ₐ[K₀] F) {φ}
    (hφ : IsHahnSwapHom (k := k) (K₀ := K₀) (F := F) (D := D) φ)
    (u : HahnField K₀ ⊗[k] D) (y : HahnField K₀ ⊗[K₀] F) :
    let K := HahnField K₀
    let σFD : (F ⊗[k] D) ≃ₐ[k] (F ⊗[k] D) :=
      Algebra.TensorProduct.congr (σF.restrictScalars k) AlgEquiv.refl
    φ (u ⊗ₜ[K] Algebra.TensorProduct.congr (AlgEquiv.refl (R := K)) σF y) =
      HahnSeries.mapRingHom σFD.toRingHom (φ (u ⊗ₜ[K] y)) := by
  intro K σFD
  induction u using TensorProduct.inductionOn with
  | tmul c d =>
    induction y using TensorProduct.inductionOn with
    | tmul s f =>
      change φ ((c ⊗ₜ[k] d) ⊗ₜ[K] (s ⊗ₜ[K₀] σF f)) = _
      rw [hφ, hφ, (HahnSeries.mapRingHom σFD.toRingHom).map_mul]; congr 1
      · ext g
        simp only [hahnSwapCoeffEmb, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
          RingHom.coe_coe, HahnSeries.coeff_mapRingHom,
          Algebra.TensorProduct.includeLeftRingHom_apply]
        change algebraMap K₀ F ((hahnFieldEquiv K₀ (c * s)).coeff g) ⊗ₜ[k] (1 : D) =
          σFD (algebraMap K₀ F ((hahnFieldEquiv K₀ (c * s)).coeff g) ⊗ₜ[k] (1 : D))
        dsimp only [σFD]; rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
        exact congrArg₂ (· ⊗ₜ[k] ·) (σF.commutes _).symm rfl
      · ext g; simp only [HahnSeries.coeff_mapRingHom, HahnSeries.C_apply,
          HahnSeries.coeff_single]; split_ifs <;> rfl
    | add _ _ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]

private lemma hahnSwapToHahn_unif_zpow [Algebra k (HahnField K₀)] {φ}
    (hφ : IsHahnSwapHom (k := k) (K₀ := K₀) (F := F) (D := D) φ) (e' : ℤ) (u : HahnField K₀)
    (hu : hahnFieldEquiv K₀ u = HahnSeries.single e' (1 : K₀)) :
    let K := HahnField K₀
    φ ((1 : K ⊗[k] D) ⊗ₜ[K] algebraMap K (K ⊗[K₀] F) u) =
      HahnSeries.single e' (1 : F ⊗[k] D) := by
  intro K
  have htm : (1 : K ⊗[k] D) ⊗ₜ[K] algebraMap K (K ⊗[K₀] F) u =
      (u ⊗ₜ[k] (1 : D)) ⊗ₜ[K] ((1 : K) ⊗ₜ[K₀] (1 : F)) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      show u ⊗ₜ[K₀] (1 : F) = u • ((1 : K) ⊗ₜ[K₀] (1 : F)) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    change (u • ((1 : K) ⊗ₜ[k] (1 : D))) ⊗ₜ[K] _ = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [htm, hφ, mul_one, hahnSwapCoeffEmb, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, hu]
  ext g
  simp only [HahnSeries.coeff_mapRingHom, HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero,
    HahnSeries.coeff_single]
  split_ifs with hg
  · subst hg
    rw [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply, map_one,
      Algebra.TensorProduct.one_def, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  · simp

private lemma exists_hahnSwapToHahn [Algebra k K₀] [IsScalarTower k K₀ F]
    [Algebra k (HahnField K₀)] [IsScalarTower k K₀ (HahnField K₀)] :
    ∃ φ, IsHahnSwapHom (k := k) (K₀ := K₀) (F := F) (D := D) φ := by
  let K := HahnField K₀; let FD := F ⊗[k] D; let H := HahnSeries ℤ FD
  let emb : K →+* H := hahnSwapCoeffEmb (k := k) (K₀ := K₀) (F := F) (D := D)
  have hcommEmb := hahnSwapCoeffEmb_comm_series (k := k) (K₀ := K₀) (F := F) (D := D)
  let _ : Algebra K H := emb.toAlgebra' hcommEmb
  let leftKD : K →ₐ[k] H :=
    { emb with
      commutes' := fun r ↦ by
        change emb (algebraMap k K r) = HahnSeries.C (algebraMap k FD r)
        rw [IsScalarTower.algebraMap_apply k K₀ K, hahnSwapCoeffEmb_K₀,
          ← IsScalarTower.algebraMap_apply k K₀ F, Algebra.TensorProduct.algebraMap_apply] }
  let rightKD : D →ₐ[k] H :=
    { (HahnSeries.C : FD →+* H).comp Algebra.TensorProduct.includeRight.toRingHom with
      commutes' := fun r ↦ by
        change HahnSeries.C ((1 : F) ⊗ₜ[k] algebraMap k D r) = HahnSeries.C (algebraMap k FD r)
        rw [Algebra.TensorProduct.algebraMap_apply, ← mul_one (algebraMap k F r),
          ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one] }
  have hcommKD (s : K) (d : D) : Commute (leftKD s) (rightKD d) := hcommEmb s (rightKD d)
  let φKD_k := Algebra.TensorProduct.lift leftKD rightKD hcommKD
  have hφKD_k (c : K) (d : D) :
      φKD_k (c ⊗ₜ[k] d) = emb c * HahnSeries.C ((1 : F) ⊗ₜ[k] d) :=
    Algebra.TensorProduct.lift_tmul leftKD rightKD hcommKD c d
  let φKD : K ⊗[k] D →ₐ[K] H :=
    { φKD_k.toRingHom with
      commutes' := fun s ↦ by
        change φKD_k (s ⊗ₜ[k] (1 : D)) = emb s; rw [hφKD_k]
        change emb s * HahnSeries.C 1 = emb s; rw [map_one, mul_one] }
  let _ : Algebra K₀ FD := Algebra.ofModule'
    (fun r x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul f d =>
        change (r • ((1 : F) ⊗ₜ[k] (1 : D))) * (f ⊗ₜ[k] d) = r • (f ⊗ₜ[k] d)
        simp [TensorProduct.smul_tmul', Algebra.TensorProduct.tmul_mul_tmul]
      | add _ _ h₁ h₂ => rw [mul_add, smul_add, h₁, h₂])
    (fun r x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul f d =>
        change (f ⊗ₜ[k] d) * (r • ((1 : F) ⊗ₜ[k] (1 : D))) = r • (f ⊗ₜ[k] d)
        simp [TensorProduct.smul_tmul', Algebra.TensorProduct.tmul_mul_tmul]
      | add _ _ h₁ h₂ => rw [add_mul, smul_add, h₁, h₂])
  have halgK₀ (r : K₀) : algebraMap K₀ H r = HahnSeries.C (algebraMap K₀ F r ⊗ₜ[k] 1) := by
    change HahnSeries.C (r • ((1 : F) ⊗ₜ[k] (1 : D))) = _
    rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
  let leftKF : K →ₐ[K₀] H :=
    { emb with
      commutes' := fun r ↦ (hahnSwapCoeffEmb_K₀ (k := k) (F := F) (D := D) r).trans
        (halgK₀ r).symm }
  let rightKF : F →ₐ[K₀] H :=
    { (HahnSeries.C : FD →+* H).comp Algebra.TensorProduct.includeLeftRingHom with
      commutes' := fun r ↦ (halgK₀ r).symm }
  have hcommKF (s : K) (f : F) : Commute (leftKF s) (rightKF f) := hcommEmb s (rightKF f)
  let φKF₀ := Algebra.TensorProduct.lift leftKF rightKF hcommKF
  have hφKF₀ (s : K) (f : F) :
      φKF₀ (s ⊗ₜ[K₀] f) = emb s * HahnSeries.C (f ⊗ₜ[k] (1 : D)) :=
    Algebra.TensorProduct.lift_tmul leftKF rightKF hcommKF s f
  let φKF : K ⊗[K₀] F →ₐ[K] H :=
    { φKF₀.toRingHom with
      commutes' := fun s ↦ by
        change φKF₀ (s ⊗ₜ[K₀] (1 : F)) = emb s; rw [hφKF₀]
        change emb s * HahnSeries.C 1 = emb s; rw [map_one, mul_one] }
  let φ := Algebra.TensorProduct.lift φKD φKF fun u v ↦ by
    induction u using TensorProduct.inductionOn with
    | tmul c d =>
      induction v using TensorProduct.inductionOn with
      | tmul s f =>
        change Commute (φKD_k (c ⊗ₜ[k] d)) (φKF₀ (s ⊗ₜ[K₀] f)); rw [hφKD_k, hφKF₀]
        refine Commute.mul_left (Commute.mul_right (hcommEmb c (emb s)) (hcommEmb c _))
          (Commute.mul_right (hcommEmb s _).symm ?_)
        change HahnSeries.C ((1 : F) ⊗ₜ[k] d) * HahnSeries.C (f ⊗ₜ[k] (1 : D)) =
          HahnSeries.C (f ⊗ₜ[k] (1 : D)) * HahnSeries.C ((1 : F) ⊗ₜ[k] d)
        rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul, mul_one]
      | add _ _ h₁ h₂ => rw [map_add]; exact h₁.add_right h₂
    | add _ _ h₁ h₂ => rw [map_add]; exact h₁.add_left h₂
  refine ⟨φ.toRingHom, fun c d s f ↦ ?_⟩
  change φKD_k (c ⊗ₜ[k] d) * φKF₀ (s ⊗ₜ[K₀] f) = _
  rw [hφKD_k, hφKF₀, map_mul, mul_assoc (emb c), ← mul_assoc (HahnSeries.C _), ← hcommEmb s,
    mul_assoc (emb s), ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    ← mul_assoc]

end HahnSwap

private lemma noZeroDivisors_of_twisted_hahn_coords {R FD : Type*} [Ring R] [Ring FD]
    [Nontrivial FD] [NoZeroDivisors FD] {m' : ℕ} (hm' : 0 < m') (e' : ℤ)
    (hcop : Nat.Coprime m' e'.natAbs) (σ : FD →+* FD) (hσ_inj : Function.Injective σ)
    (coord : R → Fin m' → HahnSeries ℤ FD) (hcoord_zero : ∀ t, coord 0 t = 0)
    (hcoord_nz : ∀ w : R, w ≠ 0 → ∃ i : Fin m', coord w i ≠ 0)
    (hcoord_mul : ∀ (u v : R) (t : Fin m'),
      coord (u * v) t = ∑ p : Fin m', coord u p *
        HahnSeries.mapRingHom (σ ^ (p : ℕ)) (coord v (t - p)) *
        (if m' ≤ (p : ℕ) + ((t - p : Fin m') : ℕ) then
          HahnSeries.single e' (1 : FD) else 1)) :
    NoZeroDivisors R := by
  have _ : NeZero m' := ⟨hm'.ne'⟩
  refine ⟨fun {u v} huv ↦ ?_⟩; by_contra hne; push Not at hne
  let wu (i : Fin m') : WithTop ℤ := (m' : ℕ) • (coord u i).orderTop + ↑((i : ℤ) * e')
  let wv (j : Fin m') : WithTop ℤ := (m' : ℕ) • (coord v j).orderTop + ↑((j : ℤ) * e')
  obtain ⟨r, hr_ne, hr_min⟩ := withTop_coprime_strict_min_unique hm' e' hcop (hcoord_nz u hne.1)
  obtain ⟨s, hs_ne, hs_min⟩ := withTop_coprime_strict_min_unique hm' e' hcop (hcoord_nz v hne.2)
  let t : Fin m' := r + s
  let fac (p q : Fin m') : HahnSeries ℤ FD :=
    if m' ≤ (p : ℕ) + (q : ℕ) then HahnSeries.single e' (1 : FD) else 1
  have hfac_ord (p q : Fin m') :
      (m' : ℕ) • (fac p q).orderTop + ↑(((p + q : Fin m') : ℤ) * e') =
        ↑((p : ℤ) * e') + ↑((q : ℤ) * e') := by
    dsimp only [fac]; have hpq : ((p + q : Fin m') : ℕ) = ((p : ℕ) + (q : ℕ)) % m' := rfl
    split_ifs with hle
    · have hsub : (((p : ℕ) + (q : ℕ) - m' : ℕ) : ℤ) = (p : ℤ) + (q : ℤ) - m' := by omega
      rw [HahnSeries.orderTop_single one_ne_zero, hpq, Nat.mod_eq_sub_mod hle,
        Nat.mod_eq_of_lt (by omega), ← WithTop.coe_nsmul, nsmul_eq_mul, ← WithTop.coe_add,
        ← WithTop.coe_add, WithTop.coe_eq_coe, hsub]; ring
    · rw [HahnSeries.orderTop_one, nsmul_zero, zero_add, hpq, Nat.mod_eq_of_lt (by omega),
        ← WithTop.coe_add, WithTop.coe_eq_coe]; push_cast; ring
  have hpow_inj (n : ℕ) : Function.Injective (σ ^ n) := by
    induction n with
    | zero => exact Function.injective_id
    | succ n ih => rw [pow_succ']; exact hσ_inj.comp ih
  have hterm_ord (p : Fin m') :
      (m' : ℕ) • (coord u p * HahnSeries.mapRingHom (σ ^ (p : ℕ)) (coord v (t - p)) *
          fac p (t - p)).orderTop + ↑((t : ℤ) * e') = wu p + wv (t - p) := by
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, HahnSeries.mapRingHom_apply,
      HahnSeries.orderTop_map_of_injective _ (hpow_inj (p : ℕ)), nsmul_add, nsmul_add]
    have hfac := hfac_ord p (t - p); rw [show p + (t - p) = t from add_sub_cancel p t] at hfac
    calc _ = (m' : ℕ) • (coord u p).orderTop + (m' : ℕ) • (coord v (t - p)).orderTop +
            ((m' : ℕ) • (fac p (t - p)).orderTop + ↑((t : ℤ) * e')) := by abel
      _ = wu p + wv (t - p) := by rw [hfac]; simp only [wu, wv]; abel
  have htsum : ∑ p : Fin m', coord u p *
      HahnSeries.mapRingHom (σ ^ (p : ℕ)) (coord v (t - p)) * fac p (t - p) = 0 := by
    rw [← hcoord_mul u v t, huv, hcoord_zero]
  have htr : t - r = s := add_sub_cancel_left r s
  have hord_r : (coord u r * HahnSeries.mapRingHom (σ ^ (r : ℕ)) (coord v (t - r)) *
      fac r (t - r)).orderTop ≠ ⊤ := fun htop ↦ by
    have h0 := hterm_ord r
    have hnsmul_top : (m' : ℕ) • (⊤ : WithTop ℤ) = ⊤ := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm'.ne'; simp [succ_nsmul]
    rw [htop, hnsmul_top, WithTop.top_add, htr] at h0
    exact WithTop.add_ne_top.mpr ⟨hr_ne, hs_ne⟩ h0.symm
  refine hahnSeries_sum_ne_zero (Finset.mem_univ r) hord_r (fun p _ hpr ↦ ?_) htsum
  have hlt_w := WithTop.add_lt_add_of_lt_of_le hs_ne (hr_min p hpr)
    (if h : t - p = s then h ▸ le_rfl else le_of_lt (hs_min _ h))
  rw [← htr, ← hterm_ord r, ← hterm_ord p] at hlt_w
  exact lt_of_not_ge fun hge ↦ not_lt_of_ge (add_le_add (nsmul_le_nsmul_right hge m')
    (le_refl (↑((t : ℤ) * e') : WithTop ℤ))) hlt_w

@[instance_reducible]
private noncomputable def hahnTensorField (K₀ F : Type u) [Field K₀] [Field F] [Algebra K₀ F]
    [FiniteDimensional K₀ F] : Field (HahnField K₀ ⊗[K₀] F) :=
  let _ : NoZeroDivisors (HahnField K₀ ⊗[K₀] F) :=
    Function.Injective.noZeroDivisors (hahnFieldTensorHom K₀ F)
      (hahnFieldTensorHom_injective K₀ F) (map_zero _) (map_mul _)
  let _ : IsDomain (HahnField K₀ ⊗[K₀] F) := NoZeroDivisors.to_isDomain _
  fieldOfFiniteDimensional (HahnField K₀) (HahnField K₀ ⊗[K₀] F)

private noncomputable def hahnUnif (K₀ : Type u) [Field K₀] : (HahnField K₀)ˣ :=
  Units.mk0 ((hahnFieldEquiv K₀).symm (HahnSeries.single (1 : ℤ) (1 : K₀)))
    fun h ↦ HahnSeries.single_ne_zero one_ne_zero (congrArg (hahnFieldEquiv K₀) h)

section HahnGalois

variable {K₀ F : Type u} [Field K₀] [Field F] [Algebra K₀ F] [FiniteDimensional K₀ F]
  [IsGalois K₀ F]

private lemma cyclicHahn_tensor_fixed_and_order (σF : F ≃ₐ[K₀] F)
    (hσF_ord : orderOf σF = Module.finrank K₀ F)
    (hσF_gen : ∀ τ : F ≃ₐ[K₀] F, τ ∈ Subgroup.zpowers σF) (hm : 0 < Module.finrank K₀ F) :
    let K := HahnField K₀
    let σL : (K ⊗[K₀] F) ≃ₐ[K] (K ⊗[K₀] F) := Algebra.TensorProduct.congr AlgEquiv.refl σF
    orderOf σL = Module.finrank K₀ F ∧
      ∀ z, σL z = z ↔ z ∈ Set.range (algebraMap K (K ⊗[K₀] F)) := by
  intro K σL
  let ιH : K ⊗[K₀] F →+* HahnSeries ℤ F := hahnFieldTensorHom K₀ F
  have hιH_inj : Function.Injective ιH := hahnFieldTensorHom_injective K₀ F
  have hσL_apply_ιH (z : K ⊗[K₀] F) : ιH (σL z) = HahnSeries.mapRingHom σF.toRingHom (ιH z) := by
    induction z using TensorProduct.inductionOn with
    | tmul s f =>
      change hahnFieldTensorHom K₀ F (s ⊗ₜ[K₀] σF f) = _
      rw [hahnFieldTensorHom_tmul, hahnFieldTensorHom_tmul, map_mul]; congr 1
      · ext g
        rw [HahnSeries.coeff_mapRingHom, HahnSeries.coeff_mapRingHom, HahnSeries.coeff_mapRingHom]
        exact (σF.commutes ((hahnFieldEquiv K₀ s).coeff g)).symm
      · ext g; simp [HahnSeries.C_apply, HahnSeries.coeff_single]
    | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  have hσL_fixed (z : K ⊗[K₀] F) : σL z = z ↔ z ∈ Set.range (algebraMap K (K ⊗[K₀] F)) := by
    refine ⟨fun hz ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ σL.commutes c⟩
    have hcoeff (n : ℤ) : ∃ a : K₀, algebraMap K₀ F a = (ιH z).coeff n := by
      have hfix1 : σF ((ιH z).coeff n) = (ιH z).coeff n := by
        have h := congrArg (fun s : HahnSeries ℤ F ↦ s.coeff n)
          ((hσL_apply_ιH z).symm.trans (congrArg ιH hz))
        rwa [HahnSeries.coeff_mapRingHom] at h
      exact (IsGalois.mem_range_algebraMap_iff_fixed ((ιH z).coeff n)).mpr fun τ ↦ by
        obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hσF_gen τ)
        exact zpow_fixed_of_fixed (G := F ≃ₐ[K₀] F) hfix1 r
    let c₀ : K := (hahnFieldEquiv K₀).symm
      { coeff := fun n ↦ Classical.choose (hcoeff n)
        isPWO_support' := (ιH z).isPWO_support.mono fun n hn ↦ by
          change Classical.choose (hcoeff n) ≠ 0 at hn; change (ιH z).coeff n ≠ 0
          exact fun h0 ↦ hn ((algebraMap K₀ F).injective
            ((Classical.choose_spec (hcoeff n)).trans (h0.trans (map_zero _).symm))) }
    refine ⟨c₀, hιH_inj ?_⟩
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    change hahnFieldTensorHom K₀ F (c₀ ⊗ₜ[K₀] 1) = ιH z
    rw [hahnFieldTensorHom_tmul, map_one, mul_one]
    ext n; simp only [c₀, HahnSeries.coeff_mapRingHom, RingEquiv.apply_symm_apply]
    exact Classical.choose_spec (hcoeff n)
  have hσL_pow (n : ℕ) : ∀ z : K ⊗[K₀] F, (σL ^ n) z =
      Algebra.TensorProduct.congr (AlgEquiv.refl (R := K) (A₁ := K)) (σF ^ n) z := by
    induction n with
    | zero =>
      intro z; rw [pow_zero, pow_zero, AlgEquiv.one_apply]
      induction z using TensorProduct.inductionOn with
      | tmul _ _ => rfl | add _ _ h₁ h₂ => rw [map_add, ← h₁, ← h₂]
    | succ n ih =>
      intro z; rw [pow_succ', pow_succ', AlgEquiv.mul_apply, ih]
      induction z using TensorProduct.inductionOn with
      | tmul _ _ => rfl | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  have hσL_ord : orderOf σL = Module.finrank K₀ F := by
    rw [orderOf_eq_iff hm]; refine ⟨AlgEquiv.ext fun z ↦ ?_, fun i hi him hpow ↦ ?_⟩
    · change (σL ^ Module.finrank K₀ F) z = z
      rw [hσL_pow, show σF ^ Module.finrank K₀ F = 1 from hσF_ord ▸ pow_orderOf_eq_one σF]
      induction z using TensorProduct.inductionOn with
      | tmul _ _ => rfl | add _ _ h₁ h₂ => rw [map_add, h₁, h₂]
    · have hf : σF ^ i = 1 := AlgEquiv.ext fun x ↦ by
        have h := congrArg (fun w ↦ (ιH w).coeff 0)
          (AlgEquiv.congr_fun hpow ((1 : K) ⊗ₜ[K₀] x))
        rw [hσL_pow] at h
        change (hahnFieldTensorHom K₀ F ((1 : K) ⊗ₜ[K₀] (σF ^ i) x)).coeff 0 =
          (hahnFieldTensorHom K₀ F ((1 : K) ⊗ₜ[K₀] x)).coeff 0 at h
        simpa [hahnFieldTensorHom_tmul] using h
      exact absurd hf (pow_ne_one_of_lt_orderOf him.ne' (hσF_ord ▸ hi))
  exact ⟨hσL_ord, hσL_fixed⟩

private lemma cyclicHahn_tensor_isGalois (σF : F ≃ₐ[K₀] F)
    (hσF_ord : orderOf σF = Module.finrank K₀ F)
    (hσF_gen : ∀ τ : F ≃ₐ[K₀] F, τ ∈ Subgroup.zpowers σF) (hm : 0 < Module.finrank K₀ F) :
    let K := HahnField K₀
    let _ : Field (K ⊗[K₀] F) := hahnTensorField K₀ F
    let σL : (K ⊗[K₀] F) ≃ₐ[K] (K ⊗[K₀] F) := Algebra.TensorProduct.congr AlgEquiv.refl σF
    IsGalois K (K ⊗[K₀] F) ∧ orderOf σL = Module.finrank K₀ F ∧
      (∀ τ : (K ⊗[K₀] F) ≃ₐ[K] (K ⊗[K₀] F), τ ∈ Subgroup.zpowers σL) ∧
      (∀ z, σL z = z ↔ z ∈ Set.range (algebraMap K (K ⊗[K₀] F))) := by
  intro K _ σL
  obtain ⟨hσL_ord, hσL_fixed⟩ := cyclicHahn_tensor_fixed_and_order σF hσF_ord hσF_gen hm
  let L := K ⊗[K₀] F; let G_L := Subgroup.zpowers σL
  have hσL_fin : IsOfFinOrder σL := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨Module.finrank K₀ F, hm, hσL_ord ▸ pow_orderOf_eq_one σL⟩
  have _ : Finite ↥G_L := Finite.of_equiv _ (finEquivZPowers hσL_fin)
  have _ : Fintype ↥G_L := Fintype.ofFinite ↥G_L
  let K_fix := FixedPoints.subfield G_L L
  let fK : K →+* K_fix :=
    { toFun := fun c ↦ ⟨algebraMap K L c, fun ⟨γ, hγ⟩ ↦ by
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hγ
        exact AlgEquiv.commutes (σL ^ n) c⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  let eK : K ≃+* K_fix := RingEquiv.ofBijective fK
    ⟨fun _ _ h ↦ (algebraMap K L).injective (congrArg Subtype.val h),
     fun ⟨z, hz⟩ ↦
       let ⟨c, hc⟩ := (hσL_fixed z).mp (hz ⟨σL, Subgroup.mem_zpowers σL⟩)
       ⟨c, Subtype.ext hc⟩⟩
  have instGalKL : IsGalois K L :=
    IsGalois.of_equiv_equiv (f := eK.symm) (g := RingEquiv.refl L) (by
      ext x; change algebraMap K L (eK.symm x) = (x : L)
      exact congrArg Subtype.val (eK.apply_symm_apply x))
  have hσL_gen : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σL := fun τ ↦ by
    let τ' : L ≃ₐ[K_fix] L := AlgEquiv.ofCommutes (e := τ.toRingEquiv) fun ⟨z, hz⟩ ↦ by
      obtain ⟨c, hc⟩ := (hσL_fixed z).mp (hz ⟨σL, Subgroup.mem_zpowers σL⟩)
      change τ z = z; rw [← hc]; exact τ.commutes c
    obtain ⟨⟨γ, hγ⟩, hg⟩ := FixedPoints.toAlgAut_surjective G_L L τ'
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hγ
    exact Subgroup.mem_zpowers_iff.mpr ⟨n, AlgEquiv.ext fun x ↦ AlgEquiv.congr_fun hg x⟩
  exact ⟨instGalKL, hσL_ord, hσL_gen, hσL_fixed⟩

end HahnGalois

section HahnSubalgebra

variable {k K₀ F : Type u} [Field k] [Field K₀] [Field F]
  [Algebra k K₀] [Algebra k F] [Algebra K₀ F] [IsScalarTower k K₀ F]
  [Algebra k (HahnField K₀)] [IsScalarTower k K₀ (HahnField K₀)] [FiniteDimensional K₀ F]

private lemma noZeroDivisors_hahn_tensor_of_extension (D : Type u) [Ring D] [Algebra k D]
    [FiniteDimensional k D] [NoZeroDivisors (F ⊗[k] D)] :
    NoZeroDivisors (HahnField K₀ ⊗[k] D) := by
  let K := HahnField K₀; let _ : Field (K ⊗[K₀] F) := hahnTensorField K₀ F
  obtain ⟨φ, hφ_tmul⟩ := exists_hahnSwapToHahn (k := k) (K₀ := K₀) (F := F) (D := D)
  let inc : (K ⊗[k] D) →ₐ[K] (K ⊗[k] D) ⊗[K] (K ⊗[K₀] F) := Algebra.TensorProduct.includeLeft
  have hinc : Function.Injective inc :=
    Algebra.TensorProduct.includeLeft_injective (algebraMap K (K ⊗[K₀] F)).injective
  exact Function.Injective.noZeroDivisors (φ.comp inc.toRingHom)
    ((hahnSwapToHahn_injective hφ_tmul).comp hinc) (by simp) (by simp)

private lemma noZeroDivisors_cyclicHahn_subalgebra (σF : F ≃ₐ[K₀] F) {m' : ℕ} (hm' : 0 < m')
    (e' : ℤ) (hcop : Nat.Coprime m' e'.natAbs) (D : Type u) [DivisionRing D] [Algebra k D]
    [NoZeroDivisors (F ⊗[k] D)] [FiniteDimensional k D] (M : Type u) [Field M]
    [Algebra (HahnField K₀) M] (ιM : M →ₐ[HahnField K₀] (HahnField K₀ ⊗[K₀] F))
    (hιM : Function.Injective ιM) (σM : M ≃ₐ[HahnField K₀] M) (hordM : orderOf σM = m')
    (hσM_coe : ∀ y : M, ιM (σM y) =
      Algebra.TensorProduct.congr (AlgEquiv.refl (R := HahnField K₀)) σF (ιM y)) :
    let K := HahnField K₀
    let tM : Mˣ := Units.map (algebraMap K M : K →* M) (hahnUnif K₀)
    NoZeroDivisors ((K ⊗[k] D) ⊗[K] GeneralizedCyclicAlgebra σM m' (tM ^ e')) := by
  intro K tM; have _ : NeZero m' := ⟨hm'.ne'⟩
  have htM_coe : ((tM ^ e' : Mˣ) : M) = algebraMap K M ((hahnUnif K₀ ^ e' : Kˣ) : K) := by
    rw [← map_zpow]; rfl
  have htM_fix : σM (((tM ^ e' : Mˣ) : M)) = ((tM ^ e' : Mˣ) : M) := by rw [htM_coe, σM.commutes]
  have htM_conj (y : M) : (σM ^ m') y = ((tM ^ e' : Mˣ) : M) * y * ((↑(tM ^ e')⁻¹ : M)) := by
    rw [← hordM, pow_orderOf_eq_one, AlgEquiv.one_apply, mul_comm _ y, mul_assoc, Units.mul_inv,
      mul_one]
  obtain ⟨eM, heM_mul⟩ :=
    generalizedCyclicAlgebra_leftBasis_mul σM m' (tM ^ e') hm' htM_fix htM_conj (K ⊗[k] D)
  obtain ⟨φ, hφ_tmul⟩ := exists_hahnSwapToHahn (k := k) (K₀ := K₀) (F := F) (D := D)
  let FD := F ⊗[k] D; let A_M := (K ⊗[k] D) ⊗[K] M
  let incML : A_M →ₐ[K] (K ⊗[k] D) ⊗[K] (K ⊗[K₀] F) := Algebra.TensorProduct.map (AlgHom.id K _) ιM
  let embed : A_M →+* HahnSeries ℤ FD := φ.comp incML.toRingHom
  have hembed_inj : Function.Injective embed := (hahnSwapToHahn_injective hφ_tmul).comp
    (Module.Flat.lTensor_preserves_injective_linearMap ιM.toLinearMap hιM)
  let σFD : FD ≃ₐ[k] FD := Algebra.TensorProduct.congr (σF.restrictScalars k) AlgEquiv.refl
  have hembed_σM (w : A_M) :
      embed (Algebra.TensorProduct.congr (AlgEquiv.refl (R := K)) σM w) =
        HahnSeries.mapRingHom σFD.toRingHom (embed w) := by
    induction w using TensorProduct.inductionOn with
    | tmul u y =>
      change φ (u ⊗ₜ[K] ιM (σM y)) = HahnSeries.mapRingHom σFD.toRingHom (φ (u ⊗ₜ[K] ιM y))
      rw [hσM_coe y]; exact hahnSwapToHahn_congr_σ σF hφ_tmul u (ιM y)
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hembed_σM_pow (n : ℕ) (w : A_M) :
      embed ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := K)) σM ^ n) w) =
        HahnSeries.mapRingHom (σFD.toRingHom ^ n) (embed w) := by
    induction n with
    | zero => rw [pow_zero, pow_zero, AlgEquiv.one_apply]; ext g; simp [HahnSeries.coeff_mapRingHom]
    | succ n ih =>
      rw [pow_succ', AlgEquiv.mul_apply, hembed_σM, ih, pow_succ']
      ext g; simp [HahnSeries.coeff_mapRingHom]
  have hembed_tM : embed ((1 : K ⊗[k] D) ⊗ₜ[K] ((tM ^ e' : Mˣ) : M)) =
      HahnSeries.single e' (1 : FD) := by
    change φ ((1 : K ⊗[k] D) ⊗ₜ[K] ιM ((tM ^ e' : Mˣ) : M)) = _; rw [htM_coe, ιM.commutes]
    exact hahnSwapToHahn_unif_zpow hφ_tmul e' ((hahnUnif K₀ ^ e' : Kˣ) : K) (by
      rw [Units.val_zpow_eq_zpow_val, map_zpow₀,
        show hahnFieldEquiv K₀ (hahnUnif K₀ : K) = HahnSeries.single (1 : ℤ) (1 : K₀) from rfl,
        hahnSeries_single_one_zpow])
  have _ : Nontrivial FD := (Algebra.TensorProduct.includeRight_injective (R := k) (A := F) (B := D)
    (algebraMap k F).injective).nontrivial
  refine noZeroDivisors_of_twisted_hahn_coords hm' e' hcop σFD.toRingHom σFD.injective
    (fun u i ↦ embed (eM u i)) (fun t ↦ by rw [map_zero, Pi.zero_apply, map_zero])
    (fun w hw ↦ by
      by_contra! hall
      have h0 : eM w = 0 := funext fun i ↦ hembed_inj ((hall i).trans (map_zero embed).symm)
      exact hw (eM.injective (h0.trans (map_zero eM).symm)))
    (fun u v t ↦ by
      rw [heM_mul u v t, map_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_mul, map_mul, hembed_σM_pow]; congr 1; split_ifs
      · exact hembed_tM
      · exact map_one embed)

private lemma index_mul_cyclicHahn_zpow [IsGalois K₀ F] (σF : F ≃ₐ[K₀] F) {m : ℕ} (hm : 0 < m)
    (hfin : Module.finrank K₀ F = m) (hσF_ord : orderOf σF = m)
    (hσF_gen : ∀ τ : F ≃ₐ[K₀] F, τ ∈ Subgroup.zpowers σF) {x : BrauerGroup.{u, u} (HahnField K₀)}
    (hx :
      let _ : Field (HahnField K₀ ⊗[K₀] F) := hahnTensorField K₀ F
      have hG := cyclicHahn_tensor_isGalois σF (hσF_ord.trans hfin.symm) hσF_gen (hfin.symm ▸ hm)
      let _ := hG.1
      x = BrauerGroup.crossedProductClass (carryTwoCocycle hG.2.2.1 (hahnUnif K₀)))
    (hpow_m : x ^ m = 1) (D : Type u) [DivisionRing D] [Algebra k D] [Algebra.IsCentral k D]
    [FiniteDimensional k D] [NoZeroDivisors (F ⊗[k] D)] (e : ℤ) :
    PaperLib.BrauerGroup.index
      (BrauerGroup.baseChange k (HahnField K₀) (BrauerGroup.mk (CSA.of k D)) * x ^ e) =
      deg k D * (m / Nat.gcd m e.natAbs) := by
  let K := HahnField K₀; let L := K ⊗[K₀] F; let _ : Field L := hahnTensorField K₀ F
  let σL : L ≃ₐ[K] L := Algebra.TensorProduct.congr AlgEquiv.refl σF
  have hG := cyclicHahn_tensor_isGalois σF (hσF_ord.trans hfin.symm) hσF_gen (hfin.symm ▸ hm)
  let _ : IsGalois K L := hG.1; have hσL_ord : orderOf σL = m := hG.2.1.trans hfin
  let g := Nat.gcd m e.natAbs; let m' := m / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left e.natAbs hm
  have hmg : m = g * m' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m e.natAbs)).symm
  have hm'_pos : 0 < m' := by nlinarith
  have hg_dvd_e : (g : ℤ) ∣ e := Int.natCast_dvd.mpr (Nat.gcd_dvd_right m e.natAbs)
  let e' := e / (g : ℤ); have he_eq : e = (g : ℤ) * e' := (Int.mul_ediv_cancel' hg_dvd_e).symm
  have hcop : Nat.Coprime m' e'.natAbs := by
    have he_abs : e.natAbs = g * e'.natAbs := by
      simpa [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs he_eq
    have hgcd : Nat.gcd (g * m') (g * e'.natAbs) = g := by rw [← hmg, ← he_abs]
    rw [Nat.gcd_mul_left] at hgcd
    exact Nat.eq_of_mul_eq_mul_left hg_pos (hgcd.trans (mul_one g).symm)
  by_cases hm'1 : m' = 1
  · have hpow_e : x ^ e = 1 := by
      obtain ⟨q, hq⟩ := show (m : ℤ) ∣ e by rw [hmg, hm'1, mul_one]; exact hg_dvd_e
      rw [hq, zpow_mul, zpow_natCast, hpow_m, one_zpow]
    have _ : NoZeroDivisors (K ⊗[k] D) := noZeroDivisors_hahn_tensor_of_extension (F := F) D
    have _ : IsDomain (K ⊗[k] D) := NoZeroDivisors.to_isDomain _
    let _ : DivisionRing (K ⊗[k] D) := divisionRingOfFiniteDimensional K (K ⊗[k] D)
    change PaperLib.BrauerGroup.index
        (BrauerGroup.baseChange k K (BrauerGroup.mk (CSA.of k D)) * x ^ e) =
      deg k D * m'
    rw [hpow_e, mul_one, hm'1, mul_one, BrauerGroup.baseChange_mk,
      PaperLib.BrauerGroup.index_mk]
    change index K (K ⊗[k] D) = deg k D
    rw [index_eq_deg_of_divisionRing (K ⊗[k] D), deg_baseChange]
  · let instCyc : IsCyclic (L ≃ₐ[K] L) := ⟨σL, fun τ ↦ Subgroup.mem_zpowers_iff.mp (hG.2.2.1 τ)⟩
    let _ := @IsCyclic.commGroup (L ≃ₐ[K] L) _ instCyc
    let M := IntermediateField.fixedField (Subgroup.zpowers (σL ^ m'))
    let σM : M ≃ₐ[K] M := AlgEquiv.restrictNormalHom M σL
    let tM : Mˣ := Units.map (algebraMap K M : K →* M) (hahnUnif K₀)
    obtain ⟨_, _, _, hordM, hdegM, hpow_cp⟩ := crossedProductClass_carryTwoCocycle_zpow_eq
      hG.2.2.1 hg_pos (by omega) (hσL_ord ▸ hmg) (hahnUnif K₀) e'
    have hpow_eq :
        x ^ e = BrauerGroup.mk (CSA.of K (GeneralizedCyclicAlgebra σM m' (tM ^ e'))) := by
      rw [hx, he_eq]; exact hpow_cp
    have _ : NoZeroDivisors ((K ⊗[k] D) ⊗[K] GeneralizedCyclicAlgebra σM m' (tM ^ e')) :=
      noZeroDivisors_cyclicHahn_subalgebra σF hm'_pos e' hcop D M (IsScalarTower.toAlgHom K M L)
        Subtype.coe_injective σM hordM (fun y ↦ AlgEquiv.restrictNormalHom_apply M σL y)
    have _ : IsDomain ((K ⊗[k] D) ⊗[K] GeneralizedCyclicAlgebra σM m' (tM ^ e')) :=
      NoZeroDivisors.to_isDomain _
    let _ :=
      divisionRingOfFiniteDimensional K ((K ⊗[k] D) ⊗[K] GeneralizedCyclicAlgebra σM m' (tM ^ e'))
    rw [hpow_eq, BrauerGroup.baseChange_mk, ← BrauerGroup.mk_tensorProduct,
      PaperLib.BrauerGroup.index_mk]
    change index K ((K ⊗[k] D) ⊗[K] GeneralizedCyclicAlgebra σM m' (tM ^ e')) = deg k D * m'
    rw [index_eq_deg_of_divisionRing ((K ⊗[k] D) ⊗[K] GeneralizedCyclicAlgebra σM m' (tM ^ e')),
      deg_tensorProduct, deg_baseChange, hdegM]

end HahnSubalgebra

private lemma exists_generic_cyclic_extension (k : Type u) [Field k] {m : ℕ} (hm1 : 1 < m) :
    ∃ (K₀ F : Type u) (_ : Field K₀) (_ : Field F) (_ : Algebra k K₀) (_ : Algebra k F)
      (_ : Algebra K₀ F) (_ : IsScalarTower k K₀ F) (_ : FiniteDimensional K₀ F)
      (_ : IsGalois K₀ F) (σF : F ≃ₐ[K₀] F),
      Module.finrank K₀ F = m ∧ orderOf σF = m ∧ (∀ τ : F ≃ₐ[K₀] F, τ ∈ Subgroup.zpowers σF) ∧
      ∀ (D : Type u) [DivisionRing D] [Algebra k D], NoZeroDivisors (F ⊗[k] D) := by
  classical
  have hm : 0 < m := by omega
  let _ : NeZero m := ⟨hm.ne'⟩
  let R := MvPolynomial (Fin m) k; let F := FractionRing R
  let ρR : R ≃ₐ[k] R := MvPolynomial.renameEquiv k (cyclicShiftPerm m)
  let σF : F ≃+* F := IsFractionRing.ringEquivOfRingEquivHom R F ρR.toRingEquiv
  have hσF_ord : orderOf σF = m := orderOf_cyclicShift_aut k hm1
  have hσF_fin : IsOfFinOrder σF := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨m, hm, (congrArg (σF ^ ·) hσF_ord.symm).trans (pow_orderOf_eq_one σF)⟩
  let G := Subgroup.zpowers σF
  have _ : Finite G := Finite.of_equiv _ (finEquivZPowers hσF_fin)
  have _ : Fintype G := Fintype.ofFinite G
  have _ : FaithfulSMul G F := ⟨fun {g₁ g₂} h ↦ Subtype.ext (RingEquiv.ext h)⟩
  let K₀ := FixedPoints.subfield G F
  have hfinK₀F : Module.finrank K₀ F = m := by
    rw [FixedPoints.finrank_eq_card G F, ← Nat.card_eq_fintype_card, Nat.card_zpowers, hσF_ord]
  have hσF_C (c : k) : σF (algebraMap R F (MvPolynomial.C c)) =
      algebraMap R F (MvPolynomial.C c) := by
    change IsFractionRing.ringEquivOfRingEquiv ρR.toRingEquiv
      (algebraMap R F (MvPolynomial.C c)) = _
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    exact congrArg (algebraMap R F) (MvPolynomial.rename_C _ c)
  have hk_mem (c : k) : algebraMap k F c ∈ K₀ := by
    rintro ⟨γ, hγ⟩; obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hγ
    exact zpow_fixed_of_fixed (G := RingAut F) (hσF_C c) n
  let instAlgkK₀ : Algebra k K₀ := RingHom.toAlgebra
    { toFun := fun c ↦ ⟨algebraMap k F c, hk_mem c⟩, map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _), map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  have instTowerkK₀F : IsScalarTower k K₀ F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let σF_alg : F ≃ₐ[K₀] F := MulSemiringAction.toAlgAut G K₀ F ⟨σF, Subgroup.mem_zpowers σF⟩
  have hσF_gen : ∀ τ : F ≃ₐ[K₀] F, τ ∈ Subgroup.zpowers σF_alg := fun τ ↦ by
    obtain ⟨g, rfl⟩ := FixedPoints.toAlgAut_surjective G F τ
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp g.property
    refine Subgroup.mem_zpowers_iff.mpr ⟨n, AlgEquiv.ext fun x ↦ ?_⟩
    rw [show g = ⟨σF, Subgroup.mem_zpowers σF⟩ ^ n from Subtype.ext hn.symm, map_zpow]
  have hσF_alg_ord : orderOf σF_alg = m := (orderOf_injective
    ({ toFun := AlgEquiv.toRingEquiv, map_one' := rfl, map_mul' := fun _ _ ↦ rfl } :
      (F ≃ₐ[K₀] F) →* (F ≃+* F))
    (fun _ _ h ↦ AlgEquiv.ext (RingEquiv.congr_fun h)) σF_alg).symm.trans hσF_ord
  refine ⟨K₀, F, inferInstance, inferInstance, instAlgkK₀, inferInstance, inferInstance,
    instTowerkK₀F, inferInstance, ⟨⟩, σF_alg, hfinK₀F, hσF_alg_ord, hσF_gen, fun D _ _ ↦ ?_⟩
  have _ : NoZeroDivisors (R ⊗[k] D) := noZeroDivisors_mvPolynomial_tensorProduct (Fin m)
  exact noZeroDivisors_fractionRing_tensorProduct

private lemma noZeroDivisors_of_index_eq_deg {K A : Type u} [Field K] [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] (h : index K A = deg K A) :
    NoZeroDivisors A := by
  have hunit := (PaperLib.Algebra.forall_isUnit_of_ne_zero_iff_index_eq_deg K A).mpr h
  exact ⟨fun {x y} hxy ↦ by_contra fun hne ↦ by
    push Not at hne; exact hne.2 ((hunit x hne.1).mul_right_eq_zero.mp hxy)⟩

end CyclicHahnStep

@[expose] public section

/-- Unconditional cyclic Hahn-series division algebra step over any field `k : Type u` and any
positive integer `m : ℕ`: produces an extension `K / k` and a central division `K`-algebra `ε` of
degree, Schur index, and period `m` that remains a division algebra after tensoring with any
central division `k`-algebra `D` and satisfies `index (baseChange k K [D] * [ε] ^ e) =
deg k D * (m / gcd m |e|)`. -/
theorem exists_cyclicHahnDivisionRing_step (k : Type u) [Field k] (m : ℕ) (hm : 0 < m) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (ε : Type u) (_ : DivisionRing ε)
      (_ : Algebra K ε) (_ : Algebra.IsCentral K ε) (_ : FiniteDimensional K ε),
      deg K ε = m ∧ index K ε = m ∧ _root_.orderOf (BrauerGroup.mk (CSA.of K ε)) = m ∧
        (∀ (D : Type u) [DivisionRing D] [Algebra k D] [Algebra.IsCentral k D]
          [FiniteDimensional k D],
          NoZeroDivisors (K ⊗[k] D) ∧ NoZeroDivisors ((K ⊗[k] D) ⊗[K] ε)) ∧
        ∀ (D : Type u) [DivisionRing D] [Algebra k D] [Algebra.IsCentral k D]
          [FiniteDimensional k D] (e : ℤ),
          PaperLib.BrauerGroup.index
            (BrauerGroup.baseChange k K (BrauerGroup.mk (CSA.of k D)) *
              BrauerGroup.mk (CSA.of K ε) ^ e) = deg k D * (m / Nat.gcd m e.natAbs) := by
  by_cases hm1 : m = 1
  · subst hm1
    refine ⟨k, inferInstance, Algebra.id k, k, inferInstance, Algebra.id k, inferInstance,
      inferInstance, deg_self k, by rw [index_eq_deg_of_divisionRing k, deg_self],
      by simp, fun D _ _ _ _ ↦ ?_, fun D _ _ _ _ _ ↦ ?_⟩
    · have e1 : k ⊗[k] D ≃ₐ[k] D := Algebra.TensorProduct.lid k D
      have e2 : (k ⊗[k] D) ⊗[k] k ≃ₐ[k] D := (Algebra.TensorProduct.rid k k (k ⊗[k] D)).trans e1
      exact ⟨Function.Injective.noZeroDivisors e1.toRingHom e1.injective (map_zero _) (map_mul _),
        Function.Injective.noZeroDivisors e2.toRingHom e2.injective (map_zero _) (map_mul _)⟩
    · simp only [BrauerGroup.baseChange_self, MonoidHom.id_apply, BrauerGroup.mk_base, one_zpow,
        mul_one, PaperLib.BrauerGroup.index_mk, index_eq_deg_of_divisionRing, Nat.gcd_one_left,
        Nat.div_one]
  · have hm1_gt : 1 < m := by omega
    obtain ⟨K₀, F, _, _, _, _, _, _, _, _, σF_alg, hfinK₀F, hσF_ord, hσF_gen, hNZD_FD⟩ :=
      exists_generic_cyclic_extension k hm1_gt
    let K := HahnField K₀; let instAlgkK : Algebra k K := _root_.Algebra.compHom K (algebraMap k K₀)
    have _ : IsScalarTower k K₀ K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let L := K ⊗[K₀] F; let _ : Field L := hahnTensorField K₀ F
    have hG := cyclicHahn_tensor_isGalois σF_alg (hσF_ord.trans hfinK₀F.symm) hσF_gen
      (hfinK₀F.symm ▸ hm)
    let _ : IsGalois K L := hG.1
    let σL : L ≃ₐ[K] L := Algebra.TensorProduct.congr AlgEquiv.refl σF_alg
    have hσL_ord : orderOf σL = m := hG.2.1.trans hfinK₀F
    have hfinKL : Module.finrank K L = m := by rw [Module.finrank_baseChange, hfinK₀F]
    let tL : Lˣ := Units.map (algebraMap K L : K →* L) (hahnUnif K₀)
    let ε := GeneralizedCyclicAlgebra σL m tL
    have hinner : σL.toRingEquiv.innerOrder = m := (innerOrder_algEquiv_eq_orderOf σL).trans hσL_ord
    have hfixL (x : L) :
        σL (algebraMap L L x) = algebraMap L L x ↔ x ∈ Set.range (algebraMap K L) := hG.2.2.2 x
    have htL_fix : σL (tL : L) = (tL : L) := σL.commutes (hahnUnif K₀)
    have htL_conj (x : L) : (σL ^ m) x = (tL : L) * x * (↑tL⁻¹ : L) := by
      rw [← hσL_ord, pow_orderOf_eq_one, AlgEquiv.one_apply, mul_comm _ x, mul_assoc,
        Units.mul_inv, mul_one]
    have instCentε := isCentral_generalizedCyclicAlgebra σL m tL hm hfixL hinner htL_fix htL_conj
    have instSimpε := isSimpleRing_generalizedCyclicAlgebra L σL m tL hm hinner htL_fix htL_conj
    have instFinε :=
      GeneralizedCyclicAlgebra.finiteDimensional_of_finiteDimensional σL m tL hm htL_fix htL_conj
    have hdegε : deg K ε = m := (deg_generalizedCyclicAlgebra (F := K) (C := L) (S := L)
      σL m tL hm hfixL hinner htL_fix htL_conj).trans (by rw [deg_self, mul_one])
    have hε_eq_cp : BrauerGroup.mk (CSA.of K ε) =
        BrauerGroup.crossedProductClass (carryTwoCocycle hG.2.2.1 (hahnUnif K₀)) := by
      obtain ⟨eCP⟩ := generalizedCyclicAlgebra_algEquiv_crossedProduct hG.2.2.1 (hahnUnif K₀)
        (hfinKL ▸ hm1_gt)
      rw [hfinKL] at eCP; rw [BrauerGroup.crossedProductClass_def]
      exact BrauerGroup.mk_eq_mk_of_algEquiv eCP
    have hpow_m : BrauerGroup.mk (CSA.of K ε) ^ m = 1 := by
      obtain ⟨q, hq⟩ : PaperLib.BrauerGroup.index (BrauerGroup.mk (CSA.of K ε)) ∣ m := by
        have h := Algebra.index_dvd_deg K ε; rw [hdegε] at h
        rwa [PaperLib.BrauerGroup.index_mk]
      let xε := BrauerGroup.mk (CSA.of K ε)
      exact (congrArg (xε ^ ·) hq).trans (by rw [pow_mul, BrauerGroup.pow_index_eq_one, one_pow])
    have hindex_mul : ∀ (D : Type u) [DivisionRing D] [Algebra k D] [Algebra.IsCentral k D]
        [FiniteDimensional k D] (e : ℤ),
        PaperLib.BrauerGroup.index
          (BrauerGroup.baseChange k K (BrauerGroup.mk (CSA.of k D)) *
            BrauerGroup.mk (CSA.of K ε) ^ e) = deg k D * (m / Nat.gcd m e.natAbs) :=
      fun D _ _ _ _ e ↦
        have _ := hNZD_FD D
        index_mul_cyclicHahn_zpow σF_alg hm hfinK₀F hσF_ord hσF_gen hε_eq_cp hpow_m D e
    have hindex_ε : index K ε = m := by
      simpa [BrauerGroup.mk_base, deg_self, PaperLib.BrauerGroup.index_mk] using
        hindex_mul k (1 : ℤ)
    have hord_ε : _root_.orderOf (BrauerGroup.mk (CSA.of K ε)) = m := by
      rw [orderOf_eq_iff hm]; refine ⟨hpow_m, fun d hd0 hdm hpd ↦ ?_⟩
      have h1 := hindex_mul k (d : ℤ)
      rw [BrauerGroup.mk_base, map_one, one_mul, zpow_natCast, hpd, PaperLib.BrauerGroup.index_one,
        deg_self, one_mul, Int.natAbs_natCast] at h1
      have hg_lt : Nat.gcd m d < m := lt_of_le_of_lt (Nat.gcd_le_right m hdm) hd0
      obtain ⟨q, hq⟩ := Nat.gcd_dvd_left m d
      rw [Nat.div_eq_of_eq_mul_left (Nat.gcd_pos_of_pos_left d hm) (hq.trans (mul_comm _ q))] at h1
      rw [← h1, mul_one] at hq; omega
    let instDivε : DivisionRing ε :=
      have _ : NoZeroDivisors ε := noZeroDivisors_of_index_eq_deg (hindex_ε.trans hdegε.symm)
      have _ : IsDomain ε := NoZeroDivisors.to_isDomain ε
      divisionRingOfFiniteDimensional K ε
    refine ⟨K, inferInstance, instAlgkK, ε, instDivε, inferInstance, instCentε, instFinε,
      hdegε, hindex_ε, hord_ε, fun D _ _ _ _ ↦ ⟨?_, ?_⟩, hindex_mul⟩
    · have _ := hNZD_FD D; exact noZeroDivisors_hahn_tensor_of_extension (F := F) D
    · refine noZeroDivisors_of_index_eq_deg (K := K) ?_
      have hm1_eq := hindex_mul D (1 : ℤ)
      simp only [zpow_one, Int.natAbs_one, Nat.gcd_one_right, Nat.div_one,
        BrauerGroup.baseChange_mk, ← BrauerGroup.mk_tensorProduct,
        PaperLib.BrauerGroup.index_mk] at hm1_eq
      rw [hm1_eq, deg_tensorProduct, deg_baseChange, hdegε]

end

end TauCeti.Algebra
