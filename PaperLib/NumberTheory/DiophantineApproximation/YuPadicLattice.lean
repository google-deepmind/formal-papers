/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicLocal
public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicSeries
public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicCovolume
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Arithmetic Lattice, Optimal Sublattice, Rank-One Bound, and Mod-`p` Unimodular Coordinates

This module constructs the arithmetic lattice machinery for Kunrui Yu's `p`-adic linear forms in
logarithms bound:

1. **Arithmetic lattice `yuArithLattice`**: the sublattice `M ≤ ℤ^n` of exponent vectors `x` with
   `v(∏ j, α j ^ x j - 1) < 1`. Its index in `ker(localValHom v α)` divides `p ^ f - 1`, giving
   covolume bounds via `latCovolume_ker_linearForm_le`.
2. **Optimal sublattice `Λ₀ ≤ M`**: minimizing `A ^ (rank Λ) * V_Λ` among sublattices containing
   `b`, automatically saturated in `M` and `p`-saturated in `ℤ^n`.
3. **Base case `r = 1`**: explicit upper bound on `localOrder v (∏ j, α j ^ b j - 1)` when
   `Module.finrank ℤ Λ₀ = 1`.
4. **Mod-`p` unimodular coordinates `I = insert i₀ J`** and exact `p`-adic linear form
   decomposition `L_p(λ) = ∑_{a ∈ J} δ_a(λ) η_a + λ_{i₀} ε` with `OrderGe v (η a) (yuR p e)` and
   `compOrder v ε = ord_v(Ξ) + e * j_0 - e * v_0`.
-/

public section

open scoped NumberField WithZero Matrix
open IsDedekindDomain Module

namespace NumberField.YuPadic

section ArithLattice

variable {K : Type*} [Field K] [NumberField K]

private theorem valued_algebraMap_eq (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    Valued.v (algebraMap K (v.adicCompletion K) x) = v.valuation K x :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x

omit [NumberField K] in
private theorem prod_zpow_mul {ι : Type*} (s : Finset ι) (α : ι → K) (c : ℤ) (x : ι → ℤ) :
    (∏ j ∈ s, α j ^ (c * x j)) = (∏ j ∈ s, α j ^ x j) ^ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_zpow, ih, mul_comm c (x a), zpow_mul]

/-- Linear form `x ↦ ∑ j, x j * ord_v(α j)` on `ℤ^n`. -/
noncomputable def localValHom {n : ℕ} (v : HeightOneSpectrum (𝓞 K)) (α : Fin n → K) :
    (Fin n → ℤ) →ₗ[ℤ] ℤ where
  toFun x := ∑ j, x j * localOrder v (α j)
  map_add' x y := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

@[simp]
theorem localValHom_apply {n : ℕ} (v : HeightOneSpectrum (𝓞 K)) (α : Fin n → K) (x : Fin n → ℤ) :
    localValHom v α x = ∑ j, x j * localOrder v (α j) := by rfl

private theorem localOrder_prod_zpow {n : ℕ} (v : HeightOneSpectrum (𝓞 K))
    {α : Fin n → K} (hα : ∀ j, α j ≠ 0) (x : Fin n → ℤ) :
    localOrder v (∏ j, α j ^ x j) = localValHom v α x := by
  have hmap : algebraMap K (v.adicCompletion K) (∏ j, α j ^ x j) =
      ∏ j, (algebraMap K (v.adicCompletion K) (α j)) ^ x j := by
    simp [map_prod, map_zpow₀]
  rw [← compOrder_algebraMap v, hmap]
  have hsum : ∀ s : Finset (Fin n),
      compOrder v (∏ j ∈ s, (algebraMap K (v.adicCompletion K) (α j)) ^ x j) =
        ∑ j ∈ s, x j * localOrder v (α j) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha0 : (algebraMap K (v.adicCompletion K) (α a)) ^ x a ≠ 0 :=
        zpow_ne_zero _ (by simp [hα a])
      have hs0 : (∏ j ∈ s, (algebraMap K (v.adicCompletion K) (α j)) ^ x j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ zpow_ne_zero _ (by simp [hα j])
      rw [compOrder_mul v ha0 hs0, compOrder_zpow, compOrder_algebraMap, ih]
  simpa [localValHom_apply] using hsum Finset.univ

theorem valuation_prod_zpow_eq_one_of_ker {n : ℕ} (v : HeightOneSpectrum (𝓞 K))
    {α : Fin n → K} (hα : ∀ j, α j ≠ 0) {x : Fin n → ℤ} (hx : localValHom v α x = 0) :
    v.valuation K (∏ j, α j ^ x j) = 1 := by
  have hne : (∏ j, α j ^ x j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ zpow_ne_zero _ (hα j)
  have hord : localOrder v (∏ j, α j ^ x j) = 0 := (localOrder_prod_zpow v hα x).trans hx
  have hne' : algebraMap K (v.adicCompletion K) (∏ j, α j ^ x j) ≠ 0 := by
    rw [map_ne_zero]; exact hne
  have hval : Valued.v (algebraMap K (v.adicCompletion K) (∏ j, α j ^ x j)) = 1 := by
    rw [valued_eq_exp_neg_compOrder v hne', compOrder_algebraMap, hord, neg_zero, WithZero.exp_zero]
  rwa [valued_algebraMap_eq] at hval

private theorem valuation_eq_one_of_sub_one_lt_one (v : HeightOneSpectrum (𝓞 K)) {u : K}
    (hu : v.valuation K (u - 1) < 1) : v.valuation K u = 1 := by
  have hsplit : u = 1 + (u - 1) := by ring
  rw [hsplit]
  have hlt : v.valuation K (u - 1) < v.valuation K 1 := by simpa using hu
  simpa using Valuation.map_add_eq_of_lt_left (v.valuation K) hlt

private theorem localValHom_eq_zero_of_sub_one_lt_one {n : ℕ} (v : HeightOneSpectrum (𝓞 K))
    {α : Fin n → K} (hα : ∀ j, α j ≠ 0) {x : Fin n → ℤ}
    (hx : v.valuation K ((∏ j, α j ^ x j) - 1) < 1) :
    localValHom v α x = 0 := by
  have hval1 : v.valuation K (∏ j, α j ^ x j) = 1 := valuation_eq_one_of_sub_one_lt_one v hx
  have hord0 : localOrder v (∏ j, α j ^ x j) = 0 := by
    rw [← compOrder_algebraMap v]
    have hv1 : Valued.v (algebraMap K (v.adicCompletion K) (∏ j, α j ^ x j)) = 1 := by
      rw [valued_algebraMap_eq, hval1]
    have hne : algebraMap K (v.adicCompletion K) (∏ j, α j ^ x j) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hv1; exact zero_ne_one hv1
    have hexp := valued_eq_exp_neg_compOrder v hne
    rw [hv1, ← WithZero.exp_zero] at hexp
    have := WithZero.exp_injective hexp
    omega
  exact (localOrder_prod_zpow v hα x).symm.trans hord0

/-- Arithmetic sublattice `M ≤ ℤ^n` consisting of exponent vectors `x` with
`v(∏ j, α j ^ x j - 1) < 1`. -/
noncomputable def yuArithLattice {n : ℕ} (v : HeightOneSpectrum (𝓞 K))
    (α : Fin n → K) (hα : ∀ j, α j ≠ 0) : Submodule ℤ (Fin n → ℤ) :=
  AddSubgroup.toIntSubmodule
    { carrier := {x : Fin n → ℤ | v.valuation K ((∏ j, α j ^ x j) - 1) < 1}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ by
        change v.valuation K ((∏ j, α j ^ (x + y) j) - 1) < 1
        have hprod : (∏ j, α j ^ (x + y) j) = (∏ j, α j ^ x j) * (∏ j, α j ^ y j) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ ↦ by simp only [Pi.add_apply, zpow_add₀ (hα j)]
        have hsplit : (∏ j, α j ^ x j) * (∏ j, α j ^ y j) - 1 =
            ((∏ j, α j ^ x j) - 1) * (∏ j, α j ^ y j) + ((∏ j, α j ^ y j) - 1) := by ring
        rw [hprod, hsplit]
        have hvy : v.valuation K (∏ j, α j ^ y j) = 1 := valuation_eq_one_of_sub_one_lt_one v hy
        refine lt_of_le_of_lt ((v.valuation K).map_add _ _) (max_lt ?_ hy)
        rwa [map_mul, hvy, mul_one]
      neg_mem' := fun {x} hx ↦ by
        change v.valuation K ((∏ j, α j ^ (-x) j) - 1) < 1
        have hprod : (∏ j, α j ^ (-x) j) = (∏ j, α j ^ x j)⁻¹ := by
          rw [← Finset.prod_inv_distrib]
          exact Finset.prod_congr rfl fun j _ ↦ by simp only [Pi.neg_apply, zpow_neg]
        have hu0 : (∏ j, α j ^ x j) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ ↦ zpow_ne_zero _ (hα j)
        have hsplit : (∏ j, α j ^ x j)⁻¹ - 1 = -(∏ j, α j ^ x j)⁻¹ * ((∏ j, α j ^ x j) - 1) := by
          field_simp [hu0]; ring
        have hvx : v.valuation K (∏ j, α j ^ x j) = 1 := valuation_eq_one_of_sub_one_lt_one v hx
        rw [hprod, hsplit, map_mul, Valuation.map_neg, map_inv₀, hvx, inv_one, one_mul]
        exact hx }

@[simp]
theorem mem_yuArithLattice {n : ℕ} (v : HeightOneSpectrum (𝓞 K))
    {α : Fin n → K} (hα : ∀ j, α j ≠ 0) {x : Fin n → ℤ} :
    x ∈ yuArithLattice v α hα ↔ v.valuation K ((∏ j, α j ^ x j) - 1) < 1 := by rfl

theorem yuArithLattice_le_ker_localValHom {n : ℕ} (v : HeightOneSpectrum (𝓞 K))
    {α : Fin n → K} (hα : ∀ j, α j ≠ 0) :
    yuArithLattice v α hα ≤ LinearMap.ker (localValHom v α) :=
  fun _ hx ↦ localValHom_eq_zero_of_sub_one_lt_one v hα hx

/-- Residue ring homomorphism `v.valuationSubringAtPrime K →+* (𝓞 K ⧸ v.asIdeal)`. -/
private noncomputable def resRingHom (v : HeightOneSpectrum (𝓞 K)) :
    v.valuationSubringAtPrime K →+* (𝓞 K ⧸ v.asIdeal) := by
  let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  exact IsLocalization.lift (M := v.asIdeal.primeCompl)
    (g := Ideal.Quotient.mk v.asIdeal) fun s ↦ by
      rw [isUnit_iff_ne_zero]
      intro h0
      exact s.property ((Ideal.Quotient.eq_zero_iff_mem).mp h0)

private theorem resRingHom_eq_zero_iff (v : HeightOneSpectrum (𝓞 K))
    (x : v.valuationSubringAtPrime K) :
    resRingHom v x = 0 ↔ v.valuation K (x : K) < 1 := by
  let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  obtain ⟨⟨a, s⟩, hax⟩ := IsLocalization.surj v.asIdeal.primeCompl x
  have hres : resRingHom v x * Ideal.Quotient.mk v.asIdeal (s : 𝓞 K) =
      Ideal.Quotient.mk v.asIdeal a := by
    have h := congrArg (resRingHom v) hax
    simp only [map_mul, resRingHom, IsLocalization.lift_eq] at h
    exact h
  have hs_ne : Ideal.Quotient.mk v.asIdeal (s : 𝓞 K) ≠ 0 := by
    intro h0; exact s.property ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
  have hval_eq : v.valuation K (x : K) = v.intValuation a := by
    have hK : (x : K) * algebraMap (𝓞 K) K (s : 𝓞 K) = algebraMap (𝓞 K) K a := by
      have h := congrArg (algebraMap (v.valuationSubringAtPrime K) K) hax
      rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h
      exact h
    have hvs : v.valuation K (algebraMap (𝓞 K) K (s : 𝓞 K)) = 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
      exact s.property
    have hv := congrArg (v.valuation K) hK
    rw [map_mul, hvs, mul_one, HeightOneSpectrum.valuation_of_algebraMap] at hv
    exact hv
  rw [hval_eq, HeightOneSpectrum.intValuation_lt_one_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,
    ← hres, mul_eq_zero, or_iff_left hs_ne]

private theorem natCard_residue_units (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) :
    Nat.card (𝓞 K ⧸ v.asIdeal)ˣ = p ^ v.asIdeal.inertiaDeg ℤ - 1 := by
  let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  rw [Nat.card_units, ← Ideal.absNorm_eq_natCard, absNorm_asIdeal_eq_pow_inertiaDeg v hp hv]

private theorem mem_valuationSubringAtPrime_iff (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    x ∈ v.valuationSubringAtPrime K ↔ v.valuation K x ≤ 1 := by
  rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  rfl

/-- The index `[ker(localValHom v α) : yuArithLattice v α hα]` divides `p ^ f - 1`. -/
theorem relIndex_yuArithLattice_dvd {n : ℕ} (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {α : Fin n → K} (hα : ∀ j, α j ≠ 0) :
    (yuArithLattice v α hα).toAddSubgroup.relIndex
        (LinearMap.ker (localValHom v α)).toAddSubgroup ∣
      p ^ v.asIdeal.inertiaDeg ℤ - 1 := by
  let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  set K₀ := LinearMap.ker (localValHom v α)
  set M := yuArithLattice v α hα
  have hval_one : ∀ x : K₀, v.valuation K (∏ j, α j ^ x.val j) = 1 :=
    fun x ↦ valuation_prod_zpow_eq_one_of_ker v hα x.property
  let elem : K₀ → v.valuationSubringAtPrime K := fun x ↦
    ⟨∏ j, α j ^ x.val j, (mem_valuationSubringAtPrime_iff v _).mpr (hval_one x).le⟩
  have hres_ne : ∀ x : K₀, resRingHom v (elem x) ≠ 0 := by
    intro x h0
    have hlt := (resRingHom_eq_zero_iff v (elem x)).mp h0
    exact lt_irrefl (1 : WithZero (Multiplicative ℤ)) (hval_one x ▸ hlt)
  let φ : Multiplicative K₀ →* (𝓞 K ⧸ v.asIdeal)ˣ :=
    { toFun := fun x ↦ Units.mk0 (resRingHom v (elem (Multiplicative.toAdd x)))
        (hres_ne (Multiplicative.toAdd x))
      map_one' := by
        apply Units.ext
        have h1 : elem 0 = 1 := Subtype.ext (by simp [elem])
        change resRingHom v (elem 0) = 1
        rw [h1, map_one]
      map_mul' := fun x y ↦ by
        apply Units.ext
        change resRingHom v (elem (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
          resRingHom v (elem (Multiplicative.toAdd x)) *
            resRingHom v (elem (Multiplicative.toAdd y))
        have hmul : elem (Multiplicative.toAdd x + Multiplicative.toAdd y) =
            elem (Multiplicative.toAdd x) * elem (Multiplicative.toAdd y) := by
          apply Subtype.ext
          change (∏ j, α j ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val j) =
            (∏ j, α j ^ (Multiplicative.toAdd x).val j) * (∏ j, α j ^
                (Multiplicative.toAdd y).val j)
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ ↦ by
            simp only [Submodule.coe_add, Pi.add_apply, zpow_add₀ (hα j)]
        rw [hmul, map_mul] }
  have hker_iff : ∀ x : K₀, Multiplicative.ofAdd x ∈ φ.ker ↔ x.val ∈ M := by
    intro x
    rw [MonoidHom.mem_ker, Units.ext_iff]
    change resRingHom v (elem x) = 1 ↔ v.valuation K ((∏ j, α j ^ x.val j) - 1) < 1
    rw [← sub_eq_zero, ← map_one (resRingHom v), ← map_sub, resRingHom_eq_zero_iff]
    rfl
  have hrel_eq : M.toAddSubgroup.relIndex K₀.toAddSubgroup = φ.ker.index := by
    change (M.toAddSubgroup.comap K₀.toAddSubgroup.subtype).index = φ.ker.index
    rw [AddSubgroup.index_eq_card, Subgroup.index_eq_card]
    let e : (K₀.toAddSubgroup ⧸ M.toAddSubgroup.comap K₀.toAddSubgroup.subtype) ≃
        (Multiplicative K₀ ⧸ φ.ker) :=
      Quotient.congr (Multiplicative.ofAdd : K₀ ≃ Multiplicative K₀) fun a b ↦ by
        rw [QuotientAddGroup.leftRel_apply, QuotientGroup.leftRel_apply]
        change (-a + b).val ∈ M ↔ (Multiplicative.ofAdd a)⁻¹ * Multiplicative.ofAdd b ∈ φ.ker
        rw [← ofAdd_neg, ← ofAdd_add, hker_iff]
    exact Nat.card_congr e
  rw [hrel_eq, Subgroup.index_ker, ← natCard_residue_units v hp hv]
  exact Subgroup.card_subgroup_dvd_card φ.range

/-- Rank and covolume bounds for `yuArithLattice v α hα`. -/
theorem finrank_and_covolume_yuArithLattice {n : ℕ} (v : HeightOneSpectrum (𝓞 K))
    {p : ℕ} (hp : p.Prime) (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    {α : Fin n → K} (hα : ∀ j, α j ≠ 0) {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (hH : ∀ j, NumberField.absLogHeight₁ (α j) ≤ h j) :
    let M := yuArithLattice v α hα
    let pf : ℝ := (p : ℝ) ^ v.asIdeal.inertiaDeg ℤ - 1
    (Module.finrank ℤ M = n ∧ latCovolume h M ≤ pf * ∏ j, h j) ∨
    (Module.finrank ℤ M + 1 = n ∧
      latCovolume h M ≤ pf * Real.sqrt (n : ℝ) *
        ((Module.finrank ℚ K : ℝ) / ((v.asIdeal.inertiaDeg ℤ : ℝ) * Real.log (p : ℝ))) *
        ∏ j, h j) := by
  set M := yuArithLattice v α hα
  set K₀ := LinearMap.ker (localValHom v α)
  have hle : M ≤ K₀ := yuArithLattice_le_ker_localValHom v hα
  have hdvd := relIndex_yuArithLattice_dvd v hp hv hα
  have hpf_pos : 0 < p ^ v.asIdeal.inertiaDeg ℤ - 1 := by
    have hf : 1 ≤ v.asIdeal.inertiaDeg ℤ := v.asIdeal.inertiaDeg_pos ℤ
    have hpow : 2 ≤ p ^ v.asIdeal.inertiaDeg ℤ := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ v.asIdeal.inertiaDeg ℤ := Nat.pow_le_pow_right hp.pos hf
    omega
  have hrel_le : M.toAddSubgroup.relIndex K₀.toAddSubgroup ≤ p ^ v.asIdeal.inertiaDeg ℤ - 1 :=
    Nat.le_of_dvd hpf_pos hdvd
  have hrel_pos : 0 < M.toAddSubgroup.relIndex K₀.toAddSubgroup := by
    have hne : M.toAddSubgroup.relIndex K₀.toAddSubgroup ≠ 0 := by
      intro h0
      rw [h0, zero_dvd_iff] at hdvd
      omega
    exact Nat.pos_of_ne_zero hne
  have hrk_eq : Module.finrank ℤ M = Module.finrank ℤ K₀ := by
    have hle_rk : Module.finrank ℤ M ≤ Module.finrank ℤ K₀ := Submodule.finrank_mono hle
    have hge_rk : Module.finrank ℤ K₀ ≤ Module.finrank ℤ M := by
      let k : ℕ := M.toAddSubgroup.relIndex K₀.toAddSubgroup
      have hmul_mem : ∀ x : K₀, (k : ℤ) • x.val ∈ M := fun x ↦ by
        have h1 : k • (⟨x.val, x.property⟩ : K₀.toAddSubgroup) ∈
            M.toAddSubgroup.comap K₀.toAddSubgroup.subtype :=
          AddSubgroup.nsmul_index_mem (M.toAddSubgroup.comap K₀.toAddSubgroup.subtype)
            (⟨x.val, x.property⟩ : K₀.toAddSubgroup)
        have h2 : k • x.val ∈ M := h1
        rwa [← natCast_zsmul] at h2
      let f : K₀ →ₗ[ℤ] M :=
        { toFun := fun x ↦ ⟨(k : ℤ) • x.val, hmul_mem x⟩
          map_add' := fun x y ↦ Subtype.ext (smul_add _ _ _)
          map_smul' := fun c x ↦ Subtype.ext (smul_comm _ _ _) }
      have hf_inj : Function.Injective f := by
        intro x y hxy
        have hval := congrArg Subtype.val hxy
        have hk0 : (k : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hrel_pos.ne'
        apply Subtype.ext
        ext j
        have hj : (k : ℤ) * x.val j = (k : ℤ) * y.val j := congrFun hval j
        exact mul_left_cancel₀ hk0 hj
      exact LinearMap.finrank_le_finrank_of_injective hf_inj
    omega
  have hcov_eq := latCovolume_eq_relIndex_mul hh hle hrk_eq
  have hpfR : (M.toAddSubgroup.relIndex K₀.toAddSubgroup : ℝ) ≤
      (p : ℝ) ^ v.asIdeal.inertiaDeg ℤ - 1 := by
    have h1 : (M.toAddSubgroup.relIndex K₀.toAddSubgroup : ℝ) ≤
        ((p ^ v.asIdeal.inertiaDeg ℤ - 1 : ℕ) : ℝ) := by exact_mod_cast hrel_le
    have hpow1 : 1 ≤ p ^ v.asIdeal.inertiaDeg ℤ := Nat.one_le_pow _ _ hp.pos
    rwa [Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_one] at h1
  by_cases hzero : localValHom v α = 0
  · left
    have hKtop : K₀ = ⊤ := LinearMap.ker_eq_top.mpr hzero
    refine ⟨?_, ?_⟩
    · rw [hrk_eq, hKtop, finrank_top, Module.finrank_pi, Fintype.card_fin]
    · rw [hcov_eq, hKtop, latCovolume_top hh]
      rw [hKtop] at hpfR
      exact mul_le_mul_of_nonneg_right hpfR (Finset.prod_nonneg fun j _ ↦ (hh j).le)
  · right
    have hw_ne : (fun j ↦ localOrder v (α j)) ≠ 0 := by
      intro h0
      apply hzero
      ext x
      simp [localValHom_apply, congrFun h0]
    have hker_res := latCovolume_ker_linearForm_le hh (fun j ↦ localOrder v (α j)) hw_ne
    have hKeq : K₀ = LinearMap.ker
        ({ toFun := fun x : Fin n → ℤ ↦ ∑ j, x j * localOrder v (α j)
           map_add' := fun x y ↦ by simp [add_mul, Finset.sum_add_distrib]
           map_smul' := fun c x ↦ by simp [Finset.mul_sum, mul_assoc] } :
          (Fin n → ℤ) →ₗ[ℤ] ℤ) := by
      ext x
      simp [K₀, LinearMap.mem_ker, localValHom_apply]
    dsimp only at hker_res
    rw [← hKeq] at hker_res
    refine ⟨by omega, ?_⟩
    have hflog_pos : 0 < (v.asIdeal.inertiaDeg ℤ : ℝ) * Real.log (p : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (v.asIdeal.inertiaDeg_pos ℤ))
        (Real.log_pos (by exact_mod_cast hp.one_lt))
    have hterm : ∀ j, |(localOrder v (α j) : ℝ)| / h j ≤
        (Module.finrank ℚ K : ℝ) / ((v.asIdeal.inertiaDeg ℤ : ℝ) * Real.log (p : ℝ)) := by
      intro j
      have h1 := abs_localOrder_mul_le_absLogHeight₁ v hp hv (α j)
      have h2 : |(localOrder v (α j) : ℝ)| * ((v.asIdeal.inertiaDeg ℤ : ℝ) * Real.log (p : ℝ)) ≤
          (Module.finrank ℚ K : ℝ) * h j :=
        h1.trans (mul_le_mul_of_nonneg_left (hH j) (Nat.cast_nonneg _))
      rw [div_le_div_iff₀ (hh j) hflog_pos]
      linarith
    have hsqrt_le : Real.sqrt (∑ j : Fin n, ((localOrder v (α j) : ℝ) / h j) ^ 2) ≤
        Real.sqrt (n : ℝ) *
          ((Module.finrank ℚ K : ℝ) / ((v.asIdeal.inertiaDeg ℤ : ℝ) * Real.log (p : ℝ))) := by
      set B := (Module.finrank ℚ K : ℝ) / ((v.asIdeal.inertiaDeg ℤ : ℝ) * Real.log (p : ℝ))
      have hB0 : 0 ≤ B := div_nonneg (Nat.cast_nonneg _) hflog_pos.le
      have hsum : ∑ j : Fin n, ((localOrder v (α j) : ℝ) / h j) ^ 2 ≤ (n : ℝ) * B ^ 2 := by
        calc ∑ j : Fin n, ((localOrder v (α j) : ℝ) / h j) ^ 2
            = ∑ j : Fin n, (|(localOrder v (α j) : ℝ)| / h j) ^ 2 := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [div_pow, div_pow, sq_abs]
          _ ≤ ∑ _j : Fin n, B ^ 2 := Finset.sum_le_sum fun j _ ↦
                pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (hh j).le) (hterm j) 2
          _ = (n : ℝ) * B ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc Real.sqrt (∑ j : Fin n, ((localOrder v (α j) : ℝ) / h j) ^ 2)
          ≤ Real.sqrt ((n : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsum
        _ = Real.sqrt (n : ℝ) * Real.sqrt (B ^ 2) := Real.sqrt_mul (Nat.cast_nonneg n) _
        _ = Real.sqrt (n : ℝ) * B := by rw [Real.sqrt_sq hB0]
    have hcovK : latCovolume h K₀ ≤ Real.sqrt (n : ℝ) *
        ((Module.finrank ℚ K : ℝ) / ((v.asIdeal.inertiaDeg ℤ : ℝ) * Real.log (p : ℝ))) *
        ∏ j, h j :=
      hker_res.2.trans (mul_le_mul_of_nonneg_right hsqrt_le
        (Finset.prod_nonneg fun j _ ↦ (hh j).le))
    have hKpos : 0 ≤ latCovolume h K₀ := (latCovolume_pos hh K₀).le
    have hpf0 : 0 ≤ (p : ℝ) ^ v.asIdeal.inertiaDeg ℤ - 1 := by
      have : (1 : ℝ) ≤ (p : ℝ) ^ v.asIdeal.inertiaDeg ℤ := by
        exact_mod_cast Nat.one_le_pow (v.asIdeal.inertiaDeg ℤ) p hp.pos
      linarith
    calc latCovolume h M
        = (M.toAddSubgroup.relIndex K₀.toAddSubgroup : ℝ) * latCovolume h K₀ := hcov_eq
      _ ≤ ((p : ℝ) ^ v.asIdeal.inertiaDeg ℤ - 1) * latCovolume h K₀ :=
          mul_le_mul_of_nonneg_right hpfR hKpos
      _ ≤ ((p : ℝ) ^ v.asIdeal.inertiaDeg ℤ - 1) * (Real.sqrt (n : ℝ) *
            ((Module.finrank ℚ K : ℝ) / ((v.asIdeal.inertiaDeg ℤ : ℝ) * Real.log (p : ℝ))) *
            ∏ j, h j) := mul_le_mul_of_nonneg_left hcovK hpf0
      _ = ((p : ℝ) ^ v.asIdeal.inertiaDeg ℤ - 1) * Real.sqrt (n : ℝ) *
            ((Module.finrank ℚ K : ℝ) / ((v.asIdeal.inertiaDeg ℤ : ℝ) * Real.log (p : ℝ))) *
            ∏ j, h j := by ring

end ArithLattice

section OptimalSublattice

variable {K : Type*} [Field K] [NumberField K]

/-- If `(p : ℤ) • x ∈ yuArithLattice v α hα`, then `x ∈ yuArithLattice v α hα`, because `p` is
coprime to `|(𝓞 K ⧸ v.asIdeal)ˣ| = p ^ f - 1`. -/
theorem mem_yuArithLattice_of_prime_smul {n : ℕ} (v : HeightOneSpectrum (𝓞 K))
    {p : ℕ} (hp : p.Prime) (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    {α : Fin n → K} (hα : ∀ j, α j ≠ 0) {x : Fin n → ℤ}
    (hpx : (p : ℤ) • x ∈ yuArithLattice v α hα) :
    x ∈ yuArithLattice v α hα := by
  let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have hker_px : localValHom v α ((p : ℤ) • x) = 0 :=
    yuArithLattice_le_ker_localValHom v hα hpx
  rw [map_smul, smul_eq_mul, mul_eq_zero] at hker_px
  have hker_x : localValHom v α x = 0 :=
    hker_px.resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hval_u : v.valuation K (∏ j, α j ^ x j) = 1 :=
    valuation_prod_zpow_eq_one_of_ker v hα hker_x
  let u : v.valuationSubringAtPrime K :=
    ⟨∏ j, α j ^ x j, (mem_valuationSubringAtPrime_iff v _).mpr hval_u.le⟩
  have hres_ne : resRingHom v u ≠ 0 := by
    intro h0
    have hlt := (resRingHom_eq_zero_iff v u).mp h0
    exact lt_irrefl (1 : WithZero (Multiplicative ℤ)) (hval_u ▸ hlt)
  let r : (𝓞 K ⧸ v.asIdeal)ˣ := Units.mk0 (resRingHom v u) hres_ne
  have hup_eq : (u ^ p : v.valuationSubringAtPrime K).val = ∏ j, α j ^ ((p : ℤ) • x) j := by
    change (∏ j, α j ^ x j) ^ p = ∏ j, α j ^ ((p : ℤ) * x j)
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [mul_comm, zpow_mul, zpow_natCast]
  have hrp : r ^ p = 1 := by
    apply Units.ext
    change (resRingHom v u) ^ p = 1
    rw [← map_pow, ← sub_eq_zero, ← map_one (resRingHom v), ← map_sub, resRingHom_eq_zero_iff]
    change v.valuation K ((u ^ p : v.valuationSubringAtPrime K).val - 1) < 1
    rw [hup_eq]
    exact hpx
  have hcard := natCard_residue_units v hp hv
  have hcard_pos : 0 < Nat.card (𝓞 K ⧸ v.asIdeal)ˣ := by
    rw [hcard]
    have hf : 1 ≤ v.asIdeal.inertiaDeg ℤ := v.asIdeal.inertiaDeg_pos ℤ
    have hpow : 2 ≤ p ^ v.asIdeal.inertiaDeg ℤ := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ v.asIdeal.inertiaDeg ℤ := Nat.pow_le_pow_right hp.pos hf
    omega
  have _ : Finite (𝓞 K ⧸ v.asIdeal)ˣ := Nat.finite_of_card_ne_zero hcard_pos.ne'
  let _ : Fintype (𝓞 K ⧸ v.asIdeal)ˣ := Fintype.ofFinite _
  have hdvd1 : orderOf r ∣ p := orderOf_dvd_of_pow_eq_one hrp
  have hdvd2 : orderOf r ∣ p ^ v.asIdeal.inertiaDeg ℤ - 1 := by
    rw [← hcard, Nat.card_eq_fintype_card]
    exact orderOf_dvd_card
  have hcop : Nat.Coprime p (p ^ v.asIdeal.inertiaDeg ℤ - 1) := by
    have hpow1 : 1 ≤ p ^ v.asIdeal.inertiaDeg ℤ := Nat.one_le_pow _ _ hp.pos
    have hdvd_p : p ∣ p ^ v.asIdeal.inertiaDeg ℤ :=
      dvd_pow_self p (v.asIdeal.inertiaDeg_pos ℤ).ne'
    refine Nat.coprime_of_dvd' fun q hq hqp hqsub ↦ ?_
    have hqpow : q ∣ p ^ v.asIdeal.inertiaDeg ℤ := hqp.trans hdvd_p
    have hq1 : q ∣ 1 := by
      have hsub := Nat.dvd_sub hqpow hqsub
      rwa [Nat.sub_sub_self hpow1] at hsub
    exact hq1
  have hord1 : orderOf r = 1 :=
    Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd1 hdvd2)
  have hr1 : r = 1 := orderOf_eq_one_iff.mp hord1
  have hres1 : resRingHom v u = 1 := congrArg Units.val hr1
  have hsub0 : resRingHom v (u - 1) = 0 := by rw [map_sub, map_one, hres1, sub_self]
  exact (resRingHom_eq_zero_iff v (u - 1)).mp hsub0

/-- Existence of an optimal sublattice `Λ₀ ≤ yuArithLattice v α hα` containing `b` minimizing
`A ^ (rank Λ) * V_Λ`, automatically saturated in `yuArithLattice v α hα` and `p`-saturated in
`ℤ^n`. -/
theorem exists_optimal_sublattice {n : ℕ} (v : HeightOneSpectrum (𝓞 K))
    {p : ℕ} (hp : p.Prime) (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    {α : Fin n → K} (hα : ∀ j, α j ≠ 0) {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    {b : Fin n → ℤ} (hbM : b ∈ yuArithLattice v α hα) (hb0 : b ≠ 0) {A : ℝ} (hA : 0 < A) :
    ∃ Λ₀ : Submodule ℤ (Fin n → ℤ),
      Λ₀ ≤ yuArithLattice v α hα ∧ b ∈ Λ₀ ∧ 1 ≤ Module.finrank ℤ Λ₀ ∧
      (∀ Λ ≤ yuArithLattice v α hα, b ∈ Λ →
        A ^ Module.finrank ℤ Λ₀ * latCovolume h Λ₀ ≤
          A ^ Module.finrank ℤ Λ * latCovolume h Λ) ∧
      (∀ x ∈ yuArithLattice v α hα, ∀ m : ℤ, m ≠ 0 → m • x ∈ Λ₀ → x ∈ Λ₀) ∧
      (∀ x : Fin n → ℤ, (p : ℤ) • x ∈ Λ₀ → x ∈ Λ₀) := by
  set M := yuArithLattice v α hα
  obtain ⟨Λ₀, ⟨hΛ₀M, hbΛ₀⟩, hmin'⟩ :=
    exists_min_weighted_covolume hh hA {Λ | Λ ≤ M ∧ b ∈ Λ} ⟨M, le_rfl, hbM⟩
  have hmin : ∀ Λ ≤ M, b ∈ Λ →
      A ^ Module.finrank ℤ Λ₀ * latCovolume h Λ₀ ≤ A ^ Module.finrank ℤ Λ * latCovolume h Λ :=
    fun Λ hΛM hbΛ ↦ hmin' Λ ⟨hΛM, hbΛ⟩
  have hrk1 : 1 ≤ Module.finrank ℤ Λ₀ := by
    have hli : LinearIndependent ℤ (fun _ : Fin 1 ↦ (⟨b, hbΛ₀⟩ : Λ₀)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 : g 0 • b = 0 := by
        simpa using congrArg Subtype.val hg
      rcases smul_eq_zero.mp h0 with hg0 | hb
      · simpa [Fin.eq_zero i] using hg0
      · exact (hb0 hb).elim
    simpa using hli.fintype_card_le_finrank
  have hsatM : ∀ x ∈ M, ∀ m : ℤ, m ≠ 0 → m • x ∈ Λ₀ → x ∈ Λ₀ := by
    intro x hxM m hm hmx
    set Λ' : Submodule ℤ (Fin n → ℤ) := Λ₀ ⊔ Submodule.span ℤ {x}
    have hΛ'M : Λ' ≤ M := sup_le hΛ₀M (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxM))
    have hle' : Λ₀ ≤ Λ' := le_sup_left
    have hbΛ' : b ∈ Λ' := hle' hbΛ₀
    have hmul_in : ∀ y ∈ Λ', m • y ∈ Λ₀ := by
      intro y hy
      rcases Submodule.mem_sup.mp hy with ⟨u, hu, w, hw, rfl⟩
      rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
      rw [smul_add, smul_comm]
      exact Λ₀.add_mem (Λ₀.smul_mem m hu) (Λ₀.smul_mem c hmx)
    have hrk_eq : Module.finrank ℤ Λ₀ = Module.finrank ℤ Λ' := by
      have hle_rk : Module.finrank ℤ Λ₀ ≤ Module.finrank ℤ Λ' := Submodule.finrank_mono hle'
      have hge_rk : Module.finrank ℤ Λ' ≤ Module.finrank ℤ Λ₀ := by
        let f : Λ' →ₗ[ℤ] Λ₀ :=
          { toFun := fun y ↦ ⟨m • y.val, hmul_in y.val y.property⟩
            map_add' := fun y₁ y₂ ↦ Subtype.ext (smul_add _ _ _)
            map_smul' := fun c y ↦ Subtype.ext (smul_comm _ _ _) }
        have hf_inj : Function.Injective f := by
          intro y₁ y₂ hxy
          have hval := congrArg Subtype.val hxy
          apply Subtype.ext; ext j
          have hj : m * y₁.val j = m * y₂.val j := congrFun hval j
          exact mul_left_cancel₀ hm hj
        exact LinearMap.finrank_le_finrank_of_injective hf_inj
      omega
    have hopt := hmin Λ' hΛ'M hbΛ'
    rw [hrk_eq, latCovolume_eq_relIndex_mul hh hle' hrk_eq] at hopt
    have hposA : 0 < A ^ Module.finrank ℤ Λ' := pow_pos hA _
    have hposV : 0 < latCovolume h Λ' := latCovolume_pos hh Λ'
    have hrel_le1 : (Λ₀.toAddSubgroup.relIndex Λ'.toAddSubgroup : ℝ) ≤ 1 := by
      have h1 : A ^ Module.finrank ℤ Λ' * latCovolume h Λ' *
          (Λ₀.toAddSubgroup.relIndex Λ'.toAddSubgroup : ℝ) ≤
          A ^ Module.finrank ℤ Λ' * latCovolume h Λ' * 1 := by linarith
      exact le_of_mul_le_mul_left h1 (mul_pos hposA hposV)
    have hrel_ne0 : Λ₀.toAddSubgroup.relIndex Λ'.toAddSubgroup ≠ 0 := by
      intro h0
      have hcov0 : latCovolume h Λ₀ = 0 := by
        rw [latCovolume_eq_relIndex_mul hh hle' hrk_eq, h0, Nat.cast_zero, zero_mul]
      exact (latCovolume_pos hh Λ₀).ne' hcov0
    have hrel1 : Λ₀.toAddSubgroup.relIndex Λ'.toAddSubgroup = 1 := by
      have hleN : Λ₀.toAddSubgroup.relIndex Λ'.toAddSubgroup ≤ 1 := by exact_mod_cast hrel_le1
      omega
    have hxΛ' : x ∈ Λ' := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))
    have hmem1 : (1 : ℕ) • (⟨x, hxΛ'⟩ : Λ'.toAddSubgroup) ∈
        Λ₀.toAddSubgroup.comap Λ'.toAddSubgroup.subtype := by
      rw [← hrel1]
      exact AddSubgroup.nsmul_index_mem (Λ₀.toAddSubgroup.comap Λ'.toAddSubgroup.subtype)
        ⟨x, hxΛ'⟩
    simp only [one_nsmul, AddSubgroup.mem_comap, AddSubgroup.coe_subtype] at hmem1
    exact hmem1
  have hpsat : ∀ x : Fin n → ℤ, (p : ℤ) • x ∈ Λ₀ → x ∈ Λ₀ := fun x hpx ↦
    hsatM x (mem_yuArithLattice_of_prime_smul v hp hv hα (hΛ₀M hpx)) (p : ℤ)
      (Nat.cast_ne_zero.mpr hp.ne_zero) hpx
  exact ⟨Λ₀, hΛ₀M, hbΛ₀, hrk1, hmin, hsatM, hpsat⟩

/-- Weighted covolume bound `A ^ r * V_{Λ₀} ≤ A ^ n * (p ^ f - 1) * ∏ h_j` for the optimal
sublattice `Λ₀`. -/
theorem optimal_weighted_covolume_le {n : ℕ} (v : HeightOneSpectrum (𝓞 K))
    {p : ℕ} (hp : p.Prime) (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    {α : Fin n → K} (hα : ∀ j, α j ≠ 0) {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (hH : ∀ j, NumberField.absLogHeight₁ (α j) ≤ h j)
    {b : Fin n → ℤ} (hbM : b ∈ yuArithLattice v α hα)
    {A : ℝ} (hA : Real.sqrt (n : ℝ) *
      ((Module.finrank ℚ K : ℝ) / ((v.asIdeal.inertiaDeg ℤ : ℝ) * Real.log (p : ℝ))) ≤ A)
    {Λ₀ : Submodule ℤ (Fin n → ℤ)}
    (hopt : ∀ Λ ≤ yuArithLattice v α hα, b ∈ Λ →
      A ^ Module.finrank ℤ Λ₀ * latCovolume h Λ₀ ≤ A ^ Module.finrank ℤ Λ * latCovolume h Λ) :
    A ^ Module.finrank ℤ Λ₀ * latCovolume h Λ₀ ≤
      A ^ n * ((p : ℝ) ^ v.asIdeal.inertiaDeg ℤ - 1) * ∏ j, h j := by
  have hM := hopt (yuArithLattice v α hα) le_rfl hbM
  refine hM.trans ?_
  have hA0 : 0 ≤ A := by
    have hflog : 0 < (v.asIdeal.inertiaDeg ℤ : ℝ) * Real.log (p : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (v.asIdeal.inertiaDeg_pos ℤ))
        (Real.log_pos (by exact_mod_cast hp.one_lt))
    exact le_trans (by positivity) hA
  have hpf0 : 0 ≤ (p : ℝ) ^ v.asIdeal.inertiaDeg ℤ - 1 := by
    have : (1 : ℝ) ≤ (p : ℝ) ^ v.asIdeal.inertiaDeg ℤ := by
      exact_mod_cast Nat.one_le_pow (v.asIdeal.inertiaDeg ℤ) p hp.pos
    linarith
  have hprod0 : 0 ≤ ∏ j, h j := Finset.prod_nonneg fun j _ ↦ (hh j).le
  rcases finrank_and_covolume_yuArithLattice v hp hv hα hh hH with ⟨hrk, hcov⟩ | ⟨hrk, hcov⟩
  · rw [hrk]
    calc A ^ n * latCovolume h (yuArithLattice v α hα)
        ≤ A ^ n * (((p : ℝ) ^ v.asIdeal.inertiaDeg ℤ - 1) * ∏ j, h j) :=
          mul_le_mul_of_nonneg_left hcov (pow_nonneg hA0 _)
      _ = A ^ n * ((p : ℝ) ^ v.asIdeal.inertiaDeg ℤ - 1) * ∏ j, h j := by ring
  · set rM := Module.finrank ℤ (yuArithLattice v α hα)
    have hAn : A ^ rM * A = A ^ n := by rw [← pow_succ, hrk]
    calc A ^ rM * latCovolume h (yuArithLattice v α hα)
        ≤ A ^ rM * (((p : ℝ) ^ v.asIdeal.inertiaDeg ℤ - 1) * Real.sqrt (n : ℝ) *
            ((Module.finrank ℚ K : ℝ) / ((v.asIdeal.inertiaDeg ℤ : ℝ) * Real.log (p : ℝ))) *
            ∏ j, h j) := mul_le_mul_of_nonneg_left hcov (pow_nonneg hA0 _)
      _ = A ^ rM * (Real.sqrt (n : ℝ) *
            ((Module.finrank ℚ K : ℝ) / ((v.asIdeal.inertiaDeg ℤ : ℝ) * Real.log (p : ℝ)))) *
            (((p : ℝ) ^ v.asIdeal.inertiaDeg ℤ - 1) * ∏ j, h j) := by ring
      _ ≤ A ^ rM * A * (((p : ℝ) ^ v.asIdeal.inertiaDeg ℤ - 1) * ∏ j, h j) := by
            gcongr
      _ = A ^ n * ((p : ℝ) ^ v.asIdeal.inertiaDeg ℤ - 1) * ∏ j, h j := by rw [hAn]; ring

end OptimalSublattice

section RankOneBound

variable {K : Type*} [Field K] [NumberField K]

theorem yuQ_pow_props {n : ℕ} (v : HeightOneSpectrum (𝓞 K))
    {p : ℕ} (hp : p.Prime) (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    {α : Fin n → K} (hα : ∀ j, α j ≠ 0) {x : Fin n → ℤ} (hx : x ∈ yuArithLattice v α hα) :
    let e := v.asIdeal.ramificationIdx ℤ
    let u : v.adicCompletion K := algebraMap K (v.adicCompletion K) (∏ j, α j ^ x j)
    Valued.v (u ^ yuQ p e - 1) ≤ WithZero.exp (-(yuR p e : ℤ)) ∧
      InExpDisk v p (u ^ yuQ p e - 1) := by
  set e := v.asIdeal.ramificationIdx ℤ
  set q := yuQ p e
  set u : v.adicCompletion K := algebraMap K (v.adicCompletion K) (∏ j, α j ^ x j)
  have hu_lt1 : Valued.v (u - 1) ≤ WithZero.exp (-1 : ℤ) := by
    have hlt1 : Valued.v (u - 1) < 1 := by
      have : u - 1 = algebraMap K (v.adicCompletion K) ((∏ j, α j ^ x j) - 1) := by simp [u]
      rw [this, valued_algebraMap_eq]
      exact hx
    rw [valued_le_exp_neg_iff]
    rcases eq_or_ne (u - 1) 0 with h0 | hne
    · exact Or.inl h0
    · right
      rw [valued_eq_exp_neg_compOrder v hne, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt1
      omega
  have huq := valued_pow_yuQ_sub_one_le v hp hv hu_lt1
  refine ⟨huq, (inExpDisk_iff v p _).mpr ?_⟩
  rcases eq_or_ne (u ^ q - 1) 0 with h0 | hne
  · exact Or.inl h0
  · right
    have hord : (yuR p e : ℤ) ≤ compOrder v (u ^ q - 1) :=
      ((valued_le_exp_neg_iff v _ _).mp huq).resolve_left hne
    have h2e := two_mul_e_le_pred_mul_yuR hp (v.asIdeal.ramificationIdx_pos ℤ)
    have hp1N : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
      rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    have h2eZ : 2 * (e : ℤ) ≤ ((p : ℤ) - 1) * (yuR p e : ℤ) := by
      have h' : ((2 * e : ℕ) : ℤ) ≤ (((p - 1) * yuR p e : ℕ) : ℤ) := by exact_mod_cast h2e
      simpa [hp1N] using h'
    have hp1 : (0 : ℤ) ≤ (p : ℤ) - 1 := by have := hp.two_le; omega
    have h1 := mul_le_mul_of_nonneg_left hord hp1
    have he_pos : (1 : ℤ) ≤ (e : ℤ) := by exact_mod_cast v.asIdeal.ramificationIdx_pos ℤ
    linarith

/-- Base case `r = 1`: when `Λ₀ ≤ yuArithLattice v α hα` has rank `1`, the `v`-adic order of
`(∏ j, α j ^ b j) - 1` is bounded explicitly by `latCovolume h Λ₀` and `log B`. -/
theorem localOrder_le_of_finrank_eq_one {n : ℕ} (v : HeightOneSpectrum (𝓞 K))
    {p : ℕ} (hp : p.Prime) (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    {α : Fin n → K} (hα : ∀ j, α j ≠ 0) {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (hH : ∀ j, NumberField.absLogHeight₁ (α j) ≤ h j)
    {Λ₀ : Submodule ℤ (Fin n → ℤ)} (hΛ₀ : Λ₀ ≤ yuArithLattice v α hα)
    (hrk : Module.finrank ℤ Λ₀ = 1)
    {b : Fin n → ℤ} (hbΛ₀ : b ∈ Λ₀) (hb0 : b ≠ 0)
    (hΞ : (∏ j, α j ^ b j) - 1 ≠ 0)
    (hlt : (v.asIdeal.ramificationIdx ℤ : ℤ) <
      ((p : ℤ) - 1) * localOrder v ((∏ j, α j ^ b j) - 1))
    {B : ℕ} (hB : ∀ j, (b j).natAbs ≤ B) :
    (localOrder v ((∏ j, α j ^ b j) - 1) : ℝ) ≤
      ((Module.finrank ℚ K : ℝ) / ((v.asIdeal.inertiaDeg ℤ : ℝ) * Real.log (p : ℝ))) *
          (Real.log 2 +
            (yuQ p (v.asIdeal.ramificationIdx ℤ) : ℝ) * Real.sqrt (n : ℝ) * latCovolume h Λ₀) +
        (v.asIdeal.ramificationIdx ℤ : ℝ) * (Real.log (B : ℝ) / Real.log (p : ℝ)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  set e := v.asIdeal.ramificationIdx ℤ
  set f := v.asIdeal.inertiaDeg ℤ
  set q := yuQ p e
  have he_pos : 1 ≤ e := v.asIdeal.ramificationIdx_pos ℤ
  have hf_pos : 1 ≤ f := v.asIdeal.inertiaDeg_pos ℤ
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hflog_pos : 0 < (f : ℝ) * Real.log (p : ℝ) := mul_pos (Nat.cast_pos.mpr hf_pos) hlogp_pos
  let e₀ : Basis (Fin 1) ℤ Λ₀ :=
    (Free.chooseBasis ℤ Λ₀).reindex
      (Fintype.equivFinOfCardEq ((Module.finrank_eq_card_chooseBasisIndex ℤ Λ₀).symm.trans hrk))
  set g : Λ₀ := e₀ 0
  have hcov_eq : latCovolume h Λ₀ = ‖weightedEmbed h g.val‖ := by
    have hsq := latCovolume_sq_eq_det_gram hh Λ₀ e₀
    have hdet : (Matrix.gram ℝ (fun i : Fin 1 ↦ weightedEmbed h (e₀ i).val)).det =
        ‖weightedEmbed h g.val‖ ^ 2 := by
      rw [Matrix.det_fin_one, Matrix.gram_apply, real_inner_self_eq_norm_sq]
    rw [hdet] at hsq
    have hpos : 0 ≤ latCovolume h Λ₀ := (latCovolume_pos hh Λ₀).le
    have hnorm0 : 0 ≤ ‖weightedEmbed h g.val‖ := norm_nonneg _
    nlinarith
  set m : ℤ := e₀.repr ⟨b, hbΛ₀⟩ 0
  have hb_eq : b = m • g.val := by
    have h := congrArg Subtype.val (e₀.sum_repr ⟨b, hbΛ₀⟩).symm
    simpa [m, g] using h
  have hm0 : m ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hb_eq; exact hb0 hb_eq
  have hg0 : g.val ≠ 0 := by
    intro h0; rw [h0, smul_zero] at hb_eq; exact hb0 hb_eq
  have hm_le_B : m.natAbs ≤ B := by
    have hex : ∃ j, g.val j ≠ 0 := by
      by_contra hall; push Not at hall; exact hg0 (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    have h1 : 1 ≤ (g.val j₀).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hj₀)
    have hbj : b j₀ = m * g.val j₀ := by simpa [Pi.smul_apply] using congrFun hb_eq j₀
    calc m.natAbs = m.natAbs * 1 := (mul_one _).symm
      _ ≤ m.natAbs * (g.val j₀).natAbs := Nat.mul_le_mul_left _ h1
      _ = (b j₀).natAbs := by rw [hbj, Int.natAbs_mul]
      _ ≤ B := hB j₀
  have hpv_le : (padicValInt p m : ℝ) ≤ Real.log (B : ℝ) / Real.log (p : ℝ) := by
    rw [le_div_iff₀ hlogp_pos]
    have hdvd : p ^ padicValInt p m ∣ m.natAbs :=
      (multiplicity_dvd_iff_le (p := p) (Int.natAbs_ne_zero.mpr hm0)).mpr le_rfl
    have hpow_le : p ^ padicValInt p m ≤ B :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hm0)) hdvd).trans hm_le_B
    have hpowR : ((p : ℝ) ^ padicValInt p m) ≤ (B : ℝ) := by exact_mod_cast hpow_le
    have hlog := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp.pos) _) hpowR
    rwa [Real.log_pow] at hlog
  set xb : K := ∏ j, α j ^ b j
  set xg : K := ∏ j, α j ^ g.val j
  have hxb_eq : xb = xg ^ m := by
    simp only [xb, xg, hb_eq, Pi.smul_apply, smul_eq_mul]
    exact prod_zpow_mul Finset.univ α m g.val
  set ub : v.adicCompletion K := algebraMap K (v.adicCompletion K) xb
  set ug : v.adicCompletion K := algebraMap K (v.adicCompletion K) xg
  have hub1 : ub ≠ 1 := fun h1 ↦ hΞ (sub_eq_zero.mpr
    ((algebraMap K (v.adicCompletion K)).injective (by simpa [ub] using h1)))
  have hub_lt : (e : ℤ) < ((p : ℤ) - 1) * compOrder v (ub - 1) := by
    have : ub - 1 = algebraMap K (v.adicCompletion K) (xb - 1) := by simp [ub]
    rwa [this, compOrder_algebraMap]
  have hqZ : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (yuQ_pos hp).ne'
  have hubq := compOrder_zpow_sub_one_eq v hp hv hub1 hub_lt hqZ
  have hxbq_eq : ub ^ q = (ug ^ q) ^ m := by
    have : ub = ug ^ m := by simp [ub, ug, hxb_eq, map_zpow₀]
    rw [this, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  have hubq_ne : ub ^ q ≠ 1 := by simpa [zpow_natCast] using hubq.1
  have hugq_ne : ug ^ q ≠ 1 := by
    intro h1
    apply hubq_ne
    rw [hxbq_eq, h1, one_zpow]
  have hugq_props := yuQ_pow_props v hp hv hα (hΛ₀ g.property)
  have hugq_lt : (e : ℤ) < ((p : ℤ) - 1) * compOrder v (ug ^ q - 1) :=
    ((inExpDisk_iff v p _).mp hugq_props.2).resolve_left (sub_ne_zero.mpr hugq_ne)
  have hrel_ord := (compOrder_zpow_sub_one_eq v hp hv hugq_ne hugq_lt hm0).2
  rw [← hxbq_eq] at hrel_ord
  have hubq_ord : compOrder v (ub ^ q - 1) =
      localOrder v (xb - 1) + (e : ℤ) * (yuStepIdx p e : ℤ) := by
    have h1 := hubq.2
    rw [zpow_natCast] at h1
    have hsub : ub - 1 = algebraMap K (v.adicCompletion K) (xb - 1) := by simp [ub]
    have hpvq : padicValInt p (q : ℤ) = yuStepIdx p e := by
      rw [padicValInt.of_nat, show q = yuQ p e from rfl, yuQ_eq_pow]
      exact multiplicity_pow_self_of_prime hp.prime _
    rw [hsub, compOrder_algebraMap, hpvq] at h1
    exact h1
  have hord_le : (localOrder v (xb - 1) : ℝ) ≤
      (localOrder v (xg ^ q - 1) : ℝ) + (e : ℝ) * (padicValInt p m : ℝ) := by
    have hmap : ug ^ q - 1 = algebraMap K (v.adicCompletion K) (xg ^ q - 1) := by
      simp [ug, map_pow]
    rw [hmap, compOrder_algebraMap] at hrel_ord
    have hstep0 : (0 : ℤ) ≤ (e : ℤ) * (yuStepIdx p e : ℤ) := by positivity
    have hZ : localOrder v (xb - 1) ≤
        localOrder v (xg ^ q - 1) + (e : ℤ) * (padicValInt p m : ℤ) := by linarith
    exact_mod_cast hZ
  -- Bound `localOrder v (xg ^ q - 1)` by Liouville's evaluation inequality.
  let β : Fin n → K := fun j ↦ if 0 ≤ g.val j then α j else (α j)⁻¹
  let L : Fin n → ℕ := fun j ↦ q * (g.val j).natAbs
  let μ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm L
  let P : MvPolynomial (Fin n) ℤ := MvPolynomial.monomial μ 1 - 1
  have haeval : MvPolynomial.aeval β P = xg ^ q - 1 := by
    simp only [P, map_sub, map_one, MvPolynomial.aeval_monomial, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    congr 1
    simp only [xg, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hμj : μ j = q * (g.val j).natAbs := rfl
    rw [hμj, mul_comm, pow_mul]
    congr 1
    dsimp only [β]
    split_ifs with hgj
    · rw [← zpow_natCast, Int.natAbs_of_nonneg hgj]
    · push Not at hgj
      rw [inv_pow, ← zpow_natCast, ← zpow_neg, Int.ofNat_natAbs_of_nonpos hgj.le, neg_neg]
  have hdeg : ∀ j, P.degreeOf j ≤ L j := fun j ↦ by
    refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.degreeOf_monomial_eq _ _ one_ne_zero]; exact le_rfl
    · simp
  have hliouv := localOrder_aeval_mul_le v hp hv hdeg β
  rw [haeval] at hliouv
  have hL1 : ∑ s ∈ P.support, |(P.coeff s : ℝ)| ≤ 2 := by
    have hsub : P.support ⊆ {μ, 0} := by
      intro s hs
      rw [MvPolynomial.mem_support_iff] at hs
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      apply hs
      simp [P, MvPolynomial.coeff_monomial, MvPolynomial.coeff_one, hnot.1, hnot.2]
    have hcoeff : ∀ s, |(P.coeff s : ℝ)| ≤
        (if s = μ then (1 : ℝ) else 0) + (if s = 0 then (1 : ℝ) else 0) := fun s ↦ by
      have hpc : (P.coeff s : ℝ) = (if s = μ then (1 : ℝ) else 0) -
          (if s = 0 then (1 : ℝ) else 0) := by
        simp [P, MvPolynomial.coeff_monomial, MvPolynomial.coeff_one]
      rw [hpc]
      calc |(if s = μ then (1 : ℝ) else 0) - (if s = 0 then (1 : ℝ) else 0)|
          ≤ |(if s = μ then (1 : ℝ) else 0)| + |(if s = 0 then (1 : ℝ) else 0)| := abs_sub _ _
        _ = (if s = μ then (1 : ℝ) else 0) + (if s = 0 then (1 : ℝ) else 0) := by
            rw [abs_of_nonneg (by split_ifs <;> norm_num),
              abs_of_nonneg (by split_ifs <;> norm_num)]
    calc ∑ s ∈ P.support, |(P.coeff s : ℝ)|
        ≤ ∑ s ∈ ({μ, 0} : Finset (Fin n →₀ ℕ)), |(P.coeff s : ℝ)| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
      _ ≤ ∑ s ∈ ({μ, 0} : Finset (Fin n →₀ ℕ)),
            ((if s = μ then (1 : ℝ) else 0) + (if s = 0 then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun s _ ↦ hcoeff s
      _ = (∑ s ∈ ({μ, 0} : Finset (Fin n →₀ ℕ)), if s = μ then (1 : ℝ) else 0) +
            (∑ s ∈ ({μ, 0} : Finset (Fin n →₀ ℕ)), if s = 0 then (1 : ℝ) else 0) :=
          Finset.sum_add_distrib
      _ = 1 + 1 := by simp
      _ = 2 := by norm_num
  have hL1_pos : 0 < ∑ s ∈ P.support, |(P.coeff s : ℝ)| := by
    have hP0 : P ≠ 0 := by
      intro h0
      rw [h0, map_zero] at haeval
      apply hugq_ne
      have h1 : xg ^ q = 1 := sub_eq_zero.mp haeval.symm
      simpa [ug, map_pow] using congrArg (algebraMap K (v.adicCompletion K)) h1
    obtain ⟨s₀, hs₀⟩ := MvPolynomial.support_nonempty.mpr hP0
    have hs0_pos : 0 < |(P.coeff s₀ : ℝ)| :=
      abs_pos.mpr (Int.cast_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hs₀))
    exact lt_of_lt_of_le hs0_pos
      (Finset.single_le_sum (f := fun s ↦ |(P.coeff s : ℝ)|) (fun _ _ ↦ abs_nonneg _) hs₀)
  have hsum_h : ∑ j, (L j : ℝ) * NumberField.absLogHeight₁ (β j) ≤
      (q : ℝ) * Real.sqrt (n : ℝ) * latCovolume h Λ₀ := by
    have hcs : ∑ j : Fin n, |weightedEmbed h g.val j| ≤
        Real.sqrt (n : ℝ) * ‖weightedEmbed h g.val‖ := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun _ ↦ (1 : ℝ)) (fun j ↦ |weightedEmbed h g.val j|)
      have hnorm_sq : ∑ j : Fin n, |weightedEmbed h g.val j| ^ 2 = ‖weightedEmbed h g.val‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs]
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hnorm_sq] at h1
      have hsq := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
        Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg _)] at hsq
      exact hsq
    calc ∑ j, (L j : ℝ) * NumberField.absLogHeight₁ (β j)
        = ∑ j, (q : ℝ) * |(g.val j : ℝ)| * NumberField.absLogHeight₁ (α j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hβ : NumberField.absLogHeight₁ (β j) = NumberField.absLogHeight₁ (α j) := by
              dsimp only [β]; split_ifs <;> simp [NumberField.absLogHeight₁_inv]
            have habs : ((g.val j).natAbs : ℝ) = |(g.val j : ℝ)| := by
              rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
            rw [hβ]
            simp only [L, Nat.cast_mul, habs]
      _ ≤ ∑ j, (q : ℝ) * |(g.val j : ℝ)| * h j :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hH j) (by positivity)
      _ = (q : ℝ) * ∑ j, |weightedEmbed h g.val j| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [weightedEmbed_apply, abs_mul, abs_of_pos (hh j)]
            ring
      _ ≤ (q : ℝ) * (Real.sqrt (n : ℝ) * ‖weightedEmbed h g.val‖) :=
            mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg q)
      _ = (q : ℝ) * Real.sqrt (n : ℝ) * latCovolume h Λ₀ := by rw [hcov_eq]; ring
  have hord_xg : (localOrder v (xg ^ q - 1) : ℝ) ≤
      ((Module.finrank ℚ K : ℝ) / ((f : ℝ) * Real.log (p : ℝ))) *
        (Real.log 2 + (q : ℝ) * Real.sqrt (n : ℝ) * latCovolume h Λ₀) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hflog_pos]
    refine hliouv.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact add_le_add (Real.log_le_log hL1_pos hL1) hsum_h
  calc (localOrder v (xb - 1) : ℝ)
      ≤ (localOrder v (xg ^ q - 1) : ℝ) + (e : ℝ) * (padicValInt p m : ℝ) := hord_le
    _ ≤ ((Module.finrank ℚ K : ℝ) / ((f : ℝ) * Real.log (p : ℝ))) *
          (Real.log 2 + (q : ℝ) * Real.sqrt (n : ℝ) * latCovolume h Λ₀) +
        (e : ℝ) * (Real.log (B : ℝ) / Real.log (p : ℝ)) :=
        add_le_add hord_xg (mul_le_mul_of_nonneg_left hpv_le (Nat.cast_nonneg e))

end RankOneBound

section ModPUnimodular

/-- Extraction of mod-`p` unimodular coordinates `I = insert i₀ J` on a `p`-saturated lattice `Λ₀`
containing a nonzero vector `b`. -/
theorem exists_mod_p_unimodular_coords {n : ℕ} {p : ℕ} (hp : p.Prime)
    {Λ₀ : Submodule ℤ (Fin n → ℤ)} (hpsat : ∀ x : Fin n → ℤ, (p : ℤ) • x ∈ Λ₀ → x ∈ Λ₀)
    {b : Fin n → ℤ} (hbΛ₀ : b ∈ Λ₀) (hb0 : b ≠ 0) :
    let r := Module.finrank ℤ Λ₀
    ∃ (v₀ : ℕ) (c : Fin n → ℤ) (i₀ : Fin n) (J : Finset (Fin n))
      (e₀ : Basis (Fin r) ℤ Λ₀) (eqI : Fin r ≃ (insert i₀ J : Finset (Fin n))),
      c ∈ Λ₀ ∧ b = ((p : ℤ) ^ v₀) • c ∧
      (∀ j, (c j).natAbs ≤ (b j).natAbs) ∧
      p ^ v₀ ≤ max (Finset.univ.sup fun j ↦ (b j).natAbs) 3 ∧
      ¬ ((p : ℤ) ∣ c i₀) ∧ i₀ ∉ J ∧ J.card + 1 = r ∧
      ¬ ((p : ℤ) ∣ (Matrix.of fun a k : Fin r ↦ (e₀ k).val (eqI a).val).det) := by
  let _ : Fact p.Prime := ⟨hp⟩
  set r := Module.finrank ℤ Λ₀
  -- Step 1: divide `b` by the minimal `p`-adic valuation `v₀` of its nonzero coordinates.
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ b j ≠ 0
  have hSne : S.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    apply hb0; ext j
    by_contra hbj
    have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbj⟩
    rw [hE] at this; exact Finset.notMem_empty j this
  obtain ⟨i₀, hi₀S, hi₀min⟩ := S.exists_min_image (fun j ↦ multiplicity p (b j).natAbs) hSne
  set v₀ : ℕ := multiplicity p (b i₀).natAbs
  have hbi₀0 : b i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
  have hdvd_all : ∀ j : Fin n, (p : ℤ) ^ v₀ ∣ b j := fun j ↦ by
    by_cases hbj : b j = 0
    · rw [hbj]; exact dvd_zero _
    · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbj⟩
      have hle : v₀ ≤ multiplicity p (b j).natAbs := hi₀min j hjS
      rw [← Nat.cast_pow, Int.natCast_dvd]
      exact (multiplicity_dvd_iff_le (p := p) (Int.natAbs_ne_zero.mpr hbj)).mpr hle
  choose c hc_eq using hdvd_all
  have hb_eq : b = ((p : ℤ) ^ v₀) • c := by
    ext j; simp [Pi.smul_apply, hc_eq j]
  have hcΛ₀ : c ∈ Λ₀ := by
    have hpow_sat : ∀ k : ℕ, ∀ x : Fin n → ℤ, ((p : ℤ) ^ k) • x ∈ Λ₀ → x ∈ Λ₀ := by
      intro k
      induction k with
      | zero => intro x hx; simpa using hx
      | succ k ih =>
        intro x hx
        apply hpsat
        apply ih
        rwa [smul_smul, ← pow_succ]
    exact hpow_sat v₀ c (hb_eq ▸ hbΛ₀)
  have hci₀_ndvd : ¬ ((p : ℤ) ∣ c i₀) := by
    intro ⟨w, hw⟩
    have hdvd1 : (p : ℤ) ^ (v₀ + 1) ∣ b i₀ := ⟨w, by rw [hc_eq i₀, hw, pow_succ]; ring⟩
    rw [← Nat.cast_pow, Int.natCast_dvd] at hdvd1
    have hle := (multiplicity_dvd_iff_le (p := p) (Int.natAbs_ne_zero.mpr hbi₀0)).mp hdvd1
    omega
  have hc_le : ∀ j, (c j).natAbs ≤ (b j).natAbs := fun j ↦ by
    have h1 : (b j).natAbs = p ^ v₀ * (c j).natAbs := by
      rw [hc_eq j, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    rw [h1]
    exact Nat.le_mul_of_pos_left _ (pow_pos hp.pos v₀)
  have hpv₀_le : p ^ v₀ ≤ max (Finset.univ.sup fun j ↦ (b j).natAbs) 3 := by
    have hdvd0 : p ^ v₀ ∣ (b i₀).natAbs :=
      (multiplicity_dvd_iff_le (p := p) (Int.natAbs_ne_zero.mpr hbi₀0)).mpr le_rfl
    have h1 : p ^ v₀ ≤ (b i₀).natAbs :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hbi₀0)) hdvd0
    exact (h1.trans (Finset.le_sup (f := fun j ↦ (b j).natAbs) (Finset.mem_univ i₀))).trans
      (le_max_left _ _)
  -- Step 2: fix a `ℤ`-basis `e₀` of `Λ₀`; show the columns of `e₀ mod p` span `Fin r → ZMod p`.
  let e₀ : Basis (Fin r) ℤ Λ₀ :=
    (Free.chooseBasis ℤ Λ₀).reindex
      (Fintype.equivFinOfCardEq (Module.finrank_eq_card_chooseBasisIndex ℤ Λ₀).symm)
  let col : Fin n → (Fin r → ZMod p) := fun j k ↦ ((e₀ k).val j : ZMod p)
  have hspan_top : Submodule.span (ZMod p) (Set.range col) = ⊤ := by
    by_contra hne
    set W := Submodule.span (ZMod p) (Set.range col)
    obtain ⟨V, hWV⟩ := Submodule.exists_isCompl W
    have hVne : V ≠ ⊥ := by
      intro hbot
      rw [hbot] at hWV
      exact hne (eq_top_iff.mpr (by simpa using hWV.codisjoint.top_le))
    obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVne
    let bV := Module.Basis.ofVectorSpace (ZMod p) V
    have hbV_ne : Nonempty (Module.Basis.ofVectorSpaceIndex (ZMod p) V) := by
      by_contra hE
      rw [not_nonempty_iff] at hE
      have : (⟨v, hvV⟩ : V) = 0 := by rw [← bV.sum_repr ⟨v, hvV⟩]; simp
      exact hv0 (congrArg Subtype.val this)
    let a₀ := Classical.choice hbV_ne
    let f : (Fin r → ZMod p) →ₗ[ZMod p] ZMod p :=
      (bV.coord a₀).comp (V.projectionOnto W hWV.symm)
    have hf_ne : f ≠ 0 := by
      intro hf0
      have h1 : f (bV a₀).val = 1 := by
        simp [f, Submodule.projectionOnto_apply_left hWV.symm (bV a₀)]
      rw [hf0, LinearMap.zero_apply] at h1
      exact zero_ne_one h1
    have hfW : ∀ w ∈ W, f w = 0 := fun w hw ↦ by
      simp [f, Submodule.projectionOnto_apply_right hWV.symm ⟨w, hw⟩]
    let d : Fin r → ZMod p := fun k ↦ f (Pi.single k 1)
    have hd_ne : ∃ k, d k ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hf_ne
      apply LinearMap.ext
      intro x
      have hx : x = ∑ k : Fin r, x k • Pi.single k (1 : ZMod p) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hx, map_sum, LinearMap.zero_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [map_smul]; change x k • d k = 0; rw [hall k, smul_zero]
    let dZ : Fin r → ℤ := fun k ↦ ((d k).val : ℤ)
    have hdZ_cast : ∀ k, (dZ k : ZMod p) = d k := fun k ↦ by simp [dZ]
    let w : Λ₀ := ∑ k : Fin r, dZ k • e₀ k
    have hw_dvd : ∀ j : Fin n, (p : ℤ) ∣ w.val j := fun j ↦ by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hfj : f (col j) = 0 := hfW (col j) (Submodule.subset_span ⟨j, rfl⟩)
      have hcol_eq : col j = ∑ k : Fin r, col j k • Pi.single k (1 : ZMod p) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have hsum : f (col j) = ∑ k : Fin r, col j k * d k := by
        conv_lhs => rw [hcol_eq]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
      have hwj : (w.val j : ZMod p) = ∑ k : Fin r, col j k * d k := by
        simp only [w, Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
          smul_eq_mul, Int.cast_sum, Int.cast_mul, hdZ_cast, col, mul_comm]
      rw [hwj, ← hsum, hfj]
    choose x hx_eq using hw_dvd
    have hw_eq : w.val = (p : ℤ) • x := by ext j; simp [Pi.smul_apply, hx_eq j]
    have hxΛ₀ : x ∈ Λ₀ := hpsat x (hw_eq ▸ w.property)
    have hcoeff_eq : ∀ k : Fin r, dZ k = (p : ℤ) * e₀.repr ⟨x, hxΛ₀⟩ k := by
      have hw_eq' : w = (p : ℤ) • (⟨x, hxΛ₀⟩ : Λ₀) := Subtype.ext hw_eq
      intro k
      have h1 := congrArg (fun z : Λ₀ ↦ e₀.repr z k) hw_eq'
      simp only [w, map_sum, map_zsmul, sum_apply, smul_apply,
        Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
      exact h1
    obtain ⟨k₀, hk₀⟩ := hd_ne
    apply hk₀
    rw [← hdZ_cast k₀, hcoeff_eq k₀, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  -- Step 3: `col i₀ ≠ 0`, extend `{i₀}` to a basis `I = insert i₀ J` of `Fin r → ZMod p`.
  have hcoli₀_ne : col i₀ ≠ 0 := by
    intro h0
    apply hci₀_ndvd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hc_repr := congrArg (fun z : Λ₀ ↦ (z.val i₀ : ZMod p)) (e₀.sum_repr ⟨c, hcΛ₀⟩).symm
    simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul] at hc_repr
    rw [hc_repr]
    exact Finset.sum_eq_zero fun k _ ↦ by
      have hk := congrFun h0 k
      simp only [col, Pi.zero_apply] at hk
      rw [hk, mul_zero]
  have hli_single : LinearIndepOn (ZMod p) col {i₀} := LinearIndepOn.singleton hcoli₀_ne
  obtain ⟨Iset, _, hi₀I, hIspan, hIli⟩ :=
    exists_linearIndepOn_extension hli_single (Set.subset_univ {i₀})
  classical
  let I : Finset (Fin n) := Iset.toFinset
  have hi₀I' : i₀ ∈ I := Set.mem_toFinset.mpr (hi₀I rfl)
  have hIli' : LinearIndependent (ZMod p) (fun t : I ↦ col t.val) := by
    have hcomp : (fun t : I ↦ col t.val) =
        (fun t : Iset ↦ col t.val) ∘ (fun t : I ↦ ⟨t.val, Set.mem_toFinset.mp t.property⟩) := rfl
    rw [hcomp]
    exact hIli.comp _ fun a b hab ↦ Subtype.ext (congrArg (fun z : Iset ↦ z.val) hab)
  have hIspan' : Submodule.span (ZMod p) (Set.range fun t : I ↦ col t.val) = ⊤ := by
    rw [← hspan_top]
    refine le_antisymm (Submodule.span_mono (Set.range_subset_iff.mpr fun t ↦ ⟨t.val, rfl⟩)) ?_
    refine Submodule.span_le.mpr ?_
    have hsub : Set.range col ⊆ Submodule.span (ZMod p) (col '' Iset) := by
      simpa using hIspan
    have himg : col '' Iset = Set.range (fun t : I ↦ col t.val) := by
      ext y; simp [I]
    rwa [himg] at hsub
  let BI : Basis I (ZMod p) (Fin r → ZMod p) := Basis.mk hIli' hIspan'.ge
  have hIcard : I.card = r := by
    have h1 := Module.finrank_eq_card_basis BI
    rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at h1
    exact h1.symm
  let J : Finset (Fin n) := I.erase i₀
  have hi₀J : i₀ ∉ J := Finset.notMem_erase i₀ I
  have hins : insert i₀ J = I := Finset.insert_erase hi₀I'
  have hJcard : J.card + 1 = r := by
    have h1 := Finset.card_insert_of_notMem hi₀J
    rw [hins, hIcard] at h1
    omega
  let eqI : Fin r ≃ (insert i₀ J : Finset (Fin n)) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hins, hIcard])).symm
  -- Step 4: show `det M ≢ 0 mod p` where `M a k = (e₀ k).1 (eqI a).1`.
  have hdet_ndvd : ¬ ((p : ℤ) ∣ (Matrix.of fun a k : Fin r ↦ (e₀ k).val (eqI a).val).det) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    let M : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun a k ↦ (e₀ k).val (eqI a).val
    let Mp : Matrix (Fin r) (Fin r) (ZMod p) := M.map (Int.castRingHom (ZMod p))
    have hdet_eq : (M.det : ZMod p) = Mp.det := by
      simpa [Mp] using (RingHom.map_det (Int.castRingHom (ZMod p)) M)
    rw [hdet_eq]
    intro hdet0
    have hdetT : Mpᵀ.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨v, hv0, hvM⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    have hli_eqI : LinearIndependent (ZMod p) (fun a : Fin r ↦ col (eqI a).val) := by
      let f : Fin r → I := fun a ↦ ⟨(eqI a).val, hins ▸ (eqI a).property⟩
      have hf_inj : Function.Injective f := fun a₁ a₂ h ↦
        eqI.injective (Subtype.ext (by simpa [f] using h))
      exact hIli'.comp f hf_inj
    have hsum0 : ∑ a : Fin r, v a • col (eqI a).val = 0 := by
      ext k
      have hk := congrFun hvM k
      simpa [Matrix.mulVec, dotProduct, Mp, M, col, Finset.sum_apply, mul_comm] using hk
    have hvall : ∀ a, v a = 0 := Fintype.linearIndependent_iff.mp hli_eqI v hsum0
    exact hv0 (funext hvall)
  exact ⟨v₀, c, i₀, J, e₀, eqI, hcΛ₀, hb_eq, hc_le, hpv₀_le, hci₀_ndvd, hi₀J, hJcard, hdet_ndvd⟩

end ModPUnimodular

section LinearFormDecomp

variable {K : Type*} [Field K] [NumberField K]

/-- The `p`-adic logarithm homomorphism `λ ↦ log_p(u(λ)^q)` on any sublattice
`Λ₀ ≤ yuArithLattice v α hα`, where `q = yuQ p e`. -/
noncomputable def padicLogLatticeHom {n : ℕ} (v : HeightOneSpectrum (𝓞 K))
    {p : ℕ} (hp : p.Prime) (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    {α : Fin n → K} (hα : ∀ j, α j ≠ 0) {Λ₀ : Submodule ℤ (Fin n → ℤ)}
    (hΛ₀ : Λ₀ ≤ yuArithLattice v α hα) :
    Λ₀ →ₗ[ℤ] v.adicCompletion K := by
  set e := v.asIdeal.ramificationIdx ℤ
  set q := yuQ p e
  have hmem_exp : ∀ x : Λ₀,
      InExpDisk v p ((algebraMap K (v.adicCompletion K) (∏ j, α j ^ x.val j)) ^ q - 1) :=
    fun x ↦ (yuQ_pow_props v hp hv hα (hΛ₀ x.property)).2
  exact
    { toFun := fun x ↦ padicLogOneAdd v
        ((algebraMap K (v.adicCompletion K) (∏ j, α j ^ x.val j)) ^ q - 1)
      map_add' := fun x y ↦ by
        set ux := (algebraMap K (v.adicCompletion K) (∏ j, α j ^ x.val j)) ^ q
        set uy := (algebraMap K (v.adicCompletion K) (∏ j, α j ^ y.val j)) ^ q
        have hmul : (algebraMap K (v.adicCompletion K) (∏ j, α j ^ (x + y).val j)) ^ q =
            ux * uy := by
          have hp1 : (∏ j, α j ^ (x + y).val j) = (∏ j, α j ^ x.val j) * (∏ j, α j ^ y.val j) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun j _ ↦ by
              simp only [Submodule.coe_add, Pi.add_apply, zpow_add₀ (hα j)]
          rw [hp1, map_mul, mul_pow]
        have hident : ux * uy - 1 = (ux - 1) + (uy - 1) + (ux - 1) * (uy - 1) := by ring
        rw [hmul, hident]
        exact padicLogOneAdd_mul v hp hv (hmem_exp x) (hmem_exp y)
      map_smul' := fun c x ↦ by
        set ux := (algebraMap K (v.adicCompletion K) (∏ j, α j ^ x.val j)) ^ q
        have hzpow : (algebraMap K (v.adicCompletion K) (∏ j, α j ^ (c • x).val j)) ^ q =
            (1 + (ux - 1)) ^ c := by
          have hp1 : (∏ j, α j ^ (c • x).val j) = (∏ j, α j ^ x.val j) ^ c := by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
            exact prod_zpow_mul Finset.univ α c x.val
          rw [hp1, map_zpow₀, add_sub_cancel, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
            zpow_natCast]
        rw [hzpow, RingHom.id_apply, padicLogOneAdd_zpow v hp hv (hmem_exp x) c, zsmul_eq_mul] }

@[simp]
theorem padicLogLatticeHom_apply {n : ℕ} (v : HeightOneSpectrum (𝓞 K))
    {p : ℕ} (hp : p.Prime) (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    {α : Fin n → K} (hα : ∀ j, α j ≠ 0) {Λ₀ : Submodule ℤ (Fin n → ℤ)}
    (hΛ₀ : Λ₀ ≤ yuArithLattice v α hα) (x : Λ₀) :
    padicLogLatticeHom v hp hv hα hΛ₀ x =
      padicLogOneAdd v ((algebraMap K (v.adicCompletion K) (∏ j, α j ^ x.val j)) ^
        yuQ p (v.asIdeal.ramificationIdx ℤ) - 1) := by rfl

theorem orderGe_padicLogLatticeHom {n : ℕ} (v : HeightOneSpectrum (𝓞 K))
    {p : ℕ} (hp : p.Prime) (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    {α : Fin n → K} (hα : ∀ j, α j ≠ 0) {Λ₀ : Submodule ℤ (Fin n → ℤ)}
    (hΛ₀ : Λ₀ ≤ yuArithLattice v α hα) (x : Λ₀) :
    OrderGe v (padicLogLatticeHom v hp hv hα hΛ₀ x)
      (yuR p (v.asIdeal.ramificationIdx ℤ) : ℝ) := by
  set e := v.asIdeal.ramificationIdx ℤ
  set q := yuQ p e
  set u : v.adicCompletion K := algebraMap K (v.adicCompletion K) (∏ j, α j ^ x.val j)
  rw [padicLogLatticeHom_apply]
  rcases eq_or_ne (u ^ q - 1) 0 with h0 | hne
  · rw [show (algebraMap K (v.adicCompletion K) (∏ j, α j ^ x.val j)) ^ q - 1 = 0 from h0,
      padicLogOneAdd_zero]
    exact orderGe_zero v _
  · have hprops := yuQ_pow_props v hp hv hα (hΛ₀ x.property)
    have hord : (yuR p e : ℤ) ≤ compOrder v (u ^ q - 1) :=
      ((valued_le_exp_neg_iff v _ _).mp hprops.1).resolve_left hne
    have hlog := padicLogOneAdd_compOrder v hp hv hprops.2 hne
    have hval : Valued.v (padicLogOneAdd v (u ^ q - 1)) ≤ WithZero.exp (-(yuR p e : ℤ)) := by
      rw [valued_le_exp_neg_iff]
      exact Or.inr (by rw [hlog.2]; exact hord)
    exact OrderGe.of_int hval

/-- Exact `p`-adic linear form decomposition on a `p`-saturated sublattice `Λ₀ ≤ yuArithLattice`:
`L_p(λ) = ∑_{a ∈ J} (c_{i₀} λ_a - c_a λ_{i₀}) η_a + λ_{i₀} ε`, with `OrderGe v (η a) (yuR p e)`
and `compOrder v ε = ord_v(Ξ) + e * yuStepIdx p e - e * v₀`. -/
theorem exists_linear_form_decomp {n : ℕ} (v : HeightOneSpectrum (𝓞 K))
    {p : ℕ} (hp : p.Prime) (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    {α : Fin n → K} (hα : ∀ j, α j ≠ 0)
    {Λ₀ : Submodule ℤ (Fin n → ℤ)} (hΛ₀ : Λ₀ ≤ yuArithLattice v α hα)
    (hpsat : ∀ x : Fin n → ℤ, (p : ℤ) • x ∈ Λ₀ → x ∈ Λ₀)
    {b : Fin n → ℤ} (hbΛ₀ : b ∈ Λ₀) (hb0 : b ≠ 0)
    (hΞ : (∏ j, α j ^ b j) - 1 ≠ 0)
    (hlt : (v.asIdeal.ramificationIdx ℤ : ℤ) <
      ((p : ℤ) - 1) * localOrder v ((∏ j, α j ^ b j) - 1)) :
    let e := v.asIdeal.ramificationIdx ℤ
    ∃ (v₀ : ℕ) (c : Fin n → ℤ) (i₀ : Fin n) (J : Finset (Fin n))
      (η : J → v.adicCompletion K) (ε : v.adicCompletion K),
      c ∈ Λ₀ ∧ b = ((p : ℤ) ^ v₀) • c ∧
      (∀ j, (c j).natAbs ≤ (b j).natAbs) ∧
      p ^ v₀ ≤ max (Finset.univ.sup fun j ↦ (b j).natAbs) 3 ∧
      ¬ ((p : ℤ) ∣ c i₀) ∧ i₀ ∉ J ∧ J.card + 1 = Module.finrank ℤ Λ₀ ∧
      (∀ a : J, OrderGe v (η a) (yuR p e : ℝ)) ∧
      ε ≠ 0 ∧
      compOrder v ε =
        localOrder v ((∏ j, α j ^ b j) - 1) + (e : ℤ) * (yuStepIdx p e : ℤ) -
          (e : ℤ) * (v₀ : ℤ) ∧
      (∀ x : Λ₀, padicLogLatticeHom v hp hv hα hΛ₀ x =
        (∑ a : J, ((c i₀ * x.val a.val - c a.val * x.val i₀ : ℤ) : v.adicCompletion K) * η a) +
          (x.val i₀ : v.adicCompletion K) * ε) ∧
      (∀ x ∈ Λ₀, (∀ a : J, c i₀ * x a.val - c a.val * x i₀ = 0) ↔ c i₀ • x = x i₀ • c) := by
  let _ : Fact p.Prime := ⟨hp⟩
  set e := v.asIdeal.ramificationIdx ℤ
  set q := yuQ p e
  set r := Module.finrank ℤ Λ₀
  set Lp := padicLogLatticeHom v hp hv hα hΛ₀
  obtain ⟨v₀, c, i₀, J, e₀, eqI, hcΛ₀, hb_eq, hc_le, hpv₀_le, hci₀_ndvd, hi₀J, hJcard, hdet_ndvd⟩ :=
    exists_mod_p_unimodular_coords hp hpsat hbΛ₀ hb0
  let M : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun a k ↦ (e₀ k).val (eqI a).val
  set Δ : ℤ := M.det
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hdet_ndvd (by simp [Δ, M, h0])
  have hci₀_ne : c i₀ ≠ 0 := fun h0 ↦ hci₀_ndvd (by simp [h0])
  have hprod_ndvd : ¬ ((p : ℤ) ∣ c i₀ * Δ) := by
    intro hdvd
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpZ.dvd_or_dvd hdvd with h1 | h2
    · exact hci₀_ndvd h1
    · exact hdet_ndvd h2
  -- Define `μ t` for `t ∈ insert i₀ J` via `M.adjugate`.
  let μ : ↥(insert i₀ J) → v.adicCompletion K := fun t ↦
    ∑ k : Fin r, (M.adjugate k (eqI.symm t) : v.adicCompletion K) * Lp (e₀ k)
  have hμ_ord : ∀ t : ↥(insert i₀ J), OrderGe v (μ t) (yuR p e : ℝ) := fun t ↦
    OrderGe.sum Finset.univ _ _ fun k _ ↦ by
      simpa only [zero_add] using (orderGe_intCast v (M.adjugate k (eqI.symm t))).mul
        (orderGe_padicLogLatticeHom v hp hv hα hΛ₀ (e₀ k))
  -- Fundamental identity `(Δ : K_v) * Lp x = ∑ t, (x.1 t.1 : K_v) * μ t`.
  have hΔ_mul : ∀ x : Λ₀, (Δ : v.adicCompletion K) * Lp x =
      ∑ t : ↥(insert i₀ J), (x.val t.val : v.adicCompletion K) * μ t := by
    intro x
    let coords : Fin r → ℤ := fun k ↦ e₀.repr x k
    have hMx : ∀ a : Fin r, (M *ᵥ coords) a = x.val (eqI a).val := fun a ↦ by
      have hx := congrArg (fun z : Λ₀ ↦ z.val (eqI a).val) (e₀.sum_repr x).symm
      simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
        smul_eq_mul] at hx
      rw [hx]
      change ∑ k : Fin r, (e₀ k).val (eqI a).val * e₀.repr x k = _
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have hΔcoord : ∀ k : Fin r, Δ * coords k = ∑ a : Fin r, M.adjugate k a * x.val (eqI a).val := by
      intro k
      have h1 := congrFun (congrArg (· *ᵥ coords) (Matrix.adjugate_mul M)) k
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
        ← Matrix.mulVec_mulVec] at h1
      rw [← h1]
      change ∑ a : Fin r, M.adjugate k a * (M *ᵥ coords) a = _
      exact Finset.sum_congr rfl fun a _ ↦ congrArg (M.adjugate k a * ·) (hMx a)
    have hLpx : Lp x = ∑ k : Fin r, (coords k : v.adicCompletion K) * Lp (e₀ k) := by
      simpa only [map_sum, map_zsmul, zsmul_eq_mul, coords] using congrArg Lp (e₀.sum_repr x).symm
    calc (Δ : v.adicCompletion K) * Lp x
        = ∑ k : Fin r, ((Δ * coords k : ℤ) : v.adicCompletion K) * Lp (e₀ k) := by
            rw [hLpx, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [Int.cast_mul, mul_assoc]
      _ = ∑ k : Fin r, (∑ a : Fin r,
            ((M.adjugate k a : v.adicCompletion K) * (x.val (eqI a).val : v.adicCompletion K))) *
            Lp (e₀ k) :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [hΔcoord k, Int.cast_sum]; congr 1
              exact Finset.sum_congr rfl fun a _ ↦ by rw [Int.cast_mul]
      _ = ∑ a : Fin r, (x.val (eqI a).val : v.adicCompletion K) *
            (∑ k : Fin r, (M.adjugate k a : v.adicCompletion K) * Lp (e₀ k)) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ t : ↥(insert i₀ J), (x.val t.val : v.adicCompletion K) * μ t :=
            Fintype.sum_equiv eqI _ _ fun a ↦ by simp [μ]
  -- Split `∑ t : ↥(insert i₀ J)` into `i₀` and `a : J`.
  have hsplit_sum : ∀ f : ↥(insert i₀ J) → v.adicCompletion K,
      ∑ t : ↥(insert i₀ J), f t =
        f ⟨i₀, Finset.mem_insert_self i₀ J⟩ +
          ∑ a : J, f ⟨a.val, Finset.mem_insert_of_mem a.property⟩ := by
    intro f
    let g : Fin n → v.adicCompletion K := fun j ↦ if hj : j ∈ insert i₀ J then f ⟨j, hj⟩ else 0
    have h1 : ∑ t : ↥(insert i₀ J), f t = ∑ j ∈ insert i₀ J, g j := by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach (insert i₀ J) g]
      exact Finset.sum_congr rfl fun t _ ↦ by
        dsimp only [g]; split_ifs <;> [rfl; exact absurd t.property ‹_›]
    have h2 : ∑ a : J, f ⟨a.val, Finset.mem_insert_of_mem a.property⟩ = ∑ j ∈ J, g j := by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach J g]
      exact Finset.sum_congr rfl fun a _ ↦ by
        dsimp only [g]; split_ifs <;> [rfl; exact absurd (Finset.mem_insert_of_mem a.property) ‹_›]
    rw [h1, h2, Finset.sum_insert hi₀J]; simp [g]
  -- Define `η` and `ε`.
  let η : J → v.adicCompletion K := fun a ↦
    μ ⟨a.val, Finset.mem_insert_of_mem a.property⟩ / ((c i₀ * Δ : ℤ) : v.adicCompletion K)
  let ε : v.adicCompletion K := Lp ⟨c, hcΛ₀⟩ / (c i₀ : v.adicCompletion K)
  have hunit_ord : ∀ m : ℤ, ¬ ((p : ℤ) ∣ m) →
      (m : v.adicCompletion K) ≠ 0 ∧ compOrder v (m : v.adicCompletion K) = 0 := by
    intro m hm
    have hm0 : m ≠ 0 := fun h0 ↦ hm (by simp [h0])
    have hmK : (m : v.adicCompletion K) = algebraMap K (v.adicCompletion K) (m : K) := by simp
    refine ⟨Int.cast_ne_zero.mpr hm0, ?_⟩
    have hv1' : Valued.v (algebraMap K (v.adicCompletion K) (m : K)) = 1 := by
      rw [valued_algebraMap_eq, valuation_intCast_eq_one_of_not_dvd v hv hm]
    have hexp := valued_eq_exp_neg_compOrder v
      (show algebraMap K (v.adicCompletion K) (m : K) ≠ 0 by
        rw [← hmK]; exact Int.cast_ne_zero.mpr hm0)
    rw [hv1', ← WithZero.exp_zero] at hexp
    have := WithZero.exp_injective hexp
    rw [hmK]; omega
  have hη_ord : ∀ a : J, OrderGe v (η a) (yuR p e : ℝ) := fun a ↦ by
    have hu := hunit_ord (c i₀ * Δ) hprod_ndvd
    have hord0 : (compOrder v ((c i₀ * Δ : ℤ) : v.adicCompletion K) : ℝ) ≤ 0 := by
      rw [hu.2]; norm_num
    simpa only [sub_zero] using orderGe_div
        (hμ_ord ⟨a.val, Finset.mem_insert_of_mem a.property⟩) hu.1 hord0
  -- Compute `compOrder v ε` via `b = p^{v₀} • c`.
  have hε_prop : ε ≠ 0 ∧ compOrder v ε =
      localOrder v ((∏ j, α j ^ b j) - 1) + (e : ℤ) * (yuStepIdx p e : ℤ) -
        (e : ℤ) * (v₀ : ℤ) := by
    set ub : v.adicCompletion K := algebraMap K (v.adicCompletion K) (∏ j, α j ^ b j)
    set uc : v.adicCompletion K := algebraMap K (v.adicCompletion K) (∏ j, α j ^ c j)
    have hub1 : ub ≠ 1 := fun h1 ↦ hΞ (sub_eq_zero.mpr
      ((algebraMap K (v.adicCompletion K)).injective (by simpa [ub] using h1)))
    have hub_lt : (e : ℤ) < ((p : ℤ) - 1) * compOrder v (ub - 1) := by
      have : ub - 1 = algebraMap K (v.adicCompletion K) ((∏ j, α j ^ b j) - 1) := by simp [ub]
      rwa [this, compOrder_algebraMap]
    have hubq := compOrder_zpow_sub_one_eq v hp hv hub1 hub_lt
      (Nat.cast_ne_zero.mpr (yuQ_pos (e := e) hp).ne')
    have hbc : ub ^ q = (uc ^ q) ^ ((p : ℤ) ^ v₀) := by
      have h1 : (∏ j, α j ^ b j) = (∏ j, α j ^ c j) ^ ((p : ℤ) ^ v₀) := by
        simp only [hb_eq, Pi.smul_apply, smul_eq_mul]
        exact prod_zpow_mul Finset.univ α ((p : ℤ) ^ v₀) c
      have h2 : ub = uc ^ ((p : ℤ) ^ v₀) := by
        change algebraMap K (v.adicCompletion K) (∏ j, α j ^ b j) =
          algebraMap K (v.adicCompletion K) (∏ j, α j ^ c j) ^ ((p : ℤ) ^ v₀)
        rw [h1, map_zpow₀]
      rw [h2, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    have hubq_ne : ub ^ q ≠ 1 := by simpa [zpow_natCast] using hubq.1
    have hucq_ne : uc ^ q ≠ 1 := fun h1 ↦ hubq_ne (by rw [hbc, h1, one_zpow])
    have hucq_in : InExpDisk v p (uc ^ q - 1) := (yuQ_pow_props v hp hv hα (hΛ₀ hcΛ₀)).2
    have hucq_lt : (e : ℤ) < ((p : ℤ) - 1) * compOrder v (uc ^ q - 1) :=
      ((inExpDisk_iff v p _).mp hucq_in).resolve_left (sub_ne_zero.mpr hucq_ne)
    have hLpc := padicLogOneAdd_compOrder v hp hv hucq_in (sub_ne_zero.mpr hucq_ne)
    have hrel := (compOrder_zpow_sub_one_eq v hp hv hucq_ne hucq_lt
      (pow_ne_zero v₀ (Nat.cast_ne_zero.mpr hp.ne_zero))).2
    rw [← hbc] at hrel
    have hpv_q : padicValInt p (q : ℤ) = yuStepIdx p e := by
      rw [padicValInt.of_nat, show q = yuQ p e from rfl, yuQ_eq_pow]
      exact multiplicity_pow_self_of_prime hp.prime _
    have hpv_v0 : padicValInt p ((p : ℤ) ^ v₀) = v₀ := by
      rw [← Nat.cast_pow, padicValInt.of_nat]
      exact multiplicity_pow_self_of_prime hp.prime _
    have hubq_ord : compOrder v (ub ^ q - 1) =
        localOrder v ((∏ j, α j ^ b j) - 1) + (e : ℤ) * (yuStepIdx p e : ℤ) := by
      have h1 := hubq.2; rw [zpow_natCast, hpv_q] at h1
      have hsub : ub - 1 = algebraMap K (v.adicCompletion K) ((∏ j, α j ^ b j) - 1) := by simp [ub]
      rwa [hsub, compOrder_algebraMap] at h1
    rw [hubq_ord, hpv_v0] at hrel
    have hci₀_unit := hunit_ord (c i₀) hci₀_ndvd
    have hLpc_ne : Lp ⟨c, hcΛ₀⟩ ≠ 0 := hLpc.1
    refine ⟨div_ne_zero hLpc_ne hci₀_unit.1, ?_⟩
    rw [compOrder_div v hLpc_ne hci₀_unit.1, hci₀_unit.2, sub_zero,
      show compOrder v (Lp ⟨c, hcΛ₀⟩) = compOrder v (uc ^ q - 1) from hLpc.2]
    linarith
  -- Verify the linear form decomposition identity.
  have hdecomp : ∀ x : Λ₀, Lp x =
      (∑ a : J, ((c i₀ * x.val a.val - c a.val * x.val i₀ : ℤ) : v.adicCompletion K) * η a) +
        (x.val i₀ : v.adicCompletion K) * ε := by
    intro x
    have hx_eq := hΔ_mul x
    have hc_eq' := hΔ_mul ⟨c, hcΛ₀⟩
    rw [hsplit_sum] at hx_eq hc_eq'
    have hci₀_ne' : (c i₀ : v.adicCompletion K) ≠ 0 := Int.cast_ne_zero.mpr hci₀_ne
    have hprod_ne' : ((c i₀ * Δ : ℤ) : v.adicCompletion K) ≠ 0 :=
      Int.cast_ne_zero.mpr (mul_ne_zero hci₀_ne hΔ_ne)
    have hcomb : ((c i₀ * Δ : ℤ) : v.adicCompletion K) * Lp x -
        (x.val i₀ : v.adicCompletion K) * (Δ : v.adicCompletion K) * Lp ⟨c, hcΛ₀⟩ =
        ∑ a : J, ((c i₀ * x.val a.val - c a.val * x.val i₀ : ℤ) : v.adicCompletion K) *
          μ ⟨a.val, Finset.mem_insert_of_mem a.property⟩ := by
      rw [show ((c i₀ * Δ : ℤ) : v.adicCompletion K) * Lp x =
          (c i₀ : v.adicCompletion K) * ((Δ : v.adicCompletion K) * Lp x) by
            rw [Int.cast_mul, mul_assoc],
        show (x.val i₀ : v.adicCompletion K) * (Δ : v.adicCompletion K) * Lp ⟨c, hcΛ₀⟩ =
          (x.val i₀ : v.adicCompletion K) * ((Δ : v.adicCompletion K) * Lp ⟨c, hcΛ₀⟩) by ring,
        hx_eq, hc_eq', mul_add, mul_add]
      have hlead : (c i₀ : v.adicCompletion K) * ((x.val i₀ : v.adicCompletion K) *
            μ ⟨i₀, Finset.mem_insert_self i₀ J⟩) =
          (x.val i₀ : v.adicCompletion K) * ((c i₀ : v.adicCompletion K) *
            μ ⟨i₀, Finset.mem_insert_self i₀ J⟩) := by ring
      rw [hlead, add_sub_add_left_eq_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [Int.cast_sub, Int.cast_mul, Int.cast_mul]; ring
    refine mul_left_cancel₀ hprod_ne' ?_
    rw [mul_add, Finset.mul_sum]
    have hsum_eq : ∑ a : J, ((c i₀ * Δ : ℤ) : v.adicCompletion K) *
        (((c i₀ * x.val a.val - c a.val * x.val i₀ : ℤ) : v.adicCompletion K) * η a) =
        ∑ a : J, ((c i₀ * x.val a.val - c a.val * x.val i₀ : ℤ) : v.adicCompletion K) *
          μ ⟨a.val, Finset.mem_insert_of_mem a.property⟩ :=
      Finset.sum_congr rfl fun a _ ↦ by dsimp only [η]; field_simp [hprod_ne']
    have hterm2 : ((c i₀ * Δ : ℤ) : v.adicCompletion K) * ((x.val i₀ : v.adicCompletion K) * ε) =
        (x.val i₀ : v.adicCompletion K) * (Δ : v.adicCompletion K) * Lp ⟨c, hcΛ₀⟩ := by
      dsimp only [ε]; rw [Int.cast_mul]; field_simp [hci₀_ne']
    rw [hsum_eq, hterm2, ← hcomb]; ring
  -- Kernel characterization of `δ_a` on `Λ₀`.
  have hker_delta : ∀ x ∈ Λ₀,
      (∀ a : J, c i₀ * x a.val - c a.val * x i₀ = 0) ↔ c i₀ • x = x i₀ • c := by
    intro x hxΛ₀
    constructor
    · intro hδ0
      let w : Λ₀ := c i₀ • ⟨x, hxΛ₀⟩ - x i₀ • ⟨c, hcΛ₀⟩
      have hwI : ∀ a : Fin r, w.val (eqI a).val = 0 := fun a ↦ by
        rcases Finset.mem_insert.mp (eqI a).property with hi | hJ
        · rw [hi]; simp [w, mul_comm]
        · have h := hδ0 ⟨(eqI a).val, hJ⟩
          simpa [w, mul_comm] using h
      let y : Fin r → ℤ := fun k ↦ e₀.repr w k
      have hMy : M *ᵥ y = 0 := by
        ext a
        have hw := congrArg (fun z : Λ₀ ↦ z.val (eqI a).val) (e₀.sum_repr w).symm
        simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
          smul_eq_mul] at hw
        rw [Pi.zero_apply, ← hwI a, hw]
        change ∑ k : Fin r, (e₀ k).val (eqI a).val * e₀.repr w k = _
        exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      have hy0 : y = 0 := by
        have h1 := congrArg (M.adjugate *ᵥ ·) hMy
        rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
          Matrix.one_mulVec] at h1
        ext k
        have hk := congrFun h1 k
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
        exact (mul_eq_zero.mp hk).resolve_left hΔ_ne
      have hw0 : w = 0 := by
        rw [← e₀.sum_repr w]
        exact Finset.sum_eq_zero fun k _ ↦ by
          change y k • e₀ k = 0; rw [hy0]; simp
      exact sub_eq_zero.mp (congrArg Subtype.val hw0)
    · intro hcol a
      have ha := congrFun hcol a.val
      simp only [Pi.smul_apply, smul_eq_mul] at ha
      linarith
  exact ⟨v₀, c, i₀, J, η, ε, hcΛ₀, hb_eq, hc_le, hpv₀_le, hci₀_ndvd, hi₀J, hJcard, hη_ord,
    hε_prop.1, hε_prop.2, hdecomp, hker_delta⟩

/-- Uniform coordinate bound `|c_{i₀} x_a - c_a x_{i₀}| ≤ (2 B / δ) ‖D x‖` for `|c_j| ≤ B` and
`δ ≤ h_j`. -/
theorem abs_delta_le {n : ℕ} {h : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) (hh : ∀ j, δ ≤ h j)
    {c : Fin n → ℤ} {B : ℕ} (hcB : ∀ j, (c j).natAbs ≤ B)
    (i₀ a : Fin n) (x : Fin n → ℤ) :
    |(c i₀ * x a - c a * x i₀ : ℝ)| ≤ (2 * (B : ℝ) / δ) * ‖weightedEmbed h x‖ := by
  have hcoord : ∀ j : Fin n, |(x j : ℝ)| ≤ ‖weightedEmbed h x‖ / δ := fun j ↦ by
    rw [le_div_iff₀ hδ]
    have hcomp : |weightedEmbed h x j| ≤ ‖weightedEmbed h x‖ :=
      PiLp.norm_apply_le (weightedEmbed h x) j
    have hhj : 0 < h j := lt_of_lt_of_le hδ (hh j)
    calc |(x j : ℝ)| * δ ≤ |(x j : ℝ)| * h j := mul_le_mul_of_nonneg_left (hh j) (abs_nonneg _)
      _ = |h j * (x j : ℝ)| := by rw [abs_mul, abs_of_pos hhj, mul_comm]
      _ = |weightedEmbed h x j| := by rw [weightedEmbed_apply]
      _ ≤ ‖weightedEmbed h x‖ := hcomp
  have hc_abs : ∀ j : Fin n, |(c j : ℝ)| ≤ (B : ℝ) := fun j ↦ by
    have h1 : |(c j : ℝ)| = ((c j).natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [h1]
    exact_mod_cast hcB j
  calc |(c i₀ * x a - c a * x i₀ : ℝ)|
      ≤ |(c i₀ : ℝ) * (x a : ℝ)| + |(c a : ℝ) * (x i₀ : ℝ)| := abs_sub _ _
    _ = |(c i₀ : ℝ)| * |(x a : ℝ)| + |(c a : ℝ)| * |(x i₀ : ℝ)| := by rw [abs_mul, abs_mul]
    _ ≤ (B : ℝ) * (‖weightedEmbed h x‖ / δ) + (B : ℝ) * (‖weightedEmbed h x‖ / δ) :=
        add_le_add (mul_le_mul (hc_abs i₀) (hcoord a) (abs_nonneg _) (Nat.cast_nonneg B))
          (mul_le_mul (hc_abs a) (hcoord i₀) (abs_nonneg _) (Nat.cast_nonneg B))
    _ = (2 * (B : ℝ) / δ) * ‖weightedEmbed h x‖ := by ring

end LinearFormDecomp

end NumberField.YuPadic
