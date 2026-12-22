module

public import PaperLib.NumberTheory.ModularityLifting.TeichmullerEigenspace

import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# Kummer Cyclotomic Units and Eigenspace Descent

For an odd prime `p ≥ 5` and an even integer `k` with `2 ≤ k ≤ p - 3`, this module constructs the
explicit real cyclotomic unit `η_k = kummerUnit p hp3 k ∈ C⁺ ≤ (𝓞 K⁺)ˣ` in the
`ω_p^k`-eigenspace modulo `p`-th powers of `C⁺`, and establishes:

1. `kummerUnit_mem_cyclotomicUnitSubgroup`: `η_k ∈ C⁺`.
2. `kummerUnit_gal_eigenspace`: `σ_a(η_k) * η_k^{-(a^k).val} ∈ (C⁺)^p`.
3. `kummerUnit_not_pow_cyclotomic`: `η_k ∉ (C⁺)^p` (via Dirichlet's unit basis `basisModTorsion`
   and the finite index `[E⁺ : C⁺] = h_{K⁺} > 0`).
4. `nontrivial_realUnitQuotEigenspace_of_kummerUnit_is_pow`: if `η_k ∈ (Kˣ)^p`, then
   the `ω_p^k`-eigenspace `(E⁺ / C⁺)[p^∞](ω_p^k)` is nontrivial.
-/

open scoped NumberField
open NumberField IsCyclotomicExtension.Rat

@[expose] public section

namespace Iwasawa

/-! ### 1. Definition and Algebraic Properties of `kummerUnit` -/

/-- A chosen generator of the cyclic group `(ZMod p)ˣ`. -/
noncomputable def kummerPrimitiveRoot (p : ℕ) [Fact p.Prime] : (ZMod p)ˣ :=
  (IsCyclic.exists_generator (α := (ZMod p)ˣ)).choose

lemma kummerPrimitiveRoot_mem_zpowers {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ) :
    a ∈ Subgroup.zpowers (kummerPrimitiveRoot p) :=
  (IsCyclic.exists_generator (α := (ZMod p)ˣ)).choose_spec a

lemma orderOf_kummerPrimitiveRoot (p : ℕ) [hp : Fact p.Prime] :
    orderOf (kummerPrimitiveRoot p) = p - 1 := by
  have hord := orderOf_eq_card_of_forall_mem_zpowers (g := kummerPrimitiveRoot p)
    kummerPrimitiveRoot_mem_zpowers
  rw [hord, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]

lemma kummerPrimitiveRoot_pow_ne_one {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hk_pos : 0 < k) (hk_lt : k < p - 1) :
    (kummerPrimitiveRoot p) ^ k ≠ 1 := by
  intro h
  have hdvd : orderOf (kummerPrimitiveRoot p) ∣ k := orderOf_dvd_of_pow_eq_one h
  rw [orderOf_kummerPrimitiveRoot p] at hdvd
  exact Nat.not_lt.mpr (Nat.le_of_dvd hk_pos hdvd) hk_lt

/-- The unnormalized cyclotomic unit `v_k = ∏_{b ∈ (ZMod p)ˣ} (σ_b⁺ • ξ_g)^{val(b^{p-1-k})}`. -/
noncomputable def kummerRawUnit (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (k : ℕ) :
    (𝓞 (realCyclotomicField p))ˣ :=
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have : IsAbelianGalois ℚ (CyclotomicField p ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {p} ℚ (CyclotomicField p ℚ)
  ∏ b : (ZMod p)ˣ,
    (Units.map (MulSemiringAction.toRingEquiv Gal(realCyclotomicField p/ℚ)
      (𝓞 (realCyclotomicField p))
      (AlgEquiv.restrictNormalHom (realCyclotomicField p)
        ((galEquivZMod p (CyclotomicField p ℚ)).symm b))).toRingHom
      (cyclotomicUnit p hp3 (kummerPrimitiveRoot p))) ^ (((b : ZMod p) ^ (p - 1 - k)).val)

/-- The Kummer unit `η_k = v_k^{p - 1} ∈ C⁺ ≤ (𝓞 K⁺)ˣ`. Raising `v_k` to the `(p - 1)`-th
power automatically ensures `η_k ≡ 1 (mod (ζ_p - 1))` without altering its class modulo `p`-th
powers. -/
noncomputable def kummerUnit (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (k : ℕ) :
    (𝓞 (realCyclotomicField p))ˣ :=
  (kummerRawUnit p hp3 k) ^ (p - 1)

@[simp]
lemma kummerUnit_eq_pow (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (k : ℕ) :
    kummerUnit p hp3 k = (kummerRawUnit p hp3 k) ^ (p - 1) := by rfl

lemma kummerRawUnit_def (p : ℕ) [Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] (hp3 : 3 ≤ p) (k : ℕ) :
    kummerRawUnit p hp3 k =
      ∏ b : (ZMod p)ˣ,
        (Units.map (MulSemiringAction.toRingEquiv Gal(realCyclotomicField p/ℚ)
          (𝓞 (realCyclotomicField p))
          (AlgEquiv.restrictNormalHom (realCyclotomicField p)
            ((galEquivZMod p (CyclotomicField p ℚ)).symm b))).toRingHom
          (cyclotomicUnit p hp3 (kummerPrimitiveRoot p))) ^ (((b : ZMod p) ^ (p - 1 - k)).val) := by
  have : IsAbelianGalois ℚ (CyclotomicField p ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {p} ℚ (CyclotomicField p ℚ)
  simp only [kummerRawUnit]

private lemma kummerRawUnit_mem_cyclotomicUnitSubgroup {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (k : ℕ) :
    kummerRawUnit p hp3 k ∈ cyclotomicUnitSubgroup p hp3 := by
  refine Subgroup.prod_mem _ fun b _ ↦ ?_
  refine Subgroup.pow_mem _ ?_ _
  exact cyclotomicUnitSubgroup_gal_invariant hp3 _
    (cyclotomicUnit_mem_cyclotomicUnitSubgroup hp3 _)

lemma kummerUnit_mem_cyclotomicUnitSubgroup {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (k : ℕ) :
    kummerUnit p hp3 k ∈ cyclotomicUnitSubgroup p hp3 :=
  Subgroup.pow_mem _ (kummerRawUnit_mem_cyclotomicUnitSubgroup hp3 k) _

private lemma realUnitAct_comp {p : ℕ} [Fact p.Prime]
    (σ τ : Gal(realCyclotomicField p/ℚ)) (u : (𝓞 (realCyclotomicField p))ˣ) :
    Units.map ((MulSemiringAction.toRingEquiv Gal(realCyclotomicField p/ℚ)
        (𝓞 (realCyclotomicField p)) σ).toRingHom :
          𝓞 (realCyclotomicField p) →* 𝓞 (realCyclotomicField p))
      (Units.map ((MulSemiringAction.toRingEquiv Gal(realCyclotomicField p/ℚ)
        (𝓞 (realCyclotomicField p)) τ).toRingHom :
          𝓞 (realCyclotomicField p) →* 𝓞 (realCyclotomicField p)) u) =
      Units.map ((MulSemiringAction.toRingEquiv Gal(realCyclotomicField p/ℚ)
        (𝓞 (realCyclotomicField p)) (σ * τ)).toRingHom :
          𝓞 (realCyclotomicField p) →* 𝓞 (realCyclotomicField p)) u := by
  apply Units.ext
  exact (mul_smul σ τ (u : 𝓞 (realCyclotomicField p))).symm

private lemma kummerRawUnit_gal_eigenspace {p : ℕ} [hp : Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)]
    (hp3 : 3 ≤ p) {k : ℕ} (hk_le : k ≤ p - 1) (σ : Gal(CyclotomicField p ℚ/ℚ)) :
    ∃ c ∈ cyclotomicUnitSubgroup p hp3,
      Units.map (MulSemiringAction.toRingEquiv Gal(realCyclotomicField p/ℚ)
          (𝓞 (realCyclotomicField p))
          (AlgEquiv.restrictNormalHom (realCyclotomicField p) σ)).toRingHom
          (kummerRawUnit p hp3 k) =
        (kummerRawUnit p hp3 k) ^ (((galEquivZMod p (CyclotomicField p ℚ) σ : ZMod p) ^ k).val) *
          c ^ p := by
  let K := CyclotomicField p ℚ
  let Kp := realCyclotomicField p
  have : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {p} ℚ K
  let a : (ZMod p)ˣ := galEquivZMod p K σ
  let f (b : (ZMod p)ˣ) : (𝓞 Kp)ˣ :=
    Units.map ((MulSemiringAction.toRingEquiv Gal(Kp/ℚ) (𝓞 Kp)
      (AlgEquiv.restrictNormalHom Kp ((galEquivZMod p K).symm b))).toRingHom : 𝓞 Kp →* 𝓞 Kp)
      (cyclotomicUnit p hp3 (kummerPrimitiveRoot p))
  let e (b : (ZMod p)ˣ) : ℕ := ((b : ZMod p) ^ (p - 1 - k)).val
  have hraw : kummerRawUnit p hp3 k = ∏ b : (ZMod p)ˣ, f b ^ e b := by
    rw [kummerRawUnit_def]
  have hact_f (b : (ZMod p)ˣ) :
      Units.map ((MulSemiringAction.toRingEquiv Gal(Kp/ℚ) (𝓞 Kp)
        (AlgEquiv.restrictNormalHom Kp σ)).toRingHom : 𝓞 Kp →* 𝓞 Kp) (f b) = f (a * b) := by
    have hres :
        AlgEquiv.restrictNormalHom Kp σ *
          AlgEquiv.restrictNormalHom Kp ((galEquivZMod p K).symm b) =
        AlgEquiv.restrictNormalHom Kp ((galEquivZMod p K).symm (a * b)) :=
      (congrArg (· * AlgEquiv.restrictNormalHom Kp ((galEquivZMod p K).symm b))
        (congrArg (AlgEquiv.restrictNormalHom Kp)
          ((galEquivZMod p K).symm_apply_apply σ).symm)).trans <|
      ((map_mul (AlgEquiv.restrictNormalHom Kp)
        ((galEquivZMod p K).symm a) ((galEquivZMod p K).symm b)).symm).trans <|
      congrArg (AlgEquiv.restrictNormalHom Kp) (map_mul (galEquivZMod p K).symm a b).symm
    exact (realUnitAct_comp _ _ _).trans <|
      congrArg (fun g : Gal(Kp/ℚ) ↦
        Units.map ((MulSemiringAction.toRingEquiv Gal(Kp/ℚ) (𝓞 Kp) g).toRingHom : 𝓞 Kp →* 𝓞 Kp)
          (cyclotomicUnit p hp3 (kummerPrimitiveRoot p))) hres
  have hf_mem (b : (ZMod p)ˣ) : f b ∈ cyclotomicUnitSubgroup p hp3 :=
    cyclotomicUnitSubgroup_gal_invariant hp3 _ (cyclotomicUnit_mem_cyclotomicUnitSubgroup hp3 _)
  have hdiff (c : (ZMod p)ˣ) :
      (p : ℤ) ∣ (e (a⁻¹ * c) : ℤ) - (((a : ZMod p) ^ k).val : ℤ) * (e c : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [e, ZMod.natCast_zmod_val, Units.val_mul, mul_pow]
    have ha_inv : ((a⁻¹ : (ZMod p)ˣ) : ZMod p) ^ (p - 1 - k) = (a : ZMod p) ^ k := by
      have ha_ne : (a : ZMod p) ≠ 0 := a.ne_zero
      have hpow : (a : ZMod p) ^ (p - 1 - k) * (a : ZMod p) ^ k = 1 := by
        rw [← pow_add, Nat.sub_add_cancel hk_le]
        exact ZMod.pow_card_sub_one_eq_one ha_ne
      calc ((a⁻¹ : (ZMod p)ˣ) : ZMod p) ^ (p - 1 - k)
          = ((a : ZMod p)⁻¹) ^ (p - 1 - k) := by rw [Units.val_inv_eq_inv_val]
        _ = ((a : ZMod p) ^ (p - 1 - k))⁻¹ := inv_pow _ _
        _ = (a : ZMod p) ^ k := by
            apply mul_left_cancel₀ (pow_ne_zero (p - 1 - k) ha_ne)
            rw [mul_inv_cancel₀ (pow_ne_zero _ ha_ne), hpow]
    rw [ha_inv, sub_self]
  let q (c : (ZMod p)ˣ) : ℤ := (hdiff c).choose
  have hq (c : (ZMod p)ˣ) :
      (e (a⁻¹ * c) : ℤ) = (((a : ZMod p) ^ k).val : ℤ) * (e c : ℤ) + (p : ℤ) * q c := by
    linear_combination (hdiff c).choose_spec
  let u : (𝓞 Kp)ˣ := ∏ c : (ZMod p)ˣ, f c ^ q c
  refine ⟨u, Subgroup.prod_mem _ fun c _ ↦ Subgroup.zpow_mem _ (hf_mem c) _, ?_⟩
  change Units.map ((MulSemiringAction.toRingEquiv Gal(Kp/ℚ) (𝓞 Kp)
    (AlgEquiv.restrictNormalHom Kp σ)).toRingHom : 𝓞 Kp →* 𝓞 Kp) (kummerRawUnit p hp3 k) = _
  rw [hraw, map_prod]
  have hact_prod :
      (∏ b : (ZMod p)ˣ,
        Units.map ((MulSemiringAction.toRingEquiv Gal(Kp/ℚ) (𝓞 Kp)
          (AlgEquiv.restrictNormalHom Kp σ)).toRingHom : 𝓞 Kp →* 𝓞 Kp) (f b ^ e b)) =
      ∏ b : (ZMod p)ˣ, f (a * b) ^ e b :=
    Finset.prod_congr rfl fun b _ ↦ by rw [map_pow, hact_f]
  rw [hact_prod]
  have hreindex :
      (∏ b : (ZMod p)ˣ, f (a * b) ^ e b) = ∏ c : (ZMod p)ˣ, f c ^ e (a⁻¹ * c) :=
    Fintype.prod_equiv (Equiv.mulLeft a) _ _ fun b ↦ by simp
  rw [hreindex, ← Finset.prod_pow, ← Finset.prod_pow]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [← pow_mul, ← zpow_natCast (f c) (e (a⁻¹ * c)), hq c, zpow_add,
    ← zpow_natCast (f c) (e c * ((a : ZMod p) ^ k).val),
    show ((e c * ((a : ZMod p) ^ k).val : ℕ) : ℤ) = (((a : ZMod p) ^ k).val : ℤ) * (e c : ℤ) by
      push_cast; ring,
    zpow_mul, zpow_natCast, mul_comm (p : ℤ) (q c), zpow_mul, zpow_natCast, zpow_natCast]

lemma kummerUnit_gal_eigenspace {p : ℕ} [Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)]
    (hp3 : 3 ≤ p) {k : ℕ} (hk_le : k ≤ p - 1) (σ : Gal(CyclotomicField p ℚ/ℚ)) :
    ∃ c ∈ cyclotomicUnitSubgroup p hp3,
      Units.map (MulSemiringAction.toRingEquiv Gal(realCyclotomicField p/ℚ)
          (𝓞 (realCyclotomicField p))
          (AlgEquiv.restrictNormalHom (realCyclotomicField p) σ)).toRingHom
          (kummerUnit p hp3 k) =
        (kummerUnit p hp3 k) ^ (((galEquivZMod p (CyclotomicField p ℚ) σ : ZMod p) ^ k).val) *
          c ^ p := by
  obtain ⟨c, hc, hraw⟩ := kummerRawUnit_gal_eigenspace hp3 hk_le σ
  refine ⟨c ^ (p - 1), Subgroup.pow_mem _ hc _, ?_⟩
  rw [kummerUnit_eq_pow, map_pow, hraw, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    mul_comm (((galEquivZMod p (CyclotomicField p ℚ) σ : ZMod p) ^ k).val) (p - 1),
    mul_comm p (p - 1)]

/-! ### 2. Non-`p`-th-Power Property in `C⁺` -/

private def kummerUnitOfI {p : ℕ} [Fact p.Prime] (m : Finset.Icc 2 ((p - 1) / 2)) : (ZMod p)ˣ :=
  Units.mk0 ((m : ℕ) : ZMod p) (by
    intro h0
    have hdvd : p ∣ (m : ℕ) := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hm1 : 2 ≤ (m : ℕ) := (Finset.mem_Icc.mp m.property).1
    have hm2 : (m : ℕ) ≤ (p - 1) / 2 := (Finset.mem_Icc.mp m.property).2
    have hle : p ≤ (m : ℕ) := Nat.le_of_dvd (by omega) hdvd
    omega)

@[simp]
private lemma kummerUnitOfI_val {p : ℕ} [Fact p.Prime] (m : Finset.Icc 2 ((p - 1) / 2)) :
    ((kummerUnitOfI m : (ZMod p)ˣ) : ZMod p) = ((m : ℕ) : ZMod p) := rfl

private lemma cyclotomicUnit_basis_indep {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (n : Finset.Icc 2 ((p - 1) / 2) → ℤ)
    (hprod :
      (∏ m : Finset.Icc 2 ((p - 1) / 2),
        cyclotomicUnit p (by omega) (kummerUnitOfI m) ^ n m) ∈
        NumberField.Units.torsion (realCyclotomicField p)) :
    ∀ m, n m = 0 := by
  have hp3 : 3 ≤ p := by omega
  let Kp := realCyclotomicField p
  let I := Finset.Icc 2 ((p - 1) / 2)
  let unitOfI : I → (ZMod p)ˣ := kummerUnitOfI
  let B := NumberField.Units.basisModTorsion Kp
  let r := NumberField.Units.rank Kp
  let coord (u : (𝓞 Kp)ˣ) : Fin r → ℚ :=
    fun j ↦ (B.repr (Additive.ofMul (QuotientGroup.mk u)) j : ℚ)
  have hcoord_one : coord 1 = 0 := by
    ext j; simp [coord]
  have hcoord_mul (u v : (𝓞 Kp)ˣ) : coord (u * v) = coord u + coord v := by
    ext j
    simp only [coord, Pi.add_apply, QuotientGroup.mk_mul, ofMul_mul, map_add, add_apply,
      Int.cast_add]
  have hcoord_zpow (u : (𝓞 Kp)ˣ) (z : ℤ) : coord (u ^ z) = (z : ℚ) • coord u := by
    ext j
    simp only [coord, Pi.smul_apply, smul_eq_mul, QuotientGroup.mk_zpow, ofMul_zpow, map_zsmul,
      FunLike.coe_smul, Pi.smul_apply, Int.cast_mul]
  have hcoord_pow (u : (𝓞 Kp)ˣ) (k : ℕ) : coord (u ^ k) = (k : ℚ) • coord u := by
    simpa [zpow_natCast] using hcoord_zpow u k
  have hcoord_torsion {u : (𝓞 Kp)ˣ} (hu : u ∈ NumberField.Units.torsion Kp) : coord u = 0 := by
    ext j
    have hmk : (QuotientGroup.mk u : (𝓞 Kp)ˣ ⧸ NumberField.Units.torsion Kp) = 1 :=
      (QuotientGroup.eq_one_iff u).mpr hu
    simp [coord, hmk]
  let Φ : (I → ℚ) →ₗ[ℚ] (Fin r → ℚ) :=
    { toFun := fun f ↦ ∑ m : I, f m • coord (cyclotomicUnit p hp3 (unitOfI m))
      map_add' := fun f g ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by simp [Finset.smul_sum, mul_smul] }
  -- Every `u ∈ C⁺` has `coord u` in `LinearMap.range Φ`.
  have hmem_range_C : ∀ u ∈ cyclotomicUnitSubgroup p hp3, coord u ∈ LinearMap.range Φ := by
    intro u hu
    let S : Subgroup (𝓞 Kp)ˣ :=
      { carrier := {x | coord x ∈ LinearMap.range Φ}
        one_mem' := by
          change coord 1 ∈ LinearMap.range Φ
          rw [hcoord_one]; exact Submodule.zero_mem _
        mul_mem' := fun hx hy ↦ by
          change coord (_ * _) ∈ LinearMap.range Φ
          rw [hcoord_mul]; exact Submodule.add_mem _ hx hy
        inv_mem' := fun {x} hx ↦ by
          change coord x⁻¹ ∈ LinearMap.range Φ
          have : coord x⁻¹ = -coord x := by
            have := hcoord_zpow x (-1)
            simpa using this
          rw [this]; exact Submodule.neg_mem _ hx }
    have hle : cyclotomicUnitSubgroup p hp3 ≤ S := by
      refine (cyclotomicUnitSubgroup_le_iff hp3).mpr ⟨?_, ?_⟩
      · intro a
        change coord (cyclotomicUnit p hp3 a) ∈ LinearMap.range Φ
        have haval_pos : 0 < (a : ZMod p).val :=
          Nat.pos_of_ne_zero fun h0 ↦ a.ne_zero ((ZMod.val_eq_zero _).mp h0)
        have haval_lt : (a : ZMod p).val < p := ZMod.val_lt _
        by_cases h1 : (a : ZMod p).val = 1
        · have ha1 : a = 1 := Units.ext (by
            have hv := ZMod.natCast_zmod_val (a : ZMod p)
            rw [h1, Nat.cast_one] at hv; exact hv.symm)
          rw [ha1, cyclotomicUnit_one, hcoord_one]; exact Submodule.zero_mem _
        · by_cases hpm1 : (a : ZMod p).val = p - 1
          · have ha_neg1 : a = -1 := Units.ext (by
              have := ZMod.natCast_zmod_val (a : ZMod p)
              rw [hpm1] at this
              have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
                rw [Nat.cast_sub hp.out.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
              rw [hcast] at this; exact this.symm)
            rw [ha_neg1, cyclotomicUnit_neg, cyclotomicUnit_one]
            rw [hcoord_torsion (by
              rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
              exact ⟨2, by decide, by simp⟩)]
            exact Submodule.zero_mem _
          · by_cases hhalf : (a : ZMod p).val ≤ (p - 1) / 2
            · let m : I := ⟨(a : ZMod p).val, Finset.mem_Icc.mpr ⟨by omega, hhalf⟩⟩
              have ham : a = unitOfI m := Units.ext (by simp [unitOfI, m])
              rw [ham]
              refine ⟨Pi.single m 1, ?_⟩
              change ∑ j : I,
                (Pi.single m (1 : ℚ) : I → ℚ) j • coord (cyclotomicUnit p hp3 (unitOfI j)) = _
              rw [Finset.sum_eq_single m]
              · simp
              · intro j _ hjm; simp [Pi.single_eq_of_ne hjm]
              · intro h; exact absurd (Finset.mem_univ m) h
            · have hneg_val : ((-a : (ZMod p)ˣ) : ZMod p).val = p - (a : ZMod p).val := by
                have hne : (a : ZMod p) ≠ 0 := a.ne_zero
                rw [Units.val_neg, ZMod.neg_val, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
              have hmemI : p - (a : ZMod p).val ∈ I := by
                refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
                rcases hp.out.odd_of_ne_two (by omega) with ⟨t, ht⟩; omega
              let m : I := ⟨p - (a : ZMod p).val, hmemI⟩
              have ham : a = -unitOfI m := by
                apply neg_injective
                rw [neg_neg]
                apply Units.ext
                simp only [unitOfI, kummerUnitOfI_val, m]
                rw [← hneg_val, ZMod.natCast_zmod_val]
              rw [ham, cyclotomicUnit_neg]
              have hneg_eq : -cyclotomicUnit p hp3 (unitOfI m) =
                  (-1 : (𝓞 Kp)ˣ) * cyclotomicUnit p hp3 (unitOfI m) := by simp
              rw [hneg_eq, hcoord_mul, hcoord_torsion (by
                rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
                exact ⟨2, by decide, by simp⟩), zero_add]
              refine ⟨Pi.single m 1, ?_⟩
              change ∑ j : I,
                (Pi.single m (1 : ℚ) : I → ℚ) j • coord (cyclotomicUnit p hp3 (unitOfI j)) = _
              rw [Finset.sum_eq_single m]
              · simp
              · intro j _ hjm; simp [Pi.single_eq_of_ne hjm]
              · intro h; exact absurd (Finset.mem_univ m) h
      · intro x hx
        change coord x ∈ LinearMap.range Φ
        rw [hcoord_torsion hx]; exact Submodule.zero_mem _
    exact hle hu
  -- Show `Φ` is surjective using `[E⁺ : C⁺] = h_{K⁺} > 0`.
  have hsurj : Function.Surjective Φ := by
    have _ : Finite ((𝓞 Kp)ˣ ⧸ cyclotomicUnitSubgroup p hp3) := finite_realUnitQuot p hp3
    let N : ℕ := NumberField.classNumber Kp
    have hN_pos : 0 < N := Fintype.card_pos
    have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    have hpow_mem (u : (𝓞 Kp)ˣ) : u ^ N ∈ cyclotomicUnitSubgroup p hp3 := by
      have hcard : Nat.card ((𝓞 Kp)ˣ ⧸ cyclotomicUnitSubgroup p hp3) = N := by
        rw [← Subgroup.index_eq_card,
          ← classNumber_realCyclotomicField_eq_index_cyclotomicUnits hp3]
      let _ : Fintype ((𝓞 Kp)ˣ ⧸ cyclotomicUnitSubgroup p hp3) := Fintype.ofFinite _
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hcard, Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    have hrange_top : LinearMap.range Φ = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hy : y = ∑ j : Fin r, y j • Pi.single j (1 : ℚ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hy]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
      let u := NumberField.Units.fundSystem Kp j
      have huN : coord (u ^ N) ∈ LinearMap.range Φ := hmem_range_C _ (hpow_mem u)
      rw [hcoord_pow] at huN
      have hu_eq : coord u = Pi.single j (1 : ℚ) := by
        ext i
        simp only [coord, B, u, NumberField.Units.fundSystem_mk, Module.Basis.repr_self,
          Finsupp.single_apply, Pi.single_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [← hu_eq]
      have hsm : (N : ℚ)⁻¹ • ((N : ℚ) • coord u) = coord u := by
        rw [smul_smul, inv_mul_cancel₀ hN_ne, one_smul]
      rw [← hsm]
      exact Submodule.smul_mem _ _ huN
    exact LinearMap.range_eq_top.mp hrange_top
  -- Since `finrank ℚ (I → ℚ) = (p - 3) / 2 = rank Kp = finrank ℚ (Fin r → ℚ)`, `Φ` is injective.
  have hfinrank : Module.finrank ℚ (I → ℚ) = Module.finrank ℚ (Fin r → ℚ) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_fin]
    have hcardI : I.card = (p - 3) / 2 := by
      rw [Nat.card_Icc]
      rcases hp.out.odd_of_ne_two (by omega) with ⟨t, rfl⟩; omega
    rw [hcardI, show r = (p - 3) / 2 from rank_units_realCyclotomicField hp3]
  have hinj : Function.Injective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mpr hsurj
  have hΦ_zero : Φ (fun m ↦ (n m : ℚ)) = 0 := by
    have h1 := hcoord_torsion hprod
    have h2 : coord (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ n m) =
        Φ (fun m ↦ (n m : ℚ)) := by
      change coord (∏ m ∈ (Finset.univ : Finset I), _) =
        ∑ m ∈ (Finset.univ : Finset I), (n m : ℚ) • coord (cyclotomicUnit p hp3 (unitOfI m))
      induction (Finset.univ : Finset I) using Finset.cons_induction with
      | empty => simp [hcoord_one]
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons, hcoord_mul, hcoord_zpow, ih]
    rw [← h2, h1]
  have hf_zero : (fun m : I ↦ (n m : ℚ)) = 0 := hinj (hΦ_zero.trans (map_zero Φ).symm)
  intro m
  exact Int.cast_injective (α := ℚ) (congrFun hf_zero m)

private lemma cyclotomicUnit_mem_span_mod_torsion {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (u : (𝓞 (realCyclotomicField p))ˣ) (hu : u ∈ cyclotomicUnitSubgroup p hp3) :
    ∃ B : Finset.Icc 2 ((p - 1) / 2) → ℤ,
      u * (∏ m : Finset.Icc 2 ((p - 1) / 2),
        cyclotomicUnit p hp3 (kummerUnitOfI m) ^ B m)⁻¹ ∈
        NumberField.Units.torsion (realCyclotomicField p) := by
  let Kp := realCyclotomicField p
  let I := Finset.Icc 2 ((p - 1) / 2)
  let unitOfI : I → (ZMod p)ˣ := kummerUnitOfI
  let S : Subgroup (𝓞 Kp)ˣ :=
    { carrier := {x | ∃ B : I → ℤ,
        x * (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ B m)⁻¹ ∈
          NumberField.Units.torsion Kp}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by
        rintro x y ⟨Bx, hBx⟩ ⟨By, hBy⟩
        refine ⟨Bx + By, ?_⟩
        have hprod :
            (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ (Bx m + By m)) =
              (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ Bx m) *
                (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ By m) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun m _ ↦ zpow_add _ _ _
        have heq : (x * y) * (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ (Bx + By) m)⁻¹ =
            (x * (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ Bx m)⁻¹) *
              (y * (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ By m)⁻¹) := by
          simp only [Pi.add_apply, hprod, mul_inv]; ac_rfl
        rw [heq]
        exact Subgroup.mul_mem _ hBx hBy
      inv_mem' := by
        rintro x ⟨Bx, hBx⟩
        refine ⟨-Bx, ?_⟩
        have hprod :
            (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ (-Bx m)) =
              (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ Bx m)⁻¹ := by
          rw [← Finset.prod_inv_distrib]
          exact Finset.prod_congr rfl fun m _ ↦ zpow_neg _ _
        have heq : x⁻¹ * (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ (-Bx) m)⁻¹ =
            (x * (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ Bx m)⁻¹)⁻¹ := by
          simp only [Pi.neg_apply, hprod, inv_inv, mul_inv]
        rw [heq]
        exact Subgroup.inv_mem _ hBx }
  have hle : cyclotomicUnitSubgroup p hp3 ≤ S := by
    refine (cyclotomicUnitSubgroup_le_iff hp3).mpr ⟨?_, ?_⟩
    · intro a
      change ∃ B : I → ℤ, _
      have haval_pos : 0 < (a : ZMod p).val :=
        Nat.pos_of_ne_zero fun h0 ↦ a.ne_zero ((ZMod.val_eq_zero _).mp h0)
      have haval_lt : (a : ZMod p).val < p := ZMod.val_lt _
      by_cases h1 : (a : ZMod p).val = 1
      · have ha1 : a = 1 := Units.ext (by
          have hv := ZMod.natCast_zmod_val (a : ZMod p)
          rw [h1, Nat.cast_one] at hv; exact hv.symm)
        refine ⟨0, ?_⟩; simp [ha1, cyclotomicUnit_one]
      · by_cases hpm1 : (a : ZMod p).val = p - 1
        · have ha_neg1 : a = -1 := Units.ext (by
            have := ZMod.natCast_zmod_val (a : ZMod p)
            rw [hpm1] at this
            have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
              rw [Nat.cast_sub hp.out.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
            rw [hcast] at this; exact this.symm)
          refine ⟨0, ?_⟩
          simp only [ha_neg1, cyclotomicUnit_neg, cyclotomicUnit_one, Pi.zero_apply, zpow_zero,
            Finset.prod_const_one, inv_one, mul_one]
          rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
          exact ⟨2, by decide, by simp⟩
        · by_cases hhalf : (a : ZMod p).val ≤ (p - 1) / 2
          · let m : I := ⟨(a : ZMod p).val, Finset.mem_Icc.mpr ⟨by omega, hhalf⟩⟩
            have ham : a = unitOfI m := Units.ext (by simp [unitOfI, m])
            refine ⟨Pi.single m 1, ?_⟩
            have hsingle :
                (∏ j : I, cyclotomicUnit p hp3 (unitOfI j) ^ (Pi.single m (1 : ℤ) : I → ℤ) j) =
                cyclotomicUnit p hp3 (unitOfI m) := by
              rw [Finset.prod_eq_single m]
              · simp
              · intro j _ hjm; simp [Pi.single_eq_of_ne hjm]
              · intro h; exact absurd (Finset.mem_univ m) h
            rw [ham, hsingle, mul_inv_cancel]; exact one_mem _
          · have hneg_val : ((-a : (ZMod p)ˣ) : ZMod p).val = p - (a : ZMod p).val := by
              rw [Units.val_neg, ZMod.neg_val, ite_eq_right_iff.mpr (fun h ↦ absurd h a.ne_zero)]
            have hmemI : p - (a : ZMod p).val ∈ I := by
              refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
              rcases hp.out.odd_of_ne_two (by omega) with ⟨t, ht⟩; omega
            let m : I := ⟨p - (a : ZMod p).val, hmemI⟩
            have ham : a = -unitOfI m := by
              apply neg_injective; rw [neg_neg]; apply Units.ext
              simp only [unitOfI, kummerUnitOfI_val, m]
              rw [← hneg_val, ZMod.natCast_zmod_val]
            refine ⟨Pi.single m 1, ?_⟩
            have hsingle :
                (∏ j : I, cyclotomicUnit p hp3 (unitOfI j) ^ (Pi.single m (1 : ℤ) : I → ℤ) j) =
                cyclotomicUnit p hp3 (unitOfI m) := by
              rw [Finset.prod_eq_single m]
              · simp
              · intro j _ hjm; simp [Pi.single_eq_of_ne hjm]
              · intro h; exact absurd (Finset.mem_univ m) h
            rw [ham, cyclotomicUnit_neg, hsingle, neg_mul, mul_inv_cancel]
            rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
            exact ⟨2, by decide, by simp⟩
    · intro x hx; refine ⟨0, ?_⟩; simpa using hx
  exact hle hu

private lemma kummerRawUnit_expand {p : ℕ} [Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] (hp3 : 3 ≤ p) (k : ℕ) :
    kummerRawUnit p hp3 k =
      ∏ c : (ZMod p)ˣ,
        cyclotomicUnit p hp3 c ^
          (((((kummerPrimitiveRoot p)⁻¹ * c : (ZMod p)ˣ) : ZMod p) ^ (p - 1 - k)).val -
            (((c : ZMod p) ^ (p - 1 - k)).val : ℤ)) := by
  have : IsAbelianGalois ℚ (CyclotomicField p ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {p} ℚ (CyclotomicField p ℚ)
  let g := kummerPrimitiveRoot p
  let e (b : (ZMod p)ˣ) : ℕ := ((b : ZMod p) ^ (p - 1 - k)).val
  rw [kummerRawUnit_def]
  have hprod_eq :
      (∏ b : (ZMod p)ˣ,
        (Units.map (MulSemiringAction.toRingEquiv Gal(realCyclotomicField p/ℚ)
          (𝓞 (realCyclotomicField p))
          (AlgEquiv.restrictNormalHom (realCyclotomicField p)
            ((galEquivZMod p (CyclotomicField p ℚ)).symm b))).toRingHom
          (cyclotomicUnit p hp3 g)) ^ e b) =
      (∏ b : (ZMod p)ˣ, cyclotomicUnit p hp3 (g * b) ^ e b) *
        (∏ b : (ZMod p)ˣ, ((cyclotomicUnit p hp3 b)⁻¹) ^ e b) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    have hterm :
        Units.map (MulSemiringAction.toRingEquiv Gal(realCyclotomicField p/ℚ)
          (𝓞 (realCyclotomicField p))
          (AlgEquiv.restrictNormalHom (realCyclotomicField p)
            ((galEquivZMod p (CyclotomicField p ℚ)).symm b))).toRingHom
          (cyclotomicUnit p hp3 g) =
        cyclotomicUnit p hp3 (g * b) * (cyclotomicUnit p hp3 b)⁻¹ := by
      simpa [MulEquiv.apply_symm_apply] using
        gal_cyclotomicUnit hp3 ((galEquivZMod p (CyclotomicField p ℚ)).symm b) g
    rw [hterm, mul_pow]
  rw [hprod_eq]
  have hshift :
      (∏ b : (ZMod p)ˣ, cyclotomicUnit p hp3 (g * b) ^ e b) =
        ∏ c : (ZMod p)ˣ, cyclotomicUnit p hp3 c ^ e (g⁻¹ * c) :=
    Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun b ↦ by simp
  rw [hshift, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_sub]

lemma kummerUnit_not_pow_cyclotomic {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (hp5 : 5 ≤ p)
    {k : ℕ} (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_le : k ≤ p - 3) :
    ∀ c ∈ cyclotomicUnitSubgroup p hp3, kummerUnit p hp3 k ≠ c ^ p := by
  let Kp := realCyclotomicField p
  intro c hc hpow
  -- From `v^{p - 1} = c^p` we get `v = (v * c⁻¹)^p ∈ (C⁺)^p`.
  let v := kummerRawUnit p hp3 k
  let w : (𝓞 Kp)ˣ := v * c⁻¹
  have hw_mem : w ∈ cyclotomicUnitSubgroup p hp3 :=
    Subgroup.mul_mem _ (kummerRawUnit_mem_cyclotomicUnitSubgroup hp3 k) (Subgroup.inv_mem _ hc)
  have hv_eq_wp : v = w ^ p := by
    calc v = v * (c ^ p * (c ^ p)⁻¹) := by simp
      _ = (v * v ^ (p - 1)) * (c⁻¹) ^ p := by
          rw [← kummerUnit_eq_pow, hpow, inv_pow, mul_assoc]
      _ = v ^ p * (c⁻¹) ^ p := by rw [← pow_succ', Nat.sub_add_cancel hp.out.one_lt.le]
      _ = (v * c⁻¹) ^ p := (mul_pow _ _ _).symm
  let I := Finset.Icc 2 ((p - 1) / 2)
  let unitOfI : I → (ZMod p)ˣ := kummerUnitOfI
  have hexpr_C : ∀ u ∈ cyclotomicUnitSubgroup p hp3,
      ∃ (B : I → ℤ), (u * (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ B m)⁻¹) ∈
        NumberField.Units.torsion Kp :=
    fun u hu ↦ cyclotomicUnit_mem_span_mod_torsion hp3 u hu
  -- Expand `v` explicitly in `{ξ_m : m ∈ I}` modulo `torsion Kp`.
  let g := kummerPrimitiveRoot p
  let e (b : (ZMod p)ˣ) : ℕ := ((b : ZMod p) ^ (p - 1 - k)).val
  have he_neg (b : (ZMod p)ˣ) : e (-b) = e b := by
    dsimp only [e]
    congr 1
    have heven_exp : Even (p - 1 - k) := by
      rcases hp.out.odd_of_ne_two (by omega) with ⟨t, ht⟩
      rcases hk_even with ⟨r, hr⟩
      refine ⟨t - r, by omega⟩
    rw [Units.val_neg, Even.neg_pow heven_exp]
  have hv_expand :
      v = ∏ c : (ZMod p)ˣ, cyclotomicUnit p hp3 c ^ ((e (g⁻¹ * c) : ℤ) - (e c : ℤ)) := by
    have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
      CyclotomicField.isCyclotomicExtension p ℚ
    exact kummerRawUnit_expand hp3 k
  -- Pair `c` and `-c` in `hv_expand` modulo `torsion Kp`.
  let A (m : I) : ℤ := 2 * ((e (g⁻¹ * unitOfI m) : ℤ) - (e (unitOfI m) : ℤ))
  have hv_mod_torsion :
      (v * (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ A m)⁻¹) ∈
        NumberField.Units.torsion Kp := by
    rw [hv_expand]
    -- Partition `(ZMod p)ˣ` into `{1, -1}`, `{unitOfI m}`, and `{-unitOfI m}`.
    let posS : Finset (ZMod p)ˣ := Finset.univ.image unitOfI
    let negS : Finset (ZMod p)ˣ := Finset.univ.image (fun m : I ↦ -unitOfI m)
    let pm1S : Finset (ZMod p)ˣ := {1, -1}
    have hunitOfI_inj : Function.Injective unitOfI := by
      intro m₁ m₂ h
      have h1 : ((m₁ : ℕ) : ZMod p) = ((m₂ : ℕ) : ZMod p) := congrArg Units.val h
      have hlt1 : (m₁ : ℕ) < p := by have := (Finset.mem_Icc.mp m₁.property).2; omega
      have hlt2 : (m₂ : ℕ) < p := by have := (Finset.mem_Icc.mp m₂.property).2; omega
      have hv1 := ZMod.val_natCast_of_lt hlt1
      have hv2 := ZMod.val_natCast_of_lt hlt2
      exact Subtype.ext (by rw [← hv1, ← hv2, h1])
    have hneg_inj : Function.Injective (fun m : I ↦ -unitOfI m) :=
      neg_injective.comp hunitOfI_inj
    have hdisj_pn : Disjoint posS negS := by
      rw [Finset.disjoint_left]
      rintro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨m₁, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨m₂, _, heq⟩
      have hval1 : ((unitOfI m₁ : (ZMod p)ˣ) : ZMod p).val = (m₁ : ℕ) := by
        simp only [unitOfI, kummerUnitOfI_val]
        exact ZMod.val_natCast_of_lt (by have := (Finset.mem_Icc.mp m₁.property).2; omega)
      have hval2 : ((-unitOfI m₂ : (ZMod p)ˣ) : ZMod p).val = p - (m₂ : ℕ) := by
        rw [Units.val_neg, ZMod.neg_val,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (unitOfI m₂).ne_zero)]
        simp only [unitOfI, kummerUnitOfI_val]
        rw [ZMod.val_natCast_of_lt (by have := (Finset.mem_Icc.mp m₂.property).2; omega)]
      have h12 : (m₁ : ℕ) = p - (m₂ : ℕ) := by rw [← hval1, ← heq, hval2]
      have hm1 := (Finset.mem_Icc.mp m₁.property).2
      have hm2 := (Finset.mem_Icc.mp m₂.property).2
      omega
    have hdisj_pm : Disjoint pm1S (posS ∪ negS) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxval : (x : ZMod p).val = 1 ∨ (x : ZMod p).val = p - 1 := by
        simp only [pm1S, Finset.mem_insert, Finset.mem_singleton] at hx1
        rcases hx1 with rfl | rfl
        · left; have : Fact (1 < p) := ⟨by omega⟩; simpa using ZMod.val_one p
        · right
          have : Fact (1 < p) := ⟨by omega⟩
          simp [Units.val_neg, ZMod.neg_val, ZMod.val_one]
      rcases Finset.mem_union.mp hx2 with hx2 | hx2
      · rcases Finset.mem_image.mp hx2 with ⟨m, _, rfl⟩
        have hm1 := (Finset.mem_Icc.mp m.property).1
        have hm2 := (Finset.mem_Icc.mp m.property).2
        have hval : ((unitOfI m : (ZMod p)ˣ) : ZMod p).val = (m : ℕ) := by
          simp only [unitOfI, kummerUnitOfI_val]
          exact ZMod.val_natCast_of_lt (by omega)
        rw [hval] at hxval; omega
      · rcases Finset.mem_image.mp hx2 with ⟨m, _, rfl⟩
        have hm1 := (Finset.mem_Icc.mp m.property).1
        have hm2 := (Finset.mem_Icc.mp m.property).2
        have hval : ((-unitOfI m : (ZMod p)ˣ) : ZMod p).val = p - (m : ℕ) := by
          rw [Units.val_neg, ZMod.neg_val,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (unitOfI m).ne_zero)]
          simp only [unitOfI, kummerUnitOfI_val]
          rw [ZMod.val_natCast_of_lt (by omega)]
        rw [hval] at hxval; omega
    have huniv : (Finset.univ : Finset (ZMod p)ˣ) = pm1S ∪ (posS ∪ negS) := by
      ext a
      simp only [Finset.mem_univ, Finset.mem_union, true_iff]
      have haval_pos : 0 < (a : ZMod p).val :=
        Nat.pos_of_ne_zero fun h0 ↦ a.ne_zero ((ZMod.val_eq_zero _).mp h0)
      have haval_lt : (a : ZMod p).val < p := ZMod.val_lt _
      by_cases h1 : (a : ZMod p).val = 1
      · left
        have ha1 : a = 1 := Units.ext (by
          have hv := ZMod.natCast_zmod_val (a : ZMod p)
          rw [h1, Nat.cast_one] at hv; exact hv.symm)
        rw [ha1]; exact Finset.mem_insert_self _ _
      · by_cases hpm1 : (a : ZMod p).val = p - 1
        · left
          have ha_neg : a = -1 := Units.ext (by
            have hv := ZMod.natCast_zmod_val (a : ZMod p); rw [hpm1] at hv
            have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
              rw [Nat.cast_sub hp.out.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
            rw [hcast] at hv; exact hv.symm)
          rw [ha_neg]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · right
          by_cases hhalf : (a : ZMod p).val ≤ (p - 1) / 2
          · left
            refine Finset.mem_image.mpr ⟨⟨(a : ZMod p).val, Finset.mem_Icc.mpr ⟨by omega, hhalf⟩⟩,
              Finset.mem_univ _, Units.ext (by simp [unitOfI])⟩
          · right
            have hmemI : p - (a : ZMod p).val ∈ I := by
              refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
              rcases hp.out.odd_of_ne_two (by omega) with ⟨t, ht⟩; omega
            refine Finset.mem_image.mpr ⟨⟨p - (a : ZMod p).val, hmemI⟩, Finset.mem_univ _, ?_⟩
            apply neg_injective; rw [neg_neg]; apply Units.ext
            have hneg_val : ((-a : (ZMod p)ˣ) : ZMod p).val = p - (a : ZMod p).val := by
              rw [Units.val_neg, ZMod.neg_val, ite_eq_right_iff.mpr (fun h ↦ absurd h a.ne_zero)]
            simp only [unitOfI, kummerUnitOfI_val, ← hneg_val, ZMod.natCast_zmod_val]
    rw [huniv, Finset.prod_union hdisj_pm, Finset.prod_union hdisj_pn]
    rw [Finset.prod_image (fun x _ y _ h ↦ hunitOfI_inj h),
      Finset.prod_image (fun x _ y _ h ↦ hneg_inj h)]
    -- Handle the `{1, -1}` factor and the sign from `ξ_{-u} = -ξ_u`.
    have hpm1_tor :
        (∏ c ∈ pm1S, cyclotomicUnit p hp3 c ^ ((e (g⁻¹ * c) : ℤ) - (e c : ℤ))) ∈
          NumberField.Units.torsion Kp := by
      refine Subgroup.prod_mem _ fun c hc ↦ Subgroup.zpow_mem _ ?_ _
      simp only [pm1S, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · rw [cyclotomicUnit_one]; exact one_mem _
      · rw [cyclotomicUnit_neg, cyclotomicUnit_one]
        rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
        exact ⟨2, by decide, by simp⟩
    have hneg_prod :
        (∏ m : I, cyclotomicUnit p hp3 (-unitOfI m) ^
          ((e (g⁻¹ * -unitOfI m) : ℤ) - (e (-unitOfI m) : ℤ))) =
        (∏ m : I, (-1 : (𝓞 Kp)ˣ) ^ ((e (g⁻¹ * unitOfI m) : ℤ) - (e (unitOfI m) : ℤ))) *
          (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^
            ((e (g⁻¹ * unitOfI m) : ℤ) - (e (unitOfI m) : ℤ))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      rw [mul_neg, he_neg, he_neg, cyclotomicUnit_neg,
        show -cyclotomicUnit p hp3 (unitOfI m) = (-1 : (𝓞 Kp)ˣ) * cyclotomicUnit p hp3 (unitOfI m)
          from by simp, mul_zpow]
    have hsign_tor :
        (∏ m : I, (-1 : (𝓞 Kp)ˣ) ^ ((e (g⁻¹ * unitOfI m) : ℤ) - (e (unitOfI m) : ℤ))) ∈
          NumberField.Units.torsion Kp := by
      refine Subgroup.prod_mem _ fun m _ ↦ Subgroup.zpow_mem _ ?_ _
      rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
      exact ⟨2, by decide, by simp⟩
    have hcombine :
        (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^
            ((e (g⁻¹ * unitOfI m) : ℤ) - (e (unitOfI m) : ℤ))) *
          (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^
            ((e (g⁻¹ * unitOfI m) : ℤ) - (e (unitOfI m) : ℤ))) =
        ∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ A m := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      rw [← zpow_add, show ((e (g⁻¹ * unitOfI m) : ℤ) - (e (unitOfI m) : ℤ)) +
        ((e (g⁻¹ * unitOfI m) : ℤ) - (e (unitOfI m) : ℤ)) = A m by dsimp only [A]; ring]
    rw [hneg_prod]
    have hrearr :
        (∏ c ∈ pm1S, cyclotomicUnit p hp3 c ^ ((e (g⁻¹ * c) : ℤ) - (e c : ℤ))) *
          ((∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^
              ((e (g⁻¹ * unitOfI m) : ℤ) - (e (unitOfI m) : ℤ))) *
            ((∏ m : I, (-1 : (𝓞 Kp)ˣ) ^ ((e (g⁻¹ * unitOfI m) : ℤ) - (e (unitOfI m) : ℤ))) *
              (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^
                ((e (g⁻¹ * unitOfI m) : ℤ) - (e (unitOfI m) : ℤ))))) *
          (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ A m)⁻¹ =
        (∏ c ∈ pm1S, cyclotomicUnit p hp3 c ^ ((e (g⁻¹ * c) : ℤ) - (e c : ℤ))) *
          (∏ m : I, (-1 : (𝓞 Kp)ˣ) ^ ((e (g⁻¹ * unitOfI m) : ℤ) - (e (unitOfI m) : ℤ))) := by
      have hc := hcombine
      calc _ = ((∏ c ∈ pm1S, cyclotomicUnit p hp3 c ^ ((e (g⁻¹ * c) : ℤ) - (e c : ℤ))) *
                (∏ m : I, (-1 : (𝓞 Kp)ˣ) ^ ((e (g⁻¹ * unitOfI m) : ℤ) - (e (unitOfI m) : ℤ)))) *
              (((∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^
                  ((e (g⁻¹ * unitOfI m) : ℤ) - (e (unitOfI m) : ℤ))) *
                (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^
                  ((e (g⁻¹ * unitOfI m) : ℤ) - (e (unitOfI m) : ℤ)))) *
                (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ A m)⁻¹) := by ac_rfl
        _ = _ := by rw [hc, mul_inv_cancel, mul_one]
    rw [hrearr]
    exact Subgroup.mul_mem _ hpm1_tor hsign_tor
  -- Compare `v = w^p` with `A` via `cyclotomicUnit_basis_indep`.
  obtain ⟨B, hB⟩ := hexpr_C w hw_mem
  have hdiff_tor :
      (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ (A m - (p : ℤ) * B m)) ∈
        NumberField.Units.torsion Kp := by
    have h1 : (w * (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ B m)⁻¹) ^ p ∈
        NumberField.Units.torsion Kp := Subgroup.pow_mem _ hB p
    have h2 : (v * (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ A m)⁻¹)⁻¹ ∈
        NumberField.Units.torsion Kp := Subgroup.inv_mem _ hv_mod_torsion
    have h3 := Subgroup.mul_mem _ h1 h2
    have heq :
        (w * (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ B m)⁻¹) ^ p *
          (v * (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ A m)⁻¹)⁻¹ =
        ∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ (A m - (p : ℤ) * B m) := by
      rw [mul_pow, ← hv_eq_wp, inv_pow, mul_inv, inv_inv]
      have hpow_prod :
          (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ B m) ^ p =
            ∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ ((p : ℤ) * B m) := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        rw [← zpow_natCast, ← zpow_mul, mul_comm (B m)]
      have hcancel :
          v * ((∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ B m) ^ p)⁻¹ *
            (v⁻¹ * (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ A m)) =
          (∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ A m) *
            ((∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ B m) ^ p)⁻¹ := by
        calc _ = (v * v⁻¹) * ((∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ A m) *
                  ((∏ m : I, cyclotomicUnit p hp3 (unitOfI m) ^ B m) ^ p)⁻¹) := by ac_rfl
          _ = _ := by rw [mul_inv_cancel, one_mul]
      rw [hcancel, hpow_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      rw [← zpow_neg, ← zpow_add, sub_eq_add_neg]
    rwa [heq] at h3
  have hAB : ∀ m : I, A m - (p : ℤ) * B m = 0 := cyclotomicUnit_basis_indep hp5 _ hdiff_tor
  -- Evaluate at `m = 2 ∈ I` modulo `p` to obtain a contradiction.
  let m2 : I := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hA2_mod : (A m2 : ZMod p) = 0 := by
    have h0 := congrArg (Int.cast (R := ZMod p)) (hAB m2)
    simpa [ZMod.natCast_self] using h0
  have hA2_eval :
      (A m2 : ZMod p) =
        2 * ((unitOfI m2 : ZMod p) ^ (p - 1 - k)) * ((g : ZMod p) ^ k - 1) := by
    dsimp only [A, e]
    push_cast
    simp only [ZMod.natCast_zmod_val]
    rw [mul_pow]
    have hg_inv : ((g : ZMod p)⁻¹) ^ (p - 1 - k) = (g : ZMod p) ^ k := by
      have hg_ne : (g : ZMod p) ≠ 0 := g.ne_zero
      have hpow : (g : ZMod p) ^ (p - 1 - k) * (g : ZMod p) ^ k = 1 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
        exact ZMod.pow_card_sub_one_eq_one hg_ne
      calc ((g : ZMod p)⁻¹) ^ (p - 1 - k)
          = ((g : ZMod p) ^ (p - 1 - k))⁻¹ := inv_pow _ _
        _ = (g : ZMod p) ^ k := by
            apply mul_left_cancel₀ (pow_ne_zero _ hg_ne)
            rw [mul_inv_cancel₀ (pow_ne_zero _ hg_ne), hpow]
    rw [hg_inv]; ring
  rw [hA2_eval] at hA2_mod
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) this; omega
  have hu_ne : ((unitOfI m2 : ZMod p) ^ (p - 1 - k)) ≠ 0 :=
    pow_ne_zero _ (unitOfI m2).ne_zero
  have hg_ne : (g : ZMod p) ^ k - 1 ≠ 0 := by
    intro h0
    have h1 : (g : ZMod p) ^ k = 1 := sub_eq_zero.mp h0
    exact kummerPrimitiveRoot_pow_ne_one (p := p) (k := k) (by omega) (by omega)
      (Units.ext (by simpa using h1))
  exact mul_ne_zero (mul_ne_zero h2_ne hu_ne) hg_ne hA2_mod


/-! ### 3. Descent to `(E⁺ / C⁺)[p^∞](ω_p^k)` when `η_k ∈ (Kˣ)^p` -/

/-- If `η_k` becomes a `p`-th power in `K = ℚ(ζ_p)`, then its `p`-th root descends to a real unit
`u ∈ (𝓞 K⁺)ˣ \ C⁺` whose class in `(E⁺ / C⁺)[p^∞]` is a nontrivial `ω_p^k`-eigenvector. -/
theorem nontrivial_realUnitQuotEigenspace_of_kummerUnit_is_pow
    {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (hp5 : 5 ≤ p)
    {k : ℕ} (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_le : k ≤ p - 3)
    (hpow : ∃ β : CyclotomicField p ℚ,
      (((kummerUnit p hp3 k : 𝓞 (realCyclotomicField p)) : realCyclotomicField p) :
        CyclotomicField p ℚ) = β ^ p) :
    Nontrivial (realGalEigenspace p hp3 (realUnitQuotAction p hp3) (k / 2)) := by
  let K := CyclotomicField p ℚ
  let Kp := realCyclotomicField p
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {p} ℚ K
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  let ζ : K := IsCyclotomicExtension.zeta p ℚ K
  obtain ⟨β, hβ⟩ := hpow
  -- Step 1: Adjust `β` by a power of `ζ` so it lies in `K⁺`.
  let τ := cyclotomicComplexConj p
  have hβ_ne : β ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.out.ne_zero] at hβ
    have hη_ne : ((((kummerUnit p hp3 k : 𝓞 Kp) : Kp) : K)) ≠ 0 := by
      have hu : (((kummerUnit p hp3 k : 𝓞 Kp) : Kp)) ≠ 0 := by
        exact_mod_cast (kummerUnit p hp3 k).ne_zero
      exact fun h ↦ hu (Subtype.ext h)
    exact hη_ne hβ
  have hτ_η : τ ((((kummerUnit p hp3 k : 𝓞 Kp) : Kp) : K)) =
      (((kummerUnit p hp3 k : 𝓞 Kp) : Kp) : K) := by
    have hmem := ((kummerUnit p hp3 k : 𝓞 Kp) : Kp).property
    rw [IntermediateField.mem_fixedField_iff] at hmem
    exact hmem τ (Subgroup.mem_zpowers τ)
  have hratio_pow : (τ β / β) ^ p = 1 := by
    rw [div_pow, ← map_pow, ← hβ, hτ_η, div_self (by rw [hβ]; exact pow_ne_zero p hβ_ne)]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, τ β / β = ζ ^ r := by
    obtain ⟨j, _, hj⟩ := hζ.eq_pow_of_pow_eq_one hratio_pow
    exact ⟨j, hj.symm⟩
  have hτ_ζ : τ ζ = ζ ^ (p - 1) := by
    have h := galEquivZMod_apply_of_pow_eq p K τ hζ.pow_eq_one
    have hcast : ((galEquivZMod p K τ : ZMod p).val) = p - 1 := by
      have heq : galEquivZMod p K τ = -1 := by
        dsimp only [K, τ]
        rw [cyclotomicComplexConj_eq]
        exact MulEquiv.apply_symm_apply _ _
      have : Fact (1 < p) := ⟨by omega⟩
      simp [heq, Units.val_neg, ZMod.neg_val, ZMod.val_one]
    simpa [ζ, hcast] using h
  let s : ℕ := ((p + 1) / 2) * r
  let α : K := ζ ^ s * β
  have hα_pow : α ^ p = (((kummerUnit p hp3 k : 𝓞 Kp) : Kp) : K) := by
    dsimp only [α]
    rw [mul_pow, ← pow_mul, mul_comm s p, pow_mul, hζ.pow_eq_one, one_pow, one_mul, hβ]
  have hτα : τ α = α := by
    dsimp only [α]
    have hτβ : τ β = ζ ^ r * β := (div_eq_iff hβ_ne).mp hr
    rw [map_mul, map_pow, hτ_ζ, hτβ, ← pow_mul, ← mul_assoc, ← pow_add]
    congr 1
    have hmod : ((p - 1) * s + r : ℕ) ≡ s [MOD p] := by
      rw [Nat.ModEq]
      have hmul : (p - 1) * s + r = s + p * (((p - 1) / 2) * r) := by
        dsimp only [s]
        rcases hp.out.odd_of_ne_two (by omega) with ⟨t, ht⟩
        have h1 : (p + 1) / 2 = t + 1 := by omega
        have h2 : (p - 1) / 2 = t := by omega
        have h3 : p - 1 = 2 * t := by omega
        rw [h1, h2, h3, ht]; ring
      rw [hmul, Nat.add_mul_mod_self_left]
    exact pow_eq_pow_of_modEq hmod hζ.pow_eq_one
  have hα_mem : α ∈ Kp := by
    rw [IntermediateField.mem_fixedField_iff]
    rintro σ hσ
    rw [Subgroup.mem_zpowers_iff] at hσ
    obtain ⟨n, rfl⟩ := hσ
    induction n with
    | zero => simp
    | succ n ih => rw [_root_.zpow_add_one, AlgEquiv.mul_apply, hτα, ih]
    | pred n ih =>
      have hinv : τ⁻¹ α = α := by
        apply τ.injective; change (τ * τ⁻¹) α = τ α; rw [mul_inv_cancel, hτα]; rfl
      rw [_root_.zpow_sub_one, AlgEquiv.mul_apply, hinv, ih]
  -- Step 2: `α` and `α⁻¹` are integral over `ℤ`, giving a unit `u ∈ (𝓞 K⁺)ˣ` with `u^p = η_k`.
  let αKp : Kp := ⟨α, hα_mem⟩
  have hαKp_pow : αKp ^ p = ((kummerUnit p hp3 k : 𝓞 Kp) : Kp) := Subtype.ext hα_pow
  have hα_int : IsIntegral ℤ αKp :=
    IsIntegral.of_pow hp.out.pos (hαKp_pow ▸ (kummerUnit p hp3 k : 𝓞 Kp).property)
  have hα_inv_int : IsIntegral ℤ αKp⁻¹ := by
    have hpow_inv : (αKp⁻¹) ^ p = ((((kummerUnit p hp3 k)⁻¹ : (𝓞 Kp)ˣ) : 𝓞 Kp) : Kp) := by
      rw [inv_pow, hαKp_pow]
      have h1 : ((kummerUnit p hp3 k : 𝓞 Kp) : Kp) *
          ((((kummerUnit p hp3 k)⁻¹ : (𝓞 Kp)ˣ) : 𝓞 Kp) : Kp) = 1 := by
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      exact (eq_inv_of_mul_eq_one_right h1).symm
    exact IsIntegral.of_pow hp.out.pos
      (hpow_inv ▸ (((kummerUnit p hp3 k)⁻¹ : (𝓞 Kp)ˣ) : 𝓞 Kp).property)
  have hαKp_ne : αKp ≠ 0 := fun h ↦ hβ_ne (by
    have h0 : α = 0 := congrArg Subtype.val h
    have h1 := congrArg (· ^ p) h0
    rw [zero_pow hp.out.ne_zero, hα_pow, hβ] at h1
    exact eq_zero_of_pow_eq_zero h1)
  let u : (𝓞 Kp)ˣ :=
    ⟨⟨αKp, hα_int⟩, ⟨αKp⁻¹, hα_inv_int⟩,
      NumberField.RingOfIntegers.coe_injective (mul_inv_cancel₀ hαKp_ne),
      NumberField.RingOfIntegers.coe_injective (inv_mul_cancel₀ hαKp_ne)⟩
  have hu_pow : u ^ p = kummerUnit p hp3 k := by
    apply Units.ext
    apply NumberField.RingOfIntegers.coe_injective
    exact hαKp_pow
  -- Step 3: Show `QuotientGroup.mk u` is a nontrivial element of the `ω_p^k`-eigenspace.
  let qU : (𝓞 Kp)ˣ ⧸ cyclotomicUnitSubgroup p hp3 := QuotientGroup.mk u
  have hqU_ne : qU ≠ 1 := by
    intro h1
    have hu_mem : u ∈ cyclotomicUnitSubgroup p hp3 := (QuotientGroup.eq_one_iff u).mp h1
    exact kummerUnit_not_pow_cyclotomic hp3 hp5 hk_even hk_ge hk_le u hu_mem hu_pow.symm
  have hqU_pow : qU ^ (p ^ 1) = 1 := by
    rw [pow_one]
    change QuotientGroup.mk (u ^ p) = (1 : (𝓞 Kp)ˣ ⧸ cyclotomicUnitSubgroup p hp3)
    rw [QuotientGroup.eq_one_iff, hu_pow]
    exact kummerUnit_mem_cyclotomicUnitSubgroup hp3 k
  have hqU_mem : qU ∈ realGalEigenspace p hp3 (realUnitQuotAction p hp3) (k / 2) := by
    rw [mem_realGalEigenspace_iff_of_pow_eq_one hp3 le_rfl hqU_pow]
    intro σKp
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective K σKp
    obtain ⟨c, hc, hgal⟩ := kummerUnit_gal_eigenspace hp3 (by omega : k ≤ p - 1) σ
    let e := ((galEquivZMod p K σ : ZMod p) ^ k).val
    let actσ : (𝓞 Kp)ˣ →* (𝓞 Kp)ˣ :=
      Units.map (MulSemiringAction.toRingEquiv Gal(Kp/ℚ) (𝓞 Kp)
        (AlgEquiv.restrictNormalHom Kp σ)).toRingHom
    have hdiff_pow : (actσ u * (u ^ e)⁻¹ * c⁻¹) ^ p = 1 := by
      rw [mul_pow, mul_pow, ← map_pow, hu_pow, inv_pow, ← pow_mul, mul_comm e p, pow_mul, hu_pow,
        inv_pow]
      change actσ (kummerUnit p hp3 k) * _ * _ = 1
      rw [hgal]
      calc kummerUnit p hp3 k ^ e * c ^ p * (kummerUnit p hp3 k ^ e)⁻¹ * (c ^ p)⁻¹
          = (kummerUnit p hp3 k ^ e * (kummerUnit p hp3 k ^ e)⁻¹) * (c ^ p * (c ^ p)⁻¹) := by
            ac_rfl
        _ = 1 := by rw [mul_inv_cancel, mul_inv_cancel, mul_one]
    -- The only `p`-th root of unity in `(𝓞 K⁺)ˣ` is `1` since `torsionOrder K⁺ = 2` and `p` is odd.
    have hdiff_one : actσ u * (u ^ e)⁻¹ * c⁻¹ = 1 := by
      let z := actσ u * (u ^ e)⁻¹ * c⁻¹
      have hz_tor : z ∈ NumberField.Units.torsion Kp := by
        rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
        exact ⟨p, hp.out.pos, hdiff_pow⟩
      have hz2 : z ^ 2 = 1 := by
        let _ : Fintype (NumberField.Units.torsion Kp) := Fintype.ofFinite _
        have hcard : Fintype.card (NumberField.Units.torsion Kp) = 2 := by
          simpa [NumberField.Units.torsionOrder, Nat.card_eq_fintype_card] using
            torsionOrder_realCyclotomicField (p := p)
        have hsub : (⟨z, hz_tor⟩ : NumberField.Units.torsion Kp) ^ 2 = 1 := by
          rw [← hcard]; exact pow_card_eq_one
        exact congrArg Subtype.val hsub
      have hcop : Nat.Coprime p 2 := hp.out.coprime_iff_not_dvd.mpr (by
        intro hdvd; have := Nat.le_of_dvd (by decide) hdvd; omega)
      have hord : orderOf z = 1 :=
        Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one hdiff_pow)
          (orderOf_dvd_of_pow_eq_one hz2)
      exact orderOf_eq_one_iff.mp hord
    have hact_u : actσ u = u ^ e * c := by
      have h1 : actσ u * (u ^ e)⁻¹ = c := mul_inv_eq_one.mp hdiff_one
      calc actσ u = (actσ u * (u ^ e)⁻¹) * u ^ e := by rw [mul_assoc, inv_mul_cancel, mul_one]
        _ = u ^ e * c := by rw [h1, mul_comm]
    rw [realUnitQuotAction_mk]
    change QuotientGroup.mk (actσ u) = _
    rw [hact_u, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff c).mpr hc, mul_one,
      QuotientGroup.mk_pow]
    -- Match the exponent `e = ((a : ZMod p)^k).val` with `(galRealTeichmullerSq p 1 ...)^(k/2)`.
    have hexp_eq :
        (((galRealTeichmullerSq p 1 hp3 (AlgEquiv.restrictNormalHom Kp σ)) ^ (k / 2) :
            (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1)).val = e := by
      rw [galRealTeichmullerSq_restrictNormal, ← pow_mul,
        show 2 * (k / 2) = k by rcases hk_even with ⟨t, rfl⟩; omega]
      have hdvd1 : p ∣ p ^ 1 := by simp
      have hmod :
          ZMod.castHom hdvd1 (ZMod p)
            ((teichmullerModPow p 1 (galEquivZMod p K σ) ^ k : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1)) =
          (galEquivZMod p K σ : ZMod p) ^ k := by
        have h1 := teichmullerModPow_mod_p (p := p) (N := 1) le_rfl (galEquivZMod p K σ)
        simpa [Units.val_pow_eq_pow_val, map_pow] using congrArg (· ^ k) h1
      have hcast_eq :
          (((teichmullerModPow p 1 (galEquivZMod p K σ) ^ k : (ZMod (p ^ 1))ˣ) :
              ZMod (p ^ 1)).val : ZMod p) =
          (galEquivZMod p K σ : ZMod p) ^ k := by
        rw [← hmod]
        have h1 : ZMod.castHom hdvd1 (ZMod p)
            ((teichmullerModPow p 1 (galEquivZMod p K σ) ^ k : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1)) =
            (((teichmullerModPow p 1 (galEquivZMod p K σ) ^ k : (ZMod (p ^ 1))ˣ) :
              ZMod (p ^ 1)).val : ZMod p) := by
          conv_lhs =>
            rw [← ZMod.natCast_zmod_val ((teichmullerModPow p 1 (galEquivZMod p K σ) ^ k :
              (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1)), map_natCast]
        exact h1.symm
      have hlt : ((teichmullerModPow p 1 (galEquivZMod p K σ) ^ k : (ZMod (p ^ 1))ˣ) :
          ZMod (p ^ 1)).val < p := by
        simpa [pow_one] using ZMod.val_lt
          ((teichmullerModPow p 1 (galEquivZMod p K σ) ^ k : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1))
      dsimp only [e]
      rw [← hcast_eq, ZMod.val_natCast_of_lt hlt]
    rw [hexp_eq]
  exact ⟨⟨⟨qU, hqU_mem⟩, 1, fun h ↦ hqU_ne (congrArg Subtype.val h)⟩⟩

end Iwasawa
