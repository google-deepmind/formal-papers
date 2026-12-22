module

public import PaperLib.Algebra.OreExtension.Division
public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.Algebra.Algebra.OuterAut
public import TauCeti.Algebra.CentralSimple.Degree
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import Mathlib.Tactic.NormNum.Prime
import TauCeti.Algebra.CentralSimple.SkolemNoether

/-!
# Inner Order, Generalized Cyclic Central Simple Algebras, and Prime-Degree Division Criteria

This module develops inner automorphisms and inner order of ring automorphisms, generalized cyclic
central simple algebras `S[t; σ] / (t^m - a)`, and the prime-degree division criterion (repaired
Jacobson's theorem in the left-polynomial convention `t * s = σ(s) * t`):

1. **Inner ring automorphisms and inner order**: `RingEquiv.IsInner`, `RingEquiv.innerRingAut`, and
   `RingEquiv.innerOrder` (the order of `σ` in `RingAut S ⧸ innerRingAut S`).
2. **Skolem–Noether center order theorem**: `TauCeti.Algebra.centerRestrict`,
   `isInner_pow_iff_forall_center`, `innerOrder_eq_orderOf_center`, and the Artin fixed-field
   consequence `finrank_eq_innerOrder_of_fixed_center`.
3. **Generalized cyclic algebras**: `TauCeti.Algebra.GeneralizedCyclicAlgebra σ m a`, its universal
   property `lift`, free left `S`-basis `{1, t, ..., t^{m-1}}`, dimensions `m * finrank C S` over
   `C` and `m ^ 2 * finrank C S` over `F`, simplicity, centrality, and degree `m * deg C S`.
4. **Prime-degree division criterion**: `isDivision_generalizedCyclicAlgebra_iff_of_prime` showing
   that for prime `q` and a finite-dimensional central division `C`-algebra `A`, `(A, σ, a)` is a
   division ring iff `a` is not a Lam–Leroy skew `q`-th power `normPower σ.toAlgHom 0 b q`.
5. **Concrete witnesses**: complex conjugation on `ℂ` has inner order `2`, while
   `ℂ[t; conj] / (t^2 + 1)` is a division algebra over `ℝ` and `ℂ[t; conj] / (t^2 - 1)` is split.
-/

public section

/-! ### 1. Inner ring automorphisms and inner order -/

namespace RingEquiv

section InnerSemiring

variable {S : Type*} [Semiring S]

/-- A ring automorphism `σ : S ≃+* S` is *inner* if `σ x = u * x * u⁻¹` for some `u : Sˣ`. -/
def IsInner (σ : S ≃+* S) : Prop :=
  ∃ u : Sˣ, ∀ x : S, σ x = (u : S) * x * (↑u⁻¹ : S)

/-- Characterization of `RingEquiv.IsInner`. -/
theorem isInner_iff (σ : S ≃+* S) :
    σ.IsInner ↔ ∃ u : Sˣ, ∀ x : S, σ x = (u : S) * x * (↑u⁻¹ : S) := Iff.rfl

/-- The identity automorphism `1 : S ≃+* S` is inner. -/
theorem isInner_one : (1 : S ≃+* S).IsInner := ⟨1, fun x ↦ by simp⟩

/-- `RingEquiv.refl S` is inner. -/
theorem isInner_refl : (RingEquiv.refl S).IsInner := isInner_one

/-- Composition of inner ring automorphisms is inner. -/
theorem IsInner.mul {σ τ : S ≃+* S} (hσ : σ.IsInner) (hτ : τ.IsInner) : (σ * τ).IsInner := by
  obtain ⟨u, hu⟩ := hσ; obtain ⟨v, hv⟩ := hτ
  exact ⟨u * v, fun x ↦ by
    simp only [RingAut.mul_apply, hv, hu, Units.val_mul, mul_inv_rev, mul_assoc]⟩

/-- The inverse of an inner ring automorphism is inner. -/
theorem IsInner.inv {σ : S ≃+* S} (hσ : σ.IsInner) : σ⁻¹.IsInner := by
  obtain ⟨u, hu⟩ := hσ
  refine ⟨u⁻¹, fun x ↦ σ.injective ?_⟩
  rw [RingAut.inv_apply, σ.apply_symm_apply, hu, inv_inv, ← mul_assoc, ← mul_assoc, Units.mul_inv,
    one_mul, mul_assoc, Units.mul_inv, mul_one]

/-- Every natural power of an inner ring automorphism is inner. -/
theorem IsInner.pow {σ : S ≃+* S} (hσ : σ.IsInner) (n : ℕ) : (σ ^ n).IsInner := by
  induction n with
  | zero => simpa only [pow_zero] using isInner_one
  | succ _ ih => simpa only [pow_succ] using ih.mul hσ

/-- Conjugating an inner ring automorphism by any ring automorphism is inner. -/
theorem IsInner.conj {σ : S ≃+* S} (hσ : σ.IsInner) (τ : S ≃+* S) : (τ * σ * τ⁻¹).IsInner := by
  obtain ⟨u, hu⟩ := hσ
  refine ⟨Units.map τ.toMonoidHom u, fun x ↦ ?_⟩
  simp only [RingAut.mul_apply, RingAut.inv_apply, hu, map_mul, τ.apply_symm_apply, ← map_inv,
    Units.coe_map]
  rfl

/-- An `R`-algebra automorphism is inner as a ring automorphism iff it lies in
`TauCeti.innerAlgAut R S`. -/
theorem isInner_toRingEquiv_iff_mem_innerAlgAut {R : Type*} [CommSemiring R] [Algebra R S]
    (φ : S ≃ₐ[R] S) : φ.toRingEquiv.IsInner ↔ φ ∈ TauCeti.innerAlgAut R S :=
  (TauCeti.mem_innerAlgAut_iff R S φ).symm

/-- Over a commutative semiring, a ring automorphism is inner iff it is the identity. -/
theorem isInner_iff_eq_one_of_comm {C : Type*} [CommSemiring C] (σ : C ≃+* C) :
    σ.IsInner ↔ σ = 1 :=
  ⟨fun ⟨u, hu⟩ ↦ RingEquiv.ext fun x ↦ by
    rw [hu x, mul_comm (u : C) x, mul_assoc, Units.mul_inv, mul_one, RingAut.one_apply],
   fun h ↦ h ▸ isInner_one⟩

variable (S)

/-- The normal subgroup of inner ring automorphisms in `RingAut S = (S ≃+* S)`. -/
def innerRingAut : Subgroup (RingAut S) where
  carrier := {σ | σ.IsInner}
  mul_mem' := IsInner.mul
  one_mem' := isInner_one
  inv_mem' := IsInner.inv

@[simp, grind =]
theorem mem_innerRingAut_iff {σ : S ≃+* S} : σ ∈ innerRingAut S ↔ σ.IsInner := Iff.rfl

/-- `RingEquiv.innerRingAut S` is a normal subgroup of `RingAut S`. -/
instance instNormalInnerRingAut : (innerRingAut S).Normal where
  conj_mem _ hσ τ := hσ.conj τ

variable {S}

/-- The *inner order* of `σ : S ≃+* S`: the least positive `m` with `(σ ^ m).IsInner`, or `0` if
none exists, defined as the order of `σ` in `RingAut S ⧸ innerRingAut S`. -/
noncomputable def innerOrder (σ : S ≃+* S) : ℕ :=
  orderOf (QuotientGroup.mk (s := innerRingAut S) σ)

/-- Explicit definition of `RingEquiv.innerOrder`. -/
theorem innerOrder_def (σ : S ≃+* S) :
    σ.innerOrder = orderOf (QuotientGroup.mk (s := innerRingAut S) σ) := by rfl

private theorem mk_innerRingAut_pow_eq_one_iff (σ : S ≃+* S) (n : ℕ) :
    (QuotientGroup.mk (s := innerRingAut S) σ) ^ n = 1 ↔ (σ ^ n).IsInner := by
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_innerRingAut_iff]

/-- Raising `σ` to its inner order always produces an inner automorphism. -/
theorem pow_innerOrder_isInner (σ : S ≃+* S) : (σ ^ σ.innerOrder).IsInner :=
  (mk_innerRingAut_pow_eq_one_iff σ σ.innerOrder).mp (pow_orderOf_eq_one _)

/-- If `σ ^ n` is inner, then `σ.innerOrder` divides `n`. -/
theorem innerOrder_dvd_of_isInner {σ : S ≃+* S} {n : ℕ} (h : (σ ^ n).IsInner) :
    σ.innerOrder ∣ n :=
  orderOf_dvd_of_pow_eq_one ((mk_innerRingAut_pow_eq_one_iff σ n).mpr h)

/-- For `0 < m`, `σ.innerOrder = m` iff `σ ^ m` is inner and no strictly smaller positive power
`σ ^ k` is inner. -/
theorem innerOrder_eq_iff {σ : S ≃+* S} {m : ℕ} (hm : 0 < m) :
    σ.innerOrder = m ↔ (σ ^ m).IsInner ∧ ∀ k, 0 < k → k < m → ¬ (σ ^ k).IsInner := by
  rw [innerOrder_def, orderOf_eq_iff hm, mk_innerRingAut_pow_eq_one_iff]
  exact and_congr Iff.rfl
    ⟨fun h k hk0 hkm hk ↦ h k hkm hk0 ((mk_innerRingAut_pow_eq_one_iff σ k).mpr hk),
     fun h k hkm hk0 hk ↦ h k hk0 hkm ((mk_innerRingAut_pow_eq_one_iff σ k).mp hk)⟩

@[simp, grind =]
theorem innerOrder_eq_one_iff {σ : S ≃+* S} : σ.innerOrder = 1 ↔ σ.IsInner := by
  rw [innerOrder_def, orderOf_eq_one_iff, QuotientGroup.eq_one_iff, mem_innerRingAut_iff]

theorem innerOrder_eq_zero_iff {σ : S ≃+* S} :
    σ.innerOrder = 0 ↔ ∀ m, 0 < m → ¬ (σ ^ m).IsInner := by
  rw [innerOrder_def, orderOf_eq_zero_iff']
  exact forall_congr' fun m ↦ imp_congr_right fun _ ↦
    not_congr (mk_innerRingAut_pow_eq_one_iff σ m)

theorem innerOrder_pos_iff {σ : S ≃+* S} :
    0 < σ.innerOrder ↔ ∃ m, 0 < m ∧ (σ ^ m).IsInner := by
  rw [Nat.pos_iff_ne_zero, ne_eq, innerOrder_eq_zero_iff]; push Not; rfl

end InnerSemiring

end RingEquiv

/-! ### 2. Skolem–Noether center restriction and center order theorem -/

namespace TauCeti.Algebra

section CenterRestrict

variable (C : Type*) {S : Type*} [Field C] [Ring S] [Algebra C S]
  [Algebra.IsCentral C S] [Nontrivial S]

omit [Nontrivial S] in
private theorem exists_algebraMap_eq_of_ringEquiv (σ : S ≃+* S) (c : C) :
    ∃ c' : C, algebraMap C S c' = σ (algebraMap C S c) := by
  have hmem : σ (algebraMap C S c) ∈ Subalgebra.center C S := by
    rw [Subalgebra.mem_center_iff]
    intro y
    simpa only [map_mul, σ.apply_symm_apply] using congrArg σ (Algebra.commutes c (σ.symm y)).symm
  rwa [Algebra.IsCentral.center_eq_bot, Algebra.mem_bot] at hmem

/-- Restriction of a ring automorphism `σ : S ≃+* S` of a nontrivial central `C`-algebra `S`
over a field `C` to a ring automorphism `C ≃+* C` of its center. -/
noncomputable def centerRestrict (σ : S ≃+* S) : C ≃+* C :=
  let fwd : C → C := fun c ↦ (exists_algebraMap_eq_of_ringEquiv C σ c).choose
  let bwd : C → C := fun c ↦ (exists_algebraMap_eq_of_ringEquiv C σ.symm c).choose
  have hfwd : ∀ c, algebraMap C S (fwd c) = σ (algebraMap C S c) :=
    fun c ↦ (exists_algebraMap_eq_of_ringEquiv C σ c).choose_spec
  have hbwd : ∀ c, algebraMap C S (bwd c) = σ.symm (algebraMap C S c) :=
    fun c ↦ (exists_algebraMap_eq_of_ringEquiv C σ.symm c).choose_spec
  have hinj : Function.Injective (algebraMap C S) := (algebraMap C S).injective
  { toFun := fwd, invFun := bwd
    left_inv := fun c ↦ hinj <| by rw [hbwd, hfwd, σ.symm_apply_apply]
    right_inv := fun c ↦ hinj <| by rw [hfwd, hbwd, σ.apply_symm_apply]
    map_mul' := fun x y ↦ hinj <| by rw [map_mul, hfwd, hfwd, hfwd, map_mul, map_mul]
    map_add' := fun x y ↦ hinj <| by rw [map_add, hfwd, hfwd, hfwd, map_add, map_add] }

@[simp, grind =]
theorem algebraMap_centerRestrict (σ : S ≃+* S) (c : C) :
    algebraMap C S (centerRestrict C σ c) = σ (algebraMap C S c) :=
  (exists_algebraMap_eq_of_ringEquiv C σ c).choose_spec

theorem centerRestrict_eq_iff (σ : S ≃+* S) (c c' : C) :
    centerRestrict C σ c = c' ↔ σ (algebraMap C S c) = algebraMap C S c' :=
  ⟨fun h ↦ h ▸ (algebraMap_centerRestrict C σ c).symm,
   fun h ↦ (algebraMap C S).injective ((algebraMap_centerRestrict C σ c).trans h)⟩

@[simp, grind =]
theorem centerRestrict_one : centerRestrict C (1 : S ≃+* S) = 1 :=
  RingEquiv.ext fun c ↦ (centerRestrict_eq_iff C 1 c c).mpr rfl

@[simp, grind =]
theorem centerRestrict_mul (σ τ : S ≃+* S) :
    centerRestrict C (σ * τ) = centerRestrict C σ * centerRestrict C τ :=
  RingEquiv.ext fun c ↦ (centerRestrict_eq_iff C (σ * τ) c _).mpr <| by
    rw [RingAut.mul_apply, RingAut.mul_apply, algebraMap_centerRestrict, algebraMap_centerRestrict]

variable (S) in
/-- Restriction to the center packaged as a group homomorphism `RingAut S →* RingAut C`. -/
noncomputable def centerRestrictMonoidHom : RingAut S →* RingAut C where
  toFun := centerRestrict C
  map_one' := centerRestrict_one C
  map_mul' := centerRestrict_mul C

@[simp, grind =]
theorem centerRestrictMonoidHom_apply (σ : S ≃+* S) :
    centerRestrictMonoidHom C S σ = centerRestrict C σ := by rfl

/-- Action of powers of `centerRestrict C σ` on `C` matches iteration of `σ` on `algebraMap C S`. -/
theorem algebraMap_centerRestrict_pow (σ : S ≃+* S) (k : ℕ) (c : C) :
    algebraMap C S ((centerRestrict C σ ^ k) c) = σ^[k] (algebraMap C S c) := by
  have hpow : centerRestrict C (σ ^ k) = centerRestrict C σ ^ k :=
    map_pow (centerRestrictMonoidHom C S) σ k
  rw [← hpow, algebraMap_centerRestrict, RingAut.coe_pow]

/-- Every inner ring automorphism restricts to the identity on the center `C`. -/
theorem centerRestrict_eq_one_of_isInner {σ : S ≃+* S} (hσ : σ.IsInner) :
    centerRestrict C σ = 1 := by
  obtain ⟨u, hu⟩ := hσ
  refine RingEquiv.ext fun c ↦ (centerRestrict_eq_iff C σ c c).mpr ?_
  rw [hu, ← Algebra.commutes c (u : S), mul_assoc, Units.mul_inv, mul_one]

end CenterRestrict

section SkolemNoetherOrder

variable (C : Type*) {S : Type*} [Field C] [Ring S] [Algebra C S]
  [Algebra.IsCentral C S] [IsSimpleRing S] [FiniteDimensional C S]

/-- **Skolem–Noether criterion for innerness**: a ring automorphism `σ : S ≃+* S` of a
finite-dimensional central simple `C`-algebra `S` is inner iff it fixes `C` pointwise. -/
theorem isInner_iff_forall_center (σ : S ≃+* S) :
    σ.IsInner ↔ ∀ c : C, σ (algebraMap C S c) = algebraMap C S c :=
  ⟨fun hσ c ↦ by
    rw [← algebraMap_centerRestrict C σ c, centerRestrict_eq_one_of_isInner C hσ,
      RingAut.one_apply],
   fun hfix ↦ TauCeti.exists_unit_conj_of_algEquiv C (AlgEquiv.ofCommutes σ hfix)⟩

/-- **Skolem–Noether criterion for inner powers**: `(σ ^ k).IsInner` holds iff `σ^[k]` fixes `C`
pointwise. -/
theorem isInner_pow_iff_forall_center (σ : S ≃+* S) (k : ℕ) :
    (σ ^ k).IsInner ↔ ∀ c : C, σ^[k] (algebraMap C S c) = algebraMap C S c := by
  rw [isInner_iff_forall_center C (σ ^ k)]; simp only [RingAut.coe_pow]

/-- **Skolem–Noether center order theorem**: the inner order of `σ : S ≃+* S` equals the exact
order of its restriction `centerRestrict C σ` to `C`. -/
theorem innerOrder_eq_orderOf_center (σ : S ≃+* S) :
    σ.innerOrder = orderOf (centerRestrict C σ) := by
  have hiff : ∀ n : ℕ, (σ ^ n).IsInner ↔ centerRestrict C σ ^ n = 1 := fun n ↦ by
    rw [isInner_pow_iff_forall_center C σ n, RingEquiv.ext_iff]
    exact forall_congr' fun c ↦ by
      rw [RingAut.one_apply, ← algebraMap_centerRestrict_pow C σ n c,
        (algebraMap C S).injective.eq_iff]
  by_cases hpos : 0 < orderOf (centerRestrict C σ)
  · rw [RingEquiv.innerOrder_eq_iff hpos]
    exact ⟨(hiff _).mpr (pow_orderOf_eq_one _), fun k hk_pos hk_lt hk_inn ↦
      absurd ((hiff k).mp hk_inn) (pow_ne_one_of_lt_orderOf hk_pos.ne' hk_lt)⟩
  · have h0 : orderOf (centerRestrict C σ) = 0 := Nat.eq_zero_of_not_pos hpos
    rw [h0, RingEquiv.innerOrder_eq_zero_iff]
    intro m hm_pos hm_inn
    have hdvd : orderOf (centerRestrict C σ) ∣ m := orderOf_dvd_of_pow_eq_one ((hiff m).mp hm_inn)
    rw [h0, zero_dvd_iff] at hdvd; exact hm_pos.ne' hdvd

/-- When `F = C ∩ Fix(σ)` and `σ : S ≃ₐ[F] S` has finite positive inner order `m`, the center `C`
is finite-dimensional over `F` of degree `Module.finrank F C = m`. -/
theorem finrank_eq_innerOrder_of_fixed_center {F : Type*} [Field F] [Algebra F C] [Algebra F S]
    (σ : S ≃ₐ[F] S)
    (hfix : ∀ c : C, σ (algebraMap C S c) = algebraMap C S c ↔ c ∈ Set.range (algebraMap F C))
    {m : ℕ} (hm : 0 < m) (hord : σ.toRingEquiv.innerOrder = m) :
    FiniteDimensional F C ∧ Module.finrank F C = m := by
  let τ : C ≃+* C := centerRestrict C σ.toRingEquiv
  have hτ_ord : orderOf τ = m := by rw [← innerOrder_eq_orderOf_center C σ.toRingEquiv, hord]
  have hτ_fin : IsOfFinOrder τ := orderOf_pos_iff.mp (hτ_ord ▸ hm)
  let G := Subgroup.zpowers τ
  let _ : Fintype G := Fintype.ofEquiv (Fin (orderOf τ)) (finEquivZPowers hτ_fin)
  let _ : MulSemiringAction G C :=
    { smul := fun g c ↦ g.val c, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl
      smul_zero := fun g ↦ map_zero g.val, smul_add := fun g ↦ map_add g.val
      smul_one := fun g ↦ map_one g.val, smul_mul := fun g ↦ map_mul g.val }
  have _ : FaithfulSMul G C := ⟨fun h ↦ Subtype.ext (RingEquiv.ext fun c ↦ h c)⟩
  have hsub_eq : ∀ c : C, c ∈ FixedPoints.subfield G C ↔ c ∈ Set.range (algebraMap F C) := by
    intro c; rw [← hfix c]
    have hτc : σ (algebraMap C S c) = algebraMap C S c ↔ τ c = c := by
      change σ.toRingEquiv (algebraMap C S c) = algebraMap C S c ↔ τ c = c
      rw [← algebraMap_centerRestrict C σ.toRingEquiv c, (algebraMap C S).injective.eq_iff]
    rw [hτc]
    refine ⟨fun hc ↦ hc ⟨τ, Subgroup.mem_zpowers τ⟩, fun hc ⟨g, hg⟩ ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    change (τ ^ k) c = c; clear hg
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add_one, RingAut.mul_apply, hc, ih]
    | pred n ih =>
      have hinv : τ⁻¹ c = c := τ.injective (by rw [RingAut.inv_apply, τ.apply_symm_apply, hc])
      rw [zpow_sub_one, RingAut.mul_apply, hinv, ih]
  let fF : F →+* FixedPoints.subfield G C :=
    { toFun := fun r ↦ ⟨algebraMap F C r, (hsub_eq _).mpr ⟨r, rfl⟩⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun x y ↦ Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _), map_add' := fun x y ↦ Subtype.ext (map_add _ x y) }
  let eF : F ≃+* FixedPoints.subfield G C :=
    RingEquiv.ofBijective fF ⟨fun x y h ↦ (algebraMap F C).injective (congrArg Subtype.val h),
      fun ⟨c, hc⟩ ↦ let ⟨r, hr⟩ := (hsub_eq c).mp hc; ⟨r, Subtype.ext hr⟩⟩
  let b := Module.Free.chooseBasis (FixedPoints.subfield G C) C
  have _ : Finite (Module.Free.ChooseBasisIndex (FixedPoints.subfield G C) C) :=
    Module.Finite.finite_basis b
  let bF : Module.Basis (Module.Free.ChooseBasisIndex (FixedPoints.subfield G C) C) F C :=
    Module.Basis.ofRepr
      { toFun := fun c ↦ (b.repr c).mapRange eF.symm (map_zero _)
        invFun := fun f ↦ b.repr.symm (f.mapRange eF (map_zero _))
        left_inv := fun c ↦ by
          dsimp only
          have h : ((b.repr c).mapRange eF.symm (map_zero _)).mapRange eF (map_zero _) =
              b.repr c := by ext i; simp
          rw [h, LinearEquiv.symm_apply_apply]
        right_inv := fun f ↦ by ext i; simp
        map_add' := fun x y ↦ by ext i; simp
        map_smul' := fun r x ↦ by
          ext i
          have hsmul : r • x = eF r • x := by rw [Algebra.smul_def]; rfl
          change eF.symm (b.repr (r • x) i) = r * eF.symm (b.repr x i)
          rw [hsmul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul,
            RingEquiv.symm_apply_apply] }
  exact ⟨Module.Finite.of_basis bF, by
    rw [Module.finrank_eq_nat_card_basis bF, ← Module.finrank_eq_nat_card_basis b,
      FixedPoints.finrank_eq_card G C, Fintype.card_congr (finEquivZPowers hτ_fin).symm,
      Fintype.card_fin, hτ_ord]⟩

end SkolemNoetherOrder

/-! ### 3. Generalized cyclic algebras `S[t; σ] / (t^m - a)` -/

section GeneralizedCyclicDef

open TauCeti.OreExtension

private theorem finrank_pi_const {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Fintype ι] [Nonempty ι] :
    Module.finrank K (ι → M) = Fintype.card ι * Module.finrank K M := by
  by_cases hfin : FiniteDimensional K M
  · have : ∀ _ : ι, Module.Finite K M := fun _ ↦ hfin
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  · have hnf : ¬ FiniteDimensional K (ι → M) := fun h ↦ hfin <|
      Module.Finite.of_surjective
        (LinearMap.proj (R := K) (φ := fun _ : ι ↦ M) (Classical.arbitrary ι))
        (fun m ↦ ⟨fun _ ↦ m, rfl⟩)
    rw [Module.finrank_of_not_finite hnf, Module.finrank_of_not_finite hfin, mul_zero]

private theorem natDegree_sum_monomial_lt {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    {σ : A →ₐ[R] A} {n : ℕ} (hn : 0 < n) (c : Fin n → A) :
    (∑ i : Fin n, monomial (σ := σ) (δ := 0) (i : ℕ) (c i)).natDegree < n := by
  classical
  have aux : ∀ s : Finset (Fin n),
      (∑ i ∈ s, monomial (σ := σ) (δ := 0) (i : ℕ) (c i)).natDegree < n := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using hn
    | insert x s hx ih =>
      rw [Finset.sum_insert hx]
      exact (natDegree_add_le _ _).trans_lt
        (max_lt ((natDegree_monomial_le (x : ℕ) (c x)).trans_lt x.isLt) ih)
  exact aux Finset.univ

private theorem coeff_sum_monomial {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    {σ : A →ₐ[R] A} {n : ℕ} (c : Fin n → A) (i : Fin n) :
    coeff (∑ j : Fin n, monomial (σ := σ) (δ := 0) (j : ℕ) (c j)) (i : ℕ) = c i := by
  rw [finsetSum_coeff, Finset.sum_eq_single i
    (fun j _ hji ↦ by simp [show (j : ℕ) ≠ (i : ℕ) from fun h ↦ hji (Fin.ext h)])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), coeff_monomial, ite_eq_left rfl]

private theorem eq_sum_monomial_of_eq_zero_or_natDegree_lt {R A : Type*} [CommSemiring R] [Ring A]
    [Algebra R A] {σ : A →ₐ[R] A} {n : ℕ} {r : OreExtension σ 0} (hr : r = 0 ∨ r.natDegree < n) :
    r = ∑ i : Fin n, monomial (σ := σ) (δ := 0) (i : ℕ) (coeff r (i : ℕ)) := by
  rcases hr with rfl | hlt
  · simp
  · refine OreExtension.ext fun k ↦ ?_; rw [finsetSum_coeff]
    by_cases hk : k < n
    · rw [Finset.sum_eq_single ⟨k, hk⟩
        (fun j _ hjk ↦ by simp [show (j : ℕ) ≠ k from fun h ↦ hjk (Fin.ext h)])
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem), coeff_monomial, ite_eq_left rfl]
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt (not_lt.mp hk))]
      exact (Finset.sum_eq_zero fun j _ ↦ by
        simp [ne_of_lt (lt_of_lt_of_le j.isLt (not_lt.mp hk))]).symm

variable {F S : Type*} [CommSemiring F] [Ring S] [Algebra F S]

/-- **The generalized cyclic algebra `(S, σ, a)` of degree `m`**: the quotient of the skew
polynomial Ore extension `OreExtension σ.toAlgHom 0` (with `X * C s = C (σ s) * X`) by the
two-sided ideal generated by `X ^ m - C (a : S)`. -/
abbrev GeneralizedCyclicAlgebra (σ : S ≃ₐ[F] S) (m : ℕ) (a : Sˣ) : Type _ :=
  OreExtension σ.toAlgHom 0 ⧸
    TwoSidedIdeal.span ({X ^ m - C (a : S)} : Set (OreExtension σ.toAlgHom 0))

namespace GeneralizedCyclicAlgebra

variable (σ : S ≃ₐ[F] S) (m : ℕ) (a : Sˣ)

private noncomputable abbrev relIdeal : TwoSidedIdeal (OreExtension σ.toAlgHom 0) :=
  TwoSidedIdeal.span ({X ^ m - C (a : S)} : Set (OreExtension σ.toAlgHom 0))

/-- The canonical surjective `F`-algebra quotient homomorphism
`OreExtension σ.toAlgHom 0 →ₐ[F] GeneralizedCyclicAlgebra σ m a`. -/
noncomputable def mk : OreExtension σ.toAlgHom 0 →ₐ[F] GeneralizedCyclicAlgebra σ m a :=
  Ideal.Quotient.mkₐ F (relIdeal σ m a).asIdeal

/-- Explicit evaluation of `GeneralizedCyclicAlgebra.mk`. -/
theorem mk_def (p : OreExtension σ.toAlgHom 0) :
    mk σ m a p = TwoSidedIdeal.Quotient.mk
      (TwoSidedIdeal.span ({X ^ m - C (a : S)} : Set (OreExtension σ.toAlgHom 0))) p :=
  TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk _ p

/-- `GeneralizedCyclicAlgebra.mk σ m a` is surjective. -/
theorem mk_surjective : Function.Surjective (mk σ m a) :=
  Ideal.Quotient.mkₐ_surjective F _

@[simp, grind =]
theorem mk_eq_zero_iff (p : OreExtension σ.toAlgHom 0) :
    mk σ m a p = 0 ↔
      p ∈ TwoSidedIdeal.span ({X ^ m - C (a : S)} : Set (OreExtension σ.toAlgHom 0)) := by
  rw [mk_def]; exact TwoSidedIdeal.Quotient.eq_zero_iff_mem

/-- The defining relation `X ^ m - C a` maps to `0` under `mk σ m a`. -/
theorem mk_rel : mk σ m a (X ^ m - C (a : S)) = 0 :=
  (mk_eq_zero_iff σ m a _).mpr (TwoSidedIdeal.subset_span (Set.mem_singleton _))

/-- The canonical `F`-algebra homomorphism `S →ₐ[F] GeneralizedCyclicAlgebra σ m a`. -/
noncomputable def inc : S →ₐ[F] GeneralizedCyclicAlgebra σ m a := (mk σ m a).comp CAlgHom

theorem inc_def : inc σ m a = (mk σ m a).comp CAlgHom := by rfl

@[simp, grind =]
theorem mk_C (s : S) : mk σ m a (C s) = inc σ m a s := by
  rw [inc_def, AlgHom.comp_apply, CAlgHom_eq_C]

/-- The canonical skew generator `t = mk σ m a X` of `GeneralizedCyclicAlgebra σ m a`. -/
noncomputable def gen : GeneralizedCyclicAlgebra σ m a := mk σ m a X

theorem gen_def : gen σ m a = mk σ m a X := by rfl

@[simp, grind =]
theorem mk_X : mk σ m a X = gen σ m a := by rw [gen_def]

/-- Fundamental skew commutation relation `t * inc s = inc (σ s) * t`. -/
theorem gen_mul_inc (s : S) : gen σ m a * inc σ m a s = inc σ m a (σ s) * gen σ m a := by
  rw [← mk_X, ← mk_C, ← map_mul, X_mul_C_zero, map_mul, mk_C, mk_X]; rfl

/-- Iterated skew commutation relation `t ^ k * inc s = inc ((σ ^ k) s) * t ^ k`. -/
theorem gen_pow_mul_inc (k : ℕ) (s : S) :
    gen σ m a ^ k * inc σ m a s = inc σ m a ((σ ^ k) s) * gen σ m a ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, gen_mul_inc, mul_assoc, ← pow_succ',
      pow_succ' σ n, AlgEquiv.mul_apply]

/-- Fundamental power relation `t ^ m = inc (a : S)`. -/
@[simp, grind =]
theorem gen_pow_eq : gen σ m a ^ m = inc σ m a (a : S) := by
  have h := mk_rel σ m a; rw [map_sub, map_pow, mk_X, mk_C] at h; exact sub_eq_zero.mp h

/-- For `0 < m` with `σ (a : S) = (a : S)`, the generator `gen σ m a` is a unit. -/
theorem isUnit_gen (hm : 0 < m) (ha_fix : σ (a : S) = (a : S)) : IsUnit (gen σ m a) := by
  have hmul_r : gen σ m a * (gen σ m a ^ (m - 1) * inc σ m a (↑a⁻¹ : S)) = 1 := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm, gen_pow_eq, ← map_mul, Units.mul_inv,
      map_one]
  have ha_inv_fix : σ (↑a⁻¹ : S) = (↑a⁻¹ : S) := by
    have hinv : (a : S) * σ (↑a⁻¹ : S) = 1 := by rw [← ha_fix, ← map_mul, Units.mul_inv, map_one]
    calc σ (↑a⁻¹ : S) = (↑a⁻¹ : S) * ((a : S) * σ (↑a⁻¹ : S)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (↑a⁻¹ : S) := by rw [hinv, mul_one]
  have hfix_pow : ∀ k : ℕ, (σ ^ k) (↑a⁻¹ : S) = (↑a⁻¹ : S) := fun k ↦ by
    induction k with
    | zero => simp
    | succ _ ih => rw [pow_succ', AlgEquiv.mul_apply, ih, ha_inv_fix]
  have hmul_l : (gen σ m a ^ (m - 1) * inc σ m a (↑a⁻¹ : S)) * gen σ m a = 1 := by
    rw [gen_pow_mul_inc, hfix_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel hm, gen_pow_eq,
      ← map_mul, Units.inv_mul, map_one]
  exact ⟨⟨gen σ m a, gen σ m a ^ (m - 1) * inc σ m a (↑a⁻¹ : S), hmul_r, hmul_l⟩, rfl⟩

/-- **Universal property of `GeneralizedCyclicAlgebra σ m a`**: any `F`-algebra homomorphism
`g : S →ₐ[F] B` and element `x : B` with `x * g s = g (σ s) * x` and `x ^ m = g (a : S)` descend
uniquely to an `F`-algebra homomorphism `GeneralizedCyclicAlgebra σ m a →ₐ[F] B`. -/
noncomputable def lift {B : Type*} [Ring B] [Algebra F B] (g : S →ₐ[F] B) (x : B)
    (hcomm : ∀ s : S, x * g s = g (σ s) * x) (hpow : x ^ m = g (a : S)) :
    GeneralizedCyclicAlgebra σ m a →ₐ[F] B :=
  let φ : OreExtension σ.toAlgHom 0 →ₐ[F] B := liftAlgHom g x fun s ↦ by simpa using hcomm s
  have hφ : φ (X ^ m - C (a : S)) = 0 := by simp [φ, hpow]
  Ideal.Quotient.liftₐ (relIdeal σ m a).asIdeal φ fun _ hp ↦
    (TwoSidedIdeal.mem_ker φ.toRingHom.toNonUnitalRingHom).mp <|
      (TwoSidedIdeal.span_le.mpr fun _ hq ↦
        Set.mem_singleton_iff.mp hq ▸ (TwoSidedIdeal.mem_ker _).mpr hφ) hp

@[simp, grind =]
theorem lift_mk {B : Type*} [Ring B] [Algebra F B] (g : S →ₐ[F] B) (x : B)
    (hcomm : ∀ s : S, x * g s = g (σ s) * x) (hpow : x ^ m = g (a : S))
    (p : OreExtension σ.toAlgHom 0) :
    lift σ m a g x hcomm hpow (mk σ m a p) =
      liftAlgHom g x (fun s ↦ by simpa using hcomm s) p := by
  rfl

@[simp, grind =]
theorem lift_inc {B : Type*} [Ring B] [Algebra F B] (g : S →ₐ[F] B) (x : B)
    (hcomm : ∀ s : S, x * g s = g (σ s) * x) (hpow : x ^ m = g (a : S)) (s : S) :
    lift σ m a g x hcomm hpow (inc σ m a s) = g s := by
  rw [← mk_C, lift_mk, liftAlgHom_C]

@[simp, grind =]
theorem lift_gen {B : Type*} [Ring B] [Algebra F B] (g : S →ₐ[F] B) (x : B)
    (hcomm : ∀ s : S, x * g s = g (σ s) * x) (hpow : x ^ m = g (a : S)) :
    lift σ m a g x hcomm hpow (gen σ m a) = x := by
  rw [← mk_X, lift_mk, liftAlgHom_X]

variable {σ m a} in
/-- Two `F`-algebra homomorphisms out of `GeneralizedCyclicAlgebra σ m a` agree when they agree on
`inc σ m a` and `gen σ m a`. -/
theorem algHom_ext {B : Type*} [Ring B] [Algebra F B]
    {φ ψ : GeneralizedCyclicAlgebra σ m a →ₐ[F] B}
    (hinc : ∀ s : S, φ (inc σ m a s) = ψ (inc σ m a s))
    (hgen : φ (gen σ m a) = ψ (gen σ m a)) : φ = ψ := by
  have hcomp : φ.comp (mk σ m a) = ψ.comp (mk σ m a) :=
    OreExtension.algHom_ext (fun s ↦ by simpa only [AlgHom.comp_apply, mk_C] using hinc s) hgen
  refine AlgHom.ext fun z ↦ ?_
  obtain ⟨p, rfl⟩ := mk_surjective σ m a z
  exact AlgHom.congr_fun hcomp p

/-- Left `S`-module structure on `GeneralizedCyclicAlgebra σ m a` induced by `inc σ m a` (not a
global instance, avoiding scalar diamonds). -/
@[instance_reducible]
noncomputable def leftModule : Module S (GeneralizedCyclicAlgebra σ m a) :=
  Module.compHom (GeneralizedCyclicAlgebra σ m a) (inc σ m a).toRingHom

/-- Left `C`-module structure on `GeneralizedCyclicAlgebra σ m a` induced by
`inc σ m a ∘ algebraMap C S` (not a global instance, avoiding scalar diamonds). -/
@[instance_reducible]
noncomputable def leftCenterModule (C : Type*) [CommSemiring C] [Algebra C S] :
    Module C (GeneralizedCyclicAlgebra σ m a) :=
  Module.compHom (GeneralizedCyclicAlgebra σ m a) ((inc σ m a).toRingHom.comp (algebraMap C S))

/-! #### Two-sided monicity of `X ^ m - C a` and free left `S`-basis -/

private theorem algEquiv_pow_apply (k : ℕ) (x : S) :
    (σ ^ k) x = (σ.toAlgHom : S → S)^[k] x := by
  induction k with
  | zero => simp
  | succ _ ih => rw [pow_succ', AlgEquiv.mul_apply, ih, Function.iterate_succ_apply']; rfl

private theorem natDegree_relPoly [Nontrivial S] (hm : 0 < m) :
    (X ^ m - C (a : S) : OreExtension σ.toAlgHom 0).natDegree = m := by
  refine le_antisymm
    ((natDegree_sub_le _ _).trans (max_le
      (by rw [X_pow_eq_monomial]; exact natDegree_monomial_le m 1) (by simp)))
    (le_natDegree_of_ne_zero ?_)
  rw [coeff_sub, X_pow_eq_monomial, coeff_monomial, ite_eq_left rfl, coeff_C,
    ite_eq_right hm.ne', sub_zero]
  exact one_ne_zero

private theorem monic_relPoly (hm : 0 < m) :
    (X ^ m - C (a : S) : OreExtension σ.toAlgHom 0).Monic := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Subsingleton.elim _ _
  · rw [monic_iff, leadingCoeff_def, natDegree_relPoly σ m a hm, coeff_sub, X_pow_eq_monomial,
      coeff_monomial, ite_eq_left rfl, coeff_C, ite_eq_right hm.ne', sub_zero]

private theorem exists_mul_relPoly_eq (ha_fix : σ (a : S) = (a : S))
    (ha_conj : ∀ x : S, (σ ^ m) x = (a : S) * x * (↑a⁻¹ : S)) (p : OreExtension σ.toAlgHom 0) :
    ∃ q : OreExtension σ.toAlgHom 0, (X ^ m - C (a : S)) * p = q * (X ^ m - C (a : S)) := by
  induction p using induction_on_mul with
  | C s =>
    refine ⟨C ((σ ^ m) s), ?_⟩
    rw [sub_mul, mul_sub, X_pow_mul_C_zero, ← algEquiv_pow_apply, ← C_mul, ← C_mul,
      show (σ ^ m) s * (a : S) = (a : S) * s by rw [ha_conj s, mul_assoc, Units.inv_mul, mul_one]]
  | X =>
    refine ⟨X, ?_⟩
    rw [sub_mul, mul_sub, ← pow_succ, ← pow_succ', X_mul_C_zero]
    change X ^ (m + 1) - C (a : S) * X = X ^ (m + 1) - C (σ (a : S)) * X; rw [ha_fix]
  | add _ _ h₁ h₂ =>
    obtain ⟨q₁, hq₁⟩ := h₁; obtain ⟨q₂, hq₂⟩ := h₂
    exact ⟨q₁ + q₂, by rw [mul_add, add_mul, hq₁, hq₂]⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨q₁, hq₁⟩ := h₁; obtain ⟨q₂, hq₂⟩ := h₂
    exact ⟨q₁ * q₂, by rw [← mul_assoc, hq₁, mul_assoc, hq₂, ← mul_assoc]⟩

/-- When `σ a = a` and `(σ ^ m) x = a * x * a⁻¹`, `TwoSidedIdeal.span {X ^ m - C a}` coincides
with the principal left ideal generated by `X ^ m - C a`. -/
theorem mem_twoSidedIdeal_relPoly_iff_exists_mul (ha_fix : σ (a : S) = (a : S))
    (ha_conj : ∀ x : S, (σ ^ m) x = (a : S) * x * (↑a⁻¹ : S)) (p : OreExtension σ.toAlgHom 0) :
    p ∈ TwoSidedIdeal.span ({X ^ m - C (a : S)} : Set (OreExtension σ.toAlgHom 0)) ↔
      ∃ q : OreExtension σ.toAlgHom 0, p = q * (X ^ m - C (a : S)) := by
  refine ⟨fun hp ↦ ?_, fun ⟨q, hq⟩ ↦ hq ▸ TwoSidedIdeal.mul_mem_left _ q _
    (TwoSidedIdeal.subset_span (Set.mem_singleton _))⟩
  induction hp using TwoSidedIdeal.span_induction with
  | mem _ hx => rcases Set.mem_singleton_iff.mp hx with rfl; exact ⟨1, (one_mul _).symm⟩
  | zero => exact ⟨0, (zero_mul _).symm⟩
  | add _ _ _ _ hx hy =>
    rcases hx with ⟨qx, rfl⟩; rcases hy with ⟨qy, rfl⟩; exact ⟨qx + qy, (add_mul qx qy _).symm⟩
  | neg _ _ hx => rcases hx with ⟨qx, rfl⟩; exact ⟨-qx, (neg_mul qx _).symm⟩
  | left_absorb r _ _ hx => rcases hx with ⟨qx, rfl⟩; exact ⟨r * qx, (mul_assoc r qx _).symm⟩
  | right_absorb r _ _ hx =>
    rcases hx with ⟨qx, rfl⟩; obtain ⟨qr, hqr⟩ := exists_mul_relPoly_eq σ m a ha_fix ha_conj r
    exact ⟨qx * qr, by rw [mul_assoc, hqr, mul_assoc]⟩

private theorem eq_zero_of_mem_relPoly_of_natDegree_lt [Nontrivial S] (hm : 0 < m)
    (ha_fix : σ (a : S) = (a : S)) (ha_conj : ∀ x : S, (σ ^ m) x = (a : S) * x * (↑a⁻¹ : S))
    {p : OreExtension σ.toAlgHom 0} (hp : p ∈ relIdeal σ m a) (hdeg : p.natDegree < m) : p = 0 := by
  obtain ⟨q, rfl⟩ := (mem_twoSidedIdeal_relPoly_iff_exists_mul σ m a ha_fix ha_conj p).mp hp
  by_cases hq : q = 0
  · simp [hq]
  · have h := (monic_relPoly σ m a hm).natDegree_mul hq
    rw [natDegree_relPoly σ m a hm] at h; omega

private noncomputable def leftBasisMap :
    (Fin m → S) →ₗ[F] GeneralizedCyclicAlgebra σ m a where
  toFun c := ∑ i : Fin m, inc σ m a (c i) * gen σ m a ^ (i : ℕ)
  map_add' _ _ := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, map_smul, smul_mul_assoc, RingHom.id_apply, ← Finset.smul_sum]

private theorem leftBasisMap_eq_mk_sum (c : Fin m → S) :
    leftBasisMap σ m a c =
      mk σ m a (∑ i : Fin m, monomial (σ := σ.toAlgHom) (δ := 0) (i : ℕ) (c i)) := by
  simp [leftBasisMap, ← C_mul_X_pow_eq_monomial, map_sum, map_mul, map_pow]

/-- **Free left `S`-module coordinate equivalence**: every element of
`GeneralizedCyclicAlgebra σ m a` expands uniquely as
`∑ i : Fin m, inc σ m a (c i) * gen σ m a ^ (i : ℕ)`. -/
noncomputable def leftBasisEquiv (hm : 0 < m) (ha_fix : σ (a : S) = (a : S))
    (ha_conj : ∀ x : S, (σ ^ m) x = (a : S) * x * (↑a⁻¹ : S)) :
    (Fin m → S) ≃ₗ[F] GeneralizedCyclicAlgebra σ m a :=
  LinearEquiv.ofBijective (leftBasisMap σ m a) <| by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun z ↦ ?_⟩
    · rcases subsingleton_or_nontrivial S with _ | _
      · funext i; exact Subsingleton.elim _ _
      · have hzero : mk σ m a
            (∑ i : Fin m, monomial (σ := σ.toAlgHom) (δ := 0) (i : ℕ) (c₁ i - c₂ i)) = 0 := by
          rw [← leftBasisMap_eq_mk_sum]
          change leftBasisMap σ m a (c₁ - c₂) = 0
          rw [map_sub, h, sub_self]
        have hp0 := eq_zero_of_mem_relPoly_of_natDegree_lt σ m a hm ha_fix ha_conj
          ((mk_eq_zero_iff σ m a _).mp hzero) (natDegree_sum_monomial_lt hm (fun i ↦ c₁ i - c₂ i))
        funext i
        have hi := congrArg (fun p ↦ coeff p (i : ℕ)) hp0
        rw [coeff_sum_monomial, coeff_zero] at hi
        exact sub_eq_zero.mp hi
    · rcases subsingleton_or_nontrivial S with _ | _
      · have : Subsingleton (OreExtension σ.toAlgHom 0) := toFinsupp_injective.subsingleton
        have : Subsingleton (GeneralizedCyclicAlgebra σ m a) := (mk_surjective σ m a).subsingleton
        exact ⟨0, Subsingleton.elim _ _⟩
      · obtain ⟨p, rfl⟩ := mk_surjective σ m a z
        have hunit := (monic_relPoly σ m a hm).isUnit_leadingCoeff
        set r := modByUnit p hunit
        have hr_deg : r = 0 ∨ r.natDegree < m := by
          simpa [r, natDegree_relPoly σ m a hm] using modByUnit_eq_zero_or_natDegree_lt p hunit
        refine ⟨fun i ↦ coeff r (i : ℕ), ?_⟩
        rw [leftBasisMap_eq_mk_sum, ← eq_sum_monomial_of_eq_zero_or_natDegree_lt hr_deg]
        have hdiv := congrArg (mk σ m a) (divByUnit_mul_add_modByUnit p hunit)
        rwa [map_add, map_mul, mk_rel, mul_zero, zero_add] at hdiv

@[simp, grind =]
theorem leftBasisEquiv_apply (hm : 0 < m) (ha_fix : σ (a : S) = (a : S))
    (ha_conj : ∀ x : S, (σ ^ m) x = (a : S) * x * (↑a⁻¹ : S)) (c : Fin m → S) :
    leftBasisEquiv σ m a hm ha_fix ha_conj c =
      ∑ i : Fin m, inc σ m a (c i) * gen σ m a ^ (i : ℕ) := by rfl

/-- Left `S`-equivariance of `leftBasisEquiv`. -/
theorem leftBasisEquiv_left_smul (hm : 0 < m) (ha_fix : σ (a : S) = (a : S))
    (ha_conj : ∀ x : S, (σ ^ m) x = (a : S) * x * (↑a⁻¹ : S)) (s : S) (c : Fin m → S) :
    leftBasisEquiv σ m a hm ha_fix ha_conj (fun i ↦ s * c i) =
      inc σ m a s * leftBasisEquiv σ m a hm ha_fix ha_conj c := by
  simp only [leftBasisEquiv_apply, Finset.mul_sum, map_mul, mul_assoc]

@[simp, grind =]
theorem leftBasisEquiv_symm_inc_mul (hm : 0 < m) (ha_fix : σ (a : S) = (a : S))
    (ha_conj : ∀ x : S, (σ ^ m) x = (a : S) * x * (↑a⁻¹ : S))
    (s : S) (z : GeneralizedCyclicAlgebra σ m a) (i : Fin m) :
    (leftBasisEquiv σ m a hm ha_fix ha_conj).symm (inc σ m a s * z) i =
      s * (leftBasisEquiv σ m a hm ha_fix ha_conj).symm z i :=
  congrFun ((leftBasisEquiv σ m a hm ha_fix ha_conj).symm_apply_eq.mpr
    ((leftBasisEquiv_left_smul σ m a hm ha_fix ha_conj s _).trans
      (by rw [LinearEquiv.apply_symm_apply])).symm) i

@[simp, grind =]
theorem leftBasisEquiv_symm_inc (hm : 0 < m) (ha_fix : σ (a : S) = (a : S))
    (ha_conj : ∀ x : S, (σ ^ m) x = (a : S) * x * (↑a⁻¹ : S)) (s : S) (i : Fin m) :
    (leftBasisEquiv σ m a hm ha_fix ha_conj).symm (inc σ m a s) i =
      if (i : ℕ) = 0 then s else 0 := by
  have heq : inc σ m a s = leftBasisEquiv σ m a hm ha_fix ha_conj
      (fun j : Fin m ↦ if (j : ℕ) = 0 then s else 0) := by
    rw [leftBasisEquiv_apply, Finset.sum_eq_single ⟨0, hm⟩]
    · simp
    · intro j _ hj; simp [show (j : ℕ) ≠ 0 from fun h ↦ hj (Fin.ext h)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  conv_lhs => rw [heq]
  rw [LinearEquiv.symm_apply_apply]

/-- The canonical inclusion `inc σ m a : S →ₐ[F] GeneralizedCyclicAlgebra σ m a` is injective. -/
theorem inc_injective (hm : 0 < m) (ha_fix : σ (a : S) = (a : S))
    (ha_conj : ∀ x : S, (σ ^ m) x = (a : S) * x * (↑a⁻¹ : S)) :
    Function.Injective (inc σ m a) := fun _ _ h ↦ by
  simpa using congrArg (fun z ↦ (leftBasisEquiv σ m a hm ha_fix ha_conj).symm z ⟨0, hm⟩) h

/-- The free left `S`-module basis `{1, t, ..., t^{m-1}}` of `GeneralizedCyclicAlgebra σ m a`
under `leftModule σ m a`. -/
noncomputable def leftBasis (hm : 0 < m) (ha_fix : σ (a : S) = (a : S))
    (ha_conj : ∀ x : S, (σ ^ m) x = (a : S) * x * (↑a⁻¹ : S)) :
    @Module.Basis (Fin m) S (GeneralizedCyclicAlgebra σ m a) _ _ (leftModule σ m a) :=
  let _ := leftModule σ m a
  Module.Basis.ofEquivFun
    { (leftBasisEquiv σ m a hm ha_fix ha_conj).symm.toAddEquiv with
      map_smul' := fun s z ↦ funext fun i ↦
        leftBasisEquiv_symm_inc_mul σ m a hm ha_fix ha_conj s z i }

@[simp, grind =]
theorem leftBasis_apply (hm : 0 < m) (ha_fix : σ (a : S) = (a : S))
    (ha_conj : ∀ x : S, (σ ^ m) x = (a : S) * x * (↑a⁻¹ : S)) (i : Fin m) :
    leftBasis σ m a hm ha_fix ha_conj i = gen σ m a ^ (i : ℕ) := by
  let _ := leftModule σ m a
  rw [leftBasis, Module.Basis.coe_ofEquivFun]
  change leftBasisEquiv σ m a hm ha_fix ha_conj (Pi.single i 1) = gen σ m a ^ (i : ℕ)
  rw [leftBasisEquiv_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Dimension of `GeneralizedCyclicAlgebra σ m a` as a left `C`-vector space: equals
`m * finrank C S`. -/
theorem finrank_over_center (C : Type*) [Field C] [Algebra C S]
    (hm : 0 < m) (ha_fix : σ (a : S) = (a : S))
    (ha_conj : ∀ x : S, (σ ^ m) x = (a : S) * x * (↑a⁻¹ : S)) :
    @Module.finrank C (GeneralizedCyclicAlgebra σ m a) _ _ (leftCenterModule σ m a C) =
      m * Module.finrank C S := by
  let _ := leftCenterModule σ m a C
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let eC : (Fin m → S) ≃ₗ[C] GeneralizedCyclicAlgebra σ m a :=
    { (leftBasisEquiv σ m a hm ha_fix ha_conj).toAddEquiv with
      map_smul' := fun c v ↦ by
        change leftBasisEquiv σ m a hm ha_fix ha_conj (fun i ↦ c • v i) =
          inc σ m a (algebraMap C S c) * leftBasisEquiv σ m a hm ha_fix ha_conj v
        simp only [Algebra.smul_def]
        exact leftBasisEquiv_left_smul σ m a hm ha_fix ha_conj (algebraMap C S c) v }
  rw [← eC.finrank_eq, finrank_pi_const, Fintype.card_fin]

end GeneralizedCyclicAlgebra

end GeneralizedCyclicDef

section GeneralizedCyclicField

open TauCeti.OreExtension

namespace GeneralizedCyclicAlgebra

variable {F S : Type*} [Field F] [Ring S] [Algebra F S]

/-- If `S` is finite-dimensional over `F`, then so is `GeneralizedCyclicAlgebra σ m a`. -/
theorem finiteDimensional_of_finiteDimensional (σ : S ≃ₐ[F] S) (m : ℕ) (a : Sˣ) (hm : 0 < m)
    (ha_fix : σ (a : S) = (a : S)) (ha_conj : ∀ x : S, (σ ^ m) x = (a : S) * x * (↑a⁻¹ : S))
    [FiniteDimensional F S] : FiniteDimensional F (GeneralizedCyclicAlgebra σ m a) := by
  have : ∀ _ : Fin m, Module.Finite F S := fun _ ↦ inferInstance
  exact Module.Finite.equiv (leftBasisEquiv σ m a hm ha_fix ha_conj)

/-- Dimension of `GeneralizedCyclicAlgebra σ m a` over `F`: equals `m * finrank F S`. -/
theorem finrank_over_base (σ : S ≃ₐ[F] S) (m : ℕ) (a : Sˣ) (hm : 0 < m)
    (ha_fix : σ (a : S) = (a : S)) (ha_conj : ∀ x : S, (σ ^ m) x = (a : S) * x * (↑a⁻¹ : S)) :
    Module.finrank F (GeneralizedCyclicAlgebra σ m a) = m * Module.finrank F S := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [← (leftBasisEquiv σ m a hm ha_fix ha_conj).finrank_eq, finrank_pi_const, Fintype.card_fin]

end GeneralizedCyclicAlgebra

end GeneralizedCyclicField

/-! ### 4. Simplicity, centrality, and degree of generalized cyclic algebras -/

section CentralSimpleGeneralizedCyclic

open GeneralizedCyclicAlgebra

private theorem eq_zero_of_algebraMap_mul_eq_zero {C S : Type*} [Field C] [Ring S] [Algebra C S]
    {d : C} {x : S} (hd : d ≠ 0) (h : algebraMap C S d * x = 0) : x = 0 := by
  have hmul := congrArg (algebraMap C S d⁻¹ * ·) h
  rwa [mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul] at hmul

private theorem leftBasisEquiv_symm_mul_inc_center {F : Type*} (C : Type*) {S : Type*}
    [Field F] [Field C] [Ring S] [Algebra F S] [Algebra C S] [Algebra.IsCentral C S]
    [IsSimpleRing S] (σ : S ≃ₐ[F] S) (m : ℕ) (a : Sˣ) (hm : 0 < m)
    (ha_fix : σ (a : S) = (a : S)) (ha_conj : ∀ x : S, (σ ^ m) x = (a : S) * x * (↑a⁻¹ : S))
    (z : GeneralizedCyclicAlgebra σ m a) (c : C) (i : Fin m) :
    (leftBasisEquiv σ m a hm ha_fix ha_conj).symm (z * inc σ m a (algebraMap C S c)) i =
      algebraMap C S ((centerRestrict C σ.toRingEquiv ^ (i : ℕ)) c) *
        (leftBasisEquiv σ m a hm ha_fix ha_conj).symm z i := by
  let e := leftBasisEquiv σ m a hm ha_fix ha_conj
  have hmul : z * inc σ m a (algebraMap C S c) =
      e (fun j : Fin m ↦ algebraMap C S ((centerRestrict C σ.toRingEquiv ^ (j : ℕ)) c) *
        e.symm z j) := by
    conv_lhs => rw [← e.apply_symm_apply z]
    simp only [e, leftBasisEquiv_apply, Finset.sum_mul, mul_assoc]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gen_pow_mul_inc, ← mul_assoc, ← map_mul]
    have hpow : ∀ k : ℕ, (σ ^ k) (algebraMap C S c) =
        algebraMap C S ((centerRestrict C σ.toRingEquiv ^ k) c) := fun k ↦ by
      rw [algebraMap_centerRestrict_pow C σ.toRingEquiv k c, ← RingAut.coe_pow]
      induction k with
      | zero => simp
      | succ _ ih => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, RingAut.mul_apply, ih]; rfl
    rw [hpow (j : ℕ), Algebra.commutes]
  exact congrFun (e.symm_apply_eq.mpr hmul) i

private theorem exists_center_ne_of_ne {F : Type*} (C : Type*) {S : Type*}
    [Field F] [Field C] [Ring S] [Algebra F S] [Algebra C S] [Algebra.IsCentral C S]
    [IsSimpleRing S] [FiniteDimensional C S] (σ : S ≃ₐ[F] S) (m : ℕ)
    (hord : σ.toRingEquiv.innerOrder = m) {i j : Fin m} (hij : i ≠ j) :
    ∃ c : C, (centerRestrict C σ.toRingEquiv ^ (i : ℕ)) c ≠
      (centerRestrict C σ.toRingEquiv ^ (j : ℕ)) c := by
  let τ := centerRestrict C σ.toRingEquiv
  have hτ_ord : orderOf τ = m := by rw [← innerOrder_eq_orderOf_center C σ.toRingEquiv, hord]
  have hne : τ ^ (i : ℕ) ≠ τ ^ (j : ℕ) := fun h ↦ by
    have hi := i.isLt; have hj := j.isLt
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
    · have h1 : τ ^ ((j : ℕ) - (i : ℕ)) = 1 :=
        mul_left_cancel (a := τ ^ (i : ℕ))
          (by rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, h])
      exact pow_ne_one_of_lt_orderOf (by omega) (by omega) h1
    · exact hij (Fin.ext heq)
    · have h1 : τ ^ ((i : ℕ) - (j : ℕ)) = 1 :=
        mul_left_cancel (a := τ ^ (j : ℕ))
          (by rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one, h])
      exact pow_ne_one_of_lt_orderOf (by omega) (by omega) h1
  by_contra hall; push Not at hall; exact hne (RingEquiv.ext hall)

/-- **Simplicity of generalized cyclic algebras**: under `σ.innerOrder = m > 0`, `σ a = a`, and
`(σ ^ m) x = a * x * a⁻¹`, `GeneralizedCyclicAlgebra σ m a` is a simple ring. -/
theorem isSimpleRing_generalizedCyclicAlgebra {F : Type*} (C : Type*) {S : Type*}
    [Field F] [Field C] [Ring S] [Algebra F S] [Algebra C S] [Algebra.IsCentral C S]
    [IsSimpleRing S] [FiniteDimensional C S] (σ : S ≃ₐ[F] S) (m : ℕ) (a : Sˣ) (hm : 0 < m)
    (hord : σ.toRingEquiv.innerOrder = m) (ha_fix : σ (a : S) = (a : S))
    (ha_conj : ∀ x : S, (σ ^ m) x = (a : S) * x * (↑a⁻¹ : S)) :
    IsSimpleRing (GeneralizedCyclicAlgebra σ m a) := by
  classical
  let e := leftBasisEquiv σ m a hm ha_fix ha_conj
  have _ : Nontrivial (GeneralizedCyclicAlgebra σ m a) :=
    (inc_injective σ m a hm ha_fix ha_conj).nontrivial
  refine IsSimpleRing.mk (simple := ⟨fun I ↦ ?_⟩)
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    have hex : ∃ z : GeneralizedCyclicAlgebra σ m a, z ∈ I ∧ z ≠ 0 := by
      by_contra hall; push Not at hall; apply hI; ext z
      simp only [TwoSidedIdeal.mem_bot]; exact ⟨hall z, fun h ↦ h ▸ I.zero_mem⟩
    let supp : GeneralizedCyclicAlgebra σ m a → Finset (Fin m) :=
      fun z ↦ Finset.univ.filter fun i ↦ e.symm z i ≠ 0
    have hsupp_pos : ∀ z, z ≠ 0 → 0 < (supp z).card := fun z hz ↦ by
      rw [Finset.card_pos]; by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hz; apply e.symm.injective; funext i; rw [map_zero, Pi.zero_apply]
      by_contra hne
      have hi : i ∈ supp z := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hemp] at hi; exact Finset.notMem_empty i hi
    obtain ⟨z₀, hz₀I, hz₀_ne⟩ := hex
    let P : ℕ → Prop := fun n ↦ ∃ z ∈ I, z ≠ 0 ∧ (supp z).card = n
    have hP : ∃ n, P n := ⟨(supp z₀).card, z₀, hz₀I, hz₀_ne, rfl⟩
    let n := Nat.find hP
    obtain ⟨z, hzI, hz_ne, hz_card⟩ : P n := Nat.find_spec hP
    have hmin : ∀ w ∈ I, w ≠ 0 → n ≤ (supp w).card := fun w hwI hw_ne ↦
      Nat.find_min' hP ⟨w, hwI, hw_ne, rfl⟩
    have hn_pos : 0 < n := hz_card ▸ hsupp_pos z hz_ne
    have hn_eq_one : n = 1 := by
      by_contra hn1
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (supp z).card)
      obtain ⟨c, hc⟩ := exists_center_ne_of_ne C σ m hord hij
      let w : GeneralizedCyclicAlgebra σ m a :=
        inc σ m a (algebraMap C S ((centerRestrict C σ.toRingEquiv ^ (i : ℕ)) c)) * z -
          z * inc σ m a (algebraMap C S c)
      have hwI : w ∈ I := I.sub_mem (I.mul_mem_left _ _ hzI) (I.mul_mem_right _ _ hzI)
      have hw_coeff : ∀ k : Fin m, e.symm w k =
          algebraMap C S ((centerRestrict C σ.toRingEquiv ^ (i : ℕ)) c -
            (centerRestrict C σ.toRingEquiv ^ (k : ℕ)) c) * e.symm z k := fun k ↦ by
        simp only [w, map_sub, Pi.sub_apply, e, leftBasisEquiv_symm_inc_mul,
          leftBasisEquiv_symm_mul_inc_center C, map_sub, sub_mul]
      have hw_ne : w ≠ 0 := fun hw0 ↦ (Finset.mem_filter.mp hj).2 <|
        eq_zero_of_algebraMap_mul_eq_zero (sub_ne_zero.mpr hc) <| by
          have hjk : e.symm w j = 0 := by rw [hw0, map_zero, Pi.zero_apply]
          rwa [hw_coeff j] at hjk
      have hssub : supp w ⊂ supp z := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨i, hi, by simp [supp, hw_coeff i]⟩
        · intro k hk
          have hwk := (Finset.mem_filter.mp hk).2; rw [hw_coeff k] at hwk
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun hzk ↦ hwk (by rw [hzk, mul_zero])⟩
      have hlt : (supp w).card < n := hz_card ▸ Finset.card_lt_card hssub
      have hle := hmin w hwI hw_ne; omega
    obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp (hn_eq_one ▸ hz_card)
    have hi_mem : i ∈ supp z := hi_eq ▸ Finset.mem_singleton_self i
    set s := e.symm z i
    have hsi_ne : s ≠ 0 := (Finset.mem_filter.mp hi_mem).2
    have hz_single : z = inc σ m a s * gen σ m a ^ (i : ℕ) := by
      conv_lhs => rw [← e.apply_symm_apply z]
      rw [leftBasisEquiv_apply, Finset.sum_eq_single i]
      · intro k _ hki
        have hk0 : e.symm z k = 0 := by
          by_contra hk_ne
          have hmem : k ∈ supp z := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_ne⟩
          rw [hi_eq, Finset.mem_singleton] at hmem; exact hki hmem
        rw [hk0, map_zero, zero_mul]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    obtain ⟨u, hu⟩ := (isUnit_gen σ m a hm ha_fix).pow (i : ℕ)
    have hinc_mem : inc σ m a s ∈ I := by
      have hmul : z * (↑u⁻¹ : GeneralizedCyclicAlgebra σ m a) = inc σ m a s := by
        rw [hz_single, mul_assoc, ← hu, Units.mul_inv, mul_one]
      rw [← hmul]; exact I.mul_mem_right _ _ hzI
    let J : TwoSidedIdeal S := TwoSidedIdeal.comap (inc σ m a).toRingHom I
    have hJ_ne : J ≠ ⊥ := fun hJ0 ↦ hsi_ne <| by
      have hmem : s ∈ J := (TwoSidedIdeal.mem_comap (inc σ m a).toRingHom).mpr hinc_mem
      rwa [hJ0, TwoSidedIdeal.mem_bot] at hmem
    have h1_mem : (1 : GeneralizedCyclicAlgebra σ m a) ∈ I := by
      have h1J : (1 : S) ∈ J :=
        ((IsSimpleOrder.eq_bot_or_eq_top J).resolve_left hJ_ne) ▸ TwoSidedIdeal.mem_top S (x := 1)
      simpa [J] using (TwoSidedIdeal.mem_comap (inc σ m a).toRingHom).mp h1J
    ext x; simp only [TwoSidedIdeal.mem_top, iff_true]; simpa using I.mul_mem_left x 1 h1_mem

/-- **Centrality of generalized cyclic algebras**: when `F = C ∩ Fix(σ)`, `σ.innerOrder = m > 0`,
`σ a = a`, and `(σ ^ m) x = a * x * a⁻¹`, `GeneralizedCyclicAlgebra σ m a` is central over `F`. -/
theorem isCentral_generalizedCyclicAlgebra {F C S : Type*} [Field F] [Field C] [Algebra F C]
    [Ring S] [Algebra F S] [Algebra C S] [IsScalarTower F C S] [Algebra.IsCentral C S]
    [IsSimpleRing S] [FiniteDimensional C S] (σ : S ≃ₐ[F] S) (m : ℕ) (a : Sˣ) (hm : 0 < m)
    (hfix : ∀ c : C, σ (algebraMap C S c) = algebraMap C S c ↔ c ∈ Set.range (algebraMap F C))
    (hord : σ.toRingEquiv.innerOrder = m) (ha_fix : σ (a : S) = (a : S))
    (ha_conj : ∀ x : S, (σ ^ m) x = (a : S) * x * (↑a⁻¹ : S)) :
    Algebra.IsCentral F (GeneralizedCyclicAlgebra σ m a) := by
  let e := leftBasisEquiv σ m a hm ha_fix ha_conj
  refine ⟨fun z hz ↦ ?_⟩
  rw [Subalgebra.mem_center_iff] at hz
  have hcoeff0 : ∀ i : Fin m, i ≠ ⟨0, hm⟩ → e.symm z i = 0 := fun i hi ↦ by
    obtain ⟨c, hc⟩ := exists_center_ne_of_ne C σ m hord hi
    have hcomm := congrArg (fun w ↦ e.symm w i) (hz (inc σ m a (algebraMap C S c)))
    rw [leftBasisEquiv_symm_inc_mul, leftBasisEquiv_symm_mul_inc_center C] at hcomm
    have hd : (centerRestrict C σ.toRingEquiv ^ (i : ℕ)) c - c ≠ 0 :=
      sub_ne_zero.mpr (by simpa only [Fin.val_mk, pow_zero, RingAut.one_apply] using hc)
    exact eq_zero_of_algebraMap_mul_eq_zero hd <| by
      rw [map_sub, sub_mul, sub_eq_zero]; exact hcomm.symm
  set s₀ := e.symm z ⟨0, hm⟩
  have hz_eq : z = inc σ m a s₀ := by
    conv_lhs => rw [← e.apply_symm_apply z]
    rw [leftBasisEquiv_apply, Finset.sum_eq_single ⟨0, hm⟩]
    · simp [s₀]
    · intro i _ hi; rw [hcoeff0 i hi, map_zero, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hs₀_cent : s₀ ∈ Subalgebra.center C S := by
    rw [Subalgebra.mem_center_iff]
    intro x
    apply inc_injective σ m a hm ha_fix ha_conj
    rw [map_mul, map_mul, ← hz_eq]; exact hz (inc σ m a x)
  rw [Algebra.IsCentral.center_eq_bot, Algebra.mem_bot] at hs₀_cent
  obtain ⟨c, hc⟩ := hs₀_cent
  have hc_fix : σ (algebraMap C S c) = algebraMap C S c := by
    have hcomm := hz (gen σ m a); rw [hz_eq, ← hc, gen_mul_inc] at hcomm
    obtain ⟨u, hu⟩ := isUnit_gen σ m a hm ha_fix
    have hmul := congrArg (· * (↑u⁻¹ : GeneralizedCyclicAlgebra σ m a)) hcomm
    rw [mul_assoc, mul_assoc, ← hu, Units.mul_inv, mul_one, mul_one] at hmul
    exact inc_injective σ m a hm ha_fix ha_conj hmul
  obtain ⟨r, hr⟩ := (hfix c).mp hc_fix
  rw [Algebra.mem_bot]
  exact ⟨r, by rw [hz_eq, ← hc, ← hr, ← IsScalarTower.algebraMap_apply F C S, AlgHom.commutes]⟩

/-- **Dimension of a generalized cyclic central simple algebra over `F`**: equals
`m ^ 2 * Module.finrank C S`. -/
theorem finrank_generalizedCyclicAlgebra {F C S : Type*} [Field F] [Field C] [Algebra F C]
    [Ring S] [Algebra F S] [Algebra C S] [IsScalarTower F C S] [Algebra.IsCentral C S]
    [IsSimpleRing S] [FiniteDimensional C S] (σ : S ≃ₐ[F] S) (m : ℕ) (a : Sˣ) (hm : 0 < m)
    (hfix : ∀ c : C, σ (algebraMap C S c) = algebraMap C S c ↔ c ∈ Set.range (algebraMap F C))
    (hord : σ.toRingEquiv.innerOrder = m) (ha_fix : σ (a : S) = (a : S))
    (ha_conj : ∀ x : S, (σ ^ m) x = (a : S) * x * (↑a⁻¹ : S)) :
    Module.finrank F (GeneralizedCyclicAlgebra σ m a) = m ^ 2 * Module.finrank C S := by
  obtain ⟨hfinC, hrankC⟩ := finrank_eq_innerOrder_of_fixed_center C σ hfix hm hord
  let _ := hfinC
  rw [finrank_over_base σ m a hm ha_fix ha_conj, ← Module.finrank_mul_finrank F C S, hrankC]; ring

/-- **Degree of a generalized cyclic central simple algebra**: equals `m * deg C S`. -/
theorem deg_generalizedCyclicAlgebra {F C S : Type*} [Field F] [Field C] [Algebra F C]
    [Ring S] [Algebra F S] [Algebra C S] [IsScalarTower F C S] [Algebra.IsCentral C S]
    [IsSimpleRing S] [FiniteDimensional C S] (σ : S ≃ₐ[F] S) (m : ℕ) (a : Sˣ) (hm : 0 < m)
    (hfix : ∀ c : C, σ (algebraMap C S c) = algebraMap C S c ↔ c ∈ Set.range (algebraMap F C))
    (hord : σ.toRingEquiv.innerOrder = m) (ha_fix : σ (a : S) = (a : S))
    (ha_conj : ∀ x : S, (σ ^ m) x = (a : S) * x * (↑a⁻¹ : S)) :
    deg F (GeneralizedCyclicAlgebra σ m a) = m * deg C S :=
  deg_eq_of_finrank_eq_sq <| by
    rw [finrank_generalizedCyclicAlgebra (C := C) σ m a hm hfix hord ha_fix ha_conj, ← deg_sq C S]
    ring

end CentralSimpleGeneralizedCyclic

/-! ### 5. Repaired Jacobson Theorem 1.3.16: prime-degree division criterion -/

section PrimeDegreeDivision

open TauCeti.OreExtension GeneralizedCyclicAlgebra

private theorem ideal_quotient_finrank_eq_natDegree_mul {F A : Type*} [Field F] [DivisionRing A]
    [Algebra F A] [FiniteDimensional F A] {σ : A →ₐ[F] A} {g : OreExtension σ 0} (hg : g.Monic) :
    Module.finrank F
        (OreExtension σ 0 ⧸ (Ideal.span ({g} : Set (OreExtension σ 0))).restrictScalars F) =
      g.natDegree * Module.finrank F A := by
  let I : Ideal (OreExtension σ 0) := Ideal.span {g}
  let I_sub : Submodule F (OreExtension σ 0) := I.restrictScalars F
  let hunit : IsUnit g.leadingCoeff := hg.isUnit_leadingCoeff
  let toQuot : (Fin g.natDegree → A) →ₗ[F] (OreExtension σ 0 ⧸ I_sub) :=
    I_sub.mkQ.comp
      { toFun := fun c ↦ ∑ i : Fin g.natDegree, monomial (σ := σ) (δ := 0) (i : ℕ) (c i)
        map_add' := fun _ _ ↦ by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by
          rw [RingHom.id_apply, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, map_smul] }
  have hbij : Function.Bijective toQuot := by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun q ↦ ?_⟩
    · by_cases hd0 : g.natDegree = 0
      · funext i; exact absurd i.isLt (by omega)
      · set p : OreExtension σ 0 :=
          ∑ i : Fin g.natDegree, monomial (σ := σ) (δ := 0) (i : ℕ) (c₁ i - c₂ i)
        have hmem : p ∈ I := by
          have hsub : (∑ i : Fin g.natDegree, monomial (σ := σ) (δ := 0) (i : ℕ) (c₁ i)) -
              (∑ i : Fin g.natDegree, monomial (σ := σ) (δ := 0) (i : ℕ) (c₂ i)) ∈ I_sub :=
            (Submodule.Quotient.eq I_sub).mp h
          have heq : (∑ i : Fin g.natDegree, monomial (σ := σ) (δ := 0) (i : ℕ) (c₁ i)) -
              (∑ i : Fin g.natDegree, monomial (σ := σ) (δ := 0) (i : ℕ) (c₂ i)) = p := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦
              (map_sub (monomial (σ := σ) (δ := 0) (i : ℕ)) _ _).symm
          rwa [heq] at hsub
        have hp_eq : p = 0 := by
          have h0 := (eq_divByUnit_and_modByUnit_of_eq (p := p) (s := 0) (r := p) hunit (by simp)
            (Or.inr (natDegree_sum_monomial_lt (Nat.pos_of_ne_zero hd0) (fun i ↦ c₁ i - c₂ i)))).2
          rwa [(modByUnit_eq_zero_iff p hunit).mpr hmem] at h0
        funext i
        have hi := congrArg (fun x ↦ coeff x (i : ℕ)) hp_eq
        rw [coeff_sum_monomial, coeff_zero] at hi
        exact sub_eq_zero.mp hi
    · obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective I_sub q
      set r := modByUnit p hunit
      have hpr : Submodule.Quotient.mk (p := I_sub) p = Submodule.Quotient.mk (p := I_sub) r := by
        rw [Submodule.Quotient.eq]; change p - r ∈ I
        rw [show p - r = divByUnit p hunit * g by
          rw [sub_eq_iff_eq_add, divByUnit_mul_add_modByUnit]]
        exact Ideal.mem_span_singleton'.mpr ⟨divByUnit p hunit, rfl⟩
      refine ⟨fun i ↦ coeff r (i : ℕ), ?_⟩
      rw [hpr]
      change Submodule.Quotient.mk (p := I_sub)
          (∑ i : Fin g.natDegree, monomial (σ := σ) (δ := 0) (i : ℕ) (coeff r i)) =
        Submodule.Quotient.mk (p := I_sub) r
      rw [← eq_sum_monomial_of_eq_zero_or_natDegree_lt (modByUnit_eq_zero_or_natDegree_lt p hunit)]
  have : ∀ _ : Fin g.natDegree, Module.Finite F A := fun _ ↦ inferInstance
  rw [← (LinearEquiv.ofBijective toQuot hbij).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private theorem finrank_mul_of_divisionRing_module {F A M : Type*} [Field F] [DivisionRing A]
    [Algebra F A] [FiniteDimensional F A] [AddCommGroup M] [Module F M] [Module A M]
    [IsScalarTower F A M] [FiniteDimensional F M] :
    ∃ d : ℕ, Module.finrank F M = d * Module.finrank F A := by
  have _ : Module.Finite A M := Module.Finite.of_restrictScalars_finite F A M
  let b := Module.finBasis A M
  let eF : M ≃ₗ[F] (Fin (Module.finrank A M) → A) :=
    { b.equivFun.toAddEquiv with
      map_smul' := fun r x ↦ funext fun i ↦ by
        change b.equivFun (r • x) i = r • b.equivFun x i
        rw [← algebraMap_smul A r x, map_smul, Pi.smul_apply, Algebra.smul_def, smul_eq_mul] }
  have : ∀ _ : Fin (Module.finrank A M), Module.Finite F A := fun _ ↦ inferInstance
  refine ⟨Module.finrank A M, ?_⟩
  rw [eF.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

private theorem exists_colIdeal_matrix {F Δ : Type*} [Field F] [DivisionRing Δ] [Algebra F Δ]
    [FiniteDimensional F Δ] (r : ℕ) (P : Fin r → Prop) [DecidablePred P] :
    ∃ J : Ideal (Matrix (Fin r) (Fin r) Δ),
      Module.finrank F (J.restrictScalars F) =
        r * Fintype.card {j : Fin r // P j} * Module.finrank F Δ := by
  let J : Ideal (Matrix (Fin r) (Fin r) Δ) :=
    { carrier := {N | ∀ i j, ¬ P j → N i j = 0}
      add_mem' := fun ha hb i j hj ↦ by simp [ha i j hj, hb i j hj]
      zero_mem' := fun _ _ _ ↦ rfl
      smul_mem' := fun M N hN i j hj ↦ by
        change (M * N) i j = 0; rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [hN k j hj, mul_zero] }
  let eJ : (Fin r × {j : Fin r // P j} → Δ) ≃ₗ[F] (J.restrictScalars F) :=
    { toFun := fun v ↦ ⟨Matrix.of fun i j ↦ if hj : P j then v (i, ⟨j, hj⟩) else 0,
        fun _ _ hj ↦ by simp [hj]⟩
      invFun := fun N p ↦ N.val p.1 p.2.val
      left_inv := fun _ ↦ funext fun ⟨_, ⟨_, hj⟩⟩ ↦ by simp [hj]
      right_inv := fun N ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
        by_cases hj : P j <;> simp [hj, N.property i j]
      map_add' := fun _ _ ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
        simp only [Submodule.coe_add, Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun _ _ ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
        simp only [Submodule.coe_smul, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
          RingHom.id_apply]
        split_ifs <;> simp }
  have : ∀ _ : Fin r × {j : Fin r // P j}, Module.Finite F Δ := fun _ ↦ inferInstance
  exact ⟨J, by rw [← eJ.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul]⟩

/-- **Repaired Jacobson Theorem 1.3.16 (prime-degree division criterion)**: for a prime `q`, a
finite-dimensional central division `C`-algebra `A`, `σ : A ≃ₐ[F] A` of inner order `q` with
`F = C ∩ Fix(σ)`, and `a : Aˣ` with `σ a = a` and `(σ ^ q) x = a * x * a⁻¹`,
`GeneralizedCyclicAlgebra σ q a` is a division ring (every nonzero element is a unit) iff `a` is
not a Lam–Leroy skew `q`-th power `normPower σ.toAlgHom 0 b q` for any `b : A`. -/
theorem isDivision_generalizedCyclicAlgebra_iff_of_prime {F C A : Type*} [Field F] [Field C]
    [Algebra F C] [DivisionRing A] [Algebra F A] [Algebra C A] [IsScalarTower F C A]
    [Algebra.IsCentral C A] [FiniteDimensional C A]
    (σ : A ≃ₐ[F] A) (q : ℕ) [Fact q.Prime] (a : Aˣ)
    (hfix : ∀ c : C, σ (algebraMap C A c) = algebraMap C A c ↔ c ∈ Set.range (algebraMap F C))
    (hord : σ.toRingEquiv.innerOrder = q) (ha_fix : σ (a : A) = (a : A))
    (ha_conj : ∀ x : A, (σ ^ q) x = (a : A) * x * (↑a⁻¹ : A)) :
    (∀ z : GeneralizedCyclicAlgebra σ q a, z ≠ 0 → IsUnit z) ↔
      ∀ b : A, normPower σ.toAlgHom 0 b q ≠ (a : A) := by
  have hq_prime : q.Prime := Fact.out
  have hq_pos : 0 < q := hq_prime.pos
  have hq_two : 2 ≤ q := hq_prime.two_le
  set B := GeneralizedCyclicAlgebra σ q a
  set f : OreExtension σ.toAlgHom 0 := X ^ q - OreExtension.C (a : A)
  obtain ⟨hfinC, _⟩ := finrank_eq_innerOrder_of_fixed_center C σ hfix hq_pos hord
  let _ : FiniteDimensional F C := hfinC
  have _ : FiniteDimensional F A := Module.Finite.trans C A
  have _ : FiniteDimensional F B :=
    finiteDimensional_of_finiteDimensional σ q a hq_pos ha_fix ha_conj
  have _ : IsSimpleRing B :=
    isSimpleRing_generalizedCyclicAlgebra C σ q a hq_pos hord ha_fix ha_conj
  have _ : Algebra.IsCentral F B :=
    isCentral_generalizedCyclicAlgebra σ q a hq_pos hfix hord ha_fix ha_conj
  have hrankB : Module.finrank F B = q * Module.finrank F A :=
    finrank_over_base σ q a hq_pos ha_fix ha_conj
  have hrankA_pos : 0 < Module.finrank F A := Module.finrank_pos
  constructor
  · intro hdiv b hb
    have hse : skewEval (σ := σ.toAlgHom) (δ := 0) b f = 0 := by simp [f, hb]
    obtain ⟨s, hs⟩ := (skewEval_eq_zero_iff_exists_mul_X_sub_C b f).mp hse
    have hs_ne : s ≠ 0 := fun h0 ↦ (monic_relPoly σ q a hq_pos).ne_zero <| by
      change f = 0; rw [hs, h0, zero_mul]
    have hs_deg : s.natDegree < q := by
      have hdeg := (monic_X_sub_C (σ := σ.toAlgHom) (δ := 0) b).natDegree_mul hs_ne
      rw [← hs, natDegree_relPoly σ q a hq_pos, natDegree_X_sub_C] at hdeg; omega
    have hmks_ne : mk σ q a s ≠ 0 := fun h0 ↦ hs_ne <|
      eq_zero_of_mem_relPoly_of_natDegree_lt σ q a hq_pos ha_fix ha_conj
        ((mk_eq_zero_iff σ q a s).mp h0) hs_deg
    have hmkxb_ne : mk σ q a (X - OreExtension.C b) ≠ 0 := fun h0 ↦
      (monic_X_sub_C b).ne_zero <|
        eq_zero_of_mem_relPoly_of_natDegree_lt σ q a hq_pos ha_fix ha_conj
          ((mk_eq_zero_iff σ q a _).mp h0) (by rw [natDegree_X_sub_C]; omega)
    have hprod : mk σ q a s * mk σ q a (X - OreExtension.C b) = 0 := by
      rw [← map_mul, ← hs]; exact mk_rel σ q a
    obtain ⟨u, hu⟩ := hdiv (mk σ q a s) hmks_ne
    have hzero := congrArg (fun x ↦ (↑u⁻¹ : B) * x) hprod
    rw [mul_zero, ← mul_assoc, ← hu, Units.inv_mul, one_mul] at hzero
    exact hmkxb_ne hzero
  · intro hno
    by_contra hnotdiv; push Not at hnotdiv
    obtain ⟨z₀, hz₀_ne, hz₀_nu⟩ := hnotdiv
    obtain ⟨r, hr_nz, Δ, hΔdiv, hΔalg, hΔcent, hΔfin, hrank_mat, ⟨eW⟩⟩ :=
      IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing F B
    let _ := hr_nz; let _ := hΔdiv; let _ := hΔalg; let _ := hΔcent; let _ := hΔfin
    have hr_pos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
    have hr_gt_one : 1 < r := by
      by_contra hle; have hr1 : r = 1 := by omega
      subst hr1
      let e1 : Matrix (Fin 1) (Fin 1) Δ ≃ₐ[F] Δ :=
        { toFun := fun M ↦ M 0 0, invFun := fun d ↦ Matrix.of fun _ _ ↦ d
          left_inv := fun M ↦ by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; rfl
          right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ by simp [Matrix.mul_apply]
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      let eD := eW.trans e1
      have hzD : eD z₀ ≠ 0 := fun h ↦ hz₀_ne (eD.injective (h.trans (map_zero eD).symm))
      have hu : IsUnit (eD.symm (eD z₀)) := (IsUnit.mk0 (eD z₀) hzD).map (eD.symm : Δ →* B)
      rw [AlgEquiv.symm_apply_apply] at hu; exact hz₀_nu hu
    obtain ⟨L_mat, hrankL_mat⟩ := exists_colIdeal_matrix (F := F) (Δ := Δ) r (· = 0)
    obtain ⟨M_mat, hrankM_mat⟩ := exists_colIdeal_matrix (F := F) (Δ := Δ) r (· ≠ 0)
    rw [Fintype.card_subtype_eq, mul_one] at hrankL_mat
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq] at hrankM_mat
    let comapEquiv : ∀ J : Ideal (Matrix (Fin r) (Fin r) Δ),
        ((Ideal.comap eW.toRingHom J).restrictScalars F) ≃ₗ[F] (J.restrictScalars F) := fun J ↦
      { toFun := fun x ↦ ⟨eW x.val, x.property⟩
        invFun := fun y ↦ ⟨eW.symm y.val, by
          change eW (eW.symm y.val) ∈ J; rw [eW.apply_symm_apply]; exact y.property⟩
        left_inv := fun x ↦ Subtype.ext (eW.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (eW.apply_symm_apply y.val)
        map_add' := fun _ _ ↦ Subtype.ext (map_add eW _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul eW _ _) }
    let L : Ideal B := Ideal.comap eW.toRingHom L_mat
    let _ : Module A (L.restrictScalars F) := Module.compHom L (inc σ q a).toRingHom
    have _ : IsScalarTower F A (L.restrictScalars F) :=
      ⟨fun k x l ↦ Subtype.ext (by
        change inc σ q a (k • x) * l.val = k • (inc σ q a x * l.val)
        rw [map_smul, smul_mul_assoc])⟩
    obtain ⟨d, hd⟩ :=
      finrank_mul_of_divisionRing_module (F := F) (A := A) (M := L.restrictScalars F)
    have hrankL : Module.finrank F (L.restrictScalars F) = r * Module.finrank F Δ := by
      rw [(comapEquiv L_mat).finrank_eq, hrankL_mat]
    have hrd : r * d = q := Nat.eq_of_mul_eq_mul_right hrankA_pos <| by
      rw [mul_assoc, ← hd, hrankL, ← mul_assoc, ← sq, ← hrank_mat, hrankB]
    have hr_eq_q : r = q :=
      (hq_prime.eq_one_or_self_of_dvd r ⟨d, hrd.symm⟩).resolve_left (by omega)
    have hqΔ : q * Module.finrank F Δ = Module.finrank F A :=
      Nat.eq_of_mul_eq_mul_left hq_pos <| calc
        q * (q * Module.finrank F Δ) = r ^ 2 * Module.finrank F Δ := by rw [hr_eq_q, sq, mul_assoc]
        _ = Module.finrank F B := hrank_mat.symm
        _ = q * Module.finrank F A := hrankB
    let M : Ideal B := Ideal.comap eW.toRingHom M_mat
    have hrankM : Module.finrank F (M.restrictScalars F) = (q - 1) * Module.finrank F A := calc
      Module.finrank F (M.restrictScalars F) = r * (r - 1) * Module.finrank F Δ := by
        rw [(comapEquiv M_mat).finrank_eq, hrankM_mat]
      _ = (q - 1) * (q * Module.finrank F Δ) := by rw [hr_eq_q]; ring
      _ = (q - 1) * Module.finrank F A := by rw [hqΔ]
    let I : Ideal (OreExtension σ.toAlgHom 0) := Ideal.comap (mk σ q a).toRingHom M
    have hf_mem : f ∈ I := by change mk σ q a f ∈ M; rw [mk_rel]; exact M.zero_mem
    have hI_ne : I ≠ ⊥ := fun hI0 ↦
      (monic_relPoly σ q a hq_pos).ne_zero (by rwa [hI0, Ideal.mem_bot] at hf_mem)
    obtain ⟨g, hg_monic, hIg⟩ := exists_monic_span_singleton_of_ne_bot hI_ne
    let ψ : OreExtension σ.toAlgHom 0 →ₗ[F] (B ⧸ M.restrictScalars F) :=
      (M.restrictScalars F).mkQ.comp (mk σ q a).toLinearMap
    have hψ_ker : LinearMap.ker ψ = I.restrictScalars F := by
      ext p; simp [ψ, I, Submodule.Quotient.mk_eq_zero]
    let eQuot : (OreExtension σ.toAlgHom 0 ⧸ I.restrictScalars F) ≃ₗ[F] (B ⧸ M.restrictScalars F) :=
      (Submodule.quotEquivOfEq _ _ hψ_ker.symm).trans
        (ψ.quotKerEquivOfSurjective ((Submodule.mkQ_surjective _).comp (mk_surjective σ q a)))
    have hrankQ : Module.finrank F (B ⧸ M.restrictScalars F) = Module.finrank F A := by
      have hadd := Submodule.finrank_quotient_add_finrank (M.restrictScalars F)
      rw [hrankM, hrankB] at hadd
      have hq1 : q - 1 + 1 = q := by omega
      have hsum : (q - 1) * Module.finrank F A + Module.finrank F A = q * Module.finrank F A := by
        rw [← add_one_mul, hq1]
      omega
    have hg_deg : g.natDegree = 1 := Nat.eq_of_mul_eq_mul_right hrankA_pos <| calc
      g.natDegree * Module.finrank F A =
          Module.finrank F (OreExtension σ.toAlgHom 0 ⧸ I.restrictScalars F) := by
        rw [hIg]; exact (ideal_quotient_finrank_eq_natDegree_mul hg_monic).symm
      _ = Module.finrank F (B ⧸ M.restrictScalars F) := eQuot.finrank_eq
      _ = 1 * Module.finrank F A := by rw [one_mul, hrankQ]
    let b : A := -coeff g 0
    have hg_eq : g = X - OreExtension.C b := by
      refine OreExtension.ext fun n ↦ ?_
      match n with
      | 0 => simp [b]
      | 1 =>
        have hlc : coeff g 1 = 1 := by
          rw [← hg_deg, ← leadingCoeff_def]; exact monic_iff.mp hg_monic
        simp [hlc]
      | n + 2 =>
        rw [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < n + 2), coeff_sub, coeff_X,
          coeff_C]
        simp
    rw [hIg, hg_eq] at hf_mem
    have hse := (skewEval_eq_zero_iff_mem_span b f).mpr hf_mem
    simp only [f, map_sub, skewEval_X_pow, skewEval_C, sub_eq_zero] at hse
    exact hno b hse

end PrimeDegreeDivision

/-! ### 6. Concrete nontrivial positive and negative witnesses -/

section Witnesses

open TauCeti.OreExtension GeneralizedCyclicAlgebra

private theorem complex_conjAe_fixed_iff (c : ℂ) :
    Complex.conjAe c = c ↔ c ∈ Set.range (algebraMap ℝ ℂ) := by
  constructor
  · intro h
    have him : c.im = 0 := by
      have h1 := congrArg Complex.im h
      change (starRingEnd ℂ c).im = c.im at h1
      rw [Complex.conj_im] at h1; linarith
    exact ⟨c.re, Complex.ext rfl (by simpa using him.symm)⟩
  · rintro ⟨r, rfl⟩; exact Complex.conjAe.commutes r

/-- Complex conjugation on `ℂ` is not an inner ring automorphism and has exact inner order `2`,
while `RingEquiv.refl ℂ` is inner and has inner order `1`. -/
theorem not_isInner_conjAe_and_innerOrder_eq_two :
    ¬ Complex.conjAe.toRingEquiv.IsInner ∧
      Complex.conjAe.toRingEquiv.innerOrder = 2 ∧
      (RingEquiv.refl ℂ).IsInner ∧
      (RingEquiv.refl ℂ).innerOrder = 1 := by
  have hne : Complex.conjAe.toRingEquiv ≠ 1 := fun h ↦ by
    have him := congrArg Complex.im (DFunLike.congr_fun h Complex.I)
    simp at him; norm_num at him
  have hnot : ¬ Complex.conjAe.toRingEquiv.IsInner := by
    rwa [RingEquiv.isInner_iff_eq_one_of_comm]
  have hsq : Complex.conjAe.toRingEquiv ^ 2 = 1 := by
    ext x; simp [pow_two, RingAut.mul_apply]
  have hord2 : Complex.conjAe.toRingEquiv.innerOrder = 2 := by
    rw [RingEquiv.innerOrder_eq_iff (by norm_num : 0 < 2)]
    refine ⟨by rw [hsq]; exact RingEquiv.isInner_one, fun k hk0 hk2 ↦ ?_⟩
    have hk1 : k = 1 := by omega
    subst hk1; simpa only [pow_one] using hnot
  exact ⟨hnot, hord2, RingEquiv.isInner_refl,
    RingEquiv.innerOrder_eq_one_iff.mpr RingEquiv.isInner_refl⟩

private theorem complex_generalizedCyclic_csa (a : ℂˣ) (ha_fix : Complex.conjAe (a : ℂ) = a) :
    IsSimpleRing (GeneralizedCyclicAlgebra Complex.conjAe 2 a) ∧
      Algebra.IsCentral ℝ (GeneralizedCyclicAlgebra Complex.conjAe 2 a) ∧
      Module.finrank ℝ (GeneralizedCyclicAlgebra Complex.conjAe 2 a) = 4 ∧
      deg ℝ (GeneralizedCyclicAlgebra Complex.conjAe 2 a) = 2 ∧
      ((∀ z : GeneralizedCyclicAlgebra Complex.conjAe 2 a, z ≠ 0 → IsUnit z) ↔
        ∀ b : ℂ, normPower Complex.conjAe.toAlgHom 0 b 2 ≠ (a : ℂ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hord := not_isInner_conjAe_and_innerOrder_eq_two.2.1
  have ha_conj : ∀ x : ℂ, (Complex.conjAe ^ 2) x = (a : ℂ) * x * (↑a⁻¹ : ℂ) := fun x ↦ by
    rw [pow_two, AlgEquiv.mul_apply, mul_comm (a : ℂ) x, mul_assoc, Units.mul_inv, mul_one]; simp
  exact ⟨isSimpleRing_generalizedCyclicAlgebra ℂ Complex.conjAe 2 a (by norm_num)
      hord ha_fix ha_conj,
    isCentral_generalizedCyclicAlgebra (C := ℂ) Complex.conjAe 2 a (by norm_num)
      complex_conjAe_fixed_iff hord ha_fix ha_conj,
    by rw [finrank_generalizedCyclicAlgebra (C := ℂ) Complex.conjAe 2 a (by norm_num)
        complex_conjAe_fixed_iff hord ha_fix ha_conj, Module.finrank_self]; norm_num,
    by rw [deg_generalizedCyclicAlgebra (C := ℂ) Complex.conjAe 2 a (by norm_num)
        complex_conjAe_fixed_iff hord ha_fix ha_conj, deg_self, mul_one],
    isDivision_generalizedCyclicAlgebra_iff_of_prime (C := ℂ) Complex.conjAe 2 a
      complex_conjAe_fixed_iff hord ha_fix ha_conj⟩

/-- **Division witness**: `ℂ[t; conj] / (t^2 + 1)` over `ℝ` (Hamilton's quaternions) is a central
simple `ℝ`-algebra of dimension `4` and degree `2` in which every nonzero element is a unit. -/
theorem isDivision_generalizedCyclicAlgebra_complex_neg_one :
    IsSimpleRing (GeneralizedCyclicAlgebra Complex.conjAe 2 (-1 : ℂˣ)) ∧
      Algebra.IsCentral ℝ (GeneralizedCyclicAlgebra Complex.conjAe 2 (-1 : ℂˣ)) ∧
      Module.finrank ℝ (GeneralizedCyclicAlgebra Complex.conjAe 2 (-1 : ℂˣ)) = 4 ∧
      deg ℝ (GeneralizedCyclicAlgebra Complex.conjAe 2 (-1 : ℂˣ)) = 2 ∧
      (∀ z : GeneralizedCyclicAlgebra Complex.conjAe 2 (-1 : ℂˣ), z ≠ 0 → IsUnit z) := by
  obtain ⟨h1, h2, h3, h4, hiff⟩ := complex_generalizedCyclic_csa (-1 : ℂˣ) (by simp)
  refine ⟨h1, h2, h3, h4, hiff.mpr fun b hb ↦ ?_⟩
  have hnp : normPower Complex.conjAe.toAlgHom 0 b 2 = (starRingEnd ℂ) b * b := by
    rw [normPower_succ, normPower_one]; simp
  rw [hnp] at hb
  have hre := congrArg Complex.re hb
  simp [Complex.mul_re] at hre
  nlinarith [sq_nonneg b.re, sq_nonneg b.im]

/-- **Split non-division witness**: `ℂ[t; conj] / (t^2 - 1)` over `ℝ` (isomorphic to `M₂(ℝ)`) is a
central simple `ℝ`-algebra of dimension `4` and degree `2` that is not a division ring. -/
theorem not_isDivision_generalizedCyclicAlgebra_complex_one :
    IsSimpleRing (GeneralizedCyclicAlgebra Complex.conjAe 2 (1 : ℂˣ)) ∧
      Algebra.IsCentral ℝ (GeneralizedCyclicAlgebra Complex.conjAe 2 (1 : ℂˣ)) ∧
      Module.finrank ℝ (GeneralizedCyclicAlgebra Complex.conjAe 2 (1 : ℂˣ)) = 4 ∧
      deg ℝ (GeneralizedCyclicAlgebra Complex.conjAe 2 (1 : ℂˣ)) = 2 ∧
      ¬ (∀ z : GeneralizedCyclicAlgebra Complex.conjAe 2 (1 : ℂˣ), z ≠ 0 → IsUnit z) := by
  obtain ⟨h1, h2, h3, h4, hiff⟩ := complex_generalizedCyclic_csa (1 : ℂˣ) (by simp)
  exact ⟨h1, h2, h3, h4, by
    rw [hiff]; push Not; exact ⟨1, by rw [normPower_succ, normPower_one]; simp⟩⟩

end Witnesses

end TauCeti.Algebra
