module

public import PaperLib.NumberTheory.ModularForms.UniformizerDescent
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Congruence
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Asymptotics
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
public import Mathlib.NumberTheory.ModularForms.Discriminant

import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Meromorphic
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.ModularInvariant
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.NielsenCore
import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# Modular Units on Modular Curves and Kubert--Lang Theorem

For `H ≤ SL(2, ℤ)` with modular curve `X_H := (H.map sl2zToPSL2R).CompactifiedQuotient`, the
modular units are the units of `MeromorphicFunction X_H` with neither zeros nor poles on `ℍ`.
Principal divisors embed modular units modulo `ℂˣ` into degree-zero cuspidal divisors when `H`
has finite index. We also prove an asymptotic cusp-order bridge, Siegel-product descent and cusp
orders, the Kubert--Lang forward criterion for `Nat.Coprime N 6`, and sharpness witnesses at
levels `1`, `2`, and `5`.

## Main declarations

* `ModularForm.cuspidalDivisors`, `ModularForm.modularUnitSubgroup`, `ModularForm.constantUnits`,
  `ModularForm.modularUnitDivisorHom`, `ModularForm.ker_modularUnitDivisorHom`
* `ModularForm.IsModularUnit`, `ModularForm.isModularUnit_iff_mdifferentiable`,
  `ModularForm.isModularUnit_of_le`
* `Subgroup.CompactifiedQuotient.order_ofCusp_eq_of_tendsto_norm_div_rpow`
* `ModularForm.siegelFunction_neg_vec`, `ModularForm.exists_meromorphicFunction_siegelProd`,
  `ModularForm.order_ofCusp_siegelProd`, `ModularForm.isModularUnit_siegelProd_of_kubertLang`
* `ModularForm.constantUnits_Gamma_one_eq_top`,
  `ModularForm.modularUnitSubgroup_Gamma_one_eq_constantUnits`,
  `ModularForm.not_forall_kubertLang_forward_Gamma_two`,
  `ModularForm.exists_meromorphicFunction_Gamma_five_zero_interior_not_siegelProd`

## References

* Elvira Lupoian, *Modular Units on $X_{1}( p)$ and Quotients of the Cuspidal Group*,
  arXiv:2502.04084 (2025) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Asymptotics Complex Filter Function Matrix MulAction OnePoint Set Topology
open UpperHalfPlane hiding I
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open scoped Manifold MatrixGroups ModularForm

namespace Subgroup.CompactifiedQuotient

/-- **Asymptotic cusp-order bridge.** If `G ≠ 0` on `ΓP.CompactifiedQuotient` agrees with `f`
eventually in `D`'s scaling coordinate and `‖f (D.scaling⁻¹ • τ)‖ / ‖exp (2π i τ)‖ ^ α → L ≠ 0`
as `Im τ → ∞`, then `order (ofCusp D.cuspOrbit) G` is an integer `k` with `(k : ℝ) = D.width * α`.
-/
theorem order_ofCusp_eq_of_tendsto_norm_div_rpow {ΓP : Subgroup PSL(2, ℝ)}
    [DiscreteTopology ΓP] (D : ΓP.CuspDatum)
    {G : MeromorphicFunction ΓP.CompactifiedQuotient} (hG : G ≠ 0) {f : ℍ → ℂ}
    (hGf : ∀ᶠ z : ℍ in atImInfty,
      G (ofQuotient (Quotient.mk _ (D.scaling⁻¹ • z))) = (f (D.scaling⁻¹ • z) : OnePoint ℂ))
    {α L : ℝ} (hL : L ≠ 0)
    (htend : Tendsto (fun τ : ℍ ↦
        ‖f (D.scaling⁻¹ • τ)‖ / ‖cexp (2 * Real.pi * I * (τ : ℂ))‖ ^ α)
      atImInfty (𝓝 L)) :
    ∃ k : ℤ,
      MeromorphicFunction.order (ofCusp D.cuspOrbit) G = (k : WithTop ℤ) ∧
        (k : ℝ) = D.width * α := by
  let fG : ℍ → ℂ := fun z ↦ G.finitePart (ofQuotient (Quotient.mk _ (D.scaling⁻¹ • z)))
  let h : ℂ → ℂ := UpperHalfPlane.cuspFunction D.width fG
  have hper : Periodic (fG ∘ ofComplex) D.width :=
    TauCeti.Subgroup.CuspDatum.periodic_comp_ofComplex_inv_smul D
      (fun z ↦ G.finitePart (ofQuotient (Quotient.mk _ z))) fun g z ↦
        congrArg (fun p ↦ G.finitePart (ofQuotient p))
          (Quotient.sound (orbitRel_apply.mpr (mem_orbit z (g : ΓP))))
  have hmero : _root_.MeromorphicAt h 0 := meromorphicAt_cuspFunction_finitePart D G
  have hord_eq :
      MeromorphicFunction.order (ofCusp D.cuspOrbit) G = _root_.meromorphicOrderAt h 0 := by
    rw [← orderTop_laurentQExpansion D G, laurentQExpansion_apply,
      TauCeti.UpperHalfPlane.orderTop_laurentQExpansion hmero]
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp
    (hord_eq ▸ (MeromorphicFunction.order (ofCusp D.cuspOrbit)).ne_top_iff.mpr hG)
  obtain ⟨g, hg_an, hg_ne, hg_eq⟩ := (meromorphicOrderAt_eq_int_iff hmero).mp hk.symm
  let q : ℍ → ℂ := fun τ ↦ Periodic.qParam D.width τ
  let u : ℍ → ℝ := fun τ ↦ ‖cexp (2 * Real.pi * I * (τ : ℂ))‖
  have hq_ne (τ : ℍ) : q τ ≠ 0 := Complex.exp_ne_zero _
  have hu_pos (τ : ℍ) : 0 < u τ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hq_tend : Tendsto q atImInfty (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨UpperHalfPlane.qParam_tendsto_atImInfty D.width_pos, .of_forall hq_ne⟩
  have hq_norm (τ : ℍ) : ‖q τ‖ = u τ ^ (1 / D.width) := by
    simp only [q, u, Periodic.norm_qParam, Complex.norm_exp_two_pi_mul_I_mul, coe_im,
      ← Real.exp_mul]
    congr 1; ring
  have hlim_g : Tendsto (fun τ : ℍ ↦ ‖f (D.scaling⁻¹ • τ)‖ / ‖q τ‖ ^ (k : ℝ))
      atImInfty (𝓝 ‖g 0‖) := by
    refine ((hg_an.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds).comp hq_tend).congr' ?_
    filter_upwards [hGf.mono fun _ hz ↦ MeromorphicFunction.finitePart_of_eq_coe hz,
      hq_tend.eventually hg_eq] with τ hτ1 hτ2
    have hhq : h (q τ) = G.finitePart (ofQuotient (Quotient.mk _ (D.scaling⁻¹ • τ))) :=
      UpperHalfPlane.eq_cuspFunction τ D.width_pos.ne' hper
    dsimp only [Function.comp_apply]
    rw [← hτ1, ← hhq, hτ2, sub_zero, smul_eq_mul, norm_mul, norm_zpow,
      ← Real.rpow_intCast (‖q τ‖) k,
      mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hq_ne τ)) _).ne']
  have hpow_lim : Tendsto (fun τ : ℍ ↦ u τ ^ (α - (k : ℝ) / D.width))
      atImInfty (𝓝 (‖g 0‖ / L)) := by
    refine (hlim_g.div htend hL).congr' ?_
    filter_upwards [htend.eventually (isOpen_ne.mem_nhds hL)] with τ hτ
    dsimp only [Pi.div_apply]
    have hfn : ‖f (D.scaling⁻¹ • τ)‖ ≠ 0 := fun hf0 ↦ hτ (by simp [hf0])
    have hqk : ‖q τ‖ ^ (k : ℝ) = u τ ^ ((k : ℝ) / D.width) := by
      rw [hq_norm τ, ← Real.rpow_mul (hu_pos τ).le, one_div, inv_mul_eq_div]
    rw [hqk, Real.rpow_sub (hu_pos τ)]
    change (‖f (D.scaling⁻¹ • τ)‖ / u τ ^ ((k : ℝ) / D.width)) /
      (‖f (D.scaling⁻¹ • τ)‖ / u τ ^ α) = u τ ^ α / u τ ^ ((k : ℝ) / D.width)
    field_simp [hfn, (Real.rpow_pos_of_pos (hu_pos τ) _).ne']
  have hβ_zero : α - (k : ℝ) / D.width = 0 := by
    by_contra hβ
    have htexp (τ : ℍ) : u τ ^ (α - (k : ℝ) / D.width) =
        Real.exp (-(2 * Real.pi * (α - (k : ℝ) / D.width)) * τ.im) := by
      simp only [u, Complex.norm_exp_two_pi_mul_I_mul, coe_im, ← Real.exp_mul]
      congr 1; ring
    have hlim_exp : Tendsto (fun τ : ℍ ↦
        Real.exp (-(2 * Real.pi * (α - (k : ℝ) / D.width)) * τ.im))
        atImInfty (𝓝 (‖g 0‖ / L)) := by simpa only [htexp] using hpow_lim
    have him : Tendsto (fun τ : ℍ ↦ τ.im) atImInfty atTop := tendsto_comap
    rcases lt_or_gt_of_ne hβ with hneg | hpos
    · exact not_tendsto_atTop_of_tendsto_nhds hlim_exp (Real.tendsto_exp_atTop.comp
        (him.const_mul_atTop (neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos two_pos Real.pi_pos)
          hneg))))
    · exact div_ne_zero (norm_ne_zero_iff.mpr hg_ne) hL (tendsto_nhds_unique hlim_exp
        (Real.tendsto_exp_atBot.comp (him.const_mul_atTop_of_neg
          (neg_neg_of_pos (mul_pos (mul_pos two_pos Real.pi_pos) hpos)))))
  refine ⟨k, hord_eq.trans hk.symm, ?_⟩
  rw [sub_eq_zero.mp hβ_zero, mul_div_cancel₀ _ D.width_pos.ne']

end Subgroup.CompactifiedQuotient

namespace ModularForm

/-! ### Cuspidal Divisors, Modular Unit Subgroup, and Analytic Characterization -/

/-- The subgroup of degree-zero Weil divisors on `(H.map sl2zToPSL2R).CompactifiedQuotient`
supported on the cusps. -/
def cuspidalDivisors (H : Subgroup SL(2, ℤ)) :
    AddSubgroup (WeilDivisor (H.map sl2zToPSL2R).CompactifiedQuotient) where
  carrier := {D : WeilDivisor (H.map sl2zToPSL2R).CompactifiedQuotient |
    WeilDivisor.degree D = 0 ∧
      (D.support : Set (H.map sl2zToPSL2R).CompactifiedQuotient) ⊆
        Set.range Subgroup.CompactifiedQuotient.ofCusp}
  zero_mem' := ⟨map_zero WeilDivisor.degree, fun _ hx ↦ by simp [Finsupp.support_zero] at hx⟩
  add_mem' {D E} hD hE := by
    classical
    refine ⟨by rw [map_add, hD.1, hE.1, add_zero],
      (Finset.coe_subset.mpr Finsupp.support_add).trans ?_⟩
    rw [Finset.coe_union]; exact Set.union_subset hD.2 hE.2
  neg_mem' {D} hD := ⟨by rw [map_neg, hD.1, neg_zero], by
    simpa only [Finsupp.support_neg] using hD.2⟩

/-- Membership criterion in `ModularForm.cuspidalDivisors`. -/
@[simp]
theorem mem_cuspidalDivisors {H : Subgroup SL(2, ℤ)}
    {D : WeilDivisor (H.map sl2zToPSL2R).CompactifiedQuotient} :
    D ∈ cuspidalDivisors H ↔ WeilDivisor.degree D = 0 ∧
      (D.support : Set (H.map sl2zToPSL2R).CompactifiedQuotient) ⊆
        Set.range Subgroup.CompactifiedQuotient.ofCusp := Iff.rfl

/-- The subgroup of modular units in
`(MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ`: units having neither zeros nor
poles on `ℍ`. -/
def modularUnitSubgroup (H : Subgroup SL(2, ℤ)) :
    Subgroup (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ where
  carrier := {u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ | ∀ z : ℍ,
    (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
    (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) ≠ ∞}
  one_mem' _ := ⟨by simp, by simp⟩
  mul_mem' {u v} hu hv z := by
    rw [Units.val_mul, MeromorphicFunction.mul_apply (hu z).2 (hv z).2]
    refine ⟨fun h0 ↦ ?_, OnePoint.coe_ne_infty _⟩
    rcases mul_eq_zero.mp (OnePoint.coe_injective h0) with h | h
    · exact (hu z).1 (by rw [← MeromorphicFunction.coe_finitePart (hu z).2, h])
    · exact (hv z).1 (by rw [← MeromorphicFunction.coe_finitePart (hv z).2, h])
  inv_mem' {u} hu z := by
    rw [Units.val_inv_eq_inv_val, MeromorphicFunction.inv_apply (hu z).2 (hu z).1]
    refine ⟨fun h0 ↦ (hu z).1 ?_, OnePoint.coe_ne_infty _⟩
    rw [← MeromorphicFunction.coe_finitePart (hu z).2, inv_eq_zero.mp (OnePoint.coe_injective h0)]

/-- Membership criterion in `ModularForm.modularUnitSubgroup`. -/
@[simp]
theorem mem_modularUnitSubgroup {H : Subgroup SL(2, ℤ)}
    {u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ} :
    u ∈ modularUnitSubgroup H ↔ ∀ z : ℍ,
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) ≠ ∞ := Iff.rfl

private def constantUnitHom (H : Subgroup SL(2, ℤ)) : ℂˣ →* modularUnitSubgroup H where
  toFun c :=
    ⟨Units.map (algebraMap ℂ (MeromorphicFunction
        (H.map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom c,
      mem_modularUnitSubgroup.mpr fun _ ↦ by simp [c.ne_zero]⟩
  map_one' := by ext x; simp
  map_mul' _ _ := by ext x; simp

/-- The subgroup of nonzero constant modular units on `(H.map sl2zToPSL2R).CompactifiedQuotient`. -/
def constantUnits (H : Subgroup SL(2, ℤ)) : Subgroup (modularUnitSubgroup H) :=
  (constantUnitHom H).range

/-- Membership criterion in `ModularForm.constantUnits`. -/
@[simp]
theorem mem_constantUnits {H : Subgroup SL(2, ℤ)} {u : modularUnitSubgroup H} :
    u ∈ constantUnits H ↔ ∃ c : ℂˣ,
      algebraMap ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) (c : ℂ) =
        ((u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ) :
          MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) := by
  simp only [constantUnits, MonoidHom.mem_range, constantUnitHom, MonoidHom.coe_mk,
    OneHom.coe_mk, Subtype.ext_iff, Units.ext_iff, Units.coe_map]
  rfl

/-- The principal divisor homomorphism from modular units to degree-zero cuspidal divisors. -/
def modularUnitDivisorHom (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    Additive (modularUnitSubgroup H) →+ cuspidalDivisors H where
  toFun u :=
    let _ := H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
    ⟨(MeromorphicFunction.orderSystem _).principalDivisor (Additive.ofMul u.toMul.val), by
      refine mem_cuspidalDivisors.mpr ⟨MeromorphicFunction.degree_principalDivisor _, fun x hx ↦ ?_⟩
      rw [SetLike.mem_coe, MeromorphicFunction.mem_support_principalDivisor_orderSystem_iff] at hx
      cases x with
      | ofQuotient p =>
        induction p using Quotient.inductionOn with
        | h z =>
          have hzu := mem_modularUnitSubgroup.mp u.toMul.property z
          rcases hx with h0 | hinf <;> exact absurd ‹_› (by first | exact hzu.1 | exact hzu.2)
      | ofCusp C => exact ⟨C, rfl⟩⟩
  map_zero' := by
    let _ := H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
    exact Subtype.ext (map_zero _)
  map_add' u v := by
    let _ := H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
    exact Subtype.ext (map_add _ _ _)

/-- The coefficient of `modularUnitDivisorHom H u` at `x` equals the meromorphic order of `u` at
`x`. -/
theorem coeff_modularUnitDivisorHom (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (u : Additive (modularUnitSubgroup H)) (x : (H.map sl2zToPSL2R).CompactifiedQuotient) :
    (WeilDivisor.coeff ((modularUnitDivisorHom H u : cuspidalDivisors H) : WeilDivisor _) x :
        WithTop ℤ) =
      MeromorphicFunction.order x
        ((u.toMul : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ) :
          MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) := by
  let _ := H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  exact MeromorphicFunction.coe_coeff_principalDivisor_orderSystem _ x

/-- The kernel of `modularUnitDivisorHom H` consists precisely of the nonzero constant functions. -/
theorem ker_modularUnitDivisorHom (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    (modularUnitDivisorHom H).ker = (constantUnits H).toAddSubgroup := by
  let _ := H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  ext u
  rw [AddMonoidHom.mem_ker, Additive.mem_toAddSubgroup, mem_constantUnits]
  constructor
  · intro hker
    have hdiv : ((modularUnitDivisorHom H u : cuspidalDivisors H) :
        WeilDivisor (H.map sl2zToPSL2R).CompactifiedQuotient) = 0 := congrArg Subtype.val hker
    obtain ⟨c, hc⟩ := MeromorphicFunction.exists_algebraMap_eq_of_forall_ne_infty
      fun x : (H.map sl2zToPSL2R).CompactifiedQuotient ↦ by
        have h : (WeilDivisor.coeff ((modularUnitDivisorHom H u : cuspidalDivisors H) :
            WeilDivisor _) x : WithTop ℤ) = 0 := by rw [hdiv, WeilDivisor.coeff_zero]; rfl
        rw [coeff_modularUnitDivisorHom] at h
        exact (MeromorphicFunction.order_eq_zero_iff.mp h).2
    exact ⟨Units.mk0 c fun h0 ↦ u.toMul.val.ne_zero (by rw [← hc, h0, map_zero]), hc⟩
  · rintro ⟨c, hc⟩
    apply Subtype.ext; apply WeilDivisor.ext; intro x; apply WithTop.coe_injective
    simp only [coeff_modularUnitDivisorHom, ← hc, MeromorphicFunction.order_algebraMap c.ne_zero,
      AddSubgroup.coe_zero, WeilDivisor.coeff_zero, WithTop.coe_zero]

/-- Predicate asserting that `f : ℍ → ℂ` descends to a unit of `MeromorphicFunction X_H` with
neither zeros nor poles on `ℍ`. -/
def IsModularUnit (H : Subgroup SL(2, ℤ)) (f : ℍ → ℂ) : Prop :=
  ∃ u ∈ modularUnitSubgroup H, ∀ z : ℍ,
    (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) = (f z : OnePoint ℂ)

/-- Unfolding definition of `ModularForm.IsModularUnit`. -/
theorem isModularUnit_def (H : Subgroup SL(2, ℤ)) (f : ℍ → ℂ) :
    IsModularUnit H f ↔ ∃ u ∈ modularUnitSubgroup H, ∀ z : ℍ,
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) = (f z : OnePoint ℂ) := Iff.rfl

/-- **Analytic characterization of modular units.** `f : ℍ → ℂ` is a modular unit for `H` iff it
is holomorphic and nonvanishing on `ℍ`, `H`-invariant, and of at most exponential growth at each
cusp orbit. -/
theorem isModularUnit_iff_mdifferentiable (H : Subgroup SL(2, ℤ)) {f : ℍ → ℂ} :
    IsModularUnit H f ↔
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧ (∀ z : ℍ, f z ≠ 0) ∧
        (∀ γ ∈ H, ∀ z : ℍ, f (γ • z) = f z) ∧
        (∀ C : (H.map sl2zToPSL2R).CuspOrbit,
          ∃ (D : (H.map sl2zToPSL2R).CuspDatum) (K : ℤ), D.cuspOrbit = C ∧
            (fun z : ℍ ↦ f (D.scaling⁻¹ • z)) =O[atImInfty]
              fun z ↦ Real.exp (2 * Real.pi * K * z.im / D.width)) := by
  constructor
  · rintro ⟨u, hu, hu_eq⟩
    rw [mem_modularUnitSubgroup] at hu
    let G : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient := u
    have hfin (z : ℍ) :
        G.finitePart (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) = f z :=
      MeromorphicFunction.finitePart_of_eq_coe (hu_eq z)
    have hdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := fun z ↦ by
      rw [show f = fun w : ℍ ↦
          G.finitePart (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ w)) from
        funext fun w ↦ (hfin w).symm]
      exact ((G.mdifferentiableAt_finitePart (hu z).2).comp _
        (Subgroup.CompactifiedQuotient.mdifferentiable_ofQuotient _)).comp z
        (Subgroup.mdifferentiable_quotientMk _ z)
    have hinv (γ : SL(2, ℤ)) (hγ : γ ∈ H) (z : ℍ) : f (γ • z) = f z := OnePoint.coe_injective (by
      rw [← hu_eq (γ • z), ← hu_eq z, Quotient.sound
        ((Subgroup.orbitRel_map_sl2zToPSL2R_iff H).mpr ⟨γ, hγ, rfl⟩)])
    refine ⟨hdiff, fun z hfz ↦ (hu z).1 (by rw [hu_eq z, hfz]), hinv, fun C ↦ ?_⟩
    obtain ⟨D, rfl⟩ := Subgroup.CuspDatum.cuspOrbit_surjective C
    have hstab (g : stabilizer (H.map sl2zToPSL2R) D.cusp) (z : ℍ) : f (g • z) = f z := by
      obtain ⟨γ, hγ, hgp⟩ := Subgroup.mem_map.mp g.val.property
      rw [Subgroup.smul_def, Subgroup.smul_def, ← hgp, UpperHalfPlane.sl2zToPSL2R_smul, hinv γ hγ]
    obtain ⟨-, K, hK⟩ :=
      (TauCeti.Subgroup.CuspDatum.meromorphicAt_cuspExtension_zero_iff D f hstab).mp
        ((Subgroup.CompactifiedQuotient.meromorphicAt_ofCusp_iff D hfin).mp
          (G.meromorphicAt_finitePart _))
    exact ⟨D, K, rfl, hK⟩
  · rintro ⟨hdiff, hne0, hinv, hcusp⟩
    have hinvP (g : H.map sl2zToPSL2R) (z : ℍ) : f (g • z) = f z := by
      obtain ⟨γ, hγ, hgp⟩ := Subgroup.mem_map.mp g.property
      rw [Subgroup.smul_def, ← hgp, UpperHalfPlane.sl2zToPSL2R_smul, hinv γ hγ]
    have hmero (z : ℍ) : TauCeti.RiemannSurface.MeromorphicAt f z := by
      rw [TauCeti.UpperHalfPlane.meromorphicAt_iff_meromorphicAt_comp_ofComplex]
      exact (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hdiff z.im_pos).meromorphicAt
    obtain ⟨F, hF, hpull⟩ := TauCeti.Fuchsian.exists_meromorphicAt_comp_ofQuotient hinvP hmero
      fun C ↦ let ⟨D, K, hDC, hK⟩ := hcusp C; ⟨D, K, hDC, .of_forall fun _ ↦ hdiff _, hK⟩
    let G := MeromorphicFunction.ofMeromorphic hF
    have hcont_quot : Continuous (F ∘ Subgroup.CompactifiedQuotient.ofQuotient) := by
      rw [← MulAction.isOpenQuotientMap_quotientMk.continuous_comp_iff, Function.comp_assoc, hpull]
      exact hdiff.continuous
    have hG_eq (z : ℍ) :
        G (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) = (f z : OnePoint ℂ) := by
      have hcont : ContinuousAt F (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) :=
        Subgroup.CompactifiedQuotient.isOpenEmbedding_ofQuotient.continuousAt_iff.mp
          hcont_quot.continuousAt
      have hFz : F (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) = f z :=
        congrFun hpull z
      simpa only [G, hFz] using MeromorphicFunction.ofMeromorphic_apply_of_continuousAt hF hcont
    let u := Units.mk0 G fun h0 ↦ hne0 UpperHalfPlane.I (OnePoint.coe_injective (by
      simpa [h0] using (hG_eq UpperHalfPlane.I).symm))
    refine ⟨u, mem_modularUnitSubgroup.mpr fun z ↦ ?_, fun z ↦ by simpa [u] using hG_eq z⟩
    change G (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) ≠ _ ∧
      G (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) ≠ ∞
    rw [hG_eq z]
    exact ⟨fun h0 ↦ hne0 z (OnePoint.coe_injective h0), OnePoint.coe_ne_infty _⟩

/-- Pullback of modular units along an inclusion of subgroups `H' ≤ H`. -/
theorem isModularUnit_of_le {H' H : Subgroup SL(2, ℤ)} (hle : H' ≤ H) {f : ℍ → ℂ}
    (hf : IsModularUnit H f) : IsModularUnit H' f := by
  obtain ⟨u, hu, hu_eq⟩ := hf
  rw [mem_modularUnitSubgroup] at hu
  let v := Units.map (Subgroup.compactifiedQuotientComap (Subgroup.map_mono hle)).toMonoidHom u
  have hv (z : ℍ) : (v : MeromorphicFunction (H'.map sl2zToPSL2R).CompactifiedQuotient)
      (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) = (f z : OnePoint ℂ) := by
    simp [v, Subgroup.compactifiedQuotientComap_apply,
      Subgroup.compactifiedQuotientMap_ofQuotient, TauCeti.Setoid.map_of_le_mk, hu_eq z]
  refine ⟨v, mem_modularUnitSubgroup.mpr fun z ↦ ?_, hv⟩
  rw [hv z]; exact ⟨fun h0 ↦ (hu z).1 (by rw [hu_eq z, h0]), OnePoint.coe_ne_infty _⟩

/-! ### Siegel Function Symmetry, Descent, Cusp Orders, and Kubert--Lang Forward -/

/-- Negation symmetry of the Siegel function: `g_{-r}(τ) = -g_r(τ)`. -/
theorem siegelFunction_neg_vec (r : Fin 2 → ℝ) (τ : ℂ) :
    TauCeti.ModularForm.siegelFunction (-r) τ = -TauCeti.ModularForm.siegelFunction r τ := by
  rw [TauCeti.ModularForm.siegelFunction_def, TauCeti.ModularForm.siegelFunction_def]
  set q := cexp (2 * Real.pi * I * τ)
  set w := cexp (2 * Real.pi * I * (r 0 * τ + r 1))
  have hw : cexp (2 * Real.pi * I * (((-r) 0 : ℝ) * τ + ((-r) 1 : ℝ))) = w⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; simp only [Pi.neg_apply]; push_cast; ring
  have hw' : cexp (-(2 * Real.pi * I * (((-r) 0 : ℝ) * τ + ((-r) 1 : ℝ)))) = w := by
    congr 1; simp only [Pi.neg_apply]; push_cast; ring
  have hprod : (∏' n : ℕ, (1 - q ^ (n + 1) * w⁻¹) * (1 - q ^ (n + 1) * w)) =
      ∏' n : ℕ, (1 - q ^ (n + 1) * w) * (1 - q ^ (n + 1) * w⁻¹) :=
    tprod_congr fun _ ↦ mul_comm _ _
  have h1w : 1 - w⁻¹ = -w⁻¹ * (1 - w) := by
    rw [neg_mul, mul_sub, mul_one, inv_mul_cancel₀ (Complex.exp_ne_zero _)]; ring
  have hexp : cexp (Real.pi * I * bernoulliFun 2 ((-r) 0) * τ) *
      cexp (Real.pi * I * ((-r) 1 : ℝ) * (((-r) 0 : ℝ) - 1)) * w⁻¹ =
      cexp (Real.pi * I * bernoulliFun 2 (r 0) * τ) * cexp (Real.pi * I * r 1 * (r 0 - 1)) := by
    simp only [w, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; simp only [Pi.neg_apply, bernoulliFun_two]; push_cast; ring
  rw [hw, hw', Complex.exp_neg, hprod, h1w]
  set P := (1 - w) * ∏' n : ℕ, (1 - q ^ (n + 1) * w) * (1 - q ^ (n + 1) * w⁻¹)
  calc -cexp (Real.pi * I * bernoulliFun 2 ((-r) 0) * τ) *
        cexp (Real.pi * I * ((-r) 1 : ℝ) * (((-r) 0 : ℝ) - 1)) * (-w⁻¹ * (1 - w)) *
        ∏' n : ℕ, (1 - q ^ (n + 1) * w) * (1 - q ^ (n + 1) * w⁻¹)
      = (cexp (Real.pi * I * bernoulliFun 2 ((-r) 0) * τ) *
          cexp (Real.pi * I * ((-r) 1 : ℝ) * (((-r) 0 : ℝ) - 1)) * w⁻¹) * P := by ring
    _ = cexp (Real.pi * I * bernoulliFun 2 (r 0) * τ) *
          cexp (Real.pi * I * r 1 * (r 0 - 1)) * P := by rw [hexp]
    _ = -(-cexp (Real.pi * I * bernoulliFun 2 (r 0) * τ) *
          cexp (Real.pi * I * r 1 * (r 0 - 1)) * (1 - w) *
          ∏' n : ℕ, (1 - q ^ (n + 1) * w) * (1 - q ^ (n + 1) * w⁻¹)) := by simp only [P]; ring

private theorem not_exists_intCast_vecMul_add_floor {r : Fin 2 → ℝ}
    (hr : ∀ t : Fin 2 → ℤ, r ≠ fun j ↦ (t j : ℝ)) (γ : SL(2, ℤ)) :
    ∀ t : Fin 2 → ℤ,
      ![Int.fract ((r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0),
        (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 1] ≠
        fun j ↦ (t j : ℝ) := by
  intro t ht
  let M : Matrix (Fin 2) (Fin 2) ℝ := (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
  let N : Matrix (Fin 2) (Fin 2) ℝ := (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
  let v : Fin 2 → ℤ := ![t 0 + ⌊(r ᵥ* M) 0⌋, t 1]
  have h0 : (r ᵥ* M) 0 = (v 0 : ℝ) := by
    have hht0 := congrFun ht 0; simp only [Matrix.cons_val_zero] at hht0
    rw [← Int.fract_add_floor ((r ᵥ* M) 0), hht0]; simp [v]
  have h1 : (r ᵥ* M) 1 = (v 1 : ℝ) := by simpa [M, v] using congrFun ht 1
  have hv : r ᵥ* M = fun j ↦ (v j : ℝ) := funext fun j ↦ by fin_cases j <;> assumption
  have hMN : M * N = 1 := by
    simp only [M, N, ← Matrix.map_mul]
    rw [show (γ : Matrix (Fin 2) (Fin 2) ℤ) * (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) = 1 from by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one],
      Matrix.map_one _ (map_zero _) (map_one _)]
  refine hr (v ᵥ* (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ)) ?_
  calc r = r ᵥ* (M * N) := by rw [hMN, Matrix.vecMul_one]
    _ = (r ᵥ* M) ᵥ* N := (Matrix.vecMul_vecMul r M N).symm
    _ = (fun j ↦ (v j : ℝ)) ᵥ* N := by rw [hv]
    _ = fun k ↦ ((v ᵥ* (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ)) k : ℝ) := by
      ext k; simp [N, Matrix.vecMul, dotProduct]

private theorem tendsto_norm_siegelProd_div_rpow {ι : Type*} (s : Finset ι)
    (r : ι → Fin 2 → ℝ) (m : ι → ℤ)
    (hr : ∀ i ∈ s, ∀ t : Fin 2 → ℤ, r i ≠ fun j ↦ (t j : ℝ)) (γ : SL(2, ℤ)) :
    ∃ L : ℝ, L ≠ 0 ∧ Tendsto (fun τ : ℍ ↦
        ‖∏ i ∈ s, TauCeti.ModularForm.siegelFunction (r i) ↑(γ • τ) ^ m i‖ /
          ‖cexp (2 * Real.pi * I * (τ : ℂ))‖ ^ ((1 / 2 : ℝ) * ∑ i ∈ s, (m i : ℝ) *
            bernoulliFun 2 (Int.fract
              ((r i ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0))))
      atImInfty (𝓝 L) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
  let v : ι → Fin 2 → ℝ := fun i ↦ r i ᵥ* M
  let v' : ι → Fin 2 → ℝ := fun i ↦ ![Int.fract (v i 0), v i 1]
  let L_i : ι → ℝ := fun i ↦ if v' i 0 = 0 then ‖1 - cexp (2 * Real.pi * I * v' i 1)‖ else 1
  have hL_i : ∀ i ∈ s, L_i i ≠ 0 := fun i hi ↦ by
    dsimp only [L_i]; split_ifs with hz
    · exact norm_ne_zero_iff.mpr <| sub_ne_zero.mpr <| Ne.symm <|
        mt (Complex.exp_two_pi_mul_I_mul_ofReal_eq_one_iff _).mp fun ⟨k, hk⟩ ↦
          not_exists_intCast_vecMul_add_floor (hr i hi) γ ![0, k]
            (by ext j; fin_cases j <;> simp_all [v', v, M])
    · exact one_ne_zero
  refine ⟨∏ i ∈ s, L_i i ^ m i,
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ zpow_ne_zero _ (hL_i i hi), ?_⟩
  obtain ⟨ε, hε12, hε⟩ := TauCeti.ModularForm.exists_siegelFunction_smul_eq_mul γ
  have hε_norm : ‖ε‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg ε) (n := 12) (by norm_num)).mp
    (by rw [← norm_pow, hε12, norm_one])
  have hnorm_i (i : ι) (τ : ℍ) : ‖TauCeti.ModularForm.siegelFunction (r i) ↑(γ • τ)‖ =
      ‖TauCeti.ModularForm.siegelFunction (v' i) τ‖ := by
    have hv_eq : v i = v' i + fun j ↦ ((![⌊v i 0⌋, 0] : Fin 2 → ℤ) j : ℝ) := by
      ext j; fin_cases j <;> simp [v', Int.fract_add_floor]
    rw [hε (r i) τ, norm_mul, hε_norm, one_mul]
    change ‖TauCeti.ModularForm.siegelFunction (v i) τ‖ = _
    rw [hv_eq, TauCeti.ModularForm.siegelFunction_add_intCast _ _ τ.im_pos, norm_mul, norm_mul,
      norm_zpow, norm_neg, norm_one, _root_.one_zpow, one_mul, Complex.norm_exp]
    simp [Complex.I_re, Complex.I_im]
  let u : ℍ → ℝ := fun τ ↦ ‖cexp (2 * Real.pi * I * (τ : ℂ))‖
  have hu_pos (τ : ℍ) : 0 < u τ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hfun : (fun τ : ℍ ↦
        ‖∏ i ∈ s, TauCeti.ModularForm.siegelFunction (r i) ↑(γ • τ) ^ m i‖ /
          u τ ^ ((1 / 2 : ℝ) * ∑ i ∈ s, (m i : ℝ) * bernoulliFun 2 (Int.fract (v i 0)))) =
      fun τ : ℍ ↦ ∏ i ∈ s,
        (‖TauCeti.ModularForm.siegelFunction (v' i) τ‖ /
          u τ ^ (bernoulliFun 2 (v' i 0) / 2)) ^ m i := by
    funext τ; rw [norm_prod]
    have hnum : (∏ i ∈ s, ‖TauCeti.ModularForm.siegelFunction (r i) ↑(γ • τ) ^ m i‖) =
        ∏ i ∈ s, ‖TauCeti.ModularForm.siegelFunction (v' i) τ‖ ^ m i :=
      Finset.prod_congr rfl fun i _ ↦ by rw [norm_zpow, hnorm_i i τ]
    have hden : u τ ^ ((1 / 2 : ℝ) * ∑ i ∈ s, (m i : ℝ) * bernoulliFun 2 (Int.fract (v i 0))) =
        ∏ i ∈ s, (u τ ^ (bernoulliFun 2 (v' i 0) / 2)) ^ m i := by
      rw [Finset.mul_sum, Real.rpow_sum_of_pos (hu_pos τ)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [show v' i 0 = Int.fract (v i 0) from rfl,
        show (1 / 2 : ℝ) * ((m i : ℝ) * bernoulliFun 2 (Int.fract (v i 0))) =
          (bernoulliFun 2 (Int.fract (v i 0)) / 2) * (m i : ℝ) by ring,
        Real.rpow_mul (hu_pos τ).le, Real.rpow_intCast]
    rw [hnum, hden, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (div_zpow _ _ _).symm
  change Tendsto (fun τ : ℍ ↦ ‖∏ i ∈ s, _‖ / u τ ^ _) _ _
  rw [show (1 / 2 : ℝ) * ∑ i ∈ s, (m i : ℝ) * bernoulliFun 2 (Int.fract ((r i ᵥ* M) 0)) =
      (1 / 2 : ℝ) * ∑ i ∈ s, (m i : ℝ) * bernoulliFun 2 (Int.fract (v i 0)) by rfl, hfun]
  exact tendsto_finsetProd s fun i hi ↦
    (TauCeti.ModularForm.tendsto_norm_siegelFunction_div_rpow (Int.fract_nonneg _)
      (Int.fract_lt_one _)).zpow₀ _ (Or.inl (hL_i i hi))

private theorem mdifferentiable_zpow_of_ne_zero {g : ℍ → ℂ}
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hg0 : ∀ τ : ℍ, g τ ≠ 0) (m : ℤ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun τ : ℍ ↦ g τ ^ m := fun τ ↦ by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simpa only [zpow_natCast] using show MDiffAt (fun w : ℍ ↦ g w ^ n) τ from (hg τ).pow n
  · simpa only [_root_.zpow_neg, zpow_natCast] using
      show MDiffAt (fun w : ℍ ↦ (g w ^ n)⁻¹) τ from ((hg τ).pow n).inv (pow_ne_zero n (hg0 τ))

/-- **Modular-unit descent of Siegel-function products.** Any `H`-invariant finite product of
Siegel functions with non-integral parameter vectors descends to a modular unit for `H`. -/
theorem exists_meromorphicFunction_siegelProd {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    {ι : Type*} (s : Finset ι) (r : ι → Fin 2 → ℝ) (m : ι → ℤ)
    (hr : ∀ i ∈ s, ∀ t : Fin 2 → ℤ, r i ≠ fun j ↦ (t j : ℝ))
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ,
      (∏ i ∈ s, TauCeti.ModularForm.siegelFunction (r i) ↑(γ • τ) ^ m i) =
        ∏ i ∈ s, TauCeti.ModularForm.siegelFunction (r i) τ ^ m i) :
    IsModularUnit H fun τ : ℍ ↦ ∏ i ∈ s, TauCeti.ModularForm.siegelFunction (r i) τ ^ m i := by
  let f : ℍ → ℂ := fun τ ↦ ∏ i ∈ s, TauCeti.ModularForm.siegelFunction (r i) τ ^ m i
  have hfn : (∏ i ∈ s, fun τ : ℍ ↦ TauCeti.ModularForm.siegelFunction (r i) τ ^ m i) = f :=
    funext fun τ ↦ Finset.prod_apply τ s _
  have hdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := hfn ▸ MDifferentiable.prod fun i hi ↦
    mdifferentiable_zpow_of_ne_zero (TauCeti.ModularForm.mdifferentiable_siegelFunction (r i))
      (fun τ ↦ TauCeti.ModularForm.siegelFunction_ne_zero (hr i hi) τ.im_pos) (m i)
  refine (isModularUnit_iff_mdifferentiable H).mpr ⟨hdiff, ?_, hinv, ?_⟩
  · exact fun τ ↦ Finset.prod_ne_zero_iff.mpr fun i hi ↦ zpow_ne_zero _
      (TauCeti.ModularForm.siegelFunction_ne_zero (hr i hi) τ.im_pos)
  · intro C
    obtain ⟨γ, rfl⟩ := H.cuspOrbitOfSL2Z_surjective C
    obtain ⟨D, hDc, hDσ⟩ := (H.isCuspPoint_map_sl2zToPSL2R_smul_infty γ).exists_cuspDatum
      (σ := (sl2zToPSL2R γ)⁻¹) (inv_smul_smul (sl2zToPSL2R γ) ∞)
    obtain ⟨L, -, htend⟩ := tendsto_norm_siegelProd_div_rpow s r m hr γ
    let α : ℝ := (1 / 2 : ℝ) * ∑ i ∈ s, (m i : ℝ) * bernoulliFun 2 (Int.fract
      ((r i ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0))
    let K : ℤ := ⌈-(D.width * α)⌉
    refine ⟨D, K, Subtype.ext (by simp [hDc]), IsBigO.of_bound (|L| + 1) ?_⟩
    have hsmul (τ : ℍ) : D.scaling⁻¹ • τ = γ • τ := by
      rw [hDσ, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul]
    have htend' : Tendsto (fun τ : ℍ ↦
        ‖f (D.scaling⁻¹ • τ)‖ / ‖cexp (2 * Real.pi * I * (τ : ℂ))‖ ^ α) atImInfty (𝓝 L) := by
      simpa only [f, hsmul] using htend
    filter_upwards [htend'.eventually (Metric.ball_mem_nhds L zero_lt_one)] with τ hτ
    have h1 : ‖f (D.scaling⁻¹ • τ)‖ / ‖cexp (2 * Real.pi * I * (τ : ℂ))‖ ^ α ≤ |L| + 1 := by
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hτ)).2, le_abs_self L]
    have hmul : ‖f (D.scaling⁻¹ • τ)‖ ≤ (|L| + 1) * ‖cexp (2 * Real.pi * I * (τ : ℂ))‖ ^ α :=
      (div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (Complex.exp_ne_zero _)) _)).mp h1
    have hexp_le : ‖cexp (2 * Real.pi * I * (τ : ℂ))‖ ^ α ≤
        Real.exp (2 * Real.pi * (K : ℝ) * τ.im / D.width) := by
      rw [Complex.norm_exp_two_pi_mul_I_mul, ← Real.exp_mul, Real.exp_le_exp]
      have hdiv : -α ≤ (K : ℝ) / D.width :=
        (le_div_iff₀ D.width_pos).mpr (by linarith [Int.le_ceil (-(D.width * α))])
      have hmul_im := mul_le_mul_of_nonneg_right hdiv (by positivity : 0 ≤ 2 * Real.pi * τ.im)
      simp only [coe_im]; ring_nf at hmul_im ⊢; linarith
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hmul.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))

/-- **Cusp order formula for Siegel-function products.** If `u` descends a Siegel product with
non-integral parameters, then at any cusp datum `D` with scaling `(sl2zToPSL2R γ)⁻¹`, its order at
`ofCusp D.cuspOrbit` is `k : ℤ` with `(k : ℝ) = (D.width / 2) * ∑ i ∈ s, m i * B₂({(r i ᵥ* γ)₀})`.
-/
theorem order_ofCusp_siegelProd {H : Subgroup SL(2, ℤ)}
    {ι : Type*} (s : Finset ι) (r : ι → Fin 2 → ℝ) (m : ι → ℤ)
    (hr : ∀ i ∈ s, ∀ t : Fin 2 → ℤ, r i ≠ fun j ↦ (t j : ℝ))
    {u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu : ∀ τ : ℍ,
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ)) =
        ((∏ i ∈ s, TauCeti.ModularForm.siegelFunction (r i) τ ^ m i : ℂ) : OnePoint ℂ))
    (γ : SL(2, ℤ)) (D : (H.map sl2zToPSL2R).CuspDatum)
    (hσ : D.scaling = (sl2zToPSL2R γ)⁻¹) :
    ∃ k : ℤ,
      MeromorphicFunction.order (Subgroup.CompactifiedQuotient.ofCusp D.cuspOrbit)
        (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) = (k : WithTop ℤ) ∧
      (k : ℝ) = (D.width / 2) * ∑ i ∈ s, (m i : ℝ) *
        bernoulliFun 2 (Int.fract
          ((r i ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)) := by
  obtain ⟨L, hL, htend⟩ := tendsto_norm_siegelProd_div_rpow s r m hr γ
  have hsmul (τ : ℍ) : D.scaling⁻¹ • τ = γ • τ := by
    rw [hσ, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul]
  let f : ℍ → ℂ := fun z ↦ ∏ i ∈ s, TauCeti.ModularForm.siegelFunction (r i) z ^ m i
  have htend' : Tendsto (fun τ : ℍ ↦
      ‖f (D.scaling⁻¹ • τ)‖ / ‖cexp (2 * Real.pi * I * (τ : ℂ))‖ ^ ((1 / 2 : ℝ) * ∑ i ∈ s,
        (m i : ℝ) * bernoulliFun 2 (Int.fract
          ((r i ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0))))
      atImInfty (𝓝 L) := by
    simpa only [f, hsmul] using htend
  obtain ⟨k, hk_ord, hk_real⟩ :=
    Subgroup.CompactifiedQuotient.order_ofCusp_eq_of_tendsto_norm_div_rpow D (f := f)
      (Units.ne_zero u) (.of_forall fun τ ↦ hu (D.scaling⁻¹ • τ)) hL htend'
  exact ⟨k, hk_ord, by rw [hk_real]; ring⟩

/-- **Kubert--Lang forward criterion.** When `Nat.Coprime N 6`, non-integral vectors `a i / N`
satisfying `N ∣ ∑ mᵢ aᵢ₀²`, `N ∣ ∑ mᵢ aᵢ₁²`, `N ∣ ∑ mᵢ aᵢ₀ aᵢ₁`, and `12 ∣ ∑ mᵢ` yield a
modular unit for `Γ(N)`. -/
theorem isModularUnit_siegelProd_of_kubertLang {N : ℕ} (hN : Nat.Coprime N 6)
    {ι : Type*} (s : Finset ι) (a : ι → Fin 2 → ℤ) (m : ι → ℤ)
    (ha : ∀ i ∈ s, ¬ ((N : ℤ) ∣ a i 0 ∧ (N : ℤ) ∣ a i 1))
    (h₀ : (N : ℤ) ∣ ∑ i ∈ s, m i * a i 0 ^ 2)
    (h₁ : (N : ℤ) ∣ ∑ i ∈ s, m i * a i 1 ^ 2)
    (h₀₁ : (N : ℤ) ∣ ∑ i ∈ s, m i * (a i 0 * a i 1))
    (h₁₂ : (12 : ℤ) ∣ ∑ i ∈ s, m i) :
    IsModularUnit (CongruenceSubgroup.Gamma N) fun τ : ℍ ↦
      ∏ i ∈ s, TauCeti.ModularForm.siegelFunction (fun j ↦ (a i j : ℝ) / N) τ ^ m i := by
  have hN0 : N ≠ 0 := fun h ↦ by simp [h] at hN
  have : NeZero N := ⟨hN0⟩
  have hc2 : Nat.Coprime 2 N := Nat.Coprime.coprime_dvd_left (by norm_num : 2 ∣ 6) hN.symm
  have hc12 : Nat.Coprime 12 N := by
    rw [show (12 : ℕ) = 2 * 6 by norm_num]; exact hc2.mul_left hN.symm
  refine exists_meromorphicFunction_siegelProd s _ m (fun i hi t ht ↦ ?_) fun γ hγ τ ↦ ?_
  · have hdiv (j : Fin 2) : (N : ℤ) ∣ a i j := ⟨t j, by
      have hj := congrFun ht j
      exact_mod_cast (by rw [← hj, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN0)] :
        (a i j : ℝ) = (N : ℝ) * (t j : ℝ))⟩
    exact ha i hi ⟨hdiv 0, hdiv 1⟩
  · exact TauCeti.ModularForm.prod_siegelFunction_div_zpow_smul_of_mem_Gamma s a m
      (by simpa [hc2.gcd_eq_one] using h₀) (by simpa [hc2.gcd_eq_one] using h₁) h₀₁
      (by simpa [hc12.gcd_eq_one] using h₁₂) hγ τ

/-! ### Level-1 Base Case and Sharpness Witnesses (`N = 2` and `N = 5`) -/

/-- Every modular unit on the level-`1` modular curve `X(1)` is a nonzero constant. -/
theorem constantUnits_Gamma_one_eq_top :
    constantUnits (CongruenceSubgroup.Gamma 1) = ⊤ := by
  rw [eq_top_iff]; intro u _
  change Additive.ofMul u ∈ (constantUnits (CongruenceSubgroup.Gamma 1)).toAddSubgroup
  rw [← ker_modularUnitDivisorHom, AddMonoidHom.mem_ker]
  apply Subtype.ext; apply WeilDivisor.ext; intro x
  have hsub : Subsingleton ((CongruenceSubgroup.Gamma 1).map sl2zToPSL2R).CuspOrbit := by
    refine ⟨fun C₁ C₂ ↦ ?_⟩
    obtain ⟨γ₁, rfl⟩ := (CongruenceSubgroup.Gamma 1).cuspOrbitOfSL2Z_surjective C₁
    obtain ⟨γ₂, rfl⟩ := (CongruenceSubgroup.Gamma 1).cuspOrbitOfSL2Z_surjective C₂
    have h1 (γ : SL(2, ℤ)) : (CongruenceSubgroup.Gamma 1).cuspOrbitOfSL2Z 1 =
        (CongruenceSubgroup.Gamma 1).cuspOrbitOfSL2Z γ :=
      (Subgroup.cuspOrbitOfSL2Z_eq_iff _ 1 γ).mpr
        ⟨γ⁻¹, CongruenceSubgroup.Gamma_one_top ▸ Subgroup.mem_top _, by simp⟩
    exact (h1 γ₁).symm.trans (h1 γ₂)
  let D : WeilDivisor ((CongruenceSubgroup.Gamma 1).map sl2zToPSL2R).CompactifiedQuotient :=
    modularUnitDivisorHom (CongruenceSubgroup.Gamma 1) (Additive.ofMul u)
  obtain ⟨hdeg, hsupp⟩ := mem_cuspidalDivisors.mp
    (modularUnitDivisorHom (CongruenceSubgroup.Gamma 1) (Additive.ofMul u)).property
  let C₀ := (CongruenceSubgroup.Gamma 1).cuspOrbitOfSL2Z 1
  have hzero : D = 0 := by
    by_contra hD0
    obtain ⟨y, hy⟩ := Finsupp.support_nonempty_iff.mpr hD0
    have hyC : y = Subgroup.CompactifiedQuotient.ofCusp C₀ := by
      obtain ⟨C, rfl⟩ := hsupp hy; exact congrArg _ (Subsingleton.elim C C₀)
    have hsup : D.support = {y} := Finset.Subset.antisymm
      (fun w hw ↦ by
        obtain ⟨C, rfl⟩ := hsupp hw
        rw [Finset.mem_singleton, hyC, Subsingleton.elim C C₀])
      (Finset.singleton_subset_iff.mpr hy)
    have hc : D y = 0 := by simpa [D, WeilDivisor.degree_apply, hsup] using hdeg
    exact Finsupp.mem_support_iff.mp hy hc
  exact congrFun (congrArg DFunLike.coe hzero) x

/-- Variant of `constantUnits_Gamma_one_eq_top` identifying `modularUnitSubgroup (Gamma 1)` with
the image of `constantUnits (Gamma 1)`. -/
theorem modularUnitSubgroup_Gamma_one_eq_constantUnits :
    modularUnitSubgroup (CongruenceSubgroup.Gamma 1) =
      (constantUnits (CongruenceSubgroup.Gamma 1)).map
        (modularUnitSubgroup (CongruenceSubgroup.Gamma 1)).subtype := by
  rw [constantUnits_Gamma_one_eq_top]
  exact le_antisymm (fun x hx ↦ ⟨⟨x, hx⟩, trivial, rfl⟩) fun _ ⟨⟨_, hy⟩, _, rfl⟩ ↦ hy

/-- **Sharpness of `Nat.Coprime N 6` at `N = 2`.** At level `2`, `(a₀ = (0, 1), m₀ = 6)` and
`(a₁ = (1, 0), m₁ = -6)` satisfy the four Kubert--Lang congruences, yet
`g_{(0, 1/2)}^6 g_{(1/2, 0)}^{-6}` flips sign under `T² ∈ Γ(2)`. -/
theorem not_forall_kubertLang_forward_Gamma_two :
    ∃ (s : Finset (Fin 2)) (a : Fin 2 → Fin 2 → ℤ) (m : Fin 2 → ℤ),
      (∀ i ∈ s, ¬ ((2 : ℤ) ∣ a i 0 ∧ (2 : ℤ) ∣ a i 1)) ∧
      ((2 : ℤ) ∣ ∑ i ∈ s, m i * a i 0 ^ 2) ∧ ((2 : ℤ) ∣ ∑ i ∈ s, m i * a i 1 ^ 2) ∧
      ((2 : ℤ) ∣ ∑ i ∈ s, m i * (a i 0 * a i 1)) ∧ ((12 : ℤ) ∣ ∑ i ∈ s, m i) ∧
      ¬ IsModularUnit (CongruenceSubgroup.Gamma 2)
        fun τ : ℍ ↦ ∏ i ∈ s,
          TauCeti.ModularForm.siegelFunction (fun j ↦ (a i j : ℝ) / 2) τ ^ m i := by
  refine ⟨Finset.univ, ![![0, 1], ![1, 0]], ![6, -6], fun i _ ↦ by fin_cases i <;> decide,
    by decide, by decide, by decide, by decide, fun hunit ↦ ?_⟩
  obtain ⟨-, hne0, hinv, -⟩ :=
    (isModularUnit_iff_mdifferentiable (CongruenceSubgroup.Gamma 2)).mp hunit
  have heq := hinv (ModularGroup.T ^ (2 : ℤ))
    (CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma 2 2 dvd_rfl) UpperHalfPlane.I
  have hsmul : ((ModularGroup.T ^ (2 : ℤ) • UpperHalfPlane.I : ℍ) : ℂ) =
      (UpperHalfPlane.I : ℂ) + 1 + 1 := by
    rw [show (2 : ℤ) = 1 + 1 by rfl, _root_.zpow_add, zpow_one, mul_smul, modular_T_smul,
      modular_T_smul]
    simp only [coe_vadd]; push_cast; ring
  have hg0 :
      TauCeti.ModularForm.siegelFunction ![0, 1 / 2] ((UpperHalfPlane.I : ℂ) + 1 + 1) ^ (6 : ℤ) =
        TauCeti.ModularForm.siegelFunction ![0, 1 / 2] UpperHalfPlane.I ^ (6 : ℤ) := by
    rw [TauCeti.ModularForm.siegelFunction_zero_half_apply_add_one,
      TauCeti.ModularForm.siegelFunction_zero_half_apply_add_one, ← mul_assoc, mul_zpow,
      ← Complex.exp_add, show Real.pi * I / 6 + Real.pi * I / 6 = Real.pi * I / 3 by ring,
      show (6 : ℤ) = (6 : ℕ) by rfl, zpow_natCast, ← exp_natCast_mul,
      show ((6 : ℕ) : ℂ) * (Real.pi * I / 3) = 2 * Real.pi * I by push_cast; ring,
      Complex.exp_two_pi_mul_I, one_mul]
  have hg1 :
      TauCeti.ModularForm.siegelFunction ![1 / 2, 0] ((UpperHalfPlane.I : ℂ) + 1 + 1) ^ (-6 : ℤ) =
        -TauCeti.ModularForm.siegelFunction ![1 / 2, 0] UpperHalfPlane.I ^ (-6 : ℤ) := by
    rw [TauCeti.ModularForm.siegelFunction_half_zero_apply_add_one,
      TauCeti.ModularForm.siegelFunction_half_half_apply_add_one, ← mul_assoc, mul_zpow,
      ← Complex.exp_add, show Real.pi * I / 6 + -(Real.pi * I / 3) = -(Real.pi * I / 6) by ring,
      show (-6 : ℤ) = -((6 : ℕ) : ℤ) by rfl, _root_.zpow_neg, zpow_natCast,
      ← exp_natCast_mul,
      show ((6 : ℕ) : ℂ) * -(Real.pi * I / 6) = -(Real.pi * I) by push_cast; ring,
      Complex.exp_neg_pi_mul_I]
    norm_num
  have ha0 : (fun j : Fin 2 ↦ ((![0, 1] j : ℤ) : ℝ) / 2) = ![0, 1 / 2] := by
    ext j; fin_cases j <;> norm_num
  have ha1 : (fun j : Fin 2 ↦ ((![1, 0] j : ℤ) : ℝ) / 2) = ![1 / 2, 0] := by
    ext j; fin_cases j <;> norm_num
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ha0, ha1, hsmul] at heq
  rw [hg0, hg1, mul_neg] at heq
  have heq0 := eq_neg_iff_add_eq_zero.mp heq.symm
  rw [← two_mul] at heq0
  exact hne0 UpperHalfPlane.I (by
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ha0, ha1]
    exact (mul_eq_zero.mp heq0).resolve_left two_ne_zero)

/-- **Interior-zero sharpness at `N = 5`.** `E₄³ / Δ` descends to a nonzero meromorphic function on
`X(5)` with no poles on `ℍ`, vanishing at `ρ ∈ ℍ`, hence not a constant times a Siegel product. -/
theorem exists_meromorphicFunction_Gamma_five_zero_interior_not_siegelProd.{u} :
    ∃ G : MeromorphicFunction ((CongruenceSubgroup.Gamma 5).map sl2zToPSL2R).CompactifiedQuotient,
      G ≠ 0 ∧
      (∀ z : ℍ, G (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) =
        ((E₄ z ^ 3 / discriminant z : ℂ) : OnePoint ℂ)) ∧
      (∀ z : ℍ, G (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) ≠ ∞) ∧
      G (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ UpperHalfPlane.ρ)) =
        ((0 : ℂ) : OnePoint ℂ) ∧
      ∀ (c : ℂˣ) {ι : Type u} (s : Finset ι) (a : ι → Fin 2 → ℤ) (m : ι → ℤ),
        (∀ i ∈ s, ¬ ((5 : ℤ) ∣ a i 0 ∧ (5 : ℤ) ∣ a i 1)) →
        ∃ z : ℍ, G (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) ≠
          (((c : ℂ) * ∏ i ∈ s,
            TauCeti.ModularForm.siegelFunction (fun j ↦ (a i j : ℝ) / 5) z ^ m i : ℂ) :
            OnePoint ℂ) := by
  let Γ5 : Subgroup (GL (Fin 2) ℝ) :=
    (CongruenceSubgroup.Gamma 5).map (Matrix.SpecialLinearGroup.mapGL ℝ)
  have hle : Γ5 ≤ 𝒮ℒ := Subgroup.map_le_range _ _
  let F5 : ModularForm Γ5 12 := (mcast (by norm_num : (3 : ℤ) * 4 = 12) (E₄.pow 3)).restrict hle
  let Z5 : ModularForm Γ5 12 := (CuspForm.toModularFormₗ CuspForm.discriminant).restrict hle
  obtain ⟨G₀, -, hG₀_div⟩ := exists_meromorphicFunction_div F5 Z5
  let G := Subgroup.compactifiedQuotientComap
    (Subgroup.detOnePSLImage_map_mapGL (CongruenceSubgroup.Gamma 5)).ge G₀
  have hF5_val (z : ℍ) : F5 z = E₄ z ^ 3 := by
    change (E₄.pow 3) z = E₄ z ^ 3; rw [ModularForm.coe_pow]; rfl
  have hZ5_val (z : ℍ) : Z5 z = discriminant z := rfl
  have hG_eq (z : ℍ) :
      G (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) =
        ((E₄ z ^ 3 / discriminant z : ℂ) : OnePoint ℂ) := by
    simp only [G, Subgroup.compactifiedQuotientComap_apply,
      Subgroup.compactifiedQuotientMap_ofQuotient, TauCeti.Setoid.map_of_le_mk]
    simpa only [hF5_val, hZ5_val] using
      hG₀_div z (by rw [hZ5_val]; exact discriminant_ne_zero z)
  have hG_ne : G ≠ 0 := fun h0 ↦
    div_ne_zero (pow_ne_zero 3 TauCeti.ModularForm.E₄_I_ne_zero)
      (discriminant_ne_zero UpperHalfPlane.I)
      (OnePoint.coe_injective (by simpa [h0] using (hG_eq UpperHalfPlane.I).symm))
  refine ⟨G, hG_ne, hG_eq, fun z ↦ by rw [hG_eq z]; exact OnePoint.coe_ne_infty _,
    by rw [hG_eq, TauCeti.ModularForm.E₄_ρ]; simp, fun c ι s a m ha ↦ ⟨UpperHalfPlane.ρ, ?_⟩⟩
  rw [hG_eq, TauCeti.ModularForm.E₄_ρ]
  simp only [ne_eq, zero_pow (by norm_num : 3 ≠ 0), zero_div, OnePoint.coe_eq_coe]
  refine (mul_ne_zero c.ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi ↦ zpow_ne_zero _ ?_)).symm
  refine TauCeti.ModularForm.siegelFunction_ne_zero (fun t ht ↦ ?_) UpperHalfPlane.ρ.im_pos
  have hdiv (j : Fin 2) : (5 : ℤ) ∣ a i j := ⟨t j, by
    have hj := congrFun ht j
    exact_mod_cast (by rw [← hj, mul_div_cancel₀ _ (by norm_num : (5 : ℝ) ≠ 0)] :
      (a i j : ℝ) = 5 * (t j : ℝ))⟩
  exact ha i hi ⟨hdiv 0, hdiv 1⟩

end ModularForm
