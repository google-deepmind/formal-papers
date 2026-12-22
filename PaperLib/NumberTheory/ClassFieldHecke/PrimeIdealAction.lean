module

public import PaperLib.NumberTheory.ClassFieldHecke.ModularPolynomial
public import TauCeti.NumberTheory.BinaryQuadraticForm.HilbertClassPolynomial
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.RingClassField

import PaperLib.NumberTheory.ClassFieldHecke.ModularCosets
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Norm
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Normalization
import TauCeti.NumberTheory.BinaryQuadraticForm.United
import TauCeti.NumberTheory.QuadraticOrder.Basic
import TauCeti.RingTheory.Ideal.Conductor

/-!
# Prime-Norm Ideal Action on Singular Moduli and Sign Rigidity

This module establishes two key ingredients for Shimura reciprocity on ring class fields:

1. **Prime-norm ideal action (`evalBivar_modularPoly_prime_picClass_mul`)**:
   If `𝔭` is a degree-one prime of `𝓞 K₀` (with `p = N(𝔭)` prime) coprime to the conductor of
   the quadratic order `O = O_{-n}`, then the ideal `𝔭 ∩ O` is represented by a primitive
   positive-definite binary quadratic form of discriminant `-n` with leading coefficient `p`, and
   Dirichlet composition produces a `p`-isogeny between `root q` and `root (𝔭 · q)`. Consequently,
   `Φ_p(j(𝔭 · q), j(q)) = 0` for every proper class `q : PosDefProperClass n`.

2. **Abelian sign rigidity (`act_eq_mul_or_inv_mul_of_or`, `sign_rigidity_abelian`)**:
   If an abelian group `G` acts on itself so that every `g` satisfies
   `act g y = g * y ∨ act g (g * y) = y` for all `y`, then the action is globally either left
   translation `(g, x) ↦ g * x` or inverse left translation `(g, x) ↦ g⁻¹ * x`.

## Main declarations

* `TauCeti.BinaryQuadraticForm.evalBivar_modularPoly_prime_picClass_mul`: vanishing of
  `Φ_p(j(𝔭 · q), j(q))` for a degree-one prime `𝔭` coprime to the conductor of `O_{-n}`.
* `TauCeti.BinaryQuadraticForm.act_eq_mul_or_inv_mul_of_or`,
  `TauCeti.BinaryQuadraticForm.sign_rigidity_abelian`: pointwise and global sign rigidity for
  abelian group actions.
-/

public section

open Complex Matrix UpperHalfPlane
open scoped NumberField Real nonZeroDivisors

namespace TauCeti.BinaryQuadraticForm

/-! ### 1. Prime-Norm Ideal Action via Modular Polynomials -/

section PrimeIdealAction

/-- For an ideal `J` of `𝓞 K` prime to the conductor of an order `O`, the relative index of the
contraction `J ∩ O` inside `O` (as additive subgroups of `K`) equals `Ideal.absNorm J`. -/
private theorem relIndex_integralIdealsAwayConductorToInvertible
    {K : Type*} [Field K] [NumberField K] (O : TauCeti.GlobalNumberFields.NumberFieldOrder K)
    (J : TauCeti.GlobalNumberFields.integralIdealsPrimeTo O.conductorModulus) :
    ((((O.integralIdealsAwayConductorToInvertible
        (O.integralIdealsAwayConductorEquiv.symm J) :
          O.invertibleProperFractionalIdeals).val :
        Submodule O.toSubalgebra K).restrictScalars ℤ).toAddSubgroup).relIndex
      O.toSubalgebra.toSubmodule.toAddSubgroup =
        Ideal.absNorm (J : Ideal (𝓞 K)) := by
  let I₀ := O.integralIdealsAwayConductorEquiv.symm J
  let I₁ : Ideal O.toSubalgebra := I₀.val.map O.toRingOfIntegersEquiv
  let φ : O.toSubalgebra →+ K := O.toSubalgebra.toSubring.subtype.toAddMonoidHom
  have hφ_inj : Function.Injective φ := Subtype.val_injective
  have hI_map :
      ((((O.integralIdealsAwayConductorToInvertible I₀ :
          O.invertibleProperFractionalIdeals).val :
        Submodule O.toSubalgebra K).restrictScalars ℤ).toAddSubgroup) =
        I₁.toAddSubgroup.map φ := by
    ext z
    change z ∈ ((O.integralIdealsAwayConductorToInvertible I₀ :
      O.invertibleProperFractionalIdeals).val : FractionalIdeal O.toSubalgebra⁰ K) ↔
      z ∈ I₁.toAddSubgroup.map φ
    rw [O.coe_integralIdealsAwayConductorToInvertible_apply, FractionalIdeal.mem_coeIdeal,
      AddSubgroup.mem_map]
    rfl
  have hO_map : O.toSubalgebra.toSubmodule.toAddSubgroup =
      (⊤ : AddSubgroup O.toSubalgebra).map φ := by
    ext z
    simp only [Submodule.mem_toAddSubgroup, Subalgebra.mem_toSubmodule, AddSubgroup.mem_map,
      AddSubgroup.mem_top, true_and]
    exact ⟨fun hz ↦ ⟨⟨z, hz⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.property⟩
  rw [hI_map, hO_map, AddSubgroup.relIndex_map_map_of_injective _ _ hφ_inj,
    AddSubgroup.relIndex_top_right]
  have hcop : (J : Ideal (𝓞 K)) ⊔ O.conductor = ⊤ :=
    (O.mem_integralIdealsPrimeTo_conductorModulus_iff.mp J.property).2
  have hI₀_eq : I₀.val = (J : Ideal (𝓞 K)).comap O.toRingOfIntegers.toSubring.subtype := by
    rw [O.coe_integralIdealsAwayConductorEquiv_symm_apply J]
    ext x
    simp only [Ideal.mem_comap]
    rfl
  let e₁ : O.toSubalgebra ⧸ I₁ ≃+* O.toRingOfIntegers ⧸ I₀.val :=
    (Ideal.quotientEquiv I₀.val I₁ O.toRingOfIntegersEquiv rfl).symm
  let e₂ : O.toRingOfIntegers ⧸ I₀.val ≃+* 𝓞 K ⧸ (J : Ideal (𝓞 K)) :=
    hI₀_eq ▸ TauCeti.quotientComapEquivOfCoprime (S := O.toRingOfIntegers.toSubring)
      O.conductor_le_toRingOfIntegers hcop
  have hcard : I₁.toAddSubgroup.index = Nat.card (O.toSubalgebra ⧸ I₁) := by
    rw [AddSubgroup.index]
    rfl
  rw [hcard, Nat.card_congr (e₁.trans e₂).toEquiv, Ideal.absNorm_apply, Submodule.cardQuot_apply]

/-- For a degree-one prime `𝔭` of `𝓞 K₀` (with `p = N(𝔭)` prime) coprime to the conductor of
`O_{-n}`, the invertible fractional ideal `𝔭 ∩ O_{-n}` equals `f.invertibleFractionalIdeal` for a
primitive positive-definite binary quadratic form `f` of discriminant `-n` with `f.a = p`. -/
private theorem exists_form_eq_prime_ideal (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)))
    (hcop : 𝔭.asIdeal ⊔ (TauCeti.QuadraticOrder.numberFieldOrder (-n) hn).conductor = ⊤)
    (hp : Nat.Prime (Ideal.absNorm 𝔭.asIdeal)) :
    let O := TauCeti.QuadraticOrder.numberFieldOrder (-n) hn
    let J : TauCeti.GlobalNumberFields.integralIdealsPrimeTo O.conductorModulus :=
      ⟨𝔭.asIdeal, O.mem_integralIdealsPrimeTo_conductorModulus_iff.mpr ⟨𝔭.ne_bot, hcop⟩⟩
    ∃ (f : BinaryQuadraticForm ℤ) (hf : f.discrim = -n) (hprim : f.IsPrimitive),
      f.a = (Ideal.absNorm 𝔭.asIdeal : ℤ) ∧
      O.integralIdealsAwayConductorToInvertible (O.integralIdealsAwayConductorEquiv.symm J) =
        f.invertibleFractionalIdeal (-n) hf hprim := by
  let O := TauCeti.QuadraticOrder.numberFieldOrder (-n) hn
  let J : TauCeti.GlobalNumberFields.integralIdealsPrimeTo O.conductorModulus :=
    ⟨𝔭.asIdeal, O.mem_integralIdealsPrimeTo_conductorModulus_iff.mpr ⟨𝔭.ne_bot, hcop⟩⟩
  let I₀ := O.integralIdealsAwayConductorEquiv.symm J
  let I : O.invertibleProperFractionalIdeals := O.integralIdealsAwayConductorToInvertible I₀
  obtain ⟨f, hf, hprim, ha, r, u, hr, hu, hI⟩ :=
    exists_pos_primitive_form_invertibleFractionalIdeal_eq (-n) hn I
  -- First show `r` is a positive integer `m₀ : ℕ` by comparing `.im` in `O`.
  have hI_le_one :
      (I.val : FractionalIdeal O.toSubalgebra⁰ (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) ≤ 1 := by
    dsimp only [I]
    rw [O.coe_integralIdealsAwayConductorToInvertible_apply]
    exact FractionalIdeal.coeIdeal_le_one
  have hgen_mem : (u : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * f.idealGenerator (-n) ∈
      (I.val : FractionalIdeal O.toSubalgebra⁰ (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) := by
    rw [hI, Units.val_mul, _root_.coe_toPrincipalIdeal, coe_invertibleFractionalIdeal]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _)
      (idealGenerator_mem_fractionalIdeal f (-n) hf)
  have hgen_O : (r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * f.idealGenerator (-n) ∈
      TauCeti.QuadraticOrder.toSubalgebra (-n) hn := by
    have hmem1 : (u : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * f.idealGenerator (-n) ∈
        (1 : FractionalIdeal O.toSubalgebra⁰ (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) :=
      hI_le_one hgen_mem
    rw [FractionalIdeal.mem_one_iff] at hmem1
    obtain ⟨x, hx⟩ := hmem1
    have hmemO : (r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * f.idealGenerator (-n) ∈
        O.toSubalgebra := by
      rw [← hu, ← hx]
      exact x.property
    exact (congrArg (fun S ↦ (r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * f.idealGenerator (-n) ∈ S)
      (TauCeti.QuadraticOrder.numberFieldOrder_toSubalgebra (-n) hn)).mp hmemO
  obtain ⟨m, k, hmk⟩ := (TauCeti.QuadraticOrder.mem_toSubalgebra_iff (-n) hn _).mp hgen_O
  have hr_eq_k : r = (k : ℚ) := by
    have him := congrArg QuadraticAlgebra.im hmk
    simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_ratCast, QuadraticAlgebra.im_ratCast,
      zero_mul, add_zero, idealGenerator_im, QuadraticAlgebra.im_add, zsmul_eq_mul,
      QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, QuadraticAlgebra.im_one,
      mul_zero, TauCeti.QuadraticOrder.generator_im, Rat.cast_id] at him
    linarith
  have hk_pos : 0 < k := by
    have : (0 : ℚ) < (k : ℚ) := hr_eq_k ▸ hr
    exact_mod_cast this
  let m₀ : ℕ := k.toNat
  have hm₀_eq : (m₀ : ℤ) = k := Int.toNat_of_nonneg hk_pos.le
  have hm₀_rat : (m₀ : ℚ) = r := by rw [hr_eq_k, ← hm₀_eq]; push_cast; rfl
  -- Next show `m₀ ^ 2 ∣ Ideal.absNorm 𝔭.asIdeal`, forcing `m₀ = 1`.
  have hI_le_span :
      (I.val : FractionalIdeal O.toSubalgebra⁰ (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) ≤
        FractionalIdeal.spanSingleton O.toSubalgebra⁰
          (m₀ : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) := by
    have h1 : (I.val : FractionalIdeal O.toSubalgebra⁰ (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) =
        FractionalIdeal.spanSingleton O.toSubalgebra⁰
          (m₀ : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * f.fractionalIdeal (-n) hf := by
      rw [hI, Units.val_mul, _root_.coe_toPrincipalIdeal,
        coe_invertibleFractionalIdeal, hu, ← hm₀_rat, Rat.cast_natCast]
    rw [h1]
    calc FractionalIdeal.spanSingleton O.toSubalgebra⁰
            (m₀ : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * f.fractionalIdeal (-n) hf
        ≤ FractionalIdeal.spanSingleton O.toSubalgebra⁰
            (m₀ : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * 1 :=
          mul_le_mul_right (fractionalIdeal_le_one f (-n) hf) _
      _ = FractionalIdeal.spanSingleton O.toSubalgebra⁰
            (m₀ : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) := mul_one _
  have h𝔭_le : 𝔭.asIdeal ≤ Ideal.span {(m₀ : 𝓞 (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0))} := by
    have hmap_eq : I₀.val.map (O.toRingOfIntegers.val :
        O.toRingOfIntegers →+* 𝓞 (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) = 𝔭.asIdeal := by
      rw [← O.coe_integralIdealsAwayConductorEquiv_apply]
      exact congrArg Subtype.val (O.integralIdealsAwayConductorEquiv.apply_symm_apply J)
    rw [← hmap_eq, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap]
    have hxI : (((x : 𝓞 (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) :
        QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) ∈
        (I.val : FractionalIdeal O.toSubalgebra⁰ (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) := by
      dsimp only [I]
      rw [O.coe_integralIdealsAwayConductorToInvertible_apply, FractionalIdeal.mem_coeIdeal]
      exact ⟨O.toRingOfIntegersEquiv x, Ideal.mem_map_of_mem _ hx, O.coe_toRingOfIntegersEquiv x⟩
    obtain ⟨a, ha_eq⟩ := (FractionalIdeal.mem_spanSingleton O.toSubalgebra⁰).mp (hI_le_span hxI)
    let a' : 𝓞 (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) :=
      (O.toRingOfIntegersEquiv.symm a : 𝓞 (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0))
    have ha'_eq : (x : 𝓞 (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) =
        a' * (m₀ : 𝓞 (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) := by
      apply Subtype.ext
      change (((x : 𝓞 (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) :
          QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) =
        ((a' : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) *
          ((m₀ : 𝓞 (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) :
            QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0))
      rw [Algebra.smul_def] at ha_eq
      change (a : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) *
          (m₀ : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) = _ at ha_eq
      rw [← ha_eq]
      congr 1
      exact (O.coe_toRingOfIntegersEquiv_symm a).symm
    rw [Ideal.mem_span_singleton]
    change (m₀ : 𝓞 (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) ∣
      (x : 𝓞 (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0))
    rw [ha'_eq]
    exact dvd_mul_left _ _
  have hdvd_norm :
      Ideal.absNorm (Ideal.span {(m₀ : 𝓞 (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0))}) ∣
        Ideal.absNorm 𝔭.asIdeal :=
    map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr h𝔭_le)
  have hnorm_m₀ :
      Ideal.absNorm (Ideal.span {(m₀ : 𝓞 (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0))}) = m₀ ^ 2 := by
    rw [Ideal.absNorm_span_singleton]
    have hcast : (m₀ : 𝓞 (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) =
        algebraMap ℤ (𝓞 (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) (m₀ : ℤ) := by
      simp only [eq_intCast, Int.cast_natCast]
    have hrank : Module.finrank ℤ (𝓞 (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) = 2 := by
      rw [NumberField.RingOfIntegers.rank (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)]
      exact QuadraticAlgebra.finrank_eq_two ((-n : ℤ) : ℚ) 0
    rw [hcast, Algebra.norm_algebraMap, hrank]
    simp
  rw [hnorm_m₀] at hdvd_norm
  have hm₀_eq_one : m₀ = 1 := by
    have hdvd_p : m₀ ∣ Ideal.absNorm 𝔭.asIdeal :=
      dvd_trans (dvd_pow_self m₀ two_ne_zero) hdvd_norm
    rcases hp.eq_one_or_self_of_dvd m₀ hdvd_p with h1 | hself
    · exact h1
    · exfalso
      rw [hself] at hdvd_norm
      have hle : Ideal.absNorm 𝔭.asIdeal ^ 2 ≤ Ideal.absNorm 𝔭.asIdeal :=
        Nat.le_of_dvd hp.pos hdvd_norm
      have h2 : 2 ≤ Ideal.absNorm 𝔭.asIdeal := hp.two_le
      nlinarith
  have hu_one : u = 1 := by
    apply Units.ext
    rw [Units.val_one, hu, ← hm₀_rat, hm₀_eq_one, Nat.cast_one, Rat.cast_one]
  have hI_eq : I = f.invertibleFractionalIdeal (-n) hf hprim := by
    rw [hI, hu_one, map_one, one_mul]
  -- Deduce `f.a = Ideal.absNorm 𝔭.asIdeal` by comparing relative indices in `O`.
  have hidx_I := relIndex_integralIdealsAwayConductorToInvertible O J
  have hidx_f := relIndex_fractionalIdeal f (-n) hf
  have hval_eq :
      (I.val : FractionalIdeal O.toSubalgebra⁰ (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) =
        f.fractionalIdeal (-n) hf := by
    rw [hI_eq, coe_invertibleFractionalIdeal]
  have hfa_abs : f.a.natAbs = Ideal.absNorm 𝔭.asIdeal := by
    rw [← hidx_f]
    have hval_sub : ((O.integralIdealsAwayConductorToInvertible I₀).val :
        Submodule O.toSubalgebra (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) =
        (f.fractionalIdeal (-n) hf :
          Submodule O.toSubalgebra (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) :=
      congrArg FractionalIdeal.coeToSubmodule hval_eq
    have hidx_I' :
        (((O.integralIdealsAwayConductorToInvertible I₀).val :
            Submodule O.toSubalgebra (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)).restrictScalars
            ℤ).toAddSubgroup.relIndex
          O.toSubalgebra.toSubmodule.toAddSubgroup = Ideal.absNorm 𝔭.asIdeal := hidx_I
    rw [hval_sub] at hidx_I'
    exact hidx_I'
  have hfa : f.a = (Ideal.absNorm 𝔭.asIdeal : ℤ) := by
    omega
  exact ⟨f, hf, hprim, hfa, hI_eq⟩

/-- **Prime-norm ideal action on singular moduli**: if `𝔭` is a degree-one prime of `𝓞 K₀`
(with `p = Ideal.absNorm 𝔭.asIdeal` prime) coprime to the conductor of `O_{-n}`, then for every
proper class `q : PosDefProperClass n`,
`Φ_p(j(𝔭 · q), j(q)) = 0`. -/
theorem evalBivar_modularPoly_prime_picClass_mul (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)))
    (hcop : 𝔭.asIdeal ⊔ (TauCeti.QuadraticOrder.numberFieldOrder (-n) hn).conductor = ⊤)
    (hp : Nat.Prime (Ideal.absNorm 𝔭.asIdeal)) (q : PosDefProperClass n) :
    let O := TauCeti.QuadraticOrder.numberFieldOrder (-n) hn
    let J : TauCeti.GlobalNumberFields.integralIdealsPrimeTo O.conductorModulus :=
      ⟨𝔭.asIdeal, O.mem_integralIdealsPrimeTo_conductorModulus_iff.mpr ⟨𝔭.ne_bot, hcop⟩⟩
    ModularForm.evalBivar (ModularForm.modularPoly (Ideal.absNorm 𝔭.asIdeal))
      (singularModulus n
        ((posDefProperClassEquivPic n hn).symm (O.picClass J * posDefProperClassToPic n hn q)))
      (singularModulus n q) = 0 := by
  let O := TauCeti.QuadraticOrder.numberFieldOrder (-n) hn
  let J : TauCeti.GlobalNumberFields.integralIdealsPrimeTo O.conductorModulus :=
    ⟨𝔭.asIdeal, O.mem_integralIdealsPrimeTo_conductorModulus_iff.mpr ⟨𝔭.ne_bot, hcop⟩⟩
  set p := Ideal.absNorm 𝔭.asIdeal
  obtain ⟨f, hf, hprim, hfa, hIf⟩ := exists_form_eq_prime_ideal n hn 𝔭 hcop hp
  have hfa_pos : 0 < f.a := by rw [hfa]; exact_mod_cast hp.pos
  let f_pos : ↥(posDef n ⊓ primitiveForms (-n)) :=
    ⟨f, (mem_posDef_inf_primitiveForms n).mpr ⟨hf, hfa_pos, hprim⟩⟩
  have hpic_f : posDefProperClassToPic n hn (Quotient.mk _ f_pos) = O.picClass J := by
    rw [posDefProperClassToPic_mk, picClass_def]
    change O.mkPic (f.invertibleFractionalIdeal (-n) hf hprim) = O.picClass J
    rw [← hIf, O.picClass_apply]
  induction q using Quotient.inductionOn with | h g₀ =>
  have hg₀_mem := (mem_posDef_inf_primitiveForms n).mp g₀.property
  have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨x, y, hxy, hcop_ev⟩ := hg₀_mem.2.2.exists_isCoprime_eval hp_ne
  obtain ⟨δ, hδ⟩ := (g₀ : BinaryQuadraticForm ℤ).exists_smul_a_eq_eval hxy
  have hco_fg : IsCoprime f.a (δ • (g₀ : BinaryQuadraticForm ℤ)).a := by
    rw [hfa, hδ]
    exact hcop_ev.symm
  have hdisc_eq : f.discrim = (δ • (g₀ : BinaryQuadraticForm ℤ)).discrim := by
    rw [hf, discrim_smul, hg₀_mem.1]
  obtain ⟨k, l, B, C, hf', hg'⟩ := exists_T_zpow_smul_eq_united hdisc_eq hco_fg
  set a' : ℤ := (δ • (g₀ : BinaryQuadraticForm ℤ)).a
  let f' : ↥(posDef n ⊓ primitiveForms (-n)) := (ModularGroup.T ^ k) • f_pos
  let g' : ↥(posDef n ⊓ primitiveForms (-n)) := (ModularGroup.T ^ l * δ) • g₀
  have hf'_eq : (f' : BinaryQuadraticForm ℤ) = ⟨(p : ℤ), B, a' * C⟩ := by
    change ModularGroup.T ^ k • f = _
    rw [hf', hfa]
  have hg'_eq : (g' : BinaryQuadraticForm ℤ) = ⟨a', B, (p : ℤ) * C⟩ := by
    change (ModularGroup.T ^ l * δ) • (g₀ : BinaryQuadraticForm ℤ) = _
    rw [mul_smul, hg', hfa]
  have hf'_mem := (mem_posDef_inf_primitiveForms n).mp f'.property
  have hg'_mem := (mem_posDef_inf_primitiveForms n).mp g'.property
  have ha'_pos : 0 < a' := by
    have := hg'_mem.2.1
    rw [hg'_eq] at this
    exact this
  have hh_disc : (⟨(p : ℤ) * a', B, C⟩ : BinaryQuadraticForm ℤ).discrim = -n := by
    have h1 := hf'_mem.1
    rw [hf'_eq, discrim_def, discrim] at h1
    rw [discrim_def, discrim]
    linear_combination h1
  have hh_prim : (⟨(p : ℤ) * a', B, C⟩ : BinaryQuadraticForm ℤ).IsPrimitive :=
    isPrimitive_mk_mul_of_isPrimitive (hf'_eq ▸ hf'_mem.2.2) (hg'_eq ▸ hg'_mem.2.2)
  let h_pos : ↥(posDef n ⊓ primitiveForms (-n)) :=
    ⟨⟨(p : ℤ) * a', B, C⟩,
      (mem_posDef_inf_primitiveForms n).mpr ⟨hh_disc, mul_pos (by exact_mod_cast hp.pos) ha'_pos,
        hh_prim⟩⟩
  have hq_f' : (Quotient.mk _ f' : PosDefProperClass n) = Quotient.mk _ f_pos :=
    Quotient.sound ⟨ModularGroup.T ^ k, rfl⟩
  have hq_g' : (Quotient.mk _ g' : PosDefProperClass n) = Quotient.mk _ g₀ :=
    Quotient.sound ⟨ModularGroup.T ^ l * δ, rfl⟩
  have hmul : O.picClass J * posDefProperClassToPic n hn (Quotient.mk _ g₀) =
      posDefProperClassToPic n hn (Quotient.mk _ h_pos) := by
    rw [← hpic_f, ← hq_f', ← hq_g']
    exact posDefProperClassToPic_mk_mul_of_united n hn hf'_eq hg'_eq rfl
  have hsymm : (posDefProperClassEquivPic n hn).symm
      (O.picClass J * posDefProperClassToPic n hn (Quotient.mk _ g₀)) =
      Quotient.mk _ h_pos := by
    rw [hmul, ← posDefProperClassEquivPic_apply n hn, Equiv.symm_apply_apply]
  change ModularForm.evalBivar (ModularForm.modularPoly p)
      (singularModulus n
        ((posDefProperClassEquivPic n hn).symm
          (O.picClass J * posDefProperClassToPic n hn (Quotient.mk _ g₀))))
      (singularModulus n (Quotient.mk _ g₀)) = 0
  rw [hsymm, ← hq_g', singularModulus_mk, singularModulus_mk]
  rw [ModularForm.evalBivar_modularPoly_eq_zero_iff hp.pos]
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![(1 : ℤ), 0; 0, (p : ℤ)]
  have hdet : M.det = (p : ℤ) := by
    simp [M, Matrix.det_fin_two]
  have hMprim : ModularForm.IsPrimitiveMatrix M := by
    rw [ModularForm.isPrimitiveMatrix_iff_forall_dvd]
    intro d hd0 _ _ _
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (by simpa [M] using hd0))
  refine ⟨M, hdet, hMprim, ?_⟩
  apply UpperHalfPlane.ext
  have hM_pos : 0 < M.det := by rw [hdet]; exact_mod_cast hp.pos
  have hsmul : ((ModularForm.matToGL M hM_pos •
      root ⟨g'.val, g'.property.1⟩ : ℍ) : ℂ) = (root ⟨g'.val, g'.property.1⟩ : ℂ) / (p : ℂ) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos (ModularForm.det_matToGL_pos M hM_pos),
      UpperHalfPlane.num, UpperHalfPlane.denom, ModularForm.coe_matToGL]
    simp [M]
  rw [hsmul, coe_root, coe_root]
  have hga : (⟨g'.val, g'.property.1⟩ : posDef n).val.a = a' := by simp [hg'_eq]
  have hgb : (⟨g'.val, g'.property.1⟩ : posDef n).val.b = B := by simp [hg'_eq]
  have hha : (⟨h_pos.val, h_pos.property.1⟩ : posDef n).val.a = (p : ℤ) * a' := rfl
  have hhb : (⟨h_pos.val, h_pos.property.1⟩ : posDef n).val.b = B := rfl
  rw [hga, hgb, hha, hhb]
  push_cast
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ha'C : (a' : ℂ) ≠ 0 := by exact_mod_cast ha'_pos.ne'
  field_simp [hpC, ha'C]

end PrimeIdealAction

/-! ### 2. Abelian Sign Rigidity -/

section SignRigidity

/-- From Kronecker's congruence at a fixed element `g`: if `act` is a group action of `G` on `G`
satisfying `act g y = g * y ∨ act g (g * y) = y` for every `y`, then `act g x = g * x` or
`act g x = g⁻¹ * x` for every `x`. -/
theorem act_eq_mul_or_inv_mul_of_or {G : Type*} [Group G] (act : G → G → G)
    (h1 : ∀ x, act 1 x = x) (hmul : ∀ g₁ g₂ x, act (g₁ * g₂) x = act g₁ (act g₂ x))
    {g : G} (hor : ∀ y, act g y = g * y ∨ act g (g * y) = y) :
    ∀ x, act g x = g * x ∨ act g x = g⁻¹ * x := by
  have hinj : Function.Injective (act g) := by
    intro x₁ x₂ h
    have h' := congrArg (act g⁻¹) h
    simpa [← hmul, h1] using h'
  intro x
  rcases hor x with hx | hx
  · exact Or.inl hx
  · rcases hor (g⁻¹ * x) with hgx | hgx
    · rw [mul_inv_cancel_left] at hgx
      have heq : g⁻¹ * x = g * x := hinj (hgx.trans hx.symm)
      have hg2 : g * g = 1 := by
        have h' : g⁻¹ = g := mul_right_cancel heq
        calc g * g = g * g⁻¹ := congrArg (g * ·) h'.symm
          _ = 1 := mul_inv_cancel g
      left
      calc act g x = act g (act g (g * x)) := by rw [hx]
        _ = act (g * g) (g * x) := (hmul g g (g * x)).symm
        _ = act 1 (g * x) := by rw [hg2]
        _ = g * x := h1 (g * x)
    · rw [mul_inv_cancel_left] at hgx
      exact Or.inr hgx

/-- **Global sign rigidity for abelian group actions**: if an abelian group `G` acts on itself so
that `act g x ∈ {g * x, g⁻¹ * x}` for all `g, x ∈ G`, then either `act g x = g * x` globally or
`act g x = g⁻¹ * x` globally. -/
theorem sign_rigidity_abelian {G : Type*} [CommGroup G] (act : G → G → G)
    (hmul : ∀ g₁ g₂ x, act (g₁ * g₂) x = act g₁ (act g₂ x))
    (hpm : ∀ g x, act g x = g * x ∨ act g x = g⁻¹ * x) :
    (∀ g x, act g x = g * x) ∨ (∀ g x, act g x = g⁻¹ * x) := by
  -- Step 0: The action is free.
  have hfree : ∀ g x, act g x = x → g = 1 := by
    intro g x hgx
    rcases hpm g x with h | h
    · have : g * x = 1 * x := by rw [← h, hgx, one_mul]
      exact mul_right_cancel this
    · have : g⁻¹ * x = 1 * x := by rw [← h, hgx, one_mul]
      exact inv_eq_one.mp (mul_right_cancel this)
  -- Step 1: For each fixed base `x`, the sign is uniform across all `g`.
  have hfixed : ∀ x, (∀ g, act g x = g * x) ∨ (∀ g, act g x = g⁻¹ * x) := by
    intro x
    by_contra h
    push Not at h
    rcases h with ⟨⟨a, ha_ne⟩, ⟨b, hb_ne⟩⟩
    have ha : act a x = a⁻¹ * x := (hpm a x).resolve_left ha_ne
    have hb : act b x = b * x := (hpm b x).resolve_right hb_ne
    have ha2 : a * a ≠ 1 := by
      intro h2
      have hinv : a⁻¹ = a := inv_eq_of_mul_eq_one_right h2
      exact ha_ne (by rw [ha, hinv])
    have hb2 : b * b ≠ 1 := by
      intro h2
      have hinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right h2
      exact hb_ne (by rw [hb, hinv])
    have hab₁ : act (a * b) x = act a (b * x) := by rw [hmul, hb]
    have hab₂ : act (a * b) x = act b (a⁻¹ * x) := by rw [mul_comm, hmul, ha]
    rcases hpm a (b * x) with h1a | h1a
    · rcases hpm b (a⁻¹ * x) with h2b | h2b
      · have heq : a * (b * x) = b * (a⁻¹ * x) := by rw [← h1a, ← hab₁, hab₂, h2b]
        have ha_inv : a = a⁻¹ := by
          apply mul_right_cancel (b := b * x)
          calc a * (b * x) = b * (a⁻¹ * x) := heq
            _ = a⁻¹ * (b * x) := by rw [mul_left_comm]
        exact ha2 ((congrArg (a * ·) ha_inv).trans (mul_inv_cancel a))
      · have heq : a * (b * x) = b⁻¹ * (a⁻¹ * x) := by rw [← h1a, ← hab₁, hab₂, h2b]
        let c : G := a * b
        have hc2 : c * c = 1 := by
          have hc_eq : c = c⁻¹ := by
            apply mul_right_cancel (b := x)
            calc c * x = a * (b * x) := by simp [c, mul_assoc]
              _ = b⁻¹ * (a⁻¹ * x) := heq
              _ = c⁻¹ * x := by simp [c, _root_.mul_inv_rev, mul_assoc]
          exact (congrArg (c * ·) hc_eq).trans (mul_inv_cancel c)
        have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
        have hact_c : ∀ z, act c z = c * z := fun z ↦ by
          rcases hpm c z with hz | hz
          · exact hz
          · rwa [hc_inv] at hz
        have hfix : act (a * a) (b * x) = b * x := by
          calc act (a * a) (b * x) = act (a * a) (act b x) := by rw [← hb]
            _ = act a (act a (act b x)) := hmul a a (act b x)
            _ = act a (act c x) := congrArg (act a) (hmul a b x).symm
            _ = act (a * c) x := (hmul a c x).symm
            _ = act (c * a) x := by rw [mul_comm]
            _ = act c (act a x) := hmul c a x
            _ = c * (a⁻¹ * x) := by rw [hact_c, ha]
            _ = b * x := by simp [c, mul_comm a b, mul_assoc]
        exact ha2 (hfree (a * a) (b * x) hfix)
    · have hab_val : act (a * b) x = a⁻¹ * (b * x) := hab₁.trans h1a
      rcases hpm (a * b) x with h3 | h3
      · have heq : (a * b) * x = a⁻¹ * (b * x) := h3.symm.trans hab_val
        have ha_inv : a = a⁻¹ := by
          apply mul_right_cancel (b := b * x)
          simpa [mul_assoc] using heq
        exact ha2 ((congrArg (a * ·) ha_inv).trans (mul_inv_cancel a))
      · have heq : (a * b)⁻¹ * x = a⁻¹ * (b * x) := h3.symm.trans hab_val
        have hb_inv : b⁻¹ = b := by
          apply mul_right_cancel (b := x)
          apply mul_left_cancel (a := a⁻¹)
          simpa [_root_.mul_inv_rev, mul_comm b⁻¹ a⁻¹, mul_assoc] using heq
        exact hb2 ((congrArg (b * ·) hb_inv.symm).trans (mul_inv_cancel b))
  -- Step 2: Uniformize across all base points `x`.
  by_cases hall : ∀ x g, act g x = g * x
  · exact Or.inl fun g x ↦ hall x g
  · push Not at hall
    rcases hall with ⟨y, g₀, hy_ne⟩
    have hy : ∀ g, act g y = g⁻¹ * y := (hfixed y).resolve_left fun h ↦ hy_ne (h g₀)
    right
    intro g x
    rcases hfixed x with hx | hx
    · let h : G := y * x⁻¹
      have hact_h : act h x = y := by
        rw [hx h]
        simp [h]
      have hgy : g * y = g⁻¹ * y := by
        calc g * y = (g * h) * x := by simp [h, mul_assoc]
          _ = act (g * h) x := (hx (g * h)).symm
          _ = act g (act h x) := hmul g h x
          _ = act g y := by rw [hact_h]
          _ = g⁻¹ * y := hy g
      have hg_eq : g = g⁻¹ := mul_right_cancel hgy
      exact (hx g).trans (congrArg (· * x) hg_eq)
    · exact hx g

end SignRigidity

end TauCeti.BinaryQuadraticForm
