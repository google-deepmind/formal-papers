module

public import PaperLib.Analysis.CStarAlgebra.Irreducible
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import TauCeti.Analysis.CStarAlgebra.GNS.Uniqueness
public import TauCeti.Analysis.CStarAlgebra.State.Space
public import TauCeti.Analysis.InnerProductSpace.HilbertSum

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Pure States, GNS Radon–Nikodym Order Duality, and the Gelfand–Naimark Theorem

This module develops norm attainment and spectral order detection by states and pure states on
complex $C^*$-algebras, establishes the Gelfand–Naimark–Segal (GNS) Radon–Nikodym order isomorphism
and Segal's pure-state irreducibility criterion (together with its commutative specialization to the
character space), and constructs the universal isometric Gelfand–Naimark representation on the
Hilbert direct sum of state GNS spaces.

## Main declarations

* `TauCeti.exists_mem_extremePoints_stateSpace_norm_eq`,
  `TauCeti.exists_mem_extremePoints_stateSpace_apply_eq_norm`,
  `TauCeti.exists_mem_extremePoints_stateSpace_star_mul_self`,
  `TauCeti.isSelfAdjoint_iff_forall_stateSpace_im_eq_zero`,
  `TauCeti.isSelfAdjoint_iff_forall_extremePoints_im_eq_zero`,
  `TauCeti.nonneg_iff_forall_stateSpace_nonneg`,
  `TauCeti.nonneg_iff_forall_extremePoints_nonneg`,
  `TauCeti.exists_mem_stateSpace_star_mul_self`, `TauCeti.stateSpace_nonempty_of_nonUnital`,
  `TauCeti.norm_sq_eq_sSup_stateSpace`: state and pure-state norm attainment and order detection.
* `PositiveLinearMap.instPartialOrder`, `PositiveLinearMap.le_iff`,
  `PositiveLinearMap.toWeakDual`, `PositiveLinearMap.toWeakDual_def`,
  `PositiveLinearMap.toWeakDual_injective`, `PositiveLinearMap.gnsRadonNikodymFunctional`,
  `PositiveLinearMap.gnsIntertwinerOfLe`, `PositiveLinearMap.gnsRadonNikodymOp`,
  `PositiveLinearMap.gnsRadonNikodymOrderIso`,
  `PositiveLinearMap.toWeakDual_mem_extremePoints_stateSpace_iff_isIrreducible`,
  `TauCeti.stateToPositiveLinearMap`, `TauCeti.mem_extremePoints_stateSpace_iff_isIrreducible`,
  `TauCeti.characterSpace_subset_stateSpace`,
  `TauCeti.mem_extremePoints_stateSpace_iff_mem_characterSpace`: GNS Radon–Nikodym order
  isomorphism, Segal's pure-state criterion, and commutative pure states.
* `CStarAlgebra.StateIndex`, `CStarAlgebra.UniversalGNSSpace`, `CStarAlgebra.gelfandNaimarkRep`,
  `CStarAlgebra.injective_gelfandNaimarkRep`, `CStarAlgebra.isometry_gelfandNaimarkRep`,
  `CStarAlgebra.unitalGelfandNaimarkRep`, `CStarAlgebra.injective_unitalGelfandNaimarkRep`,
  `CStarAlgebra.isometry_unitalGelfandNaimarkRep`, `CStarAlgebra.exists_isometric_starAlgHom`,
  `CStarAlgebra.exists_unital_isometric_starAlgHom`: the universal Gelfand–Naimark theorem.
-/

@[expose] public section

open Set Filter WeakDual
open scoped ComplexOrder CStarAlgebra InnerProductSpace ENNReal lp Topology

/-! ### State Separation, Norm Attainment, and Order Detection -/

namespace TauCeti

section StateSeparationUnital
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
private lemma map_star_of_mem_stateSpace {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {φ : WeakDual ℂ B} (hφ : φ ∈ stateSpace B) (a : B) :
    φ (star a) = star (φ a) := by
  obtain ⟨ω, -, rfl⟩ := mem_stateSpace_iff_exists_positiveLinearMap.mp hφ; exact map_star ω a

/-- **Pure-state norm attainment for normal elements.** In a nontrivial unital complex
$C^*$-algebra `A`, every normal element `a` admits `φ ∈ extremePoints ℝ (stateSpace A)` with
`‖φ a‖ = ‖a‖`. -/
theorem exists_mem_extremePoints_stateSpace_norm_eq [Nontrivial A] (a : A) [IsStarNormal a] :
    ∃ φ ∈ extremePoints ℝ (stateSpace A), ‖φ a‖ = ‖a‖ := by
  let B := StarAlgebra.elemental ℂ a; let aB : B := ⟨a, StarAlgebra.elemental.self_mem ℂ a⟩
  let f : C(characterSpace ℂ B, ℂ) := gelfandStarTransform B aB
  have hf_norm : ‖f‖ = ‖a‖ := by
    simpa [f, aB] using (StarAlgEquiv.isometry (gelfandStarTransform B)).norm_map_of_map_zero
      (map_zero _) aB
  obtain ⟨χ, -, hχ⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_norm.comp f.continuous).continuousOn
  have hχ_norm : ‖χ aB‖ = ‖a‖ := hf_norm ▸ le_antisymm (ContinuousMap.norm_coe_le_norm f χ)
    (ContinuousMap.norm_le _ (norm_nonneg _) |>.mpr fun ψ ↦ hχ (Set.mem_univ ψ))
  let ζ : ℂ := if χ aB = 0 then 1 else star (χ aB) / ‖χ aB‖
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp [ζ]; split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hζ_mul : ζ * χ aB = (‖a‖ : ℂ) := by
    dsimp [ζ]; split_ifs with h0
    · rw [h0, mul_zero, ← hχ_norm, h0, norm_zero, Complex.ofReal_zero]
    · have hn0 : (‖χ aB‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      rw [div_mul_eq_mul_div, RCLike.conj_mul, sq, hχ_norm]
      exact mul_div_cancel_right₀ (‖a‖ : ℂ) (hχ_norm ▸ hn0)
  let gB : B.toSubalgebra.toSubmodule →L[ℂ] ℂ :=
    ⟨(toStrongDual (χ : WeakDual ℂ B)).toLinearMap, (toStrongDual (χ : WeakDual ℂ B)).cont⟩
  have hgB_norm : ‖gB‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
    ((toStrongDual (χ : WeakDual ℂ B)).le_opNorm x).trans <| mul_le_mul_of_nonneg_right
      (by simpa using CharacterSpace.norm_toStrongDual_le_one χ) (norm_nonneg _)
  obtain ⟨g, hg_ext, hg_norm⟩ := exists_extension_norm_eq B.toSubalgebra.toSubmodule gB
  have hg1 : g 1 = 1 := (hg_ext ⟨1, B.one_mem⟩).trans (map_one χ)
  have hgnorm1 : ‖g‖ = 1 :=
    le_antisymm (hg_norm.trans_le hgB_norm) (by simpa [hg1] using g.le_opNorm 1)
  let χ_ext : WeakDual ℂ A := StrongDual.toWeakDual g
  have hχ_ext_mem : χ_ext ∈ stateSpace A :=
    mem_stateSpace_iff_norm_eq_one_and_map_one.mpr ⟨by simpa [χ_ext] using hgnorm1, hg1⟩
  let F : Set (WeakDual ℂ A) := {φ ∈ stateSpace A | (ζ * φ a).re = ‖a‖}
  have hF_ne : F.Nonempty :=
    ⟨χ_ext, hχ_ext_mem, by rw [show χ_ext a = χ aB from hg_ext aB, hζ_mul, Complex.ofReal_re]⟩
  have hF_closed : IsClosed F := isClosed_stateSpace.inter <| isClosed_eq
    (Complex.continuous_re.comp (continuous_const.mul (continuous_eval continuous_id a)))
    continuous_const
  have hF_extr : IsExtreme ℝ (stateSpace A) F := by
    refine ⟨sep_subset _ _, fun ψ₁ hψ₁ ψ₂ hψ₂ φ hφF ⟨u, v, hu, hv, huv, hcomb⟩ ↦ ?_⟩
    subst hcomb
    have hle : ∀ ψ ∈ stateSpace A, (ζ * ψ a).re ≤ ‖a‖ := fun ψ hψ ↦
      (Complex.re_le_norm _).trans (by rw [norm_mul, hζ_norm, one_mul]; exact
        norm_apply_le_of_mem_stateSpace hψ a)
    have heq : u * (ζ * ψ₁ a).re + v * (ζ * ψ₂ a).re = ‖a‖ := by
      have hre : (ζ * ((u • ψ₁ + v • ψ₂) a)).re = ‖a‖ := hφF.2
      have hval : (u • ψ₁ + v • ψ₂) a = (u : ℂ) * ψ₁ a + (v : ℂ) * ψ₂ a := by
        simp [Complex.real_smul]
      rw [hval, mul_add, ← mul_assoc, ← mul_assoc, mul_comm ζ (u : ℂ), mul_assoc,
        mul_comm ζ (v : ℂ), mul_assoc] at hre
      simpa [Complex.add_re, Complex.re_ofReal_mul] using hre
    refine ⟨hψ₁, le_antisymm (hle ψ₁ hψ₁) (le_of_not_gt fun hlt ↦ ?_)⟩
    linarith [mul_lt_mul_of_pos_left hlt hu, mul_le_mul_of_nonneg_left (hle ψ₂ hψ₂) hv.le,
      show u * ‖a‖ + v * ‖a‖ = ‖a‖ by rw [← add_mul, huv, one_mul]]
  have hF_cpt : IsCompact F := isCompact_stateSpace.of_isClosed_subset hF_closed (sep_subset _ _)
  obtain ⟨φ, hφF⟩ := hF_cpt.extremePoints_nonempty hF_ne
  have hφ_ext : φ ∈ extremePoints ℝ (stateSpace A) :=
    hF_extr.extremePoints_subset_extremePoints hφF
  refine ⟨φ, hφ_ext, le_antisymm (norm_apply_le_of_mem_stateSpace hφ_ext.1 a) ?_⟩
  exact hφF.1.2.symm.trans_le ((Complex.re_le_norm _).trans_eq (by rw [norm_mul, hζ_norm, one_mul]))

/-- **Pure-state norm attainment for positive elements.** In a nontrivial unital complex
$C^*$-algebra `A`, every `0 ≤ a` admits `φ ∈ extremePoints ℝ (stateSpace A)` with `φ a = ‖a‖`. -/
theorem exists_mem_extremePoints_stateSpace_apply_eq_norm [Nontrivial A] {a : A} (ha : 0 ≤ a) :
    ∃ φ ∈ extremePoints ℝ (stateSpace A), φ a = ‖a‖ := by
  have : IsStarNormal a := ha.isSelfAdjoint.isStarNormal
  obtain ⟨φ, hφ, hnorm⟩ := exists_mem_extremePoints_stateSpace_norm_eq a
  exact ⟨φ, hφ, hnorm ▸ Complex.eq_coe_norm_of_nonneg (map_nonneg_of_mem_stateSpace hφ.1 ha)⟩

/-- **Pure-state squared-norm attainment.** In a nontrivial unital complex $C^*$-algebra `A`,
every `x : A` admits `φ ∈ extremePoints ℝ (stateSpace A)` with `φ (star x * x) = ‖x‖ ^ 2`. -/
theorem exists_mem_extremePoints_stateSpace_star_mul_self [Nontrivial A] (x : A) :
    ∃ φ ∈ extremePoints ℝ (stateSpace A), φ (star x * x) = ‖x‖ ^ 2 := by
  obtain ⟨φ, hφ, hval⟩ := exists_mem_extremePoints_stateSpace_apply_eq_norm (star_mul_self_nonneg x)
  exact ⟨φ, hφ, by rw [hval, CStarRing.norm_star_mul_self, ← sq, Complex.ofReal_pow]⟩

/-- **Pure-state detection of self-adjointness.** In a unital complex $C^*$-algebra `A`, `a : A`
is self-adjoint iff `(φ a).im = 0` for every pure state `φ ∈ extremePoints ℝ (stateSpace A)`. -/
theorem isSelfAdjoint_iff_forall_extremePoints_im_eq_zero {a : A} :
    IsSelfAdjoint a ↔ ∀ φ ∈ extremePoints ℝ (stateSpace A), (φ a).im = 0 := by
  refine ⟨fun ha φ hφ ↦ ?_, fun h ↦ ?_⟩
  · exact Complex.conj_eq_iff_im.mp (ha.star_eq ▸ map_star_of_mem_stateSpace hφ.1 a).symm
  · rcases subsingleton_or_nontrivial A with hsub | hnt
    · exact Subsingleton.elim a 0 ▸ IsSelfAdjoint.zero A
    · let b : A := (imaginaryPart a : A)
      have hb_sa : IsSelfAdjoint b := (imaginaryPart a).property
      have : IsStarNormal b := hb_sa.isStarNormal
      obtain ⟨φ, hφ, hnorm⟩ := exists_mem_extremePoints_stateSpace_norm_eq b
      have hφb : φ b = 0 := by
        have hre_im : (φ (realPart a : A)).im = 0 := Complex.conj_eq_iff_im.mp
          ((realPart a).property.star_eq ▸ map_star_of_mem_stateSpace hφ.1 (realPart a : A)).symm
        have him_b : (φ b).im = 0 :=
          Complex.conj_eq_iff_im.mp (hb_sa.star_eq ▸ map_star_of_mem_stateSpace hφ.1 b).symm
        have hexp : φ a = φ (realPart a : A) + Complex.I * φ b := by
          conv_lhs => rw [(realPart_add_I_smul_imaginaryPart a).symm]
          exact ((toStrongDual φ).map_add _ _).trans
            (congrArg (φ (realPart a : A) + ·) ((toStrongDual φ).map_smul Complex.I b))
        have hb_re : (φ b).re = 0 := by
          have him := congrArg Complex.im hexp; simp [hre_im, h φ hφ] at him; exact him.symm
        exact Complex.ext hb_re him_b
      have hb0 : b = 0 := norm_eq_zero.mp (by rw [← hnorm, hφb, norm_zero])
      rw [(realPart_add_I_smul_imaginaryPart a).symm, show (imaginaryPart a : A) = b from rfl,
        hb0, smul_zero, add_zero]
      exact (realPart a).property

/-- **State detection of self-adjointness.** In a unital complex $C^*$-algebra `A`, `a : A` is
self-adjoint iff `(φ a).im = 0` for every state `φ ∈ stateSpace A`. -/
theorem isSelfAdjoint_iff_forall_stateSpace_im_eq_zero {a : A} :
    IsSelfAdjoint a ↔ ∀ φ ∈ stateSpace A, (φ a).im = 0 := by
  refine ⟨fun ha φ hφ ↦ ?_, fun h ↦ ?_⟩
  · exact Complex.conj_eq_iff_im.mp (ha.star_eq ▸ map_star_of_mem_stateSpace hφ a).symm
  · exact isSelfAdjoint_iff_forall_extremePoints_im_eq_zero.mpr fun φ hφ ↦ h φ hφ.1

/-- **Pure-state detection of positivity.** In a unital complex $C^*$-algebra `A`, `0 ≤ a` holds
iff `0 ≤ φ a` for every pure state `φ ∈ extremePoints ℝ (stateSpace A)`. -/
theorem nonneg_iff_forall_extremePoints_nonneg {a : A} :
    0 ≤ a ↔ ∀ φ ∈ extremePoints ℝ (stateSpace A), 0 ≤ φ a := by
  refine ⟨fun ha φ hφ ↦ map_nonneg_of_mem_stateSpace hφ.1 ha, fun h ↦ ?_⟩
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · rw [Subsingleton.elim a 0]
  · have hsa : IsSelfAdjoint a := isSelfAdjoint_iff_forall_extremePoints_im_eq_zero.mpr
      fun φ hφ ↦ (Complex.nonneg_iff.mp (h φ hφ)).2.symm
    have hdecomp : a⁺ - a⁻ = a := CFC.posPart_sub_negPart a hsa
    have hap_nn : 0 ≤ a⁺ := CFC.posPart_nonneg a
    have han_nn : 0 ≤ a⁻ := CFC.negPart_nonneg a
    let c : A := algebraMap ℝ A ‖a⁺‖; let b : A := c - a
    have hb_eq : b = (c - a⁺) + a⁻ := by change c - a = (c - a⁺) + a⁻; nth_rw 1 [← hdecomp]; abel
    have hb_nn : 0 ≤ b := han_nn.trans (hb_eq ▸ le_add_of_nonneg_left
      (sub_nonneg.mpr hap_nn.isSelfAdjoint.le_algebraMap_norm_self))
    obtain ⟨φ, hφ, hφb⟩ := exists_mem_extremePoints_stateSpace_apply_eq_norm hb_nn
    have hφ_le : (‖b‖ : ℂ) ≤ (‖a⁺‖ : ℂ) := by
      rw [← hφb]
      have hval : φ b = (‖a⁺‖ : ℂ) - φ a := by
        dsimp [b, c]; rw [Algebra.algebraMap_eq_smul_one]
        change (toStrongDual φ) (‖a⁺‖ • (1 : A) - a) = _
        rw [map_sub, ← Complex.coe_smul, map_smul, toStrongDual_apply,
          map_one_of_mem_stateSpace hφ.1, smul_eq_mul, mul_one, toStrongDual_apply]
      exact hval ▸ sub_le_self _ (h φ hφ)
    have hnorm_b_le : ‖b‖ ≤ ‖a⁺‖ := by simpa using (Complex.nonneg_iff.mp (sub_nonneg.mpr hφ_le)).1
    have : IsStarNormal a := hsa.isStarNormal
    let B := StarAlgebra.elemental ℂ a
    have : IsClosed (B : Set A) := StarAlgebra.elemental.isClosed ℂ a
    have ha_mem : a ∈ B := StarAlgebra.elemental.self_mem ℂ a
    have hap_mem : a⁺ ∈ B := by
      rw [CFC.posPart_def, cfcₙ_eq_cfc]; exact cfc_mem (𝕜' := ℂ) (·⁺ : ℝ → ℝ) ha_mem
    have han_mem : a⁻ ∈ B := by
      rw [CFC.negPart_def, cfcₙ_eq_cfc]; exact cfc_mem (𝕜' := ℂ) (·⁻ : ℝ → ℝ) ha_mem
    have hc_mem : c ∈ B := by
      dsimp [c]; rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]
      exact B.smul_mem B.one_mem _
    let anB : B := ⟨a⁻, han_mem⟩; let apB : B := ⟨a⁺, hap_mem⟩
    let bB : B := ⟨b, B.sub_mem hc_mem ha_mem⟩
    have han_spec : (‖a⁻‖ : ℂ) ∈ spectrum ℂ anB := by
      have hmemC := spectrum.algebraMap_mem ℂ (CStarAlgebra.norm_mem_spectrum_of_nonneg a⁻ han_nn)
      rwa [StarSubalgebra.spectrum_eq (S := B) (a := anB)]
    obtain ⟨ω, hω_an⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp han_spec
    by_contra hnot
    have han_ne : a⁻ ≠ 0 := fun h0 ↦ hnot (by rw [← hdecomp, h0, sub_zero]; exact hap_nn)
    have hω_prod : ω apB * ω anB = 0 := by
      rw [← map_mul, show apB * anB = 0 from Subtype.ext (CFC.posPart_mul_negPart a), map_zero]
    have hω_ap_zero : ω apB = 0 := (mul_eq_zero.mp hω_prod).resolve_right
      (hω_an ▸ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr han_ne))
    have hω_b : ω bB = (‖a⁺‖ + ‖a⁻‖ : ℝ) := by
      rw [show bB = algebraMap ℝ B ‖a⁺‖ - apB + anB from Subtype.ext hb_eq, map_add, map_sub,
        hω_ap_zero, sub_zero, hω_an, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul,
        map_smul, map_one, smul_eq_mul, mul_one, Complex.ofReal_add]
    have hle_b : ‖a⁺‖ + ‖a⁻‖ ≤ ‖b‖ := by
      have h3 : ‖ω bB‖ ≤ ‖bB‖ := (((toStrongDual (ω : WeakDual ℂ B)).le_opNorm bB).trans
        (mul_le_mul_of_nonneg_right (by simpa using CharacterSpace.norm_toStrongDual_le_one ω)
          (norm_nonneg _))).trans_eq (one_mul _)
      rwa [hω_b, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h3
    linarith [norm_pos_iff.mpr han_ne]

/-- **State detection of positivity.** In a unital complex $C^*$-algebra `A`, `0 ≤ a` holds iff
`0 ≤ φ a` for every state `φ ∈ stateSpace A`. -/
theorem nonneg_iff_forall_stateSpace_nonneg {a : A} :
    0 ≤ a ↔ ∀ φ ∈ stateSpace A, 0 ≤ φ a := by
  refine ⟨fun ha φ hφ ↦ map_nonneg_of_mem_stateSpace hφ ha, fun h ↦ ?_⟩
  exact nonneg_iff_forall_extremePoints_nonneg.mpr fun φ hφ ↦ h φ hφ.1
end StateSeparationUnital

section StateSeparationNonUnital
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Non-unital state norm attainment.** For every nonzero `x : A` in a complex $C^*$-algebra `A`,
restricting a pure state on `A⁺¹` yields `φ ∈ stateSpace A` with `φ (star x * x) = ‖x‖ ^ 2`. -/
theorem exists_mem_stateSpace_star_mul_self {x : A} (hx : x ≠ 0) :
    ∃ φ ∈ stateSpace A, φ (star x * x) = (‖x‖ ^ 2 : ℂ) := by
  have : Nontrivial A⁺¹ := ⟨(x : A⁺¹), 0, fun h ↦ hx (Unitization.inr_injective h)⟩
  obtain ⟨φ₁, hφ₁, hval⟩ := exists_mem_extremePoints_stateSpace_star_mul_self (x : A⁺¹)
  let φ : WeakDual ℂ A := pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁
  have hφ_pos : ∀ a : A, 0 ≤ a → 0 ≤ φ a := fun a ha ↦ by
    rw [pullbackFunctional_apply]
    exact map_nonneg_of_mem_stateSpace hφ₁.1 ((Unitization.inr_nonneg_iff ℂ).mpr ha)
  have hφ_val : φ (star x * x) = (‖x‖ ^ 2 : ℂ) := by
    rw [pullbackFunctional_apply, Unitization.inrNonUnitalStarAlgHom_apply,
      Unitization.inr_mul, Unitization.inr_star, hval, Unitization.norm_inr]
  have hφ_norm_le : ‖toStrongDual φ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun a ↦ by simpa [φ, one_mul, Unitization.norm_inr] using
      norm_apply_le_of_mem_stateSpace hφ₁.1 (a : A⁺¹)
  have hx_norm_pos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
  let u : A := (‖x‖ ^ 2)⁻¹ • (star x * x)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_norm_pos.le),
      CStarRing.norm_star_mul_self, ← sq, inv_mul_cancel₀ hx_norm_pos.ne']
  have hφ_u : φ u = 1 := by
    change (toStrongDual φ) ((‖x‖ ^ 2)⁻¹ • (star x * x)) = 1
    rw [← Complex.coe_smul, map_smul, toStrongDual_apply, hφ_val, smul_eq_mul,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, inv_mul_cancel₀ hx_norm_pos.ne',
      Complex.ofReal_one]
  exact ⟨φ, mem_stateSpace_iff.mpr ⟨hφ_pos,
    le_antisymm hφ_norm_le (by simpa [hφ_u, hu_norm] using (toStrongDual φ).le_opNorm u)⟩, hφ_val⟩

/-- **Existence of states on non-unital $C^*$-algebras.** Every nontrivial complex $C^*$-algebra
has a nonempty state space. -/
theorem stateSpace_nonempty_of_nonUnital [Nontrivial A] : (stateSpace A).Nonempty := by
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  obtain ⟨φ, hφ, -⟩ := exists_mem_stateSpace_star_mul_self hx; exact ⟨φ, hφ⟩

/-- **Supremum formula for the $C^*$-norm via states.** In a nontrivial complex $C^*$-algebra `A`,
`‖x‖ ^ 2 = sSup ((fun φ ↦ ‖φ (star x * x)‖) '' stateSpace A)` for every `x : A`. -/
theorem norm_sq_eq_sSup_stateSpace [Nontrivial A] (x : A) :
    ‖x‖ ^ 2 = sSup ((fun φ : WeakDual ℂ A ↦ ‖φ (star x * x)‖) '' stateSpace A) := by
  have hne : ((fun φ : WeakDual ℂ A ↦ ‖φ (star x * x)‖) '' stateSpace A).Nonempty :=
    stateSpace_nonempty_of_nonUnital.image _
  have hupper : ∀ φ ∈ stateSpace A, ‖φ (star x * x)‖ ≤ ‖x‖ ^ 2 := fun φ hφ ↦ by
    simpa [CStarRing.norm_star_mul_self, sq] using norm_apply_le_of_mem_stateSpace hφ (star x * x)
  have hbdd : BddAbove ((fun φ : WeakDual ℂ A ↦ ‖φ (star x * x)‖) '' stateSpace A) :=
    ⟨‖x‖ ^ 2, by rintro _ ⟨φ, hφ, rfl⟩; exact hupper φ hφ⟩
  refine le_antisymm ?_ (csSup_le hne (by rintro _ ⟨φ, hφ, rfl⟩; exact hupper φ hφ))
  by_cases hx : x = 0
  · obtain ⟨φ, hφ⟩ := stateSpace_nonempty_of_nonUnital (A := A)
    exact (by simp [hx] : ‖x‖ ^ 2 = ‖φ (star x * x)‖) ▸ le_csSup hbdd ⟨φ, hφ, rfl⟩
  · obtain ⟨φ, hφ, hval⟩ := exists_mem_stateSpace_star_mul_self hx
    have hnorm : ‖φ (star x * x)‖ = ‖x‖ ^ 2 := by
      rw [hval, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact hnorm ▸ le_csSup hbdd ⟨φ, hφ, rfl⟩
end StateSeparationNonUnital

end TauCeti


/-! ### GNS Radon–Nikodym Theorem and Segal's Pure-State Criterion -/

namespace PositiveLinearMap

section OrderAndWeakDual
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Canonical domination partial order on positive linear functionals `A →ₚ[ℂ] ℂ` of a complex
$C^*$-algebra: `ψ ≤ φ` if and only if `ψ a ≤ φ a` for all `0 ≤ a`. -/
instance instPartialOrder : PartialOrder (A →ₚ[ℂ] ℂ) where
  le ψ φ := ∀ a : A, 0 ≤ a → ψ a ≤ φ a
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ a ha := (h₁ a ha).trans (h₂ a ha)
  le_antisymm ψ φ h₁ h₂ := toLinearMap_injective <|
    LinearMap.ext_on (CStarAlgebra.span_nonneg (A := A)) (f := ψ.toLinearMap) (g := φ.toLinearMap)
      fun a ha ↦ le_antisymm (h₁ a ha) (h₂ a ha)

/-- Domination order characterization on `A →ₚ[ℂ] ℂ`: `ψ ≤ φ` if and only if `ψ a ≤ φ a` for
every positive element `a ≥ 0`. -/
@[simp, grind =] theorem le_iff {ψ φ : A →ₚ[ℂ] ℂ} : ψ ≤ φ ↔ ∀ a : A, 0 ≤ a → ψ a ≤ φ a := Iff.rfl

/-- View a positive linear functional `ω : A →ₚ[ℂ] ℂ` as an element of `WeakDual ℂ A`. -/
noncomputable def toWeakDual (ω : A →ₚ[ℂ] ℂ) : WeakDual ℂ A :=
  StrongDual.toWeakDual (PositiveContinuousLinearMap.ofClass ω : A →L[ℂ] ℂ)

/-- Definitional unfolding of `PositiveLinearMap.toWeakDual`. -/
theorem toWeakDual_def (ω : A →ₚ[ℂ] ℂ) :
    ω.toWeakDual = StrongDual.toWeakDual (PositiveContinuousLinearMap.ofClass ω : A →L[ℂ] ℂ) := rfl

/-- Evaluation formula for `PositiveLinearMap.toWeakDual`. -/
@[simp, grind =] theorem toWeakDual_apply (ω : A →ₚ[ℂ] ℂ) (a : A) : ω.toWeakDual a = ω a := rfl

/-- Viewing positive linear functionals in `WeakDual ℂ A` is injective. -/
theorem toWeakDual_injective : Function.Injective (toWeakDual : (A →ₚ[ℂ] ℂ) → WeakDual ℂ A) :=
  fun _ _ h ↦ ext fun a ↦ DFunLike.congr_fun h a
end OrderAndWeakDual

section RadonNikodym
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
private lemma inner_gnsRadonNikodym_self {φ : A →ₚ[ℂ] ℂ} {S : φ.GNS →L[ℂ] φ.GNS}
    (hcomm : S ∈ φ.gnsStarAlgHom.toNonUnitalStarAlgHom.commutant) (b : A) :
    ⟪φ.gnsVector, S (φ.gnsStarAlgHom (star b * b) φ.gnsVector)⟫_ℂ =
      ⟪φ.gnsStarAlgHom b φ.gnsVector, S (φ.gnsStarAlgHom b φ.gnsVector)⟫_ℂ := by
  have hcomm_b : S * φ.gnsStarAlgHom (star b) = φ.gnsStarAlgHom (star b) * S :=
    NonUnitalStarAlgHom.mem_commutant_iff.mp hcomm (star b)
  have heq : S (φ.gnsStarAlgHom (star b * b) φ.gnsVector) =
      (φ.gnsStarAlgHom b).adjoint (S (φ.gnsStarAlgHom b φ.gnsVector)) := by
    rw [map_mul, mul_apply_eq_comp, ← mul_apply_eq_comp, hcomm_b, mul_apply_eq_comp,
      map_star, ContinuousLinearMap.star_eq_adjoint]
  rw [heq, ContinuousLinearMap.adjoint_inner_right]

/-- Positive functional $\psi_T(a) = \langle \xi_\varphi, T \pi_\varphi(a) \xi_\varphi \rangle$
associated to a positive operator $T \in \pi_\varphi(A)'$. -/
noncomputable def gnsRadonNikodymFunctional (φ : A →ₚ[ℂ] ℂ) (T : φ.GNS →L[ℂ] φ.GNS)
    (hcomm : T ∈ φ.gnsStarAlgHom.toNonUnitalStarAlgHom.commutant) (hT0 : 0 ≤ T) : A →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun a := ⟪φ.gnsVector, T (φ.gnsStarAlgHom a φ.gnsVector)⟫_ℂ
      map_add' a b := by simp [map_add, inner_add_right]
      map_smul' c a := by simp [map_smul, inner_smul_right] }
    fun a ha ↦ by
      obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
      change 0 ≤ ⟪φ.gnsVector, T (φ.gnsStarAlgHom (star b * b) φ.gnsVector)⟫_ℂ
      rw [inner_gnsRadonNikodym_self hcomm b]
      exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hT0).inner_nonneg_right _

/-- Definitional function formula for `PositiveLinearMap.gnsRadonNikodymFunctional`. -/
theorem gnsRadonNikodymFunctional_def (φ : A →ₚ[ℂ] ℂ) (T : φ.GNS →L[ℂ] φ.GNS)
    (hcomm : T ∈ φ.gnsStarAlgHom.toNonUnitalStarAlgHom.commutant) (hT0 : 0 ≤ T) :
    (φ.gnsRadonNikodymFunctional T hcomm hT0 : A → ℂ) =
      fun a ↦ ⟪φ.gnsVector, T (φ.gnsStarAlgHom a φ.gnsVector)⟫_ℂ := rfl

/-- Pointwise evaluation formula for `PositiveLinearMap.gnsRadonNikodymFunctional`. -/
@[simp, grind =] theorem gnsRadonNikodymFunctional_apply (φ : A →ₚ[ℂ] ℂ) (T : φ.GNS →L[ℂ] φ.GNS)
    (hcomm : T ∈ φ.gnsStarAlgHom.toNonUnitalStarAlgHom.commutant) (hT0 : 0 ≤ T) (a : A) :
    φ.gnsRadonNikodymFunctional T hcomm hT0 a =
      ⟪φ.gnsVector, T (φ.gnsStarAlgHom a φ.gnsVector)⟫_ℂ := rfl

/-- When $T \in \pi_\varphi(A)'$ satisfies $0 \le T \le 1$, $\psi_T \le \varphi$. -/
theorem gnsRadonNikodymFunctional_le_self (φ : A →ₚ[ℂ] ℂ) (T : φ.GNS →L[ℂ] φ.GNS)
    (hcomm : T ∈ φ.gnsStarAlgHom.toNonUnitalStarAlgHom.commutant) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    φ.gnsRadonNikodymFunctional T hcomm hT0 ≤ φ := by
  intro a ha; obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha; rw [← sub_nonneg]
  have hsub : φ (star b * b) - φ.gnsRadonNikodymFunctional T hcomm hT0 (star b * b) =
      ⟪φ.gnsVector, (1 - T) (φ.gnsStarAlgHom (star b * b) φ.gnsVector)⟫_ℂ := by
    have hφ_eq : φ (star b * b) = ⟪φ.gnsVector, φ.gnsStarAlgHom (star b * b) φ.gnsVector⟫_ℂ := by
      simp [gnsStarAlgHom]
    rw [gnsRadonNikodymFunctional_apply, hφ_eq, sub_apply, one_apply_eq_self, inner_sub_right]
  rw [hsub, inner_gnsRadonNikodym_self (sub_mem (one_mem _) hcomm) b]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hT1)).inner_nonneg_right _

/-- Order-embedding property of `T ↦ ψ_T` on positive operators in `π_φ(A)'`. -/
theorem gnsRadonNikodymFunctional_le_iff (φ : A →ₚ[ℂ] ℂ) {T₁ T₂ : φ.GNS →L[ℂ] φ.GNS}
    (hcomm₁ : T₁ ∈ φ.gnsStarAlgHom.toNonUnitalStarAlgHom.commutant) (hT₁0 : 0 ≤ T₁)
    (hcomm₂ : T₂ ∈ φ.gnsStarAlgHom.toNonUnitalStarAlgHom.commutant) (hT₂0 : 0 ≤ T₂) :
    φ.gnsRadonNikodymFunctional T₁ hcomm₁ hT₁0 ≤ φ.gnsRadonNikodymFunctional T₂ hcomm₂ hT₂0 ↔
      T₁ ≤ T₂ := by
  refine ⟨fun hle ↦ ?_, fun hle a ha ↦ ?_⟩
  · rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive,
      ContinuousLinearMap.isPositive_iff_complex]
    have hsym : IsSelfAdjoint (T₂ - T₁) := hT₂0.isSelfAdjoint.sub hT₁0.isSelfAdjoint
    intro v; refine ⟨hsym.isSymmetric.coe_re_inner_apply_self v, ?_⟩
    have hclosed : IsClosed {w : φ.GNS | 0 ≤ (⟪(T₂ - T₁) w, w⟫_ℂ).re} :=
      isClosed_le continuous_const <| Complex.continuous_re.comp <|
        continuous_inner.comp (((T₂ - T₁).continuous).prodMk continuous_id)
    refine φ.denseRange_gnsStarAlgHom_gnsVector.induction_on v hclosed fun b ↦ ?_
    have hsym_b := hsym.isSymmetric (φ.gnsStarAlgHom b φ.gnsVector) (φ.gnsStarAlgHom b φ.gnsVector)
    rw [ContinuousLinearMap.coe_coe] at hsym_b
    have heq : ⟪(T₂ - T₁) (φ.gnsStarAlgHom b φ.gnsVector), φ.gnsStarAlgHom b φ.gnsVector⟫_ℂ =
        φ.gnsRadonNikodymFunctional T₂ hcomm₂ hT₂0 (star b * b) -
          φ.gnsRadonNikodymFunctional T₁ hcomm₁ hT₁0 (star b * b) := by
      rw [hsym_b, ← inner_gnsRadonNikodym_self (sub_mem hcomm₂ hcomm₁) b, sub_apply,
        inner_sub_right, gnsRadonNikodymFunctional_apply, gnsRadonNikodymFunctional_apply]
    change 0 ≤ (⟪(T₂ - T₁) (φ.gnsStarAlgHom b φ.gnsVector), φ.gnsStarAlgHom b φ.gnsVector⟫_ℂ).re
    exact heq ▸ (Complex.nonneg_iff.mp (sub_nonneg.mpr (hle _ (star_mul_self_nonneg b)))).1
  · obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    rw [← sub_nonneg, gnsRadonNikodymFunctional_apply, gnsRadonNikodymFunctional_apply,
      ← inner_sub_right, ← sub_apply, inner_gnsRadonNikodym_self (sub_mem hcomm₂ hcomm₁) b]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hle)).inner_nonneg_right _

private lemma norm_toPreGNS_le_of_le {ψ φ : A →ₚ[ℂ] ℂ} (h : ψ ≤ φ) (a : A) :
    ‖ψ.toPreGNS a‖ ≤ ‖φ.toPreGNS a‖ := by
  have hsq : (‖ψ.toPreGNS a‖ ^ 2 : ℂ) ≤ (‖φ.toPreGNS a‖ ^ 2 : ℂ) := by
    rw [ψ.preGNS_norm_sq, φ.preGNS_norm_sq, ψ.ofPreGNS_toPreGNS, φ.ofPreGNS_toPreGNS]
    exact h _ (star_mul_self_nonneg _)
  have hsq_r : ‖ψ.toPreGNS a‖ ^ 2 ≤ ‖φ.toPreGNS a‖ ^ 2 := by
    simpa [← Complex.ofReal_pow] using (Complex.nonneg_iff.mp (sub_nonneg.mpr hsq)).1
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_r

/-- The canonical intertwining linear contraction $J : \mathcal{H}_\varphi \to \mathcal{H}_\psi$
extending $[a]_\varphi \mapsto [a]_\psi$ when $\psi \le \varphi$. -/
noncomputable def gnsIntertwinerOfLe {ψ φ : A →ₚ[ℂ] ℂ} (h : ψ ≤ φ) : φ.GNS →L[ℂ] ψ.GNS :=
  (LinearMap.mkContinuous (ψ.toPreGNS.toLinearMap.comp φ.ofPreGNS.toLinearMap) 1 fun x ↦ by
    simpa [one_mul] using norm_toPreGNS_le_of_le h (φ.ofPreGNS x)).completion

/-- Definitional unfolding of `PositiveLinearMap.gnsIntertwinerOfLe`. -/
theorem gnsIntertwinerOfLe_def {ψ φ : A →ₚ[ℂ] ℂ} (h : ψ ≤ φ) :
    gnsIntertwinerOfLe h =
      (LinearMap.mkContinuous (ψ.toPreGNS.toLinearMap.comp φ.ofPreGNS.toLinearMap) 1 fun x ↦ by
        simpa [one_mul] using norm_toPreGNS_le_of_le h (φ.ofPreGNS x)).completion := rfl

/-- Action of `PositiveLinearMap.gnsIntertwinerOfLe h` on pre-GNS classes `[a]_φ ↦ [a]_ψ`. -/
@[simp, grind =] theorem gnsIntertwinerOfLe_coe {ψ φ : A →ₚ[ℂ] ℂ} (h : ψ ≤ φ) (a : A) :
    gnsIntertwinerOfLe h (φ.toPreGNS a : φ.GNS) = (ψ.toPreGNS a : ψ.GNS) := by
  simp [gnsIntertwinerOfLe_def]

/-- The canonical GNS intertwiner $J : \mathcal{H}_\varphi \to \mathcal{H}_\psi$ is a
contraction. -/
theorem norm_gnsIntertwinerOfLe_le_one {ψ φ : A →ₚ[ℂ] ℂ} (h : ψ ≤ φ) :
    ‖gnsIntertwinerOfLe h‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_; rw [one_mul]
  refine φ.denseRange_toGNS.induction_on v
    (isClosed_le (continuous_norm.comp (gnsIntertwinerOfLe h).continuous) continuous_norm)
    fun a ↦ ?_
  rw [toGNS_apply, gnsIntertwinerOfLe_coe, UniformSpace.Completion.norm_coe,
    UniformSpace.Completion.norm_coe]
  exact norm_toPreGNS_le_of_le h a

/-- `gnsIntertwinerOfLe h` intertwines the GNS representations of $\varphi$ and $\psi$. -/
theorem gnsIntertwinerOfLe_intertwines {ψ φ : A →ₚ[ℂ] ℂ} (h : ψ ≤ φ) (a : A) :
    gnsIntertwinerOfLe h ∘L φ.gnsStarAlgHom a = ψ.gnsStarAlgHom a ∘L gnsIntertwinerOfLe h :=
  ContinuousLinearMap.ext fun v ↦ φ.denseRange_toGNS.induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) fun b ↦ by simp [toGNS_apply]

/-- The GNS Radon–Nikodym operator $T = J^\dagger J \in \pi_\varphi(A)'$ implementing a dominated
positive linear functional $\psi \le \varphi$. -/
noncomputable def gnsRadonNikodymOp {ψ φ : A →ₚ[ℂ] ℂ} (h : ψ ≤ φ) : φ.GNS →L[ℂ] φ.GNS :=
  (gnsIntertwinerOfLe h).adjoint ∘L gnsIntertwinerOfLe h

/-- Definitional unfolding of `PositiveLinearMap.gnsRadonNikodymOp`. -/
theorem gnsRadonNikodymOp_def {ψ φ : A →ₚ[ℂ] ℂ} (h : ψ ≤ φ) :
    gnsRadonNikodymOp h = (gnsIntertwinerOfLe h).adjoint ∘L gnsIntertwinerOfLe h := rfl

/-- The GNS Radon–Nikodym operator $J^\dagger J$ belongs to the commutant $\pi_\varphi(A)'$. -/
theorem gnsRadonNikodymOp_mem_commutant {ψ φ : A →ₚ[ℂ] ℂ} (h : ψ ≤ φ) :
    gnsRadonNikodymOp h ∈ φ.gnsStarAlgHom.toNonUnitalStarAlgHom.commutant := by
  rw [NonUnitalStarAlgHom.mem_commutant_iff]; intro a
  let J := gnsIntertwinerOfLe h; have hint := gnsIntertwinerOfLe_intertwines h
  have h1 : J.adjoint ∘L J ∘L φ.gnsStarAlgHom a = J.adjoint ∘L ψ.gnsStarAlgHom a ∘L J := by
    rw [hint a]
  have h2 : J.adjoint ∘L ψ.gnsStarAlgHom a ∘L J =
      (J.adjoint ∘L ψ.gnsStarAlgHom (star a) ∘L J).adjoint := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, star_star, ContinuousLinearMap.comp_assoc]
  have h3 : (J.adjoint ∘L ψ.gnsStarAlgHom (star a) ∘L J).adjoint =
      (J.adjoint ∘L J ∘L φ.gnsStarAlgHom (star a)).adjoint := by rw [hint (star a)]
  have h4 : (J.adjoint ∘L J ∘L φ.gnsStarAlgHom (star a)).adjoint =
      φ.gnsStarAlgHom a ∘L J.adjoint ∘L J := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, star_star, ContinuousLinearMap.comp_assoc]
  change (J.adjoint ∘L J) ∘L φ.gnsStarAlgHom a = φ.gnsStarAlgHom a ∘L (J.adjoint ∘L J)
  rw [ContinuousLinearMap.comp_assoc]; exact ((h1.trans h2).trans h3).trans h4

/-- The GNS Radon–Nikodym operator $J^\dagger J$ is positive ($0 \le J^\dagger J$). -/
theorem gnsRadonNikodymOp_nonneg {ψ φ : A →ₚ[ℂ] ℂ} (h : ψ ≤ φ) :
    0 ≤ gnsRadonNikodymOp h := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  let J := gnsIntertwinerOfLe h; intro x
  have hin : ⟪gnsRadonNikodymOp h x, x⟫_ℂ = ((‖J x‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪J.adjoint (J x), x⟫_ℂ = ((‖J x‖ ^ 2 : ℝ) : ℂ)
    rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [hin]
  change (((‖J x‖ ^ 2 : ℝ) : ℂ).re : ℂ) = ((‖J x‖ ^ 2 : ℝ) : ℂ) ∧ 0 ≤ ((‖J x‖ ^ 2 : ℝ) : ℂ).re
  rw [Complex.ofReal_re]; exact ⟨rfl, sq_nonneg _⟩

/-- The GNS Radon–Nikodym operator satisfies $J^\dagger J \le 1$. -/
theorem gnsRadonNikodymOp_le_one {ψ φ : A →ₚ[ℂ] ℂ} (h : ψ ≤ φ) :
    gnsRadonNikodymOp h ≤ 1 := by
  rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ (gnsRadonNikodymOp_nonneg h)]
  have hJ := norm_gnsIntertwinerOfLe_le_one h
  calc ‖gnsRadonNikodymOp h‖
    _ ≤ ‖(gnsIntertwinerOfLe h).adjoint‖ * ‖gnsIntertwinerOfLe h‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖gnsIntertwinerOfLe h‖ * ‖gnsIntertwinerOfLe h‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ 1 * 1 := mul_le_mul hJ hJ (norm_nonneg (gnsIntertwinerOfLe h)) zero_le_one
    _ = 1 := one_mul 1

/-- Evaluating `gnsRadonNikodymFunctional` on `gnsRadonNikodymOp h` recovers the dominated
functional `ψ`. -/
@[simp] theorem gnsRadonNikodymFunctional_op {ψ φ : A →ₚ[ℂ] ℂ} (h : ψ ≤ φ) :
    φ.gnsRadonNikodymFunctional (gnsRadonNikodymOp h) (gnsRadonNikodymOp_mem_commutant h)
      (gnsRadonNikodymOp_nonneg h) = ψ := by
  ext a; rw [gnsRadonNikodymFunctional_apply, gnsRadonNikodymOp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  have h1 : gnsIntertwinerOfLe h φ.gnsVector = ψ.gnsVector := by
    rw [gnsVector_def, gnsVector_def, gnsIntertwinerOfLe_coe]
  have h2 : gnsIntertwinerOfLe h (φ.gnsStarAlgHom a φ.gnsVector) = (ψ.toPreGNS a : ψ.GNS) := by
    rw [show φ.gnsStarAlgHom a φ.gnsVector = (φ.toPreGNS a : φ.GNS) from
      φ.gnsNonUnitalStarAlgHom_apply_gnsVector a, gnsIntertwinerOfLe_coe]
  rw [h1, h2, inner_gnsVector_coe]

/-- **GNS Radon–Nikodym order isomorphism.** For a positive linear functional
$\varphi : A \to \mathbb{C}$ on a unital complex $C^*$-algebra `A`, $T \mapsto \psi_T$ with
$\psi_T(a) = \langle \xi_\varphi, T \pi_\varphi(a) \xi_\varphi \rangle$ is an order isomorphism
from $\{T \in \pi_\varphi(A)' : 0 \le T \le 1\}$ onto $\{\psi \in A^*_+ : \psi \le \varphi\}$. -/
noncomputable def gnsRadonNikodymOrderIso (φ : A →ₚ[ℂ] ℂ) :
    {T : φ.GNS →L[ℂ] φ.GNS //
        T ∈ φ.gnsStarAlgHom.toNonUnitalStarAlgHom.commutant ∧ 0 ≤ T ∧ T ≤ 1} ≃o
      {ψ : A →ₚ[ℂ] ℂ // ψ ≤ φ} where
  toFun T := ⟨φ.gnsRadonNikodymFunctional T.val T.property.1 T.property.2.1,
    φ.gnsRadonNikodymFunctional_le_self T.val T.property.1 T.property.2.1 T.property.2.2⟩
  invFun ψ := ⟨gnsRadonNikodymOp ψ.property, gnsRadonNikodymOp_mem_commutant ψ.property,
    gnsRadonNikodymOp_nonneg ψ.property, gnsRadonNikodymOp_le_one ψ.property⟩
  left_inv T := Subtype.ext <| le_antisymm
    ((φ.gnsRadonNikodymFunctional_le_iff _ _ T.property.1 T.property.2.1).mp
        (gnsRadonNikodymFunctional_op _).le)
    ((φ.gnsRadonNikodymFunctional_le_iff T.property.1 T.property.2.1 _ _).mp
        (gnsRadonNikodymFunctional_op _).ge)
  right_inv ψ := Subtype.ext (gnsRadonNikodymFunctional_op ψ.property)
  map_rel_iff' {T₁ T₂} :=
      φ.gnsRadonNikodymFunctional_le_iff T₁.property.1 T₁.property.2.1 T₂.property.1 T₂.property.2.1

/-- Pointwise evaluation formula for `PositiveLinearMap.gnsRadonNikodymOrderIso`. -/
@[simp] theorem gnsRadonNikodymOrderIso_apply (φ : A →ₚ[ℂ] ℂ)
    (T : {T : φ.GNS →L[ℂ] φ.GNS //
      T ∈ φ.gnsStarAlgHom.toNonUnitalStarAlgHom.commutant ∧ 0 ≤ T ∧ T ≤ 1}) (a : A) :
    ((φ.gnsRadonNikodymOrderIso T : {ψ : A →ₚ[ℂ] ℂ // ψ ≤ φ}) : A →ₚ[ℂ] ℂ) a =
      ⟪φ.gnsVector, T.val (φ.gnsStarAlgHom a φ.gnsVector)⟫_ℂ := rfl

/-- Underlying commutant operator of `PositiveLinearMap.gnsRadonNikodymOrderIso.symm ψ`. -/
@[simp] theorem gnsRadonNikodymOrderIso_symm_apply (φ : A →ₚ[ℂ] ℂ)
    (ψ : {ψ : A →ₚ[ℂ] ℂ // ψ ≤ φ}) :
    ((φ.gnsRadonNikodymOrderIso.symm ψ :
      {T : φ.GNS →L[ℂ] φ.GNS //
        T ∈ φ.gnsStarAlgHom.toNonUnitalStarAlgHom.commutant ∧ 0 ≤ T ∧ T ≤ 1}) :
      φ.GNS →L[ℂ] φ.GNS) = gnsRadonNikodymOp ψ.property := rfl

private lemma inner_proj_self_eq_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P : H →L[ℂ] H} (hproj : IsStarProjection P) (v : H) :
    ⟪v, P v⟫_ℂ = ((‖P v‖ ^ 2 : ℝ) : ℂ) := by
  calc ⟪v, P v⟫_ℂ
    _ = ⟪v, P.adjoint (P v)⟫_ℂ := by
        rw [← ContinuousLinearMap.star_eq_adjoint, hproj.isSelfAdjoint.star_eq,
          ← mul_apply_eq_comp, hproj.isIdempotentElem.eq]
    _ = ⟪P v, P v⟫_ℂ := ContinuousLinearMap.adjoint_inner_right P v (P v)
    _ = ((‖P v‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

private lemma gnsStarAlgHom_ne_zero {ω : A →ₚ[ℂ] ℂ} (hω1 : ω 1 = 1) :
    ω.gnsStarAlgHom.toNonUnitalStarAlgHom ≠ 0 := fun h0 ↦ by
  have h1 : ‖ω.gnsStarAlgHom.toNonUnitalStarAlgHom 1 ω.gnsVector‖ = 0 := by simp [h0]
  have h2 : ω.gnsStarAlgHom.toNonUnitalStarAlgHom 1 ω.gnsVector = ω.gnsVector :=
    congr($(ω.gnsStarAlgHom.map_one) ω.gnsVector)
  exact one_ne_zero (ω.norm_gnsVector hω1 ▸ h2 ▸ h1)

/-- **Segal's pure-state irreducibility criterion** (for normalized positive functionals). Let
`ω : A →ₚ[ℂ] ℂ` satisfy `ω 1 = 1` on a unital complex $C^*$-algebra `A`. Then `ω.toWeakDual` is
an extreme point of `TauCeti.stateSpace A` iff `ω.gnsStarAlgHom` is irreducible. -/
theorem toWeakDual_mem_extremePoints_stateSpace_iff_isIrreducible
    {ω : A →ₚ[ℂ] ℂ} (hω1 : ω 1 = 1) :
    ω.toWeakDual ∈ extremePoints ℝ (TauCeti.stateSpace A) ↔ ω.gnsStarAlgHom.IsIrreducible := by
  have hω_state : ω.toWeakDual ∈ TauCeti.stateSpace A :=
    TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun _ ha ↦ ω.map_nonneg ha, hω1⟩
  have hξ_norm : ‖ω.gnsVector‖ = 1 := ω.norm_gnsVector hω1
  rw [StarAlgHom.isIrreducible_iff,
    NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot]
  refine ⟨fun hpure ↦
      ⟨ω.gnsStarAlgHom_ne_zero hω1,
        NonUnitalStarAlgHom.eq_bot_of_projections_trivial fun P hP hproj ↦ ?_⟩,
    fun ⟨_, hcomm⟩ ↦ ⟨hω_state, fun φ₁ hφ₁ φ₂ hφ₂ ⟨u, v, hu, hv, _, hcomb⟩ ↦ ?_⟩⟩
  · have hP0 : 0 ≤ P := hproj.nonneg
    have hP1 : P ≤ 1 := sub_nonneg.mp hproj.one_sub.nonneg
    let ψP := ω.gnsRadonNikodymFunctional P hP hP0
    let ψQ := ω.gnsRadonNikodymFunctional (1 - P) (sub_mem (one_mem _) hP) (sub_nonneg.mpr hP1)
    have hsum_PQ : ∀ a : A, ψP a + ψQ a = ω a := fun a ↦ by
      rw [gnsRadonNikodymFunctional_apply, gnsRadonNikodymFunctional_apply,
        sub_apply, one_apply_eq_self, inner_sub_right, add_sub_cancel]; simp [gnsStarAlgHom]
    have ht_eq : ψP 1 = ((‖P ω.gnsVector‖ ^ 2 : ℝ) : ℂ) := by
      rw [gnsRadonNikodymFunctional_apply, map_one, one_apply_eq_self,
        inner_proj_self_eq_norm_sq hproj]
    let t : ℝ := ‖P ω.gnsVector‖ ^ 2
    have hQ1_eq : ψQ 1 = ((1 - t : ℝ) : ℂ) := by
      have h1 := hsum_PQ 1; rw [ht_eq, hω1] at h1
      calc ψQ 1 = 1 - ((t : ℝ) : ℂ) := eq_sub_of_add_eq' h1
        _ = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
    have ht1 : t ≤ 1 := by
      have hre := (Complex.nonneg_iff.mp (hQ1_eq ▸ ψQ.map_nonneg zero_le_one)).1
      rw [Complex.ofReal_re] at hre; linarith
    rcases eq_or_lt_of_le (sq_nonneg ‖P ω.gnsVector‖) with ht_zero | ht_pos
    · left
      have hPξ : P ω.gnsVector = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ht_zero.symm)
      refine ContinuousLinearMap.ext fun w ↦ ω.denseRange_gnsStarAlgHom_gnsVector.induction_on w
        (isClosed_eq P.continuous continuous_const) fun b ↦ ?_
      simpa [mul_apply_eq_comp, hPξ] using
        congr($(NonUnitalStarAlgHom.mem_commutant_iff.mp hP b) ω.gnsVector)
    · rcases eq_or_lt_of_le ht1 with ht_one | ht_lt1
      · right
        have hQξ_sq : ((‖(1 - P) ω.gnsVector‖ ^ 2 : ℝ) : ℂ) = 0 := by
          rw [← inner_proj_self_eq_norm_sq hproj.one_sub]
          have hQ0 : ψQ 1 = 0 := by rw [hQ1_eq, ht_one, sub_self, Complex.ofReal_zero]
          rwa [gnsRadonNikodymFunctional_apply, map_one, one_apply_eq_self] at hQ0
        have hQξ : (1 - P) ω.gnsVector = 0 :=
          norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp hQξ_sq))
        have h1P_comm : 1 - P ∈ ω.gnsStarAlgHom.toNonUnitalStarAlgHom.commutant :=
          sub_mem (one_mem _) hP
        have h1P_zero : 1 - P = 0 := ContinuousLinearMap.ext fun w ↦
          ω.denseRange_gnsStarAlgHom_gnsVector.induction_on w
            (isClosed_eq (1 - P).continuous continuous_const) fun b ↦ by
              simpa [mul_apply_eq_comp, hQξ] using
                congr($(NonUnitalStarAlgHom.mem_commutant_iff.mp h1P_comm b) ω.gnsVector)
        exact (sub_eq_zero.mp h1P_zero).symm
      · exfalso
        have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
        let ω₁ : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ ((t⁻¹ : ℝ) • ψP.toLinearMap) fun a ha ↦ by
          change 0 ≤ (t⁻¹ : ℝ) • ψP a; rw [Complex.real_smul]
          exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr ht_pos.le)) (ψP.map_nonneg ha)
        let ω₂ : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ (((1 - t)⁻¹ : ℝ) • ψQ.toLinearMap) fun a ha ↦ by
          change 0 ≤ ((1 - t)⁻¹ : ℝ) • ψQ a; rw [Complex.real_smul]
          exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr h1t_pos.le)) (ψQ.map_nonneg ha)
        have hω₁_state : ω₁.toWeakDual ∈ TauCeti.stateSpace A :=
          TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun _ ha ↦ ω₁.map_nonneg ha, by
            change (t⁻¹ : ℝ) • ψP 1 = 1
            rw [ht_eq, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ht_pos.ne',
              Complex.ofReal_one]⟩
        have hω₂_state : ω₂.toWeakDual ∈ TauCeti.stateSpace A :=
          TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun _ ha ↦ ω₂.map_nonneg ha, by
            change ((1 - t)⁻¹ : ℝ) • ψQ 1 = 1
            rw [hQ1_eq, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ h1t_pos.ne',
              Complex.ofReal_one]⟩
        have hcomb : t • ω₁.toWeakDual + (1 - t) • ω₂.toWeakDual = ω.toWeakDual :=
          DFunLike.ext _ _ fun a ↦ by
            change t • ((t⁻¹ : ℝ) • ψP a) + (1 - t) • (((1 - t)⁻¹ : ℝ) • ψQ a) = ω a
            rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul,
              smul_smul, mul_inv_cancel₀ h1t_pos.ne', one_smul, hsum_PQ a]
        have heq_ω₁ : ω₁.toWeakDual = ω.toWeakDual :=
          hpure.2 hω₁_state hω₂_state ⟨t, 1 - t, ht_pos, h1t_pos, add_sub_cancel t 1, hcomb⟩
        have ht_comm : (t : ℂ) • (1 : ω.GNS →L[ℂ] ω.GNS) ∈
            ω.gnsStarAlgHom.toNonUnitalStarAlgHom.commutant := SMulMemClass.smul_mem _ (one_mem _)
        have ht_nn : 0 ≤ (t : ℂ) • (1 : ω.GNS →L[ℂ] ω.GNS) :=
          smul_nonneg (Complex.zero_le_real.mpr ht_pos.le) zero_le_one
        have hψP_eq : ψP = ω.gnsRadonNikodymFunctional ((t : ℂ) • 1) ht_comm ht_nn := by
          ext a; have hval₁ : (t⁻¹ : ℝ) • ψP a = ω a := DFunLike.congr_fun heq_ω₁ a
          have hψPa : ψP a = (t : ℂ) * ω a := by
            have hm := congrArg ((t : ℂ) * ·) hval₁
            rwa [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
              mul_inv_cancel₀ ht_pos.ne', Complex.ofReal_one, one_mul] at hm
          rw [hψPa, gnsRadonNikodymFunctional_apply, smul_apply, one_apply_eq_self,
            inner_smul_right]; simp [gnsStarAlgHom]
        have hP_eq : P = (t : ℂ) • (1 : ω.GNS →L[ℂ] ω.GNS) := le_antisymm
          ((ω.gnsRadonNikodymFunctional_le_iff hP hP0 ht_comm ht_nn).mp hψP_eq.le)
          ((ω.gnsRadonNikodymFunctional_le_iff ht_comm ht_nn hP hP0).mp hψP_eq.ge)
        have hid := hproj.isIdempotentElem.eq; rw [hP_eq] at hid
        have hξ_ne : ω.gnsVector ≠ 0 := fun h0 ↦ by simp [h0] at hξ_norm
        have ht_idem_c : ((t : ℂ) * (t : ℂ)) = (t : ℂ) := smul_left_injective ℂ hξ_ne
          (by
            simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, smul_apply,
              one_apply_eq_self, smul_smul] using congr($hid ω.gnsVector))
        have ht_idem : t * t = t := by exact_mod_cast ht_idem_c
        nlinarith
  · let ψ : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ (u • (toStrongDual φ₁).toLinearMap) fun a ha ↦ by
      change 0 ≤ u • φ₁ a; rw [Complex.real_smul]
      exact mul_nonneg (Complex.zero_le_real.mpr hu.le)
        (TauCeti.map_nonneg_of_mem_stateSpace hφ₁ ha)
    have hψ_le : ψ ≤ ω := fun a ha ↦ by
      have hca : u • φ₁ a + v • φ₂ a = ω a := DFunLike.congr_fun hcomb a
      rw [← hca]; change u • φ₁ a ≤ u • φ₁ a + v • φ₂ a
      refine le_add_of_nonneg_right ?_; rw [Complex.real_smul]
      exact mul_nonneg (Complex.zero_le_real.mpr hv.le)
        (TauCeti.map_nonneg_of_mem_stateSpace hφ₂ ha)
    let T := gnsRadonNikodymOp hψ_le
    have hT_bot : T ∈ (⊥ : VonNeumannAlgebra ω.GNS) :=
      hcomm ▸ gnsRadonNikodymOp_mem_commutant hψ_le
    rw [VonNeumannAlgebra.mem_bot] at hT_bot; obtain ⟨c, hc⟩ := hT_bot
    have hψ_val : ∀ a : A, ψ a = c * ω a := fun a ↦ by
      rw [← gnsRadonNikodymFunctional_op hψ_le, gnsRadonNikodymFunctional_apply]
      change ⟪ω.gnsVector, T (ω.gnsStarAlgHom a ω.gnsVector)⟫_ℂ = c * ω a
      rw [← hc, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, inner_smul_right]
      simp [gnsStarAlgHom]
    have hc_eq : c = (u : ℂ) := by
      have h1 := hψ_val 1; rw [hω1, mul_one] at h1
      have hψ1 : ψ 1 = (u : ℂ) := by
        change u • φ₁ 1 = (u : ℂ)
        rw [TauCeti.map_one_of_mem_stateSpace hφ₁, Complex.real_smul, mul_one]
      exact h1.symm.trans hψ1
    refine DFunLike.ext _ _ fun a ↦ ?_
    have h1 := hψ_val a; rw [hc_eq] at h1
    change u • φ₁ a = (u : ℂ) * ω a at h1; rw [Complex.real_smul] at h1
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hu.ne') h1
end RadonNikodym

end PositiveLinearMap

namespace TauCeti

section StateToPositive
variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Convert a state `φ ∈ stateSpace B` into a bundled positive linear map `B →ₚ[ℂ] ℂ`. -/
noncomputable def stateToPositiveLinearMap (φ : WeakDual ℂ B) (hφ : φ ∈ stateSpace B) :
    B →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ (toStrongDual φ).toLinearMap fun _ ha ↦ map_nonneg_of_mem_stateSpace hφ ha

/-- Definitional equation for the underlying function of `stateToPositiveLinearMap`. -/
theorem stateToPositiveLinearMap_def (φ : WeakDual ℂ B) (hφ : φ ∈ stateSpace B) :
    (stateToPositiveLinearMap φ hφ : B → ℂ) = φ := rfl

/-- Evaluating `stateToPositiveLinearMap φ hφ` at `a` agrees with `φ a`. -/
@[simp, grind =] theorem stateToPositiveLinearMap_apply (φ : WeakDual ℂ B)
    (hφ : φ ∈ stateSpace B) (a : B) : stateToPositiveLinearMap φ hφ a = φ a := rfl

/-- Passing `stateToPositiveLinearMap φ hφ` back to `WeakDual ℂ B` recovers `φ`. -/
@[simp] theorem toWeakDual_stateToPositiveLinearMap (φ : WeakDual ℂ B) (hφ : φ ∈ stateSpace B) :
    (stateToPositiveLinearMap φ hφ).toWeakDual = φ := DFunLike.ext _ _ fun _ ↦ rfl
end StateToPositive

section SegalWeakDual
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Segal's pure-state irreducibility criterion** (weak-$\ast$ state space version). A state
`φ ∈ stateSpace A` on a unital complex $C^*$-algebra `A` is a pure state iff its GNS
representation is irreducible. -/
theorem mem_extremePoints_stateSpace_iff_isIrreducible {φ : WeakDual ℂ A} (hφ : φ ∈ stateSpace A) :
    φ ∈ extremePoints ℝ (stateSpace A) ↔
      (stateToPositiveLinearMap φ hφ).gnsStarAlgHom.IsIrreducible := by
  let ω := stateToPositiveLinearMap φ hφ
  simpa [ω] using ω.toWeakDual_mem_extremePoints_stateSpace_iff_isIrreducible
    (map_one_of_mem_stateSpace hφ)
end SegalWeakDual

section CommutativePureStates
variable {A : Type*} [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Every character on a commutative unital complex $C^*$-algebra is a state. -/
theorem characterSpace_subset_stateSpace :
    (characterSpace ℂ A : Set (WeakDual ℂ A)) ⊆ stateSpace A := by
  intro φ hφ; let χ : characterSpace ℂ A := ⟨φ, hφ⟩; have h1 : φ 1 = 1 := map_one χ
  have : Nontrivial A :=
    ⟨1, 0, fun h10 ↦ one_ne_zero (h1.symm.trans (by rw [h10]; exact map_zero χ))⟩
  have hle : ‖toStrongDual φ‖ ≤ 1 := by simpa using CharacterSpace.norm_toStrongDual_le_one χ
  have hge : 1 ≤ ‖toStrongDual φ‖ := by simpa [h1] using (toStrongDual φ).le_opNorm 1
  exact mem_stateSpace_iff_norm_eq_one_and_map_one.mpr ⟨le_antisymm hle hge, h1⟩

/-- **Pure states of a commutative unital $C^*$-algebra.** On a commutative unital complex
$C^*$-algebra `A`, `φ : WeakDual ℂ A` is a pure state iff `φ ∈ characterSpace ℂ A`. -/
theorem mem_extremePoints_stateSpace_iff_mem_characterSpace {φ : WeakDual ℂ A} :
    φ ∈ extremePoints ℝ (stateSpace A) ↔ φ ∈ characterSpace ℂ A := by
  refine ⟨fun hpure ↦ ?_, fun hchar ↦ ?_⟩
  · have hφ : φ ∈ stateSpace A := hpure.1
    let ω := stateToPositiveLinearMap φ hφ; have hω1 : ω 1 = 1 := map_one_of_mem_stateSpace hφ
    have hirr : ω.gnsStarAlgHom.IsIrreducible :=
      (mem_extremePoints_stateSpace_iff_isIrreducible hφ).mp hpure
    have hcomm_bot : ω.gnsStarAlgHom.toNonUnitalStarAlgHom.commutant = ⊥ :=
      ((NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot).mp hirr).2
    have hscal : ∀ a : A, ω.gnsStarAlgHom a = φ a • (1 : ω.GNS →L[ℂ] ω.GNS) := fun a ↦ by
      have hmem : ω.gnsStarAlgHom a ∈ ω.gnsStarAlgHom.toNonUnitalStarAlgHom.commutant := by
        rw [NonUnitalStarAlgHom.mem_commutant_iff]; intro b
        change ω.gnsStarAlgHom a * ω.gnsStarAlgHom b = ω.gnsStarAlgHom b * ω.gnsStarAlgHom a
        rw [← map_mul, ← map_mul, mul_comm]
      rw [hcomm_bot, VonNeumannAlgebra.mem_bot] at hmem; obtain ⟨c, hc⟩ := hmem
      have hc_val : φ a = c := by
        have hinner : ω a = ⟪ω.gnsVector, ω.gnsStarAlgHom a ω.gnsVector⟫_ℂ := by
          simp [PositiveLinearMap.gnsStarAlgHom]
        have hξ1 : ⟪ω.gnsVector, ω.gnsVector⟫_ℂ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, ω.norm_gnsVector hω1]; simp
        change ω a = c
        rw [hinner, ← hc, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
          inner_smul_right, hξ1, mul_one]
      rw [hc_val, ← Algebra.algebraMap_eq_smul_one, hc]
    have hne0 : φ ≠ 0 := fun h0 ↦
      one_ne_zero ((map_one_of_mem_stateSpace hφ).symm.trans (by rw [h0]; rfl))
    refine ⟨hne0, fun x y ↦ ?_⟩
    have hxy := hscal (x * y); rw [map_mul, hscal x, hscal y, smul_mul_smul_comm, one_mul] at hxy
    have hξ_ne : ω.gnsVector ≠ 0 := by
      have hn := ω.norm_gnsVector hω1; exact fun h0 ↦ by simp [h0] at hn
    exact (smul_left_injective ℂ hξ_ne (by simpa using congr($hxy ω.gnsVector))).symm
  · have hφ : φ ∈ stateSpace A := characterSpace_subset_stateSpace hchar
    rw [mem_extremePoints_stateSpace_iff_isIrreducible hφ, StarAlgHom.isIrreducible_iff,
      NonUnitalStarAlgHom.isIrreducible_iff]
    let ω := stateToPositiveLinearMap φ hφ; let χ : characterSpace ℂ A := ⟨φ, hchar⟩
    have hclass : ∀ a : A, ω.toGNS a = φ a • ω.gnsVector := fun a ↦ by
      have hdiff : ‖ω.toGNS (a - φ a • 1)‖ ^ 2 = 0 := by
        have hsq : (‖ω.toGNS (a - φ a • 1)‖ ^ 2 : ℂ) = 0 := by
          rw [PositiveLinearMap.toGNS_apply, UniformSpace.Completion.norm_coe,
            ω.preGNS_norm_sq, ω.ofPreGNS_toPreGNS]
          change χ (star (a - χ a • 1) * (a - χ a • 1)) = 0
          rw [map_mul, map_sub, map_smul, map_one, smul_eq_mul, mul_one, sub_self, mul_zero]
        exact Complex.ofReal_eq_zero.mp (by simpa using hsq)
      have hzero : ω.toGNS (a - φ a • 1) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
      rw [map_sub, map_smul, (ω.toGNS_apply 1).trans ω.gnsVector_def.symm] at hzero
      exact sub_eq_zero.mp hzero
    have hspan : ∀ v : ω.GNS, ∃ c : ℂ, v = c • ω.gnsVector := fun v ↦ by
      have hv_mem : v ∈ Submodule.span ℂ {ω.gnsVector} :=
        ω.denseRange_toGNS.induction_on v
          (Submodule.span ℂ {ω.gnsVector}).isClosed_of_finiteDimensional fun a ↦
            hclass a ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      rcases Submodule.mem_span_singleton.mp hv_mem with ⟨c, rfl⟩; exact ⟨c, rfl⟩
    refine ⟨ω.gnsStarAlgHom_ne_zero (map_one_of_mem_stateSpace hφ), fun K _ _ ↦ ?_⟩
    by_cases hbot : K = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨η, hηK, hη0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      obtain ⟨c, rfl⟩ := hspan η
      have hc0 : c ≠ 0 := fun h0 ↦ hη0 (by simp [h0])
      have hξK : ω.gnsVector ∈ K := by simpa [inv_smul_smul₀ hc0] using K.smul_mem c⁻¹ hηK
      rw [eq_top_iff]; intro v _; obtain ⟨d, rfl⟩ := hspan v; exact K.smul_mem d hξK
end CommutativePureStates

end TauCeti

/-! ### Noncommutative Gelfand–Naimark Universal Representation -/

namespace CStarAlgebra

section UniversalGNS
universe u
variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The index type $\mathcal{S}_+(A) = \{\omega \in A^*_+ : \|\omega\| = 1\}$ of norm-one positive
linear functionals on a (possibly non-unital) complex $C^*$-algebra `A`. -/
def StateIndex : Type u :=
  {ω : A →ₚ[ℂ] ℂ // ‖(PositiveContinuousLinearMap.ofClass ω : A →L[ℂ] ℂ)‖ = 1}

/-- The universal Gelfand–Naimark Hilbert space $\bigoplus_{\omega}^{\ell^2} \mathcal{H}_\omega$
residing in the same universe as `A`. -/
abbrev UniversalGNSSpace : Type u := lp (fun ω : StateIndex A ↦ ω.val.GNS) 2

/-- The **universal Gelfand–Naimark $\ast$-representation**
$\pi_{\mathrm{univ}} : A \to \mathcal{B}(\mathcal{H}_{\mathrm{univ}}(A))$ acting coordinatewise on
the Hilbert direct sum of state GNS spaces. -/
noncomputable def gelfandNaimarkRep :
    A →⋆ₙₐ[ℂ] (UniversalGNSSpace A →L[ℂ] UniversalGNSSpace A) where
  toFun a := lp.mapCLM 2 (fun ω : StateIndex A ↦ ω.val.gnsNonUnitalStarAlgHom a) (norm_nonneg a)
    fun ω ↦ NonUnitalStarAlgHom.norm_apply_le _ a
  map_zero' := by ext ξ ω; simp
  map_add' a b := by ext ξ ω; simp
  map_smul' c a := by ext ξ ω; simp
  map_mul' a b := by ext ξ ω; simp [mul_apply_eq_comp]
  map_star' a := by
    have hstar : ∀ ω : StateIndex A, ‖(ω.val.gnsNonUnitalStarAlgHom a).adjoint‖ ≤ ‖a‖ := fun ω ↦ by
      rw [LinearIsometryEquiv.norm_map]; exact NonUnitalStarAlgHom.norm_apply_le _ a
    rw [ContinuousLinearMap.star_eq_adjoint,
      lp.adjoint_mapCLM _ (norm_nonneg a) _ (norm_nonneg a) hstar]
    ext ξ ω; simp [← ContinuousLinearMap.star_eq_adjoint, map_star]

/-- Definitional formula for the universal Gelfand–Naimark representation `gelfandNaimarkRep`. -/
theorem gelfandNaimarkRep_def (a : A) :
    gelfandNaimarkRep A a =
      lp.mapCLM 2 (fun ω : StateIndex A ↦ ω.val.gnsNonUnitalStarAlgHom a) (norm_nonneg a)
        (fun ω ↦ NonUnitalStarAlgHom.norm_apply_le ω.val.gnsNonUnitalStarAlgHom a) := rfl

/-- Coordinatewise action of `gelfandNaimarkRep A a` on a vector `ξ : UniversalGNSSpace A`. -/
@[simp, grind =] theorem gelfandNaimarkRep_apply (a : A) (ξ : UniversalGNSSpace A)
    (ω : StateIndex A) :
    gelfandNaimarkRep A a ξ ω = ω.val.gnsNonUnitalStarAlgHom a (ξ ω) := rfl

/-- The universal Gelfand–Naimark representation is injective. -/
theorem injective_gelfandNaimarkRep : Function.Injective (gelfandNaimarkRep A) := by
  rw [injective_iff_map_eq_zero]; intro a ha; by_contra ha0
  obtain ⟨φ, hφ, hval⟩ := TauCeti.exists_mem_stateSpace_star_mul_self ha0
  obtain ⟨ω, hω_norm, rfl⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hφ
  let idx : StateIndex A := ⟨ω, hω_norm⟩
  have hval_ω : ω (star a * a) = (‖a‖ ^ 2 : ℂ) := hval
  have hclass_ne : ω.toGNS a ≠ 0 := fun h0 ↦ by
    have hsq : ((‖ω.toGNS a‖ ^ 2 : ℝ) : ℂ) = 0 := by simp [h0]
    rw [PositiveLinearMap.toGNS_apply, UniformSpace.Completion.norm_coe, Complex.ofReal_pow,
      ω.preGNS_norm_sq, ω.ofPreGNS_toPreGNS, hval_ω, ← Complex.ofReal_pow,
      Complex.ofReal_eq_zero, sq_eq_zero_iff, norm_eq_zero] at hsq
    exact ha0 hsq
  have hl := CStarAlgebra.increasingApproximateUnit A; have := hl.neBot
  have htend : Tendsto (fun e : A ↦ ω.gnsNonUnitalStarAlgHom a (ω.toGNS e))
      (CStarAlgebra.approximateUnit A) (𝓝 (ω.toGNS a)) :=
    ((ω.toGNS.continuous.tendsto a).comp (hl.tendsto_mul_left a)).congr fun e ↦ by
      simp [PositiveLinearMap.toGNS_apply]
  have hop_zero : ω.gnsNonUnitalStarAlgHom a = 0 := by
    classical
    exact ContinuousLinearMap.ext fun v ↦ by
      simpa [gelfandNaimarkRep_apply] using congr($(ha) (lp.single 2 idx v) idx)
  have htend0 : Tendsto (fun e : A ↦ ω.gnsNonUnitalStarAlgHom a (ω.toGNS e))
      (CStarAlgebra.approximateUnit A) (𝓝 0) := by simp [hop_zero]
  exact hclass_ne (tendsto_nhds_unique htend htend0)

/-- **Gelfand–Naimark theorem (universal form).** The universal GNS representation
`gelfandNaimarkRep A` is an isometry. -/
theorem isometry_gelfandNaimarkRep : Isometry (gelfandNaimarkRep A) :=
  NonUnitalStarAlgHom.isometry (gelfandNaimarkRep A) (injective_gelfandNaimarkRep A)

/-- The universal Gelfand–Naimark representation preserves norms. -/
@[simp] theorem norm_gelfandNaimarkRep (a : A) : ‖gelfandNaimarkRep A a‖ = ‖a‖ :=
  NonUnitalStarAlgHom.norm_map (gelfandNaimarkRep A) (injective_gelfandNaimarkRep A) a
end UniversalGNS

section UnitalUniversalGNS
universe u
variable (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- For a unital complex $C^*$-algebra `A`, `unitalGelfandNaimarkRep A` packages the universal
Gelfand–Naimark representation as a unital $\ast$-algebra homomorphism `A →⋆ₐ[ℂ] (H →L[ℂ] H)`. -/
noncomputable def unitalGelfandNaimarkRep :
    A →⋆ₐ[ℂ] (UniversalGNSSpace A →L[ℂ] UniversalGNSSpace A) where
  toFun := gelfandNaimarkRep A
  map_one' := by ext ξ ω; exact congr($(ω.val.gnsStarAlgHom.map_one) (ξ ω))
  map_mul' := (gelfandNaimarkRep A).map_mul'
  map_zero' := (gelfandNaimarkRep A).map_zero'
  map_add' := (gelfandNaimarkRep A).map_add'
  commutes' c := by
    ext ξ ω
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, smul_apply, one_apply_eq_self]
    exact congrArg (c • ·) (congr($(ω.val.gnsStarAlgHom.map_one) (ξ ω)))
  map_star' := (gelfandNaimarkRep A).map_star'

/-- Underlying non-unital $\ast$-algebra homomorphism of `unitalGelfandNaimarkRep A`. -/
theorem unitalGelfandNaimarkRep_def :
    (unitalGelfandNaimarkRep A).toNonUnitalStarAlgHom = gelfandNaimarkRep A := rfl

/-- Coordinatewise action of `unitalGelfandNaimarkRep A a` on `ξ : UniversalGNSSpace A`. -/
@[simp, grind =] theorem unitalGelfandNaimarkRep_apply (a : A) (ξ : UniversalGNSSpace A)
    (ω : StateIndex A) :
    unitalGelfandNaimarkRep A a ξ ω = ω.val.gnsStarAlgHom a (ξ ω) := rfl

/-- The unital universal Gelfand–Naimark representation is injective. -/
theorem injective_unitalGelfandNaimarkRep : Function.Injective (unitalGelfandNaimarkRep A) :=
  injective_gelfandNaimarkRep A

/-- The unital universal Gelfand–Naimark representation is an isometry. -/
theorem isometry_unitalGelfandNaimarkRep : Isometry (unitalGelfandNaimarkRep A) :=
  isometry_gelfandNaimarkRep A

/-- The unital universal Gelfand–Naimark representation preserves norms. -/
@[simp] theorem norm_unitalGelfandNaimarkRep (a : A) : ‖unitalGelfandNaimarkRep A a‖ = ‖a‖ :=
  norm_gelfandNaimarkRep A a
end UnitalUniversalGNS

section ExistentialGelfandNaimark
universe u

/-- **Noncommutative Gelfand–Naimark representation theorem.** Every (possibly non-unital) complex
$C^*$-algebra `A : Type u` admits a complex Hilbert space `H : Type u` in the same universe and an
isometric $\ast$-algebra homomorphism `π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)`. -/
theorem exists_isometric_starAlgHom (A : Type u) [NonUnitalCStarAlgebra A] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)), Isometry π := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  exact ⟨UniversalGNSSpace A, inferInstance, inferInstance, inferInstance,
    gelfandNaimarkRep A, isometry_gelfandNaimarkRep A⟩

/-- **Unital noncommutative Gelfand–Naimark representation theorem.** Every unital complex
$C^*$-algebra `A : Type u` admits a complex Hilbert space `H : Type u` in the same universe and a
unital isometric $\ast$-algebra homomorphism `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)`. -/
theorem exists_unital_isometric_starAlgHom (A : Type u) [CStarAlgebra A] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), Isometry π := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  exact ⟨UniversalGNSSpace A, inferInstance, inferInstance, inferInstance,
    unitalGelfandNaimarkRep A, isometry_unitalGelfandNaimarkRep A⟩
end ExistentialGelfandNaimark

end CStarAlgebra
