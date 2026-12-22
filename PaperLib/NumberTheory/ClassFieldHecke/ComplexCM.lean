/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
import PaperLib.NumberTheory.ClassFieldHecke.ComplexTorus
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.Modular
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair
import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization

/-!
# Elliptic curves with complex multiplication over number fields

Given integers `b, c` with `b² - 4 c < 0`, this module proves finiteness of complex CM
`j`-invariants, deduces algebraicity of `j` over `ℚ`, and descends the complex CM curve and its
endomorphism to a number field.
-/

noncomputable section

open Complex Filter Topology Polynomial WeierstrassCurve WeierstrassCurve.Affine
open TauCeti TauCeti.Isogeny UpperHalfPlane
open scoped UpperHalfPlane ModularForm Finset IntermediateField.algebraAdjoinAdjoin

namespace TauCeti.ComplexCM

/-! ### Section 3: Finiteness of CM `j`-invariants for fixed `(b, c)` -/

/-- Only finitely many complex `j`-invariants admit an elliptic curve with an endomorphism
satisfying `φ² - b φ + c = 0` (`b² - 4 c < 0`). -/
private theorem finite_cm_jInvariants {b c : ℤ} (hdisc : b ^ 2 - 4 * c < 0) :
    {j : ℂ | ∃ (W : WeierstrassCurve ℂ) (_ : W.IsElliptic)
      (φ : Hom W.toAffine W.toAffine),
      W.j = j ∧ φ ^ 2 - b • φ + c • (1 : Hom W.toAffine W.toAffine) = 0}.Finite := by
  classical
  set D : ℕ := (4 * c - b ^ 2).toNat
  have hD_int : (D : ℤ) = 4 * c - b ^ 2 := Int.toNat_of_nonneg (by linarith)
  have hD_pos : 0 < D := by omega
  let box : Finset (ℤ × ℤ × Bool) :=
    (Finset.Icc (-(D : ℤ)) (D : ℤ)) ×ˢ
      ((Finset.Icc (-|b| - (D : ℤ)) (|b| + (D : ℤ))) ×ˢ ({true, false} : Finset Bool))
  let toJ : ℤ × ℤ × Bool → ℂ := fun ⟨p, q, sgn⟩ ↦
    let lam : ℂ :=
      ((b : ℂ) + (if sgn then (1 : ℂ) else -1) * (Real.sqrt D : ℂ) * Complex.I) / 2
    let z : ℂ := (lam - (q : ℂ)) / (p : ℂ)
    if hz : 0 < z.im then (⟨z, hz⟩ : ℍ).periodPair.weierstrassCurve.j else 0
  refine (box.finite_toSet.image toJ).subset ?_
  rintro j ⟨W, hW, φ, rfl, hφ⟩
  obtain ⟨τ₀, C₀, hC₀⟩ := W.exists_variableChange_smul_weierstrassCurve_periodPair_eq
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ₀
  set τ : ℍ := g • τ₀
  have hlat := UpperHalfPlane.lattice_periodPair_smul g τ₀
  obtain ⟨u, hu⟩ : ∃ u : ℂˣ, τ.periodPair.lattice = (u • τ₀.periodPair).lattice :=
    ⟨(Units.mk0 (UpperHalfPlane.denom g τ₀) (UpperHalfPlane.denom_ne_zero g τ₀))⁻¹, by
      dsimp only [τ]; simpa using hlat⟩
  have hcurve_τ : τ.periodPair.weierstrassCurve =
      (⟨u, 0, 0, 0⟩ : VariableChange ℂ) • τ₀.periodPair.weierstrassCurve :=
    PeriodPair.weierstrassCurve_eq_smul_of_lattice_eq hu
  let C : VariableChange ℂ := C₀ * (⟨u, 0, 0, 0⟩ : VariableChange ℂ)⁻¹
  have hC : C • τ.periodPair.weierstrassCurve = W := by
    rw [hcurve_τ, mul_smul, inv_smul_smul, hC₀]
  have hj_eq : W.j = τ.periodPair.weierstrassCurve.j := by
    have h := variableChange_j τ.periodPair.weierstrassCurve C
    simp only [hC] at h
    exact h
  -- Conjugate `φ` from `W` to `E_τ`.
  let ι : Isogeny τ.periodPair.weierstrassCurve.toAffine W.toAffine := variableChangeIsogeny C hC
  let ι_inv : Isogeny W.toAffine τ.periodPair.weierstrassCurve.toAffine :=
    variableChangeIsogeny C⁻¹ (by rw [← hC, inv_smul_smul])
  let ψ : Hom τ.periodPair.weierstrassCurve.toAffine τ.periodPair.weierstrassCurve.toAffine :=
    (Hom.ofIsogeny ι_inv).comp (φ.comp (Hom.ofIsogeny ι))
  have hι_left : (Hom.ofIsogeny ι_inv).comp (Hom.ofIsogeny ι) = 1 := by
    rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_inv_comp, Hom.one_def, Hom.id_def]
  have hι_right : (Hom.ofIsogeny ι).comp (Hom.ofIsogeny ι_inv) = 1 := by
    rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_comp]
    have hmul : C * C⁻¹ = 1 := mul_inv_cancel C
    simp [hmul, variableChangeIsogeny_one, Hom.one_def, Hom.id_def]
  have hψ_eq : ψ ^ 2 - b • ψ + c • (1 : Hom _ _) = 0 := by
    have hψ_sq : ψ ^ 2 = (Hom.ofIsogeny ι_inv).comp ((φ ^ 2).comp (Hom.ofIsogeny ι)) := by
      simp only [sq, ψ, Hom.mul_def, Hom.comp_assoc]
      rw [← Hom.comp_assoc (Hom.ofIsogeny ι) (Hom.ofIsogeny ι_inv), hι_right, Hom.one_def,
        Hom.id_comp]
    calc ψ ^ 2 - b • ψ + c • 1
        = (Hom.ofIsogeny ι_inv).comp ((φ ^ 2 - b • φ + c • 1).comp (Hom.ofIsogeny ι)) := by
          rw [Hom.add_comp, Hom.sub_comp, Hom.zsmul_comp, Hom.zsmul_comp, Hom.comp_add,
            Hom.comp_sub, Hom.comp_zsmul, Hom.comp_zsmul, hψ_sq]
          congr 2
          rw [← hι_left]
          congr 1
          rw [Hom.one_def, Hom.id_comp]
      _ = 0 := by rw [hφ, Hom.zero_comp, Hom.comp_zero]
  obtain ⟨lam, hlam⟩ := ComplexTorus.exists_mul_weierstrassPoint_eq τ.periodPair ψ
  -- `lam ∈ τ.periodPair.lattice` since `ψ(P(1)) = P(lam) = 0`.
  have hlam_mem : lam ∈ τ.periodPair.lattice := by
    rw [← τ.periodPair.weierstrassPoint_eq_zero_iff, ← mul_one lam, ← hlam 1]
    have h1 : (1 : ℂ) ∈ τ.periodPair.lattice := by
      simpa [UpperHalfPlane.periodPair_ω₂] using τ.periodPair.ω₂_mem_lattice
    rw [τ.periodPair.weierstrassPoint_of_mem h1, Hom.pointMap_zero]
  obtain ⟨p, q, hpq⟩ := PeriodPair.mem_lattice.mp hlam_mem
  have hlam_pq : lam = (p : ℂ) * (τ : ℂ) + (q : ℂ) := by
    simpa [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂] using hpq.symm
  -- `lam² - b * lam + c = 0`.
  have hlam_quad : lam ^ 2 - (b : ℂ) * lam + (c : ℂ) = 0 := by
    by_contra hne
    set z := (τ.periodPair.ω₁ / 2) / (lam ^ 2 - (b : ℂ) * lam + (c : ℂ))
    have h0 := congrArg (fun f : Hom _ _ ↦ f.pointMap (τ.periodPair.weierstrassPoint z)) hψ_eq
    rw [Hom.add_pointMap, Hom.sub_pointMap, Hom.pow_pointMap, Hom.zsmul_pointMap,
      Hom.zsmul_pointMap, Hom.one_def, Hom.id_pointMap, Hom.zero_pointMap] at h0
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hlam] at h0
    rw [← τ.periodPair.weierstrassPointHom_apply, ← τ.periodPair.weierstrassPointHom_apply,
      ← τ.periodPair.weierstrassPointHom_apply, ← map_zsmul, ← map_zsmul, ← map_sub,
      ← map_add, τ.periodPair.weierstrassPointHom_apply,
      τ.periodPair.weierstrassPoint_eq_zero_iff] at h0
    have hval : lam * (lam * z) - b • (lam * z) + c • z = τ.periodPair.ω₁ / 2 := by
      rw [zsmul_eq_mul, zsmul_eq_mul]
      have : lam * (lam * z) - (b : ℂ) * (lam * z) + (c : ℂ) * z =
          (lam ^ 2 - (b : ℂ) * lam + (c : ℂ)) * z := by ring
      rw [this, mul_div_cancel₀ _ hne]
    rw [hval] at h0
    exact τ.periodPair.ω₁_div_two_notMem_lattice h0
  -- Extract real and imaginary parts of `lam`.
  have hlam_im_ne : lam.im ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re hlam_quad
    simp only [sub_re, add_re, sq, mul_re, h0, mul_zero, sub_zero, intCast_re, intCast_im,
      zero_re] at hre
    have hD_real : (b : ℝ) ^ 2 - 4 * (c : ℝ) < 0 := by exact_mod_cast hdisc
    nlinarith [sq_nonneg (2 * lam.re - (b : ℝ))]
  have hlam_re : lam.re = (b : ℝ) / 2 := by
    have him := congrArg Complex.im hlam_quad
    simp only [sub_im, add_im, sq, mul_im, intCast_re, intCast_im, zero_mul, add_zero,
      zero_im] at him
    have : lam.im * (2 * lam.re - (b : ℝ)) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hlam_im_ne
    linarith
  have hlam_im_sq : lam.im ^ 2 = (D : ℝ) / 4 := by
    have hre := congrArg Complex.re hlam_quad
    simp only [sub_re, add_re, sq, mul_re, intCast_re, intCast_im, zero_mul, sub_zero,
      zero_re] at hre
    have hD_r : (D : ℝ) = 4 * (c : ℝ) - (b : ℝ) ^ 2 := by exact_mod_cast hD_int
    nlinarith [hlam_re]
  have hlam_im_cases : lam.im = Real.sqrt D / 2 ∨ lam.im = -(Real.sqrt D / 2) := by
    have h1 : lam.im ^ 2 = (Real.sqrt D / 2) ^ 2 := by
      rw [hlam_im_sq, div_pow, Real.sq_sqrt (Nat.cast_nonneg D)]; ring
    exact sq_eq_sq_iff_eq_or_eq_neg.mp h1
  -- Use `τ ∈ 𝒟` (`1 ≤ normSq τ` and `|τ.re| ≤ 1 / 2`) to bound `p` and `q`.
  have hfd_norm : (1 : ℝ) ≤ Complex.normSq (τ : ℂ) := hg.1
  have hfd_re : |(τ : ℂ).re| ≤ 1 / 2 := hg.2
  have hτ_im_sq : (3 : ℝ) / 4 ≤ (τ : ℂ).im ^ 2 := by
    rw [Complex.normSq_apply] at hfd_norm
    have hre_sq : (τ : ℂ).re ^ 2 ≤ 1 / 4 := by
      have h1 := abs_le.mp hfd_re
      nlinarith
    nlinarith
  have hlam_im_eq : lam.im = (p : ℝ) * (τ : ℂ).im := by
    have := congrArg Complex.im hlam_pq
    simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero] at this
    exact this
  have hlam_re_eq : lam.re = (p : ℝ) * (τ : ℂ).re + (q : ℝ) := by
    have := congrArg Complex.re hlam_pq
    simp only [add_re, mul_re, intCast_re, intCast_im, zero_mul, sub_zero] at this
    exact this
  have hp_ne : p ≠ 0 := by
    intro h0; rw [h0, Int.cast_zero, zero_mul] at hlam_im_eq; exact hlam_im_ne hlam_im_eq
  have hp_sq_le : 3 * (p : ℝ) ^ 2 ≤ (D : ℝ) := by
    have h1 : (p : ℝ) ^ 2 * (τ : ℂ).im ^ 2 = (D : ℝ) / 4 := by
      rw [← mul_pow, ← hlam_im_eq, hlam_im_sq]
    nlinarith [sq_nonneg (p : ℝ)]
  have hp_abs_le : |p| ≤ (D : ℤ) := by
    have h1 : (p : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
      nlinarith
    have h2 : |(p : ℝ)| ≤ (D : ℝ) := by nlinarith [sq_abs (p : ℝ), abs_nonneg (p : ℝ)]
    exact_mod_cast h2
  have hq_abs_le : |q| ≤ |b| + (D : ℤ) := by
    have h1 : (2 : ℝ) * (q : ℝ) - (b : ℝ) = -2 * (p : ℝ) * (τ : ℂ).re := by linarith
    have h2 : |(2 : ℝ) * (q : ℝ) - (b : ℝ)| ≤ |(p : ℝ)| := by
      rw [h1, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg (p : ℝ)]
    have h3 : (2 : ℝ) * |(q : ℝ)| - |(b : ℝ)| ≤ |(p : ℝ)| := by
      have := abs_sub_abs_le_abs_sub ((2 : ℝ) * (q : ℝ)) (b : ℝ)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      linarith
    have hp_r : |(p : ℝ)| ≤ (D : ℝ) := by exact_mod_cast hp_abs_le
    have hq_r : |(q : ℝ)| ≤ |(b : ℝ)| + (D : ℝ) := by linarith [abs_nonneg (q : ℝ)]
    exact_mod_cast hq_r
  -- Witness membership in `toJ '' box`.
  let sgn : Bool := decide (lam.im = Real.sqrt D / 2)
  have hlam_eq_sgn : lam =
      ((b : ℂ) + (if sgn then (1 : ℂ) else -1) * (Real.sqrt D : ℂ) * Complex.I) / 2 := by
    apply Complex.ext
    · simp only [div_ofNat_re, add_re, intCast_re, mul_re, Complex.I_re, mul_zero,
        Complex.I_im, hlam_re]
      split_ifs <;> simp
    · simp only [div_ofNat_im, add_im, intCast_im, mul_im, Complex.I_re, mul_zero,
        Complex.I_im, mul_one, zero_add]
      by_cases hs : lam.im = Real.sqrt D / 2
      · have hsgn : sgn = true := decide_eq_true hs
        rw [hsgn, hs]; simp
      · have hs' := hlam_im_cases.resolve_left hs
        have hsgn : sgn = false := decide_eq_false hs
        rw [hsgn, hs']; simp; ring
  refine ⟨(p, q, sgn), ?_, ?_⟩
  · simp only [Finset.mem_coe, box, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨abs_le.mp hp_abs_le, ?_, by cases sgn <;> simp⟩
    have := abs_le.mp hq_abs_le
    exact ⟨by linarith, by linarith⟩
  · simp only [toJ, ← hlam_eq_sgn]
    have hz_eq : (lam - (q : ℂ)) / (p : ℂ) = (τ : ℂ) := by
      have hpC : (p : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hp_ne
      rw [hlam_pq]; field_simp [hpC]; ring
    have hz_pos : 0 < ((lam - (q : ℂ)) / (p : ℂ)).im := by rw [hz_eq]; exact τ.im_pos
    have hτ' : (⟨(lam - (q : ℂ)) / (p : ℂ), hz_pos⟩ : ℍ) = τ := UpperHalfPlane.ext hz_eq
    simp only [hz_pos, ↓reduceDIte]
    simpa only [hτ'] using hj_eq.symm

/-! ### Section 4: Algebraicity of `j` for a complex CM curve -/

/-- If `W` over `ℂ` has an endomorphism solving `φ² - b φ + c = 0` (`b² - 4 c < 0`), then
`W.j` is algebraic over `ℚ`. -/
private theorem isAlgebraic_j_of_cm {b c : ℤ} (hdisc : b ^ 2 - 4 * c < 0)
    (W : WeierstrassCurve ℂ) [W.IsElliptic] (φ : Hom W.toAffine W.toAffine)
    (hφ : φ ^ 2 - b • φ + c • (1 : Hom W.toAffine W.toAffine) = 0) :
    IsAlgebraic ℚ W.j := by
  classical
  by_contra htrans
  have hind_j : AlgebraicIndepOn ℚ id ({W.j} : Set ℂ) := by
    have h1 : AlgebraicIndependent ℚ (fun x : ({W.j} : Set ℂ) ↦ (x : ℂ)) :=
      (algebraicIndependent_singleton_iff (⟨W.j, rfl⟩ : ({W.j} : Set ℂ))).mpr htrans
    exact h1
  obtain ⟨B, hjB_sub, hB_tb⟩ := exists_isTranscendenceBasis_superset hind_j
  have hjB : W.j ∈ B := hjB_sub rfl
  let R₀ := Algebra.adjoin ℚ B
  let K₀ := IntermediateField.adjoin ℚ B
  have hB_ind : AlgebraicIndependent ℚ ((↑) : B → ℂ) := hB_tb.1
  have hK₀_alg : Algebra.IsAlgebraic K₀ ℂ := by
    have hR₀_alg : Algebra.IsAlgebraic R₀ ℂ := by
      have hset : Set.range ((↑) : B → ℂ) = B := Subtype.range_coe
      have h := hB_tb.isAlgebraic
      rw [hset] at h
      exact h
    constructor
    intro z
    obtain ⟨p, hp0, hpz⟩ := hR₀_alg.isAlgebraic z
    let incl : R₀ →+* K₀ :=
      (Subalgebra.inclusion
        (Algebra.adjoin_le fun x hx ↦ IntermediateField.subset_adjoin ℚ B hx)).toRingHom
    have hincl_inj : Function.Injective incl := fun a b h ↦
      Subtype.ext (congrArg (Subtype.val : K₀ → ℂ) h)
    refine ⟨p.map incl, (Polynomial.map_ne_zero_iff hincl_inj).mpr hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap K₀ ℂ).comp incl = algebraMap R₀ ℂ := by ext x; rfl
    rw [hcomp]
    exact hpz
  -- For every `n : ℕ`, construct `σ : ℂ →ₐ[ℚ] ℂ` sending `W.j ↦ W.j + n`.
  have hex_emb : ∀ n : ℕ, ∃ σ : ℂ →ₐ[ℚ] ℂ, σ W.j = W.j + (n : ℂ) := by
    intro n
    let eMv : MvPolynomial B ℚ ≃ₐ[ℚ] R₀ :=
      (AlgebraicIndependent.aevalEquiv hB_ind).trans
        (Subalgebra.equivOfEq _ _ (by simp [R₀]))
    let shift : B → MvPolynomial B ℚ := fun x ↦
      if x.val = W.j then MvPolynomial.X x + MvPolynomial.C (n : ℚ) else MvPolynomial.X x
    let unshift : B → MvPolynomial B ℚ := fun x ↦
      if x.val = W.j then MvPolynomial.X x - MvPolynomial.C (n : ℚ) else MvPolynomial.X x
    let τ_eq : MvPolynomial B ℚ ≃ₐ[ℚ] MvPolynomial B ℚ :=
      AlgEquiv.ofAlgHom (MvPolynomial.aeval shift) (MvPolynomial.aeval unshift)
        (by
          apply MvPolynomial.algHom_ext; intro x
          simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.id_apply, unshift]
          split_ifs with hx <;> simp [shift, hx])
        (by
          apply MvPolynomial.algHom_ext; intro x
          simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.id_apply, shift]
          split_ifs with hx <;> simp [unshift, hx])
    let gR : R₀ →ₐ[ℚ] ℂ :=
      (Subalgebra.val R₀).comp ((eMv.toAlgHom.comp τ_eq.toAlgHom).comp eMv.symm.toAlgHom)
    have hgR_inj : Function.Injective gR :=
      (Subtype.val_injective).comp (eMv.injective.comp (τ_eq.injective.comp eMv.symm.injective))
    let gK : K₀ →ₐ[ℚ] ℂ :=
      IsFractionRing.liftAlgHom (R := ℚ) (A := R₀) (K := K₀) (L := ℂ) hgR_inj
    obtain ⟨σ, hσ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
      (K := ℚ) (L := K₀) (E := ℂ) (M := ℂ) gK
    refine ⟨σ, ?_⟩
    have hj_memK : W.j ∈ K₀ := IntermediateField.subset_adjoin ℚ B hjB
    have hj_memR : W.j ∈ R₀ := Algebra.subset_adjoin hjB
    have h1 : σ W.j = gK ⟨W.j, hj_memK⟩ := by
      have := congrArg (fun f : K₀ →ₐ[ℚ] ℂ ↦ f ⟨W.j, hj_memK⟩) hσ
      simpa [AlgHom.domRestrict] using this
    rw [h1]
    have h2 : gK (algebraMap R₀ K₀ ⟨W.j, hj_memR⟩) = gR ⟨W.j, hj_memR⟩ := by
      rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; rfl
    have h3 : algebraMap R₀ K₀ ⟨W.j, hj_memR⟩ = ⟨W.j, hj_memK⟩ := Subtype.ext rfl
    rw [← h3, h2]
    have hsymm : eMv.symm ⟨W.j, hj_memR⟩ = MvPolynomial.X ⟨W.j, hjB⟩ := by
      apply eMv.injective
      simp [eMv, AlgebraicIndependent.aevalEquiv]
    change (eMv (τ_eq (eMv.symm ⟨W.j, hj_memR⟩)) : ℂ) = W.j + (n : ℂ)
    rw [hsymm]
    have hτX : τ_eq (MvPolynomial.X ⟨W.j, hjB⟩) =
        MvPolynomial.X ⟨W.j, hjB⟩ + MvPolynomial.C (n : ℚ) := by
      simp [τ_eq, shift]
    rw [hτX, map_add]
    have hvalX : (eMv (MvPolynomial.X ⟨W.j, hjB⟩) : ℂ) = W.j := by
      simp [eMv, AlgebraicIndependent.aevalEquiv]
    have hvalC : (eMv (MvPolynomial.C (n : ℚ)) : ℂ) = (n : ℂ) := by
      simp [eMv, AlgebraicIndependent.aevalEquiv]
    exact congrArg₂ (· + ·) hvalX hvalC
  -- This produces infinitely many CM `j`-invariants `W.j + n`, contradicting
  -- `finite_cm_jInvariants`.
  have hfin := finite_cm_jInvariants hdisc
  have hsub : Set.range (fun n : ℕ ↦ W.j + (n : ℂ)) ⊆
      {j : ℂ | ∃ (W' : WeierstrassCurve ℂ) (_ : W'.IsElliptic)
        (φ' : Hom W'.toAffine W'.toAffine),
        W'.j = j ∧ φ' ^ 2 - b • φ' + c • (1 : Hom W'.toAffine W'.toAffine) = 0} := by
    rintro _ ⟨n, rfl⟩
    obtain ⟨σ, hσ⟩ := hex_emb n
    let W' : WeierstrassCurve ℂ := W.map (σ : ℂ →+* ℂ)
    have hW' : W'.IsElliptic := by dsimp [W']; infer_instance
    let φ' : Hom W'.toAffine W'.toAffine := φ.map (σ : ℂ →+* ℂ)
    refine ⟨W', hW', φ', ?_, ?_⟩
    · rw [WeierstrassCurve.map_j]; exact hσ
    · have hmap := congrArg (Hom.mapRingHom (σ : ℂ →+* ℂ)) hφ
      simpa only [map_add, map_sub, map_pow, map_zsmul, map_one, map_zero,
        Hom.mapRingHom_apply] using hmap
  have hinf : (Set.range (fun n : ℕ ↦ W.j + (n : ℂ))).Infinite :=
    Set.infinite_range_of_injective fun m n h ↦ by
      have : (m : ℂ) = (n : ℂ) := add_left_cancel h
      exact_mod_cast this
  exact hinf (hfin.subset hsub)

/-! ### Section 5: Descent from `ℂ` to a number field `L` -/

/-- In characteristic zero, every element `j₀` of a field `K` is the `j`-invariant of an elliptic
curve over `K`. -/
private lemma exists_ellipticCurve_j_eq {K : Type*} [Field K] [CharZero K] (j₀ : K) :
    ∃ (W : WeierstrassCurve K) (_ : W.IsElliptic), W.j = j₀ := by
  by_cases h0 : j₀ = 0
  · let W : WeierstrassCurve K := ⟨0, 0, 0, 0, 1⟩
    have hΔ : W.Δ = -432 := by simp only [W, Δ, b₂, b₄, b₆, b₈]; ring
    have hW : W.IsElliptic := ⟨by rw [hΔ]; norm_num⟩
    refine ⟨W, hW, ?_⟩
    simp only [WeierstrassCurve.j_eq, W, c₄, b₂, b₄, h0]; ring
  · by_cases h1728 : j₀ = 1728
    · let W : WeierstrassCurve K := ⟨0, 0, 0, 1, 0⟩
      have hΔ : W.Δ = -64 := by simp only [W, Δ, b₂, b₄, b₆, b₈]; ring
      have hW : W.IsElliptic := ⟨by rw [hΔ]; norm_num⟩
      refine ⟨W, hW, ?_⟩
      have hc₄ : W.c₄ = -48 := by simp only [W, c₄, b₂, b₄]; ring
      rw [WeierstrassCurve.j_eq, hc₄, hΔ, h1728]; norm_num
    · let W : WeierstrassCurve K :=
        ⟨0, 0, 0, -3 * j₀ * (j₀ - 1728), -2 * j₀ * (j₀ - 1728) ^ 2⟩
      have hΔ : W.Δ = 1728 ^ 2 * j₀ ^ 2 * (j₀ - 1728) ^ 3 := by
        simp only [W, Δ, b₂, b₄, b₆, b₈]; ring
      have hc₄ : W.c₄ = 144 * j₀ * (j₀ - 1728) := by
        simp only [W, c₄, b₂, b₄]; ring
      have hΔ_ne : W.Δ ≠ 0 := by
        rw [hΔ]
        exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h0))
          (pow_ne_zero 3 (sub_ne_zero.mpr h1728))
      have hW : W.IsElliptic := ⟨hΔ_ne.isUnit⟩
      refine ⟨W, hW, ?_⟩
      rw [WeierstrassCurve.j_eq, hc₄, hΔ]
      have h1728_ne : j₀ - 1728 ≠ 0 := sub_ne_zero.mpr h1728
      field_simp [h0, h1728_ne]
      ring

/-- Over an algebraically closed field of characteristic zero, any `VariableChange` between the
base changes of two curves `V, W` descends to the smaller algebraically closed field. -/
private lemma exists_variableChange_map_eq {K E : Type*} [Field K] [Field E] [CharZero K]
    [IsAlgClosed K] (ι : K →+* E) {V W : WeierstrassCurve K} [W.IsElliptic]
    (D : VariableChange E) (hD : D • (V.map ι) = W.map ι) :
    ∃ D₀ : VariableChange K, D₀.map ι = D ∧ D₀ • V = W := by
  have h12 : (D.u : E) ^ 12 * ι W.Δ = ι V.Δ := by
    have h := congrArg WeierstrassCurve.Δ hD
    rw [variableChange_Δ, WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ] at h
    have hu : (D.u : E) ≠ 0 := D.u.ne_zero
    have hinv : ((D.u⁻¹ : Eˣ) : E) = (D.u : E)⁻¹ := Units.val_inv_eq_inv_val D.u
    rw [hinv, inv_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero 12 hu)] at h
    exact h.symm
  -- Find a 12th root of `V.Δ / W.Δ` in `K`, then identify `D.u` with a root of unity times it.
  have hroots_eq : ∃ u₀ : K, ι u₀ = (D.u : E) := by
    let p : K[X] := X ^ 12 - C (V.Δ / W.Δ)
    have hp_deg : p.natDegree = 12 := by simp [p]
    have hsplit : (p.map ι).Splits := by
      exact (IsAlgClosed.splits p).map ι
    have hroot : Polynomial.IsRoot (p.map ι) (D.u : E) := by
      simp only [Polynomial.IsRoot, p, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, map_div₀]
      rw [sub_eq_zero, eq_div_iff (map_ne_zero_iff ι ι.injective |>.mpr W.isUnit_Δ.ne_zero)]
      exact h12
    have hne : p ≠ 0 := fun h ↦ by simp [h] at hp_deg
    -- Since `p` splits into linear factors over `K`, every root of `p.map ι` in `E` is in `ι(K)`.
    have hfac := Polynomial.Splits.eq_prod_roots (IsAlgClosed.splits p)
    have hmap_fac := congrArg (Polynomial.map ι) hfac
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
      Multiset.map_map] at hmap_fac
    have hev := congrArg (Polynomial.eval (D.u : E)) hmap_fac
    rw [hroot, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at hev
    have hlc : ι p.leadingCoeff ≠ 0 :=
      (map_ne_zero_iff ι ι.injective).mpr (Polynomial.leadingCoeff_ne_zero.mpr hne)
    have hprod0 := (mul_eq_zero.mp hev.symm).resolve_left hlc
    rw [Multiset.prod_eq_zero_iff] at hprod0
    obtain ⟨q, hq_mem, hq0⟩ := Multiset.mem_map.mp hprod0
    obtain ⟨r, hr_mem, rfl⟩ := Multiset.mem_map.mp hq_mem
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq0
    exact ⟨r, hq0.symm⟩
  obtain ⟨u₀, hu₀⟩ := hroots_eq
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ D.u.ne_zero (by rw [← hu₀, h, map_zero])
  let uK : Kˣ := Units.mk0 u₀ hu₀_ne
  -- Recover `s`, `r`, `t` linearly from `a₁, a₂, a₃` using `2 ≠ 0` and `3 ≠ 0`.
  let sK : K := (u₀ * W.a₁ - V.a₁) / 2
  let rK : K := (u₀ ^ 2 * W.a₂ - V.a₂ + sK * V.a₁ + sK ^ 2) / 3
  let tK : K := (u₀ ^ 3 * W.a₃ - V.a₃ - rK * V.a₁) / 2
  have ha₁ := congrArg WeierstrassCurve.a₁ hD
  have ha₂ := congrArg WeierstrassCurve.a₂ hD
  have ha₃ := congrArg WeierstrassCurve.a₃ hD
  have h2E : (2 : E) ≠ 0 := by
    rw [← map_ofNat ι 2]; exact (map_ne_zero_iff ι ι.injective).mpr two_ne_zero
  have h3E : (3 : E) ≠ 0 := by
    rw [← map_ofNat ι 3]; exact (map_ne_zero_iff ι ι.injective).mpr three_ne_zero
  have hs_eq : ι sK = D.s := by
    simp only [variableChange_a₁, WeierstrassCurve.map_a₁, Units.val_inv_eq_inv_val] at ha₁
    have h1 : (D.u : E) * ι W.a₁ = ι V.a₁ + 2 * D.s := by
      have := congrArg ((D.u : E) * ·) ha₁
      rw [← mul_assoc, mul_inv_cancel₀ D.u.ne_zero, one_mul] at this
      exact this.symm
    simp only [sK, map_div₀, map_sub, map_mul, map_ofNat, hu₀]
    rw [div_eq_iff h2E]; linear_combination h1
  have hr_eq : ι rK = D.r := by
    simp only [variableChange_a₂, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₁,
      Units.val_inv_eq_inv_val] at ha₂
    have h1 : (D.u : E) ^ 2 * ι W.a₂ = ι V.a₂ - D.s * ι V.a₁ + 3 * D.r - D.s ^ 2 := by
      have := congrArg ((D.u : E) ^ 2 * ·) ha₂
      rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 D.u.ne_zero), one_mul] at this
      exact this.symm
    simp only [rK, map_div₀, map_add, map_sub, map_mul, map_pow, map_ofNat, hu₀, hs_eq]
    rw [div_eq_iff h3E]; linear_combination h1
  have ht_eq : ι tK = D.t := by
    simp only [variableChange_a₃, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₁,
      Units.val_inv_eq_inv_val] at ha₃
    have h1 : (D.u : E) ^ 3 * ι W.a₃ = ι V.a₃ + D.r * ι V.a₁ + 2 * D.t := by
      have := congrArg ((D.u : E) ^ 3 * ·) ha₃
      rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 D.u.ne_zero), one_mul] at this
      exact this.symm
    simp only [tK, map_div₀, map_sub, map_mul, map_pow, map_ofNat, hu₀, hr_eq]
    rw [div_eq_iff h2E]; linear_combination h1
  let D₀ : VariableChange K := ⟨uK, rK, sK, tK⟩
  have hD₀_map : D₀.map ι = D := by
    ext
    · simpa [D₀, uK] using hu₀
    · exact hr_eq
    · exact hs_eq
    · exact ht_eq
  refine ⟨D₀, hD₀_map, ?_⟩
  have hmap_eq : (D₀ • V).map ι = W.map ι := by
    rw [← WeierstrassCurve.map_variableChange, hD₀_map, hD]
  exact WeierstrassCurve.ext
    (ι.injective (by simpa using congrArg WeierstrassCurve.a₁ hmap_eq))
    (ι.injective (by simpa using congrArg WeierstrassCurve.a₂ hmap_eq))
    (ι.injective (by simpa using congrArg WeierstrassCurve.a₃ hmap_eq))
    (ι.injective (by simpa using congrArg WeierstrassCurve.a₄ hmap_eq))
    (ι.injective (by simpa using congrArg WeierstrassCurve.a₆ hmap_eq))

/-- Base change commutes with `variableChangeIsogeny`. -/
private theorem map_variableChangeIsogeny {F K : Type*} [Field F] [Field K]
    (f : F →+* K) {W₁ W₂ : WeierstrassCurve F}
    (D : VariableChange F) (hD : D • W₁ = W₂) :
    (variableChangeIsogeny D hD).map f =
      variableChangeIsogeny (D.map f) (by
        change (D.map f • W₁.map f).toAffine = (W₂.map f).toAffine
        rw [WeierstrassCurve.map_variableChange, hD]) := by
  have hinv : (D.map f)⁻¹ = D⁻¹.map f := ((VariableChange.mapHom f).map_inv D).symm
  have hu : ((D.map f)⁻¹.u : K) = f (D⁻¹.u : F) := by
    rw [hinv]; rfl
  have hr : (D.map f)⁻¹.r = f D⁻¹.r := by
    rw [hinv]; rfl
  have hs : (D.map f)⁻¹.s = f D⁻¹.s := by
    rw [hinv]; rfl
  have ht : (D.map f)⁻¹.t = f D⁻¹.t := by
    rw [hinv]; rfl
  have hmapX : FunctionField.map W₁.toAffine f (algebraMap _ W₁.toAffine.FunctionField
      (AdjoinRoot.of W₁.toAffine.polynomial Polynomial.X)) =
      algebraMap _ (W₁.map f).toAffine.FunctionField
      (AdjoinRoot.of (W₁.map f).toAffine.polynomial Polynomial.X) := by
    simpa only [genericX_def, CoordinateRing.mk, AdjoinRoot.mk_C] using
      FunctionField.map_genericX W₁.toAffine f
  have hmapY : FunctionField.map W₁.toAffine f (algebraMap _ W₁.toAffine.FunctionField
      (AdjoinRoot.root W₁.toAffine.polynomial)) =
      algebraMap _ (W₁.map f).toAffine.FunctionField
      (AdjoinRoot.root (W₁.map f).toAffine.polynomial) := by
    simpa only [genericY_def, CoordinateRing.mk, AdjoinRoot.mk_X] using
      FunctionField.map_genericY W₁.toAffine f
  apply Isogeny.ext
  apply CoordinateRing.algHom_ext
  · rw [Isogeny.map_pullback, CoordinatePullback.map_of_X, variableChangeIsogeny_pullback,
      variableChangePullback_apply, variableChangeIsogeny_pullback, variableChangePullback_apply,
      CoordinateRing.variableChangeEquiv_symm_of_X, CoordinateRing.variableChangeEquiv_symm_of_X]
    simp only [map_add, map_mul, map_pow, ← IsScalarTower.algebraMap_apply,
      FunctionField.map_algebraMap, hmapX, hu, hr]
  · rw [Isogeny.map_pullback, CoordinatePullback.map_root, variableChangeIsogeny_pullback,
      variableChangePullback_apply, variableChangeIsogeny_pullback, variableChangePullback_apply,
      CoordinateRing.variableChangeEquiv_symm_root, CoordinateRing.variableChangeEquiv_symm_root]
    simp only [map_add, map_mul, map_pow, ← IsScalarTower.algebraMap_apply,
      FunctionField.map_algebraMap, hmapX, hmapY, hu, hs, ht]

/-- Galois descent of a Vélu-plus-variable-change endomorphism from an algebraic closure to a
subfield containing the variable change and kernel coordinates. -/
private theorem descend_velu_galois {L Lbar : Type*} [Field L] [Field Lbar] [Algebra L Lbar]
    [IsGalois L Lbar] [DecidableEq Lbar] {b c : ℤ}
    (W_L : WeierstrassCurve L) [W_L.IsElliptic]
    (W_bar : WeierstrassCurve Lbar) [W_bar.IsElliptic] (hW : W_L⁄Lbar = W_bar)
    (Φ' : AddSubgroup (W_bar⁄Lbar).toAffine.Point) [Finite Φ']
    (D' : VariableChange Lbar) (hD' : D' • veluCurve W_bar.toAffine Φ' = W_bar)
    (hσD : ∀ σ : Lbar ≃ₐ[L] Lbar,
      σ (D'.u : Lbar) = (D'.u : Lbar) ∧ σ D'.r = D'.r ∧ σ D'.s = D'.s ∧ σ D'.t = D'.t)
    (hσΦ : ∀ (σ : Lbar ≃ₐ[L] Lbar) (Q : (W_bar⁄Lbar).toAffine.Point), Q ∈ Φ' →
      σ (Point.xCoord Q) = Point.xCoord Q ∧ σ (Point.yCoord Q) = Point.yCoord Q)
    (hquad : (Hom.ofIsogeny
        ((variableChangeIsogeny D' hD').comp (veluIsogeny W_bar.toAffine Φ'))) ^ 2 -
      b • Hom.ofIsogeny
        ((variableChangeIsogeny D' hD').comp (veluIsogeny W_bar.toAffine Φ')) +
      c • (1 : Hom _ _) = 0) :
    ∃ φ_L : Hom W_L.toAffine W_L.toAffine, φ_L ^ 2 - b • φ_L + c • 1 = 0 := by
  subst hW
  let V' : WeierstrassCurve Lbar := veluCurve (W_L⁄Lbar).toAffine Φ'
  let ψ_b : Isogeny (W_L⁄Lbar).toAffine (W_L⁄Lbar).toAffine :=
    (variableChangeIsogeny D' hD').comp (veluIsogeny (W_L⁄Lbar).toAffine Φ')
  have hfix : ∀ (σ : Lbar ≃ₐ[L] Lbar) z,
      W_L.functionFieldGaloisAction σ (ψ_b.fieldPullback z) =
        ψ_b.fieldPullback (W_L.functionFieldGaloisAction σ z) := by
    intro σ
    obtain ⟨hσ_u, hσ_r, hσ_s, hσ_t⟩ := hσD σ
    have hD'_map : D'.map (σ : Lbar →+* Lbar) = D' :=
      VariableChange.ext (Units.ext hσ_u) hσ_r hσ_s hσ_t
    have hD'inv_map : D'⁻¹.map (σ : Lbar →+* Lbar) = D'⁻¹ := by
      have h1 : (D'.map (σ : Lbar →+* Lbar))⁻¹ = D'⁻¹.map (σ : Lbar →+* Lbar) :=
        ((VariableChange.mapHom (σ : Lbar →+* Lbar)).map_inv D').symm
      rw [← h1, hD'_map]
    have hσ_ui : σ (D'⁻¹.u : Lbar) = (D'⁻¹.u : Lbar) :=
      congrArg (fun C : VariableChange Lbar ↦ (C.u : Lbar)) hD'inv_map
    have hσ_ri : σ D'⁻¹.r = D'⁻¹.r := congrArg VariableChange.r hD'inv_map
    have hσ_si : σ D'⁻¹.s = D'⁻¹.s := congrArg VariableChange.s hD'inv_map
    have hσ_ti : σ D'⁻¹.t = D'⁻¹.t := congrArg VariableChange.t hD'inv_map
    have hΦ_fix : ∀ P : (W_L⁄Lbar).toAffine.Point,
        Point.equivBaseChangeSelf _ P ∈ Φ' →
        Point.equivBaseChangeSelf _
          (Multiplicative.toAdd (W_L.pointGaloisAction σ) P) ∈ Φ' := by
      intro P hP
      have hfixP : Multiplicative.toAdd (W_L.pointGaloisAction σ) P = P := by
        rw [WeierstrassCurve.pointGaloisAction_apply, Point.map_eq_self_iff]
        simpa using hσΦ σ (Point.equivBaseChangeSelf _ P) hP
      rwa [hfixP]
    have hveluX_fix := WeierstrassCurve.functionFieldGaloisAction_veluX W_L Φ' hΦ_fix
    have hveluY_fix := WeierstrassCurve.functionFieldGaloisAction_veluY W_L Φ' hΦ_fix
    have hX_fix : W_L.functionFieldGaloisAction σ
        (ψ_b.fieldPullback (genericX (W_L⁄Lbar).toAffine)) =
        ψ_b.fieldPullback
          (W_L.functionFieldGaloisAction σ (genericX (W_L⁄Lbar).toAffine)) := by
      rw [WeierstrassCurve.functionFieldGaloisAction_genericX]
      dsimp only [ψ_b]
      rw [Isogeny.comp_fieldPullback, AlgHom.comp_apply]
      have hvcX : (variableChangeIsogeny D' hD').fieldPullback
          (genericX (W_L⁄Lbar).toAffine) =
          algebraMap Lbar V'.toAffine.FunctionField (D'⁻¹.u : Lbar) ^ 2 *
            genericX V'.toAffine + algebraMap Lbar V'.toAffine.FunctionField D'⁻¹.r := by
        rw [genericX_def, Isogeny.fieldPullback_algebraMap, variableChangeIsogeny_pullback,
          variableChangePullback_apply, CoordinateRing.mk, AdjoinRoot.mk_C,
          CoordinateRing.variableChangeEquiv_symm_of_X, map_add, map_mul, map_pow,
          ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
          ← AdjoinRoot.mk_C, ← CoordinateRing.mk, ← genericX_def]
      rw [hvcX]
      dsimp only [V']
      simp only [map_add, map_mul, map_pow, AlgHom.commutes,
        fieldPullback_veluIsogeny_genericX, WeierstrassCurve.functionFieldGaloisAction_algebraMap,
        hσ_ui, hσ_ri, hveluX_fix]
    have hY_fix : W_L.functionFieldGaloisAction σ
        (ψ_b.fieldPullback (genericY (W_L⁄Lbar).toAffine)) =
        ψ_b.fieldPullback
          (W_L.functionFieldGaloisAction σ (genericY (W_L⁄Lbar).toAffine)) := by
      rw [WeierstrassCurve.functionFieldGaloisAction_genericY]
      dsimp only [ψ_b]
      rw [Isogeny.comp_fieldPullback, AlgHom.comp_apply]
      have hvcY : (variableChangeIsogeny D' hD').fieldPullback
          (genericY (W_L⁄Lbar).toAffine) =
          algebraMap Lbar V'.toAffine.FunctionField (D'⁻¹.u : Lbar) ^ 3 *
            genericY V'.toAffine +
          algebraMap Lbar V'.toAffine.FunctionField (D'⁻¹.u : Lbar) ^ 2 *
            algebraMap Lbar V'.toAffine.FunctionField D'⁻¹.s * genericX V'.toAffine +
          algebraMap Lbar V'.toAffine.FunctionField D'⁻¹.t := by
        rw [genericY_def, Isogeny.fieldPullback_algebraMap, variableChangeIsogeny_pullback,
          variableChangePullback_apply, CoordinateRing.mk, AdjoinRoot.mk_X,
          CoordinateRing.variableChangeEquiv_symm_root,
          map_add, map_add, map_mul, map_mul, map_mul, map_pow, map_pow,
          ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
          ← IsScalarTower.algebraMap_apply, ← AdjoinRoot.mk_C, ← AdjoinRoot.mk_X,
          ← CoordinateRing.mk, ← genericX_def, ← genericY_def]
      rw [hvcY]
      dsimp only [V']
      simp only [map_add, map_mul, map_pow, AlgHom.commutes,
        fieldPullback_veluIsogeny_genericX, fieldPullback_veluIsogeny_genericY,
        WeierstrassCurve.functionFieldGaloisAction_algebraMap,
        hσ_ui, hσ_si, hσ_ti, hveluX_fix, hveluY_fix]
    intro z
    have hring : ∀ r : (W_L⁄Lbar).toAffine.CoordinateRing,
        W_L.functionFieldGaloisAction σ (ψ_b.fieldPullback (algebraMap _ _ r)) =
          ψ_b.fieldPullback (W_L.functionFieldGaloisAction σ (algebraMap _ _ r)) := by
      have h1 : ((W_L.functionFieldGaloisAction σ).toRingHom.comp
            ψ_b.fieldPullback.toRingHom).comp
            (algebraMap (W_L⁄Lbar).toAffine.CoordinateRing
              (W_L⁄Lbar).toAffine.FunctionField) =
          (ψ_b.fieldPullback.toRingHom.comp
            (W_L.functionFieldGaloisAction σ).toRingHom).comp
            (algebraMap (W_L⁄Lbar).toAffine.CoordinateRing
              (W_L⁄Lbar).toAffine.FunctionField) := by
        refine CoordinateRing.ringHom_ext (W_L⁄Lbar).toAffine (fun a ↦ ?_) ?_ ?_
        · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
            AlgHom.toRingHom_eq_coe, ← IsScalarTower.algebraMap_apply,
            AlgHom.commutes, WeierstrassCurve.functionFieldGaloisAction_algebraMap]
        · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
            AlgHom.toRingHom_eq_coe]
          rw [← AdjoinRoot.mk_C, ← CoordinateRing.mk, ← genericX_def]
          exact hX_fix
        · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
            AlgHom.toRingHom_eq_coe]
          rw [← AdjoinRoot.mk_X, ← CoordinateRing.mk, ← genericY_def]
          exact hY_fix
      exact fun r ↦ congrArg (fun f : _ →+* _ ↦ f r) h1
    obtain ⟨num, den, -, rfl⟩ :=
      IsFractionRing.div_surjective (A := (W_L⁄Lbar).toAffine.CoordinateRing) z
    rw [map_div₀, map_div₀, map_div₀, map_div₀, hring num, hring den]
  obtain ⟨ψ_L, hψ_L, -⟩ :=
    (Isogeny.existsUnique_map_eq_iff_galoisEquivariant W_L W_L ψ_b).mpr hfix
  refine ⟨Hom.ofIsogeny ψ_L, ?_⟩
  apply Hom.map_injective (algebraMap L Lbar)
  dsimp only
  have hLHS : ((Hom.ofIsogeny ψ_L) ^ 2 - b • (Hom.ofIsogeny ψ_L) +
      c • (1 : Hom _ _)).map (algebraMap L Lbar) =
      ((Hom.ofIsogeny ψ_L).map (algebraMap L Lbar)) ^ 2 -
        b • ((Hom.ofIsogeny ψ_L).map (algebraMap L Lbar)) + c • 1 := by
    simp only [← Hom.mapRingHom_apply, map_add, map_sub, map_pow, map_zsmul, map_one]
  rw [hLHS, Hom.zero_map, Hom.ofIsogeny_map, hψ_L]
  exact hquad

/-- Descent of a complex quadratic endomorphism of `W₀⁄ℂ` down to `AlgebraicClosure L₀` as a
Vélu isogeny followed by a variable change. -/
private theorem descend_cm_to_algClosure {L₀ : Type} [Field L₀] [CharZero L₀]
    [Algebra L₀ ℂ] [DecidableEq (AlgebraicClosure L₀)] {b c : ℤ} (hdisc : b ^ 2 - 4 * c < 0)
    (W₀ : WeierstrassCurve L₀) [W₀.IsElliptic]
    (φ₁ : Hom (W₀⁄ℂ).toAffine (W₀⁄ℂ).toAffine)
    (hφ₁_eq : φ₁ ^ 2 - b • φ₁ + c • (1 : Hom _ _) = 0) :
    ∃ (Φ : AddSubgroup
        ((W₀⁄(AlgebraicClosure L₀))⁄(AlgebraicClosure L₀)).toAffine.Point)
      (_ : Finite Φ) (D₀ : VariableChange (AlgebraicClosure L₀))
      (hD₀ : D₀ • veluCurve (W₀⁄(AlgebraicClosure L₀)).toAffine Φ =
        W₀⁄(AlgebraicClosure L₀)),
      (Hom.ofIsogeny ((variableChangeIsogeny D₀ hD₀).comp
        (veluIsogeny (W₀⁄(AlgebraicClosure L₀)).toAffine Φ))) ^ 2 -
      b • Hom.ofIsogeny ((variableChangeIsogeny D₀ hD₀).comp
        (veluIsogeny (W₀⁄(AlgebraicClosure L₀)).toAffine Φ)) +
      c • (1 : Hom _ _) = 0 := by
  classical
  let Lbar := AlgebraicClosure L₀
  let ι : Lbar →ₐ[L₀] ℂ := IsAlgClosed.lift
  let W₀C := W₀⁄ℂ
  have hc_pos : 0 < c := by nlinarith [sq_nonneg b]
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hφ₁_ne : φ₁ ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, smul_zero, sub_zero, zero_add, zsmul_one] at hφ₁_eq
    exact hc_ne (Int.cast_eq_zero.mp hφ₁_eq)
  obtain ⟨ψ₁, hψ₁⟩ := (φ₁.eq_zero_or_exists_ofIsogeny).resolve_left hφ₁_ne
  -- Pull `ψ₁.ker ⊆ W₀C[c]` back to a finite subgroup `Φ` over `Lbar`.
  have hW₀C_eq : (W₀⁄Lbar).map (ι : Lbar →+* ℂ) = W₀C := W₀.map_baseChange ι
  -- Identify `(W₀⁄Lbar)⁄ℂ` with `W₀C` via `ι`.
  let e_map : ((W₀⁄Lbar).toAffine.Point) →+ (W₀C.toAffine.Point) :=
    Point.map (W' := W₀.toAffine) ι
  have he_map_inj : Function.Injective e_map :=
    Point.map_injective (W' := W₀.toAffine) ι
  have he_map_tor_surj : ∀ P : W₀C.toAffine.Point, c • P = 0 →
      ∃ Q : (W₀⁄Lbar).toAffine.Point, e_map Q = P := by
    have hc_Lbar : (c : Lbar) ≠ 0 := Int.cast_ne_zero.mpr hc_ne
    have hc_C : (c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc_ne
    let S₁ : Set (W₀⁄Lbar).toAffine.Point := {Q | c • Q = 0}
    let S₂ : Set W₀C.toAffine.Point := {P | c • P = 0}
    have hcard₁ : Nat.card S₁ = c.natAbs ^ 2 :=
      (W₀⁄Lbar).toAffine.natCard_setOf_zsmul_eq_zero hc_Lbar
    have hcard₂ : Nat.card S₂ = c.natAbs ^ 2 := W₀C.toAffine.natCard_setOf_zsmul_eq_zero hc_C
    have hfin₁ : S₁.Finite := Nat.finite_of_card_ne_zero
      (hcard₁ ▸ pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hc_ne))
    have hfin₂ : S₂.Finite := Nat.finite_of_card_ne_zero
      (hcard₂ ▸ pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hc_ne))
    let ftor : S₁ → S₂ := fun Q ↦ ⟨e_map Q.val, by
      change c • e_map Q.val = 0
      rw [← map_zsmul]
      have hQ : c • Q.val = 0 := Q.property
      rw [hQ, map_zero]⟩
    have hftor_inj : Function.Injective ftor := fun a b h ↦
      Subtype.ext (he_map_inj (congrArg Subtype.val h))
    have hftor_bij : Function.Bijective ftor := by
      have : Finite S₁ := hfin₁.to_subtype
      have : Finite S₂ := hfin₂.to_subtype
      let _ : Fintype S₁ := Fintype.ofFinite S₁
      let _ : Fintype S₂ := Fintype.ofFinite S₂
      refine (Fintype.bijective_iff_injective_and_card ftor).mpr ⟨hftor_inj, ?_⟩
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard₁, hcard₂]
    intro P hP
    obtain ⟨⟨Q, _⟩, hQ⟩ := hftor_bij.2 ⟨P, hP⟩
    exact ⟨Q, congrArg Subtype.val hQ⟩
  -- Every kernel point of `ψ₁` is `c`-torsion because `φ₁ * (b • 1 - φ₁) = c • 1`.
  have hker_tor : ∀ Q ∈ ψ₁.ker,
      c • ((Point.equivBaseChangeSelf W₀C.toAffine).symm Q) = 0 := by
    intro Q hQ
    let P := (Point.equivBaseChangeSelf W₀C.toAffine).symm Q
    have hψP : φ₁.pointMap P = 0 := by
      rw [hψ₁, Hom.pointMap_ofIsogeny_eq_toPointHom,
        ← Isogeny.mem_ker_iff_toPointHom_eq_zero]
      simpa [P, W₀C] using hQ
    have h1 := congrArg (fun f : Hom W₀C.toAffine W₀C.toAffine ↦ f.pointMap P) hφ₁_eq
    rw [Hom.add_pointMap, Hom.sub_pointMap, Hom.pow_pointMap, Hom.zsmul_pointMap,
      Hom.zsmul_pointMap, Hom.one_def, Hom.id_pointMap, Hom.zero_pointMap] at h1
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hψP,
      Hom.pointMap_zero, smul_zero, sub_self, zero_add] at h1
    exact h1
  let e_bc : ((W₀⁄Lbar)⁄Lbar).toAffine.Point →+ (W₀C⁄ℂ).toAffine.Point :=
    (Point.equivBaseChangeSelf W₀C.toAffine).toAddMonoidHom.comp
      (e_map.comp (Point.equivBaseChangeSelf (W₀⁄Lbar).toAffine).symm.toAddMonoidHom)
  have he_bc_inj : Function.Injective e_bc :=
    (Point.equivBaseChangeSelf _).injective.comp
      (he_map_inj.comp (Point.equivBaseChangeSelf _).symm.injective)
  let Φ : AddSubgroup ((W₀⁄Lbar)⁄Lbar).toAffine.Point := ψ₁.ker.comap e_bc
  have hΦ_fin : Finite Φ := by
    have : Finite ψ₁.ker := Isogeny.finite_ker ψ₁
    exact Finite.of_injective (fun x : Φ ↦ (⟨e_bc x.val, x.property⟩ : ψ₁.ker)) fun a b h ↦
      Subtype.ext (he_bc_inj (congrArg Subtype.val h))
  have hΦ_card : Nat.card Φ = Nat.card ψ₁.ker := by
    let g : Φ → ψ₁.ker := fun x ↦ ⟨e_bc x.val, x.property⟩
    have hg_bij : Function.Bijective g := by
      refine ⟨fun a b h ↦ Subtype.ext (he_bc_inj (congrArg Subtype.val h)), fun y ↦ ?_⟩
      obtain ⟨Q, hQ⟩ := he_map_tor_surj _ (hker_tor y.val y.property)
      refine ⟨⟨Point.equivBaseChangeSelf _ Q, ?_⟩, Subtype.ext ?_⟩
      · change e_bc (Point.equivBaseChangeSelf _ Q) ∈ ψ₁.ker
        simp only [e_bc, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
          AddEquiv.symm_apply_apply, hQ, AddEquiv.apply_symm_apply]
        exact y.property
      · simp only [g, e_bc, AddMonoidHom.coe_comp, Function.comp_apply,
          AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply, hQ, AddEquiv.apply_symm_apply]
    exact Nat.card_congr (Equiv.ofBijective g hg_bij)
  -- Form the Vélu isogeny `ψ₀ : W₀⁄Lbar → V` over `Lbar` and match its base change to
  -- `ψ₁`.
  let ψ₀ : Isogeny (W₀⁄Lbar).toAffine (veluCurve (W₀⁄Lbar).toAffine Φ).toAffine :=
    veluIsogeny (W₀⁄Lbar).toAffine Φ
  let V : WeierstrassCurve Lbar := veluCurve (W₀⁄Lbar).toAffine Φ
  let ψ₀C_raw :
      Isogeny ((W₀⁄Lbar).map (ι : Lbar →+* ℂ)).toAffine
        (V.map (ι : Lbar →+* ℂ)).toAffine :=
    ψ₀.map (ι : Lbar →+* ℂ)
  let castW : Isogeny W₀C.toAffine ((W₀⁄Lbar).map (ι : Lbar →+* ℂ)).toAffine :=
    variableChangeIsogeny 1 (by rw [one_smul, hW₀C_eq])
  let castW_inv : Isogeny ((W₀⁄Lbar).map (ι : Lbar →+* ℂ)).toAffine W₀C.toAffine :=
    variableChangeIsogeny 1 (by rw [one_smul, hW₀C_eq])
  let ψ₀C : Isogeny W₀C.toAffine (V.map (ι : Lbar →+* ℂ)).toAffine :=
    ψ₀C_raw.comp castW
  have hψ₀C_deg : ψ₀C.degree = ψ₁.degree := by
    rw [Isogeny.degree_comp, Isogeny.degree_variableChangeIsogeny, mul_one,
      Isogeny.degree_map, degree_veluIsogeny, hΦ_card, Isogeny.card_ker_eq_degree]
  have hψ₀C_ker : ψ₀C.ker = ψ₁.ker := by
    have hle : ψ₁.ker ≤ ψ₀C.ker := by
      intro Q hQ
      obtain ⟨P, hP⟩ := he_map_tor_surj _ (hker_tor Q hQ)
      have hP_mem : Point.equivBaseChangeSelf _ P ∈ Φ := by
        change e_bc (Point.equivBaseChangeSelf _ P) ∈ ψ₁.ker
        simp only [e_bc, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
          AddEquiv.symm_apply_apply, hP, AddEquiv.apply_symm_apply]
        exact hQ
      have hψ₀P : (Hom.ofIsogeny ψ₀).pointMap P = 0 := by
        rw [Hom.pointMap_ofIsogeny_eq_toPointHom, ← Isogeny.mem_ker_iff_toPointHom_eq_zero,
          ker_veluIsogeny]
        exact hP_mem
      have hmap_pt :
          (Hom.ofIsogeny ψ₀C_raw).pointMap
            (P.mapAlong (ι : Lbar →+* ℂ) (ι : Lbar →+* ℂ).injective) = 0 := by
        rw [show Hom.ofIsogeny ψ₀C_raw = (Hom.ofIsogeny ψ₀).map (ι : Lbar →+* ℂ) from
          (Hom.ofIsogeny_map _ _).symm, Hom.pointMap_map, hψ₀P, Point.mapAlong_zero]
      have hcast_pt : (Hom.ofIsogeny castW).pointMap ((Point.equivBaseChangeSelf _).symm Q) =
          P.mapAlong (ι : Lbar →+* ℂ) (ι : Lbar →+* ℂ).injective := by
        have haux : ∀ (U₁ U₂ : WeierstrassCurve ℂ) [U₁.IsElliptic] [U₂.IsElliptic]
            (h : U₁ = U₂) (R : U₁.toAffine.Point),
            (Hom.ofIsogeny (variableChangeIsogeny (1 : VariableChange ℂ)
              (by rw [one_smul, h]))).pointMap R =
              cast (congrArg (fun U : WeierstrassCurve ℂ ↦ U.toAffine.Point) h) R := by
          rintro U₁ _ _ _ rfl R
          simp [variableChangeIsogeny_one, ← Hom.id_def, Hom.id_pointMap]
        have h1 := haux W₀C ((W₀⁄Lbar).map (ι : Lbar →+* ℂ)) hW₀C_eq.symm
          ((Point.equivBaseChangeSelf _).symm Q)
        rw [h1, ← hP]
        change cast (congrArg (fun U : WeierstrassCurve ℂ ↦ U.toAffine.Point) hW₀C_eq.symm)
            (Point.map (W' := W₀.toAffine) ι P) = _
        rw [Point.map_eq_cast_mapAlong (W := W₀) ι P, cast_cast, cast_eq]
      have hQ_eq : Q = Point.equivBaseChangeSelf _ ((Point.equivBaseChangeSelf _).symm Q) :=
        (AddEquiv.apply_symm_apply _ Q).symm
      rw [hQ_eq, Isogeny.mem_ker_iff_toPointHom_eq_zero, ← Hom.pointMap_ofIsogeny_eq_toPointHom,
        ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap, hcast_pt, hmap_pt]
    have hcard_eq : Nat.card ψ₁.ker = Nat.card ψ₀C.ker := by
      rw [Isogeny.card_ker_eq_degree ψ₁, Isogeny.card_ker_eq_degree ψ₀C, hψ₀C_deg]
    exact (AddSubgroup.eq_of_le_of_card_ge hle (by rw [hcard_eq])).symm
  obtain ⟨D_C, ⟨hD_C, hcomp_C⟩, -⟩ :=
    Isogeny.existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq
      (Isogeny.card_ker_eq_degree ψ₀C) (Isogeny.card_ker_eq_degree ψ₁) hψ₀C_ker
  -- Descend `D_C` from `ℂ` to `Lbar`!
  have hD_C' : D_C • V.map (ι : Lbar →+* ℂ) = (W₀⁄Lbar).map (ι : Lbar →+* ℂ) := by
    rw [hD_C, hW₀C_eq]
  obtain ⟨D₀, hD₀_map, hD₀⟩ :=
    exists_variableChange_map_eq (ι : Lbar →+* ℂ) D_C hD_C'
  let ψ_bar : Isogeny (W₀⁄Lbar).toAffine (W₀⁄Lbar).toAffine :=
    (variableChangeIsogeny D₀ hD₀).comp ψ₀
  have hψ_bar_eq : (Hom.ofIsogeny ψ_bar) ^ 2 - b • (Hom.ofIsogeny ψ_bar) +
      c • (1 : Hom _ _) = 0 := by
    have hcast_lr : (Hom.ofIsogeny castW).comp (Hom.ofIsogeny castW_inv) = 1 := by
      rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_comp]
      have h1 : (1 : VariableChange ℂ) * 1 = 1 := one_mul 1
      simp [h1, variableChangeIsogeny_one, Hom.one_def, Hom.id_def]
    have hcast_rl : (Hom.ofIsogeny castW_inv).comp (Hom.ofIsogeny castW) = 1 := by
      rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_comp]
      have h1 : (1 : VariableChange ℂ) * 1 = 1 := one_mul 1
      simp [h1, variableChangeIsogeny_one, Hom.one_def, Hom.id_def]
    have hvc : (variableChangeIsogeny D₀ hD₀).map (ι : Lbar →+* ℂ) =
        castW.comp (variableChangeIsogeny D_C hD_C) := by
      rw [map_variableChangeIsogeny (ι : Lbar →+* ℂ) D₀ hD₀, variableChangeIsogeny_comp]
      exact (variableChangeIsogeny_inj ..).mpr (by rw [hD₀_map, one_mul])
    have hψ_map : (ψ_bar.map (ι : Lbar →+* ℂ)).comp castW = castW.comp ψ₁ := by
      rw [← hcomp_C]
      change (((variableChangeIsogeny D₀ hD₀).comp ψ₀).map
        (ι : Lbar →+* ℂ)).comp castW = _
      rw [Isogeny.comp_map, Isogeny.comp_assoc, hvc, Isogeny.comp_assoc]
    have hmap_eq : (Hom.ofIsogeny ψ_bar).map (ι : Lbar →+* ℂ) =
        (Hom.ofIsogeny castW).comp (φ₁.comp (Hom.ofIsogeny castW_inv)) := by
      calc (Hom.ofIsogeny ψ_bar).map (ι : Lbar →+* ℂ)
          = (Hom.ofIsogeny (ψ_bar.map (ι : Lbar →+* ℂ))).comp
              ((Hom.ofIsogeny castW).comp (Hom.ofIsogeny castW_inv)) := by
            rw [hcast_lr, Hom.one_def, Hom.comp_id, Hom.ofIsogeny_map]
        _ = (Hom.ofIsogeny ((ψ_bar.map (ι : Lbar →+* ℂ)).comp castW)).comp
              (Hom.ofIsogeny castW_inv) := by
            rw [← Hom.comp_assoc, Hom.ofIsogeny_comp_ofIsogeny]
        _ = (Hom.ofIsogeny castW).comp
              ((Hom.ofIsogeny ψ₁).comp (Hom.ofIsogeny castW_inv)) := by
            rw [hψ_map, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_assoc]
        _ = _ := by rw [← hψ₁]
    apply Hom.map_injective (ι : Lbar →+* ℂ)
    dsimp only
    have hLHS : ((Hom.ofIsogeny ψ_bar) ^ 2 - b • (Hom.ofIsogeny ψ_bar) +
        c • (1 : Hom _ _)).map (ι : Lbar →+* ℂ) =
        ((Hom.ofIsogeny ψ_bar).map (ι : Lbar →+* ℂ)) ^ 2 -
          b • ((Hom.ofIsogeny ψ_bar).map (ι : Lbar →+* ℂ)) + c • 1 := by
      simp only [← Hom.mapRingHom_apply, map_add, map_sub, map_pow, map_zsmul, map_one]
    rw [hLHS, Hom.zero_map, hmap_eq]
    have hsq2 : ((Hom.ofIsogeny castW).comp (φ₁.comp (Hom.ofIsogeny castW_inv))) ^ 2 =
        (Hom.ofIsogeny castW).comp ((φ₁ ^ 2).comp (Hom.ofIsogeny castW_inv)) := by
      simp only [sq, Hom.mul_def, Hom.comp_assoc]
      rw [← Hom.comp_assoc (Hom.ofIsogeny castW_inv) (Hom.ofIsogeny castW), hcast_rl,
        Hom.one_def, Hom.id_comp]
    calc ((Hom.ofIsogeny castW).comp (φ₁.comp (Hom.ofIsogeny castW_inv))) ^ 2 -
            b • ((Hom.ofIsogeny castW).comp (φ₁.comp (Hom.ofIsogeny castW_inv))) + c • 1
        = (Hom.ofIsogeny castW).comp
            ((φ₁ ^ 2 - b • φ₁ + c • 1).comp (Hom.ofIsogeny castW_inv)) := by
          rw [Hom.add_comp, Hom.sub_comp, Hom.zsmul_comp, Hom.zsmul_comp, Hom.comp_add,
            Hom.comp_sub, Hom.comp_zsmul, Hom.comp_zsmul, hsq2]
          congr 2
          rw [← hcast_lr]
          congr 1
          rw [Hom.one_def, Hom.id_comp]
      _ = 0 := by rw [hφ₁_eq, Hom.zero_comp, Hom.comp_zero]
  exact ⟨Φ, inferInstance, D₀, hD₀, hψ_bar_eq⟩

/-- **Existence of CM elliptic curves over number fields**: for every imaginary quadratic equation
`X² - b X + c = 0` (`b² - 4 c < 0`), there exists a number field `L`, an elliptic curve `W` over
`L`, and an endomorphism `φ ∈ End_L(W)` satisfying `φ² - b φ + c = 0`. -/
public theorem exists_numberField_ellipticCurve_with_quadratic_endomorphism
    {b c : ℤ} (hdisc : b ^ 2 - 4 * c < 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L)
      (W : WeierstrassCurve L) (_ : W.IsElliptic)
      (φ : Hom W.toAffine W.toAffine),
      φ ^ 2 - b • φ + c • (1 : Hom W.toAffine W.toAffine) = 0 := by
  classical
  obtain ⟨W_C, hW_C, φ_C, hφ_C⟩ := ComplexTorus.exists_complex_cm_curve hdisc
  have hj_alg : IsAlgebraic ℚ W_C.j := isAlgebraic_j_of_cm hdisc W_C φ_C hφ_C
  -- Build the base number field `L₀ = ℚ(j(W_C))` and an elliptic curve `W₀ / L₀` with
  -- `W₀.j = j`.
  let L₀ := IntermediateField.adjoin ℚ ({W_C.j} : Set ℂ)
  have hL₀_fd : FiniteDimensional ℚ L₀ :=
    IntermediateField.adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp hj_alg)
  let j₀ : L₀ := ⟨W_C.j, IntermediateField.mem_adjoin_simple_self ℚ W_C.j⟩
  obtain ⟨W₀, hW₀, hW₀_j⟩ := exists_ellipticCurve_j_eq j₀
  have hW₀C_j : (W₀⁄ℂ).j = W_C.j := by
    change (W₀.map (algebraMap L₀ ℂ)).j = W_C.j
    rw [WeierstrassCurve.map_j, hW₀_j]; rfl
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq
    (E := W₀⁄ℂ) (E' := W_C) hW₀C_j
  -- Transport `φ_C` from `W_C` to `W₀⁄ℂ`.
  let W₀C := W₀⁄ℂ
  let eC : Isogeny W₀C.toAffine W_C.toAffine := variableChangeIsogeny C hC
  let eC_inv : Isogeny W_C.toAffine W₀C.toAffine :=
    variableChangeIsogeny C⁻¹ (by rw [← hC, inv_smul_smul])
  let φ₁ : Hom W₀C.toAffine W₀C.toAffine :=
    (Hom.ofIsogeny eC_inv).comp (φ_C.comp (Hom.ofIsogeny eC))
  have heC_left : (Hom.ofIsogeny eC_inv).comp (Hom.ofIsogeny eC) = 1 := by
    rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_inv_comp, Hom.one_def, Hom.id_def]
  have heC_right : (Hom.ofIsogeny eC).comp (Hom.ofIsogeny eC_inv) = 1 := by
    rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_comp]
    have hmul : C * C⁻¹ = 1 := mul_inv_cancel C
    simp [hmul, variableChangeIsogeny_one, Hom.one_def, Hom.id_def]
  have hφ₁_eq : φ₁ ^ 2 - b • φ₁ + c • (1 : Hom _ _) = 0 := by
    have hsq : φ₁ ^ 2 = (Hom.ofIsogeny eC_inv).comp ((φ_C ^ 2).comp (Hom.ofIsogeny eC)) := by
      simp only [sq, φ₁, Hom.mul_def, Hom.comp_assoc]
      rw [← Hom.comp_assoc (Hom.ofIsogeny eC) (Hom.ofIsogeny eC_inv), heC_right, Hom.one_def,
        Hom.id_comp]
    calc φ₁ ^ 2 - b • φ₁ + c • 1
        = (Hom.ofIsogeny eC_inv).comp
            ((φ_C ^ 2 - b • φ_C + c • 1).comp (Hom.ofIsogeny eC)) := by
          rw [Hom.add_comp, Hom.sub_comp, Hom.zsmul_comp, Hom.zsmul_comp, Hom.comp_add,
            Hom.comp_sub, Hom.comp_zsmul, Hom.comp_zsmul, hsq]
          congr 2
          rw [← heC_left]
          congr 1
          rw [Hom.one_def, Hom.id_comp]
      _ = 0 := by rw [hφ_C, Hom.zero_comp, Hom.comp_zero]
  -- Descend from `ℂ` to `AlgebraicClosure L₀`.
  obtain ⟨Φ, hΦ_fin, D₀, hD₀, hψ_bar_eq⟩ :=
    descend_cm_to_algClosure hdisc W₀ φ₁ hφ₁_eq
  -- Descend from `AlgebraicClosure L₀` to `L / L₀` generated by `Φ` and `D₀`.
  let Lbar := AlgebraicClosure L₀
  let coords : Set Lbar :=
    {(D₀.u : Lbar), D₀.r, D₀.s, D₀.t} ∪
      (Set.range fun Q : Φ ↦ Point.xCoord Q.val) ∪
      (Set.range fun Q : Φ ↦ Point.yCoord Q.val)
  have hcoords_fin : coords.Finite :=
    (((Set.finite_singleton _).insert _ |>.insert _ |>.insert _).union
      (Set.finite_range _)).union (Set.finite_range _)
  let L := IntermediateField.adjoin L₀ coords
  have : Finite coords := hcoords_fin.to_subtype
  have hL_fd_L₀ : FiniteDimensional L₀ L :=
    IntermediateField.finiteDimensional_adjoin (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
  have hL_fd_Q : FiniteDimensional ℚ L := FiniteDimensional.trans ℚ L₀ L
  have hL_nf : NumberField L := { to_finiteDimensional := hL_fd_Q }
  let W_L : WeierstrassCurve L := W₀⁄L
  have hW_L_ell : W_L.IsElliptic := by dsimp [W_L]; infer_instance
  have hWL_bar : W_L⁄Lbar = W₀⁄Lbar := by
    change (W₀.map (algebraMap L₀ L)).map (algebraMap L Lbar) = W₀.map (algebraMap L₀ Lbar)
    rw [WeierstrassCurve.map_map]
    congr 1
  have : IsGalois L Lbar :=
    { to_isSeparable := inferInstance
      to_normal := Normal.tower_top_of_normal L₀ L Lbar }
  have hfix_coords : ∀ (σ : Lbar ≃ₐ[L] Lbar) x, x ∈ coords → σ x = x := fun σ x hx ↦
    σ.commutes ⟨x, IntermediateField.subset_adjoin L₀ coords hx⟩
  obtain ⟨φ_L, hφ_L⟩ := descend_velu_galois W_L (W₀⁄Lbar) hWL_bar Φ D₀ hD₀
    (fun σ ↦ ⟨hfix_coords σ _ (Or.inl (Or.inl (Set.mem_insert _ _))),
      hfix_coords σ _ (Or.inl (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))),
      hfix_coords σ _ (Or.inl (Or.inl
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))),
      hfix_coords σ _ (Or.inl (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))))))⟩)
    (fun σ Q hQ ↦ ⟨hfix_coords σ _ (Or.inl (Or.inr ⟨⟨Q, hQ⟩, rfl⟩)),
      hfix_coords σ _ (Or.inr ⟨⟨Q, hQ⟩, rfl⟩)⟩)
    hψ_bar_eq
  exact ⟨L, inferInstance, hL_nf, W_L, hW_L_ell, φ_L, hφ_L⟩

end TauCeti.ComplexCM

end
