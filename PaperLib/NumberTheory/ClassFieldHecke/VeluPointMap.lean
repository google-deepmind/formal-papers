/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Map
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Exhaustive
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Unramified
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Inertia
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Unramified

/-!
# Pointwise Vélu Formulas, 5×5 Curve Lifting, and Reduction Helpers

Supporting lemmas for good reduction of prime-to-`p` quadratic CM endomorphisms:

* `degree_eq_of_quadratic`: an endomorphism `φ` with `φ ^ 2 - b • φ + c • 1 = 0` and
  `b ^ 2 - 4 * c < 0` is nonzero of degree `c.natAbs`.
* `pointMap_velu_eq_zero_iff` and `pointMap_velu_coords`: pointwise `Hom.pointMap` formulas for
  any isogeny pulling `(genericX, genericY)` back to `(veluX, veluY)` over any field.
* `functionField_map_veluX_veluY`: base change intertwines `(veluX, veluY)` with the mapped
  kernel subgroup.
* `pointMap_variableChangeIsogeny_some`: pointwise `Hom.pointMap` formula for
  `variableChangeIsogeny`.
* `exists_five_points_det_ne_zero` and `exists_integralModel_of_five_points`: 5×5 linear
  independence of `{1, x, y, x², x y}` on any Weierstrass curve over an algebraically closed field
  (all characteristics) and Cramer's-rule lifting of an integral model over `𝒪[L']`.
* `reductionHom_coords_of_ne_zero`, `reductionHom_mapAlong_eq`, and `velu_pointMap_reduction`:
  compatibility of good-reduction point maps with base change and Vélu coordinate sums.
-/

public section

open Polynomial ValuativeRel IsLocalRing WeierstrassCurve TauCeti TauCeti.Isogeny Matrix

namespace TauCeti.VeluPointMap

/-! ### Degree and separability of quadratic endomorphisms -/

/-- An endomorphism `φ` satisfying `φ ^ 2 - b • φ + c • 1 = 0` with `b ^ 2 - 4 * c < 0`
has degree `c.natAbs` and is nonzero. -/
public theorem degree_eq_of_quadratic {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}
    [W.IsElliptic] {b c : ℤ} (hdisc : b ^ 2 - 4 * c < 0)
    (φ : Hom W W) (hφ : φ ^ 2 - b • φ + c • 1 = 0) :
    φ.degree = c.natAbs ∧ φ ≠ 0 := by
  set t : ℤ := QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) φ 1
  set d : ℤ := (φ.degree : ℤ)
  have hchar : φ ^ 2 = t • φ - d • 1 := by
    rw [sq]; exact Hom.mul_self_eq_polar_smul_sub_degree φ
  have hφ2 : φ ^ 2 = b • φ - c • 1 := by
    apply eq_of_sub_eq_zero
    calc φ ^ 2 - (b • φ - c • 1) = φ ^ 2 - b • φ + c • 1 := by abel
      _ = 0 := hφ
  have hrel : (b - t) • φ = (c - d) • 1 := by
    have h2 : b • φ - c • 1 = t • φ - d • 1 := hφ2.symm.trans hchar
    rw [sub_smul, sub_smul]
    apply eq_of_sub_eq_zero
    calc b • φ - t • φ - (c • 1 - d • 1)
        = (b • φ - c • 1) - (t • φ - d • 1) := by abel
      _ = 0 := sub_eq_zero.mpr h2
  have hbt : b - t = 0 := by
    by_contra hne
    set m : ℤ := b - t
    set n : ℤ := c - d
    have hquad : ((2 : ℤ) • φ - b • 1) ^ 2 = (b ^ 2 - 4 * c) • (1 : Hom W W) := by
      have hsub : ((2 : ℤ) • φ - b • 1) ^ 2 =
          (4 : ℤ) • φ ^ 2 - (4 * b) • φ + (b ^ 2) • (1 : Hom W W) := by
        have h1 : ((2 : ℤ) • φ) ^ 2 = (4 : ℤ) • φ ^ 2 := by
          rw [sq, smul_mul_assoc, mul_smul_comm, ← sq, smul_smul]; norm_num
        have h2 : (b * 2 : ℤ) • φ = (2 * b : ℤ) • φ := by rw [mul_comm]
        have h3 : (b • (1 : Hom W W)) ^ 2 = (b ^ 2 : ℤ) • 1 := by
          rw [sq, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, sq]
        have h4 : (4 * b : ℤ) • φ = (2 * b : ℤ) • φ + (2 * b : ℤ) • φ := by
          rw [← add_smul]; congr 1; ring
        rw [sq, sub_mul, mul_sub, mul_sub]
        simp only [smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul, ← sq]
        rw [h1, h2, h3, h4]
        abel
      rw [hsub, hφ2, smul_sub, smul_smul, smul_smul, sub_smul]
      abel
    have hm1 : m • ((2 : ℤ) • φ - b • 1) = (2 * n - m * b) • (1 : Hom W W) := by
      rw [smul_sub, smul_smul, mul_comm m 2, ← smul_smul, hrel, smul_smul, smul_smul,
        ← sub_smul]
    have hsq : (m ^ 2 * (b ^ 2 - 4 * c)) • (1 : Hom W W) =
        ((2 * n - m * b) ^ 2) • (1 : Hom W W) := by
      have hl : (m • ((2 : ℤ) • φ - b • 1)) ^ 2 =
          (m ^ 2 * (b ^ 2 - 4 * c)) • (1 : Hom W W) := by
        rw [sq, smul_mul_assoc, mul_smul_comm, ← sq, hquad, smul_smul, smul_smul]
        congr 1; ring
      have hr : ((2 * n - m * b) • (1 : Hom W W)) ^ 2 =
          ((2 * n - m * b) ^ 2) • (1 : Hom W W) := by
        rw [sq, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, sq]
      rw [← hl, ← hr, hm1]
    have heq : m ^ 2 * (b ^ 2 - 4 * c) = (2 * n - m * b) ^ 2 :=
      Hom.zsmul_id_injective (W₁ := W) (by simpa [Hom.one_def] using hsq)
    have hneg : m ^ 2 * (b ^ 2 - 4 * c) < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hne) hdisc
    have hnn : 0 ≤ (2 * n - m * b) ^ 2 := sq_nonneg _
    omega
  have hcd : c - d = 0 := by
    rw [hbt, zero_smul] at hrel
    have h0 : (c - d) • Hom.id W = (0 : ℤ) • Hom.id W := by
      rw [zero_smul, ← Hom.one_def]; exact hrel.symm
    exact Hom.zsmul_id_injective (W₁ := W) h0
  have hc_pos : 0 < c := by nlinarith [sq_nonneg b]
  have hd_eq : (φ.degree : ℤ) = c := by omega
  refine ⟨by omega, fun h0 ↦ ?_⟩
  rw [h0, Hom.degree_zero] at hd_eq
  omega

/-- Transport `φ ^ 2 - b • φ + c • 1 = 0` along a field homomorphism. -/
public theorem map_quadratic_relation {F K : Type*} [Field F] [Field K]
    {W : WeierstrassCurve.Affine F} [W.IsElliptic] {b c : ℤ}
    {φ : Hom W W} (hφ : φ ^ 2 - b • φ + c • 1 = 0) (f : F →+* K) :
    (φ.map f) ^ 2 - b • (φ.map f) + c • 1 = 0 := by
  have h1 := congrArg (·.map f) hφ
  simpa only [sq, Hom.mul_def, Hom.map_add, Hom.map_sub, Hom.comp_map, Hom.map_zsmul,
    Hom.one_def, Hom.id_map, Hom.zero_map] using h1

/-- An isogeny whose degree is invertible in the base field is separable. -/
public theorem isSeparable_of_degree_ne_zero {F : Type*} [Field F]
    {W₁ W₂ : WeierstrassCurve.Affine F}
    (ψ : Isogeny W₁ W₂) (hdeg : (ψ.degree : F) ≠ 0) :
    Algebra.IsSeparable ψ.fieldPullback.fieldRange W₁.FunctionField := by
  rw [← Isogeny.inseparableDegree_eq_one_iff_isSeparable]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ψ.inseparableDegree = (ringExpChar F) ^ r :=
    ψ.inseparableDegree_def ▸ finInsepDegree_eq_pow _ _ (ringExpChar F)
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [hr]
  · generalize hq : ringExpChar F = q
    have hExp : ExpChar F q := hq ▸ ringExpChar.expChar F
    rw [hq] at hr
    rcases hExp with _ | hp
    · simp [hr]
    · exfalso
      have hdvd : q ∣ ψ.degree := by
        have h1 : q ∣ ψ.inseparableDegree := by
          rw [hr]; exact dvd_pow_self _ hr0
        exact h1.trans ⟨ψ.separableDegree, by
          rw [mul_comm, Isogeny.separableDegree_mul_inseparableDegree]⟩
      obtain ⟨m, hm⟩ := hdvd
      apply hdeg
      rw [hm, Nat.cast_mul, CharP.cast_eq_zero F q, zero_mul]

/-- Base change of an isogeny reflects and preserves membership in `Isogeny.ker`. -/
public theorem mem_ker_map_iff {F K : Type*} [Field F] [Field K]
    [DecidableEq F] [DecidableEq K]
    {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] (ψ : Isogeny W₁ W₂)
    (f : F →+* K) (P : W₁.Point) :
    WeierstrassCurve.Affine.Point.equivBaseChangeSelf W₁ P ∈ ψ.ker ↔
      WeierstrassCurve.Affine.Point.equivBaseChangeSelf (W₁.map f)
        (P.mapAlong f f.injective) ∈ (ψ.map f).ker := by
  rw [Isogeny.mem_ker_iff_comp_pullback_eq, Isogeny.mem_ker_iff_comp_pullback_eq]
  constructor
  · intro h
    refine WeierstrassCurve.Affine.CoordinateRing.algHom_ext ?_ ?_
    · have hX := congrArg (WeierstrassCurve.Affine.FunctionField.map W₁ f)
        (AlgHom.congr_fun h (AdjoinRoot.of W₂.polynomial X))
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        WeierstrassCurve.Affine.FunctionField.map_translation] at hX
      simpa [Isogeny.map_pullback, CoordinatePullback.map_of_X] using hX
    · have hY := congrArg (WeierstrassCurve.Affine.FunctionField.map W₁ f)
        (AlgHom.congr_fun h (AdjoinRoot.root W₂.polynomial))
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        WeierstrassCurve.Affine.FunctionField.map_translation] at hY
      simpa [Isogeny.map_pullback, CoordinatePullback.map_root] using hY
  · intro h
    refine WeierstrassCurve.Affine.CoordinateRing.algHom_ext ?_ ?_
    · apply (WeierstrassCurve.Affine.FunctionField.map W₁ f).injective
      have hX := AlgHom.congr_fun h (AdjoinRoot.of (W₂.map f).polynomial X)
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        WeierstrassCurve.Affine.FunctionField.map_translation]
      simpa [Isogeny.map_pullback, CoordinatePullback.map_of_X] using hX
    · apply (WeierstrassCurve.Affine.FunctionField.map W₁ f).injective
      have hY := AlgHom.congr_fun h (AdjoinRoot.root (W₂.map f).polynomial)
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        WeierstrassCurve.Affine.FunctionField.map_translation]
      simpa [Isogeny.map_pullback, CoordinatePullback.map_root] using hY

/-! ### Pointwise `Hom.pointMap` formulas -/

/-- A point `Q` maps to `0` under an isogeny whose `x`-pullback is `veluX W₁ Φ`
if and only if `Q ∈ Φ`. -/
public theorem pointMap_velu_eq_zero_iff {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
    (Φ : AddSubgroup (W₁⁄F).toAffine.Point) [Finite Φ]
    (ψ : Isogeny W₁ W₂) (hX : ψ.fieldPullback W₂.genericX = W₁.veluX Φ)
    (Q : W₁.Point) :
    (Hom.ofIsogeny ψ).pointMap Q = 0 ↔
      WeierstrassCurve.Affine.Point.equivBaseChangeSelf W₁ Q ∈ Φ := by
  set e := WeierstrassCurve.Affine.Point.equivBaseChangeSelf W₁
  have heq := Hom.isEquiv_comap_pointMap_ofIsogeny ψ Q
  constructor
  · intro hQ0
    rw [hQ0, WeierstrassCurve.Affine.Point.zero_def,
      WeierstrassCurve.Affine.coe_pointEquivDegreeOnePlace_zero] at heq
    have hinf : 1 < (Place.infinity W₂).valuation W₂.genericX := by
      rw [Place.valuation_infinity, WeierstrassCurve.Affine.genericX_eq_algebraMap]
      exact WeierstrassCurve.Affine.one_lt_infinityPlace_X W₂
    have hlt : 1 < (W₁.pointEquivDegreeOnePlace Q).val.valuation (W₁.veluX Φ) := by
      rw [← hX]
      exact not_le.mp ((Valuation.isEquiv_iff_val_le_one.mp heq).not.mpr (not_le_of_gt hinf))
    obtain ⟨R, hR⟩ := (W₁.one_lt_valuation_veluX_iff Φ _).mp hlt
    rw [← WeierstrassCurve.Affine.coe_pointEquivDegreeOnePlace_zero,
      ← WeierstrassCurve.Affine.Point.zero_def, ← e.apply_symm_apply R.val,
      WeierstrassCurve.Affine.translation_smul_pointEquivDegreeOnePlace, zero_sub] at hR
    have hQeq : Q = -e.symm R.val := (W₁.pointEquivDegreeOnePlace).injective (Subtype.ext hR)
    rw [hQeq, map_neg, e.apply_symm_apply]
    exact Φ.neg_mem R.property
  · intro hQΦ
    have hlt : 1 < (W₁.pointEquivDegreeOnePlace Q).val.valuation (W₁.veluX Φ) := by
      rw [W₁.one_lt_valuation_veluX_iff Φ]
      refine ⟨⟨-e Q, Φ.neg_mem hQΦ⟩, ?_⟩
      have hneg : (⟨-e Q, Φ.neg_mem hQΦ⟩ : Φ).val = e (-Q) := by simp
      rw [hneg, ← WeierstrassCurve.Affine.coe_pointEquivDegreeOnePlace_zero,
        ← WeierstrassCurve.Affine.Point.zero_def,
        WeierstrassCurve.Affine.translation_smul_pointEquivDegreeOnePlace, zero_sub, neg_neg]
    rcases hP : (Hom.ofIsogeny ψ).pointMap Q with _ | ⟨x', y', h'⟩
    · rfl
    · exfalso
      rw [hP, WeierstrassCurve.Affine.coe_pointEquivDegreeOnePlace_some] at heq
      set v' := (Place.ofPrime F W₂.FunctionField
        (WeierstrassCurve.Affine.CoordinateRing.pointPlace h'.1)).valuation
      have hxle : v' W₂.genericX ≤ 1 := by
        have hsub := WeierstrassCurve.Affine.valuation_pointPlace_genericX_sub_lt_one W₂ h'.1
        have hc := Valuation.IsTrivialOn.valuation_algebraMap_le_one v' x'
        have hadd := Valuation.map_add v'
          (W₂.genericX - algebraMap F W₂.FunctionField x') (algebraMap F W₂.FunctionField x')
        rw [sub_add_cancel] at hadd
        exact hadd.trans (max_le hsub.le hc)
      have hle : (W₁.pointEquivDegreeOnePlace Q).val.valuation (W₁.veluX Φ) ≤ 1 := by
        rw [← hX]
        exact (Valuation.isEquiv_iff_val_le_one.mp heq).mpr hxle
      exact hlt.not_ge hle

private theorem eq_of_place_valuation_sub_lt_one {F : Type*} [Field F]
    {W : WeierstrassCurve.Affine F} (v : Place F W.FunctionField)
    {z : W.FunctionField} {a b : F}
    (ha : v.valuation (z - algebraMap F W.FunctionField a) < 1)
    (hb : v.valuation (z - algebraMap F W.FunctionField b) < 1) : a = b := by
  by_contra hne
  have hsub : v.valuation (algebraMap F W.FunctionField (b - a)) < 1 := by
    have hdiff : algebraMap F W.FunctionField (b - a) =
        (z - algebraMap F W.FunctionField a) - (z - algebraMap F W.FunctionField b) := by
      rw [map_sub]; ring
    rw [hdiff]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt ha hb)
  have h1 : v.valuation (algebraMap F W.FunctionField (b - a)) = 1 :=
    Valuation.IsTrivialOn.eq_one (v := v.valuation) (b - a) (sub_ne_zero.mpr (Ne.symm hne))
  exact hsub.ne h1

private theorem valuation_sum_lt_one {K Γ₀ : Type*} [CommRing K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, v (f i) < 1) :
    v (∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Valuation.map_add _ _ _).trans_lt
      (max_lt (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Pointwise Vélu coordinate formulas for any isogeny pulling `genericX, genericY` back to
`veluX W₁ Φ, veluY W₁ Φ`, over any field `F`. -/
public theorem pointMap_velu_coords {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
    (Φ : AddSubgroup (W₁⁄F).toAffine.Point) [Finite Φ]
    (ψ : Isogeny W₁ W₂)
    (hX : ψ.fieldPullback W₂.genericX = W₁.veluX Φ)
    (hY : ψ.fieldPullback W₂.genericY = W₁.veluY Φ)
    {Q : W₁.Point} (hQ : WeierstrassCurve.Affine.Point.equivBaseChangeSelf W₁ Q ∉ Φ) :
    let _ := Fintype.ofFinite Φ
    (Hom.ofIsogeny ψ).pointMap Q ≠ 0 ∧
      ((Hom.ofIsogeny ψ).pointMap Q).xCoord =
        ∑ R : Φ, (WeierstrassCurve.Affine.Point.xCoord
          (Q + (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W₁).symm R.val) -
            WeierstrassCurve.Affine.Point.xCoord R.val) ∧
      ((Hom.ofIsogeny ψ).pointMap Q).yCoord =
        ∑ R : Φ, (WeierstrassCurve.Affine.Point.yCoord
          (Q + (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W₁).symm R.val) -
            WeierstrassCurve.Affine.Point.yCoord R.val) := by
  let _ := Fintype.ofFinite Φ
  set e := WeierstrassCurve.Affine.Point.equivBaseChangeSelf W₁
  have hne : (Hom.ofIsogeny ψ).pointMap Q ≠ 0 := by
    rw [ne_eq, pointMap_velu_eq_zero_iff Φ ψ hX Q]; exact hQ
  rcases hP : (Hom.ofIsogeny ψ).pointMap Q with _ | ⟨x', y', h'⟩
  · exact (hne hP).elim
  · have hQR_ne : ∀ R : Φ, Q + e.symm R.val ≠ 0 := fun R h0 ↦ by
      apply hQ
      rw [eq_neg_of_add_eq_zero_left h0, map_neg, e.apply_symm_apply]
      exact Φ.neg_mem R.property
    have heq := Hom.isEquiv_comap_pointMap_ofIsogeny ψ Q
    rw [hP, WeierstrassCurve.Affine.coe_pointEquivDegreeOnePlace_some] at heq
    refine ⟨by simp, ?_, ?_⟩
    · simp only [WeierstrassCurve.Affine.Point.xCoord_some]
      have hx' : (W₁.pointEquivDegreeOnePlace Q).val.valuation
          (W₁.veluX Φ - algebraMap F W₁.FunctionField x') < 1 := by
        have h1 := WeierstrassCurve.Affine.valuation_pointPlace_genericX_sub_lt_one W₂ h'.1
        have h2 := (Valuation.isEquiv_iff_val_lt_one.mp heq).mpr h1
        rwa [Valuation.comap_apply, RingHom.coe_coe, map_sub, hX, AlgHom.commutes] at h2
      have hsum : (W₁.pointEquivDegreeOnePlace Q).val.valuation
          (W₁.veluX Φ - algebraMap F W₁.FunctionField
            (∑ R : Φ, (WeierstrassCurve.Affine.Point.xCoord (Q + e.symm R.val) -
              WeierstrassCurve.Affine.Point.xCoord R.val))) < 1 := by
        have hrew : W₁.veluX Φ - algebraMap F W₁.FunctionField
            (∑ R : Φ, (WeierstrassCurve.Affine.Point.xCoord (Q + e.symm R.val) -
              WeierstrassCurve.Affine.Point.xCoord R.val)) =
            ∑ R : Φ, (WeierstrassCurve.Affine.translation W₁ R.val W₁.genericX -
              algebraMap F W₁.FunctionField
                (WeierstrassCurve.Affine.Point.xCoord (Q + e.symm R.val))) := by
          rw [WeierstrassCurve.Affine.veluX_def, Finset.sum_sub_distrib, map_sub, map_sum,
            map_sum, sub_sub_sub_cancel_right, Finset.sum_sub_distrib]
        rw [hrew]
        refine valuation_sum_lt_one _ _ _ fun R _ ↦ ?_
        rcases hQR : Q + e.symm R.val with _ | ⟨a, b, hab⟩
        · exact (hQR_ne R hQR).elim
        · rw [WeierstrassCurve.Affine.Point.xCoord_some]
          have hsmul : WeierstrassCurve.Affine.translation W₁ R.val •
              (W₁.pointEquivDegreeOnePlace (Q + e.symm R.val)).val =
              (W₁.pointEquivDegreeOnePlace Q).val := by
            set R₀ := e.symm R.val
            have hR1 : R.val = e R₀ := (e.apply_symm_apply R.val).symm
            rw [hR1, WeierstrassCurve.Affine.translation_smul_pointEquivDegreeOnePlace,
              add_sub_cancel_right]
          rw [← hsmul, ← (WeierstrassCurve.Affine.translation W₁ R.val).commutes a,
            ← map_sub, Place.valuation_smul_apply, hQR,
            WeierstrassCurve.Affine.coe_pointEquivDegreeOnePlace_some]
          exact WeierstrassCurve.Affine.valuation_pointPlace_genericX_sub_lt_one W₁ hab.1
      exact eq_of_place_valuation_sub_lt_one _ hx' hsum
    · simp only [WeierstrassCurve.Affine.Point.yCoord_some]
      have hy' : (W₁.pointEquivDegreeOnePlace Q).val.valuation
          (W₁.veluY Φ - algebraMap F W₁.FunctionField y') < 1 := by
        have h1 := WeierstrassCurve.Affine.valuation_pointPlace_genericY_sub_lt_one W₂ h'.1
        have h2 := (Valuation.isEquiv_iff_val_lt_one.mp heq).mpr h1
        rwa [Valuation.comap_apply, RingHom.coe_coe, map_sub, hY, AlgHom.commutes] at h2
      have hsum : (W₁.pointEquivDegreeOnePlace Q).val.valuation
          (W₁.veluY Φ - algebraMap F W₁.FunctionField
            (∑ R : Φ, (WeierstrassCurve.Affine.Point.yCoord (Q + e.symm R.val) -
              WeierstrassCurve.Affine.Point.yCoord R.val))) < 1 := by
        have hrew : W₁.veluY Φ - algebraMap F W₁.FunctionField
            (∑ R : Φ, (WeierstrassCurve.Affine.Point.yCoord (Q + e.symm R.val) -
              WeierstrassCurve.Affine.Point.yCoord R.val)) =
            ∑ R : Φ, (WeierstrassCurve.Affine.translation W₁ R.val W₁.genericY -
              algebraMap F W₁.FunctionField
                (WeierstrassCurve.Affine.Point.yCoord (Q + e.symm R.val))) := by
          rw [WeierstrassCurve.Affine.veluY_def, Finset.sum_sub_distrib, map_sub, map_sum,
            map_sum, sub_sub_sub_cancel_right, Finset.sum_sub_distrib]
        rw [hrew]
        refine valuation_sum_lt_one _ _ _ fun R _ ↦ ?_
        rcases hQR : Q + e.symm R.val with _ | ⟨a, b, hab⟩
        · exact (hQR_ne R hQR).elim
        · rw [WeierstrassCurve.Affine.Point.yCoord_some]
          have hsmul : WeierstrassCurve.Affine.translation W₁ R.val •
              (W₁.pointEquivDegreeOnePlace (Q + e.symm R.val)).val =
              (W₁.pointEquivDegreeOnePlace Q).val := by
            set R₀ := e.symm R.val
            have hR1 : R.val = e R₀ := (e.apply_symm_apply R.val).symm
            rw [hR1, WeierstrassCurve.Affine.translation_smul_pointEquivDegreeOnePlace,
              add_sub_cancel_right]
          rw [← hsmul, ← (WeierstrassCurve.Affine.translation W₁ R.val).commutes b,
            ← map_sub, Place.valuation_smul_apply, hQR,
            WeierstrassCurve.Affine.coe_pointEquivDegreeOnePlace_some]
          exact WeierstrassCurve.Affine.valuation_pointPlace_genericY_sub_lt_one W₁ hab.1
      exact eq_of_place_valuation_sub_lt_one _ hy' hsum

/-- Transport a point of `W⁄F` along an injective ring hom `f : F →+* K` to `(W.map f)⁄K`. -/
@[expose]
public noncomputable def mapAlongSelfHom {F K : Type*} [Field F] [Field K]
    [DecidableEq F] [DecidableEq K] (W : WeierstrassCurve.Affine F) (f : F →+* K) :
    (W⁄F).toAffine.Point →+ ((W.map f)⁄K).toAffine.Point where
  toFun P := WeierstrassCurve.Affine.Point.equivBaseChangeSelf (W.map f)
    (((WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).symm P).mapAlong f f.injective)
  map_zero' := by simp
  map_add' P Q := by simp only [map_add, WeierstrassCurve.Affine.Point.mapAlong_add]

@[simp]
public theorem mapAlongSelfHom_apply {F K : Type*} [Field F] [Field K] [DecidableEq F]
    [DecidableEq K] (W : WeierstrassCurve.Affine F) (f : F →+* K) (P : (W⁄F).toAffine.Point) :
    mapAlongSelfHom W f P = WeierstrassCurve.Affine.Point.equivBaseChangeSelf (W.map f)
      (((WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).symm P).mapAlong f f.injective) :=
  rfl

public theorem mapAlongSelfHom_injective {F K : Type*} [Field F] [Field K]
    [DecidableEq F] [DecidableEq K] (W : WeierstrassCurve.Affine F) (f : F →+* K) :
    Function.Injective (mapAlongSelfHom W f) := fun P Q h ↦ by
  simp only [mapAlongSelfHom_apply] at h
  exact (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).symm.injective
    (WeierstrassCurve.Affine.Point.mapAlong_injective f f.injective
      ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf (W.map f)).injective h))

/-- `yCoord` commutes with `Point.mapAlong`. -/
public theorem yCoord_mapAlong {R S : Type*} [CommRing R] [CommRing S]
    {W : WeierstrassCurve R} (f : R →+* S) (hf : Function.Injective f) (P : W.toAffine.Point) :
    (P.mapAlong f hf).yCoord = f P.yCoord := by
  cases P with
  | zero =>
    simp only [← WeierstrassCurve.Affine.Point.zero_def,
      WeierstrassCurve.Affine.Point.mapAlong_zero,
      WeierstrassCurve.Affine.Point.yCoord_zero, map_zero]
  | some x y h =>
    simp only [WeierstrassCurve.Affine.Point.mapAlong_some,
      WeierstrassCurve.Affine.Point.yCoord_some]

public theorem xCoord_equivBaseChangeSelf {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve.Affine F) (P : W.Point) :
    (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W P).xCoord = P.xCoord := by
  cases P with
  | zero => simp [← WeierstrassCurve.Affine.Point.zero_def]
  | some x y h =>
    simp [WeierstrassCurve.Affine.Point.equivBaseChangeSelf_some]

public theorem yCoord_equivBaseChangeSelf {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve.Affine F) (P : W.Point) :
    (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W P).yCoord = P.yCoord := by
  cases P with
  | zero => simp [← WeierstrassCurve.Affine.Point.zero_def]
  | some x y h =>
    simp [WeierstrassCurve.Affine.Point.equivBaseChangeSelf_some]

/-- Base change of `veluX` and `veluY` along `f : F →+* K` equals `veluX` and `veluY` for the
mapped subgroup `Φ.map (mapAlongSelfHom W f)`. -/
public theorem functionField_map_veluX_veluY {F K : Type*} [Field F] [Field K]
    [DecidableEq F] [DecidableEq K] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] (f : F →+* K) :
    let Φ' := Φ.map (mapAlongSelfHom W f)
    have : Finite Φ' := Set.Finite.to_subtype
      ((Set.finite_coe_iff.mp ‹Finite Φ›).image (mapAlongSelfHom W f))
    WeierstrassCurve.Affine.FunctionField.map W f (W.veluX Φ) = (W.map f).veluX Φ' ∧
      WeierstrassCurve.Affine.FunctionField.map W f (W.veluY Φ) = (W.map f).veluY Φ' := by
  classical
  set Φ' := Φ.map (mapAlongSelfHom W f)
  have _ : Finite Φ' := Set.Finite.to_subtype
    ((Set.finite_coe_iff.mp ‹Finite Φ›).image (mapAlongSelfHom W f))
  let _ := Fintype.ofFinite Φ
  let _ := Fintype.ofFinite Φ'
  let eΦ : Φ ≃ Φ' := (Φ.equivMapOfInjective (mapAlongSelfHom W f)
    (mapAlongSelfHom_injective W f)).toEquiv
  constructor
  · rw [WeierstrassCurve.Affine.veluX_def, WeierstrassCurve.Affine.veluX_def, map_sub,
      map_sum, WeierstrassCurve.Affine.FunctionField.map_algebraMap, map_sum]
    congr 1
    · refine Finset.sum_equiv eΦ (by simp) fun R _ ↦ ?_
      have hR := WeierstrassCurve.Affine.FunctionField.map_translation W f
        ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).symm R.val) W.genericX
      rw [AddEquiv.apply_symm_apply] at hR
      rw [hR, WeierstrassCurve.Affine.FunctionField.map_genericX]
      rfl
    · congr 1
      refine Finset.sum_equiv eΦ (by simp) fun R _ ↦ ?_
      change f R.val.xCoord = (mapAlongSelfHom W f R.val).xCoord
      rw [mapAlongSelfHom_apply, xCoord_equivBaseChangeSelf (W.map f),
        WeierstrassCurve.Affine.Point.xCoord_mapAlong, ← xCoord_equivBaseChangeSelf W,
        AddEquiv.apply_symm_apply]
  · rw [WeierstrassCurve.Affine.veluY_def, WeierstrassCurve.Affine.veluY_def, map_sub,
      map_sum, WeierstrassCurve.Affine.FunctionField.map_algebraMap, map_sum]
    congr 1
    · refine Finset.sum_equiv eΦ (by simp) fun R _ ↦ ?_
      have hR := WeierstrassCurve.Affine.FunctionField.map_translation W f
        ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).symm R.val) W.genericY
      rw [AddEquiv.apply_symm_apply] at hR
      rw [hR, WeierstrassCurve.Affine.FunctionField.map_genericY]
      rfl
    · congr 1
      refine Finset.sum_equiv eΦ (by simp) fun R _ ↦ ?_
      change f R.val.yCoord = (mapAlongSelfHom W f R.val).yCoord
      rw [mapAlongSelfHom_apply, yCoord_equivBaseChangeSelf (W.map f), yCoord_mapAlong,
        ← yCoord_equivBaseChangeSelf W, AddEquiv.apply_symm_apply]

/-- Pointwise coordinate formula for `variableChangeIsogeny C hC` on affine points. -/
public theorem pointMap_variableChangeIsogeny_some {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
    (C : VariableChange F) (hC : C • W₁ = W₂) {x y : F} (h : W₁.Nonsingular x y) :
    let P' := (Hom.ofIsogeny (Isogeny.variableChangeIsogeny C hC)).pointMap (.some x y h)
    P' ≠ 0 ∧
      P'.xCoord = (C⁻¹.u : F) ^ 2 * x + C⁻¹.r ∧
      P'.yCoord = (C⁻¹.u : F) ^ 3 * y + (C⁻¹.u : F) ^ 2 * C⁻¹.s * x + C⁻¹.t := by
  subst hC
  set ψ := Isogeny.variableChangeIsogeny C (W₁ := W₁) rfl
  have hx_pb : ψ.fieldPullback (C • W₁).genericX =
      algebraMap F W₁.FunctionField ((C⁻¹.u : F) ^ 2) * W₁.genericX +
        algebraMap F W₁.FunctionField C⁻¹.r := by
    simp only [ψ, WeierstrassCurve.Affine.genericX_def, Isogeny.fieldPullback_algebraMap,
      Isogeny.variableChangeIsogeny_pullback, Isogeny.variableChangePullback_apply,
      WeierstrassCurve.Affine.CoordinateRing.mk, AdjoinRoot.mk_C,
      WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv_symm_of_X]
    simp [VariableChange.inv_def, ← IsScalarTower.algebraMap_apply]
  have hy_pb : ψ.fieldPullback (C • W₁).genericY =
      algebraMap F W₁.FunctionField ((C⁻¹.u : F) ^ 3) * W₁.genericY +
        algebraMap F W₁.FunctionField ((C⁻¹.u : F) ^ 2 * C⁻¹.s) * W₁.genericX +
        algebraMap F W₁.FunctionField C⁻¹.t := by
    simp only [ψ, WeierstrassCurve.Affine.genericY_def, WeierstrassCurve.Affine.genericX_def,
      Isogeny.fieldPullback_algebraMap, Isogeny.variableChangeIsogeny_pullback,
      Isogeny.variableChangePullback_apply, WeierstrassCurve.Affine.CoordinateRing.mk,
      AdjoinRoot.mk_X, WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv_symm_root]
    simp [VariableChange.inv_def, ← IsScalarTower.algebraMap_apply]
  set vQ := (W₁.pointEquivDegreeOnePlace (.some x y h)).val
  have hxQ : vQ.valuation (W₁.genericX - algebraMap F W₁.FunctionField x) < 1 := by
    dsimp only [vQ]
    rw [WeierstrassCurve.Affine.coe_pointEquivDegreeOnePlace_some]
    exact WeierstrassCurve.Affine.valuation_pointPlace_genericX_sub_lt_one W₁ h.1
  have hyQ : vQ.valuation (W₁.genericY - algebraMap F W₁.FunctionField y) < 1 := by
    dsimp only [vQ]
    rw [WeierstrassCurve.Affine.coe_pointEquivDegreeOnePlace_some]
    exact WeierstrassCurve.Affine.valuation_pointPlace_genericY_sub_lt_one W₁ h.1
  set x₁ : F := (C⁻¹.u : F) ^ 2 * x + C⁻¹.r
  set y₁ : F := (C⁻¹.u : F) ^ 3 * y + (C⁻¹.u : F) ^ 2 * C⁻¹.s * x + C⁻¹.t
  have hmul_lt : ∀ (a : F) (z : W₁.FunctionField), vQ.valuation z < 1 →
      vQ.valuation (algebraMap F W₁.FunctionField a * z) < 1 := fun a z hz ↦ by
    rw [map_mul]
    calc vQ.valuation (algebraMap F W₁.FunctionField a) * vQ.valuation z
        ≤ 1 * vQ.valuation z := by
          gcongr; exact Valuation.IsTrivialOn.valuation_algebraMap_le_one vQ.valuation a
      _ < 1 := by simpa using hz
  have hx_lt : vQ.valuation (ψ.fieldPullback (C • W₁).genericX -
      algebraMap F W₁.FunctionField x₁) < 1 := by
    have hfac : ψ.fieldPullback (C • W₁).genericX - algebraMap F W₁.FunctionField x₁ =
        algebraMap F W₁.FunctionField ((C⁻¹.u : F) ^ 2) *
          (W₁.genericX - algebraMap F W₁.FunctionField x) := by
      rw [hx_pb]; simp only [x₁, map_add, map_mul]; ring
    rw [hfac]; exact hmul_lt _ _ hxQ
  have hy_lt : vQ.valuation (ψ.fieldPullback (C • W₁).genericY -
      algebraMap F W₁.FunctionField y₁) < 1 := by
    have hfac : ψ.fieldPullback (C • W₁).genericY - algebraMap F W₁.FunctionField y₁ =
        algebraMap F W₁.FunctionField ((C⁻¹.u : F) ^ 3) *
          (W₁.genericY - algebraMap F W₁.FunctionField y) +
        algebraMap F W₁.FunctionField ((C⁻¹.u : F) ^ 2 * C⁻¹.s) *
          (W₁.genericX - algebraMap F W₁.FunctionField x) := by
      rw [hy_pb]; simp only [y₁, map_add, map_mul]; ring
    rw [hfac]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt (hmul_lt _ _ hyQ) (hmul_lt _ _ hxQ))
  have heq := Hom.isEquiv_comap_pointMap_ofIsogeny ψ (.some x y h)
  rcases hP : (Hom.ofIsogeny ψ).pointMap (.some x y h) with _ | ⟨x', y', h'⟩
  · exfalso
    rw [hP, WeierstrassCurve.Affine.coe_pointEquivDegreeOnePlace_zero] at heq
    have hinf : 1 < (Place.infinity (C • W₁)).valuation (C • W₁).genericX := by
      rw [Place.valuation_infinity, WeierstrassCurve.Affine.genericX_eq_algebraMap]
      exact WeierstrassCurve.Affine.one_lt_infinityPlace_X (C • W₁)
    have hle : vQ.valuation (ψ.fieldPullback (C • W₁).genericX) ≤ 1 := by
      have h1 := Valuation.map_add vQ.valuation
        (ψ.fieldPullback (C • W₁).genericX - algebraMap F W₁.FunctionField x₁)
        (algebraMap F W₁.FunctionField x₁)
      rw [sub_add_cancel] at h1
      exact h1.trans (max_le hx_lt.le
        (Valuation.IsTrivialOn.valuation_algebraMap_le_one vQ.valuation x₁))
    exact hinf.not_ge ((Valuation.isEquiv_iff_val_le_one.mp heq).mp hle)
  · rw [hP] at heq
    have hx' : vQ.valuation (ψ.fieldPullback (C • W₁).genericX -
        algebraMap F W₁.FunctionField x') < 1 := by
      have h1 := WeierstrassCurve.Affine.valuation_pointPlace_genericX_sub_lt_one (C • W₁) h'.1
      rw [← WeierstrassCurve.Affine.coe_pointEquivDegreeOnePlace_some (h := h')] at h1
      have h2 := (Valuation.isEquiv_iff_val_lt_one.mp heq).mpr h1
      rwa [Valuation.comap_apply, RingHom.coe_coe, map_sub, AlgHom.commutes] at h2
    have hy' : vQ.valuation (ψ.fieldPullback (C • W₁).genericY -
        algebraMap F W₁.FunctionField y') < 1 := by
      have h1 := WeierstrassCurve.Affine.valuation_pointPlace_genericY_sub_lt_one (C • W₁) h'.1
      rw [← WeierstrassCurve.Affine.coe_pointEquivDegreeOnePlace_some (h := h')] at h1
      have h2 := (Valuation.isEquiv_iff_val_lt_one.mp heq).mpr h1
      rwa [Valuation.comap_apply, RingHom.coe_coe, map_sub, AlgHom.commutes] at h2
    refine ⟨by simp, ?_, ?_⟩
    · simp only [WeierstrassCurve.Affine.Point.xCoord_some]
      exact eq_of_place_valuation_sub_lt_one vQ hx' hx_lt
    · simp only [WeierstrassCurve.Affine.Point.yCoord_some]
      exact eq_of_place_valuation_sub_lt_one vQ hy' hy_lt

/-! ### 5×5 linear independence and integral model lifting -/

/-- The row vector `(1, x, y, x², x y)` of a point on a Weierstrass curve. -/
@[expose]
public def curveRow {R : Type*} [CommRing R] (x y : R) : Fin 5 → R :=
  ![1, x, y, x ^ 2, x * y]

@[simp]
public theorem curveRow_zero {R : Type*} [CommRing R] (x y : R) : curveRow x y 0 = 1 := rfl

@[simp]
public theorem curveRow_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x y : R) (j : Fin 5) : f (curveRow x y j) = curveRow (f x) (f y) j := by
  fin_cases j <;> simp [curveRow]

private theorem natDegree_lin_le {F : Type*} [Field F] (a b : F) :
    (C a * X + C b).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
  exact (natDegree_mul_le).trans (by rw [natDegree_C, natDegree_X])

private theorem natDegree_quad_le {F : Type*} [Field F] (a b c : F) :
    (C a * X ^ 2 + C b * X + C c).natDegree ≤ 2 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_mul_le).trans (by rw [natDegree_C, natDegree_X_pow])
  · exact (natDegree_mul_le).trans (by rw [natDegree_C, natDegree_X]; omega)

/-- On a Weierstrass curve over an algebraically closed field (in any characteristic), the five
functions `{1, x, y, x², x y}` are linearly independent on affine points. -/
public theorem coeff_eq_zero_of_linear_relation_on_curve {F : Type*} [Field F] [IsAlgClosed F]
    (W : WeierstrassCurve F) (c : Fin 5 → F)
    (hc : ∀ x y : F, W.toAffine.Equation x y →
      c 0 + c 1 * x + c 2 * y + c 3 * x ^ 2 + c 4 * (x * y) = 0) :
    c = 0 := by
  let P : F[X] := C (c 4) * X + C (c 2)
  let Q : F[X] := C (c 3) * X ^ 2 + C (c 1) * X + C (c 0)
  let L : F[X] := C W.a₁ * X + C W.a₃
  let K : F[X] := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆
  let R : F[X] := Q ^ 2 - L * P * Q - P ^ 2 * K
  have hReval : ∀ x : F, R.eval x = 0 := fun x ↦ by
    let fY : F[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X -
      C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
    have hfY_deg : fY.degree ≠ 0 := by
      have hdeg1 : (C (W.a₁ * x + W.a₃) * X : F[X]).natDegree < 2 := by
        calc (C (W.a₁ * x + W.a₃) * X).natDegree
            ≤ (C (W.a₁ * x + W.a₃)).natDegree + X.natDegree := natDegree_mul_le
          _ = 0 + 1 := by rw [natDegree_C, natDegree_X]
          _ < 2 := by norm_num
      have hdeg2 : (X ^ 2 + C (W.a₁ * x + W.a₃) * X : F[X]).natDegree = 2 := by
        rw [natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow]), natDegree_X_pow]
      have hnat : fY.natDegree = 2 := by
        dsimp only [fY]
        rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hdeg2, natDegree_C]; norm_num), hdeg2]
      have hne : fY ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hnat; omega
      rw [degree_eq_natDegree hne, hnat]; norm_num
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root fY hfY_deg
    have heq : W.toAffine.Equation x y := by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp only [IsRoot.def, fY, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hy
      linear_combination hy
    have hlin := hc x y heq
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    have hPy : (c 4 * x + c 2) * y = -(c 3 * x ^ 2 + c 1 * x + c 0) := by
      linear_combination hlin
    simp only [R, P, Q, L, K, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    linear_combination
      (c 4 * x + c 2) ^ 2 * heq +
        ((c 3 * x ^ 2 + c 1 * x + c 0) - (c 4 * x + c 2) * y -
          (W.a₁ * x + W.a₃) * (c 4 * x + c 2)) * hPy
  have hR0 : R = 0 := Polynomial.funext fun x ↦ by rw [hReval x, eval_zero]
  have hcoeff : ∀ n, R.coeff n = 0 := fun n ↦ by rw [hR0, coeff_zero]
  have hPdeg : P.natDegree ≤ 1 := natDegree_lin_le _ _
  have hLdeg : L.natDegree ≤ 1 := natDegree_lin_le _ _
  have hQdeg : Q.natDegree ≤ 2 := natDegree_quad_le _ _ _
  have hKsub : (C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆ : F[X]).natDegree ≤ 2 :=
    natDegree_quad_le _ _ _
  have hKdeg : K.natDegree ≤ 3 := by
    have hKeq : K = X ^ 3 + (C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by dsimp only [K]; ring
    rw [hKeq]
    exact (natDegree_add_le _ _).trans (max_le (by rw [natDegree_X_pow]) (by omega))
  have hc4 : c 4 = 0 := by
    let A : F[X] := Q ^ 2 - L * P * Q -
      (C (2 * c 4 * c 2) * X + C (c 2 ^ 2)) * K -
      (C (c 4 ^ 2) * X ^ 2) * (C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)
    have hRA : R = C (-(c 4) ^ 2) * X ^ 5 + A := by
      simp only [R, A, P, Q, L, K, map_neg, map_mul, map_pow, map_ofNat]; ring
    have hAdeg : A.natDegree ≤ 4 := by
      have h1 : (Q ^ 2).natDegree ≤ 4 := (natDegree_pow_le).trans (by omega)
      have h2 : (L * P * Q).natDegree ≤ 4 :=
        (natDegree_mul_le).trans (add_le_add ((natDegree_mul_le).trans (by omega)) hQdeg)
      have h3 : ((C (2 * c 4 * c 2) * X + C (c 2 ^ 2)) * K).natDegree ≤ 4 :=
        (natDegree_mul_le).trans (add_le_add (natDegree_lin_le _ _) hKdeg)
      have h4 : ((C (c 4 ^ 2) * X ^ 2) *
          (C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)).natDegree ≤ 4 :=
        (natDegree_mul_le).trans (add_le_add
          ((natDegree_mul_le).trans (by rw [natDegree_C, natDegree_X_pow])) hKsub)
      exact (natDegree_sub_le _ _).trans (max_le
        ((natDegree_sub_le _ _).trans (max_le
          ((natDegree_sub_le _ _).trans (max_le h1 h2)) h3)) h4)
    have h5 := hcoeff 5
    rw [hRA, coeff_add, coeff_C_mul_X_pow,
      coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < 5), add_zero] at h5
    simp only [↓reduceIte] at h5
    exact sq_eq_zero_iff.mp (neg_eq_zero.mp h5)
  have hc3 : c 3 = 0 := by
    let Q1 : F[X] := C (c 1) * X + C (c 0)
    have hQ1deg : Q1.natDegree ≤ 1 := natDegree_lin_le _ _
    let A : F[X] := (C (2 * c 3) * X ^ 2) * Q1 + Q1 ^ 2 -
      (L * C (c 2)) * Q - C (c 2 ^ 2) * K
    have hRA : R = C (c 3 ^ 2) * X ^ 4 + A := by
      simp only [R, A, P, Q, Q1, L, K, hc4, map_zero, zero_mul, zero_add,
        map_mul, map_pow, map_ofNat]
      ring
    have hAdeg : A.natDegree ≤ 3 := by
      have h1 : ((C (2 * c 3) * X ^ 2) * Q1).natDegree ≤ 3 :=
        (natDegree_mul_le).trans (add_le_add
          ((natDegree_mul_le).trans (by rw [natDegree_C, natDegree_X_pow])) hQ1deg)
      have h2 : (Q1 ^ 2).natDegree ≤ 3 := (natDegree_pow_le).trans (by omega)
      have h3 : ((L * C (c 2)) * Q).natDegree ≤ 3 :=
        (natDegree_mul_le).trans (add_le_add
          ((natDegree_mul_le).trans (by rw [natDegree_C]; omega)) hQdeg)
      have h4 : (C (c 2 ^ 2) * K).natDegree ≤ 3 :=
        (natDegree_mul_le).trans (by rw [natDegree_C]; omega)
      exact (natDegree_sub_le _ _).trans (max_le
        ((natDegree_sub_le _ _).trans (max_le
          ((natDegree_add_le _ _).trans (max_le h1 h2)) h3)) h4)
    have h4 := hcoeff 4
    rw [hRA, coeff_add, coeff_C_mul_X_pow,
      coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < 4), add_zero] at h4
    simp only [↓reduceIte] at h4
    exact sq_eq_zero_iff.mp h4
  have hc2 : c 2 = 0 := by
    have hQdeg1 : Q.natDegree ≤ 1 := by
      have hQeq : Q = C (c 1) * X + C (c 0) := by simp [Q, hc3]
      rw [hQeq]; exact natDegree_lin_le _ _
    let A : F[X] := Q ^ 2 - (L * C (c 2)) * Q -
      C (c 2 ^ 2) * (C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)
    have hRA : R = C (-(c 2) ^ 2) * X ^ 3 + A := by
      simp only [R, A, P, Q, L, K, hc4, hc3, map_zero, zero_mul, zero_add,
        map_neg, map_pow]
      ring
    have hAdeg : A.natDegree ≤ 2 := by
      have h1 : (Q ^ 2).natDegree ≤ 2 := (natDegree_pow_le).trans (by omega)
      have h2 : ((L * C (c 2)) * Q).natDegree ≤ 2 :=
        (natDegree_mul_le).trans (add_le_add
          ((natDegree_mul_le).trans (by rw [natDegree_C]; omega)) hQdeg1)
      have h3 : (C (c 2 ^ 2) * (C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)).natDegree ≤ 2 :=
        (natDegree_mul_le).trans (by rw [natDegree_C]; omega)
      exact (natDegree_sub_le _ _).trans (max_le
        ((natDegree_sub_le _ _).trans (max_le h1 h2)) h3)
    have h3 := hcoeff 3
    rw [hRA, coeff_add, coeff_C_mul_X_pow,
      coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < 3), add_zero] at h3
    simp only [↓reduceIte] at h3
    exact sq_eq_zero_iff.mp (neg_eq_zero.mp h3)
  have hQ0 : Q = 0 := by
    have hP0 : P = 0 := by simp [P, hc4, hc2]
    exact sq_eq_zero_iff.mp (by simpa [R, hP0] using hR0)
  have hc1 : c 1 = 0 := by
    simpa [Q, hc3] using congrArg (fun p : F[X] ↦ p.coeff 1) hQ0
  have hc0 : c 0 = 0 := by
    simpa [Q, hc3] using congrArg (fun p : F[X] ↦ p.coeff 0) hQ0
  ext i; fin_cases i <;> simp [hc0, hc1, hc2, hc3, hc4]

/-- Over an algebraically closed field, any elliptic curve has 5 affine points whose
`5 × 5` matrix `(1, x_i, y_i, x_i², x_i y_i)` has nonzero determinant. -/
public theorem exists_five_points_det_ne_zero {F : Type*} [Field F] [IsAlgClosed F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    ∃ R : Fin 5 → W.toAffine.Point, (∀ i, R i ≠ 0) ∧
      (Matrix.of fun i ↦ curveRow (R i).xCoord (R i).yCoord).det ≠ 0 := by
  let S : Set (Fin 5 → F) :=
    Set.range fun P : {P : W.toAffine.Point // P ≠ 0} ↦ curveRow P.val.xCoord P.val.yCoord
  have hspan : Submodule.span F S = ⊤ := by
    by_contra hlt
    obtain ⟨f, hf_ne, hf_ker⟩ :=
      Submodule.exists_le_ker_of_lt_top (Submodule.span F S) (lt_top_iff_ne_top.mpr hlt)
    let c : Fin 5 → F := fun j ↦ f (Pi.single j 1)
    have hf_eval : ∀ v : Fin 5 → F, f v = ∑ j : Fin 5, c j * v j := fun v ↦ by
      conv_lhs => rw [show v = ∑ j : Fin 5, v j • Pi.single j (1 : F) by
        ext k; simp [Finset.sum_apply, Pi.single_apply]]
      simp [map_sum, map_smul, c, mul_comm]
    have hc0 : c = 0 := coeff_eq_zero_of_linear_relation_on_curve W c fun x y hxy ↦ by
      have hns : W.toAffine.Nonsingular x y :=
        WeierstrassCurve.Affine.equation_iff_nonsingular.mp hxy
      let P : {P : W.toAffine.Point // P ≠ 0} := ⟨.some x y hns, by simp⟩
      have h0 : f (curveRow P.val.xCoord P.val.yCoord) = 0 :=
        hf_ker (Submodule.subset_span ⟨P, rfl⟩)
      rw [hf_eval] at h0
      simpa [P, curveRow, Fin.sum_univ_five] using h0
    apply hf_ne; ext v; simp [hf_eval, hc0]
  obtain ⟨I, hIS, hspanI, hliI⟩ := exists_linearIndependent F S
  have htopI : Submodule.span F (Set.range (fun x : I ↦ (x : Fin 5 → F))) = ⊤ := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspanI, hspan]
  let b : Module.Basis I F (Fin 5 → F) := Module.Basis.mk hliI htopI.ge
  have hcard : Nat.card I = 5 := by
    have h1 := Module.finrank_eq_nat_card_basis b
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  have _ : Finite I := Nat.finite_of_card_ne_zero (by omega)
  let eI : Fin 5 ≃ I := (Finite.equivFinOfCardEq hcard).symm
  have hchoose : ∀ i : Fin 5, ∃ P : {P : W.toAffine.Point // P ≠ 0},
      curveRow P.val.xCoord P.val.yCoord = (eI i).val := fun i ↦ hIS (eI i).property
  choose P hP using hchoose
  refine ⟨fun i ↦ (P i).val, fun i ↦ (P i).property, ?_⟩
  have hli : LinearIndependent F (fun i : Fin 5 ↦ curveRow (P i).val.xCoord (P i).val.yCoord) := by
    have : (fun i : Fin 5 ↦ curveRow (P i).val.xCoord (P i).val.yCoord) =
        (fun j : I ↦ (j : Fin 5 → F)) ∘ eI := by
      ext i j; exact congrFun (hP i) j
    rw [this]; exact hliI.comp eI eI.injective
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  apply hv_ne
  ext i
  exact Fintype.linearIndependent_iff.mp hli v (by
    ext j
    have hj := congrFun hv0 j
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj) i

/-- Cramer's-rule lifting of an integral model from 5 integral points reducing to a nonsingular
`5 × 5` matrix on `V_res`. -/
public theorem exists_integralModel_of_five_points.{u} {L' : Type u} [Field L'] [ValuativeRel L']
    [TopologicalSpace L'] [IsNonarchimedeanLocalField L']
    (V : WeierstrassCurve L') (V_res : WeierstrassCurve 𝓀[L'])
    (x y : Fin 5 → 𝒪[L'])
    (hV : ∀ i, V.toAffine.Equation (algebraMap 𝒪[L'] L' (x i)) (algebraMap 𝒪[L'] L' (y i)))
    (hVres : ∀ i, V_res.toAffine.Equation (residue 𝒪[L'] (x i)) (residue 𝒪[L'] (y i)))
    (hdet : (Matrix.of fun i ↦
      curveRow (residue 𝒪[L'] (x i)) (residue 𝒪[L'] (y i))).det ≠ 0) :
    ∃ V_int : WeierstrassCurve 𝒪[L'],
      V_int.baseChange L' = V ∧ V_int.map (residue 𝒪[L']) = V_res := by
  let M : Matrix (Fin 5) (Fin 5) 𝒪[L'] := Matrix.of fun i ↦ curveRow (x i) (y i)
  let rhs : Fin 5 → 𝒪[L'] := fun i ↦ (x i) ^ 3 - (y i) ^ 2
  have hMres : M.map (residue 𝒪[L']) =
      Matrix.of fun i ↦ curveRow (residue 𝒪[L'] (x i)) (residue 𝒪[L'] (y i)) := by
    ext i j; fin_cases j <;> simp [M, curveRow]
  have hMdet_unit : IsUnit M.det := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, RingHom.mapMatrix_apply,
      hMres]
    exact hdet
  let v : Fin 5 → 𝒪[L'] := M⁻¹ *ᵥ rhs
  have hMv : M *ᵥ v = rhs := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hMdet_unit, Matrix.one_mulVec]
  let V_int : WeierstrassCurve 𝒪[L'] :=
    { a₁ := v 4, a₂ := -v 3, a₃ := v 2, a₄ := -v 1, a₆ := -v 0 }
  have hsolve : ∀ {R : Type u} [CommRing R] (f : 𝒪[L'] →+* R) (W : WeierstrassCurve R),
      (∀ i, W.toAffine.Equation (f (x i)) (f (y i))) → V_int.map f = W := by
    intro R _ f W hW
    let vW : Fin 5 → R := ![-W.a₆, -W.a₄, W.a₃, -W.a₂, W.a₁]
    have hM_eq : M.map f *ᵥ (f ∘ v) = M.map f *ᵥ vW := by
      have h1 : M.map f *ᵥ (f ∘ v) = f ∘ rhs := by
        ext i
        simpa [Matrix.mulVec, dotProduct, map_sum, map_mul] using congrArg f (congrFun hMv i)
      rw [h1]
      ext i
      have hi := hW i
      rw [WeierstrassCurve.Affine.equation_iff] at hi
      simp only [Function.comp_apply, rhs, map_sub, map_pow, Matrix.mulVec, dotProduct,
        Matrix.map_apply, Matrix.of_apply, Fin.sum_univ_five, M, curveRow, vW,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_one, map_mul, map_pow]
      linear_combination -hi
    have hdetf : IsUnit (M.map f).det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hMdet_unit.map f
    have hveq : f ∘ v = vW := by
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetf] using
        congrArg ((M.map f)⁻¹ *ᵥ ·) hM_eq
    have h0 := congrFun hveq 0
    have h1 := congrFun hveq 1
    have h2 := congrFun hveq 2
    have h3 := congrFun hveq 3
    have h4 := congrFun hveq 4
    simp only [Function.comp_apply, vW, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2 h3 h4
    ext
    · simpa [V_int] using h4
    · simpa [V_int] using congrArg Neg.neg h3
    · simpa [V_int] using h2
    · simpa [V_int] using congrArg Neg.neg h1
    · simpa [V_int] using congrArg Neg.neg h0
  exact ⟨V_int, hsolve (algebraMap 𝒪[L'] L') V hV, hsolve (residue 𝒪[L']) V_res hVres⟩

/-! ### Unramified division fields and good-reduction coordinate compatibility -/

/-- Good reduction over `𝒪[K]` transfers to the valuation subring of `valuation K`. -/
public instance isElliptic_integralModel_valuationSubring {K : Type*} [Field K] [ValuativeRel K]
    (W : WeierstrassCurve K) [IsIntegral 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic] :
    (integralModel (valuation K).valuationSubring W).IsElliptic := by
  let e : 𝒪[K] ≃+* (valuation K).valuationSubring :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hmap : integralModel (valuation K).valuationSubring W =
      (integralModel 𝒪[K] W).map e.toRingHom := by
    have h1 := baseChange_integralModel_eq (valuation K).valuationSubring W
    have h2 := baseChange_integralModel_eq 𝒪[K] W
    ext
    · exact (congrArg WeierstrassCurve.a₁ h1).trans (congrArg WeierstrassCurve.a₁ h2).symm
    · exact (congrArg WeierstrassCurve.a₂ h1).trans (congrArg WeierstrassCurve.a₂ h2).symm
    · exact (congrArg WeierstrassCurve.a₃ h1).trans (congrArg WeierstrassCurve.a₃ h2).symm
    · exact (congrArg WeierstrassCurve.a₄ h1).trans (congrArg WeierstrassCurve.a₄ h2).symm
    · exact (congrArg WeierstrassCurve.a₆ h1).trans (congrArg WeierstrassCurve.a₆ h2).symm
  rw [hmap]
  infer_instance

/-- If `W` has good reduction over `𝒪[K]` and `(N : 𝓀[K]) ≠ 0`, then `W.divisionField N` is
unramified over `K`. -/
public theorem isUnramified_divisionField_of_goodReduction {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (W : WeierstrassCurve K)
    [W.IsElliptic] [IsIntegral 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic]
    {N : ℕ} (hNk : (N : 𝓀[K]) ≠ 0)
    [ValuativeRel (W.divisionField N)] [TopologicalSpace (W.divisionField N)]
    [IsNonarchimedeanLocalField (W.divisionField N)]
    [ValuativeExtension K (W.divisionField N)] :
    IsUnramified K (W.divisionField N) := by
  classical
  have hNK : (N : K) ≠ 0 := fun h0 ↦ hNk <| by
    have hO : (N : 𝒪[K]) = 0 := FaithfulSMul.algebraMap_injective 𝒪[K] K (by simpa using h0)
    simpa using congrArg (residue 𝒪[K]) hO
  rw [W.isUnramified_divisionField_iff_forall_mem_inertiaSubgroup hNK]
  intro σ hσ P hP
  exact WeierstrassCurve.Affine.Point.map_eq_self_of_mem_inertiaSubgroup_algebraicClosure hNk hσ
    (by rw [hP, map_zero])

/-- A point with nonzero reduction has integral coordinates reducing to the coordinates of
`Point.reductionHom`. -/
public theorem reductionHom_coords_of_ne_zero {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [DecidableEq K] [DecidableEq 𝓀[K]]
    {W : WeierstrassCurve.Affine K} [IsIntegral (valuation K).valuationSubring W]
    [(integralModel (valuation K).valuationSubring W).IsElliptic]
    {P : W.Point}
    (hred_ne : WeierstrassCurve.Affine.Point.reductionHom (valuation K) P ≠ 0) :
    P ≠ 0 ∧ valuation K P.xCoord ≤ 1 ∧ valuation K P.yCoord ≤ 1 ∧
      ∀ (hx : P.xCoord ∈ 𝒪[K]) (hy : P.yCoord ∈ 𝒪[K]),
        residue 𝒪[K] ⟨P.xCoord, hx⟩ =
          (WeierstrassCurve.Affine.Point.reductionHom (valuation K) P).xCoord ∧
        residue 𝒪[K] ⟨P.yCoord, hy⟩ =
          (WeierstrassCurve.Affine.Point.reductionHom (valuation K) P).yCoord := by
  have hnot := (WeierstrassCurve.Affine.Point.reductionHom_eq_zero_iff (valuation K) P).not.mp
    hred_ne
  push Not at hnot
  rcases hP : P with _ | ⟨x, y, hxy⟩
  · exact (hnot.1 hP).elim
  · rw [hP, WeierstrassCurve.Affine.Point.xCoord_some] at hnot
    have hy : valuation K y ≤ 1 :=
      WeierstrassCurve.Affine.valuation_y_le_one_of_valuation_x_le_one
        (valuation K) hxy.1 hnot.2
    refine ⟨by simp, by simpa using hnot.2, by simpa using hy, fun hx hy' ↦ ?_⟩
    have hns : ((integralModel (valuation K).valuationSubring W).map
        (residue (valuation K).valuationSubring)).toAffine.Nonsingular
        (residue (valuation K).valuationSubring
          ⟨x, ((valuation K).mem_valuationSubring_iff x).mpr hnot.2⟩)
        (residue (valuation K).valuationSubring
          ⟨y, ((valuation K).mem_valuationSubring_iff y).mpr hy⟩) := by
      refine WeierstrassCurve.Affine.equation_iff_nonsingular.mp ?_
      have heq := hxy.1
      rw [WeierstrassCurve.Affine.equation_iff] at heq
      have hO : (integralModel (valuation K).valuationSubring W).toAffine.Equation
          ⟨x, ((valuation K).mem_valuationSubring_iff x).mpr hnot.2⟩
          ⟨y, ((valuation K).mem_valuationSubring_iff y).mpr hy⟩ := by
        rw [WeierstrassCurve.Affine.equation_iff]
        apply FaithfulSMul.algebraMap_injective (valuation K).valuationSubring K
        have ha₁ : algebraMap (valuation K).valuationSubring K
            (integralModel (valuation K).valuationSubring W).a₁ = W.a₁ := by
          simp
        have ha₂ : algebraMap (valuation K).valuationSubring K
            (integralModel (valuation K).valuationSubring W).a₂ = W.a₂ := by
          simp
        have ha₃ : algebraMap (valuation K).valuationSubring K
            (integralModel (valuation K).valuationSubring W).a₃ = W.a₃ := by
          simp
        have ha₄ : algebraMap (valuation K).valuationSubring K
            (integralModel (valuation K).valuationSubring W).a₄ = W.a₄ := by
          simp
        have ha₆ : algebraMap (valuation K).valuationSubring K
            (integralModel (valuation K).valuationSubring W).a₆ = W.a₆ := by
          simp
        simp only [map_add, map_mul, map_pow, ha₁, ha₂, ha₃, ha₄, ha₆]
        exact heq
      exact hO.map (residue (valuation K).valuationSubring)
    have hred_eq := WeierstrassCurve.Affine.Point.reductionHom_some_of_valuation_le_one
      (valuation K) hxy hnot.2 hns
    constructor
    · conv_rhs => rw [hred_eq, WeierstrassCurve.Affine.Point.xCoord_some]
      simp only [WeierstrassCurve.Affine.Point.xCoord_some]
      rfl
    · conv_rhs => rw [hred_eq, WeierstrassCurve.Affine.Point.yCoord_some]
      simp only [WeierstrassCurve.Affine.Point.yCoord_some]
      rfl

/-- `AddEquiv.cast` between points of equal Weierstrass curves preserves `xCoord` and `yCoord`. -/
public theorem xCoord_cast_eq {F : Type*} [Field F] [DecidableEq F] {W₁ W₂ : WeierstrassCurve F}
    (h : W₁ = W₂) (P : W₁.toAffine.Point) :
    (AddEquiv.cast (M := fun E : WeierstrassCurve F ↦ E.toAffine.Point) h P).xCoord =
      P.xCoord := by
  subst h; rfl

public theorem yCoord_cast_eq {F : Type*} [Field F] [DecidableEq F] {W₁ W₂ : WeierstrassCurve F}
    (h : W₁ = W₂) (P : W₁.toAffine.Point) :
    (AddEquiv.cast (M := fun E : WeierstrassCurve F ↦ E.toAffine.Point) h P).yCoord =
      P.yCoord := by
  subst h; rfl

/-- Reduction of points at good reduction commutes with base change along a compatible extension
of local fields `K → L`. -/
public theorem reductionHom_mapAlong_eq {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [DecidableEq K] [DecidableEq 𝓀[K]]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [DecidableEq L] [DecidableEq 𝓀[L]] [Algebra K L] [ValuativeExtension K L]
    (W : WeierstrassCurve K) [IsMinimal 𝒪[K] W]
    [(integralModel 𝒪[K] W).IsElliptic]
    [IsMinimal 𝒪[L] (W⁄L)] [(integralModel 𝒪[L] (W⁄L)).IsElliptic]
    (hred : (W⁄L).reduction 𝒪[L] = (W.reduction 𝒪[K])⁄𝓀[L])
    (P : W.toAffine.Point) :
    AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[L] ↦ E.toAffine.Point) hred
      (WeierstrassCurve.Affine.Point.reductionHom (valuation L)
        (P.mapAlong (algebraMap K L) (algebraMap K L).injective)) =
    (WeierstrassCurve.Affine.Point.reductionHom (valuation K) P).mapAlong
      (algebraMap 𝓀[K] 𝓀[L]) (algebraMap 𝓀[K] 𝓀[L]).injective := by
  set eW := AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[L] ↦ E.toAffine.Point) hred
  set redK : W.toAffine.Point →+ (W.reduction 𝒪[K]).toAffine.Point :=
    WeierstrassCurve.Affine.Point.reductionHom (valuation K)
  set redL : (W⁄L).toAffine.Point →+ ((W⁄L).reduction 𝒪[L]).toAffine.Point :=
    WeierstrassCurve.Affine.Point.reductionHom (valuation L)
  have hval_le : ∀ z : K,
      valuation L (algebraMap K L z) ≤ 1 ↔ valuation K z ≤ 1 := fun z ↦ by
    rw [← map_one (valuation L), ← map_one (valuation K),
      ← Valuation.Compatible.vle_iff_le (v := valuation L),
      ← Valuation.Compatible.vle_iff_le (v := valuation K),
      ← map_one (algebraMap K L), ValuativeExtension.vle_iff_vle]
  change eW (redL (P.mapAlong (algebraMap K L) (algebraMap K L).injective)) =
    (redK P).mapAlong (algebraMap 𝓀[K] 𝓀[L]) (algebraMap 𝓀[K] 𝓀[L]).injective
  rcases eq_or_ne (redK P) 0 with hP0 | hPne
  · rw [hP0, WeierstrassCurve.Affine.Point.mapAlong_zero]
    rcases (WeierstrassCurve.Affine.Point.reductionHom_eq_zero_iff (valuation K) P).1 hP0 with
      rfl | hgt
    · have h0 : redL ((0 : W.toAffine.Point).mapAlong
          (algebraMap K L) (algebraMap K L).injective) = 0 := by
        rw [← map_zero redL]
        exact congrArg redL (WeierstrassCurve.Affine.Point.mapAlong_zero _ _)
      rw [h0, map_zero]; rfl
    · rcases P with _ | ⟨x, y, hxy⟩
      · have h0 : redL (WeierstrassCurve.Affine.Point.zero.mapAlong
            (algebraMap K L) (algebraMap K L).injective) = 0 := by
          rw [← map_zero redL]
          exact congrArg redL (WeierstrassCurve.Affine.Point.mapAlong_zero _ _)
        rw [h0, map_zero]; rfl
      · rw [WeierstrassCurve.Affine.Point.xCoord_some] at hgt
        have hgt' : 1 < valuation L (algebraMap K L x) :=
          not_le.mp ((hval_le x).not.mpr (not_le_of_gt hgt))
        set QL : (W⁄L).toAffine.Point :=
          (WeierstrassCurve.Affine.Point.some x y hxy).mapAlong
            (algebraMap K L) (algebraMap K L).injective
        have h0 : redL QL = 0 := by
          refine (WeierstrassCurve.Affine.Point.reductionHom_eq_zero_iff (valuation L) QL).2
            (Or.inr ?_)
          have hx_m : QL.xCoord = algebraMap K L x := by
            change ((WeierstrassCurve.Affine.Point.some x y hxy).mapAlong
              (algebraMap K L) (algebraMap K L).injective).xCoord = algebraMap K L x
            rw [WeierstrassCurve.Affine.Point.xCoord_mapAlong,
              WeierstrassCurve.Affine.Point.xCoord_some]
          rw [hx_m]; exact hgt'
        change eW (redL QL) = 0
        rw [h0, map_zero]
  · obtain ⟨hP_ne, hxle, hyle, hres⟩ := reductionHom_coords_of_ne_zero hPne
    have hxle' : valuation L (algebraMap K L P.xCoord) ≤ 1 := (hval_le P.xCoord).mpr hxle
    have hyle' : valuation L (algebraMap K L P.yCoord) ≤ 1 := (hval_le P.yCoord).mpr hyle
    rcases hP : P with _ | ⟨x, y, hxy⟩
    · exact (hP_ne hP).elim
    · rw [hP, WeierstrassCurve.Affine.Point.xCoord_some] at hxle hxle'
      rw [hP, WeierstrassCurve.Affine.Point.yCoord_some] at hyle hyle'
      set QL : (W⁄L).toAffine.Point :=
        (WeierstrassCurve.Affine.Point.some x y hxy).mapAlong
          (algebraMap K L) (algebraMap K L).injective
      have hmap_x : QL.xCoord = algebraMap K L x := by
        change ((WeierstrassCurve.Affine.Point.some x y hxy).mapAlong
          (algebraMap K L) (algebraMap K L).injective).xCoord = algebraMap K L x
        rw [WeierstrassCurve.Affine.Point.xCoord_mapAlong,
          WeierstrassCurve.Affine.Point.xCoord_some]
      have hmap_y : QL.yCoord = algebraMap K L y := by
        change ((WeierstrassCurve.Affine.Point.some x y hxy).mapAlong
          (algebraMap K L) (algebraMap K L).injective).yCoord = algebraMap K L y
        rw [yCoord_mapAlong, WeierstrassCurve.Affine.Point.yCoord_some]
      have hredL_ne : redL QL ≠ 0 := by
        intro h0
        rcases (WeierstrassCurve.Affine.Point.reductionHom_eq_zero_iff (valuation L) _).1 h0 with
          h1 | h1
        · change ((WeierstrassCurve.Affine.Point.some x y hxy).mapAlong
            (algebraMap K L) (algebraMap K L).injective) = 0 at h1
          simp at h1
        · exact (hmap_x ▸ h1).not_ge hxle'
      have hxK : x ∈ 𝒪[K] := (Valuation.mem_integer_iff (valuation K) _).2 hxle
      have hyK : y ∈ 𝒪[K] := (Valuation.mem_integer_iff (valuation K) _).2 hyle
      have hxL : algebraMap K L x ∈ 𝒪[L] := (Valuation.mem_integer_iff (valuation L) _).2 hxle'
      have hyL : algebraMap K L y ∈ 𝒪[L] := (Valuation.mem_integer_iff (valuation L) _).2 hyle'
      have hresK := hres
        ((Valuation.mem_integer_iff (valuation K) _).2 (by simpa [hP] using hxle))
        ((Valuation.mem_integer_iff (valuation K) _).2 (by simpa [hP] using hyle))
      have hresL := (reductionHom_coords_of_ne_zero hredL_ne).2.2.2
        ((Valuation.mem_integer_iff (valuation L) _).2 (by rw [hmap_x]; exact hxle'))
        ((Valuation.mem_integer_iff (valuation L) _).2 (by rw [hmap_y]; exact hyle'))
      rcases hLHS : eW (redL QL) with _ | ⟨x₁, y₁, h₁⟩
      · rw [← WeierstrassCurve.Affine.Point.zero_def] at hLHS
        exact (hredL_ne (eW.injective (hLHS.trans (map_zero eW).symm))).elim
      · rcases hRHS : (redK (.some x y hxy)).mapAlong
            (algebraMap 𝓀[K] 𝓀[L]) (algebraMap 𝓀[K] 𝓀[L]).injective with
            _ | ⟨x₂, y₂, h₂⟩
        · rw [← WeierstrassCurve.Affine.Point.zero_def] at hRHS
          rw [hP] at hPne
          exact (hPne (WeierstrassCurve.Affine.Point.mapAlong_injective _ _
            (hRHS.trans (WeierstrassCurve.Affine.Point.mapAlong_zero _ _).symm))).elim
        · have hx_eq : x₁ = x₂ := by
            have hl : x₁ = residue 𝒪[L] ⟨algebraMap K L x, hxL⟩ := by
              have h1 := congrArg WeierstrassCurve.Affine.Point.xCoord hLHS
              rw [WeierstrassCurve.Affine.Point.xCoord_some, xCoord_cast_eq] at h1
              rw [← h1]
              change ((WeierstrassCurve.Affine.Point.reductionHom (valuation L)) QL).xCoord = _
              rw [← hresL.1]
              exact congrArg (residue 𝒪[L]) (Subtype.ext hmap_x)
            have hr : x₂ = algebraMap 𝓀[K] 𝓀[L] (residue 𝒪[K] ⟨x, hxK⟩) := by
              have h2 := congrArg WeierstrassCurve.Affine.Point.xCoord hRHS
              rw [WeierstrassCurve.Affine.Point.xCoord_some,
                WeierstrassCurve.Affine.Point.xCoord_mapAlong] at h2
              rw [← h2, ← hP]
              exact congrArg (algebraMap 𝓀[K] 𝓀[L])
                ((hresK.1).symm.trans (congrArg (residue 𝒪[K]) (Subtype.ext (by simp [hP]))))
            rw [hl, hr, IsLocalRing.ResidueField.algebraMap_residue]; rfl
          have hy_eq : y₁ = y₂ := by
            have hl : y₁ = residue 𝒪[L] ⟨algebraMap K L y, hyL⟩ := by
              have h1 := congrArg WeierstrassCurve.Affine.Point.yCoord hLHS
              rw [WeierstrassCurve.Affine.Point.yCoord_some, yCoord_cast_eq] at h1
              rw [← h1]
              change ((WeierstrassCurve.Affine.Point.reductionHom (valuation L)) QL).yCoord = _
              rw [← hresL.2]
              exact congrArg (residue 𝒪[L]) (Subtype.ext hmap_y)
            have hr : y₂ = algebraMap 𝓀[K] 𝓀[L] (residue 𝒪[K] ⟨y, hyK⟩) := by
              have h2 := congrArg WeierstrassCurve.Affine.Point.yCoord hRHS
              rw [WeierstrassCurve.Affine.Point.yCoord_some, yCoord_mapAlong] at h2
              rw [← h2, ← hP]
              exact congrArg (algebraMap 𝓀[K] 𝓀[L])
                ((hresK.2).symm.trans (congrArg (residue 𝒪[K]) (Subtype.ext (by simp [hP]))))
            rw [hl, hr, IsLocalRing.ResidueField.algebraMap_residue]; rfl
          subst hx_eq; subst hy_eq; rfl

/-- Pointwise Vélu reduction helper: if `red : W(M) →+ Wres(𝓀[M])` is the good-reduction map
(composed with an identification `hred`), `eΦ : Φ ≃ Φ_res` matches `red` on kernel points,
and `Q ∈ W(M)` has `red Q ∉ Φ_res`, then the Vélu image `ψ_V(Q)` is affine with integral
coordinates reducing to the coordinates of `ψ_Vres(red Q)`. -/
public theorem velu_pointMap_reduction {M : Type*} [Field M] [ValuativeRel M]
    [TopologicalSpace M] [IsNonarchimedeanLocalField M] [DecidableEq M] [DecidableEq 𝓀[M]]
    {W V : WeierstrassCurve M} [W.IsElliptic] [V.IsElliptic]
    [IsMinimal 𝒪[M] W] [(integralModel 𝒪[M] W).IsElliptic]
    {Wres Vres : WeierstrassCurve 𝓀[M]} [Wres.IsElliptic] [Vres.IsElliptic]
    (hred : W.reduction 𝒪[M] = Wres)
    (Φ : AddSubgroup (W.toAffine⁄M).toAffine.Point) [Finite Φ]
    (Φ_res : AddSubgroup (Wres.toAffine⁄𝓀[M]).toAffine.Point) [Finite Φ_res]
    (eΦ : Φ ≃ Φ_res)
    (heΦ : ∀ R : Φ,
      AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[M] ↦ E.toAffine.Point) hred
        (WeierstrassCurve.Affine.Point.reductionHom (valuation M)
          ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine).symm R.val)) =
      (WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wres.toAffine).symm (eΦ R).val)
    (ψ_V : Isogeny W.toAffine V.toAffine)
    (hψV_X : ψ_V.fieldPullback V.toAffine.genericX = W.toAffine.veluX Φ)
    (hψV_Y : ψ_V.fieldPullback V.toAffine.genericY = W.toAffine.veluY Φ)
    (ψ_Vres : Isogeny Wres.toAffine Vres.toAffine)
    (hψVres_X : ψ_Vres.fieldPullback Vres.toAffine.genericX = Wres.toAffine.veluX Φ_res)
    (hψVres_Y : ψ_Vres.fieldPullback Vres.toAffine.genericY = Wres.toAffine.veluY Φ_res)
    (Q : W.toAffine.Point)
    (hQbar_not : WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wres.toAffine
      (AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[M] ↦ E.toAffine.Point) hred
        (WeierstrassCurve.Affine.Point.reductionHom (valuation M) Q)) ∉ Φ_res) :
    let Qbar := AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[M] ↦ E.toAffine.Point) hred
      (WeierstrassCurve.Affine.Point.reductionHom (valuation M) Q)
    ∃ xV yV : 𝒪[M],
      (Hom.ofIsogeny ψ_V).pointMap Q ≠ 0 ∧
      (Hom.ofIsogeny ψ_Vres).pointMap Qbar ≠ 0 ∧
      algebraMap 𝒪[M] M xV = ((Hom.ofIsogeny ψ_V).pointMap Q).xCoord ∧
      algebraMap 𝒪[M] M yV = ((Hom.ofIsogeny ψ_V).pointMap Q).yCoord ∧
      residue 𝒪[M] xV = ((Hom.ofIsogeny ψ_Vres).pointMap Qbar).xCoord ∧
      residue 𝒪[M] yV = ((Hom.ofIsogeny ψ_Vres).pointMap Qbar).yCoord := by
  let _ := Fintype.ofFinite Φ
  let _ := Fintype.ofFinite Φ_res
  set eW := AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[M] ↦ E.toAffine.Point) hred
  set red_raw : W.toAffine.Point →+ (W.reduction 𝒪[M]).toAffine.Point :=
    WeierstrassCurve.Affine.Point.reductionHom (valuation M)
  set Qbar := eW (red_raw Q)
  have hQ_not : WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine Q ∉ Φ :=
    fun hmem ↦ by
    apply hQbar_not
    have h1 := heΦ ⟨_, hmem⟩
    rw [AddEquiv.symm_apply_apply] at h1
    have h2 := congrArg (WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wres.toAffine) h1
    rw [AddEquiv.apply_symm_apply] at h2
    exact h2.symm ▸ (eΦ ⟨_, hmem⟩).property
  obtain ⟨hVQ_ne, hVQ_x, hVQ_y⟩ := pointMap_velu_coords Φ ψ_V hψV_X hψV_Y hQ_not
  obtain ⟨hVQb_ne, hVQb_x, hVQb_y⟩ :=
    pointMap_velu_coords Φ_res ψ_Vres hψVres_X hψVres_Y hQbar_not
  have hterm : ∀ R : Φ,
      valuation M (WeierstrassCurve.Affine.Point.xCoord
        (Q + (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine).symm R.val)) ≤ 1 ∧
      valuation M (WeierstrassCurve.Affine.Point.yCoord
        (Q + (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine).symm R.val)) ≤ 1 ∧
      valuation M R.val.xCoord ≤ 1 ∧
      valuation M R.val.yCoord ≤ 1 ∧
      ∀ (h1 : _ ∈ 𝒪[M]) (h2 : _ ∈ 𝒪[M])
        (h3 : R.val.xCoord ∈ 𝒪[M]) (h4 : R.val.yCoord ∈ 𝒪[M]),
        residue 𝒪[M] ⟨_, h1⟩ - residue 𝒪[M] ⟨R.val.xCoord, h3⟩ =
          WeierstrassCurve.Affine.Point.xCoord
            (Qbar + (WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wres.toAffine).symm
              (eΦ R).val) - (eΦ R).val.xCoord ∧
        residue 𝒪[M] ⟨_, h2⟩ - residue 𝒪[M] ⟨R.val.yCoord, h4⟩ =
          WeierstrassCurve.Affine.Point.yCoord
            (Qbar + (WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wres.toAffine).symm
              (eΦ R).val) - (eΦ R).val.yCoord := fun R ↦ by
    set R₀ := (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine).symm R.val
    set Rbar₀ := (WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wres.toAffine).symm (eΦ R).val
    have hR₀_red : eW (red_raw R₀) = Rbar₀ := heΦ R
    have hQR_red : eW (red_raw (Q + R₀)) = Qbar + Rbar₀ := by
      rw [map_add, map_add, hR₀_red]
    have hQR_red_ne : red_raw (Q + R₀) ≠ 0 := by
      intro h0
      apply hQbar_not
      have h1 : Qbar + Rbar₀ = 0 := by rw [← hQR_red, h0, map_zero]
      change WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wres.toAffine Qbar ∈ Φ_res
      rw [eq_neg_of_add_eq_zero_left h1, map_neg]
      simp only [Rbar₀, AddEquiv.apply_symm_apply]
      exact Φ_res.neg_mem (eΦ R).property
    obtain ⟨_, hqx, hqy, hqres⟩ := reductionHom_coords_of_ne_zero hQR_red_ne
    have hR_int : valuation M R.val.xCoord ≤ 1 ∧ valuation M R.val.yCoord ≤ 1 ∧
        ∀ (h3 : R.val.xCoord ∈ 𝒪[M]) (h4 : R.val.yCoord ∈ 𝒪[M]),
          residue 𝒪[M] ⟨R.val.xCoord, h3⟩ = (eΦ R).val.xCoord ∧
          residue 𝒪[M] ⟨R.val.yCoord, h4⟩ = (eΦ R).val.yCoord := by
      rcases eq_or_ne R.val 0 with hR0 | hRne
      · have hR₀0 : R₀ = 0 := by simp [R₀, hR0]
        have he0 : (eΦ R).val = 0 := by
          have h1 : eW (red_raw R₀) = Rbar₀ := hR₀_red
          rw [hR₀0, map_zero, map_zero] at h1
          exact (WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wres.toAffine).symm.injective
            (h1.symm.trans (map_zero _).symm)
        refine ⟨by simp [hR0], by simp [hR0], fun h3 h4 ↦ ?_⟩
        have hx0 : (⟨R.val.xCoord, h3⟩ : 𝒪[M]) = 0 := Subtype.ext (by simp [hR0])
        have hy0 : (⟨R.val.yCoord, h4⟩ : 𝒪[M]) = 0 := Subtype.ext (by simp [hR0])
        simp [hx0, hy0, he0]
      · have hRred_ne : red_raw R₀ ≠ 0 := by
          intro h0
          have hbar0 : (eΦ R).val = 0 := by
            have h1 : eW (red_raw R₀) = Rbar₀ := hR₀_red
            rw [h0, map_zero] at h1
            exact (WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wres.toAffine).symm.injective
              (h1.symm.trans (map_zero _).symm)
          have h0_eq : eΦ 0 = ⟨0, Φ_res.zero_mem⟩ := by
            apply Subtype.ext
            have h1 : eW (red_raw
                ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine).symm 0)) =
                (WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wres.toAffine).symm
                  (eΦ 0).val := heΦ 0
            simp only [map_zero] at h1
            exact (WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wres.toAffine).symm.injective
              (h1.symm.trans (map_zero _).symm)
          exact hRne (congrArg Subtype.val
            (eΦ.injective ((Subtype.ext hbar0).trans h0_eq.symm)))
        obtain ⟨_, hrx, hry, hrres⟩ := reductionHom_coords_of_ne_zero hRred_ne
        have hrx' : R.val.xCoord = R₀.xCoord := by
          symm; rw [← xCoord_equivBaseChangeSelf W.toAffine R₀, AddEquiv.apply_symm_apply]
        have hry' : R.val.yCoord = R₀.yCoord := by
          symm; rw [← yCoord_equivBaseChangeSelf W.toAffine R₀, AddEquiv.apply_symm_apply]
        refine ⟨by rwa [hrx'], by rwa [hry'], fun h3 h4 ↦ ?_⟩
        have hr := hrres (by rwa [← hrx']) (by rwa [← hry'])
        have h3eq : (⟨R.val.xCoord, h3⟩ : 𝒪[M]) = ⟨R₀.xCoord, by rwa [← hrx']⟩ :=
          Subtype.ext hrx'
        have h4eq : (⟨R.val.yCoord, h4⟩ : 𝒪[M]) = ⟨R₀.yCoord, by rwa [← hry']⟩ :=
          Subtype.ext hry'
        have hx_cast : (red_raw R₀).xCoord = (eΦ R).val.xCoord := by
          rw [← xCoord_cast_eq hred (red_raw R₀)]
          change (eW (red_raw R₀)).xCoord = (eΦ R).val.xCoord
          rw [hR₀_red]
          simp only [Rbar₀, ← xCoord_equivBaseChangeSelf Wres.toAffine,
            AddEquiv.apply_symm_apply]
        have hy_cast : (red_raw R₀).yCoord = (eΦ R).val.yCoord := by
          rw [← yCoord_cast_eq hred (red_raw R₀)]
          change (eW (red_raw R₀)).yCoord = (eΦ R).val.yCoord
          rw [hR₀_red]
          simp only [Rbar₀, ← yCoord_equivBaseChangeSelf Wres.toAffine,
            AddEquiv.apply_symm_apply]
        exact ⟨by rw [h3eq, hr.1]; exact hx_cast, by rw [h4eq, hr.2]; exact hy_cast⟩
    refine ⟨hqx, hqy, hR_int.1, hR_int.2.1, fun h1 h2 h3 h4 ↦ ?_⟩
    have hq := hqres h1 h2
    have hr := hR_int.2.2 h3 h4
    have hqx_cast : (red_raw (Q + R₀)).xCoord = (Qbar + Rbar₀).xCoord := by
      rw [← xCoord_cast_eq hred (red_raw (Q + R₀))]
      exact congrArg WeierstrassCurve.Affine.Point.xCoord hQR_red
    have hqy_cast : (red_raw (Q + R₀)).yCoord = (Qbar + Rbar₀).yCoord := by
      rw [← yCoord_cast_eq hred (red_raw (Q + R₀))]
      exact congrArg WeierstrassCurve.Affine.Point.yCoord hQR_red
    exact ⟨by rw [hq.1, hr.1]; exact congrArg (· - (eΦ R).val.xCoord) hqx_cast,
      by rw [hq.2, hr.2]; exact congrArg (· - (eΦ R).val.yCoord) hqy_cast⟩
  let sx : Φ → 𝒪[M] := fun R ↦
    ⟨_, (Valuation.mem_integer_iff (valuation M) _).2 (hterm R).1⟩ -
      ⟨_, (Valuation.mem_integer_iff (valuation M) _).2 (hterm R).2.2.1⟩
  let sy : Φ → 𝒪[M] := fun R ↦
    ⟨_, (Valuation.mem_integer_iff (valuation M) _).2 (hterm R).2.1⟩ -
      ⟨_, (Valuation.mem_integer_iff (valuation M) _).2 (hterm R).2.2.2.1⟩
  refine ⟨∑ R : Φ, sx R, ∑ R : Φ, sy R, hVQ_ne, hVQb_ne, ?_, ?_, ?_, ?_⟩
  · rw [hVQ_x, map_sum]; rfl
  · rw [hVQ_y, map_sum]; rfl
  · rw [hVQb_x, map_sum]
    refine Finset.sum_equiv eΦ (by simp) fun R _ ↦ ?_
    have hR := ((hterm R).2.2.2.2
      ((Valuation.mem_integer_iff (valuation M) _).2 (hterm R).1)
      ((Valuation.mem_integer_iff (valuation M) _).2 (hterm R).2.1)
      ((Valuation.mem_integer_iff (valuation M) _).2 (hterm R).2.2.1)
      ((Valuation.mem_integer_iff (valuation M) _).2 (hterm R).2.2.2.1)).1
    rw [map_sub]
    exact hR
  · rw [hVQb_y, map_sum]
    refine Finset.sum_equiv eΦ (by simp) fun R _ ↦ ?_
    have hR := ((hterm R).2.2.2.2
      ((Valuation.mem_integer_iff (valuation M) _).2 (hterm R).1)
      ((Valuation.mem_integer_iff (valuation M) _).2 (hterm R).2.1)
      ((Valuation.mem_integer_iff (valuation M) _).2 (hterm R).2.2.1)
      ((Valuation.mem_integer_iff (valuation M) _).2 (hterm R).2.2.2.1)).2
    rw [map_sub]
    exact hR

end TauCeti.VeluPointMap

end
