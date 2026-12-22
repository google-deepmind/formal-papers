module

public import Mathlib.Geometry.Manifold.HasGroupoid
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex

import TauCeti.AlgebraicTopology.Singular.LocalHomology.Derivative
import TauCeti.Analysis.Calculus.FDeriv.Equiv

/-!
# Homological Local Degree and Poincaré--Bohl Zero-Existence

This module develops compact-preimage homotopy invariance of the homological local degree,
open-submanifold Jacobian-sign local-index and local-degree formulas on finite-dimensional real
normed spaces, and the Poincaré--Bohl zero-existence theorem on bounded open sets, together with
positive and hypothesis-sharpness witnesses on `Fin 2 → ℝ`.

## Main declarations

* `TauCeti.HomologicalOrientation.localDegree_eq_of_homotopy_isCompact_preimage`: homotopy
  invariance of the local degree at a point `y` assuming only compactness of the homotopy fibre
  `H ⁻¹' {y}`.
* `TauCeti.HomologicalOrientation.localIndex_comap_opens_eq_sign_det`: for a continuous map on an
  open subset `Ω ⊆ E` differentiable at `x ∈ Ω` with nonzero Jacobian determinant, the local index
  with respect to the restricted orientation equals `SignType.sign f'.det`.
* `TauCeti.HomologicalOrientation.localDegree_opens_eq_of_poincareBohl`,
  `TauCeti.HomologicalOrientation.localDegree_opens_eq_sum_sign_det`: Poincaré--Bohl invariance
  and regular-fibre signed-count formula for the local degree at `0` on a bounded open subset of a
  finite-dimensional real normed space.
* `Topology.exists_eq_zero_of_poincareBohl_unique_regular`,
  `Topology.exists_eq_zero_of_poincareBohl_finite_pos_det`: Poincaré--Bohl zero-existence on bounded
  open subsets of any finite-dimensional real normed space `E`.
* `Topology.exists_eq_zero_perturbedId_ball_finTwo_real`,
  `Topology.not_exists_eq_zero_const_ball_finTwo_real`: positive and boundary-homotopy sharpness
  witnesses on `Fin 2 → ℝ`.

## References

* Sebastian Eterović, Adele Padgett, *Some equations involving the gamma function*,
  arXiv:2310.01658 (2023) (source licensed under CC BY 4.0).
-/

public section

open Bornology CategoryTheory Filter Module Set TauCeti TopologicalSpace Topology

/-! ### Homotopy invariance and open-submanifold local degree -/

namespace TauCeti.HomologicalOrientation

section CompactPreimageHomotopy

variable {M N E F : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  {n : ℕ} (o : HomologicalOrientation M E n) (o' : HomologicalOrientation N F n)
  (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)

include hF in
/-- **Compact-preimage homotopy invariance of local degree**: if `H` is a homotopy between
continuous maps `f₀, f₁ : C(M, N)` of oriented `n`-manifolds and the homotopy fibre `H ⁻¹' {y}` is
compact, then `f₀` and `f₁` have the same local degree at `y`. -/
theorem localDegree_eq_of_homotopy_isCompact_preimage {f₀ f₁ : C(M, N)} (H : f₀.Homotopy f₁)
    {y : N} (hH : IsCompact (H ⁻¹' {y})) :
    o.localDegree o' hE f₀ y = o.localDegree o' hE f₁ y := by
  set A : Set M := Prod.snd '' (H ⁻¹' {y})
  have hA : IsCompact A := hH.image continuous_snd
  have h₀ : f₀ ⁻¹' {y} ⊆ A := fun x hx ↦ ⟨(0, x), by simpa using hx, rfl⟩
  have h₁ : f₁ ⁻¹' {y} ⊆ A := fun x hx ↦ ⟨(1, x), by simpa using hx, rfl⟩
  have hdeg (g : C(M, N)) (hg : g ⁻¹' {y} ⊆ A) :
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g hg n (o.fundamentalClassOn hE hA) =
        o.localDegree o' hE g y • (o' y).val := by
    have hc : IsCompact (g ⁻¹' {y}) :=
      hA.of_isClosed_subset (isClosed_singleton.preimage g.continuous) hg
    rw [← localHomologyMap_fundamentalClassOn_preimage_singleton o o' hE g hc,
      ← o.localHomologyRestriction_fundamentalClassOn_of_subset hE hA hc hg,
      ← ModuleCat.comp_apply, localHomologyRestriction_comp_localHomologyMap]
  have hmap : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f₀ h₀ n =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f₁ h₁ n :=
    localHomologyMap_eq_of_homotopy (ModuleCat.of ℤ (ULift.{0} ℤ)) H (S := A) (T := {y})
      (fun t x hx hHx ↦ hx ⟨(t, x), hHx, rfl⟩) h₀ h₁ n
  have h := hdeg f₀ h₀
  rw [hmap, hdeg f₁ h₁] at h
  exact o'.zsmul_left_injective hF y h.symm

end CompactPreimageHomotopy

section OpenSubmanifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} (o : HomologicalOrientation E E n) (hE : finrank ℝ E = n)

include hE in
/-- **Local index at a regular point of an open submanifold**: if `Ω` is an open subset of a
finite-dimensional real normed space `E`, `fΩ : C(Ω, E)` agrees on `Ω` with `f : E → E`, and `f`
has Fréchet derivative `f'` with nonzero determinant at `x ∈ Ω`, then the local index of `fΩ` at
`x` (with respect to the restricted orientation of `Ω` and the ambient orientation `o` of `E`)
equals `SignType.sign f'.det`. -/
theorem localIndex_comap_opens_eq_sign_det {Ω : Opens E} {fΩ : C(Ω, E)} {f : E → E}
    {f' : E →L[ℝ] E} {x : Ω} (hf_eq : ∀ y : Ω, fΩ y = f y) (hf : HasFDerivAt f f' x)
    (hdet : f'.det ≠ 0) :
    (o.comap (M := Ω) Ω.isOpen.isOpenEmbedding_subtypeVal).localIndex o fΩ x =
      SignType.sign f'.det := by
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    (hf.eventually_ne (c := f x)
      ⟨_, (f'.toContinuousLinearEquivOfDetNeZero hdet).antilipschitzWith⟩))
  set U : Set E := V ∩ (Ω : Set E)
  have hUo : IsOpen U := hVo.inter Ω.isOpen
  have hxU : (x : E) ∈ U := ⟨hxV, x.property⟩
  have hUΩ : U ⊆ (Ω : Set E) := inter_subset_right
  have hUx : ∀ z ∈ U, f z = f x → z = x := fun z hz hfz ↦ by_contra fun h ↦ hV z hz.1 h hfz
  set U' : Set Ω := (Subtype.val : Ω → E) ⁻¹' U
  have hU'o : IsOpen U' := hUo.preimage continuous_subtypeVal
  have hxU' : x ∈ U' := hxU
  have hU'x : ∀ z ∈ U', fΩ z = f x.val → z = x := fun z hz hfz ↦
    Subtype.ext (hUx z hz ((hf_eq ⟨z, z.property⟩).symm.trans hfz))
  let e : U' ≃ₜ U :=
    { toFun := fun z ↦ ⟨z.val.val, z.property⟩
      invFun := fun z ↦ ⟨⟨z.val, hUΩ z.property⟩, z.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
  have hfU : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : U.domRestrict f = fun z : U ↦ fΩ ⟨z.val, hUΩ z.property⟩ := by
      funext z
      exact (hf_eq ⟨z.val, hUΩ z.property⟩).symm
    rw [hEq]
    exact fΩ.continuous.comp (continuous_subtypeVal.subtype_mk _)
  set oΩ : HomologicalOrientation Ω E n := o.comap (M := Ω) Ω.isOpen.isOpenEmbedding_subtypeVal
  rw [oΩ.localIndex_eq_iff o hE fΩ (hf_eq x) hU'o hxU' hU'x]
  have horient :
      (hU'o.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hxU'⟩ n).symm (oΩ x) =
        (e.isOpenEmbedding.localOrientationEquiv ⟨x, hxU'⟩ n).symm
          ((hUo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x.val,
            hxU⟩ n).symm (o x.val)) := by
    have hjΩ : IsOpenEmbedding (Subtype.val : Ω → E) := Ω.isOpen.isOpenEmbedding_subtypeVal
    apply (hjΩ.comp hU'o.isOpenEmbedding_subtypeVal).localOrientationEquiv ⟨x, hxU'⟩ n |>.injective
    have hlhs :
        (hjΩ.comp hU'o.isOpenEmbedding_subtypeVal).localOrientationEquiv ⟨x, hxU'⟩ n
          ((hU'o.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hxU'⟩ n).symm (oΩ x)) =
          o x.val := by
      rw [← IsOpenEmbedding.localOrientationEquiv_trans hU'o.isOpenEmbedding_subtypeVal hjΩ,
        Equiv.trans_apply, Equiv.apply_symm_apply]
      exact localOrientationEquiv_comap_apply o (M := Ω) hjΩ x
    have hrhs :
        (hUo.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding).localOrientationEquiv ⟨x, hxU'⟩ n
          ((e.isOpenEmbedding.localOrientationEquiv ⟨x, hxU'⟩ n).symm
            ((hUo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x.val,
              hxU⟩ n).symm (o x.val))) =
          o x.val := by
      rw [← IsOpenEmbedding.localOrientationEquiv_trans e.isOpenEmbedding
        hUo.isOpenEmbedding_subtypeVal, Equiv.trans_apply, Equiv.apply_symm_apply]
      exact Equiv.apply_symm_apply _ _
    exact hlhs.trans hrhs.symm
  let eC : C(U', U) := ⟨e, e.isOpenEmbedding.continuous⟩
  have hrestrict : fΩ.restrict U' =
      (⟨U.domRestrict f, hfU.domRestrict⟩ : C(U, E)).comp eC := by
    ext z
    exact hf_eq z.val
  have hpre_e : eC ⁻¹' ({⟨x.val, hxU⟩} : Set U) ⊆ ({⟨x, hxU'⟩} : Set U') := by
    intro z hz
    have hval : (eC z : E) = x.val := congrArg (Subtype.val : U → E) hz
    exact Subtype.ext (Subtype.ext hval)
  have hpre_dom : (⟨U.domRestrict f, hfU.domRestrict⟩ : C(U, E)) ⁻¹' ({f x.val} : Set E) ⊆
      ({⟨x.val, hxU⟩} : Set U) := fun z hz ↦ Subtype.ext (hUx z.val z.property hz)
  have hstep :
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (fΩ.restrict U') (S := {⟨x, hxU'⟩})
        (T := {f x.val}) (fun z hz ↦ Subtype.ext (hU'x z z.property (by simpa using hz))) n
        ((hU'o.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hxU'⟩ n).symm (oΩ x)).val =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨U.domRestrict f, hfU.domRestrict⟩ : C(U, E)) hpre_dom n
        ((hUo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x.val,
          hxU⟩ n).symm (o x.val)).val := by
    rw [horient]
    have hme := e.isOpenEmbedding.localHomologyMap_localOrientationEquiv_symm ⟨x, hxU'⟩
      ((hUo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x.val, hxU⟩ n).symm (o x.val)) hpre_e
    rw [← hme, ← ConcreteCategory.comp_apply, localHomologyMap_comp]
    simp only [hrestrict]
    rfl
  have hτ := o.localIndex_addRight hE (f x.val - x.val) x.val
  rw [o.localIndex_eq_iff o hE _ (y := f x.val) (add_sub_cancel x.val (f x.val)) hUo hxU
    (fun z _ hfz ↦ by simpa using congrArg (· - (f x.val - x.val)) hfz)] at hτ
  have e2 : ContinuousMap.restrict U (ContinuousMap.addRight (f x.val - x.val)) =
      ⟨fun y : U ↦ f x.val + (y - x.val), by fun_prop⟩ :=
    ContinuousMap.ext fun y ↦ by
      simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_addRight, ContinuousMap.coe_mk]
      abel
  simp only [e2] at hτ
  have hder := localHomologyMap_domRestrict_eq_sign_det_smul_of_hasFDerivAt
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (hUo.mem_nhds hxU) hfU hf hdet hUx n
  simp only [hstep, hder, ModuleCat.hom_zsmul]
  exact congrArg ((SignType.sign f'.det : ℤ) • ·) (hτ.trans (one_smul _ _))

/-- On a bounded open set `Ω ⊆ E`, the zero set of the straight-line homotopy between maps
continuous on `closure Ω` that never vanishes on `frontier Ω` is compact in `[0, 1] × Ω`. -/
private theorem isCompact_preimage_zero_affine_homotopy {Ω : Opens E}
    (hbdd : IsBounded (Ω : Set E)) {f g : E → E}
    (hf : ContinuousOn f (closure (Ω : Set E))) (hg : ContinuousOn g (closure (Ω : Set E)))
    (hbdry : ∀ z ∈ frontier (Ω : Set E), ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • f z + t • g z ≠ 0) :
    let fΩ : C(Ω, E) :=
      ⟨fun x : Ω ↦ f x, hf.comp_continuous continuous_subtypeVal fun x ↦ subset_closure x.property⟩
    let gΩ : C(Ω, E) :=
      ⟨fun x : Ω ↦ g x, hg.comp_continuous continuous_subtypeVal fun x ↦ subset_closure x.property⟩
    IsCompact ((ContinuousMap.Homotopy.affine fΩ gΩ) ⁻¹' {0}) := by
  intro fΩ gΩ
  have hKcl : IsCompact (closure (Ω : Set E)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have := isCompact_iff_compactSpace.mp hKcl
  let Hbar : unitInterval × closure (Ω : Set E) → E :=
    fun p ↦ (1 - (p.1 : ℝ)) • f p.2 + (p.1 : ℝ) • g p.2
  have hHbar_cont : Continuous Hbar := by
    have hfbar : Continuous (fun p : unitInterval × closure (Ω : Set E) ↦ f p.2) :=
      hf.comp_continuous (continuous_subtypeVal.comp continuous_snd) fun p ↦ p.2.property
    have hgbar : Continuous (fun p : unitInterval × closure (Ω : Set E) ↦ g p.2) :=
      hg.comp_continuous (continuous_subtypeVal.comp continuous_snd) fun p ↦ p.2.property
    have ht : Continuous (fun p : unitInterval × closure (Ω : Set E) ↦ (p.1 : ℝ)) :=
      continuous_subtypeVal.comp continuous_fst
    exact ((continuous_const.sub ht).smul hfbar).add (ht.smul hgbar)
  have hK_closed : IsClosed (Hbar ⁻¹' {0}) := isClosed_singleton.preimage hHbar_cont
  have hK_compact : IsCompact (Hbar ⁻¹' {0}) := hK_closed.isCompact
  let ι : unitInterval × Ω → unitInterval × E := Prod.map id Subtype.val
  have hι_ind : IsInducing ι := IsInducing.id.prodMap IsInducing.subtypeVal
  have himg : ι '' ((ContinuousMap.Homotopy.affine fΩ gΩ) ⁻¹' {0}) =
      (Prod.map id Subtype.val) '' (Hbar ⁻¹' {0}) := by
    ext ⟨t, z⟩
    constructor
    · rintro ⟨⟨t', x⟩, hx, hEq⟩
      have ht' : t' = t := congrArg Prod.fst hEq
      have hx' : (x : E) = z := congrArg Prod.snd hEq
      refine ⟨(t, ⟨z, hx' ▸ subset_closure x.property⟩), ?_, rfl⟩
      simp only [mem_preimage, mem_singleton_iff, Hbar, ← hx', ← ht']
      simpa [ContinuousMap.Homotopy.affine_apply, AffineMap.lineMap_apply_module, fΩ, gΩ] using hx
    · rintro ⟨⟨t', ⟨z', hz'⟩⟩, hzero, hEq⟩
      have ht' : t' = t := congrArg Prod.fst hEq
      have hzEq : z' = z := congrArg Prod.snd hEq
      subst ht'; subst hzEq
      have hzΩ : z' ∈ (Ω : Set E) := by
        by_contra hnot
        have hfr : z' ∈ frontier (Ω : Set E) := by
          rw [frontier, Ω.isOpen.interior_eq]
          exact ⟨hz', hnot⟩
        exact hbdry z' hfr t' t'.property hzero
      refine ⟨(t', ⟨z', hzΩ⟩), ?_, rfl⟩
      simpa [ContinuousMap.Homotopy.affine_apply, AffineMap.lineMap_apply_module, fΩ, gΩ, Hbar]
        using hzero
  rw [hι_ind.isCompact_iff, himg]
  exact hK_compact.image (continuous_id.prodMap continuous_subtypeVal)

include hE in
/-- **Poincaré--Bohl homotopy invariance of local degree on bounded open sets**: if `Ω ⊆ E` is a
bounded open set in a finite-dimensional real normed space and `f, g : E → E` are continuous on
`closure Ω` such that `(1 - t) • f z + t • g z ≠ 0` for all `z ∈ frontier Ω` and `t ∈ [0, 1]`,
then the restrictions of `f` and `g` to `Ω` have the same local degree at `0`. -/
theorem localDegree_opens_eq_of_poincareBohl {Ω : Opens E} (hbdd : IsBounded (Ω : Set E))
    {f g : E → E} (hf : ContinuousOn f (closure (Ω : Set E)))
    (hg : ContinuousOn g (closure (Ω : Set E)))
    (hbdry : ∀ z ∈ frontier (Ω : Set E), ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • f z + t • g z ≠ 0) :
    let fΩ : C(Ω, E) :=
      ⟨fun x : Ω ↦ f x, hf.comp_continuous continuous_subtypeVal fun x ↦ subset_closure x.property⟩
    let gΩ : C(Ω, E) :=
      ⟨fun x : Ω ↦ g x, hg.comp_continuous continuous_subtypeVal fun x ↦ subset_closure x.property⟩
    (o.comap (M := Ω) Ω.isOpen.isOpenEmbedding_subtypeVal).localDegree o hE fΩ 0 =
      (o.comap (M := Ω) Ω.isOpen.isOpenEmbedding_subtypeVal).localDegree o hE gΩ 0 := by
  intro fΩ gΩ
  exact (o.comap (M := Ω)
    Ω.isOpen.isOpenEmbedding_subtypeVal).localDegree_eq_of_homotopy_isCompact_preimage
    o hE hE (ContinuousMap.Homotopy.affine fΩ gΩ)
    (isCompact_preimage_zero_affine_homotopy hbdd hf hg hbdry)

include hE in
/-- **Regular-fibre local degree formula on a bounded open set**: if `Ω ⊆ E` is bounded open,
`f : E → E` is continuous on `closure Ω`, `f` has no zeros on `frontier Ω`, and at every zero
`x ∈ f ⁻¹' {0} ∩ Ω` the map `f` has a Fréchet derivative `f' x` with nonzero determinant, then
the zero fibre in `Ω` is finite and the local degree at `0` equals the sum of
`SignType.sign (f' x).det` over that fibre. -/
theorem localDegree_opens_eq_sum_sign_det {Ω : Opens E} (hbdd : IsBounded (Ω : Set E))
    {f : E → E} {f' : E → E →L[ℝ] E} (hf : ContinuousOn f (closure (Ω : Set E)))
    (hbdry : ∀ z ∈ frontier (Ω : Set E), f z ≠ 0)
    (hderiv : ∀ x ∈ f ⁻¹' {0} ∩ (Ω : Set E), HasFDerivAt f (f' x) x)
    (hdet : ∀ x ∈ f ⁻¹' {0} ∩ (Ω : Set E), (f' x).det ≠ 0) :
    let fΩ : C(Ω, E) :=
      ⟨fun x : Ω ↦ f x, hf.comp_continuous continuous_subtypeVal fun x ↦ subset_closure x.property⟩
    ∃ hfin : (fΩ ⁻¹' {0}).Finite,
      (o.comap (M := Ω) Ω.isOpen.isOpenEmbedding_subtypeVal).localDegree o hE fΩ 0 =
        ∑ x ∈ hfin.toFinset, (SignType.sign (f' x.val).det : ℤ) := by
  intro fΩ
  have hH : IsCompact ((ContinuousMap.Homotopy.affine fΩ fΩ) ⁻¹' {0}) :=
    isCompact_preimage_zero_affine_homotopy hbdd hf hf fun z hz t _ ↦ by
      have hlin : (1 - t) • f z + t • f z = f z := by module
      rw [hlin]
      exact hbdry z hz
  have hf_comp : IsCompact (fΩ ⁻¹' {0}) := by
    have hsub : fΩ ⁻¹' {0} ⊆ Prod.snd '' ((ContinuousMap.Homotopy.affine fΩ fΩ) ⁻¹' {0}) :=
      fun x hx ↦ ⟨(0, x), by simpa using hx, rfl⟩
    exact (hH.image continuous_snd).of_isClosed_subset
      (isClosed_singleton.preimage fΩ.continuous) hsub
  have hdisc : IsDiscrete (fΩ ⁻¹' {0}) := by
    rw [isDiscrete_iff_nhdsNE]
    intro x hx
    have hxE : (x : E) ∈ f ⁻¹' {0} ∩ (Ω : Set E) := ⟨hx, x.property⟩
    have hne : ∀ᶠ y in 𝓝[≠] (x : E), f y ≠ f x :=
      (hderiv x hxE).eventually_ne
        ⟨_, ((f' x).toContinuousLinearEquivOfDetNeZero (hdet x hxE)).antilipschitzWith⟩
    have hfx0 : f x = 0 := hx
    rw [hfx0] at hne
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hne)
    rw [inf_principal_eq_bot]
    refine eventually_nhdsWithin_iff.2 (eventually_of_mem
      ((hUo.preimage continuous_subtypeVal).mem_nhds hxU) fun y hy hyx hfy ↦ ?_)
    exact hU y hy (fun hval ↦ hyx (Subtype.ext hval)) hfy
  have hfin : (fΩ ⁻¹' {0}).Finite := hf_comp.finite hdisc
  refine ⟨hfin, ?_⟩
  rw [(o.comap (M := Ω) Ω.isOpen.isOpenEmbedding_subtypeVal).localDegree_eq_sum_localIndex
    o hE hE fΩ hfin]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxE : (x : E) ∈ f ⁻¹' {0} ∩ (Ω : Set E) := ⟨hfin.mem_toFinset.1 hx, x.property⟩
  exact o.localIndex_comap_opens_eq_sign_det hE (fun _ ↦ rfl) (hderiv x hxE) (hdet x hxE)

end OpenSubmanifold

end TauCeti.HomologicalOrientation

/-! ### Poincaré--Bohl zero-existence on finite-dimensional real normed spaces -/

namespace Topology

private theorem exists_eq_zero_of_poincareBohl_unique_regular_type0
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) (hbdd : IsBounded Ω) {f g : E → E} {f' : E →L[ℝ] E} {x₀ : E}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hbdry : ∀ z ∈ frontier Ω, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • f z + t • g z ≠ 0)
    (hx₀ : x₀ ∈ Ω) (hf0 : f x₀ = 0) (huniq : ∀ x ∈ Ω, f x = 0 → x = x₀)
    (hderiv : HasFDerivAt f f' x₀) (hdet : f'.det ≠ 0) :
    ∃ w ∈ Ω, g w = 0 := by
  obtain ⟨o⟩ := TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := E) (E := E) (d := finrank ℝ E) rfl
  let U : Opens E := ⟨Ω, hΩ⟩
  let fU : C(U, E) :=
    ⟨fun x : U ↦ f x, hf.comp_continuous continuous_subtypeVal fun x ↦ subset_closure x.property⟩
  let gU : C(U, E) :=
    ⟨fun x : U ↦ g x, hg.comp_continuous continuous_subtypeVal fun x ↦ subset_closure x.property⟩
  have hdeg_eq :
      (o.comap (M := U) U.isOpen.isOpenEmbedding_subtypeVal).localDegree o rfl fU 0 =
        (o.comap (M := U) U.isOpen.isOpenEmbedding_subtypeVal).localDegree o rfl gU 0 :=
    o.localDegree_opens_eq_of_poincareBohl rfl (Ω := U) hbdd hf hg hbdry
  have hfib : fU ⁻¹' {0} = {⟨x₀, hx₀⟩} := by
    ext x
    constructor
    · intro hx
      exact Subtype.ext (huniq x x.property hx)
    · intro hx
      have hEq : (x : E) = x₀ := congrArg Subtype.val hx
      simp [fU, hEq, hf0]
  have hf_deg :
      (o.comap (M := U) U.isOpen.isOpenEmbedding_subtypeVal).localDegree o rfl fU 0 =
        SignType.sign f'.det := by
    rw [(o.comap (M := U) U.isOpen.isOpenEmbedding_subtypeVal).localDegree_eq_localIndex
      o rfl rfl fU hfib]
    exact o.localIndex_comap_opens_eq_sign_det rfl (fun _ ↦ rfl) hderiv hdet
  have hsign_ne : (SignType.sign f'.det : ℤ) ≠ 0 := by
    rcases lt_or_gt_of_ne hdet with hlt | hgt
    · simp [hlt]
    · simp [hgt]
  have hg_ne :
      (o.comap (M := U) U.isOpen.isOpenEmbedding_subtypeVal).localDegree o rfl gU 0 ≠ 0 := by
    rw [← hdeg_eq, hf_deg]
    exact hsign_ne
  by_contra hno
  push Not at hno
  have hnotMem : (0 : E) ∉ range gU := fun ⟨w, hw⟩ ↦ hno w w.property hw
  exact hg_ne ((o.comap (M := U)
    U.isOpen.isOpenEmbedding_subtypeVal).localDegree_eq_zero_of_notMem_range o rfl rfl gU hnotMem)

private theorem exists_eq_zero_of_poincareBohl_finite_pos_det_type0
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) (hbdd : IsBounded Ω) {f g : E → E} {f' : E → E →L[ℝ] E}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hbdry : ∀ z ∈ frontier Ω, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • f z + t • g z ≠ 0)
    (hne : (f ⁻¹' {0} ∩ Ω).Nonempty)
    (hderiv : ∀ x ∈ f ⁻¹' {0} ∩ Ω, HasFDerivAt f (f' x) x)
    (hdet : ∀ x ∈ f ⁻¹' {0} ∩ Ω, 0 < (f' x).det) :
    ∃ w ∈ Ω, g w = 0 := by
  obtain ⟨o⟩ := TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := E) (E := E) (d := finrank ℝ E) rfl
  let U : Opens E := ⟨Ω, hΩ⟩
  let fU : C(U, E) :=
    ⟨fun x : U ↦ f x, hf.comp_continuous continuous_subtypeVal fun x ↦ subset_closure x.property⟩
  let gU : C(U, E) :=
    ⟨fun x : U ↦ g x, hg.comp_continuous continuous_subtypeVal fun x ↦ subset_closure x.property⟩
  have hdeg_eq :
      (o.comap (M := U) U.isOpen.isOpenEmbedding_subtypeVal).localDegree o rfl fU 0 =
        (o.comap (M := U) U.isOpen.isOpenEmbedding_subtypeVal).localDegree o rfl gU 0 :=
    o.localDegree_opens_eq_of_poincareBohl rfl (Ω := U) hbdd hf hg hbdry
  have hbdry_f : ∀ z ∈ frontier Ω, f z ≠ 0 := fun z hz ↦ by
    simpa using hbdry z hz 0 ⟨le_refl 0, zero_le_one⟩
  obtain ⟨hfin, hsum⟩ := o.localDegree_opens_eq_sum_sign_det rfl (Ω := U) hbdd hf hbdry_f hderiv
    (fun x hx ↦ (hdet x hx).ne')
  have hsum_pos : 0 < ∑ x ∈ hfin.toFinset, (SignType.sign (f' x.val).det : ℤ) := by
    have hterms : ∑ x ∈ hfin.toFinset, (SignType.sign (f' x.val).det : ℤ) =
        ∑ _x ∈ hfin.toFinset, (1 : ℤ) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxE : (x : E) ∈ f ⁻¹' {0} ∩ Ω := ⟨hfin.mem_toFinset.1 hx, x.property⟩
      simp [hdet x hxE]
    rw [hterms, Finset.sum_const, nsmul_eq_mul, mul_one]
    obtain ⟨x₀, hx₀f, hx₀Ω⟩ := hne
    have hmem : (⟨x₀, hx₀Ω⟩ : U) ∈ hfin.toFinset := hfin.mem_toFinset.2 hx₀f
    exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, hmem⟩)
  have hg_ne :
      (o.comap (M := U) U.isOpen.isOpenEmbedding_subtypeVal).localDegree o rfl gU 0 ≠ 0 := by
    rw [← hdeg_eq, hsum]
    exact hsum_pos.ne'
  by_contra hno
  push Not at hno
  have hnotMem : (0 : E) ∉ range gU := fun ⟨w, hw⟩ ↦ hno w w.property hw
  exact hg_ne ((o.comap (M := U)
    U.isOpen.isOpenEmbedding_subtypeVal).localDegree_eq_zero_of_notMem_range o rfl rfl gU hnotMem)

private theorem det_conj_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (L : E →L[ℝ] E) :
    ((e : E →L[ℝ] F).comp (L.comp (e.symm : F →L[ℝ] E))).det = L.det := by
  change LinearMap.det (e.toLinearEquiv.conj (L : E →ₗ[ℝ] E)) = LinearMap.det (L : E →ₗ[ℝ] E)
  exact LinearMap.det_conj (L : E →ₗ[ℝ] E) e.toLinearEquiv

private theorem continuousOn_conj_equiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {Ω : Set E} {f : E → E}
    (hf : ContinuousOn f (closure Ω)) :
    ContinuousOn (fun y ↦ e (f (e.symm y))) (closure (e '' Ω)) := by
  have hcl : closure (e '' Ω) = e '' closure Ω := (e.toHomeomorph.image_closure Ω).symm
  rw [hcl]
  refine e.continuous.comp_continuousOn (hf.comp e.symm.continuous.continuousOn ?_)
  rintro _ ⟨z, hz, rfl⟩
  simpa using hz

private theorem poincareBohl_conj_equiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {Ω : Set E} {f g : E → E}
    (hbdry : ∀ z ∈ frontier Ω, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • f z + t • g z ≠ 0) :
    ∀ z ∈ frontier (e '' Ω), ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • e (f (e.symm z)) + t • e (g (e.symm z)) ≠ 0 := by
  have hfr : frontier (e '' Ω) = e '' frontier Ω := (e.toHomeomorph.image_frontier Ω).symm
  rw [hfr]
  rintro _ ⟨z, hz, rfl⟩ t ht hzero
  have hlin : (1 - t) • e (f (e.symm (e z))) + t • e (g (e.symm (e z))) =
      e ((1 - t) • f z + t • g z) := by
    simp [map_add, map_smul]
  rw [hlin, map_eq_zero_iff e e.injective] at hzero
  exact hbdry z hz t ht hzero

/-- **Poincaré--Bohl zero-existence theorem (unique regular zero)**: let `Ω` be a bounded open
subset of a finite-dimensional real normed space `E`, and let `f, g : E → E` be continuous on
`closure Ω` such that `(1 - t) • f z + t • g z ≠ 0` for all `z ∈ frontier Ω` and `t ∈ [0, 1]`. If
`f` has a unique zero `x₀ ∈ Ω` at which `f` has Fréchet derivative `f'` with `f'.det ≠ 0`, then
`g` has a zero in `Ω`. -/
theorem exists_eq_zero_of_poincareBohl_unique_regular
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) (hbdd : IsBounded Ω) {f g : E → E} {f' : E →L[ℝ] E} {x₀ : E}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hbdry : ∀ z ∈ frontier Ω, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • f z + t • g z ≠ 0)
    (hx₀ : x₀ ∈ Ω) (hf0 : f x₀ = 0) (huniq : ∀ x ∈ Ω, f x = 0 → x = x₀)
    (hderiv : HasFDerivAt f f' x₀) (hdet : f'.det ≠ 0) :
    ∃ w ∈ Ω, g w = 0 := by
  let e : E ≃L[ℝ] (Fin (finrank ℝ E) → ℝ) := (finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have hΩ' : IsOpen (e '' Ω) := e.toHomeomorph.isOpenMap Ω hΩ
  have hderiv₁ : HasFDerivAt (fun y ↦ e (f (e.symm y)))
      (e.toContinuousLinearMap.comp (f'.comp e.symm.toContinuousLinearMap)) (e x₀) := by
    have hd0 : HasFDerivAt f f' (e.symm (e x₀)) := by simpa using hderiv
    exact e.toContinuousLinearMap.hasFDerivAt.comp (e x₀)
      (hd0.comp (e x₀) e.symm.toContinuousLinearMap.hasFDerivAt)
  obtain ⟨_, ⟨w, hwΩ, rfl⟩, hgw⟩ := exists_eq_zero_of_poincareBohl_unique_regular_type0
    hΩ' (e.toContinuousLinearMap.lipschitzWith.isBounded_image hbdd)
    (continuousOn_conj_equiv e hf) (continuousOn_conj_equiv e hg) (poincareBohl_conj_equiv e hbdry)
    ⟨x₀, hx₀, rfl⟩ (by simp [hf0])
    (by
      rintro _ ⟨x, hxΩ, rfl⟩ hfx
      simp only [ContinuousLinearEquiv.symm_apply_apply, map_eq_zero_iff e e.injective] at hfx
      exact congrArg e (huniq x hxΩ hfx))
    hderiv₁ (by rw [det_conj_clm]; exact hdet)
  exact ⟨w, hwΩ, by simpa using hgw⟩

/-- **Poincaré--Bohl zero-existence theorem (positive-Jacobian zeros)**: let `Ω` be a bounded open
subset of a finite-dimensional real normed space `E`, and let `f, g : E → E` be continuous on
`closure Ω` such that `(1 - t) • f z + t • g z ≠ 0` for all `z ∈ frontier Ω` and `t ∈ [0, 1]`. If
`f` has at least one zero in `Ω` and every zero `x ∈ f ⁻¹' {0} ∩ Ω` has a Fréchet derivative
`f' x` with strictly positive determinant, then `g` has a zero in `Ω`. -/
theorem exists_eq_zero_of_poincareBohl_finite_pos_det
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) (hbdd : IsBounded Ω) {f g : E → E} {f' : E → E →L[ℝ] E}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hbdry : ∀ z ∈ frontier Ω, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • f z + t • g z ≠ 0)
    (hne : (f ⁻¹' {0} ∩ Ω).Nonempty)
    (hderiv : ∀ x ∈ f ⁻¹' {0} ∩ Ω, HasFDerivAt f (f' x) x)
    (hdet : ∀ x ∈ f ⁻¹' {0} ∩ Ω, 0 < (f' x).det) :
    ∃ w ∈ Ω, g w = 0 := by
  let e : E ≃L[ℝ] (Fin (finrank ℝ E) → ℝ) := (finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let f₁ : (Fin (finrank ℝ E) → ℝ) → (Fin (finrank ℝ E) → ℝ) := fun y ↦ e (f (e.symm y))
  have hΩ' : IsOpen (e '' Ω) := e.toHomeomorph.isOpenMap Ω hΩ
  have hmem_back : ∀ y ∈ f₁ ⁻¹' {0} ∩ (e '' Ω), e.symm y ∈ f ⁻¹' {0} ∩ Ω := by
    rintro _ ⟨hyf, ⟨x, hxΩ, rfl⟩⟩
    simp only [mem_preimage, mem_singleton_iff, f₁, ContinuousLinearEquiv.symm_apply_apply,
      map_eq_zero_iff e e.injective] at hyf
    simpa using And.intro hyf hxΩ
  obtain ⟨_, ⟨w, hwΩ, rfl⟩, hgw⟩ := exists_eq_zero_of_poincareBohl_finite_pos_det_type0
    hΩ' (e.toContinuousLinearMap.lipschitzWith.isBounded_image hbdd)
    (continuousOn_conj_equiv e hf) (continuousOn_conj_equiv e hg) (poincareBohl_conj_equiv e hbdry)
    (by
      obtain ⟨x₀, hx₀f, hx₀Ω⟩ := hne
      exact ⟨e x₀, by simp [show f x₀ = 0 from hx₀f], ⟨x₀, hx₀Ω, rfl⟩⟩)
    (fun y hy ↦ e.toContinuousLinearMap.hasFDerivAt.comp y
      ((hderiv (e.symm y) (hmem_back y hy)).comp y e.symm.toContinuousLinearMap.hasFDerivAt))
    (fun y hy ↦ by rw [det_conj_clm]; exact hdet (e.symm y) (hmem_back y hy))
  exact ⟨w, hwΩ, by simpa using hgw⟩

/-- **Positive witness on `Fin 2 → ℝ`**: on the open unit ball `Ω = Metric.ball 0 1` in
`Fin 2 → ℝ`, the coupled nonlinear perturbation `g x i = x i + (1 / 4) * x (i + 1) ^ 2 + 1 / 4` of
the identity satisfies `g 0 ≠ 0` and vanishes at some `w ∈ Ω`. -/
theorem exists_eq_zero_perturbedId_ball_finTwo_real :
    let Ω : Set (Fin 2 → ℝ) := Metric.ball 0 1
    let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦ x i + (1 / 4) * x (i + 1) ^ 2 + 1 / 4
    g 0 ≠ 0 ∧ ∃ w ∈ Ω, g w = 0 := by
  intro Ω g
  refine ⟨fun h0 ↦ by have h := congrFun h0 0; norm_num [g] at h, ?_⟩
  refine exists_eq_zero_of_poincareBohl_unique_regular Metric.isOpen_ball Metric.isBounded_ball
    continuous_id.continuousOn (by fun_prop) ?_ (Metric.mem_ball_self zero_lt_one) rfl
    (fun _ _ hx ↦ hx) (hasFDerivAt_id 0)
    (by rw [ContinuousLinearMap.det]; exact LinearMap.det_id.trans_ne one_ne_zero)
  intro z hz t ht hzero
  have hz_le : ‖z‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using Metric.closure_ball_subset_closedBall hz.1
  have hz_ge : ¬ ‖z‖ < 1 := by
    simpa [Ω, Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_zero_right] using hz.2
  have hex : ∃ k : Fin 2, 1 ≤ ‖z k‖ := by
    by_contra! hlt
    exact hz_ge ((pi_norm_lt_iff zero_lt_one).2 hlt)
  obtain ⟨k, hk⟩ := hex
  have hcoord : (1 - t) * z k + t * (z k + (1 / 4) * z (k + 1) ^ 2 + 1 / 4) = 0 := by
    simpa [g] using congrFun hzero k
  have hsq : z (k + 1) ^ 2 ≤ 1 := by
    have hj : |z (k + 1)| ≤ 1 :=
      (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm z _).trans hz_le)
    nlinarith [abs_le.mp hj]
  have hk_abs : 1 ≤ |z k| := (Real.norm_eq_abs (z k)) ▸ hk
  rcases le_or_gt 0 (z k) with hpos | hneg
  · rw [abs_of_nonneg hpos] at hk_abs
    nlinarith [ht.1, ht.2, sq_nonneg (z (k + 1))]
  · rw [abs_of_neg hneg] at hk_abs
    nlinarith [ht.1, ht.2, sq_nonneg (z (k + 1))]

/-- **Sharpness witness on `Fin 2 → ℝ`**: on the open unit ball `Ω = Metric.ball 0 1` in
`Fin 2 → ℝ`, `f = id` (which has unique regular zero `0 ∈ Ω`) and the constant map
`g = fun _ _ ↦ 1` both avoid `0` on `frontier Ω`, yet `g` has no zero in `Ω` (the segment condition
`(1 - t) • f z + t • g z ≠ 0` fails at `z = fun _ ↦ -1 ∈ frontier Ω` and `t = 1 / 2`). -/
theorem not_exists_eq_zero_const_ball_finTwo_real :
    let Ω : Set (Fin 2 → ℝ) := Metric.ball 0 1
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := id
    let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ _ ↦ 1
    (∀ z ∈ frontier Ω, f z ≠ 0 ∧ g z ≠ 0) ∧ ¬ ∃ w ∈ Ω, g w = 0 := by
  intro Ω f g
  refine ⟨fun z hz ↦ ⟨fun h0 ↦ ?_, fun h0 ↦ one_ne_zero (congrFun h0 0)⟩, fun ⟨w, _, hw⟩ ↦
    one_ne_zero (congrFun hw 0)⟩
  exact hz.2 (by simp [Ω, Metric.isOpen_ball.interior_eq, show z = 0 from h0])

end Topology
