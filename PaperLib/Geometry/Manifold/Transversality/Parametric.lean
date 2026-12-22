module

public import PaperLib.Geometry.Manifold.Transversality.Basic

import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Parametric Transversality Infrastructure, Local Submanifold Thickening, and Projection Criticality

This module builds the Layer 3 parametric transversality infrastructure on open subsets
`U : TopologicalSpace.Opens (X × A)` of products of finite-dimensional boundaryless `C^r` real
manifolds (`1 ≤ r`):

1. **Open-domain parametric slices**: given `U : Opens (X × A)` and `F : U → Y`, we define the
   parameter-slice domain `Manifold.parametricSliceOpens U a : Opens X`, the projected parameter
   open set `Manifold.parametricSndOpens U : Opens A`, and the slice map
   `Manifold.parametricSliceMap F a : parametricSliceOpens U a → Y`, together with their `C^r`
   regularity (`ContMDiff.parametricSliceMap`) and differential evaluation
   (`Manifold.mfderiv_parametricSliceMap_apply`).
2. **Slice defect inequality**: at every differentiability point `u : U` of `F`, the joint
   transversality defect is bounded above by the slice transversality defect
   (`Manifold.transversalityDefectAt_le_parametricSliceMap`).
3. **Local submanifold thickening lemma**: near any point `u₀ : U` with `F u₀ ∈ Z` and joint
   transversality defect `ρ`, there exist an open neighborhood `U' : Opens U` of `u₀` and a
   `(d + ρ)`-dimensional `C^r` embedded submanifold `Z' ⊆ Y` containing `F '' U' ∩ Z` to which
   `F|_{U'}` is transverse, while reducing every slice defect by at most `ρ`
   (`Manifold.exists_local_thickening_submanifold`).
4. **Critical point equivalence on transverse preimages**: on the transverse preimage
   `B = F' ⁻¹' Z' ⊆ U'` equipped with a `C^r` smooth-embedding manifold structure of dimension
   `finrank ℝ (E_X × E_A) + d' - finrank ℝ E_Y`, a point `b : B` is a critical point of the
   parameter projection `b ↦ b.1.1.1.2` if and only if the slice map `parametricSliceMap F a` fails
   to be transverse to `Z'` at `b` (`Manifold.isRegularPoint_snd_on_preimage_iff`,
   `Manifold.not_isRegularPoint_snd_on_preimage_iff`).

## Main declarations

- `Manifold.parametricSliceOpens`, `Manifold.parametricSliceOpens_def`,
  `Manifold.mem_parametricSliceOpens`.
- `Manifold.parametricSndOpens`, `Manifold.parametricSndOpens_def`,
  `Manifold.mem_parametricSndOpens`, `Manifold.snd_mem_parametricSndOpens`.
- `Manifold.parametricSliceMap`, `Manifold.parametricSliceMap_def`,
  `Manifold.parametricSliceMap_apply`, `ContMDiff.parametricSliceMap`,
  `Manifold.mfderiv_parametricSliceMap_apply`.
- `Manifold.IsTransverseToSubmanifoldAt.of_parametricSliceMap`,
  `Manifold.transversalityDefectAt_le_parametricSliceMap`.
- `Manifold.exists_local_thickening_submanifold`.
- `Manifold.isRegularPoint_snd_on_preimage_iff`,
  `Manifold.not_isRegularPoint_snd_on_preimage_iff`.
- `Manifold.transversalityDefectAt_add_sq_witness`.
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

namespace Manifold

/-! ### Open-domain parametric slices -/

section ParametricSlices

variable {X A Y : Type*} [TopologicalSpace X] [TopologicalSpace A]

/-- The open slice `{x : X | (x, a) ∈ U}` of an open subset `U ⊆ X × A` at parameter `a : A`. -/
@[expose] def parametricSliceOpens (U : TopologicalSpace.Opens (X × A)) (a : A) :
    TopologicalSpace.Opens X where
  carrier := {x : X | (x, a) ∈ U}
  is_open' := U.is_open'.preimage (continuous_id.prodMk continuous_const)

/-- Defining carrier formula for `Manifold.parametricSliceOpens`. -/
theorem parametricSliceOpens_def (U : TopologicalSpace.Opens (X × A)) (a : A) :
    (parametricSliceOpens U a : Set X) = {x : X | (x, a) ∈ U} := by
  rfl

/-- Membership characterization for `Manifold.parametricSliceOpens`. -/
@[simp]
theorem mem_parametricSliceOpens {U : TopologicalSpace.Opens (X × A)} {a : A} {x : X} :
    x ∈ parametricSliceOpens U a ↔ (x, a) ∈ U :=
  Iff.rfl

/-- The open image `Prod.snd '' U` of an open subset `U ⊆ X × A` in the parameter space `A`. -/
@[expose] def parametricSndOpens (U : TopologicalSpace.Opens (X × A)) :
    TopologicalSpace.Opens A where
  carrier := Prod.snd '' (U : Set (X × A))
  is_open' := isOpenMap_snd _ U.is_open'

/-- Defining carrier formula for `Manifold.parametricSndOpens`. -/
theorem parametricSndOpens_def (U : TopologicalSpace.Opens (X × A)) :
    (parametricSndOpens U : Set A) = Prod.snd '' (U : Set (X × A)) := by
  rfl

/-- Membership characterization for `Manifold.parametricSndOpens`. -/
@[simp]
theorem mem_parametricSndOpens {U : TopologicalSpace.Opens (X × A)} {a : A} :
    a ∈ parametricSndOpens U ↔ ∃ x : X, (x, a) ∈ U := by
  simp only [parametricSndOpens, TopologicalSpace.Opens.mem_mk, mem_image, Prod.exists,
    exists_eq_right, SetLike.mem_coe]

/-- The parameter coordinate of any point `u : U` belongs to `Manifold.parametricSndOpens U`. -/
theorem snd_mem_parametricSndOpens {U : TopologicalSpace.Opens (X × A)} (u : U) :
    u.val.2 ∈ parametricSndOpens U :=
  mem_parametricSndOpens.2 ⟨u.val.1, u.property⟩

/-- The slice map `x ↦ F (x, a)` associated to `F : U → Y` at parameter `a : A`. -/
@[expose] def parametricSliceMap {U : TopologicalSpace.Opens (X × A)} (F : U → Y) (a : A) :
    parametricSliceOpens U a → Y :=
  fun x ↦ F ⟨(x.val, a), x.property⟩

/-- Defining formula for `Manifold.parametricSliceMap`. -/
theorem parametricSliceMap_def {U : TopologicalSpace.Opens (X × A)} (F : U → Y) (a : A) :
    parametricSliceMap F a = fun x ↦ F ⟨(x.val, a), x.property⟩ := by
  rfl

/-- Evaluation of `Manifold.parametricSliceMap`. -/
@[simp]
theorem parametricSliceMap_apply {U : TopologicalSpace.Opens (X × A)} (F : U → Y) (a : A)
    (x : parametricSliceOpens U a) :
    parametricSliceMap F a x = F ⟨(x.val, a), x.property⟩ :=
  rfl

end ParametricSlices

/-! ### Regularity, differentials, and slice defect inequality -/

section SliceCalculus

variable {E_X H_X X E_A H_A A E_Y H_Y Y : Type*}
  [NormedAddCommGroup E_X] [NormedSpace ℝ E_X]
  [TopologicalSpace H_X] {I_X : ModelWithCorners ℝ E_X H_X}
  [TopologicalSpace X] [ChartedSpace H_X X]
  [NormedAddCommGroup E_A] [NormedSpace ℝ E_A]
  [TopologicalSpace H_A] {I_A : ModelWithCorners ℝ E_A H_A}
  [TopologicalSpace A] [ChartedSpace H_A A]
  [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y]
  [TopologicalSpace H_Y] {J : ModelWithCorners ℝ E_Y H_Y}
  [TopologicalSpace Y] [ChartedSpace H_Y Y]

/-- The slice embedding `x ↦ ⟨(x.1, a), x.2⟩` from `parametricSliceOpens U a` into `U`. -/
private def sliceInclusion (U : TopologicalSpace.Opens (X × A)) (a : A) :
    parametricSliceOpens U a → U :=
  fun x ↦ ⟨(x.val, a), x.property⟩

private theorem contMDiff_sliceInclusion {r : ℕ∞ω} (U : TopologicalSpace.Opens (X × A)) (a : A) :
    ContMDiff I_X (I_X.prod I_A) r (sliceInclusion U a) :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff U (sliceInclusion U a)).1
    (contMDiff_subtypeVal.prodMk contMDiff_const)

private theorem mfderiv_sliceInclusion_apply (U : TopologicalSpace.Opens (X × A)) (a : A)
    (x : parametricSliceOpens U a) (v : TangentSpace I_X x) :
    mfderiv I_X (I_X.prod I_A) (sliceInclusion U a) x v = (v, (0 : TangentSpace I_A a)) := by
  have h1 : mfderiv I_X (I_X.prod I_A) ((Subtype.val : U → X × A) ∘ sliceInclusion U a) x v =
      mfderiv I_X (I_X.prod I_A) (sliceInclusion U a) x v :=
    TauCeti.Manifold.mfderiv_subtype_val_comp_apply (I := I_X.prod I_A) (J := I_X) v
  rw [← h1]
  have hcomp : ((Subtype.val : U → X × A) ∘ sliceInclusion U a) =
      (fun z : X ↦ (z, a)) ∘ (Subtype.val : parametricSliceOpens U a → X) := rfl
  rw [hcomp, TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := I_X.prod I_A) (J := I_X) v]
  have hprod : HasMFDerivAt I_X (I_X.prod I_A) (fun z : X ↦ (z, a)) x.val
      ((ContinuousLinearMap.id ℝ (TangentSpace I_X x.val)).prod
        (0 : TangentSpace I_X x.val →L[ℝ] TangentSpace I_A a)) :=
    (hasMFDerivAt_id (I := I_X) x.val).prodMk (hasMFDerivAt_const (I := I_X) (I' := I_A) a x.val)
  rw [hprod.mfderiv]
  rfl

/-- Every slice map of a `C^r` parametric map `F : U → Y` is `C^r`. -/
theorem _root_.ContMDiff.parametricSliceMap {r : ℕ∞ω} {U : TopologicalSpace.Opens (X × A)}
    {F : U → Y} (hF : ContMDiff (I_X.prod I_A) J r F) (a : A) :
    ContMDiff I_X J r (parametricSliceMap F a) :=
  hF.comp (contMDiff_sliceInclusion U a)

/-- The differential of `parametricSliceMap F a` at `x` is the restriction of the joint
differential of `F` to the horizontal tangent subspace `E_X × {0}`. -/
theorem mfderiv_parametricSliceMap_apply {U : TopologicalSpace.Opens (X × A)} {F : U → Y} {a : A}
    {x : parametricSliceOpens U a}
    (hF : MDifferentiableAt (I_X.prod I_A) J F ⟨(x.val, a), x.property⟩) (v : TangentSpace I_X x) :
    mfderiv I_X J (parametricSliceMap F a) x v =
      mfderiv (I_X.prod I_A) J F ⟨(x.val, a), x.property⟩ (v, (0 : TangentSpace I_A a)) := by
  have hι : MDifferentiableAt I_X (I_X.prod I_A) (sliceInclusion U a) x :=
    ((contMDiff_sliceInclusion (I_X := I_X) (I_A := I_A) (r := 1) U a) x).mdifferentiableAt
      one_ne_zero
  change mfderiv I_X J (F ∘ sliceInclusion U a) x v = _
  rw [mfderiv_comp_apply x hF hι v, mfderiv_sliceInclusion_apply]
  rfl

/-- If a slice map `parametricSliceMap F u.1.2` is transverse to `Z` at `⟨u.1.1, u.2⟩`, then `F`
is transverse to `Z` at `u`. -/
theorem IsTransverseToSubmanifoldAt.of_parametricSliceMap {U : TopologicalSpace.Opens (X × A)}
    {F : U → Y} {Z : Set Y} {u : U}
    (hF : MDifferentiableAt (I_X.prod I_A) J F u)
    (hslice : IsTransverseToSubmanifoldAt I_X J
        (parametricSliceMap F u.val.2) Z ⟨u.val.1, u.property⟩) :
    IsTransverseToSubmanifoldAt (I_X.prod I_A) J F Z u := by
  rw [isTransverseToSubmanifoldAt_def] at hslice ⊢
  intro huZ
  have hle : LinearMap.range
        (mfderiv I_X J (parametricSliceMap F u.val.2) ⟨u.val.1, u.property⟩).toLinearMap ≤
      LinearMap.range (mfderiv (I_X.prod I_A) J F u).toLinearMap := by
    rintro _ ⟨v, rfl⟩
    refine ⟨(v, 0), ?_⟩
    exact (mfderiv_parametricSliceMap_apply (I_X := I_X) (I_A := I_A) (J := J)
      (x := ⟨u.val.1, u.property⟩) hF v).symm
  exact top_le_iff.1 ((hslice huZ).symm.le.trans (sup_le_sup_right hle _))

/-- **Slice defect inequality.** At every differentiability point `u : U` of `F : U → Y`, the joint
transversality defect of `F` with respect to `Z` at `u` is bounded above by the transversality
defect of the slice map `parametricSliceMap F u.1.2` at `⟨u.1.1, u.2⟩`. -/
theorem transversalityDefectAt_le_parametricSliceMap [FiniteDimensional ℝ E_Y]
    {U : TopologicalSpace.Opens (X × A)} {F : U → Y} {Z : Set Y} {u : U}
    (hF : MDifferentiableAt (I_X.prod I_A) J F u) :
    transversalityDefectAt (I_X.prod I_A) J F Z u ≤
      transversalityDefectAt I_X J (parametricSliceMap F u.val.2) Z ⟨u.val.1, u.property⟩ := by
  by_cases huZ : F u ∈ Z
  · rw [transversalityDefectAt_of_mem huZ,
      transversalityDefectAt_of_mem (by simpa only [parametricSliceMap_apply] using huZ)]
    have hle : LinearMap.range
          (mfderiv I_X J (parametricSliceMap F u.val.2) ⟨u.val.1, u.property⟩).toLinearMap ≤
        LinearMap.range (mfderiv (I_X.prod I_A) J F u).toLinearMap := by
      rintro _ ⟨v, rfl⟩
      refine ⟨(v, 0), ?_⟩
      exact (mfderiv_parametricSliceMap_apply (I_X := I_X) (I_A := I_A) (J := J)
        (x := ⟨u.val.1, u.property⟩) hF v).symm
    exact Nat.sub_le_sub_left (Submodule.finrank_mono (sup_le_sup_right hle _)) _
  · rw [transversalityDefectAt_eq_zero_of_notMem huZ]
    exact Nat.zero_le _

end SliceCalculus

/-! ### Local Submanifold Thickening Lemma -/

section LocalThickening

/-- Subspace enlargement bound: if `T ≤ T'` inside a finite-dimensional real vector space `V`,
then enlarging `R ⊔ T` to `R ⊔ T'` increases dimension by at most `finrank T' - finrank T`. -/
private theorem finrank_sup_add_le_of_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (R T T' : Submodule ℝ V) (hTT' : T ≤ T') :
    Module.finrank ℝ ↥(R ⊔ T') + Module.finrank ℝ T ≤
      Module.finrank ℝ ↥(R ⊔ T) + Module.finrank ℝ T' := by
  obtain ⟨K, hK⟩ := (T.comap T'.subtype).exists_isCompl
  let C : Submodule ℝ V := K.map T'.subtype
  have hTC_sup : T ⊔ C = T' := by
    apply le_antisymm
    · exact sup_le hTT' (Submodule.map_subtype_le T' K)
    · intro x hx
      have hx' : (⟨x, hx⟩ : T') ∈ T.comap T'.subtype ⊔ K := by
        rw [hK.sup_eq_top]; trivial
      obtain ⟨⟨a, ha'⟩, ha, ⟨b, hb'⟩, hb, hab⟩ := Submodule.mem_sup.1 hx'
      have hsum : a + b = x := congrArg Subtype.val hab
      rw [← hsum]
      exact Submodule.add_mem_sup ha ⟨⟨b, hb'⟩, hb, rfl⟩
  have hTC_inf : T ⊓ C = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxT, ⟨⟨y, hyT'⟩, hyK, rfl⟩⟩
    have hy : (⟨y, hyT'⟩ : T') ∈ T.comap T'.subtype ⊓ K := ⟨hxT, hyK⟩
    rw [hK.inf_eq_bot] at hy
    exact congrArg Subtype.val hy
  have hdim_T' : Module.finrank ℝ T + Module.finrank ℝ C = Module.finrank ℝ T' := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq T C
    rw [hTC_sup, hTC_inf, finrank_bot, add_zero] at h1
    exact h1.symm
  have hdim_sup : Module.finrank ℝ ↥(R ⊔ T') ≤
      Module.finrank ℝ ↥(R ⊔ T) + Module.finrank ℝ C := by
    rw [← hTC_sup, ← sup_assoc]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (R ⊔ T) C
    omega
  omega

/-- Linear algebra core of local thickening: given `dF : E_U →L[ℝ] E_Y` and a surjective
`dg : E_Y →L[ℝ] (Fin c → ℝ)` whose kernel has dimension `d` and codimension `c`, if
`range dF ⊔ ker dg` has codimension `ρ` in `E_Y`, then `d + ρ ≤ finrank ℝ E_Y` and there exists a
surjective linear projection `π : (Fin c → ℝ) →L[ℝ] (Fin (c - ρ) → ℝ)` such that
`π ∘ dg ∘ dF` is surjective. -/
private theorem exists_thickening_projection {E_U E_Y : Type*}
    [NormedAddCommGroup E_U] [NormedSpace ℝ E_U]
    [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
    {d c ρ : ℕ} (hd : d ≤ Module.finrank ℝ E_Y) (hc : c = Module.finrank ℝ E_Y - d)
    (dF : E_U →L[ℝ] E_Y) (dg : E_Y →L[ℝ] (Fin c → ℝ))
    (hker_dim : Module.finrank ℝ (LinearMap.ker dg.toLinearMap) = d)
    (hρ : Module.finrank ℝ E_Y -
      Module.finrank ℝ ↥(LinearMap.range dF.toLinearMap ⊔ LinearMap.ker dg.toLinearMap) = ρ) :
    d + ρ ≤ Module.finrank ℝ E_Y ∧
      ∃ π : (Fin c → ℝ) →L[ℝ] (Fin (c - ρ) → ℝ),
        Surjective π ∧ Surjective (π.comp (dg.comp dF)) := by
  let S : Submodule ℝ E_Y := LinearMap.range dF.toLinearMap ⊔ LinearMap.ker dg.toLinearMap
  let W : Submodule ℝ (Fin c → ℝ) := LinearMap.range (dg.comp dF).toLinearMap
  have hW_eq_map : W = S.map dg.toLinearMap := by
    ext w
    simp only [W, S, LinearMap.mem_range, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.comp_apply, Submodule.mem_map, Submodule.mem_sup, LinearMap.mem_ker]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨dF u, ⟨dF u, ⟨u, rfl⟩, 0, map_zero _, add_zero _⟩, rfl⟩
    · rintro ⟨y, ⟨_, ⟨u, rfl⟩, z, hz, rfl⟩, rfl⟩
      exact ⟨u, by rw [map_add, hz, add_zero]⟩
  have hdim_W : Module.finrank ℝ W + d = Module.finrank ℝ S := by
    let dgS : S →ₗ[ℝ] (Fin c → ℝ) := dg.toLinearMap.domRestrict S
    have hrange : LinearMap.range dgS = W := by
      rw [hW_eq_map]
      ext w
      simp [dgS]
    have hker_eq : Module.finrank ℝ (LinearMap.ker dgS) = d := by
      let eK : LinearMap.ker dg.toLinearMap ≃ₗ[ℝ] LinearMap.ker dgS :=
        { toFun := fun z ↦ ⟨⟨z.val, Submodule.mem_sup_right z.property⟩, z.property⟩
          invFun := fun z ↦ ⟨z.val.val, z.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      rw [← eK.finrank_eq, hker_dim]
    have hrn := LinearMap.finrank_range_add_finrank_ker dgS
    rw [hrange, hker_eq] at hrn
    exact hrn
  have hS_def : Module.finrank ℝ S =
      Module.finrank ℝ ↥(LinearMap.range dF.toLinearMap ⊔ LinearMap.ker dg.toLinearMap) := rfl
  have hS_le : Module.finrank ℝ S ≤ Module.finrank ℝ E_Y := Submodule.finrank_le S
  have hd_le_S : d ≤ Module.finrank ℝ S := by omega
  have hdρ : d + ρ ≤ Module.finrank ℝ E_Y := by omega
  have hW_dim : Module.finrank ℝ W = c - ρ := by omega
  obtain ⟨K, hWK⟩ := W.exists_isCompl
  let pW : (Fin c → ℝ) →L[ℝ] W :=
    ((LinearMap.fst ℝ W K).comp (W.prodEquivOfIsCompl K hWK).symm.toLinearMap).toContinuousLinearMap
  let eW : W ≃L[ℝ] (Fin (c - ρ) → ℝ) :=
    (LinearEquiv.ofFinrankEq W (Fin (c - ρ) → ℝ)
      (by rw [hW_dim, Module.finrank_fin_fun])).toContinuousLinearEquiv
  let π : (Fin c → ℝ) →L[ℝ] (Fin (c - ρ) → ℝ) := eW.toContinuousLinearMap.comp pW
  have hpW_on_W : ∀ w : W, pW w.val = w := fun w ↦ by
    change ((W.prodEquivOfIsCompl K hWK).symm (w.val : Fin c → ℝ)).1 = w
    have h1 : (W.prodEquivOfIsCompl K hWK) (w, 0) = w.val := by simp
    rw [← h1, LinearEquiv.symm_apply_apply]
  have hπ_comp_surj : Surjective (π.comp (dg.comp dF)) := by
    intro y
    let w : W := eW.symm y
    obtain ⟨u, hu⟩ := w.property
    refine ⟨u, ?_⟩
    change eW (pW ((dg.comp dF) u)) = y
    have hwu : (dg.comp dF) u = w.val := hu
    rw [hwu, hpW_on_W w, eW.apply_symm_apply]
  have hπ_surj : Surjective π := fun y ↦ by
    obtain ⟨u, hu⟩ := hπ_comp_surj y
    exact ⟨(dg.comp dF) u, hu⟩
  exact ⟨hdρ, π, hπ_surj, hπ_comp_surj⟩

/-- **Local Submanifold Thickening Lemma.** Let `X`, `A`, `Y` be finite-dimensional boundaryless
`C^r` real manifolds (`1 ≤ r`), `U ⊆ X × A` open, `F : U → Y` a `C^r` map, and `Z ⊆ Y` a
`d`-dimensional `C^r` embedded submanifold. At any point `u₀ : U` with `F u₀ ∈ Z` and joint
transversality defect `ρ = transversalityDefectAt (I_X.prod I_A) J F Z u₀`, there exist an open
neighborhood `U' : Opens U` of `u₀` and a `(d + ρ)`-dimensional `C^r` embedded submanifold
`Z' ⊆ Y` such that:
1. `F '' U' ∩ Z ⊆ Z'`;
2. `F|_{U'}` is transverse to `Z'`;
3. for every `v : U'`, the slice transversality defect against `Z` exceeds the slice defect against
   `Z'` by at most `ρ`. -/
theorem exists_local_thickening_submanifold
    {E_X H_X X E_A H_A A E_Y H_Y Y : Type*}
    [NormedAddCommGroup E_X] [NormedSpace ℝ E_X] [FiniteDimensional ℝ E_X]
    [TopologicalSpace H_X] {I_X : ModelWithCorners ℝ E_X H_X} [I_X.Boundaryless]
    [TopologicalSpace X] [ChartedSpace H_X X]
    [NormedAddCommGroup E_A] [NormedSpace ℝ E_A] [FiniteDimensional ℝ E_A]
    [TopologicalSpace H_A] {I_A : ModelWithCorners ℝ E_A H_A} [I_A.Boundaryless]
    [TopologicalSpace A] [ChartedSpace H_A A]
    [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
    [TopologicalSpace H_Y] {J : ModelWithCorners ℝ E_Y H_Y} [J.Boundaryless]
    [TopologicalSpace Y] [ChartedSpace H_Y Y]
    {r : ℕ∞ω} [IsManifold I_X r X] [IsManifold I_A r A] [IsManifold J r Y] (hr : 1 ≤ r)
    {U : TopologicalSpace.Opens (X × A)} {F : U → Y}
    (hF : ContMDiff (I_X.prod I_A) J r F)
    {d : ℕ} {Z : Set Y} (hZ : IsEmbeddedSubmanifold J r d Z)
    {u₀ : U} (hu₀ : F u₀ ∈ Z)
    {ρ : ℕ} (hρ : transversalityDefectAt (I_X.prod I_A) J F Z u₀ = ρ) :
    ∃ (U' : TopologicalSpace.Opens U) (Z' : Set Y),
      u₀ ∈ U' ∧
      IsEmbeddedSubmanifold J r (d + ρ) Z' ∧
      F '' (U' : Set U) ∩ Z ⊆ Z' ∧
      IsTransverseToSubmanifold (I_X.prod I_A) J (fun v : U' ↦ F v.val) Z' ∧
      ∀ v : U',
        transversalityDefectAt I_X J
            (parametricSliceMap F v.val.val.2) Z ⟨v.val.val.1, v.val.property⟩ ≤
          transversalityDefectAt I_X J
              (parametricSliceMap F v.val.val.2) Z' ⟨v.val.val.1, v.val.property⟩ + ρ := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  have hd_le : d ≤ Module.finrank ℝ E_Y := ((isEmbeddedSubmanifold_def J r d Z).1 hZ).1
  let c : ℕ := Module.finrank ℝ E_Y - d
  obtain ⟨V, g, hV_open, hy₀V, hg_smooth, hZV, hdg_surj, hdg_ker⟩ :=
    hZ.exists_local_submersion hr hu₀
  let dF₀ : (E_X × E_A) →L[ℝ] E_Y := mfderiv (I_X.prod I_A) J F u₀
  let dg₀ : E_Y →L[ℝ] (Fin c → ℝ) := mfderiv J 𝓘(ℝ, Fin c → ℝ) g (F u₀)
  have hker_dim : Module.finrank ℝ (LinearMap.ker dg₀.toLinearMap) = d := by
    change Module.finrank ℝ (LinearMap.ker (mfderiv J 𝓘(ℝ, Fin c → ℝ) g (F u₀)).toLinearMap) = d
    rw [hdg_ker, hZ.finrank_submanifoldTangentSubspace hr hu₀]
  have hρ' : Module.finrank ℝ E_Y -
      Module.finrank ℝ ↥(LinearMap.range dF₀.toLinearMap ⊔ LinearMap.ker dg₀.toLinearMap) = ρ := by
    change Module.finrank ℝ E_Y -
        Module.finrank ℝ ↥(LinearMap.range (mfderiv (I_X.prod I_A) J F u₀).toLinearMap ⊔
          LinearMap.ker (mfderiv J 𝓘(ℝ, Fin c → ℝ) g (F u₀)).toLinearMap) = ρ
    rw [hdg_ker, ← transversalityDefectAt_of_mem hu₀, hρ]
  obtain ⟨hdρ, π, hπ_surj, hπ_comp_surj⟩ :=
    exists_thickening_projection hd_le rfl dF₀ dg₀ hker_dim hρ'
  have hcod_eq : Module.finrank ℝ E_Y - (d + ρ) = c - ρ := by dsimp [c]; omega
  let eCod : (Fin (c - ρ) → ℝ) ≃L[ℝ] (Fin (Module.finrank ℝ E_Y - (d + ρ)) → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ (finCongr hcod_eq)).toContinuousLinearEquiv
  let π' : (Fin c → ℝ) →L[ℝ] (Fin (Module.finrank ℝ E_Y - (d + ρ)) → ℝ) :=
    eCod.toContinuousLinearMap.comp π
  let G' := Fin (Module.finrank ℝ E_Y - (d + ρ)) → ℝ
  let g' : Y → G' := π' ∘ g
  have hg'_smooth : ContMDiffOn J 𝓘(ℝ, G') r g' V :=
    π'.contDiff.contMDiff.comp_contMDiffOn hg_smooth
  have hg'_mfderiv : ∀ y ∈ V,
      mfderiv J 𝓘(ℝ, G') g' y = π'.comp (mfderiv J 𝓘(ℝ, Fin c → ℝ) g y) := fun y hy ↦ by
    have hgm : MDifferentiableAt J 𝓘(ℝ, Fin c → ℝ) g y :=
      (hg_smooth.contMDiffAt (hV_open.mem_nhds hy)).mdifferentiableAt hr0
    exact (π'.hasMFDerivAt.comp y hgm.hasMFDerivAt).mfderiv
  have hdg'_surj : Surjective (mfderiv J 𝓘(ℝ, G') g' (F u₀)) := by
    rw [hg'_mfderiv (F u₀) hy₀V]
    exact (eCod.surjective.comp hπ_surj).comp hdg_surj
  have hsub_g' := hg'_smooth.isSubmersionAtOfComplement_of_surjective_mfderiv
    hV_open hy₀V hr hdg'_surj
  let V₁ : Set Y := hsub_g'.domChart.source ∩ V
  have hV₁_open : IsOpen V₁ := hsub_g'.domChart.open_source.inter hV_open
  have hy₀V₁ : F u₀ ∈ V₁ := ⟨hsub_g'.mem_domChart_source, hy₀V⟩
  have hg'_smooth_V₁ : ContMDiffOn J 𝓘(ℝ, G') r g' V₁ := hg'_smooth.mono inter_subset_right
  let Z' : Set Y := {y ∈ V₁ | g' y = 0}
  have hZ'_V₁ : Z' ∩ V₁ = {y ∈ V₁ | g' y = 0} := by
    ext y
    simp only [Z', mem_inter_iff, mem_ofPred_eq]
    tauto
  have hZ'_sub : IsEmbeddedSubmanifold J r (d + ρ) Z' :=
    isEmbeddedSubmanifold_of_local_submersion hr hdρ fun y hy ↦
      ⟨V₁, g', hV₁_open, hy.1, hg'_smooth_V₁, hZ'_V₁,
        hsub_g'.surjective_mfderiv_of_mem hr0 hy.1.1⟩
  have hZ'_tan : ∀ y ∈ Z',
      submanifoldTangentSubspace J Z' y = LinearMap.ker (mfderiv J 𝓘(ℝ, G') g' y).toLinearMap :=
    fun y hy ↦ submanifoldTangentSubspace_eq_ker_mfderiv_of_local_submersion
      hr hV₁_open hy.1 hy hg'_smooth_V₁ hZ'_V₁ (hsub_g'.surjective_mfderiv_of_mem hr0 hy.1.1)
  let W₀ : Set U := F ⁻¹' V₁
  have hW₀_open : IsOpen W₀ := hV₁_open.preimage hF.continuous
  have hu₀W₀ : u₀ ∈ W₀ := hy₀V₁
  have hg'F_smooth : ContMDiffOn (I_X.prod I_A) 𝓘(ℝ, G') r (g' ∘ F) W₀ :=
    hg'_smooth_V₁.comp hF.contMDiffOn fun _ hu ↦ hu
  have hg'F_mfderiv : ∀ u ∈ W₀,
      mfderiv (I_X.prod I_A) 𝓘(ℝ, G') (g' ∘ F) u =
        (mfderiv J 𝓘(ℝ, G') g' (F u)).comp (mfderiv (I_X.prod I_A) J F u) := fun u hu ↦
    mfderiv_comp u ((hg'_smooth_V₁.contMDiffAt (hV₁_open.mem_nhds hu)).mdifferentiableAt hr0)
      ((hF u).mdifferentiableAt hr0)
  have hdg'F_surj : Surjective (mfderiv (I_X.prod I_A) 𝓘(ℝ, G') (g' ∘ F) u₀) := by
    rw [hg'F_mfderiv u₀ hu₀W₀, hg'_mfderiv (F u₀) hy₀V]
    change Surjective (eCod.toContinuousLinearMap.comp (π.comp (dg₀.comp dF₀)))
    exact eCod.surjective.comp hπ_comp_surj
  have hsub_g'F := hg'F_smooth.isSubmersionAtOfComplement_of_surjective_mfderiv
    hW₀_open hu₀W₀ hr hdg'F_surj
  let U' : TopologicalSpace.Opens U :=
    ⟨hsub_g'F.domChart.source ∩ W₀, hsub_g'F.domChart.open_source.inter hW₀_open⟩
  have hu₀U' : u₀ ∈ U' := ⟨hsub_g'F.mem_domChart_source, hu₀W₀⟩
  have hZV₁_sub : Z ∩ V₁ ⊆ Z' := by
    rintro y ⟨hyZ, hyV₁⟩
    have hgy : g y = 0 := (hZV ▸ ⟨hyZ, hyV₁.2⟩ : y ∈ {z ∈ V | g z = 0}).2
    exact ⟨hyV₁, by simp [g', hgy]⟩
  have hImg_sub : F '' (U' : Set U) ∩ Z ⊆ Z' := by
    rintro _ ⟨⟨u, huU', rfl⟩, huZ⟩
    exact hZV₁_sub ⟨huZ, huU'.2⟩
  have htrans' : IsTransverseToSubmanifold (I_X.prod I_A) J (fun v : U' ↦ F v.val) Z' := by
    rw [isTransverseToSubmanifold_def]
    intro v
    rw [isTransverseToSubmanifoldAt_comp_subtypeVal_iff v, isTransverseToSubmanifoldAt_def]
    intro hvZ'
    rw [hZ'_tan (F v.val) hvZ', Submodule.eq_top_iff']
    intro w
    have hsurj_v : Surjective (mfderiv (I_X.prod I_A) 𝓘(ℝ, G') (g' ∘ F) v.val) :=
      hsub_g'F.surjective_mfderiv_of_mem hr0 v.property.1
    obtain ⟨ξ, hξ⟩ := hsurj_v (mfderiv J 𝓘(ℝ, G') g' (F v.val) w)
    rw [hg'F_mfderiv v.val v.property.2, ContinuousLinearMap.comp_apply] at hξ
    refine Submodule.mem_sup.2 ⟨mfderiv (I_X.prod I_A) J F v.val ξ, ⟨ξ, rfl⟩,
      w - mfderiv (I_X.prod I_A) J F v.val ξ, ?_, add_sub_cancel _ _⟩
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hξ, sub_self]
  have hdefect : ∀ v : U',
      transversalityDefectAt I_X J
          (parametricSliceMap F v.val.val.2) Z ⟨v.val.val.1, v.val.property⟩ ≤
        transversalityDefectAt I_X J
            (parametricSliceMap F v.val.val.2) Z' ⟨v.val.val.1, v.val.property⟩ + ρ := by
    intro v
    by_cases hvZ : F v.val ∈ Z
    · have hvZ' : F v.val ∈ Z' := hZV₁_sub ⟨hvZ, v.property.2⟩
      rw [transversalityDefectAt_of_mem (by simpa only [parametricSliceMap_apply] using hvZ),
        transversalityDefectAt_of_mem (by simpa only [parametricSliceMap_apply] using hvZ')]
      let R : Submodule ℝ E_Y := LinearMap.range
        (mfderiv I_X J (parametricSliceMap F v.val.val.2) ⟨v.val.val.1, v.val.property⟩).toLinearMap
      let T : Submodule ℝ E_Y := submanifoldTangentSubspace J Z (F v.val)
      let T' : Submodule ℝ E_Y := submanifoldTangentSubspace J Z' (F v.val)
      have htan_le : T ≤ T' := by
        change submanifoldTangentSubspace J Z (F v.val) ≤ submanifoldTangentSubspace J Z' (F v.val)
        rw [← submanifoldTangentSubspace_inter_isOpen hV₁_open v.property.2]
        exact submanifoldTangentSubspace_mono hZV₁_sub (F v.val)
      have hdim_T : Module.finrank ℝ T = d :=
        hZ.finrank_submanifoldTangentSubspace hr hvZ
      have hdim_T' : Module.finrank ℝ T' = d + ρ :=
        hZ'_sub.finrank_submanifoldTangentSubspace hr hvZ'
      have hsup_ineq := finrank_sup_add_le_of_le R T T' htan_le
      have hle_fin : Module.finrank ℝ ↥(R ⊔ T') ≤ Module.finrank ℝ E_Y :=
        Submodule.finrank_le _
      rw [hdim_T, hdim_T'] at hsup_ineq
      change Module.finrank ℝ E_Y - Module.finrank ℝ ↥(R ⊔ T) ≤
        Module.finrank ℝ E_Y - Module.finrank ℝ ↥(R ⊔ T') + ρ
      omega
    · rw [transversalityDefectAt_eq_zero_of_notMem
        (by simpa only [parametricSliceMap_apply] using hvZ)]
      exact Nat.zero_le _
  exact ⟨U', Z', hu₀U', hZ'_sub, hImg_sub, htrans', hdefect⟩

end LocalThickening

/-! ### Critical point equivalence for the parameter projection on a transverse preimage -/

section ProjectionCriticality

/-- Linear algebra core of parametric transversality: if `dF : E_X × E_A →ₗ E_Y` satisfies
`range dF ⊔ T = ⊤`, then the second projection restricted to `dF ⁻¹' T` is surjective onto `E_A`
if and only if `range (ξ ↦ dF (ξ, 0)) ⊔ T = ⊤`. -/
private theorem exists_fst_mem_iff_sup_eq_top {E_X E_A E_Y : Type*}
    [AddCommGroup E_X] [Module ℝ E_X]
    [AddCommGroup E_A] [Module ℝ E_A]
    [AddCommGroup E_Y] [Module ℝ E_Y]
    (dF : (E_X × E_A) →ₗ[ℝ] E_Y) (T : Submodule ℝ E_Y)
    (htrans : LinearMap.range dF ⊔ T = ⊤) :
    (∀ η : E_A, ∃ ξ : E_X, dF (ξ, η) ∈ T) ↔
      LinearMap.range (dF.comp (LinearMap.inl ℝ E_X E_A)) ⊔ T = ⊤ := by
  constructor
  · intro hproj
    rw [Submodule.eq_top_iff']
    intro z
    have hz : z ∈ LinearMap.range dF ⊔ T := by rw [htrans]; trivial
    obtain ⟨_, ⟨⟨ξ₁, η⟩, rfl⟩, t₁, ht₁, rfl⟩ := Submodule.mem_sup.1 hz
    obtain ⟨ξ₂, hξ₂⟩ := hproj η
    refine Submodule.mem_sup.2 ⟨dF (ξ₁ - ξ₂, 0), ⟨ξ₁ - ξ₂, rfl⟩,
      dF (ξ₂, η) + t₁, T.add_mem hξ₂ ht₁, ?_⟩
    rw [← add_assoc, ← map_add, Prod.mk_add_mk, sub_add_cancel, zero_add]
  · intro hslice η
    have hmem : -dF (0, η) ∈ LinearMap.range (dF.comp (LinearMap.inl ℝ E_X E_A)) ⊔ T := by
      rw [hslice]; trivial
    obtain ⟨_, ⟨ξ, rfl⟩, t, ht, hsum⟩ := Submodule.mem_sup.1 hmem
    refine ⟨ξ, ?_⟩
    have hEq : dF (ξ, η) = -t := by
      have h1 : dF (ξ, 0) + dF (0, η) = -t := by
        have hsum' : dF (ξ, 0) + t = -dF (0, η) := hsum
        have h2 : dF (ξ, 0) + dF (0, η) + t = 0 := by
          calc dF (ξ, 0) + dF (0, η) + t = (dF (ξ, 0) + t) + dF (0, η) := by abel
            _ = -dF (0, η) + dF (0, η) := by rw [hsum']
            _ = 0 := neg_add_cancel _
        exact eq_neg_of_add_eq_zero_left h2
      simpa only [← map_add, Prod.mk_add_mk, add_zero, zero_add] using h1
    rw [hEq]
    exact T.neg_mem ht

variable {E_X H_X X E_A H_A A E_Y H_Y Y : Type*}
  [NormedAddCommGroup E_X] [NormedSpace ℝ E_X] [FiniteDimensional ℝ E_X]
  [TopologicalSpace H_X] {I_X : ModelWithCorners ℝ E_X H_X} [I_X.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H_X X]
  [NormedAddCommGroup E_A] [NormedSpace ℝ E_A] [FiniteDimensional ℝ E_A]
  [TopologicalSpace H_A] {I_A : ModelWithCorners ℝ E_A H_A} [I_A.Boundaryless]
  [TopologicalSpace A] [ChartedSpace H_A A]
  [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
  [TopologicalSpace H_Y] {J : ModelWithCorners ℝ E_Y H_Y} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H_Y Y]

/-- **Regular point equivalence for the parameter projection on a transverse preimage.**
Let `F : U → Y` be `C^r` (`1 ≤ r`), `U' : Opens U`, `Z' ⊆ Y` a `d'`-dimensional `C^r` embedded
submanifold such that `F' := fun v : U' ↦ F v.1` is transverse to `Z'`, and equip
`B := F' ⁻¹' Z'` with a `C^r` smooth-embedding manifold structure modeled on `E_B` of dimension
`finrank ℝ (E_X × E_A) + d' - finrank ℝ E_Y`. Then `b : B` is a regular point of the parameter
projection `b ↦ b.1.1.1.2` if and only if the slice map `parametricSliceMap F b.1.1.1.2` is
transverse to `Z'` at `⟨b.1.1.1.1, b.1.1.2⟩`. -/
theorem isRegularPoint_snd_on_preimage_iff
    {E_B H_B : Type*} [NormedAddCommGroup E_B] [NormedSpace ℝ E_B]
    [TopologicalSpace H_B] {I_B : ModelWithCorners ℝ E_B H_B}
    {r : ℕ∞ω} [IsManifold I_X r X] [IsManifold I_A r A] [IsManifold J r Y] (hr : 1 ≤ r)
    {U : TopologicalSpace.Opens (X × A)} {U' : TopologicalSpace.Opens U}
    {F : U → Y} (hF : ContMDiff (I_X.prod I_A) J r F)
    {d' : ℕ} {Z' : Set Y} (hZ' : IsEmbeddedSubmanifold J r d' Z')
    (htrans : IsTransverseToSubmanifold (I_X.prod I_A) J (fun v : U' ↦ F v.val) Z')
    [ChartedSpace H_B ((fun v : U' ↦ F v.val) ⁻¹' Z')]
    (hEmb : IsSmoothEmbedding I_B (I_X.prod I_A) r
      (Subtype.val : ((fun v : U' ↦ F v.val) ⁻¹' Z') → U'))
    (hdim_B : Module.finrank ℝ E_B =
      Module.finrank ℝ (E_X × E_A) + d' - Module.finrank ℝ E_Y)
    (b : ((fun v : U' ↦ F v.val) ⁻¹' Z')) :
    TauCeti.IsRegularPoint I_B I_A (fun q : ((fun v : U' ↦ F v.val) ⁻¹' Z') ↦ q.val.val.val.2) b ↔
      IsTransverseToSubmanifoldAt I_X J (parametricSliceMap F b.val.val.val.2) Z'
        ⟨b.val.val.val.1, b.val.val.property⟩ := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  let F' : U' → Y := fun v ↦ F v.val
  let B : Set U' := F' ⁻¹' Z'
  have hF' : ContMDiff (I_X.prod I_A) J r F' := hF.comp contMDiff_subtypeVal
  have htrans_b : IsTransverseToSubmanifoldAt (I_X.prod I_A) J F' Z' b.val :=
    (isTransverseToSubmanifold_def (I_X.prod I_A) J F' Z').1 htrans b.val
  have hB_sub : IsEmbeddedSubmanifold (I_X.prod I_A) r
      (Module.finrank ℝ (E_X × E_A) + d' - Module.finrank ℝ E_Y) B :=
    hZ'.preimage_of_isTransverseToSubmanifold_of_nonempty hr hF' htrans ⟨b.val, b.property⟩
  have htan_B : submanifoldTangentSubspace (I_X.prod I_A) B b.val =
      (submanifoldTangentSubspace J Z' (F b.val.val)).comap
        (mfderiv (I_X.prod I_A) J F' b.val).toLinearMap :=
    submanifoldTangentSubspace_preimage_of_isTransverseToSubmanifold hr hF' hZ' b.property htrans_b
  have hrange_emb :
      LinearMap.range (mfderiv I_B (I_X.prod I_A) (Subtype.val : B → U') b).toLinearMap =
        submanifoldTangentSubspace (I_X.prod I_A) B b.val :=
    range_mfderiv_subtypeVal_eq_submanifoldTangentSubspace hr hB_sub hEmb hdim_B b
  have hproj_deriv : ∀ w : TangentSpace I_B b,
      mfderiv I_B I_A (fun q : B ↦ q.val.val.val.2) b w =
        (mfderiv I_B (I_X.prod I_A) (Subtype.val : B → U') b w).2 := by
    intro w
    have hval1 : MDifferentiableAt I_B (I_X.prod I_A) (Subtype.val : B → U') b :=
      (hEmb.contMDiff b).mdifferentiableAt hr0
    have hval2 : MDifferentiableAt I_B (I_X.prod I_A) (fun q : B ↦ q.val.val) b :=
      (TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff (I := I_X.prod I_A) (J := I_B)).2
        hval1
    have hval3 : MDifferentiableAt I_B (I_X.prod I_A) (fun q : B ↦ q.val.val.val) b :=
      (TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff (I := I_X.prod I_A) (J := I_B)).2
        hval2
    have hcomp : (fun q : B ↦ q.val.val.val.2) = Prod.snd ∘ (fun q : B ↦ q.val.val.val) := rfl
    rw [hcomp, mfderiv_comp_apply b mdifferentiableAt_snd hval3 w, TauCeti.mfderiv_snd_apply]
    have hstep1 : mfderiv I_B (I_X.prod I_A) (fun q : B ↦ q.val.val.val) b w =
        mfderiv I_B (I_X.prod I_A) (fun q : B ↦ q.val.val) b w :=
      TauCeti.Manifold.mfderiv_subtype_val_comp_apply (I := I_X.prod I_A) (J := I_B) w
    have hstep2 : mfderiv I_B (I_X.prod I_A) (fun q : B ↦ q.val.val) b w =
        mfderiv I_B (I_X.prod I_A) (Subtype.val : B → U') b w :=
      TauCeti.Manifold.mfderiv_subtype_val_comp_apply (I := I_X.prod I_A) (J := I_B) w
    rw [hstep1, hstep2]
  have hdF_eq : ∀ p : E_X × E_A,
      mfderiv (I_X.prod I_A) J F' b.val p = mfderiv (I_X.prod I_A) J F b.val.val p :=
    fun p ↦ TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := J) (J := I_X.prod I_A) (f := F) p
  let dF_lin : (E_X × E_A) →ₗ[ℝ] E_Y := (mfderiv (I_X.prod I_A) J F b.val.val).toLinearMap
  let T_Z : Submodule ℝ E_Y := submanifoldTangentSubspace J Z' (F b.val.val)
  have hreg_iff :
      TauCeti.IsRegularPoint I_B I_A (fun q : B ↦ q.val.val.val.2) b ↔
        ∀ η : E_A, ∃ ξ : E_X, dF_lin (ξ, η) ∈ T_Z := by
    rw [TauCeti.isRegularPoint_iff]
    constructor
    · intro hsurj η
      obtain ⟨w, hw⟩ := hsurj η
      rw [hproj_deriv w] at hw
      set p : E_X × E_A := mfderiv I_B (I_X.prod I_A) (Subtype.val : B → U') b w
      have hp_mem : p ∈ submanifoldTangentSubspace (I_X.prod I_A) B b.val := by
        rw [← hrange_emb]; exact ⟨w, rfl⟩
      rw [htan_B] at hp_mem
      refine ⟨p.1, ?_⟩
      have hp_eta : (p.1, η) = p := Prod.ext rfl hw.symm
      rw [hp_eta]
      change mfderiv (I_X.prod I_A) J F b.val.val p ∈ submanifoldTangentSubspace J Z' (F b.val.val)
      rw [← hdF_eq p]
      exact hp_mem
    · intro hproj η
      obtain ⟨ξ, hξ⟩ := hproj η
      have hp_mem : ((ξ, η) : TangentSpace (I_X.prod I_A) b.val) ∈
          LinearMap.range (mfderiv I_B (I_X.prod I_A) (Subtype.val : B → U') b).toLinearMap := by
        rw [hrange_emb, htan_B]
        change mfderiv (I_X.prod I_A) J F' b.val (ξ, η) ∈ submanifoldTangentSubspace J Z'
            (F b.val.val)
        rw [hdF_eq]
        exact hξ
      obtain ⟨w, hw⟩ := hp_mem
      refine ⟨w, ?_⟩
      rw [hproj_deriv w]
      exact congrArg Prod.snd hw
  have hF_mdiff : MDifferentiableAt (I_X.prod I_A) J F b.val.val :=
      (hF b.val.val).mdifferentiableAt hr0
  have htrans_u : LinearMap.range dF_lin ⊔ T_Z = ⊤ :=
    (isTransverseToSubmanifoldAt_def (I_X.prod I_A) J F Z' b.val.val).1
      ((isTransverseToSubmanifoldAt_comp_subtypeVal_iff b.val).1 htrans_b) b.property
  have hrange_slice :
      LinearMap.range (dF_lin.comp (LinearMap.inl ℝ E_X E_A)) =
        (LinearMap.range (mfderiv I_X J (parametricSliceMap F b.val.val.val.2)
          ⟨b.val.val.val.1, b.val.val.property⟩).toLinearMap : Submodule ℝ E_Y) := by
    ext y
    constructor
    · rintro ⟨ξ, rfl⟩
      refine ⟨ξ, ?_⟩
      exact mfderiv_parametricSliceMap_apply (I_X := I_X) (I_A := I_A) (J := J)
        (x := ⟨b.val.val.val.1, b.val.val.property⟩) hF_mdiff ξ
    · rintro ⟨ξ, rfl⟩
      refine ⟨ξ, ?_⟩
      exact (mfderiv_parametricSliceMap_apply (I_X := I_X) (I_A := I_A) (J := J)
        (x := ⟨b.val.val.val.1, b.val.val.property⟩) hF_mdiff ξ).symm
  rw [hreg_iff, exists_fst_mem_iff_sup_eq_top dF_lin T_Z htrans_u, hrange_slice,
    isTransverseToSubmanifoldAt_def]
  exact ⟨fun h _ ↦ h, fun h ↦ h b.property⟩

/-- **Critical point equivalence for the parameter projection on a transverse preimage.**
Under the hypotheses of `Manifold.isRegularPoint_snd_on_preimage_iff`, a point `b` of the
transverse preimage is a critical point of the parameter projection `b ↦ b.1.1.1.2` if and only if
the corresponding slice map fails to be transverse to `Z'` at `b`. -/
theorem not_isRegularPoint_snd_on_preimage_iff
    {E_B H_B : Type*} [NormedAddCommGroup E_B] [NormedSpace ℝ E_B]
    [TopologicalSpace H_B] {I_B : ModelWithCorners ℝ E_B H_B}
    {r : ℕ∞ω} [IsManifold I_X r X] [IsManifold I_A r A] [IsManifold J r Y] (hr : 1 ≤ r)
    {U : TopologicalSpace.Opens (X × A)} {U' : TopologicalSpace.Opens U}
    {F : U → Y} (hF : ContMDiff (I_X.prod I_A) J r F)
    {d' : ℕ} {Z' : Set Y} (hZ' : IsEmbeddedSubmanifold J r d' Z')
    (htrans : IsTransverseToSubmanifold (I_X.prod I_A) J (fun v : U' ↦ F v.val) Z')
    [ChartedSpace H_B ((fun v : U' ↦ F v.val) ⁻¹' Z')]
    (hEmb : IsSmoothEmbedding I_B (I_X.prod I_A) r
      (Subtype.val : ((fun v : U' ↦ F v.val) ⁻¹' Z') → U'))
    (hdim_B : Module.finrank ℝ E_B =
      Module.finrank ℝ (E_X × E_A) + d' - Module.finrank ℝ E_Y)
    (b : ((fun v : U' ↦ F v.val) ⁻¹' Z')) :
    ¬ TauCeti.IsRegularPoint I_B I_A (fun q : ((fun v : U' ↦ F v.val) ⁻¹' Z') ↦ q.val.val.val.2) b ↔
      ¬ IsTransverseToSubmanifoldAt I_X J (parametricSliceMap F b.val.val.val.2) Z'
        ⟨b.val.val.val.1, b.val.val.property⟩ :=
  not_congr (isRegularPoint_snd_on_preimage_iff hr hF hZ' htrans hEmb hdim_B b)

end ProjectionCriticality

/-! ### Nontrivial witness on `ℝ × ℝ` -/

section Witnesses

/-- Positive witness for parametric transversality and strict slice defect: for the family
`F (x, a) = x ^ 2 + a` on `ℝ × ℝ` against `{0}`, the joint map is transverse at `(0, 0)` while the
slice map at `a = 0` is not. -/
theorem transversalityDefectAt_add_sq_witness :
    transversalityDefectAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ)
        (fun u : (⊤ : TopologicalSpace.Opens (ℝ × ℝ)) ↦ u.val.1 ^ 2 + u.val.2) ({0} : Set ℝ)
        ⟨(0, 0), trivial⟩ = 0 ∧
      transversalityDefectAt 𝓘(ℝ) 𝓘(ℝ)
        (parametricSliceMap
          (fun u : (⊤ : TopologicalSpace.Opens (ℝ × ℝ)) ↦ u.val.1 ^ 2 + u.val.2) (0 : ℝ))
        ({0} : Set ℝ) ⟨0, trivial⟩ = 1 := by
  let F : (⊤ : TopologicalSpace.Opens (ℝ × ℝ)) → ℝ := fun u ↦ u.val.1 ^ 2 + u.val.2
  constructor
  · rw [transversalityDefectAt_eq_zero_iff]
    rw [isTransverseToSubmanifoldAt_comp_subtypeVal_iff (f := fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2)
      ⟨(0, 0), trivial⟩, isTransverseToSubmanifoldAt_singleton_iff, TauCeti.isRegularPoint_iff]
    intro _
    let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + p.2
    let γ : ℝ → ℝ × ℝ := fun t ↦ (0, t)
    have hf_mdiff : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) f (0, 0) := by
      have hcd : ContDiff ℝ 1 f := (contDiff_fst.pow 2).add contDiff_snd
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hcd.contMDiff.mdifferentiable one_ne_zero (0, 0)
    have hγ_mdiff : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) γ 0 :=
      (contMDiff_const.prodMk contMDiff_id).mdifferentiable one_ne_zero 0
    have hfg : f ∘ γ = id := by
      funext t
      simp [f, γ]
    have hcomp := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ).prod 𝓘(ℝ)) (I'' := 𝓘(ℝ)) 0 hf_mdiff hγ_mdiff
    rw [hfg, mfderiv_id] at hcomp
    intro y
    refine ⟨mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) γ 0 y, ?_⟩
    exact (DFunLike.congr_fun hcomp y).symm
  · have hslice_eq :
        parametricSliceMap F (0 : ℝ) =
          fun x : parametricSliceOpens ⊤ (0 : ℝ) ↦ x.val ^ 2 := by
      funext x
      simp [F]
    change transversalityDefectAt 𝓘(ℝ) 𝓘(ℝ) (parametricSliceMap F (0 : ℝ)) {0} ⟨0, trivial⟩ = 1
    rw [hslice_eq, transversalityDefectAt_comp_subtypeVal (f := fun x : ℝ ↦ x ^ 2) ⟨0, trivial⟩]
    exact transversalityDefectAt_sq_zero_real

end Witnesses

end Manifold
