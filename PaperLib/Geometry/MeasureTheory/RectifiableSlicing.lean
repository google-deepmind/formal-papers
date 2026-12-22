module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic
public import TauCeti.MeasureTheory.Function.Coarea.Bochner
public import TauCeti.MeasureTheory.Function.Coarea.Eilenberg
public import TauCeti.MeasureTheory.Function.Coarea.Lipschitz

import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet.Derivative
import TauCeti.Analysis.InnerProductSpace.NormDet.Hyperplane

/-!
# Critical-Set Measurability, Metric Rectifiable Slicing, and Radial Coarea

This module complements `TauCeti.MeasureTheory.Function.Coarea.{Lipschitz,Bochner,Eilenberg}` with:

- The non-surjective derivative locus `MeasureTheory.nonSurjDerivSet` and its Borel measurability.
- Federer's rectifiable slicing theorem `TauCeti.CountablyRectifiable.ae_fiber_countablyRectifiable`
  for countably `k`-rectifiable subsets of an arbitrary extended metric Borel space `X`.
- Radial metric distance coarea on an arbitrary Lebesgue null-measurable subset
  (`MeasureTheory.setLIntegral_eq_setLIntegral_Ioi_sphere`) and spherical slicing of countably
  rectifiable sets in extended metric and metric Borel spaces.

## Main declarations

- `MeasureTheory.nonSurjDerivSet`, `MeasureTheory.nonSurjDerivSet_def`,
  `MeasureTheory.mem_nonSurjDerivSet`, `MeasureTheory.nonSurjDerivSet_eq_empty_of_subsingleton`,
  `MeasureTheory.measurableSet_nonSurjDerivSet`,
  `MeasureTheory.exists_mem_nonSurjDerivSet_euclideanSpace_fin_two`,
  `MeasureTheory.exists_notMem_nonSurjDerivSet_euclideanSpace_fin_two`.
- `TauCeti.CountablyRectifiable.ae_fiber_countablyRectifiable`.
- `MeasureTheory.setLIntegral_eq_setLIntegral_Ioi_sphere`,
  `TauCeti.CountablyRectifiable.ae_Ioi_edist_eq_countablyRectifiable`,
  `TauCeti.CountablyRectifiable.ae_Ioi_inter_sphere_countablyRectifiable`.
-/

@[expose] public section

open MeasureTheory Measure Set Filter Metric Module
open scoped NNReal ENNReal Topology Pointwise

/-! ### Part 1: Non-surjective derivative locus -/

namespace MeasureTheory

section Defs
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The locus where `f : E → F` is Fréchet differentiable over `ℝ` and `fderiv ℝ f x` is not
surjective. -/
def nonSurjDerivSet (f : E → F) : Set E :=
  {x | DifferentiableAt ℝ f x ∧ ¬ Function.Surjective (fderiv ℝ f x)}

/-- Unfolding definition of `MeasureTheory.nonSurjDerivSet`. -/
theorem nonSurjDerivSet_def (f : E → F) : nonSurjDerivSet f =
    {x | DifferentiableAt ℝ f x ∧ ¬ Function.Surjective (fderiv ℝ f x)} := rfl

/-- Membership characterization of `MeasureTheory.nonSurjDerivSet`. -/
@[simp, grind =] theorem mem_nonSurjDerivSet {f : E → F} {x : E} : x ∈ nonSurjDerivSet f ↔
    DifferentiableAt ℝ f x ∧ ¬ Function.Surjective (fderiv ℝ f x) := Iff.rfl

/-- On a subsingleton target `F`, every linear map is surjective, so `nonSurjDerivSet f = ∅`. -/
@[simp] theorem nonSurjDerivSet_eq_empty_of_subsingleton [Subsingleton F] (f : E → F) :
    nonSurjDerivSet f = ∅ := by
  ext x; simp only [mem_nonSurjDerivSet, mem_empty_iff_false, iff_false, not_and, not_not]
  exact fun _ y ↦ ⟨0, Subsingleton.elim _ _⟩
end Defs

section Measurability
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private lemma measurable_normDet_adjoint_fderiv (f : E → F) :
    Measurable fun x : E ↦ (fderiv ℝ f x).adjoint.normDet :=
  (_root_.ContinuousLinearMap.continuous_normDet.comp
    ContinuousLinearMap.adjoint.continuous).measurable.comp (measurable_fderiv ℝ f)

private lemma measurableSet_surjDerivSet (f : E → F) :
    MeasurableSet {x : E | DifferentiableAt ℝ f x ∧ Function.Surjective (fderiv ℝ f x)} := by
  have heq : {x : E | DifferentiableAt ℝ f x ∧ Function.Surjective (fderiv ℝ f x)} =
      {x : E | DifferentiableAt ℝ f x} ∩
        (fun x : E ↦ (fderiv ℝ f x).adjoint.normDet) ⁻¹' Ioi (0 : ℝ) := by
    ext x; rw [mem_ofPred_eq, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi,
      ← ContinuousLinearMap.coe_coe, ← LinearMap.normDet_adjoint_pos_iff,
      ContinuousLinearMap.adjoint_toLinearMap]
  rw [heq]; exact (measurableSet_of_differentiableAt ℝ f).inter
    (measurableSet_Ioi.preimage (measurable_normDet_adjoint_fderiv f))

/-- On finite-dimensional real inner product spaces, `nonSurjDerivSet f` is Borel measurable. -/
theorem measurableSet_nonSurjDerivSet (f : E → F) : MeasurableSet (nonSurjDerivSet f) := by
  have heq : nonSurjDerivSet f = {x : E | DifferentiableAt ℝ f x} \
      {x : E | DifferentiableAt ℝ f x ∧ Function.Surjective (fderiv ℝ f x)} := by
    ext x; simp [mem_nonSurjDerivSet]; tauto
  rw [heq]; exact (measurableSet_of_differentiableAt ℝ f).diff (measurableSet_surjDerivSet f)
end Measurability

section Witnesses
/-- Positive `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)`: the constant zero map into
`ℝ` contains `0` in `nonSurjDerivSet`. -/
theorem exists_mem_nonSurjDerivSet_euclideanSpace_fin_two :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      LipschitzWith 0 f ∧ x ∈ nonSurjDerivSet f := by
  refine ⟨fun _ ↦ 0, 0, LipschitzWith.const 0, differentiableAt_const 0, fun hsurj ↦ ?_⟩
  obtain ⟨v, hv⟩ := hsurj 1; rw [fderiv_const_apply (0 : ℝ)] at hv; exact zero_ne_one hv

/-- Negative `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)`: the first-coordinate
orthogonal projection onto `ℝ` is `1`-Lipschitz with surjective derivative at `0`. -/
theorem exists_notMem_nonSurjDerivSet_euclideanSpace_fin_two :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      LipschitzWith 1 f ∧ DifferentiableAt ℝ f x ∧ x ∉ nonSurjDerivSet f := by
  let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hp_lip : LipschitzWith 1 p := LipschitzWith.of_edist_le fun x y ↦ by
    simpa [p, Function.comp_def] using
      ((LipschitzWith.eval (0 : Fin 2)).comp (PiLp.lipschitzWith_ofLp 2 fun _ ↦ ℝ)) x y
  refine ⟨p, 0, hp_lip, p.differentiableAt, fun hmem ↦ hmem.2 fun r ↦ ?_⟩
  exact ⟨EuclideanSpace.single 0 r, by rw [p.fderiv]; simp [p]⟩
end Witnesses

end MeasureTheory

/-! ### Part 2: Federer's rectifiable slicing theorem in extended metric Borel spaces -/

section RectifiableSlicingHelpers
private lemma countablyRectifiable_fiber_of_approximatesLinearOn
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Ψ : E → F} {L : E →L[ℝ] F} {M : F →L[ℝ] E} {P : Set E} {δ : ℝ≥0}
    (happrox : ApproximatesLinearOn Ψ L P δ) (hM : Function.RightInverse M L)
    (hδ : δ * ‖M‖₊ < 1) (y : F) :
    TauCeti.CountablyRectifiable (finrank ℝ E - finrank ℝ F) (P ∩ Ψ ⁻¹' {y}) := by
  rcases (P ∩ Ψ ⁻¹' {y}).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · rw [hemp]; exact TauCeti.CountablyRectifiable.empty
  set h : E → E := fun x ↦ x + M (Ψ x - L x); have hL (x : E) : L (h x) = Ψ x := by
    change L (x + M (Ψ x - L x)) = Ψ x; rw [map_add, hM (Ψ x - L x), add_sub_cancel]
  have h_approx_id : ApproximatesLinearOn h
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) P (δ * ‖M‖₊) := by
    refine LipschitzOnWith.approximatesLinearOn ?_
    rw [show h - ⇑(ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) = M ∘ (Ψ - ⇑L)
      by ext x; simp [h], mul_comm]
    exact M.lipschitzWith.comp_lipschitzOnWith happrox.lipschitzOnWith
  have hanti : AntilipschitzWith (1 - δ * ‖M‖₊)⁻¹ (P.domRestrict h) := by
    cases subsingleton_or_nontrivial E
    · exact AntilipschitzWith.of_subsingleton
    · simpa using h_approx_id.antilipschitzWith (Or.inr (by simpa using hδ))
  have hinj : InjOn h P := injOn_iff_injective.2 hanti.injective; set g := Function.invFunOn h P
  have hg_left (x : E) (hx : x ∈ P) : g (h x) = x := hinj.leftInvOn_invFunOn hx
  have hlip_g : LipschitzOnWith (1 - δ * ‖M‖₊)⁻¹ g (h '' P) :=
    lipschitzOnWith_iff_restrict.2 (hanti.to_rightInvOn'
      (surjOn_image h P).mapsTo_invFunOn (surjOn_image h P).rightInvOn_invFunOn)
  have hdim_ker :
      finrank ℝ (LinearMap.ker (L : E →ₗ[ℝ] F)) = finrank ℝ E - finrank ℝ F := by
    have := (L : E →ₗ[ℝ] F).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 fun z ↦ ⟨M z, hM z⟩, finrank_top] at this; omega
  let e_ker : EuclideanSpace ℝ (Fin (finrank ℝ E - finrank ℝ F)) ≃ₗᵢ[ℝ]
      LinearMap.ker (L : E →ₗ[ℝ] F) :=
    ((stdOrthonormalBasis ℝ _).reindex (finCongr hdim_ker)).repr.symm
  let ι : EuclideanSpace ℝ (Fin (finrank ℝ E - finrank ℝ F)) → E :=
    fun u ↦ h x₀ + (e_ker u : E)
  have hι_lip : LipschitzWith 1 ι :=
    ((isometry_add_left (h x₀)).comp (isometry_subtypeVal.comp e_ker.isometry)).lipschitzWith
  have hcomp_lip := hlip_g.comp hι_lip.lipschitzOnWith (mapsTo_preimage ι (h '' P))
  refine (TauCeti.CountablyRectifiable.of_lipschitzOnWith hcomp_lip).mono
    fun x ⟨hxP, hxΨ⟩ ↦ ?_
  have hxL : h x - h x₀ ∈ LinearMap.ker (L : E →ₗ[ℝ] F) := by
    rw [LinearMap.mem_ker, map_sub, ContinuousLinearMap.coe_coe, hL x, hL x₀,
      mem_preimage.1 hxΨ, mem_preimage.1 hx₀.2, sub_self]
  let u := e_ker.symm ⟨h x - h x₀, hxL⟩; have hιu : ι u = h x := by simp [ι, u]
  exact ⟨u, show ι u ∈ h '' P from hιu ▸ ⟨x, hxP, rfl⟩,
    by simp [Function.comp_apply, hιu, hg_left x hxP]⟩

private lemma ae_preimage_singleton_countablyRectifiable_of_lipschitzWith
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {K : ℝ≥0} {Ψ : E → F}
    (hΨ : LipschitzWith K Ψ) (hdim : finrank ℝ F ≤ finrank ℝ E) :
    ∀ᵐ y : F, TauCeti.CountablyRectifiable (finrank ℝ E - finrank ℝ F) (Ψ ⁻¹' {y}) := by
  set d := finrank ℝ E - finrank ℝ F
  set R : Set E := {x | DifferentiableAt ℝ Ψ x ∧ Function.Surjective (fderiv ℝ Ψ x)}
  have hex_inv (A : E →L[ℝ] F) : ∃ (M : F →L[ℝ] E) (δ : ℝ≥0), 0 < δ ∧
      (Function.Surjective A → Function.RightInverse M A ∧ δ * ‖M‖₊ < 1) := by
    by_cases hA : Function.Surjective A
    · have hR_inv : A.HasRightInverse := .of_surjective_of_finiteDimensional hA
      refine ⟨hR_inv.rightInverse, (2 * (‖hR_inv.rightInverse‖₊ + 1))⁻¹, by positivity,
        fun _ ↦ ⟨hR_inv.rightInverse_rightInverse, ?_⟩⟩
      rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_inv]; push_cast
      rw [inv_mul_lt_iff₀ (by positivity), mul_one]; linarith [norm_nonneg hR_inv.rightInverse]
    · exact ⟨0, 1, one_pos, fun h' ↦ (hA h').elim⟩
  choose M δ hδ_pos hMδ using hex_inv
  obtain ⟨t, A, _, _, ht_cover, ht_approx, ht_A⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt Ψ R (fderiv ℝ Ψ)
      (fun x hx ↦ hx.1.hasFDerivAt.hasFDerivWithinAt) δ fun B ↦ (hδ_pos B).ne'
  have hR_rect (y : F) : TauCeti.CountablyRectifiable d (R ∩ Ψ ⁻¹' {y}) := by
    have hpiece (n : ℕ) : TauCeti.CountablyRectifiable d ((R ∩ t n) ∩ Ψ ⁻¹' {y}) := by
      rcases R.eq_empty_or_nonempty with hemp | hR_ne
      · simp [hemp]
      obtain ⟨z, hzR, hAz⟩ := ht_A hR_ne n
      obtain ⟨hM_n, hδ_n⟩ := hMδ (A n) (hAz ▸ hzR.2)
      exact countablyRectifiable_fiber_of_approximatesLinearOn (ht_approx n) hM_n hδ_n y
    refine (TauCeti.CountablyRectifiable.iUnion hpiece).mono fun x ⟨hxR, hxΨ⟩ ↦ ?_
    obtain ⟨n, hxn⟩ := mem_iUnion.1 (ht_cover hxR); exact mem_iUnion.2 ⟨n, ⟨hxR, hxn⟩, hxΨ⟩
  have hnd : ∀ᵐ y : F, μHE[d] ({x : E | ¬ DifferentiableAt ℝ Ψ x} ∩ Ψ ⁻¹' {y}) = 0 := by
    have hnull : μHE[finrank ℝ F + d] {x : E | ¬ DifferentiableAt ℝ Ψ x} = 0 := by
      rw [Nat.add_sub_of_le hdim, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
      exact ae_iff.mp (hΨ.ae_differentiableAt (μ := volume))
    exact _root_.LipschitzOnWith.ae_euclideanHausdorffMeasure_inter_preimage_eq_zero
      volume hΨ.lipschitzOnWith hnull
  have hcrit : ∀ᵐ y : F, μHE[d] (MeasureTheory.nonSurjDerivSet Ψ ∩ Ψ ⁻¹' {y}) = 0 :=
    TauCeti.ae_euclideanHausdorffMeasure_inter_preimage_eq_zero_of_not_surjective_fderiv
      (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.2)
  filter_upwards [hcrit, hnd] with y hyc hynd
  refine ((hR_rect y).union (TauCeti.CountablyRectifiable.of_null
    (measure_union_null hyc hynd))).mono fun x hx ↦ ?_
  by_cases hxR : x ∈ R
  · exact Or.inl ⟨hxR, hx⟩
  · by_cases hd : DifferentiableAt ℝ Ψ x
    · exact Or.inr (Or.inl ⟨⟨hd, fun hsj ↦ hxR ⟨hd, hsj⟩⟩, hx⟩)
    · exact Or.inr (Or.inr ⟨hd, hx⟩)
end RectifiableSlicingHelpers

namespace TauCeti.CountablyRectifiable
section Slicing
variable {X F : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- **Federer's rectifiable slicing theorem.** For countably `k`-rectifiable `M ⊆ X` in an
extended metric Borel space `X` and `K`-Lipschitz `f : X → F` on `M` with `finrank ℝ F ≤ k`,
`M ∩ f ⁻¹' {y}` is countably `(k - finrank ℝ F)`-rectifiable for Lebesgue-a.e. `y : F`. -/
theorem ae_fiber_countablyRectifiable {k : ℕ} {M : Set X} {K : ℝ≥0} {f : X → F}
    (hM : CountablyRectifiable k M) (hf : LipschitzOnWith K f M) (hdim : finrank ℝ F ≤ k) :
    ∀ᵐ y : F, CountablyRectifiable (k - finrank ℝ F) (M ∩ f ⁻¹' {y}) := by
  classical
  set d := k - finrank ℝ F; obtain ⟨A, φ, hφ_lip, hcover⟩ := countablyRectifiable_iff.mp hM
  choose L hL using hφ_lip
  let B (i : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
    {u | ∃ hu : u ∈ A i, φ i ⟨u, hu⟩ ∈ M}
  let ψ (i : ℕ) (u : B i) : X := φ i ⟨u.val, u.property.choose⟩
  have hψ_mem (i : ℕ) (u : B i) : ψ i u ∈ M := u.property.choose_spec
  have hψ_lip (i : ℕ) : LipschitzWith (L i) (ψ i) := by
    simpa only [mul_one, Function.comp_def] using
      (hL i).comp ((LipschitzWith.subtypeVal (B i)).subtype_mk (fun u ↦ u.property.choose))
  have hN_null : μHE[finrank ℝ F + d] (M \ ⋃ i, range (ψ i)) = 0 := by
    rw [Nat.add_sub_of_le hdim]; refine measure_mono_null (t := M \ ⋃ i, range (φ i))
      (fun x hx ↦ ⟨hx.1, fun hxφ ↦ ?_⟩) hcover
    obtain ⟨i, u, rfl⟩ :=
        mem_iUnion.1 hxφ; exact hx.2 (mem_iUnion.2 ⟨i, ⟨u.val, ⟨u.property, hx.1⟩⟩, rfl⟩)
  have hN_fib := _root_.LipschitzOnWith.ae_euclideanHausdorffMeasure_inter_preimage_eq_zero
    volume (hf.mono sdiff_subset) hN_null
  have hpatch (i : ℕ) : ∀ᵐ y : F, CountablyRectifiable d (range (ψ i) ∩ f ⁻¹' {y}) := by
    let g_raw := Function.extend (Subtype.val : B i → EuclideanSpace ℝ (Fin k))
      (fun u ↦ f (ψ i u)) 0
    have hg_raw_eq (u : B i) : g_raw u.val = f (ψ i u) := Subtype.val_injective.extend_apply _ _ u
    have hg_raw_lip : LipschitzOnWith (K * L i) g_raw (B i) := fun u₁ hu₁ u₂ hu₂ ↦ by
      rw [hg_raw_eq ⟨u₁, hu₁⟩, hg_raw_eq ⟨u₂, hu₂⟩]
      exact (hf (hψ_mem i ⟨u₁, hu₁⟩) (hψ_mem i ⟨u₂, hu₂⟩)).trans <| by
        rw [ENNReal.coe_mul, mul_assoc]; gcongr; exact hψ_lip i ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
    obtain ⟨Ψ, hΨ_lip, hΨ_eq⟩ := hg_raw_lip.extend_finite_dimension
    have hΨ_fib := ae_preimage_singleton_countablyRectifiable_of_lipschitzWith hΨ_lip
      (by simpa only [finrank_euclideanSpace_fin] using hdim)
    rw [finrank_euclideanSpace_fin] at hΨ_fib
    filter_upwards [hΨ_fib] with y hy
    have hsub_rect : CountablyRectifiable d
        ((Subtype.val : B i → EuclideanSpace ℝ (Fin k)) ⁻¹' (B i ∩ Ψ ⁻¹' {y})) := by
      rw [← isometry_image_iff isometry_subtypeVal]
      exact (hy.mono inter_subset_right).mono (image_preimage_subset _ _)
    refine (hsub_rect.image (hψ_lip i).lipschitzOnWith).mono fun x hx ↦ ?_
    rcases hx with ⟨⟨u, rfl⟩, hxf⟩
    exact ⟨u, ⟨u.property, show Ψ u.val =
        y by rw [← hΨ_eq u.property, hg_raw_eq u]; exact hxf⟩, rfl⟩
  filter_upwards [hN_fib, ae_all_iff.2 hpatch] with y hyN hyP
  refine ((of_null hyN).union (iUnion hyP)).mono fun x ⟨hxM, hxf⟩ ↦ ?_
  by_cases hxU : x ∈ ⋃ i, range (ψ i)
  · obtain ⟨i, hxi⟩ := mem_iUnion.1 hxU; exact Or.inr (mem_iUnion.2 ⟨i, hxi, hxf⟩)
  · exact Or.inl ⟨⟨hxM, hxU⟩, hxf⟩
end Slicing
end TauCeti.CountablyRectifiable

/-! ### Part 3: Metric distance coarea and spherical slicing -/

namespace MeasureTheory

private lemma normDet_adjoint_fderiv_dist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x₀ x : E) (hx : x ≠ x₀) :
    (fderiv ℝ (fun z : E ↦ dist z x₀) x).adjoint.normDet = 1 := by
  have hfn : (fun z : E ↦ dist z x₀) = fun z : E ↦ ‖z - x₀‖ :=
    funext fun z ↦ dist_eq_norm z x₀
  rw [hfn]; have hsub : x - x₀ ≠ 0 := sub_ne_zero.2 hx; have _ : Nontrivial E := ⟨⟨_, 0, hsub⟩⟩
  have hd_norm := (differentiableAt_id (𝕜 := ℝ)).norm ℝ hsub
  have hd_comp : HasFDerivAt (fun z : E ↦ ‖z - x₀‖)
      ((fderiv ℝ (‖·‖ : E → ℝ) (x - x₀)).comp (ContinuousLinearMap.id ℝ E)) x :=
    hd_norm.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)
  rw [hd_comp.fderiv, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.normDet_adjoint_eq_norm, norm_fderiv_norm hd_norm]

/-- **Radial metric distance coarea formula.** On a finite-dimensional real inner product space
`E` (`1 ≤ finrank ℝ E`), for `x₀ : E`, Lebesgue null-measurable `s ⊆ E`, and Borel measurable
`g : E → ℝ≥0∞`, integrating `g` over `s` equals integrating over `r ∈ Ioi (0 : ℝ)` the
`(finrank ℝ E - 1)`-dimensional spherical integrals of `g` on `s ∩ sphere x₀ r`. -/
theorem setLIntegral_eq_setLIntegral_Ioi_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 1 ≤ finrank ℝ E) (x₀ : E)
    {s : Set E} (hs : NullMeasurableSet s volume) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in s, g x =
      ∫⁻ r in Ioi (0 : ℝ),
        ∫⁻ x in s ∩ sphere x₀ r, g x ∂μHE[finrank ℝ E - 1] := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  have hlip : LipschitzWith 1 (fun x : E ↦ dist x x₀) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq]; exact abs_dist_sub_le x y x₀
  have hco := hlip.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
    hs hg.aemeasurable
  rw [finrank_self] at hco; have hlhs : ∫⁻ x in s,
      ENNReal.ofReal (fderiv ℝ (fun z : E ↦ dist z x₀) x).adjoint.normDet * g x =
      ∫⁻ x in s, g x := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton x₀)] with x hx
    rw [normDet_adjoint_fderiv_dist x₀ x hx, ENNReal.ofReal_one, one_mul]
  have hrhs : (∫⁻ r : ℝ,
        ∫⁻ x in s ∩ (fun z : E ↦ dist z x₀) ⁻¹' {r}, g x ∂μHE[finrank ℝ E - 1]) =
      ∫⁻ r in Ioi (0 : ℝ),
        ∫⁻ x in s ∩ sphere x₀ r, g x ∂μHE[finrank ℝ E - 1] := by
    rw [← lintegral_indicator measurableSet_Ioi]; refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with r hr
    rcases lt_trichotomy r 0 with hlt | rfl | hgt
    · have hemp : (fun z : E ↦ dist z x₀) ⁻¹' {r} = ∅ :=
        eq_empty_of_forall_notMem fun z hz ↦
          (hlt.trans_le dist_nonneg).ne' (mem_singleton_iff.1 hz)
      rw [indicator_of_notMem (not_lt.2 hlt.le), hemp, inter_empty, setLIntegral_empty]
    · exact (hr rfl).elim
    · rw [indicator_of_mem hgt]; rfl
  rw [← hlhs, hco, hrhs]

end MeasureTheory

namespace TauCeti.CountablyRectifiable

private lemma lipschitzWith_min_edist {X : Type*} [EMetricSpace X] (x₀ : X) (R : ℝ≥0) :
    LipschitzWith 1 (fun x : X ↦ (min (edist x x₀) (R : ℝ≥0∞)).toReal) := fun x y ↦ by
  rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
  rcases eq_or_ne (edist x y) ∞ with hxy | hxy
  · simp [hxy]
  have hne (z : X) : min (edist z x₀) (R : ℝ≥0∞) ≠ ∞ :=
    ((min_le_right _ _).trans_lt ENNReal.coe_lt_top).ne
  have hle_dir (u v : X) (huv : edist u v ≠ ∞) :
      (min (edist u x₀) (R : ℝ≥0∞)).toReal -
          (min (edist v x₀) (R : ℝ≥0∞)).toReal ≤ (edist u v).toReal := by
    rw [sub_le_iff_le_add, ← ENNReal.toReal_add huv (hne v)]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨huv, hne v⟩) ?_
    rcases le_total (edist v x₀) (R : ℝ≥0∞) with hle | hle
    · rw [min_eq_left hle]; exact (min_le_left _ _).trans (edist_triangle u v x₀)
    · rw [min_eq_right hle]; exact (min_le_right _ _).trans le_add_self
  rw [← ENNReal.ofReal_toReal hxy]; exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.2
    ⟨hle_dir x y hxy, edist_comm x y ▸ hle_dir y x (edist_comm x y ▸ hxy)⟩)

/-- **Spherical slicing of countably rectifiable sets in extended metric Borel spaces.** For
countably `k`-rectifiable `M ⊆ X` (`1 ≤ k`) in extended metric Borel space `X` and `x₀ : X`,
the level set `{x ∈ M | edist x x₀ = ENNReal.ofReal r}` is countably `(k - 1)`-rectifiable in
`X` for Lebesgue-almost every `r ∈ Ioi (0 : ℝ)`. -/
theorem ae_Ioi_edist_eq_countablyRectifiable {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {k : ℕ} (hk : 1 ≤ k) {M : Set X} (hM : CountablyRectifiable k M) (x₀ : X) :
    ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi 0),
      CountablyRectifiable (k - 1) {x ∈ M | edist x x₀ = ENNReal.ofReal r} := by
  have hdim : finrank ℝ ℝ ≤ k := by simpa only [finrank_self] using hk
  have htrunc (N : ℕ) : ∀ᵐ r : ℝ, CountablyRectifiable (k - 1)
      (M ∩ (fun x : X ↦
        (min (edist x x₀) (((N + 1 : ℝ≥0) : ℝ≥0∞))).toReal) ⁻¹' {r}) := by
    simpa only [finrank_self] using hM.ae_fiber_countablyRectifiable
      (lipschitzWith_min_edist x₀ (N + 1)).lipschitzOnWith hdim
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.2 htrunc] with r hr hr_pos
  obtain ⟨N, hN⟩ := exists_nat_gt r; have hr_lt : r < ((N + 1 : ℝ≥0) : ℝ) := by push_cast; linarith
  refine (hr N).mono fun x ⟨hxM, hx_edist⟩ ↦ ⟨hxM, ?_⟩
  simp only [mem_preimage, mem_singleton_iff, hx_edist]
  rw [min_eq_left (ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal hr_lt.le),
    ENNReal.toReal_ofReal (mem_Ioi.1 hr_pos).le]

/-- **Spherical slicing of countably rectifiable sets in metric Borel spaces.** For countably
`k`-rectifiable `M ⊆ X` (`1 ≤ k`) in a metric Borel space `X` and `x₀ : X`, the slice
`M ∩ sphere x₀ r` is countably `(k - 1)`-rectifiable in `X` for Lebesgue-almost every
`r ∈ Ioi (0 : ℝ)`. -/
theorem ae_Ioi_inter_sphere_countablyRectifiable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {k : ℕ} (hk : 1 ≤ k) {M : Set X} (hM : CountablyRectifiable k M) (x₀ : X) :
    ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi 0),
      CountablyRectifiable (k - 1) (M ∩ sphere x₀ r) := by
  filter_upwards [hM.ae_Ioi_edist_eq_countablyRectifiable hk x₀,
    ae_restrict_mem measurableSet_Ioi] with r hr _
  exact hr.mono fun x ⟨hxM, hxs⟩ ↦ ⟨hxM, by rw [edist_dist, mem_sphere.1 hxs]⟩

end TauCeti.CountablyRectifiable
