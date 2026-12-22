/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.Transversality.Thom
public import TauCeti.Geometry.Manifold.Sard.Basic

/-!
# Measure-Theoretic Parametric Transversality and Parameterized Sard Theorem

This module proves the **measure-theoretic Thom parametric transversality theorem** and the
**parameterized Sard theorem** for smooth (`C^∞`) parametric families `F : U → Y` on open
subsets `U ⊆ X × A` of products of finite-dimensional boundaryless `C^∞` real manifolds.
All results are proved unconditionally under standard Lean axioms.

1. **Measure-theoretic parametric transversality**
   (`Manifold.isNullSet_not_isTransverseToSubmanifold_parametricSliceMap`): if `F : U → Y` is `C^∞`
   on a Lindelöf open set `U ⊆ X × A` and transverse to a `d`-dimensional `C^∞` embedded
   submanifold `Z ⊆ Y`, then the set of parameters `a : A` for which the slice map
   `Manifold.parametricSliceMap F a` fails to be transverse to `Z` is chartwise Haar-null
   (`TauCeti.IsNullSet I_A`). Consequently, the set of transverse parameters is dense in `A`
   (`Manifold.dense_setOf_isTransverseToSubmanifold_parametricSliceMap_of_isNullSet`) without
   requiring a Baire or Hausdorff hypothesis on `A`.
2. **Parameterized Sard theorem**
   (`Manifold.isNullSet_not_isRegularValue_parametricSliceMap`,
   `Manifold.dense_setOf_isRegularValue_parametricSliceMap`,
   `Manifold.ae_isRegularValue_parametricSliceMap`): specializing `Z = {y}`, if `y : Y` is
   a regular value of `F : U → Y`, then for all parameters `a : A` outside a chartwise null set
   (and hence on a dense subset of `A`, and `volume`-almost everywhere when `A = E_A` carries a
   Borel additive Haar measure), `y` is a regular value of `Manifold.parametricSliceMap F a`.
3. **Product-domain parameterized Sard theorem**
   (`Manifold.isNullSet_not_isRegularValue_prod`, `Manifold.dense_setOf_isRegularValue_prod`,
   `Manifold.ae_isRegularValue_prod`): on a Lindelöf product open set `U_X ×ˢ W ⊆ X × A`, if
   `y : Y` is a regular value of `F`, then the set of parameters `a ∈ W` for which `y` is not a
   regular value of `x ↦ F (x, a)` is chartwise null in `A`, the good parameters `a : W` are
   dense in `W`, and when `A = E_A` carries a Borel additive Haar measure, `y` is a regular value
   of `x ↦ F (x, a)` for `volume`-almost every `a ∈ W`.
4. **Nontrivial witness**: for `F (x, a) = x ^ 2 + a` on `ℝ × ℝ` and regular value `y = 0`, the
   bad parameter set is chartwise Lebesgue-null in `ℝ`, `a = 0` fails, and `a = 1` succeeds.

## Main results

- `Manifold.isNullSet_not_isTransverseToSubmanifold_parametricSliceMap`,
  `Manifold.dense_setOf_isTransverseToSubmanifold_parametricSliceMap_of_isNullSet`:
  measure-theoretic parametric transversality and density of transverse parameters.
- `Manifold.isNullSet_not_isRegularValue_parametricSliceMap`,
  `Manifold.dense_setOf_isRegularValue_parametricSliceMap`,
  `Manifold.ae_isRegularValue_parametricSliceMap`: parameterized Sard theorem in null-set,
  dense, and almost-everywhere forms.
- `Manifold.isNullSet_not_isRegularValue_prod`,
  `Manifold.dense_setOf_isRegularValue_prod`,
  `Manifold.ae_isRegularValue_prod`: product-domain parameterized Sard theorem in null-set,
  dense, and almost-everywhere forms.
- `Manifold.isNullSet_not_isRegularValue_add_sq`,
  `Manifold.not_isRegularValue_add_sq_zero`,
  `Manifold.isRegularValue_add_sq_one`: quadratic-family witness on `ℝ × ℝ → ℝ`.

## References

- R. Abraham, *Transversality in manifolds of mappings*, Bull. Amer. Math. Soc. **69** (1963),
  470–474, `doi:10.1090/s0002-9904-1963-10969-6`.
- R. Abraham and J. Robbin, *Transversal Mappings and Flows*, W. A. Benjamin, New York–Amsterdam,
  1967, Chapter 4, Theorem 19.1.
- S.-N. Chow, J. Mallet-Paret, and J. A. Yorke, *Finding zeroes of maps: homotopy methods that are
  constructive with probability one*, Math. Comp. **32** (1978), 887–899,
  `doi:10.1090/S0025-5718-1978-0492046-9`, Theorem 2.1.
- H. Federer, *Geometric Measure Theory*, Springer, 1996, `doi:10.1007/978-3-642-62010-2`.
- M. W. Hirsch, *Differential Topology*, Springer, 1976, `doi:10.1007/978-1-4684-9449-5`.
- A. Sard, *The measure of the critical values of differentiable maps*, Bull. Amer. Math. Soc.
  **48** (1942), 883–890, `doi:10.1090/s0002-9904-1942-07811-6`.
* A. Dutta, Bharat Kumar, Deepmala, A. K. Das, *Solution of Tensor Complementarity Problem Using
  Homotopy Function*, arXiv:2205.02042 (2022) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped ContDiff Manifold

namespace Manifold

/-! ### Internal topological helpers -/

section Helpers

/-- Any Lindelöf charted space modeled on a finite-dimensional real normed space is hereditarily
Lindelöf. -/
private theorem hereditarilyLindelofSpace_of_chartedSpace_lindelof
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [LindelofSpace M] :
    HereditarilyLindelofSpace M := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : SecondCountableTopology H := I.isClosedEmbedding.isEmbedding.secondCountableTopology
  obtain ⟨c, hc, hcov⟩ := LindelofSpace.elim_nhds_subcover
    (fun x : M ↦ (chartAt H x).source) fun x ↦ chart_source_mem_nhds H x
  refine ⟨fun s _ ↦ ?_⟩
  have hseq : s = ⋃ x ∈ c, s ∩ (chartAt H x).source := by
    rw [← inter_iUnion₂, hcov, inter_univ]
  rw [hseq]
  refine hc.isLindelof_biUnion fun x _ ↦ ?_
  have hu_sub : (chartAt H x) '' (s ∩ (chartAt H x).source) ⊆ (chartAt H x).target :=
    ((chartAt H x).mapsTo.mono_left inter_subset_right).image_subset
  have hu_img :
      (chartAt H x).symm '' ((chartAt H x) '' (s ∩ (chartAt H x).source)) =
        s ∩ (chartAt H x).source :=
    ((chartAt H x).leftInvOn.mono inter_subset_right).image_image
  change IsLindelof (s ∩ (chartAt H x).source)
  rw [← hu_img]
  exact (HereditarilyLindelofSpace.isLindelof _).image_of_continuousOn
    ((chartAt H x).continuousOn_symm.mono hu_sub)

end Helpers

/-! ### Measure-theoretic parametric transversality and parameterized Sard theorem -/

section MeasureParametric

variable {E_X H_X X E_A H_A A E_Y H_Y Y : Type*}
  [NormedAddCommGroup E_X] [NormedSpace ℝ E_X] [FiniteDimensional ℝ E_X]
  [TopologicalSpace H_X] {I_X : ModelWithCorners ℝ E_X H_X} [I_X.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H_X X] [IsManifold I_X ∞ X]
  [NormedAddCommGroup E_A] [NormedSpace ℝ E_A] [FiniteDimensional ℝ E_A]
  [MeasurableSpace E_A] [BorelSpace E_A]
  [TopologicalSpace H_A] {I_A : ModelWithCorners ℝ E_A H_A} [I_A.Boundaryless]
  [TopologicalSpace A] [ChartedSpace H_A A] [IsManifold I_A ∞ A]
  [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
  [TopologicalSpace H_Y] {J : ModelWithCorners ℝ E_Y H_Y} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H_Y Y] [IsManifold J ∞ Y]

/-- **Measure-Theoretic Thom Parametric Transversality Theorem.** Let `X`, `A`, `Y` be
finite-dimensional boundaryless `C^∞` real manifolds, `U ⊆ X × A` a Lindelöf open set (for
instance when `X` and `A` are second-countable), `F : U → Y` a `C^∞` map, and `Z ⊆ Y` a
`d`-dimensional `C^∞` embedded submanifold. If `F` is transverse to `Z`, then the set of
parameters `a : A` for which the slice map `parametricSliceMap F a` fails to be transverse to `Z`
is chartwise Haar-null in `A`. -/
theorem isNullSet_not_isTransverseToSubmanifold_parametricSliceMap
    {U : TopologicalSpace.Opens (X × A)} [LindelofSpace U]
    {F : U → Y} (hF : ContMDiff (I_X.prod I_A) J ∞ F)
    {d : ℕ} {Z : Set Y} (hZ : IsEmbeddedSubmanifold J ∞ d Z)
    (htrans : IsTransverseToSubmanifold (I_X.prod I_A) J F Z) :
    TauCeti.IsNullSet I_A
      {a : A | ¬ IsTransverseToSubmanifold I_X J (parametricSliceMap F a) Z} := by
  by_cases hne : (F ⁻¹' Z).Nonempty
  · -- Step 1: Equip the nonempty transverse preimage `B = F⁻¹(Z)` with its induced smooth manifold
    -- structure and observe that `B` is Lindelöf as a subspace of the hereditarily Lindelöf `U`.
    let U' : TopologicalSpace.Opens U := ⊤
    let F' : U' → Y := fun v ↦ F v.val
    let B : Set U' := F' ⁻¹' Z
    have hF' : ContMDiff (I_X.prod I_A) J ∞ F' := hF.comp contMDiff_subtypeVal
    have htrans' : IsTransverseToSubmanifold (I_X.prod I_A) J F' Z := htrans.comp_subtypeVal
    obtain ⟨u₀, hu₀⟩ := hne
    have hne' : B.Nonempty := ⟨⟨u₀, trivial⟩, hu₀⟩
    have hr1 : (1 : ℕ∞ω) ≤ ∞ := by simp
    have hB_sub : IsEmbeddedSubmanifold (I_X.prod I_A) ∞
        (Module.finrank ℝ (E_X × E_A) + d - Module.finrank ℝ E_Y) B :=
      hZ.preimage_of_isTransverseToSubmanifold_of_nonempty hr1 hF' htrans' hne'
    obtain ⟨C, hB_man, hEmb⟩ := hB_sub.exists_inducedManifold_isSmoothEmbedding hr1
    let _ := C
    let _ := hB_man
    let dim_B := Module.finrank ℝ (E_X × E_A) + d - Module.finrank ℝ E_Y
    let π_B : B → A := fun q ↦ q.val.val.val.2
    have hπ_cont : ContMDiff 𝓘(ℝ, Fin dim_B → ℝ) I_A ∞ π_B :=
      contMDiff_snd.comp (contMDiff_subtypeVal.comp (contMDiff_subtypeVal.comp hEmb.contMDiff))
    have hU_hered : HereditarilyLindelofSpace U :=
      hereditarilyLindelofSpace_of_chartedSpace_lindelof (I_X.prod I_A)
    have hB_lin : LindelofSpace B := inferInstance
    -- Step 2: Apply Sard's theorem to the smooth parameter projection `π_B : B → A`.
    have hnull_crit :
        TauCeti.IsNullSet I_A
          (π_B '' {b : B | ¬ TauCeti.IsRegularPoint 𝓘(ℝ, Fin dim_B → ℝ) I_A π_B b}) :=
      hπ_cont.isNullSet_image_criticalPoints (by simp)
    -- Step 3: Every parameter where the slice fails transversality is a critical value of `π_B`.
    refine hnull_crit.mono fun a ha ↦ ?_
    rw [mem_ofPred_eq, isTransverseToSubmanifold_def] at ha
    push Not at ha
    obtain ⟨x, hx⟩ := ha
    have hxZ : parametricSliceMap F a x ∈ Z := by
      by_contra hnot
      exact hx (isTransverseToSubmanifoldAt_of_notMem hnot)
    have hFxZ : F ⟨(x.val, a), x.property⟩ ∈ Z := by
      simpa only [parametricSliceMap_apply] using hxZ
    let b : B := ⟨⟨⟨(x.val, a), x.property⟩, trivial⟩, hFxZ⟩
    have hb_crit : ¬ TauCeti.IsRegularPoint 𝓘(ℝ, Fin dim_B → ℝ) I_A π_B b :=
      (not_isRegularPoint_snd_on_preimage_iff hr1 hF hZ htrans' hEmb
        (by simp) b).2 hx
    exact ⟨b, hb_crit, rfl⟩
  · -- When `F⁻¹(Z) = ∅`, every slice map is vacuously transverse to `Z`.
    have hempty :
        {a : A | ¬ IsTransverseToSubmanifold I_X J (parametricSliceMap F a) Z} = ∅ := by
      ext a
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not,
        isTransverseToSubmanifold_def]
      intro x
      refine isTransverseToSubmanifoldAt_of_notMem fun hmem ↦ hne ⟨⟨(x.val, a), x.property⟩, ?_⟩
      simpa only [mem_preimage, parametricSliceMap_apply] using hmem
    rw [hempty, TauCeti.isNullSet_iff]
    intro a μ _
    simp

/-- **Density of transverse parameters from nullity.** Under the hypotheses of
`Manifold.isNullSet_not_isTransverseToSubmanifold_parametricSliceMap`, the set of parameters
`a : A` for which `Manifold.parametricSliceMap F a` is transverse to `Z` is dense in `A` (with no
Baire or Hausdorff assumption on `A`). -/
theorem dense_setOf_isTransverseToSubmanifold_parametricSliceMap_of_isNullSet
    {U : TopologicalSpace.Opens (X × A)} [LindelofSpace U]
    {F : U → Y} (hF : ContMDiff (I_X.prod I_A) J ∞ F)
    {d : ℕ} {Z : Set Y} (hZ : IsEmbeddedSubmanifold J ∞ d Z)
    (htrans : IsTransverseToSubmanifold (I_X.prod I_A) J F Z) :
    Dense {a : A | IsTransverseToSubmanifold I_X J (parametricSliceMap F a) Z} := by
  simpa only [compl_ofPred, not_not] using
    (isNullSet_not_isTransverseToSubmanifold_parametricSliceMap hF hZ htrans).dense_compl

/-- **Parameterized Sard Theorem (null-set form).** Let `X`, `A`, `Y` be finite-dimensional
boundaryless `C^∞` real manifolds, `U ⊆ X × A` a Lindelöf open set, and `F : U → Y` a `C^∞` map.
If `y : Y` is a regular value of `F`, then the set of parameters `a : A` for which `y` fails to
be a regular value of the slice map `Manifold.parametricSliceMap F a` is chartwise Haar-null in
`A`. -/
theorem isNullSet_not_isRegularValue_parametricSliceMap
    {U : TopologicalSpace.Opens (X × A)} [LindelofSpace U]
    {F : U → Y} (hF : ContMDiff (I_X.prod I_A) J ∞ F)
    {y : Y} (hy : TauCeti.IsRegularValue (I_X.prod I_A) J F y) :
    TauCeti.IsNullSet I_A
      {a : A | ¬ TauCeti.IsRegularValue I_X J (parametricSliceMap F a) y} := by
  have heq :
      {a : A | ¬ TauCeti.IsRegularValue I_X J (parametricSliceMap F a) y} =
        {a : A | ¬ IsTransverseToSubmanifold I_X J (parametricSliceMap F a) ({y} : Set Y)} := by
    ext a
    simp only [mem_ofPred_eq, isTransverseToSubmanifold_singleton_iff]
  rw [heq]
  exact isNullSet_not_isTransverseToSubmanifold_parametricSliceMap hF
    (isEmbeddedSubmanifold_singleton y) (isTransverseToSubmanifold_singleton_iff.2 hy)

/-- **Parameterized Sard Theorem (dense form).** Under the hypotheses of
`Manifold.isNullSet_not_isRegularValue_parametricSliceMap`, the set of parameters `a : A` for
which `y` is a regular value of `Manifold.parametricSliceMap F a` is dense in `A`. -/
theorem dense_setOf_isRegularValue_parametricSliceMap
    {U : TopologicalSpace.Opens (X × A)} [LindelofSpace U]
    {F : U → Y} (hF : ContMDiff (I_X.prod I_A) J ∞ F)
    {y : Y} (hy : TauCeti.IsRegularValue (I_X.prod I_A) J F y) :
    Dense {a : A | TauCeti.IsRegularValue I_X J (parametricSliceMap F a) y} := by
  simpa only [compl_ofPred, not_not] using
    (isNullSet_not_isRegularValue_parametricSliceMap hF hy).dense_compl

/-- **Parameterized Sard Theorem on product open domains (null-set form).** Let `U_X : Opens X`
and `W : Opens A` be open sets such that `U_X ×ˢ W` is Lindelöf, and let `F : U_X ×ˢ W → Y` be a
`C^∞` map with regular value `y : Y`. Then the set of parameters `a : A` lying in `W` for which
`y` fails to be a regular value of `x ↦ F (x, a)` on `U_X` is chartwise Haar-null in `A`. -/
theorem isNullSet_not_isRegularValue_prod
    {U_X : TopologicalSpace.Opens X} {W : TopologicalSpace.Opens A}
    [LindelofSpace (⟨(U_X : Set X) ×ˢ (W : Set A), U_X.is_open'.prod W.is_open'⟩ :
      TopologicalSpace.Opens (X × A))]
    {F : (⟨(U_X : Set X) ×ˢ (W : Set A), U_X.is_open'.prod W.is_open'⟩ :
      TopologicalSpace.Opens (X × A)) → Y}
    (hF : ContMDiff (I_X.prod I_A) J ∞ F)
    {y : Y} (hy : TauCeti.IsRegularValue (I_X.prod I_A) J F y) :
    TauCeti.IsNullSet I_A
      {a : A | ∃ ha : a ∈ W,
        ¬ TauCeti.IsRegularValue I_X J (fun x : U_X ↦ F ⟨(x.val, a), x.property, ha⟩) y} := by
  have heq :
      {a : A | ∃ ha : a ∈ W,
          ¬ TauCeti.IsRegularValue I_X J (fun x : U_X ↦ F ⟨(x.val, a), x.property, ha⟩) y} =
        {a : A | ¬ TauCeti.IsRegularValue I_X J (parametricSliceMap F a) y} := by
    ext a
    simp only [mem_ofPred_eq]
    by_cases ha : a ∈ W
    · simp only [ha, exists_true_left, ← isTransverseToSubmanifold_singleton_iff,
        isTransverseToSubmanifold_parametricSliceMap_prod_iff ha]
    · simp only [ha, IsEmpty.exists_iff, false_iff, not_not, TauCeti.isRegularValue_iff]
      intro x _
      exact absurd x.property.2 ha
  rw [heq]
  exact isNullSet_not_isRegularValue_parametricSliceMap hF hy

/-- **Parameterized Sard Theorem on product open domains (dense form in `W`).** Under the
hypotheses of `Manifold.isNullSet_not_isRegularValue_prod`, the set of parameters `a : W` for which
`y` is a regular value of `x ↦ F (x, a)` on `U_X` is dense in `W`. -/
theorem dense_setOf_isRegularValue_prod
    {U_X : TopologicalSpace.Opens X} {W : TopologicalSpace.Opens A}
    [LindelofSpace (⟨(U_X : Set X) ×ˢ (W : Set A), U_X.is_open'.prod W.is_open'⟩ :
      TopologicalSpace.Opens (X × A))]
    {F : (⟨(U_X : Set X) ×ˢ (W : Set A), U_X.is_open'.prod W.is_open'⟩ :
      TopologicalSpace.Opens (X × A)) → Y}
    (hF : ContMDiff (I_X.prod I_A) J ∞ F)
    {y : Y} (hy : TauCeti.IsRegularValue (I_X.prod I_A) J F y) :
    Dense {a : W | TauCeti.IsRegularValue I_X J
        (fun x : U_X ↦ F ⟨(x.val, a.val), x.property, a.property⟩) y} := by
  have hd :
      Dense ({a : A | ∃ ha : a ∈ W,
        ¬ TauCeti.IsRegularValue I_X J (fun x : U_X ↦ F ⟨(x.val, a), x.property, ha⟩) y}ᶜ) :=
    (isNullSet_not_isRegularValue_prod hF hy).dense_compl
  rw [dense_iff_inter_open]
  intro V hV ⟨a₀, ha₀⟩
  have hopen_img : IsOpen ((Subtype.val : W → A) '' V) := W.is_open'.isOpenMap_subtypeVal V hV
  have hne_img : ((Subtype.val : W → A) '' V).Nonempty := ⟨a₀.val, a₀, ha₀, rfl⟩
  obtain ⟨_, ⟨a, haV, rfl⟩, ha_not_bad⟩ := hd.inter_open_nonempty _ hopen_img hne_img
  refine ⟨a, haV, ?_⟩
  rw [mem_ofPred_eq]
  by_contra hnot
  exact ha_not_bad ⟨a.property, hnot⟩

end MeasureParametric

section MeasureParametricAE

open MeasureTheory

variable {E_X H_X X E_A E_Y H_Y Y : Type*}
  [NormedAddCommGroup E_X] [NormedSpace ℝ E_X] [FiniteDimensional ℝ E_X]
  [TopologicalSpace H_X] {I_X : ModelWithCorners ℝ E_X H_X} [I_X.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H_X X] [IsManifold I_X ∞ X]
  [NormedAddCommGroup E_A] [NormedSpace ℝ E_A] [FiniteDimensional ℝ E_A]
  [MeasureSpace E_A] [BorelSpace E_A]
  [Measure.IsAddHaarMeasure (volume : Measure E_A)]
  [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
  [TopologicalSpace H_Y] {J : ModelWithCorners ℝ E_Y H_Y} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H_Y Y] [IsManifold J ∞ Y]

/-- **Parameterized Sard Theorem (almost-everywhere form).** Let `X` and `Y` be finite-dimensional
boundaryless `C^∞` real manifolds, `E_A` a finite-dimensional real normed space equipped with a
Borel additive Haar measure `volume`, `U ⊆ X × E_A` a Lindelöf open set, and `F : U → Y` a `C^∞`
map. If `y : Y` is a regular value of `F`, then for `volume`-almost every `a : E_A`, `y` is a
regular value of `Manifold.parametricSliceMap F a`. -/
theorem ae_isRegularValue_parametricSliceMap
    {U : TopologicalSpace.Opens (X × E_A)} [LindelofSpace U]
    {F : U → Y} (hF : ContMDiff (I_X.prod 𝓘(ℝ, E_A)) J ∞ F)
    {y : Y} (hy : TauCeti.IsRegularValue (I_X.prod 𝓘(ℝ, E_A)) J F y) :
    ∀ᵐ a ∂(volume : Measure E_A),
      TauCeti.IsRegularValue I_X J (parametricSliceMap F a) y := by
  have hnull := isNullSet_not_isRegularValue_parametricSliceMap hF hy
  have hvol :
      (volume : Measure E_A)
        {a : E_A | ¬ TauCeti.IsRegularValue I_X J (parametricSliceMap F a) y} = 0 := by
    simpa using hnull.chartwise (0 : E_A) (volume : Measure E_A)
  simpa [ae_iff] using hvol

/-- **Parameterized Sard Theorem on product open domains (almost-everywhere form on `W`).** Under
the hypotheses of `Manifold.isNullSet_not_isRegularValue_prod` with parameter space `E_A` equipped
with a Borel additive Haar measure `volume`, for `volume`-almost every `a ∈ W`, `y` is a regular
value of `x ↦ F (x, a)` on `U_X`. -/
theorem ae_isRegularValue_prod
    {U_X : TopologicalSpace.Opens X} {W : TopologicalSpace.Opens E_A}
    [LindelofSpace (⟨(U_X : Set X) ×ˢ (W : Set E_A), U_X.is_open'.prod W.is_open'⟩ :
      TopologicalSpace.Opens (X × E_A))]
    {F : (⟨(U_X : Set X) ×ˢ (W : Set E_A), U_X.is_open'.prod W.is_open'⟩ :
      TopologicalSpace.Opens (X × E_A)) → Y}
    (hF : ContMDiff (I_X.prod 𝓘(ℝ, E_A)) J ∞ F)
    {y : Y} (hy : TauCeti.IsRegularValue (I_X.prod 𝓘(ℝ, E_A)) J F y) :
    ∀ᵐ a ∂(volume : Measure E_A).restrict W,
      ∀ (ha : a ∈ W),
        TauCeti.IsRegularValue I_X J (fun x : U_X ↦ F ⟨(x.val, a), x.property, ha⟩) y := by
  have hnull := isNullSet_not_isRegularValue_prod hF hy
  refine (ae_restrict_iff' W.is_open'.measurableSet).2 ?_
  have hvol :
      (volume : Measure E_A)
        {a : E_A | ∃ ha : a ∈ W,
          ¬ TauCeti.IsRegularValue I_X J (fun x : U_X ↦ F ⟨(x.val, a), x.property, ha⟩) y} = 0 := by
    simpa using hnull.chartwise (0 : E_A) (volume : Measure E_A)
  rw [ae_iff]
  refine measure_mono_null (fun a ha ↦ ?_) hvol
  simp only [mem_ofPred_eq, Classical.not_imp] at ha
  exact ⟨ha.1, fun h ↦ ha.2 fun _ ↦ h⟩

end MeasureParametricAE

/-! ### Nontrivial witnesses on `ℝ × ℝ → ℝ` -/

section Witnesses

private theorem contMDiff_add_sq_prod :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2) := by
  have hcd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2) :=
    (contDiff_fst.pow 2).add contDiff_snd
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact hcd.contMDiff

private theorem contMDiff_add_sq_witness :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun u : (⊤ : TopologicalSpace.Opens (ℝ × ℝ)) ↦ u.val.1 ^ 2 + u.val.2) :=
  contMDiff_add_sq_prod.comp contMDiff_subtypeVal

private theorem isRegularValue_add_sq_zero_witness :
    TauCeti.IsRegularValue (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ)
      (fun u : (⊤ : TopologicalSpace.Opens (ℝ × ℝ)) ↦ u.val.1 ^ 2 + u.val.2) (0 : ℝ) := by
  rw [← isTransverseToSubmanifold_singleton_iff, isTransverseToSubmanifold_def]
  intro u
  rw [isTransverseToSubmanifoldAt_comp_subtypeVal_iff (f := fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2) u,
    isTransverseToSubmanifoldAt_singleton_iff, TauCeti.isRegularPoint_iff]
  intro _
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + p.2
  let γ : ℝ → ℝ × ℝ := fun t ↦ (u.val.1, t)
  have hf_mdiff : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) f u.val :=
    contMDiff_add_sq_prod.mdifferentiable (by simp) u.val
  have hγ_mdiff : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) γ u.val.2 :=
    (contMDiff_const.prodMk contMDiff_id).mdifferentiable one_ne_zero u.val.2
  have hfg : HasFDerivAt (f ∘ γ) (ContinuousLinearMap.id ℝ ℝ) u.val.2 :=
    (hasFDerivAt_id u.val.2).const_add (u.val.1 ^ 2)
  have hmf_comp : mfderiv 𝓘(ℝ) 𝓘(ℝ) (f ∘ γ) u.val.2 = ContinuousLinearMap.id ℝ ℝ :=
    hfg.hasMFDerivAt.mfderiv
  have hcomp := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ).prod 𝓘(ℝ)) (I'' := 𝓘(ℝ))
    u.val.2 hf_mdiff hγ_mdiff
  rw [hmf_comp] at hcomp
  intro y
  exact ⟨mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) γ u.val.2 y, (DFunLike.congr_fun hcomp y).symm⟩

/-- Witness for the Parameterized Sard Theorem: for `F (x, a) = x ^ 2 + a` on `ℝ × ℝ`, `0` is a
regular value of `F`, so the set of parameters `a : ℝ` where `0` fails to be a regular value of
`x ↦ x ^ 2 + a` is chartwise Lebesgue-null in `ℝ`. -/
theorem isNullSet_not_isRegularValue_add_sq :
    TauCeti.IsNullSet 𝓘(ℝ) {a : ℝ | ¬ TauCeti.IsRegularValue 𝓘(ℝ) 𝓘(ℝ)
      (parametricSliceMap
        (fun u : (⊤ : TopologicalSpace.Opens (ℝ × ℝ)) ↦ u.val.1 ^ 2 + u.val.2) a) (0 : ℝ)} :=
  isNullSet_not_isRegularValue_parametricSliceMap
    contMDiff_add_sq_witness isRegularValue_add_sq_zero_witness

/-- Negative parameter witness: at `a = 0`, `0` is not a regular value of `x ↦ x ^ 2`. -/
theorem not_isRegularValue_add_sq_zero :
    ¬ TauCeti.IsRegularValue 𝓘(ℝ) 𝓘(ℝ)
      (parametricSliceMap
        (fun u : (⊤ : TopologicalSpace.Opens (ℝ × ℝ)) ↦ u.val.1 ^ 2 +
            u.val.2) (0 : ℝ)) (0 : ℝ) := by
  rw [← isTransverseToSubmanifold_singleton_iff]
  exact not_isTransverseToSubmanifold_add_sq_zero

/-- Positive parameter witness: at `a = 1`, `0` is a regular value of `x ↦ x ^ 2 + 1`. -/
theorem isRegularValue_add_sq_one :
    TauCeti.IsRegularValue 𝓘(ℝ) 𝓘(ℝ)
      (parametricSliceMap
        (fun u : (⊤ : TopologicalSpace.Opens (ℝ × ℝ)) ↦ u.val.1 ^ 2 +
            u.val.2) (1 : ℝ)) (0 : ℝ) := by
  rw [← isTransverseToSubmanifold_singleton_iff]
  exact isTransverseToSubmanifold_add_sq_one

end Witnesses

end Manifold
