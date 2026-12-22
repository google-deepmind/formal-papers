module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.EuclideanDifferential
public import TauCeti.Geometry.Manifold.LinearSlice

import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Smoothness and `C^q` Diffeomorphisms Between Embedded Submanifolds

Global smoothness criteria, diffeomorphisms, tangent equivalences, and local-to-global inverse
function theorems for embedded submanifolds `N, M ⊆ EuclideanSpace ℝ (Fin n)`.

1. **Smoothness via local extensions and slice charts**: a map `f : EuclideanSpace ℝ (Fin n) → E'`
   is `ContDiffOn ℝ q f N` on a `d`-dimensional `C^r` embedded submanifold (`q ≤ r`) if and only
   if it agrees around every `x ∈ N` on `N ∩ W` (`W` open, `x ∈ W`) with a `C^q` ambient map on
   `W` (`Manifold.contDiffOn_submanifold_iff_local_extension`). Under any atlas of `C^r` linear
   slice charts, `ContDiffOn ℝ q f N` coincides with `ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E') q` of
   `f ∘ Subtype.val` on `TauCeti.linearSliceChartedSpace`
   (`Manifold.contDiffOn_iff_contMDiff_comp_linearSliceChartedSpace`).
2. **`C^q` submanifold diffeomorphisms**: `Manifold.IsSubmanifoldDiffeomorphOn q N M h` records
   that `h` restricts to a bijection `N → M`, is `C^q` on `N`, and admits a `C^q` inverse `M → N`.
   It supports identity, reflexivity, inversion, composition, congruence, regularity monotonicity,
   intrinsic tangent space equivalence
   (`Manifold.IsSubmanifoldDiffeomorphOn.submanifoldFDerivEquiv`), dimension invariance
   (`Manifold.IsSubmanifoldDiffeomorphOn.dim_eq_of_nonempty`), and a bridge to bundled
   `Diffeomorph` on `TauCeti.linearSliceChartedSpace`
   (`Manifold.isSubmanifoldDiffeomorphOn_iff_exists_diffeomorph`).
3. **Local-to-global diffeomorphism criterion**: a `C^q` (`1 ≤ q ≤ rN, rM`) map `f` between
   `m`-dimensional embedded submanifolds whose intrinsic differential
   `Manifold.submanifoldFDeriv N f x` is injective at every `x ∈ N` induces a local homeomorphism
   `N → M` (`Manifold.isLocalHomeomorph_subtypeMap_of_injective_submanifoldFDeriv`), and if `f`
   also restricts to a bijection `N → M` then it is a `C^q` submanifold diffeomorphism
   (`Manifold.isSubmanifoldDiffeomorphOn_of_bijOn_of_injective_submanifoldFDeriv`).
4. **Examples**: scaling diffeomorphisms on `Set.univ ⊆ ℝ²` and on the coordinate axis
   `{p : EuclideanSpace ℝ (Fin 2) | p 1 = 0}`, dimension obstruction between a `1`-dimensional axis
   and `Set.univ ⊆ ℝ²`, and failure of a constant map on `Set.univ ⊆ ℝ²`.

## Main declarations

- `Manifold.contDiffOn_of_local_extension`, `Manifold.contDiffOn_submanifold_iff_local_extension`,
  `Manifold.contDiffOn_iff_contMDiff_comp_linearSliceChartedSpace`.
- `Manifold.IsSubmanifoldDiffeomorphOn`, `Manifold.isSubmanifoldDiffeomorphOn_def`,
  `Manifold.isSubmanifoldDiffeomorphOn_iff`, `Manifold.IsSubmanifoldDiffeomorphOn.bijOn`,
  `Manifold.IsSubmanifoldDiffeomorphOn.mapsTo`, `Manifold.IsSubmanifoldDiffeomorphOn.contDiffOn`,
  `Manifold.IsSubmanifoldDiffeomorphOn.id`, `Manifold.IsSubmanifoldDiffeomorphOn.refl`,
  `Manifold.IsSubmanifoldDiffeomorphOn.symm_of_invOn`, `Manifold.IsSubmanifoldDiffeomorphOn.symm`,
  `Manifold.IsSubmanifoldDiffeomorphOn.exists_symm`, `Manifold.IsSubmanifoldDiffeomorphOn.comp`,
  `Manifold.IsSubmanifoldDiffeomorphOn.congr`,
  `Manifold.IsSubmanifoldDiffeomorphOn.mono_regularity`,
  `Manifold.IsSubmanifoldDiffeomorphOn.differentiableWithinAt`,
  `Manifold.IsSubmanifoldDiffeomorphOn.submanifoldFDerivEquiv`,
  `Manifold.IsSubmanifoldDiffeomorphOn.coe_submanifoldFDerivEquiv_apply`,
  `Manifold.IsSubmanifoldDiffeomorphOn.dim_eq_of_nonempty`.
- `Manifold.isSubmanifoldDiffeomorphOn_iff_exists_diffeomorph`,
  `Manifold.isLocalHomeomorph_subtypeMap_of_injective_submanifoldFDeriv`,
  `Manifold.isSubmanifoldDiffeomorphOn_of_bijOn_of_injective_submanifoldFDeriv`.
- `Manifold.isSubmanifoldDiffeomorphOn_univ_two_smul`,
  `Manifold.isSubmanifoldDiffeomorphOn_coordLine_two_smul`,
  `Manifold.not_isSubmanifoldDiffeomorphOn_coordLine_univ`,
  `Manifold.not_isSubmanifoldDiffeomorphOn_univ_const`.

## References

* Anna Valette, Guillaume Valette, *A remark on $\mathscr{C}^\infty$ definable equivalence*,
  arXiv:2403.03164 (2024) (source licensed under CC BY 4.0).
-/

public section

open Function Module Set Topology
open scoped ContDiff Manifold

namespace Manifold

/-! ### Smoothness via local extensions and slice charts -/

section SubmanifoldSmoothness

/-- A map agreeing around every point `x ∈ N` on `N ∩ W` (`W` open, `x ∈ W`) with a `C^q`
ambient map on `W` is `ContDiffOn ℝ q f N`. -/
theorem contDiffOn_of_local_extension {n : ℕ} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {q : ℕ∞ω} {N : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → E'}
    (h : ∀ x ∈ N, ∃ W : Set (EuclideanSpace ℝ (Fin n)), IsOpen W ∧ x ∈ W ∧
      ∃ F : EuclideanSpace ℝ (Fin n) → E', ContDiffOn ℝ q F W ∧ Set.EqOn F f (N ∩ W)) :
    ContDiffOn ℝ q f N := by
  intro x hx
  obtain ⟨W, hW, hxW, F, hF, hEq⟩ := h x hx
  have hF' : ContDiffWithinAt ℝ q F N x := (hF.contDiffAt (hW.mem_nhds hxW)).contDiffWithinAt
  refine hF'.congr_of_eventuallyEq ?_ (hEq ⟨hx, hxW⟩).symm
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hW.mem_nhds hxW)] with y hyN hyW
  exact (hEq ⟨hyN, hyW⟩).symm

/-- For a `d`-dimensional `C^r` embedded submanifold `N` and `q ≤ r`, `ContDiffOn ℝ q f N` holds
iff around every `x ∈ N` there exist an open set `W ∋ x` and a `C^q` ambient map `F` on `W`
agreeing with `f` on `N ∩ W`. -/
theorem contDiffOn_submanifold_iff_local_extension {n d : ℕ} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {r q : ℕ∞ω} {N : Set (EuclideanSpace ℝ (Fin n))}
    (hN : IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r d N) (hqr : q ≤ r)
    (f : EuclideanSpace ℝ (Fin n) → E') :
    ContDiffOn ℝ q f N ↔
      ∀ x ∈ N, ∃ W : Set (EuclideanSpace ℝ (Fin n)), IsOpen W ∧ x ∈ W ∧
        ∃ F : EuclideanSpace ℝ (Fin n) → E', ContDiffOn ℝ q F W ∧ Set.EqOn F f (N ∩ W) := by
  refine ⟨fun hf x hx ↦ ?_, contDiffOn_of_local_extension⟩
  obtain ⟨e, hxsrc, hslice, he, hesymm⟩ := ((isEmbeddedSubmanifold_def _ _ _ _).1 hN).2 x hx
  have hex_eq := hslice.mk_fst_zero_eq hxsrc hx
  have hex_mem : ((e x).1, (0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - d) → ℝ)) ∈
      e.target :=
    hex_eq ▸ e.map_source hxsrc
  obtain ⟨U₁, U₂, hU₁, hU₂, hxU₁, h0U₂, hUsub⟩ := isOpen_prod_iff.1 e.open_target _ _ hex_mem
  let W : Set (EuclideanSpace ℝ (Fin n)) := e.source ∩ e ⁻¹' (U₁ ×ˢ U₂)
  have hW : IsOpen W := e.isOpen_inter_preimage (hU₁.prod hU₂)
  have hxW : x ∈ W := ⟨hxsrc, by rw [mem_preimage, ← hex_eq]; exact ⟨hxU₁, h0U₂⟩⟩
  let F : EuclideanSpace ℝ (Fin n) → E' := fun z ↦ f (e.symm ((e z).1, 0))
  have he_cd : ContDiffOn ℝ q e e.source := (contMDiffOn_iff_contDiffOn.1 he).of_le hqr
  have hesymm_cd : ContDiffOn ℝ q e.symm e.target :=
    (contMDiffOn_iff_contDiffOn.1 hesymm).of_le hqr
  have hF1 : ContDiffOn ℝ q (fun z ↦ (e z).1) W :=
    contDiff_fst.contDiffOn.comp (he_cd.mono inter_subset_left) fun _ _ ↦ mem_univ _
  have hF2 : ContDiffOn ℝ q (fun u : Fin d → ℝ ↦ f (e.symm (u, 0))) U₁ := by
    have hslice_maps : MapsTo (fun u : Fin d → ℝ ↦ (u, (0 : _))) U₁ e.target :=
      fun u hu ↦ hUsub ⟨hu, h0U₂⟩
    have hg : ContDiffOn ℝ q (fun u : Fin d → ℝ ↦ e.symm (u, 0)) U₁ :=
      hesymm_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn hslice_maps
    have hg_maps : MapsTo (fun u : Fin d → ℝ ↦ e.symm (u, 0)) U₁ N :=
      fun u hu ↦ hslice.symm_mk_zero_mem (hUsub ⟨hu, h0U₂⟩)
    exact hf.comp hg hg_maps
  refine ⟨W, hW, hxW, F, hF2.comp hF1 (fun _ hz ↦ hz.2.1), fun z hz ↦ ?_⟩
  dsimp only [F]
  rw [hslice.mk_fst_zero_eq hz.2.1 hz.1, e.left_inv hz.2.1]

private lemma isManifold_and_subtypeVal_of_sliceCharts {n d : ℕ} {r q : ℕ∞ω}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {N : Set (EuclideanSpace ℝ (Fin n))}
    (e : N → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) ((Fin d → ℝ) × G))
    (hslice : ∀ x : N, TauCeti.IsSliceChart (e x) (Set.univ ×ˢ ({0} : Set G)) N)
    (hcover : ∀ x : N, (x : EuclideanSpace ℝ (Fin n)) ∈ (e x).source)
    (hs : ∀ x : N, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, (Fin d → ℝ) × G) r
      (e x) (e x).source)
    (hi : ∀ x : N, ContMDiffOn 𝓘(ℝ, (Fin d → ℝ) × G) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r
      (e x).symm (e x).target)
    (hqr : q ≤ r) :
    let _ := TauCeti.linearSliceChartedSpace e hslice hcover
    IsManifold 𝓘(ℝ, Fin d → ℝ) q N ∧
      ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q
        (Subtype.val : N → EuclideanSpace ℝ (Fin n)) := by
  let _ := TauCeti.linearSliceChartedSpace e hslice hcover
  have hM : IsManifold 𝓘(ℝ, Fin d → ℝ) r N :=
    TauCeti.isManifold_linearSliceChartedSpace e hslice
      (fun x z hz ↦ (hs x).contMDiffAt ((e x).open_source.mem_nhds hz))
      (fun x z hz ↦ (hi x).contMDiffAt ((e x).open_target.mem_nhds hz)) hcover
  exact ⟨IsManifold.of_le hqr,
    (TauCeti.contMDiff_subtypeVal_linearSliceChartedSpace e hslice
      (fun x z hz ↦ (hi x).contMDiffAt ((e x).open_target.mem_nhds hz)) hcover).of_le hqr⟩

/-- Compatibility with `TauCeti.linearSliceChartedSpace`: for `q ≤ r`, `ContDiffOn ℝ q f N` is
equivalent to `ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E') q (f ∘ Subtype.val)` on the induced slice
manifold structure of `N`. -/
theorem contDiffOn_iff_contMDiff_comp_linearSliceChartedSpace {n d : ℕ} {r q : ℕ∞ω}
    {G E' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {N : Set (EuclideanSpace ℝ (Fin n))}
    (e : N → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) ((Fin d → ℝ) × G))
    (hslice : ∀ x : N, TauCeti.IsSliceChart (e x) (Set.univ ×ˢ ({0} : Set G)) N)
    (hcover : ∀ x : N, (x : EuclideanSpace ℝ (Fin n)) ∈ (e x).source)
    (hs : ∀ x : N, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, (Fin d → ℝ) × G) r
      (e x) (e x).source)
    (hi : ∀ x : N, ContMDiffOn 𝓘(ℝ, (Fin d → ℝ) × G) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r
      (e x).symm (e x).target)
    (hqr : q ≤ r) (f : EuclideanSpace ℝ (Fin n) → E') :
    let _ := TauCeti.linearSliceChartedSpace e hslice hcover
    ContDiffOn ℝ q f N ↔
      ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E') q
        (f ∘ (Subtype.val : N → EuclideanSpace ℝ (Fin n))) := by
  dsimp only
  let _ := TauCeti.linearSliceChartedSpace e hslice hcover
  obtain ⟨hMq, hval⟩ :=
    isManifold_and_subtypeVal_of_sliceCharts e hslice hcover hs hi hqr
  constructor
  · intro hf x
    have hf_m : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E') q f N :=
      contMDiffOn_iff_contDiffOn.2 hf
    exact (hf_m x.val x.property).comp x (hval x).contMDiffWithinAt (fun y _ ↦ y.property)
  · intro hcomp
    refine contDiffOn_of_local_extension fun x hx ↦ ?_
    let x' : N := ⟨x, hx⟩
    let chartN := TauCeti.linearSliceChart e hslice x'
    have hx_src : x ∈ (e x').source := hcover x'
    have hex_eq : ((e x' x).1, (0 : G)) = e x' x := (hslice x').mk_fst_zero_eq hx_src hx
    have hex_mem : ((e x' x).1, (0 : G)) ∈ (e x').target :=
      hex_eq ▸ (e x').map_source hx_src
    obtain ⟨U₁, U₂, hU₁, hU₂, hxU₁, h0U₂, hUsub⟩ :=
      isOpen_prod_iff.1 (e x').open_target _ _ hex_mem
    let W : Set (EuclideanSpace ℝ (Fin n)) := (e x').source ∩ (e x') ⁻¹' (U₁ ×ˢ U₂)
    have hW : IsOpen W := (e x').isOpen_inter_preimage (hU₁.prod hU₂)
    have hxW : x ∈ W := ⟨hx_src, by rw [mem_preimage, ← hex_eq]; exact ⟨hxU₁, h0U₂⟩⟩
    have hU₁_target : U₁ ⊆ chartN.target := fun u hu ↦ by
      rw [TauCeti.linearSliceChart_target]
      exact hUsub ⟨hu, h0U₂⟩
    have hchart_symm :
        ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) q chartN.symm chartN.target := by
      dsimp only [chartN]
      rw [← TauCeti.linearSliceChartedSpace_chartAt e hslice hcover x']
      exact contMDiffOn_chart_symm
    have hparam_m : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E') q
        ((f ∘ Subtype.val) ∘ chartN.symm) chartN.target :=
      hcomp.comp_contMDiffOn hchart_symm
    have hparam_cd : ContDiffOn ℝ q (fun u : Fin d → ℝ ↦ f ((e x').symm (u, 0))) U₁ := by
      refine (contMDiffOn_iff_contDiffOn.1 (hparam_m.mono hU₁_target)).congr fun u hu ↦ ?_
      have hut : (u, (0 : G)) ∈ (e x').target := hUsub ⟨hu, h0U₂⟩
      simp only [Function.comp_apply, TauCeti.coe_linearSliceChart_symm_apply e hslice x' hut,
        chartN]
    have he_cd : ContDiffOn ℝ q (e x') (e x').source :=
      (contMDiffOn_iff_contDiffOn.1 (hs x')).of_le hqr
    have hF1 : ContDiffOn ℝ q (fun z ↦ (e x' z).1) W :=
      contDiff_fst.contDiffOn.comp (he_cd.mono inter_subset_left) fun _ _ ↦ mem_univ _
    refine ⟨W, hW, hxW, fun z ↦ f ((e x').symm ((e x' z).1, 0)),
      hparam_cd.comp hF1 (fun _ hz ↦ hz.2.1), fun z hz ↦ ?_⟩
    dsimp only
    rw [(hslice x').mk_fst_zero_eq hz.2.1 hz.1, (e x').left_inv hz.2.1]

end SubmanifoldSmoothness

/-! ### `C^q` diffeomorphisms between embedded submanifolds -/

section SubmanifoldDiffeomorph

/-- A `C^q` submanifold diffeomorphism `h : N → M` between `N, M ⊆ EuclideanSpace ℝ (Fin n)`:
`h` restricts to a bijection `N → M`, is `C^q` on `N`, and admits a `C^q` inverse `M → N`. -/
def IsSubmanifoldDiffeomorphOn {n : ℕ} (q : ℕ∞ω)
    (N M : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  Set.BijOn h N M ∧ ContDiffOn ℝ q h N ∧
    ∃ hInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Set.MapsTo hInv M N ∧ Set.InvOn hInv h N M ∧ ContDiffOn ℝ q hInv M

/-- Definitional unfolding of `Manifold.IsSubmanifoldDiffeomorphOn`. -/
theorem isSubmanifoldDiffeomorphOn_def {n : ℕ} (q : ℕ∞ω)
    (N M : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsSubmanifoldDiffeomorphOn q N M h =
      (Set.BijOn h N M ∧ ContDiffOn ℝ q h N ∧
        ∃ hInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          Set.MapsTo hInv M N ∧ Set.InvOn hInv h N M ∧ ContDiffOn ℝ q hInv M) := by
  rfl

/-- Characterization of `Manifold.IsSubmanifoldDiffeomorphOn`. -/
theorem isSubmanifoldDiffeomorphOn_iff {n : ℕ} {q : ℕ∞ω}
    {N M : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsSubmanifoldDiffeomorphOn q N M h ↔
      Set.BijOn h N M ∧ ContDiffOn ℝ q h N ∧
        ∃ hInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          Set.MapsTo hInv M N ∧ Set.InvOn hInv h N M ∧ ContDiffOn ℝ q hInv M := by
  rfl

/-- A `C^q` submanifold diffeomorphism `h : N → M` restricts to a bijection `N → M`. -/
theorem IsSubmanifoldDiffeomorphOn.bijOn {n : ℕ} {q : ℕ∞ω}
    {N M : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : IsSubmanifoldDiffeomorphOn q N M h) :
    Set.BijOn h N M :=
  hh.1

/-- A `C^q` submanifold diffeomorphism `h : N → M` maps `N` into `M`. -/
theorem IsSubmanifoldDiffeomorphOn.mapsTo {n : ℕ} {q : ℕ∞ω}
    {N M : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : IsSubmanifoldDiffeomorphOn q N M h) :
    Set.MapsTo h N M :=
  hh.1.mapsTo

/-- A `C^q` submanifold diffeomorphism `h : N → M` is `ContDiffOn ℝ q` on `N`. -/
theorem IsSubmanifoldDiffeomorphOn.contDiffOn {n : ℕ} {q : ℕ∞ω}
    {N M : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : IsSubmanifoldDiffeomorphOn q N M h) :
    ContDiffOn ℝ q h N :=
  hh.2.1

/-- The identity map is a `C^q` submanifold diffeomorphism on every set `N`. -/
theorem IsSubmanifoldDiffeomorphOn.id {n : ℕ} (q : ℕ∞ω)
    (N : Set (EuclideanSpace ℝ (Fin n))) :
    IsSubmanifoldDiffeomorphOn q N N _root_.id :=
  ⟨bijOn_id N, contDiff_id.contDiffOn, _root_.id, mapsTo_id N, ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
    contDiff_id.contDiffOn⟩

/-- Reflexivity of `Manifold.IsSubmanifoldDiffeomorphOn` for the identity map `fun x ↦ x`. -/
theorem IsSubmanifoldDiffeomorphOn.refl {n : ℕ} (q : ℕ∞ω)
    (N : Set (EuclideanSpace ℝ (Fin n))) :
    IsSubmanifoldDiffeomorphOn q N N (fun x ↦ x) :=
  IsSubmanifoldDiffeomorphOn.id q N

/-- Any map `hInv : M → N` satisfying `Set.InvOn hInv h N M` for a `C^q` submanifold
diffeomorphism `h : N → M` is itself a `C^q` submanifold diffeomorphism `M → N`. -/
theorem IsSubmanifoldDiffeomorphOn.symm_of_invOn {n : ℕ} {q : ℕ∞ω}
    {N M : Set (EuclideanSpace ℝ (Fin n))}
    {h hInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : IsSubmanifoldDiffeomorphOn q N M h)
    (hmaps : Set.MapsTo hInv M N) (hinv : Set.InvOn hInv h N M) :
    IsSubmanifoldDiffeomorphOn q M N hInv := by
  obtain ⟨hbij, hcd, hInv', -, hinv', hcd'⟩ := hh
  have heq : Set.EqOn hInv hInv' M := fun y hy ↦ by
    have hyN : hInv y ∈ N := hmaps hy
    calc
      hInv y = hInv' (h (hInv y)) := (hinv'.1 hyN).symm
      _ = hInv' y := by rw [hinv.2 hy]
  have hbijInv : Set.BijOn hInv M N :=
    ⟨hmaps, fun y₁ hy₁ y₂ hy₂ he ↦ by rw [← hinv.2 hy₁, ← hinv.2 hy₂, he],
      fun x hx ↦ ⟨h x, hbij.mapsTo hx, hinv.1 hx⟩⟩
  exact ⟨hbijInv, hcd'.congr heq, h, hbij.mapsTo, hinv.symm, hcd⟩

/-- The canonical inverse `Function.invFunOn h N` of a `C^q` submanifold diffeomorphism
`h : N → M` is a `C^q` submanifold diffeomorphism `M → N`. -/
theorem IsSubmanifoldDiffeomorphOn.symm {n : ℕ} {q : ℕ∞ω}
    {N M : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : IsSubmanifoldDiffeomorphOn q N M h) :
    IsSubmanifoldDiffeomorphOn q M N (Function.invFunOn h N) := by
  have hmaps : Set.MapsTo (Function.invFunOn h N) M N := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := hh.1.surjOn hy
    exact Function.invFunOn_apply_mem hx
  exact hh.symm_of_invOn hmaps hh.1.invOn_invFunOn

/-- A `C^q` submanifold diffeomorphism `h : N → M` admits a `C^q` submanifold diffeomorphism
inverse `hInv : M → N` satisfying `Set.MapsTo hInv M N` and `Set.InvOn hInv h N M`. -/
theorem IsSubmanifoldDiffeomorphOn.exists_symm {n : ℕ} {q : ℕ∞ω}
    {N M : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : IsSubmanifoldDiffeomorphOn q N M h) :
    ∃ hInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Set.MapsTo hInv M N ∧ Set.InvOn hInv h N M ∧ IsSubmanifoldDiffeomorphOn q M N hInv :=
  ⟨Function.invFunOn h N,
    fun y hy ↦ by obtain ⟨x, hx, rfl⟩ := hh.1.surjOn hy; exact Function.invFunOn_apply_mem hx,
    hh.1.invOn_invFunOn, hh.symm⟩

/-- Composition of `C^q` submanifold diffeomorphisms. -/
theorem IsSubmanifoldDiffeomorphOn.comp {n : ℕ} {q : ℕ∞ω}
    {N M L : Set (EuclideanSpace ℝ (Fin n))}
    {g f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : IsSubmanifoldDiffeomorphOn q M L g) (hf : IsSubmanifoldDiffeomorphOn q N M f) :
    IsSubmanifoldDiffeomorphOn q N L (g ∘ f) := by
  obtain ⟨hgbij, hgcd, gInv, hgmaps, hginv, hgInv_cd⟩ := hg
  obtain ⟨hfbij, hfcd, fInv, hfmaps, hfinv, hfInv_cd⟩ := hf
  refine ⟨hgbij.comp hfbij, hgcd.comp hfcd hfbij.mapsTo, fInv ∘ gInv,
    hfmaps.comp hgmaps, ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩, hfInv_cd.comp hgInv_cd hgmaps⟩
  · simp only [Function.comp_apply, hginv.1 (hfbij.mapsTo hx), hfinv.1 hx]
  · simp only [Function.comp_apply, hfinv.2 (hgmaps hz), hginv.2 hz]

/-- Congruence of `Manifold.IsSubmanifoldDiffeomorphOn` under pointwise equality on `N`. -/
theorem IsSubmanifoldDiffeomorphOn.congr {n : ℕ} {q : ℕ∞ω}
    {N M : Set (EuclideanSpace ℝ (Fin n))}
    {h h' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : IsSubmanifoldDiffeomorphOn q N M h) (heq : Set.EqOn h h' N) :
    IsSubmanifoldDiffeomorphOn q N M h' := by
  obtain ⟨hbij, hcd, hInv, hmaps, hinv, hcdInv⟩ := hh
  refine ⟨hbij.congr heq, hcd.congr heq.symm, hInv, hmaps, ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩, hcdInv⟩
  · rw [← heq hx, hinv.1 hx]
  · rw [← heq (hmaps hy), hinv.2 hy]

/-- Regularity monotonicity for `Manifold.IsSubmanifoldDiffeomorphOn`. -/
theorem IsSubmanifoldDiffeomorphOn.mono_regularity {n : ℕ} {q q' : ℕ∞ω}
    {N M : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : IsSubmanifoldDiffeomorphOn q N M h) (hqq : q' ≤ q) :
    IsSubmanifoldDiffeomorphOn q' N M h := by
  obtain ⟨hbij, hcd, hInv, hmaps, hinv, hcdInv⟩ := hh
  exact ⟨hbij, hcd.of_le hqq, hInv, hmaps, hinv, hcdInv.of_le hqq⟩

/-- A `C^q` (`1 ≤ q`) submanifold diffeomorphism is `DifferentiableWithinAt` at every point of
its domain `N`. -/
theorem IsSubmanifoldDiffeomorphOn.differentiableWithinAt {n : ℕ} {q : ℕ∞ω}
    {N M : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : IsSubmanifoldDiffeomorphOn q N M h) (hq : 1 ≤ q)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ N) :
    DifferentiableWithinAt ℝ h N x :=
  (hh.2.1 x hx).differentiableWithinAt (ENat.one_le_iff_ne_zero_withTop.mp hq)

/-- The intrinsic differential of a `C^q` (`1 ≤ q`) submanifold diffeomorphism `h : N → M` at
`x ∈ N` is a continuous linear equivalence between `euclideanTangentSubspace N x` and
`euclideanTangentSubspace M (h x)`. -/
noncomputable def IsSubmanifoldDiffeomorphOn.submanifoldFDerivEquiv {n : ℕ} {q : ℕ∞ω}
    {N M : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : IsSubmanifoldDiffeomorphOn q N M h) (hq : 1 ≤ q)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ N) :
    euclideanTangentSubspace N x ≃L[ℝ] euclideanTangentSubspace M (h x) := by
  let hInv := Classical.choose hh.2.2
  have hhInv : Set.MapsTo hInv M N ∧ Set.InvOn hInv h N M ∧ ContDiffOn ℝ q hInv M :=
    Classical.choose_spec hh.2.2
  have hhd : DifferentiableWithinAt ℝ h N x := hh.differentiableWithinAt hq hx
  have hInvd : DifferentiableWithinAt ℝ hInv M (h x) :=
    (hhInv.2.2 (h x) (hh.1.mapsTo hx)).differentiableWithinAt
      (ENat.one_le_iff_ne_zero_withTop.mp hq)
  let Dh : euclideanTangentSubspace N x →L[ℝ] euclideanTangentSubspace M (h x) :=
    (submanifoldFDeriv N h x).codRestrict (euclideanTangentSubspace M (h x))
      (submanifoldFDeriv_mem_tangent hhd hh.1.mapsTo)
  let DhInv : euclideanTangentSubspace M (h x) →L[ℝ] euclideanTangentSubspace N x :=
    (submanifoldFDeriv M hInv (h x)).codRestrict (euclideanTangentSubspace N x) fun v ↦ by
      have hm := submanifoldFDeriv_mem_tangent hInvd hhInv.1 v
      rwa [hhInv.2.1.1 hx] at hm
  refine
    { toFun := Dh
      invFun := DhInv
      left_inv := fun u ↦ ?_
      right_inv := fun v ↦ ?_
      continuous_toFun := Dh.continuous
      continuous_invFun := DhInv.continuous
      map_add' := Dh.map_add
      map_smul' := Dh.map_smul }
  · apply Subtype.ext
    have hcomp := submanifoldFDeriv_comp_apply hInvd hhd hh.1.mapsTo u
    have hcongr := submanifoldFDeriv_congr (fun z hz ↦ hhInv.2.1.1 hz) hx
    change (submanifoldFDeriv M hInv (h x) ⟨submanifoldFDeriv N h x u, _⟩ :
      EuclideanSpace ℝ (Fin n)) = u.val
    rw [← hcomp]
    exact (DFunLike.congr_fun hcongr u).trans (submanifoldFDeriv_id_apply N x u)
  · apply Subtype.ext
    have hInvd' : DifferentiableWithinAt ℝ h N (hInv (h x)) := by rwa [hhInv.2.1.1 hx]
    have hcomp := submanifoldFDeriv_comp_apply hInvd' hInvd hhInv.1 v
    have hcongr := submanifoldFDeriv_congr (fun y hy ↦ hhInv.2.1.2 hy) (hh.1.mapsTo hx)
    have h1 : (submanifoldFDeriv N h (hInv (h x))
        ⟨submanifoldFDeriv M hInv (h x) v, submanifoldFDeriv_mem_tangent hInvd hhInv.1 v⟩ :
          EuclideanSpace ℝ (Fin n)) =
        (submanifoldFDeriv N h x ⟨submanifoldFDeriv M hInv (h x) v, by
          have hm := submanifoldFDeriv_mem_tangent hInvd hhInv.1 v
          rwa [hhInv.2.1.1 hx] at hm⟩ : EuclideanSpace ℝ (Fin n)) := by
      simp only [submanifoldFDeriv_apply, hhInv.2.1.1 hx]
    change (submanifoldFDeriv N h x ⟨submanifoldFDeriv M hInv (h x) v, by
      have hm := submanifoldFDeriv_mem_tangent hInvd hhInv.1 v
      rwa [hhInv.2.1.1 hx] at hm⟩ : EuclideanSpace ℝ (Fin n)) = v.val
    rw [← h1, ← hcomp]
    exact (DFunLike.congr_fun hcongr v).trans (submanifoldFDeriv_id_apply M (h x) v)

/-- Evaluation of `Manifold.IsSubmanifoldDiffeomorphOn.submanifoldFDerivEquiv` agrees with
`Manifold.submanifoldFDeriv`. -/
@[simp, grind =]
theorem IsSubmanifoldDiffeomorphOn.coe_submanifoldFDerivEquiv_apply {n : ℕ} {q : ℕ∞ω}
    {N M : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : IsSubmanifoldDiffeomorphOn q N M h) (hq : 1 ≤ q)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ N) (u : euclideanTangentSubspace N x) :
    (hh.submanifoldFDerivEquiv hq hx u : EuclideanSpace ℝ (Fin n)) =
      submanifoldFDeriv N h x u := by
  rfl

/-- Two nonempty embedded submanifolds connected by a `C^q` (`1 ≤ q`) submanifold diffeomorphism
have the same dimension. -/
theorem IsSubmanifoldDiffeomorphOn.dim_eq_of_nonempty {n d m : ℕ} {q rN rM : ℕ∞ω}
    {N M : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : IsSubmanifoldDiffeomorphOn q N M h) (hq : 1 ≤ q) (hqrN : q ≤ rN) (hqrM : q ≤ rM)
    (hN : IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) rN d N)
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) rM m M)
    (hne : M.Nonempty) :
    d = m := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨x, hx, rfl⟩ := hh.1.surjOn hy
  have hN' : IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q d N :=
    isEmbeddedSubmanifold_mono_regularity hqrN hN
  have hM' : IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q m M :=
    isEmbeddedSubmanifold_mono_regularity hqrM hM
  rw [← hN'.finrank_euclideanTangentSubspace hq hx,
    ← hM'.finrank_euclideanTangentSubspace hq hy]
  exact (hh.submanifoldFDerivEquiv hq hx).toLinearEquiv.finrank_eq

private theorem contMDiff_subtypeMap_linearSliceChartedSpace {n d m : ℕ} {q rN rM : ℕ∞ω}
    {GN GM : Type*} [NormedAddCommGroup GN] [NormedSpace ℝ GN]
    [NormedAddCommGroup GM] [NormedSpace ℝ GM]
    {N M : Set (EuclideanSpace ℝ (Fin n))}
    (eN : N → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) ((Fin d → ℝ) × GN))
    (hsliceN : ∀ x : N, TauCeti.IsSliceChart (eN x) (Set.univ ×ˢ ({0} : Set GN)) N)
    (hcoverN : ∀ x : N, (x : EuclideanSpace ℝ (Fin n)) ∈ (eN x).source)
    (hsN : ∀ x : N, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, (Fin d → ℝ) × GN) rN
      (eN x) (eN x).source)
    (hiN : ∀ x : N, ContMDiffOn 𝓘(ℝ, (Fin d → ℝ) × GN) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) rN
      (eN x).symm (eN x).target)
    (eM : M → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) ((Fin m → ℝ) × GM))
    (hsliceM : ∀ y : M, TauCeti.IsSliceChart (eM y) (Set.univ ×ˢ ({0} : Set GM)) M)
    (hcoverM : ∀ y : M, (y : EuclideanSpace ℝ (Fin n)) ∈ (eM y).source)
    (hsM : ∀ y : M, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, (Fin m → ℝ) × GM) rM
      (eM y) (eM y).source)
    (hiM : ∀ y : M, ContMDiffOn 𝓘(ℝ, (Fin m → ℝ) × GM) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) rM
      (eM y).symm (eM y).target)
    (hqrN : q ≤ rN) (hqrM : q ≤ rM)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hmaps : Set.MapsTo h N M) (hcd : ContDiffOn ℝ q h N) :
    let _ := TauCeti.linearSliceChartedSpace eN hsliceN hcoverN
    let _ := TauCeti.linearSliceChartedSpace eM hsliceM hcoverM
    ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin m → ℝ) q
      (fun x : N ↦ (⟨h x.val, hmaps x.property⟩ : M)) := by
  dsimp only
  let _ := TauCeti.linearSliceChartedSpace eN hsliceN hcoverN
  let _ := TauCeti.linearSliceChartedSpace eM hsliceM hcoverM
  obtain ⟨hMNq, hvalN⟩ :=
    isManifold_and_subtypeVal_of_sliceCharts eN hsliceN hcoverN hsN hiN hqrN
  obtain ⟨hMMq, -⟩ :=
    isManifold_and_subtypeVal_of_sliceCharts eM hsliceM hcoverM hsM hiM hqrM
  let toFun : N → M := fun x ↦ ⟨h x.val, hmaps x.property⟩
  have hcont_to : Continuous toFun := by
    rw [IsEmbedding.subtypeVal.continuous_iff]
    exact hcd.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property
  change ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin m → ℝ) q toFun
  intro x
  rw [contMDiffAt_iff_target]
  refine ⟨hcont_to.continuousAt, ?_⟩
  let chartM := TauCeti.linearSliceChart eM hsliceM (toFun x)
  have hx_src : toFun x ∈ chartM.source := by
    rw [TauCeti.linearSliceChart_source]
    exact hcoverM (toFun x)
  have heM_src : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, Fin m → ℝ) q
      (fun z ↦ (eM (toFun x) z).1) (eM (toFun x)).source :=
    contDiff_fst.contMDiff.comp_contMDiffOn ((hsM (toFun x)).of_le hqrM)
  have hcomp : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, Fin m → ℝ) q
      (fun z ↦ (eM (toFun x) (h z)).1) (N ∩ h ⁻¹' (eM (toFun x)).source) :=
    heM_src.comp ((contMDiffOn_iff_contDiffOn.2 hcd).mono inter_subset_left) fun _ hz ↦ hz.2
  have hmem : x.val ∈ N ∩ h ⁻¹' (eM (toFun x)).source := ⟨x.property, hcoverM (toFun x)⟩
  have hopen : toFun ⁻¹' chartM.source ∈ 𝓝 x :=
    (chartM.open_source.preimage hcont_to).mem_nhds hx_src
  have hcoord : ContMDiffWithinAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin m → ℝ) q
      (fun y : N ↦ (eM (toFun x) (h y.val)).1) (toFun ⁻¹' chartM.source) x :=
    (hcomp x.val hmem).comp x (hvalN x).contMDiffWithinAt fun y hy ↦
      ⟨y.property, by simpa only [mem_preimage, TauCeti.linearSliceChart_source, chartM] using hy⟩
  refine (hcoord.contMDiffAt hopen).congr_of_eventuallyEq ?_
  filter_upwards [hopen] with y hy
  rw [mem_preimage, TauCeti.linearSliceChart_source] at hy
  simp only [Function.comp_apply, extChartAt_coe, modelWithCornersSelf_coe, id_eq,
    TauCeti.linearSliceChartedSpace_chartAt, TauCeti.linearSliceChart_apply, toFun]

/-- Bridge theorem identifying `Manifold.IsSubmanifoldDiffeomorphOn q N M h` (`q ≤ rN`, `q ≤ rM`)
with the existence of a bundled `Diffeomorph` `N ≃ₘ^q⟮𝓘(ℝ, Fin d → ℝ), 𝓘(ℝ, Fin m → ℝ)⟯ M` on
the `TauCeti.linearSliceChartedSpace` manifold structures of `N` and `M`. -/
theorem isSubmanifoldDiffeomorphOn_iff_exists_diffeomorph {n d m : ℕ} {q rN rM : ℕ∞ω}
    {GN GM : Type*} [NormedAddCommGroup GN] [NormedSpace ℝ GN]
    [NormedAddCommGroup GM] [NormedSpace ℝ GM]
    {N M : Set (EuclideanSpace ℝ (Fin n))}
    (eN : N → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) ((Fin d → ℝ) × GN))
    (hsliceN : ∀ x : N, TauCeti.IsSliceChart (eN x) (Set.univ ×ˢ ({0} : Set GN)) N)
    (hcoverN : ∀ x : N, (x : EuclideanSpace ℝ (Fin n)) ∈ (eN x).source)
    (hsN : ∀ x : N, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, (Fin d → ℝ) × GN) rN
      (eN x) (eN x).source)
    (hiN : ∀ x : N, ContMDiffOn 𝓘(ℝ, (Fin d → ℝ) × GN) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) rN
      (eN x).symm (eN x).target)
    (eM : M → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) ((Fin m → ℝ) × GM))
    (hsliceM : ∀ y : M, TauCeti.IsSliceChart (eM y) (Set.univ ×ˢ ({0} : Set GM)) M)
    (hcoverM : ∀ y : M, (y : EuclideanSpace ℝ (Fin n)) ∈ (eM y).source)
    (hsM : ∀ y : M, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, (Fin m → ℝ) × GM) rM
      (eM y) (eM y).source)
    (hiM : ∀ y : M, ContMDiffOn 𝓘(ℝ, (Fin m → ℝ) × GM) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) rM
      (eM y).symm (eM y).target)
    (hqrN : q ≤ rN) (hqrM : q ≤ rM)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    let _ := TauCeti.linearSliceChartedSpace eN hsliceN hcoverN
    let _ := TauCeti.linearSliceChartedSpace eM hsliceM hcoverM
    IsSubmanifoldDiffeomorphOn q N M h ↔
      ∃ Φ : N ≃ₘ^q⟮𝓘(ℝ, Fin d → ℝ), 𝓘(ℝ, Fin m → ℝ)⟯ M,
        ∀ x : N, (Φ x : EuclideanSpace ℝ (Fin n)) = h x := by
  dsimp only
  let _ := TauCeti.linearSliceChartedSpace eN hsliceN hcoverN
  let _ := TauCeti.linearSliceChartedSpace eM hsliceM hcoverM
  obtain ⟨hMNq, hvalN⟩ :=
    isManifold_and_subtypeVal_of_sliceCharts eN hsliceN hcoverN hsN hiN hqrN
  obtain ⟨hMMq, hvalM⟩ :=
    isManifold_and_subtypeVal_of_sliceCharts eM hsliceM hcoverM hsM hiM hqrM
  constructor
  · rintro ⟨hbij, hcd, hInv, hmaps, hinv, hcdInv⟩
    refine ⟨⟨⟨fun x ↦ ⟨h x.val, hbij.mapsTo x.property⟩, fun y ↦ ⟨hInv y.val, hmaps y.property⟩,
      fun x ↦ Subtype.ext (hinv.1 x.property), fun y ↦ Subtype.ext (hinv.2 y.property)⟩,
      contMDiff_subtypeMap_linearSliceChartedSpace eN hsliceN hcoverN hsN hiN
        eM hsliceM hcoverM hsM hiM hqrN hqrM hbij.mapsTo hcd,
      contMDiff_subtypeMap_linearSliceChartedSpace eM hsliceM hcoverM hsM hiM
        eN hsliceN hcoverN hsN hiN hqrM hqrN hmaps hcdInv⟩, fun _ ↦ rfl⟩
  · rintro ⟨Φ, hΦ⟩
    classical
    let hInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun y ↦ if hy : y ∈ M then (Φ.symm ⟨y, hy⟩ : EuclideanSpace ℝ (Fin n)) else y
    have hmaps : Set.MapsTo h N M := fun x hx ↦ by rw [← hΦ ⟨x, hx⟩]; exact (Φ ⟨x, hx⟩).property
    have hmapsInv : Set.MapsTo hInv M N := fun y hy ↦ by
      simpa only [hInv, hy, ↓reduceDIte] using (Φ.symm ⟨y, hy⟩).property
    have hinv : Set.InvOn hInv h N M := by
      refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · have hxM : h x ∈ M := hmaps hx
        simp only [hInv, hxM, ↓reduceDIte]
        have hEq : (⟨h x, hxM⟩ : M) = Φ ⟨x, hx⟩ := Subtype.ext (hΦ ⟨x, hx⟩).symm
        rw [hEq]
        exact congrArg Subtype.val (Φ.left_inv ⟨x, hx⟩)
      · simp only [hInv, hy, ↓reduceDIte]
        rw [← hΦ (Φ.symm ⟨y, hy⟩)]
        exact congrArg Subtype.val (Φ.right_inv ⟨y, hy⟩)
    have hbij : Set.BijOn h N M :=
      ⟨hmaps, fun x₁ hx₁ x₂ hx₂ he ↦ by rw [← hinv.1 hx₁, ← hinv.1 hx₂, he],
        fun y hy ↦ ⟨hInv y, hmapsInv hy, hinv.2 hy⟩⟩
    have hcd : ContDiffOn ℝ q h N := by
      have hiff := contDiffOn_iff_contMDiff_comp_linearSliceChartedSpace
        eN hsliceN hcoverN hsN hiN hqrN h
      dsimp only at hiff
      rw [hiff, show h ∘ (Subtype.val : N → EuclideanSpace ℝ (Fin n)) = Subtype.val ∘ Φ from
        funext fun x ↦ (hΦ x).symm]
      exact hvalM.comp Φ.contMDiff
    have hcdInv : ContDiffOn ℝ q hInv M := by
      have hiff := contDiffOn_iff_contMDiff_comp_linearSliceChartedSpace
        eM hsliceM hcoverM hsM hiM hqrM hInv
      dsimp only at hiff
      rw [hiff, show hInv ∘ (Subtype.val : M → EuclideanSpace ℝ (Fin n)) =
        Subtype.val ∘ Φ.symm from funext fun y ↦ by simp [hInv, y.property]]
      exact hvalN.comp Φ.symm.contMDiff
    exact ⟨hbij, hcd, hInv, hmapsInv, hinv, hcdInv⟩

private theorem isLocalDiffeomorph_subtypeMap_of_injective_submanifoldFDeriv
    {n m : ℕ} {q rN rM : ℕ∞ω}
    {N M : Set (EuclideanSpace ℝ (Fin n))}
    (eN : N → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      ((Fin m → ℝ) × (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - m) → ℝ)))
    (hcoverN : ∀ x : N, (x : EuclideanSpace ℝ (Fin n)) ∈ (eN x).source)
    (hsliceN : ∀ x : N, TauCeti.IsSliceChart (eN x)
      (Set.univ ×ˢ ({0} : Set (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - m) → ℝ))) N)
    (hsN : ∀ x : N, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, (Fin m → ℝ) × (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - m) → ℝ)) rN
      (eN x) (eN x).source)
    (hiN : ∀ x : N, ContMDiffOn
      𝓘(ℝ, (Fin m → ℝ) × (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - m) → ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) rN (eN x).symm (eN x).target)
    (eM : M → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      ((Fin m → ℝ) × (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - m) → ℝ)))
    (hcoverM : ∀ y : M, (y : EuclideanSpace ℝ (Fin n)) ∈ (eM y).source)
    (hsliceM : ∀ y : M, TauCeti.IsSliceChart (eM y)
      (Set.univ ×ˢ ({0} : Set (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - m) → ℝ))) M)
    (hsM : ∀ y : M, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, (Fin m → ℝ) × (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - m) → ℝ)) rM
      (eM y) (eM y).source)
    (hiM : ∀ y : M, ContMDiffOn
      𝓘(ℝ, (Fin m → ℝ) × (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - m) → ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) rM (eM y).symm (eM y).target)
    (hq : 1 ≤ q) (hqrN : q ≤ rN) (hqrM : q ≤ rM)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_maps : Set.MapsTo f N M) (hf_cd : ContDiffOn ℝ q f N)
    (hf_inj : ∀ x ∈ N, Function.Injective (submanifoldFDeriv N f x)) :
    let _ := TauCeti.linearSliceChartedSpace eN hsliceN hcoverN
    let _ := TauCeti.linearSliceChartedSpace eM hsliceM hcoverM
    IsLocalDiffeomorph 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) q
      (fun x : N ↦ (⟨f x.val, hf_maps x.property⟩ : M)) := by
  dsimp only
  let _ := TauCeti.linearSliceChartedSpace eN hsliceN hcoverN
  let _ := TauCeti.linearSliceChartedSpace eM hsliceM hcoverM
  obtain ⟨hMNq, -⟩ :=
    isManifold_and_subtypeVal_of_sliceCharts eN hsliceN hcoverN hsN hiN hqrN
  obtain ⟨hMMq, hvalM⟩ :=
    isManifold_and_subtypeVal_of_sliceCharts eM hsliceM hcoverM hsM hiM hqrM
  have hq0 : q ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hq
  have hrN1 : 1 ≤ rN := hq.trans hqrN
  let φ : N → M := fun x ↦ ⟨f x.val, hf_maps x.property⟩
  have hφ_cd : ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) q φ :=
    contMDiff_subtypeMap_linearSliceChartedSpace eN hsliceN hcoverN hsN hiN
      eM hsliceM hcoverM hsM hiM hqrN hqrM hf_maps hf_cd
  change IsLocalDiffeomorph 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) q φ
  intro x
  refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hφ_cd.contMDiffOn isOpen_univ
    (mem_univ x) BoundarylessManifold.isInteriorPoint hq ?_ rfl
  have hvalM_md := (hvalM (φ x)).mdifferentiableAt hq0
  have hφ_md := (hφ_cd x).mdifferentiableAt hq0
  have hcomp_eq := mfderiv_comp x hvalM_md hφ_md
  let gN : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n) := fun u ↦ (eN x).symm (u, 0)
  let u₀ : Fin m → ℝ := (eN x x.val).1
  have hex_eq : (u₀, (0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - m) → ℝ)) =
      eN x x.val := (hsliceN x).mk_fst_zero_eq (hcoverN x) x.property
  have hu₀_src : (u₀, (0 : _)) ∈ (eN x).target := hex_eq ▸ (eN x).map_source (hcoverN x)
  let chartN := TauCeti.linearSliceChart eN hsliceN x
  have hu₀_tgt : u₀ ∈ chartN.target := by rw [TauCeti.linearSliceChart_target]; exact hu₀_src
  have hgu₀ : gN u₀ = x.val := by dsimp only [gN, u₀]; rw [hex_eq, (eN x).left_inv (hcoverN x)]
  have hgN_diff : DifferentiableAt ℝ gN u₀ := by
    have heN_cd := (contMDiffOn_iff_contDiffOn.1 (hiN x)).contDiffAt
      ((eN x).open_target.mem_nhds hu₀_src)
    have hmk : ContDiffAt ℝ rN (fun u : Fin m → ℝ ↦
        (u, (0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - m) → ℝ))) u₀ :=
      (contDiff_id.prodMk contDiff_const).contDiffAt
    exact (heN_cd.comp u₀ hmk).differentiableAt (ENat.one_le_iff_ne_zero_withTop.mp hrN1)
  have hfg_has :
      HasFDerivAt (f ∘ gN) ((fderivWithin ℝ f N x.val).comp (fderiv ℝ gN u₀)) u₀ := by
    have hmaps_gN : MapsTo gN chartN.target N := fun u hu ↦ by
      dsimp only [chartN] at hu
      rw [TauCeti.linearSliceChart_target] at hu
      exact (hsliceN x).symm_mk_zero_mem hu
    have hf_has : HasFDerivWithinAt f (fderivWithin ℝ f N x.val) N (gN u₀) := by
      rw [hgu₀]
      exact ((hf_cd x.val x.property).differentiableWithinAt hq0).hasFDerivWithinAt
    exact (hf_has.comp u₀ hgN_diff.hasFDerivAt.hasFDerivWithinAt hmaps_gN).hasFDerivAt
      (chartN.open_target.mem_nhds hu₀_tgt)
  have hcomp_mf : mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      ((Subtype.val : M → EuclideanSpace ℝ (Fin n)) ∘ φ) x =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (((Subtype.val : M → EuclideanSpace ℝ (Fin n)) ∘ φ) x)).symm.toContinuousLinearMap ∘L
        ((fderivWithin ℝ f N x.val).comp (fderiv ℝ gN u₀)) ∘L
        (tangentSpaceCastModel 𝓘(ℝ, Fin m → ℝ) x).toContinuousLinearMap := by
    rw [(hvalM_md.comp x hφ_md).mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
    have hwritten : writtenInExtChartAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x
        ((Subtype.val : M → EuclideanSpace ℝ (Fin n)) ∘ φ) =ᶠ[𝓝 u₀] f ∘ gN := by
      filter_upwards [chartN.open_target.mem_nhds hu₀_tgt] with u hu
      dsimp only [chartN] at hu
      rw [TauCeti.linearSliceChart_target] at hu
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        Function.comp_apply, id_eq, extChartAt_coe_symm, modelWithCornersSelf_coe_symm,
        TauCeti.linearSliceChartedSpace_chartAt, φ, gN,
        TauCeti.coe_linearSliceChart_symm_apply eN hsliceN x hu]
    have hu_eq : extChartAt 𝓘(ℝ, Fin m → ℝ) x x = u₀ := by
      simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.comp_apply, id_eq,
        TauCeti.linearSliceChartedSpace_chartAt, TauCeti.linearSliceChart_apply, u₀]
    rw [hu_eq, hwritten.fderiv_eq, hfg_has.fderiv]
  intro v₁ v₂ hv
  rw [← sub_eq_zero] at hv ⊢
  let w : Fin m → ℝ := tangentSpaceCastModel 𝓘(ℝ, Fin m → ℝ) x (v₁ - v₂)
  have hcomp_zero : mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      ((Subtype.val : M → EuclideanSpace ℝ (Fin n)) ∘ φ) x (v₁ - v₂) = 0 := by
    rw [hcomp_eq, ContinuousLinearMap.comp_apply, map_sub, hv, map_zero]
  rw [hcomp_mf, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hcomp_zero
  have hfg_zero : ((fderivWithin ℝ f N x.val).comp (fderiv ℝ gN u₀)) w = 0 :=
    (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) _).symm.injective
      (hcomp_zero.trans (map_zero _).symm)
  have hmem := fderiv_sliceParam_mem_euclideanTangentSubspace hrN1 (hcoverN x) x.property
      (hsliceN x)
    (hsN x) (hiN x) w
  have hfd_zero : submanifoldFDeriv N f x.val ⟨fderiv ℝ gN u₀ w, hmem⟩ = 0 := by
    simpa only [submanifoldFDeriv_apply, ContinuousLinearMap.comp_apply] using hfg_zero
  have hzero2 : fderiv ℝ gN u₀ w = 0 :=
    congrArg Subtype.val (hf_inj x.val x.property (hfd_zero.trans (map_zero _).symm))
  have hw0 := injective_fderiv_sliceParam hrN1 (hcoverN x) x.property (hsliceN x) (hsN x) (hiN x)
    (hzero2.trans (map_zero _).symm)
  exact (tangentSpaceCastModel 𝓘(ℝ, Fin m → ℝ) x).injective (hw0.trans (map_zero _).symm)

/-- A `C^q` (`1 ≤ q`) map `f : N → M` between `m`-dimensional embedded submanifolds whose
intrinsic differential `Manifold.submanifoldFDeriv N f x` is injective at every `x ∈ N` induces
a local homeomorphism `N → M`. -/
theorem isLocalHomeomorph_subtypeMap_of_injective_submanifoldFDeriv
    {n m : ℕ} {q rN rM : ℕ∞ω} (hq : 1 ≤ q) (hqrN : q ≤ rN) (hqrM : q ≤ rM)
    {N M : Set (EuclideanSpace ℝ (Fin n))}
    (hN : IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) rN m N)
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) rM m M)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_maps : Set.MapsTo f N M) (hf_cd : ContDiffOn ℝ q f N)
    (hf_inj : ∀ x ∈ N, Function.Injective (submanifoldFDeriv N f x)) :
    IsLocalHomeomorph (fun x : N ↦ (⟨f x.val, hf_maps x.property⟩ : M)) := by
  choose eN hcoverN hsliceN hsN hiN using
    fun y : N ↦ ((isEmbeddedSubmanifold_def _ _ _ _).1 hN).2 y y.property
  choose eM hcoverM hsliceM hsM hiM using
    fun y : M ↦ ((isEmbeddedSubmanifold_def _ _ _ _).1 hM).2 y y.property
  let _ := TauCeti.linearSliceChartedSpace eN hsliceN hcoverN
  let _ := TauCeti.linearSliceChartedSpace eM hsliceM hcoverM
  exact (isLocalDiffeomorph_subtypeMap_of_injective_submanifoldFDeriv
    eN hcoverN hsliceN hsN hiN eM hcoverM hsliceM hsM hiM
    hq hqrN hqrM hf_maps hf_cd hf_inj).isLocalHomeomorph

/-- **Local-to-global `C^q` diffeomorphism criterion on embedded submanifolds**: a `C^q`
(`1 ≤ q ≤ rN, rM`) map `f` restricting to a bijection `N → M` between `m`-dimensional embedded
submanifolds with injective intrinsic differential `Manifold.submanifoldFDeriv N f x` at every
`x ∈ N` is a `C^q` submanifold diffeomorphism `N → M`. -/
theorem isSubmanifoldDiffeomorphOn_of_bijOn_of_injective_submanifoldFDeriv
    {n m : ℕ} {q rN rM : ℕ∞ω} (hq : 1 ≤ q) (hqrN : q ≤ rN) (hqrM : q ≤ rM)
    {N M : Set (EuclideanSpace ℝ (Fin n))}
    (hN : IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) rN m N)
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) rM m M)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_bij : Set.BijOn f N M) (hf_cd : ContDiffOn ℝ q f N)
    (hf_inj : ∀ x ∈ N, Function.Injective (submanifoldFDeriv N f x)) :
    IsSubmanifoldDiffeomorphOn q N M f := by
  choose eN hcoverN hsliceN hsN hiN using
    fun y : N ↦ ((isEmbeddedSubmanifold_def _ _ _ _).1 hN).2 y y.property
  choose eM hcoverM hsliceM hsM hiM using
    fun y : M ↦ ((isEmbeddedSubmanifold_def _ _ _ _).1 hM).2 y y.property
  let _ := TauCeti.linearSliceChartedSpace eN hsliceN hcoverN
  let _ := TauCeti.linearSliceChartedSpace eM hsliceM hcoverM
  have hloc := isLocalDiffeomorph_subtypeMap_of_injective_submanifoldFDeriv
    eN hcoverN hsliceN hsN hiN eM hcoverM hsliceM hsM hiM
    hq hqrN hqrM hf_bij.mapsTo hf_cd hf_inj
  have hbij : Function.Bijective (fun x : N ↦ (⟨f x.val, hf_bij.mapsTo x.property⟩ : M)) := by
    refine ⟨fun x₁ x₂ h ↦ Subtype.ext (hf_bij.injOn x₁.property x₂.property
        (congrArg Subtype.val h)),
      fun y ↦ ?_⟩
    obtain ⟨x, hx, hfx⟩ := hf_bij.surjOn y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩
  refine (isSubmanifoldDiffeomorphOn_iff_exists_diffeomorph
    eN hsliceN hcoverN hsN hiN eM hsliceM hcoverM hsM hiM hqrN hqrM f).2 ?_
  refine ⟨hloc.diffeomorphOfBijective hbij, fun x ↦ ?_⟩
  exact congrArg Subtype.val (congrFun (hloc.coe_diffeomorphOfBijective hbij) x)

end SubmanifoldDiffeomorph

/-! ### Examples -/

section Examples

/-- Scaling `y ↦ 2 • y` is a `C^q` submanifold diffeomorphism of
`Set.univ ⊆ EuclideanSpace ℝ (Fin 2)` onto itself for every regularity `q : ℕ∞ω`. -/
theorem isSubmanifoldDiffeomorphOn_univ_two_smul (q : ℕ∞ω) :
    IsSubmanifoldDiffeomorphOn q (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) Set.univ
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • y) :=
  ⟨⟨mapsTo_univ _ _, fun _ _ _ _ h ↦ smul_right_injective _ two_ne_zero h,
    fun y _ ↦ ⟨(2⁻¹ : ℝ) • y, mem_univ _, by simp⟩⟩,
    (contDiff_id.const_smul (2 : ℝ)).contDiffOn, fun y ↦ (2⁻¹ : ℝ) • y, mapsTo_univ _ _,
    ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩, (contDiff_id.const_smul (2⁻¹ : ℝ)).contDiffOn⟩

/-- Scaling `y ↦ 2 • y` is a `C^q` submanifold diffeomorphism of the `1`-dimensional embedded
submanifold `{p : EuclideanSpace ℝ (Fin 2) | p 1 = 0}` onto itself. -/
theorem isSubmanifoldDiffeomorphOn_coordLine_two_smul (q : ℕ∞ω) :
    IsSubmanifoldDiffeomorphOn q {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0}
      {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0}
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • y) := by
  have hmaps : Set.MapsTo (fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • y)
      {p | p 1 = 0} {p | p 1 = 0} := fun x (hx : x 1 = 0) ↦ by
    change ((2 : ℝ) • x) 1 = 0; simp [hx]
  have hmapsInv : Set.MapsTo (fun y : EuclideanSpace ℝ (Fin 2) ↦ (2⁻¹ : ℝ) • y)
      {p | p 1 = 0} {p | p 1 = 0} := fun y (hy : y 1 = 0) ↦ by
    change ((2⁻¹ : ℝ) • y) 1 = 0; simp [hy]
  exact ⟨⟨hmaps, fun _ _ _ _ h ↦ smul_right_injective _ two_ne_zero h,
    fun y hy ↦ ⟨(2⁻¹ : ℝ) • y, hmapsInv hy, by simp⟩⟩,
    (contDiff_id.const_smul (2 : ℝ)).contDiffOn, fun y ↦ (2⁻¹ : ℝ) • y, hmapsInv,
    ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩, (contDiff_id.const_smul (2⁻¹ : ℝ)).contDiffOn⟩

private noncomputable def coordSplitEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ) where
  toFun p := (p 0, p 1)
  invFun q := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![q.1, q.2]
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv _ := by ext <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (by fun_prop)

private theorem isEmbeddedSubmanifold_coordLine :
    IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 1
      {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0} := by
  refine isEmbeddedSubmanifold_of_sliceCharts (F := ℝ) (G := ℝ)
    (by simp) (by simp) fun y _ ↦ ?_
  refine ⟨coordSplitEquiv.toHomeomorph.toOpenPartialHomeomorph, mem_univ y, ?_,
    coordSplitEquiv.contDiff.contMDiff.contMDiffOn,
    coordSplitEquiv.symm.contDiff.contMDiff.contMDiffOn⟩
  refine TauCeti.isSliceChart_iff.2 fun z _ ↦ ?_
  change z 1 = 0 ↔ (z 0, z 1) ∈ Set.univ ×ˢ ({0} : Set ℝ)
  simp

/-- Dimension obstruction: no map can be a `C^1` submanifold diffeomorphism from the
`1`-dimensional coordinate line `{p : EuclideanSpace ℝ (Fin 2) | p 1 = 0}` onto the
`2`-dimensional ambient space `Set.univ : Set (EuclideanSpace ℝ (Fin 2))`. -/
theorem not_isSubmanifoldDiffeomorphOn_coordLine_univ
    (h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    ¬ IsSubmanifoldDiffeomorphOn 1
      {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0} Set.univ h := by
  intro hh
  have hUniv : IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 2
      (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := by
    simpa only [finrank_euclideanSpace_fin] using
      isEmbeddedSubmanifold_univ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (1 : ℕ∞ω)
  have hdim : (1 : ℕ) = 2 :=
    hh.dim_eq_of_nonempty le_rfl le_rfl le_rfl isEmbeddedSubmanifold_coordLine hUniv
      Set.univ_nonempty
  omega

/-- Injectivity obstruction: a constant map on `Set.univ : Set (EuclideanSpace ℝ (Fin 2))` is
never a `C^q` submanifold diffeomorphism onto `Set.univ`. -/
theorem not_isSubmanifoldDiffeomorphOn_univ_const (q : ℕ∞ω)
    (c : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsSubmanifoldDiffeomorphOn q (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) Set.univ
      (fun _ ↦ c) := by
  intro hh
  have heq : (0 : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
    hh.bijOn.injOn (mem_univ _) (mem_univ _) rfl
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
  simp at h0

end Examples

end Manifold
