module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace
public import TauCeti.Geometry.Manifold.Boundary.OneDimensional

import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.DiscreteSubset
import TauCeti.Topology.ConnectedComponents

/-!
# Local Topology, Boundary Discreteness, and Interior Connectedness of One-Manifolds

Under standard Lean axioms, this module develops the foundational point-set topology of
one-dimensional topological manifolds with boundary modelled on `EuclideanHalfSpace 1` and
boundaryless one-dimensional manifolds modelled on a one-dimensional real normed space `E`:

1. **Boundary neighborhoods and half-open intervals**: every boundary point `x ∈ (𝓡∂ 1).boundary M`
   has arbitrarily small open neighborhoods `V` homeomorphic to `[0, 1)` sending `0` to `x`. In
   particular, `V` and `V \ {x}` are connected, and `V \ {x}` is open in `M` and homeomorphic to
   `(0, 1)` and `ℝ` (without assuming `T1Space M`).
2. **Interior neighborhoods and openness**: every interior point `x ∉ (𝓡∂ 1).boundary M` lies in
   arbitrarily small open embeddings `ℝ → M` avoiding `(𝓡∂ 1).boundary M`. Consequently,
   `((𝓡∂ 1).boundary M)ᶜ` (equivalently `(𝓡∂ 1).interior M`) is open in `M`, `(𝓡∂ 1).boundary M`
   is closed and discrete in `M`, and `((𝓡∂ 1).boundary M)ᶜ` is covered by open arcs and carries a
   boundaryless `1`-manifold atlas.
3. **Connectedness and density of the interior**: when `M` is preconnected,
   `((𝓡∂ 1).boundary M)ᶜ` is preconnected; when `M` is nonempty, `((𝓡∂ 1).boundary M)ᶜ` is
   nonempty; when `M` is connected, `((𝓡∂ 1).boundary M)ᶜ` (and `(𝓡∂ 1).interior M`) is
   connected, and `((𝓡∂ 1).boundary M)ᶜ` is dense in every charted `EuclideanHalfSpace 1` space.
4. **Open-arc characterization of empty boundary and one-dimensional normed models**: every
   manifold modelled on a real normed space `E` with `Module.finrank ℝ E = 1` admits arbitrarily
   small open embeddings `ℝ → M` around each point, and for
   `[ChartedSpace (EuclideanHalfSpace 1) M]`, a point lies outside `(𝓡∂ 1).boundary M` if and only
   if it lies in the range of an open embedding `ℝ → M`.

## Main declarations

* `PaperLib.TopologicalSpace.isConnected_of_homeomorph_Ico`,
  `PaperLib.TopologicalSpace.isConnected_sdiff_singleton_of_homeomorph_Ico`,
  `PaperLib.TopologicalSpace.isOpen_sdiff_singleton_of_homeomorph_Ico`,
  `PaperLib.TopologicalSpace.exists_isOpenEmbedding_real_of_homeomorph_Ico`,
  `PaperLib.TopologicalSpace.nonempty_homeomorph_Ioo_sdiff_singleton_of_homeomorph_Ico`: openness,
  connectedness, and `(0, 1)` / `ℝ` parametrizations of `[0, 1)`-neighborhoods punctured at `0`.
* `PaperLib.TopologicalSpace.exists_isOpenEmbedding_real_of_finrank_one`: arbitrarily small open
  embeddings `ℝ → M` around each point of a manifold modelled on `E` with `Module.finrank ℝ E = 1`.
* `PaperLib.ModelWithCorners.exists_open_homeomorph_Ico_of_mem_boundary`,
  `PaperLib.ModelWithCorners.exists_open_isConnected_sdiff_singleton_of_mem_boundary`: arbitrarily
  small open neighborhoods of boundary points homeomorphic to `[0, 1)` with connected punctured
  complements.
* `PaperLib.ModelWithCorners.exists_isOpenEmbedding_real_of_notMem_boundary`: arbitrarily small open
  embeddings `ℝ → M` around interior points, avoiding the boundary.
* `PaperLib.ModelWithCorners.isOpen_compl_boundary_euclideanHalfSpace_one`,
  `PaperLib.ModelWithCorners.isOpen_interior_euclideanHalfSpace_one`,
  `PaperLib.ModelWithCorners.isClosed_boundary_euclideanHalfSpace_one`,
  `PaperLib.ModelWithCorners.isDiscrete_boundary_euclideanHalfSpace_one`: openness of the interior
  and closedness and discreteness of the boundary.
* `PaperLib.ModelWithCorners.isPreconnected_compl_boundary_euclideanHalfSpace_one`,
  `PaperLib.ModelWithCorners.nonempty_compl_boundary_euclideanHalfSpace_one`,
  `PaperLib.ModelWithCorners.isConnected_compl_boundary_euclideanHalfSpace_one`,
  `PaperLib.ModelWithCorners.isConnected_interior_euclideanHalfSpace_one`,
  `PaperLib.ModelWithCorners.instConnectedSpaceComplBoundary`,
  `PaperLib.ModelWithCorners.dense_compl_boundary_euclideanHalfSpace_one`,
  `PaperLib.ModelWithCorners.dense_interior_euclideanHalfSpace_one`: connectedness and density of
  the interior.
* `PaperLib.ModelWithCorners.isOpenEmbedding_val_compl_boundary`,
  `PaperLib.ModelWithCorners.exists_isOpenEmbedding_real_compl_boundary`,
  `PaperLib.ModelWithCorners.nonempty_chartedSpace_euclideanSpace_one_compl_boundary`: interior
  inclusion, open-arc cover, and boundaryless `1`-manifold atlas on `((𝓡∂ 1).boundary M)ᶜ`.
* `PaperLib.TopologicalSpace.open_arc_covered_of_boundary_empty`,
  `PaperLib.ModelWithCorners.notMem_boundary_iff_exists_isOpenEmbedding_real`,
  `PaperLib.ModelWithCorners.boundary_eq_empty_iff_open_arc_covered`: equivalence between empty
  boundary and covering by open embeddings `ℝ → M`.

## References

* Igor Vlasenko, Sergiy Maksymenko, *One-dimensional non-Hausdorff manifolds and CW complexes*,
  arXiv:2604.21868 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology WithLp

open scoped Manifold

private noncomputable def homeomorphIcoUnit {ε : ℝ} (hε : 0 < ε) :
    Ico (0 : ℝ) ε ≃ₜ Ico (0 : ℝ) 1 where
  toFun t := ⟨t.val / ε, div_nonneg t.property.1 hε.le, (div_lt_one hε).2 t.property.2⟩
  invFun s := ⟨s.val * ε, mul_nonneg s.property.1 hε.le, (mul_lt_iff_lt_one_left hε).2 s.property.2⟩
  left_inv t := Subtype.ext (div_mul_cancel₀ t.val hε.ne')
  right_inv s := Subtype.ext (mul_div_cancel_right₀ s.val hε.ne')
  continuous_toFun := (continuous_subtypeVal.div_const ε).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.mul_const ε).subtype_mk _

private noncomputable def realHomeomorphIooZeroOne : ℝ ≃ₜ Ioo (0 : ℝ) 1 :=
  (orderIsoIooNegOneOne ℝ).toHomeomorph.trans
    { toFun := fun t ↦ ⟨(t.val + 1) / 2, by linarith [t.property.1], by linarith [t.property.2]⟩
      invFun := fun s ↦ ⟨2 * s.val - 1, by linarith [s.property.1], by linarith [s.property.2]⟩
      left_inv := fun t ↦ Subtype.ext (by ring)
      right_inv := fun s ↦ Subtype.ext (by ring)
      continuous_toFun := ((continuous_subtypeVal.add continuous_const).div_const 2).subtype_mk _
      continuous_invFun :=
        ((continuous_const.mul continuous_subtypeVal).sub continuous_const).subtype_mk _ }

private noncomputable def realHomeomorphEuclideanSpace : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) where
  toFun t := toLp 2 fun _ ↦ t
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := by
    ext i
    simp [Subsingleton.elim i 0]
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
  continuous_invFun := PiLp.continuous_apply 2 _ 0

private lemma isOpenEmbedding_Ioo_Ico :
    IsOpenEmbedding
      (fun t : Ioo (0 : ℝ) 1 ↦ (⟨t.val, Ioo_subset_Ico_self t.property⟩ : Ico (0 : ℝ) 1)) := by
  let ι : Ioo (0 : ℝ) 1 → Ico (0 : ℝ) 1 := fun t ↦ ⟨t.val, Ioo_subset_Ico_self t.property⟩
  have hcont : Continuous ι := continuous_subtypeVal.subtype_mk _
  have hind : IsInducing ι :=
    IsInducing.of_comp hcont continuous_subtypeVal IsInducing.subtypeVal
  have hemb : IsEmbedding ι :=
    ⟨hind, fun _ _ h ↦ Subtype.ext (congrArg (fun u : Ico (0 : ℝ) 1 ↦ (u : ℝ)) h)⟩
  refine ⟨hemb, ?_⟩
  have hrange : Set.range ι = {t : Ico (0 : ℝ) 1 | 0 < (t : ℝ)} := by
    ext t
    refine ⟨?_, fun ht ↦ ⟨⟨t.val, ht, t.property.2⟩, Subtype.ext rfl⟩⟩
    rintro ⟨s, rfl⟩
    exact s.property.1
  rw [hrange]
  exact isOpen_Ioi.preimage continuous_subtypeVal

private lemma range_Ioo_comp_homeomorph_Ico {M : Type*} [TopologicalSpace M] {V : Set M} {x : M}
    (e : Ico (0 : ℝ) 1 ≃ₜ V) (he0 : (e ⟨0, left_mem_Ico.2 zero_lt_one⟩ : M) = x) :
    Set.range (fun t : Ioo (0 : ℝ) 1 ↦ (e ⟨t.val, Ioo_subset_Ico_self t.property⟩ : M)) =
      V \ {x} := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨(e _).property, fun hy ↦ ?_⟩
    have heq : e ⟨t.val, Ioo_subset_Ico_self t.property⟩ = e ⟨0, left_mem_Ico.2 zero_lt_one⟩ :=
      Subtype.ext (hy.trans he0.symm)
    exact t.property.1.ne' (congrArg Subtype.val (e.injective heq))
  · rintro ⟨hyV, hyx⟩
    let s := e.symm ⟨y, hyV⟩
    have hs0 : (s : ℝ) ≠ 0 := fun h0 ↦ by
      have hs' : s = ⟨0, left_mem_Ico.2 zero_lt_one⟩ := Subtype.ext h0
      have hy' : (⟨y, hyV⟩ : V) = e ⟨0, left_mem_Ico.2 zero_lt_one⟩ :=
        (e.apply_symm_apply ⟨y, hyV⟩).symm.trans (congrArg e hs')
      exact hyx (congrArg Subtype.val hy' |>.trans he0)
    refine ⟨⟨s.val, lt_of_le_of_ne s.property.1 (Ne.symm hs0), s.property.2⟩, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hyV⟩)

private lemma isOpenEmbedding_real_chart_of_openEmbedding {H M : Type*} [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {φ : ℝ → H} (hφ : IsOpenEmbedding φ) {x : M}
    (hx : chartAt H x x ∈ Set.range φ) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ e : ℝ → M, IsOpenEmbedding e ∧ x ∈ Set.range e ∧ Set.range e ⊆ U ∧
      ∀ t, e t ∈ (chartAt H x).source ∧ chartAt H x (e t) ∈ Set.range φ := by
  let c := chartAt H x
  let U₀ := interior U
  have hxU₀ : x ∈ U₀ := mem_interior_iff_mem_nhds.mpr hU
  let W : Set H := c.target ∩ c.symm ⁻¹' U₀
  have hW : IsOpen W := c.isOpen_inter_preimage_symm isOpen_interior
  have hxW : c x ∈ W :=
    ⟨mem_chart_target H x,
      by simpa only [mem_preimage, c.left_inv (mem_chart_source H x)] using hxU₀⟩
  obtain ⟨t₀, ht₀⟩ := hx
  have ht₀_mem : t₀ ∈ φ ⁻¹' W := by simpa only [mem_preimage, ht₀] using hxW
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hW.preimage hφ.continuous) t₀ ht₀_mem
  let σ : ℝ → ℝ := fun s ↦ t₀ + r * (orderIsoIooNegOneOne ℝ s : ℝ)
  have hσ_emb : IsOpenEmbedding σ :=
    (Homeomorph.addLeft t₀).isOpenEmbedding.comp
      ((Homeomorph.mulLeft₀ r hr.ne').isOpenEmbedding.comp
        (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
          (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding))
  have hσ_ball : ∀ s : ℝ, σ s ∈ Metric.ball t₀ r := fun s ↦ by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hr]
    have habs : |(orderIsoIooNegOneOne ℝ s : ℝ)| < 1 :=
      abs_lt.mpr (orderIsoIooNegOneOne ℝ s).property
    nlinarith
  have hg_sub : Set.range (φ ∘ σ) ⊆ c.symm.source := by
    rintro _ ⟨s, rfl⟩
    exact (hball (hσ_ball s)).1
  let e : ℝ → M := c.symm ∘ (φ ∘ σ)
  refine ⟨e, c.symm.isOpenEmbedding_comp (hφ.comp hσ_emb) hg_sub, ?_, ?_, ?_⟩
  · refine ⟨(orderIsoIooNegOneOne ℝ).symm ⟨0, by norm_num⟩, ?_⟩
    simp only [e, Function.comp_apply, σ, OrderIso.apply_symm_apply, Subtype.coe_mk, mul_zero,
      add_zero, ht₀]
    exact c.left_inv (mem_chart_source H x)
  · rintro _ ⟨s, rfl⟩
    exact interior_subset (hball (hσ_ball s)).2
  · intro s
    have hsW : φ (σ s) ∈ W := hball (hσ_ball s)
    refine ⟨c.map_target hsW.1, ?_⟩
    dsimp only [e, Function.comp_apply]
    rw [c.right_inv hsW.1]
    exact ⟨σ s, rfl⟩

namespace PaperLib.TopologicalSpace

section OneManifoldBasic

variable {M : Type*} [TopologicalSpace M]

/-- A subset homeomorphic to the half-open interval `[0, 1)` is connected. -/
theorem isConnected_of_homeomorph_Ico {V : Set M} (e : Ico (0 : ℝ) 1 ≃ₜ V) :
    IsConnected V := by
  have hc : ConnectedSpace (Ico (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ico zero_lt_one)
  have hrange : Set.range (Subtype.val ∘ e) = V := by
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ, Subtype.range_coe]
  rw [← hrange]
  exact isConnected_range (continuous_subtypeVal.comp e.continuous)

/-- Puncturing a homeomorphic copy `V` of `[0, 1)` at the image `x` of `0` leaves a connected
(in particular nonempty) set `V \ {x}`. -/
theorem isConnected_sdiff_singleton_of_homeomorph_Ico {V : Set M} {x : M}
    (e : Ico (0 : ℝ) 1 ≃ₜ V) (he0 : (e ⟨0, left_mem_Ico.2 zero_lt_one⟩ : M) = x) :
    IsConnected (V \ {x}) := by
  let f : Ioo (0 : ℝ) 1 → M := fun t ↦ (e ⟨t.val, Ioo_subset_Ico_self t.property⟩ : M)
  have hf_cont : Continuous f :=
    continuous_subtypeVal.comp (e.continuous.comp (continuous_subtypeVal.subtype_mk _))
  have hc : ConnectedSpace (Ioo (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioo zero_lt_one)
  rw [← range_Ioo_comp_homeomorph_Ico e he0]
  exact isConnected_range hf_cont

/-- Puncturing an open homeomorphic copy `V` of `[0, 1)` at the image `x` of `0` yields an open
subset `V \ {x}` of `M` (without requiring `T1Space M`). -/
theorem isOpen_sdiff_singleton_of_homeomorph_Ico {V : Set M} {x : M} (hV : IsOpen V)
    (e : Ico (0 : ℝ) 1 ≃ₜ V) (he0 : (e ⟨0, left_mem_Ico.2 zero_lt_one⟩ : M) = x) :
    IsOpen (V \ {x}) := by
  let f : Ioo (0 : ℝ) 1 → M := fun t ↦ (e ⟨t.val, Ioo_subset_Ico_self t.property⟩ : M)
  have hf_emb : IsOpenEmbedding f :=
    hV.isOpenEmbedding_subtypeVal.comp (e.isOpenEmbedding.comp isOpenEmbedding_Ioo_Ico)
  rw [← range_Ioo_comp_homeomorph_Ico e he0]
  exact hf_emb.isOpen_range

/-- An open homeomorphic copy `V` of `[0, 1)` punctured at the image `x` of `0` is the range of
an open embedding `ℝ → M`. -/
theorem exists_isOpenEmbedding_real_of_homeomorph_Ico {V : Set M} {x : M} (hV : IsOpen V)
    (e : Ico (0 : ℝ) 1 ≃ₜ V) (he0 : (e ⟨0, left_mem_Ico.2 zero_lt_one⟩ : M) = x) :
    ∃ g : ℝ → M, IsOpenEmbedding g ∧ Set.range g = V \ {x} := by
  let f : Ioo (0 : ℝ) 1 → M := fun t ↦ (e ⟨t.val, Ioo_subset_Ico_self t.property⟩ : M)
  have hf_emb : IsOpenEmbedding f :=
    hV.isOpenEmbedding_subtypeVal.comp (e.isOpenEmbedding.comp isOpenEmbedding_Ioo_Ico)
  refine ⟨f ∘ realHomeomorphIooZeroOne, hf_emb.comp realHomeomorphIooZeroOne.isOpenEmbedding, ?_⟩
  rw [Set.range_comp, realHomeomorphIooZeroOne.surjective.range_eq, Set.image_univ]
  exact range_Ioo_comp_homeomorph_Ico e he0

/-- Puncturing a homeomorphic copy `V` of `[0, 1)` at the image `x` of `0` yields a space
homeomorphic to the open unit interval `(0, 1)`. -/
theorem nonempty_homeomorph_Ioo_sdiff_singleton_of_homeomorph_Ico {V : Set M} {x : M}
    (e : Ico (0 : ℝ) 1 ≃ₜ V) (he0 : (e ⟨0, left_mem_Ico.2 zero_lt_one⟩ : M) = x) :
    Nonempty (Ioo (0 : ℝ) 1 ≃ₜ ↥(V \ {x})) := by
  have toFun_mem : ∀ t : Ioo (0 : ℝ) 1, (e ⟨t.val,
    Ioo_subset_Ico_self t.property⟩ : M) ∈ V \ {x} := by
    intro t
    rw [← range_Ioo_comp_homeomorph_Ico e he0]
    exact ⟨t, rfl⟩
  have invFun_mem : ∀ y : ↥(V \ {x}), (e.symm ⟨y.val, y.property.1⟩ : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    intro y
    let s := e.symm ⟨y.val, y.property.1⟩
    have hs0 : (s : ℝ) ≠ 0 := fun h0 ↦ by
      have hs' : s = ⟨0, left_mem_Ico.2 zero_lt_one⟩ := Subtype.ext h0
      have hy' : (⟨y.val, y.property.1⟩ : V) = e ⟨0, left_mem_Ico.2 zero_lt_one⟩ :=
        (e.apply_symm_apply ⟨y.val, y.property.1⟩).symm.trans (congrArg e hs')
      exact y.property.2 (congrArg Subtype.val hy' |>.trans he0)
    exact ⟨lt_of_le_of_ne s.property.1 (Ne.symm hs0), s.property.2⟩
  refine ⟨{
    toFun := fun t ↦ ⟨(e ⟨t.val, Ioo_subset_Ico_self t.property⟩ : M), toFun_mem t⟩
    invFun := fun y ↦ ⟨(e.symm ⟨y.val, y.property.1⟩ : ℝ), invFun_mem y⟩
    left_inv := fun t ↦ Subtype.ext <|
      congrArg (fun u : Ico (0 : ℝ) 1 ↦ (u : ℝ))
        (e.symm_apply_apply ⟨t.val, Ioo_subset_Ico_self t.property⟩)
    right_inv := fun y ↦ Subtype.ext <|
      congrArg (fun u : V ↦ (u : M)) (e.apply_symm_apply ⟨y.val, y.property.1⟩)
    continuous_toFun :=
      (continuous_subtypeVal.comp
        (e.continuous.comp (continuous_subtypeVal.subtype_mk _))).subtype_mk _
    continuous_invFun :=
      (continuous_subtypeVal.comp
        (e.symm.continuous.comp (continuous_subtypeVal.subtype_mk _))).subtype_mk _ }⟩

/-- Every point `x` of a manifold modelled on a one-dimensional real normed space `E` admits an
open embedding `e : ℝ → M` whose image contains `x` and lies inside any prescribed neighborhood
`U ∈ 𝓝 x`. -/
theorem exists_isOpenEmbedding_real_of_finrank_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ChartedSpace E M] (hE : Module.finrank ℝ E = 1) (x : M) {U : Set M}
    (hU : U ∈ 𝓝 x) :
    ∃ e : ℝ → M, IsOpenEmbedding e ∧ x ∈ Set.range e ∧ Set.range e ⊆ U := by
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let L : ℝ ≃L[ℝ] E :=
    (LinearEquiv.ofFinrankEq ℝ E (by rw [Module.finrank_self, hE])).toContinuousLinearEquiv
  obtain ⟨e, he, hxe, heU, -⟩ := isOpenEmbedding_real_chart_of_openEmbedding
    (L.toHomeomorph.isOpenEmbedding)
    (by rw [L.toHomeomorph.surjective.range_eq]; exact mem_univ _) hU
  exact ⟨e, he, hxe, heU⟩

end OneManifoldBasic

end PaperLib.TopologicalSpace

namespace PaperLib.ModelWithCorners

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]

/-- Every boundary point `x ∈ (𝓡∂ 1).boundary M` admits an open neighborhood `V` inside any
prescribed neighborhood `U ∈ 𝓝 x` that is homeomorphic to `[0, 1)` via a homeomorphism carrying
`0` to `x`. -/
theorem exists_open_homeomorph_Ico_of_mem_boundary {x : M} (hx : x ∈ (𝓡∂ 1).boundary M)
    {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧
      ∃ e : Ico (0 : ℝ) 1 ≃ₜ V, (e ⟨0, left_mem_Ico.2 zero_lt_one⟩ : M) = x := by
  let c := chartAt (EuclideanHalfSpace 1) x
  have hxs : x ∈ c.source := mem_chart_source (EuclideanHalfSpace 1) x
  have hcx0 : c x = 0 := TauCeti.EuclideanHalfSpace.eq_zero_iff.mpr
    ((TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_one_iff hxs).mp hx)
  let W : Set (EuclideanHalfSpace 1) := c.target ∩ c.symm ⁻¹' interior U
  have hW : IsOpen W := c.isOpen_inter_preimage_symm isOpen_interior
  have h0W : (0 : EuclideanHalfSpace 1) ∈ W := by
    refine ⟨hcx0 ▸ c.map_source hxs, ?_⟩
    simp only [mem_preimage, ← hcx0, c.left_inv hxs]
    exact mem_interior_iff_mem_nhds.mpr hU
  obtain ⟨ε, hε, hεW⟩ := TauCeti.EuclideanHalfSpace.exists_normalIio_subset hW h0W
  let V : Set M := c.symm '' TauCeti.EuclideanHalfSpace.normalIio ε
  have hV_open : IsOpen V := by
    have hV_eq : V = c.source ∩ c ⁻¹' TauCeti.EuclideanHalfSpace.normalIio ε := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        have hct : t ∈ c.target := (hεW ht).1
        exact ⟨c.map_target hct, by simpa only [mem_preimage, c.right_inv hct] using ht⟩
      · rintro ⟨hy, hcy⟩
        exact ⟨c y, hcy, c.left_inv hy⟩
    rw [hV_eq]
    exact c.continuousOn.isOpen_inter_preimage c.open_source
      (TauCeti.EuclideanHalfSpace.isOpen_normalIio ε)
  have hVU : V ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact interior_subset (hεW ht).2
  have hxV : x ∈ V := ⟨0, TauCeti.EuclideanHalfSpace.zero_mem_normalIio hε, by
    rw [← hcx0, c.left_inv hxs]⟩
  have hV_sub : V ⊆ c.source := by
    rintro _ ⟨t, ht, rfl⟩
    exact c.map_target (hεW ht).1
  have hcV_img : c '' V = TauCeti.EuclideanHalfSpace.normalIio ε :=
    c.image_symm_image_of_subset_target fun _ ht ↦ (hεW ht).1
  let hcV : ↥V ≃ₜ ↥(TauCeti.EuclideanHalfSpace.normalIio ε) :=
    c.homeomorphOfImageSubsetSource hV_sub hcV_img
  let e : Ico (0 : ℝ) 1 ≃ₜ V :=
    (homeomorphIcoUnit hε).symm.trans
      ((TauCeti.EuclideanHalfSpace.homeomorphNormalIio ε).symm.trans hcV.symm)
  refine ⟨V, hVU, hV_open, hxV, e, ?_⟩
  have hval : (hcV ⟨x, hxV⟩ : EuclideanHalfSpace 1) = c x := rfl
  have hcoe_symm : (e.symm ⟨x, hxV⟩ : ℝ) =
      (TauCeti.EuclideanHalfSpace.homeomorphNormalIio ε (hcV ⟨x, hxV⟩) : ℝ) / ε := rfl
  have he_symm : e.symm ⟨x, hxV⟩ = ⟨0, left_mem_Ico.2 zero_lt_one⟩ := by
    apply Subtype.ext
    rw [hcoe_symm, TauCeti.EuclideanHalfSpace.coe_homeomorphNormalIio, hval, hcx0,
      TauCeti.EuclideanHalfSpace.val_zero_apply, zero_div]
  have he0 : e ⟨0, left_mem_Ico.2 zero_lt_one⟩ = ⟨x, hxV⟩ :=
    (e.symm_apply_eq.mp he_symm).symm
  exact congrArg Subtype.val he0

/-- Every boundary point `x ∈ (𝓡∂ 1).boundary M` admits arbitrarily small open connected
neighborhoods `V` whose punctured complements `V \ {x}` are also connected. -/
theorem exists_open_isConnected_sdiff_singleton_of_mem_boundary {x : M}
    (hx : x ∈ (𝓡∂ 1).boundary M) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ IsConnected V ∧ IsConnected (V \ {x}) := by
  obtain ⟨V, hVU, hVo, hxV, e, he0⟩ := exists_open_homeomorph_Ico_of_mem_boundary hx hU
  exact ⟨V, hVU, hVo, hxV, TopologicalSpace.isConnected_of_homeomorph_Ico e,
    TopologicalSpace.isConnected_sdiff_singleton_of_homeomorph_Ico e he0⟩

/-- Every interior point `x ∉ (𝓡∂ 1).boundary M` admits an open embedding `e : ℝ → M` whose
image contains `x`, lies inside any prescribed neighborhood `U ∈ 𝓝 x`, and avoids
`(𝓡∂ 1).boundary M`. -/
theorem exists_isOpenEmbedding_real_of_notMem_boundary {x : M}
    (hx : x ∉ (𝓡∂ 1).boundary M) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ e : ℝ → M, IsOpenEmbedding e ∧ x ∈ Set.range e ∧
      Set.range e ⊆ U ∧ Set.range e ⊆ ((𝓡∂ 1).boundary M)ᶜ := by
  let φ : ℝ → EuclideanHalfSpace 1 :=
    TauCeti.EuclideanHalfSpace.interiorEmbedding 0 ∘ realHomeomorphEuclideanSpace
  have hφ_emb : IsOpenEmbedding φ :=
    (TauCeti.EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding 0).comp
      realHomeomorphEuclideanSpace.isOpenEmbedding
  have hφ_range : Set.range φ = {y : EuclideanHalfSpace 1 | 0 < y.val 0} := by
    rw [Set.range_comp, realHomeomorphEuclideanSpace.surjective.range_eq, Set.image_univ,
      TauCeti.EuclideanHalfSpace.range_interiorEmbedding 0]
  have hxs : x ∈ (chartAt (EuclideanHalfSpace 1) x).source :=
    mem_chart_source (EuclideanHalfSpace 1) x
  have hcx_pos : 0 < (chartAt (EuclideanHalfSpace 1) x x).val 0 :=
    lt_of_le_of_ne (chartAt (EuclideanHalfSpace 1) x x).property
      (Ne.symm ((TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_one_iff hxs).not.mp hx))
  obtain ⟨e, he, hxe, heU, he_src⟩ := isOpenEmbedding_real_chart_of_openEmbedding hφ_emb
    (by rw [hφ_range]; exact hcx_pos) hU
  refine ⟨e, he, hxe, heU, ?_⟩
  rintro _ ⟨t, rfl⟩ htB
  have ht_mem : chartAt (EuclideanHalfSpace 1) x (e t) ∈ Set.range φ := (he_src t).2
  rw [hφ_range] at ht_mem
  have ht_pos : 0 < (chartAt (EuclideanHalfSpace 1) x (e t)).val 0 := ht_mem
  have ht_zero : (chartAt (EuclideanHalfSpace 1) x (e t)).val 0 = 0 :=
    (TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_one_iff (he_src t).1).mp htB
  exact ht_pos.ne' ht_zero

/-- The complement of the boundary of a topological manifold modelled on `EuclideanHalfSpace 1`
is open. -/
theorem isOpen_compl_boundary_euclideanHalfSpace_one :
    IsOpen ((𝓡∂ 1).boundary M)ᶜ := by
  refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
  obtain ⟨e, he, hxe, _, heB⟩ := exists_isOpenEmbedding_real_of_notMem_boundary hx Filter.univ_mem
  exact ⟨Set.range e, heB, he.isOpen_range, hxe⟩

/-- The interior of a topological manifold modelled on `EuclideanHalfSpace 1` is open. -/
theorem isOpen_interior_euclideanHalfSpace_one :
    IsOpen ((𝓡∂ 1).interior M) := by
  rw [← _root_.ModelWithCorners.compl_boundary]
  exact isOpen_compl_boundary_euclideanHalfSpace_one

/-- The boundary of a topological manifold modelled on `EuclideanHalfSpace 1` is closed. -/
theorem isClosed_boundary_euclideanHalfSpace_one :
    IsClosed ((𝓡∂ 1).boundary M) :=
  isOpen_compl_iff.mp isOpen_compl_boundary_euclideanHalfSpace_one

/-- The boundary of a topological manifold modelled on `EuclideanHalfSpace 1` is discrete: each
chart domain around a boundary point contains no other boundary points. -/
theorem isDiscrete_boundary_euclideanHalfSpace_one :
    IsDiscrete ((𝓡∂ 1).boundary M) := by
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x hx ↦ ?_
  let c := chartAt (EuclideanHalfSpace 1) x
  refine ⟨c.source, c.open_source, ?_⟩
  ext y
  refine ⟨fun ⟨hyc, hyB⟩ ↦ ?_, fun hy ↦ ?_⟩
  · have hy0 : c y = 0 := TauCeti.EuclideanHalfSpace.eq_zero_iff.mpr
      ((TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_one_iff hyc).mp hyB)
    have hx0 : c x = 0 := TauCeti.EuclideanHalfSpace.eq_zero_iff.mpr
      ((TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_one_iff
        (mem_chart_source _ x)).mp hx)
    exact c.injOn hyc (mem_chart_source _ x) (hy0.trans hx0.symm)
  · rw [mem_singleton_iff.mp hy]
    exact ⟨mem_chart_source _ x, hx⟩

/-- Removing the boundary of a preconnected topological manifold modelled on
`EuclideanHalfSpace 1` leaves a preconnected interior. -/
theorem isPreconnected_compl_boundary_euclideanHalfSpace_one [PreconnectedSpace M] :
    IsPreconnected ((𝓡∂ 1).boundary M)ᶜ := by
  refine TauCeti.isPreconnected_compl_of_isDiscrete
    isClosed_boundary_euclideanHalfSpace_one isDiscrete_boundary_euclideanHalfSpace_one ?_
  intro x hx U hU
  obtain ⟨V, hVU, hVo, hxV, -, hVconn⟩ :=
    exists_open_isConnected_sdiff_singleton_of_mem_boundary hx hU
  exact ⟨V, hVo.mem_nhds hxV, hVU, hVconn⟩

/-- Every nonempty topological manifold modelled on `EuclideanHalfSpace 1` has nonempty
interior. -/
theorem nonempty_compl_boundary_euclideanHalfSpace_one [Nonempty M] :
    ((𝓡∂ 1).boundary M)ᶜ.Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty M›
  let c := chartAt (EuclideanHalfSpace 1) x
  let r₀ : ℝ := (c x).val 0
  have hpre : IsOpen (TauCeti.EuclideanHalfSpace.normalRay ⁻¹' c.target) :=
    c.open_target.preimage TauCeti.EuclideanHalfSpace.continuous_normalRay
  have hr₀ : r₀ ∈ TauCeti.EuclideanHalfSpace.normalRay ⁻¹' c.target := by
    simpa only [mem_preimage, r₀, TauCeti.EuclideanHalfSpace.normalRay_normalCoord] using
      mem_chart_target (EuclideanHalfSpace 1) x
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hpre r₀ hr₀
  have hmem : TauCeti.EuclideanHalfSpace.normalRay (r₀ + δ / 2) ∈ c.target :=
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
  have hpos : 0 < r₀ + δ / 2 := add_pos_of_nonneg_of_pos (c x).property (half_pos hδ)
  refine ⟨c.symm (TauCeti.EuclideanHalfSpace.normalRay (r₀ + δ / 2)), fun hyB ↦ ?_⟩
  have hzero : (c (c.symm (TauCeti.EuclideanHalfSpace.normalRay (r₀ + δ / 2)))).val 0 = 0 :=
    (TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_one_iff (c.map_target hmem)).mp hyB
  rw [c.right_inv hmem, TauCeti.EuclideanHalfSpace.normalRay_coe_apply,
    max_eq_left hpos.le] at hzero
  exact hpos.ne' hzero

/-- The complement of the boundary of a connected topological manifold modelled on
`EuclideanHalfSpace 1` is connected. -/
theorem isConnected_compl_boundary_euclideanHalfSpace_one [ConnectedSpace M] :
    IsConnected ((𝓡∂ 1).boundary M)ᶜ :=
  ⟨nonempty_compl_boundary_euclideanHalfSpace_one,
    isPreconnected_compl_boundary_euclideanHalfSpace_one⟩

/-- The interior of a connected topological manifold modelled on `EuclideanHalfSpace 1` is
connected. -/
theorem isConnected_interior_euclideanHalfSpace_one [ConnectedSpace M] :
    IsConnected ((𝓡∂ 1).interior M) := by
  rw [← _root_.ModelWithCorners.compl_boundary]
  exact isConnected_compl_boundary_euclideanHalfSpace_one

/-- The interior `((𝓡∂ 1).boundary M)ᶜ` of a connected topological manifold modelled on
`EuclideanHalfSpace 1` is a connected space. -/
scoped instance instConnectedSpaceComplBoundary [ConnectedSpace M] :
    ConnectedSpace ↥((𝓡∂ 1).boundary M)ᶜ :=
  isConnected_iff_connectedSpace.mp isConnected_compl_boundary_euclideanHalfSpace_one

/-- The interior `((𝓡∂ 1).boundary M)ᶜ` is dense in every topological manifold modelled on
`EuclideanHalfSpace 1`. -/
theorem dense_compl_boundary_euclideanHalfSpace_one :
    Dense ((𝓡∂ 1).boundary M)ᶜ := by
  refine dense_iff_inter_open.mpr fun U hU ⟨x, hxU⟩ ↦ ?_
  by_cases hxB : x ∈ (𝓡∂ 1).boundary M
  · obtain ⟨W, hWo, hWB⟩ :=
      isDiscrete_iff_forall_mem_exists_isOpen.mp isDiscrete_boundary_euclideanHalfSpace_one x hxB
    have hxW : x ∈ W := (hWB.symm ▸ mem_singleton x : x ∈ W ∩ (𝓡∂ 1).boundary M).1
    obtain ⟨V, hVU, -, -, -, hVconn⟩ := exists_open_isConnected_sdiff_singleton_of_mem_boundary
      hxB ((hU.inter hWo).mem_nhds ⟨hxU, hxW⟩)
    obtain ⟨y, hyV, hyx⟩ := hVconn.nonempty
    refine ⟨y, (hVU hyV).1, fun hyB ↦ hyx ?_⟩
    exact mem_singleton_iff.mp (hWB ▸ ⟨(hVU hyV).2, hyB⟩)
  · exact ⟨x, hxU, hxB⟩

/-- The interior `(𝓡∂ 1).interior M` is dense in every topological manifold modelled on
`EuclideanHalfSpace 1`. -/
theorem dense_interior_euclideanHalfSpace_one :
    Dense ((𝓡∂ 1).interior M) := by
  rw [← _root_.ModelWithCorners.compl_boundary]
  exact dense_compl_boundary_euclideanHalfSpace_one

/-- The subtype inclusion `((𝓡∂ 1).boundary M)ᶜ → M` is an open embedding. -/
theorem isOpenEmbedding_val_compl_boundary :
    IsOpenEmbedding (Subtype.val : ↥((𝓡∂ 1).boundary M)ᶜ → M) :=
  isOpen_compl_boundary_euclideanHalfSpace_one.isOpenEmbedding_subtypeVal

/-- Every point of the interior `((𝓡∂ 1).boundary M)ᶜ` lies in the image of an open embedding
`ℝ → ↥((𝓡∂ 1).boundary M)ᶜ`. -/
theorem exists_isOpenEmbedding_real_compl_boundary (x : ↥((𝓡∂ 1).boundary M)ᶜ) :
    ∃ e : ℝ → ↥((𝓡∂ 1).boundary M)ᶜ, IsOpenEmbedding e ∧ x ∈ Set.range e := by
  obtain ⟨g, hg, ⟨t₀, ht₀⟩, -, hgB⟩ :=
    exists_isOpenEmbedding_real_of_notMem_boundary x.property Filter.univ_mem
  let e : ℝ → ↥((𝓡∂ 1).boundary M)ᶜ :=
    Set.codRestrict g ((𝓡∂ 1).boundary M)ᶜ fun t ↦ hgB ⟨t, rfl⟩
  refine ⟨e, (isOpenEmbedding_val_compl_boundary.of_comp_iff e).mp hg, ⟨t₀, Subtype.ext ht₀⟩⟩

/-- The interior `((𝓡∂ 1).boundary M)ᶜ` carries a topological `1`-manifold atlas modelled on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem nonempty_chartedSpace_euclideanSpace_one_compl_boundary :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 1)) ↥((𝓡∂ 1).boundary M)ᶜ) := by
  have hc : ∀ x : ↥((𝓡∂ 1).boundary M)ᶜ,
      ∃ c : OpenPartialHomeomorph ↥((𝓡∂ 1).boundary M)ᶜ (EuclideanSpace ℝ (Fin 1)),
        x ∈ c.source := fun x ↦ by
    obtain ⟨e, he, hxe⟩ := exists_isOpenEmbedding_real_compl_boundary x
    let g : EuclideanSpace ℝ (Fin 1) → ↥((𝓡∂ 1).boundary M)ᶜ :=
      e ∘ realHomeomorphEuclideanSpace.symm
    have hg : IsOpenEmbedding g := he.comp realHomeomorphEuclideanSpace.symm.isOpenEmbedding
    refine ⟨(hg.toOpenPartialHomeomorph g).symm, ?_⟩
    simpa only [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target,
      g, Set.range_comp, realHomeomorphEuclideanSpace.symm.surjective.range_eq,
      Set.image_univ] using hxe
  choose c hc using hc
  exact ⟨{ atlas := Set.range c
           chartAt := c
           mem_chart_source := hc
           chart_mem_atlas := Set.mem_range_self }⟩

/-- A point of a charted `EuclideanHalfSpace 1` manifold is an interior point if and only if it
lies in the image of an open embedding `ℝ → M`. -/
theorem notMem_boundary_iff_exists_isOpenEmbedding_real (x : M) :
    x ∉ (𝓡∂ 1).boundary M ↔ ∃ e : ℝ → M, IsOpenEmbedding e ∧ x ∈ Set.range e := by
  constructor
  · intro hx
    obtain ⟨e, he, hxe, -⟩ := exists_isOpenEmbedding_real_of_notMem_boundary hx Filter.univ_mem
    exact ⟨e, he, hxe⟩
  · rintro ⟨e, he, t₀, ht₀⟩ hxB
    obtain ⟨V, hVe, hVo, hxV, φ, hφ0⟩ :=
      exists_open_homeomorph_Ico_of_mem_boundary hxB (he.isOpen_range.mem_nhds ⟨t₀, ht₀⟩)
    have hVconn : IsConnected (V \ {x}) :=
      TopologicalSpace.isConnected_sdiff_singleton_of_homeomorph_Ico φ hφ0
    let W : Set ℝ := e ⁻¹' V
    have hW_open : IsOpen W := hVo.preimage he.continuous
    have ht₀W : t₀ ∈ W := by simpa only [W, mem_preimage, ht₀] using hxV
    have himg : e '' (W \ {t₀}) = V \ {x} := by
      ext y
      constructor
      · rintro ⟨t, ⟨htW, htt₀⟩, rfl⟩
        exact ⟨htW, fun hy ↦ htt₀ (he.injective (hy.trans ht₀.symm))⟩
      · rintro ⟨hyV, hyx⟩
        obtain ⟨t, rfl⟩ := hVe hyV
        exact ⟨t, ⟨hyV, fun htt₀ ↦ hyx (htt₀ ▸ ht₀)⟩, rfl⟩
    have hWconn : IsPreconnected (W \ {t₀}) :=
      he.isInducing.isPreconnected_image.mp (himg ▸ hVconn.isPreconnected)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW_open t₀ ht₀W
    have hsub : W \ {t₀} ⊆ (W ∩ Iio t₀) ∪ (W ∩ Ioi t₀) := fun t ⟨htW, htt₀⟩ ↦
      (lt_or_gt_of_ne htt₀).imp (fun hlt ↦ ⟨htW, hlt⟩) (fun hgt ↦ ⟨htW, hgt⟩)
    have hdisj : (W \ {t₀}) ∩ ((W ∩ Iio t₀) ∩ (W ∩ Ioi t₀)) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun t ht ↦ lt_asymm ht.2.1.2 ht.2.2.2
    have hm1 : t₀ - δ / 2 ∈ W ∩ Iio t₀ :=
      ⟨hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith),
        mem_Iio.mpr (by linarith)⟩
    have hm2 : t₀ + δ / 2 ∈ W ∩ Ioi t₀ :=
      ⟨hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith),
        mem_Ioi.mpr (by linarith)⟩
    rcases isPreconnected_iff_subset_of_disjoint.mp hWconn (W ∩ Iio t₀) (W ∩ Ioi t₀)
      (hW_open.inter isOpen_Iio) (hW_open.inter isOpen_Ioi) hsub hdisj with hL | hR
    · have hlt : t₀ + δ / 2 < t₀ :=
        mem_Iio.mp (hL ⟨hm2.1, fun heq ↦ by linarith [mem_singleton_iff.mp heq]⟩).2
      linarith
    · have hlt : t₀ < t₀ - δ / 2 :=
        mem_Ioi.mp (hR ⟨hm1.1, fun heq ↦ by linarith [mem_singleton_iff.mp heq]⟩).2
      linarith

/-- A topological manifold modelled on `EuclideanHalfSpace 1` has empty boundary if and only if
every point lies in the image of an open embedding `ℝ → M`. -/
theorem boundary_eq_empty_iff_open_arc_covered :
    (𝓡∂ 1).boundary M = ∅ ↔ ∀ x : M, ∃ e : ℝ → M, IsOpenEmbedding e ∧ x ∈ Set.range e := by
  rw [eq_empty_iff_forall_notMem]
  exact forall_congr' fun x ↦ notMem_boundary_iff_exists_isOpenEmbedding_real x

end PaperLib.ModelWithCorners

namespace PaperLib.TopologicalSpace

/-- A topological manifold modelled on `EuclideanHalfSpace 1` with empty boundary is covered by
open embeddings `ℝ → M`. -/
theorem open_arc_covered_of_boundary_empty {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (hM : (𝓡∂ 1).boundary M = ∅) :
    ∀ x : M, ∃ e : ℝ → M, IsOpenEmbedding e ∧ x ∈ Set.range e :=
  ModelWithCorners.boundary_eq_empty_iff_open_arc_covered.mp hM

end PaperLib.TopologicalSpace
