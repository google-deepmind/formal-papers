module

public import PaperLib.Geometry.Convex.PolyhedralFan.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# Simplicial Conical Coordinates and Hausdorff Distance Bounds

Conical barycentric coordinates on complete simplicial real polyhedral fans, maximal coordinate
constants, ray reconstruction of support functions, and $\ell^2$ Hausdorff distance bounds for
convex bodies, together with canonical Euclidean quadrant-fan and square-pyramid witnesses:

- **Indexed ray generators (`Convex.PolyhedralFan.HasRayGenerators`)**: nonvanishing ray vectors
  `v : ι → E` spanning pairwise distinct extremal rays of `Δ` that generate every cone `σ ∈ Δ.cones`
  via `{v i | v i ∈ σ}`; linear independence and dimension bound `(activeRays v σ).card ≤ finrank E`
  for simplicial cones; and the open-orthant relative-interior characterization
  `x ∈ intrinsicInterior ℝ (σ : Set E) ↔ ∃ c ≥ 0, (∀ i, 0 < c i ↔ v i ∈ σ) ∧ ∑ i, c i • v i = x`.
- **Conical barycentric coordinates (`Convex.PolyhedralFan.coneCoords`)**: unique nonnegative
  coordinates `[u]^Δ : ι → ℝ` supported on `{i | v i ∈ Δ.carrier u}` summing to `u`; conewise
  uniqueness, positive homogeneity, conewise additivity, evaluation on ray generators
  (`coneCoords Δ v (v i) = Pi.single i 1`), sparsity (`ncard ≤ finrank ℝ E`), conewise linear
  extension (`exists_linearMap_eqOn_coneCoords`), and global continuity (`continuous_coneCoords`).
- **Maximal coordinate constant (`Convex.PolyhedralFan.coneCoordsBound`) and Hausdorff bound**:
  attainment and positivity of $c^\Delta = \sup_{\|u\| = 1, i} [u]^\Delta_i$, componentwise and
  Euclidean $\ell^2$ bounds $\|[u]^\Delta\|_2 \le \sqrt{\dim E}\, c^\Delta \|u\|$, ray
  reconstruction $h_P(u) = \sum_i h_P(v_i) [u]^\Delta_i$, and the Hausdorff estimate
  $d_{\mathrm{H}}(P, Q) \le \sqrt{\dim E}\, c^\Delta \|(h_P(v_i) - h_Q(v_i))_i\|_2$.
- **Euclidean witnesses**: the complete simplicial coordinate quadrant fan in
  `EuclideanSpace ℝ (Fin 2)` with explicit coordinates and `coneCoordsBound = 1`, and the
  non-simplicial 3D square-pyramid cone in `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

- `Convex.PolyhedralFan.HasRayGenerators`, `Convex.PolyhedralFan.activeRays`,
  `HasRayGenerators.linearIndependent_subtype`, `HasRayGenerators.linearIndependent_activeRays`,
  `HasRayGenerators.card_activeRays_le_finrank`, `HasRayGenerators.mem_intrinsicInterior_iff`.
- `Convex.PolyhedralFan.coneCoords`, `coneCoords_nonneg`, `coneCoords_pos_iff`,
  `sum_coneCoords_smul`, `coneCoords_eq_of_mem_cone`, `coneCoords_smul_nonneg`,
  `coneCoords_add_of_mem_cone`, `coneCoords_rayGenerator`, `card_support_coneCoords_le`,
  `exists_linearMap_eqOn_coneCoords`, `continuous_coneCoords`.
- `Convex.PolyhedralFan.coneCoordsBound`, `exists_mem_sphere_coneCoords_eq_coneCoordsBound`,
  `coneCoordsBound_pos`, `coneCoords_le_coneCoordsBound_mul_norm`, `norm_toLp_coneCoords_le`,
  `IsConeLinearSupport`, `innerSupportFun_eq_sum_coneCoords`,
  `dist_le_sqrt_finrank_mul_coneCoordsBound_mul_norm`.
- `Convex.PolyhedralFan.quadrantFanFinTwo`, `hasRayGenerators_quadrantFanFinTwo`,
  `coneCoords_quadrantFanFinTwo`, `coneCoordsBound_quadrantFanFinTwo`,
  `Convex.squarePyramidConeFinThree`, `Convex.not_isSimplicial_squarePyramidConeFinThree`.
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex.PolyhedralFan

/-! ### 1. Indexed ray generators and simplicial cone structure -/

section RayGeneratorsModule

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]

/-- A family `v : ι → E` is a **ray-generating family** for a polyhedral fan `Δ` if every `v i` is
nonzero, distinct indices generate distinct rays `ℝ ∙₊ v i`, every cone `σ ∈ Δ.cones` equals the
conic hull of `{v i | v i ∈ σ}`, and every ray `ℝ ∙₊ v i` belongs to `Δ.cones`. -/
def HasRayGenerators (Δ : PolyhedralFan E) (v : ι → E) : Prop :=
  (∀ i, v i ≠ 0) ∧ Function.Injective (fun i ↦ PointedCone.hull ℝ ({v i} : Set E)) ∧
    (∀ σ ∈ Δ.cones, σ = PointedCone.hull ℝ (v '' {i | v i ∈ σ})) ∧
    (∀ i, PointedCone.hull ℝ ({v i} : Set E) ∈ Δ.cones)

/-- Definitional unfolding of `PolyhedralFan.HasRayGenerators`. -/
theorem hasRayGenerators_def (Δ : PolyhedralFan E) (v : ι → E) :
    Δ.HasRayGenerators v =
      ((∀ i, v i ≠ 0) ∧ Function.Injective (fun i ↦ PointedCone.hull ℝ ({v i} : Set E)) ∧
        (∀ σ ∈ Δ.cones, σ = PointedCone.hull ℝ (v '' {i | v i ∈ σ})) ∧
        (∀ i, PointedCone.hull ℝ ({v i} : Set E) ∈ Δ.cones)) := rfl

/-- Characterization of `PolyhedralFan.HasRayGenerators`. -/
@[grind =]
theorem hasRayGenerators_iff {Δ : PolyhedralFan E} {v : ι → E} :
    Δ.HasRayGenerators v ↔
      (∀ i, v i ≠ 0) ∧ Function.Injective (fun i ↦ PointedCone.hull ℝ ({v i} : Set E)) ∧
        (∀ σ ∈ Δ.cones, σ = PointedCone.hull ℝ (v '' {i | v i ∈ σ})) ∧
        (∀ i, PointedCone.hull ℝ ({v i} : Set E) ∈ Δ.cones) := Iff.rfl

/-- Every ray generator `v i` is nonzero. -/
theorem HasRayGenerators.ne_zero {Δ : PolyhedralFan E} {v : ι → E}
    (hv : Δ.HasRayGenerators v) (i : ι) : v i ≠ 0 := hv.1 i

/-- Distinct indices span distinct rays. -/
theorem HasRayGenerators.injective_hull {Δ : PolyhedralFan E} {v : ι → E}
    (hv : Δ.HasRayGenerators v) :
    Function.Injective (fun i ↦ PointedCone.hull ℝ ({v i} : Set E)) := hv.2.1

/-- A ray-generating map `v` is injective. -/
theorem HasRayGenerators.injective {Δ : PolyhedralFan E} {v : ι → E}
    (hv : Δ.HasRayGenerators v) : Function.Injective v := fun _ _ h ↦
  hv.injective_hull (by simp [h])

/-- Every cone `σ ∈ Δ.cones` is generated by `{v i | v i ∈ σ}`. -/
theorem HasRayGenerators.cone_eq_hull {Δ : PolyhedralFan E} {v : ι → E}
    (hv : Δ.HasRayGenerators v) {σ : PointedCone ℝ E} (hσ : σ ∈ Δ.cones) :
    σ = PointedCone.hull ℝ (v '' {i | v i ∈ σ}) := hv.2.2.1 σ hσ

/-- Every ray `PointedCone.hull ℝ {v i}` belongs to `Δ.cones`. -/
theorem HasRayGenerators.ray_mem_cones {Δ : PolyhedralFan E} {v : ι → E}
    (hv : Δ.HasRayGenerators v) (i : ι) :
    PointedCone.hull ℝ ({v i} : Set E) ∈ Δ.cones := hv.2.2.2 i

/-- The finite set of ray indices `I_σ = {i | v i ∈ σ}` active in a cone `σ`. -/
noncomputable def activeRays [Fintype ι] (v : ι → E) (σ : PointedCone ℝ E) : Finset ι := by
  classical exact Finset.univ.filter fun i ↦ v i ∈ σ

/-- Membership in `activeRays v σ`. -/
@[simp, grind =]
theorem mem_activeRays_iff [Fintype ι] {v : ι → E} {σ : PointedCone ℝ E} {i : ι} :
    i ∈ activeRays v σ ↔ v i ∈ σ := by
  classical simp [activeRays]

private lemma hull_singleton_smul_pos {x : E} {r : ℝ} (hr : 0 < r) :
    PointedCone.hull ℝ ({r • x} : Set E) = PointedCone.hull ℝ ({x} : Set E) := by
  refine le_antisymm
    (Submodule.span_le.mpr (singleton_subset_iff.mpr
      (PointedCone.smul_mem _ hr.le (PointedCone.subset_hull (mem_singleton _)))))
    (Submodule.span_le.mpr (singleton_subset_iff.mpr ?_))
  simpa [inv_smul_smul₀ hr.ne'] using PointedCone.smul_mem
    (PointedCone.hull ℝ ({r • x} : Set E)) (inv_pos.mpr hr).le
    (PointedCone.subset_hull (mem_singleton _))

/-- Linear independence of the active ray generators `{v i | v i ∈ σ}` of any cone `σ` in a
simplicial polyhedral fan. -/
theorem HasRayGenerators.linearIndependent_subtype {Δ : PolyhedralFan E} {v : ι → E}
    (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) {σ : PointedCone ℝ E}
    (hσ : σ ∈ Δ.cones) : LinearIndependent ℝ (fun i : {i : ι // v i ∈ σ} ↦ v i.val) := by
  classical
  obtain ⟨s, hs_fin, hs_li, hs_hull⟩ := hSimp hσ
  let _ : Fintype s := hs_fin.fintype
  have hw_li : LinearIndependent ℝ (fun a : s ↦ a.val) := linearIndependent_subtype_iff.mpr hs_li
  have hσ_eq : σ = PointedCone.hull ℝ (Set.range fun a : s ↦ a.val) := by
    rw [Subtype.range_coe]; exact hs_hull.symm
  have hex (i : {i : ι // v i ∈ σ}) : ∃ a : s, ∃ r : ℝ, 0 < r ∧ v i.val = r • a.val := by
    let ρ : PointedCone ℝ E := PointedCone.hull ℝ ({v i.val} : Set E)
    let F : σ.Face := ⟨ρ, Δ.isFaceOf_of_le hσ (hv.ray_mem_cones i.val)
      (Submodule.span_le.mpr (singleton_subset_iff.mpr i.property))⟩
    obtain ⟨a, ha_eq⟩ := Set.ncard_eq_one.mp (by
      rw [← Nat.card_coe_set_eq]
      exact (TauCeti.finrank_span_face_eq_card_faceOrderIsoSet
        (fun a : s ↦ a.val) hw_li hσ_eq F).symm.trans
        (PointedCone.finrank_span_coe_hull_singleton (hv.ne_zero i.val)))
    have hρ_hull : ρ = PointedCone.hull ℝ ({a.val} : Set E) := by
      have h1 := F.eq_hull_image hσ_eq
      rwa [← PointedCone.faceOrderIsoSet_apply hw_li hσ_eq F, ha_eq, Set.image_singleton] at h1
    have hvi_mem : v i.val ∈ PointedCone.hull ℝ ({a.val} : Set E) :=
      hρ_hull ▸ PointedCone.subset_hull (mem_singleton _)
    obtain ⟨r, hr0, hra⟩ := PointedCone.mem_hull_singleton.mp hvi_mem
    exact ⟨a, r, lt_of_le_of_ne hr0 fun h ↦
      hv.ne_zero i.val (by rw [← h, zero_smul] at hra; exact hra.symm), hra.symm⟩
  choose g r hr_pos hvr using hex
  have hg_inj : Function.Injective g := fun i j hij ↦ Subtype.ext <| hv.injective_hull <| by
    dsimp only
    rw [hvr i, hvr j, hull_singleton_smul_pos (hr_pos i), hull_singleton_smul_pos (hr_pos j), hij]
  rw [show (fun i : {i : ι // v i ∈ σ} ↦ v i.val) =
      fun i ↦ (Units.mk0 (r i) (hr_pos i).ne' : ℝˣ) • (g i).val from
    funext fun i ↦ by simp [hvr i, Units.smul_def]]
  exact (hw_li.comp g hg_inj).units_smul fun i ↦ Units.mk0 (r i) (hr_pos i).ne'

/-- Linear independence of the active ray generators indexed by the `Finset` subtype
`activeRays v σ`. -/
theorem HasRayGenerators.linearIndependent_activeRays [Fintype ι] {Δ : PolyhedralFan E}
    {v : ι → E} (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) {σ : PointedCone ℝ E}
    (hσ : σ ∈ Δ.cones) : LinearIndependent ℝ (fun i : activeRays v σ ↦ v i.val) :=
  (hv.linearIndependent_subtype hSimp hσ).comp
    (fun i : activeRays v σ ↦ ⟨i.val, mem_activeRays_iff.mp i.property⟩)
    fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h : _)

/-- Active-ray cardinality bound: `(activeRays v σ).card ≤ finrank ℝ E` for every cone `σ` of a
simplicial fan in a finite-dimensional real vector space. -/
theorem HasRayGenerators.card_activeRays_le_finrank [Fintype ι] [Module.Finite ℝ E]
    {Δ : PolyhedralFan E} {v : ι → E} (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v)
    {σ : PointedCone ℝ E} (hσ : σ ∈ Δ.cones) : (activeRays v σ).card ≤ Module.finrank ℝ E := by
  simpa using (hv.linearIndependent_activeRays hSimp hσ).fintype_card_le_finrank

/-- Uniqueness of linear combinations supported on the active rays of a simplicial fan cone `σ`. -/
theorem HasRayGenerators.eq_of_sum_smul_eq [Fintype ι] {Δ : PolyhedralFan E} {v : ι → E}
    (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) {σ : PointedCone ℝ E}
    (hσ : σ ∈ Δ.cones) {c₁ c₂ : ι → ℝ}
    (hc₁ : ∀ i, v i ∉ σ → c₁ i = 0) (hc₂ : ∀ i, v i ∉ σ → c₂ i = 0)
    (hsum : ∑ i, c₁ i • v i = ∑ i, c₂ i • v i) : c₁ = c₂ := by
  have hsub (c : ι → ℝ) (hc : ∀ i, v i ∉ σ → c i = 0) :
      ∑ i : activeRays v σ, c i.val • v i.val = ∑ i, c i • v i := by
    rw [Finset.sum_coe_sort (activeRays v σ) (fun i ↦ c i • v i)]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      rw [hc i (by simpa [mem_activeRays_iff] using hi), zero_smul]
  have hzero := Fintype.linearIndependent_iff.mp (hv.linearIndependent_activeRays hSimp hσ)
    (fun i ↦ c₁ i.val - c₂ i.val) (by
      simp only [sub_smul, Finset.sum_sub_distrib, hsub c₁ hc₁, hsub c₂ hc₂, hsum, sub_self])
  ext i; by_cases hi : v i ∈ σ
  · exact sub_eq_zero.mp (hzero ⟨i, mem_activeRays_iff.mpr hi⟩)
  · rw [hc₁ i hi, hc₂ i hi]

/-- Every point `x ∈ σ` of a cone in a fan with ray generators `v` admits a nonnegative expansion
supported on `{i | v i ∈ σ}`. -/
theorem HasRayGenerators.exists_nonneg_sum_eq [Fintype ι] {Δ : PolyhedralFan E} {v : ι → E}
    (hv : Δ.HasRayGenerators v) {σ : PointedCone ℝ E} (hσ : σ ∈ Δ.cones) {x : E} (hx : x ∈ σ) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, v i ∉ σ → c i = 0) ∧ ∑ i, c i • v i = x := by
  classical
  obtain ⟨f, hf_supp, hf_nn, rfl⟩ :=
    PointedCone.mem_hull_image_iff_linearCombination.mp (hv.cone_eq_hull hσ ▸ hx)
  refine ⟨fun i ↦ f i, hf_nn, fun i hi ↦ by_contra fun hne ↦
    hi ((Finsupp.mem_supported ℝ f).mp hf_supp (Finsupp.mem_support_iff.mpr hne)),
    by simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype]⟩

end RayGeneratorsModule

section RayGeneratorsNormed

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι]

/-- **Open-orthant relative-interior characterization for simplicial fan cones**: for any cone
`σ ∈ Δ.cones` of a simplicial fan with ray generators `v`, `x ∈ intrinsicInterior ℝ (σ : Set E)` if
and only if `x = ∑ i, c i • v i` for nonnegative weights `c` satisfying `0 < c i ↔ v i ∈ σ`. -/
theorem HasRayGenerators.mem_intrinsicInterior_iff {Δ : PolyhedralFan E} {v : ι → E}
    (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) {σ : PointedCone ℝ E}
    (hσ : σ ∈ Δ.cones) {x : E} :
    x ∈ intrinsicInterior ℝ (σ : Set E) ↔
      ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, 0 < c i ↔ v i ∈ σ) ∧ ∑ i, c i • v i = x := by
  classical
  let J := activeRays v σ
  have hli : LinearIndependent ℝ (fun j : J ↦ v j.val) := hv.linearIndependent_activeRays hSimp hσ
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range fun j : J ↦ v j.val)
  have hσW : (σ : Set E) ⊆ W := by
    rw [hv.cone_eq_hull hσ]
    have hrange : v '' {i | v i ∈ σ} = Set.range fun j : J ↦ v j.val := by
      ext y; simp [J]
    rw [hrange]
    exact PointedCone.hull_le_span ℝ _
  have haff : affineSpan ℝ (σ : Set E) = W.toAffineSubspace := by
    refine le_antisymm (affineSpan_le.mpr hσW) fun y hy ↦ ?_
    have h0 : (0 : E) ∈ affineSpan ℝ (σ : Set E) := subset_affineSpan ℝ _ σ.zero_mem
    have hdir : W ≤ (affineSpan ℝ (σ : Set E)).direction := by
      rw [direction_affineSpan]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      simpa using vsub_mem_vectorSpan ℝ (mem_activeRays_iff.mp j.property) σ.zero_mem
    simpa using AffineSubspace.vadd_mem_of_mem_direction (hdir hy) h0
  let b : Module.Basis J ℝ W := Module.Basis.span hli
  have hb_coe (j : J) : (b j : E) = v j.val := Module.Basis.coe_span_apply hli j
  constructor
  · intro hx_int
    obtain ⟨c, hc_nn, hc_out, hsum⟩ := hv.exists_nonneg_sum_eq hσ (intrinsicInterior_subset hx_int)
    refine ⟨c, hc_nn, fun i ↦ ⟨fun hpos ↦ by_contra fun hi ↦ (hc_out i hi ▸ hpos).false,
      fun hi ↦ lt_of_le_of_ne (hc_nn i) fun h0 ↦ ?_⟩, hsum⟩
    have hci0 : c i = 0 := h0.symm
    have hdir_vi : -v i ∈ (affineSpan ℝ (σ : Set E)).direction := by
      rw [haff, Submodule.toAffineSubspace_direction]
      exact W.neg_mem (Submodule.subset_span ⟨⟨i, mem_activeRays_iff.mpr hi⟩, rfl⟩)
    obtain ⟨ε, hε_mem, hε_pos⟩ :=
      (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx_int hdir_vi).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    replace hε_pos : 0 < ε := mem_Ioi.mp hε_pos
    obtain ⟨d, hd_nn, hd_out, hd_sum⟩ := hv.exists_nonneg_sum_eq hσ hε_mem
    let c' : ι → ℝ := Function.update c i (-ε)
    have hc'_out : ∀ k, v k ∉ σ → c' k = 0 := fun k hk ↦ by
      have hki : k ≠ i := fun hEq ↦ hk (hEq ▸ hi)
      simp [c', hki, hc_out k hk]
    have hc'_sum : ∑ k, c' k • v k = x + ε • (-v i) := by
      have hsplit : ∑ k, c' k • v k - ∑ k, c k • v k = (-ε - c i) • v i := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp [c', sub_smul]
        · intro k _ hki; simp [c', hki]
        · simp
      rw [hsum, hci0, sub_zero, neg_smul] at hsplit
      rw [smul_neg, ← hsplit]; abel
    have hc'_eq : d = c' := hv.eq_of_sum_smul_eq hSimp hσ hd_out hc'_out (hd_sum.trans hc'_sum.symm)
    have hdi : 0 ≤ d i := hd_nn i
    rw [hc'_eq] at hdi; simp only [c', Function.update_self] at hdi; linarith
  · rintro ⟨c, hc_nn, hc_pos, rfl⟩
    have hc_out : ∀ i, v i ∉ σ → c i = 0 := fun i hi ↦
      le_antisymm (le_of_not_gt fun hp ↦ hi ((hc_pos i).mp hp)) (hc_nn i)
    let x : E := ∑ i, c i • v i
    have hx_W : x ∈ W := Submodule.sum_mem W fun i _ ↦ by
      by_cases hi : v i ∈ σ
      · exact W.smul_mem (c i) (Submodule.subset_span ⟨⟨i, mem_activeRays_iff.mpr hi⟩, rfl⟩)
      · rw [hc_out i hi, zero_smul]; exact W.zero_mem
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨by rw [haff]; exact hx_W, ?_⟩
    let φ : W →L[ℝ] (J → ℝ) := b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap
    have hφ_x (j : J) : φ ⟨x, hx_W⟩ j = c j.val := by
      have hx_sub : (⟨x, hx_W⟩ : W) = ∑ j : J, c j.val • b j := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        simp only [Submodule.coe_smul, hb_coe]
        rw [Finset.sum_coe_sort J (fun i ↦ c i • v i)]
        refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
        rw [hc_out i (by simpa [J, mem_activeRays_iff] using hi), zero_smul]
      rw [hx_sub, map_sum]; simp [φ, Module.Basis.equivFun_apply, Finsupp.single_apply]
    let U_W : Set W := ⋂ j : J, {w : W | 0 < φ w j}
    have hU_open : IsOpen U_W := isOpen_iInter_of_finite fun j ↦
      isOpen_lt continuous_const ((ContinuousLinearMap.proj j).comp φ).continuous
    have hx_U : (⟨x, hx_W⟩ : W) ∈ U_W := mem_iInter.mpr fun j ↦ by
      rw [mem_ofPred_eq, hφ_x j]; exact (hc_pos j.val).mpr (mem_activeRays_iff.mp j.property)
    obtain ⟨V, hV_nhds, hVW⟩ := (mem_nhds_subtype _ _ _).mp (hU_open.mem_nhds hx_U)
    refine Filter.mem_of_superset hV_nhds fun y hyV hyA ↦ ?_
    have hyW : y ∈ W := by rwa [haff] at hyA
    have hy_coe : y = ∑ j : J, (φ ⟨y, hyW⟩ j) • v j.val := by
      have := congrArg Subtype.val (b.sum_equivFun ⟨y, hyW⟩).symm
      simpa [Submodule.coe_sum, hb_coe, φ] using this
    rw [hy_coe]
    exact σ.sum_mem fun j _ ↦ PointedCone.smul_mem σ
      (mem_iInter.mp (hVW hyV) j).le (mem_activeRays_iff.mp j.property)

/-! ### 2. Conical barycentric coordinates `[u]^Δ` -/

section ConeCoords

/-- Existence of conical barycentric coordinates for a complete simplicial polyhedral fan with ray
generators `v`. -/
theorem exists_coneCoords {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) (u : E) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, 0 < c i ↔ v i ∈ Δ.carrier u) ∧ ∑ i, c i • v i = u :=
  have hu_supp : u ∈ Δ.support := hComp ▸ mem_univ u
  (hv.mem_intrinsicInterior_iff hSimp (Δ.carrier_mem_cones_of_mem_support hu_supp)).mp
    (Δ.mem_intrinsicInterior_carrier hu_supp)

/-- **Conical barycentric coordinates** `Δ.coneCoords v u : ι → ℝ` (`[u]^Δ`): for a complete
simplicial polyhedral fan `Δ` with ray generators `v`, the unique nonnegative combination of
`{v i | v i ∈ Δ.carrier u}` summing to `u` (and `0` if `(Δ, v)` does not satisfy the hypotheses).
-/
noncomputable def coneCoords (Δ : PolyhedralFan E) (v : ι → E) (u : E) : ι → ℝ := by
  classical
  exact if h : Δ.IsComplete ∧ Δ.IsSimplicial ∧ Δ.HasRayGenerators v then
    (exists_coneCoords h.1 h.2.1 h.2.2 u).choose
  else 0

private lemma coneCoords_spec {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) (u : E) :
    (∀ i, 0 ≤ Δ.coneCoords v u i) ∧ (∀ i, 0 < Δ.coneCoords v u i ↔ v i ∈ Δ.carrier u) ∧
      ∑ i, Δ.coneCoords v u i • v i = u := by
  classical
  have h : Δ.IsComplete ∧ Δ.IsSimplicial ∧ Δ.HasRayGenerators v := ⟨hComp, hSimp, hv⟩
  have heq : Δ.coneCoords v u = (exists_coneCoords h.1 h.2.1 h.2.2 u).choose := by
    change (if h' : Δ.IsComplete ∧ Δ.IsSimplicial ∧ Δ.HasRayGenerators v then
      (exists_coneCoords h'.1 h'.2.1 h'.2.2 u).choose else 0) = _
    rw [dite_eq_left_of_eq_true (eq_true h)]
  rw [heq]; exact (exists_coneCoords h.1 h.2.1 h.2.2 u).choose_spec

/-- Every conical barycentric coordinate is nonnegative. -/
theorem coneCoords_nonneg {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) (u : E) (i : ι) :
    0 ≤ Δ.coneCoords v u i := (coneCoords_spec hComp hSimp hv u).1 i

/-- Strict positivity of the `i`-th conical coordinate characterizes membership of `v i` in the
carrier cone `Δ.carrier u`. -/
@[simp, grind =]
theorem coneCoords_pos_iff {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) (u : E) (i : ι) :
    0 < Δ.coneCoords v u i ↔ v i ∈ Δ.carrier u := (coneCoords_spec hComp hSimp hv u).2.1 i

/-- Outside the carrier cone `Δ.carrier u`, `coneCoords` vanishes. -/
theorem coneCoords_eq_zero_of_notMem {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) {u : E} {i : ι}
    (hi : v i ∉ Δ.carrier u) : Δ.coneCoords v u i = 0 :=
  le_antisymm (le_of_not_gt fun hp ↦ hi ((coneCoords_pos_iff hComp hSimp hv u i).mp hp))
    (coneCoords_nonneg hComp hSimp hv u i)

/-- The conical barycentric coordinates reconstruct every vector `u : E`. -/
@[simp]
theorem sum_coneCoords_smul {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) (u : E) :
    ∑ i, Δ.coneCoords v u i • v i = u := (coneCoords_spec hComp hSimp hv u).2.2

/-- **Conewise uniqueness of conical barycentric coordinates**: if `σ ∈ Δ.cones`, `c ≥ 0` vanishes
outside `{i | v i ∈ σ}`, and `∑ i, c i • v i = u`, then `Δ.coneCoords v u = c`. -/
theorem coneCoords_eq_of_mem_cone {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v)
    {σ : PointedCone ℝ E} (hσ : σ ∈ Δ.cones) {c : ι → ℝ} {u : E}
    (hc_nn : ∀ i, 0 ≤ c i) (hc_out : ∀ i, v i ∉ σ → c i = 0)
    (hsum : ∑ i, c i • v i = u) : Δ.coneCoords v u = c := by
  have huσ : u ∈ σ := hsum ▸ σ.sum_mem fun i _ ↦ by
    by_cases hi : v i ∈ σ
    · exact PointedCone.smul_mem σ (hc_nn i) hi
    · rw [hc_out i hi, zero_smul]; exact σ.zero_mem
  have hle : Δ.carrier u ≤ σ := (Δ.carrier_le_iff (hComp ▸ mem_univ u) hσ).mpr huσ
  exact hv.eq_of_sum_smul_eq hSimp hσ
    (fun i hi ↦ coneCoords_eq_zero_of_notMem hComp hSimp hv fun hmem ↦ hi (hle hmem)) hc_out
    ((sum_coneCoords_smul hComp hSimp hv u).trans hsum.symm)

/-- The conical coordinates of `0` vanish identically. -/
@[simp, grind =]
theorem coneCoords_zero {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) :
    Δ.coneCoords v 0 = 0 :=
  coneCoords_eq_of_mem_cone hComp hSimp hv hComp.bot_mem (fun _ ↦ le_rfl) (fun _ _ ↦ rfl) (by simp)

/-- Nonnegative homogeneity of conical barycentric coordinates: `[r • u]^Δ = r • [u]^Δ` for `r ≥ 0`.
-/
theorem coneCoords_smul_nonneg {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v)
    {r : ℝ} (hr : 0 ≤ r) (u : E) : Δ.coneCoords v (r • u) = r • Δ.coneCoords v u := by
  refine coneCoords_eq_of_mem_cone hComp hSimp hv
    (Δ.carrier_mem_cones_of_mem_support (hComp ▸ mem_univ u))
    (fun i ↦ mul_nonneg hr (coneCoords_nonneg hComp hSimp hv u i))
    (fun i hi ↦ by simp [coneCoords_eq_zero_of_notMem hComp hSimp hv hi]) ?_
  calc ∑ i, (r • Δ.coneCoords v u) i • v i
      = ∑ i, r • (Δ.coneCoords v u i • v i) :=
        Finset.sum_congr rfl fun i _ ↦ by simp [smul_smul]
    _ = r • ∑ i, Δ.coneCoords v u i • v i := (Finset.smul_sum).symm
    _ = r • u := by rw [sum_coneCoords_smul hComp hSimp hv u]

/-- Conewise additivity of conical barycentric coordinates: if `u, w ∈ σ` for a common cone
`σ ∈ Δ.cones`, then `[u + w]^Δ = [u]^Δ + [w]^Δ`. -/
theorem coneCoords_add_of_mem_cone {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v)
    {σ : PointedCone ℝ E} (hσ : σ ∈ Δ.cones) {u w : E} (hu : u ∈ σ) (hw : w ∈ σ) :
    Δ.coneCoords v (u + w) = Δ.coneCoords v u + Δ.coneCoords v w := by
  have hu_le : Δ.carrier u ≤ σ := (Δ.carrier_le_iff (hComp ▸ mem_univ u) hσ).mpr hu
  have hw_le : Δ.carrier w ≤ σ := (Δ.carrier_le_iff (hComp ▸ mem_univ w) hσ).mpr hw
  refine coneCoords_eq_of_mem_cone hComp hSimp hv hσ
    (fun i ↦ add_nonneg (coneCoords_nonneg hComp hSimp hv u i)
      (coneCoords_nonneg hComp hSimp hv w i))
    (fun i hi ↦ by
      simp [coneCoords_eq_zero_of_notMem hComp hSimp hv (fun h ↦ hi (hu_le h)),
        coneCoords_eq_zero_of_notMem hComp hSimp hv (fun h ↦ hi (hw_le h))]) ?_
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, sum_coneCoords_smul hComp hSimp hv]

/-- Conical coordinates of the `i`-th ray generator equal `Pi.single i 1`. -/
@[simp]
theorem coneCoords_rayGenerator [DecidableEq ι] {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) (i : ι) :
    Δ.coneCoords v (v i) = Pi.single i 1 := by
  refine coneCoords_eq_of_mem_cone hComp hSimp hv (hv.ray_mem_cones i)
    (fun j ↦ (eq_or_ne j i).elim (fun h ↦ by subst h; simp) (fun h ↦ by simp [h]))
    (fun j hj ↦ by
      simp [show j ≠ i from fun h ↦ hj (h ▸ PointedCone.subset_hull (mem_singleton _))])
    ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · simp

/-- Sparsity of conical barycentric coordinates: at most `finrank ℝ E` coordinates of `coneCoords`
are nonzero. -/
theorem card_support_coneCoords_le {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) (u : E) :
    (Function.support (Δ.coneCoords v u)).ncard ≤ Module.finrank ℝ E := by
  have hsupp_eq : Function.support (Δ.coneCoords v u) = (activeRays v (Δ.carrier u) : Set ι) := by
    ext i; simp only [Function.mem_support, Finset.mem_coe, mem_activeRays_iff,
      ← coneCoords_pos_iff hComp hSimp hv u i]
    exact ⟨fun hne ↦ lt_of_le_of_ne (coneCoords_nonneg hComp hSimp hv u i) hne.symm, ne_of_gt⟩
  rw [hsupp_eq, Set.ncard_coe_finset]
  exact hv.card_activeRays_le_finrank hSimp
    (Δ.carrier_mem_cones_of_mem_support (hComp ▸ mem_univ u))

/-- **Conewise linear extension**: on each cone `σ ∈ Δ.cones`, `Δ.coneCoords v` agrees with a global
linear map `L : E →ₗ[ℝ] (ι → ℝ)`. -/
theorem exists_linearMap_eqOn_coneCoords {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v)
    {σ : PointedCone ℝ E} (hσ : σ ∈ Δ.cones) :
    ∃ L : E →ₗ[ℝ] (ι → ℝ), Set.EqOn (Δ.coneCoords v) L (σ : Set E) := by
  classical
  let J := activeRays v σ
  have hli : LinearIndependent ℝ (fun j : J ↦ v j.val) := hv.linearIndependent_activeRays hSimp hσ
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range fun j : J ↦ v j.val)
  obtain ⟨π, hπ⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let b : Module.Basis J ℝ W := Module.Basis.span hli
  let extMap : (J → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun f i ↦ if hi : i ∈ J then f ⟨i, hi⟩ else 0
      map_add' := fun f g ↦ by ext i; by_cases hi : i ∈ J <;> simp [hi]
      map_smul' := fun r f ↦ by ext i; by_cases hi : i ∈ J <;> simp [hi] }
  let L : E →ₗ[ℝ] (ι → ℝ) := extMap.comp (b.equivFun.toLinearMap.comp π)
  have hLv (j : J) : L (v j.val) = Pi.single j.val 1 := by
    have hπv : π (v j.val) = b j := by
      have hvW : (⟨v j.val, Submodule.subset_span ⟨j, rfl⟩⟩ : W) = b j :=
        Subtype.ext (Module.Basis.coe_span_apply hli j).symm
      rw [← hvW]; exact LinearMap.congr_fun hπ ⟨v j.val, Submodule.subset_span ⟨j, rfl⟩⟩
    ext i
    simp only [L, extMap, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
      LinearEquiv.coe_toLinearMap, hπv, Module.Basis.equivFun_self]
    by_cases hi : i ∈ J
    · rw [dite_eq_left_of_eq_true (eq_true hi)]
      exact (eq_or_ne i j.val).elim (fun h ↦ by subst h; simp) fun h ↦ by
        have hne' : (⟨i, hi⟩ : J) ≠ j := fun hEq ↦ h (congrArg Subtype.val hEq)
        simp [h, hne'.symm]
    · simp [hi, (show i ≠ j.val from fun h ↦ hi (h ▸ j.property)).symm]
  refine ⟨L, fun u hu ↦ ?_⟩
  obtain ⟨c, hc_nn, hc_out, hsum⟩ := hv.exists_nonneg_sum_eq hσ hu
  rw [coneCoords_eq_of_mem_cone hComp hSimp hv hσ hc_nn hc_out hsum, ← hsum, map_sum]
  ext i; rw [Finset.sum_apply]
  have hterm (k : ι) : (L (c k • v k)) i = if k = i then c i else 0 := by
    by_cases hk : k ∈ J
    · rw [map_smul, Pi.smul_apply, smul_eq_mul, hLv ⟨k, hk⟩]
      exact (eq_or_ne k i).elim (fun h ↦ by subst h; simp) (fun h ↦ by simp [h])
    · have hk' : v k ∉ σ := fun h ↦ hk (mem_activeRays_iff.mpr h)
      rw [hc_out k hk', zero_smul, map_zero, Pi.zero_apply]
      exact (eq_or_ne k i).elim (fun h ↦ by subst h; simp [hc_out k hk']) (fun h ↦ by simp [h])
  simp [hterm]

/-- **Global continuity of conical barycentric coordinates**: `Δ.coneCoords v : E → (ι → ℝ)` is
continuous on `E`. -/
theorem continuous_coneCoords {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) :
    Continuous (Δ.coneCoords v) := by
  rw [continuous_iff_isClosed]; intro U hU
  choose L hL using fun σ : Δ.cones ↦ exists_linearMap_eqOn_coneCoords hComp hSimp hv σ.property
  have hpre : Δ.coneCoords v ⁻¹' U = ⋃ σ : Δ.cones, (σ.val : Set E) ∩ L σ ⁻¹' U := by
    ext x; simp only [mem_preimage, mem_iUnion, mem_inter_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨σ, hxσ, hxL⟩ ↦ by rwa [hL σ hxσ]⟩
    obtain ⟨σ, hσ, hxσ⟩ := Δ.isComplete_iff.mp hComp x
    exact ⟨⟨σ, hσ⟩, hxσ, by rwa [← hL ⟨σ, hσ⟩ hxσ]⟩
  rw [hpre]
  exact isClosed_iUnion_of_finite fun σ ↦
    (PointedCone.FG.isClosed (Δ.isFG σ.property)).inter (hU.preimage
        (L σ).continuous_of_finiteDimensional)

end ConeCoords

/-! ### 3. Maximal coordinate constant `c^Δ` and ℓ² bounds -/

section ConeCoordsBound

/-- **Maximal coordinate constant** `c^Δ` (`Δ.coneCoordsBound v`): the supremum of
`Δ.coneCoords v u i` over all unit vectors `u ∈ Metric.sphere 0 1` and ray indices `i : ι`. -/
noncomputable def coneCoordsBound (Δ : PolyhedralFan E) (v : ι → E) : ℝ :=
  sSup ((fun p : Metric.sphere (0 : E) 1 × ι ↦ Δ.coneCoords v p.1.val p.2) '' Set.univ)

/-- Definitional unfolding of `PolyhedralFan.coneCoordsBound`. -/
theorem coneCoordsBound_def (Δ : PolyhedralFan E) (v : ι → E) :
    Δ.coneCoordsBound v =
      sSup ((fun p : Metric.sphere (0 : E) 1 × ι ↦ Δ.coneCoords v p.1.val p.2) '' Set.univ) := rfl

private lemma isCompact_sphere_prod_image {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) :
    IsCompact ((fun p : Metric.sphere (0 : E) 1 × ι ↦ Δ.coneCoords v p.1.val p.2) '' Set.univ) := by
  let _ : TopologicalSpace ι := ⊥; let _ : DiscreteTopology ι := ⟨rfl⟩
  let _ : CompactSpace (Metric.sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have hcont : Continuous fun p : Metric.sphere (0 : E) 1 × ι ↦ Δ.coneCoords v p.1.val p.2 :=
    continuous_prod_of_discrete_right.mpr fun i ↦
      (continuous_apply i).comp ((continuous_coneCoords hComp hSimp hv).comp continuous_subtypeVal)
  exact isCompact_univ.image hcont

/-- For every unit vector `u` (`‖u‖ = 1`) and index `i`, `Δ.coneCoords v u i ≤ Δ.coneCoordsBound v`.
-/
theorem coneCoords_le_coneCoordsBound {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v)
    {u : E} (hu : ‖u‖ = 1) (i : ι) : Δ.coneCoords v u i ≤ Δ.coneCoordsBound v :=
  le_csSup (isCompact_sphere_prod_image hComp hSimp hv).bddAbove
    ⟨(⟨u, by simp [hu]⟩, i), mem_univ _, rfl⟩

/-- Homogeneous coordinate bound: for every `u : E` and `i : ι`,
`Δ.coneCoords v u i ≤ Δ.coneCoordsBound v * ‖u‖`. -/
theorem coneCoords_le_coneCoordsBound_mul_norm {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v)
    (u : E) (i : ι) : Δ.coneCoords v u i ≤ Δ.coneCoordsBound v * ‖u‖ := by
  rcases eq_or_ne u 0 with rfl | hu_ne
  · simp [coneCoords_zero hComp hSimp hv]
  · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    let u₁ : E := ‖u‖⁻¹ • u
    have hu₁_norm : ‖u₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hnorm_pos).le, inv_mul_cancel₀ hnorm_pos.ne']
    calc Δ.coneCoords v u i
        = Δ.coneCoords v (‖u‖ • u₁) i := by simp [u₁, smul_inv_smul₀ hnorm_pos.ne']
      _ = Δ.coneCoords v u₁ i * ‖u‖ := by
          rw [coneCoords_smul_nonneg hComp hSimp hv hnorm_pos.le, Pi.smul_apply, smul_eq_mul,
            mul_comm]
      _ ≤ Δ.coneCoordsBound v * ‖u‖ := mul_le_mul_of_nonneg_right
          (coneCoords_le_coneCoordsBound hComp hSimp hv hu₁_norm i) hnorm_pos.le

/-- Attainment of `coneCoordsBound`: when `E` is nontrivial and `ι` is nonempty, there exist `u`
with `‖u‖ = 1` and `i : ι` achieving `Δ.coneCoords v u i = Δ.coneCoordsBound v`. -/
theorem exists_mem_sphere_coneCoords_eq_coneCoordsBound [Nontrivial E] [Nonempty ι]
    {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) :
    ∃ u : E, ‖u‖ = 1 ∧ ∃ i : ι, Δ.coneCoords v u i = Δ.coneCoordsBound v := by
  have himg_cpt := isCompact_sphere_prod_image hComp hSimp hv
  obtain ⟨u₀, hu₀⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).mpr zero_le_one
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have himg_ne : ((fun p : Metric.sphere (0 : E) 1 × ι ↦
      Δ.coneCoords v p.1.val p.2) '' Set.univ).Nonempty := ⟨_, ⟨(⟨u₀, hu₀⟩, i₀), mem_univ _, rfl⟩⟩
  obtain ⟨y, ⟨⟨⟨u, hu⟩, i⟩, -, rfl⟩, hmax⟩ := himg_cpt.exists_isMaxOn himg_ne continuousOn_id
  exact ⟨u, by simpa using hu, i, le_antisymm
    (le_csSup himg_cpt.bddAbove ⟨(⟨u, hu⟩, i), mem_univ _, rfl⟩)
    (csSup_le himg_ne fun _ hz ↦ hmax hz)⟩

/-- Strict positivity of the maximal coordinate constant `c^Δ > 0` whenever `ι` is nonempty. -/
theorem coneCoordsBound_pos [Nonempty ι] {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) :
    0 < Δ.coneCoordsBound v := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hnorm_pos : 0 < ‖v i₀‖ := norm_pos_iff.mpr (hv.ne_zero i₀)
  let u₀ : E := ‖v i₀‖⁻¹ • v i₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hnorm_pos).le, inv_mul_cancel₀ hnorm_pos.ne']
  have hval : Δ.coneCoords v u₀ i₀ = ‖v i₀‖⁻¹ := by
    rw [coneCoords_smul_nonneg hComp hSimp hv (inv_pos.mpr hnorm_pos).le, Pi.smul_apply,
      coneCoords_rayGenerator hComp hSimp hv i₀, Pi.single_eq_same, smul_eq_mul, mul_one]
  exact (inv_pos.mpr hnorm_pos).trans_le
    (hval ▸ coneCoords_le_coneCoordsBound hComp hSimp hv hu₀_norm i₀)

/-- Euclidean $\ell^2$ norm bound for conical barycentric coordinates:
`‖WithLp.toLp 2 (Δ.coneCoords v u)‖ ≤ √(finrank ℝ E) * Δ.coneCoordsBound v * ‖u‖`. -/
theorem norm_toLp_coneCoords_le [Nonempty ι] {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) (u : E) :
    ‖WithLp.toLp 2 (Δ.coneCoords v u)‖ ≤
      Real.sqrt (Module.finrank ℝ E) * Δ.coneCoordsBound v * ‖u‖ := by
  classical
  let c := Δ.coneCoords v u
  let S : Finset ι := Finset.univ.filter fun i ↦ c i ≠ 0
  have hS_card : S.card ≤ Module.finrank ℝ E := by
    rw [← Set.ncard_coe_finset, show (S : Set ι) = Function.support c by ext; simp [S]]
    exact card_support_coneCoords_le hComp hSimp hv u
  have hc_bound : 0 ≤ Δ.coneCoordsBound v * ‖u‖ :=
    mul_nonneg (coneCoordsBound_pos hComp hSimp hv).le (norm_nonneg u)
  rw [PiLp.norm_eq_of_L2]
  have hsum_eq : (∑ i : ι, ‖(WithLp.toLp 2 c) i‖ ^ 2) = ∑ i ∈ S, (c i) ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_congr rfl fun i _ ↦ by
        change ‖c i‖ ^ 2 = c i ^ 2; rw [Real.norm_eq_abs, sq_abs]
    · intro i _ hi; simp [show c i = 0 by simpa [S] using hi]
  rw [hsum_eq, Real.sqrt_le_iff]
  refine ⟨mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (coneCoordsBound_pos hComp hSimp hv).le)
    (norm_nonneg u), ?_⟩
  calc ∑ i ∈ S, (c i) ^ 2
      ≤ ∑ _i ∈ S, (Δ.coneCoordsBound v * ‖u‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ sq_le_sq'
          (by linarith [coneCoords_nonneg hComp hSimp hv u i, hc_bound])
          (coneCoords_le_coneCoordsBound_mul_norm hComp hSimp hv u i)
    _ = (S.card : ℝ) * (Δ.coneCoordsBound v * ‖u‖) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Module.finrank ℝ E : ℝ) * (Δ.coneCoordsBound v * ‖u‖) ^ 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS_card) (sq_nonneg _)
    _ = (Real.sqrt (Module.finrank ℝ E) * Δ.coneCoordsBound v * ‖u‖) ^ 2 := by
        rw [mul_assoc (Real.sqrt _), mul_pow (Real.sqrt _), Real.sq_sqrt (Nat.cast_nonneg _)]

end ConeCoordsBound
end RayGeneratorsNormed

/-! ### 4. Support-function reconstruction and Hausdorff distance bound -/

section HausdorffBound
section ConeLinearBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A convex body `P : ConvexBody E` has **cone-linear support function** on a polyhedral fan `Δ` if
`P.innerSupportFun` is additive on every cone `σ ∈ Δ.cones` (positive homogeneity holds
automatically for every convex body). -/
def IsConeLinearSupport (Δ : PolyhedralFan E) (P : ConvexBody E) : Prop :=
  ∀ ⦃σ⦄, σ ∈ Δ.cones → ∀ ⦃x y⦄, x ∈ σ → y ∈ σ →
    P.innerSupportFun (x + y) = P.innerSupportFun x + P.innerSupportFun y

/-- Definitional unfolding of `PolyhedralFan.IsConeLinearSupport`. -/
theorem isConeLinearSupport_def (Δ : PolyhedralFan E) (P : ConvexBody E) :
    Δ.IsConeLinearSupport P =
      ∀ ⦃σ⦄, σ ∈ Δ.cones → ∀ ⦃x y⦄, x ∈ σ → y ∈ σ →
        P.innerSupportFun (x + y) = P.innerSupportFun x + P.innerSupportFun y := rfl

/-- Characterization of `PolyhedralFan.IsConeLinearSupport`. -/
@[simp, grind =]
theorem isConeLinearSupport_iff {Δ : PolyhedralFan E} {P : ConvexBody E} :
    Δ.IsConeLinearSupport P ↔
      ∀ σ ∈ Δ.cones, ∀ x ∈ σ, ∀ y ∈ σ,
        P.innerSupportFun (x + y) = P.innerSupportFun x + P.innerSupportFun y :=
  ⟨fun h _ hσ _ hx _ hy ↦ h hσ hx hy, fun h _ hσ _ _ hx hy ↦ h _ hσ _ hx _ hy⟩

/-- If every cone of `Δ` is contained in a cone of `Δ'` and `P` has cone-linear support function on
`Δ'`, then `P` has cone-linear support function on `Δ`. -/
theorem IsConeLinearSupport.of_forall_exists_le {Δ Δ' : PolyhedralFan E} {P : ConvexBody E}
    (hP : Δ'.IsConeLinearSupport P) (hle : ∀ σ ∈ Δ.cones, ∃ τ ∈ Δ'.cones, σ ≤ τ) :
    Δ.IsConeLinearSupport P := fun σ hσ _ _ hx hy ↦ by
  obtain ⟨τ, hτ, hστ⟩ := hle σ hσ; exact hP hτ (hστ hx) (hστ hy)

private lemma innerSupportFun_sum_of_mem_cone {α : Type*} {Δ : PolyhedralFan E} {P : ConvexBody E}
    (hLin : Δ.IsConeLinearSupport P) {σ : PointedCone ℝ E} (hσ : σ ∈ Δ.cones)
    (s : Finset α) (f : α → E) (hf : ∀ a ∈ s, f a ∈ σ) :
    P.innerSupportFun (∑ a ∈ s, f a) = ∑ a ∈ s, P.innerSupportFun (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hLin hσ (hf a (Finset.mem_insert_self a s))
        (σ.sum_mem fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

end ConeLinearBasic
section ConeLinearFinDim

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every full-dimensional convex polytope body has cone-linear support function on its own normal
fan. -/
theorem isConeLinearSupport_normalFan (P : ConvexBody E) (hP : Convex.IsPolytope (P : Set E))
    (hInt : (interior (P : Set E)).Nonempty) :
    (hP.normalFan hInt).IsConeLinearSupport P := by
  rintro _ ⟨F, _, hFne, rfl⟩ _ _ hx hy; exact P.innerSupportFun_add_of_mem_normalCone hFne hx hy

variable [Fintype ι]

/-- **Ray reconstruction of support functions**: if `P : ConvexBody E` has cone-linear support
function on a complete simplicial fan `Δ` with ray generators `v`, then
`P.innerSupportFun u = ∑ i, P.innerSupportFun (v i) * Δ.coneCoords v u i`. -/
theorem innerSupportFun_eq_sum_coneCoords {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v)
    {P : ConvexBody E} (hP : Δ.IsConeLinearSupport P) (u : E) :
    P.innerSupportFun u = ∑ i, P.innerSupportFun (v i) * Δ.coneCoords v u i := by
  have hterm_mem (i : ι) : Δ.coneCoords v u i • v i ∈ Δ.carrier u := by
    by_cases hi : v i ∈ Δ.carrier u
    · exact PointedCone.smul_mem (Δ.carrier u) (coneCoords_nonneg hComp hSimp hv u i) hi
    · rw [coneCoords_eq_zero_of_notMem hComp hSimp hv hi, zero_smul]; exact (Δ.carrier u).zero_mem
  conv_lhs => rw [← sum_coneCoords_smul hComp hSimp hv u]
  rw [innerSupportFun_sum_of_mem_cone hP (Δ.carrier_mem_cones_of_mem_support (hComp ▸ mem_univ u))
    Finset.univ _ fun i _ ↦ hterm_mem i]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [P.innerSupportFun_smul_of_nonneg (v i) (coneCoords_nonneg hComp hSimp hv u i), mul_comm]

/-- **Hausdorff distance bound on a complete simplicial fan**: for convex bodies `P, Q` with
cone-linear support functions on `Δ`,
`dist P Q ≤ √(finrank ℝ E) * Δ.coneCoordsBound v * ‖(h_P(v_i) - h_Q(v_i))_i‖₂`. -/
theorem dist_le_sqrt_finrank_mul_coneCoordsBound_mul_norm [Nonempty ι]
    {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v)
    {P Q : ConvexBody E} (hP : Δ.IsConeLinearSupport P) (hQ : Δ.IsConeLinearSupport Q) :
    dist P Q ≤
      Real.sqrt (Module.finrank ℝ E) * Δ.coneCoordsBound v *
        ‖WithLp.toLp 2 (fun i ↦ P.innerSupportFun (v i) - Q.innerSupportFun (v i))‖ := by
  rw [ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
  refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  let u : E := (InnerProductSpace.toDual ℝ E).symm f
  have hu_norm : ‖u‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact mem_closedBall_zero_iff.mp hf
  have hPf : P.supportFun f = P.innerSupportFun u := by
    rw [P.innerSupportFun_eq_supportFun_toDual, LinearIsometryEquiv.apply_symm_apply]
  have hQf : Q.supportFun f = Q.innerSupportFun u := by
    rw [Q.innerSupportFun_eq_supportFun_toDual, LinearIsometryEquiv.apply_symm_apply]
  let δ : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 fun i ↦ P.innerSupportFun (v i) - Q.innerSupportFun (v i)
  let c : EuclideanSpace ℝ ι := WithLp.toLp 2 (Δ.coneCoords v u)
  have hinner : ⟪δ, c⟫ = P.innerSupportFun u - Q.innerSupportFun u := by
    rw [PiLp.inner_apply, innerSupportFun_eq_sum_coneCoords hComp hSimp hv hP u,
      innerSupportFun_eq_sum_coneCoords hComp hSimp hv hQ u, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [δ, c, sub_mul, mul_comm]
  calc |P.supportFun f - Q.supportFun f|
      = |⟪δ, c⟫| := by rw [hPf, hQf, hinner]
    _ ≤ ‖δ‖ * ‖c‖ := abs_real_inner_le_norm δ c
    _ ≤ ‖δ‖ * (Real.sqrt (Module.finrank ℝ E) * Δ.coneCoordsBound v * ‖u‖) :=
        mul_le_mul_of_nonneg_left (norm_toLp_coneCoords_le hComp hSimp hv u) (norm_nonneg δ)
    _ ≤ ‖δ‖ * (Real.sqrt (Module.finrank ℝ E) * Δ.coneCoordsBound v * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_norm
          (mul_nonneg (Real.sqrt_nonneg _) (coneCoordsBound_pos hComp hSimp hv).le)) (norm_nonneg δ)
    _ = Real.sqrt (Module.finrank ℝ E) * Δ.coneCoordsBound v * ‖δ‖ := by ring

end ConeLinearFinDim
end HausdorffBound

/-! ### 5. Euclidean quadrant fan and non-simplicial square-pyramid witnesses -/

section Witnesses

/-- Complete simplicial polyhedral fan in `ℝ` consisting of `{0}`, `[0, ∞)`, and `(-∞, 0]`. -/
def coordLineFan : PolyhedralFan ℝ where
  cones := {⊥, PointedCone.hull ℝ ({(1 : ℝ)} : Set ℝ), PointedCone.hull ℝ ({(-1 : ℝ)} : Set ℝ)}
  finite_cones := by simp
  isFG := by rintro _ (rfl | rfl | rfl); exacts [Submodule.fg_bot, ⟨{1}, by simp⟩, ⟨{-1}, by simp⟩]
  salient := by
    rintro _ (rfl | rfl | rfl)
    exacts [fun _ hx hne _ ↦ hne hx, PointedCone.salient_hull_singleton 1,
      PointedCone.salient_hull_singleton (-1)]
  mem_of_isFaceOf := by
    rintro _ τ (rfl | rfl | rfl) hτ
    · simp [le_bot_iff.mp hτ.le]
    · rcases hτ.eq_bot_or_eq_of_hull_singleton 1 with rfl | rfl <;> simp
    · rcases hτ.eq_bot_or_eq_of_hull_singleton (-1) with rfl | rfl <;> simp
  inf_isFaceOf_left := by
    have hinf : PointedCone.hull ℝ ({(1 : ℝ)} : Set ℝ) ⊓
        PointedCone.hull ℝ ({(-1 : ℝ)} : Set ℝ) = ⊥ := by
      refine le_bot_iff.mp fun x ⟨hx₁, hx₂⟩ ↦ ?_
      obtain ⟨a, ha, rfl⟩ := PointedCone.mem_hull_singleton.mp hx₁
      obtain ⟨b, hb, hbx⟩ := PointedCone.mem_hull_singleton.mp hx₂
      simp only [smul_eq_mul, mul_one, mul_neg] at hbx ⊢
      exact (Submodule.mem_bot _).mpr (by linarith)
    rintro _ _ (rfl | rfl | rfl) (rfl | rfl | rfl)
    · simp
    · simp
    · simp
    · simpa using (PointedCone.salient_hull_singleton (1 : ℝ)).bot_isFaceOf
    · simp
    · rw [hinf]; exact (PointedCone.salient_hull_singleton (1 : ℝ)).bot_isFaceOf
    · simpa using (PointedCone.salient_hull_singleton (-1 : ℝ)).bot_isFaceOf
    · rw [inf_comm, hinf]; exact (PointedCone.salient_hull_singleton (-1 : ℝ)).bot_isFaceOf
    · simp

/-- `coordLineFan` is complete on `ℝ`. -/
theorem isComplete_coordLineFan : coordLineFan.IsComplete := by
  rw [isComplete_iff]; intro x
  rcases le_total 0 x with hx | hx
  · exact ⟨PointedCone.hull ℝ ({(1 : ℝ)} : Set ℝ), by simp [coordLineFan],
      PointedCone.mem_hull_singleton.mpr ⟨x, hx, by simp⟩⟩
  · exact ⟨PointedCone.hull ℝ ({(-1 : ℝ)} : Set ℝ), by simp [coordLineFan],
      PointedCone.mem_hull_singleton.mpr ⟨-x, neg_nonneg.mpr hx, by simp⟩⟩

/-- `coordLineFan` is simplicial on `ℝ`. -/
theorem isSimplicial_coordLineFan : coordLineFan.IsSimplicial := by
  rintro _ (rfl | rfl | rfl)
  · exact ⟨∅, finite_empty, linearIndepOn_empty ℝ id, by simp⟩
  · exact ⟨{1}, finite_singleton 1, (linearIndepOn_singleton_iff ℝ).mpr one_ne_zero, rfl⟩
  · exact ⟨{-1}, finite_singleton (-1), (linearIndepOn_singleton_iff ℝ).mpr (by norm_num), rfl⟩

/-- The **coordinate quadrant fan** in `EuclideanSpace ℝ (Fin 2)`, constructed by transporting the
product `(coordLineFan.pi (Fin 2))` along `(EuclideanSpace.equiv (Fin 2) ℝ).symm`. -/
noncomputable def quadrantFanFinTwo : PolyhedralFan (EuclideanSpace ℝ (Fin 2)) :=
  (coordLineFan.pi (Fin 2)).mapEquiv (EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearEquiv

/-- The four signed coordinate-axis ray generators `(e₀, -e₀, e₁, -e₁)` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def quadrantRaysFinTwo : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single 0 1
  | 1 => -EuclideanSpace.single 0 1
  | 2 => EuclideanSpace.single 1 1
  | 3 => -EuclideanSpace.single 1 1

/-- `quadrantFanFinTwo` is a complete polyhedral fan in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isComplete_quadrantFanFinTwo : quadrantFanFinTwo.IsComplete :=
  ((coordLineFan.pi (Fin 2)).isComplete_mapEquiv_iff _).mpr (isComplete_coordLineFan.pi (Fin 2))

/-- `quadrantFanFinTwo` is a simplicial polyhedral fan in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isSimplicial_quadrantFanFinTwo : quadrantFanFinTwo.IsSimplicial :=
  ((coordLineFan.pi (Fin 2)).isSimplicial_mapEquiv_iff _).mpr
    (isSimplicial_coordLineFan.pi (Fin 2))

private lemma coordLineFan_mem_hull_one {x : ℝ} :
    x ∈ PointedCone.hull ℝ ({(1 : ℝ)} : Set ℝ) ↔ 0 ≤ x := by
  rw [PointedCone.mem_hull_singleton]
  exact ⟨fun ⟨r, hr, hrx⟩ ↦ by simpa [← hrx] using hr, fun hx ↦ ⟨x, hx, by simp⟩⟩

private lemma coordLineFan_mem_hull_neg_one {x : ℝ} :
    x ∈ PointedCone.hull ℝ ({(-1 : ℝ)} : Set ℝ) ↔ x ≤ 0 := by
  rw [PointedCone.mem_hull_singleton]
  exact ⟨fun ⟨r, hr, hrx⟩ ↦ by linarith [show -r = x by simpa using hrx],
    fun hx ↦ ⟨-x, neg_nonneg.mpr hx, by simp⟩⟩

private lemma quadrantRay_mem_map_pi (τ : Fin 2 → PointedCone ℝ ℝ) (k : Fin 2) (s : ℝ)
    (hs : s ∈ τ k) :
    (EuclideanSpace.equiv (Fin 2) ℝ).symm (Pi.single k s) ∈
      PointedCone.map ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearEquiv : _ →ₗ[ℝ] _)
        (Submodule.pi Set.univ τ) :=
  ⟨Pi.single k s, fun j _ ↦ (eq_or_ne j k).elim (fun h ↦ by subst h; simpa using hs)
    (fun h ↦ by simp [h, (τ j).zero_mem]), rfl⟩

private lemma equiv_symm_single (k : Fin 2) (s : ℝ) :
    (EuclideanSpace.equiv (Fin 2) ℝ).symm (Pi.single k s) = EuclideanSpace.single k s := by
  ext j; simp [PiLp.single_apply]

private lemma equiv_symm_single_neg_one (k : Fin 2) :
    (EuclideanSpace.equiv (Fin 2) ℝ).symm (Pi.single k (-1)) =
      -EuclideanSpace.single k (1 : ℝ) := by
  rw [equiv_symm_single]; ext j; simp only [PiLp.neg_apply, PiLp.single_apply]; split_ifs <;> ring

/-- `quadrantRaysFinTwo` is a ray-generating family for `quadrantFanFinTwo`. -/
theorem hasRayGenerators_quadrantFanFinTwo :
    quadrantFanFinTwo.HasRayGenerators quadrantRaysFinTwo := by
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearEquiv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> intro h
    · exact absurd (congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h)
        (by simp [quadrantRaysFinTwo])
    · exact absurd (congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h)
        (by simp [quadrantRaysFinTwo])
    · exact absurd (congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h)
        (by simp [quadrantRaysFinTwo])
    · exact absurd (congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h)
        (by simp [quadrantRaysFinTwo])
  · intro i j hij
    change PointedCone.hull ℝ ({quadrantRaysFinTwo i} : Set _) =
      PointedCone.hull ℝ ({quadrantRaysFinTwo j} : Set _) at hij
    obtain ⟨r, hr, hreq⟩ := PointedCone.mem_hull_singleton.mp
      (hij ▸ PointedCone.subset_hull (mem_singleton _))
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hreq
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hreq
    fin_cases i <;> fin_cases j <;> simp [quadrantRaysFinTwo] at h0 h1 ⊢ <;> linarith
  · rintro _ ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
    refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨_, hi, h⟩ ↦ h ▸ hi)
    rintro _ ⟨f, hf, rfl⟩; change e f ∈ _
    have hsplit : e f = f 0 • EuclideanSpace.single 0 1 + f 1 • EuclideanSpace.single 1 1 := by
      ext k; fin_cases k <;> simp [e]
    have hterm (k : Fin 2) : f k • EuclideanSpace.single k (1 : ℝ) ∈
        PointedCone.hull ℝ (quadrantRaysFinTwo '' {i | quadrantRaysFinTwo i ∈
          PointedCone.map (e : _ →ₗ[ℝ] _) (Submodule.pi Set.univ τ)}) := by
      have hfk : f k ∈ τ k := hf k trivial
      rcases hτ k with h0 | h1 | hn1
      · rw [h0] at hfk; simp [(Submodule.mem_bot _).mp hfk]
      · rw [h1, coordLineFan_mem_hull_one] at hfk
        have hray : EuclideanSpace.single k (1 : ℝ) ∈
            PointedCone.map (e : _ →ₗ[ℝ] _) (Submodule.pi Set.univ τ) :=
          equiv_symm_single k 1 ▸ quadrantRay_mem_map_pi τ k 1
            (h1 ▸ PointedCone.subset_hull (mem_singleton _))
        fin_cases k
        · exact PointedCone.smul_mem _ hfk (PointedCone.subset_hull ⟨0, hray, rfl⟩)
        · exact PointedCone.smul_mem _ hfk (PointedCone.subset_hull ⟨2, hray, rfl⟩)
      · rw [mem_singleton_iff] at hn1; rw [hn1, coordLineFan_mem_hull_neg_one] at hfk
        have hray : -EuclideanSpace.single k (1 : ℝ) ∈
            PointedCone.map (e : _ →ₗ[ℝ] _) (Submodule.pi Set.univ τ) :=
          equiv_symm_single_neg_one k ▸ quadrantRay_mem_map_pi τ k (-1)
            (hn1 ▸ PointedCone.subset_hull (mem_singleton _))
        rw [show f k • EuclideanSpace.single k (1 : ℝ) = (-f k) • (-EuclideanSpace.single k 1) by
          simp]
        fin_cases k
        · exact PointedCone.smul_mem _ (neg_nonneg.mpr hfk) (PointedCone.subset_hull ⟨1, hray, rfl⟩)
        · exact PointedCone.smul_mem _ (neg_nonneg.mpr hfk) (PointedCone.subset_hull ⟨3, hray, rfl⟩)
    exact hsplit ▸ Submodule.add_mem _ (hterm 0) (hterm 1)
  · have hhelper (k : Fin 2) (s : ℝ) (hs : PointedCone.hull ℝ ({s} : Set ℝ) ∈ coordLineFan.cones) :
        PointedCone.hull ℝ ({e (Pi.single k s)} : Set _) ∈ quadrantFanFinTwo.cones := by
      let τ : Fin 2 → PointedCone ℝ ℝ :=
        Function.update (fun _ ↦ ⊥) k (PointedCone.hull ℝ ({s} : Set ℝ))
      refine ⟨Submodule.pi Set.univ τ, ⟨τ, fun j ↦ (eq_or_ne j k).elim
        (fun h ↦ by subst h; simpa [τ] using hs) (fun h ↦ by simp [τ, h, coordLineFan]), rfl⟩,
        le_antisymm ?_ (Submodule.span_le.mpr (singleton_subset_iff.mpr ⟨Pi.single k s, fun j _ ↦
          (eq_or_ne j k).elim (fun h ↦ by subst h; simp [τ]) (fun h ↦ by simp [τ, h]), rfl⟩))⟩
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨r, hr, hrf⟩ := PointedCone.mem_hull_singleton.mp (by simpa [τ] using hf k trivial)
      have hf_eq : f = r • Pi.single k s := by
        ext j; exact (eq_or_ne j k).elim (fun h ↦ by subst h; simpa using hrf.symm) fun h ↦ by
          have hfj : f j ∈ (⊥ : PointedCone ℝ ℝ) := by simpa [τ, h] using hf j trivial
          simp [h, (Submodule.mem_bot _).mp hfj]
      change e f ∈ _; rw [hf_eq, map_smul]
      exact PointedCone.smul_mem _ hr (PointedCone.subset_hull (mem_singleton _))
    intro i; fin_cases i
    · convert hhelper 0 1 (by simp [coordLineFan]); exact (equiv_symm_single 0 1).symm
    · convert hhelper 0 (-1) (by simp [coordLineFan]); exact (equiv_symm_single_neg_one 0).symm
    · convert hhelper 1 1 (by simp [coordLineFan]); exact (equiv_symm_single 1 1).symm
    · convert hhelper 1 (-1) (by simp [coordLineFan]); exact (equiv_symm_single_neg_one 1).symm

/-- Explicit formula for conical barycentric coordinates on `quadrantFanFinTwo`. -/
theorem coneCoords_quadrantFanFinTwo (u : EuclideanSpace ℝ (Fin 2)) :
    quadrantFanFinTwo.coneCoords quadrantRaysFinTwo u =
      ![max (u 0) 0, max (-u 0) 0, max (u 1) 0, max (-u 1) 0] := by
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearEquiv
  let τ : Fin 2 → PointedCone ℝ ℝ := fun k ↦
    if 0 ≤ u k then PointedCone.hull ℝ ({(1 : ℝ)} : Set ℝ)
    else PointedCone.hull ℝ ({(-1 : ℝ)} : Set ℝ)
  let σ : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
    PointedCone.map (e : _ →ₗ[ℝ] _) (Submodule.pi Set.univ τ)
  have hσ_mem : σ ∈ quadrantFanFinTwo.cones := ⟨Submodule.pi Set.univ τ,
    ⟨τ, fun k ↦ by dsimp [τ]; split_ifs <;> simp [coordLineFan], rfl⟩, rfl⟩
  have hray_pos (k : Fin 2) (hk : 0 ≤ u k) : EuclideanSpace.single k (1 : ℝ) ∈ σ :=
    equiv_symm_single k 1 ▸ quadrantRay_mem_map_pi τ k 1 (by simp [τ, hk])
  have hray_neg (k : Fin 2) (hk : ¬ 0 ≤ u k) : -EuclideanSpace.single k (1 : ℝ) ∈ σ :=
    equiv_symm_single_neg_one k ▸ quadrantRay_mem_map_pi τ k (-1) (by simp [τ, hk])
  refine coneCoords_eq_of_mem_cone isComplete_quadrantFanFinTwo isSimplicial_quadrantFanFinTwo
    hasRayGenerators_quadrantFanFinTwo hσ_mem (fun i ↦ by fin_cases i <;> simp) (fun i hi ↦ ?_) ?_
  · fin_cases i
    · simp [le_of_not_ge fun h ↦ hi (hray_pos 0 h)]
    · by_cases h : 0 ≤ u 0; exacts [max_eq_right (neg_nonpos.mpr h), (hi (hray_neg 0 h)).elim]
    · simp [le_of_not_ge fun h ↦ hi (hray_pos 1 h)]
    · by_cases h : 0 ≤ u 1; exacts [max_eq_right (neg_nonpos.mpr h), (hi (hray_neg 1 h)).elim]
  · rw [Fin.sum_univ_four]; ext k; fin_cases k
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, quadrantRaysFinTwo, PiLp.neg_apply, PiLp.single_apply,
        Fin.isValue]
      rcases le_total 0 (u 0) with h | h
      · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, quadrantRaysFinTwo, PiLp.neg_apply, PiLp.single_apply,
        Fin.isValue]
      rcases le_total 0 (u 1) with h | h
      · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

/-- Exact maximal coordinate constant of the Euclidean quadrant fan:
`quadrantFanFinTwo.coneCoordsBound quadrantRaysFinTwo = 1`. -/
theorem coneCoordsBound_quadrantFanFinTwo :
    quadrantFanFinTwo.coneCoordsBound quadrantRaysFinTwo = 1 := by
  obtain ⟨u, hu_norm, i, hi_eq⟩ := exists_mem_sphere_coneCoords_eq_coneCoordsBound
    isComplete_quadrantFanFinTwo isSimplicial_quadrantFanFinTwo hasRayGenerators_quadrantFanFinTwo
  refine le_antisymm ?_ ?_
  · rw [← hi_eq, coneCoords_quadrantFanFinTwo]
    have hle (k : Fin 2) : |u k| ≤ 1 := by
      simpa [Real.norm_eq_abs, hu_norm] using PiLp.norm_apply_le u k
    have h0 := abs_le.mp (hle 0); have h1 := abs_le.mp (hle 1)
    fin_cases i <;> simp <;> linarith
  · simpa [coneCoords_quadrantFanFinTwo] using coneCoords_le_coneCoordsBound
      isComplete_quadrantFanFinTwo isSimplicial_quadrantFanFinTwo hasRayGenerators_quadrantFanFinTwo
      (show ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 by simp) 0

end Witnesses
end Convex.PolyhedralFan

namespace Convex
section PyramidWitness

/-- The four ray generators `(1, 0, 1)`, `(0, 1, 1)`, `(-1, 0, 1)`, `(0, -1, 1)` of the square
pyramid cone in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def squarePyramidGenFinThree : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![1, 0, 1]
  | 1 => WithLp.toLp 2 ![0, 1, 1]
  | 2 => WithLp.toLp 2 ![-1, 0, 1]
  | 3 => WithLp.toLp 2 ![0, -1, 1]

/-- The **square-pyramid cone** in `EuclideanSpace ℝ (Fin 3)`, generated by `(±1, 0, 1)` and
`(0, ±1, 1)`: a salient finitely generated pointed cone that is not simplicial. -/
noncomputable def squarePyramidConeFinThree : PointedCone ℝ (EuclideanSpace ℝ (Fin 3)) :=
  PointedCone.hull ℝ (Set.range squarePyramidGenFinThree)

/-- `squarePyramidConeFinThree` is finitely generated. -/
theorem fg_squarePyramidConeFinThree : squarePyramidConeFinThree.FG :=
  Submodule.fg_span (Set.finite_range squarePyramidGenFinThree)

/-- `squarePyramidConeFinThree` is salient (`σ ∩ -σ = {0}`). -/
theorem salient_squarePyramidConeFinThree :
    (squarePyramidConeFinThree : ConvexCone ℝ (EuclideanSpace ℝ (Fin 3))).Salient := by
  intro x hx hne hnx
  have hcoord2 : ∀ y ∈ squarePyramidConeFinThree, 0 ≤ y 2 := fun y hy ↦
    Submodule.span_induction (p := fun z _ ↦ 0 ≤ z 2)
      (by rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [squarePyramidGenFinThree]) (by simp)
      (fun _ _ _ _ ha hb ↦ add_nonneg ha hb) (fun c _ _ ha ↦ mul_nonneg c.val_nonneg ha) hy
  have hx2 : x 2 = 0 := le_antisymm (by simpa using hcoord2 (-x) hnx) (hcoord2 x hx)
  rw [squarePyramidConeFinThree, ← Set.image_univ] at hx
  obtain ⟨c, -, hc_nn, hsum⟩ := PointedCone.mem_hull_image_iff_linearCombination.mp hx
  have hsum_apply (k : Fin 3) : ∑ i : Fin 4, c i * (squarePyramidGenFinThree i) k = x k := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype, WithLp.ofLp_sum, Finset.sum_apply]
      using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z k) hsum
  have h2 := hsum_apply 2; rw [Fin.sum_univ_four] at h2
  simp only [squarePyramidGenFinThree, WithLp.ofLp_toLp, Matrix.cons_val, mul_one, hx2] at h2
  have hc0 : c 0 = 0 := by linarith [hc_nn 0, hc_nn 1, hc_nn 2, hc_nn 3]
  have hc1 : c 1 = 0 := by linarith [hc_nn 0, hc_nn 1, hc_nn 2, hc_nn 3]
  have hc2 : c 2 = 0 := by linarith [hc_nn 0, hc_nn 1, hc_nn 2, hc_nn 3]
  have hc3 : c 3 = 0 := by linarith [hc_nn 0, hc_nn 1, hc_nn 2, hc_nn 3]
  apply hne; ext k; rw [← hsum_apply k, Fin.sum_univ_four, hc0, hc1, hc2, hc3]; simp

private lemma isFaceOf_ray_squarePyramidConeFinThree (i : Fin 4) :
    (PointedCone.hull ℝ ({squarePyramidGenFinThree i} : Set _)).IsFaceOf
      squarePyramidConeFinThree := by
  let l : Fin 4 → Module.Dual ℝ (EuclideanSpace ℝ (Fin 3))
    | 0 => { toFun := fun x ↦ x 2 - x 0, map_add' := fun _ _ ↦ by simp; ring
             map_smul' := fun _ _ ↦ by simp; ring }
    | 1 => { toFun := fun x ↦ x 2 - x 1, map_add' := fun _ _ ↦ by simp; ring
             map_smul' := fun _ _ ↦ by simp; ring }
    | 2 => { toFun := fun x ↦ x 2 + x 0, map_add' := fun _ _ ↦ by simp; ring
             map_smul' := fun _ _ ↦ by simp; ring }
    | 3 => { toFun := fun x ↦ x 2 + x 1, map_add' := fun _ _ ↦ by simp; ring
             map_smul' := fun _ _ ↦ by simp; ring }
  have hl_C : ∀ y ∈ squarePyramidConeFinThree, 0 ≤ l i y := fun y hy ↦
    Submodule.span_induction (p := fun z _ ↦ 0 ≤ l i z)
      (by rintro _ ⟨j, rfl⟩; fin_cases i <;> fin_cases j <;> norm_num [l, squarePyramidGenFinThree])
      (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_nonneg ha hb)
      (fun c _ _ ha ↦ by
        rw [← Nonneg.coe_smul, map_smul, smul_eq_mul]
        exact mul_nonneg c.val_nonneg ha) hy
  have hface_ker := PointedCone.isFaceOf_inf_ker hl_C
  suffices hEq : squarePyramidConeFinThree ⊓ PointedCone.ofSubmodule (LinearMap.ker (l i)) =
      PointedCone.hull ℝ ({squarePyramidGenFinThree i} : Set _) by rwa [hEq] at hface_ker
  refine le_antisymm ?_ (Submodule.span_le.mpr (singleton_subset_iff.mpr
    ⟨PointedCone.subset_hull ⟨i, rfl⟩, by fin_cases i <;> simp [l, squarePyramidGenFinThree]⟩))
  rintro x ⟨hx, hker⟩; rw [squarePyramidConeFinThree, ← Set.image_univ] at hx
  obtain ⟨c, -, hc_nn, rfl⟩ := PointedCone.mem_hull_image_iff_linearCombination.mp hx
  change l i (Finsupp.linearCombination ℝ squarePyramidGenFinThree c) = 0 at hker
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), map_sum] at hker
  simp only [map_smul, smul_eq_mul] at hker
  have hker_zero : ∀ j ≠ i, c j = 0 := fun j hji ↦ by
    have hpos : 0 < l i (squarePyramidGenFinThree j) := by
      fin_cases i <;> fin_cases j <;> simp_all [l, squarePyramidGenFinThree]
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hc_nn k)
      (hl_C _ (PointedCone.subset_hull ⟨k, rfl⟩))).mp hker j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hj0).resolve_right hpos.ne'
  refine PointedCone.mem_hull_singleton.mpr ⟨c i, hc_nn i, ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_eq_single i]
  · intro j _ hji; rw [hker_zero j hji, zero_smul]
  · simp

/-- **Non-simplicial witness**: the square-pyramid cone `squarePyramidConeFinThree` in
`EuclideanSpace ℝ (Fin 3)` is not simplicial (`¬ squarePyramidConeFinThree.IsSimplicial`). -/
theorem not_isSimplicial_squarePyramidConeFinThree :
    ¬ squarePyramidConeFinThree.IsSimplicial := by
  classical
  rintro ⟨s, hs_fin, hs_li, hs_hull⟩; let _ : Fintype s := hs_fin.fintype
  have hw_li : LinearIndependent ℝ (fun a : s ↦ a.val) := linearIndependent_subtype_iff.mpr hs_li
  have hcard_s : Fintype.card s ≤ 3 := by
    simpa [finrank_euclideanSpace_fin] using hw_li.fintype_card_le_finrank
  have hσ_eq : squarePyramidConeFinThree = PointedCone.hull ℝ (Set.range fun a : s ↦ a.val) := by
    rw [Subtype.range_coe]; exact hs_hull.symm
  let F : Fin 4 → squarePyramidConeFinThree.Face := fun i ↦
    ⟨PointedCone.hull ℝ ({squarePyramidGenFinThree i} : Set _),
      isFaceOf_ray_squarePyramidConeFinThree i⟩
  have hgen_ne (i : Fin 4) : squarePyramidGenFinThree i ≠ 0 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h
    fin_cases i <;> simp [squarePyramidGenFinThree] at this
  have hex (i : Fin 4) : ∃ a : s, PointedCone.faceOrderIsoSet hw_li hσ_eq (F i) = {a} := by
    apply Set.ncard_eq_one.mp; rw [← Nat.card_coe_set_eq]
    exact (TauCeti.finrank_span_face_eq_card_faceOrderIsoSet
      (fun a : s ↦ a.val) hw_li hσ_eq (F i)).symm.trans
      (PointedCone.finrank_span_coe_hull_singleton (hgen_ne i))
  choose g hg using hex
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    have hF_eq : F i = F j :=
      (PointedCone.faceOrderIsoSet hw_li hσ_eq).injective (by rw [hg i, hg j, hij])
    have hmem : squarePyramidGenFinThree i ∈
        PointedCone.hull ℝ ({squarePyramidGenFinThree j} : Set _) := by
      have : squarePyramidGenFinThree i ∈ (F i).toPointedCone :=
        PointedCone.subset_hull (mem_singleton _)
      rwa [hF_eq] at this
    obtain ⟨r, -, hreq⟩ := PointedCone.mem_hull_singleton.mp hmem
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hreq
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hreq
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) hreq
    fin_cases i <;> fin_cases j <;> simp [squarePyramidGenFinThree] at h0 h1 h2 ⊢ <;> linarith
  have h4 : 4 ≤ Fintype.card s := by simpa using Fintype.card_le_of_injective g hg_inj
  omega

end PyramidWitness
end Convex
