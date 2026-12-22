module

public import PaperLib.Geometry.Manifold.Kirillov.Reduction
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Geometry.Manifold.Instances.Comap

/-!
# Slit Line Bundles and the Two-Way Principal `ℝˣ`-Bundle Correspondence

This module establishes the canonical two-way correspondence between smooth principal
`ℝˣ`-quotients `q : P → K` and smooth real line bundles `V → K` via the **slit line bundle**
`L \ 0_L` (the total space of a real line bundle with its zero section removed):

1. For any smooth real line bundle `V → K`, the nominal type `Kirillov.SlitLineBundle V`
   (wrapping `{z : Bundle.TotalSpace ℝ V // z.2 ≠ 0}`) carries a natural smooth manifold
   structure induced via the open embedding `SlitLineBundle.toTotalSpace` into
   `Bundle.TotalSpace ℝ V`, a smooth free fiberwise scaling action of `ℝˣ`, and a smooth
   principal `ℝˣ`-quotient `Kirillov.slitLineBundleQuotient V` over `K`.
2. **Forward isomorphism (`P ≃ₘ L \ 0_L`)**: For any smooth principal `ℝˣ`-quotient
   `q : P → K` with smooth scaling action and character `χ : ℝˣ →* ℝˣ` equal to the identity,
   the quotient map `x ↦ [x, 1]` induces an `ℝˣ`-equivariant smooth diffeomorphism
   `Kirillov.SmoothPrincipalQuotient.principalToSlitDiffeomorph` from `P` onto
   `SlitLineBundle (q.AssociatedLine χ)` covering `id_K`.
3. **Converse isomorphism (`((L \ 0_L) × ℝ) / ℝˣ ≅ L`)**: For any smooth real line bundle
   `V → K`, the associated line bundle of `slitLineBundleQuotient V` with respect to the
   canonical identity character `Kirillov.unitsChar` is smoothly isomorphic to `V` via
   `Kirillov.slitAssociatedLineEquiv`, sending `[⟨k, v⟩, t] ↦ t • v`.

## Main declarations

- `Kirillov.unitsChar`: the canonical identity smooth real character `id : ℝˣ →* ℝˣ`.
- `Kirillov.SmoothPrincipalQuotient.associatedLineMk_ne_zero`,
  `Kirillov.SmoothPrincipalQuotient.associatedLineMk_one_ne_zero`: nonvanishing of `[x, t]` for
  `t ≠ 0` and any smooth real character.
- `Kirillov.SlitLineBundle`: nominal wrapper for the complement of the zero section of a real
  line bundle, equipped with `TopologicalSpace`, `ChartedSpace (ModelProd HK ℝ)`, `IsManifold`,
  `T2Space`, `BoundarylessManifold`, `MulAction ℝˣ`, `ContMDiffSMul`, and `ContMDiffConstSMul`.
- `Kirillov.slitLineBundleQuotient`: smooth principal `ℝˣ`-quotient `SlitLineBundle V → K`.
- `Kirillov.SmoothPrincipalQuotient.principalToSlitDiffeomorph`: `ℝˣ`-equivariant diffeomorphism
  `P ≃ₘ⟮IP, IK.prod 𝓘(ℝ, ℝ)⟯ SlitLineBundle (q.AssociatedLine χ)` covering `q.proj`.
- `Kirillov.slitFiberEquiv`, `Kirillov.slitAssociatedLineEquiv`: smooth real line bundle
  isomorphism
  `SmoothLineBundleEquiv IK ((slitLineBundleQuotient IK V).AssociatedLine unitsChar) IK V`
  covering `Diffeomorph.refl IK K ∞`.

## References

* A. Bravetti, S. Grillo, J. C. Marrero, E. Padrón, *Kirillov structures and reduction of
  Hamiltonian systems by scaling and standard symmetries*, arXiv:2307.04177 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace Kirillov

/-! ### Private trivialization coordinate helpers -/

section TrivHelpers

variable {K : Type*} [TopologicalSpace K] {V : K → Type*}
  [TopologicalSpace (TotalSpace ℝ V)] [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]

private theorem triv_snd_symmₗ (e : Trivialization ℝ (π ℝ V)) [e.IsLinear ℝ]
    {k : K} (hk : k ∈ e.baseSet) (a : ℝ) : (e ⟨k, e.symmₗ ℝ k a⟩).2 = a := by
  have h := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) e hk) (e.symmₗ ℝ k a)
  exact h.symm.trans (e.linearMapAt_symmₗ (R := ℝ) hk a)

private theorem triv_symmₗ_snd (e : Trivialization ℝ (π ℝ V)) [e.IsLinear ℝ]
    {k : K} (hk : k ∈ e.baseSet) (v : V k) : e.symmₗ ℝ k (e ⟨k, v⟩).2 = v := by
  have h := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) e hk) v
  exact (congrArg (e.symmₗ ℝ k) h.symm).trans (e.symmₗ_linearMapAt (R := ℝ) hk v)

private theorem triv_eq_of_snd_eq (e : Trivialization ℝ (π ℝ V)) [e.IsLinear ℝ]
    {k : K} (hk : k ∈ e.baseSet) {v₁ v₂ : V k} (h : (e ⟨k, v₁⟩).2 = (e ⟨k, v₂⟩).2) :
    v₁ = v₂ := by
  rw [← triv_symmₗ_snd e hk v₁, ← triv_symmₗ_snd e hk v₂, h]

private theorem triv_snd_ne_zero_iff (e : Trivialization ℝ (π ℝ V)) [e.IsLinear ℝ]
    {z : TotalSpace ℝ V} (hz : z.proj ∈ e.baseSet) :
    (e z).2 ≠ 0 ↔ z.snd ≠ 0 := by
  cases z with
  | mk k v =>
    dsimp only at hz ⊢
    constructor
    · intro h h0
      apply h
      have hlin := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) e hz) v
      rw [← hlin, h0, map_zero]
    · intro h h0
      apply h
      have hsym := triv_symmₗ_snd e hz v
      rw [h0, map_zero] at hsym
      exact hsym.symm

private theorem symmₗ_one_ne_zero (e : Trivialization ℝ (π ℝ V)) [e.IsLinear ℝ]
    {k : K} (hk : k ∈ e.baseSet) : e.symmₗ ℝ k 1 ≠ 0 := by
  intro h0
  have h1 := triv_snd_symmₗ e hk 1
  rw [h0] at h1
  have hlin := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) e hk) (0 : V k)
  rw [← hlin, map_zero] at h1
  exact zero_ne_one h1

end TrivHelpers

/-! ### Canonical identity character on `ℝˣ` and nonvanishing of `[x, t]` -/

/-- The canonical identity smooth real character `id : ℝˣ →* ℝˣ`. -/
def unitsChar : SmoothRealCharacter 𝓘(ℝ, ℝ) ℝˣ where
  toMonoidHom := MonoidHom.id ℝˣ
  contMDiff_val := Units.contMDiff_val

@[simp] theorem unitsChar_toMonoidHom : unitsChar.toMonoidHom = MonoidHom.id ℝˣ := by rfl

@[simp] theorem unitsChar_eval (s : ℝˣ) : unitsChar.eval s = (s : ℝ) := by
  rw [SmoothRealCharacter.eval_def, unitsChar_toMonoidHom, MonoidHom.id_apply]

namespace SmoothPrincipalQuotient

section Nonvanishing

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
  [Group G] [LieGroup IG ∞ G]
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} {K : Type*} [TopologicalSpace K] [ChartedSpace HK K]
  [MulAction G P]

/-- For any smooth real character `χ` and `t ≠ 0`, the class `[x, t] ∈ L_{q x}` is nonzero. -/
theorem associatedLineMk_ne_zero (q : SmoothPrincipalQuotient IG G IP P IK K)
    (χ : SmoothRealCharacter IG G) (x : P) {t : ℝ} (ht : t ≠ 0) :
    q.associatedLineMk χ x t ≠ 0 := by
  intro h0
  have h1 := q.associatedLineCore_localTriv_mk χ (q.mem_trivOpen_self (q.proj x)) t
  rw [h0] at h1
  have hbase : q.proj x ∈ ((q.associatedLineCore χ).localTriv (q.proj x)).baseSet := by
    rw [q.baseSet_localTriv_associatedLineCore]; exact q.mem_trivOpen_self (q.proj x)
  have hzero : (((q.associatedLineCore χ).localTriv (q.proj x)) ⟨q.proj x, 0⟩).2 = 0 :=
    congrArg Prod.snd (((q.associatedLineCore χ).localTriv (q.proj x)).zeroSection ℝ hbase)
  rw [hzero] at h1
  exact mul_ne_zero (χ.eval_ne_zero _) ht h1.symm

/-- For any smooth real character `χ` and `x ∈ P`, the class `[x, 1] ∈ L_{q x}` is nonzero. -/
theorem associatedLineMk_one_ne_zero (q : SmoothPrincipalQuotient IG G IP P IK K)
    (χ : SmoothRealCharacter IG G) (x : P) :
    q.associatedLineMk χ x 1 ≠ 0 :=
  q.associatedLineMk_ne_zero χ x one_ne_zero

end Nonvanishing

end SmoothPrincipalQuotient

/-! ### Slit line bundle `L \ 0_L` and its manifold / principal `ℝˣ`-bundle structure -/

/-- The **slit line bundle** `L \ 0_L` of a real line bundle `V → K`, wrapping the complement of
the zero section in `Bundle.TotalSpace ℝ V`. -/
@[ext]
structure SlitLineBundle {K : Type*} (V : K → Type*) [∀ k, Zero (V k)] where
  /-- Underlying point of the total space `Bundle.TotalSpace ℝ V`. -/
  toTotalSpace : TotalSpace ℝ V
  /-- The fiber element is nonzero. -/
  ne_zero : toTotalSpace.snd ≠ 0

namespace SlitLineBundle

section Core

variable {K : Type*} {V : K → Type*} [∀ k, Zero (V k)]

/-- Base projection `SlitLineBundle V → K`. -/
abbrev proj (x : SlitLineBundle V) : K :=
  x.toTotalSpace.proj

/-- Fiber coordinate of `x : SlitLineBundle V` in `V x.proj`. -/
abbrev fiber (x : SlitLineBundle V) : V x.proj :=
  x.toTotalSpace.snd

/-- Constructor for `SlitLineBundle V` from base point `k`, fiber vector `v`, and `v ≠ 0`. -/
abbrev mk' (k : K) (v : V k) (hv : v ≠ 0) : SlitLineBundle V :=
  ⟨⟨k, v⟩, hv⟩

@[simp] theorem toTotalSpace_mk' (k : K) (v : V k) (hv : v ≠ 0) :
    (mk' k v hv).toTotalSpace = ⟨k, v⟩ := by rfl

@[simp] theorem proj_mk' (k : K) (v : V k) (hv : v ≠ 0) : (mk' k v hv).proj = k := by rfl

@[simp] theorem fiber_mk' (k : K) (v : V k) (hv : v ≠ 0) : (mk' k v hv).fiber = v := by rfl

theorem toTotalSpace_injective : Function.Injective (toTotalSpace : SlitLineBundle V → _) :=
  fun _ _ h ↦ SlitLineBundle.ext h

theorem range_toTotalSpace :
    range (toTotalSpace : SlitLineBundle V →
        TotalSpace ℝ V) = {z : TotalSpace ℝ V | z.snd ≠ 0} := by
  ext z
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.ne_zero, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩

/-- Subspace topology on `SlitLineBundle V` induced by `toTotalSpace`. -/
instance instTopologicalSpace [TopologicalSpace (TotalSpace ℝ V)] :
    TopologicalSpace (SlitLineBundle V) :=
  TopologicalSpace.induced toTotalSpace inferInstance

theorem isInducing_toTotalSpace [TopologicalSpace (TotalSpace ℝ V)] :
    IsInducing (toTotalSpace : SlitLineBundle V → TotalSpace ℝ V) :=
  ⟨rfl⟩

theorem continuous_toTotalSpace [TopologicalSpace (TotalSpace ℝ V)] :
    Continuous (toTotalSpace : SlitLineBundle V → TotalSpace ℝ V) :=
  isInducing_toTotalSpace.continuous

end Core

section TopologyAndManifold

variable {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [TopologicalSpace K] [ChartedSpace HK K]
  {V : K → Type*} [TopologicalSpace (TotalSpace ℝ V)] [∀ k, TopologicalSpace (V k)]
  [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
  [FiberBundle ℝ V] [VectorBundle ℝ ℝ V]

/-- The complement of the zero section in `TotalSpace ℝ V` is open. -/
theorem isOpen_nonzero_totalSpace :
    IsOpen {z : TotalSpace ℝ V | z.snd ≠ 0} := by
  rw [isOpen_iff_forall_mem_open]
  intro z₀ hz₀
  let e := trivializationAt ℝ V z₀.proj
  have hz₀_base : z₀.proj ∈ e.baseSet := mem_baseSet_trivializationAt ℝ V z₀.proj
  have hz₀_src : z₀ ∈ e.source := e.mem_source.mpr hz₀_base
  refine ⟨e.source ∩ (fun z ↦ (e z).2) ⁻¹' {0}ᶜ, ?_, ?_, ?_⟩
  · intro z hz
    exact (triv_snd_ne_zero_iff e (e.mem_source.mp hz.1)).mp hz.2
  · have hcont : ContinuousOn (fun z ↦ (e z).2) e.source :=
      continuous_snd.comp_continuousOn e.continuousOn
    exact hcont.isOpen_inter_preimage e.open_source isOpen_compl_singleton
  · exact ⟨hz₀_src, (triv_snd_ne_zero_iff e hz₀_base).mpr hz₀⟩

/-- `SlitLineBundle.toTotalSpace` is an open embedding into `Bundle.TotalSpace ℝ V`. -/
theorem isOpenEmbedding_toTotalSpace :
    IsOpenEmbedding (toTotalSpace : SlitLineBundle V → TotalSpace ℝ V) := by
  refine ⟨⟨isInducing_toTotalSpace, toTotalSpace_injective⟩, ?_⟩
  rw [range_toTotalSpace]
  exact isOpen_nonzero_totalSpace

/-- `SlitLineBundle.toTotalSpace` is a local homeomorphism. -/
theorem isLocalHomeomorph_toTotalSpace :
    IsLocalHomeomorph (toTotalSpace : SlitLineBundle V → TotalSpace ℝ V) :=
  isOpenEmbedding_toTotalSpace.isLocalHomeomorph

/-- Pulled-back `ChartedSpace (ModelProd HK ℝ)` structure on `SlitLineBundle V`. -/
instance instChartedSpace :
    ChartedSpace (ModelProd HK ℝ) (SlitLineBundle V) :=
  (isLocalHomeomorph_toTotalSpace (V := V)).chartedSpaceComap

/-- Smooth manifold structure on `SlitLineBundle V` over `IK.prod 𝓘(ℝ, ℝ)`. -/
instance instIsManifold [IsManifold IK ∞ K] [ContMDiffVectorBundle ∞ ℝ V IK] :
    IsManifold (IK.prod 𝓘(ℝ, ℝ)) ∞ (SlitLineBundle V) :=
  (isLocalHomeomorph_toTotalSpace (V := V)).isManifold_chartedSpaceComap

/-- `SlitLineBundle V` is Hausdorff whenever the base manifold `K` is Hausdorff. -/
instance instT2Space [T2Space K] : T2Space (SlitLineBundle V) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  by_cases hp : x.proj = y.proj
  · let e := trivializationAt ℝ V x.proj
    have hx_base : x.proj ∈ e.baseSet := mem_baseSet_trivializationAt ℝ V x.proj
    have hy_base : y.proj ∈ e.baseSet := hp ▸ hx_base
    have hx_src : x.toTotalSpace ∈ e.source := e.mem_source.mpr hx_base
    have hy_src : y.toTotalSpace ∈ e.source := e.mem_source.mpr hy_base
    have hne_snd : (e x.toTotalSpace).2 ≠ (e y.toTotalSpace).2 := by
      intro heq
      apply hxy
      apply SlitLineBundle.ext
      apply e.injOn hx_src hy_src
      apply Prod.ext
      · change (e x.toTotalSpace).1 = (e y.toTotalSpace).1
        rw [e.coe_fst hx_src, e.coe_fst hy_src]
        exact hp
      · exact heq
    obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation hne_snd
    have hcont : ContinuousOn (fun z : SlitLineBundle V ↦ (e z.toTotalSpace).2)
        (toTotalSpace ⁻¹' e.source) :=
      (continuous_snd.comp_continuousOn e.continuousOn).comp
        continuous_toTotalSpace.continuousOn (mapsTo_preimage _ _)
    have hsrc : IsOpen (toTotalSpace ⁻¹' e.source : Set (SlitLineBundle V)) :=
      e.open_source.preimage continuous_toTotalSpace
    refine ⟨toTotalSpace ⁻¹' e.source ∩ (fun z ↦ (e z.toTotalSpace).2) ⁻¹' A,
      toTotalSpace ⁻¹' e.source ∩ (fun z ↦ (e z.toTotalSpace).2) ⁻¹' B,
      hcont.isOpen_inter_preimage hsrc hA, hcont.isOpen_inter_preimage hsrc hB,
      ⟨hx_src, hxA⟩, ⟨hy_src, hyB⟩, ?_⟩
    rw [Set.disjoint_left]
    intro z hzA hzB
    exact Set.disjoint_left.mp hAB hzA.2 hzB.2
  · obtain ⟨U, W, hU, hW, hxU, hyW, hUW⟩ := t2_separation hp
    have hproj : Continuous (proj : SlitLineBundle V → K) :=
      (FiberBundle.continuous_proj ℝ V).comp continuous_toTotalSpace
    exact ⟨proj ⁻¹' U, proj ⁻¹' W, hU.preimage hproj, hW.preimage hproj, hxU, hyW,
      hUW.preimage proj⟩

/-- `SlitLineBundle V` is boundaryless whenever `K` is boundaryless. -/
instance instBoundarylessManifold [BoundarylessManifold IK K] :
    BoundarylessManifold (IK.prod 𝓘(ℝ, ℝ)) (SlitLineBundle V) where
  isInteriorPoint' x := by
    change extChartAt (IK.prod 𝓘(ℝ, ℝ)) x x ∈ interior (range (IK.prod 𝓘(ℝ, ℝ)))
    rw [(isLocalHomeomorph_toTotalSpace (V := V)).extChartAt_chartedSpaceComap_apply,
      ModelWithCorners.range_prod, interior_prod_eq]
    simp only [modelWithCornersSelf_coe, range_id, interior_univ]
    refine ⟨?_, mem_univ _⟩
    have hpt : (extChartAt (IK.prod 𝓘(ℝ, ℝ)) x.toTotalSpace x.toTotalSpace).1 =
        extChartAt IK x.proj x.proj := by
      rw [FiberBundle.extChartAt, PartialEquiv.trans_apply, PartialEquiv.prod_coe]
      exact congrArg (extChartAt IK x.proj)
        (Trivialization.coe_fst' _ (mem_baseSet_trivializationAt ℝ V x.proj))
    rw [hpt]
    exact BoundarylessManifold.isInteriorPoint (I := IK) (x := x.proj)

/-- Smoothness of `toTotalSpace : SlitLineBundle V → TotalSpace ℝ V`. -/
theorem contMDiff_toTotalSpace :
    ContMDiff (IK.prod 𝓘(ℝ, ℝ)) (IK.prod 𝓘(ℝ, ℝ)) ∞
      (toTotalSpace : SlitLineBundle V → TotalSpace ℝ V) :=
  (isLocalHomeomorph_toTotalSpace (V := V)).contMDiff_chartedSpaceComap

/-- Smoothness of `SlitLineBundle.proj : SlitLineBundle V → K`. -/
theorem contMDiff_proj :
    ContMDiff (IK.prod 𝓘(ℝ, ℝ)) IK ∞ (proj : SlitLineBundle V → K) :=
  (Bundle.contMDiff_proj V).comp contMDiff_toTotalSpace

/-- Characterization of `ContMDiffAt` into `SlitLineBundle V`: a map `f : M → SlitLineBundle V`
is smooth at `z₀` iff `toTotalSpace ∘ f` is smooth at `z₀`. -/
theorem contMDiffAt_iff
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M]
    {f : M → SlitLineBundle V} {z₀ : M} :
    ContMDiffAt IM (IK.prod 𝓘(ℝ, ℝ)) ∞ f z₀ ↔
      ContMDiffAt IM (IK.prod 𝓘(ℝ, ℝ)) ∞ (toTotalSpace ∘ f) z₀ := by
  rw [(isLocalHomeomorph_toTotalSpace (V := V)).contMDiffAt_chartedSpaceComap_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  exact isInducing_toTotalSpace.continuousAt_iff.mpr h.continuousAt

/-- Fiberwise coordinate characterization of `ContMDiffAt` into `SlitLineBundle V`. -/
theorem contMDiffAt_iff_coords
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M]
    {f : M → SlitLineBundle V} {z₀ : M} :
    ContMDiffAt IM (IK.prod 𝓘(ℝ, ℝ)) ∞ f z₀ ↔
      ContMDiffAt IM IK ∞ (fun z ↦ (f z).proj) z₀ ∧
        ContMDiffAt IM 𝓘(ℝ, ℝ) ∞
          (fun z ↦ (trivializationAt ℝ V (f z₀).proj (f z).toTotalSpace).2) z₀ := by
  rw [contMDiffAt_iff, Bundle.contMDiffAt_totalSpace_iff]
  rfl

end TopologyAndManifold

/-! ### Smooth free `ℝˣ`-action on `SlitLineBundle V` -/

section UnitsActionAlg

variable {K : Type*} {V : K → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]

/-- Fiberwise scalar multiplication by `ℝˣ` on `SlitLineBundle V`. -/
instance instSMulUnits : SMul ℝˣ (SlitLineBundle V) where
  smul s x := ⟨⟨x.proj, (s : ℝ) • x.fiber⟩, smul_ne_zero (Units.ne_zero s) x.ne_zero⟩

@[simp] theorem smul_toTotalSpace (s : ℝˣ) (x : SlitLineBundle V) :
    (s • x).toTotalSpace = ⟨x.proj, (s : ℝ) • x.fiber⟩ := by rfl

@[simp] theorem smul_proj (s : ℝˣ) (x : SlitLineBundle V) :
    (s • x).proj = x.proj := by rfl

@[simp] theorem smul_fiber (s : ℝˣ) (x : SlitLineBundle V) :
    (s • x).fiber = (s : ℝ) • x.fiber := by rfl

/-- Left `MulAction` of `ℝˣ` on `SlitLineBundle V`. -/
instance instMulActionUnits : MulAction ℝˣ (SlitLineBundle V) where
  one_smul x := by
    apply SlitLineBundle.ext
    cases x with
    | mk z hz =>
      cases z with
      | mk k v =>
        exact TotalSpace.ext rfl (by simp)
  mul_smul s₁ s₂ x := by
    apply SlitLineBundle.ext
    cases x with
    | mk z hz =>
      cases z with
      | mk k v =>
        exact TotalSpace.ext rfl (by simp [mul_smul])

end UnitsActionAlg

section UnitsActionSmooth

variable {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [TopologicalSpace K] [ChartedSpace HK K]
  {V : K → Type*} [TopologicalSpace (TotalSpace ℝ V)] [∀ k, TopologicalSpace (V k)]
  [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
  [FiberBundle ℝ V] [VectorBundle ℝ ℝ V]

/-- Joint smoothness of the `ℝˣ`-action on `SlitLineBundle V`. -/
instance instContMDiffSMulUnits :
    ContMDiffSMul 𝓘(ℝ, ℝ) (IK.prod 𝓘(ℝ, ℝ)) ∞ ℝˣ (SlitLineBundle V) where
  contMDiff_smul p₀ := by
    rw [contMDiffAt_iff_coords]
    refine ⟨?_, ?_⟩
    · change ContMDiffAt (𝓘(ℝ, ℝ).prod (IK.prod 𝓘(ℝ, ℝ))) IK ∞
        (fun p : ℝˣ × SlitLineBundle V ↦ p.2.proj) p₀
      exact (contMDiff_proj (IK := IK) (V := V)).contMDiffAt.comp p₀ contMDiffAt_snd
    · let e₀ := trivializationAt ℝ V p₀.2.proj
      have hbase : p₀.2.proj ∈ e₀.baseSet := mem_baseSet_trivializationAt ℝ V p₀.2.proj
      have hnbhd : (fun p : ℝˣ × SlitLineBundle V ↦ p.2.proj) ⁻¹' e₀.baseSet ∈ 𝓝 p₀ :=
        (e₀.open_baseSet.preimage
          ((FiberBundle.continuous_proj ℝ V).comp continuous_toTotalSpace)).preimage
          continuous_snd |>.mem_nhds hbase
      have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (IK.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝˣ × SlitLineBundle V ↦ (p.1 : ℝ)) p₀ :=
        Units.contMDiff_val.contMDiffAt.comp p₀ contMDiffAt_fst
      have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (IK.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝˣ × SlitLineBundle V ↦ (e₀ p.2.toTotalSpace).2) p₀ := by
        have hid := (contMDiff_toTotalSpace (IK := IK) (V := V) p₀.2)
        rw [Bundle.contMDiffAt_totalSpace_iff] at hid
        exact hid.2.comp p₀ contMDiffAt_snd
      refine (h1.mul h2).congr_of_eventuallyEq ?_
      filter_upwards [hnbhd] with p hp
      change (e₀ ⟨p.2.proj, (p.1 : ℝ) • p.2.fiber⟩).2 = (p.1 : ℝ) * (e₀ p.2.toTotalSpace).2
      have hlin := (e₀.linear ℝ hp).map_smul (p.1 : ℝ) p.2.fiber
      simpa only [smul_eq_mul] using hlin

/-- Smoothness of constant scaling `x ↦ s • x` on `SlitLineBundle V`. -/
instance instContMDiffConstSMulUnits :
    ContMDiffConstSMul (IK.prod 𝓘(ℝ, ℝ)) ∞ ℝˣ (SlitLineBundle V) where
  contMDiff_const_smul s :=
    (contMDiff_smul (I := 𝓘(ℝ, ℝ)) (I' := IK.prod 𝓘(ℝ, ℝ)) (n := ∞)).comp
      ((contMDiff_const (c := s)).prodMk contMDiff_id)

end UnitsActionSmooth

end SlitLineBundle

/-! ### Principal `ℝˣ`-quotient `SlitLineBundle V → K` -/

section SlitPrincipalQuotient

variable {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] (IK : ModelWithCorners ℝ EK HK)
  [TopologicalSpace K] [ChartedSpace HK K]
  (V : K → Type*) [TopologicalSpace (TotalSpace ℝ V)] [∀ k, TopologicalSpace (V k)]
  [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
  [FiberBundle ℝ V] [VectorBundle ℝ ℝ V] [ContMDiffVectorBundle ∞ ℝ V IK]

/-- Auxiliary lemma: `Units.val ∘ f` smooth at `z₀` implies `f : M → ℝˣ` smooth at `z₀`. -/
private theorem contMDiffAt_units_of_val
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M]
    {f : M → ℝˣ} {z₀ : M}
    (hf : ContMDiffAt IM 𝓘(ℝ, ℝ) ∞ (fun z ↦ (f z : ℝ)) z₀) :
    ContMDiffAt IM 𝓘(ℝ, ℝ) ∞ f z₀ := by
  have hsymm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (Units.isOpenEmbedding_val.toOpenPartialHomeomorph (Units.val : ℝˣ → ℝ)).symm
      (f z₀ : ℝ) :=
    (contMDiffOn_isOpenEmbedding_symm Units.isOpenEmbedding_val).contMDiffAt
      (Units.isOpenEmbedding_val.isOpen_range.mem_nhds (mem_range_self (f z₀)))
  refine (hsymm.comp z₀ hf).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
  exact (Units.isOpenEmbedding_val.toOpenPartialHomeomorph_left_inv (x := f z)).symm

/-- Local coordinate change smoothness: for a trivialization `e` of `V` in the atlas, the map
`k ↦ ⟨k, e.symmₗ ℝ k 1⟩ : K → TotalSpace ℝ V` is smooth on `e.baseSet`. -/
private theorem contMDiffOn_mk_symmₗ_one
    (e : Trivialization ℝ (π ℝ V)) [MemTrivializationAtlas e] :
    ContMDiffOn IK (IK.prod 𝓘(ℝ, ℝ)) ∞
      (fun k ↦ (⟨k, e.symmₗ ℝ k 1⟩ : TotalSpace ℝ V)) e.baseSet := by
  intro k₁ hk₁
  apply ContMDiffAt.contMDiffWithinAt
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  let e₁ := trivializationAt ℝ V k₁
  have hk₁_e₁ : k₁ ∈ e₁.baseSet := mem_baseSet_trivializationAt ℝ V k₁
  have hnbhd : e.baseSet ∩ e₁.baseSet ∈ 𝓝 k₁ :=
    (e.open_baseSet.inter e₁.open_baseSet).mem_nhds ⟨hk₁, hk₁_e₁⟩
  have hcc : ContMDiffAt IK 𝓘(ℝ, ℝ →L[ℝ] ℝ) ∞
      (fun k ↦ (e.coordChangeL ℝ e₁ k : ℝ →L[ℝ] ℝ)) k₁ :=
    (contMDiffOn_coordChangeL (IB := IK) e e₁).contMDiffAt hnbhd
  have heval : ContMDiffAt IK 𝓘(ℝ, ℝ) ∞ (fun k ↦ (e.coordChangeL ℝ e₁ k : ℝ →L[ℝ] ℝ) 1) k₁ :=
    hcc.clm_apply (contMDiffAt_const (c := (1 : ℝ)))
  refine heval.congr_of_eventuallyEq ?_
  filter_upwards [hnbhd] with k hk
  have h1 := e.coordChangeL_apply (R := ℝ) e₁ hk (1 : ℝ)
  rw [Trivialization.symmₗ_apply e hk.1]
  exact h1.symm

/-- For any trivialization `e` in the atlas, `z ↦ (e z).2` is smooth on `π ℝ V ⁻¹' e.baseSet`. -/
private theorem contMDiffOn_trivialization_snd
    (e : Trivialization ℝ (π ℝ V)) [MemTrivializationAtlas e] :
    ContMDiffOn (IK.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : TotalSpace ℝ V ↦ (e z).2) (π ℝ V ⁻¹' e.baseSet) := by
  intro z₀ hz₀
  apply ContMDiffAt.contMDiffWithinAt
  let e₀ := trivializationAt ℝ V z₀.proj
  have hz₀_e₀ : z₀.proj ∈ e₀.baseSet := mem_baseSet_trivializationAt ℝ V z₀.proj
  have hnbhd : π ℝ V ⁻¹' (e₀.baseSet ∩ e.baseSet) ∈ 𝓝 z₀ :=
    ((e₀.open_baseSet.inter e.open_baseSet).preimage
      (FiberBundle.continuous_proj ℝ V)).mem_nhds ⟨hz₀_e₀, hz₀⟩
  have hcc : ContMDiffAt (IK.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ →L[ℝ] ℝ) ∞
      (fun z : TotalSpace ℝ V ↦ (e₀.coordChangeL ℝ e z.proj : ℝ →L[ℝ] ℝ)) z₀ :=
    ((contMDiffOn_coordChangeL (IB := IK) e₀ e).contMDiffAt
      ((e₀.open_baseSet.inter e.open_baseSet).mem_nhds ⟨hz₀_e₀, hz₀⟩)).comp z₀
      (Bundle.contMDiffAt_proj V)
  have hfst : ContMDiffAt (IK.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : TotalSpace ℝ V ↦ (e₀ z).2) z₀ := by
    have hid : ContMDiffAt (IK.prod 𝓘(ℝ, ℝ)) (IK.prod 𝓘(ℝ, ℝ)) ∞ id z₀ := contMDiffAt_id
    rw [Bundle.contMDiffAt_totalSpace_iff] at hid
    exact hid.2
  refine (hcc.clm_apply hfst).congr_of_eventuallyEq ?_
  filter_upwards [hnbhd] with z hz
  have h1 := e₀.coordChangeL_apply (R := ℝ) e hz (e₀ z).2
  rw [e₀.symm_apply_apply_mk hz.1 z.snd] at h1
  exact h1.symm

/-- **Converse principal `ℝˣ`-bundle**: for any smooth real line bundle `V → K`, the slit line
bundle `SlitLineBundle V → K` is a smooth principal `ℝˣ`-quotient. -/
def slitLineBundleQuotient :
    SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ (IK.prod 𝓘(ℝ, ℝ)) (SlitLineBundle V) IK K where
  proj := SlitLineBundle.proj
  contMDiff_proj := SlitLineBundle.contMDiff_proj
  surjective_proj k :=
    let e := trivializationAt ℝ V k
    have hk : k ∈ e.baseSet := mem_baseSet_trivializationAt ℝ V k
    ⟨⟨⟨k, e.symmₗ ℝ k 1⟩, symmₗ_one_ne_zero e hk⟩, rfl⟩
  proj_smul _ _ := rfl
  exists_smul_eq {x y} hxy := by
    let e := trivializationAt ℝ V x.proj
    have hx_base : x.proj ∈ e.baseSet := mem_baseSet_trivializationAt ℝ V x.proj
    have hy_base : y.proj ∈ e.baseSet := hxy ▸ hx_base
    have ha : (e x.toTotalSpace).2 ≠ 0 := (triv_snd_ne_zero_iff e hx_base).mpr x.ne_zero
    have hb : (e y.toTotalSpace).2 ≠ 0 := (triv_snd_ne_zero_iff e hy_base).mpr y.ne_zero
    let s : ℝˣ := Units.mk0 ((e y.toTotalSpace).2 * (e x.toTotalSpace).2⁻¹)
      (mul_ne_zero hb (inv_ne_zero ha))
    refine ⟨s, SlitLineBundle.ext ?_⟩
    have hsx_src : (s • x).toTotalSpace ∈ e.source := e.mem_source.mpr hx_base
    have hy_src : y.toTotalSpace ∈ e.source := e.mem_source.mpr hy_base
    apply e.injOn hsx_src hy_src
    apply Prod.ext
    · change (e (s • x).toTotalSpace).1 = (e y.toTotalSpace).1
      rw [e.coe_fst hsx_src, e.coe_fst hy_src]
      exact hxy
    · change (e ⟨x.proj, (s : ℝ) • x.fiber⟩).2 = (e y.toTotalSpace).2
      rw [(e.linear ℝ hx_base).map_smul (s : ℝ) x.fiber]
      simp only [s, Units.val_mk0, smul_eq_mul]
      field_simp [ha]
  smul_injective {s₁ s₂ x} h := by
    have hval : (s₁ : ℝ) • x.fiber = (s₂ : ℝ) • x.fiber := by
      have hts := congrArg SlitLineBundle.toTotalSpace h
      simpa only [SlitLineBundle.smul_toTotalSpace, TotalSpace.mk.injEq, heq_eq_eq, true_and]
        using hts
    have hsub : ((s₁ : ℝ) - (s₂ : ℝ)) • x.fiber = 0 := by
      rw [sub_smul, hval, sub_self]
    exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right x.ne_zero))
  exists_local_section k₀ := by
    classical
    let e := trivializationAt ℝ V k₀
    have : MemTrivializationAtlas e := inferInstance
    let σ : K → SlitLineBundle V := fun k ↦
      if hk : k ∈ e.baseSet then ⟨⟨k, e.symmₗ ℝ k 1⟩, symmₗ_one_ne_zero e hk⟩
      else ⟨⟨k, (trivializationAt ℝ V k).symmₗ ℝ k 1⟩,
        symmₗ_one_ne_zero _ (mem_baseSet_trivializationAt ℝ V k)⟩
    let τ : SlitLineBundle V → ℝˣ := fun x ↦
      if h : (e x.toTotalSpace).2 ≠ 0 then Units.mk0 (e x.toTotalSpace).2 h else 1
    refine ⟨e.baseSet, σ, e.open_baseSet, mem_baseSet_trivializationAt ℝ V k₀, ?_, ?_, τ, ?_, ?_⟩
    · intro k₁ hk₁
      apply ContMDiffAt.contMDiffWithinAt
      rw [SlitLineBundle.contMDiffAt_iff]
      have hnbhd : e.baseSet ∈ 𝓝 k₁ := e.open_baseSet.mem_nhds hk₁
      refine ((contMDiffOn_mk_symmₗ_one IK V e).contMDiffAt hnbhd).congr_of_eventuallyEq ?_
      filter_upwards [hnbhd] with k hk
      change (σ k).toTotalSpace = ⟨k, e.symmₗ ℝ k 1⟩
      simp [σ, hk]
    · intro k hk
      simp [σ, hk]
    · intro x₀ hx₀
      apply ContMDiffAt.contMDiffWithinAt
      apply contMDiffAt_units_of_val
      have hnbhd : SlitLineBundle.proj ⁻¹' e.baseSet ∈ 𝓝 x₀ :=
        (e.open_baseSet.preimage
          ((FiberBundle.continuous_proj ℝ V).comp SlitLineBundle.continuous_toTotalSpace)).mem_nhds
          hx₀
      have hsmooth : ContMDiffAt (IK.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun x : SlitLineBundle V ↦ (e x.toTotalSpace).2) x₀ :=
        ((contMDiffOn_trivialization_snd IK V e).contMDiffAt
          ((e.open_baseSet.preimage (FiberBundle.continuous_proj ℝ V)).mem_nhds hx₀)).comp x₀
          (SlitLineBundle.contMDiff_toTotalSpace x₀)
      refine hsmooth.congr_of_eventuallyEq ?_
      filter_upwards [hnbhd] with x hx
      have hne : (e x.toTotalSpace).2 ≠ 0 := (triv_snd_ne_zero_iff e hx).mpr x.ne_zero
      simp [τ, hne]
    · intro x hx
      have hne : (e x.toTotalSpace).2 ≠ 0 := (triv_snd_ne_zero_iff e hx).mpr x.ne_zero
      have hσ_eq : σ x.proj = ⟨⟨x.proj, e.symmₗ ℝ x.proj 1⟩, symmₗ_one_ne_zero e hx⟩ := by
        simp [σ, hx]
      have hτ_eq : τ x = Units.mk0 (e x.toTotalSpace).2 hne := by
        simp [τ, hne]
      apply SlitLineBundle.ext
      rw [hσ_eq, hτ_eq]
      have hsrc₁ : (Units.mk0 (e x.toTotalSpace).2 hne •
          (⟨⟨x.proj, e.symmₗ ℝ x.proj 1⟩, symmₗ_one_ne_zero e hx⟩ : SlitLineBundle V)).toTotalSpace
          ∈ e.source := e.mem_source.mpr hx
      have hsrc₂ : x.toTotalSpace ∈ e.source := e.mem_source.mpr hx
      apply e.injOn hsrc₁ hsrc₂
      apply Prod.ext
      · change (e _).1 = (e x.toTotalSpace).1
        rw [e.coe_fst hsrc₁, e.coe_fst hsrc₂]
        rfl
      · change (e ⟨x.proj, (e x.toTotalSpace).2 • e.symmₗ ℝ x.proj 1⟩).2 = (e x.toTotalSpace).2
        rw [(e.linear ℝ hx).map_smul (e x.toTotalSpace).2 (e.symmₗ ℝ x.proj 1),
          triv_snd_symmₗ e hx 1, smul_eq_mul, mul_one]

@[simp] theorem slitLineBundleQuotient_proj (x : SlitLineBundle V) :
    (slitLineBundleQuotient IK V).proj x = x.proj := by rfl

end SlitPrincipalQuotient

/-! ### Forward correspondence `P ≃ₘ L \ 0_L` -/

namespace SmoothPrincipalQuotient

section PrincipalToSlit

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  [TopologicalSpace P] [ChartedSpace HP P]
  {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [TopologicalSpace K] [ChartedSpace HK K]
  [MulAction ℝˣ P] [ContMDiffSMul 𝓘(ℝ, ℝ) IP ∞ ℝˣ P]

/-- Auxiliary evaluation lemma when `χ.toMonoidHom = MonoidHom.id ℝˣ`. -/
private theorem eval_eq_val_of_id (χ : SmoothRealCharacter 𝓘(ℝ, ℝ) ℝˣ)
    (hχ : χ.toMonoidHom = MonoidHom.id ℝˣ) (s : ℝˣ) : χ.eval s = (s : ℝ) := by
  rw [SmoothRealCharacter.eval_def, hχ, MonoidHom.id_apply]

omit [ContMDiffSMul 𝓘(ℝ, ℝ) IP ∞ ℝˣ P] in
/-- Auxiliary nonvanishing of the canonical chart coordinate of
`z : SlitLineBundle (q.AssociatedLine χ)`. -/
private theorem slitAssociated_coord_ne_zero
    (q : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ IP P IK K)
    (χ : SmoothRealCharacter 𝓘(ℝ, ℝ) ℝˣ) (z : SlitLineBundle (q.AssociatedLine χ)) :
    (((q.associatedLineCore χ).localTriv z.proj) z.toTotalSpace).2 ≠ 0 := by
  have hk : z.proj ∈ ((q.associatedLineCore χ).localTriv z.proj).baseSet := by
    rw [q.baseSet_localTriv_associatedLineCore]; exact q.mem_trivOpen_self z.proj
  exact (triv_snd_ne_zero_iff ((q.associatedLineCore χ).localTriv z.proj) hk).mpr z.ne_zero

/-- **Forward correspondence (`P ≃ₘ L \ 0_L`)**: for a smooth principal `ℝˣ`-quotient `q : P → K`
and identity character `χ`, the map `x ↦ [x, 1]` is an `ℝˣ`-equivariant diffeomorphism from `P`
onto `SlitLineBundle (q.AssociatedLine χ)` covering `q.proj`. -/
def principalToSlitDiffeomorph
    (q : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ IP P IK K)
    (χ : SmoothRealCharacter 𝓘(ℝ, ℝ) ℝˣ) (hχ : χ.toMonoidHom = MonoidHom.id ℝˣ) :
    P ≃ₘ⟮IP, IK.prod 𝓘(ℝ, ℝ)⟯ SlitLineBundle (q.AssociatedLine χ) where
  toFun x := ⟨⟨q.proj x, q.associatedLineMk χ x 1⟩, q.associatedLineMk_one_ne_zero χ x⟩
  invFun z :=
    Units.mk0 (((q.associatedLineCore χ).localTriv z.proj) z.toTotalSpace).2
      (q.slitAssociated_coord_ne_zero χ z) • q.localSection z.proj z.proj
  left_inv x := by
    have hx : q.proj x ∈ q.trivOpen (q.proj x) := q.mem_trivOpen_self (q.proj x)
    have hcoord :
        (((q.associatedLineCore χ).localTriv (q.proj x))
          ⟨q.proj x, q.associatedLineMk χ x 1⟩).2 = (q.localCoord (q.proj x) x : ℝ) := by
      rw [q.associatedLineCore_localTriv_mk χ hx 1, mul_one, eval_eq_val_of_id χ hχ]
    let z : SlitLineBundle (q.AssociatedLine χ) :=
      ⟨⟨q.proj x, q.associatedLineMk χ x 1⟩, q.associatedLineMk_one_ne_zero χ x⟩
    have hu :
        Units.mk0 (((q.associatedLineCore χ).localTriv z.proj) z.toTotalSpace).2
          (q.slitAssociated_coord_ne_zero χ z) = q.localCoord (q.proj x) x :=
      Units.ext hcoord
    change Units.mk0 (((q.associatedLineCore χ).localTriv z.proj) z.toTotalSpace).2
        (q.slitAssociated_coord_ne_zero χ z) • q.localSection (q.proj x) (q.proj x) = x
    rw [hu, q.localCoord_smul_localSection (q.proj x) hx]
  right_inv z := by
    let k := z.proj
    have hk : k ∈ q.trivOpen k := q.mem_trivOpen_self k
    let u : ℝˣ := Units.mk0 (((q.associatedLineCore χ).localTriv k) z.toTotalSpace).2
      (q.slitAssociated_coord_ne_zero χ z)
    let x : P := u • q.localSection k k
    have hproj : q.proj x = k := by
      simp only [x, q.proj_smul, q.proj_localSection hk]
    have hx_mem : q.proj x ∈ q.trivOpen k := hproj ▸ hk
    apply SlitLineBundle.ext
    let e := (q.associatedLineCore χ).localTriv k
    have he_base₁ : q.proj x ∈ e.baseSet := by
      rw [q.baseSet_localTriv_associatedLineCore]; exact hx_mem
    have he_base₂ : k ∈ e.baseSet := by
      rw [q.baseSet_localTriv_associatedLineCore]; exact hk
    have he_src₁ : (⟨q.proj x, q.associatedLineMk χ x 1⟩ : TotalSpace ℝ (q.AssociatedLine χ)) ∈
        e.source := e.mem_source.mpr he_base₁
    have he_src₂ : z.toTotalSpace ∈ e.source := e.mem_source.mpr he_base₂
    apply e.injOn he_src₁ he_src₂
    apply Prod.ext
    · change (e ⟨q.proj x, q.associatedLineMk χ x 1⟩).1 = (e z.toTotalSpace).1
      rw [e.coe_fst he_src₁, e.coe_fst he_src₂]
      exact hproj
    · change (e ⟨q.proj x, q.associatedLineMk χ x 1⟩).2 = (e z.toTotalSpace).2
      rw [q.associatedLineCore_localTriv_mk χ hx_mem 1, mul_one, eval_eq_val_of_id χ hχ]
      have hsec_mem : q.proj (q.localSection k k) ∈ q.trivOpen k := by
        rw [q.proj_localSection hk]; exact hk
      rw [q.localCoord_smul k u hsec_mem, q.localCoord_localSection k hk, mul_one]
      rfl
  contMDiff_toFun x₀ := by
    rw [SlitLineBundle.contMDiffAt_iff_coords]
    refine ⟨q.contMDiff_proj x₀, ?_⟩
    let i := q.proj x₀
    have hi : i ∈ q.trivOpen i := q.mem_trivOpen_self i
    have hU : q.proj ⁻¹' q.trivOpen i ∈ 𝓝 x₀ :=
      ((q.isOpen_trivOpen i).preimage q.contMDiff_proj.continuous).mem_nhds hi
    have hsmooth : ContMDiffAt IP 𝓘(ℝ, ℝ) ∞ (fun x ↦ χ.eval (q.localCoord i x)) x₀ :=
      ((χ.contMDiff_val (q.localCoord i x₀)).comp x₀
        ((q.contMDiffOn_localCoord i).contMDiffAt hU)).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ SmoothRealCharacter.eval_def χ _)
    refine hsmooth.congr_of_eventuallyEq ?_
    filter_upwards [hU] with x hx
    change (trivializationAt ℝ (q.AssociatedLine χ) i ⟨q.proj x, q.associatedLineMk χ x 1⟩).2 =
      χ.eval (q.localCoord i x)
    rw [q.trivializationAt_associatedLine, q.associatedLineCore_localTriv_mk χ hx 1, mul_one]
  contMDiff_invFun z₀ := by
    let k₀ := z₀.proj
    have hk₀ : k₀ ∈ q.trivOpen k₀ := q.mem_trivOpen_self k₀
    have hU : SlitLineBundle.proj ⁻¹' q.trivOpen k₀ ∈ 𝓝 z₀ :=
      ((q.isOpen_trivOpen k₀).preimage
        ((FiberBundle.continuous_proj ℝ (q.AssociatedLine χ)).comp
          SlitLineBundle.continuous_toTotalSpace)).mem_nhds hk₀
    let e₀ := (q.associatedLineCore χ).localTriv k₀
    let u₀ : SlitLineBundle (q.AssociatedLine χ) → ℝˣ := fun z ↦
      if h : (e₀ z.toTotalSpace).2 ≠ 0 then Units.mk0 (e₀ z.toTotalSpace).2 h else 1
    have hu₀_smooth : ContMDiffAt (IK.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ u₀ z₀ := by
      apply contMDiffAt_units_of_val
      have hcoord_smooth : ContMDiffAt (IK.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun z : SlitLineBundle (q.AssociatedLine χ) ↦ (e₀ z.toTotalSpace).2) z₀ := by
        have hts := (SlitLineBundle.contMDiff_toTotalSpace (IK := IK) (V := q.AssociatedLine χ) z₀)
        rw [Bundle.contMDiffAt_totalSpace_iff] at hts
        simpa only [q.trivializationAt_associatedLine] using hts.2
      refine hcoord_smooth.congr_of_eventuallyEq ?_
      filter_upwards [hU] with z hz
      have hne : (e₀ z.toTotalSpace).2 ≠ 0 := by
        have hmul := q.localTriv_associatedLineCore_eq_mul χ k₀ z.proj z.fiber
        change (e₀ ⟨z.proj, z.fiber⟩).2 = _ at hmul
        rw [hmul]
        exact mul_ne_zero (inv_ne_zero (χ.eval_ne_zero _)) (q.slitAssociated_coord_ne_zero χ z)
      simp [u₀, hne]
    have hsec_smooth : ContMDiffAt (IK.prod 𝓘(ℝ, ℝ)) IP ∞
        (fun z : SlitLineBundle (q.AssociatedLine χ) ↦ q.localSection k₀ z.proj) z₀ :=
      ((q.contMDiffOn_localSection k₀).contMDiffAt
        ((q.isOpen_trivOpen k₀).mem_nhds hk₀)).comp z₀ (SlitLineBundle.contMDiff_proj z₀)
    have hprod_smooth : ContMDiffAt (IK.prod 𝓘(ℝ, ℝ)) IP ∞
        (fun z : SlitLineBundle (q.AssociatedLine χ) ↦ u₀ z • q.localSection k₀ z.proj) z₀ :=
      (contMDiff_smul (I := 𝓘(ℝ, ℝ)) (I' := IP) (n := ∞)).contMDiffAt.comp z₀
        (hu₀_smooth.prodMk hsec_smooth)
    refine hprod_smooth.congr_of_eventuallyEq ?_
    filter_upwards [hU] with z hz
    have hne : (e₀ z.toTotalSpace).2 ≠ 0 := by
      have hmul := q.localTriv_associatedLineCore_eq_mul χ k₀ z.proj z.fiber
      change (e₀ ⟨z.proj, z.fiber⟩).2 = _ at hmul
      rw [hmul]
      exact mul_ne_zero (inv_ne_zero (χ.eval_ne_zero _)) (q.slitAssociated_coord_ne_zero χ z)
    let u_z : ℝˣ := Units.mk0 (((q.associatedLineCore χ).localTriv z.proj) z.toTotalSpace).2
      (q.slitAssociated_coord_ne_zero χ z)
    have hu_eq : u₀ z = u_z * q.transition k₀ z.proj z.proj := by
      apply Units.ext
      have hu₀_val : (u₀ z : ℝ) = (e₀ z.toTotalSpace).2 := by simp [u₀, hne]
      rw [hu₀_val, Units.val_mul]
      have hmul := q.localTriv_associatedLineCore_eq_mul χ k₀ z.proj z.fiber
      change (e₀ z.toTotalSpace).2 =
          (χ.eval (q.transition z.proj k₀ z.proj))⁻¹ *
            (((q.associatedLineCore χ).localTriv z.proj) z.toTotalSpace).2 at hmul
      rw [hmul, q.transition_symm hz (q.mem_trivOpen_self z.proj),
        SmoothRealCharacter.eval_inv, inv_inv, eval_eq_val_of_id χ hχ, mul_comm]
      rfl
    change u_z • q.localSection z.proj z.proj = u₀ z • q.localSection k₀ z.proj
    rw [hu_eq, mul_smul, q.transition_smul_localSection hz (q.mem_trivOpen_self z.proj)]

/-- Pointwise formula for `principalToSlitDiffeomorph`: it sends `x : P` to the nonzero fiber
element `⟨q.proj x, q.associatedLineMk χ x 1⟩`. -/
theorem principalToSlitDiffeomorph_apply
    (q : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ IP P IK K)
    (χ : SmoothRealCharacter 𝓘(ℝ, ℝ) ℝˣ) (hχ : χ.toMonoidHom = MonoidHom.id ℝˣ) (x : P) :
    q.principalToSlitDiffeomorph χ hχ x =
      ⟨⟨q.proj x, q.associatedLineMk χ x 1⟩, q.associatedLineMk_one_ne_zero χ x⟩ := by rfl

/-- `principalToSlitDiffeomorph` covers the base identity (`proj (f x) = q.proj x`). -/
@[simp] theorem principalToSlitDiffeomorph_proj
    (q : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ IP P IK K)
    (χ : SmoothRealCharacter 𝓘(ℝ, ℝ) ℝˣ) (hχ : χ.toMonoidHom = MonoidHom.id ℝˣ) (x : P) :
    (q.principalToSlitDiffeomorph χ hχ x).proj = q.proj x := by rfl

/-- `principalToSlitDiffeomorph` is `ℝˣ`-equivariant: `f (s • x) = s • f x`. -/
@[simp] theorem principalToSlitDiffeomorph_smul
    (q : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ IP P IK K)
    (χ : SmoothRealCharacter 𝓘(ℝ, ℝ) ℝˣ) (hχ : χ.toMonoidHom = MonoidHom.id ℝˣ)
    (s : ℝˣ) (x : P) :
    q.principalToSlitDiffeomorph χ hχ (s • x) = s • q.principalToSlitDiffeomorph χ hχ x := by
  apply SlitLineBundle.ext
  let k := q.proj x
  have hk : k ∈ q.trivOpen k := q.mem_trivOpen_self k
  have hsx : q.proj (s • x) ∈ q.trivOpen k := by rw [q.proj_smul]; exact hk
  let e := (q.associatedLineCore χ).localTriv k
  have hbase₁ : q.proj (s • x) ∈ e.baseSet := by
    rw [q.baseSet_localTriv_associatedLineCore]; exact hsx
  have hbase₂ : k ∈ e.baseSet := by
    rw [q.baseSet_localTriv_associatedLineCore]; exact hk
  have h1 : (⟨q.proj (s • x), q.associatedLineMk χ (s • x) 1⟩ : TotalSpace ℝ (q.AssociatedLine χ))
      ∈ e.source := e.mem_source.mpr hbase₁
  have h2 : (⟨q.proj x, (s : ℝ) • q.associatedLineMk χ x 1⟩ : TotalSpace ℝ (q.AssociatedLine χ))
      ∈ e.source := e.mem_source.mpr hbase₂
  apply e.injOn h1 h2
  apply Prod.ext
  · change (e ⟨q.proj (s • x), q.associatedLineMk χ (s • x) 1⟩).1 =
      (e ⟨q.proj x, (s : ℝ) • q.associatedLineMk χ x 1⟩).1
    rw [e.coe_fst h1, e.coe_fst h2, q.proj_smul]
  · change (e ⟨q.proj (s • x), q.associatedLineMk χ (s • x) 1⟩).2 =
      (e ⟨q.proj x, (s : ℝ) • q.associatedLineMk χ x 1⟩).2
    rw [q.associatedLineCore_localTriv_mk χ hsx 1, q.localCoord_smul k s hk,
      SmoothRealCharacter.eval_mul, eval_eq_val_of_id χ hχ,
      (e.linear ℝ hbase₂).map_smul (s : ℝ) (q.associatedLineMk χ x 1),
      q.associatedLineCore_localTriv_mk χ hk 1, smul_eq_mul]
    ring

end PrincipalToSlit

end SmoothPrincipalQuotient

/-! ### Converse correspondence `((L \ 0_L) × ℝ) / ℝˣ ≅ L` -/

section SlitAssociatedLineEquiv

variable {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] (IK : ModelWithCorners ℝ EK HK)
  [TopologicalSpace K] [ChartedSpace HK K]
  (V : K → Type*) [TopologicalSpace (TotalSpace ℝ V)] [∀ k, TopologicalSpace (V k)]
  [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
  [FiberBundle ℝ V] [VectorBundle ℝ ℝ V] [ContMDiffVectorBundle ∞ ℝ V IK]

omit [TopologicalSpace K] [TopologicalSpace (TotalSpace ℝ V)] [∀ k, TopologicalSpace (V k)]
  [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)] [FiberBundle ℝ V] [VectorBundle ℝ ℝ V] in
private theorem mk_cast_snd_slit {z : TotalSpace ℝ V} {k : K} (h : z.proj = k) :
    (⟨k, h ▸ z.snd⟩ : TotalSpace ℝ V) = z := by
  cases z with
  | mk k' v =>
    dsimp only at h
    subst h
    rfl

/-- Auxiliary nonzero fiber vector in `V k` obtained from the chosen local section of
`slitLineBundleQuotient IK V` at `k`. -/
private def slitSectionFiber (k : K) : V k :=
  ((slitLineBundleQuotient IK V).proj_localSection
    ((slitLineBundleQuotient IK V).mem_trivOpen_self k)) ▸
    ((slitLineBundleQuotient IK V).localSection k k).fiber

private theorem mk_slitSectionFiber (k : K) :
    (⟨k, slitSectionFiber IK V k⟩ : TotalSpace ℝ V) =
      ((slitLineBundleQuotient IK V).localSection k k).toTotalSpace :=
  mk_cast_snd_slit V ((slitLineBundleQuotient IK V).proj_localSection
    ((slitLineBundleQuotient IK V).mem_trivOpen_self k))

private theorem slitSectionFiber_ne_zero (k : K) : slitSectionFiber IK V k ≠ 0 := by
  intro h0
  have hmk := mk_slitSectionFiber IK V k
  rw [h0] at hmk
  cases hsec : ((slitLineBundleQuotient IK V).localSection k k).toTotalSpace with
  | mk k' v =>
    rw [hsec] at hmk
    have hk' : k = k' := (TotalSpace.mk.inj hmk).1
    subst hk'
    have hv : (0 : V k) = v := eq_of_heq (TotalSpace.mk.inj hmk).2
    have hne := ((slitLineBundleQuotient IK V).localSection k k).ne_zero
    rw [hsec] at hne
    exact hne hv.symm

/-- Fiberwise linear equivalence between `((L \ 0_L) × ℝ) / ℝˣ` and `V` at `k : K`,
characterized by `[x, t] ↦ t • x.fiber`. -/
def slitFiberEquiv (k : K) :
    (slitLineBundleQuotient IK V).AssociatedLine unitsChar k ≃ₗ[ℝ] V k :=
  let q := slitLineBundleQuotient IK V
  let eL := (q.associatedLineCore unitsChar).localTriv k
  let eV := trivializationAt ℝ V k
  have hk : k ∈ eL.baseSet := by
    rw [q.baseSet_localTriv_associatedLineCore]; exact q.mem_trivOpen_self k
  have hkV : k ∈ eV.baseSet := mem_baseSet_trivializationAt ℝ V k
  let c : ℝ := (eV ⟨k, slitSectionFiber IK V k⟩).2
  have hc : c ≠ 0 := (triv_snd_ne_zero_iff eV hkV).mpr (slitSectionFiber_ne_zero IK V k)
  { toFun := fun w ↦ (eL.linearMapAt ℝ k w) • slitSectionFiber IK V k
    invFun := fun v ↦ eL.symmₗ ℝ k ((eV.linearMapAt ℝ k v) * c⁻¹)
    map_add' := fun w₁ w₂ ↦ by rw [map_add, add_smul]
    map_smul' := fun r w ↦ by rw [map_smul, RingHom.id_apply, smul_eq_mul, mul_smul]
    left_inv := fun w ↦ by
      dsimp only
      have h1 : eV.linearMapAt ℝ k ((eL.linearMapAt ℝ k w) • slitSectionFiber IK V k) =
          (eL.linearMapAt ℝ k w) * c := by
        rw [map_smul, smul_eq_mul, Trivialization.coe_linearMapAt_of_mem (R := ℝ) eV hkV]
      rw [h1, mul_assoc, mul_inv_cancel₀ hc, mul_one, eL.symmₗ_linearMapAt (R := ℝ) hk w]
    right_inv := fun v ↦ by
      dsimp only
      rw [eL.linearMapAt_symmₗ (R := ℝ) hk]
      apply triv_eq_of_snd_eq eV hkV
      rw [(eV.linear ℝ hkV).map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
      exact congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) eV hkV) v }

/-- Explicit formula for `slitFiberEquiv` on an arbitrary class `[x, t]`:
`slitFiberEquiv IK V x.proj [x, t] = t • x.fiber`. -/
@[simp] theorem slitFiberEquiv_associatedLineMk (x : SlitLineBundle V) (t : ℝ) :
    slitFiberEquiv IK V x.proj ((slitLineBundleQuotient IK V).associatedLineMk unitsChar x t) =
      t • x.fiber := by
  let q := slitLineBundleQuotient IK V
  let k := x.proj
  have hk : k ∈ q.trivOpen k := q.mem_trivOpen_self k
  have hk_base : k ∈ ((q.associatedLineCore unitsChar).localTriv k).baseSet := by
    rw [q.baseSet_localTriv_associatedLineCore]; exact hk
  have hcoord : ((q.associatedLineCore unitsChar).localTriv k).linearMapAt ℝ k
      (q.associatedLineMk unitsChar x t) = (q.localCoord k x : ℝ) * t := by
    have hlin := congrFun
      (Trivialization.coe_linearMapAt_of_mem (R := ℝ) ((q.associatedLineCore unitsChar).localTriv k)
        hk_base)
      (q.associatedLineMk unitsChar x t)
    have hmk := q.associatedLineCore_localTriv_mk unitsChar hk t
    rw [unitsChar_eval] at hmk
    exact hlin.trans hmk
  change (((q.associatedLineCore unitsChar).localTriv k).linearMapAt ℝ k
      (q.associatedLineMk unitsChar x t)) • slitSectionFiber IK V k = t • x.fiber
  rw [hcoord, mul_comm, mul_smul]
  congr 1
  have hact := congrArg SlitLineBundle.toTotalSpace (q.localCoord_smul_localSection k hk)
  change (⟨(q.localSection k k).proj,
      (q.localCoord k x : ℝ) • (q.localSection k k).fiber⟩ : TotalSpace ℝ V) = x.toTotalSpace
    at hact
  have hmk : (⟨k, (q.localCoord k x : ℝ) • slitSectionFiber IK V k⟩ : TotalSpace ℝ V) =
      x.toTotalSpace := by
    have hbase := mk_slitSectionFiber IK V k
    cases hsec : q.localSection k k with
    | mk z hz =>
      cases z with
      | mk k' v =>
        rw [hsec] at hbase hact
        dsimp only [SlitLineBundle.proj, SlitLineBundle.fiber] at hact
        have hk' : k = k' := (TotalSpace.mk.inj hbase).1
        subst hk'
        have hv : slitSectionFiber IK V k = v := eq_of_heq (TotalSpace.mk.inj hbase).2
        rw [hv]
        exact hact
  exact eq_of_heq (TotalSpace.mk.inj hmk).2

/-- Auxiliary local chart formula for `slitFiberEquiv` around `k₀`: in charts `(localTriv k₀)` and
`e₀ = trivializationAt ℝ V k₀`, `slitFiberEquiv k w` has `e₀`-coordinate equal to
`(localTriv k₀ ⟨k, w⟩).2 * (e₀ (localSection k₀ k).toTotalSpace).2`. -/
private theorem trivialization_slitFiberEquiv_eq {k₀ k : K}
    (hk : k ∈ (slitLineBundleQuotient IK V).trivOpen k₀)
    (hkV : k ∈ (trivializationAt ℝ V k₀).baseSet)
    (w : (slitLineBundleQuotient IK V).AssociatedLine unitsChar k) :
    ((trivializationAt ℝ V k₀) ⟨k, slitFiberEquiv IK V k w⟩).2 =
      (((slitLineBundleQuotient IK V).associatedLineCore unitsChar).localTriv k₀ ⟨k, w⟩).2 *
        ((trivializationAt ℝ V k₀)
          ((slitLineBundleQuotient IK V).localSection k₀ k).toTotalSpace).2 := by
  let q := slitLineBundleQuotient IK V
  let e₀ := trivializationAt ℝ V k₀
  have hk_self : k ∈ q.trivOpen k := q.mem_trivOpen_self k
  have hk_base : k ∈ ((q.associatedLineCore unitsChar).localTriv k).baseSet := by
    rw [q.baseSet_localTriv_associatedLineCore]; exact hk_self
  have htr : q.transition k₀ k k • q.localSection k₀ k = q.localSection k k :=
    q.transition_smul_localSection hk hk_self
  have htr_ts := congrArg SlitLineBundle.toTotalSpace htr
  rw [← mk_slitSectionFiber IK V k] at htr_ts
  have he_sec : (e₀ ⟨k, slitSectionFiber IK V k⟩).2 =
      (q.transition k₀ k k : ℝ) * (e₀ (q.localSection k₀ k).toTotalSpace).2 := by
    rw [← htr_ts]
    change (e₀ ⟨(q.localSection k₀ k).proj,
        (q.transition k₀ k k : ℝ) • (q.localSection k₀ k).fiber⟩).2 = _
    have hmem : (q.localSection k₀ k).proj ∈ e₀.baseSet := by
      have hp : (q.localSection k₀ k).proj = k := q.proj_localSection hk
      exact hp.symm ▸ hkV
    rw [(e₀.linear ℝ hmem).map_smul (q.transition k₀ k k : ℝ) (q.localSection k₀ k).fiber,
      smul_eq_mul]
  have ha : (((q.associatedLineCore unitsChar).localTriv k₀) ⟨k, w⟩).2 =
      (q.transition k₀ k k : ℝ) * (((q.associatedLineCore unitsChar).localTriv k) ⟨k, w⟩).2 := by
    rw [q.localTriv_associatedLineCore_eq_mul unitsChar k₀ k w,
      q.transition_symm hk hk_self, SmoothRealCharacter.eval_inv, inv_inv, unitsChar_eval]
  change (e₀ ⟨k, (((q.associatedLineCore unitsChar).localTriv k).linearMapAt ℝ k w) •
      slitSectionFiber IK V k⟩).2 = _
  rw [(e₀.linear ℝ hkV).map_smul _ (slitSectionFiber IK V k),
    Trivialization.coe_linearMapAt_of_mem (R := ℝ) _ hk_base, smul_eq_mul, he_sec, ha]
  ring

/-- Auxiliary smoothness of `k ↦ (e₀ (q.localSection k₀ k).toTotalSpace).2` at `k₀`. -/
private theorem contMDiffAt_slitLocalSection_coord (k₀ : K) :
    ContMDiffAt IK 𝓘(ℝ, ℝ) ∞
      (fun k ↦ ((trivializationAt ℝ V k₀)
        ((slitLineBundleQuotient IK V).localSection k₀ k).toTotalSpace).2) k₀ := by
  let q := slitLineBundleQuotient IK V
  let e₀ := trivializationAt ℝ V k₀
  have : MemTrivializationAtlas e₀ := inferInstance
  have hk₀_triv : k₀ ∈ q.trivOpen k₀ := q.mem_trivOpen_self k₀
  have hk₀_base : k₀ ∈ e₀.baseSet := mem_baseSet_trivializationAt ℝ V k₀
  have hsec_ts : ContMDiffAt IK (IK.prod 𝓘(ℝ, ℝ)) ∞
      (fun k ↦ (q.localSection k₀ k).toTotalSpace) k₀ :=
    (SlitLineBundle.contMDiff_toTotalSpace _).comp k₀
      ((q.contMDiffOn_localSection k₀).contMDiffAt
        ((q.isOpen_trivOpen k₀).mem_nhds hk₀_triv))
  have hproj_mem : (q.localSection k₀ k₀).proj ∈ e₀.baseSet := by
    have hp : (q.localSection k₀ k₀).proj = k₀ := q.proj_localSection hk₀_triv
    exact hp.symm ▸ hk₀_base
  have htriv_smooth : ContMDiffAt (IK.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : TotalSpace ℝ V ↦ (e₀ z).2) (q.localSection k₀ k₀).toTotalSpace :=
    (contMDiffOn_trivialization_snd IK V e₀).contMDiffAt
      ((e₀.open_baseSet.preimage (FiberBundle.continuous_proj ℝ V)).mem_nhds hproj_mem)
  change ContMDiffAt IK 𝓘(ℝ, ℝ) ∞
    ((fun z : TotalSpace ℝ V ↦ (e₀ z).2) ∘ fun k ↦ (q.localSection k₀ k).toTotalSpace) k₀
  exact htriv_smooth.comp k₀ hsec_ts

/-- **Converse line bundle isomorphism (`((L \ 0_L) × ℝ) / ℝˣ ≅ L`)**: for any smooth real line
bundle `V → K`, the associated line bundle of `slitLineBundleQuotient IK V` is smoothly
isomorphic to `V` over `Diffeomorph.refl IK K ∞`, sending `[x, t] ↦ t • x.fiber`. -/
def slitAssociatedLineEquiv :
    SmoothLineBundleEquiv IK ((slitLineBundleQuotient IK V).AssociatedLine unitsChar) IK V where
  baseDiffeomorph := Diffeomorph.refl IK K ∞
  fiberEquiv := slitFiberEquiv IK V
  pullbackSectionEquiv :=
    let q := slitLineBundleQuotient IK V
    { toFun := fun s ↦
        ⟨fun k ↦ (slitFiberEquiv IK V k).symm (s k), by
          intro k₀
          rw [Bundle.contMDiffAt_section_iff]
          let e₀ := trivializationAt ℝ V k₀
          have hk₀ : k₀ ∈ q.trivOpen k₀ ∩ e₀.baseSet :=
            ⟨q.mem_trivOpen_self k₀, mem_baseSet_trivializationAt ℝ V k₀⟩
          have hnbhd : q.trivOpen k₀ ∩ e₀.baseSet ∈ 𝓝 k₀ :=
            ((q.isOpen_trivOpen k₀).inter e₀.open_baseSet).mem_nhds hk₀
          have hs_smooth : ContMDiffAt IK 𝓘(ℝ, ℝ) ∞ (fun k ↦ (e₀ ⟨k, s k⟩).2) k₀ := by
            have h := s.contMDiff k₀
            rw [Bundle.contMDiffAt_section_iff] at h
            exact h
          have hc_smooth : ContMDiffAt IK 𝓘(ℝ, ℝ) ∞
              (fun k ↦ (e₀ (q.localSection k₀ k).toTotalSpace).2) k₀ :=
            contMDiffAt_slitLocalSection_coord IK V k₀
          have hc₀_ne : (e₀ (q.localSection k₀ k₀).toTotalSpace).2 ≠ 0 := by
            have hmem : (q.localSection k₀ k₀).proj ∈ e₀.baseSet := by
              have hp : (q.localSection k₀ k₀).proj = k₀ := q.proj_localSection hk₀.1
              exact hp.symm ▸ hk₀.2
            exact (triv_snd_ne_zero_iff e₀ hmem).mpr (q.localSection k₀ k₀).ne_zero
          have hc_inv : ContMDiffAt IK 𝓘(ℝ, ℝ) ∞
              (fun k ↦ ((e₀ (q.localSection k₀ k).toTotalSpace).2)⁻¹) k₀ :=
            hc_smooth.inv₀ hc₀_ne
          refine (hs_smooth.mul hc_inv).congr_of_eventuallyEq ?_
          filter_upwards [hnbhd] with k hk
          have hc_ne : (e₀ (q.localSection k₀ k).toTotalSpace).2 ≠ 0 := by
            have hmem : (q.localSection k₀ k).proj ∈ e₀.baseSet := by
              have hp : (q.localSection k₀ k).proj = k := q.proj_localSection hk.1
              exact hp.symm ▸ hk.2
            exact (triv_snd_ne_zero_iff e₀ hmem).mpr (q.localSection k₀ k).ne_zero
          have hrel := trivialization_slitFiberEquiv_eq IK V hk.1 hk.2
            ((slitFiberEquiv IK V k).symm (s k))
          rw [(slitFiberEquiv IK V k).apply_symm_apply] at hrel
          change (trivializationAt ℝ (q.AssociatedLine unitsChar) k₀
              ⟨k, (slitFiberEquiv IK V k).symm (s k)⟩).2 =
            (e₀ ⟨k, s k⟩).2 * ((e₀ (q.localSection k₀ k).toTotalSpace).2)⁻¹
          rw [q.trivializationAt_associatedLine, hrel, mul_assoc, mul_inv_cancel₀ hc_ne, mul_one]⟩
      invFun := fun σ ↦
        ⟨fun k ↦ slitFiberEquiv IK V k (σ k), by
          intro k₀
          rw [Bundle.contMDiffAt_section_iff]
          let e₀ := trivializationAt ℝ V k₀
          have hk₀ : k₀ ∈ q.trivOpen k₀ ∩ e₀.baseSet :=
            ⟨q.mem_trivOpen_self k₀, mem_baseSet_trivializationAt ℝ V k₀⟩
          have hnbhd : q.trivOpen k₀ ∩ e₀.baseSet ∈ 𝓝 k₀ :=
            ((q.isOpen_trivOpen k₀).inter e₀.open_baseSet).mem_nhds hk₀
          have hσ_smooth : ContMDiffAt IK 𝓘(ℝ, ℝ) ∞
              (fun k ↦ (((q.associatedLineCore unitsChar).localTriv k₀) ⟨k, σ k⟩).2) k₀ := by
            have h := σ.contMDiff k₀
            rw [Bundle.contMDiffAt_section_iff] at h
            simpa only [q.trivializationAt_associatedLine] using h
          have hc_smooth : ContMDiffAt IK 𝓘(ℝ, ℝ) ∞
              (fun k ↦ (e₀ (q.localSection k₀ k).toTotalSpace).2) k₀ :=
            contMDiffAt_slitLocalSection_coord IK V k₀
          refine (hσ_smooth.mul hc_smooth).congr_of_eventuallyEq ?_
          filter_upwards [hnbhd] with k hk
          exact trivialization_slitFiberEquiv_eq IK V hk.1 hk.2 (σ k)⟩
      left_inv := fun s ↦ ContMDiffSection.ext fun k ↦
        (slitFiberEquiv IK V k).apply_symm_apply (s k)
      right_inv := fun σ ↦ ContMDiffSection.ext fun k ↦
        (slitFiberEquiv IK V k).symm_apply_apply (σ k)
      map_add' := fun s₁ s₂ ↦ ContMDiffSection.ext fun k ↦ map_add (slitFiberEquiv IK V k).symm _ _
      map_smul' := fun c s ↦ ContMDiffSection.ext fun k ↦
        map_smul (slitFiberEquiv IK V k).symm c (s k) }
  pullbackSectionEquiv_apply _ _ := rfl

/-- `slitAssociatedLineEquiv` covers the identity diffeomorphism on `K`. -/
@[simp] theorem slitAssociatedLineEquiv_baseDiffeomorph :
    (slitAssociatedLineEquiv IK V).baseDiffeomorph = Diffeomorph.refl IK K ∞ := by rfl

/-- Forward section isomorphism of `slitAssociatedLineEquiv`: pointwise evaluation applies
`slitFiberEquiv IK V k`. -/
@[simp] theorem slitAssociatedLineEquiv_pullbackSectionEquiv_symm_apply
    (σ : Cₛ^∞⟮IK; ℝ, (slitLineBundleQuotient IK V).AssociatedLine unitsChar⟯) (k : K) :
    (slitAssociatedLineEquiv IK V).pullbackSectionEquiv.symm σ k =
      slitFiberEquiv IK V k (σ k) := by rfl

end SlitAssociatedLineEquiv

end Kirillov
