module

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.Multiobjective.ProperEfficiency
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.Cone.Pointed

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Approximate Proper Efficiency and Benson's Geometric Characterization

This module develops approximate efficiency and approximate proper efficiency for multiobjective
optimization problems, together with radial-conic and closed-conic characterizations:

- **Radial conic hull**: `radialCone D`, closure identification
  `closure_radialCone_eq_projectedCone`, basic cone properties (`subset_radialCone`,
  `zero_mem_radialCone`, `smul_mem_radialCone`, `radialCone_mono`, `convex_radialCone`),
  identification with `PointedCone.hull ℝ D` on nonempty convex sets
  (`radialCone_eq_pointedCone_hull_of_convex`, `projectedCone_eq_closure_pointedCone_of_convex`),
  and closedness criteria (`radialCone_eq_projectedCone_of_isClosed`,
  `isClosed_radialCone_of_isCompact`).
- **Cone preorder and `e`-efficiency**: `ConeLE`, preorder properties (`coneLE_refl`,
  `coneLE_trans`, `coneLE_antisymm_of_isSalient`), approximate efficiency `IsApproxEfficient`,
  subset restriction, and coordinatewise specializations to `ProperCone.nonnegOrthant ι` on
  `EuclideanSpace ℝ ι` (`coneLE_nonnegOrthant_iff`, `isApproxEfficient_nonnegOrthant_iff`,
  `isApproxEfficient_zero_nonnegOrthant_iff`).
- **Radial-cone characterizations of `e`-efficiency**:
  `isApproxEfficient_iff_radialCone_inter_neg_eq_singleton`,
  `radialCone_add_inter_neg_eq_singleton_iff`, and
  `isApproxEfficient_iff_radialCone_add_inter_neg_eq_singleton`.
- **Approximate Geoffrion proper efficiency**: `IsApproxGeoffrionProperlyEfficient`, quotient
  trade-off characterization `isApproxGeoffrionProperlyEfficient_iff_div`, subset restriction,
  exact collapse at `ε = 0` (`isApproxGeoffrionProperlyEfficient_zero_iff`), and trade-off ratio
  unboundedness (`not_isApproxGeoffrionProperlyEfficient_iff`).
- **Closed conic hull invariance and Benson–Geoffrion characterization**:
  `projectedCone_add_inter_neg_eq_singleton_iff` for salient proper cones in finite-dimensional
  normed spaces, general `e`-Benson proper efficiency `IsBensonApproxProperlyEfficient`, its
  specialization to `ProperCone.nonnegOrthant ι`, and the unconditional finite-dimensional
  equivalence `isApproxGeoffrionProperlyEfficient_iff_isBensonApproxProperlyEfficient`.
- **Concrete witnesses on `EuclideanSpace ℝ (Fin 2)`**: a non-degenerate positive witness and a
  half-plane separation witness showing `!₂[0, 0]` is `IsApproxEfficient` for `ε = !₂[1, 0]` yet
  fails both `IsBensonApproxProperlyEfficient` and `IsApproxGeoffrionProperlyEfficient`.

## Main declarations

- `Multiobjective.radialCone`, `Multiobjective.closure_radialCone_eq_projectedCone`,
  `Multiobjective.radialCone_eq_pointedCone_hull_of_convex`,
  `Multiobjective.projectedCone_eq_closure_pointedCone_of_convex`,
  `Multiobjective.radialCone_eq_projectedCone_of_isClosed`.
- `Multiobjective.ConeLE`, `Multiobjective.IsApproxEfficient`,
  `Multiobjective.coneLE_nonnegOrthant_iff`, `Multiobjective.isApproxEfficient_nonnegOrthant_iff`,
  `Multiobjective.isApproxEfficient_zero_nonnegOrthant_iff`.
- `Multiobjective.isApproxEfficient_iff_radialCone_inter_neg_eq_singleton`,
  `Multiobjective.radialCone_add_inter_neg_eq_singleton_iff`,
  `Multiobjective.isApproxEfficient_iff_radialCone_add_inter_neg_eq_singleton`.
- `Multiobjective.IsApproxGeoffrionProperlyEfficient`,
  `Multiobjective.isApproxGeoffrionProperlyEfficient_iff_div`,
  `Multiobjective.isApproxGeoffrionProperlyEfficient_zero_iff`,
  `Multiobjective.not_isApproxGeoffrionProperlyEfficient_iff`.
- `Multiobjective.projectedCone_add_inter_neg_eq_singleton_iff`,
  `Multiobjective.IsBensonApproxProperlyEfficient`,
  `Multiobjective.IsBensonApproxProperlyEfficient.isApproxEfficient`,
  `Multiobjective.isBensonApproxProperlyEfficient_iff_projectedCone_sub_inter_neg_eq_singleton`,
  `Multiobjective.isApproxGeoffrionProperlyEfficient_iff_isBensonApproxProperlyEfficient`,
  `Multiobjective.isBensonApproxProperlyEfficient_zero_nonnegOrthant_iff`.

## References

* Nguyen Thi Thu Huong, *Approximate Proper Efficiency in Vector Optimization via Benson's
  Approach*, arXiv:2312.01428 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Multiobjective

private lemma isSalient_nonnegOrthant (ι : Type*) :
    (ProperCone.nonnegOrthant ι).IsSalient := by
  rw [ProperCone.isSalient_iff]
  intro x hx hnx
  rw [ProperCone.mem_nonnegOrthant_iff] at hx hnx
  exact WithLp.ofLp_injective 2 (funext fun i ↦ le_antisymm (neg_nonneg.mp (hnx i)) (hx i))

private lemma image_sub_add_eq {F : Type*} [AddCommGroup F] (A B : Set F) (c : F) :
    (fun y ↦ y - c) '' (A + B) = ((fun y ↦ y - c) '' A) + B := by
  ext z
  simp only [Set.mem_image, Set.mem_add]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨a - c, ⟨a, ha, rfl⟩, b, hb, by abel⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by abel⟩

/-! ### Radial conic hull -/

section RadialCone

/-- The radial conic hull `{z : E | ∃ t : ℝ, 0 ≤ t ∧ ∃ v ∈ D, z = t • v}` generated by `D`. -/
def radialCone {E : Type*} [SMul ℝ E] (D : Set E) : Set E :=
  {z : E | ∃ t : ℝ, 0 ≤ t ∧ ∃ v ∈ D, z = t • v}

/-- Definitional equality for `Multiobjective.radialCone`. -/
theorem radialCone_def {E : Type*} [SMul ℝ E] (D : Set E) :
    radialCone D = {z : E | ∃ t : ℝ, 0 ≤ t ∧ ∃ v ∈ D, z = t • v} := rfl

/-- Membership characterization for `Multiobjective.radialCone`. -/
theorem mem_radialCone_iff {E : Type*} [SMul ℝ E] {D : Set E} {z : E} :
    z ∈ radialCone D ↔ ∃ t : ℝ, 0 ≤ t ∧ ∃ v ∈ D, z = t • v := Iff.rfl

/-- The topological closure of `radialCone D` equals `projectedCone D`. -/
theorem closure_radialCone_eq_projectedCone {E : Type*} [SMul ℝ E] [TopologicalSpace E]
    (D : Set E) : closure (radialCone D) = projectedCone D := by
  rw [radialCone_def, projectedCone_def]

/-- Every set `D` is contained in its radial conic hull `radialCone D`. -/
theorem subset_radialCone {E : Type*} [MulAction ℝ E] (D : Set E) : D ⊆ radialCone D :=
  fun v hv ↦ mem_radialCone_iff.mpr ⟨1, zero_le_one, v, hv, (one_smul ℝ v).symm⟩

/-- The radial conic hull of any nonempty set contains `0`. -/
theorem zero_mem_radialCone {E : Type*} [AddCommMonoid E] [Module ℝ E] {D : Set E}
    (hD : D.Nonempty) : (0 : E) ∈ radialCone D := by
  obtain ⟨v, hv⟩ := hD
  exact mem_radialCone_iff.mpr ⟨0, le_rfl, v, hv, (zero_smul ℝ v).symm⟩

/-- `radialCone D` is invariant under multiplication by nonnegative scalars. -/
theorem smul_mem_radialCone {E : Type*} [MulAction ℝ E] {D : Set E} {z : E} {c : ℝ}
    (hc : 0 ≤ c) (hz : z ∈ radialCone D) : c • z ∈ radialCone D := by
  obtain ⟨t, ht, v, hv, rfl⟩ := mem_radialCone_iff.mp hz
  exact mem_radialCone_iff.mpr ⟨c * t, mul_nonneg hc ht, v, hv, (mul_smul c t v).symm⟩

/-- Monotonicity of `radialCone` under set inclusion. -/
theorem radialCone_mono {E : Type*} [SMul ℝ E] {D₁ D₂ : Set E} (h : D₁ ⊆ D₂) :
    radialCone D₁ ⊆ radialCone D₂ := fun _ hz ↦ by
  obtain ⟨t, ht, v, hv, rfl⟩ := mem_radialCone_iff.mp hz
  exact mem_radialCone_iff.mpr ⟨t, ht, v, h hv, rfl⟩

/-- The radial conic hull of a convex set is convex. -/
theorem convex_radialCone {E : Type*} [AddCommMonoid E] [Module ℝ E] {D : Set E}
    (hD : Convex ℝ D) : Convex ℝ (radialCone D) := by
  rintro _ hz₁ _ hz₂ a b ha hb _
  obtain ⟨t₁, ht₁, v₁, hv₁, rfl⟩ := mem_radialCone_iff.mp hz₁
  obtain ⟨t₂, ht₂, v₂, hv₂, rfl⟩ := mem_radialCone_iff.mp hz₂
  set s := a * t₁ + b * t₂
  have hs : 0 ≤ s := by positivity
  rcases eq_or_lt_of_le hs with hs0 | hspos
  · have hat₁ : a * t₁ = 0 := by nlinarith
    have hbt₂ : b * t₂ = 0 := by nlinarith
    refine mem_radialCone_iff.mpr ⟨0, le_rfl, v₁, hv₁, ?_⟩
    rw [smul_smul, smul_smul, hat₁, hbt₂, zero_smul, zero_smul, add_zero]
  · have hconv : (a * t₁ / s) • v₁ + (b * t₂ / s) • v₂ ∈ D := by
      refine hD hv₁ hv₂ (by positivity) (by positivity) ?_
      rw [← add_div, div_self hspos.ne']
    refine mem_radialCone_iff.mpr
      ⟨s, hs, (a * t₁ / s) • v₁ + (b * t₂ / s) • v₂, hconv, ?_⟩
    rw [smul_add, smul_smul, smul_smul]
    rw [smul_smul, smul_smul]
    rw [mul_div_cancel₀ _ hspos.ne']
    rw [mul_div_cancel₀ _ hspos.ne']

/-- For a nonempty convex set `D`, `radialCone D` coincides with
`(PointedCone.hull ℝ D : Set E)`. -/
theorem radialCone_eq_pointedCone_hull_of_convex {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {D : Set E} (hD_ne : D.Nonempty) (hD_conv : Convex ℝ D) :
    radialCone D = (PointedCone.hull ℝ D : Set E) := by
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨t, ht, v, hv, rfl⟩ := mem_radialCone_iff.mp hz
    exact (PointedCone.hull ℝ D).smul_mem ht (PointedCone.subset_hull hv)
  · let C : PointedCone ℝ E :=
      { carrier := radialCone D
        zero_mem' := zero_mem_radialCone hD_ne
        add_mem' := fun {x y} hx hy ↦ by
          have hmid := convex_radialCone hD_conv hx hy
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          have htwo := smul_mem_radialCone (by norm_num : (0 : ℝ) ≤ 2) hmid
          simpa [smul_add, smul_smul] using htwo
        smul_mem' := fun c _ hx ↦ smul_mem_radialCone c.val_nonneg hx }
    exact (Submodule.span_le (p := C)).mpr (subset_radialCone D)

/-- For a nonempty convex set `D`, `projectedCone D` equals
`closure (PointedCone.hull ℝ D : Set E)`. -/
theorem projectedCone_eq_closure_pointedCone_of_convex {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] {D : Set E} (hD_ne : D.Nonempty) (hD_conv : Convex ℝ D) :
    projectedCone D = closure (PointedCone.hull ℝ D : Set E) := by
  rw [← closure_radialCone_eq_projectedCone,
    radialCone_eq_pointedCone_hull_of_convex hD_ne hD_conv]

/-- When `radialCone D` is closed, it coincides with `projectedCone D`. -/
theorem radialCone_eq_projectedCone_of_isClosed {E : Type*} [SMul ℝ E] [TopologicalSpace E]
    {D : Set E} (h : IsClosed (radialCone D)) : radialCone D = projectedCone D := by
  rw [← closure_radialCone_eq_projectedCone, h.closure_eq]

private lemma inf_comap_neBot {α β : Type*} {F : Filter α} {G : Filter β} {f : α → β}
    (h : (G ⊓ Filter.map f F).NeBot) : (F ⊓ Filter.comap f G).NeBot := by
  rw [Filter.inf_neBot_iff]
  intro A hA B hB
  obtain ⟨U, hU, hUB⟩ := Filter.mem_comap.mp hB
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hsub : A ⊆ f ⁻¹' Uᶜ := fun x hxA hxU ↦
    Set.eq_empty_iff_forall_notMem.mp hempty x ⟨hxA, hUB hxU⟩
  have hUc : Uᶜ ∈ Filter.map f F := Filter.mem_map.mpr (Filter.mem_of_superset hA hsub)
  obtain ⟨y, hyU, hyUc⟩ := Filter.inf_neBot_iff.mp h hU hUc
  exact hyUc hyU

/-- In a Hausdorff real topological vector space, the radial conic hull of any compact set not
containing `0` is closed. -/
theorem isClosed_radialCone_of_isCompact {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E] [ContinuousSMul ℝ E] {D : Set E}
    (hD_comp : IsCompact D) (h0 : (0 : E) ∉ D) : IsClosed (radialCone D) := by
  rw [← closure_eq_iff_isClosed]
  refine Set.Subset.antisymm (fun z hz ↦ ?_) subset_closure
  let φ : ℝ × E → E := fun p ↦ p.1 • p.2
  have himg : radialCone D = φ '' (Set.Ici (0 : ℝ) ×ˢ D) := by
    ext x
    simp only [mem_radialCone_iff, Set.mem_image, Set.mem_prod, Set.mem_Ici, Prod.exists, φ]
    exact ⟨fun ⟨t, ht, v, hv, hx⟩ ↦ ⟨t, v, ⟨ht, hv⟩, hx.symm⟩,
      fun ⟨t, v, ⟨ht, hv⟩, hx⟩ ↦ ⟨t, ht, v, hv, hx.symm⟩⟩
  rw [himg] at hz
  set G : Filter (ℝ × E) := Filter.comap φ (𝓝 z) ⊓ 𝓟 (Set.Ici (0 : ℝ) ×ˢ D)
  have hne : G.NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro U hU
    obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp hU
    obtain ⟨y, hyV, p, hp, rfl⟩ := mem_closure_iff_nhds.mp hz V hV
    exact ⟨p, hVU hyV, hp⟩
  have hG_princ : G ≤ 𝓟 (Set.Ici (0 : ℝ) ×ˢ D) := inf_le_right
  have hG_snd : Tendsto Prod.snd G (𝓟 D) := by
    rw [tendsto_principal]
    exact hG_princ (fun _ hp ↦ hp.2)
  obtain ⟨v, hvD, hv_cl⟩ := hD_comp.exists_clusterPt hG_snd
  set H : Filter (ℝ × E) := G ⊓ Filter.comap Prod.snd (𝓝 v)
  have hH_ne : H.NeBot := inf_comap_neBot hv_cl.neBot
  have hH_snd : Tendsto Prod.snd H (𝓝 v) := tendsto_comap.mono_left inf_le_right
  have hH_phi : Tendsto φ H (𝓝 z) :=
    tendsto_comap.mono_left (inf_le_left.trans inf_le_left)
  have hH_nonneg : ∀ᶠ p in H, 0 ≤ p.1 :=
    (inf_le_left.trans hG_princ) (fun _ hp ↦ hp.1)
  have hv_ne : v ≠ 0 := fun hv0 ↦ h0 (hv0 ▸ hvD)
  by_cases htop : Tendsto Prod.fst H atTop
  · have hinv : Tendsto (fun p : ℝ × E ↦ (p.1)⁻¹) H (𝓝 0) :=
      tendsto_inv_atTop_zero.comp htop
    have hsmul : Tendsto (fun p : ℝ × E ↦ (p.1)⁻¹ • φ p) H (𝓝 ((0 : ℝ) • z)) :=
      hinv.smul hH_phi
    rw [zero_smul] at hsmul
    have hev : (fun p : ℝ × E ↦ (p.1)⁻¹ • φ p) =ᶠ[H] Prod.snd := by
      filter_upwards [htop.eventually_gt_atTop 0] with p hp
      simp [φ, inv_smul_smul₀ hp.ne']
    exact False.elim (hv_ne (tendsto_nhds_unique hH_snd (hsmul.congr' hev)))
  · rw [tendsto_atTop] at htop
    push Not at htop
    obtain ⟨B, hB⟩ := htop
    have hB_freq : ∃ᶠ p in H, p.1 ∈ Set.Icc (0 : ℝ) B :=
      hB.mp (hH_nonneg.mono fun _ hp1 hp2 ↦ ⟨hp1, hp2.le⟩)
    set H₁ : Filter (ℝ × E) := H ⊓ 𝓟 {q : ℝ × E | q.1 ∈ Set.Icc (0 : ℝ) B}
    have hH₁_ne : H₁.NeBot := by
      rw [Filter.inf_principal_neBot_iff]
      intro U hU
      obtain ⟨p, hp1, hp2⟩ := (hB_freq.and_eventually hU).exists
      exact ⟨p, hp2, hp1⟩
    have hH₁_princ : H₁ ≤ 𝓟 {q : ℝ × E | q.1 ∈ Set.Icc (0 : ℝ) B} := inf_le_right
    have hH₁_icc : Tendsto Prod.fst H₁ (𝓟 (Set.Icc (0 : ℝ) B)) :=
      tendsto_principal.mpr (hH₁_princ fun _ hp ↦ hp)
    obtain ⟨t, ht_icc, ht_cl⟩ := isCompact_Icc.exists_clusterPt hH₁_icc
    set H₂ : Filter (ℝ × E) := H₁ ⊓ Filter.comap Prod.fst (𝓝 t)
    have hH₂_ne : H₂.NeBot := inf_comap_neBot ht_cl.neBot
    have hH₂_fst : Tendsto Prod.fst H₂ (𝓝 t) := tendsto_comap.mono_left inf_le_right
    have hH₂_snd : Tendsto Prod.snd H₂ (𝓝 v) :=
      hH_snd.mono_left (inf_le_left.trans inf_le_left)
    have hH₂_phi : Tendsto φ H₂ (𝓝 z) :=
      hH_phi.mono_left (inf_le_left.trans inf_le_left)
    have hztv : z = t • v := tendsto_nhds_unique hH₂_phi (hH₂_fst.smul hH₂_snd)
    exact mem_radialCone_iff.mpr ⟨t, ht_icc.1, v, hvD, hztv⟩

/-- In a Hausdorff real topological vector space, the radial conic hull of a compact set not
containing `0` equals `projectedCone D`. -/
theorem radialCone_eq_projectedCone_of_isCompact {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E] [ContinuousSMul ℝ E] {D : Set E}
    (hD_comp : IsCompact D) (h0 : (0 : E) ∉ D) : radialCone D = projectedCone D :=
  radialCone_eq_projectedCone_of_isClosed (isClosed_radialCone_of_isCompact hD_comp h0)

end RadialCone

/-! ### Cone preorder and approximate efficiency -/

section ConePreorderAndApproxEfficiency

/-- Cone preorder induced by a proper cone `K`: `ConeLE K y₁ y₂` holds iff `y₂ - y₁ ∈ K`. -/
def ConeLE {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (K : ProperCone ℝ F) (y₁ y₂ : F) : Prop :=
  y₂ - y₁ ∈ K

/-- Definitional equality for `Multiobjective.ConeLE`. -/
theorem coneLE_def {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (K : ProperCone ℝ F) (y₁ y₂ : F) :
    ConeLE K y₁ y₂ = (y₂ - y₁ ∈ K) := rfl

/-- Characterization of `Multiobjective.ConeLE`: `y₂ - y₁ ∈ K`. -/
@[simp, grind =]
theorem coneLE_iff {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {K : ProperCone ℝ F} {y₁ y₂ : F} :
    ConeLE K y₁ y₂ ↔ y₂ - y₁ ∈ K := Iff.rfl

/-- Reflexivity of `ConeLE K`. -/
theorem coneLE_refl {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (K : ProperCone ℝ F) (y : F) : ConeLE K y y := by
  rw [coneLE_iff, sub_self]
  exact K.zero_mem

/-- Transitivity of `ConeLE K`. -/
theorem coneLE_trans {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {K : ProperCone ℝ F} {y₁ y₂ y₃ : F} (h₁₂ : ConeLE K y₁ y₂) (h₂₃ : ConeLE K y₂ y₃) :
    ConeLE K y₁ y₃ := by
  rw [coneLE_iff] at h₁₂ h₂₃ ⊢
  simpa [sub_add_sub_cancel] using K.add_mem h₂₃ h₁₂

/-- Antisymmetry of `ConeLE K` when `K` is salient. -/
theorem coneLE_antisymm_of_isSalient {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {K : ProperCone ℝ F} (hK : K.IsSalient) {y₁ y₂ : F}
    (h₁₂ : ConeLE K y₁ y₂) (h₂₁ : ConeLE K y₂ y₁) : y₁ = y₂ := by
  rw [coneLE_iff] at h₁₂ h₂₁
  have hneg : -(y₂ - y₁) ∈ K := by simpa [neg_sub] using h₂₁
  exact (sub_eq_zero.mp (ProperCone.isSalient_iff.mp hK h₁₂ hneg)).symm

/-- Approximate (`e`-Pareto) efficiency with respect to a proper cone `K`: `xBar ∈ X` and no
feasible `y ∈ X` satisfies `f y ≤_K f xBar - e` with `f y ≠ f xBar - e`. -/
def IsApproxEfficient {U F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (K : ProperCone ℝ F) (X : Set U) (f : U → F) (e : F) (xBar : U) : Prop :=
  xBar ∈ X ∧ ¬ ∃ y ∈ X, ConeLE K (f y) (f xBar - e) ∧ f y ≠ f xBar - e

/-- Definitional equality for `Multiobjective.IsApproxEfficient`. -/
theorem isApproxEfficient_def {U F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (K : ProperCone ℝ F) (X : Set U) (f : U → F) (e : F) (xBar : U) :
    IsApproxEfficient K X f e xBar =
      (xBar ∈ X ∧ ¬ ∃ y ∈ X, ConeLE K (f y) (f xBar - e) ∧ f y ≠ f xBar - e) := rfl

/-- Logical characterization of `Multiobjective.IsApproxEfficient`. -/
theorem isApproxEfficient_iff {U F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {K : ProperCone ℝ F} {X : Set U} {f : U → F} {e : F} {xBar : U} :
    IsApproxEfficient K X f e xBar ↔
      xBar ∈ X ∧ ¬ ∃ y ∈ X, ConeLE K (f y) (f xBar - e) ∧ f y ≠ f xBar - e := Iff.rfl

/-- Feasibility projection for `IsApproxEfficient`. -/
theorem IsApproxEfficient.mem {U F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {K : ProperCone ℝ F} {X : Set U} {f : U → F} {e : F} {xBar : U}
    (h : IsApproxEfficient K X f e xBar) : xBar ∈ X := h.1

/-- Restriction of `IsApproxEfficient` to a subset `X ⊆ Y` containing `xBar`. -/
theorem IsApproxEfficient.of_subset {U F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {K : ProperCone ℝ F} {X Y : Set U} {f : U → F} {e : F} {xBar : U}
    (hY : IsApproxEfficient K Y f e xBar) (hXY : X ⊆ Y) (hx : xBar ∈ X) :
    IsApproxEfficient K X f e xBar := by
  rw [isApproxEfficient_iff] at hY ⊢
  exact ⟨hx, fun ⟨y, hy, hle, hne⟩ ↦ hY.2 ⟨y, hXY hy, hle, hne⟩⟩

/-- Specialization of `ConeLE` to `ProperCone.nonnegOrthant ι` on `EuclideanSpace ℝ ι`. -/
theorem coneLE_nonnegOrthant_iff {ι : Type*} {y₁ y₂ : EuclideanSpace ℝ ι} :
    ConeLE (ProperCone.nonnegOrthant ι) y₁ y₂ ↔ ∀ i, y₁.ofLp i ≤ y₂.ofLp i := by
  rw [coneLE_iff, ProperCone.mem_nonnegOrthant_iff]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, sub_nonneg]

/-- Coordinatewise characterization of `IsApproxEfficient` for `ProperCone.nonnegOrthant ι`. -/
theorem isApproxEfficient_nonnegOrthant_iff {U ι : Type*} {X : Set U}
    {f : U → EuclideanSpace ℝ ι} {e : EuclideanSpace ℝ ι} {xBar : U} :
    IsApproxEfficient (ProperCone.nonnegOrthant ι) X f e xBar ↔
      xBar ∈ X ∧ ¬ ∃ y ∈ X, (∀ i, (f y).ofLp i ≤ (f xBar).ofLp i - e.ofLp i) ∧
        (fun i ↦ (f y).ofLp i) ≠ fun i ↦ (f xBar).ofLp i - e.ofLp i := by
  rw [isApproxEfficient_iff]
  refine and_congr_right fun _ ↦ not_congr <| exists_congr fun y ↦ and_congr_right fun _ ↦
    and_congr (coneLE_nonnegOrthant_iff.trans ?_) ?_
  · simp only [WithLp.ofLp_sub, Pi.sub_apply]
  · refine not_congr ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ WithLp.ofLp_injective 2 (funext ?_)⟩
    · have hi := congr_arg (fun z : EuclideanSpace ℝ ι ↦ z.ofLp i) h
      simpa only [WithLp.ofLp_sub, Pi.sub_apply] using hi
    · intro i
      simpa only [WithLp.ofLp_sub, Pi.sub_apply] using congr_fun h i

/-- At `e = 0`, `IsApproxEfficient (ProperCone.nonnegOrthant ι)` coincides with `IsEfficient`. -/
theorem isApproxEfficient_zero_nonnegOrthant_iff {U ι : Type*} {X : Set U}
    {f : U → EuclideanSpace ℝ ι} {xBar : U} :
    IsApproxEfficient (ProperCone.nonnegOrthant ι) X f 0 xBar ↔
      IsEfficient X (fun u i ↦ (f u).ofLp i) xBar := by
  rw [isApproxEfficient_nonnegOrthant_iff, isEfficient_iff_eq_of_le]
  simp only [WithLp.ofLp_zero, Pi.zero_apply, sub_zero, not_exists, not_and, not_not, Pi.le_def]

end ConePreorderAndApproxEfficiency

/-! ### Radial cone characterizations of approximate efficiency -/

section RadialConeApproxEfficiency

/-- Radial-cone characterization of `e`-efficiency: for `xBar ∈ X`, `xBar` is `e`-efficient iff
the radial conic hull of `(f '' X) - {f xBar - e}` meets `-K` only at `0`. -/
theorem isApproxEfficient_iff_radialCone_inter_neg_eq_singleton {U F : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {K : ProperCone ℝ F} {X : Set U}
    {f : U → F} {e : F} {xBar : U} (hx : xBar ∈ X) :
    IsApproxEfficient K X f e xBar ↔
      radialCone ((fun y ↦ y - (f xBar - e)) '' (f '' X)) ∩ -(K : Set F) = {0} := by
  let D : Set F := (fun y ↦ y - (f xBar - e)) '' (f '' X)
  have hD_ne : D.Nonempty := ⟨f xBar - (f xBar - e), f xBar, ⟨xBar, hx, rfl⟩, rfl⟩
  have h0_mem : (0 : F) ∈ radialCone D ∩ -(K : Set F) :=
    ⟨zero_mem_radialCone hD_ne, Set.mem_neg.mpr ((neg_zero : -(0 : F) = 0).symm ▸ K.zero_mem)⟩
  rw [isApproxEfficient_iff, Set.eq_singleton_iff_unique_mem]
  refine ⟨fun ⟨_, hne⟩ ↦ ⟨h0_mem, fun z ⟨hz_rad, hz_neg⟩ ↦ ?_⟩,
    fun ⟨_, huniq⟩ ↦ ⟨hx, fun ⟨y, hy, hle, hne⟩ ↦ ?_⟩⟩
  · obtain ⟨t, ht, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩ := mem_radialCone_iff.mp hz_rad
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact zero_smul ℝ _
    · have hnegK : t • ((f xBar - e) - f y) ∈ K := by
        simpa [smul_sub, neg_sub] using Set.mem_neg.mp hz_neg
      have hK_mem : (f xBar - e) - f y ∈ K := by
        have hscaled := K.smul_mem hnegK (inv_pos.mpr ht_pos).le
        rwa [inv_smul_smul₀ ht_pos.ne'] at hscaled
      have heq : f y = f xBar - e := by
        by_contra hne_y
        exact hne ⟨y, hy, coneLE_iff.mpr hK_mem, hne_y⟩
      dsimp only
      rw [heq, sub_self, smul_zero]
  · have hz_rad : f y - (f xBar - e) ∈ radialCone D :=
      subset_radialCone D ⟨f y, ⟨y, hy, rfl⟩, rfl⟩
    have hz_neg : f y - (f xBar - e) ∈ -(K : Set F) := by
      rw [Set.mem_neg, neg_sub]
      exact coneLE_iff.mp hle
    exact hne (sub_eq_zero.mp (huniq (f y - (f xBar - e)) ⟨hz_rad, hz_neg⟩))

/-- Adding a salient proper cone `K` to a nonempty set `D` preserves the condition
`radialCone D ∩ -K = {0}`. -/
theorem radialCone_add_inter_neg_eq_singleton_iff {F : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {K : ProperCone ℝ F}
    (hK : K.IsSalient) {D : Set F} (hD : D.Nonempty) :
    radialCone (D + (K : Set F)) ∩ -(K : Set F) = {0} ↔
      radialCone D ∩ -(K : Set F) = {0} := by
  have h0_neg : (0 : F) ∈ -(K : Set F) :=
    Set.mem_neg.mpr ((neg_zero : -(0 : F) = 0).symm ▸ K.zero_mem)
  have hD_sub : D ⊆ D + (K : Set F) := fun d hd ↦
    ⟨d, hd, 0, K.zero_mem, add_zero d⟩
  have h0_rad : (0 : F) ∈ radialCone D := zero_mem_radialCone hD
  have h0_rad_add : (0 : F) ∈ radialCone (D + (K : Set F)) := radialCone_mono hD_sub h0_rad
  constructor
  · intro hadd
    rw [Set.eq_singleton_iff_unique_mem] at hadd ⊢
    exact ⟨⟨h0_rad, h0_neg⟩,
      fun z ⟨hz_rad, hz_neg⟩ ↦ hadd.2 z ⟨radialCone_mono hD_sub hz_rad, hz_neg⟩⟩
  · intro hinter
    rw [Set.eq_singleton_iff_unique_mem] at hinter ⊢
    refine ⟨⟨h0_rad_add, h0_neg⟩, fun z ⟨hz_rad, hz_neg⟩ ↦ ?_⟩
    obtain ⟨t, ht, _, ⟨d, hd, k, hk, rfl⟩, rfl⟩ := mem_radialCone_iff.mp hz_rad
    rw [smul_add]
    have hneg_td : -(t • d) ∈ K := by
      have hsum : (-(t • (d + k))) + t • k ∈ K :=
        K.add_mem (Set.mem_neg.mp hz_neg) (K.smul_mem hk ht)
      have heq : (-(t • (d + k))) + t • k = -(t • d) := by
        rw [smul_add]
        abel
      rwa [heq] at hsum
    have htd_zero : t • d = 0 := hinter.2 (t • d)
      ⟨mem_radialCone_iff.mpr ⟨t, ht, d, hd, rfl⟩, Set.mem_neg.mpr hneg_td⟩
    have hzk : t • d + t • k ∈ K := by
      rw [htd_zero, zero_add]
      exact K.smul_mem hk ht
    have hneg_zk : -(t • d + t • k) ∈ K := by
      rw [← smul_add]
      exact Set.mem_neg.mp hz_neg
    exact ProperCone.isSalient_iff.mp hK hzk hneg_zk

/-- Cone-extended radial-cone characterization of `e`-efficiency for salient `K`. -/
theorem isApproxEfficient_iff_radialCone_add_inter_neg_eq_singleton {U F : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {K : ProperCone ℝ F}
    (hK : K.IsSalient) {X : Set U} {f : U → F} {e : F} {xBar : U} (hx : xBar ∈ X) :
    IsApproxEfficient K X f e xBar ↔
      radialCone ((fun y ↦ y - (f xBar - e)) '' (f '' X + (K : Set F))) ∩ -(K : Set F) = {0} := by
  have hD : ((fun y ↦ y - (f xBar - e)) '' (f '' X)).Nonempty :=
    ⟨f xBar - (f xBar - e), f xBar, ⟨xBar, hx, rfl⟩, rfl⟩
  rw [image_sub_add_eq, radialCone_add_inter_neg_eq_singleton_iff hK hD,
    isApproxEfficient_iff_radialCone_inter_neg_eq_singleton hx]

end RadialConeApproxEfficiency

/-! ### Approximate Geoffrion proper efficiency -/

section ApproxGeoffrion

variable {U ι : Type*}

/-- `xBar` is `ε`-Geoffrion properly efficient on `X` for `f` if `xBar` is `ε`-efficient and
possesses a uniform trade-off bound `M > 0` between improvement in any criterion `i` beyond `ε i`
and deterioration in some compensating criterion `j` beyond `ε j`. -/
def IsApproxGeoffrionProperlyEfficient (X : Set U) (f : U → ι → ℝ) (ε : ι → ℝ)
    (xBar : U) : Prop :=
  (xBar ∈ X ∧ ¬ ∃ y ∈ X, (∀ i, f y i ≤ f xBar i - ε i) ∧ f y ≠ fun i ↦ f xBar i - ε i) ∧
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ X, ∀ i, f x i < f xBar i - ε i →
      ∃ j, f xBar j - ε j < f x j ∧
        f xBar i - f x i - ε i ≤ M * (f x j - f xBar j + ε j)

/-- Definitional equality for `Multiobjective.IsApproxGeoffrionProperlyEfficient`. -/
theorem isApproxGeoffrionProperlyEfficient_def (X : Set U) (f : U → ι → ℝ) (ε : ι → ℝ)
    (xBar : U) :
    IsApproxGeoffrionProperlyEfficient X f ε xBar =
      ((xBar ∈ X ∧ ¬ ∃ y ∈ X, (∀ i, f y i ≤ f xBar i - ε i) ∧ f y ≠ fun i ↦ f xBar i - ε i) ∧
        ∃ M : ℝ, 0 < M ∧ ∀ x ∈ X, ∀ i, f x i < f xBar i - ε i →
          ∃ j, f xBar j - ε j < f x j ∧
            f xBar i - f x i - ε i ≤ M * (f x j - f xBar j + ε j)) := rfl

/-- Logical characterization of `Multiobjective.IsApproxGeoffrionProperlyEfficient`. -/
theorem isApproxGeoffrionProperlyEfficient_iff {X : Set U} {f : U → ι → ℝ} {ε : ι → ℝ}
    {xBar : U} :
    IsApproxGeoffrionProperlyEfficient X f ε xBar ↔
      (xBar ∈ X ∧ ¬ ∃ y ∈ X, (∀ i, f y i ≤ f xBar i - ε i) ∧ f y ≠ fun i ↦ f xBar i - ε i) ∧
        ∃ M : ℝ, 0 < M ∧ ∀ x ∈ X, ∀ i, f x i < f xBar i - ε i →
          ∃ j, f xBar j - ε j < f x j ∧
            f xBar i - f x i - ε i ≤ M * (f x j - f xBar j + ε j) := Iff.rfl

/-- Quotient trade-off ratio characterization of `IsApproxGeoffrionProperlyEfficient`. -/
theorem isApproxGeoffrionProperlyEfficient_iff_div {X : Set U} {f : U → ι → ℝ} {ε : ι → ℝ}
    {xBar : U} :
    IsApproxGeoffrionProperlyEfficient X f ε xBar ↔
      (xBar ∈ X ∧ ¬ ∃ y ∈ X, (∀ i, f y i ≤ f xBar i - ε i) ∧ f y ≠ fun i ↦ f xBar i - ε i) ∧
        ∃ M : ℝ, 0 < M ∧ ∀ x ∈ X, ∀ i, f x i < f xBar i - ε i →
          ∃ j, f xBar j - ε j < f x j ∧
            (f xBar i - f x i - ε i) / (f x j - f xBar j + ε j) ≤ M := by
  rw [isApproxGeoffrionProperlyEfficient_iff]
  refine and_congr_right fun _ ↦ exists_congr fun M ↦ and_congr_right fun _ ↦
    forall₂_congr fun x _ ↦ forall₂_congr fun i _ ↦ exists_congr fun j ↦
      and_congr_right fun hj ↦ ?_
  rw [div_le_iff₀ (by linarith : 0 < f x j - f xBar j + ε j)]

/-- Feasibility projection for `IsApproxGeoffrionProperlyEfficient`. -/
theorem IsApproxGeoffrionProperlyEfficient.mem {X : Set U} {f : U → ι → ℝ} {ε : ι → ℝ}
    {xBar : U} (h : IsApproxGeoffrionProperlyEfficient X f ε xBar) : xBar ∈ X := h.1.1

/-- Restriction of `IsApproxGeoffrionProperlyEfficient` to a subset `X ⊆ Y` containing `xBar`. -/
theorem IsApproxGeoffrionProperlyEfficient.of_subset {X Y : Set U} {f : U → ι → ℝ} {ε : ι → ℝ}
    {xBar : U} (hY : IsApproxGeoffrionProperlyEfficient Y f ε xBar) (hXY : X ⊆ Y)
    (hx : xBar ∈ X) : IsApproxGeoffrionProperlyEfficient X f ε xBar := by
  rw [isApproxGeoffrionProperlyEfficient_iff] at hY ⊢
  obtain ⟨⟨_, hne⟩, M, hM, hbound⟩ := hY
  exact ⟨⟨hx, fun ⟨y, hy, hle, hne'⟩ ↦ hne ⟨y, hXY hy, hle, hne'⟩⟩,
    M, hM, fun x hx' i hi ↦ hbound x (hXY hx') i hi⟩

/-- At `ε = 0`, `IsApproxGeoffrionProperlyEfficient` coincides with `IsGeoffrionProperlyEfficient`.
-/
theorem isApproxGeoffrionProperlyEfficient_zero_iff {X : Set U} {f : U → ι → ℝ} {xBar : U} :
    IsApproxGeoffrionProperlyEfficient X f 0 xBar ↔ IsGeoffrionProperlyEfficient X f xBar := by
  rw [isApproxGeoffrionProperlyEfficient_iff, isGeoffrionProperlyEfficient_iff,
    isEfficient_iff_eq_of_le]
  simp only [Pi.zero_apply, sub_zero, add_zero, not_exists, not_and, not_not, Pi.le_def]

private theorem isApproxGeoffrionProperlyEfficient_iff_of_mem {X : Set U} {f : U → ι → ℝ}
    {ε : ι → ℝ} {xBar : U} (hx : xBar ∈ X) :
    IsApproxGeoffrionProperlyEfficient X f ε xBar ↔
      ∃ M : ℝ, 0 < M ∧ ∀ x ∈ X, ∀ i, f x i < f xBar i - ε i →
        ∃ j, f xBar j - ε j < f x j ∧
          (f xBar i - f x i - ε i) / (f x j - f xBar j + ε j) ≤ M := by
  rw [isApproxGeoffrionProperlyEfficient_iff_div]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨hx, ?_⟩, h⟩⟩
  rintro ⟨y, hy, hle, hne⟩
  have hex : ∃ i, f y i < f xBar i - ε i := by
    by_contra hall
    push Not at hall
    exact hne (funext fun i ↦ le_antisymm (hle i) (hall i))
  obtain ⟨i, hi⟩ := hex
  obtain ⟨_, _, hbound⟩ := h
  obtain ⟨j, hj, _⟩ := hbound y hy i hi
  linarith [hle j]

/-- Trade-off ratio unboundedness characterization of failure of
`IsApproxGeoffrionProperlyEfficient` for feasible points `xBar ∈ X`. -/
theorem not_isApproxGeoffrionProperlyEfficient_iff {X : Set U} {f : U → ι → ℝ}
    {ε : ι → ℝ} {xBar : U} (hx : xBar ∈ X) :
    ¬ IsApproxGeoffrionProperlyEfficient X f ε xBar ↔
      ∀ M : ℝ, 0 < M → ∃ x ∈ X, ∃ i, f x i < f xBar i - ε i ∧
        ∀ j, f xBar j - ε j < f x j →
          M < (f xBar i - f x i - ε i) / (f x j - f xBar j + ε j) := by
  rw [isApproxGeoffrionProperlyEfficient_iff_of_mem hx]
  push Not
  rfl

end ApproxGeoffrion

/-! ### Closed conic hull invariance and Benson–Geoffrion characterization -/

section ClosedConicInvarianceAndEquivalence

/-- In a finite-dimensional real normed space, adding a salient proper cone `K` to a nonempty
set `D` preserves the closed conic intersection condition `projectedCone D ∩ -K = {0}`. -/
theorem projectedCone_add_inter_neg_eq_singleton_iff {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : ProperCone ℝ F} (hK : K.IsSalient) {D : Set F} (hD : D.Nonempty) :
    projectedCone (D + (K : Set F)) ∩ -(K : Set F) = {0} ↔
      projectedCone D ∩ -(K : Set F) = {0} := by
  have h0_neg : (0 : F) ∈ -(K : Set F) :=
    Set.mem_neg.mpr ((neg_zero : -(0 : F) = 0).symm ▸ K.zero_mem)
  have hD_sub : D ⊆ D + (K : Set F) := fun d hd ↦
    ⟨d, hd, 0, K.zero_mem, add_zero d⟩
  have h0_proj : (0 : F) ∈ projectedCone D := zero_mem_projectedCone hD
  have h0_proj_add : (0 : F) ∈ projectedCone (D + (K : Set F)) := projectedCone_mono hD_sub h0_proj
  constructor
  · intro hadd
    rw [Set.eq_singleton_iff_unique_mem] at hadd ⊢
    exact ⟨⟨h0_proj, h0_neg⟩, fun z ⟨hz_proj, hz_neg⟩ ↦
      hadd.2 z ⟨projectedCone_mono hD_sub hz_proj, hz_neg⟩⟩
  · intro hinter
    rw [Set.eq_singleton_iff_unique_mem] at hinter ⊢
    refine ⟨⟨h0_proj_add, h0_neg⟩, fun z ⟨hz_proj, hz_neg⟩ ↦ ?_⟩
    rw [← closure_radialCone_eq_projectedCone] at hz_proj
    obtain ⟨w, hw_mem, hw_lim⟩ := mem_closure_iff_seq_limit.mp hz_proj
    have hex : ∀ n : ℕ, ∃ t : ℝ, 0 ≤ t ∧ ∃ d ∈ D, ∃ k ∈ (K : Set F),
        w n = t • (d + k) := fun n ↦ by
      obtain ⟨t, ht, _, ⟨d, hd, k, hk, rfl⟩, hw_eq⟩ := mem_radialCone_iff.mp (hw_mem n)
      exact ⟨t, ht, d, hd, k, hk, hw_eq⟩
    choose t ht d hd k hk hw_eq using hex
    let u : ℕ → F := fun n ↦ t n • d n
    let v : ℕ → F := fun n ↦ t n • k n
    have hu_rad : ∀ n, u n ∈ radialCone D := fun n ↦
      mem_radialCone_iff.mpr ⟨t n, ht n, d n, hd n, rfl⟩
    have hv_K : ∀ n, v n ∈ K := fun n ↦ K.smul_mem (hk n) (ht n)
    have hw_uv : ∀ n, w n = u n + v n := fun n ↦ by rw [hw_eq n, smul_add]
    let r : ℕ → ℝ := fun n ↦ max 1 ‖u n‖
    have hr_one : ∀ n, 1 ≤ r n := fun n ↦ le_max_left 1 ‖u n‖
    have hr_pos : ∀ n, 0 < r n := fun n ↦ lt_of_lt_of_le zero_lt_one (hr_one n)
    have hr_inv_nonneg : ∀ n, 0 ≤ (r n)⁻¹ := fun n ↦ inv_nonneg.mpr (hr_pos n).le
    have hr_inv_le_one : ∀ n, (r n)⁻¹ ≤ 1 := fun n ↦ inv_le_one_of_one_le₀ (hr_one n)
    have hu_ball : ∀ n, (r n)⁻¹ • u n ∈ Metric.closedBall (0 : F) 1 := fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (hr_inv_nonneg n)]
      calc (r n)⁻¹ * ‖u n‖ ≤ (r n)⁻¹ * r n :=
            mul_le_mul_of_nonneg_left (le_max_right 1 ‖u n‖) (hr_inv_nonneg n)
        _ = 1 := inv_mul_cancel₀ (hr_pos n).ne'
    obtain ⟨uHat, _, φ₁, hφ₁_mono, hu_lim⟩ :=
      (isCompact_closedBall (0 : F) 1).tendsto_subseq hu_ball
    have hr_icc : ∀ m, (r (φ₁ m))⁻¹ ∈ Set.Icc (0 : ℝ) 1 := fun m ↦
      ⟨hr_inv_nonneg (φ₁ m), hr_inv_le_one (φ₁ m)⟩
    obtain ⟨α, hα_mem, φ₂, hφ₂_mono, hα_lim⟩ := isCompact_Icc.tendsto_subseq hr_icc
    let φ : ℕ → ℕ := φ₁ ∘ φ₂
    have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
    have hu_sub : Tendsto (fun m ↦ (r (φ m))⁻¹ • u (φ m)) atTop (𝓝 uHat) :=
      hu_lim.comp hφ₂_mono.tendsto_atTop
    have hw_sub : Tendsto (fun m ↦ w (φ m)) atTop (𝓝 z) :=
      hw_lim.comp hφ_mono.tendsto_atTop
    have huHat_proj : uHat ∈ projectedCone D := by
      refine (isClosed_projectedCone D).mem_of_tendsto hu_sub (Eventually.of_forall fun m ↦ ?_)
      rw [← closure_radialCone_eq_projectedCone]
      exact subset_closure (smul_mem_radialCone (hr_inv_nonneg (φ m)) (hu_rad (φ m)))
    have hv_lim : Tendsto (fun m ↦ (r (φ m))⁻¹ • v (φ m)) atTop (𝓝 (α • z - uHat)) := by
      have heq : (fun m ↦ (r (φ m))⁻¹ • v (φ m)) =
          fun m ↦ (r (φ m))⁻¹ • w (φ m) - (r (φ m))⁻¹ • u (φ m) := by
        ext m
        rw [hw_uv (φ m), smul_add, add_sub_cancel_left]
      rw [heq]
      exact (hα_lim.smul hw_sub).sub hu_sub
    have hsub_K : α • z - uHat ∈ K := K.isClosed.mem_of_tendsto hv_lim
      (Eventually.of_forall fun m ↦ K.smul_mem (hv_K (φ m)) (hr_inv_nonneg (φ m)))
    have hnegz : -z ∈ K := Set.mem_neg.mp hz_neg
    have hneg_uHat : -uHat ∈ K := by
      have hsum := K.add_mem (K.smul_mem hnegz hα_mem.1) hsub_K
      have heq : α • (-z) + (α • z - uHat) = -uHat := by
        rw [smul_neg]
        abel
      rwa [heq] at hsum
    have huHat0 : uHat = 0 := hinter.2 uHat ⟨huHat_proj, Set.mem_neg.mpr hneg_uHat⟩
    have hαz : α • z ∈ K := by simpa only [huHat0, sub_zero] using hsub_K
    rcases lt_or_eq_of_le hα_mem.1 with hα_pos | hα_zero
    · have hzK : z ∈ K := by
        have hscaled := K.smul_mem hαz (inv_pos.mpr hα_pos).le
        rwa [inv_smul_smul₀ hα_pos.ne'] at hscaled
      exact ProperCone.isSalient_iff.mp hK hzK hnegz
    · have hr_lt : ∀ᶠ m in atTop, (r (φ m))⁻¹ < 1 := by
        have hα0 : Tendsto (fun m ↦ (r (φ m))⁻¹) atTop (𝓝 0) := by
          rw [← hα_zero] at hα_lim
          exact hα_lim
        exact hα0.eventually (Iio_mem_nhds zero_lt_one)
      have hev_norm : ∀ᶠ m in atTop, ‖(r (φ m))⁻¹ • u (φ m)‖ = 1 := by
        filter_upwards [hr_lt] with m hm
        have hgt : 1 < r (φ m) := by
          by_contra hle
          push Not at hle
          have h1 : (r (φ m))⁻¹ * r (φ m) ≤ (r (φ m))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hle (hr_inv_nonneg (φ m))
          rw [inv_mul_cancel₀ (hr_pos (φ m)).ne', mul_one] at h1
          linarith
        have hru : r (φ m) = ‖u (φ m)‖ := by
          dsimp [r] at hgt ⊢
          exact max_eq_right (le_of_not_ge fun hle ↦ not_lt_of_ge (max_le le_rfl hle) hgt)
        rw [norm_smul, Real.norm_of_nonneg (hr_inv_nonneg (φ m)), ← hru,
          inv_mul_cancel₀ (hr_pos (φ m)).ne']
      have hev_small : ∀ᶠ m in atTop, ‖(r (φ m))⁻¹ • u (φ m)‖ < 1 / 2 := by
        have hnorm0 : Tendsto (fun m ↦ ‖(r (φ m))⁻¹ • u (φ m)‖) atTop (𝓝 0) := by
          simpa only [huHat0, norm_zero] using hu_sub.norm
        exact hnorm0.eventually (Iio_mem_nhds (by norm_num))
      obtain ⟨m, hm1, hm2⟩ := (hev_norm.and hev_small).exists
      linarith

/-- Forward direction of the Benson–Geoffrion characterization for approximate proper efficiency:
`ε`-Geoffrion proper efficiency implies Benson's closed-conic-hull intersection condition. -/
theorem projectedCone_inter_neg_eq_singleton_of_isApproxGeoffrionProperlyEfficient
    {U ι : Type*} [Finite ι] {X : Set U} {f : U → EuclideanSpace ℝ ι}
    {ε : EuclideanSpace ℝ ι} {xBar : U}
    (hG : IsApproxGeoffrionProperlyEfficient X (fun u i ↦ (f u).ofLp i) ε.ofLp xBar) :
    projectedCone ((fun y ↦ y - (f xBar - ε)) ''
        (f '' X + (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)))) ∩
      -(ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) = {0} := by
  let _ := Fintype.ofFinite ι
  obtain ⟨⟨hx, _⟩, M, hM, hbound⟩ := isApproxGeoffrionProperlyEfficient_iff.mp hG
  let K : ProperCone ℝ (EuclideanSpace ℝ ι) := ProperCone.nonnegOrthant ι
  let D : Set (EuclideanSpace ℝ ι) :=
    (fun y ↦ y - (f xBar - ε)) '' (f '' X + (K : Set (EuclideanSpace ℝ ι)))
  have hD_ne : D.Nonempty :=
    ⟨f xBar - (f xBar - ε), f xBar + 0,
      ⟨f xBar, ⟨xBar, hx, rfl⟩, 0, K.zero_mem, rfl⟩, by rw [add_zero]⟩
  have h0_mem : (0 : EuclideanSpace ℝ ι) ∈ projectedCone D ∩ -(K : Set (EuclideanSpace ℝ ι)) :=
    ⟨zero_mem_projectedCone hD_ne,
      Set.mem_neg.mpr ((neg_zero : -(0 : EuclideanSpace ℝ ι) = 0).symm ▸ K.zero_mem)⟩
  rw [Set.eq_singleton_iff_unique_mem]
  refine ⟨h0_mem, fun z ⟨hz_proj, hz_neg⟩ ↦ ?_⟩
  have hz_le : ∀ r, z.ofLp r ≤ 0 := by
    have hmem := ProperCone.mem_nonnegOrthant_iff.mp (Set.mem_neg.mp hz_neg)
    intro r
    simpa only [WithLp.ofLp_neg, Pi.neg_apply, neg_nonneg] using hmem r
  by_contra hz0
  have hex : ∃ i, z.ofLp i < 0 := by
    by_contra hall
    push Not at hall
    exact hz0 (WithLp.ofLp_injective 2 (funext fun r ↦ le_antisymm (hz_le r) (hall r)))
  obtain ⟨i, hi⟩ := hex
  let δ : ℝ := (-z.ofLp i) / (1 + M)
  have hδ : 0 < δ := div_pos (neg_pos.mpr hi) (by linarith)
  have hδ_eq : (1 + M) * δ = -z.ofLp i := mul_div_cancel₀ (-z.ofLp i) (by linarith)
  have hδ_lt : δ < -z.ofLp i := by nlinarith
  rw [← closure_radialCone_eq_projectedCone] at hz_proj
  obtain ⟨w, hw_rad, hdist⟩ := Metric.mem_closure_iff.mp hz_proj δ hδ
  have hw_lt : ∀ r, w.ofLp r < z.ofLp r + δ := fun r ↦ by
    have hnorm : |z.ofLp r - w.ofLp r| < δ := by
      have h1 : ‖(z - w).ofLp r‖ ≤ ‖z - w‖ := PiLp.norm_apply_le (z - w) r
      rw [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at h1
      exact h1.trans_lt hdist
    linarith [(abs_lt.mp hnorm).1]
  obtain ⟨t, ht, _, ⟨_, ⟨_, ⟨x, hx_mem, rfl⟩, k, hk, rfl⟩, rfl⟩, rfl⟩ :=
    mem_radialCone_iff.mp hw_rad
  have hk_nonneg : ∀ r, 0 ≤ k.ofLp r := ProperCone.mem_nonnegOrthant_iff.mp hk
  have hwi : t * ((f x).ofLp i + k.ofLp i - ((f xBar).ofLp i - ε.ofLp i)) < 0 := by
    have h1 := hw_lt i
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.smul_apply, Pi.sub_apply,
      Pi.add_apply, smul_eq_mul] at h1
    linarith
  have ht_pos : 0 < t := lt_of_le_of_ne ht fun ht0 ↦ by simp [← ht0] at hwi
  have hx_lt : (f x).ofLp i < (f xBar).ofLp i - ε.ofLp i := by
    have hk_i : 0 ≤ k.ofLp i := hk_nonneg i
    nlinarith
  obtain ⟨j, hj_lt, hratio⟩ := hbound x hx_mem i hx_lt
  have hwj : t * ((f x).ofLp j + k.ofLp j - ((f xBar).ofLp j - ε.ofLp j)) < δ := by
    have h1 := hw_lt j
    have h2 := hz_le j
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.smul_apply, Pi.sub_apply,
      Pi.add_apply, smul_eq_mul] at h1
    linarith
  have hk_i : 0 ≤ k.ofLp i := hk_nonneg i
  have hk_j : 0 ≤ k.ofLp j := hk_nonneg j
  have h1 : t * ((f xBar).ofLp i - ((f x).ofLp i + k.ofLp i) - ε.ofLp i) ≤
      t * ((f xBar).ofLp i - (f x).ofLp i - ε.ofLp i) :=
    mul_le_mul_of_nonneg_left (by linarith) ht
  have h2 : t * ((f xBar).ofLp i - (f x).ofLp i - ε.ofLp i) ≤
      M * (t * ((f x).ofLp j - (f xBar).ofLp j + ε.ofLp j)) := by
    calc t * ((f xBar).ofLp i - (f x).ofLp i - ε.ofLp i)
        ≤ t * (M * ((f x).ofLp j - (f xBar).ofLp j + ε.ofLp j)) :=
          mul_le_mul_of_nonneg_left hratio ht
      _ = M * (t * ((f x).ofLp j - (f xBar).ofLp j + ε.ofLp j)) := by ring
  have h3 : t * ((f x).ofLp j - (f xBar).ofLp j + ε.ofLp j) ≤
      t * ((f x).ofLp j + k.ofLp j - ((f xBar).ofLp j - ε.ofLp j)) :=
    mul_le_mul_of_nonneg_left (by linarith) ht
  have hwi_bound : -(z.ofLp i + δ) <
      t * ((f xBar).ofLp i - ((f x).ofLp i + k.ofLp i) - ε.ofLp i) := by
    have h := hw_lt i
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.smul_apply, Pi.sub_apply,
      Pi.add_apply, smul_eq_mul] at h
    linarith
  nlinarith

/-- Converse direction of the Benson–Geoffrion characterization for approximate proper efficiency:
for `xBar ∈ X`, Benson's closed-conic-hull intersection condition implies `ε`-Geoffrion proper
efficiency. -/
theorem isApproxGeoffrionProperlyEfficient_of_projectedCone_inter_neg_eq_singleton
    {U ι : Type*} [Finite ι] {X : Set U} {f : U → EuclideanSpace ℝ ι}
    {ε : EuclideanSpace ℝ ι} {xBar : U} (hx : xBar ∈ X)
    (hB : projectedCone ((fun y ↦ y - (f xBar - ε)) ''
        (f '' X + (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)))) ∩
      -(ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) = {0}) :
    IsApproxGeoffrionProperlyEfficient X (fun u i ↦ (f u).ofLp i) ε.ofLp xBar := by
  let _ := Fintype.ofFinite ι
  let K : ProperCone ℝ (EuclideanSpace ℝ ι) := ProperCone.nonnegOrthant ι
  let D : Set (EuclideanSpace ℝ ι) :=
    (fun y ↦ y - (f xBar - ε)) '' (f '' X + (K : Set (EuclideanSpace ℝ ι)))
  have hD_ne : D.Nonempty :=
    ⟨f xBar - (f xBar - ε), f xBar + 0,
      ⟨f xBar, ⟨xBar, hx, rfl⟩, 0, K.zero_mem, rfl⟩, by rw [add_zero]⟩
  have hrad_inter : radialCone D ∩ -(K : Set (EuclideanSpace ℝ ι)) = {0} := by
    rw [Set.eq_singleton_iff_unique_mem]
    refine ⟨⟨zero_mem_radialCone hD_ne,
        Set.mem_neg.mpr ((neg_zero : -(0 : EuclideanSpace ℝ ι) = 0).symm ▸ K.zero_mem)⟩,
      fun z ⟨hz_rad, hz_neg⟩ ↦ ?_⟩
    have hz_proj : z ∈ projectedCone D := by
      rw [← closure_radialCone_eq_projectedCone]
      exact subset_closure hz_rad
    have hmem : z ∈ ({0} : Set (EuclideanSpace ℝ ι)) := hB ▸ ⟨hz_proj, hz_neg⟩
    exact hmem
  have hEff : IsApproxEfficient K X f ε xBar :=
    (isApproxEfficient_iff_radialCone_add_inter_neg_eq_singleton
      (isSalient_nonnegOrthant ι) hx).mpr hrad_inter
  rw [isApproxGeoffrionProperlyEfficient_iff]
  refine ⟨isApproxEfficient_nonnegOrthant_iff.mp hEff, ?_⟩
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ x ∈ X, ∃ i : ι, (f x).ofLp i < (f xBar).ofLp i - ε.ofLp i ∧
      ∀ j : ι, (f xBar).ofLp j - ε.ofLp j < (f x).ofLp j →
        ((n : ℝ) + 1) * ((f x).ofLp j - (f xBar).ofLp j + ε.ofLp j) <
          (f xBar).ofLp i - (f x).ofLp i - ε.ofLp i := fun n ↦
    hnot ((n : ℝ) + 1) (by positivity)
  choose x hx_mem i hi_lt hfor using hex
  let v : ℕ → EuclideanSpace ℝ ι := fun n ↦ f (x n) - (f xBar - ε)
  have hv_norm_ge : ∀ n, (f xBar).ofLp (i n) - (f (x n)).ofLp (i n) - ε.ofLp (i n) ≤ ‖v n‖ :=
    fun n ↦ by
      have habs : (f xBar).ofLp (i n) - (f (x n)).ofLp (i n) - ε.ofLp (i n) =
          |(v n).ofLp (i n)| := by
        simp only [v, WithLp.ofLp_sub, Pi.sub_apply]
        rw [abs_of_neg (by linarith [hi_lt n])]
        ring
      have hle : ‖(v n).ofLp (i n)‖ ≤ ‖v n‖ := PiLp.norm_apply_le (v n) (i n)
      rwa [Real.norm_eq_abs, ← habs] at hle
  have hv_pos : ∀ n, 0 < ‖v n‖ := fun n ↦
    (by linarith [hi_lt n] :
      0 < (f xBar).ofLp (i n) - (f (x n)).ofLp (i n) - ε.ofLp (i n)).trans_le (hv_norm_ge n)
  let w : ℕ → EuclideanSpace ℝ ι := fun n ↦ ‖v n‖⁻¹ • v n
  have hw_sphere : ∀ n, w n ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := fun n ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hv_pos n).le),
      inv_mul_cancel₀ (hv_pos n).ne']
  have hw_proj : ∀ n, w n ∈ projectedCone D := fun n ↦ by
    rw [← closure_radialCone_eq_projectedCone]
    refine subset_closure (mem_radialCone_iff.mpr ⟨‖v n‖⁻¹, inv_nonneg.mpr (hv_pos n).le, v n,
      ⟨f (x n) + 0, Set.add_mem_add ⟨x n, hx_mem n, rfl⟩ K.zero_mem, by simp [v]⟩, rfl⟩)
  have hw_le : ∀ n j, (w n).ofLp j ≤ 1 / ((n : ℝ) + 1) := fun n j ↦ by
    simp only [w, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rcases le_or_gt ((f (x n)).ofLp j) ((f xBar).ofLp j - ε.ofLp j) with hj | hj
    · have hvj : (v n).ofLp j ≤ 0 := by
        simp only [v, WithLp.ofLp_sub, Pi.sub_apply]
        linarith
      exact (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hv_pos n).le) hvj).trans
        (by positivity)
    · have hvj_eq : (v n).ofLp j = (f (x n)).ofLp j - (f xBar).ofLp j + ε.ofLp j := by
        simp only [v, WithLp.ofLp_sub, Pi.sub_apply]
        ring
      have hprod : ((n : ℝ) + 1) * (v n).ofLp j ≤ ‖v n‖ := by
        rw [hvj_eq]
        exact (hfor n j hj).le.trans (hv_norm_ge n)
      rw [inv_mul_le_iff₀ (hv_pos n), mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)]
      linarith
  obtain ⟨z, hz_sphere, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).tendsto_subseq hw_sphere
  have hz_proj : z ∈ projectedCone D :=
    (isClosed_projectedCone D).mem_of_tendsto hφ_lim (Eventually.of_forall fun k ↦ hw_proj (φ k))
  have hz_le : ∀ j, z.ofLp j ≤ 0 := fun j ↦ by
    have hlim_j : Tendsto (fun k ↦ (w (φ k)).ofLp j) atTop (𝓝 (z.ofLp j)) :=
      ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).continuousAt.tendsto).comp hφ_lim
    have hzero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine le_of_tendsto_of_tendsto hlim_j hzero (Eventually.of_forall fun k ↦ ?_)
    have hle_nat : (k : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (hφ_mono.id_le k)
    exact (hw_le (φ k) j).trans (one_div_le_one_div_of_le (by positivity) hle_nat)
  have hz_neg : z ∈ -(K : Set (EuclideanSpace ℝ ι)) := by
    rw [Set.mem_neg]
    change -z ∈ ProperCone.nonnegOrthant ι
    rw [ProperCone.mem_nonnegOrthant_iff]
    intro j
    simpa only [WithLp.ofLp_neg, Pi.neg_apply, neg_nonneg] using hz_le j
  have hz0 : z ∈ ({0} : Set (EuclideanSpace ℝ ι)) := hB ▸ ⟨hz_proj, hz_neg⟩
  have hz0' : z = 0 := hz0
  simp [hz0'] at hz_sphere

/-- Full equivalence between `IsApproxGeoffrionProperlyEfficient` and Benson's closed-conic-hull
intersection condition on `EuclideanSpace ℝ ι` (`[Finite ι]`). -/
theorem isApproxGeoffrionProperlyEfficient_iff_projectedCone_inter_neg_eq_singleton
    {U ι : Type*} [Finite ι] {X : Set U} {f : U → EuclideanSpace ℝ ι}
    {ε : EuclideanSpace ℝ ι} {xBar : U} :
    IsApproxGeoffrionProperlyEfficient X (fun u i ↦ (f u).ofLp i) ε.ofLp xBar ↔
      xBar ∈ X ∧
        projectedCone ((fun y ↦ y - (f xBar - ε)) ''
          (f '' X + (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)))) ∩
        -(ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) = {0} :=
  ⟨fun hG ↦ ⟨hG.mem, projectedCone_inter_neg_eq_singleton_of_isApproxGeoffrionProperlyEfficient hG⟩,
   fun ⟨hx, hB⟩ ↦ isApproxGeoffrionProperlyEfficient_of_projectedCone_inter_neg_eq_singleton hx hB⟩

/-- Equivalence between `IsApproxGeoffrionProperlyEfficient` and Benson's closed-conic-hull
intersection condition when `hx : xBar ∈ X` is given. -/
theorem isApproxGeoffrionProperlyEfficient_iff_projectedCone_inter_neg_eq_singleton_of_mem
    {U ι : Type*} [Finite ι] {X : Set U} {f : U → EuclideanSpace ℝ ι}
    {ε : EuclideanSpace ℝ ι} {xBar : U} (hx : xBar ∈ X) :
    IsApproxGeoffrionProperlyEfficient X (fun u i ↦ (f u).ofLp i) ε.ofLp xBar ↔
      projectedCone ((fun y ↦ y - (f xBar - ε)) ''
          (f '' X + (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)))) ∩
        -(ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) = {0} := by
  rw [isApproxGeoffrionProperlyEfficient_iff_projectedCone_inter_neg_eq_singleton,
    and_iff_right hx]

/-- Equivalence between `IsApproxGeoffrionProperlyEfficient` and the shifted image cone
intersection `projectedCone ((fun y ↦ y - (f xBar - ε)) '' (f '' X)) ∩ -K = {0}` without
adding `+ K`. -/
theorem isApproxGeoffrionProperlyEfficient_iff_projectedCone_sub_inter_neg_eq_singleton
    {U ι : Type*} [Finite ι] {X : Set U} {f : U → EuclideanSpace ℝ ι}
    {ε : EuclideanSpace ℝ ι} {xBar : U} :
    IsApproxGeoffrionProperlyEfficient X (fun u i ↦ (f u).ofLp i) ε.ofLp xBar ↔
      xBar ∈ X ∧
        projectedCone ((fun y ↦ y - (f xBar - ε)) '' (f '' X)) ∩
          -(ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) = {0} := by
  let _ := Fintype.ofFinite ι
  rw [isApproxGeoffrionProperlyEfficient_iff_projectedCone_inter_neg_eq_singleton]
  refine and_congr_right fun hx ↦ ?_
  have hD : ((fun y ↦ y - (f xBar - ε)) '' (f '' X)).Nonempty :=
    ⟨f xBar - (f xBar - ε), f xBar, ⟨xBar, hx, rfl⟩, rfl⟩
  rw [image_sub_add_eq,
    projectedCone_add_inter_neg_eq_singleton_iff (isSalient_nonnegOrthant ι) hD]

/-- Shifted image cone intersection equivalence for `IsApproxGeoffrionProperlyEfficient` when
`hx : xBar ∈ X` is given. -/
theorem isApproxGeoffrionProperlyEfficient_iff_projectedCone_sub_inter_neg_eq_singleton_of_mem
    {U ι : Type*} [Finite ι] {X : Set U} {f : U → EuclideanSpace ℝ ι}
    {ε : EuclideanSpace ℝ ι} {xBar : U} (hx : xBar ∈ X) :
    IsApproxGeoffrionProperlyEfficient X (fun u i ↦ (f u).ofLp i) ε.ofLp xBar ↔
      projectedCone ((fun y ↦ y - (f xBar - ε)) '' (f '' X)) ∩
        -(ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) = {0} := by
  rw [isApproxGeoffrionProperlyEfficient_iff_projectedCone_sub_inter_neg_eq_singleton,
    and_iff_right hx]

end ClosedConicInvarianceAndEquivalence

/-! ### General e-Benson proper efficiency -/

section BensonApproxProperEfficiency

/-- General `e`-Benson proper efficiency with respect to a proper cone `K`: `xBar ∈ X` and the
projected cone of `(f '' X + K) - {f xBar - e}` meets `-K` only at `0`. -/
def IsBensonApproxProperlyEfficient {U F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] (K : ProperCone ℝ F) (X : Set U) (f : U → F) (e : F)
    (xBar : U) : Prop :=
  xBar ∈ X ∧
    projectedCone ((fun y ↦ y - (f xBar - e)) '' (f '' X + (K : Set F))) ∩
      -(K : Set F) = {0}

/-- Definitional equality for `Multiobjective.IsBensonApproxProperlyEfficient`. -/
theorem isBensonApproxProperlyEfficient_def {U F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] (K : ProperCone ℝ F) (X : Set U) (f : U → F) (e : F)
    (xBar : U) :
    IsBensonApproxProperlyEfficient K X f e xBar =
      (xBar ∈ X ∧
        projectedCone ((fun y ↦ y - (f xBar - e)) '' (f '' X + (K : Set F))) ∩
          -(K : Set F) = {0}) := rfl

/-- Logical characterization of `Multiobjective.IsBensonApproxProperlyEfficient`. -/
@[simp, grind =]
theorem isBensonApproxProperlyEfficient_iff {U F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {K : ProperCone ℝ F} {X : Set U} {f : U → F} {e : F}
    {xBar : U} :
    IsBensonApproxProperlyEfficient K X f e xBar ↔
      xBar ∈ X ∧
        projectedCone ((fun y ↦ y - (f xBar - e)) '' (f '' X + (K : Set F))) ∩
          -(K : Set F) = {0} := Iff.rfl

/-- Feasibility projection for `IsBensonApproxProperlyEfficient`. -/
theorem IsBensonApproxProperlyEfficient.mem {U F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {K : ProperCone ℝ F} {X : Set U} {f : U → F} {e : F}
    {xBar : U} (h : IsBensonApproxProperlyEfficient K X f e xBar) : xBar ∈ X := h.1

/-- Every `e`-Benson properly efficient decision is `e`-efficient. -/
theorem IsBensonApproxProperlyEfficient.isApproxEfficient {U F : Type*} [AddCommGroup F]
    [Module ℝ F] [TopologicalSpace F] {K : ProperCone ℝ F} {X : Set U} {f : U → F}
    {e : F} {xBar : U} (h : IsBensonApproxProperlyEfficient K X f e xBar) :
    IsApproxEfficient K X f e xBar := by
  rw [isBensonApproxProperlyEfficient_iff] at h
  rw [isApproxEfficient_iff]
  refine ⟨h.1, fun ⟨y, hy, hle, hne⟩ ↦ ?_⟩
  have hz_proj : f y - (f xBar - e) ∈
      projectedCone ((fun w ↦ w - (f xBar - e)) '' (f '' X + (K : Set F))) :=
    subset_projectedCone _ ⟨f y + 0, ⟨f y, ⟨y, hy, rfl⟩, 0, K.zero_mem, rfl⟩, by simp⟩
  have hz_neg : f y - (f xBar - e) ∈ -(K : Set F) := by
    rw [Set.mem_neg, neg_sub]
    exact coneLE_iff.mp hle
  have hz0 : f y - (f xBar - e) ∈ ({0} : Set F) := h.2 ▸ ⟨hz_proj, hz_neg⟩
  exact hne (sub_eq_zero.mp hz0)

/-- Restriction of `IsBensonApproxProperlyEfficient` to a subset `X ⊆ Y` containing `xBar`. -/
theorem IsBensonApproxProperlyEfficient.of_subset {U F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {K : ProperCone ℝ F} {X Y : Set U} {f : U → F} {e : F}
    {xBar : U} (hY : IsBensonApproxProperlyEfficient K Y f e xBar) (hXY : X ⊆ Y)
    (hx : xBar ∈ X) : IsBensonApproxProperlyEfficient K X f e xBar := by
  rw [isBensonApproxProperlyEfficient_iff] at hY ⊢
  refine ⟨hx, Set.eq_singleton_iff_unique_mem.mpr ⟨?_, fun z ⟨hz_proj, hz_neg⟩ ↦ ?_⟩⟩
  · have hne : ((fun y ↦ y - (f xBar - e)) '' (f '' X + (K : Set F))).Nonempty :=
      ⟨f xBar - (f xBar - e), f xBar + 0,
        ⟨f xBar, ⟨xBar, hx, rfl⟩, 0, K.zero_mem, rfl⟩, by rw [add_zero]⟩
    exact ⟨zero_mem_projectedCone hne,
      Set.mem_neg.mpr ((neg_zero : -(0 : F) = 0).symm ▸ K.zero_mem)⟩
  · have hsub : (fun y ↦ y - (f xBar - e)) '' (f '' X + (K : Set F)) ⊆
        (fun y ↦ y - (f xBar - e)) '' (f '' Y + (K : Set F)) :=
      Set.image_mono (Set.add_subset_add (Set.image_mono hXY) Set.Subset.rfl)
    have hmem : z ∈ ({0} : Set F) := hY.2 ▸ ⟨projectedCone_mono hsub hz_proj, hz_neg⟩
    exact hmem

/-- In finite dimensions with salient `K`, `IsBensonApproxProperlyEfficient K X f e xBar` is
equivalent to `xBar ∈ X` and `projectedCone ((fun y ↦ y - (f xBar - e)) '' (f '' X)) ∩ -K = {0}`.
-/
theorem isBensonApproxProperlyEfficient_iff_projectedCone_sub_inter_neg_eq_singleton
    {U F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : ProperCone ℝ F} (hK : K.IsSalient) {X : Set U} {f : U → F} {e : F}
    {xBar : U} :
    IsBensonApproxProperlyEfficient K X f e xBar ↔
      xBar ∈ X ∧
        projectedCone ((fun y ↦ y - (f xBar - e)) '' (f '' X)) ∩ -(K : Set F) = {0} := by
  rw [isBensonApproxProperlyEfficient_iff]
  refine and_congr_right fun hx ↦ ?_
  have hD : ((fun y ↦ y - (f xBar - e)) '' (f '' X)).Nonempty :=
    ⟨f xBar - (f xBar - e), f xBar, ⟨xBar, hx, rfl⟩, rfl⟩
  rw [image_sub_add_eq, projectedCone_add_inter_neg_eq_singleton_iff hK hD]

/-- Equivalence between `IsApproxGeoffrionProperlyEfficient` and
`IsBensonApproxProperlyEfficient (ProperCone.nonnegOrthant ι)` on `EuclideanSpace ℝ ι`
(`[Finite ι]`). -/
theorem isApproxGeoffrionProperlyEfficient_iff_isBensonApproxProperlyEfficient
    {U ι : Type*} [Finite ι] {X : Set U} {f : U → EuclideanSpace ℝ ι}
    {ε : EuclideanSpace ℝ ι} {xBar : U} :
    IsApproxGeoffrionProperlyEfficient X (fun u i ↦ (f u).ofLp i) ε.ofLp xBar ↔
      IsBensonApproxProperlyEfficient (ProperCone.nonnegOrthant ι) X f ε xBar := by
  rw [isApproxGeoffrionProperlyEfficient_iff_projectedCone_inter_neg_eq_singleton,
    isBensonApproxProperlyEfficient_iff]

/-- At `e = 0` and `[Finite ι]`, `IsBensonApproxProperlyEfficient (ProperCone.nonnegOrthant ι)`
coincides with `IsBensonProperlyEfficient`. -/
theorem isBensonApproxProperlyEfficient_zero_nonnegOrthant_iff
    {U ι : Type*} [Finite ι] {X : Set U} {f : U → EuclideanSpace ℝ ι} {xBar : U} :
    IsBensonApproxProperlyEfficient (ProperCone.nonnegOrthant ι) X f 0 xBar ↔
      IsBensonProperlyEfficient X (fun u i ↦ (f u).ofLp i) xBar := by
  rw [← isApproxGeoffrionProperlyEfficient_iff_isBensonApproxProperlyEfficient]
  have h0 : (0 : EuclideanSpace ℝ ι).ofLp = 0 := rfl
  rw [h0, isApproxGeoffrionProperlyEfficient_zero_iff,
    isGeoffrionProperlyEfficient_iff_isBensonProperlyEfficient]

end BensonApproxProperEfficiency

/-! ### Concrete witnesses on EuclideanSpace ℝ (Fin 2) -/

section ConcreteWitnesses

/-- On `{x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x.ofLp 0 + x.ofLp 1}`, `!₂[1, 1]` is
`!₂[1 / 2, 1 / 2]`-efficient for `id`. -/
theorem isApproxEfficient_halfSpace_pos_witness :
    IsApproxEfficient (ProperCone.nonnegOrthant (Fin 2))
      {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x.ofLp 0 + x.ofLp 1} id
      !₂[(1 / 2 : ℝ), 1 / 2] !₂[(1 : ℝ), 1] := by
  rw [isApproxEfficient_nonnegOrthant_iff]
  refine ⟨by change (1 : ℝ) ≤ 1 + 1; norm_num, ?_⟩
  rintro ⟨y, hy, hle, hne⟩
  have hsum : (1 : ℝ) ≤ y.ofLp 0 + y.ofLp 1 := hy
  have h0 := hle 0
  have h1 := hle 1
  simp only [id_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have eq0 : y.ofLp 0 = 1 / 2 := by linarith
  have eq1 : y.ofLp 1 = 1 / 2 := by linarith
  apply hne
  ext i
  fin_cases i
  · simp [eq0]; norm_num
  · simp [eq1]; norm_num

/-- On `{x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x.ofLp 0 + x.ofLp 1}`, `!₂[1, 1]` is
`!₂[1 / 2, 1 / 2]`-Geoffrion properly efficient (with trade-off bound `M = 1`). -/
theorem isApproxGeoffrionProperlyEfficient_halfSpace_pos_witness :
    IsApproxGeoffrionProperlyEfficient
      {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x.ofLp 0 + x.ofLp 1}
      (fun u i ↦ (id u).ofLp i) (!₂[(1 / 2 : ℝ), 1 / 2]).ofLp !₂[(1 : ℝ), 1] := by
  rw [isApproxGeoffrionProperlyEfficient_iff]
  refine ⟨(isApproxEfficient_nonnegOrthant_iff.mp isApproxEfficient_halfSpace_pos_witness),
    1, zero_lt_one, fun x hx i hi ↦ ?_⟩
  have hsum : (1 : ℝ) ≤ x.ofLp 0 + x.ofLp 1 := hx
  fin_cases i
  · simp at hi
    exact ⟨1, by simp; linarith, by simp; linarith⟩
  · simp at hi
    exact ⟨0, by simp; linarith, by simp; linarith⟩

/-- On `{x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x.ofLp 0 + x.ofLp 1}`, `!₂[1, 1]` is
`!₂[1 / 2, 1 / 2]`-Benson properly efficient for `id`. -/
theorem isBensonApproxProperlyEfficient_halfSpace_pos_witness :
    IsBensonApproxProperlyEfficient (ProperCone.nonnegOrthant (Fin 2))
      {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x.ofLp 0 + x.ofLp 1} id
      !₂[(1 / 2 : ℝ), 1 / 2] !₂[(1 : ℝ), 1] :=
  isApproxGeoffrionProperlyEfficient_iff_isBensonApproxProperlyEfficient.mp
    isApproxGeoffrionProperlyEfficient_halfSpace_pos_witness

/-- On the right half-plane `{x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x.ofLp 0}`, `!₂[0, 0]` is
`!₂[1, 0]`-efficient for `id`. -/
theorem isApproxEfficient_rightHalfSpace_zero_witness :
    IsApproxEfficient (ProperCone.nonnegOrthant (Fin 2))
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x.ofLp 0} id !₂[(1 : ℝ), 0] !₂[(0 : ℝ), 0] := by
  rw [isApproxEfficient_nonnegOrthant_iff]
  refine ⟨by simp, ?_⟩
  rintro ⟨y, hy, hle, _⟩
  have hy0 : 0 ≤ y.ofLp 0 := hy
  have hle0 : y.ofLp 0 ≤ -1 := by simpa using hle 0
  linarith

/-- On `{x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x.ofLp 0}`, `!₂[0, 0]` fails `!₂[1, 0]`-Geoffrion
proper efficiency because vertical rays produce unbounded trade-offs. -/
theorem not_isApproxGeoffrionProperlyEfficient_rightHalfSpace_zero_witness :
    ¬ IsApproxGeoffrionProperlyEfficient {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x.ofLp 0}
      (fun u i ↦ (id u).ofLp i) (!₂[(1 : ℝ), 0]).ofLp !₂[(0 : ℝ), 0] := by
  rw [not_isApproxGeoffrionProperlyEfficient_iff (by simp)]
  intro M hM
  refine ⟨!₂[0, -(M + 1)], by simp, 1, by simp; linarith, fun j hj ↦ ?_⟩
  fin_cases j
  · simp only [id_eq, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero, zero_sub]
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  · simp at hj
    linarith

/-- On `{x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x.ofLp 0}`, `!₂[0, 0]` fails `!₂[1, 0]`-Benson
proper efficiency. -/
theorem not_isBensonApproxProperlyEfficient_rightHalfSpace_zero_witness :
    ¬ IsBensonApproxProperlyEfficient (ProperCone.nonnegOrthant (Fin 2))
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x.ofLp 0} id !₂[(1 : ℝ), 0] !₂[(0 : ℝ), 0] := by
  rw [← isApproxGeoffrionProperlyEfficient_iff_isBensonApproxProperlyEfficient]
  exact not_isApproxGeoffrionProperlyEfficient_rightHalfSpace_zero_witness

/-- Strict separation witness showing `IsApproxEfficient` does not imply
`IsBensonApproxProperlyEfficient`. -/
theorem exists_isApproxEfficient_not_isBensonApproxProperlyEfficient :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 2)))
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ε xBar : EuclideanSpace ℝ (Fin 2)),
      IsApproxEfficient (ProperCone.nonnegOrthant (Fin 2)) X f ε xBar ∧
        ¬ IsBensonApproxProperlyEfficient (ProperCone.nonnegOrthant (Fin 2)) X f ε xBar :=
  ⟨{x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x.ofLp 0}, id, !₂[(1 : ℝ), 0], !₂[(0 : ℝ), 0],
    isApproxEfficient_rightHalfSpace_zero_witness,
    not_isBensonApproxProperlyEfficient_rightHalfSpace_zero_witness⟩

/-- Strict separation witness showing `IsApproxEfficient` does not imply
`IsApproxGeoffrionProperlyEfficient`. -/
theorem exists_isApproxEfficient_not_isApproxGeoffrionProperlyEfficient :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 2)))
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ε xBar : EuclideanSpace ℝ (Fin 2)),
      IsApproxEfficient (ProperCone.nonnegOrthant (Fin 2)) X f ε xBar ∧
        ¬ IsApproxGeoffrionProperlyEfficient X (fun u i ↦ (f u).ofLp i) ε.ofLp xBar :=
  ⟨{x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x.ofLp 0}, id, !₂[(1 : ℝ), 0], !₂[(0 : ℝ), 0],
    isApproxEfficient_rightHalfSpace_zero_witness,
    not_isApproxGeoffrionProperlyEfficient_rightHalfSpace_zero_witness⟩

end ConcreteWitnesses

end Multiobjective
