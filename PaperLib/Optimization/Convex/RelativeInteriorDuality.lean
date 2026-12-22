/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.FenchelRockafellar
public import PaperLib.Analysis.Convex.RelativeInteriorSeparation
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.Subdifferential.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Finite-Dimensional Fenchel–Rockafellar Duality under Relative-Interior Qualification

In finite-dimensional real inner product spaces, Rockafellar's relative-interior qualification
condition `∃ x₀ ∈ intrinsicInterior ℝ {x | f x ≠ ⊤}, A x₀ ∈ intrinsicInterior ℝ {w | g w ≠ ⊤}`
(equivalently `intrinsicInterior ℝ (A '' dom f) ∩ intrinsicInterior ℝ (dom g) ≠ ∅`) implies
strong Fenchel–Rockafellar duality, dual attainment, exact equality in the Moreau–Rockafellar
subdifferential chain and sum rules, and exactness of `(f + g)⋆ = f⋆ □ g⋆` (Rockafellar,
*Convex Analysis*, Theorems 31.1 and 23.8).

## Main declarations

* `ConvexAnalysis.HasRelativeInteriorQualification`: relative-interior qualification
  `∃ x₀ ∈ intrinsicInterior ℝ {x | f x ≠ ⊤}, A x₀ ∈ intrinsicInterior ℝ {w | g w ≠ ⊤}`.
* `ConvexAnalysis.hasRelativeInteriorQualification_def`,
  `ConvexAnalysis.hasRelativeInteriorQualification_iff`,
  `ConvexAnalysis.hasRelativeInteriorQualification_iff_nonempty_inter`: defining formula and
  characterization via `intrinsicInterior ℝ (A '' dom f) ∩ intrinsicInterior ℝ (dom g) ≠ ∅`.
* `ConvexAnalysis.fenchel_rockafellar_duality_of_relativeInterior`,
  `ConvexAnalysis.fenchel_rockafellar_duality_id_of_relativeInterior`: finite-dimensional
  Fenchel–Rockafellar strong duality and dual attainment under relative-interior qualification.
* `ConvexAnalysis.subdifferential_add_comp_eq_of_relativeInterior`,
  `ConvexAnalysis.subdifferential_add_eq_of_relativeInterior`: Moreau–Rockafellar subdifferential
  chain and sum rules under relative-interior qualification.
* `ConvexAnalysis.fenchelConjugate_add_eq_infimalConv_of_relativeInterior`: exact conjugate
  infimal convolution `(f + g)⋆ = f⋆ □ g⋆` with attainment wherever `(f + g)⋆ y ≠ ⊤`.

## References

* Matthew S. Scott, *Bilateral facial reduction: qualification-free subdifferential calculus and
  exact duality*, arXiv:2510.12244 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Set Topology
open scoped Pointwise RealInnerProductSpace

namespace ConvexAnalysis

section Definitions

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Relative-interior qualification condition** for a composite convex objective
`x ↦ f x + g (A x)`: there exists `x₀ ∈ intrinsicInterior ℝ {x | f x ≠ ⊤}` such that
`A x₀ ∈ intrinsicInterior ℝ {w | g w ≠ ⊤}`. -/
def HasRelativeInteriorQualification (A : E →ₗ[ℝ] G) (f : E → EReal) (g : G → EReal) : Prop :=
  ∃ x₀ ∈ intrinsicInterior ℝ {x : E | f x ≠ ⊤}, A x₀ ∈ intrinsicInterior ℝ {w : G | g w ≠ ⊤}

/-- Defining formula of `ConvexAnalysis.HasRelativeInteriorQualification`. -/
theorem hasRelativeInteriorQualification_def (A : E →ₗ[ℝ] G) (f : E → EReal) (g : G → EReal) :
    HasRelativeInteriorQualification A f g =
      (∃ x₀ ∈ intrinsicInterior ℝ {x : E | f x ≠ ⊤},
        A x₀ ∈ intrinsicInterior ℝ {w : G | g w ≠ ⊤}) := by
  dsimp only [HasRelativeInteriorQualification]

/-- Unfolding equivalence for `ConvexAnalysis.HasRelativeInteriorQualification`. -/
@[simp, grind =] theorem hasRelativeInteriorQualification_iff {A : E →ₗ[ℝ] G} {f : E → EReal}
    {g : G → EReal} :
    HasRelativeInteriorQualification A f g ↔
      ∃ x₀ ∈ intrinsicInterior ℝ {x : E | f x ≠ ⊤},
        A x₀ ∈ intrinsicInterior ℝ {w : G | g w ≠ ⊤} := by
  dsimp only [HasRelativeInteriorQualification]; exact Iff.rfl

/-- In finite dimensions, `HasRelativeInteriorQualification A f g` holds if and only if
`intrinsicInterior ℝ (A '' {x | f x ≠ ⊤})` and `intrinsicInterior ℝ {w | g w ≠ ⊤}` intersect. -/
theorem hasRelativeInteriorQualification_iff_nonempty_inter [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ G] {A : E →ₗ[ℝ] G} {f : E → EReal} {g : G → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) :
    HasRelativeInteriorQualification A f g ↔
      (intrinsicInterior ℝ (A '' {x : E | f x ≠ ⊤}) ∩
        intrinsicInterior ℝ {w : G | g w ≠ ⊤}).Nonempty := by
  rw [hasRelativeInteriorQualification_iff,
    ← LinearMap.intrinsicInterior_image A (TauCeti.convex_setOf_ne_top hf)]
  constructor
  · rintro ⟨x₀, hx₀, hAx₀⟩
    exact ⟨A x₀, ⟨x₀, hx₀, rfl⟩, hAx₀⟩
  · rintro ⟨_, ⟨x₀, hx₀, rfl⟩, hAx₀⟩
    exact ⟨x₀, hx₀, hAx₀⟩

end Definitions

section EpigraphHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private def realEpigraph (h : H → EReal) : Set (H × ℝ) :=
  {p : H × ℝ | h p.1 ≤ p.2}

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma fst_image_realEpigraph {h : H → EReal} (hh_bot : ∀ w, h w ≠ ⊥) :
    Prod.fst '' realEpigraph h = {w : H | h w ≠ ⊤} := by
  ext w; constructor
  · rintro ⟨⟨z, r⟩, hzr, rfl⟩
    intro htop
    change h z ≤ (r : EReal) at hzr
    rw [htop] at hzr
    exact EReal.coe_ne_top r (top_le_iff.mp hzr)
  · intro hw
    refine ⟨(w, (h w).toReal), ?_, rfl⟩
    change h w ≤ ((h w).toReal : EReal)
    rw [EReal.coe_toReal hw (hh_bot w)]

private lemma mem_intrinsicInterior_realEpigraph_of_lt {h : H → EReal}
    (hh : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hh_bot : ∀ w, h w ≠ ⊥)
    {w : H} (hw : w ∈ intrinsicInterior ℝ {x : H | h x ≠ ⊤})
    {r : ℝ} (hr : (h w).toReal < r) :
    (w, r) ∈ intrinsicInterior ℝ (realEpigraph h) := by
  let D : Set H := {x : H | h x ≠ ⊤}
  have hwD : w ∈ D := intrinsicInterior_subset (𝕜 := ℝ) hw
  have hw_ep : (w, r) ∈ realEpigraph h := by
    change h w ≤ (r : EReal)
    rw [← EReal.coe_toReal hwD (hh_bot w), EReal.coe_le_coe_iff]
    exact hr.le
  let AD : AffineSubspace ℝ H := affineSpan ℝ D
  let VD : Submodule ℝ H := AD.direction
  have hmemVD : ∀ x : H, x ∈ VD ↔ x + w ∈ AD := fun x ↦
    ⟨fun hx ↦ by simpa [vadd_eq_add] using
      AffineSubspace.vadd_mem_of_mem_direction hx (subset_affineSpan ℝ D hwD),
     fun hx ↦ by simpa [vsub_eq_sub] using
      AffineSubspace.vsub_mem_direction hx (subset_affineSpan ℝ D hwD)⟩
  let φD : VD → H := fun v ↦ (v : H) + w
  let UV : Set VD := interior (φD ⁻¹' D)
  have hUV_open : IsOpen UV := isOpen_interior
  have h0_UV : (0 : VD) ∈ UV := by
    rw [mem_intrinsicInterior] at hw
    obtain ⟨wA, hwA, hw_eq⟩ := hw
    let e : AD ≃ₜ VD :=
      { toFun := fun p ↦ ⟨p.val - w, (hmemVD (p.val - w)).2 (by simp [p.property])⟩
        invFun := fun v ↦ ⟨(v : H) + w, (hmemVD (v : H)).1 v.property⟩
        left_inv := fun p ↦ by ext; simp
        right_inv := fun v ↦ by ext; simp
        continuous_toFun := Continuous.subtype_mk (continuous_subtypeVal.sub continuous_const) _
        continuous_invFun := Continuous.subtype_mk (continuous_subtypeVal.add continuous_const) _ }
    have hpre : φD ⁻¹' D = e.symm ⁻¹' (((↑) : AD → H) ⁻¹' D) := by
      ext v; rfl
    have he0 : e wA = 0 := by ext; simp [e, hw_eq]
    rw [← he0]
    change e wA ∈ interior (φD ⁻¹' D)
    rw [hpre, ← e.symm.preimage_interior, mem_preimage, e.symm_apply_apply]
    exact hwA
  have hUV_conv : Convex ℝ UV := by
    refine Convex.interior ?_
    intro u hu v hv a b ha hb hab
    have hD_conv : Convex ℝ D := TauCeti.convex_setOf_ne_top hh
    have hcomb : a • ((u : H) + w) + b • ((v : H) + w) ∈ D := hD_conv hu hv ha hb hab
    have heq : φD (a • u + b • v) = a • ((u : H) + w) + b • ((v : H) + w) := by
      dsimp only [φD]
      simp only [Submodule.coe_add, Submodule.coe_smul]
      calc (a • (u : H) + b • (v : H)) + w
          = (a • (u : H) + b • (v : H)) + (1 : ℝ) • w := by rw [one_smul]
        _ = (a • (u : H) + b • (v : H)) + (a + b) • w := by rw [hab]
        _ = a • ((u : H) + w) + b • ((v : H) + w) := by module
    rwa [mem_preimage, heq]
  have hconv_fn : ConvexOn ℝ UV (fun v : VD ↦ (h (φD v)).toReal) := by
    have htoReal : ConvexOn ℝ D (fun x : H ↦ (h x).toReal) := TauCeti.convexOn_toReal hh hh_bot
    refine ⟨hUV_conv, fun u hu v hv a b ha hb hab ↦ ?_⟩
    have huD : φD u ∈ D := interior_subset (s := φD ⁻¹' D) hu
    have hvD : φD v ∈ D := interior_subset (s := φD ⁻¹' D) hv
    have heq : φD (a • u + b • v) = a • φD u + b • φD v := by
      dsimp only [φD]
      simp only [Submodule.coe_add, Submodule.coe_smul]
      calc (a • (u : H) + b • (v : H)) + w
          = (a • (u : H) + b • (v : H)) + (1 : ℝ) • w := by rw [one_smul]
        _ = (a • (u : H) + b • (v : H)) + (a + b) • w := by rw [hab]
        _ = a • ((u : H) + w) + b • ((v : H) + w) := by module
    dsimp only
    rw [heq]
    exact htoReal.2 huD hvD ha hb hab
  have hcont_at : ContinuousAt (fun v : VD ↦ (h (φD v)).toReal) 0 :=
    (hconv_fn.continuousOn hUV_open).continuousAt (hUV_open.mem_nhds h0_UV)
  let rmid : ℝ := (r + (h w).toReal) / 2
  have hval0 : (h (φD 0)).toReal < rmid := by
    have h0 : φD 0 = w := by simp [φD]
    rw [h0]
    dsimp only [rmid]
    linarith
  have hev_lt : ∀ᶠ v : VD in 𝓝 0, (h (φD v)).toReal < rmid :=
    hcont_at.eventually (gt_mem_nhds hval0)
  obtain ⟨U0, hU0_prop, hU0_open, h0_U0⟩ :=
    eventually_nhds_iff.mp (hev_lt.and (hUV_open.mem_nhds h0_UV))
  let AE : AffineSubspace ℝ (H × ℝ) := affineSpan ℝ (realEpigraph h)
  have hAE_sub : ∀ p : H × ℝ, p ∈ AE → p.1 ∈ AD := by
    intro p hp
    have hspan_le : AE ≤ AD.prod (⊤ : AffineSubspace ℝ ℝ) := by
      refine affineSpan_le.mpr ?_
      rintro ⟨z, t⟩ hzt
      refine ⟨subset_affineSpan ℝ D ?_, trivial⟩
      intro htop
      change h z ≤ (t : EReal) at hzt
      rw [htop] at hzt
      exact EReal.coe_ne_top t (top_le_iff.mp hzt)
    exact (hspan_le hp).1
  let ψ : AE → VD × ℝ := fun p ↦
    (⟨p.val.1 - w, (hmemVD (p.val.1 - w)).2 (by simpa using hAE_sub p.val p.property)⟩, p.val.2)
  have hψ_cont : Continuous ψ :=
    Continuous.prodMk
      (Continuous.subtype_mk ((continuous_fst.comp continuous_subtypeVal).sub continuous_const) _)
      (continuous_snd.comp continuous_subtypeVal)
  let N : Set AE := ψ ⁻¹' (U0 ×ˢ Ioi rmid)
  have hN_open : IsOpen N := (hU0_open.prod isOpen_Ioi).preimage hψ_cont
  have hw_N : (⟨(w, r), subset_affineSpan ℝ (realEpigraph h) hw_ep⟩ : AE) ∈ N := by
    refine ⟨?_, ?_⟩
    · have heq : (ψ ⟨(w, r), subset_affineSpan ℝ (realEpigraph h) hw_ep⟩).1 = 0 := by
        ext; simp [ψ]
      rw [heq]; exact h0_U0
    · change rmid < r
      dsimp only [rmid]
      linarith
  have hN_sub : N ⊆ ((↑) : AE → H × ℝ) ⁻¹' realEpigraph h := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨hlt, huv⟩ := hU0_prop (ψ p).1 hp1
    have hp1_eq : φD (ψ p).1 = p.val.1 := by simp [φD, ψ]
    have hpD : p.val.1 ∈ D := by rw [← hp1_eq]; exact interior_subset (s := φD ⁻¹' D) huv
    change h p.val.1 ≤ (p.val.2 : EReal)
    rw [← EReal.coe_toReal hpD (hh_bot p.val.1), EReal.coe_le_coe_iff, ← hp1_eq]
    have ht_gt : rmid < p.val.2 := hp2
    linarith
  rw [mem_intrinsicInterior]
  exact ⟨⟨(w, r), subset_affineSpan ℝ (realEpigraph h) hw_ep⟩,
    mem_interior.mpr ⟨N, hN_sub, hN_open, hw_N⟩, rfl⟩

private lemma mem_intrinsicInterior_realEpigraph_iff {h : H → EReal}
    (hh : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hh_bot : ∀ w, h w ≠ ⊥) (p : H × ℝ) :
    p ∈ intrinsicInterior ℝ (realEpigraph h) ↔
      p.1 ∈ intrinsicInterior ℝ {x : H | h x ≠ ⊤} ∧ (h p.1).toReal < p.2 := by
  refine ⟨fun hp ↦ ?_, fun ⟨hw, hr⟩ ↦ mem_intrinsicInterior_realEpigraph_of_lt hh hh_bot hw hr⟩
  have hp_mem : p ∈ realEpigraph h := intrinsicInterior_subset (𝕜 := ℝ) hp
  have hpD : p.1 ∈ {x : H | h x ≠ ⊤} := by
    rw [← fst_image_realEpigraph hh_bot]
    exact ⟨p, hp_mem, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [← fst_image_realEpigraph hh_bot]
    change p.1 ∈ intrinsicInterior ℝ (LinearMap.fst ℝ H ℝ '' {q : H × ℝ | h q.1 ≤ q.2})
    rw [← LinearMap.intrinsicInterior_image (LinearMap.fst ℝ H ℝ) hh]
    exact ⟨p, hp, rfl⟩
  · have hp1_mem : (p.1, p.2 + 1) ∈ realEpigraph h := by
      change h p.1 ≤ ((p.2 + 1 : ℝ) : EReal)
      exact hp_mem.trans (EReal.coe_le_coe_iff.mpr (by linarith))
    have hv_pos : (0, (1 : ℝ)) ∈ (affineSpan ℝ (realEpigraph h)).direction := by
      have hsub := AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ (realEpigraph h) hp1_mem)
        (subset_affineSpan ℝ (realEpigraph h) hp_mem)
      have heq01 : (0, (1 : ℝ)) = (p.1, p.2 + 1) -ᵥ p := by ext <;> simp
      rwa [heq01]
    have hv_dir : (0, (-1 : ℝ)) ∈ (affineSpan ℝ (realEpigraph h)).direction := by
      have hneg := (affineSpan ℝ (realEpigraph h)).direction.neg_mem hv_pos
      simpa using hneg
    have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hp hv_dir
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    let ε : ℝ := δ / 2
    have hε_pos : 0 < ε := half_pos hδ_pos
    have hstep : p + ε • (0, (-1 : ℝ)) ∈ realEpigraph h :=
      hδ (y := ε) (by rw [Real.dist_0_eq_abs, abs_of_pos hε_pos]; exact half_lt_self hδ_pos)
    have hstep' : h p.1 ≤ ((p.2 + ε * (-1) : ℝ) : EReal) := by
      simpa [realEpigraph] using hstep
    rw [← EReal.coe_toReal hpD (hh_bot p.1), EReal.coe_le_coe_iff] at hstep'
    linarith

end EpigraphHelpers

section StrongDualityAndCalculus

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

private lemma adj_inner_eq (A : E →ₗ[ℝ] G) (x : E) (y : G) :
    innerₗ E x ((ContinuousLinearMap.adjoint A.toContinuousLinearMap).toLinearMap y) =
      innerₗ G (A x) y := by
  simp [innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right]

omit [FiniteDimensional ℝ G] in
private lemma image_add_intrinsicInterior (shift : G) (S : Set G) :
    (fun z : G ↦ shift + z) '' intrinsicInterior ℝ S =
      intrinsicInterior ℝ ((fun z : G ↦ shift + z) '' S) := by
  let t : G ≃ᵃ[ℝ] G := AffineEquiv.constVAdd ℝ G shift
  have ht_span : affineSpan ℝ ((fun z : G ↦ shift + z) '' S) =
      (affineSpan ℝ S).map t.toAffineMap := by
    have himg : (fun z : G ↦ shift + z) '' S = t '' S := by
      ext z; simp [t, vadd_eq_add]
    rw [himg]
    exact (AffineSubspace.map_span t.toAffineMap S).symm
  have hinv_mem : ∀ q : affineSpan ℝ ((fun z : G ↦ shift + z) '' S),
      -shift + (q : G) ∈ affineSpan ℝ S := by
    intro q
    have hq : (q : G) ∈ (affineSpan ℝ S).map t.toAffineMap := ht_span ▸ q.property
    obtain ⟨p, hp, hpq⟩ := hq
    have hpq' : shift + p = (q : G) := by simpa [t, vadd_eq_add] using hpq
    rw [← hpq']
    simpa using hp
  let hAff : affineSpan ℝ S ≃ₜ affineSpan ℝ ((fun z : G ↦ shift + z) '' S) :=
    { toFun := fun p ↦ ⟨shift + p.val, ht_span ▸ ⟨p.val, p.property, vadd_eq_add shift p.val⟩⟩
      invFun := fun q ↦ ⟨-shift + q.val, hinv_mem q⟩
      left_inv := fun p ↦ by ext; simp
      right_inv := fun q ↦ by ext; simp
      continuous_toFun := Continuous.subtype_mk (continuous_const.add continuous_subtypeVal) _
      continuous_invFun := Continuous.subtype_mk (continuous_const.add continuous_subtypeVal) _ }
  have hpre : ((↑) : affineSpan ℝ ((fun z : G ↦ shift + z) '' S) → G) ⁻¹'
      ((fun z : G ↦ shift + z) '' S) = hAff.symm ⁻¹' (((↑) : affineSpan ℝ S → G) ⁻¹' S) := by
    ext q
    change (q : G) ∈ (fun z : G ↦ shift + z) '' S ↔ -shift + (q : G) ∈ S
    exact ⟨fun ⟨z, hz, hzq⟩ ↦ by
      have hz_eq : -shift + (q : G) = z := by rw [← hzq]; simp
      rwa [hz_eq],
      fun hq ↦ ⟨-shift + (q : G), hq, by simp⟩⟩
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_intrinsicInterior] at hx ⊢
    obtain ⟨xA, hxA, rfl⟩ := hx
    refine ⟨hAff xA, ?_, rfl⟩
    rw [hpre, ← hAff.symm.preimage_interior]
    simpa using hxA
  · intro hy
    rw [mem_intrinsicInterior] at hy
    obtain ⟨yA, hyA, rfl⟩ := hy
    rw [hpre, ← hAff.symm.preimage_interior] at hyA
    refine ⟨(hAff.symm yA : G), ?_, ?_⟩
    · rw [mem_intrinsicInterior]
      exact ⟨hAff.symm yA, hyA, rfl⟩
    · change shift + (-shift + (yA : G)) = (yA : G)
      simp

/-- **Finite-dimensional Fenchel–Rockafellar strong duality under relative-interior qualification**
(Rockafellar, *Convex Analysis*, Theorem 31.1): if `f : E → EReal` and `g : G → EReal` have convex
real epigraphs, never take `⊥`, satisfy `HasRelativeInteriorQualification A f g`, and have primal
infimum `≠ ⊥`, then `(⨅ x : E, (f x + g (A x))) ≠ ⊤` and there exists `y : G` attaining zero
duality gap and maximizing `-f⋆(A† y) - g⋆(-y)`. -/
theorem fenchel_rockafellar_duality_of_relativeInterior (A : E →ₗ[ℝ] G)
    {f : E → EReal} {g : G → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {q : G × ℝ | g q.1 ≤ q.2})
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (hqual : HasRelativeInteriorQualification A f g)
    (hμ_bot : (⨅ x : E, (f x + g (A x))) ≠ ⊥) :
    let Astar := (ContinuousLinearMap.adjoint A.toContinuousLinearMap).toLinearMap
    (⨅ x : E, (f x + g (A x))) ≠ ⊤ ∧
      (∃ y : G, TauCeti.fenchelConjugate (innerₗ E) f (Astar y) ≠ ⊤ ∧
        TauCeti.fenchelConjugate (innerₗ G) g (-y) ≠ ⊤ ∧
        (⨅ x : E, (f x + g (A x))) =
          -TauCeti.fenchelConjugate (innerₗ E) f (Astar y) -
            TauCeti.fenchelConjugate (innerₗ G) g (-y)) ∧
      IsGreatest ((fun y : G ↦
        -TauCeti.fenchelConjugate (innerₗ E) f (Astar y) -
          TauCeti.fenchelConjugate (innerₗ G) g (-y)) ''
        {y : G | TauCeti.fenchelConjugate (innerₗ E) f (Astar y) ≠ ⊤ ∧
          TauCeti.fenchelConjugate (innerₗ G) g (-y) ≠ ⊤})
        (⨅ x : E, (f x + g (A x))) := by
  dsimp only
  set Astar := (ContinuousLinearMap.adjoint A.toContinuousLinearMap).toLinearMap
  obtain ⟨x₀, hx₀, hAx₀⟩ := hqual
  have hx₀_dom : f x₀ ≠ ⊤ := intrinsicInterior_subset (𝕜 := ℝ) hx₀
  have hAx₀_dom : g (A x₀) ≠ ⊤ := intrinsicInterior_subset (𝕜 := ℝ) hAx₀
  set μ : EReal := ⨅ x : E, (f x + g (A x))
  have hμ_le : μ ≤ f x₀ + g (A x₀) := iInf_le (fun x ↦ f x + g (A x)) x₀
  have hμ_top : μ ≠ ⊤ := by
    intro htop
    rw [htop] at hμ_le
    exact EReal.add_ne_top hx₀_dom hAx₀_dom (top_le_iff.mp hμ_le)
  set rμ : ℝ := μ.toReal
  have hrμ : (rμ : EReal) = μ := EReal.coe_toReal hμ_top hμ_bot
  let toL2 : (G × ℝ) →ₗ[ℝ] WithLp 2 (G × ℝ) := (WithLp.linearEquiv 2 ℝ (G × ℝ)).symm.toLinearMap
  let C₁ : Set (WithLp 2 (G × ℝ)) := toL2 '' realEpigraph g
  let φ₂ : (E × ℝ) →ₗ[ℝ] WithLp 2 (G × ℝ) :=
    toL2.comp ((A.comp (LinearMap.fst ℝ E ℝ)).prod (-LinearMap.snd ℝ E ℝ))
  let shift₂ : WithLp 2 (G × ℝ) := WithLp.toLp 2 (0, rμ)
  let C₂ : Set (WithLp 2 (G × ℝ)) := (fun z ↦ shift₂ + z) '' (φ₂ '' realEpigraph f)
  have hC₁_conv : Convex ℝ C₁ := hg.linear_image toL2
  have hC₂_conv : Convex ℝ C₂ := (hf.linear_image φ₂).translate shift₂
  have hC₁_ne : C₁.Nonempty := by
    refine ⟨toL2 (A x₀, (g (A x₀)).toReal), ⟨(A x₀, (g (A x₀)).toReal), ?_, rfl⟩⟩
    change g (A x₀) ≤ ((g (A x₀)).toReal : EReal)
    rw [EReal.coe_toReal hAx₀_dom (hg_bot (A x₀))]
  have hC₂_ne : C₂.Nonempty := by
    refine ⟨shift₂ + φ₂ (x₀, (f x₀).toReal), ⟨φ₂ (x₀, (f x₀).toReal),
      ⟨(x₀, (f x₀).toReal), ?_, rfl⟩, rfl⟩⟩
    change f x₀ ≤ ((f x₀).toReal : EReal)
    rw [EReal.coe_toReal hx₀_dom (hf_bot x₀)]
  have hdisj : Disjoint (intrinsicInterior ℝ C₁) (intrinsicInterior ℝ C₂) := by
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    have hC₁_int : intrinsicInterior ℝ C₁ = toL2 '' intrinsicInterior ℝ (realEpigraph g) := by
      dsimp only [C₁]
      exact (LinearMap.intrinsicInterior_image toL2 hg).symm
    have hC₂_int : intrinsicInterior ℝ C₂ =
        (fun z ↦ shift₂ + z) '' (φ₂ '' intrinsicInterior ℝ (realEpigraph f)) := by
      dsimp only [C₂, realEpigraph]
      rw [← image_add_intrinsicInterior shift₂ (φ₂ '' {p : E × ℝ | f p.1 ≤ p.2}),
        ← LinearMap.intrinsicInterior_image φ₂ hf]
    rw [hC₁_int] at hp₁
    rw [hC₂_int] at hp₂
    obtain ⟨q, hq_int, rfl⟩ := hp₁
    obtain ⟨_, ⟨p₀, hp₀_int, rfl⟩, heq⟩ := hp₂
    rw [mem_intrinsicInterior_realEpigraph_iff hg hg_bot] at hq_int
    rw [mem_intrinsicInterior_realEpigraph_iff hf hf_bot] at hp₀_int
    have hq_fst : q.1 = A p₀.1 := by
      have h1 := congrArg (fun z : WithLp 2 (G × ℝ) ↦ (WithLp.ofLp z).1) heq
      simpa [toL2, φ₂, shift₂] using h1.symm
    have hq_snd : q.2 = rμ - p₀.2 := by
      have h2 := congrArg (fun z : WithLp 2 (G × ℝ) ↦ (WithLp.ofLp z).2) heq
      simpa [toL2, φ₂, shift₂, sub_eq_add_neg] using h2.symm
    have hsum_lt : (f p₀.1).toReal + (g (A p₀.1)).toReal < rμ := by
      have hg_lt : (g (A p₀.1)).toReal < rμ - p₀.2 := by
        rw [← hq_fst, ← hq_snd]; exact hq_int.2
      linarith [hp₀_int.2]
    have hp₀_dom : f p₀.1 ≠ ⊤ := intrinsicInterior_subset (𝕜 := ℝ) hp₀_int.1
    have hAp₀_dom : g (A p₀.1) ≠ ⊤ := by
      rw [← hq_fst]; exact intrinsicInterior_subset (𝕜 := ℝ) hq_int.1
    have hle_sum : (rμ : EReal) ≤ f p₀.1 + g (A p₀.1) := by
      rw [hrμ]; exact iInf_le (fun x ↦ f x + g (A x)) p₀.1
    rw [← EReal.coe_toReal hp₀_dom (hf_bot p₀.1), ← EReal.coe_toReal hAp₀_dom (hg_bot (A p₀.1)),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hle_sum
    linarith
  obtain ⟨Φ, γ, _, hC₁_le, hC₂_ge, ⟨c₁, hc₁, c₂, hc₂, hstrict⟩⟩ :=
    Convex.exists_hyperplane_properly_separating_of_disjoint_intrinsicInterior
      hC₁_conv hC₂_conv hC₁_ne hC₂_ne hdisj
  set η₀ : G := (WithLp.ofLp Φ).1
  set α : ℝ := (WithLp.ofLp Φ).2
  have hinner_lp : ∀ (w : G) (r : ℝ), inner ℝ Φ (WithLp.toLp 2 (w, r)) = inner ℝ η₀ w + α * r := by
    intro w r
    rw [WithLp.prod_inner_apply]
    simp [η₀, α, mul_comm]
  have hsep₁ : ∀ (w : G) (r : ℝ), g w ≤ (r : EReal) → inner ℝ η₀ w + α * r ≤ γ := by
    intro w r hwr
    have hmem : toL2 (w, r) ∈ C₁ := ⟨(w, r), hwr, rfl⟩
    simpa [toL2, hinner_lp] using hC₁_le _ hmem
  have hsep₂ : ∀ (x : E) (s : ℝ), f x ≤ (s : EReal) → γ ≤ inner ℝ η₀ (A x) + α * (rμ - s) := by
    intro x s hxs
    have hmem : shift₂ + φ₂ (x, s) ∈ C₂ := ⟨φ₂ (x, s), ⟨(x, s), hxs, rfl⟩, rfl⟩
    have heq : shift₂ + φ₂ (x, s) = WithLp.toLp 2 (A x, rμ - s) := by
      apply (WithLp.linearEquiv 2 ℝ (G × ℝ)).injective
      ext <;> simp [shift₂, φ₂, toL2, sub_eq_add_neg]
    have hle := hC₂_ge _ hmem
    rw [heq, hinner_lp] at hle
    exact hle
  have hα_nonpos : α ≤ 0 := by
    by_contra hα_pos
    push Not at hα_pos
    set r₀ : ℝ := (g (A x₀)).toReal
    have hr₀ : g (A x₀) ≤ (r₀ : EReal) := by
      rw [EReal.coe_toReal hAx₀_dom (hg_bot (A x₀))]
    set t : ℝ := max r₀ ((γ - inner ℝ η₀ (A x₀) + 1) / α)
    have ht : g (A x₀) ≤ (t : EReal) := hr₀.trans (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
    have h1 := hsep₁ (A x₀) t ht
    have h2 : (γ - inner ℝ η₀ (A x₀) + 1) / α ≤ t := le_max_right _ _
    have h3 : γ - inner ℝ η₀ (A x₀) + 1 ≤ α * t := by
      have := mul_le_mul_of_nonneg_left h2 hα_pos.le
      rwa [mul_div_cancel₀ _ hα_pos.ne'] at this
    linarith
  have hα_neg : α < 0 := by
    refine lt_of_le_of_ne hα_nonpos fun hα0 ↦ ?_
    have h1_dom : ∀ w ∈ {w : G | g w ≠ ⊤}, inner ℝ η₀ w ≤ γ := by
      intro w hw
      have hle := hsep₁ w (g w).toReal (by rw [EReal.coe_toReal hw (hg_bot w)])
      simpa [hα0] using hle
    have h2_dom : ∀ x ∈ {x : E | f x ≠ ⊤}, γ ≤ inner ℝ (Astar η₀) x := by
      intro x hx
      have hle := hsep₂ x (f x).toReal (by rw [EReal.coe_toReal hx (hf_bot x)])
      simp only [hα0, zero_mul, add_zero] at hle
      have hadj : inner ℝ (Astar η₀) x = inner ℝ η₀ (A x) := by
        have h1 := adj_inner_eq A x η₀
        simp only [innerₗ_apply_apply] at h1
        exact (real_inner_comm _ (Astar η₀)).trans (h1.trans (real_inner_comm η₀ _))
      rwa [hadj]
    have heq₀ : inner ℝ η₀ (A x₀) = γ := by
      have ha := h1_dom (A x₀) hAx₀_dom
      have hb := h2_dom x₀ hx₀_dom
      have hadj : inner ℝ (Astar η₀) x₀ = inner ℝ η₀ (A x₀) := by
        have h1 := adj_inner_eq A x₀ η₀
        simp only [innerₗ_apply_apply] at h1
        exact (real_inner_comm _ (Astar η₀)).trans (h1.trans (real_inner_comm η₀ _))
      linarith
    let ag : G →ᵃ[ℝ] ℝ :=
      { toFun := fun w ↦ inner ℝ η₀ w
        linear := (innerSL ℝ η₀).toLinearMap
        map_vadd' := fun p v ↦ by simp [vadd_eq_add, inner_add_right] }
    let bg : G →ᵃ[ℝ] ℝ := AffineMap.const ℝ G γ
    have hconst_g : ∀ w ∈ {w : G | g w ≠ ⊤}, inner ℝ η₀ w = γ := by
      intro w hw
      have hdom_g_conv : Convex ℝ {w : G | g w ≠ ⊤} := TauCeti.convex_setOf_ne_top hg
      have hAx₀_hull : A x₀ ∈ intrinsicInterior ℝ (convexHull ℝ {w : G | g w ≠ ⊤}) := by
        rwa [hdom_g_conv.convexHull_eq]
      exact TauCeti.eq_of_le_of_mem_intrinsicInterior (s := {w : G | g w ≠ ⊤}) (a := ag) (b := bg)
        h1_dom hAx₀_hull heq₀ (subset_convexHull ℝ _ hw)
    let af : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E γ
    let bf : E →ᵃ[ℝ] ℝ :=
      { toFun := fun x ↦ inner ℝ (Astar η₀) x
        linear := (innerSL ℝ (Astar η₀)).toLinearMap
        map_vadd' := fun p v ↦ by simp [vadd_eq_add, inner_add_right] }
    have heq₀_f : γ = inner ℝ (Astar η₀) x₀ := by
      have hadj : inner ℝ (Astar η₀) x₀ = inner ℝ η₀ (A x₀) := by
        have h1 := adj_inner_eq A x₀ η₀
        simp only [innerₗ_apply_apply] at h1
        exact (real_inner_comm _ (Astar η₀)).trans (h1.trans (real_inner_comm η₀ _))
      linarith
    have hconst_f : ∀ x ∈ {x : E | f x ≠ ⊤}, inner ℝ η₀ (A x) = γ := by
      intro x hx
      have hdom_f_conv : Convex ℝ {x : E | f x ≠ ⊤} := TauCeti.convex_setOf_ne_top hf
      have hx₀_hull : x₀ ∈ intrinsicInterior ℝ (convexHull ℝ {x : E | f x ≠ ⊤}) := by
        rwa [hdom_f_conv.convexHull_eq]
      have hval := TauCeti.eq_of_le_of_mem_intrinsicInterior (s := {x : E | f x ≠ ⊤})
        (a := af) (b := bf) h2_dom hx₀_hull heq₀_f (subset_convexHull ℝ _ hx)
      change γ = inner ℝ (Astar η₀) x at hval
      have hadj : inner ℝ (Astar η₀) x = inner ℝ η₀ (A x) := by
        have h1 := adj_inner_eq A x η₀
        simp only [innerₗ_apply_apply] at h1
        exact (real_inner_comm _ (Astar η₀)).trans (h1.trans (real_inner_comm η₀ _))
      linarith
    obtain ⟨⟨w₁, r₁⟩, hw₁r₁, rfl⟩ := hc₁
    obtain ⟨_, ⟨⟨x₂, s₂⟩, hx₂s₂, rfl⟩, rfl⟩ := hc₂
    have hw₁_dom : w₁ ∈ {w : G | g w ≠ ⊤} := by
      rw [← fst_image_realEpigraph hg_bot]; exact ⟨(w₁, r₁), hw₁r₁, rfl⟩
    have hx₂_dom : x₂ ∈ {x : E | f x ≠ ⊤} := by
      rw [← fst_image_realEpigraph hf_bot]; exact ⟨(x₂, s₂), hx₂s₂, rfl⟩
    have hc₁_val : inner ℝ Φ (toL2 (w₁, r₁)) = γ := by
      have h1 : toL2 (w₁, r₁) = WithLp.toLp 2 (w₁, r₁) := rfl
      rw [h1, hinner_lp, hα0, zero_mul, add_zero, hconst_g w₁ hw₁_dom]
    have hc₂_val : inner ℝ Φ (shift₂ + φ₂ (x₂, s₂)) = γ := by
      have heq : shift₂ + φ₂ (x₂, s₂) = WithLp.toLp 2 (A x₂, rμ - s₂) := by
        apply (WithLp.linearEquiv 2 ℝ (G × ℝ)).injective
        ext <;> simp [shift₂, φ₂, toL2, sub_eq_add_neg]
      rw [heq, hinner_lp, hα0, zero_mul, add_zero, hconst_f x₂ hx₂_dom]
    linarith
  have hnegα_pos : 0 < -α := neg_pos.mpr hα_neg
  set y : G := -((-α)⁻¹ • η₀)
  set c : ℝ := (-α)⁻¹ * γ
  have hgy_le : TauCeti.fenchelConjugate (innerₗ G) g (-y) ≤ (c : EReal) := by
    refine TauCeti.fenchelConjugate_le (innerₗ G) fun w ↦ ?_
    rcases eq_or_ne (g w) ⊤ with hgw | hgw
    · simp [hgw]
    have h1 := hsep₁ w (g w).toReal (by rw [EReal.coe_toReal hgw (hg_bot w)])
    have h2 : (-α)⁻¹ * (inner ℝ η₀ w + α * (g w).toReal) ≤ c :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hnegα_pos.le)
    have hlin : innerₗ G w (-y) = (-α)⁻¹ * inner ℝ η₀ w := by
      simp only [y, neg_neg, innerₗ_apply_apply, inner_smul_right, real_inner_comm]
    have hterm : (-α)⁻¹ * (inner ℝ η₀ w + α * (g w).toReal) =
        (-α)⁻¹ * inner ℝ η₀ w - (g w).toReal := by
      have hcancel : (-α)⁻¹ * α = -1 := by
        have : α = -(-α) := (neg_neg α).symm
        calc (-α)⁻¹ * α = (-α)⁻¹ * (-(-α)) := by rw [← this]
          _ = -((-α)⁻¹ * (-α)) := mul_neg _ _
          _ = -1 := by rw [inv_mul_cancel₀ hnegα_pos.ne']
      calc (-α)⁻¹ * (inner ℝ η₀ w + α * (g w).toReal)
          = (-α)⁻¹ * inner ℝ η₀ w + ((-α)⁻¹ * α) * (g w).toReal := by ring
        _ = (-α)⁻¹ * inner ℝ η₀ w - (g w).toReal := by rw [hcancel]; ring
    rw [← EReal.coe_toReal hgw (hg_bot w), ← EReal.coe_sub, EReal.coe_le_coe_iff, hlin]
    linarith
  have hfy_le : TauCeti.fenchelConjugate (innerₗ E) f (Astar y) ≤ ((-rμ - c : ℝ) : EReal) := by
    refine TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_
    rcases eq_or_ne (f x) ⊤ with hfx | hfx
    · simp [hfx]
    have h1 := hsep₂ x (f x).toReal (by rw [EReal.coe_toReal hfx (hf_bot x)])
    have h2 : c ≤ (-α)⁻¹ * (inner ℝ η₀ (A x) + α * (rμ - (f x).toReal)) :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hnegα_pos.le)
    have hlin : innerₗ E x (Astar y) = -((-α)⁻¹ * inner ℝ η₀ (A x)) := by
      rw [adj_inner_eq A x y]
      simp only [y, innerₗ_apply_apply, inner_neg_right, inner_smul_right, real_inner_comm]
    have hterm : (-α)⁻¹ * (inner ℝ η₀ (A x) + α * (rμ - (f x).toReal)) =
        (-α)⁻¹ * inner ℝ η₀ (A x) - (rμ - (f x).toReal) := by
      have hcancel : (-α)⁻¹ * α = -1 := by
        have : α = -(-α) := (neg_neg α).symm
        calc (-α)⁻¹ * α = (-α)⁻¹ * (-(-α)) := by rw [← this]
          _ = -((-α)⁻¹ * (-α)) := mul_neg _ _
          _ = -1 := by rw [inv_mul_cancel₀ hnegα_pos.ne']
      calc (-α)⁻¹ * (inner ℝ η₀ (A x) + α * (rμ - (f x).toReal))
          = (-α)⁻¹ * inner ℝ η₀ (A x) + ((-α)⁻¹ * α) * (rμ - (f x).toReal) := by ring
        _ = (-α)⁻¹ * inner ℝ η₀ (A x) - (rμ - (f x).toReal) := by rw [hcancel]; ring
    rw [← EReal.coe_toReal hfx (hf_bot x), ← EReal.coe_sub, EReal.coe_le_coe_iff, hlin]
    linarith
  have hyf_top : TauCeti.fenchelConjugate (innerₗ E) f (Astar y) ≠ ⊤ := by
    intro htop; rw [htop] at hfy_le; exact EReal.coe_ne_top _ (top_le_iff.mp hfy_le)
  have hyg_top : TauCeti.fenchelConjugate (innerₗ G) g (-y) ≠ ⊤ := by
    intro htop; rw [htop] at hgy_le; exact EReal.coe_ne_top _ (top_le_iff.mp hgy_le)
  have hyf_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ E) hx₀_dom (Astar y)
  have hyg_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ G) hAx₀_dom (-y)
  have hge_μ : μ ≤ -TauCeti.fenchelConjugate (innerₗ E) f (Astar y) -
      TauCeti.fenchelConjugate (innerₗ G) g (-y) := by
    rw [← hrμ, ← EReal.coe_toReal hyf_top hyf_bot, ← EReal.coe_toReal hyg_top hyg_bot,
      ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hfy_r : (TauCeti.fenchelConjugate (innerₗ E) f (Astar y)).toReal ≤ -rμ - c := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hyf_top hyf_bot]; exact hfy_le
    have hgy_r : (TauCeti.fenchelConjugate (innerₗ G) g (-y)).toReal ≤ c := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hyg_top hyg_bot]; exact hgy_le
    linarith
  have hle_μ := TauCeti.weak_fenchel_duality_le_iInf (innerₗ E) (innerₗ G) A Astar
    (adj_inner_eq A) hf_bot hg_bot hyf_top hyg_top
  have hgap : μ = -TauCeti.fenchelConjugate (innerₗ E) f (Astar y) -
      TauCeti.fenchelConjugate (innerₗ G) g (-y) := le_antisymm hge_μ hle_μ
  refine ⟨hμ_top, ⟨y, hyf_top, hyg_top, hgap⟩, ⟨y, ⟨hyf_top, hyg_top⟩, hgap.symm⟩, ?_⟩
  rintro _ ⟨z, ⟨hzf, hzg⟩, rfl⟩
  exact TauCeti.weak_fenchel_duality_le_iInf (innerₗ E) (innerₗ G) A Astar
    (adj_inner_eq A) hf_bot hg_bot hzf hzg

/-- Identity-operator specialization of `fenchel_rockafellar_duality_of_relativeInterior`. -/
theorem fenchel_rockafellar_duality_id_of_relativeInterior {f g : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2})
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (hqual : (intrinsicInterior ℝ {x : E | f x ≠ ⊤} ∩
      intrinsicInterior ℝ {w : E | g w ≠ ⊤}).Nonempty)
    (hμ_bot : (⨅ x : E, (f x + g x)) ≠ ⊥) :
    (⨅ x : E, (f x + g x)) ≠ ⊤ ∧
      (∃ y : E, TauCeti.fenchelConjugate (innerₗ E) f y ≠ ⊤ ∧
        TauCeti.fenchelConjugate (innerₗ E) g (-y) ≠ ⊤ ∧
        (⨅ x : E, (f x + g x)) =
          -TauCeti.fenchelConjugate (innerₗ E) f y -
            TauCeti.fenchelConjugate (innerₗ E) g (-y)) ∧
      IsGreatest ((fun y : E ↦
        -TauCeti.fenchelConjugate (innerₗ E) f y -
          TauCeti.fenchelConjugate (innerₗ E) g (-y)) ''
        {y : E | TauCeti.fenchelConjugate (innerₗ E) f y ≠ ⊤ ∧
          TauCeti.fenchelConjugate (innerₗ E) g (-y) ≠ ⊤})
        (⨅ x : E, (f x + g x)) := by
  have hq : HasRelativeInteriorQualification LinearMap.id f g := by
    obtain ⟨x₀, hx₀f, hx₀g⟩ := hqual
    exact ⟨x₀, hx₀f, hx₀g⟩
  have hadj_id : (ContinuousLinearMap.adjoint
      (LinearMap.id : E →ₗ[ℝ] E).toContinuousLinearMap).toLinearMap = LinearMap.id := by
    ext x
    apply ext_inner_left ℝ
    intro z
    have h := adj_inner_eq (LinearMap.id : E →ₗ[ℝ] E) z x
    simpa [innerₗ_apply_apply] using h
  have hres := fenchel_rockafellar_duality_of_relativeInterior LinearMap.id hf hg hf_bot hg_bot hq
    (by simpa using hμ_bot)
  simpa [hadj_id] using hres

private lemma convex_epigraph_sub_inner {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (y : E) :
    Convex ℝ {p : E × ℝ | f p.1 - (inner ℝ p.1 y : EReal) ≤ p.2} := by
  have h := (TauCeti.convex_epigraph_sub_dual_iff f (InnerProductSpace.toDual ℝ E y)).2 hf
  convert h using 3 with p
  simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]

omit [FiniteDimensional ℝ E] in
private lemma fenchelConjugate_sub_inner (f : E → EReal) (y z : E) :
    TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ f x - (inner ℝ x y : EReal)) z =
      TauCeti.fenchelConjugate (innerₗ E) f (z + y) := by
  rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply]
  refine iSup_congr fun x ↦ ?_
  simp only [innerₗ_apply_apply, inner_add_right]
  rw [EReal.sub_sub_coe_eq_add_coe_sub, ← EReal.coe_add]

/-- **Moreau–Rockafellar subdifferential chain rule under relative-interior qualification**
(Rockafellar, *Convex Analysis*, Theorem 23.9): if `f : E → EReal` and `g : G → EReal` have convex
real epigraphs, never take `⊥`, and satisfy `HasRelativeInteriorQualification A f g`, then
`∂(f + g ∘ A)(x) = ∂f(x) + A†(∂g(A x))` for every `x : E`. -/
theorem subdifferential_add_comp_eq_of_relativeInterior (A : E →ₗ[ℝ] G)
    {f : E → EReal} {g : G → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {q : G × ℝ | g q.1 ≤ q.2})
    (hf_bot : ∀ z, f z ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (hqual : HasRelativeInteriorQualification A f g) (x : E) :
    let Astar := (ContinuousLinearMap.adjoint A.toContinuousLinearMap).toLinearMap
    TauCeti.subdifferential (innerₗ E) (fun z ↦ f z + g (A z)) x =
      TauCeti.subdifferential (innerₗ E) f x +
        Astar '' TauCeti.subdifferential (innerₗ G) g (A x) := by
  dsimp only
  set Astar := (ContinuousLinearMap.adjoint A.toContinuousLinearMap).toLinearMap
  refine Subset.antisymm (fun ℓ hℓ ↦ ?_) ?_
  · have hsum_ne_top : f x + g (A x) ≠ ⊤ :=
      TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hℓ
    have hfx : f x ≠ ⊤ := fun htop ↦
      hsum_ne_top (by rw [htop, EReal.top_add_of_ne_bot (hg_bot (A x))])
    have hcomp_ne_top : g (A x) ≠ ⊤ := fun htop ↦
      hsum_ne_top (by rw [htop, EReal.add_top_of_ne_bot (hf_bot x)])
    let ft : E → EReal := fun z ↦ f z - (inner ℝ z ℓ : EReal)
    have hft_bot : ∀ z, ft z ≠ ⊥ := fun z ↦ by
      dsimp only [ft]; rw [sub_eq_add_neg, ← EReal.coe_neg]
      exact EReal.add_ne_bot_iff.2 ⟨hf_bot z, EReal.coe_ne_bot _⟩
    have hdom_ft : {z : E | ft z ≠ ⊤} = {z : E | f z ≠ ⊤} := by
      ext z
      dsimp only [mem_ofPred_eq, ft]
      rw [sub_eq_add_neg, ← EReal.coe_neg]
      exact ⟨fun h htop ↦ h (by rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]),
        fun h ↦ EReal.add_ne_top h (EReal.coe_ne_top _)⟩
    have hqual_ft : HasRelativeInteriorQualification A ft g := by
      simpa [hasRelativeInteriorQualification_iff, hdom_ft] using hqual
    have hmin_x : ∀ z : E, ft x + g (A x) ≤ ft z + g (A z) := by
      intro z
      have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ E) hℓ z
      dsimp only [ft]
      rw [← EReal.coe_toReal hfx (hf_bot x), ← EReal.coe_toReal hcomp_ne_top (hg_bot (A x))]
        at hsub ⊢
      rcases eq_or_ne (f z) ⊤ with hfz | hfz
      · rw [hfz, EReal.top_sub_coe, EReal.top_add_of_ne_bot (hg_bot (A z))]; exact le_top
      rcases eq_or_ne (g (A z)) ⊤ with hgz | hgz
      · rw [hgz, EReal.add_top_of_ne_bot (hft_bot z)]; exact le_top
      rw [← EReal.coe_toReal hfz (hf_bot z), ← EReal.coe_toReal hgz (hg_bot (A z))] at hsub ⊢
      simp only [innerₗ_apply_apply, inner_sub_left] at hsub
      norm_cast at hsub ⊢
      linarith
    have hμ_eq : (⨅ z : E, (ft z + g (A z))) = ft x + g (A x) :=
      le_antisymm (iInf_le (fun z ↦ ft z + g (A z)) x) (le_iInf hmin_x)
    have hμ_bot : (⨅ z : E, (ft z + g (A z))) ≠ ⊥ := by
      rw [hμ_eq]
      exact EReal.add_ne_bot_iff.2 ⟨hft_bot x, hg_bot (A x)⟩
    obtain ⟨_, ⟨y, hyf, hyg, hgap⟩, -⟩ :=
      fenchel_rockafellar_duality_of_relativeInterior A (convex_epigraph_sub_inner hf ℓ) hg
        hft_bot hg_bot hqual_ft hμ_bot
    rw [hμ_eq] at hgap
    have hft_x_top : ft x ≠ ⊤ := by
      dsimp only [ft]; rw [sub_eq_add_neg, ← EReal.coe_neg]
      exact EReal.add_ne_top hfx (EReal.coe_ne_top _)
    obtain ⟨hsub_ft, hsub_g⟩ :=
      (TauCeti.kuhn_tucker_fenchel_iff (innerₗ E) (innerₗ G) A Astar
        (adj_inner_eq A) hft_bot hg_bot x y).1
        ⟨hft_x_top, hcomp_ne_top, hyf, hyg, hgap⟩
    have hsub_f : ℓ + Astar y ∈ TauCeti.subdifferential (innerₗ E) f x := by
      rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq] at hsub_ft ⊢
      rw [fenchelConjugate_sub_inner] at hsub_ft hyf
      have hadd : Astar y + ℓ = ℓ + Astar y := add_comm _ _
      rw [hadd] at hsub_ft hyf
      dsimp only [ft] at hsub_ft
      rw [← EReal.coe_toReal hfx (hf_bot x),
        ← EReal.coe_toReal hyf
          (TauCeti.fenchelConjugate_ne_bot (innerₗ E) hfx (ℓ + Astar y))] at hsub_ft ⊢
      simp only [innerₗ_apply_apply, inner_add_right] at hsub_ft ⊢
      norm_cast at hsub_ft ⊢
      linarith
    refine ⟨ℓ + Astar y, hsub_f, Astar (-y), ⟨-y, hsub_g, rfl⟩, ?_⟩
    rw [map_neg]
    change (ℓ + Astar y) + -Astar y = ℓ
    exact add_neg_cancel_right ℓ (Astar y)
  · rintro _ ⟨u, hu, _, ⟨z, hz, rfl⟩, rfl⟩
    have hcomp := TauCeti.image_subdifferential_comp_subset (innerₗ E) (innerₗ G)
      A Astar (adj_inner_eq A) g x ⟨z, hz, rfl⟩
    exact TauCeti.subdifferential_add_subset (innerₗ E) f (fun w ↦ g (A w)) x
      (Set.add_mem_add hu hcomp)

/-- **Moreau–Rockafellar subdifferential sum rule under relative-interior qualification**
(Rockafellar, *Convex Analysis*, Theorem 23.8): if `f, g : E → EReal` have convex real epigraphs,
never take `⊥`, and `intrinsicInterior ℝ {x | f x ≠ ⊤} ∩ intrinsicInterior ℝ {w | g w ≠ ⊤} ≠ ∅`,
then `∂(f + g)(x) = ∂f(x) + ∂g(x)` for every `x : E`. -/
theorem subdifferential_add_eq_of_relativeInterior {f g : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2})
    (hf_bot : ∀ z, f z ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (hqual : (intrinsicInterior ℝ {x : E | f x ≠ ⊤} ∩
      intrinsicInterior ℝ {w : E | g w ≠ ⊤}).Nonempty) (x : E) :
    TauCeti.subdifferential (innerₗ E) (f + g) x =
      TauCeti.subdifferential (innerₗ E) f x +
        TauCeti.subdifferential (innerₗ E) g x := by
  have hq : HasRelativeInteriorQualification LinearMap.id f g := by
    obtain ⟨x₀, hx₀f, hx₀g⟩ := hqual
    exact ⟨x₀, hx₀f, hx₀g⟩
  have hadj_id : (ContinuousLinearMap.adjoint
      (LinearMap.id : E →ₗ[ℝ] E).toContinuousLinearMap).toLinearMap = LinearMap.id := by
    ext z; apply ext_inner_left ℝ; intro w
    simpa [innerₗ_apply_apply] using adj_inner_eq (LinearMap.id : E →ₗ[ℝ] E) w z
  have h := subdifferential_add_comp_eq_of_relativeInterior LinearMap.id hf hg hf_bot hg_bot hq x
  simp only [LinearMap.id_coe, id_eq, hadj_id] at h
  rw [Set.image_id'] at h
  change TauCeti.subdifferential (innerₗ E) (fun z ↦ f z + g z) x = _
  exact h

/-- **Exact conjugate infimal convolution under relative-interior qualification** (Rockafellar,
*Convex Analysis*, Theorem 16.4): if `f, g : E → EReal` have convex real epigraphs, never take `⊥`,
and `intrinsicInterior ℝ {x | f x ≠ ⊤} ∩ intrinsicInterior ℝ {w | g w ≠ ⊤} ≠ ∅`, then
`(f + g)⋆ = f⋆ □ g⋆` and the infimal convolution is attained at every `y : E` with `(f + g)⋆ y ≠ ⊤`.
-/
theorem fenchelConjugate_add_eq_infimalConv_of_relativeInterior {f g : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2})
    (hf_bot : ∀ z, f z ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (hqual : (intrinsicInterior ℝ {x : E | f x ≠ ⊤} ∩
      intrinsicInterior ℝ {w : E | g w ≠ ⊤}).Nonempty) :
    TauCeti.fenchelConjugate (innerₗ E) (f + g) =
        TauCeti.infimalConv (TauCeti.fenchelConjugate (innerₗ E) f)
          (TauCeti.fenchelConjugate (innerₗ E) g) ∧
      ∀ y : E, TauCeti.fenchelConjugate (innerₗ E) (f + g) y ≠ ⊤ →
        TauCeti.IsExactInfimalConv (TauCeti.fenchelConjugate (innerₗ E) f)
          (TauCeti.fenchelConjugate (innerₗ E) g) y := by
  obtain ⟨x₀, hx₀f, hx₀g⟩ := hqual
  have hx₀f_dom : f x₀ ≠ ⊤ := intrinsicInterior_subset (𝕜 := ℝ) hx₀f
  have hx₀g_dom : g x₀ ≠ ⊤ := intrinsicInterior_subset (𝕜 := ℝ) hx₀g
  have hattain : ∀ y : E, TauCeti.fenchelConjugate (innerₗ E) (f + g) y ≠ ⊤ →
      ∃ z : E, TauCeti.fenchelConjugate (innerₗ E) (f + g) y =
        TauCeti.fenchelConjugate (innerₗ E) f z +
          TauCeti.fenchelConjugate (innerₗ E) g (y - z) := by
    intro y hy
    have hy_bot : TauCeti.fenchelConjugate (innerₗ E) (f + g) y ≠ ⊥ := by
      apply TauCeti.fenchelConjugate_ne_bot (innerₗ E)
      exact EReal.add_ne_top hx₀f_dom hx₀g_dom
    let ft : E → EReal := fun z ↦ f z - (inner ℝ z y : EReal)
    have hft_bot : ∀ z, ft z ≠ ⊥ := fun z ↦ by
      dsimp only [ft]; rw [sub_eq_add_neg, ← EReal.coe_neg]
      exact EReal.add_ne_bot_iff.2 ⟨hf_bot z, EReal.coe_ne_bot _⟩
    have hdom_ft : {z : E | ft z ≠ ⊤} = {z : E | f z ≠ ⊤} := by
      ext z
      dsimp only [mem_ofPred_eq, ft]
      rw [sub_eq_add_neg, ← EReal.coe_neg]
      exact ⟨fun h htop ↦ h (by rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]),
        fun h ↦ EReal.add_ne_top h (EReal.coe_ne_top _)⟩
    have hinf_eq : (⨅ z : E, (ft z + g z)) =
        -TauCeti.fenchelConjugate (innerₗ E) (f + g) y := by
      have hneg : -(⨆ z, ((innerₗ E z y : ℝ) : EReal) - (f + g) z) =
          ⨅ z, -(((innerₗ E z y : ℝ) : EReal) - (f + g) z) :=
        OrderIso.map_iSup EReal.negOrderIso _
      rw [TauCeti.fenchelConjugate_apply, hneg]
      refine iInf_congr fun z ↦ ?_
      simp only [ft, Pi.add_apply, innerₗ_apply_apply]
      rw [EReal.neg_coe_sub, EReal.sub_coe_add_eq_add_sub]
    have hμ_bot : (⨅ z : E, (ft z + g z)) ≠ ⊥ := by
      rw [hinf_eq, ne_eq, EReal.neg_eq_bot_iff]; exact hy
    obtain ⟨_, ⟨ψ, hψ_ft, hψ_g, hgap⟩, -⟩ :=
      fenchel_rockafellar_duality_id_of_relativeInterior (convex_epigraph_sub_inner hf y) hg
        hft_bot hg_bot (by rw [hdom_ft]; exact ⟨x₀, hx₀f, hx₀g⟩) hμ_bot
    rw [hinf_eq, fenchelConjugate_sub_inner f y ψ] at hgap
    rw [fenchelConjugate_sub_inner f y ψ] at hψ_ft
    have hfb := TauCeti.fenchelConjugate_ne_bot (innerₗ E) hx₀f_dom (ψ + y)
    have hgb := TauCeti.fenchelConjugate_ne_bot (innerₗ E) hx₀g_dom (-ψ)
    refine ⟨ψ + y, ?_⟩
    rw [show y - (ψ + y) = -ψ by abel]
    rw [← EReal.coe_toReal hy hy_bot, ← EReal.coe_toReal hψ_ft hfb, ← EReal.coe_toReal hψ_g hgb]
      at hgap ⊢
    norm_cast at hgap ⊢
    linarith
  refine ⟨funext fun y ↦ ?_, fun y hy ↦ ?_⟩
  · have hle := TauCeti.fenchelConjugate_add_le_infimalConv (innerₗ E) hf_bot hg_bot
      ⟨x₀, hx₀f_dom, hx₀g_dom⟩ y
    rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ E) (f + g) y) ⊤ with htop | hne_top
    · exact le_antisymm hle (htop ▸ le_top)
    · obtain ⟨z, hz⟩ := hattain y hne_top
      exact le_antisymm hle (hz ▸ TauCeti.infimalConv_le _ _ y z)
  · obtain ⟨z, hz⟩ := hattain y hy
    refine TauCeti.isExactInfimalConv_iff.2 ⟨z, ?_⟩
    have hle := TauCeti.fenchelConjugate_add_le_infimalConv (innerₗ E) hf_bot hg_bot
      ⟨x₀, hx₀f_dom, hx₀g_dom⟩ y
    have hge : TauCeti.infimalConv (TauCeti.fenchelConjugate (innerₗ E) f)
        (TauCeti.fenchelConjugate (innerₗ E) g) y ≤
        TauCeti.fenchelConjugate (innerₗ E) (f + g) y :=
      hz ▸ TauCeti.infimalConv_le _ _ y z
    exact (le_antisymm hge hle).trans hz

end StrongDualityAndCalculus

end ConvexAnalysis

end
