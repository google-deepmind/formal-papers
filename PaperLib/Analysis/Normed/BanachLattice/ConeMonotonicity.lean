/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.Gateaux
public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Intrinsic

import Mathlib.Analysis.Convex.Topology

/-!
# Cone Monotonicity and Amann's Criterion for Convex Maps on Ordered Normed Spaces

This module establishes Amann's differential criterion for order monotonicity (isotonicity) of
convex maps between ordered real normed spaces whose target positive cone is closed, together with
the finite-dimensional relative-interior (`intrinsicInterior`) extension and sharpness
counterexamples:

1. **General forward rule (`MonotoneOn.isPositiveLinearMap_gateauxDeriv`)**: if `Φ : E → F` is
   monotone on `C` and Gâteaux differentiable at `a ∈ interior C`, then `gateauxDeriv ℝ Φ a` is a
   positive linear map (no convexity required).
2. **Convex first-order supporting bound (`ConvexOn.gateauxDeriv_apply_le_sub`)**: for an
   `F`-valued convex map `Φ` on `C` with closed positive cone in `F`, every Gâteaux derivative
   within `C` at `x ∈ C` satisfies `Φ x + f' (y - x) ≤ Φ y` for all `y ∈ C`.
3. **Amann's monotonicity criterion (`ConvexOn.isPositiveLinearMap_gateauxDeriv_iff_monotoneOn`)**:
   when `C` is convex with `(interior C).Nonempty`, `Φ` is continuous on `C`, and `Φ` is Gâteaux
   differentiable on `interior C`, `Φ` is monotone on `C` if and only if `gateauxDeriv ℝ Φ a` is
   a positive linear map for every `a ∈ interior C` (Amann 1974, Prop. 3.2), with an open-set
   variant dropping continuity.
4. **Intrinsic-interior criterion**
   (`ConvexOn.gateauxDeriv_nonneg_intrinsicInterior_iff_monotoneOn`):
   replacing `interior C` by `intrinsicInterior ℝ C` with directional positivity restricted to
   `(affineSpan ℝ C).direction` recovers the criterion on convex subsets of finite-dimensional
   spaces without full-dimensional interior.
5. **Sharpness counterexamples**: boundary discontinuity on `[0, 1]`, empty interior on
   `ℝ × {0}`, and ambient non-tangent directions on `Fin 2 → ℝ`.

## Main declarations

* `MonotoneOn.isPositiveLinearMap_gateauxDeriv`,
  `MonotoneOn.gateauxDeriv_nonneg_intrinsicInterior`: necessity of Gâteaux-derivative positivity on
  interiors and intrinsic interiors.
* `ConvexOn.gateauxDeriv_apply_le_sub`: supporting linear minorant for vector-valued convex maps.
* `ConvexOn.monotoneOn_of_isPositiveLinearMap_gateauxDeriv`,
  `ConvexOn.isPositiveLinearMap_gateauxDeriv_iff_monotoneOn`,
  `ConvexOn.isPositiveLinearMap_gateauxDeriv_iff_monotoneOn_of_isOpen`: Amann's monotonicity
  criterion on interior and open convex domains.
* `ConvexOn.monotoneOn_of_gateauxDeriv_nonneg_intrinsicInterior`,
  `ConvexOn.gateauxDeriv_nonneg_intrinsicInterior_iff_monotoneOn`: intrinsic-interior variant.
* `ConvexOn.exists_not_monotoneOn_of_not_continuousOn`,
  `ConvexOn.exists_not_monotoneOn_of_empty_interior`,
  `ConvexOn.exists_not_isPositiveLinearMap_gateauxDeriv_on_intrinsicInterior`: sharpness witnesses.

## References

* Geanina Maria Lachescu, Ionel Roventa, *The Hardy-Littlewood-Polya inequality of majorization
  in the context of w-m-star-convex functions*, arXiv:2207.08058 (2022) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Set Topology

/-! ### Forward Positivity of Gâteaux Derivatives of Monotone Maps -/

section ForwardPositivity

variable {E F : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E] [IsOrderedAddMonoid E]
  [PosSMulMono ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [PartialOrder F] [IsOrderedAddMonoid F]
  [PosSMulMono ℝ F] [OrderClosedTopology F]

/-- If `Φ : E → F` is monotone on `C` and Gâteaux differentiable at `a ∈ interior C`, then its
Gâteaux derivative `gateauxDeriv ℝ Φ a` is a positive linear map
(`0 ≤ v → 0 ≤ gateauxDeriv ℝ Φ a v`). Convexity of `Φ` or `C` is not required. -/
theorem MonotoneOn.isPositiveLinearMap_gateauxDeriv {C : Set E} {Φ : E → F}
    (hmono : MonotoneOn Φ C) {a : E} (ha : a ∈ interior C)
    (hdiff : GateauxDifferentiableAt ℝ Φ a) :
    IsPositiveLinearMap (gateauxDeriv ℝ Φ a) := by
  intro v hv
  have hline : HasLineDerivAt ℝ Φ (gateauxDeriv ℝ Φ a v) a v :=
    hdiff.hasGateauxDerivAt v
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (Φ (a + t • v) - Φ a)) (𝓝[>] 0)
      (𝓝 (gateauxDeriv ℝ Φ a v)) := by
    have hslope := (hasDerivAt_iff_tendsto_slope_left_right.mp hline).2
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [slope_def_module, sub_zero]
  have hcont : ContinuousAt (fun t : ℝ ↦ a + t • v) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hev_mem : ∀ᶠ t : ℝ in 𝓝[>] 0, a + t • v ∈ C := by
    have hnhds : {t : ℝ | a + t • v ∈ interior C} ∈ 𝓝 (0 : ℝ) :=
      hcont.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds ha)
    filter_upwards [nhdsWithin_le_nhds hnhds] with t ht
    exact interior_subset ht
  have haC : a ∈ C := interior_subset ha
  have hev_nonneg : ∀ᶠ t : ℝ in 𝓝[>] 0, (0 : F) ≤ t⁻¹ • (Φ (a + t • v) - Φ a) := by
    filter_upwards [self_mem_nhdsWithin, hev_mem] with t ht hmem
    have hle : a ≤ a + t • v := le_add_of_nonneg_right (smul_nonneg ht.le hv)
    exact smul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (hmono haC hmem hle))
  exact ge_of_tendsto htend hev_nonneg

/-- If `Φ : E → F` is monotone on `C` and Gâteaux differentiable at `a ∈ intrinsicInterior ℝ C`,
then `gateauxDeriv ℝ Φ a` maps every nonnegative vector `v ∈ (affineSpan ℝ C).direction` into
the positive cone `{y : F | 0 ≤ y}`. -/
theorem MonotoneOn.gateauxDeriv_nonneg_intrinsicInterior {C : Set E} {Φ : E → F}
    (hmono : MonotoneOn Φ C) {a : E} (ha : a ∈ intrinsicInterior ℝ C)
    (hdiff : GateauxDifferentiableAt ℝ Φ a) {v : E}
    (hv_dir : v ∈ (affineSpan ℝ C).direction) (hv : 0 ≤ v) :
    0 ≤ gateauxDeriv ℝ Φ a v := by
  have hline : HasLineDerivAt ℝ Φ (gateauxDeriv ℝ Φ a v) a v :=
    hdiff.hasGateauxDerivAt v
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (Φ (a + t • v) - Φ a)) (𝓝[>] 0)
      (𝓝 (gateauxDeriv ℝ Φ a v)) := by
    have hslope := (hasDerivAt_iff_tendsto_slope_left_right.mp hline).2
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [slope_def_module, sub_zero]
  rcases mem_intrinsicInterior.mp ha with ⟨aA, haA, rfl⟩
  have hmem_span : ∀ t : ℝ, (aA : E) + t • v ∈ affineSpan ℝ C := fun t ↦ by
    rw [add_comm, ← vadd_eq_add]
    exact AffineSubspace.vadd_mem_of_mem_direction
      ((affineSpan ℝ C).direction.smul_mem t hv_dir) aA.property
  have hmap : Continuous (fun t : ℝ ↦ (⟨(aA : E) + t • v, hmem_span t⟩ : affineSpan ℝ C)) :=
    Continuous.subtype_mk (continuous_const.add (continuous_id.smul continuous_const)) _
  have hev_mem : ∀ᶠ t : ℝ in 𝓝[>] 0, (aA : E) + t • v ∈ C := by
    have hpre : {t : ℝ | (⟨(aA : E) + t • v, hmem_span t⟩ : affineSpan ℝ C) ∈
        interior ((↑) ⁻¹' C : Set (affineSpan ℝ C))} ∈ 𝓝 (0 : ℝ) := by
      refine hmap.continuousAt.preimage_mem_nhds ?_
      simpa using isOpen_interior.mem_nhds haA
    filter_upwards [nhdsWithin_le_nhds hpre] with t ht
    exact (interior_subset ht : (⟨(aA : E) + t • v, hmem_span t⟩ : affineSpan ℝ C) ∈
      ((↑) ⁻¹' C : Set (affineSpan ℝ C)))
  have haC : (aA : E) ∈ C :=
    (interior_subset haA : aA ∈ ((↑) ⁻¹' C : Set (affineSpan ℝ C)))
  have hev_nonneg : ∀ᶠ t : ℝ in 𝓝[>] 0, (0 : F) ≤ t⁻¹ • (Φ ((aA : E) + t • v) - Φ aA) := by
    filter_upwards [self_mem_nhdsWithin, hev_mem] with t ht hmem
    have hle : (aA : E) ≤ (aA : E) + t • v := le_add_of_nonneg_right (smul_nonneg ht.le hv)
    exact smul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (hmono haC hmem hle))
  exact ge_of_tendsto htend hev_nonneg

end ForwardPositivity

/-! ### First-Order Convex Subgradient Bound and Amann's Monotonicity Criterion -/

section AmannCriterion

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [PartialOrder F] [IsOrderedAddMonoid F]
  [PosSMulMono ℝ F] [OrderClosedTopology F]

/-- Supporting linear minorant for an `F`-valued convex function: if `Φ : E → F` is convex on `C`
and has Gâteaux derivative `f'` within `C` at `x ∈ C`, and `F` has a closed positive cone, then
`Φ x + f' (y - x) ≤ Φ y` for every `y ∈ C`. -/
theorem ConvexOn.gateauxDeriv_apply_le_sub {C : Set E} {Φ : E → F}
    (hΦ : ConvexOn ℝ C Φ) {f' : E →L[ℝ] F} {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    (hf' : HasGateauxDerivWithinAt Φ f' C x) :
    Φ x + f' (y - x) ≤ Φ y := by
  have hline : HasLineDerivWithinAt ℝ Φ (f' (y - x)) C x (y - x) := hf' (y - x)
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hline)
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  have h0 : ∀ᶠ t : ℝ in 𝓝[>] 0, (0 : ℝ) < t := self_mem_nhdsWithin
  have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[((fun t : ℝ ↦ x + t • (y - x)) ⁻¹' C) \ {0}] 0 := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
    filter_upwards [h0, h1] with t ht0 ht1
    refine ⟨?_, ne_of_gt ht0⟩
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by module
    rw [Set.mem_preimage, hcomb]
    exact hΦ.1 hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (Φ (x + t • (y - x)) - Φ x)) (𝓝[>] 0)
      (𝓝 (f' (y - x))) := by
    refine (hslope.mono_left hsub).congr' ?_
    filter_upwards [h0] with t ht0
    simp [slope_def_module, sub_zero]
  have hev_le : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • (Φ (x + t • (y - x)) - Φ x) ≤ Φ y - Φ x := by
    filter_upwards [h0, h1] with t ht0 ht1
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by module
    have hconv := hΦ.2 hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    rw [← hcomb] at hconv
    have hdiff : Φ (x + t • (y - x)) - Φ x ≤ t • (Φ y - Φ x) := by
      have hrew : (1 - t) • Φ x + t • Φ y - Φ x = t • (Φ y - Φ x) := by module
      exact (sub_le_sub_right hconv (Φ x)).trans_eq hrew
    have hmul := smul_le_smul_of_nonneg_left hdiff (inv_nonneg.mpr ht0.le)
    simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt ht0)] using hmul
  exact add_le_of_le_sub_left (le_of_tendsto htend hev_le)

section OrderedDomain

variable [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]

/-- **Amann's monotonicity criterion (sufficient direction)**: if `C ⊆ E` is convex with
`(interior C).Nonempty`, `Φ : E → F` is convex and continuous on `C`, Gâteaux differentiable on
`interior C`, and `gateauxDeriv ℝ Φ a` is a positive linear map for every `a ∈ interior C`, then
`Φ` is monotone on `C`. -/
theorem ConvexOn.monotoneOn_of_isPositiveLinearMap_gateauxDeriv {C : Set E} {Φ : E → F}
    (hΦ : ConvexOn ℝ C Φ) (hcont : ContinuousOn Φ C) (hne : (interior C).Nonempty)
    (hdiff : ∀ a ∈ interior C, GateauxDifferentiableAt ℝ Φ a)
    (hpos : ∀ a ∈ interior C, IsPositiveLinearMap (gateauxDeriv ℝ Φ a)) :
    MonotoneOn Φ C := by
  obtain ⟨z, hz⟩ := hne
  have hmono_int : MonotoneOn Φ (interior C) := by
    intro u hu v hv huv
    have hsub := hΦ.gateauxDeriv_apply_le_sub (interior_subset hu) (interior_subset hv)
      ((hdiff u hu).hasGateauxDerivAt.hasGateauxDerivWithinAt C)
    have hnn : (0 : F) ≤ gateauxDeriv ℝ Φ u (v - u) :=
      hpos u hu (sub_nonneg.mpr huv)
    exact hsub.trans' (le_add_of_nonneg_right hnn)
  intro x hx y hy hxy
  let seqX : ℕ → E := fun n ↦ (1 - (1 / ((n : ℝ) + 2))) • x + (1 / ((n : ℝ) + 2)) • z
  let seqY : ℕ → E := fun n ↦ (1 - (1 / ((n : ℝ) + 2))) • y + (1 / ((n : ℝ) + 2)) • z
  have hseqX_int : ∀ n : ℕ, seqX n ∈ interior C := fun n ↦ by
    have ht : (1 / ((n : ℝ) + 2)) ∈ Ioc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
    have hrew : seqX n = x + (1 / ((n : ℝ) + 2)) • (z - x) := by dsimp [seqX]; module
    rw [hrew]
    exact hΦ.1.add_smul_sub_mem_interior hx hz ht
  have hseqY_int : ∀ n : ℕ, seqY n ∈ interior C := fun n ↦ by
    have ht : (1 / ((n : ℝ) + 2)) ∈ Ioc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
    have hrew : seqY n = y + (1 / ((n : ℝ) + 2)) • (z - y) := by dsimp [seqY]; module
    rw [hrew]
    exact hΦ.1.add_smul_sub_mem_interior hy hz ht
  have hle_seq : ∀ n : ℕ, Φ (seqX n) ≤ Φ (seqY n) := fun n ↦ by
    refine hmono_int (hseqX_int n) (hseqY_int n) ?_
    have hc : (0 : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2) := by
      have : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    exact add_le_add_left (smul_le_smul_of_nonneg_left hxy hc) _
  have htend_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  have htend_X : Tendsto seqX atTop (𝓝 x) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 - (1 / ((n : ℝ) + 2))) • x) atTop
        (𝓝 (((1 : ℝ) - 0) • x)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub htend_inv).smul tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) • z) atTop (𝓝 ((0 : ℝ) • z)) :=
      htend_inv.smul tendsto_const_nhds
    simpa [seqX] using h1.add h2
  have htend_Y : Tendsto seqY atTop (𝓝 y) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 - (1 / ((n : ℝ) + 2))) • y) atTop
        (𝓝 (((1 : ℝ) - 0) • y)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub htend_inv).smul tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) • z) atTop (𝓝 ((0 : ℝ) • z)) :=
      htend_inv.smul tendsto_const_nhds
    simpa [seqY] using h1.add h2
  have hPhiX : Tendsto (fun n : ℕ ↦ Φ (seqX n)) atTop (𝓝 (Φ x)) :=
    (hcont.continuousWithinAt hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_X
        (Eventually.of_forall fun n ↦ interior_subset (hseqX_int n)))
  have hPhiY : Tendsto (fun n : ℕ ↦ Φ (seqY n)) atTop (𝓝 (Φ y)) :=
    (hcont.continuousWithinAt hy).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_Y
        (Eventually.of_forall fun n ↦ interior_subset (hseqY_int n)))
  exact le_of_tendsto_of_tendsto hPhiX hPhiY (Eventually.of_forall hle_seq)

/-- **Amann's monotonicity criterion**: let `C ⊆ E` be a convex set with `(interior C).Nonempty`,
and let `Φ : E → F` be convex and continuous on `C` and Gâteaux differentiable on `interior C`.
Assuming the positive cone of `F` is closed, `Φ` is monotone on `C` if and only if
`gateauxDeriv ℝ Φ a` is a positive linear map for all `a ∈ interior C`. -/
theorem ConvexOn.isPositiveLinearMap_gateauxDeriv_iff_monotoneOn {C : Set E} {Φ : E → F}
    (hΦ : ConvexOn ℝ C Φ) (hcont : ContinuousOn Φ C) (hne : (interior C).Nonempty)
    (hdiff : ∀ a ∈ interior C, GateauxDifferentiableAt ℝ Φ a) :
    MonotoneOn Φ C ↔ ∀ a ∈ interior C, IsPositiveLinearMap (gateauxDeriv ℝ Φ a) :=
  ⟨fun hmono a ha ↦ hmono.isPositiveLinearMap_gateauxDeriv ha (hdiff a ha),
    fun hpos ↦ hΦ.monotoneOn_of_isPositiveLinearMap_gateauxDeriv hcont hne hdiff hpos⟩

/-- Open-domain variant of Amann's monotonicity criterion: when `C` is open and convex and `Φ` is
convex and Gâteaux differentiable on `C`, monotonicity on `C` is equivalent to positivity of
`gateauxDeriv ℝ Φ a` for all `a ∈ C` (without assuming `ContinuousOn Φ C`). -/
theorem ConvexOn.isPositiveLinearMap_gateauxDeriv_iff_monotoneOn_of_isOpen {C : Set E}
    {Φ : E → F} (hC : IsOpen C) (hΦ : ConvexOn ℝ C Φ)
    (hdiff : ∀ a ∈ C, GateauxDifferentiableAt ℝ Φ a) :
    MonotoneOn Φ C ↔ ∀ a ∈ C, IsPositiveLinearMap (gateauxDeriv ℝ Φ a) := by
  constructor
  · intro hmono a ha
    exact hmono.isPositiveLinearMap_gateauxDeriv (by rwa [hC.interior_eq]) (hdiff a ha)
  · intro hpos u hu v hv huv
    have hsub := hΦ.gateauxDeriv_apply_le_sub hu hv
      ((hdiff u hu).hasGateauxDerivAt.hasGateauxDerivWithinAt C)
    have hnn : (0 : F) ≤ gateauxDeriv ℝ Φ u (v - u) := hpos u hu (sub_nonneg.mpr huv)
    exact hsub.trans' (le_add_of_nonneg_right hnn)

/-- Intrinsic-interior sufficient criterion for monotonicity: when `C` is convex with
`(intrinsicInterior ℝ C).Nonempty`, `Φ` is convex and continuous on `C`, Gâteaux differentiable on
`intrinsicInterior ℝ C`, and `gateauxDeriv ℝ Φ a v ≥ 0` for all `a ∈ intrinsicInterior ℝ C` and
all nonnegative `v ∈ (affineSpan ℝ C).direction`, `Φ` is monotone on `C`. -/
theorem ConvexOn.monotoneOn_of_gateauxDeriv_nonneg_intrinsicInterior {C : Set E} {Φ : E → F}
    (hΦ : ConvexOn ℝ C Φ) (hcont : ContinuousOn Φ C) (hne : (intrinsicInterior ℝ C).Nonempty)
    (hdiff : ∀ a ∈ intrinsicInterior ℝ C, GateauxDifferentiableAt ℝ Φ a)
    (hpos : ∀ a ∈ intrinsicInterior ℝ C, ∀ v ∈ (affineSpan ℝ C).direction,
      0 ≤ v → 0 ≤ gateauxDeriv ℝ Φ a v) :
    MonotoneOn Φ C := by
  obtain ⟨z, hz⟩ := hne
  have hmono_ri : MonotoneOn Φ (intrinsicInterior ℝ C) := by
    intro u hu v hv huv
    have hsub := hΦ.gateauxDeriv_apply_le_sub (intrinsicInterior_subset hu)
      (intrinsicInterior_subset hv)
      ((hdiff u hu).hasGateauxDerivAt.hasGateauxDerivWithinAt C)
    have hvdir : v - u ∈ (affineSpan ℝ C).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C (intrinsicInterior_subset hv))
        (subset_affineSpan ℝ C (intrinsicInterior_subset hu))
    have hnn : (0 : F) ≤ gateauxDeriv ℝ Φ u (v - u) :=
      hpos u hu (v - u) hvdir (sub_nonneg.mpr huv)
    exact hsub.trans' (le_add_of_nonneg_right hnn)
  intro x hx y hy hxy
  let seqX : ℕ → E := fun n ↦ (1 - (1 / ((n : ℝ) + 2))) • x + (1 / ((n : ℝ) + 2)) • z
  let seqY : ℕ → E := fun n ↦ (1 - (1 / ((n : ℝ) + 2))) • y + (1 / ((n : ℝ) + 2)) • z
  have hseqX_ri : ∀ n : ℕ, seqX n ∈ intrinsicInterior ℝ C := fun n ↦ by
    have hopen : seqX n ∈ openSegment ℝ z x := by
      refine ⟨1 / ((n : ℝ) + 2), 1 - 1 / ((n : ℝ) + 2), by positivity, ?_, by ring, ?_⟩
      · have : 1 / ((n : ℝ) + 2) < 1 := div_lt_one (by positivity) |>.mpr (by linarith)
        linarith
      · dsimp [seqX]; rw [add_comm]
    exact hΦ.1.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hz
      (subset_intrinsicClosure hx) hopen
  have hseqY_ri : ∀ n : ℕ, seqY n ∈ intrinsicInterior ℝ C := fun n ↦ by
    have hopen : seqY n ∈ openSegment ℝ z y := by
      refine ⟨1 / ((n : ℝ) + 2), 1 - 1 / ((n : ℝ) + 2), by positivity, ?_, by ring, ?_⟩
      · have : 1 / ((n : ℝ) + 2) < 1 := div_lt_one (by positivity) |>.mpr (by linarith)
        linarith
      · dsimp [seqY]; rw [add_comm]
    exact hΦ.1.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hz
      (subset_intrinsicClosure hy) hopen
  have hle_seq : ∀ n : ℕ, Φ (seqX n) ≤ Φ (seqY n) := fun n ↦ by
    refine hmono_ri (hseqX_ri n) (hseqY_ri n) ?_
    have hc : (0 : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2) := by
      have : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    exact add_le_add_left (smul_le_smul_of_nonneg_left hxy hc) _
  have htend_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  have htend_X : Tendsto seqX atTop (𝓝 x) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 - (1 / ((n : ℝ) + 2))) • x) atTop
        (𝓝 (((1 : ℝ) - 0) • x)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub htend_inv).smul tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) • z) atTop (𝓝 ((0 : ℝ) • z)) :=
      htend_inv.smul tendsto_const_nhds
    simpa [seqX] using h1.add h2
  have htend_Y : Tendsto seqY atTop (𝓝 y) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 - (1 / ((n : ℝ) + 2))) • y) atTop
        (𝓝 (((1 : ℝ) - 0) • y)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub htend_inv).smul tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) • z) atTop (𝓝 ((0 : ℝ) • z)) :=
      htend_inv.smul tendsto_const_nhds
    simpa [seqY] using h1.add h2
  have hPhiX : Tendsto (fun n : ℕ ↦ Φ (seqX n)) atTop (𝓝 (Φ x)) :=
    (hcont.continuousWithinAt hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_X
        (Eventually.of_forall fun n ↦ intrinsicInterior_subset (hseqX_ri n)))
  have hPhiY : Tendsto (fun n : ℕ ↦ Φ (seqY n)) atTop (𝓝 (Φ y)) :=
    (hcont.continuousWithinAt hy).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_Y
        (Eventually.of_forall fun n ↦ intrinsicInterior_subset (hseqY_ri n)))
  exact le_of_tendsto_of_tendsto hPhiX hPhiY (Eventually.of_forall hle_seq)

/-- Finite-dimensional intrinsic-interior characterization of monotonicity: when `E` is finite
dimensional and `C ⊆ E` is nonempty and convex, a continuous convex map `Φ : E → F` that is
Gâteaux differentiable on `intrinsicInterior ℝ C` is monotone on `C` if and only if
`gateauxDeriv ℝ Φ a v ≥ 0` for all `a ∈ intrinsicInterior ℝ C` and all nonnegative
`v ∈ (affineSpan ℝ C).direction`. -/
theorem ConvexOn.gateauxDeriv_nonneg_intrinsicInterior_iff_monotoneOn [FiniteDimensional ℝ E]
    {C : Set E} {Φ : E → F} (hΦ : ConvexOn ℝ C Φ) (hcont : ContinuousOn Φ C)
    (hne : C.Nonempty) (hdiff : ∀ a ∈ intrinsicInterior ℝ C, GateauxDifferentiableAt ℝ Φ a) :
    MonotoneOn Φ C ↔ ∀ a ∈ intrinsicInterior ℝ C,
      ∀ v ∈ (affineSpan ℝ C).direction, 0 ≤ v → 0 ≤ gateauxDeriv ℝ Φ a v :=
  ⟨fun hmono a ha _ hv_dir hv ↦
      hmono.gateauxDeriv_nonneg_intrinsicInterior ha (hdiff a ha) hv_dir hv,
    fun hpos ↦ hΦ.monotoneOn_of_gateauxDeriv_nonneg_intrinsicInterior hcont
      (hne.intrinsicInterior hΦ.1) hdiff hpos⟩

end OrderedDomain

/-! ### Sharpness and Non-Vacuity Witnesses -/

section SharpnessWitnesses

/-- Boundary discontinuity witness: `Φ(0) = 1` and `Φ(x) = 0` on `(0, 1]` is convex on `[0, 1]`
and has vanishing (hence positive) Gâteaux derivative on `interior [0, 1] = (0, 1)`, yet is not
monotone on `[0, 1]`. Thus `ContinuousOn Φ C` cannot be omitted from Amann's criterion. -/
theorem ConvexOn.exists_not_monotoneOn_of_not_continuousOn :
    ∃ (C : Set ℝ) (Φ : ℝ → ℝ), ConvexOn ℝ C Φ ∧ (interior C).Nonempty ∧
      (∀ a ∈ interior C, GateauxDifferentiableAt ℝ Φ a ∧
        IsPositiveLinearMap (gateauxDeriv ℝ Φ a)) ∧ ¬ MonotoneOn Φ C := by
  let C : Set ℝ := Icc 0 1
  let Φ : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0
  have hconv : ConvexOn ℝ C Φ := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    by_cases h0 : a * x + b * y = 0
    · simp only [Φ, h0, ↓reduceIte, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha0
      · have hb1 : b = 1 := by linarith
        subst hb1
        simp only [zero_mul, zero_add, one_mul] at h0
        simp [h0]
      · rcases eq_or_lt_of_le hb with rfl | hb0
        · have ha1 : a = 1 := by linarith
          subst ha1
          simp only [zero_mul, add_zero, one_mul] at h0
          simp [h0]
        · have hx0 : x = 0 := by nlinarith [hx.1, hy.1]
          have hy0 : y = 0 := by nlinarith [hx.1, hy.1]
          simp [hx0, hy0, hab]
    · simp only [Φ, h0, ↓reduceIte, smul_eq_mul]
      have hxnn : (0 : ℝ) ≤ if x = 0 then 1 else 0 := by split_ifs <;> norm_num
      have hynn : (0 : ℝ) ≤ if y = 0 then 1 else 0 := by split_ifs <;> norm_num
      nlinarith
  have hne : (interior C).Nonempty := ⟨1 / 2, by rw [interior_Icc]; norm_num⟩
  have hdiff : ∀ a ∈ interior C, GateauxDifferentiableAt ℝ Φ a ∧
      IsPositiveLinearMap (gateauxDeriv ℝ Φ a) := by
    intro a ha
    rw [interior_Icc] at ha
    have heq : Φ =ᶠ[𝓝 a] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds ha.1] with t ht
      simp [Φ, ne_of_gt ht]
    have h0 : HasGateauxDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (0 : ℝ →L[ℝ] ℝ) a :=
      hasGateauxDerivAt_const 0 a
    have hΦa : HasGateauxDerivAt Φ (0 : ℝ →L[ℝ] ℝ) a :=
      h0.congr_of_eventuallyEq heq
    refine ⟨hΦa.gateauxDifferentiableAt, ?_⟩
    rw [hΦa.gateauxDeriv]
    intro v _
    simp
  refine ⟨C, Φ, hconv, hne, hdiff, fun hmono ↦ ?_⟩
  have hle := hmono ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  norm_num [Φ] at hle

/-- Empty-interior witness: on `ℝ × {0} ⊆ Fin 2 → ℝ`, the linear map `x ↦ -x 0` is convex,
continuous, and vacuously has positive Gâteaux derivative on `interior C = ∅`, yet is not monotone
on `C`. Thus `(interior C).Nonempty` cannot be omitted. -/
theorem ConvexOn.exists_not_monotoneOn_of_empty_interior :
    ∃ (C : Set (Fin 2 → ℝ)) (Φ : (Fin 2 → ℝ) → ℝ),
      ConvexOn ℝ C Φ ∧ ContinuousOn Φ C ∧
      (∀ a ∈ interior C, GateauxDifferentiableAt ℝ Φ a ∧
        IsPositiveLinearMap (gateauxDeriv ℝ Φ a)) ∧ ¬ MonotoneOn Φ C := by
  let C : Set (Fin 2 → ℝ) := {x | x 1 = 0}
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ := -ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2)
    (φ := fun _ ↦ ℝ) 0
  have hC : Convex ℝ C := by
    intro x hx y hy a b _ _ _
    simp only [C, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    rw [hx, hy, mul_zero, mul_zero, add_zero]
  have hint : interior C = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    let y : Fin 2 → ℝ := fun i ↦ if i = 0 then x 0 else r / 2
    have hy_ball : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro i
      fin_cases i
      · simpa [y] using hr
      · have hx1 : x 1 = 0 := interior_subset hx
        simp [y, hx1, abs_of_pos hr, half_lt_self hr]
    have hyC : y ∈ C := interior_subset (hball hy_ball)
    have hy1 : y 1 = 0 := hyC
    have hy_eq : y 1 = r / 2 := rfl
    linarith
  refine ⟨C, L, L.toLinearMap.convexOn hC, L.continuous.continuousOn, ?_, fun hmono ↦ ?_⟩
  · intro a ha; rw [hint] at ha; exact ha.elim
  · have h0 : (0 : Fin 2 → ℝ) ∈ C := rfl
    have h1 : (![1, 0] : Fin 2 → ℝ) ∈ C := rfl
    have hle : (0 : Fin 2 → ℝ) ≤ ![1, 0] := fun i ↦ by fin_cases i <;> norm_num
    have hL := hmono h0 h1 hle
    norm_num [L] at hL

/-- Tangent-direction necessity for `intrinsicInterior`: on `C = ℝ × {0} ⊆ Fin 2 → ℝ`,
`Φ(x) = x 0 - x 1` is continuous, convex, and monotone on `C` (and satisfies
`0 ≤ gateauxDeriv Φ a v` for all `v ∈ (affineSpan ℝ C).direction` with `0 ≤ v`), yet
`gateauxDeriv ℝ Φ a` is not a positive linear map on all of `Fin 2 → ℝ`. -/
theorem ConvexOn.exists_not_isPositiveLinearMap_gateauxDeriv_on_intrinsicInterior :
    ∃ (C : Set (Fin 2 → ℝ)) (Φ : (Fin 2 → ℝ) → ℝ),
      ConvexOn ℝ C Φ ∧ ContinuousOn Φ C ∧ MonotoneOn Φ C ∧
      (∀ a ∈ intrinsicInterior ℝ C, GateauxDifferentiableAt ℝ Φ a) ∧
      ∃ a ∈ intrinsicInterior ℝ C, ¬ IsPositiveLinearMap (gateauxDeriv ℝ Φ a) := by
  let C : Set (Fin 2 → ℝ) := {x | x 1 = 0}
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0 -
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1
  have hC : Convex ℝ C := by
    intro x hx y hy a b _ _ _
    simp only [C, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    rw [hx, hy, mul_zero, mul_zero, add_zero]
  have hmono : MonotoneOn L C := by
    intro x hx y hy hxy
    have hx1 : x 1 = 0 := hx
    have hy1 : y 1 = 0 := hy
    change x 0 - x 1 ≤ y 0 - y 1
    rw [hx1, hy1, sub_zero, sub_zero]
    exact hxy 0
  obtain ⟨a, ha⟩ := Set.Nonempty.intrinsicInterior hC ⟨0, rfl⟩
  refine ⟨C, L, L.toLinearMap.convexOn hC, L.continuous.continuousOn, hmono,
    fun x _ ↦ L.hasGateauxDerivAt.gateauxDifferentiableAt, a, ha, fun hpos ↦ ?_⟩
  rw [L.gateauxDeriv] at hpos
  have he1 : (0 : Fin 2 → ℝ) ≤ ![0, 1] := fun i ↦ by fin_cases i <;> norm_num
  have hval := hpos he1
  norm_num [L] at hval

end SharpnessWitnesses
