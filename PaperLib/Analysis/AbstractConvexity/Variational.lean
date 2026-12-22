/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AbstractConvexity.Basic
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Algebra.ContinuousAffineMap.Topology
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Analysis.Convex.FenchelMoreau

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Extended-Real Ekeland Principles, Sandwich Theorems, and Continuous Affine Convexity

Variational and topological duality pillars building on
`PaperLib.Analysis.AbstractConvexity.Basic`, `TauCeti.Topology.MetricSpace.Ekeland`, and
`TauCeti.Analysis.Convex.FenchelMoreau`:

1. **Extended-real Ekeland variational principles**:
   `LowerSemicontinuous.exists_ereal_add_mul_dist_le_and_lt_add_mul_dist` and the two-parameter
   quantitative version `LowerSemicontinuous.exists_ereal_ekeland_two_param` for bounded-below
   lower semicontinuous functions `φ : X → EReal` on complete metric spaces.
2. **Convex–concave sandwich theorem**:
   `Convex.exists_continuousAffine_between_concaveOn_convex_epigraph` (and its real-valued
   specialization `Convex.exists_continuousAffine_between_concaveOn_convexOn`) proved via
   `geometric_hahn_banach_open` separating the strict hypograph of a continuous concave function
   from the epigraph of a convex extended-real majorant.
3. **Continuous affine abstract convexity (`Convex.continuousAffineERealSet`)**: on real locally
   convex spaces, `LowerSemicontinuous f ∧ Convex ℝ (epigraph f)` is equivalent to abstract
   `continuousAffineERealSet X`-convexity for functions avoiding `⊥`, and to regular abstract
   `continuousAffineERealSet X`-convexity when `IsProper f` holds (with every minorant dominated by
   the maximal minorant `ℓ - f⋆(ℓ)`), together with the symmetric concave equivalences and the
   `fun _ : ℝ ↦ (⊤ : EReal)` non-regularity witness.

## Main declarations

* `LowerSemicontinuous.exists_ereal_add_mul_dist_le_and_lt_add_mul_dist`,
  `LowerSemicontinuous.exists_ereal_ekeland_two_param`.
* `Convex.exists_continuousAffine_between_concaveOn_convex_epigraph`,
  `Convex.exists_continuousAffine_between_concaveOn_convexOn`.
* `Convex.continuousAffineERealSet`, `Convex.continuousAffineERealSet_def`,
  `Convex.mem_continuousAffineERealSet_iff`, `Convex.neg_image_continuousAffineERealSet`.
* `Convex.continuousAffine_maxLowerSupport_of_isProper`,
  `Convex.exists_maxLowerSupport_continuousAffineERealSet`,
  `Convex.ne_bot_of_isProper_lsc_convex_epigraph`,
  `Convex.isAbstractConvex_continuousAffineERealSet_iff`,
  `Convex.isRegularlyAbstractConvex_continuousAffineERealSet_iff`,
  `Convex.isAbstractConcave_continuousAffineERealSet_iff`,
  `Convex.isRegularlyAbstractConcave_continuousAffineERealSet_iff`.
* `Convex.isAbstractConvex_continuousAffineERealSet_const_top`,
  `Convex.maxLowerSupport_continuousAffineERealSet_const_top_eq_empty`,
  `Convex.not_isRegularlyAbstractConvex_continuousAffineERealSet_const_top`.

## References

* Valentin V. Gorokhovik, *Regularly abstract convex functions with respect to the set of
  Lipschitz continuous concave functions*, arXiv:2208.01541 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Set Topology

namespace Convex

/-! ### 1. Extended-Real Ekeland Variational Principles -/

section ERealEkeland

/-- **Extended-real Ekeland variational principle**: on a complete metric space `X`, let
`φ : X → EReal` be lower semicontinuous and bounded below by `(m : EReal)`. For any `γ > 0` and
any starting point `x₀` with `φ x₀ ≠ ⊤`, there exists `y : X` with `φ y ≠ ⊤`,
`φ y + ((γ * dist y x₀ : ℝ) : EReal) ≤ φ x₀`, and strict global perturbation minimality
`φ y < φ z + ((γ * dist z y : ℝ) : EReal)` for all `z ≠ y`. -/
theorem _root_.LowerSemicontinuous.exists_ereal_add_mul_dist_le_and_lt_add_mul_dist
    {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → EReal}
    (hφ : LowerSemicontinuous φ) (hbdd : ∃ m : ℝ, ∀ x, (m : EReal) ≤ φ x)
    {γ : ℝ} (hγ : 0 < γ) {x₀ : X} (hx₀ : φ x₀ ≠ ⊤) :
    ∃ y : X, φ y ≠ ⊤ ∧ φ y + ((γ * dist y x₀ : ℝ) : EReal) ≤ φ x₀ ∧
      ∀ z : X, z ≠ y → φ y < φ z + ((γ * dist z y : ℝ) : EReal) := by
  obtain ⟨m, hm⟩ := hbdd
  let S₀ : Set X := {x | φ x ≤ φ x₀}
  have hS₀_closed : IsClosed S₀ := hφ.isClosed_preimage (φ x₀)
  have hS₀_complete : CompleteSpace S₀ := hS₀_closed.isComplete.completeSpace_coe
  let ψ : S₀ → ℝ := fun x ↦ (φ x.val).toReal
  have hcoe (x : S₀) : (ψ x : EReal) = φ x.val :=
    EReal.coe_toReal (ne_top_of_le_ne_top hx₀ x.property)
      (fun hbot ↦ (EReal.coe_ne_bot m) (le_bot_iff.1 (hbot ▸ hm x.val)))
  have hψ_lsc : LowerSemicontinuous ψ := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro r
    have hpre : ψ ⁻¹' Ioi r = Subtype.val ⁻¹' (φ ⁻¹' Ioi (r : EReal)) := by
      ext x
      simp only [mem_preimage, mem_Ioi, ← hcoe x, EReal.coe_lt_coe_iff]
    rw [hpre]
    exact (hφ.isOpen_preimage (r : EReal)).preimage continuous_subtypeVal
  have hψ_bdd : BddBelow (range ψ) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [← EReal.coe_le_coe_iff, hcoe x]
    exact hm x.val
  obtain ⟨y', hy'_le, hy'_lt⟩ :=
    hψ_lsc.exists_add_mul_dist_le_and_lt_add_mul_dist hψ_bdd hγ
      (⟨x₀, (le_rfl : φ x₀ ≤ φ x₀)⟩ : S₀)
  refine ⟨y'.val, ne_top_of_le_ne_top hx₀ y'.property, ?_, fun z hzy ↦ ?_⟩
  · have hstep : ((ψ y' + γ * dist y'.val x₀ : ℝ) : EReal) ≤
        ((ψ ⟨x₀, (le_rfl : φ x₀ ≤ φ x₀)⟩ : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.2 (by simpa [Subtype.dist_eq] using hy'_le)
    simpa only [EReal.coe_add, hcoe] using hstep
  · by_cases hz : z ∈ S₀
    · have hne : (⟨z, hz⟩ : S₀) ≠ y' := fun heq ↦ hzy (congrArg Subtype.val heq)
      have hlt : ((ψ y' : ℝ) : EReal) < ((ψ ⟨z, hz⟩ + γ * dist z y'.val : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.2 (by simpa [Subtype.dist_eq] using hy'_lt ⟨z, hz⟩ hne)
      simpa only [EReal.coe_add, hcoe] using hlt
    · have hgt : φ x₀ < φ z := not_le.1 hz
      have hnonneg : (0 : EReal) ≤ ((γ * dist z y'.val : ℝ) : EReal) :=
        EReal.coe_nonneg.2 (mul_nonneg hγ.le dist_nonneg)
      exact (y'.property.trans_lt hgt).trans_le (le_add_of_nonneg_right hnonneg)

/-- **Two-parameter quantitative extended-real Ekeland principle**: given `φ x₀ ≤ (m : EReal) +
(ε : EReal)` with `(m : EReal) ≤ φ` everywhere, `0 < ε`, and `0 < δ`, yields `y` satisfying
`φ y ≠ ⊤`, `dist y x₀ ≤ δ`, `φ y + (((ε / δ) * dist y x₀ : ℝ) : EReal) ≤ φ x₀`, and strict
perturbation minimality with constant `ε / δ`. -/
theorem _root_.LowerSemicontinuous.exists_ereal_ekeland_two_param
    {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → EReal}
    (hφ : LowerSemicontinuous φ) {m : ℝ} (hm : ∀ x, (m : EReal) ≤ φ x)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {x₀ : X} (hx₀ : φ x₀ ≤ (m : EReal) + (ε : EReal)) :
    ∃ y : X, φ y ≠ ⊤ ∧ dist y x₀ ≤ δ ∧
      φ y + (((ε / δ) * dist y x₀ : ℝ) : EReal) ≤ φ x₀ ∧
      ∀ z : X, z ≠ y → φ y < φ z + (((ε / δ) * dist z y : ℝ) : EReal) := by
  have hx₀_top : φ x₀ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ hx₀
    rw [← EReal.coe_add]
    exact EReal.coe_ne_top _
  obtain ⟨y, hy_top, hy_le, hy_lt⟩ :=
    hφ.exists_ereal_add_mul_dist_le_and_lt_add_mul_dist ⟨m, hm⟩ (div_pos hε hδ) hx₀_top
  have hy_bot : φ y ≠ ⊥ := fun hbot ↦ (EReal.coe_ne_bot m) (le_bot_iff.1 (hbot ▸ hm y))
  have hreal : (φ y).toReal + (ε / δ) * dist y x₀ ≤ m + ε := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add, EReal.coe_toReal hy_top hy_bot]
    exact hy_le.trans hx₀
  have hm_le : m ≤ (φ y).toReal := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hy_top hy_bot]
    exact hm y
  have hdist : dist y x₀ ≤ δ := by
    have hmul : (ε / δ) * dist y x₀ ≤ (ε / δ) * δ := by
      have h1 : (ε / δ) * dist y x₀ ≤ ε := by linarith
      have h2 : ε = (ε / δ) * δ := by field_simp [hδ.ne']
      linarith
    exact le_of_mul_le_mul_left hmul (div_pos hε hδ)
  exact ⟨y, hy_top, hdist, hy_le, hy_lt⟩

end ERealEkeland

/-! ### 2. Convex–Concave Sandwich Theorems -/

section SandwichTheorem

/-- **Convex–concave sandwich theorem**: on a real topological vector space `E`, if `h : E → ℝ`
is continuous and globally concave, `f : E → EReal` has convex real epigraph, `∃ x₀, f x₀ ≠ ⊤`,
and `∀ x, (h x : EReal) ≤ f x`, then there exists a continuous affine map `a : E →ᴬ[ℝ] ℝ`
satisfying `h x ≤ a x` and `((a x : ℝ) : EReal) ≤ f x` for every `x : E`. -/
theorem exists_continuousAffine_between_concaveOn_convex_epigraph
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {h : E → ℝ} (hh_cont : Continuous h) (hh_conc : ConcaveOn ℝ Set.univ h)
    {f : E → EReal} (hf_conv : Convex ℝ (epigraph f)) (hf_top : ∃ x₀, f x₀ ≠ ⊤)
    (hle : ∀ x, (h x : EReal) ≤ f x) :
    ∃ a : E →ᴬ[ℝ] ℝ, ∀ x : E, h x ≤ a x ∧ ((a x : ℝ) : EReal) ≤ f x := by
  have hbot : ∀ x, f x ≠ ⊥ := fun x hx ↦ (EReal.coe_ne_bot (h x)) (le_bot_iff.1 (hx ▸ hle x))
  let U : Set (E × ℝ) := {p | p.2 < h p.1}
  have hU_open : IsOpen U := isOpen_lt continuous_snd (hh_cont.comp continuous_fst)
  have hU_conv : Convex ℝ U := by
    rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
    simp only [U, mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx₁ hx₂ ⊢
    have hconc := hh_conc.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
    simp only [smul_eq_mul] at hconc
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst b; linarith
    · have h1 : a * r₁ < a * h x₁ := mul_lt_mul_of_pos_left hx₁ ha_pos
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · linarith
      · have h2 : b * r₂ < b * h x₂ := mul_lt_mul_of_pos_left hx₂ hb_pos
        linarith
  have hdisj : Disjoint U (epigraph f) := by
    rw [Set.disjoint_left]
    rintro ⟨x, r⟩ hU hV
    have hr1 : r < h x := hU
    have hr2 : h x ≤ r := EReal.coe_le_coe_iff.1 ((hle x).trans hV)
    linarith
  obtain ⟨φ, u, hφU, hφV⟩ := geometric_hahn_banach_open hU_conv hU_open hf_conv hdisj
  let ℓ : E →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let α : ℝ := φ (0, 1)
  have hφ_eq (x : E) (r : ℝ) : φ (x, r) = ℓ x + α * r := by
    have hxr : ((x, r) : E × ℝ) = (x, 0) + r • ((0 : E), (1 : ℝ)) := by simp
    rw [hxr, map_add, map_smul, smul_eq_mul, mul_comm α r]
    rfl
  obtain ⟨x₀, hx₀_top⟩ := hf_top
  let r₀ : ℝ := (f x₀).toReal
  have hr₀_eq : (r₀ : EReal) = f x₀ := EReal.coe_toReal hx₀_top (hbot x₀)
  have hhx₀ : h x₀ ≤ r₀ := EReal.coe_le_coe_iff.1 ((hle x₀).trans_eq hr₀_eq.symm)
  have hU_x₀ : ℓ x₀ + α * (h x₀ - 1) < u := by
    rw [← hφ_eq]
    exact hφU (x₀, h x₀ - 1) (by simp [U])
  have hV_x₀ : u ≤ ℓ x₀ + α * r₀ := by
    rw [← hφ_eq]
    exact hφV (x₀, r₀) ((mem_epigraph_iff (p := (x₀, r₀))).2 hr₀_eq.ge)
  have hα : 0 < α := by
    have hmul : 0 < α * (r₀ - (h x₀ - 1)) := by linarith
    exact pos_of_mul_pos_left hmul (by linarith)
  let a : E →ᴬ[ℝ] ℝ := ((-α⁻¹) • ℓ).toContinuousAffineMap + ContinuousAffineMap.const ℝ E (u / α)
  have ha_apply (x : E) : a x = (u - ℓ x) / α := by
    simp only [a, ContinuousAffineMap.add_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
      smul_apply, smul_eq_mul, ContinuousAffineMap.coe_const, Function.const_apply]
    field_simp [hα.ne']
    ring
  refine ⟨a, fun x ↦ ⟨?_, ?_⟩⟩
  · rw [ha_apply, le_div_iff₀ hα]
    by_contra! hlt
    set δ : ℝ := (ℓ x + α * h x - u) / (2 * α)
    have hδ : 0 < δ := div_pos (by linarith) (by linarith)
    have hU_x : ℓ x + α * (h x - δ) < u := by
      rw [← hφ_eq]
      exact hφU (x, h x - δ) (by simp [U, hδ])
    have hcalc : α * δ = (ℓ x + α * h x - u) / 2 := by
      dsimp only [δ]
      field_simp [hα.ne']
    linarith
  · cases hfx : f x with
    | bot => exact absurd hfx (hbot x)
    | top => exact le_top
    | coe r =>
      have hV_x : u ≤ ℓ x + α * r := by
        rw [← hφ_eq]
        exact hφV (x, r) (mem_epigraph_iff.2 hfx.le)
      rw [EReal.coe_le_coe_iff, ha_apply, div_le_iff₀ hα]
      linarith

/-- **Real-valued convex–concave sandwich theorem**: if `h, f : E → ℝ` satisfy `Continuous h`,
`ConcaveOn ℝ Set.univ h`, `ConvexOn ℝ Set.univ f`, and `∀ x, h x ≤ f x`, then there exists
`a : E →ᴬ[ℝ] ℝ` with `∀ x, h x ≤ a x ∧ a x ≤ f x`. -/
theorem exists_continuousAffine_between_concaveOn_convexOn
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {h f : E → ℝ} (hh_cont : Continuous h)
    (hh_conc : ConcaveOn ℝ Set.univ h) (hf_conv : ConvexOn ℝ Set.univ f)
    (hle : ∀ x, h x ≤ f x) :
    ∃ a : E →ᴬ[ℝ] ℝ, ∀ x : E, h x ≤ a x ∧ a x ≤ f x := by
  obtain ⟨a, ha⟩ := exists_continuousAffine_between_concaveOn_convex_epigraph hh_cont hh_conc
    ((convex_epigraph_coe_iff f).2 hf_conv) ⟨0, EReal.coe_ne_top (f 0)⟩
    fun x ↦ EReal.coe_le_coe_iff.2 (hle x)
  exact ⟨a, fun x ↦ ⟨(ha x).1, EReal.coe_le_coe_iff.1 (ha x).2⟩⟩

end SandwichTheorem

/-! ### 3. Continuous Affine Abstract Convexity -/

section ContinuousAffineConvexity

/-- The family of continuous affine functions `x ↦ (a x : EReal)` on a real topological vector
space `X`. -/
@[expose]
def continuousAffineERealSet (X : Type*) [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] :
    Set (X → EReal) :=
  {fun x ↦ (a x : EReal) | a : X →ᴬ[ℝ] ℝ}

/-- Definitional expansion of `Convex.continuousAffineERealSet`. -/
theorem continuousAffineERealSet_def (X : Type*) [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] :
    continuousAffineERealSet X = {fun x ↦ (a x : EReal) | a : X →ᴬ[ℝ] ℝ} := rfl

/-- Membership characterization for `Convex.continuousAffineERealSet`. -/
theorem mem_continuousAffineERealSet_iff {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] {h : X → EReal} :
    h ∈ continuousAffineERealSet X ↔ ∃ a : X →ᴬ[ℝ] ℝ, h = fun x ↦ (a x : EReal) := by
  simp only [continuousAffineERealSet_def, mem_ofPred_eq, eq_comm]

/-- `continuousAffineERealSet X` is invariant under negation. -/
theorem neg_image_continuousAffineERealSet (X : Type*) [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] :
    Neg.neg '' continuousAffineERealSet X = continuousAffineERealSet X := by
  ext h
  simp only [mem_image, mem_continuousAffineERealSet_iff]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨-a, by ext x; simp⟩
  · rintro ⟨a, rfl⟩
    exact ⟨fun x ↦ ((-a) x : EReal), ⟨-a, rfl⟩, by ext x; simp⟩

private lemma linear_le_const_eq_zero {X : Type*} [AddCommGroup X] [Module ℝ X]
    {ℓ : X →ₗ[ℝ] ℝ} {C : ℝ} (hC : ∀ x : X, ℓ x ≤ C) : ℓ = 0 := by
  ext x
  rw [LinearMap.zero_apply]
  have hpos : ℓ x ≤ 0 := by
    by_contra! hlt
    set t : ℝ := (|C| + 1) / ℓ x
    have ht : 0 < t := div_pos (by positivity) hlt
    have hmul := hC (t • x)
    rw [map_smul, smul_eq_mul] at hmul
    have hval : t * ℓ x = |C| + 1 := div_mul_cancel₀ _ hlt.ne'
    linarith [le_abs_self C]
  have hneg : -(ℓ x) ≤ 0 := by
    by_contra! hlt
    set t : ℝ := (|C| + 1) / (-ℓ x)
    have ht : 0 < t := div_pos (by positivity) hlt
    have hmul := hC (t • (-x))
    rw [map_smul, map_neg, smul_eq_mul] at hmul
    have hval : t * (-ℓ x) = |C| + 1 := div_mul_cancel₀ _ hlt.ne'
    linarith [le_abs_self C]
  linarith

/-- **Explicit maximal continuous affine minorant via Fenchel conjugation**: for a proper function
`f : X → EReal`, every continuous affine minorant `a : X →ᴬ[ℝ] ℝ` of `f` (which forces `f` to
avoid `⊥`) is dominated by `x ↦ a.contLinear x - (f⋆(a.contLinear)).toReal`, which belongs to
`maxLowerSupport (continuousAffineERealSet X) f`. -/
theorem continuousAffine_maxLowerSupport_of_isProper
    {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    {f : X → EReal} (hprop : IsProper f)
    {a : X →ᴬ[ℝ] ℝ} (ha : ∀ x, (a x : EReal) ≤ f x) :
    let ℓ : StrongDual ℝ X := a.contLinear
    let c : ℝ := (TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f ℓ).toReal
    let aBar : X →ᴬ[ℝ] ℝ := ℓ.toContinuousAffineMap - ContinuousAffineMap.const ℝ X c
    TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f ℓ = (c : EReal) ∧
      (∀ x, a x ≤ aBar x) ∧
      (fun x ↦ (aBar x : EReal)) ∈ maxLowerSupport (continuousAffineERealSet X) f := by
  dsimp only
  set ℓ : StrongDual ℝ X := a.contLinear
  set fstar : EReal := TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f ℓ
  set c : ℝ := fstar.toReal
  set aBar : X →ᴬ[ℝ] ℝ := ℓ.toContinuousAffineMap - ContinuousAffineMap.const ℝ X c
  have ha_decomp (x : X) : a x = ℓ x + a 0 := by
    have hdec := congrFun a.decomp x
    simpa [ℓ] using hdec
  have hfstar_ne_top : fstar ≠ ⊤ := by
    refine ne_top_of_le_ne_top (EReal.coe_ne_top (-a 0)) ?_
    refine TauCeti.fenchelConjugate_le (topDualPairing ℝ X).flip fun x ↦ ?_
    rw [LinearMap.flip_apply, topDualPairing_apply, EReal.coe_sub_le_comm, ← EReal.coe_sub,
      sub_neg_eq_add, ← ha_decomp x]
    exact ha x
  have hfstar_ne_bot : fstar ≠ ⊥ := by
    obtain ⟨x₀, _, hx₀t⟩ := hprop
    exact TauCeti.fenchelConjugate_ne_bot (topDualPairing ℝ X).flip hx₀t ℓ
  have hfstar_eq : fstar = (c : EReal) := (EReal.coe_toReal hfstar_ne_top hfstar_ne_bot).symm
  have haBar_le : (fun x ↦ (aBar x : EReal)) ≤ f := fun x ↦ by
    have hsub := TauCeti.sub_le_fenchelConjugate (topDualPairing ℝ X).flip f x ℓ
    rw [LinearMap.flip_apply, topDualPairing_apply] at hsub
    change (ℓ x : EReal) - f x ≤ fstar at hsub
    rw [hfstar_eq] at hsub
    have hcomm := EReal.coe_sub_le_comm.1 hsub
    simpa only [aBar, ContinuousAffineMap.sub_apply,
      ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousAffineMap.coe_const,
      Function.const_apply, EReal.coe_sub] using hcomm
  have hc_le : c ≤ -a 0 := by
    rw [← EReal.coe_le_coe_iff, ← hfstar_eq, EReal.coe_neg]
    refine TauCeti.fenchelConjugate_le (topDualPairing ℝ X).flip fun x ↦ ?_
    rw [LinearMap.flip_apply, topDualPairing_apply, EReal.coe_sub_le_comm, ← EReal.coe_neg,
      ← EReal.coe_sub, sub_neg_eq_add, ← ha_decomp x]
    exact ha x
  have ha_le_aBar (x : X) : a x ≤ aBar x := by
    rw [ha_decomp x]
    simp only [aBar, ContinuousAffineMap.sub_apply,
      ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousAffineMap.coe_const,
      Function.const_apply]
    linarith
  refine ⟨hfstar_eq, ha_le_aBar, ⟨⟨aBar, rfl⟩, haBar_le⟩, fun h' hh' hle ↦ ?_⟩
  obtain ⟨a', rfl⟩ := mem_continuousAffineERealSet_iff.1 hh'.1
  have ha'_decomp (x : X) : a' x = a'.contLinear x + a' 0 := by
    simpa using congrFun a'.decomp x
  have hlin_bd (x : X) : (ℓ.toLinearMap - a'.contLinear.toLinearMap) x ≤ a' 0 + c := by
    have hle_x : aBar x ≤ a' x := EReal.coe_le_coe_iff.1 (hle x)
    simp only [aBar, ContinuousAffineMap.sub_apply,
      ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousAffineMap.coe_const,
      Function.const_apply, ha'_decomp x] at hle_x
    change ℓ x - a'.contLinear x ≤ a' 0 + c
    linarith
  have hlin_eq : ℓ.toLinearMap = a'.contLinear.toLinearMap :=
    sub_eq_zero.1 (linear_le_const_eq_zero hlin_bd)
  have hcl_eq (x : X) : ℓ x = a'.contLinear x := congrFun (congrArg DFunLike.coe hlin_eq) x
  have hc_le_a'0 : -c ≤ a' 0 := by
    have h0 := EReal.coe_le_coe_iff.1 (hle 0)
    simp only [aBar, ContinuousAffineMap.sub_apply,
      ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousAffineMap.coe_const,
      Function.const_apply, map_zero, zero_sub] at h0
    exact h0
  have ha'0_le : fstar ≤ ((-a' 0 : ℝ) : EReal) := by
    refine TauCeti.fenchelConjugate_le (topDualPairing ℝ X).flip fun x ↦ ?_
    rw [LinearMap.flip_apply, topDualPairing_apply, hcl_eq x, EReal.coe_sub_le_comm,
      ← EReal.coe_sub, sub_neg_eq_add, ← ha'_decomp x]
    exact hh'.2 x
  have ha'0_le_c : a' 0 ≤ -c := by
    rw [hfstar_eq, EReal.coe_le_coe_iff] at ha'0_le
    linarith
  have ha'0_eq : a' 0 = -c := le_antisymm ha'0_le_c hc_le_a'0
  ext x
  rw [ha'_decomp x, ← hcl_eq x, ha'0_eq]
  simp [aBar, sub_eq_add_neg]

/-- Every continuous affine minorant of a proper function `f : X → EReal` is dominated by a maximal
continuous affine minorant in `maxLowerSupport (continuousAffineERealSet X) f`. -/
theorem exists_maxLowerSupport_continuousAffineERealSet
    {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    {f : X → EReal} (hprop : IsProper f)
    {h : X → EReal} (hh : h ∈ lowerSupport (continuousAffineERealSet X) f) :
    ∃ hBar ∈ maxLowerSupport (continuousAffineERealSet X) f, h ≤ hBar := by
  obtain ⟨a, rfl⟩ := mem_continuousAffineERealSet_iff.1 hh.1
  have hres := continuousAffine_maxLowerSupport_of_isProper hprop hh.2
  exact ⟨_, hres.2.2, fun x ↦ EReal.coe_le_coe_iff.2 (hres.2.1 x)⟩

private lemma upperSemicontinuous_neg_iff_lowerSemicontinuous
    {X : Type*} [TopologicalSpace X] {f : X → EReal} :
    UpperSemicontinuous f ↔ LowerSemicontinuous (-f) := by
  simp only [UpperSemicontinuous, LowerSemicontinuous, Pi.neg_apply]
  constructor
  · intro h x y hy
    simpa only [EReal.lt_neg_comm] using h x (-y) (EReal.lt_neg_comm.1 hy)
  · intro h x y hy
    simpa only [EReal.neg_lt_neg_iff] using h x (-y) (EReal.neg_lt_neg_iff.2 hy)

section LocallyConvex

/-- On a real topological vector space `X`, any proper lower semicontinuous function
`f : X → EReal` with convex real epigraph avoids `⊥` everywhere. -/
theorem ne_bot_of_isProper_lsc_convex_epigraph
    {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    {f : X → EReal} (hprop : IsProper f) (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ (epigraph f)) : ∀ x : X, f x ≠ ⊥ := by
  obtain ⟨x₀, hx₀_bot, hx₀_top⟩ := hprop
  intro x₁ hx₁
  let r₀ : ℝ := (f x₀).toReal
  have hr₀ : (r₀ : EReal) = f x₀ := EReal.coe_toReal hx₀_top hx₀_bot
  have hp₀ : (x₀, r₀) ∈ epigraph f := mem_epigraph_iff.2 hr₀.ge
  have hseg_bot :
      ∀ n : ℕ, f ((1 - (1 / ((n : ℝ) + 2))) • x₀ + (1 / ((n : ℝ) + 2)) • x₁) = ⊥ := by
    intro n
    set t : ℝ := 1 / ((n : ℝ) + 2)
    have ht_pos : 0 < t := by positivity
    have ht_lt_one : t < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    rw [EReal.eq_bot_iff_forall_lt]
    intro m
    let M : ℝ := ((m - 1) - (1 - t) * r₀) / t
    have hp₁ : (x₁, M) ∈ epigraph f := by
      rw [mem_epigraph_iff, hx₁]
      exact bot_le
    have hcomb := hconv hp₀ hp₁ (sub_nonneg.2 ht_lt_one.le) ht_pos.le (by ring)
    rw [mem_epigraph_iff] at hcomb
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
    have hm_eq : (1 - t) * r₀ + t * M = m - 1 := by
      dsimp only [M]
      field_simp [ht_pos.ne']
      ring
    rw [hm_eq] at hcomb
    exact hcomb.trans_lt (EReal.coe_lt_coe_iff.2 (sub_one_lt m))
  have htend_t : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have hshift : (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) =
        (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) ∘ (· + 1) := by
      ext n; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
    rw [hshift]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have htend_pt : Tendsto
      (fun n : ℕ ↦ (1 - (1 / ((n : ℝ) + 2))) • x₀ + (1 / ((n : ℝ) + 2)) • x₁)
      atTop (𝓝 x₀) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 - (1 / ((n : ℝ) + 2))) • x₀)
        atTop (𝓝 ((1 - (0 : ℝ)) • x₀)) :=
      (tendsto_const_nhds.sub htend_t).smul tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) • x₁) atTop (𝓝 ((0 : ℝ) • x₁)) :=
      htend_t.smul tendsto_const_nhds
    simpa using h1.add h2
  have hlt₀ : ((r₀ - 1 : ℝ) : EReal) < f x₀ := by
    rw [← hr₀, EReal.coe_lt_coe_iff]
    exact sub_one_lt r₀
  have hev : ∀ᶠ z in 𝓝 x₀, ((r₀ - 1 : ℝ) : EReal) < f z := hlsc x₀ ((r₀ - 1 : ℝ) : EReal) hlt₀
  obtain ⟨n, hn⟩ := (htend_pt.eventually hev).exists
  rw [hseg_bot n] at hn
  exact not_lt_bot hn

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]

/-- **Continuous affine abstract convexity characterization**: on a real locally convex space `X`,
a function `f : X → EReal` avoiding `⊥` is lower semicontinuous with convex real epigraph if and
only if it is abstractly `continuousAffineERealSet X`-convex. -/
theorem isAbstractConvex_continuousAffineERealSet_iff {f : X → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    LowerSemicontinuous f ∧ Convex ℝ (epigraph f) ↔
      IsAbstractConvex (continuousAffineERealSet X) f := by
  constructor
  · rintro ⟨hlsc, hconv⟩
    have hepi : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2} := hconv
    have hne : (lowerSupport (continuousAffineERealSet X) f).Nonempty := by
      have ht0 : ∃ t : ℝ, (t : EReal) < f 0 := by
        cases hf0 : f 0 with
        | bot => exact absurd hf0 (hbot 0)
        | coe r => exact ⟨r - 1, EReal.coe_lt_coe_iff.2 (sub_one_lt r)⟩
        | top => exact ⟨0, EReal.coe_lt_top 0⟩
      obtain ⟨t, ht⟩ := ht0
      obtain ⟨ℓ, c, hle, _⟩ := TauCeti.exists_affine_le_of_lt hepi hlsc hbot ht
      let a : X →ᴬ[ℝ] ℝ := ℓ.toContinuousAffineMap + ContinuousAffineMap.const ℝ X c
      exact ⟨fun x ↦ (a x : EReal), ⟨a, rfl⟩, fun x ↦ by simpa [a] using hle x⟩
    refine ⟨hne, fun x ↦ le_antisymm ?_ (iSup₂_le fun h hh ↦ hh.2 x)⟩
    refine EReal.ge_of_forall_gt_iff_ge.1 fun t ht ↦ ?_
    obtain ⟨ℓ, c, hle, htx⟩ := TauCeti.exists_affine_le_of_lt hepi hlsc hbot ht
    let a : X →ᴬ[ℝ] ℝ := ℓ.toContinuousAffineMap + ContinuousAffineMap.const ℝ X c
    have hmem : (fun y ↦ (a y : EReal)) ∈ lowerSupport (continuousAffineERealSet X) f :=
      ⟨⟨a, rfl⟩, fun y ↦ by simpa [a] using hle y⟩
    have hax : (t : EReal) = (a x : EReal) := by simp [a, htx]
    exact hax ▸ le_biSup (fun h : X → EReal ↦ h x) hmem
  · intro habs
    refine ⟨?_, ?_⟩
    · have hfun : f = fun x ↦ ⨆ h ∈ lowerSupport (continuousAffineERealSet X) f, h x :=
        funext habs.2
      rw [hfun]
      refine lowerSemicontinuous_iSup fun h ↦ lowerSemicontinuous_iSup fun hh ↦ ?_
      obtain ⟨a, rfl⟩ := mem_continuousAffineERealSet_iff.1 hh.1
      exact (continuous_coe_real_ereal.comp a.continuous).lowerSemicontinuous
    · have hsub : epigraph f = ⋂ h ∈ lowerSupport (continuousAffineERealSet X) f, epigraph h := by
        ext ⟨x, r⟩
        simp only [mem_epigraph_iff, mem_iInter]
        conv_lhs => rw [habs.2 x]
        exact iSup₂_le_iff
      rw [hsub]
      refine convex_iInter₂ fun h hh ↦ ?_
      obtain ⟨a, rfl⟩ := mem_continuousAffineERealSet_iff.1 hh.1
      refine (convex_epigraph_coe_iff (fun x ↦ a x)).2 ⟨convex_univ, ?_⟩
      intro x _ y _ s t _ _ hst
      exact le_of_eq (Convex.combo_affine_apply (f := (a : X →ᵃ[ℝ] ℝ)) hst)

/-- **Regular continuous affine abstract convexity characterization**: for any proper function
`f : X → EReal` on a real locally convex space `X`, lower semicontinuity together with convexity
of `epigraph f` is equivalent to regular abstract `continuousAffineERealSet X`-convexity. -/
theorem isRegularlyAbstractConvex_continuousAffineERealSet_iff
    {f : X → EReal} (hprop : IsProper f) :
    LowerSemicontinuous f ∧ Convex ℝ (epigraph f) ↔
      IsRegularlyAbstractConvex (continuousAffineERealSet X) f := by
  constructor
  · rintro ⟨hlsc, hconv⟩
    have hbot := ne_bot_of_isProper_lsc_convex_epigraph hprop hlsc hconv
    exact isRegularlyAbstractConvex_of_forall_le_max
      ((isAbstractConvex_continuousAffineERealSet_iff hbot).1 ⟨hlsc, hconv⟩)
      fun _ hh ↦ exists_maxLowerSupport_continuousAffineERealSet hprop hh
  · intro hreg
    have hbot : ∀ x, f x ≠ ⊥ := fun x ↦ by
      obtain ⟨h₀, hh₀, hle₀⟩ := hreg.isAbstractConvex.1
      obtain ⟨a₀, rfl⟩ := mem_continuousAffineERealSet_iff.1 hh₀
      exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot (a₀ x)) (hle₀ x)
    exact (isAbstractConvex_continuousAffineERealSet_iff hbot).2 hreg.isAbstractConvex

/-- **Continuous affine abstract concavity characterization**: on a real locally convex space `X`,
a function `f : X → EReal` avoiding `⊤` is upper semicontinuous with convex real hypograph if and
only if it is abstractly `continuousAffineERealSet X`-concave. -/
theorem isAbstractConcave_continuousAffineERealSet_iff {f : X → EReal} (htop : ∀ x, f x ≠ ⊤) :
    UpperSemicontinuous f ∧ Convex ℝ (hypograph f) ↔
      IsAbstractConcave (continuousAffineERealSet X) f := by
  have hbot : ∀ x, (-f) x ≠ ⊥ := fun x hx ↦ htop x (EReal.neg_eq_bot_iff.1 hx)
  rw [upperSemicontinuous_neg_iff_lowerSemicontinuous, convex_hypograph_iff_convex_epigraph_neg,
    isAbstractConvex_continuousAffineERealSet_iff hbot,
    isAbstractConcave_iff_isAbstractConvex_neg (neg_image_continuousAffineERealSet X)]

/-- **Regular continuous affine abstract concavity characterization**: for any proper function
`f : X → EReal` on a real locally convex space `X`, upper semicontinuity together with convexity
of `hypograph f` is equivalent to regular abstract `continuousAffineERealSet X`-concavity. -/
theorem isRegularlyAbstractConcave_continuousAffineERealSet_iff
    {f : X → EReal} (hprop : IsProper f) :
    UpperSemicontinuous f ∧ Convex ℝ (hypograph f) ↔
      IsRegularlyAbstractConcave (continuousAffineERealSet X) f := by
  rw [upperSemicontinuous_neg_iff_lowerSemicontinuous, convex_hypograph_iff_convex_epigraph_neg,
    isRegularlyAbstractConvex_continuousAffineERealSet_iff hprop.neg,
    isRegularlyAbstractConcave_iff_isRegularlyAbstractConvex_neg
      (neg_image_continuousAffineERealSet X)]

end LocallyConvex

/-! ### 4. Constant `⊤` Non-Regularity Witness on `ℝ` -/

section TopWitness

/-- The constant function `fun _ : ℝ ↦ (⊤ : EReal)` is abstractly
`continuousAffineERealSet ℝ`-convex. -/
theorem isAbstractConvex_continuousAffineERealSet_const_top :
    IsAbstractConvex (continuousAffineERealSet ℝ) (fun _ : ℝ ↦ (⊤ : EReal)) := by
  refine (isAbstractConvex_continuousAffineERealSet_iff fun _ ↦ top_ne_bot).1 ⟨?_, ?_⟩
  · exact lowerSemicontinuous_const
  · have hepi : epigraph (fun _ : ℝ ↦ (⊤ : EReal)) = ∅ := by
      ext ⟨x, r⟩; simp
    rw [hepi]
    exact convex_empty

/-- Every continuous affine minorant of `fun _ : ℝ ↦ (⊤ : EReal)` can be strictly raised by adding
the constant `1`, so `maxLowerSupport` is empty. -/
theorem maxLowerSupport_continuousAffineERealSet_const_top_eq_empty :
    maxLowerSupport (continuousAffineERealSet ℝ) (fun _ : ℝ ↦ (⊤ : EReal)) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro h ⟨hh, hmax⟩
  obtain ⟨a, rfl⟩ := mem_continuousAffineERealSet_iff.1 hh.1
  let a' : ℝ →ᴬ[ℝ] ℝ := a + ContinuousAffineMap.const ℝ ℝ 1
  have hmem' : (fun x ↦ (a' x : EReal)) ∈
      lowerSupport (continuousAffineERealSet ℝ) (fun _ : ℝ ↦ (⊤ : EReal)) :=
    ⟨⟨a', rfl⟩, fun _ ↦ le_top⟩
  have hle' : (fun x ↦ (a x : EReal)) ≤ (fun x ↦ (a' x : EReal)) := fun x ↦ by
    simp only [a', ContinuousAffineMap.add_apply, ContinuousAffineMap.coe_const,
      Function.const_apply, EReal.coe_le_coe_iff]
    linarith
  have heq := congrFun (hmax _ hmem' hle') 0
  simp only [a', ContinuousAffineMap.add_apply, ContinuousAffineMap.coe_const,
    Function.const_apply, EReal.coe_eq_coe_iff] at heq
  linarith

/-- Consequently, `fun _ : ℝ ↦ (⊤ : EReal)` is abstractly `continuousAffineERealSet ℝ`-convex yet
**not** regularly abstractly `continuousAffineERealSet ℝ`-convex. -/
theorem not_isRegularlyAbstractConvex_continuousAffineERealSet_const_top :
    ¬ IsRegularlyAbstractConvex (continuousAffineERealSet ℝ) (fun _ : ℝ ↦ (⊤ : EReal)) := by
  intro hreg
  have hne := hreg.1
  rw [maxLowerSupport_continuousAffineERealSet_const_top_eq_empty] at hne
  exact Set.not_nonempty_empty hne

end TopWitness

end ContinuousAffineConvexity

end Convex

end
