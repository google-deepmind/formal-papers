module

public import PaperLib.MeasureTheory.Group.MultiTranslate
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.MeasureTheory.Group.Circle

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Invariant Borel Probability Measures on Compact Homogeneous Spaces (Weil's Theorem)

This module develops invariant measure theory on compact homogeneous spaces under continuous
transitive actions of compact topological groups, establishing open-positivity for arbitrary
invariant measures, constructing the canonical homogeneous Borel probability measure via
pushforward of normalized compact Haar probability measure, and proving Weil's uniqueness theorem
without metrizability or second-countability assumptions.

For any group `G` acting continuously and transitively by left scalar multiplication on a compact
topological space `X` (without assuming `Regular` or `T2Space`), every nonzero `G`-invariant
measure `μ` on `X` assigns strictly positive measure to every nonempty open subset
(`MeasureTheory.isOpenPosMeasure_of_smulInvariantMeasure`), by covering compact `X` with finitely
many group translates of a given nonempty open set.

Given a compact topological group `G` acting continuously and transitively on a nonempty Borel
space `X`, pushing forward the measurability-free normalized compact Haar probability measure
`TopologicalGroup.haarProbMeasure G` on `(G, borel G)` along `g ↦ g • Classical.arbitrary X`
yields the canonical measure `MeasureTheory.homogeneousMeasure G X`. By transitivity of the action
and right-invariance of `TopologicalGroup.haarProbMeasure G`, this pushforward equals the orbit
pushforward along `g ↦ g • x₀` for every basepoint `x₀ : X`
(`MeasureTheory.homogeneousMeasure_eq_map`), is a `G`-invariant, open-positive, compactly inner
regular Borel probability measure—and hence `Regular` whenever `X` is `R1Space` (in particular
`T2Space`)—requiring neither `[MeasurableSpace G]`, `[T2Space G]`, nor `[SecondCountableTopology]`
on either `G` or `X`.

Weil's uniqueness theorem (`MeasureTheory.eq_homogeneousMeasure_of_regular`) proves that when `X`
is compact Hausdorff, `MeasureTheory.homogeneousMeasure G X` is the unique regular `G`-invariant
Borel probability measure on `X`: integrating `f ∈ C_c(X, ℝ)` against `ν` and averaging over `G`
via `MeasureTheory.integral_integral_swap_of_hasCompactSupport` evaluates to
`∫ y, f y ∂homogeneousMeasure G X` on one side and `∫ x, f x ∂ν` on the other, concluding via
`MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported`. In particular,
`homogeneousMeasure G G` coincides with `MeasureTheory.Measure.haarProbMeasure G` on compact
Hausdorff Borel groups (`MeasureTheory.homogeneousMeasure_self_eq_haarProbMeasure`), and
homogeneous measures push forward naturally along equivariant continuous maps and topological
group isomorphisms.

Concrete finite homogeneous evaluation (`MeasureTheory.homogeneousMeasure_singleton_eq_inv_card`)
together with positive witnesses on the finite non-abelian group `DihedralGroup 4`, the
non-principal transitive action of `Equiv.Perm (Fin 3)` on `Fin 3`, and the infinite unit circle
`Circle`, alongside sharpness counterexamples on `Fin 2` separating invariance and transitivity,
complete the module.

## Main declarations

- `MeasureTheory.isOpenPosMeasure_of_smulInvariantMeasure`,
  `MeasureTheory.isOpenPosMeasure_of_vaddInvariantMeasure`: open-positivity of nonzero invariant
  measures under continuous transitive group actions on compact spaces.
- `MeasureTheory.homogeneousMeasure`, `MeasureTheory.homogeneousMeasure_def`,
  `MeasureTheory.homogeneousMeasure_eq_map`: canonical homogeneous Borel probability measure on
  `X` and independence of orbit basepoint `x₀ : X`.
- `MeasureTheory.isProbabilityMeasure_homogeneousMeasure`,
  `MeasureTheory.innerRegularCompactLTTop_homogeneousMeasure`,
  `MeasureTheory.regular_homogeneousMeasure`,
  `MeasureTheory.smulInvariantMeasure_homogeneousMeasure`,
  `MeasureTheory.isOpenPosMeasure_homogeneousMeasure`: probability, regularity, `G`-invariance,
  and open-positivity instances for `homogeneousMeasure`.
- `MeasureTheory.integral_homogeneousMeasure_eq_haarProbMeasure_of_aestronglyMeasurable`,
  `MeasureTheory.integral_homogeneousMeasure_eq_haarProbMeasure`,
  `MeasureTheory.integral_homogeneousMeasure_smul`: integration against `homogeneousMeasure` via
  `TopologicalGroup.haarProbMeasure` and `G`-invariance of the Bochner integral.
- `MeasureTheory.eq_homogeneousMeasure_of_regular`,
  `MeasureTheory.exists_unique_regular_smulInvariantMeasure`,
  `MeasureTheory.homogeneousMeasure_self_eq_haarProbMeasure`,
  `MeasureTheory.homogeneousMeasure_map_of_continuous`,
  `MeasureTheory.homogeneousMeasure_map_equiv`: Weil's uniqueness theorem, identification with
  normalized Haar probability measure when `X = G`, and equivariant pushforward invariance.
- `MeasureTheory.homogeneousMeasure_singleton_eq_inv_card`,
  `MeasureTheory.homogeneousMeasure_dihedral_four_singleton`,
  `MeasureTheory.homogeneousMeasure_perm_fin_three_singleton`,
  `MeasureTheory.homogeneousMeasure_circle_eq_haarProbMeasure`,
  `MeasureTheory.homogeneousMeasure_circle_witness`,
  `MeasureTheory.exists_regular_prob_not_smulInvariant_fin_two`,
  `MeasureTheory.exists_smulInvariant_regular_prob_not_isPretransitive_fin_two`: finite
  singleton mass formula, positive non-abelian, non-principal, and infinite witnesses, and
  sharpness counterexamples.

## References

* Tyler Blom, Samuel A. Hokamp, Alejandro Jimenez, Jacob Laubacher, *Properties of reproducing
  kernel Hilbert spaces of a group action*, arXiv:2504.10701 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology CompactlySupported

namespace MeasureTheory

/-! ### 1. Open-positivity of invariant measures on compact transitive spaces -/

section OpenPositivity

/-- Any nonzero `G`-invariant measure on a compact topological space `X` under a continuous
transitive action of a group `G` assigns strictly positive measure to every nonempty open set
(without assuming regularity or Hausdorff separation). -/
@[to_additive
  /-- Any nonzero `G`-invariant measure on a compact topological space `X` under a continuous
  transitive additive action of an additive group `G` assigns strictly positive measure to every
  nonempty open set (without assuming regularity or Hausdorff separation). -/]
theorem isOpenPosMeasure_of_smulInvariantMeasure (G : Type*) {X : Type*}
    [Group G] [MulAction G X] [TopologicalSpace X] [CompactSpace X] [ContinuousConstSMul G X]
    [MulAction.IsPretransitive G X] [MeasurableSpace X] (μ : Measure X) [NeZero μ]
    [SMulInvariantMeasure G X μ] : μ.IsOpenPosMeasure := by
  refine ⟨fun U hU hne hμU ↦ ?_⟩
  obtain ⟨I, hIU⟩ := isCompact_univ.exists_finite_cover_smul G hU hne
  have huniv : μ Set.univ = 0 := by
    refine le_antisymm ?_ bot_le
    calc
      μ Set.univ ≤ μ (⋃ g ∈ I, g • U) := measure_mono hIU
      _ ≤ ∑ g ∈ I, μ (g • U) := measure_biUnion_finset_le I _
      _ = 0 := by simp [measure_smul, hμU]
  exact NeZero.ne μ (Measure.measure_univ_eq_zero.mp huniv)

end OpenPositivity

/-! ### 2. Canonical homogeneous Borel probability measure and properties -/

section HomogeneousMeasureDef

/-- The canonical homogeneous Borel probability measure on a nonempty space `X` equipped with an
action of a compact topological group `G`, defined by pushing forward
`TopologicalGroup.haarProbMeasure G` on `(G, borel G)` along `g ↦ g • Classical.arbitrary X`. -/
noncomputable def homogeneousMeasure (G X : Type*)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SMul G X] [Nonempty X] [MeasurableSpace X] : Measure X :=
  let _ : MeasurableSpace G := borel G
  Measure.map (fun g : G ↦ g • Classical.arbitrary X) (TopologicalGroup.haarProbMeasure G)

/-- Definitional equation for `MeasureTheory.homogeneousMeasure`. -/
theorem homogeneousMeasure_def (G X : Type*)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SMul G X] [Nonempty X] [MeasurableSpace X] :
    homogeneousMeasure G X =
      (let _ : MeasurableSpace G := borel G
      Measure.map (fun g : G ↦ g • Classical.arbitrary X) (TopologicalGroup.haarProbMeasure G)) :=
  rfl

end HomogeneousMeasureDef

section BasepointIndependence

/-- **Basepoint independence**: when a compact topological group `G` acts continuously and
transitively on a nonempty Borel space `X`, `homogeneousMeasure G X` coincides with the pushforward
of `TopologicalGroup.haarProbMeasure G` along `g ↦ g • x₀` for every basepoint `x₀ : X`. -/
theorem homogeneousMeasure_eq_map {G X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TopologicalSpace X] [Nonempty X] [MulAction G X] [ContinuousSMul G X]
    [MulAction.IsPretransitive G X] [MeasurableSpace X] [BorelSpace X] (x₀ : X) :
    homogeneousMeasure G X =
      (let _ : MeasurableSpace G := borel G
      Measure.map (fun g : G ↦ g • x₀) (TopologicalGroup.haarProbMeasure G)) := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq G x₀ (Classical.arbitrary X)
  have hcomp :
      (fun g : G ↦ g • Classical.arbitrary X) = (fun g' : G ↦ g' • x₀) ∘ (· * h) := by
    ext g
    simp [← hh, mul_smul]
  have hmap_orbit : Measurable (fun g' : G ↦ g' • x₀) :=
    (continuous_id.smul continuous_const).measurable
  have hmap_right : Measure.map (· * h) (TopologicalGroup.haarProbMeasure G) =
      TopologicalGroup.haarProbMeasure G := by
    rw [TopologicalGroup.haarProbMeasure_def]
    exact map_mul_right_eq_self (Measure.haarProbMeasure G) h
  rw [homogeneousMeasure_def, hcomp,
    ← Measure.map_map hmap_orbit (continuous_mul_const h).measurable, hmap_right]

end BasepointIndependence

section BasicInstances

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]

/-- `MeasureTheory.homogeneousMeasure G X` is a Borel probability measure. -/
instance isProbabilityMeasure_homogeneousMeasure [SMul G X] [ContinuousSMul G X] :
    IsProbabilityMeasure (homogeneousMeasure G X) where
  measure_univ := by
    let _ : MeasurableSpace G := borel G
    have _ : BorelSpace G := ⟨rfl⟩
    have hcont : Continuous (fun g : G ↦ g • Classical.arbitrary X) :=
      continuous_id.smul continuous_const
    rw [homogeneousMeasure_def, Measure.map_apply hcont.measurable .univ, preimage_univ,
      TopologicalGroup.haarProbMeasure_univ]

/-- `MeasureTheory.homogeneousMeasure G X` is inner regular on finite-measure Borel sets with
respect to compact sets. -/
instance innerRegularCompactLTTop_homogeneousMeasure [SMul G X] [ContinuousSMul G X] :
    (homogeneousMeasure G X).InnerRegularCompactLTTop := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  rw [homogeneousMeasure_def, TopologicalGroup.haarProbMeasure_def]
  exact Measure.InnerRegularCompactLTTop.map_of_continuous (continuous_id.smul continuous_const)

/-- `MeasureTheory.homogeneousMeasure G X` is a regular Borel measure whenever `X` is an `R₁`
space (in particular, whenever `X` is Hausdorff). -/
instance regular_homogeneousMeasure [SMul G X] [ContinuousSMul G X] [R1Space X] :
    (homogeneousMeasure G X).Regular :=
  inferInstance

/-- `MeasureTheory.homogeneousMeasure G X` is invariant under the left action of `G`. -/
instance smulInvariantMeasure_homogeneousMeasure [MulAction G X] [ContinuousSMul G X] :
    SMulInvariantMeasure G X (homogeneousMeasure G X) where
  measure_preimage_smul c s hs := by
    let _ : MeasurableSpace G := borel G
    have _ : BorelSpace G := ⟨rfl⟩
    have hcont : Continuous (fun g : G ↦ g • Classical.arbitrary X) :=
      continuous_id.smul continuous_const
    rw [homogeneousMeasure_def,
      Measure.map_apply hcont.measurable (hs.preimage (continuous_const_smul c).measurable),
      Measure.map_apply hcont.measurable hs]
    have hpre : (fun g : G ↦ g • Classical.arbitrary X) ⁻¹' ((c • ·) ⁻¹' s) =
        (c * ·) ⁻¹' ((fun g : G ↦ g • Classical.arbitrary X) ⁻¹' s) := by
      ext g
      simp [mul_smul]
    rw [hpre, TopologicalGroup.haarProbMeasure_def]
    exact measure_preimage_mul (Measure.haarProbMeasure G) c _

/-- `MeasureTheory.homogeneousMeasure G X` assigns strictly positive measure to every nonempty open
subset when `X` is compact and the `G`-action is transitive. -/
instance isOpenPosMeasure_homogeneousMeasure [CompactSpace X] [MulAction G X]
    [ContinuousSMul G X] [MulAction.IsPretransitive G X] :
    (homogeneousMeasure G X).IsOpenPosMeasure :=
  isOpenPosMeasure_of_smulInvariantMeasure G (homogeneousMeasure G X)

end BasicInstances

section Integration

variable {G X E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [Nonempty X] [MulAction G X] [ContinuousSMul G X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bochner integration against `homogeneousMeasure G X` equals integration along any orbit
`g ↦ g • x₀` with respect to `TopologicalGroup.haarProbMeasure G` for any
`AEStronglyMeasurable` integrand. -/
theorem integral_homogeneousMeasure_eq_haarProbMeasure_of_aestronglyMeasurable
    [MulAction.IsPretransitive G X] {f : X → E}
    (hf : AEStronglyMeasurable f (homogeneousMeasure G X)) (x₀ : X) :
    ∫ x, f x ∂homogeneousMeasure G X =
      ∫ g, f (g • x₀) ∂TopologicalGroup.haarProbMeasure G := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have hmeas : AEMeasurable (fun g : G ↦ g • x₀) (TopologicalGroup.haarProbMeasure G) :=
    (continuous_id.smul continuous_const).aemeasurable
  have hfm : AEStronglyMeasurable f
      (Measure.map (fun g : G ↦ g • x₀) (TopologicalGroup.haarProbMeasure G)) := by
    rwa [← homogeneousMeasure_eq_map x₀]
  rw [homogeneousMeasure_eq_map x₀, integral_map hmeas hfm]

/-- Bochner integration of a continuous function `f : X → E` against `homogeneousMeasure G X`
equals integration along any orbit `g ↦ g • x₀` with respect to
`TopologicalGroup.haarProbMeasure G`. -/
theorem integral_homogeneousMeasure_eq_haarProbMeasure
    [CompactSpace X] [MulAction.IsPretransitive G X] {f : X → E} (hf : Continuous f) (x₀ : X) :
    ∫ x, f x ∂homogeneousMeasure G X =
      ∫ g, f (g • x₀) ∂TopologicalGroup.haarProbMeasure G :=
  integral_homogeneousMeasure_eq_haarProbMeasure_of_aestronglyMeasurable
    hf.aestronglyMeasurable_of_compactSpace x₀

/-- Left translation by any `g : G` preserves Bochner integrals against `homogeneousMeasure G X`. -/
@[simp]
theorem integral_homogeneousMeasure_smul (f : X → E) (g : G) :
    ∫ x, f (g • x) ∂homogeneousMeasure G X = ∫ x, f x ∂homogeneousMeasure G X :=
  integral_smul_eq_self f

end Integration

/-! ### 3. Weil's uniqueness theorem, Haar identification, and equivariant transport -/

section WeilsUniqueness

/-- **Weil's Uniqueness Theorem for Compact Homogeneous Spaces**: if a compact topological group `G`
acts continuously and transitively on a nonempty compact Hausdorff Borel space `X`, then
`MeasureTheory.homogeneousMeasure G X` is the unique regular `G`-invariant Borel probability measure
on `X`. -/
theorem eq_homogeneousMeasure_of_regular {G X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X]
    [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] [ν.Regular] [SMulInvariantMeasure G X ν] :
    ν = homogeneousMeasure G X := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let μG : Measure G := Measure.haarProbMeasure G
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  let F : X → G → ℝ := fun x g ↦ f (g • x)
  have hF_cont : Continuous F.uncurry :=
    f.continuous.comp (continuous_snd.smul continuous_fst)
  have hF_supp : HasCompactSupport F.uncurry := HasCompactSupport.of_compactSpace _
  have hswap : ∫ x, (∫ g, f (g • x) ∂μG) ∂ν = ∫ g, (∫ x, f (g • x) ∂ν) ∂μG :=
    integral_integral_swap_of_hasCompactSupport hF_cont hF_supp
  have hlhs : ∫ x, (∫ g, f (g • x) ∂μG) ∂ν = ∫ y, f y ∂homogeneousMeasure G X := by
    have hinner : ∀ x : X, ∫ g, f (g • x) ∂μG = ∫ y, f y ∂homogeneousMeasure G X := fun x ↦ by
      have h := integral_homogeneousMeasure_eq_haarProbMeasure (G := G) f.continuous x
      rw [TopologicalGroup.haarProbMeasure_def] at h
      exact h.symm
    simp_rw [hinner, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hrhs : ∫ g, (∫ x, f (g • x) ∂ν) ∂μG = ∫ x, f x ∂ν := by
    have hinner : ∀ g : G, ∫ x, f (g • x) ∂ν = ∫ x, f x ∂ν := fun g ↦
      integral_smul_eq_self (G := G) (μ := ν) (f : X → ℝ)
    simp_rw [hinner, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  exact (hlhs.symm.trans hswap).trans hrhs |>.symm

/-- Existence and uniqueness of a regular `G`-invariant Borel probability measure on a nonempty
compact Hausdorff homogeneous space `X` under a continuous transitive action of a compact
topological group `G`. -/
theorem exists_unique_regular_smulInvariantMeasure (G X : Type*)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X]
    [MeasurableSpace X] [BorelSpace X] :
    ∃! μ : Measure X, IsProbabilityMeasure μ ∧ μ.Regular ∧ SMulInvariantMeasure G X μ :=
  ⟨homogeneousMeasure G X, ⟨inferInstance, inferInstance, inferInstance⟩, fun ν ⟨_, _, _⟩ ↦
    eq_homogeneousMeasure_of_regular ν⟩

/-- When `G` acts on itself by left multiplication, `homogeneousMeasure G G` coincides with the
normalized compact Haar probability measure `MeasureTheory.Measure.haarProbMeasure G`. -/
theorem homogeneousMeasure_self_eq_haarProbMeasure (G : Type*)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] :
    homogeneousMeasure G G = Measure.haarProbMeasure G :=
  (eq_homogeneousMeasure_of_regular (Measure.haarProbMeasure G)).symm

private lemma map_haarProbMeasure_continuousMulEquiv_borel {G H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (φ : G ≃ₜ* H) :
    @Measure.map G H (borel G) (borel H) φ (TopologicalGroup.haarProbMeasure G) =
      TopologicalGroup.haarProbMeasure H := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  rw [TopologicalGroup.haarProbMeasure_def, TopologicalGroup.haarProbMeasure_def]
  exact Measure.map_haarProbMeasure_continuousMulEquiv φ

private lemma map_map_borel_group {G H Y : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H]
    [TopologicalSpace Y] [MulAction H Y] [ContinuousSMul H Y] [MeasurableSpace Y] [BorelSpace Y]
    (φ : G ≃ₜ* H) (y₀ : Y) :
    @Measure.map H Y (borel H) _ (fun h : H ↦ h • y₀)
        (@Measure.map G H (borel G) (borel H) φ (TopologicalGroup.haarProbMeasure G)) =
      @Measure.map G Y (borel G) _ (fun g : G ↦ φ g • y₀)
        (TopologicalGroup.haarProbMeasure G) := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  have hφ : Measurable (φ : G → H) := (ContinuousMapClass.map_continuous φ).measurable
  have horb : Measurable (fun h : H ↦ h • y₀) := (continuous_id.smul continuous_const).measurable
  exact Measure.map_map horb hφ

/-- Equivariant pushforward of `homogeneousMeasure`: if `φ : G ≃ₜ* H` is a topological group
isomorphism and `f : X → Y` is a continuous `φ`-equivariant map between transitive `G`- and
`H`-spaces, then `Measure.map f (homogeneousMeasure G X) = homogeneousMeasure H Y`. -/
theorem homogeneousMeasure_map_of_continuous {G H X Y : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [TopologicalSpace X] [Nonempty X] [MulAction G X] [ContinuousSMul G X]
    [MulAction.IsPretransitive G X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [Nonempty Y] [MulAction H Y] [ContinuousSMul H Y]
    [MulAction.IsPretransitive H Y] [MeasurableSpace Y] [BorelSpace Y]
    (φ : G ≃ₜ* H) {f : X → Y} (hf : Continuous f)
    (hfeq : ∀ (g : G) (x : X), f (g • x) = φ g • f x) :
    Measure.map f (homogeneousMeasure G X) = homogeneousMeasure H Y := by
  let x₀ : X := Classical.arbitrary X
  have hcomp : f ∘ (fun g : G ↦ g • x₀) = (fun g : G ↦ φ g • f x₀) := by
    ext g
    simp [hfeq g x₀]
  have h1 :
      Measure.map f (@Measure.map G X (borel G) _ (fun g : G ↦ g • x₀)
          (TopologicalGroup.haarProbMeasure G)) =
        @Measure.map G Y (borel G) _ (fun g : G ↦ φ g • f x₀)
          (TopologicalGroup.haarProbMeasure G) := by
    let _ : MeasurableSpace G := borel G
    have _ : BorelSpace G := ⟨rfl⟩
    have horb : Measurable (fun g : G ↦ g • x₀) := (continuous_id.smul continuous_const).measurable
    rw [Measure.map_map hf.measurable horb, hcomp]
  rw [homogeneousMeasure_eq_map x₀, h1, ← map_map_borel_group φ (f x₀),
    map_haarProbMeasure_continuousMulEquiv_borel φ, ← homogeneousMeasure_eq_map (f x₀)]

/-- Equivariant homeomorphism invariance of `homogeneousMeasure` under a fixed group `G`. -/
theorem homogeneousMeasure_map_equiv {G X Y : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TopologicalSpace X] [Nonempty X] [MulAction G X] [ContinuousSMul G X]
    [MulAction.IsPretransitive G X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [Nonempty Y] [MulAction G Y] [ContinuousSMul G Y]
    [MulAction.IsPretransitive G Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ₜ Y) (heq : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    Measure.map e (homogeneousMeasure G X) = homogeneousMeasure G Y :=
  homogeneousMeasure_map_of_continuous (ContinuousMulEquiv.refl G) e.continuous heq

end WeilsUniqueness

/-! ### 4. Concrete positive and sharpness witnesses -/

section Witnesses

/-- On any finite nonempty discrete homogeneous Borel space `X` under a continuous transitive
action of a compact topological group `G`, `homogeneousMeasure G X` assigns mass
`(Fintype.card X)⁻¹` to every singleton `{x}`. -/
theorem homogeneousMeasure_singleton_eq_inv_card {G X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TopologicalSpace X] [Nonempty X] [Fintype X] [MulAction G X] [ContinuousSMul G X]
    [MulAction.IsPretransitive G X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSingletonClass X] (x : X) :
    homogeneousMeasure G X {x} = (Fintype.card X : ℝ≥0∞)⁻¹ := by
  let μ := homogeneousMeasure G X
  have hconst : ∀ y : X, μ {y} = μ {x} := fun y ↦ by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
    rw [← hg, ← Set.smul_set_singleton, measure_smul]
  have huniv : (Set.univ : Set X) = ⋃ y ∈ (Finset.univ : Finset X), ({y} : Set X) := by
    ext z
    simp
  have hmul : (Fintype.card X : ℝ≥0∞) * μ {x} = 1 := by
    calc
      (Fintype.card X : ℝ≥0∞) * μ {x}
          = ∑ y ∈ (Finset.univ : Finset X), μ {y} := by
            simp [hconst, Finset.sum_const, nsmul_eq_mul]
      _ = μ (⋃ y ∈ (Finset.univ : Finset X), ({y} : Set X)) := by
            rw [measure_biUnion_finset (fun a _ b _ hab ↦ disjoint_singleton.mpr hab)
              fun y _ ↦ measurableSet_singleton y]
      _ = μ Set.univ := by rw [← huniv]
      _ = 1 := measure_univ
  have hc0 : (Fintype.card X : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hctop : (Fintype.card X : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc
    μ {x} = ((Fintype.card X : ℝ≥0∞)⁻¹ * (Fintype.card X : ℝ≥0∞)) * μ {x} := by
          rw [ENNReal.inv_mul_cancel hc0 hctop, one_mul]
    _ = (Fintype.card X : ℝ≥0∞)⁻¹ * ((Fintype.card X : ℝ≥0∞) * μ {x}) := mul_assoc _ _ _
    _ = (Fintype.card X : ℝ≥0∞)⁻¹ := by rw [hmul, mul_one]

/-- Positive finite non-abelian witness on `DihedralGroup 4`: under the discrete topology and
discrete Borel `σ`-algebra, `DihedralGroup 4` is non-commutative and every singleton `{x}` has
homogeneous probability measure `1 / 8`. -/
theorem homogeneousMeasure_dihedral_four_singleton (x : DihedralGroup 4) :
    let _ : TopologicalSpace (DihedralGroup 4) := ⊥
    let _ : DiscreteTopology (DihedralGroup 4) := ⟨rfl⟩
    let _ : IsTopologicalGroup (DihedralGroup 4) :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    let _ : MeasurableSpace (DihedralGroup 4) := borel (DihedralGroup 4)
    ¬ IsMulCommutative (DihedralGroup 4) ∧
      homogeneousMeasure (DihedralGroup 4) (DihedralGroup 4) {x} = (8 : ℝ≥0∞)⁻¹ := by
  let _ : TopologicalSpace (DihedralGroup 4) := ⊥
  let _ : DiscreteTopology (DihedralGroup 4) := ⟨rfl⟩
  let _ : IsTopologicalGroup (DihedralGroup 4) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  let _ : MeasurableSpace (DihedralGroup 4) := borel (DihedralGroup 4)
  have _ : BorelSpace (DihedralGroup 4) := ⟨rfl⟩
  have hnoncomm : ¬ IsMulCommutative (DihedralGroup 4) :=
    DihedralGroup.not_commutative (by decide) (by decide)
  have hcard : homogeneousMeasure (DihedralGroup 4) (DihedralGroup 4) {x} = (8 : ℝ≥0∞)⁻¹ := by
    have h := homogeneousMeasure_singleton_eq_inv_card (G := DihedralGroup 4) x
    simpa [DihedralGroup.card] using h
  exact ⟨hnoncomm, hcard⟩

/-- Positive non-principal transitive witness: the non-abelian symmetric group `Equiv.Perm (Fin 3)`
(of order `6`) acts continuously and transitively with nontrivial point stabilizers on `Fin 3`,
and its homogeneous probability measure gives mass `1 / 3` to every singleton `{i}`. -/
theorem homogeneousMeasure_perm_fin_three_singleton (i : Fin 3) :
    let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    let _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
    let _ : IsTopologicalGroup (Equiv.Perm (Fin 3)) :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    ¬ IsMulCommutative (Equiv.Perm (Fin 3)) ∧
      MulAction.IsPretransitive (Equiv.Perm (Fin 3)) (Fin 3) ∧
      homogeneousMeasure (Equiv.Perm (Fin 3)) (Fin 3) {i} = (3 : ℝ≥0∞)⁻¹ := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  let _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  let _ : IsTopologicalGroup (Equiv.Perm (Fin 3)) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  have _ : ContinuousSMul (Equiv.Perm (Fin 3)) (Fin 3) := ⟨continuous_of_discreteTopology⟩
  have hnoncomm : ¬ IsMulCommutative (Equiv.Perm (Fin 3)) := by
    intro h
    have hc : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 =
        Equiv.swap 1 2 * Equiv.swap 0 1 := h.is_comm.comm _ _
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) hc
    revert h0
    decide
  have htrans : MulAction.IsPretransitive (Equiv.Perm (Fin 3)) (Fin 3) :=
    ⟨fun a b ↦ ⟨Equiv.swap a b, Equiv.swap_apply_left a b⟩⟩
  have hcard : homogeneousMeasure (Equiv.Perm (Fin 3)) (Fin 3) {i} = (3 : ℝ≥0∞)⁻¹ := by
    simpa using homogeneousMeasure_singleton_eq_inv_card (G := Equiv.Perm (Fin 3)) i
  exact ⟨hnoncomm, htrans, hcard⟩

/-- On the unit circle `Circle`, `homogeneousMeasure Circle Circle` coincides with the normalized
compact Haar probability measure `MeasureTheory.Measure.haarProbMeasure Circle`. -/
theorem homogeneousMeasure_circle_eq_haarProbMeasure :
    homogeneousMeasure Circle Circle = Measure.haarProbMeasure Circle :=
  homogeneousMeasure_self_eq_haarProbMeasure Circle

private lemma circle_exp_eq_one_iff_of_abs_lt {t : ℝ} (ht : |t| < 2 * Real.pi) :
    Circle.exp t = 1 ↔ t = 0 := by
  constructor
  · intro h
    have hC : Complex.exp (↑t * Complex.I) = 1 := by
      simpa [Circle.coe_exp, Circle.coe_one] using congrArg (fun z : Circle ↦ (z : ℂ)) h
    rw [Complex.exp_eq_one_iff] at hC
    rcases hC with ⟨k, hk⟩
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hk' : (t : ℂ) = (k : ℂ) * (2 * Real.pi) := by
      apply mul_right_cancel₀ hI
      calc
        (t : ℂ) * Complex.I = k * (2 * ↑Real.pi * Complex.I) := hk
        _ = (k : ℂ) * (2 * Real.pi) * Complex.I := by ring
    have hre : t = (k : ℝ) * (2 * Real.pi) := by
      simpa using congrArg Complex.re hk'
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        have hle : t ≤ -(2 * Real.pi) := by
          rw [hre]
          nlinarith [Real.pi_pos]
        have habs := abs_lt.mp ht
        linarith
      · have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
        have hge : 2 * Real.pi ≤ t := by
          rw [hre]
          nlinarith [Real.pi_pos]
        have habs := abs_lt.mp ht
        linarith
    simp [hre, hk0]
  · intro h
    subst h
    exact Circle.exp_zero

/-- Infinite non-discrete compact Hausdorff witness on `Circle`: `Circle` is infinite, every
singleton `{z}` has `homogeneousMeasure Circle Circle` mass `0`, and every nonempty open metric
ball `Metric.ball z r` (`r > 0`) has strictly positive measure. -/
theorem homogeneousMeasure_circle_witness :
    Infinite Circle ∧
      (∀ z : Circle, homogeneousMeasure Circle Circle {z} = 0) ∧
      (∀ (z : Circle) {r : ℝ}, 0 < r →
        0 < homogeneousMeasure Circle Circle (Metric.ball z r)) := by
  let f : ℕ → Circle := fun n ↦ Circle.exp (1 / ((n : ℝ) + 1))
  have hf_ne_one : ∀ n : ℕ, f n ≠ 1 := fun n h ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hle : 1 / ((n : ℝ) + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hlt : |1 / ((n : ℝ) + 1 : ℝ)| < 2 * Real.pi := by
      rw [abs_of_pos hpos]
      linarith [Real.two_le_pi]
    exact hpos.ne' ((circle_exp_eq_one_iff_of_abs_lt hlt).mp h)
  have hf_inj : Function.Injective f := fun m n hmn ↦ by
    change Circle.exp (1 / ((m : ℝ) + 1)) = Circle.exp (1 / ((n : ℝ) + 1)) at hmn
    have h1 : Circle.exp (1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1)) = 1 := by
      rw [Circle.exp_sub, hmn, div_self']
    have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hm_le : 1 / ((m : ℝ) + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hn_le : 1 / ((n : ℝ) + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have habs : |1 / ((m : ℝ) + 1 : ℝ) - 1 / ((n : ℝ) + 1 : ℝ)| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [Real.two_le_pi]
    have hdiff : 1 / ((m : ℝ) + 1 : ℝ) - 1 / ((n : ℝ) + 1 : ℝ) = 0 :=
      (circle_exp_eq_one_iff_of_abs_lt habs).mp h1
    have heq : (m : ℝ) + 1 = (n : ℝ) + 1 := by
      have heq_inv : ((m : ℝ) + 1)⁻¹ = ((n : ℝ) + 1)⁻¹ := by
        simpa [one_div] using sub_eq_zero.mp hdiff
      exact inv_injective heq_inv
    exact Nat.cast_injective (add_right_cancel heq)
  have hInf : Infinite Circle := Infinite.of_injective f hf_inj
  have hNeBot : (𝓝[≠] (1 : Circle)).NeBot := by
    have htend0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have htend1 : Tendsto f atTop (𝓝 (1 : Circle)) := by
      have hc := (Circle.exp.continuous.tendsto 0).comp htend0
      simpa [f, Function.comp_def, Circle.exp_zero] using hc
    have htend_within : Tendsto f atTop (𝓝[≠] (1 : Circle)) :=
      tendsto_nhdsWithin_iff.mpr ⟨htend1, Eventually.of_forall hf_ne_one⟩
    exact htend_within.neBot
  have hNull : ∀ z : Circle, homogeneousMeasure Circle Circle {z} = 0 := fun z ↦ by
    rw [homogeneousMeasure_circle_eq_haarProbMeasure]
    exact measure_singleton z
  have hBall : ∀ (z : Circle) {r : ℝ}, 0 < r →
      0 < homogeneousMeasure Circle Circle (Metric.ball z r) := fun z r hr ↦
    Metric.measure_ball_pos (homogeneousMeasure Circle Circle) z hr
  exact ⟨hInf, hNull, hBall⟩

/-- **Sharpness of `SMulInvariantMeasure`**: under the transitive permutation action of
`Equiv.Perm (Fin 2)` on `Fin 2`, `Measure.dirac 0` is a regular Borel probability measure, yet
violates `SMulInvariantMeasure`, fails `IsOpenPosMeasure`, and differs from
`homogeneousMeasure (Equiv.Perm (Fin 2)) (Fin 2)`. -/
theorem exists_regular_prob_not_smulInvariant_fin_two :
    let _ : TopologicalSpace (Equiv.Perm (Fin 2)) := ⊥
    let _ : DiscreteTopology (Equiv.Perm (Fin 2)) := ⟨rfl⟩
    let _ : IsTopologicalGroup (Equiv.Perm (Fin 2)) :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    IsProbabilityMeasure (Measure.dirac (0 : Fin 2)) ∧
      (Measure.dirac (0 : Fin 2)).Regular ∧
      (¬ SMulInvariantMeasure (Equiv.Perm (Fin 2)) (Fin 2) (Measure.dirac (0 : Fin 2))) ∧
      (¬ (Measure.dirac (0 : Fin 2)).IsOpenPosMeasure) ∧
      Measure.dirac (0 : Fin 2) ≠ homogeneousMeasure (Equiv.Perm (Fin 2)) (Fin 2) := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 2)) := ⊥
  let _ : DiscreteTopology (Equiv.Perm (Fin 2)) := ⟨rfl⟩
  let _ : IsTopologicalGroup (Equiv.Perm (Fin 2)) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  have _ : ContinuousSMul (Equiv.Perm (Fin 2)) (Fin 2) := ⟨continuous_of_discreteTopology⟩
  have hnotinv :
      ¬ SMulInvariantMeasure (Equiv.Perm (Fin 2)) (Fin 2) (Measure.dirac (0 : Fin 2)) := by
    intro hinv
    have hpre : (Equiv.swap (0 : Fin 2) 1 • ·) ⁻¹' ({0} : Set (Fin 2)) = {1} := by
      ext x
      fin_cases x <;> simp
    have heq := SMulInvariantMeasure.measure_preimage_smul (M := Equiv.Perm (Fin 2))
      (α := Fin 2) (μ := Measure.dirac (0 : Fin 2)) (Equiv.swap 0 1) (measurableSet_singleton 0)
    rw [hpre] at heq
    simp at heq
  have hnotopen : ¬ (Measure.dirac (0 : Fin 2)).IsOpenPosMeasure := by
    intro hop
    have hpos := (isOpen_discrete ({1} : Set (Fin 2))).measure_pos (Measure.dirac (0 : Fin 2))
      ⟨1, rfl⟩
    simp at hpos
  have hne : Measure.dirac (0 : Fin 2) ≠ homogeneousMeasure (Equiv.Perm (Fin 2)) (Fin 2) := by
    intro heq
    have htrans : MulAction.IsPretransitive (Equiv.Perm (Fin 2)) (Fin 2) :=
      ⟨fun a b ↦ ⟨Equiv.swap a b, Equiv.swap_apply_left a b⟩⟩
    have h0 := congrArg (fun μ : Measure (Fin 2) ↦ μ {0}) heq
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0),
      homogeneousMeasure_singleton_eq_inv_card (G := Equiv.Perm (Fin 2)) 0] at h0
    simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, Fintype.card_fin] at h0
    have hmul : (1 : ℝ≥0∞) * 2 = (2 : ℝ≥0∞)⁻¹ * 2 := congrArg (· * 2) h0
    rw [one_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)] at hmul
    norm_num at hmul
  exact ⟨inferInstance, inferInstance, hnotinv, hnotopen, hne⟩

/-- **Sharpness of `MulAction.IsPretransitive`**: under the trivial continuous action of `Unit` on
`Fin 2`, `MulAction.IsPretransitive` fails, while `Measure.dirac 0` and `Measure.dirac 1` are
distinct `Unit`-invariant regular Borel probability measures, neither of which is open-positive. -/
theorem exists_smulInvariant_regular_prob_not_isPretransitive_fin_two :
    let _ : MulAction Unit (Fin 2) :=
      { smul := fun _ x ↦ x
        one_smul := fun _ ↦ rfl
        mul_smul := fun _ _ _ ↦ rfl }
    (¬ MulAction.IsPretransitive Unit (Fin 2)) ∧
      IsProbabilityMeasure (Measure.dirac (0 : Fin 2)) ∧
      (Measure.dirac (0 : Fin 2)).Regular ∧
      SMulInvariantMeasure Unit (Fin 2) (Measure.dirac (0 : Fin 2)) ∧
      IsProbabilityMeasure (Measure.dirac (1 : Fin 2)) ∧
      (Measure.dirac (1 : Fin 2)).Regular ∧
      SMulInvariantMeasure Unit (Fin 2) (Measure.dirac (1 : Fin 2)) ∧
      Measure.dirac (0 : Fin 2) ≠ Measure.dirac (1 : Fin 2) ∧
      ¬ (Measure.dirac (0 : Fin 2)).IsOpenPosMeasure := by
  let instAct : MulAction Unit (Fin 2) :=
    { smul := fun _ x ↦ x
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  have hnottrans : ¬ @MulAction.IsPretransitive Unit (Fin 2) instAct.toSMul := by
    rintro ⟨h⟩
    obtain ⟨_, h01⟩ := h (0 : Fin 2) (1 : Fin 2)
    change (0 : Fin 2) = 1 at h01
    revert h01
    decide
  have hinv0 : @SMulInvariantMeasure Unit (Fin 2) instAct.toSMul _ (Measure.dirac (0 : Fin 2)) :=
    ⟨fun _ _ _ ↦ rfl⟩
  have hinv1 : @SMulInvariantMeasure Unit (Fin 2) instAct.toSMul _ (Measure.dirac (1 : Fin 2)) :=
    ⟨fun _ _ _ ↦ rfl⟩
  have hne : Measure.dirac (0 : Fin 2) ≠ Measure.dirac (1 : Fin 2) := by
    intro h
    have h0 := congrArg (fun μ : Measure (Fin 2) ↦ μ {0}) h
    simp at h0
  have hnotopen : ¬ (Measure.dirac (0 : Fin 2)).IsOpenPosMeasure := by
    intro hop
    have hpos := (isOpen_discrete ({1} : Set (Fin 2))).measure_pos (Measure.dirac (0 : Fin 2))
      ⟨1, rfl⟩
    simp at hpos
  exact ⟨hnottrans, inferInstance, inferInstance, hinv0, inferInstance, inferInstance, hinv1, hne,
    hnotopen⟩

end Witnesses

end MeasureTheory
