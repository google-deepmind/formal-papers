/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.GroupTheory.Amenable.Basic
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

import TauCeti.GroupTheory.Amenable.Int
import TauCeti.Topology.Algebra.Group.Quotient.Section

/-!
# Amenability of Open Subgroups of Topological Groups

Every open subgroup `H : OpenSubgroup G` of an amenable topological group `G` (`TauCeti.Amenable G`)
is itself amenable (`PaperLib.OpenSubgroup.amenable`), without assuming discreteness, local
compactness, or `σ`-compactness of `G`.

Using a continuous right-coset factorization `g = w g * r g` with `w : G → H` continuous and
left-`H`-equivariant (`w (h * g) = h * w g`), pulling back any `f : TauCeti.UCB H` along `w`
produces `f ∘ w ∈ TauCeti.ucb G` because `H` is open in `G` and left-uniform continuity on `H`
restricts from neighborhoods of `1` in `H` to neighborhoods of `1` in `G`. Restricting a
left-invariant mean on `G` along `f ↦ f ∘ w` yields a left-invariant mean on `H`. All results are
proved under standard Lean axioms.

## Main definitions

* `PaperLib.OpenSubgroup.pullbackRightCosetUCB`: unital `ℝ`-algebra homomorphism
  `TauCeti.UCB H →ₐ[ℝ] TauCeti.UCB G` induced by a continuous left-`H`-equivariant map `w : G → H`.
* `PaperLib.OpenSubgroup.meanPullbackRightCoset`: restriction of a mean on `G` to `H` along `w`.

## Main results

* `PaperLib.OpenSubgroup.compContinuous_rightCoset_mem_ucb`: pulling back `f ∈ TauCeti.ucb H` along
  a continuous left-`H`-equivariant map `w : G → H` lands in `TauCeti.ucb G`.
* `PaperLib.OpenSubgroup.monotone_pullbackRightCosetUCB`: order preservation of
  `pullbackRightCosetUCB`.
* `PaperLib.OpenSubgroup.pullbackRightCosetUCB_leftTranslation`: equivariance of
  `pullbackRightCosetUCB` under left translation by `h : H`.
* `PaperLib.OpenSubgroup.isLeftInvariant_meanPullbackRightCoset`: pullback of a left-invariant
  mean along `w` is left-invariant.
* `PaperLib.OpenSubgroup.amenable`: every `H : OpenSubgroup G` of an amenable topological group `G`
  is amenable.
* `PaperLib.Subgroup.amenable_of_isOpen`: every open `H : Subgroup G` of an amenable topological
  group `G` is amenable.

## References

* A. L. T. Paterson, *Amenability*, Mathematical Surveys and Monographs, vol. 29, American
  Mathematical Society, Providence, RI, 1988, doi:10.1090/surv/029.
* N. W. Rickert, *Amenable groups and groups with the fixed point property*, Trans. Amer. Math.
  Soc. 127 (1967), 221–232.
* Mita D. Ramabulana, *Delsarte-type extremal problems and convolution roots on homogeneous
  spaces*, arXiv:2511.13908 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter TauCeti Topology
open scoped BoundedContinuousFunction

namespace PaperLib

namespace OpenSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Precomposing a bounded left-uniformly continuous function `f ∈ ucb H` on an open subgroup `H`
with a continuous left-`H`-equivariant map `w : G → H` yields a function in `ucb G`. -/
theorem compContinuous_rightCoset_mem_ucb (H : OpenSubgroup G) (w : G → H)
    (hw_cont : Continuous w) (hw_mul : ∀ (h : H) (g : G), w ((h : G) * g) = h * w g)
    {f : H →ᵇ ℝ} (hf : f ∈ ucb H) :
    f.compContinuous ⟨w, hw_cont⟩ ∈ ucb G := by
  rw [mem_ucb_iff] at hf ⊢
  intro ε hε
  obtain ⟨U, hU_nhds, hU_bound⟩ := eventually_iff_exists_mem.mp (hf ε hε)
  obtain ⟨V, hVU, hV_open, h1V⟩ := mem_nhds_iff.mp hU_nhds
  have hVG_open : IsOpen (((↑) : H → G) '' V) :=
    H.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V hV_open
  have hVG_nhds : (((↑) : H → G) '' V) ∈ 𝓝 (1 : G) :=
    hVG_open.mem_nhds ⟨1, h1V, rfl⟩
  filter_upwards [hVG_nhds] with u hu x
  obtain ⟨v, hvV, rfl⟩ := hu
  rw [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, hw_mul v x]
  exact hU_bound v (hVU hvV) (w x)

/-- Unital `ℝ`-algebra pullback `UCB H →ₐ[ℝ] UCB G` induced by a continuous left-`H`-equivariant
map `w : G → H`. -/
def pullbackRightCosetUCB (H : OpenSubgroup G) (w : G → H) (hw_cont : Continuous w)
    (hw_mul : ∀ (h : H) (g : G), w ((h : G) * g) = h * w g) : UCB H →ₐ[ℝ] UCB G where
  toFun f := ⟨(f : H →ᵇ ℝ).compContinuous ⟨w, hw_cont⟩,
    compContinuous_rightCoset_mem_ucb H w hw_cont hw_mul f.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Pointwise evaluation of `PaperLib.OpenSubgroup.pullbackRightCosetUCB`. -/
@[simp, grind =]
theorem pullbackRightCosetUCB_apply (H : OpenSubgroup G) (w : G → H) (hw_cont : Continuous w)
    (hw_mul : ∀ (h : H) (g : G), w ((h : G) * g) = h * w g) (f : UCB H) (x : G) :
    (pullbackRightCosetUCB H w hw_cont hw_mul f : G →ᵇ ℝ) x = (f : H →ᵇ ℝ) (w x) := by
  dsimp [pullbackRightCosetUCB]
  rfl

/-- `PaperLib.OpenSubgroup.pullbackRightCosetUCB` preserves pointwise order on `UCB`. -/
theorem monotone_pullbackRightCosetUCB (H : OpenSubgroup G) (w : G → H)
    (hw_cont : Continuous w) (hw_mul : ∀ (h : H) (g : G), w ((h : G) * g) = h * w g) :
    Monotone (pullbackRightCosetUCB H w hw_cont hw_mul) :=
  fun _ _ h x ↦ h (w x)

/-- `PaperLib.OpenSubgroup.pullbackRightCosetUCB` intertwines left translation by `h : H` with
left translation by `(h : G)`. -/
@[simp]
theorem pullbackRightCosetUCB_leftTranslation (H : OpenSubgroup G) (w : G → H)
    (hw_cont : Continuous w) (hw_mul : ∀ (h : H) (g : G), w ((h : G) * g) = h * w g)
    (h : H) (f : UCB H) :
    pullbackRightCosetUCB H w hw_cont hw_mul (UCB.leftTranslation h f) =
      UCB.leftTranslation (h : G) (pullbackRightCosetUCB H w hw_cont hw_mul f) := by
  ext x
  simp only [pullbackRightCosetUCB_apply, UCB.leftTranslation_apply]
  rw [← Subgroup.coe_inv, hw_mul h⁻¹ x]

/-- Restriction of a mean on `G` along a continuous left-`H`-equivariant map `w : G → H`. -/
def meanPullbackRightCoset (H : OpenSubgroup G) (w : G → H) (hw_cont : Continuous w)
    (hw_mul : ∀ (h : H) (g : G), w ((h : G) * g) = h * w g) (m : Mean G) : Mean H :=
  Mean.mk₀
    (m.toPositiveLinearMap.toLinearMap.comp
      (pullbackRightCosetUCB H w hw_cont hw_mul).toLinearMap)
    (fun f hf ↦ (map_zero m.toPositiveLinearMap).symm.trans_le
      (OrderHomClass.mono m (monotone_pullbackRightCosetUCB H w hw_cont hw_mul hf)))
    (by
      change m (pullbackRightCosetUCB H w hw_cont hw_mul 1) = 1
      rw [map_one, m.map_one])

/-- Evaluation formula for `PaperLib.OpenSubgroup.meanPullbackRightCoset`. -/
@[simp, grind =]
theorem meanPullbackRightCoset_apply (H : OpenSubgroup G) (w : G → H) (hw_cont : Continuous w)
    (hw_mul : ∀ (h : H) (g : G), w ((h : G) * g) = h * w g) (m : Mean G) (f : UCB H) :
    meanPullbackRightCoset H w hw_cont hw_mul m f =
      m (pullbackRightCosetUCB H w hw_cont hw_mul f) := by
  rw [meanPullbackRightCoset, Mean.mk₀_apply]
  rfl

/-- Restricting a left-invariant mean on `G` along `w : G → H` produces a left-invariant mean on
`H`. -/
theorem isLeftInvariant_meanPullbackRightCoset (H : OpenSubgroup G) (w : G → H)
    (hw_cont : Continuous w) (hw_mul : ∀ (h : H) (g : G), w ((h : G) * g) = h * w g)
    {m : Mean G} (hm : m.IsLeftInvariant) :
    (meanPullbackRightCoset H w hw_cont hw_mul m).IsLeftInvariant := by
  rw [Mean.isLeftInvariant_iff]
  intro h f
  simp only [meanPullbackRightCoset_apply,
    pullbackRightCosetUCB_leftTranslation H w hw_cont hw_mul h f]
  exact hm.apply_leftTranslation (h : G) _

/-- Every open subgroup `H : OpenSubgroup G` of an amenable topological group `G` is amenable. -/
theorem amenable [Amenable G] (H : OpenSubgroup G) : Amenable H := by
  obtain ⟨m, hm⟩ := Amenable.exists_isLeftInvariant (G := G)
  obtain ⟨w, _, hw_cont, _, _, hw_mul, _, _⟩ :=
    H.toSubgroup.exists_continuous_rightCosetFactorization_of_isOpen H.isOpen'
  have hw_cont' : Continuous (fun g : G ↦ (⟨(w g : G), (w g).property⟩ : H)) :=
    continuous_induced_rng.2 (continuous_subtypeVal.comp hw_cont)
  exact ⟨⟨meanPullbackRightCoset H (fun g ↦ ⟨(w g : G), (w g).property⟩) hw_cont'
    (fun h g ↦ Subtype.ext (congrArg Subtype.val (hw_mul h g))) m,
    isLeftInvariant_meanPullbackRightCoset H _ hw_cont' _ hm⟩⟩

end OpenSubgroup

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every open subgroup `H : Subgroup G` of an amenable topological group `G` is amenable. -/
theorem amenable_of_isOpen [Amenable G] (H : Subgroup G) (hH : IsOpen (H : Set G)) :
    Amenable H :=
  OpenSubgroup.amenable ⟨H, hH⟩

end Subgroup

example : Amenable (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))) :=
  let _ : Amenable (Multiplicative ℤ) := Amenable.multiplicative_int
  Subgroup.amenable_of_isOpen _ (isOpen_discrete _)

end PaperLib
