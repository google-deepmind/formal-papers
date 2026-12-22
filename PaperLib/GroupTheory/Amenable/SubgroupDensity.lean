/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Amenable.CompactDensity

import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.Extension

/-!
# Subgroup Mean Extensions, Density Scaling Laws, and Mean–Compact Convolution

Invariant mean pullbacks along surjections, unique extremality-preserving finite-index subgroup mean
extensions, the finite-index subgroup Radon–Nikodym scaling law (with Bohr compactification
specialization), the mean-to-compact convolution bridge in both operand orders, and concrete
`[Nontrivial]` witnesses and sharpness counterexamples (demonstrating necessity of `Mean.invConj`
in the left-compact bridge and of the index ratio `[K : K_H] / [G : H]` in subgroup density
extension). All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `TauCeti.UCB.restrictAddSubgroup`: restriction of `UCB (Multiplicative G)` to a subgroup
  `H : AddSubgroup G`.
* `TopologicalAddGroup.extendSubgroupMean`: canonical extension of a left-invariant mean on a
  finite-index subgroup `H ≤ G` to `Multiplicative G`.
* `TopologicalAddGroup.closureImageAddSubgroup`, `TopologicalAddGroup.restrictClosureImageHom`:
  closure `K_H = \overline{τ(H)}` in `K` and dense-range restriction `H →ₜ+ K_H`.

## Main results

* `TopologicalAddGroup.exists_pushforwardAddMean_eq`: existence of invariant mean pullbacks along
  surjective group homomorphisms.
* `TopologicalAddGroup.isLeftInvariant_extendSubgroupMean`,
  `TopologicalAddGroup.extendSubgroupMean_apply_of_vanish_compl`,
  `TopologicalAddGroup.eq_extendSubgroupMean_of_vanish_compl`,
  `TopologicalAddGroup.existsUnique_extendSubgroupMean`,
  `TopologicalAddGroup.isExtremalLeftInvariant_extendSubgroupMean`: uniqueness and extremality
  preservation for finite-index subgroup mean extensions.
* `TopologicalAddGroup.denseRange_restrictClosureImageHom`,
  `TopologicalAddGroup.finiteIndex_closureImageAddSubgroup`,
  `TopologicalAddGroup.index_closureImageAddSubgroup_le`,
  `TopologicalAddGroup.index_closureImageAddSubgroup_bohr`,
  `TopologicalAddGroup.integral_indicator_closedAddSubgroup_addHaarProb`,
  `TopologicalAddGroup.setRnDensity_extendSubgroupMean_ae_eq`,
  `TopologicalAddGroup.setRnDensity_extendSubgroupMean_ae_eq_of_index_eq`,
  `TopologicalAddGroup.setRnDensity_extendSubgroupMean_ae_eq_bohr`: finite-index subgroup
  Radon–Nikodym density scaling laws and Bohr specialization.
* `TopologicalAddGroup.meanConv_compAddDenseHom_ofAddUnit_eq`,
  `TopologicalAddGroup.meanConv_ofAddUnit_compAddDenseHom_eq`,
  `TopologicalAddGroup.meanConv_compAddDenseHom_indicator_eq`,
  `TopologicalAddGroup.meanConv_indicator_compAddDenseHom_eq`: mean-to-compact convolution bridge
  in both operand orders.
* `TopologicalAddGroup.setRnDensity_singleton_one_zmodTwo`,
  `TopologicalAddGroup.exists_meanConv_compAddDenseHom_ne_haarRealConv_without_invConj`,
  `TopologicalAddGroup.exists_setRnDensity_extendSubgroupMean_ne_unscaled`: concrete evaluation on
  `ZMod 2` and sharpness counterexamples.

## References

* A. L. T. Paterson, *Amenability*, Mathematical Surveys and Monographs, vol. 29, American
  Mathematical Society, Providence, RI, 1988, doi:10.1090/surv/029.
* W. Rudin, *Fourier Analysis on Groups* (1962), Interscience Tracts in Pure and Applied
  Mathematics 12, Wiley, New York, Chapter 1.
* W. Rudin, *Real and Complex Analysis* (3rd ed., McGraw-Hill, 1987), ISBN 0-07-100276-6.
* John T. Griesmer, Anh N. Le, Thái Hoàng Lê, *Bohr sets in sumsets II: countable abelian
  groups*, arXiv:2207.04150 (2022) (source licensed under CC BY 4.0).

## Tags

amenable group, invariant mean, subgroup extension, Bohr compactification, Radon-Nikodym density,
convolution
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction BigOperators ENNReal Pointwise

/-! ### 1. Mean pullback, finite-index subgroup mean extension, and scaling law -/

namespace TauCeti.UCB
section RestrictAddSubgroup
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]

/-- Restriction of `UCB (Multiplicative G)` to a subgroup `H : AddSubgroup G`. -/
def restrictAddSubgroup (H : AddSubgroup G) :
    UCB (Multiplicative G) →ₐ[ℝ] UCB (Multiplicative H) :=
  compRightAlgHomOfDiscrete fun x : Multiplicative H ↦ Multiplicative.ofAdd (x.toAdd : G)

/-- Definitional expansion of `TauCeti.UCB.restrictAddSubgroup`. -/
theorem restrictAddSubgroup_def (H : AddSubgroup G) :
    restrictAddSubgroup H =
      compRightAlgHomOfDiscrete fun x : Multiplicative H ↦ Multiplicative.ofAdd (x.toAdd : G) :=
  (rfl)

@[simp, grind =] theorem restrictAddSubgroup_apply (H : AddSubgroup G)
    (f : UCB (Multiplicative G)) (x : Multiplicative H) :
    (restrictAddSubgroup H f : Multiplicative H →ᵇ ℝ) x =
      (f : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd (x.toAdd : G)) := by
  simp [restrictAddSubgroup_def]

end RestrictAddSubgroup
end TauCeti.UCB

namespace TopologicalAddGroup
open TauCeti

section PullbackAndSubgroupExtension
variable {G H : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
  [AddCommGroup H] [TopologicalSpace H] [DiscreteTopology H]

/-- **Existence of invariant mean pullbacks** along surjective `φ : G →+ H`. -/
theorem exists_pushforwardAddMean_eq {φ : G →+ H} (hφ : Surjective φ)
    {μ : Mean (Multiplicative H)} (hμ : μ.IsLeftInvariant) :
    ∃ ν : Mean (Multiplicative G), ν.IsLeftInvariant ∧ pushforwardAddMean φ ν = μ := by
  let φM : Multiplicative G →* Multiplicative H := AddMonoidHom.toMultiplicative φ
  have hφM : Surjective φM := fun y ↦ by
    obtain ⟨g, hg⟩ := hφ y.toAdd
    exact ⟨Multiplicative.ofAdd g, by apply Multiplicative.toAdd.injective; simpa [φM] using hg⟩
  let N : Subgroup (Multiplicative G) := φM.ker
  obtain ⟨n, hn⟩ := Amenable.exists_isLeftInvariant (G := N)
  let s : Multiplicative H → Multiplicative G := Function.surjInv hφM
  have hs : ∀ q, φM (s q) = q := Function.surjInv_eq hφM
  refine ⟨Mean.extension N.subtype n s μ, hn.extension hμ (by simp [N]) hs, Mean.ext fun f ↦ ?_⟩
  rw [pushforwardAddMean_apply, Mean.extension_apply, Mean.mapOfDiscrete_apply]
  congr 1; refine UCB.ext fun q ↦ ?_
  rw [UCB.compRightAlgHomOfDiscrete_apply, UCB.fiberAverage_apply]
  have hconst : UCB.compRightAlgHomOfDiscrete (fun k : N ↦ s q * N.subtype k)
      (UCB.compRightAlgHomOfDiscrete
        (fun x : Multiplicative G ↦ Multiplicative.ofAdd (φ x.toAdd)) f) =
      algebraMap ℝ (UCB N) ((f : Multiplicative H →ᵇ ℝ) q) := UCB.ext fun k ↦ by
    have hval : Multiplicative.ofAdd (φ (s q * N.subtype k).toAdd) = q := by
      change φM (s q * k.val) = q; rw [map_mul, hs q, k.property, mul_one]
    simp only [UCB.compRightAlgHomOfDiscrete_apply, hval]; rfl
  rw [hconst, Mean.map_algebraMap]

private def extendZeroAddSubgroup (H : AddSubgroup G) (f : UCB (Multiplicative H)) :
    UCB (Multiplicative G) :=
  UCB.ofBounded (fun x : Multiplicative G ↦ by
    classical exact if hx : x.toAdd ∈ H then
      (f : Multiplicative H →ᵇ ℝ) (Multiplicative.ofAdd ⟨x.toAdd, hx⟩) else 0)
    ‖f‖ fun x ↦ by
      classical split_ifs with hx
      · exact (f : Multiplicative H →ᵇ ℝ).norm_coe_le_norm _
      · simp [norm_nonneg]

private lemma extendZeroAddSubgroup_apply_mem (H : AddSubgroup G) (f : UCB (Multiplicative H))
    {x : Multiplicative G} (hx : x.toAdd ∈ H) :
    (extendZeroAddSubgroup H f : Multiplicative G →ᵇ ℝ) x =
      (f : Multiplicative H →ᵇ ℝ) (Multiplicative.ofAdd ⟨x.toAdd, hx⟩) := by
  classical simp [extendZeroAddSubgroup, hx]

private lemma extendZeroAddSubgroup_apply_notMem (H : AddSubgroup G) (f : UCB (Multiplicative H))
    {x : Multiplicative G} (hx : x.toAdd ∉ H) :
    (extendZeroAddSubgroup H f : Multiplicative G →ᵇ ℝ) x = 0 := by
  classical simp [extendZeroAddSubgroup, hx]

private lemma extendZeroAddSubgroup_add (H : AddSubgroup G) (f₁ f₂ : UCB (Multiplicative H)) :
    extendZeroAddSubgroup H (f₁ + f₂) =
      extendZeroAddSubgroup H f₁ + extendZeroAddSubgroup H f₂ := UCB.ext fun x ↦ by
  by_cases hx : x.toAdd ∈ H <;>
    simp [extendZeroAddSubgroup_apply_mem, extendZeroAddSubgroup_apply_notMem, hx]

private lemma extendZeroAddSubgroup_smul (H : AddSubgroup G) (c : ℝ)
    (f : UCB (Multiplicative H)) :
    extendZeroAddSubgroup H (c • f) = c • extendZeroAddSubgroup H f := UCB.ext fun x ↦ by
  by_cases hx : x.toAdd ∈ H <;>
    simp [extendZeroAddSubgroup_apply_mem, extendZeroAddSubgroup_apply_notMem, hx]

private lemma extendZeroAddSubgroup_one (H : AddSubgroup G) :
    extendZeroAddSubgroup H 1 = setIndicatorUCB (H : Set G) := UCB.ext fun x ↦ by
  classical by_cases hx : x.toAdd ∈ H
  · simp [extendZeroAddSubgroup_apply_mem H _ hx, Set.indicator_of_mem hx]
  · simp [extendZeroAddSubgroup_apply_notMem H _ hx, Set.indicator_of_notMem hx]

private lemma restrictAddSubgroup_extendZeroAddSubgroup (H : AddSubgroup G)
    (f : UCB (Multiplicative H)) :
    UCB.restrictAddSubgroup H (extendZeroAddSubgroup H f) = f := UCB.ext fun x ↦ by
  rw [UCB.restrictAddSubgroup_apply,
    extendZeroAddSubgroup_apply_mem H f (x := Multiplicative.ofAdd (x.toAdd : G)) x.toAdd.property]
  rfl

private lemma extendZeroAddSubgroup_restrictAddSubgroup_of_vanish_compl (H : AddSubgroup G)
    {f : UCB (Multiplicative G)}
    (hf : ∀ x : Multiplicative G, x.toAdd ∉ H → (f : Multiplicative G →ᵇ ℝ) x = 0) :
    extendZeroAddSubgroup H (UCB.restrictAddSubgroup H f) = f := UCB.ext fun x ↦ by
  by_cases hx : x.toAdd ∈ H
  · rw [extendZeroAddSubgroup_apply_mem H _ hx, UCB.restrictAddSubgroup_apply]; rfl
  · rw [extendZeroAddSubgroup_apply_notMem H _ hx, hf x hx]

private def subgroupInclusionMul (H : AddSubgroup G) : Multiplicative H →* Multiplicative G where
  toFun x := Multiplicative.ofAdd (x.toAdd : G)
  map_one' := rfl
  map_mul' _ _ := rfl

private def quotientHomMul (H : AddSubgroup G) : Multiplicative G →* Multiplicative (G ⧸ H) :=
  AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' H)

omit [TopologicalSpace G] [DiscreteTopology G] in
private lemma quotientHomMul_surjective (H : AddSubgroup G) : Surjective (quotientHomMul H) := by
  intro q; obtain ⟨g, hg⟩ := QuotientAddGroup.mk'_surjective H q.toAdd
  refine ⟨Multiplicative.ofAdd g, ?_⟩
  apply Multiplicative.toAdd.injective; simpa [quotientHomMul] using hg

omit [TopologicalSpace G] [DiscreteTopology G] in
private lemma card_quotient_eq_index (H : AddSubgroup G) [Fintype (Multiplicative (G ⧸ H))] :
    (Fintype.card (Multiplicative (G ⧸ H)) : ℝ) = (H.index : ℝ) := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr Multiplicative.toAdd, AddSubgroup.index_eq_card]

/-- Canonical extension of a mean `μ` on a finite-index subgroup `H ≤ G` to `Multiplicative G`. -/
def extendSubgroupMean (H : AddSubgroup G) [H.FiniteIndex] (μ : Mean (Multiplicative H)) :
    Mean (Multiplicative G) :=
  have _ : Finite (Multiplicative (G ⧸ H)) := Finite.of_equiv (G ⧸ H) Multiplicative.ofAdd
  Mean.extension (subgroupInclusionMul H) μ (Function.surjInv (quotientHomMul_surjective H))
    (Mean.uniform (Multiplicative (G ⧸ H)))

/-- `extendSubgroupMean H μ` is left-invariant whenever `μ` is left-invariant. -/
theorem isLeftInvariant_extendSubgroupMean (H : AddSubgroup G) [H.FiniteIndex]
    {μ : Mean (Multiplicative H)} (hμ : μ.IsLeftInvariant) :
    (extendSubgroupMean H μ).IsLeftInvariant := by
  have _ : Finite (Multiplicative (G ⧸ H)) := Finite.of_equiv (G ⧸ H) Multiplicative.ofAdd
  refine hμ.extension Mean.isLeftInvariant_uniform ?_
    (Function.surjInv_eq (quotientHomMul_surjective H))
  intro x hx
  exact ⟨Multiplicative.ofAdd ⟨x.toAdd, (QuotientAddGroup.eq_zero_iff x.toAdd).mp hx⟩, rfl⟩

/-- On any `f` vanishing outside `H`, `extendSubgroupMean H μ f = μ (f|_H) / H.index`. -/
theorem extendSubgroupMean_apply_of_vanish_compl (H : AddSubgroup G) [H.FiniteIndex]
    {μ : Mean (Multiplicative H)} (hμ : μ.IsLeftInvariant) {f : UCB (Multiplicative G)}
    (hf : ∀ x : Multiplicative G, x.toAdd ∉ H → (f : Multiplicative G →ᵇ ℝ) x = 0) :
    extendSubgroupMean H μ f = μ (UCB.restrictAddSubgroup H f) / (H.index : ℝ) := by
  classical
  have _ : Finite (Multiplicative (G ⧸ H)) := Finite.of_equiv (G ⧸ H) Multiplicative.ofAdd
  let _ : Fintype (Multiplicative (G ⧸ H)) := Fintype.ofFinite _
  let s := Function.surjInv (quotientHomMul_surjective H)
  have hs : ∀ q, quotientHomMul H (s q) = q := Function.surjInv_eq (quotientHomMul_surjective H)
  rw [extendSubgroupMean, Mean.extension_apply, Mean.mapOfDiscrete_apply,
    Mean.uniform_apply_eq_sum_div_card, card_quotient_eq_index H]
  congr 1; rw [Finset.sum_eq_single (1 : Multiplicative (G ⧸ H))]
  · -- Step 1: The trivial coset `q = 1` reduces to `μ (f|_H)` by `H`-invariance.
    rw [UCB.compRightAlgHomOfDiscrete_apply, UCB.fiberAverage_apply]
    have hs1 : (s 1).toAdd ∈ H := (QuotientAddGroup.eq_zero_iff (s 1).toAdd).mp (hs 1)
    have hshift : UCB.compRightAlgHomOfDiscrete
        (fun k : Multiplicative H ↦ s 1 * subgroupInclusionMul H k) f =
        UCB.leftTranslation (Multiplicative.ofAdd (-⟨(s 1).toAdd, hs1⟩ : H))
          (UCB.restrictAddSubgroup H f) := UCB.ext fun k ↦ by
      simp only [UCB.compRightAlgHomOfDiscrete_apply, UCB.leftTranslation_apply,
        UCB.restrictAddSubgroup_apply, subgroupInclusionMul, MonoidHom.coe_mk, OneHom.coe_mk]
      congr 1; apply Multiplicative.toAdd.injective; simp
    rw [hshift, hμ.apply_leftTranslation]
  · -- Step 2: Nontrivial cosets `q ≠ 1` lie outside `H`, where `f` vanishes.
    intro q _ hq
    rw [UCB.compRightAlgHomOfDiscrete_apply, UCB.fiberAverage_apply]
    have hzero : UCB.compRightAlgHomOfDiscrete
        (fun k : Multiplicative H ↦ s q * subgroupInclusionMul H k) f = 0 := UCB.ext fun k ↦ by
      rw [UCB.compRightAlgHomOfDiscrete_apply]
      exact hf _ fun hmem ↦ hq <| by
        have hsq : (s q).toAdd ∈ H := by
          have h1 : (s q).toAdd + (k.toAdd : G) ∈ H := hmem
          simpa using H.sub_mem h1 k.toAdd.property
        exact (hs q).symm.trans ((QuotientAddGroup.eq_zero_iff (s q).toAdd).mpr hsq)
    rw [hzero, map_zero]
  · intro hnot; exact (hnot (Finset.mem_univ 1)).elim

/-- **Uniqueness of finite-index subgroup mean extension**. -/
theorem eq_extendSubgroupMean_of_vanish_compl (H : AddSubgroup G) [H.FiniteIndex]
    {μ : Mean (Multiplicative H)} {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    (hval : ∀ f : UCB (Multiplicative G),
      (∀ x : Multiplicative G, x.toAdd ∉ H → (f : Multiplicative G →ᵇ ℝ) x = 0) →
        ν f = μ (UCB.restrictAddSubgroup H f) / (H.index : ℝ)) :
    ν = extendSubgroupMean H μ := by
  classical
  have _ : Finite (Multiplicative (G ⧸ H)) := Finite.of_equiv (G ⧸ H) Multiplicative.ofAdd
  let _ : Fintype (Multiplicative (G ⧸ H)) := Fintype.ofFinite _
  let s := Function.surjInv (quotientHomMul_surjective H)
  have hs : ∀ q, quotientHomMul H (s q) = q := Function.surjInv_eq (quotientHomMul_surjective H)
  refine Mean.ext fun f ↦ ?_
  -- Step 1: Decompose `f` as a finite sum over cosets of `H`.
  let fcos (q : Multiplicative (G ⧸ H)) : UCB (Multiplicative G) :=
    f * setIndicatorUCB {g : G | quotientHomMul H (Multiplicative.ofAdd g) = q}
  have hdecomp : f = ∑ q : Multiplicative (G ⧸ H), fcos q := UCB.ext fun x ↦ by
    have hsum : ((∑ q, fcos q : UCB (Multiplicative G)) : Multiplicative G →ᵇ ℝ) x =
        ∑ q, (fcos q : Multiplicative G →ᵇ ℝ) x := by simp
    rw [hsum, Finset.sum_eq_single (quotientHomMul H x)]
    · simp [fcos, Set.indicator_of_mem]
    · intro q _ hq
      have hn : x.toAdd ∉ {g | quotientHomMul H (Multiplicative.ofAdd g) = q} := by
        simpa using hq.symm
      simp [fcos, Set.indicator_of_notMem hn]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  -- Step 2: Evaluate `ν` on each coset piece `fcos q` by translating it into `H`.
  have hterm : ∀ q : Multiplicative (G ⧸ H),
      ν (fcos q) = μ (UCB.compRightAlgHomOfDiscrete
        (fun k : Multiplicative H ↦ s q * subgroupInclusionMul H k) f) / (H.index : ℝ) := fun q ↦ by
    let gq := UCB.leftTranslation (s q)⁻¹ (fcos q)
    have hgq_vanish : ∀ x : Multiplicative G, x.toAdd ∉ H → (gq : Multiplicative G →ᵇ ℝ) x = 0 := by
      intro x hx
      have hnot : (s q * x).toAdd ∉ {g : G | quotientHomMul H (Multiplicative.ofAdd g) = q} := by
        intro hmem; change quotientHomMul H (s q * x) = q at hmem
        rw [map_mul, hs q, mul_eq_left] at hmem
        exact hx ((QuotientAddGroup.eq_zero_iff x.toAdd).mp hmem)
      rw [show (gq : Multiplicative G →ᵇ ℝ) x = (f : Multiplicative G →ᵇ ℝ) (s q * x) *
          ({g : G | quotientHomMul H (Multiplicative.ofAdd g) = q}.indicator 1 (s q * x).toAdd) by
        dsimp only [gq, fcos]; rw [UCB.leftTranslation_apply, inv_inv]; simp [Subalgebra.coe_mul],
        Set.indicator_of_notMem hnot, mul_zero]
    have hrest : UCB.restrictAddSubgroup H gq =
        UCB.compRightAlgHomOfDiscrete
          (fun k : Multiplicative H ↦ s q * subgroupInclusionMul H k) f :=
      UCB.ext fun k ↦ by
        have hmem : (s q * subgroupInclusionMul H k).toAdd ∈
            {g : G | quotientHomMul H (Multiplicative.ofAdd g) = q} := by
          change quotientHomMul H (s q * subgroupInclusionMul H k) = q
          have hk : quotientHomMul H (subgroupInclusionMul H k) = 1 :=
            (QuotientAddGroup.eq_zero_iff (k.toAdd : G)).mpr k.toAdd.property
          rw [map_mul, hs q, hk, mul_one]
        rw [UCB.restrictAddSubgroup_apply, UCB.compRightAlgHomOfDiscrete_apply,
          show (gq : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd (k.toAdd : G)) =
            (f : Multiplicative G →ᵇ ℝ) (s q * subgroupInclusionMul H k) *
              ({g : G | quotientHomMul H (Multiplicative.ofAdd g) = q}.indicator 1
                (s q * subgroupInclusionMul H k).toAdd) by
            dsimp only [gq, fcos]; rw [UCB.leftTranslation_apply, inv_inv]
            simp [Subalgebra.coe_mul, subgroupInclusionMul],
          Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    rw [← hν.apply_leftTranslation (s q)⁻¹ (fcos q), hval gq hgq_vanish, hrest]
  -- Step 3: Sum the coset evaluations and match `extendSubgroupMean`.
  rw [extendSubgroupMean, Mean.extension_apply, Mean.mapOfDiscrete_apply,
    Mean.uniform_apply_eq_sum_div_card, card_quotient_eq_index H, Finset.sum_div]
  conv_lhs => rw [hdecomp]
  rw [map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by
    simpa only [UCB.compRightAlgHomOfDiscrete_apply, UCB.fiberAverage_apply] using hterm q

/-- **Unique extension of invariant means from finite-index subgroups**. -/
theorem existsUnique_extendSubgroupMean (H : AddSubgroup G) [H.FiniteIndex]
    {μ : Mean (Multiplicative H)} (hμ : μ.IsLeftInvariant) :
    ∃! ν : Mean (Multiplicative G), ν.IsLeftInvariant ∧
      ∀ f : UCB (Multiplicative G),
        (∀ x : Multiplicative G, x.toAdd ∉ H → (f : Multiplicative G →ᵇ ℝ) x = 0) →
          ν f = μ (UCB.restrictAddSubgroup H f) / (H.index : ℝ) :=
  ⟨extendSubgroupMean H μ,
    ⟨isLeftInvariant_extendSubgroupMean H hμ,
      fun _ hf ↦ extendSubgroupMean_apply_of_vanish_compl H hμ hf⟩,
    fun _ ⟨hν, hval⟩ ↦ eq_extendSubgroupMean_of_vanish_compl H hν hval⟩

private lemma apply_setIndicatorUCB_subgroup (H : AddSubgroup G) [H.FiniteIndex]
    {η : Mean (Multiplicative G)} (hη : η.IsLeftInvariant) :
    η (setIndicatorUCB (H : Set G)) = (H.index : ℝ)⁻¹ := by
  classical
  have _ : Finite (Multiplicative (G ⧸ H)) := Finite.of_equiv (G ⧸ H) Multiplicative.ofAdd
  let _ : Fintype (Multiplicative (G ⧸ H)) := Fintype.ofFinite _
  let s := Function.surjInv (quotientHomMul_surjective H)
  have hs : ∀ q, quotientHomMul H (s q) = q := Function.surjInv_eq (quotientHomMul_surjective H)
  have hsum : (1 : UCB (Multiplicative G)) =
      ∑ q : Multiplicative (G ⧸ H), UCB.leftTranslation (s q) (setIndicatorUCB (H : Set G)) :=
    UCB.ext fun x ↦ by
      have hv : ((∑ q, UCB.leftTranslation (s q) (setIndicatorUCB (H : Set G)) :
          UCB (Multiplicative G)) : Multiplicative G →ᵇ ℝ) x =
          ∑ q, (UCB.leftTranslation (s q) (setIndicatorUCB (H : Set G)) :
            Multiplicative G →ᵇ ℝ) x := by simp
      rw [hv, Finset.sum_eq_single (quotientHomMul H x)]
      · have hmem : ((s (quotientHomMul H x))⁻¹ * x).toAdd ∈ H :=
          (QuotientAddGroup.eq_zero_iff _).mp (by
            change quotientHomMul H ((s (quotientHomMul H x))⁻¹ * x) = 1
            rw [map_mul, map_inv, hs, inv_mul_cancel])
        rw [UCB.leftTranslation_apply, setIndicatorUCB_apply, Set.indicator_of_mem hmem]; rfl
      · intro q _ hq
        have hnot : ((s q)⁻¹ * x).toAdd ∉ H := fun hmem ↦ hq <| by
          have h1 : quotientHomMul H ((s q)⁻¹ * x) = 1 :=
            (QuotientAddGroup.eq_zero_iff _).mpr hmem
          rw [map_mul, map_inv, hs, inv_mul_eq_one] at h1; exact h1
        rw [UCB.leftTranslation_apply, setIndicatorUCB_apply, Set.indicator_of_notMem hnot]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have h1 : (1 : ℝ) = (H.index : ℝ) * η (setIndicatorUCB (H : Set G)) := by
    have := congrArg η hsum; rw [η.map_one, map_sum] at this
    simpa [hη.apply_leftTranslation, Finset.sum_const, nsmul_eq_mul,
      card_quotient_eq_index H] using this
  exact eq_inv_of_mul_eq_one_right h1.symm

private def restrictSubgroupMean (H : AddSubgroup G) [H.FiniteIndex]
    {η : Mean (Multiplicative G)} (hη : η.IsLeftInvariant) : Mean (Multiplicative H) :=
  Mean.mk₀
    { toFun f := (H.index : ℝ) * η (extendZeroAddSubgroup H f)
      map_add' f₁ f₂ := by rw [extendZeroAddSubgroup_add, map_add, mul_add]
      map_smul' c f := by
        rw [extendZeroAddSubgroup_smul, map_smul, smul_eq_mul, RingHom.id_apply]; ring }
    (fun f hf ↦ mul_nonneg (Nat.cast_nonneg _) <| map_nonneg η <| UCB.le_def.2 fun x ↦ by
      by_cases hx : x.toAdd ∈ H
      · change 0 ≤ (extendZeroAddSubgroup H f : Multiplicative G →ᵇ ℝ) x
        rw [extendZeroAddSubgroup_apply_mem H f hx]; exact UCB.le_def.1 hf _
      · change 0 ≤ (extendZeroAddSubgroup H f : Multiplicative G →ᵇ ℝ) x
        rw [extendZeroAddSubgroup_apply_notMem H f hx])
    (by
      have hne : (H.index : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (AddSubgroup.index_ne_zero (H := H))
      change (H.index : ℝ) * η (extendZeroAddSubgroup H 1) = 1
      rw [extendZeroAddSubgroup_one, apply_setIndicatorUCB_subgroup H hη, mul_inv_cancel₀ hne])

private lemma restrictSubgroupMean_apply (H : AddSubgroup G) [H.FiniteIndex]
    {η : Mean (Multiplicative G)} (hη : η.IsLeftInvariant) (f : UCB (Multiplicative H)) :
    restrictSubgroupMean H hη f = (H.index : ℝ) * η (extendZeroAddSubgroup H f) :=
  Mean.mk₀_apply _ _ _ f

private lemma isLeftInvariant_restrictSubgroupMean (H : AddSubgroup G) [H.FiniteIndex]
    {η : Mean (Multiplicative G)} (hη : η.IsLeftInvariant) :
    (restrictSubgroupMean H hη).IsLeftInvariant := by
  refine Mean.isLeftInvariant_iff.2 fun h f ↦ ?_
  have htr : extendZeroAddSubgroup H (UCB.leftTranslation h f) =
      UCB.leftTranslation (subgroupInclusionMul H h) (extendZeroAddSubgroup H f) :=
    UCB.ext fun x ↦ by
      have hiff : ((subgroupInclusionMul H h)⁻¹ * x).toAdd ∈ H ↔ x.toAdd ∈ H := by
        have : ((subgroupInclusionMul H h)⁻¹ * x).toAdd = -(h.toAdd : G) + x.toAdd := rfl
        rw [this]
        exact ⟨fun hm ↦ by simpa using H.add_mem h.toAdd.property hm,
          fun hm ↦ H.add_mem (H.neg_mem h.toAdd.property) hm⟩
      by_cases hx : x.toAdd ∈ H
      · rw [extendZeroAddSubgroup_apply_mem H _ hx, UCB.leftTranslation_apply,
          UCB.leftTranslation_apply, extendZeroAddSubgroup_apply_mem H f (hiff.mpr hx)]; rfl
      · rw [extendZeroAddSubgroup_apply_notMem H _ hx, UCB.leftTranslation_apply,
          extendZeroAddSubgroup_apply_notMem H f (mt hiff.mp hx)]
  rw [restrictSubgroupMean_apply, restrictSubgroupMean_apply, htr, hη.apply_leftTranslation]

/-- **Extremality preservation** for `extendSubgroupMean`. -/
theorem isExtremalLeftInvariant_extendSubgroupMean (H : AddSubgroup G) [H.FiniteIndex]
    {μ : Mean (Multiplicative H)} (hμ : μ.IsExtremalLeftInvariant) :
    (extendSubgroupMean H μ).IsExtremalLeftInvariant := by
  refine Mean.isExtremalLeftInvariant_iff.2
    ⟨isLeftInvariant_extendSubgroupMean H hμ.isLeftInvariant, fun ν₁ ν₂ hν₁ hν₂ t ht hcomb ↦ ?_⟩
  have hne : (H.index : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (AddSubgroup.index_ne_zero (H := H))
  -- Step 1: Restrict the convex combination to `H` and apply extremality of `μ`.
  have hcombH : ∀ f : UCB (Multiplicative H),
      μ f = t * restrictSubgroupMean H hν₁ f + (1 - t) * restrictSubgroupMean H hν₂ f := fun f ↦ by
    have h1 := hcomb (extendZeroAddSubgroup H f)
    rw [extendSubgroupMean_apply_of_vanish_compl H hμ.isLeftInvariant
      (fun _ hx ↦ extendZeroAddSubgroup_apply_notMem H f hx),
      restrictAddSubgroup_extendZeroAddSubgroup] at h1
    rw [restrictSubgroupMean_apply, restrictSubgroupMean_apply]
    have h2 := congrArg (fun r ↦ (H.index : ℝ) * r) h1
    rw [mul_div_cancel₀ _ hne] at h2; linarith
  obtain ⟨h1, h2⟩ := hμ.eq_of_convex_comb (isLeftInvariant_restrictSubgroupMean H hν₁)
    (isLeftInvariant_restrictSubgroupMean H hν₂) ht hcombH
  -- Step 2: Reconstruct `ν₁ = ν₂ = extendSubgroupMean H μ` via extension uniqueness.
  have hrec : ∀ {η : Mean (Multiplicative G)} (hη : η.IsLeftInvariant),
      restrictSubgroupMean H hη = μ → η = extendSubgroupMean H μ := fun {η} hη heq ↦ by
    refine eq_extendSubgroupMean_of_vanish_compl H hη fun f hf ↦ ?_
    have h3 := congrArg (fun m : Mean (Multiplicative H) ↦ m (UCB.restrictAddSubgroup H f)) heq
    rw [restrictSubgroupMean_apply,
      extendZeroAddSubgroup_restrictAddSubgroup_of_vanish_compl H hf] at h3
    exact (eq_div_iff_mul_eq hne).mpr (by linarith)
  exact ⟨hrec hν₁ h1, hrec hν₂ h2⟩

end PullbackAndSubgroupExtension

section ClosureImageBasic
variable {G K : Type*} [AddCommGroup G] [TopologicalSpace G]
  [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]

/-- The closure `K_H = \overline{τ(H)}` of `τ(H)` in `K`, as a `ClosedAddSubgroup K`. -/
def closureImageAddSubgroup (τ : G →ₜ+ K) (H : AddSubgroup G) : ClosedAddSubgroup K :=
  ⟨(H.map τ.toAddMonoidHom).topologicalClosure, AddSubgroup.isClosed_topologicalClosure _⟩

/-- Definitional expansion of `TopologicalAddGroup.closureImageAddSubgroup`. -/
theorem closureImageAddSubgroup_def (τ : G →ₜ+ K) (H : AddSubgroup G) :
    closureImageAddSubgroup τ H =
      ⟨(H.map τ.toAddMonoidHom).topologicalClosure, AddSubgroup.isClosed_topologicalClosure _⟩ :=
  (rfl)

@[simp] theorem mem_closureImageAddSubgroup_iff (τ : G →ₜ+ K) (H : AddSubgroup G) (x : K) :
    x ∈ closureImageAddSubgroup τ H ↔ x ∈ closure (τ '' (H : Set G)) := by
  change x ∈ closure ((H.map τ.toAddMonoidHom : AddSubgroup K) : Set K) ↔ _
  simp [AddSubgroup.coe_map]

private lemma surjective_quotientMap_closureImage {τ : G →ₜ+ K} (hτ : DenseRange τ)
    (H : AddSubgroup G) [H.FiniteIndex] :
    Surjective (QuotientAddGroup.map H (closureImageAddSubgroup τ H).toAddSubgroup
      τ.toAddMonoidHom (fun h hh ↦ AddSubgroup.le_topologicalClosure _ ⟨h, hh, rfl⟩)) := by
  let K_H := closureImageAddSubgroup τ H
  let ψ := QuotientAddGroup.map H K_H.toAddSubgroup τ.toAddMonoidHom
    (fun h hh ↦ AddSubgroup.le_topologicalClosure _ ⟨h, hh, rfl⟩)
  have _ : T1Space (K ⧸ K_H.toAddSubgroup) := QuotientAddGroup.t1Space_iff.mpr K_H.isClosed'
  have hclosed : IsClosed (Set.range ψ) := (Set.finite_range ψ).isClosed
  have hdense : DenseRange ψ :=
    ((QuotientAddGroup.mk'_surjective K_H.toAddSubgroup).denseRange.comp
      hτ continuous_quot_mk).mono <| by rintro _ ⟨g, rfl⟩; exact ⟨QuotientAddGroup.mk g, rfl⟩
  rw [← Set.range_eq_univ, ← hclosed.closure_eq]; exact hdense.closure_eq

/-- When `H ≤ G` has finite index and `τ` has dense range, `K_H` has finite index. -/
theorem finiteIndex_closureImageAddSubgroup {τ : G →ₜ+ K} (hτ : DenseRange τ)
    (H : AddSubgroup G) [H.FiniteIndex] :
    (closureImageAddSubgroup τ H).toAddSubgroup.FiniteIndex :=
  have _ : Finite (K ⧸ (closureImageAddSubgroup τ H).toAddSubgroup) :=
    Finite.of_surjective _ (surjective_quotientMap_closureImage hτ H)
  AddSubgroup.finiteIndex_of_finite_quotient

/-- Index bound `[K : \overline{τ(H)}] ≤ [G : H]`. -/
theorem index_closureImageAddSubgroup_le {τ : G →ₜ+ K} (hτ : DenseRange τ)
    (H : AddSubgroup G) [H.FiniteIndex] :
    (closureImageAddSubgroup τ H).toAddSubgroup.index ≤ H.index := by
  rw [AddSubgroup.index_eq_card, AddSubgroup.index_eq_card]
  exact Nat.card_le_card_of_surjective _ (surjective_quotientMap_closureImage hτ H)

end ClosureImageBasic

section RestrictClosureImage
variable {G K : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
  [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]

/-- Restriction of `τ : G →ₜ+ K` to `H →ₜ+ closureImageAddSubgroup τ H`. -/
def restrictClosureImageHom (τ : G →ₜ+ K) (H : AddSubgroup G) :
    H →ₜ+ closureImageAddSubgroup τ H where
  toFun x := ⟨τ x.val, AddSubgroup.le_topologicalClosure _ ⟨x.val, x.property, rfl⟩⟩
  map_zero' := Subtype.ext (map_zero τ)
  map_add' _ _ := Subtype.ext (map_add τ _ _)
  continuous_toFun := continuous_of_discreteTopology

@[simp] theorem restrictClosureImageHom_apply (τ : G →ₜ+ K) (H : AddSubgroup G) (x : H) :
    ((restrictClosureImageHom τ H x : closureImageAddSubgroup τ H) : K) = τ x.val := (rfl)

/-- `restrictClosureImageHom τ H` has dense range in `closureImageAddSubgroup τ H`. -/
theorem denseRange_restrictClosureImageHom (τ : G →ₜ+ K) (H : AddSubgroup G) :
    DenseRange (restrictClosureImageHom τ H) := by
  intro ⟨y, hy⟩; rw [mem_closure_iff]; intro U hU hyU
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨_, hyV, h, hh, rfl⟩ :=
    mem_closure_iff.mp ((mem_closureImageAddSubgroup_iff τ H y).mp hy) V hV hyU
  exact ⟨⟨τ h, AddSubgroup.le_topologicalClosure _ ⟨h, hh, rfl⟩⟩, hyV, ⟨⟨h, hh⟩, rfl⟩⟩

end RestrictClosureImage

section ClosedSubgroupHaar
variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

private lemma addHaarProb_closedAddSubgroup_mul_index (L : ClosedAddSubgroup K)
    [L.toAddSubgroup.FiniteIndex] :
    (L.toAddSubgroup.index : ℝ≥0∞) * TopologicalAddGroup.addHaarProb K (L : Set K) = 1 := by
  classical
  let mK := TopologicalAddGroup.addHaarProb K
  let _ : Fintype (K ⧸ L.toAddSubgroup) := Fintype.ofFinite _
  let s : K ⧸ L.toAddSubgroup → K :=
    Function.surjInv (QuotientAddGroup.mk'_surjective L.toAddSubgroup)
  have hs : ∀ q, QuotientAddGroup.mk (s q) = q :=
    Function.surjInv_eq (QuotientAddGroup.mk'_surjective L.toAddSubgroup)
  let C (q : K ⧸ L.toAddSubgroup) : Set K := (fun x ↦ (-s q) + x) ⁻¹' (L : Set K)
  have hC_disj : Pairwise (Disjoint on C) := fun q₁ q₂ hne ↦ Set.disjoint_left.2 fun x hx₁ hx₂ ↦
    hne <| by
      have h1 : (QuotientAddGroup.mk x : K ⧸ L.toAddSubgroup) = q₁ :=
        (hs q₁).symm ▸ (QuotientAddGroup.eq.mpr hx₁).symm
      have h2 : (QuotientAddGroup.mk x : K ⧸ L.toAddSubgroup) = q₂ :=
        (hs q₂).symm ▸ (QuotientAddGroup.eq.mpr hx₂).symm
      exact h1.symm.trans h2
  have hC_union : ⋃ q, C q = Set.univ := Set.eq_univ_of_forall fun x ↦
    Set.mem_iUnion.mpr ⟨QuotientAddGroup.mk x, QuotientAddGroup.eq.mp (hs _)⟩
  have hcard : (Fintype.card (K ⧸ L.toAddSubgroup) : ℝ≥0∞) = (L.toAddSubgroup.index : ℝ≥0∞) := by
    rw [← Nat.card_eq_fintype_card]; rfl
  have h1 : (1 : ℝ≥0∞) = ∑ q : K ⧸ L.toAddSubgroup, mK (C q) := by
    rw [← measure_univ (μ := mK), ← hC_union,
      measure_iUnion hC_disj fun _ ↦ L.isClosed'.measurableSet.preimage (measurable_const_add _),
      tsum_fintype]
  rw [Finset.sum_congr rfl fun q _ ↦ measure_preimage_add mK (-s q) (L : Set K),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at h1
  exact h1.symm

/-- **Haar probability restriction to a finite-index closed subgroup**. -/
theorem integral_indicator_closedAddSubgroup_addHaarProb (L : ClosedAddSubgroup K)
    [L.toAddSubgroup.FiniteIndex] (g : K → ℝ) :
    ∫ x, (L : Set K).indicator g x ∂(TopologicalAddGroup.addHaarProb K) =
      (L.toAddSubgroup.index : ℝ)⁻¹ * ∫ y : L, g y ∂(TopologicalAddGroup.addHaarProb L) := by
  classical
  let mK := TopologicalAddGroup.addHaarProb K
  let k : ℕ := L.toAddSubgroup.index
  have hk_ne : k ≠ 0 := AddSubgroup.index_ne_zero (H := L.toAddSubgroup)
  have hL_meas : MeasurableSet (L : Set K) := L.isClosed'.measurableSet
  have hemb : MeasurableEmbedding (Subtype.val : L → K) := MeasurableEmbedding.subtypeVal hL_meas
  let μL : Measure L := (k : ℝ≥0∞) • Measure.comap (Subtype.val : L → K) mK
  -- Step 1: Normalize and verify left-invariance so `μL = addHaarProb L`.
  have _ : IsProbabilityMeasure μL := ⟨by
    change (k : ℝ≥0∞) * Measure.comap (Subtype.val : L → K) mK Set.univ = 1
    rw [hemb.comap_apply, Set.image_univ, Subtype.range_coe_subtype]
    exact addHaarProb_closedAddSubgroup_mul_index L⟩
  have _ : μL.IsAddLeftInvariant := ⟨fun a ↦ by
    ext s hs; rw [Measure.map_apply (measurable_const_add a) hs]
    change (k : ℝ≥0∞) * Measure.comap (Subtype.val : L → K) mK ((a + ·) ⁻¹' s) =
      (k : ℝ≥0∞) * Measure.comap (Subtype.val : L → K) mK s
    rw [hemb.comap_apply, hemb.comap_apply]; congr 1
    have himg : Subtype.val '' ((a + ·) ⁻¹' s) = ((a : K) + ·) ⁻¹' (Subtype.val '' s) := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨a + y, hy, rfl⟩
      · rintro ⟨y, hy, hxy⟩
        have hxL : x ∈ L := by
          rw [eq_sub_of_add_eq' hxy.symm]; exact L.toAddSubgroup.sub_mem y.property a.property
        refine ⟨⟨x, hxL⟩, ?_, rfl⟩
        have : a + ⟨x, hxL⟩ = y := Subtype.ext hxy.symm; simpa [this] using hy
    rw [himg, measure_preimage_add]⟩
  have hμL_eq : μL = TopologicalAddGroup.addHaarProb L :=
    TopologicalAddGroup.eq_addHaarProb_of_isAddLeftInvariant L μL
  -- Step 2: Push forward `Measure.comap` to `mK.restrict L` and rewrite the integral.
  have hmap_eq : Measure.map (Subtype.val : L → K) (Measure.comap (Subtype.val : L → K) mK) =
      mK.restrict (L : Set K) := by
    ext s hs
    rw [Measure.map_apply hemb.measurable hs, Measure.restrict_apply hs, hemb.comap_apply,
      Set.image_preimage_eq_inter_range, Subtype.range_coe_subtype]; rfl
  have hint_eq : ∫ y : L, g y ∂(TopologicalAddGroup.addHaarProb L) =
      (k : ℝ) * ∫ x in (L : Set K), g x ∂mK := by
    rw [← hμL_eq, integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul]
    congr 1; rw [← hemb.integral_map, hmap_eq]
  rw [integral_indicator hL_meas, hint_eq, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hk_ne)]

end ClosedSubgroupHaar

section SubgroupDensityScaling
variable {G K : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
  [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K]

/-- On `AddBohrCompactification G`, `[bG : \overline{of G (H)}] = [G : H]`. -/
theorem index_closureImageAddSubgroup_bohr (H : AddSubgroup G) [H.FiniteIndex] :
    (closureImageAddSubgroup (AddBohrCompactification.of G) H).toAddSubgroup.index = H.index := by
  refine le_antisymm
    (index_closureImageAddSubgroup_le (AddBohrCompactification.denseRange_of G) H) ?_
  let _ : TopologicalSpace (G ⧸ H) := ⊥
  have _ : DiscreteTopology (G ⧸ H) := ⟨rfl⟩
  have _ : CompactSpace (G ⧸ H) := Finite.compactSpace
  let q : G →+ G ⧸ H := QuotientAddGroup.mk' H
  let qT : AddBohrCompactification G →ₜ+ G ⧸ H := AddBohrCompactification.liftDiscrete q
  let K_H := closureImageAddSubgroup (AddBohrCompactification.of G) H
  have hle : K_H.toAddSubgroup ≤ qT.toAddMonoidHom.ker := fun x hx ↦
    closure_minimal (by
      rintro _ ⟨h, hh, rfl⟩
      change qT (AddBohrCompactification.of G h) = 0
      rw [show qT (AddBohrCompactification.of G h) = q h from
        AddBohrCompactification.liftDiscrete_of q h]
      exact (QuotientAddGroup.eq_zero_iff h).mpr hh)
      (isClosed_singleton.preimage qT.continuous) ((mem_closureImageAddSubgroup_iff _ H x).mp hx)
  let r : AddBohrCompactification G ⧸ K_H.toAddSubgroup →+ G ⧸ H :=
    QuotientAddGroup.lift K_H.toAddSubgroup qT.toAddMonoidHom hle
  have hr_surj : Surjective r := fun y ↦ by
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective H y
    exact ⟨QuotientAddGroup.mk (AddBohrCompactification.of G g),
      AddBohrCompactification.liftDiscrete_of q g⟩
  have _ : K_H.toAddSubgroup.FiniteIndex :=
    finiteIndex_closureImageAddSubgroup (AddBohrCompactification.denseRange_of G) H
  rw [AddSubgroup.index_eq_card, AddSubgroup.index_eq_card]
  exact Nat.card_le_card_of_surjective r hr_surj

/-- **Finite-index subgroup Radon–Nikodym scaling law**. -/
theorem setRnDensity_extendSubgroupMean_ae_eq {τ : G →ₜ+ K} (hτ : DenseRange τ)
    (H : AddSubgroup G) [H.FiniteIndex] {B : Set G} (hBH : B ⊆ (H : Set G))
    {μ : Mean (Multiplicative H)} (hμ : μ.IsLeftInvariant) :
    setRnDensity τ (extendSubgroupMean H μ) B =ᵐ[TopologicalAddGroup.addHaarProb K]
      fun x ↦ by
        classical exact
          if hx : x ∈ closureImageAddSubgroup τ H then
            (((closureImageAddSubgroup τ H).toAddSubgroup.index : ℝ) / (H.index : ℝ)) *
              setRnDensity (restrictClosureImageHom τ H) μ (Subtype.val ⁻¹' B) ⟨x, hx⟩
          else 0 := by
  classical
  let K_H := closureImageAddSubgroup τ H
  have _ : K_H.toAddSubgroup.FiniteIndex := finiteIndex_closureImageAddSubgroup hτ H
  have hK_ne : (K_H.toAddSubgroup.index : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (AddSubgroup.index_ne_zero (H := K_H.toAddSubgroup))
  let c : ℝ := (K_H.toAddSubgroup.index : ℝ) / (H.index : ℝ)
  have hc_nonneg : 0 ≤ c := by positivity
  have hc_le : c ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (AddSubgroup.index_ne_zero (H := H))))).mpr
      (Nat.cast_le.mpr (index_closureImageAddSubgroup_le hτ H))
  let ρ_H := setRnDensity (restrictClosureImageHom τ H) μ (Subtype.val ⁻¹' B)
  let ρ_rhs : K → ℝ := fun x ↦ if hx : x ∈ K_H then c * ρ_H ⟨x, hx⟩ else 0
  -- Step 1: Verify measurability and `MemLp 2` for the piecewise scaled density `ρ_rhs`.
  have hρ_meas : Measurable ρ_rhs := by
    have hemb : MeasurableEmbedding (Subtype.val : K_H → K) :=
      MeasurableEmbedding.subtypeVal K_H.isClosed'.measurableSet
    have hfun : ρ_rhs = Function.extend (Subtype.val : K_H → K) (fun y ↦ c * ρ_H y) 0 := by
      ext x; by_cases hx : x ∈ K_H
      · simpa [ρ_rhs, hx] using
          (Subtype.val_injective.extend_apply (fun y ↦ c * ρ_H y) 0 ⟨x, hx⟩).symm
      · change (if hx : x ∈ K_H then c * ρ_H ⟨x, hx⟩ else 0) = _
        rw [dite_eq_right_iff.mpr fun h ↦ (hx h).elim,
          Function.extend_apply' _ _ _ (by rintro ⟨y, rfl⟩; exact hx y.property), Pi.zero_apply]
    rw [hfun]
    exact hemb.measurable_extend
      (measurable_const.mul (measurable_setRnDensity _ _ _)) measurable_const
  have hρ_mem : MemLp ρ_rhs 2 (TopologicalAddGroup.addHaarProb K) :=
    MemLp.of_bound hρ_meas.aestronglyMeasurable 1 <| Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ K_H
      · have h01 := setRnDensity_mem_Icc (restrictClosureImageHom τ H) μ
          (Subtype.val ⁻¹' B) ⟨x, hx⟩
        have hv : ρ_rhs x = c * ρ_H ⟨x, hx⟩ := by simp [ρ_rhs, hx]
        rw [hv, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc_nonneg h01.1)]
        nlinarith [h01.1, h01.2]
      · have hv : ρ_rhs x = 0 := by simp [ρ_rhs, hx]
        simp [hv]
  -- Step 2: Check subgroup restriction and reduce to matching integrals against `C(K, ℝ)`.
  rw [show setRnDensity τ (extendSubgroupMean H μ) B =
      rnDensity τ (extendSubgroupMean H μ) (B.indicator 1)
        (fun g ↦ by classical by_cases hg : g ∈ B <;> simp [Set.indicator, hg]) from
      funext (setRnDensity_def _ _ _)]
  refine (rnDensity_ae_unique_of_memLp hτ (isLeftInvariant_extendSubgroupMean H hμ) _ _ hρ_mem
    fun h ↦ ?_).symm
  have hind : (fun x ↦ h x * ρ_rhs x) =
      (K_H : Set K).indicator (fun x ↦ if hx : x ∈ K_H then h x * (c * ρ_H ⟨x, hx⟩) else 0) := by
    ext x; by_cases hx : x ∈ K_H <;> simp [ρ_rhs, hx]
  have hvan : ∀ x : Multiplicative G, x.toAdd ∉ H →
      ((UCB.compAddDenseHom τ h * setIndicatorUCB B : UCB (Multiplicative G)) :
        Multiplicative G →ᵇ ℝ) x = 0 := fun x hx ↦ by
    simp [Set.indicator_of_notMem fun hB ↦ hx (hBH hB)]
  let hK : C(K_H, ℝ) := h.comp ⟨Subtype.val, continuous_subtypeVal⟩
  have hrest : UCB.restrictAddSubgroup H (UCB.compAddDenseHom τ h * setIndicatorUCB B) =
      UCB.compAddDenseHom (restrictClosureImageHom τ H) hK * setIndicatorUCB (Subtype.val ⁻¹' B) :=
    UCB.ext fun _ ↦ by simp [hK, Set.indicator, Set.mem_preimage]
  -- Step 3: Equate integrals on `K` and `K_H` via Haar restriction and `extendSubgroupMean`.
  rw [← setIndicatorUCB_def]
  calc ∫ x, h x * ρ_rhs x ∂(TopologicalAddGroup.addHaarProb K)
      = (K_H.toAddSubgroup.index : ℝ)⁻¹ *
          ∫ y : K_H, (if hy : (y : K) ∈ K_H then h y * (c * ρ_H ⟨y, hy⟩) else 0)
            ∂(TopologicalAddGroup.addHaarProb K_H) := by
        rw [hind, integral_indicator_closedAddSubgroup_addHaarProb K_H]
    _ = (K_H.toAddSubgroup.index : ℝ)⁻¹ *
          (c * ∫ y : K_H, hK y * ρ_H y ∂(TopologicalAddGroup.addHaarProb K_H)) := by
        congr 1; rw [← integral_const_mul]
        refine integral_congr_ae <| Eventually.of_forall fun y ↦ ?_
        have hy : (y : K) ∈ K_H := y.property
        simp only [hy, ↓reduceDIte, hK, ContinuousMap.comp_apply, ContinuousMap.coe_mk]; ring
    _ = (H.index : ℝ)⁻¹ *
          μ (UCB.compAddDenseHom (restrictClosureImageHom τ H) hK *
            setIndicatorUCB (Subtype.val ⁻¹' B)) := by
        rw [integral_mul_setRnDensity (denseRange_restrictClosureImageHom τ H) hμ
          (Subtype.val ⁻¹' B) hK, ← mul_assoc]
        congr 1; dsimp only [c]; field_simp [hK_ne]
    _ = extendSubgroupMean H μ (UCB.compAddDenseHom τ h * setIndicatorUCB B) := by
        rw [extendSubgroupMean_apply_of_vanish_compl H hμ hvan, hrest, div_eq_inv_mul]

/-- **Exact subgroup density equality** when `[K : \overline{τ(H)}] = [G : H]`. -/
theorem setRnDensity_extendSubgroupMean_ae_eq_of_index_eq {τ : G →ₜ+ K} (hτ : DenseRange τ)
    (H : AddSubgroup G) [H.FiniteIndex]
    (hidx : (closureImageAddSubgroup τ H).toAddSubgroup.index = H.index)
    {B : Set G} (hBH : B ⊆ (H : Set G)) {μ : Mean (Multiplicative H)} (hμ : μ.IsLeftInvariant) :
    setRnDensity τ (extendSubgroupMean H μ) B =ᵐ[TopologicalAddGroup.addHaarProb K]
      fun x ↦ by
        classical exact
          if hx : x ∈ closureImageAddSubgroup τ H then
            setRnDensity (restrictClosureImageHom τ H) μ (Subtype.val ⁻¹' B) ⟨x, hx⟩
          else 0 := by
  classical
  have hne : (H.index : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (AddSubgroup.index_ne_zero (H := H))
  filter_upwards [setRnDensity_extendSubgroupMean_ae_eq hτ H hBH hμ] with x hx
  rw [hx, hidx, div_self hne]; split_ifs <;> simp

/-- **Bohr-compactification subgroup density equality**. -/
theorem setRnDensity_extendSubgroupMean_ae_eq_bohr (H : AddSubgroup G) [H.FiniteIndex]
    {B : Set G} (hBH : B ⊆ (H : Set G)) {μ : Mean (Multiplicative H)} (hμ : μ.IsLeftInvariant) :
    setRnDensity (AddBohrCompactification.of G) (extendSubgroupMean H μ) B =ᵐ[
        TopologicalAddGroup.addHaarProb (AddBohrCompactification G)]
      fun x ↦ by
        classical exact
          if hx : x ∈ closureImageAddSubgroup (AddBohrCompactification.of G) H then
            (setRnDensity (restrictClosureImageHom (AddBohrCompactification.of G) H) μ
              (Subtype.val ⁻¹' B) ⟨x, hx⟩)
          else 0 :=
  setRnDensity_extendSubgroupMean_ae_eq_of_index_eq (AddBohrCompactification.denseRange_of G) H
    (index_closureImageAddSubgroup_bohr H) hBH hμ

end SubgroupDensityScaling

/-! ### 2. Mean-to-compact convolution bridge -/

section MeanCompactConvolutionBridge
variable {G K : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
  [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K]

/-- **Mean-to-compact convolution bridge (left-compact operand)**. -/
theorem meanConv_compAddDenseHom_ofAddUnit_eq {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    (h : C(K, ℝ)) (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) (g : G) :
    (UCB.meanConv ν (UCB.compAddDenseHom τ h) (UCB.ofAddUnit f hf) :
        Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd g) =
      TopologicalAddGroup.haarRealConv h (rnDensity τ ν.invConj f hf) (τ g) := by
  let hg : C(K, ℝ) := ⟨fun z ↦ h (τ g - z), h.continuous.comp (continuous_const.sub continuous_id)⟩
  have hucb : UCB.compAddDenseHom τ h *
      UCB.leftTranslation (Multiplicative.ofAdd g) (UCB.invComp (UCB.ofAddUnit f hf)) =
      UCB.leftTranslation (Multiplicative.ofAdd g)
        (UCB.invComp (UCB.compAddDenseHom τ hg * UCB.ofAddUnit f hf)) := UCB.ext fun _ ↦ by
    simp [hg]
  rw [UCB.meanConv_apply, hucb, hν.apply_leftTranslation, ← Mean.invConj_apply,
    ← integral_mul_rnDensity hτ hν.invConj f hf hg, TopologicalAddGroup.haarRealConv_def,
    ← TopologicalAddGroup.integral_addHaarProb_sub_left (τ g)]
  exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by simp [hg]

/-- **Mean-to-compact convolution bridge (right-compact operand)**. -/
theorem meanConv_ofAddUnit_compAddDenseHom_eq {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    (h : C(K, ℝ)) (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) (g : G) :
    (UCB.meanConv ν (UCB.ofAddUnit f hf) (UCB.compAddDenseHom τ h) :
        Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd g) =
      TopologicalAddGroup.haarRealConv h (rnDensity τ ν f hf) (τ g) := by
  let hg : C(K, ℝ) := ⟨fun z ↦ h (τ g - z), h.continuous.comp (continuous_const.sub continuous_id)⟩
  have hucb : UCB.ofAddUnit f hf *
      UCB.leftTranslation (Multiplicative.ofAdd g) (UCB.invComp (UCB.compAddDenseHom τ h)) =
      UCB.compAddDenseHom τ hg * UCB.ofAddUnit f hf := UCB.ext fun x ↦ by
    have heq : -τ x.toAdd + τ g = τ g - τ x.toAdd := by abel
    simp [hg, heq, mul_comm]
  rw [UCB.meanConv_apply, hucb, ← integral_mul_rnDensity hτ hν f hf hg,
    TopologicalAddGroup.haarRealConv_def, ← TopologicalAddGroup.integral_addHaarProb_sub_left (τ g)]
  exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by simp [hg]

/-- **Mean-to-compact convolution bridge for set indicators (left-compact operand)**. -/
theorem meanConv_compAddDenseHom_indicator_eq {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {μ : Mean (Multiplicative G)} (hμ : μ.IsLeftInvariant) (h : C(K, ℝ)) (A : Set G) (g : G) :
    (UCB.meanConv μ (UCB.compAddDenseHom τ h) (setIndicatorUCB A) :
        Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd g) =
      TopologicalAddGroup.haarRealConv h (setRnDensity τ μ.invConj A) (τ g) := by
  rw [setIndicatorUCB_def, show setRnDensity τ μ.invConj A = rnDensity τ μ.invConj (A.indicator 1)
    (fun g ↦ by classical by_cases hg : g ∈ A <;> simp [Set.indicator, hg]) from
    funext (setRnDensity_def _ _ _)]
  exact meanConv_compAddDenseHom_ofAddUnit_eq hτ hμ h _ _ g

/-- **Mean-to-compact convolution bridge for set indicators (right-compact operand)**. -/
theorem meanConv_indicator_compAddDenseHom_eq {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {μ : Mean (Multiplicative G)} (hμ : μ.IsLeftInvariant) (h : C(K, ℝ)) (A : Set G) (g : G) :
    (UCB.meanConv μ (setIndicatorUCB A) (UCB.compAddDenseHom τ h) :
        Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd g) =
      TopologicalAddGroup.haarRealConv h (setRnDensity τ μ A) (τ g) := by
  rw [setIndicatorUCB_def, show setRnDensity τ μ A = rnDensity τ μ (A.indicator 1)
    (fun g ↦ by classical by_cases hg : g ∈ A <;> simp [Set.indicator, hg]) from
    funext (setRnDensity_def _ _ _)]
  exact meanConv_ofAddUnit_compAddDenseHom_eq hτ hμ h _ _ g

end MeanCompactConvolutionBridge

/-! ### 3. Concrete `[Nontrivial]` witnesses and sharpness counterexamples -/

section ConcreteWitnesses

/-- Concrete `[Nontrivial]` positive witness on `ZMod 2`. -/
theorem setRnDensity_singleton_one_zmodTwo :
    setRnDensity (ContinuousAddMonoidHom.id (ZMod 2))
      (Mean.uniform (Multiplicative (ZMod 2))) {(1 : ZMod 2)} =ᵐ[
        TopologicalAddGroup.addHaarProb (ZMod 2)]
      ({(1 : ZMod 2)} : Set (ZMod 2)).indicator 1 ∧
    ∫ x, setRnDensity (ContinuousAddMonoidHom.id (ZMod 2))
      (Mean.uniform (Multiplicative (ZMod 2))) {(1 : ZMod 2)} x
        ∂(TopologicalAddGroup.addHaarProb (ZMod 2)) = 1 / 2 := by
  let idH : ZMod 2 →ₜ+ ZMod 2 := ContinuousAddMonoidHom.id (ZMod 2)
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h1 : setRnDensity idH (Mean.uniform (Multiplicative (ZMod 2))) {(1 : ZMod 2)} =ᵐ[
      TopologicalAddGroup.addHaarProb (ZMod 2)]
      ({(1 : ZMod 2)} : Set (ZMod 2)).indicator 1 := by
    rw [show setRnDensity idH (Mean.uniform (Multiplicative (ZMod 2))) {(1 : ZMod 2)} =
      rnDensity idH (Mean.uniform (Multiplicative (ZMod 2)))
        (({(1 : ZMod 2)} : Set (ZMod 2)).indicator 1)
        (fun g ↦ by classical by_cases hg : g ∈ ({(1 : ZMod 2)} : Set (ZMod 2)) <;>
          simp [Set.indicator, hg]) from funext (setRnDensity_def _ _ _)]
    refine (rnDensity_ae_unique_of_memLp Function.surjective_id.denseRange
      Mean.isLeftInvariant_uniform _ _ (MemLp.of_bound (Measurable.aestronglyMeasurable
        (by measurability)) 1 (Eventually.of_forall fun x ↦ by
          by_cases hx : x = 1 <;> simp [Set.indicator, hx])) fun h ↦ ?_).symm
    have hmul_univ : (Finset.univ : Finset (Multiplicative (ZMod 2))) =
        {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ x.toAdd) with h0 | h1
      · exact Or.inl (Multiplicative.toAdd.injective (by simpa using h0))
      · exact Or.inr (Multiplicative.toAdd.injective (by simpa using Finset.mem_singleton.mp h1))
    rw [integral_fintype Integrable.of_finite, huniv, Finset.sum_pair (by decide),
      Mean.uniform_apply_eq_sum_div_card, hmul_univ, Finset.sum_pair (by decide)]
    have hcard : (Fintype.card (Multiplicative (ZMod 2)) : ℝ) = 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card,
        ZMod.card]; norm_num
    rw [hcard]; simp [measureReal_def, TopologicalAddGroup.addHaarProb_singleton_zmodTwo, idH]; ring
  refine ⟨h1, ?_⟩
  rw [integral_congr_ae h1, integral_fintype Integrable.of_finite, huniv,
    Finset.sum_pair (by decide)]
  simp [measureReal_def, TopologicalAddGroup.addHaarProb_singleton_zmodTwo]

/-- **Sharpness of `Mean.invConj` in the mean-to-compact convolution bridge** on `ℤ → ZMod 2`. -/
theorem exists_meanConv_compAddDenseHom_ne_haarRealConv_without_invConj :
    let τ : ℤ →ₜ+ ZMod 2 := ⟨Int.castAddHom (ZMod 2), continuous_of_discreteTopology⟩
    ∃ (μ : Mean (Multiplicative ℤ)) (f : ℤ → ℝ) (hf : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1),
      μ.IsLeftInvariant ∧
        (UCB.meanConv μ (UCB.compAddDenseHom τ 1) (UCB.ofAddUnit f hf) :
            Multiplicative ℤ →ᵇ ℝ) (Multiplicative.ofAdd 0) ≠
          TopologicalAddGroup.haarRealConv (1 : ZMod 2 → ℝ) (rnDensity τ μ f hf) (τ 0) := by
  intro τ
  -- Step 1: Extract an extremal invariant mean `m` on `ℤ` separating `m` from `m.invConj`.
  obtain ⟨m, f₀, hm_ext, hconv0, hmf2, _⟩ :=
    Mean.exists_isExtremalLeftInvariant_apply_meanConv_ne_mul_self
  have hmf_ne : m f₀ ≠ m.invConj f₀ := by
    have hfac := hm_ext.apply_meanConv_of_commGroup hm_ext.isLeftInvariant f₀ f₀
    rw [hconv0] at hfac
    have hm0 : m f₀ ≠ 0 := fun h0 ↦ by simp [h0] at hmf2
    rw [(mul_eq_zero.mp hfac.symm).resolve_left hm0]; exact hm0
  -- Step 2: Rescale `f₀` into `[0, 1]` and evaluate both sides via the convolution bridge.
  let c : ℝ := ‖f₀‖; let r : ℝ := 2 * c + 1
  have hr_pos : 0 < r := by positivity
  let f : ℤ → ℝ := fun n ↦ r⁻¹ * ((f₀ : Multiplicative ℤ →ᵇ ℝ) (Multiplicative.ofAdd n) + c)
  have hf : ∀ n : ℤ, f n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    have hle := UCB.abs_apply_le_norm f₀ (Multiplicative.ofAdd n)
    have hlo : -c ≤ (f₀ : Multiplicative ℤ →ᵇ ℝ) (Multiplicative.ofAdd n) := neg_le_of_abs_le hle
    have hhi : (f₀ : Multiplicative ℤ →ᵇ ℝ) (Multiplicative.ofAdd n) ≤ c :=
      (le_abs_self _).trans hle
    exact ⟨mul_nonneg (inv_nonneg.2 hr_pos.le) (by linarith),
      (inv_mul_le_iff₀ hr_pos).mpr (by dsimp only [r]; linarith)⟩
  have hucb : UCB.ofAddUnit f hf = r⁻¹ • (f₀ + c • 1) := UCB.ext fun _ ↦ by simp [f, mul_add]
  have hne_u : m.invConj (UCB.ofAddUnit f hf) ≠ m (UCB.ofAddUnit f hf) := fun heq ↦ by
    rw [hucb, map_smul, map_add, map_smul, map_smul, map_add, map_smul,
      m.invConj.map_one, m.map_one] at heq
    have h1 := mul_left_cancel₀ (inv_ne_zero hr_pos.ne') heq; exact hmf_ne (by linarith)
  have hτ : DenseRange τ := (ZMod.intCast_surjective (n := 2)).denseRange
  refine ⟨m, f, hf, hm_ext.isLeftInvariant, ?_⟩
  rw [meanConv_compAddDenseHom_ofAddUnit_eq hτ hm_ext.isLeftInvariant 1 f hf 0]
  have hconv_val : ∀ (ν : Mean (Multiplicative ℤ)), ν.IsLeftInvariant →
      TopologicalAddGroup.haarRealConv (1 : ZMod 2 → ℝ) (rnDensity τ ν f hf) (τ 0) =
        ν (UCB.ofAddUnit f hf) := fun ν hν ↦ by
    rw [TopologicalAddGroup.haarRealConv_def,
      ← TopologicalAddGroup.integral_addHaarProb_sub_left (τ 0)]
    simpa using integral_mul_rnDensity hτ hν f hf 1
  change TopologicalAddGroup.haarRealConv (1 : ZMod 2 → ℝ) (rnDensity τ m.invConj f hf) (τ 0) ≠ _
  rw [hconv_val m.invConj hm_ext.isLeftInvariant.invConj, hconv_val m hm_ext.isLeftInvariant]
  exact hne_u

/-- **Sharpness of the `[K : K_H] / [G : H]` scaling factor in subgroup density extension** on
`ℤ → ZMod 3`, `H = 2ℤ`. -/
theorem exists_setRnDensity_extendSubgroupMean_ne_unscaled :
    let τ : ℤ →ₜ+ ZMod 3 := ⟨Int.castAddHom (ZMod 3), continuous_of_discreteTopology⟩
    let H : AddSubgroup ℤ := AddSubgroup.zmultiples (2 : ℤ)
    have _ : H.FiniteIndex := ⟨by
      have hidx : H.index = 2 := by simp [H]
      exact hidx ▸ two_ne_zero⟩
    ∃ (μ : Mean (Multiplicative H)), μ.IsLeftInvariant ∧
      ¬ (setRnDensity τ (extendSubgroupMean H μ) (H : Set ℤ) =ᵐ[
          TopologicalAddGroup.addHaarProb (ZMod 3)]
        fun x ↦ by
          classical exact if hx : x ∈ closureImageAddSubgroup τ H then
            setRnDensity (restrictClosureImageHom τ H) μ (Subtype.val ⁻¹' (H : Set ℤ)) ⟨x, hx⟩
          else 0) := by
  classical
  intro τ H _
  have hidxH : H.index = 2 := by simp [H]
  have hτ : DenseRange τ := (ZMod.intCast_surjective (n := 3)).denseRange
  -- Step 1: Show `2ℤ` surjects onto `ZMod 3`, so `K_H = ZMod 3` has index `1`.
  have hKH_top : (closureImageAddSubgroup τ H).toAddSubgroup = ⊤ := by
    rw [eq_top_iff]; intro x _
    change x ∈ closureImageAddSubgroup τ H; rw [mem_closureImageAddSubgroup_iff]
    refine subset_closure ⟨2 * (x.val : ℤ) * 2, ⟨(x.val : ℤ) * 2, by ring⟩, ?_⟩
    have h4 : ((4 : ℤ) : ZMod 3) = 1 := by decide
    calc τ (2 * (x.val : ℤ) * 2) = ((4 : ℤ) : ZMod 3) * (x.val : ZMod 3) := by
          change ((2 * (x.val : ℤ) * 2 : ℤ) : ZMod 3) = _; push_cast; ring
      _ = x := by rw [h4, one_mul, ZMod.natCast_zmod_val]
  -- Step 2: Compare total integrals (`1/2` vs `1`) under `setRnDensity_extendSubgroupMean_ae_eq`.
  obtain ⟨μ, hμ⟩ := Amenable.exists_isLeftInvariant (G := Multiplicative H)
  refine ⟨μ, hμ, fun hae ↦ ?_⟩
  have hint_lhs : ∫ x, setRnDensity τ (extendSubgroupMean H μ) (H : Set ℤ) x
      ∂(TopologicalAddGroup.addHaarProb (ZMod 3)) = 1 / 2 := by
    rw [integral_setRnDensity hτ (isLeftInvariant_extendSubgroupMean H hμ),
      apply_setIndicatorUCB_subgroup H (isLeftInvariant_extendSubgroupMean H hμ), hidxH]
    norm_num
  have hidxKH : (closureImageAddSubgroup τ H).toAddSubgroup.index = 1 := by
    rw [hKH_top, AddSubgroup.index_top]
  have hsc2 : setRnDensity τ (extendSubgroupMean H μ) (H : Set ℤ) =ᵐ[
      TopologicalAddGroup.addHaarProb (ZMod 3)]
      fun x ↦ ((1 : ℝ) / 2) * (if hx : x ∈ closureImageAddSubgroup τ H then
        setRnDensity (restrictClosureImageHom τ H) μ (Subtype.val ⁻¹' (H : Set ℤ)) ⟨x, hx⟩
        else 0) := by
    filter_upwards [setRnDensity_extendSubgroupMean_ae_eq hτ H Subset.rfl hμ] with x hx
    rw [hx, hidxKH, hidxH]; split_ifs <;> norm_num
  have h1 := integral_congr_ae hsc2; rw [hint_lhs, integral_const_mul] at h1
  have h2 := integral_congr_ae hae; rw [hint_lhs] at h2
  linarith

end ConcreteWitnesses

end TopologicalAddGroup
