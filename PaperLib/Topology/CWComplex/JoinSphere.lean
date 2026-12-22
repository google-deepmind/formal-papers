module

public import PaperLib.AlgebraicTopology.Sphere.Suspension
public import PaperLib.AlgebraicTopology.Sphere.UnreducedSuspension
public import PaperLib.Topology.CWComplex.Join
public import PaperLib.Topology.CompactOpen.CoreCompact

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions.SumProd

/-!
# Associativity, Suspensions, Join Powers, and Spheres for Topological Joins

This module establishes the associativity homeomorphism
`TopJoin (TopJoin X Y) Z ≃ₜ TopJoin X (TopJoin Y Z)` for core-compact (in particular, compact
Hausdorff) endpoint spaces `X` and `Z`, identifies `TopJoin X (ULift Bool)` with the unreduced
suspension `TauCeti.UnreducedSuspension X`, proves the sphere-join formula `S^{m-1} * S^{n-1} ≃ₜ
S^{m+n-1}` (with `S^{-1} = ∅`) for Euclidean unit spheres, and develops iterated join powers
`TopJoin.joinPow` (`X^{*0} = ∅`, `X^{*1} = X`) and iterated unreduced suspensions
`TopJoin.iterSuspension` (`Σ^r X ≃ₜ X * S^{r-1}`).

## Main declarations

- `TopJoin.assocForward`, `TopJoin.assocHomeomorph`: associativity homeomorphism
  `TopJoin (TopJoin X Y) Z ≃ₜ TopJoin X (TopJoin Y Z)` under `[CoreCompactSpace X]` and
  `[CoreCompactSpace Z]`, with `@[simp, grind =]` endpoint and segment evaluations.
- `TopJoin.homeomorphUnreducedSuspension`, `TopJoin.homeomorphUnreducedSuspensionBool`:
  canonical homeomorphisms identifying `TopJoin X (ULift Bool)` and `TopJoin X Bool` with
  `TauCeti.UnreducedSuspension X`.
- `Metric.isEmpty_sphere_fin_zero`, `Metric.sphereZeroHomeomorphBool`,
  `Metric.sphereJoinHomeomorph`: emptiness of `S(ℝ⁰)`, identification `S(ℝ¹) ≃ₜ Bool`, and the
  join homeomorphism `S(ℝᵐ) * S(ℝⁿ) ≃ₜ S(ℝᵐ⁺ⁿ)` for all `m, n : ℕ`.
- `TopJoin.joinPow`, `TopJoin.joinPowSuccHomeomorph`, `TopJoin.joinPowAddHomeomorph`,
  `TopJoin.joinPowHomeomorphCongr`, `TopJoin.joinPowHomotopyCongr`,
  `TopJoin.joinPowSphereHomeomorph`: iterated join powers (`joinPow X 0 = PEmpty`,
  `joinPow X 1 = X`), additivity, homotopy congruence, and sphere power identification.
- `TopJoin.iterSuspension`, `TopJoin.iterSuspensionAddHomeomorph`,
  `TopJoin.iterSuspensionHomeomorphCongr`, `TopJoin.iterSuspensionHomotopyCongr`,
  `TopJoin.iterSuspensionHomeomorphJoinSphereULift`, `TopJoin.iterSuspensionHomeomorphJoinSphere`,
  `TopJoin.iterSuspensionSphereHomeomorph`, `TopJoin.iterSuspensionJoinLeftHomeomorph`,
  `TopJoin.iterSuspensionJoinRightHomeomorph`: iterated unreduced suspensions, sphere
  identification `Σ^r X ≃ₜ X * S^{r-1}`, join commutation, and a `[Nontrivial]` witness
  `S¹ * S¹ ≃ₜ S³ ≃ₜ Σ² S¹`.

## References

* Kengo Okura, *On the Homotopy Type of the Polyhedral Join over the Independence Complex of a
  Forest*, arXiv:2303.11984 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Metric Set Topology unitInterval
open PaperLib (CoreCompactSpace)
open scoped ContinuousMap

universe u v

namespace TopJoin

/-! ### 1. Associativity of `TopJoin` -/

section Associativity

private def assocWeight (s t : I) : I :=
  ⟨(1 - (s : ℝ)) * (t : ℝ) + (s : ℝ),
    add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) t.property.1) s.property.1,
    by
      have h : (1 - (s : ℝ)) * (1 - (t : ℝ)) ≥ 0 :=
        mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr t.property.2)
      linarith⟩

private lemma assocWeight_zero_left (t : I) : assocWeight 0 t = t := by
  ext; simp [assocWeight]

private lemma assocWeight_one_left (t : I) : assocWeight 1 t = 1 := by
  ext; simp [assocWeight]

private lemma assocWeight_zero_right (s : I) : assocWeight s 0 = s := by
  ext; simp [assocWeight]

private lemma assocWeight_one_right (s : I) : assocWeight s 1 = 1 := by
  ext; simp [assocWeight]

private lemma assocWeight_eq_zero_iff {s t : I} : assocWeight s t = 0 ↔ s = 0 ∧ t = 0 := by
  constructor
  · intro h
    have hval : (1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) = 0 := congrArg Subtype.val h
    have hmul : (1 - (s : ℝ)) * (t : ℝ) ≥ 0 := mul_nonneg (sub_nonneg.mpr s.property.2) t.property.1
    have hs0 : (s : ℝ) = 0 := by linarith [s.property.1]
    have hs : s = 0 := Subtype.ext hs0
    subst hs
    rw [assocWeight_zero_left] at h
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, rfl⟩; exact assocWeight_zero_left 0

private lemma continuous_assocWeight : Continuous (fun p : I × I ↦ assocWeight p.1 p.2) :=
  Continuous.subtype_mk
    (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
      (continuous_subtypeVal.comp continuous_snd)).add
        (continuous_subtypeVal.comp continuous_fst)) _

private def assocRatio (s t : I) : I :=
  if h : (assocWeight s t : ℝ) = 0 then 0 else
    ⟨(s : ℝ) / (assocWeight s t : ℝ),
      div_nonneg s.property.1 (assocWeight s t).property.1,
      (div_le_one (lt_of_le_of_ne (assocWeight s t).property.1 (Ne.symm h))).mpr (by
        have hmul : (1 - (s : ℝ)) * (t : ℝ) ≥ 0 :=
            mul_nonneg (sub_nonneg.mpr s.property.2) t.property.1
        change (s : ℝ) ≤ (1 - (s : ℝ)) * (t : ℝ) + (s : ℝ)
        linarith)⟩

private lemma assocRatio_zero_left (t : I) : assocRatio 0 t = 0 := by
  ext
  by_cases h : (assocWeight 0 t : ℝ) = 0
  · simp [assocRatio, h]
  · simp [assocRatio, h]

private lemma assocRatio_zero_right {s : I} (hs : s ≠ 0) : assocRatio s 0 = 1 := by
  have hs' : (s : ℝ) ≠ 0 := fun h ↦ hs (Subtype.ext h)
  have hw : (assocWeight s 0 : ℝ) = (s : ℝ) := by simp [assocWeight]
  ext; simp [assocRatio, hw, hs']

private lemma assocRatio_coe_of_ne_zero {s t : I} (h : (assocWeight s t : ℝ) ≠ 0) :
    (assocRatio s t : ℝ) = (s : ℝ) / (assocWeight s t : ℝ) := by
  unfold assocRatio
  split_ifs with h0
  · exact False.elim (h h0)
  · rfl

private lemma assocRatio_one_left (t : I) : assocRatio 1 t = 1 := by
  have hw : (assocWeight 1 t : ℝ) = 1 := by simp [assocWeight]
  ext; rw [assocRatio_coe_of_ne_zero (by rw [hw]; exact one_ne_zero), hw]; simp

private lemma assocRatio_one_right (s : I) : assocRatio s 1 = s := by
  have hw : (assocWeight s 1 : ℝ) = 1 := by simp [assocWeight]
  ext; simp [assocRatio, hw]

private lemma continuousAt_assocRatio {s t : I} (hst : assocWeight s t ≠ 0) :
    ContinuousAt (fun p : I × I ↦ assocRatio p.1 p.2) (s, t) := by
  have hne : (assocWeight s t : ℝ) ≠ 0 := fun h ↦ hst (Subtype.ext h)
  have hev : ∀ᶠ p : I × I in nhds (s, t), (assocWeight p.1 p.2 : ℝ) ≠ 0 :=
    (continuous_subtypeVal.comp continuous_assocWeight).continuousAt.eventually_ne hne
  have hcont : ContinuousAt
      (fun p : I × I ↦ (p.1 : ℝ) / (assocWeight p.1 p.2 : ℝ)) (s, t) :=
    (continuous_subtypeVal.comp continuous_fst).continuousAt.div
      (continuous_subtypeVal.comp continuous_assocWeight).continuousAt hne
  rw [IsInducing.subtypeVal.continuousAt_iff]
  refine hcont.congr_of_eventuallyEq (hev.mono fun p hp ↦ ?_)
  exact assocRatio_coe_of_ne_zero hp

private def assocRawSegFun {X Y Z : Type u}
    (p : I × (I × X × Y) × Z) : TopJoin X (TopJoin Y Z) :=
  seg (assocWeight p.1 p.2.1.1) p.2.1.2.1
    (seg (assocRatio p.1 p.2.1.1) p.2.1.2.2 p.2.2)

private lemma continuous_assocRawSegFun {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] : Continuous (@assocRawSegFun X Y Z) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s, ⟨t, x, y⟩, z⟩
  by_cases hw : assocWeight s t = 0
  · obtain ⟨rfl, rfl⟩ := assocWeight_eq_zero_iff.mp hw
    have hval : assocRawSegFun (0, (0, x, y), z) = (inl x : TopJoin X (TopJoin Y Z)) := by
      simp [assocRawSegFun, assocWeight_zero_left]
    rw [ContinuousAt, hval, Filter.tendsto_def]
    intro W hW
    obtain ⟨U, hUW, hUo, hxU⟩ := mem_nhds_iff.mp hW
    let G : I × I × X × Y × Z → TopJoin X (TopJoin Y Z) := fun q ↦
      seg q.2.1 q.2.2.1 (seg q.1 q.2.2.2.1 q.2.2.2.2)
    have hG : Continuous G :=
      continuous_seg.comp ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
          (continuous_seg.comp (continuous_fst.prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
    have hsub : (univ : Set I) ×ˢ ({(0, x, y, z)} : Set (I × X × Y × Z)) ⊆ G ⁻¹' U := by
      rintro ⟨u, w, x', y', z'⟩ ⟨-, hq⟩
      rw [mem_singleton_iff] at hq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hq
      change seg 0 x (seg u y z) ∈ U
      rwa [seg_zero]
    obtain ⟨U', V, _, hVo, hU'sub, h0V, hUV⟩ := generalized_tube_lemma isCompact_univ
      isCompact_singleton (hUo.preimage hG) hsub
    have h0V' : (0, x, y, z) ∈ V := h0V rfl
    let φ : I × (I × X × Y) × Z → I × X × Y × Z := fun q ↦
      (assocWeight q.1 q.2.1.1, q.2.1.2.1, q.2.1.2.2, q.2.2)
    have hφ : Continuous φ :=
      (continuous_assocWeight.comp (continuous_fst.prodMk
        (continuous_fst.comp (continuous_fst.comp continuous_snd)))).prodMk
        ((continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))).prodMk
          ((continuous_snd.comp (continuous_snd.comp
            (continuous_fst.comp continuous_snd))).prodMk
              (continuous_snd.comp continuous_snd)))
    have hpre : φ ⁻¹' V ∈ nhds ((0 : I), (0, x, y), z) := by
      refine (hVo.preimage hφ).mem_nhds ?_
      simpa [φ, assocWeight_zero_left] using h0V'
    refine Filter.mem_of_superset hpre fun q hq ↦ hUW ?_
    change G (assocRatio q.1 q.2.1.1, φ q) ∈ U
    exact hUV (Set.mk_mem_prod (hU'sub (mem_univ _)) hq)
  · let f₁ : I × (I × X × Y) × Z → I := fun p ↦ assocWeight p.1 p.2.1.1
    let f₂ : I × (I × X × Y) × Z → X := fun p ↦ p.2.1.2.1
    let f₃ : I × (I × X × Y) × Z → TopJoin Y Z := fun p ↦
      seg (assocRatio p.1 p.2.1.1) p.2.1.2.2 p.2.2
    have hf₁ : ContinuousAt f₁ (s, (t, x, y), z) :=
      continuous_assocWeight.continuousAt.comp_of_eq
        (continuous_fst.continuousAt.prodMk
          (continuous_fst.continuousAt.comp (continuous_fst.continuousAt.comp
            continuous_snd.continuousAt)))
        rfl
    have hf₂ : ContinuousAt f₂ (s, (t, x, y), z) :=
      continuous_fst.continuousAt.comp (continuous_snd.continuousAt.comp
        (continuous_fst.continuousAt.comp continuous_snd.continuousAt))
    have hf₃r : ContinuousAt (fun p : I × (I × X × Y) × Z ↦ assocRatio p.1 p.2.1.1)
        (s, (t, x, y), z) :=
      (continuousAt_assocRatio hw).comp_of_eq
        (continuous_fst.continuousAt.prodMk
          (continuous_fst.continuousAt.comp (continuous_fst.continuousAt.comp
            continuous_snd.continuousAt)))
        rfl
    have hf₃y : ContinuousAt (fun p : I × (I × X × Y) × Z ↦ p.2.1.2.2) (s, (t, x, y), z) :=
      continuous_snd.continuousAt.comp (continuous_snd.continuousAt.comp
        (continuous_fst.continuousAt.comp continuous_snd.continuousAt))
    have hf₃z : ContinuousAt (fun p : I × (I × X × Y) × Z ↦ p.2.2) (s, (t, x, y), z) :=
      continuous_snd.continuousAt.comp continuous_snd.continuousAt
    have hf₃ : ContinuousAt f₃ (s, (t, x, y), z) :=
      (continuous_seg.continuousAt).comp_of_eq (hf₃r.prodMk (hf₃y.prodMk hf₃z)) rfl
    change ContinuousAt (fun p ↦ seg (f₁ p) (f₂ p) (f₃ p)) (s, (t, x, y), z)
    exact (continuous_seg.continuousAt).comp_of_eq (hf₁.prodMk (hf₂.prodMk hf₃)) rfl

private def assocRawSeg {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] : C(I × (I × X × Y) × Z, TopJoin X (TopJoin Y Z)) :=
  ⟨assocRawSegFun, continuous_assocRawSegFun⟩

private def assocStepRaw {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] : C(I × Raw X Y × Z, TopJoin X (TopJoin Y Z)) :=
  ⟨fun p ↦ match p.2.1 with
      | .inl x => seg p.1 x (inr p.2.2)
      | .inr (.inl y) => inr (seg p.1 y p.2.2)
      | .inr (.inr r) => assocRawSeg (p.1, r, p.2.2),
    by
      let e₁ : I × Raw X Y × Z ≃ₜ (I × Raw X Y) × Z :=
        (Homeomorph.prodAssoc I (Raw X Y) Z).symm
      let e₂ : (I × Raw X Y) × Z ≃ₜ ((I × X) × Z) ⊕ ((I × (Y ⊕ (I × X × Y))) × Z) :=
        ((Homeomorph.prodSumDistrib (X := I) (Y := X) (Z := Y ⊕ (I × X × Y))).prodCongr
          (Homeomorph.refl Z)).trans Homeomorph.sumProdDistrib
      let e₃ : (I × (Y ⊕ (I × X × Y))) × Z ≃ₜ ((I × Y) × Z) ⊕ ((I × (I × X × Y)) × Z) :=
        ((Homeomorph.prodSumDistrib (X := I) (Y := Y) (Z := I × X × Y)).prodCongr
          (Homeomorph.refl Z)).trans Homeomorph.sumProdDistrib
      let e : I × Raw X Y × Z ≃ₜ ((I × X) × Z) ⊕ (((I × Y) × Z) ⊕ ((I × (I × X × Y)) × Z)) :=
        (e₁.trans e₂).trans ((Homeomorph.refl ((I × X) × Z)).sumCongr e₃)
      have heq : (fun p : I × Raw X Y × Z ↦ match p.2.1 with
            | .inl x => (seg p.1 x (inr p.2.2) : TopJoin X (TopJoin Y Z))
            | .inr (.inl y) => inr (seg p.1 y p.2.2)
            | .inr (.inr r) => assocRawSeg (p.1, r, p.2.2)) =
          (Sum.elim (fun q : (I × X) × Z ↦ seg q.1.1 q.1.2 (inr q.2))
            (Sum.elim (fun q : (I × Y) × Z ↦ inr (seg q.1.1 q.1.2 q.2))
              (fun q : (I × (I × X × Y)) × Z ↦ assocRawSeg (q.1.1, q.1.2, q.2)))) ∘ e := by
        ext ⟨s, r, z⟩
        rcases r with x | y | r <;> rfl
      rw [heq]
      refine Continuous.comp (Continuous.sumElim ?_ (Continuous.sumElim ?_ ?_)) e.continuous
      · exact continuous_seg.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk (continuous_inr.comp continuous_snd)))
      · exact continuous_inr.comp (continuous_seg.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
      · exact assocRawSeg.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩

private lemma assocStepRaw_rel {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (s : I) {a b : Raw X Y} (hab : rel a b) (z : Z) :
    assocStepRaw (s, a, z) = assocStepRaw (s, b, z) := by
  rcases a with x₁ | y₁ | ⟨t₁, x₁, y₁⟩ <;> rcases b with x₂ | y₂ | ⟨t₂, x₂, y₂⟩
  · obtain rfl : x₁ = x₂ := hab; rfl
  · exact False.elim hab
  · rcases hab with ⟨rfl, rfl⟩
    change seg s x₁ (inr z) = assocRawSegFun (s, (0, x₁, y₂), z)
    dsimp only [assocRawSegFun]
    rw [assocWeight_zero_right]
    by_cases hs : s = 0
    · subst hs; simp
    · rw [assocRatio_zero_right hs, seg_one]
  · exact False.elim hab
  · obtain rfl : y₁ = y₂ := hab; rfl
  · rcases hab with ⟨rfl, rfl⟩
    change inr (seg s y₁ z) = assocRawSegFun (s, (1, x₂, y₁), z)
    dsimp only [assocRawSegFun]
    rw [assocWeight_one_right, assocRatio_one_right, seg_one]
  · rcases hab with ⟨rfl, rfl⟩
    change assocRawSegFun (s, (0, x₁, y₁), z) = seg s x₁ (inr z)
    dsimp only [assocRawSegFun]
    rw [assocWeight_zero_right]
    by_cases hs : s = 0
    · subst hs; simp
    · rw [assocRatio_zero_right hs, seg_one]
  · rcases hab with ⟨rfl, rfl⟩
    change assocRawSegFun (s, (1, x₁, y₁), z) = inr (seg s y₁ z)
    dsimp only [assocRawSegFun]
    rw [assocWeight_one_right, assocRatio_one_right, seg_one]
  · rcases hab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · change assocRawSegFun (s, (0, x₁, y₁), z) = assocRawSegFun (s, (0, x₁, y₂), z)
      dsimp only [assocRawSegFun]
      rw [assocWeight_zero_right]
      by_cases hs : s = 0
      · subst hs; simp
      · rw [assocRatio_zero_right hs, seg_one, seg_one]
    · change assocRawSegFun (s, (1, x₁, y₁), z) = assocRawSegFun (s, (1, x₂, y₁), z)
      dsimp only [assocRawSegFun]
      rw [assocWeight_one_right, assocRatio_one_right, seg_one, seg_one]
    · rfl

private def assocQuotMap (X Y Z : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] : C((Raw X Y × Z) × I, (TopJoin X Y × Z) × I) :=
  (ContinuousMap.mk (Quotient.mk (setoid X Y)) continuous_quotient_mk').prodMap
    (.id Z) |>.prodMap (.id I)

private lemma isQuotientMap_assocQuotMap (X Y Z : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace Z] :
    IsQuotientMap (assocQuotMap X Y Z) := by
  have hq : IsQuotientMap (Quotient.mk (setoid X Y) : Raw X Y → TopJoin X Y) :=
    isQuotientMap_quot_mk
  have hqZ : IsQuotientMap (Prod.map (Quotient.mk (setoid X Y) : Raw X Y → TopJoin X Y)
      (id : Z → Z)) :=
    PaperLib.Topology.IsQuotientMap.prodMap_id_of_coreCompactSpace hq
  exact PaperLib.Topology.IsQuotientMap.prodMap_id_of_coreCompactSpace hqZ

private def assocSwapRaw (X Y Z : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] : C((Raw X Y × Z) × I, I × Raw X Y × Z) :=
  (Homeomorph.prodComm (Raw X Y × Z) I).toContinuousMap

private lemma assocStepRaw_factors (X Y Z : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] :
    Function.FactorsThrough (assocStepRaw.comp (assocSwapRaw X Y Z)) (assocQuotMap X Y Z) := by
  rintro ⟨⟨a, z₁⟩, s₁⟩ ⟨⟨b, z₂⟩, s₂⟩ hpq
  have heq := Prod.ext_iff.1 hpq
  obtain rfl : s₁ = s₂ := heq.2
  have heq₁ := Prod.ext_iff.1 heq.1
  obtain rfl : z₁ = z₂ := heq₁.2
  exact assocStepRaw_rel s₁ (Quotient.exact heq₁.1) z₁

private def assocLiftAux {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace Z] :
    C((TopJoin X Y × Z) × I, TopJoin X (TopJoin Y Z)) :=
  (isQuotientMap_assocQuotMap X Y Z).lift (assocStepRaw.comp (assocSwapRaw X Y Z))
    (assocStepRaw_factors X Y Z)

private lemma assocLiftAux_apply {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace Z] (a : Raw X Y) (z : Z) (s : I) :
    assocLiftAux (assocQuotMap X Y Z ((a, z), s)) = assocStepRaw (s, a, z) := by
  unfold assocLiftAux
  exact ContinuousMap.congr_fun
    ((isQuotientMap_assocQuotMap X Y Z).lift_comp
      (assocStepRaw.comp (assocSwapRaw X Y Z)) (assocStepRaw_factors X Y Z))
    ((a, z), s)

private def assocStep {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace Z] :
    C(I × TopJoin X Y × Z, TopJoin X (TopJoin Y Z)) :=
  let swap : (TopJoin X Y × Z) × I ≃ₜ I × TopJoin X Y × Z := Homeomorph.prodComm _ _
  assocLiftAux.comp swap.symm.toContinuousMap

private lemma assocStep_apply_inl {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace Z] (s : I) (x : X) (z : Z) :
    assocStep (s, (inl x : TopJoin X Y), z) = seg s x (inr z) :=
  assocLiftAux_apply (.inl x) z s

private lemma assocStep_apply_inr {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace Z] (s : I) (y : Y) (z : Z) :
    assocStep (s, (inr y : TopJoin X Y), z) = inr (seg s y z) :=
  assocLiftAux_apply (.inr (.inl y)) z s

private lemma assocStep_apply_seg {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace Z] (s t : I) (x : X) (y : Y) (z : Z) :
    assocStep (s, (seg t x y : TopJoin X Y), z) =
      seg (assocWeight s t) x (seg (assocRatio s t) y z) :=
  assocLiftAux_apply (.inr (.inr (t, x, y))) z s

/-- Canonical continuous associativity map `(X * Y) * Z → X * (Y * Z)` defined whenever `Z` is
core-compact (in particular, locally compact or compact Hausdorff). -/
def assocForward {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace Z] :
    C(TopJoin (TopJoin X Y) Z, TopJoin X (TopJoin Y Z)) :=
  desc (map (ContinuousMap.id X) ⟨inl, continuous_inl⟩)
    ⟨inr ∘ inr, continuous_inr.comp continuous_inr⟩
    assocStep
    (fun u z ↦ by
      induction u using ind with
      | hinl x => simp [assocStep_apply_inl]
      | hinr y => simp [assocStep_apply_inr]
      | hseg t x y =>
        rw [assocStep_apply_seg, assocWeight_zero_left, assocRatio_zero_left, seg_zero, map_seg]
        rfl)
    (fun u z ↦ by
      induction u using ind with
      | hinl x => simp [assocStep_apply_inl]
      | hinr y => simp [assocStep_apply_inr]
      | hseg t x y =>
        rw [assocStep_apply_seg, assocWeight_one_left, assocRatio_one_left, seg_one, seg_one]
        rfl)

theorem assocForward_inl {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace Z] (u : TopJoin X Y) :
    assocForward (inl u : TopJoin (TopJoin X Y) Z) =
      map (ContinuousMap.id X) ⟨inl, continuous_inl⟩ u := by
  dsimp only [assocForward]
  rw [desc_inl]

@[simp, grind =]
theorem assocForward_inl_inl {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace Z] (x : X) :
    assocForward (inl (inl x) : TopJoin (TopJoin X Y) Z) = inl x := by
  rw [assocForward_inl, map_inl]; rfl

@[simp, grind =]
theorem assocForward_inl_inr {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace Z] (y : Y) :
    assocForward (inl (inr y) : TopJoin (TopJoin X Y) Z) = inr (inl y) := by
  rw [assocForward_inl, map_inr]; rfl

@[simp, grind =]
theorem assocForward_inl_seg {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace Z] (t : I) (x : X) (y : Y) :
    assocForward (inl (seg t x y) : TopJoin (TopJoin X Y) Z) = seg t x (inl y) := by
  rw [assocForward_inl, map_seg]; rfl

@[simp, grind =]
theorem assocForward_inr {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace Z] (z : Z) :
    assocForward (inr z : TopJoin (TopJoin X Y) Z) = inr (inr z) := by
  dsimp only [assocForward]
  rw [desc_inr]; rfl

@[simp, grind =]
theorem assocForward_seg_inl {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace Z] (s : I) (x : X) (z : Z) :
    assocForward (seg s (inl x) z : TopJoin (TopJoin X Y) Z) = seg s x (inr z) := by
  dsimp only [assocForward]
  rw [desc_seg, assocStep_apply_inl]

@[simp, grind =]
theorem assocForward_seg_inr {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace Z] (s : I) (y : Y) (z : Z) :
    assocForward (seg s (inr y) z : TopJoin (TopJoin X Y) Z) = inr (seg s y z) := by
  dsimp only [assocForward]
  rw [desc_seg, assocStep_apply_inr]

private lemma assocForward_seg_seg {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace Z] (s t : I) (x : X) (y : Y) (z : Z) :
    assocForward (seg s (seg t x y) z : TopJoin (TopJoin X Y) Z) =
      seg (assocWeight s t) x (seg (assocRatio s t) y z) := by
  dsimp only [assocForward]
  rw [desc_seg, assocStep_apply_seg]

private def revInner {A B C : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] : TopJoin A (TopJoin B C) ≃ₜ TopJoin (TopJoin C B) A :=
  commHomeomorph.trans (congrHomeomorph commHomeomorph (.refl A))

private lemma revInner_inl {A B C : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (a : A) :
    revInner (inl a : TopJoin A (TopJoin B C)) = inr a := by
  simp [revInner]

private lemma revInner_inr_inl {A B C : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (b : B) :
    revInner (inr (inl b) : TopJoin A (TopJoin B C)) = inl (inr b) := by
  simp [revInner]

private lemma revInner_inr_inr {A B C : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (c : C) :
    revInner (inr (inr c) : TopJoin A (TopJoin B C)) = inl (inl c) := by
  simp [revInner]

private lemma revInner_inr_seg {A B C : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (t : I) (b : B) (c : C) :
    revInner (inr (seg t b c) : TopJoin A (TopJoin B C)) = inl (seg (σ t) c b) := by
  simp [revInner]

private lemma revInner_seg_inl {A B C : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (s : I) (a : A) (b : B) :
    revInner (seg s a (inl b) : TopJoin A (TopJoin B C)) = seg (σ s) (inr b) a := by
  simp [revInner]

private lemma revInner_seg_inr {A B C : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (s : I) (a : A) (c : C) :
    revInner (seg s a (inr c) : TopJoin A (TopJoin B C)) = seg (σ s) (inl c) a := by
  simp [revInner]

private lemma revInner_seg_seg {A B C : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (s t : I) (a : A) (b : B) (c : C) :
    revInner (seg s a (seg t b c) : TopJoin A (TopJoin B C)) =
      seg (σ s) (seg (σ t) c b) a := by
  simp [revInner]

private def assocBackward {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace X] :
    C(TopJoin X (TopJoin Y Z), TopJoin (TopJoin X Y) Z) :=
  (revInner (A := Z) (B := Y) (C := X)).toContinuousMap.comp
    ((assocForward (X := Z) (Y := Y) (Z := X)).comp
      (revInner (A := X) (B := Y) (C := Z)).toContinuousMap)

private lemma assocWeight_rev {s t : I} :
    assocWeight (σ (assocWeight s t)) (σ (assocRatio s t)) = σ s := by
  ext
  by_cases hw : (assocWeight s t : ℝ) = 0
  · obtain ⟨hs, ht⟩ := assocWeight_eq_zero_iff.mp (Subtype.ext hw)
    subst hs; subst ht
    simp [assocWeight]
  · have hwt : (assocWeight s t : ℝ) = (1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) := rfl
    have hrat : (assocRatio s t : ℝ) = (s : ℝ) / (assocWeight s t : ℝ) :=
      assocRatio_coe_of_ne_zero hw
    have hden : (1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) ≠ 0 := by rwa [← hwt]
    change (1 - (σ (assocWeight s t) : ℝ)) * (σ (assocRatio s t) : ℝ) +
      (σ (assocWeight s t) : ℝ) = (σ s : ℝ)
    rw [coe_symm_eq, coe_symm_eq, coe_symm_eq, hrat, hwt]
    field_simp
    ring

private lemma assocRatio_rev {s t : I} (hs : s ≠ 1) :
    assocRatio (σ (assocWeight s t)) (σ (assocRatio s t)) = σ t := by
  have hs1 : (s : ℝ) ≠ 1 := fun h ↦ hs (Subtype.ext h)
  have h1s : 1 - (s : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hw2 : (assocWeight (σ (assocWeight s t)) (σ (assocRatio s t)) : ℝ) = 1 - (s : ℝ) := by
    simpa [coe_symm_eq] using congrArg Subtype.val (assocWeight_rev (s := s) (t := t))
  have hrat : (assocRatio (σ (assocWeight s t)) (σ (assocRatio s t)) : ℝ) =
      (σ (assocWeight s t) : ℝ) /
        (assocWeight (σ (assocWeight s t)) (σ (assocRatio s t)) : ℝ) :=
    assocRatio_coe_of_ne_zero (hw2 ▸ h1s)
  have hwt : (assocWeight s t : ℝ) = (1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) := rfl
  ext
  rw [hrat, hw2, coe_symm_eq, coe_symm_eq, hwt]
  field_simp
  ring

private lemma assocBackward_assocForward {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace X] [CoreCompactSpace Z]
    (w : TopJoin (TopJoin X Y) Z) :
    assocBackward (assocForward w) = w := by
  induction w using ind with
  | hinl u =>
    induction u using ind with
    | hinl x => simp [assocBackward, revInner_inl, revInner_inr_inr]
    | hinr y => simp [assocBackward, revInner_inr_inl]
    | hseg t x y => simp [assocBackward, revInner_seg_inl, revInner_inr_seg]
  | hinr z => simp [assocBackward, revInner_inr_inr, revInner_inl]
  | hseg s u z =>
    induction u using ind with
    | hinl x => simp [assocBackward, revInner_seg_inr]
    | hinr y => simp [assocBackward, revInner_inr_seg, revInner_seg_inl]
    | hseg t x y =>
      by_cases hs : s = 1
      · subst hs; simp [assocBackward, revInner_inr_inr, revInner_inl]
      · simp only [assocForward_seg_seg, assocBackward, ContinuousMap.comp_apply,
          Homeomorph.coe_toContinuousMap, revInner_seg_seg]
        rw [assocWeight_rev, assocRatio_rev hs, symm_symm, symm_symm]

/-- **Associativity homeomorphism** `(X * Y) * Z ≃ₜ X * (Y * Z)` for topological joins whenever
the outer factors `X` and `Z` are core-compact (for example, locally compact or compact Hausdorff).
-/
def assocHomeomorph {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace X] [CoreCompactSpace Z] :
    TopJoin (TopJoin X Y) Z ≃ₜ TopJoin X (TopJoin Y Z) where
  toFun := assocForward
  invFun := assocBackward
  left_inv := assocBackward_assocForward
  right_inv u := by
    apply (revInner (A := X) (B := Y) (C := Z)).injective
    simpa [assocBackward] using assocBackward_assocForward (revInner (A := X) (B := Y) (C := Z) u)
  continuous_toFun := assocForward.continuous
  continuous_invFun := assocBackward.continuous

theorem assocHomeomorph_apply {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace X] [CoreCompactSpace Z] (w : TopJoin (TopJoin X Y) Z) :
    assocHomeomorph w = assocForward w := by
  rfl

@[simp, grind =]
theorem assocHomeomorph_inl_inl {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace X] [CoreCompactSpace Z] (x : X) :
    assocHomeomorph (inl (inl x) : TopJoin (TopJoin X Y) Z) = inl x := by
  rw [assocHomeomorph_apply, assocForward_inl_inl]

@[simp, grind =]
theorem assocHomeomorph_inl_inr {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace X] [CoreCompactSpace Z] (y : Y) :
    assocHomeomorph (inl (inr y) : TopJoin (TopJoin X Y) Z) = inr (inl y) := by
  rw [assocHomeomorph_apply, assocForward_inl_inr]

@[simp, grind =]
theorem assocHomeomorph_inl_seg {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace X] [CoreCompactSpace Z] (t : I) (x : X) (y : Y) :
    assocHomeomorph (inl (seg t x y) : TopJoin (TopJoin X Y) Z) = seg t x (inl y) := by
  rw [assocHomeomorph_apply, assocForward_inl_seg]

@[simp, grind =]
theorem assocHomeomorph_inr {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace X] [CoreCompactSpace Z] (z : Z) :
    assocHomeomorph (inr z : TopJoin (TopJoin X Y) Z) = inr (inr z) := by
  rw [assocHomeomorph_apply, assocForward_inr]

@[simp, grind =]
theorem assocHomeomorph_seg_inl {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace X] [CoreCompactSpace Z] (s : I) (x : X) (z : Z) :
    assocHomeomorph (seg s (inl x) z : TopJoin (TopJoin X Y) Z) = seg s x (inr z) := by
  rw [assocHomeomorph_apply, assocForward_seg_inl]

@[simp, grind =]
theorem assocHomeomorph_seg_inr {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace X] [CoreCompactSpace Z] (s : I) (y : Y) (z : Z) :
    assocHomeomorph (seg s (inr y) z : TopJoin (TopJoin X Y) Z) = inr (seg s y z) := by
  rw [assocHomeomorph_apply, assocForward_seg_inr]

@[simp, grind =]
theorem assocHomeomorph_symm_inl {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace X] [CoreCompactSpace Z] (x : X) :
    (assocHomeomorph (X := X) (Y := Y) (Z := Z)).symm (inl x) = inl (inl x) := by
  change assocBackward (inl x) = inl (inl x)
  simp [assocBackward, revInner_inl, revInner_inr_inr]

@[simp, grind =]
theorem assocHomeomorph_symm_inr_inl {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace X] [CoreCompactSpace Z] (y : Y) :
    (assocHomeomorph (X := X) (Y := Y) (Z := Z)).symm (inr (inl y)) = inl (inr y) := by
  change assocBackward (inr (inl y)) = inl (inr y)
  simp [assocBackward, revInner_inr_inl]

@[simp, grind =]
theorem assocHomeomorph_symm_inr_inr {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace X] [CoreCompactSpace Z] (z : Z) :
    (assocHomeomorph (X := X) (Y := Y) (Z := Z)).symm (inr (inr z)) = inr z := by
  change assocBackward (inr (inr z)) = inr z
  simp [assocBackward, revInner_inr_inr, revInner_inl]

@[simp, grind =]
theorem assocHomeomorph_symm_inr_seg {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace X] [CoreCompactSpace Z] (t : I) (y : Y) (z : Z) :
    (assocHomeomorph (X := X) (Y := Y) (Z := Z)).symm (inr (seg t y z)) = seg t (inr y) z := by
  change assocBackward (inr (seg t y z)) = seg t (inr y) z
  simp [assocBackward, revInner_inr_seg, revInner_seg_inl]

@[simp, grind =]
theorem assocHomeomorph_symm_seg_inl {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace X] [CoreCompactSpace Z] (s : I) (x : X) (y : Y) :
    (assocHomeomorph (X := X) (Y := Y) (Z := Z)).symm (seg s x (inl y)) = inl (seg s x y) := by
  change assocBackward (seg s x (inl y)) = inl (seg s x y)
  simp [assocBackward, revInner_seg_inl, revInner_inr_seg]

@[simp, grind =]
theorem assocHomeomorph_symm_seg_inr {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CoreCompactSpace X] [CoreCompactSpace Z] (s : I) (x : X) (z : Z) :
    (assocHomeomorph (X := X) (Y := Y) (Z := Z)).symm (seg s x (inr z)) = seg s (inl x) z := by
  change assocBackward (seg s x (inr z)) = seg s (inl x) z
  simp [assocBackward, revInner_seg_inr]

end Associativity

/-! ### 2. Unreduced Suspension as a Join with `Bool` -/

section UnreducedSuspensionBridge

private def halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩

private def suspUpperHalf (t : I) : I :=
  ⟨(1 - (t : ℝ)) / 2, by linarith [t.property.1, t.property.2], by linarith [t.property.1,
      t.property.2]⟩

private def suspLowerHalf (t : I) : I :=
  ⟨(1 + (t : ℝ)) / 2, by linarith [t.property.1, t.property.2], by linarith [t.property.1,
      t.property.2]⟩

private lemma continuous_suspUpperHalf : Continuous suspUpperHalf :=
  Continuous.subtype_mk
    ((continuous_const.sub continuous_subtypeVal).div_const 2) _

private lemma continuous_suspLowerHalf : Continuous suspLowerHalf :=
  Continuous.subtype_mk
    ((continuous_const.add continuous_subtypeVal).div_const 2) _

private def suspToFun {X : Type u} [TopologicalSpace X] :
    C(TopJoin X (ULift.{u} Bool), TauCeti.UnreducedSuspension X) :=
  let _ : DiscreteTopology (ULift.{u} Bool) := Homeomorph.ulift.symm.discreteTopology
  desc
    ⟨fun x ↦ TauCeti.UnreducedSuspension.mk (halfI, x),
      TauCeti.UnreducedSuspension.mk.continuous.comp (continuous_const.prodMk continuous_id)⟩
    ⟨fun b ↦ if b.down then TauCeti.UnreducedSuspension.north
        else TauCeti.UnreducedSuspension.south,
      continuous_of_discreteTopology⟩
    ⟨fun p ↦ if p.2.2.down then TauCeti.UnreducedSuspension.mk (suspUpperHalf p.1, p.2.1)
      else TauCeti.UnreducedSuspension.mk (suspLowerHalf p.1, p.2.1), by
      refine Continuous.if ?_
        (TauCeti.UnreducedSuspension.mk.continuous.comp
          ((continuous_suspUpperHalf.comp continuous_fst).prodMk
            (continuous_fst.comp continuous_snd)))
        (TauCeti.UnreducedSuspension.mk.continuous.comp
          ((continuous_suspLowerHalf.comp continuous_fst).prodMk
            (continuous_fst.comp continuous_snd)))
      intro p hp
      have hp' :
          p ∈ frontier ((fun q : I × X × ULift.{u} Bool ↦ q.2.2.down) ⁻¹' ({true} : Set Bool)) :=
        hp
      have hopen :
          IsOpen ((fun q : I × X × ULift.{u} Bool ↦ q.2.2.down) ⁻¹' ({true} : Set Bool)) :=
        (isOpen_discrete _).preimage
          (continuous_uliftDown.comp (continuous_snd.comp continuous_snd))
      have hclosed :
          IsClosed ((fun q : I × X × ULift.{u} Bool ↦ q.2.2.down) ⁻¹' ({true} : Set Bool)) :=
        (isClosed_discrete _).preimage
          (continuous_uliftDown.comp (continuous_snd.comp continuous_snd))
      rw [hclosed.frontier_eq, hopen.interior_eq, sdiff_self] at hp'
      exact hp'.elim⟩
    (fun x b ↦ by
      cases b with | up b =>
      cases b <;> simp [suspUpperHalf, suspLowerHalf, halfI])
    (fun x b ↦ by
      cases b with | up b =>
      cases b
      · have h1 : suspLowerHalf 1 = 1 := by ext; norm_num [suspLowerHalf]
        simp [h1]
      · have h0 : suspUpperHalf 1 = 0 := by ext; norm_num [suspUpperHalf]
        simp [h0])

private lemma suspToFun_inl {X : Type u} [TopologicalSpace X] (x : X) :
    suspToFun (inl x : TopJoin X (ULift.{u} Bool)) = TauCeti.UnreducedSuspension.mk (halfI, x) :=
  rfl

private lemma suspToFun_inr {X : Type u} [TopologicalSpace X] (b : ULift.{u} Bool) :
    suspToFun (inr b : TopJoin X (ULift.{u} Bool)) =
      if b.down then TauCeti.UnreducedSuspension.north else TauCeti.UnreducedSuspension.south :=
  rfl

private lemma suspToFun_seg {X : Type u} [TopologicalSpace X] (t : I) (x : X)
    (b : ULift.{u} Bool) :
    suspToFun (seg t x b : TopJoin X (ULift.{u} Bool)) =
      if b.down then TauCeti.UnreducedSuspension.mk (suspUpperHalf t, x)
      else TauCeti.UnreducedSuspension.mk (suspLowerHalf t, x) :=
  rfl

private def suspInvCyl {X : Type u} [TopologicalSpace X] :
    C(I × X, TopJoin X (ULift.{u} Bool)) where
  toFun p :=
    if (p.1 : ℝ) ≤ 1 / 2 then
      seg (Set.projIcc 0 1 zero_le_one (1 - 2 * (p.1 : ℝ))) p.2 ⟨true⟩
    else
      seg (Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ) - 1)) p.2 ⟨false⟩
  continuous_toFun := by
    have h₁ : Continuous (fun p : I × X ↦
        Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * (p.1 : ℝ))) :=
      continuous_projIcc.comp
        (continuous_const.sub (continuous_const.mul (continuous_subtypeVal.comp continuous_fst)))
    have h₂ : Continuous (fun p : I × X ↦
        Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (p.1 : ℝ) - 1)) :=
      continuous_projIcc.comp
        ((continuous_const.mul (continuous_subtypeVal.comp continuous_fst)).sub continuous_const)
    refine Continuous.if_le
      (continuous_seg.comp (h₁.prodMk (continuous_snd.prodMk continuous_const)))
      (continuous_seg.comp (h₂.prodMk (continuous_snd.prodMk continuous_const)))
      (continuous_subtypeVal.comp continuous_fst)
      (continuous_const : Continuous fun _ : I × X ↦ (1 / 2 : ℝ))
      fun p hp ↦ ?_
    have hz₁ : Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * (p.1 : ℝ)) = 0 := by ext; simp; linarith
    have hz₂ : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (p.1 : ℝ) - 1) = 0 := by ext; simp; linarith
    rw [hz₁, hz₂, seg_zero, seg_zero]

private lemma suspInvCyl_apply {X : Type u} [TopologicalSpace X] (s : I) (x : X) :
    suspInvCyl (s, x) =
      if (s : ℝ) ≤ 1 / 2 then
        seg (Set.projIcc 0 1 zero_le_one (1 - 2 * (s : ℝ))) x ⟨true⟩
      else
        seg (Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1)) x ⟨false⟩ :=
  rfl

private def suspInvFun {X : Type u} [TopologicalSpace X] :
    C(TauCeti.UnreducedSuspension X, TopJoin X (ULift.{u} Bool)) :=
  TauCeti.UnreducedSuspension.desc (inr ⟨true⟩) (inr ⟨false⟩) suspInvCyl
    (fun x ↦ by
      have hle : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
      rw [suspInvCyl_apply, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * ((0 : I) : ℝ)) = 1 := by
        ext; norm_num
      rw [h1, seg_one])
    (fun x ↦ by
      have hle : ¬ ((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
      rw [suspInvCyl_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hle]
      have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : I) : ℝ) - 1) = 1 := by
        ext; norm_num
      rw [h1, seg_one])

private lemma suspInvFun_north {X : Type u} [TopologicalSpace X] :
    suspInvFun (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension X) =
      inr ⟨true⟩ := by
  simp [suspInvFun]

private lemma suspInvFun_south {X : Type u} [TopologicalSpace X] :
    suspInvFun (TauCeti.UnreducedSuspension.south : TauCeti.UnreducedSuspension X) =
      inr ⟨false⟩ := by
  simp [suspInvFun]

private lemma suspInvFun_mk {X : Type u} [TopologicalSpace X] (s : I) (x : X) :
    suspInvFun (TauCeti.UnreducedSuspension.mk (s, x)) = suspInvCyl (s, x) := by
  simp [suspInvFun]

/-- Canonical homeomorphism `TopJoin X (ULift Bool) ≃ₜ TauCeti.UnreducedSuspension X` valid for
every topological space `X : Type u`, including empty spaces. -/
def homeomorphUnreducedSuspension {X : Type u} [TopologicalSpace X] :
    TopJoin X (ULift.{u} Bool) ≃ₜ TauCeti.UnreducedSuspension X where
  toFun := suspToFun
  invFun := suspInvFun
  left_inv z := by
    induction z using ind with
    | hinl x =>
      rw [suspToFun_inl, suspInvFun_mk, suspInvCyl_apply]
      have hle : (halfI : ℝ) ≤ 1 / 2 := by norm_num [halfI]
      have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * (halfI : ℝ)) = 0 := by
        ext; norm_num [halfI]
      simp only [hle, ↓reduceIte, h0, seg_zero]
    | hinr b =>
      rcases b with ⟨_ | _⟩
      · rw [suspToFun_inr]; simp [suspInvFun_south]
      · rw [suspToFun_inr]; simp [suspInvFun_north]
    | hseg t x b =>
      rcases b with ⟨_ | _⟩
      · rw [suspToFun_seg]; dsimp
        rw [suspInvFun_mk, suspInvCyl_apply]
        by_cases ht0 : t = 0
        · subst ht0
          have hle : (suspLowerHalf 0 : ℝ) ≤ 1 / 2 := by norm_num [suspLowerHalf]
          have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * (suspLowerHalf 0 : ℝ)) = 0 := by
            ext; norm_num [suspLowerHalf]
          simp only [hle, ↓reduceIte, h0, seg_zero]
        · have htpos : (0 : ℝ) < t := lt_of_le_of_ne t.property.1 (fun h ↦ ht0 (Subtype.ext h.symm))
          have hle : ¬ (suspLowerHalf t : ℝ) ≤ 1 / 2 := by dsimp [suspLowerHalf]; linarith
          have htval : 2 * (suspLowerHalf t : ℝ) - 1 = t := by dsimp [suspLowerHalf]; ring
          have hp : Set.projIcc 0 1 zero_le_one (2 * (suspLowerHalf t : ℝ) - 1) = t := by
            ext; rw [htval, Set.coe_projIcc, min_eq_right t.property.2, max_eq_right t.property.1]
          simp only [hle, ↓reduceIte, hp]
      · rw [suspToFun_seg]; dsimp
        rw [suspInvFun_mk, suspInvCyl_apply]
        have hle : (suspUpperHalf t : ℝ) ≤ 1 / 2 := by
            dsimp [suspUpperHalf]; linarith [t.property.1]
        have htval : 1 - 2 * (suspUpperHalf t : ℝ) = t := by dsimp [suspUpperHalf]; ring
        have hp : Set.projIcc 0 1 zero_le_one (1 - 2 * (suspUpperHalf t : ℝ)) = t := by
          ext; rw [htval, Set.coe_projIcc, min_eq_right t.property.2, max_eq_right t.property.1]
        simp only [hle, ↓reduceIte, hp]
  right_inv z := by
    induction z using TauCeti.UnreducedSuspension.inductionOn with
    | north => simp [suspInvFun_north, suspToFun_inr]
    | south => simp [suspInvFun_south, suspToFun_inr]
    | mk p =>
      rcases p with ⟨s, x⟩
      rw [suspInvFun_mk, suspInvCyl_apply]
      split_ifs with hs
      · rw [suspToFun_seg]; dsimp
        have hs0 : (0 : ℝ) ≤ 1 - 2 * (s : ℝ) := by linarith
        have hs1 : 1 - 2 * (s : ℝ) ≤ 1 := by linarith [s.property.1]
        have hproj : (Set.projIcc 0 1 zero_le_one (1 - 2 * (s : ℝ)) : ℝ) = 1 - 2 * (s : ℝ) := by
          rw [Set.coe_projIcc, min_eq_right hs1, max_eq_right hs0]
        have heq : suspUpperHalf (Set.projIcc 0 1 zero_le_one (1 - 2 * (s : ℝ))) = s := by
          ext; simp [suspUpperHalf, hproj]
        rw [heq]
      · rw [suspToFun_seg]; dsimp
        have hs0 : (0 : ℝ) ≤ 2 * (s : ℝ) - 1 := by linarith
        have hs1 : 2 * (s : ℝ) - 1 ≤ 1 := by linarith [s.property.2]
        have hproj : (Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1) : ℝ) = 2 * (s : ℝ) - 1 := by
          rw [Set.coe_projIcc, min_eq_right hs1, max_eq_right hs0]
        have heq : suspLowerHalf (Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1)) = s := by
          ext; simp [suspLowerHalf, hproj]
        rw [heq]
  continuous_toFun := suspToFun.continuous
  continuous_invFun := suspInvFun.continuous

@[simp, grind =]
theorem homeomorphUnreducedSuspension_inr_true {X : Type u} [TopologicalSpace X] :
    homeomorphUnreducedSuspension (inr ⟨true⟩ : TopJoin X (ULift.{u} Bool)) =
      TauCeti.UnreducedSuspension.north := by
  change suspToFun (inr ⟨true⟩) = _; rw [suspToFun_inr]; rfl

@[simp, grind =]
theorem homeomorphUnreducedSuspension_inr_false {X : Type u} [TopologicalSpace X] :
    homeomorphUnreducedSuspension (inr ⟨false⟩ : TopJoin X (ULift.{u} Bool)) =
      TauCeti.UnreducedSuspension.south := by
  change suspToFun (inr ⟨false⟩) = _; rw [suspToFun_inr]; rfl

@[simp, grind =]
theorem homeomorphUnreducedSuspension_symm_north {X : Type u} [TopologicalSpace X] :
    (homeomorphUnreducedSuspension (X := X)).symm TauCeti.UnreducedSuspension.north =
      inr ⟨true⟩ := by
  exact suspInvFun_north

@[simp, grind =]
theorem homeomorphUnreducedSuspension_symm_south {X : Type u} [TopologicalSpace X] :
    (homeomorphUnreducedSuspension (X := X)).symm TauCeti.UnreducedSuspension.south =
      inr ⟨false⟩ := by
  exact suspInvFun_south

/-- Universe-0 specialization identifying `TopJoin X Bool` with `TauCeti.UnreducedSuspension X`.
-/
def homeomorphUnreducedSuspensionBool {X : Type} [TopologicalSpace X] :
    TopJoin X Bool ≃ₜ TauCeti.UnreducedSuspension X :=
  (congrHomeomorph (Homeomorph.refl X) Homeomorph.ulift.symm).trans homeomorphUnreducedSuspension

@[simp, grind =]
theorem homeomorphUnreducedSuspensionBool_inr_true {X : Type} [TopologicalSpace X] :
    homeomorphUnreducedSuspensionBool (inr true : TopJoin X Bool) =
      TauCeti.UnreducedSuspension.north := by
  simp only [homeomorphUnreducedSuspensionBool, Homeomorph.trans_apply, congrHomeomorph_inr]
  exact homeomorphUnreducedSuspension_inr_true

@[simp, grind =]
theorem homeomorphUnreducedSuspensionBool_inr_false {X : Type} [TopologicalSpace X] :
    homeomorphUnreducedSuspensionBool (inr false : TopJoin X Bool) =
      TauCeti.UnreducedSuspension.south := by
  simp only [homeomorphUnreducedSuspensionBool, Homeomorph.trans_apply, congrHomeomorph_inr]
  exact homeomorphUnreducedSuspension_inr_false

@[simp, grind =]
theorem homeomorphUnreducedSuspensionBool_symm_north {X : Type} [TopologicalSpace X] :
    (homeomorphUnreducedSuspensionBool (X := X)).symm TauCeti.UnreducedSuspension.north =
      inr true := by
  simp only [homeomorphUnreducedSuspensionBool, Homeomorph.symm_trans_apply,
    homeomorphUnreducedSuspension_symm_north, congrHomeomorph_symm, congrHomeomorph_inr]
  rfl

@[simp, grind =]
theorem homeomorphUnreducedSuspensionBool_symm_south {X : Type} [TopologicalSpace X] :
    (homeomorphUnreducedSuspensionBool (X := X)).symm TauCeti.UnreducedSuspension.south =
      inr false := by
  simp only [homeomorphUnreducedSuspensionBool, Homeomorph.symm_trans_apply,
    homeomorphUnreducedSuspension_symm_south, congrHomeomorph_symm, congrHomeomorph_inr]
  rfl

end UnreducedSuspensionBridge

end TopJoin

/-! ### 3. Spheres and Sphere Joins -/

namespace Metric

/-- The `(-1)`-sphere `sphere (0 : EuclideanSpace ℝ (Fin 0)) 1` is empty. -/
theorem isEmpty_sphere_fin_zero : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := by
  refine ⟨fun x ↦ ?_⟩
  have hx : ‖(x : EuclideanSpace ℝ (Fin 0))‖ = 1 := mem_sphere_zero_iff_norm.1 x.property
  rw [Subsingleton.elim (x : EuclideanSpace ℝ (Fin 0)) 0, norm_zero] at hx
  norm_num at hx

/-- The `0`-sphere `sphere (0 : EuclideanSpace ℝ (Fin 1)) 1` is homeomorphic to discrete `Bool`. -/
def sphereZeroHomeomorphBool : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ≃ₜ Bool :=
  let _ : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := isEmpty_sphere_fin_zero
  (TauCeti.sphereSuspensionHomeomorph 0).symm.trans
    (TauCeti.UnreducedSuspension.homeomorphBoolOfIsEmpty _)

/-- Canonical homeomorphism `S(ℝᵐ) * S(ℝⁿ) ≃ₜ S(ℝᵐ⁺ⁿ)` for all `m, n : ℕ`, including empty
spheres (`m = 0` or `n = 0`). -/
def sphereJoinHomeomorph (m : ℕ) : ∀ n : ℕ,
    TopJoin (sphere (0 : EuclideanSpace ℝ (Fin m)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (m + n))) 1
  | 0 =>
    let _ : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := isEmpty_sphere_fin_zero
    TopJoin.homeomorphEmptyRight
  | n + 1 =>
    let _ : CoreCompactSpace (sphere (0 : EuclideanSpace ℝ (Fin m)) 1) := inferInstance
    let _ : CoreCompactSpace Bool := inferInstance
    let stepR : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ
        TopJoin (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) Bool :=
      (TauCeti.sphereSuspensionHomeomorph n).symm.trans
        TopJoin.homeomorphUnreducedSuspensionBool.symm
    let e₁ := TopJoin.congrHomeomorph
      (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin m)) 1)) stepR
    let e₂ := (TopJoin.assocHomeomorph
      (X := sphere (0 : EuclideanSpace ℝ (Fin m)) 1)
      (Y := sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (Z := Bool)).symm
    let e₃ := TopJoin.congrHomeomorph (sphereJoinHomeomorph m n) (Homeomorph.refl Bool)
    let e₄ := TopJoin.homeomorphUnreducedSuspensionBool.trans
      (TauCeti.sphereSuspensionHomeomorph (m + n))
    ((e₁.trans e₂).trans e₃).trans e₄

end Metric

/-! ### 4. Iterated Join Powers and Iterated Unreduced Suspensions -/

namespace TopJoin

section JoinPow

/-- Iterated topological join power `X^{*k}` (`joinPow X 0 = PEmpty`, `joinPow X 1 = X`, and
`joinPow X (k + 2) = TopJoin (joinPow X (k + 1)) X`). -/
@[expose]
def joinPow (X : Type u) : ℕ → Type u
  | 0 => PEmpty
  | 1 => X
  | k + 2 => TopJoin (joinPow X (k + 1)) X

/-- Induced topology on iterated join powers `joinPow X k`. -/
instance instTopologicalSpaceJoinPow (X : Type u) [inst : TopologicalSpace X] :
    ∀ k : ℕ, TopologicalSpace (joinPow X k)
  | 0 => inferInstanceAs (TopologicalSpace PEmpty)
  | 1 => inst
  | k + 2 =>
    let _ := instTopologicalSpaceJoinPow X (k + 1)
    inferInstanceAs (TopologicalSpace (TopJoin (joinPow X (k + 1)) X))

/-- Compactness of iterated join powers `joinPow X k` when `X` is compact. -/
instance joinPow_compactSpace {X : Type u} [TopologicalSpace X] [instC : CompactSpace X] :
    ∀ k : ℕ, CompactSpace (joinPow X k)
  | 0 => inferInstanceAs (CompactSpace PEmpty)
  | 1 => instC
  | k + 2 =>
    let _ := joinPow_compactSpace (X := X) (k + 1)
    TopJoin.compactSpace

/-- Hausdorff separation of iterated join powers `joinPow X k` when `X` is Hausdorff. -/
instance joinPow_t2Space {X : Type u} [TopologicalSpace X] [instT : T2Space X] :
    ∀ k : ℕ, T2Space (joinPow X k)
  | 0 => inferInstanceAs (T2Space PEmpty)
  | 1 => instT
  | k + 2 =>
    let _ := joinPow_t2Space (X := X) (k + 1)
    TopJoin.instT2Space

/-- Homeomorphism `joinPow X (k + 1) ≃ₜ TopJoin (joinPow X k) X` for all `k : ℕ`. -/
def joinPowSuccHomeomorph (X : Type u) [TopologicalSpace X] :
    ∀ k : ℕ, joinPow X (k + 1) ≃ₜ TopJoin (joinPow X k) X
  | 0 =>
    let _ : IsEmpty (joinPow X 0) := inferInstanceAs (IsEmpty PEmpty)
    homeomorphEmptyLeft.symm
  | _ + 1 => Homeomorph.refl _

/-- Additivity homeomorphism `joinPow X (k + l) ≃ₜ TopJoin (joinPow X k) (joinPow X l)` for
compact Hausdorff `X`. -/
def joinPowAddHomeomorph {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (k : ℕ) : ∀ l : ℕ, joinPow X (k + l) ≃ₜ TopJoin (joinPow X k) (joinPow X l)
  | 0 =>
    let _ : IsEmpty (joinPow X 0) := inferInstanceAs (IsEmpty PEmpty)
    homeomorphEmptyRight.symm
  | l + 1 =>
    let _ : CoreCompactSpace (joinPow X k) := inferInstance
    let _ : CoreCompactSpace X := inferInstance
    let e₁ := joinPowSuccHomeomorph X (k + l)
    let e₂ := congrHomeomorph (joinPowAddHomeomorph k l) (Homeomorph.refl X)
    let e₃ := assocHomeomorph (X := joinPow X k) (Y := joinPow X l) (Z := X)
    let e₄ := congrHomeomorph (Homeomorph.refl (joinPow X k)) (joinPowSuccHomeomorph X l).symm
    ((e₁.trans e₂).trans e₃).trans e₄

/-- Homeomorphism congruence for iterated join powers `joinPow`. -/
def joinPowHomeomorphCongr {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : ∀ k : ℕ, joinPow X k ≃ₜ joinPow Y k
  | 0 => Homeomorph.refl PEmpty
  | 1 => e
  | k + 2 => congrHomeomorph (joinPowHomeomorphCongr e (k + 1)) e

/-- Homotopy-equivalence congruence for iterated join powers `joinPow`. -/
def joinPowHomotopyCongr {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) : ∀ k : ℕ, joinPow X k ≃ₕ joinPow Y k
  | 0 => ContinuousMap.HomotopyEquiv.refl PEmpty
  | 1 => e
  | k + 2 => homotopyEquivCongr (joinPowHomotopyCongr e (k + 1)) e

private def sphereJoinCast {a b : ℕ} (h : a = b) :
    sphere (0 : EuclideanSpace ℝ (Fin a)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin b)) 1 :=
  h ▸ Homeomorph.refl _

/-- Identification `joinPow S(ℝᵈ) k ≃ₜ S(ℝ^{k * d})` for all `d, k : ℕ`. -/
def joinPowSphereHomeomorph (d : ℕ) : ∀ k : ℕ,
    joinPow (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) k ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (k * d))) 1
  | 0 =>
    let _ : IsEmpty (joinPow (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) 0) :=
      inferInstanceAs (IsEmpty PEmpty)
    let _ : DiscreteTopology (joinPow (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) 0) :=
      inferInstanceAs (DiscreteTopology PEmpty)
    let _ : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin (0 * d))) 1) := by
      rw [Nat.zero_mul]; exact Metric.isEmpty_sphere_fin_zero
    ⟨Equiv.equivOfIsEmpty _ _, continuous_of_discreteTopology, continuous_of_discreteTopology⟩
  | 1 => sphereJoinCast (one_mul d).symm
  | k + 2 =>
    let e₁ := congrHomeomorph (joinPowSphereHomeomorph d (k + 1))
      (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    let e₂ := Metric.sphereJoinHomeomorph ((k + 1) * d) d
    let e₃ := sphereJoinCast (by ring : (k + 1) * d + d = (k + 2) * d)
    (e₁.trans e₂).trans e₃

end JoinPow

section IterSuspension

/-- Iterated unreduced suspension `Σ^r X`, defined recursively with `iterSuspension 0 X = X` and
`iterSuspension (r + 1) X = TauCeti.UnreducedSuspension (iterSuspension r X)`. -/
@[expose]
def iterSuspension : ℕ → Type u → Type u
  | 0, X => X
  | r + 1, X => TauCeti.UnreducedSuspension (iterSuspension r X)

/-- Induced topology on iterated unreduced suspensions `iterSuspension r X`. -/
instance instTopologicalSpaceIterSuspension (X : Type u) [inst : TopologicalSpace X] :
    ∀ r : ℕ, TopologicalSpace (iterSuspension r X)
  | 0 => inst
  | r + 1 =>
    let _ := instTopologicalSpaceIterSuspension X r
    inferInstanceAs (TopologicalSpace (TauCeti.UnreducedSuspension (iterSuspension r X)))

private def iterSuspensionAddCast {r s : ℕ} {X : Type u} [TopologicalSpace X]
    (h : r = s) : iterSuspension r X ≃ₜ iterSuspension s X :=
  h ▸ Homeomorph.refl _

/-- Additivity homeomorphism `Σ^{r + s} X ≃ₜ Σ^r (Σ^s X)` for all `r, s : ℕ`. -/
def iterSuspensionAddHomeomorph (X : Type u) [TopologicalSpace X] :
    ∀ r s : ℕ, iterSuspension (r + s) X ≃ₜ iterSuspension r (iterSuspension s X)
  | 0, _ => iterSuspensionAddCast (Nat.zero_add _)
  | r + 1, s =>
    let e₁ : iterSuspension ((r + 1) + s) X ≃ₜ
        TauCeti.UnreducedSuspension (iterSuspension (r + s) X) :=
      iterSuspensionAddCast (Nat.succ_add r s)
    let e₂ : TauCeti.UnreducedSuspension (iterSuspension (r + s) X) ≃ₜ
        TauCeti.UnreducedSuspension (iterSuspension r (iterSuspension s X)) :=
      (iterSuspensionAddHomeomorph X r s).unreducedSuspensionCongr
    e₁.trans e₂

/-- Homeomorphism congruence for iterated unreduced suspensions `iterSuspension`. -/
def iterSuspensionHomeomorphCongr {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : ∀ r : ℕ, iterSuspension r X ≃ₜ iterSuspension r Y
  | 0 => e
  | r + 1 => (iterSuspensionHomeomorphCongr e r).unreducedSuspensionCongr

/-- Homotopy-equivalence congruence for iterated unreduced suspensions `iterSuspension`. -/
def iterSuspensionHomotopyCongr {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) : ∀ r : ℕ, iterSuspension r X ≃ₕ iterSuspension r Y
  | 0 => e
  | r + 1 => (iterSuspensionHomotopyCongr e r).unreducedSuspensionCongr

private lemma isEmpty_ulift_sphere_fin_zero :
    IsEmpty (ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1)) :=
  ⟨fun x ↦ Metric.isEmpty_sphere_fin_zero.false x.down⟩

/-- Universe-polymorphic identification `Σ^r X ≃ₜ X * ULift S(ℝʳ)` for every core-compact space
`X : Type u` and `r : ℕ`. -/
def iterSuspensionHomeomorphJoinSphereULift {X : Type u} [TopologicalSpace X] [CoreCompactSpace X] :
    ∀ r : ℕ, iterSuspension r X ≃ₜ TopJoin X (ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin r)) 1))
  | 0 =>
    let _ : IsEmpty (ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1)) :=
      isEmpty_ulift_sphere_fin_zero
    homeomorphEmptyRight.symm
  | r + 1 =>
    let _ : CoreCompactSpace (ULift.{u} Bool) :=
      PaperLib.Homeomorph.coreCompactSpace Homeomorph.ulift.symm
    let _ : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin r)) 1) := inferInstance
    let _ : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1) := inferInstance
    let stepR : ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1) ≃ₜ
        TopJoin (ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin r)) 1)) (ULift.{u} Bool) :=
      let s₁ : ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1) ≃ₜ
          ULift.{u} (TopJoin (sphere (0 : EuclideanSpace ℝ (Fin r)) 1) Bool) :=
        Homeomorph.ulift.trans
          (((TauCeti.sphereSuspensionHomeomorph r).symm.trans
            homeomorphUnreducedSuspensionBool.symm).trans Homeomorph.ulift.symm)
      let s₂ : TopJoin (ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin r)) 1)) (ULift.{u} Bool) ≃ₜ
          ULift.{u} (TopJoin (sphere (0 : EuclideanSpace ℝ (Fin r)) 1) Bool) :=
        uliftHomeomorph
      s₁.trans s₂.symm
    let e₁ : iterSuspension (r + 1) X ≃ₜ
        TopJoin (TopJoin X (ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin r)) 1)))
          (ULift.{u} Bool) :=
      (iterSuspensionHomeomorphJoinSphereULift r).unreducedSuspensionCongr.trans
        homeomorphUnreducedSuspension.symm
    let e₂ := assocHomeomorph (X := X)
      (Y := ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin r)) 1)) (Z := ULift.{u} Bool)
    let e₃ := congrHomeomorph (Homeomorph.refl X) stepR.symm
    (e₁.trans e₂).trans e₃

/-- Identification `Σ^r X ≃ₜ X * S(ℝʳ)` for core-compact `X : Type` and `r : ℕ`. -/
def iterSuspensionHomeomorphJoinSphere {X : Type} [TopologicalSpace X] [CoreCompactSpace X]
    (r : ℕ) : iterSuspension r X ≃ₜ TopJoin X (sphere (0 : EuclideanSpace ℝ (Fin r)) 1) :=
  (iterSuspensionHomeomorphJoinSphereULift r).trans
    (congrHomeomorph (Homeomorph.refl X) Homeomorph.ulift)

/-- Iterated suspension of a Euclidean unit sphere: `Σ^r S(ℝᵈ) ≃ₜ S(ℝ^{d+r})`. -/
def iterSuspensionSphereHomeomorph (d : ℕ) : ∀ r : ℕ,
    iterSuspension r (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (d + r))) 1
  | 0 => Homeomorph.refl _
  | r + 1 =>
    (iterSuspensionSphereHomeomorph d r).unreducedSuspensionCongr.trans
      (TauCeti.sphereSuspensionHomeomorph (d + r))

private def suspJoinLeftOne {A Y : Type u} [TopologicalSpace A] [TopologicalSpace Y]
    [CoreCompactSpace Y] :
    TauCeti.UnreducedSuspension (TopJoin A Y) ≃ₜ TopJoin (TauCeti.UnreducedSuspension A) Y :=
  let _ : CoreCompactSpace (ULift.{u} Bool) :=
    PaperLib.Homeomorph.coreCompactSpace Homeomorph.ulift.symm
  let e₁ := (homeomorphUnreducedSuspension (X := TopJoin A Y)).symm
  let e₂ := congrHomeomorph (commHomeomorph (X := A) (Y := Y)) (Homeomorph.refl (ULift.{u} Bool))
  let e₃ := assocHomeomorph (X := Y) (Y := A) (Z := ULift.{u} Bool)
  let e₄ := commHomeomorph (X := Y) (Y := TopJoin A (ULift.{u} Bool))
  let e₅ := congrHomeomorph (homeomorphUnreducedSuspension (X := A)) (Homeomorph.refl Y)
  (((e₁.trans e₂).trans e₃).trans e₄).trans e₅

/-- Iterated suspension distributes over the left factor of a topological join whenever the right
factor is core-compact: `Σ^r (X * Y) ≃ₜ (Σ^r X) * Y`. -/
def iterSuspensionJoinLeftHomeomorph {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CoreCompactSpace Y] :
    ∀ r : ℕ, iterSuspension r (TopJoin X Y) ≃ₜ TopJoin (iterSuspension r X) Y
  | 0 => Homeomorph.refl _
  | r + 1 => (iterSuspensionJoinLeftHomeomorph r).unreducedSuspensionCongr.trans suspJoinLeftOne

/-- Iterated suspension distributes over the right factor of a topological join whenever the left
factor is core-compact: `Σ^r (X * Y) ≃ₜ X * (Σ^r Y)`. -/
def iterSuspensionJoinRightHomeomorph {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CoreCompactSpace X] (r : ℕ) :
    iterSuspension r (TopJoin X Y) ≃ₜ TopJoin X (iterSuspension r Y) :=
  let e₁ := iterSuspensionHomeomorphCongr (commHomeomorph (X := X) (Y := Y)) r
  let e₂ := iterSuspensionJoinLeftHomeomorph (X := Y) (Y := X) r
  let e₃ := commHomeomorph (X := iterSuspension r Y) (Y := X)
  (e₁.trans e₂).trans e₃

end IterSuspension

/-! ### 5. Nontrivial Sphere Join and Suspension Witness -/

/-- `[Nontrivial]` non-vacuity witness: `S¹ * S¹` (i.e. `joinPow S(ℝ²) 2`) is nontrivial and
homeomorphic to `S³ = S(ℝ⁴)` and to `Σ² S¹`. -/
theorem nontrivial_joinPow_circle_two_homeomorph_sphere :
    Nontrivial (joinPow (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) 2) ∧
      Nonempty (joinPow (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) 2 ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      Nonempty (iterSuspension 2 (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  let S1 := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hS1 : Nonempty S1 := ⟨TauCeti.sphereNorthPole 1⟩
  have hnt : Nontrivial (joinPow S1 2) :=
    inferInstanceAs (Nontrivial (TopJoin S1 S1))
  exact ⟨hnt, ⟨joinPowSphereHomeomorph 2 2⟩, ⟨iterSuspensionSphereHomeomorph 2 2⟩⟩

end TopJoin

end
