/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3CrosscapPart1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Handle
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.DiscSlope
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S5Final

/-!
Part 2 of the 3 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Crosscap`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3CrosscapPart1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM15
open Set Function Topology Metric
open Graph SimpleGraph Hypergraph Surface GM06 GM09 GM10 GM11 GM12 GM14
open scoped unitInterval
universe u v w

theorem continuousOn_collarCoords {δ : Circle → ℝ}
    (hδ_cont : Continuous δ) (hδ_bd : ∀ z, 0 ≤ δ z ∧ δ z ≤ 1 / 4) :
    ContinuousOn collarCoords (Quotient.mk Surface.mobiusSetoid '' mobCollarPairSet δ) := by
  let Q₁ : Set (unitInterval × unitInterval) := {p | (p.2 : ℝ) ≤ δ (circleTop p.1)}
  let Q₂ : Set (unitInterval × unitInterval) := {p | 1 - δ (circleBot p.1) ≤ (p.2 : ℝ)}
  have hQ₁_cl : IsClosed Q₁ := by
    have := continuous_circleTop
    refine isClosed_le (continuous_subtypeVal.comp continuous_snd) (by fun_prop)
  have hQ₂_cl : IsClosed Q₂ := by
    have := continuous_circleBot
    refine isClosed_le (by fun_prop) (continuous_subtypeVal.comp continuous_snd)
  have hQ_eq : mobCollarPairSet δ = Q₁ ∪ Q₂ := rfl
  have hQ_cl : IsClosed (mobCollarPairSet δ) := hQ₁_cl.union hQ₂_cl
  have : CompactSpace ↥(mobCollarPairSet δ) := isCompact_iff_compactSpace.mp hQ_cl.isCompact
  have hcont_Q₁ : ContinuousOn collarCoordsAux Q₁ := by
    have := continuous_circleTop
    refine (Continuous.prodMk (continuous_subtypeVal.comp continuous_snd)
      (continuous_circleTop.comp continuous_fst)).continuousOn.congr ?_
    intro p hp
    have hlt : (p.2 : ℝ) < 1 / 2 := by
      linarith [show (p.2 : ℝ) ≤ δ (circleTop p.1) from hp, (hδ_bd (circleTop p.1)).2]
    dsimp [collarCoordsAux]
    simp only [hlt, ↓reduceIte]
  have hcont_Q₂ : ContinuousOn collarCoordsAux Q₂ := by
    have h_fn : Continuous (fun p : unitInterval × unitInterval =>
        (1 - (p.2 : ℝ), circleBot p.1)) :=
      (continuous_const.sub (continuous_subtypeVal.comp continuous_snd)).prodMk
        (continuous_circleBot.comp continuous_fst)
    refine h_fn.continuousOn.congr ?_
    intro p hp
    have hgt : 1 / 2 < (p.2 : ℝ) := by
      linarith [show 1 - δ (circleBot p.1) ≤ (p.2 : ℝ) from hp, (hδ_bd (circleBot p.1)).2]
    have hnot : ¬ ((p.2 : ℝ) < 1 / 2) := by linarith
    dsimp [collarCoordsAux]
    simp only [hnot, hgt, ↓reduceIte]
  have hcont_Q : ContinuousOn collarCoordsAux (mobCollarPairSet δ) :=
    hcont_Q₁.union_of_isClosed hcont_Q₂ hQ₁_cl hQ₂_cl
  let A_col := Quotient.mk Surface.mobiusSetoid '' mobCollarPairSet δ
  let q_col : ↥(mobCollarPairSet δ) → ↥A_col :=
    fun p => ⟨Quotient.mk Surface.mobiusSetoid p.val, ⟨p.val, p.property, rfl⟩⟩
  have hq_cont : Continuous q_col :=
    Continuous.subtype_mk (continuous_quotient_mk'.comp continuous_subtypeVal) _
  have hq_surj : Function.Surjective q_col := by
    rintro ⟨_, ⟨p, hp, rfl⟩⟩
    exact ⟨⟨p, hp⟩, rfl⟩
  have hq_quot : IsQuotientMap q_col :=
    hq_cont.isClosedMap.isQuotientMap hq_cont hq_surj
  rw [continuousOn_iff_continuous_domRestrict, hq_quot.continuous_iff]
  exact continuousOn_iff_continuous_domRestrict.mp hcont_Q

/-- Inverse map of `collarCoords` on `{q : ℝ × Circle | 0 ≤ q.1 ∧ q.1 ≤ 1 / 4}`. -/
noncomputable def collarCoordsInv (q : ℝ × Circle) : MobiusBand :=
  if 0 ≤ (q.2 : ℂ).im then
    Quotient.mk Surface.mobiusSetoid (mobBdTopU q.2, projIcc 0 1 zero_le_one q.1)
  else
    Quotient.mk Surface.mobiusSetoid (mobBdBotU q.2, projIcc 0 1 zero_le_one (1 - q.1))

theorem circleBot_im_eq_zero_iff (u : unitInterval) :
    (circleBot u : ℂ).im = 0 ↔ u = 0 ∨ u = 1 := by
  constructor
  · intro h
    change - Real.sqrt (1 - (1 - 2 * (u : ℝ)) ^ 2) = 0 at h
    have hnonneg : 0 ≤ 1 - (1 - 2 * (u : ℝ)) ^ 2 := by
      have : 1 - (1 - 2 * (u : ℝ)) ^ 2 = 4 * (u : ℝ) * (1 - (u : ℝ)) := by ring
      rw [this]
      nlinarith [u.property.1, u.property.2]
    have h0 : 1 - (1 - 2 * (u : ℝ)) ^ 2 = 0 :=
      (Real.sqrt_eq_zero hnonneg).mp (by linarith)
    have hsq : (1 - 2 * (u : ℝ)) ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hsq with h1 | h2
    · left; exact Subtype.ext (by change (u : ℝ) = 0; linarith)
    · right; exact Subtype.ext (by change (u : ℝ) = 1; linarith)
  · rintro (rfl | rfl) <;> simp

theorem collarCoordsInv_collarCoords {δ : Circle → ℝ}
    (hδ_bd : ∀ z, 0 ≤ δ z ∧ δ z ≤ 1 / 4)
    {y : MobiusBand} (hy : y ∈ Quotient.mk Surface.mobiusSetoid '' mobCollarPairSet δ) :
    collarCoordsInv (collarCoords y) = y := by
  obtain ⟨⟨u, v⟩, hp, rfl⟩ := hy
  rcases hp with hp1 | hp2
  · have hlt : (v : ℝ) < 1 / 2 := by
      linarith [show (v : ℝ) ≤ δ (circleTop u) from hp1, (hδ_bd (circleTop u)).2]
    have hc : collarCoords (Quotient.mk Surface.mobiusSetoid (u, v)) = ((v : ℝ), circleTop u) := by
      change collarCoordsAux (u, v) = ((v : ℝ), circleTop u)
      dsimp [collarCoordsAux]
      simp only [hlt, ↓reduceIte]
    rw [hc]
    dsimp [collarCoordsInv]
    simp only [circleTop_im_nonneg u, ↓reduceIte, mobBdTopU_circleTop,
      projIcc_of_mem zero_le_one v.property]
  · have hgt : 1 / 2 < (v : ℝ) := by
      linarith [show 1 - δ (circleBot u) ≤ (v : ℝ) from hp2, (hδ_bd (circleBot u)).2]
    have hnot : ¬ ((v : ℝ) < 1 / 2) := by linarith
    have hc : collarCoords (Quotient.mk Surface.mobiusSetoid (u, v)) =
        (1 - (v : ℝ), circleBot u) := by
      change collarCoordsAux (u, v) = (1 - (v : ℝ), circleBot u)
      dsimp [collarCoordsAux]
      simp only [hnot, hgt, ↓reduceIte]
    rw [hc]
    dsimp [collarCoordsInv]
    split_ifs with him
    · have him0 : (circleBot u : ℂ).im = 0 := le_antisymm (circleBot_im_nonpos u) him
      rcases (circleBot_im_eq_zero_iff u).mp him0 with rfl | rfl
      · simp only [circleBot_zero]
        have ht : mobBdTopU (-1 : Circle) = 1 := by
          apply Subtype.ext; rw [mobBdTopU_coe]; norm_num
        have hv' : projIcc 0 1 zero_le_one (1 - (v : ℝ)) = unitInterval.symm v :=
          projIcc_of_mem zero_le_one (unitInterval.symm v).property
        rw [ht, hv']
        apply Quotient.sound
        exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨rfl, rfl, rfl⟩)
      · simp only [circleBot_one]
        have ht : mobBdTopU (1 : Circle) = 0 := by
          apply Subtype.ext; rw [mobBdTopU_coe]; norm_num
        have hv' : projIcc 0 1 zero_le_one (1 - (v : ℝ)) = unitInterval.symm v :=
          projIcc_of_mem zero_le_one (unitInterval.symm v).property
        rw [ht, hv']
        apply Quotient.sound
        exact Relation.EqvGen.rel _ _ ⟨rfl, rfl, by simp⟩
    · simp only [mobBdBotU_circleBot, sub_sub_cancel, projIcc_of_mem zero_le_one v.property]

theorem injOn_collarCoords {δ : Circle → ℝ} (hδ_bd : ∀ z, 0 ≤ δ z ∧ δ z ≤ 1 / 4) :
    InjOn collarCoords (Quotient.mk Surface.mobiusSetoid '' mobCollarPairSet δ) := by
  intro x hx y hy h
  rw [← collarCoordsInv_collarCoords hδ_bd hx, ← collarCoordsInv_collarCoords hδ_bd hy, h]

theorem collarCoords_collarCoordsInv {δ : Circle → ℝ}
    (hδ_bd : ∀ z, 0 ≤ δ z ∧ δ z ≤ 1 / 4)
    {q : ℝ × Circle} (hq : 0 ≤ q.1 ∧ q.1 ≤ δ q.2) :
    collarCoordsInv q ∈ Quotient.mk Surface.mobiusSetoid '' mobCollarPairSet δ ∧
      collarCoords (collarCoordsInv q) = q := by
  have hδ := hδ_bd q.2
  have hq_mem : q.1 ∈ Icc (0 : ℝ) 1 := ⟨hq.1, by linarith [hq.2, hδ.2]⟩
  have h1q_mem : 1 - q.1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hq.2, hδ.2], by linarith [hq.1]⟩
  by_cases him : 0 ≤ (q.2 : ℂ).im
  · have hinv : collarCoordsInv q =
        Quotient.mk Surface.mobiusSetoid (mobBdTopU q.2, ⟨q.1, hq_mem⟩) := by
      dsimp [collarCoordsInv]
      simp only [him, ↓reduceIte, projIcc_of_mem zero_le_one hq_mem]
    rw [hinv]
    refine ⟨⟨(mobBdTopU q.2, ⟨q.1, hq_mem⟩), .inl ?_, rfl⟩, ?_⟩
    · change q.1 ≤ δ (circleTop (mobBdTopU q.2))
      rw [circleTop_mobBdTopU him]
      exact hq.2
    · change collarCoordsAux (mobBdTopU q.2, ⟨q.1, hq_mem⟩) = q
      dsimp [collarCoordsAux]
      have hlt : q.1 < 1 / 2 := by linarith [hq.2, hδ.2]
      simp only [hlt, ↓reduceIte, circleTop_mobBdTopU him]
  · have him' : (q.2 : ℂ).im ≤ 0 := (lt_of_not_ge him).le
    have hinv : collarCoordsInv q =
        Quotient.mk Surface.mobiusSetoid (mobBdBotU q.2, ⟨1 - q.1, h1q_mem⟩) := by
      dsimp [collarCoordsInv]
      simp only [him, ↓reduceIte, projIcc_of_mem zero_le_one h1q_mem]
    rw [hinv]
    refine ⟨⟨(mobBdBotU q.2, ⟨1 - q.1, h1q_mem⟩), .inr ?_, rfl⟩, ?_⟩
    · change 1 - δ (circleBot (mobBdBotU q.2)) ≤ 1 - q.1
      rw [circleBot_mobBdBotU him']
      linarith [hq.2]
    · change collarCoordsAux (mobBdBotU q.2, ⟨1 - q.1, h1q_mem⟩) = q
      dsimp [collarCoordsAux]
      have hnot : ¬ (1 - q.1 < 1 / 2) := by linarith [hq.2, hδ.2]
      have hgt : 1 / 2 < 1 - q.1 := by linarith [hq.2, hδ.2]
      simp only [hnot, hgt, ↓reduceIte, sub_sub_cancel, circleBot_mobBdBotU him']

theorem image_collarCoords_collar {δ : Circle → ℝ}
    (hδ_bd : ∀ z, 0 ≤ δ z ∧ δ z ≤ 1 / 4) :
    collarCoords '' (Quotient.mk Surface.mobiusSetoid '' mobCollarPairSet δ) =
      {q : ℝ × Circle | 0 ≤ q.1 ∧ q.1 ≤ δ q.2} := by
  ext q
  constructor
  · rintro ⟨_, ⟨⟨u, v⟩, hp, rfl⟩, rfl⟩
    rcases hp with hp1 | hp2
    · have hlt : (v : ℝ) < 1 / 2 := by
        linarith [show (v : ℝ) ≤ δ (circleTop u) from hp1, (hδ_bd (circleTop u)).2]
      change collarCoordsAux (u, v) ∈ {q : ℝ × Circle | 0 ≤ q.1 ∧ q.1 ≤ δ q.2}
      dsimp [collarCoordsAux]
      simp only [hlt, ↓reduceIte]
      exact ⟨v.property.1, hp1⟩
    · have hgt : 1 / 2 < (v : ℝ) := by
        linarith [show 1 - δ (circleBot u) ≤ (v : ℝ) from hp2, (hδ_bd (circleBot u)).2]
      have hnot : ¬ ((v : ℝ) < 1 / 2) := by linarith
      change collarCoordsAux (u, v) ∈ {q : ℝ × Circle | 0 ≤ q.1 ∧ q.1 ≤ δ q.2}
      dsimp [collarCoordsAux]
      simp only [hnot, hgt, ↓reduceIte]
      exact ⟨by linarith [v.property.2], by linarith [show 1 - δ (circleBot u) ≤ (v : ℝ) from hp2]⟩
  · intro hq
    obtain ⟨hmem, heq⟩ := collarCoords_collarCoordsInv hδ_bd hq
    exact ⟨collarCoordsInv q, hmem, heq⟩

theorem image_collarCoords_cuff {δ : Circle → ℝ}
    (hδ_bd : ∀ z, 0 ≤ δ z ∧ δ z ≤ 1 / 4) :
    collarCoords '' (Quotient.mk Surface.mobiusSetoid '' mobCuffPairSet δ) =
      {q : ℝ × Circle | q.1 = δ q.2} := by
  ext q
  constructor
  · rintro ⟨_, ⟨⟨u, v⟩, hp, rfl⟩, rfl⟩
    rcases hp with hp1 | hp2
    · have hlt : (v : ℝ) < 1 / 2 := by
        linarith [show (v : ℝ) = δ (circleTop u) from hp1, (hδ_bd (circleTop u)).2]
      change (collarCoordsAux (u, v)).1 = δ (collarCoordsAux (u, v)).2
      dsimp [collarCoordsAux]
      simp only [hlt, ↓reduceIte]
      exact hp1
    · have hgt : 1 / 2 < (v : ℝ) := by
        linarith [show (v : ℝ) = 1 - δ (circleBot u) from hp2, (hδ_bd (circleBot u)).2]
      have hnot : ¬ ((v : ℝ) < 1 / 2) := by linarith
      change (collarCoordsAux (u, v)).1 = δ (collarCoordsAux (u, v)).2
      dsimp [collarCoordsAux]
      simp only [hnot, hgt, ↓reduceIte]
      linarith [show (v : ℝ) = 1 - δ (circleBot u) from hp2]
  · intro hq
    have hq_eq : q.1 = δ q.2 := hq
    have hδ := hδ_bd q.2
    have hq_mem : q.1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
    have h1q_mem : 1 - q.1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
    by_cases him : 0 ≤ (q.2 : ℂ).im
    · refine ⟨Quotient.mk Surface.mobiusSetoid (mobBdTopU q.2, ⟨q.1, hq_mem⟩),
        ⟨(mobBdTopU q.2, ⟨q.1, hq_mem⟩), .inl ?_, rfl⟩, ?_⟩
      · change q.1 = δ (circleTop (mobBdTopU q.2))
        rwa [circleTop_mobBdTopU him]
      · change collarCoordsAux (mobBdTopU q.2, ⟨q.1, hq_mem⟩) = q
        dsimp [collarCoordsAux]
        have hlt : q.1 < 1 / 2 := by linarith [hδ.2]
        simp only [hlt, ↓reduceIte, circleTop_mobBdTopU him]
    · have him' : (q.2 : ℂ).im ≤ 0 := (lt_of_not_ge him).le
      refine ⟨Quotient.mk Surface.mobiusSetoid (mobBdBotU q.2, ⟨1 - q.1, h1q_mem⟩),
        ⟨(mobBdBotU q.2, ⟨1 - q.1, h1q_mem⟩), .inr ?_, rfl⟩, ?_⟩
      · change 1 - q.1 = 1 - δ (circleBot (mobBdBotU q.2))
        rw [circleBot_mobBdBotU him', hq_eq]
      · change collarCoordsAux (mobBdBotU q.2, ⟨1 - q.1, h1q_mem⟩) = q
        dsimp [collarCoordsAux]
        have hnot : ¬ (1 - q.1 < 1 / 2) := by linarith [hδ.2]
        have hgt : 1 / 2 < 1 - q.1 := by linarith [hδ.2]
        simp only [hnot, hgt, ↓reduceIte, sub_sub_cancel, circleBot_mobBdBotU him']

/-- Pinched boundary circle embedding `Circle → MobiusBand`. -/
noncomputable def pinchMobBd {δ : Circle → ℝ}
    (hδ_cont : Continuous δ) (hδ_bd : ∀ z, 0 ≤ δ z ∧ δ z ≤ 1 / 4) (z : Circle) : MobiusBand :=
  (pinchMobHomeo hδ_cont hδ_bd (mobBd z)).val

theorem isEmbedding_pinchMobBd {δ : Circle → ℝ}
    (hδ_cont : Continuous δ) (hδ_bd : ∀ z, 0 ≤ δ z ∧ δ z ≤ 1 / 4) :
    IsEmbedding (pinchMobBd hδ_cont hδ_bd) :=
  IsEmbedding.subtypeVal.comp ((pinchMobHomeo hδ_cont hδ_bd).isEmbedding.comp isEmbedding_mobBd)

theorem pinchMobBd_eq_mobBd_of_eq_zero {δ : Circle → ℝ}
    (hδ_cont : Continuous δ) (hδ_bd : ∀ z, 0 ≤ δ z ∧ δ z ≤ 1 / 4)
    {z : Circle} (hz0 : δ z = 0) :
    pinchMobBd hδ_cont hδ_bd z = mobBd z := by
  by_cases him : 0 ≤ (z : ℂ).im
  · dsimp [pinchMobBd]
    rw [mobBd_of_im_nonneg him]
    change Quotient.mk Surface.mobiusSetoid (pinchMobPair δ (mobBdTopU z, 0)) =
      Quotient.mk Surface.mobiusSetoid (mobBdTopU z, 0)
    congr 1
    refine Prod.ext rfl (Subtype.ext ?_)
    rw [pinchMobPair_snd_coe hδ_bd, circleTop_mobBdTopU him, hz0]
    simp
  · have him' : (z : ℂ).im ≤ 0 := (lt_of_not_ge him).le
    dsimp [pinchMobBd]
    rw [mobBd_of_im_nonpos him']
    change Quotient.mk Surface.mobiusSetoid (pinchMobPair δ (mobBdBotU z, 1)) =
      Quotient.mk Surface.mobiusSetoid (mobBdBotU z, 1)
    congr 1
    refine Prod.ext rfl (Subtype.ext ?_)
    rw [pinchMobPair_snd_coe hδ_bd, circleBot_mobBdBotU him', hz0]
    simp

theorem range_pinchMobBd {δ : Circle → ℝ}
    (hδ_cont : Continuous δ) (hδ_bd : ∀ z, 0 ≤ δ z ∧ δ z ≤ 1 / 4) :
    range (pinchMobBd hδ_cont hδ_bd) =
      Quotient.mk Surface.mobiusSetoid '' mobCuffPairSet δ := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    by_cases him : 0 ≤ (z : ℂ).im
    · dsimp [pinchMobBd]
      rw [mobBd_of_im_nonneg him]
      refine ⟨pinchMobPair δ (mobBdTopU z, 0), .inl ?_, rfl⟩
      change ((pinchMobPair δ (mobBdTopU z, 0)).2 : ℝ) = δ (circleTop (mobBdTopU z))
      rw [pinchMobPair_snd_coe hδ_bd]
      simp
    · have him' : (z : ℂ).im ≤ 0 := (lt_of_not_ge him).le
      dsimp [pinchMobBd]
      rw [mobBd_of_im_nonpos him']
      refine ⟨pinchMobPair δ (mobBdBotU z, 1), .inr ?_, rfl⟩
      change ((pinchMobPair δ (mobBdBotU z, 1)).2 : ℝ) = 1 - δ (circleBot (mobBdBotU z))
      rw [pinchMobPair_snd_coe hδ_bd]
      simp [Icc.coe_one]
      ring
  · rintro ⟨⟨u, v⟩, hp, rfl⟩
    rcases hp with hp1 | hp2
    · refine ⟨circleTop u, ?_⟩
      dsimp [pinchMobBd]
      rw [mobBd_circleTop]
      change Quotient.mk Surface.mobiusSetoid (pinchMobPair δ (u, 0)) =
        Quotient.mk Surface.mobiusSetoid (u, v)
      congr 1
      refine Prod.ext rfl (Subtype.ext ?_)
      rw [pinchMobPair_snd_coe hδ_bd]
      simp only [Icc.coe_zero, zero_mul, add_zero]
      exact (show (v : ℝ) = δ (circleTop u) from hp1).symm
    · refine ⟨circleBot u, ?_⟩
      dsimp [pinchMobBd]
      rw [mobBd_circleBot]
      change Quotient.mk Surface.mobiusSetoid (pinchMobPair δ (u, 1)) =
        Quotient.mk Surface.mobiusSetoid (u, v)
      congr 1
      refine Prod.ext rfl (Subtype.ext ?_)
      rw [pinchMobPair_snd_coe hδ_bd]
      simp only [Icc.coe_one, one_mul]
      linarith [show (v : ℝ) = 1 - δ (circleBot u) from hp2]

theorem collarCoordsInv_zero (z : Circle) :
    collarCoordsInv (0, z) = mobBd z := by
  dsimp [collarCoordsInv]
  split_ifs with him
  · rw [mobBd_of_im_nonneg him]
    have h0 : projIcc 0 1 zero_le_one (0 : ℝ) = 0 :=
      projIcc_of_mem zero_le_one unitInterval.zero_mem
    rw [h0]
  · have him' : (z : ℂ).im ≤ 0 := (lt_of_not_ge him).le
    rw [mobBd_of_im_nonpos him', sub_zero]
    have h1 : projIcc 0 1 zero_le_one (1 : ℝ) = 1 :=
      projIcc_of_mem zero_le_one unitInterval.one_mem
    rw [h1]

theorem mem_bd_iff_collarCoords_fst_eq_zero {δ : Circle → ℝ}
    (hδ_bd : ∀ z, 0 ≤ δ z ∧ δ z ≤ 1 / 4)
    {y : MobiusBand} (hy : y ∈ Quotient.mk Surface.mobiusSetoid '' mobCollarPairSet δ) :
    y ∈ bd MobiusBand ↔ (collarCoords y).1 = 0 := by
  constructor
  · intro hbd
    rw [bd_mobiusBand] at hbd
    obtain ⟨z, rfl⟩ := hbd
    rw [collarCoords_mobBd]
  · intro h0
    have hpair : collarCoords y = (0, (collarCoords y).2) := Prod.ext h0 rfl
    have hy_eq : y = mobBd (collarCoords y).2 := by
      rw [← collarCoordsInv_zero, ← hpair, collarCoordsInv_collarCoords hδ_bd hy]
    rw [hy_eq, bd_mobiusBand]
    exact ⟨(collarCoords y).2, rfl⟩

/-- Map from `GluedSpace hb_inj` to `S` that equals the inclusion on `S₁` and maps `MobiusBand`
via `cMap ∘ collarCoords`. -/
noncomputable def crosscapPinchRetract {S : Type w} [TopologicalSpace S] {Λ : Set S}
    (hΛ_open : IsOpen Λ) (g : Circle ≃ₜ ↥(subBd Λ))
    (hb_inj : Function.Injective (crosscapGlueMap hΛ_open g))
    (cMap : ℝ × Circle → S)
    (hcMap_zero : ∀ z : Circle, cMap (0, z) = (g z).val) :
    GluedSpace hb_inj → S :=
  Quotient.lift
    (fun a => match a with
      | .inl x => x.val
      | .inr y => cMap (collarCoords y.down))
    (by
      have hagree : ∀ z : ↥(bd MobiusBand),
          (crosscapGlueMap hΛ_open g z).val = cMap (collarCoords z.val) := by
        intro z
        let w := mobBdHomeo.symm z
        have hz : z.val = mobBd w := congrArg Subtype.val (mobBdHomeo.apply_symm_apply z).symm
        have h1 : (crosscapGlueMap hΛ_open g z).val = (g w).val := rfl
        rw [h1, hz, collarCoords_mobBd, hcMap_zero]
      rintro a a' (rfl | ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩)
      · rfl
      · exact hagree z
      · exact (hagree z).symm)

@[simp]
theorem crosscapPinchRetract_inl {S : Type w} [TopologicalSpace S] {Λ : Set S}
    (hΛ_open : IsOpen Λ) (g : Circle ≃ₜ ↥(subBd Λ))
    (hb_inj : Function.Injective (crosscapGlueMap hΛ_open g))
    (cMap : ℝ × Circle → S)
    (hcMap_zero : ∀ z : Circle, cMap (0, z) = (g z).val)
    (x : ↥(univ \ Λ : Set S)) :
    crosscapPinchRetract hΛ_open g hb_inj cMap hcMap_zero (GluedSpace.inl hb_inj x) = x.val := rfl

@[simp]
theorem crosscapPinchRetract_inr {S : Type w} [TopologicalSpace S] {Λ : Set S}
    (hΛ_open : IsOpen Λ) (g : Circle ≃ₜ ↥(subBd Λ))
    (hb_inj : Function.Injective (crosscapGlueMap hΛ_open g))
    (cMap : ℝ × Circle → S)
    (hcMap_zero : ∀ z : Circle, cMap (0, z) = (g z).val)
    (y : MobiusBand) :
    crosscapPinchRetract hΛ_open g hb_inj cMap hcMap_zero (GluedSpace.inr hb_inj y) =
      cMap (collarCoords y) := rfl

/-- The pinched crosscap split on `GluedSpace hb_inj` touching `subBd Λ` only at `g '' W_pts`. -/
theorem exists_pinched_crosscapSplit {S : Type w} [TopologicalSpace S] [T2Space S]
    [ConnectedSpace S] (hS : IsClosedSurface S) {Λ : Set S}
    (hΛ_open : IsOpen Λ) (hΛ : IsOpenDisc Λ)
    (hCD : IsClosedDisc (closure Λ))
    (hdiscBd : discBd (closure Λ) = subBd Λ)
    (hOArc : IsOArc (subBd Λ))
    (hout : ∀ x ∈ closure Λ \ Λ, x ∈ closure (closure Λ)ᶜ)
    (g : Circle ≃ₜ ↥(subBd Λ))
    (hb_inj : Function.Injective (crosscapGlueMap hΛ_open g))
    {W_pts : Set Circle} (hW_cl : IsClosed W_pts) (hW_ne : W_pts.Nonempty) :
    let S' := GluedSpace hb_inj
    let S₁ : Set S' := range (GluedSpace.inl hb_inj)
    let CollarInt : Set S' :=
      GluedSpace.inr hb_inj ''
        {y : MobiusBand | y ∉ bd MobiusBand ∧ (collarCoords y).1 ≤ 1 / 4 ∧
            (collarCoords y).2 ∉ W_pts}
    ∃ (C_XII : Fin 1 → Set S') (P₁_XII P₂_XII : Set S') (ι_XII : ↥P₁_XII → S)
      (D : Fin 1 → Set S) (f_XII : S' → S) (f_C0 : Circle ≃ₜ ↥(C_XII 0)),
      GM12.IsCrosscapSplit C_XII P₁_XII P₂_XII ι_XII D ∧
      S₁ ⊆ P₁_XII ∧
      (∀ y : ↥(univ \ Λ : Set S), f_XII (GluedSpace.inl hb_inj y) = y.val) ∧
      (∀ x : ↥P₁_XII, ι_XII x = f_XII x.val) ∧
      IsClosedEmbedding ι_XII ∧
      D 0 ⊆ Λ ∧
      closure (D 0) ⊆ closure Λ ∧
      P₁_XII \ S₁ ⊆ CollarInt ∧
      GluedSpace.inr hb_inj '' (mobBd '' W_pts) ⊆ C_XII 0 ∧
      C_XII 0 \ (GluedSpace.inr hb_inj '' (mobBd '' W_pts)) ⊆ CollarInt ∧
      (∀ u : unitInterval, circleTop u ∈ W_pts → circleBot u ∈ W_pts →
        GluedSpace.inr hb_inj '' (Quotient.mk Surface.mobiusSetoid '' ({u} ×ˢ univ)) ⊆ P₂_XII) ∧
      (∀ z ∈ W_pts, (f_C0 z).val = GluedSpace.inr hb_inj (mobBd z)) := by
  have : CompactSpace S := hS.1
  have hX_closed : IsClosed (univ \ Λ : Set S) := isClosed_univ.sdiff hΛ_open
  have : CompactSpace ↥(univ \ Λ : Set S) := isCompact_iff_compactSpace.mp hX_closed.isCompact
  obtain ⟨m_mob⟩ := nonempty_mob_homeo
  have hMob_surf : IsSurface MobiusBand := isSurface_of_homeo m_mob (isSurface_model 0 1 1).1
  have : CompactSpace MobiusBand := hMob_surf.1
  have : T2Space MobiusBand := hMob_surf.2.1
  let b := crosscapGlueMap hΛ_open g
  have hb_cont := continuous_crosscapGlueMap hΛ_open g
  have hb_range := range_crosscapGlueMap hS hΛ_open hOArc hout g
  have : T2Space (GluedSpace hb_inj) := GluedSpace.t2Space (isClosed_bd MobiusBand) hb_cont hb_inj
  obtain ⟨hS', hConn', _, _, hS₂_surf, hU_eq, _, _⟩ :=
    isClosedSurface_of_crosscap_glue hS hΛ hOArc hout hb_cont hb_inj hb_range
  obtain ⟨δ, D₀, cMap, hδ_cont, hδ_bd, hδ_zero, hD₀_open, hD₀_sub, hCD_D₀, hsubBd_D₀_eq,
    hOArc_D₀, hout_D₀, _, _, _, hcMap_cont, hcMap_inj, hcMap_zero, hcMap_collar, hcMap_bd, _⟩ :=
    exists_pinched_subdisc_of_region hS hΛ_open hCD hdiscBd hout g hW_cl hW_ne
  have hcl_D₀_sub : closure D₀ ⊆ closure Λ := closure_mono hD₀_sub
  have hD₀_disc : IsOpenDisc D₀ :=
    isOpenDisc_of_isClosedDisc_closure hS hD₀_open hCD_D₀ hout_D₀
  let S' := GluedSpace hb_inj
  let S₁ : Set S' := range (GluedSpace.inl hb_inj)
  let S₂ : Set S' := range (GluedSpace.inr hb_inj)
  let CollarInt : Set S' :=
    GluedSpace.inr hb_inj ''
      {y : MobiusBand | y ∉ bd MobiusBand ∧ (collarCoords y).1 ≤ 1 / 4 ∧ (collarCoords y).2 ∉ W_pts}
  have hinl_emb : IsClosedEmbedding (GluedSpace.inl hb_inj) :=
    (GluedSpace.continuous_inl hb_inj).isClosedEmbedding (GluedSpace.inl_injective hb_inj)
  have hinr_emb : IsClosedEmbedding (GluedSpace.inr hb_inj) :=
    (GluedSpace.continuous_inr hb_inj).isClosedEmbedding (GluedSpace.inr_injective hb_inj)
  let e₁ : ↥(univ \ Λ : Set S) ≃ₜ ↥S₁ := hinl_emb.isEmbedding.toHomeomorph
  let e₂ : MobiusBand ≃ₜ ↥S₂ := hinr_emb.isEmbedding.toHomeomorph
  let A_col : Set MobiusBand := Quotient.mk Surface.mobiusSetoid '' mobCollarPairSet δ
  let A_mid : Set MobiusBand := Quotient.mk Surface.mobiusSetoid '' mobPinchPairSet δ
  let A_cuff : Set MobiusBand := Quotient.mk Surface.mobiusSetoid '' mobCuffPairSet δ
  have hQ_col_cl : IsClosed (mobCollarPairSet δ) := by
    have := continuous_circleTop
    have := continuous_circleBot
    rw [show mobCollarPairSet δ =
      {p : unitInterval × unitInterval | (p.2 : ℝ) ≤ δ (circleTop p.1)} ∪
      {p : unitInterval × unitInterval | 1 - δ (circleBot p.1) ≤ (p.2 : ℝ)} from rfl]
    refine IsClosed.union ?_ ?_
    · refine isClosed_le (continuous_subtypeVal.comp continuous_snd) ?_
      fun_prop
    · refine isClosed_le ?_ (continuous_subtypeVal.comp continuous_snd)
      fun_prop
  have hQ_mid_cl : IsClosed (mobPinchPairSet δ) := by
    have := continuous_circleTop
    have := continuous_circleBot
    rw [show mobPinchPairSet δ =
      {p : unitInterval × unitInterval | δ (circleTop p.1) ≤ (p.2 : ℝ)} ∩
      {p : unitInterval × unitInterval | (p.2 : ℝ) ≤ 1 - δ (circleBot p.1)} from rfl]
    refine IsClosed.inter ?_ ?_
    · refine isClosed_le ?_ (continuous_subtypeVal.comp continuous_snd)
      fun_prop
    · refine isClosed_le (continuous_subtypeVal.comp continuous_snd) ?_
      fun_prop
  have hA_col_cl : IsClosed A_col :=
    (hQ_col_cl.isCompact.image continuous_quotient_mk').isClosed
  have hA_mid_cl : IsClosed A_mid :=
    (hQ_mid_cl.isCompact.image continuous_quotient_mk').isClosed
  let C_col : Set S' := GluedSpace.inr hb_inj '' A_col
  let P₁_XII : Set S' := S₁ ∪ C_col
  let P₂_XII : Set S' := GluedSpace.inr hb_inj '' A_mid
  let C_XII : Fin 1 → Set S' := ![GluedSpace.inr hb_inj '' A_cuff]
  let f_XII : S' → S := crosscapPinchRetract hΛ_open g hb_inj cMap hcMap_zero
  have hf_inl : ∀ y, f_XII (GluedSpace.inl hb_inj y) = y.val := fun _ => rfl
  have hf_inr : ∀ y, f_XII (GluedSpace.inr hb_inj y) = cMap (collarCoords y) := fun _ => rfl
  let ι_XII : ↥P₁_XII → S := fun x => f_XII x.val
  have hS₁_cl : IsClosed S₁ := hinl_emb.isClosed_range
  have hC_col_cl : IsClosed C_col := hinr_emb.isClosedMap _ hA_col_cl
  have hP₁_cl : IsClosed P₁_XII := hS₁_cl.union hC_col_cl
  have : CompactSpace ↥P₁_XII := isCompact_iff_compactSpace.mp hP₁_cl.isCompact
  have hf_S₁_cont : ContinuousOn f_XII S₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcongr : S₁.domRestrict f_XII = fun x : ↥S₁ => (e₁.symm x).val := by
      ext x
      have hx : x.val = GluedSpace.inl hb_inj (e₁.symm x) := by
        change (x : S₁).val = (e₁ (e₁.symm x)).val
        rw [e₁.apply_symm_apply]
      change f_XII x.val = (e₁.symm x).val
      rw [hx, hf_inl]
    rw [hcongr]
    exact continuous_subtypeVal.comp e₁.symm.continuous
  have hf_col_cont : ContinuousOn f_XII C_col := by
    have hsub : C_col ⊆ S₂ := image_subset_range _ _
    rw [continuousOn_iff_continuous_domRestrict]
    have hcongr : C_col.domRestrict f_XII =
        fun x : ↥C_col => cMap (collarCoords (e₂.symm ⟨x.val, hsub x.property⟩)) := by
      ext ⟨_, ⟨y, hy, rfl⟩⟩
      have hmem2 : GluedSpace.inr hb_inj y ∈ S₂ := ⟨y, rfl⟩
      have he₂_y : e₂.symm ⟨GluedSpace.inr hb_inj y, hmem2⟩ = y := e₂.symm_apply_apply y
      change f_XII (GluedSpace.inr hb_inj y) =
        cMap (collarCoords (e₂.symm ⟨GluedSpace.inr hb_inj y, hmem2⟩))
      rw [he₂_y, hf_inr]
    rw [hcongr]
    refine hcMap_cont.comp ?_
    have hcc := continuousOn_iff_continuous_domRestrict.mp (continuousOn_collarCoords hδ_cont hδ_bd)
    let g_col : ↥C_col → ↥A_col := fun x =>
      ⟨e₂.symm ⟨x.val, hsub x.property⟩, by
        obtain ⟨y, hy, heq⟩ := x.property
        have hmem2 : GluedSpace.inr hb_inj y ∈ S₂ := ⟨y, rfl⟩
        have hx_eq : (⟨x.val, hsub x.property⟩ : ↥S₂) = ⟨GluedSpace.inr hb_inj y, hmem2⟩ :=
          Subtype.ext heq.symm
        have he₂_y : e₂.symm ⟨GluedSpace.inr hb_inj y, hmem2⟩ = y := e₂.symm_apply_apply y
        rw [hx_eq, he₂_y]
        exact hy⟩
    have hg_col_cont : Continuous g_col :=
      Continuous.subtype_mk (e₂.symm.continuous.comp (Continuous.subtype_mk continuous_subtypeVal
          _)) _
    exact hcc.comp hg_col_cont
  have hf_P₁_cont : ContinuousOn f_XII P₁_XII :=
    hf_S₁_cont.union_of_isClosed hf_col_cont hS₁_cl hC_col_cl
  have hι_XII_cont : Continuous ι_XII := continuousOn_iff_continuous_domRestrict.mp hf_P₁_cont
  have hf_img_S₁ : f_XII '' S₁ = univ \ Λ := by
    ext y
    exact ⟨by rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact x.property,
      fun hy => ⟨GluedSpace.inl hb_inj ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩⟩
  have hf_img_col : f_XII '' C_col = closure Λ \ D₀ := by
    change f_XII '' (GluedSpace.inr hb_inj '' A_col) = closure Λ \ D₀
    rw [← image_comp]
    have hcomp : f_XII ∘ GluedSpace.inr hb_inj = cMap ∘ collarCoords := rfl
    rw [hcomp, image_comp, image_collarCoords_collar hδ_bd, hcMap_collar]
  have hf_img_C0 : f_XII '' (C_XII 0) = subBd D₀ := by
    change f_XII '' (GluedSpace.inr hb_inj '' A_cuff) = subBd D₀
    rw [← image_comp]
    have hcomp : f_XII ∘ GluedSpace.inr hb_inj = cMap ∘ collarCoords := rfl
    rw [hcomp, image_comp, image_collarCoords_cuff hδ_bd, hcMap_bd]
  have hf_img_P₁ : f_XII '' P₁_XII = (univ \ Λ) ∪ (closure Λ \ D₀) := by
    change f_XII '' (S₁ ∪ C_col) = _
    rw [image_union, hf_img_S₁, hf_img_col]
  have hf_img_P₁_compl : f_XII '' P₁_XII = univ \ D₀ := by
    rw [hf_img_P₁]
    ext y
    constructor
    · rintro (hy | hy)
      · exact ⟨mem_univ _, fun h => hy.2 (hD₀_sub h)⟩
      · exact ⟨mem_univ _, hy.2⟩
    · rintro ⟨_, hy⟩
      by_cases hyΛ : y ∈ Λ
      · exact .inr ⟨subset_closure hyΛ, hy⟩
      · exact .inl ⟨mem_univ _, hyΛ⟩
  have hcol_interior : ∀ y ∈ A_col, y ∉ bd MobiusBand → f_XII (GluedSpace.inr hb_inj y) ∈ Λ := by
    intro y hy hy_not_bd
    have hmem_col : f_XII (GluedSpace.inr hb_inj y) ∈ closure Λ \ D₀ := by
      rw [← hf_img_col]
      exact ⟨GluedSpace.inr hb_inj y, ⟨y, hy, rfl⟩, rfl⟩
    by_contra hnot_Λ
    have hbd : f_XII (GluedSpace.inr hb_inj y) ∈ subBd Λ := by
      rw [subBd_eq_frontier, hΛ_open.frontier_eq]
      exact ⟨hmem_col.1, hnot_Λ⟩
    let z := g.symm ⟨f_XII (GluedSpace.inr hb_inj y), hbd⟩
    have hcz : cMap (0, z) = cMap (collarCoords y) := by
      rw [hcMap_zero z, ← hf_inr y]
      exact congrArg Subtype.val (g.apply_symm_apply ⟨f_XII (GluedSpace.inr hb_inj y), hbd⟩)
    have hcy_mem : collarCoords y ∈ {q : ℝ × Circle | 0 ≤ q.1 ∧ q.1 ≤ δ q.2} := by
      rw [← image_collarCoords_collar hδ_bd]
      exact mem_image_of_mem collarCoords hy
    have hinj := hcMap_inj ⟨le_rfl, (hδ_bd z).1⟩ hcy_mem hcz
    have h0 : (collarCoords y).1 = 0 := (congrArg Prod.fst hinj).symm
    exact hy_not_bd ((mem_bd_iff_collarCoords_fst_eq_zero hδ_bd hy).mpr h0)
  have hf_mem_S₁_of_compl : ∀ x ∈ P₁_XII, f_XII x ∈ univ \ Λ → x ∈ S₁ := by
    rintro x (hx | ⟨y, hy, rfl⟩) hfx
    · exact hx
    · by_cases hy_bd : y ∈ bd MobiusBand
      · exact ⟨b ⟨y, hy_bd⟩, (GluedSpace.inl_eq_inr hb_inj).mpr ⟨hy_bd, rfl⟩⟩
      · exact (hfx.2 (hcol_interior y hy hy_bd)).elim
  have hι_XII_inj : Function.Injective ι_XII := by
    intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hfx
    apply Subtype.ext
    dsimp [ι_XII] at hfx
    have hcol_inj : Set.InjOn f_XII C_col := by
      rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ heq
      rw [hf_inr y₁, hf_inr y₂] at heq
      have hcy₁ : collarCoords y₁ ∈ {q : ℝ × Circle | 0 ≤ q.1 ∧ q.1 ≤ δ q.2} := by
        rw [← image_collarCoords_collar hδ_bd]; exact mem_image_of_mem collarCoords hy₁
      have hcy₂ : collarCoords y₂ ∈ {q : ℝ × Circle | 0 ≤ q.1 ∧ q.1 ≤ δ q.2} := by
        rw [← image_collarCoords_collar hδ_bd]; exact mem_image_of_mem collarCoords hy₂
      have hp := hcMap_inj hcy₁ hcy₂ heq
      have hy_eq : y₁ = y₂ := injOn_collarCoords hδ_bd hy₁ hy₂ hp
      rw [hy_eq]
    by_cases hfx_compl : f_XII x₁ ∈ univ \ Λ
    · obtain ⟨y₁, rfl⟩ := hf_mem_S₁_of_compl x₁ hx₁ hfx_compl
      obtain ⟨y₂, rfl⟩ := hf_mem_S₁_of_compl x₂ hx₂ (hfx ▸ hfx_compl)
      exact congrArg (GluedSpace.inl hb_inj) (Subtype.ext hfx)
    · have h_in_Λ : f_XII x₁ ∈ Λ := by
        by_contra hnot
        exact hfx_compl ⟨mem_univ _, hnot⟩
      have hx₁_col : x₁ ∈ C_col := by
        rcases hx₁ with ⟨y, rfl⟩ | hx₁_col
        · exact (y.property.2 h_in_Λ).elim
        · exact hx₁_col
      have hx₂_col : x₂ ∈ C_col := by
        have h_in_Λ' : f_XII x₂ ∈ Λ := hfx ▸ h_in_Λ
        rcases hx₂ with ⟨y, rfl⟩ | hx₂_col
        · exact (y.property.2 h_in_Λ').elim
        · exact hx₂_col
      exact hcol_inj hx₁_col hx₂_col hfx
  have hι_XII_emb : IsClosedEmbedding ι_XII := hι_XII_cont.isClosedEmbedding hι_XII_inj
  have hι_XII_range : range ι_XII = univ \ D₀ := by
    rw [← hf_img_P₁_compl]
    ext y
    exact ⟨by rintro ⟨x, rfl⟩; exact ⟨x.val, x.property, rfl⟩,
      by rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩⟩
  let e_P₁ : ↥P₁_XII ≃ₜ ↥(univ \ D₀ : Set S) :=
    hι_XII_emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hι_XII_range)
  obtain ⟨hXD_surf, _, hXD_bd, _⟩ := compl_open_isSurface hS hD₀_open hOArc_D₀ hout_D₀
  have hP₁_surf : IsSurface ↥P₁_XII := isSurface_of_homeo e_P₁.symm hXD_surf
  let e_pinch := pinchMobHomeo hδ_cont hδ_bd
  let j_P₂ : MobiusBand → S' := fun p => GluedSpace.inr hb_inj (e_pinch p).val
  have hj_P₂_emb : IsClosedEmbedding j_P₂ :=
    hinr_emb.comp (hA_mid_cl.isClosedEmbedding_subtypeVal.comp e_pinch.isClosedEmbedding)
  have hj_P₂_range : range j_P₂ = P₂_XII := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(e_pinch p).val, (e_pinch p).property, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨e_pinch.symm ⟨q, hq⟩, by dsimp [j_P₂]; rw [e_pinch.apply_symm_apply]⟩
  let e_P₂ : MobiusBand ≃ₜ ↥P₂_XII :=
    hj_P₂_emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hj_P₂_range)
  have hP₂_surf : IsSurface ↥P₂_XII := isSurface_of_homeo e_P₂ hMob_surf
  let c0_map : Circle → S' := fun z => GluedSpace.inr hb_inj (pinchMobBd hδ_cont hδ_bd z)
  have hc0_emb : IsEmbedding c0_map :=
    hinr_emb.isEmbedding.comp (isEmbedding_pinchMobBd hδ_cont hδ_bd)
  have hc0_range : range c0_map = C_XII 0 := by
    change range (GluedSpace.inr hb_inj ∘ pinchMobBd hδ_cont hδ_bd) =
      GluedSpace.inr hb_inj '' A_cuff
    rw [range_comp, range_pinchMobBd hδ_cont hδ_bd]
  let f_C0 : Circle ≃ₜ ↥(C_XII 0) :=
    hc0_emb.toHomeomorph.trans (Homeomorph.setCongr hc0_range)
  have hj_P₂_cuff : j_P₂ '' bd MobiusBand = C_XII 0 := by
    rw [bd_mobiusBand, ← range_comp]
    exact hc0_range
  have hiUnion1 : ∀ {α : Type w} (F : Fin 1 → Set α), (⋃ i : Fin 1, F i) = F 0 := by
    intro α F; ext x; simp
  have hbd_P₂ : Subtype.val '' bd ↥P₂_XII = ⋃ i : Fin 1, C_XII i := by
    rw [hiUnion1 C_XII, ← hj_P₂_cuff, ← image_bd_homeomorph e_P₂, image_image]
    rfl
  have hC0_sub_P₁ : C_XII 0 ⊆ P₁_XII := by
    rintro _ ⟨y, ⟨p, hp, rfl⟩, rfl⟩
    refine .inr ⟨Quotient.mk Surface.mobiusSetoid p, ⟨p, ?_, rfl⟩, rfl⟩
    rcases hp with hp1 | hp2
    · exact .inl (le_of_eq hp1)
    · exact .inr (le_of_eq hp2.symm)
  have hP12_union : P₁_XII ∪ P₂_XII = univ := by
    ext x
    refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
    obtain hx1 | ⟨y, rfl⟩ : x ∈ S₁ ∪ S₂ := hU_eq.symm ▸ mem_univ x
    · exact .inl (.inl hx1)
    · obtain ⟨⟨u, v⟩, rfl⟩ := Quotient.exists_rep y
      by_cases h1 : (v : ℝ) ≤ δ (circleTop u)
      · exact .inl (.inr ⟨_, ⟨(u, v), .inl h1, rfl⟩, rfl⟩)
      · by_cases h2 : 1 - δ (circleBot u) ≤ (v : ℝ)
        · exact .inl (.inr ⟨_, ⟨(u, v), .inr h2, rfl⟩, rfl⟩)
        · exact .inr ⟨_, ⟨(u, v), ⟨le_of_not_ge h1, le_of_not_ge h2⟩, rfl⟩, rfl⟩
  have hP12_inter : P₁_XII ∩ P₂_XII = ⋃ i : Fin 1, C_XII i := by
    rw [hiUnion1 C_XII]
    ext x
    constructor
    · rintro ⟨hx1, ⟨y, ⟨p, hp_mid, rfl⟩, rfl⟩⟩
      rcases hx1 with ⟨w, hw_eq⟩ | ⟨y₁, hy₁, he₁⟩
      · obtain ⟨hy_bd, _⟩ := (GluedSpace.inl_eq_inr hb_inj).mp hw_eq
        have hp_bd : (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 := by
          rcases eq_or_lt_of_le p.2.property.1 with h0 | h0
          · exact .inl h0.symm
          · rcases eq_or_lt_of_le p.2.property.2 with h1 | h1
            · exact .inr h1
            · exact (hy_bd (mobius_interior h0 h1)).elim
        refine ⟨Quotient.mk Surface.mobiusSetoid p, ⟨p, ?_, rfl⟩, rfl⟩
        rcases hp_bd with hp0' | hp1'
        · left
          linarith [hp0', hp_mid.1, (hδ_bd (circleTop p.1)).1]
        · right
          linarith [hp1', hp_mid.2, (hδ_bd (circleBot p.1)).1]
      · obtain rfl := GluedSpace.inr_injective hb_inj he₁
        obtain ⟨q, hq_col, hqp⟩ := hy₁
        have hp_col : p ∈ mobCollarPairSet δ :=
          mobCollarPairSet_saturated δ (Quotient.exact hqp) hq_col
        refine ⟨Quotient.mk Surface.mobiusSetoid p, ⟨p, ?_, rfl⟩, rfl⟩
        rcases hp_col with hp1 | hp2
        · exact .inl (le_antisymm hp1 hp_mid.1)
        · exact .inr (le_antisymm hp_mid.2 hp2)
    · rintro ⟨y, ⟨p, hp_cuff, rfl⟩, rfl⟩
      refine ⟨hC0_sub_P₁ ⟨_, ⟨p, hp_cuff, rfl⟩, rfl⟩, ⟨_, ⟨p, ?_, rfl⟩, rfl⟩⟩
      rcases hp_cuff with hp1 | hp2
      · exact ⟨le_of_eq hp1.symm,
          by linarith [show (p.2 : ℝ) = δ (circleTop p.1) from hp1,
            (hδ_bd (circleTop p.1)).2, (hδ_bd (circleBot p.1)).2]⟩
      · exact ⟨by linarith [show (p.2 : ℝ) = 1 - δ (circleBot p.1) from hp2,
            (hδ_bd (circleTop p.1)).2, (hδ_bd (circleBot p.1)).2],
          le_of_eq hp2⟩
  have hf_injOn_P₁ : Set.InjOn f_XII P₁_XII :=
    fun x₁ hx₁ x₂ hx₂ h => congrArg Subtype.val (@hι_XII_inj ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h)
  have hbd_P₁ : Subtype.val '' bd ↥P₁_XII = ⋃ i : Fin 1, C_XII i := by
    rw [hiUnion1 C_XII]
    have hsub1 : Subtype.val '' bd ↥P₁_XII ⊆ P₁_XII := by
      rintro _ ⟨x, _, rfl⟩; exact x.property
    refine (hf_injOn_P₁.image_eq_image_iff hsub1 hC0_sub_P₁).mp ?_
    rw [hf_img_C0]
    have hbd_e : e_P₁ '' bd ↥P₁_XII = bd ↥(univ \ D₀ : Set S) := image_bd_homeomorph e_P₁
    calc f_XII '' (Subtype.val '' bd ↥P₁_XII)
      _ = Subtype.val '' (e_P₁ '' bd ↥P₁_XII) := by
        rw [← image_comp, ← image_comp]; rfl
      _ = Subtype.val '' bd ↥(univ \ D₀ : Set S) := by rw [hbd_e]
      _ = subBd D₀ := by
        rw [hXD_bd, Subtype.image_preimage_coe]
        refine inter_eq_right.mpr ?_
        rw [subBd_eq_frontier, hD₀_open.frontier_eq]
        exact fun x hx => ⟨mem_univ _, hx.2⟩
  refine ⟨C_XII, P₁_XII, P₂_XII, ι_XII, ![D₀], f_XII, f_C0,
    ⟨?_, inferInstance, ⟨e_P₂.symm.trans mobiusSetoidHomeo⟩⟩,
    subset_union_left, fun _ => rfl, fun _ => rfl, hι_XII_emb, hD₀_sub, hcl_D₀_sub,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine
      { surface := ⟨hS', hConn'⟩
        isOArc := fun i => by
          fin_cases i
          exact ⟨f_C0⟩
        disjoint := fun i j hij => (hij (Subsingleton.elim i j)).elim
        manifold₁ := hP₁_surf
        manifold₂ := hP₂_surf
        union := hP12_union
        inter := hP12_inter
        bd₁ := hbd_P₁
        bd₂ := hbd_P₂
        surface_hat := hS
        isEmbedding := hι_XII_emb.isEmbedding
        isOpenDisc := fun i => by fin_cases i; exact hD₀_disc
        bounds := fun i => by
          fin_cases i
          change subBd D₀ = ι_XII '' (Subtype.val ⁻¹' (C_XII 0))
          rw [← hf_img_C0]
          ext y
          exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hC0_sub_P₁ hx⟩, hx, rfl⟩,
            by rintro ⟨⟨x, _⟩, hx, rfl⟩; exact ⟨x, hx, rfl⟩⟩
        disjoint_D := fun i j hij => (hij (Subsingleton.elim i j)).elim
        compl := by
          rw [hiUnion1 ![D₀], hι_XII_range]
          ext x
          simp only [mem_compl_iff, mem_sdiff, mem_univ, true_and, Matrix.cons_val_zero]
          tauto }
  · rintro x ⟨hx1 | ⟨y, hy, rfl⟩, hx_not_S₁⟩
    · exact (hx_not_S₁ hx1).elim
    · have hy_not_bd : y ∉ bd MobiusBand := fun hbd =>
        hx_not_S₁ ⟨b ⟨y, hbd⟩, (GluedSpace.inl_eq_inr hb_inj).mpr ⟨hbd, rfl⟩⟩
      have hcy : collarCoords y ∈ {q : ℝ × Circle | 0 ≤ q.1 ∧ q.1 ≤ δ q.2} := by
        rw [← image_collarCoords_collar hδ_bd]; exact mem_image_of_mem collarCoords hy
      have hy_le : (collarCoords y).1 ≤ 1 / 4 := hcy.2.trans (hδ_bd (collarCoords y).2).2
      have hyW : (collarCoords y).2 ∉ W_pts := fun hw => by
        have h0 := (hδ_zero (collarCoords y).2).mpr hw
        have hfst0 : (collarCoords y).1 = 0 := le_antisymm (h0 ▸ hcy.2) hcy.1
        exact hy_not_bd ((mem_bd_iff_collarCoords_fst_eq_zero hδ_bd hy).mpr hfst0)
      exact ⟨y, ⟨hy_not_bd, hy_le, hyW⟩, rfl⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [← pinchMobBd_eq_mobBd_of_eq_zero hδ_cont hδ_bd ((hδ_zero z).mpr hz), ← hc0_range]
    exact ⟨z, rfl⟩
  · rintro _ ⟨⟨y, hy_cuff, rfl⟩, hnot_W⟩
    have hy_col : y ∈ A_col := by
      obtain ⟨p, hp, rfl⟩ := hy_cuff
      refine ⟨p, ?_, rfl⟩
      rcases hp with hp1 | hp2
      · exact .inl (le_of_eq hp1)
      · exact .inr (le_of_eq hp2.symm)
    have hcy_eq : (collarCoords y).1 = δ (collarCoords y).2 := by
      have h : collarCoords y ∈ {q : ℝ × Circle | q.1 = δ q.2} := by
        rw [← image_collarCoords_cuff hδ_bd]; exact mem_image_of_mem collarCoords hy_cuff
      exact h
    have hy_le : (collarCoords y).1 ≤ 1 / 4 := hcy_eq ▸ (hδ_bd (collarCoords y).2).2
    have hy_not_bd : y ∉ bd MobiusBand := fun hbd => by
      have h0 : (collarCoords y).1 = 0 :=
        (mem_bd_iff_collarCoords_fst_eq_zero hδ_bd hy_col).mp hbd
      have hw : (collarCoords y).2 ∈ W_pts := (hδ_zero (collarCoords y).2).mp (hcy_eq.symm.trans h0)
      have hpair : collarCoords y = (0, (collarCoords y).2) := Prod.ext h0 rfl
      have hy_mob : y = mobBd (collarCoords y).2 := by
        rw [← collarCoordsInv_zero, ← hpair, collarCoordsInv_collarCoords hδ_bd hy_col]
      exact hnot_W ⟨mobBd (collarCoords y).2, ⟨(collarCoords y).2, hw, rfl⟩,
        congrArg (GluedSpace.inr hb_inj) hy_mob.symm⟩
    have hyW : (collarCoords y).2 ∉ W_pts := fun hw => by
      have h0 : (collarCoords y).1 = 0 := hcy_eq.trans ((hδ_zero (collarCoords y).2).mpr hw)
      exact hy_not_bd ((mem_bd_iff_collarCoords_fst_eq_zero hδ_bd hy_col).mpr h0)
    exact ⟨y, ⟨hy_not_bd, hy_le, hyW⟩, rfl⟩
  · rintro u hu_top hu_bot _ ⟨_, ⟨⟨u', v⟩, ⟨hu', _⟩, rfl⟩, rfl⟩
    have hu_eq : u = u' := hu'.symm
    subst hu_eq
    refine ⟨Quotient.mk Surface.mobiusSetoid (u, v), ⟨(u, v), ⟨?_, ?_⟩, rfl⟩, rfl⟩
    · linarith [v.property.1, (hδ_zero (circleTop u)).mpr hu_top]
    · linarith [v.property.2, (hδ_zero (circleBot u)).mpr hu_bot]
  · intro z hz
    change GluedSpace.inr hb_inj (pinchMobBd hδ_cont hδ_bd z) = GluedSpace.inr hb_inj (mobBd z)
    rw [pinchMobBd_eq_mobBd_of_eq_zero hδ_cont hδ_bd ((hδ_zero z).mpr hz)]

theorem circle_cross_eq_zero_iff (z z₀ : Circle) :
    (z : ℂ).im * (z₀ : ℂ).re - (z : ℂ).re * (z₀ : ℂ).im = 0 ↔ z = z₀ ∨ z = -z₀ := by
  have hz := circle_re_sq_add_im_sq z
  have hz₀ := circle_re_sq_add_im_sq z₀
  constructor
  · intro him
    have hre_sq : ((z : ℂ).re * (z₀ : ℂ).re + (z : ℂ).im * (z₀ : ℂ).im) ^ 2 = 1 := by
      have hid : ((z : ℂ).re * (z₀ : ℂ).re + (z : ℂ).im * (z₀ : ℂ).im) ^ 2 +
          ((z : ℂ).im * (z₀ : ℂ).re - (z : ℂ).re * (z₀ : ℂ).im) ^ 2 =
          ((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2) * ((z₀ : ℂ).re ^ 2 + (z₀ : ℂ).im ^ 2) := by ring
      nlinarith
    have hid_re : ((z : ℂ).re * (z₀ : ℂ).re + (z : ℂ).im * (z₀ : ℂ).im) * (z₀ : ℂ).re -
        ((z : ℂ).im * (z₀ : ℂ).re - (z : ℂ).re * (z₀ : ℂ).im) * (z₀ : ℂ).im =
        (z : ℂ).re * ((z₀ : ℂ).re ^ 2 + (z₀ : ℂ).im ^ 2) := by ring
    have hid_im : ((z : ℂ).re * (z₀ : ℂ).re + (z : ℂ).im * (z₀ : ℂ).im) * (z₀ : ℂ).im +
        ((z : ℂ).im * (z₀ : ℂ).re - (z : ℂ).re * (z₀ : ℂ).im) * (z₀ : ℂ).re =
        (z : ℂ).im * ((z₀ : ℂ).re ^ 2 + (z₀ : ℂ).im ^ 2) := by ring
    rcases sq_eq_one_iff.mp hre_sq with hre | hre
    · left
      apply Subtype.ext
      apply Complex.ext
      · rw [hre, him, hz₀] at hid_re; linarith
      · rw [hre, him, hz₀] at hid_im; linarith
    · right
      apply Subtype.ext
      apply Complex.ext
      · change (z : ℂ).re = - (z₀ : ℂ).re
        rw [hre, him, hz₀] at hid_re; linarith
      · change (z : ℂ).im = - (z₀ : ℂ).im
        rw [hre, him, hz₀] at hid_im; linarith
  · rintro (rfl | rfl)
    · ring
    · change (- (z₀ : ℂ).im) * (z₀ : ℂ).re - (- (z₀ : ℂ).re) * (z₀ : ℂ).im = 0
      ring

theorem not_mem_and_neg_mem_of_isPreconnected_circle {A : Set Circle}
    (hA : IsPreconnected A) {z₀ : Circle} (hz₀ : z₀ ∉ A) (hneg_z₀ : -z₀ ∉ A)
    (z : Circle) : ¬ (z ∈ A ∧ -z ∈ A) := by
  rintro ⟨hz, hneg_z⟩
  let f : Circle → ℝ := fun w => (w : ℂ).im * (z₀ : ℂ).re - (w : ℂ).re * (z₀ : ℂ).im
  have hf_cont : Continuous f := by
    dsimp [f]
    fun_prop
  let U₁ : Set Circle := {w | f w < 0}
  let U₂ : Set Circle := {w | 0 < f w}
  have hU₁ : IsOpen U₁ := isOpen_lt hf_cont continuous_const
  have hU₂ : IsOpen U₂ := isOpen_lt continuous_const hf_cont
  have hcov : A ⊆ U₁ ∪ U₂ := by
    intro w hw
    have hne0 : f w ≠ 0 := by
      intro h0
      rcases (circle_cross_eq_zero_iff w z₀).mp h0 with rfl | rfl
      · exact hz₀ hw
      · exact hneg_z₀ hw
    exact lt_or_gt_of_ne hne0
  have hf_neg : f (-z) = - f z := by
    change (- (z : ℂ).im) * (z₀ : ℂ).re - (- (z : ℂ).re) * (z₀ : ℂ).im =
      - ((z : ℂ).im * (z₀ : ℂ).re - (z : ℂ).re * (z₀ : ℂ).im)
    ring
  have h1 : (A ∩ U₁).Nonempty := by
    rcases hcov hz with hz1 | hz2
    · exact ⟨z, hz, hz1⟩
    · refine ⟨-z, hneg_z, ?_⟩
      change f (-z) < 0
      linarith [show 0 < f z from hz2]
  have h2 : (A ∩ U₂).Nonempty := by
    rcases hcov hz with hz1 | hz2
    · refine ⟨-z, hneg_z, ?_⟩
      change 0 < f (-z)
      linarith [show f z < 0 from hz1]
    · exact ⟨z, hz, hz2⟩
  obtain ⟨w, _, hw1, hw2⟩ := hA U₁ U₂ hU₁ hU₂ hcov h1 h2
  linarith [show f w < 0 from hw1, show 0 < f w from hw2]

theorem disjoint_mobVertical_of_ne {u₁ u₂ : unitInterval}
    (hu₁0 : 0 < (u₁ : ℝ)) (hu₁1 : (u₁ : ℝ) < 1) (hne : u₁ ≠ u₂) :
    Disjoint (Quotient.mk Surface.mobiusSetoid '' ({u₁} ×ˢ univ))
      (Quotient.mk Surface.mobiusSetoid '' ({u₂} ×ˢ univ)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨⟨u₁', v₁⟩, ⟨hu₁', _⟩, rfl⟩ ⟨⟨u₂', v₂⟩, ⟨hu₂', _⟩, heq⟩
  have h1 : u₁ = u₁' := hu₁'.symm
  have h2 : u₂ = u₂' := hu₂'.symm
  subst h1 h2
  rcases mobius_rel (Quotient.exact heq.symm) with h | ⟨h1, _, _⟩ | ⟨_, h2, _⟩
  · exact hne (congrArg Prod.fst h)
  · exact hu₁0.ne (congrArg Subtype.val h1).symm
  · exact hu₁1.ne (congrArg Subtype.val h2)

/-- Lifting `exists_striped_disc_in_mobiusBand` to `S₂ = range (GluedSpace.inr hb_inj)` when a
closed subset `K_sub ⊆ S₂` avoids at least one vertical line `L i₀`. -/
theorem exists_striped_disc_in_S₂_crosscap {S : Type w} [TopologicalSpace S] [T2Space S]
    (hS : IsClosedSurface S) {Λ : Set S}
    (hΛ_open : IsOpen Λ) (g : Circle ≃ₜ ↥(subBd Λ))
    (hb_inj : Function.Injective (crosscapGlueMap hΛ_open g))
    {φ : ℕ} {u_pt : Fin φ → unitInterval}
    (hu_inj : Function.Injective u_pt)
    (hu_int : ∀ i, 0 < (u_pt i : ℝ) ∧ (u_pt i : ℝ) < 1)
    {a' b' : Fin φ → GluedSpace hb_inj}
    (ha' : ∀ i, a' i = GluedSpace.inr hb_inj (Quotient.mk Surface.mobiusSetoid (u_pt i, 0)))
    (hb' : ∀ i, b' i = GluedSpace.inr hb_inj (Quotient.mk Surface.mobiusSetoid (u_pt i, 1)))
    {L : Fin φ → Set (GluedSpace hb_inj)}
    (hL : ∀ i, L i =
      GluedSpace.inr hb_inj '' (Quotient.mk Surface.mobiusSetoid '' ({u_pt i} ×ˢ univ)))
    {H_path : Fin φ → Drawing (GluedSpace hb_inj)}
    (hH_path_U : ∀ i, (H_path i).U = L i)
    {H' : Drawing (GluedSpace hb_inj)}
    (hS₂_U : range (GluedSpace.inr hb_inj) ∩ H'.U ⊆
      (range (GluedSpace.inl hb_inj) ∩ range (GluedSpace.inr hb_inj)) ∪ ⋃ i : Fin φ, L i)
    {K_sub : Set (GluedSpace hb_inj)} (hK_sub_cl : IsClosed K_sub)
    (hK_sub_S₂ : K_sub ⊆ range (GluedSpace.inr hb_inj))
    (i₀ : Fin φ) (hK_sub_disj : Disjoint K_sub (L i₀)) :
    let S₁ : Set (GluedSpace hb_inj) := range (GluedSpace.inl hb_inj)
    let S₂ : Set (GluedSpace hb_inj) := range (GluedSpace.inr hb_inj)
    ∃ D : Set (GluedSpace hb_inj),
      D ⊆ S₂ ∧
      IsClosedDisc D ∧
      K_sub ⊆ D ∧
      D ∩ (S₁ ∩ S₂) ⊆ discBd D ∧
      D ∩ H'.U ⊆ (D ∩ (S₁ ∩ S₂)) ∪ ⋃ j : {i : Fin φ // i ≠ i₀}, (H_path j.val).U ∧
      ∀ j : {i : Fin φ // i ≠ i₀},
        (H_path j.val).U ⊆ D ∧
        (H_path j.val).U ∩ discBd D = {a' j.val, b' j.val} := by
  have : CompactSpace S := hS.1
  have hX_closed : IsClosed (univ \ Λ : Set S) := isClosed_univ.sdiff hΛ_open
  have : CompactSpace ↥(univ \ Λ : Set S) := isCompact_iff_compactSpace.mp hX_closed.isCompact
  obtain ⟨m_mob⟩ := nonempty_mob_homeo
  have hMob_surf : IsSurface MobiusBand := isSurface_of_homeo m_mob (isSurface_model 0 1 1).1
  have : CompactSpace MobiusBand := hMob_surf.1
  have : T2Space MobiusBand := hMob_surf.2.1
  have hb_cont := continuous_crosscapGlueMap hΛ_open g
  have : T2Space (GluedSpace hb_inj) :=
    GluedSpace.t2Space (isClosed_bd MobiusBand) hb_cont hb_inj
  have hinr_emb : IsClosedEmbedding (GluedSpace.inr hb_inj) :=
    (GluedSpace.continuous_inr hb_inj).isClosedEmbedding (GluedSpace.inr_injective hb_inj)
  let K_all : Set MobiusBand :=
    (GluedSpace.inr hb_inj ⁻¹' K_sub) ∪
      ⋃ j : {i : Fin φ // i ≠ i₀}, Quotient.mk Surface.mobiusSetoid '' ({u_pt j.val} ×ˢ univ)
  have hK_all_cl : IsClosed K_all := by
    refine (hK_sub_cl.preimage (GluedSpace.continuous_inr hb_inj)).union ?_
    exact isClosed_iUnion_of_finite fun j =>
      ((isCompact_singleton.prod isCompact_univ).image continuous_quotient_mk').isClosed
  have hK_all_disj :
      Disjoint K_all (Quotient.mk Surface.mobiusSetoid '' ({u_pt i₀} ×ˢ univ)) := by
    refine Set.disjoint_left.mpr ?_
    rintro y (hy_sub | hy_vert) hy_i₀
    · have hy_L : GluedSpace.inr hb_inj y ∈ L i₀ := by
        rw [hL i₀]
        exact ⟨y, hy_i₀, rfl⟩
      exact Set.disjoint_left.mp hK_sub_disj hy_sub hy_L
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hy_vert
      exact Set.disjoint_left.mp
        (disjoint_mobVertical_of_ne (hu_int j.val).1 (hu_int j.val).2 (fun h => j.property
            (hu_inj h)))
        hj hy_i₀
  obtain ⟨D_mob, ⟨ψ_mob⟩, hK_sub_D_mob, hD_mob_disj, hbd_sub_D_mob, hvert_D_mob⟩ :=
    exists_striped_disc_in_mobiusBand (u_pt i₀) (hu_int i₀).1 (hu_int i₀).2 hK_all_cl hK_all_disj
  let D : Set (GluedSpace hb_inj) := GluedSpace.inr hb_inj '' D_mob
  have hD_S₂ : D ⊆ range (GluedSpace.inr hb_inj) := image_subset_range _ _
  let f_D : ↥D_mob → GluedSpace hb_inj := fun p => GluedSpace.inr hb_inj p.val
  have hf_D_emb : IsEmbedding f_D := hinr_emb.isEmbedding.comp IsEmbedding.subtypeVal
  have hf_D_range : range f_D = D := by
    ext x
    exact ⟨by rintro ⟨p, rfl⟩; exact ⟨p.val, p.property, rfl⟩,
      by rintro ⟨p, hp, rfl⟩; exact ⟨⟨p, hp⟩, rfl⟩⟩
  let e_D : ↥D_mob ≃ₜ ↥D := hf_D_emb.toHomeomorph.trans (Homeomorph.setCongr hf_D_range)
  have hD_disc : IsClosedDisc D := ⟨ψ_mob.trans e_D⟩
  have hdiscBd_D : discBd D = GluedSpace.inr hb_inj '' discBd D_mob := by
    change Subtype.val '' bd ↥D = GluedSpace.inr hb_inj '' (Subtype.val '' bd ↥D_mob)
    rw [← image_bd_homeomorph e_D, image_image, image_image]
    rfl
  refine ⟨D, hD_S₂, hD_disc, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, rfl⟩ := hK_sub_S₂ hx
    exact ⟨p, hK_sub_D_mob (.inl hx), rfl⟩
  · rintro _ ⟨⟨p, hpD, rfl⟩, ⟨y, hy_eq⟩, _⟩
    obtain ⟨hp_bd, _⟩ := (GluedSpace.inl_eq_inr hb_inj).mp hy_eq
    rw [hdiscBd_D]
    exact ⟨p, hbd_sub_D_mob ⟨hpD, hp_bd⟩, rfl⟩
  · rintro x ⟨hxD, hxU⟩
    rcases hS₂_U ⟨hD_S₂ hxD, hxU⟩ with hx12 | hxL
    · exact .inl ⟨hxD, hx12⟩
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxL
      by_cases hi : i = i₀
      · subst hi
        obtain ⟨p, hpD, rfl⟩ := hxD
        rw [hL i] at hxi
        obtain ⟨q, hq_u, hq_eq⟩ := hxi
        have hpq := GluedSpace.inr_injective hb_inj hq_eq
        subst hpq
        exact (Set.disjoint_left.mp hD_mob_disj hpD hq_u).elim
      · right
        refine mem_iUnion.mpr ⟨⟨i, hi⟩, ?_⟩
        rwa [hH_path_U i]
  · intro j
    have hsub_j : Quotient.mk Surface.mobiusSetoid '' ({u_pt j.val} ×ˢ univ) ⊆ K_all :=
      fun p hp => .inr (mem_iUnion.mpr ⟨j, hp⟩)
    obtain ⟨hj_sub, hj_bd⟩ := hvert_D_mob (u_pt j.val) (hu_int j.val).1 (hu_int j.val).2 hsub_j
    rw [hH_path_U j.val, hL j.val, hdiscBd_D, ha' j.val, hb' j.val]
    refine ⟨image_mono hj_sub, ?_⟩
    rw [← Set.image_inter (GluedSpace.inr_injective hb_inj), hj_bd, image_pair]

/-! ## 3. Proof of Graph Minors XV, (3.3) -/

/-- Model angles on `Circle` for `a_0, ..., a_{φ-1}, b_0, ..., b_{φ-1}` so that `b_i` is antipodal
to `a_i`. -/
noncomputable def crosscapModelAngle (φ k : ℕ) : ℝ :=
  if k < φ then
    (k + 1 : ℝ) / (φ + 1 : ℝ) * Real.pi
  else
    ((k - φ : ℕ) + 1 : ℝ) / (φ + 1 : ℝ) * Real.pi + Real.pi

theorem strictMono_crosscapModelAngle {φ : ℕ} (hφ : 3 ≤ φ) :
    StrictMono (crosscapModelAngle φ) := by
  intro i j hij
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : (0 : ℝ) < (φ + 1 : ℝ) := by positivity
  dsimp [crosscapModelAngle]
  split_ifs with hi hj hj
  · refine mul_lt_mul_of_pos_right ?_ hpi
    exact div_lt_div_of_pos_right (by exact_mod_cast Nat.add_lt_add_right hij 1) hden
  · have h1 : (i + 1 : ℝ) / (φ + 1 : ℝ) < 1 :=
      (div_lt_one hden).mpr (by exact_mod_cast Nat.add_lt_add_right hi 1)
    have h2 : 0 < ((j - φ : ℕ) + 1 : ℝ) / (φ + 1 : ℝ) := by positivity
    nlinarith
  · omega
  · have hlt : ((i - φ : ℕ) + 1 : ℝ) / (φ + 1 : ℝ) < ((j - φ : ℕ) + 1 : ℝ) / (φ + 1 : ℝ) := by
      refine div_lt_div_of_pos_right ?_ hden
      have hsub : i - φ < j - φ := by omega
      exact_mod_cast Nat.add_lt_add_right hsub 1
    nlinarith

theorem crosscapModelAngle_lt_add_two_pi {φ : ℕ} (hφ : 3 ≤ φ) :
    ∀ k < 2 * φ, crosscapModelAngle φ k < crosscapModelAngle φ 0 + 2 * Real.pi := by
  intro k hk
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : (0 : ℝ) < (φ + 1 : ℝ) := by positivity
  have h0_pos : 0 < crosscapModelAngle φ 0 := by
    dsimp [crosscapModelAngle]
    have h0 : 0 < φ := by omega
    simp only [h0, ↓reduceIte, Nat.cast_zero, zero_add]
    positivity
  have hlt : crosscapModelAngle φ k < 2 * Real.pi := by
    dsimp [crosscapModelAngle]
    split_ifs with hkφ
    · have h1 : (k + 1 : ℝ) / (φ + 1 : ℝ) < 1 :=
        (div_lt_one hden).mpr (by exact_mod_cast Nat.add_lt_add_right hkφ 1)
      nlinarith
    · have hsub : k - φ < φ := by omega
      have h1 : ((k - φ : ℕ) + 1 : ℝ) / (φ + 1 : ℝ) < 1 :=
        (div_lt_one hden).mpr (by exact_mod_cast Nat.add_lt_add_right hsub 1)
      nlinarith
  linarith

theorem crosscapModelAngle_add_phi {φ i : ℕ} (hi : i < φ) :
    crosscapModelAngle φ (φ + i) = crosscapModelAngle φ i + Real.pi := by
  have hnot : ¬ (φ + i < φ) := by omega
  have hsub : φ + i - φ = i := by omega
  dsimp [crosscapModelAngle]
  simp only [hi, hnot, ↓reduceIte, hsub]

theorem crosscapModelAngle_mem_Ioo_pi {φ i : ℕ} (hi : i < φ) :
    0 < crosscapModelAngle φ i ∧ crosscapModelAngle φ i < Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : (0 : ℝ) < (φ + 1 : ℝ) := by positivity
  dsimp [crosscapModelAngle]
  simp only [hi, ↓reduceIte]
  refine ⟨by positivity, ?_⟩
  have h1 : (i + 1 : ℝ) / (φ + 1 : ℝ) < 1 :=
    (div_lt_one hden).mpr (by exact_mod_cast Nat.add_lt_add_right hi 1)
  nlinarith

theorem circle_exp_add_pi (θ : ℝ) : Circle.exp (θ + Real.pi) = - Circle.exp θ := by
  apply Subtype.ext
  change (Circle.exp (θ + Real.pi) : ℂ) = - (Circle.exp θ : ℂ)
  rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
    ← Circle.coe_exp]
  ring

theorem circle_exp_im_pos_of_mem_Ioo {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    0 < (Circle.exp θ : ℂ).im := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi h0 hpi

theorem circle_exp_re_mem_Ioo_of_mem_Ioo {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    -1 < (Circle.exp θ : ℂ).re ∧ (Circle.exp θ : ℂ).re < 1 := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have h1 : Real.cos Real.pi < Real.cos θ :=
    Real.strictAntiOn_cos ⟨le_of_lt h0, le_of_lt hpi⟩ ⟨le_of_lt (h0.trans hpi), le_rfl⟩ hpi
  have h2 : Real.cos θ < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, le_of_lt (h0.trans hpi)⟩ ⟨le_of_lt h0, le_of_lt hpi⟩ h0
  rw [Real.cos_pi] at h1
  rw [Real.cos_zero] at h2
  exact ⟨h1, h2⟩

theorem mobBdBotU_neg (z : Circle) : mobBdBotU (-z) = mobBdTopU z := by
  apply Subtype.ext
  rw [mobBdBotU_coe, mobBdTopU_coe]
  change (1 + (- (z : ℂ)).re) / 2 = (1 - (z : ℂ).re) / 2
  dsimp
  ring

end PaperLib.GraphMinor.GM15
end
