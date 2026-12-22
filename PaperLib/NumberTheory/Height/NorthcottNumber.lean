/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.LinearAlgebra.Projectivization.Basic
public import TauCeti.NumberTheory.Height.ProjectiveTuple

import PaperLib.NumberTheory.Height.PolyEval

/-!
# Northcott Numbers, Ascending-Chain Liminf, and Bounded-Degree Northcott Finiteness

This file develops the general set-theoretic formalism of Northcott numbers, Northcott properties,
and Bogomolov properties for real-valued height functions on subsets of an arbitrary type, proves
the Pazuki–Technau–Widmer ascending-chain `liminf` formula for unions of Northcott sets, and
establishes the Dvornicich–Zannier bounded-degree Northcott theorem in both scalar and projective
form over subfields of algebraic extensions of `ℚ`.

## Main declarations

* `Height.heightBall`, `Height.heightZeroSet`, `Height.northcottNumber`,
  `Height.northcottNumber_eq_iInf`: strict sublevel balls `B(S, 𝔥, C)`, zero-height sets
  `Z(S, 𝔥)`, and the `ENNReal`-valued Northcott number `Nor(S, 𝔥)`.
* `Height.HasNorthcottSetProperty`, `Height.hasNorthcottSetProperty_iff_forall_pos_finite`,
  `Height.hasNorthcottSetProperty_iff_forall_finite_le`,
  `Height.hasNorthcottSetProperty_iff_northcott`: the `𝔥`-Northcott property `Nor(S, 𝔥) = ⊤` and
  its equivalences with finite open height balls, finite closed height balls, and `Northcott`.
* `Height.HasBogomolovSetProperty`, `Height.hasBogomolovSetProperty_iff_exists_pos_le`,
  `Height.HasNorthcottSetProperty.hasBogomolovSetProperty`: the `𝔥`-Bogomolov property
  `0 < Nor(S \ Z(S, 𝔥), 𝔥)`, its uniform positive gap characterization for nonnegative heights,
  and the implication `𝔥`-(N) `⇒` `𝔥`-(B).
* `Height.northcottNumber_anti`, `Height.northcottNumber_mono_height`,
  `Height.ofReal_le_northcottNumber_iff`, `Height.northcottNumber_le_ofReal_iff`,
  `Height.northcottNumber_le_ofReal_of_tendsto_of_infinite_range`,
  `Height.northcottNumber_le_ofReal_of_tendsto_of_injective`,
  `Height.northcottNumber_diff_finite`, `Height.northcottNumber_union_finite`,
  `Height.northcottNumber_const_mul`: monotonicity, two-sided threshold criteria, sequential upper
  bounds, finite-modification invariance, and positive constant scaling for `northcottNumber`.
* `Height.northcottNumber_iUnion_eq_liminf`, `Height.iInf_ofReal_diff_eq_ofReal_sInf`,
  `Height.northcottNumber_iUnion_eq_liminf_ofReal_sInf`,
  `Height.ofReal_le_northcottNumber_iUnion_of_eventually`,
  `Height.northcottNumber_iUnion_le_ofReal_of_frequently`: the Pazuki–Technau–Widmer `liminf`
  formula for ascending chains of Northcott sets, its real `sInf` form for strictly increasing
  chains, and asymptotic lower/upper bound corollaries.
* `Height.projRatioField`, `Height.projDeg`, `Projectivization.relDeg`,
  `Height.boundedDegreeSet`, `Height.hasNorthcottSetProperty_boundedDegreeSet`,
  `Height.hasNorthcottSetProperty_relDeg_le`,
  `Height.hasNorthcottSetProperty_coe_of_finiteDimensional`,
  `Height.northcottNumber_univ_rat`, `Height.northcottNumber_univ_algebraicClosure_rat`:
  intrinsic projective ratio fields and relative degrees, bounded-degree sets `L^(N)`, the
  Dvornicich–Zannier scalar and projective bounded-degree Northcott theorems, number-field
  instances, and concrete Northcott-number evaluations `Nor(ℚ, h) = ⊤` and `Nor(ℚ̄, h) = 0`.

## References

* Masao Okazaki, Kaoru Sano, *Northcott numbers for generalized weighted Weil heights*,
  arXiv:2308.03981 (2023) (source licensed under CC0 1.0).
-/

public section

open Filter IntermediateField Module Polynomial
open scoped Topology

/-! ### General Northcott numbers, Northcott property, and Bogomolov property -/

namespace Height

section General

variable {α : Type*}

/-- The open height ball `B(S, 𝔥, C) = {s ∈ S | 𝔥 s < C}` of elements of `S` of height strictly
below `C`. -/
def heightBall (S : Set α) (𝔥 : α → ℝ) (C : ℝ) : Set α := {s ∈ S | 𝔥 s < C}

theorem heightBall_def (S : Set α) (𝔥 : α → ℝ) (C : ℝ) :
    heightBall S 𝔥 C = {s ∈ S | 𝔥 s < C} := by rfl

@[simp, grind =]
theorem mem_heightBall {S : Set α} {𝔥 : α → ℝ} {C : ℝ} {x : α} :
    x ∈ heightBall S 𝔥 C ↔ x ∈ S ∧ 𝔥 x < C := by rfl

@[simp]
theorem heightBall_empty (𝔥 : α → ℝ) (C : ℝ) : heightBall (∅ : Set α) 𝔥 C = ∅ := by ext; simp

/-- Every open height ball is contained in the ambient subset `S`. -/
theorem heightBall_subset (S : Set α) (𝔥 : α → ℝ) (C : ℝ) : heightBall S 𝔥 C ⊆ S :=
  fun _ hx ↦ (mem_heightBall.mp hx).1

/-- Monotonicity of `heightBall` in the set argument. -/
theorem heightBall_mono_set {S₁ S₂ : Set α} (h : S₁ ⊆ S₂) (𝔥 : α → ℝ) (C : ℝ) :
    heightBall S₁ 𝔥 C ⊆ heightBall S₂ 𝔥 C :=
  fun _ hx ↦ mem_heightBall.mpr ⟨h (mem_heightBall.mp hx).1, (mem_heightBall.mp hx).2⟩

/-- Monotonicity of `heightBall` in the cutoff threshold `C`. -/
theorem heightBall_mono_bound (S : Set α) (𝔥 : α → ℝ) {C₁ C₂ : ℝ} (h : C₁ ≤ C₂) :
    heightBall S 𝔥 C₁ ⊆ heightBall S 𝔥 C₂ :=
  fun _ hx ↦ mem_heightBall.mpr ⟨(mem_heightBall.mp hx).1, (mem_heightBall.mp hx).2.trans_le h⟩

/-- Antitonicity of `heightBall` in the height function on `S`. -/
theorem heightBall_anti_height {S : Set α} {𝔥₁ 𝔥₂ : α → ℝ} (h : ∀ s ∈ S, 𝔥₁ s ≤ 𝔥₂ s) (C : ℝ) :
    heightBall S 𝔥₂ C ⊆ heightBall S 𝔥₁ C := fun _ hx ↦ by
  obtain ⟨hxS, hxC⟩ := mem_heightBall.mp hx
  exact mem_heightBall.mpr ⟨hxS, (h _ hxS).trans_lt hxC⟩

/-- When `𝔥` is nonnegative on `S`, any height ball of radius `C ≤ 0` is empty. -/
theorem heightBall_eq_empty_of_le_zero {S : Set α} {𝔥 : α → ℝ} (hnonneg : ∀ s ∈ S, 0 ≤ 𝔥 s)
    {C : ℝ} (hC : C ≤ 0) : heightBall S 𝔥 C = ∅ := by
  ext x
  simp only [mem_heightBall, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
  exact fun hx ↦ hC.trans (hnonneg x hx)

/-- Set difference commutes with taking an open height ball. -/
theorem heightBall_diff_eq (S T : Set α) (𝔥 : α → ℝ) (C : ℝ) :
    heightBall (S \ T) 𝔥 C = heightBall S 𝔥 C \ T := by ext x; simp [and_right_comm]

/-- Binary union commutes with taking an open height ball. -/
theorem heightBall_union_eq (S T : Set α) (𝔥 : α → ℝ) (C : ℝ) :
    heightBall (S ∪ T) 𝔥 C = heightBall S 𝔥 C ∪ heightBall T 𝔥 C := by ext x; simp [or_and_right]

/-- Indexed union commutes with taking an open height ball. -/
theorem heightBall_iUnion_eq {ι : Type*} (S : ι → Set α) (𝔥 : α → ℝ) (C : ℝ) :
    heightBall (⋃ i, S i) 𝔥 C = ⋃ i, heightBall (S i) 𝔥 C := by ext x; simp

/-- The zero-height subset `Z(S, 𝔥) = {s ∈ S | 𝔥 s = 0}`. -/
def heightZeroSet (S : Set α) (𝔥 : α → ℝ) : Set α := {s ∈ S | 𝔥 s = 0}

theorem heightZeroSet_def (S : Set α) (𝔥 : α → ℝ) :
    heightZeroSet S 𝔥 = {s ∈ S | 𝔥 s = 0} := by rfl

@[simp, grind =]
theorem mem_heightZeroSet {S : Set α} {𝔥 : α → ℝ} {x : α} :
    x ∈ heightZeroSet S 𝔥 ↔ x ∈ S ∧ 𝔥 x = 0 := by rfl

@[simp]
theorem heightZeroSet_empty (𝔥 : α → ℝ) : heightZeroSet (∅ : Set α) 𝔥 = ∅ := by ext; simp

/-- The zero-height locus `Z(S, 𝔥)` is a subset of `S`. -/
theorem heightZeroSet_subset (S : Set α) (𝔥 : α → ℝ) : heightZeroSet S 𝔥 ⊆ S :=
  fun _ hx ↦ (mem_heightZeroSet.mp hx).1

/-- For every `C > 0`, `Z(S, 𝔥)` is contained in `B(S, 𝔥, C)`. -/
theorem heightZeroSet_subset_heightBall (S : Set α) (𝔥 : α → ℝ) {C : ℝ} (hC : 0 < C) :
    heightZeroSet S 𝔥 ⊆ heightBall S 𝔥 C := fun _ hx ↦ by
  obtain ⟨hxS, hx0⟩ := mem_heightZeroSet.mp hx
  exact mem_heightBall.mpr ⟨hxS, hx0.trans_lt hC⟩

theorem mem_diff_heightZeroSet {S : Set α} {𝔥 : α → ℝ} {x : α} :
    x ∈ S \ heightZeroSet S 𝔥 ↔ x ∈ S ∧ 𝔥 x ≠ 0 := by
  simp only [Set.mem_sdiff, mem_heightZeroSet, not_and]
  tauto

/-- The `𝔥`-Northcott number `Nor(S, 𝔥) ∈ [0, ∞]` of a set `S` with respect to `𝔥 : α → ℝ`,
defined as the infimum in `ENNReal` of positive finite thresholds `c` whose open height ball
`heightBall S 𝔥 c.toReal` is infinite (with `sInf ∅ = ⊤`). -/
noncomputable def northcottNumber (S : Set α) (𝔥 : α → ℝ) : ENNReal :=
  sInf {c : ENNReal | 0 < c ∧ c < ⊤ ∧ (heightBall S 𝔥 c.toReal).Infinite}

theorem northcottNumber_def (S : Set α) (𝔥 : α → ℝ) :
    northcottNumber S 𝔥 =
      sInf {c : ENNReal | 0 < c ∧ c < ⊤ ∧ (heightBall S 𝔥 c.toReal).Infinite} := by rfl

/-- Real-parameterized infimum representation of `northcottNumber`:
`Nor(S, 𝔥) = ⨅ (C : ℝ) (_ : 0 < C) (_ : (heightBall S 𝔥 C).Infinite), ENNReal.ofReal C`. -/
theorem northcottNumber_eq_iInf (S : Set α) (𝔥 : α → ℝ) :
    northcottNumber S 𝔥 =
      ⨅ (C : ℝ) (_ : 0 < C) (_ : (heightBall S 𝔥 C).Infinite), ENNReal.ofReal C := by
  rw [northcottNumber_def]
  apply le_antisymm
  · refine le_iInf fun C ↦ le_iInf fun hC ↦ le_iInf fun hinf ↦ sInf_le ?_
    refine ⟨ENNReal.ofReal_pos.mpr hC, ENNReal.ofReal_lt_top, ?_⟩
    rwa [ENNReal.toReal_ofReal hC.le]
  · refine le_sInf ?_
    rintro c ⟨hc₀, hc_top, hinf⟩
    have hC : 0 < c.toReal := ENNReal.toReal_pos hc₀.ne' hc_top.ne
    calc (⨅ (C : ℝ) (_ : 0 < C) (_ : (heightBall S 𝔥 C).Infinite), ENNReal.ofReal C)
        ≤ ENNReal.ofReal c.toReal := iInf_le_of_le c.toReal (iInf_le_of_le hC (iInf_le _ hinf))
      _ = c := ENNReal.ofReal_toReal hc_top.ne

@[simp]
theorem northcottNumber_empty (𝔥 : α → ℝ) : northcottNumber (∅ : Set α) 𝔥 = ⊤ := by
  simp [northcottNumber_eq_iInf]

/-- Every finite set has Northcott number `⊤`. -/
theorem northcottNumber_eq_top_of_finite {S : Set α} (hS : S.Finite) (𝔥 : α → ℝ) :
    northcottNumber S 𝔥 = ⊤ := by
  rw [northcottNumber_eq_iInf]
  simp only [iInf_eq_top]
  exact fun C _ hinf ↦ False.elim (hinf (hS.subset (heightBall_subset S 𝔥 C)))

/-- Antitonicity of the Northcott number with respect to set inclusion: larger sets have smaller
or equal Northcott numbers. -/
theorem northcottNumber_anti {S₁ S₂ : Set α} (h : S₁ ⊆ S₂) (𝔥 : α → ℝ) :
    northcottNumber S₂ 𝔥 ≤ northcottNumber S₁ 𝔥 := by
  rw [northcottNumber_def, northcottNumber_def]
  exact sInf_le_sInf fun c ⟨hc₀, hc_top, hinf⟩ ↦
    ⟨hc₀, hc_top, hinf.mono (heightBall_mono_set h 𝔥 c.toReal)⟩

/-- Pointwise monotonicity of the Northcott number in the height function: if `𝔥₁ ≤ 𝔥₂` on `S`,
then `Nor(S, 𝔥₁) ≤ Nor(S, 𝔥₂)`. -/
theorem northcottNumber_mono_height {S : Set α} {𝔥₁ 𝔥₂ : α → ℝ} (h : ∀ s ∈ S, 𝔥₁ s ≤ 𝔥₂ s) :
    northcottNumber S 𝔥₁ ≤ northcottNumber S 𝔥₂ := by
  rw [northcottNumber_def, northcottNumber_def]
  exact sInf_le_sInf fun c ⟨hc₀, hc_top, hinf⟩ ↦
    ⟨hc₀, hc_top, hinf.mono (heightBall_anti_height h c.toReal)⟩

/-- `northcottNumber S 𝔥` depends on `𝔥` only through its restriction to `S`. -/
theorem northcottNumber_congr {S : Set α} {𝔥₁ 𝔥₂ : α → ℝ} (h : Set.EqOn 𝔥₁ 𝔥₂ S) :
    northcottNumber S 𝔥₁ = northcottNumber S 𝔥₂ :=
  le_antisymm (northcottNumber_mono_height fun _ hs ↦ (h hs).le)
    (northcottNumber_mono_height fun _ hs ↦ (h hs).ge)

/-- Lower-bound criterion for `northcottNumber`: `ENNReal.ofReal c ≤ Nor(S, 𝔥)` if and only if
every positive threshold `0 < C < c` has finite height ball `B(S, 𝔥, C)`. -/
theorem ofReal_le_northcottNumber_iff {S : Set α} {𝔥 : α → ℝ} {c : ℝ} :
    ENNReal.ofReal c ≤ northcottNumber S 𝔥 ↔
      ∀ C : ℝ, 0 < C → C < c → (heightBall S 𝔥 C).Finite := by
  rw [northcottNumber_eq_iInf]
  constructor
  · intro hle C hC hCc
    by_contra hinf
    rw [Set.not_finite] at hinf
    have hle' : ENNReal.ofReal c ≤ ENNReal.ofReal C :=
      hle.trans (iInf_le_of_le C (iInf_le_of_le hC (iInf_le _ hinf)))
    exact not_le_of_gt hCc ((ENNReal.ofReal_le_ofReal_iff hC.le).mp hle')
  · intro hfin
    refine le_iInf fun C ↦ le_iInf fun hC ↦ le_iInf fun hinf ↦ ?_
    exact ENNReal.ofReal_le_ofReal (le_of_not_gt fun hCc ↦ hinf (hfin C hC hCc))

/-- Lower-bound criterion for `northcottNumber` when `𝔥` is nonnegative on `S`: `0 < C` may be
omitted because nonpositive balls are empty. -/
theorem ofReal_le_northcottNumber_iff_of_nonneg {S : Set α} {𝔥 : α → ℝ}
    (hnonneg : ∀ s ∈ S, 0 ≤ 𝔥 s) {c : ℝ} :
    ENNReal.ofReal c ≤ northcottNumber S 𝔥 ↔ ∀ C : ℝ, C < c → (heightBall S 𝔥 C).Finite := by
  rw [ofReal_le_northcottNumber_iff]
  refine ⟨fun h C hCc ↦ ?_, fun h C _ hCc ↦ h C hCc⟩
  rcases le_or_gt C 0 with hC | hC
  · simp [heightBall_eq_empty_of_le_zero hnonneg hC]
  · exact h C hC hCc

/-- Any positive threshold `C` with `ENNReal.ofReal C < Nor(S, 𝔥)` yields a finite height ball. -/
theorem finite_heightBall_of_ofReal_lt_northcottNumber {S : Set α} {𝔥 : α → ℝ} {C : ℝ}
    (hC : 0 < C) (hlt : ENNReal.ofReal C < northcottNumber S 𝔥) :
    (heightBall S 𝔥 C).Finite := by
  by_contra hinf
  rw [Set.not_finite] at hinf
  rw [northcottNumber_eq_iInf] at hlt
  exact hlt.not_ge (iInf_le_of_le C (iInf_le_of_le hC (iInf_le _ hinf)))

/-- Upper-bound criterion for `northcottNumber`: for `0 ≤ c`, `Nor(S, 𝔥) ≤ ENNReal.ofReal c` if
and only if every threshold `C > c` has infinite height ball `B(S, 𝔥, C)`. -/
theorem northcottNumber_le_ofReal_iff {S : Set α} {𝔥 : α → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    northcottNumber S 𝔥 ≤ ENNReal.ofReal c ↔ ∀ C : ℝ, c < C → (heightBall S 𝔥 C).Infinite := by
  rw [northcottNumber_eq_iInf]
  constructor
  · intro hle C hCc
    have hC : 0 < C := hc.trans_lt hCc
    have hlt : (⨅ (C' : ℝ) (_ : 0 < C') (_ : (heightBall S 𝔥 C').Infinite), ENNReal.ofReal C') <
        ENNReal.ofReal C :=
      hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hC).mpr hCc)
    simp only [iInf_lt_iff, exists_prop] at hlt
    obtain ⟨C', _, hinf', hlt'⟩ := hlt
    exact hinf'.mono (heightBall_mono_bound S 𝔥 ((ENNReal.ofReal_lt_ofReal_iff hC).mp hlt').le)
  · intro hinf
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hεR : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
    have hC : 0 < c + (ε : ℝ) := by linarith
    have hcC : c < c + (ε : ℝ) := by linarith
    calc (⨅ (C : ℝ) (_ : 0 < C) (_ : (heightBall S 𝔥 C).Infinite), ENNReal.ofReal C)
        ≤ ENNReal.ofReal (c + (ε : ℝ)) :=
          iInf_le_of_le (c + (ε : ℝ)) (iInf_le_of_le hC (iInf_le _ (hinf _ hcC)))
      _ = ENNReal.ofReal c + ε := by
          rw [ENNReal.ofReal_add hc (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]

/-- Sequential upper-bound criterion for `northcottNumber`: if a sequence `x : ℕ → α` in `S` has
infinite range and `𝔥 (x n) → c` with `0 ≤ c`, then `Nor(S, 𝔥) ≤ ENNReal.ofReal c`. -/
theorem northcottNumber_le_ofReal_of_tendsto_of_infinite_range {S : Set α} {𝔥 : α → ℝ}
    {x : ℕ → α} {c : ℝ} (hc : 0 ≤ c) (hrange : (Set.range x).Infinite) (hxS : ∀ n, x n ∈ S)
    (htend : Tendsto (𝔥 ∘ x) atTop (𝓝 c)) :
    northcottNumber S 𝔥 ≤ ENNReal.ofReal c := by
  rw [northcottNumber_le_ofReal_iff hc]
  intro C hCc
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hCc))
  have hfin : (x '' {n : ℕ | n < N}).Finite := (Set.finite_lt_nat N).image x
  have hsub : Set.range x ⊆ x '' {n : ℕ | n < N} ∪ heightBall S 𝔥 C := by
    rintro _ ⟨n, rfl⟩
    rcases lt_or_ge n N with hn | hn
    · exact .inl ⟨n, hn, rfl⟩
    · exact .inr (mem_heightBall.mpr ⟨hxS n, hN n hn⟩)
  exact (Set.infinite_union.mp (hrange.mono hsub)).resolve_left hfin.not_infinite

/-- Sequential upper-bound criterion for injective sequences: if `x : ℕ → α` is injective in `S`
and `𝔥 (x n) → c` with `0 ≤ c`, then `Nor(S, 𝔥) ≤ ENNReal.ofReal c`. -/
theorem northcottNumber_le_ofReal_of_tendsto_of_injective {S : Set α} {𝔥 : α → ℝ}
    {x : ℕ → α} {c : ℝ} (hc : 0 ≤ c) (hinj : Function.Injective x) (hxS : ∀ n, x n ∈ S)
    (htend : Tendsto (𝔥 ∘ x) atTop (𝓝 c)) :
    northcottNumber S 𝔥 ≤ ENNReal.ofReal c :=
  northcottNumber_le_ofReal_of_tendsto_of_infinite_range hc (Set.infinite_range_of_injective hinj)
    hxS htend

/-- Removing a finite subset `F` does not change `northcottNumber`. -/
theorem northcottNumber_diff_finite {S F : Set α} (hF : F.Finite) (𝔥 : α → ℝ) :
    northcottNumber (S \ F) 𝔥 = northcottNumber S 𝔥 := by
  rw [northcottNumber_def, northcottNumber_def]
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq, heightBall_diff_eq]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ h.mono Set.sdiff_subset, fun h ↦ h.sdiff hF⟩

/-- Adjoining a finite subset `F` does not change `northcottNumber`. -/
theorem northcottNumber_union_finite {S F : Set α} (hF : F.Finite) (𝔥 : α → ℝ) :
    northcottNumber (S ∪ F) 𝔥 = northcottNumber S 𝔥 := by
  rw [northcottNumber_def, northcottNumber_def]
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq, heightBall_union_eq]
  have hF' : (heightBall F 𝔥 c.toReal).Finite := hF.subset (heightBall_subset F 𝔥 c.toReal)
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ (Set.infinite_union.mp h).resolve_right hF'.not_infinite,
      fun h ↦ h.mono Set.subset_union_left⟩

private lemma northcottNumber_const_mul_le (S : Set α) (𝔥 : α → ℝ) {a : ℝ} (ha : 0 < a) :
    northcottNumber S (fun x ↦ a * 𝔥 x) ≤ ENNReal.ofReal a * northcottNumber S 𝔥 := by
  rcases eq_or_lt_of_le (le_top : northcottNumber S 𝔥 ≤ ⊤) with htop | hlt
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne']
    exact le_top
  · let c := (northcottNumber S 𝔥).toReal
    have hc : 0 ≤ c := ENNReal.toReal_nonneg
    have heq : northcottNumber S 𝔥 = ENNReal.ofReal c := (ENNReal.ofReal_toReal hlt.ne).symm
    rw [heq, ← ENNReal.ofReal_mul ha.le, northcottNumber_le_ofReal_iff (mul_nonneg ha.le hc)]
    intro C hC
    have hinf : (heightBall S 𝔥 (C / a)).Infinite :=
      (northcottNumber_le_ofReal_iff hc).mp heq.le (C / a) ((lt_div_iff₀' ha).mpr hC)
    refine hinf.mono fun x hx ↦ ?_
    obtain ⟨hxS, hxC⟩ := mem_heightBall.mp hx
    exact mem_heightBall.mpr ⟨hxS, (lt_div_iff₀' ha).mp hxC⟩

/-- Positive constant scaling of `northcottNumber`: for `a > 0`,
`Nor(S, a · 𝔥) = ENNReal.ofReal a * Nor(S, 𝔥)`. -/
theorem northcottNumber_const_mul (S : Set α) (𝔥 : α → ℝ) {a : ℝ} (ha : 0 < a) :
    northcottNumber S (fun x ↦ a * 𝔥 x) = ENNReal.ofReal a * northcottNumber S 𝔥 := by
  apply le_antisymm (northcottNumber_const_mul_le S 𝔥 ha)
  have hinv := northcottNumber_const_mul_le S (fun x ↦ a * 𝔥 x) (inv_pos.mpr ha)
  have hfun : (fun x ↦ a⁻¹ * (a * 𝔥 x)) = 𝔥 := funext fun x ↦ inv_mul_cancel_left₀ ha.ne' (𝔥 x)
  rw [hfun] at hinv
  calc ENNReal.ofReal a * northcottNumber S 𝔥
      ≤ ENNReal.ofReal a *
          (ENNReal.ofReal a⁻¹ * northcottNumber S (fun x ↦ a * 𝔥 x)) :=
        mul_le_mul_right hinv (ENNReal.ofReal a)
    _ = (ENNReal.ofReal a * ENNReal.ofReal a⁻¹) * northcottNumber S (fun x ↦ a * 𝔥 x) :=
        (mul_assoc _ _ _).symm
    _ = northcottNumber S (fun x ↦ a * 𝔥 x) := by
        rw [← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]

/-- A subset `S` has the `𝔥`-Northcott property (`𝔥`-(N)) if `Nor(S, 𝔥) = ⊤`. -/
def HasNorthcottSetProperty (S : Set α) (𝔥 : α → ℝ) : Prop := northcottNumber S 𝔥 = ⊤

theorem hasNorthcottSetProperty_def (S : Set α) (𝔥 : α → ℝ) :
    HasNorthcottSetProperty S 𝔥 = (northcottNumber S 𝔥 = ⊤) := by rfl

@[simp, grind =]
theorem hasNorthcottSetProperty_iff {S : Set α} {𝔥 : α → ℝ} :
    HasNorthcottSetProperty S 𝔥 ↔ northcottNumber S 𝔥 = ⊤ := by rfl

/-- `S` has the `𝔥`-Northcott property if and only if every open height ball `B(S, 𝔥, C)` with
`C > 0` is finite. -/
theorem hasNorthcottSetProperty_iff_forall_pos_finite {S : Set α} {𝔥 : α → ℝ} :
    HasNorthcottSetProperty S 𝔥 ↔ ∀ C : ℝ, 0 < C → (heightBall S 𝔥 C).Finite := by
  rw [hasNorthcottSetProperty_iff, northcottNumber_eq_iInf]
  simp only [iInf_eq_top, ENNReal.ofReal_ne_top, imp_false, Set.not_infinite]

/-- `S` has the `𝔥`-Northcott property if and only if every closed sublevel set
`{s ∈ S | 𝔥 s ≤ B}` (`B : ℝ`) is finite. -/
theorem hasNorthcottSetProperty_iff_forall_finite_le {S : Set α} {𝔥 : α → ℝ} :
    HasNorthcottSetProperty S 𝔥 ↔ ∀ B : ℝ, {s ∈ S | 𝔥 s ≤ B}.Finite := by
  rw [hasNorthcottSetProperty_iff_forall_pos_finite]
  constructor
  · intro h B
    have hpos : 0 < max (B + 1) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine (h (max (B + 1) 1) hpos).subset fun s hs ↦ mem_heightBall.mpr ⟨hs.1, ?_⟩
    exact hs.2.trans_lt ((lt_add_one B).trans_le (le_max_left _ _))
  · intro h C _
    exact (h C).subset fun s hs ↦ ⟨(mem_heightBall.mp hs).1, (mem_heightBall.mp hs).2.le⟩

/-- `S` has the `𝔥`-Northcott property if and only if the restriction `fun s : S ↦ 𝔥 s.1`
satisfies Mathlib's `Northcott` typeclass. -/
theorem hasNorthcottSetProperty_iff_northcott {S : Set α} {𝔥 : α → ℝ} :
    HasNorthcottSetProperty S 𝔥 ↔ Northcott (fun s : S ↦ 𝔥 s.val) := by
  rw [hasNorthcottSetProperty_iff_forall_finite_le]
  constructor
  · intro h
    exact ⟨fun B ↦ ((h B).preimage Subtype.val_injective.injOn).subset fun s hs ↦ ⟨s.property, hs⟩⟩
  · intro h B
    have hsub : {s ∈ S | 𝔥 s ≤ B} = Subtype.val '' {s : S | 𝔥 s.val ≤ B} := by
      ext x; simp [and_comm]
    rw [hsub]
    exact (Northcott.finite_le (h := fun s : S ↦ 𝔥 s.val) B).image Subtype.val

/-- For a Northcott set `S`, every open height ball `heightBall S 𝔥 C` (for all `C : ℝ`) is
finite. -/
theorem HasNorthcottSetProperty.finite_heightBall {S : Set α} {𝔥 : α → ℝ}
    (h : HasNorthcottSetProperty S 𝔥) (C : ℝ) : (heightBall S 𝔥 C).Finite :=
  ((hasNorthcottSetProperty_iff_forall_finite_le.mp h) C).subset fun _ hs ↦
    ⟨(mem_heightBall.mp hs).1, (mem_heightBall.mp hs).2.le⟩

/-- For a Northcott set `S`, every closed sublevel set `{s ∈ S | 𝔥 s ≤ B}` is finite. -/
theorem HasNorthcottSetProperty.finite_le {S : Set α} {𝔥 : α → ℝ}
    (h : HasNorthcottSetProperty S 𝔥) (B : ℝ) : {s ∈ S | 𝔥 s ≤ B}.Finite :=
  hasNorthcottSetProperty_iff_forall_finite_le.mp h B

/-- For a Northcott set `S`, `fun s : S ↦ 𝔥 s.1` is `Northcott`. -/
theorem HasNorthcottSetProperty.northcott {S : Set α} {𝔥 : α → ℝ}
    (h : HasNorthcottSetProperty S 𝔥) : Northcott (fun s : S ↦ 𝔥 s.val) :=
  hasNorthcottSetProperty_iff_northcott.mp h

/-- For a Northcott set `S`, the zero-height locus `Z(S, 𝔥)` is finite. -/
theorem HasNorthcottSetProperty.finite_heightZeroSet {S : Set α} {𝔥 : α → ℝ}
    (h : HasNorthcottSetProperty S 𝔥) : (heightZeroSet S 𝔥).Finite :=
  (h.finite_heightBall 1).subset (heightZeroSet_subset_heightBall S 𝔥 zero_lt_one)

/-- Every finite set has the `𝔥`-Northcott property. -/
theorem HasNorthcottSetProperty.of_finite {S : Set α} (hS : S.Finite) (𝔥 : α → ℝ) :
    HasNorthcottSetProperty S 𝔥 :=
  hasNorthcottSetProperty_iff.mpr (northcottNumber_eq_top_of_finite hS 𝔥)

theorem hasNorthcottSetProperty_empty (𝔥 : α → ℝ) :
    HasNorthcottSetProperty (∅ : Set α) 𝔥 :=
  hasNorthcottSetProperty_iff.mpr (northcottNumber_empty 𝔥)

/-- The Northcott property passes to subsets. -/
theorem HasNorthcottSetProperty.mono {S₁ S₂ : Set α} {𝔥 : α → ℝ}
    (h₂ : HasNorthcottSetProperty S₂ 𝔥) (hsub : S₁ ⊆ S₂) :
    HasNorthcottSetProperty S₁ 𝔥 :=
  hasNorthcottSetProperty_iff.mpr
    (top_unique ((hasNorthcottSetProperty_iff.mp h₂).symm ▸ northcottNumber_anti hsub 𝔥))

/-- Pointwise larger height functions preserve the Northcott property on `S`. -/
theorem HasNorthcottSetProperty.mono_height {S : Set α} {𝔥₁ 𝔥₂ : α → ℝ}
    (h₁ : HasNorthcottSetProperty S 𝔥₁) (hle : ∀ s ∈ S, 𝔥₁ s ≤ 𝔥₂ s) :
    HasNorthcottSetProperty S 𝔥₂ :=
  hasNorthcottSetProperty_iff.mpr
    (top_unique ((hasNorthcottSetProperty_iff.mp h₁).symm ▸ northcottNumber_mono_height hle))

/-- Binary unions of Northcott sets are Northcott sets. -/
theorem HasNorthcottSetProperty.union {S₁ S₂ : Set α} {𝔥 : α → ℝ}
    (h₁ : HasNorthcottSetProperty S₁ 𝔥) (h₂ : HasNorthcottSetProperty S₂ 𝔥) :
    HasNorthcottSetProperty (S₁ ∪ S₂) 𝔥 := by
  rw [hasNorthcottSetProperty_iff_forall_pos_finite]
  intro C _
  rw [heightBall_union_eq]
  exact (h₁.finite_heightBall C).union (h₂.finite_heightBall C)

theorem hasNorthcottSetProperty_const_mul_iff {S : Set α} {𝔥 : α → ℝ} {a : ℝ} (ha : 0 < a) :
    HasNorthcottSetProperty S (fun x ↦ a * 𝔥 x) ↔ HasNorthcottSetProperty S 𝔥 := by
  rw [hasNorthcottSetProperty_iff, hasNorthcottSetProperty_iff, northcottNumber_const_mul S 𝔥 ha,
    ENNReal.mul_eq_top]
  simp [(ENNReal.ofReal_pos.mpr ha).ne', ENNReal.ofReal_ne_top]

/-- A subset `S` has the `𝔥`-Bogomolov property (`𝔥`-(B)) if `0 < Nor(S \ Z(S, 𝔥), 𝔥)`. -/
def HasBogomolovSetProperty (S : Set α) (𝔥 : α → ℝ) : Prop :=
  0 < northcottNumber (S \ heightZeroSet S 𝔥) 𝔥

theorem hasBogomolovSetProperty_def (S : Set α) (𝔥 : α → ℝ) :
    HasBogomolovSetProperty S 𝔥 = (0 < northcottNumber (S \ heightZeroSet S 𝔥) 𝔥) := by rfl

@[simp, grind =]
theorem hasBogomolovSetProperty_iff {S : Set α} {𝔥 : α → ℝ} :
    HasBogomolovSetProperty S 𝔥 ↔ 0 < northcottNumber (S \ heightZeroSet S 𝔥) 𝔥 := by rfl

/-- For a height function `𝔥` that is nonnegative on `S`, `S` has the `𝔥`-Bogomolov property if
and only if there is a uniform positive lower bound `D > 0` on `𝔥 s` for all `s ∈ S` with
`𝔥 s ≠ 0`. -/
theorem hasBogomolovSetProperty_iff_exists_pos_le {S : Set α} {𝔥 : α → ℝ}
    (hnonneg : ∀ s ∈ S, 0 ≤ 𝔥 s) :
    HasBogomolovSetProperty S 𝔥 ↔ ∃ D : ℝ, 0 < D ∧ ∀ s ∈ S, 𝔥 s ≠ 0 → D ≤ 𝔥 s := by
  rw [hasBogomolovSetProperty_iff]
  let N := northcottNumber (S \ heightZeroSet S 𝔥) 𝔥
  constructor
  · intro hpos
    obtain ⟨C, hCpos, hCN⟩ : ∃ C : ℝ, 0 < C ∧ ENNReal.ofReal C < N := by
      rcases eq_or_lt_of_le (le_top : N ≤ ⊤) with htop | hlt
      · exact ⟨1, zero_lt_one, htop ▸ ENNReal.ofReal_lt_top⟩
      · have hNr : 0 < N.toReal := ENNReal.toReal_pos hpos.ne' hlt.ne
        refine ⟨N.toReal / 2, half_pos hNr, ?_⟩
        conv_rhs => rw [← ENNReal.ofReal_toReal hlt.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff hNr).mpr (half_lt_self hNr)
    have hF : (heightBall (S \ heightZeroSet S 𝔥) 𝔥 C).Finite :=
      finite_heightBall_of_ofReal_lt_northcottNumber hCpos hCN
    let T : Set ℝ := insert C (𝔥 '' heightBall (S \ heightZeroSet S 𝔥) 𝔥 C)
    obtain ⟨D, hDT, hmin⟩ :=
      Set.exists_min_image T id ((hF.image 𝔥).insert C) (Set.insert_nonempty _ _)
    refine ⟨D, ?_, fun s hs hne ↦ ?_⟩
    · rcases hDT with rfl | ⟨x, hxball, rfl⟩
      · exact hCpos
      · obtain ⟨hxS, hxne⟩ := mem_diff_heightZeroSet.mp (mem_heightBall.mp hxball).1
        exact lt_of_le_of_ne (hnonneg x hxS) (Ne.symm hxne)
    · rcases lt_or_ge (𝔥 s) C with hltC | hgeC
      · refine hmin (𝔥 s) (Set.mem_insert_of_mem C ⟨s, mem_heightBall.mpr ?_, rfl⟩)
        exact ⟨mem_diff_heightZeroSet.mpr ⟨hs, hne⟩, hltC⟩
      · exact (hmin C (Set.mem_insert C _)).trans hgeC
  · rintro ⟨D, hD, hgap⟩
    have hle : ENNReal.ofReal D ≤ N := by
      rw [ofReal_le_northcottNumber_iff]
      intro C _ hCD
      have hemp : heightBall (S \ heightZeroSet S 𝔥) 𝔥 C = ∅ := by
        ext s
        simp only [mem_heightBall, mem_diff_heightZeroSet, Set.mem_empty_iff_false, iff_false,
          not_and, not_lt]
        exact fun ⟨hs, hne⟩ ↦ hCD.le.trans (hgap s hs hne)
      simp [hemp]
    exact (ENNReal.ofReal_pos.mpr hD).trans_le hle

/-- Every set with the `𝔥`-Northcott property also satisfies the `𝔥`-Bogomolov property. -/
theorem HasNorthcottSetProperty.hasBogomolovSetProperty {S : Set α} {𝔥 : α → ℝ}
    (hN : HasNorthcottSetProperty S 𝔥) : HasBogomolovSetProperty S 𝔥 := by
  rw [hasBogomolovSetProperty_iff]
  have htop : northcottNumber (S \ heightZeroSet S 𝔥) 𝔥 = ⊤ :=
    top_unique ((hasNorthcottSetProperty_iff.mp hN).symm ▸ northcottNumber_anti Set.sdiff_subset 𝔥)
  rw [htop]
  exact ENNReal.zero_lt_top

/-- The Bogomolov property passes to subsets. -/
theorem HasBogomolovSetProperty.mono {S₁ S₂ : Set α} {𝔥 : α → ℝ}
    (h₂ : HasBogomolovSetProperty S₂ 𝔥) (hsub : S₁ ⊆ S₂) :
    HasBogomolovSetProperty S₁ 𝔥 := by
  rw [hasBogomolovSetProperty_iff] at h₂ ⊢
  have hdiff : S₁ \ heightZeroSet S₁ 𝔥 ⊆ S₂ \ heightZeroSet S₂ 𝔥 := fun x hx ↦ by
    rw [mem_diff_heightZeroSet] at hx ⊢
    exact ⟨hsub hx.1, hx.2⟩
  exact h₂.trans_le (northcottNumber_anti hdiff 𝔥)

theorem hasBogomolovSetProperty_const_mul_iff {S : Set α} {𝔥 : α → ℝ} {a : ℝ} (ha : 0 < a) :
    HasBogomolovSetProperty S (fun x ↦ a * 𝔥 x) ↔ HasBogomolovSetProperty S 𝔥 := by
  have hz : heightZeroSet S (fun x ↦ a * 𝔥 x) = heightZeroSet S 𝔥 := by ext x; simp [ha.ne']
  rw [hasBogomolovSetProperty_iff, hasBogomolovSetProperty_iff, hz,
    northcottNumber_const_mul _ 𝔥 ha, ENNReal.mul_pos_iff]
  simp [ENNReal.ofReal_pos.mpr ha]

end General

/-! ### Pazuki–Technau–Widmer ascending-chain `liminf` formula -/

section AscendingChain

variable {α : Type*}

private lemma iUnion_eq_union_biUnion_diff {S : ℕ → Set α} (hmono : Monotone S) (N : ℕ) :
    (⋃ k, S k) = S N ∪ ⋃ i ≥ N, (S (i + 1) \ S i) := by
  classical
  ext x
  simp only [Set.mem_iUnion, Set.mem_union, Set.mem_sdiff]
  constructor
  · intro hx
    let m := Nat.find hx
    have hm : x ∈ S m := Nat.find_spec hx
    rcases le_or_gt m N with hmN | hNm
    · exact .inl (hmono hmN hm)
    · refine .inr ⟨m - 1, Nat.le_sub_one_of_lt hNm, ?_, ?_⟩
      · rwa [Nat.sub_add_cancel (Nat.one_le_of_lt hNm)]
      · exact Nat.find_min hx (Nat.sub_lt (Nat.zero_lt_of_lt hNm) zero_lt_one)
  · rintro (hxN | ⟨i, _, hxi1, _⟩)
    · exact ⟨N, hxN⟩
    · exact ⟨i + 1, hxi1⟩

/-- **Pazuki–Technau–Widmer ascending-chain `liminf` formula**: if `S : ℕ → Set α` is a monotone
chain of sets each satisfying the `𝔥`-Northcott property, then
`Nor(⋃ i, S i, 𝔥) = liminf_{i → ∞} ⨅ x ∈ S (i + 1) \ S i, ENNReal.ofReal (𝔥 x)`. -/
theorem northcottNumber_iUnion_eq_liminf {S : ℕ → Set α} {𝔥 : α → ℝ} (hmono : Monotone S)
    (hN : ∀ i, HasNorthcottSetProperty (S i) 𝔥) :
    northcottNumber (⋃ i, S i) 𝔥 =
      liminf (fun i : ℕ ↦ ⨅ x ∈ S (i + 1) \ S i, ENNReal.ofReal (𝔥 x)) atTop := by
  let u : ℕ → ENNReal := fun i ↦ ⨅ x ∈ S (i + 1) \ S i, ENNReal.ofReal (𝔥 x)
  rw [liminf_eq_iSup_iInf_of_nat]
  apply le_antisymm
  · refine le_of_forall_gt fun y hy ↦ ?_
    let L := ⨆ n : ℕ, ⨅ i ≥ n, u i
    have hlt_top : L < ⊤ := hy.trans_le le_top
    obtain ⟨C, hCpos, hLC, hCy⟩ : ∃ C : ℝ, 0 < C ∧ L < ENNReal.ofReal C ∧ ENNReal.ofReal C < y := by
      rcases eq_or_lt_of_le (le_top : y ≤ ⊤) with rfl | hy_top
      · refine ⟨L.toReal + 1, by positivity, ?_, ENNReal.ofReal_lt_top⟩
        conv_lhs => rw [← ENNReal.ofReal_toReal hlt_top.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one L.toReal)
      · have hy₀ : 0 < y := zero_le.trans_lt hy
        have hyr : 0 < y.toReal := ENNReal.toReal_pos hy₀.ne' hy_top.ne
        have hLr_lt : L.toReal < y.toReal :=
          (ENNReal.toReal_lt_toReal hlt_top.ne hy_top.ne).mpr hy
        have hmid_pos : 0 < (L.toReal + y.toReal) / 2 := by
          have : 0 ≤ L.toReal := ENNReal.toReal_nonneg
          linarith
        refine ⟨(L.toReal + y.toReal) / 2, hmid_pos, ?_, ?_⟩
        · conv_lhs => rw [← ENNReal.ofReal_toReal hlt_top.ne]
          exact (ENNReal.ofReal_lt_ofReal_iff hmid_pos).mpr (by linarith)
        · conv_rhs => rw [← ENNReal.ofReal_toReal hy_top.ne]
          exact (ENNReal.ofReal_lt_ofReal_iff hyr).mpr (by linarith)
    have hball_inf : (heightBall (⋃ i, S i) 𝔥 C).Infinite := by
      by_contra hfin
      rw [Set.not_infinite] at hfin
      have hsub_N : ∃ N : ℕ, heightBall (⋃ i, S i) 𝔥 C ⊆ S N := by
        classical
        choose idx hidx using fun x : heightBall (⋃ i, S i) 𝔥 C ↦
          Set.mem_iUnion.mp (mem_heightBall.mp x.property).1
        have : Fintype (heightBall (⋃ i, S i) 𝔥 C) := hfin.fintype
        exact ⟨Finset.univ.sup idx, fun x hx ↦
          hmono (Finset.le_sup (f := idx) (Finset.mem_univ ⟨x, hx⟩)) (hidx ⟨x, hx⟩)⟩
      obtain ⟨N, hSN⟩ := hsub_N
      have hlt_N : (⨅ i ≥ N, u i) < ENNReal.ofReal C :=
        (le_iSup (fun n ↦ ⨅ i ≥ n, u i) N).trans_lt hLC
      simp only [u, iInf_lt_iff, exists_prop] at hlt_N
      obtain ⟨i, hiN, x, hx_diff, hx_lt⟩ := hlt_N
      have hxC : 𝔥 x < C := (ENNReal.ofReal_lt_ofReal_iff hCpos).mp hx_lt
      have hx_mem : x ∈ heightBall (⋃ k, S k) 𝔥 C :=
        mem_heightBall.mpr ⟨Set.mem_iUnion.mpr ⟨i + 1, hx_diff.1⟩, hxC⟩
      exact hx_diff.2 (hmono hiN (hSN hx_mem))
    rw [northcottNumber_eq_iInf]
    exact (iInf_le_of_le C (iInf_le_of_le hCpos (iInf_le _ hball_inf))).trans_lt hCy
  · rw [northcottNumber_eq_iInf]
    refine iSup_le fun N ↦ le_iInf fun C ↦ le_iInf fun _ ↦ le_iInf fun hinf ↦ ?_
    have hdecomp : heightBall (⋃ k, S k) 𝔥 C =
        heightBall (S N) 𝔥 C ∪ ⋃ i ≥ N, heightBall (S (i + 1) \ S i) 𝔥 C := by
      rw [iUnion_eq_union_biUnion_diff hmono N, heightBall_union_eq]
      congr 1; ext x; simp; tauto
    rw [hdecomp] at hinf
    have hfinN : (heightBall (S N) 𝔥 C).Finite := (hN N).finite_heightBall C
    obtain ⟨x, hx⟩ := ((Set.infinite_union.mp hinf).resolve_left hfinN.not_infinite).nonempty
    simp only [Set.mem_iUnion, mem_heightBall, exists_prop] at hx
    obtain ⟨i, hiN, hx_diff, hxC⟩ := hx
    calc (⨅ j ≥ N, u j)
        ≤ u i := iInf_le_of_le i (iInf_le _ hiN)
      _ ≤ ENNReal.ofReal (𝔥 x) := iInf_le_of_le x (iInf_le _ hx_diff)
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hxC.le

/-- On a nonempty set `T` where `𝔥` is nonnegative, the `ENNReal` infimum of `ENNReal.ofReal (𝔥 x)`
coincides with `ENNReal.ofReal (sInf (𝔥 '' T))`. -/
theorem iInf_ofReal_eq_ofReal_sInf {T : Set α} {𝔥 : α → ℝ} (hne : T.Nonempty)
    (hnonneg : ∀ x ∈ T, 0 ≤ 𝔥 x) :
    (⨅ x ∈ T, ENNReal.ofReal (𝔥 x)) = ENNReal.ofReal (sInf (𝔥 '' T)) := by
  have hbdd : BddBelow (𝔥 '' T) := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hnonneg x hx⟩
  have himg : (𝔥 '' T).Nonempty := hne.image 𝔥
  have hm₀ : 0 ≤ sInf (𝔥 '' T) := le_csInf himg (by rintro _ ⟨x, hx, rfl⟩; exact hnonneg x hx)
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hεR : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
    obtain ⟨_, ⟨x, hxT, rfl⟩, hlt⟩ :=
      (csInf_lt_iff hbdd himg).mp (lt_add_of_pos_right (sInf (𝔥 '' T)) hεR)
    calc (⨅ y ∈ T, ENNReal.ofReal (𝔥 y))
        ≤ ENNReal.ofReal (𝔥 x) := iInf_le_of_le x (iInf_le _ hxT)
      _ ≤ ENNReal.ofReal (sInf (𝔥 '' T) + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hlt.le
      _ = ENNReal.ofReal (sInf (𝔥 '' T)) + ε := by
          rw [ENNReal.ofReal_add hm₀ (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
  · exact le_iInf fun x ↦ le_iInf fun hxT ↦ ENNReal.ofReal_le_ofReal (csInf_le hbdd ⟨x, hxT, rfl⟩)

/-- Real `sInf` expression for the shell infimum `⨅ x ∈ S (i + 1) \ S i, ENNReal.ofReal (𝔥 x)`
when `S` is strictly monotone and `𝔥` is nonnegative on `⋃ i, S i`. -/
theorem iInf_ofReal_diff_eq_ofReal_sInf {S : ℕ → Set α} {𝔥 : α → ℝ} (hstrict : StrictMono S)
    (hnonneg : ∀ x ∈ ⋃ i, S i, 0 ≤ 𝔥 x) (i : ℕ) :
    (⨅ x ∈ S (i + 1) \ S i, ENNReal.ofReal (𝔥 x)) =
      ENNReal.ofReal (sInf (𝔥 '' (S (i + 1) \ S i))) :=
  iInf_ofReal_eq_ofReal_sInf (Set.nonempty_of_ssubset (hstrict (lt_add_one i))) fun x hx ↦
    hnonneg x (Set.mem_iUnion.mpr ⟨i + 1, hx.1⟩)

/-- Real `sInf` version of the Pazuki–Technau–Widmer ascending-chain `liminf` formula for strictly
monotone chains of Northcott sets and nonnegative heights. -/
theorem northcottNumber_iUnion_eq_liminf_ofReal_sInf {S : ℕ → Set α} {𝔥 : α → ℝ}
    (hstrict : StrictMono S) (hN : ∀ i, HasNorthcottSetProperty (S i) 𝔥)
    (hnonneg : ∀ x ∈ ⋃ i, S i, 0 ≤ 𝔥 x) :
    northcottNumber (⋃ i, S i) 𝔥 =
      liminf (fun i : ℕ ↦ ENNReal.ofReal (sInf (𝔥 '' (S (i + 1) \ S i)))) atTop := by
  rw [northcottNumber_iUnion_eq_liminf hstrict.monotone hN]
  simp_rw [iInf_ofReal_diff_eq_ofReal_sInf hstrict hnonneg]

/-- Asymptotic lower-bound corollary of the ascending-chain `liminf` formula: if every shell
`S (i + 1) \ S i` eventually has height `≥ c - ε` for every `ε > 0`, then
`ENNReal.ofReal c ≤ Nor(⋃ i, S i, 𝔥)`. -/
theorem ofReal_le_northcottNumber_iUnion_of_eventually {S : ℕ → Set α} {𝔥 : α → ℝ} {c : ℝ}
    (hmono : Monotone S) (hN : ∀ i, HasNorthcottSetProperty (S i) 𝔥)
    (hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ S (i + 1) \ S i, c - ε ≤ 𝔥 x) :
    ENNReal.ofReal c ≤ northcottNumber (⋃ i, S i) 𝔥 := by
  rw [northcottNumber_iUnion_eq_liminf hmono hN]
  rcases le_or_gt c 0 with hc | hc
  · simp [ENNReal.ofReal_eq_zero.mpr hc]
  · refine le_of_forall_lt fun y hy ↦ ?_
    have hy_top : y < ⊤ := hy.trans_le ENNReal.ofReal_lt_top.le
    have hyc : y.toReal < c := by
      have := (ENNReal.toReal_lt_toReal hy_top.ne ENNReal.ofReal_ne_top).mpr hy
      rwa [ENNReal.toReal_ofReal hc.le] at this
    let ε := (c - y.toReal) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hyc)
    have hlt_y : y < ENNReal.ofReal (c - ε) := by
      have hy0 : 0 ≤ y.toReal := ENNReal.toReal_nonneg
      have hpos : 0 < c - ε := by dsimp [ε]; linarith
      conv_lhs => rw [← ENNReal.ofReal_toReal hy_top.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by dsimp [ε]; linarith)
    refine hlt_y.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
    filter_upwards [hev ε hε] with i hi
    exact le_iInf fun x ↦ le_iInf fun hx ↦ ENNReal.ofReal_le_ofReal (hi x hx)

/-- Asymptotic upper-bound corollary of the ascending-chain `liminf` formula: if `0 ≤ c` and for
every `ε > 0` frequently many shells `S (i + 1) \ S i` contain an element of height `< c + ε`,
then `Nor(⋃ i, S i, 𝔥) ≤ ENNReal.ofReal c`. -/
theorem northcottNumber_iUnion_le_ofReal_of_frequently {S : ℕ → Set α} {𝔥 : α → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hmono : Monotone S) (hN : ∀ i, HasNorthcottSetProperty (S i) 𝔥)
    (hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in atTop, ∃ x ∈ S (i + 1) \ S i, 𝔥 x < c + ε) :
    northcottNumber (⋃ i, S i) 𝔥 ≤ ENNReal.ofReal c := by
  rw [northcottNumber_iUnion_eq_liminf hmono hN]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hfreq' : ∃ᶠ i in atTop,
      (⨅ x ∈ S (i + 1) \ S i, ENNReal.ofReal (𝔥 x)) ≤ ENNReal.ofReal c + ε := by
    refine (hfreq (ε : ℝ) (NNReal.coe_pos.mpr hε)).mono fun i ⟨x, hx, hlt⟩ ↦ ?_
    calc (⨅ y ∈ S (i + 1) \ S i, ENNReal.ofReal (𝔥 y))
        ≤ ENNReal.ofReal (𝔥 x) := iInf_le_of_le x (iInf_le _ hx)
      _ ≤ ENNReal.ofReal (c + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hlt.le
      _ = ENNReal.ofReal c + ε := by
          rw [ENNReal.ofReal_add hc (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
  exact liminf_le_of_frequently_le' hfreq'

end AscendingChain

/-! ### Projective relative degree over an intermediate field -/

section ProjectiveDegree

variable {Ω : Type*} [Field Ω] [CharZero Ω]

/-- The intrinsic projective ratio field `L(v_j / v_i : v_i ≠ 0) : IntermediateField L Ω`
generated over `L` by all pairwise ratios of coordinates of `v` with nonzero denominator. -/
def projRatioField (L : IntermediateField ℚ Ω) {ι : Type*} (v : ι → Ω) :
    IntermediateField L Ω :=
  IntermediateField.adjoin L {x : Ω | ∃ i j : ι, v i ≠ 0 ∧ x = v j / v i}

theorem projRatioField_def (L : IntermediateField ℚ Ω) {ι : Type*} (v : ι → Ω) :
    projRatioField L v =
      IntermediateField.adjoin L {x : Ω | ∃ i j : ι, v i ≠ 0 ∧ x = v j / v i} := by rfl

@[simp]
theorem projRatioField_zero (L : IntermediateField ℚ Ω) (ι : Type*) :
    projRatioField L (0 : ι → Ω) = ⊥ := by
  have hemp : {x : Ω | ∃ i j : ι, (0 : ι → Ω) i ≠ 0 ∧ x = (0 : ι → Ω) j / (0 : ι → Ω) i} = ∅ := by
    ext x; simp
  rw [projRatioField_def, hemp, IntermediateField.adjoin_empty]

/-- At any nonzero coordinate `v i ≠ 0`, `projRatioField L v` equals the field generated over `L`
by the ratios `v j / v i` (`j : ι`), showing independence of the chosen nonzero coordinate. -/
theorem projRatioField_of_ne_zero (L : IntermediateField ℚ Ω) {ι : Type*} {v : ι → Ω} {i : ι}
    (hi : v i ≠ 0) :
    projRatioField L v = IntermediateField.adjoin L (Set.range fun j ↦ v j / v i) := by
  rw [projRatioField_def]
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i', j, hi', rfl⟩
    have hj_mem : v j / v i ∈ IntermediateField.adjoin L (Set.range fun k ↦ v k / v i) :=
      IntermediateField.subset_adjoin L _ ⟨j, rfl⟩
    have hi'_mem : v i' / v i ∈ IntermediateField.adjoin L (Set.range fun k ↦ v k / v i) :=
      IntermediateField.subset_adjoin L _ ⟨i', rfl⟩
    have hdiv : v j / v i' = (v j / v i) / (v i' / v i) := by field_simp [hi, hi']
    rw [hdiv]
    exact div_mem hj_mem hi'_mem
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact IntermediateField.subset_adjoin L _ ⟨i, j, hi, rfl⟩

@[simp]
theorem projRatioField_smul (L : IntermediateField ℚ Ω) {ι : Type*} {c : Ω} (hc : c ≠ 0)
    (v : ι → Ω) :
    projRatioField L (c • v) = projRatioField L v := by
  rw [projRatioField_def, projRatioField_def]
  congr 1
  ext x
  constructor
  · rintro ⟨i, j, hci, rfl⟩
    exact ⟨i, j, right_ne_zero_of_mul hci, mul_div_mul_left _ _ hc⟩
  · rintro ⟨i, j, hi, rfl⟩
    exact ⟨i, j, mul_ne_zero hc hi, (mul_div_mul_left _ _ hc).symm⟩

/-- Over an algebraic extension `Ω` of `ℚ`, `projRatioField L v` is finite-dimensional over `L`
whenever the coordinate index type `ι` is finite. -/
instance instFiniteDimensionalProjRatioField [Algebra.IsAlgebraic ℚ Ω]
    (L : IntermediateField ℚ Ω) {ι : Type*} [Finite ι] (v : ι → Ω) :
    FiniteDimensional L (projRatioField L v) := by
  rw [projRatioField_def]
  have hsub : {x : Ω | ∃ i j : ι, v i ≠ 0 ∧ x = v j / v i} ⊆
      Set.range (fun p : ι × ι ↦ v p.2 / v p.1) := by
    rintro _ ⟨i, j, _, rfl⟩; exact ⟨(i, j), rfl⟩
  have : Finite {x : Ω | ∃ i j : ι, v i ≠ 0 ∧ x = v j / v i} :=
    ((Set.finite_range _).subset hsub).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ ↦
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral).tower_top

/-- The projective relative degree `deg_L(v) = [L(v_j / v_i : v_i ≠ 0) : L]` of a tuple
`v : ι → Ω` over `L : IntermediateField ℚ Ω` (with `projDeg L 0 = 1`). -/
noncomputable def projDeg (L : IntermediateField ℚ Ω) {ι : Type*} (v : ι → Ω) : ℕ :=
  finrank L (projRatioField L v)

theorem projDeg_def (L : IntermediateField ℚ Ω) {ι : Type*} (v : ι → Ω) :
    projDeg L v = finrank L (projRatioField L v) := by rfl

@[simp]
theorem projDeg_zero (L : IntermediateField ℚ Ω) {ι : Type*} :
    projDeg L (0 : ι → Ω) = 1 := by
  rw [projDeg_def, projRatioField_zero]
  exact IntermediateField.finrank_bot

/-- Independence of the chosen nonzero coordinate in `projDeg L v`: for any `i` with `v i ≠ 0`,
`projDeg L v = [L(v_j / v_i : j) : L]`. -/
theorem projDeg_of_ne_zero (L : IntermediateField ℚ Ω) {ι : Type*} {v : ι → Ω} {i : ι}
    (hi : v i ≠ 0) :
    projDeg L v = finrank L (IntermediateField.adjoin L (Set.range fun j ↦ v j / v i)) := by
  rw [projDeg_def, projRatioField_of_ne_zero L hi]

@[simp]
theorem projDeg_smul (L : IntermediateField ℚ Ω) {ι : Type*} {c : Ω} (hc : c ≠ 0) (v : ι → Ω) :
    projDeg L (c • v) = projDeg L v := by
  rw [projDeg_def, projRatioField_smul L hc v, ← projDeg_def]

/-- Over an algebraic extension of `ℚ`, `projDeg L v` is strictly positive for any finite tuple. -/
theorem projDeg_pos [Algebra.IsAlgebraic ℚ Ω] (L : IntermediateField ℚ Ω) {ι : Type*} [Finite ι]
    (v : ι → Ω) : 0 < projDeg L v := by
  rw [projDeg_def]
  exact finrank_pos

@[simp]
theorem projDeg_pair_one (L : IntermediateField ℚ Ω) (a : Ω) :
    projDeg L ![a, 1] = finrank L L⟮a⟯ := by
  have h1 : (![a, 1] : Fin 2 → Ω) 1 ≠ 0 := one_ne_zero
  rw [projDeg_of_ne_zero L h1]
  have heq : IntermediateField.adjoin L (Set.range fun j : Fin 2 ↦ ![a, 1] j / ![a, 1] 1) =
      L⟮a⟯ := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · simpa using IntermediateField.mem_adjoin_simple_self L a
      · simp [one_mem]
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact IntermediateField.subset_adjoin L _ ⟨0, by simp⟩
  rw [heq]

end ProjectiveDegree

end Height

namespace Projectivization

section RelDeg

variable {Ω : Type*} [Field Ω] [CharZero Ω]

/-- Relative projective degree `deg_L(p)` of a projective point `p : Projectivization Ω (ι → Ω)`
over `L : IntermediateField ℚ Ω`, descending `Height.projDeg L`. -/
noncomputable def relDeg (L : IntermediateField ℚ Ω) {ι : Type*}
    (p : Projectivization Ω (ι → Ω)) : ℕ :=
  Height.projDeg L p.rep

theorem relDeg_def (L : IntermediateField ℚ Ω) {ι : Type*}
    (p : Projectivization Ω (ι → Ω)) :
    p.relDeg L = Height.projDeg L p.rep := by rfl

@[simp, grind =]
theorem relDeg_mk (L : IntermediateField ℚ Ω) {ι : Type*} {v : ι → Ω} (hv : v ≠ 0) :
    (mk Ω v hv).relDeg L = Height.projDeg L v := by
  obtain ⟨u, hu⟩ := exists_smul_eq_mk_rep Ω v hv
  rw [relDeg_def, ← hu, Units.smul_def, Height.projDeg_smul L u.ne_zero v]

/-- Over an algebraic extension of `ℚ`, `p.relDeg L` is strictly positive for any finite index
type `ι`. -/
theorem relDeg_pos [Algebra.IsAlgebraic ℚ Ω] (L : IntermediateField ℚ Ω) {ι : Type*} [Finite ι]
    (p : Projectivization Ω (ι → Ω)) : 0 < p.relDeg L := by
  rw [relDeg_def]
  exact Height.projDeg_pos L p.rep

end RelDeg

end Projectivization

/-! ### Bounded-degree sets and the Dvornicich–Zannier Northcott theorem -/

namespace Height

section BoundedDegree

variable {Ω : Type*} [Field Ω] [CharZero Ω]

/-- The set `L^(N) = {a ∈ Ω | [L(a) : L] ≤ N}` of elements of `Ω` whose simple extension over
`L : IntermediateField ℚ Ω` has `finrank` at most `N`. -/
def boundedDegreeSet (L : IntermediateField ℚ Ω) (N : ℕ) : Set Ω := {a : Ω | finrank L L⟮a⟯ ≤ N}

theorem boundedDegreeSet_def (L : IntermediateField ℚ Ω) (N : ℕ) :
    boundedDegreeSet L N = {a : Ω | finrank L L⟮a⟯ ≤ N} := by rfl

@[simp, grind =]
theorem mem_boundedDegreeSet {L : IntermediateField ℚ Ω} {N : ℕ} {a : Ω} :
    a ∈ boundedDegreeSet L N ↔ finrank L L⟮a⟯ ≤ N := by rfl

/-- `boundedDegreeSet L N` is monotone in the degree bound `N`. -/
theorem boundedDegreeSet_mono (L : IntermediateField ℚ Ω) {M N : ℕ} (h : M ≤ N) :
    boundedDegreeSet L M ⊆ boundedDegreeSet L N :=
  fun _ ha ↦ (mem_boundedDegreeSet.mp ha).trans h

/-- For `N ≥ 1`, `L` is contained in `boundedDegreeSet L N`. -/
theorem subset_boundedDegreeSet (L : IntermediateField ℚ Ω) {N : ℕ} (hN : 1 ≤ N) :
    (L : Set Ω) ⊆ boundedDegreeSet L N := by
  intro a ha
  rw [mem_boundedDegreeSet]
  have hbot : L⟮a⟯ = ⊥ :=
    IntermediateField.adjoin_simple_eq_bot_iff.mpr
      (IntermediateField.mem_bot.mpr ⟨⟨a, ha⟩, rfl⟩)
  rw [hbot, IntermediateField.finrank_bot]
  exact hN

section Algebraic

variable [Algebra.IsAlgebraic ℚ Ω]

private lemma isIntegral_over_intermediateField (L : IntermediateField ℚ Ω) (a : Ω) :
    IsIntegral L a :=
  ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).isIntegral).tower_top

@[simp]
theorem boundedDegreeSet_zero (L : IntermediateField ℚ Ω) :
    boundedDegreeSet L 0 = ∅ := by
  ext a
  simp only [mem_boundedDegreeSet, Set.mem_empty_iff_false, iff_false, not_le]
  have : FiniteDimensional L L⟮a⟯ :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_over_intermediateField L a)
  exact finrank_pos

@[simp]
theorem boundedDegreeSet_one (L : IntermediateField ℚ Ω) :
    boundedDegreeSet L 1 = (L : Set Ω) := by
  apply Set.Subset.antisymm _ (subset_boundedDegreeSet L le_rfl)
  intro a ha
  rw [mem_boundedDegreeSet] at ha
  have : FiniteDimensional L L⟮a⟯ :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_over_intermediateField L a)
  have hfin : finrank L L⟮a⟯ = 1 := le_antisymm ha finrank_pos
  have hbot : (⊥ : IntermediateField L Ω) = L⟮a⟯ := by
    apply IntermediateField.eq_of_le_of_finrank_eq bot_le
    rw [IntermediateField.finrank_bot, hfin]
  obtain ⟨b, rfl⟩ :=
    IntermediateField.mem_bot.mp (hbot ▸ IntermediateField.mem_adjoin_simple_self L a)
  exact b.property

/-- Enlarging the base field `L₁ ≤ L₂` shrinks `[L(a) : L]` and enlarges `boundedDegreeSet`. -/
theorem boundedDegreeSet_mono_field {L₁ L₂ : IntermediateField ℚ Ω} (h : L₁ ≤ L₂) (N : ℕ) :
    boundedDegreeSet L₁ N ⊆ boundedDegreeSet L₂ N := by
  intro a ha
  rw [mem_boundedDegreeSet] at ha ⊢
  have ha₁ : IsIntegral L₁ a := isIntegral_over_intermediateField L₁ a
  have ha₂ : IsIntegral L₂ a := isIntegral_over_intermediateField L₂ a
  rw [IntermediateField.adjoin.finrank ha₁] at ha
  rw [IntermediateField.adjoin.finrank ha₂]
  let φ : L₁ →+* L₂ := (IntermediateField.inclusion h).toRingHom
  let p : L₂[X] := (minpoly L₁ a).map φ
  have hp_monic : p.Monic := (minpoly.monic ha₁).map φ
  have hp_aeval : aeval a p = 0 := by
    rw [aeval_def, eval₂_map]
    have hcomp : (algebraMap L₂ Ω).comp φ = algebraMap L₁ Ω := rfl
    rw [hcomp, ← aeval_def, minpoly.aeval]
  calc (minpoly L₂ a).natDegree
      ≤ p.natDegree := Polynomial.natDegree_le_of_dvd (minpoly.dvd L₂ a hp_aeval) hp_monic.ne_zero
    _ = (minpoly L₁ a).natDegree := (minpoly.monic ha₁).natDegree_map φ
    _ ≤ N := ha

end Algebraic

private lemma isAlgebraic_multiset_prod {F : Type*} [Field F] [CharZero F] {t : Multiset F}
    (ht : ∀ x ∈ t, IsAlgebraic ℚ x) : IsAlgebraic ℚ t.prod := by
  induction t using Multiset.induction_on with
  | empty => simpa using isAlgebraic_one (R := ℚ) (A := F)
  | cons x s ih =>
      rw [Multiset.prod_cons]
      exact (ht x (Multiset.mem_cons_self x s)).mul
        (ih fun y hy ↦ ht y (Multiset.mem_cons_of_mem hy))

private lemma absLogHeight₁_multiset_prod_le {F : Type*} [Field F] [CharZero F] {t : Multiset F}
    (ht : ∀ x ∈ t, IsAlgebraic ℚ x) :
    NumberField.absLogHeight₁ t.prod ≤ (t.map NumberField.absLogHeight₁).sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
      have hx : IsAlgebraic ℚ x := ht x (Multiset.mem_cons_self x s)
      have hs : ∀ y ∈ s, IsAlgebraic ℚ y := fun y hy ↦ ht y (Multiset.mem_cons_of_mem hy)
      rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
      linarith [NumberField.absLogHeight₁_mul_le hx (isAlgebraic_multiset_prod hs), ih hs]

private lemma isAlgebraic_multiset_sum {F : Type*} [Field F] [CharZero F] {u : Multiset F}
    (hu : ∀ x ∈ u, IsAlgebraic ℚ x) : IsAlgebraic ℚ u.sum := by
  induction u using Multiset.induction_on with
  | empty => simpa using isAlgebraic_zero (R := ℚ) (A := F)
  | cons x s ih =>
      rw [Multiset.sum_cons]
      exact (hu x (Multiset.mem_cons_self x s)).add
        (ih fun y hy ↦ hu y (Multiset.mem_cons_of_mem hy))

private lemma absLogHeight₁_multiset_sum_le {F : Type*} [Field F] [CharZero F] {u : Multiset F}
    (hu : ∀ x ∈ u, IsAlgebraic ℚ x) :
    NumberField.absLogHeight₁ u.sum ≤
      u.card * Real.log 2 + (u.map NumberField.absLogHeight₁).sum := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
      have hx : IsAlgebraic ℚ x := hu x (Multiset.mem_cons_self x s)
      have hs : ∀ y ∈ s, IsAlgebraic ℚ y := fun y hy ↦ hu y (Multiset.mem_cons_of_mem hy)
      rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.map_cons,
        Multiset.sum_cons]
      linarith [NumberField.absLogHeight₁_add_le hx (isAlgebraic_multiset_sum hs), ih hs]

private lemma absLogHeight₁_multiset_esymm_le {F : Type*} [Field F] [CharZero F] {s : Multiset F}
    {N m : ℕ} {B : ℝ} (hB : 0 ≤ B) (hcard : s.card ≤ N) (halg : ∀ r ∈ s, IsAlgebraic ℚ r)
    (hht : ∀ r ∈ s, NumberField.absLogHeight₁ r ≤ B) :
    NumberField.absLogHeight₁ (s.esymm m) ≤ (2 ^ N : ℝ) * (Real.log 2 + N * B) := by
  rcases lt_or_ge s.card m with hm | hm
  · have hzero : s.powersetCard m = 0 :=
      Multiset.card_eq_zero.mp (by rw [Multiset.card_powersetCard, Nat.choose_eq_zero_of_lt hm])
    rw [Multiset.esymm, hzero, Multiset.map_zero, Multiset.sum_zero, NumberField.absLogHeight₁_zero]
    positivity
  · rw [Multiset.esymm]
    let u := (s.powersetCard m).map Multiset.prod
    have hu_alg : ∀ y ∈ u, IsAlgebraic ℚ y := by
      intro y hy
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hy
      have hts : t ≤ s := (Multiset.mem_powersetCard.mp ht).1
      exact isAlgebraic_multiset_prod fun r hr ↦ halg r (Multiset.mem_of_le hts hr)
    have hu_ht : ∀ y ∈ u, NumberField.absLogHeight₁ y ≤ N * B := by
      intro y hy
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hy
      obtain ⟨hts, htc⟩ := Multiset.mem_powersetCard.mp ht
      calc NumberField.absLogHeight₁ t.prod
          ≤ (t.map NumberField.absLogHeight₁).sum :=
            absLogHeight₁_multiset_prod_le fun r hr ↦ halg r (Multiset.mem_of_le hts hr)
        _ ≤ (t.map fun _ ↦ B).sum :=
            Multiset.sum_map_le_sum_map _ _ fun r hr ↦ hht r (Multiset.mem_of_le hts hr)
        _ = m * B := by simp [htc]
        _ ≤ N * B := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm.trans hcard)) hB
    have hcard_u : (u.card : ℝ) ≤ 2 ^ N := by
      simp only [u, Multiset.card_map, Multiset.card_powersetCard]
      calc (s.card.choose m : ℝ)
          ≤ (2 ^ s.card : ℕ) := Nat.cast_le.mpr (Nat.choose_le_two_pow s.card m)
        _ ≤ (2 ^ N : ℕ) := Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hcard)
        _ = 2 ^ N := by push_cast; rfl
    have hsum_u : (u.map NumberField.absLogHeight₁).sum ≤ u.card * (N * B) :=
      (Multiset.sum_map_le_sum_map _ _ hu_ht).trans_eq (by simp)
    calc NumberField.absLogHeight₁ u.sum
        ≤ u.card * Real.log 2 + (u.map NumberField.absLogHeight₁).sum :=
          absLogHeight₁_multiset_sum_le hu_alg
      _ ≤ u.card * Real.log 2 + u.card * (N * B) := by linarith
      _ = u.card * (Real.log 2 + N * B) := (mul_add _ _ _).symm
      _ ≤ (2 ^ N : ℝ) * (Real.log 2 + N * B) :=
          mul_le_mul_of_nonneg_right hcard_u (by positivity)

/-- **Dvornicich–Zannier Bounded-Degree Northcott Theorem (scalar form)**: if an intermediate field
`L : IntermediateField ℚ Ω` inside an algebraic extension `Ω / ℚ` satisfies the `h`-Northcott
property for `NumberField.absLogHeight₁`, then for every `N : ℕ`, `boundedDegreeSet L N` (`L^(N)`)
also satisfies the `h`-Northcott property. -/
theorem hasNorthcottSetProperty_boundedDegreeSet [Algebra.IsAlgebraic ℚ Ω]
    {L : IntermediateField ℚ Ω} (hL : HasNorthcottSetProperty (L : Set Ω) NumberField.absLogHeight₁)
    (N : ℕ) :
    HasNorthcottSetProperty (boundedDegreeSet L N) NumberField.absLogHeight₁ := by
  rw [hasNorthcottSetProperty_iff_forall_finite_le]
  intro B
  let B' := max B 0
  have hB' : 0 ≤ B' := le_max_right B 0
  let M : ℝ := (2 ^ N : ℝ) * (Real.log 2 + N * B')
  have hM : 0 ≤ M := by positivity
  let C_L : Set L := {c : L | NumberField.absLogHeight₁ (c : Ω) ≤ M}
  have hC_L : C_L.Finite :=
    ((hL.finite_le M).preimage Subtype.val_injective.injOn).subset fun c hc ↦ ⟨c.property, hc⟩
  let P_set : Set L[X] :=
    {f : L[X] | f ≠ 0 ∧ f.natDegree ≤ N ∧ ∀ k : Fin (N + 1), f.coeff k ∈ C_L}
  have hP_fin : P_set.Finite := by
    let φ : L[X] → (Fin (N + 1) → L) := fun f k ↦ f.coeff k
    have hpi : {w : Fin (N + 1) → L | ∀ k, w k ∈ C_L}.Finite := Set.Finite.pi' fun _ ↦ hC_L
    have hmaps : Set.MapsTo φ P_set {w : Fin (N + 1) → L | ∀ k, w k ∈ C_L} :=
      fun _ ⟨_, _, hc⟩ ↦ hc
    have hinj : Set.InjOn φ P_set := by
      rintro f₁ ⟨_, hd₁, _⟩ f₂ ⟨_, hd₂, _⟩ hφ
      refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun k ↦ ?_)
      rcases le_or_gt k N with hk | hk
      · exact congrFun hφ ⟨k, Nat.lt_succ_of_le hk⟩
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hd₁.trans_lt hk),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hd₂.trans_lt hk)]
    exact hpi.of_injOn hmaps hinj
  have hroots_fin : (⋃ f ∈ P_set, {a : Ω | aeval a f = 0}).Finite := by
    classical
    refine hP_fin.biUnion fun f ⟨hf_ne, _, _⟩ ↦ ?_
    have hmap_ne : f.map (algebraMap L Ω) ≠ 0 := Polynomial.map_ne_zero hf_ne
    refine ((f.map (algebraMap L Ω)).roots.toFinset.finite_toSet).subset fun a ha ↦ ?_
    rwa [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap_ne, Polynomial.IsRoot,
      Polynomial.eval_map, ← Polynomial.aeval_def]
  refine hroots_fin.subset ?_
  rintro a ⟨ha_deg, ha_ht⟩
  rw [mem_boundedDegreeSet] at ha_deg
  have ha_ht' : NumberField.absLogHeight₁ a ≤ B' := ha_ht.trans (le_max_left B 0)
  have ha_int : IsIntegral L a := isIntegral_over_intermediateField L a
  set f : L[X] := minpoly L a with hf_def
  have hf_monic : f.Monic := minpoly.monic ha_int
  have hf_irr : Irreducible f := minpoly.irreducible ha_int
  have hf_deg : f.natDegree ≤ N := by rwa [← IntermediateField.adjoin.finrank ha_int]
  refine Set.mem_iUnion₂.mpr ⟨f, ⟨hf_monic.ne_zero, hf_deg, fun k ↦ ?_⟩, minpoly.aeval L a⟩
  rcases lt_or_ge f.natDegree k with hlt | hle
  · simp [C_L, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, hM]
  · let K := f.SplittingField
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
    let g : K[X] := f.map (algebraMap L K)
    have hg_splits : g.Splits := Polynomial.SplittingField.splits f
    have hg_monic : g.Monic := hf_monic.map (algebraMap L K)
    have hg_deg : g.natDegree = f.natDegree := hf_monic.natDegree_map (algebraMap L K)
    have hroot_props : ∀ r ∈ g.roots,
        IsAlgebraic ℚ r ∧ NumberField.absLogHeight₁ r ≤ B' := by
      intro r hr
      have hr_eval : aeval r f = 0 := by
        rw [aeval_def, ← eval_map]
        exact (Polynomial.mem_roots hg_monic.ne_zero).mp hr
      have hr_int : IsIntegral L r := ⟨f, hf_monic, hr_eval⟩
      have hmin_eq : minpoly L a = minpoly L r :=
        hf_def.symm.trans (minpoly.eq_of_irreducible_of_monic hf_irr hr_eval hf_monic)
      let e : L⟮a⟯ ≃ₐ[L] L⟮r⟯ :=
        (IntermediateField.adjoinRootEquivAdjoin L ha_int).symm.trans <|
          (AdjoinRoot.algEquivOfEq L (minpoly L a) (minpoly L r) hmin_eq).trans
            (IntermediateField.adjoinRootEquivAdjoin L hr_int)
      have he_gen : e (AdjoinSimple.gen L a) = AdjoinSimple.gen L r := by
        simp [e, IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen,
          AdjoinRoot.algEquivOfEq_root, IntermediateField.adjoinRootEquivAdjoin_apply_root]
      have hgen_a_int : IsIntegral ℚ (AdjoinSimple.gen L a) :=
        (isIntegral_algHom_iff (L⟮a⟯).val.toRatAlgHom (L⟮a⟯).val.injective).mp
          (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).isIntegral
      have hgen_r_int : IsIntegral ℚ (AdjoinSimple.gen L r) := by
        rw [← he_gen]
        exact hgen_a_int.map e.toRingEquiv.toRingHom.toRatAlgHom
      have hr_int_Q : IsIntegral ℚ r := hgen_r_int.map (L⟮r⟯).val.toRatAlgHom
      have hmap_r : NumberField.absLogHeight₁ ((L⟮r⟯).val.toRingHom (AdjoinSimple.gen L r)) =
          NumberField.absLogHeight₁ (AdjoinSimple.gen L r) :=
        NumberField.absLogHeight₁_map (L⟮r⟯).val.toRingHom (AdjoinSimple.gen L r)
      have hmap_e : NumberField.absLogHeight₁ (e.toRingEquiv.toRingHom (AdjoinSimple.gen L a)) =
          NumberField.absLogHeight₁ (AdjoinSimple.gen L a) :=
        NumberField.absLogHeight₁_map e.toRingEquiv.toRingHom (AdjoinSimple.gen L a)
      have hmap_a : NumberField.absLogHeight₁ ((L⟮a⟯).val.toRingHom (AdjoinSimple.gen L a)) =
          NumberField.absLogHeight₁ (AdjoinSimple.gen L a) :=
        NumberField.absLogHeight₁_map (L⟮a⟯).val.toRingHom (AdjoinSimple.gen L a)
      have hht_eq : NumberField.absLogHeight₁ r = NumberField.absLogHeight₁ a := by
        have h1 : NumberField.absLogHeight₁ r = NumberField.absLogHeight₁ (AdjoinSimple.gen L r) :=
          hmap_r
        have h2 : NumberField.absLogHeight₁ (AdjoinSimple.gen L r) =
            NumberField.absLogHeight₁ (AdjoinSimple.gen L a) := by
          rw [← he_gen]
          exact hmap_e
        have h3 : NumberField.absLogHeight₁ a = NumberField.absLogHeight₁ (AdjoinSimple.gen L a) :=
          hmap_a
        exact h1.trans (h2.trans h3.symm)
      exact ⟨hr_int_Q.isAlgebraic, hht_eq ▸ ha_ht'⟩
    have hcoeff : g.coeff k = (-1) ^ (g.natDegree - k) * g.roots.esymm (g.natDegree - k) := by
      have hv := Polynomial.coeff_eq_esymm_roots_of_splits hg_splits (hg_deg.symm ▸ hle)
      rwa [hg_monic.leadingCoeff, one_mul] at hv
    have hmap_L : NumberField.absLogHeight₁ (L.val.toRingHom (f.coeff k)) =
        NumberField.absLogHeight₁ (f.coeff k) :=
      NumberField.absLogHeight₁_map L.val.toRingHom (f.coeff k)
    have hmap_K : NumberField.absLogHeight₁ (algebraMap L K (f.coeff k)) =
        NumberField.absLogHeight₁ (f.coeff k) :=
      NumberField.absLogHeight₁_map (algebraMap L K) (f.coeff k)
    have hht_coeff : NumberField.absLogHeight₁ ((f.coeff k : L) : Ω) =
        NumberField.absLogHeight₁ (g.roots.esymm (g.natDegree - k)) := by
      have h1 : NumberField.absLogHeight₁ ((f.coeff k : L) : Ω) =
          NumberField.absLogHeight₁ (g.coeff k) := by
        calc NumberField.absLogHeight₁ ((f.coeff k : L) : Ω)
            = NumberField.absLogHeight₁ (f.coeff k) := hmap_L
          _ = NumberField.absLogHeight₁ (algebraMap L K (f.coeff k)) := hmap_K.symm
          _ = NumberField.absLogHeight₁ (g.coeff k) := by rw [Polynomial.coeff_map]
      rw [h1, hcoeff]
      rcases neg_one_pow_eq_or K (g.natDegree - k) with hsign | hsign <;>
        simp [hsign, NumberField.absLogHeight₁_neg]
    have hcard_roots : g.roots.card ≤ N := by
      rw [← hg_splits.natDegree_eq_card_roots, hg_deg]
      exact hf_deg
    change NumberField.absLogHeight₁ ((f.coeff k : L) : Ω) ≤ M
    rw [hht_coeff]
    exact absLogHeight₁_multiset_esymm_le hB' hcard_roots (fun r hr ↦ (hroot_props r hr).1)
      (fun r hr ↦ (hroot_props r hr).2)

/-- **Dvornicich–Zannier Bounded-Degree Northcott Theorem (projective form)**: over an algebraic
extension `Ω / ℚ` and any `h`-Northcott intermediate field `L`, for every finite index type `ι` and
every `N : ℕ`, the set `{p : Projectivization Ω (ι → Ω) | p.relDeg L ≤ N}` satisfies the Northcott
property with respect to the projective logarithmic Weil height
`p ↦ Real.log (TauCeti.absoluteProjectiveTupleHeight p.rep)`. -/
theorem hasNorthcottSetProperty_relDeg_le [Algebra.IsAlgebraic ℚ Ω] {ι : Type*} [Finite ι]
    {L : IntermediateField ℚ Ω} (hL : HasNorthcottSetProperty (L : Set Ω) NumberField.absLogHeight₁)
    (N : ℕ) :
    HasNorthcottSetProperty {p : Projectivization Ω (ι → Ω) | p.relDeg L ≤ N}
      (fun p ↦ Real.log (TauCeti.absoluteProjectiveTupleHeight p.rep)) := by
  rw [hasNorthcottSetProperty_iff_forall_finite_le]
  intro B
  have hS : {a ∈ boundedDegreeSet L N | NumberField.absLogHeight₁ a ≤ B}.Finite :=
    (hasNorthcottSetProperty_boundedDegreeSet hL N).finite_le B
  have hpi : {v : ι → Ω | ∀ j, v j ∈ boundedDegreeSet L N ∧
      NumberField.absLogHeight₁ (v j) ≤ B}.Finite :=
    Set.Finite.pi' fun _ ↦ hS
  have hsub_ne : (Subtype.val ⁻¹' {v : ι → Ω | ∀ j, v j ∈ boundedDegreeSet L N ∧
      NumberField.absLogHeight₁ (v j) ≤ B} : Set {w : ι → Ω // w ≠ 0}).Finite :=
    hpi.preimage Subtype.val_injective.injOn
  refine (hsub_ne.image (Projectivization.mk' Ω)).subset ?_
  rintro p ⟨hp_deg, hp_ht⟩
  obtain ⟨v, hv, i₀, hi₀, hratio, hmk⟩ := Projectivization.exists_rep_apply_eq_one p
  refine ⟨⟨v, hv⟩, fun j ↦ ⟨?_, ?_⟩, hmk⟩
  · rw [mem_boundedDegreeSet]
    have hv_deg : projDeg L v ≤ N := by
      change p.relDeg L ≤ N at hp_deg
      rwa [← hmk, Projectivization.relDeg_mk L hv] at hp_deg
    have hv_i0 : v i₀ ≠ 0 := hi₀ ▸ one_ne_zero
    rw [projDeg_of_ne_zero L hv_i0] at hv_deg
    have hle_field : L⟮v j⟯ ≤ IntermediateField.adjoin L (Set.range fun k ↦ v k / v i₀) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact IntermediateField.subset_adjoin L _ ⟨j, by simp [hi₀]⟩
    have : FiniteDimensional L (IntermediateField.adjoin L (Set.range fun k ↦ v k / v i₀)) := by
      rw [← projRatioField_of_ne_zero L hv_i0]
      infer_instance
    exact (Submodule.finrank_mono
      (show L⟮v j⟯.toSubmodule ≤ (IntermediateField.adjoin L _).toSubmodule from hle_field)).trans
      hv_deg
  · have hv_smul : v = (p.rep i₀)⁻¹ • p.rep := by
      ext k; rw [hratio k, Pi.smul_apply, smul_eq_mul]
    have hp_i0 : p.rep i₀ ≠ 0 := by
      intro h0
      have hv0 : v i₀ = 0 := by rw [hratio i₀, h0, mul_zero]
      exact one_ne_zero (hi₀.symm.trans hv0)
    have hht_v : TauCeti.absoluteProjectiveTupleHeight v =
        TauCeti.absoluteProjectiveTupleHeight p.rep := by
      rw [hv_smul]
      exact TauCeti.absoluteProjectiveTupleHeight_smul p.rep (inv_ne_zero hp_i0)
        (Algebra.IsAlgebraic.isAlgebraic _)
    have hcomp : v ∘ ![j, i₀] = ![v j, 1] := by ext k; fin_cases k <;> simp [hi₀]
    have hle_mul : NumberField.absMulHeight₁ (v j) ≤
        TauCeti.absoluteProjectiveTupleHeight p.rep := by
      rw [TauCeti.absMulHeight₁_eq_absoluteProjectiveTupleHeight, ← hcomp, ← hht_v]
      exact TauCeti.absoluteProjectiveTupleHeight_comp_le
        (fun k ↦ Algebra.IsAlgebraic.isAlgebraic (v k)) ![j, i₀]
    have hpos_mul : 0 < NumberField.absMulHeight₁ (v j) := by
      rw [TauCeti.absMulHeight₁_eq_absoluteProjectiveTupleHeight]
      exact TauCeti.absoluteProjectiveTupleHeight_pos ![v j, 1]
    exact (Real.log_le_log hpos_mul hle_mul).trans hp_ht

/-! ### Finite-dimensional intermediate fields and concrete Northcott-number benchmarks -/

/-- Every finite-dimensional intermediate field `L` over `ℚ` inside a characteristic-zero field `Ω`
satisfies `HasNorthcottSetProperty` with respect to `NumberField.absLogHeight₁`. -/
theorem hasNorthcottSetProperty_coe_of_finiteDimensional (L : IntermediateField ℚ Ω)
    [FiniteDimensional ℚ L] :
    HasNorthcottSetProperty (L : Set Ω) NumberField.absLogHeight₁ := by
  let _ : NumberField L := {}
  rw [hasNorthcottSetProperty_iff_forall_finite_le]
  intro B
  have hfin : {x : L | logHeight₁ x ≤ B * finrank ℚ L}.Finite :=
    Northcott.finite_le (h := logHeight₁ (K := L)) (B * finrank ℚ L)
  refine (hfin.image Subtype.val).subset ?_
  rintro a ⟨haL, hle⟩
  refine ⟨⟨a, haL⟩, ?_, rfl⟩
  have hpos : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.mpr finrank_pos
  have hmap : NumberField.absLogHeight₁ a = NumberField.absLogHeight₁ (⟨a, haL⟩ : L) :=
    NumberField.absLogHeight₁_map L.val.toRingHom ⟨a, haL⟩
  have heq : NumberField.absLogHeight₁ a = logHeight₁ (⟨a, haL⟩ : L) / finrank ℚ L :=
    hmap.trans (NumberField.absLogHeight₁_eq_div (⟨a, haL⟩ : L))
  exact (div_le_iff₀ hpos).mp (heq ▸ hle)

/-- The rational base field `⊥ : IntermediateField ℚ Ω` inside any characteristic-zero field `Ω`
satisfies `HasNorthcottSetProperty` with respect to `NumberField.absLogHeight₁`. -/
theorem hasNorthcottSetProperty_bot :
    HasNorthcottSetProperty ((⊥ : IntermediateField ℚ Ω) : Set Ω) NumberField.absLogHeight₁ :=
  hasNorthcottSetProperty_coe_of_finiteDimensional (⊥ : IntermediateField ℚ Ω)

end BoundedDegree

section Benchmarks

/-- Every number field `K` satisfies `HasNorthcottSetProperty` on `Set.univ` with respect to
`NumberField.absLogHeight₁`. -/
theorem hasNorthcottSetProperty_univ_of_numberField (K : Type*) [Field K] [NumberField K] :
    HasNorthcottSetProperty (Set.univ : Set K) NumberField.absLogHeight₁ := by
  simpa using hasNorthcottSetProperty_coe_of_finiteDimensional (⊤ : IntermediateField ℚ K)

/-- Non-vacuity witness `Nor(ℚ, h) = ⊤`: the rational field has infinite Northcott number with
respect to the absolute logarithmic Weil height. -/
theorem northcottNumber_univ_rat :
    northcottNumber (Set.univ : Set ℚ) NumberField.absLogHeight₁ = ⊤ :=
  hasNorthcottSetProperty_iff.mp (hasNorthcottSetProperty_univ_of_numberField ℚ)

/-- Over any algebraically closed field `Ω` of characteristic zero, the nonzero-height locus
`Set.univ \ Z(Ω, h)` has Northcott number `0`, witnessed by `(n + 2)`-th roots of `2`. -/
theorem northcottNumber_diff_heightZeroSet_univ_of_isAlgClosed (Ω : Type*) [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] :
    northcottNumber ((Set.univ : Set Ω) \ heightZeroSet Set.univ NumberField.absLogHeight₁)
      NumberField.absLogHeight₁ = 0 := by
  choose x hx using fun n : ℕ ↦ IsAlgClosed.exists_pow_nat_eq (2 : Ω) (Nat.succ_pos (n + 1))
  have h2 : NumberField.absLogHeight₁ (2 : Ω) = Real.log 2 := by
    simp
  have hht : ∀ n : ℕ, NumberField.absLogHeight₁ (x n) = Real.log 2 / (n + 2 : ℕ) := by
    intro n
    have hp := NumberField.absLogHeight₁_pow (x n) (n + 2)
    rw [hx n, h2] at hp
    have hpos : (0 : ℝ) < (n + 2 : ℕ) := by positivity
    exact eq_div_of_mul_eq hpos.ne' (by linarith)
  have hinj : Function.Injective x := by
    intro m n hmn
    have heq : Real.log 2 / (m + 2 : ℕ) = Real.log 2 / (n + 2 : ℕ) := by
      rw [← hht m, ← hht n, hmn]
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hm : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hn : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcast : ((n + 2 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) :=
      mul_left_cancel₀ hlog ((div_eq_div_iff hm hn).mp heq)
    exact Nat.add_right_cancel (Nat.cast_injective hcast.symm)
  have hx_mem : ∀ n : ℕ,
      x n ∈ (Set.univ : Set Ω) \ heightZeroSet Set.univ NumberField.absLogHeight₁ := by
    intro n
    rw [mem_diff_heightZeroSet]
    refine ⟨trivial, ?_⟩
    rw [hht n]
    have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  have htend : Tendsto (NumberField.absLogHeight₁ ∘ x) atTop (𝓝 0) := by
    have hfun : (NumberField.absLogHeight₁ ∘ x) =
        fun n : ℕ ↦ Real.log 2 * ((n + 2 : ℕ) : ℝ)⁻¹ := by
      ext n; simp [Function.comp_apply, hht n, div_eq_mul_inv]
    rw [hfun, ← mul_zero (Real.log 2)]
    exact (((tendsto_add_atTop_iff_nat 2).mpr
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop).const_mul _
  have hle := northcottNumber_le_ofReal_of_tendsto_of_injective le_rfl hinj hx_mem htend
  rwa [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hle

/-- Over any algebraically closed field `Ω` of characteristic zero, the full field has Northcott
number `0` with respect to `NumberField.absLogHeight₁`. -/
theorem northcottNumber_univ_of_isAlgClosed (Ω : Type*) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] :
    northcottNumber (Set.univ : Set Ω) NumberField.absLogHeight₁ = 0 := by
  have hle := northcottNumber_anti (Set.sdiff_subset :
    (Set.univ : Set Ω) \ heightZeroSet Set.univ NumberField.absLogHeight₁ ⊆ Set.univ)
    NumberField.absLogHeight₁
  rwa [northcottNumber_diff_heightZeroSet_univ_of_isAlgClosed Ω, nonpos_iff_eq_zero] at hle

/-- Non-vacuity witness `Nor(ℚ̄, h) = 0`: `AlgebraicClosure ℚ` has Northcott number zero with
respect to `NumberField.absLogHeight₁`. -/
theorem northcottNumber_univ_algebraicClosure_rat :
    northcottNumber (Set.univ : Set (AlgebraicClosure ℚ)) NumberField.absLogHeight₁ = 0 :=
  northcottNumber_univ_of_isAlgClosed (AlgebraicClosure ℚ)

/-- `AlgebraicClosure ℚ` fails the `h`-Bogomolov property (and hence also the `h`-Northcott
property). -/
theorem not_hasBogomolovSetProperty_univ_algebraicClosure_rat :
    ¬ HasBogomolovSetProperty (Set.univ : Set (AlgebraicClosure ℚ)) NumberField.absLogHeight₁ := by
  rw [hasBogomolovSetProperty_iff,
    northcottNumber_diff_heightZeroSet_univ_of_isAlgClosed (AlgebraicClosure ℚ)]
  exact lt_irrefl 0

end Benchmarks

end Height
