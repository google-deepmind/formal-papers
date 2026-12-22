/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ChordDiagram.ConnectedSum
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Four-Term Relations, Weight Systems, and Vassiliev Modules

This module formalizes four-term configurations on unoriented chord diagrams
(`Combinatorics.FourTermConfig`, `Combinatorics.IsFourTermTuple`), the four-term relation and
weight systems (`Combinatorics.SatisfiesFourTerm`, `Combinatorics.WeightSystem`), and the
Vassiliev quotient module `Combinatorics.VassilievModule` together with its universal property
identifying weight systems with linear functionals on `VassilievModule k R`.

## Main declarations

* `Combinatorics.FourTermConfig`, `Combinatorics.FourTermConfig.ModelDart`,
  `Combinatorics.FourTermConfig.dartList`, `Combinatorics.FourTermConfig.length_dartList`,
  `Combinatorics.FourTermConfig.nodup_dartList`, `Combinatorics.FourTermConfig.dartEquiv`,
  `Combinatorics.FourTermConfig.modelMatching`, `Combinatorics.FourTermConfig.diagram`,
  `Combinatorics.FourTermConfig.diagram_val_eq_iff`,
  `Combinatorics.FourTermConfig.chordDiagram`:
  parametric model of a four-term configuration of order `n + 2` and its four chord diagrams.
* `Combinatorics.IsFourTermTuple`, `Combinatorics.isFourTermTuple_def`,
  `Combinatorics.SatisfiesFourTerm`, `Combinatorics.satisfiesFourTerm_iff`,
  `Combinatorics.WeightSystem`, `Combinatorics.WeightSystem.satisfiesFourTerm`,
  `Combinatorics.WeightSystem.map_fourTerm`:
  four-term tuples, the four-term relation, and `R`-valued weight systems.
* `Combinatorics.fourTermSubmodule`, `Combinatorics.VassilievModule`,
  `Combinatorics.VassilievModule.of`, `Combinatorics.VassilievModule.fourTerm`,
  `Combinatorics.VassilievModule.liftEquiv`, `Combinatorics.VassilievModule.liftEquiv_of`:
  the Vassiliev quotient module `A_k(R)` and its universal property.

## References

* Sergei Chmutov, *Partial-dual genus polynomial as a weight system*, arXiv:2307.15211 (2023)
  (source licensed under CC0 1.0).
-/

public section

open TauCeti

namespace Combinatorics

/-! ### 1. Four-term configurations of chord diagrams -/

/-- A **four-term configuration** of order `n + 2`: a partition `a + b + c = 2 * n` of the `2 * n`
shared endpoints into three arcs `A, B, C`, together with a perfect matching `matching` of those
`2 * n` shared endpoints. -/
@[ext]
structure FourTermConfig (n : ℕ) where
  /-- Length of the first shared arc `A` (between `r` and `{x, p}`). -/
  a : ℕ
  /-- Length of the middle shared arc `B` (between `p` and `q`). -/
  b : ℕ
  /-- Length of the final shared arc `C` (between `{q, x}` and `r`). -/
  c : ℕ
  /-- The three arc lengths sum to `2 * n`. -/
  sum_eq : a + b + c = 2 * n
  /-- The perfect matching pairing the `2 * n` shared endpoints. -/
  matching : PerfectMatching (Fin (2 * n))

namespace FourTermConfig

/-- Canonical model dart type `Option (Fin 3 ⊕ Fin (2 * n))` for a four-term configuration of
order `n + 2`, where `none` is the moving endpoint `x`, `some (inl 0)` is `r`, `some (inl 1)` is
`p`, `some (inl 2)` is `q`, and `some (inr u)` are the `2 * n` shared endpoints. -/
abbrev ModelDart (n : ℕ) : Type := Option (Fin 3 ⊕ Fin (2 * n))

/-- The four cyclic orderings of `ModelDart n` corresponding to the four terms of `(4T)`:
`0 ↦ D₁` (`x` just before `p`), `1 ↦ D₂` (`x` just after `p`), `2 ↦ D₃` (`x` just before `q`),
and `3 ↦ D₄` (`x` just after `q`). -/
@[expose] def dartList {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4) : List (ModelDart n) :=
  let segA : List (ModelDart n) :=
    (List.finRange cfg.a).map fun i ↦ some (Sum.inr ⟨i.val, by have := cfg.sum_eq; omega⟩)
  let segB : List (ModelDart n) :=
    (List.finRange cfg.b).map fun i ↦ some (Sum.inr ⟨cfg.a + i.val, by have := cfg.sum_eq; omega⟩)
  let segC : List (ModelDart n) :=
    (List.finRange cfg.c).map fun i ↦
      some (Sum.inr ⟨cfg.a + cfg.b + i.val, by have := cfg.sum_eq; omega⟩)
  let mid : List (ModelDart n) := match idx with
    | ⟨0, _⟩ => [none, some (Sum.inl 1)] ++ segB ++ [some (Sum.inl 2)]
    | ⟨1, _⟩ => [some (Sum.inl 1), none] ++ segB ++ [some (Sum.inl 2)]
    | ⟨2, _⟩ => [some (Sum.inl 1)] ++ segB ++ [none, some (Sum.inl 2)]
    | ⟨3, _⟩ => [some (Sum.inl 1)] ++ segB ++ [some (Sum.inl 2), none]
  [some (Sum.inl 0)] ++ segA ++ mid ++ segC

/-- Length of `cfg.dartList idx` equals `2 * (n + 2)`. -/
theorem length_dartList {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4) :
    (cfg.dartList idx).length = 2 * (n + 2) := by
  have h := cfg.sum_eq
  fin_cases idx <;> simp [dartList] <;> omega

private theorem nodup_finRange_inr_zero {n len : ℕ} (hle : len ≤ 2 * n) :
    ((List.finRange len).map fun i ↦
      (some (Sum.inr ⟨i.val, by omega⟩) : ModelDart n)).Nodup := by
  refine (List.nodup_finRange len).map ?_
  intro i j hij
  have hfin : (⟨i.val, by omega⟩ : Fin (2 * n)) = ⟨j.val, by omega⟩ :=
    Sum.inr.inj (Option.some.inj hij)
  exact Fin.ext (@congrArg (Fin (2 * n)) ℕ _ _ Fin.val hfin)

private theorem nodup_finRange_inr {n start len : ℕ} (hle : start + len ≤ 2 * n) :
    ((List.finRange len).map fun i ↦
      (some (Sum.inr ⟨start + i.val, by omega⟩) : ModelDart n)).Nodup := by
  refine (List.nodup_finRange len).map ?_
  intro i j hij
  have hfin : (⟨start + i.val, by omega⟩ : Fin (2 * n)) = ⟨start + j.val, by omega⟩ :=
    Sum.inr.inj (Option.some.inj hij)
  have hv : start + i.val = start + j.val := congrArg Fin.val hfin
  exact Fin.ext (by omega)

private theorem nodup_concat6 {α : Type*} {x₀ x₁ x₂ x₃ : α} {A B C : List α}
    (hA : A.Nodup) (hB : B.Nodup) (hC : C.Nodup)
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (h0A : x₀ ∉ A) (h0B : x₀ ∉ B) (h0C : x₀ ∉ C)
    (h1A : x₁ ∉ A) (h1B : x₁ ∉ B) (h1C : x₁ ∉ C)
    (h2A : x₂ ∉ A) (h2B : x₂ ∉ B) (h2C : x₂ ∉ C)
    (h3A : x₃ ∉ A) (h3B : x₃ ∉ B) (h3C : x₃ ∉ C)
    (hAB : A.Disjoint B) (hAC : A.Disjoint C) (hBC : B.Disjoint C) :
    ([x₀] ++ A ++ ([x₁, x₂] ++ B ++ [x₃]) ++ C).Nodup ∧
    ([x₀] ++ A ++ ([x₂, x₁] ++ B ++ [x₃]) ++ C).Nodup ∧
    ([x₀] ++ A ++ ([x₂] ++ B ++ [x₁, x₃]) ++ C).Nodup ∧
    ([x₀] ++ A ++ ([x₂] ++ B ++ [x₃, x₁]) ++ C).Nodup := by
  have hstep : ∀ {M : List α}, M.Nodup →
      (∀ u, u ∈ M → u ≠ x₀ ∧ u ∉ A ∧ u ∉ C) →
      ([x₀] ++ A ++ M ++ C : List α).Nodup := by
    intro M hM hprop
    rw [List.nodup_append]
    refine ⟨?_, hC, ?_⟩
    · rw [List.nodup_append]
      refine ⟨List.nodup_append.mpr ⟨List.nodup_singleton x₀, hA, fun u hu v hv ↦ by
        rcases List.mem_singleton.mp hu with rfl; exact fun h ↦ h0A (h ▸ hv)⟩, hM, ?_⟩
      intro u hu v hv
      rcases List.mem_append.mp hu with hu0 | huA
      · rcases List.mem_singleton.mp hu0 with rfl
        exact (hprop v hv).1.symm
      · exact fun h ↦ (hprop v hv).2.1 (h ▸ huA)
    · intro u hu v hv
      rcases List.mem_append.mp hu with hu0A | huM
      · rcases List.mem_append.mp hu0A with hu0 | huA
        · rcases List.mem_singleton.mp hu0 with rfl
          exact fun h ↦ h0C (h ▸ hv)
        · exact fun h ↦ hAC huA (h ▸ hv)
      · exact fun h ↦ (hprop u huM).2.2 (h ▸ hv)
  have hn2 : ∀ {u v : α}, u ≠ v → u ∉ B → v ∉ B →
      ([u, v] ++ B : List α).Nodup := by
    intro u v huv huB hvB
    rw [List.nodup_append]
    refine ⟨List.nodup_cons.mpr ⟨by simp [huv], List.nodup_singleton v⟩, hB, ?_⟩
    intro a ha b hb
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact fun h ↦ huB (h ▸ hb)
    · rcases List.mem_singleton.mp ha' with rfl
      exact fun h ↦ hvB (h ▸ hb)
  have h12B3 : ([x₁, x₂] ++ B ++ [x₃] : List α).Nodup := by
    rw [List.nodup_append]
    refine ⟨hn2 h12 h1B h2B, List.nodup_singleton x₃, ?_⟩
    intro a ha b hb
    rcases List.mem_singleton.mp hb with rfl
    rcases List.mem_append.mp ha with ha12 | haB
    · rcases List.mem_cons.mp ha12 with rfl | ha2
      · exact h13
      · rcases List.mem_singleton.mp ha2 with rfl; exact h23
    · exact fun h ↦ h3B (h ▸ haB)
  have h21B3 : ([x₂, x₁] ++ B ++ [x₃] : List α).Nodup := by
    rw [List.nodup_append]
    refine ⟨hn2 h12.symm h2B h1B, List.nodup_singleton x₃, ?_⟩
    intro a ha b hb
    rcases List.mem_singleton.mp hb with rfl
    rcases List.mem_append.mp ha with ha21 | haB
    · rcases List.mem_cons.mp ha21 with rfl | ha1
      · exact h23
      · rcases List.mem_singleton.mp ha1 with rfl; exact h13
    · exact fun h ↦ h3B (h ▸ haB)
  have hnB2 : ∀ {u v w : α}, u ≠ v → u ≠ w → v ≠ w →
      u ∉ B → v ∉ B → w ∉ B → ([u] ++ B ++ [v, w] : List α).Nodup := by
    intro u v w huv huw hvw huB hvB hwB
    rw [List.nodup_append]
    refine ⟨List.nodup_append.mpr ⟨List.nodup_singleton u, hB, fun a ha b hb ↦ by
      rcases List.mem_singleton.mp ha with rfl; exact fun h ↦ huB (h ▸ hb)⟩,
      List.nodup_cons.mpr ⟨by simp [hvw], List.nodup_singleton w⟩, ?_⟩
    intro a ha b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · rcases List.mem_append.mp ha with ha1 | haB
      · rcases List.mem_singleton.mp ha1 with rfl; exact huv
      · exact fun h ↦ hvB (h ▸ haB)
    · rcases List.mem_singleton.mp hb' with rfl
      rcases List.mem_append.mp ha with ha1 | haB
      · rcases List.mem_singleton.mp ha1 with rfl; exact huw
      · exact fun h ↦ hwB (h ▸ haB)
  have hp1 : ∀ u ∈ ([x₁, x₂] ++ B ++ [x₃] : List α), u ≠ x₀ ∧ u ∉ A ∧ u ∉ C := by
    intro u hu
    rcases List.mem_append.mp hu with hu1 | hu3
    · rcases List.mem_append.mp hu1 with hu12 | huB
      · rcases List.mem_cons.mp hu12 with rfl | hu2
        · exact ⟨h01.symm, h1A, h1C⟩
        · rcases List.mem_singleton.mp hu2 with rfl; exact ⟨h02.symm, h2A, h2C⟩
      · exact ⟨fun h ↦ h0B (h ▸ huB), fun h ↦ hAB h huB, fun h ↦ hBC huB h⟩
    · rcases List.mem_singleton.mp hu3 with rfl; exact ⟨h03.symm, h3A, h3C⟩
  have hp2 : ∀ u ∈ ([x₂, x₁] ++ B ++ [x₃] : List α), u ≠ x₀ ∧ u ∉ A ∧ u ∉ C := by
    intro u hu
    rcases List.mem_append.mp hu with hu1 | hu3
    · rcases List.mem_append.mp hu1 with hu21 | huB
      · rcases List.mem_cons.mp hu21 with rfl | hu1'
        · exact ⟨h02.symm, h2A, h2C⟩
        · rcases List.mem_singleton.mp hu1' with rfl; exact ⟨h01.symm, h1A, h1C⟩
      · exact ⟨fun h ↦ h0B (h ▸ huB), fun h ↦ hAB h huB, fun h ↦ hBC huB h⟩
    · rcases List.mem_singleton.mp hu3 with rfl; exact ⟨h03.symm, h3A, h3C⟩
  have hp3 : ∀ u ∈ ([x₂] ++ B ++ [x₁, x₃] : List α), u ≠ x₀ ∧ u ∉ A ∧ u ∉ C := by
    intro u hu
    rcases List.mem_append.mp hu with hu1 | hu13
    · rcases List.mem_append.mp hu1 with hu2 | huB
      · rcases List.mem_singleton.mp hu2 with rfl; exact ⟨h02.symm, h2A, h2C⟩
      · exact ⟨fun h ↦ h0B (h ▸ huB), fun h ↦ hAB h huB, fun h ↦ hBC huB h⟩
    · rcases List.mem_cons.mp hu13 with rfl | hu3
      · exact ⟨h01.symm, h1A, h1C⟩
      · rcases List.mem_singleton.mp hu3 with rfl; exact ⟨h03.symm, h3A, h3C⟩
  have hp4 : ∀ u ∈ ([x₂] ++ B ++ [x₃, x₁] : List α), u ≠ x₀ ∧ u ∉ A ∧ u ∉ C := by
    intro u hu
    rcases List.mem_append.mp hu with hu1 | hu31
    · rcases List.mem_append.mp hu1 with hu2 | huB
      · rcases List.mem_singleton.mp hu2 with rfl; exact ⟨h02.symm, h2A, h2C⟩
      · exact ⟨fun h ↦ h0B (h ▸ huB), fun h ↦ hAB h huB, fun h ↦ hBC huB h⟩
    · rcases List.mem_cons.mp hu31 with rfl | hu1'
      · exact ⟨h03.symm, h3A, h3C⟩
      · rcases List.mem_singleton.mp hu1' with rfl; exact ⟨h01.symm, h1A, h1C⟩
  exact ⟨hstep h12B3 hp1, hstep h21B3 hp2,
    hstep (hnB2 h12.symm h23 h13 h2B h1B h3B) hp3,
    hstep (hnB2 h23 h12.symm h13.symm h2B h3B h1B) hp4⟩

/-- Every `cfg.dartList idx` has no duplicate elements. -/
theorem nodup_dartList {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4) :
    (cfg.dartList idx).Nodup := by
  have h := cfg.sum_eq
  let segA : List (ModelDart n) :=
    (List.finRange cfg.a).map fun i ↦
      some (Sum.inr ⟨i.val, by have := cfg.sum_eq; have := i.isLt; omega⟩)
  let segB : List (ModelDart n) :=
    (List.finRange cfg.b).map fun i ↦
      some (Sum.inr ⟨cfg.a + i.val, by have := cfg.sum_eq; have := i.isLt; omega⟩)
  let segC : List (ModelDart n) :=
    (List.finRange cfg.c).map fun i ↦
      some (Sum.inr ⟨cfg.a + cfg.b + i.val, by have := cfg.sum_eq; have := i.isLt; omega⟩)
  have hA : segA.Nodup := @nodup_finRange_inr_zero n cfg.a (by omega)
  have hB : segB.Nodup := @nodup_finRange_inr n cfg.a cfg.b (by omega)
  have hC : segC.Nodup := @nodup_finRange_inr n (cfg.a + cfg.b) cfg.c (by omega)
  have hAB : segA.Disjoint segB := by
    intro x hxA hxB
    simp only [segA, segB, List.mem_map, List.mem_finRange, true_and] at hxA hxB
    obtain ⟨i, rfl⟩ := hxA
    obtain ⟨j, hj⟩ := hxB
    have hv : cfg.a + j.val = i.val := congrArg Fin.val (Sum.inr.inj (Option.some.inj hj))
    have hi := i.isLt
    omega
  have hAC : segA.Disjoint segC := by
    intro x hxA hxC
    simp only [segA, segC, List.mem_map, List.mem_finRange, true_and] at hxA hxC
    obtain ⟨i, rfl⟩ := hxA
    obtain ⟨j, hj⟩ := hxC
    have hv : cfg.a + cfg.b + j.val = i.val :=
      congrArg Fin.val (Sum.inr.inj (Option.some.inj hj))
    have hi := i.isLt
    omega
  have hBC : segB.Disjoint segC := by
    intro x hxB hxC
    simp only [segB, segC, List.mem_map, List.mem_finRange, true_and] at hxB hxC
    obtain ⟨i, rfl⟩ := hxB
    obtain ⟨j, hj⟩ := hxC
    have hv : cfg.a + cfg.b + j.val = cfg.a + i.val :=
      congrArg Fin.val (Sum.inr.inj (Option.some.inj hj))
    have hi := i.isLt
    omega
  have hmemA : ∀ k : Fin 3, (some (Sum.inl k) : ModelDart n) ∉ segA := by
    intro k hk; simp [segA] at hk
  have hmemB : ∀ k : Fin 3, (some (Sum.inl k) : ModelDart n) ∉ segB := by
    intro k hk; simp [segB] at hk
  have hmemC : ∀ k : Fin 3, (some (Sum.inl k) : ModelDart n) ∉ segC := by
    intro k hk; simp [segC] at hk
  have hnoneA : (none : ModelDart n) ∉ segA := by simp [segA]
  have hnoneB : (none : ModelDart n) ∉ segB := by simp [segB]
  have hnoneC : (none : ModelDart n) ∉ segC := by simp [segC]
  have hall := nodup_concat6
    (x₀ := (some (Sum.inl 0) : ModelDart n)) (x₁ := none)
    (x₂ := some (Sum.inl 1)) (x₃ := some (Sum.inl 2))
    hA hB hC
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (hmemA 0) (hmemB 0) (hmemC 0)
    hnoneA hnoneB hnoneC
    (hmemA 1) (hmemB 1) (hmemC 1)
    (hmemA 2) (hmemB 2) (hmemC 2)
    hAB hAC hBC
  fin_cases idx
  · exact hall.1
  · exact hall.2.1
  · exact hall.2.2.1
  · exact hall.2.2.2

/-- Bijection between `Fin (2 * (n + 2))` and `ModelDart n` for diagram `idx : Fin 4` of a
four-term configuration. -/
noncomputable def dartEquiv {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4) :
    Fin (2 * (n + 2)) ≃ ModelDart n :=
  have hlen : (cfg.dartList idx).length = 2 * (n + 2) := cfg.length_dartList idx
  have hnodup : (cfg.dartList idx).Nodup := cfg.nodup_dartList idx
  have hinj : Function.Injective (fun i : Fin (2 * (n + 2)) ↦
      (cfg.dartList idx)[i.val]'(by rw [hlen]; exact i.isLt)) := fun i j hij ↦ by
    have hfin : (⟨i.val, by rw [hlen]; exact i.isLt⟩ : Fin (cfg.dartList idx).length) =
        ⟨j.val, by rw [hlen]; exact j.isLt⟩ :=
      (List.nodup_iff_injective_get.mp hnodup) hij
    exact Fin.ext (Fin.mk.inj hfin)
  have hcard : Fintype.card (Fin (2 * (n + 2))) = Fintype.card (ModelDart n) := by
    simp only [ModelDart, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    omega
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩)

/-- Evaluation of `cfg.dartEquiv idx` at index `i`. -/
@[simp]
theorem dartEquiv_apply {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4)
    (i : Fin (2 * (n + 2))) :
    cfg.dartEquiv idx i =
      (cfg.dartList idx)[i.val]'(by rw [cfg.length_dartList]; exact i.isLt) := by
  dsimp only [dartEquiv]
  rw [Equiv.ofBijective_apply]

/-- Underlying map on `ModelDart n` pairing `none ↔ some (inl 0)`, `some (inl 1) ↔ some (inl 2)`,
and `some (inr u) ↔ some (inr (ρ u))`. -/
@[expose] def modelMatchingFun {n : ℕ} (ρ : PerfectMatching (Fin (2 * n))) :
    ModelDart n → ModelDart n
  | none => some (Sum.inl 0)
  | some (Sum.inl ⟨0, _⟩) => none
  | some (Sum.inl ⟨1, _⟩) => some (Sum.inl 2)
  | some (Sum.inl ⟨2, _⟩) => some (Sum.inl 1)
  | some (Sum.inr u) => some (Sum.inr (ρ.val u))

/-- The canonical perfect matching on `ModelDart n` pairing `none ↔ some (inl 0)` (moving chord),
`some (inl 1) ↔ some (inl 2)` (stable chord), and `some (inr u) ↔ some (inr (ρ u))`. -/
@[expose] def modelMatching {n : ℕ} (ρ : PerfectMatching (Fin (2 * n))) :
    PerfectMatching (ModelDart n) :=
  PerfectMatching.mk
    { toFun := modelMatchingFun ρ
      invFun := modelMatchingFun ρ
      left_inv := fun x ↦ by
        rcases x with _ | (⟨i, hi⟩ | u)
        · rfl
        · rcases i with _ | _ | _ | k
          · rfl
          · rfl
          · rfl
          · omega
        · simp [modelMatchingFun]
      right_inv := fun x ↦ by
        rcases x with _ | (⟨i, hi⟩ | u)
        · rfl
        · rcases i with _ | _ | _ | k
          · rfl
          · rfl
          · rfl
          · omega
        · simp [modelMatchingFun] }
    (fun x ↦ by
      rcases x with _ | (⟨i, hi⟩ | u)
      · rfl
      · rcases i with _ | _ | _ | k
        · rfl
        · rfl
        · rfl
        · omega
      · simp [modelMatchingFun])
    (fun x ↦ by
      rcases x with _ | (⟨i, hi⟩ | u)
      · simp [modelMatchingFun]
      · rcases i with _ | _ | _ | k
        · simp [modelMatchingFun]
        · simp [modelMatchingFun]
        · simp [modelMatchingFun]
        · omega
      · simp [modelMatchingFun, ρ.apply_ne u])

/-- Evaluation of `modelMatching ρ` on `none` (`x`). -/
@[simp]
theorem modelMatching_none {n : ℕ} (ρ : PerfectMatching (Fin (2 * n))) :
    (modelMatching ρ).val none = some (Sum.inl 0) := by
  simp [modelMatching, modelMatchingFun]

/-- Evaluation of `modelMatching ρ` on `some (Sum.inl 0)` (`r`). -/
@[simp]
theorem modelMatching_inl_zero {n : ℕ} (ρ : PerfectMatching (Fin (2 * n))) :
    (modelMatching ρ).val (some (Sum.inl 0)) = none := by
  simp [modelMatching, modelMatchingFun]

/-- Evaluation of `modelMatching ρ` on `some (Sum.inl 1)` (`p`). -/
@[simp]
theorem modelMatching_inl_one {n : ℕ} (ρ : PerfectMatching (Fin (2 * n))) :
    (modelMatching ρ).val (some (Sum.inl 1)) = some (Sum.inl 2) := by
  simp [modelMatching, modelMatchingFun]

/-- Evaluation of `modelMatching ρ` on `some (Sum.inl 2)` (`q`). -/
@[simp]
theorem modelMatching_inl_two {n : ℕ} (ρ : PerfectMatching (Fin (2 * n))) :
    (modelMatching ρ).val (some (Sum.inl 2)) = some (Sum.inl 1) := by
  simp [modelMatching, modelMatchingFun]

/-- Evaluation of `modelMatching ρ` on `some (Sum.inr u)`. -/
@[simp]
theorem modelMatching_inr {n : ℕ} (ρ : PerfectMatching (Fin (2 * n))) (u : Fin (2 * n)) :
    (modelMatching ρ).val (some (Sum.inr u)) = some (Sum.inr (ρ.val u)) := by
  simp [modelMatching, modelMatchingFun]

/-- The `idx`-th perfect matching (`idx : Fin 4`) of a four-term configuration `cfg`. -/
noncomputable def diagram {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4) :
    PerfectMatching (Fin (2 * (n + 2))) :=
  PerfectMatching.congr (cfg.dartEquiv idx).symm (modelMatching cfg.matching)

/-- Defining equation for `FourTermConfig.diagram`. -/
theorem diagram_def {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4) :
    cfg.diagram idx = PerfectMatching.congr (cfg.dartEquiv idx).symm (modelMatching cfg.matching) :=
  (rfl)

/-- Value characterization for `FourTermConfig.diagram`. -/
theorem diagram_val_eq_iff {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4)
    (i j : Fin (2 * (n + 2))) :
    (cfg.diagram idx).val i = j ↔
      (modelMatching cfg.matching).val (cfg.dartEquiv idx i) = cfg.dartEquiv idx j := by
  rw [diagram_def, PerfectMatching.congr_val_apply, Equiv.symm_symm]
  exact (cfg.dartEquiv idx).symm_apply_eq

/-- The `idx`-th unoriented chord diagram class (`idx : Fin 4`) of `cfg`. -/
noncomputable def chordDiagram {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4) :
    ChordDiagram (n + 2) :=
  ChordDiagram.mk (cfg.diagram idx)

/-- Defining equation for `FourTermConfig.chordDiagram`. -/
theorem chordDiagram_def {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4) :
    cfg.chordDiagram idx = ChordDiagram.mk (cfg.diagram idx) :=
  (rfl)

end FourTermConfig

/-! ### 2. Four-term tuples, weight systems, and the Vassiliev module -/

/-- A quadruple `(c₁, c₂, c₃, c₄) : (ChordDiagram k)⁴` is a **four-term configuration** when
`k = n + 2` for some `n : ℕ` and `c₁, c₂, c₃, c₄` are the four cyclic classes of a
`FourTermConfig n`. -/
@[expose] def IsFourTermTuple {k : ℕ} (c₁ c₂ c₃ c₄ : ChordDiagram k) : Prop :=
  ∃ (n : ℕ) (hk : k = n + 2) (cfg : FourTermConfig n),
    c₁ = hk ▸ cfg.chordDiagram 0 ∧
    c₂ = hk ▸ cfg.chordDiagram 1 ∧
    c₃ = hk ▸ cfg.chordDiagram 2 ∧
    c₄ = hk ▸ cfg.chordDiagram 3

/-- Defining equation for `IsFourTermTuple`. -/
theorem isFourTermTuple_def {k : ℕ} (c₁ c₂ c₃ c₄ : ChordDiagram k) :
    IsFourTermTuple c₁ c₂ c₃ c₄ ↔
      ∃ (n : ℕ) (hk : k = n + 2) (cfg : FourTermConfig n),
        c₁ = hk ▸ cfg.chordDiagram 0 ∧
        c₂ = hk ▸ cfg.chordDiagram 1 ∧
        c₃ = hk ▸ cfg.chordDiagram 2 ∧
        c₄ = hk ▸ cfg.chordDiagram 3 :=
  Iff.rfl

/-- A function `w : ChordDiagram k → R` into an additive commutative group satisfies the
**four-term relation** when `w c₁ - w c₂ + w c₃ - w c₄ = 0` on every four-term tuple. -/
@[expose] def SatisfiesFourTerm {k : ℕ} {R : Type*} [AddCommGroup R]
    (w : ChordDiagram k → R) : Prop :=
  ∀ ⦃c₁ c₂ c₃ c₄ : ChordDiagram k⦄, IsFourTermTuple c₁ c₂ c₃ c₄ →
    w c₁ - w c₂ + w c₃ - w c₄ = 0

/-- Defining characterization of `SatisfiesFourTerm`. -/
theorem satisfiesFourTerm_iff {k : ℕ} {R : Type*} [AddCommGroup R] (w : ChordDiagram k → R) :
    SatisfiesFourTerm w ↔ ∀ ⦃c₁ c₂ c₃ c₄ : ChordDiagram k⦄, IsFourTermTuple c₁ c₂ c₃ c₄ →
      w c₁ - w c₂ + w c₃ - w c₄ = 0 :=
  Iff.rfl

/-- An `R`-valued **weight system** of order `k`: a function `ChordDiagram k → R` satisfying the
four-term relation. -/
abbrev WeightSystem (k : ℕ) (R : Type*) [AddCommGroup R] : Type _ :=
  {w : ChordDiagram k → R // SatisfiesFourTerm w}

/-- Every `WeightSystem k R` satisfies the four-term relation. -/
theorem WeightSystem.satisfiesFourTerm {k : ℕ} {R : Type*} [AddCommGroup R]
    (w : WeightSystem k R) : SatisfiesFourTerm w.val :=
  w.property

/-- Evaluation of a `WeightSystem k R` on a four-term tuple. -/
theorem WeightSystem.map_fourTerm {k : ℕ} {R : Type*} [AddCommGroup R]
    (w : WeightSystem k R) {c₁ c₂ c₃ c₄ : ChordDiagram k} (h : IsFourTermTuple c₁ c₂ c₃ c₄) :
    w.val c₁ - w.val c₂ + w.val c₃ - w.val c₄ = 0 :=
  w.property h

/-- The `R`-submodule of the free module `ChordDiagram k →₀ R` spanned by all four-term relations
`single c₁ 1 - single c₂ 1 + single c₃ 1 - single c₄ 1`. -/
@[expose] noncomputable def fourTermSubmodule (k : ℕ) (R : Type*) [CommRing R] :
    Submodule R (ChordDiagram k →₀ R) :=
  Submodule.span R
    {x : ChordDiagram k →₀ R | ∃ c₁ c₂ c₃ c₄ : ChordDiagram k, IsFourTermTuple c₁ c₂ c₃ c₄ ∧
      x = Finsupp.single c₁ 1 - Finsupp.single c₂ 1 +
        Finsupp.single c₃ 1 - Finsupp.single c₄ 1}

/-- The **Vassiliev module** `A_k(R)` of order `k` over a commutative ring `R`, defined as the
quotient of `ChordDiagram k →₀ R` by `fourTermSubmodule k R`. -/
abbrev VassilievModule (k : ℕ) (R : Type*) [CommRing R] : Type _ :=
  (ChordDiagram k →₀ R) ⧸ fourTermSubmodule k R

namespace VassilievModule

/-- Canonical map sending a chord diagram `c : ChordDiagram k` to its class in
`VassilievModule k R`. -/
@[expose] noncomputable def of (k : ℕ) (R : Type*) [CommRing R] (c : ChordDiagram k) :
    VassilievModule k R :=
  Submodule.Quotient.mk (Finsupp.single c 1)

/-- The canonical classes in `VassilievModule k R` satisfy the four-term relation. -/
theorem fourTerm {k : ℕ} {R : Type*} [CommRing R] {c₁ c₂ c₃ c₄ : ChordDiagram k}
    (h : IsFourTermTuple c₁ c₂ c₃ c₄) :
    of k R c₁ - of k R c₂ + of k R c₃ - of k R c₄ = 0 := by
  simp only [of, ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_add]
  rw [Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨c₁, c₂, c₃, c₄, h, rfl⟩

/-- **Universal property of the Vassiliev module:** `WeightSystem k R` is canonically equivalent
to `R`-linear functionals `VassilievModule k R →ₗ[R] R`. -/
noncomputable def liftEquiv (k : ℕ) (R : Type*) [CommRing R] :
    WeightSystem k R ≃ (VassilievModule k R →ₗ[R] R) where
  toFun w :=
    (fourTermSubmodule k R).liftQ (Finsupp.linearCombination R w.val) fun x hx ↦ by
      rw [LinearMap.mem_ker]
      refine Submodule.span_induction (p := fun y _ ↦ Finsupp.linearCombination R w.val y = 0)
        ?_ ?_ ?_ ?_ hx
      · rintro y ⟨c₁, c₂, c₃, c₄, h4T, rfl⟩
        simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul]
        exact w.map_fourTerm h4T
      · simp
      · intro y₁ y₂ _ _ hy₁ hy₂
        simp [map_add, hy₁, hy₂]
      · intro r y _ hy
        simp [map_smul, hy]
  invFun φ :=
    ⟨fun c ↦ φ (of k R c), fun c₁ c₂ c₃ c₄ h4T ↦ by
      rw [← map_sub, ← map_add, ← map_sub, fourTerm h4T, map_zero]⟩
  left_inv w := by
    ext c
    change ((fourTermSubmodule k R).liftQ (Finsupp.linearCombination R w.val) _)
      (Submodule.Quotient.mk (Finsupp.single c 1)) = w.val c
    rw [Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]
  right_inv φ := by
    refine LinearMap.ext fun x ↦ ?_
    induction x using Submodule.Quotient.induction_on with | _ f =>
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [Submodule.Quotient.mk_add, map_add, hf, hg]
    | single c r =>
      have hmk : (Submodule.Quotient.mk (Finsupp.single c r) :
          (ChordDiagram k →₀ R) ⧸ fourTermSubmodule k R) = r • of k R c := by
        rw [of, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hmk, map_smul, map_smul]
      congr 1
      change ((fourTermSubmodule k R).liftQ
          (Finsupp.linearCombination R fun d ↦ φ (of k R d)) _)
        (Submodule.Quotient.mk (Finsupp.single c 1)) = φ (of k R c)
      rw [Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

/-- Evaluation of `VassilievModule.liftEquiv k R w` on `VassilievModule.of k R c`. -/
@[simp]
theorem liftEquiv_of {k : ℕ} {R : Type*} [CommRing R] (w : WeightSystem k R)
    (c : ChordDiagram k) :
    liftEquiv k R w (of k R c) = w.val c := by
  change ((fourTermSubmodule k R).liftQ (Finsupp.linearCombination R w.val) _)
    (Submodule.Quotient.mk (Finsupp.single c 1)) = w.val c
  rw [Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

end VassilievModule

end Combinatorics
