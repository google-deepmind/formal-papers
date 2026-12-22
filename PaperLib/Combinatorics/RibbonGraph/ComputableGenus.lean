/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.RibbonGraph.GenusPolynomial

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Computable Genus and Partial-Dual Genus-List Evaluators

This module develops computable cycle-counting, surface-genus, and partial-dual genus-list
evaluators for finite ribbon graphs (`PaperLib.RibbonGraph`), including both `Finset.orbitFinset`
formulations on linearly ordered dart types and fast tabulated `ℕ`-list evaluators for kernel
reduction via `decide`.

## Main declarations

* `Equiv.Perm.computableOrbitCount`, `Equiv.Perm.computableOrbitCount_eq`:
  computable cycle count on linearly ordered finite types.
* `PaperLib.RibbonGraph.computableSurfaceGenus`, `PaperLib.RibbonGraph.computableSurfaceGenus_eq`:
  computable surface genus on linearly ordered finite ribbon graphs.
* `PaperLib.RibbonGraph.reindexFin`, `PaperLib.RibbonGraph.partialDualGenusPoly_reindexFin`:
  canonical transport of a finite ribbon graph along an equivalence `M.D ≃ Fin m`.
* `PaperLib.RibbonGraph.computableSurfaceGenusFin`,
  `PaperLib.RibbonGraph.computableSurfaceGenusFin_eq`:
  tabulated `ℕ`-list surface-genus evaluator agreeing with `M.surfaceGenus`.
* `PaperLib.RibbonGraph.computableGenusList`,
  `PaperLib.RibbonGraph.partialDualGenusPoly_eq_sum_computableGenusList`,
  `PaperLib.RibbonGraph.partialDualGenusPoly_eq_sum_range_count`:
  tabulated `ℕ`-list evaluator for all partial-dual genera and polynomial recovery by list
  multiplicity.

## References

* Sergei Chmutov, *Partial-dual genus polynomial as a weight system*, arXiv:2307.15211 (2023)
  (source licensed under CC0 1.0).
-/

public section

open Equiv Equiv.Perm Finset Polynomial

universe u

/-! ### 1. Computable cycle count and surface genus on linearly ordered types -/

namespace Equiv.Perm

/-- Computable cycle count of a permutation `σ : Perm α` on a linearly ordered finite type via
`Finset.orbitFinset`. -/
@[expose] def computableOrbitCount {α : Type*} [Fintype α] [LinearOrder α] [DecidableEq α]
    (σ : Perm α) : ℕ :=
  (Finset.univ.filter fun x : α ↦ ∀ y ∈ Finset.orbitFinset ({σ} : Finset (Perm α)) x, x ≤ y).card

/-- `computableOrbitCount σ` equals `TauCeti.orbitCount σ`. -/
theorem computableOrbitCount_eq {α : Type*} [Fintype α] [LinearOrder α] [DecidableEq α]
    (σ : Perm α) : computableOrbitCount σ = TauCeti.orbitCount σ :=
  (orbitCount_eq_card_filter_orbitFinset σ).symm

end Equiv.Perm

namespace PaperLib.RibbonGraph
open TauCeti

/-- Computable surface genus of a finite ribbon graph `M` whose dart type is linearly ordered. -/
@[expose] def computableSurfaceGenus (M : RibbonGraph.{u}) [LinearOrder M.D] : ℕ :=
  ((2 * ((Finset.univ.filter fun d : M.D ↦
      ∀ y ∈ Finset.orbitFinset ({M.rot, M.edgeRev} : Finset (Perm M.D)) d, d ≤ y).card : ℤ) -
    ((Equiv.Perm.computableOrbitCount M.rot : ℤ) -
      (Equiv.Perm.computableOrbitCount M.edgeRev : ℤ) +
      (Equiv.Perm.computableOrbitCount (M.edgeRev * M.rot) : ℤ))) / 2).toNat

/-- `computableSurfaceGenus M` equals `M.surfaceGenus`. -/
theorem computableSurfaceGenus_eq (M : RibbonGraph.{u}) [LinearOrder M.D] :
    computableSurfaceGenus M = M.surfaceGenus := by
  rw [computableSurfaceGenus, Equiv.Perm.computableOrbitCount_eq,
    Equiv.Perm.computableOrbitCount_eq, Equiv.Perm.computableOrbitCount_eq,
    ← M.vertexCount_eq_orbitCount, ← M.edgeCount_eq_orbitCount,
    ← M.faceCount_eq_orbitCount_mul, ← M.eulerChar_def,
    ← M.two_mul_surfaceGenus_eq_sub_of_linearOrder,
    Int.mul_ediv_cancel_left _ (by omega), Int.toNat_natCast]

/-- Reindex a finite ribbon graph `M` along an equivalence `e : M.D ≃ Fin m` onto `Fin m`. -/
@[expose] def reindexFin {m : ℕ} (M : RibbonGraph.{u}) (e : M.D ≃ Fin m) : RibbonGraph.{0} where
  D := Fin m
  fintypeD := Fin.fintype m
  decidableEqD := instDecidableEqFin m
  rot := e.permCongr M.rot
  edgeRev := e.permCongr M.edgeRev
  isPerfectMatching_edgeRev := by
    rw [isPerfectMatching_iff]
    refine ⟨fun d ↦ by simp, fun d ↦ ?_⟩
    simp only [Equiv.permCongr_apply]
    intro h
    have h1 : e (M.edgeRev (e.symm d)) = e (e.symm d) :=
      h.trans (e.apply_symm_apply d).symm
    exact M.edgeRev_ne (e.symm d) (e.injective h1)

/-- Reindexing `M` onto `Fin m` preserves `partialDualGenusPoly`. -/
@[simp]
theorem partialDualGenusPoly_reindexFin {m : ℕ} (M : RibbonGraph.{u}) (e : M.D ≃ Fin m) :
    (M.reindexFin e).partialDualGenusPoly = M.partialDualGenusPoly :=
  (partialDualGenusPoly_eq_of_equiv e (N := M.reindexFin e) rfl rfl).symm

/-! ### 2. Tabulated natural-number cycle and component counters -/

private def natIterMin (f : ℕ → ℕ) (k cur best : ℕ) : ℕ :=
  Nat.rec (fun _ b ↦ b) (fun _ ih c b ↦ ih (f c) (min c b)) k cur best

private theorem natIterMin_succ (f : ℕ → ℕ) (k cur best : ℕ) :
    natIterMin f (k + 1) cur best = natIterMin f k (f cur) (min cur best) := rfl

private theorem natIterMin_le_best (f : ℕ → ℕ) (k cur best : ℕ) :
    natIterMin f k cur best ≤ best := by
  induction k generalizing cur best with
  | zero => exact le_rfl
  | succ k ih => exact (ih _ _).trans (min_le_right _ _)

private theorem natIterMin_le_iterate (f : ℕ → ℕ) :
    ∀ k cur best i : ℕ, i < k → natIterMin f k cur best ≤ (f^[i]) cur := by
  intro k
  induction k with
  | zero => intro _ _ i hi; omega
  | succ k ih =>
    intro cur best i hi
    rcases i with _ | i
    · exact (natIterMin_le_best f k (f cur) (min cur best)).trans (min_le_left _ _)
    · rw [natIterMin_succ, Function.iterate_succ_apply]
      exact ih (f cur) (min cur best) i (Nat.succ_lt_succ_iff.mp hi)

private theorem natIterMin_mem (f : ℕ → ℕ) :
    ∀ k cur best : ℕ,
      natIterMin f k cur best = best ∨ ∃ i < k, natIterMin f k cur best = (f^[i]) cur := by
  intro k
  induction k with
  | zero => intro _ best; exact Or.inl rfl
  | succ k ih =>
    intro cur best
    rcases ih (f cur) (min cur best) with h | ⟨i, hi, heq⟩
    · rcases min_cases cur best with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · exact Or.inr ⟨0, Nat.succ_pos k, h.trans hmin⟩
      · exact Or.inl (h.trans hmin)
    · exact Or.inr ⟨i + 1, Nat.succ_lt_succ hi, by rw [Function.iterate_succ_apply]; exact heq⟩

private theorem nat_iterate_eq_perm_pow {m : ℕ} (f : ℕ → ℕ) (σ : Perm (Fin m))
    (hf : ∀ x : Fin m, f x.val = (σ x).val) (k : ℕ) (x : Fin m) :
    (f^[k]) x.val = ((σ ^ k) x).val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, hf, pow_succ', Perm.mul_apply]

private theorem sameCycle_iff_exists_lt {m : ℕ} (σ : Perm (Fin m)) (x y : Fin m) :
    σ.SameCycle x y ↔ ∃ i < m, (σ ^ i) x = y := by
  refine ⟨fun hxy ↦ ?_, fun ⟨i, _, hi⟩ ↦ ⟨(i : ℤ), by simpa using hi⟩⟩
  let S : Finset (Fin m) := (Finset.range m).image fun i ↦ (σ ^ i) x
  have hmem0 : x ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr x.pos, rfl⟩
  have hclosed : ∀ z ∈ S, σ z ∈ S := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_range] at hi
    by_cases him : i + 1 < m
    · exact Finset.mem_image.mpr
        ⟨i + 1, Finset.mem_range.mpr him, by rw [pow_succ', Perm.mul_apply]⟩
    · have him_eq : i + 1 = m := by omega
      let g : Fin (m + 1) → Fin m := fun j ↦ (σ ^ j.val) x
      have hnot : ¬ Function.Injective g := by
        intro hinj
        have hle := Fintype.card_le_of_injective g hinj
        rw [Fintype.card_fin, Fintype.card_fin] at hle
        omega
      rw [Function.Injective] at hnot
      push Not at hnot
      obtain ⟨a, b, hab, hne⟩ := hnot
      have hper : ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ (σ ^ d) x = x := by
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · refine ⟨b.val - a.val, by omega, by omega, (σ ^ a.val).injective ?_⟩
          rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (by omega)]
          exact hab.symm
        · refine ⟨a.val - b.val, by omega, by omega, (σ ^ b.val).injective ?_⟩
          rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (by omega)]
          exact hab
      obtain ⟨d, hd0, hdm, hdx⟩ := hper
      refine Finset.mem_image.mpr ⟨m - d, Finset.mem_range.mpr (by omega), ?_⟩
      have hm_eq : (σ ^ (m - d)) x = (σ ^ m) x := by
        calc
          (σ ^ (m - d)) x = (σ ^ (m - d)) ((σ ^ d) x) := by rw [hdx]
          _ = (σ ^ ((m - d) + d)) x := by rw [← Perm.mul_apply, ← pow_add]
          _ = (σ ^ m) x := by rw [Nat.sub_add_cancel hdm]
      have him' : (σ ^ m) x = σ ((σ ^ i) x) := by
        calc
          (σ ^ m) x = (σ ^ (i + 1)) x := congrFun (congrArg (fun k ↦ ⇑(σ ^ k)) him_eq.symm) x
          _ = σ ((σ ^ i) x) := by rw [pow_succ', Perm.mul_apply]
      exact hm_eq.trans him'
  have himg : S.image σ = S := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_image_of_injective _ σ.injective])
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    exact hclosed w hw
  have hinv : ∀ z ∈ S, σ⁻¹ z ∈ S := by
    intro z hz
    rw [← himg] at hz
    obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp hz
    rw [← hwz]
    change σ.symm (σ w) ∈ S
    rwa [σ.symm_apply_apply]
  obtain ⟨t, rfl⟩ := hxy
  have hmem_zpow : ∀ t : ℤ, (σ ^ t) x ∈ S := by
    intro t
    induction t using Int.induction_on with
    | zero => simpa using hmem0
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]
      exact hclosed _ ih
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_neg_one, Perm.mul_apply]
      exact hinv _ ih
  obtain ⟨i, hi, hy⟩ := Finset.mem_image.mp (hmem_zpow t)
  exact ⟨i, Finset.mem_range.mp hi, hy⟩

private theorem natIterMin_eq_self_iff {m : ℕ} (f : ℕ → ℕ) (σ : Perm (Fin m))
    (hf : ∀ x : Fin m, f x.val = (σ x).val) (x : Fin m) :
    natIterMin f m x.val x.val = x.val ↔ ∀ y : Fin m, σ.SameCycle x y → x ≤ y := by
  constructor
  · intro hmin y hxy
    obtain ⟨i, hi, rfl⟩ := (sameCycle_iff_exists_lt σ x y).mp hxy
    have hle := natIterMin_le_iterate f m x.val x.val i hi
    rw [hmin, nat_iterate_eq_perm_pow f σ hf i x] at hle
    exact Fin.val_le_of_le (Fin.le_def.mpr hle)
  · intro hmin
    refine le_antisymm (natIterMin_le_best f m x.val x.val) ?_
    rcases natIterMin_mem f m x.val x.val with heq | ⟨i, _, hi⟩
    · exact heq.ge
    · rw [hi, nat_iterate_eq_perm_pow f σ hf i x]
      exact hmin ((σ ^ i) x) ⟨(i : ℤ), by simp⟩

private def natCycleCount (m : ℕ) (f : ℕ → ℕ) : ℕ :=
  ((List.range m).filter fun x ↦ natIterMin f m x x == x).length

private theorem mem_orbitFinset_singleton_iff {m : ℕ} (σ : Perm (Fin m)) (x y : Fin m) :
    y ∈ Finset.orbitFinset ({σ} : Finset (Perm (Fin m))) x ↔ σ.SameCycle x y := by
  rw [Finset.mem_orbitFinset, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨τ, hτ⟩, hy⟩
    rw [Finset.coe_singleton, Subgroup.mem_closure_singleton] at hτ
    obtain ⟨k, hk⟩ := hτ
    exact ⟨k, by simpa [Subgroup.smul_def, hk] using hy⟩
  · rintro ⟨k, hy⟩
    refine ⟨⟨σ ^ k, Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) k⟩, ?_⟩
    simpa [Subgroup.smul_def] using hy

private theorem natCycleCount_eq_orbitCount {m : ℕ} (f : ℕ → ℕ) (σ : Perm (Fin m))
    (hf : ∀ x : Fin m, f x.val = (σ x).val) :
    natCycleCount m f = TauCeti.orbitCount σ := by
  have himg : ((List.range m).filter fun x ↦ natIterMin f m x x == x).toFinset =
      (Finset.univ.filter fun x : Fin m ↦
        ∀ y ∈ Finset.orbitFinset ({σ} : Finset (Perm (Fin m))) x, x ≤ y).image Fin.val := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hmin⟩
      refine ⟨⟨x, hx⟩, fun y hy ↦ ?_, rfl⟩
      exact (natIterMin_eq_self_iff f σ hf ⟨x, hx⟩).mp hmin y
        ((mem_orbitFinset_singleton_iff σ ⟨x, hx⟩ y).mp hy)
    · rintro ⟨x', hmin, rfl⟩
      exact ⟨x'.isLt, (natIterMin_eq_self_iff f σ hf x').mpr fun y hxy ↦
        hmin y ((mem_orbitFinset_singleton_iff σ x' y).mpr hxy)⟩
  rw [Equiv.Perm.orbitCount_eq_card_filter_orbitFinset (α := Fin m) σ, natCycleCount,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  convert (congrArg Finset.card himg).trans (Finset.card_image_of_injective _ Fin.val_injective)

private def natExpandStep (f g : ℕ → ℕ) (st : List ℕ × List ℕ) (a : ℕ) : List ℕ × List ℕ :=
  let b₁ := f a
  let st₁ := if st.2.contains b₁ then st else (b₁ :: st.1, b₁ :: st.2)
  let b₂ := g a
  if st₁.2.contains b₂ then st₁ else (b₂ :: st₁.1, b₂ :: st₁.2)

private def natExpand (f g : ℕ → ℕ) (k : ℕ) (cur vis : List ℕ) : List ℕ :=
  Nat.rec (fun _ v ↦ v)
    (fun _ ih c v ↦
      if c.isEmpty then v
      else
        let step := c.foldl (natExpandStep f g) ([], v)
        ih step.1 step.2)
    k cur vis

private structure ExpandInv (f g : ℕ → ℕ) (m : ℕ) (ρ α : Perm (Fin m)) (x : Fin m)
    (cur vis : List ℕ) : Prop where
  vis_lt : ∀ z ∈ vis, z < m
  vis_orb : ∀ z ∈ vis,
    ∃ y : Fin m, y ∈ Finset.orbitFinset ({ρ, α} : Finset (Perm (Fin m))) x ∧ y.val = z
  cur_sub : ∀ z ∈ cur, z ∈ vis
  vis_nodup : vis.Nodup
  closed_outside : ∀ z ∈ vis, z ∉ cur → f z ∈ vis ∧ g z ∈ vis

private theorem nodup_list_length_le {m : ℕ} {l : List ℕ} (hl : l.Nodup)
    (hlt : ∀ z ∈ l, z < m) : l.length ≤ m := by
  have hcard : l.toFinset.card ≤ (Finset.range m).card := Finset.card_le_card fun z hz ↦
    Finset.mem_range.mpr (hlt z (List.mem_toFinset.mp hz))
  rw [List.toFinset_card_of_nodup hl, Finset.card_range] at hcard
  exact hcard

private theorem natExpand_insert_step (m : ℕ) (ρ α : Perm (Fin m)) (x : Fin m)
    (vis0 : List ℕ) (st : List ℕ × List ℕ) (b : ℕ)
    (hsub : ∀ z ∈ vis0, z ∈ st.2)
    (h1sub : ∀ z ∈ st.1, z ∈ st.2 ∧ z ∉ vis0)
    (h2split : ∀ z ∈ st.2, z ∈ st.1 ∨ z ∈ vis0)
    (hlen : st.1.length + vis0.length = st.2.length)
    (hnodup : st.2.Nodup)
    (hlt : ∀ z ∈ st.2, z < m)
    (horb : ∀ z ∈ st.2,
      ∃ y : Fin m, y ∈ Finset.orbitFinset ({ρ, α} : Finset (Perm (Fin m))) x ∧ y.val = z)
    (hb_lt : b < m)
    (hb_orb : ∃ y : Fin m, y ∈ Finset.orbitFinset ({ρ, α} : Finset (Perm (Fin m))) x ∧ y.val = b) :
    let st' := if st.2.contains b then st else (b :: st.1, b :: st.2)
    b ∈ st'.2 ∧
      (∀ z ∈ vis0, z ∈ st'.2) ∧
      (∀ z ∈ st'.1, z ∈ st'.2 ∧ z ∉ vis0) ∧
      (∀ z ∈ st'.2, z ∈ st'.1 ∨ z ∈ vis0) ∧
      st'.1.length + vis0.length = st'.2.length ∧
      st'.2.Nodup ∧
      (∀ z ∈ st'.2, z < m) ∧
      (∀ z ∈ st'.2,
        ∃ y : Fin m, y ∈ Finset.orbitFinset ({ρ, α} : Finset (Perm (Fin m))) x ∧ y.val = z) := by
  by_cases hb : b ∈ st.2
  · have hcont : st.2.contains b = true := List.contains_iff_mem.mpr hb
    simp only [hcont, ↓reduceIte]
    exact ⟨hb, hsub, h1sub, h2split, hlen, hnodup, hlt, horb⟩
  · have hcont : st.2.contains b = false := by
      cases h : st.2.contains b
      · rfl
      · exact False.elim (hb (List.contains_iff_mem.mp h))
    simp only [hcont, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by simp, fun z hz ↦ List.mem_cons_of_mem b (hsub z hz), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ⟨by simp, fun hzb ↦ hb (hsub _ hzb)⟩
      · exact ⟨List.mem_cons_of_mem b (h1sub z hz').1, (h1sub z hz').2⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact Or.inl (by simp)
      · rcases h2split z hz' with h | h
        · exact Or.inl (List.mem_cons_of_mem b h)
        · exact Or.inr h
    · simp only [List.length_cons]
      omega
    · exact List.nodup_cons.mpr ⟨hb, hnodup⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hb_lt
      · exact hlt z hz'
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hb_orb
      · exact horb z hz'

private theorem orb_step {m : ℕ} (f g : ℕ → ℕ) (ρ α : Perm (Fin m))
    (hf : ∀ x : Fin m, f x.val = (ρ x).val) (hg : ∀ x : Fin m, g x.val = (α x).val)
    {x : Fin m} {a : ℕ}
    (ha : ∃ y : Fin m, y ∈ Finset.orbitFinset ({ρ, α} : Finset (Perm (Fin m))) x ∧ y.val = a) :
    (f a < m ∧
      ∃ y : Fin m, y ∈ Finset.orbitFinset ({ρ, α} : Finset (Perm (Fin m))) x ∧ y.val = f a) ∧
    (g a < m ∧
      ∃ y : Fin m, y ∈ Finset.orbitFinset ({ρ, α} : Finset (Perm (Fin m))) x ∧ y.val = g a) := by
  obtain ⟨y, hy, rfl⟩ := ha
  rw [Finset.mem_orbitFinset] at hy
  refine ⟨⟨by rw [hf]; exact (ρ y).isLt, ρ y, Finset.mem_orbitFinset.mpr ?_, (hf y).symm⟩,
    ⟨by rw [hg]; exact (α y).isLt, α y, Finset.mem_orbitFinset.mpr ?_, (hg y).symm⟩⟩
  · obtain ⟨⟨τ, hτ⟩, hty⟩ := MulAction.mem_orbit_iff.mp hy
    refine MulAction.mem_orbit_iff.mpr ⟨⟨ρ * τ, Subgroup.mul_mem _
      (Subgroup.subset_closure (by simp)) hτ⟩, ?_⟩
    change ρ (τ x) = ρ y
    exact congrArg ρ hty
  · obtain ⟨⟨τ, hτ⟩, hty⟩ := MulAction.mem_orbit_iff.mp hy
    refine MulAction.mem_orbit_iff.mpr ⟨⟨α * τ, Subgroup.mul_mem _
      (Subgroup.subset_closure (by simp)) hτ⟩, ?_⟩
    change α (τ x) = α y
    exact congrArg α hty

private theorem natExpand_foldl_inv {m : ℕ} (f g : ℕ → ℕ) (ρ α : Perm (Fin m))
    (hf : ∀ x : Fin m, f x.val = (ρ x).val) (hg : ∀ x : Fin m, g x.val = (α x).val)
    (x : Fin m) (vis : List ℕ) (hvis : vis.Nodup) (hlt : ∀ z ∈ vis, z < m)
    (horb : ∀ z ∈ vis,
      ∃ y : Fin m, y ∈ Finset.orbitFinset ({ρ, α} : Finset (Perm (Fin m))) x ∧ y.val = z)
    (cur0 : List ℕ) (hcur0 : ∀ z ∈ cur0, z ∈ vis)
    (hclosed : ∀ z ∈ vis, z ∉ cur0 → f z ∈ vis ∧ g z ∈ vis) :
    let step := cur0.foldl (natExpandStep f g) ([], vis)
    ExpandInv f g m ρ α x step.1 step.2 ∧
      (∀ z ∈ vis, z ∈ step.2) ∧
      (step.1 = [] → ∀ z ∈ step.2, f z ∈ step.2 ∧ g z ∈ step.2) ∧
      (step.1 ≠ [] → vis.length + 1 ≤ step.2.length) := by
  have hfold : ∀ (l : List ℕ) (st : List ℕ × List ℕ),
      (∀ z ∈ l, z ∈ vis) →
      (∀ z ∈ vis, z ∈ st.2) →
      (∀ z ∈ st.1, z ∈ st.2 ∧ z ∉ vis) →
      (∀ z ∈ st.2, z ∈ st.1 ∨ z ∈ vis) →
      st.1.length + vis.length = st.2.length →
      st.2.Nodup →
      (∀ z ∈ st.2, z < m) →
      (∀ z ∈ st.2,
        ∃ y : Fin m, y ∈ Finset.orbitFinset ({ρ, α} : Finset (Perm (Fin m))) x ∧ y.val = z) →
      let res := l.foldl (natExpandStep f g) st
      (∀ z ∈ vis, z ∈ res.2) ∧
      (∀ z ∈ res.1, z ∈ res.2 ∧ z ∉ vis) ∧
      (∀ z ∈ res.2, z ∈ res.1 ∨ z ∈ vis) ∧
      res.1.length + vis.length = res.2.length ∧
      res.2.Nodup ∧
      (∀ z ∈ res.2, z < m) ∧
      (∀ z ∈ res.2,
        ∃ y : Fin m, y ∈ Finset.orbitFinset ({ρ, α} : Finset (Perm (Fin m))) x ∧ y.val = z) ∧
      (∀ a ∈ l, f a ∈ res.2 ∧ g a ∈ res.2) ∧
      (∀ z ∈ st.2, z ∈ res.2) := by
    intro l
    induction l with
    | nil =>
      intro st _ hsub h1sub h2split hlen hnodup hstlt hstorb
      exact ⟨hsub, h1sub, h2split, hlen, hnodup, hstlt, hstorb,
        fun _ h ↦ by simp at h, fun _ hz ↦ hz⟩
    | cons a t ih =>
      intro st hl hsub h1sub h2split hlen hnodup hstlt hstorb
      have ha_vis : a ∈ vis := hl a (by simp)
      have hst_fg := orb_step f g ρ α hf hg (horb a ha_vis)
      have hs1 := natExpand_insert_step m ρ α x vis st (f a)
        hsub h1sub h2split hlen hnodup hstlt hstorb hst_fg.1.1 hst_fg.1.2
      let st₁ := if st.2.contains (f a) then st else (f a :: st.1, f a :: st.2)
      have hs2 := natExpand_insert_step m ρ α x vis st₁ (g a)
        hs1.2.1 hs1.2.2.1 hs1.2.2.2.1 hs1.2.2.2.2.1 hs1.2.2.2.2.2.1
        hs1.2.2.2.2.2.2.1 hs1.2.2.2.2.2.2.2 hst_fg.2.1 hst_fg.2.2
      let st₂ := if st₁.2.contains (g a) then st₁ else (g a :: st₁.1, g a :: st₁.2)
      have hst₂_eq : natExpandStep f g st a = st₂ := rfl
      have hfa_st₂ : f a ∈ st₂.2 := by
        dsimp only [st₂]
        split_ifs
        · exact hs1.1
        · exact List.mem_cons_of_mem _ hs1.1
      have hga_st₂ : g a ∈ st₂.2 := hs2.1
      have hst_sub_st₂ : ∀ z ∈ st.2, z ∈ st₂.2 := by
        intro z hz
        have hz₁ : z ∈ st₁.2 := by
          dsimp only [st₁]
          split_ifs
          · exact hz
          · exact List.mem_cons_of_mem _ hz
        dsimp only [st₂]
        split_ifs
        · exact hz₁
        · exact List.mem_cons_of_mem _ hz₁
      have ih_res := ih st₂ (fun z hz ↦ hl z (List.mem_cons_of_mem a hz))
        hs2.2.1 hs2.2.2.1 hs2.2.2.2.1 hs2.2.2.2.2.1 hs2.2.2.2.2.2.1
        hs2.2.2.2.2.2.2.1 hs2.2.2.2.2.2.2.2
      have hres_eq : (a :: t).foldl (natExpandStep f g) st = t.foldl (natExpandStep f g) st₂ := by
        rw [List.foldl_cons, hst₂_eq]
      dsimp only
      rw [hres_eq]
      refine ⟨ih_res.1, ih_res.2.1, ih_res.2.2.1, ih_res.2.2.2.1, ih_res.2.2.2.2.1,
        ih_res.2.2.2.2.2.1, ih_res.2.2.2.2.2.2.1, fun w hw ↦ ?_,
        fun z hz ↦ ih_res.2.2.2.2.2.2.2.2 z (hst_sub_st₂ z hz)⟩
      rcases List.mem_cons.mp hw with rfl | hwt
      · exact ⟨ih_res.2.2.2.2.2.2.2.2 _ hfa_st₂, ih_res.2.2.2.2.2.2.2.2 _ hga_st₂⟩
      · exact ih_res.2.2.2.2.2.2.2.1 w hwt
  have hres := hfold cur0 ([], vis) hcur0 (fun _ h ↦ h) (fun _ h ↦ by simp at h)
    (fun z hz ↦ Or.inr hz) (by simp) hvis hlt horb
  refine ⟨?_, hres.1, ?_, ?_⟩
  · refine ⟨hres.2.2.2.2.2.1, hres.2.2.2.2.2.2.1, fun z hz ↦ (hres.2.1 z hz).1,
      hres.2.2.2.2.1, fun z hz hzc ↦ ?_⟩
    have hz_vis : z ∈ vis := (hres.2.2.1 z hz).resolve_left hzc
    by_cases hzm : z ∈ cur0
    · exact hres.2.2.2.2.2.2.2.1 z hzm
    · have hfg := hclosed z hz_vis hzm
      exact ⟨hres.1 _ hfg.1, hres.1 _ hfg.2⟩
  · intro hnil z hz
    have hz' : z ∉ (cur0.foldl (natExpandStep f g) ([], vis)).1 := by rw [hnil]; simp
    have hz_vis : z ∈ vis := (hres.2.2.1 z hz).resolve_left hz'
    by_cases hzm : z ∈ cur0
    · exact hres.2.2.2.2.2.2.2.1 z hzm
    · have hfg := hclosed z hz_vis hzm
      exact ⟨hres.1 _ hfg.1, hres.1 _ hfg.2⟩
  · intro hne
    have hpos : 0 < (cur0.foldl (natExpandStep f g) ([], vis)).1.length :=
      List.length_pos_iff.mpr hne
    have hlen := hres.2.2.2.1
    omega

private theorem natExpand_succ (f g : ℕ → ℕ) (k : ℕ) (cur vis : List ℕ) :
    natExpand f g (k + 1) cur vis =
      if cur.isEmpty then vis
      else
        let step := cur.foldl (natExpandStep f g) ([], vis)
        natExpand f g k step.1 step.2 := rfl

private theorem natExpand_spec {m : ℕ} (f g : ℕ → ℕ) (ρ α : Perm (Fin m))
    (hf : ∀ x : Fin m, f x.val = (ρ x).val) (hg : ∀ x : Fin m, g x.val = (α x).val)
    (x : Fin m) :
    ∀ k : ℕ, ∀ cur vis : List ℕ,
      ExpandInv f g m ρ α x cur vis →
      m < vis.length + k →
      let out := natExpand f g k cur vis
      (∀ z ∈ out, z < m ∧
        ∃ y : Fin m, y ∈ Finset.orbitFinset ({ρ, α} : Finset (Perm (Fin m))) x ∧ y.val = z) ∧
      (∀ z ∈ vis, z ∈ out) ∧
      (∀ z ∈ out, f z ∈ out ∧ g z ∈ out) := by
  intro k
  induction k with
  | zero =>
    intro cur vis hinv hlen
    have hle := nodup_list_length_le hinv.vis_nodup hinv.vis_lt
    omega
  | succ k ih =>
    intro cur vis hinv hlen
    dsimp only
    rw [natExpand_succ]
    by_cases hcur : cur.isEmpty = true
    · rw [ite_eq_left hcur]
      have hnil : cur = [] := List.isEmpty_iff.mp hcur
      refine ⟨fun z hz ↦ ⟨hinv.vis_lt z hz, hinv.vis_orb z hz⟩, fun _ hz ↦ hz,
        fun z hz ↦ hinv.closed_outside z hz (by rw [hnil]; simp)⟩
    · rw [ite_eq_right hcur]
      have hstep := natExpand_foldl_inv f g ρ α hf hg x vis hinv.vis_nodup hinv.vis_lt
        hinv.vis_orb cur hinv.cur_sub hinv.closed_outside
      set step := cur.foldl (natExpandStep f g) ([], vis)
      by_cases hnil : step.1 = []
      · have hconst : ∀ j : ℕ, natExpand f g j [] step.2 = step.2 := by
          intro j
          cases j with
          | zero => rfl
          | succ j => simp [natExpand_succ]
        have hout : natExpand f g k step.1 step.2 = step.2 := by
          rw [hnil, hconst]
        dsimp only
        rw [hout]
        exact ⟨fun z hz ↦ ⟨hstep.1.vis_lt z hz, hstep.1.vis_orb z hz⟩, hstep.2.1,
          hstep.2.2.1 hnil⟩
      · have hlen2 : m < step.2.length + k := by
          have := hstep.2.2.2 hnil
          omega
        have ih_res := ih step.1 step.2 hstep.1 hlen2
        exact ⟨ih_res.1, fun z hz ↦ ih_res.2.1 z (hstep.2.1 z hz), ih_res.2.2⟩

private theorem natExpand_mem_orbitFinset_iff {m : ℕ} (f g : ℕ → ℕ) (ρ α : Perm (Fin m))
    (hf : ∀ x : Fin m, f x.val = (ρ x).val) (hg : ∀ x : Fin m, g x.val = (α x).val)
    (x y : Fin m) :
    y.val ∈ natExpand f g m [x.val] [x.val] ↔
      y ∈ Finset.orbitFinset ({ρ, α} : Finset (Perm (Fin m))) x := by
  have hinv : ExpandInv f g m ρ α x [x.val] [x.val] :=
    { vis_lt := fun z hz ↦ by simp only [List.mem_singleton] at hz; subst hz; exact x.isLt
      vis_orb := fun z hz ↦ by
        simp only [List.mem_singleton] at hz; subst hz
        exact ⟨x, Finset.mem_orbitFinset_self _ x, rfl⟩
      cur_sub := fun _ h ↦ h
      vis_nodup := List.nodup_singleton _
      closed_outside := fun z hz1 hz2 ↦ False.elim (hz2 hz1) }
  have hspec := natExpand_spec f g ρ α hf hg x m [x.val] [x.val] hinv (by simp)
  set out := natExpand f g m [x.val] [x.val]
  constructor
  · intro hy
    obtain ⟨w, hw, hwy⟩ := (hspec.1 y.val hy).2
    have hweq : w = y := Fin.ext hwy
    rwa [← hweq]
  · intro hy
    let S : Finset (Fin m) := Finset.univ.filter fun w : Fin m ↦ w.val ∈ out
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2.1 x.val (by simp)⟩
    have hclosed_perm (τ : Perm (Fin m)) (hτ : ∀ w : Fin m, w ∈ S → τ w ∈ S) :
        ∀ w ∈ S, τ⁻¹ w ∈ S := by
      have himg : S.image τ = S := by
        refine Finset.eq_of_subset_of_card_le ?_
          (by rw [Finset.card_image_of_injective _ τ.injective])
        intro z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        exact hτ w hw
      intro w hw
      rw [← himg] at hw
      obtain ⟨u, hu, huw⟩ := Finset.mem_image.mp hw
      rw [← huw]
      change τ.symm (τ u) ∈ S
      rwa [τ.symm_apply_apply]
    have hρ : ∀ w : Fin m, w ∈ S → ρ w ∈ S := fun w hw ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← hf]; exact (hspec.2.2 w.val (Finset.mem_filter.mp hw).2).1⟩
    have hα : ∀ w : Fin m, w ∈ S → α w ∈ S := fun w hw ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← hg]; exact (hspec.2.2 w.val (Finset.mem_filter.mp hw).2).2⟩
    have hact : ∀ γ ∈ Subgroup.closure (({ρ, α} : Finset (Perm (Fin m))) : Set (Perm (Fin m))),
        ∀ w ∈ S, γ w ∈ S := fun γ hγ ↦ Subgroup.closure_induction
      (p := fun δ _ ↦ ∀ w ∈ S, δ w ∈ S)
      (fun δ hδ ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hδ
        rcases hδ with rfl | rfl
        · exact hρ
        · exact hα)
      (fun _ hw ↦ hw)
      (fun δ₁ δ₂ _ _ i1 i2 w hw ↦ i1 _ (i2 w hw))
      (fun δ _ i1 ↦ hclosed_perm δ i1)
      hγ
    have hmemS : y ∈ S := by
      rw [Finset.mem_orbitFinset, MulAction.mem_orbit_iff] at hy
      obtain ⟨⟨τ, hτ⟩, rfl⟩ := hy
      exact hact τ hτ x hxS
    exact (Finset.mem_filter.mp hmemS).2

private def natCompCount (m : ℕ) (f g : ℕ → ℕ) : ℕ :=
  ((List.range m).filter fun x ↦ (natExpand f g m [x] [x]).all fun y ↦ decide (x ≤ y)).length

private theorem natCompCount_eq_card_filter {m : ℕ} (f g : ℕ → ℕ) (ρ α : Perm (Fin m))
    (hf : ∀ x : Fin m, f x.val = (ρ x).val) (hg : ∀ x : Fin m, g x.val = (α x).val) :
    natCompCount m f g =
      (Finset.univ.filter fun d : Fin m ↦
        ∀ y ∈ Finset.orbitFinset ({ρ, α} : Finset (Perm (Fin m))) d, d ≤ y).card := by
  rw [natCompCount, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_bij
    (fun x hx ↦ ⟨x, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hx)).1⟩)
    ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, List.all_eq_true,
      decide_eq_true_eq] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro y hy
    have hmem : y.val ∈ natExpand f g m [x] [x] :=
      (natExpand_mem_orbitFinset_iff f g ρ α hf hg ⟨x, hx.1⟩ y).mpr hy
    exact Fin.le_def.mpr (hx.2 y.val hmem)
  · intro x₁ _ x₂ _ h
    exact Fin.mk.inj h
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    refine ⟨d.val, ?_, Fin.eta _ _⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, List.all_eq_true,
      decide_eq_true_eq]
    refine ⟨d.isLt, fun z hz ↦ ?_⟩
    have hinv : ExpandInv f g m ρ α d [d.val] [d.val] :=
      { vis_lt := fun w hw ↦ by simp only [List.mem_singleton] at hw; subst hw; exact d.isLt
        vis_orb := fun w hw ↦ by
          simp only [List.mem_singleton] at hw; subst hw
          exact ⟨d, Finset.mem_orbitFinset_self _ d, rfl⟩
        cur_sub := fun _ h ↦ h
        vis_nodup := List.nodup_singleton _
        closed_outside := fun w hw1 hw2 ↦ False.elim (hw2 hw1) }
    have hspec := natExpand_spec f g ρ α hf hg d m [d.val] [d.val] hinv (by simp)
    have hzlt : z < m := (hspec.1 z hz).1
    have hmem : (⟨z, hzlt⟩ : Fin m) ∈ Finset.orbitFinset ({ρ, α} : Finset (Perm (Fin m))) d :=
      (natExpand_mem_orbitFinset_iff f g ρ α hf hg d ⟨z, hzlt⟩).mp hz
    exact Fin.le_def.mp (hd ⟨z, hzlt⟩ hmem)

private theorem list_getD_map_finRange {m : ℕ} (f : Fin m → ℕ) (x : Fin m) :
    ((List.finRange m).map f).getD x.val 0 = f x := by
  have hx : x.val < ((List.finRange m).map f).length := by simp [x.isLt]
  rw [List.getD, List.getElem?_eq_getElem hx]
  simp

private theorem list_getD_map_range {m : ℕ} (f : ℕ → ℕ) (x : Fin m) :
    ((List.range m).map f).getD x.val 0 = f x.val := by
  have hx : x.val < ((List.range m).map f).length := by simp [x.isLt]
  rw [List.getD, List.getElem?_eq_getElem hx]
  simp

private abbrev mkFinRibbonGraph {m : ℕ} (ρ α : Perm (Fin m)) (hpm : IsPerfectMatching α) :
    RibbonGraph.{0} where
  D := Fin m
  fintypeD := Fin.fintype m
  decidableEqD := instDecidableEqFin m
  rot := ρ
  edgeRev := α
  isPerfectMatching_edgeRev := hpm

private theorem mkFin_componentCount {m : ℕ} (ρ α : Perm (Fin m)) (hpm : IsPerfectMatching α) :
    (mkFinRibbonGraph ρ α hpm).componentCount =
      (Finset.univ.filter fun d : Fin m ↦
        ∀ y ∈ Finset.orbitFinset ({ρ, α} : Finset (Perm (Fin m))) d, d ≤ y).card := by
  convert @RibbonGraph.componentCount_eq_card_filter_orbitFinset
    (mkFinRibbonGraph ρ α hpm) (inferInstanceAs (LinearOrder (Fin m)))

private theorem mkFin_vertexCount {m : ℕ} (ρ α : Perm (Fin m)) (hpm : IsPerfectMatching α) :
    (mkFinRibbonGraph ρ α hpm).vertexCount = TauCeti.orbitCount ρ :=
  RibbonGraph.vertexCount_eq_orbitCount _

private theorem mkFin_edgeCount {m : ℕ} (ρ α : Perm (Fin m)) (hpm : IsPerfectMatching α) :
    (mkFinRibbonGraph ρ α hpm).edgeCount = TauCeti.orbitCount α :=
  RibbonGraph.edgeCount_eq_orbitCount _

private theorem mkFin_faceCount {m : ℕ} (ρ α : Perm (Fin m)) (hpm : IsPerfectMatching α) :
    (mkFinRibbonGraph ρ α hpm).faceCount = TauCeti.orbitCount (α * ρ) :=
  RibbonGraph.faceCount_eq_orbitCount_mul _

/-! ### 3. Fast tabulated genus and partial-dual genus-list evaluators -/

/-- Computable surface genus of a finite ribbon graph `M` via an equivalence `e : M.D ≃ Fin m`,
using tabulated `ℕ`-list cycle and component counting for fast kernel reduction. -/
@[expose] def computableSurfaceGenusFin {m : ℕ} (M : RibbonGraph.{u}) (e : M.D ≃ Fin m) : ℕ :=
  let iterMin : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ := fun f k cur best ↦
    Nat.rec (fun _ b ↦ b) (fun _ ih c b ↦ ih (f c) (min c b)) k cur best
  let cycleCount : (ℕ → ℕ) → ℕ := fun f ↦
    ((List.range m).filter fun x ↦ iterMin f m x x == x).length
  let expand : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → List ℕ → List ℕ → List ℕ := fun f g k cur vis ↦
    Nat.rec (fun _ v ↦ v)
      (fun _ ih c v ↦
        if c.isEmpty then v
        else
          let step := c.foldl (fun (st : List ℕ × List ℕ) a ↦
            let b₁ := f a
            let st₁ := if st.2.contains b₁ then st else (b₁ :: st.1, b₁ :: st.2)
            let b₂ := g a
            if st₁.2.contains b₂ then st₁ else (b₂ :: st₁.1, b₂ :: st₁.2)) ([], v)
          ih step.1 step.2)
      k cur vis
  let compCount : (ℕ → ℕ) → (ℕ → ℕ) → ℕ := fun f g ↦
    ((List.range m).filter fun x ↦
      (expand f g m [x] [x]).all fun y ↦ decide (x ≤ y)).length
  let rT := (List.finRange m).map fun i ↦ (e (M.rot (e.symm i))).val
  let eT := (List.finRange m).map fun i ↦ (e (M.edgeRev (e.symm i))).val
  let rF (x : ℕ) : ℕ := rT.getD x 0
  let eF (x : ℕ) : ℕ := eT.getD x 0
  let fT := (List.range m).map fun d ↦ eF (rF d)
  let fF (x : ℕ) : ℕ := fT.getD x 0
  let c := compCount rF eF
  let edges := cycleCount eF
  let v := cycleCount rF
  let faces := cycleCount fF
  (2 * c + edges - v - faces) / 2

/-- `M.computableSurfaceGenusFin e` equals `M.surfaceGenus`. -/
theorem computableSurfaceGenusFin_eq {m : ℕ} (M : RibbonGraph.{u}) (e : M.D ≃ Fin m) :
    M.computableSurfaceGenusFin e = M.surfaceGenus := by
  let ρ : Perm (Fin m) := e.permCongr M.rot
  let α : Perm (Fin m) := e.permCongr M.edgeRev
  have hpm : IsPerfectMatching α := (M.reindexFin e).isPerfectMatching_edgeRev
  let N : RibbonGraph.{0} := mkFinRibbonGraph ρ α hpm
  let rT := (List.finRange m).map fun i ↦ (e (M.rot (e.symm i))).val
  let eT := (List.finRange m).map fun i ↦ (e (M.edgeRev (e.symm i))).val
  let rF (x : ℕ) : ℕ := rT.getD x 0
  let eF (x : ℕ) : ℕ := eT.getD x 0
  let fT := (List.range m).map fun d ↦ eF (rF d)
  let fF (x : ℕ) : ℕ := fT.getD x 0
  have hrF (x : Fin m) : rF x.val = (ρ x).val :=
    list_getD_map_finRange (fun i ↦ (e (M.rot (e.symm i))).val) x
  have heF (x : Fin m) : eF x.val = (α x).val :=
    list_getD_map_finRange (fun i ↦ (e (M.edgeRev (e.symm i))).val) x
  have hfF (x : Fin m) : fF x.val = ((α * ρ) x).val := by
    change ((List.range m).map fun d ↦ eF (rF d)).getD x.val 0 = (α (ρ x)).val
    rw [list_getD_map_range, hrF, heF]
  have hc : natCompCount m rF eF = N.componentCount := by
    rw [natCompCount_eq_card_filter rF eF ρ α hrF heF, ← mkFin_componentCount ρ α hpm]
  have hE : natCycleCount m eF = N.edgeCount := by
    rw [natCycleCount_eq_orbitCount eF α heF, ← mkFin_edgeCount ρ α hpm]
  have hV : natCycleCount m rF = N.vertexCount := by
    rw [natCycleCount_eq_orbitCount rF ρ hrF, ← mkFin_vertexCount ρ α hpm]
  have hF : natCycleCount m fF = N.faceCount := by
    rw [natCycleCount_eq_orbitCount fF (α * ρ) hfF, ← mkFin_faceCount ρ α hpm]
  have hsg := N.two_mul_surfaceGenus_add_eulerChar
  rw [N.eulerChar_def] at hsg
  have heq : M.surfaceGenus = N.surfaceGenus := surfaceGenus_eq_of_equiv e (N := N) rfl rfl
  change (2 * natCompCount m rF eF + natCycleCount m eF - natCycleCount m rF -
    natCycleCount m fF) / 2 = M.surfaceGenus
  rw [hc, hE, hV, hF, heq]
  omega

/-- Computable list of partial-dual surface genera of `M` across all subsets of canonical
half-edge darts `{d : Fin m | d < (M.reindexFin e).edgeRev d}` via `e : M.D ≃ Fin m`. -/
@[expose] def computableGenusList {m : ℕ} (M : RibbonGraph.{u}) (e : M.D ≃ Fin m) : List ℕ :=
  let iterMin : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ := fun f k cur best ↦
    Nat.rec (fun _ b ↦ b) (fun _ ih c b ↦ ih (f c) (min c b)) k cur best
  let cycleCount : (ℕ → ℕ) → ℕ := fun f ↦
    ((List.range m).filter fun x ↦ iterMin f m x x == x).length
  let expand : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → List ℕ → List ℕ → List ℕ := fun f g k cur vis ↦
    Nat.rec (fun _ v ↦ v)
      (fun _ ih c v ↦
        if c.isEmpty then v
        else
          let step := c.foldl (fun (st : List ℕ × List ℕ) a ↦
            let b₁ := f a
            let st₁ := if st.2.contains b₁ then st else (b₁ :: st.1, b₁ :: st.2)
            let b₂ := g a
            if st₁.2.contains b₂ then st₁ else (b₂ :: st₁.1, b₂ :: st₁.2)) ([], v)
          ih step.1 step.2)
      k cur vis
  let compCount : (ℕ → ℕ) → (ℕ → ℕ) → ℕ := fun f g ↦
    ((List.range m).filter fun x ↦
      (expand f g m [x] [x]).all fun y ↦ decide (x ≤ y)).length
  let rT := (List.finRange m).map fun i ↦ (e (M.rot (e.symm i))).val
  let eT := (List.finRange m).map fun i ↦ (e (M.edgeRev (e.symm i))).val
  let rF (x : ℕ) : ℕ := rT.getD x 0
  let eF (x : ℕ) : ℕ := eT.getD x 0
  let c := compCount rF eF
  let edges := cycleCount eF
  (((List.range m).filter fun d ↦ decide (d < eF d)).sublists).map fun l ↦
    let rAT := (List.range m).map fun d ↦
      let d₁ := rF d
      if l.contains d₁ || l.contains (eF d₁) then eF d₁ else d₁
    let rAF (x : ℕ) : ℕ := rAT.getD x 0
    let fT := (List.range m).map fun d ↦ eF (rAF d)
    let fF (x : ℕ) : ℕ := fT.getD x 0
    (2 * c + edges - cycleCount rAF - cycleCount fF) / 2

private theorem eq_of_sublist_of_toFinset_eq {α : Type*} [DecidableEq α] :
    ∀ {l s₁ s₂ : List α}, l.Nodup → s₁.Sublist l → s₂.Sublist l → s₁.toFinset = s₂.toFinset →
      s₁ = s₂
  | [], _, _, _, h₁, h₂, _ => by
    rw [List.sublist_nil.mp h₁, List.sublist_nil.mp h₂]
  | a :: l, s₁, s₂, hnodup, h₁, h₂, heq => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnodup
    cases h₁ with
    | cons _ h₁' =>
      cases h₂ with
      | cons _ h₂' =>
        exact eq_of_sublist_of_toFinset_eq hl h₁' h₂' heq
      | cons_cons _ h₂' =>
        have hamem : a ∈ s₁.toFinset := by
          rw [heq]
          simp
        exact False.elim (ha (h₁'.subset (List.mem_toFinset.mp hamem)))
    | cons_cons _ h₁' =>
      cases h₂ with
      | cons _ h₂' =>
        have hamem : a ∈ s₂.toFinset := by
          rw [← heq]
          simp
        exact False.elim (ha (h₂'.subset (List.mem_toFinset.mp hamem)))
      | cons_cons _ h₂' =>
        congr 1
        refine eq_of_sublist_of_toFinset_eq hl h₁' h₂' ?_
        rename_i t₁ t₂
        ext x
        have hmem := Finset.ext_iff.mp heq x
        rw [List.toFinset_cons, List.toFinset_cons, Finset.mem_insert, Finset.mem_insert] at hmem
        by_cases hxa : x = a
        · subst hxa
          have ht₁ : x ∉ t₁.toFinset := fun h ↦ ha (h₁'.subset (List.mem_toFinset.mp h))
          have ht₂ : x ∉ t₂.toFinset := fun h ↦ ha (h₂'.subset (List.mem_toFinset.mp h))
          exact iff_of_false ht₁ ht₂
        · exact ⟨fun h ↦ (hmem.mp (Or.inr h)).resolve_left hxa,
            fun h ↦ (hmem.mpr (Or.inr h)).resolve_left hxa⟩

private theorem reindexFin_partialDualGenusPoly {m : ℕ} (M : RibbonGraph.{u}) (e : M.D ≃ Fin m) :
    (M.reindexFin e).partialDualGenusPoly =
      ((M.computableGenusList e).map fun g ↦ (Polynomial.X : Polynomial ℤ) ^ g).sum := by
  let ρ : Perm (Fin m) := e.permCongr M.rot
  let α : Perm (Fin m) := e.permCongr M.edgeRev
  have hpm : IsPerfectMatching α := (M.reindexFin e).isPerfectMatching_edgeRev
  let N : RibbonGraph.{0} := mkFinRibbonGraph ρ α hpm
  have hN_eq : M.reindexFin e = N := rfl
  let rT := (List.finRange m).map fun i ↦ (e (M.rot (e.symm i))).val
  let eT := (List.finRange m).map fun i ↦ (e (M.edgeRev (e.symm i))).val
  let rF (x : ℕ) : ℕ := rT.getD x 0
  let eF (x : ℕ) : ℕ := eT.getD x 0
  have hrF (x : Fin m) : rF x.val = (ρ x).val :=
    list_getD_map_finRange (fun i ↦ (e (M.rot (e.symm i))).val) x
  have heF (x : Fin m) : eF x.val = (α x).val :=
    list_getD_map_finRange (fun i ↦ (e (M.edgeRev (e.symm i))).val) x
  have hc : natCompCount m rF eF = N.componentCount := by
    rw [natCompCount_eq_card_filter rF eF ρ α hrF heF, ← mkFin_componentCount ρ α hpm]
  have hE : natCycleCount m eF = N.edgeCount := by
    rw [natCycleCount_eq_orbitCount eF α heF, ← mkFin_edgeCount ρ α hpm]
  let baseList : List ℕ := (List.range m).filter fun d ↦ decide (d < eF d)
  have hnodup_base : baseList.Nodup := List.nodup_range.filter _
  have hnodup_sub : baseList.sublists.Nodup := List.nodup_sublists.mpr hnodup_base
  let toFinsetFin (l : List ℕ) : Finset (Fin m) := Finset.univ.filter fun d : Fin m ↦ d.val ∈ l
  have htoFinset_mem (l : List ℕ) (d : Fin m) : d ∈ toFinsetFin l ↔ d.val ∈ l := by
    simp [toFinsetFin]
  have hbase_fin : toFinsetFin baseList = Finset.univ.filter fun d : Fin m ↦ d < α d := by
    ext d
    have hd : d.val < m := d.isLt
    rw [htoFinset_mem, Finset.mem_filter, Fin.lt_def]
    simp only [Finset.mem_univ, true_and, baseList, List.mem_filter, List.mem_range,
      decide_eq_true_eq, hd, heF]
  have hsub_term (l : List ℕ) :
      (let rAT := (List.range m).map fun d ↦
          let d₁ := rF d
          if l.contains d₁ || l.contains (eF d₁) then eF d₁ else d₁
        let rAF (x : ℕ) : ℕ := rAT.getD x 0
        let fT := (List.range m).map fun d ↦ eF (rAF d)
        let fF (x : ℕ) : ℕ := fT.getD x 0
        (2 * natCompCount m rF eF + natCycleCount m eF -
          natCycleCount m rAF - natCycleCount m fF) / 2) =
      (N.partialDualDarts (toFinsetFin l)).surfaceGenus := by
    let S : Finset (Fin m) := toFinsetFin l
    let ρS : Perm (Fin m) := N.dartSubsetInv S * ρ
    let NS : RibbonGraph.{0} := mkFinRibbonGraph ρS α hpm
    have hNS_eq : N.partialDualDarts S = NS := rfl
    let rAT := (List.range m).map fun d ↦
      let d₁ := rF d
      if l.contains d₁ || l.contains (eF d₁) then eF d₁ else d₁
    let rAF (x : ℕ) : ℕ := rAT.getD x 0
    let fT := (List.range m).map fun d ↦ eF (rAF d)
    let fF (x : ℕ) : ℕ := fT.getD x 0
    have hrAF (x : Fin m) : rAF x.val = (ρS x).val := by
      change rAT.getD x.val 0 = (if ρ x ∈ S ∨ α (ρ x) ∈ S then α (ρ x) else ρ x).val
      rw [list_getD_map_range, hrF]
      dsimp only
      rw [heF (ρ x)]
      have hcond : (l.contains (ρ x).val || l.contains (α (ρ x)).val) = true ↔
          ρ x ∈ S ∨ α (ρ x) ∈ S := by
        simp [Bool.or_eq_true, S, htoFinset_mem]
      by_cases h : ρ x ∈ S ∨ α (ρ x) ∈ S
      · rw [ite_eq_left (hcond.mpr h), ite_eq_left h]
      · have hf : (l.contains (ρ x).val || l.contains (α (ρ x)).val) = false := by
          cases hb : (l.contains (ρ x).val || l.contains (α (ρ x)).val)
          · rfl
          · exact False.elim (h (hcond.mp hb))
        rw [hf, ite_eq_right Bool.false_ne_true, ite_eq_right h]
    have hfF (x : Fin m) : fF x.val = ((α * ρS) x).val := by
      change fT.getD x.val 0 = (α (ρS x)).val
      rw [list_getD_map_range, hrAF, heF (ρS x)]
    have hc' : natCompCount m rF eF = NS.componentCount := by
      rw [← hNS_eq, hc, N.partialDualDarts_eq_partialDual S, N.componentCount_partialDual]
    have hE' : natCycleCount m eF = NS.edgeCount := hE.trans rfl
    have hV' : natCycleCount m rAF = NS.vertexCount := by
      rw [natCycleCount_eq_orbitCount rAF ρS hrAF, ← mkFin_vertexCount ρS α hpm]
    have hF' : natCycleCount m fF = NS.faceCount := by
      rw [natCycleCount_eq_orbitCount fF (α * ρS) hfF, ← mkFin_faceCount ρS α hpm]
    have hsg := NS.two_mul_surfaceGenus_add_eulerChar
    rw [NS.eulerChar_def] at hsg
    change (2 * natCompCount m rF eF + natCycleCount m eF - natCycleCount m rAF -
      natCycleCount m fF) / 2 = NS.surfaceGenus
    rw [hc', hE', hV', hF']
    omega
  rw [hN_eq, @partialDualGenusPoly_eq_sum_filter N inferInstance]
  change ∑ S ∈ (Finset.univ.filter fun d : Fin m ↦ d < α d).powerset,
      (Polynomial.X : Polynomial ℤ) ^ (N.partialDualDarts S).surfaceGenus = _
  rw [← hbase_fin]
  have hmap_eq : ((M.computableGenusList e).map fun g ↦ (Polynomial.X : Polynomial ℤ) ^ g) =
      baseList.sublists.map fun l ↦
        (Polynomial.X : Polynomial ℤ) ^ (N.partialDualDarts (toFinsetFin l)).surfaceGenus := by
    dsimp only [computableGenusList]
    rw [List.map_map]
    refine List.map_congr_left fun l _ ↦ congrArg (fun g : ℕ ↦ (Polynomial.X : Polynomial ℤ) ^ g) ?_
    change (let rAT := (List.range m).map fun d ↦
          let d₁ := rF d
          if l.contains d₁ || l.contains (eF d₁) then eF d₁ else d₁
        let rAF (x : ℕ) : ℕ := rAT.getD x 0
        let fT := (List.range m).map fun d ↦ eF (rAF d)
        let fF (x : ℕ) : ℕ := fT.getD x 0
        (2 * natCompCount m rF eF + natCycleCount m eF -
          natCycleCount m rAF - natCycleCount m fF) / 2) =
      (N.partialDualDarts (toFinsetFin l)).surfaceGenus
    exact hsub_term l
  rw [hmap_eq, ← List.sum_toFinset _ hnodup_sub]
  refine (Finset.sum_bij (fun s _ ↦ toFinsetFin s)
    (fun s hs ↦ by
      rw [Finset.mem_powerset]
      intro d hd
      have hs' := (List.mem_sublists.mp (List.mem_toFinset.mp hs)).subset
      exact (htoFinset_mem baseList d).mpr (hs' ((htoFinset_mem s d).mp hd)))
    (fun s₁ hs₁ s₂ hs₂ h ↦ by
      have hsub₁ := List.mem_sublists.mp (List.mem_toFinset.mp hs₁)
      have hsub₂ := List.mem_sublists.mp (List.mem_toFinset.mp hs₂)
      have hlt (s : List ℕ) (hs : s.Sublist baseList) : ∀ a ∈ s, a < m := fun a ha ↦
        List.mem_range.mp (List.mem_filter.mp (hs.subset ha)).1
      refine eq_of_sublist_of_toFinset_eq hnodup_base hsub₁ hsub₂ ?_
      ext a
      rw [List.mem_toFinset, List.mem_toFinset]
      constructor
      · intro ha
        have ha_lt := hlt s₁ hsub₁ a ha
        have hd := Finset.ext_iff.mp h ⟨a, ha_lt⟩
        exact (htoFinset_mem s₂ ⟨a, ha_lt⟩).mp (hd.mp ((htoFinset_mem s₁ ⟨a, ha_lt⟩).mpr ha))
      · intro ha
        have ha_lt := hlt s₂ hsub₂ a ha
        have hd := Finset.ext_iff.mp h ⟨a, ha_lt⟩
        exact (htoFinset_mem s₁ ⟨a, ha_lt⟩).mp (hd.mpr ((htoFinset_mem s₂ ⟨a, ha_lt⟩).mpr ha)))
    (fun S hS ↦ by
      let S' : Finset (Fin m) := S
      let s : List ℕ := baseList.filter fun x ↦
        if hx : x < m then decide ((⟨x, hx⟩ : Fin m) ∈ S') else false
      have hs_sub : s.Sublist baseList := List.filter_sublist
      have hs_eq : toFinsetFin s = S' := by
        ext (d : Fin m)
        simp only [toFinsetFin, Finset.mem_filter, Finset.mem_univ, true_and, s,
          List.mem_filter, d.isLt, ↓reduceDIte, decide_eq_true_eq, and_iff_right_iff_imp]
        intro hd
        exact (htoFinset_mem baseList d).mp (Finset.mem_powerset.mp hS hd)
      exact ⟨s, List.mem_toFinset.mpr (List.mem_sublists.mpr hs_sub), hs_eq⟩)
    (fun _ _ ↦ rfl)).symm

/-- Expresses `M.partialDualGenusPoly` as a computable list sum over `M.computableGenusList e`
for any `e : M.D ≃ Fin m`. -/
theorem partialDualGenusPoly_eq_sum_computableGenusList {m : ℕ} (M : RibbonGraph.{u})
    (e : M.D ≃ Fin m) :
    M.partialDualGenusPoly =
      ((M.computableGenusList e).map fun g ↦ (Polynomial.X : Polynomial ℤ) ^ g).sum :=
  (M.partialDualGenusPoly_reindexFin e).symm.trans (reindexFin_partialDualGenusPoly M e)

private theorem list_sum_X_pow_eq_sum_range_count (N : ℕ) (L : List ℕ)
    (hN : ∀ g ∈ L, g ≤ N) :
    (L.map fun g ↦ (Polynomial.X : Polynomial ℤ) ^ g).sum =
      ∑ g ∈ Finset.range (N + 1),
        (((L.count g : ℕ) : ℤ) • (Polynomial.X : Polynomial ℤ) ^ g) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha : a < N + 1 := Nat.lt_succ_of_le (hN a (by simp))
    have ht : ∀ g ∈ t, g ≤ N := fun g hg ↦ hN g (by simp [hg])
    rw [List.map_cons, List.sum_cons, ih ht]
    have hsplit : ∑ g ∈ Finset.range (N + 1),
        (((a :: t).count g : ℕ) : ℤ) • (Polynomial.X : Polynomial ℤ) ^ g =
      ∑ g ∈ Finset.range (N + 1),
        (((t.count g : ℕ) : ℤ) • (Polynomial.X : Polynomial ℤ) ^ g +
          if g = a then (Polynomial.X : Polynomial ℤ) ^ a else 0) := by
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      by_cases hga : g = a
      · subst hga
        rw [List.count_cons_self]
        push_cast
        rw [add_smul, one_smul, ite_eq_left rfl]
      · rw [List.count_cons_of_ne (Ne.symm hga), ite_eq_right hga, add_zero]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_range.mpr ha), add_comm]

/-- Expresses `M.partialDualGenusPoly` by grouping `M.computableGenusList e` by multiplicities
up to `N`. -/
theorem partialDualGenusPoly_eq_sum_range_count {m : ℕ} (M : RibbonGraph.{u})
    (e : M.D ≃ Fin m) (N : ℕ) (hN : ∀ g ∈ M.computableGenusList e, g ≤ N) :
    M.partialDualGenusPoly =
      ∑ g ∈ Finset.range (N + 1),
        (((M.computableGenusList e).count g : ℕ) : ℤ) •
          (Polynomial.X : Polynomial ℤ) ^ g :=
  (M.partialDualGenusPoly_eq_sum_computableGenusList e).trans
    (list_sum_X_pow_eq_sum_range_count N (M.computableGenusList e) hN)

end PaperLib.RibbonGraph
