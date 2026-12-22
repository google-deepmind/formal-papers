/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessFace

import Mathlib.Tactic.FinCases

/-!
# Subgraph Rotation Restriction and the Sector-Face Lemma

This module defines the first-return restriction of a combinatorial rotation map
`N : RotationMap K` to a subgraph `H : K.Subgraph` without isolated vertices, proves that
sphericity is inherited by the restricted map, and establishes the sector-face lemma for chord
darts of `H` in `K`:

1. **Dart inclusion (`subDartIncl`, `subDartEquiv`)**: embeds `H.coe.Dart` into `K.Dart`.
2. **First-return subgraph rotation (`nextSubDart`, `RotationMap.restrictSubgraph`)**: defines
   `N.restrictSubgraph H hni : RotationMap H.coe` by taking the first `H`-dart encountered along
   positive iterates of `N.rot`.
3. **Sphericity inheritance (`RotationMap.IsSpherical.restrictSubgraph`)**: deletes all edges of
   `K.edgeSet \ H.edgeSet` inductively, preserving sphericity at every step.
4. **Sector-Face Lemma (`restrictSubgraph_sectorFace_eq`)**: if `K` is connected with spherical
   rotation `N` and `H` is connected without isolated vertices, then for any chord dart
   `d : K.Dart` with both endpoints in `H.verts`, the first `H`-darts reached from `d` and
   `d.symm` under `N.rot` lie on the same face of `N.restrictSubgraph H hni`.

## Main declarations

* `SimpleGraph.subDartIncl`, `SimpleGraph.subDartIncl_injective`, `SimpleGraph.subDartEquiv`.
* `SimpleGraph.exists_iterate_rot_mem_subgraph`, `SimpleGraph.nextSubDart`,
  `SimpleGraph.nextSubDart_spec`, `SimpleGraph.nextSubDart_eq_of_minimal`,
  `SimpleGraph.nextSubDart_reverse_cancel`.
* `SimpleGraph.RotationMap.restrictSubgraph`,
  `SimpleGraph.RotationMap.restrictSubgraph_rot_eq_nextSubDart`,
  `SimpleGraph.RotationMap.restrictSubgraph_rot_spec`,
  `SimpleGraph.RotationMap.IsSpherical.restrictSubgraph`.
* `SimpleGraph.restrictSubgraph_sectorFace_eq`.

## References

* Meike Weiß, Alice C. Niemeyer, *Strong Embeddings of 3-Connected Cubic Planar Graphs on
  Surfaces of non-negative Euler Characteristic*, arXiv:2407.17972 (2024) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

universe u

namespace SimpleGraph

open Equiv Equiv.Perm

private lemma exists_nat_iterate_lt_minimalPeriod_of_sameCycle {α : Type*} [Finite α]
    {σ : Equiv.Perm α} {a b : α} (h : σ.SameCycle a b) :
    ∃ r < Function.minimalPeriod (σ : α → α) a, (σ^[r]) a = b := by
  obtain ⟨z, rfl⟩ := h; let m := Function.minimalPeriod (σ : α → α) a
  have hmpos : 0 < m :=
    Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts a)
  have hm : (σ ^ m) a = a := by
    rw [Equiv.Perm.coe_pow]; exact (Function.isPeriodicPt_minimalPeriod (σ : α → α) a).eq
  have hzm : ∀ q : ℤ, (σ ^ (q * (m : ℤ))) a = a := fun q ↦ by
    induction q using Int.induction_on with
    | zero => simp
    | succ n ih => rw [add_mul, one_mul, zpow_add, Equiv.Perm.mul_apply, zpow_natCast, hm, ih]
    | pred n ih =>
      rw [sub_mul, one_mul, sub_eq_add_neg, zpow_add, zpow_neg, zpow_natCast, Equiv.Perm.mul_apply]
      simpa [show (σ ^ m)⁻¹ a = a from by simpa using (congrArg ((σ ^ m)⁻¹ ·) hm).symm] using ih
  let r : ℕ := (z % (m : ℤ)).toNat
  have hrm : (r : ℤ) = z % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg z (Int.natCast_ne_zero.mpr hmpos.ne'))
  have hrlt : r < m := by have := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hmpos); omega
  refine ⟨r, hrlt, ?_⟩
  have hdiv : z = (z % (m : ℤ)) + (z / (m : ℤ)) * (m : ℤ) := by
    have h1 := Int.emod_add_mul_ediv z (m : ℤ); rw [mul_comm] at h1; omega
  rw [← Equiv.Perm.coe_pow, ← zpow_natCast, hrm]
  calc (σ ^ (z % (m : ℤ))) a
      = (σ ^ (z % (m : ℤ))) ((σ ^ ((z / (m : ℤ)) * (m : ℤ))) a) := by rw [hzm]
    _ = (σ ^ z) a := by rw [← Equiv.Perm.mul_apply, ← zpow_add, ← hdiv]

section SubgraphRestriction

variable {W : Type u} {K : SimpleGraph W}

/-- Canonical injection of darts from a subgraph `H.coe` into the ambient graph `K`. -/
def subDartIncl {H : K.Subgraph} (d : H.coe.Dart) : K.Dart :=
    ⟨(d.fst.val, d.snd.val), H.adj_sub d.adj⟩

@[simp]
theorem subDartIncl_fst {H : K.Subgraph} (d : H.coe.Dart) : (subDartIncl d).fst = d.fst.val := rfl

@[simp]
theorem subDartIncl_snd {H : K.Subgraph} (d : H.coe.Dart) : (subDartIncl d).snd = d.snd.val := rfl

@[simp] theorem subDartIncl_symm {H : K.Subgraph} (d : H.coe.Dart) :
    subDartIncl d.symm = (subDartIncl d).symm := rfl

/-- `subDartIncl` is injective. -/
theorem subDartIncl_injective {H : K.Subgraph} : Function.Injective (subDartIncl (H := H)) := by
  intro d₁ d₂ h; cases d₁; cases d₂; simp only [subDartIncl, Dart.mk.injEq, Prod.mk.injEq] at h
  exact Dart.ext _ _ (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))

/-- Canonical equivalence between `H.coe.Dart` and the subtype of `K`-darts belonging to `H`. -/
def subDartEquiv (H : K.Subgraph) : H.coe.Dart ≃ {d : K.Dart // H.Adj d.fst d.snd} where
  toFun d := ⟨subDartIncl d, d.adj⟩
  invFun d := ⟨(⟨d.val.fst, H.edge_vert d.property⟩, ⟨d.val.snd, H.edge_vert d.property.symm⟩),
      d.property⟩
  left_inv d := by ext <;> rfl
  right_inv d := by ext <;> rfl

@[simp] theorem subDartEquiv_apply_val (H : K.Subgraph) (d : H.coe.Dart) :
    (subDartEquiv H d).val = subDartIncl d := rfl

/-- Starting at any dart `d` based in a no-isolated-vertex subgraph `H`, some positive iterate of
`N.rot` lands on an `H`-dart. -/
theorem exists_iterate_rot_mem_subgraph [Finite W] (H : K.Subgraph)
    (hni : ∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w) (N : RotationMap K)
    (d : K.Dart) (hv : d.fst ∈ H.verts) :
    ∃ k : ℕ, 0 < k ∧ H.Adj ((N.rot^[k]) d).fst ((N.rot^[k]) d).snd := by
  let _ : Finite K.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  obtain ⟨w, hw⟩ := hni ⟨d.fst, hv⟩
  let d' : K.Dart := ⟨(d.fst, w.val), H.adj_sub hw⟩
  obtain ⟨r, _, hr⟩ := exists_nat_iterate_lt_minimalPeriod_of_sameCycle
    (N.sameCycle_rot (show d.fst = d'.fst from rfl))
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · have hmpos := Function.minimalPeriod_pos_of_mem_periodicPts (N.rot.injective.mem_periodicPts d)
    have hm := (Function.isPeriodicPt_minimalPeriod (N.rot : K.Dart → K.Dart) d).eq
    rw [Function.iterate_zero_apply] at hr; exact ⟨_, hmpos, by rw [hm, hr]; exact hw⟩
  · exact ⟨r, hrpos, by rw [hr]; exact hw⟩

private lemma iterate_rot_inv_eq_iterate_rot_sub {α : Type*} (σ : Equiv.Perm α) (x : α) :
    ∀ k j : ℕ, j ≤ k → ((σ⁻¹ : Equiv.Perm α)^[j]) ((σ^[k]) x) = (σ^[k - j]) x
  | _, 0, _ => by simp
  | k, j + 1, hjk => by
    rw [Function.iterate_succ_apply', iterate_rot_inv_eq_iterate_rot_sub σ x k j (by omega),
      show k - j = (k - (j + 1)) + 1 by omega, Function.iterate_succ_apply']; exact σ.left_inv _

/-- The first `H`-dart reached from a dart `d : K.Dart` (with `d.fst ∈ H.verts`) by iterating
`N.rot` at least once. -/
noncomputable def nextSubDart [Finite W] (H : K.Subgraph)
    (hni : ∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w) (N : RotationMap K)
    (d : K.Dart) (hv : d.fst ∈ H.verts) : H.coe.Dart := by
  classical
  let k := Nat.find (exists_iterate_rot_mem_subgraph H hni N d hv)
  exact (subDartEquiv H).symm
    ⟨(N.rot^[k]) d, (Nat.find_spec (exists_iterate_rot_mem_subgraph H hni N d hv)).2⟩

/-- Minimal-iterate specification of `nextSubDart`. -/
theorem nextSubDart_spec [Finite W] (H : K.Subgraph)
    (hni : ∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w) (N : RotationMap K)
    (d : K.Dart) (hv : d.fst ∈ H.verts) :
    ∃ k : ℕ, 0 < k ∧ subDartIncl (nextSubDart H hni N d hv) = (N.rot^[k]) d ∧
      ∀ j : ℕ, 0 < j → j < k → ¬ H.Adj ((N.rot^[j]) d).fst ((N.rot^[j]) d).snd := by
  classical
  refine ⟨Nat.find (exists_iterate_rot_mem_subgraph H hni N d hv),
    (Nat.find_spec (exists_iterate_rot_mem_subgraph H hni N d hv)).1, ?_,
    fun j hj0 hjlt hadj ↦
      Nat.find_min (exists_iterate_rot_mem_subgraph H hni N d hv) hjlt ⟨hj0, hadj⟩⟩
  change (subDartEquiv H ((subDartEquiv H).symm _)).val = _; rw [Equiv.apply_symm_apply]

/-- Characterization of `nextSubDart` by the unique minimal positive return iterate. -/
theorem nextSubDart_eq_of_minimal [Finite W] (H : K.Subgraph)
    (hni : ∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w) (N : RotationMap K)
    (d : K.Dart) (hv : d.fst ∈ H.verts) {k : ℕ} (hk0 : 0 < k)
    (hkadj : H.Adj ((N.rot^[k]) d).fst ((N.rot^[k]) d).snd)
    (hkmin : ∀ j, 0 < j → j < k → ¬ H.Adj ((N.rot^[j]) d).fst ((N.rot^[j]) d).snd) :
    subDartIncl (nextSubDart H hni N d hv) = (N.rot^[k]) d := by
  obtain ⟨k', hk'0, hk'eq, hk'min⟩ := nextSubDart_spec H hni N d hv
  have hk_eq : k' = k := by
    refine le_antisymm ?_ ?_
    · by_contra hlt; exact hk'min k hk0 (Nat.lt_of_not_ge hlt) hkadj
    · by_contra hlt
      refine hkmin k' hk'0 (Nat.lt_of_not_ge hlt) ?_
      rw [← hk'eq]; exact (nextSubDart H hni N d hv).adj
  rw [hk'eq, hk_eq]

/-- Reversing `N` inverts the first-return subgraph map `nextSubDart`. -/
theorem nextSubDart_reverse_cancel [Finite W] (H : K.Subgraph)
    (hni : ∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w) (N : RotationMap K) (d : H.coe.Dart) :
    nextSubDart H hni N.reverse
        (subDartIncl (nextSubDart H hni N (subDartIncl d) (H.edge_vert d.adj)))
        (H.edge_vert (nextSubDart H hni N (subDartIncl d) (H.edge_vert d.adj)).adj) = d := by
  let e := nextSubDart H hni N (subDartIncl d) (H.edge_vert d.adj)
  obtain ⟨k, hk0, hkeq, hkmin⟩ := nextSubDart_spec H hni N (subDartIncl d) (H.edge_vert d.adj)
  have hrev_k : (N.reverse.rot^[k]) (subDartIncl e) = subDartIncl d := by
    change ((N.rot⁻¹ : Equiv.Perm K.Dart)^[k]) (subDartIncl e) = subDartIncl d
    rw [hkeq, iterate_rot_inv_eq_iterate_rot_sub N.rot (subDartIncl d) k k le_rfl,
      Nat.sub_self, Function.iterate_zero_apply]
  have hmin_rev : ∀ j, 0 < j → j < k → ¬ H.Adj ((N.reverse.rot^[j]) (subDartIncl e)).fst
      ((N.reverse.rot^[j]) (subDartIncl e)).snd := fun j hj0 hjk ↦ by
    change ¬ H.Adj (((N.rot⁻¹ : Equiv.Perm K.Dart)^[j]) (subDartIncl e)).fst
      (((N.rot⁻¹ : Equiv.Perm K.Dart)^[j]) (subDartIncl e)).snd
    rw [hkeq, iterate_rot_inv_eq_iterate_rot_sub N.rot (subDartIncl d) k j hjk.le]
    exact hkmin (k - j) (by omega) (by omega)
  apply subDartIncl_injective (H := H)
  rw [nextSubDart_eq_of_minimal H hni N.reverse (subDartIncl e) (H.edge_vert e.adj)
    hk0 (by rw [hrev_k]; exact d.adj) hmin_rev, hrev_k]

private lemma sameCycle_restrictSubgraph_of_iterate [Finite W] (H : K.Subgraph)
    (hni : ∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w) (N : RotationMap K)
    (ρ : Equiv.Perm H.coe.Dart)
    (hρ : ∀ d : H.coe.Dart, ρ d = nextSubDart H hni N (subDartIncl d) (H.edge_vert d.adj)) :
    ∀ (r : ℕ) (x y : H.coe.Dart), (N.rot^[r]) (subDartIncl x) = subDartIncl y →
      ρ.SameCycle x y := by
  intro r; induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro x y hr; rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · have : x = y := subDartIncl_injective (by simpa using hr); rw [this]
    · obtain ⟨k, _, hkeq, hkmin⟩ := nextSubDart_spec H hni N (subDartIncl x) (H.edge_vert x.adj)
      have hkr : k ≤ r := by
        by_contra hlt; exact hkmin r hrpos (Nat.lt_of_not_ge hlt) (by simpa [hr] using y.adj)
      have hsub : (N.rot^[r - k]) (subDartIncl (ρ x)) = subDartIncl y := by
        rw [hρ x, hkeq, ← Function.iterate_add_apply, Nat.sub_add_cancel hkr, hr]
      exact Equiv.Perm.SameCycle.trans ⟨1, by simp⟩ (ih (r - k) (by omega) (ρ x) y hsub)

/-- First-return restriction of a rotation map `N : RotationMap K` to a subgraph `H : K.Subgraph`
with no isolated vertices. -/
noncomputable def RotationMap.restrictSubgraph [Finite W] (N : RotationMap K)
    (H : K.Subgraph) (hni : ∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w) :
    RotationMap H.coe where
  rot :=
    { toFun := fun d ↦ nextSubDart H hni N (subDartIncl d) (H.edge_vert d.adj)
      invFun := fun d ↦ nextSubDart H hni N.reverse (subDartIncl d) (H.edge_vert d.adj)
      left_inv := fun d ↦ nextSubDart_reverse_cancel H hni N d
      right_inv := fun d ↦ by
        have h := nextSubDart_reverse_cancel H hni N.reverse d
        simpa [RotationMap.reverse_reverse] using h }
  fst_rot d := Subtype.ext <| by
    obtain ⟨k, _, hkeq, _⟩ := nextSubDart_spec H hni N (subDartIncl d) (H.edge_vert d.adj)
    simpa [Equiv.Perm.coe_pow] using
      (congrArg (·.fst) hkeq).trans (N.fst_rot_zpow (k : ℤ) (subDartIncl d))
  sameCycle_rot {d₁ d₂} hfst := by
    let _ : Finite K.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
    obtain ⟨r, _, hr⟩ := exists_nat_iterate_lt_minimalPeriod_of_sameCycle
      (N.sameCycle_rot (show (subDartIncl d₁).fst = (subDartIncl d₂).fst from
        congrArg Subtype.val hfst))
    exact sameCycle_restrictSubgraph_of_iterate H hni N _ (fun _ ↦ rfl) r d₁ d₂ hr

/-- Definitional formula for `(N.restrictSubgraph H hni).rot d`. -/
theorem RotationMap.restrictSubgraph_rot_eq_nextSubDart [Finite W] (N : RotationMap K)
    (H : K.Subgraph) (hni : ∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w) (d : H.coe.Dart) :
    (N.restrictSubgraph H hni).rot d =
      nextSubDart H hni N (subDartIncl d) (H.edge_vert d.adj) := rfl

/-- Explicit first-return characterization of `(N.restrictSubgraph H hni).rot d`. -/
theorem RotationMap.restrictSubgraph_rot_spec [Finite W] (N : RotationMap K)
    (H : K.Subgraph) (hni : ∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w) (d : H.coe.Dart) :
    ∃ k : ℕ, 0 < k ∧
      subDartIncl ((N.restrictSubgraph H hni).rot d) = (N.rot^[k]) (subDartIncl d) ∧
      ∀ j : ℕ, 0 < j → j < k →
        ¬ H.Adj ((N.rot^[j]) (subDartIncl d)).fst ((N.rot^[j]) (subDartIncl d)).snd :=
  nextSubDart_spec H hni N (subDartIncl d) (H.edge_vert d.adj)

private lemma swap_mul_apply_ne {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) {p z : α}
    (hz : z ≠ p) : (Equiv.swap p (σ p) * σ) z = if σ z = p then σ p else σ z := by
  change Equiv.swap p (σ p) (σ z) = _; split_ifs with h
  · rw [h, Equiv.swap_apply_left]
  · exact Equiv.swap_apply_of_ne_of_ne h fun h' ↦ hz (σ.injective h')

private lemma firstReturn_deleteEdge_eq [Finite W] {K : SimpleGraph W} (N : RotationMap K)
    {a b : W} (hab : K.Adj a b) (H : K.Subgraph) (hne : s(a, b) ∉ H.edgeSet)
    (x : K.Dart) (hx_in : x ∈ Set.range (deleteEdgeDartIncl (G := K) a b))
    (k : ℕ) (hk0 : 0 < k) (hkadj : H.Adj ((N.rot^[k]) x).fst ((N.rot^[k]) x).snd)
    (hkmin : ∀ j, 0 < j → j < k → ¬ H.Adj ((N.rot^[j]) x).fst ((N.rot^[j]) x).snd) :
    let N' := deleteEdgeMap N hab
    let ρ₂ := extendPerm (deleteEdgeDartIncl (G := K) a b) (deleteEdgeDartIncl_injective a b) N'.rot
    ∃ k' : ℕ, 0 < k' ∧ (ρ₂^[k']) x = (N.rot^[k]) x ∧
      ∀ j, 0 < j → j < k' → ¬ H.Adj ((ρ₂^[j]) x).fst ((ρ₂^[j]) x).snd := by
  classical
  let ι := deleteEdgeDartIncl (G := K) a b
  let d_ab : K.Dart := ⟨(a, b), hab⟩; let d_ba : K.Dart := ⟨(b, a), hab.symm⟩
  let ρ₁ : Equiv.Perm K.Dart := Equiv.swap d_ab (N.rot d_ab) * N.rot
  let ρ₂ : Equiv.Perm K.Dart := Equiv.swap d_ba (ρ₁ d_ba) * ρ₁
  have hcompl := compl_range_deleteEdgeDartIncl hab
  have hmem_iff : ∀ z : K.Dart, z ∈ Set.range ι ↔ z ≠ d_ab ∧ z ≠ d_ba := fun z ↦ by
    rw [← not_iff_not, show z ∉ Set.range ι ↔ z ∈ (Set.range ι)ᶜ from Iff.rfl, hcompl]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hnot_H : ∀ z : K.Dart, z ∉ Set.range ι → ¬ H.Adj z.fst z.snd := fun z hz h ↦ by
    have hz' : z ∈ (Set.range ι)ᶜ := hz; rw [hcompl] at hz'
    rcases hz' with rfl | rfl <;> [exact hne (H.mem_edgeSet.mpr h);
      exact hne (Sym2.eq_swap ▸ H.mem_edgeSet.mpr h)]
  have hne_ba : N.rot d_ab ≠ d_ba := fun h ↦ hab.ne <| by
    have hf := congrArg (·.fst) h; rw [N.fst_rot] at hf; exact hf
  have hne_ab : N.rot d_ba ≠ d_ab := fun h ↦ hab.ne.symm <| by
    have hf := congrArg (·.fst) h; rw [N.fst_rot] at hf; exact hf
  have hρ₁_ba : ρ₁ d_ba = N.rot d_ba := by
    rw [swap_mul_apply_ne N.rot (fun h ↦ hab.ne.symm (congrArg (·.fst) h))]; simp [hne_ab]
  have hρ₂_step : ∀ z ∈ Set.range ι, ∃ s : ℕ, (s = 1 ∨ s = 2) ∧
      (N.rot^[s]) z ∈ Set.range ι ∧ ρ₂ z = (N.rot^[s]) z ∧ (s = 2 → N.rot z ∉ Set.range ι) := by
    intro z hz; obtain ⟨hz1, hz2⟩ := (hmem_iff z).mp hz
    have h1 := swap_mul_apply_ne N.rot hz1; have h2 := swap_mul_apply_ne ρ₁ hz2
    by_cases hA : N.rot z = d_ab
    · have hρ₁z : ρ₁ z = N.rot d_ab := by rw [h1]; simp [hA]
      refine ⟨2, Or.inr rfl, (hmem_iff _).mpr ⟨?_, ?_⟩, ?_, fun _ ↦ by rw [hA, hmem_iff]; tauto⟩
      · exact fun h ↦ hz1 (N.rot.injective (by
          rw [Function.iterate_succ_apply', Function.iterate_one, hA] at h; rw [hA, h]))
      · exact fun h ↦ hne_ba (by simpa [Function.iterate_succ_apply', hA] using h)
      · rw [h2, hρ₁z]; simp [hne_ba, hA]
    · have hρ₁z : ρ₁ z = N.rot z := by rw [h1]; simp [hA]
      by_cases hB : N.rot z = d_ba
      · refine ⟨2, Or.inr rfl, (hmem_iff _).mpr ⟨?_, ?_⟩, ?_, fun _ ↦ by rw [hB, hmem_iff]; tauto⟩
        · exact fun h ↦ hne_ab (by simpa [Function.iterate_succ_apply', hB] using h)
        · exact fun h ↦ hz2 (N.rot.injective (by
            rw [Function.iterate_succ_apply', Function.iterate_one, hB] at h; rw [hB, h]))
        · rw [h2, hρ₁z]; simp [hB, hρ₁_ba]
      · refine ⟨1, Or.inl rfl, (hmem_iff _).mpr ⟨hA, hB⟩, ?_, fun h ↦ by omega⟩
        rw [h2, hρ₁z]; simp [hB]
  suffices hmain : ∀ k : ℕ, ∀ x ∈ Set.range ι, 0 < k →
      H.Adj ((N.rot^[k]) x).fst ((N.rot^[k]) x).snd →
      (∀ j, 0 < j → j < k → ¬ H.Adj ((N.rot^[j]) x).fst ((N.rot^[j]) x).snd) →
      ∃ k' : ℕ, 0 < k' ∧ (ρ₂^[k']) x = (N.rot^[k]) x ∧
        ∀ j, 0 < j → j < k' → ¬ H.Adj ((ρ₂^[j]) x).fst ((ρ₂^[j]) x).snd by
    dsimp only; rw [extendPerm_deleteEdgeMap_rot N hab]; exact hmain k x hx_in hk0 hkadj hkmin
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x hx_in hk0 hkadj hkmin
    obtain ⟨s, hs12, hys_in, hstep, hs2_not⟩ := hρ₂_step x hx_in
    have hsk : s ≤ k := by
      rcases hs12 with rfl | rfl
      · exact hk0
      · by_contra hlt; have hk1 : k = 1 := by omega
        subst hk1; exact hnot_H (N.rot x) (hs2_not rfl) hkadj
    by_cases hkeq : k = s
    · subst hkeq; refine ⟨1, by omega, by simpa using hstep, fun j hj0 hj1 ↦ by omega⟩
    · have hnot_s : ¬ H.Adj (ρ₂ x).fst (ρ₂ x).snd := by
        rw [hstep]; exact hkmin s (by rcases hs12 with rfl | rfl <;> omega) (by omega)
      have hsub_adj : H.Adj ((N.rot^[k - s]) (ρ₂ x)).fst ((N.rot^[k - s]) (ρ₂ x)).snd := by
        rw [hstep, ← Function.iterate_add_apply, Nat.sub_add_cancel hsk]; exact hkadj
      have hsub_min : ∀ j, 0 < j → j < k - s →
          ¬ H.Adj ((N.rot^[j]) (ρ₂ x)).fst ((N.rot^[j]) (ρ₂ x)).snd := fun j _ _ ↦ by
        rw [hstep, ← Function.iterate_add_apply]; exact hkmin (j + s) (by omega) (by omega)
      have hlt_ks : k - s < k := by rcases hs12 with rfl | rfl <;> omega
      obtain ⟨k', hk'0, hk'eq, hk'min⟩ :=
        ih (k - s) hlt_ks (ρ₂ x) (hstep ▸ hys_in) (by omega) hsub_adj hsub_min
      refine ⟨k' + 1, by omega, ?_, fun j hj0 hjl ↦ ?_⟩
      · rw [Function.iterate_succ_apply, hk'eq, hstep, ← Function.iterate_add_apply,
          Nat.sub_add_cancel hsk]
      · rcases Nat.eq_or_lt_of_le hj0 with rfl | _
        · simpa using hnot_s
        · rw [show j = (j - 1) + 1 by omega, Function.iterate_succ_apply]
          exact hk'min (j - 1) (by omega) (by omega)

/-- Sphericity is inherited under subgraph rotation restriction. -/
theorem RotationMap.IsSpherical.restrictSubgraph [Finite W] {K : SimpleGraph W}
    {N : RotationMap K} (hN : N.IsSpherical) (H : K.Subgraph)
    (hni : ∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w) :
    (N.restrictSubgraph H hni).IsSpherical := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  suffices h : ∀ (n : ℕ) (K : SimpleGraph W) (N : RotationMap K) (H : K.Subgraph)
      (hni : ∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w),
      N.IsSpherical → (K.edgeSet \ H.edgeSet).ncard = n →
      (N.restrictSubgraph H hni).IsSpherical from
    h (K.edgeSet \ H.edgeSet).ncard K N H hni hN rfl
  intro n; induction n with
  | zero =>
    intro K N H hni hN h0
    have hdiff : K.edgeSet \ H.edgeSet = ∅ :=
      (Set.ncard_eq_zero (s := K.edgeSet \ H.edgeSet) (Set.toFinite _)).mp h0
    have hEdgeSub : ∀ u v, K.Adj u v → H.Adj u v := fun u v huv ↦ by
      by_contra hnot
      have hmem : s(u, v) ∈ (∅ : Set (Sym2 W)) := hdiff ▸ ⟨huv, fun hm ↦ hnot (H.mem_edgeSet.mp hm)⟩
      exact hmem
    let eD : H.coe.Dart ≃ K.Dart :=
      { toFun := subDartIncl
        invFun := fun d ↦
          ⟨(⟨d.fst, H.edge_vert (hEdgeSub d.fst d.snd d.adj)⟩,
            ⟨d.snd, H.edge_vert (hEdgeSub d.fst d.snd d.adj).symm⟩), hEdgeSub d.fst d.snd d.adj⟩
        left_inv := fun _ ↦ by ext <;> rfl
        right_inv := fun _ ↦ by ext <;> rfl }
    have hrot : ∀ d : H.coe.Dart, eD ((N.restrictSubgraph H hni).rot d) = N.rot (eD d) := fun d ↦ by
      change subDartIncl ((N.restrictSubgraph H hni).rot d) = N.rot (subDartIncl d)
      obtain ⟨k, _, hkeq, hkmin⟩ := N.restrictSubgraph_rot_spec H hni d
      have hk1 : k = 1 := by
        by_contra hne
        exact hkmin 1 (by omega) (by omega) (hEdgeSub _ _ (N.rot (subDartIncl d)).adj)
      subst hk1; simpa using hkeq
    exact RotationMap.IsSpherical.of_dartEquiv hN eD hrot (fun _ ↦ rfl)
  | succ k ih =>
    intro K N H hni hN hcard
    have hne : (K.edgeSet \ H.edgeSet).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Set.ncard_empty] at hcard; omega
    obtain ⟨e, heK, heH⟩ := hne; induction e using Sym2.ind with | _ a b =>
    have hab : K.Adj a b := K.mem_edgeSet.mp heK; let K' := K.deleteEdges {s(a, b)}
    have hH_sub_K' : ∀ {u v}, H.Adj u v → K'.Adj u v := fun {u v} huv ↦
      ⟨H.adj_sub huv, fun hmem ↦ heH ((Set.mem_singleton_iff.mp hmem.1) ▸ H.mem_edgeSet.mpr huv)⟩
    let H' : K'.Subgraph :=
      { verts := H.verts
        Adj := H.Adj
        adj_sub := @hH_sub_K'
        edge_vert := H.edge_vert
        symm := H.symm }
    let N' := deleteEdgeMap N hab
    have hdiff_eq : K'.edgeSet \ H'.edgeSet = (K.edgeSet \ H.edgeSet) \ {s(a, b)} := by
      ext e'; simp only [Set.mem_sdiff, K', edgeSet_deleteEdges, Set.mem_singleton_iff]
      change (e' ∈ K.edgeSet ∧ e' ≠ s(a, b)) ∧ e' ∉ H.edgeSet ↔
        (e' ∈ K.edgeSet ∧ e' ∉ H.edgeSet) ∧ e' ≠ s(a, b); tauto
    have hcard' : (K'.edgeSet \ H'.edgeSet).ncard = k := by
      have hmem : s(a, b) ∈ K.edgeSet \ H.edgeSet := ⟨heK, heH⟩
      rw [hdiff_eq, Set.ncard_sdiff_singleton_of_mem hmem, hcard]; omega
    have hS' := ih K' N' H' hni (hN.deleteEdge hab) hcard'
    have hrot_eq : N'.restrictSubgraph H' hni = N.restrictSubgraph H hni := by
      ext1; ext d : 1; let ι := deleteEdgeDartIncl (G := K) a b
      obtain ⟨m, hm0, hmeq, hmmin⟩ := N.restrictSubgraph_rot_spec H hni d
      have hmadj : H.Adj ((N.rot^[m]) (subDartIncl (H := H) d)).fst
          ((N.rot^[m]) (subDartIncl (H := H) d)).snd := by
        rw [← hmeq]; exact ((N.restrictSubgraph H hni).rot d).adj
      obtain ⟨k', hk'0, hk'eq, hk'min⟩ := firstReturn_deleteEdge_eq N hab H heH
        (subDartIncl (H := H) d) ⟨⟨(d.fst.val, d.snd.val), hH_sub_K' d.adj⟩, rfl⟩ m hm0 hmadj hmmin
      let dK' : K'.Dart := ⟨(d.fst.val, d.snd.val), hH_sub_K' d.adj⟩
      have hiter_lift : ∀ j : ℕ, ((extendPerm ι (deleteEdgeDartIncl_injective a b) N'.rot)^[j])
          (ι dK') = ι ((N'.rot^[j]) dK') := fun j ↦ by
        induction j with
        | zero => rfl
        | succ j ihj => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihj,
            extendPerm_apply_image]
      have hk'adj' : H'.Adj ((N'.rot^[k']) dK').fst ((N'.rot^[k']) dK').snd := by
        have h1 : ι ((N'.rot^[k']) dK') = (N.rot^[m]) (subDartIncl (H := H) d) := by
          rw [← hiter_lift, show ι dK' = subDartIncl (H := H) d from rfl, hk'eq]
        change H.Adj (ι ((N'.rot^[k']) dK')).fst (ι ((N'.rot^[k']) dK')).snd
        rw [h1, ← hmeq]; exact ((N.restrictSubgraph H hni).rot d).adj
      have hk'min' : ∀ j, 0 < j → j < k' →
          ¬ H'.Adj ((N'.rot^[j]) dK').fst ((N'.rot^[j]) dK').snd := fun j hj0 hjl ↦ by
        change ¬ H.Adj (ι ((N'.rot^[j]) dK')).fst (ι ((N'.rot^[j]) dK')).snd
        rw [← hiter_lift]; exact hk'min j hj0 hjl
      have hnext' : subDartIncl (H := H') ((N'.restrictSubgraph H' hni).rot d) =
          (N'.rot^[k']) dK' := by
        rw [N'.restrictSubgraph_rot_eq_nextSubDart H' hni d]
        exact nextSubDart_eq_of_minimal H' hni N' dK' (H'.edge_vert d.adj) hk'0 hk'adj' hk'min'
      apply subDartIncl_injective (H := H)
      change ι (subDartIncl (H := H') ((N'.restrictSubgraph H' hni).rot d)) =
        subDartIncl (H := H) ((N.restrictSubgraph H hni).rot d)
      rw [hnext', ← hiter_lift, show ι dK' = subDartIncl (H := H) d from rfl, hk'eq, hmeq]
    rwa [hrot_eq] at hS'

private lemma walkEdgeParity_map_subgraph_zero {H : K.Subgraph} {u v : H.verts} (p : H.coe.Walk u v)
    {x : K.Dart} (hx : ¬ H.Adj x.fst x.snd) :
    walkEdgeParity (p.map { toFun := Subtype.val, map_rel' := H.adj_sub }) x.edge = 0 := by
  induction p with
  | nil => rfl
  | @cons a b c hadj q ih =>
    rw [Walk.map_cons, walkEdgeParity_cons, ih, add_zero]
    have hne : x.edge ≠ s(a.val, b.val) := fun hEq ↦ hx <| by
      rw [H.adj_congr_of_sym2 (show s(x.fst, x.snd) = s(a.val, b.val) from hEq)]; exact hadj
    split_ifs with heq <;> [exact (hne heq).elim; rfl]

private lemma walkEdgeParity_map_subgraph_eq {H : K.Subgraph} {u v : H.verts} (p : H.coe.Walk u v)
    (y : H.coe.Dart) :
    walkEdgeParity (p.map { toFun := Subtype.val, map_rel' := H.adj_sub }) (subDartIncl y).edge =
      walkEdgeParity p y.edge := by
  induction p with
  | nil => rfl
  | @cons a b c hadj q ih =>
    rw [Walk.map_cons, walkEdgeParity_cons, walkEdgeParity_cons, ih]
    have hiff : (subDartIncl y).edge = s(a.val, b.val) ↔ y.edge = s(a, b) := by
      change s(y.fst.val, y.snd.val) = s(a.val, b.val) ↔ s(y.fst, y.snd) = s(a, b)
      rw [Sym2.eq_iff, Sym2.eq_iff]; simp [Subtype.ext_iff]
    split_ifs with h1 h2 h2 <;>
      first | rfl | exact (h2 (hiff.mp h1)).elim | exact (h1 (hiff.mpr h2)).elim

private lemma walkEdgeParity_of_darts_nodup {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hnd : p.darts.Nodup) (y : G.Dart) :
    walkEdgeParity p y.edge =
      @ite _ (y ∈ p.darts) (Classical.propDecidable _) (1 : ZMod 2) 0 +
      @ite _ (y.symm ∈ p.darts) (Classical.propDecidable _) (1 : ZMod 2) 0 := by
  induction p with
  | nil => simp [walkEdgeParity_nil]
  | @cons a b c hadj q ih =>
    rw [Walk.darts_cons, List.nodup_cons] at hnd
    rw [walkEdgeParity_cons, ih hnd.2, Walk.darts_cons, List.mem_cons, List.mem_cons]
    let z : G.Dart := ⟨(a, b), hadj⟩; have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases eq_or_ne z y with rfl | hzy
    · have hnot : z ∉ q.darts := hnd.1; have hne_s : z.symm ≠ z := z.symm_ne
      split_ifs <;> simp_all [z]
    · rcases eq_or_ne z y.symm with hz_y | hzy_s
      · have hnot : z ∉ q.darts := hnd.1; have hz_edge : z.edge = s(a, b) := rfl
        have he_eq : y.edge = s(a, b) := by rw [← hz_edge, hz_y, Dart.edge_symm]
        split_ifs <;> simp_all [z, hzy.symm, hz_y.symm]
      · have he_ne : y.edge ≠ s(a, b) := fun h ↦ by
          rcases (dart_edge_eq_iff y z).mp h with rfl | rfl <;> contradiction
        split_ifs <;> simp_all [z, hzy.symm, hzy_s.symm]

/-- **Sector-Face Lemma**: if `K` is connected with spherical rotation map `N`, and `H` is a
connected subgraph of `K` with no isolated vertices, then for any chord dart `d : K.Dart`
(`¬ H.Adj d.fst d.snd`) with both endpoints in `H.verts`, the first `H`-darts reached from `d` and
`d.symm` under `N.rot` belong to the same face of `N.restrictSubgraph H hni`. -/
theorem restrictSubgraph_sectorFace_eq [Finite W] {K : SimpleGraph W} {N : RotationMap K}
    (hconnK : K.Connected) (hN : N.IsSpherical) (H : K.Subgraph)
    (hni : ∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w) (hconnH : H.coe.Connected)
    (d : K.Dart) (hd : ¬ H.Adj d.fst d.snd) (hv₁ : d.fst ∈ H.verts) (hv₂ : d.snd ∈ H.verts) :
    (N.restrictSubgraph H hni).faceOf (nextSubDart H hni N d hv₁) =
      (N.restrictSubgraph H hni).faceOf (nextSubDart H hni N d.symm hv₂) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W; let _ : Nonempty K.Dart := ⟨d⟩
  let _ : Finite H.coe.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let M := N.restrictSubgraph H hni
  let e₁ := nextSubDart H hni N d hv₁; let e₂ := nextSubDart H hni N d.symm hv₂
  let f₀ := M.faceOf e₁
  let cK : K.Walk e₁.fst.val e₁.fst.val :=
    (M.faceCycle e₁).map { toFun := Subtype.val, map_rel' := H.adj_sub }
  obtain ⟨U, hU⟩ := hN.exists_faceSet_boundary_eq hconnK (vertexBoundaryMap_walkEdgeParity cK)
  have hc_nd : (M.faceCycle e₁).darts.Nodup := by
    rw [M.faceCycle_darts, List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj hEq; rw [List.mem_range] at hi hj
    exact Function.iterate_injOn_Iio_minimalPeriod hi hj hEq
  have hU_nonH : ∀ x : K.Dart, ¬ H.Adj x.fst x.snd → (N.faceOf x ∈ U ↔ N.faceOf x.symm ∈ U) := by
    intro x hx
    have hnot : walkEdgeParity cK x.edge ≠ 1 := by
      rw [walkEdgeParity_map_subgraph_zero (M.faceCycle e₁) hx]; decide
    have hiff := mt (hU x).mpr hnot; tauto
  have hU_rot_nonH : ∀ x : K.Dart, ¬ H.Adj x.fst x.snd →
      (N.faceOf (N.rot x) ∈ U ↔ N.faceOf x ∈ U) := fun x hx ↦ by
    rw [N.faceOf_rot_symm]; exact (hU_nonH x hx).symm
  have hU_next : ∀ (x : K.Dart) (_ : ¬ H.Adj x.fst x.snd) (hvx : x.fst ∈ H.verts),
      N.faceOf (subDartIncl (nextSubDart H hni N x hvx)) ∈ U ↔ N.faceOf x ∈ U := by
    intro x hx hvx; obtain ⟨k, hk0, hkeq, hkmin⟩ := nextSubDart_spec H hni N x hvx; rw [hkeq]
    have hiter : ∀ j : ℕ, 0 < j → j ≤ k → (N.faceOf ((N.rot^[j]) x) ∈ U ↔ N.faceOf x ∈ U) := by
      intro j
      induction j with
      | zero => intro h0; omega
      | succ j ih =>
        intro _ hjk; rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact hU_rot_nonH x hx
        · rw [Function.iterate_succ_apply']
          exact (hU_rot_nonH _ (hkmin j hj0 (by omega))).trans (ih hj0 (by omega))
    exact hiter k hk0 le_rfl
  let a : H.coe.Dart → ZMod 2 := fun y ↦ if N.faceOf (subDartIncl y) ∈ U then 1 else 0
  let b : H.coe.Dart → ZMod 2 := fun y ↦ if M.faceOf y = f₀ then 1 else 0
  have ha_symm : ∀ y : H.coe.Dart, a y + a y.symm = b y + b y.symm := fun y ↦ by
    have hpar : walkEdgeParity cK (subDartIncl y).edge = b y + b y.symm := by
      rw [walkEdgeParity_map_subgraph_eq, walkEdgeParity_of_darts_nodup (M.faceCycle e₁) hc_nd y]
      have hy_iff : y ∈ (M.faceCycle e₁).darts ↔ M.faceOf y = f₀ := by
        rw [M.mem_faceCycle_darts_iff, ← M.faceOf_eq_iff, eq_comm]
      have hys_iff : y.symm ∈ (M.faceCycle e₁).darts ↔ M.faceOf y.symm = f₀ := by
        rw [M.mem_faceCycle_darts_iff, ← M.faceOf_eq_iff, eq_comm]
      dsimp only [b]; split_ifs <;> simp_all
    have hcross : walkEdgeParity cK (subDartIncl y).edge = 1 ↔
        (N.faceOf (subDartIncl y) ∈ U ↔ N.faceOf (subDartIncl y).symm ∉ U) := by
      simpa only [subDartIncl_symm] using hU (subDartIncl y)
    rw [hpar] at hcross; have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    dsimp only [a, b] at hcross ⊢
    by_cases h1 : N.faceOf (subDartIncl y) ∈ U <;>
      by_cases h2 : N.faceOf (subDartIncl y).symm ∈ U <;>
      by_cases h3 : M.faceOf y = f₀ <;> by_cases h4 : M.faceOf y.symm = f₀ <;> simp_all
  have ha_rot : ∀ y : H.coe.Dart, a (M.rot y) = a y.symm := fun y ↦ by
    obtain ⟨k, hk0, hkeq, hkmin⟩ := N.restrictSubgraph_rot_spec H hni y
    have h1 : N.faceOf (subDartIncl (M.rot y)) ∈ U ↔ N.faceOf (N.rot (subDartIncl y)) ∈ U := by
      rw [hkeq]
      have hiter : ∀ j : ℕ, 1 ≤ j → j ≤ k →
          (N.faceOf ((N.rot^[j]) (subDartIncl y)) ∈ U ↔
            N.faceOf (N.rot (subDartIncl y)) ∈ U) := fun j hj1 hjk ↦ by
        induction j with
        | zero => omega
        | succ j ih =>
          rcases Nat.eq_zero_or_pos j with rfl | hj0
          · rfl
          · rw [Function.iterate_succ_apply']
            exact (hU_rot_nonH _ (hkmin j hj0 (by omega))).trans (ih hj0 (by omega))
      exact hiter k hk0 le_rfl
    rw [N.faceOf_rot_symm, ← subDartIncl_symm] at h1
    dsimp only [a]; simp only [subDartIncl_symm] at h1 ⊢
    by_cases hy : N.faceOf (subDartIncl y).symm ∈ U <;> simp [h1, hy]
  let c : H.coe.Dart → ZMod 2 := fun y ↦ a y + b y
  have hc_facePerm : ∀ y : H.coe.Dart, c (M.facePerm y) = c y := fun y ↦ by
    have ha' : a (M.facePerm y) = a y := by
      rw [M.facePerm_apply, ha_rot y.symm, Dart.symm_symm]
    have hb' : b (M.facePerm y) = b y := by dsimp only [b]; rw [M.faceOf_facePerm]
    exact congrArg₂ (· + ·) ha' hb'
  have hc_symm : ∀ y : H.coe.Dart, c y.symm = c y := fun y ↦ by
    dsimp only [c]
    have hadd : (a y + b y) + (a y.symm + b y.symm) = 0 := by
      calc (a y + b y) + (a y.symm + b y.symm) = (a y + a y.symm) + (b y + b y.symm) := by ring
        _ = 0 := by rw [ha_symm]; exact CharTwo.add_self_eq_zero _
    have h2 : ∀ u v : ZMod 2, u + v = 0 → v = u := by decide
    exact h2 _ _ hadd
  have hc_const : c e₁ = c e₂ := by
    have horb := (M.mem_orbit_closure_iff_reachable (d₁ := e₁) (d₂ := e₂)).mpr
      (hconnH e₁.fst e₂.fst)
    rw [M.closure_rot_symm_eq_closure_facePerm_symm] at horb
    obtain ⟨⟨g, hg⟩, hge⟩ := horb
    have hinv : ∀ {k : Equiv.Perm H.coe.Dart},
        k ∈ Subgroup.closure ({M.facePerm, paDartSymm H.coe} : Set (Equiv.Perm H.coe.Dart)) →
        ∀ y : H.coe.Dart, c (k y) = c y := fun hk ↦ by
      induction hk using Subgroup.closure_induction with
      | mem x hx =>
        intro y; rcases hx with rfl | rfl
        · exact hc_facePerm y
        · exact hc_symm y
      | one => intro y; rfl
      | mul x y _ _ ihx ihy => intro z; exact (ihx (y z)).trans (ihy z)
      | inv x _ ihx => intro y; have h := ihx (x⁻¹ y); simp at h; exact h.symm
    have h1 := hinv hg e₁; change c (g e₁) = c e₁ at h1
    rw [show g e₁ = e₂ from hge] at h1; exact h1.symm
  have ha_eq : a e₁ = a e₂ := by
    have hiff : N.faceOf (subDartIncl e₁) ∈ U ↔ N.faceOf (subDartIncl e₂) ∈ U :=
      (hU_next d hd hv₁).trans ((hU_nonH d hd).trans (hU_next d.symm (fun h ↦ hd h.symm) hv₂).symm)
    simp only [a, hiff]
  have hb_eq : b e₁ = b e₂ := by
    dsimp only [c] at hc_const; rw [ha_eq] at hc_const; exact add_left_cancel hc_const
  have hbe1 : b e₁ = 1 := by simp [b, f₀]
  rw [hbe1] at hb_eq; by_contra hne
  have hne' : M.faceOf e₂ ≠ f₀ := fun h ↦ hne h.symm
  simp only [b, hne', ↓reduceIte] at hb_eq; exact one_ne_zero hb_eq

end SubgraphRestriction

end SimpleGraph
