/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.Replication.CliqueReplication
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Covering a perfect graph with stable sets by weight

Give each vertex `z` of a perfect graph a weight `w z`. This file shows that there are stable sets
`S 0, …, S (m - 1)`, where `m` is the largest total weight of a clique, such that each vertex `z`
lies in exactly `w z` of them. Replicating each vertex `w z` times keeps the graph perfect, and a
colouring of the new graph gives the stable sets.

## Main results

* `exists_weighted_stable_cover`: the stable sets
* `exists_weighted_colouring`: the same fact as a colouring that gives each vertex `z` a set of
  `w z` colours

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Count the copies `(i, z)`, `i < w z`, in a finite set `R` by their vertex `z`: each vertex has
at most `w z` copies. -/
private theorem card_le_sum_weights_image {W : Type*} [DecidableEq W] {n : ℕ} (w : W → ℕ)
    (R : Finset {p : Fin n × W // p.1.val < w p.2}) :
    R.card ≤ ∑ z ∈ R.image (fun x ↦ x.1.2), w z := by
  let Q := R.image (fun x : {p : Fin n × W // p.1.val < w p.2} ↦ x.1.2)
  let Source := {x : {p : Fin n × W // p.1.val < w p.2} // x ∈ R}
  let Target := Sigma fun z : {z : W // z ∈ Q} ↦ Fin (w z)
  let f : Source → Target := fun x ↦
    ⟨⟨x.1.1.2, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩, ⟨x.1.1.1.val, x.1.2⟩⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext (congrArg (fun q : Target ↦ q.2.val) hxy)
    · exact congrArg (fun q : Target ↦ q.1.1) hxy
  calc
    R.card = Fintype.card Source := by simp [Source]
    _ ≤ Fintype.card Target := Fintype.card_le_of_injective f hf
    _ = ∑ z ∈ Q, w z := by simpa [Target] using (Finset.sum_attach Q (fun z ↦ w z))

/-- Suppose `color` gives different colours to different copies `(i, z)` and `(j, z)` of the same
vertex, where `i, j < w z ≤ n`. Then each vertex `z` gets exactly `w z` colours. -/
private theorem ncard_colours_eq {W : Type*} {n : ℕ} (w : W → ℕ) (hw : ∀ z, w z ≤ n)
    (color : {p : Fin n × W // p.1.val < w p.2} → Fin n)
    (hcolor : ∀ x y, x ≠ y → x.1.2 = y.1.2 → color x ≠ color y) (z : W) :
    {c | ∃ x, x.1.2 = z ∧ color x = c}.ncard = w z := by
  let Iz := {i : Fin n // i.val < w z}
  let occ : Iz → {p : Fin n × W // p.1.val < w p.2} := fun i ↦ ⟨(i.1, z), i.2⟩
  let f : Iz → Fin n := fun i ↦ color (occ i)
  have hf : Function.Injective f := by
    intro i j hij
    have hocc : occ i = occ j := by
      by_contra hne
      exact hcolor _ _ hne rfl hij
    apply Subtype.ext
    exact Fin.ext (congrArg (fun x : {p : Fin n × W // p.1.val < w p.2} ↦ x.1.1.val) hocc)
  have hrange : Set.range f = {c | ∃ x, x.1.2 = z ∧ color x = c} := by
    ext c
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨occ i, rfl, rfl⟩
    · rintro ⟨x, hxz, hxc⟩
      let i : Iz := ⟨x.1.1, by rw [← hxz]; exact x.2⟩
      have hoccix : occ i = x := by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · exact hxz.symm
      refine ⟨i, ?_⟩
      simp only [f]
      rw [hoccix]
      exact hxc
  rw [← hrange, Set.ncard_range_of_injective hf]
  let e : Iz ≃ Fin (w z) :=
    { toFun := fun i ↦ ⟨i.val, i.2⟩
      invFun := fun i ↦ ⟨⟨i.val, i.isLt.trans_le (hw z)⟩, i.isLt⟩
      left_inv := by
        intro i
        apply Subtype.ext
        apply Fin.ext
        rfl
      right_inv := by
        intro i
        apply Fin.ext
        rfl }
  simpa using Nat.card_congr e

/-- Let `L` be perfect with weights `w`, and let `m` be the largest total weight of a clique. Then
there are `m` stable sets such that every vertex `z` lies in exactly `w z` of them. -/
theorem exists_weighted_stable_cover
    {W : Type*} [Fintype W]
    (L : SimpleGraph W) (w : W → ℕ) (hL : L.IsPerfect) :
    let cliqueWeights : Finset ℕ :=
      (@Finset.filter (Finset W)
        (fun Q ↦ L.IsClique (Q : Set W))
        (fun _ ↦ Classical.propDecidable _)
        Finset.univ.powerset).image (fun Q ↦ ∑ z ∈ Q, w z)
    let hnonempty : cliqueWeights.Nonempty := by
      refine ⟨0, ?_⟩
      simp only [cliqueWeights, Finset.mem_image]
      refine ⟨∅, ?_, by simp⟩
      simp
    let omega_w : ℕ := cliqueWeights.max' hnonempty
    ∃ S : Fin omega_w → Set W,
      (∀ i, Set.Pairwise (S i) (fun x y ↦ ¬ L.Adj x y)) ∧
      ∀ z, {i | z ∈ S i}.ncard = w z := by
  classical
  intro cliqueWeights hnonempty omega_w
  have hweight_le (z : W) : w z ≤ omega_w := by
    apply Finset.le_max' cliqueWeights (w z)
    refine Finset.mem_image.mpr ⟨{z}, ?_, by simp⟩
    simp
  by_cases homega : omega_w = 0
  · let S : Fin omega_w → Set W := fun _ ↦ ∅
    refine ⟨S, ?_, ?_⟩
    · intro i
      simp [S]
    · intro z
      have hwz : w z = 0 :=
        Nat.eq_zero_of_le_zero (homega ▸ hweight_le z)
      simp [S, hwz]
  · have homega_pos : 0 < omega_w := Nat.pos_of_ne_zero homega
    let A : Fin omega_w → Set W := fun i ↦ {z | i.val < w z}
    let Omega := {p : Fin omega_w × W // p.2 ∈ A p.1}
    let proj : Omega → W := fun p ↦ p.1.2
    let LOmega : SimpleGraph Omega :=
      { Adj := fun x y ↦ x ≠ y ∧
          (proj x = proj y ∨ L.Adj (proj x) (proj y))
        symm := by
          refine ⟨?_⟩
          intro x y h
          exact ⟨h.1.symm, h.2.elim (fun hxy ↦ Or.inl hxy.symm)
            (fun hxy ↦ Or.inr hxy.symm)⟩
        loopless := by
          refine ⟨?_⟩
          intro x h
          exact h.1 rfl }
    have hLOmega : LOmega.IsPerfect := by
      simpa [A, Omega, proj, LOmega] using
        (isPerfect_replicate_cliques L omega_w A hL)
    obtain ⟨R, hR⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := LOmega)
    let Q : Finset W := R.image proj
    have hQclique : L.IsClique (Q : Set W) := by
      rw [SimpleGraph.isClique_iff]
      intro x hx y hy hxy
      simp only [Q, Finset.mem_coe, Finset.mem_image] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      have hab : a ≠ b := fun e ↦ hxy (congrArg proj e)
      exact (hR.1 (by simpa using ha) (by simpa using hb) hab).2.resolve_left hxy
    have hRcard_le_weight : R.card ≤ ∑ z ∈ Q, w z := card_le_sum_weights_image w R
    have hQweight_mem : (∑ z ∈ Q, w z) ∈ cliqueWeights := by
      refine Finset.mem_image.mpr ⟨Q, ?_, rfl⟩
      simpa [cliqueWeights] using hQclique
    have hcliqueNum_le : LOmega.cliqueNum ≤ omega_w := by
      rw [← hR.2]
      exact hRcard_le_weight.trans
        (Finset.le_max' cliqueWeights (∑ z ∈ Q, w z) hQweight_mem)
    have hcolorable_cliqueNum : LOmega.Colorable LOmega.cliqueNum := by
      have heq := hLOmega Set.finite_univ
      rw [SimpleGraph.chromaticNumber_congr (SimpleGraph.induceUnivIso LOmega),
        SimpleGraph.cliqueNum_congr (SimpleGraph.induceUnivIso LOmega)] at heq
      rw [← SimpleGraph.chromaticNumber_le_iff_colorable, heq]
    obtain ⟨color⟩ := SimpleGraph.Colorable.mono hcliqueNum_le hcolorable_cliqueNum
    let S : Fin omega_w → Set W := fun c ↦
      {z | ∃ x : Omega, proj x = z ∧ color x = c}
    refine ⟨S, ?_, ?_⟩
    · intro c x hx y hy hxy hxyAdj
      obtain ⟨a, ha, hac⟩ := hx
      obtain ⟨b, hb, hbc⟩ := hy
      have hab : a ≠ b := by
        intro e
        exact hxy (ha ▸ hb ▸ congrArg proj e)
      have hadj : L.Adj (proj a) (proj b) := by
        simpa only [ha, hb] using hxyAdj
      exact color.valid ⟨hab, Or.inr hadj⟩ (hac.trans hbc.symm)
    · exact ncard_colours_eq w hweight_le color
        (fun x y hne hxy ↦ color.valid ⟨hne, Or.inl hxy⟩)

/-- Let `L` be perfect with weights `w`, and suppose every clique of `L` has total weight at most
`n`. Then each vertex `z` can be given a set of `w z` colours out of `n` so that adjacent vertices
get disjoint sets. -/
theorem exists_weighted_colouring {W : Type*} [Finite W] (L : SimpleGraph W) (hL : L.IsPerfect)
    (w : W → ℕ) (n : ℕ) (hw : ∀ Q : Finset W, L.IsClique (Q : Set W) → ∑ z ∈ Q, w z ≤ n) :
    ∃ P : W → Set (Fin n), (∀ z, (P z).ncard = w z) ∧
      ∀ x y, L.Adj x y → Disjoint (P x) (P y) := by
  have := Fintype.ofFinite W
  have hcov := exists_weighted_stable_cover L w hL
  extract_lets cliqueWeights hne m at hcov
  obtain ⟨S, hstable, hcount⟩ := hcov
  have hm : m ≤ n := by
    obtain ⟨Q, hQ, hQw⟩ := Finset.mem_image.mp (Finset.max'_mem cliqueWeights hne)
    exact hQw.symm.trans_le
      (hw Q (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _ |>.mp hQ).2)
  refine ⟨fun z => Fin.castLE hm '' {i | z ∈ S i}, fun z => ?_, fun x y hxy => ?_⟩
  · rw [Set.ncard_image_of_injective _ (Fin.castLE_injective hm)]
    exact hcount z
  · rw [Set.disjoint_left]
    rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, hij⟩
    obtain rfl := Fin.castLE_injective hm hij
    exact hstable j hi hj hxy.ne hxy

end PaperLib.PerfectGraph
