module

public import PaperLib.Combinatorics.RibbonGraph.RotationMap.Planarity

import PaperLib.Topology.JordanCurve.PlanarGraph.Models
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Light Vertices with Few High-Degree Neighbors in Planar Graphs

Every finite nonempty topologically planar simple graph contains a vertex of degree at most `5`
having at most `2` neighbors of degree at least `11` (the balanced discharging theorem of
Balogh, Kochol, Pluhár, and Yu):

1. **Connected genus-`0` maps of minimum degree at least `3`**: using the corner-discharging
   conservation law (`SimpleGraph.sum_dischargedCharge_eq_sum_initialCharge` and
   `SimpleGraph.sum_initialCharge_eq`) on a genus-`0` rotation system `ρ`, vertex-to-vertex
   transfers (`1/3` to neighbors of degree `≤ 4`, `2/9` to neighbors of degree `5` from vertices of
   degree `≥ 11`) combined with `3`-face corner transfers (`0` from degree `3`, `1/2` from degree
   `4` when at most one face vertex has degree `≥ 11`, `1/3` from degrees `5..10`, and the uniform
   residual from face vertices of degree `≥ 11`) leave every face and every vertex with
   nonnegative discharged charge if every vertex of degree `≤ 5` has at least `3` neighbors of
   degree `≥ 11`, contradicting total initial charge `-8`.
2. **Arbitrary finite nonempty topologically planar simple graphs**: reducing to a connected
   component `C` handles vertices of degree `≤ 2` directly and otherwise applies the genus-`0`
   rotation theorem to `G.induce C.supp` via
   `SimpleGraph.IsTopologicallyPlanar.exists_isGraphRotation_rotationGenus_eq_zero`.
3. **Base and sharpness witnesses**: concrete verifications under standard Lean axioms on
   `cycleGraph 3`, `completeGraph (Fin 4)`, `completeGraph (Fin 7)` (necessity of planarity), and
   `completeBipartiteGraph (Fin 2) (Fin 11)` (sharpness of the `≤ 2` bound).

## Main declarations

* `SimpleGraph.exists_degree_le_five_at_most_two_high_of_rotationGenus_eq_zero`: every connected
  finite simple graph of minimum degree at least `3` admitting a genus-`0` rotation system has a
  vertex of degree at most `5` with at most `2` neighbors of degree at least `11`.
* `SimpleGraph.IsTopologicallyPlanar.exists_degree_le_five_at_most_two_high`: every finite
  nonempty topologically planar simple graph has a vertex of degree at most `5` with at most `2`
  neighbors of degree at least `11`.
* `SimpleGraph.isTopologicallyPlanar_and_degree_cycleGraph_three`,
  `SimpleGraph.isTopologicallyPlanar_and_degree_completeGraph_fin4`,
  `SimpleGraph.not_exists_degree_le_five_completeGraph_fin7`,
  `SimpleGraph.sharp_two_high_completeBipartiteGraph_fin_two_eleven`: concrete base and sharpness
  witnesses under standard Lean axioms.

## References

* Daniel W. Cranston, Hudson LaFayette, *The $t$-Tone Chromatic Number of Classes of Sparse
  Graphs*, arXiv:2212.00610 (2022) (source licensed under CC BY 4.0).
-/

public section

open Equiv Equiv.Perm

namespace SimpleGraph

/-! ### 1. Discharging Definitions and Three-Face Charge Nonnegativity -/

section DischargingSetup

variable {V : Type*} [Fintype V]

private def highNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  (G.neighborFinset v).filter (fun w : V ↦ 11 ≤ G.degree w)

private lemma mem_highNeighbors_iff {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V} :
    w ∈ highNeighbors G v ↔ G.Adj v w ∧ 11 ≤ G.degree w := by
  simp [highNeighbors, mem_neighborFinset]

private lemma highNeighbors_subset (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    highNeighbors G v ⊆ G.neighborFinset v :=
  Finset.filter_subset _ _

private def vvCost (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℚ :=
  if G.degree v ≤ 4 then 1 / 3 else if G.degree v = 5 then 2 / 9 else 0

private def tauVV (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℚ :=
  if 11 ≤ G.degree u ∧ G.Adj u v then vvCost G v else 0

private lemma vvCost_div_two_le (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    vvCost G v / 2 ≤ 1 / 6 := by
  dsimp [vvCost]
  split_ifs <;> norm_num

private lemma adj_high_of_degree_eq_three {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V}
    (hbad : ∀ x : V, G.degree x ≤ 5 → 3 ≤ (highNeighbors G x).card)
    (hv : G.degree v = 3) (hadj : G.Adj v w) : 11 ≤ G.degree w := by
  have hle : 3 ≤ (highNeighbors G v).card := hbad v (by omega)
  have hsub : highNeighbors G v ⊆ G.neighborFinset v := highNeighbors_subset G v
  have hcard : (G.neighborFinset v).card ≤ (highNeighbors G v).card := by
    rw [card_neighborFinset_eq_degree, hv]; exact hle
  have heq : highNeighbors G v = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub hcard
  have hw : w ∈ highNeighbors G v := by
    rw [heq, mem_neighborFinset]; exact hadj
  exact (mem_highNeighbors_iff.mp hw).2

variable [DecidableEq V]

private def faceVerts (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (f : RotationFace G ρ) : Finset V :=
  (rotationFaceDarts G ρ f).image (fun d : G.Dart ↦ d.fst)

private def faceHighCount (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (f : RotationFace G ρ) : ℕ :=
  ((faceVerts G ρ f).filter (fun w : V ↦ 11 ≤ G.degree w)).card

private def nonHighFaceGive (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (f : RotationFace G ρ) (v : V) : ℚ :=
  if G.degree v = 4 then (if faceHighCount G ρ f ≤ 1 then 1 / 2 else 0)
  else if 5 ≤ G.degree v ∧ G.degree v ≤ 10 then 1 / 3
  else 0

private def sumNonHigh (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (f : RotationFace G ρ) : ℚ :=
  ∑ w ∈ faceVerts G ρ f, nonHighFaceGive G ρ f w

private def faceGive (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (f : RotationFace G ρ) (v : V) : ℚ :=
  if 11 ≤ G.degree v then (1 - sumNonHigh G ρ f) / (faceHighCount G ρ f : ℚ)
  else nonHighFaceGive G ρ f v

private def vertToFace (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (d : G.Dart) : ℚ :=
  if rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 3 then
    faceGive G ρ (rotationFaceOf G ρ d) d.fst
  else 0

private def tauD (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (d : G.Dart) : ℚ :=
  - vertToFace G ρ d

private lemma threeFace_dart_spec {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {d : G.Dart}
    (hdeg : rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 3) :
    let d₁ := rotationFacePerm G ρ d
    let d₂ := rotationFacePerm G ρ d₁
    d₁.fst = d.snd ∧ d₂.fst = (ρ d).snd ∧ d₁.snd = (ρ d).snd ∧
      d.fst ≠ d.snd ∧ d.fst ≠ (ρ d).snd ∧ d.snd ≠ (ρ d).snd ∧
      G.Adj d.fst d.snd ∧ G.Adj d.snd (ρ d).snd ∧ G.Adj (ρ d).snd d.fst ∧
      rotationFaceDarts G ρ (rotationFaceOf G ρ d) = {d, d₁, d₂} ∧
      faceVerts G ρ (rotationFaceOf G ρ d) = {d.fst, d.snd, (ρ d).snd} := by
  intro d₁ d₂
  obtain ⟨hclose, h01, h02, h12, ha01, ha12, ha20, hdarts⟩ := threeFace_spec hρ hdeg
  have hd2_symm : d₂.symm = ρ d := by
    have hperm : ρ⁻¹ d₂.symm = d := hclose
    have hperm2 := congrArg ρ hperm
    simpa using hperm2
  have hd1_fst : d₁.fst = d.snd := rotationFacePerm_fst hρ d
  have hd2_fst : d₂.fst = d₁.snd := rotationFacePerm_fst hρ d₁
  have hd1_snd : d₁.snd = (ρ d).snd := by
    rw [← hd2_fst]
    exact congrArg (fun e : G.Dart ↦ e.snd) hd2_symm
  have hd2_fst' : d₂.fst = (ρ d).snd := hd2_fst.trans hd1_snd
  rw [hd1_snd] at h02 h12 ha12 ha20
  have hverts : faceVerts G ρ (rotationFaceOf G ρ d) = {d.fst, d.snd, (ρ d).snd} := by
    rw [faceVerts, hdarts, Finset.image_insert, Finset.image_insert, Finset.image_singleton,
      hd1_fst, hd2_fst']
  exact ⟨hd1_fst, hd2_fst', hd1_snd, h01, h02, h12, ha01, ha12, ha20, hdarts, hverts⟩

private lemma sum_vertToFace_threeFace {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {f : RotationFace G ρ}
    (hdeg : rotationFaceDegree G ρ f = 3) :
    ∑ d ∈ rotationFaceDarts G ρ f, vertToFace G ρ d =
      ∑ v ∈ faceVerts G ρ f, faceGive G ρ f v := by
  obtain ⟨d, rfl⟩ := rotationFaceOf_surjective G ρ f
  obtain ⟨hd1_fst, hd2_fst, _, h01, h02, h12, _, _, _, hdarts, hverts⟩ :=
    threeFace_dart_spec hρ hdeg
  have hcongr : ∑ e ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ d), vertToFace G ρ e =
      ∑ e ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ d),
        faceGive G ρ (rotationFaceOf G ρ d) e.fst := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [mem_rotationFaceDarts_iff] at he
    simp [vertToFace, he, hdeg]
  rw [hcongr, hdarts, hverts]
  set d₁ := rotationFacePerm G ρ d
  set d₂ := rotationFacePerm G ρ d₁
  have hne_d_d1 : d ≠ d₁ := fun h ↦
    h01 (by simpa [hd1_fst] using congrArg (fun x : G.Dart ↦ x.fst) h)
  have hne_d_d2 : d ≠ d₂ := fun h ↦
    h02 (by simpa [hd2_fst] using congrArg (fun x : G.Dart ↦ x.fst) h)
  have hne_d1_d2 : d₁ ≠ d₂ := fun h ↦
    h12 (by simpa [hd1_fst, hd2_fst] using congrArg (fun x : G.Dart ↦ x.fst) h)
  have hm1 : d₁ ∉ ({d₂} : Finset G.Dart) := Finset.mem_singleton.not.mpr hne_d1_d2
  have hm0 : d ∉ ({d₁, d₂} : Finset G.Dart) := by
    simp [Finset.mem_insert, Finset.mem_singleton, hne_d_d1, hne_d_d2]
  have hv1 : d.snd ∉ ({(ρ d).snd} : Finset V) := Finset.mem_singleton.not.mpr h12
  have hv0 : d.fst ∉ ({d.snd, (ρ d).snd} : Finset V) := by
    simp [Finset.mem_insert, Finset.mem_singleton, h01, h02]
  rw [Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_singleton,
    Finset.sum_insert hv0, Finset.sum_insert hv1, Finset.sum_singleton, hd1_fst, hd2_fst]

private lemma dischargedFaceCharge_nonneg {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hbad : ∀ v : V, G.degree v ≤ 5 → 3 ≤ (highNeighbors G v).card)
    (f : RotationFace G ρ) :
    0 ≤ dischargedFaceCharge G ρ (tauD G ρ) f := by
  have h3 : 3 ≤ rotationFaceDegree G ρ f :=
    three_le_rotationFaceDegree hρ (fun v ↦ by have := hmin v; omega) f
  rw [dischargedFaceCharge_def, initialFaceCharge_def]
  have htau : ∑ d ∈ rotationFaceDarts G ρ f, tauD G ρ d =
      - ∑ d ∈ rotationFaceDarts G ρ f, vertToFace G ρ d := by
    simp only [tauD, Finset.sum_neg_distrib]
  rw [htau, sub_neg_eq_add]
  by_cases hdeg : rotationFaceDegree G ρ f = 3
  · rw [hdeg, sum_vertToFace_threeFace hρ hdeg]
    have hsum_ge : 1 ≤ ∑ v ∈ faceVerts G ρ f, faceGive G ρ f v := by
      by_cases hcnt : faceHighCount G ρ f = 0
      · obtain ⟨d, rfl⟩ := rotationFaceOf_surjective G ρ f
        obtain ⟨_, _, _, h01, h02, h12, ha01, ha12, ha20, _, hverts⟩ :=
          threeFace_dart_spec hρ hdeg
        have hnone : ∀ v ∈ faceVerts G ρ (rotationFaceOf G ρ d), ¬ 11 ≤ G.degree v := by
          intro v hv hhv
          have hmem : v ∈ (faceVerts G ρ (rotationFaceOf G ρ d)).filter
              (fun w : V ↦ 11 ≤ G.degree w) := Finset.mem_filter.mpr ⟨hv, hhv⟩
          have hpos : 0 < faceHighCount G ρ (rotationFaceOf G ρ d) := Finset.card_pos.mpr ⟨v, hmem⟩
          omega
        have hnodeg3 : ∀ v ∈ faceVerts G ρ (rotationFaceOf G ρ d), G.degree v ≠ 3 := by
          intro v hv hv3
          rw [hverts] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact hnone d.snd (by rw [hverts]; simp) (adj_high_of_degree_eq_three hbad hv3 ha01)
          · exact hnone (ρ d).snd (by rw [hverts]; simp)
              (adj_high_of_degree_eq_three hbad hv3 ha12)
          · exact hnone d.fst (by rw [hverts]; simp) (adj_high_of_degree_eq_three hbad hv3 ha20)
        have hge_third : ∀ v ∈ faceVerts G ρ (rotationFaceOf G ρ d),
            (1 / 3 : ℚ) ≤ faceGive G ρ (rotationFaceOf G ρ d) v := by
          intro v hv
          have hminv := hmin v
          have hnh := hnone v hv
          have hnd3 := hnodeg3 v hv
          dsimp [faceGive, nonHighFaceGive]
          split_ifs <;> first | (norm_num; done) | exact False.elim (by omega)
        have hcard3 : (faceVerts G ρ (rotationFaceOf G ρ d)).card = 3 := by
          rw [hverts, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_singleton]
          · exact Finset.mem_singleton.not.mpr h12
          · simp [Finset.mem_insert, Finset.mem_singleton, h01, h02]
        have hsum_lb := Finset.sum_le_sum fun v hv ↦ hge_third v hv
        rw [Finset.sum_const, hcard3, nsmul_eq_mul] at hsum_lb
        linarith
      · have hsplit := (Finset.sum_filter_add_sum_filter_not (faceVerts G ρ f)
          (fun w : V ↦ 11 ≤ G.degree w) (faceGive G ρ f)).symm
        have hH : ∑ v ∈ (faceVerts G ρ f).filter (fun w : V ↦ 11 ≤ G.degree w),
            faceGive G ρ f v = 1 - sumNonHigh G ρ f := by
          have hcongr : ∑ v ∈ (faceVerts G ρ f).filter (fun w : V ↦ 11 ≤ G.degree w),
              faceGive G ρ f v =
              ∑ _ ∈ (faceVerts G ρ f).filter (fun w : V ↦ 11 ≤ G.degree w),
                ((1 - sumNonHigh G ρ f) / (faceHighCount G ρ f : ℚ)) := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            have hhv := (Finset.mem_filter.mp hv).2
            simp [faceGive, hhv]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
          change (faceHighCount G ρ f : ℚ) *
              ((1 - sumNonHigh G ρ f) / (faceHighCount G ρ f : ℚ)) =
            1 - sumNonHigh G ρ f
          exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hcnt)
        have hnH : ∑ v ∈ (faceVerts G ρ f).filter (fun w : V ↦ ¬ 11 ≤ G.degree w),
            faceGive G ρ f v = sumNonHigh G ρ f := by
          have hcongr : ∑ v ∈ (faceVerts G ρ f).filter (fun w : V ↦ ¬ 11 ≤ G.degree w),
              faceGive G ρ f v =
              ∑ v ∈ (faceVerts G ρ f).filter (fun w : V ↦ ¬ 11 ≤ G.degree w),
                nonHighFaceGive G ρ f v := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            have hnhv := (Finset.mem_filter.mp hv).2
            simp [faceGive, hnhv]
          have hzero : ∑ v ∈ (faceVerts G ρ f).filter (fun w : V ↦ 11 ≤ G.degree w),
              nonHighFaceGive G ρ f v = 0 := by
            refine Finset.sum_eq_zero fun v hv ↦ ?_
            have hhv := (Finset.mem_filter.mp hv).2
            dsimp [nonHighFaceGive]
            split_ifs <;> first | rfl | omega
          have hsplit2 := (Finset.sum_filter_add_sum_filter_not (faceVerts G ρ f)
            (fun w : V ↦ 11 ≤ G.degree w) (nonHighFaceGive G ρ f)).symm
          rw [hcongr]
          change _ = ∑ w ∈ faceVerts G ρ f, nonHighFaceGive G ρ f w
          linarith [hzero, hsplit2]
        rw [hsplit, hH, hnH]
        linarith
    have h3Q : ((3 : ℕ) : ℚ) = 3 := by norm_num
    rw [h3Q]
    linarith
  · have hzero : ∑ d ∈ rotationFaceDarts G ρ f, vertToFace G ρ d = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [mem_rotationFaceDarts_iff] at hd
      simp [vertToFace, hd, hdeg]
    have h4 : (4 : ℚ) ≤ rotationFaceDegree G ρ f := by
      exact_mod_cast (by omega : 4 ≤ rotationFaceDegree G ρ f)
    rw [hzero]
    linarith

end DischargingSetup

/-! ### 2. Non-High Vertex Charge Nonnegativity -/

section NonHighVertices

variable {V : Type*} [Fintype V]

private lemma sum_tauVV_of_not_high {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}
    (hnh : ¬ 11 ≤ G.degree v) :
    ∑ u : V, (tauVV G u v - tauVV G v u) = ((highNeighbors G v).card : ℚ) * vvCost G v := by
  classical
  have hcongr : ∀ u : V, tauVV G u v - tauVV G v u =
      if u ∈ highNeighbors G v then vvCost G v else 0 := fun u ↦ by
    have h0 : tauVV G v u = 0 := by simp [tauVV, hnh]
    rw [h0, sub_zero]
    by_cases hu : u ∈ highNeighbors G v
    · obtain ⟨hadj, hdeg⟩ := mem_highNeighbors_iff.mp hu
      simp [tauVV, hdeg, hadj.symm, hu]
    · have hnot : ¬ (11 ≤ G.degree u ∧ G.Adj u v) := fun ⟨hdeg, hadj⟩ ↦
        hu (mem_highNeighbors_iff.mpr ⟨hadj.symm, hdeg⟩)
      simp [tauVV, hnot, hu]
  rw [Finset.sum_congr rfl fun u _ ↦ hcongr u, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]

variable [DecidableEq V]

private lemma card_dart_fst_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (Finset.univ.filter (fun d : G.Dart ↦ d.fst = v)).card = G.degree v := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun d _ ↦ d.snd) ?_ ?_ ?_
  · intro d hd
    have hf := (Finset.mem_filter.mp hd).2
    rw [mem_neighborFinset, ← hf]
    exact d.adj
  · intro d₁ hd₁ d₂ hd₂ heq
    have hf₁ := (Finset.mem_filter.mp hd₁).2
    have hf₂ := (Finset.mem_filter.mp hd₂).2
    exact Dart.ext _ _ (Prod.ext (hf₁.trans hf₂.symm) heq)
  · intro w hw
    have hadj : G.Adj v w := (mem_neighborFinset G v w).mp hw
    exact ⟨⟨(v, w), hadj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩

private lemma vertToFace_eq_zero_of_deg_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (ρ : Perm G.Dart) {d : G.Dart} (hd : G.degree d.fst = 3) :
    vertToFace G ρ d = 0 := by
  dsimp [vertToFace, faceGive, nonHighFaceGive]
  split_ifs <;> first | rfl | omega

private lemma vertToFace_bounds_of_deg_four {G : SimpleGraph V} [DecidableRel G.Adj]
    (ρ : Perm G.Dart) {d : G.Dart} (hd : G.degree d.fst = 4) :
    0 ≤ vertToFace G ρ d ∧ vertToFace G ρ d ≤ 1 / 2 := by
  dsimp [vertToFace, faceGive, nonHighFaceGive]
  split_ifs <;> first | (norm_num; done) | exact False.elim (by omega)

private lemma vertToFace_bounds_of_deg_five_to_ten {G : SimpleGraph V} [DecidableRel G.Adj]
    (ρ : Perm G.Dart) {d : G.Dart} (hd : 5 ≤ G.degree d.fst ∧ G.degree d.fst ≤ 10) :
    0 ≤ vertToFace G ρ d ∧ vertToFace G ρ d ≤ 1 / 3 := by
  dsimp [vertToFace, faceGive, nonHighFaceGive]
  split_ifs <;> first | (norm_num; done) | exact False.elim (by omega)

private lemma dischargedVertexCharge_nonneg_of_not_high {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hbad : ∀ v : V, G.degree v ≤ 5 → 3 ≤ (highNeighbors G v).card)
    {v : V} (hnh : ¬ 11 ≤ G.degree v) :
    0 ≤ dischargedVertexCharge G (tauVV G) (tauD G ρ) v := by
  rw [dischargedVertexCharge_def, initialVertexCharge_def, sum_tauVV_of_not_high hnh]
  have htau : ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), tauD G ρ d =
      - ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), vertToFace G ρ d := by
    simp only [tauD, Finset.sum_neg_distrib]
  rw [htau]
  have hminv := hmin v
  by_cases hv3 : G.degree v = 3
  · have hcard : (highNeighbors G v).card = 3 := by
      have h1 := hbad v (by omega)
      have h2 := Finset.card_le_card (highNeighbors_subset G v)
      rw [card_neighborFinset_eq_degree, hv3] at h2
      omega
    have hvv : vvCost G v = 1 / 3 := by simp [vvCost, hv3]
    have hzero : ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), vertToFace G ρ d = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hf := (Finset.mem_filter.mp hd).2
      exact vertToFace_eq_zero_of_deg_three ρ (by rw [hf, hv3])
    rw [hv3, hcard, hvv, hzero]
    norm_num
  · by_cases hv4 : G.degree v = 4
    · have hbad4 : 3 ≤ (highNeighbors G v).card := hbad v (by omega)
      have hsub4 : (highNeighbors G v).card ≤ 4 := by
        have h := Finset.card_le_card (highNeighbors_subset G v)
        rwa [card_neighborFinset_eq_degree, hv4] at h
      have hvv : vvCost G v = 1 / 3 := by simp [vvCost, hv4]
      by_cases hcard4 : (highNeighbors G v).card = 4
      · have hall : ∀ w : V, G.Adj v w → 11 ≤ G.degree w := fun w hw ↦ by
          have heq : highNeighbors G v = G.neighborFinset v :=
            Finset.eq_of_subset_of_card_le (highNeighbors_subset G v)
              (by rw [card_neighborFinset_eq_degree, hv4, hcard4])
          have hm : w ∈ highNeighbors G v := by rw [heq, mem_neighborFinset]; exact hw
          exact (mem_highNeighbors_iff.mp hm).2
        have hzero : ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v),
            vertToFace G ρ d = 0 := by
          refine Finset.sum_eq_zero fun d hd ↦ ?_
          have hf := (Finset.mem_filter.mp hd).2
          have hd4 : G.degree d.fst = 4 := hf ▸ hv4
          dsimp [vertToFace]
          split_ifs with hdeg3
          · obtain ⟨_, _, _, _, _, h12, _, _, _, _, hverts⟩ := threeFace_dart_spec hρ hdeg3
            have hadj1 : G.Adj v d.snd := hf ▸ d.adj
            have hadj2 : G.Adj v (ρ d).snd := by
              have hr := (ρ d).adj
              rwa [hρ.fst_apply d, hf] at hr
            have hhigh1 := hall d.snd hadj1
            have hhigh2 := hall (ρ d).snd hadj2
            have hsubf : ({d.snd, (ρ d).snd} : Finset V) ⊆
                (faceVerts G ρ (rotationFaceOf G ρ d)).filter
                  (fun w : V ↦ 11 ≤ G.degree w) := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rw [Finset.mem_filter, hverts]
              rcases hx with rfl | rfl
              · exact ⟨by simp, hhigh1⟩
              · exact ⟨by simp, hhigh2⟩
            have hcnt2 : 2 ≤ faceHighCount G ρ (rotationFaceOf G ρ d) := by
              have hcard2 := Finset.card_le_card hsubf
              rwa [Finset.card_pair h12] at hcard2
            dsimp [faceGive, nonHighFaceGive]
            split_ifs <;> first | rfl | omega
          · rfl
        rw [hv4, hcard4, hvv, hzero]
        norm_num
      · have hcard3 : (highNeighbors G v).card = 3 := by omega
        have hdiff_card : ((G.neighborFinset v) \ highNeighbors G v).card = 1 := by
          rw [Finset.card_sdiff_of_subset (highNeighbors_subset G v),
            card_neighborFinset_eq_degree, hv4, hcard3]
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdiff_card
        have hother : ∀ z : V, G.Adj v z → z ≠ w → 11 ≤ G.degree z := fun z hz hzw ↦ by
          by_contra hnz
          have hz_diff : z ∈ (G.neighborFinset v) \ highNeighbors G v := by
            rw [Finset.mem_sdiff, mem_neighborFinset, mem_highNeighbors_iff]
            exact ⟨hz, fun ⟨_, h⟩ ↦ hnz h⟩
          rw [hw_eq, Finset.mem_singleton] at hz_diff
          exact hzw hz_diff
        let S₁ : Finset G.Dart := Finset.univ.filter (fun d : G.Dart ↦ d.fst = v ∧ d.snd = w)
        let S₂ : Finset G.Dart :=
          Finset.univ.filter (fun d : G.Dart ↦ d.fst = v ∧ (ρ d).snd = w)
        have hS1 : S₁.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
          obtain ⟨ha1, ha2⟩ := (Finset.mem_filter.mp ha).2
          obtain ⟨hb1, hb2⟩ := (Finset.mem_filter.mp hb).2
          exact Dart.ext _ _ (Prod.ext (ha1.trans hb1.symm) (ha2.trans hb2.symm))
        have hS2 : S₂.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
          obtain ⟨ha1, ha2⟩ := (Finset.mem_filter.mp ha).2
          obtain ⟨hb1, hb2⟩ := (Finset.mem_filter.mp hb).2
          have hρeq : ρ a = ρ b := Dart.ext _ _ (Prod.ext
            ((hρ.fst_apply a).trans (ha1.trans (hb1.symm.trans (hρ.fst_apply b).symm)))
            (ha2.trans hb2.symm))
          exact ρ.injective hρeq
        have hle_ite : ∀ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v),
            vertToFace G ρ d ≤ if d ∈ S₁ ∪ S₂ then (1 / 2 : ℚ) else 0 := by
          intro d hd
          have hf := (Finset.mem_filter.mp hd).2
          have hd4 : G.degree d.fst = 4 := hf ▸ hv4
          by_cases hmem : d ∈ S₁ ∪ S₂
          · simp only [hmem, ↓reduceIte]
            exact (vertToFace_bounds_of_deg_four ρ hd4).2
          · simp only [hmem, ↓reduceIte]
            have hne1 : d.snd ≠ w := fun heq ↦ hmem (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, heq⟩))
            have hne2 : (ρ d).snd ≠ w := fun heq ↦ hmem (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, heq⟩))
            have hadj1 : G.Adj v d.snd := hf ▸ d.adj
            have hadj2 : G.Adj v (ρ d).snd := by
              have hr := (ρ d).adj
              rwa [hρ.fst_apply d, hf] at hr
            have hhigh1 := hother d.snd hadj1 hne1
            have hhigh2 := hother (ρ d).snd hadj2 hne2
            dsimp [vertToFace]
            split_ifs with hdeg3
            · obtain ⟨_, _, _, _, _, h12, _, _, _, _, hverts⟩ := threeFace_dart_spec hρ hdeg3
              have hsubf : ({d.snd, (ρ d).snd} : Finset V) ⊆
                  (faceVerts G ρ (rotationFaceOf G ρ d)).filter
                    (fun x : V ↦ 11 ≤ G.degree x) := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rw [Finset.mem_filter, hverts]
                rcases hx with rfl | rfl
                · exact ⟨by simp, hhigh1⟩
                · exact ⟨by simp, hhigh2⟩
              have hcnt2 : 2 ≤ faceHighCount G ρ (rotationFaceOf G ρ d) := by
                have hcard2 := Finset.card_le_card hsubf
                rwa [Finset.card_pair h12] at hcard2
              dsimp [faceGive, nonHighFaceGive]
              split_ifs <;> first | rfl | omega
            · rfl
        have hsum_le : ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v),
            vertToFace G ρ d ≤ 1 := by
          have h1 := Finset.sum_le_sum hle_ite
          have h2 : ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v),
              (if d ∈ S₁ ∪ S₂ then (1 / 2 : ℚ) else 0) ≤
              ∑ d ∈ S₁ ∪ S₂, (1 / 2 : ℚ) := by
            rw [Finset.sum_ite_mem]
            refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right ?_
            intro _ _ _; norm_num
          have h3 : (∑ _ ∈ S₁ ∪ S₂, (1 / 2 : ℚ)) = ((S₁ ∪ S₂).card : ℚ) * (1 / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          have h4 : ((S₁ ∪ S₂).card : ℚ) ≤ 2 := by
            exact_mod_cast (Finset.card_union_le S₁ S₂).trans (by omega)
          linarith
        rw [hv4, hcard3, hvv]
        norm_num
        linarith
    · by_cases hv5 : G.degree v = 5
      · have hbad5 : (3 : ℚ) ≤ (highNeighbors G v).card := by
          exact_mod_cast hbad v (by omega)
        have hvv : vvCost G v = 2 / 9 := by simp [vvCost, hv5]
        have hsum_le : ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v),
            vertToFace G ρ d ≤ 5 / 3 := by
          have hle : ∀ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v),
              vertToFace G ρ d ≤ (1 / 3 : ℚ) := fun d hd ↦ by
            have hf := (Finset.mem_filter.mp hd).2
            exact (vertToFace_bounds_of_deg_five_to_ten ρ (by rw [hf, hv5]; omega)).2
          have hs := Finset.sum_le_sum hle
          rw [Finset.sum_const, card_dart_fst_eq_degree, hv5, nsmul_eq_mul] at hs
          linarith
        rw [hv5, hvv]
        linarith
      · have hdeg6 : 6 ≤ G.degree v ∧ G.degree v ≤ 10 := by omega
        have hvv : vvCost G v = 0 := by
          dsimp [vvCost]
          split_ifs <;> first | rfl | omega
        have hsum_le : ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v),
            vertToFace G ρ d ≤ (G.degree v : ℚ) * (1 / 3) := by
          have hle : ∀ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v),
              vertToFace G ρ d ≤ (1 / 3 : ℚ) := fun d hd ↦ by
            have hf := (Finset.mem_filter.mp hd).2
            exact (vertToFace_bounds_of_deg_five_to_ten ρ (by rw [hf]; omega)).2
          have hs := Finset.sum_le_sum hle
          rw [Finset.sum_const, card_dart_fst_eq_degree, nsmul_eq_mul] at hs
          exact hs
        have hv6Q : (6 : ℚ) ≤ G.degree v := by exact_mod_cast hdeg6.1
        rw [hvv, mul_zero]
        linarith

end NonHighVertices

/-! ### 3. High-Degree Vertex Charge Nonnegativity and Planar Discharging -/

section HighVerticesAndMain

variable {V : Type*} [Fintype V] [DecidableEq V]

private abbrev isAH (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Prop :=
  (G.degree x ≤ 4 ∧ 11 ≤ G.degree y) ∨ (11 ≤ G.degree x ∧ G.degree y ≤ 4)

private lemma nonHighFaceGive_sub_half_vvCost {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} {f : RotationFace G ρ} (hcnt : faceHighCount G ρ f = 1)
    {z : V} (hz : 4 ≤ G.degree z ∧ G.degree z ≤ 10) :
    nonHighFaceGive G ρ f z - vvCost G z / 2 =
      (1 / 3 : ℚ) - (if G.degree z = 5 then 1 / 9 else 0) := by
  dsimp [nonHighFaceGive, vvCost]
  split_ifs <;> first | (norm_num; done) | exact False.elim (by omega)

private lemma corner_bound_of_high {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hbad : ∀ v : V, G.degree v ≤ 5 → 3 ≤ (highNeighbors G v).card)
    {u : V} (hu : 11 ≤ G.degree u) {d : G.Dart} (hd : d.fst = u) :
    vertToFace G ρ d + (vvCost G d.snd + vvCost G (ρ d).snd) / 2 ≤
      (1 / 3 : ℚ) + (if isAH G d.snd (ρ d).snd then 1 / 3 else 0) +
        (if G.degree d.snd = 5 then 1 / 9 else 0) +
        (if G.degree (ρ d).snd = 5 then 1 / 9 else 0) := by
  set x := d.snd
  set y := (ρ d).snd
  have hnonneg_ah : (0 : ℚ) ≤ if isAH G x y then 1 / 3 else 0 := by split_ifs <;> norm_num
  have hnonneg_x5 : (0 : ℚ) ≤ if G.degree x = 5 then 1 / 9 else 0 := by split_ifs <;> norm_num
  have hnonneg_y5 : (0 : ℚ) ≤ if G.degree y = 5 then 1 / 9 else 0 := by split_ifs <;> norm_num
  by_cases hdeg3 : rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 3
  · obtain ⟨_, _, _, h01, h02, h12, _, ha12, _, _, hverts⟩ := threeFace_dart_spec hρ hdeg3
    change d.fst ≠ x at h01
    change d.fst ≠ y at h02
    change x ≠ y at h12
    change G.Adj x y at ha12
    rw [hd] at h01 h02 hverts
    have hv_vert : vertToFace G ρ d =
        (1 - sumNonHigh G ρ (rotationFaceOf G ρ d)) /
          (faceHighCount G ρ (rotationFaceOf G ρ d) : ℚ) := by
      dsimp [vertToFace, faceGive]
      rw [hd]
      split_ifs; rfl
    have hsum_nh : sumNonHigh G ρ (rotationFaceOf G ρ d) =
        nonHighFaceGive G ρ (rotationFaceOf G ρ d) x +
          nonHighFaceGive G ρ (rotationFaceOf G ρ d) y := by
      have hu_nh : nonHighFaceGive G ρ (rotationFaceOf G ρ d) u = 0 := by
        dsimp [nonHighFaceGive]; split_ifs <;> first | rfl | omega
      have huxy : u ∉ ({x, y} : Finset V) := by
        simp [Finset.mem_insert, Finset.mem_singleton, h01, h02]
      have hxy : x ∉ ({y} : Finset V) := Finset.mem_singleton.not.mpr h12
      rw [sumNonHigh, hverts, Finset.sum_insert huxy, Finset.sum_insert hxy,
        Finset.sum_singleton, hu_nh, zero_add]
    have hcnt_eq : faceHighCount G ρ (rotationFaceOf G ρ d) =
        1 + (if 11 ≤ G.degree x then 1 else 0) + (if 11 ≤ G.degree y then 1 else 0) := by
      dsimp [faceHighCount]
      rw [hverts, Finset.filter_insert, ite_eq_left_iff.mpr fun h ↦ absurd hu h,
        Finset.filter_insert, Finset.filter_singleton]
      split_ifs with hx hy
      · have huxy : u ∉ ({x, y} : Finset V) := fun h ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl
          · exact h01 rfl
          · exact h02 rfl
        rw [Finset.card_insert_of_notMem huxy,
          Finset.card_insert_of_notMem (Finset.mem_singleton.not.mpr h12),
          Finset.card_singleton]
      · rw [Finset.card_insert_of_notMem (by
          change u ∉ ({x} : Finset V); exact Finset.mem_singleton.not.mpr h01),
          Finset.card_insert_of_notMem (Finset.notMem_empty _), Finset.card_empty]
      · rw [Finset.card_insert_of_notMem (by
          change u ∉ ({y} : Finset V); exact Finset.mem_singleton.not.mpr h02),
          Finset.card_singleton]
      · simp
    rw [hv_vert, hsum_nh]
    have hminx := hmin x
    have hminy := hmin y
    by_cases hx : 11 ≤ G.degree x <;> by_cases hy : 11 ≤ G.degree y
    · have hcnt3 : faceHighCount G ρ (rotationFaceOf G ρ d) = 3 := by
        rw [hcnt_eq, ite_eq_left_iff.mpr fun h ↦ absurd hx h,
          ite_eq_left_iff.mpr fun h ↦ absurd hy h]
      have hnx : nonHighFaceGive G ρ (rotationFaceOf G ρ d) x = 0 := by
        dsimp [nonHighFaceGive]; split_ifs <;> first | rfl | omega
      have hny : nonHighFaceGive G ρ (rotationFaceOf G ρ d) y = 0 := by
        dsimp [nonHighFaceGive]; split_ifs <;> first | rfl | omega
      have hvx : vvCost G x = 0 := by dsimp [vvCost]; split_ifs <;> first | rfl | omega
      have hvy : vvCost G y = 0 := by dsimp [vvCost]; split_ifs <;> first | rfl | omega
      rw [hcnt3, hnx, hny, hvx, hvy]
      norm_num
      linarith
    · have hcnt2 : faceHighCount G ρ (rotationFaceOf G ρ d) = 2 := by
        rw [hcnt_eq, ite_eq_left_iff.mpr fun h ↦ absurd hx h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hy]
      have hnx : nonHighFaceGive G ρ (rotationFaceOf G ρ d) x = 0 := by
        dsimp [nonHighFaceGive]; split_ifs <;> first | rfl | omega
      have hvx : vvCost G x = 0 := by dsimp [vvCost]; split_ifs <;> first | rfl | omega
      rw [hcnt2, hnx, hvx, zero_add]
      by_cases hy4 : G.degree y ≤ 4
      · have hah : isAH G x y := Or.inr ⟨hx, hy4⟩
        have hvy : vvCost G y = 1 / 3 := by dsimp [vvCost]; split_ifs; rfl
        have hny : nonHighFaceGive G ρ (rotationFaceOf G ρ d) y = 0 := by
          dsimp [nonHighFaceGive]; split_ifs <;> first | rfl | omega
        rw [hny, hvy, ite_eq_left_iff.mpr fun h ↦ absurd hah h]
        norm_num
        linarith
      · by_cases hy5 : G.degree y = 5
        · have hvy : vvCost G y = 2 / 9 := by dsimp [vvCost]; split_ifs; first | omega | rfl
          have hny : nonHighFaceGive G ρ (rotationFaceOf G ρ d) y = 1 / 3 := by
            dsimp [nonHighFaceGive]; split_ifs <;> first | rfl | omega
          rw [hny, hvy, ite_eq_left_iff.mpr fun h ↦ absurd hy5 h]
          norm_num
          linarith
        · have hvy : vvCost G y = 0 := by dsimp [vvCost]; split_ifs; first | omega | rfl
          have hny : nonHighFaceGive G ρ (rotationFaceOf G ρ d) y = 1 / 3 := by
            dsimp [nonHighFaceGive]; split_ifs <;> first | rfl | omega
          rw [hny, hvy, ite_eq_right_iff.mpr fun h ↦ absurd h hy5]
          norm_num
          linarith
    · have hcnt2 : faceHighCount G ρ (rotationFaceOf G ρ d) = 2 := by
        rw [hcnt_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hx,
          ite_eq_left_iff.mpr fun h ↦ absurd hy h]
      have hny : nonHighFaceGive G ρ (rotationFaceOf G ρ d) y = 0 := by
        dsimp [nonHighFaceGive]; split_ifs <;> first | rfl | omega
      have hvy : vvCost G y = 0 := by dsimp [vvCost]; split_ifs <;> first | rfl | omega
      rw [hcnt2, hny, hvy, add_zero]
      by_cases hx4 : G.degree x ≤ 4
      · have hah : isAH G x y := Or.inl ⟨hx4, hy⟩
        have hvx : vvCost G x = 1 / 3 := by dsimp [vvCost]; split_ifs; rfl
        have hnx : nonHighFaceGive G ρ (rotationFaceOf G ρ d) x = 0 := by
          dsimp [nonHighFaceGive]; split_ifs <;> first | rfl | omega
        rw [hnx, hvx, ite_eq_left_iff.mpr fun h ↦ absurd hah h]
        norm_num
        linarith
      · by_cases hx5 : G.degree x = 5
        · have hvx : vvCost G x = 2 / 9 := by dsimp [vvCost]; split_ifs; first | omega | rfl
          have hnx : nonHighFaceGive G ρ (rotationFaceOf G ρ d) x = 1 / 3 := by
            dsimp [nonHighFaceGive]; split_ifs <;> first | rfl | omega
          rw [hnx, hvx, ite_eq_left_iff.mpr fun h ↦ absurd hx5 h]
          norm_num
          linarith
        · have hvx : vvCost G x = 0 := by dsimp [vvCost]; split_ifs; first | omega | rfl
          have hnx : nonHighFaceGive G ρ (rotationFaceOf G ρ d) x = 1 / 3 := by
            dsimp [nonHighFaceGive]; split_ifs <;> first | rfl | omega
          rw [hnx, hvx, ite_eq_right_iff.mpr fun h ↦ absurd h hx5]
          norm_num
          linarith
    · have hcnt1 : faceHighCount G ρ (rotationFaceOf G ρ d) = 1 := by
        rw [hcnt_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hx,
          ite_eq_right_iff.mpr fun h ↦ absurd h hy]
      have hnx3 : G.degree x ≠ 3 := fun hx3 ↦
        hy (adj_high_of_degree_eq_three hbad hx3 ha12)
      have hny3 : G.degree y ≠ 3 := fun hy3 ↦
        hx (adj_high_of_degree_eq_three hbad hy3 ha12.symm)
      have hx410 : 4 ≤ G.degree x ∧ G.degree x ≤ 10 := by omega
      have hy410 : 4 ≤ G.degree y ∧ G.degree y ≤ 10 := by omega
      have hax := nonHighFaceGive_sub_half_vvCost hcnt1 hx410
      have hay := nonHighFaceGive_sub_half_vvCost hcnt1 hy410
      rw [hcnt1, Nat.cast_one, div_one]
      linarith
  · have hzero : vertToFace G ρ d = 0 := by simp [vertToFace, hdeg3]
    have h1 := vvCost_div_two_le G x
    have h2 := vvCost_div_two_le G y
    rw [hzero]
    linarith

private lemma card_filter_transition_even {d : ℕ} [NeZero d] (P : Fin d → Prop) [DecidablePred P] :
    ∃ k : ℕ, (Finset.univ.filter
      (fun i : Fin d ↦ (P i ∧ ¬ P (i + 1)) ∨ (¬ P i ∧ P (i + 1)))).card = 2 * k := by
  let a : Fin d → ℤ := fun i ↦ if P i then 1 else 0
  have hsum : ∑ i : Fin d, (a i - a (i + 1)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hshift : ∑ i : Fin d, a (i + 1) = ∑ i : Fin d, a i :=
      Fintype.sum_equiv (Equiv.addRight (1 : Fin d)) _ _ fun _ ↦ rfl
    rw [hshift, sub_self]
  let S₁ := Finset.univ.filter (fun i : Fin d ↦ P i ∧ ¬ P (i + 1))
  let S₂ := Finset.univ.filter (fun i : Fin d ↦ ¬ P i ∧ P (i + 1))
  have hdiff : ∀ i : Fin d, a i - a (i + 1) =
      (if i ∈ S₁ then (1 : ℤ) else 0) - (if i ∈ S₂ then (1 : ℤ) else 0) := fun i ↦ by
    dsimp [a, S₁, S₂]
    by_cases h1 : P i <;> by_cases h2 : P (i + 1) <;> simp [h1, h2]
  have hsum2 : ∑ i : Fin d, (a i - a (i + 1)) = (S₁.card : ℤ) - (S₂.card : ℤ) := by
    rw [Finset.sum_congr rfl fun i _ ↦ hdiff i, Finset.sum_sub_distrib,
      Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter, Finset.univ_inter,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
  have hcard_eq : S₁.card = S₂.card := by
    have hZ : (S₁.card : ℤ) = (S₂.card : ℤ) := by linarith [hsum, hsum2]
    exact_mod_cast hZ
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2
    exact h2.1 h1.1
  have hunion : Finset.univ.filter
      (fun i : Fin d ↦ (P i ∧ ¬ P (i + 1)) ∨ (¬ P i ∧ P (i + 1))) = S₁ ∪ S₂ := by
    ext i; simp [S₁, S₂]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_eq, ← two_mul]
  exact ⟨S₂.card, rfl⟩

private lemma card_filter_mem_and_succ_mem_lt {d : ℕ} [NeZero d] (B : Finset (Fin d))
    (hne : B.Nonempty) (hnot : ∃ j : Fin d, j ∉ B) :
    (Finset.univ.filter (fun i : Fin d ↦ i ∈ B ∧ i + 1 ∈ B)).card ≤ B.card - 1 := by
  have hbd : ∃ i₀ ∈ B, i₀ + 1 ∉ B := by
    by_contra! hall
    obtain ⟨i₁, hi₁⟩ := hne
    obtain ⟨j, hj⟩ := hnot
    let mkFin : ℕ → Fin d := fun k ↦ ⟨k % d, Nat.mod_lt k (NeZero.pos d)⟩
    have hmk0 : mkFin 0 = 0 := Fin.ext (Nat.zero_mod d)
    have hmk_succ : ∀ k : ℕ, mkFin (k + 1) = mkFin k + 1 := fun k ↦
      Fin.ext (by rw [Fin.val_add, Fin.val_one']; exact Nat.add_mod k 1 d)
    have hmk_val : ∀ x : Fin d, mkFin x.val = x := fun x ↦
      Fin.ext (Nat.mod_eq_of_lt x.isLt)
    have hwalk : ∀ k : ℕ, i₁ + mkFin k ∈ B := fun k ↦ by
      induction k with
      | zero => rw [hmk0, add_zero]; exact hi₁
      | succ k ih =>
        have hstep := hall _ ih
        rw [hmk_succ, ← add_assoc]
        exact hstep
    have hreach := hwalk (j - i₁).val
    rw [hmk_val, add_sub_cancel] at hreach
    exact hj hreach
  obtain ⟨i₀, hi₀, hi₀'⟩ := hbd
  have hsub : Finset.univ.filter (fun i : Fin d ↦ i ∈ B ∧ i + 1 ∈ B) ⊆ B.erase i₀ := by
    intro i hi
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
    refine Finset.mem_erase.mpr ⟨?_, h1⟩
    intro heq
    rw [heq] at h2
    exact hi₀' h2
  calc
    (Finset.univ.filter (fun i : Fin d ↦ i ∈ B ∧ i + 1 ∈ B)).card ≤ (B.erase i₀).card :=
      Finset.card_le_card hsub
    _ = B.card - 1 := Finset.card_erase_of_mem hi₀

private lemma dischargedVertexCharge_nonneg_of_high {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hbad : ∀ v : V, G.degree v ≤ 5 → 3 ≤ (highNeighbors G v).card)
    {u : V} (hu : 11 ≤ G.degree u) :
    0 ≤ dischargedVertexCharge G (tauVV G) (tauD G ρ) u := by
  rw [dischargedVertexCharge_def, initialVertexCharge_def]
  have htau : ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = u), tauD G ρ d =
      - ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = u), vertToFace G ρ d := by
    simp only [tauD, Finset.sum_neg_distrib]
  have hvv : ∑ w : V, (tauVV G w u - tauVV G u w) =
      - ∑ w ∈ G.neighborFinset u, vvCost G w := by
    have hcongr : ∀ w : V, tauVV G w u - tauVV G u w =
        - (if w ∈ G.neighborFinset u then vvCost G w else 0) := fun w ↦ by
      have h0 : tauVV G w u = 0 := by
        dsimp [tauVV, vvCost]; split_ifs <;> first | rfl | omega
      rw [h0, zero_sub]
      by_cases hw : w ∈ G.neighborFinset u
      · rw [mem_neighborFinset] at hw
        simp [tauVV, hw, hu]
      · rw [mem_neighborFinset] at hw
        simp [tauVV, hw]
    rw [Finset.sum_congr rfl fun w _ ↦ hcongr w, Finset.sum_neg_distrib,
      Finset.sum_ite_mem, Finset.univ_inter]
  rw [htau, hvv]
  let d := G.degree u
  have hd_pos : 0 < d := by omega
  have : NeZero d := ⟨hd_pos.ne'⟩
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp
    (by rw [G.card_neighborFinset_eq_degree (v := u)]; exact hd_pos)
  let d₀ : G.Dart := ⟨(u, w₀), (mem_neighborFinset G u w₀).mp hw₀⟩
  let e : Fin d ≃ {x : G.Dart // x.fst = u} := vertexCycleEquiv hρ d₀ rfl
  let dart : Fin d → G.Dart := fun i ↦ (e i).val
  let nbr : Fin d → V := fun i ↦ (dart i).snd
  have hdart_fst : ∀ i : Fin d, (dart i).fst = u := fun i ↦ (e i).property
  have hdart_succ : ∀ i : Fin d, dart (i + 1) = ρ (dart i) := fun i ↦
    vertexCycleEquiv_add_one hρ d₀ rfl i
  have hnbr_succ : ∀ i : Fin d, (ρ (dart i)).snd = nbr (i + 1) := fun i ↦ by
    dsimp [nbr]; rw [← hdart_succ i]
  have hsum_dart : ∑ x ∈ Finset.univ.filter (fun x : G.Dart ↦ x.fst = u), vertToFace G ρ x =
      ∑ i : Fin d, vertToFace G ρ (dart i) := by
    refine (Finset.sum_bij (fun (i : Fin d) _ ↦ dart i) ?_ ?_ ?_ ?_).symm
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdart_fst i⟩
    · intro i₁ _ i₂ _ heq
      exact e.injective (Subtype.ext heq)
    · intro x hx
      have hxf : x.fst = u := (Finset.mem_filter.mp hx).2
      exact ⟨e.symm ⟨x, hxf⟩, Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨x, hxf⟩)⟩
    · intro _ _; rfl
  let e_nbr : Fin d ≃ G.neighborFinset u := e.trans
    { toFun := fun x ↦ ⟨x.val.snd, (mem_neighborFinset G u x.val.snd).mpr (by
        have ha := x.val.adj; rw [x.property] at ha; exact ha)⟩
      invFun := fun y ↦ ⟨⟨(u, y.val), (mem_neighborFinset G u y.val).mp y.property⟩, rfl⟩
      left_inv := fun x ↦ Subtype.ext (Dart.ext _ _ (Prod.ext x.property.symm rfl))
      right_inv := fun _ ↦ rfl }
  have hsum_vv : ∑ w ∈ G.neighborFinset u, vvCost G w = ∑ i : Fin d, vvCost G (nbr i) := by
    rw [← Finset.sum_coe_sort (G.neighborFinset u)]
    exact (Fintype.sum_equiv e_nbr _ (fun y : G.neighborFinset u ↦ vvCost G y.val)
      (fun _ ↦ rfl)).symm
  have hsum_vv_avg : ∑ i : Fin d, vvCost G (nbr i) =
      ∑ i : Fin d, (vvCost G (nbr i) + vvCost G (nbr (i + 1))) / 2 := by
    have hshift : ∑ i : Fin d, vvCost G (nbr (i + 1)) = ∑ i : Fin d, vvCost G (nbr i) :=
      Fintype.sum_equiv (Equiv.addRight (1 : Fin d)) _ _ fun _ ↦ rfl
    have hadd : ∑ i : Fin d, (vvCost G (nbr i) + vvCost G (nbr (i + 1))) / 2 =
        (∑ i : Fin d, vvCost G (nbr i) + ∑ i : Fin d, vvCost G (nbr (i + 1))) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [hadd, hshift]
    ring
  have hcorner : ∀ i : Fin d,
      vertToFace G ρ (dart i) + (vvCost G (nbr i) + vvCost G (nbr (i + 1))) / 2 ≤
        (1 / 3 : ℚ) + (if isAH G (nbr i) (nbr (i + 1)) then 1 / 3 else 0) +
          (if G.degree (nbr i) = 5 then 1 / 9 else 0) +
          (if G.degree (nbr (i + 1)) = 5 then 1 / 9 else 0) := fun i ↦ by
    have h := corner_bound_of_high hρ hmin hbad hu (hdart_fst i)
    rwa [hnbr_succ i] at h
  let S_AH := Finset.univ.filter (fun i : Fin d ↦ isAH G (nbr i) (nbr (i + 1)))
  let S_5 := Finset.univ.filter (fun i : Fin d ↦ G.degree (nbr i) = 5)
  let S_R := Finset.univ.filter
    (fun i : Fin d ↦ 5 ≤ G.degree (nbr i) ∧ G.degree (nbr i) ≤ 10)
  have hsum_rhs : ∑ i : Fin d,
      ((1 / 3 : ℚ) + (if isAH G (nbr i) (nbr (i + 1)) then 1 / 3 else 0) +
        (if G.degree (nbr i) = 5 then 1 / 9 else 0) +
        (if G.degree (nbr (i + 1)) = 5 then 1 / 9 else 0)) =
      ((3 * (d : ℚ) + 3 * (S_AH.card : ℚ) + 2 * (S_5.card : ℚ)) / 9) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have h5_shift :
        (Finset.univ.filter (fun i : Fin d ↦ G.degree (nbr (i + 1)) = 5)).card = S_5.card := by
      refine Finset.card_bij (fun i _ ↦ i + 1) ?_ ?_ ?_
      · intro i hi; simpa [S_5] using (Finset.mem_filter.mp hi).2
      · intro _ _ _ _ heq; exact add_right_cancel heq
      · intro j hj
        refine ⟨j - 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_add_cancel j 1⟩
        have hj5 : G.degree (nbr j) = 5 := by simpa [S_5] using (Finset.mem_filter.mp hj).2
        rwa [sub_add_cancel]
    have hAH_eq : ∑ i : Fin d, (if isAH G (nbr i) (nbr (i + 1)) then (1 / 3 : ℚ) else 0) =
        (S_AH.card : ℚ) * (1 / 3) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h5_eq1 : ∑ i : Fin d, (if G.degree (nbr i) = 5 then (1 / 9 : ℚ) else 0) =
        (S_5.card : ℚ) * (1 / 9) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h5_eq2 : ∑ i : Fin d, (if G.degree (nbr (i + 1)) = 5 then (1 / 9 : ℚ) else 0) =
        (S_5.card : ℚ) * (1 / 9) := by
      rw [← Finset.sum_filter, Finset.sum_const, h5_shift, nsmul_eq_mul]
    rw [hAH_eq, h5_eq1, h5_eq2]
    ring
  have h5_le_R : S_5.card ≤ S_R.card := by
    refine Finset.card_le_card fun i hi ↦ ?_
    have h5 := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hR_le_d : S_R.card ≤ d := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S_R
  have hcomb : 3 * S_AH.card + 2 * S_5.card ≤ 6 * d - 36 := by
    by_cases hR0 : S_R.card = 0
    · have hS5_0 : S_5.card = 0 := by omega
      have h_or : ∀ i : Fin d, G.degree (nbr i) ≤ 4 ∨ 11 ≤ G.degree (nbr i) := fun i ↦ by
        have hm := hmin (nbr i)
        have hnot : i ∉ S_R := by
          rw [Finset.card_eq_zero.mp hR0]; exact Finset.notMem_empty i
        simp only [S_R, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        omega
      have h_eq : S_AH = Finset.univ.filter (fun i : Fin d ↦
          ((G.degree (nbr i) ≤ 4) ∧ ¬ (G.degree (nbr (i + 1)) ≤ 4)) ∨
          (¬ (G.degree (nbr i) ≤ 4) ∧ (G.degree (nbr (i + 1)) ≤ 4))) := by
        ext i
        simp only [S_AH, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp [isAH]
        rcases h_or i with h1 | h1 <;> rcases h_or (i + 1) with h2 | h2
        · constructor <;> intro h <;> omega
        · constructor <;> intro h <;> omega
        · constructor <;> intro h <;> omega
        · constructor <;> intro h <;> omega
      obtain ⟨k, hk⟩ := card_filter_transition_even (fun i : Fin d ↦ G.degree (nbr i) ≤ 4)
      have hle_d : S_AH.card ≤ d := by
        simpa [Fintype.card_fin] using Finset.card_le_univ S_AH
      rw [h_eq] at hle_d ⊢
      rw [hk] at hle_d ⊢
      omega
    · by_cases hRd : S_R.card = d
      · have hRu : S_R = Finset.univ :=
          Finset.eq_univ_of_card S_R (by simpa [Fintype.card_fin] using hRd)
        have hAH0 : S_AH.card = 0 := by
          dsimp [S_AH]
          refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ↦ ?_)
          have hi : i ∈ S_R := hRu ▸ Finset.mem_univ i
          have hmem := (Finset.mem_filter.mp hi).2
          dsimp [isAH]
          omega
        rw [hAH0]
        omega
      · let B := Finset.univ.filter
          (fun i : Fin d ↦ ¬ (5 ≤ G.degree (nbr i) ∧ G.degree (nbr i) ≤ 10))
        have hBR : B.card + S_R.card = d := by
          simpa [B, S_R, Fintype.card_fin] using
            Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
              (p := fun i : Fin d ↦ ¬ (5 ≤ G.degree (nbr i) ∧ G.degree (nbr i) ≤ 10))
        have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
        have hR_ne : S_R.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨j, hj⟩ := hR_ne
        have hjB : j ∉ B := by
          have hj' := (Finset.mem_filter.mp hj).2
          simp [B, hj']
        have hsub : S_AH ⊆ Finset.univ.filter (fun i : Fin d ↦ i ∈ B ∧ i + 1 ∈ B) := by
          intro i hi
          dsimp [S_AH] at hi
          have hiah := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hiah with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
          · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hiah with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
        have hAH_le : S_AH.card ≤ d - S_R.card - 1 := by
          have h1 := Finset.card_le_card hsub
          have h2 := card_filter_mem_and_succ_mem_lt B hB_ne ⟨j, hjB⟩
          omega
        omega
  have hcombQ : 3 * (d : ℚ) + 3 * (S_AH.card : ℚ) + 2 * (S_5.card : ℚ) ≤
      9 * (d : ℚ) - 36 := by
    have h1 : 3 * S_AH.card + 2 * S_5.card + 36 ≤ 6 * d := by omega
    have h1Q : ((3 * S_AH.card + 2 * S_5.card + 36 : ℕ) : ℚ) ≤ ((6 * d : ℕ) : ℚ) := by
      exact_mod_cast h1
    push_cast at h1Q
    linarith
  have hsum_le : ∑ i : Fin d, vertToFace G ρ (dart i) + ∑ i : Fin d, vvCost G (nbr i) ≤
      (d : ℚ) - 4 := by
    calc
      ∑ i : Fin d, vertToFace G ρ (dart i) + ∑ i : Fin d, vvCost G (nbr i)
          = ∑ i : Fin d, (vertToFace G ρ (dart i) +
              (vvCost G (nbr i) + vvCost G (nbr (i + 1))) / 2) := by
            rw [hsum_vv_avg, Finset.sum_add_distrib]
      _ ≤ ∑ i : Fin d, ((1 / 3 : ℚ) + (if isAH G (nbr i) (nbr (i + 1)) then 1 / 3 else 0) +
              (if G.degree (nbr i) = 5 then 1 / 9 else 0) +
              (if G.degree (nbr (i + 1)) = 5 then 1 / 9 else 0)) :=
            Finset.sum_le_sum fun i _ ↦ hcorner i
      _ = (3 * (d : ℚ) + 3 * (S_AH.card : ℚ) + 2 * (S_5.card : ℚ)) / 9 := hsum_rhs
      _ ≤ (9 * (d : ℚ) - 36) / 9 := by linarith
      _ = (d : ℚ) - 4 := by ring
  rw [hsum_dart, hsum_vv]
  change (d : ℚ) - 4 + - ∑ i : Fin d, vvCost G (nbr i) + - ∑ i : Fin d, vertToFace G ρ (dart i) ≥ 0
  linarith

end HighVerticesAndMain

/-! ### 4. Main Theorems and Connected-Component Reduction -/

section MainTheorems

/-- **Balanced planar discharging theorem on rotation systems**: every connected finite simple
graph `G` of minimum degree at least `3` admitting a genus-`0` rotation system has a vertex of
degree at most `5` with at most `2` neighbors of degree at least `11`. -/
theorem exists_degree_le_five_at_most_two_high_of_rotationGenus_eq_zero
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [Nonempty V] (hconn : G.Connected) (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hrot : ∃ ρ : Perm G.Dart, IsGraphRotation G ρ ∧ rotationGenus G ρ = 0) :
    ∃ v : V, G.degree v ≤ 5 ∧
      ((G.neighborFinset v).filter (fun w : V ↦ 11 ≤ G.degree w)).card ≤ 2 := by
  classical
  by_contra! hbad_raw
  have hbad : ∀ v : V, G.degree v ≤ 5 → 3 ≤ (highNeighbors G v).card := fun v hv ↦ by
    have h := hbad_raw v hv
    change 2 < (highNeighbors G v).card at h
    omega
  obtain ⟨ρ, hρ, hgen⟩ := hrot
  have hd : Nonempty G.Dart := by
    let v₀ : V := Classical.arbitrary V
    have hpos : 0 < (G.neighborFinset v₀).card := by
      rw [card_neighborFinset_eq_degree]; have := hmin v₀; omega
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨(v₀, w₀), (mem_neighborFinset G v₀ w₀).mp hw₀⟩⟩
  have hsum_eq := (sum_dischargedCharge_eq_sum_initialCharge G ρ (tauVV G) (tauD G ρ)).trans
    (sum_initialCharge_eq hconn hd hρ)
  rw [hgen, Nat.cast_zero] at hsum_eq
  have hf_nonneg : 0 ≤ ∑ f : RotationFace G ρ, dischargedFaceCharge G ρ (tauD G ρ) f :=
    Finset.sum_nonneg fun f _ ↦ dischargedFaceCharge_nonneg hρ hmin hbad f
  have hv_nonneg : 0 ≤ ∑ v : V, dischargedVertexCharge G (tauVV G) (tauD G ρ) v := by
    refine Finset.sum_nonneg fun v _ ↦ ?_
    by_cases hv : 11 ≤ G.degree v
    · exact dischargedVertexCharge_nonneg_of_high hρ hmin hbad hv
    · exact dischargedVertexCharge_nonneg_of_not_high hρ hmin hbad hv
  linarith

private lemma adj_mem_connectedComponent_supp {V : Type*} {G : SimpleGraph V}
    (C : G.ConnectedComponent) {x y : V} (hx : x ∈ C.supp) (hadj : G.Adj x y) :
    y ∈ C.supp := by
  rw [ConnectedComponent.mem_supp_iff] at hx ⊢
  rw [← hx]
  exact (ConnectedComponent.eq.mpr hadj.reachable).symm

private lemma degree_induce_connectedComponent {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (C : G.ConnectedComponent) [DecidablePred (· ∈ C.supp)]
    (x : C.supp) :
    (G.induce C.supp).degree x = G.degree x.val := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ ↦ y.val) ?_ ?_ ?_
  · intro y hy
    rw [mem_neighborFinset] at hy ⊢
    exact hy
  · intro y₁ _ y₂ _ heq
    exact Subtype.ext heq
  · intro w hw
    rw [mem_neighborFinset] at hw
    have hw_mem : w ∈ C.supp := adj_mem_connectedComponent_supp C x.property hw
    refine ⟨⟨w, hw_mem⟩, ?_, rfl⟩
    rw [mem_neighborFinset]
    exact hw

private lemma card_filter_induce_connectedComponent {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (C : G.ConnectedComponent) [DecidablePred (· ∈ C.supp)]
    (x : C.supp) :
    (((G.induce C.supp).neighborFinset x).filter
        (fun w : C.supp ↦ 11 ≤ (G.induce C.supp).degree w)).card =
      ((G.neighborFinset x.val).filter (fun w : V ↦ 11 ≤ G.degree w)).card := by
  refine Finset.card_bij (fun y _ ↦ y.val) ?_ ?_ ?_
  · intro y hy
    obtain ⟨hy_adj, hy_deg⟩ := Finset.mem_filter.mp hy
    rw [mem_neighborFinset] at hy_adj
    rw [degree_induce_connectedComponent C y] at hy_deg
    exact Finset.mem_filter.mpr ⟨(mem_neighborFinset G x.val y.val).mpr hy_adj, hy_deg⟩
  · intro y₁ _ y₂ _ heq
    exact Subtype.ext heq
  · intro w hw
    obtain ⟨hw_adj, hw_deg⟩ := Finset.mem_filter.mp hw
    rw [mem_neighborFinset] at hw_adj
    have hw_mem : w ∈ C.supp := adj_mem_connectedComponent_supp C x.property hw_adj
    refine ⟨⟨w, hw_mem⟩, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · rw [mem_neighborFinset]
      exact hw_adj
    · rwa [degree_induce_connectedComponent C ⟨w, hw_mem⟩]

/-- **Planar light-vertex theorem**: every finite nonempty topologically planar simple graph `G`
contains a vertex `v` of degree at most `5` with at most `2` neighbors of degree at least `11`. -/
theorem IsTopologicallyPlanar.exists_degree_le_five_at_most_two_high
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V]
    (hG : G.IsTopologicallyPlanar) :
    ∃ v : V, G.degree v ≤ 5 ∧
      ((G.neighborFinset v).filter (fun w : V ↦ 11 ≤ G.degree w)).card ≤ 2 := by
  classical
  let v₀ : V := Classical.arbitrary V
  let C : G.ConnectedComponent := G.connectedComponentMk v₀
  by_cases hlow : ∃ x : C.supp, G.degree x.val ≤ 2
  · obtain ⟨x, hx⟩ := hlow
    refine ⟨x.val, by omega, ?_⟩
    have hsub : (G.neighborFinset x.val).filter (fun w : V ↦ 11 ≤ G.degree w) ⊆
        G.neighborFinset x.val := Finset.filter_subset _ _
    have hle := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree] at hle
    omega
  · push Not at hlow
    have : Nonempty C.supp := ⟨⟨v₀, (ConnectedComponent.mem_supp_iff C v₀).mpr rfl⟩⟩
    have hconn : (G.induce C.supp).Connected :=
      (ConnectedComponent.maximal_connected_induce_supp C).prop
    have hmin : ∀ x : C.supp, 3 ≤ (G.induce C.supp).degree x := fun x ↦ by
      rw [degree_induce_connectedComponent C x]
      exact hlow x
    have hrot : ∃ ρ : Perm (G.induce C.supp).Dart,
        IsGraphRotation (G.induce C.supp) ρ ∧ rotationGenus (G.induce C.supp) ρ = 0 :=
      (hG.induce C.supp).exists_isGraphRotation_rotationGenus_eq_zero
    obtain ⟨x, hx_deg, hx_high⟩ :=
      exists_degree_le_five_at_most_two_high_of_rotationGenus_eq_zero hconn hmin hrot
    rw [degree_induce_connectedComponent C x] at hx_deg
    rw [card_filter_induce_connectedComponent C x] at hx_high
    exact ⟨x.val, hx_deg, hx_high⟩

end MainTheorems

/-! ### 5. Base and Sharpness Witnesses -/

section ConcreteWitnesses

/-- **Base witness (`cycleGraph 3`)**: the triangle `C₃` is topologically planar, every vertex has
degree `2 ≤ 5` with `0 ≤ 2` neighbors of degree at least `11`, inhabiting the low-degree branch
of `SimpleGraph.IsTopologicallyPlanar.exists_degree_le_five_at_most_two_high`. -/
theorem isTopologicallyPlanar_and_degree_cycleGraph_three :
    (cycleGraph 3).IsTopologicallyPlanar ∧
      ∀ v : Fin 3, (cycleGraph 3).degree v = 2 ∧
        (((cycleGraph 3).neighborFinset v).filter
          (fun w : Fin 3 ↦ 11 ≤ (cycleGraph 3).degree w)).card = 0 :=
  ⟨isTopologicallyPlanar_cycleGraph 3, by decide⟩

/-- **Base witness (`completeGraph (Fin 4)`)**: the planar complete graph `K₄` is connected of
minimum degree `3`, every vertex has degree `3 ≤ 5` with `0 ≤ 2` neighbors of degree at least
`11`, inhabiting the `3 ≤ degree` planar regime under standard Lean axioms. -/
theorem isTopologicallyPlanar_and_degree_completeGraph_fin4 :
    (completeGraph (Fin 4)).IsTopologicallyPlanar ∧ (completeGraph (Fin 4)).Connected ∧
      ∀ v : Fin 4, (completeGraph (Fin 4)).degree v = 3 ∧
        (((completeGraph (Fin 4)).neighborFinset v).filter
          (fun w : Fin 4 ↦ 11 ≤ (completeGraph (Fin 4)).degree w)).card = 0 := by
  refine ⟨isTopologicallyPlanar_completeGraph_fin4, ⟨fun u v ↦ ?_⟩, by decide⟩
  by_cases h : u = v
  · subst h; exact Walk.nil.reachable
  · exact Adj.reachable h

/-- **Planarity-necessity witness (`completeGraph (Fin 7)`)**: `K₇` is connected with minimum
degree `6 ≥ 3` and has no vertex of degree at most `5`, demonstrating that planarity (or genus
`0`) is indispensable. -/
theorem not_exists_degree_le_five_completeGraph_fin7 :
    (completeGraph (Fin 7)).Connected ∧ (∀ v : Fin 7, 3 ≤ (completeGraph (Fin 7)).degree v) ∧
      ¬ ∃ v : Fin 7, (completeGraph (Fin 7)).degree v ≤ 5 ∧
        (((completeGraph (Fin 7)).neighborFinset v).filter
          (fun w : Fin 7 ↦ 11 ≤ (completeGraph (Fin 7)).degree w)).card ≤ 2 := by
  refine ⟨⟨fun u v ↦ ?_⟩, by decide, by decide⟩
  by_cases h : u = v
  · subst h; exact Walk.nil.reachable
  · exact Adj.reachable h

private lemma isTopologicallyPlanar_completeBipartiteGraph_fin_two (n : ℕ) [NeZero n] :
    (completeBipartiteGraph (Fin 2) (Fin n)).IsTopologicallyPlanar := by
  classical
  let K := completeBipartiteGraph (Fin 2) (Fin n)
  let adj0 : ∀ j : Fin n, K.Adj (Sum.inl 0) (Sum.inr j) := fun _ ↦ Or.inl ⟨rfl, rfl⟩
  let adj1 : ∀ j : Fin n, K.Adj (Sum.inl 1) (Sum.inr j) := fun _ ↦ Or.inl ⟨rfl, rfl⟩
  let adjR : ∀ (j : Fin n) (a : Fin 2), K.Adj (Sum.inr j) (Sum.inl a) :=
    fun _ _ ↦ Or.inr ⟨rfl, rfl⟩
  let toFun : K.Dart → K.Dart := fun d ↦
    match d.fst, d.snd, d.adj with
    | Sum.inl a, Sum.inr j, _ =>
      if a = 0 then ⟨(Sum.inl 0, Sum.inr (j + 1)), adj0 (j + 1)⟩
      else ⟨(Sum.inl 1, Sum.inr (j - 1)), adj1 (j - 1)⟩
    | Sum.inr j, Sum.inl a, _ => ⟨(Sum.inr j, Sum.inl (a + 1)), adjR j (a + 1)⟩
    | Sum.inl _, Sum.inl _, h => False.elim (by simp [K] at h)
    | Sum.inr _, Sum.inr _, h => False.elim (by simp [K] at h)
  let invFun : K.Dart → K.Dart := fun d ↦
    match d.fst, d.snd, d.adj with
    | Sum.inl a, Sum.inr j, _ =>
      if a = 0 then ⟨(Sum.inl 0, Sum.inr (j - 1)), adj0 (j - 1)⟩
      else ⟨(Sum.inl 1, Sum.inr (j + 1)), adj1 (j + 1)⟩
    | Sum.inr j, Sum.inl a, _ => ⟨(Sum.inr j, Sum.inl (a - 1)), adjR j (a - 1)⟩
    | Sum.inl _, Sum.inl _, h => False.elim (by simp [K] at h)
    | Sum.inr _, Sum.inr _, h => False.elim (by simp [K] at h)
  let ρ : Perm K.Dart :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun d ↦ by
        rcases d with ⟨⟨u | u, v | v⟩, h⟩
        · exact (by simp [K] at h : False).elim
        · fin_cases u
          · exact Dart.ext _ _ (Prod.ext rfl (by simp [toFun, invFun]))
          · exact Dart.ext _ _ (Prod.ext rfl (by simp [toFun, invFun]))
        · exact Dart.ext _ _ (Prod.ext rfl (by simp [toFun, invFun]))
        · exact (by simp [K] at h : False).elim
      right_inv := fun d ↦ by
        rcases d with ⟨⟨u | u, v | v⟩, h⟩
        · exact (by simp [K] at h : False).elim
        · fin_cases u
          · exact Dart.ext _ _ (Prod.ext rfl (by simp [toFun, invFun]))
          · exact Dart.ext _ _ (Prod.ext rfl (by simp [toFun, invFun]))
        · exact Dart.ext _ _ (Prod.ext rfl (by simp [toFun, invFun]))
        · exact (by simp [K] at h : False).elim }
  have hρ_fst : ∀ d : K.Dart, (ρ d).fst = d.fst := fun d ↦ by
    rcases d with ⟨⟨u | u, v | v⟩, h⟩
    · exact (by simp [K] at h : False).elim
    · fin_cases u <;> rfl
    · rfl
    · exact (by simp [K] at h : False).elim
  have hrot : IsGraphRotation K ρ := fun d₁ d₂ ↦ by
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hfst ↦ ?_⟩
    · have hpow : ∀ z : ℤ, ((ρ ^ z) d₁).fst = d₁.fst := fun z ↦
        Int.induction_on z rfl
          (fun _ ih ↦ by rw [add_comm _ (1 : ℤ), zpow_add, zpow_one, Perm.mul_apply, hρ_fst, ih])
          (fun m ih ↦ by
            rw [sub_eq_add_neg, add_comm _ (-1 : ℤ), zpow_add, zpow_neg_one, Perm.mul_apply]
            have hinv : (ρ⁻¹ ((ρ ^ (-(m : ℤ))) d₁)).fst = ((ρ ^ (-(m : ℤ))) d₁).fst := by
              have h := hρ_fst (ρ⁻¹ ((ρ ^ (-(m : ℤ))) d₁))
              simpa using h.symm
            exact hinv.trans ih)
      exact (hpow k).symm.trans (congrArg (fun d : K.Dart ↦ d.fst) hk)
    · rcases d₁ with ⟨⟨u₁ | u₁, v₁ | v₁⟩, h₁⟩ <;> rcases d₂ with ⟨⟨u₂ | u₂, v₂ | v₂⟩, h₂⟩
      · exact (by simp [K] at h₁ : False).elim
      · exact (by simp [K] at h₁ : False).elim
      · exact (by simp [K] at h₁ : False).elim
      · exact (by simp [K] at h₁ : False).elim
      · exact (by simp [K] at h₂ : False).elim
      · dsimp only at hfst
        obtain rfl := Sum.inl.inj hfst
        let mkFinN : ℕ → Fin n := fun k ↦ ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩
        have hmkN0 : mkFinN 0 = 0 := Fin.ext (Nat.zero_mod n)
        have hmkN_succ : ∀ k : ℕ, mkFinN (k + 1) = mkFinN k + 1 := fun k ↦
          Fin.ext (by rw [Fin.val_add, Fin.val_one']; exact Nat.add_mod k 1 n)
        have hmkN_val : ∀ x : Fin n, mkFinN x.val = x := fun x ↦
          Fin.ext (Nat.mod_eq_of_lt x.isLt)
        have hu₁ : u₁ = 0 ∨ u₁ = 1 := by fin_cases u₁ <;> simp
        rcases hu₁ with rfl | rfl
        · refine ⟨((v₂ - v₁).val : ℤ), ?_⟩
          have hpow : ∀ (m : ℕ) (j : Fin n),
              (ρ ^ (m : ℤ)) ⟨(Sum.inl 0, Sum.inr j), adj0 j⟩ =
                ⟨(Sum.inl 0, Sum.inr (j + mkFinN m)), adj0 (j + mkFinN m)⟩ := fun m ↦ by
            induction m with
            | zero => intro j; simp [hmkN0]
            | succ m ih =>
              intro j
              rw [Nat.cast_succ, add_comm (m : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, ih j]
              exact Dart.ext _ _ (Prod.ext rfl (by
                simp [ρ, toFun, hmkN_succ, add_assoc]))
          rw [show (⟨(Sum.inl 0, Sum.inr v₁), h₁⟩ : K.Dart) =
              ⟨(Sum.inl 0, Sum.inr v₁), adj0 v₁⟩ from rfl, hpow (v₂ - v₁).val v₁]
          exact Dart.ext _ _ (Prod.ext rfl (by rw [hmkN_val, add_sub_cancel]))
        · refine ⟨-((v₂ - v₁).val : ℤ), ?_⟩
          have hpow : ∀ (m : ℕ) (j : Fin n),
              (ρ ^ (-(m : ℤ))) ⟨(Sum.inl 1, Sum.inr j), adj1 j⟩ =
                ⟨(Sum.inl 1, Sum.inr (j + mkFinN m)), adj1 (j + mkFinN m)⟩ := fun m ↦ by
            induction m with
            | zero => intro j; simp [hmkN0]
            | succ m ih =>
              intro j
              rw [Nat.cast_succ, neg_add, add_comm (-(m : ℤ)) (-1), zpow_add, zpow_neg_one,
                Perm.mul_apply, ih j]
              have h10 : (1 : Fin 2) ≠ 0 := by decide
              exact Dart.ext _ _ (Prod.ext rfl (by
                simp [ρ, invFun, Perm.inv_def, h10, hmkN_succ, add_assoc]))
          rw [show (⟨(Sum.inl 1, Sum.inr v₁), h₁⟩ : K.Dart) =
              ⟨(Sum.inl 1, Sum.inr v₁), adj1 v₁⟩ from rfl, hpow (v₂ - v₁).val v₁]
          exact Dart.ext _ _ (Prod.ext rfl (by rw [hmkN_val, add_sub_cancel]))
      · exact (Sum.inl_ne_inr hfst).elim
      · exact (by simp [K] at h₂ : False).elim
      · exact (by simp [K] at h₂ : False).elim
      · exact (Sum.inr_ne_inl hfst).elim
      · dsimp only at hfst
        obtain rfl := Sum.inr.inj hfst
        let mkFin2 : ℕ → Fin 2 := fun k ↦ ⟨k % 2, Nat.mod_lt k (by omega)⟩
        have hmk20 : mkFin2 0 = 0 := Fin.ext (Nat.zero_mod 2)
        have hmk2_succ : ∀ k : ℕ, mkFin2 (k + 1) = mkFin2 k + 1 := fun k ↦
          Fin.ext (by rw [Fin.val_add, Fin.val_one']; exact Nat.add_mod k 1 2)
        have hmk2_val : ∀ x : Fin 2, mkFin2 x.val = x := fun x ↦
          Fin.ext (Nat.mod_eq_of_lt x.isLt)
        refine ⟨((v₂ - v₁).val : ℤ), ?_⟩
        have hpow : ∀ (m : ℕ) (a : Fin 2),
            (ρ ^ (m : ℤ)) ⟨(Sum.inr u₁, Sum.inl a), adjR u₁ a⟩ =
              ⟨(Sum.inr u₁, Sum.inl (a + mkFin2 m)), adjR u₁ (a + mkFin2 m)⟩ := fun m ↦ by
          induction m with
          | zero => intro a; simp [hmk20]
          | succ m ih =>
            intro a
            rw [Nat.cast_succ, add_comm (m : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, ih a]
            exact Dart.ext _ _ (Prod.ext rfl (by
              simp [ρ, toFun, hmk2_succ, add_assoc]))
        rw [show (⟨(Sum.inr u₁, Sum.inl v₁), h₁⟩ : K.Dart) =
            ⟨(Sum.inr u₁, Sum.inl v₁), adjR u₁ v₁⟩ from rfl, hpow (v₂ - v₁).val v₁]
        exact Dart.ext _ _ (Prod.ext rfl (by rw [hmk2_val, add_sub_cancel]))
      · exact (by simp [K] at h₂ : False).elim
      · exact (by simp [K] at h₁ : False).elim
      · exact (by simp [K] at h₁ : False).elim
      · exact (by simp [K] at h₁ : False).elim
      · exact (by simp [K] at h₁ : False).elim
  let faceIdx : K.Dart → Fin n := fun d ↦
    match d.fst, d.snd, d.adj with
    | Sum.inl a, Sum.inr j, _ => if a = 0 then j else j - 1
    | Sum.inr j, Sum.inl a, _ => if a = 1 then j else j - 1
    | Sum.inl _, Sum.inl _, h => False.elim (by simp [K] at h)
    | Sum.inr _, Sum.inr _, h => False.elim (by simp [K] at h)
  have hface_inv : ∀ d : K.Dart, faceIdx (rotationFacePerm K ρ d) = faceIdx d := fun d ↦ by
    rw [rotationFacePerm_apply]
    have h01 : (0 - 1 : Fin 2) = 1 := rfl
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h0n1 : (0 : Fin 2) ≠ 1 := by decide
    rcases d with ⟨⟨u | u, v | v⟩, h⟩
    · exact (by simp [K] at h : False).elim
    · have hu : u = 0 ∨ u = 1 := by fin_cases u <;> simp
      rcases hu with rfl | rfl
      · simp [faceIdx, ρ, invFun, Perm.inv_def, h01]
      · simp [faceIdx, ρ, invFun, Perm.inv_def, h10, h0n1]
    · have hv : v = 0 ∨ v = 1 := by fin_cases v <;> simp
      rcases hv with rfl | rfl
      · simp [faceIdx, ρ, invFun, Perm.inv_def, h0n1]
      · simp [faceIdx, ρ, invFun, Perm.inv_def, h10]
    · exact (by simp [K] at h : False).elim
  have hface_surj : Function.Surjective faceIdx := fun j ↦
    ⟨⟨(Sum.inl 0, Sum.inr j), adj0 j⟩, rfl⟩
  let qmap : RotationFace K ρ → Fin n :=
    Quotient.lift faceIdx fun d₁ d₂ ⟨z, hz⟩ ↦ by
      have hpow : ∀ k : ℤ, faceIdx ((rotationFacePerm K ρ ^ k) d₁) = faceIdx d₁ := fun k ↦
        Int.induction_on k rfl
          (fun _ ih ↦ by
            rw [add_comm _ (1 : ℤ), zpow_add, zpow_one, Perm.mul_apply, hface_inv, ih])
          (fun m ih ↦ by
            rw [sub_eq_add_neg, add_comm _ (-1 : ℤ), zpow_add, zpow_neg_one, Perm.mul_apply]
            have hi := hface_inv
              ((rotationFacePerm K ρ)⁻¹ ((rotationFacePerm K ρ ^ (-(m : ℤ))) d₁))
            have hinv : (rotationFacePerm K ρ)
                ((rotationFacePerm K ρ)⁻¹ ((rotationFacePerm K ρ ^ (-(m : ℤ))) d₁)) =
                (rotationFacePerm K ρ ^ (-(m : ℤ))) d₁ := Equiv.apply_symm_apply _ _
            rw [hinv] at hi
            exact hi.symm.trans ih)
      exact (hpow z).symm.trans (congrArg faceIdx hz)
  have hq_surj : Function.Surjective qmap := fun j ↦
    let ⟨d, hd⟩ := hface_surj j
    ⟨rotationFaceOf K ρ d, hd⟩
  have hF_ge : n ≤ Fintype.card (RotationFace K ρ) := by
    have h := Fintype.card_le_of_surjective qmap hq_surj
    simpa [Fintype.card_fin] using h
  have hconn : K.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    rcases u with a | b <;> rcases v with c | d
    · exact (Adj.reachable (Or.inl ⟨rfl, rfl⟩ : K.Adj (Sum.inl a) (Sum.inr 0))).trans
        (Adj.reachable (adjR 0 c))
    · exact Adj.reachable (Or.inl ⟨rfl, rfl⟩)
    · exact Adj.reachable (adjR b c)
    · exact (Adj.reachable (adjR b 0)).trans (Adj.reachable (adj0 d))
  have hE : K.edgeFinset.card = 2 * n := by
    have hdegL : ∀ a : Fin 2, K.degree (Sum.inl a) = n := fun a ↦ by
      rw [← card_neighborFinset_eq_degree]
      have hset : K.neighborFinset (Sum.inl a) = Finset.univ.image Sum.inr := by
        ext x; rcases x with i | j <;> simp [K]
      rw [hset, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
        Fintype.card_fin]
    have hdegR : ∀ j : Fin n, K.degree (Sum.inr j) = 2 := fun j ↦ by
      rw [← card_neighborFinset_eq_degree]
      have hset : K.neighborFinset (Sum.inr j) = Finset.univ.image Sum.inl := by
        ext x; rcases x with i | k <;> simp [K]
      rw [hset, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
        Fintype.card_fin]
    have hsum := K.sum_degrees_eq_twice_card_edges
    rw [Fintype.sum_sum_type] at hsum
    simp only [hdegL, hdegR, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum
    omega
  have heuler := euler_formula_of_isGraphRotation hconn ⟨⟨(Sum.inl 0, Sum.inr 0), adj0 0⟩⟩ hrot
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hE] at heuler
  have hrg : K.rotationGenus ρ = 0 := by omega
  have hgg : K.graphGenus = 0 :=
    Nat.eq_zero_of_le_zero ((graphGenus_le_rotationGenus hrot).trans hrg.le)
  exact isTopologicallyPlanar_of_graphGenus_eq_zero hgg

/-- **Sharpness witness (`completeBipartiteGraph (Fin 2) (Fin 11)`)**: `K_{2,11}` is connected
and topologically planar, every vertex of degree at most `5` has degree `2` and exactly `2`
neighbors of degree `11`, proving that the bound `≤ 2` high-degree neighbors cannot be lowered to
`≤ 1`. -/
theorem sharp_two_high_completeBipartiteGraph_fin_two_eleven :
    (completeBipartiteGraph (Fin 2) (Fin 11)).IsTopologicallyPlanar ∧
      (completeBipartiteGraph (Fin 2) (Fin 11)).Connected ∧
      ∀ [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 11)).Adj],
        ¬ ∃ v : Fin 2 ⊕ Fin 11, (completeBipartiteGraph (Fin 2) (Fin 11)).degree v ≤ 5 ∧
          (((completeBipartiteGraph (Fin 2) (Fin 11)).neighborFinset v).filter
            (fun w : Fin 2 ⊕ Fin 11 ↦
              11 ≤ (completeBipartiteGraph (Fin 2) (Fin 11)).degree w)).card ≤ 1 := by
  let K := completeBipartiteGraph (Fin 2) (Fin 11)
  have hconn : K.Connected := ⟨fun u v ↦ by
    rcases u with a | b <;> rcases v with c | d
    · exact (Adj.reachable (Or.inl ⟨rfl, rfl⟩ : K.Adj (Sum.inl a) (Sum.inr 0))).trans
        (Adj.reachable (Or.inr ⟨rfl, rfl⟩ : K.Adj (Sum.inr 0) (Sum.inl c)))
    · exact Adj.reachable (Or.inl ⟨rfl, rfl⟩)
    · exact Adj.reachable (Or.inr ⟨rfl, rfl⟩)
    · exact (Adj.reachable (Or.inr ⟨rfl, rfl⟩ : K.Adj (Sum.inr b) (Sum.inl 0))).trans
        (Adj.reachable (Or.inl ⟨rfl, rfl⟩ : K.Adj (Sum.inl 0) (Sum.inr d)))⟩
  refine ⟨isTopologicallyPlanar_completeBipartiteGraph_fin_two 11, hconn, ?_⟩
  intro _
  have hdegL : ∀ a : Fin 2, K.degree (Sum.inl a) = 11 := fun a ↦ by
    rw [← card_neighborFinset_eq_degree]
    have hset : K.neighborFinset (Sum.inl a) = Finset.univ.image Sum.inr := by
      ext x; rcases x with i | j <;> simp [K]
    rw [hset, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
      Fintype.card_fin]
  have hdegR : ∀ j : Fin 11, K.degree (Sum.inr j) = 2 := fun j ↦ by
    rw [← card_neighborFinset_eq_degree]
    have hset : K.neighborFinset (Sum.inr j) = Finset.univ.image Sum.inl := by
      ext x; rcases x with i | k <;> simp [K]
    rw [hset, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
      Fintype.card_fin]
  rintro ⟨a | j, hdeg, hcard⟩
  · rw [hdegL a] at hdeg; omega
  · have hfilt : (K.neighborFinset (Sum.inr j)).filter (fun w ↦ 11 ≤ K.degree w) =
        Finset.univ.image Sum.inl := by
      ext x
      rcases x with i | k
      · simp [K, hdegL i]
      · simp [K]
    rw [hfilt, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
      Fintype.card_fin] at hcard
    omega

end ConcreteWitnesses

end SimpleGraph
