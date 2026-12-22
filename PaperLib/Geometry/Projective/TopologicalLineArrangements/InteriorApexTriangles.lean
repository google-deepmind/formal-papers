module

public import PaperLib.Geometry.Projective.TopologicalLineArrangements.ApexTriangles

import Mathlib.Topology.Connected.PathConnected

/-!
# Bottom-Boundary and Interior Jordan Apex Triangles

This module extends `ApexTriangles.lean` with the remaining two topological triangle builders
inside an antipodal crosscut realization:

1. `PaperLib.LineArrangement.exists_apexTriangle_boundary_bot`: mirrors
   `exists_apexTriangle_boundary_top` at the $s = 1$ (lower semicircle) boundary.
2. `PaperLib.LineArrangement.exists_apexTriangle_interior`: constructs an ordinary-apex triangle
   inside `jordanInside R.C.curve` bounded by three wires `i, j, k` meeting at an ordinary
   (size-`2`) vertex `t_ij` and two other vertices `t_ik, t_jk` with empty open sides.

## References

- J. Csima and E. T. Sawyer, *There exist $6n/13$ ordinary points*, Discrete Comput. Geom. **9**
  (1993), 187–202, DOI `10.1007/BF02189318`.
- L. M. Kelly and W. O. J. Moser, *On the number of ordinary lines determined by $n$ points*,
  Canad. J. Math. **10** (1958), 210–219, DOI `10.4153/CJM-1958-024-6`.
* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped unitInterval LinearAlgebra.Projectivization
open Set Topology LineArrangement TauCeti

namespace PaperLib.LineArrangement

section BottomAndInteriorTriangles

/-- Adding `π` negates `Circle.exp`. -/
lemma circle_exp_add_pi (θ : ℝ) : Circle.exp (θ + Real.pi) = -Circle.exp θ := by
  have hpi : Circle.exp Real.pi = (-1 : Circle) := Subtype.ext Complex.exp_pi_mul_I
  rw [Circle.exp_add, hpi, mul_neg_one]

private lemma circle_exp_eq_of_mem_Ioo_pi {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Ioo Real.pi (2 * Real.pi)) (h₂ : θ₂ ∈ Ioo Real.pi (2 * Real.pi))
    (h : Circle.exp θ₁ = Circle.exp θ₂) : θ₁ = θ₂ := by
  have h1' : θ₁ - Real.pi ∈ Ioo 0 Real.pi := ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
  have h2' : θ₂ - Real.pi ∈ Ioo 0 Real.pi := ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
  have heq : Circle.exp (θ₁ - Real.pi) = Circle.exp (θ₂ - Real.pi) := by
    have ha : Circle.exp ((θ₁ - Real.pi) + Real.pi) = Circle.exp ((θ₂ - Real.pi) + Real.pi) := by
      simpa using h
    rw [circle_exp_add_pi, circle_exp_add_pi] at ha
    exact neg_inj.mp ha
  linarith [circle_exp_eq_of_mem_Ioo h1' h2' heq]

/-- **Boundary Jordan triangle builder (end of sweep / lower semicircle)**:
Given a size-`2` crossing event `t` of two wires `i, j` with `angle (eSort i) < angle (eSort j)`,
no wire strictly between their angles, and no event strictly after `t` on `i` or `j`, the region
bounded by their terminal arc segments and the lower boundary arc on `L₀` projects to an
ordinary-apex triangle `F` on `L₀`. -/
theorem exists_apexTriangle_boundary_bot
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L₀ : Set (ℙ ℝ (Fin 3 → ℝ))} {hL₀ : L₀ ∈ 𝒜} {n : ℕ}
    (harr : IsLineArrangement 𝒜)
    (R : AntipodalCrosscutRealization L₀ hL₀ n) (S : R.C.SweepWitness)
    {t : Fin S.W.numEvents} {i j : Fin n}
    (hi : S.W.inEvent t i) (hj : S.W.inEvent t j)
    (hsize : S.W.rightIdx t = S.W.leftIdx t + 1)
    (hang_lt : R.C.angle (S.eSort i) < R.C.angle (S.eSort j))
    (hno_mid : ∀ k : Fin n, ¬ (R.C.angle (S.eSort i) < R.C.angle k ∧
      R.C.angle k < R.C.angle (S.eSort j)))
    (hlast_i : ∀ t' : Fin S.W.numEvents, t < t' → ¬ S.W.inEvent t' i)
    (hlast_j : ∀ t' : Fin S.W.numEvents, t < t' → ¬ S.W.inEvent t' j) :
    ∃ (T : Set ℂ), T ⊆ jordanInside R.C.curve ∧
      IsApexTriangle 𝒜 (R.Φ '' T) (R.Φ (S.evtVert t)) L₀ ∧
      R.Φ (R.C.param 1 : ℂ) ∉ frontier (R.Φ '' T) ∧
      frontier T ∩ R.C.curve ⊆
        (fun θ ↦ (R.C.param (Circle.exp θ) : ℂ)) '' Ioo Real.pi (2 * Real.pi) ∧
      (frontier T ∩ R.C.curve).Nonempty := by
  let ei := S.eSort i
  let ej := S.eSort j
  let α := R.C.angle ei
  let β := R.C.angle ej
  have hα := R.C.angle_mem ei
  have hβ := R.C.angle_mem ej
  obtain ⟨si, hsi_Ioo, hsi_eq⟩ := (S.inEvent_iff t i).mp hi
  obtain ⟨sj, hsj_Ioo, hsj_eq⟩ := (S.inEvent_iff t j).mp hj
  have hmiss_i : ∀ m : Fin n, m ≠ ei →
      Disjoint (R.C.arc ei '' Ioo si (1 : I)) (R.C.arc m '' Ioo (0 : I) 1) := by
    intro m hme
    refine disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨s, hs, rfl⟩ := hz₁
    have hs_Ioo : s ∈ Ioo (0 : I) 1 := ⟨hsi_Ioo.1.trans hs.1, hs.2⟩
    have haff : R.C.arc ei s ∈ R.C.affineVertices :=
      R.C.mem_affineVertices_iff.mpr ⟨ei, m, hme.symm, ⟨s, hs_Ioo, rfl⟩, hz₂⟩
    obtain ⟨t', ht'⟩ := S.evtVert_surj _ haff
    have ht'_i : S.W.inEvent t' i := (S.inEvent_iff t' i).mpr (ht'.symm ▸ ⟨s, hs_Ioo, rfl⟩)
    rcases lt_trichotomy t' t with hlt | rfl | hgt
    · exact lt_asymm hs.1 (S.param_lt_of_lt i hlt ht'_i hi ht'.symm hsi_eq)
    · exact hs.1.ne' (R.C.arc_injective ei (ht'.symm.trans hsi_eq.symm))
    · exact hlast_i t' hgt ht'_i
  have hmiss_j : ∀ m : Fin n, m ≠ ej →
      Disjoint (R.C.arc ej '' Ioo sj (1 : I)) (R.C.arc m '' Ioo (0 : I) 1) := by
    intro m hme
    refine disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨s, hs, rfl⟩ := hz₁
    have hs_Ioo : s ∈ Ioo (0 : I) 1 := ⟨hsj_Ioo.1.trans hs.1, hs.2⟩
    have haff : R.C.arc ej s ∈ R.C.affineVertices :=
      R.C.mem_affineVertices_iff.mpr ⟨ej, m, hme.symm, ⟨s, hs_Ioo, rfl⟩, hz₂⟩
    obtain ⟨t', ht'⟩ := S.evtVert_surj _ haff
    have ht'_j : S.W.inEvent t' j := (S.inEvent_iff t' j).mpr (ht'.symm ▸ ⟨s, hs_Ioo, rfl⟩)
    rcases lt_trichotomy t' t with hlt | rfl | hgt
    · exact lt_asymm hs.1 (S.param_lt_of_lt j hlt ht'_j hj ht'.symm hsj_eq)
    · exact hs.1.ne' (R.C.arc_injective ej (ht'.symm.trans hsj_eq.symm))
    · exact hlast_j t' hgt ht'_j
  have htgt_ei : R.C.arc ei 1 = (R.C.param (Circle.exp (α + Real.pi)) : ℂ) := by
    rw [(R.C.arc ei).target, circle_exp_add_pi]
  have htgt_ej : R.C.arc ej 1 = (R.C.param (Circle.exp (β + Real.pi)) : ℂ) := by
    rw [(R.C.arc ej).target, circle_exp_add_pi]
  let γ₁ : Path (R.C.arc ei 1) (S.evtVert t) :=
    ((subPath (R.C.arc ei) hsi_Ioo.2).symm).cast rfl hsi_eq.symm
  let γ₂ : Path (S.evtVert t) (R.C.arc ej 1) :=
    (subPath (R.C.arc ej) hsj_Ioo.2).cast hsj_eq.symm rfl
  let γ₃ : Path (R.C.arc ei 1) (R.C.arc ej 1) :=
    (boundaryArc R.C (α + Real.pi) (β + Real.pi)).cast htgt_ei htgt_ej
  have hγ₁_inj : Function.Injective γ₁ :=
    (subPath_injective (R.C.arc_injective ei) hsi_Ioo.2).comp
      (Function.Involutive.injective unitInterval.symm_symm)
  have hγ₂_inj : Function.Injective γ₂ := subPath_injective (R.C.arc_injective ej) hsj_Ioo.2
  have hγ₃_inj : Function.Injective γ₃ :=
    boundaryArc_injective R.C (by linarith) (by linarith [hα.1, hβ.2])
  have hr₁ : range γ₁ = R.C.arc ei '' Icc si 1 := by
    change range ((subPath (R.C.arc ei) hsi_Ioo.2).symm) = _
    rw [Path.symm_range, range_subPath]
  have hr₂ : range γ₂ = R.C.arc ej '' Icc sj 1 := range_subPath (R.C.arc ej) hsj_Ioo.2
  have hr₃ : range γ₃ = (fun θ ↦ (R.C.param (Circle.exp θ) : ℂ)) ''
      Icc (α + Real.pi) (β + Real.pi) :=
    range_boundaryArc R.C (by linarith)
  have hne_ij : ei ≠ ej := fun h ↦ hang_lt.ne (congrArg R.C.angle h)
  have h₁₂ : range γ₁ ∩ range γ₂ = {S.evtVert t} := by
    rw [hr₁, hr₂]; ext z; simp only [mem_inter_iff, mem_image, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨s₁, ⟨hs₁, hs₁1⟩, rfl⟩, ⟨s₂, ⟨hs₂, hs₂1⟩, hEq⟩⟩
      rcases eq_or_lt_of_le hs₁1 with rfl | hs11
      · exfalso
        have hcur : R.C.arc ej s₂ ∈ R.C.curve := by
          rw [hEq, (R.C.arc ei).target]; exact (R.C.param _).property
        rcases (R.C.arc_mem_curve_iff ej s₂).mp hcur with rfl | rfl
        · exact not_le_of_gt hsj_Ioo.1 hs₂
        · rw [(R.C.arc ei).target, (R.C.arc ej).target] at hEq
          have := circle_exp_eq_of_mem_Ioo hα hβ
            (neg_inj.mp (R.C.param.injective (Subtype.ext hEq)).symm)
          linarith
      · rcases eq_or_lt_of_le hs₁ with rfl | hs1_gt
        · exact hsi_eq
        · rcases eq_or_lt_of_le hs₂1 with rfl | hs21
          · exfalso
            have hcur : R.C.arc ei s₁ ∈ R.C.curve := by
              rw [← hEq, (R.C.arc ej).target]; exact (R.C.param _).property
            rcases (R.C.arc_mem_curve_iff ei s₁).mp hcur with rfl | rfl
            · exact not_le_of_gt hsi_Ioo.1 hs₁
            · exact hs11.ne rfl
          · exact False.elim (disjoint_left.mp (hmiss_i ej hne_ij.symm)
              ⟨s₁, ⟨hs1_gt, hs11⟩, rfl⟩ ⟨s₂, ⟨hsj_Ioo.1.trans_le hs₂, hs21⟩, hEq⟩)
    · rintro rfl
      exact ⟨⟨si, ⟨le_rfl, si.property.2⟩, hsi_eq⟩, ⟨sj, ⟨le_rfl, sj.property.2⟩, hsj_eq⟩⟩
  have h₁₃ : range γ₁ ∩ range γ₃ = {R.C.arc ei 1} := by
    rw [hr₁, hr₃]; ext z; simp only [mem_inter_iff, mem_image, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨s, ⟨hs, _⟩, rfl⟩, ⟨θ, _, hθ⟩⟩
      have hcur : R.C.arc ei s ∈ R.C.curve := hθ ▸ (R.C.param _).property
      rcases (R.C.arc_mem_curve_iff ei s).mp hcur with rfl | rfl
      · exact False.elim (not_le_of_gt hsi_Ioo.1 hs)
      · rfl
    · rintro rfl
      exact ⟨⟨1, ⟨si.property.2, le_rfl⟩, rfl⟩,
        ⟨α + Real.pi, ⟨le_rfl, by linarith⟩, htgt_ei.symm⟩⟩
  have h₂₃ : range γ₂ ∩ range γ₃ = {R.C.arc ej 1} := by
    rw [hr₂, hr₃]; ext z; simp only [mem_inter_iff, mem_image, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨s, ⟨hs, _⟩, rfl⟩, ⟨θ, _, hθ⟩⟩
      have hcur : R.C.arc ej s ∈ R.C.curve := hθ ▸ (R.C.param _).property
      rcases (R.C.arc_mem_curve_iff ej s).mp hcur with rfl | rfl
      · exact False.elim (not_le_of_gt hsj_Ioo.1 hs)
      · rfl
    · rintro rfl
      exact ⟨⟨1, ⟨sj.property.2, le_rfl⟩, rfl⟩,
        ⟨β + Real.pi, ⟨by linarith, le_rfl⟩, htgt_ej.symm⟩⟩
  let J : Set ℂ := range γ₁ ∪ range γ₂ ∪ range γ₃
  have hJ : IsJordanCurve J := isJordanCurve_triangle γ₁ γ₂ γ₃ hγ₁_inj hγ₂_inj hγ₃_inj h₁₂ h₁₃ h₂₃
  have hJ_sub : J ⊆ filledHull R.C.curve := by
    rintro z ((hz | hz) | hz)
    · rw [hr₁] at hz; obtain ⟨s, ⟨hs, hs1⟩, rfl⟩ := hz
      rcases eq_or_lt_of_le hs1 with rfl | hs1'
      · rw [(R.C.arc ei).target]; exact subset_filledHull (R.C.param _).property
      · exact jordanInside_subset_filledHull _
          (R.C.arc_interior ei s ⟨hsi_Ioo.1.trans_le hs, hs1'⟩)
    · rw [hr₂] at hz; obtain ⟨s, ⟨hs, hs1⟩, rfl⟩ := hz
      rcases eq_or_lt_of_le hs1 with rfl | hs1'
      · rw [(R.C.arc ej).target]; exact subset_filledHull (R.C.param _).property
      · exact jordanInside_subset_filledHull _
          (R.C.arc_interior ej s ⟨hsj_Ioo.1.trans_le hs, hs1'⟩)
    · rw [hr₃] at hz; obtain ⟨θ, -, rfl⟩ := hz
      exact subset_filledHull (R.C.param _).property
  have hT_sub : jordanInside J ⊆ jordanInside R.C.curve :=
    jordanInside_subset_of_subset_filledHull R.C.isJordanCurve_curve hJ hJ_sub
  have hJ_curve : J ∩ R.C.curve = range γ₃ := by
    ext z; constructor
    · rintro ⟨((hz | hz) | hz), hcur⟩
      · rw [hr₁] at hz; obtain ⟨s, ⟨hs, _⟩, rfl⟩ := hz
        rcases (R.C.arc_mem_curve_iff ei s).mp hcur with rfl | rfl
        · exact False.elim (not_le_of_gt hsi_Ioo.1 hs)
        · rw [hr₃]; exact ⟨α + Real.pi, ⟨le_rfl, by linarith⟩, htgt_ei.symm⟩
      · rw [hr₂] at hz; obtain ⟨s, ⟨hs, _⟩, rfl⟩ := hz
        rcases (R.C.arc_mem_curve_iff ej s).mp hcur with rfl | rfl
        · exact False.elim (not_le_of_gt hsj_Ioo.1 hs)
        · rw [hr₃]; exact ⟨β + Real.pi, ⟨by linarith, le_rfl⟩, htgt_ej.symm⟩
      · exact hz
    · intro hz
      refine ⟨Or.inr hz, ?_⟩
      rw [hr₃] at hz; obtain ⟨θ, -, rfl⟩ := hz; exact (R.C.param _).property
  have h_end0_not_fh : ∀ m : Fin n, R.C.arc m 0 ∉ filledHull J := fun m hm ↦ by
    have hcur : R.C.arc m 0 ∈ R.C.curve := by rw [(R.C.arc m).source]; exact (R.C.param _).property
    have hnotT : R.C.arc m 0 ∉ jordanInside J := fun hT ↦
      disjoint_left.mp (disjoint_jordanInside_self R.C.curve) (hT_sub hT) hcur
    have hJmem : R.C.arc m 0 ∈ J ∩ R.C.curve := by
      rw [← jordanInside_union_self J] at hm
      exact ⟨hm.resolve_left hnotT, hcur⟩
    rw [hJ_curve, hr₃] at hJmem
    obtain ⟨θ, ⟨hθα, hθβ⟩, hθeq⟩ := hJmem
    rw [(R.C.arc m).source] at hθeq
    have h1 := R.C.param.injective (Subtype.ext hθeq)
    have hθ' : θ - Real.pi ∈ Ioo 0 Real.pi := ⟨by linarith [hα.1], by linarith [hβ.2]⟩
    have h2 : Circle.exp (R.C.angle m) = -Circle.exp (θ - Real.pi) := by
      rw [← circle_exp_add_pi, sub_add_cancel]; exact h1.symm
    exact circle_exp_ne_neg_of_mem_Ioo (R.C.angle_mem m) hθ' h2
  have hmiss : ∀ m : Fin n, Disjoint (jordanInside J) (R.C.arc m '' Ioo (0 : I) 1) := by
    intro m
    by_cases hmei : m = ei
    · subst hmei
      refine disjoint_left.mpr fun z hzT ⟨s, hs, hsz⟩ ↦ ?_
      subst hsz
      by_cases hge : si ≤ s
      · exact (mem_jordanInside_iff.mp hzT).2 (Or.inl (Or.inl
          (hr₁ ▸ ⟨s, ⟨hge, s.property.2⟩, rfl⟩)))
      · have hlt : s < si := lt_of_not_ge hge
        have hS_conn : IsPreconnected (R.C.arc ei '' Ico (0 : I) si) :=
          isPreconnected_Ico.image _ (R.C.arc ei).continuous.continuousOn
        have hS_disj : Disjoint (R.C.arc ei '' Ico (0 : I) si) J := by
          refine disjoint_left.mpr fun w hw hwJ ↦ ?_
          obtain ⟨u, ⟨hu_ge0, hu_lt⟩, rfl⟩ := hw
          rcases hwJ with (h1 | h2) | h3
          · rw [hr₁] at h1; obtain ⟨u', ⟨hu', _⟩, huEq⟩ := h1
            have := R.C.arc_injective ei huEq; subst this; exact not_le_of_gt hu_lt hu'
          · rw [hr₂] at h2; obtain ⟨u', ⟨hu', hu'1⟩, huEq⟩ := h2
            rcases eq_or_lt_of_le hu_ge0 with rfl | hu0
            · exact h_end0_not_fh ei (subset_filledHull (Or.inl (Or.inr
                (hr₂ ▸ ⟨u', ⟨hu', hu'1⟩, huEq⟩))))
            · rcases eq_or_lt_of_le hu'1 with rfl | hu'1'
              · have hcur : R.C.arc ei u ∈ R.C.curve := by
                  rw [← huEq, (R.C.arc ej).target]; exact (R.C.param _).property
                exact disjoint_left.mp (disjoint_jordanInside_self R.C.curve)
                  (R.C.arc_interior ei u ⟨hu0, hu_lt.trans hsi_Ioo.2⟩) hcur
              · have heq_v : R.C.arc ei u = S.evtVert t := by
                  have huniq := R.C.existsUnique_of_angle_ne hang_lt.ne
                  have h1 := huniq.choose_spec.2 (R.C.arc ei u)
                    ⟨⟨u, ⟨hu0, hu_lt.trans hsi_Ioo.2⟩, rfl⟩,
                     ⟨u', ⟨hsj_Ioo.1.trans_le hu', hu'1'⟩, huEq⟩⟩
                  have h2 := huniq.choose_spec.2 (S.evtVert t)
                    ⟨⟨si, hsi_Ioo, hsi_eq⟩, ⟨sj, hsj_Ioo, hsj_eq⟩⟩
                  exact h1.trans h2.symm
                exact hu_lt.ne (R.C.arc_injective ei (heq_v.trans hsi_eq.symm))
          · have hcur : R.C.arc ei u ∈ R.C.curve := by
              rw [hr₃] at h3; obtain ⟨θ, -, hθ⟩ := h3; exact hθ ▸ (R.C.param _).property
            rcases (R.C.arc_mem_curve_iff ei u).mp hcur with rfl | rfl
            · exact h_end0_not_fh ei (subset_filledHull (Or.inr h3))
            · exact not_lt_of_ge hsi_Ioo.2.le hu_lt
        exact disjoint_left.mp
          (disjoint_jordanInside_of_connected_outside hJ hS_conn hS_disj
            ⟨0, ⟨le_rfl, hsi_Ioo.1⟩, rfl⟩ (h_end0_not_fh ei))
          ⟨s, ⟨s.property.1, hlt⟩, rfl⟩ hzT
    · by_cases hmej : m = ej
      · subst hmej
        refine disjoint_left.mpr fun z hzT ⟨s, hs, hsz⟩ ↦ ?_
        subst hsz
        by_cases hge : sj ≤ s
        · exact (mem_jordanInside_iff.mp hzT).2 (Or.inl (Or.inr
            (hr₂ ▸ ⟨s, ⟨hge, s.property.2⟩, rfl⟩)))
        · have hlt : s < sj := lt_of_not_ge hge
          have hS_conn : IsPreconnected (R.C.arc ej '' Ico (0 : I) sj) :=
            isPreconnected_Ico.image _ (R.C.arc ej).continuous.continuousOn
          have hS_disj : Disjoint (R.C.arc ej '' Ico (0 : I) sj) J := by
            refine disjoint_left.mpr fun w hw hwJ ↦ ?_
            obtain ⟨u, ⟨hu_ge0, hu_lt⟩, rfl⟩ := hw
            rcases hwJ with (h1 | h2) | h3
            · rw [hr₁] at h1; obtain ⟨u', ⟨hu', hu'1⟩, huEq⟩ := h1
              rcases eq_or_lt_of_le hu_ge0 with rfl | hu0
              · exact h_end0_not_fh ej (subset_filledHull (Or.inl (Or.inl
                  (hr₁ ▸ ⟨u', ⟨hu', hu'1⟩, huEq⟩))))
              · rcases eq_or_lt_of_le hu'1 with rfl | hu'1'
                · have hcur : R.C.arc ej u ∈ R.C.curve := by
                    rw [← huEq, (R.C.arc ei).target]; exact (R.C.param _).property
                  exact disjoint_left.mp (disjoint_jordanInside_self R.C.curve)
                    (R.C.arc_interior ej u ⟨hu0, hu_lt.trans hsj_Ioo.2⟩) hcur
                · have heq_v : R.C.arc ej u = S.evtVert t := by
                    have huniq := R.C.existsUnique_of_angle_ne hang_lt.ne
                    have h1 := huniq.choose_spec.2 (R.C.arc ej u)
                      ⟨⟨u', ⟨hsi_Ioo.1.trans_le hu', hu'1'⟩, huEq⟩,
                       ⟨u, ⟨hu0, hu_lt.trans hsj_Ioo.2⟩, rfl⟩⟩
                    have h2 := huniq.choose_spec.2 (S.evtVert t)
                      ⟨⟨si, hsi_Ioo, hsi_eq⟩, ⟨sj, hsj_Ioo, hsj_eq⟩⟩
                    exact h1.trans h2.symm
                  exact hu_lt.ne (R.C.arc_injective ej (heq_v.trans hsj_eq.symm))
            · rw [hr₂] at h2; obtain ⟨u', ⟨hu', _⟩, huEq⟩ := h2
              have := R.C.arc_injective ej huEq; subst this; exact not_le_of_gt hu_lt hu'
            · have hcur : R.C.arc ej u ∈ R.C.curve := by
                rw [hr₃] at h3; obtain ⟨θ, -, hθ⟩ := h3; exact hθ ▸ (R.C.param _).property
              rcases (R.C.arc_mem_curve_iff ej u).mp hcur with rfl | rfl
              · exact h_end0_not_fh ej (subset_filledHull (Or.inr h3))
              · exact not_lt_of_ge hsj_Ioo.2.le hu_lt
          exact disjoint_left.mp
            (disjoint_jordanInside_of_connected_outside hJ hS_conn hS_disj
              ⟨0, ⟨le_rfl, hsj_Ioo.1⟩, rfl⟩ (h_end0_not_fh ej))
            ⟨s, ⟨s.property.1, hlt⟩, rfl⟩ hzT
      · have hm_not_v : S.evtVert t ∉ R.C.arc m '' Ioo (0 : I) 1 := by
          intro hmv
          have hmt : S.W.inEvent t (S.eSort.symm m) :=
            (S.inEvent_iff t _).mpr (by rwa [S.eSort.apply_symm_apply])
          have hp_i : S.W.leftIdx t ≤ (S.W.permAt t.val i).val ∧
              (S.W.permAt t.val i).val ≤ S.W.rightIdx t := hi
          have hp_j : S.W.leftIdx t ≤ (S.W.permAt t.val j).val ∧
              (S.W.permAt t.val j).val ≤ S.W.rightIdx t := hj
          have hp_m : S.W.leftIdx t ≤ (S.W.permAt t.val (S.eSort.symm m)).val ∧
              (S.W.permAt t.val (S.eSort.symm m)).val ≤ S.W.rightIdx t := hmt
          have hne_i : S.eSort.symm m ≠ i := fun h ↦ hmei (by
            have := congrArg S.eSort h; simpa using this)
          have hne_j : S.eSort.symm m ≠ j := fun h ↦ hmej (by
            have := congrArg S.eSort h; simpa using this)
          have hpi_ne_pj : (S.W.permAt t.val i).val ≠ (S.W.permAt t.val j).val := fun h ↦
            hne_ij (congrArg S.eSort ((S.W.permAt t.val).injective (Fin.ext h)))
          have hpm_ne_pi : (S.W.permAt t.val (S.eSort.symm m)).val ≠ (S.W.permAt t.val i).val :=
            fun h ↦ hne_i ((S.W.permAt t.val).injective (Fin.ext h))
          have hpm_ne_pj : (S.W.permAt t.val (S.eSort.symm m)).val ≠ (S.W.permAt t.val j).val :=
            fun h ↦ hne_j ((S.W.permAt t.val).injective (Fin.ext h))
          omega
        have hS_conn : IsPreconnected (R.C.arc m '' Ico (0 : I) 1) :=
          isPreconnected_Ico.image _ (R.C.arc m).continuous.continuousOn
        have hS_disj : Disjoint (R.C.arc m '' Ico (0 : I) 1) J := by
          refine disjoint_left.mpr fun w hw hwJ ↦ ?_
          obtain ⟨u, ⟨hu_ge0, hu1⟩, rfl⟩ := hw
          rcases eq_or_lt_of_le hu_ge0 with rfl | hu0
          · exact h_end0_not_fh m (subset_filledHull hwJ)
          · rcases hwJ with (h1 | h2) | h3
            · rw [hr₁] at h1; obtain ⟨u', ⟨hu', hu'1⟩, huEq⟩ := h1
              rcases eq_or_lt_of_le hu'1 with rfl | hu'1'
              · have hcur : R.C.arc m u ∈ R.C.curve := by
                  rw [← huEq, (R.C.arc ei).target]; exact (R.C.param _).property
                exact disjoint_left.mp (disjoint_jordanInside_self R.C.curve)
                  (R.C.arc_interior m u ⟨hu0, hu1⟩) hcur
              · rcases eq_or_lt_of_le hu' with rfl | hu'_gt
                · exact hm_not_v ⟨u, ⟨hu0, hu1⟩, huEq.symm.trans hsi_eq⟩
                · exact disjoint_left.mp (hmiss_i m hmei)
                    ⟨u', ⟨hu'_gt, hu'1'⟩, huEq⟩ ⟨u, ⟨hu0, hu1⟩, rfl⟩
            · rw [hr₂] at h2; obtain ⟨u', ⟨hu', hu'1⟩, huEq⟩ := h2
              rcases eq_or_lt_of_le hu'1 with rfl | hu'1'
              · have hcur : R.C.arc m u ∈ R.C.curve := by
                  rw [← huEq, (R.C.arc ej).target]; exact (R.C.param _).property
                exact disjoint_left.mp (disjoint_jordanInside_self R.C.curve)
                  (R.C.arc_interior m u ⟨hu0, hu1⟩) hcur
              · rcases eq_or_lt_of_le hu' with rfl | hu'_gt
                · exact hm_not_v ⟨u, ⟨hu0, hu1⟩, huEq.symm.trans hsj_eq⟩
                · exact disjoint_left.mp (hmiss_j m hmej)
                    ⟨u', ⟨hu'_gt, hu'1'⟩, huEq⟩ ⟨u, ⟨hu0, hu1⟩, rfl⟩
            · have hcur : R.C.arc m u ∈ R.C.curve := by
                rw [hr₃] at h3; obtain ⟨θ, -, hθ⟩ := h3; exact hθ ▸ (R.C.param _).property
              exact disjoint_left.mp (disjoint_jordanInside_self R.C.curve)
                (R.C.arc_interior m u ⟨hu0, hu1⟩) hcur
        exact (disjoint_jordanInside_of_connected_outside hJ hS_conn hS_disj
          ⟨0, ⟨le_rfl, zero_lt_one⟩, rfl⟩ (h_end0_not_fh m)).symm.mono_right
          (image_mono Ioo_subset_Ico_self)
  have hmult2 : multiplicity 𝒜 (R.Φ (S.evtVert t)) = 2 := by
    rw [multiplicity_affine_eq_event_size R S t, hsize]; omega
  have hv_mem : R.Φ (S.evtVert t) ∈ vertices 𝒜 := mem_vertices_evtVert R S t
  have hv_notL₀ : R.Φ (S.evtVert t) ∉ L₀ :=
    R.Φ_bij_inside.mapsTo (R.C.affineVertices_subset_jordanInside (S.evtVert_mem t))
  have hv_in_J : R.Φ (S.evtVert t) ∈ R.Φ '' J :=
    ⟨S.evtVert t, Or.inl (Or.inl (hr₁ ▸ ⟨si, ⟨le_rfl, si.property.2⟩, hsi_eq⟩)), rfl⟩
  have hv_ei : R.Φ (S.evtVert t) ∈ (R.eL ei.castSucc).val :=
    ((R.Φ_arc_char ei (S.evtVert t)).mp ((S.inEvent_iff t i).mp hi)).2
  have hv_ej : R.Φ (S.evtVert t) ∈ (R.eL ej.castSucc).val :=
    ((R.Φ_arc_char ej (S.evtVert t)).mp ((S.inEvent_iff t j).mp hj)).2
  have hfr_sub : R.Φ '' J ⊆ L₀ ∪ (⋃ M ∈ {M ∈ 𝒜 | R.Φ (S.evtVert t) ∈ M}, M) := by
    rintro _ ⟨z, ((hz | hz) | hz), rfl⟩
    · rw [hr₁] at hz; obtain ⟨s, ⟨hs, hs1⟩, rfl⟩ := hz
      rcases eq_or_lt_of_le hs1 with rfl | hs1'
      · rw [(R.C.arc ei).target]; exact Or.inl (R.Φ_param_mem _)
      · exact Or.inr (mem_iUnion₂.mpr ⟨(R.eL ei.castSucc).val,
          ⟨(R.eL ei.castSucc).property, hv_ei⟩,
          ((R.Φ_arc_char ei _).mp ⟨s, ⟨hsi_Ioo.1.trans_le hs, hs1'⟩, rfl⟩).2⟩)
    · rw [hr₂] at hz; obtain ⟨s, ⟨hs, hs1⟩, rfl⟩ := hz
      rcases eq_or_lt_of_le hs1 with rfl | hs1'
      · rw [(R.C.arc ej).target]; exact Or.inl (R.Φ_param_mem _)
      · exact Or.inr (mem_iUnion₂.mpr ⟨(R.eL ej.castSucc).val,
          ⟨(R.eL ej.castSucc).property, hv_ej⟩,
          ((R.Φ_arc_char ej _).mp ⟨s, ⟨hsj_Ioo.1.trans_le hs, hs1'⟩, rfl⟩).2⟩)
    · rw [hr₃] at hz; obtain ⟨θ, -, rfl⟩ := hz
      exact Or.inl (R.Φ_param_mem _)
  set θ₁ : ℝ := (2 * α + β) / 3 with hθ₁_def
  set θ₂ : ℝ := (α + 2 * β) / 3 with hθ₂_def
  have hθ₁_Ioo : θ₁ ∈ Ioo α β := ⟨by linarith [hang_lt], by linarith [hang_lt]⟩
  have hθ₂_Ioo : θ₂ ∈ Ioo α β := ⟨by linarith [hang_lt], by linarith [hang_lt]⟩
  have hq : ∃ q₁ q₂ : ℙ ℝ (Fin 3 → ℝ), q₁ ∈ R.Φ '' J ∩ L₀ ∧ q₂ ∈ R.Φ '' J ∩ L₀ ∧
      q₁ ≠ q₂ ∧ ∀ M ∈ 𝒜, R.Φ (S.evtVert t) ∈ M → q₁ ∉ M ∧ q₂ ∉ M := by
    refine ⟨R.Φ (R.C.param (Circle.exp (θ₁ + Real.pi)) : ℂ),
      R.Φ (R.C.param (Circle.exp (θ₂ + Real.pi)) : ℂ),
      ⟨⟨_, Or.inr (hr₃ ▸ ⟨θ₁ + Real.pi, ⟨by linarith [hθ₁_Ioo.1], by linarith [hθ₁_Ioo.2]⟩, rfl⟩),
        rfl⟩, R.Φ_param_mem _⟩,
      ⟨⟨_, Or.inr (hr₃ ▸ ⟨θ₂ + Real.pi, ⟨by linarith [hθ₂_Ioo.1], by linarith [hθ₂_Ioo.2]⟩, rfl⟩),
        rfl⟩, R.Φ_param_mem _⟩,
      ?_, ?_⟩
    · intro heq
      rw [R.Φ_param_eq_iff, circle_exp_add_pi, circle_exp_add_pi] at heq
      have h1_pi : θ₁ ∈ Ioo 0 Real.pi := ⟨hα.1.trans hθ₁_Ioo.1, hθ₁_Ioo.2.trans hβ.2⟩
      have h2_pi : θ₂ ∈ Ioo 0 Real.pi := ⟨hα.1.trans hθ₂_Ioo.1, hθ₂_Ioo.2.trans hβ.2⟩
      rcases heq with h1 | h2
      · have := circle_exp_eq_of_mem_Ioo h1_pi h2_pi (neg_inj.mp h1); linarith [hang_lt]
      · rw [neg_neg] at h2
        exact circle_exp_ne_neg_of_mem_Ioo h2_pi h1_pi h2.symm
    · intro M hM hvM
      have hM_not_θ : ∀ θ ∈ Ioo α β, R.Φ (R.C.param (Circle.exp (θ + Real.pi)) : ℂ) ∉ M := by
        intro θ hθ hmem
        let a : Fin (n + 1) := R.eL.symm ⟨M, hM⟩
        have hMa : (R.eL a).val = M := congrArg Subtype.val (R.eL.apply_symm_apply ⟨M, hM⟩)
        revert hMa
        refine Fin.lastCases (fun hMa ↦ ?_) (fun m hMa ↦ ?_) a
        · exact hv_notL₀ (by rwa [← hMa, R.eL_last] at hvM)
        · have hML₀_ne : M ≠ L₀ := fun h ↦ hv_notL₀ (h ▸ hvM)
          have hmem_v : R.Φ (R.C.param (Circle.exp (R.C.angle m)) : ℂ) ∈ M := by
            rw [← R.Φ_eV_inr ⟨R.C.angle m, m, rfl⟩, ← hMa, ← R.hinc]; simp
          have huniq := isLineArrangement_iff.mp harr M hM L₀ hL₀ hML₀_ne
          have hpt_eq : R.Φ (R.C.param (Circle.exp (R.C.angle m)) : ℂ) =
              R.Φ (R.C.param (Circle.exp (θ + Real.pi)) : ℂ) :=
            (huniq.choose_spec.2 _ ⟨hmem_v, R.Φ_param_mem _⟩).trans
              (huniq.choose_spec.2 _ ⟨hmem, R.Φ_param_mem _⟩).symm
          rw [R.Φ_param_eq_iff, circle_exp_add_pi] at hpt_eq
          have hθ_pi : θ ∈ Ioo 0 Real.pi := ⟨hα.1.trans hθ.1, hθ.2.trans hβ.2⟩
          rcases hpt_eq with h1 | h2
          · exact circle_exp_ne_neg_of_mem_Ioo (R.C.angle_mem m) hθ_pi h1
          · rw [neg_neg] at h2
            have hm_eq := circle_exp_eq_of_mem_Ioo (R.C.angle_mem m) hθ_pi h2
            exact hno_mid m (hm_eq ▸ hθ)
      exact ⟨hM_not_θ θ₁ hθ₁_Ioo, hM_not_θ θ₂ hθ₂_Ioo⟩
  obtain ⟨hApex, hfr⟩ := isApexTriangle_of_jordanTriangle R hJ hJ_sub hmiss hL₀ hv_mem hmult2
    hv_notL₀ hv_in_J hfr_sub hq
  refine ⟨jordanInside J, hT_sub, hApex, ?_, ?_, ?_⟩
  · rw [hfr]
    rintro ⟨z, hzJ, hzEq⟩
    have hz_cur : z ∈ R.C.curve := by
      by_contra hnot
      have hzI : z ∈ jordanInside R.C.curve :=
        (mem_jordanInside_iff).mpr ⟨hJ_sub hzJ, hnot⟩
      exact R.Φ_bij_inside.mapsTo hzI (hzEq ▸ R.Φ_param_mem 1)
    have hz3 : z ∈ range γ₃ := by rw [← hJ_curve]; exact ⟨hzJ, hz_cur⟩
    rw [hr₃] at hz3; obtain ⟨θ, ⟨hθα, hθβ⟩, rfl⟩ := hz3
    rw [R.Φ_param_eq_iff] at hzEq
    have hθ_pi : θ - Real.pi ∈ Ioo 0 Real.pi := ⟨by linarith [hα.1], by linarith [hβ.2]⟩
    have hexp_eq : Circle.exp θ = -Circle.exp (θ - Real.pi) := by
      rw [← circle_exp_add_pi, sub_add_cancel]
    rw [hexp_eq] at hzEq
    rcases hzEq with h1 | h2
    · exact circle_exp_ne_neg_one_of_mem_Ioo hθ_pi (neg_eq_iff_eq_neg.mp h1)
    · exact circle_exp_ne_one_of_mem_Ioo hθ_pi (neg_inj.mp h2)
  · rw [hJ.frontier_jordanInside, hJ_curve, hr₃]
    rintro _ ⟨θ, ⟨hθα, hθβ⟩, rfl⟩
    exact ⟨θ, ⟨by linarith [hα.1], by linarith [hβ.2]⟩, rfl⟩
  · rw [hJ.frontier_jordanInside, hJ_curve, hr₃]
    exact ⟨_, ⟨α + Real.pi, ⟨le_rfl, by linarith⟩, rfl⟩⟩

private noncomputable def segPath {x y : ℂ} (γ : Path x y) {s₁ s₂ : I} (hne : s₁ ≠ s₂) :
    Path (γ s₁) (γ s₂) :=
  if h : s₁ < s₂ then subPath γ h
  else (subPath γ (lt_of_le_of_ne (le_of_not_gt h) hne.symm)).symm

private lemma segPath_injective {x y : ℂ} {γ : Path x y} (hγ : Function.Injective γ)
    {s₁ s₂ : I} (hne : s₁ ≠ s₂) : Function.Injective (segPath γ hne) := by
  unfold segPath
  split_ifs with h
  · exact subPath_injective hγ h
  · exact (subPath_injective hγ _).comp (Function.Involutive.injective unitInterval.symm_symm)

private lemma range_segPath {x y : ℂ} (γ : Path x y) {s₁ s₂ : I} (hne : s₁ ≠ s₂) :
    range (segPath γ hne) = γ '' Icc (min s₁ s₂) (max s₁ s₂) := by
  unfold segPath
  split_ifs with h
  · rw [range_subPath, min_eq_left h.le, max_eq_right h.le]
  · have h2 : s₂ < s₁ := lt_of_le_of_ne (le_of_not_gt h) hne.symm
    rw [Path.symm_range, range_subPath, min_eq_right h2.le, max_eq_left h2.le]

/-- **Interior Jordan triangle builder**:
Given three distinct wires `i, j, k` meeting pairwise at three distinct events `t_ij` (size `2`),
`t_ik`, and `t_jk` with no intervening events along the three open sides, the Jordan triangle
bounded by those three segments projects to an ordinary-apex triangle with apex
`R.Φ (S.evtVert t_ij)` and base `(R.eL (S.eSort k).castSucc).1`. -/
theorem exists_apexTriangle_interior
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L₀ : Set (ℙ ℝ (Fin 3 → ℝ))} {hL₀ : L₀ ∈ 𝒜} {n : ℕ}
    (R : AntipodalCrosscutRealization L₀ hL₀ n) (S : R.C.SweepWitness)
    {i j k : Fin n} (hij_ne : i ≠ j) (hik_ne : i ≠ k) (hjk_ne : j ≠ k)
    {t_ij t_ik t_jk : Fin S.W.numEvents}
    (ht_ij_i : S.W.inEvent t_ij i) (ht_ij_j : S.W.inEvent t_ij j)
    (ht_ik_i : S.W.inEvent t_ik i) (ht_ik_k : S.W.inEvent t_ik k)
    (ht_jk_j : S.W.inEvent t_jk j) (ht_jk_k : S.W.inEvent t_jk k)
    (hsize : S.W.rightIdx t_ij = S.W.leftIdx t_ij + 1)
    (ht_ne_ik : t_ik ≠ t_ij) (ht_ne_jk : t_jk ≠ t_ij) (ht_ne_k : t_ik ≠ t_jk)
    (hno_i : ∀ t' : Fin S.W.numEvents, min t_ij t_ik < t' → t' < max t_ij t_ik →
      ¬ S.W.inEvent t' i)
    (hno_j : ∀ t' : Fin S.W.numEvents, min t_ij t_jk < t' → t' < max t_ij t_jk →
      ¬ S.W.inEvent t' j)
    (hno_k : ∀ t' : Fin S.W.numEvents, min t_ik t_jk < t' → t' < max t_ik t_jk →
      ¬ S.W.inEvent t' k) :
    ∃ F : Set (ℙ ℝ (Fin 3 → ℝ)),
      IsApexTriangle 𝒜 F (R.Φ (S.evtVert t_ij)) (R.eL (S.eSort k).castSucc).val := by
  let ei := S.eSort i; let ej := S.eSort j; let ek := S.eSort k
  have hei_ej : ei ≠ ej := S.eSort.injective.ne hij_ne
  have hei_ek : ei ≠ ek := S.eSort.injective.ne hik_ne
  have hej_ek : ej ≠ ek := S.eSort.injective.ne hjk_ne
  obtain ⟨si1, hsi1_Ioo, hsi1_eq⟩ := (S.inEvent_iff t_ij i).mp ht_ij_i
  obtain ⟨si2, hsi2_Ioo, hsi2_eq⟩ := (S.inEvent_iff t_ik i).mp ht_ik_i
  obtain ⟨sj1, hsj1_Ioo, hsj1_eq⟩ := (S.inEvent_iff t_ij j).mp ht_ij_j
  obtain ⟨sj2, hsj2_Ioo, hsj2_eq⟩ := (S.inEvent_iff t_jk j).mp ht_jk_j
  obtain ⟨sk1, hsk1_Ioo, hsk1_eq⟩ := (S.inEvent_iff t_ik k).mp ht_ik_k
  obtain ⟨sk2, hsk2_Ioo, hsk2_eq⟩ := (S.inEvent_iff t_jk k).mp ht_jk_k
  have hsi_ne : si1 ≠ si2 := fun h ↦
    ht_ne_ik (S.evtVert_inj (hsi2_eq.symm.trans (h ▸ hsi1_eq)))
  have hsj_ne : sj1 ≠ sj2 := fun h ↦
    ht_ne_jk (S.evtVert_inj (hsj2_eq.symm.trans (h ▸ hsj1_eq)))
  have hsk_ne : sk1 ≠ sk2 := fun h ↦
    ht_ne_k (S.evtVert_inj (hsk1_eq.symm.trans (h ▸ hsk2_eq)))
  have hang_ij : R.C.angle ei ≠ R.C.angle ej := fun h ↦
    disjoint_left.mp (R.C.disjoint_of_angle_eq hei_ej h)
      ⟨si1, hsi1_Ioo, hsi1_eq⟩ ⟨sj1, hsj1_Ioo, hsj1_eq⟩
  have hang_ik : R.C.angle ei ≠ R.C.angle ek := fun h ↦
    disjoint_left.mp (R.C.disjoint_of_angle_eq hei_ek h)
      ⟨si2, hsi2_Ioo, hsi2_eq⟩ ⟨sk1, hsk1_Ioo, hsk1_eq⟩
  have hang_jk : R.C.angle ej ≠ R.C.angle ek := fun h ↦
    disjoint_left.mp (R.C.disjoint_of_angle_eq hej_ek h)
      ⟨sj2, hsj2_Ioo, hsj2_eq⟩ ⟨sk2, hsk2_Ioo, hsk2_eq⟩
  have huniq_ij : ∀ {u v : I}, u ∈ Ioo (0 : I) 1 → v ∈ Ioo (0 : I) 1 →
      R.C.arc ei u = R.C.arc ej v → R.C.arc ei u = S.evtVert t_ij := fun {u v} hu hv hEq ↦ by
    have huniq := R.C.existsUnique_of_angle_ne hang_ij
    exact (huniq.choose_spec.2 _ ⟨⟨u, hu, rfl⟩, ⟨v, hv, hEq.symm⟩⟩).trans
      (huniq.choose_spec.2 _ ⟨⟨si1, hsi1_Ioo, hsi1_eq⟩, ⟨sj1, hsj1_Ioo, hsj1_eq⟩⟩).symm
  have huniq_ik : ∀ {u v : I}, u ∈ Ioo (0 : I) 1 → v ∈ Ioo (0 : I) 1 →
      R.C.arc ei u = R.C.arc ek v → R.C.arc ei u = S.evtVert t_ik := fun {u v} hu hv hEq ↦ by
    have huniq := R.C.existsUnique_of_angle_ne hang_ik
    exact (huniq.choose_spec.2 _ ⟨⟨u, hu, rfl⟩, ⟨v, hv, hEq.symm⟩⟩).trans
      (huniq.choose_spec.2 _ ⟨⟨si2, hsi2_Ioo, hsi2_eq⟩, ⟨sk1, hsk1_Ioo, hsk1_eq⟩⟩).symm
  have huniq_jk : ∀ {u v : I}, u ∈ Ioo (0 : I) 1 → v ∈ Ioo (0 : I) 1 →
      R.C.arc ej u = R.C.arc ek v → R.C.arc ej u = S.evtVert t_jk := fun {u v} hu hv hEq ↦ by
    have huniq := R.C.existsUnique_of_angle_ne hang_jk
    exact (huniq.choose_spec.2 _ ⟨⟨u, hu, rfl⟩, ⟨v, hv, hEq.symm⟩⟩).trans
      (huniq.choose_spec.2 _ ⟨⟨sj2, hsj2_Ioo, hsj2_eq⟩, ⟨sk2, hsk2_Ioo, hsk2_eq⟩⟩).symm
  have hmiss_side : ∀ {w : Fin n} {t₁ t₂ : Fin S.W.numEvents} {s₁ s₂ : I},
      S.W.inEvent t₁ w → S.W.inEvent t₂ w →
      R.C.arc (S.eSort w) s₁ = S.evtVert t₁ → R.C.arc (S.eSort w) s₂ = S.evtVert t₂ →
      s₁ ∈ Ioo (0 : I) 1 → s₂ ∈ Ioo (0 : I) 1 →
      (∀ t' : Fin S.W.numEvents, min t₁ t₂ < t' → t' < max t₁ t₂ → ¬ S.W.inEvent t' w) →
      ∀ m : Fin n, m ≠ S.eSort w →
        Disjoint (R.C.arc (S.eSort w) '' Ioo (min s₁ s₂) (max s₁ s₂))
          (R.C.arc m '' Ioo (0 : I) 1) := by
    intro w t₁ t₂ s₁ s₂ ht1 ht2 hs1 hs2 hs1I hs2I hno m hme
    refine disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨s, ⟨hs_lo, hs_hi⟩, rfl⟩ := hz₁
    have hs_Ioo : s ∈ Ioo (0 : I) 1 :=
      ⟨(lt_min hs1I.1 hs2I.1).trans hs_lo, hs_hi.trans (max_lt hs1I.2 hs2I.2)⟩
    have haff : R.C.arc (S.eSort w) s ∈ R.C.affineVertices :=
      R.C.mem_affineVertices_iff.mpr ⟨S.eSort w, m, hme.symm, ⟨s, hs_Ioo, rfl⟩, hz₂⟩
    obtain ⟨t', ht'⟩ := S.evtVert_surj _ haff
    have ht'_w : S.W.inEvent t' w := (S.inEvent_iff t' w).mpr (ht'.symm ▸ ⟨s, hs_Ioo, rfl⟩)
    have hs12_ne : s₁ ≠ s₂ := fun h ↦ by
      rw [h, min_self] at hs_lo; rw [h, max_self] at hs_hi; exact lt_asymm hs_lo hs_hi
    rcases lt_or_gt_of_ne hs12_ne with hlt | hgt
    · rw [min_eq_left hlt.le] at hs_lo; rw [max_eq_right hlt.le] at hs_hi
      have ht12 : t₁ < t₂ := by
        rcases lt_trichotomy t₁ t₂ with h | rfl | h
        · exact h
        · exact False.elim (hlt.ne (R.C.arc_injective _ (hs1.trans hs2.symm)))
        · exact False.elim (lt_asymm hlt (S.param_lt_of_lt w h ht2 ht1 hs2 hs1))
      have h1 : t₁ < t' := by
        rcases lt_trichotomy t₁ t' with h | rfl | h
        · exact h
        · exact False.elim (hs_lo.ne (R.C.arc_injective _ (hs1.trans ht')))
        · exact False.elim (lt_asymm hs_lo (S.param_lt_of_lt w h ht'_w ht1 ht'.symm hs1))
      have h2 : t' < t₂ := by
        rcases lt_trichotomy t' t₂ with h | rfl | h
        · exact h
        · exact False.elim (hs_hi.ne (R.C.arc_injective _ (ht'.symm.trans hs2.symm)))
        · exact False.elim (lt_asymm hs_hi (S.param_lt_of_lt w h ht2 ht'_w hs2 ht'.symm))
      exact hno t' (by rwa [min_eq_left ht12.le]) (by rwa [max_eq_right ht12.le]) ht'_w
    · rw [min_eq_right hgt.le] at hs_lo; rw [max_eq_left hgt.le] at hs_hi
      have ht21 : t₂ < t₁ := by
        rcases lt_trichotomy t₂ t₁ with h | rfl | h
        · exact h
        · exact False.elim (hgt.ne (R.C.arc_injective _ (hs2.trans hs1.symm)))
        · exact False.elim (lt_asymm hgt (S.param_lt_of_lt w h ht1 ht2 hs1 hs2))
      have h1 : t₂ < t' := by
        rcases lt_trichotomy t₂ t' with h | rfl | h
        · exact h
        · exact False.elim (hs_lo.ne (R.C.arc_injective _ (hs2.trans ht')))
        · exact False.elim (lt_asymm hs_lo (S.param_lt_of_lt w h ht'_w ht2 ht'.symm hs2))
      have h2 : t' < t₁ := by
        rcases lt_trichotomy t' t₁ with h | rfl | h
        · exact h
        · exact False.elim (hs_hi.ne (R.C.arc_injective _ (ht'.symm.trans hs1.symm)))
        · exact False.elim (lt_asymm hs_hi (S.param_lt_of_lt w h ht1 ht'_w hs1 ht'.symm))
      exact hno t' (by rwa [min_eq_right ht21.le]) (by rwa [max_eq_left ht21.le]) ht'_w
  have hmiss_i := hmiss_side ht_ij_i ht_ik_i hsi1_eq hsi2_eq hsi1_Ioo hsi2_Ioo hno_i
  have hmiss_j := hmiss_side ht_ij_j ht_jk_j hsj1_eq hsj2_eq hsj1_Ioo hsj2_Ioo hno_j
  have hmiss_k := hmiss_side ht_ik_k ht_jk_k hsk1_eq hsk2_eq hsk1_Ioo hsk2_Ioo hno_k
  let γ₁ : Path (S.evtVert t_ij) (S.evtVert t_ik) :=
    (segPath (R.C.arc ei) hsi_ne).cast hsi1_eq.symm hsi2_eq.symm
  let γ₂ : Path (S.evtVert t_ik) (S.evtVert t_jk) :=
    (segPath (R.C.arc ek) hsk_ne).cast hsk1_eq.symm hsk2_eq.symm
  let γ₃ : Path (S.evtVert t_ij) (S.evtVert t_jk) :=
    (segPath (R.C.arc ej) hsj_ne).cast hsj1_eq.symm hsj2_eq.symm
  have hγ₁_inj : Function.Injective γ₁ := segPath_injective (R.C.arc_injective ei) hsi_ne
  have hγ₂_inj : Function.Injective γ₂ := segPath_injective (R.C.arc_injective ek) hsk_ne
  have hγ₃_inj : Function.Injective γ₃ := segPath_injective (R.C.arc_injective ej) hsj_ne
  have hr₁ : range γ₁ = R.C.arc ei '' Icc (min si1 si2) (max si1 si2) :=
    range_segPath (R.C.arc ei) hsi_ne
  have hr₂ : range γ₂ = R.C.arc ek '' Icc (min sk1 sk2) (max sk1 sk2) :=
    range_segPath (R.C.arc ek) hsk_ne
  have hr₃ : range γ₃ = R.C.arc ej '' Icc (min sj1 sj2) (max sj1 sj2) :=
    range_segPath (R.C.arc ej) hsj_ne
  have hIcc_i : Icc (min si1 si2) (max si1 si2) ⊆ Ioo (0 : I) 1 := fun s hs ↦
    ⟨(lt_min hsi1_Ioo.1 hsi2_Ioo.1).trans_le hs.1, hs.2.trans_lt (max_lt hsi1_Ioo.2 hsi2_Ioo.2)⟩
  have hIcc_j : Icc (min sj1 sj2) (max sj1 sj2) ⊆ Ioo (0 : I) 1 := fun s hs ↦
    ⟨(lt_min hsj1_Ioo.1 hsj2_Ioo.1).trans_le hs.1, hs.2.trans_lt (max_lt hsj1_Ioo.2 hsj2_Ioo.2)⟩
  have hIcc_k : Icc (min sk1 sk2) (max sk1 sk2) ⊆ Ioo (0 : I) 1 := fun s hs ↦
    ⟨(lt_min hsk1_Ioo.1 hsk2_Ioo.1).trans_le hs.1, hs.2.trans_lt (max_lt hsk1_Ioo.2 hsk2_Ioo.2)⟩
  have h₁₂ : range γ₁ ∩ range γ₂ = {S.evtVert t_ik} := by
    rw [hr₁, hr₂]; ext z; simp only [mem_inter_iff, mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, hEq⟩⟩
      exact huniq_ik (hIcc_i hu) (hIcc_k hv) hEq.symm
    · rintro rfl
      exact ⟨⟨si2, ⟨min_le_right _ _, le_max_right _ _⟩, hsi2_eq⟩,
        ⟨sk1, ⟨min_le_left _ _, le_max_left _ _⟩, hsk1_eq⟩⟩
  have h₁₃ : range γ₁ ∩ range γ₃ = {S.evtVert t_ij} := by
    rw [hr₁, hr₃]; ext z; simp only [mem_inter_iff, mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, hEq⟩⟩
      exact huniq_ij (hIcc_i hu) (hIcc_j hv) hEq.symm
    · rintro rfl
      exact ⟨⟨si1, ⟨min_le_left _ _, le_max_left _ _⟩, hsi1_eq⟩,
        ⟨sj1, ⟨min_le_left _ _, le_max_left _ _⟩, hsj1_eq⟩⟩
  have h₂₃ : range γ₂ ∩ range γ₃ = {S.evtVert t_jk} := by
    rw [hr₂, hr₃]; ext z; simp only [mem_inter_iff, mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, hEq⟩⟩
      exact (huniq_jk (hIcc_j hv) (hIcc_k hu) hEq).symm ▸ hEq.symm
    · rintro rfl
      exact ⟨⟨sk2, ⟨min_le_right _ _, le_max_right _ _⟩, hsk2_eq⟩,
        ⟨sj2, ⟨min_le_right _ _, le_max_right _ _⟩, hsj2_eq⟩⟩
  let J : Set ℂ := range γ₁ ∪ range γ₂ ∪ range γ₃
  have hJ : IsJordanCurve J := isJordanCurve_triangle γ₁ γ₂ γ₃ hγ₁_inj hγ₂_inj hγ₃_inj h₁₂ h₁₃ h₂₃
  have hJ_in : J ⊆ jordanInside R.C.curve := by
    rintro z ((hz | hz) | hz)
    · rw [hr₁] at hz; obtain ⟨s, hs, rfl⟩ := hz; exact R.C.arc_interior ei s (hIcc_i hs)
    · rw [hr₂] at hz; obtain ⟨s, hs, rfl⟩ := hz; exact R.C.arc_interior ek s (hIcc_k hs)
    · rw [hr₃] at hz; obtain ⟨s, hs, rfl⟩ := hz; exact R.C.arc_interior ej s (hIcc_j hs)
  have hJ_sub : J ⊆ filledHull R.C.curve := hJ_in.trans (jordanInside_subset_filledHull _)
  have hT_sub : jordanInside J ⊆ jordanInside R.C.curve :=
    jordanInside_subset_of_subset_filledHull R.C.isJordanCurve_curve hJ hJ_sub
  have h_ends_not_fh : ∀ m : Fin n, R.C.arc m 0 ∉ filledHull J ∧ R.C.arc m 1 ∉ filledHull J := by
    have hfh_in : filledHull J ⊆ jordanInside R.C.curve := by
      rw [← jordanInside_union_self J]; exact union_subset hT_sub hJ_in
    intro m
    constructor
    · intro h
      have hcur : R.C.arc m 0 ∈ R.C.curve := by
          rw [(R.C.arc m).source]; exact (R.C.param _).property
      exact disjoint_left.mp (disjoint_jordanInside_self R.C.curve) (hfh_in h) hcur
    · intro h
      have hcur : R.C.arc m 1 ∈ R.C.curve := by
          rw [(R.C.arc m).target]; exact (R.C.param _).property
      exact disjoint_left.mp (disjoint_jordanInside_self R.C.curve) (hfh_in h) hcur
  have hmiss_split : ∀ (m : Fin n) (a b : I), (0 : I) < a → a ≤ b → b < 1 →
      (∀ u ∈ Icc a b, R.C.arc m u ∈ J) →
      Disjoint (R.C.arc m '' Ico (0 : I) a) J →
      Disjoint (R.C.arc m '' Ioc b 1) J →
      Disjoint (jordanInside J) (R.C.arc m '' Ioo (0 : I) 1) := by
    intro m a b ha hab hb hmid hdisjL hdisjR
    refine disjoint_left.mpr fun z hzT ⟨s, hs, hsz⟩ ↦ ?_
    subst hsz
    by_cases h1 : s < a
    · exact disjoint_left.mp
        (disjoint_jordanInside_of_connected_outside hJ
          (isPreconnected_Ico.image _ (R.C.arc m).continuous.continuousOn) hdisjL
          ⟨0, ⟨le_rfl, ha⟩, rfl⟩ (h_ends_not_fh m).1)
        ⟨s, ⟨s.property.1, h1⟩, rfl⟩ hzT
    · by_cases h2 : b < s
      · exact disjoint_left.mp
          (disjoint_jordanInside_of_connected_outside hJ
            (isPreconnected_Ioc.image _ (R.C.arc m).continuous.continuousOn) hdisjR
            ⟨1, ⟨hb, le_rfl⟩, rfl⟩ (h_ends_not_fh m).2)
          ⟨s, ⟨h2, s.property.2⟩, rfl⟩ hzT
      · exact (mem_jordanInside_iff.mp hzT).2 (hmid s ⟨le_of_not_gt h1, le_of_not_gt h2⟩)
  have hmiss : ∀ m : Fin n, Disjoint (jordanInside J) (R.C.arc m '' Ioo (0 : I) 1) := by
    intro m
    by_cases hmei : m = ei
    · subst hmei
      refine hmiss_split ei (min si1 si2) (max si1 si2) (lt_min hsi1_Ioo.1 hsi2_Ioo.1)
        (min_le_max) (max_lt hsi1_Ioo.2 hsi2_Ioo.2)
        (fun u hu ↦ Or.inl (Or.inl (hr₁ ▸ ⟨u, hu, rfl⟩))) ?_ ?_
      · refine disjoint_left.mpr fun w hw hwJ ↦ ?_
        obtain ⟨u, ⟨hu0, hu_lt⟩, rfl⟩ := hw
        rcases eq_or_lt_of_le hu0 with rfl | hu0'
        · exact (h_ends_not_fh ei).1 (subset_filledHull hwJ)
        · have huI : u ∈ Ioo (0 : I) 1 :=
            ⟨hu0', hu_lt.trans (lt_of_le_of_lt min_le_max (max_lt hsi1_Ioo.2 hsi2_Ioo.2))⟩
          rcases hwJ with (h1 | h2) | h3
          · rw [hr₁] at h1; obtain ⟨u', hu', huEq⟩ := h1
            have := R.C.arc_injective ei huEq; subst this; exact not_le_of_gt hu_lt hu'.1
          · rw [hr₂] at h2; obtain ⟨v, hv, hEq⟩ := h2
            have hv_eq := huniq_ik huI (hIcc_k hv) hEq.symm
            have : u = si2 := R.C.arc_injective ei (hv_eq.trans hsi2_eq.symm)
            subst this; exact not_le_of_gt hu_lt (min_le_right _ _)
          · rw [hr₃] at h3; obtain ⟨v, hv, hEq⟩ := h3
            have hv_eq := huniq_ij huI (hIcc_j hv) hEq.symm
            have : u = si1 := R.C.arc_injective ei (hv_eq.trans hsi1_eq.symm)
            subst this; exact not_le_of_gt hu_lt (min_le_left _ _)
      · refine disjoint_left.mpr fun w hw hwJ ↦ ?_
        obtain ⟨u, ⟨hu_gt, hu1⟩, rfl⟩ := hw
        rcases eq_or_lt_of_le hu1 with rfl | hu1'
        · exact (h_ends_not_fh ei).2 (subset_filledHull hwJ)
        · have huI : u ∈ Ioo (0 : I) 1 :=
            ⟨(lt_of_lt_of_le (lt_min hsi1_Ioo.1 hsi2_Ioo.1) min_le_max).trans hu_gt, hu1'⟩
          rcases hwJ with (h1 | h2) | h3
          · rw [hr₁] at h1; obtain ⟨u', hu', huEq⟩ := h1
            have := R.C.arc_injective ei huEq; subst this; exact not_le_of_gt hu_gt hu'.2
          · rw [hr₂] at h2; obtain ⟨v, hv, hEq⟩ := h2
            have hv_eq := huniq_ik huI (hIcc_k hv) hEq.symm
            have : u = si2 := R.C.arc_injective ei (hv_eq.trans hsi2_eq.symm)
            subst this; exact not_le_of_gt hu_gt (le_max_right _ _)
          · rw [hr₃] at h3; obtain ⟨v, hv, hEq⟩ := h3
            have hv_eq := huniq_ij huI (hIcc_j hv) hEq.symm
            have : u = si1 := R.C.arc_injective ei (hv_eq.trans hsi1_eq.symm)
            subst this; exact not_le_of_gt hu_gt (le_max_left _ _)
    · by_cases hmej : m = ej
      · subst hmej
        refine hmiss_split ej (min sj1 sj2) (max sj1 sj2) (lt_min hsj1_Ioo.1 hsj2_Ioo.1)
          (min_le_max) (max_lt hsj1_Ioo.2 hsj2_Ioo.2)
          (fun u hu ↦ Or.inr (hr₃ ▸ ⟨u, hu, rfl⟩)) ?_ ?_
        · refine disjoint_left.mpr fun w hw hwJ ↦ ?_
          obtain ⟨u, ⟨hu0, hu_lt⟩, rfl⟩ := hw
          rcases eq_or_lt_of_le hu0 with rfl | hu0'
          · exact (h_ends_not_fh ej).1 (subset_filledHull hwJ)
          · have huI : u ∈ Ioo (0 : I) 1 :=
              ⟨hu0', hu_lt.trans (lt_of_le_of_lt min_le_max (max_lt hsj1_Ioo.2 hsj2_Ioo.2))⟩
            rcases hwJ with (h1 | h2) | h3
            · rw [hr₁] at h1; obtain ⟨v, hv, hEq⟩ := h1
              have hv_eq := huniq_ij (hIcc_i hv) huI hEq
              have : u = sj1 := R.C.arc_injective ej ((hEq.symm.trans hv_eq).trans hsj1_eq.symm)
              subst this; exact not_le_of_gt hu_lt (min_le_left _ _)
            · rw [hr₂] at h2; obtain ⟨v, hv, hEq⟩ := h2
              have hv_eq := huniq_jk huI (hIcc_k hv) hEq.symm
              have : u = sj2 := R.C.arc_injective ej (hv_eq.trans hsj2_eq.symm)
              subst this; exact not_le_of_gt hu_lt (min_le_right _ _)
            · rw [hr₃] at h3; obtain ⟨u', hu', huEq⟩ := h3
              have := R.C.arc_injective ej huEq; subst this; exact not_le_of_gt hu_lt hu'.1
        · refine disjoint_left.mpr fun w hw hwJ ↦ ?_
          obtain ⟨u, ⟨hu_gt, hu1⟩, rfl⟩ := hw
          rcases eq_or_lt_of_le hu1 with rfl | hu1'
          · exact (h_ends_not_fh ej).2 (subset_filledHull hwJ)
          · have huI : u ∈ Ioo (0 : I) 1 :=
              ⟨(lt_of_lt_of_le (lt_min hsj1_Ioo.1 hsj2_Ioo.1) min_le_max).trans hu_gt, hu1'⟩
            rcases hwJ with (h1 | h2) | h3
            · rw [hr₁] at h1; obtain ⟨v, hv, hEq⟩ := h1
              have hv_eq := huniq_ij (hIcc_i hv) huI hEq
              have : u = sj1 := R.C.arc_injective ej ((hEq.symm.trans hv_eq).trans hsj1_eq.symm)
              subst this; exact not_le_of_gt hu_gt (le_max_left _ _)
            · rw [hr₂] at h2; obtain ⟨v, hv, hEq⟩ := h2
              have hv_eq := huniq_jk huI (hIcc_k hv) hEq.symm
              have : u = sj2 := R.C.arc_injective ej (hv_eq.trans hsj2_eq.symm)
              subst this; exact not_le_of_gt hu_gt (le_max_right _ _)
            · rw [hr₃] at h3; obtain ⟨u', hu', huEq⟩ := h3
              have := R.C.arc_injective ej huEq; subst this; exact not_le_of_gt hu_gt hu'.2
      · by_cases hmek : m = ek
        · subst hmek
          refine hmiss_split ek (min sk1 sk2) (max sk1 sk2) (lt_min hsk1_Ioo.1 hsk2_Ioo.1)
            (min_le_max) (max_lt hsk1_Ioo.2 hsk2_Ioo.2)
            (fun u hu ↦ Or.inl (Or.inr (hr₂ ▸ ⟨u, hu, rfl⟩))) ?_ ?_
          · refine disjoint_left.mpr fun w hw hwJ ↦ ?_
            obtain ⟨u, ⟨hu0, hu_lt⟩, rfl⟩ := hw
            rcases eq_or_lt_of_le hu0 with rfl | hu0'
            · exact (h_ends_not_fh ek).1 (subset_filledHull hwJ)
            · have huI : u ∈ Ioo (0 : I) 1 :=
                ⟨hu0', hu_lt.trans (lt_of_le_of_lt min_le_max (max_lt hsk1_Ioo.2 hsk2_Ioo.2))⟩
              rcases hwJ with (h1 | h2) | h3
              · rw [hr₁] at h1; obtain ⟨v, hv, hEq⟩ := h1
                have hv_eq := huniq_ik (hIcc_i hv) huI hEq
                have : u = sk1 := R.C.arc_injective ek ((hEq.symm.trans hv_eq).trans hsk1_eq.symm)
                subst this; exact not_le_of_gt hu_lt (min_le_left _ _)
              · rw [hr₂] at h2; obtain ⟨u', hu', huEq⟩ := h2
                have := R.C.arc_injective ek huEq; subst this; exact not_le_of_gt hu_lt hu'.1
              · rw [hr₃] at h3; obtain ⟨v, hv, hEq⟩ := h3
                have hv_eq := huniq_jk (hIcc_j hv) huI hEq
                have : u = sk2 := R.C.arc_injective ek ((hEq.symm.trans hv_eq).trans hsk2_eq.symm)
                subst this; exact not_le_of_gt hu_lt (min_le_right _ _)
          · refine disjoint_left.mpr fun w hw hwJ ↦ ?_
            obtain ⟨u, ⟨hu_gt, hu1⟩, rfl⟩ := hw
            rcases eq_or_lt_of_le hu1 with rfl | hu1'
            · exact (h_ends_not_fh ek).2 (subset_filledHull hwJ)
            · have huI : u ∈ Ioo (0 : I) 1 :=
                ⟨(lt_of_lt_of_le (lt_min hsk1_Ioo.1 hsk2_Ioo.1) min_le_max).trans hu_gt, hu1'⟩
              rcases hwJ with (h1 | h2) | h3
              · rw [hr₁] at h1; obtain ⟨v, hv, hEq⟩ := h1
                have hv_eq := huniq_ik (hIcc_i hv) huI hEq
                have : u = sk1 := R.C.arc_injective ek ((hEq.symm.trans hv_eq).trans hsk1_eq.symm)
                subst this; exact not_le_of_gt hu_gt (le_max_left _ _)
              · rw [hr₂] at h2; obtain ⟨u', hu', huEq⟩ := h2
                have := R.C.arc_injective ek huEq; subst this; exact not_le_of_gt hu_gt hu'.2
              · rw [hr₃] at h3; obtain ⟨v, hv, hEq⟩ := h3
                have hv_eq := huniq_jk (hIcc_j hv) huI hEq
                have : u = sk2 := R.C.arc_injective ek ((hEq.symm.trans hv_eq).trans hsk2_eq.symm)
                subst this; exact not_le_of_gt hu_gt (le_max_right _ _)
        · -- `m ∉ {ei, ej, ek}`: hits `J` in at most one point (`evtVert t_ik` or `evtVert t_jk`)!
          have hm_not_v : S.evtVert t_ij ∉ R.C.arc m '' Ioo (0 : I) 1 := by
            intro hmv
            have hmt : S.W.inEvent t_ij (S.eSort.symm m) :=
              (S.inEvent_iff t_ij _).mpr (by rwa [S.eSort.apply_symm_apply])
            have hp_i : S.W.leftIdx t_ij ≤ (S.W.permAt t_ij.val i).val ∧
                (S.W.permAt t_ij.val i).val ≤ S.W.rightIdx t_ij := ht_ij_i
            have hp_j : S.W.leftIdx t_ij ≤ (S.W.permAt t_ij.val j).val ∧
                (S.W.permAt t_ij.val j).val ≤ S.W.rightIdx t_ij := ht_ij_j
            have hp_m : S.W.leftIdx t_ij ≤ (S.W.permAt t_ij.val (S.eSort.symm m)).val ∧
                (S.W.permAt t_ij.val (S.eSort.symm m)).val ≤ S.W.rightIdx t_ij := hmt
            have hne_i : S.eSort.symm m ≠ i := fun h ↦ hmei (by
              have := congrArg S.eSort h; simpa using this)
            have hne_j : S.eSort.symm m ≠ j := fun h ↦ hmej (by
              have := congrArg S.eSort h; simpa using this)
            have hpi_ne_pj : (S.W.permAt t_ij.val i).val ≠ (S.W.permAt t_ij.val j).val := fun h ↦
              hij_ne ((S.W.permAt t_ij.val).injective (Fin.ext h))
            have hpm_ne_pi : (S.W.permAt t_ij.val (S.eSort.symm m)).val ≠
                (S.W.permAt t_ij.val i).val :=
              fun h ↦ hne_i ((S.W.permAt t_ij.val).injective (Fin.ext h))
            have hpm_ne_pj : (S.W.permAt t_ij.val (S.eSort.symm m)).val ≠
                (S.W.permAt t_ij.val j).val :=
              fun h ↦ hne_j ((S.W.permAt t_ij.val).injective (Fin.ext h))
            omega
          have hm_hit_only : ∀ u : I, R.C.arc m u ∈ J →
              u ∈ Ioo (0 : I) 1 ∧
                (R.C.arc m u = S.evtVert t_ik ∨ R.C.arc m u = S.evtVert t_jk) := by
            intro u huJ
            have huI : u ∈ Ioo (0 : I) 1 := by
              rcases eq_or_lt_of_le (show (0 : I) ≤ u from u.property.1) with rfl | hu0
              · exact False.elim ((h_ends_not_fh m).1 (subset_filledHull huJ))
              · rcases eq_or_lt_of_le (show u ≤ (1 : I) from u.property.2) with rfl | hu1
                · exact False.elim ((h_ends_not_fh m).2 (subset_filledHull huJ))
                · exact ⟨hu0, hu1⟩
            refine ⟨huI, ?_⟩
            rcases huJ with (h1 | h2) | h3
            · rw [hr₁] at h1; obtain ⟨v, ⟨hv1, hv2⟩, hEq⟩ := h1
              rcases eq_or_lt_of_le hv1 with rfl | hv1'
              · rcases le_total si1 si2 with hle | hle
                · rw [min_eq_left hle] at hEq
                  exact False.elim (hm_not_v ⟨u, huI, hEq.symm.trans hsi1_eq⟩)
                · rw [min_eq_right hle] at hEq; exact Or.inl (hEq.symm.trans hsi2_eq)
              · rcases eq_or_lt_of_le hv2 with rfl | hv2'
                · rcases le_total si1 si2 with hle | hle
                  · rw [max_eq_right hle] at hEq; exact Or.inl (hEq.symm.trans hsi2_eq)
                  · rw [max_eq_left hle] at hEq
                    exact False.elim (hm_not_v ⟨u, huI, hEq.symm.trans hsi1_eq⟩)
                · exact False.elim (disjoint_left.mp (hmiss_i m hmei)
                    ⟨v, ⟨hv1', hv2'⟩, hEq⟩ ⟨u, huI, rfl⟩)
            · rw [hr₂] at h2; obtain ⟨v, ⟨hv1, hv2⟩, hEq⟩ := h2
              rcases eq_or_lt_of_le hv1 with rfl | hv1'
              · rcases le_total sk1 sk2 with hle | hle
                · rw [min_eq_left hle] at hEq; exact Or.inl (hEq.symm.trans hsk1_eq)
                · rw [min_eq_right hle] at hEq; exact Or.inr (hEq.symm.trans hsk2_eq)
              · rcases eq_or_lt_of_le hv2 with rfl | hv2'
                · rcases le_total sk1 sk2 with hle | hle
                  · rw [max_eq_right hle] at hEq; exact Or.inr (hEq.symm.trans hsk2_eq)
                  · rw [max_eq_left hle] at hEq; exact Or.inl (hEq.symm.trans hsk1_eq)
                · exact False.elim (disjoint_left.mp (hmiss_k m hmek)
                    ⟨v, ⟨hv1', hv2'⟩, hEq⟩ ⟨u, huI, rfl⟩)
            · rw [hr₃] at h3; obtain ⟨v, ⟨hv1, hv2⟩, hEq⟩ := h3
              rcases eq_or_lt_of_le hv1 with rfl | hv1'
              · rcases le_total sj1 sj2 with hle | hle
                · rw [min_eq_left hle] at hEq
                  exact False.elim (hm_not_v ⟨u, huI, hEq.symm.trans hsj1_eq⟩)
                · rw [min_eq_right hle] at hEq; exact Or.inr (hEq.symm.trans hsj2_eq)
              · rcases eq_or_lt_of_le hv2 with rfl | hv2'
                · rcases le_total sj1 sj2 with hle | hle
                  · rw [max_eq_right hle] at hEq; exact Or.inr (hEq.symm.trans hsj2_eq)
                  · rw [max_eq_left hle] at hEq
                    exact False.elim (hm_not_v ⟨u, huI, hEq.symm.trans hsj1_eq⟩)
                · exact False.elim (disjoint_left.mp (hmiss_j m hmej)
                    ⟨v, ⟨hv1', hv2'⟩, hEq⟩ ⟨u, huI, rfl⟩)
          have hm_at_most_one : ∀ u₁ u₂ : I, R.C.arc m u₁ ∈ J → R.C.arc m u₂ ∈ J → u₁ = u₂ := by
            intro u₁ u₂ h1 h2
            obtain ⟨hu1I, h1v⟩ := hm_hit_only u₁ h1
            obtain ⟨hu2I, h2v⟩ := hm_hit_only u₂ h2
            rcases h1v with h1a | h1b <;> rcases h2v with h2a | h2b
            · exact R.C.arc_injective m (h1a.trans h2a.symm)
            · exfalso
              have hang_mk : R.C.angle m ≠ R.C.angle ek := fun h ↦
                disjoint_left.mp (R.C.disjoint_of_angle_eq hmek h)
                  ⟨u₁, hu1I, h1a⟩ ⟨sk1, hsk1_Ioo, hsk1_eq⟩
              have huniq := R.C.existsUnique_of_angle_ne hang_mk
              have heq_vt := (huniq.choose_spec.2 (S.evtVert t_ik)
                ⟨⟨u₁, hu1I, h1a⟩, ⟨sk1, hsk1_Ioo, hsk1_eq⟩⟩).trans
                (huniq.choose_spec.2 (S.evtVert t_jk)
                  ⟨⟨u₂, hu2I, h2b⟩, ⟨sk2, hsk2_Ioo, hsk2_eq⟩⟩).symm
              exact ht_ne_k (S.evtVert_inj heq_vt)
            · exfalso
              have hang_mk : R.C.angle m ≠ R.C.angle ek := fun h ↦
                disjoint_left.mp (R.C.disjoint_of_angle_eq hmek h)
                  ⟨u₁, hu1I, h1b⟩ ⟨sk2, hsk2_Ioo, hsk2_eq⟩
              have huniq := R.C.existsUnique_of_angle_ne hang_mk
              have heq_vt := (huniq.choose_spec.2 (S.evtVert t_ik)
                ⟨⟨u₂, hu2I, h2a⟩, ⟨sk1, hsk1_Ioo, hsk1_eq⟩⟩).trans
                (huniq.choose_spec.2 (S.evtVert t_jk)
                  ⟨⟨u₁, hu1I, h1b⟩, ⟨sk2, hsk2_Ioo, hsk2_eq⟩⟩).symm
              exact ht_ne_k (S.evtVert_inj heq_vt)
            · exact R.C.arc_injective m (h1b.trans h2b.symm)
          by_cases hhit : ∃ u : I, R.C.arc m u ∈ J
          · obtain ⟨u₀, hu₀J⟩ := hhit
            obtain ⟨hu₀I, _⟩ := hm_hit_only u₀ hu₀J
            refine hmiss_split m u₀ u₀ hu₀I.1 le_rfl hu₀I.2
              (fun u hu ↦ by have : u = u₀ := le_antisymm hu.2 hu.1; rwa [this])
              (disjoint_left.mpr fun w ⟨u, ⟨_, hu_lt⟩, hwu⟩ hwJ ↦
                hu_lt.ne (hm_at_most_one u u₀ (hwu ▸ hwJ) hu₀J))
              (disjoint_left.mpr fun w ⟨u, ⟨hu_gt, _⟩, hwu⟩ hwJ ↦
                hu_gt.ne' (hm_at_most_one u u₀ (hwu ▸ hwJ) hu₀J))
          · push Not at hhit
            have hS_disj : Disjoint (R.C.arc m '' Icc (0 : I) 1) J :=
              disjoint_left.mpr fun _ ⟨u, _, hwu⟩ hwJ ↦ hhit u (hwu ▸ hwJ)
            exact (disjoint_jordanInside_of_connected_outside hJ
              (isPreconnected_Icc.image _ (R.C.arc m).continuous.continuousOn) hS_disj
              ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ (h_ends_not_fh m).1).symm.mono_right
              (image_mono Ioo_subset_Icc_self)
  have hmult2 : multiplicity 𝒜 (R.Φ (S.evtVert t_ij)) = 2 := by
    rw [multiplicity_affine_eq_event_size R S t_ij, hsize]; omega
  have hv_mem : R.Φ (S.evtVert t_ij) ∈ vertices 𝒜 := mem_vertices_evtVert R S t_ij
  have hv_notBase : R.Φ (S.evtVert t_ij) ∉ (R.eL ek.castSucc).val := by
    intro hmem
    have hk_in : S.W.inEvent t_ij k := (S.inEvent_iff t_ij k).mpr
      ((R.Φ_arc_char ek (S.evtVert t_ij)).mpr
        ⟨R.C.affineVertices_subset_jordanInside (S.evtVert_mem t_ij), hmem⟩)
    have hp_i : S.W.leftIdx t_ij ≤ (S.W.permAt t_ij.val i).val ∧
        (S.W.permAt t_ij.val i).val ≤ S.W.rightIdx t_ij := ht_ij_i
    have hp_j : S.W.leftIdx t_ij ≤ (S.W.permAt t_ij.val j).val ∧
        (S.W.permAt t_ij.val j).val ≤ S.W.rightIdx t_ij := ht_ij_j
    have hp_k : S.W.leftIdx t_ij ≤ (S.W.permAt t_ij.val k).val ∧
        (S.W.permAt t_ij.val k).val ≤ S.W.rightIdx t_ij := hk_in
    have h1 : (S.W.permAt t_ij.val i).val ≠ (S.W.permAt t_ij.val j).val := fun h ↦
      hij_ne ((S.W.permAt t_ij.val).injective (Fin.ext h))
    have h2 : (S.W.permAt t_ij.val k).val ≠ (S.W.permAt t_ij.val i).val := fun h ↦
      hik_ne.symm ((S.W.permAt t_ij.val).injective (Fin.ext h))
    have h3 : (S.W.permAt t_ij.val k).val ≠ (S.W.permAt t_ij.val j).val := fun h ↦
      hjk_ne.symm ((S.W.permAt t_ij.val).injective (Fin.ext h))
    omega
  have hv_in_J : R.Φ (S.evtVert t_ij) ∈ R.Φ '' J :=
    ⟨S.evtVert t_ij,
      Or.inl (Or.inl (hr₁ ▸ ⟨si1, ⟨min_le_left _ _, le_max_left _ _⟩, hsi1_eq⟩)), rfl⟩
  have hv_ei : R.Φ (S.evtVert t_ij) ∈ (R.eL ei.castSucc).val :=
    ((R.Φ_arc_char ei (S.evtVert t_ij)).mp ((S.inEvent_iff t_ij i).mp ht_ij_i)).2
  have hv_ej : R.Φ (S.evtVert t_ij) ∈ (R.eL ej.castSucc).val :=
    ((R.Φ_arc_char ej (S.evtVert t_ij)).mp ((S.inEvent_iff t_ij j).mp ht_ij_j)).2
  have hfr_sub : R.Φ '' J ⊆ (R.eL ek.castSucc).val ∪
      (⋃ M ∈ {M ∈ 𝒜 | R.Φ (S.evtVert t_ij) ∈ M}, M) := by
    rintro _ ⟨z, ((hz | hz) | hz), rfl⟩
    · rw [hr₁] at hz; obtain ⟨s, hs, rfl⟩ := hz
      exact Or.inr (mem_iUnion₂.mpr ⟨(R.eL ei.castSucc).val, ⟨(R.eL ei.castSucc).property, hv_ei⟩,
        ((R.Φ_arc_char ei _).mp ⟨s, hIcc_i hs, rfl⟩).2⟩)
    · rw [hr₂] at hz; obtain ⟨s, hs, rfl⟩ := hz
      exact Or.inl ((R.Φ_arc_char ek _).mp ⟨s, hIcc_k hs, rfl⟩).2
    · rw [hr₃] at hz; obtain ⟨s, hs, rfl⟩ := hz
      exact Or.inr (mem_iUnion₂.mpr ⟨(R.eL ej.castSucc).val, ⟨(R.eL ej.castSucc).property, hv_ej⟩,
        ((R.Φ_arc_char ej _).mp ⟨s, hIcc_j hs, rfl⟩).2⟩)
  have hsk_lt : min sk1 sk2 < max sk1 sk2 := lt_of_le_of_ne min_le_max (by
    rcases lt_or_gt_of_ne hsk_ne with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact h.ne
    · rw [min_eq_right h.le, max_eq_left h.le]; exact h.ne)
  have hsk_ltR : ((min sk1 sk2 : I) : ℝ) < ((max sk1 sk2 : I) : ℝ) := Subtype.mk_lt_mk.mp hsk_lt
  let u₁ : I := ⟨(2 * (min sk1 sk2 : I) + (max sk1 sk2 : I)) / 3,
    ⟨by linarith [(min sk1 sk2).property.1, (max sk1 sk2).property.1],
     by linarith [(min sk1 sk2).property.2, (max sk1 sk2).property.2]⟩⟩
  let u₂ : I := ⟨((min sk1 sk2 : I) + 2 * (max sk1 sk2 : I)) / 3,
    ⟨by linarith [(min sk1 sk2).property.1, (max sk1 sk2).property.1],
     by linarith [(min sk1 sk2).property.2, (max sk1 sk2).property.2]⟩⟩
  have hu₁_Ioo : u₁ ∈ Ioo (min sk1 sk2) (max sk1 sk2) :=
    ⟨Subtype.coe_lt_coe.mp (show ((min sk1 sk2 : I) : ℝ) < (2 * _ + _) / 3 by linarith),
     Subtype.coe_lt_coe.mp (show (2 * _ + _) / 3 < ((max sk1 sk2 : I) : ℝ) by linarith)⟩
  have hu₂_Ioo : u₂ ∈ Ioo (min sk1 sk2) (max sk1 sk2) :=
    ⟨Subtype.coe_lt_coe.mp (show ((min sk1 sk2 : I) : ℝ) < (_ + 2 * _) / 3 by linarith),
     Subtype.coe_lt_coe.mp (show (_ + 2 * _) / 3 < ((max sk1 sk2 : I) : ℝ) by linarith)⟩
  have hu₁_ne_u₂ : u₁ ≠ u₂ := fun h ↦ by
    have := congrArg Subtype.val h; change (2 * _ + _) / 3 = (_ + 2 * _) / 3 at this; linarith
  have hq : ∃ q₁ q₂ : ℙ ℝ (Fin 3 → ℝ),
      q₁ ∈ R.Φ '' J ∩ (R.eL ek.castSucc).val ∧ q₂ ∈ R.Φ '' J ∩ (R.eL ek.castSucc).val ∧
      q₁ ≠ q₂ ∧ ∀ M ∈ 𝒜, R.Φ (S.evtVert t_ij) ∈ M → q₁ ∉ M ∧ q₂ ∉ M := by
    refine ⟨R.Φ (R.C.arc ek u₁), R.Φ (R.C.arc ek u₂),
      ⟨⟨_, Or.inl (Or.inr (hr₂ ▸ ⟨u₁, ⟨hu₁_Ioo.1.le, hu₁_Ioo.2.le⟩, rfl⟩)), rfl⟩,
       ((R.Φ_arc_char ek _).mp ⟨u₁, hIcc_k ⟨hu₁_Ioo.1.le, hu₁_Ioo.2.le⟩, rfl⟩).2⟩,
      ⟨⟨_, Or.inl (Or.inr (hr₂ ▸ ⟨u₂, ⟨hu₂_Ioo.1.le, hu₂_Ioo.2.le⟩, rfl⟩)), rfl⟩,
       ((R.Φ_arc_char ek _).mp ⟨u₂, hIcc_k ⟨hu₂_Ioo.1.le, hu₂_Ioo.2.le⟩, rfl⟩).2⟩,
      ?_, ?_⟩
    · intro hEq
      have hz1 := R.C.arc_interior ek u₁ (hIcc_k ⟨hu₁_Ioo.1.le, hu₁_Ioo.2.le⟩)
      have hz2 := R.C.arc_interior ek u₂ (hIcc_k ⟨hu₂_Ioo.1.le, hu₂_Ioo.2.le⟩)
      exact hu₁_ne_u₂ (R.C.arc_injective ek (R.Φ_bij_inside.injOn hz1 hz2 hEq))
    · intro M hM hvM
      have hM_not : ∀ u ∈ Ioo (min sk1 sk2) (max sk1 sk2), R.Φ (R.C.arc ek u) ∉ M := by
        intro u hu hmem
        let a : Fin (n + 1) := R.eL.symm ⟨M, hM⟩
        have hMa : (R.eL a).val = M := congrArg Subtype.val (R.eL.apply_symm_apply ⟨M, hM⟩)
        revert hMa
        refine Fin.lastCases (fun hMa ↦ ?_) (fun m hMa ↦ ?_) a
        · exact R.Φ_bij_inside.mapsTo (R.C.arc_interior ek u (hIcc_k ⟨hu.1.le, hu.2.le⟩))
            (by rwa [← hMa, R.eL_last] at hmem)
        · have hm_ne_ek : m ≠ ek := fun h ↦ hv_notBase (by rwa [← h, hMa])
          have hz_arc : R.C.arc ek u ∈ R.C.arc m '' Ioo (0 : I) 1 :=
            (R.Φ_arc_char m _).mpr ⟨R.C.arc_interior ek u (hIcc_k ⟨hu.1.le, hu.2.le⟩),
              hMa.symm ▸ hmem⟩
          exact disjoint_left.mp (hmiss_k m hm_ne_ek) ⟨u, hu, rfl⟩ hz_arc
      exact ⟨hM_not u₁ hu₁_Ioo, hM_not u₂ hu₂_Ioo⟩
  exact ⟨R.Φ '' jordanInside J, (isApexTriangle_of_jordanTriangle R hJ hJ_sub hmiss
    (R.eL ek.castSucc).property hv_mem hmult2 hv_notBase hv_in_J hfr_sub hq).1⟩

end BottomAndInteriorTriangles

end PaperLib.LineArrangement

end
