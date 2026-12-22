/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2ePart4
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.DiscDrawing
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2c
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2d
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3a

/-!
Part 5 of the 5 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2e`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2ePart4`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM09
open Set Function Topology Metric Graph PaperLib.GraphMinor PaperLib.GraphMinor.Surface
    PaperLib.GraphMinor.GM06 PaperLib.GraphMinor.GM11
universe u v
variable {α : Type u} {β : Type v}
noncomputable section

/-- If angles increase along an orbit list of `Ω` and span less than one turn, then a clockwise
triple of `Ω` has increasing angles within one turn. -/
theorem exists_angles_of_isClockwise3 {Ω : CyclicPerm α} {L : List α}
    (hL : Ω.IsOrbitList L) {θ : α → ℝ} (hθ : IsValidAngle L θ) {X : Type*} {f : ℝ → X}
    (hf : ∀ t, f (t + 2 * Real.pi) = f t) {T : α → Set X} (hT : ∀ v ∈ Ω.bar, f (θ v) ∈ T v)
    {v₁ v₂ v₃ : α} (hcw : Ω.IsClockwise3 v₁ v₂ v₃) :
    ∃ t₁ t₂ t₃ : ℝ, t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₁ + 2 * Real.pi ∧
      f t₁ ∈ T v₁ ∧ f t₂ ∈ T v₂ ∧ f t₃ ∈ T v₃ := by
  obtain ⟨h12, h13, h23, hv₁, hv₂, hv₃, _⟩ := Ω.isClockwise3_iff.mp hcw
  have hv₁L : v₁ ∈ L := by rwa [← hL.2.2.1] at hv₁
  have hv₂L : v₂ ∈ L := by rwa [← hL.2.2.1] at hv₂
  have hv₃L : v₃ ∈ L := by rwa [← hL.2.2.1] at hv₃
  obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hv₁L
  obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hv₂L
  obtain ⟨i₃, hi₃, rfl⟩ := List.mem_iff_getElem.mp hv₃L
  have hne12 : i₁ ≠ i₂ := fun h => h12 (by subst h; rfl)
  have hne13 : i₁ ≠ i₃ := fun h => h13 (by subst h; rfl)
  have hne23 : i₂ ≠ i₃ := fun h => h23 (by subst h; rfl)
  have h_in' : L[i₂]'hi₂ ∈ Ω.interval (L[i₁]'hi₁) (L[i₃]'hi₃) :=
    ⟨⟨hv₂, by simp [h12.symm, h23]⟩, hcw⟩
  have hnot_132 : ¬ (i₁ < i₃ ∧ i₃ < i₂) := by
    rintro ⟨h_a, h_b⟩
    have h_in := Ω.isOrbitList_mem_interval_of_lt hL h_a h_b hi₂
    exact disjoint_left.mp (Ω.disjoint_interval_swap (L[i₁]'hi₁) (L[i₂]'hi₂))
      h_in (Ω.mem_interval_rotate_left h_in')
  have hnot_321 : ¬ (i₃ < i₂ ∧ i₂ < i₁) := by
    rintro ⟨h_a, h_b⟩
    have h_in := Ω.isOrbitList_mem_interval_of_lt hL h_a h_b hi₁
    exact disjoint_left.mp (Ω.disjoint_interval_swap (L[i₃]'hi₃) (L[i₁]'hi₁))
      h_in h_in'
  have hnot_213 : ¬ (i₂ < i₁ ∧ i₁ < i₃) := by
    rintro ⟨h_a, h_b⟩
    have h_in := Ω.isOrbitList_mem_interval_of_lt hL h_a h_b hi₃
    exact disjoint_left.mp (Ω.disjoint_interval_swap (L[i₂]'hi₂) (L[i₃]'hi₃))
      h_in (Ω.mem_interval_rotate_right h_in')
  have hcases : (i₁ < i₂ ∧ i₂ < i₃) ∨ (i₂ < i₃ ∧ i₃ < i₁) ∨ (i₃ < i₁ ∧ i₁ < i₂) := by
    omega
  have hθ_ge : ∀ i (hi : i < L.length), θ (L[0]'(by omega)) ≤ θ (L[i]'hi) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact le_rfl
    · exact le_of_lt (hθ.1 0 i (by omega) hi hpos)
  have hφ_mem : ∀ i (hi : i < L.length), f (θ (L[i]'hi)) ∈ T (L[i]'hi) := fun i hi =>
    hT _ (by rw [← hL.2.2.1]; exact List.getElem_mem hi)
  rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine ⟨θ (L[i₁]'hi₁), θ (L[i₂]'hi₂), θ (L[i₃]'hi₃),
      hθ.1 i₁ i₂ hi₁ hi₂ ha, hθ.1 i₂ i₃ hi₂ hi₃ hb, ?_,
      hφ_mem i₁ hi₁, hφ_mem i₂ hi₂, hφ_mem i₃ hi₃⟩
    linarith [hθ_ge i₁ hi₁, hθ.2 i₃ hi₃]
  · refine ⟨θ (L[i₁]'hi₁), θ (L[i₂]'hi₂) + 2 * Real.pi, θ (L[i₃]'hi₃) + 2 * Real.pi,
      by linarith [hθ.2 i₁ hi₁, hθ_ge i₂ hi₂],
      by linarith [hθ.1 i₂ i₃ hi₂ hi₃ ha],
      by linarith [hθ.1 i₃ i₁ hi₃ hi₁ hb],
      hφ_mem i₁ hi₁, ?_, ?_⟩
    · rw [hf]; exact hφ_mem i₂ hi₂
    · rw [hf]; exact hφ_mem i₃ hi₃
  · refine ⟨θ (L[i₁]'hi₁), θ (L[i₂]'hi₂), θ (L[i₃]'hi₃) + 2 * Real.pi,
      hθ.1 i₁ i₂ hi₁ hi₂ hb,
      by linarith [hθ.2 i₂ hi₂, hθ_ge i₃ hi₃],
      by linarith [hθ.1 i₃ i₁ hi₃ hi₁ ha],
      hφ_mem i₁ hi₁, hφ_mem i₂ hi₂, ?_⟩
    rw [hf]; exact hφ_mem i₃ hi₃

/-- Transport a complex unit-disc drawing `(ν, Γ)` with valid boundary angles to `ClosedUnitDisc`,
proving `S.IsRuralSociety`. -/
theorem isRuralSociety_of_complex_disc_drawing (S : Society α β)
    {L : List α} (hL : S.Ω.IsOrbitList L) {θ : α → ℝ} (hθ : IsValidAngle L θ)
    {ν : α → ℂ} {Γ : GraphDrawing S.G ℂ}
    (hν_inj : InjOn ν V(S.G))
    (hν_bar : ∀ v ∈ S.Ω.bar, ν v = (Circle.exp (θ v) : ℂ))
    (hU_ball : Γ.drawing.U ⊆ Metric.closedBall (0 : ℂ) 1)
    (hU_sph : Γ.drawing.U ∩ Metric.sphere (0 : ℂ) 1 = ν '' S.Ω.bar)
    (hν_eq : ∀ v : V(S.G), (Γ.iso.vertexEquiv v).val = ν v.val) :
    S.IsRuralSociety := by
  let Ω₀ : CyclicPerm α := {
    bar := ∅
    toFun := id
    finite_bar := finite_empty
    bijOn := bijOn_empty id
    single_orbit := fun _ hx => hx.elim
  }
  refine ⟨Ω₀, empty_subset _, rfl, ?_⟩
  obtain ⟨Γ_E, hU_E, _, hν_E⟩ :=
    GraphDrawing.transport Γ
      ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset Γ.drawing.isClosed_U hU_ball)
      hν_eq complexPlane.continuous complexPlane.injective.injOn
  have hdisc : IsClosedDisc ClosedUnitDisc := ⟨Homeomorph.refl ClosedUnitDisc⟩
  have hvertex_eq : ∀ v (hv : v ∈ V(S.G)),
      graphDrawingVertexSet Γ_E v = {complexPlane (ν v)} := by
    intro v hv
    ext x
    simp only [graphDrawingVertexSet, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨hv', hx⟩ => hx.symm.trans (hν_E ⟨v, hv'⟩),
      fun hx => ⟨hv, (hν_E ⟨v, hv⟩).trans hx.symm⟩⟩
  have hbd_iff : ∀ v ∈ V(S.G),
      (graphDrawingVertexSet Γ_E v ⊆ subBd ClosedUnitDisc ↔ v ∈ S.Ω.bar) := by
    intro v hv
    rw [hvertex_eq v hv, singleton_subset_iff, subBd_closedUnitDisc_eq_unitCircle,
      UnitCircle, mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
      ← mem_sphere_zero_iff_norm]
    have hvU : ν v ∈ Γ.drawing.U := by
      rw [← hν_eq ⟨v, hv⟩]
      exact Γ.drawing.V_subset_U (Γ.iso.vertexEquiv ⟨v, hv⟩).property
    constructor
    · intro hvS
      have h_in : ν v ∈ ν '' S.Ω.bar := hU_sph ▸ ⟨hvU, hvS⟩
      obtain ⟨w, hw_bar, hw_eq⟩ := h_in
      have heq : w = v := hν_inj (S.bar_subset hw_bar) hv hw_eq
      exact heq ▸ hw_bar
    · intro hv_bar
      have h_in : ν v ∈ Γ.drawing.U ∩ Metric.sphere (0 : ℂ) 1 :=
        hU_sph.symm ▸ ⟨v, hv_bar, rfl⟩
      exact h_in.2
  refine ⟨Γ_E, ClosedUnitDisc, ∅, hdisc, empty_subset _, ?_, hbd_iff, ?_,
    ⟨circleHomeomorphSubBdClosedUnitDisc, isClockwiseDiscHomeo_closedUnitDisc, ?_⟩,
        Or.inl ⟨rfl, rfl⟩⟩
  · rw [interior_empty, sdiff_empty, hU_E]
    rintro x ⟨z, hz, rfl⟩
    have hz_ball := hU_ball hz
    rw [mem_closedBall_zero_iff] at hz_ball
    change complexPlane z ∈ Metric.closedBall (0 : EuclideanPlane) 1
    rwa [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
  · intro v hv
    rw [hvertex_eq v hv, singleton_subset_iff]
    simp [subBd, Ω₀]
  · refine ⟨fun v hv_bar => (hbd_iff v (S.bar_subset hv_bar)).mpr hv_bar, ?_⟩
    intro v₁ v₂ v₃ hcw
    refine exists_angles_of_isClockwise3 hL hθ (T := graphDrawingVertexSet Γ_E)
      (f := fun t => (circleHomeomorphSubBdClosedUnitDisc (Circle.exp t)).val)
      (fun t => by simp only [circle_exp_add_two_pi]) (fun v h_bar => ?_) hcw
    rw [hvertex_eq _ (S.bar_subset h_bar), mem_singleton_iff, hν_bar _ h_bar]
    rfl

open Classical in
/-- **Graph Minors IX, (2.4)** (pages 45–46):
"Let $(G, \Omega)$ be a 3-connected society with no cross or tripod. Then $(G, \Omega)$ is
rural." -/
theorem theorem_2_4_proof (S : Society α β)
    (hconn : S.IsKConnected 3)
    (hnocross : ¬ ∃ Q₁ Q₂ : Graph α β, S.IsCross Q₁ Q₂)
    (hnotripod : ¬ ∃ T₁ T₂ T₃ : Graph α β, S.IsTripod T₁ T₂ T₃) :
    S.IsRuralSociety := by
  obtain ⟨S₀, hred⟩ := exists_isSimpleReduction S hconn hnocross hnotripod
  rcases S.Ω.bar.eq_empty_or_nonempty with hbar_empty | ⟨w₀, hw₀⟩
  · have hbar₀_empty : S₀.Ω.bar = ∅ := by rw [hred.2.2.1, hbar_empty]
    have hV₀_empty : V(S₀.G) = ∅ := by
      by_contra hne
      obtain ⟨v, hv⟩ := Set.ne_empty_iff_nonempty.mp hne
      let G₁ := S₀.G.induce ∅
      let G₂ := S₀.G
      have hsep : IsGraphSeparation S₀.G G₁ G₂ := by
        refine ⟨S₀.G.induce_le (empty_subset _), le_rfl, ?_, ?_, ?_⟩
        · simp [G₁, G₂]
        · have hE₁ : E(G₁) = ∅ := by
            ext e
            simp only [G₁, edgeSet_induce, mem_ofPred_eq, mem_empty_iff_false, iff_false]
            rintro ⟨x, _, _, hx, _⟩
            exact hx
          rw [hE₁, empty_union]
        · have hE₁ : E(G₁) = ∅ := by
            ext e
            simp only [G₁, edgeSet_induce, mem_ofPred_eq, mem_empty_iff_false, iff_false]
            rintro ⟨x, _, _, hx, _⟩
            exact hx
          rw [hE₁]
          exact disjoint_bot_left
      have hsep_S : S₀.IsKSeparation 0 G₂ G₁ := by
        refine ⟨⟨IsGraphSeparation.symm hsep, ?_⟩, ?_, ?_⟩
        · rw [hbar₀_empty]; exact empty_subset _
        · simp [G₁, G₂]
        · intro heq
          have hv₁ : v ∈ V(G₁) := heq.symm ▸ hv
          exact hv₁
      exact hred.2.2.2.1 0 (by omega) G₂ G₁ hsep_S
    have hV_empty : V(S.G) = ∅ := hred.2.1.symm.trans hV₀_empty
    have hE_empty : E(S.G) = ∅ := by
      ext e
      simp only [mem_empty_iff_false, iff_false]
      intro he
      obtain ⟨u, _, hlink⟩ := exists_isLink_of_mem_edgeSet he
      have hu : u ∈ V(S.G) := hlink.left_mem
      rw [hV_empty] at hu
      exact hu
    let Ω₀ : CyclicPerm α := {
      bar := ∅
      toFun := id
      finite_bar := finite_empty
      bijOn := bijOn_empty id
      single_orbit := fun _ hx => hx.elim
    }
    refine ⟨Ω₀, empty_subset _, rfl, ?_⟩
    have hinj₀ : InjOn (fun _ : α => (0 : EuclideanPlane)) V(S.G) := by
      rw [hV_empty]; exact injOn_empty _
    obtain ⟨Γ, hU_eq, _⟩ := GraphDrawing.of_edgeless S.finite_V hE_empty hinj₀
    have hU_empty : Γ.drawing.U = ∅ := by rw [hU_eq, hV_empty, image_empty]
    have hdisc : IsClosedDisc ClosedUnitDisc := ⟨Homeomorph.refl ClosedUnitDisc⟩
    refine ⟨Γ, ClosedUnitDisc, ∅, hdisc, empty_subset _, ?_, ?_, ?_,
      ⟨circleHomeomorphSubBdClosedUnitDisc, isClockwiseDiscHomeo_closedUnitDisc, ?_⟩,
          Or.inl ⟨rfl, rfl⟩⟩
    · rw [hU_empty]; exact empty_subset _
    · intro v hv; rw [hV_empty] at hv; exact hv.elim
    · intro v hv; rw [hV_empty] at hv; exact hv.elim
    · refine ⟨fun v hv => (hbar_empty ▸ hv).elim, fun v₁ _ _ hcw => ?_⟩
      have hv₁ : v₁ ∈ S.Ω.bar := (S.Ω.isClockwise3_iff.mp hcw).2.2.2.1
      rw [hbar_empty] at hv₁
      exact hv₁.elim
  · obtain ⟨L, hL⟩ := S.Ω.exists_isOrbitList_of_mem hw₀
    obtain ⟨θ, hθ⟩ := hL.exists_isValidAngle
    obtain ⟨ν, Γ, hν_inj, hν_bar, hU_ball, hU_sph, hν_eq⟩ :=
      exists_disc_drawing_of_isSimpleReduction E(S₀.G).ncard S₀ S hred rfl L hL θ hθ
    exact isRuralSociety_of_complex_disc_drawing S hL hθ hν_inj hν_bar hU_ball hU_sph hν_eq

/-- Dot-notation alias for `theorem_2_4_proof`. -/
theorem Society.theorem_2_4_proof (S : Society α β)
    (hconn : S.IsKConnected 3)
    (hnocross : ¬ ∃ Q₁ Q₂ : Graph α β, S.IsCross Q₁ Q₂)
    (hnotripod : ¬ ∃ T₁ T₂ T₃ : Graph α β, S.IsTripod T₁ T₂ T₃) :
    S.IsRuralSociety :=
  PaperLib.GraphMinor.GM09.theorem_2_4_proof S hconn hnocross hnotripod

end

end PaperLib.GraphMinor.GM09
