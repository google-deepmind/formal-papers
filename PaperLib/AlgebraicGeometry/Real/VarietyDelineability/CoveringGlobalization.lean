module

public import PaperLib.AlgebraicGeometry.Real.VarietyDelineability.AnalyticOrder
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import TauCeti.Analysis.Analytic.Submanifold.Basic

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Covering-Space Globalization of Analytic Variety Delineability

Topological globalization of local analytic variety delineability over simply connected real
analytic submanifolds:

1. Every real analytic submanifold `S ⊆ ℝ^d` is locally path-connected
   (`PaperLib.AlgebraicGeometry.locallyPathConnectedSpace_of_isAnalyticSubmanifold`), via the
   convex open balls pulled back through real analytic submanifold charts.
2. If a polynomial system `F : Fin t → MvPolynomial (Fin d ⊕ Fin t) ℝ` is locally analytic
   variety delineable on a simply connected real analytic submanifold `S ⊆ ℝ^d`, then the
   projection from its real zero locus over `S` to `S` is a covering map, and unique global
   lifting of the identity map yields global `IsAnalyticVarietyDelineable dim F S`
   (`PaperLib.AlgebraicGeometry.isAnalyticVarietyDelineable_of_locally_delineable`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.AlgebraicGeometry.locallyPathConnectedSpace_of_isAnalyticSubmanifold`
- `PaperLib.AlgebraicGeometry.isAnalyticVarietyDelineable_of_locally_delineable`

## References

* James H. Davenport, Matthew England, Scott McCallum, Ali K. Uncu, *Iterated Resultants and
  Rational Functions in Real Quantifier Elimination*, arXiv:2312.16210 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open AlgebraicGeometry Filter Function Set Topology

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Local Path-Connectedness of Real Analytic Submanifolds -/

/-- Every real analytic submanifold `S ⊆ ℝ^d` is locally path-connected. -/
theorem locallyPathConnectedSpace_of_isAnalyticSubmanifold {d dim : ℕ}
    {S : Set (Fin d → ℝ)} (hS : TauCeti.IsAnalyticSubmanifold dim S) :
    LocallyPathConnectedSpace S := by
  classical
  refine LocallyPathConnectedSpace.of_bases
    (p := fun (x : S) (U : Set S) ↦ U ∈ 𝓝 x ∧ IsPathConnected U)
    (s := fun _ U ↦ U) (fun x ↦ ?_) (fun _ _ h ↦ h.2)
  rw [Filter.hasBasis_iff]
  intro N
  constructor
  · intro hN
    obtain ⟨U₀, hU₀_sub, hU₀_open, hxU₀⟩ := mem_nhds_iff.1 hN
    obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.1 hU₀_open
    have hxV : x.val ∈ V := by
      have : x ∈ Subtype.val ⁻¹' V := hV_eq.symm ▸ hxU₀
      exact this
    obtain ⟨e, hxe, he⟩ := hS.exists_isAnalyticChart x.val x.property
    let u₀ : Fin dim → ℝ := TauCeti.firstCoords ℝ d dim (e x.val)
    let W : Set (Fin dim → ℝ) :=
      TauCeti.firstCoords ℝ dim d ⁻¹' (e.target ∩ e.symm ⁻¹' (e.source ∩ V))
    have hW_open : IsOpen W :=
      (e.continuousOn_symm.isOpen_inter_preimage e.open_target
        (e.open_source.inter hV_open)).preimage (TauCeti.firstCoords ℝ dim d).continuous
    have hu₀_W : u₀ ∈ W := by
      have hfc : TauCeti.firstCoords ℝ dim d u₀ = e x.val :=
        he.firstCoords_firstCoords_apply hxe x.property
      refine ⟨?_, ?_, ?_⟩
      · rw [hfc]; exact e.map_source hxe
      · rw [hfc, e.left_inv hxe]; exact hxe
      · rw [hfc, e.left_inv hxe]; exact hxV
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hW_open u₀ hu₀_W
    let B : Set (Fin dim → ℝ) := Metric.ball u₀ r
    let U : Set S := {z : S | z.val ∈ e.source ∧ TauCeti.firstCoords ℝ d dim (e z.val) ∈ B}
    have hU_open : IsOpen U := by
      rw [isOpen_induced_iff]
      refine ⟨e.source ∩ e ⁻¹' (TauCeti.firstCoords ℝ d dim ⁻¹' B),
        e.continuousOn.isOpen_inter_preimage e.open_source
          (Metric.isOpen_ball.preimage (TauCeti.firstCoords ℝ d dim).continuous), rfl⟩
    have hxU : x ∈ U := ⟨hxe, Metric.mem_ball_self hr_pos⟩
    have hU_sub : U ⊆ N := by
      intro z hz
      have hz_W : TauCeti.firstCoords ℝ d dim (e z.val) ∈ W := hr_sub hz.2
      have hsymm : e.symm (TauCeti.firstCoords ℝ dim d (TauCeti.firstCoords ℝ d dim (e z.val))) =
          z.val := he.symm_firstCoords_firstCoords_apply hz.1 z.property
      have hzV : z.val ∈ V := by
        rw [← hsymm]
        exact hz_W.2.2
      exact hU₀_sub (hV_eq ▸ hzV)
    have hU_mem : ∀ u ∈ B, e.symm (TauCeti.firstCoords ℝ dim d u) ∈ S := by
      intro u hu
      have huW := hr_sub hu
      rw [he.mem_iff huW.2.1]
      intro i hi
      rw [e.right_inv huW.1, TauCeti.firstCoords_apply_of_le _ hi]
    let φ : (Fin dim → ℝ) → S := fun u ↦
      if h : e.symm (TauCeti.firstCoords ℝ dim d u) ∈ S then
        ⟨e.symm (TauCeti.firstCoords ℝ dim d u), h⟩
      else x
    have hφ_cont : ContinuousOn φ B := by
      rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
      change Continuous (fun u : B ↦ (φ u.val).val)
      have hval : (fun u : B ↦ (φ u.val).val) = fun u : B ↦
          e.symm (TauCeti.firstCoords ℝ dim d u.val) := by
        funext u
        simp only [φ, hU_mem u.val u.property, ↓reduceDIte]
      rw [hval]
      have hmaps : MapsTo (TauCeti.firstCoords ℝ dim d) B e.target := fun u hu ↦ (hr_sub hu).1
      exact (e.continuousOn_symm.comp (TauCeti.firstCoords ℝ dim d).continuous.continuousOn
        hmaps).domRestrict
    have hφ_img : φ '' B = U := by
      ext z
      constructor
      · rintro ⟨u, huB, rfl⟩
        have huW := hr_sub huB
        simp only [φ, hU_mem u huB, ↓reduceDIte]
        refine ⟨huW.2.1, ?_⟩
        rw [e.right_inv huW.1, TauCeti.firstCoords_firstCoords_of_le hS.le]
        exact huB
      · intro hz
        refine ⟨TauCeti.firstCoords ℝ d dim (e z.val), hz.2, ?_⟩
        apply Subtype.ext
        simp only [φ, hU_mem _ hz.2, ↓reduceDIte]
        exact he.symm_firstCoords_firstCoords_apply hz.1 z.property
    have hB_pc : IsPathConnected B :=
      (convex_ball u₀ r).isPathConnected ⟨u₀, Metric.mem_ball_self hr_pos⟩
    have hU_pc : IsPathConnected U := by
      rw [← hφ_img]
      exact hB_pc.image' hφ_cont
    exact ⟨U, ⟨hU_open.mem_nhds hxU, hU_pc⟩, hU_sub⟩
  · rintro ⟨U, ⟨hU_nhds, _⟩, hUN⟩
    exact Filter.mem_of_superset hU_nhds hUN

/-! ### 2. Covering-Space Globalization of Local Analytic Variety Delineability -/

private abbrev RealZeroLocus {d t : ℕ} (F : Fin t → MvPolynomial (Fin d ⊕ Fin t) ℝ)
    (S : Set (Fin d → ℝ)) : Type :=
  {p : S × (Fin t → ℝ) // ∀ l : Fin t, MvPolynomial.eval (Sum.elim p.1.val p.2) (F l) = 0}

private def zeroLocusProj {d t : ℕ} {F : Fin t → MvPolynomial (Fin d ⊕ Fin t) ℝ}
    {S : Set (Fin d → ℝ)} : RealZeroLocus F S → S :=
  fun p ↦ p.val.1

private lemma exists_pairwise_disjoint_balls {k t : ℕ} (y : Fin k → Fin t → ℝ)
    (hdisj : ∀ i j, i ≠ j → y i ≠ y j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i j, i ≠ j → Disjoint (Metric.ball (y i) ε) (Metric.ball (y j) ε) := by
  let δ : Fin k × Fin k → ℝ := fun p ↦ if p.1 ≠ p.2 then dist (y p.1) (y p.2) / 2 else 1
  have hδ_pos : ∀ p : Fin k × Fin k, 0 < δ p := fun p ↦ by
    dsimp only [δ]
    split_ifs with h
    · exact half_pos (dist_pos.2 (hdisj p.1 p.2 h))
    · exact one_pos
  let vals : Finset ℝ := insert 1 (Finset.univ.image δ)
  let ε : ℝ := vals.min' (Finset.insert_nonempty _ _)
  have hε_pos : 0 < ε := by
    rw [Finset.lt_min'_iff]
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv'
    · exact one_pos
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hv'
      exact hδ_pos p
  refine ⟨ε, hε_pos, fun i j hij ↦ Set.disjoint_left.2 fun z hzi hzj ↦ ?_⟩
  have hle : ε ≤ dist (y i) (y j) / 2 := by
    have hmem : δ (i, j) ∈ vals :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ (Finset.mem_univ _))
    have hmin := Finset.min'_le vals _ hmem
    simpa only [δ, hij, ne_eq, not_false_eq_true, ↓reduceIte] using hmin
  rw [Metric.mem_ball] at hzi hzj
  have htri : dist (y i) (y j) ≤ dist (y i) z + dist z (y j) := dist_triangle _ _ _
  rw [dist_comm (y i) z] at htri
  linarith

private lemma exists_shrunk_delineation_nhds {d t dim : ℕ}
    {S : Set (Fin d → ℝ)}
    {x₀ : S} {U : Set (Fin d → ℝ)} (hU_open : IsOpen U) (hx₀U : x₀.val ∈ U)
    {k : ℕ} {θ : Fin k → (Fin d → ℝ) → (Fin t → ℝ)}
    (hθ_an : ∀ j, TauCeti.AnalyticOnSubmanifold dim (θ j) (S ∩ U))
    (hθ_disj : ∀ i j, i ≠ j → ∀ x ∈ S ∩ U, θ i x ≠ θ j x) :
    ∃ (U' : Set (Fin d → ℝ)) (ε : ℝ),
      IsOpen U' ∧ x₀.val ∈ U' ∧ U' ⊆ U ∧ 0 < ε ∧
      (∀ i j, i ≠ j → Disjoint (Metric.ball (θ i x₀.val) ε) (Metric.ball (θ j x₀.val) ε)) ∧
      (∀ x ∈ S ∩ U', ∀ j : Fin k, θ j x ∈ Metric.ball (θ j x₀.val) ε) := by
  obtain ⟨ε, hε_pos, hε_disj⟩ :=
    exists_pairwise_disjoint_balls (fun j ↦ θ j x₀.val)
        (fun i j hij ↦ hθ_disj i j hij x₀.val ⟨x₀.property,
      hx₀U⟩)
  have hopen_j : ∀ j : Fin k, ∃ V : Set (Fin d → ℝ),
      IsOpen V ∧ x₀.val ∈ V ∧ ∀ x ∈ S ∩ U ∩ V, θ j x ∈ Metric.ball (θ j x₀.val) ε := by
    intro j
    have hcont : ContinuousWithinAt (θ j) (S ∩ U) x₀.val :=
      (hθ_an j).continuousOn x₀.val ⟨x₀.property, hx₀U⟩
    have hmem : θ j ⁻¹' Metric.ball (θ j x₀.val) ε ∈ 𝓝[S ∩ U] x₀.val :=
      hcont.preimage_mem_nhdsWithin (Metric.ball_mem_nhds _ hε_pos)
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hmem
    obtain ⟨W, hW_nhds, hW_sub⟩ := hmem
    obtain ⟨V, hV_sub, hV_open, hx₀V⟩ := mem_nhds_iff.1 hW_nhds
    exact ⟨V, hV_open, hx₀V, fun x hx ↦ hW_sub ⟨hV_sub hx.2, hx.1⟩⟩
  choose V hV_open hx₀V hV_ball using hopen_j
  let U' : Set (Fin d → ℝ) := U ∩ ⋂ j : Fin k, V j
  refine ⟨U', ε, hU_open.inter (isOpen_iInter_of_finite hV_open),
    ⟨hx₀U, Set.mem_iInter.2 hx₀V⟩, Set.inter_subset_left, hε_pos, hε_disj, ?_⟩
  intro x ⟨hxS, hxU, hxV⟩ j
  exact hV_ball j x ⟨⟨hxS, hxU⟩, Set.mem_iInter.1 hxV j⟩

private lemma isCoveringMap_zeroLocusProj {d t dim : ℕ}
    {F : Fin t → MvPolynomial (Fin d ⊕ Fin t) ℝ} {S : Set (Fin d → ℝ)}
    (hloc : ∀ x₀ ∈ S, ∃ U : Set (Fin d → ℝ), IsOpen U ∧ x₀ ∈ U ∧
      IsAnalyticVarietyDelineable dim F (S ∩ U)) :
    IsCoveringMap (zeroLocusProj (F := F) (S := S)) := by
  classical
  intro x₀
  obtain ⟨U, hU_open, hx₀U, hdelin⟩ := hloc x₀.val x₀.property
  obtain ⟨k, θ, m, hθ_an, hθ_disj, hθ_zero, _, _⟩ := isAnalyticVarietyDelineable_iff.1 hdelin
  obtain ⟨U', ε, hU'_open, hx₀U', hU'_sub, hε_pos, hε_disj, hθ_ball⟩ :=
    exists_shrunk_delineation_nhds hU_open hx₀U hθ_an hθ_disj
  let W : Set S := Subtype.val ⁻¹' U'
  have hW_open : IsOpen W := hU'_open.preimage continuous_subtypeVal
  have hx₀W : x₀ ∈ W := hx₀U'
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · let : TopologicalSpace (Fin 0) := ⊥
    have : DiscreteTopology (Fin 0) := ⟨rfl⟩
    have hempty : zeroLocusProj (F := F) (S := S) ⁻¹' W = ∅ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hpW
      have hpU : p.val.1.val ∈ S ∩ U := ⟨p.val.1.property, hU'_sub hpW⟩
      obtain ⟨j, _⟩ := (hθ_zero p.val.1.val hpU p.val.2).1 p.property
      exact Fin.elim0 j
    exact (IsEvenlyCovered.of_preimage_eq_empty (I := Fin 0) (hW_open.mem_nhds hx₀W)
      hempty).to_isEvenlyCovered_preimage
  · let : TopologicalSpace (Fin k) := ⊥
    have : DiscreteTopology (Fin k) := ⟨rfl⟩
    let j₀ : Fin k := ⟨0, hk_pos⟩
    let p₀ : RealZeroLocus F S :=
      ⟨(x₀, θ j₀ x₀.val), (hθ_zero x₀.val ⟨x₀.property, hx₀U⟩ (θ j₀ x₀.val)).2 ⟨j₀, rfl⟩⟩
    have hex_j : ∀ p : RealZeroLocus F S, p.val.1 ∈ W →
        ∃ j : Fin k, θ j p.val.1.val = p.val.2 := fun p hpW ↦
      (hθ_zero p.val.1.val ⟨p.val.1.property, hU'_sub hpW⟩ p.val.2).1 p.property
    let sheetIdx : RealZeroLocus F S → Fin k := fun p ↦
      if hp : p.val.1 ∈ W then (hex_j p hp).choose else j₀
    have hsheet_eq : ∀ p : RealZeroLocus F S, p.val.1 ∈ W →
        θ (sheetIdx p) p.val.1.val = p.val.2 := by
      intro p hp
      simp only [sheetIdx, hp, ↓reduceDIte]
      exact (hex_j p hp).choose_spec
    have hsheet_unique : ∀ (p : RealZeroLocus F S) (hp : p.val.1 ∈ W) (j : Fin k),
        θ j p.val.1.val = p.val.2 → sheetIdx p = j := by
      intro p hp j hj
      by_contra hne
      exact hθ_disj _ _ hne p.val.1.val ⟨p.val.1.property, hU'_sub hp⟩
          ((hsheet_eq p hp).trans hj.symm)
    have hsheet_ball_iff : ∀ (p : RealZeroLocus F S) (_hp : p.val.1 ∈ W) (j : Fin k),
        sheetIdx p = j ↔ p.val.2 ∈ Metric.ball (θ j x₀.val) ε := by
      intro p hp j
      constructor
      · rintro rfl
        rw [← hsheet_eq p hp]
        exact hθ_ball p.val.1.val ⟨p.val.1.property, hp⟩ (sheetIdx p)
      · intro hball
        by_contra hne
        have hball' : p.val.2 ∈ Metric.ball (θ (sheetIdx p) x₀.val) ε := by
          rw [← hsheet_eq p hp]
          exact hθ_ball p.val.1.val ⟨p.val.1.property, hp⟩ (sheetIdx p)
        exact Set.disjoint_left.1 (hε_disj _ _ hne) hball' hball
    let invF : S × Fin k → RealZeroLocus F S := fun q ↦
      if hq : q.1 ∈ W then
        ⟨(q.1, θ q.2 q.1.val), (hθ_zero q.1.val ⟨q.1.property, hU'_sub hq⟩
            (θ q.2 q.1.val)).2 ⟨q.2, rfl⟩⟩
      else p₀
    let triv : Bundle.Trivialization (Fin k) (zeroLocusProj (F := F) (S := S)) :=
      { toFun := fun p ↦ (p.val.1, sheetIdx p)
        invFun := invF
        source := zeroLocusProj ⁻¹' W
        target := W ×ˢ Set.univ
        map_source' := fun p hp ↦ ⟨hp, Set.mem_univ _⟩
        map_target' := fun q hq ↦ by
          change (invF q).val.1 ∈ W
          simp only [invF, hq.1, ↓reduceDIte]
        left_inv' := fun p hp ↦ by
          have hp' : p.val.1 ∈ W := hp
          apply Subtype.ext
          apply Prod.ext
          · simp only [invF, hp', ↓reduceDIte]
          · simp only [invF, hp', ↓reduceDIte]
            exact hsheet_eq p hp'
        right_inv' := fun q hq ↦ by
          apply Prod.ext
          · simp only [invF, hq.1, ↓reduceDIte]
          · simp only [invF, hq.1, ↓reduceDIte]
            exact hsheet_unique _ hq.1 q.2 rfl
        open_source := hW_open.preimage (continuous_fst.comp continuous_subtypeVal)
        open_target := hW_open.prod isOpen_univ
        continuousOn_toFun := by
          rw [continuousOn_iff_continuous_domRestrict]
          refine Continuous.prodMk ?_ ?_
          · exact (continuous_fst.comp continuous_subtypeVal).comp continuous_subtypeVal
          · rw [continuous_discrete_rng]
            intro j
            have hpre : (fun p : (zeroLocusProj (F := F) (S := S) ⁻¹' W) ↦ sheetIdx p.val) ⁻¹' {j} =
                (fun p : (zeroLocusProj (F := F) (S := S) ⁻¹' W) ↦ p.val.val.2) ⁻¹'
                  Metric.ball (θ j x₀.val) ε := by
              ext ⟨p, hp⟩
              simp only [Set.mem_preimage, Set.mem_singleton_iff]
              exact hsheet_ball_iff p hp j
            rw [hpre]
            exact Metric.isOpen_ball.preimage
              ((continuous_snd.comp continuous_subtypeVal).comp continuous_subtypeVal)
        continuousOn_invFun := by
          rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
          change Continuous (fun q : (W ×ˢ (Set.univ : Set (Fin k))) ↦ (invF q.val).val)
          have hval : (fun q : (W ×ˢ (Set.univ : Set (Fin k))) ↦ (invF q.val).val) =
              fun q ↦ (q.val.1, θ q.val.2 q.val.1.val) := by
            funext ⟨q, hq⟩
            simp only [invF, hq.1, ↓reduceDIte]
          rw [hval]
          refine Continuous.prodMk (continuous_fst.comp continuous_subtypeVal) ?_
          rw [continuous_iff_continuousAt]
          rintro ⟨⟨x, j⟩, hxW, _⟩
          have hcont_j : ContinuousWithinAt (θ j) (S ∩ U) x.val :=
            (hθ_an j).continuousOn x.val ⟨x.property, hU'_sub hxW⟩
          have hopen_j : IsOpen ({q : (W ×ˢ (Set.univ : Set (Fin k))) | q.val.2 = j}) :=
            (isOpen_discrete {j}).preimage (continuous_snd.comp continuous_subtypeVal)
          have hcomp : ContinuousAt (fun q : (W ×ˢ (Set.univ : Set (Fin k))) ↦ θ j q.val.1.val)
              ⟨(x, j), hxW, trivial⟩ := by
            have htend : Tendsto (fun q : (W ×ˢ (Set.univ : Set (Fin k))) ↦ q.val.1.val)
                (𝓝 ⟨(x, j), hxW, trivial⟩) (𝓝[S ∩ U] x.val) := by
              rw [tendsto_nhdsWithin_iff]
              refine ⟨((continuous_subtypeVal.comp continuous_fst).comp
                continuous_subtypeVal).continuousAt,
                Filter.Eventually.of_forall fun q ↦ ⟨q.val.1.property, hU'_sub q.property.1⟩⟩
            exact hcont_j.tendsto.comp htend
          exact hcomp.congr (Filter.Eventually.mono (hopen_j.mem_nhds rfl) fun q hqj ↦ by
            dsimp only at hqj ⊢; rw [hqj])
        baseSet := W
        open_baseSet := hW_open
        source_eq := rfl
        target_eq := rfl
        proj_toFun := fun _ _ ↦ rfl }
    exact (IsEvenlyCovered.of_trivialization (t := triv) hx₀W).to_isEvenlyCovered_preimage

/-- **Covering-space globalization of analytic variety delineability**: if a polynomial system
`F : Fin t → MvPolynomial (Fin d ⊕ Fin t) ℝ` is locally analytic variety delineable at every point
of a simply connected `dim`-dimensional real analytic submanifold `S ⊆ ℝ^d`, then `F` is globally
analytic variety delineable over `S`. -/
theorem isAnalyticVarietyDelineable_of_locally_delineable {d t dim : ℕ}
    {F : Fin t → MvPolynomial (Fin d ⊕ Fin t) ℝ} {S : Set (Fin d → ℝ)}
    (hS : TauCeti.IsAnalyticSubmanifold dim S) (hS_sc : SimplyConnectedSpace S)
    (hloc : ∀ x₀ ∈ S, ∃ U : Set (Fin d → ℝ), IsOpen U ∧ x₀ ∈ U ∧
      IsAnalyticVarietyDelineable dim F (S ∩ U)) :
    IsAnalyticVarietyDelineable dim F S := by
  classical
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isAnalyticSubmanifold hS
  have cov : IsCoveringMap (zeroLocusProj (F := F) (S := S)) :=
    isCoveringMap_zeroLocusProj hloc
  obtain ⟨x_star_val, hx_star⟩ := hS.nonempty
  let x_star : S := ⟨x_star_val, hx_star⟩
  obtain ⟨U₀, hU₀_open, hx₀U₀, hdelin₀⟩ := hloc x_star.val x_star.property
  obtain ⟨k₀, θ₀, m₀, _, hθ₀_disj, hθ₀_zero, hm₀_pos, hm₀_mult⟩ :=
    isAnalyticVarietyDelineable_iff.1 hdelin₀
  let fib₀ : Fin k₀ → RealZeroLocus F S := fun j ↦
    ⟨(x_star, θ₀ j x_star.val),
      (hθ₀_zero x_star.val ⟨x_star.property, hx₀U₀⟩ (θ₀ j x_star.val)).2 ⟨j, rfl⟩⟩
  have hfib₀_proj : ∀ j : Fin k₀, zeroLocusProj (fib₀ j) = x_star := fun _ ↦ rfl
  have hfib₀_inj : Function.Injective fib₀ := by
    intro i j hij
    by_contra hne
    have hval : θ₀ i x_star.val = θ₀ j x_star.val :=
      congrArg (fun p : RealZeroLocus F S ↦ p.val.2) hij
    exact hθ₀_disj i j hne x_star.val ⟨x_star.property, hx₀U₀⟩ hval
  have hfib₀_surj : ∀ p : RealZeroLocus F S, zeroLocusProj p = x_star →
    ∃ j : Fin k₀, fib₀ j = p := by
    intro p hp
    obtain ⟨j, hj⟩ := (hθ₀_zero x_star.val ⟨x_star.property, hx₀U₀⟩ p.val.2).1 (hp ▸ p.property)
    exact ⟨j, Subtype.ext (Prod.ext hp.symm hj)⟩
  have hex_lift : ∀ j : Fin k₀,
      ∃ s : C(S, RealZeroLocus F S), s x_star = fib₀ j ∧ zeroLocusProj ∘ s = ContinuousMap.id S :=
    fun j ↦ (cov.existsUnique_continuousMap_lifts (ContinuousMap.id S) x_star (fib₀ j)
      (hfib₀_proj j)).exists
  choose s hs_base hs_proj using hex_lift
  have hs_proj_apply : ∀ (j : Fin k₀) (x : S), (s j x).val.1 = x :=
    fun j x ↦ congrFun (hs_proj j) x
  let Θ : Fin k₀ → (Fin d → ℝ) → (Fin t → ℝ) := fun j x ↦
    if hx : x ∈ S then (s j ⟨x, hx⟩).val.2 else 0
  have hΘ_local : ∀ (j : Fin k₀) (x₀ : S),
      ∃ (U'' : Set (Fin d → ℝ)) (k : ℕ) (θ : Fin k → (Fin d → ℝ) → (Fin t → ℝ))
        (m : Fin k → ℕ) (i₀ : Fin k),
        IsOpen U'' ∧ x₀.val ∈ U'' ∧
        TauCeti.AnalyticOnSubmanifold dim (θ i₀) (S ∩ U'') ∧
        Set.EqOn (Θ j) (θ i₀) (S ∩ U'') ∧
        (∀ x ∈ S ∩ U'',
          complexIntersectionMult
            (fun l ↦ specializeBase (algebraMap ℝ ℂ) (fun r ↦ (x r : ℂ)) (F l))
            (fun r ↦ (θ i₀ x r : ℂ)) = (m i₀ : ℕ∞)) := by
    intro j x₀
    obtain ⟨U, hU_open, hx₀U, hdelin⟩ := hloc x₀.val x₀.property
    obtain ⟨k, θ, m, hθ_an, hθ_disj, hθ_zero, _, hm_mult⟩ :=
      isAnalyticVarietyDelineable_iff.1 hdelin
    obtain ⟨U', ε, hU'_open, hx₀U', hU'_sub, _, hε_disj, hθ_ball⟩ :=
      exists_shrunk_delineation_nhds hU_open hx₀U hθ_an hθ_disj
    have hzero₀ : ∀ l, MvPolynomial.eval (Sum.elim x₀.val (s j x₀).val.2) (F l) = 0 := by
      have := (s j x₀).property
      rwa [hs_proj_apply j x₀] at this
    obtain ⟨i₀, hi₀⟩ := (hθ_zero x₀.val ⟨x₀.property, hx₀U⟩ (s j x₀).val.2).1 hzero₀
    have hcont_snd : Continuous (fun x : S ↦ (s j x).val.2) :=
      (continuous_snd.comp continuous_subtypeVal).comp (s j).continuous
    have hmem_nhds : (fun x : S ↦ (s j x).val.2) ⁻¹' Metric.ball (θ i₀ x₀.val) ε ∈ 𝓝 x₀ := by
      refine hcont_snd.continuousAt.preimage_mem_nhds ?_
      rw [← hi₀]
      exact Metric.ball_mem_nhds _ (by
        have hpos : 0 < ε := by
          have hb := hθ_ball x₀.val ⟨x₀.property, hx₀U'⟩ i₀
          rw [Metric.mem_ball, dist_self] at hb
          exact hb
        exact hpos)
    obtain ⟨V₀, hV₀_sub, hV₀_open, hx₀V₀⟩ := mem_nhds_iff.1 hmem_nhds
    obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.1 hV₀_open
    have hx₀V : x₀.val ∈ V := by
      have : x₀ ∈ Subtype.val ⁻¹' V := hV_eq.symm ▸ hx₀V₀
      exact this
    let U'' : Set (Fin d → ℝ) := U' ∩ V
    have hU''_open : IsOpen U'' := hU'_open.inter hV_open
    have hx₀U'' : x₀.val ∈ U'' := ⟨hx₀U', hx₀V⟩
    have hU''_sub_U : U'' ⊆ U := Set.inter_subset_left.trans hU'_sub
    have hEqOn : Set.EqOn (Θ j) (θ i₀) (S ∩ U'') := by
      intro x ⟨hxS, hxU', hxV⟩
      simp only [Θ, hxS, ↓reduceDIte]
      have hxV₀ : (⟨x, hxS⟩ : S) ∈ V₀ := hV_eq ▸ hxV
      have hball_s : (s j ⟨x, hxS⟩).val.2 ∈ Metric.ball (θ i₀ x₀.val) ε := hV₀_sub hxV₀
      have hzero_x : ∀ l, MvPolynomial.eval (Sum.elim x (s j ⟨x, hxS⟩).val.2) (F l) = 0 := by
        have := (s j ⟨x, hxS⟩).property
        rwa [hs_proj_apply j ⟨x, hxS⟩] at this
      obtain ⟨i, hi⟩ := (hθ_zero x ⟨hxS, hU'_sub hxU'⟩ (s j ⟨x, hxS⟩).val.2).1 hzero_x
      have hball_i : (s j ⟨x, hxS⟩).val.2 ∈ Metric.ball (θ i x₀.val) ε := by
        rw [← hi]
        exact hθ_ball x ⟨hxS, hxU'⟩ i
      have hii₀ : i = i₀ := by
        by_contra hne
        exact Set.disjoint_left.1 (hε_disj i i₀ hne) hball_i hball_s
      rw [← hi, hii₀]
    have han_i₀ : TauCeti.AnalyticOnSubmanifold dim (θ i₀) (S ∩ U'') := by
      have hsub_eq : S ∩ U'' = (S ∩ U) ∩ U'' := by
        ext x; constructor
        · rintro ⟨hxS, hx''⟩; exact ⟨⟨hxS, hU''_sub_U hx''⟩, hx''⟩
        · rintro ⟨⟨hxS, _⟩, hx''⟩; exact ⟨hxS, hx''⟩
      rw [hsub_eq]
      exact (hθ_an i₀).inter hU''_open
    refine ⟨U'', k, θ, m, i₀, hU''_open, hx₀U'', han_i₀, hEqOn,
      fun x ⟨hxS, hx''⟩ ↦ hm_mult i₀ x ⟨hxS, hU''_sub_U hx''⟩⟩
  rw [isAnalyticVarietyDelineable_iff]
  refine ⟨k₀, Θ, m₀, ?_, ?_, ?_, hm₀_pos, ?_⟩
  · -- 1. Analyticity of each global sheet `Θ j` on `S`
    intro j
    refine TauCeti.analyticOnSubmanifold_of_locally_analyticOnSubmanifold fun x₀ hx₀ ↦ ?_
    obtain ⟨U'', _, θ, _, i₀, hU''_open, hx₀U'', han_i₀, hEqOn, _⟩ := hΘ_local j ⟨x₀, hx₀⟩
    exact ⟨U'', hU''_open, hx₀U'', han_i₀.congr hEqOn.symm⟩
  · -- 2. Pairwise disjointness of global sheets
    intro i j hij x hx hEq
    simp only [Θ, hx, ↓reduceDIte] at hEq
    have hs_at : s i ⟨x, hx⟩ = s j ⟨x, hx⟩ := by
      apply Subtype.ext
      apply Prod.ext
      · rw [hs_proj_apply i, hs_proj_apply j]
      · exact hEq
    have hs_eq : (s i : S → RealZeroLocus F S) = s j :=
      cov.eq_of_comp_eq (s i).continuous (s j).continuous
        ((hs_proj i).trans (hs_proj j).symm) ⟨x, hx⟩ hs_at
    have hbase : fib₀ i = fib₀ j := by
      rw [← hs_base i, ← hs_base j]
      exact congrFun hs_eq x_star
    exact hij (hfib₀_inj hbase)
  · -- 3. Exact covering of the real zero locus over `S`
    intro x hx y
    constructor
    · intro hy
      let e : RealZeroLocus F S := ⟨(⟨x, hx⟩, y), hy⟩
      obtain ⟨u, ⟨hu_at, hu_proj⟩, _⟩ :=
        cov.existsUnique_continuousMap_lifts (ContinuousMap.id S) ⟨x, hx⟩ e rfl
      have hu_star_proj : zeroLocusProj (u x_star) = x_star := congrFun hu_proj x_star
      obtain ⟨j, hj⟩ := hfib₀_surj (u x_star) hu_star_proj
      have hu_eq : (u : S → RealZeroLocus F S) = s j :=
        cov.eq_of_comp_eq u.continuous (s j).continuous (hu_proj.trans (hs_proj j).symm)
          x_star (hj.symm.trans (hs_base j).symm)
      refine ⟨j, ?_⟩
      simp only [Θ, hx, ↓reduceDIte]
      have := congrArg (fun p : RealZeroLocus F S ↦ p.val.2) (congrFun hu_eq ⟨x, hx⟩)
      rw [← this, hu_at]
    · rintro ⟨j, rfl⟩
      simp only [Θ, hx, ↓reduceDIte]
      have hzero := (s j ⟨x, hx⟩).property
      rwa [hs_proj_apply j ⟨x, hx⟩] at hzero
  · -- 5. Constant positive complex intersection multiplicity along each global sheet
    intro j x hx
    let multFn : S → ℕ∞ := fun z ↦
      complexIntersectionMult
        (fun l ↦ specializeBase (algebraMap ℝ ℂ) (fun r ↦ (z.val r : ℂ)) (F l))
        (fun r ↦ (Θ j z.val r : ℂ))
    have hlc : IsLocallyConstant multFn := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro z₀
      obtain ⟨U'', _, θ, m, i₀, hU''_open, hz₀U'', _, hEqOn, hmult⟩ := hΘ_local j z₀
      have hW_nhds : (Subtype.val ⁻¹' U'' : Set S) ∈ 𝓝 z₀ :=
        (hU''_open.preimage continuous_subtypeVal).mem_nhds hz₀U''
      filter_upwards [hW_nhds] with z hz
      have hval_z : multFn z = (m i₀ : ℕ∞) := by
        dsimp only [multFn]
        rw [hEqOn ⟨z.property, hz⟩]
        exact hmult z.val ⟨z.property, hz⟩
      have hval_z₀ : multFn z₀ = (m i₀ : ℕ∞) := by
        dsimp only [multFn]
        rw [hEqOn ⟨z₀.property, hz₀U''⟩]
        exact hmult z₀.val ⟨z₀.property, hz₀U''⟩
      exact hval_z.trans hval_z₀.symm
    have hconst : multFn ⟨x, hx⟩ = multFn x_star :=
      congrFun (hlc.eq_const x_star) ⟨x, hx⟩
    have hstar_eq : Θ j x_star.val = θ₀ j x_star.val := by
      simp only [Θ, x_star.property, ↓reduceDIte, hs_base j]
      rfl
    change multFn ⟨x, hx⟩ = (m₀ j : ℕ∞)
    rw [hconst]
    dsimp only [multFn]
    rw [hstar_eq]
    exact hm₀_mult j x_star.val ⟨x_star.property, hx₀U₀⟩

end PaperLib.AlgebraicGeometry
