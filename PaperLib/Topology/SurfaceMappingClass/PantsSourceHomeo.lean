module

public import PaperLib.Topology.SurfaceMappingClass.PantsCuffStar

import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Segment

/-!
# Canonical Source Homeomorphism and Global Cuff Separation for Pants Decompositions

Given any hyperbolic pants decomposition `P : PantsDecomposition Γ ι` with discrete deck group
`Γ ≤ PSL(2, ℝ)`, this module proves that the canonical tile map `P.sourceMap` defines a
`TileRealization P (MulEquiv.refl Γ)`, hence descends to a `Γ`-equivariant global homeomorphism
`P.sourceTileHomeomorph : P.GluedSpace ≃ₜ ℍ`.

As consequences of `P.sourceTileHomeomorph`, we establish:

* `TauCeti.UpperHalfPlane.PantsDecomposition.sourceTileRealization`: canonical `TileRealization`
  into `Γ`.
* `TauCeti.UpperHalfPlane.PantsDecomposition.sourceTileHomeomorph`: global `Γ`-equivariant
  homeomorphism `P.GluedSpace ≃ₜ ℍ`.
* `TauCeti.UpperHalfPlane.PantsDecomposition.tiling_cover` and
  `TauCeti.UpperHalfPlane.PantsDecomposition.tiling_disjoint_interior`: the translates of `P.hex p`
  and their reflections cover `ℍ` with pairwise disjoint interiors.
* `TauCeti.UpperHalfPlane.PantsDecomposition.cuff_axis_inter_iff`: exact coset characterization of
  when two `Γ`-translates of cuff axes intersect.
* `TauCeti.UpperHalfPlane.PantsDecomposition.exists_pos_collar_sep`: uniform positive hyperbolic
  separation `δ > 0` between all disjoint `Γ`-translates of cuff axes.
-/

open scoped MatrixGroups UpperHalfPlane Topology Pointwise
open Matrix.SpecialLinearGroup Metric Set Filter

namespace TauCeti.UpperHalfPlane
namespace PantsDecomposition

noncomputable section

variable {Γ : Subgroup PSL(2, ℝ)} {ι : Type*} [Fintype ι] [Nonempty ι]
variable (P : PantsDecomposition Γ ι)

/-! ### 1. Local star injectivity and covering -/

private theorem mkGlued_eq_of_seam_pair (γF : Γ) (q : ι) (k : Fin 3) (u₁ u₂ : P.Tile)
    (hu₁ : P.tileIdx u₁ ∈ ({(γF, q, false), (γF * P.seamShift q k, q, true)} : Set (Γ × ι × Bool)))
    (hu₂ : P.tileIdx u₂ ∈ ({(γF, q, false), (γF * P.seamShift q k, q, true)} : Set (Γ × ι × Bool)))
    (hsm : P.sourceMap u₁ = P.sourceMap u₂) :
    P.mkGlued u₁ = P.mkGlued u₂ := by
  set γT := γF * P.seamShift q k
  set M := P.sideLine q (seamSide k)
  have hft : ∀ x₁ x₂ : (P.hex q).carrier,
      P.sourceMap ⟨γF, q, false, x₁⟩ = P.sourceMap ⟨γT, q, true, x₂⟩ →
      P.mkGlued ⟨γF, q, false, x₁⟩ = P.mkGlued ⟨γT, q, true, x₂⟩ := by
    intro x₁ x₂ heq
    simp only [sourceMap_false, sourceMap_true, γT, Subgroup.coe_mul, mul_smul,
      P.seamShift_smul_reflection q k] at heq
    have hx12 : (x₁ : ℍ) = geodesicReflection M (x₂ : ℍ) := (smul_left_cancel_iff _).1 heq
    have hx1_L : (x₁ : ℍ) ∈ closure (leftHalfPlane M) := by
      rw [show M = geodesicBetween ((P.hex q).vertex (seamSide k))
        ((P.hex q).vertex (seamSide k + 1)) from P.sideLine_def q (seamSide k)]
      exact ((P.hex q).mem_carrier_iff x₁).1 x₁.property (seamSide k)
    have hx2_L : (x₂ : ℍ) ∈ closure (leftHalfPlane M) := by
      rw [show M = geodesicBetween ((P.hex q).vertex (seamSide k))
        ((P.hex q).vertex (seamSide k + 1)) from P.sideLine_def q (seamSide k)]
      exact ((P.hex q).mem_carrier_iff x₂).1 x₂.property (seamSide k)
    have hx1_R : (x₁ : ℍ) ∈ closure (rightHalfPlane M) := by
      rw [← geodesicReflection_mem_closure_leftHalfPlane_iff, hx12,
        geodesicReflection_geodesicReflection]
      exact hx2_L
    have hx1_on : (x₁ : ℍ) ∈ Set.range (geodesicLine M) := by
      rw [← closure_leftHalfPlane_inter_closure_rightHalfPlane]; exact ⟨hx1_L, hx1_R⟩
    have hx1_side : (x₁ : ℍ) ∈ (P.hex q).side (seamSide k) :=
      mem_side_of_mem_carrier_and_range (P.hex q) (seamSide k) x₁.property
        (by rwa [← P.sideLine_def q (seamSide k)])
    have hx_eq : x₁ = x₂ := Subtype.ext (by
      have hfix := (geodesicReflection_apply_eq_self_iff M x₁).2 hx1_on
      have := congrArg (geodesicReflection M) hx12
      simpa [hfix, geodesicReflection_geodesicReflection] using this)
    subst hx_eq
    exact P.mkGlued_sound (P.tileStep_seam γF q k x₁ hx1_side)
  rcases u₁ with ⟨g₁, p₁, b₁, x₁⟩; rcases u₂ with ⟨g₂, p₂, b₂, x₂⟩
  simp only [tileIdx_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hu₁ hu₂
  rcases hu₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases hu₂ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [P.sourceMap_injective_on_tile _ _ false hsm]
  · exact hft x₁ x₂ hsm
  · exact (hft x₂ x₁ hsm.symm).symm
  · rw [P.sourceMap_injective_on_tile _ _ true hsm]

private theorem local_cover_cuff_vertex (g_ref : Γ) (q : ι) (sq k : Fin 3) (n : ℤ)
    (v : (P.hex q).carrier)
    (hv_seam : (v : ℍ) ∈ (P.hex q).side (seamSide k))
    (hadj : (sq = 0 ∧ (k = 0 ∨ k = 2)) ∨ (sq = 1 ∧ (k = 0 ∨ k = 1)) ∨ (sq = 2 ∧ (k = 1 ∨ k = 2)))
    (honly : ∀ i : Fin 6, i ≠ cuffSide sq → i ≠ seamSide k → (v : ℍ) ∉ (P.hex q).side i) :
    let γF : Γ := g_ref * P.gen q sq ^ n
    let γT : Γ := γF * P.seamShift q k
    let z : ℍ := (γF : PSL(2, ℝ)) • (v : ℍ)
    let L : PSL(2, ℝ) := (g_ref : PSL(2, ℝ)) * P.axis q sq
    ∃ r : ℝ, 0 < r ∧
      (∀ u₁ u₂ : P.Tile,
        P.tileIdx u₁ ∈ ({(γF, q, false), (γT, q, true)} : Set (Γ × ι × Bool)) →
        P.tileIdx u₂ ∈ ({(γF, q, false), (γT, q, true)} : Set (Γ × ι × Bool)) →
        P.sourceMap u₁ = P.sourceMap u₂ → P.mkGlued u₁ = P.mkGlued u₂) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ r → ∀ w ∈ Metric.ball z ρ ∩ closure (leftHalfPlane L),
        ∃ u : P.Tile,
          P.tileIdx u ∈ ({(γF, q, false), (γT, q, true)} : Set (Γ × ι × Bool)) ∧
          P.sourceMap u = w) := by
  intro γF γT z L
  obtain ⟨r, hr, hnear⟩ := mem_carrier_near_of_sides (P.hex q) v {cuffSide sq, seamSide k}
    (fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact honly i hi.1 hi.2)
  set M := P.sideLine q (seamSide k)
  have hL_pull : ∀ w : ℍ, w ∈ closure (leftHalfPlane L) →
      ((γF : PSL(2, ℝ)))⁻¹ • w ∈ closure (leftHalfPlane (P.axis q sq)) := by
    intro w hw
    rw [show L = (g_ref : PSL(2, ℝ)) * P.axis q sq from rfl,
      ← smul_closure_leftHalfPlane, Set.mem_smul_set_iff_inv_smul_mem] at hw
    simp only [γF, Subgroup.coe_mul, mul_inv_rev, mul_smul]
    have h1 := Set.smul_mem_smul_set (a := ((P.gen q sq ^ (-n) : Γ) : PSL(2, ℝ))) hw
    rw [P.gen_zpow_smul_closure_leftHalfPlane q sq (-n)] at h1
    simpa [Subgroup.coe_zpow, zpow_neg] using h1
  refine ⟨r, hr, fun u₁ u₂ h1 h2 hsm ↦ P.mkGlued_eq_of_seam_pair γF q k u₁ u₂ h1 h2 hsm, ?_⟩
  intro ρ _ hρ w ⟨hw_ball, hw_L⟩
  set y : ℍ := ((γF : PSL(2, ℝ)))⁻¹ • w
  have hy_ball : y ∈ Metric.ball (v : ℍ) r := by
    rw [Metric.mem_ball] at hw_ball ⊢
    have hd : dist y (v : ℍ) = dist w z := by
      have h1 := dist_smul ((γF : PSL(2, ℝ)))⁻¹ w z
      simpa only [y, z, inv_smul_smul] using h1
    linarith
  have hy_cuff : y ∈ closure (leftHalfPlane (P.axis q sq)) := hL_pull w hw_L
  have huniv : y ∈ closure (leftHalfPlane M) ∪ closure (rightHalfPlane M) := by
    rw [closure_leftHalfPlane_union_closure_rightHalfPlane]; trivial
  rcases huniv with hyM | hyR
  · have hyH : y ∈ (P.hex q).carrier := by
      rw [hnear y hy_ball]
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · rw [← P.sideLine_def q (cuffSide sq), P.leftHalfPlane_sideLine_cuffSide q sq]
        exact hy_cuff
      · rwa [← P.sideLine_def q (seamSide k)]
    exact ⟨⟨γF, q, false, ⟨y, hyH⟩⟩, Or.inl (P.tileIdx_mk _ _ _ _), by simp [sourceMap_false, y]⟩
  · set y' : ℍ := geodesicReflection M y
    have hv_fix : geodesicReflection M (v : ℍ) = (v : ℍ) := by
      rw [geodesicReflection_apply_eq_self_iff, show M =
        geodesicBetween ((P.hex q).vertex (seamSide k)) ((P.hex q).vertex (seamSide k + 1)) from
        P.sideLine_def q (seamSide k)]
      rw [CompactConvexPolygon.side_def] at hv_seam
      exact UpperHalfPlane.geodesicSegment_subset_range_geodesicLine _ _ hv_seam
    have hy'_ball : y' ∈ Metric.ball (v : ℍ) r := by
      rw [Metric.mem_ball] at hy_ball ⊢
      rwa [← hv_fix, (geodesicReflection M).dist_eq]
    have hy'_H : y' ∈ (P.hex q).carrier := by
      rw [hnear y' hy'_ball]
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · rw [← P.sideLine_def q (cuffSide sq), P.leftHalfPlane_sideLine_cuffSide q sq]
        exact (P.reflection_seamLine_preserves_closure_leftHalfPlane q sq k hadj y).2 hy_cuff
      · rw [← P.sideLine_def q (seamSide k)]
        exact (geodesicReflection_mem_closure_leftHalfPlane_iff M y).2 hyR
    refine ⟨⟨γT, q, true, ⟨y', hy'_H⟩⟩, Or.inr (P.tileIdx_mk _ _ _ _), ?_⟩
    rw [sourceMap_true]
    simp only [γT, Subgroup.coe_mul, mul_smul, P.seamShift_smul_reflection q k]
    rw [show P.sideLine q (seamSide k) = M from rfl,
      show y' = geodesicReflection M y from rfl, geodesicReflection_geodesicReflection]
    simp [y]

private theorem local_cover_cuff_interior (g_ref : Γ) (q : ι) (sq : Fin 3) (b : Bool) (n : ℤ)
    (x : (P.hex q).carrier)
    (honly : ∀ i : Fin 6, i ≠ cuffSide sq → (x : ℍ) ∉ (P.hex q).side i) :
    let γ₀ : Γ := g_ref * P.gen q sq ^ n * (P.cuffBase q sq b)⁻¹
    let z : ℍ := P.sourceMap ⟨γ₀, q, b, x⟩
    let L : PSL(2, ℝ) := (g_ref : PSL(2, ℝ)) * P.axis q sq
    ∃ r : ℝ, 0 < r ∧
      (∀ u₁ u₂ : P.Tile,
        P.tileIdx u₁ ∈ ({(γ₀, q, b)} : Set (Γ × ι × Bool)) →
        P.tileIdx u₂ ∈ ({(γ₀, q, b)} : Set (Γ × ι × Bool)) →
        P.sourceMap u₁ = P.sourceMap u₂ → P.mkGlued u₁ = P.mkGlued u₂) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ r → ∀ w ∈ Metric.ball z ρ ∩ closure (leftHalfPlane L),
        ∃ u : P.Tile,
          P.tileIdx u ∈ ({(γ₀, q, b)} : Set (Γ × ι × Bool)) ∧ P.sourceMap u = w) := by
  intro γ₀ z L
  obtain ⟨r, hr, hnear⟩ := mem_carrier_near_of_sides (P.hex q) x {cuffSide sq}
    (fun i hi ↦ honly i (by simpa using hi))
  refine ⟨r, hr, ?_, ?_⟩
  · intro u₁ u₂ hu₁ hu₂ hsm
    rcases u₁ with ⟨g₁, p₁, b₁, x₁⟩; rcases u₂ with ⟨g₂, p₂, b₂, x₂⟩
    simp only [tileIdx_mk, Set.mem_singleton_iff, Prod.mk.injEq] at hu₁ hu₂
    obtain ⟨rfl, rfl, rfl⟩ := hu₁; obtain ⟨rfl, rfl, rfl⟩ := hu₂
    rw [P.sourceMap_injective_on_tile _ _ _ hsm]
  · intro ρ _ hρ w ⟨hw_ball, hw_L⟩
    have hw_pull : ((g_ref * P.gen q sq ^ n : Γ) : PSL(2, ℝ))⁻¹ • w ∈
        closure (leftHalfPlane (P.axis q sq)) := by
      rw [show L = (g_ref : PSL(2, ℝ)) * P.axis q sq from rfl,
        ← smul_closure_leftHalfPlane, Set.mem_smul_set_iff_inv_smul_mem] at hw_L
      simp only [Subgroup.coe_mul, mul_inv_rev, mul_smul]
      have h1 := Set.smul_mem_smul_set (a := ((P.gen q sq ^ (-n) : Γ) : PSL(2, ℝ))) hw_L
      rw [P.gen_zpow_smul_closure_leftHalfPlane q sq (-n)] at h1
      simpa [Subgroup.coe_zpow, zpow_neg] using h1
    cases b
    · set y : ℍ := ((γ₀ : PSL(2, ℝ)))⁻¹ • w
      have hy_ball : y ∈ Metric.ball (x : ℍ) r := by
        rw [Metric.mem_ball] at hw_ball ⊢
        have hd : dist y (x : ℍ) = dist w z := by
          have h1 := dist_smul ((γ₀ : PSL(2, ℝ)))⁻¹ w z
          simpa only [y, z, sourceMap_false, inv_smul_smul] using h1
        linarith
      have hy_L : y ∈ closure (leftHalfPlane (P.axis q sq)) := by
        simpa [y, γ₀, cuffBase_def] using hw_pull
      have hy_H : y ∈ (P.hex q).carrier := by
        rw [hnear y hy_ball]; intro i hi; rw [Finset.mem_singleton.1 hi]
        rw [← P.sideLine_def q (cuffSide sq), P.leftHalfPlane_sideLine_cuffSide q sq]
        exact hy_L
      exact ⟨⟨γ₀, q, false, ⟨y, hy_H⟩⟩, P.tileIdx_mk _ _ _ _, by simp [sourceMap_false, y]⟩
    · set y : ℍ := geodesicReflection (P.seam q) (((γ₀ : PSL(2, ℝ)))⁻¹ • w)
      have hy_ball : y ∈ Metric.ball (x : ℍ) r := by
        rw [Metric.mem_ball] at hw_ball ⊢
        have hd : dist y (x : ℍ) = dist w z := by
          calc dist y (x : ℍ)
              = dist (geodesicReflection (P.seam q) y) (geodesicReflection (P.seam q) x) :=
                ((geodesicReflection (P.seam q)).dist_eq _ _).symm
            _ = dist (((γ₀ : PSL(2, ℝ)))⁻¹ • w) (geodesicReflection (P.seam q) x) := by
                rw [geodesicReflection_geodesicReflection]
            _ = dist w z := by
                have h1 := dist_smul ((γ₀ : PSL(2, ℝ)))⁻¹ w z
                simpa only [z, sourceMap_true, inv_smul_smul] using h1
        linarith
      have hy_L : y ∈ closure (leftHalfPlane (P.axis q sq)) := by
        rw [← P.cuffBase_inv_smul_reflection_preserves q sq y]
        simpa only [y, geodesicReflection_geodesicReflection, γ₀, Subgroup.coe_mul,
          Subgroup.coe_inv, mul_inv_rev, inv_inv, mul_smul, inv_smul_smul] using hw_pull
      have hy_H : y ∈ (P.hex q).carrier := by
        rw [hnear y hy_ball]; intro i hi; rw [Finset.mem_singleton.1 hi]
        rw [← P.sideLine_def q (cuffSide sq), P.leftHalfPlane_sideLine_cuffSide q sq]
        exact hy_L
      refine ⟨⟨γ₀, q, true, ⟨y, hy_H⟩⟩, P.tileIdx_mk _ _ _ _, ?_⟩
      simp only [sourceMap_true, y, geodesicReflection_geodesicReflection, smul_inv_smul]

private theorem cuffAxisStar_local_cover (g_ref : Γ) (q : ι) (sq : Fin 3) (w₀ : ℝ) :
    let z : ℍ := (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis q sq) w₀
    let L : PSL(2, ℝ) := (g_ref : PSL(2, ℝ)) * P.axis q sq
    ∃ r : ℝ, 0 < r ∧
      (∀ u₁ u₂ : P.Tile,
        P.tileIdx u₁ ∈ P.cuffAxisStar g_ref q sq w₀ →
        P.tileIdx u₂ ∈ P.cuffAxisStar g_ref q sq w₀ →
        P.sourceMap u₁ = P.sourceMap u₂ → P.mkGlued u₁ = P.mkGlued u₂) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ r → ∀ w ∈ Metric.ball z ρ ∩ closure (leftHalfPlane L),
        ∃ u : P.Tile, P.tileIdx u ∈ P.cuffAxisStar g_ref q sq w₀ ∧ P.sourceMap u = w) := by
  intro z L
  set t₀ := P.cuffOrigin q sq
  set τ := translationLength (P.isHyperbolic q sq)
  have hτ : 0 < τ := translationLength_pos (P.isHyperbolic q sq)
  set n : ℤ := ⌊(w₀ - t₀) / τ⌋
  have hn_le : t₀ + (n : ℝ) * τ ≤ w₀ := by
    have := (le_div_iff₀ hτ).1 (Int.floor_le ((w₀ - t₀) / τ)); linarith
  have hn_lt : w₀ < t₀ + ((n : ℝ) + 1) * τ := by
    have := (div_lt_iff₀ hτ).1 (Int.lt_floor_add_one ((w₀ - t₀) / τ)); linarith
  have hint_eq : ∀ {a b : ℤ}, (a : ℝ) * τ < (b : ℝ) * τ + τ → (b : ℝ) * τ < (a : ℝ) * τ + τ →
      a = b := fun {a b} h1 h2 ↦ by
    have hlt1 : a < b + 1 := by
      exact_mod_cast (show (a : ℝ) < ((b + 1 : ℤ) : ℝ) by push_cast; nlinarith)
    have hlt2 : b < a + 1 := by
      exact_mod_cast (show (b : ℝ) < ((a + 1 : ℤ) : ℝ) by push_cast; nlinarith)
    omega
  have hmem_star : ∀ idx, idx ∈ P.cuffAxisStar g_ref q sq w₀ ↔
      ∃ (m : ℤ) (b' : Bool), w₀ ∈ P.localCuffIcc q sq b' m ∧
        idx = (g_ref * P.gen q sq ^ m * (P.cuffBase q sq b')⁻¹, q, b') := fun idx ↦ by
    simp only [P.mem_cuffAxisStar_iff, P.exists_mem_cuffSide_iff_localCuffIcc]
  rcases lt_or_eq_of_le hn_le with hgt0 | heq0
  · rcases lt_trichotomy w₀ (t₀ + τ / 2 + (n : ℝ) * τ) with hlt_half | heq_half | hgt_half
    · have hS : P.cuffAxisStar g_ref q sq w₀ = {(g_ref * P.gen q sq ^ n, q, false)} := by
        ext idx; rw [hmem_star]; constructor
        · rintro ⟨m, b', hm, rfl⟩
          rw [P.localCuffIcc_def] at hm
          cases b'
          · rcases hm with ⟨hm1, hm2⟩
            have hmn : m = n := hint_eq (by nlinarith) (by nlinarith)
            subst hmn; simp [cuffBase_def]
          · exfalso; dsimp only at hm
            split_ifs at hm <;> rcases hm with ⟨hm1, hm2⟩
            · have hle : (m : ℝ) ≤ (n : ℝ) := by
                by_contra h; push Not at h
                have : (n : ℝ) + 1 ≤ (m : ℝ) := by
                  exact_mod_cast (Int.add_one_le_iff.2 (by exact_mod_cast h))
                nlinarith
              nlinarith
            · have hge : (n : ℝ) ≤ (m : ℝ) := by
                by_contra h; push Not at h
                have : (m : ℝ) + 1 ≤ (n : ℝ) := by
                  exact_mod_cast (Int.add_one_le_iff.2 (by exact_mod_cast h))
                nlinarith
              nlinarith
        · rintro rfl
          exact ⟨n, false, by rw [P.localCuffIcc_def]; exact ⟨by linarith, by linarith⟩,
            by simp [cuffBase_def]⟩
      set u : ℝ := w₀ - (n : ℝ) * τ
      have hx_side : geodesicLine (P.axis q sq) u ∈ (P.hex q).side (cuffSide sq) := by
        rw [P.side_cuffSide_eq_image q sq]; exact ⟨u, ⟨by linarith, by linarith⟩, rfl⟩
      have hx_ne0 : geodesicLine (P.axis q sq) u ≠ (P.hex q).vertex (cuffSide sq) := by
        rw [P.vertex_cuffSide_start q sq]
        exact fun h ↦ absurd (geodesicLine_injective _ h) (by linarith)
      have hx_ne1 : geodesicLine (P.axis q sq) u ≠ (P.hex q).vertex (cuffSide sq + 1) := by
        rw [P.vertex_cuffSide_end q sq]
        exact fun h ↦ absurd (geodesicLine_injective _ h) (by linarith)
      let x : (P.hex q).carrier :=
        ⟨geodesicLine (P.axis q sq) u, (P.hex q).side_subset_carrier _ hx_side⟩
      have hz_eq : P.sourceMap ⟨g_ref * P.gen q sq ^ n * (P.cuffBase q sq false)⁻¹, q, false, x⟩ =
          z := by
        simp only [sourceMap_false, cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte,
          inv_one, mul_one, Subgroup.coe_mul, mul_smul, x, P.gen_zpow_smul_geodesicLine_axis, z]
        congr 2; linarith
      obtain ⟨r, hr, hinj, hcov⟩ := P.local_cover_cuff_interior g_ref q sq false n x
        (notMem_other_side_of_ne_vertices (P.hex q) (cuffSide sq) hx_side hx_ne0 hx_ne1)
      have hc0 : g_ref * P.gen q sq ^ n * (P.cuffBase q sq false)⁻¹ = g_ref * P.gen q sq ^ n := by
        simp [cuffBase_def]
      rw [hS]; rw [hz_eq] at hcov; rw [hc0] at hinj hcov
      exact ⟨r, hr, hinj, hcov⟩
    · have hS : P.cuffAxisStar g_ref q sq w₀ =
          {(g_ref * P.gen q sq ^ n, q, false),
           (g_ref * P.gen q sq ^ n * P.seamShift q sq, q, true)} := by
        ext idx; rw [hmem_star]; constructor
        · rintro ⟨m, b', hm, rfl⟩
          rw [P.localCuffIcc_def] at hm
          cases b'
          · rcases hm with ⟨hm1, hm2⟩
            have hmn : m = n := hint_eq (by nlinarith) (by nlinarith)
            subst hmn; exact Or.inl (by simp [cuffBase_def])
          · dsimp only at hm
            split_ifs at hm with hs1
            · subst hs1; rcases hm with ⟨hm1, hm2⟩
              have hmn : m = n + 1 := hint_eq (by push_cast; nlinarith) (by push_cast; nlinarith)
              subst hmn
              exact Or.inr (by simp [cuffBase_def, seamShift_def, zpow_add_one, mul_assoc])
            · rcases hm with ⟨hm1, hm2⟩
              have hmn : m = n := hint_eq (by nlinarith) (by nlinarith)
              subst hmn
              fin_cases sq
              · exact Or.inr (by simp [cuffBase_def, seamShift_def])
              · exact absurd rfl hs1
              · exact Or.inr (by simp [cuffBase_def, seamShift_def])
        · rintro (rfl | rfl)
          · exact ⟨n, false, by rw [P.localCuffIcc_def]; exact ⟨by linarith, by linarith⟩,
              by simp [cuffBase_def]⟩
          · have hmem_t : w₀ ∈ P.localCuffIcc q sq true (if sq = 1 then n + 1 else n) := by
              rw [P.localCuffIcc_def]; dsimp only
              split_ifs <;> push_cast <;> exact ⟨by linarith, by linarith⟩
            refine ⟨if sq = 1 then n + 1 else n, true, hmem_t, ?_⟩
            fin_cases sq <;>
              simp [cuffBase_def, seamShift_def, zpow_add_one, mul_assoc]
      let v : (P.hex q).carrier :=
        ⟨(P.hex q).vertex (cuffSide sq + 1), (P.hex q).vertex_mem_carrier _⟩
      have hseam_eq : cuffSide sq + 1 = seamSide sq := by
        fin_cases sq <;> simp [cuffSide_def, seamSide_def]
      have hv_seam : (v : ℍ) ∈ (P.hex q).side (seamSide sq) := by
        rw [← hseam_eq, CompactConvexPolygon.side_def]
        exact UpperHalfPlane.left_mem_geodesicSegment _ _
      have hadj : (sq = 0 ∧ (sq = 0 ∨ sq = 2)) ∨ (sq = 1 ∧ (sq = 0 ∨ sq = 1)) ∨
          (sq = 2 ∧ (sq = 1 ∨ sq = 2)) := by fin_cases sq <;> simp
      have honly : ∀ i : Fin 6, i ≠ cuffSide sq → i ≠ seamSide sq → (v : ℍ) ∉ (P.hex q).side i := by
        intro i hi1 hi2
        exact notMem_side_of_vertex (P.hex q) (cuffSide sq) i hi1 (by rwa [hseam_eq])
      have hz_eq : ((g_ref * P.gen q sq ^ n : Γ) : PSL(2, ℝ)) • (v : ℍ) = z := by
        simp only [Subgroup.coe_mul, mul_smul, v, P.vertex_cuffSide_end q sq,
          P.gen_zpow_smul_geodesicLine_axis, z]
        congr 2; linarith
      obtain ⟨r, hr, hinj, hcov⟩ := P.local_cover_cuff_vertex g_ref q sq sq n v hv_seam hadj honly
      rw [hS]; rw [hz_eq] at hcov
      exact ⟨r, hr, hinj, hcov⟩
    · set m₀ : ℤ := if sq = 1 then n + 1 else n
      have hS : P.cuffAxisStar g_ref q sq w₀ =
          {(g_ref * P.gen q sq ^ m₀ * (P.cuffBase q sq true)⁻¹, q, true)} := by
        ext idx; rw [hmem_star]; constructor
        · rintro ⟨m, b', hm, rfl⟩
          rw [P.localCuffIcc_def] at hm
          cases b'
          · exfalso; rcases hm with ⟨hm1, hm2⟩
            have hge : (n : ℝ) + 1 ≤ (m : ℝ) := by
              by_contra h; push Not at h
              have : (m : ℝ) ≤ (n : ℝ) := by
                exact_mod_cast (Int.lt_add_one_iff.1 (by exact_mod_cast h))
              nlinarith
            nlinarith
          · dsimp only at hm
            split_ifs at hm with h1
            · rcases hm with ⟨hm1, hm2⟩
              have hmm : m = m₀ := by
                simp only [m₀, h1, ↓reduceIte]
                exact hint_eq (by push_cast; nlinarith) (by push_cast; nlinarith)
              subst hmm; rfl
            · rcases hm with ⟨hm1, hm2⟩
              have hmm : m = m₀ := by
                simp only [m₀, h1, ↓reduceIte]
                exact hint_eq (by nlinarith) (by nlinarith)
              subst hmm; rfl
        · rintro rfl
          refine ⟨m₀, true, ?_, rfl⟩
          rw [P.localCuffIcc_def]; dsimp only [m₀]
          split_ifs with h1 <;> push_cast <;> exact ⟨by linarith, by linarith⟩
      set u : ℝ := if sq = 1 then 2 * t₀ + ((n : ℝ) + 1) * τ - w₀
        else 2 * t₀ + τ + (n : ℝ) * τ - w₀
      have hu_lt1 : t₀ < u := by dsimp only [u]; split_ifs <;> linarith
      have hu_lt2 : u < t₀ + τ / 2 := by dsimp only [u]; split_ifs <;> linarith
      have hx_side : geodesicLine (P.axis q sq) u ∈ (P.hex q).side (cuffSide sq) := by
        rw [P.side_cuffSide_eq_image q sq]; exact ⟨u, ⟨hu_lt1.le, hu_lt2.le⟩, rfl⟩
      have hx_ne0 : geodesicLine (P.axis q sq) u ≠ (P.hex q).vertex (cuffSide sq) := by
        rw [P.vertex_cuffSide_start q sq]
        exact fun h ↦ absurd (geodesicLine_injective _ h) (by linarith)
      have hx_ne1 : geodesicLine (P.axis q sq) u ≠ (P.hex q).vertex (cuffSide sq + 1) := by
        rw [P.vertex_cuffSide_end q sq]
        exact fun h ↦ absurd (geodesicLine_injective _ h) (by linarith)
      let x : (P.hex q).carrier :=
        ⟨geodesicLine (P.axis q sq) u, (P.hex q).side_subset_carrier _ hx_side⟩
      have hz_eq : P.sourceMap ⟨g_ref * P.gen q sq ^ m₀ * (P.cuffBase q sq true)⁻¹, q, true, x⟩ =
          z := by
        simp only [sourceMap_true, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, x,
          P.sourceMap_cuffSide_true q sq u, P.gen_zpow_smul_geodesicLine_axis, z]
        congr 2; dsimp only [m₀, u]; split_ifs with hs1
        · subst hs1; dsimp only [t₀, τ]; push_cast; ring
        · dsimp only [t₀, τ]; ring
      obtain ⟨r, hr, hinj, hcov⟩ := P.local_cover_cuff_interior g_ref q sq true m₀ x
        (notMem_other_side_of_ne_vertices (P.hex q) (cuffSide sq) hx_side hx_ne0 hx_ne1)
      rw [hS]; rw [hz_eq] at hcov
      exact ⟨r, hr, hinj, hcov⟩
  · let k : Fin 3 := match sq with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1
    have hS : P.cuffAxisStar g_ref q sq w₀ =
        {(g_ref * P.gen q sq ^ n, q, false),
         (g_ref * P.gen q sq ^ n * P.seamShift q k, q, true)} := by
      ext idx; rw [hmem_star]; constructor
      · rintro ⟨m, b', hm, rfl⟩
        rw [P.localCuffIcc_def] at hm
        cases b'
        · rcases hm with ⟨hm1, hm2⟩
          have hmn : m = n := hint_eq (by nlinarith) (by nlinarith)
          subst hmn; exact Or.inl (by simp [cuffBase_def])
        · dsimp only at hm
          split_ifs at hm with hs1
          · subst hs1; rcases hm with ⟨hm1, hm2⟩
            have hmn : m = n := hint_eq (by nlinarith) (by nlinarith)
            subst hmn; exact Or.inr (by simp [k, cuffBase_def, seamShift_def])
          · rcases hm with ⟨hm1, hm2⟩
            have hmn : m = n - 1 := hint_eq (by push_cast; nlinarith) (by push_cast; nlinarith)
            subst hmn
            fin_cases sq
            · exact Or.inr (by simp [k, cuffBase_def, seamShift_def, zpow_sub_one, mul_assoc])
            · exact absurd rfl hs1
            · have hrel : (P.gen q 2)⁻¹ * (P.gen q 0)⁻¹ = P.gen q 1 := by
                have h1 := congrArg (fun x ↦ (P.gen q 2)⁻¹ * x * (P.gen q 0)⁻¹) (P.mul_eq_one q)
                simpa [mul_assoc] using h1.symm
              exact Or.inr
                (by simp [k, cuffBase_def, seamShift_def, zpow_sub_one, mul_assoc, hrel])
      · rintro (rfl | rfl)
        · exact ⟨n, false, by rw [P.localCuffIcc_def]; exact ⟨by linarith, by linarith⟩,
            by simp [cuffBase_def]⟩
        · have hmem_t : w₀ ∈ P.localCuffIcc q sq true (if sq = 1 then n else n - 1) := by
            rw [P.localCuffIcc_def]; dsimp only
            split_ifs <;> push_cast <;> exact ⟨by linarith, by linarith⟩
          refine ⟨if sq = 1 then n else n - 1, true, hmem_t, ?_⟩
          fin_cases sq
          · simp [k, cuffBase_def, seamShift_def, zpow_sub_one, mul_assoc]
          · simp [k, cuffBase_def, seamShift_def]
          · have hrel : (P.gen q 2)⁻¹ * (P.gen q 0)⁻¹ = P.gen q 1 := by
              have h1 := congrArg (fun x ↦ (P.gen q 2)⁻¹ * x * (P.gen q 0)⁻¹) (P.mul_eq_one q)
              simpa [mul_assoc] using h1.symm
            simp [k, cuffBase_def, seamShift_def, zpow_sub_one, mul_assoc, hrel]
    let v : (P.hex q).carrier := ⟨(P.hex q).vertex (cuffSide sq), (P.hex q).vertex_mem_carrier _⟩
    have hseam_eq : seamSide k + 1 = cuffSide sq := by
      fin_cases sq <;> simp [k, cuffSide_def, seamSide_def]
    have hv_seam : (v : ℍ) ∈ (P.hex q).side (seamSide k) := by
      have hv_eq : (v : ℍ) = (P.hex q).vertex (seamSide k + 1) := by simp only [v, hseam_eq]
      rw [hv_eq, CompactConvexPolygon.side_def]; exact UpperHalfPlane.right_mem_geodesicSegment _ _
    have hadj : (sq = 0 ∧ (k = 0 ∨ k = 2)) ∨ (sq = 1 ∧ (k = 0 ∨ k = 1)) ∨
        (sq = 2 ∧ (k = 1 ∨ k = 2)) := by fin_cases sq <;> simp [k]
    have honly : ∀ i : Fin 6, i ≠ cuffSide sq → i ≠ seamSide k → (v : ℍ) ∉ (P.hex q).side i := by
      intro i hi1 hi2
      have hv_eq : (v : ℍ) = (P.hex q).vertex (seamSide k + 1) := by simp only [v, hseam_eq]
      rw [hv_eq]
      exact notMem_side_of_vertex (P.hex q) (seamSide k) i hi2 (by rwa [hseam_eq])
    have hz_eq : ((g_ref * P.gen q sq ^ n : Γ) : PSL(2, ℝ)) • (v : ℍ) = z := by
      simp only [Subgroup.coe_mul, mul_smul, v, P.vertex_cuffSide_start q sq,
        P.gen_zpow_smul_geodesicLine_axis, z]
      congr 2
    obtain ⟨r, hr, hinj, hcov⟩ := P.local_cover_cuff_vertex g_ref q sq k n v hv_seam hadj honly
    rw [hS]; rw [hz_eq] at hcov
    exact ⟨r, hr, hinj, hcov⟩

/-! ### 2. Canonical source realization and global homeomorphism -/

public section

/-- The canonical `TileRealization` of a hyperbolic pants decomposition `P` into its own deck
group `Γ`, induced by `P.sourceMap`. -/
def sourceTileRealization : TileRealization P (MulEquiv.refl Γ) where
  tileMap p b x := if b = false then (x : ℍ) else geodesicReflection (P.seam p) (x : ℍ)
  continuous_tileMap p b := by
    cases b
    · simpa using continuous_subtypeVal
    · change Continuous (fun x : (P.hex p).carrier ↦ geodesicReflection (P.seam p) (x : ℍ))
      exact (geodesicReflection (P.seam p)).continuous.comp continuous_subtypeVal
  respects_tileStep {t₁ t₂} h := by
    have hsm : ∀ t : P.Tile, (t.1 : PSL(2, ℝ)) •
        (if t.2.2.1 = false then (t.2.2.2 : ℍ)
         else geodesicReflection (P.seam t.2.1) (t.2.2.2 : ℍ)) = P.sourceMap t := by
      rintro ⟨γ, p, b, x⟩; cases b <;> simp [P.sourceMap_false, P.sourceMap_true]
    simpa [MulEquiv.refl_apply, hsm] using P.sourceMap_eq_of_tileStep h
  local_star_embed t := by
    have hsm : ∀ u : P.Tile, ((MulEquiv.refl Γ u.1 : Γ) : PSL(2, ℝ)) •
        (if u.2.2.1 = false then (u.2.2.2 : ℍ)
         else geodesicReflection (P.seam u.2.1) (u.2.2.2 : ℍ)) = P.sourceMap u := by
      rintro ⟨γ, p, b, x⟩; cases b <;> simp [P.sourceMap_false, P.sourceMap_true]
    simp only [hsm]
    rcases t with ⟨γ, p, b, x⟩
    have hcuff_case : ∀ s : Fin 3, (x : ℍ) ∈ (P.hex p).side (cuffSide s) →
        ∃ r : ℝ, 0 < r ∧
          (∀ u₁ u₂ : P.Tile, P.tileIdx u₁ ∈ P.starTiles ⟨γ, p, b, x⟩ →
            P.tileIdx u₂ ∈ P.starTiles ⟨γ, p, b, x⟩ →
            dist (P.sourceMap u₁) (P.sourceMap ⟨γ, p, b, x⟩) ≤ r →
            dist (P.sourceMap u₂) (P.sourceMap ⟨γ, p, b, x⟩) ≤ r →
            P.sourceMap u₁ = P.sourceMap u₂ → P.mkGlued u₁ = P.mkGlued u₂) ∧
          (∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
            P.sourceMap '' {u : P.Tile | P.tileIdx u ∈ P.starTiles ⟨γ, p, b, x⟩ ∧
              dist (P.sourceMap u) (P.sourceMap ⟨γ, p, b, x⟩) < ρ} ∈
              𝓝 (P.sourceMap ⟨γ, p, b, x⟩)) := by
      intro s hcs
      obtain ⟨u₀, u₀', hz1, hz2, hstar⟩ := P.starTiles_cuff_eq γ p b x s hcs
      set g₀ : Γ := γ * P.cuffBase p s b
      set p' := P.partner p s
      set s' := P.partnerSlot p s
      set L : PSL(2, ℝ) := (g₀ : PSL(2, ℝ)) * P.axis p s
      set L' : PSL(2, ℝ) := ((g₀ * P.glueElt p s : Γ) : PSL(2, ℝ)) * P.axis p' s'
      have hL'_eq : leftHalfPlane L' = rightHalfPlane L := by
        rw [show L' = (g₀ : PSL(2, ℝ)) * ((P.glueElt p s : PSL(2, ℝ)) * P.axis p' s') by
          simp [L', Subgroup.coe_mul, mul_assoc], ← smul_leftHalfPlane,
          (P.glueElt_smul_axis_range p s).2, smul_rightHalfPlane]
      have hclL' : closure (leftHalfPlane L') = closure (rightHalfPlane L) :=
        congrArg closure hL'_eq
      have hrangeL' : Set.range (geodesicLine L') = Set.range (geodesicLine L) := by
        rw [← frontier_leftHalfPlane, ← frontier_leftHalfPlane, hL'_eq, frontier_rightHalfPlane,
          frontier_leftHalfPlane]
      obtain ⟨r₁, hr₁, hinj₁, hcov₁⟩ := P.cuffAxisStar_local_cover g₀ p s u₀
      obtain ⟨r₂, hr₂, hinj₂, hcov₂⟩ := P.cuffAxisStar_local_cover (g₀ * P.glueElt p s) p' s' u₀'
      set r := min r₁ r₂
      refine ⟨r, lt_min hr₁ hr₂, ?_, ?_⟩
      · intro u₁ u₂ hu₁ hu₂ _ _ heq
        rw [hstar] at hu₁ hu₂
        have hcross : ∀ v₁ v₂ : P.Tile,
            P.tileIdx v₁ ∈ P.cuffAxisStar g₀ p s u₀ →
            P.tileIdx v₂ ∈ P.cuffAxisStar (g₀ * P.glueElt p s) p' s' u₀' →
            P.sourceMap v₁ = P.sourceMap v₂ → P.mkGlued v₁ = P.mkGlued v₂ := by
          intro v₁ v₂ hv₁ hv₂ hveq
          have hv1_cl : P.sourceMap v₁ ∈ closure (leftHalfPlane L) :=
            P.cuffAxisStar_subset_closure_leftHalfPlane g₀ p s u₀ hv₁
          have hv2_cl : P.sourceMap v₁ ∈ closure (rightHalfPlane L) := by
            rw [hveq, ← hclL']
            exact P.cuffAxisStar_subset_closure_leftHalfPlane (g₀ * P.glueElt p s) p' s' u₀' hv₂
          have hv_on : P.sourceMap v₁ ∈ Set.range (geodesicLine L) := by
            rw [← closure_leftHalfPlane_inter_closure_rightHalfPlane]; exact ⟨hv1_cl, hv2_cl⟩
          have hv1_cuff := P.mem_cuffSide_of_cuffAxisStar_mem_axis g₀ p s u₀ hv₁ hv_on
          have hv2_cuff := P.mem_cuffSide_of_cuffAxisStar_mem_axis (g₀ * P.glueElt p s) p' s' u₀'
            hv₂ (by rwa [hrangeL', ← hveq])
          rcases v₁ with ⟨g₁, q₁, b₁, x₁⟩; rcases v₂ with ⟨g₂, q₂, b₂, x₂⟩
          obtain ⟨n₁, b₁', _, hidx₁⟩ := (P.mem_cuffAxisStar_iff _ _ _ _ _).1 hv₁
          obtain ⟨n₂, b₂', _, hidx₂⟩ := (P.mem_cuffAxisStar_iff _ _ _ _ _).1 hv₂
          simp only [tileIdx_mk, Prod.mk.injEq] at hidx₁ hidx₂
          obtain ⟨rfl, rfl, rfl⟩ := hidx₁; obtain ⟨rfl, rfl, rfl⟩ := hidx₂
          refine P.mkGlued_sound (TileStep.cuff _ _ q₁ s b₁ b₂ x₁ x₂ hv1_cuff hv2_cuff (-n₁ - n₂)
            ?_ hveq)
          have hmul_eq : g₀ * P.glueElt q₁ s * P.gen (P.partner q₁ s) (P.partnerSlot q₁ s) ^ n₂ =
              g₀ * P.gen q₁ s ^ n₁ * P.gen q₁ s ^ (-n₁ - n₂) * P.glueElt q₁ s := by
            rw [mul_assoc g₀ (P.glueElt q₁ s), P.glueElt_mul_gen_zpow q₁ s n₂]
            have hz : P.gen q₁ s ^ n₁ * P.gen q₁ s ^ (-n₁ - n₂) = P.gen q₁ s ^ (-n₂) := by
              rw [← zpow_add]; congr 1; omega
            rw [mul_assoc g₀ (P.gen q₁ s ^ n₁), hz]; group
          rw [inv_mul_cancel_right, inv_mul_cancel_right]
          exact hmul_eq
        rcases hu₁ with h1 | h1 <;> rcases hu₂ with h2 | h2
        · exact hinj₁ u₁ u₂ h1 h2 heq
        · exact hcross u₁ u₂ h1 h2 heq
        · exact (hcross u₂ u₁ h2 h1 heq.symm).symm
        · exact hinj₂ u₁ u₂ h1 h2 heq
      · intro ρ hρ hρr
        refine Filter.mem_of_superset (Metric.ball_mem_nhds _ hρ) ?_
        intro w hw
        have huniv : w ∈ closure (leftHalfPlane L) ∪ closure (rightHalfPlane L) := by
          rw [closure_leftHalfPlane_union_closure_rightHalfPlane]; trivial
        rcases huniv with hL | hR
        · obtain ⟨u, huS, huw⟩ := hcov₁ ρ hρ (hρr.trans (min_le_left _ _)) w
            ⟨by rwa [hz1] at hw, hL⟩
          exact ⟨u, ⟨by rw [hstar]; exact Or.inl huS, by rwa [huw]⟩, huw⟩
        · obtain ⟨u, huS, huw⟩ := hcov₂ ρ hρ (hρr.trans (min_le_right _ _)) w
            ⟨by rwa [hz2] at hw, by rwa [hclL']⟩
          exact ⟨u, ⟨by rw [hstar]; exact Or.inr huS, by rwa [huw]⟩, huw⟩
    rcases mem_carrier_six_trichotomy (P.hex p) x.property with hint | ⟨s, hcs⟩ | ⟨k, hss⟩
    · have hstar := (P.starTiles_interior γ p b x hint).1
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior (x : ℍ) hint
      refine ⟨r, hr, ?_, ?_⟩
      · intro u₁ u₂ hu₁ hu₂ _ _ heq
        rw [hstar] at hu₁ hu₂
        rcases u₁ with ⟨g₁, p₁, b₁, x₁⟩; rcases u₂ with ⟨g₂, p₂, b₂, x₂⟩
        simp only [tileIdx_mk, Set.mem_singleton_iff, Prod.mk.injEq] at hu₁ hu₂
        obtain ⟨rfl, rfl, rfl⟩ := hu₁; obtain ⟨rfl, rfl, rfl⟩ := hu₂
        rw [P.sourceMap_injective_on_tile _ _ _ heq]
      · intro ρ hρ hρr
        refine Filter.mem_of_superset (Metric.ball_mem_nhds _ hρ) ?_
        intro w hw
        cases b
        · set y : ℍ := ((γ : PSL(2, ℝ)))⁻¹ • w
          have hy_ball : y ∈ Metric.ball (x : ℍ) r := by
            rw [Metric.mem_ball] at hw ⊢
            have hd : dist y (x : ℍ) = dist w (P.sourceMap ⟨γ, p, false, x⟩) := by
              have h1 := dist_smul ((γ : PSL(2, ℝ)))⁻¹ w (P.sourceMap ⟨γ, p, false, x⟩)
              simpa only [y, sourceMap_false, inv_smul_smul] using h1
            linarith
          have hyH : y ∈ (P.hex p).carrier := interior_subset (hball hy_ball)
          exact ⟨⟨γ, p, false, ⟨y, hyH⟩⟩,
            ⟨by rw [hstar]; exact P.tileIdx_mk _ _ _ _, by simpa [sourceMap_false, y] using hw⟩,
            by simp [sourceMap_false, y]⟩
        · set y : ℍ := geodesicReflection (P.seam p) (((γ : PSL(2, ℝ)))⁻¹ • w)
          have hy_ball : y ∈ Metric.ball (x : ℍ) r := by
            rw [Metric.mem_ball] at hw ⊢
            have hd : dist y (x : ℍ) = dist w (P.sourceMap ⟨γ, p, true, x⟩) := by
              calc dist y (x : ℍ)
                  = dist (geodesicReflection (P.seam p) y) (geodesicReflection (P.seam p) x) :=
                    ((geodesicReflection (P.seam p)).dist_eq _ _).symm
                _ = dist (((γ : PSL(2, ℝ)))⁻¹ • w) (geodesicReflection (P.seam p) x) := by
                    rw [geodesicReflection_geodesicReflection]
                _ = dist w (P.sourceMap ⟨γ, p, true, x⟩) := by
                    have h1 := dist_smul ((γ : PSL(2, ℝ)))⁻¹ w (P.sourceMap ⟨γ, p, true, x⟩)
                    simpa only [sourceMap_true, inv_smul_smul] using h1
            linarith
          have hyH : y ∈ (P.hex p).carrier := interior_subset (hball hy_ball)
          refine ⟨⟨γ, p, true, ⟨y, hyH⟩⟩, ⟨by rw [hstar]; exact P.tileIdx_mk _ _ _ _, ?_⟩, ?_⟩
          · simpa [sourceMap_true, y, geodesicReflection_geodesicReflection] using hw
          · simp [sourceMap_true, y, geodesicReflection_geodesicReflection]
    · exact hcuff_case s hcs
    · by_cases hcuff : ∃ s : Fin 3, (x : ℍ) ∈ (P.hex p).side (cuffSide s)
      · obtain ⟨s, hcs⟩ := hcuff; exact hcuff_case s hcs
      · have hstar := (P.starTiles_seam_only γ p b x k hss hcuff).1
        set γF : Γ := if b = false then γ else γ * (P.seamShift p k)⁻¹
        set γT : Γ := γF * P.seamShift p k
        have honly : ∀ i : Fin 6, i ≠ seamSide k → (x : ℍ) ∉ (P.hex p).side i := by
          intro i hi hxi
          have hnotc : ∀ s : Fin 3, (x : ℍ) ∉ (P.hex p).side (cuffSide s) :=
            fun s hs ↦ hcuff ⟨s, hs⟩
          fin_cases i <;> dsimp only at hi hxi
          · exact hnotc 0 (by simpa [cuffSide_def] using hxi)
          · exact Set.disjoint_left.1 (disjoint_seamSide (P.hex p) (k₁ := k) (k₂ := 0)
              (fun h ↦ hi (by rw [h]; simp [seamSide_def]))) hss
              (by simpa [seamSide_def] using hxi)
          · exact hnotc 1 (by simpa [cuffSide_def] using hxi)
          · exact Set.disjoint_left.1 (disjoint_seamSide (P.hex p) (k₁ := k) (k₂ := 1)
              (fun h ↦ hi (by rw [h]; simp [seamSide_def]))) hss
              (by simpa [seamSide_def] using hxi)
          · exact hnotc 2 (by simpa [cuffSide_def] using hxi)
          · exact Set.disjoint_left.1 (disjoint_seamSide (P.hex p) (k₁ := k) (k₂ := 2)
              (fun h ↦ hi (by rw [h]; simp [seamSide_def]))) hss
              (by simpa [seamSide_def] using hxi)
        obtain ⟨r, hr, hnear⟩ := mem_carrier_near_of_sides (P.hex p) x {seamSide k}
          (fun i hi ↦ honly i (by simpa using hi))
        set M := P.sideLine p (seamSide k)
        have hx_fix : geodesicReflection M (x : ℍ) = (x : ℍ) := by
          rw [geodesicReflection_apply_eq_self_iff, show M =
            geodesicBetween ((P.hex p).vertex (seamSide k)) ((P.hex p).vertex (seamSide k + 1)) from
            P.sideLine_def p (seamSide k)]
          rw [CompactConvexPolygon.side_def] at hss
          exact UpperHalfPlane.geodesicSegment_subset_range_geodesicLine _ _ hss
        have hz_eq : P.sourceMap ⟨γ, p, b, x⟩ = (γF : PSL(2, ℝ)) • (x : ℍ) := by
          cases b
          · simp [γF, sourceMap_false]
          · simp only [γF, Bool.true_eq_false, ↓reduceIte, sourceMap_true]
            have h1 : (γ : PSL(2, ℝ)) • geodesicReflection (P.seam p) (x : ℍ) =
                ((γ * (P.seamShift p k)⁻¹ : Γ) : PSL(2, ℝ)) •
                  ((P.seamShift p k : PSL(2, ℝ)) • geodesicReflection (P.seam p) (x : ℍ)) := by
              simp [← mul_smul]
            rw [h1, P.seamShift_smul_reflection p k, show P.sideLine p (seamSide k) = M from rfl,
              hx_fix]
        refine ⟨r, hr, ?_, ?_⟩
        · intro u₁ u₂ hu₁ hu₂ _ _ heq
          rw [hstar] at hu₁ hu₂
          exact P.mkGlued_eq_of_seam_pair γF p k u₁ u₂ hu₁ hu₂ heq
        · intro ρ hρ hρr
          refine Filter.mem_of_superset (Metric.ball_mem_nhds _ hρ) ?_
          intro w hw
          set y : ℍ := ((γF : PSL(2, ℝ)))⁻¹ • w
          have hy_ball : y ∈ Metric.ball (x : ℍ) r := by
            rw [Metric.mem_ball] at hw ⊢
            have hd : dist y (x : ℍ) = dist w (P.sourceMap ⟨γ, p, b, x⟩) := by
              have h1 := dist_smul ((γF : PSL(2, ℝ)))⁻¹ w (P.sourceMap ⟨γ, p, b, x⟩)
              simpa only [y, hz_eq, inv_smul_smul] using h1
            linarith
          have huniv : y ∈ closure (leftHalfPlane M) ∪ closure (rightHalfPlane M) := by
            rw [closure_leftHalfPlane_union_closure_rightHalfPlane]; trivial
          rcases huniv with hyM | hyR
          · have hyH : y ∈ (P.hex p).carrier := by
              rw [hnear y hy_ball]; intro i hi; rw [Finset.mem_singleton.1 hi]
              rwa [← P.sideLine_def p (seamSide k)]
            exact ⟨⟨γF, p, false, ⟨y, hyH⟩⟩,
              ⟨by rw [hstar]; exact Or.inl (P.tileIdx_mk _ _ _ _),
                by simpa [sourceMap_false, y] using hw⟩,
              by simp [sourceMap_false, y]⟩
          · set y' : ℍ := geodesicReflection M y
            have hy'_ball : y' ∈ Metric.ball (x : ℍ) r := by
              rw [Metric.mem_ball] at hy_ball ⊢
              rwa [← hx_fix, (geodesicReflection M).dist_eq]
            have hy'_H : y' ∈ (P.hex p).carrier := by
              rw [hnear y' hy'_ball]; intro i hi; rw [Finset.mem_singleton.1 hi]
              rw [← P.sideLine_def p (seamSide k)]
              exact (geodesicReflection_mem_closure_leftHalfPlane_iff M y).2 hyR
            have hmap : P.sourceMap ⟨γT, p, true, ⟨y', hy'_H⟩⟩ = w := by
              rw [sourceMap_true]
              simp only [γT, Subgroup.coe_mul, mul_smul, P.seamShift_smul_reflection p k]
              rw [show P.sideLine p (seamSide k) = M from rfl,
                show y' = geodesicReflection M y from rfl, geodesicReflection_geodesicReflection]
              simp [y]
            exact ⟨⟨γT, p, true, ⟨y', hy'_H⟩⟩,
              ⟨by rw [hstar]; exact Or.inr (P.tileIdx_mk _ _ _ _), by rwa [hmap]⟩, hmap⟩

/-- Evaluation of `P.sourceTileRealization.rawMap` equals `P.sourceMap`. -/
@[simp]
theorem sourceTileRealization_rawMap (t : P.Tile) :
    P.sourceTileRealization.rawMap t = P.sourceMap t := by
  rcases t with ⟨γ, p, b, x⟩
  rw [TileRealization.rawMap_mk]
  cases b
  · simp [sourceTileRealization, P.sourceMap_false]
  · simp [sourceTileRealization, P.sourceMap_true]

/-- **Source Homeomorphism Theorem**: when `Γ` is discrete, the canonical projection
`P.sourceProj : P.GluedSpace → ℍ` is a `Γ`-equivariant global homeomorphism. -/
def sourceTileHomeomorph [DiscreteTopology Γ] : P.GluedSpace ≃ₜ ℍ :=
  P.sourceTileRealization.homeomorph

/-- Evaluation of `P.sourceTileHomeomorph` on `P.mkGlued t`. -/
@[simp]
theorem sourceTileHomeomorph_mkGlued [DiscreteTopology Γ] (t : P.Tile) :
    P.sourceTileHomeomorph (P.mkGlued t) = P.sourceMap t := by
  rw [sourceTileHomeomorph, TileRealization.homeomorph_apply, TileRealization.proj_mk,
    P.sourceTileRealization_rawMap]

/-- `P.sourceTileHomeomorph` is `Γ`-equivariant. -/
@[simp]
theorem sourceTileHomeomorph_gluedSmul [DiscreteTopology Γ] (g : Γ) (q : P.GluedSpace) :
    P.sourceTileHomeomorph (P.gluedSmul g q) = (g : PSL(2, ℝ)) • P.sourceTileHomeomorph q :=
  P.sourceTileRealization.homeomorph_gluedSmul g q

/-! ### 3. Global hexagon tiling and cuff-axis separation -/

/-- **Hexagon tiling covering**: the `Γ`-translates of `P.hex p` and their seam reflections cover
all of `ℍ`. -/
theorem tiling_cover [DiscreteTopology Γ] (z : ℍ) :
    ∃ (γ : Γ) (p : ι) (b : Bool) (x : (P.hex p).carrier), P.sourceMap ⟨γ, p, b, x⟩ = z := by
  obtain ⟨q, hq⟩ := P.sourceTileHomeomorph.surjective z
  refine P.gluedSpace_ind (motive := fun q ↦ P.sourceTileHomeomorph q = z →
      ∃ (γ : Γ) (p : ι) (b : Bool) (x : (P.hex p).carrier), P.sourceMap ⟨γ, p, b, x⟩ = z)
    (fun ⟨γ, p, b, x⟩ h ↦ ⟨γ, p, b, x, by simpa [P.sourceTileHomeomorph_mkGlued] using h⟩) q hq

/-- **Hexagon tiling interior disjointness**: distinct tiles map interiors of `P.hex p` to
disjoint subsets of `ℍ`. -/
theorem tiling_disjoint_interior [DiscreteTopology Γ]
    (γ₁ γ₂ : Γ) (p₁ p₂ : ι) (b₁ b₂ : Bool)
    (x₁ : (P.hex p₁).carrier) (x₂ : (P.hex p₂).carrier)
    (h1 : (x₁ : ℍ) ∈ interior (P.hex p₁).carrier)
    (heq : P.sourceMap ⟨γ₁, p₁, b₁, x₁⟩ = P.sourceMap ⟨γ₂, p₂, b₂, x₂⟩) :
    γ₁ = γ₂ ∧ p₁ = p₂ ∧ b₁ = b₂ := by
  have hmk : P.mkGlued ⟨γ₁, p₁, b₁, x₁⟩ = P.mkGlued ⟨γ₂, p₂, b₂, x₂⟩ :=
    P.sourceTileHomeomorph.injective (by simpa [P.sourceTileHomeomorph_mkGlued] using heq)
  have hmem : (γ₂, p₂, b₂) ∈ P.starTiles ⟨γ₁, p₁, b₁, x₁⟩ :=
    (P.mem_starTiles_iff _ _).2 ⟨x₂, hmk.symm⟩
  rw [(P.starTiles_interior γ₁ p₁ b₁ x₁ h1).1] at hmem
  simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  exact ⟨hmem.1.symm, hmem.2.1.symm, hmem.2.2.symm⟩

/-- **Exact cuff-axis intersection criterion**: two `Γ`-translates of cuff axes intersect if and
only if they lie in the same cyclic coset of the same cuff, or in the partner gluing coset. -/
theorem cuff_axis_inter_iff [DiscreteTopology Γ]
    (p₁ p₂ : ι) (s₁ s₂ : Fin 3) (γ₁ γ₂ : Γ) :
    (Set.range (geodesicLine ((γ₁ : PSL(2, ℝ)) * P.axis p₁ s₁)) ∩
      Set.range (geodesicLine ((γ₂ : PSL(2, ℝ)) * P.axis p₂ s₂))).Nonempty ↔
    (p₂ = p₁ ∧ s₂ = s₁ ∧ γ₁⁻¹ * γ₂ ∈ Subgroup.zpowers (P.gen p₁ s₁)) ∨
    (p₂ = P.partner p₁ s₁ ∧ s₂ = P.partnerSlot p₁ s₁ ∧
      ∃ k : ℤ, γ₂ = γ₁ * P.gen p₁ s₁ ^ k * P.glueElt p₁ s₁) := by
  constructor
  · rintro ⟨z, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
    obtain ⟨n₁, b₁, x₁, hx₁, hmap₁⟩ := P.exists_cuff_cover p₁ s₁ u₁
    obtain ⟨n₂, b₂, x₂, hx₂, hmap₂⟩ := P.exists_cuff_cover p₂ s₂ u₂
    set t₁ : P.Tile := ⟨γ₁ * P.gen p₁ s₁ ^ n₁ * (P.cuffBase p₁ s₁ b₁)⁻¹, p₁, b₁, x₁⟩
    set t₂ : P.Tile := ⟨γ₂ * P.gen p₂ s₂ ^ n₂ * (P.cuffBase p₂ s₂ b₂)⁻¹, p₂, b₂, x₂⟩
    have hsm₁ : P.sourceMap t₁ = z := by
      have h1 := P.sourceMap_tileSmul γ₁ ⟨P.gen p₁ s₁ ^ n₁ * (P.cuffBase p₁ s₁ b₁)⁻¹, p₁, b₁, x₁⟩
      rw [hmap₁] at h1
      have h1' : P.sourceMap t₁ = (γ₁ : PSL(2, ℝ)) • geodesicLine (P.axis p₁ s₁) u₁ := by
        simpa only [t₁, tileSmul_def, mul_assoc] using h1
      rw [h1', smul_geodesicLine, hu₁]
    have hsm₂ : P.sourceMap t₂ = z := by
      have h2 := P.sourceMap_tileSmul γ₂ ⟨P.gen p₂ s₂ ^ n₂ * (P.cuffBase p₂ s₂ b₂)⁻¹, p₂, b₂, x₂⟩
      rw [hmap₂] at h2
      have h2' : P.sourceMap t₂ = (γ₂ : PSL(2, ℝ)) • geodesicLine (P.axis p₂ s₂) u₂ := by
        simpa only [t₂, tileSmul_def, mul_assoc] using h2
      rw [h2', smul_geodesicLine, hu₂]
    have hmk : P.mkGlued t₁ = P.mkGlued t₂ :=
      P.sourceTileHomeomorph.injective
        (by rw [P.sourceTileHomeomorph_mkGlued, P.sourceTileHomeomorph_mkGlued, hsm₁, hsm₂])
    have ht₂_star : (γ₂ * P.gen p₂ s₂ ^ n₂ * (P.cuffBase p₂ s₂ b₂)⁻¹, p₂, b₂) ∈ P.starTiles t₁ :=
      (P.mem_starTiles_iff _ _).2 ⟨x₂, hmk.symm⟩
    obtain ⟨w₁, w₂, hz1, hz2, hstar⟩ :=
      P.starTiles_cuff_eq (γ₁ * P.gen p₁ s₁ ^ n₁ * (P.cuffBase p₁ s₁ b₁)⁻¹) p₁ b₁ x₁ s₁ hx₁
    rw [hstar] at ht₂_star
    have hg₀ : γ₁ * P.gen p₁ s₁ ^ n₁ * (P.cuffBase p₁ s₁ b₁)⁻¹ * P.cuffBase p₁ s₁ b₁ =
        γ₁ * P.gen p₁ s₁ ^ n₁ := by simp only [inv_mul_cancel_right]
    rw [hg₀] at ht₂_star hz1 hz2
    rcases ht₂_star with hleft | hright
    · left
      obtain ⟨m, bm, ⟨y₂, hy₂c, hy₂m⟩, hidx⟩ := (P.mem_cuffAxisStar_iff _ _ _ _ _).1 hleft
      simp only [Prod.mk.injEq] at hidx
      obtain ⟨hγ_eq, rfl, rfl⟩ := hidx
      have hy_eq : x₂ = y₂ := P.sourceMap_injective_on_tile
        (γ₂ * P.gen p₂ s₂ ^ n₂ * (P.cuffBase p₂ s₂ b₂)⁻¹) p₂ b₂
        (by dsimp only; rw [hsm₂, ← hsm₁, hz1, ← hy₂m, ← hγ_eq])
      subst hy_eq
      have hs_eq : s₂ = s₁ := by
        by_contra hne
        exact Set.disjoint_left.1 (disjoint_cuffSide (P.hex p₂) hne) hx₂ hy₂c
      subst hs_eq
      refine ⟨rfl, rfl, ?_⟩
      have hcancel : γ₂ * P.gen p₂ s₂ ^ n₂ = γ₁ * P.gen p₂ s₂ ^ n₁ * P.gen p₂ s₂ ^ m :=
        mul_right_cancel hγ_eq
      refine ⟨n₁ + m - n₂, ?_⟩
      have h2 : γ₁⁻¹ * γ₂ = P.gen p₂ s₂ ^ (n₁ + m - n₂) := by
        calc γ₁⁻¹ * γ₂
            = γ₁⁻¹ * (γ₂ * P.gen p₂ s₂ ^ n₂) * (P.gen p₂ s₂ ^ n₂)⁻¹ := by group
          _ = γ₁⁻¹ * (γ₁ * P.gen p₂ s₂ ^ n₁ * P.gen p₂ s₂ ^ m) * (P.gen p₂ s₂ ^ n₂)⁻¹ := by
              rw [hcancel]
          _ = P.gen p₂ s₂ ^ n₁ * P.gen p₂ s₂ ^ m * P.gen p₂ s₂ ^ (-n₂) := by
              rw [zpow_neg]; group
          _ = P.gen p₂ s₂ ^ (n₁ + m - n₂) := by rw [← zpow_add, ← zpow_add, sub_eq_add_neg]
      exact h2.symm
    · right
      obtain ⟨m, bm, ⟨y₂, hy₂c, hy₂m⟩, hidx⟩ := (P.mem_cuffAxisStar_iff _ _ _ _ _).1 hright
      simp only [Prod.mk.injEq] at hidx
      obtain ⟨hγ_eq, rfl, rfl⟩ := hidx
      have hy_eq : x₂ = y₂ := P.sourceMap_injective_on_tile
        (γ₂ * P.gen (P.partner p₁ s₁) s₂ ^ n₂ * (P.cuffBase (P.partner p₁ s₁) s₂ b₂)⁻¹)
        (P.partner p₁ s₁) b₂
        (by dsimp only; rw [hsm₂, ← hsm₁, hz2, ← hy₂m, ← hγ_eq])
      subst hy_eq
      have hs_eq : s₂ = P.partnerSlot p₁ s₁ := by
        by_contra hne
        exact Set.disjoint_left.1 (disjoint_cuffSide (P.hex (P.partner p₁ s₁)) hne) hx₂ hy₂c
      subst hs_eq
      refine ⟨rfl, rfl, ?_⟩
      have hcancel : γ₂ * P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁) ^ n₂ =
          γ₁ * P.gen p₁ s₁ ^ n₁ * P.glueElt p₁ s₁ *
            P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁) ^ m :=
        mul_right_cancel hγ_eq
      refine ⟨n₁ - (m - n₂), ?_⟩
      calc γ₂
          = (γ₂ * P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁) ^ n₂) *
              P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁) ^ (-n₂) := by
            rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
        _ = γ₁ * P.gen p₁ s₁ ^ n₁ * (P.glueElt p₁ s₁ *
              P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁) ^ (m - n₂)) := by
            rw [hcancel, mul_assoc (γ₁ * P.gen p₁ s₁ ^ n₁), mul_assoc (γ₁ * P.gen p₁ s₁ ^ n₁),
              mul_assoc (P.glueElt p₁ s₁), ← zpow_add, ← sub_eq_add_neg]
        _ = γ₁ * P.gen p₁ s₁ ^ (n₁ - (m - n₂)) * P.glueElt p₁ s₁ := by
            rw [P.glueElt_mul_gen_zpow p₁ s₁ (m - n₂), ← mul_assoc, mul_assoc γ₁, ← zpow_add,
              ← sub_eq_add_neg]
  · rintro (⟨rfl, rfl, ⟨k, hk⟩⟩ | ⟨rfl, rfl, ⟨k, rfl⟩⟩)
    · have hγ₂ : γ₂ = γ₁ * P.gen p₂ s₂ ^ k := by
        have := congrArg (γ₁ * ·) hk.symm; simpa [mul_assoc] using this
      refine ⟨(γ₂ : PSL(2, ℝ)) • geodesicLine (P.axis p₂ s₂) 0, ?_,
        ⟨0, by simp [smul_geodesicLine]⟩⟩
      refine ⟨(k : ℝ) * translationLength (P.isHyperbolic p₂ s₂), ?_⟩
      rw [hγ₂, Subgroup.coe_mul, ← smul_geodesicLine, mul_smul,
        P.gen_zpow_smul_geodesicLine_axis, zero_add]
    · have hrange := (P.glueElt_smul_axis_range p₁ s₁).1
      have h0 : geodesicLine ((P.glueElt p₁ s₁ : PSL(2, ℝ)) *
          P.axis (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) 0 ∈
          Set.range (geodesicLine (P.axis p₁ s₁)) := by
        rw [← hrange]; exact Set.mem_range_self 0
      obtain ⟨u, hu⟩ := h0
      refine ⟨((γ₁ * P.gen p₁ s₁ ^ k * P.glueElt p₁ s₁ : Γ) : PSL(2, ℝ)) •
          geodesicLine (P.axis (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) 0, ?_,
        ⟨0, by simp [smul_geodesicLine]⟩⟩
      refine ⟨u + (k : ℝ) * translationLength (P.isHyperbolic p₁ s₁), ?_⟩
      rw [← smul_geodesicLine, Subgroup.coe_mul, Subgroup.coe_mul, mul_smul, mul_smul,
        smul_geodesicLine (P.glueElt p₁ s₁ : PSL(2, ℝ)), ← hu,
        P.gen_zpow_smul_geodesicLine_axis]

/-- **Uniform positive collar separation**: there exists a single constant `δ > 0` separating every
pair of disjoint `Γ`-translates of cuff axes in `ℍ`. -/
theorem exists_pos_collar_sep [DiscreteTopology Γ] :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (p₁ p₂ : ι) (s₁ s₂ : Fin 3) (γ₁ γ₂ : Γ),
        Disjoint (Set.range (geodesicLine ((γ₁ : PSL(2, ℝ)) * P.axis p₁ s₁)))
          (Set.range (geodesicLine ((γ₂ : PSL(2, ℝ)) * P.axis p₂ s₂))) →
        ∀ z₁ ∈ Set.range (geodesicLine ((γ₁ : PSL(2, ℝ)) * P.axis p₁ s₁)),
        ∀ z₂ ∈ Set.range (geodesicLine ((γ₂ : PSL(2, ℝ)) * P.axis p₂ s₂)),
          δ ≤ dist z₁ z₂ := by
  let K : ι → Fin 3 → Set ℍ := fun p s ↦
    geodesicLine (P.axis p s) '' Icc 0 (translationLength (P.isHyperbolic p s))
  have hK_comp : ∀ p s, IsCompact (K p s) := fun p s ↦
    isCompact_Icc.image (isometry_geodesicLine (P.axis p s)).continuous
  have hK_ne : ∀ p s, (K p s).Nonempty := fun p s ↦
    ⟨geodesicLine (P.axis p s) 0, 0, ⟨le_rfl, (translationLength_pos _).le⟩, rfl⟩
  have hK_cover : ∀ (p : ι) (s : Fin 3) (z : ℍ),
      z ∈ Set.range (geodesicLine (P.axis p s)) →
      ∃ (n : ℤ) (y : ℍ), y ∈ K p s ∧ ((P.gen p s ^ n : Γ) : PSL(2, ℝ)) • y = z := by
    rintro p s _ ⟨u, rfl⟩
    set τ := translationLength (P.isHyperbolic p s)
    have hτ : 0 < τ := translationLength_pos (P.isHyperbolic p s)
    set n : ℤ := ⌊u / τ⌋
    refine ⟨n, geodesicLine (P.axis p s) (u - (n : ℝ) * τ), ⟨u - (n : ℝ) * τ, ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · have := (le_div_iff₀ hτ).1 (Int.floor_le (u / τ)); linarith
    · have := (div_lt_iff₀ hτ).1 (Int.lt_floor_add_one (u / τ)); linarith
    · rw [P.gen_zpow_smul_geodesicLine_axis]; congr 1; ring
  have hpair : ∀ (p₁ p₂ : ι) (s₁ s₂ : Fin 3),
      ∃ δ : ℝ, 0 < δ ∧
        ∀ (γ : Γ), Disjoint (Set.range (geodesicLine (P.axis p₁ s₁)))
            (Set.range (geodesicLine ((γ : PSL(2, ℝ)) * P.axis p₂ s₂))) →
          ∀ z₁ ∈ K p₁ s₁, ∀ z₂ ∈ Set.range (geodesicLine ((γ : PSL(2, ℝ)) * P.axis p₂ s₂)),
            δ ≤ dist z₁ z₂ := by
    intro p₁ p₂ s₁ s₂
    obtain ⟨R, hKR⟩ := (hK_comp p₁ s₁).isBounded.subset_closedBall (UpperHalfPlane.I : ℍ)
    set N₁ : Set ℍ := Metric.closedBall (UpperHalfPlane.I : ℍ) (R + 1)
    have hN₁_comp : IsCompact N₁ := isCompact_closedBall _ _
    have hN₁_sub : ∀ z₁ ∈ K p₁ s₁, ∀ z₂ : ℍ, dist z₁ z₂ ≤ 1 → z₂ ∈ N₁ := by
      intro z₁ hz₁ z₂ hd
      have h1 : dist z₁ UpperHalfPlane.I ≤ R := Metric.mem_closedBall.1 (hKR hz₁)
      rw [Metric.mem_closedBall]
      calc dist z₂ UpperHalfPlane.I ≤ dist z₂ z₁ + dist z₁ UpperHalfPlane.I := dist_triangle _ _ _
        _ = dist z₁ z₂ + dist z₁ UpperHalfPlane.I := by rw [dist_comm]
        _ ≤ 1 + R := add_le_add hd h1
        _ = R + 1 := add_comm _ _
    set S : Set Γ := {γ : Γ | ((γ : PSL(2, ℝ)) • K p₂ s₂ ∩ N₁).Nonempty ∧
      Disjoint (Set.range (geodesicLine (P.axis p₁ s₁)))
        (Set.range (geodesicLine ((γ : PSL(2, ℝ)) * P.axis p₂ s₂)))}
    have hS_fin : S.Finite :=
      (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (hK_comp p₂ s₂) hN₁_comp).subset
        (fun _ h ↦ h.1)
    have hγ_pos : ∀ γ ∈ S, ∃ d : ℝ, 0 < d ∧
        ∀ z₁ ∈ K p₁ s₁, ∀ z₂ ∈ Set.range (geodesicLine ((γ : PSL(2, ℝ)) * P.axis p₂ s₂)),
          d ≤ dist z₁ z₂ := by
      intro γ hγ
      set A : Set ℍ := Set.range (geodesicLine ((γ : PSL(2, ℝ)) * P.axis p₂ s₂))
      have hA_closed : IsClosed A :=
        (isometry_geodesicLine ((γ : PSL(2, ℝ)) * P.axis p₂ s₂)).isClosedEmbedding.isClosed_range
      have hA_ne : A.Nonempty := ⟨geodesicLine _ 0, Set.mem_range_self 0⟩
      obtain ⟨x₀, hx₀K, hx₀min⟩ := (hK_comp p₁ s₁).exists_isMinOn (hK_ne p₁ s₁)
        (Metric.continuous_infDist_pt A).continuousOn
      have hx₀_notA : x₀ ∉ A := by
        intro hxA
        obtain ⟨u, _, rfl⟩ := hx₀K
        exact Set.disjoint_left.1 hγ.2 (Set.mem_range_self u) hxA
      have hd_pos : 0 < Metric.infDist x₀ A :=
        (hA_closed.notMem_iff_infDist_pos hA_ne).1 hx₀_notA
      refine ⟨Metric.infDist x₀ A, hd_pos, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
      exact (hx₀min hz₁).trans (Metric.infDist_le_dist_of_mem hz₂)
    classical
    choose d hd_pos hd_le using hγ_pos
    let vals : Finset ℝ := insert 1 (hS_fin.toFinset.attach.image fun x ↦
      d x.val (hS_fin.mem_toFinset.1 x.property))
    have hvals_ne : vals.Nonempty := Finset.insert_nonempty _ _
    set δ : ℝ := vals.inf' hvals_ne id
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy'
      · norm_num
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hy'
        exact hd_pos x.val (hS_fin.mem_toFinset.1 x.property)
    have hδ_le1 : δ ≤ 1 := Finset.inf'_le id (Finset.mem_insert_self 1 _)
    refine ⟨δ, hδ_pos, fun γ hdisj z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    by_cases hle1 : dist z₁ z₂ ≤ 1
    · obtain ⟨u, hu⟩ := hz₂
      have hz₂_inv : ((γ : PSL(2, ℝ)))⁻¹ • z₂ ∈ Set.range (geodesicLine (P.axis p₂ s₂)) := by
        refine ⟨u, ?_⟩
        rw [← hu, ← smul_geodesicLine, inv_smul_smul]
      obtain ⟨m, y₂, hy₂K, hy₂eq⟩ := hK_cover p₂ s₂ _ hz₂_inv
      set γ' : Γ := γ * P.gen p₂ s₂ ^ m
      have haxis_eq : Set.range (geodesicLine ((γ' : PSL(2, ℝ)) * P.axis p₂ s₂)) =
          Set.range (geodesicLine ((γ : PSL(2, ℝ)) * P.axis p₂ s₂)) := by
        ext w; constructor <;> rintro ⟨t, rfl⟩
        · refine ⟨t + (m : ℝ) * translationLength (P.isHyperbolic p₂ s₂), ?_⟩
          rw [← smul_geodesicLine, ← smul_geodesicLine, Subgroup.coe_mul, mul_smul,
            P.gen_zpow_smul_geodesicLine_axis]
        · refine ⟨t - (m : ℝ) * translationLength (P.isHyperbolic p₂ s₂), ?_⟩
          rw [← smul_geodesicLine, ← smul_geodesicLine, Subgroup.coe_mul, mul_smul,
            P.gen_zpow_smul_geodesicLine_axis, sub_add_cancel]
      have hγ'_mem : γ' ∈ S := by
        refine ⟨⟨z₂, ?_, hN₁_sub z₁ hz₁ z₂ hle1⟩, by rwa [haxis_eq]⟩
        refine ⟨y₂, hy₂K, ?_⟩
        dsimp only
        rw [Subgroup.coe_mul, mul_smul, hy₂eq, smul_inv_smul]
      have hδ_le : δ ≤ d γ' hγ'_mem := by
        refine Finset.inf'_le id (Finset.mem_insert_of_mem ?_)
        exact Finset.mem_image.2 ⟨⟨γ', hS_fin.mem_toFinset.2 hγ'_mem⟩, Finset.mem_attach _ _, rfl⟩
      exact hδ_le.trans (hd_le γ' hγ'_mem z₁ hz₁ z₂ (by rw [haxis_eq]; exact ⟨u, hu⟩))
    · linarith
  classical
  let idxType := (ι × ι) × (Fin 3 × Fin 3)
  choose δp hδp_pos hδp_le using fun x : idxType ↦ hpair x.1.1 x.1.2 x.2.1 x.2.2
  have hne_univ : (Finset.univ : Finset idxType).Nonempty := Finset.univ_nonempty
  set δ : ℝ := (Finset.univ : Finset idxType).inf' hne_univ δp
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne_univ).2 fun x _ ↦ hδp_pos x
  refine ⟨δ, hδ_pos, fun p₁ p₂ s₁ s₂ γ₁ γ₂ hdisj z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hz₁_pull : ((γ₁ : PSL(2, ℝ)))⁻¹ • z₁ ∈ Set.range (geodesicLine (P.axis p₁ s₁)) := by
    obtain ⟨u, rfl⟩ := hz₁
    exact ⟨u, by rw [← smul_geodesicLine, inv_smul_smul]⟩
  obtain ⟨n, y₁, hy₁K, hy₁eq⟩ := hK_cover p₁ s₁ _ hz₁_pull
  set g : Γ := (P.gen p₁ s₁ ^ n)⁻¹ * γ₁⁻¹
  have hg_dist : dist ((g : PSL(2, ℝ)) • z₁) ((g : PSL(2, ℝ)) • z₂) = dist z₁ z₂ := dist_smul _ _ _
  have hgy₁ : (g : PSL(2, ℝ)) • z₁ = y₁ := by
    simp only [g, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, ← hy₁eq, inv_smul_smul]
  have hgy₂ : (g : PSL(2, ℝ)) • z₂ ∈
      Set.range (geodesicLine (((g * γ₂ : Γ) : PSL(2, ℝ)) * P.axis p₂ s₂)) := by
    obtain ⟨u, rfl⟩ := hz₂
    exact ⟨u, by simp [Subgroup.coe_mul, ← smul_geodesicLine, mul_smul]⟩
  have hdisj' : Disjoint (Set.range (geodesicLine (P.axis p₁ s₁)))
      (Set.range (geodesicLine (((g * γ₂ : Γ) : PSL(2, ℝ)) * P.axis p₂ s₂))) := by
    rw [Set.disjoint_left]
    rintro w ⟨u₁, rfl⟩ ⟨u₂, hu₂⟩
    have hw1 : (γ₁ : PSL(2, ℝ)) • ((P.gen p₁ s₁ ^ n : Γ) : PSL(2, ℝ)) •
        geodesicLine (P.axis p₁ s₁) u₁ ∈
        Set.range (geodesicLine ((γ₁ : PSL(2, ℝ)) * P.axis p₁ s₁)) := by
      rw [P.gen_zpow_smul_geodesicLine_axis, smul_geodesicLine]
      exact Set.mem_range_self _
    have hw2 : (γ₁ : PSL(2, ℝ)) • ((P.gen p₁ s₁ ^ n : Γ) : PSL(2, ℝ)) •
        geodesicLine (P.axis p₁ s₁) u₁ ∈
        Set.range (geodesicLine ((γ₂ : PSL(2, ℝ)) * P.axis p₂ s₂)) := by
      refine ⟨u₂, ?_⟩
      rw [← smul_geodesicLine, Subgroup.coe_mul, mul_smul] at hu₂
      have hact := congrArg (((g : PSL(2, ℝ)))⁻¹ • ·) hu₂
      rw [inv_smul_smul] at hact
      have hginv : ((g : PSL(2, ℝ)))⁻¹ =
          (γ₁ : PSL(2, ℝ)) * ((P.gen p₁ s₁ ^ n : Γ) : PSL(2, ℝ)) := by
        simp [g, Subgroup.coe_mul, mul_inv_rev]
      rw [hginv, mul_smul] at hact
      simpa only [← smul_geodesicLine] using hact
    exact Set.disjoint_left.1 hdisj hw1 hw2
  have hle : δ ≤ δp ((p₁, p₂), (s₁, s₂)) := Finset.inf'_le δp (Finset.mem_univ _)
  rw [← hg_dist, hgy₁]
  exact hle.trans (hδp_le ((p₁, p₂), (s₁, s₂)) (g * γ₂) hdisj' y₁ hy₁K _ hgy₂)

end
end
end PantsDecomposition
end TauCeti.UpperHalfPlane
