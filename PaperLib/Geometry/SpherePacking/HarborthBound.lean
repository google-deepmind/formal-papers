module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarOuterCycle
public import PaperLib.Geometry.Polygon.EarClipping
public import PaperLib.Geometry.Polygon.InteriorSector
public import PaperLib.Geometry.SpherePacking.PennyGraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Harborth's Edge Bound for Planar Penny Graphs

Harborth's theorem (1974): every nonempty finite planar penny graph `G` on `n ≥ 1` vertices has at
most `3n - √(12n - 3)` edges, hence at most `⌊3n - √(12n - 3)⌋₊` edges (and `|E(G)| ≤ 3n` with
`12n - 3 ≤ (3n - |E(G)|)²`). Exact attainment on hexagonal-ball penny graphs is established in
`PaperLib.Geometry.SpherePacking.HexagonalBall`.

## Main declarations

- **Harborth's upper bound**: `EuclideanGeometry.IsPlanarPennyGraph.edgeSet_ncard_le_real`,
  `EuclideanGeometry.IsPlanarPennyGraph.edgeSet_ncard_le_nat_floor`,
  `EuclideanGeometry.IsPlanarPennyGraph.harborth_sq_bound`.

## References

* Cédric Lorand, *K5 and K3,3 are Toroidal Penny Graphs*, arXiv:2410.10673 (2024) (source
  licensed under CC0 1.0).
-/

@[expose] public section

namespace EuclideanGeometry

open Complex ChenYuPlanar Function Metric Polygon Set SimpleGraph
open scoped Real

/-! ### 1. Angle-spacing lemmas and degree bounds on planar penny graphs -/

section DegreeBounds

private lemma card_sub_one_mul_le_of_mem_Icc_pairwise {s : Finset ℝ} {α δ : ℝ}
    (_hδ : 0 ≤ δ) (hne : s.Nonempty) (hmem : ∀ x ∈ s, 0 ≤ x ∧ x ≤ α)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ |x - y|) :
    ((s.card : ℝ) - 1) * δ ≤ α := by
  classical
  suffices ∀ (n : ℕ) (t : Finset ℝ) (β : ℝ), t.card = n → t.Nonempty →
      (∀ x ∈ t, 0 ≤ x ∧ x ≤ β) → (∀ x ∈ t, ∀ y ∈ t, x ≠ y → δ ≤ |x - y|) →
      ((n : ℝ) - 1) * δ ≤ β from
    this s.card s α rfl hne hmem hsep
  intro n
  induction n with
  | zero => intro t _ hcard hne'; exact absurd hne'.card_pos (by omega)
  | succ m ih =>
    intro t β hcard hne' ht hsep'
    rcases m with _ | m'
    · obtain ⟨x, hx⟩ := hne'
      have hx0 := (ht x hx).1
      have hxβ := (ht x hx).2
      rw [Nat.cast_one, sub_self, zero_mul]
      exact hx0.trans hxβ
    · let a := t.min' hne'
      have ha_mem : a ∈ t := Finset.min'_mem t hne'
      have ha_le : ∀ y ∈ t, a ≤ y := fun y hy ↦ Finset.min'_le t y hy
      let t' : Finset ℝ := (t.erase a).image (fun y ↦ y - (a + δ))
      have ht'_ne : t'.Nonempty := by
        have hcard1 : 1 < t.card := by omega
        obtain ⟨y₁, hy₁, y₂, hy₂, hne12⟩ := Finset.one_lt_card.mp hcard1
        rcases eq_or_ne y₁ a with rfl | hne1
        · exact ⟨y₂ - (a + δ), Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne12.symm, hy₂⟩)⟩
        · exact ⟨y₁ - (a + δ), Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne1, hy₁⟩)⟩
      have hcard_erase : (t.erase a).card = m' + 1 := by
        rw [Finset.card_erase_of_mem ha_mem, hcard]
        omega
      have ht'_card : t'.card = m' + 1 := by
        rw [Finset.card_image_of_injective _ (fun x y hxy ↦ by linarith), hcard_erase]
      have ht'_mem : ∀ z ∈ t', 0 ≤ z ∧ z ≤ β - (a + δ) := by
        rintro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hya, hyt⟩ := Finset.mem_erase.mp hy
        have hay := ha_le y hyt
        have hsep_ay := hsep' y hyt a ha_mem hya
        rw [abs_of_nonneg (sub_nonneg.mpr hay)] at hsep_ay
        exact ⟨by linarith, by linarith [(ht y hyt).2]⟩
      have ht'_sep : ∀ z₁ ∈ t', ∀ z₂ ∈ t', z₁ ≠ z₂ → δ ≤ |z₁ - z₂| := by
        rintro z₁ hz₁ z₂ hz₂ hne12
        obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hz₁
        obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hz₂
        obtain ⟨_, hy₁t⟩ := Finset.mem_erase.mp hy₁
        obtain ⟨_, hy₂t⟩ := Finset.mem_erase.mp hy₂
        have hyne : y₁ ≠ y₂ := fun hEq ↦ hne12 (by subst hEq; rfl)
        simpa [sub_sub_sub_cancel_right] using hsep' y₁ hy₁t y₂ hy₂t hyne
      have hIH := ih t' (β - (a + δ)) ht'_card ht'_ne ht'_mem ht'_sep
      have ha0 := (ht a ha_mem).1
      push_cast at hIH ⊢
      linarith

private lemma cos_ccwAngle_sub_le_half {u v₁ v₂ : ℂ} (hu : ‖u‖ = 1)
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (hsep : 1 ≤ ‖v₁ - v₂‖) :
    Real.cos (ccwAngle u v₁ - ccwAngle u v₂) ≤ 1 / 2 := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  set θ₁ := ccwAngle u v₁
  set θ₂ := ccwAngle u v₂
  have hv₁_eq : v₁ = u * Complex.exp ((θ₁ : ℂ) * I) := by
    have h1 := norm_mul_exp_ccwAngle_mul_I u v₁
    have hnorm : ‖v₁ / u‖ = 1 := by rw [norm_div, hv₁, hu, div_one]
    rw [hnorm, Complex.ofReal_one, one_mul] at h1
    exact ((div_eq_iff hu0).mp h1.symm).trans (mul_comm _ _)
  have hv₂_eq : v₂ = u * Complex.exp ((θ₂ : ℂ) * I) := by
    have h2 := norm_mul_exp_ccwAngle_mul_I u v₂
    have hnorm : ‖v₂ / u‖ = 1 := by rw [norm_div, hv₂, hu, div_one]
    rw [hnorm, Complex.ofReal_one, one_mul] at h2
    exact ((div_eq_iff hu0).mp h2.symm).trans (mul_comm _ _)
  have hdiff_sq : 1 ≤ ‖Complex.exp ((θ₁ : ℂ) * I) - Complex.exp ((θ₂ : ℂ) * I)‖ ^ 2 := by
    have h1 : 1 ≤ ‖v₁ - v₂‖ ^ 2 := by nlinarith
    rw [hv₁_eq, hv₂_eq, ← mul_sub, norm_mul, hu, one_mul] at h1
    exact h1
  have hid : ‖Complex.exp ((θ₁ : ℂ) * I) - Complex.exp ((θ₂ : ℂ) * I)‖ ^ 2 =
      2 - 2 * Real.cos (θ₁ - θ₂) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    have h1 := Real.sin_sq_add_cos_sq θ₁
    have h2 := Real.sin_sq_add_cos_sq θ₂
    have hsub := Real.cos_sub θ₁ θ₂
    nlinarith
  linarith

private lemma pi_div_three_le_abs_ccwAngle_sub {u v₁ v₂ : ℂ} (hu : ‖u‖ = 1)
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (hsep : 1 ≤ ‖v₁ - v₂‖) :
    π / 3 ≤ |ccwAngle u v₁ - ccwAngle u v₂| := by
  have hcos := cos_ccwAngle_sub_le_half hu hv₁ hv₂ hsep
  by_contra hlt
  push Not at hlt
  have hcos_gt : Real.cos (π / 3) < Real.cos |ccwAngle u v₁ - ccwAngle u v₂| :=
    Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hlt
  rw [Real.cos_abs, Real.cos_pi_div_three] at hcos_gt
  linarith

private lemma two_pi_sub_pi_div_three_ge {u v₁ v₂ : ℂ} (hu : ‖u‖ = 1)
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (hsep : 1 ≤ ‖v₁ - v₂‖) :
    ccwAngle u v₁ - ccwAngle u v₂ ≤ 2 * π - π / 3 := by
  have hcos : Real.cos (2 * π - (ccwAngle u v₁ - ccwAngle u v₂)) ≤ 1 / 2 := by
    rw [Real.cos_two_pi_sub]
    exact cos_ccwAngle_sub_le_half hu hv₁ hv₂ hsep
  by_contra hlt
  push Not at hlt
  have hlt1 : ccwAngle u v₁ - ccwAngle u v₂ < 2 * π := by
    linarith [ccwAngle_lt_two_pi u v₁, ccwAngle_nonneg u v₂]
  have hpos1 : 0 < 2 * π - (ccwAngle u v₁ - ccwAngle u v₂) := by linarith
  have hlt_pi3 : 2 * π - (ccwAngle u v₁ - ccwAngle u v₂) < π / 3 := by linarith
  have hcos_gt : Real.cos (π / 3) < Real.cos (2 * π - (ccwAngle u v₁ - ccwAngle u v₂)) :=
    Real.strictAntiOn_cos ⟨hpos1.le, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hlt_pi3
  rw [Real.cos_pi_div_three] at hcos_gt
  linarith

private lemma degree_le_six_of_unit_penny {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ν : V → ℂ} (h : IsPennyEmbedding G (1 / 2) ν) (v : V) :
    G.degree v ≤ 6 := by
  classical
  by_cases h0 : (G.neighborFinset v).Nonempty
  · obtain ⟨w₀, hw₀⟩ := h0
    have hw₀_adj : G.Adj v w₀ := (G.mem_neighborFinset v w₀).mp hw₀
    let u₀ : ℂ := ν w₀ - ν v
    have hu₀ : ‖u₀‖ = 1 := by
      rw [← dist_eq_norm, _root_.dist_comm]
      have := h.dist_eq_of_adj hw₀_adj
      linarith
    let S' : Finset V := (G.neighborFinset v).erase w₀
    by_cases hS' : S'.Nonempty
    · let θ : V → ℝ := fun w ↦ ccwAngle u₀ (ν w - ν v) - π / 3
      have hinj : Set.InjOn θ (S' : Set V) := by
        intro x hx y hy hxy
        by_contra hne
        have hx' : x ∈ G.neighborFinset v := (Finset.mem_erase.mp hx).2
        have hy' : y ∈ G.neighborFinset v := (Finset.mem_erase.mp hy).2
        have hxn : ‖ν x - ν v‖ = 1 := by
          rw [← dist_eq_norm, _root_.dist_comm]
          have := h.dist_eq_of_adj ((G.mem_neighborFinset v x).mp hx')
          linarith
        have hyn : ‖ν y - ν v‖ = 1 := by
          rw [← dist_eq_norm, _root_.dist_comm]
          have := h.dist_eq_of_adj ((G.mem_neighborFinset v y).mp hy')
          linarith
        have hsep : 1 ≤ ‖(ν x - ν v) - (ν y - ν v)‖ := by
          rw [show (ν x - ν v) - (ν y - ν v) = ν x - ν y by abel, ← dist_eq_norm]
          have := h.two_mul_le_dist hne
          linarith
        have hpi := pi_div_three_le_abs_ccwAngle_sub hu₀ hxn hyn hsep
        have hsub : θ x - θ y = ccwAngle u₀ (ν x - ν v) - ccwAngle u₀ (ν y - ν v) := by
          simp only [θ]; ring
        rw [hxy, sub_self] at hsub
        rw [← hsub, abs_zero] at hpi
        linarith [Real.pi_pos]
      let T : Finset ℝ := S'.image θ
      have hT_ne : T.Nonempty := hS'.image θ
      have hT_mem : ∀ r ∈ T, 0 ≤ r ∧ r ≤ 4 * π / 3 := by
        rintro r hr
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨hw_ne, hw_mem⟩ := Finset.mem_erase.mp hw
        have hwn : ‖ν w - ν v‖ = 1 := by
          rw [← dist_eq_norm, _root_.dist_comm]
          have := h.dist_eq_of_adj ((G.mem_neighborFinset v w).mp hw_mem)
          linarith
        have hsep : 1 ≤ ‖(ν w - ν v) - u₀‖ := by
          rw [show (ν w - ν v) - u₀ = ν w - ν w₀ by simp [u₀], ← dist_eq_norm]
          have := h.two_mul_le_dist hw_ne
          linarith
        have h1 := pi_div_three_le_abs_ccwAngle_sub hu₀ hwn hu₀ hsep
        rw [ccwAngle_self, sub_zero, abs_of_nonneg (ccwAngle_nonneg _ _)] at h1
        have h2 := two_pi_sub_pi_div_three_ge hu₀ hwn hu₀ hsep
        rw [ccwAngle_self, sub_zero] at h2
        exact ⟨by simp only [θ]; linarith, by simp only [θ]; linarith⟩
      have hT_sep : ∀ r₁ ∈ T, ∀ r₂ ∈ T, r₁ ≠ r₂ → π / 3 ≤ |r₁ - r₂| := by
        rintro r₁ hr₁ r₂ hr₂ hne
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr₁
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr₂
        have hxy : x ≠ y := fun hEq ↦ hne (congrArg θ hEq)
        have hx' : x ∈ G.neighborFinset v := (Finset.mem_erase.mp hx).2
        have hy' : y ∈ G.neighborFinset v := (Finset.mem_erase.mp hy).2
        have hxn : ‖ν x - ν v‖ = 1 := by
          rw [← dist_eq_norm, _root_.dist_comm]
          have := h.dist_eq_of_adj ((G.mem_neighborFinset v x).mp hx')
          linarith
        have hyn : ‖ν y - ν v‖ = 1 := by
          rw [← dist_eq_norm, _root_.dist_comm]
          have := h.dist_eq_of_adj ((G.mem_neighborFinset v y).mp hy')
          linarith
        have hsep : 1 ≤ ‖(ν x - ν v) - (ν y - ν v)‖ := by
          rw [show (ν x - ν v) - (ν y - ν v) = ν x - ν y by abel, ← dist_eq_norm]
          have := h.two_mul_le_dist hxy
          linarith
        simpa [θ] using pi_div_three_le_abs_ccwAngle_sub hu₀ hxn hyn hsep
      have hbound := card_sub_one_mul_le_of_mem_Icc_pairwise (by positivity) hT_ne hT_mem hT_sep
      have hT_card : T.card = S'.card := Finset.card_image_of_injOn hinj
      have hS'_card : S'.card = G.degree v - 1 := by
        rw [Finset.card_erase_of_mem hw₀, G.card_neighborFinset_eq_degree]
      have hle_real : ((S'.card : ℝ) - 1) ≤ 4 := by
        rw [← hT_card]
        nlinarith [Real.pi_pos]
      have hle_nat : S'.card ≤ 5 := by
        have : (S'.card : ℝ) ≤ 5 := by linarith
        exact_mod_cast this
      have hdeg_pos : 1 ≤ G.degree v := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w₀, hw₀⟩
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hS'
      have hcard : S'.card = 0 := by rw [hS', Finset.card_empty]
      rw [Finset.card_erase_of_mem hw₀, G.card_neighborFinset_eq_degree] at hcard
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at h0
    rw [← G.card_neighborFinset_eq_degree, h0, Finset.card_empty]
    omega

private lemma isSimple_polygon_of_isOuterCycleDrawing {V : Type*} {G : SimpleGraph V}
    {ν : V → ℂ} (hD : G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    {C : List V} (hC : IsSimpleCycle G C) :
    (⟨fun i : Fin C.length ↦ ν (C[i])⟩ : Polygon ℂ C.length).IsSimple ℝ := by
  let poly : Polygon ℂ C.length := ⟨fun i ↦ ν (C[i])⟩
  have hlen : 3 ≤ C.length := hC.2.1
  have hrot : ∀ i : Fin C.length, (finRotate C.length i).val = (i.val + 1) % C.length := by
    intro i
    rw [finRotate_apply, Fin.val_add, Fin.val_one']
    rw [Nat.mod_eq_of_lt (by omega : 1 < C.length)]
  refine ⟨fun i hEq ↦ ?_, fun i j x hij hi hj ↦ ?_⟩
  · have hEq' := hD.injective_vertex hEq
    have hid : i.val = (finRotate C.length i).val :=
      (hC.1.getElem_inj_iff (i := i.val) (j := (finRotate C.length i).val)).mp hEq'
    rw [hrot i] at hid
    have hi_lt := i.isLt
    rcases Nat.lt_or_ge (i.val + 1) C.length with hi1 | hi1
    · rw [Nat.mod_eq_of_lt hi1] at hid; omega
    · have hi_eq : i.val + 1 = C.length := by omega
      rw [hi_eq, Nat.mod_self] at hid; omega
  · have hadj_i : G.Adj C[i.val] C[(finRotate C.length i).val] := by
      convert hC.2.2 i.val i.isLt using 2
      exact hrot i
    have hadj_j : G.Adj C[j.val] C[(finRotate C.length j).val] := by
      convert hC.2.2 j.val j.isLt using 2
      exact hrot j
    have hseg_eq : ∀ k : Fin C.length, poly.edgeSet ℝ k =
        Set.range (_root_.Path.segment (ν C[k.val]) (ν C[(finRotate C.length k).val])) := by
      intro k
      rw [_root_.Path.range_segment, Polygon.edgeSet, affineSegment_eq_segment]
      rfl
    have hx_i :
        x ∈ Set.range (_root_.Path.segment (ν C[i.val]) (ν C[(finRotate C.length i).val])) := by
      simpa only [← hseg_eq i] using hi
    have hx_j :
        x ∈ Set.range (_root_.Path.segment (ν C[j.val]) (ν C[(finRotate C.length j).val])) := by
      simpa only [← hseg_eq j] using hj
    have hne_e : s(C[i.val], C[(finRotate C.length i).val]) ≠
        s(C[j.val], C[(finRotate C.length j).val]) := by
      intro hEqE
      rcases Sym2.eq_iff.mp hEqE with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hij (Fin.ext ((hC.1.getElem_inj_iff).mp h1))
      · have hi1 := (hC.1.getElem_inj_iff).mp h1
        have hi2 := (hC.1.getElem_inj_iff).mp h2
        rw [hrot j] at hi1
        rw [hrot i] at hi2
        have hi_lt := i.isLt
        have hj_lt := j.isLt
        rcases Nat.lt_or_ge (i.val + 1) C.length with hi1' | hi1' <;>
          rcases Nat.lt_or_ge (j.val + 1) C.length with hj1' | hj1'
        · rw [Nat.mod_eq_of_lt hj1'] at hi1; rw [Nat.mod_eq_of_lt hi1'] at hi2; omega
        · have hj_eq : j.val + 1 = C.length := by omega
          rw [hj_eq, Nat.mod_self] at hi1; rw [Nat.mod_eq_of_lt hi1'] at hi2; omega
        · have hi_eq : i.val + 1 = C.length := by omega
          rw [Nat.mod_eq_of_lt hj1'] at hi1; rw [hi_eq, Nat.mod_self] at hi2; omega
        · have hi_eq : i.val + 1 = C.length := by omega
          have hj_eq : j.val + 1 = C.length := by omega
          rw [hj_eq, Nat.mod_self] at hi1; rw [hi_eq, Nat.mod_self] at hi2; omega
    obtain ⟨h1, h2⟩ := hD.endpoints_of_mem_inter_range hadj_i hadj_j hne_e hx_i hx_j
    rcases h1 with hxa | hxb
    · rcases h2 with hxc | hxd
      · exfalso
        have hEqV := hD.injective_vertex (hxa.symm.trans hxc)
        exact hij (Fin.ext ((hC.1.getElem_inj_iff).mp hEqV))
      · right
        have hEqV := hD.injective_vertex (hxa.symm.trans hxd)
        have hidx : i = finRotate C.length j :=
          Fin.ext ((hC.1.getElem_inj_iff).mp hEqV)
        exact ⟨hidx, hxa⟩
    · rcases h2 with hxc | hxd
      · left
        have hEqV := hD.injective_vertex (hxb.symm.trans hxc)
        have hidx : j = finRotate C.length i :=
          Fin.ext ((hC.1.getElem_inj_iff).mp hEqV.symm)
        exact ⟨hidx, by simpa [poly, hidx] using hxb⟩
      · exfalso
        have hEqV := hD.injective_vertex (hxb.symm.trans hxd)
        have hidx : finRotate C.length i = finRotate C.length j :=
          Fin.ext ((hC.1.getElem_inj_iff).mp hEqV)
        exact hij ((finRotate C.length).injective hidx)

private lemma boundary_eq_cycleCurve {V : Type*} {G : SimpleGraph V}
    {ν : V → ℂ} {C : List V} (hC : IsSimpleCycle G C) :
    (⟨fun i : Fin C.length ↦ ν (C[i])⟩ : Polygon ℂ C.length).boundary ℝ =
      @cycleCurve V G ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) C := by
  let poly : Polygon ℂ C.length := ⟨fun i ↦ ν (C[i])⟩
  have hlen : 3 ≤ C.length := hC.2.1
  have hrot : ∀ i : Fin C.length, (finRotate C.length i).val = (i.val + 1) % C.length := by
    intro i
    rw [finRotate_apply, Fin.val_add, Fin.val_one']
    rw [Nat.mod_eq_of_lt (by omega : 1 < C.length)]
  ext z
  simp only [Polygon.boundary, Set.mem_iUnion, mem_cycleCurve_iff, Polygon.edgeSet,
    affineSegment_eq_segment]
  constructor
  · rintro ⟨i, hz⟩
    refine ⟨C[i.val], C[(finRotate C.length i).val], ?_, ?_, ?_⟩
    · convert hC.2.2 i.val i.isLt using 2; exact hrot i
    · refine ⟨i.val, i.isLt, ?_⟩
      congr 1; simp only [hrot i]
    · rwa [_root_.Path.range_segment]
  · rintro ⟨u, v, _, ⟨i, hi, hEq⟩, hz⟩
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [_root_.Path.range_segment] at hz
    have hC_rot : C[(finRotate C.length ⟨i, hi⟩).val] =
        C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
      simp only [hrot ⟨i, hi⟩]
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change z ∈ segment ℝ (ν C[i]) (ν C[(finRotate C.length ⟨i, hi⟩).val])
      rwa [hC_rot]
    · change z ∈ segment ℝ (ν C[i]) (ν C[(finRotate C.length ⟨i, hi⟩).val])
      rw [hC_rot, segment_symm]
      exact hz

private lemma list_reverse_rotate_getElem {V : Type*} (C : List V) (hC : 1 ≤ C.length)
    (i : Fin C.length) :
    (C.reverse.rotate (C.length - 1))[i.val]'(by simp) = C[(-i).val] := by
  have : NeZero C.length := ⟨by omega⟩
  rw [List.getElem_rotate, List.getElem_reverse]
  simp only [List.length_reverse]
  congr 1
  rcases eq_or_ne i 0 with rfl | hi0
  · simp [Nat.mod_eq_of_lt (by omega : C.length - 1 < C.length)]
  · have hi : i.val < C.length := i.isLt
    have hi_pos : 0 < i.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi0)
    have hmod1 : (i.val + (C.length - 1)) % C.length = i.val - 1 := by
      have h1 : i.val + (C.length - 1) = C.length + (i.val - 1) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod1, Fin.val_neg, ite_eq_right_iff.mpr (fun h ↦ absurd h hi0)]
    omega

private lemma path_segment_image_Ioo_harborth (a b : ℂ) :
    _root_.Path.segment a b '' Set.Ioo (0 : unitInterval) 1 = openSegment ℝ a b := by
  ext z
  simp only [Set.mem_image, Set.mem_Ioo, _root_.Path.segment_apply, AffineMap.lineMap_apply_module,
    openSegment_eq_image, Subtype.exists]
  constructor
  · rintro ⟨t, _, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨t, ⟨Subtype.mk_lt_mk.mp ht0, Subtype.mk_lt_mk.mp ht1⟩, by simp [sub_smul, one_smul]⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨t, ⟨ht0.le, ht1.le⟩, ⟨Subtype.mk_lt_mk.mpr ht0, Subtype.mk_lt_mk.mpr ht1⟩,
      by simp [sub_smul, one_smul]⟩

private lemma degree_le_on_outer_cycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ν : V → ℂ} (h : IsPennyEmbedding G (1 / 2) ν)
    (_hD : G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    {C : List V} (hO : IsOuterCycleDrawing G ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) C)
    (hpos : (⟨fun i : Fin C.length ↦ ν (C[i])⟩ : Polygon ℂ C.length).IsPositivelyOriented)
    (i : Fin C.length) :
    ((G.degree C[i.val] : ℝ) - 1) * (π / 3) ≤
      (⟨fun i : Fin C.length ↦ ν (C[i])⟩ : Polygon ℂ C.length).interiorAngle i := by
  classical
  let k : ℕ := C.length
  let poly : Polygon ℂ k := ⟨fun j ↦ ν (C[j])⟩
  have hk3 : 3 ≤ k := hO.cycle.2.1
  have hrot : ∀ j : Fin k, (finRotate k j).val = (j.val + 1) % k := fun j ↦ by
    rw [finRotate_apply, Fin.val_add, Fin.val_one']
    rw [Nat.mod_eq_of_lt (by omega : 1 < k)]
  let iNext : Fin k := finRotate k i
  let iPrev : Fin k := (finRotate k).symm i
  have hiNext : i = finRotate k iPrev := ((finRotate k).apply_symm_apply i).symm
  let v : V := C[i.val]
  let vNext : V := C[iNext.val]
  let vPrev : V := C[iPrev.val]
  have hadj_next : G.Adj v vNext := by
    convert hO.cycle.2.2 i.val i.isLt using 2; exact hrot i
  have hadj_prev : G.Adj vPrev v := by
    have h1 := hO.cycle.2.2 iPrev.val iPrev.isLt
    have h2 : i.val = (iPrev.val + 1) % k := by rw [← hrot iPrev, ← hiNext]
    simpa [vPrev, v, h2] using h1
  let uOut : ℂ := poly.outVec i
  let vIn : ℂ := poly.inVec i
  have huOut_eq : uOut = ν vNext - ν v := by
    dsimp only [uOut]; rw [Polygon.outVec_def]; rfl
  have hvIn_eq : vIn = ν vPrev - ν v := by
    dsimp only [vIn]; rw [Polygon.inVec_def]; rfl
  have huOut0 : uOut ≠ 0 := hpos.isSimple.outVec_ne_zero i
  have hvIn0 : vIn ≠ 0 := hpos.isSimple.inVec_ne_zero i
  have huOut_norm : ‖uOut‖ = 1 := by
    rw [huOut_eq, ← dist_eq_norm, _root_.dist_comm]
    have := h.dist_eq_of_adj hadj_next
    linarith
  have hα_def : poly.interiorAngle i = ccwAngle uOut vIn := by rw [Polygon.interiorAngle_def]
  let θ : V → ℝ := fun w ↦ ccwAngle uOut (ν w - ν v)
  have hθ_inj : Set.InjOn θ (G.neighborFinset v : Set V) := by
    intro x hx y hy hxy
    by_contra hne
    have hxn : ‖ν x - ν v‖ = 1 := by
      rw [← dist_eq_norm, _root_.dist_comm]
      have := h.dist_eq_of_adj ((G.mem_neighborFinset v x).mp hx)
      linarith
    have hyn : ‖ν y - ν v‖ = 1 := by
      rw [← dist_eq_norm, _root_.dist_comm]
      have := h.dist_eq_of_adj ((G.mem_neighborFinset v y).mp hy)
      linarith
    have hsep : 1 ≤ ‖(ν x - ν v) - (ν y - ν v)‖ := by
      rw [show (ν x - ν v) - (ν y - ν v) = ν x - ν y by abel, ← dist_eq_norm]
      have := h.two_mul_le_dist hne
      linarith
    have hpi := pi_div_three_le_abs_ccwAngle_sub huOut_norm hxn hyn hsep
    rw [show θ x = ccwAngle uOut (ν x - ν v) from rfl,
      show θ y = ccwAngle uOut (ν y - ν v) from rfl] at hxy
    rw [hxy, sub_self, abs_zero] at hpi
    linarith [Real.pi_pos]
  let T : Finset ℝ := (G.neighborFinset v).image θ
  have hT_ne : T.Nonempty :=
    ⟨θ vNext, Finset.mem_image_of_mem _ ((G.mem_neighborFinset v vNext).mpr hadj_next)⟩
  have hT_mem : ∀ r ∈ T, 0 ≤ r ∧ r ≤ poly.interiorAngle i := by
    rintro r hr
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hr
    have hadjw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    by_cases hw_next : w = vNext
    · subst hw_next
      have h0 : θ vNext = 0 := by
        simp only [θ, ← huOut_eq, ccwAngle_self]
      rw [h0]
      exact ⟨le_rfl, (hα_def ▸ ccwAngle_nonneg uOut vIn)⟩
    · by_cases hw_prev : w = vPrev
      · subst hw_prev
        have ha : θ vPrev = poly.interiorAngle i := by
          simp only [θ, ← hvIn_eq, ← hα_def]
        rw [ha]
        exact ⟨hα_def ▸ ccwAngle_nonneg uOut vIn, le_rfl⟩
      · have hnotC : s(v, w) ∉ cycleEdgeSet C := by
          rintro ⟨j, hj, hEq⟩
          have hj_lt : j < k := hj
          have hmod_lt : (j + 1) % k < k := Nat.mod_lt _ (by omega)
          rcases Sym2.eq_iff.mp hEq with ⟨hvj, hwj⟩ | ⟨hvj, hwj⟩
          · have hji : j = i.val := (hO.cycle.1.getElem_inj_iff).mp hvj.symm
            apply hw_next
            have hC_eq : C[(j + 1) % C.length] = C[iNext.val] := by
              congr 1
              rw [hji]
              exact (hrot i).symm
            exact hwj.trans hC_eq
          · have hji : (j + 1) % k = i.val := (hO.cycle.1.getElem_inj_iff).mp hvj.symm
            have hjp : j = iPrev.val := by
              have hiPrev_eq : (iPrev.val + 1) % k = i.val := by rw [← hrot iPrev, ← hiNext]
              have := iPrev.isLt
              rcases Nat.lt_or_ge (j + 1) k with hj1 | hj1 <;>
                rcases Nat.lt_or_ge (iPrev.val + 1) k with hp1 | hp1
              · rw [Nat.mod_eq_of_lt hj1] at hji
                rw [Nat.mod_eq_of_lt hp1] at hiPrev_eq
                omega
              · have hp_eq : iPrev.val + 1 = k := by omega
                rw [hp_eq, Nat.mod_self] at hiPrev_eq
                rw [Nat.mod_eq_of_lt hj1] at hji
                omega
              · have hj_eq : j + 1 = k := by omega
                rw [hj_eq, Nat.mod_self] at hji
                rw [Nat.mod_eq_of_lt hp1] at hiPrev_eq
                omega
              · have hj_eq : j + 1 = k := by omega
                have hp_eq : iPrev.val + 1 = k := by omega
                rw [hj_eq, Nat.mod_self] at hji
                rw [hp_eq, Nat.mod_self] at hiPrev_eq
                omega
            apply hw_prev
            exact hwj.trans (by simp only [hjp]; rfl)
        have hsub_in : openSegment ℝ (ν v) (ν w) ⊆ poly.interiorRegion := by
          rw [← path_segment_image_Ioo_harborth, Polygon.interiorRegion_def,
            boundary_eq_cycleCurve hO.cycle]
          intro z hz
          have hz' := TauCeti.mem_jordanInside_iff.mp
            (hO.edge_image_Ioo_subset_jordanInside hadjw hnotC hz)
          exact ⟨hz'.1, hz'.2⟩
        have hsec := hpos.inOpenCCWSector_of_openSegment_subset i
          (h.injective.ne hadjw.ne.symm) hsub_in
        rw [inOpenCCWSector_iff] at hsec
        change 0 ≤ ccwAngle uOut (ν w - ν v) ∧ ccwAngle uOut (ν w - ν v) ≤ poly.interiorAngle i
        rw [Polygon.interiorAngle_def]
        exact ⟨hsec.2.1.le, hsec.2.2.le⟩
  have hT_sep : ∀ r₁ ∈ T, ∀ r₂ ∈ T, r₁ ≠ r₂ → π / 3 ≤ |r₁ - r₂| := by
    rintro r₁ hr₁ r₂ hr₂ hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr₁
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr₂
    have hxy : x ≠ y := fun hEq ↦ hne (congrArg θ hEq)
    have hxn : ‖ν x - ν v‖ = 1 := by
      rw [← dist_eq_norm, _root_.dist_comm]
      have := h.dist_eq_of_adj ((G.mem_neighborFinset v x).mp hx)
      linarith
    have hyn : ‖ν y - ν v‖ = 1 := by
      rw [← dist_eq_norm, _root_.dist_comm]
      have := h.dist_eq_of_adj ((G.mem_neighborFinset v y).mp hy)
      linarith
    have hsep : 1 ≤ ‖(ν x - ν v) - (ν y - ν v)‖ := by
      rw [show (ν x - ν v) - (ν y - ν v) = ν x - ν y by abel, ← dist_eq_norm]
      have := h.two_mul_le_dist hxy
      linarith
    exact pi_div_three_le_abs_ccwAngle_sub huOut_norm hxn hyn hsep
  have hbound := card_sub_one_mul_le_of_mem_Icc_pairwise (by positivity) hT_ne hT_mem hT_sep
  have hT_card : T.card = G.degree v := by
    rw [Finset.card_image_of_injOn hθ_inj, G.card_neighborFinset_eq_degree]
  rwa [hT_card] at hbound

private lemma isPositivelyOriented_congr {n m : ℕ} (h : n = m) {p : Polygon ℂ n}
    {q : Polygon ℂ m} (hpq : ∀ i : Fin n, p i = q (finCongr h i))
    (hp : p.IsPositivelyOriented) : q.IsPositivelyOriented := by
  subst h
  have hEq : p = q := by
    cases p; cases q; congr; ext i; exact hpq i
  rwa [← hEq]

private lemma sum_degree_cycle_le_of_outer_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ν : V → ℂ} (h : IsPennyEmbedding G (1 / 2) ν)
    (hD : G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    {C : List V} (hO : IsOuterCycleDrawing G ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) C) :
    ∑ v ∈ C.toFinset, G.degree v ≤ 4 * C.length - 6 := by
  let k : ℕ := C.length
  have hk3 : 3 ≤ k := hO.cycle.2.1
  let poly : Polygon ℂ k := ⟨fun i ↦ ν (C[i])⟩
  have hsimple : poly.IsSimple ℝ := isSimple_polygon_of_isOuterCycleDrawing hD hO.cycle
  have hne0 : NeZero k := ⟨by omega⟩
  suffices hreal : ((∑ v ∈ C.toFinset, G.degree v : ℕ) : ℝ) ≤ 4 * (k : ℝ) - 6 by
    have h4k : ((∑ v ∈ C.toFinset, G.degree v : ℕ) : ℝ) ≤ ((4 * k - 6 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
      exact hreal
    exact_mod_cast h4k
  have hsum_step : ∀ (C' : List V) (hO' : IsOuterCycleDrawing G ν
      (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) C')
      (hpos' : (⟨fun i : Fin C'.length ↦ ν (C'[i])⟩ : Polygon ℂ C'.length).IsPositivelyOriented),
      ((∑ v ∈ C'.toFinset, G.degree v : ℕ) : ℝ) ≤ 4 * (C'.length : ℝ) - 6 := by
    intro C' hO' hpos'
    let poly' : Polygon ℂ C'.length := ⟨fun i ↦ ν (C'[i])⟩
    have hpt : ∀ i : Fin C'.length,
        ((G.degree C'[i.val] : ℝ) - 1) * (π / 3) ≤ poly'.interiorAngle i :=
      fun i ↦ degree_le_on_outer_cycle h hD hO' hpos' i
    have hsum_fin : ∑ i : Fin C'.length, ((G.degree C'[i.val] : ℝ) - 1) * (π / 3) ≤
        ∑ i : Fin C'.length, poly'.interiorAngle i :=
      Finset.sum_le_sum fun i _ ↦ hpt i
    rw [hpos'.sum_interiorAngle_eq, ← Finset.sum_mul] at hsum_fin
    have hdiv : ∑ i : Fin C'.length, ((G.degree C'[i.val] : ℝ) - 1) ≤
        3 * ((C'.length : ℝ) - 2) := by
      have hpi : 0 < π / 3 := by positivity
      nlinarith
    have hsum_eq : ∑ i : Fin C'.length, G.degree C'[i.val] =
        ∑ v ∈ C'.toFinset, G.degree v := by
      rw [← Finset.sum_coe_sort C'.toFinset]
      refine Finset.sum_bij (fun i _ ↦ ⟨C'[i.val], List.mem_toFinset.mpr (List.getElem_mem i.isLt)⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i j _ _ hEq ↦ Fin.ext ((hO'.cycle.1.getElem_inj_iff).mp (congrArg Subtype.val hEq)))
        (fun ⟨v, hv⟩ _ ↦ by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
          exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hcast : ∑ i : Fin C'.length, ((G.degree C'[i.val] : ℝ) - 1) =
        ((∑ v ∈ C'.toFinset, G.degree v : ℕ) : ℝ) - (C'.length : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Nat.cast_sum, hsum_eq]
    linarith
  rcases hsimple.isPositivelyOriented_or_reverse with hpos | hrev
  · exact hsum_step C hO hpos
  · let C' := C.reverse.rotate (k - 1)
    have hC'_len : C'.length = k := by simp [C', k]
    have hO' : IsOuterCycleDrawing G ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) C' :=
      hO.reverse.rotate (k - 1)
    let poly' : Polygon ℂ C'.length := ⟨fun i ↦ ν (C'[i])⟩
    have hpoly'_pos : poly'.IsPositivelyOriented := by
      refine isPositivelyOriented_congr hC'_len.symm (fun i ↦ ?_) hrev
      simp only [Polygon.reverse_apply, poly, poly', finCongr_apply]
      exact congrArg ν (list_reverse_rotate_getElem C (by omega) i).symm
    have hsum' := hsum_step C' hO' hpoly'_pos
    have htoFinset : C'.toFinset = C.toFinset := by
      ext v
      simp [C', List.mem_toFinset, List.mem_rotate]
    rwa [htoFinset, hC'_len] at hsum'

end DegreeBounds

/-! ### 2. Combinatorial edge-counting reductions and Harborth's theorem -/

section HarborthProof

private lemma ncard_edgeSet_induce_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [DecidablePred (fun e : Sym2 V ↦ ∀ x ∈ e, x ∈ S)] :
    (G.induce S).edgeSet.ncard =
      (G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ S)).card := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeFinset, mem_edgeSet, induce_adj] at he
    refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr he, fun x hx ↦ ?_⟩
    simp only [Sym2.mem_map] at hx
    rcases hx with ⟨y, _, rfl⟩
    exact y.property
  · intro e₁ _ e₂ _ hEq
    exact Sym2.map.injective Subtype.val_injective hEq
  · intro e he
    induction e using Sym2.ind with | _ a b =>
    obtain ⟨heG, hall⟩ := Finset.mem_filter.mp he
    have ha : a ∈ S := hall a (by simp)
    have hb : b ∈ S := hall b (by simp)
    exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), mem_edgeFinset.mpr (induce_adj.mpr (mem_edgeFinset.mp heG)), rfl⟩

private lemma ncard_edgeSet_induce_compl_singleton_add {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.edgeSet.ncard ≤ (G.induce ({v}ᶜ : Set V)).edgeSet.ncard + G.degree v := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset, ncard_edgeSet_induce_eq,
    ← G.card_incidenceFinset_eq_degree v]
  have hpart := Finset.card_filter_add_card_filter_not (s := G.edgeFinset) (p := fun e ↦ v ∉ e)
  have h1 : (G.edgeFinset.filter (fun e ↦ v ∉ e)).card =
      (G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ ({v}ᶜ : Set V))).card := by
    refine congrArg Finset.card ?_
    ext e
    simp only [Finset.mem_filter, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine and_congr_right fun _ ↦ ?_
    induction e using Sym2.ind with | _ a b =>
    simp only [Sym2.mem_iff]
    constructor
    · intro h x hx hxv
      subst hxv
      exact h hx
    · rintro h (rfl | rfl)
      · exact h v (Or.inl rfl) rfl
      · exact h v (Or.inr rfl) rfl
  have h2 : (G.edgeFinset.filter (fun e ↦ ¬ v ∉ e)).card ≤ (G.incidenceFinset v).card := by
    refine Finset.card_le_card fun e he ↦ ?_
    obtain ⟨heG, hve⟩ := Finset.mem_filter.mp he
    exact G.mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp heG, not_not.mp hve⟩
  omega

private lemma ncard_edgeSet_partition {V : Type*} [Finite V]
    (G : SimpleGraph V) {A B : Set V}
    (huniv : A ∪ B = Set.univ) (hdisj : Disjoint A B)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    G.edgeSet.ncard = (G.induce A).edgeSet.ncard + (G.induce B).edgeSet.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [← coe_edgeFinset, Set.ncard_coe_finset, ncard_edgeSet_induce_eq, ncard_edgeSet_induce_eq]
  have hsubA : ∀ e ∈ G.edgeFinset, (∀ x ∈ e, x ∈ A) ∨ (∀ x ∈ e, x ∈ B) := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    have hadj : G.Adj a b := mem_edgeFinset.mp he
    have ha : a ∈ A ∨ a ∈ B := by rw [← Set.mem_union, huniv]; trivial
    have hb : b ∈ A ∨ b ∈ B := by rw [← Set.mem_union, huniv]; trivial
    rcases ha with haA | haB <;> rcases hb with hbA | hbB
    · left; intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    · exact (hno a haA b hbB hadj).elim
    · exact (hno b hbA a haB hadj.symm).elim
    · right; intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
  have hnotB : ∀ e ∈ G.edgeFinset, (∀ x ∈ e, x ∈ A) → ¬ (∀ x ∈ e, x ∈ B) := by
    intro e _ hA hB
    induction e using Sym2.ind with | _ a b =>
    exact Set.disjoint_left.mp hdisj (hA a (by simp)) (hB a (by simp))
  have hcompl : G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ B) =
      G.edgeFinset.filter (fun e ↦ ¬ ∀ x ∈ e, x ∈ A) := by
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he, hB⟩; refine ⟨he, fun hA ↦ hnotB e he hA hB⟩
    · rintro ⟨he, hnA⟩; refine ⟨he, (hsubA e he).resolve_left hnA⟩
  rw [hcompl, Finset.card_filter_add_card_filter_not]

private lemma ncard_edgeSet_cut_vertex {V : Type*} [Finite V]
    (G : SimpleGraph V) {A B : Set V} {c : V}
    (huniv : A ∪ B = Set.univ) (hinter : A ∩ B = {c})
    (hno : ∀ a ∈ A, a ≠ c → ∀ b ∈ B, b ≠ c → ¬ G.Adj a b) :
    G.edgeSet.ncard = (G.induce A).edgeSet.ncard + (G.induce B).edgeSet.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [← coe_edgeFinset, Set.ncard_coe_finset, ncard_edgeSet_induce_eq, ncard_edgeSet_induce_eq]
  have hsubA : ∀ e ∈ G.edgeFinset, (∀ x ∈ e, x ∈ A) ∨ (∀ x ∈ e, x ∈ B) := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    have hadj : G.Adj a b := mem_edgeFinset.mp he
    have ha : a ∈ A ∨ a ∈ B := by rw [← Set.mem_union, huniv]; trivial
    have hb : b ∈ A ∨ b ∈ B := by rw [← Set.mem_union, huniv]; trivial
    rcases ha with haA | haB <;> rcases hb with hbA | hbB
    · left; intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    · by_cases hac : a = c
      · right; intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl
        · have : c ∈ A ∩ B := hinter ▸ Set.mem_singleton c; exact hac ▸ this.2
        · exact hbB
      · by_cases hbc : b = c
        · left; intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact haA
          · have : c ∈ A ∩ B := hinter ▸ Set.mem_singleton c; exact hbc ▸ this.1
        · exact (hno a haA hac b hbB hbc hadj).elim
    · by_cases hac : a = c
      · left; intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl
        · have : c ∈ A ∩ B := hinter ▸ Set.mem_singleton c; exact hac ▸ this.1
        · exact hbA
      · by_cases hbc : b = c
        · right; intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact haB
          · have : c ∈ A ∩ B := hinter ▸ Set.mem_singleton c; exact hbc ▸ this.2
        · exact (hno b hbA hbc a haB hac hadj.symm).elim
    · right; intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
  have hnotB : ∀ e ∈ G.edgeFinset, (∀ x ∈ e, x ∈ A) → ¬ (∀ x ∈ e, x ∈ B) := by
    intro e he hA hB
    induction e using Sym2.ind with | _ a b =>
    have hadj : G.Adj a b := mem_edgeFinset.mp he
    have ha : a = c := by
      have : a ∈ A ∩ B := ⟨hA a (by simp), hB a (by simp)⟩
      rwa [hinter, Set.mem_singleton_iff] at this
    have hb : b = c := by
      have : b ∈ A ∩ B := ⟨hA b (by simp), hB b (by simp)⟩
      rwa [hinter, Set.mem_singleton_iff] at this
    exact hadj.ne (ha.trans hb.symm)
  have hcompl : G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ B) =
      G.edgeFinset.filter (fun e ↦ ¬ ∀ x ∈ e, x ∈ A) := by
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he, hB⟩; refine ⟨he, fun hA ↦ hnotB e he hA hB⟩
    · rintro ⟨he, hnA⟩; refine ⟨he, (hsubA e he).resolve_left hnA⟩
  rw [hcompl, Finset.card_filter_add_card_filter_not]

private lemma ncard_edgeSet_cycle_peel {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : List V} (hC : IsSimpleCycle G C) :
    G.edgeSet.ncard + C.length ≤
      (G.induce ({v : V | v ∉ C} : Set V)).edgeSet.ncard + ∑ v ∈ C.toFinset, G.degree v := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset, ncard_edgeSet_induce_eq]
  have hdeg_sum : ∑ v ∈ C.toFinset, G.degree v =
      ∑ e ∈ G.edgeFinset, (C.toFinset.filter (fun v ↦ v ∈ e)).card := by
    simp_rw [← G.card_incidenceFinset_eq_degree]
    have h1 : ∀ v ∈ C.toFinset, (G.incidenceFinset v).card =
        (G.edgeFinset.filter (fun e ↦ v ∈ e)).card := fun v _ ↦ by
      refine congrArg Finset.card ?_
      ext e
      rw [Finset.mem_filter, G.mem_incidenceFinset, mem_edgeFinset]
      rfl
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  let k := C.length
  have hk3 : 3 ≤ k := hC.2.1
  let edgeOfIdx : Fin k → Sym2 V := fun i ↦
    s(C[i.val], C[(i.val + 1) % k]'(Nat.mod_lt _ (by omega)))
  have hEdge_inj : Function.Injective edgeOfIdx := by
    intro i j hEq
    rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext ((hC.1.getElem_inj_iff).mp h1)
    · have hi1 := (hC.1.getElem_inj_iff).mp h1
      have hi2 := (hC.1.getElem_inj_iff).mp h2
      have hi_lt := i.isLt
      have hj_lt := j.isLt
      exfalso
      rcases Nat.lt_or_ge (i.val + 1) k with hi1' | hi1' <;>
        rcases Nat.lt_or_ge (j.val + 1) k with hj1' | hj1'
      · rw [Nat.mod_eq_of_lt hj1'] at hi1; rw [Nat.mod_eq_of_lt hi1'] at hi2; omega
      · have hj_eq : j.val + 1 = k := by omega
        rw [hj_eq, Nat.mod_self] at hi1; rw [Nat.mod_eq_of_lt hi1'] at hi2; omega
      · have hi_eq : i.val + 1 = k := by omega
        rw [Nat.mod_eq_of_lt hj1'] at hi1; rw [hi_eq, Nat.mod_self] at hi2; omega
      · have hi_eq : i.val + 1 = k := by omega
        have hj_eq : j.val + 1 = k := by omega
        rw [hj_eq, Nat.mod_self] at hi1; rw [hi_eq, Nat.mod_self] at hi2; omega
  let cycEdges : Finset (Sym2 V) := Finset.univ.image edgeOfIdx
  have hcyc_card : cycEdges.card = C.length := by
    rw [Finset.card_image_of_injective _ hEdge_inj, Finset.card_univ, Fintype.card_fin]
  have hcyc_sub : cycEdges ⊆ G.edgeFinset.filter (fun e ↦ ¬ ∀ x ∈ e, x ∉ C) := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (hC.2.2 i.val i.isLt), ?_⟩
    intro hall
    exact hall C[i.val] (by simp [edgeOfIdx]) (List.getElem_mem i.isLt)
  have hsum_lb : ∑ e ∈ G.edgeFinset.filter (fun e ↦ ¬ ∀ x ∈ e, x ∉ C),
        (if e ∈ cycEdges then 2 else 1) ≤
      ∑ e ∈ G.edgeFinset, (C.toFinset.filter (fun v ↦ v ∈ e)).card := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (s := G.edgeFinset.filter (fun e ↦ ¬ ∀ x ∈ e, x ∉ C))
      (t := G.edgeFinset) (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity).trans' ?_
    refine Finset.sum_le_sum fun e he ↦ ?_
    obtain ⟨heG, hnot⟩ := Finset.mem_filter.mp he
    split_ifs with heC
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp heC
      have hadj := hC.2.2 i.val i.isLt
      have hmem1 : C[i.val] ∈ C.toFinset.filter (fun v ↦ v ∈ edgeOfIdx i) :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem i.isLt), by simp [edgeOfIdx]⟩
      have hmem2 : C[(i.val + 1) % k]'(Nat.mod_lt _ (by omega)) ∈
          C.toFinset.filter (fun v ↦ v ∈ edgeOfIdx i) :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), by simp [edgeOfIdx]⟩
      exact Finset.one_lt_card.mpr ⟨_, hmem1, _, hmem2, hadj.ne⟩
    · push Not at hnot
      obtain ⟨x, hxe, hxC⟩ := hnot
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hxC, hxe⟩⟩
  have hsum_eval : ∑ e ∈ G.edgeFinset.filter (fun e ↦ ¬ ∀ x ∈ e, x ∉ C),
      (if e ∈ cycEdges then 2 else 1) =
      (G.edgeFinset.filter (fun e ↦ ¬ ∀ x ∈ e, x ∉ C)).card + cycEdges.card := by
    have hsplit : ∀ e, (if e ∈ cycEdges then 2 else 1) = 1 + if e ∈ cycEdges then 1 else 0 := by
      intro e; split_ifs <;> simp
    have hcyc_filt : (G.edgeFinset.filter (fun e ↦ ¬ ∀ x ∈ e, x ∉ C)).filter (· ∈ cycEdges) =
        cycEdges := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Finset.mem_filter.mp (hcyc_sub h), h⟩⟩
    rw [Finset.sum_congr rfl fun e _ ↦ hsplit e, Finset.sum_add_distrib, Finset.sum_const,
      smul_eq_mul, mul_one, ← Finset.card_filter, hcyc_filt]
  have hpart := Finset.card_filter_add_card_filter_not (s := G.edgeFinset)
    (p := fun e ↦ ∀ x ∈ e, x ∉ C)
  have heq_ind : (G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ ({v : V | v ∉ C} : Set V))).card =
      (G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∉ C)).card := by
    refine congrArg Finset.card ?_
    ext e
    simp
  rw [heq_ind]
  omega

private lemma harborth_base_le_three {n m : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3)
    (hm : m ≤ n.choose 2) : (m : ℝ) ≤ 3 * n - Real.sqrt (12 * n - 3) := by
  have hsq_nonneg : 0 ≤ 12 * (n : ℝ) - 3 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have hm3n : m ≤ 3 * n := by
    rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl <;>
      simp [Nat.choose] at hm ⊢ <;> omega
  have hdiff : 12 * (n : ℝ) - 3 ≤ (3 * (n : ℝ) - (m : ℝ)) ^ 2 := by
    rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl
    · have : m = 0 := by simp [Nat.choose] at hm; omega
      subst this; norm_num
    · have hm1 : m ≤ 1 := by simp [Nat.choose] at hm; omega
      have : (m : ℝ) ≤ 1 := by exact_mod_cast hm1
      norm_num; nlinarith
    · have hm3 : m ≤ 3 := by simp [Nat.choose] at hm; omega
      have : (m : ℝ) ≤ 3 := by exact_mod_cast hm3
      norm_num; nlinarith
  have hsqrt : Real.sqrt (12 * (n : ℝ) - 3) ≤ 3 * (n : ℝ) - (m : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by exact_mod_cast (by omega : 0 ≤ 3 * n - m), hdiff⟩
  linarith

private lemma harborth_add_split {n₁ n₂ : ℕ} (h1 : 1 ≤ n₁) (h2 : 1 ≤ n₂) :
    Real.sqrt (12 * ((n₁ + n₂ : ℕ) : ℝ) - 3) ≤
      Real.sqrt (12 * (n₁ : ℝ) - 3) + Real.sqrt (12 * (n₂ : ℝ) - 3) := by
  have hr1 : 9 ≤ 12 * (n₁ : ℝ) - 3 := by
    have : (1 : ℝ) ≤ n₁ := by exact_mod_cast h1
    linarith
  have hr2 : 9 ≤ 12 * (n₂ : ℝ) - 3 := by
    have : (1 : ℝ) ≤ n₂ := by exact_mod_cast h2
    linarith
  have hsq1 : Real.sqrt (12 * (n₁ : ℝ) - 3) ^ 2 = 12 * (n₁ : ℝ) - 3 :=
    Real.sq_sqrt (by linarith)
  have hsq2 : Real.sqrt (12 * (n₂ : ℝ) - 3) ^ 2 = 12 * (n₂ : ℝ) - 3 :=
    Real.sq_sqrt (by linarith)
  have hprod : 81 ≤ (Real.sqrt (12 * (n₁ : ℝ) - 3) * Real.sqrt (12 * (n₂ : ℝ) - 3)) ^ 2 := by
    rw [mul_pow, hsq1, hsq2]
    nlinarith
  have h9 : 9 ≤ Real.sqrt (12 * (n₁ : ℝ) - 3) * Real.sqrt (12 * (n₂ : ℝ) - 3) := by
    refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) ?_
    norm_num; exact hprod
  have hsq_sum : 12 * ((n₁ + n₂ : ℕ) : ℝ) - 3 ≤
      (Real.sqrt (12 * (n₁ : ℝ) - 3) + Real.sqrt (12 * (n₂ : ℝ) - 3)) ^ 2 := by
    push_cast
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_sum⟩

private lemma harborth_deg_two_step {n : ℕ} (hn4 : 4 ≤ n) :
    Real.sqrt (12 * (n : ℝ) - 3) ≤ Real.sqrt (12 * ((n - 1 : ℕ) : ℝ) - 3) + 1 := by
  have hn1 : 1 ≤ n := by omega
  have hr : 33 ≤ 12 * ((n - 1 : ℕ) : ℝ) - 3 := by
    have : (3 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n - 1)
    linarith
  have hsq : Real.sqrt (12 * ((n - 1 : ℕ) : ℝ) - 3) ^ 2 = 12 * ((n - 1 : ℕ) : ℝ) - 3 :=
    Real.sq_sqrt (by linarith)
  have h11 : (11 / 2 : ℝ) ≤ Real.sqrt (12 * ((n - 1 : ℕ) : ℝ) - 3) := by
    refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) ?_
    rw [hsq]; linarith
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
  have hdiff : 12 * (n : ℝ) - 3 ≤ (Real.sqrt (12 * ((n - 1 : ℕ) : ℝ) - 3) + 1) ^ 2 := by
    rw [hcast] at hsq h11 ⊢
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hdiff⟩

private lemma harborth_cut_split {n₁ n₂ : ℕ} (h1 : 2 ≤ n₁) (h2 : 2 ≤ n₂) :
    Real.sqrt (12 * ((n₁ + n₂ - 1 : ℕ) : ℝ) - 3) + 3 ≤
      Real.sqrt (12 * (n₁ : ℝ) - 3) + Real.sqrt (12 * (n₂ : ℝ) - 3) := by
  have ha : 21 ≤ 12 * (n₁ : ℝ) - 3 := by
    have : (2 : ℝ) ≤ n₁ := by exact_mod_cast h1
    linarith
  have hb : 21 ≤ 12 * (n₂ : ℝ) - 3 := by
    have : (2 : ℝ) ≤ n₂ := by exact_mod_cast h2
    linarith
  have hsum_ge : 1 ≤ n₁ + n₂ := by omega
  have hcast : ((n₁ + n₂ - 1 : ℕ) : ℝ) = (n₁ : ℝ) + (n₂ : ℝ) - 1 := by
    rw [Nat.cast_sub hsum_ge, Nat.cast_add, Nat.cast_one]
  set s₁ := Real.sqrt (12 * (n₁ : ℝ) - 3)
  set s₂ := Real.sqrt (12 * (n₂ : ℝ) - 3)
  set s₃ := Real.sqrt (12 * ((n₁ + n₂ - 1 : ℕ) : ℝ) - 3)
  have hs1 : s₁ ^ 2 = 12 * (n₁ : ℝ) - 3 := Real.sq_sqrt (by linarith)
  have hs2 : s₂ ^ 2 = 12 * (n₂ : ℝ) - 3 := Real.sq_sqrt (by linarith)
  have hs3 : s₃ ^ 2 = 12 * (n₁ : ℝ) + 12 * (n₂ : ℝ) - 15 := by
    rw [show s₃ ^ 2 = 12 * ((n₁ + n₂ - 1 : ℕ) : ℝ) - 3 from Real.sq_sqrt (by rw [hcast]; linarith),
      hcast]
    ring
  have hprod_sq : 9 * s₃ ^ 2 ≤ (s₁ * s₂) ^ 2 := by
    rw [mul_pow, hs1, hs2, hs3]
    nlinarith
  have hs1_nn : 0 ≤ s₁ := Real.sqrt_nonneg _
  have hs2_nn : 0 ≤ s₂ := Real.sqrt_nonneg _
  have hs3_nn : 0 ≤ s₃ := Real.sqrt_nonneg _
  have hprod : 3 * s₃ ≤ s₁ * s₂ := by
    refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) ?_
    rw [mul_pow]; norm_num; exact hprod_sq
  have hsq : (s₃ + 3) ^ 2 ≤ (s₁ + s₂) ^ 2 := by nlinarith
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq

private lemma harborth_cycle_peel_step {n k : ℕ} (hk3 : 3 ≤ k) (hk_lt : (k + 3) ^ 2 < 12 * n - 3) :
    k < n ∧ Real.sqrt (12 * (n : ℝ) - 3) ≤ Real.sqrt (12 * ((n - k : ℕ) : ℝ) - 3) + 6 := by
  have hk_lt_n : k < n := by
    by_contra hge
    have hnk : n ≤ k := by omega
    have h1 : (k + 3) ^ 2 < 12 * k := by omega
    nlinarith
  refine ⟨hk_lt_n, ?_⟩
  have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk_lt_n.le
  have hk_le_real : ((k + 3 : ℝ) ^ 2) ≤ 12 * (n : ℝ) - 3 := by
    have : (k + 3) ^ 2 ≤ 12 * n - 3 := hk_lt.le
    have hn1 : 1 ≤ 12 * n := by omega
    have hcast2 : (12 * (n : ℝ) - 3) = ((12 * n - 3 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
    rw [hcast2]
    exact_mod_cast this
  have hk3r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hrad : (k - 3 : ℝ) ^ 2 ≤ 12 * ((n - k : ℕ) : ℝ) - 3 := by
    rw [hcast]
    nlinarith
  have hsqrt_lb : (k : ℝ) - 3 ≤ Real.sqrt (12 * ((n - k : ℕ) : ℝ) - 3) :=
    Real.le_sqrt_of_sq_le hrad
  have hsq_goal : 12 * (n : ℝ) - 3 ≤ (Real.sqrt (12 * ((n - k : ℕ) : ℝ) - 3) + 6) ^ 2 := by
    have hsq_nk : Real.sqrt (12 * ((n - k : ℕ) : ℝ) - 3) ^ 2 = 12 * ((n - k : ℕ) : ℝ) - 3 :=
      Real.sq_sqrt (by rw [hcast]; nlinarith)
    rw [hcast] at hsq_nk hsqrt_lb ⊢
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_goal⟩

private lemma harborth_bound_nat_aux : ∀ (n : ℕ) {V : Type} [Fintype V]
    {G : SimpleGraph V}, Fintype.card V = n → 1 ≤ n → IsPlanarPennyGraph G →
    (G.edgeSet.ncard : ℝ) ≤ 3 * (n : ℝ) - Real.sqrt (12 * (n : ℝ) - 3) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hn1 hpenny
    classical
    by_cases hn3 : n ≤ 3
    · have hm : G.edgeSet.ncard ≤ n.choose 2 := by
        rw [← coe_edgeFinset, Set.ncard_coe_finset, ← hcard]
        exact G.card_edgeFinset_le_card_choose_two
      exact harborth_base_le_three hn1 hn3 hm
    · have hn4 : 4 ≤ n := by omega
      by_cases hconn : G.Connected
      · by_cases hdeg : ∃ v : V, G.degree v ≤ 2
        · obtain ⟨v, hv_deg⟩ := hdeg
          let A : Set V := {v}ᶜ
          have hA_card : Fintype.card A = n - 1 := by
            rw [Fintype.card_of_subtype (Finset.univ.erase v) (by simp [A]),
              Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
          have hIH := ih (n - 1) (by omega) (G := G.induce A) hA_card (by omega) (hpenny.induce A)
          have hedge := ncard_edgeSet_induce_compl_singleton_add G v
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub hn1]
          have hstep := harborth_deg_two_step hn4
          have hedge_r : (G.edgeSet.ncard : ℝ) ≤ ((G.induce A).edgeSet.ncard : ℝ) + 2 := by
            exact_mod_cast (hedge.trans (Nat.add_le_add_left hv_deg _))
          rw [hcast] at hIH hstep
          linarith
        · push Not at hdeg
          by_cases h2conn : G.IsVertexConnected 2
          · obtain ⟨ν, hpen⟩ := (isPlanarPennyGraph_iff_complex.mp hpenny).exists_unit_embedding
            let γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v) :=
              fun u v _ ↦ _root_.Path.segment (ν u) (ν v)
            have hD : G.IsPlanarDrawing ν γ := hpen.isPlanarDrawing_complex
            obtain ⟨C, hO⟩ := exists_isOuterCycleDrawing h2conn hD
            let k := C.length
            have hk3 : 3 ≤ k := hO.cycle.2.1
            have hsum_C : ∑ v ∈ C.toFinset, G.degree v ≤ 4 * k - 6 :=
              sum_degree_cycle_le_of_outer_cycle hpen hD hO
            by_cases hk_big : 12 * n - 3 ≤ (k + 3) ^ 2
            · have hC_card : C.toFinset.card = k := List.toFinset_card_of_nodup hO.cycle.1
              have hC_sub_le : k ≤ n := by
                rw [← hC_card, ← hcard]
                exact Finset.card_le_univ C.toFinset
              have hcompl_card : (Finset.univ \ C.toFinset).card = n - k := by
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                  hcard, hC_card]
              have hdeg_compl : ∑ v ∈ Finset.univ \ C.toFinset, G.degree v ≤ 6 * (n - k) := by
                calc ∑ v ∈ Finset.univ \ C.toFinset, G.degree v
                    ≤ ∑ _v ∈ Finset.univ \ C.toFinset, 6 :=
                      Finset.sum_le_sum fun v _ ↦ degree_le_six_of_unit_penny hpen v
                  _ = (Finset.univ \ C.toFinset).card * 6 := Finset.sum_const _
                  _ = 6 * (n - k) := by rw [hcompl_card, mul_comm]
              have hhand : 2 * G.edgeSet.ncard = ∑ v : V, G.degree v := by
                rw [← coe_edgeFinset, Set.ncard_coe_finset, ← G.sum_degrees_eq_twice_card_edges]
              have hsplit_sum : ∑ v : V, G.degree v =
                  (∑ v ∈ C.toFinset, G.degree v) +
                    ∑ v ∈ Finset.univ \ C.toFinset, G.degree v := by
                rw [← Finset.sum_sdiff (Finset.subset_univ C.toFinset), add_comm]
              have hm_nat : G.edgeSet.ncard ≤ 3 * n - (k + 3) := by omega
              have hm_real : (G.edgeSet.ncard : ℝ) ≤ 3 * (n : ℝ) - ((k : ℝ) + 3) := by
                have hk3n : k + 3 ≤ 3 * n := by omega
                have h1 : (G.edgeSet.ncard : ℝ) ≤ ((3 * n - (k + 3) : ℕ) : ℝ) := by
                  exact_mod_cast hm_nat
                rw [Nat.cast_sub hk3n, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at h1
                linarith
              have hsqrt : Real.sqrt (12 * (n : ℝ) - 3) ≤ (k : ℝ) + 3 := by
                apply Real.sqrt_le_iff.mpr
                refine ⟨by positivity, ?_⟩
                have hcast_eq : 12 * (n : ℝ) - 3 = ((12 * n - 3 : ℕ) : ℝ) := by
                  rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
                rw [hcast_eq]
                exact_mod_cast hk_big
              linarith
            · push Not at hk_big
              obtain ⟨hk_lt_n, hstep⟩ := harborth_cycle_peel_step hk3 hk_big
              let A : Set V := {v : V | v ∉ C}
              have hA_card : Fintype.card A = n - k := by
                have heq : (Finset.univ.filter (fun v : V ↦ v ∉ C)) = Finset.univ \ C.toFinset := by
                  ext v; simp [List.mem_toFinset]
                rw [Fintype.card_of_subtype (Finset.univ.filter (fun v : V ↦ v ∉ C)) (by simp [A]),
                  heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
                  List.toFinset_card_of_nodup hO.cycle.1]
              have hIH := ih (n - k) (by omega) (G := G.induce A) hA_card (by omega)
                (hpenny.induce A)
              have hpeel := ncard_edgeSet_cycle_peel G hO.cycle
              have hm_nat : G.edgeSet.ncard ≤ (G.induce A).edgeSet.ncard + 3 * k - 6 := by
                have : G.edgeSet.ncard + k ≤ (G.induce A).edgeSet.ncard + (4 * k - 6) :=
                  hpeel.trans (Nat.add_le_add_left hsum_C _)
                omega
              have hm_real : (G.edgeSet.ncard : ℝ) ≤
                  ((G.induce A).edgeSet.ncard : ℝ) + 3 * (k : ℝ) - 6 := by
                have : G.edgeSet.ncard + 6 ≤ (G.induce A).edgeSet.ncard + 3 * k := by omega
                exact_mod_cast (by omega :
                  (G.edgeSet.ncard : ℤ) ≤ ((G.induce A).edgeSet.ncard : ℤ) + 3 * (k : ℤ) - 6)
              have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk_lt_n.le
              rw [hcast] at hIH hstep
              linarith
          · have h3card : 3 ≤ ENat.card V := by
              rw [ENat.card_eq_coe_fintype_card, hcard]
              exact_mod_cast (by omega : 3 ≤ n)
            have hcut_ex : ∃ c : V, G.IsCutVertex c := by
              by_contra hnone
              push Not at hnone
              exact h2conn (isVertexConnected_two_iff.mpr ⟨h3card, hconn, hnone⟩)
            obtain ⟨c, hc⟩ := hcut_ex
            rw [isCutVertex_iff_exists_forall_walk_mem_support] at hc
            obtain ⟨u, w, huc, hwc, -, hall⟩ := hc
            let R : Set ({c}ᶜ : Set V) :=
              {x | (G.induce ({c}ᶜ : Set V)).Reachable ⟨u, huc⟩ x}
            let A : Set V := Subtype.val '' R ∪ {c}
            let B : Set V := Subtype.val '' Rᶜ ∪ {c}
            have huniv : A ∪ B = Set.univ := by
              ext x
              simp only [A, B, Set.mem_union, Set.mem_image, Set.mem_singleton_iff,
                Set.mem_univ, iff_true]
              by_cases hxc : x = c
              · exact Or.inl (Or.inr hxc)
              · by_cases hxR : (⟨x, hxc⟩ : ({c}ᶜ : Set V)) ∈ R
                · exact Or.inl (Or.inl ⟨⟨x, hxc⟩, hxR, rfl⟩)
                · exact Or.inr (Or.inl ⟨⟨x, hxc⟩, hxR, rfl⟩)
            have hinter : A ∩ B = {c} := by
              ext x
              simp only [A, B, Set.mem_inter_iff, Set.mem_union, Set.mem_image,
                Set.mem_singleton_iff]
              constructor
              · rintro ⟨(⟨x₁, hx₁, hx₁eq⟩ | hx₁c), (⟨x₂, hx₂, hx₂eq⟩ | hx₂c)⟩
                · have : x₁ = x₂ := Subtype.ext (hx₁eq.trans hx₂eq.symm)
                  rw [← this] at hx₂
                  exact (hx₂ hx₁).elim
                · exact (x₁.property (hx₁eq.trans hx₂c)).elim
                · exact (x₂.property (hx₂eq.trans hx₁c)).elim
                · exact hx₁c
              · rintro rfl; exact ⟨Or.inr rfl, Or.inr rfl⟩
            have hno : ∀ a ∈ A, a ≠ c → ∀ b ∈ B, b ≠ c → ¬ G.Adj a b := by
              rintro a (⟨a', ha', rfl⟩ | rfl) hac b (⟨b', hb', rfl⟩ | rfl) hbc hadj
              · apply hb'
                exact ha'.trans (Adj.reachable (show (G.induce ({c}ᶜ : Set V)).Adj a' b' from hadj))
              · exact hbc rfl
              · exact hac rfl
              · exact hac rfl
            have hedge := ncard_edgeSet_cut_vertex G huniv hinter hno
            have hw_not_R : (⟨w, hwc⟩ : ({c}ᶜ : Set V)) ∉ R := by
              rintro ⟨p⟩
              let f : G.induce ({c}ᶜ : Set V) →g G := ⟨Subtype.val, fun h ↦ h⟩
              let pG : G.Walk u w := p.map f
              have hcmem := hall pG
              dsimp only [pG] at hcmem
              rw [Walk.support_map, List.mem_map] at hcmem
              obtain ⟨y, _, hyc⟩ := hcmem
              exact y.property hyc
            have huA : u ∈ A := Or.inl ⟨⟨u, huc⟩, Reachable.refl _, rfl⟩
            have hcA : c ∈ A := Or.inr rfl
            have hwB : w ∈ B := Or.inl ⟨⟨w, hwc⟩, hw_not_R, rfl⟩
            have hcB : c ∈ B := Or.inr rfl
            let n₁ := Fintype.card A
            let n₂ := Fintype.card B
            have hn1_eq : n₁ = A.ncard :=
              Nat.card_eq_fintype_card.symm.trans (Set.ncard_def A).symm
            have hn2_eq : n₂ = B.ncard :=
              Nat.card_eq_fintype_card.symm.trans (Set.ncard_def B).symm
            have hn1_ge : 2 ≤ n₁ := by
              rw [hn1_eq, ← Set.ncard_pair huc]
              exact Set.ncard_le_ncard (Set.pair_subset huA hcA) (Set.toFinite A)
            have hn2_ge : 2 ≤ n₂ := by
              rw [hn2_eq, ← Set.ncard_pair hwc]
              exact Set.ncard_le_ncard (Set.pair_subset hwB hcB) (Set.toFinite B)
            have hsum_card : n₁ + n₂ = n + 1 := by
              have h1 := Set.ncard_union_add_ncard_inter A B (Set.toFinite A) (Set.toFinite B)
              rw [huniv, hinter, Set.ncard_univ, Set.ncard_singleton, Nat.card_eq_fintype_card,
                hcard, ← hn1_eq, ← hn2_eq] at h1
              exact h1.symm
            have hn1_lt : n₁ < n := by omega
            have hn2_lt : n₂ < n := by omega
            have hIH1 := ih n₁ hn1_lt (G := G.induce A) rfl (by omega) (hpenny.induce A)
            have hIH2 := ih n₂ hn2_lt (G := G.induce B) rfl (by omega) (hpenny.induce B)
            have hsplit := harborth_cut_split hn1_ge hn2_ge
            have hn_eq : n₁ + n₂ - 1 = n := by omega
            rw [hn_eq] at hsplit
            have hcast_n : (n : ℝ) = (n₁ : ℝ) + (n₂ : ℝ) - 1 := by
              have : (n₁ : ℝ) + (n₂ : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hsum_card
              linarith
            have hedge_r : (G.edgeSet.ncard : ℝ) =
                ((G.induce A).edgeSet.ncard : ℝ) + ((G.induce B).edgeSet.ncard : ℝ) := by
              exact_mod_cast hedge
            linarith
      · have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        obtain ⟨v₀⟩ := hneV
        have hv₁ : ∃ v₁ : V, ¬ G.Reachable v₀ v₁ := by
          by_contra hall
          push Not at hall
          exact hconn { preconnected := fun u v ↦ (hall u).symm.trans (hall v), nonempty := ⟨v₀⟩ }
        obtain ⟨v₁, hv₁⟩ := hv₁
        let A : Set V := {v : V | G.Reachable v₀ v}
        let B : Set V := Aᶜ
        have hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := fun a ha b hb hadj ↦
          hb (ha.trans hadj.reachable)
        have hedge := ncard_edgeSet_partition G (Set.union_compl_self A) disjoint_compl_right hno
        let n₁ := Fintype.card A
        let n₂ := Fintype.card B
        have hn1_eq : n₁ = A.ncard :=
          Nat.card_eq_fintype_card.symm.trans (Set.ncard_def A).symm
        have hn2_eq : n₂ = B.ncard :=
          Nat.card_eq_fintype_card.symm.trans (Set.ncard_def B).symm
        have hn1_ge : 1 ≤ n₁ := by
          change 0 < Fintype.card A
          rw [Fintype.card_pos_iff]
          exact ⟨⟨v₀, Reachable.refl v₀⟩⟩
        have hn2_ge : 1 ≤ n₂ := by
          change 0 < Fintype.card B
          rw [Fintype.card_pos_iff]
          exact ⟨⟨v₁, hv₁⟩⟩
        have hsum_card : n₁ + n₂ = n := by
          have h1 := Set.ncard_add_ncard_compl A
          rw [Nat.card_eq_fintype_card, hcard, ← hn1_eq, ← hn2_eq] at h1
          exact h1
        have hn1_lt : n₁ < n := by omega
        have hn2_lt : n₂ < n := by omega
        have hIH1 := ih n₁ hn1_lt (G := G.induce A) rfl hn1_ge (hpenny.induce A)
        have hIH2 := ih n₂ hn2_lt (G := G.induce B) rfl hn2_ge (hpenny.induce B)
        have hsplit := harborth_add_split hn1_ge hn2_ge
        rw [hsum_card] at hsplit
        have hcast_n : (n : ℝ) = (n₁ : ℝ) + (n₂ : ℝ) := by exact_mod_cast hsum_card.symm
        have hedge_r : (G.edgeSet.ncard : ℝ) =
            ((G.induce A).edgeSet.ncard : ℝ) + ((G.induce B).edgeSet.ncard : ℝ) := by
          exact_mod_cast hedge
        linarith

/-- **Harborth's edge bound (real form)**: every finite planar penny graph `G` on `n ≥ 1` vertices
satisfies `|E(G)| ≤ 3n - √(12n - 3)`. -/
theorem IsPlanarPennyGraph.edgeSet_ncard_le_real {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (h : IsPlanarPennyGraph G) :
    (G.edgeSet.ncard : ℝ) ≤ 3 * (Nat.card V : ℝ) - Real.sqrt (12 * (Nat.card V : ℝ) - 3) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let n := Fintype.card V
  let e : Fin n ≃ V := (Fintype.equivFin V).symm
  let G' : SimpleGraph (Fin n) := G.comap e
  have hiso : G' ≃g G :=
    { toEquiv := e
      map_rel_iff' := Iff.rfl }
  have hpenny' : IsPlanarPennyGraph G' := (Iso.isPennyGraphIn_iff hiso).mpr h
  have hcard_edge : G'.edgeSet.ncard = G.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr hiso.mapEdgeSet
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hbound := harborth_bound_nat_aux n (G := G') (Fintype.card_fin n) hn1 hpenny'
  simpa [n, Nat.card_eq_fintype_card, hcard_edge] using hbound

/-- **Harborth's edge bound (integer floor form)**: every nonempty finite planar penny graph `G` on
`n ≥ 1` vertices satisfies `|E(G)| ≤ ⌊3n - √(12n - 3)⌋₊`. -/
theorem IsPlanarPennyGraph.edgeSet_ncard_le_nat_floor {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (h : IsPlanarPennyGraph G) :
    G.edgeSet.ncard ≤ ⌊3 * (Nat.card V : ℝ) - Real.sqrt (12 * (Nat.card V : ℝ) - 3)⌋₊ :=
  Nat.le_floor h.edgeSet_ncard_le_real

/-- **Harborth's edge bound (squared integer form)**: every nonempty finite planar penny graph `G`
on `n ≥ 1` vertices satisfies `|E(G)| ≤ 3n` and `12n - 3 ≤ (3n - |E(G)|)²`. -/
theorem IsPlanarPennyGraph.harborth_sq_bound {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (h : IsPlanarPennyGraph G) :
    G.edgeSet.ncard ≤ 3 * Nat.card V ∧
      12 * Nat.card V - 3 ≤ (3 * Nat.card V - G.edgeSet.ncard) ^ 2 := by
  have hreal := h.edgeSet_ncard_le_real
  have hpos_card : 1 ≤ Nat.card V := Nat.card_pos
  have hnonneg_rad : 0 ≤ 12 * (Nat.card V : ℝ) - 3 := by
    have : (1 : ℝ) ≤ Nat.card V := by exact_mod_cast hpos_card
    linarith
  have hnonneg_diff : 0 ≤ 3 * (Nat.card V : ℝ) - (G.edgeSet.ncard : ℝ) := by
    linarith [Real.sqrt_nonneg (12 * (Nat.card V : ℝ) - 3)]
  have hm_le : G.edgeSet.ncard ≤ 3 * Nat.card V := by
    exact_mod_cast (by linarith : (G.edgeSet.ncard : ℝ) ≤ 3 * (Nat.card V : ℝ))
  have hsq : 12 * (Nat.card V : ℝ) - 3 ≤ (3 * (Nat.card V : ℝ) - (G.edgeSet.ncard : ℝ)) ^ 2 := by
    have h1 : Real.sqrt (12 * (Nat.card V : ℝ) - 3) ≤
        3 * (Nat.card V : ℝ) - (G.edgeSet.ncard : ℝ) := by linarith
    nlinarith [Real.sq_sqrt hnonneg_rad, Real.sqrt_nonneg (12 * (Nat.card V : ℝ) - 3)]
  have hcast1 : ((12 * Nat.card V - 3 : ℕ) : ℝ) = 12 * (Nat.card V : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
  have hcast2 : ((3 * Nat.card V - G.edgeSet.ncard : ℕ) : ℝ) ^ 2 =
        (3 * (Nat.card V : ℝ) - (G.edgeSet.ncard : ℝ)) ^ 2 := by
    rw [Nat.cast_sub hm_le, Nat.cast_mul, Nat.cast_ofNat]
  exact ⟨hm_le, by exact_mod_cast (hcast1.le.trans (hsq.trans_eq hcast2.symm))⟩

end HarborthProof

end EuclideanGeometry
