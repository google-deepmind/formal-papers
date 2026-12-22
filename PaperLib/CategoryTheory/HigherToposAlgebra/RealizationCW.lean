module

public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.PiZero
public import TauCeti.Topology.CWComplex.Abstract.Classical
public import TauCeti.Topology.CWComplex.Abstract.Hausdorff
public import TauCeti.Topology.CWComplex.Abstract.OpenCell
public import TauCeti.Topology.CWComplex.Classical.CompactSupport
public import TauCeti.Topology.Category.TopCat.MappingSpace

/-!
# CW Structure and Compact Support for Simplicial Set Realization

This module equips the geometric realization `|X|` of every simplicial set `X` with a categorical
and classical CW structure whose cells correspond to the nondegenerate simplices of `X`, and
deduces closed embeddings of subcomplexes, Hausdorffness, unique interior barycentric coordinates,
and compact support in finite subcomplexes.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  Convexity Topology HomotopicalAlgebra

universe u

namespace SSet

/-! ### 1. Explicit radial homeomorphism between `StdSimplex ℝ (Fin (n + 1))` and `closedBall` -/

section SimplexDiskHomeo

private lemma sum_weights_castSucc {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    (∑ i : Fin n, w.weights i.castSucc) + w.weights (Fin.last n) = 1 := by
  rw [← Fin.sum_univ_castSucc]
  exact w.total_of_fintype

private noncomputable def simplexMin {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j ↦ w.weights j

private lemma simplexMin_nonneg {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) : 0 ≤ simplexMin w :=
  (Finset.le_inf'_iff _ _).2 fun j _ ↦ w.weights_nonneg j

private lemma simplexMin_le {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) (j : Fin (n + 1)) :
    simplexMin w ≤ w.weights j :=
  Finset.inf'_le (f := fun k ↦ w.weights k) (Finset.mem_univ j)

private lemma exists_weights_eq_simplexMin {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    ∃ j : Fin (n + 1), w.weights j = simplexMin w := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k ↦ w.weights k)
  exact ⟨j, hj.symm⟩

private lemma mul_simplexMin_le_one {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    ((n + 1 : ℕ) : ℝ) * simplexMin w ≤ 1 := by
  have hsum : ∑ _j : Fin (n + 1), simplexMin w ≤ ∑ j : Fin (n + 1), w.weights j :=
    Finset.sum_le_sum fun j _ ↦ simplexMin_le w j
  simpa [w.total_of_fintype] using hsum

private noncomputable def simplexRadius {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) : ℝ :=
  1 - ((n + 1 : ℕ) : ℝ) * simplexMin w

private lemma simplexRadius_nonneg {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    0 ≤ simplexRadius w :=
  sub_nonneg.2 (mul_simplexMin_le_one w)

private lemma simplexRadius_le_one {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    simplexRadius w ≤ 1 := by
  unfold simplexRadius
  have h1 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * simplexMin w :=
    mul_nonneg (Nat.cast_nonneg _) (simplexMin_nonneg w)
  linarith

private lemma simplexRadius_eq_one_iff {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    simplexRadius w = 1 ↔ ∃ j : Fin (n + 1), w.weights j = 0 := by
  unfold simplexRadius
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  constructor
  · intro h
    have hm : simplexMin w = 0 := by nlinarith
    obtain ⟨j, hj⟩ := exists_weights_eq_simplexMin w
    exact ⟨j, hj.trans hm⟩
  · rintro ⟨j, hj⟩
    have hm : simplexMin w = 0 := le_antisymm (hj ▸ simplexMin_le w j) (simplexMin_nonneg w)
    simp [hm]

private lemma simplexRadius_eq_zero_iff {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    simplexRadius w = 0 ↔ ∀ j : Fin (n + 1), w.weights j = (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  unfold simplexRadius
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  constructor
  · intro h j
    have hm : simplexMin w = 1 / ((n + 1 : ℕ) : ℝ) := by
      field_simp [hpos.ne']
      linarith
    have hsum : ∑ k : Fin (n + 1), (w.weights k - simplexMin w) = 0 := by
      rw [Finset.sum_sub_distrib, w.total_of_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      sub_nonneg.2 (simplexMin_le w k)).1 hsum j (Finset.mem_univ j)
    linarith
  · intro h
    obtain ⟨j, hj⟩ := exists_weights_eq_simplexMin w
    have hm : simplexMin w = 1 / ((n + 1 : ℕ) : ℝ) := hj.symm.trans (h j)
    rw [hm]
    field_simp [hpos.ne']
    ring

private lemma continuous_finset_inf' {n : ℕ} (s : Finset (Fin (n + 1))) (hs : s.Nonempty) :
    Continuous fun w : StdSimplex ℝ (Fin (n + 1)) ↦ s.inf' hs fun j ↦ w.weights j := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · have hfn : (fun w : StdSimplex ℝ (Fin (n + 1)) ↦
          (insert a t).inf' hs fun j ↦ w.weights j) =
          fun w ↦ min (w.weights a) (t.inf' ht fun j ↦ w.weights j) := by
        ext w; exact Finset.inf'_insert ht fun j ↦ w.weights j
      rw [hfn]
      exact (StdSimplex.continuous_weights_apply ℝ a).min (ih ht)
    · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.1 ht
      subst hte
      simpa using StdSimplex.continuous_weights_apply ℝ a

private lemma continuous_simplexMin {n : ℕ} : Continuous (simplexMin (n := n)) :=
  continuous_finset_inf' Finset.univ Finset.univ_nonempty

private lemma continuous_simplexRadius {n : ℕ} : Continuous (simplexRadius (n := n)) := by
  unfold simplexRadius
  exact continuous_const.sub (continuous_const.mul continuous_simplexMin)

private noncomputable def simplexCenter {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ w.weights i.castSucc - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)

private lemma continuous_simplexCenter {n : ℕ} : Continuous (simplexCenter (n := n)) := by
  unfold simplexCenter
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i ↦ ?_
  exact (StdSimplex.continuous_weights_apply ℝ i.castSucc).sub continuous_const

private lemma simplexCenter_eq_zero_iff {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    simplexCenter w = 0 ↔ simplexRadius w = 0 := by
  rw [simplexRadius_eq_zero_iff]
  constructor
  · intro h j
    have hi (i : Fin n) : w.weights i.castSucc = 1 / ((n + 1 : ℕ) : ℝ) := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) h
      simp [simplexCenter] at this
      push_cast
      rw [one_div]
      linarith
    refine Fin.lastCases ?_ hi j
    have hsum := sum_weights_castSucc w
    simp_rw [hi] at hsum
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    push_cast at hpos hsum ⊢
    field_simp [hpos.ne'] at hsum ⊢
    linarith
  · intro h
    ext i
    simp [simplexCenter, h i.castSucc]

private noncomputable def simplexToBallFun {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin n) :=
  if simplexCenter w = 0 then 0 else (simplexRadius w / ‖simplexCenter w‖) • simplexCenter w

private lemma norm_simplexToBallFun {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    ‖simplexToBallFun w‖ = simplexRadius w := by
  unfold simplexToBallFun
  split_ifs with h
  · rw [norm_zero, ((simplexCenter_eq_zero_iff w).1 h).symm]
  · have hpos : 0 < ‖simplexCenter w‖ := norm_pos_iff.2 h
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (simplexRadius_nonneg w) hpos.le),
      div_mul_cancel₀ _ hpos.ne']

private lemma continuous_simplexToBallFun {n : ℕ} : Continuous (simplexToBallFun (n := n)) := by
  refine continuous_iff_continuousAt.2 fun w ↦ ?_
  by_cases h : simplexCenter w = 0
  · rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hr0 : simplexRadius w = 0 := (simplexCenter_eq_zero_iff w).1 h
    have hc : Filter.Tendsto simplexRadius (nhds w) (nhds 0) := by
      rw [← hr0]
      exact (continuous_simplexRadius (n := n)).tendsto w
    filter_upwards [(Metric.tendsto_nhds.1 hc) ε hε] with w' hw'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (simplexRadius_nonneg w')] at hw'
    have h0 : simplexToBallFun w = 0 := by simp [simplexToBallFun, h]
    rw [h0, dist_zero_right, norm_simplexToBallFun]
    exact hw'
  · have hne : ∀ᶠ w' in nhds w, simplexCenter w' ≠ 0 :=
      (isOpen_ne.preimage continuous_simplexCenter).mem_nhds h
    have heq : simplexToBallFun =ᶠ[nhds w]
        fun w' ↦ (simplexRadius w' / ‖simplexCenter w'‖) • simplexCenter w' :=
      hne.mono fun w' hw' ↦ by simp [simplexToBallFun, hw']
    refine ContinuousAt.congr ?_ heq.symm
    exact ((continuous_simplexRadius.continuousAt.div
      (continuous_simplexCenter.continuousAt.norm) (norm_ne_zero_iff.2 h)).smul
      continuous_simplexCenter.continuousAt)

private def ballCoords {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : Fin (n + 1) → ℝ :=
  Fin.lastCases (- ∑ i : Fin n, y.ofLp i) fun i ↦ y.ofLp i

private lemma sum_ballCoords {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin (n + 1), ballCoords y j = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp [ballCoords]

private noncomputable def ballNegMin {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  - Finset.univ.inf' Finset.univ_nonempty fun j ↦ ballCoords y j

private lemma ballNegMin_nonneg {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ ballNegMin y := by
  unfold ballNegMin
  have hle : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ballCoords y j) ≤ 0 := by
    by_contra hlt
    push Not at hlt
    have hpos : ∀ j : Fin (n + 1), 0 < ballCoords y j := fun j ↦
      lt_of_lt_of_le hlt (Finset.inf'_le (f := ballCoords y) (Finset.mem_univ j))
    have hsum : 0 < ∑ j : Fin (n + 1), ballCoords y j :=
      Finset.sum_pos (fun j _ ↦ hpos j) Finset.univ_nonempty
    linarith [sum_ballCoords y]
  linarith

private lemma ballNegMin_pos {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    0 < ballNegMin y := by
  refine lt_of_le_of_ne (ballNegMin_nonneg y) ?_
  intro h0
  have hge : ∀ j : Fin (n + 1), 0 ≤ ballCoords y j := fun j ↦ by
    have := Finset.inf'_le (f := ballCoords y) (Finset.mem_univ j)
    unfold ballNegMin at h0
    linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hge j).1 (sum_ballCoords y)
  apply hy
  ext i
  simpa [ballCoords] using hall i.castSucc (Finset.mem_univ _)

private lemma neg_ballNegMin_le {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (j : Fin (n + 1)) :
    -ballNegMin y ≤ ballCoords y j := by
  unfold ballNegMin
  rw [neg_neg]
  exact Finset.inf'_le (f := ballCoords y) (Finset.mem_univ j)

private noncomputable def ballToSimplex {n : ℕ}
    (y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    StdSimplex ℝ (Fin (n + 1)) :=
  let s : ℝ := if y.val = 0 then 0 else ‖y.val‖ / (((n + 1 : ℕ) : ℝ) * ballNegMin y.val)
  { weights := Finsupp.equivFunOnFinite.symm fun j ↦
      (1 : ℝ) / ((n + 1 : ℕ) : ℝ) + s * ballCoords y.val j
    nonneg := fun j ↦ by
      change 0 ≤ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) + s * ballCoords y.val j
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      by_cases hy : y.val = 0
      · simp only [s, hy, ↓reduceIte, zero_mul, add_zero]
        positivity
      · have hμ : 0 < ballNegMin y.val := ballNegMin_pos hy
        have hs : 0 ≤ s := by
          simp only [s, hy, ↓reduceIte]
          positivity
        have h1 : s * (-ballNegMin y.val) ≤ s * ballCoords y.val j :=
          mul_le_mul_of_nonneg_left (neg_ballNegMin_le y.val j) hs
        have h2 : s * (-ballNegMin y.val) = -‖y.val‖ / ((n + 1 : ℕ) : ℝ) := by
          simp only [s, hy, ↓reduceIte]
          field_simp [hpos.ne', hμ.ne']
        have hnorm : ‖y.val‖ ≤ 1 := by
          simpa [dist_zero_right] using Metric.mem_closedBall.1 y.property
        have h3 : -1 / ((n + 1 : ℕ) : ℝ) ≤ -‖y.val‖ / ((n + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hpos.le
        linarith [show (1 : ℝ) / ((n + 1 : ℕ) : ℝ) + (-1 / ((n + 1 : ℕ) : ℝ)) = 0 by ring]
    total := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      change ∑ j : Fin (n + 1), ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) + s * ballCoords y.val j) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_ballCoords, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      field_simp [hpos.ne'] }

private lemma ballToSimplex_simplexToBall {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    ballToSimplex ⟨simplexToBallFun w, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_simplexToBallFun]
      exact simplexRadius_le_one w⟩ = w := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  ext j
  change (1 : ℝ) / ((n + 1 : ℕ) : ℝ) +
    (if simplexToBallFun w = 0 then 0 else
      ‖simplexToBallFun w‖ / (((n + 1 : ℕ) : ℝ) * ballNegMin (simplexToBallFun w))) *
    ballCoords (simplexToBallFun w) j = w.weights j
  by_cases hc : simplexCenter w = 0
  · have htb : simplexToBallFun w = 0 := by simp [simplexToBallFun, hc]
    have hr : simplexRadius w = 0 := (simplexCenter_eq_zero_iff w).1 hc
    simp only [htb, ↓reduceIte, zero_mul, add_zero]
    exact ((simplexRadius_eq_zero_iff w).1 hr j).symm
  · have hr : 0 < simplexRadius w :=
      lt_of_le_of_ne (simplexRadius_nonneg w) fun h ↦ hc ((simplexCenter_eq_zero_iff w).2 h.symm)
    have htb : simplexToBallFun w ≠ 0 := by
      intro h0
      have := norm_simplexToBallFun w
      rw [h0, norm_zero] at this
      linarith
    set t : ℝ := simplexRadius w / ‖simplexCenter w‖
    have ht : 0 < t := div_pos hr (norm_pos_iff.2 hc)
    have htb_eq : simplexToBallFun w = t • simplexCenter w := by simp [simplexToBallFun, hc, t]
    have hcoords (k : Fin (n + 1)) :
        ballCoords (simplexToBallFun w) k = t * (w.weights k - 1 / ((n + 1 : ℕ) : ℝ)) := by
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp only [ballCoords, Fin.lastCases_last, htb_eq, PiLp.smul_apply, smul_eq_mul,
          simplexCenter, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hsum := sum_weights_castSucc w
        push_cast at hpos ⊢
        have h1 : -((∑ i : Fin n, w.weights i.castSucc) - (n : ℝ) * (1 / ((n : ℝ) + 1))) =
            w.weights (Fin.last n) - 1 / ((n : ℝ) + 1) := by
          field_simp [hpos.ne']
          have hmul := congrArg (· * ((n : ℝ) + 1)) hsum
          linarith
        rw [← mul_neg, h1]
      · simp [ballCoords, htb_eq, simplexCenter]
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun k ↦ ballCoords (simplexToBallFun w) k) =
        t * (simplexMin w - 1 / ((n + 1 : ℕ) : ℝ)) := by
      simp_rw [hcoords]
      refine le_antisymm ?_ ?_
      · obtain ⟨k, hk⟩ := exists_weights_eq_simplexMin w
        exact (Finset.inf'_le (f := fun k ↦ t * (w.weights k - 1 / ((n + 1 : ℕ) : ℝ)))
          (Finset.mem_univ k)).trans_eq (by rw [hk])
      · refine (Finset.le_inf'_iff _ _).2 fun k _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right (simplexMin_le w k) _) ht.le
    have hμ : ballNegMin (simplexToBallFun w) = t * simplexRadius w / ((n + 1 : ℕ) : ℝ) := by
      unfold ballNegMin simplexRadius
      rw [hinf]
      field_simp [hpos.ne']
      ring
    simp only [htb, ↓reduceIte, norm_simplexToBallFun, hμ, hcoords j]
    field_simp [hpos.ne', hr.ne', ht.ne']
    ring

private lemma simplexToBall_ballToSimplex {n : ℕ}
    (y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    simplexToBallFun (ballToSimplex y) = y.val := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  by_cases hy : y.val = 0
  · have hc : simplexCenter (ballToSimplex y) = 0 := by
      ext i; simp [simplexCenter, ballToSimplex, hy]
    simp [simplexToBallFun, hc, hy]
  · set s : ℝ := ‖y.val‖ / (((n + 1 : ℕ) : ℝ) * ballNegMin y.val)
    have hμ : 0 < ballNegMin y.val := ballNegMin_pos hy
    have hs : 0 < s := div_pos (norm_pos_iff.2 hy) (mul_pos hpos hμ)
    have hwt (j : Fin (n + 1)) :
        (ballToSimplex y).weights j = 1 / ((n + 1 : ℕ) : ℝ) + s * ballCoords y.val j := by
      simp [ballToSimplex, hy, s]
    have hcenter : simplexCenter (ballToSimplex y) = s • y.val := by
      ext i
      simp [simplexCenter, hwt i.castSucc, ballCoords]
    have hcne : simplexCenter (ballToSimplex y) ≠ 0 := by
      rw [hcenter]; exact smul_ne_zero hs.ne' hy
    have hmin : simplexMin (ballToSimplex y) =
        1 / ((n + 1 : ℕ) : ℝ) + s * (-ballNegMin y.val) := by
      unfold simplexMin
      refine le_antisymm ?_ ?_
      · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (ballCoords y.val)
        refine (Finset.inf'_le (f := fun j ↦ (ballToSimplex y).weights j)
          (Finset.mem_univ k)).trans_eq ?_
        rw [hwt k]
        have : ballCoords y.val k = -ballNegMin y.val := by unfold ballNegMin; linarith
        rw [this]
      · refine (Finset.le_inf'_iff _ _).2 fun j _ ↦ ?_
        rw [hwt j]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (neg_ballNegMin_le y.val j) hs.le)
    have hr : simplexRadius (ballToSimplex y) = ‖y.val‖ := by
      unfold simplexRadius
      rw [hmin]
      simp only [s]
      field_simp [hpos.ne', hμ.ne']
      ring
    unfold simplexToBallFun
    split_ifs with h0
    · exact (hcne h0).elim
    · rw [hcenter, hr, norm_smul, Real.norm_of_nonneg hs.le, smul_smul]
      have hmul : ‖y.val‖ / (s * ‖y.val‖) * s = 1 := by
        have hn : ‖y.val‖ ≠ 0 := norm_ne_zero_iff.2 hy
        field_simp [hs.ne', hn]
      rw [hmul, one_smul]

/-- Explicit homeomorphism between the topological standard `n`-simplex and the closed unit ball in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def stdSimplexDiskHomeo (n : ℕ) :
    StdSimplex ℝ (Fin (n + 1)) ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  Continuous.homeoOfEquivCompactToT2 (f :=
    { toFun w := ⟨simplexToBallFun w, by
        rw [Metric.mem_closedBall, dist_zero_right, norm_simplexToBallFun]
        exact simplexRadius_le_one w⟩
      invFun := ballToSimplex
      left_inv := ballToSimplex_simplexToBall
      right_inv y := Subtype.ext (simplexToBall_ballToSimplex y) })
    (continuous_simplexToBallFun.subtype_mk _)

lemma norm_stdSimplexDiskHomeo_eq_one_iff (n : ℕ) (w : StdSimplex ℝ (Fin (n + 1))) :
    ‖(stdSimplexDiskHomeo n w : EuclideanSpace ℝ (Fin n))‖ = 1 ↔
      ∃ j : Fin (n + 1), w.weights j = 0 := by
  change ‖simplexToBallFun w‖ = 1 ↔ _
  rw [norm_simplexToBallFun, simplexRadius_eq_one_iff]

/-- Isomorphism `|Δ[n]| ≅ 𝔻 n` in `TopCat.{u}`. -/
noncomputable def toTopStdSimplexIsoDisk (n : ℕ) :
    |(Δ[n] : SSet.{u})| ≅ TopCat.disk.{u} n :=
  TopCat.isoOfHomeo (((⦋n⦌.toTopHomeo).trans (stdSimplexDiskHomeo n)).trans Homeomorph.ulift.symm)

lemma toTopStdSimplexIsoDisk_hom_apply (n : ℕ) (w : StdSimplex ℝ (Fin (n + 1))) :
    (toTopStdSimplexIsoDisk.{u} n).hom (⦋n⦌.toTopHomeo.symm w) =
      ULift.up (stdSimplexDiskHomeo n w) := by
  change Homeomorph.ulift.symm (stdSimplexDiskHomeo n
    (⦋n⦌.toTopHomeo (⦋n⦌.toTopHomeo.symm w))) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

lemma toTop_map_yonedaEquiv_symm {X : SSet.{u}} {m : ℕ} (x : X _⦋m⦌)
    (w : StdSimplex ℝ (Fin (m + 1))) :
    toTop.map (yonedaEquiv.symm x) (⦋m⦌.toTopHomeo.symm w) = toTopObjMk x w := by
  rw [toTopObjMk_def]
  have hu := congrArg
    (fun f : SimplexCategory.toTop.{u}.obj ⦋m⦌ ⟶ |X| ↦ f (ULift.up w))
    (sSetTopAdj_unit_app_app_down X (op ⦋m⦌) x)
  exact hu.symm

lemma toTopObjMk_stdSimplex_eq {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    toTopObjMk (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌) : (Δ[n] : SSet.{u}) _⦋n⦌) w =
      ⦋n⦌.toTopHomeo.symm w := by
  rw [← toTop_map_yonedaEquiv_symm]
  have hy : yonedaEquiv.symm (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) = 𝟙 (Δ[n] : SSet.{u}) := by
    apply yonedaEquiv.injective; simp
  rw [hy, toTop.map_id]; rfl

lemma mem_range_diskBoundaryInclusion_toTopStdSimplexIsoDisk_iff (n : ℕ)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    (toTopStdSimplexIsoDisk.{u} n).hom (⦋n⦌.toTopHomeo.symm w) ∈
      Set.range (TopCat.diskBoundaryInclusion.{u} n) ↔
      ∃ j : Fin (n + 1), w.weights j = 0 := by
  rw [← norm_stdSimplexDiskHomeo_eq_one_iff n w, toTopStdSimplexIsoDisk_hom_apply]
  constructor
  · rintro ⟨⟨⟨p, hp⟩⟩, hpeq⟩
    have h1 : p = (stdSimplexDiskHomeo n w : EuclideanSpace ℝ (Fin n)) :=
      congrArg (fun z : TopCat.disk.{u} n ↦ (z.down : EuclideanSpace ℝ (Fin n))) hpeq
    rw [← h1]
    exact mem_sphere_zero_iff_norm.1 hp
  · intro hnorm
    refine ⟨ULift.up ⟨(stdSimplexDiskHomeo n w : EuclideanSpace ℝ (Fin n)),
      mem_sphere_zero_iff_norm.2 hnorm⟩, ?_⟩
    apply ULift.ext
    apply Subtype.ext
    rfl

end SimplexDiskHomeo

/-! ### 2. Compactness of realizations of finite simplicial sets and cell transport -/

section CellTransport

/-- Every point of `|X|` is realized from a nondegenerate simplex of `X`. -/
lemma exists_toTopObjMk_nonDegenerate (X : SSet.{u}) (p : |X|) :
    ∃ (σ : X.N) (w : StdSimplex ℝ (Fin (σ.dim + 1))), toTopObjMk σ.simplex w = p := by
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (toTop ⋙ forget TopCat) (denseAtUliftYoneda X)) p
  dsimp at y hy
  rw [Category.id_comp] at hy
  cases j with | mk left right hom =>
  cases left using SimplexCategory.rec with | _ n =>
  dsimp at y hy hom
  let hom' : (Δ[n] : SSet.{u}) ⟶ X := hom
  let y' : |(Δ[n] : SSet.{u})| := y
  let w : StdSimplex ℝ (Fin (n + 1)) := ⦋n⦌.toTopHomeo y'
  have hy' : toTopObjMk (yonedaEquiv hom') w = p := by
    rw [← toTop_map_yonedaEquiv_symm, Equiv.symm_apply_apply]
    change toTop.map hom' (⦋n⦌.toTopHomeo.symm (⦋n⦌.toTopHomeo y')) = p
    rw [Homeomorph.symm_apply_apply]
    exact hy
  obtain ⟨m, f, _, τ, hτ⟩ := X.exists_nonDegenerate (yonedaEquiv hom')
  refine ⟨N.mk τ.val τ.property, StdSimplex.map f w, ?_⟩
  change toTopObjMk τ.val (StdSimplex.map f w) = p
  rw [← toTopObjMk_map, ← hτ]
  exact hy'

/-- The geometric realization of any finite simplicial set is compact. -/
theorem sf_compactSpace_toTop_fin (X : SSet.{u}) [X.Finite] : CompactSpace |X| := by
  refine isCompact_univ_iff.1 ?_
  have huniv : (Set.univ : Set |X|) =
      ⋃ σ : X.N, Set.range (toTop.map (yonedaEquiv.symm σ.simplex)) := by
    ext p
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_range, true_iff]
    obtain ⟨σ, w, rfl⟩ := exists_toTopObjMk_nonDegenerate X p
    exact ⟨σ, ⦋σ.dim⦌.toTopHomeo.symm w, toTop_map_yonedaEquiv_symm σ.simplex w⟩
  rw [huniv]
  refine isCompact_iUnion fun σ ↦ ?_
  have hc : CompactSpace |(Δ[σ.dim] : SSet.{u})| :=
    ⦋σ.dim⦌.toTopHomeo.symm.compactSpace
  exact isCompact_range (toTop.map (yonedaEquiv.symm σ.simplex)).hom.continuous

/-- Transport an `AttachCells` structure along a colimit-preserving functor, replacing every basic
cell that occurs by an isomorphic arrow in the target category. -/
noncomputable def attachCellsMapOfIso {C D : Type*} [Category* C] [Category* D]
    {α : Type*} {A B : α → C} {g : ∀ a, A a ⟶ B a} {X₁ X₂ : C} {f : X₁ ⟶ X₂}
    (c : AttachCells.{u} g f) (L : C ⥤ D)
    [PreservesColimitsOfSize.{u, u} L] [PreservesColimitsOfSize.{0, 0} L]
    {A' B' : α → D} {g' : ∀ a, A' a ⟶ B' a}
    (e : c.ι → (a : α) → Arrow.mk (L.map (g a)) ≅ Arrow.mk (g' a)) :
    AttachCells.{u} g' (L.map f) := by
  let eL (i : c.ι) : L.obj (A (c.π i)) ≅ A' (c.π i) := Arrow.leftFunc.mapIso (e i (c.π i))
  let eR (i : c.ι) : L.obj (B (c.π i)) ≅ B' (c.π i) := Arrow.rightFunc.mapIso (e i (c.π i))
  let c1 : Cofan (fun i : c.ι ↦ A' (c.π i)) :=
    Cofan.mk (L.obj c.cofan₁.pt) fun i ↦ (eL i).inv ≫ L.map (c.cofan₁.inj i)
  let c2 : Cofan (fun i : c.ι ↦ B' (c.π i)) :=
    Cofan.mk (L.obj c.cofan₂.pt) fun i ↦ (eR i).inv ≫ L.map (c.cofan₂.inj i)
  let iso1 : Discrete.functor (fun i : c.ι ↦ A (c.π i)) ⋙ L ≅
      Discrete.functor (fun i : c.ι ↦ A' (c.π i)) :=
    Discrete.natIso fun i ↦ eL i.as
  let iso2 : Discrete.functor (fun i : c.ι ↦ B (c.π i)) ⋙ L ≅
      Discrete.functor (fun i : c.ι ↦ B' (c.π i)) :=
    Discrete.natIso fun i ↦ eR i.as
  have hc1 : IsColimit c1 :=
    (IsColimit.precomposeHomEquiv iso1 c1).toFun
      (IsColimit.ofIsoColimit (isColimitOfPreserves L c.isColimit₁)
        (Cocone.ext (Iso.refl _) fun ⟨i⟩ ↦ by
          dsimp [iso1]
          change L.map (c.cofan₁.inj i) ≫ 𝟙 _ = (eL i).hom ≫ (eL i).inv ≫ L.map (c.cofan₁.inj i)
          simp))
  have hc2 : IsColimit c2 :=
    (IsColimit.precomposeHomEquiv iso2 c2).toFun
      (IsColimit.ofIsoColimit (isColimitOfPreserves L c.isColimit₂)
        (Cocone.ext (Iso.refl _) fun ⟨i⟩ ↦ by
          dsimp [iso2]
          change L.map (c.cofan₂.inj i) ≫ 𝟙 _ = (eR i).hom ≫ (eR i).inv ≫ L.map (c.cofan₂.inj i)
          simp))
  exact
    { ι := c.ι
      π := c.π
      cofan₁ := c1
      cofan₂ := c2
      isColimit₁ := hc1
      isColimit₂ := hc2
      m := L.map c.m
      hm i := by
        change ((eL i).inv ≫ L.map (c.cofan₁.inj i)) ≫ L.map c.m =
          g' (c.π i) ≫ (eR i).inv ≫ L.map (c.cofan₂.inj i)
        rw [Category.assoc, ← Functor.map_comp, c.hm, Functor.map_comp, ← Category.assoc]
        have hw := (e i (c.π i)).inv.w
        dsimp [eL, eR] at hw ⊢
        rw [hw, Category.assoc]
      g₁ := L.map c.g₁
      g₂ := L.map c.g₂
      isPushout := L.map_isPushout c.isPushout }

/-- Transport a `ℕ`-indexed `RelativeCellComplex` along a colimit-preserving functor, given Arrow
isomorphisms on every basic cell that actually occurs. -/
noncomputable def relativeCellComplexMapOfIso {C D : Type*} [Category* C] [Category* D]
    {α : ℕ → Type*} {A B : (n : ℕ) → α n → C} {bc : (n : ℕ) → (a : α n) → A n a ⟶ B n a}
    {X Y : C} {f : X ⟶ Y} (c : RelativeCellComplex.{u} bc f) (L : C ⥤ D)
    [PreservesColimitsOfSize.{u, u} L] [PreservesColimitsOfSize.{0, 0} L]
    {A' B' : (n : ℕ) → α n → D} {bc' : (n : ℕ) → (a : α n) → A' n a ⟶ B' n a}
    (e : ∀ (n : ℕ) (_ : (c.attachCells n (not_isMax n)).ι) (a : α n),
      Arrow.mk (L.map (bc n a)) ≅ Arrow.mk (bc' n a)) :
    RelativeCellComplex.{u} bc' (L.map f) where
  F := c.F ⋙ L
  isoBot := L.mapIso c.isoBot
  incl :=
    { app n := L.map (c.incl.app n)
      naturality m n h := by
        dsimp
        rw [← L.map_comp, c.incl.naturality]
        simp }
  isColimit := isColimitOfPreserves L c.isColimit
  fac := by
    dsimp
    rw [← L.map_comp]
    exact congrArg L.map c.fac
  attachCells n hn := attachCellsMapOfIso (c.attachCells n hn) L (e n)

private lemma relativeCellComplexMapOfIso_cells_ι {C D : Type*} [Category* C] [Category* D]
    {α : ℕ → Type*} {A B : (n : ℕ) → α n → C} {bc : (n : ℕ) → (a : α n) → A n a ⟶ B n a}
    {X Y : C} {f : X ⟶ Y} (c : RelativeCellComplex.{u} bc f) (L : C ⥤ D)
    [PreservesColimitsOfSize.{u, u} L] [PreservesColimitsOfSize.{0, 0} L]
    {A' B' : (n : ℕ) → α n → D} {bc' : (n : ℕ) → (a : α n) → A' n a ⟶ B' n a}
    (e : ∀ (n : ℕ) (_ : (c.attachCells n (not_isMax n)).ι) (a : α n),
      Arrow.mk (L.map (bc n a)) ≅ Arrow.mk (bc' n a))
    (j : ℕ) (hj : ¬ IsMax j) (k : (c.attachCells j hj).ι) :
    (RelativeCellComplex.Cells.mk (c := relativeCellComplexMapOfIso c L e) j hj k).ι =
      (Arrow.rightFunc.mapIso (e j k ((c.attachCells j hj).π k))).inv ≫
        L.map (((c.attachCells j hj).cofan₂.inj k ≫ (c.attachCells j hj).g₂) ≫
          c.incl.app (Order.succ j)) := by
  change (((Arrow.rightFunc.mapIso (e j k ((c.attachCells j hj).π k))).inv ≫
      L.map ((c.attachCells j hj).cofan₂.inj k)) ≫
      L.map (c.attachCells j hj).g₂) ≫ L.map (c.incl.app (Order.succ j)) = _
  rw [Category.assoc, Category.assoc, ← L.map_comp, ← L.map_comp, Category.assoc]

/-! ### 3. Strong induction proving `|∂Δ[n]| ⟶ |Δ[n]| ≅ ∂𝔻 n ⟶ 𝔻 n` -/

private lemma toTopObjMk_boundary_eq_toTopObjMk_stdSimplex {n m : ℕ}
    (x : (∂Δ[n] : SSet.{u}) _⦋m⦌) (w : StdSimplex ℝ (Fin (m + 1))) :
    ⦋n⦌.toTopHomeo (toTop.map (∂Δ[n].ι) (toTopObjMk x w)) =
      StdSimplex.map (stdSimplex.objEquiv x.val) w := by
  rw [toTop_map_toTopObjMk]
  have hx : (∂Δ[n].ι).app (op ⦋m⦌) x =
      (Δ[n] : SSet.{u}).map (stdSimplex.objEquiv x.val).op (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) :=
    stdSimplex.ext _ _ fun _ ↦ rfl
  rw [hx, toTopObjMk_map, toTopObjMk_stdSimplex_eq, Homeomorph.apply_symm_apply]

private lemma strictMono_weights_eq {k₁ k₂ n : ℕ} {α₁ : ⦋k₁⦌ ⟶ ⦋n⦌} {α₂ : ⦋k₂⦌ ⟶ ⦋n⦌}
    (hα₁ : Function.Injective α₁.toOrderHom) (hα₂ : Function.Injective α₂.toOrderHom)
    {w₁ : StdSimplex ℝ (Fin (k₁ + 1))} {w₂ : StdSimplex ℝ (Fin (k₂ + 1))}
    (hw₁ : ∀ i, 0 < w₁.weights i) (hw₂ : ∀ i, 0 < w₂.weights i)
    (heq : StdSimplex.map α₁ w₁ = StdSimplex.map α₂ w₂) :
    ∃ h : k₁ = k₂, (h ▸ α₁ = α₂) ∧ (h ▸ w₁ = w₂) := by
  have hsupp (k : ℕ) (α : ⦋k⦌ ⟶ ⦋n⦌) (hα : Function.Injective α.toOrderHom)
      (w : StdSimplex ℝ (Fin (k + 1))) (hw : ∀ i, 0 < w.weights i) (j : Fin (n + 1)) :
      0 < (StdSimplex.map α w).weights j ↔ j ∈ Set.range α.toOrderHom := by
    rw [StdSimplex.weights_map]
    constructor
    · intro hpos
      by_contra hmem
      have h0 : (Finsupp.mapDomain α.toOrderHom w.weights) j = 0 :=
        Finsupp.mapDomain_of_notMem_range w.weights j hmem
      change 0 < (Finsupp.mapDomain α.toOrderHom w.weights) j at hpos
      linarith
    · rintro ⟨i, rfl⟩
      change 0 < (Finsupp.mapDomain α.toOrderHom w.weights) (α.toOrderHom i)
      rw [Finsupp.mapDomain_apply_of_injective hα]
      exact hw i
  have hrange : Set.range α₁.toOrderHom = Set.range α₂.toOrderHom := by
    ext j
    rw [← hsupp k₁ α₁ hα₁ w₁ hw₁, ← hsupp k₂ α₂ hα₂ w₂ hw₂, heq]
  have himg : Finset.univ.image α₁.toOrderHom = Finset.univ.image α₂.toOrderHom := by
    ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact Set.ext_iff.1 hrange j
  have hcard : k₁ + 1 = k₂ + 1 := by
    have h1 : (Finset.univ.image α₁.toOrderHom).card = k₁ + 1 := by
      rw [Finset.card_image_of_injective _ hα₁, Finset.card_univ, Fintype.card_fin]
    have h2 : (Finset.univ.image α₂.toOrderHom).card = k₂ + 1 := by
      rw [Finset.card_image_of_injective _ hα₂, Finset.card_univ, Fintype.card_fin]
    rw [← h1, himg, h2]
  obtain rfl : k₁ = k₂ := Nat.succ.inj hcard
  have hαeq : α₁ = α₂ := by
    have hsm₁ : StrictMono α₁.toOrderHom := α₁.toOrderHom.monotone.strictMono_of_injective hα₁
    have hsm₂ : StrictMono α₂.toOrderHom := α₂.toOrderHom.monotone.strictMono_of_injective hα₂
    have hpt : ∀ (m : ℕ) (hm : m < k₁ + 1),
        α₁.toOrderHom ⟨m, hm⟩ = α₂.toOrderHom ⟨m, hm⟩ := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm
        let i : Fin (k₁ + 1) := ⟨m, hm⟩
        rcases lt_trichotomy (α₁.toOrderHom i) (α₂.toOrderHom i) with hlt | he | hgt
        · exfalso
          obtain ⟨j, hj⟩ : α₁.toOrderHom i ∈ Set.range α₂.toOrderHom :=
            hrange ▸ Set.mem_range_self i
          have hji : j < i := hsm₂.lt_iff_lt.1 (hj.symm ▸ hlt)
          have hjeq : α₁.toOrderHom j = α₂.toOrderHom j := ih j.val hji j.isLt
          exact (ne_of_lt hji) (hα₁ (hjeq.trans hj))
        · exact he
        · exfalso
          obtain ⟨j, hj⟩ : α₂.toOrderHom i ∈ Set.range α₁.toOrderHom :=
            hrange.symm ▸ Set.mem_range_self i
          have hji : j < i := hsm₁.lt_iff_lt.1 (hj.symm ▸ hgt)
          have hjeq : α₁.toOrderHom j = α₂.toOrderHom j := ih j.val hji j.isLt
          exact (ne_of_lt hji) (hα₂ (hjeq.symm.trans hj))
    ext i
    exact congrArg Fin.val (hpt i.val i.isLt)
  subst hαeq
  refine ⟨rfl, rfl, ?_⟩
  ext i
  have h1 := congrArg (fun u : StdSimplex ℝ (Fin (n + 1)) ↦ u.weights (α₁.toOrderHom i)) heq
  rw [StdSimplex.weights_map, StdSimplex.weights_map] at h1
  change (Finsupp.mapDomain α₁.toOrderHom w₁.weights) (α₁.toOrderHom i) =
    (Finsupp.mapDomain α₁.toOrderHom w₂.weights) (α₁.toOrderHom i) at h1
  rw [Finsupp.mapDomain_apply_of_injective hα₁, Finsupp.mapDomain_apply_of_injective hα₁] at h1
  exact h1

private lemma nonDegenerate_boundary_dim_lt {n k : ℕ}
    (x : (∂Δ[n] : SSet.{u}).nonDegenerate k) : k < n := by
  have hx := x.property
  rw [Subcomplex.mem_nonDegenerate_iff] at hx
  have hinj : Function.Injective (stdSimplex.objEquiv x.val.val).toOrderHom := by
    rw [stdSimplex.mem_nonDegenerate_iff_mono] at hx
    exact SimplexCategory.mono_iff_injective.1 hx
  have hle : k + 1 ≤ n + 1 := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  have hne : k ≠ n := by
    rintro rfl
    have hsurj : Function.Surjective (stdSimplex.objEquiv x.val.val).toOrderHom :=
      Finite.injective_iff_surjective.1 hinj
    obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range x.val.val).1 x.val.property
    obtain ⟨i, hi⟩ := hsurj j
    exact hj ⟨i, hi⟩
  omega

private lemma isEmpty_toTop_bot {X : SSet.{u}} : IsEmpty |((⊥ : X.Subcomplex) : SSet.{u})| := by
  have hc : IsColimit (toTop.mapCocone (asEmptyCocone ((⊥ : X.Subcomplex) : SSet.{u}))) :=
    isColimitOfPreserves toTop (Subcomplex.isInitialBot (X := X))
  let coc : Cocone (Functor.empty SSet.{u} ⋙ toTop) :=
    Cocone.mk (TopCat.of PEmpty.{u + 1})
      { app x := x.as.elim
        naturality x := x.as.elim }
  exact Function.isEmpty (hc.desc coc)

private lemma isEmpty_diskBoundary_zero : IsEmpty (TopCat.diskBoundary.{u} 0) :=
  ⟨fun ⟨⟨p, hp⟩⟩ ↦ by
    have h1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hp
    have h0 : p = 0 := Subsingleton.elim p 0
    rw [h0, norm_zero] at h1
    norm_num at h1⟩

private def BoundaryIsoData (n : ℕ) : Type u :=
  { e : Arrow.mk (toTop.map (∂Δ[n].ι : (∂Δ[n] : SSet.{u}) ⟶ Δ[n])) ≅
      Arrow.mk (TopCat.diskBoundaryInclusion.{u} n) //
    Arrow.rightFunc.mapIso e = toTopStdSimplexIsoDisk.{u} n }

private noncomputable def buildBoundaryIsoData (n : ℕ) : BoundaryIsoData.{u} n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      have he1 : IsEmpty |(∂Δ[0] : SSet.{u})| := by
        let e : |(∂Δ[0] : SSet.{u})| ≅ |((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})| :=
          toTop.mapIso (Subcomplex.eqToIso boundary_zero)
        have : IsEmpty |((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})| := isEmpty_toTop_bot
        exact Function.isEmpty e.hom
      have he2 : IsEmpty (TopCat.diskBoundary.{u} 0) := isEmpty_diskBoundary_zero
      let eL : |(∂Δ[0] : SSet.{u})| ≅ TopCat.diskBoundary.{u} 0 :=
        TopCat.isoOfHomeo
          { toFun := isEmptyElim
            invFun := isEmptyElim
            left_inv := isEmptyElim
            right_inv := isEmptyElim
            continuous_toFun := continuous_of_discreteTopology
            continuous_invFun := continuous_of_discreteTopology }
      refine ⟨Arrow.isoMk eL (toTopStdSimplexIsoDisk 0) (by ext x; exact (he1.false x).elim), rfl⟩
    | succ m =>
      let c := SSet.relativeCellComplex (∂Δ[m + 1] : SSet.{u})
      let cTop : TopCat.RelativeCWComplex
          (toTop.map (Subcomplex.ι (⊥ : (∂Δ[m + 1] : SSet.{u}).Subcomplex))) :=
        relativeCellComplexMapOfIso c toTop fun k cell _ ↦
          (ih k (nonDegenerate_boundary_dim_lt ⟨cell.simplex, cell.nonDegenerate⟩)).val
      have hcell_eq (γ : cTop.Cells) (w : StdSimplex ℝ (Fin (γ.j + 1))) :
          γ.ι ((toTopStdSimplexIsoDisk.{u} γ.j).hom (⦋γ.j⦌.toTopHomeo.symm w)) =
            toTopObjMk γ.k.simplex w := by
        rcases γ with ⟨j, hj, k⟩
        let k' : (c.attachCells j hj).ι := k
        have hι := relativeCellComplexMapOfIso_cells_ι c toTop
          (fun k cell _ ↦
            (ih k (nonDegenerate_boundary_dim_lt ⟨cell.simplex, cell.nonDegenerate⟩)).val) j hj k'
        change (RelativeCellComplex.Cells.mk (c := cTop) j hj k').ι _ = _
        rw [show (RelativeCellComplex.Cells.mk (c := cTop) j hj k').ι = _ from hι,
          ConcreteCategory.comp_apply]
        have hright : (Arrow.rightFunc.mapIso
            (ih j (nonDegenerate_boundary_dim_lt ⟨k'.simplex, k'.nonDegenerate⟩)).val) =
            toTopStdSimplexIsoDisk.{u} j :=
          (ih j _).property
        rw [hright]
        have hinv : (toTopStdSimplexIsoDisk.{u} j).inv
            ((toTopStdSimplexIsoDisk.{u} j).hom (⦋j⦌.toTopHomeo.symm w)) =
            ⦋j⦌.toTopHomeo.symm w := by
          rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id]; rfl
        rw [hinv]
        have hc_cell : ((c.attachCells j (not_isMax j)).cofan₂.inj k' ≫
            (c.attachCells j (not_isMax j)).g₂) ≫ c.incl.app (Order.succ j) =
            yonedaEquiv.symm k'.simplex := by
          rw [Category.assoc]
          exact k'.ι_b_ι
        rw [hc_cell, toTop_map_yonedaEquiv_symm]
      have hdecomp (p : |(∂Δ[m + 1] : SSet.{u})|) :
          ∃ (k : ℕ) (σ : (∂Δ[m + 1] : SSet.{u}).nonDegenerate k)
            (w : StdSimplex ℝ (Fin (k + 1))),
            (∀ i, 0 < w.weights i) ∧ toTopObjMk σ.val w = p := by
        have hp : p ∈ Set.range (toTop.map
              (Subcomplex.ι (⊥ : (∂Δ[m + 1] : SSet.{u}).Subcomplex))) ∪
            ⋃ γ : cTop.Cells, γ.ι '' (Set.range (TopCat.diskBoundaryInclusion γ.j))ᶜ := by
          rw [cTop.range_union_iUnion_image_cells_ι]; trivial
        rcases hp with ⟨x, _⟩ | hp
        · exact (isEmpty_toTop_bot.false x).elim
        · obtain ⟨γ, z, hz, rfl⟩ := Set.mem_iUnion.1 hp
          let w := ⦋γ.j⦌.toTopHomeo ((toTopStdSimplexIsoDisk.{u} γ.j).inv z)
          have hz_eq : (toTopStdSimplexIsoDisk.{u} γ.j).hom (⦋γ.j⦌.toTopHomeo.symm w) = z := by
            simp only [w, Homeomorph.symm_apply_apply]
            rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id]; rfl
          have hw : ∀ i, 0 < w.weights i := fun i ↦ lt_of_le_of_ne (w.weights_nonneg i) fun h0 ↦
            hz ((mem_range_diskBoundaryInclusion_toTopStdSimplexIsoDisk_iff γ.j w).2
              ⟨i, h0.symm⟩ |> (hz_eq ▸ ·))
          exact ⟨γ.j, ⟨γ.k.simplex, γ.k.nonDegenerate⟩, w, hw,
            (hcell_eq γ w).symm.trans (congrArg γ.ι hz_eq)⟩
      have hinj : Function.Injective
          (toTop.map (∂Δ[m + 1].ι : (∂Δ[m + 1] : SSet.{u}) ⟶ Δ[m + 1])) := by
        intro p₁ p₂ hp
        obtain ⟨k₁, σ₁, w₁, hw₁, rfl⟩ := hdecomp p₁
        obtain ⟨k₂, σ₂, w₂, hw₂, rfl⟩ := hdecomp p₂
        have h1 : StdSimplex.map (stdSimplex.objEquiv σ₁.val.val) w₁ =
            StdSimplex.map (stdSimplex.objEquiv σ₂.val.val) w₂ := by
          rw [← toTopObjMk_boundary_eq_toTopObjMk_stdSimplex,
            ← toTopObjMk_boundary_eq_toTopObjMk_stdSimplex, hp]
        have hi₁ : Function.Injective (stdSimplex.objEquiv σ₁.val.val).toOrderHom := by
          have hnd := (Subcomplex.mem_nonDegenerate_iff _ _).1 σ₁.property
          exact SimplexCategory.mono_iff_injective.1
            ((stdSimplex.mem_nonDegenerate_iff_mono _).1 hnd)
        have hi₂ : Function.Injective (stdSimplex.objEquiv σ₂.val.val).toOrderHom := by
          have hnd := (Subcomplex.mem_nonDegenerate_iff _ _).1 σ₂.property
          exact SimplexCategory.mono_iff_injective.1
            ((stdSimplex.mem_nonDegenerate_iff_mono _).1 hnd)
        obtain ⟨hk, hα, hw⟩ := strictMono_weights_eq hi₁ hi₂ hw₁ hw₂ h1
        subst hk
        dsimp at hα hw
        have hσ : σ₁.val = σ₂.val := Subtype.ext (stdSimplex.objEquiv.injective hα)
        rw [hσ, hw]
      let f : |(∂Δ[m + 1] : SSet.{u})| ⟶ TopCat.disk.{u} (m + 1) :=
        toTop.map (∂Δ[m + 1].ι) ≫ (toTopStdSimplexIsoDisk.{u} (m + 1)).hom
      have hrange : Set.range f = Set.range (TopCat.diskBoundaryInclusion.{u} (m + 1)) := by
        ext z
        let w := ⦋m + 1⦌.toTopHomeo ((toTopStdSimplexIsoDisk.{u} (m + 1)).inv z)
        have hz : (toTopStdSimplexIsoDisk.{u} (m + 1)).hom (⦋m + 1⦌.toTopHomeo.symm w) = z := by
          simp only [w, Homeomorph.symm_apply_apply]
          rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id]; rfl
        rw [← hz, mem_range_diskBoundaryInclusion_toTopStdSimplexIsoDisk_iff]
        constructor
        · rintro ⟨p, hp⟩
          obtain ⟨k, σ, u, _, rfl⟩ := hdecomp p
          have hw_eq : StdSimplex.map (stdSimplex.objEquiv σ.val.val) u = w := by
            rw [← toTopObjMk_boundary_eq_toTopObjMk_stdSimplex]
            have h2 := congrArg (toTopStdSimplexIsoDisk.{u} (m + 1)).inv hp
            have hL : (toTopStdSimplexIsoDisk.{u} (m + 1)).inv (f (toTopObjMk σ.val u)) =
                toTop.map (∂Δ[m + 1].ι) (toTopObjMk σ.val u) := by
              change (f ≫ (toTopStdSimplexIsoDisk.{u} (m + 1)).inv) (toTopObjMk σ.val u) = _
              simp [f]
            have hR : (toTopStdSimplexIsoDisk.{u} (m + 1)).inv
                ((toTopStdSimplexIsoDisk.{u} (m + 1)).hom (⦋m + 1⦌.toTopHomeo.symm w)) =
                ⦋m + 1⦌.toTopHomeo.symm w := by
              rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id]; rfl
            rw [hL, hR] at h2
            simpa using congrArg ⦋m + 1⦌.toTopHomeo h2
          obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range σ.val.val).1 σ.val.property
          refine ⟨j, ?_⟩
          rw [← hw_eq, StdSimplex.weights_map]
          exact Finsupp.mapDomain_of_notMem_range u.weights j fun ⟨i, hi⟩ ↦ hj ⟨i, hi⟩
        · rintro ⟨j, hj⟩
          let u : StdSimplex ℝ (Fin (m + 1)) :=
            { weights := Finsupp.equivFunOnFinite.symm fun i ↦ w.weights (j.succAbove i)
              nonneg := fun i ↦ w.weights_nonneg (j.succAbove i)
              total := by
                rw [Finsupp.sum_fintype _ _ (by simp)]
                change ∑ i : Fin (m + 1), w.weights (j.succAbove i) = 1
                have htot := w.total_of_fintype
                rw [Fin.sum_univ_succAbove _ j, hj, zero_add] at htot
                exact htot }
          have hmap : StdSimplex.map (SimplexCategory.δ j) u = w := by
            ext k
            rw [StdSimplex.weights_map]
            by_cases hkj : k = j
            · subst hkj
              rw [hj]
              exact Finsupp.mapDomain_of_notMem_range u.weights k fun ⟨i, hi⟩ ↦
                Fin.succAbove_ne k i hi
            · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkj
              have hinjδ : Function.Injective (SimplexCategory.δ j).toOrderHom :=
                Fin.succAbove_right_injective
              change (Finsupp.mapDomain (SimplexCategory.δ j).toOrderHom u.weights)
                ((SimplexCategory.δ j).toOrderHom i) = w.weights (j.succAbove i)
              rw [Finsupp.mapDomain_apply_of_injective hinjδ]
              rfl
          let x : (∂Δ[m + 1] : SSet.{u}) _⦋m⦌ :=
            ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ j),
              (mem_boundary_iff_notMem_range _).2 ⟨j, by
                rintro ⟨i, hi⟩
                change j.succAbove i = j at hi
                exact Fin.succAbove_ne j i hi⟩⟩
          refine ⟨toTopObjMk x u, ?_⟩
          simp only [f, ConcreteCategory.comp_apply]
          congr 1
          apply ⦋m + 1⦌.toTopHomeo.injective
          rw [Homeomorph.apply_symm_apply, toTopObjMk_boundary_eq_toTopObjMk_stdSimplex]
          simpa [x] using hmap
      have hcomp : CompactSpace |(∂Δ[m + 1] : SSet.{u})| := sf_compactSpace_toTop_fin _
      have hf_inj : Function.Injective f :=
        (TopCat.homeoOfIso (toTopStdSimplexIsoDisk.{u} (m + 1))).injective.comp hinj
      have hbi : Topology.IsClosedEmbedding (TopCat.diskBoundaryInclusion.{u} (m + 1)) :=
        TauCeti.TopCat.isClosedEmbedding_diskBoundaryInclusion (m + 1)
      have hlift (p : |(∂Δ[m + 1] : SSet.{u})|) :
          ∃! s : TopCat.diskBoundary.{u} (m + 1), TopCat.diskBoundaryInclusion (m + 1) s = f p := by
        obtain ⟨s, hs⟩ := hrange ▸ Set.mem_range_self p
        exact ⟨s, hs, fun s' hs' ↦ hbi.injective (hs'.trans hs.symm)⟩
      let gFun : |(∂Δ[m + 1] : SSet.{u})| → TopCat.diskBoundary.{u} (m + 1) :=
        fun p ↦ (hlift p).choose
      have hg_spec (p : |(∂Δ[m + 1] : SSet.{u})|) :
          TopCat.diskBoundaryInclusion (m + 1) (gFun p) = f p := (hlift p).choose_spec.1
      have hg_cont : Continuous gFun := by
        rw [hbi.isEmbedding.isInducing.continuous_iff]
        have heq : (TopCat.diskBoundaryInclusion (m + 1) ∘ gFun) = f := funext hg_spec
        rw [heq]; exact f.hom.continuous
      have hg_bij : Function.Bijective gFun := by
        refine ⟨fun p₁ p₂ h ↦ hf_inj ((hg_spec p₁).symm.trans (congrArg _ h |>.trans (hg_spec p₂))),
          fun s ↦ ?_⟩
        obtain ⟨p, hp⟩ := hrange.symm ▸ Set.mem_range_self s
        exact ⟨p, hbi.injective ((hg_spec p).trans hp)⟩
      have ht2 : T2Space (TopCat.diskBoundary.{u} (m + 1)) :=
        hbi.isEmbedding.t2Space
      let eL : |(∂Δ[m + 1] : SSet.{u})| ≅ TopCat.diskBoundary.{u} (m + 1) :=
        TopCat.isoOfHomeo (Continuous.homeoOfEquivCompactToT2
          (f := Equiv.ofBijective gFun hg_bij) hg_cont)
      refine ⟨Arrow.isoMk eL (toTopStdSimplexIsoDisk (m + 1)) ?_, rfl⟩
      ext p
      exact hg_spec p

/-- Canonical arrow isomorphism `(|∂Δ[n]| ⟶ |Δ[n]|) ≅ (∂𝔻 n ⟶ 𝔻 n)` whose right leg is
`toTopStdSimplexIsoDisk n`. -/
noncomputable def toTopBoundaryIsoDiskBoundary (n : ℕ) :
    Arrow.mk (toTop.map (∂Δ[n].ι : (∂Δ[n] : SSet.{u}) ⟶ Δ[n])) ≅
      Arrow.mk (TopCat.diskBoundaryInclusion.{u} n) :=
  (buildBoundaryIsoData n).val

@[simp]
lemma toTopBoundaryIsoDiskBoundary_right (n : ℕ) :
    Arrow.rightFunc.mapIso (toTopBoundaryIsoDiskBoundary.{u} n) = toTopStdSimplexIsoDisk.{u} n :=
  (buildBoundaryIsoData n).property

end CellTransport

/-! ### 4. CW structure, closed embeddings, Hausdorffness, and compact support -/

section CWProperties

/-- Every monomorphism `i : X ⟶ Y` of simplicial sets realizes to a categorical relative CW complex
`toTop.map i : |X| ⟶ |Y|`. -/
noncomputable def toTopRelativeCWComplex {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
    TopCat.RelativeCWComplex (toTop.map i) :=
  relativeCellComplexMapOfIso (SSet.relativeCellComplexOfMono i) toTop fun n _ _ ↦
    toTopBoundaryIsoDiskBoundary.{u} n

/-- Realization sends every monomorphism of simplicial sets to a closed embedding. -/
theorem isClosedEmbedding_toTop_map_of_mono {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
    Topology.IsClosedEmbedding (toTop.map i) :=
  (toTopRelativeCWComplex i).isClosedEmbedding

/-- The geometric realization `|X|` of every simplicial set `X` is Hausdorff. -/
instance t2Space_toTop (X : SSet.{u}) : T2Space |X| :=
  have : T2Space |((⊥ : X.Subcomplex) : SSet.{u})| :=
    have : IsEmpty |((⊥ : X.Subcomplex) : SSet.{u})| := isEmpty_toTop_bot
    inferInstance
  (toTopRelativeCWComplex (Subcomplex.ι (⊥ : X.Subcomplex))).t2Space

private lemma toTopRelativeCWComplex_cell_apply (X : SSet.{u})
    (γ : (toTopRelativeCWComplex (Subcomplex.ι (⊥ : X.Subcomplex))).Cells)
    (w : StdSimplex ℝ (Fin (γ.j + 1))) :
    γ.ι ((toTopStdSimplexIsoDisk.{u} γ.j).hom (⦋γ.j⦌.toTopHomeo.symm w)) =
      toTopObjMk γ.k.simplex w := by
  let c := SSet.relativeCellComplex X
  rcases γ with ⟨j, hj, k⟩
  let k' : (c.attachCells j hj).ι := k
  have hι := relativeCellComplexMapOfIso_cells_ι c toTop
    (fun n _ _ ↦ toTopBoundaryIsoDiskBoundary.{u} n) j hj k'
  change (RelativeCellComplex.Cells.mk
    (c := toTopRelativeCWComplex (Subcomplex.ι (⊥ : X.Subcomplex))) j hj k').ι _ = _
  rw [show (RelativeCellComplex.Cells.mk
    (c := toTopRelativeCWComplex (Subcomplex.ι (⊥ : X.Subcomplex))) j hj k').ι = _ from hι,
    ConcreteCategory.comp_apply, toTopBoundaryIsoDiskBoundary_right]
  have hinv : (toTopStdSimplexIsoDisk.{u} j).inv
      ((toTopStdSimplexIsoDisk.{u} j).hom (⦋j⦌.toTopHomeo.symm w)) =
      ⦋j⦌.toTopHomeo.symm w := by
    rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id]; rfl
  rw [hinv]
  have hc_cell : ((c.attachCells j (not_isMax j)).cofan₂.inj k' ≫
      (c.attachCells j (not_isMax j)).g₂) ≫ c.incl.app (Order.succ j) =
      yonedaEquiv.symm k'.simplex := by
    rw [Category.assoc]
    exact k'.ι_b_ι
  rw [hc_cell, toTop_map_yonedaEquiv_symm]

/-- **Unique interior barycentric coordinates**: every point `p : |X|` has a unique presentation
`toTopObjMk σ.simplex w = p` with `σ : X.N` nondegenerate and `w` strictly interior. -/
theorem existsUnique_nonDegenerate_interior (X : SSet.{u}) (p : |X|) :
    ∃ (σ : X.N) (w : StdSimplex ℝ (Fin (σ.dim + 1))),
      (∀ i, 0 < w.weights i) ∧ toTopObjMk σ.simplex w = p ∧
      ∀ (σ' : X.N) (w' : StdSimplex ℝ (Fin (σ'.dim + 1))),
        (∀ i, 0 < w'.weights i) → toTopObjMk σ'.simplex w' = p →
        ∃ h : σ' = σ, (congrArg (fun s : X.N ↦ s.dim) h ▸ w') = w := by
  let cTop := toTopRelativeCWComplex (Subcomplex.ι (⊥ : X.Subcomplex))
  have hp : p ∈ Set.range (toTop.map (Subcomplex.ι (⊥ : X.Subcomplex))) ∪
      ⋃ γ : cTop.Cells, γ.ι '' (Set.range (TopCat.diskBoundaryInclusion γ.j))ᶜ := by
    rw [cTop.range_union_iUnion_image_cells_ι]; trivial
  rcases hp with ⟨x, _⟩ | hp
  · exact (isEmpty_toTop_bot.false x).elim
  · obtain ⟨γ, z, hz, rfl⟩ := Set.mem_iUnion.1 hp
    let w := ⦋γ.j⦌.toTopHomeo ((toTopStdSimplexIsoDisk.{u} γ.j).inv z)
    have hz_eq : (toTopStdSimplexIsoDisk.{u} γ.j).hom (⦋γ.j⦌.toTopHomeo.symm w) = z := by
      simp only [w, Homeomorph.symm_apply_apply]
      rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id]; rfl
    have hw : ∀ i, 0 < w.weights i := fun i ↦ lt_of_le_of_ne (w.weights_nonneg i) fun h0 ↦
      hz ((mem_range_diskBoundaryInclusion_toTopStdSimplexIsoDisk_iff γ.j w).2
        ⟨i, h0.symm⟩ |> (hz_eq ▸ ·))
    let σ : X.N := N.mk γ.k.simplex γ.k.nonDegenerate
    refine ⟨σ, w, hw, (toTopRelativeCWComplex_cell_apply X γ w).symm.trans (congrArg γ.ι hz_eq), ?_⟩
    intro σ' w' hw' hEq'
    let γ' : cTop.Cells :=
      { j := σ'.dim
        hj := not_isMax σ'.dim
        k := { simplex := σ'.simplex, nonDegenerate := σ'.nonDegenerate, notMem := by simp } }
    let z' := (toTopStdSimplexIsoDisk.{u} γ'.j).hom (⦋γ'.j⦌.toTopHomeo.symm w')
    have hz' : z' ∈ (Set.range (TopCat.diskBoundaryInclusion γ'.j))ᶜ := by
      intro hmem
      obtain ⟨i, hi⟩ := (mem_range_diskBoundaryInclusion_toTopStdSimplexIsoDisk_iff γ'.j w').1 hmem
      linarith [hw' i]
    have hγeq_val : γ'.ι z' = γ.ι z :=
      (toTopRelativeCWComplex_cell_apply X γ' w').trans hEq'
    have hγγ' : γ' = γ := by
      by_contra hne
      exact Set.disjoint_left.1 (cTop.disjoint_image_cells_ι hne)
        ⟨z', hz', rfl⟩ ⟨z, hz, hγeq_val.symm⟩
    have hσeq : σ' = σ :=
      congrArg (fun c : cTop.Cells ↦ N.mk c.k.simplex c.k.nonDegenerate) hγγ'
    refine ⟨hσeq, ?_⟩
    have hstep : ∀ (γ₁ : cTop.Cells) (w₁ : StdSimplex ℝ (Fin (γ₁.j + 1))) (hγ : γ₁ = γ),
        ((toTopStdSimplexIsoDisk.{u} γ₁.j).hom (⦋γ₁.j⦌.toTopHomeo.symm w₁) ∈
          (Set.range (TopCat.diskBoundaryInclusion γ₁.j))ᶜ) →
        γ₁.ι ((toTopStdSimplexIsoDisk.{u} γ₁.j).hom (⦋γ₁.j⦌.toTopHomeo.symm w₁)) = γ.ι z →
        (congrArg RelativeCellComplex.Cells.j hγ ▸ w₁) = w := by
      rintro γ₁ w₁ rfl hz₁ hval
      dsimp
      have hemb := cTop.isEmbedding_domRestrict_cells_ι γ₁
      have hzz₁ : (toTopStdSimplexIsoDisk.{u} γ₁.j).hom (⦋γ₁.j⦌.toTopHomeo.symm w₁) = z :=
        congrArg Subtype.val (hemb.injective (a₁ := ⟨_, hz₁⟩) (a₂ := ⟨z, hz⟩) hval)
      apply ⦋γ₁.j⦌.toTopHomeo.symm.injective
      apply (TopCat.homeoOfIso (toTopStdSimplexIsoDisk.{u} γ₁.j)).injective
      exact hzz₁.trans hz_eq.symm
    exact hstep γ' w' hγγ' hz' hγeq_val

/-- **Compact support**: every compact subset of `|X|` lies in the realization of a finite
subcomplex of `X`. -/
theorem sf_ex_fin_subcx_of_isCompact (X : SSet.{u}) {K : Set |X|} (hK : IsCompact K) :
    ∃ A : X.Subcomplex, SSet.Finite A ∧ K ⊆ Set.range (toTop.map A.ι) := by
  let cTop := toTopRelativeCWComplex (Subcomplex.ι (⊥ : X.Subcomplex))
  let _ := cTop.toRelCWComplex
  have hfin := TauCeti.finite_setOf_nonempty_inter_openCell_of_isCompact
    (C := (Set.univ : Set (toTop.obj X)))
    (D := Set.range (toTop.map (Subcomplex.ι (⊥ : X.Subcomplex)))) hK
  let S : Set (Σ n, cTop.toRelCWComplex.cell n) :=
    Set.ofPred fun a ↦
      (K ∩ Topology.RelCWComplex.openCell (C := (Set.univ : Set (toTop.obj X))) a.1 a.2).Nonempty
  have hSfin : _root_.Finite S := hfin.to_subtype
  let cellSub (a : S) : X.Subcomplex :=
    let k := cTop.toRelCWComplexCellEquiv a.val.1 a.val.2
    Subcomplex.range (yonedaEquiv.symm k.simplex)
  let A : X.Subcomplex := ⨆ a : S, cellSub a
  have hAfin : SSet.Finite A := (SSet.finite_iSup_iff cellSub).2 fun a ↦ SSet.finite_range _
  refine ⟨A, hAfin, fun p hp ↦ ?_⟩
  have hmem : p ∈ Set.range (toTop.map (Subcomplex.ι (⊥ : X.Subcomplex))) ∪
      ⋃ (n : ℕ) (i : cTop.toRelCWComplex.cell n),
        Topology.RelCWComplex.openCell (C := (Set.univ : Set (toTop.obj X))) n i := by
    rw [Topology.RelCWComplex.union_iUnion_openCell_eq_complex]; trivial
  rcases hmem with ⟨x, _⟩ | hmem
  · exact (isEmpty_toTop_bot.false x).elim
  · obtain ⟨n, i, hpi⟩ := by simpa only [Set.mem_iUnion] using hmem
    let a : S := ⟨⟨n, i⟩, ⟨p, hp, hpi⟩⟩
    have hclosed : p ∈ Topology.RelCWComplex.closedCell (C := (Set.univ : Set (toTop.obj X))) n i :=
      Topology.RelCWComplex.openCell_subset_closedCell n i hpi
    rw [cTop.toRelCWComplex_closedCell n i] at hclosed
    obtain ⟨z, rfl⟩ := hclosed
    let k := cTop.toRelCWComplexCellEquiv n i
    let γ : cTop.Cells := ⟨n, not_isMax n, k⟩
    let w := ⦋n⦌.toTopHomeo ((toTopStdSimplexIsoDisk.{u} n).inv z)
    have hz : (toTopStdSimplexIsoDisk.{u} n).hom (⦋n⦌.toTopHomeo.symm w) = z := by
      simp only [w, Homeomorph.symm_apply_apply]
      rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id]; rfl
    have hγp : γ.ι z = toTopObjMk k.simplex w := by
      rw [← hz]; exact toTopRelativeCWComplex_cell_apply X γ w
    change γ.ι z ∈ Set.range (toTop.map A.ι)
    rw [hγp]
    have hfac : yonedaEquiv.symm k.simplex =
        (Subcomplex.toRange (yonedaEquiv.symm k.simplex) ≫
          Subcomplex.homOfLE (le_iSup cellSub a)) ≫ A.ι := by
      simp [cellSub, A]
    refine ⟨toTop.map (Subcomplex.toRange (yonedaEquiv.symm k.simplex) ≫
      Subcomplex.homOfLE (le_iSup cellSub a)) (⦋n⦌.toTopHomeo.symm w), ?_⟩
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← hfac, toTop_map_yonedaEquiv_symm]

end CWProperties


end SSet
