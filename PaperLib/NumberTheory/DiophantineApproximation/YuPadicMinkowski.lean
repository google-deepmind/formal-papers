module

public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicCovolume
public import Mathlib.Analysis.Convex.Body
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
public import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Minkowski Covering, Ball Counting, and Quotient Sumsets for Kunrui Yu's Theorem

This module builds on `YuPadicCovolume` to prove:

1. Existence of a short `ℤ`-basis via Minkowski's second theorem (`exists_short_basis_sum_norm_le`).
2. Nearest-lattice-point covering (`exists_lattice_point_near`) and upper/lower counts of lattice
   points in Euclidean balls (`lattice_ball_ncard_ge`, `lattice_ball_ncard_le`).
3. Exact `t`-fold sumset inclusion `t Ω ⊇ Λ ∩ E((1 - ε) t U)` via Euclidean-division coordinate
   rounding (`lattice_sumset_mem`, `weightedBall_minkowski_bounds`).
4. Asymptotic lower bounds for quotient projections `π_{Λ₀ / Λ₁}(t Ω)` of any saturated sublattice
   `Λ₁ ≤ Λ₀` (`quotient_sumset_ncard_ge`).
-/

public section

open BigOperators MeasureTheory Metric Module Set Submodule
open scoped InnerProductSpace Pointwise

namespace NumberField.YuPadic

section MinkowskiCovering

/-- Unit closed ball in `EuclideanSpace ℝ (Fin r)` packaged as a `ConvexBody`. -/
private noncomputable def unitBallBody (r : ℕ) : ConvexBody (EuclideanSpace ℝ (Fin r)) where
  carrier := closedBall 0 1
  convex' := convex_closedBall 0 1
  isCompact' := isCompact_closedBall 0 1
  nonempty' := ⟨0, mem_closedBall_self zero_le_one⟩

private theorem coe_unitBallBody (r : ℕ) :
    (unitBallBody r : Set (EuclideanSpace ℝ (Fin r))) = closedBall 0 1 := rfl

/-- Existence of a `ℤ`-basis `e` of a full lattice `L ⊆ ℝ^r` whose norm sum is bounded via
Minkowski's second theorem. -/
theorem exists_short_basis_sum_norm_le {r : ℕ} (hr : 0 < r)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin r))) [DiscreteTopology L] [IsZLattice ℝ L]
    {δ : ℝ} (hδ : 0 < δ) (hmin : ∀ x ∈ L, x ≠ 0 → δ ≤ ‖x‖) :
    ∃ e : Basis (Fin r) ℤ L,
      ∑ i, ‖(e i : EuclideanSpace ℝ (Fin r))‖ ≤
        (r : ℝ) ^ 2 * ((2 : ℝ) ^ r / unitBallVol r) * ZLattice.covolume L / δ ^ (r - 1) := by
  let K : ConvexBody (EuclideanSpace ℝ (Fin r)) := unitBallBody r
  have hKcoe : (K : Set (EuclideanSpace ℝ (Fin r))) = closedBall 0 1 := coe_unitBallBody r
  have hK0 : (0 : EuclideanSpace ℝ (Fin r)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin r))) := by
    rw [hKcoe]
    exact interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self one_pos)
  have hsymm : ∀ x ∈ K, -x ∈ K := fun x hx ↦ by
    change x ∈ (K : Set _) at hx
    change -x ∈ (K : Set _)
    rw [hKcoe, mem_closedBall_zero_iff] at hx ⊢
    rwa [norm_neg]
  obtain ⟨b, hb⟩ := ZLattice.exists_basis_mem_smul_successiveMin L hK0 hsymm
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = r := finrank_euclideanSpace_fin
  have hfin_pos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) := by rw [hfin]; exact hr
  let e : Basis (Fin r) ℤ L := b.reindex (finCongr hfin)
  refine ⟨e, ?_⟩
  -- Every successive minimum satisfies `δ ≤ λ_i`.
  have hlam_ge : ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin r))),
      δ ≤ ZLattice.successiveMin L K i := by
    intro i
    have h0 : δ ≤ ZLattice.successiveMin L K ⟨0, hfin_pos⟩ := by
      have hpos := ZLattice.successiveMin_pos L hK0 ⟨0, hfin_pos⟩
      obtain ⟨x, hxL, hx0, hxK⟩ :=
        (ZLattice.successiveMin_zero_le_iff L hK0 hfin_pos hpos.le).mp le_rfl
      rcases hxK with ⟨u, hu, rfl⟩
      have hu1 : ‖u‖ ≤ 1 := by
        rw [hKcoe, mem_closedBall_zero_iff] at hu
        exact hu
      have hnorm : ‖ZLattice.successiveMin L K ⟨0, hfin_pos⟩ • u‖ ≤
          ZLattice.successiveMin L K ⟨0, hfin_pos⟩ := by
        rw [norm_smul, Real.norm_of_nonneg hpos.le]
        exact mul_le_of_le_one_right hpos.le hu1
      exact (hmin _ hxL hx0).trans hnorm
    exact h0.trans (ZLattice.monotone_successiveMin L hK0 (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  -- Bound the largest successive minimum `λ_{r-1}` using Minkowski's second theorem.
  let ilast : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin r))) := ⟨r - 1, by omega⟩
  have hmink := ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume L volume hsymm
  have hvolK : volume.real (K : Set (EuclideanSpace ℝ (Fin r))) = unitBallVol r := by
    rw [hKcoe]
    simpa using volume_real_closedBall_eq_unitBallVol hr zero_le_one
  have hmink' : (∏ i, ZLattice.successiveMin L K i) * unitBallVol r ≤
      (2 : ℝ) ^ r * ZLattice.covolume L volume := by
    rw [← hvolK]
    convert hmink using 2
    rw [hfin]
  have hprod_ge : δ ^ (r - 1) * ZLattice.successiveMin L K ilast ≤
      ∏ i, ZLattice.successiveMin L K i := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ilast),
      mul_comm (ZLattice.successiveMin L K ilast)]
    refine mul_le_mul_of_nonneg_right ?_ (ZLattice.successiveMin_nonneg L K ilast)
    have hcard : (Finset.univ.erase ilast).card = r - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, hfin]
    calc δ ^ (r - 1) = ∏ _i ∈ Finset.univ.erase ilast, δ := by
          rw [Finset.prod_const, hcard]
      _ ≤ ∏ i ∈ Finset.univ.erase ilast, ZLattice.successiveMin L K i := by
          gcongr; exact hlam_ge _
  have hlam_last : ZLattice.successiveMin L K ilast ≤
      ((2 : ℝ) ^ r / unitBallVol r) * ZLattice.covolume L / δ ^ (r - 1) := by
    have hpos_d : 0 < δ ^ (r - 1) := pow_pos hδ _
    have hpos_w : 0 < unitBallVol r := unitBallVol_pos r
    rw [le_div_iff₀ hpos_d, div_mul_eq_mul_div, le_div_iff₀ hpos_w]
    have h1 : ZLattice.successiveMin L K ilast * δ ^ (r - 1) * unitBallVol r ≤
        (∏ i, ZLattice.successiveMin L K i) * unitBallVol r := by
      gcongr; linarith
    linarith
  -- Bound each `‖e i‖ ≤ r * λ_{r-1}` and sum over `i : Fin r`.
  have hterm : ∀ i : Fin r, ‖(e i : EuclideanSpace ℝ (Fin r))‖ ≤
      (r : ℝ) * ZLattice.successiveMin L K ilast := by
    intro i
    let j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin r))) := (finCongr hfin).symm i
    have hj : (j : ℕ) = (i : ℕ) := rfl
    have hmem := hb j
    rcases hmem with ⟨u, hu, heq⟩
    have hu1 : ‖u‖ ≤ 1 := by
      rw [hKcoe, mem_closedBall_zero_iff] at hu
      exact hu
    have hcoeff_pos : 0 ≤ max (1 : ℝ) ((((j : ℕ) : ℝ) + 1) / 2) *
        ZLattice.successiveMin L K j :=
      mul_nonneg (le_max_of_le_left zero_le_one) (ZLattice.successiveMin_nonneg L K j)
    have hej : (e i : EuclideanSpace ℝ (Fin r)) = (b j : EuclideanSpace ℝ (Fin r)) := by
      simp [e, j]
    rw [hej, ← heq, norm_smul, Real.norm_of_nonneg hcoeff_pos]
    have hmax : max (1 : ℝ) ((((j : ℕ) : ℝ) + 1) / 2) ≤ (r : ℝ) := by
      refine max_le (by exact_mod_cast hr) ?_
      have hjr : (j : ℕ) + 1 ≤ r := by omega
      have hjrR : ((j : ℕ) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hjr
      linarith
    have hmono : ZLattice.successiveMin L K j ≤ ZLattice.successiveMin L K ilast :=
      ZLattice.monotone_successiveMin L hK0 (Fin.mk_le_mk.mpr (by omega))
    calc max (1 : ℝ) ((((j : ℕ) : ℝ) + 1) / 2) * ZLattice.successiveMin L K j * ‖u‖
        ≤ max (1 : ℝ) ((((j : ℕ) : ℝ) + 1) / 2) * ZLattice.successiveMin L K j * 1 :=
          mul_le_mul_of_nonneg_left hu1 hcoeff_pos
      _ = max (1 : ℝ) ((((j : ℕ) : ℝ) + 1) / 2) * ZLattice.successiveMin L K j := mul_one _
      _ ≤ (r : ℝ) * ZLattice.successiveMin L K ilast :=
          mul_le_mul hmax hmono (ZLattice.successiveMin_nonneg L K j) (Nat.cast_nonneg r)
  have hsum_le : ∑ i : Fin r, ‖(e i : EuclideanSpace ℝ (Fin r))‖ ≤
      (r : ℝ) ^ 2 * ZLattice.successiveMin L K ilast := by
    calc ∑ i : Fin r, ‖(e i : EuclideanSpace ℝ (Fin r))‖
        ≤ ∑ _i : Fin r, (r : ℝ) * ZLattice.successiveMin L K ilast :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (r : ℝ) ^ 2 * ZLattice.successiveMin L K ilast := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hbound : (r : ℝ) ^ 2 * ZLattice.successiveMin L K ilast ≤
      (r : ℝ) ^ 2 * ((2 : ℝ) ^ r / unitBallVol r) * ZLattice.covolume L / δ ^ (r - 1) := by
    have h := mul_le_mul_of_nonneg_left hlam_last (sq_nonneg (r : ℝ))
    have heq : (r : ℝ) ^ 2 * (((2 : ℝ) ^ r / unitBallVol r) * ZLattice.covolume L / δ ^ (r - 1)) =
        (r : ℝ) ^ 2 * ((2 : ℝ) ^ r / unitBallVol r) * ZLattice.covolume L / δ ^ (r - 1) := by ring
    exact h.trans_eq heq
  exact hsum_le.trans hbound

/-- Nearest lattice point within half the sum of basis norms. -/
theorem exists_lattice_point_near {r : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin r)))
    [DiscreteTopology L] [IsZLattice ℝ L] (e : Basis (Fin r) ℤ L)
    (x : EuclideanSpace ℝ (Fin r)) :
    ∃ y ∈ L, ‖x - y‖ ≤ (∑ i, ‖(e i : EuclideanSpace ℝ (Fin r))‖) / 2 := by
  let B := e.ofZLatticeBasis ℝ L
  let m : Fin r → ℤ := fun i ↦ round (B.repr x i)
  let y : EuclideanSpace ℝ (Fin r) := ∑ i, m i • (e i : EuclideanSpace ℝ (Fin r))
  refine ⟨y, Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (e i).property, ?_⟩
  have hx : x = ∑ i, B.repr x i • (e i : EuclideanSpace ℝ (Fin r)) := by
    conv_lhs => rw [← B.sum_repr x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [B, Basis.ofZLatticeBasis_apply]
  have hdiff : x - y = ∑ i, (B.repr x i - (m i : ℝ)) • (e i : EuclideanSpace ℝ (Fin r)) := by
    conv_lhs => rw [hx]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, sub_smul]
  rw [hdiff]
  calc ‖∑ i, (B.repr x i - (m i : ℝ)) • (e i : EuclideanSpace ℝ (Fin r))‖
      ≤ ∑ i, ‖(B.repr x i - (m i : ℝ)) • (e i : EuclideanSpace ℝ (Fin r))‖ := norm_sum_le _ _
    _ = ∑ i, |B.repr x i - (m i : ℝ)| * ‖(e i : EuclideanSpace ℝ (Fin r))‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i, (1 / 2 : ℝ) * ‖(e i : EuclideanSpace ℝ (Fin r))‖ :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (abs_sub_round (B.repr x i)) (norm_nonneg _)
    _ = (∑ i, ‖(e i : EuclideanSpace ℝ (Fin r))‖) / 2 := by
        rw [← Finset.mul_sum]; ring

/-- Centered fundamental parallelepiped of a lattice basis `e`. -/
private noncomputable def centeredDomain {r : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin r))}
    [DiscreteTopology L] [IsZLattice ℝ L] (e : Basis (Fin r) ℤ L) :
    Set (EuclideanSpace ℝ (Fin r)) :=
  (-(1 / 2 : ℝ) • ∑ i, (e i : EuclideanSpace ℝ (Fin r))) +ᵥ
    ZSpan.fundamentalDomain (e.ofZLatticeBasis ℝ L)

private theorem isAddFundamentalDomain_centeredDomain {r : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin r))) [DiscreteTopology L] [IsZLattice ℝ L]
    (e : Basis (Fin r) ℤ L) :
    IsAddFundamentalDomain L (centeredDomain e) volume :=
  (ZLattice.isAddFundamentalDomain e volume).vadd_of_comm
    (-(1 / 2 : ℝ) • ∑ i, (e i : EuclideanSpace ℝ (Fin r)))

private theorem norm_le_of_mem_centeredDomain {r : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin r))} [DiscreteTopology L] [IsZLattice ℝ L]
    (e : Basis (Fin r) ℤ L) {u : EuclideanSpace ℝ (Fin r)} (hu : u ∈ centeredDomain e) :
    ‖u‖ ≤ (∑ i, ‖(e i : EuclideanSpace ℝ (Fin r))‖) / 2 := by
  rcases hu with ⟨w, hw, rfl⟩
  let B := e.ofZLatticeBasis ℝ L
  rw [ZSpan.mem_fundamentalDomain] at hw
  have hsum : (-(1 / 2 : ℝ) • ∑ i, (e i : EuclideanSpace ℝ (Fin r))) +ᵥ w =
      ∑ i, (B.repr w i - 1 / 2) • (e i : EuclideanSpace ℝ (Fin r)) := by
    rw [vadd_eq_add]
    conv_lhs => rw [← B.sum_repr w]
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [B, Basis.ofZLatticeBasis_apply]
    rw [← add_smul]
    congr 1; ring
  dsimp only
  rw [hsum]
  calc ‖∑ i, (B.repr w i - 1 / 2) • (e i : EuclideanSpace ℝ (Fin r))‖
      ≤ ∑ i, ‖(B.repr w i - 1 / 2) • (e i : EuclideanSpace ℝ (Fin r))‖ := norm_sum_le _ _
    _ = ∑ i, |B.repr w i - 1 / 2| * ‖(e i : EuclideanSpace ℝ (Fin r))‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i, (1 / 2 : ℝ) * ‖(e i : EuclideanSpace ℝ (Fin r))‖ := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hi := hw i
        rw [abs_le]
        exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    _ = (∑ i, ‖(e i : EuclideanSpace ℝ (Fin r))‖) / 2 := by
        rw [← Finset.mul_sum]; ring

/-- Finiteness of a discrete lattice intersected with a closed ball. -/
theorem finite_closedBall_inter_lattice {r : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin r))) [DiscreteTopology L] (U : ℝ) :
    (closedBall (0 : EuclideanSpace ℝ (Fin r)) U ∩ (L : Set _)).Finite := by
  have hclosed : IsClosed (L : Set (EuclideanSpace ℝ (Fin r))) :=
    L.toAddSubgroup.isClosed_of_discreteTopology
  have hcomp : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin r)) U ∩ (L : Set _)) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin r)) U).inter_right hclosed
  have hdisc : IsDiscrete (closedBall (0 : EuclideanSpace ℝ (Fin r)) U ∩ (L : Set _)) := by
    have hLdisc : IsDiscrete (L : Set (EuclideanSpace ℝ (Fin r))) :=
      isDiscrete_iff_discreteTopology.mpr inferInstance
    exact hLdisc.mono Set.inter_subset_right
  exact hcomp.finite hdisc

/-- Lower bound on the number of lattice points in a closed ball of radius `U`. -/
theorem lattice_ball_ncard_ge {r : ℕ} (hr : 0 < r)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin r))) [DiscreteTopology L] [IsZLattice ℝ L]
    (e : Basis (Fin r) ℤ L) {U : ℝ}
    (hU : (∑ i, ‖(e i : EuclideanSpace ℝ (Fin r))‖) / 2 ≤ U) :
    unitBallVol r * (U - (∑ i, ‖(e i : EuclideanSpace ℝ (Fin r))‖) / 2) ^ r /
        ZLattice.covolume L ≤
      ((closedBall (0 : EuclideanSpace ℝ (Fin r)) U ∩ (L : Set _)).ncard : ℝ) := by
  set D2 := (∑ i, ‖(e i : EuclideanSpace ℝ (Fin r))‖) / 2
  set P := centeredDomain e
  have hfd := isAddFundamentalDomain_centeredDomain L e
  set S : Set (EuclideanSpace ℝ (Fin r)) := closedBall 0 U ∩ (L : Set _)
  have hSfin : S.Finite := finite_closedBall_inter_lattice L U
  let s := hSfin.toFinset
  set c : EuclideanSpace ℝ (Fin r) := (1 / 2 : ℝ) • ∑ i, (e i : EuclideanSpace ℝ (Fin r))
  have hcov : closedBall (0 : EuclideanSpace ℝ (Fin r)) (U - D2) ⊆
      ⋃ y ∈ s, (y +ᵥ P) := by
    intro x hx
    obtain ⟨g, hg, _⟩ :=
      ZSpan.exist_unique_vadd_mem_fundamentalDomain (e.ofZLatticeBasis ℝ L) (x + c)
    have hgL : (g : EuclideanSpace ℝ (Fin r)) ∈ L :=
      (le_iff_mem_imp_mem.mp (Basis.ofZLatticeBasis_span ℝ L e).le) g.property
    let y : EuclideanSpace ℝ (Fin r) := -(g : EuclideanSpace ℝ (Fin r))
    have hyL : y ∈ L := L.neg_mem hgL
    have huP : (x - y) ∈ P := by
      refine ⟨(g : EuclideanSpace ℝ (Fin r)) +ᵥ (x + c), hg, ?_⟩
      simp only [vadd_eq_add, y, c, neg_smul]
      abel
    have hnorm_diff : ‖x - y‖ ≤ D2 := norm_le_of_mem_centeredDomain e huP
    have hxU : ‖x‖ ≤ U - D2 := mem_closedBall_zero_iff.mp hx
    have hyU : ‖y‖ ≤ U := by
      calc ‖y‖ = ‖x - (x - y)‖ := by congr 1; abel
        _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le x (x - y)
        _ ≤ (U - D2) + D2 := add_le_add hxU hnorm_diff
        _ = U := sub_add_cancel U D2
    have hyS : y ∈ s := hSfin.mem_toFinset.mpr ⟨mem_closedBall_zero_iff.mpr hyU, hyL⟩
    refine Set.mem_iUnion₂.mpr ⟨y, hyS, x - y, huP, ?_⟩
    simp [vadd_eq_add]
  have hvolP : volume P = ENNReal.ofReal (ZLattice.covolume L) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hfd, measureReal_def,
      ENNReal.ofReal_toReal]
    have hbd : Bornology.IsBounded P :=
      (ZSpan.fundamentalDomain_isBounded (e.ofZLatticeBasis ℝ L)).vadd _
    exact hbd.measure_lt_top.ne
  have hvadd : ∀ y : EuclideanSpace ℝ (Fin r), volume (y +ᵥ P) = volume P := fun y ↦ by
    have heq : y +ᵥ P = (fun z ↦ -y + z) ⁻¹' P := by
      ext z
      simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_preimage]
      exact ⟨fun ⟨u, hu, h⟩ ↦ by rwa [← h, neg_add_cancel_left],
        fun h ↦ ⟨-y + z, h, add_neg_cancel_left y z⟩⟩
    rw [heq]
    exact measure_preimage_add volume (-y) P
  have hvol_le : volume (closedBall (0 : EuclideanSpace ℝ (Fin r)) (U - D2)) ≤
      (s.card : ENNReal) * ENNReal.ofReal (ZLattice.covolume L) := by
    have hsum_eq : ∑ y ∈ s, volume (y +ᵥ P) =
        (s.card : ENNReal) * ENNReal.ofReal (ZLattice.covolume L) := by
      rw [Finset.sum_congr rfl fun y _ ↦ hvadd y, Finset.sum_const, nsmul_eq_mul, hvolP]
    rw [← hsum_eq]
    exact (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
  have hreal := ENNReal.toReal_mono (by finiteness) hvol_le
  dsimp only [s] at hreal
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (ZLattice.covolume_pos L volume).le, ← measureReal_def,
    volume_real_closedBall_eq_unitBallVol hr (sub_nonneg.mpr hU),
    ← Set.ncard_eq_toFinset_card S hSfin] at hreal
  exact (div_le_iff₀ (ZLattice.covolume_pos L volume)).mpr hreal

/-- Upper bound on the number of lattice points in a closed ball of radius `U`. -/
theorem lattice_ball_ncard_le {r : ℕ} (hr : 0 < r)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin r))) [DiscreteTopology L] [IsZLattice ℝ L]
    (e : Basis (Fin r) ℤ L) {U : ℝ} (hU : 0 ≤ U) :
    ((closedBall (0 : EuclideanSpace ℝ (Fin r)) U ∩ (L : Set _)).ncard : ℝ) ≤
      unitBallVol r * (U + (∑ i, ‖(e i : EuclideanSpace ℝ (Fin r))‖) / 2) ^ r /
        ZLattice.covolume L := by
  set D2 := (∑ i, ‖(e i : EuclideanSpace ℝ (Fin r))‖) / 2
  set P := centeredDomain e
  have hfd := isAddFundamentalDomain_centeredDomain L e
  set S : Set (EuclideanSpace ℝ (Fin r)) := closedBall 0 U ∩ (L : Set _)
  have hSfin : S.Finite := finite_closedBall_inter_lattice L U
  let s := hSfin.toFinset
  have hsub : (⋃ y ∈ s, (y +ᵥ P)) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin r)) (U + D2) := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨y, hy, u, hu, rfl⟩
    have hyU : ‖y‖ ≤ U := mem_closedBall_zero_iff.mp (hSfin.mem_toFinset.mp hy).1
    have huD : ‖u‖ ≤ D2 := norm_le_of_mem_centeredDomain e hu
    dsimp only
    rw [mem_closedBall_zero_iff, vadd_eq_add]
    exact (norm_add_le y u).trans (add_le_add hyU huD)
  have hdisj : Set.PairwiseDisjoint (s : Set (EuclideanSpace ℝ (Fin r)))
      (fun y ↦ y +ᵥ P) := by
    intro y₁ hy₁ y₂ hy₂ hne
    have hy₁L : y₁ ∈ L := (hSfin.mem_toFinset.mp hy₁).2
    have hy₂L : y₂ ∈ L := (hSfin.mem_toFinset.mp hy₂).2
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, h2⟩
    have hu0 : (y₂ - y₁) + u₂ = u₁ := by
      have h2' : y₂ + u₂ = y₁ + u₁ := by simpa [vadd_eq_add] using h2
      calc (y₂ - y₁) + u₂ = (y₂ + u₂) - y₁ := by abel
        _ = (y₁ + u₁) - y₁ := by rw [h2']
        _ = u₁ := by abel
    have huniq := ZSpan.exist_unique_vadd_mem_fundamentalDomain (e.ofZLatticeBasis ℝ L)
      (u₂ + (1 / 2 : ℝ) • ∑ i, (e i : EuclideanSpace ℝ (Fin r)))
    rcases hu₁ with ⟨w₁, hw₁, hw₁_eq⟩
    rcases hu₂ with ⟨w₂, hw₂, hw₂_eq⟩
    have hw2_eq : u₂ + (1 / 2 : ℝ) • ∑ i, (e i : EuclideanSpace ℝ (Fin r)) = w₂ := by
      have h' : (-(1 / 2 : ℝ) • ∑ i, (e i : EuclideanSpace ℝ (Fin r))) + w₂ = u₂ := by
        simpa [vadd_eq_add] using hw₂_eq
      rw [← h', neg_smul, neg_add_eq_sub, sub_add_cancel]
    have hdiff_mem : y₂ - y₁ ∈ Submodule.span ℤ (Set.range (e.ofZLatticeBasis ℝ L)) := by
      rw [Basis.ofZLatticeBasis_span]
      exact L.sub_mem hy₂L hy₁L
    have h1 : (⟨y₂ - y₁, hdiff_mem⟩ : Submodule.span ℤ (Set.range (e.ofZLatticeBasis ℝ L))) +ᵥ
        (u₂ + (1 / 2 : ℝ) • ∑ i, (e i : EuclideanSpace ℝ (Fin r))) ∈
        ZSpan.fundamentalDomain (e.ofZLatticeBasis ℝ L) := by
      have heq : (⟨y₂ - y₁, hdiff_mem⟩ : Submodule.span ℤ (Set.range (e.ofZLatticeBasis ℝ L))) +ᵥ
          (u₂ + (1 / 2 : ℝ) • ∑ i, (e i : EuclideanSpace ℝ (Fin r))) = w₁ := by
        have h' : (-(1 / 2 : ℝ) • ∑ i, (e i : EuclideanSpace ℝ (Fin r))) + w₁ = u₁ := by
          simpa [vadd_eq_add] using hw₁_eq
        change (y₂ - y₁) + (u₂ + (1 / 2 : ℝ) • ∑ i, (e i : EuclideanSpace ℝ (Fin r))) = w₁
        calc (y₂ - y₁) + (u₂ + (1 / 2 : ℝ) • ∑ i, (e i : EuclideanSpace ℝ (Fin r)))
            = ((y₂ - y₁) + u₂) + (1 / 2 : ℝ) • ∑ i, (e i : EuclideanSpace ℝ (Fin r)) := by abel
          _ = u₁ + (1 / 2 : ℝ) • ∑ i, (e i : EuclideanSpace ℝ (Fin r)) := by rw [hu0]
          _ = w₁ := by rw [← h', neg_smul, neg_add_eq_sub, sub_add_cancel]
      rw [heq]
      exact hw₁
    have h0' : (0 : Submodule.span ℤ (Set.range (e.ofZLatticeBasis ℝ L))) +ᵥ
        (u₂ + (1 / 2 : ℝ) • ∑ i, (e i : EuclideanSpace ℝ (Fin r))) ∈
        ZSpan.fundamentalDomain (e.ofZLatticeBasis ℝ L) := by
      rw [zero_vadd, hw2_eq]
      exact hw₂
    have hzero := huniq.unique h1 h0'
    exact hne (sub_eq_zero.mp (congrArg Subtype.val hzero)).symm
  have hPmeas : MeasurableSet P :=
    (ZSpan.fundamentalDomain_measurableSet (e.ofZLatticeBasis ℝ L)).const_vadd _
  have hvolP : volume P = ENNReal.ofReal (ZLattice.covolume L) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hfd, measureReal_def,
      ENNReal.ofReal_toReal]
    have hbd : Bornology.IsBounded P :=
      (ZSpan.fundamentalDomain_isBounded (e.ofZLatticeBasis ℝ L)).vadd _
    exact hbd.measure_lt_top.ne
  have hvadd : ∀ y : EuclideanSpace ℝ (Fin r), volume (y +ᵥ P) = volume P := fun y ↦ by
    have heq : y +ᵥ P = (fun z ↦ -y + z) ⁻¹' P := by
      ext z
      simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_preimage]
      exact ⟨fun ⟨u, hu, h⟩ ↦ by rwa [← h, neg_add_cancel_left],
        fun h ↦ ⟨-y + z, h, add_neg_cancel_left y z⟩⟩
    rw [heq]
    exact measure_preimage_add volume (-y) P
  have hvol_le : (s.card : ENNReal) * ENNReal.ofReal (ZLattice.covolume L) ≤
      volume (closedBall (0 : EuclideanSpace ℝ (Fin r)) (U + D2)) := by
    have hsum_eq : (s.card : ENNReal) * ENNReal.ofReal (ZLattice.covolume L) =
        ∑ y ∈ s, volume (y +ᵥ P) := by
      calc (s.card : ENNReal) * ENNReal.ofReal (ZLattice.covolume L)
          = ∑ _y ∈ s, volume P := by rw [Finset.sum_const, nsmul_eq_mul, hvolP]
        _ = ∑ y ∈ s, volume (y +ᵥ P) := Finset.sum_congr rfl fun y _ ↦ (hvadd y).symm
    rw [hsum_eq, ← measure_biUnion_finset hdisj fun y _ ↦ hPmeas.const_vadd y]
    exact measure_mono hsub
  have hUD2 : 0 ≤ U + D2 := add_nonneg hU (div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    zero_le_two)
  have hreal := ENNReal.toReal_mono (isBounded_closedBall.measure_lt_top.ne) hvol_le
  dsimp only [s] at hreal
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (ZLattice.covolume_pos L volume).le, ← measureReal_def,
    volume_real_closedBall_eq_unitBallVol hr hUD2,
    ← Set.ncard_eq_toFinset_card S hSfin] at hreal
  exact (le_div_iff₀ (ZLattice.covolume_pos L volume)).mpr hreal

/-- Exact `t`-fold sumset decomposition by Euclidean division of basis coordinates. -/
theorem lattice_sumset_mem {r : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin r)))
    (e : Basis (Fin r) ℤ L) {U : ℝ} {t : ℕ} (ht : 1 ≤ t)
    {x : EuclideanSpace ℝ (Fin r)} (hxL : x ∈ L)
    (hxnorm : ‖x‖ ≤ (t : ℝ) * (U - ∑ i, ‖(e i : EuclideanSpace ℝ (Fin r))‖)) :
    ∃ f : Fin t → EuclideanSpace ℝ (Fin r),
      (∀ s, f s ∈ L ∧ ‖f s‖ ≤ U) ∧ ∑ s, f s = x := by
  let n : Fin r → ℤ := fun i ↦ e.repr ⟨x, hxL⟩ i
  have htZ : (0 : ℤ) < (t : ℤ) := by exact_mod_cast ht
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  let m : Fin t → Fin r → ℤ := fun s i ↦
    n i / (t : ℤ) + if (s : ℤ) < n i % (t : ℤ) then 1 else 0
  let f : Fin t → EuclideanSpace ℝ (Fin r) := fun s ↦
    ∑ i, m s i • (e i : EuclideanSpace ℝ (Fin r))
  have hx_eq : x = ∑ i, n i • (e i : EuclideanSpace ℝ (Fin r)) := by
    have h := congrArg Subtype.val (e.sum_repr ⟨x, hxL⟩).symm
    simpa only [Submodule.coe_sum, SetLike.val_smul, n] using h
  refine ⟨f, fun s ↦ ⟨Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (e i).property, ?_⟩, ?_⟩
  · have hdiff : f s - ((t : ℝ)⁻¹ • x) =
        ∑ i, ((m s i : ℝ) - (n i : ℝ) / (t : ℝ)) • (e i : EuclideanSpace ℝ (Fin r)) := by
      conv_lhs => rw [hx_eq]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, ← sub_smul]
      congr 1; ring
    have hbound : ∀ i, |(m s i : ℝ) - (n i : ℝ) / (t : ℝ)| ≤ 1 := by
      intro i
      have hdiv := Int.mul_ediv_add_emod (n i) (t : ℤ)
      have hrem_nonneg : 0 ≤ n i % (t : ℤ) := Int.emod_nonneg _ htZ.ne'
      have hrem_lt : n i % (t : ℤ) < (t : ℤ) := Int.emod_lt_of_pos _ htZ
      have hdivR : (n i : ℝ) / (t : ℝ) =
          ((n i / (t : ℤ) : ℤ) : ℝ) + ((n i % (t : ℤ) : ℤ) : ℝ) / (t : ℝ) := by
        have hcast : (n i : ℝ) = (t : ℝ) * ((n i / (t : ℤ) : ℤ) : ℝ) +
            ((n i % (t : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast hdiv.symm
        rw [hcast]; field_simp [htR.ne']
      have hrem0 : (0 : ℝ) ≤ ((n i % (t : ℤ) : ℤ) : ℝ) / (t : ℝ) :=
        div_nonneg (by exact_mod_cast hrem_nonneg) htR.le
      have hrem1 : ((n i % (t : ℤ) : ℤ) : ℝ) / (t : ℝ) ≤ 1 := by
        rw [div_le_one htR]
        exact_mod_cast hrem_lt.le
      by_cases hlt : (s : ℤ) < n i % (t : ℤ)
      · have hm : (m s i : ℝ) = ((n i / (t : ℤ) : ℤ) : ℝ) + 1 := by simp [m, hlt]
        rw [hm, hdivR, abs_le]
        exact ⟨by linarith, by linarith⟩
      · have hm : (m s i : ℝ) = ((n i / (t : ℤ) : ℤ) : ℝ) := by simp [m, hlt]
        rw [hm, hdivR, abs_le]
        exact ⟨by linarith, by linarith⟩
    have hnorm_diff : ‖f s - (t : ℝ)⁻¹ • x‖ ≤ ∑ i, ‖(e i : EuclideanSpace ℝ (Fin r))‖ := by
      rw [hdiff]
      calc ‖∑ i, ((m s i : ℝ) - (n i : ℝ) / (t : ℝ)) • (e i : EuclideanSpace ℝ (Fin r))‖
          ≤ ∑ i, ‖((m s i : ℝ) - (n i : ℝ) / (t : ℝ)) • (e i : EuclideanSpace ℝ (Fin r))‖ :=
            norm_sum_le _ _
        _ = ∑ i, |(m s i : ℝ) - (n i : ℝ) / (t : ℝ)| * ‖(e i : EuclideanSpace ℝ (Fin r))‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ i, 1 * ‖(e i : EuclideanSpace ℝ (Fin r))‖ :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hbound i) (norm_nonneg _)
        _ = ∑ i, ‖(e i : EuclideanSpace ℝ (Fin r))‖ := by simp
    have hscaled : ‖(t : ℝ)⁻¹ • x‖ ≤ U - ∑ i, ‖(e i : EuclideanSpace ℝ (Fin r))‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htR.le), inv_mul_le_iff₀ htR]
      exact hxnorm
    calc ‖f s‖ = ‖(t : ℝ)⁻¹ • x + (f s - (t : ℝ)⁻¹ • x)‖ := by abel_nf
      _ ≤ ‖(t : ℝ)⁻¹ • x‖ + ‖f s - (t : ℝ)⁻¹ • x‖ := norm_add_le _ _
      _ ≤ (U - ∑ i, ‖(e i : EuclideanSpace ℝ (Fin r))‖) +
            ∑ i, ‖(e i : EuclideanSpace ℝ (Fin r))‖ := add_le_add hscaled hnorm_diff
      _ = U := sub_add_cancel _ _
  · rw [hx_eq]
    calc ∑ s : Fin t, f s
        = ∑ i : Fin r, (∑ s : Fin t, m s i) • (e i : EuclideanSpace ℝ (Fin r)) := by
          simp only [f]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_smul]
      _ = ∑ i : Fin r, n i • (e i : EuclideanSpace ℝ (Fin r)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          have hrem_nonneg : 0 ≤ n i % (t : ℤ) := Int.emod_nonneg _ htZ.ne'
          have hrem_lt : n i % (t : ℤ) < (t : ℤ) := Int.emod_lt_of_pos _ htZ
          set remN : ℕ := (n i % (t : ℤ)).toNat
          have hremN_eq : (remN : ℤ) = n i % (t : ℤ) := Int.toNat_of_nonneg hrem_nonneg
          have hremN_le : remN ≤ t := by omega
          have hcount : (∑ s : Fin t, if (s : ℤ) < n i % (t : ℤ) then (1 : ℤ) else 0) =
              n i % (t : ℤ) := by
            rw [← hremN_eq, Finset.sum_boole]
            have hcard : (Finset.univ.filter (fun s : Fin t ↦ (s : ℤ) < (remN : ℤ))).card =
                remN := by
              have hfilt : Finset.univ.filter (fun s : Fin t ↦ (s : ℤ) < (remN : ℤ)) =
                  Finset.univ.filter (fun s : Fin t ↦ (s : ℕ) < remN) := by
                ext s; simp
              rw [hfilt]
              have hbij : Finset.card (Finset.univ.filter (fun s : Fin t ↦ (s : ℕ) < remN)) =
                  Finset.card (Finset.range remN) := by
                refine Finset.card_bij (fun s _ ↦ (s : ℕ)) ?_ ?_ ?_
                · intro s hs; exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
                · intro s₁ _ s₂ _ h; exact Fin.ext h
                · intro k hk
                  have hkt : k < t := lt_of_lt_of_le (Finset.mem_range.mp hk) hremN_le
                  exact ⟨⟨k, hkt⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
              rw [hbij, Finset.card_range]
            rw [hcard]
          simp only [m, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, hcount]
          exact Int.mul_ediv_add_emod (n i) (t : ℤ)

/-- Weighted ball `Λ ∩ {‖D x‖ ≤ U}` inside `ℤ^n`. -/
def weightedBall {n : ℕ} (h : Fin n → ℝ) (Λ : Submodule ℤ (Fin n → ℤ)) (U : ℝ) :
    Set (Fin n → ℤ) :=
  {x | x ∈ Λ ∧ ‖weightedEmbed h x‖ ≤ U}

@[simp]
theorem mem_weightedBall {n : ℕ} {h : Fin n → ℝ} {Λ : Submodule ℤ (Fin n → ℤ)} {U : ℝ}
    {x : Fin n → ℤ} :
    x ∈ weightedBall h Λ U ↔ x ∈ Λ ∧ ‖weightedEmbed h x‖ ≤ U := by
  simp [weightedBall]

/-- `t`-fold Minkowski sumset of a subset `S ⊆ ℤ^n`. -/
def sumset {n : ℕ} (t : ℕ) (S : Set (Fin n → ℤ)) : Set (Fin n → ℤ) :=
  {x | ∃ f : Fin t → Fin n → ℤ, (∀ s, f s ∈ S) ∧ ∑ s, f s = x}

@[simp]
theorem mem_sumset {n : ℕ} {t : ℕ} {S : Set (Fin n → ℤ)} {x : Fin n → ℤ} :
    x ∈ sumset t S ↔ ∃ f : Fin t → Fin n → ℤ, (∀ s, f s ∈ S) ∧ ∑ s, f s = x := by
  simp [sumset]

theorem sumset_weightedBall_subset {n : ℕ} (h : Fin n → ℝ) (Λ : Submodule ℤ (Fin n → ℤ))
    (U : ℝ) (t : ℕ) :
    sumset t (weightedBall h Λ U) ⊆ weightedBall h Λ ((t : ℝ) * U) := by
  rintro x ⟨f, hf, rfl⟩
  refine ⟨Submodule.sum_mem _ fun s _ ↦ (hf s).1, ?_⟩
  rw [map_sum]
  calc ‖∑ s : Fin t, weightedEmbed h (f s)‖
      ≤ ∑ s : Fin t, ‖weightedEmbed h (f s)‖ := norm_sum_le _ _
    _ ≤ ∑ _s : Fin t, U := Finset.sum_le_sum fun s _ ↦ (hf s).2
    _ = (t : ℝ) * U := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem finite_weightedBall {n : ℕ} {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) (U : ℝ) :
    (weightedBall h Λ U).Finite := by
  classical
  let _ : DiscreteTopology (latRealize hh Λ) := discreteTopology_latRealize hh Λ
  have hfin := finite_closedBall_inter_lattice (latRealize hh Λ) U
  have hinj : Set.InjOn (fun x : Fin n → ℤ ↦
      if hx : x ∈ Λ then latRealizeMap hh Λ ⟨x, hx⟩ else 0) (weightedBall h Λ U) := by
    intro x hx y hy hxy
    simp only [hx.1, hy.1, ↓reduceDIte] at hxy
    exact congrArg Subtype.val (latRealizeMap_injective hh Λ hxy)
  refine Set.Finite.of_finite_image (f := fun x : Fin n → ℤ ↦
      if hx : x ∈ Λ then latRealizeMap hh Λ ⟨x, hx⟩ else 0) (hfin.subset ?_) hinj
  rintro _ ⟨x, hx, rfl⟩
  simp only [hx.1, ↓reduceDIte]
  refine ⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩
  · rw [norm_latRealizeMap]; exact hx.2
  · rw [← range_latRealizeMap hh Λ]; exact ⟨⟨x, hx.1⟩, rfl⟩

/-- Combined Minkowski counting and sumset inclusion bounds on `weightedBall h Λ U`. -/
theorem weightedBall_minkowski_bounds {n : ℕ} {h : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ j, δ ≤ h j) (Λ : Submodule ℤ (Fin n → ℤ)) (hr : 0 < Module.finrank ℤ Λ)
    {U ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hcov : (Module.finrank ℤ Λ : ℝ) ^ 2 *
        ((2 : ℝ) ^ Module.finrank ℤ Λ / unitBallVol (Module.finrank ℤ Λ)) *
        latCovolume h Λ / δ ^ (Module.finrank ℤ Λ - 1) ≤ ε * U) :
    let r := Module.finrank ℤ Λ
    ((1 - ε) ^ r * unitBallVol r * U ^ r / latCovolume h Λ ≤
        ((weightedBall h Λ U).ncard : ℝ)) ∧
    (((weightedBall h Λ U).ncard : ℝ) ≤
        (1 + ε) ^ r * unitBallVol r * U ^ r / latCovolume h Λ) ∧
    (∀ t : ℕ, 1 ≤ t →
      weightedBall h Λ ((1 - ε) * (t : ℝ) * U) ⊆ sumset t (weightedBall h Λ U)) ∧
    (∀ t : ℕ,
      ((sumset t (weightedBall h Λ U)).ncard : ℝ) ≤
        unitBallVol r * ((t : ℝ) * U + ε * U / 2) ^ r / latCovolume h Λ) := by
  have hhpos : ∀ j, 0 < h j := fun j ↦ lt_of_lt_of_le hδ (hh j)
  set r := Module.finrank ℤ Λ
  let _ : DiscreteTopology (latRealize hhpos Λ) := discreteTopology_latRealize hhpos Λ
  let _ : IsZLattice ℝ (latRealize hhpos Λ) := isZLattice_latRealize hhpos Λ
  have hmin : ∀ y ∈ latRealize hhpos Λ, y ≠ 0 → δ ≤ ‖y‖ := by
    intro y hy hy0
    rw [← range_latRealizeMap hhpos Λ] at hy
    rcases hy with ⟨x, rfl⟩
    rw [norm_latRealizeMap]
    have hx0 : (x : Fin n → ℤ) ≠ 0 := fun h0 ↦ hy0 (by
      have : x = 0 := Subtype.ext h0
      rw [this, map_zero])
    exact norm_weightedEmbed_ge_of_ne_zero hδ.le hh hx0
  obtain ⟨e, he⟩ := exists_short_basis_sum_norm_le hr (latRealize hhpos Λ) hδ hmin
  rw [covolume_latRealize_eq_latCovolume hhpos Λ] at he
  set D := ∑ i, ‖(e i : EuclideanSpace ℝ (Fin r))‖
  have hD_le : D ≤ ε * U := he.trans hcov
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hU_nonneg : 0 ≤ U := by
    by_cases hεpos : ε = 0
    · subst hεpos; rw [zero_mul] at hcov
      have hpos : 0 < (r : ℝ) ^ 2 * ((2 : ℝ) ^ r / unitBallVol r) * latCovolume h Λ /
          δ ^ (r - 1) := by
        have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
        have hwpos : 0 < unitBallVol r := unitBallVol_pos r
        have hVpos : 0 < latCovolume h Λ := latCovolume_pos hhpos Λ
        positivity
      linarith
    · have hεpos' : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hεpos)
      have h1 : 0 ≤ ε * U := hD_nonneg.trans hD_le
      nlinarith
  have hcard_eq : ∀ R : ℝ,
      (weightedBall h Λ R).ncard =
        (closedBall (0 : EuclideanSpace ℝ (Fin r)) R ∩ (latRealize hhpos Λ : Set _)).ncard := by
    intro R
    refine Set.ncard_congr (fun x hx ↦ latRealizeMap hhpos Λ ⟨x, hx.1⟩) ?_ ?_ ?_
    · intro x hx
      refine ⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩
      · rw [norm_latRealizeMap]; exact hx.2
      · rw [← range_latRealizeMap hhpos Λ]; exact ⟨⟨x, hx.1⟩, rfl⟩
    · intro x₁ hx₁ x₂ hx₂ hxy
      exact congrArg Subtype.val (latRealizeMap_injective hhpos Λ hxy)
    · rintro y ⟨hyR, hyL⟩
      rw [← range_latRealizeMap hhpos Λ] at hyL
      rcases hyL with ⟨x, rfl⟩
      refine ⟨x.val, ⟨x.property, ?_⟩, rfl⟩
      rw [← norm_latRealizeMap hhpos Λ x]
      exact mem_closedBall_zero_iff.mp hyR
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hD2_le : D / 2 ≤ U := by nlinarith
    have hge := lattice_ball_ncard_ge hr (latRealize hhpos Λ) e (U := U) hD2_le
    rw [covolume_latRealize_eq_latCovolume hhpos Λ, ← hcard_eq U] at hge
    refine le_trans ?_ hge
    have hVpos : 0 < latCovolume h Λ := latCovolume_pos hhpos Λ
    have hwpos : 0 < unitBallVol r := unitBallVol_pos r
    have hEq : (1 - ε) ^ r * unitBallVol r * U ^ r = unitBallVol r * ((1 - ε) * U) ^ r := by
      rw [mul_pow]; ring
    rw [hEq]
    change unitBallVol r * ((1 - ε) * U) ^ r / latCovolume h Λ ≤
      unitBallVol r * (U - D / 2) ^ r / latCovolume h Λ
    gcongr
    nlinarith
  · have hle := lattice_ball_ncard_le hr (latRealize hhpos Λ) e hU_nonneg
    rw [covolume_latRealize_eq_latCovolume hhpos Λ, ← hcard_eq U] at hle
    refine hle.trans ?_
    have hVpos : 0 < latCovolume h Λ := latCovolume_pos hhpos Λ
    have hwpos : 0 < unitBallVol r := unitBallVol_pos r
    have hEq : (1 + ε) ^ r * unitBallVol r * U ^ r = unitBallVol r * ((1 + ε) * U) ^ r := by
      rw [mul_pow]; ring
    rw [hEq]
    change unitBallVol r * (U + D / 2) ^ r / latCovolume h Λ ≤
      unitBallVol r * ((1 + ε) * U) ^ r / latCovolume h Λ
    gcongr
    nlinarith
  · intro t ht x hx
    have hxnorm : ‖latRealizeMap hhpos Λ ⟨x, hx.1⟩‖ ≤ (t : ℝ) * (U - D) := by
      rw [norm_latRealizeMap]
      calc ‖weightedEmbed h x‖ ≤ (1 - ε) * (t : ℝ) * U := hx.2
        _ = (t : ℝ) * (U - ε * U) := by ring
        _ ≤ (t : ℝ) * (U - D) := by gcongr
    have hyL : latRealizeMap hhpos Λ ⟨x, hx.1⟩ ∈ latRealize hhpos Λ := by
      rw [← range_latRealizeMap hhpos Λ]; exact ⟨⟨x, hx.1⟩, rfl⟩
    obtain ⟨f, hf, hsum⟩ := lattice_sumset_mem (latRealize hhpos Λ) e ht hyL hxnorm
    have hpre : ∀ s, ∃ y : Λ, latRealizeMap hhpos Λ y = f s := fun s ↦ by
      have hm := (hf s).1
      rw [← range_latRealizeMap hhpos Λ] at hm
      exact hm
    choose g hg using hpre
    refine ⟨fun s ↦ (g s : Fin n → ℤ), fun s ↦ ⟨(g s).property, ?_⟩, ?_⟩
    · rw [← norm_latRealizeMap hhpos Λ (g s), hg s]; exact (hf s).2
    · have hsum_sub : ∑ s, g s = ⟨x, hx.1⟩ := by
        apply latRealizeMap_injective hhpos Λ
        rw [map_sum]
        exact (Finset.sum_congr rfl fun s _ ↦ hg s).trans hsum
      simpa only [Submodule.coe_sum] using congrArg Subtype.val hsum_sub
  · intro t
    have hsub : sumset t (weightedBall h Λ U) ⊆ weightedBall h Λ ((t : ℝ) * U) :=
      sumset_weightedBall_subset h Λ U t
    have hmono : ((sumset t (weightedBall h Λ U)).ncard : ℝ) ≤
        ((weightedBall h Λ ((t : ℝ) * U)).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hsub (finite_weightedBall hhpos Λ _)
    have hle := lattice_ball_ncard_le hr (latRealize hhpos Λ) e
      (mul_nonneg (Nat.cast_nonneg t) hU_nonneg)
    rw [covolume_latRealize_eq_latCovolume hhpos Λ, ← hcard_eq ((t : ℝ) * U)] at hle
    refine hmono.trans (hle.trans ?_)
    have hVpos : 0 < latCovolume h Λ := latCovolume_pos hhpos Λ
    have hwpos : 0 < unitBallVol r := unitBallVol_pos r
    gcongr

/-- Combined `ℤ`-basis of `Λ₀` built from a basis `b₁` of `Λ₁ ≤ Λ₀` and lifts `b₂` of a basis `bQ`
of the free quotient `Λ₀ ⧸ Λ₁'`. -/
private noncomputable def splitBasis {n : ℕ} {Λ₀ Λ₁ : Submodule ℤ (Fin n → ℤ)} (hle : Λ₁ ≤ Λ₀)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : Basis ι₁ ℤ Λ₁) (bQ : Basis ι₂ ℤ (Λ₀ ⧸ Λ₁.comap Λ₀.subtype))
    (b₂ : ι₂ → Λ₀) (hb₂ : ∀ j, Submodule.Quotient.mk (p := Λ₁.comap Λ₀.subtype) (b₂ j) = bQ j)
    (hQ_ne : Nonempty ι₂) :
    Basis (ι₁ ⊕ ι₂) ℤ Λ₀ := by
  let Λ₁' : Submodule ℤ Λ₀ := Λ₁.comap Λ₀.subtype
  refine Basis.mk (v := Sum.elim (fun i ↦ ⟨(b₁ i : Fin n → ℤ), hle (b₁ i).property⟩) b₂) ?_ ?_
  · rw [linearIndependent_iff']
    intro s c hc
    have hq : ∑ a ∈ s, c a • Submodule.mkQ Λ₁'
        (Sum.elim (fun i ↦ ⟨(b₁ i : Fin n → ℤ), hle (b₁ i).property⟩) b₂ a) = 0 := by
      have h := congrArg (Submodule.mkQ Λ₁') hc
      simpa only [map_sum, map_zsmul, map_zero] using h
    have hsumQ : ∑ j ∈ s.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective),
        c (Sum.inr j) • bQ j = 0 := by
      rw [← hq]
      symm
      have hdrop : ∑ a ∈ s, c a • Submodule.mkQ Λ₁'
          (Sum.elim (fun i ↦ ⟨(b₁ i : Fin n → ℤ), hle (b₁ i).property⟩) b₂ a) =
          ∑ a ∈ s.filter (fun x ↦ x.isRight), c a • Submodule.mkQ Λ₁'
            (Sum.elim (fun i ↦ ⟨(b₁ i : Fin n → ℤ), hle (b₁ i).property⟩) b₂ a) := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun a ha hnot ↦ ?_).symm
        rcases a with i | j
        · simp only [Sum.elim_inl]
          have h0 : Submodule.mkQ Λ₁' ⟨(b₁ i : Fin n → ℤ), hle (b₁ i).property⟩ = 0 :=
            (Submodule.Quotient.mk_eq_zero Λ₁').mpr (b₁ i).property
          rw [h0, smul_zero]
        · exact (hnot (Finset.mem_filter.mpr ⟨ha, rfl⟩)).elim
      rw [hdrop]
      refine Finset.sum_nbij' (fun a ↦ match a with
          | Sum.inr j => j | Sum.inl _ => Classical.choice hQ_ne)
        Sum.inr ?_ ?_ ?_ ?_ ?_
      · intro a ha
        rcases a with i | j
        · exfalso; exact Bool.false_ne_true (Finset.mem_filter.mp ha).2
        · exact Finset.mem_preimage.mpr (Finset.mem_filter.mp ha).1
      · intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hj, rfl⟩
      · intro a ha
        rcases a with i | j
        · exfalso; exact Bool.false_ne_true (Finset.mem_filter.mp ha).2
        · rfl
      · intro j _; rfl
      · intro a ha
        rcases a with i | j
        · exfalso; exact Bool.false_ne_true (Finset.mem_filter.mp ha).2
        · exact congrArg (c (Sum.inr j) • ·) (hb₂ j)
    have hcR : ∀ j, Sum.inr j ∈ s → c (Sum.inr j) = 0 := fun j hj ↦
      (linearIndependent_iff'.mp bQ.linearIndependent) _ _ hsumQ j (Finset.mem_preimage.mpr hj)
    intro a ha
    rcases a with i | j
    · have hsum1 : ∑ i' ∈ s.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective),
          c (Sum.inl i') • b₁ i' = 0 := by
        apply Subtype.ext
        have hval : (∑ a ∈ s, c a •
            (Sum.elim (fun i ↦ (b₁ i : Fin n → ℤ)) (fun j ↦ (b₂ j : Fin n → ℤ)) a)) = 0 := by
          have h := congrArg Subtype.val hc
          simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] at h
          rw [← h]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rcases a with i' | j' <;> rfl
        have hdrop : ∑ a ∈ s, c a •
            (Sum.elim (fun i ↦ (b₁ i : Fin n → ℤ)) (fun j ↦ (b₂ j : Fin n → ℤ)) a) =
            ∑ a ∈ s.filter (fun x ↦ x.isLeft), c a •
              (Sum.elim (fun i ↦ (b₁ i : Fin n → ℤ)) (fun j ↦ (b₂ j : Fin n → ℤ)) a) := by
          refine (Finset.sum_subset (Finset.filter_subset _ _) fun a ha' hnot ↦ ?_).symm
          rcases a with i' | j'
          · exact (hnot (Finset.mem_filter.mpr ⟨ha', rfl⟩)).elim
          · simp [hcR j' ha']
        rw [hdrop] at hval
        rw [ZeroMemClass.coe_zero, ← hval]
        simp only [Submodule.coe_sum, SetLike.val_smul]
        refine Finset.sum_nbij' Sum.inl
          (fun a ↦ match a with | Sum.inl i' => i' | Sum.inr _ => i) ?_ ?_ ?_ ?_ ?_
        · intro i' hi'
          exact Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hi', rfl⟩
        · intro a ha'
          rcases a with i' | j'
          · exact Finset.mem_preimage.mpr (Finset.mem_filter.mp ha').1
          · exfalso; exact Bool.false_ne_true (Finset.mem_filter.mp ha').2
        · intro i' _; rfl
        · intro a ha'
          rcases a with i' | j'
          · rfl
          · exfalso; exact Bool.false_ne_true (Finset.mem_filter.mp ha').2
        · intro i' _; rfl
      exact (linearIndependent_iff'.mp b₁.linearIndependent) _ _ hsum1 i
        (Finset.mem_preimage.mpr ha)
    · exact hcR j ha
  · intro x _
    set q := Submodule.mkQ Λ₁' x
    set y := ∑ j, bQ.repr q j • b₂ j
    have hdiff : (x - y : Λ₀).val ∈ Λ₁ := by
      change x - y ∈ Λ₁'
      rw [← Submodule.Quotient.mk_eq_zero]
      change Submodule.mkQ Λ₁' (x - y) = 0
      rw [map_sub, map_sum]
      have hyq : ∑ j, Submodule.mkQ Λ₁' (bQ.repr q j • b₂ j) = q := by
        calc ∑ j, Submodule.mkQ Λ₁' (bQ.repr q j • b₂ j)
            = ∑ j, bQ.repr q j • bQ j :=
              Finset.sum_congr rfl fun j _ ↦ by rw [map_zsmul]; exact congrArg _ (hb₂ j)
          _ = q := bQ.sum_repr q
      rw [hyq, sub_self]
    have h1 : (⟨(x - y : Λ₀).val, hdiff⟩ : Λ₁) =
        ∑ i, b₁.repr ⟨(x - y : Λ₀).val, hdiff⟩ i • b₁ i := (b₁.sum_repr _).symm
    have hx_eq : x = (∑ i, b₁.repr ⟨(x - y : Λ₀).val, hdiff⟩ i •
          (⟨(b₁ i : Fin n → ℤ), hle (b₁ i).property⟩ : Λ₀)) + y := by
      apply Subtype.ext
      have h1val := congrArg Subtype.val h1
      simp only [Submodule.coe_sum, SetLike.val_smul] at h1val
      simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul]
      calc (x : Fin n → ℤ) = (x - y : Λ₀).val + (y : Fin n → ℤ) := by
            simp [sub_add_cancel]
        _ = (∑ i, b₁.repr ⟨(x - y : Λ₀).val, hdiff⟩ i • (b₁ i : Fin n → ℤ)) +
              (y : Fin n → ℤ) := congrArg (· + (y : Fin n → ℤ)) h1val
    rw [hx_eq]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
      (Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩))

private theorem splitBasis_inl {n : ℕ} {Λ₀ Λ₁ : Submodule ℤ (Fin n → ℤ)} (hle : Λ₁ ≤ Λ₀)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : Basis ι₁ ℤ Λ₁) (bQ : Basis ι₂ ℤ (Λ₀ ⧸ Λ₁.comap Λ₀.subtype))
    (b₂ : ι₂ → Λ₀) (hb₂ : ∀ j, Submodule.Quotient.mk (p := Λ₁.comap Λ₀.subtype) (b₂ j) = bQ j)
    (hQ_ne : Nonempty ι₂) (i : ι₁) :
    splitBasis hle b₁ bQ b₂ hb₂ hQ_ne (Sum.inl i) = ⟨(b₁ i : Fin n → ℤ), hle (b₁ i).property⟩ := by
  simp [splitBasis]

private theorem splitBasis_inr {n : ℕ} {Λ₀ Λ₁ : Submodule ℤ (Fin n → ℤ)} (hle : Λ₁ ≤ Λ₀)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : Basis ι₁ ℤ Λ₁) (bQ : Basis ι₂ ℤ (Λ₀ ⧸ Λ₁.comap Λ₀.subtype))
    (b₂ : ι₂ → Λ₀) (hb₂ : ∀ j, Submodule.Quotient.mk (p := Λ₁.comap Λ₀.subtype) (b₂ j) = bQ j)
    (hQ_ne : Nonempty ι₂) (j : ι₂) :
    splitBasis hle b₁ bQ b₂ hb₂ hQ_ne (Sum.inr j) = b₂ j := by
  simp [splitBasis]

private theorem exists_latSpan_covering_radius {n : ℕ} {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ latSpan h Λ, ∃ y ∈ Λ, ‖w - weightedEmbed h y‖ ≤ C := by
  let _ : DiscreteTopology (latRealize hh Λ) := discreteTopology_latRealize hh Λ
  let _ : IsZLattice ℝ (latRealize hh Λ) := isZLattice_latRealize hh Λ
  let e : Basis (Fin (Module.finrank ℤ Λ)) ℤ (latRealize hh Λ) :=
    ((Free.chooseBasis ℤ Λ).reindex
      (Fintype.equivFinOfCardEq (Module.finrank_eq_card_chooseBasisIndex ℤ Λ).symm)).map
      ((LinearEquiv.ofInjective (latRealizeMap hh Λ)
        (latRealizeMap_injective hh Λ)).trans
        (LinearEquiv.ofEq _ _ (range_latRealizeMap hh Λ)))
  refine ⟨(∑ i, ‖(e i : EuclideanSpace ℝ (Fin (Module.finrank ℤ Λ)))‖) / 2,
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_le_two, fun w hw ↦ ?_⟩
  obtain ⟨z, hzL, hnear⟩ := exists_lattice_point_near (latRealize hh Λ) e (latIso hh Λ ⟨w, hw⟩)
  rw [← range_latRealizeMap hh Λ] at hzL
  rcases hzL with ⟨y, rfl⟩
  refine ⟨y.val, y.property, ?_⟩
  have hnorm : ‖w - weightedEmbed h y.val‖ = ‖latIso hh Λ ⟨w, hw⟩ - latRealizeMap hh Λ y‖ := by
    rw [latRealizeMap_eq_latIso, ← map_sub, LinearIsometryEquiv.norm_map]
    rfl
  rw [hnorm]
  exact hnear

private theorem exists_proj_map {n : ℕ} {h : Fin n → ℝ} (hhpos : ∀ j, 0 < h j)
    {Λ₀ Λ₁ : Submodule ℤ (Fin n → ℤ)} (hle : Λ₁ ≤ Λ₀)
    (hsat : ∀ x ∈ Λ₀, ∀ m : ℤ, m ≠ 0 → m • x ∈ Λ₁ → x ∈ Λ₁)
    (hr'_pos : 0 < Module.finrank ℤ Λ₀ - Module.finrank ℤ Λ₁) :
    let r' := Module.finrank ℤ Λ₀ - Module.finrank ℤ Λ₁
    ∃ (projΛ₀ : Λ₀ →ₗ[ℤ] EuclideanSpace ℝ (Fin r')) (v : Fin r' → Λ₀),
      (∀ x : Λ₀, projΛ₀ x = 0 ↔ x.val ∈ Λ₁) ∧
      (∀ x : Λ₀, ‖projΛ₀ x‖ =
        ‖weightedEmbed h x.val - (latSpan h Λ₁).starProjection (weightedEmbed h x.val)‖) ∧
      LinearIndependent ℝ (fun j : Fin r' ↦ projΛ₀ (v j)) ∧
      LinearMap.range projΛ₀ = Submodule.span ℤ (Set.range (fun j : Fin r' ↦ projΛ₀ (v j))) ∧
      latCovolume h Λ₀ ^ 2 =
        latCovolume h Λ₁ ^ 2 * (Matrix.gram ℝ (fun j : Fin r' ↦ projΛ₀ (v j))).det := by
  set r₀ := Module.finrank ℤ Λ₀
  set r₁ := Module.finrank ℤ Λ₁
  set r' := r₀ - r₁
  let Λ₁' : Submodule ℤ Λ₀ := Λ₁.comap Λ₀.subtype
  have htf : Module.IsTorsionFree ℤ (Λ₀ ⧸ Λ₁') := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro c q hcq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Λ₁' q
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hcq
      rw [Submodule.Quotient.mk_eq_zero]
      exact hsat x.val x.property c hc hcq
  have hfree : Module.Free ℤ (Λ₀ ⧸ Λ₁') := Module.free_of_finite_type_torsion_free'
  let bQ := Free.chooseBasis ℤ (Λ₀ ⧸ Λ₁')
  have hlift : ∀ j, ∃ x : Λ₀, Submodule.Quotient.mk (p := Λ₁') x = bQ j :=
    fun j ↦ Submodule.Quotient.mk_surjective Λ₁' (bQ j)
  choose b₂ hb₂ using hlift
  let b₁ := Free.chooseBasis ℤ Λ₁
  have hQ_ne : Nonempty (Free.ChooseBasisIndex ℤ (Λ₀ ⧸ Λ₁')) := by
    by_contra hEmpty
    rw [not_nonempty_iff] at hEmpty
    have hsub : Subsingleton (Λ₀ ⧸ Λ₁') := ⟨fun a b ↦ by
      rw [← bQ.sum_repr a, ← bQ.sum_repr b]; simp⟩
    have hEq : Λ₁ = Λ₀ := le_antisymm hle fun x hx ↦
      (Submodule.Quotient.mk_eq_zero Λ₁').mp
        (Subsingleton.elim (Submodule.Quotient.mk (p := Λ₁') ⟨x, hx⟩) 0)
    have hr_eq : r₁ = r₀ := by dsimp only [r₁, r₀]; rw [hEq]
    omega
  let b₀ := splitBasis hle b₁ bQ b₂ hb₂ hQ_ne
  have hb₀_inl : ∀ i, b₀ (Sum.inl i) = ⟨(b₁ i : Fin n → ℤ), hle (b₁ i).property⟩ :=
    splitBasis_inl hle b₁ bQ b₂ hb₂ hQ_ne
  have hb₀_inr : ∀ j, b₀ (Sum.inr j) = b₂ j :=
    splitBasis_inr hle b₁ bQ b₂ hb₂ hQ_ne
  let W₁ := latSpan h Λ₁
  let W₀ := latSpan h Λ₀
  let Wperp : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := W₀ ⊓ W₁ᗮ
  have hcardQ : Fintype.card (Free.ChooseBasisIndex ℤ (Λ₀ ⧸ Λ₁')) = r' := by
    have h1 := Module.finrank_eq_card_basis b₀
    rw [Fintype.card_sum, ← Module.finrank_eq_card_chooseBasisIndex] at h1
    omega
  have hW₁_le : W₁ ≤ W₀ := latSpan_mono hle
  have hW_eq : W₁ ⊔ Wperp = W₀ := by
    refine le_antisymm (sup_le hW₁_le inf_le_left) fun z hz ↦ ?_
    have hproj := Submodule.starProjection_apply_mem W₁ z
    have horth := Submodule.sub_starProjection_mem_orthogonal (K := W₁) z
    have hsum : z = W₁.starProjection z + (z - W₁.starProjection z) := by abel
    rw [hsum]
    exact Submodule.add_mem_sup hproj ⟨W₀.sub_mem hz (hW₁_le hproj), horth⟩
  have hdisj : Disjoint W₁ Wperp := by
    rw [Submodule.disjoint_def]
    intro z hz1 hz2
    exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hz1 hz2.2)
  have hdim_perp : Module.finrank ℝ Wperp = r' := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W₁ Wperp
    rw [hW_eq, hdisj.eq_bot, finrank_bot, add_zero, finrank_latSpan hhpos Λ₁,
      finrank_latSpan hhpos Λ₀] at h
    omega
  let isoPerp : Wperp ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r') :=
    ((stdOrthonormalBasis ℝ Wperp).reindex (finCongr hdim_perp)).repr
  let proj : (Fin n → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ weightedEmbed h x - W₁.starProjection (weightedEmbed h x)
      map_add' := fun x y ↦ by simp [map_add]; abel
      map_smul' := fun c x ↦ by
        change weightedEmbed h (c • x) - W₁.starProjection (weightedEmbed h (c • x)) =
          c • (weightedEmbed h x - W₁.starProjection (weightedEmbed h x))
        rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, map_smul, ← smul_sub, Int.cast_smul_eq_zsmul] }
  have hproj_mem : ∀ x : Λ₀, proj x.val ∈ Wperp := fun x ↦
    ⟨W₀.sub_mem (mem_latSpan_of_mem x.property) (hW₁_le (Submodule.starProjection_apply_mem W₁ _)),
      Submodule.sub_starProjection_mem_orthogonal (K := W₁) _⟩
  let projΛ₀ : Λ₀ →ₗ[ℤ] EuclideanSpace ℝ (Fin r') :=
    { toFun := fun x ↦ isoPerp ⟨proj x.val, hproj_mem x⟩
      map_add' := fun x y ↦ by
        rw [← map_add]; congr 1; apply Subtype.ext; exact proj.map_add x.val y.val
      map_smul' := fun c x ↦ by
        change isoPerp ⟨proj (c • x.val), _⟩ = c • isoPerp ⟨proj x.val, _⟩
        rw [← Int.cast_smul_eq_zsmul ℝ c (isoPerp _), ← isoPerp.map_smul]
        congr 1; apply Subtype.ext
        change proj (c • x.val) = (c : ℝ) • proj x.val
        rw [proj.map_smul, ← Int.cast_smul_eq_zsmul ℝ] }
  have hproj_ker : ∀ x : Λ₀, projΛ₀ x = 0 ↔ x.val ∈ Λ₁ := by
    intro x
    constructor
    · intro h0
      have hp0 : proj x.val = 0 :=
        congrArg Subtype.val (isoPerp.injective (h0.trans (map_zero isoPerp).symm))
      have hmemW₁ : weightedEmbed h x.val ∈ W₁ := by
        have : weightedEmbed h x.val = W₁.starProjection (weightedEmbed h x.val) :=
            sub_eq_zero.mp hp0
        rw [this]; exact Submodule.starProjection_apply_mem W₁ _
      have hli0 : LinearIndependent ℝ (fun a ↦ weightedEmbed h (b₀ a : Fin n → ℤ)) :=
        linearIndependent_weightedEmbed hhpos (b₀.linearIndependent.map' Λ₀.subtype Λ₀.ker_subtype)
      have hxrepr := b₀.sum_repr x
      obtain ⟨c₁, hc₁⟩ : ∃ c₁ : Free.ChooseBasisIndex ℤ Λ₁ → ℝ,
          weightedEmbed h x.val = ∑ i, c₁ i • weightedEmbed h (b₁ i : Fin n → ℤ) := by
        let B₁ := latSpanBasis hhpos Λ₁ b₁
        refine ⟨fun i ↦ B₁.repr ⟨weightedEmbed h x.val, hmemW₁⟩ i, ?_⟩
        have h := congrArg Subtype.val (B₁.sum_repr ⟨weightedEmbed h x.val, hmemW₁⟩).symm
        simpa only [Submodule.coe_sum, SetLike.val_smul, B₁, latSpanBasis_apply] using h
      have h0sum : ∑ a, (Sum.elim (fun i ↦ (b₀.repr x (Sum.inl i) : ℝ) - c₁ i)
          (fun j ↦ (b₀.repr x (Sum.inr j) : ℝ)) a) • weightedEmbed h (b₀ a : Fin n → ℤ) = 0 := by
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr]
        have hxval : weightedEmbed h x.val =
            (∑ i, (b₀.repr x (Sum.inl i) : ℝ) • weightedEmbed h (b₁ i : Fin n → ℤ)) +
            (∑ j, (b₀.repr x (Sum.inr j) : ℝ) • weightedEmbed h (b₂ j : Fin n → ℤ)) := by
          have hv := congrArg (fun z : Λ₀ ↦ weightedEmbed h z.val) hxrepr.symm
          rw [Submodule.coe_sum, map_sum, Fintype.sum_sum_type] at hv
          simpa only [hb₀_inl, hb₀_inr, SetLike.val_smul,
            map_zsmul, Int.cast_smul_eq_zsmul] using hv
        have h1 : ∑ i, ((b₀.repr x (Sum.inl i) : ℝ) - c₁ i) •
            weightedEmbed h (b₀ (Sum.inl i) : Fin n → ℤ) =
            (∑ i, (b₀.repr x (Sum.inl i) : ℝ) • weightedEmbed h (b₁ i : Fin n → ℤ)) -
              weightedEmbed h x.val := by
          rw [hc₁, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [hb₀_inl i, sub_smul]
        have h2 : ∑ j, (b₀.repr x (Sum.inr j) : ℝ) •
            weightedEmbed h (b₀ (Sum.inr j) : Fin n → ℤ) =
            ∑ j, (b₀.repr x (Sum.inr j) : ℝ) • weightedEmbed h (b₂ j : Fin n → ℤ) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hb₀_inr j]
        rw [h1, h2, hxval]; abel
      have hzero_inr : ∀ j, b₀.repr x (Sum.inr j) = 0 := fun j ↦ by
        have h0j := Fintype.linearIndependent_iff.mp hli0 _ h0sum (Sum.inr j)
        simp only [Sum.elim_inr] at h0j
        exact_mod_cast h0j
      have hx1 : x = ∑ i, b₀.repr x (Sum.inl i) • (⟨(b₁ i : Fin n →
          ℤ), hle (b₁ i).property⟩ : Λ₀) := by
        conv_lhs => rw [← hxrepr]
        rw [Fintype.sum_sum_type]
        have hsum0 : ∑ j, b₀.repr x (Sum.inr j) • b₀ (Sum.inr j) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hzero_inr j, zero_smul]
        rw [hsum0, add_zero]
        exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (hb₀_inl i)
      rw [congrArg Subtype.val hx1]
      simp only [Submodule.coe_sum, SetLike.val_smul]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (b₁ i).property
    · intro hx1
      have hmem : weightedEmbed h x.val ∈ W₁ := mem_latSpan_of_mem hx1
      have hp0 : proj x.val = 0 := by
        simp [proj, Submodule.starProjection_eq_self_iff.mpr hmem]
      have h0 : (⟨proj x.val, hproj_mem x⟩ : Wperp) = 0 := Subtype.ext hp0
      change isoPerp ⟨proj x.val, hproj_mem x⟩ = 0
      rw [h0, map_zero]
  let eqvQ : Free.ChooseBasisIndex ℤ (Λ₀ ⧸ Λ₁') ≃ Fin r' := Fintype.equivFinOfCardEq hcardQ
  let v : Fin r' → Λ₀ := fun j ↦ b₂ (eqvQ.symm j)
  have hW₁_eq : Submodule.span ℝ (Set.range fun i ↦ weightedEmbed h (b₁ i : Fin n → ℤ)) = W₁ := by
    refine le_antisymm
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ mem_latSpan_of_mem
          (b₁ i).property)) ?_
    intro y hy
    let B₁ := latSpanBasis hhpos Λ₁ b₁
    have hsum := congrArg Subtype.val (B₁.sum_repr ⟨y, hy⟩).symm
    simp only [Submodule.coe_sum, SetLike.val_smul, B₁, latSpanBasis_apply] at hsum
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hli0 : LinearIndependent ℝ (Sum.elim (fun i ↦ weightedEmbed h (b₁ i : Fin n → ℤ))
      (fun j ↦ weightedEmbed h (b₂ j : Fin n → ℤ))) := by
    have hliB := linearIndependent_weightedEmbed hhpos
      (b₀.linearIndependent.map' Λ₀.subtype Λ₀.ker_subtype)
    have heq : (fun a ↦ weightedEmbed h (b₀ a : Fin n → ℤ)) =
        Sum.elim (fun i ↦ weightedEmbed h (b₁ i : Fin n → ℤ))
          (fun j ↦ weightedEmbed h (b₂ j : Fin n → ℤ)) := by
      ext (i | j) k
      · simp only [hb₀_inl, Sum.elim_inl]
      · simp only [hb₀_inr, Sum.elim_inr]
    rwa [← heq]
  have hfac := det_gram_sumElim_eq_mul (fun i ↦ weightedEmbed h (b₁ i : Fin n → ℤ))
    (fun j ↦ weightedEmbed h (b₂ j : Fin n → ℤ)) hli0
  have hsq0 : latCovolume h Λ₀ ^ 2 =
      (Matrix.gram ℝ (Sum.elim (fun i ↦ weightedEmbed h (b₁ i : Fin n → ℤ))
        (fun j ↦ weightedEmbed h (b₂ j : Fin n → ℤ)))).det := by
    rw [latCovolume_sq_eq_det_gram hhpos Λ₀ b₀]
    congr 1; ext (i | j) (i' | j') <;>
      simp only [Matrix.gram_apply, hb₀_inl, hb₀_inr, Sum.elim_inl, Sum.elim_inr]
  have hsq1 : latCovolume h Λ₁ ^ 2 =
      (Matrix.gram ℝ (fun i ↦ weightedEmbed h (b₁ i : Fin n → ℤ))).det :=
    latCovolume_sq_eq_det_gram hhpos Λ₁ b₁
  have hfac' : latCovolume h Λ₀ ^ 2 =
      latCovolume h Λ₁ ^ 2 * (Matrix.gram ℝ (fun j ↦ proj (b₂ j).val)).det := by
    rw [hW₁_eq] at hfac
    change (Matrix.gram ℝ _).det =
      (Matrix.gram ℝ _).det * (Matrix.gram ℝ (fun j ↦ proj (b₂ j).val)).det at hfac
    rwa [← hsq0, ← hsq1] at hfac
  have hgram_eq : (Matrix.gram ℝ (fun j : Fin r' ↦ projΛ₀ (v j))).det =
      (Matrix.gram ℝ (fun j ↦ proj (b₂ j).val)).det := by
    have hreidx : Matrix.gram ℝ (fun j : Fin r' ↦ projΛ₀ (v j)) =
        (Matrix.gram ℝ (fun j ↦ proj (b₂ j).val)).submatrix eqvQ.symm eqvQ.symm := by
      ext i j
      simp only [Matrix.gram_apply, Matrix.submatrix_apply, projΛ₀, v, LinearMap.coe_mk,
        AddHom.coe_mk, LinearIsometryEquiv.inner_map_map]
      rfl
    rw [hreidx, Matrix.det_submatrix_equiv_self]
  have hliPerp : LinearIndependent ℝ (fun j : Fin r' ↦ projΛ₀ (v j)) := by
    have hdet2_ne : (Matrix.gram ℝ (fun j ↦ proj (b₂ j).val)).det ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hfac'
      exact (pow_pos (latCovolume_pos hhpos Λ₀) 2).ne' hfac'
    have hli_proj : LinearIndependent ℝ (fun j ↦ proj (b₂ j).val) :=
      Matrix.det_gram_ne_zero_iff_linearIndependent.mp hdet2_ne
    have hli_sub : LinearIndependent ℝ (fun j : Fin r' ↦ proj (v j).val) :=
      hli_proj.comp eqvQ.symm eqvQ.symm.injective
    have hli_Wperp : LinearIndependent ℝ (fun j : Fin r' ↦
        (⟨proj (v j).val, hproj_mem (v j)⟩ : Wperp)) :=
      LinearIndependent.of_comp Wperp.subtype hli_sub
    exact hli_Wperp.map' isoPerp.toLinearEquiv.toLinearMap isoPerp.toLinearEquiv.ker
  have hrange : LinearMap.range projΛ₀ =
      Submodule.span ℤ (Set.range (fun j : Fin r' ↦ projΛ₀ (v j))) := by
    ext z
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      rw [← b₀.sum_repr x, map_sum, Fintype.sum_sum_type]
      have h1 : ∑ i, projΛ₀ (b₀.repr x (Sum.inl i) • b₀ (Sum.inl i)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [map_zsmul, (hproj_ker (b₀ (Sum.inl i))).mpr (by rw [hb₀_inl i]; exact
              (b₁ i).property),
            smul_zero]
      rw [h1, zero_add]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [map_zsmul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨eqvQ j, ?_⟩)
      simp only [v, hb₀_inr j, Equiv.symm_apply_apply]
    · intro hz
      refine Submodule.span_induction (fun y hy ↦ ?_) ⟨0, map_zero _⟩
        (fun _ _ _ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]⟩)
        (fun c _ _ ⟨x, hx⟩ ↦ ⟨c • x, by rw [map_smul, hx]⟩) hz
      rcases hy with ⟨j, rfl⟩
      exact ⟨v j, rfl⟩
  refine ⟨projΛ₀, v, hproj_ker, fun x ↦ ?_, hliPerp, hrange, ?_⟩
  · change ‖isoPerp ⟨proj x.val, hproj_mem x⟩‖ = ‖proj x.val‖
    rw [isoPerp.norm_map]; rfl
  · rw [hgram_eq]; exact hfac'

private theorem exists_proj_ball_ncard_ge {n : ℕ} {h : Fin n → ℝ} (hhpos : ∀ j, 0 < h j)
    {Λ₀ Λ₁ : Submodule ℤ (Fin n → ℤ)} (hle : Λ₁ ≤ Λ₀)
    (hsat : ∀ x ∈ Λ₀, ∀ m : ℤ, m ≠ 0 → m • x ∈ Λ₁ → x ∈ Λ₁)
    (hr'_pos : 0 < Module.finrank ℤ Λ₀ - Module.finrank ℤ Λ₁) :
    let r' := Module.finrank ℤ Λ₀ - Module.finrank ℤ Λ₁
    ∃ (projΛ₀ : Λ₀ →ₗ[ℤ] EuclideanSpace ℝ (Fin r')) (C₂ : ℝ),
      0 ≤ C₂ ∧
      (∀ x : Λ₀, projΛ₀ x = 0 ↔ x.val ∈ Λ₁) ∧
      (∀ x : Λ₀, ‖projΛ₀ x‖ =
        ‖weightedEmbed h x.val - (latSpan h Λ₁).starProjection (weightedEmbed h x.val)‖) ∧
      (∀ R : ℝ, C₂ ≤ R →
        unitBallVol r' * (R - C₂) ^ r' * (latCovolume h Λ₁ / latCovolume h Λ₀) ≤
          ((closedBall (0 : EuclideanSpace ℝ (Fin r')) R ∩
            (LinearMap.range projΛ₀ : Set _)).ncard : ℝ)) := by
  set r' := Module.finrank ℤ Λ₀ - Module.finrank ℤ Λ₁
  obtain ⟨projΛ₀, v, hproj_ker, hproj_norm, hliPerp, hrange, hdet⟩ :=
    exists_proj_map hhpos hle hsat hr'_pos
  let _ : Nonempty (Fin r') := Fin.pos_iff_nonempty.mp hr'_pos
  let Bperp : Basis (Fin r') ℝ (EuclideanSpace ℝ (Fin r')) :=
    basisOfLinearIndependentOfCardEqFinrank hliPerp
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  let Lperp : Submodule ℤ (EuclideanSpace ℝ (Fin r')) := LinearMap.range projΛ₀
  have hLperp_eq : Lperp = Submodule.span ℤ (Set.range Bperp) := by
    rw [show Set.range Bperp = Set.range (fun j : Fin r' ↦ projΛ₀ (v j)) by
      ext z; simp [Bperp]]
    exact hrange
  have hdiscPerp : DiscreteTopology Lperp := by rw [hLperp_eq]; infer_instance
  let _ : DiscreteTopology Lperp := hdiscPerp
  let _ : IsZLattice ℝ Lperp := ⟨by rw [hLperp_eq]; exact ZSpan.span_top _⟩
  let ePerp : Basis (Fin r') ℤ Lperp :=
    (Bperp.restrictScalars ℤ).map (LinearEquiv.ofEq _ _ hLperp_eq.symm)
  have hcov_perp : ZLattice.covolume Lperp = latCovolume h Λ₀ / latCovolume h Λ₁ := by
    have hsqP : ZLattice.covolume Lperp ^ 2 =
        (Matrix.gram ℝ (fun j : Fin r' ↦ projΛ₀ (v j))).det := by
      rw [ZLattice.covolume_sq_eq_det_gram Lperp ePerp]
      congr 1; ext i j
      simp only [Matrix.gram_apply, ePerp, Basis.map_apply, Basis.restrictScalars_apply,
        LinearEquiv.coe_ofEq_apply, Bperp, coe_basisOfLinearIndependentOfCardEqFinrank]
    rw [← hsqP] at hdet
    have hpos0 := latCovolume_pos hhpos Λ₀
    have hpos1 := latCovolume_pos hhpos Λ₁
    have hposP := ZLattice.covolume_pos Lperp volume
    have hmul : latCovolume h Λ₁ * ZLattice.covolume Lperp = latCovolume h Λ₀ := by
      have hprod_pos : 0 < latCovolume h Λ₁ * ZLattice.covolume Lperp := mul_pos hpos1 hposP
      have : (latCovolume h Λ₁ * ZLattice.covolume Lperp) ^ 2 = latCovolume h Λ₀ ^ 2 := by
        rw [mul_pow, ← hdet]
      nlinarith
    exact (eq_div_iff hpos1.ne').mpr (by linarith)
  set C₂ : ℝ := (∑ i, ‖(ePerp i : EuclideanSpace ℝ (Fin r'))‖) / 2
  have hC₂_nonneg : 0 ≤ C₂ := div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_le_two
  refine ⟨projΛ₀, C₂, hC₂_nonneg, hproj_ker, hproj_norm, fun R hR ↦ ?_⟩
  have hge := lattice_ball_ncard_ge hr'_pos Lperp ePerp hR
  rwa [hcov_perp, div_div_eq_mul_div, mul_div_assoc] at hge

/-- Asymptotic lower bound on the image of `sumset t (weightedBall h Λ₀ U)` in the quotient
`Λ₀ ⧸ Λ₁` for any saturated sublattice `Λ₁ ≤ Λ₀`. -/
theorem quotient_sumset_ncard_ge {n : ℕ} {h : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ j, δ ≤ h j) {Λ₀ Λ₁ : Submodule ℤ (Fin n → ℤ)} (hle : Λ₁ ≤ Λ₀)
    (hsat : ∀ x ∈ Λ₀, ∀ m : ℤ, m ≠ 0 → m • x ∈ Λ₁ → x ∈ Λ₁)
    (hr : 0 < Module.finrank ℤ Λ₀) {U ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hcov : (Module.finrank ℤ Λ₀ : ℝ) ^ 2 *
        ((2 : ℝ) ^ Module.finrank ℤ Λ₀ / unitBallVol (Module.finrank ℤ Λ₀)) *
        latCovolume h Λ₀ / δ ^ (Module.finrank ℤ Λ₀ - 1) ≤ ε * U) :
    let r' := Module.finrank ℤ Λ₀ - Module.finrank ℤ Λ₁
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 1 ≤ t → C ≤ (1 - ε) * (t : ℝ) * U →
      unitBallVol r' * ((1 - ε) * (t : ℝ) * U - C) ^ r' *
          (latCovolume h Λ₁ / latCovolume h Λ₀) ≤
        ((Submodule.mkQ Λ₁ '' sumset t (weightedBall h Λ₀ U)).ncard : ℝ) := by
  have hhpos : ∀ j, 0 < h j := fun j ↦ lt_of_lt_of_le hδ (hh j)
  set r₀ := Module.finrank ℤ Λ₀
  set r₁ := Module.finrank ℤ Λ₁
  set r' := r₀ - r₁
  have hsumset := (weightedBall_minkowski_bounds hδ hh Λ₀ hr hε0 hε1 hcov).2.2.1
  have hU_nonneg : 0 ≤ U := by
    by_cases hεz : ε = 0
    · subst hεz; rw [zero_mul] at hcov
      have hpos : 0 < (r₀ : ℝ) ^ 2 * ((2 : ℝ) ^ r₀ / unitBallVol r₀) * latCovolume h Λ₀ /
          δ ^ (r₀ - 1) := by
        have hrpos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr
        have hwpos : 0 < unitBallVol r₀ := unitBallVol_pos r₀
        have hVpos : 0 < latCovolume h Λ₀ := latCovolume_pos hhpos Λ₀
        positivity
      linarith
    · have hεpos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hεz)
      have hpos : 0 ≤ ε * U := by
        refine le_trans ?_ hcov
        have hwpos : 0 < unitBallVol r₀ := unitBallVol_pos r₀
        have hVpos : 0 < latCovolume h Λ₀ := latCovolume_pos hhpos Λ₀
        positivity
      nlinarith
  by_cases hr' : r' = 0
  · have hrk : r₁ = r₀ := by
      have hle_rk : r₁ ≤ r₀ := Submodule.finrank_mono hle
      omega
    have hEq : Λ₁ = Λ₀ := by
      refine le_antisymm hle fun x hx ↦ ?_
      have hrel_pos : 0 < Λ₁.toAddSubgroup.relIndex Λ₀.toAddSubgroup := by
        have hcovEq := latCovolume_eq_relIndex_mul hhpos hle hrk
        have hpos1 := latCovolume_pos hhpos Λ₁
        have hpos2 := latCovolume_pos hhpos Λ₀
        have hR : (0 : ℝ) < (Λ₁.toAddSubgroup.relIndex Λ₀.toAddSubgroup : ℝ) := by nlinarith
        exact_mod_cast hR
      let k : ℕ := Λ₁.toAddSubgroup.relIndex Λ₀.toAddSubgroup
      have hmem : (k : ℤ) • x ∈ Λ₁ := by
        have h1 : k • (⟨x, hx⟩ : Λ₀.toAddSubgroup) ∈
            Λ₁.toAddSubgroup.comap Λ₀.toAddSubgroup.subtype :=
          AddSubgroup.nsmul_index_mem (Λ₁.toAddSubgroup.comap Λ₀.toAddSubgroup.subtype)
            (⟨x, hx⟩ : Λ₀.toAddSubgroup)
        have h2 : k • x ∈ Λ₁ := h1
        rwa [← natCast_zsmul] at h2
      exact hsat x hx (k : ℤ) (Nat.cast_ne_zero.mpr hrel_pos.ne') hmem
    refine ⟨0, le_rfl, fun t _ _ ↦ ?_⟩
    rw [hr', unitBallVol_zero, pow_zero, one_mul, hEq, div_self (latCovolume_pos hhpos Λ₀).ne']
    have h0mem : (0 : (Fin n → ℤ) ⧸ Λ₀) ∈
        Submodule.mkQ Λ₀ '' sumset t (weightedBall h Λ₀ U) :=
      ⟨0, ⟨fun _ ↦ 0, fun _ ↦ ⟨Λ₀.zero_mem, by simp [hU_nonneg]⟩, by simp⟩, by simp⟩
    have hfin : (Submodule.mkQ Λ₀ '' sumset t (weightedBall h Λ₀ U)).Finite :=
      ((finite_weightedBall hhpos Λ₀ ((t : ℝ) * U)).subset
        (sumset_weightedBall_subset h Λ₀ U t)).image _
    have hpos : 1 ≤ (Submodule.mkQ Λ₀ '' sumset t (weightedBall h Λ₀ U)).ncard :=
      Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos hfin).mpr ⟨0, h0mem⟩).ne'
    exact_mod_cast hpos
  have hr'_pos : 0 < r' := Nat.pos_of_ne_zero hr'
  obtain ⟨projΛ₀, C₂, hC₂_nonneg, hproj_ker, hproj_norm, hball_ge⟩ :=
    exists_proj_ball_ncard_ge hhpos hle hsat hr'_pos
  obtain ⟨C₁, hC₁_nonneg, hC₁_cov⟩ := exists_latSpan_covering_radius hhpos Λ₁
  refine ⟨C₁ + C₂, add_nonneg hC₁_nonneg hC₂_nonneg, fun t ht hC_le ↦ ?_⟩
  set R : ℝ := (1 - ε) * (t : ℝ) * U - C₁
  have hR_ge : C₂ ≤ R := by linarith
  have hge := hball_ge R hR_ge
  have hRsub : R - C₂ = (1 - ε) * (t : ℝ) * U - (C₁ + C₂) := by ring
  rw [hRsub] at hge
  refine hge.trans ?_
  have hfin_quot : (Submodule.mkQ Λ₁ '' sumset t (weightedBall h Λ₀ U)).Finite :=
    ((finite_weightedBall hhpos Λ₀ ((t : ℝ) * U)).subset
      (sumset_weightedBall_subset h Λ₀ U t)).image _
  have hcard_le :
      (closedBall (0 : EuclideanSpace ℝ (Fin r')) R ∩ (LinearMap.range projΛ₀ : Set _)).ncard ≤
        (Submodule.mkQ Λ₁ '' sumset t (weightedBall h Λ₀ U)).ncard := by
    let W₁ := latSpan h Λ₁
    have hlift_ball : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin r')) R ∩
        (LinearMap.range projΛ₀ : Set _),
        ∃ x ∈ sumset t (weightedBall h Λ₀ U), ∃ hx : x ∈ Λ₀, projΛ₀ ⟨x, hx⟩ = z := by
      rintro z ⟨hzR, hzL⟩
      rcases hzL with ⟨x₀, rfl⟩
      have hw1 : W₁.starProjection (weightedEmbed h x₀.val) ∈ W₁ :=
        Submodule.starProjection_apply_mem W₁ _
      obtain ⟨y₁, hy₁, hnear⟩ := hC₁_cov _ hw1
      set x : Fin n → ℤ := x₀.val - y₁
      have hxΛ₀ : x ∈ Λ₀ := Λ₀.sub_mem x₀.property (hle hy₁)
      have hproj_eq : projΛ₀ ⟨x, hxΛ₀⟩ = projΛ₀ x₀ := by
        have hdiff : (⟨x, hxΛ₀⟩ : Λ₀) = x₀ - ⟨y₁, hle hy₁⟩ := rfl
        rw [hdiff, map_sub, (hproj_ker ⟨y₁, hle hy₁⟩).mpr hy₁, sub_zero]
      have hnorm_x : ‖weightedEmbed h x‖ ≤ (1 - ε) * (t : ℝ) * U := by
        have hdecomp : weightedEmbed h x =
            (W₁.starProjection (weightedEmbed h x₀.val) - weightedEmbed h y₁) +
              (weightedEmbed h x₀.val - W₁.starProjection (weightedEmbed h x₀.val)) := by
          simp only [x, map_sub]; abel
        calc ‖weightedEmbed h x‖
            ≤ ‖W₁.starProjection (weightedEmbed h x₀.val) - weightedEmbed h y₁‖ +
                ‖weightedEmbed h x₀.val - W₁.starProjection (weightedEmbed h x₀.val)‖ := by
              rw [hdecomp]; exact norm_add_le _ _
          _ ≤ C₁ + R := add_le_add hnear
              ((hproj_norm x₀).symm ▸ mem_closedBall_zero_iff.mp hzR)
          _ = (1 - ε) * (t : ℝ) * U := by simp [R]
      exact ⟨x, hsumset t ht ⟨hxΛ₀, hnorm_x⟩, hxΛ₀, hproj_eq⟩
    set Sball := closedBall (0 : EuclideanSpace ℝ (Fin r')) R ∩ (LinearMap.range projΛ₀ : Set _)
    choose lift hlift_sum hlift_mem hlift_proj using fun z : Sball ↦ hlift_ball z.val z.property
    classical
    refine Set.ncard_le_ncard_of_injOn
      (fun z ↦ if hz : z ∈ Sball then Submodule.mkQ Λ₁ (lift ⟨z, hz⟩) else 0) ?_ ?_ hfin_quot
    · intro z hz
      simp only [hz, ↓reduceDIte]
      exact ⟨lift ⟨z, hz⟩, hlift_sum ⟨z, hz⟩, rfl⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      simp only [hz₁, hz₂, ↓reduceDIte] at heq
      have hsub_mem : lift ⟨z₁, hz₁⟩ - lift ⟨z₂, hz₂⟩ ∈ Λ₁ := by
        have := sub_eq_zero.mpr heq
        rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
        exact this
      have h0 : projΛ₀ (⟨lift ⟨z₁, hz₁⟩, hlift_mem ⟨z₁, hz₁⟩⟩ -
          ⟨lift ⟨z₂, hz₂⟩, hlift_mem ⟨z₂, hz₂⟩⟩) = 0 :=
        (hproj_ker _).mpr hsub_mem
      rw [map_sub, hlift_proj ⟨z₁, hz₁⟩, hlift_proj ⟨z₂, hz₂⟩, sub_eq_zero] at h0
      exact h0
  exact_mod_cast hcard_le

end MinkowskiCovering

end NumberField.YuPadic
