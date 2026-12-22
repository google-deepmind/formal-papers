module

public import PaperLib.Analysis.AnalyticOMinimality.GabrielovSubanalytic
public import PaperLib.Geometry.RealAlgebraic.Subanalytic.Basic

import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology

/-!
# Definable–Subanalytic Bridge and Gabrielov's Complement Theorem

Establishes the exact equivalence on bounded subsets of `Fin n → ℝ` between subanalyticity
(`PaperLib.Subanalytic.IsSubanalytic`) and definability in the restricted analytic o-minimal
structure `Real.restrictedAnalyticOMinimalStructure`, and proves Gabrielov's theorem of the
complement and closure/interior/frontier stability on finite-dimensional real normed spaces.

## Main declarations

* `PaperLib.Bornology.IsBounded.isDefinable_restrictedAnalytic_of_isSubanalytic`,
  `PaperLib.Subanalytic.IsSubanalytic.of_isDefinable_restrictedAnalytic`,
  `PaperLib.Subanalytic.isDefinable_restrictedAnalytic_iff_isSubanalytic_of_isBounded`,
  `PaperLib.Subanalytic.IsSubanalyticOn.of_isDefinableFun_restrictedAnalytic`,
  `PaperLib.Subanalytic.isDefinableFun_restrictedAnalytic_iff_isSubanalyticOn_of_isBounded`,
  `PaperLib.Subanalytic.IsSubanalyticOn.of_isDefinableMap_restrictedAnalytic`,
  `PaperLib.Subanalytic.isDefinableMap_restrictedAnalytic_iff_isSubanalyticOn_of_isBounded`:
  two-way bridge between `PaperLib.Subanalytic.IsSubanalytic` /
  `PaperLib.Subanalytic.IsSubanalyticOn` and definability in
  `Real.restrictedAnalyticOMinimalStructure`.
* `PaperLib.Subanalytic.SubanalyticAt.compl`, `PaperLib.Subanalytic.subanalyticAt_compl_iff`,
  `PaperLib.Subanalytic.IsSubanalytic.compl`, `PaperLib.Subanalytic.isSubanalytic_compl_iff`,
  `PaperLib.Subanalytic.SubanalyticAt.sdiff`, `PaperLib.Subanalytic.IsSubanalytic.sdiff`,
  `PaperLib.Subanalytic.SubanalyticAt.closure`, `PaperLib.Subanalytic.IsSubanalytic.closure`,
  `PaperLib.Subanalytic.SubanalyticAt.interior`, `PaperLib.Subanalytic.IsSubanalytic.interior`,
  `PaperLib.Subanalytic.SubanalyticAt.frontier`, `PaperLib.Subanalytic.IsSubanalytic.frontier`:
  Gabrielov's theorem of the complement and topological operations in finite-dimensional real
  normed spaces.

## References

* Louis Shuo Wang, *Introduction to Exact Penalization for Mathematical Programming with
  Equilibrium Constraints*, arXiv:2605.00387 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology TauCeti

namespace PaperLib

namespace Subanalytic

/-! ### 1. Two-way bridge between `IsSubanalytic` and `Real.restrictedAnalyticOMinimalStructure` -/

section BridgeHelpers

private def finAppendCLE (n m : ℕ) : ((Fin n → ℝ) × (Fin m → ℝ)) ≃L[ℝ] (Fin (n + m) → ℝ) where
  toFun p := Fin.append p.1 p.2
  invFun z := (fun i ↦ z (Fin.castAdd m i), fun j ↦ z (Fin.natAdd n j))
  left_inv p := Prod.ext (funext (Fin.append_left p.1 p.2)) (funext (Fin.append_right p.1 p.2))
  right_inv z := by
    ext k
    exact Fin.addCases (fun _ ↦ Fin.append_left ..) (fun _ ↦ Fin.append_right ..) k
  map_add' p q := by
    ext k
    exact Fin.addCases (fun i ↦ by simp [Fin.append_left])
      (fun j ↦ by simp [Fin.append_right]) k
  map_smul' c p := by
    ext k
    exact Fin.addCases (fun i ↦ by simp [Fin.append_left])
      (fun j ↦ by simp [Fin.append_right]) k
  continuous_toFun := continuous_pi fun k ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · have heq : (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ Fin.append p.1 p.2 (Fin.castAdd m i)) =
          fun p ↦ p.1 i := funext fun p ↦ Fin.append_left p.1 p.2 i
      rw [heq]; exact (continuous_apply i).comp continuous_fst
    · have heq : (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ Fin.append p.1 p.2 (Fin.natAdd n j)) =
          fun p ↦ p.2 j := funext fun p ↦ Fin.append_right p.1 p.2 j
      rw [heq]; exact (continuous_apply j).comp continuous_snd
  continuous_invFun := (continuous_pi fun i ↦ continuous_apply (Fin.castAdd m i)).prodMk
    (continuous_pi fun j ↦ continuous_apply (Fin.natAdd n j))

private def finSnocCLE (n : ℕ) : ((Fin n → ℝ) × ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) where
  toFun p := Fin.snoc p.1 p.2
  invFun z := (Fin.init z, z (Fin.last n))
  left_inv p := Prod.ext (by simp) (by simp)
  right_inv z := Fin.snoc_init_self z
  map_add' p q := by
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp
  map_smul' c p := by
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp
  continuous_toFun := continuous_pi fun k ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · have heq : (fun p : (Fin n → ℝ) × ℝ ↦
          (Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2 (Fin.last n) : ℝ)) = Prod.snd :=
        funext fun p ↦ by simp
      rw [heq]; exact continuous_snd
    · have heq : (fun p : (Fin n → ℝ) × ℝ ↦
          (Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2 i.castSucc : ℝ)) = fun p ↦ p.1 i :=
        funext fun p ↦ by simp
      rw [heq]; exact (continuous_apply i).comp continuous_fst
  continuous_invFun := (continuous_pi fun i ↦ continuous_apply i.castSucc).prodMk
    (continuous_apply (Fin.last n))

private lemma isDefinable_ball_of_pos (D : Real.OMinimalStructure) {n : ℕ}
    (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) : D.IsDefinable (Metric.ball x r) := by
  have heq : Metric.ball x r =
      ⋂ i : Fin n, {u : Fin n → ℝ | x i - r < u i} ∩ {u : Fin n → ℝ | u i < x i + r} := by
    ext u
    simp only [Metric.mem_ball, mem_iInter, mem_inter_iff, mem_ofPred_eq]
    rw [dist_pi_lt_iff hr]
    refine forall_congr' fun i ↦ ?_
    rw [Real.dist_eq, abs_lt]
    exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  rw [heq]
  exact Real.OMinimalStructure.IsDefinable.iInter_fin fun i ↦
    (Real.OMinimalStructure.IsDefinable.const_lt_coord D (x i - r) i).inter
      (Real.OMinimalStructure.IsDefinable.coord_lt_const D i (x i + r))

private lemma isDefinable_setOf_sign_of_isDefinableFun (D : Real.OMinimalStructure)
    {n k : ℕ} {B : Set (Fin n → ℝ)} (hB : D.IsDefinable B)
    {f : Fin k → (Fin n → ℝ) → ℝ} (hf : ∀ i, D.IsDefinableFun B (f i))
    (Φ : (Fin k → SignType) → Prop) :
    D.IsDefinable {w ∈ B | Φ fun i ↦ SignType.sign (f i w)} := by
  classical
  let S : Finset (Fin k → SignType) := Finset.univ.filter Φ
  have hsign (i : Fin k) (s : SignType) :
      D.IsDefinable {w ∈ B | SignType.sign (f i w) = s} := by
    rcases s with _ | _ | _
    · simpa only [SignType.zero_eq_zero, sign_eq_zero_iff] using
        Real.OMinimalStructure.IsDefinable.eq_fun (hf i)
          (Real.OMinimalStructure.IsDefinableFun.const hB 0)
    · simpa only [SignType.neg_eq_neg_one, sign_eq_neg_one_iff] using
        Real.OMinimalStructure.IsDefinable.lt_fun (hf i)
          (Real.OMinimalStructure.IsDefinableFun.const hB 0)
    · simpa only [SignType.pos_eq_one, sign_eq_one_iff] using
        Real.OMinimalStructure.IsDefinable.lt_fun
          (Real.OMinimalStructure.IsDefinableFun.const hB 0) (hf i)
  have heq : {w ∈ B | Φ fun i ↦ SignType.sign (f i w)} =
      B ∩ ⋃ ε ∈ S, ⋂ i : Fin k, {w ∈ B | SignType.sign (f i w) = ε i} := by
    ext w
    simp only [S, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨hwB, hΦ⟩
      exact ⟨hwB, ⟨_, hΦ, fun i ↦ ⟨hwB, rfl⟩⟩⟩
    · rintro ⟨hwB, ε, hΦ, hε⟩
      refine ⟨hwB, ?_⟩
      have hfun : (fun i ↦ SignType.sign (f i w)) = ε := funext fun i ↦ (hε i).2
      rwa [hfun]
  rw [heq]
  exact hB.inter (Real.OMinimalStructure.IsDefinable.biUnion_finset S fun ε _ ↦
    Real.OMinimalStructure.IsDefinable.iInter_fin fun i ↦ hsign i (ε i))

private lemma isDefinable_restrictedAnalytic_of_isSemianalytic_of_isBounded {N : ℕ}
    {A : Set (Fin N → ℝ)} (hA : IsSemianalytic A) (hAb : Bornology.IsBounded A) :
    Real.restrictedAnalyticOMinimalStructure.IsDefinable A := by
  let D := Real.restrictedAnalyticOMinimalStructure
  obtain ⟨R, hR⟩ := hAb.closure.subset_closedBall (0 : Fin N → ℝ)
  have hK : IsCompact (closure A) :=
    (isCompact_closedBall (0 : Fin N → ℝ) R).of_isClosed_subset isClosed_closure hR
  have hloc : ∀ z : Fin N → ℝ, ∃ δ > (0 : ℝ), D.IsDefinable (A ∩ Metric.ball z δ) := by
    intro z
    obtain ⟨U, hU, t, ht, hAt⟩ := semianalyticAt_def.1 (hA.semianalyticAt z)
    have hV_mem : z ∈ interior U := mem_interior_iff_mem_nhds.2 hU
    obtain ⟨k, f, hf_an, Φ, rfl⟩ := (ht.mono interior_subset).exists_eq_setOf_sign
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 isOpen_interior z hV_mem
    let δ : ℝ := r / 2
    have hδ_pos : 0 < δ := half_pos hr_pos
    let a : Fin N → ℝ := fun i ↦ z i - δ
    let b : Fin N → ℝ := fun i ↦ z i + δ
    have hab : ∀ i : Fin N, a i < b i := fun i ↦ by dsimp [a, b]; linarith
    have hBox_eq : Real.compactBox a b = Metric.closedBall z δ := by
      ext w
      simp only [Real.mem_compactBox_iff, Metric.mem_closedBall, dist_pi_le_iff hδ_pos.le,
        Real.dist_eq, abs_le, a, b]
      refine forall_congr' fun i ↦ ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
        fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    have hBox_sub : Real.compactBox a b ⊆ interior U := by
      rw [hBox_eq]
      exact (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
    have hf_box : ∀ i, D.IsDefinableFun (Real.compactBox a b) (f i) := fun i ↦
      Real.isDefinableFun_compactBox_restrictedAnalytic_of_analyticOnNhd
        hab isOpen_interior hBox_sub (hf_an i)
    let B : Set (Fin N → ℝ) := Metric.ball z (δ / 2)
    have hB_def : D.IsDefinable B := isDefinable_ball_of_pos D z (half_pos hδ_pos)
    have hB_sub_box : B ⊆ Real.compactBox a b := by
      rw [hBox_eq]
      exact Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (half_le_self hδ_pos.le))
    have hB_sub_U : B ⊆ U := hB_sub_box.trans (hBox_sub.trans interior_subset)
    have hf_B : ∀ i, D.IsDefinableFun B (f i) := fun i ↦ (hf_box i).mono hB_def hB_sub_box
    have hsign_def : D.IsDefinable {w ∈ B | Φ fun i ↦ SignType.sign (f i w)} :=
      isDefinable_setOf_sign_of_isDefinableFun D hB_def hf_B Φ
    have hAB_eq : A ∩ B = {w ∈ B | Φ fun i ↦ SignType.sign (f i w)} := by
      ext w
      constructor
      · rintro ⟨hwA, hwB⟩
        have hmem : w ∈ A ∩ U := ⟨hwA, hB_sub_U hwB⟩
        rw [hAt] at hmem
        exact ⟨hwB, hmem.1⟩
      · rintro ⟨hwB, hwΦ⟩
        have hmem : w ∈ {x | Φ fun i ↦ SignType.sign (f i x)} ∩ U := ⟨hwΦ, hB_sub_U hwB⟩
        rw [← hAt] at hmem
        exact ⟨hmem.1, hwB⟩
    exact ⟨δ / 2, half_pos hδ_pos, hAB_eq ▸ hsign_def⟩
  choose δ hδ_pos hδ_def using hloc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z ↦ Metric.ball z (δ z))
    (fun _ ↦ Metric.isOpen_ball)
    fun z _ ↦ mem_iUnion.2 ⟨z, Metric.mem_ball_self (hδ_pos z)⟩
  have hA_eq : A = ⋃ z ∈ t, (A ∩ Metric.ball z (δ z)) := by
    ext w
    simp only [mem_iUnion, mem_inter_iff, exists_prop]
    refine ⟨fun hwA ↦ ?_, fun ⟨_, _, hwA, _⟩ ↦ hwA⟩
    obtain ⟨z, hzt, hwBz⟩ := mem_iUnion₂.1 (ht (subset_closure hwA))
    exact ⟨z, hzt, hwA, hwBz⟩
  rw [hA_eq]
  exact Real.OMinimalStructure.IsDefinable.biUnion_finset t fun z _ ↦ hδ_def z

end BridgeHelpers
end Subanalytic

section BoundedDefinableBridge

open Subanalytic

/-- **Forward Bridge (Bounded Subanalytic to $\mathbb{R}_{\mathrm{an}}$-Definable):** every
bounded globally subanalytic subset of `Fin n → ℝ` is definable in
`Real.restrictedAnalyticOMinimalStructure`. -/
theorem Bornology.IsBounded.isDefinable_restrictedAnalytic_of_isSubanalytic {n : ℕ}
    {S : Set (Fin n → ℝ)} (hb : Bornology.IsBounded S) (hS : IsSubanalytic S) :
    Real.restrictedAnalyticOMinimalStructure.IsDefinable S := by
  let D := Real.restrictedAnalyticOMinimalStructure
  obtain ⟨R, hR⟩ := hb.closure.subset_closedBall (0 : Fin n → ℝ)
  have hK : IsCompact (closure S) :=
    (isCompact_closedBall (0 : Fin n → ℝ) R).of_isClosed_subset isClosed_closure hR
  have hloc : ∀ x : Fin n → ℝ, ∃ r > (0 : ℝ), D.IsDefinable (S ∩ Metric.ball x r) := by
    intro x
    obtain ⟨m, A, hA, hAb, hSA⟩ :=
      subanalyticAt_iff_exists_bounded_isSemianalytic.1 (hS.subanalyticAt x)
    let e := finAppendCLE n m
    have hA'_semi : IsSemianalytic (e '' A) :=
      (e.toEquiv.isSemianalytic_image_iff (e.analyticOnNhd univ)
        (e.symm.analyticOnNhd univ)).2 hA
    have hA'_bdd : Bornology.IsBounded (e '' A) :=
      e.toContinuousLinearMap.lipschitzWith.isBounded_image hAb
    have hA'_def : D.IsDefinable (e '' A) :=
      isDefinable_restrictedAnalytic_of_isSemianalytic_of_isBounded hA'_semi hA'_bdd
    have hproj_def : D.IsDefinable (Prod.fst '' A) := by
      refine hA'_def.exists_append.of_eq ?_
      ext u
      simp only [mem_ofPred_eq, mem_image, Prod.exists]
      constructor
      · rintro ⟨y, a, b, hpA, hpeq⟩
        have hy : (u, y) = (a, b) := e.injective hpeq.symm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
        exact ⟨u, y, hpA, rfl⟩
      · rintro ⟨u', y, hpA, rfl⟩
        exact ⟨y, u', y, hpA, rfl⟩
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.mem_nhds_iff.1 (eventuallyEqSet_iff.1 hSA)
    have hBr : D.IsDefinable (Metric.ball x r) := isDefinable_ball_of_pos D x hr_pos
    have hEq : S ∩ Metric.ball x r = (Prod.fst '' A) ∩ Metric.ball x r := by
      ext u
      simp only [mem_inter_iff]
      exact and_congr_left fun hu ↦ hr_sub hu
    exact ⟨r, hr_pos, hEq ▸ hproj_def.inter hBr⟩
  choose r hr_pos hr_def using hloc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x ↦ Metric.ball x (r x))
    (fun _ ↦ Metric.isOpen_ball)
    fun x _ ↦ mem_iUnion.2 ⟨x, Metric.mem_ball_self (hr_pos x)⟩
  have hS_eq : S = ⋃ x ∈ t, (S ∩ Metric.ball x (r x)) := by
    ext u
    simp only [mem_iUnion, mem_inter_iff, exists_prop]
    refine ⟨fun huS ↦ ?_, fun ⟨_, _, huS, _⟩ ↦ huS⟩
    obtain ⟨x, hxt, huBx⟩ := mem_iUnion₂.1 (ht (subset_closure huS))
    exact ⟨x, hxt, huS, huBx⟩
  rw [hS_eq]
  exact Real.OMinimalStructure.IsDefinable.biUnion_finset t fun x _ ↦ hr_def x

end BoundedDefinableBridge

namespace Subanalytic

section ConverseCircleHelpers

private def circlePos : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = p.2 ∧ 0 < p.2}

private lemma isBounded_circlePos : Bornology.IsBounded circlePos := by
  refine isBounded_iff_forall_norm_le.2 ⟨1, fun p hp ↦ ?_⟩
  rcases hp with ⟨heq, hpos⟩
  have hp2_le : p.2 ≤ 1 := by nlinarith [sq_nonneg p.1]
  have hp1_sq : p.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.2]
  have hp1_abs : |p.1| ≤ 1 := abs_le.2 ⟨by nlinarith [hp1_sq], by nlinarith [hp1_sq]⟩
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos]
  exact max_le hp1_abs hp2_le

private lemma isSemianalytic_circlePos : IsSemianalytic circlePos := by
  have h1 : AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2 - p.2) univ :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticOnNhd univ).pow 2).add
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticOnNhd univ).pow 2) |>.sub
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticOnNhd univ)
  have h2 : AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ p.2) univ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticOnNhd univ
  have heq : circlePos =
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 - p.2 = 0} ∩ {p : ℝ × ℝ | 0 < p.2} := by
    ext p; simp [circlePos, sub_eq_zero]
  rw [heq]
  exact h1.isSemianalytic_setOf_eq_zero.inter h2.isSemianalytic_setOf_pos

private noncomputable def encodePt (t : ℝ) : ℝ × ℝ :=
  (t / (1 + t ^ 2), 1 / (1 + t ^ 2))

private noncomputable def decodePt (p : ℝ × ℝ) : ℝ :=
  p.1 / p.2

private noncomputable def encodeVec {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : ℝ × ℝ :=
  encodePt (x i)

private noncomputable def decodeVec {N : ℕ} (w : Fin N → ℝ × ℝ) (i : Fin N) : ℝ :=
  decodePt (w i)

private def circleCube (N : ℕ) : Set (Fin N → ℝ × ℝ) :=
  {w : Fin N → ℝ × ℝ | ∀ i, w i ∈ circlePos}

private lemma encodePt_mem_circlePos (t : ℝ) : encodePt t ∈ circlePos := by
  have hd : 0 < 1 + t ^ 2 := by positivity
  refine ⟨?_, div_pos one_pos hd⟩
  dsimp [encodePt]
  field_simp [hd.ne']
  ring

private lemma decodePt_encodePt (t : ℝ) : decodePt (encodePt t) = t := by
  have hd : 0 < 1 + t ^ 2 := by positivity
  dsimp [decodePt, encodePt]
  field_simp [hd.ne']

private lemma encodePt_eq_mul_snd (t : ℝ) :
    (encodePt t).1 = t * (encodePt t).2 := by
  have h := decodePt_encodePt t
  have hp : (encodePt t).2 ≠ 0 := (encodePt_mem_circlePos t).2.ne'
  dsimp [decodePt] at h
  exact (div_eq_iff hp).1 h

private lemma encodeVec_mem_circleCube {N : ℕ} (x : Fin N → ℝ) :
    encodeVec x ∈ circleCube N := fun i ↦ encodePt_mem_circlePos (x i)

private lemma decodeVec_encodeVec {N : ℕ} (x : Fin N → ℝ) :
    decodeVec (encodeVec x) = x := funext fun i ↦ decodePt_encodePt (x i)

private lemma analyticOnNhd_encodePt : AnalyticOnNhd ℝ encodePt univ := by
  have hden : AnalyticOnNhd ℝ (fun t : ℝ ↦ 1 + t ^ 2) univ :=
    analyticOnNhd_const.add (analyticOnNhd_id.pow 2)
  have hne : ∀ t ∈ (univ : Set ℝ), 1 + t ^ 2 ≠ 0 := fun t _ ↦ by positivity
  exact (analyticOnNhd_id.div hden hne).prod (analyticOnNhd_const.div hden hne)

private lemma analyticOnNhd_encodeVec (N : ℕ) :
    AnalyticOnNhd ℝ (encodeVec : (Fin N → ℝ) → (Fin N → ℝ × ℝ)) univ := fun x _ ↦
  AnalyticAt.pi fun i ↦
    (analyticOnNhd_encodePt (x i) (mem_univ _)).fun_comp_of_eq
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).analyticAt x) rfl

private lemma isBounded_circleCube (N : ℕ) : Bornology.IsBounded (circleCube N) := by
  refine isBounded_iff_forall_norm_le.2 ⟨1, fun w hw ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rcases hw i with ⟨heq, hpos⟩
  have hp2_le : (w i).2 ≤ 1 := by nlinarith [sq_nonneg (w i).1]
  have hp1_sq : (w i).1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (w i).2]
  have hp1_abs : |(w i).1| ≤ 1 := abs_le.2 ⟨by nlinarith [hp1_sq], by nlinarith [hp1_sq]⟩
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos]
  exact max_le hp1_abs hp2_le

private lemma isSemianalytic_circleCube (N : ℕ) : IsSemianalytic (circleCube N) := by
  have heq : circleCube N =
      ⋂ i : Fin N,
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ : Fin N ↦ ℝ × ℝ) i) ⁻¹'
          circlePos := by
    ext w; simp [circleCube]
  rw [heq]
  exact IsSemianalytic.iInter fun i ↦
    isSemianalytic_circlePos.preimage
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin N)
        (φ := fun _ : Fin N ↦ ℝ × ℝ) i).analyticOnNhd univ)

private lemma analyticAt_decodeVec {N : ℕ} {w : Fin N → ℝ × ℝ}
    (hw : ∀ i, 0 < (w i).2) : AnalyticAt ℝ (decodeVec : (Fin N → ℝ × ℝ) → (Fin N → ℝ)) w := by
  refine AnalyticAt.pi fun i ↦ ?_
  have hproj :
      AnalyticAt ℝ (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N)
        (φ := fun _ : Fin N ↦ ℝ × ℝ) i) w :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N)
      (φ := fun _ : Fin N ↦ ℝ × ℝ) i).analyticAt w
  exact (analyticAt_fst.comp hproj).div (analyticAt_snd.comp hproj) (hw i).ne'

private def circleTermGraph {N : ℕ} (g : (Fin N → ℝ) → ℝ) :
    Set ((Fin N → ℝ × ℝ) × (ℝ × ℝ)) :=
  {p | p.1 ∈ circleCube N ∧ p.2 ∈ circlePos ∧ p.2.1 = g (decodeVec p.1) * p.2.2}

private lemma isSubanalytic_circleTermGraph_of_isTermFun {N : ℕ} {g : (Fin N → ℝ) → ℝ}
    (hg : FirstOrder.Language.IsTermFun Real.restrictedAnalyticFamily g) :
    IsSubanalytic (circleTermGraph g) := by
  induction hg with
  | proj i =>
    have hfun : AnalyticOnNhd ℝ
        (fun p : (Fin N → ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.1 * (p.1 i).2 - (p.1 i).1 * p.2.2) univ := by
      have hp1 : AnalyticOnNhd ℝ (fun p : (Fin N → ℝ × ℝ) × (ℝ × ℝ) ↦ p.1 i) univ :=
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ : Fin N ↦ ℝ × ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (Fin N → ℝ × ℝ) (ℝ × ℝ))).analyticOnNhd univ
      have hp2 : AnalyticOnNhd ℝ (fun p : (Fin N → ℝ × ℝ) × (ℝ × ℝ) ↦ p.2) univ :=
        (ContinuousLinearMap.snd ℝ (Fin N → ℝ × ℝ) (ℝ × ℝ)).analyticOnNhd univ
      exact ((analyticOnNhd_fst.comp hp2 (mapsTo_univ _ _)).mul
        (analyticOnNhd_snd.comp hp1 (mapsTo_univ _ _))).sub
        ((analyticOnNhd_fst.comp hp1 (mapsTo_univ _ _)).mul
          (analyticOnNhd_snd.comp hp2 (mapsTo_univ _ _)))
    have heq : circleTermGraph (fun x : Fin N → ℝ ↦ x i) =
        (circleCube N ×ˢ circlePos) ∩
          {p : (Fin N → ℝ × ℝ) × (ℝ × ℝ) | p.2.1 * (p.1 i).2 - (p.1 i).1 * p.2.2 = 0} := by
      ext ⟨w, u⟩
      simp only [circleTermGraph, mem_ofPred_eq, mem_inter_iff, mem_prod, sub_eq_zero]
      rw [and_assoc]
      refine and_congr_right fun hw ↦ and_congr_right fun _ ↦ ?_
      have hwi : 0 < (w i).2 := (hw i).2
      dsimp [decodeVec, decodePt]
      rw [div_mul_eq_mul_div, eq_div_iff hwi.ne']
    rw [heq]
    exact IsSubanalytic.of_isSemianalytic
      (((isSemianalytic_circleCube N).prod isSemianalytic_circlePos).inter
        hfun.isSemianalytic_setOf_eq_zero)
  | const r =>
    have hfun : AnalyticOnNhd ℝ
        (fun p : (Fin N → ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.1 - r * p.2.2) univ := by
      have hp2 : AnalyticOnNhd ℝ (fun p : (Fin N → ℝ × ℝ) × (ℝ × ℝ) ↦ p.2) univ :=
        (ContinuousLinearMap.snd ℝ (Fin N → ℝ × ℝ) (ℝ × ℝ)).analyticOnNhd univ
      exact (analyticOnNhd_fst.comp hp2 (mapsTo_univ _ _)).sub
        (analyticOnNhd_const.mul (analyticOnNhd_snd.comp hp2 (mapsTo_univ _ _)))
    have heq : circleTermGraph (fun _ : Fin N → ℝ ↦ r) =
        (circleCube N ×ˢ circlePos) ∩
          {p : (Fin N → ℝ × ℝ) × (ℝ × ℝ) | p.2.1 - r * p.2.2 = 0} := by
      ext ⟨w, u⟩; simp [circleTermGraph, sub_eq_zero, and_assoc]
    rw [heq]
    exact IsSubanalytic.of_isSemianalytic
      (((isSemianalytic_circleCube N).prod isSemianalytic_circlePos).inter
        hfun.isSemianalytic_setOf_eq_zero)
  | @add g₁ g₂ _ _ ih₁ ih₂ =>
    let lift : Set (((Fin N → ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
      {q | (q.1.1, q.2.1) ∈ circleTermGraph g₁ ∧ (q.1.1, q.2.2) ∈ circleTermGraph g₂ ∧
        q.1.2 ∈ circlePos ∧
        q.1.2.1 * (q.2.1.2 * q.2.2.2) - (q.2.1.1 * q.2.2.2 + q.2.2.1 * q.2.1.2) * q.1.2.2 = 0}
    let fstL : (((Fin N → ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) →L[ℝ]
        ((Fin N → ℝ × ℝ) × (ℝ × ℝ)) :=
      ((ContinuousLinearMap.fst ℝ (Fin N → ℝ × ℝ) (ℝ × ℝ)).comp
        (ContinuousLinearMap.fst ℝ _ _)).prod
        ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ _ _))
    let sndL : (((Fin N → ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) →L[ℝ]
        ((Fin N → ℝ × ℝ) × (ℝ × ℝ)) :=
      ((ContinuousLinearMap.fst ℝ (Fin N → ℝ × ℝ) (ℝ × ℝ)).comp
        (ContinuousLinearMap.fst ℝ _ _)).prod
        ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ _ _))
    let uL : (((Fin N → ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) →L[ℝ] (ℝ × ℝ) :=
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ × ℝ) (ℝ × ℝ)).comp
        (ContinuousLinearMap.fst ℝ _ _)
    let q0 : (((Fin N → ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp uL
    let q1 : (((Fin N → ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp uL
    let u10 : (((Fin N → ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ _))
    let u11 : (((Fin N → ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ _))
    let u20 : (((Fin N → ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ _))
    let u21 : (((Fin N → ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ _))
    have hpoly : AnalyticOnNhd ℝ
        (fun q : ((Fin N → ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦
          q0 q * (u11 q * u21 q) - (u10 q * u21 q + u20 q * u11 q) * q1 q) univ :=
      ((q0.analyticOnNhd univ).mul ((u11.analyticOnNhd univ).mul (u21.analyticOnNhd univ))).sub
        ((((u10.analyticOnNhd univ).mul (u21.analyticOnNhd univ)).add
          ((u20.analyticOnNhd univ).mul (u11.analyticOnNhd univ))).mul (q1.analyticOnNhd univ))
    have hlift_sub : IsSubanalytic lift := by
      have heq : lift =
          (fstL ⁻¹' circleTermGraph g₁) ∩ (sndL ⁻¹' circleTermGraph g₂) ∩
            (uL ⁻¹' circlePos) ∩
            {q | q0 q * (u11 q * u21 q) - (u10 q * u21 q + u20 q * u11 q) * q1 q = 0} := by
        ext q; simp [lift, fstL, sndL, uL, q0, q1, u10, u11, u20, u21, and_assoc]
      rw [heq]
      exact (((ih₁.preimage (fstL.analyticOnNhd univ)).inter
        (ih₂.preimage (sndL.analyticOnNhd univ))).inter
        ((IsSubanalytic.of_isSemianalytic isSemianalytic_circlePos).preimage
          (uL.analyticOnNhd univ))).inter
        (IsSubanalytic.of_isSemianalytic hpoly.isSemianalytic_setOf_eq_zero)
    have hlift_bdd : Bornology.IsBounded (Prod.snd '' lift) := by
      refine (isBounded_circlePos.prod isBounded_circlePos).subset ?_
      rintro ⟨u₁, u₂⟩ ⟨⟨⟨w, u⟩, ⟨u₁', u₂'⟩⟩, hq, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hq.1.2.1, hq.2.1.2.1⟩
    have hproj : Prod.fst '' lift = circleTermGraph (fun x ↦ g₁ x + g₂ x) := by
      ext ⟨w, u⟩
      simp only [mem_image, lift, circleTermGraph, mem_ofPred_eq, sub_eq_zero]
      constructor
      · rintro ⟨⟨⟨w', u'⟩, ⟨u₁, u₂⟩⟩, ⟨⟨hw, hu1, hu1eq⟩, ⟨_, hu2, hu2eq⟩, hu, heq⟩, hpeq⟩
        dsimp only at hw hu1 hu1eq hu2 hu2eq hu heq hpeq
        obtain ⟨hw_eq, hu_eq⟩ := Prod.mk.inj hpeq
        subst w' u'
        refine ⟨hw, hu, ?_⟩
        have hpos : u₁.2 * u₂.2 ≠ 0 := (mul_pos hu1.2 hu2.2).ne'
        apply mul_right_cancel₀ hpos
        calc u.1 * (u₁.2 * u₂.2)
            = (u₁.1 * u₂.2 + u₂.1 * u₁.2) * u.2 := heq
          _ = (g₁ (decodeVec w) * u₁.2 * u₂.2 + g₂ (decodeVec w) * u₂.2 * u₁.2) * u.2 := by
              rw [hu1eq, hu2eq]
          _ = (g₁ (decodeVec w) + g₂ (decodeVec w)) * u.2 * (u₁.2 * u₂.2) := by ring
      · rintro ⟨hw, hu, heq⟩
        refine ⟨((w, u), (encodePt (g₁ (decodeVec w)), encodePt (g₂ (decodeVec w)))),
          ⟨⟨hw, encodePt_mem_circlePos _, encodePt_eq_mul_snd _⟩,
          ⟨hw, encodePt_mem_circlePos _, encodePt_eq_mul_snd _⟩, hu, ?_⟩, rfl⟩
        rw [encodePt_eq_mul_snd, encodePt_eq_mul_snd, heq]; ring
    exact hproj ▸ hlift_sub.fst_image_of_isBounded_snd hlift_bdd
  | @mul g₁ g₂ _ _ ih₁ ih₂ =>
    let lift : Set (((Fin N → ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
      {q | (q.1.1, q.2.1) ∈ circleTermGraph g₁ ∧ (q.1.1, q.2.2) ∈ circleTermGraph g₂ ∧
        q.1.2 ∈ circlePos ∧
        q.1.2.1 * (q.2.1.2 * q.2.2.2) - (q.2.1.1 * q.2.2.1) * q.1.2.2 = 0}
    let fstL : (((Fin N → ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) →L[ℝ]
        ((Fin N → ℝ × ℝ) × (ℝ × ℝ)) :=
      ((ContinuousLinearMap.fst ℝ (Fin N → ℝ × ℝ) (ℝ × ℝ)).comp
        (ContinuousLinearMap.fst ℝ _ _)).prod
        ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ _ _))
    let sndL : (((Fin N → ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) →L[ℝ]
        ((Fin N → ℝ × ℝ) × (ℝ × ℝ)) :=
      ((ContinuousLinearMap.fst ℝ (Fin N → ℝ × ℝ) (ℝ × ℝ)).comp
        (ContinuousLinearMap.fst ℝ _ _)).prod
        ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ _ _))
    let uL : (((Fin N → ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) →L[ℝ] (ℝ × ℝ) :=
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ × ℝ) (ℝ × ℝ)).comp
        (ContinuousLinearMap.fst ℝ _ _)
    let q0 : (((Fin N → ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp uL
    let q1 : (((Fin N → ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp uL
    let u10 : (((Fin N → ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ _))
    let u11 : (((Fin N → ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ _))
    let u20 : (((Fin N → ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ _))
    let u21 : (((Fin N → ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ _))
    have hpoly : AnalyticOnNhd ℝ
        (fun q : ((Fin N → ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦
          q0 q * (u11 q * u21 q) - (u10 q * u20 q) * q1 q) univ :=
      ((q0.analyticOnNhd univ).mul ((u11.analyticOnNhd univ).mul (u21.analyticOnNhd univ))).sub
        (((u10.analyticOnNhd univ).mul (u20.analyticOnNhd univ)).mul (q1.analyticOnNhd univ))
    have hlift_sub : IsSubanalytic lift := by
      have heq : lift =
          (fstL ⁻¹' circleTermGraph g₁) ∩ (sndL ⁻¹' circleTermGraph g₂) ∩
            (uL ⁻¹' circlePos) ∩
            {q | q0 q * (u11 q * u21 q) - (u10 q * u20 q) * q1 q = 0} := by
        ext q; simp [lift, fstL, sndL, uL, q0, q1, u10, u11, u20, u21, and_assoc]
      rw [heq]
      exact (((ih₁.preimage (fstL.analyticOnNhd univ)).inter
        (ih₂.preimage (sndL.analyticOnNhd univ))).inter
        ((IsSubanalytic.of_isSemianalytic isSemianalytic_circlePos).preimage
          (uL.analyticOnNhd univ))).inter
        (IsSubanalytic.of_isSemianalytic hpoly.isSemianalytic_setOf_eq_zero)
    have hlift_bdd : Bornology.IsBounded (Prod.snd '' lift) := by
      refine (isBounded_circlePos.prod isBounded_circlePos).subset ?_
      rintro ⟨u₁, u₂⟩ ⟨⟨⟨w, u⟩, ⟨u₁', u₂'⟩⟩, hq, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hq.1.2.1, hq.2.1.2.1⟩
    have hproj : Prod.fst '' lift = circleTermGraph (fun x ↦ g₁ x * g₂ x) := by
      ext ⟨w, u⟩
      simp only [mem_image, lift, circleTermGraph, mem_ofPred_eq, sub_eq_zero]
      constructor
      · rintro ⟨⟨⟨w', u'⟩, ⟨u₁, u₂⟩⟩, ⟨⟨hw, hu1, hu1eq⟩, ⟨_, hu2, hu2eq⟩, hu, heq⟩, hpeq⟩
        dsimp only at hw hu1 hu1eq hu2 hu2eq hu heq hpeq
        obtain ⟨hw_eq, hu_eq⟩ := Prod.mk.inj hpeq
        subst w' u'
        refine ⟨hw, hu, ?_⟩
        have hpos : u₁.2 * u₂.2 ≠ 0 := (mul_pos hu1.2 hu2.2).ne'
        apply mul_right_cancel₀ hpos
        calc u.1 * (u₁.2 * u₂.2) = (u₁.1 * u₂.1) * u.2 := heq
          _ = (g₁ (decodeVec w) * u₁.2 * (g₂ (decodeVec w) * u₂.2)) * u.2 := by rw [hu1eq, hu2eq]
          _ = (g₁ (decodeVec w) * g₂ (decodeVec w)) * u.2 * (u₁.2 * u₂.2) := by ring
      · rintro ⟨hw, hu, heq⟩
        refine ⟨((w, u), (encodePt (g₁ (decodeVec w)), encodePt (g₂ (decodeVec w)))),
          ⟨⟨hw, encodePt_mem_circlePos _, encodePt_eq_mul_snd _⟩,
          ⟨hw, encodePt_mem_circlePos _, encodePt_eq_mul_snd _⟩, hu, ?_⟩, rfl⟩
        rw [encodePt_eq_mul_snd, encodePt_eq_mul_snd, heq]; ring
    exact hproj ▸ hlift_sub.fst_image_of_isBounded_snd hlift_bdd
  | @apply k f hf gs _ ih =>
    obtain ⟨F, hF_an, rfl⟩ := hf
    let K_cube : Set (Fin k → ℝ × ℝ) :=
      {v | v ∈ circleCube k ∧ ∀ j : Fin k, 1 / 2 ≤ (v j).2 ∧ -(v j).2 ≤ (v j).1 ∧
        (v j).1 ≤ (v j).2}
    have hK_closed : IsClosed K_cube := by
      have heq : K_cube = ⋂ j : Fin k,
          {v : Fin k → ℝ × ℝ | (v j).1 ^ 2 + (v j).2 ^ 2 - (v j).2 = 0} ∩
          {v | 1 / 2 ≤ (v j).2} ∩ {v | -(v j).2 ≤ (v j).1} ∩ {v | (v j).1 ≤ (v j).2} := by
        ext v
        simp only [K_cube, circleCube, circlePos, mem_ofPred_eq, mem_iInter, mem_inter_iff,
          sub_eq_zero]
        constructor
        · rintro ⟨hc, hbd⟩ j
          exact ⟨⟨⟨(hc j).1, (hbd j).1⟩, (hbd j).2.1⟩, (hbd j).2.2⟩
        · intro h
          refine ⟨fun j ↦ ⟨(h j).1.1.1, by linarith [(h j).1.1.2]⟩,
            fun j ↦ ⟨(h j).1.1.2, (h j).1.2, (h j).2⟩⟩
      rw [heq]
      refine isClosed_iInter fun j ↦ (((isClosed_eq ?_ continuous_const).inter
        (isClosed_le continuous_const ?_)).inter (isClosed_le ?_ ?_)).inter
        (isClosed_le ?_ ?_)
      · exact (((continuous_fst.comp (continuous_apply j)).pow 2).add
          ((continuous_snd.comp (continuous_apply j)).pow 2)).sub
          (continuous_snd.comp (continuous_apply j))
      · exact continuous_snd.comp (continuous_apply j)
      · exact (continuous_snd.comp (continuous_apply j)).neg
      · exact continuous_fst.comp (continuous_apply j)
      · exact continuous_fst.comp (continuous_apply j)
      · exact continuous_snd.comp (continuous_apply j)
    have hK_semi : IsSemianalytic K_cube := by
      have heq : K_cube = circleCube k ∩ ⋂ j : Fin k,
          ({v : Fin k → ℝ × ℝ | 0 < 1 / 2 - (v j).2}ᶜ ∩
           {v : Fin k → ℝ × ℝ | 0 < -(v j).2 - (v j).1}ᶜ ∩
           {v : Fin k → ℝ × ℝ | 0 < (v j).1 - (v j).2}ᶜ) := by
        ext v
        simp only [K_cube, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, not_lt,
          sub_nonpos]
        refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
      rw [heq]
      refine (isSemianalytic_circleCube k).inter (IsSemianalytic.iInter fun j ↦ ?_)
      have hpj : AnalyticOnNhd ℝ
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin k) (φ := fun _ : Fin k ↦ ℝ × ℝ) j) univ :=
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin k)
          (φ := fun _ : Fin k ↦ ℝ × ℝ) j).analyticOnNhd univ
      have hfst : AnalyticOnNhd ℝ (fun v : Fin k → ℝ × ℝ ↦ (v j).1) univ :=
        analyticOnNhd_fst.comp hpj (mapsTo_univ _ _)
      have hsnd : AnalyticOnNhd ℝ (fun v : Fin k → ℝ × ℝ ↦ (v j).2) univ :=
        analyticOnNhd_snd.comp hpj (mapsTo_univ _ _)
      exact (((analyticOnNhd_const.sub hsnd).isSemianalytic_setOf_pos.compl).inter
        ((hsnd.neg.sub hfst).isSemianalytic_setOf_pos.compl)).inter
        ((hfst.sub hsnd).isSemianalytic_setOf_pos.compl)
    have hK_iff : ∀ v ∈ circleCube k, v ∈ K_cube ↔ decodeVec v ∈ Real.unitCube k := by
      intro v hv
      rw [Real.mem_unitCube_iff]
      refine ⟨fun hvK j ↦ ?_, fun huc ↦ ⟨hv, fun j ↦ ?_⟩⟩
      · have hpos : 0 < (v j).2 := (hv j).2
        have hj := hvK.2 j
        dsimp [decodeVec, decodePt]
        rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
        exact ⟨by linarith, by linarith⟩
      · have hpos : 0 < (v j).2 := (hv j).2
        have hcirc := (hv j).1
        have hj := huc j
        dsimp [decodeVec, decodePt] at hj
        rw [le_div_iff₀ hpos, div_le_iff₀ hpos] at hj
        have h1 : -(v j).2 ≤ (v j).1 := by linarith
        have h2 : (v j).1 ≤ (v j).2 := by linarith
        have hsq : (v j).1 ^ 2 ≤ (v j).2 ^ 2 := by nlinarith
        have hle : (v j).2 ≤ 2 * (v j).2 ^ 2 := by linarith
        have hhalf : 1 / 2 ≤ (v j).2 := by nlinarith [hle]
        exact ⟨hhalf, h1, h2⟩
    let U_open : Set (Fin k → ℝ × ℝ) :=
      {v | (∀ j, 0 < (v j).2) ∧ AnalyticAt ℝ F (decodeVec v)}
    have hK_sub_U : K_cube ⊆ U_open := fun v hvK ↦
      ⟨fun j ↦ (hvK.1 j).2, hF_an _ ((hK_iff v hvK.1).1 hvK)⟩
    have hF_dec_an : AnalyticOnNhd ℝ (fun p : (Fin k → ℝ × ℝ) × (ℝ × ℝ) ↦
        p.2.1 - F (decodeVec p.1) * p.2.2) (U_open ×ˢ univ) := by
      rintro ⟨v, u⟩ ⟨hvU, _⟩
      have hdec : AnalyticAt ℝ (fun p : (Fin k → ℝ × ℝ) × (ℝ × ℝ) ↦ decodeVec p.1) (v, u) :=
        (analyticAt_decodeVec hvU.1).comp
          ((ContinuousLinearMap.fst ℝ (Fin k → ℝ × ℝ) (ℝ × ℝ)).analyticAt (v, u))
      have hFcomp :
          AnalyticAt ℝ (fun p : (Fin k → ℝ × ℝ) × (ℝ × ℝ) ↦ F (decodeVec p.1)) (v, u) :=
        hvU.2.fun_comp_of_eq hdec rfl
      have hu1 : AnalyticAt ℝ (fun p : (Fin k → ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.1) (v, u) :=
        analyticAt_fst.comp
          ((ContinuousLinearMap.snd ℝ (Fin k → ℝ × ℝ) (ℝ × ℝ)).analyticAt (v, u))
      have hu2 : AnalyticAt ℝ (fun p : (Fin k → ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.2) (v, u) :=
        analyticAt_snd.comp
          ((ContinuousLinearMap.snd ℝ (Fin k → ℝ × ℝ) (ℝ × ℝ)).analyticAt (v, u))
      exact hu1.sub (hFcomp.mul hu2)
    let Γ_in : Set ((Fin k → ℝ × ℝ) × (ℝ × ℝ)) :=
      {p | p.1 ∈ K_cube ∧ p.2 ∈ circlePos ∧ p.2.1 = F (decodeVec p.1) * p.2.2}
    have hΓ_in_semi : IsSemianalytic Γ_in := isSemianalytic_iff.2 fun ⟨v, u⟩ ↦ by
      by_cases hvU : v ∈ U_open
      · have hz : SemianalyticAt
            {p : (Fin k → ℝ × ℝ) × (ℝ × ℝ) | p.2.1 - F (decodeVec p.1) * p.2.2 = 0} (v, u) :=
          (hF_dec_an (v, u) ⟨hvU, mem_univ u⟩).semianalyticAt_setOf_eq_zero
        have hKprod : SemianalyticAt (K_cube ×ˢ circlePos) (v, u) :=
          (hK_semi.prod isSemianalytic_circlePos).semianalyticAt (v, u)
        have heq : Γ_in = (K_cube ×ˢ circlePos) ∩
            {p : (Fin k → ℝ × ℝ) × (ℝ × ℝ) | p.2.1 - F (decodeVec p.1) * p.2.2 = 0} := by
          ext p; simp [Γ_in, sub_eq_zero, and_assoc]
        exact heq ▸ hKprod.inter hz
      · have hnot : (K_cubeᶜ ×ˢ (univ : Set (ℝ × ℝ))) ∈ 𝓝 (v, u) :=
          prod_mem_nhds (hK_closed.isOpen_compl.mem_nhds fun hvK ↦ hvU (hK_sub_U hvK)) univ_mem
        refine semianalyticAt_empty.congr ?_
        filter_upwards [hnot] with ⟨v', u'⟩ ⟨hv', _⟩
        simp only [mem_empty_iff_false, false_iff, Γ_in, mem_ofPred_eq, not_and]
        exact fun h _ _ ↦ hv' h
    let Γ_out : Set ((Fin k → ℝ × ℝ) × (ℝ × ℝ)) :=
      {p | p.1 ∈ circleCube k \ K_cube ∧ p.2 ∈ circlePos ∧ p.2.1 = 0}
    have hΓ_out_semi : IsSemianalytic Γ_out := by
      have heq : Γ_out = ((circleCube k \ K_cube) ×ˢ circlePos) ∩
          {p : (Fin k → ℝ × ℝ) × (ℝ × ℝ) | p.2.1 = 0} := by
        ext p; simp [Γ_out, and_assoc]
      rw [heq]
      exact (((isSemianalytic_circleCube k).sdiff hK_semi).prod isSemianalytic_circlePos).inter
        ((analyticOnNhd_fst.comp
          ((ContinuousLinearMap.snd ℝ (Fin k → ℝ × ℝ) (ℝ × ℝ)).analyticOnNhd univ)
          (mapsTo_univ _ _)).isSemianalytic_setOf_eq_zero)
    let Γ_f : Set ((Fin k → ℝ × ℝ) × (ℝ × ℝ)) := Γ_in ∪ Γ_out
    have hΓ_f_sub : IsSubanalytic Γ_f :=
      IsSubanalytic.of_isSemianalytic (hΓ_in_semi.union hΓ_out_semi)
    have hΓ_f_iff : ∀ p : (Fin k → ℝ × ℝ) × (ℝ × ℝ), p ∈ Γ_f ↔
        p.1 ∈ circleCube k ∧ p.2 ∈ circlePos ∧
          p.2.1 = (Real.unitCube k).indicator F (decodeVec p.1) * p.2.2 := by
      intro ⟨v, u⟩
      constructor
      · rintro (⟨hvK, hu, heq⟩ | ⟨⟨hvC, hvK⟩, hu, heq⟩)
        · refine ⟨hvK.1, hu, ?_⟩
          rw [Set.indicator_of_mem ((hK_iff v hvK.1).1 hvK), heq]
        · refine ⟨hvC, hu, ?_⟩
          rw [Set.indicator_of_notMem ((hK_iff v hvC).not.1 hvK), zero_mul, heq]
      · rintro ⟨hvC, hu, heq⟩
        by_cases hvK : v ∈ K_cube
        · left
          refine ⟨hvK, hu, ?_⟩
          rwa [Set.indicator_of_mem ((hK_iff v hvC).1 hvK)] at heq
        · right
          refine ⟨⟨hvC, hvK⟩, hu, ?_⟩
          rwa [Set.indicator_of_notMem ((hK_iff v hvC).not.1 hvK), zero_mul] at heq
    let lift : Set (((Fin N → ℝ × ℝ) × (ℝ × ℝ)) × (Fin k → ℝ × ℝ)) :=
      {q | q.1.1 ∈ circleCube N ∧
        (∀ j : Fin k, (q.1.1, q.2 j) ∈ circleTermGraph (gs j)) ∧ (q.2, q.1.2) ∈ Γ_f}
    let wL : (((Fin N → ℝ × ℝ) × (ℝ × ℝ)) × (Fin k → ℝ × ℝ)) →L[ℝ] (Fin N → ℝ × ℝ) :=
      (ContinuousLinearMap.fst ℝ (Fin N → ℝ × ℝ) (ℝ × ℝ)).comp
        (ContinuousLinearMap.fst ℝ _ _)
    let stepL (j : Fin k) : (((Fin N → ℝ × ℝ) × (ℝ × ℝ)) × (Fin k → ℝ × ℝ)) →L[ℝ]
        ((Fin N → ℝ × ℝ) × (ℝ × ℝ)) :=
      wL.prod ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin k)
        (φ := fun _ : Fin k ↦ ℝ × ℝ) j).comp (ContinuousLinearMap.snd ℝ _ _))
    let fL : (((Fin N → ℝ × ℝ) × (ℝ × ℝ)) × (Fin k → ℝ × ℝ)) →L[ℝ]
        ((Fin k → ℝ × ℝ) × (ℝ × ℝ)) :=
      (ContinuousLinearMap.snd ℝ _ _).prod
        ((ContinuousLinearMap.snd ℝ (Fin N → ℝ × ℝ) (ℝ × ℝ)).comp
          (ContinuousLinearMap.fst ℝ _ _))
    have hlift_sub : IsSubanalytic lift := by
      have heq : lift =
          (wL ⁻¹' circleCube N) ∩ (⋂ j : Fin k, stepL j ⁻¹' circleTermGraph (gs j)) ∩
            (fL ⁻¹' Γ_f) := by
        ext q; simp [lift, wL, stepL, fL, and_assoc]
      rw [heq]
      exact (((IsSubanalytic.of_isSemianalytic (isSemianalytic_circleCube N)).preimage
        (wL.analyticOnNhd univ)).inter
        (IsSubanalytic.iInter fun j ↦ (ih j).preimage ((stepL j).analyticOnNhd univ))).inter
        (hΓ_f_sub.preimage (fL.analyticOnNhd univ))
    have hlift_bdd : Bornology.IsBounded (Prod.snd '' lift) := by
      refine (isBounded_circleCube k).subset ?_
      rintro v ⟨⟨⟨w, u⟩, v'⟩, hq, rfl⟩
      exact ((hΓ_f_iff (v', u)).1 hq.2.2).1
    have hproj : Prod.fst '' lift =
        circleTermGraph (fun x ↦ (Real.unitCube k).indicator F (fun j ↦ gs j x)) := by
      ext ⟨w, u⟩
      simp only [mem_image, lift, circleTermGraph, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨⟨w', u'⟩, v⟩, ⟨hwC, hgs_v, hΓ⟩, hpeq⟩
        dsimp only at hwC hgs_v hΓ hpeq
        obtain ⟨hw_eq, hu_eq⟩ := Prod.mk.inj hpeq
        subst w' u'
        obtain ⟨_, hu, heq⟩ := (hΓ_f_iff (v, u)).1 hΓ
        refine ⟨hwC, hu, ?_⟩
        have hdec : decodeVec v = fun j ↦ gs j (decodeVec w) := by
          ext j
          obtain ⟨_, hvj, hvjeq⟩ := hgs_v j
          dsimp [decodeVec, decodePt]
          exact (div_eq_iff hvj.2.ne').2 hvjeq
        rwa [← hdec]
      · rintro ⟨hwC, hu, heq⟩
        refine ⟨((w, u), fun j ↦ encodePt (gs j (decodeVec w))), ⟨hwC,
          fun j ↦ ⟨hwC, encodePt_mem_circlePos _, encodePt_eq_mul_snd _⟩,
          (hΓ_f_iff (_, u)).2 ⟨fun j ↦ encodePt_mem_circlePos _, hu, ?_⟩⟩, rfl⟩
        have hdec : decodeVec (fun j ↦ encodePt (gs j (decodeVec w))) =
            fun j ↦ gs j (decodeVec w) := by
          ext j; exact decodePt_encodePt _
        rwa [hdec]
    exact hproj ▸ hlift_sub.fst_image_of_isBounded_snd hlift_bdd

private lemma isSubanalytic_circle_of_isQFDefinableIn {M : ℕ} {B : Set (Fin M → ℝ)}
    (hB : FirstOrder.Language.IsQFDefinableIn Real.restrictedAnalyticFamily B) :
    IsSubanalytic {w : Fin M → ℝ × ℝ | w ∈ circleCube M ∧ decodeVec w ∈ B} ∧
      IsSubanalytic {w : Fin M → ℝ × ℝ | w ∈ circleCube M ∧ decodeVec w ∈ Bᶜ} := by
  induction hB with
  | @sublevel f g hf hg =>
    let fstL : ((Fin M → ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) →L[ℝ]
        ((Fin M → ℝ × ℝ) × (ℝ × ℝ)) :=
      (ContinuousLinearMap.fst ℝ _ _).prod
        ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ _))
    let sndL : ((Fin M → ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) →L[ℝ]
        ((Fin M → ℝ × ℝ) × (ℝ × ℝ)) :=
      (ContinuousLinearMap.fst ℝ _ _).prod
        ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ _))
    let u10 : ((Fin M → ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ _))
    let u11 : ((Fin M → ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ _))
    let u20 : ((Fin M → ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ _))
    let u21 : ((Fin M → ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ _))
    have hdiff_an : AnalyticOnNhd ℝ
        (fun q : (Fin M → ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦
          u10 q * u21 q - u20 q * u11 q) univ :=
      ((u10.analyticOnNhd univ).mul (u21.analyticOnNhd univ)).sub
        ((u20.analyticOnNhd univ).mul (u11.analyticOnNhd univ))
    have hbase : IsSubanalytic {q : (Fin M → ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) |
        (q.1, q.2.1) ∈ circleTermGraph f ∧ (q.1, q.2.2) ∈ circleTermGraph g} :=
      ((isSubanalytic_circleTermGraph_of_isTermFun hf).preimage (fstL.analyticOnNhd univ)).inter
        ((isSubanalytic_circleTermGraph_of_isTermFun hg).preimage (sndL.analyticOnNhd univ))
    let liftLe : Set ((Fin M → ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
      {q | (q.1, q.2.1) ∈ circleTermGraph f ∧ (q.1, q.2.2) ∈ circleTermGraph g ∧
        u10 q * u21 q - u20 q * u11 q ≤ 0}
    let liftGt : Set ((Fin M → ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
      {q | (q.1, q.2.1) ∈ circleTermGraph f ∧ (q.1, q.2.2) ∈ circleTermGraph g ∧
        0 < u10 q * u21 q - u20 q * u11 q}
    have hle_sub : IsSubanalytic liftLe := by
      have heq : liftLe = {q | (q.1, q.2.1) ∈ circleTermGraph f ∧
          (q.1, q.2.2) ∈ circleTermGraph g} ∩
          {q | 0 < u10 q * u21 q - u20 q * u11 q}ᶜ := by
        ext q; simp [liftLe, and_assoc]
      rw [heq]
      exact hbase.inter (IsSubanalytic.of_isSemianalytic hdiff_an.isSemianalytic_setOf_pos.compl)
    have hgt_sub : IsSubanalytic liftGt := by
      have heq : liftGt = {q | (q.1, q.2.1) ∈ circleTermGraph f ∧
          (q.1, q.2.2) ∈ circleTermGraph g} ∩
          {q | 0 < u10 q * u21 q - u20 q * u11 q} := by
        ext q; simp [liftGt, and_assoc]
      rw [heq]
      exact hbase.inter (IsSubanalytic.of_isSemianalytic hdiff_an.isSemianalytic_setOf_pos)
    have hle_bdd : Bornology.IsBounded (Prod.snd '' liftLe) := by
      refine (isBounded_circlePos.prod isBounded_circlePos).subset ?_
      rintro ⟨u₁, u₂⟩ ⟨⟨w, ⟨u₁', u₂'⟩⟩, hq, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hq.1.2.1, hq.2.1.2.1⟩
    have hgt_bdd : Bornology.IsBounded (Prod.snd '' liftGt) := by
      refine (isBounded_circlePos.prod isBounded_circlePos).subset ?_
      rintro ⟨u₁, u₂⟩ ⟨⟨w, ⟨u₁', u₂'⟩⟩, hq, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hq.1.2.1, hq.2.1.2.1⟩
    have hle_proj : Prod.fst '' liftLe =
        {w : Fin M → ℝ × ℝ | w ∈ circleCube M ∧ decodeVec w ∈ {x | f x ≤ g x}} := by
      ext w
      simp only [mem_image, liftLe, circleTermGraph, mem_ofPred_eq, u10, u11, u20,
        u21, ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd']
      constructor
      · rintro ⟨⟨w', ⟨u₁, u₂⟩⟩, ⟨⟨hw, hu1, hu1eq⟩, ⟨_, hu2, hu2eq⟩, hdiff⟩, rfl⟩
        refine ⟨hw, ?_⟩
        have hpos : 0 < u₁.2 * u₂.2 := mul_pos hu1.2 hu2.2
        rw [hu1eq, hu2eq] at hdiff
        have hmul : (f (decodeVec w') - g (decodeVec w')) * (u₁.2 * u₂.2) ≤ 0 := by linarith
        linarith [nonpos_of_mul_nonpos_left hmul hpos]
      · rintro ⟨hw, hle⟩
        refine ⟨(w, (encodePt (f (decodeVec w)), encodePt (g (decodeVec w)))),
          ⟨⟨hw, encodePt_mem_circlePos _, encodePt_eq_mul_snd _⟩,
          ⟨hw, encodePt_mem_circlePos _, encodePt_eq_mul_snd _⟩, ?_⟩, rfl⟩
        rw [encodePt_eq_mul_snd, encodePt_eq_mul_snd]
        have hpos : 0 ≤ (encodePt (f (decodeVec w))).2 * (encodePt (g (decodeVec w))).2 :=
          mul_nonneg (encodePt_mem_circlePos _).2.le (encodePt_mem_circlePos _).2.le
        have hle' : f (decodeVec w) - g (decodeVec w) ≤ 0 := sub_nonpos.2 hle
        nlinarith [hle', hpos]
    have hgt_proj : Prod.fst '' liftGt =
        {w : Fin M → ℝ × ℝ | w ∈ circleCube M ∧ decodeVec w ∈ {x | f x ≤ g x}ᶜ} := by
      ext w
      simp only [mem_image, liftGt, circleTermGraph, mem_ofPred_eq, mem_compl_iff,
        u10, u11, u20, u21, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', not_le]
      constructor
      · rintro ⟨⟨w', ⟨u₁, u₂⟩⟩, ⟨⟨hw, hu1, hu1eq⟩, ⟨_, hu2, hu2eq⟩, hdiff⟩, rfl⟩
        refine ⟨hw, ?_⟩
        have hpos : 0 < u₁.2 * u₂.2 := mul_pos hu1.2 hu2.2
        rw [hu1eq, hu2eq] at hdiff
        have hmul : 0 < (f (decodeVec w') - g (decodeVec w')) * (u₁.2 * u₂.2) := by linarith
        linarith [pos_of_mul_pos_left hmul hpos.le]
      · rintro ⟨hw, hlt⟩
        refine ⟨(w, (encodePt (f (decodeVec w)), encodePt (g (decodeVec w)))),
          ⟨⟨hw, encodePt_mem_circlePos _, encodePt_eq_mul_snd _⟩,
          ⟨hw, encodePt_mem_circlePos _, encodePt_eq_mul_snd _⟩, ?_⟩, rfl⟩
        rw [encodePt_eq_mul_snd, encodePt_eq_mul_snd]
        have hpos : 0 < (encodePt (f (decodeVec w))).2 * (encodePt (g (decodeVec w))).2 :=
          mul_pos (encodePt_mem_circlePos _).2 (encodePt_mem_circlePos _).2
        have hlt' : 0 < f (decodeVec w) - g (decodeVec w) := sub_pos.2 hlt
        nlinarith [hlt', hpos]
    exact ⟨hle_proj ▸ hle_sub.fst_image_of_isBounded_snd hle_bdd,
      hgt_proj ▸ hgt_sub.fst_image_of_isBounded_snd hgt_bdd⟩
  | empty =>
    refine ⟨by simp, ?_⟩
    rw [show {w : Fin M → ℝ × ℝ | w ∈ circleCube M ∧ decodeVec w ∈ (∅ : Set (Fin M → ℝ))ᶜ} =
        circleCube M by ext w; simp]
    exact IsSubanalytic.of_isSemianalytic (isSemianalytic_circleCube M)
  | univ =>
    refine ⟨?_, by simp⟩
    rw [show {w : Fin M → ℝ × ℝ | w ∈ circleCube M ∧ decodeVec w ∈ (univ : Set (Fin M → ℝ))} =
        circleCube M by ext w; simp]
    exact IsSubanalytic.of_isSemianalytic (isSemianalytic_circleCube M)
  | compl _ ih =>
    exact ⟨ih.2, by simpa only [compl_compl] using ih.1⟩
  | @union A B _ _ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · have heq : {w : Fin M → ℝ × ℝ | w ∈ circleCube M ∧ decodeVec w ∈ A ∪ B} =
          {w | w ∈ circleCube M ∧ decodeVec w ∈ A} ∪
            {w | w ∈ circleCube M ∧ decodeVec w ∈ B} := by
        ext w; simp [and_or_left]
      exact heq ▸ ih₁.1.union ih₂.1
    · have heq : {w : Fin M → ℝ × ℝ | w ∈ circleCube M ∧ decodeVec w ∈ (A ∪ B)ᶜ} =
          {w | w ∈ circleCube M ∧ decodeVec w ∈ Aᶜ} ∩
            {w | w ∈ circleCube M ∧ decodeVec w ∈ Bᶜ} := by
        ext w; simp only [mem_ofPred_eq, mem_compl_iff, mem_union, not_or, mem_inter_iff]; tauto
      exact heq ▸ ih₁.2.inter ih₂.2
  | @inter A B _ _ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · have heq : {w : Fin M → ℝ × ℝ | w ∈ circleCube M ∧ decodeVec w ∈ A ∩ B} =
          {w | w ∈ circleCube M ∧ decodeVec w ∈ A} ∩
            {w | w ∈ circleCube M ∧ decodeVec w ∈ B} := by
        ext w; simp only [mem_ofPred_eq, mem_inter_iff]; tauto
      exact heq ▸ ih₁.1.inter ih₂.1
    · have heq : {w : Fin M → ℝ × ℝ | w ∈ circleCube M ∧ decodeVec w ∈ (A ∩ B)ᶜ} =
          {w | w ∈ circleCube M ∧ decodeVec w ∈ Aᶜ} ∪
            {w | w ∈ circleCube M ∧ decodeVec w ∈ Bᶜ} := by
        ext w; simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, not_and, mem_union]
        tauto
      exact heq ▸ ih₁.2.union ih₂.2

end ConverseCircleHelpers

private lemma decodeVec_finAppend {n m : ℕ} (u : Fin n → ℝ × ℝ) (v : Fin m → ℝ × ℝ) :
    decodeVec (Fin.append u v) = Fin.append (decodeVec u) (decodeVec v) := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [decodeVec, Fin.append_left]
  · simp [decodeVec, Fin.append_right]

/-- **Converse Bridge ($\mathbb{R}_{\mathrm{an}}$-Definable to Subanalytic):** every subset of
`Fin n → ℝ` definable in `Real.restrictedAnalyticOMinimalStructure` is globally subanalytic. -/
theorem IsSubanalytic.of_isDefinable_restrictedAnalytic {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : Real.restrictedAnalyticOMinimalStructure.IsDefinable S) : IsSubanalytic S := by
  rw [Real.OMinimalStructure.isDefinable_iff,
    Real.mem_restrictedAnalyticOMinimalStructure_definableSets_iff] at hS
  obtain ⟨m, A, hA_qf, hS_eq⟩ := Real.hasExistentialDefinableElimination_restrictedAnalytic n S hS
  have hCA : IsSubanalytic {w : Fin (n + m) → ℝ × ℝ | w ∈ circleCube (n + m) ∧ decodeVec w ∈ A} :=
    (isSubanalytic_circle_of_isQFDefinableIn hA_qf).1
  let splitCLE : (Fin (n + m) → ℝ × ℝ) ≃L[ℝ] ((Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ)) :=
    { toFun := fun w ↦ (fun i ↦ w (Fin.castAdd m i), fun j ↦ w (Fin.natAdd n j))
      invFun := fun p ↦ Fin.append p.1 p.2
      left_inv := fun w ↦ by
        ext k
        · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
          · simp [Fin.append_left]
          · simp [Fin.append_right]
        · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
          · simp [Fin.append_left]
          · simp [Fin.append_right]
      right_inv := fun p ↦ Prod.ext (funext (Fin.append_left p.1 p.2))
        (funext (Fin.append_right p.1 p.2))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun := (continuous_pi fun i ↦ continuous_apply _).prodMk
        (continuous_pi fun j ↦ continuous_apply _)
      continuous_invFun := continuous_pi fun k ↦ by
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · have heq : (fun p : (Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) ↦
              Fin.append p.1 p.2 (Fin.castAdd m i)) = fun p ↦ p.1 i :=
            funext fun p ↦ Fin.append_left p.1 p.2 i
          rw [heq]; exact (continuous_apply i).comp continuous_fst
        · have heq : (fun p : (Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) ↦
              Fin.append p.1 p.2 (Fin.natAdd n j)) = fun p ↦ p.2 j :=
            funext fun p ↦ Fin.append_right p.1 p.2 j
          rw [heq]; exact (continuous_apply j).comp continuous_snd }
  let C_img : Set ((Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ)) :=
    splitCLE '' {w : Fin (n + m) → ℝ × ℝ | w ∈ circleCube (n + m) ∧ decodeVec w ∈ A}
  have hC_img_sub : IsSubanalytic C_img :=
    (ContinuousLinearEquiv.isSubanalytic_image_iff splitCLE).2 hCA
  have hC_img_bdd : Bornology.IsBounded (Prod.snd '' C_img) := by
    refine (isBounded_circleCube m).subset ?_
    rintro v ⟨⟨u, v'⟩, ⟨w, ⟨hwC, _⟩, hsplit⟩, rfl⟩
    have hv : v' = fun j ↦ w (Fin.natAdd n j) := congrArg Prod.snd hsplit.symm
    intro j
    simpa [hv] using hwC (Fin.natAdd n j)
  have hproj_sub : IsSubanalytic (Prod.fst '' C_img) :=
    hC_img_sub.fst_image_of_isBounded_snd hC_img_bdd
  have hpre : encodeVec ⁻¹' (Prod.fst '' C_img) = S := by
    ext x
    simp only [mem_preimage, mem_image, C_img, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨w, ⟨_, hwA⟩, hsplit⟩, hfst⟩
      have hfst' : u = encodeVec x := hfst
      subst hfst'
      have hw_eq : Fin.append (encodeVec x) v = w := by
        calc Fin.append (encodeVec x) v = splitCLE.symm (encodeVec x, v) := rfl
          _ = splitCLE.symm (splitCLE w) := congrArg splitCLE.symm hsplit.symm
          _ = w := splitCLE.symm_apply_apply w
      rw [hS_eq]
      refine ⟨decodeVec v, ?_⟩
      rw [← hw_eq, decodeVec_finAppend, decodeVec_encodeVec] at hwA
      exact hwA
    · intro hxS
      rw [hS_eq] at hxS
      obtain ⟨y, hyA⟩ := hxS
      refine ⟨(encodeVec x, encodeVec y), ⟨Fin.append (encodeVec x) (encodeVec y), ⟨?_, ?_⟩, ?_⟩,
        rfl⟩
      · intro k
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · rw [Fin.append_left]; exact encodePt_mem_circlePos (x i)
        · rw [Fin.append_right]; exact encodePt_mem_circlePos (y j)
      · simpa only [decodeVec_finAppend, decodeVec_encodeVec] using hyA
      · refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
        · simp [splitCLE, Fin.append_left]
        · simp [splitCLE, Fin.append_right]
  exact hpre ▸ hproj_sub.preimage (analyticOnNhd_encodeVec n)

/-- **Two-Way Bridge for Bounded Sets:** a bounded subset `S ⊆ (Fin n → ℝ)` is definable in
`Real.restrictedAnalyticOMinimalStructure` if and only if it is globally subanalytic. -/
theorem isDefinable_restrictedAnalytic_iff_isSubanalytic_of_isBounded {n : ℕ}
    {S : Set (Fin n → ℝ)} (hb : Bornology.IsBounded S) :
    Real.restrictedAnalyticOMinimalStructure.IsDefinable S ↔ IsSubanalytic S :=
  ⟨IsSubanalytic.of_isDefinable_restrictedAnalytic,
    Bornology.IsBounded.isDefinable_restrictedAnalytic_of_isSubanalytic hb⟩

/-- Every scalar function definable on `U ⊆ Fin n → ℝ` in
`Real.restrictedAnalyticOMinimalStructure` is subanalytic on `U`. -/
theorem IsSubanalyticOn.of_isDefinableFun_restrictedAnalytic {n : ℕ} {U : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ}
    (hf : Real.restrictedAnalyticOMinimalStructure.IsDefinableFun U f) : IsSubanalyticOn f U := by
  rw [isSubanalyticOn_def]
  refine ⟨IsSubanalytic.of_isDefinable_restrictedAnalytic hf.definable_domain, ?_⟩
  have hG :
      IsSubanalytic {z : Fin (n + 1) → ℝ | Fin.init z ∈ U ∧ z (Fin.last n) = f (Fin.init z)} :=
    IsSubanalytic.of_isDefinable_restrictedAnalytic hf
  have hpre : (finSnocCLE n) ⁻¹'
      {z : Fin (n + 1) → ℝ | Fin.init z ∈ U ∧ z (Fin.last n) = f (Fin.init z)} = U.graphOn f := by
    ext ⟨x, y⟩
    simp [finSnocCLE, mem_graphOn, eq_comm]
  exact hpre ▸ (ContinuousLinearEquiv.isSubanalytic_preimage_iff (finSnocCLE n)).2 hG

/-- **Two-Way Bridge for Bounded Scalar Functions:** if `U ⊆ (Fin n → ℝ)` and `f '' U ⊆ ℝ` are
bounded, then `f` is definable on `U` in `Real.restrictedAnalyticOMinimalStructure` if and only if
`f` is subanalytic on `U`. -/
theorem isDefinableFun_restrictedAnalytic_iff_isSubanalyticOn_of_isBounded {n : ℕ}
    {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hbU : Bornology.IsBounded U) (hbImg : Bornology.IsBounded (f '' U)) :
    Real.restrictedAnalyticOMinimalStructure.IsDefinableFun U f ↔ IsSubanalyticOn f U := by
  refine ⟨IsSubanalyticOn.of_isDefinableFun_restrictedAnalytic, fun hf ↦ ?_⟩
  have hGraph_bdd : Bornology.IsBounded (U.graphOn f) := by
    refine (hbU.prod hbImg).subset ?_
    rintro ⟨x, y⟩ hmem
    rw [mem_graphOn] at hmem
    exact ⟨hmem.1, x, hmem.1, hmem.2⟩
  have hImg_eq : (finSnocCLE n) '' U.graphOn f =
      {z : Fin (n + 1) → ℝ | Fin.init z ∈ U ∧ z (Fin.last n) = f (Fin.init z)} := by
    ext z
    constructor
    · rintro ⟨⟨x, y⟩, hmem, rfl⟩
      rw [mem_graphOn] at hmem
      simp [finSnocCLE, hmem.1, hmem.2]
    · rintro ⟨hzU, hzf⟩
      refine ⟨(Fin.init z, z (Fin.last n)), mem_graphOn.2 ⟨hzU, hzf.symm⟩, ?_⟩
      simp [finSnocCLE]
  have hImg_sub : IsSubanalytic
      {z : Fin (n + 1) → ℝ | Fin.init z ∈ U ∧ z (Fin.last n) = f (Fin.init z)} :=
    hImg_eq ▸ (ContinuousLinearEquiv.isSubanalytic_image_iff (finSnocCLE n)).2
      hf.isSubanalytic_graphOn
  have hImg_bdd : Bornology.IsBounded
      {z : Fin (n + 1) → ℝ | Fin.init z ∈ U ∧ z (Fin.last n) = f (Fin.init z)} :=
    hImg_eq ▸ (finSnocCLE n).toContinuousLinearMap.lipschitzWith.isBounded_image hGraph_bdd
  exact Bornology.IsBounded.isDefinable_restrictedAnalytic_of_isSubanalytic hImg_bdd hImg_sub

/-- Every map `f : (Fin n → ℝ) → (Fin k → ℝ)` definable on `U` in
`Real.restrictedAnalyticOMinimalStructure` is subanalytic on `U`. -/
theorem IsSubanalyticOn.of_isDefinableMap_restrictedAnalytic {n k : ℕ} {U : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin k → ℝ)}
    (hf : Real.restrictedAnalyticOMinimalStructure.IsDefinableMap U f) : IsSubanalyticOn f U :=
  IsSubanalyticOn.pi (IsSubanalytic.of_isDefinable_restrictedAnalytic hf.1)
    fun j ↦ IsSubanalyticOn.of_isDefinableFun_restrictedAnalytic (hf.2 j)

/-- **Two-Way Bridge for Bounded Maps:** if `U ⊆ (Fin n → ℝ)` and `f '' U ⊆ (Fin k → ℝ)` are
bounded, then `f` is definable on `U` in `Real.restrictedAnalyticOMinimalStructure` if and only if
`f` is subanalytic on `U`. -/
theorem isDefinableMap_restrictedAnalytic_iff_isSubanalyticOn_of_isBounded {n k : ℕ}
    {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin k → ℝ)}
    (hbU : Bornology.IsBounded U) (hbImg : Bornology.IsBounded (f '' U)) :
    Real.restrictedAnalyticOMinimalStructure.IsDefinableMap U f ↔ IsSubanalyticOn f U := by
  refine ⟨IsSubanalyticOn.of_isDefinableMap_restrictedAnalytic, fun hf ↦ ?_⟩
  refine ⟨Bornology.IsBounded.isDefinable_restrictedAnalytic_of_isSubanalytic hbU
    hf.isSubanalytic_domain, fun j ↦ ?_⟩
  have hcomp : IsSubanalyticOn (fun x ↦ f x j) U :=
    ((ContinuousLinearMap.isSubanalyticOn (ContinuousLinearMap.proj (R := ℝ) (ι := Fin k)
      (φ := fun _ : Fin k ↦ ℝ) j) isSubanalytic_univ).comp_of_isBounded_image
      (hf := hf) (mapsTo_univ _ _) hbImg).congr fun _ _ ↦ rfl
  have hImg_j : Bornology.IsBounded ((fun x ↦ f x j) '' U) := by
    refine ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin k)
      (φ := fun _ : Fin k ↦ ℝ) j).lipschitzWith.isBounded_image hbImg).subset ?_
    rintro y ⟨x, hxU, rfl⟩
    exact ⟨f x, ⟨x, hxU, rfl⟩, rfl⟩
  exact (isDefinableFun_restrictedAnalytic_iff_isSubanalyticOn_of_isBounded hbU hImg_j).2 hcomp

/-! ### 2. Gabrielov's Complement Theorem and Topological Stability -/

section GabrielovComplement

private lemma subanalyticAt_compl_pi {n : ℕ} {s : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hs : SubanalyticAt s x) : SubanalyticAt sᶜ x := by
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.1 isOpen_setOf_subanalyticAt x hs
  let s' : Set (Fin n → ℝ) := s ∩ Metric.ball x (r / 2)
  have hs'_sub : IsSubanalytic s' := isSubanalytic_iff.2 fun z ↦ by
    by_cases hz : z ∈ Metric.ball x r
    · exact (hr_sub hz).inter
        ((IsSubanalytic.of_isSemialgebraic (isSemialgebraic_ball x (r / 2))).subanalyticAt z)
    · have hnb : (Metric.closedBall x (r / 2))ᶜ ∈ 𝓝 z :=
        Metric.isClosed_closedBall.isOpen_compl.mem_nhds fun hmem ↦
          hz (Metric.closedBall_subset_ball (half_lt_self hr_pos) hmem)
      refine subanalyticAt_empty.congr_nhds ?_
      filter_upwards [hnb] with u hu
      exact ⟨False.elim, fun ⟨_, hu_ball⟩ ↦ hu (Metric.ball_subset_closedBall hu_ball)⟩
  have hs'_bdd : Bornology.IsBounded s' :=
    (Metric.isBounded_ball (x := x) (r := r / 2)).subset inter_subset_right
  have hs'_def : Real.restrictedAnalyticOMinimalStructure.IsDefinable s' :=
    Bornology.IsBounded.isDefinable_restrictedAnalytic_of_isSubanalytic hs'_bdd hs'_sub
  have hs'c_sub : IsSubanalytic s'ᶜ :=
    IsSubanalytic.of_isDefinable_restrictedAnalytic hs'_def.compl
  refine (hs'c_sub.subanalyticAt x).congr_nhds ?_
  filter_upwards [Metric.ball_mem_nhds x (half_pos hr_pos)] with u hu
  simp [s', hu]

private lemma subanalyticAt_closure_pi {n : ℕ} {s : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hs : SubanalyticAt s x) : SubanalyticAt (closure s) x := by
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.1 isOpen_setOf_subanalyticAt x hs
  let B : Set (Fin n → ℝ) := Metric.ball x (r / 2)
  let s' : Set (Fin n → ℝ) := s ∩ B
  have hs'_sub : IsSubanalytic s' := isSubanalytic_iff.2 fun z ↦ by
    by_cases hz : z ∈ Metric.ball x r
    · exact (hr_sub hz).inter
        ((IsSubanalytic.of_isSemialgebraic (isSemialgebraic_ball x (r / 2))).subanalyticAt z)
    · have hnb : (Metric.closedBall x (r / 2))ᶜ ∈ 𝓝 z :=
        Metric.isClosed_closedBall.isOpen_compl.mem_nhds fun hmem ↦
          hz (Metric.closedBall_subset_ball (half_lt_self hr_pos) hmem)
      refine subanalyticAt_empty.congr_nhds ?_
      filter_upwards [hnb] with u hu
      exact ⟨False.elim, fun ⟨_, hu_ball⟩ ↦ hu (Metric.ball_subset_closedBall hu_ball)⟩
  have hs'_bdd : Bornology.IsBounded s' :=
    (Metric.isBounded_ball (x := x) (r := r / 2)).subset inter_subset_right
  have hcls'_sub : IsSubanalytic (closure s') :=
    IsSubanalytic.of_isDefinable_restrictedAnalytic
      (Bornology.IsBounded.isDefinable_restrictedAnalytic_of_isSubanalytic hs'_bdd hs'_sub).closure
  refine (hcls'_sub.subanalyticAt x).congr_nhds ?_
  filter_upwards [Metric.ball_mem_nhds x (half_pos hr_pos)] with u hu
  refine ⟨fun hu_cl ↦ closure_mono inter_subset_left hu_cl, fun hu_cl ↦ ?_⟩
  rw [Metric.mem_closure_iff] at hu_cl ⊢
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball u hu
  obtain ⟨y, hy_s, hy_dist⟩ := hu_cl (min ε δ) (lt_min hε hδ_pos)
  exact ⟨y, ⟨hy_s, hδ_sub (Metric.mem_ball'.2 (hy_dist.trans_le (min_le_right _ _)))⟩,
    hy_dist.trans_le (min_le_left _ _)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Gabrielov's Complement Theorem (local):** if `E` is finite-dimensional and `s ⊆ E` is
subanalytic at `x`, then `sᶜ` is subanalytic at `x`. -/
theorem SubanalyticAt.compl {s : Set E} {x : E} (hs : SubanalyticAt s x) :
    SubanalyticAt sᶜ x := by
  let e : E ≃L[ℝ] Fin (Module.finrank ℝ E) → ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  have hs' : SubanalyticAt (e.symm ⁻¹' s) (e x) := by
    have hs_eq : SubanalyticAt s (e.symm (e x)) := by simpa [e.symm_apply_apply x] using hs
    exact hs_eq.preimage (e.symm.toContinuousLinearMap.analyticAt (e x))
  have hsc' : SubanalyticAt (e.symm ⁻¹' s)ᶜ (e x) := subanalyticAt_compl_pi hs'
  have heq : e ⁻¹' (e.symm ⁻¹' s)ᶜ = sᶜ := by ext u; simp
  exact heq ▸ hsc'.preimage (e.toContinuousLinearMap.analyticAt x)

/-- A subset `s` of a finite-dimensional real normed space is subanalytic at `x` iff `sᶜ` is. -/
@[simp]
theorem subanalyticAt_compl_iff {s : Set E} {x : E} :
    SubanalyticAt sᶜ x ↔ SubanalyticAt s x :=
  ⟨fun h ↦ compl_compl s ▸ h.compl, SubanalyticAt.compl⟩

/-- **Gabrielov's Complement Theorem (global):** if `E` is finite-dimensional and `s ⊆ E` is
subanalytic, then `sᶜ` is subanalytic. -/
protected theorem IsSubanalytic.compl {s : Set E} (hs : IsSubanalytic s) : IsSubanalytic sᶜ :=
  isSubanalytic_iff.2 fun x ↦ (hs.subanalyticAt x).compl

/-- A subset `s` of a finite-dimensional real normed space is globally subanalytic iff `sᶜ` is. -/
@[simp]
theorem isSubanalytic_compl_iff {s : Set E} : IsSubanalytic sᶜ ↔ IsSubanalytic s :=
  ⟨fun h ↦ compl_compl s ▸ h.compl, IsSubanalytic.compl⟩

/-- Set difference preserves local subanalyticity in finite dimensions. -/
theorem SubanalyticAt.sdiff {s t : Set E} {x : E} (hs : SubanalyticAt s x)
    (ht : SubanalyticAt t x) : SubanalyticAt (s \ t) x :=
  (sdiff_eq s t).symm ▸ hs.inter ht.compl

/-- Set difference preserves global subanalyticity in finite dimensions. -/
protected theorem IsSubanalytic.sdiff {s t : Set E} (hs : IsSubanalytic s)
    (ht : IsSubanalytic t) : IsSubanalytic (s \ t) :=
  isSubanalytic_iff.2 fun x ↦ (hs.subanalyticAt x).sdiff (ht.subanalyticAt x)

/-- Topological closure preserves local subanalyticity in finite dimensions. -/
theorem SubanalyticAt.closure {s : Set E} {x : E} (hs : SubanalyticAt s x) :
    SubanalyticAt (closure s) x := by
  let e : E ≃L[ℝ] Fin (Module.finrank ℝ E) → ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  have hs' : SubanalyticAt (e.symm ⁻¹' s) (e x) := by
    have hs_eq : SubanalyticAt s (e.symm (e x)) := by simpa [e.symm_apply_apply x] using hs
    exact hs_eq.preimage (e.symm.toContinuousLinearMap.analyticAt (e x))
  have hcl' : SubanalyticAt (_root_.closure (e.symm ⁻¹' s)) (e x) := subanalyticAt_closure_pi hs'
  have heq : e ⁻¹' (_root_.closure (e.symm ⁻¹' s)) = _root_.closure s := by
    change e.toHomeomorph ⁻¹' _root_.closure (e.symm ⁻¹' s) = _root_.closure s
    rw [e.toHomeomorph.preimage_closure]
    congr 1
    ext u; simp
  exact heq ▸ hcl'.preimage (e.toContinuousLinearMap.analyticAt x)

/-- Topological closure preserves global subanalyticity in finite dimensions. -/
protected theorem IsSubanalytic.closure {s : Set E} (hs : IsSubanalytic s) :
    IsSubanalytic (closure s) :=
  isSubanalytic_iff.2 fun x ↦ (hs.subanalyticAt x).closure

/-- Topological interior preserves local subanalyticity in finite dimensions. -/
theorem SubanalyticAt.interior {s : Set E} {x : E} (hs : SubanalyticAt s x) :
    SubanalyticAt (interior s) x := by
  rw [interior_eq_compl_closure_compl]
  exact hs.compl.closure.compl

/-- Topological interior preserves global subanalyticity in finite dimensions. -/
protected theorem IsSubanalytic.interior {s : Set E} (hs : IsSubanalytic s) :
    IsSubanalytic (interior s) :=
  isSubanalytic_iff.2 fun x ↦ (hs.subanalyticAt x).interior

/-- Topological frontier preserves local subanalyticity in finite dimensions. -/
theorem SubanalyticAt.frontier {s : Set E} {x : E} (hs : SubanalyticAt s x) :
    SubanalyticAt (frontier s) x :=
  hs.closure.sdiff hs.interior

/-- Topological frontier preserves global subanalyticity in finite dimensions. -/
protected theorem IsSubanalytic.frontier {s : Set E} (hs : IsSubanalytic s) :
    IsSubanalytic (frontier s) :=
  isSubanalytic_iff.2 fun x ↦ (hs.subanalyticAt x).frontier

end GabrielovComplement

end Subanalytic

end PaperLib
