module

public import PaperLib.Dynamics.Amenable.MeanDimension
public import PaperLib.Topology.Dimension.EuclideanDimension
public import Mathlib.Topology.UnitInterval

import PaperLib.Topology.Dimension.GeneralPosition
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Cubical Cover-Order Lower Bound and Canonical Full-Shift Action

This module establishes the cubical open-cover order lower bound via general-position perturbation
and Brouwer's fixed-point theorem, together with the canonical continuous left translation shift
action and basic open-cover pullback inequalities needed for mean-dimension computations on full
shifts and subshifts.

## Main declarations

- `Dynamics.unitCubeCover`, `Dynamics.unitCubeCover_def`, `Dynamics.mem_unitCubeCover_iff`,
  `Dynamics.isOpen_mem_unitCubeCover`, `Dynamics.iUnion_unitCubeCover_eq_univ`: standard
  boundary-avoiding $2^M$-element open cover of $[0, 1]^M$.
- `Dynamics.coverOrder_ge_of_no_opposite_faces`, `Dynamics.hasCoveringDimLE_pi_unitInterval`,
  `Dynamics.coverDim_unitCubeCover`: Brouwer fixed-point cover-order lower bound
  $\mathrm{ord}(\mathcal{V}) \ge M + 1$ for covers separating opposite faces of $[0, 1]^M$,
  unit-cube covering dimension bound, and exact cover dimension $\dim(\mathcal{U}_M) = M + 1$.
- `Dynamics.shiftMulAction`, `Dynamics.shiftMulAction_smul`,
  `Dynamics.continuousConstSMul_shiftMulAction`: canonical continuous left translation shift action
  `(g • x) h = x (g⁻¹ * h)` of a group $G$ on configurations $G \to K$.
- `Dynamics.coverDim_preimage_le`, `Dynamics.coverDim_le_of_continuous_factor_dim`,
  `Dynamics.finsetCoverJoin_preimage_eq`, `Dynamics.exists_finset_open_refinement_product`:
  cover-dimension pullback and finite product-basis refinement lemmas.

## References

* Sebastián Donoso, Lei Jin, Alejandro Maass, Yixiao Qiao, *Directional mean dimension and
  continuum-wise expansive $\mathbb{Z}^k$-actions*, arXiv:2108.06308 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators ENNReal Pointwise unitInterval

namespace Dynamics

section CubicalCoverOrder

/-- Standard open cover of `Fin M → unitInterval` from coordinate products of $[0, 2/3)$ and
$(1/3, 1]$. -/
noncomputable def unitCubeCover (M : ℕ) : Finset (Set (Fin M → I)) :=
  let := Classical.decEq (Set (Fin M → I))
  (Finset.univ : Finset (Fin M → Bool)).image fun b ↦
    {x : Fin M → I | ∀ j : Fin M, if b j then (x j : ℝ) < 2 / 3 else (1 / 3 : ℝ) < x j}

/-- Definitional formula for `Dynamics.unitCubeCover`. -/
theorem unitCubeCover_def (M : ℕ) :
    unitCubeCover M =
      let := Classical.decEq (Set (Fin M → I))
      (Finset.univ : Finset (Fin M → Bool)).image fun b ↦
        {x : Fin M → I | ∀ j : Fin M, if b j then (x j : ℝ) < 2 / 3 else (1 / 3 : ℝ) < x j} := rfl

/-- Membership characterization for `Dynamics.unitCubeCover`. -/
@[simp, grind =]
theorem mem_unitCubeCover_iff {M : ℕ} {U : Set (Fin M → I)} :
    U ∈ unitCubeCover M ↔ ∃ b : Fin M → Bool,
      U = {x : Fin M → I | ∀ j : Fin M, if b j then (x j : ℝ) < 2 / 3 else (1 / 3 : ℝ) < x j} := by
  classical
  simp only [unitCubeCover_def, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩, fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩⟩

/-- Every set in `Dynamics.unitCubeCover M` is open in `Fin M → unitInterval`. -/
theorem isOpen_mem_unitCubeCover {M : ℕ} {U : Set (Fin M → I)} (hU : U ∈ unitCubeCover M) :
    IsOpen U := by
  obtain ⟨b, rfl⟩ := mem_unitCubeCover_iff.mp hU
  rw [show {x : Fin M → I | ∀ j, if b j then (x j : ℝ) < 2 / 3 else (1 / 3 : ℝ) < x j} =
    ⋂ j : Fin M, {x : Fin M → I | if b j then (x j : ℝ) < 2 / 3 else (1 / 3 : ℝ) < x j} by
    ext x; simp]
  refine isOpen_iInter_of_finite fun j ↦ ?_
  by_cases hbj : b j = true
  · simp only [hbj, ↓reduceIte]
    exact isOpen_lt (continuous_subtypeVal.comp (continuous_apply j)) continuous_const
  · simp only [hbj, Bool.false_eq_true, ↓reduceIte]
    exact isOpen_lt continuous_const (continuous_subtypeVal.comp (continuous_apply j))

/-- `Dynamics.unitCubeCover M` covers `Fin M → unitInterval`. -/
theorem iUnion_unitCubeCover_eq_univ (M : ℕ) : (⋃ U ∈ unitCubeCover M, U) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  let b : Fin M → Bool := fun j ↦ decide ((x j : ℝ) < 2 / 3)
  refine Set.mem_iUnion₂.mpr ⟨{y : Fin M → I | ∀ j,
      if b j then (y j : ℝ) < 2 / 3 else (1 / 3 : ℝ) < y j},
    mem_unitCubeCover_iff.mpr ⟨b, rfl⟩, fun j ↦ ?_⟩
  by_cases h : (x j : ℝ) < 2 / 3
  · simp [b, h]
  · simp only [b, h, decide_false, Bool.false_eq_true, ↓reduceIte]; linarith

private lemma supAbs_continuous_pos {X : Type*} [TopologicalSpace X] {M : ℕ} (hM : 0 < M)
    {h₀ : X → EuclideanSpace ℝ (Fin M)} (hh₀_cont : Continuous h₀) (hh₀_ne : ∀ x, h₀ x ≠ 0) :
    let ρ : X → ℝ := fun x ↦
      Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) fun j ↦ |h₀ x j|
    Continuous ρ ∧ (∀ x, 0 < ρ x) ∧ ∀ x j, |h₀ x j| ≤ ρ x := by
  let ρ : X → ℝ := fun x ↦
    Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) fun j ↦ |h₀ x j|
  have hcomp : ∀ s : Finset (Fin M), ∀ hs : s.Nonempty,
      Continuous (fun x ↦ s.sup' hs fun j ↦ |h₀ x j|) := by
    intro s; refine Finset.induction_on s (fun hs ↦ (Finset.not_nonempty_empty hs).elim) ?_
    intro a s _ ih _; rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using ((PiLp.continuous_apply 2 _ a).comp hh₀_cont).abs
    · exact (show (fun x ↦ (insert a s).sup' (Finset.insert_nonempty a s) fun j ↦ |h₀ x j|) =
        fun x ↦ max |h₀ x a| (s.sup' hs' fun j ↦ |h₀ x j|) from
        funext fun x ↦ Finset.sup'_insert hs' _) ▸
        (((PiLp.continuous_apply 2 _ a).comp hh₀_cont).abs.max (ih hs'))
  refine ⟨hcomp Finset.univ _, fun x ↦ ?_, fun x j ↦
    Finset.le_sup' (fun k ↦ |h₀ x k|) (Finset.mem_univ j)⟩
  obtain ⟨j, hj⟩ : ∃ j, h₀ x j ≠ 0 := by
    by_contra hall; push Not at hall; exact hh₀_ne x (PiLp.ext hall)
  exact (abs_pos.mpr hj).trans_le (Finset.le_sup' (fun k ↦ |h₀ x k|) (Finset.mem_univ j))

/-- **Cubical cover-order lower bound**: if $\mathcal{V}$ is a finite open cover of $[0, 1]^M$
such that no member $V \in \mathcal{V}$ intersects both opposite faces $\{x_j = 0\}$ and
$\{x_j = 1\}$ for any coordinate $j \in \mathrm{Fin}\,M$, then $\mathrm{ord}(\mathcal{V}) \ge
M + 1$. -/
theorem coverOrder_ge_of_no_opposite_faces {M : ℕ} {𝒱 : Finset (Set (Fin M → I))}
    (h𝒱_open : ∀ V ∈ 𝒱, IsOpen V) (h𝒱_cov : (⋃ V ∈ 𝒱, V) = Set.univ)
    (hsep : ∀ V ∈ 𝒱, ∀ j : Fin M,
      ¬ ((∃ x ∈ V, (x j : ℝ) = 0) ∧ (∃ y ∈ V, (y j : ℝ) = 1))) :
    M + 1 ≤ coverOrder 𝒱 := by
  classical
  by_contra hlt; push Not at hlt
  have hord : coverOrder 𝒱 ≤ M := Nat.lt_succ_iff.mp hlt
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.mp (h𝒱_cov ▸ Set.mem_univ (fun _ : Fin 0 ↦ (0 : I)))
    have hle := coverOrder_le_iff.mp hord (fun _ : Fin 0 ↦ (0 : I))
    have hfin : {W : Set (Fin 0 → I) | W ∈ 𝒱 ∧ (fun _ : Fin 0 ↦ (0 : I)) ∈ W}.Finite :=
      𝒱.finite_toSet.subset fun _ hW ↦ hW.1
    have hpos := (Set.ncard_pos hfin).mpr ⟨V, hV, hxV⟩; omega
  · let e := 𝒱.equivFin; let U : Fin 𝒱.card → Set (Fin M → I) := fun i ↦ (e.symm i).val
    have hU_open : ∀ i, IsOpen (U i) := fun i ↦ h𝒱_open _ (e.symm i).property
    have hU_cov : (⋃ i, U i) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.mp (h𝒱_cov ▸ Set.mem_univ x)
      exact Set.mem_iUnion.mpr ⟨e ⟨V, hV⟩, by simpa [U] using hxV⟩
    let φ := Metric.openCoverPartition U
    let E := EuclideanSpace ℝ (Fin M)
    let v₀ : Fin 𝒱.card → E := fun i ↦ WithLp.toLp 2 fun j ↦
      if ∃ x ∈ U i, x j = 0 then (-1 : ℝ) else if ∃ x ∈ U i, x j = 1 then 1 else 0
    obtain ⟨q, hq_gp, hq_dist⟩ := EuclideanSpace.exists_inGeneralPosition_dist_lt
      (Option.elim' (0 : E) v₀) (η := 1 / 4) (by norm_num)
    let q' : Option (Fin 𝒱.card) → E := fun i ↦ q i - q none
    have hq'_gp : EuclideanSpace.InGeneralPosition q' := hq_gp.sub_const (q none)
    let p : Fin 𝒱.card → E := fun i ↦ q' (some i)
    have hp_dist (i : Fin 𝒱.card) (j : Fin M) : |p i j - v₀ i j| < 1 / 2 := by
      have h1 : ‖q (some i) - v₀ i‖ < 1 / 4 := by simpa [dist_eq_norm] using hq_dist (some i)
      have h2 : ‖q none‖ < 1 / 4 := by simpa [dist_eq_norm] using hq_dist none
      have h3 : ‖p i - v₀ i‖ < 1 / 2 := by
        rw [show p i - v₀ i = (q (some i) - v₀ i) - q none by dsimp [p, q']; abel]
        linarith [norm_sub_le (q (some i) - v₀ i) (q none)]
      exact (PiLp.norm_apply_le (p i - v₀ i) j).trans_lt h3
    let h₀ : (Fin M → I) → E := fun x ↦ ∑ i : Fin 𝒱.card, φ i x • p i
    have hh₀_cont : Continuous h₀ := continuous_finsetSum _ fun i _ ↦
      (Metric.continuous_openCoverPartition hU_open hU_cov i).smul continuous_const
    have hh₀_ne (x : Fin M → I) : h₀ x ≠ 0 := fun hx0 ↦ by
      let J : Finset (Fin 𝒱.card) := Finset.univ.filter fun i ↦ x ∈ U i
      have hJ_card : J.card ≤ M := by
        have hle := coverOrder_le_iff.mp hord x
        have hfin : {W : Set (Fin M → I) | W ∈ 𝒱 ∧ x ∈ W}.Finite :=
          𝒱.finite_toSet.subset fun _ hW ↦ hW.1
        rw [Set.ncard_eq_toFinset_card _ hfin] at hle
        exact (Finset.card_bij (fun i _ ↦ U i)
          (fun i hi ↦ hfin.mem_toFinset.mpr ⟨(e.symm i).property, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ hEq ↦ e.symm.injective (Subtype.ext hEq))
          (fun W hW ↦ ⟨e ⟨W, (hfin.mem_toFinset.mp hW).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simpa [U] using (hfin.mem_toFinset.mp hW).2⟩, by simp [U]⟩)).trans_le hle
      let S : Finset (Option (Fin 𝒱.card)) :=
        insert none (J.map ⟨Option.some, Option.some_injective _⟩)
      have hS_card : S.card ≤ M + 1 := by
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]; omega
      have haff := hq'_gp S hS_card; rw [affineIndependent_iff_of_fintype] at haff
      let w₀ : Option (Fin 𝒱.card) → ℝ := Option.elim' (-1) fun i ↦ φ i x
      have hJ_zero (i : Fin 𝒱.card) (hi : i ∉ J) : φ i x = 0 :=
        (Metric.openCoverPartition_eq_zero_iff hU_open hU_cov).mpr
          fun hx ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩)
      have hsum_J : ∑ i ∈ J, φ i x = 1 :=
        (Finset.sum_subset (Finset.subset_univ J) fun i _ hi ↦ hJ_zero i hi).trans
          (Metric.sum_openCoverPartition hU_open hU_cov x)
      have hw : ∑ t : S, w₀ t.val = 0 := by rw [Finset.sum_coe_sort S w₀]; simp [S, w₀, hsum_J]
      have hcomb : Finset.univ.weightedVSub (fun t : S ↦ q' t.val) (fun t : S ↦ w₀ t.val) = 0 := by
        rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw (0 : E)]
        simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero]
        rw [Finset.sum_coe_sort S (fun t ↦ w₀ t • q' t)]
        have hJ_vec : ∑ i ∈ J, φ i x • p i = h₀ x :=
          Finset.sum_subset (Finset.subset_univ J) fun i _ hi ↦ by simp [hJ_zero i hi]
        simp [S, w₀, q', p, hJ_vec, hx0]
      have hnone := haff (fun t : S ↦ w₀ t.val) hw hcomb ⟨none, Finset.mem_insert_self _ _⟩
      norm_num [w₀] at hnone
    have hh₀_coord (x : Fin M → I) (j : Fin M) : h₀ x j = ∑ i, φ i x * p i j := by
      dsimp [h₀]
      induction (Finset.univ : Finset (Fin 𝒱.card)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, ih]
    have hh₀_face0 (x : Fin M → I) (j : Fin M) (hxj : (x j : ℝ) = 0) : h₀ x j < 0 := by
      have hterm (i : Fin 𝒱.card) : φ i x * p i j ≤ -(1 / 2) * φ i x := if hxi : x ∈ U i then by
        have hv0 : v₀ i j = -1 := by
          have h0 : ∃ y ∈ U i, y j = 0 := ⟨x, hxi, Subtype.ext hxj⟩; simp [v₀, h0]
        nlinarith [(abs_lt.mp (hp_dist i j)).2, hv0, Metric.openCoverPartition_nonneg U i x]
      else by
        have hφ0 : φ i x = 0 := (Metric.openCoverPartition_eq_zero_iff hU_open hU_cov).mpr hxi
        rw [hφ0]; linarith
      calc h₀ x j = ∑ i, φ i x * p i j := hh₀_coord x j
        _ ≤ ∑ i, -(1 / 2) * φ i x := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = -(1 / 2) := by
            rw [← Finset.mul_sum, Metric.sum_openCoverPartition hU_open hU_cov x, mul_one]
        _ < 0 := by norm_num
    have hh₀_face1 (x : Fin M → I) (j : Fin M) (hxj : (x j : ℝ) = 1) : 0 < h₀ x j := by
      have hterm (i : Fin 𝒱.card) : (1 / 2) * φ i x ≤ φ i x * p i j := if hxi : x ∈ U i then by
        have hno0 : ¬ ∃ y ∈ U i, y j = 0 := fun ⟨y, hyU, hy0⟩ ↦
          hsep _ (e.symm i).property j ⟨⟨y, hyU, congrArg Subtype.val hy0⟩, ⟨x, hxi, hxj⟩⟩
        have hv1 : v₀ i j = 1 := by
          have h1 : ∃ y ∈ U i, y j = 1 := ⟨x, hxi, Subtype.ext hxj⟩; simp [v₀, hno0, h1]
        nlinarith [(abs_lt.mp (hp_dist i j)).1, hv1, Metric.openCoverPartition_nonneg U i x]
      else by
        have hφ0 : φ i x = 0 := (Metric.openCoverPartition_eq_zero_iff hU_open hU_cov).mpr hxi
        rw [hφ0]; linarith
      calc (0 : ℝ) < 1 / 2 := by norm_num
        _ = ∑ i, (1 / 2) * φ i x := by
            rw [← Finset.mul_sum, Metric.sum_openCoverPartition hU_open hU_cov x, mul_one]
        _ ≤ ∑ i, φ i x * p i j := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = h₀ x j := (hh₀_coord x j).symm
    let ρ : (Fin M → I) → ℝ := fun x ↦
      Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM_pos⟩⟩) fun j ↦ |h₀ x j|
    obtain ⟨hρ_cont, hρ_pos, hρ_le⟩ := supAbs_continuous_pos hM_pos hh₀_cont hh₀_ne
    let C : Set (Fin M → ℝ) := Set.Icc (0 : Fin M → ℝ) 1
    let toCube : C → (Fin M → I) := fun y j ↦ ⟨y.val j, y.property.1 j, y.property.2 j⟩
    have htoCube_cont : Continuous toCube :=
      continuous_pi fun j ↦ ((continuous_apply j).comp continuous_subtypeVal).subtype_mk _
    let F : C → C := fun y ↦
      ⟨fun j ↦ (1 - h₀ (toCube y) j / ρ (toCube y)) / 2, by
        have hpos := hρ_pos (toCube y)
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
        · have hdiv : h₀ (toCube y) j / ρ (toCube y) ≤ 1 :=
            (div_le_one hpos).mpr (abs_le.mp (hρ_le (toCube y) j)).2
          change 0 ≤ (1 - h₀ (toCube y) j / ρ (toCube y)) / 2; linarith
        · have hdiv : -1 ≤ h₀ (toCube y) j / ρ (toCube y) :=
            (le_div_iff₀ hpos).mpr (by linarith [(abs_le.mp (hρ_le (toCube y) j)).1])
          change (1 - h₀ (toCube y) j / ρ (toCube y)) / 2 ≤ 1; linarith⟩
    have hF_cont : Continuous F :=
      (continuous_pi fun j ↦ (continuous_const.sub
        ((((PiLp.continuous_apply 2 _ j).comp hh₀_cont).comp htoCube_cont).div
          (hρ_cont.comp htoCube_cont) fun y ↦ (hρ_pos (toCube y)).ne')).div_const 2).subtype_mk _
    obtain ⟨y, hy_fix⟩ := TauCeti.brouwerFixedPoint_compactConvex isCompact_Icc (convex_Icc 0 1)
      ⟨0, le_rfl, fun _ ↦ zero_le_one⟩ ⟨F, hF_cont⟩
    have hy_eq (j : Fin M) : y.val j = (1 - h₀ (toCube y) j / ρ (toCube y)) / 2 :=
      (congr_fun (congr_arg Subtype.val hy_fix) j).symm
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM_pos⟩⟩) (fun k ↦ |h₀ (toCube y) k|)
    have hpos := hρ_pos (toCube y)
    rcases le_or_gt 0 (h₀ (toCube y) j) with hnonneg | hneg
    · have hdiv1 : h₀ (toCube y) j / ρ (toCube y) = 1 := by
        rw [← hj.trans (abs_of_nonneg hnonneg), div_self hpos.ne']
      linarith [hh₀_face0 (toCube y) j (by have := hy_eq j; rw [hdiv1] at this; linarith)]
    · have hdiv1 : h₀ (toCube y) j / ρ (toCube y) = -1 := by
        rw [show h₀ (toCube y) j = -ρ (toCube y) by linarith [hj.trans (abs_of_neg hneg)],
          neg_div, div_self hpos.ne']
      linarith [hh₀_face1 (toCube y) j (by have := hy_eq j; rw [hdiv1] at this; linarith)]

private noncomputable def piUnitIntervalHomeomorphIcc (M : ℕ) :
    (Fin M → I) ≃ₜ Set.Icc (0 : Fin M → ℝ) 1 where
  toFun x := ⟨fun j ↦ (x j : ℝ), fun j ↦ (x j).property.1, fun j ↦ (x j).property.2⟩
  invFun y j := ⟨y.val j, y.property.1 j, y.property.2 j⟩
  left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun :=
    (continuous_pi fun j ↦ continuous_subtypeVal.comp (continuous_apply j)).subtype_mk _
  continuous_invFun :=
    continuous_pi fun j ↦ ((continuous_apply j).comp continuous_subtypeVal).subtype_mk _

/-- The finite product `Fin M → unitInterval` has Lebesgue covering dimension at most `M`. -/
theorem hasCoveringDimLE_pi_unitInterval (M : ℕ) : HasCoveringDimLE (Fin M → I) M :=
  ((piUnitIntervalHomeomorphIcc M).hasCoveringDimLE M).mpr (hasCoveringDimLE_unitCube_pi M)

/-- Exact cover dimension of `Dynamics.unitCubeCover M`: $\dim(\mathcal{U}_M) = M + 1$. -/
theorem coverDim_unitCubeCover (M : ℕ) : coverDim (unitCubeCover M) = M + 1 := by
  refine le_antisymm (coverDim_le_of_hasCoveringDimLE (hasCoveringDimLE_pi_unitInterval M)
    (fun _ hU ↦ isOpen_mem_unitCubeCover hU) (iUnion_unitCubeCover_eq_univ M)) ?_
  obtain ⟨𝒱, h𝒱o, h𝒱c, h𝒱ref, h𝒱ord⟩ := exists_refinement_coverOrder_eq_coverDim
    (fun _ hU ↦ isOpen_mem_unitCubeCover hU) (iUnion_unitCubeCover_eq_univ M)
  rw [← h𝒱ord]
  refine coverOrder_ge_of_no_opposite_faces h𝒱o h𝒱c fun V hV j ⟨⟨x, hxV, hx0⟩, ⟨y, hyV, hy1⟩⟩ ↦ ?_
  obtain ⟨U, hU, hVU⟩ := h𝒱ref V hV; obtain ⟨b, rfl⟩ := mem_unitCubeCover_iff.mp hU
  have hxU := hVU hxV j; have hyU := hVU hyV j
  by_cases hbj : b j = true
  · simp only [hbj, ↓reduceIte] at hyU; linarith
  · simp only [hbj, Bool.false_eq_true, ↓reduceIte] at hxU; linarith

end CubicalCoverOrder

section ShiftAction

/-- Canonical continuous left translation shift action of a group $G$ on configurations $G \to K$,
defined by `(g • x) h = x (g⁻¹ * h)`. -/
@[instance_reducible]
def shiftMulAction (G K : Type*) [Group G] : MulAction G (G → K) where
  smul g x h := x (g⁻¹ * h)
  one_smul x := by funext h; change x ((1 : G)⁻¹ * h) = x h; simp
  mul_smul g₁ g₂ x := by
    funext h; change x ((g₁ * g₂)⁻¹ * h) = x (g₂⁻¹ * (g₁⁻¹ * h)); simp [mul_assoc]

/-- Pointwise evaluation of `Dynamics.shiftMulAction`. -/
@[simp, grind =]
theorem shiftMulAction_smul {G K : Type*} [Group G] (g : G) (x : G → K) (h : G) :
    @HSMul.hSMul G (G → K) (G → K) (@instHSMul G (G → K) (shiftMulAction G K).toSMul) g x h =
      x (g⁻¹ * h) := rfl

/-- The shift action `Dynamics.shiftMulAction G K` is continuous for every fixed group element. -/
theorem continuousConstSMul_shiftMulAction (G K : Type*) [Group G] [TopologicalSpace K] :
    @ContinuousConstSMul G (G → K) _ (shiftMulAction G K).toSMul := by
  let _ : MulAction G (G → K) := shiftMulAction G K
  exact ⟨fun g ↦ continuous_pi fun h ↦ continuous_apply (g⁻¹ * h)⟩

/-- Pulling back a finite open cover along a continuous map does not increase `coverDim`. -/
theorem coverDim_preimage_le {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf_cont : Continuous f) {𝒰 : Finset (Set Y)}
    (h𝒰o : ∀ U ∈ 𝒰, IsOpen U) (h𝒰c : (⋃ U ∈ 𝒰, U) = Set.univ) :
    let := Classical.decEq (Set X)
    coverDim (𝒰.image (f ⁻¹' ·)) ≤ coverDim 𝒰 := by
  classical
  obtain ⟨𝒱, h𝒱o, h𝒱c, h𝒱ref, h𝒱ord⟩ := exists_refinement_coverOrder_eq_coverDim h𝒰o h𝒰c
  rw [← h𝒱ord]
  have hpre_open : ∀ U ∈ 𝒰.image (f ⁻¹' ·), IsOpen U := fun U hU ↦ by
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hU; exact (h𝒰o W hW).preimage hf_cont
  have hpre_cov : (⋃ U ∈ 𝒰.image (f ⁻¹' ·), U) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    obtain ⟨W, hW, hfxW⟩ := Set.mem_iUnion₂.mp (h𝒰c ▸ Set.mem_univ (f x))
    exact Set.mem_iUnion₂.mpr ⟨f ⁻¹' W, Finset.mem_image_of_mem _ hW, hfxW⟩
  refine (coverDim_le_iff hpre_open hpre_cov).mpr ⟨𝒱.image (f ⁻¹' ·),
    fun W hW ↦ by obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW; exact (h𝒱o V hV).preimage hf_cont,
    Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨V, hV, hfxV⟩ := Set.mem_iUnion₂.mp (h𝒱c ▸ Set.mem_univ (f x))
      exact Set.mem_iUnion₂.mpr ⟨f ⁻¹' V, Finset.mem_image_of_mem _ hV, hfxV⟩,
    fun W hW ↦ by
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW; obtain ⟨U, hU, hVU⟩ := h𝒱ref V hV
      exact ⟨f ⁻¹' U, Finset.mem_image_of_mem _ hU, Set.preimage_mono hVU⟩,
    coverOrder_le_of_forall _ fun x ↦ ?_⟩
  have hfin : {V : Set Y | V ∈ 𝒱 ∧ f x ∈ V}.Finite := 𝒱.finite_toSet.subset fun _ h ↦ h.1
  have himg : {W : Set X | W ∈ 𝒱.image (f ⁻¹' ·) ∧ x ∈ W} ⊆
      (f ⁻¹' ·) '' {V : Set Y | V ∈ 𝒱 ∧ f x ∈ V} := fun W ⟨hW, hxW⟩ ↦ by
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW; exact ⟨V, ⟨hV, hxW⟩, rfl⟩
  exact (Set.ncard_le_ncard himg (hfin.image _)).trans
    ((Set.ncard_image_le hfin).trans (coverOrder_le_iff.mp le_rfl (f x)))

/-- If `f : X → Y` is continuous into a space with `HasCoveringDimLE Y d` and the pullback of an
open cover `𝒱` of `Y` refines `𝒰`, then `coverDim 𝒰 ≤ d + 1`. -/
theorem coverDim_le_of_continuous_factor_dim {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf_cont : Continuous f)
    {d : ℕ} (hdim : HasCoveringDimLE Y d) {𝒰 : Finset (Set X)} {𝒱 : Finset (Set Y)}
    (h𝒱o : ∀ V ∈ 𝒱, IsOpen V) (h𝒱c : (⋃ V ∈ 𝒱, V) = Set.univ)
    (href : ∀ V ∈ 𝒱, ∃ U ∈ 𝒰, f ⁻¹' V ⊆ U) : coverDim 𝒰 ≤ d + 1 := by
  classical
  have hpre_open : ∀ W ∈ 𝒱.image (f ⁻¹' ·), IsOpen W := fun W hW ↦ by
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW; exact (h𝒱o V hV).preimage hf_cont
  have hpre_cov : (⋃ W ∈ 𝒱.image (f ⁻¹' ·), W) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    obtain ⟨V, hV, hfxV⟩ := Set.mem_iUnion₂.mp (h𝒱c ▸ Set.mem_univ (f x))
    exact Set.mem_iUnion₂.mpr ⟨f ⁻¹' V, Finset.mem_image_of_mem _ hV, hfxV⟩
  refine (coverDim_mono_refinement hpre_open hpre_cov fun W hW ↦ ?_).trans
    ((coverDim_preimage_le hf_cont h𝒱o h𝒱c).trans (coverDim_le_of_hasCoveringDimLE hdim h𝒱o h𝒱c))
  obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW; exact href V hV

/-- Equivariant preimages commute with `Dynamics.finsetCoverJoin`. -/
theorem finsetCoverJoin_preimage_eq {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    [DecidableEq (Set X)] {f : X → Y} (hf_eq : ∀ g : G, ∀ x : X, f (g • x) = g • f x)
    (S : Finset G) (𝒰 : Finset (Set Y)) :
    finsetCoverJoin G S (𝒰.image (f ⁻¹' ·)) = (finsetCoverJoin G S 𝒰).image (f ⁻¹' ·) := by
  ext W; simp only [mem_finsetCoverJoin_iff, Finset.mem_image]
  constructor
  · rintro ⟨φ, hφ, rfl⟩; choose ψ hψU hψeq using fun g : S ↦ hφ g
    refine ⟨⋂ g : S, g.val⁻¹ • ψ g, ⟨ψ, hψU, rfl⟩, ?_⟩
    ext x; simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_smul_set_iff_inv_smul_mem, inv_inv]
    exact forall_congr' fun g ↦ by rw [← hψeq g, Set.mem_preimage, hf_eq]
  · rintro ⟨V, ⟨ψ, hψU, rfl⟩, rfl⟩
    refine ⟨fun g ↦ f ⁻¹' ψ g, fun g ↦ ⟨ψ g, hψU g, rfl⟩, ?_⟩
    ext x; simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_smul_set_iff_inv_smul_mem, inv_inv]
    exact forall_congr' fun g ↦ by rw [hf_eq]

/-- Any finite open cover of a compact subset `Y ⊆ G → K` is refined by the pullback of a finite
open cover on a finite coordinate set `E : Finset G`. -/
theorem exists_finset_open_refinement_product {G K : Type*} [TopologicalSpace K]
    {Y : Set (G → K)} (hY_comp : IsCompact Y)
    {𝒰 : Finset (Set Y)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U) (h𝒰c : (⋃ U ∈ 𝒰, U) = Set.univ) :
    ∃ (E : Finset G) (𝒲 : Finset (Set (E → K))),
      (∀ W ∈ 𝒲, IsOpen W) ∧ (∀ y : Y, ∃ W ∈ 𝒲, (fun e : E ↦ y.val e.val) ∈ W) ∧
      ∀ W ∈ 𝒲, ∃ U ∈ 𝒰, {y : Y | (fun e : E ↦ y.val e.val) ∈ W} ⊆ U := by
  classical
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hY_comp
  have hbasis : ∀ y : Y, ∃ (U : Set Y) (E : Finset G) (O : G → Set K), U ∈ 𝒰 ∧
      (∀ g ∈ E, IsOpen (O g)) ∧ (∀ g ∈ E, y.val g ∈ O g) ∧ {z : Y | ∀ g ∈ E, z.val g ∈ O g} ⊆ U :=
    fun y ↦ by
      obtain ⟨U, hU, hyU⟩ := Set.mem_iUnion₂.mp (h𝒰c ▸ Set.mem_univ y)
      obtain ⟨V, hV_open, hV_pre⟩ := isOpen_induced_iff.mp (h𝒰o U hU)
      have hmem : V ∈ 𝓝 y.val := hV_open.mem_nhds (by rwa [← hV_pre] at hyU)
      rw [nhds_pi, Filter.mem_pi] at hmem
      obtain ⟨J, hJ_fin, t, ht_nhds, ht_sub⟩ := hmem
      choose O hO_sub hO_open hyO using fun g ↦ mem_nhds_iff.mp (ht_nhds g)
      refine ⟨U, hJ_fin.toFinset, O, hU, fun g _ ↦ hO_open g, fun g _ ↦ hyO g, fun z hz ↦ ?_⟩
      have hzV : z.val ∈ V := ht_sub fun g hg ↦ hO_sub g (hz g (hJ_fin.mem_toFinset.mpr hg))
      rwa [← hV_pre]
  choose Uy Ey Oy hUy_mem hOy_open hyOy hOy_sub using hbasis
  let B : Y → Set Y := fun y ↦ {z : Y | ∀ g ∈ Ey y, z.val g ∈ Oy y g}
  have hB_open : ∀ y : Y, IsOpen (B y) := fun y ↦ by
    rw [show B y = ⋂ g ∈ Ey y, {z : Y | z.val g ∈ Oy y g} by ext z; simp [B]]
    exact isOpen_biInter_finset fun g hg ↦
      (hOy_open y g hg).preimage ((continuous_apply g).comp continuous_subtypeVal)
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover B hB_open
    (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hyOy y⟩)
  let E : Finset G := F.biUnion Ey
  let P : Y → Set (E → K) := fun y ↦ {w : E → K | ∀ e : E, e.val ∈ Ey y → w e ∈ Oy y e.val}
  refine ⟨E, F.image P, fun W hW ↦ ?_, fun y ↦ ?_, fun W hW ↦ ?_⟩
  · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hW
    rw [show P y = ⋂ e : E, if e.val ∈ Ey y then {w : E → K | w e ∈ Oy y e.val} else Set.univ by
      ext w; simp [P]]
    refine isOpen_iInter_of_finite fun e ↦ ?_
    by_cases he : e.val ∈ Ey y
    · simp only [he, ↓reduceIte]; exact (hOy_open y e.val he).preimage (continuous_apply e)
    · simp only [he, ↓reduceIte]; exact isOpen_univ
  · obtain ⟨y₀, hy₀F, hyB⟩ := Set.mem_iUnion₂.mp (hF_cov (Set.mem_univ y))
    exact ⟨P y₀, Finset.mem_image_of_mem P hy₀F, fun e he ↦ hyB e.val he⟩
  · obtain ⟨y₀, hy₀F, rfl⟩ := Finset.mem_image.mp hW
    exact ⟨Uy y₀, hUy_mem y₀, fun y hy ↦
      hOy_sub y₀ fun g hg ↦ hy ⟨g, Finset.mem_biUnion.mpr ⟨y₀, hy₀F, hg⟩⟩ hg⟩

end ShiftAction

end Dynamics
