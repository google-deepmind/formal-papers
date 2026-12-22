/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fredholm.Inessential
public import TauCeti.Analysis.Normed.Operator.Nuclear

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Fredholm.SmallPerturbation
import TauCeti.Analysis.Fredholm.Transpose
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.LocallyConvex.Transpose
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Analysis.Normed.Module.Dual.Quotient
import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.Analysis.Normed.Operator.NonlinearRightInverse
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# The Lebow--Schechter Lemma and Banach-Space Incomparability Notions

This module proves the Lebow--Schechter nuclear perturbation theorem for bounded linear operators
without closed range, deduces Kato's theorem that every strictly singular operator from a Banach
space is inessential, and develops total, essential, and projective incomparability:

1. **Lebow--Schechter nuclear perturbation theorem and Kato's inclusion**
   (`ContinuousLinearMap.exists_nuclear_norm_lt_not_cofg_closure`,
   `ContinuousLinearMap.IsStrictlySingular.isInessential`): for any $A \colon X \to Y$ between
   Banach spaces over $\mathbb{R}$ or $\mathbb{C}$ without closed range and $\varepsilon > 0$,
   there exists nuclear $B$ with $\|B\| < \varepsilon$ and nuclear gauge $< \varepsilon$ such that
   $\overline{\mathrm{ran}(A - B)}$ has infinite codimension in $Y$; hence every strictly singular
   $T \colon X \to Y$ from a Banach space is inessential.
2. **Total, essential, and projective incomparability** (`NormedSpace.IsTotallyIncomparable`,
   `NormedSpace.IsEssentiallyIncomparable`, `NormedSpace.IsProjectivelyIncomparable`), with
   subspace-operator and inessential characterizations, symmetry, the hierarchy
   `IsTotallyIncomparable → IsEssentiallyIncomparable → IsProjectivelyIncomparable`, congruence,
   complemented-subspace inheritance, left/right finite direct-sum stability, total incomparability
   of `ℓ¹(ℕ, 𝕜)` and `ℓ²(ℕ, 𝕜)`, and failure of projective self-incomparability on `ℓ²(ℕ, 𝕜)`.

## Main declarations

* `ContinuousLinearMap.exists_nuclear_norm_lt_not_cofg_closure`,
  `ContinuousLinearMap.IsStrictlySingular.isInessential`
* `NormedSpace.IsTotallyIncomparable`, `NormedSpace.IsEssentiallyIncomparable`,
  `NormedSpace.IsProjectivelyIncomparable`,
  `NormedSpace.isTotallyIncomparable_iff_forall_submodule_isStrictlySingular`,
  `NormedSpace.isEssentiallyIncomparable_iff_forall_isInessential`,
  `NormedSpace.IsTotallyIncomparable.isEssentiallyIncomparable`,
  `NormedSpace.IsEssentiallyIncomparable.isProjectivelyIncomparable`,
  `NormedSpace.IsTotallyIncomparable.symm`, `NormedSpace.IsEssentiallyIncomparable.symm`,
  `NormedSpace.IsProjectivelyIncomparable.symm`, `NormedSpace.isTotallyIncomparable_congr`,
  `NormedSpace.isEssentiallyIncomparable_congr`, `NormedSpace.isProjectivelyIncomparable_congr`,
  `NormedSpace.IsTotallyIncomparable.of_closedComplemented`,
  `NormedSpace.IsEssentiallyIncomparable.of_closedComplemented`,
  `NormedSpace.IsProjectivelyIncomparable.of_closedComplemented`,
  `NormedSpace.isTotallyIncomparable_prod_left_iff`,
  `NormedSpace.isTotallyIncomparable_prod_right_iff`,
  `NormedSpace.isEssentiallyIncomparable_prod_left_iff`,
  `NormedSpace.isEssentiallyIncomparable_prod_right_iff`,
  `NormedSpace.isTotallyIncomparable_l1_l2`, `NormedSpace.not_isProjectivelyIncomparable_l2_self`

## References

* Sanne ter Horst, Niels Jakob Laustsen, *Equivalence after extension and Schur coupling for
  Fredholm operators on Banach spaces*, arXiv:2210.16926 (2022) (source licensed under CC BY
  4.0).
-/

open Filter Set Topology
open scoped ENNReal NNReal lp

@[expose] public section

/-! ### 1. The Lebow--Schechter Theorem and Strictly Singular Inclusion -/

namespace ContinuousLinearMap

private lemma exists_unit_norm_lt_of_not_isClosed_range {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {L : E →L[𝕜] F} (hnc : ¬ IsClosed (L.range : Set F))
    {N : Submodule 𝕜 E} (hN_closed : IsClosed (N : Set E)) [FiniteDimensional 𝕜 (E ⧸ N)]
    {δ : ℝ} (hδ : 0 < δ) : ∃ u ∈ N, ‖u‖ = 1 ∧ ‖L u‖ < δ := by
  by_contra hno; push Not at hno
  have : CompleteSpace N := hN_closed.completeSpace_coe
  have hanti : AntilipschitzWith (Real.toNNReal (δ / 2)⁻¹) (L.domRestrict N) := by
    refine AntilipschitzWith.of_le_mul_dist fun x₁ x₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub,
      Real.coe_toNNReal _ (inv_nonneg.mpr (half_pos hδ).le)]
    set z : N := x₁ - x₂
    by_cases hz0 : z = 0; · simp [hz0]
    have hz_pos : 0 < ‖(z : E)‖ := norm_pos_iff.mpr fun h ↦ hz0 (Subtype.ext h)
    let u : E := ((‖(z : E)‖⁻¹ : ℝ) : 𝕜) • (z : E)
    have hLu : δ ≤ ‖(z : E)‖⁻¹ * ‖L z.val‖ := by
      simpa [u, map_smul, norm_smul] using hno u (N.smul_mem _ z.property)
        (by simp [u, norm_smul, inv_mul_cancel₀ hz_pos.ne'])
    have hbd : (δ / 2) * ‖z‖ ≤ ‖(L.domRestrict N) z‖ :=
      calc (δ / 2) * ‖z‖ ≤ (‖(z : E)‖⁻¹ * ‖L z.val‖) * ‖(z : E)‖ :=
            mul_le_mul_of_nonneg_right ((half_lt_self hδ).le.trans hLu) hz_pos.le
        _ = ‖(L.domRestrict N) z‖ := by field_simp [hz_pos.ne']; rfl
    calc ‖z‖ = (δ / 2)⁻¹ * ((δ / 2) * ‖z‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ (half_pos hδ).ne', one_mul]
      _ ≤ (δ / 2)⁻¹ * ‖(L.domRestrict N) z‖ :=
          mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (half_pos hδ).le)
  have hclemb := hanti.isClosedEmbedding (L.domRestrict N).uniformContinuous
  exact hnc ((L.isStrictMap_isClosed_range_iff_restrict N hN_closed).mpr
    ⟨hclemb.isStrictMap, hclemb.isClosed_range⟩).2

section LebowSchechter

variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

/-- **Lebow--Schechter nuclear perturbation theorem**: if `A : X →L[𝕜] Y` is a bounded linear
operator between Banach spaces over `ℝ` or `ℂ` whose range is not closed, then for every `ε > 0`
there exists a nuclear operator `B ∈ TauCeti.nuclearOperators 𝕜 X Y` with `‖B‖ < ε` and
`TauCeti.nuclearGauge 𝕜 X Y B < ENNReal.ofReal ε` such that the closure of `(A - B).range` has
infinite codimension in `Y`. -/
theorem exists_nuclear_norm_lt_not_cofg_closure (A : X →L[𝕜] Y)
    (hnc : ¬ IsClosed (A.range : Set Y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : X →L[𝕜] Y, B ∈ TauCeti.nuclearOperators 𝕜 X Y ∧ ‖B‖ < ε ∧
      TauCeti.nuclearGauge 𝕜 X Y B < ENNReal.ofReal ε ∧
      ¬ (Submodule.topologicalClosure (A - B).range).CoFG := by
  classical
  let A' : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X := precomp 𝕜 A
  have hA'_nc : ¬ IsClosed (A'.range : Set (StrongDual 𝕜 X)) := by
    rwa [A.isClosed_range_precomp_iff]
  let Data (n : ℕ) :=
    { p : (Fin n → Y) × (Fin n → StrongDual 𝕜 Y) //
      (∀ i j : Fin n, p.2 i (p.1 j) = if i = j then 1 else 0) ∧
      (∀ k : Fin n, ‖p.1 k‖ = 1) ∧ (∀ k : Fin n, ‖A' (p.2 k)‖ < ε / 2 ^ (k.val + 3)) }
  have hinit : Data 0 :=
    ⟨(Fin.elim0, Fin.elim0), fun i ↦ i.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0⟩
  have hnext : ∀ n (d : Data n), ∃ d' : Data (n + 1),
      (∀ i : Fin n, d'.val.1 i.castSucc = d.val.1 i) ∧
      (∀ i : Fin n, d'.val.2 i.castSucc = d.val.2 i) := by
    intro n ⟨⟨y, y'⟩, hbiorth, hy_norm, hy'_norm⟩
    let P : Y →L[𝕜] Y := ∑ j : Fin n, (y' j).smulRight (y j)
    let Q : Y →L[𝕜] Y := ContinuousLinearMap.id 𝕜 Y - P
    let C : ℝ := ‖Q‖ + 1; have hC_pos : 0 < C := by positivity
    let ann : Submodule 𝕜 (StrongDual 𝕜 Y) :=
      { carrier := {φ : StrongDual 𝕜 Y | ∀ i : Fin n, φ (y i) = 0}
        add_mem' := fun ha hb i ↦ by simp [ha i, hb i]
        zero_mem' := fun _ ↦ by simp, smul_mem' := fun _ _ ha i ↦ by simp [ha i] }
    have hann_closed : IsClosed (ann : Set (StrongDual 𝕜 Y)) := by
      rw [show (ann : Set (StrongDual 𝕜 Y)) =
          ⋂ i : Fin n, ((ContinuousLinearMap.apply 𝕜 𝕜 (y i)).ker : Set (StrongDual 𝕜 Y)) by
        ext φ; simp [ann]]
      exact isClosed_iInter fun i ↦ (ContinuousLinearMap.apply 𝕜 𝕜 (y i)).isClosed_ker
    have : FiniteDimensional 𝕜 (StrongDual 𝕜 Y ⧸ ann) := by
      let ev : StrongDual 𝕜 Y →ₗ[𝕜] (Fin n → 𝕜) :=
        { toFun := fun φ i ↦ φ (y i), map_add' := fun _ _ ↦ funext fun _ ↦ by simp
          map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
      exact Module.Finite.equiv ((show LinearMap.ker ev = ann by ext φ; simp [ev, ann, funext_iff])
        ▸ ev.quotKerEquivRange).symm
    let δ : ℝ := (ε / 2 ^ (n + 3)) / (2 * C)
    obtain ⟨φ, hφ_ann, hφ_norm, hφ_A'⟩ :=
      exists_unit_norm_lt_of_not_isClosed_range hA'_nc hann_closed (δ := δ) (by positivity)
    obtain ⟨z, hz_norm, hφz⟩ : ∃ z : Y, ‖z‖ = 1 ∧ (1 / 2 : ℝ) < ‖φ z‖ := by
      by_contra hno; push Not at hno
      have hle : ‖φ‖ ≤ 1 / 2 := opNorm_le_bound _ (by norm_num) fun z ↦ by
        by_cases hz : z = 0; · simp [hz]
        have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
        let z₀ : Y := ((‖z‖⁻¹ : ℝ) : 𝕜) • z
        have h1 : ‖z‖⁻¹ * ‖φ z‖ ≤ 1 / 2 :=
          by simpa [z₀, map_smul, norm_smul] using hno z₀ (by simp [z₀, norm_smul, hz_pos.ne'])
        calc ‖φ z‖ = (‖z‖⁻¹ * ‖φ z‖) * ‖z‖ := by field_simp [hz_pos.ne']
          _ ≤ (1 / 2) * ‖z‖ := mul_le_mul_of_nonneg_right h1 hz_pos.le
      linarith [hφ_norm]
    let w : Y := Q z
    have hw_norm_le : ‖w‖ ≤ ‖Q‖ := by simpa [hz_norm] using Q.le_opNorm z
    have hφw : φ w = φ z := by
      have hP : φ (P z) = 0 := by
        simp only [P, sum_apply, smulRight_apply, map_sum, map_smul, smul_eq_mul]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [hφ_ann j, mul_zero]
      change φ (z - P z) = φ z; rw [map_sub, hP, sub_zero]
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun hw0 ↦ by
      rw [hw0, map_zero] at hφw; linarith [show ‖φ z‖ = 0 by rw [← hφw, norm_zero]]
    let yn : Y := ((‖w‖⁻¹ : ℝ) : 𝕜) • w
    have hyn_norm : ‖yn‖ = 1 := by simp [yn, norm_smul, inv_mul_cancel₀ hw_pos.ne']
    have hyn_ker : ∀ i : Fin n, y' i yn = 0 := fun i ↦ by
      have hPy : y' i (P z) = y' i z := by
        simp only [P, sum_apply, smulRight_apply, map_sum, map_smul, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · simp [hbiorth i i]
        · intro j _ hji; simp [hbiorth i j, hji.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hQi : y' i w = 0 := by change y' i (z - P z) = 0; rw [map_sub, hPy, sub_self]
      simp [yn, map_smul, hQi]
    have hφyn_gt : 1 / (2 * C) < ‖φ yn‖ := by
      have hC_inv : C⁻¹ < ‖w‖⁻¹ := inv_strictAnti₀ hw_pos (hw_norm_le.trans_lt (lt_add_one _))
      calc 1 / (2 * C) = C⁻¹ * (1 / 2) := by field_simp
        _ < ‖w‖⁻¹ * (1 / 2) := mul_lt_mul_of_pos_right hC_inv (by norm_num)
        _ ≤ ‖w‖⁻¹ * ‖φ z‖ := mul_le_mul_of_nonneg_left hφz.le (inv_pos.mpr hw_pos).le
        _ = ‖φ yn‖ := by simp [yn, map_smul, hφw]
    have hφyn_ne : φ yn ≠ 0 := norm_ne_zero_iff.mp (lt_trans (by positivity) hφyn_gt).ne'
    let y'n : StrongDual 𝕜 Y := (φ yn)⁻¹ • φ
    have hy'n_yn : y'n yn = 1 := by simp [y'n, inv_mul_cancel₀ hφyn_ne]
    have hy'n_y : ∀ i : Fin n, y'n (y i) = 0 := fun i ↦ by simp [y'n, hφ_ann i]
    have hy'n_A' : ‖A' y'n‖ < ε / 2 ^ (n + 3) := by
      rw [show A' y'n = (φ yn)⁻¹ • A' φ by ext x; simp [A', y'n], norm_smul, norm_inv]
      have h2 : ‖φ yn‖⁻¹ < 2 * C := by
        rw [inv_lt_comm₀ (lt_trans (by positivity) hφyn_gt) (by positivity)]
        simpa [one_div] using hφyn_gt
      calc ‖φ yn‖⁻¹ * ‖A' φ‖ ≤ (2 * C) * ‖A' φ‖ := mul_le_mul_of_nonneg_right h2.le (norm_nonneg _)
        _ < (2 * C) * δ := mul_lt_mul_of_pos_left hφ_A' (by positivity)
        _ = ε / 2 ^ (n + 3) := by dsimp only [δ]; field_simp [(by positivity : 0 < 2 * C).ne']
    refine ⟨⟨(Fin.snoc y yn, Fin.snoc y' y'n), ?_, ?_, ?_⟩, fun _ ↦ by simp, fun _ ↦ by simp⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [hy'n_yn]
      · simp [hy'n_y j', (Fin.castSucc_lt_last j').ne']
      · simp [hyn_ker i', (Fin.castSucc_lt_last i').ne]
      · simp [hbiorth i' j']
    · exact fun k ↦ Fin.lastCases (by simp [hyn_norm]) (fun k' ↦ by simp [hy_norm k']) k
    · exact fun k ↦ Fin.lastCases (by simpa using hy'n_A') (fun k' ↦ by simpa using hy'_norm k') k
  let seq : ∀ n : ℕ, Data n := fun n ↦
    Nat.recOn n hinit fun k prev ↦ Classical.choose (hnext k prev)
  let y : ℕ → Y := fun k ↦ (seq (k + 1)).val.1 (Fin.last k)
  let y' : ℕ → StrongDual 𝕜 Y := fun k ↦ (seq (k + 1)).val.2 (Fin.last k)
  have hy_agree : ∀ n (i : Fin n), (seq n).val.1 i = y i.val := fun n ↦
    Nat.recOn n (fun i ↦ i.elim0) fun k ih i ↦ Fin.lastCases rfl
      (fun j ↦ by rw [(Classical.choose_spec (hnext k (seq k))).1 j, ih j]; rfl) i
  have hy'_agree : ∀ n (i : Fin n), (seq n).val.2 i = y' i.val := fun n ↦
    Nat.recOn n (fun i ↦ i.elim0) fun k ih i ↦ Fin.lastCases rfl
      (fun j ↦ by rw [(Classical.choose_spec (hnext k (seq k))).2 j, ih j]; rfl) i
  have hbiorth_nat : ∀ i j : ℕ, y' i (y j) = if i = j then 1 else 0 := fun i j ↦ by
    let m := max i j + 1
    have hi : i < m := Nat.lt_succ_of_le (le_max_left i j)
    have hj : j < m := Nat.lt_succ_of_le (le_max_right i j)
    have h := (seq m).property.1 ⟨i, hi⟩ ⟨j, hj⟩
    rw [hy'_agree m ⟨i, hi⟩, hy_agree m ⟨j, hj⟩] at h; simpa [Fin.ext_iff] using h
  let f : ℕ → StrongDual 𝕜 X := fun k ↦ A' (y' k)
  have hcost : ∀ k : ℕ, ‖f k‖ * ‖y k‖ < (ε / 4) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    rw [(seq (k + 1)).property.2.1 (Fin.last k), mul_one]
    have h1 : ‖A' (y' k)‖ < ε / 2 ^ (k + 3) := by
        simpa using (seq (k + 1)).property.2.2 (Fin.last k)
    rw [show ε / 2 ^ (k + 3) = (ε / 8) * (1 / 2 : ℝ) ^ k by rw [pow_add, one_div, inv_pow]; ring]
      at h1
    linarith [show (0 : ℝ) < (ε / 8) * (1 / 2 : ℝ) ^ k by positivity]
  have hsumm_cost : Summable fun k ↦ ‖f k‖ * ‖y k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ (hcost k).le)
      (summable_geometric_two.mul_left (ε / 4))
  have hsumm_op : Summable fun k ↦ (f k).smulRight (y k) :=
    Summable.of_norm_bounded hsumm_cost fun k ↦ (norm_smulRight_apply (f k) (y k)).le
  let B : X →L[𝕜] Y := ∑' k : ℕ, (f k).smulRight (y k)
  have htsum_cost_le : ∑' k : ℕ, ‖f k‖ * ‖y k‖ ≤ ε / 2 :=
    calc ∑' k : ℕ, ‖f k‖ * ‖y k‖ ≤ ∑' k : ℕ, (ε / 4) * (1 / 2 : ℝ) ^ k :=
          hsumm_cost.tsum_le_tsum (fun k ↦ (hcost k).le) (summable_geometric_two.mul_left _)
      _ = ε / 2 := by rw [tsum_mul_left, tsum_geometric_two]; ring
  have hB_hasSum : ∀ x : X, HasSum (fun k ↦ f k x • y k) (B x) := fun x ↦ by
    simpa [B] using (ContinuousLinearMap.apply 𝕜 Y x).hasSum hsumm_op.hasSum
  have hcost_enorm : ∑' k : ℕ, ‖f k‖ₑ * ‖y k‖ₑ = ENNReal.ofReal (∑' k : ℕ, ‖f k‖ * ‖y k‖) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm_cost]
    exact tsum_congr fun k ↦ by rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  have hB_gauge_lt : TauCeti.nuclearGauge 𝕜 X Y B < ENNReal.ofReal ε :=
    calc TauCeti.nuclearGauge 𝕜 X Y B ≤ ENNReal.ofReal (∑' k : ℕ, ‖f k‖ * ‖y k‖) :=
          hcost_enorm ▸ TauCeti.nuclearGauge_le_tsum_of_hasSum hB_hasSum
      _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal htsum_cost_le
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε)
  have hB_norm : ‖B‖ < ε := by
    have hle : ‖B‖ₑ ≤ TauCeti.nuclearGauge 𝕜 X Y B := by
      simpa only [eNorm_eq_nnNorm] using (TauCeti.nuclearGauge 𝕜 X Y).enorm_le B
    exact (ENNReal.ofReal_lt_ofReal_iff hε).1 (by rw [ofReal_norm]; exact hle.trans_lt hB_gauge_lt)
  refine ⟨B, TauCeti.nuclearGauge_lt_top_iff.1 (hB_gauge_lt.trans_le le_top),
    hB_norm, hB_gauge_lt, ?_⟩
  let W : Submodule 𝕜 Y := (A - B).range.topologicalClosure
  have hy'_vanish : ∀ (j : ℕ) (w : Y), w ∈ W → y' j w = 0 := fun j w hw ↦ by
    refine closure_minimal ?_ (y' j).isClosed_ker hw; rintro _ ⟨x, rfl⟩
    have hterm : (fun k ↦ y' j (f k x • y k)) = fun k ↦ if k = j then f j x else 0 := by
      ext k; rw [map_smul, smul_eq_mul, hbiorth_nat j k]
      rcases eq_or_ne k j with rfl | hkj; · simp
      · simp [hkj, hkj.symm]
    have hy'Bx : y' j (B x) = y' j (A x) :=
      ((y' j).hasSum (hB_hasSum x)).unique (hterm ▸ hasSum_ite_eq j (f j x))
    change y' j (A x - B x) = 0; rw [map_sub, hy'Bx, sub_self]
  intro hW_cofg; have : FiniteDimensional 𝕜 (Y ⧸ W) := hW_cofg
  let qy' : ℕ → Module.Dual 𝕜 (Y ⧸ W) := fun j ↦
    W.liftQ (y' j).toLinearMap (fun w hw ↦ hy'_vanish j w hw)
  have hli : LinearIndependent 𝕜 qy' := linearIndependent_iff'.mpr fun s c hsum i hi ↦ by
    have heval := congrArg (fun φ : Module.Dual 𝕜 (Y ⧸ W) ↦ φ (W.mkQ (y i))) hsum
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
      at heval
    have hterm : ∀ x ∈ s, c x * qy' x (W.mkQ (y i)) = if x = i then c i else 0 := fun x _ ↦ by
      change c x * y' x (y i) = _; rw [hbiorth_nat x i]; by_cases hxi : x = i <;> simp [hxi]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at heval; simpa [hi] using heval
  exact Infinite.not_finite hli.finite

end LebowSchechter

section StrictlySingularInessential

private lemma isClosed_range_and_finite_ker_id_sub {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] {V : X →L[𝕜] X}
    (hV : V.IsStrictlySingular) : IsClosed ((ContinuousLinearMap.id 𝕜 X - V).range : Set X) ∧
      FiniteDimensional 𝕜 (ContinuousLinearMap.id 𝕜 X - V).ker := by
  let A : X →L[𝕜] X := ContinuousLinearMap.id 𝕜 X - V
  have hker : FiniteDimensional 𝕜 A.ker := by
    by_contra hinf; exact hV A.ker A.isClosed_ker hinf ⟨1, zero_lt_one, fun x ↦ by
      have hx : V x.val = x.val := (sub_eq_zero.mp x.property).symm; simp [hx]⟩
  refine ⟨?_, hker⟩; by_contra hnc
  obtain ⟨M, hM⟩ := (Submodule.ClosedComplemented.of_finiteDimensional A.ker).exists_isTopCompl
  have hM_closed : IsClosed (M : Set X) := hM.symm.closedComplemented.isClosed
  have hsmall : ∀ (N : Submodule 𝕜 X), N ≤ M → IsClosed (N : Set X) →
      (N.comap M.subtype).CoFG → ∀ δ : ℝ, 0 < δ → ∃ u ∈ N, ‖u‖ = 1 ∧ ‖A u‖ < δ := by
    intro N _ hN_closed hN_cofg δ hδ
    have : FiniteDimensional 𝕜 (M ⧸ N.comap M.subtype) := hN_cofg
    let qMap : X →ₗ[𝕜] A.ker × (M ⧸ N.comap M.subtype) :=
      LinearMap.prod (A.ker.projectionOnto M hM.isCompl)
        ((N.comap M.subtype).mkQ.comp (M.projectionOnto A.ker hM.isCompl.symm))
    have hker_le_N : LinearMap.ker qMap ≤ N := fun x hx ↦ by
      have hp1 : A.ker.projectionOnto M hM.isCompl x = 0 := congrArg Prod.fst hx
      have hp2 : (N.comap M.subtype).mkQ (M.projectionOnto A.ker hM.isCompl.symm x) = 0 :=
        congrArg Prod.snd hx
      have hsum : (A.ker.projectionOnto M hM.isCompl x : X) +
          (M.projectionOnto A.ker hM.isCompl.symm x : X) = x :=
        Submodule.projection_add_projection_eq_self hM.isCompl x
      rw [hp1, ZeroMemClass.coe_zero, zero_add] at hsum
      have hmem : (M.projectionOnto A.ker hM.isCompl.symm x : X) ∈ N := by
        simpa [Submodule.Quotient.mk_eq_zero] using hp2
      rwa [← hsum]
    have hker_cofg : (LinearMap.ker qMap).CoFG := Module.Finite.equiv qMap.quotKerEquivRange.symm
    have : FiniteDimensional 𝕜 (X ⧸ N) := hker_cofg.of_le hker_le_N
    exact exists_unit_norm_lt_of_not_isClosed_range hnc hN_closed hδ
  obtain ⟨W, _, hW_closed, hW_inf, hAW⟩ :=
    exists_closed_inf_norm_le_of_small_on_cofg hM_closed hsmall (ε := 1 / 2) (by norm_num)
  refine hV W hW_closed hW_inf ⟨1 / 2, by norm_num, fun x ↦ ?_⟩
  have hx_norm : ‖(x : X)‖ = ‖x‖ := rfl
  have htri : ‖(x : X)‖ ≤ ‖V x.val‖ + ‖A x.val‖ := by
      simpa [A] using norm_add_le (V x.val) (x.val - V x.val)
  linarith [hAW x.val x.property]

private lemma exists_pos_not_finite_ker_of_surjective {𝕜 G H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G] [NormedAddCommGroup H]
    [NormedSpace 𝕜 H] [CompleteSpace H] {A₀ : G →L[𝕜] H} (hsurj : Function.Surjective A₀)
    (hker : ¬ FiniteDimensional 𝕜 A₀.ker) :
    ∃ δ > 0, ∀ A : G →L[𝕜] H, ‖A - A₀‖ < δ → ¬ FiniteDimensional 𝕜 A.ker := by
  obtain ⟨B, v, hB1, hvbound, hvsep⟩ := exists_seq_norm_le_one_le_norm_sub hker
  have hBpos : 0 < B := zero_lt_one.trans hB1
  let R := A₀.nonlinearRightInverseOfSurjective (LinearMap.range_eq_top.mpr hsurj)
  have hR : 0 < (R.nnNorm : ℝ) := by
    exact_mod_cast A₀.nonlinearRightInverseOfSurjective_nnNorm_pos
      (LinearMap.range_eq_top.mpr hsurj)
  refine ⟨(16 * B * (R.nnNorm : ℝ))⁻¹, by positivity, fun A hA hAker ↦ ?_⟩
  have hA_lt_inv : ‖A - A₀‖ < (R.nnNorm : ℝ)⁻¹ := hA.trans (inv_strictAnti₀ hR (by nlinarith))
  have ha : ApproximatesLinearOn (A : G → H) A₀ Set.univ ‖A - A₀‖₊ := fun x _ y _ ↦ by
    rw [show A x - A y - A₀ (x - y) = (A - A₀) (x - y) by simp only [map_sub, sub_apply]; abel]
    exact (A - A₀).le_opNorm _
  have hpos_diff : 0 < (R.nnNorm : ℝ)⁻¹ - ‖A - A₀‖ := sub_pos.mpr hA_lt_inv
  have hlift (x : A₀.ker) : ∃ z : A.ker, ‖(x : G) - (z : G)‖ ≤ (1 / (8 * B)) * ‖(x : G)‖ := by
    let h := A (x : G)
    have hh : ‖h‖ ≤ ‖A - A₀‖ * ‖(x : G)‖ := by
      rw [show h = (A - A₀) (x : G) by simp [h, show A₀ (x : G) = 0 from x.property]]
      exact (A - A₀).le_opNorm _
    let ε := ‖h‖ / ((R.nnNorm : ℝ)⁻¹ - ‖A - A₀‖)
    have hmem : h ∈ Metric.closedBall (A 0) (((R.nnNorm : ℝ)⁻¹ - (‖A - A₀‖₊ : ℝ)) * ε) := by
      rw [map_zero, Metric.mem_closedBall, dist_zero_right, coe_nnNorm]
      exact (mul_div_cancel₀ _ hpos_diff.ne').symm.le
    obtain ⟨y, hy_ball, hy_eq⟩ := ha.surjOn_closedBall_of_nonlinearRightInverse R
      (div_nonneg (norm_nonneg h) hpos_diff.le) (Set.subset_univ _) hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hy_ball
    refine ⟨⟨(x : G) - y, by rw [LinearMap.mem_ker, map_sub]; exact sub_eq_zero.mpr hy_eq.symm⟩, ?_⟩
    rw [sub_sub_cancel]
    have hdenom : (1 / 2) * (R.nnNorm : ℝ)⁻¹ ≤ (R.nnNorm : ℝ)⁻¹ - ‖A - A₀‖ := by
      have h2 : (16 * B * (R.nnNorm : ℝ))⁻¹ ≤ (16 * 1 * (R.nnNorm : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) (by nlinarith)
      have h3 : (16 * 1 * (R.nnNorm : ℝ))⁻¹ = (1 / 16) * (R.nnNorm : ℝ)⁻¹ := by field_simp
      linarith [hA.le, inv_pos.mpr hR]
    calc ‖y‖ ≤ ‖h‖ / ((R.nnNorm : ℝ)⁻¹ - ‖A - A₀‖) := hy_ball
      _ ≤ ((16 * B * (R.nnNorm : ℝ))⁻¹ * ‖(x : G)‖) / ((1 / 2) * (R.nnNorm : ℝ)⁻¹) := by
          gcongr; exact hh.trans (mul_le_mul_of_nonneg_right hA.le (norm_nonneg _))
      _ = (1 / (8 * B)) * ‖(x : G)‖ := by field_simp; ring
  choose z hz using fun n ↦ hlift (v n)
  have hz_close (n : ℕ) : ‖(v n : G) - (z n : G)‖ ≤ 1 / 8 :=
    (hz n).trans ((mul_le_mul_of_nonneg_left (hvbound n) (by positivity)).trans_eq (by field_simp))
  have hz_norm (n : ℕ) : ‖(z n : G)‖ ≤ B + 1 := by
    have htri := norm_sub_le (v n : G) ((v n : G) - (z n : G))
    have hv : ‖(v n : G)‖ ≤ B := hvbound n; rw [sub_sub_cancel] at htri; linarith [hz_close n]
  have hz_sep : Pairwise fun m n ↦ (3 / 4 : ℝ) ≤ ‖z m - z n‖ := fun m n hmn ↦ by
    have hsep : 1 ≤ ‖(v m : G) - (v n : G)‖ := hvsep hmn
    have htri : ‖(v m : G) - (v n : G)‖ ≤
        (‖(v m : G) - (z m : G)‖ + ‖(z m : G) - (z n : G)‖) + ‖(v n : G) - (z n : G)‖ := by
      rw [show (v m : G) - (v n : G) =
          ((v m : G) - (z m : G)) + ((z m : G) - (z n : G)) - ((v n : G) - (z n : G)) by abel]
      exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    have hzmzn : ‖z m - z n‖ = ‖(z m : G) - (z n : G)‖ := rfl
    linarith [hz_close m, hz_close n]
  have hz_bdd : Bornology.IsBounded (Set.range z) := Metric.isBounded_range_iff.mpr
    ⟨2 * (B + 1), fun m n ↦ (dist_eq_norm _ _).trans_le
      ((norm_sub_le (z m : G) (z n : G)).trans (by linarith [hz_norm m, hz_norm n]))⟩
  have : ProperSpace A.ker := FiniteDimensional.proper_rclike 𝕜 A.ker
  obtain ⟨_, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded hz_bdd fun n ↦ Set.mem_range_self n
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq (3 / 4) (by positivity)
  have hlt := hN (N + 1) (Nat.le_succ N); rw [dist_eq_norm] at hlt
  exact hlt.not_ge (hz_sep (hφ.injective.ne (Nat.succ_ne_self N)))

private lemma exists_pos_not_cofg_of_closed_finite_ker {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] {T : X →L[𝕜] X}
    (hclosed : IsClosed (T.range : Set X)) (hker : FiniteDimensional 𝕜 T.ker)
    (hcoker : ¬ T.range.CoFG) : ∃ δ > 0, ∀ B : X →L[𝕜] X, ‖B - T‖ < δ →
      FiniteDimensional 𝕜 B.ker → ¬ B.range.CoFG := by
  obtain ⟨M, hM⟩ := (Submodule.ClosedComplemented.of_finiteDimensional T.ker).exists_isTopCompl
  have : CompleteSpace M := hM.symm.closedComplemented.isClosed.completeSpace_coe
  let T₀ : M →L[𝕜] X := T.comp M.subtypeL
  have hT₀_ker : T₀.ker = ⊥ := LinearMap.ker_eq_bot'.mpr fun m hm ↦ by
    have hbot : (m : X) ∈ T.ker ⊓ M := ⟨hm, m.property⟩
    rw [hM.isCompl.inf_eq_bot, Submodule.mem_bot] at hbot; exact Subtype.ext hbot
  have hT₀_range : T₀.range = T.range := le_antisymm (by rintro _ ⟨m, rfl⟩; exact ⟨m.val, rfl⟩)
    (by rintro _ ⟨x, rfl⟩
        exact ⟨M.projectionOntoL T.ker hM.symm x, T.apply_projectionL_ker hM.symm x⟩)
  let A₀ : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 M := precomp 𝕜 T₀
  have hA₀_surj : Function.Surjective A₀ := LinearMap.range_eq_top.mp <| by
    rw [T₀.range_precomp_eq_orthogonalBilin_ker (hT₀_range ▸ hclosed), hT₀_ker]; ext φ; simp
  have hA₀_ker : ¬ FiniteDimensional 𝕜 A₀.ker := fun hfin ↦ by
    have : IsClosed (T.range : Set X) := hclosed
    have hker_eq : A₀.ker = T.range.orthogonalBilin (topDualPairing 𝕜 X).flip := by
      rw [T₀.ker_precomp_eq_orthogonalBilin_range, hT₀_range]
    have : Module.Finite 𝕜 (StrongDual 𝕜 (X ⧸ T.range)) := Module.Finite.equiv
      (T.range.quotientDualEquivAnnihilator.toLinearEquiv.trans
        (LinearEquiv.ofEq _ _ hker_eq.symm)).symm
    let ι : (X ⧸ T.range) →ₗ[𝕜] Module.Dual 𝕜 (StrongDual 𝕜 (X ⧸ T.range)) :=
      (coeLM 𝕜).comp (NormedSpace.inclusionInDoubleDual 𝕜 (X ⧸ T.range)).toLinearMap
    exact hcoker (Module.Finite.of_injective ι fun x y hxy ↦
      (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr fun f ↦ LinearMap.congr_fun hxy f)
  obtain ⟨δ, hδ, hstab⟩ := exists_pos_not_finite_ker_of_surjective hA₀_surj hA₀_ker
  refine ⟨δ, hδ, fun B hB hBker hBcoker ↦ ?_⟩
  let B₀ : M →L[𝕜] X := B.comp M.subtypeL
  have hnorm : ‖precomp 𝕜 B₀ - A₀‖ < δ := by
    rw [show precomp 𝕜 B₀ - A₀ = precomp 𝕜 ((B - T).comp M.subtypeL) by ext φ m; simp [A₀, B₀, T₀]]
    exact (norm_precomp_le _).trans_lt (lt_of_le_of_lt ((opNorm_comp_le (B - T) M.subtypeL).trans
      (mul_le_of_le_one_right (norm_nonneg _) (opNorm_le_bound _ zero_le_one fun m ↦ by simp))) hB)
  have : FiniteDimensional 𝕜 (X ⧸ M) :=
    Module.Finite.equiv (Submodule.quotientEquivOfIsCompl M T.ker hM.isCompl.symm).symm
  have hM_fred : M.subtypeL.IsFredholm := IsFredholm.of_finite_ker_coker M.subtypeL
    (by rw [show M.subtypeL.ker = ⊥ from LinearMap.ker_eq_bot.mpr Subtype.val_injective]
        infer_instance)
    (by rw [show M.subtypeL.range = M from Submodule.range_subtype M]; infer_instance)
  exact hstab (precomp 𝕜 B₀) hnorm
    ((IsFredholm.of_finite_ker_coker B hBker hBcoker).comp hM_fred).precomp.finite_ker

/-- **Kato's theorem**: every strictly singular operator from a Banach space over `ℝ` or `ℂ` into a
normed space is inessential. -/
theorem IsStrictlySingular.isInessential {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] {T : X →L[𝕜] Y} (hT : T.IsStrictlySingular) : T.IsInessential := fun S ↦ by
  let V : X →L[𝕜] X := S.comp T
  have hV : V.IsStrictlySingular := hT.clm_comp S
  let φ : ℝ → (X →L[𝕜] X) := fun t ↦ ContinuousLinearMap.id 𝕜 X - (t : 𝕜) • V
  have hφ_cont : Continuous φ :=
    Continuous.sub (f := fun _ : ℝ ↦ ContinuousLinearMap.id 𝕜 X) (g := fun t : ℝ ↦ (t : 𝕜) • V)
      continuous_const (Continuous.smul (f := fun t : ℝ ↦ (t : 𝕜)) (g := fun _ : ℝ ↦ V)
        RCLike.continuous_ofReal continuous_const)
  have hφ_ck : ∀ t : ℝ, IsClosed ((φ t).range : Set X) ∧ FiniteDimensional 𝕜 (φ t).ker :=
    fun t ↦ isClosed_range_and_finite_ker_id_sub (hV.smul (t : 𝕜))
  let U : Set ℝ := {t : ℝ | (φ t).range.CoFG}
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.mpr fun t ht ↦ by
    have hfred : (φ t).IsFredholm := .of_finite_ker_coker (φ t) (hφ_ck t).2 ht
    filter_upwards [hφ_cont.continuousAt.eventually hfred.eventually_isFredholm_and_index_eq]
      with s hs using hs.1.finite_coker
  have hU_compl_open : IsOpen Uᶜ := isOpen_iff_mem_nhds.mpr fun t ht ↦ by
    obtain ⟨δ, hδ, hball⟩ := exists_pos_not_cofg_of_closed_finite_ker (hφ_ck t).1 (hφ_ck t).2 ht
    filter_upwards [hφ_cont.continuousAt.eventually (Metric.ball_mem_nhds (φ t) hδ)] with s hs
      using hball (φ s) (by simpa [dist_eq_norm] using hs) (hφ_ck s).2
  have h0 : (0 : ℝ) ∈ U := by
    change (φ 0).range.CoFG; rw [show φ 0 = ContinuousLinearMap.id 𝕜 X by simp [φ]]
    exact ContinuousLinearMap.IsFredholm.id.finite_coker
  have h1 : (1 : ℝ) ∈ U :=
    (IsClopen.eq_univ ⟨isOpen_compl_iff.mp hU_compl_open, hU_open⟩ ⟨0, h0⟩) ▸ Set.mem_univ 1
  have hφ1 : φ 1 = ContinuousLinearMap.id 𝕜 X - S.comp T := by simp [φ, V]
  exact .of_finite_ker_coker _ (hφ1 ▸ (hφ_ck 1).2) (hφ1 ▸ h1)

end StrictlySingularInessential

end ContinuousLinearMap

/-! ### 2. Banach-Space Incomparability Notions -/

namespace NormedSpace

section Defs

/-- Two topological modules `X` and `Y` over `𝕜` are **totally incomparable** if no closed
infinite-dimensional subspace `M ≤ X` admits a closed linear topological embedding into `Y`. -/
def IsTotallyIncomparable (𝕜 X Y : Type*) [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] [AddCommMonoid Y] [Module 𝕜 Y] [TopologicalSpace Y] : Prop :=
  ∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → ¬ Module.Finite 𝕜 M →
    ¬ ∃ f : M →L[𝕜] Y, Topology.IsClosedEmbedding f

/-- Definitional unfolding of `NormedSpace.IsTotallyIncomparable`. -/
theorem isTotallyIncomparable_def (𝕜 X Y : Type*) [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] [AddCommMonoid Y] [Module 𝕜 Y] [TopologicalSpace Y] :
    IsTotallyIncomparable 𝕜 X Y ↔ ∀ M : Submodule 𝕜 X, IsClosed (M : Set X) →
      ¬ Module.Finite 𝕜 M → ¬ ∃ f : M →L[𝕜] Y, Topology.IsClosedEmbedding f := Iff.rfl

/-- Characterization of `NormedSpace.IsTotallyIncomparable`. -/
@[simp, grind =]
theorem isTotallyIncomparable_iff (𝕜 X Y : Type*) [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] [AddCommMonoid Y] [Module 𝕜 Y] [TopologicalSpace Y] :
    IsTotallyIncomparable 𝕜 X Y ↔ ∀ M : Submodule 𝕜 X, IsClosed (M : Set X) →
      ¬ Module.Finite 𝕜 M → ¬ ∃ f : M →L[𝕜] Y, Topology.IsClosedEmbedding f := Iff.rfl

/-- Two topological modules `X` and `Y` over a nontrivially normed field `𝕜` are **essentially
incomparable** if `id_X - S.comp T` is Fredholm for all `S : Y →L[𝕜] X` and `T : X →L[𝕜] Y`. -/
def IsEssentiallyIncomparable (𝕜 X Y : Type*) [NontriviallyNormedField 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X] [AddCommGroup Y] [Module 𝕜 Y]
    [TopologicalSpace Y] : Prop :=
  ∀ (S : Y →L[𝕜] X) (T : X →L[𝕜] Y), (ContinuousLinearMap.id 𝕜 X - S.comp T).IsFredholm

/-- Definitional unfolding of `NormedSpace.IsEssentiallyIncomparable`. -/
theorem isEssentiallyIncomparable_def (𝕜 X Y : Type*) [NontriviallyNormedField 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X] [AddCommGroup Y] [Module 𝕜 Y]
    [TopologicalSpace Y] : IsEssentiallyIncomparable 𝕜 X Y ↔
      ∀ (S : Y →L[𝕜] X) (T : X →L[𝕜] Y), (ContinuousLinearMap.id 𝕜 X - S.comp T).IsFredholm :=
  Iff.rfl

/-- Characterization of `NormedSpace.IsEssentiallyIncomparable`. -/
@[simp, grind =]
theorem isEssentiallyIncomparable_iff (𝕜 X Y : Type*) [NontriviallyNormedField 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X] [AddCommGroup Y] [Module 𝕜 Y]
    [TopologicalSpace Y] : IsEssentiallyIncomparable 𝕜 X Y ↔
      ∀ (S : Y →L[𝕜] X) (T : X →L[𝕜] Y), (ContinuousLinearMap.id 𝕜 X - S.comp T).IsFredholm :=
  Iff.rfl

/-- `X` and `Y` are essentially incomparable iff every continuous linear map `T : X →L[𝕜] Y` is
inessential. -/
theorem isEssentiallyIncomparable_iff_forall_isInessential (𝕜 X Y : Type*)
    [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] :
    IsEssentiallyIncomparable 𝕜 X Y ↔ ∀ T : X →L[𝕜] Y, T.IsInessential := forall_comm

/-- Two topological modules `X` and `Y` over `𝕜` are **projectively incomparable** if no
infinite-dimensional topologically complemented subspace of `X` is continuously linearly isomorphic
to a topologically complemented subspace of `Y`. -/
def IsProjectivelyIncomparable (𝕜 X Y : Type*) [Ring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] : Prop :=
  ∀ (M : Submodule 𝕜 X) (N : Submodule 𝕜 Y),
    M.ClosedComplemented → N.ClosedComplemented → ¬ Module.Finite 𝕜 M → IsEmpty (M ≃L[𝕜] N)

/-- Definitional unfolding of `NormedSpace.IsProjectivelyIncomparable`. -/
theorem isProjectivelyIncomparable_def (𝕜 X Y : Type*) [Ring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] :
    IsProjectivelyIncomparable 𝕜 X Y ↔ ∀ (M : Submodule 𝕜 X) (N : Submodule 𝕜 Y),
      M.ClosedComplemented → N.ClosedComplemented → ¬ Module.Finite 𝕜 M → IsEmpty (M ≃L[𝕜] N) :=
  Iff.rfl

/-- Characterization of `NormedSpace.IsProjectivelyIncomparable`. -/
@[simp, grind =]
theorem isProjectivelyIncomparable_iff (𝕜 X Y : Type*) [Ring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] :
    IsProjectivelyIncomparable 𝕜 X Y ↔ ∀ (M : Submodule 𝕜 X) (N : Submodule 𝕜 Y),
      M.ClosedComplemented → N.ClosedComplemented → ¬ Module.Finite 𝕜 M → IsEmpty (M ≃L[𝕜] N) :=
  Iff.rfl

end Defs

/-! ### 3. Symmetry, Hierarchy, Congruence, Subspaces, and Direct Sums -/

section TopologicalGeneral

private theorem isTotallyIncomparable_congr_imp {𝕜 X₁ X₂ Y₁ Y₂ : Type*} [Semiring 𝕜]
    [AddCommMonoid X₁] [Module 𝕜 X₁] [TopologicalSpace X₁] [AddCommMonoid X₂] [Module 𝕜 X₂]
    [TopologicalSpace X₂] [AddCommMonoid Y₁] [Module 𝕜 Y₁] [TopologicalSpace Y₁]
    [AddCommMonoid Y₂] [Module 𝕜 Y₂] [TopologicalSpace Y₂]
    (eX : X₁ ≃L[𝕜] X₂) (eY : Y₁ ≃L[𝕜] Y₂) (h : IsTotallyIncomparable 𝕜 X₁ Y₁) :
    IsTotallyIncomparable 𝕜 X₂ Y₂ := fun M hM_closed hM_inf ⟨f, hf⟩ ↦ by
  let M₁ : Submodule 𝕜 X₁ := M.comap eX.toLinearMap
  let eM : M₁ ≃L[𝕜] M :=
    { toFun := fun x ↦ ⟨eX x.val, x.property⟩, invFun := fun y ↦ ⟨eX.symm y.val, by simp [M₁]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add eX x.val y.val)
      map_smul' := fun c x ↦ Subtype.ext (map_smul eX c x.val)
      left_inv := fun x ↦ Subtype.ext (eX.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (eX.apply_symm_apply y.val)
      continuous_toFun := by
        refine Continuous.subtype_mk (eX.continuous.comp continuous_subtypeVal) _
      continuous_invFun := by
        refine Continuous.subtype_mk (eX.symm.continuous.comp continuous_subtypeVal) _ }
  exact h M₁ (hM_closed.preimage eX.continuous)
    (fun _ ↦ hM_inf (Module.Finite.equiv eM.toLinearEquiv))
    ⟨(eY.symm : Y₂ →L[𝕜] Y₁).comp (f.comp (eM : M₁ →L[𝕜] M)),
      eY.symm.toHomeomorph.isClosedEmbedding.comp (hf.comp eM.toHomeomorph.isClosedEmbedding)⟩

/-- Congruence of total incomparability under continuous linear equivalences. -/
theorem isTotallyIncomparable_congr {𝕜 X₁ X₂ Y₁ Y₂ : Type*} [Semiring 𝕜]
    [AddCommMonoid X₁] [Module 𝕜 X₁] [TopologicalSpace X₁] [AddCommMonoid X₂] [Module 𝕜 X₂]
    [TopologicalSpace X₂] [AddCommMonoid Y₁] [Module 𝕜 Y₁] [TopologicalSpace Y₁]
    [AddCommMonoid Y₂] [Module 𝕜 Y₂] [TopologicalSpace Y₂]
    (eX : X₁ ≃L[𝕜] X₂) (eY : Y₁ ≃L[𝕜] Y₂) :
    IsTotallyIncomparable 𝕜 X₁ Y₁ ↔ IsTotallyIncomparable 𝕜 X₂ Y₂ :=
  ⟨isTotallyIncomparable_congr_imp eX eY, isTotallyIncomparable_congr_imp eX.symm eY.symm⟩

private theorem isEssentiallyIncomparable_congr_imp {𝕜 X₁ X₂ Y₁ Y₂ : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup X₁] [Module 𝕜 X₁] [TopologicalSpace X₁]
    [IsTopologicalAddGroup X₁] [AddCommGroup X₂] [Module 𝕜 X₂] [TopologicalSpace X₂]
    [IsTopologicalAddGroup X₂] [AddCommGroup Y₁] [Module 𝕜 Y₁] [TopologicalSpace Y₁]
    [AddCommGroup Y₂] [Module 𝕜 Y₂] [TopologicalSpace Y₂]
    (eX : X₁ ≃L[𝕜] X₂) (eY : Y₁ ≃L[𝕜] Y₂) (h : IsEssentiallyIncomparable 𝕜 X₁ Y₁) :
    IsEssentiallyIncomparable 𝕜 X₂ Y₂ := fun S T ↦ by
  let S₁ : Y₁ →L[𝕜] X₁ := (eX.symm : X₂ →L[𝕜] X₁).comp (S.comp (eY : Y₁ →L[𝕜] Y₂))
  let T₁ : X₁ →L[𝕜] Y₁ := (eY.symm : Y₂ →L[𝕜] Y₁).comp (T.comp (eX : X₁ →L[𝕜] X₂))
  have hfac : ContinuousLinearMap.id 𝕜 X₂ - S.comp T = (eX : X₁ →L[𝕜] X₂).comp
      ((ContinuousLinearMap.id 𝕜 X₁ - S₁.comp T₁).comp (eX.symm : X₂ →L[𝕜] X₁)) := by
    ext x; simp [S₁, T₁]
  exact hfac ▸ ((h S₁ T₁).comp_equiv eX.symm).equiv_comp eX

/-- Congruence of essential incomparability under continuous linear equivalences. -/
theorem isEssentiallyIncomparable_congr {𝕜 X₁ X₂ Y₁ Y₂ : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup X₁] [Module 𝕜 X₁] [TopologicalSpace X₁] [IsTopologicalAddGroup X₁]
    [AddCommGroup X₂] [Module 𝕜 X₂] [TopologicalSpace X₂] [IsTopologicalAddGroup X₂]
    [AddCommGroup Y₁] [Module 𝕜 Y₁] [TopologicalSpace Y₁] [AddCommGroup Y₂] [Module 𝕜 Y₂]
    [TopologicalSpace Y₂] (eX : X₁ ≃L[𝕜] X₂) (eY : Y₁ ≃L[𝕜] Y₂) :
    IsEssentiallyIncomparable 𝕜 X₁ Y₁ ↔ IsEssentiallyIncomparable 𝕜 X₂ Y₂ :=
  ⟨isEssentiallyIncomparable_congr_imp eX eY, isEssentiallyIncomparable_congr_imp eX.symm eY.symm⟩

private theorem isProjectivelyIncomparable_congr_imp {𝕜 X₁ X₂ Y₁ Y₂ : Type*} [Ring 𝕜]
    [AddCommGroup X₁] [Module 𝕜 X₁] [TopologicalSpace X₁] [AddCommGroup X₂] [Module 𝕜 X₂]
    [TopologicalSpace X₂] [AddCommGroup Y₁] [Module 𝕜 Y₁] [TopologicalSpace Y₁]
    [AddCommGroup Y₂] [Module 𝕜 Y₂] [TopologicalSpace Y₂]
    (eX : X₁ ≃L[𝕜] X₂) (eY : Y₁ ≃L[𝕜] Y₂) (h : IsProjectivelyIncomparable 𝕜 X₁ Y₁) :
    IsProjectivelyIncomparable 𝕜 X₂ Y₂ := fun M N hM hN hM_inf ↦ ⟨fun eMN ↦ by
  let eM := eX.symm.submoduleMap M
  exact (h _ _ (hM.map eX.symm) (hN.map eY.symm)
    fun _ ↦ hM_inf (Module.Finite.equiv eM.symm.toLinearEquiv)).false
    (eM.symm.trans (eMN.trans (eY.symm.submoduleMap N)))⟩

/-- Congruence of projective incomparability under continuous linear equivalences. -/
theorem isProjectivelyIncomparable_congr {𝕜 X₁ X₂ Y₁ Y₂ : Type*} [Ring 𝕜]
    [AddCommGroup X₁] [Module 𝕜 X₁] [TopologicalSpace X₁] [AddCommGroup X₂] [Module 𝕜 X₂]
    [TopologicalSpace X₂] [AddCommGroup Y₁] [Module 𝕜 Y₁] [TopologicalSpace Y₁]
    [AddCommGroup Y₂] [Module 𝕜 Y₂] [TopologicalSpace Y₂]
    (eX : X₁ ≃L[𝕜] X₂) (eY : Y₁ ≃L[𝕜] Y₂) :
    IsProjectivelyIncomparable 𝕜 X₁ Y₁ ↔ IsProjectivelyIncomparable 𝕜 X₂ Y₂ :=
  ⟨isProjectivelyIncomparable_congr_imp eX eY, isProjectivelyIncomparable_congr_imp eX.symm eY.symm⟩

/-- **Hierarchy of Banach-space incomparability (2)**: essential incomparability implies
projective incomparability. -/
theorem IsEssentiallyIncomparable.isProjectivelyIncomparable {𝕜 X Y : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]
    (h : IsEssentiallyIncomparable 𝕜 X Y) : IsProjectivelyIncomparable 𝕜 X Y := by
  intro M N ⟨PM, hPM⟩ ⟨PN, hPN⟩ hM_inf; refine ⟨fun e ↦ ?_⟩
  let T : X →L[𝕜] Y := N.subtypeL.comp ((e : M →L[𝕜] N).comp PM)
  let S : Y →L[𝕜] X := M.subtypeL.comp ((e.symm : N →L[𝕜] M).comp PN)
  have := (h S T).finite_ker
  have hM_le_ker : M ≤ (ContinuousLinearMap.id 𝕜 X - S.comp T).ker := fun x hx ↦ by
    change x - S (T x) = 0; have hPMx := hPM ⟨x, hx⟩; have hPNx := hPN (e ⟨x, hx⟩)
    rw [show S (T x) = x by simp [S, T, hPMx, hPNx], sub_self]
  exact hM_inf (Module.Finite.of_injective (Submodule.inclusion hM_le_ker)
    (Submodule.inclusion_injective _))

private def mapSubtypeEquiv {𝕜 E : Type*} [Semiring 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    (M : Submodule 𝕜 E) (K : Submodule 𝕜 M) : K ≃L[𝕜] K.map M.subtype where
  toFun x := ⟨x.val.val, x.val, x.property, rfl⟩
  invFun y := ⟨⟨y.val, by obtain ⟨z, _, hzy⟩ := y.property; exact hzy ▸ z.property⟩, by
    obtain ⟨z, hz, hzy⟩ := y.property; have h1 : (⟨y.val, hzy ▸ z.property⟩ : M) = z :=
        Subtype.ext hzy.symm
    rwa [h1]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (M.subtypeL.continuous.comp continuous_subtypeVal) _
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk continuous_subtypeVal _) _

private lemma closedComplemented_map_subtype {𝕜 E : Type*} [Ring 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {M : Submodule 𝕜 E}
    (hM : M.ClosedComplemented) {K : Submodule 𝕜 M} (hK : K.ClosedComplemented) :
    (K.map M.subtype).ClosedComplemented := by
  obtain ⟨PM, hPM⟩ := hM; obtain ⟨PK, hPK⟩ := hK
  refine ⟨(mapSubtypeEquiv M K : K →L[𝕜] K.map M.subtype).comp (PK.comp PM), fun y ↦ ?_⟩
  obtain ⟨z, hz, hzy⟩ := y.property; have hyz : y.val = z.val := hzy.symm
  have h1 : PM y.val = z := hyz ▸ hPM z; have h2 : PK (PM y.val) = ⟨z, hz⟩ := h1 ▸ hPK ⟨z, hz⟩
  apply Subtype.ext; change ((mapSubtypeEquiv M K) (PK (PM y.val))).val =
      y.val; rw [h2]; exact hyz.symm

/-- Symmetry of projective incomparability. -/
theorem IsProjectivelyIncomparable.symm {𝕜 X Y : Type*} [Ring 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [AddCommGroup Y] [Module 𝕜 Y]
    [TopologicalSpace Y] (h : IsProjectivelyIncomparable 𝕜 X Y) :
    IsProjectivelyIncomparable 𝕜 Y X :=
  fun N M hN hM hN_inf ↦ ⟨fun e ↦
    (h M N hM hN fun _ ↦ hN_inf (Module.Finite.equiv e.symm.toLinearEquiv)).false e.symm⟩

/-- Complemented-subspace inheritance for projective incomparability. -/
theorem IsProjectivelyIncomparable.of_closedComplemented {𝕜 X Y : Type*} [Ring 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [AddCommGroup Y] [Module 𝕜 Y]
    [TopologicalSpace Y] {M : Submodule 𝕜 X} {N : Submodule 𝕜 Y}
    (h : IsProjectivelyIncomparable 𝕜 X Y) (hM : M.ClosedComplemented) (hN : N.ClosedComplemented) :
    IsProjectivelyIncomparable 𝕜 M N := fun K L hK hL hK_inf ↦ ⟨fun eKL ↦ by
  let eK := mapSubtypeEquiv M K
  exact (h _ _ (closedComplemented_map_subtype hM hK) (closedComplemented_map_subtype hN hL)
    fun _ ↦ hK_inf (Module.Finite.equiv eK.symm.toLinearEquiv)).false
    (eK.symm.trans (eKL.trans (mapSubtypeEquiv N L)))⟩

/-- Closed-subspace inheritance for total incomparability. -/
theorem IsTotallyIncomparable.of_isClosed {𝕜 X Y : Type*} [Semiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X] [AddCommMonoid Y] [Module 𝕜 Y]
    [TopologicalSpace Y] {M : Submodule 𝕜 X} {N : Submodule 𝕜 Y} (h : IsTotallyIncomparable 𝕜 X Y)
    (hM : IsClosed (M : Set X)) (hN : IsClosed (N : Set Y)) :
    IsTotallyIncomparable 𝕜 M N := fun K hK_closed hK_inf ⟨f, hf⟩ ↦ by
  have hK'_closed : IsClosed ((K.map M.subtype : Submodule 𝕜 X) : Set X) := by
    convert hM.isClosedEmbedding_subtypeVal.isClosedMap (K : Set M) hK_closed; ext x; simp
  let eK := mapSubtypeEquiv M K
  exact h _ hK'_closed (fun _ ↦ hK_inf (Module.Finite.equiv eK.symm.toLinearEquiv))
    ⟨N.subtypeL.comp (f.comp (eK.symm : _ →L[𝕜] K)),
      hN.isClosedEmbedding_subtypeVal.comp (hf.comp eK.symm.toHomeomorph.isClosedEmbedding)⟩

/-- Complemented-subspace inheritance for total incomparability. -/
theorem IsTotallyIncomparable.of_closedComplemented {𝕜 X Y : Type*} [Ring 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousSub X] [T1Space X]
    [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] [ContinuousSub Y] [T1Space Y]
    {M : Submodule 𝕜 X} {N : Submodule 𝕜 Y} (h : IsTotallyIncomparable 𝕜 X Y)
    (hM : M.ClosedComplemented) (hN : N.ClosedComplemented) :
    IsTotallyIncomparable 𝕜 M N := h.of_isClosed hM.isClosed hN.isClosed

private def topCLE (𝕜 M : Type*) [Semiring 𝕜] [AddCommMonoid M] [Module 𝕜 M] [TopologicalSpace M] :
    (⊤ : Submodule 𝕜 M) ≃L[𝕜] M where
  toLinearEquiv := Submodule.topEquiv
  continuous_toFun := continuous_subtypeVal
  continuous_invFun := by refine Continuous.subtype_mk continuous_id _

end TopologicalGeneral

section DomainBanach

variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- If `X` and `Y` are totally incomparable and `X` is a Banach space, then every bounded linear
operator `T : X →L[𝕜] Y` is strictly singular. -/
theorem IsTotallyIncomparable.isStrictlySingular (h : IsTotallyIncomparable 𝕜 X Y)
    (T : X →L[𝕜] Y) : T.IsStrictlySingular := by
  rw [ContinuousLinearMap.isStrictlySingular_iff_not_isClosedEmbedding]
  exact fun M hM_closed hM_inf hemb ↦ h M hM_closed hM_inf ⟨T.comp M.subtypeL, hemb⟩

/-- Subspace-operator characterization of `IsTotallyIncomparable` when `X` is a Banach space:
`X` and `Y` are totally incomparable iff for every closed subspace `M ≤ X`, every continuous linear
operator `T : M →L[𝕜] Y` is strictly singular. -/
theorem isTotallyIncomparable_iff_forall_submodule_isStrictlySingular :
    IsTotallyIncomparable 𝕜 X Y ↔
      ∀ (M : Submodule 𝕜 X), IsClosed (M : Set X) → ∀ T : M →L[𝕜] Y, T.IsStrictlySingular := by
  refine ⟨fun h M hM T ↦ ?_, fun h M hM hM_inf ⟨f, hf⟩ ↦ ?_⟩
  · have : CompleteSpace M := hM.completeSpace_coe
    exact ((isTotallyIncomparable_congr (.refl 𝕜 M) (topCLE 𝕜 Y)).mp
      (h.of_isClosed hM
        (isClosed_univ : IsClosed ((⊤ : Submodule 𝕜 Y) : Set Y)))).isStrictlySingular T
  · have : CompleteSpace M := hM.completeSpace_coe
    exact ((ContinuousLinearMap.isStrictlySingular_iff_not_isClosedEmbedding f).mp (h M hM f)) ⊤
      isClosed_univ (fun _ ↦ hM_inf (Module.Finite.equiv (topCLE 𝕜 M).toLinearEquiv))
      (hf.comp (topCLE 𝕜 M).toHomeomorph.isClosedEmbedding)

/-- **Hierarchy of Banach-space incomparability (1)**: total incomparability implies essential
incomparability whenever `X` is a Banach space. -/
theorem IsTotallyIncomparable.isEssentiallyIncomparable (h : IsTotallyIncomparable 𝕜 X Y) :
    IsEssentiallyIncomparable 𝕜 X Y :=
  (isEssentiallyIncomparable_iff_forall_isInessential 𝕜 X Y).mpr
    fun T ↦ (h.isStrictlySingular T).isInessential

/-- Complemented-subspace inheritance for essential incomparability when `X` is a Banach space. -/
theorem IsEssentiallyIncomparable.of_closedComplemented {M : Submodule 𝕜 X} {N : Submodule 𝕜 Y}
    (h : IsEssentiallyIncomparable 𝕜 X Y)
    (hM : M.ClosedComplemented) (hN : N.ClosedComplemented) :
    IsEssentiallyIncomparable 𝕜 M N := by
  have : CompleteSpace M := hM.isClosed.completeSpace_coe
  obtain ⟨PM, hPM⟩ := hM; obtain ⟨PN, hPN⟩ := hN; intro S T
  let S_ext : Y →L[𝕜] X := M.subtypeL.comp (S.comp PN)
  let T_ext : X →L[𝕜] Y := N.subtypeL.comp (T.comp PM)
  have hcomp : S_ext.comp T_ext = M.subtypeL.comp ((S.comp T).comp PM) := by
    ext x; simp [S_ext, T_ext, hPN (T (PM x))]
  have hfred : (ContinuousLinearMap.id 𝕜 X - M.subtypeL.comp ((S.comp T).comp PM)).IsFredholm :=
    hcomp ▸ h S_ext T_ext
  let A : M →L[𝕜] M := ContinuousLinearMap.id 𝕜 M - S.comp T
  let B : X →L[𝕜] X := ContinuousLinearMap.id 𝕜 X - M.subtypeL.comp ((S.comp T).comp PM)
  have hker_eq : A.ker.map M.subtype = B.ker := by
    ext x; constructor
    · rintro ⟨m, hm, rfl⟩; have hAm : m - S (T m) = 0 := hm
      change m.val - (S (T (PM m.val))).val = 0; rw [hPM m]; exact congrArg Subtype.val hAm
    · intro hx; have hBx : x - (S (T (PM x))).val = 0 := hx
      have hxM : x ∈ M := (sub_eq_zero.mp hBx) ▸ (S (T (PM x))).property
      refine ⟨⟨x, hxM⟩, Subtype.ext ?_, rfl⟩
      change x - (S (T ⟨x, hxM⟩)).val = 0; simpa [hPM ⟨x, hxM⟩] using hBx
  have : FiniteDimensional 𝕜 B.ker := hfred.finite_ker
  have hkerA : FiniteDimensional 𝕜 A.ker := by
    have : FiniteDimensional 𝕜 (A.ker.map M.subtype) := hker_eq ▸ inferInstance
    exact Module.Finite.equiv (mapSubtypeEquiv M A.ker).symm.toLinearEquiv
  let qMap : (M ⧸ A.range) →ₗ[𝕜] (X ⧸ B.range) :=
    A.range.liftQ (B.range.mkQ.comp M.subtype) (by
      rintro _ ⟨m, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨m.val, by simp [A, B, hPM m]⟩)
  have hq_inj : Function.Injective qMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq; obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change B.range.mkQ m.val = 0 at hq
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨x, hx⟩ := hq; change B x = m.val at hx
    rw [Submodule.Quotient.mk_eq_zero]; refine ⟨PM x, Subtype.ext ?_⟩
    have hBx : PM (B x) = PM x - S (T (PM x)) := by simp [B, map_sub, hPM (S (T (PM x)))]
    change (A (PM x)).val = m.val
    exact congrArg Subtype.val (hBx.symm.trans ((congrArg PM hx).trans (hPM m)))
  have : FiniteDimensional 𝕜 (X ⧸ B.range) := hfred.finite_coker
  exact .of_finite_ker_coker A hkerA (Module.Finite.of_injective qMap hq_inj)

end DomainBanach

section Banach

variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

/-- Symmetry of total incomparability on Banach spaces. -/
theorem IsTotallyIncomparable.symm (h : IsTotallyIncomparable 𝕜 X Y) :
    IsTotallyIncomparable 𝕜 Y X := by
  intro N hN_closed hN_inf ⟨f, hf⟩
  have : CompleteSpace N := hN_closed.completeSpace_coe
  have : CompleteSpace f.range := hf.isClosed_range.completeSpace_coe
  let e : N ≃L[𝕜] f.range := ContinuousLinearEquiv.ofBijective
    (f.codRestrict f.range fun z ↦ ⟨z, rfl⟩)
    (LinearMap.ker_eq_bot.mpr fun _ _ hab ↦ hf.injective (congrArg Subtype.val hab))
    (LinearMap.range_eq_top.mpr fun ⟨_, z, hz⟩ ↦ ⟨z, Subtype.ext hz⟩)
  exact h f.range hf.isClosed_range (fun _ ↦ hN_inf (Module.Finite.equiv e.symm.toLinearEquiv))
    ⟨N.subtypeL.comp (e.symm : f.range →L[𝕜] N),
      hN_closed.isClosedEmbedding_subtypeVal.comp e.symm.toHomeomorph.isClosedEmbedding⟩

/-- Symmetry of essential incomparability on Banach spaces. -/
theorem IsEssentiallyIncomparable.symm (h : IsEssentiallyIncomparable 𝕜 X Y) :
    IsEssentiallyIncomparable 𝕜 Y X := fun T S ↦
  (ContinuousLinearMap.isFredholm_id_sub_comp_iff S T).mp (h S T)

end Banach

section ProdStability

private theorem isTotallyIncomparable_fst_of_prod_left {𝕜 X₁ X₂ Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂]
    [NormedSpace 𝕜 X₂] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (h : IsTotallyIncomparable 𝕜 (X₁ × X₂) Y) : IsTotallyIncomparable 𝕜 X₁ Y := by
  let K : Submodule 𝕜 (X₁ × X₂) := (ContinuousLinearMap.snd 𝕜 X₁ X₂).ker
  let e1 : X₁ ≃L[𝕜] K :=
    { toFun := fun x ↦ ⟨(x, 0), rfl⟩, invFun := fun p ↦ p.val.1
      map_add' := fun _ _ ↦ by ext <;> simp, map_smul' := fun _ _ ↦ by ext <;> simp
      left_inv := fun _ ↦ rfl, right_inv := fun p ↦ Subtype.ext (Prod.ext rfl p.property.symm)
      continuous_toFun := by
        refine Continuous.subtype_mk (ContinuousLinearMap.inl 𝕜 X₁ X₂).continuous _
      continuous_invFun := continuous_fst.comp continuous_subtypeVal }
  exact (isTotallyIncomparable_congr e1.symm (topCLE 𝕜 Y)).mp (h.of_isClosed
    (ContinuousLinearMap.snd 𝕜 X₁ X₂).isClosed_ker
    (isClosed_univ : IsClosed ((⊤ : Submodule 𝕜 Y) : Set Y)))

/-- Left finite direct-sum stability for total incomparability on Banach spaces:
`X₁ × X₂` is totally incomparable with `Y` iff both `X₁` and `X₂` are totally incomparable with
`Y`. -/
theorem isTotallyIncomparable_prod_left_iff {𝕜 X₁ X₂ Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂]
    [NormedSpace 𝕜 X₂] [CompleteSpace X₂] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [CompleteSpace Y] : IsTotallyIncomparable 𝕜 (X₁ × X₂) Y ↔
      IsTotallyIncomparable 𝕜 X₁ Y ∧ IsTotallyIncomparable 𝕜 X₂ Y := by
  refine ⟨fun h ↦ ⟨isTotallyIncomparable_fst_of_prod_left h,
      isTotallyIncomparable_fst_of_prod_left ((isTotallyIncomparable_congr
        (ContinuousLinearEquiv.prodComm 𝕜 X₁ X₂) (ContinuousLinearEquiv.refl 𝕜 Y)).mp h)⟩,
    fun ⟨h₁, h₂⟩ ↦ IsTotallyIncomparable.symm (fun N hN hN_inf ⟨f, hf⟩ ↦ ?_)⟩
  have : CompleteSpace N := hN.completeSpace_coe
  have hss₁ : ((ContinuousLinearMap.fst 𝕜 X₁ X₂).comp f).IsStrictlySingular :=
    isTotallyIncomparable_iff_forall_submodule_isStrictlySingular.mp h₁.symm N hN _
  have hss₂ : ((ContinuousLinearMap.snd 𝕜 X₁ X₂).comp f).IsStrictlySingular :=
    isTotallyIncomparable_iff_forall_submodule_isStrictlySingular.mp h₂.symm N hN _
  have hf_eq : f = (ContinuousLinearMap.inl 𝕜 X₁ X₂).comp
        ((ContinuousLinearMap.fst 𝕜 X₁ X₂).comp f) +
      (ContinuousLinearMap.inr 𝕜 X₁ X₂).comp ((ContinuousLinearMap.snd 𝕜 X₁ X₂).comp f) := by
    ext z <;> simp
  have hf_ss : f.IsStrictlySingular := hf_eq ▸ (hss₁.clm_comp _).add (hss₂.clm_comp _)
  exact (ContinuousLinearMap.isStrictlySingular_iff_not_isClosedEmbedding f).mp hf_ss ⊤
    isClosed_univ (fun _ ↦ hN_inf (Module.Finite.equiv (topCLE 𝕜 N).toLinearEquiv))
    (hf.comp (topCLE 𝕜 N).toHomeomorph.isClosedEmbedding)

/-- Right finite direct-sum stability for total incomparability on Banach spaces:
`X` is totally incomparable with `Y₁ × Y₂` iff `X` is totally incomparable with both `Y₁` and
`Y₂`. -/
theorem isTotallyIncomparable_prod_right_iff {𝕜 X Y₁ Y₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [NormedAddCommGroup Y₁]
    [NormedSpace 𝕜 Y₁] [CompleteSpace Y₁] [NormedAddCommGroup Y₂] [NormedSpace 𝕜 Y₂]
    [CompleteSpace Y₂] : IsTotallyIncomparable 𝕜 X (Y₁ × Y₂) ↔
      IsTotallyIncomparable 𝕜 X Y₁ ∧ IsTotallyIncomparable 𝕜 X Y₂ :=
  ⟨fun h ↦ (isTotallyIncomparable_prod_left_iff.mp h.symm).imp .symm .symm,
    fun ⟨h₁, h₂⟩ ↦ (isTotallyIncomparable_prod_left_iff.mpr ⟨h₁.symm, h₂.symm⟩).symm⟩

/-- Left finite direct-sum stability for essential incomparability on Banach spaces. -/
theorem isEssentiallyIncomparable_prod_left_iff {𝕜 X₁ X₂ Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂]
    [NormedSpace 𝕜 X₂] [CompleteSpace X₂] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [CompleteSpace Y] : IsEssentiallyIncomparable 𝕜 (X₁ × X₂) Y ↔
      IsEssentiallyIncomparable 𝕜 X₁ Y ∧ IsEssentiallyIncomparable 𝕜 X₂ Y := by
  simp only [isEssentiallyIncomparable_iff_forall_isInessential]
  refine ⟨fun h ↦ ⟨fun T₁ ↦ ?_, fun T₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ T ↦ ?_⟩
  · convert (h (T₁.comp (ContinuousLinearMap.fst 𝕜 X₁ X₂))).comp_clm
      (ContinuousLinearMap.inl 𝕜 X₁ X₂); ext x; simp
  · convert (h (T₂.comp (ContinuousLinearMap.snd 𝕜 X₁ X₂))).comp_clm
      (ContinuousLinearMap.inr 𝕜 X₁ X₂); ext x; simp
  · have hdecomp : T = (T.comp (ContinuousLinearMap.inl 𝕜 X₁ X₂)).comp
          (ContinuousLinearMap.fst 𝕜 X₁ X₂) +
        (T.comp (ContinuousLinearMap.inr 𝕜 X₁ X₂)).comp (ContinuousLinearMap.snd 𝕜 X₁ X₂) := by
      refine ContinuousLinearMap.ext fun ⟨x₁, x₂⟩ ↦ ?_
      have hsplit : (x₁, x₂) = (x₁, (0 : X₂)) + ((0 : X₁), x₂) := by ext <;> simp
      simpa [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply] using
        (congrArg T hsplit).trans (T.map_add _ _)
    exact hdecomp ▸ ((h₁ _).comp_clm _).add ((h₂ _).comp_clm _)

/-- Right finite direct-sum stability for essential incomparability on Banach spaces. -/
theorem isEssentiallyIncomparable_prod_right_iff {𝕜 X Y₁ Y₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [NormedAddCommGroup Y₁]
    [NormedSpace 𝕜 Y₁] [CompleteSpace Y₁] [NormedAddCommGroup Y₂] [NormedSpace 𝕜 Y₂]
    [CompleteSpace Y₂] : IsEssentiallyIncomparable 𝕜 X (Y₁ × Y₂) ↔
      IsEssentiallyIncomparable 𝕜 X Y₁ ∧ IsEssentiallyIncomparable 𝕜 X Y₂ :=
  ⟨fun h ↦ (isEssentiallyIncomparable_prod_left_iff.mp h.symm).imp .symm .symm,
    fun ⟨h₁, h₂⟩ ↦ (isEssentiallyIncomparable_prod_left_iff.mpr ⟨h₁.symm, h₂.symm⟩).symm⟩

end ProdStability

/-! ### 4. Separating Infinite-Dimensional Witnesses -/

section Witnesses

private lemma exists_seq_linearIndependent_of_infinite {𝕜 H : Type*} [DivisionRing 𝕜]
    [AddCommGroup H] [Module 𝕜 H] (hinf : ¬ Module.Finite 𝕜 H) :
    ∃ v : ℕ → H, LinearIndependent 𝕜 v := by
  obtain ⟨b, _, hspan, hli⟩ := exists_linearIndependent 𝕜 (Set.univ : Set H)
  have : Infinite b := by
    by_contra hfin; rw [not_infinite_iff_finite] at hfin; let _ : Fintype b := Fintype.ofFinite b
    have : Module.Finite 𝕜 (⊤ : Submodule 𝕜 H) := Module.Finite.iff_fg.mpr
      ⟨Finset.univ.map ⟨Subtype.val, Subtype.val_injective⟩,
        by simpa using (by simpa using hspan : Submodule.span 𝕜 b = ⊤)⟩
    exact hinf (Module.Finite.equiv (Submodule.topEquiv (R := 𝕜) (M := H)))
  exact ⟨fun n ↦ (Infinite.natEmbedding b n).val, hli.comp _ (Infinite.natEmbedding b).injective⟩

/-- **Total incomparability of `ℓ¹(ℕ, 𝕜)` and `ℓ²(ℕ, 𝕜)`**: by Bessel's inequality and Schur's
theorem, `ℓ¹(ℕ, 𝕜)` and `ℓ²(ℕ, 𝕜)` are totally incomparable over `ℝ` or `ℂ`. -/
theorem isTotallyIncomparable_l1_l2 (𝕜 : Type*) [RCLike 𝕜] :
    IsTotallyIncomparable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) (lp (fun _ : ℕ ↦ 𝕜) 2) := by
  intro M hM_closed hM_inf ⟨f, hf⟩
  have : CompleteSpace M := hM_closed.completeSpace_coe
  let R : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := f.range
  have : CompleteSpace R := hf.isClosed_range.completeSpace_coe
  let e : M ≃L[𝕜] R := ContinuousLinearEquiv.ofBijective (f.codRestrict R fun z ↦ ⟨z, rfl⟩)
    (LinearMap.ker_eq_bot.mpr fun _ _ hab ↦ hf.injective (congrArg Subtype.val hab))
    (LinearMap.range_eq_top.mpr fun ⟨_, z, hz⟩ ↦ ⟨z, Subtype.ext hz⟩)
  obtain ⟨v, hv_li⟩ := exists_seq_linearIndependent_of_infinite
    (fun _ ↦ hM_inf (Module.Finite.equiv e.symm.toLinearEquiv) : ¬ Module.Finite 𝕜 R)
  let u : ℕ → R := InnerProductSpace.gramSchmidtNormed 𝕜 v
  have hu_orth : Orthonormal 𝕜 u := InnerProductSpace.gramSchmidtNormed_orthonormal hv_li
  let x : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1 := fun n ↦ (M.subtypeL.comp (e.symm : R →L[𝕜] M)) (u n)
  have hx_weak : Tendsto (fun n ↦ toWeakSpace 𝕜 _ (x n)) atTop (𝓝 (toWeakSpace 𝕜 _ 0)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro ψ
    let φ : StrongDual 𝕜 R := ψ.comp (M.subtypeL.comp (e.symm : R →L[𝕜] M))
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
      (hu_orth.summable_norm_apply_sq φ).tendsto_atTop_zero
    have hnorm : Tendsto (fun n ↦ ‖φ (u n)‖) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
    simpa [x, φ] using tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hm : Tendsto (fun n ↦ e.symm (u n)) atTop (𝓝 0) :=
    hM_closed.isClosedEmbedding_subtypeVal.isInducing.tendsto_nhds_iff.mpr
      (lp.tendsto_of_tendsto_toWeakSpace_one hx_weak)
  have hfx : Tendsto (fun n ↦ f (e.symm (u n))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (f.continuous.tendsto 0).comp hm
  have heq : ∀ n, ‖f (e.symm (u n))‖ = 1 := fun n ↦
    (congrArg (fun r : R ↦ ‖(r : lp (fun _ : ℕ ↦ 𝕜) 2)‖) (e.apply_symm_apply (u n))).trans
      (hu_orth.1 n)
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    simpa only [heq] using tendsto_zero_iff_norm_tendsto_zero.mp hfx
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- **Negative witness**: projective self-incomparability fails on `ℓ²(ℕ, 𝕜)`. -/
theorem not_isProjectivelyIncomparable_l2_self (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsProjectivelyIncomparable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) (lp (fun _ : ℕ ↦ 𝕜) 2) := fun h ↦ by
  have hinf : ¬ Module.Finite 𝕜 (⊤ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) := fun _ ↦ by
    have hli : LinearIndependent 𝕜 (fun n : ℕ ↦ (⟨lp.single 2 n (1 : 𝕜), trivial⟩ :
        (⊤ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)))) :=
      LinearIndependent.of_comp (⊤ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)).subtype
        (lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := 𝕜))
    exact Infinite.not_finite hli.finite
  exact (h ⊤ ⊤ Submodule.closedComplemented_top Submodule.closedComplemented_top hinf).false
    (.refl 𝕜 _)

end Witnesses

end NormedSpace
