module

public import PaperLib.Dynamics.HybridSystem.BasicCondition
public import PaperLib.Optimization.IntegerProgramming.MixedIntegerQuadratic.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import PaperLib.Optimization.IntegerProgramming.IntegerHull.MinkowskiWeyl
import TauCeti.Geometry.Convex.Cone.FiniteDuality
import TauCeti.Geometry.Convex.Cone.Relations

/-!
# Uniform Hoffman Error Bounds and Parametric MIQP Constraint Stability

Uniform polyhedral Hoffman error bounds, bounded-plus-recession decompositions, continuous
polyhedral constraint continuity without rationality, and Bank–Hansel stability theory for the
parametric mixed-integer feasible set mapping $H(\eta) = \{y \in \mathbb{R}^\iota \mid
A y \le \eta,\, y_i \in \mathbb{Z}\ \forall i \in S\}$:

1. **Uniform Hoffman error bound and bounded-plus-recession decomposition**:
   - `PaperLib.Optimization.exists_uniform_hoffman_bound` and
     `PaperLib.Optimization.exists_uniform_hoffman_infDist_bound`: for a fixed real matrix
     `A : Matrix κ ι ℝ`, there is a single constant `C > 0` depending only on `A` such that for
     every feasible `η : κ → ℝ` and every `y : ι → ℝ`,
     `Metric.infDist y (A.halfspacePolyhedron η) ≤ C * √(∑ i, (max 0 ((A *ᵥ y) i - η i)) ^ 2)`.
   - `PaperLib.Optimization.exists_uniform_hoffman_dist_rhs` and
     `PaperLib.Optimization.exists_uniform_hoffman_infDist_rhs`: uniform Lipschitz-Hoffman
     distance bound `C' * ‖η₁ - η₂‖` between feasible half-space polyhedra with varying
     right-hand sides.
   - `PaperLib.Optimization.exists_bounded_add_recession_halfspacePolyhedron`: for any real matrix
     `A`, every `y ∈ A.halfspacePolyhedron η` decomposes as `y = p + d` with
     `p ∈ A.halfspacePolyhedron η`, `d ∈ A.halfspacePolyhedron 0`, and `‖p‖ ≤ C * ‖η‖` for a
     uniform constant `C > 0` depending only on `A`.
2. **Real continuous case (`S = ∅`)**:
   - Without any rationality assumption on `A`, `A.halfspacePolyhedron` and
     `mixedIntFeasibleSet A ∅` are upper semicontinuous, lower semicontinuous, and continuous
     (`Dynamics.IsContinuousSetValuedOn`) on the feasible domain `mixedIntFeasibleDom A ∅`, and
     `mixedIntFeasibleDom A ∅` is closed
     (`PaperLib.Optimization.isClosed_mixedIntFeasibleDom_empty`).
3. **Bank–Hansel representation and constraint continuity**:
   - For rational `A` (`IsRational A`) and any `S : Set ι`:
     - Bounded-plus-zero decomposition
       `PaperLib.Optimization.exists_bounded_add_zero_of_isRational`, closedness of
       `mixedIntFeasibleDom A S`
       (`PaperLib.Optimization.isClosed_mixedIntFeasibleDom_of_isRational`), and compact nonempty
       upper semicontinuous representation `H(η) = K(η) + H(0)` on `Γ`
       (`PaperLib.Optimization.exists_compact_nonempty_usc_add_zero_of_isRational`).
     - Upper semicontinuity of `mixedIntFeasibleSet A S` on `mixedIntFeasibleDom A S`
       (`PaperLib.Optimization.isUpperSemicontinuousSetValuedOn_mixedIntFeasibleSet`).
   - For any real `A` and `S : Set ι`, `mixedIntFeasibleSet A S` is lower semicontinuous at `η₀`
     within `mixedIntProjSupersetDom A S η₀` ($\Gamma^*(\eta_0)$) and lower semicontinuous on
     `mixedIntProjEqDom A S η₀` ($\hat{\Gamma}(\eta_0)$).
   - Sharp constraint continuity (in `namespace PaperLib.Optimization`:
     `isContinuousSetValuedWithinAt_mixedIntFeasibleSet_projSupersetDom`,
     `isContinuousSetValuedOn_mixedIntFeasibleSet_of_forall_mem_projSupersetDom`,
     `isContinuousSetValuedOn_mixedIntFeasibleSet_projEqDom`) and `Fin 2` sharpness
     counterexamples refuting global lower semicontinuity and continuity on `mixedIntFeasibleDom`.

## Main declarations

All main declarations live in `namespace PaperLib.Optimization`:

- `exists_uniform_hoffman_bound`, `exists_uniform_hoffman_infDist_bound`,
  `exists_uniform_hoffman_dist_rhs`, `exists_uniform_hoffman_infDist_rhs`,
  `exists_bounded_add_recession_halfspacePolyhedron`: uniform Hoffman error bounds and
  bounded-plus-recession decomposition for varying right-hand sides.
- `isUpperSemicontinuousSetValuedOn_halfspacePolyhedron`,
  `isLowerSemicontinuousSetValuedOn_halfspacePolyhedron`,
  `isContinuousSetValuedOn_halfspacePolyhedron`,
  `isContinuousSetValuedOn_mixedIntFeasibleSet_empty`,
  `isClosed_mixedIntFeasibleDom_empty`: real continuous (`S = ∅`) constraint continuity and
  domain closedness without rationality.
- `exists_bounded_add_zero_of_isRational`, `isClosed_mixedIntFeasibleDom_of_isRational`,
  `exists_compact_nonempty_usc_add_zero_of_isRational`,
  `isUpperSemicontinuousSetValuedOn_mixedIntFeasibleSet`: Bank–Hansel compact-slice
  representation, domain closedness, and upper semicontinuity on `mixedIntFeasibleDom A S`.
- `isLowerSemicontinuousSetValuedWithinAt_mixedIntFeasibleSet_projSupersetDom`,
  `isLowerSemicontinuousSetValuedOn_mixedIntFeasibleSet_projEqDom`: Bank–Hansel lower
  semicontinuity within `Γ*(η₀)` and on `Γ̂(η₀)`.
- `isContinuousSetValuedWithinAt_mixedIntFeasibleSet_projSupersetDom`,
  `isContinuousSetValuedOn_mixedIntFeasibleSet_of_forall_mem_projSupersetDom`,
  `isContinuousSetValuedOn_mixedIntFeasibleSet_projEqDom`: sharp Bank–Hansel constraint mapping
  continuity.
- `not_isLowerSemicontinuousSetValuedOn_mixedIntFeasibleDom_fin_two`,
  `not_isContinuousSetValuedOn_mixedIntFeasibleDom_fin_two`,
  `exists_isRational_not_isContinuousSetValuedOn_fin_two`,
  `exists_isContinuousSetValuedOn_projEqDom_nontrivial_fin_two`: `Fin 2` sharpness counterexample
  and nontriviality witness.

## References

* Luke Fina, Christopher Petersen, *A Hybrid Perspective on Suboptimal Mixed-Integer Quadratic
  Programming*, arXiv:2507.02772 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped Matrix Pointwise RealInnerProductSpace Topology

namespace PaperLib.Optimization

open _root_.Optimization
open PaperLib.Matrix

/-! ### Uniform Hoffman Error Bounds and Bounded-Plus-Recession Decomposition -/

section UniformHoffman

private lemma norm_ofLp_le_norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x.ofLp‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro j
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j

private lemma exists_norm_sum_smul_ge_of_linearIndependent {E κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J : Finset κ) (a : κ → E) (hJ : LinearIndependent ℝ (fun j : J ↦ a j.val)) :
    ∃ c > 0, ∀ μ : κ → ℝ, Real.sqrt (∑ j ∈ J, (μ j) ^ 2) ≤ c * ‖∑ j ∈ J, μ j • a j‖ := by
  classical
  by_cases hne : J.Nonempty
  · have : Nonempty J := hne.to_subtype
    let T : EuclideanSpace ℝ J →L[ℝ] E := LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ ∑ j : J, w j • a j.val
        map_add' := fun _ _ ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
    have hT_inj : ∀ w : EuclideanSpace ℝ J, T w = 0 → w = 0 := fun w hw ↦ by
      ext j
      exact (Fintype.linearIndependent_iff.mp hJ) (fun j ↦ w j)
        (by simpa [T, Fintype.linearCombination_apply] using hw) j
    obtain ⟨j₀, hj₀⟩ := hne
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ J) 1).exists_isMinOn
      ⟨EuclideanSpace.single ⟨j₀, hj₀⟩ (1 : ℝ), by simp [PiLp.norm_single]⟩
      (continuous_norm.comp T.continuous).continuousOn
    have hδ_pos : 0 < ‖T w₀‖ := norm_pos_iff.mpr fun h0 ↦ by
      have hw0 : w₀ = 0 := hT_inj w₀ h0
      rw [Metric.mem_sphere, hw0, dist_zero_right, norm_zero] at hw₀_mem
      norm_num at hw₀_mem
    refine ⟨‖T w₀‖⁻¹, inv_pos.mpr hδ_pos, fun μ ↦ ?_⟩
    let w : EuclideanSpace ℝ J := (WithLp.equiv 2 (J → ℝ)).symm fun j : J ↦ μ j.val
    have hw_norm : ‖w‖ = Real.sqrt (∑ j ∈ J, (μ j) ^ 2) := by
      rw [EuclideanSpace.norm_eq, ← Finset.sum_coe_sort J fun j ↦ (μ j) ^ 2]
      exact congrArg Real.sqrt <|
        Finset.sum_congr rfl fun _ _ ↦ by simp [w, Real.norm_eq_abs, sq_abs]
    have hTw : T w = ∑ j ∈ J, μ j • a j := Finset.sum_coe_sort J fun j ↦ μ j • a j
    rw [← hw_norm, ← hTw]
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hunit : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : EuclideanSpace ℝ J) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hwn_pos.ne']
      have hle : ‖T w₀‖ ≤ ‖w‖⁻¹ * ‖T w‖ := by
        simpa [map_smul, norm_smul, norm_inv, norm_norm] using hw₀_min hunit
      have hmul : ‖T w₀‖ * ‖w‖ ≤ ‖T w‖ := by
        have h := mul_le_mul_of_nonneg_right hle hwn_pos.le
        rwa [mul_comm (‖w‖⁻¹), mul_assoc, inv_mul_cancel₀ hwn_pos.ne', mul_one] at h
      calc ‖w‖ = ‖T w₀‖⁻¹ * (‖T w₀‖ * ‖w‖) := (inv_mul_cancel_left₀ hδ_pos.ne' _).symm
        _ ≤ ‖T w₀‖⁻¹ * ‖T w‖ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hδ_pos.le)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, fun _ ↦ by simp [hne]⟩

private lemma mem_active_cone_of_forall_inner_le_zero {E κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype κ]
    (a : κ → E) (η : κ → ℝ) {p v : E} (hp : ∀ i, ⟪a i, p⟫ ≤ η i)
    (hv : ∀ z : E, (∀ i, ⟪a i, z⟫ ≤ η i) → ⟪v, z - p⟫ ≤ 0) :
    ∃ c : κ → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, ⟪a i, p⟫ < η i → c i = 0) ∧ v = ∑ i, c i • a i := by
  classical
  let I : Finset κ := Finset.univ.filter fun i ↦ ⟪a i, p⟫ = η i
  have hdual : ∀ d : E, (∀ j : I, (innerSL ℝ (a j.val)).toLinearMap d ≤ 0) →
      (∀ j : Empty, (Empty.elim j : Module.Dual ℝ E) d = 0) →
      (innerSL ℝ v).toLinearMap d ≤ 0 := by
    intro d hd _
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i : κ, ⟪a i, p + t • d⟫ ≤ η i := by
      rw [eventually_all]
      intro i
      rcases (hp i).eq_or_lt with heq | hlt
      · have hdi : ⟪a i, d⟫ ≤ 0 := by
          simpa using hd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩⟩
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [inner_add_right, inner_smul_right, heq]
        linarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) hdi]
      · have hcont : Continuous fun t : ℝ ↦ ⟪a i, p + t • d⟫ :=
          continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
        have h0 : (fun t : ℝ ↦ ⟪a i, p + t • d⟫) 0 < η i := by simpa using hlt
        exact (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_le_const h0
    obtain ⟨t, hfeas, ht_pos⟩ := (hev.and self_mem_nhdsWithin).exists
    have hle := hv (p + t • d) hfeas
    rw [show p + t • d - p = t • d by abel, inner_smul_right] at hle
    exact nonpos_of_mul_nonpos_right hle ht_pos
  obtain ⟨μ, hμ, _, hsum⟩ := (TauCeti.forall_apply_nonpos_iff_exists_sum_smul_add_sum_smul_eq
    (fun j : I ↦ (innerSL ℝ (a j.val)).toLinearMap) (fun j : Empty ↦ Empty.elim j)
    (innerSL ℝ v).toLinearMap).mp hdual
  refine ⟨fun i ↦ if hi : i ∈ I then μ ⟨i, hi⟩ else 0,
    fun i ↦ by dsimp only; split_ifs with hi; exacts [hμ _, le_rfl],
    fun i hlt ↦ by simp [I, hlt.ne], ?_⟩
  apply ext_inner_right ℝ
  intro w
  have hw := LinearMap.congr_fun hsum w
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    innerSL_apply_apply, Fintype.sum_empty, add_zero, smul_eq_mul] at hw
  rw [sum_inner, ← hw, ← Finset.sum_subset (Finset.subset_univ I) (fun i _ hi ↦ by simp [hi]),
    ← Finset.sum_coe_sort I fun i ↦ ⟪(if hi : i ∈ I then μ ⟨i, hi⟩ else 0) • a i, w⟫]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [i.property, real_inner_smul_left]

private lemma exists_linearIndependent_nonneg_sum_eq {E κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype κ] {a : κ → E} {v : E}
    {c : κ → ℝ} (hc : ∀ i, 0 ≤ c i) (hv : v = ∑ i, c i • a i) :
    ∃ (J : Finset κ) (μ : κ → ℝ),
      LinearIndependent ℝ (fun j : J ↦ a j.val) ∧ (∀ i, 0 ≤ μ i) ∧
      (∀ i, c i = 0 → μ i = 0) ∧ v = ∑ j ∈ J, μ j • a j := by
  classical
  generalize hn : (Finset.univ.filter fun i ↦ c i ≠ 0).card = n
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    let S : Finset κ := Finset.univ.filter fun i ↦ c i ≠ 0
    by_cases hli : LinearIndependent ℝ (fun j : S ↦ a j.val)
    · refine ⟨S, c, hli, hc, fun _ h ↦ h,
        hv.trans (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_).symm⟩
      simp [show c i = 0 from by_contra fun h ↦ hi (Finset.mem_filter.mpr ⟨by simp, h⟩)]
    · rw [Fintype.not_linearIndependent_iff] at hli
      obtain ⟨g, hgsum, j₀, hj₀⟩ := hli
      obtain ⟨g', hg'sum, j₁, hj₁⟩ :
          ∃ g' : S → ℝ, ∑ j : S, g' j • a j.val = 0 ∧ ∃ j : S, 0 < g' j := by
        rcases lt_or_gt_of_ne hj₀ with hlt | hgt
        · exact ⟨-g, by simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hgsum, neg_zero],
            j₀, neg_pos.mpr hlt⟩
        · exact ⟨g, hgsum, j₀, hgt⟩
      let k : κ → ℝ := fun i ↦ if hi : i ∈ S then g' ⟨i, hi⟩ else 0
      have hk_supp : ∀ i, c i = 0 → k i = 0 := fun i hci ↦ by simp [k, S, hci]
      have hk_sum : ∑ i, k i • a i = 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by simp [k, hi]),
          ← Finset.sum_coe_sort S]
        simpa [k] using hg'sum
      obtain ⟨s, _hs, hc', hss⟩ := TauCeti.exists_pos_sub_smul_nonneg_support_ssubset
        (c := c) (k := k) hc (Set.toFinite _) hk_supp
        ⟨j₁.val, by simpa [k, j₁.property] using hj₁⟩
      let c' : κ → ℝ := c - s • k
      have hc'_sum : v = ∑ i, c' i • a i := by
        rw [hv, show ∑ i, c' i • a i = (∑ i, c i • a i) - s • ∑ i, k i • a i by
          simp only [c', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul,
            Finset.sum_sub_distrib, mul_smul, Finset.smul_sum], hk_sum, smul_zero, sub_zero]
      have hS'_ssub : (Finset.univ.filter fun i ↦ c' i ≠ 0) ⊂ S := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun i hi ↦ Finset.mem_filter.mpr ⟨by simp, hss.1 (Finset.mem_filter.mp hi).2⟩,
          fun heq ↦ hss.2 fun i hi ↦ ?_⟩
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨by simp, hi⟩
        rw [← heq] at hiS; exact (Finset.mem_filter.mp hiS).2
      obtain ⟨J, μ, hJli, hμ0, hμc', hvμ⟩ :=
        ih _ (hn ▸ Finset.card_lt_card hS'_ssub) hc' hc'_sum rfl
      exact ⟨J, μ, hJli, hμ0, fun i hci ↦ hμc' i (by simp [hci, hk_supp i hci]), hvμ⟩

/-- **Uniform Hoffman error bound (pointwise projection form).** For a fixed real matrix
`A : Matrix κ ι ℝ`, there exists a single constant `C > 0` depending only on `A` such that for
every right-hand side `η : κ → ℝ` with `(A.halfspacePolyhedron η).Nonempty` and every `y : ι → ℝ`,
there exists a feasible point `p ∈ A.halfspacePolyhedron η` with
`dist y p ≤ C * √(∑ i, (max 0 ((A *ᵥ y) i - η i)) ^ 2)`. -/
theorem exists_uniform_hoffman_bound {κ ι : Type*} [Fintype κ] [Fintype ι]
    (A : Matrix κ ι ℝ) :
    ∃ C > 0, ∀ (η : κ → ℝ), (A.halfspacePolyhedron η).Nonempty → ∀ y : ι → ℝ,
      ∃ p ∈ A.halfspacePolyhedron η,
        dist y p ≤ C * Real.sqrt (∑ i : κ, (max 0 ((A *ᵥ y) i - η i)) ^ 2) := by
  classical
  let E := EuclideanSpace ℝ ι
  let a : κ → E := fun i ↦ (WithLp.equiv 2 (ι → ℝ)).symm (A i)
  have ha_inner (i : κ) (x : E) : ⟪a i, x⟫ = (A *ᵥ x.ofLp) i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [a, star_trivial, dotProduct, Matrix.mulVec]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hbound : ∀ J : Finset κ, ∃ cJ > 0,
      LinearIndependent ℝ (fun j : J ↦ a j.val) →
        ∀ μ : κ → ℝ, Real.sqrt (∑ j ∈ J, (μ j) ^ 2) ≤ cJ * ‖∑ j ∈ J, μ j • a j‖ := fun J ↦ by
    by_cases hJ : LinearIndependent ℝ (fun j : J ↦ a j.val)
    · obtain ⟨cJ, hcJ_pos, hcJ⟩ := exists_norm_sum_smul_ge_of_linearIndependent J a hJ
      exact ⟨cJ, hcJ_pos, fun _ ↦ hcJ⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hJ⟩
  choose cJ hcJ_pos hcJ using hbound
  let C : ℝ := 1 + ∑ J : Finset κ, cJ J
  have hC_pos : 0 < C :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun J _ ↦ (hcJ_pos J).le)
  have hcJ_le (J : Finset κ) : cJ J ≤ C := by
    have := Finset.single_le_sum (fun K _ ↦ (hcJ_pos K).le) (Finset.mem_univ J)
    linarith
  refine ⟨C, hC_pos, fun η hne y ↦ ?_⟩
  let P : Set E := {x : E | ∀ i, ⟪a i, x⟫ ≤ η i}
  have hP_eq (x : E) : x ∈ P ↔ x.ofLp ∈ A.halfspacePolyhedron η := by
    simp [P, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, ha_inner]
  have hneE : P.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hne
    exact ⟨(WithLp.equiv 2 (ι → ℝ)).symm y₀, (hP_eq _).mpr hy₀⟩
  have hP_closed : IsClosed P := by
    simpa [P, Set.ofPred_forall] using
      isClosed_iInter fun i ↦ isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hP_conv : Convex ℝ P := fun u hu w hw α β hα hβ hαβ i ↦ by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left (hu i) hα
    have h2 := mul_le_mul_of_nonneg_left (hw i) hβ
    calc α * ⟪a i, u⟫ + β * ⟪a i, w⟫ ≤ α * η i + β * η i := add_le_add h1 h2
      _ = (α + β) * η i := by ring
      _ = η i := by rw [hαβ, one_mul]
  let x : E := (WithLp.equiv 2 (ι → ℝ)).symm y
  obtain ⟨p, hp, hp_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hneE hP_closed.isComplete hP_conv x
  have hp_inner : ∀ z ∈ P, ⟪x - p, z - p⟫ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hP_conv hp).mp hp_min
  obtain ⟨c₀, hc₀_nonneg, hc₀_inact, hv_sum⟩ :=
    mem_active_cone_of_forall_inner_le_zero a η hp hp_inner
  obtain ⟨J, μ, hJli, hμ_nonneg, hμ_supp, hvμ⟩ :=
    exists_linearIndependent_nonneg_sum_eq hc₀_nonneg hv_sum
  have hμ_active (j : κ) : μ j * (⟪a j, p⟫ - η j) = 0 := by
    rcases (hp j).eq_or_lt with heq | hlt
    · simp [heq]
    · simp [hμ_supp j (hc₀_inact j hlt)]
  have hsq : ‖x - p‖ ^ 2 ≤
      C * ‖x - p‖ * Real.sqrt (∑ i : κ, (max 0 (⟪a i, x⟫ - η i)) ^ 2) := by
    have hinner : ‖x - p‖ ^ 2 = ∑ j ∈ J, μ j * (⟪a j, x⟫ - η j) := by
      rw [← real_inner_self_eq_norm_sq,
        show ⟪x - p, x - p⟫ = ⟪∑ j ∈ J, μ j • a j, x - p⟫ by rw [hvμ], sum_inner]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [real_inner_smul_left, inner_sub_right]; linarith [hμ_active j]
    have hmu_bound : Real.sqrt (∑ j ∈ J, (μ j) ^ 2) ≤ C * ‖x - p‖ :=
      (hcJ J hJli μ).trans <| by
        rw [← hvμ]; exact mul_le_mul_of_nonneg_right (hcJ_le J) (norm_nonneg _)
    calc ‖x - p‖ ^ 2 = ∑ j ∈ J, μ j * (⟪a j, x⟫ - η j) := hinner
      _ ≤ ∑ j ∈ J, μ j * max 0 (⟪a j, x⟫ - η j) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (le_max_right 0 _) (hμ_nonneg j)
      _ ≤ Real.sqrt (∑ j ∈ J, (μ j) ^ 2) *
            Real.sqrt (∑ j ∈ J, (max 0 (⟪a j, x⟫ - η j)) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt J μ (fun j ↦ max 0 (⟪a j, x⟫ - η j))
      _ ≤ (C * ‖x - p‖) * Real.sqrt (∑ i : κ, (max 0 (⟪a i, x⟫ - η i)) ^ 2) :=
          mul_le_mul hmu_bound (Real.sqrt_le_sqrt (Finset.sum_le_univ_sum_of_nonneg fun _ ↦
            sq_nonneg _)) (Real.sqrt_nonneg _) (mul_nonneg hC_pos.le (norm_nonneg _))
  have hnorm_le : ‖x - p‖ ≤ C * Real.sqrt (∑ i : κ, (max 0 (⟪a i, x⟫ - η i)) ^ 2) := by
    by_cases h0 : ‖x - p‖ = 0
    · rw [h0]; exact mul_nonneg hC_pos.le (Real.sqrt_nonneg _)
    · exact le_of_mul_le_mul_left (by nlinarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  refine ⟨p.ofLp, (hP_eq p).mp hp, ?_⟩
  have hdist_le : dist y p.ofLp ≤ ‖x - p‖ := by
    rw [dist_eq_norm]
    have hsub : y - p.ofLp = (x - p).ofLp := rfl
    rw [hsub]
    exact norm_ofLp_le_norm (x - p)
  refine hdist_le.trans ?_
  simpa [ha_inner, x] using hnorm_le

/-- **Uniform Hoffman error bound (`Metric.infDist` form).** For a fixed real matrix
`A : Matrix κ ι ℝ`, there exists a single constant `C > 0` depending only on `A` such that for
every feasible `η : κ → ℝ` and every `y : ι → ℝ`,
`Metric.infDist y (A.halfspacePolyhedron η) ≤ C * √(∑ i, (max 0 ((A *ᵥ y) i - η i)) ^ 2)`. -/
theorem exists_uniform_hoffman_infDist_bound {κ ι : Type*} [Fintype κ] [Fintype ι]
    (A : Matrix κ ι ℝ) :
    ∃ C > 0, ∀ (η : κ → ℝ), (A.halfspacePolyhedron η).Nonempty → ∀ y : ι → ℝ,
      Metric.infDist y (A.halfspacePolyhedron η) ≤
        C * Real.sqrt (∑ i : κ, (max 0 ((A *ᵥ y) i - η i)) ^ 2) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_uniform_hoffman_bound A
  refine ⟨C, hC_pos, fun η hne y ↦ ?_⟩
  obtain ⟨p, hp, hdist⟩ := hC η hne y
  exact (Metric.infDist_le_dist_of_mem hp).trans hdist

/-- **Uniform Hoffman right-hand-side Lipschitz bound (pointwise form).** For a fixed real matrix
`A : Matrix κ ι ℝ`, there exists a single constant `C > 0` depending only on `A` such that whenever
`η₁, η₂ : κ → ℝ` with `(A.halfspacePolyhedron η₂).Nonempty` and `y ∈ A.halfspacePolyhedron η₁`,
there exists `p ∈ A.halfspacePolyhedron η₂` with `dist y p ≤ C * ‖η₁ - η₂‖`. -/
theorem exists_uniform_hoffman_dist_rhs {κ ι : Type*} [Fintype κ] [Fintype ι]
    (A : Matrix κ ι ℝ) :
    ∃ C > 0, ∀ {η₁ η₂ : κ → ℝ}, (A.halfspacePolyhedron η₂).Nonempty →
      ∀ y ∈ A.halfspacePolyhedron η₁,
        ∃ p ∈ A.halfspacePolyhedron η₂, dist y p ≤ C * ‖η₁ - η₂‖ := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_uniform_hoffman_bound A
  let C : ℝ := C₀ * (Real.sqrt (Fintype.card κ) + 1)
  have hC_pos : 0 < C := mul_pos hC₀_pos (by positivity)
  refine ⟨C, hC_pos, fun {η₁ η₂} hne y hy ↦ ?_⟩
  obtain ⟨p, hp, hdist⟩ := hC₀ η₂ hne y
  refine ⟨p, hp, hdist.trans ?_⟩
  have hterm (i : κ) : (max 0 ((A *ᵥ y) i - η₂ i)) ^ 2 ≤ ‖η₁ - η₂‖ ^ 2 := by
    have h1 : (A *ᵥ y) i - η₂ i ≤ η₁ i - η₂ i := sub_le_sub_right (hy i) (η₂ i)
    have h2 : η₁ i - η₂ i ≤ ‖η₁ - η₂‖ :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (η₁ - η₂) i)
    have hmax : max 0 ((A *ᵥ y) i - η₂ i) ≤ ‖η₁ - η₂‖ := max_le (norm_nonneg _) (h1.trans h2)
    exact sq_le_sq' (by linarith [le_max_left 0 ((A *ᵥ y) i - η₂ i), norm_nonneg (η₁ - η₂)]) hmax
  have hsum : ∑ i : κ, (max 0 ((A *ᵥ y) i - η₂ i)) ^ 2 ≤
      (Fintype.card κ : ℝ) * ‖η₁ - η₂‖ ^ 2 := by
    calc ∑ i : κ, (max 0 ((A *ᵥ y) i - η₂ i)) ^ 2
        ≤ ∑ _i : κ, ‖η₁ - η₂‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (Fintype.card κ : ℝ) * ‖η₁ - η₂‖ ^ 2 := by simp
  have hsqrt : Real.sqrt (∑ i : κ, (max 0 ((A *ᵥ y) i - η₂ i)) ^ 2) ≤
      Real.sqrt (Fintype.card κ) * ‖η₁ - η₂‖ := by
    calc Real.sqrt (∑ i : κ, (max 0 ((A *ᵥ y) i - η₂ i)) ^ 2)
        ≤ Real.sqrt ((Fintype.card κ : ℝ) * ‖η₁ - η₂‖ ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (Fintype.card κ) * ‖η₁ - η₂‖ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hsqrt1 : Real.sqrt (∑ i : κ, (max 0 ((A *ᵥ y) i - η₂ i)) ^ 2) ≤
      (Real.sqrt (Fintype.card κ) + 1) * ‖η₁ - η₂‖ :=
    hsqrt.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  calc C₀ * Real.sqrt (∑ i : κ, (max 0 ((A *ᵥ y) i - η₂ i)) ^ 2)
      ≤ C₀ * ((Real.sqrt (Fintype.card κ) + 1) * ‖η₁ - η₂‖) :=
        mul_le_mul_of_nonneg_left hsqrt1 hC₀_pos.le
    _ = C * ‖η₁ - η₂‖ := by ring

/-- **Uniform Hoffman right-hand-side Lipschitz bound (`Metric.infDist` form).** For a fixed
matrix `A : Matrix κ ι ℝ`, there exists `C > 0` depending only on `A` such that whenever
`(A.halfspacePolyhedron η₂).Nonempty` and `y ∈ A.halfspacePolyhedron η₁`,
`Metric.infDist y (A.halfspacePolyhedron η₂) ≤ C * ‖η₁ - η₂‖`. -/
theorem exists_uniform_hoffman_infDist_rhs {κ ι : Type*} [Fintype κ] [Fintype ι]
    (A : Matrix κ ι ℝ) :
    ∃ C > 0, ∀ {η₁ η₂ : κ → ℝ}, (A.halfspacePolyhedron η₂).Nonempty →
      ∀ y ∈ A.halfspacePolyhedron η₁,
        Metric.infDist y (A.halfspacePolyhedron η₂) ≤ C * ‖η₁ - η₂‖ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_uniform_hoffman_dist_rhs A
  refine ⟨C, hC_pos, fun hne y hy ↦ ?_⟩
  obtain ⟨p, hp, hdist⟩ := hC hne y hy
  exact (Metric.infDist_le_dist_of_mem hp).trans hdist

/-! #### Bounded-Plus-Recession Decomposition for Arbitrary Real Half-Space Polyhedra -/

private lemma exists_min_ray_step {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Finite κ] (a : κ → E) (η : κ → ℝ) {y v : E} (hy : ∀ i, ⟪a i, y⟫ ≤ η i)
    (hv_pos : ∃ i, 0 < ⟪a i, v⟫) :
    ∃ (t : ℝ) (i₀ : κ), 0 ≤ t ∧ 0 < ⟪a i₀, v⟫ ∧
      (∀ i, ⟪a i, y + t • v⟫ ≤ η i) ∧ ⟪a i₀, y + t • v⟫ = η i₀ := by
  classical
  let _ := Fintype.ofFinite κ
  let J : Finset κ := Finset.univ.filter fun i ↦ 0 < ⟪a i, v⟫
  have hJ : J.Nonempty := by
    obtain ⟨i, hi⟩ := hv_pos
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let τ : κ → ℝ := fun i ↦ (η i - ⟪a i, y⟫) / ⟪a i, v⟫
  obtain ⟨i₀, hi₀J, hi₀_min⟩ := J.exists_min_image τ hJ
  have hi₀_pos : 0 < ⟪a i₀, v⟫ := (Finset.mem_filter.mp hi₀J).2
  let t : ℝ := τ i₀
  have ht_nn : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hy i₀)) hi₀_pos.le
  refine ⟨t, i₀, ht_nn, hi₀_pos, fun i ↦ ?_, ?_⟩
  · rw [inner_add_right, inner_smul_right]
    by_cases hiJ : i ∈ J
    · have hi_pos : 0 < ⟪a i, v⟫ := (Finset.mem_filter.mp hiJ).2
      have hle : t * ⟪a i, v⟫ ≤ η i - ⟪a i, y⟫ := (le_div_iff₀ hi_pos).mp (hi₀_min i hiJ)
      linarith
    · have hi_le : ⟪a i, v⟫ ≤ 0 := by
        by_contra hgt
        exact hiJ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp hgt⟩)
      linarith [mul_nonpos_of_nonneg_of_nonpos ht_nn hi_le, hy i]
  · rw [inner_add_right, inner_smul_right]
    have hmul : t * ⟪a i₀, v⟫ = η i₀ - ⟪a i₀, y⟫ := div_mul_cancel₀ _ hi₀_pos.ne'
    linarith

private lemma line_free_polyhedron_decomp {E κ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Finite κ] (a : κ → E) :
    ∀ (m : ℕ) (W : Submodule ℝ E), Module.finrank ℝ W ≤ m →
      (∀ w ∈ W, (∀ i, ⟪a i, w⟫ = 0) → w = 0) →
      ∀ (η : κ → ℝ) (y : E), y ∈ W → (∀ i, ⟪a i, y⟫ ≤ η i) →
        ∃ p ∈ convexHull ℝ (extremePoints ℝ {x : E | x ∈ W ∧ ∀ i, ⟪a i, x⟫ ≤ η i}),
          ∃ d ∈ W, (∀ i, ⟪a i, d⟫ ≤ 0) ∧ y = p + d := by
  classical
  intro m
  induction m with
  | zero =>
    intro W hdim _ η y hyW hy
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hdim)
    have hy0 : y = 0 := by rw [hbot] at hyW; exact hyW
    subst hy0
    have h0_ext : (0 : E) ∈ extremePoints ℝ {x : E | x ∈ W ∧ ∀ i, ⟪a i, x⟫ ≤ η i} := by
      refine mem_extremePoints_iff_left.mpr ⟨⟨hyW, hy⟩, fun x₁ hx₁ _ _ _ ↦ ?_⟩
      rw [hbot] at hx₁
      exact hx₁.1
    exact ⟨0, subset_convexHull ℝ _ h0_ext, 0, W.zero_mem, fun _ ↦ by simp, by simp⟩
  | succ m ih =>
    intro W hdim hfree η y hyW hy
    let Q : Set E := {x : E | x ∈ W ∧ ∀ i, ⟪a i, x⟫ ≤ η i}
    have hface_lift (i₀ : κ) (y' : E) (hy'W : y' ∈ W) (hy'Q : ∀ i, ⟪a i, y'⟫ ≤ η i)
        (hy'_eq : ⟪a i₀, y'⟫ = η i₀) (hne_zero : ∃ w ∈ W, ⟪a i₀, w⟫ ≠ 0) :
        ∃ p ∈ convexHull ℝ (extremePoints ℝ Q),
          ∃ d ∈ W, (∀ i, ⟪a i, d⟫ ≤ 0) ∧ y' = p + d := by
      let H : Submodule ℝ E := W ⊓ LinearMap.ker (innerSL ℝ (a i₀)).toLinearMap
      have hHW : H ≤ W := inf_le_left
      have hH_lt : H < W := lt_of_le_of_ne hHW fun heq ↦ by
        obtain ⟨w, hwW, hw_ne⟩ := hne_zero
        have hwH : w ∈ H := heq ▸ hwW
        exact hw_ne (by simpa [H] using hwH.2)
      have hH_dim : Module.finrank ℝ H ≤ m :=
        Nat.lt_succ_iff.mp ((Submodule.finrank_lt_finrank_of_lt hH_lt).trans_le hdim)
      let η' : κ → ℝ := fun i ↦ η i - ⟪a i, y'⟫
      let QH : Set E := {w : E | w ∈ H ∧ ∀ i, ⟪a i, w⟫ ≤ η' i}
      obtain ⟨pH, hpH, dH, hdH_mem, hdH_rec, hpH_eq⟩ := ih H hH_dim
        (fun w hw h0 ↦ hfree w (hHW hw) h0) η' 0 H.zero_mem
        (fun i ↦ by simp [η', hy'Q i])
      let φ : E →ᵃ[ℝ] E := AffineMap.id ℝ E + AffineMap.const ℝ E y'
      have hφ_apply (w : E) : φ w = w + y' := rfl
      have hQH_ext : φ '' extremePoints ℝ QH ⊆ extremePoints ℝ Q := by
        rintro _ ⟨e, he, rfl⟩
        have heQH : e ∈ QH := he.1
        have heW : e ∈ W := hHW heQH.1
        have he_i₀ : ⟪a i₀, e⟫ = 0 := by simpa [H] using heQH.1.2
        have hmemQ : φ e ∈ Q := by
          refine ⟨W.add_mem heW hy'W, fun i ↦ ?_⟩
          rw [hφ_apply, inner_add_right]
          linarith [heQH.2 i]
        refine mem_extremePoints_iff_left.mpr ⟨hmemQ, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
        obtain ⟨α, β, hα, hβ, hαβ, hcomb⟩ := hseg
        have hdot : α * ⟪a i₀, x₁⟫ + β * ⟪a i₀, x₂⟫ = η i₀ := by
          have h1 := congrArg (fun z ↦ ⟪a i₀, z⟫) hcomb
          simp only [inner_add_right, inner_smul_right, hφ_apply, he_i₀, hy'_eq, zero_add] at h1
          exact h1
        have hsum_gap : α * (η i₀ - ⟪a i₀, x₁⟫) + β * (η i₀ - ⟪a i₀, x₂⟫) = 0 := by
          linear_combination -hdot + η i₀ * hαβ
        have hgap₁ : 0 ≤ α * (η i₀ - ⟪a i₀, x₁⟫) :=
          mul_nonneg hα.le (sub_nonneg.mpr (hx₁.2 i₀))
        have hgap₂ : 0 ≤ β * (η i₀ - ⟪a i₀, x₂⟫) :=
          mul_nonneg hβ.le (sub_nonneg.mpr (hx₂.2 i₀))
        have hx₁_eq : ⟪a i₀, x₁⟫ = η i₀ := by
          have h0 : α * (η i₀ - ⟪a i₀, x₁⟫) = 0 := by linarith
          linarith [(mul_eq_zero.mp h0).resolve_left hα.ne']
        have hx₂_eq : ⟪a i₀, x₂⟫ = η i₀ := by
          have h0 : β * (η i₀ - ⟪a i₀, x₂⟫) = 0 := by linarith
          linarith [(mul_eq_zero.mp h0).resolve_left hβ.ne']
        have hx₁_QH : x₁ - y' ∈ QH := by
          refine ⟨⟨W.sub_mem hx₁.1 hy'W, ?_⟩, fun i ↦ ?_⟩
          · simp [inner_sub_right, hx₁_eq, hy'_eq]
          · simp [η', inner_sub_right, hx₁.2 i]
        have hx₂_QH : x₂ - y' ∈ QH := by
          refine ⟨⟨W.sub_mem hx₂.1 hy'W, ?_⟩, fun i ↦ ?_⟩
          · simp [inner_sub_right, hx₂_eq, hy'_eq]
          · simp [η', inner_sub_right, hx₂.2 i]
        have hseg' : e ∈ openSegment ℝ (x₁ - y') (x₂ - y') := by
          refine ⟨α, β, hα, hβ, hαβ, ?_⟩
          calc α • (x₁ - y') + β • (x₂ - y')
              = (α • x₁ + β • x₂) - (α + β) • y' := by module
            _ = e := by simp [hcomb, hαβ, hφ_apply]
        have he₁ := (mem_extremePoints_iff_left.mp he).2 (x₁ - y') hx₁_QH (x₂ - y') hx₂_QH hseg'
        rw [← he₁, hφ_apply, sub_add_cancel]
      have hp_conv : φ pH ∈ convexHull ℝ (extremePoints ℝ Q) := by
        have hp_im : φ pH ∈ φ '' convexHull ℝ (extremePoints ℝ QH) := ⟨pH, hpH, rfl⟩
        rw [AffineMap.image_convexHull] at hp_im
        exact convexHull_mono hQH_ext hp_im
      refine ⟨φ pH, hp_conv, dH, hHW hdH_mem, hdH_rec, ?_⟩
      have h0 : pH + dH = 0 := hpH_eq.symm
      rw [hφ_apply]
      calc y' = 0 + y' := (zero_add y').symm
        _ = (pH + dH) + y' := by rw [h0]
        _ = (pH + y') + dH := by abel
    by_cases hrec : ∃ d₀ ∈ W, d₀ ≠ 0 ∧ ∀ i, ⟪a i, d₀⟫ ≤ 0
    · obtain ⟨d₀, hd₀W, hd₀_ne, hd₀_rec⟩ := hrec
      have hv_pos : ∃ i, 0 < ⟪a i, -d₀⟫ := by
        by_contra hno
        push Not at hno
        have h0 : ∀ i, ⟪a i, d₀⟫ = 0 := fun i ↦ by
          have h1 := hd₀_rec i
          have h2 : -⟪a i, d₀⟫ ≤ 0 := by simpa [inner_neg_right] using hno i
          linarith
        exact hd₀_ne (hfree d₀ hd₀W h0)
      obtain ⟨t, i₀, ht_nn, hi₀_pos, hy'_Q, hy'_eq⟩ :=
        exists_min_ray_step a η hy hv_pos
      let y' : E := y + t • (-d₀)
      have hy'W : y' ∈ W := W.add_mem hyW (W.smul_mem t (W.neg_mem hd₀W))
      obtain ⟨p, hp, d', hd'W, hd'_rec, hy'_decomp⟩ :=
        hface_lift i₀ y' hy'W hy'_Q hy'_eq ⟨-d₀, W.neg_mem hd₀W, hi₀_pos.ne'⟩
      refine ⟨p, hp, d' + t • d₀, W.add_mem hd'W (W.smul_mem t hd₀W), fun i ↦ ?_, ?_⟩
      · rw [inner_add_right, inner_smul_right]
        exact add_nonpos (hd'_rec i) (mul_nonpos_of_nonneg_of_nonpos ht_nn (hd₀_rec i))
      · calc y = y' + t • d₀ := by dsimp [y']; rw [smul_neg]; abel
          _ = p + (d' + t • d₀) := by rw [hy'_decomp]; abel
    · push Not at hrec
      by_cases hW_bot : W = ⊥
      · have hy0 : y = 0 := by rw [hW_bot] at hyW; exact hyW
        subst hy0
        have h0_ext : (0 : E) ∈ extremePoints ℝ Q := by
          refine mem_extremePoints_iff_left.mpr ⟨⟨hyW, hy⟩, fun x₁ hx₁ _ _ _ ↦ ?_⟩
          have hx₁W : x₁ ∈ W := hx₁.1
          rw [hW_bot] at hx₁W
          exact hx₁W
        exact ⟨0, subset_convexHull ℝ _ h0_ext, 0, W.zero_mem, fun _ ↦ by simp, by simp⟩
      · obtain ⟨v, hvW, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_bot
        have hv_pos : ∃ i, 0 < ⟪a i, v⟫ := hrec v hvW hv_ne
        have hv_neg : ∃ i, 0 < ⟪a i, -v⟫ := hrec (-v) (W.neg_mem hvW) (neg_ne_zero.mpr hv_ne)
        obtain ⟨t₁, i₁, ht₁_nn, hi₁_pos, hy₁_Q, hy₁_eq⟩ := exists_min_ray_step a η hy hv_pos
        obtain ⟨t₂, i₂, ht₂_nn, hi₂_pos, hy₂_Q, hy₂_eq⟩ := exists_min_ray_step a η hy hv_neg
        let y₁ : E := y + t₁ • v
        let y₂ : E := y + t₂ • (-v)
        have hy₁W : y₁ ∈ W := W.add_mem hyW (W.smul_mem t₁ hvW)
        have hy₂W : y₂ ∈ W := W.add_mem hyW (W.smul_mem t₂ (W.neg_mem hvW))
        obtain ⟨p₁, hp₁, d₁, hd₁W, hd₁_rec, hy₁_decomp⟩ :=
          hface_lift i₁ y₁ hy₁W hy₁_Q hy₁_eq ⟨v, hvW, hi₁_pos.ne'⟩
        obtain ⟨p₂, hp₂, d₂, hd₂W, hd₂_rec, hy₂_decomp⟩ :=
          hface_lift i₂ y₂ hy₂W hy₂_Q hy₂_eq ⟨-v, W.neg_mem hvW, hi₂_pos.ne'⟩
        have hd₁_0 : d₁ = 0 := by
          by_contra hne0
          obtain ⟨i, hi⟩ := hrec d₁ hd₁W hne0
          linarith [hd₁_rec i]
        have hd₂_0 : d₂ = 0 := by
          by_contra hne0
          obtain ⟨i, hi⟩ := hrec d₂ hd₂W hne0
          linarith [hd₂_rec i]
        rw [hd₁_0, add_zero] at hy₁_decomp
        rw [hd₂_0, add_zero] at hy₂_decomp
        rcases eq_or_lt_of_le (add_nonneg ht₁_nn ht₂_nn) with hsum0 | hsum_pos
        · have ht₁0 : t₁ = 0 := by linarith
          refine ⟨p₁, hp₁, 0, W.zero_mem, fun _ ↦ by simp, ?_⟩
          simpa [y₁, ht₁0] using hy₁_decomp
        · let α : ℝ := t₂ / (t₁ + t₂)
          let β : ℝ := t₁ / (t₁ + t₂)
          have hα : 0 ≤ α := div_nonneg ht₂_nn hsum_pos.le
          have hβ : 0 ≤ β := div_nonneg ht₁_nn hsum_pos.le
          have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [hsum_pos.ne']; ring
          have hy_comb : y = α • p₁ + β • p₂ := by
            rw [← hy₁_decomp, ← hy₂_decomp]
            dsimp [y₁, y₂, α, β]
            have h1 : t₂ / (t₁ + t₂) + t₁ / (t₁ + t₂) = 1 := by
              field_simp [hsum_pos.ne']; ring
            have h2 : (t₂ / (t₁ + t₂)) * t₁ - (t₁ / (t₁ + t₂)) * t₂ = 0 := by ring
            calc y = (t₂ / (t₁ + t₂) + t₁ / (t₁ + t₂)) • y +
                    ((t₂ / (t₁ + t₂)) * t₁ - (t₁ / (t₁ + t₂)) * t₂) • v := by
                  rw [h1, h2, one_smul, zero_smul, add_zero]
              _ = (t₂ / (t₁ + t₂)) • (y + t₁ • v) + (t₁ / (t₁ + t₂)) • (y + t₂ • (-v)) := by
                  module
          exact ⟨α • p₁ + β • p₂,
            (convex_convexHull ℝ (extremePoints ℝ Q)) hp₁ hp₂ hα hβ hαβ,
            0, W.zero_mem, fun _ ↦ by simp, by rw [hy_comb, add_zero]⟩

private lemma exists_inj_linear_bound_on_submodule {E κ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (W : Submodule ℝ E)
    (a : κ → E) (I : Finset κ) (hI : ∀ w ∈ W, (∀ i ∈ I, ⟪a i, w⟫ = 0) → w = 0) :
    ∃ c > 0, ∀ w ∈ W, ‖w‖ ≤ c * ⨆ i : I, |⟪a i.val, w⟫| := by
  classical
  by_cases hbot : W = ⊥
  · refine ⟨1, zero_lt_one, fun w hw ↦ ?_⟩
    have hw0 : w = 0 := by rw [hbot] at hw; exact hw
    simp [hw0]
  · obtain ⟨w₀, hw₀W, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    let T : W →L[ℝ] (I → ℝ) := LinearMap.toContinuousLinearMap
      { toFun := fun w i ↦ ⟪a i.val, w.val⟫
        map_add' := fun _ _ ↦ by ext i; simp [inner_add_right]
        map_smul' := fun r w ↦ by ext i; simp [inner_smul_right] }
    have hT_inj : ∀ w : W, T w = 0 → w = 0 := fun w hw ↦ by
      ext1
      exact hI w.val w.property fun i hi ↦ by simpa [T] using congrFun hw ⟨i, hi⟩
    let u₀ : W := ‖w₀‖⁻¹ • ⟨w₀, hw₀W⟩
    have hu₀_mem : u₀ ∈ Metric.sphere (0 : W) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
      change ‖w₀‖⁻¹ * ‖w₀‖ = 1
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)
    obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
      (isCompact_sphere (0 : W) 1).exists_isMinOn ⟨u₀, hu₀_mem⟩
        (continuous_norm.comp T.continuous).continuousOn
    have hδ_pos : 0 < ‖T uStar‖ := norm_pos_iff.mpr fun h0 ↦ by
      have h0' : uStar = 0 := hT_inj uStar h0
      rw [Metric.mem_sphere, h0', dist_zero_right, norm_zero] at huStar_mem
      norm_num at huStar_mem
    refine ⟨‖T uStar‖⁻¹, inv_pos.mpr hδ_pos, fun w hwW ↦ ?_⟩
    let w' : W := ⟨w, hwW⟩
    have hw_le : ‖w'‖ ≤ ‖T uStar‖⁻¹ * ‖T w'‖ := by
      by_cases hw0 : w' = 0
      · simp [hw0]
      · have hwn_pos : 0 < ‖w'‖ := norm_pos_iff.mpr hw0
        have hunit : ‖w'‖⁻¹ • w' ∈ Metric.sphere (0 : W) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ hwn_pos.ne']
        have hle : ‖T uStar‖ ≤ ‖w'‖⁻¹ * ‖T w'‖ := by
          simpa [map_smul, norm_smul, norm_inv, norm_norm] using huStar_min hunit
        have hmul : ‖T uStar‖ * ‖w'‖ ≤ ‖T w'‖ := by
          have h := mul_le_mul_of_nonneg_right hle hwn_pos.le
          rwa [mul_comm (‖w'‖⁻¹), mul_assoc, inv_mul_cancel₀ hwn_pos.ne', mul_one] at h
        calc ‖w'‖ = ‖T uStar‖⁻¹ * (‖T uStar‖ * ‖w'‖) := (inv_mul_cancel_left₀ hδ_pos.ne' _).symm
          _ ≤ ‖T uStar‖⁻¹ * ‖T w'‖ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hδ_pos.le)
    have hTw_le : ‖T w'‖ ≤ ⨆ i : I, |⟪a i.val, w⟫| := by
      by_cases hIne : Nonempty I
      · rw [pi_norm_le_iff_of_nonneg (le_ciSup_of_le (Finite.bddAbove_range _)
          (Classical.arbitrary I) (abs_nonneg _))]
        intro i
        simpa [T, Real.norm_eq_abs] using
          le_ciSup (Finite.bddAbove_range fun j : I ↦ |⟪a j.val, w⟫|) i
      · have : IsEmpty I := not_nonempty_iff.mp hIne
        rw [pi_norm_le_iff_of_nonneg (by simp)]
        intro i
        exact (IsEmpty.false i).elim
    exact hw_le.trans (mul_le_mul_of_nonneg_left hTw_le (inv_nonneg.mpr hδ_pos.le))

private lemma extremePoints_norm_le_of_submodule {E κ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype κ] (W₀ : Submodule ℝ E)
    (a : κ → E) (cI : Finset κ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hcI_le : ∀ I, cI I ≤ C)
    (hcI : ∀ I : Finset κ, (∀ w ∈ W₀, (∀ i ∈ I, ⟪a i, w⟫ = 0) → w = 0) →
      ∀ w ∈ W₀, ‖w‖ ≤ cI I * ⨆ i : I, |⟪a i.val, w⟫|)
    (η : κ → ℝ) {v : E} (hv : v ∈ extremePoints ℝ {x : E | x ∈ W₀ ∧ ∀ i, ⟪a i, x⟫ ≤ η i}) :
    ‖v‖ ≤ C * ‖η‖ := by
  classical
  let Q₀ : Set E := {x : E | x ∈ W₀ ∧ ∀ i, ⟪a i, x⟫ ≤ η i}
  let I : Finset κ := Finset.univ.filter fun i ↦ ⟪a i, v⟫ = η i
  have hI_free : ∀ w ∈ W₀, (∀ i ∈ I, ⟪a i, w⟫ = 0) → w = 0 := fun w hwW hwI ↦ by
    by_contra hw0
    let J : Finset κ := Finset.univ.filter fun i ↦ ⟪a i, v⟫ < η i
    have ht_exists : ∃ t : ℝ, 0 < t ∧ ∀ i ∈ J, t * (‖a i‖ * ‖w‖ + 1) ≤ η i - ⟪a i, v⟫ := by
      by_cases hJ : J.Nonempty
      · have hmin_pos : 0 < J.inf' hJ fun i ↦ (η i - ⟪a i, v⟫) / (‖a i‖ * ‖w‖ + 1) :=
          (Finset.lt_inf'_iff hJ).mpr fun i hi ↦
            div_pos (sub_pos.mpr (Finset.mem_filter.mp hi).2) (by positivity)
        let t := J.inf' hJ fun i ↦ (η i - ⟪a i, v⟫) / (‖a i‖ * ‖w‖ + 1)
        refine ⟨t, hmin_pos, fun i hi ↦ ?_⟩
        have hle : t ≤ (η i - ⟪a i, v⟫) / (‖a i‖ * ‖w‖ + 1) := Finset.inf'_le _ hi
        exact (le_div_iff₀ (by positivity : 0 < ‖a i‖ * ‖w‖ + 1)).mp hle
      · rw [Finset.not_nonempty_iff_eq_empty] at hJ
        exact ⟨1, zero_lt_one, fun i hi ↦ by simp [hJ] at hi⟩
    obtain ⟨t, ht_pos, htJ⟩ := ht_exists
    have hmem_pm (s : ℝ) (hs : |s| ≤ t) : v + s • w ∈ Q₀ := by
      refine ⟨W₀.add_mem hv.1.1 (W₀.smul_mem s hwW), fun i ↦ ?_⟩
      rw [inner_add_right, inner_smul_right]
      by_cases hiI : i ∈ I
      · rw [hwI i hiI, mul_zero, add_zero]; exact hv.1.2 i
      · have hiJ : i ∈ J := Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, lt_of_le_of_ne (hv.1.2 i) fun heq ↦
            hiI (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)⟩
        have hcs : s * ⟪a i, w⟫ ≤ t * (‖a i‖ * ‖w‖ + 1) := by
          calc s * ⟪a i, w⟫ ≤ |s * ⟪a i, w⟫| := le_abs_self _
            _ = |s| * |⟪a i, w⟫| := abs_mul _ _
            _ ≤ t * (‖a i‖ * ‖w‖ + 1) :=
                mul_le_mul hs ((abs_real_inner_le_norm (a i) w).trans (by linarith))
                  (abs_nonneg _) ht_pos.le
        linarith [htJ i hiJ]
    have hv_seg : v ∈ openSegment ℝ (v + t • w) (v + (-t) • w) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    have hv_eq := (mem_extremePoints_iff_left.mp hv).2
      (v + t • w) (hmem_pm t (by simp [abs_of_pos ht_pos]))
      (v + (-t) • w) (hmem_pm (-t) (by simp [abs_neg, abs_of_pos ht_pos])) hv_seg
    have htw0 : t • w = 0 := by simpa using hv_eq
    exact hw0 ((smul_eq_zero.mp htw0).resolve_left ht_pos.ne')
  have hsup_le : (⨆ i : I, |⟪a i.val, v⟫|) ≤ ‖η‖ := by
    by_cases hIne : Nonempty I
    · refine ciSup_le fun i ↦ ?_
      have heq : ⟪a i.val, v⟫ = η i.val := (Finset.mem_filter.mp i.property).2
      rw [heq]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm η i.val
    · have : IsEmpty I := not_nonempty_iff.mp hIne
      simp [norm_nonneg η]
  have hsup_nn : 0 ≤ ⨆ i : I, |⟪a i.val, v⟫| := by
    by_cases hIne : Nonempty I
    · exact le_ciSup_of_le (Finite.bddAbove_range _) (Classical.arbitrary I) (abs_nonneg _)
    · have : IsEmpty I := not_nonempty_iff.mp hIne
      simp
  calc ‖v‖ ≤ cI I * ⨆ i : I, |⟪a i.val, v⟫| := hcI I hI_free v hv.1.1
    _ ≤ C * ‖η‖ := mul_le_mul (hcI_le I) hsup_le hsup_nn hC_pos.le

/-- **Bounded-plus-recession decomposition for half-space polyhedra.** For any real matrix
`A : Matrix κ ι ℝ`, there exists a constant `C > 0` depending only on `A` such that for every
`η : κ → ℝ` and every `y ∈ A.halfspacePolyhedron η`, there exist `p ∈ A.halfspacePolyhedron η`
and `d ∈ A.halfspacePolyhedron 0` with `y = p + d` and `‖p‖ ≤ C * ‖η‖`. -/
theorem exists_bounded_add_recession_halfspacePolyhedron {κ ι : Type*} [Fintype κ] [Fintype ι]
    (A : Matrix κ ι ℝ) :
    ∃ C > 0, ∀ (η : κ → ℝ) (y : ι → ℝ), y ∈ A.halfspacePolyhedron η →
      ∃ p ∈ A.halfspacePolyhedron η, ∃ d ∈ A.halfspacePolyhedron 0,
        y = p + d ∧ ‖p‖ ≤ C * ‖η‖ := by
  classical
  let E := EuclideanSpace ℝ ι
  let a : κ → E := fun i ↦ (WithLp.equiv 2 (ι → ℝ)).symm (A i)
  have ha_inner (i : κ) (x : E) : ⟪a i, x⟫ = (A *ᵥ x.ofLp) i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [a, star_trivial, dotProduct, Matrix.mulVec]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  let L : Submodule ℝ E := ⨅ i : κ, LinearMap.ker (innerSL ℝ (a i)).toLinearMap
  let W₀ : Submodule ℝ E := Lᗮ
  have hL_char (v : E) : v ∈ L ↔ ∀ i, ⟪a i, v⟫ = 0 := by simp [L]
  have hW₀_free : ∀ w ∈ W₀, (∀ i, ⟪a i, w⟫ = 0) → w = 0 := fun w hwW h0 ↦ by
    have hinner0 : ⟪w, w⟫ = 0 := (Submodule.mem_orthogonal' L w).mp hwW w ((hL_char w).mpr h0)
    exact inner_self_eq_zero.mp hinner0
  have hbound : ∀ I : Finset κ, ∃ cI > 0,
      (∀ w ∈ W₀, (∀ i ∈ I, ⟪a i, w⟫ = 0) → w = 0) →
        ∀ w ∈ W₀, ‖w‖ ≤ cI * ⨆ i : I, |⟪a i.val, w⟫| := fun I ↦ by
    by_cases hI : ∀ w ∈ W₀, (∀ i ∈ I, ⟪a i, w⟫ = 0) → w = 0
    · obtain ⟨cI, hcI_pos, hcI⟩ := exists_inj_linear_bound_on_submodule W₀ a I hI
      exact ⟨cI, hcI_pos, fun _ ↦ hcI⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hI⟩
  choose cI hcI_pos hcI using hbound
  let C : ℝ := 1 + ∑ I : Finset κ, cI I
  have hC_pos : 0 < C :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun I _ ↦ (hcI_pos I).le)
  have hcI_le (I : Finset κ) : cI I ≤ C := by
    have := Finset.single_le_sum (fun K _ ↦ (hcI_pos K).le) (Finset.mem_univ I)
    linarith
  refine ⟨C, hC_pos, fun η y hy ↦ ?_⟩
  let yE : E := (WithLp.equiv 2 (ι → ℝ)).symm y
  obtain ⟨yL, hyL_mem, yPerp, hyPerp_mem, hy_add⟩ := L.exists_add_mem_mem_orthogonal yE
  have hyPerp_Q : ∀ i, ⟪a i, yPerp⟫ ≤ η i := fun i ↦ by
    have h0 : ⟪a i, yL⟫ = 0 := (hL_char yL).mp hyL_mem i
    have hsum : ⟪a i, yE⟫ = ⟪a i, yL⟫ + ⟪a i, yPerp⟫ := by
      rw [hy_add, inner_add_right]
    have hyE_le : ⟪a i, yE⟫ ≤ η i := by rw [ha_inner]; exact hy i
    linarith
  obtain ⟨pE, hpE_conv, dE, _hdE_mem, hdE_rec, hyPerp_eq⟩ :=
    line_free_polyhedron_decomp a (Module.finrank ℝ W₀) W₀ le_rfl hW₀_free η yPerp
      hyPerp_mem hyPerp_Q
  let Q₀ : Set E := {x : E | x ∈ W₀ ∧ ∀ i, ⟪a i, x⟫ ≤ η i}
  have hpE_Q₀ : pE ∈ Q₀ := by
    have hconvQ₀ : Convex ℝ Q₀ := fun x hx z hz α β hα hβ hαβ ↦ by
      refine ⟨W₀.add_mem (W₀.smul_mem α hx.1) (W₀.smul_mem β hz.1), fun i ↦ ?_⟩
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have h1 := mul_le_mul_of_nonneg_left (hx.2 i) hα
      have h2 := mul_le_mul_of_nonneg_left (hz.2 i) hβ
      calc α * ⟪a i, x⟫ + β * ⟪a i, z⟫ ≤ α * η i + β * η i := add_le_add h1 h2
        _ = (α + β) * η i := by ring
        _ = η i := by rw [hαβ, one_mul]
    exact convexHull_min extremePoints_subset hconvQ₀ hpE_conv
  have hpE_norm : ‖pE‖ ≤ C * ‖η‖ := by
    have hsub : extremePoints ℝ Q₀ ⊆ Metric.closedBall (0 : E) (C * ‖η‖) := fun v hv ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact extremePoints_norm_le_of_submodule W₀ a cI C hC_pos hcI_le hcI η hv
    have hpE_ball : pE ∈ Metric.closedBall (0 : E) (C * ‖η‖) :=
      convexHull_min hsub (convex_closedBall (0 : E) (C * ‖η‖)) hpE_conv
    simpa [Metric.mem_closedBall, dist_zero_right] using hpE_ball
  refine ⟨pE.ofLp, ?_, (dE + yL).ofLp, ?_, ?_, ?_⟩
  · rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    intro i; rw [← ha_inner]; exact hpE_Q₀.2 i
  · rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    intro i; rw [← ha_inner, inner_add_right, (hL_char yL).mp hyL_mem i, add_zero]
    exact hdE_rec i
  · have hsum : yE = pE + (dE + yL) := by
      calc yE = yL + yPerp := hy_add
        _ = yL + (pE + dE) := by rw [hyPerp_eq]
        _ = pE + (dE + yL) := by abel
    ext j
    have hj : yE j = (pE + (dE + yL)) j := congrArg (fun z : E ↦ z j) hsum
    rw [PiLp.add_apply] at hj
    simpa [yE] using hj
  · exact (norm_ofLp_le_norm pE).trans hpE_norm

end UniformHoffman

/-! ### Real Continuous Case (`S = ∅`) Without Rationality -/

section ContinuousCase

/-- Without any rationality assumption on `A : Matrix κ ι ℝ`, the half-space polyhedron mapping
`A.halfspacePolyhedron` is upper semicontinuous on its feasible domain
`{η | (A.halfspacePolyhedron η).Nonempty}`. -/
theorem isUpperSemicontinuousSetValuedOn_halfspacePolyhedron {κ ι : Type*}
    [Fintype κ] [Fintype ι] (A : Matrix κ ι ℝ) :
    Dynamics.IsUpperSemicontinuousSetValuedOn A.halfspacePolyhedron
      {η | (A.halfspacePolyhedron η).Nonempty} := by
  obtain ⟨C, hC_pos, hC⟩ := exists_uniform_hoffman_dist_rhs A
  intro η₀ hη₀ ν hν
  refine ⟨ν / C, div_pos hν hC_pos, fun η _ hdist y hy ↦ ?_⟩
  obtain ⟨y₀, hy₀, hdy⟩ := hC hη₀ y hy
  refine Metric.mem_thickening_iff.mpr ⟨y₀, hy₀, ?_⟩
  rw [dist_eq_norm] at hdist
  have hlt : C * ‖η - η₀‖ < C * (ν / C) := mul_lt_mul_of_pos_left hdist hC_pos
  rw [mul_div_cancel₀ _ hC_pos.ne'] at hlt
  exact hdy.trans_lt hlt

/-- Without any rationality assumption on `A : Matrix κ ι ℝ`, the half-space polyhedron mapping
`A.halfspacePolyhedron` is lower semicontinuous on its feasible domain
`{η | (A.halfspacePolyhedron η).Nonempty}`. -/
theorem isLowerSemicontinuousSetValuedOn_halfspacePolyhedron {κ ι : Type*}
    [Finite κ] [Fintype ι] (A : Matrix κ ι ℝ) :
    Dynamics.IsLowerSemicontinuousSetValuedOn A.halfspacePolyhedron
      {η | (A.halfspacePolyhedron η).Nonempty} := by
  classical
  let _ := Fintype.ofFinite κ
  obtain ⟨C, hC_pos, hC⟩ := exists_uniform_hoffman_dist_rhs A
  intro η₀ _
  rw [Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff_metric]
  intro y₀ hy₀ ε hε
  refine ⟨ε / C, div_pos hε hC_pos, fun η hη hdist ↦ ?_⟩
  obtain ⟨w, hw, hdw⟩ := hC hη y₀ hy₀
  rw [dist_comm] at hdw
  rw [dist_eq_norm] at hdist
  have hnorm_symm : ‖η₀ - η‖ = ‖η - η₀‖ := by rw [← norm_neg (η - η₀), neg_sub]
  rw [hnorm_symm] at hdw
  have hlt : C * ‖η - η₀‖ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hC_pos
  rw [mul_div_cancel₀ _ hC_pos.ne'] at hlt
  exact ⟨w, hw, hdw.trans_lt hlt⟩

/-- Without any rationality assumption on `A : Matrix κ ι ℝ`, the half-space polyhedron mapping
`A.halfspacePolyhedron` is continuous (`Dynamics.IsContinuousSetValuedOn`) on its feasible
domain `{η | (A.halfspacePolyhedron η).Nonempty}`. -/
theorem isContinuousSetValuedOn_halfspacePolyhedron {κ ι : Type*}
    [Fintype κ] [Fintype ι] (A : Matrix κ ι ℝ) :
    Dynamics.IsContinuousSetValuedOn A.halfspacePolyhedron
      {η | (A.halfspacePolyhedron η).Nonempty} :=
  Dynamics.isContinuousSetValuedOn_iff_and.mpr
    ⟨isUpperSemicontinuousSetValuedOn_halfspacePolyhedron A,
      isLowerSemicontinuousSetValuedOn_halfspacePolyhedron A⟩

/-- Without any rationality assumption on `A : Matrix κ ι ℝ`, `mixedIntFeasibleSet A ∅` is upper
semicontinuous on `mixedIntFeasibleDom A ∅`. -/
theorem isUpperSemicontinuousSetValuedOn_mixedIntFeasibleSet_empty {κ ι : Type*}
    [Fintype κ] [Fintype ι] (A : Matrix κ ι ℝ) :
    Dynamics.IsUpperSemicontinuousSetValuedOn (mixedIntFeasibleSet A ∅)
      (mixedIntFeasibleDom A ∅) := by
  simpa [mixedIntFeasibleSet_empty, mixedIntFeasibleDom_def] using
    isUpperSemicontinuousSetValuedOn_halfspacePolyhedron A

/-- Without any rationality assumption on `A : Matrix κ ι ℝ`, `mixedIntFeasibleSet A ∅` is lower
semicontinuous on `mixedIntFeasibleDom A ∅`. -/
theorem isLowerSemicontinuousSetValuedOn_mixedIntFeasibleSet_empty {κ ι : Type*}
    [Finite κ] [Fintype ι] (A : Matrix κ ι ℝ) :
    Dynamics.IsLowerSemicontinuousSetValuedOn (mixedIntFeasibleSet A ∅)
      (mixedIntFeasibleDom A ∅) := by
  simpa [mixedIntFeasibleSet_empty, mixedIntFeasibleDom_def] using
    isLowerSemicontinuousSetValuedOn_halfspacePolyhedron A

/-- Without any rationality assumption on `A : Matrix κ ι ℝ`, `mixedIntFeasibleSet A ∅` is
continuous (`Dynamics.IsContinuousSetValuedOn`) on `mixedIntFeasibleDom A ∅`. -/
theorem isContinuousSetValuedOn_mixedIntFeasibleSet_empty {κ ι : Type*}
    [Fintype κ] [Fintype ι] (A : Matrix κ ι ℝ) :
    Dynamics.IsContinuousSetValuedOn (mixedIntFeasibleSet A ∅)
      (mixedIntFeasibleDom A ∅) :=
  Dynamics.isContinuousSetValuedOn_iff_and.mpr
    ⟨isUpperSemicontinuousSetValuedOn_mixedIntFeasibleSet_empty A,
      isLowerSemicontinuousSetValuedOn_mixedIntFeasibleSet_empty A⟩

/-- For any real matrix `A : Matrix κ ι ℝ` (without rationality), the continuous feasible domain
`{η | (A.halfspacePolyhedron η).Nonempty}` is closed. -/
theorem isClosed_halfspacePolyhedron_dom {κ ι : Type*} [Finite κ] [Fintype ι]
    (A : Matrix κ ι ℝ) :
    IsClosed {η : κ → ℝ | (A.halfspacePolyhedron η).Nonempty} := by
  classical
  let _ := Fintype.ofFinite κ
  have heq : {η : κ → ℝ | (A.halfspacePolyhedron η).Nonempty} =
      ⋂ w : κ → ℝ, ⋂ (_ : 0 ≤ w), ⋂ (_ : Aᵀ *ᵥ w = 0), {η : κ → ℝ | 0 ≤ w ⬝ᵥ η} := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    change (∃ x, A *ᵥ x ≤ η) ↔ _
    rw [A.exists_mulVec_le_iff_not_exists_dual η]
    push Not
    exact Iff.rfl
  rw [heq]
  refine isClosed_iInter fun w ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_
  have hcont : Continuous fun η : κ → ℝ ↦ w ⬝ᵥ η :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
  exact isClosed_le continuous_const hcont

/-- For any real matrix `A : Matrix κ ι ℝ` (without rationality), the continuous feasible parameter
domain `mixedIntFeasibleDom A ∅` is closed. -/
theorem isClosed_mixedIntFeasibleDom_empty {κ ι : Type*} [Finite κ] [Fintype ι]
    (A : Matrix κ ι ℝ) :
    IsClosed (mixedIntFeasibleDom A ∅) := by
  simpa [mixedIntFeasibleDom_def, mixedIntFeasibleSet_empty] using
    isClosed_halfspacePolyhedron_dom A

end ContinuousCase

/-! ### Bank–Hansel Representation and Upper Semicontinuity (Rational `A`) -/

section BankHanselUpperSemicontinuous

private lemma sum_mem_intPoints_finset {ι α : Type*} (s : Finset α) (f : α → ι → ℝ)
    (hf : ∀ a ∈ s, f a ∈ intPoints ι) : (∑ a ∈ s, f a) ∈ intPoints ι := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_intPoints (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- **Bounded-plus-zero decomposition under matrix rationality.** If `A : Matrix κ ι ℝ` is rational
(`IsRational A`), there exist constants `C₀ ≥ 0` and `C₁ ≥ 0` (depending only on `A`) such that
for any integer-constrained coordinate set `S : Set ι`, any `η : κ → ℝ`, and any
`y ∈ mixedIntFeasibleSet A S η`, there exist `k ∈ mixedIntFeasibleSet A S η` and
`d ∈ mixedIntFeasibleSet A S 0` with `y = k + d` and `‖k‖ ≤ C₀ + C₁ * ‖η‖`. -/
theorem exists_bounded_add_zero_of_isRational {κ ι : Type*} [Fintype κ] [Fintype ι]
    {A : Matrix κ ι ℝ} (hA : IsRational A) (S : Set ι) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ (η : κ → ℝ) (y : ι → ℝ), y ∈ mixedIntFeasibleSet A S η →
        ∃ k ∈ mixedIntFeasibleSet A S η, ∃ d ∈ mixedIntFeasibleSet A S 0,
          y = k + d ∧ ‖k‖ ≤ C₀ + C₁ * ‖η‖ := by
  classical
  have hP₀ : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft ι)
      (A.halfspacePolyhedron 0) :=
    hA.isRationalPolyhedron_halfspacePolyhedron_zero
  have hne₀ : (A.halfspacePolyhedron 0).Nonempty := ⟨0, by simp⟩
  obtain ⟨_V, R, _, _, hR_int, _hP₀_eq, hrec₀⟩ :=
    exists_finset_conv_add_cone_of_isRationalPolyhedron hP₀ hne₀
  rw [Matrix.recessionCone_halfspacePolyhedron hne₀] at hrec₀
  have hR_cone (r : ι → ℝ) (hr : r ∈ R) : r ∈ A.halfspacePolyhedron 0 := by
    rw [hrec₀]; exact PointedCone.subset_hull hr
  obtain ⟨C₁, hC₁_pos, hdecomp⟩ := exists_bounded_add_recession_halfspacePolyhedron A
  let C₀ : ℝ := ∑ r ∈ R, ‖r‖
  have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun r _ ↦ norm_nonneg r
  refine ⟨C₀, C₁, hC₀_nn, hC₁_pos.le, fun η y hy ↦ ?_⟩
  obtain ⟨p, hp, d₀, hd₀, hy_eq, hp_norm⟩ := hdecomp η y hy.1
  have hd₀_hull : d₀ ∈ PointedCone.hull ℝ (R : Set (ι → ℝ)) := by
    rw [← SetLike.mem_coe, ← hrec₀]; exact hd₀
  obtain ⟨μ, -, hμ⟩ := Submodule.mem_span_finset.mp hd₀_hull
  have hμ_eq : ∑ r ∈ R, (μ r : ℝ) • r = d₀ := by simpa only [← Nonneg.coe_smul] using hμ
  let fVec : ι → ℝ := ∑ r ∈ R, Int.fract (μ r : ℝ) • r
  let d : ι → ℝ := ∑ r ∈ R, (⌊(μ r : ℝ)⌋ : ℝ) • r
  have hd₀_split : d₀ = fVec + d := by
    rw [← hμ_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← add_smul, add_comm, Int.floor_add_fract]
  have hf_half : fVec ∈ A.halfspacePolyhedron 0 := by
    rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    intro i
    simp only [fVec, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    exact Finset.sum_nonpos fun r hr ↦
      mul_nonpos_of_nonneg_of_nonpos (Int.fract_nonneg _) (hR_cone r hr i)
  have hf_norm : ‖fVec‖ ≤ C₀ := by
    calc ‖fVec‖ ≤ ∑ r ∈ R, ‖Int.fract (μ r : ℝ) • r‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ R, 1 * ‖r‖ := Finset.sum_le_sum fun r _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact mul_le_mul_of_nonneg_right (Int.fract_lt_one _).le (norm_nonneg _)
      _ = C₀ := by simp [C₀]
  have hd_half : d ∈ A.halfspacePolyhedron 0 := by
    rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    intro i
    simp only [d, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    refine Finset.sum_nonpos fun r hr ↦ mul_nonpos_of_nonneg_of_nonpos ?_ (hR_cone r hr i)
    exact_mod_cast Int.floor_nonneg.mpr (μ r).val_nonneg
  have hd_int : d ∈ intPoints ι := by
    refine sum_mem_intPoints_finset R (fun r ↦ (⌊(μ r : ℝ)⌋ : ℝ) • r) fun r hr ↦ ?_
    rw [Int.cast_smul_eq_zsmul]
    exact zsmul_mem_intPoints (hR_int hr) ⌊(μ r : ℝ)⌋
  have hd_feas : d ∈ mixedIntFeasibleSet A S 0 :=
    ⟨hd_half, fun i _ ↦ mem_intPoints_iff.mp hd_int i⟩
  let k : ι → ℝ := p + fVec
  have hk_half : k ∈ A.halfspacePolyhedron η := by
    rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    intro i
    simp only [k, Matrix.mulVec_add, Pi.add_apply]
    have hp_i : (A *ᵥ p) i ≤ η i := Matrix.mem_halfspacePolyhedron_iff.mp hp i
    have hf_i : (A *ᵥ fVec) i ≤ 0 := Matrix.mem_halfspacePolyhedron_iff.mp hf_half i
    linarith
  have hy_kd : y = k + d := by rw [hy_eq, hd₀_split]; dsimp [k]; abel
  have hk_int : k ∈ mixedIntPoints S := by
    rw [mem_mixedIntPoints_iff]
    intro i hi
    obtain ⟨zy, hzy⟩ := hy.2 i hi
    obtain ⟨zd, hzd⟩ := hd_feas.2 i hi
    refine ⟨zy - zd, ?_⟩
    have hki : k i = y i - d i := by rw [hy_kd]; simp
    rw [Int.cast_sub, hzy, hzd, hki]
  refine ⟨k, ⟨hk_half, hk_int⟩, d, hd_feas, hy_kd, ?_⟩
  calc ‖k‖ ≤ ‖p‖ + ‖fVec‖ := norm_add_le p fVec
    _ ≤ C₁ * ‖η‖ + C₀ := add_le_add hp_norm hf_norm
    _ = C₀ + C₁ * ‖η‖ := add_comm _ _

/-- **Closedness of feasible domain under matrix rationality.** If `A : Matrix κ ι ℝ` is rational
(`IsRational A`), then for any `S : Set ι`, the feasible parameter domain
`mixedIntFeasibleDom A S` is closed. -/
theorem isClosed_mixedIntFeasibleDom_of_isRational {κ ι : Type*} [Finite κ] [Fintype ι]
    {A : Matrix κ ι ℝ} (hA : IsRational A) (S : Set ι) :
    IsClosed (mixedIntFeasibleDom A S) := by
  classical
  let _ := Fintype.ofFinite κ
  rw [← isSeqClosed_iff_isClosed]
  obtain ⟨C₀, C₁, _hC₀_nn, hC₁_nn, hdecomp⟩ := exists_bounded_add_zero_of_isRational hA S
  intro ηseq η₀ hmem hlim
  have hk_exists : ∀ n : ℕ, ∃ k ∈ mixedIntFeasibleSet A S (ηseq n), ‖k‖ ≤ C₀ + C₁ * ‖ηseq n‖ :=
    fun n ↦ by
      obtain ⟨y, hy⟩ := hmem n
      obtain ⟨k, hk, _, _, _, hk_norm⟩ := hdecomp (ηseq n) y hy
      exact ⟨k, hk, hk_norm⟩
  choose kseq hk_mem hk_norm using hk_exists
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  let M : ℝ := max (‖η₀‖ + 1) (∑ n ∈ Finset.range N, ‖ηseq n‖)
  let R : ℝ := C₀ + C₁ * M
  have hk_ball : ∀ n : ℕ, kseq n ∈ Metric.closedBall (0 : ι → ℝ) R := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hη_le : ‖ηseq n‖ ≤ M := by
      rcases lt_or_ge n N with hn | hn
      · exact (Finset.single_le_sum (fun m _ ↦ norm_nonneg (ηseq m))
          (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
      · have hd1 : ‖ηseq n - η₀‖ < 1 := by simpa [dist_eq_norm] using hN n hn
        have htri := norm_add_le (ηseq n - η₀) η₀
        rw [sub_add_cancel] at htri
        exact (by linarith : ‖ηseq n‖ ≤ ‖η₀‖ + 1).trans (le_max_left _ _)
    exact (hk_norm n).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hη_le hC₁_nn))
  obtain ⟨k₀, _, φ, hφ_mono, hk_sub⟩ :=
    (isCompact_closedBall (0 : ι → ℝ) R).tendsto_subseq hk_ball
  have hAy₀ : A *ᵥ k₀ ≤ η₀ := fun i ↦ by
    have hcont_row : Continuous fun y : ι → ℝ ↦ (A *ᵥ y) i :=
      continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)
    exact le_of_tendsto_of_tendsto (hcont_row.continuousAt.tendsto.comp hk_sub)
      ((continuous_apply i).continuousAt.tendsto.comp (hlim.comp hφ_mono.tendsto_atTop))
      (Eventually.of_forall fun n ↦ (hk_mem (φ n)).1 i)
  have hk₀_int : k₀ ∈ mixedIntPoints S :=
    (isClosed_mixedIntPoints S).mem_of_tendsto hk_sub
      (Eventually.of_forall fun n ↦ (hk_mem (φ n)).2)
  exact ⟨k₀, hAy₀, hk₀_int⟩

/-- **Bank–Hansel compact-slice representation.** If `A : Matrix κ ι ℝ` is rational, then for any
`S : Set ι` there exists a set-valued map `K : (κ → ℝ) → Set (ι → ℝ)` that is upper
semicontinuous on `Γ = mixedIntFeasibleDom A S` (`Dynamics.IsUpperSemicontinuousSetValuedOn`),
has compact nonempty images on `Γ`, and represents `mixedIntFeasibleSet A S` as
`mixedIntFeasibleSet A S η = K η + mixedIntFeasibleSet A S 0` for all `η ∈ Γ`. -/
theorem exists_compact_nonempty_usc_add_zero_of_isRational {κ ι : Type*}
    [Fintype κ] [Fintype ι] {A : Matrix κ ι ℝ} (hA : IsRational A) (S : Set ι) :
    ∃ K : (κ → ℝ) → Set (ι → ℝ),
      Dynamics.IsUpperSemicontinuousSetValuedOn K (mixedIntFeasibleDom A S) ∧
      ∀ η ∈ mixedIntFeasibleDom A S,
        IsCompact (K η) ∧ (K η).Nonempty ∧
          mixedIntFeasibleSet A S η = K η + mixedIntFeasibleSet A S 0 := by
  obtain ⟨C₀, C₁, hC₀_nn, hC₁_nn, hdecomp⟩ := exists_bounded_add_zero_of_isRational hA S
  let K : (κ → ℝ) → Set (ι → ℝ) := fun η ↦
    mixedIntFeasibleSet A S η ∩ Metric.closedBall 0 (C₀ + C₁ * ‖η‖)
  have hK_osc : Dynamics.IsOuterSemicontinuousOn K (mixedIntFeasibleDom A S) := by
    intro η₀ _ ηseq yseq y₀ _ hη_lim hy_mem hy_lim
    have hAy₀ : A *ᵥ y₀ ≤ η₀ := fun i ↦ by
      have hcont_row : Continuous fun y : ι → ℝ ↦ (A *ᵥ y) i :=
        continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)
      exact le_of_tendsto_of_tendsto (hcont_row.continuousAt.tendsto.comp hy_lim)
        ((continuous_apply i).continuousAt.tendsto.comp hη_lim)
        (Eventually.of_forall fun n ↦ (hy_mem n).1.1 i)
    have hy₀_int : y₀ ∈ mixedIntPoints S :=
      (isClosed_mixedIntPoints S).mem_of_tendsto hy_lim
        (Eventually.of_forall fun n ↦ (hy_mem n).1.2)
    have hy₀_norm : ‖y₀‖ ≤ C₀ + C₁ * ‖η₀‖ := by
      have hr_lim : Tendsto (fun n ↦ C₀ + C₁ * ‖ηseq n‖) atTop (𝓝 (C₀ + C₁ * ‖η₀‖)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hη_lim.norm)
      exact le_of_tendsto_of_tendsto hy_lim.norm hr_lim (Eventually.of_forall fun n ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using (hy_mem n).2)
    exact ⟨⟨hAy₀, hy₀_int⟩, by simpa [Metric.mem_closedBall, dist_zero_right] using hy₀_norm⟩
  have hK_bdd : Dynamics.IsLocallyBoundedSetValuedOn K (mixedIntFeasibleDom A S) := by
    intro η₀ _
    rw [Dynamics.isLocallyBoundedSetValuedWithinAt_iff_norm]
    refine ⟨Metric.ball η₀ 1, Metric.ball_mem_nhds η₀ zero_lt_one, C₀ + C₁ * (‖η₀‖ + 1),
      fun ζ hζ y hy ↦ ?_⟩
    have hζ_norm : ‖ζ‖ ≤ ‖η₀‖ + 1 := by
      have h1 : dist ζ η₀ < 1 := Metric.mem_ball.mp hζ.1
      rw [dist_eq_norm] at h1
      have htri := norm_add_le (ζ - η₀) η₀
      rw [sub_add_cancel] at htri
      linarith
    have hy_norm : ‖y‖ ≤ C₀ + C₁ * ‖ζ‖ := by
      simpa [K, Metric.mem_closedBall, dist_zero_right] using hy.2
    exact hy_norm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hζ_norm hC₁_nn))
  have hK_usc : Dynamics.IsUpperSemicontinuousSetValuedOn K (mixedIntFeasibleDom A S) :=
    fun η₀ hη₀ ↦ (hK_osc η₀ hη₀).isUpperSemicontinuousSetValuedWithinAt (hK_bdd η₀ hη₀)
  refine ⟨K, hK_usc, fun η hη ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (isCompact_closedBall 0 (C₀ + C₁ * ‖η‖)).inter_left (isClosed_mixedIntFeasibleSet A S η)
  · obtain ⟨y, hy⟩ := hη
    obtain ⟨k, hk, _, _, _, hk_norm⟩ := hdecomp η y hy
    exact ⟨k, hk, by simpa [Metric.mem_closedBall, dist_zero_right] using hk_norm⟩
  · refine Subset.antisymm (fun y hy ↦ ?_) ?_
    · obtain ⟨k, hk, d, hd, rfl, hk_norm⟩ := hdecomp η y hy
      exact ⟨k, ⟨hk, by simpa [Metric.mem_closedBall, dist_zero_right] using hk_norm⟩, d, hd, rfl⟩
    · rintro _ ⟨k, hk, d, hd, rfl⟩
      refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
      · rw [Matrix.mulVec_add, Pi.add_apply]
        have hk_i : (A *ᵥ k) i ≤ η i := hk.1.1 i
        have hd_i : (A *ᵥ d) i ≤ 0 := hd.1 i
        linarith
      · obtain ⟨zk, hzk⟩ := hk.1.2 i hi
        obtain ⟨zd, hzd⟩ := hd.2 i hi
        exact ⟨zk + zd, by simp [hzk, hzd]⟩

/-- **Bank–Hansel upper semicontinuity of `H` on `Γ`.** If `A : Matrix κ ι ℝ` is rational
(`IsRational A`), then `mixedIntFeasibleSet A S` is upper semicontinuous
(`Dynamics.IsUpperSemicontinuousSetValuedOn`) on `mixedIntFeasibleDom A S`. -/
theorem isUpperSemicontinuousSetValuedOn_mixedIntFeasibleSet {κ ι : Type*}
    [Fintype κ] [Fintype ι] {A : Matrix κ ι ℝ} (hA : IsRational A) (S : Set ι) :
    Dynamics.IsUpperSemicontinuousSetValuedOn (mixedIntFeasibleSet A S)
      (mixedIntFeasibleDom A S) := by
  obtain ⟨K, hK_usc, hK_rep⟩ := exists_compact_nonempty_usc_add_zero_of_isRational hA S
  intro η₀ hη₀ ν hν
  obtain ⟨δ, hδ_pos, hδ⟩ := hK_usc η₀ hη₀ ν hν
  refine ⟨δ, hδ_pos, fun η hη hdist y hy ↦ ?_⟩
  rw [(hK_rep η hη).2.2] at hy
  rcases hy with ⟨k, hk, d, hd, rfl⟩
  obtain ⟨k₀, hk₀, hdk⟩ := Metric.mem_thickening_iff.mp (hδ η hη hdist hk)
  refine Metric.mem_thickening_iff.mpr ⟨k₀ + d, ?_, ?_⟩
  · rw [(hK_rep η₀ hη₀).2.2]; exact ⟨k₀, hk₀, d, hd, rfl⟩
  · simpa [dist_eq_norm] using hdk

end BankHanselUpperSemicontinuous

/-! ### Bank–Hansel Lower Semicontinuity and Sharp Continuity -/

section BankHanselLowerSemicontinuousAndContinuity

/-- **Bank–Hansel lower semicontinuity within `Γ*(η₀)`.** For any real matrix `A : Matrix κ ι ℝ`
and integer-constrained coordinate set `S : Set ι`, `mixedIntFeasibleSet A S` is lower
semicontinuous at `η₀` within `mixedIntProjSupersetDom A S η₀`. -/
theorem isLowerSemicontinuousSetValuedWithinAt_mixedIntFeasibleSet_projSupersetDom
    {κ ι : Type*} [Finite κ] [Fintype ι] (A : Matrix κ ι ℝ) (S : Set ι) (η₀ : κ → ℝ) :
    Dynamics.IsLowerSemicontinuousSetValuedWithinAt (mixedIntFeasibleSet A S)
      (mixedIntProjSupersetDom A S η₀) η₀ := by
  classical
  let _ := Fintype.ofFinite κ
  let _ : Fintype S := Fintype.ofFinite S
  let B : Matrix (κ ⊕ S ⊕ S) ι ℝ := Matrix.of fun idx j ↦
    match idx with
    | Sum.inl i => A i j
    | Sum.inr (Sum.inl i) => if j = i.val then 1 else 0
    | Sum.inr (Sum.inr i) => if j = i.val then -1 else 0
  obtain ⟨C, hC_pos, hC⟩ := exists_uniform_hoffman_bound B
  let C' : ℝ := C * (Real.sqrt (Fintype.card κ) + 1)
  have hC'_pos : 0 < C' := mul_pos hC_pos (by positivity)
  rw [Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff_metric]
  intro y₀ hy₀ ε hε
  refine ⟨ε / C', div_pos hε hC'_pos, fun η hη hdist ↦ ?_⟩
  obtain ⟨w₀, hw₀_Ax, hw₀_eq⟩ :=
    (mem_mixedIntProjSupersetDom_iff_halfspace_fiber.mp hη).2 y₀ hy₀
  let b : (κ ⊕ S ⊕ S) → ℝ := fun idx ↦
    match idx with
    | Sum.inl i => η i
    | Sum.inr (Sum.inl i) => y₀ i.val
    | Sum.inr (Sum.inr i) => -y₀ i.val
  have hB_eq (y : ι → ℝ) :
      y ∈ B.halfspacePolyhedron b ↔ A *ᵥ y ≤ η ∧ ∀ i ∈ S, y i = y₀ i := by
    rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    simp only [Sum.forall, B, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Subtype.forall]
    have hrow_in (i : κ) : (∑ j : ι, A i j * y j) = (A *ᵥ y) i := rfl
    have hrow_pos (i : S) : (∑ j : ι, (if j = i.val then (1 : ℝ) else 0) * y j) = y i.val := by
      simp
    have hrow_neg (i : S) : (∑ j : ι, (if j = i.val then (-1 : ℝ) else 0) * y j) = -y i.val := by
      simp
    refine ⟨fun ⟨hA, hpos, hneg⟩ ↦ ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩, fun ⟨hA, heq⟩ ↦
      ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
    · simpa [hrow_in i] using hA i
    · have h1 := hpos i hi; rw [hrow_pos ⟨i, hi⟩] at h1
      have h2 := hneg i hi; rw [hrow_neg ⟨i, hi⟩] at h2
      linarith
    · simpa [hrow_in i] using hA i
    · rw [hrow_pos ⟨i, hi⟩, heq i hi]
    · rw [hrow_neg ⟨i, hi⟩, heq i hi]
  have hneB : (B.halfspacePolyhedron b).Nonempty := ⟨w₀, (hB_eq w₀).mpr ⟨hw₀_Ax, hw₀_eq⟩⟩
  obtain ⟨w, hwB, hdw⟩ := hC b hneB y₀
  obtain ⟨hw_Ax, hw_eq⟩ := (hB_eq w).mp hwB
  have hw_feas : w ∈ mixedIntFeasibleSet A S η := by
    refine ⟨hw_Ax, fun i hi ↦ ?_⟩
    rw [hw_eq i hi]; exact hy₀.2 i hi
  have hsum_eq : ∑ idx : κ ⊕ S ⊕ S, (max 0 ((B *ᵥ y₀) idx - b idx)) ^ 2 =
      ∑ i : κ, (max 0 ((A *ᵥ y₀) i - η i)) ^ 2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hzero₁ : ∑ i : S,
        (max 0 ((B *ᵥ y₀) (Sum.inr (Sum.inl i)) - b (Sum.inr (Sum.inl i)))) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have heq : (B *ᵥ y₀) (Sum.inr (Sum.inl i)) = y₀ i.val := by
          simp [B, Matrix.mulVec, dotProduct]
        simp [b, heq]
    have hzero₂ : ∑ i : S,
        (max 0 ((B *ᵥ y₀) (Sum.inr (Sum.inr i)) - b (Sum.inr (Sum.inr i)))) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have heq : (B *ᵥ y₀) (Sum.inr (Sum.inr i)) = -y₀ i.val := by
          simp [B, Matrix.mulVec, dotProduct]
        simp [b, heq]
    rw [hzero₁, hzero₂, add_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : (B *ᵥ y₀) (Sum.inl i) = (A *ᵥ y₀) i := rfl
    simp [b, heq]
  have hterm (i : κ) : (max 0 ((A *ᵥ y₀) i - η i)) ^ 2 ≤ ‖η - η₀‖ ^ 2 := by
    have h1 : (A *ᵥ y₀) i - η i ≤ η₀ i - η i := sub_le_sub_right (hy₀.1 i) (η i)
    have h2 : η₀ i - η i ≤ ‖η - η₀‖ := by
      have : |η₀ i - η i| = |η i - η₀ i| := abs_sub_comm _ _
      exact (le_abs_self _).trans
        (this ▸ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (η - η₀) i)
    have hmax : max 0 ((A *ᵥ y₀) i - η i) ≤ ‖η - η₀‖ := max_le (norm_nonneg _) (h1.trans h2)
    exact sq_le_sq' (by linarith [le_max_left 0 ((A *ᵥ y₀) i - η i), norm_nonneg (η - η₀)]) hmax
  have hsum_le : ∑ i : κ, (max 0 ((A *ᵥ y₀) i - η i)) ^ 2 ≤
      (Fintype.card κ : ℝ) * ‖η - η₀‖ ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp)
  have hsqrt_le : Real.sqrt (∑ idx : κ ⊕ S ⊕ S, (max 0 ((B *ᵥ y₀) idx - b idx)) ^ 2) ≤
      (Real.sqrt (Fintype.card κ) + 1) * ‖η - η₀‖ := by
    rw [hsum_eq]
    calc Real.sqrt (∑ i : κ, (max 0 ((A *ᵥ y₀) i - η i)) ^ 2)
        ≤ Real.sqrt ((Fintype.card κ : ℝ) * ‖η - η₀‖ ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt (Fintype.card κ) * ‖η - η₀‖ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      _ ≤ (Real.sqrt (Fintype.card κ) + 1) * ‖η - η₀‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  have hdw_lt : dist w y₀ < ε := by
    rw [dist_comm]
    calc dist y₀ w ≤ C * Real.sqrt (∑ idx, (max 0 ((B *ᵥ y₀) idx - b idx)) ^ 2) := hdw
      _ ≤ C * ((Real.sqrt (Fintype.card κ) + 1) * ‖η - η₀‖) :=
          mul_le_mul_of_nonneg_left hsqrt_le hC_pos.le
      _ = C' * dist η η₀ := by rw [dist_eq_norm]; ring
      _ < C' * (ε / C') := mul_lt_mul_of_pos_left hdist hC'_pos
      _ = ε := mul_div_cancel₀ _ hC'_pos.ne'
  exact ⟨w, hw_feas, hdw_lt⟩

/-- **Bank–Hansel lower semicontinuity on `Γ̂(η₀)`.** For any real matrix `A : Matrix κ ι ℝ` and
integer-constrained coordinate set `S : Set ι`, `mixedIntFeasibleSet A S` is lower semicontinuous
(`Dynamics.IsLowerSemicontinuousSetValuedOn`) on `mixedIntProjEqDom A S η₀`. -/
theorem isLowerSemicontinuousSetValuedOn_mixedIntFeasibleSet_projEqDom
    {κ ι : Type*} [Finite κ] [Fintype ι] (A : Matrix κ ι ℝ) (S : Set ι) (η₀ : κ → ℝ) :
    Dynamics.IsLowerSemicontinuousSetValuedOn (mixedIntFeasibleSet A S)
      (mixedIntProjEqDom A S η₀) := by
  intro η₁ hη₁
  have hsub : mixedIntProjEqDom A S η₀ ⊆ mixedIntProjSupersetDom A S η₁ := by
    rw [← mixedIntProjEqDom_eq_of_mem hη₁]
    exact mixedIntProjEqDom_subset_mixedIntProjSupersetDom A S η₁
  exact (isLowerSemicontinuousSetValuedWithinAt_mixedIntFeasibleSet_projSupersetDom A S η₁).mono
    hsub

/-- **Sharp constraint mapping continuity within `Γ*(η₀)`.** If `A : Matrix κ ι ℝ` is rational,
then `mixedIntFeasibleSet A S` is continuous (`Dynamics.IsContinuousSetValuedWithinAt`) at `η₀`
within `mixedIntProjSupersetDom A S η₀`. -/
theorem isContinuousSetValuedWithinAt_mixedIntFeasibleSet_projSupersetDom
    {κ ι : Type*} [Fintype κ] [Fintype ι] {A : Matrix κ ι ℝ} (hA : IsRational A)
    (S : Set ι) (η₀ : κ → ℝ) :
    Dynamics.IsContinuousSetValuedWithinAt (mixedIntFeasibleSet A S)
      (mixedIntProjSupersetDom A S η₀) η₀ := by
  refine ⟨?_, isLowerSemicontinuousSetValuedWithinAt_mixedIntFeasibleSet_projSupersetDom A S η₀⟩
  by_cases hη₀ : η₀ ∈ mixedIntFeasibleDom A S
  · exact (isUpperSemicontinuousSetValuedOn_mixedIntFeasibleSet hA S η₀ hη₀).mono
      (mixedIntProjSupersetDom_subset_feasibleDom A S η₀)
  · have hopen : IsOpen (mixedIntFeasibleDom A S)ᶜ :=
      (isClosed_mixedIntFeasibleDom_of_isRational hA S).isOpen_compl
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen η₀ hη₀
    intro ν hν
    refine ⟨δ, hδ_pos, fun η hη hdist ↦ ?_⟩
    exact False.elim (hball (Metric.mem_ball.mpr hdist) hη.1)

/-- **Sharp constraint mapping continuity on pairwise `Γ*`-invariant domains.** If
`A : Matrix κ ι ℝ` is rational and `Γ' ⊆ mixedIntFeasibleDom A S` satisfies
`∀ η ∈ Γ', ∀ η₀ ∈ Γ', η ∈ mixedIntProjSupersetDom A S η₀`, then `mixedIntFeasibleSet A S` is
continuous (`Dynamics.IsContinuousSetValuedOn`) on `Γ'`. -/
theorem isContinuousSetValuedOn_mixedIntFeasibleSet_of_forall_mem_projSupersetDom
    {κ ι : Type*} [Fintype κ] [Fintype ι] {A : Matrix κ ι ℝ} (hA : IsRational A)
    {S : Set ι} {Γ' : Set (κ → ℝ)}
    (hinv : ∀ η ∈ Γ', ∀ η₀ ∈ Γ', η ∈ mixedIntProjSupersetDom A S η₀) :
    Dynamics.IsContinuousSetValuedOn (mixedIntFeasibleSet A S) Γ' := by
  intro η₀ hη₀
  have hcont := isContinuousSetValuedWithinAt_mixedIntFeasibleSet_projSupersetDom hA S η₀
  have hsub : Γ' ⊆ mixedIntProjSupersetDom A S η₀ := fun η hη ↦ hinv η hη η₀ hη₀
  exact ⟨hcont.1.mono hsub, hcont.2.mono hsub⟩

/-- **Sharp constraint mapping continuity on `Γ̂(η₀)`.** If `A : Matrix κ ι ℝ` is rational,
then `mixedIntFeasibleSet A S` is continuous (`Dynamics.IsContinuousSetValuedOn`) on
`mixedIntProjEqDom A S η₀`. -/
theorem isContinuousSetValuedOn_mixedIntFeasibleSet_projEqDom
    {κ ι : Type*} [Fintype κ] [Fintype ι] {A : Matrix κ ι ℝ} (hA : IsRational A)
    (S : Set ι) (η₀ : κ → ℝ) :
    Dynamics.IsContinuousSetValuedOn (mixedIntFeasibleSet A S) (mixedIntProjEqDom A S η₀) :=
  Dynamics.isContinuousSetValuedOn_iff_and.mpr
    ⟨fun η₁ hη₁ ↦ (isUpperSemicontinuousSetValuedOn_mixedIntFeasibleSet hA S η₁ hη₁.1).mono
        (mixedIntProjEqDom_subset_feasibleDom A S η₀),
      isLowerSemicontinuousSetValuedOn_mixedIntFeasibleSet_projEqDom A S η₀⟩

end BankHanselLowerSemicontinuousAndContinuity

/-! ### Sharpness Counterexample and Nontriviality Witnesses (`Fin 2`) -/

section Witnesses

/-- **Counterexample to global lower semicontinuity on `Γ`.** On `Fin 2` with the rational matrix
`A = 1` and `S = Set.univ`, `mixedIntFeasibleSet A S` fails to be lower semicontinuous on
`mixedIntFeasibleDom A S` (at `η₀ = 0`). -/
theorem not_isLowerSemicontinuousSetValuedOn_mixedIntFeasibleDom_fin_two :
    ¬ Dynamics.IsLowerSemicontinuousSetValuedOn
      (mixedIntFeasibleSet (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ)
      (mixedIntFeasibleDom (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ) := by
  intro hlsc
  have hlsc0 := hlsc 0 (zero_mem_mixedIntFeasibleDom 1 Set.univ)
  rw [Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff_metric] at hlsc0
  obtain ⟨δ, hδ_pos, hδ⟩ := hlsc0 0 (zero_mem_mixedIntFeasibleSet_zero 1 Set.univ) (1 / 2)
    (by norm_num)
  let t : ℝ := min (δ / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by norm_num)
  have ht_lt_δ : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have ht_le_half : t ≤ 1 / 2 := min_le_right _ _
  let η : Fin 2 → ℝ := fun _ ↦ -t
  have hη_dom : η ∈ mixedIntFeasibleDom (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ := by
    refine ⟨fun _ ↦ -1, fun i ↦ ?_, fun i _ ↦ ⟨-1, by simp⟩⟩
    simp only [Matrix.one_mulVec, η]
    linarith
  have hdist : dist η 0 < δ := by
    rw [dist_zero_right, Pi.norm_def]
    have hsup : Finset.univ.sup (fun i : Fin 2 ↦ ‖η i‖₊) < ⟨δ, hδ_pos.le⟩ := by
      refine (Finset.sup_lt_iff (by exact_mod_cast hδ_pos)).mpr fun i _ ↦ ?_
      change |η i| < δ
      rw [show η i = -t by rfl, abs_neg, abs_of_pos ht_pos]
      exact ht_lt_δ
    exact_mod_cast hsup
  obtain ⟨w, hw_feas, hdw⟩ := hδ η hη_dom hdist
  obtain ⟨z, hz⟩ := hw_feas.2 0 (Set.mem_univ 0)
  have hw0_le : w 0 ≤ -t := by simpa [η] using hw_feas.1 0
  have hz_lt : (z : ℝ) < 0 := by linarith
  have hz_lt_int : z < 0 := by exact_mod_cast hz_lt
  have hz_le : z ≤ -1 := by omega
  have hw0_le_neg1 : w 0 ≤ -1 := by
    have : (z : ℝ) ≤ -1 := by exact_mod_cast hz_le
    linarith
  have hdist_ge : (1 : ℝ) ≤ dist w 0 := by
    rw [dist_zero_right]
    have h0 := norm_le_pi_norm w 0
    rw [Real.norm_eq_abs] at h0
    linarith [neg_le_abs (w 0)]
  linarith

/-- **Counterexample to literal global constraint continuity on `Γ`.** On `Fin 2` with rational
`A = 1` and `S = Set.univ`, `mixedIntFeasibleSet A S` is not continuous
(`Dynamics.IsContinuousSetValuedOn`) on `mixedIntFeasibleDom A S`. -/
theorem not_isContinuousSetValuedOn_mixedIntFeasibleDom_fin_two :
    ¬ Dynamics.IsContinuousSetValuedOn
      (mixedIntFeasibleSet (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ)
      (mixedIntFeasibleDom (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ) := by
  rw [Dynamics.isContinuousSetValuedOn_iff_and]
  rintro ⟨_, hlsc⟩
  exact not_isLowerSemicontinuousSetValuedOn_mixedIntFeasibleDom_fin_two hlsc

/-- Existential witness refuting global continuity of `mixedIntFeasibleSet A Set.univ` on
`mixedIntFeasibleDom A Set.univ` for rational matrices `A`. -/
theorem exists_isRational_not_isContinuousSetValuedOn_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, IsRational A ∧
      ¬ Dynamics.IsContinuousSetValuedOn (mixedIntFeasibleSet A Set.univ)
        (mixedIntFeasibleDom A Set.univ) :=
  ⟨1, Matrix.isRational_one, not_isContinuousSetValuedOn_mixedIntFeasibleDom_fin_two⟩

/-- `[Nontrivial]` positive witness on `Fin 2`: `mixedIntProjEqDom 1 Set.univ 0` is nontrivial
(containing both `0` and `(1/2, 0)`), and `mixedIntFeasibleSet 1 Set.univ` is continuous on it. -/
theorem exists_isContinuousSetValuedOn_projEqDom_nontrivial_fin_two :
    ∃ Γ' : Set (Fin 2 → ℝ), Γ'.Nontrivial ∧
      Dynamics.IsContinuousSetValuedOn
        (mixedIntFeasibleSet (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ) Γ' := by
  let ηHalf : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 2 : ℝ) else 0
  have h0_mem : (0 : Fin 2 → ℝ) ∈ mixedIntProjEqDom (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ 0 :=
    self_mem_mixedIntProjEqDom (zero_mem_mixedIntFeasibleDom 1 Set.univ)
  have hHalf_feas : (0 : Fin 2 → ℝ) ∈
      mixedIntFeasibleSet (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ ηHalf := by
    refine ⟨fun i ↦ ?_, fun _ _ ↦ ⟨0, by simp⟩⟩
    fin_cases i <;> simp [ηHalf]
  have hHalf_mem : ηHalf ∈ mixedIntProjEqDom (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ 0 := by
    rw [mem_mixedIntProjEqDom_iff]
    refine ⟨⟨0, hHalf_feas⟩, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨y, ⟨fun i ↦ ?_, hy.2⟩, rfl⟩
      fin_cases i
      · obtain ⟨z₀, hz₀⟩ := hy.2 0 (Set.mem_univ 0)
        have hy0_le : y 0 ≤ 1 / 2 := by simpa [ηHalf] using hy.1 0
        have hz_lt : z₀ < 1 := by exact_mod_cast (by linarith : (z₀ : ℝ) < 1)
        have hz_le : z₀ ≤ 0 := Int.le_of_lt_add_one (by omega)
        have : (z₀ : ℝ) ≤ 0 := by exact_mod_cast hz_le
        simpa using (by linarith : y 0 ≤ 0)
      · simpa [ηHalf] using hy.1 1
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨y, ⟨fun i ↦ ?_, hy.2⟩, rfl⟩
      fin_cases i
      · have h0 : y 0 ≤ 0 := by simpa using hy.1 0
        simpa [ηHalf] using (by linarith : y 0 ≤ 1 / 2)
      · simpa [ηHalf] using hy.1 1
  have hne : (0 : Fin 2 → ℝ) ≠ ηHalf := fun h ↦ by
    have h0 := congrFun h 0
    simp [ηHalf] at h0
  exact ⟨mixedIntProjEqDom 1 Set.univ 0, ⟨0, h0_mem, ηHalf, hHalf_mem, hne⟩,
    isContinuousSetValuedOn_mixedIntFeasibleSet_projEqDom Matrix.isRational_one Set.univ 0⟩

end Witnesses

end PaperLib.Optimization
