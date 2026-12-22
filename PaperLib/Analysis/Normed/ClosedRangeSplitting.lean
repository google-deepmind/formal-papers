module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Complemented

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.LinearAlgebra.End.RangePow
import TauCeti.Topology.Algebra.Module.Complement

/-!
# Closed-Range Splittings, Mbekhta Factorization, and Iterate Convergence

This module develops closed-range direct-sum decompositions, Mbekhta's commuting operator
factorization, the closed-range quasinilpotent obstruction, and Halperin's strong iterate
convergence theorem in topological modules and Banach spaces:

1. **Angular separation and quotient closed-range bounds**: uniform angular gap criteria for
   closed direct sums (`Submodule.disjoint_of_forall_norm_le_norm_add`,
   `Submodule.isClosed_sup_of_forall_norm_le_norm_add`), open-mapping quotient coercivity
   (`ContinuousLinearMap.exists_pos_mul_norm_mkQ_le_norm`), and topological splitting from range
   stabilization (`ContinuousLinearMap.isTopCompl_range_ker_of_disjoint_of_range_sq_eq`).
2. **Laursen--Mbekhta closed-sum equivalence**: unconditional preimage characterization
   (`ContinuousLinearMap.sup_ker_eq_comap_range_sq`) and Banach-space equivalence between
   closedness of `A.range ⊔ A.ker` and closedness of `range (A ^ 2)` when `Disjoint A.range A.ker`
   (`ContinuousLinearMap.isClosed_sup_range_ker_iff_isClosed_range_sq`).
3. **Mbekhta's commuting factorization and quasinilpotent obstruction**: characterization of
   `A.range.IsTopCompl A.ker` via commuting `A = S * P` with `IsUnit S` and `IsIdempotentElem P`
   (`ContinuousLinearMap.isTopCompl_range_ker_iff_exists_isUnit_isIdempotentElem_commute`), and
   vanishing of split quasinilpotent operators
   (`ContinuousLinearMap.eq_zero_of_isTopCompl_range_ker_of_tendsto_norm_pow_rpow_zero`).
4. **Strong iterate convergence, Halperin's theorem, and asymptotic regularity**: asymptotic
   regularity (`ContinuousLinearMap.IsAsymptoticallyRegular`), Banach--Steinhaus strong limits
   (`ContinuousLinearMap.strongLimitOfTendsto`), Halperin's idempotent splitting
   (`ContinuousLinearMap.isTopCompl_one_sub_range_ker_of_tendsto_pow`), sufficiency without
   completeness (`ContinuousLinearMap.tendsto_pow_projectionL_of_isTopCompl`), and closedness from
   norm-convergent iterates (`ContinuousLinearMap.isClosed_range_one_sub_of_tendsto_pow_norm`).
5. **Euclidean and $\ell^2$ witnesses and sharpness counterexamples**.

## Main declarations

* `Submodule.disjoint_of_forall_norm_le_norm_add`,
  `Submodule.isClosed_sup_of_forall_norm_le_norm_add`
* `ContinuousLinearMap.exists_pos_mul_norm_mkQ_le_norm`,
  `ContinuousLinearMap.isTopCompl_range_ker_of_disjoint_of_range_sq_eq`
* `ContinuousLinearMap.sup_ker_eq_comap_range_sq`,
  `ContinuousLinearMap.isClosed_sup_range_ker_of_isClosed_range_sq`,
  `ContinuousLinearMap.isClosed_range_sq_of_disjoint_of_isClosed_sup`,
  `ContinuousLinearMap.isClosed_sup_range_ker_iff_isClosed_range_sq`
* `ContinuousLinearMap.isTopCompl_range_ker_of_eq_mul_of_commute`,
  `ContinuousLinearMap.exists_isUnit_isIdempotentElem_commute_of_isTopCompl_range_ker`,
  `ContinuousLinearMap.isTopCompl_range_ker_iff_exists_isUnit_isIdempotentElem_commute`,
  `ContinuousLinearMap.eq_zero_of_isTopCompl_range_ker_of_tendsto_norm_pow_rpow_zero`
* `ContinuousLinearMap.IsAsymptoticallyRegular`, `ContinuousLinearMap.exists_opNorm_le_of_tendsto`,
  `ContinuousLinearMap.strongLimitOfTendsto`, `ContinuousLinearMap.exists_projection_tendsto_pow`,
  `ContinuousLinearMap.isTopCompl_one_sub_range_ker_of_tendsto_pow`,
  `ContinuousLinearMap.tendsto_pow_projectionL_of_isTopCompl`,
  `ContinuousLinearMap.isClosed_range_one_sub_of_tendsto_pow_norm`
* `ContinuousLinearMap.euclideanFinTwo_orth_mbekhta_witness`,
  `ContinuousLinearMap.euclideanFinTwo_oblique_mbekhta_witness`,
  `ContinuousLinearMap.finTwo_oblique_mbekhta_witness`,
  `ContinuousLinearMap.finTwo_noncommute_factorization_counterexample`,
  `ContinuousLinearMap.lpTwo_diag_strong_limit_nonclosed_range_witness`,
  `ContinuousLinearMap.lpTwo_diag_asymptoticallyRegular_nonnorm_witness`

## References

* Dimosthenis Drivaliaris, Nikos Yannakakis, *A geometric characterization of range-kernel
  complementarity*, arXiv:2301.08471 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology

/-! ### Angular Separation Criterion for Closed Direct Sums -/

namespace Submodule

section AngularSeparation

variable {𝕜 X : Type*} [Ring 𝕜] [NormedAddCommGroup X] [Module 𝕜 X]

/-- If two submodules `M` and `N` satisfy `c * ‖u‖ ≤ ‖u + v‖` for all `u ∈ M` and `v ∈ N` with
`c > 0`, then `M` and `N` are disjoint. -/
theorem disjoint_of_forall_norm_le_norm_add {M N : Submodule 𝕜 X} {c : ℝ} (hc : 0 < c)
    (hgap : ∀ u ∈ M, ∀ v ∈ N, c * ‖u‖ ≤ ‖u + v‖) : Disjoint M N := by
  rw [Submodule.disjoint_def]
  intro x hxM hxN
  have hle : c * ‖x‖ ≤ 0 := by
    simpa only [add_neg_cancel, norm_zero] using hgap x hxM (-x) (N.neg_mem hxN)
  exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hc) (norm_nonneg x))

/-- In a complete normed module over a ring, if `M` and `N` are closed submodules satisfying
`c * ‖u‖ ≤ ‖u + v‖` with `c > 0`, then `M` and `N` are disjoint and `M ⊔ N` is closed. -/
theorem isClosed_sup_of_forall_norm_le_norm_add [CompleteSpace X] {M N : Submodule 𝕜 X}
    (hM : IsClosed (M : Set X)) (hN : IsClosed (N : Set X)) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ u ∈ M, ∀ v ∈ N, c * ‖u‖ ≤ ‖u + v‖) :
    Disjoint M N ∧ IsClosed ((M ⊔ N : Submodule 𝕜 X) : Set X) := by
  refine ⟨disjoint_of_forall_norm_le_norm_add hc hgap, ?_⟩
  refine isSeqClosed_iff_isClosed.mp fun w z hw hz ↦ ?_
  choose u huM v hvN huv using fun n : ℕ ↦ Submodule.mem_sup.mp (hw n)
  have hu_cauchy : CauchySeq u := by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq (c * ε) (mul_pos hc hε)
    refine ⟨K, fun m hm n hn ↦ ?_⟩
    have hdiff : c * ‖u m - u n‖ ≤ ‖w m - w n‖ := by
      have heq : (u m - u n) + (v m - v n) = w m - w n := by rw [← huv m, ← huv n]; abel
      rw [← heq]
      exact hgap _ (M.sub_mem (huM m) (huM n)) _ (N.sub_mem (hvN m) (hvN n))
    have hdist : ‖w m - w n‖ < c * ε := by simpa only [dist_eq_norm] using hK m hm n hn
    rw [dist_eq_norm]
    exact (mul_lt_mul_iff_right₀ hc).mp (hdiff.trans_lt hdist)
  obtain ⟨u₀, hu₀_lim⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hu₀M : u₀ ∈ M := hM.mem_of_tendsto hu₀_lim (Eventually.of_forall huM)
  have hv_lim : Tendsto v atTop (𝓝 (z - u₀)) := by
    have hv_eq : v = fun n ↦ w n - u n := funext fun n ↦ by rw [← huv n]; abel
    rw [hv_eq]
    exact hz.sub hu₀_lim
  have hz_sub_N : z - u₀ ∈ N := hN.mem_of_tendsto hv_lim (Eventually.of_forall hvN)
  rw [← add_sub_cancel u₀ z]
  exact Submodule.add_mem_sup hu₀M hz_sub_N

end AngularSeparation

end Submodule

/-! ### Quotient Closed-Range Lower Bounds and Laursen--Mbekhta Equivalence -/

namespace ContinuousLinearMap

section QuotientAndSquare

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- A continuous linear map `A : X →L[𝕜] Y` between Banach spaces with closed range admits a
strictly positive constant `k > 0` such that `k * ‖A.ker.mkQ x‖ ≤ ‖A x‖` for all `x : X`. -/
theorem exists_pos_mul_norm_mkQ_le_norm [CompleteSpace X] [CompleteSpace Y] (A : X →L[𝕜] Y)
    (hclosed : IsClosed (A.range : Set Y)) :
    ∃ k > 0, ∀ x : X, k * ‖A.ker.mkQ x‖ ≤ ‖A x‖ := by
  have hAker : IsClosed (A.ker : Set X) := A.isClosed_ker
  have hcomplete_range : CompleteSpace A.range := hclosed.completeSpace_coe
  let Q : (X ⧸ A.ker) →L[𝕜] A.range :=
    A.ker.liftQL A.rangeRestrict fun x hx ↦ Subtype.ext hx
  have hQ_ker : Q.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot, injective_iff_map_eq_zero]
    intro q h
    rcases Submodule.Quotient.mk_surjective A.ker q with ⟨x, rfl⟩
    have hAx : A x = 0 := congrArg Subtype.val h
    exact (Submodule.Quotient.mk_eq_zero A.ker).mpr hAx
  have hQ_range : Q.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨y, x, rfl⟩
    exact ⟨A.ker.mkQ x, Subtype.ext rfl⟩
  let e : (X ⧸ A.ker) ≃L[𝕜] A.range := ContinuousLinearEquiv.ofBijective Q hQ_ker hQ_range
  let C : ℝ := max ‖(e.symm : A.range →L[𝕜] X ⧸ A.ker)‖ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, fun x ↦ ?_⟩
  have hmk : A.ker.mkQ x = e.symm (A.rangeRestrict x) := by
    have heq : e (A.ker.mkQ x) = A.rangeRestrict x := Subtype.ext rfl
    rw [← heq, ContinuousLinearEquiv.symm_apply_apply]
  have hnorm_mk : ‖A.ker.mkQ x‖ ≤ C * ‖A x‖ := by
    rw [hmk]
    calc ‖(e.symm : A.range →L[𝕜] X ⧸ A.ker) (A.rangeRestrict x)‖
        ≤ ‖(e.symm : A.range →L[𝕜] X ⧸ A.ker)‖ * ‖A.rangeRestrict x‖ := le_opNorm _ _
      _ ≤ C * ‖A x‖ := by
          change ‖(e.symm : A.range →L[𝕜] X ⧸ A.ker)‖ * ‖A x‖ ≤ C * ‖A x‖
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  calc C⁻¹ * ‖A.ker.mkQ x‖ ≤ C⁻¹ * (C * ‖A x‖) := by gcongr
    _ = ‖A x‖ := inv_mul_cancel_left₀ hC_pos.ne' _

/-- On a Banach space `X`, if `A : X →L[𝕜] X` has closed range, `Disjoint A.range A.ker`, and
`LinearMap.range (A.toLinearMap ^ 2) = A.range`, then `A.range` and `A.ker` are topological
complements. -/
theorem isTopCompl_range_ker_of_disjoint_of_range_sq_eq [CompleteSpace X] (A : X →L[𝕜] X)
    (hclosed : IsClosed (A.range : Set X)) (hdisj : Disjoint A.range A.ker)
    (hsq : LinearMap.range (A.toLinearMap ^ 2) = A.range) :
    A.range.IsTopCompl A.ker :=
  Submodule.IsCompl.isTopCompl_of_isClosed
    ⟨hdisj, (LinearMap.codisjoint_ker_range_of_range_sq_eq hsq).symm⟩
    hclosed A.isClosed_ker

end QuotientAndSquare

section LaursenMbekhta

/-- For any continuous linear endomorphism `A : X →L[𝕜] X`, `A.range ⊔ A.ker` equals the preimage
of `range (A ^ 2)` under `A`. -/
theorem sup_ker_eq_comap_range_sq {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace X] [AddCommGroup X]
    [Module 𝕜 X] (A : X →L[𝕜] X) :
    (A.range ⊔ A.ker : Submodule 𝕜 X) =
      (LinearMap.range (A.toLinearMap ^ 2)).comap A.toLinearMap := by
  ext x
  rw [Submodule.mem_sup, Submodule.mem_comap]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, k, hk, rfl⟩
    refine ⟨y, ?_⟩
    have hk0 : A k = 0 := hk
    change (A.toLinearMap ^ 2) y = A (A y + k)
    rw [map_add, hk0, add_zero, sq, mul_apply_eq_comp]
    rfl
  · rintro ⟨y, hy⟩
    refine ⟨A y, ⟨y, rfl⟩, x - A y, ?_, add_sub_cancel (A y) x⟩
    change A (x - A y) = 0
    rw [map_sub, sub_eq_zero]
    simpa [sq, mul_apply_eq_comp] using hy.symm

/-- If `range (A ^ 2)` is closed, then `A.range ⊔ A.ker` is closed without requiring completeness
or disjointness. -/
theorem isClosed_sup_range_ker_of_isClosed_range_sq {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace X]
    [AddCommGroup X] [Module 𝕜 X] (A : X →L[𝕜] X)
    (hsq : IsClosed (LinearMap.range (A.toLinearMap ^ 2) : Set X)) :
    IsClosed ((A.range ⊔ A.ker : Submodule 𝕜 X) : Set X) := by
  have hpre : ((A.range ⊔ A.ker : Submodule 𝕜 X) : Set X) =
      A ⁻¹' (LinearMap.range (A.toLinearMap ^ 2) : Set X) := by
    rw [sup_ker_eq_comap_range_sq A]
    rfl
  rw [hpre]
  exact hsq.preimage A.continuous

/-- In a Banach space `X`, if `A : X →L[𝕜] X` satisfies `Disjoint A.range A.ker` and
`A.range ⊔ A.ker` is closed, then both `A.range` and `range (A ^ 2)` are closed. -/
theorem isClosed_range_sq_of_disjoint_of_isClosed_sup {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] (A : X →L[𝕜] X)
    (hdisj : Disjoint A.range A.ker)
    (hclosed : IsClosed ((A.range ⊔ A.ker : Submodule 𝕜 X) : Set X)) :
    IsClosed (A.range : Set X) ∧ IsClosed (LinearMap.range (A.toLinearMap ^ 2) : Set X) := by
  have hAker : IsClosed (A.ker : Set X) := A.isClosed_ker
  have hcomplete_S : CompleteSpace ↥(A.range ⊔ A.ker) := hclosed.completeSpace_coe
  have hcomplete_ker : CompleteSpace A.ker := hAker.completeSpace_coe
  let liftA : (X ⧸ A.ker) →L[𝕜] X := A.ker.liftQL A le_rfl
  have hliftA_mem : ∀ q : X ⧸ A.ker, liftA q ∈ A.range := fun q ↦ by
    rcases Submodule.Quotient.mk_surjective A.ker q with ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  let Φ₁ : (X ⧸ A.ker) →L[𝕜] ↥(A.range ⊔ A.ker) :=
    liftA.codRestrict (A.range ⊔ A.ker) fun q ↦ Submodule.mem_sup_left (hliftA_mem q)
  let Φ₂ : A.ker →L[𝕜] ↥(A.range ⊔ A.ker) :=
    A.ker.subtypeL.codRestrict (A.range ⊔ A.ker) fun k ↦ Submodule.mem_sup_right k.property
  let Φ : ((X ⧸ A.ker) × A.ker) →L[𝕜] ↥(A.range ⊔ A.ker) := Φ₁.coprod Φ₂
  have hΦ_apply : ∀ (q : X ⧸ A.ker) (k : A.ker), (Φ (q, k) : X) = liftA q + (k : X) :=
    fun _ _ ↦ rfl
  have hΦ_ker : Φ.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot, injective_iff_map_eq_zero]
    rintro ⟨q, k⟩ h
    have hdiff : liftA q + (k : X) = 0 := by
      rw [← hΦ_apply q k]
      exact congrArg Subtype.val h
    have hdisj_elem : liftA q ∈ A.range ⊓ A.ker := by
      refine ⟨hliftA_mem q, ?_⟩
      rw [eq_neg_of_add_eq_zero_left hdiff]
      exact A.ker.neg_mem k.property
    rw [hdisj.eq_bot, Submodule.mem_bot] at hdisj_elem
    rcases Submodule.Quotient.mk_surjective A.ker q with ⟨x, rfl⟩
    have hAx : A x = 0 := hdisj_elem
    have hq0 : Submodule.Quotient.mk (p := A.ker) x = 0 :=
      (Submodule.Quotient.mk_eq_zero A.ker).mpr hAx
    rw [hdisj_elem, zero_add] at hdiff
    exact Prod.ext hq0 (Subtype.ext hdiff)
  have hΦ_range : Φ.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨z, hz⟩
    obtain ⟨_, ⟨x, rfl⟩, k, hk, hzx⟩ := Submodule.mem_sup.mp hz
    exact ⟨(A.ker.mkQ x, ⟨k, hk⟩), Subtype.ext hzx⟩
  let e : ((X ⧸ A.ker) × A.ker) ≃L[𝕜] ↥(A.range ⊔ A.ker) :=
    ContinuousLinearEquiv.ofBijective Φ hΦ_ker hΦ_range
  let π₂ : ↥(A.range ⊔ A.ker) →L[𝕜] A.ker := (snd 𝕜 (X ⧸ A.ker) A.ker) ∘L e.symm
  have hrange_closed : IsClosed (A.range : Set X) := by
    refine isSeqClosed_iff_isClosed.mp fun u z hu hz ↦ ?_
    have hzS : z ∈ A.range ⊔ A.ker :=
      hclosed.mem_of_tendsto hz (Eventually.of_forall fun n ↦ Submodule.mem_sup_left (hu n))
    have hlimS : Tendsto (fun n ↦ (⟨u n, Submodule.mem_sup_left (hu n)⟩ : ↥(A.range ⊔ A.ker)))
        atTop (𝓝 ⟨z, hzS⟩) :=
      tendsto_subtype_rng.mpr hz
    have hπ_zero : ∀ n : ℕ, π₂ ⟨u n, Submodule.mem_sup_left (hu n)⟩ = 0 := fun n ↦ by
      obtain ⟨w, (hw : A w = u n)⟩ := hu n
      have he : e (A.ker.mkQ w, 0) = ⟨u n, Submodule.mem_sup_left ⟨w, hw⟩⟩ := by
        apply Subtype.ext
        change A w + (0 : X) = u n
        rw [add_zero, hw]
      have hesymm : e.symm ⟨u n, Submodule.mem_sup_left ⟨w, hw⟩⟩ = (A.ker.mkQ w, 0) :=
        (e.symm_apply_eq).mpr he.symm
      simp [π₂, hesymm]
    have hπz : π₂ ⟨z, hzS⟩ = 0 :=
      tendsto_nhds_unique ((π₂.continuous.tendsto _).comp hlimS)
        (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hπ_zero n).symm))
    let q := (e.symm ⟨z, hzS⟩).1
    have hpair : e.symm ⟨z, hzS⟩ = (q, 0) := Prod.ext rfl hπz
    have hz_eq : e (q, 0) = ⟨z, hzS⟩ := by rw [← hpair, ContinuousLinearEquiv.apply_symm_apply]
    have hzq : liftA q = z := by simpa [e, hΦ_apply] using congrArg Subtype.val hz_eq
    exact hzq ▸ hliftA_mem q
  refine ⟨hrange_closed, ?_⟩
  let eF : ((X ⧸ A.ker) × A.ker) →L[𝕜] ↥(A.range ⊔ A.ker) := e
  let eS : ↥(A.range ⊔ A.ker) →L[𝕜] (X ⧸ A.ker) × A.ker := e.symm
  let C : ℝ := 2 * ‖eF‖ * ‖eS‖ ^ 2
  have hC_nonneg : 0 ≤ C := by positivity
  have hbound : ∀ y : A.range, ‖(y : X)‖ ≤ C * ‖A (y : X)‖ := by
    intro ⟨y, hy⟩
    rcases eq_or_ne y 0 with rfl | hy_ne
    · simp
    have hy_not_ker : y ∉ A.ker := fun hyk ↦ hy_ne ((Submodule.disjoint_def.mp hdisj) y hy hyk)
    have hmk_pos : 0 < ‖A.ker.mkQ y‖ :=
      norm_pos_iff.mpr (mt (Submodule.Quotient.mk_eq_zero A.ker).mp hy_not_ker)
    obtain ⟨z, hz_mk, hz_norm⟩ := Submodule.Quotient.norm_mk_lt (A.ker.mkQ y) hmk_pos
    have hk_mem : z - y ∈ A.ker := by
      refine (Submodule.Quotient.mk_eq_zero A.ker).mp ?_
      change Submodule.Quotient.mk z - A.ker.mkQ y = 0
      rw [hz_mk, sub_self]
    have hzS : z ∈ A.range ⊔ A.ker := by
      rw [← add_sub_cancel y z]
      exact Submodule.add_mem_sup hy hk_mem
    obtain ⟨w, (hw : A w = y)⟩ := hy
    let zS : ↥(A.range ⊔ A.ker) := ⟨z, hzS⟩
    have he_z : e (A.ker.mkQ w, ⟨z - y, hk_mem⟩) = zS := by
      apply Subtype.ext
      change A w + (z - y) = z
      rw [hw, add_sub_cancel]
    have hesymm_z : eS zS = (A.ker.mkQ w, ⟨z - y, hk_mem⟩) := e.symm_apply_eq.mpr he_z.symm
    have hq_le_z : ‖A.ker.mkQ w‖ ≤ ‖eS‖ * ‖z‖ := by
      have hfst : ‖A.ker.mkQ w‖ ≤ ‖eS zS‖ := by rw [hesymm_z]; exact le_max_left _ _
      exact hfst.trans (le_opNorm eS zS)
    have hy_le_q : ‖y‖ ≤ ‖eF‖ * ‖A.ker.mkQ w‖ := by
      let yS : ↥(A.range ⊔ A.ker) := ⟨y, Submodule.mem_sup_left ⟨w, hw⟩⟩
      have he_y : eF (A.ker.mkQ w, 0) = yS := by
        apply Subtype.ext
        change A w + (0 : X) = y
        rw [add_zero, hw]
      have hnorm_pair : ‖(A.ker.mkQ w, (0 : A.ker))‖ = ‖A.ker.mkQ w‖ := by
        rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      have hy_op := le_opNorm eF (A.ker.mkQ w, (0 : A.ker))
      rw [he_y, hnorm_pair] at hy_op
      exact hy_op
    have hmky_le_Ay : ‖A.ker.mkQ y‖ ≤ ‖eS‖ * ‖A y‖ := by
      let AyS : ↥(A.range ⊔ A.ker) := ⟨A y, Submodule.mem_sup_left ⟨y, rfl⟩⟩
      have he_Ay : e (A.ker.mkQ y, 0) = AyS := by
        apply Subtype.ext
        change A y + (0 : X) = A y
        rw [add_zero]
      have hesymm_Ay : eS AyS = (A.ker.mkQ y, 0) := e.symm_apply_eq.mpr he_Ay.symm
      have hnorm_pair : ‖A.ker.mkQ y‖ = ‖(A.ker.mkQ y, (0 : A.ker))‖ := by
        rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      rw [hnorm_pair, ← hesymm_Ay]
      exact le_opNorm eS AyS
    calc ‖y‖ ≤ ‖eF‖ * ‖A.ker.mkQ w‖ := hy_le_q
      _ ≤ ‖eF‖ * (‖eS‖ * ‖z‖) := by gcongr
      _ ≤ ‖eF‖ * (‖eS‖ * (2 * ‖A.ker.mkQ y‖)) := by gcongr; linarith
      _ ≤ ‖eF‖ * (‖eS‖ * (2 * (‖eS‖ * ‖A y‖))) := by gcongr
      _ = C * ‖A y‖ := by simp only [C]; ring
  have hcomplete_range : CompleteSpace A.range := hrange_closed.completeSpace_coe
  let R : A.range →L[𝕜] X := A ∘L A.range.subtypeL
  let K : NNReal := ⟨C, hC_nonneg⟩
  have hanti : AntilipschitzWith K R := by
    refine AntilipschitzWith.of_le_mul_dist fun y₁ y₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hbound (y₁ - y₂)
  have hR_range : Set.range R = (LinearMap.range (A.toLinearMap ^ 2) : Set X) := by
    ext x
    simp only [Set.mem_range, SetLike.mem_coe, LinearMap.mem_range, R, comp_apply, Subtype.exists]
    constructor
    · rintro ⟨y, ⟨w, (hw : A w = y)⟩, (rfl : A y = x)⟩
      exact ⟨w, by change A (A w) = A y; rw [hw]⟩
    · rintro ⟨w, (hw : (A.toLinearMap ^ 2) w = x)⟩
      refine ⟨A w, ⟨w, rfl⟩, ?_⟩
      change A (A w) = x
      simpa [sq, mul_apply_eq_comp] using hw
  rw [← hR_range]
  exact hanti.isClosed_range R.uniformContinuous

/-- **Laursen--Mbekhta closed-sum equivalence**: in a Banach space `X`, if `Disjoint A.range A.ker`,
then `A.range ⊔ A.ker` is closed if and only if `range (A ^ 2)` is closed. -/
theorem isClosed_sup_range_ker_iff_isClosed_range_sq {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] (A : X →L[𝕜] X)
    (hdisj : Disjoint A.range A.ker) :
    IsClosed ((A.range ⊔ A.ker : Submodule 𝕜 X) : Set X) ↔
      IsClosed (LinearMap.range (A.toLinearMap ^ 2) : Set X) :=
  ⟨fun hclosed ↦ (isClosed_range_sq_of_disjoint_of_isClosed_sup A hdisj hclosed).2,
    isClosed_sup_range_ker_of_isClosed_range_sq A⟩

end LaursenMbekhta

/-! ### Mbekhta's Commuting Factorization and the Quasinilpotent Obstruction -/

section MbekhtaFactorization

/-- Without assuming completeness, if `A = S * P` for a unit `S` and an idempotent `P` that commute,
then `A.range` and `A.ker` are topological complements. -/
theorem isTopCompl_range_ker_of_eq_mul_of_commute {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace X]
    [AddCommGroup X] [Module 𝕜 X] [IsTopologicalAddGroup X] {A S P : X →L[𝕜] X}
    (hS : IsUnit S) (hP : IsIdempotentElem P) (hcomm : Commute S P) (hA : A = S * P) :
    A.range.IsTopCompl A.ker := by
  obtain ⟨u, rfl⟩ := hS
  have hbi : Function.Bijective (u : X →L[𝕜] X) :=
    ⟨fun x y hxy ↦ by
      have h := congrArg (↑(u⁻¹) : X →L[𝕜] X) hxy
      change ((↑(u⁻¹) : X →L[𝕜] X) * (u : X →L[𝕜] X)) x =
        ((↑(u⁻¹) : X →L[𝕜] X) * (u : X →L[𝕜] X)) y at h
      simpa using h,
      fun y ↦ ⟨(↑(u⁻¹) : X →L[𝕜] X) y, by
        change ((u : X →L[𝕜] X) * (↑(u⁻¹) : X →L[𝕜] X)) y = y
        simp⟩⟩
  have hker : A.ker = P.ker := by
    ext x
    simp only [LinearMap.mem_ker, coe_coe, hA]
    change ((u : X →L[𝕜] X) (P x) = 0) ↔ P x = 0
    exact ⟨fun h ↦ hbi.1 (by simpa using h), fun h ↦ by simp [h]⟩
  have hrange : A.range = P.range := by
    ext y
    simp only [LinearMap.mem_range, coe_coe, hA, hcomm.eq]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(u : X →L[𝕜] X) x, rfl⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := hbi.2 z
      exact ⟨x, rfl⟩
  rw [hrange, hker]
  exact IsIdempotentElem.isTopCompl hP

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- **Mbekhta's commuting factorization (necessity)**: on a Banach space `X`, if
`h : A.range.IsTopCompl A.ker`, then `P := A.range.projectionL A.ker h` and `S := A + (1 - P)`
satisfy `IsUnit S`, `IsIdempotentElem P`, `Commute S P`, `A = S * P`, and `S y = y` for
`y ∈ A.ker`. -/
theorem exists_isUnit_isIdempotentElem_commute_of_isTopCompl_range_ker (A : X →L[𝕜] X)
    (h : A.range.IsTopCompl A.ker) :
    ∃ S P : X →L[𝕜] X, IsUnit S ∧ IsIdempotentElem P ∧ Commute S P ∧ A = S * P ∧
      (∀ y ∈ A.ker, S y = y) ∧ P = A.range.projectionL A.ker h := by
  let P : X →L[𝕜] X := A.range.projectionL A.ker h
  let S : X →L[𝕜] X := A + (1 - P)
  have hP : IsIdempotentElem P := Submodule.isIdempotentElem_projectionL h
  have hAP : A * P = A := ext fun x ↦ A.apply_projectionL_ker h x
  have hPA : P * A = A := ext fun x ↦
    Submodule.projectionL_apply_left h ⟨A x, LinearMap.mem_range_self _ x⟩
  have hSP : S * P = A := by
    dsimp [S]
    rw [add_mul, sub_mul, one_mul, hP.eq, sub_self, add_zero, hAP]
  have hPS : P * S = A := by
    dsimp [S]
    rw [mul_add, mul_sub, mul_one, hP.eq, sub_self, add_zero, hPA]
  have hcomm : Commute S P := hSP.trans hPS.symm
  have hSker : ∀ y ∈ A.ker, S y = y := fun y hy ↦ by
    have hAy : A y = 0 := hy
    have hPy : P y = 0 := Submodule.projectionL_apply_right h ⟨y, hy⟩
    simp [S, hAy, hPy]
  have hS_inj : Function.Injective S := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : A x + (x - P x) = 0 := hx
    have hxP_ker : x - P x ∈ A.ker := by
      rw [← Submodule.ker_projectionL h, LinearMap.mem_ker, coe_coe, map_sub]
      have hPP : P (P x) = P x := congrArg (fun f : X →L[𝕜] X ↦ f x) hP.eq
      rw [hPP, sub_self]
    have hAx_zero : A x = 0 := by
      have hmem : A x ∈ A.range ⊓ A.ker := by
        refine ⟨LinearMap.mem_range_self _ x, ?_⟩
        rw [eq_neg_of_add_eq_zero_left hx']
        exact A.ker.neg_mem hxP_ker
      rwa [h.isCompl.disjoint.eq_bot, Submodule.mem_bot] at hmem
    have hPx_zero : P x = 0 := Submodule.projectionL_apply_right h ⟨x, hAx_zero⟩
    rw [hAx_zero, zero_add, hPx_zero, sub_zero] at hx'
    exact hx'
  have hS_surj : Function.Surjective S := by
    intro z
    obtain ⟨u, k, hu, hk, huk⟩ := Submodule.codisjoint_iff_exists_add_eq.mp h.isCompl.codisjoint z
    obtain ⟨w, (rfl : A w = u)⟩ := hu
    refine ⟨P w + k, ?_⟩
    have hPw : S (P w) = A w := congrArg (fun f : X →L[𝕜] X ↦ f w) hSP
    rw [map_add, hPw, hSker k hk]
    exact huk
  exact ⟨S, P, isUnit_iff_bijective.mpr ⟨hS_inj, hS_surj⟩, hP, hcomm, hSP.symm, hSker, rfl⟩

/-- **Mbekhta's factorization theorem**: on a Banach space `X`, `A.range.IsTopCompl A.ker` holds
if and only if `A = S * P` for a commuting pair of a unit `S` and a continuous idempotent `P`. -/
theorem isTopCompl_range_ker_iff_exists_isUnit_isIdempotentElem_commute (A : X →L[𝕜] X) :
    A.range.IsTopCompl A.ker ↔
      ∃ S P : X →L[𝕜] X, IsUnit S ∧ IsIdempotentElem P ∧ Commute S P ∧ A = S * P :=
  ⟨fun h ↦ let ⟨S, P, hS, hP, hcomm, hA, _⟩ :=
      exists_isUnit_isIdempotentElem_commute_of_isTopCompl_range_ker A h
    ⟨S, P, hS, hP, hcomm, hA⟩,
    fun ⟨_, _, hS, hP, hcomm, hA⟩ ↦ isTopCompl_range_ker_of_eq_mul_of_commute hS hP hcomm hA⟩

/-- **Closed-range quasinilpotent obstruction**: on a Banach space `X`, if `A.range` and `A.ker`
are topological complements and `‖A ^ n‖ ^ (n : ℝ)⁻¹ → 0`, then `A = 0`. -/
theorem eq_zero_of_isTopCompl_range_ker_of_tendsto_norm_pow_rpow_zero (A : X →L[𝕜] X)
    (h : A.range.IsTopCompl A.ker)
    (htend : Tendsto (fun n : ℕ ↦ ‖A ^ n‖ ^ (n : ℝ)⁻¹) atTop (𝓝 0)) : A = 0 := by
  by_contra hne
  have hx_exists : ∃ x : X, A x ≠ 0 := by by_contra hall; push Not at hall; exact hne (ext hall)
  obtain ⟨x, hx⟩ := hx_exists
  let R : A.range →L[𝕜] A.range := A.restrict fun y _ ↦ LinearMap.mem_range_self _ y
  have hR_ker : R.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot, injective_iff_map_eq_zero]
    intro y hy
    have hy_bot : (y : X) ∈ A.range ⊓ A.ker := ⟨y.property, congrArg Subtype.val hy⟩
    rw [h.isCompl.disjoint.eq_bot, Submodule.mem_bot] at hy_bot
    exact Subtype.ext hy_bot
  have hR_range : R.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨y, w, rfl⟩
    obtain ⟨u, k, hu, hk, huk⟩ := Submodule.codisjoint_iff_exists_add_eq.mp h.isCompl.codisjoint w
    refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
    have hAk : A k = 0 := hk
    change A u = A w
    calc A u = A u + A k := by rw [hAk, add_zero]
      _ = A (u + k) := (map_add A u k).symm
      _ = A w := by rw [huk]
  have hcomplete_range : CompleteSpace A.range := h.isClosed.completeSpace_coe
  let e : A.range ≃L[𝕜] A.range := ContinuousLinearEquiv.ofBijective R hR_ker hR_range
  let u : A.range →L[𝕜] A.range := e.symm
  have hue : u * R = 1 := ext fun y ↦ ContinuousLinearEquiv.symm_apply_apply e y
  have hRn : ∀ (n : ℕ) (y : A.range), ((R ^ n) y : X) = (A ^ n) (y : X) := fun n y ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change (R ((R ^ n) y) : X) = A ((A ^ n) (y : X))
      exact congrArg A ih
  let y₀ : A.range := ⟨A x, LinearMap.mem_range_self _ x⟩
  have hy₀_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr (mt (congrArg Subtype.val) hx)
  have hineq : ∀ n : ℕ, 1 ≤ n → 1 ≤ (‖u‖ * ‖A ^ n‖ ^ (n : ℝ)⁻¹) ^ n := fun n hn ↦ by
    have hcomm : Commute u R := by
      dsimp [Commute, SemiconjBy]
      rw [hue]
      exact (ext fun z ↦ ContinuousLinearEquiv.apply_symm_apply e z).symm
    have hpow_comm : u ^ n * R ^ n = 1 := by rw [← hcomm.mul_pow, hue, one_pow]
    have hy_eq : y₀ = (u ^ n) ((R ^ n) y₀) :=
      (congrArg (fun f : A.range →L[𝕜] A.range ↦ f y₀) hpow_comm).symm
    have hnorm_y : ‖y₀‖ ≤ ‖u‖ ^ n * ‖A ^ n‖ * ‖y₀‖ := by
      calc ‖y₀‖ = ‖(u ^ n) ((R ^ n) y₀)‖ := congrArg norm hy_eq
        _ ≤ ‖u ^ n‖ * ‖(R ^ n) y₀‖ := le_opNorm _ _
        _ ≤ ‖u‖ ^ n * ‖(R ^ n) y₀‖ := by gcongr; exact norm_pow_le' u hn
        _ ≤ ‖u‖ ^ n * (‖A ^ n‖ * ‖y₀‖) := by
            gcongr
            change ‖((R ^ n) y₀ : X)‖ ≤ ‖A ^ n‖ * ‖(y₀ : X)‖
            rw [hRn n y₀]
            exact le_opNorm _ _
        _ = ‖u‖ ^ n * ‖A ^ n‖ * ‖y₀‖ := by ring
    have h1 : 1 ≤ ‖u‖ ^ n * ‖A ^ n‖ := le_of_mul_le_mul_right (by simpa using hnorm_y) hy₀_pos
    have hrpow : (‖A ^ n‖ ^ (n : ℝ)⁻¹) ^ n = ‖A ^ n‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rwa [mul_pow, hrpow]
  have hprod_lim : Tendsto (fun n : ℕ ↦ ‖u‖ * ‖A ^ n‖ ^ (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul htend
  obtain ⟨N, hN⟩ :=
    (hprod_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
  let n := max N 1
  have hpow_lt : (‖u‖ * ‖A ^ n‖ ^ (n : ℝ)⁻¹) ^ n < 1 := by
    have hnonneg : 0 ≤ ‖u‖ * ‖A ^ n‖ ^ (n : ℝ)⁻¹ :=
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    calc (‖u‖ * ‖A ^ n‖ ^ (n : ℝ)⁻¹) ^ n ≤ (1 / 2 : ℝ) ^ n :=
          pow_le_pow_left₀ hnonneg (hN n (le_max_left N 1)).le n
      _ < 1 ^ n := pow_lt_pow_left₀ (by norm_num) (by positivity) (by omega)
      _ = 1 := one_pow n
  exact hpow_lt.not_ge (hineq n (le_max_right N 1))

end MbekhtaFactorization

/-! ### Strong Iterate Convergence, Halperin's Theorem, and Asymptotic Regularity -/

section IterateConvergence

section TopologicalAsymptoticRegularity

variable {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X]
  [IsTopologicalAddGroup X]

/-- A continuous linear endomorphism `T : X →L[𝕜] X` is **asymptotically regular** if
`(T ^ n - T ^ (n + 1)) x → 0` as `n → ∞` for every `x : X`. -/
def IsAsymptoticallyRegular (T : X →L[𝕜] X) : Prop :=
  ∀ x : X, Tendsto (fun n : ℕ ↦ (T ^ n - T ^ (n + 1)) x) atTop (𝓝 0)

/-- Definitional expansion of `ContinuousLinearMap.IsAsymptoticallyRegular`. -/
theorem isAsymptoticallyRegular_def (T : X →L[𝕜] X) :
    T.IsAsymptoticallyRegular =
      ∀ x : X, Tendsto (fun n : ℕ ↦ (T ^ n - T ^ (n + 1)) x) atTop (𝓝 0) :=
  rfl

/-- Characterization of `ContinuousLinearMap.IsAsymptoticallyRegular`. -/
@[simp, grind =]
theorem isAsymptoticallyRegular_iff (T : X →L[𝕜] X) :
    T.IsAsymptoticallyRegular ↔
      ∀ x : X, Tendsto (fun n : ℕ ↦ (T ^ n - T ^ (n + 1)) x) atTop (𝓝 0) :=
  Iff.rfl

/-- Every nilpotent continuous linear endomorphism is asymptotically regular. -/
theorem _root_.IsNilpotent.isAsymptoticallyRegular {T : X →L[𝕜] X} (hT : IsNilpotent T) :
    T.IsAsymptoticallyRegular := by
  obtain ⟨N, hN⟩ := hT
  intro x
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  have hpow : ∀ k ≥ N, T ^ k = 0 := fun k hk ↦ by
    rw [← Nat.sub_add_cancel hk, pow_add, hN, mul_zero]
  rw [hpow n hn, hpow (n + 1) (Nat.le_succ_of_le hn), sub_zero, zero_apply]

/-- If `T` is asymptotically regular, then `(T ^ n) z → 0` for every `z ∈ (1 - T).range`. -/
theorem IsAsymptoticallyRegular.tendsto_pow_apply_zero_of_mem_range_one_sub {T : X →L[𝕜] X}
    (hT : T.IsAsymptoticallyRegular) {z : X} (hz : z ∈ (1 - T).range) :
    Tendsto (fun n : ℕ ↦ (T ^ n) z) atTop (𝓝 0) := by
  obtain ⟨x, rfl⟩ := hz
  have heq : (fun n : ℕ ↦ (T ^ n) ((1 - T) x)) = fun n : ℕ ↦ (T ^ n - T ^ (n + 1)) x := by
    ext n
    change (T ^ n) (x - T x) = (T ^ n) x - (T ^ (n + 1)) x
    rw [map_sub, pow_succ]
    rfl
  change Tendsto (fun n : ℕ ↦ (T ^ n) ((1 - T) x)) atTop (𝓝 0)
  rw [heq]
  exact hT x

/-- If `T` is asymptotically regular and `(1 - T).range` is topologically complemented by
`(1 - T).ker`, then `(T ^ n) x` converges pointwise to the projection onto `(1 - T).ker` along
`(1 - T).range`. No completeness of `X` is needed. -/
theorem tendsto_pow_projectionL_of_isTopCompl (T : X →L[𝕜] X) (hT : T.IsAsymptoticallyRegular)
    (h : (1 - T).range.IsTopCompl (1 - T).ker) (x : X) :
    Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop
      (𝓝 (((1 - T).ker).projectionL (1 - T).range h.symm x)) := by
  let P : X →L[𝕜] X := ((1 - T).ker).projectionL (1 - T).range h.symm
  let Q : X →L[𝕜] X := (1 - T).range.projectionL (1 - T).ker h
  have hx_split : Q x + P x = x := Submodule.projectionL_add_projectionL_eq_self h x
  have hQ_mem : Q x ∈ (1 - T).range := Submodule.projectionL_apply_mem h x
  have hP_mem : P x ∈ (1 - T).ker := Submodule.projectionL_apply_mem h.symm x
  have hTP : ∀ n : ℕ, (T ^ n) (P x) = P x := fun n ↦ by
    have hT_fix : T (P x) = P x := (sub_eq_zero.mp (by exact hP_mem)).symm
    induction n with
    | zero => rfl
    | succ n ih =>
      change (T ^ n * T) (P x) = P x
      change T (P x) = P x at hT_fix
      exact congrArg (T ^ n) hT_fix |>.trans ih
  have heq : (fun n : ℕ ↦ (T ^ n) x) = fun n : ℕ ↦ (T ^ n) (Q x) + P x := by
    ext n
    calc (T ^ n) x = (T ^ n) (Q x + P x) := by rw [hx_split]
      _ = (T ^ n) (Q x) + (T ^ n) (P x) := map_add _ _ _
      _ = (T ^ n) (Q x) + P x := by rw [hTP n]
  rw [heq]
  simpa only [zero_add] using
    (hT.tendsto_pow_apply_zero_of_mem_range_one_sub hQ_mem).add tendsto_const_nhds

end TopologicalAsymptoticRegularity

section StrongLimits

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- By the Banach--Steinhaus theorem, any sequence of continuous linear maps `g : ℕ → E →L[𝕜] F`
out of a Banach space that converges pointwise is uniformly bounded in operator norm. -/
theorem exists_opNorm_le_of_tendsto (g : ℕ → E →L[𝕜] F)
    (hg : ∀ x : E, ∃ y : F, Tendsto (fun n ↦ g n x) atTop (𝓝 y)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖g n‖ ≤ C := by
  have hb : ∀ x : E, ∃ C : ℝ, ∀ n : ℕ, ‖g n x‖ ≤ C := fun x ↦ by
    obtain ⟨y, hy⟩ := hg x
    obtain ⟨C, hC⟩ := hy.norm.bddAbove_range
    exact ⟨C, fun n ↦ hC ⟨n, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hb
  exact ⟨max C 0, le_max_right C 0, fun n ↦ (hC n).trans (le_max_left C 0)⟩

/-- Construct the bounded linear strong-limit operator `E →L[𝕜] F` of a pointwise convergent
sequence `g : ℕ → E →L[𝕜] F` out of a Banach space `E`, using `banach_steinhaus`. -/
noncomputable def strongLimitOfTendsto (g : ℕ → E →L[𝕜] F)
    (hg : ∀ x : E, ∃ y : F, Tendsto (fun n ↦ g n x) atTop (𝓝 y)) : E →L[𝕜] F :=
  let L : E →ₗ[𝕜] F :=
    linearMapOfTendsto (fun x ↦ Filter.limUnder Filter.atTop (fun n ↦ g n x))
      (fun n ↦ (g n).toLinearMap)
      (tendsto_pi_nhds.mpr fun x ↦ tendsto_nhds_limUnder (hg x))
  let C : ℝ := Classical.choose (exists_opNorm_le_of_tendsto g hg)
  L.mkContinuous C fun x ↦ by
    obtain ⟨_, hC⟩ := Classical.choose_spec (exists_opNorm_le_of_tendsto g hg)
    exact le_of_tendsto (tendsto_nhds_limUnder (hg x)).norm
      (Eventually.of_forall fun n ↦ (g n).le_of_opNorm_le (hC n) x)

/-- Definitional unfolding of `ContinuousLinearMap.strongLimitOfTendsto`. -/
theorem strongLimitOfTendsto_def (g : ℕ → E →L[𝕜] F)
    (hg : ∀ x : E, ∃ y : F, Tendsto (fun n ↦ g n x) atTop (𝓝 y)) :
    ⇑(strongLimitOfTendsto g hg) = fun x ↦ Filter.limUnder Filter.atTop (fun n ↦ g n x) :=
  rfl

/-- Pointwise evaluation of `ContinuousLinearMap.strongLimitOfTendsto`. -/
@[simp, grind =]
theorem strongLimitOfTendsto_apply (g : ℕ → E →L[𝕜] F)
    (hg : ∀ x : E, ∃ y : F, Tendsto (fun n ↦ g n x) atTop (𝓝 y)) (x : E) :
    strongLimitOfTendsto g hg x = Filter.limUnder Filter.atTop (fun n ↦ g n x) :=
  rfl

/-- The sequence `g n x` converges to `strongLimitOfTendsto g hg x` for every `x : E`. -/
theorem tendsto_strongLimitOfTendsto (g : ℕ → E →L[𝕜] F)
    (hg : ∀ x : E, ∃ y : F, Tendsto (fun n ↦ g n x) atTop (𝓝 y)) (x : E) :
    Tendsto (fun n ↦ g n x) atTop (𝓝 (strongLimitOfTendsto g hg x)) := by
  rw [strongLimitOfTendsto_apply]
  exact tendsto_nhds_limUnder (hg x)

/-- If `g n x → y`, then `strongLimitOfTendsto g hg x = y`. -/
theorem strongLimitOfTendsto_apply_eq (g : ℕ → E →L[𝕜] F)
    (hg : ∀ x : E, ∃ y : F, Tendsto (fun n ↦ g n x) atTop (𝓝 y)) {x : E} {y : F}
    (hy : Tendsto (fun n ↦ g n x) atTop (𝓝 y)) :
    strongLimitOfTendsto g hg x = y :=
  tendsto_nhds_unique (tendsto_strongLimitOfTendsto g hg x) hy

end StrongLimits

section Halperin

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

omit [CompleteSpace X] in
private lemma projection_of_pointwise_pow_tendsto (T P : X →L[𝕜] X)
    (hlim : ∀ x : X, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 (P x))) :
    IsIdempotentElem P ∧ P.range = (1 - T).ker ∧
      P.ker = ((1 - T).range).topologicalClosure ∧ T * P = P ∧ P * T = P := by
  have hTP : T * P = P := by
    ext x
    have h1 : Tendsto (fun n : ℕ ↦ T ((T ^ n) x)) atTop (𝓝 (T (P x))) :=
      (T.continuous.tendsto (P x)).comp (hlim x)
    have h2 : Tendsto (fun n : ℕ ↦ T ((T ^ n) x)) atTop (𝓝 (P x)) := by
      have heq : (fun n : ℕ ↦ T ((T ^ n) x)) = fun n : ℕ ↦ (T ^ (n + 1)) x := by
        ext n; rw [pow_succ']; rfl
      rw [heq]
      exact (tendsto_add_atTop_iff_nat 1).mpr (hlim x)
    exact tendsto_nhds_unique h1 h2
  have hPT : P * T = P := by
    ext x
    have h1 : Tendsto (fun n : ℕ ↦ (T ^ n) (T x)) atTop (𝓝 (P (T x))) := hlim (T x)
    have h2 : Tendsto (fun n : ℕ ↦ (T ^ n) (T x)) atTop (𝓝 (P x)) := by
      have heq : (fun n : ℕ ↦ (T ^ n) (T x)) = fun n : ℕ ↦ (T ^ (n + 1)) x := by
        ext n; rw [pow_succ]; rfl
      rw [heq]
      exact (tendsto_add_atTop_iff_nat 1).mpr (hlim x)
    exact tendsto_nhds_unique h1 h2
  have hP_idem : IsIdempotentElem P := by
    rw [IsIdempotentElem]
    ext x
    have hpow : ∀ n : ℕ, (T ^ n) (P x) = P x := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ']
        change T ((T ^ n) (P x)) = P x
        rw [ih]
        exact congrArg (fun f : X →L[𝕜] X ↦ f x) hTP
    have hconst : Tendsto (fun n : ℕ ↦ (T ^ n) (P x)) atTop (𝓝 (P x)) := by simp [hpow]
    exact tendsto_nhds_unique (hlim (P x)) hconst
  have hrange : P.range = (1 - T).ker := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker, coe_coe]
    constructor
    · rintro ⟨x, rfl⟩
      have hTPx : T (P x) = P x := congrArg (fun f : X →L[𝕜] X ↦ f x) hTP
      change P x - T (P x) = 0
      rw [hTPx, sub_self]
    · intro hy
      have hTy : T y = y := (sub_eq_zero.mp hy).symm
      have hpow : ∀ n : ℕ, (T ^ n) y = y := fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ']
          change T ((T ^ n) y) = y
          rw [ih, hTy]
      exact ⟨y, tendsto_nhds_unique (hlim y) (by simp [hpow])⟩
  have hker : P.ker = ((1 - T).range).topologicalClosure := by
    refine le_antisymm ?_ ?_
    · intro x hx
      have hx0 : P x = 0 := hx
      have hlim0 : Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 0) := hx0 ▸ hlim x
      have hdiff_lim : Tendsto (fun n : ℕ ↦ x - (T ^ n) x) atTop (𝓝 x) := by
        simpa using tendsto_const_nhds.sub hlim0
      have htele : ∀ n : ℕ, x - (T ^ n) x ∈ (1 - T).range := fun n ↦ by
        refine ⟨∑ k ∈ Finset.range n, (T ^ k) x, ?_⟩
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, map_add, ih]
          change (x - (T ^ n) x) + ((T ^ n) x - T ((T ^ n) x)) = x - (T ^ (n + 1)) x
          have hstep : T ((T ^ n) x) = (T ^ (n + 1)) x := by rw [pow_succ']; rfl
          rw [hstep]
          abel
      change x ∈ closure ((1 - T).range : Set X)
      exact mem_closure_of_tendsto hdiff_lim (Eventually.of_forall htele)
    · refine Submodule.topologicalClosure_minimal _ ?_ P.isClosed_ker
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, coe_coe]
      change P (x - T x) = 0
      rw [map_sub]
      have hPTx : P (T x) = P x := congrArg (fun f : X →L[𝕜] X ↦ f x) hPT
      rw [hPTx, sub_self]
  exact ⟨hP_idem, hrange, hker, hTP, hPT⟩

/-- If `(T ^ n) x` converges pointwise on a Banach space `X`, its strong limit is a continuous
idempotent `P` with `P.range = (1 - T).ker` and `P.ker = ((1 - T).range).topologicalClosure`. -/
theorem exists_projection_tendsto_pow (T : X →L[𝕜] X)
    (htend : ∀ x : X, ∃ y : X, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 y)) :
    ∃ P : X →L[𝕜] X, IsIdempotentElem P ∧
      (∀ x : X, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 (P x))) ∧
      P.range = (1 - T).ker ∧ P.ker = ((1 - T).range).topologicalClosure := by
  let P : X →L[𝕜] X := strongLimitOfTendsto (fun n : ℕ ↦ T ^ n) htend
  have hlim := tendsto_strongLimitOfTendsto (fun n : ℕ ↦ T ^ n) htend
  obtain ⟨hP_idem, hrange, hker, -, -⟩ := projection_of_pointwise_pow_tendsto T P hlim
  exact ⟨P, hP_idem, hlim, hrange, hker⟩

/-- **Halperin's strong iterate convergence and closed-range splitting theorem**: on a Banach
space `X`, if `(1 - T).range` is closed and `(T ^ n) x` converges for every `x : X`, then
`(1 - T).range.IsTopCompl (1 - T).ker` and `(T ^ n) x` converges to the projection onto
`(1 - T).ker` along `(1 - T).range`. -/
theorem isTopCompl_one_sub_range_ker_of_tendsto_pow (T : X →L[𝕜] X)
    (hclosed : IsClosed ((1 - T).range : Set X))
    (htend : ∀ x : X, ∃ y : X, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 y)) :
    ∃ h : (1 - T).range.IsTopCompl (1 - T).ker, ∀ x : X,
      Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop
        (𝓝 (((1 - T).ker).projectionL (1 - T).range h.symm x)) := by
  obtain ⟨P, hP_idem, hlim, hrange, hker⟩ := exists_projection_tendsto_pow T htend
  have hP_ker : P.ker = (1 - T).range := hker.trans (SetLike.ext'_iff.mpr hclosed.closure_eq)
  have h_top_symm : (1 - T).ker.IsTopCompl (1 - T).range := by
    rw [← hrange, ← hP_ker]
    exact IsIdempotentElem.isTopCompl hP_idem
  have h : (1 - T).range.IsTopCompl (1 - T).ker := h_top_symm.symm
  refine ⟨h, fun x ↦ ?_⟩
  have hP_eq : P = ((1 - T).ker).projectionL (1 - T).range h.symm :=
    IsIdempotentElem.ext hP_idem (Submodule.isIdempotentElem_projectionL h.symm)
      ⟨hrange.trans (Submodule.range_projectionL h.symm).symm,
        hP_ker.trans (Submodule.ker_projectionL h.symm).symm⟩
  simpa only [← hP_eq] using hlim x

/-- If `T ^ n → P` in the operator norm of `X →L[𝕜] X` on a Banach space `X`, then `(1 - T).range`
is closed. -/
theorem isClosed_range_one_sub_of_tendsto_pow_norm (T P : X →L[𝕜] X)
    (htend : Tendsto (fun n : ℕ ↦ T ^ n) atTop (𝓝 P)) :
    IsClosed ((1 - T).range : Set X) := by
  have hlim : ∀ x : X, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 (P x)) := fun x ↦
    ((apply 𝕜 X x).continuous.tendsto P).comp htend
  obtain ⟨-, -, hker, -, hPT⟩ := projection_of_pointwise_pow_tendsto T P hlim
  have hrange_le : (1 - T).range ≤ P.ker := hker ▸ Submodule.le_topologicalClosure _
  have hmaps : ∀ x ∈ P.ker, T x ∈ P.ker := fun x hx ↦ by
    have hx0 : P x = 0 := hx
    have hPTx : P (T x) = P x := congrArg (fun f : X →L[𝕜] X ↦ f x) hPT
    change P (T x) = 0
    rw [hPTx, hx0]
  let T₀ : P.ker →L[𝕜] P.ker := T.restrict hmaps
  have hT₀_pow : ∀ (n : ℕ) (x : P.ker), ((T₀ ^ n) x : X) = (T ^ n) (x : X) := fun n x ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change T ((T₀ ^ n) x : X) = T ((T ^ n) (x : X))
      rw [ih]
  have hnorm_le : ∀ n : ℕ, ‖T₀ ^ n‖ ≤ ‖T ^ n - P‖ := fun n ↦ by
    refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hxP : P (x : X) = 0 := x.property
    calc ‖(T₀ ^ n) x‖ = ‖((T₀ ^ n) x : X)‖ := rfl
      _ = ‖(T ^ n - P) (x : X)‖ := by rw [sub_apply, hT₀_pow, hxP, sub_zero]
      _ ≤ ‖T ^ n - P‖ * ‖(x : X)‖ := le_opNorm _ _
  have hnorm_lim : Tendsto (fun n : ℕ ↦ ‖T ^ n - P‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp htend
  obtain ⟨n, hn⟩ := (hnorm_lim.eventually (gt_mem_nhds one_pos)).exists
  have hcomplete_ker : CompleteSpace P.ker := P.isClosed_ker.completeSpace_coe
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one ((hnorm_le n).trans_lt hn)
  let S : P.ker →L[𝕜] P.ker := ∑ k ∈ Finset.range n, T₀ ^ k
  have hfact : (1 - T₀) * S = 1 - T₀ ^ n := by
    calc (1 - T₀) * ∑ k ∈ Finset.range n, T₀ ^ k
        = ∑ k ∈ Finset.range n, (1 - T₀) * T₀ ^ k := Finset.mul_sum _ _ _
      _ = ∑ k ∈ Finset.range n, (T₀ ^ k - T₀ ^ (k + 1)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [sub_mul, one_mul, pow_succ']
      _ = T₀ ^ 0 - T₀ ^ n := Finset.sum_range_sub' (fun k ↦ T₀ ^ k) n
      _ = 1 - T₀ ^ n := by rw [pow_zero]
  have hker_le : P.ker ≤ (1 - T).range := fun y hy ↦ by
    let w : P.ker := S ((↑(u⁻¹) : P.ker →L[𝕜] P.ker) ⟨y, hy⟩)
    refine ⟨(w : X), ?_⟩
    have hw_mul : ((1 - T₀) * S) ((↑(u⁻¹) : P.ker →L[𝕜] P.ker) ⟨y, hy⟩) = ⟨y, hy⟩ := by
      rw [hfact, ← hu]
      change (u * u⁻¹ : P.ker →L[𝕜] P.ker) ⟨y, hy⟩ = ⟨y, hy⟩
      simp
    exact congrArg Subtype.val hw_mul
  rw [le_antisymm hrange_le hker_le]
  exact P.isClosed_ker

end Halperin

end IterateConvergence

/-! ### Euclidean and $\ell^2$ Witnesses and Sharpness Counterexamples -/

section Witnesses

private lemma two_smul_idem_mbekhta {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (P : X →L[ℂ] X) (hP : IsIdempotentElem P) :
    let A : X →L[ℂ] X := (2 : ℂ) • P
    let S : X →L[ℂ] X := A + (1 - P)
    IsUnit S ∧ Commute S P ∧ A = S * P ∧ A.range.IsTopCompl A.ker := by
  intro A S
  have h2P : (2 : ℂ) • P = P + P := by rw [← one_add_one_eq_two, add_smul, one_smul]
  have hS_eq : S = 1 + P := by dsimp [S, A]; rw [h2P]; abel
  have hhalf : (2⁻¹ : ℂ) • P + (2⁻¹ : ℂ) • P = P := by rw [← add_smul]; norm_num
  have hinv_r : S * (1 - (2⁻¹ : ℂ) • P) = 1 := by
    rw [hS_eq, add_mul, one_mul, mul_sub, mul_one, mul_smul_comm, hP.eq]
    calc (1 - (2⁻¹ : ℂ) • P) + (P - (2⁻¹ : ℂ) • P)
        = 1 + (P - ((2⁻¹ : ℂ) • P + (2⁻¹ : ℂ) • P)) := by abel
      _ = 1 := by rw [hhalf, sub_self, add_zero]
  have hinv_l : (1 - (2⁻¹ : ℂ) • P) * S = 1 := by
    rw [hS_eq, mul_add, mul_one, sub_mul, one_mul, smul_mul_assoc, hP.eq]
    calc (1 - (2⁻¹ : ℂ) • P) + (P - (2⁻¹ : ℂ) • P)
        = 1 + (P - ((2⁻¹ : ℂ) • P + (2⁻¹ : ℂ) • P)) := by abel
      _ = 1 := by rw [hhalf, sub_self, add_zero]
  have hS : IsUnit S := ⟨⟨S, 1 - (2⁻¹ : ℂ) • P, hinv_r, hinv_l⟩, rfl⟩
  have hSP : S * P = A := by dsimp [A]; rw [hS_eq, add_mul, one_mul, hP.eq, h2P]
  have hPS : P * S = A := by dsimp [A]; rw [hS_eq, mul_add, mul_one, hP.eq, h2P]
  exact ⟨hS, hSP.trans hPS.symm, hSP.symm,
    isTopCompl_range_ker_of_eq_mul_of_commute hS hP (hSP.trans hPS.symm) hSP.symm⟩

/-- Orthogonal Mbekhta witness on `EuclideanSpace ℂ (Fin 2)`. -/
theorem euclideanFinTwo_orth_mbekhta_witness :
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (innerSL ℂ e₀).smulRight e₀
    let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (2 : ℂ) • P
    let S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := A + (1 - P)
    IsIdempotentElem P ∧ ‖P‖ = 1 ∧ IsUnit S ∧ Commute S P ∧ A = S * P ∧
      A.range.IsTopCompl A.ker := by
  intro e₀ P A S
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).norm_eq_one 0
  have he₀_inner : inner ℂ e₀ e₀ = 1 := by
    rw [EuclideanSpace.inner_single_left]
    simp [e₀]
  have hP_e₀ : P e₀ = e₀ := by
    change (inner ℂ e₀ e₀) • e₀ = e₀
    rw [he₀_inner, one_smul]
  have hP_idem : IsIdempotentElem P := by
    rw [IsIdempotentElem]
    ext v : 1
    change P ((inner ℂ e₀ v) • e₀) = (inner ℂ e₀ v) • e₀
    rw [map_smul, hP_e₀]
  have hP_norm : ‖P‖ = 1 := by
    refine le_antisymm (opNorm_le_bound _ zero_le_one fun v ↦ ?_) ?_
    · change ‖(inner ℂ e₀ v) • e₀‖ ≤ 1 * ‖v‖
      rw [norm_smul, he₀_norm, mul_one, one_mul]
      simpa [he₀_norm] using norm_inner_le_norm e₀ v
    · have h := le_opNorm P e₀
      rwa [hP_e₀, he₀_norm, mul_one] at h
  obtain ⟨hS, hcomm, hA, hcompl⟩ := two_smul_idem_mbekhta P hP_idem
  exact ⟨hP_idem, hP_norm, hS, hcomm, hA, hcompl⟩

/-- Oblique Mbekhta witness on `EuclideanSpace ℂ (Fin 2)`. -/
theorem euclideanFinTwo_oblique_mbekhta_witness :
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    let P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (innerSL ℂ (e₀ + e₁)).smulRight e₀
    let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (2 : ℂ) • P
    let S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := A + (1 - P)
    IsIdempotentElem P ∧ 1 < ‖P‖ ∧ IsUnit S ∧ Commute S P ∧ A = S * P ∧
      A.range.IsTopCompl A.ker := by
  intro e₀ e₁ P A S
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).norm_eq_one 0
  have h00 : inner ℂ e₀ e₀ = 1 := by rw [EuclideanSpace.inner_single_left]; simp [e₀]
  have h10 : inner ℂ e₁ e₀ = 0 := by rw [EuclideanSpace.inner_single_left]; simp [e₀]
  have h01 : inner ℂ e₀ e₁ = 0 := by rw [EuclideanSpace.inner_single_left]; simp [e₁]
  have h11 : inner ℂ e₁ e₁ = 1 := by rw [EuclideanSpace.inner_single_left]; simp [e₁]
  have h_pair_e₀ : inner ℂ (e₀ + e₁) e₀ = 1 := by rw [inner_add_left, h00, h10, add_zero]
  have hP_e₀ : P e₀ = e₀ := by
    change (inner ℂ (e₀ + e₁) e₀) • e₀ = e₀
    rw [h_pair_e₀, one_smul]
  have hP_idem : IsIdempotentElem P := by
    rw [IsIdempotentElem]
    ext v : 1
    change P ((inner ℂ (e₀ + e₁) v) • e₀) = (inner ℂ (e₀ + e₁) v) • e₀
    rw [map_smul, hP_e₀]
  have hP_norm : 1 < ‖P‖ := by
    have hinner_v : inner ℂ (e₀ + e₁) (e₀ + e₁) = (2 : ℂ) := by
      rw [inner_add_left, inner_add_right, inner_add_right, h00, h01, h10, h11]; norm_num
    have hv_norm : ‖e₀ + e₁‖ = √2 := by
      rw [← Real.sqrt_sq (norm_nonneg (e₀ + e₁)), norm_sq_eq_re_inner (𝕜 := ℂ), hinner_v]; norm_num
    have hPv : P (e₀ + e₁) = (2 : ℂ) • e₀ := by
      change (inner ℂ (e₀ + e₁) (e₀ + e₁)) • e₀ = (2 : ℂ) • e₀; rw [hinner_v]
    have hPv_norm : ‖P (e₀ + e₁)‖ = 2 := by rw [hPv, norm_smul, he₀_norm, mul_one]; norm_num
    have hle : 2 ≤ ‖P‖ * √2 := by
      calc (2 : ℝ) = ‖P (e₀ + e₁)‖ := hPv_norm.symm
        _ ≤ ‖P‖ * ‖e₀ + e₁‖ := le_opNorm P (e₀ + e₁)
        _ = ‖P‖ * √2 := by rw [hv_norm]
    have hsqrt_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsqrt_le : √2 ≤ ‖P‖ := le_of_mul_le_mul_right (by linarith [h2, hle]) hsqrt_pos
    exact lt_of_lt_of_le (Real.lt_sqrt_of_sq_lt (by norm_num)) hsqrt_le
  obtain ⟨hS, hcomm, hA, hcompl⟩ := two_smul_idem_mbekhta P hP_idem
  exact ⟨hP_idem, hP_norm, hS, hcomm, hA, hcompl⟩

/-- Oblique Mbekhta witness on `Fin 2 → ℂ`. -/
theorem finTwo_oblique_mbekhta_witness :
    let e₀ : Fin 2 → ℂ := Pi.single 0 1
    let P : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
      (proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0 +
        proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).smulRight e₀
    let A : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := (2 : ℂ) • P
    let S : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := A + (1 - P)
    IsIdempotentElem P ∧ 1 < ‖P‖ ∧ IsUnit S ∧ Commute S P ∧ A = S * P ∧
      A.range.IsTopCompl A.ker := by
  intro e₀ P A S
  have hP_idem : IsIdempotentElem P := by
    rw [IsIdempotentElem]
    ext v i
    change (P (P v)) i = (P v) i
    simp [P, e₀]
  have hP_norm : 1 < ‖P‖ := by
    let v : Fin 2 → ℂ := fun _ ↦ 1
    have hv_norm : ‖v‖ = 1 :=
      le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by simp [v])
        (by simp [v])
    have hPv_norm : ‖P v‖ = 2 := by
      have hPv0 : P v 0 = 2 := by simp [P, e₀, v]; norm_num
      have hPv1 : P v 1 = 0 := by simp [P, e₀]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
      · fin_cases i <;> simp [hPv0, hPv1]
      · simpa [hPv0] using norm_le_pi_norm (P v) 0
    have h2_le : 2 ≤ ‖P‖ := by simpa [hPv_norm, hv_norm] using le_opNorm P v
    linarith
  obtain ⟨hS, hcomm, hA, hcompl⟩ := two_smul_idem_mbekhta P hP_idem
  exact ⟨hP_idem, hP_norm, hS, hcomm, hA, hcompl⟩

/-- Sharpness counterexample for commutativity in Mbekhta's theorem on `Fin 2 → ℂ`. -/
theorem finTwo_noncommute_factorization_counterexample :
    let e₀ : Fin 2 → ℂ := Pi.single 0 1
    let P : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
      (proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).smulRight e₀
    let S : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
      (proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).smulRight (Pi.single 0 1) +
        (proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).smulRight (Pi.single 1 1)
    let A : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := S * P
    IsUnit S ∧ IsIdempotentElem P ∧ ¬ Commute S P ∧ A ^ 2 = 0 ∧ A ≠ 0 ∧
      A.range = A.ker ∧ ¬ A.range.IsTopCompl A.ker := by
  intro e₀ P S A
  have hSS : S * S = 1 := by ext v i; fin_cases i <;> simp [S]
  have hS : IsUnit S := ⟨⟨S, S, hSS, hSS⟩, rfl⟩
  have hP : IsIdempotentElem P := by rw [IsIdempotentElem]; ext v i; simp [P, e₀]
  have hA_apply : ∀ (v : Fin 2 → ℂ) (i : Fin 2), A v i = if i = 1 then v 0 else 0 := fun v i ↦ by
    change S (P v) i = if i = 1 then v 0 else 0
    fin_cases i <;> simp [S, P, e₀]
  have hA2 : A ^ 2 = 0 := by rw [sq]; ext v i; change A (A v) i = 0; simp [hA_apply]
  have hA_ne : A ≠ 0 := fun h0 ↦ by
    have h1 : A e₀ 1 = 1 := by simp [hA_apply, e₀]
    have h01 : A e₀ 1 = 0 := by simp [h0]
    norm_num [h1] at h01
  have hrange_ker : A.range = A.ker := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker, coe_coe]
    constructor
    · rintro ⟨v, rfl⟩
      exact congrArg (fun f : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) ↦ f v) hA2
    · intro hy
      refine ⟨fun i ↦ if i = 0 then y 1 else 0, ?_⟩
      ext i
      have hy0 : y 0 = 0 := by
        have h : A y 1 = 0 := by rw [hy]; rfl
        simpa [hA_apply] using h
      fin_cases i <;> simp [hA_apply, hy0]
  have hnot_compl : ¬ A.range.IsTopCompl A.ker := fun hcompl ↦ by
    have he₁_mem : Pi.single (1 : Fin 2) (1 : ℂ) ∈ A.range ⊓ A.ker := by
      have hmem : Pi.single (1 : Fin 2) (1 : ℂ) ∈ A.range :=
        ⟨e₀, by ext i; fin_cases i <;> simp [hA_apply, e₀]⟩
      exact ⟨hmem, hrange_ker ▸ hmem⟩
    rw [hcompl.isCompl.disjoint.eq_bot, Submodule.mem_bot] at he₁_mem
    have h10 : (Pi.single (1 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) 1 = 0 := by rw [he₁_mem]; rfl
    simp at h10
  exact ⟨hS, hP, fun hcomm ↦ hnot_compl (isTopCompl_range_ker_of_eq_mul_of_commute hS hP hcomm rfl),
    hA2, hA_ne, hrange_ker, hnot_compl⟩

private lemma lpDiagonalCLM_pow_apply (d : lp (fun _ : ℕ ↦ ℂ) ⊤) (k : ℕ)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    ((d.diagonalCLM (p := 2) ^ k) x) n = d n ^ k * x n := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change (d.diagonalCLM ((d.diagonalCLM ^ k) x)) n = d n ^ (k + 1) * x n
    rw [lp.diagonalCLM_apply, ih, pow_succ', mul_assoc]

private lemma lpTwoDiag_unit_decay_props (d : lp (fun _ : ℕ ↦ ℂ) ⊤)
    (hd_norm : ∀ n : ℕ, ‖d n‖ = 1 - ((n : ℝ) + 2)⁻¹)
    (hd_le : ∀ n : ℕ, ‖d n‖ ≤ 1) :
    let T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := d.diagonalCLM
    T.IsAsymptoticallyRegular ∧
      (∀ x, Tendsto (fun k : ℕ ↦ (T ^ k) x) atTop (𝓝 0)) ∧
      (∀ k : ℕ, ‖T ^ k‖ = 1) ∧
      ¬ ∃ P, Tendsto (fun k : ℕ ↦ T ^ k) atTop (𝓝 P) := by
  intro T
  have hd_lt : ∀ n : ℕ, ‖d n‖ < 1 := fun n ↦ by
    rw [hd_norm n]
    have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    linarith
  have hd_lim : Tendsto (fun n : ℕ ↦ ‖d n‖) atTop (𝓝 1) := by
    simp_rw [hd_norm]
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  have hstrong : ∀ x, Tendsto (fun k : ℕ ↦ (T ^ k) x) atTop (𝓝 0) := by
    intro x
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hp2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have htoReal : (2 : ENNReal).toReal = 2 := by norm_num
    have hsumm : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by simpa [htoReal] using x.memℓp.summable hp2
    have htail_lim : Tendsto (fun N : ℕ ↦ ∑' n : ℕ, ‖x (n + N)‖ ^ 2) atTop (𝓝 0) := by
      have heq : (fun N : ℕ ↦ ∑' n : ℕ, ‖x (n + N)‖ ^ 2) =
          fun N : ℕ ↦ (∑' n : ℕ, ‖x n‖ ^ 2) - ∑ n ∈ Finset.range N, ‖x n‖ ^ 2 := funext fun N ↦
        eq_sub_of_add_eq' (hsumm.sum_add_tsum_nat_add N)
      rw [heq]
      have hconst : Tendsto (fun _ : ℕ ↦ ∑' n : ℕ, ‖x n‖ ^ 2) atTop
          (𝓝 (∑' n : ℕ, ‖x n‖ ^ 2)) := tendsto_const_nhds
      simpa only [sub_self] using hconst.sub hsumm.tendsto_sum_tsum_nat
    obtain ⟨N, hN⟩ :=
      (htail_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2 / 2))).exists
    have hhead_all : ∀ M : ℕ,
        Tendsto (fun k : ℕ ↦ ∑ n ∈ Finset.range M, ‖d n ^ k * x n‖ ^ 2) atTop (𝓝 0) := by
      intro M
      induction M with
      | zero => simp
      | succ m ih =>
        simp only [Finset.sum_range_succ]
        have hm_term : Tendsto (fun k : ℕ ↦ ‖d m ^ k * x m‖ ^ 2) atTop (𝓝 0) := by
          have hterm : (fun k : ℕ ↦ ‖d m ^ k * x m‖ ^ 2) =
              fun k : ℕ ↦ (‖d m‖ ^ 2) ^ k * ‖x m‖ ^ 2 := by
            ext k; rw [norm_mul, norm_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
          rw [hterm]
          have hlt1 : ‖d m‖ ^ 2 < 1 := by
            simpa using pow_lt_pow_left₀ (hd_lt m) (norm_nonneg _) (by norm_num : 2 ≠ 0)
          simpa only [zero_mul] using
            (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hlt1).mul tendsto_const_nhds
        simpa only [add_zero] using ih.add hm_term
    have hhead_lim := hhead_all N
    filter_upwards [hhead_lim.eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2 / 2))] with k hk
    rw [dist_zero_right]
    have hsq_eq : ‖(T ^ k) x‖ ^ 2 = ∑' n : ℕ, ‖d n ^ k * x n‖ ^ 2 := by
      simpa only [T, htoReal, Real.rpow_two, lpDiagonalCLM_pow_apply] using
        lp.norm_rpow_eq_tsum hp2 ((T ^ k) x)
    have hsumm_k : Summable (fun n : ℕ ↦ ‖d n ^ k * x n‖ ^ 2) := by
      simpa only [T, htoReal, Real.rpow_two, lpDiagonalCLM_pow_apply] using
        ((T ^ k) x).memℓp.summable hp2
    have hsplit : ‖(T ^ k) x‖ ^ 2 =
        (∑ n ∈ Finset.range N, ‖d n ^ k * x n‖ ^ 2) +
          ∑' n : ℕ, ‖d (n + N) ^ k * x (n + N)‖ ^ 2 := by
      rw [hsq_eq, ← hsumm_k.sum_add_tsum_nat_add N]
    have htail_le : ∑' n : ℕ, ‖d (n + N) ^ k * x (n + N)‖ ^ 2 ≤
        ∑' n : ℕ, ‖x (n + N)‖ ^ 2 := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_)
        ((summable_nat_add_iff N).mpr hsumm_k) ((summable_nat_add_iff N).mpr hsumm)
      rw [norm_mul, norm_pow, mul_pow]
      have hd_pow_le : (‖d (n + N)‖ ^ k) ^ 2 ≤ 1 :=
        pow_le_one₀ (pow_nonneg (norm_nonneg _) k) (pow_le_one₀ (norm_nonneg _) (hd_le _))
      simpa using mul_le_of_le_one_left (sq_nonneg _) hd_pow_le
    have hsq_lt : ‖(T ^ k) x‖ ^ 2 < ε ^ 2 := by linarith
    nlinarith [norm_nonneg ((T ^ k) x), hε]
  have hreg : T.IsAsymptoticallyRegular := fun x ↦ by
    have hshift := (tendsto_add_atTop_iff_nat 1).mpr (hstrong x)
    simpa only [sub_apply, sub_zero] using (hstrong x).sub hshift
  have hnorm : ∀ k : ℕ, ‖T ^ k‖ = 1 := fun k ↦ by
    have hT_le : ‖T‖ ≤ 1 := by
      rw [lp.norm_diagonalCLM]
      exact lp.norm_le_of_forall_le zero_le_one hd_le
    have hTk_le : ‖T ^ k‖ ≤ 1 := by
      rcases eq_or_ne k 0 with rfl | hk
      · refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
        simp
      · exact (norm_pow_le' T (Nat.pos_of_ne_zero hk)).trans (pow_le_one₀ (norm_nonneg _) hT_le)
    refine le_antisymm hTk_le (le_of_tendsto (by simpa only [one_pow] using hd_lim.pow k)
      (Eventually.of_forall fun n ↦ ?_))
    let e : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 n (1 : ℂ)
    have he_norm : ‖e‖ = 1 := by simp [e]
    have hTe_eq : (T ^ k) e = (d n ^ k) • e := by
      ext m
      rw [lpDiagonalCLM_pow_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hm : m = n
      · subst hm; simp [e]
      · simp [e, hm]
    have hTe_norm : ‖(T ^ k) e‖ = ‖d n‖ ^ k := by
      rw [hTe_eq, norm_smul, he_norm, mul_one, norm_pow]
    simpa [hTe_norm, he_norm, mul_one] using le_opNorm (T ^ k) e
  have hno_norm_lim : ¬ ∃ P, Tendsto (fun k : ℕ ↦ T ^ k) atTop (𝓝 P) := by
    rintro ⟨P, hP⟩
    have hP0 : P = 0 := ext fun x ↦
      tendsto_nhds_unique (((apply ℂ _ x).continuous.tendsto P).comp hP) (hstrong x)
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique (by simpa [hP0] using hP.norm) (by simp [hnorm])
    norm_num at h01
  exact ⟨hreg, hstrong, hnorm, hno_norm_lim⟩

/-- Concrete diagonal witness on `lp (fun _ : ℕ ↦ ℂ) 2`: `D₁ = diag(1 - 1/(n+2))` converges
strongly to `0` yet `(1 - D₁).range` is neither closed nor complemented by `(1 - D₁).ker`. -/
theorem lpTwo_diag_strong_limit_nonclosed_range_witness :
    ∃ D₁ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      D₁.IsAsymptoticallyRegular ∧
      (∀ x, Tendsto (fun k : ℕ ↦ (D₁ ^ k) x) atTop (𝓝 0)) ∧
      (∀ k : ℕ, ‖D₁ ^ k‖ = 1) ∧
      (¬ ∃ P, Tendsto (fun k : ℕ ↦ D₁ ^ k) atTop (𝓝 P)) ∧
      (1 - D₁).ker = ⊥ ∧
      ¬ IsClosed ((1 - D₁).range : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      ¬ (1 - D₁).range.IsTopCompl (1 - D₁).ker := by
  let w : ℕ → ℂ := fun n ↦ (1 - ((n : ℝ) + 2)⁻¹ : ℝ)
  have hw_pos : ∀ n : ℕ, 0 < 1 - ((n : ℝ) + 2)⁻¹ := fun n ↦ by
    have hinv : ((n : ℝ) + 2)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by positivity) (by linarith)
    linarith
  have hw_norm : ∀ n : ℕ, ‖w n‖ = 1 - ((n : ℝ) + 2)⁻¹ := fun n ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw_pos n)]
  have hw_le : ∀ n : ℕ, ‖w n‖ ≤ 1 := fun n ↦ by
    rw [hw_norm n]
    have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    linarith
  let d : lp (fun _ : ℕ ↦ ℂ) ⊤ := ⟨w, memℓp_infty ⟨1, Set.forall_mem_range.mpr hw_le⟩⟩
  let D₁ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := d.diagonalCLM
  obtain ⟨hreg, hstrong, hnorm, hno_norm_lim⟩ := lpTwoDiag_unit_decay_props d hw_norm hw_le
  have h1w : ∀ n : ℕ, 1 - w n = (((n : ℝ) + 2)⁻¹ : ℂ) := fun n ↦ by
    dsimp [w]; push_cast; ring
  have hker : (1 - D₁).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot, injective_iff_map_eq_zero]
    intro x hx
    ext n
    have hxn : (1 - w n) * x n = 0 := by
      have h' := congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z n) hx
      change x n - (d.diagonalCLM x) n = 0 at h'
      rw [lp.diagonalCLM_apply] at h'
      calc (1 - w n) * x n = x n - d n * x n := by change (1 - w n) * x n = x n - w n * x n; ring
        _ = 0 := h'
    rw [h1w n] at hxn
    have hc_ne : (((n : ℝ) + 2)⁻¹ : ℂ) ≠ 0 := by
      exact_mod_cast (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 2)).ne'
    exact (mul_eq_zero.mp hxn).resolve_left hc_ne
  have hy_memℓp : Memℓp (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℂ)) 2 := by
    refine (memℓp_gen_iff (by norm_num)).mpr ?_
    refine ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
      Nat.succ_injective).congr fun n ↦ ?_
    have htoReal : (2 : ENNReal).toReal = 2 := by norm_num
    rw [htoReal, Real.rpow_two]
    dsimp only [Function.comp_apply]
    rw [norm_inv, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    push_cast
    rw [inv_pow, one_div]
  let y : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n ↦ (((n : ℝ) + 1)⁻¹ : ℂ), hy_memℓp⟩
  have hy_not_mem : y ∉ (1 - D₁).range := by
    rintro ⟨x, hx⟩
    have hnorm_ge : ∀ n : ℕ, 1 ≤ ‖x n‖ := fun n ↦ by
      have hxn : (((n : ℝ) + 2)⁻¹ : ℂ) * x n = (((n : ℝ) + 1)⁻¹ : ℂ) := by
        have h' := congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z n) hx
        change x n - (d.diagonalCLM x) n = (((n : ℝ) + 1)⁻¹ : ℂ) at h'
        rw [lp.diagonalCLM_apply] at h'
        calc (((n : ℝ) + 2)⁻¹ : ℂ) * x n = (1 - w n) * x n := by rw [h1w n]
          _ = x n - d n * x n := by change (1 - w n) * x n = x n - w n * x n; ring
          _ = (((n : ℝ) + 1)⁻¹ : ℂ) := h'
      have hx_eq : x n = ((((n : ℝ) + 2) / ((n : ℝ) + 1) : ℝ) : ℂ) := by
        have h' := congrArg (fun z : ℂ ↦ (((n : ℝ) + 2 : ℝ) : ℂ) * z) hxn
        have h1 : (((n : ℝ) + 2 : ℝ) : ℂ) * (((n : ℝ) + 2)⁻¹ : ℂ) = 1 := by
          exact_mod_cast mul_inv_cancel₀ (by positivity : (n : ℝ) + 2 ≠ 0)
        calc x n = 1 * x n := (one_mul _).symm
          _ = (((n : ℝ) + 2 : ℝ) : ℂ) * ((((n : ℝ) + 2)⁻¹ : ℂ) * x n) := by rw [← mul_assoc, h1]
          _ = (((n : ℝ) + 2 : ℝ) : ℂ) * (((n : ℝ) + 1)⁻¹ : ℂ) := h'
          _ = ((((n : ℝ) + 2) / ((n : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
      rw [hx_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (one_le_div (by positivity)).mpr (by linarith)
    have hsumm : Summable fun n : ℕ ↦ ‖x n‖ ^ 2 := by
      simpa using x.memℓp.summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    obtain ⟨n, hn⟩ := (hsumm.tendsto_atTop_zero.eventually (gt_mem_nhds one_pos)).exists
    have hsq : 1 ≤ ‖x n‖ ^ 2 := by nlinarith [hnorm_ge n]
    linarith
  have hnot_compl : ¬ (1 - D₁).range.IsTopCompl (1 - D₁).ker := fun hcompl ↦ by
    have hsup := hcompl.isCompl.sup_eq_top
    rw [hker, sup_bot_eq] at hsup
    exact hy_not_mem (hsup ▸ Submodule.mem_top)
  have hnot_closed : ¬ IsClosed ((1 - D₁).range : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := fun hclosed ↦
    hnot_compl (isTopCompl_one_sub_range_ker_of_tendsto_pow D₁ hclosed fun x ↦ ⟨0, hstrong x⟩).1
  exact ⟨D₁, hreg, hstrong, hnorm, hno_norm_lim, hker, hnot_closed, hnot_compl⟩

/-- Asymptotically regular closed-range non-uniform witness on `lp (fun _ : ℕ ↦ ℂ) 2`:
`D₂ = diag(-1 + 1/(n+2))` has invertible `1 - D₂` and `(D₂ ^ k) x → 0` strongly, yet
`‖D₂ ^ k‖ = 1` for every `k`. -/
theorem lpTwo_diag_asymptoticallyRegular_nonnorm_witness :
    ∃ D₂ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      IsUnit (1 - D₂) ∧
      IsClosed ((1 - D₂).range : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      (1 - D₂).range.IsTopCompl (1 - D₂).ker ∧
      D₂.IsAsymptoticallyRegular ∧
      (∀ x, Tendsto (fun k : ℕ ↦ (D₂ ^ k) x) atTop (𝓝 0)) ∧
      (∀ k : ℕ, ‖D₂ ^ k‖ = 1) ∧
      ¬ ∃ P, Tendsto (fun k : ℕ ↦ D₂ ^ k) atTop (𝓝 P) := by
  let w : ℕ → ℂ := fun n ↦ (-1 + ((n : ℝ) + 2)⁻¹ : ℝ)
  have hw_pos : ∀ n : ℕ, 0 < 1 - ((n : ℝ) + 2)⁻¹ := fun n ↦ by
    have hinv : ((n : ℝ) + 2)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by positivity) (by linarith)
    linarith
  have hw_norm : ∀ n : ℕ, ‖w n‖ = 1 - ((n : ℝ) + 2)⁻¹ := fun n ↦ by
    have heq : w n = ((-(1 - ((n : ℝ) + 2)⁻¹) : ℝ) : ℂ) := by dsimp [w]; push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (hw_pos n)]
  have hw_le : ∀ n : ℕ, ‖w n‖ ≤ 1 := fun n ↦ by
    rw [hw_norm n]
    have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    linarith
  let d : lp (fun _ : ℕ ↦ ℂ) ⊤ := ⟨w, memℓp_infty ⟨1, Set.forall_mem_range.mpr hw_le⟩⟩
  let D₂ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := d.diagonalCLM
  obtain ⟨hreg, hstrong, hnorm, hno_norm_lim⟩ := lpTwoDiag_unit_decay_props d hw_norm hw_le
  let v : ℕ → ℂ := fun n ↦ (((2 - ((n : ℝ) + 2)⁻¹ : ℝ)⁻¹ : ℝ) : ℂ)
  have hv_le : ∀ n : ℕ, ‖v n‖ ≤ 1 := fun n ↦ by
    have hge1 : 1 ≤ 2 - ((n : ℝ) + 2)⁻¹ := by
      have hinv : ((n : ℝ) + 2)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by positivity) (by linarith)
      linarith
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ hge1
  let r : lp (fun _ : ℕ ↦ ℂ) ⊤ := ⟨v, memℓp_infty ⟨1, Set.forall_mem_range.mpr hv_le⟩⟩
  let R₂ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := r.diagonalCLM
  have hmul_eq : ∀ n : ℕ, (1 - w n) * v n = 1 := fun n ↦ by
    have hinv : ((n : ℝ) + 2)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by positivity) (by linarith)
    have h1w : 1 - w n = ((2 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) := by dsimp [w]; push_cast; ring
    rw [h1w]
    dsimp [v]
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith)]
    rfl
  have hunit : IsUnit (1 - D₂) := by
    refine ⟨⟨1 - D₂, R₂, ?_, ?_⟩, rfl⟩
    · ext x n
      change (R₂ x) n - (D₂ (R₂ x)) n = x n
      simp only [D₂, R₂, lp.diagonalCLM_apply]
      change v n * x n - w n * (v n * x n) = x n
      calc v n * x n - w n * (v n * x n) = ((1 - w n) * v n) * x n := by ring
        _ = 1 * x n := by rw [hmul_eq n]
        _ = x n := one_mul _
    · ext x n
      change (R₂ ((1 - D₂) x)) n = x n
      simp only [R₂, lp.diagonalCLM_apply]
      change v n * (x n - (D₂ x) n) = x n
      simp only [D₂, lp.diagonalCLM_apply]
      change v n * (x n - w n * x n) = x n
      calc v n * (x n - w n * x n) = ((1 - w n) * v n) * x n := by ring
        _ = 1 * x n := by rw [hmul_eq n]
        _ = x n := one_mul _
  obtain ⟨u, hu⟩ := hunit
  let E := lp (fun _ : ℕ ↦ ℂ) 2
  have hrange_top : (1 - D₂).range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨(↑(u⁻¹) : E →L[ℂ] E) y, ?_⟩
    rw [← hu]
    change ((u : E →L[ℂ] E) * (↑(u⁻¹) : E →L[ℂ] E)) y = y
    simp
  have hker_bot : (1 - D₂).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot, injective_iff_map_eq_zero]
    intro x hx
    have hx' : (u : E →L[ℂ] E) x = 0 := by simpa [hu] using hx
    have h := congrArg (↑(u⁻¹) : E →L[ℂ] E) hx'
    change ((↑(u⁻¹) : E →L[ℂ] E) * (u : E →L[ℂ] E)) x = (↑(u⁻¹) : E →L[ℂ] E) 0 at h
    simpa using h
  have hclosed : IsClosed ((1 - D₂).range : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
    rw [hrange_top]; exact isClosed_univ
  have hcompl : (1 - D₂).range.IsTopCompl (1 - D₂).ker :=
    Submodule.IsCompl.isTopCompl_of_isClosed (by rw [hrange_top, hker_bot]; exact isCompl_top_bot)
      hclosed (1 - D₂).isClosed_ker
  exact ⟨D₂, ⟨u, hu⟩, hclosed, hcompl, hreg, hstrong, hnorm, hno_norm_lim⟩

end Witnesses

end ContinuousLinearMap
