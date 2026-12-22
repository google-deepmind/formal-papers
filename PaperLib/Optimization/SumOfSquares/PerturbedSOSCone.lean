module

public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import PaperLib.Optimization.SumOfSquares.SOSConvex
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finsupp.Encodable
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.Eval.OneSided
import TauCeti.Analysis.Polynomial.RealRoots.Quadratic

/-!
# Closedness of the Bounded-Degree SOS Cone and Perturbed SOS Separation Helpers

This module provides the finite-dimensional closedness of the bounded-degree multivariate
sum-of-squares cone `IsBoundedDegreeSOS d` and reusable Hahn–Banach separation, Cauchy–Schwarz,
AM–GM monomial domination, and diagonal cluster-point functional extraction tools for perturbed SOS
approximations (`Optimization.SumOfSquares`).

## Main declarations

- `Optimization.SumOfSquares.convex_setOf_isBoundedDegreeSOS_coeff`,
  `Optimization.SumOfSquares.isClosed_setOf_isBoundedDegreeSOS_coeff`,
  `Optimization.SumOfSquares.isClosed_image_basisRestrictTotalDegree_equivFun_isBoundedDegreeSOS`.
- `Optimization.SumOfSquares.isBoundedDegreeSOS_dyadic_am_gm`,
  `Optimization.SumOfSquares.am_gm_monomial_bound`,
  `Optimization.SumOfSquares.isBoundedDegreeSOS_univariate_eval`,
  `Optimization.SumOfSquares.isBoundedDegreeSOS_power_domination`,
  `Optimization.SumOfSquares.cauchy_schwarz_riesz_sq`,
  `Optimization.SumOfSquares.cauchy_schwarz_riesz_sq_all`,
  `Optimization.SumOfSquares.abs_riesz_le_one_add_sq`,
  `Optimization.SumOfSquares.exists_separating_linearMap`,
  `Optimization.SumOfSquares.linearMap_pos_one_of_sos`,
  `Optimization.SumOfSquares.linearMap_cluster_of_bounded`,
  `Optimization.SumOfSquares.logConvex_bounded_first_le_zero`.

## References

* Masakazu Muramatsu, Hayato Waki, Levent Tuncel, *A Perturbed Sums of Squares Theorem for
  Polynomial Optimization and its Applications*, arXiv:1304.0065 (2013) (source licensed under
  CC BY 3.0).
-/

@[expose] public section

open Filter MvPolynomial Set Topology
open scoped Matrix

namespace Optimization.SumOfSquares

/-! ### Closedness of the bounded-degree SOS cone -/

section Closedness

private lemma totalDegree_sum_boundedDegreeIndex_le' {σ : Type*} [Fintype σ] {m : ℕ}
    (c : BoundedDegreeIndex σ m → ℝ) :
    (∑ α : BoundedDegreeIndex σ m, C (c α) * monomial α.val (1 : ℝ)).totalDegree ≤ m :=
  MvPolynomial.totalDegree_finsetSum_le fun α _ ↦
    (totalDegree_mul _ _).trans <| by
      rw [totalDegree_C, zero_add]
      exact (totalDegree_monomial_le α.val 1).trans α.property

private lemma exists_grid_eval_ne_zero {σ : Type*} {d : ℕ} :
    ∀ (s : Finset σ) (h : MvPolynomial σ ℝ),
      (∀ i, i ∉ s → ∀ α ∈ h.support, α i = 0) → h.totalDegree ≤ d → h ≠ 0 →
        ∃ x : σ → Fin (d + 1), eval (fun i ↦ ((x i : ℕ) : ℝ)) h ≠ 0 := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro h hvars _ hne
    have hsub : h.support ⊆ {0} := by
      intro α hα
      rw [Finset.mem_singleton]
      ext i
      exact hvars i (Finset.notMem_empty i) α hα
    have hC : h = C (h.coeff 0) := by
      calc h = ∑ α ∈ h.support, monomial α (h.coeff α) := h.as_sum
        _ = ∑ α ∈ ({0} : Finset (σ →₀ ℕ)), monomial α (h.coeff α) :=
            Finset.sum_subset hsub fun α _ hα ↦ by rw [notMem_support_iff.mp hα, monomial_zero]
        _ = C (h.coeff 0) := by simp
    refine ⟨fun _ ↦ 0, ?_⟩
    rw [hC, eval_C]
    intro hc0
    exact hne (by rw [hC, hc0, map_zero])
  | insert a s ha ih =>
    intro h hvars hdeg hne
    let p : ℕ → MvPolynomial σ ℝ := fun k ↦
      ∑ α ∈ h.support.filter (fun α ↦ α a = k), monomial (α.erase a) (h.coeff α)
    have hp_eq : h = ∑ k ∈ Finset.range (d + 1), p k * X a ^ k := by
      calc h = ∑ α ∈ h.support, monomial α (h.coeff α) := h.as_sum
        _ = ∑ k ∈ Finset.range (d + 1),
              ∑ α ∈ h.support.filter (fun α ↦ α a = k), monomial α (h.coeff α) := by
            refine (Finset.sum_fiberwise_of_maps_to (fun α hα ↦ ?_) _).symm
            rw [Finset.mem_range, Nat.lt_succ_iff]
            by_cases h0 : α a = 0
            · rw [h0]; exact Nat.zero_le d
            · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finsupp.mem_support_iff.mpr h0)).trans ((le_totalDegree hα).trans hdeg)
        _ = ∑ k ∈ Finset.range (d + 1), p k * X a ^ k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp only [p]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun α hα ↦ ?_
            have hαk : α a = k := (Finset.mem_filter.mp hα).2
            rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
            have hexp : α = α.erase a + Finsupp.single a k := by
              ext j
              by_cases hja : j = a
              · subst hja; simp [hαk]
              · simp [hja]
            rw [← hexp]
    obtain ⟨k₀, hk₀_mem, hk₀_ne⟩ : ∃ k₀ ∈ Finset.range (d + 1), p k₀ ≠ 0 := by
      by_contra! hall
      exact hne (by rw [hp_eq]; exact Finset.sum_eq_zero fun k hk ↦ by simp [hall k hk])
    have hp_vars : ∀ k, ∀ i, i ∉ s → ∀ β ∈ (p k).support, β i = 0 := by
      intro k i his β hβ
      have hcoeff_ne : (p k).coeff β ≠ 0 := mem_support_iff.mp hβ
      dsimp only [p] at hcoeff_ne
      rw [coeff_sum] at hcoeff_ne
      obtain ⟨α, hαf, hα_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_ne
      rw [coeff_monomial] at hα_ne
      split_ifs at hα_ne with hαβ
      · subst hαβ
        by_cases hia : i = a
        · subst hia; simp
        · rw [Finsupp.erase_ne hia]
          exact hvars i (by simp [Finset.mem_insert, hia, his]) α
            (Finset.mem_filter.mp hαf).1
      · exact absurd rfl hα_ne
    have hp_deg : ∀ k, (p k).totalDegree ≤ d := fun k ↦
      MvPolynomial.totalDegree_finsetSum_le fun α hα ↦
        (totalDegree_monomial_le _ _).trans <| by
          have hle : (α.erase a).degree ≤ α.degree := by
            simp only [Finsupp.degree]
            calc (α.erase a).sum (fun _ e ↦ e)
                = ∑ j ∈ (α.erase a).support, α j :=
                  Finset.sum_congr rfl fun j hj ↦ by
                    have hja : j ≠ a := fun hja ↦ by
                      subst hja
                      simp [Finsupp.mem_support_iff] at hj
                    simp [hja]
              _ ≤ ∑ j ∈ α.support, α j := Finset.sum_le_sum_of_subset fun j hj ↦ by
                  by_cases hja : j = a
                  · subst hja; simp [Finsupp.mem_support_iff] at hj
                  · simpa [Finsupp.mem_support_iff, hja] using hj
              _ = α.degree := rfl
          exact hle.trans ((le_totalDegree (Finset.mem_filter.mp hα).1).trans hdeg)
    obtain ⟨x, hx⟩ := ih (p k₀) (hp_vars k₀) (hp_deg k₀) hk₀_ne
    let P : Polynomial ℝ := ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (eval (fun i ↦ ((x i : ℕ) : ℝ)) (p k)) * Polynomial.X ^ k
    have hP_coeff : P.coeff k₀ = eval (fun i ↦ ((x i : ℕ) : ℝ)) (p k₀) := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single k₀
        (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hb)
        (fun habs ↦ absurd hk₀_mem habs), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hP_ne : P ≠ 0 := fun h0 ↦ hx (by rw [← hP_coeff, h0, Polynomial.coeff_zero])
    have hP_deg : P.natDegree ≤ d := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le d, fun k hk ↦ ?_⟩
      exact (Polynomial.natDegree_C_mul_X_pow_le _ k).trans
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hex_t : ∃ t : Fin (d + 1), P.eval ((t : ℕ) : ℝ) ≠ 0 := by
      by_contra! hall
      let S : Finset ℝ := Finset.univ.map ⟨fun t : Fin (d + 1) ↦ ((t : ℕ) : ℝ),
        fun t₁ t₂ h ↦ Fin.ext (Nat.cast_injective h)⟩
      have hsub : S ⊆ P.roots.toFinset := by
        intro r hr
        obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hr
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
        exact hall t
      have hcard : S.card = d + 1 := by simp [S]
      have hle : S.card ≤ d :=
        (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
          (P.card_roots'.trans hP_deg))
      omega
    obtain ⟨t, ht⟩ := hex_t
    refine ⟨Function.update x a t, ?_⟩
    have hev_eq : eval (fun i ↦ ((Function.update x a t i : ℕ) : ℝ)) h =
        P.eval ((t : ℕ) : ℝ) := by
      rw [hp_eq, map_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_pow, eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Function.update_self]
      congr 1
      rw [eval_eq, eval_eq]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      congr 1
      refine Finsupp.prod_congr fun i hi ↦ ?_
      have hia : i ≠ a := fun hia ↦ by
        have h0 := hp_vars k a ha β hβ
        exact Finsupp.mem_support_iff.mp (hia ▸ hi) h0
      rw [Function.update_of_ne hia]
    rwa [hev_eq]

private lemma exists_posDef_momentMatrix (σ : Type*) [Finite σ] (d : ℕ) :
    ∃ Λ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ, (momentMatrix d Λ).PosDef := by
  cases nonempty_fintype σ
  let : Fintype (σ → Fin (d + 1)) := Fintype.ofFinite _
  let Λ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ :=
    ∑ x : σ → Fin (d + 1), (aeval (fun i : σ ↦ ((x i : ℕ) : ℝ))).toLinearMap
  refine ⟨Λ, Matrix.PosDef.of_dotProduct_mulVec_pos (momentMatrix_isHermitian d Λ) fun c hc ↦ ?_⟩
  rw [star_trivial, dotProduct_momentMatrix_mulVec]
  let h : MvPolynomial σ ℝ := ∑ α : BoundedDegreeIndex σ d, C (c α) * monomial α.val 1
  have hh_ne : h ≠ 0 := by
    obtain ⟨α, hα⟩ := Function.ne_iff.mp hc
    intro h0
    have hcα : h.coeff α.val = c α := by
      simp only [h, coeff_sum, coeff_C_mul]
      rw [Finset.sum_eq_single α]
      · classical
        simp [coeff_monomial]
      · intro β _ hβα
        have hne : α.val ≠ β.val := fun h' ↦ hβα (Subtype.ext h'.symm)
        classical
        simp [coeff_monomial, hne]
      · intro habs; exact absurd (Finset.mem_univ α) habs
    rw [h0] at hcα
    simp only [AddMonoidAlgebra.coeff_zero] at hcα
    exact hα hcα.symm
  have hh_deg : h.totalDegree ≤ d := totalDegree_sum_boundedDegreeIndex_le' c
  obtain ⟨x₀, hx₀⟩ := exists_grid_eval_ne_zero Finset.univ h
    (fun i hi ↦ absurd (Finset.mem_univ i) hi) hh_deg hh_ne
  change 0 < Λ (h ^ 2)
  simp only [Λ, LinearMap.sum_apply, AlgHom.toLinearMap_apply, aeval_eq_eval, map_pow]
  exact Finset.sum_pos' (fun x _ ↦ sq_nonneg _) ⟨x₀, Finset.mem_univ x₀, sq_pos_of_ne_zero hx₀⟩

/-- The coefficient cone of bounded-degree sums of squares in `BoundedDegreeIndex σ (2 * d) → ℝ`
is convex. -/
theorem convex_setOf_isBoundedDegreeSOS_coeff (σ : Type*) [Finite σ] (d : ℕ) :
    Convex ℝ {c : BoundedDegreeIndex σ (2 * d) → ℝ |
      IsBoundedDegreeSOS d
        (((MvPolynomial.basisRestrictTotalDegree σ ℝ (2 * d)).equivFun.symm c :
          MvPolynomial.restrictTotalDegree σ ℝ (2 * d)) : MvPolynomial σ ℝ)} := by
  intro c₁ hc₁ c₂ hc₂ a b ha hb _
  simp only [Set.mem_ofPred_eq, map_add, map_smul, Submodule.coe_add,
    Submodule.coe_smul_of_tower] at hc₁ hc₂ ⊢
  exact (hc₁.smul ha).add (hc₂.smul hb)

/-- **Closedness of the Bounded-Degree SOS Cone**: in the finite-dimensional coefficient space
`BoundedDegreeIndex σ (2 * d) → ℝ`, the cone of bounded-degree sums of squares of half-degree at
most `d` is closed. -/
theorem isClosed_setOf_isBoundedDegreeSOS_coeff (σ : Type*) [Finite σ] (d : ℕ) :
    IsClosed {c : BoundedDegreeIndex σ (2 * d) → ℝ |
      IsBoundedDegreeSOS d
        (((MvPolynomial.basisRestrictTotalDegree σ ℝ (2 * d)).equivFun.symm c :
          MvPolynomial.restrictTotalDegree σ ℝ (2 * d)) : MvPolynomial σ ℝ)} := by
  have : Fintype σ := Fintype.ofFinite σ
  let e := (MvPolynomial.basisRestrictTotalDegree σ ℝ (2 * d)).equivFun
  let E := Matrix.SymmFrobenius (BoundedDegreeIndex σ d)
  let V := BoundedDegreeIndex σ (2 * d) → ℝ
  let φ : E →ₗ[ℝ] V :=
    { toFun Q α := (gramPoly Q.toMatrix).coeff α.val
      map_add' Q₁ Q₂ := by ext α; simp; rfl
      map_smul' r Q := by ext α; simp; rfl }
  have hset_eq : {c : V |
      IsBoundedDegreeSOS d
        ((e.symm c : MvPolynomial.restrictTotalDegree σ ℝ (2 * d)) : MvPolynomial σ ℝ)} =
      φ '' (ProperCone.psdCone (BoundedDegreeIndex σ d) : Set E) := by
    ext c
    simp only [Set.mem_ofPred_eq, isBoundedDegreeSOS_iff_exists_mem_psdCone, Set.mem_image]
    refine ⟨fun ⟨Q, hQ, hgram⟩ ↦ ⟨Q, hQ, ?_⟩, fun ⟨Q, hQ, hφ⟩ ↦ ⟨Q, hQ, ?_⟩⟩
    · ext α
      change (gramPoly Q.toMatrix).coeff α.val = c α
      rw [hgram, MvPolynomial.coeff_basisRestrictTotalDegree_equivFun_symm]
    · have h1 : c = e ⟨gramPoly Q.toMatrix,
          (MvPolynomial.mem_restrictTotalDegree σ (2 * d) _).mpr
            (gramPoly_totalDegree_le Q.toMatrix)⟩ := by
        ext α
        simpa [φ, e, Module.Basis.equivFun_apply, MvPolynomial.basisRestrictTotalDegree_repr_apply]
          using (congrFun hφ α).symm
      exact congrArg Subtype.val (e.symm_apply_eq.mpr h1).symm
  rw [hset_eq]
  obtain ⟨Λ, hΛ_pos⟩ := exists_posDef_momentMatrix σ d
  let M : E := Matrix.SymmFrobenius.ofIsSymm (momentMatrix d Λ) (momentMatrix_isSymm d Λ)
  have hM_int : M ∈ interior (ProperCone.psdCone (BoundedDegreeIndex σ d) : Set E) := by
    rw [ProperCone.mem_interior_psdCone_iff, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
    exact hΛ_pos
  obtain ⟨δ, hδ_pos, hcoerc⟩ := ProperCone.exists_pos_mul_norm_le_inner_of_forall_innerDual_pos
    (ProperCone.mem_interior_iff_forall_innerDual_pos.mp hM_int)
  rw [ProperCone.innerDual_psdCone] at hcoerc
  let Λ_vec : V →ₗ[ℝ] ℝ :=
    Λ.comp ((MvPolynomial.restrictTotalDegree σ ℝ (2 * d)).subtype.comp e.symm.toLinearMap)
  have hΛ_φ : ∀ Q : E, Λ_vec (φ Q) = inner ℝ M Q := fun Q ↦ by
    let p : MvPolynomial.restrictTotalDegree σ ℝ (2 * d) :=
      ⟨gramPoly Q.toMatrix, (MvPolynomial.mem_restrictTotalDegree σ (2 * d) _).mpr
        (gramPoly_totalDegree_le Q.toMatrix)⟩
    have hφ_eq : φ Q = e p := by
      ext α
      simp [φ, e, p, Module.Basis.equivFun_apply, MvPolynomial.basisRestrictTotalDegree_repr_apply]
    have hpoly : ((e.symm (φ Q) : MvPolynomial.restrictTotalDegree σ ℝ (2 * d)) :
        MvPolynomial σ ℝ) = gramPoly Q.toMatrix := by
      rw [hφ_eq, LinearEquiv.symm_apply_apply]
    change Λ ((e.symm (φ Q) : MvPolynomial.restrictTotalDegree σ ℝ (2 * d)) : MvPolynomial σ ℝ) =
      inner ℝ M Q
    rw [hpoly, real_inner_comm, rieszLinearMap_gramPoly_eq_inner_momentMatrix]
  refine IsSeqClosed.isClosed fun u c hu huc ↦ ?_
  choose Q hQ_mem hQ_eq using hu
  have hΛ_tendsto : Tendsto (fun k ↦ Λ_vec (u k)) atTop (𝓝 (Λ_vec c)) :=
    (Λ_vec.continuous_of_finiteDimensional.tendsto c).comp huc
  have hev : ∀ᶠ k in atTop, Λ_vec (u k) < Λ_vec c + 1 :=
    hΛ_tendsto.eventually (gt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let R : ℝ := (|Λ_vec c| + 1) / δ
  have hbound : ∀ j : ℕ, Q (j + N) ∈ Metric.closedBall (0 : E) R := fun j ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : δ * ‖Q (j + N)‖ ≤ Λ_vec (u (j + N)) := by
      rw [← hQ_eq (j + N), hΛ_φ]
      exact hcoerc (Q (j + N)) (hQ_mem (j + N))
    have h2 : Λ_vec (u (j + N)) ≤ |Λ_vec c| + 1 :=
      (hN (j + N) (by omega)).le.trans (by linarith [le_abs_self (Λ_vec c)])
    exact (le_div_iff₀' hδ_pos).mpr (h1.trans h2)
  obtain ⟨Q₀, -, ψ, hψ_mono, hQ₀_lim⟩ :=
    (isCompact_closedBall (0 : E) R).tendsto_subseq hbound
  have hQ₀_cone : Q₀ ∈ ProperCone.psdCone (BoundedDegreeIndex σ d) :=
    (ProperCone.psdCone (BoundedDegreeIndex σ d)).isClosed.mem_of_tendsto hQ₀_lim
      (Eventually.of_forall fun j ↦ hQ_mem (ψ j + N))
  have hφ_lim : Tendsto (fun j ↦ φ (Q (ψ j + N))) atTop (𝓝 (φ Q₀)) :=
    (φ.continuous_of_finiteDimensional.tendsto Q₀).comp hQ₀_lim
  have hshift : Tendsto (fun j ↦ ψ j + N) atTop atTop :=
    (tendsto_add_atTop_nat N).comp hψ_mono.tendsto_atTop
  have hu_sub : Tendsto (fun j ↦ u (ψ j + N)) atTop (𝓝 c) := huc.comp hshift
  have hφ_eq : φ Q₀ = c := tendsto_nhds_unique (by simpa only [hQ_eq] using hφ_lim) hu_sub
  exact ⟨Q₀, hQ₀_cone, hφ_eq⟩

/-- The image of `{p : MvPolynomial.restrictTotalDegree σ ℝ (2 * d) | IsBoundedDegreeSOS d p.val}`
under `(MvPolynomial.basisRestrictTotalDegree σ ℝ (2 * d)).equivFun` is closed in
`BoundedDegreeIndex σ (2 * d) → ℝ`. -/
theorem isClosed_image_basisRestrictTotalDegree_equivFun_isBoundedDegreeSOS
    (σ : Type*) [Finite σ] (d : ℕ) :
    IsClosed ((MvPolynomial.basisRestrictTotalDegree σ ℝ (2 * d)).equivFun ''
      {p : MvPolynomial.restrictTotalDegree σ ℝ (2 * d) | IsBoundedDegreeSOS d p.val}) := by
  have heq : (MvPolynomial.basisRestrictTotalDegree σ ℝ (2 * d)).equivFun ''
      {p : MvPolynomial.restrictTotalDegree σ ℝ (2 * d) | IsBoundedDegreeSOS d p.val} =
      {c : BoundedDegreeIndex σ (2 * d) → ℝ |
        IsBoundedDegreeSOS d
          (((MvPolynomial.basisRestrictTotalDegree σ ℝ (2 * d)).equivFun.symm c :
            MvPolynomial.restrictTotalDegree σ ℝ (2 * d)) : MvPolynomial σ ℝ)} := by
    ext c
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨p, hp, hpc⟩ ↦ by rwa [← hpc, LinearEquiv.symm_apply_apply],
      fun hc ↦ ⟨(MvPolynomial.basisRestrictTotalDegree σ ℝ (2 * d)).equivFun.symm c, hc,
        LinearEquiv.apply_symm_apply _ _⟩⟩
  rw [heq]
  exact isClosed_setOf_isBoundedDegreeSOS_coeff σ d

end Closedness

/-! ### Hahn–Banach separation, Cauchy–Schwarz, AM–GM, and cluster-point functional helpers -/

section SeparationAndCluster

private lemma isSumSq_dyadic_am_gm {σ : Type*} :
    ∀ (k : ℕ) (z : Fin (2 ^ k) → MvPolynomial σ ℝ),
      IsSumSq (∑ j : Fin (2 ^ k), z j ^ (2 * 2 ^ k) -
        ((2 ^ k : ℕ) : MvPolynomial σ ℝ) * ∏ j : Fin (2 ^ k), z j ^ 2)
  | 0, z => by
    have hz : ∑ j : Fin (2 ^ 0), z j ^ (2 * 2 ^ 0) -
        ((2 ^ 0 : ℕ) : MvPolynomial σ ℝ) * ∏ j : Fin (2 ^ 0), z j ^ 2 = 0 := by
      simp
    rw [hz]
    exact IsSumSq.zero
  | k + 1, z => by
    let g := finCongr (by ring : 2 ^ k + 2 ^ k = 2 ^ (k + 1))
    have he_sum : ∀ f : Fin (2 ^ (k + 1)) → MvPolynomial σ ℝ,
        ∑ j : Fin (2 ^ (k + 1)), f j =
          ∑ j : Fin (2 ^ k), f (g (Fin.castAdd _ j)) +
          ∑ j : Fin (2 ^ k), f (g (Fin.natAdd _ j)) := fun f ↦ by
      rw [← g.sum_comp, Fin.sum_univ_add]
    have he_prod : ∀ f : Fin (2 ^ (k + 1)) → MvPolynomial σ ℝ,
        ∏ j : Fin (2 ^ (k + 1)), f j =
          (∏ j : Fin (2 ^ k), f (g (Fin.castAdd _ j))) *
          (∏ j : Fin (2 ^ k), f (g (Fin.natAdd _ j))) := fun f ↦ by
      rw [← g.prod_comp, Fin.prod_univ_add]
    let u : Fin (2 ^ k) → MvPolynomial σ ℝ := fun j ↦ z (g (Fin.castAdd _ j))
    let v : Fin (2 ^ k) → MvPolynomial σ ℝ := fun j ↦ z (g (Fin.natAdd _ j))
    let A := ∏ j : Fin (2 ^ k), u j ^ 2
    let B := ∏ j : Fin (2 ^ k), v j ^ 2
    have ih1 := isSumSq_dyadic_am_gm k (fun j ↦ u j ^ 2)
    have ih2 := isSumSq_dyadic_am_gm k (fun j ↦ v j ^ 2)
    have hpow_eq : ∀ w : MvPolynomial σ ℝ, (w ^ 2) ^ (2 * 2 ^ k) = w ^ (2 * 2 ^ (k + 1)) :=
      fun w ↦ by rw [← pow_mul]; congr 1; ring
    have hprod_sq : ∀ (w : Fin (2 ^ k) → MvPolynomial σ ℝ),
        ∏ j : Fin (2 ^ k), (w j ^ 2) ^ 2 = (∏ j : Fin (2 ^ k), w j ^ 2) ^ 2 := fun w ↦ by
      rw [Finset.prod_pow]
    have hsum1 : ∑ j : Fin (2 ^ k), (u j ^ 2) ^ (2 * 2 ^ k) -
        ((2 ^ k : ℕ) : MvPolynomial σ ℝ) * A ^ 2 =
        ∑ j : Fin (2 ^ k), u j ^ (2 * 2 ^ (k + 1)) -
        ((2 ^ k : ℕ) : MvPolynomial σ ℝ) * A ^ 2 := by
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ hpow_eq (u j)
    have hsum2 : ∑ j : Fin (2 ^ k), (v j ^ 2) ^ (2 * 2 ^ k) -
        ((2 ^ k : ℕ) : MvPolynomial σ ℝ) * B ^ 2 =
        ∑ j : Fin (2 ^ k), v j ^ (2 * 2 ^ (k + 1)) -
        ((2 ^ k : ℕ) : MvPolynomial σ ℝ) * B ^ 2 := by
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ hpow_eq (v j)
    have hs1 : IsSumSq (∑ j : Fin (2 ^ k), u j ^ (2 * 2 ^ (k + 1)) -
        ((2 ^ k : ℕ) : MvPolynomial σ ℝ) * A ^ 2) := by
      rw [← hsum1, show A ^ 2 = ∏ j : Fin (2 ^ k), (u j ^ 2) ^ 2 from (hprod_sq u).symm]
      exact ih1
    have hs2 : IsSumSq (∑ j : Fin (2 ^ k), v j ^ (2 * 2 ^ (k + 1)) -
        ((2 ^ k : ℕ) : MvPolynomial σ ℝ) * B ^ 2) := by
      rw [← hsum2, show B ^ 2 = ∏ j : Fin (2 ^ k), (v j ^ 2) ^ 2 from (hprod_sq v).symm]
      exact ih2
    have hsq : IsSumSq (((2 ^ k : ℕ) : MvPolynomial σ ℝ) * (A - B) ^ 2) := by
      rw [← C_eq_natCast, show C ((2 ^ k : ℕ) : ℝ) = C (Real.sqrt ((2 ^ k : ℕ) : ℝ)) ^ 2 by
        rw [← map_pow, Real.sq_sqrt (Nat.cast_nonneg _)]]
      exact (IsSquare.sq _).isSumSq.mul (IsSquare.sq _).isSumSq
    have hid : ∑ j : Fin (2 ^ (k + 1)), z j ^ (2 * 2 ^ (k + 1)) -
        ((2 ^ (k + 1) : ℕ) : MvPolynomial σ ℝ) * ∏ j : Fin (2 ^ (k + 1)), z j ^ 2 =
        (∑ j : Fin (2 ^ k), u j ^ (2 * 2 ^ (k + 1)) - ((2 ^ k : ℕ) : MvPolynomial σ ℝ) * A ^ 2) +
        (∑ j : Fin (2 ^ k), v j ^ (2 * 2 ^ (k + 1)) - ((2 ^ k : ℕ) : MvPolynomial σ ℝ) * B ^ 2) +
        ((2 ^ k : ℕ) : MvPolynomial σ ℝ) * (A - B) ^ 2 := by
      rw [he_sum, he_prod]
      change (∑ j : Fin (2 ^ k), u j ^ (2 * 2 ^ (k + 1)) +
          ∑ j : Fin (2 ^ k), v j ^ (2 * 2 ^ (k + 1))) -
          ((2 ^ (k + 1) : ℕ) : MvPolynomial σ ℝ) * (A * B) = _
      have hcast : ((2 ^ (k + 1) : ℕ) : MvPolynomial σ ℝ) =
          2 * ((2 ^ k : ℕ) : MvPolynomial σ ℝ) := by
        rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
      rw [hcast]
      ring
    rw [hid]
    exact (hs1.add hs2).add hsq

/-- Dyadic AM–GM polynomial difference lies in `IsBoundedDegreeSOS (2 ^ k)`. -/
theorem isBoundedDegreeSOS_dyadic_am_gm {σ : Type*} (k : ℕ)
    (z : Fin (2 ^ k) → MvPolynomial σ ℝ) (hz : ∀ j, (z j).totalDegree ≤ 1) :
    IsBoundedDegreeSOS (2 ^ k) (∑ j : Fin (2 ^ k), z j ^ (2 * 2 ^ k) -
      ((2 ^ k : ℕ) : MvPolynomial σ ℝ) * ∏ j : Fin (2 ^ k), z j ^ 2) := by
  have h1 : (∑ j : Fin (2 ^ k), z j ^ (2 * 2 ^ k)).totalDegree ≤ 2 * 2 ^ k :=
    MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
      (totalDegree_pow (z j) _).trans
        ((Nat.mul_le_mul_left (2 * 2 ^ k) (hz j)).trans_eq (mul_one _))
  have h2 : (((2 ^ k : ℕ) : MvPolynomial σ ℝ) * ∏ j : Fin (2 ^ k), z j ^ 2).totalDegree ≤
      2 * 2 ^ k := by
    refine (totalDegree_mul _ _).trans ?_
    rw [show ((2 ^ k : ℕ) : MvPolynomial σ ℝ) = C ((2 ^ k : ℕ) : ℝ) from (C_eq_natCast _).symm,
      totalDegree_C, zero_add]
    calc (∏ j : Fin (2 ^ k), z j ^ 2).totalDegree
        ≤ ∑ j : Fin (2 ^ k), (z j ^ 2).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _j : Fin (2 ^ k), 2 := Finset.sum_le_sum fun j _ ↦
          (totalDegree_pow (z j) 2).trans ((Nat.mul_le_mul_left 2 (hz j)).trans_eq (mul_one _))
      _ = 2 * 2 ^ k := by simp [mul_comm]
  exact isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le (isSumSq_dyadic_am_gm k z)
    ((MvPolynomial.totalDegree_sub _ _).trans (max_le h1 h2))

private lemma exists_sq_add_sq_of_forall_eval_nonneg (q : Polynomial ℝ)
    (hq_nn : ∀ t : ℝ, 0 ≤ q.eval t) :
    ∃ u v : Polynomial ℝ, q = u ^ 2 + v ^ 2 := by
  induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
  | ind n ih =>
    by_cases h0 : q.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      have hc : 0 ≤ q.coeff 0 := by
        have hq0 := hq_nn 0
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval_C] at hq0
        exact hq0
      refine ⟨Polynomial.C (Real.sqrt (q.coeff 0)), 0, ?_⟩
      simp [← Polynomial.C_pow, Real.sq_sqrt hc]
    · have hpos : 0 < q.natDegree := Nat.pos_of_ne_zero h0
      have hq_ne : q ≠ 0 := by
        intro hq0
        rw [hq0, Polynomial.natDegree_zero] at hpos
        exact Nat.lt_irrefl 0 hpos
      by_cases hroot : ∃ a : ℝ, q.IsRoot a
      · obtain ⟨a, ha⟩ := hroot
        obtain ⟨r, hr⟩ := Polynomial.sq_dvd_of_forall_eval_nonneg_of_isRoot hq_nn ha
        have hfac_ne : (Polynomial.X - Polynomial.C a) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero a)
        have hr_ne : r ≠ 0 := fun hr0 ↦ hq_ne (by rw [hr, hr0, mul_zero])
        have hfac_deg : ((Polynomial.X - Polynomial.C a) ^ 2).natDegree = 2 := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
        have hr_deg : r.natDegree < n := by
          rw [← hn, hr, Polynomial.natDegree_mul hfac_ne hr_ne, hfac_deg]
          omega
        have hr_nn : ∀ t : ℝ, 0 ≤ r.eval t := fun t ↦ by
          by_cases hta : t = a
          · subst hta
            have hne_ev : ∀ᶠ x in 𝓝[≠] t, 0 ≤ r.eval x := by
              filter_upwards [self_mem_nhdsWithin] with x hx
              have hsq_pos : 0 < (x - t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
              have hprod : 0 ≤ (x - t) ^ 2 * r.eval x := by
                simpa [hr] using hq_nn x
              exact nonneg_of_mul_nonneg_right hprod hsq_pos
            exact ge_of_tendsto (r.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
              hne_ev
          · have hsq_pos : 0 < (t - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hta)
            have hprod : 0 ≤ (t - a) ^ 2 * r.eval t := by
              simpa [hr] using hq_nn t
            exact nonneg_of_mul_nonneg_right hprod hsq_pos
        obtain ⟨u, v, rfl⟩ := ih r.natDegree hr_deg r hr_nn rfl
        refine ⟨(Polynomial.X - Polynomial.C a) * u, (Polynomial.X - Polynomial.C a) * v, ?_⟩
        rw [hr]; ring
      · push Not at hroot
        obtain ⟨a, b, hb, r, hr⟩ :=
          Polynomial.exists_sq_add_C_sq_dvd_of_forall_not_isRoot hroot hpos
        have hfac_deg :
            ((Polynomial.X - Polynomial.C a) ^ 2 + Polynomial.C b ^ 2).natDegree = 2 := by
          rw [Polynomial.natDegree_sq_add_sq, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_C]
          simp
        have hfac_ne : (Polynomial.X - Polynomial.C a) ^ 2 + Polynomial.C b ^ 2 ≠ 0 := by
          intro hzero
          rw [hzero, Polynomial.natDegree_zero] at hfac_deg
          omega
        have hr_ne : r ≠ 0 := fun hr0 ↦ hq_ne (by rw [hr, hr0, mul_zero])
        have hr_deg : r.natDegree < n := by
          rw [← hn, hr, Polynomial.natDegree_mul hfac_ne hr_ne, hfac_deg]
          omega
        have hr_nn : ∀ t : ℝ, 0 ≤ r.eval t := fun t ↦ by
          have hq_pos : 0 < (t - a) ^ 2 + b ^ 2 := by
            have := sq_nonneg (t - a)
            have := sq_pos_of_ne_zero hb
            linarith
          have hprod : 0 ≤ ((t - a) ^ 2 + b ^ 2) * r.eval t := by
            simpa [hr] using hq_nn t
          exact nonneg_of_mul_nonneg_right hprod hq_pos
        obtain ⟨u, v, rfl⟩ := ih r.natDegree hr_deg r hr_nn rfl
        refine ⟨(Polynomial.X - Polynomial.C a) * u - Polynomial.C b * v,
          (Polynomial.X - Polynomial.C a) * v + Polynomial.C b * u, ?_⟩
        rw [hr]; ring

/-- Lifting a nonnegative univariate polynomial of degree at most `2 * d` to `IsBoundedDegreeSOS d`
along any coordinate variable `X i`. -/
theorem isBoundedDegreeSOS_univariate_eval {σ : Type*} (d : ℕ) (i : σ) (q : Polynomial ℝ)
    (hq_deg : q.natDegree ≤ 2 * d) (hq_nn : ∀ t : ℝ, 0 ≤ q.eval t) :
    IsBoundedDegreeSOS d (Polynomial.aeval (X i : MvPolynomial σ ℝ) q) := by
  obtain ⟨u, v, rfl⟩ := exists_sq_add_sq_of_forall_eval_nonneg q hq_nn
  rw [Polynomial.natDegree_sq_add_sq] at hq_deg
  have hu : u.natDegree ≤ d := by omega
  have hv : v.natDegree ≤ d := by omega
  rw [map_add, map_pow, map_pow]
  have hdeg : ∀ p : Polynomial ℝ, p.natDegree ≤ d →
      (Polynomial.aeval (X i : MvPolynomial σ ℝ) p).totalDegree ≤ d := fun p hp ↦ by
    rw [Polynomial.aeval_eq_sum_range]
    refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_
    have hkd : k ≤ d := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hp
    rw [Algebra.smul_def, algebraMap_eq]
    exact (totalDegree_mul _ _).trans <| by
      rw [totalDegree_C, zero_add]
      exact (totalDegree_pow (X i) k).trans (by simp [totalDegree_X, hkd])
  exact (isBoundedDegreeSOS_sq (hdeg u hu)).add (isBoundedDegreeSOS_sq (hdeg v hv))

/-- Power domination inequality `c ^ (2 * m) + (c ^ (2 * m) / c ^ (2 * r)) * X i ^ (2 * r) -
X i ^ (2 * m) ∈ IsBoundedDegreeSOS r` for `m ≤ r` and `1 ≤ c`. -/
theorem isBoundedDegreeSOS_power_domination {σ : Type*} (r m : ℕ) (hm : m ≤ r) (i : σ)
    {c : ℝ} (hc : 1 ≤ c) :
    IsBoundedDegreeSOS r
      (C (c ^ (2 * m)) + C (c ^ (2 * m) / c ^ (2 * r)) * (X i : MvPolynomial σ ℝ) ^ (2 * r) -
        (X i : MvPolynomial σ ℝ) ^ (2 * m)) := by
  let q : Polynomial ℝ :=
    Polynomial.C (c ^ (2 * m)) + Polynomial.C (c ^ (2 * m) / c ^ (2 * r)) * Polynomial.X ^ (2 * r) -
      Polynomial.X ^ (2 * m)
  have hq_eq : Polynomial.aeval (X i : MvPolynomial σ ℝ) q =
      C (c ^ (2 * m)) + C (c ^ (2 * m) / c ^ (2 * r)) * (X i : MvPolynomial σ ℝ) ^ (2 * r) -
        (X i : MvPolynomial σ ℝ) ^ (2 * m) := by
    simp [q]
  rw [← hq_eq]
  refine isBoundedDegreeSOS_univariate_eval r i q ?_ fun t ↦ ?_
  · have h1 : (Polynomial.C (c ^ (2 * m)) +
        Polynomial.C (c ^ (2 * m) / c ^ (2 * r)) * Polynomial.X ^ (2 * r)).natDegree ≤ 2 * r :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) (Polynomial.natDegree_C_mul_X_pow_le _ _))
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 (by simp; omega))
  · simp only [q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    have hc_pos : 0 < c := by positivity
    by_cases ht : |t| ≤ c
    · have ht2 : t ^ 2 ≤ c ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg t) ht 2
      have hpow : t ^ (2 * m) ≤ c ^ (2 * m) := by
        rw [pow_mul, pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) ht2 m
      have hterm : 0 ≤ (c ^ (2 * m) / c ^ (2 * r)) * t ^ (2 * r) := by
        have htr : 0 ≤ t ^ (2 * r) := by rw [mul_comm 2 r, pow_mul]; exact sq_nonneg _
        have hcr : 0 ≤ c ^ (2 * m) / c ^ (2 * r) := by positivity
        exact mul_nonneg hcr htr
      linarith
    · push Not at ht
      have hge : t ^ (2 * m) ≤ (c ^ (2 * m) / c ^ (2 * r)) * t ^ (2 * r) := by
        have htr : t ^ (2 * r) = t ^ (2 * m) * t ^ (2 * (r - m)) := by
          rw [← pow_add]; congr 1; omega
        have hcr : c ^ (2 * r) = c ^ (2 * m) * c ^ (2 * (r - m)) := by
          rw [← pow_add]; congr 1; omega
        have hc2 : c ^ 2 ≤ t ^ 2 := by
          rw [← sq_abs t]
          exact pow_le_pow_left₀ hc_pos.le ht.le 2
        have hct : c ^ (2 * (r - m)) ≤ t ^ (2 * (r - m)) := by
          rw [pow_mul, pow_mul]
          exact pow_le_pow_left₀ (sq_nonneg c) hc2 (r - m)
        have ht_nn : 0 ≤ t ^ (2 * m) := by rw [mul_comm 2 m, pow_mul]; exact sq_nonneg _
        calc t ^ (2 * m)
            = (c ^ (2 * m) / c ^ (2 * r)) * (t ^ (2 * m) * c ^ (2 * (r - m))) := by
              rw [hcr]; field_simp [hc_pos.ne']
          _ ≤ (c ^ (2 * m) / c ^ (2 * r)) * (t ^ (2 * m) * t ^ (2 * (r - m))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hct ht_nn) (by positivity)
          _ = (c ^ (2 * m) / c ^ (2 * r)) * t ^ (2 * r) := by rw [← htr]
      have hcm_nn : 0 ≤ c ^ (2 * m) := by positivity
      linarith

/-- Cauchy–Schwarz inequality for a linear functional nonnegative on `IsBoundedDegreeSOS d`. -/
theorem cauchy_schwarz_riesz_sq {σ : Type*} {d : ℕ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hL : ∀ p, IsBoundedDegreeSOS d p → 0 ≤ L p) {a b : MvPolynomial σ ℝ}
    (ha : a.totalDegree ≤ d) (hb : b.totalDegree ≤ d) :
    L (a * b) ^ 2 ≤ L (a ^ 2) * L (b ^ 2) := by
  have ha2 : 0 ≤ L (a ^ 2) := hL _ (isBoundedDegreeSOS_sq ha)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * L (a ^ 2) + 2 * t * L (a * b) + L (b ^ 2) := fun t ↦ by
    have hmem : IsBoundedDegreeSOS d ((C t * a + b) ^ 2) := by
      refine isBoundedDegreeSOS_sq ((totalDegree_add _ _).trans (max_le ?_ hb))
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact ha)
    have h0 := hL _ hmem
    have hexp : (C t * a + b) ^ 2 = C (t ^ 2) * a ^ 2 + C (2 * t) * (a * b) + b ^ 2 := by
      rw [map_pow, map_mul, map_ofNat]; ring
    rw [hexp, map_add, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul] at h0
    exact h0
  by_cases ha0 : L (a ^ 2) = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * L (a * b) + L (b ^ 2) := fun t ↦ by
      have ht := hquad t
      rw [ha0, mul_zero, zero_add] at ht
      exact ht
    have hzero : L (a * b) = 0 := by
      by_contra hne
      have ht := hlin (-(L (b ^ 2) + 1) / (2 * L (a * b)))
      have hid : 2 * (-(L (b ^ 2) + 1) / (2 * L (a * b))) * L (a * b) = -(L (b ^ 2) + 1) := by
        field_simp [hne]
      rw [hid] at ht
      linarith
    rw [hzero, sq, mul_zero, ha0, zero_mul]
  · have ha_pos : 0 < L (a ^ 2) := lt_of_le_of_ne ha2 (Ne.symm ha0)
    have ht := hquad (-L (a * b) / L (a ^ 2))
    have hid : (-L (a * b) / L (a ^ 2)) ^ 2 * L (a ^ 2) +
        2 * (-L (a * b) / L (a ^ 2)) * L (a * b) + L (b ^ 2) =
        (L (a ^ 2) * L (b ^ 2) - L (a * b) ^ 2) / L (a ^ 2) := by
      field_simp [ha_pos.ne']; ring
    rw [hid, div_nonneg_iff] at ht
    rcases ht with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- Cauchy–Schwarz inequality for a linear functional nonnegative on all squares. -/
theorem cauchy_schwarz_riesz_sq_all {σ : Type*} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hL_sq : ∀ g : MvPolynomial σ ℝ, 0 ≤ L (g ^ 2)) (a b : MvPolynomial σ ℝ) :
    L (a * b) ^ 2 ≤ L (a ^ 2) * L (b ^ 2) := by
  have ha2 : 0 ≤ L (a ^ 2) := hL_sq a
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * L (a ^ 2) + 2 * t * L (a * b) + L (b ^ 2) := fun t ↦ by
    have h0 := hL_sq (C t * a + b)
    have hexp : (C t * a + b) ^ 2 = C (t ^ 2) * a ^ 2 + C (2 * t) * (a * b) + b ^ 2 := by
      rw [map_pow, map_mul, map_ofNat]; ring
    rw [hexp, map_add, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul] at h0
    exact h0
  by_cases ha0 : L (a ^ 2) = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * L (a * b) + L (b ^ 2) := fun t ↦ by
      have ht := hquad t; rw [ha0, mul_zero, zero_add] at ht; exact ht
    have hzero : L (a * b) = 0 := by
      by_contra hne
      have ht := hlin (-(L (b ^ 2) + 1) / (2 * L (a * b)))
      have hid : 2 * (-(L (b ^ 2) + 1) / (2 * L (a * b))) * L (a * b) = -(L (b ^ 2) + 1) := by
        field_simp [hne]
      rw [hid] at ht
      linarith
    rw [hzero, sq, mul_zero, ha0, zero_mul]
  · have ha_pos : 0 < L (a ^ 2) := lt_of_le_of_ne ha2 (Ne.symm ha0)
    have ht := hquad (-L (a * b) / L (a ^ 2))
    have hid : (-L (a * b) / L (a ^ 2)) ^ 2 * L (a ^ 2) +
        2 * (-L (a * b) / L (a ^ 2)) * L (a * b) + L (b ^ 2) =
        (L (a ^ 2) * L (b ^ 2) - L (a * b) ^ 2) / L (a ^ 2) := by
      field_simp [ha_pos.ne']; ring
    rw [hid, div_nonneg_iff] at ht
    rcases ht with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- Quadratic AM–GM bound on `|L p|` for `L 1 = 1` and `L` nonnegative on `IsBoundedDegreeSOS d`. -/
theorem abs_riesz_le_one_add_sq {σ : Type*} {d : ℕ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hL_sos : ∀ q, IsBoundedDegreeSOS d q → 0 ≤ L q) (hL1 : L 1 = 1)
    {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ d) {t : ℝ} (ht : 0 < t) :
    |L p| ≤ (t⁻¹ + t * L (p ^ 2)) / 2 := by
  have hpm : ∀ s : ℝ, s = 1 ∨ s = -1 → 0 ≤ t⁻¹ + 2 * s * L p + t * L (p ^ 2) := fun s hs ↦ by
    let g := C (Real.sqrt t⁻¹) + C (s * Real.sqrt t) * p
    have hg_deg : g.totalDegree ≤ d := by
      refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hp)
    have h0 := hL_sos (g ^ 2) (isBoundedDegreeSOS_sq hg_deg)
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hexp : g ^ 2 = C t⁻¹ * 1 + C (2 * s) * p + C t * p ^ 2 := by
      have h1 : C (Real.sqrt t⁻¹) ^ 2 = (C t⁻¹ : MvPolynomial σ ℝ) := by
        rw [← map_pow, Real.sq_sqrt (inv_nonneg.mpr ht.le)]
      have h2 : C (s * Real.sqrt t) ^ 2 = (C t : MvPolynomial σ ℝ) := by
        rw [← map_pow, mul_pow, hs2, one_mul, Real.sq_sqrt ht.le]
      have h3 : (2 : MvPolynomial σ ℝ) * C (Real.sqrt t⁻¹) * C (s * Real.sqrt t) = C (2 * s) := by
        have hsqrt : Real.sqrt t⁻¹ * Real.sqrt t = 1 := by
          rw [← Real.sqrt_mul (inv_nonneg.mpr ht.le), inv_mul_cancel₀ ht.ne', Real.sqrt_one]
        rw [← map_ofNat C 2, ← map_mul, ← map_mul]
        congr 1
        calc 2 * Real.sqrt t⁻¹ * (s * Real.sqrt t)
            = 2 * s * (Real.sqrt t⁻¹ * Real.sqrt t) := by ring
          _ = 2 * s := by rw [hsqrt, mul_one]
      calc g ^ 2 = C (Real.sqrt t⁻¹) ^ 2 + 2 * C (Real.sqrt t⁻¹) * C (s * Real.sqrt t) * p +
            C (s * Real.sqrt t) ^ 2 * p ^ 2 := by dsimp [g]; ring
        _ = C t⁻¹ * 1 + C (2 * s) * p + C t * p ^ 2 := by rw [h1, h2, h3, mul_one]
    rw [hexp, map_add, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, ← smul_eq_C_mul,
      map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hL1, mul_one] at h0
    linarith
  have hp1 := hpm 1 (Or.inl rfl)
  have hm1 := hpm (-1) (Or.inr rfl)
  rw [abs_le]
  constructor <;> linarith

/-- Dyadic AM–GM bound on `L (monomial (2 • α) 1)` in terms of pure univariate powers
`L (X i ^ (2 * 2 ^ k))`. -/
theorem am_gm_monomial_bound {σ : Type*} [Fintype σ] {d : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hL_sos : ∀ q, IsBoundedDegreeSOS d q → 0 ≤ L q)
    (α : σ →₀ ℕ) (k : ℕ) (hα : α.degree ≤ 2 ^ k) (hkd : 2 ^ k ≤ d) :
    L (monomial (2 • α) 1) ≤ L 1 + ∑ i : σ, L (X i ^ (2 * 2 ^ k)) := by
  classical
  have hlen_eq : ∑ i : σ, α i = α.degree :=
    (Finsupp.sum_fintype α (fun _ e ↦ e) (fun _ ↦ rfl)).symm
  let T := Fin (2 ^ k - α.degree) ⊕ Σ i : σ, Fin (α i)
  have hcard : Fintype.card T = 2 ^ k := by
    simp only [T, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, hlen_eq]
    omega
  let e : T ≃ Fin (2 ^ k) := Fintype.equivFinOfCardEq hcard
  let zT : T → MvPolynomial σ ℝ := Sum.elim (fun _ ↦ 1) (fun p ↦ X p.1)
  let z : Fin (2 ^ k) → MvPolynomial σ ℝ := zT ∘ e.symm
  have hz_deg : ∀ j, (z j).totalDegree ≤ 1 := fun j ↦ by
    change (zT (e.symm j)).totalDegree ≤ 1
    rcases e.symm j with _ | ⟨i, _⟩
    · simp [zT]
    · simp [zT, totalDegree_X]
  have hprod : ∏ j : Fin (2 ^ k), z j ^ 2 = monomial (2 • α) 1 := by
    rw [← e.prod_comp]
    have hcomp_eq : (fun x : T ↦ z (e x) ^ 2) = fun x : T ↦ zT x ^ 2 := by
      ext x; simp [z]
    rw [hcomp_eq, Fintype.prod_sum_type]
    simp only [zT, Sum.elim_inl, Sum.elim_inr, one_pow, Finset.prod_const_one, one_mul,
      Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprod_eq : ∏ i : σ, ((X i : MvPolynomial σ ℝ) ^ 2) ^ α i =
        ∏ i : σ, (X i : MvPolynomial σ ℝ) ^ (2 * α i) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul]
    rw [hprod_eq, monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    simp
  have hsum : ∑ j : Fin (2 ^ k), z j ^ (2 * 2 ^ k) =
      ((2 ^ k - α.degree : ℕ) : MvPolynomial σ ℝ) * 1 +
        ∑ i : σ, (α i : MvPolynomial σ ℝ) * (X i : MvPolynomial σ ℝ) ^ (2 * 2 ^ k) := by
    rw [← e.sum_comp]
    have hcomp_eq : (fun x : T ↦ z (e x) ^ (2 * 2 ^ k)) = fun x : T ↦ zT x ^ (2 * 2 ^ k) := by
      ext x; simp [z]
    rw [hcomp_eq, Fintype.sum_sum_type]
    simp only [zT, Sum.elim_inl, Sum.elim_inr, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Fintype.sum_sigma]
  have hdiff_sos := (isBoundedDegreeSOS_dyadic_am_gm k z hz_deg).mono hkd
  have hdiff_nn : 0 ≤ L (∑ j : Fin (2 ^ k), z j ^ (2 * 2 ^ k) -
      ((2 ^ k : ℕ) : MvPolynomial σ ℝ) * ∏ j : Fin (2 ^ k), z j ^ 2) :=
    hL_sos _ hdiff_sos
  rw [map_sub, hprod, hsum, map_add, map_sum, mul_one,
    ← C_eq_natCast (2 ^ k - α.degree), ← C_eq_natCast (2 ^ k),
    ← smul_eq_C_mul, map_smul, smul_eq_mul] at hdiff_nn
  have hterm_nn : ∀ i : σ, 0 ≤ L ((X i : MvPolynomial σ ℝ) ^ (2 * 2 ^ k)) := fun i ↦ by
    rw [mul_comm 2 (2 ^ k), pow_mul]
    exact hL_sos _ (isBoundedDegreeSOS_sq ((totalDegree_pow (X i) _).trans (by
      simp [totalDegree_X, hkd])))
  have hL1_nn : 0 ≤ L 1 := hL_sos 1 (isBoundedDegreeSOS_one d)
  have hL_C : L (C ((2 ^ k - α.degree : ℕ) : ℝ)) = ((2 ^ k - α.degree : ℕ) : ℝ) * L 1 := by
    rw [C_eq_smul_one, map_smul, smul_eq_mul]
  rw [hL_C] at hdiff_nn
  have hsum_bound : ∑ i : σ, L ((α i : MvPolynomial σ ℝ) * X i ^ (2 * 2 ^ k)) ≤
      (2 ^ k : ℝ) * ∑ i : σ, L (X i ^ (2 * 2 ^ k)) := by
    calc ∑ i : σ, L ((α i : MvPolynomial σ ℝ) * X i ^ (2 * 2 ^ k))
        = ∑ i : σ, (α i : ℝ) * L (X i ^ (2 * 2 ^ k)) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [← C_eq_natCast, ← smul_eq_C_mul, map_smul, smul_eq_mul]
      _ ≤ ∑ i : σ, (2 ^ k : ℝ) * L (X i ^ (2 * 2 ^ k)) :=
          Finset.sum_le_sum fun i _ ↦ by
            have hle : (α i : ℝ) ≤ (2 ^ k : ℝ) := by
              have hi : α i ≤ α.degree := by
                rw [← hlen_eq]
                exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
              exact_mod_cast hi.trans hα
            exact mul_le_mul_of_nonneg_right hle (hterm_nn i)
      _ = (2 ^ k : ℝ) * ∑ i : σ, L (X i ^ (2 * 2 ^ k)) := (Finset.mul_sum _ _ _).symm
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have h1_le : ((2 ^ k - α.degree : ℕ) : ℝ) * L 1 ≤ (2 ^ k : ℝ) * L 1 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (2 ^ k) α.degree) hL1_nn
  have hcast2k : ((2 ^ k : ℕ) : ℝ) = (2 ^ k : ℝ) := by push_cast; rfl
  rw [hcast2k] at hdiff_nn
  have h2k_le : (2 ^ k : ℝ) * L (monomial (2 • α) 1) ≤
      ((2 ^ k - α.degree : ℕ) : ℝ) * L 1 +
        ∑ i : σ, L ((α i : MvPolynomial σ ℝ) * X i ^ (2 * 2 ^ k)) := by
    linarith
  have hcomb : (2 ^ k : ℝ) * L (monomial (2 • α) 1) ≤
      (2 ^ k : ℝ) * (L 1 + ∑ i : σ, L (X i ^ (2 * 2 ^ k))) := by
    calc (2 ^ k : ℝ) * L (monomial (2 • α) 1)
        ≤ ((2 ^ k - α.degree : ℕ) : ℝ) * L 1 +
            ∑ i : σ, L ((α i : MvPolynomial σ ℝ) * X i ^ (2 * 2 ^ k)) := h2k_le
      _ ≤ (2 ^ k : ℝ) * L 1 + (2 ^ k : ℝ) * ∑ i : σ, L (X i ^ (2 * 2 ^ k)) :=
            add_le_add h1_le hsum_bound
      _ = (2 ^ k : ℝ) * (L 1 + ∑ i : σ, L (X i ^ (2 * 2 ^ k))) := by ring
  exact le_of_mul_le_mul_left hcomb h2k_pos

/-- Hahn–Banach separation functional for a polynomial `p` of total degree at most `2 * d` lying
outside `IsBoundedDegreeSOS d`. -/
theorem exists_separating_linearMap {σ : Type*} [Finite σ] {d : ℕ} {p : MvPolynomial σ ℝ}
    (hp_deg : p.totalDegree ≤ 2 * d) (hp_not : ¬ IsBoundedDegreeSOS d p) :
    ∃ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ,
      (∀ α : σ →₀ ℕ, 2 * d < α.degree → L (monomial α 1) = 0) ∧
      (∀ q, IsBoundedDegreeSOS d q → 0 ≤ L q) ∧
      L p < 0 := by
  classical
  cases nonempty_fintype σ
  let e := (MvPolynomial.basisRestrictTotalDegree σ ℝ (2 * d)).equivFun
  let V := BoundedDegreeIndex σ (2 * d) → ℝ
  let K : Set V := {c : V |
    IsBoundedDegreeSOS d
      ((e.symm c : MvPolynomial.restrictTotalDegree σ ℝ (2 * d)) : MvPolynomial σ ℝ)}
  let p_sub : MvPolynomial.restrictTotalDegree σ ℝ (2 * d) :=
    ⟨p, (MvPolynomial.mem_restrictTotalDegree σ (2 * d) p).mpr hp_deg⟩
  let x : V := e p_sub
  have hx_not : x ∉ K := fun hxK ↦ by
    simp only [K, Set.mem_ofPred_eq, x, LinearEquiv.symm_apply_apply] at hxK
    exact hp_not hxK
  obtain ⟨f, u, hfx, hfu⟩ := geometric_hahn_banach_point_closed
    (convex_setOf_isBoundedDegreeSOS_coeff σ d)
    (isClosed_setOf_isBoundedDegreeSOS_coeff σ d) hx_not
  have hu_neg : u < 0 := by
    have h0 := hfu 0 (by
      simp only [Set.mem_ofPred_eq, map_zero, ZeroMemClass.coe_zero]
      exact isBoundedDegreeSOS_zero d)
    simpa only [map_zero] using h0
  have hf_cone : ∀ c ∈ K, 0 ≤ f c := fun c hc ↦ by
    by_contra! hneg
    let t : ℝ := (u - 1) / f c
    have ht_nonneg : 0 ≤ t := by
      have : u - 1 < 0 := by linarith
      exact div_nonneg_of_nonpos this.le hneg.le
    have htc : t • c ∈ K := by
      simp only [K, Set.mem_ofPred_eq, map_smul, Submodule.coe_smul_of_tower] at hc ⊢
      exact hc.smul ht_nonneg
    have hft := hfu (t • c) htc
    rw [map_smul, smul_eq_mul, show t * f c = u - 1 by dsimp [t]; field_simp [hneg.ne]] at hft
    linarith
  let L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ :=
    { toFun q := f (fun α : BoundedDegreeIndex σ (2 * d) ↦ q.coeff α.val)
      map_add' q₁ q₂ := by rw [← map_add]; congr 1
      map_smul' r q := by rw [← map_smul]; congr 1 }
  refine ⟨L, fun α hα ↦ ?_, fun q hq ↦ ?_, ?_⟩
  · have hzero : (fun β : BoundedDegreeIndex σ (2 * d) ↦ (monomial α (1 : ℝ)).coeff β.val) = 0 := by
      ext β
      rw [coeff_monomial, Pi.zero_apply]
      split_ifs with hβα
      · subst hβα; have := β.property; omega
      · rfl
    change f (fun β : BoundedDegreeIndex σ (2 * d) ↦ (monomial α (1 : ℝ)).coeff β.val) = 0
    rw [hzero, map_zero]
  · let q_sub : MvPolynomial.restrictTotalDegree σ ℝ (2 * d) :=
      ⟨q, (MvPolynomial.mem_restrictTotalDegree σ (2 * d) q).mpr hq.totalDegree_le⟩
    have hq_mem : e q_sub ∈ K := by
      change IsBoundedDegreeSOS d
        ((e.symm (e q_sub) : MvPolynomial.restrictTotalDegree σ ℝ (2 * d)) : MvPolynomial σ ℝ)
      rw [LinearEquiv.symm_apply_apply]
      exact hq
    have hLq : L q = f (e q_sub) := congrArg f <| funext fun α ↦ by
      simp [e, q_sub, Module.Basis.equivFun_apply, MvPolynomial.basisRestrictTotalDegree_repr_apply]
    rw [hLq]
    exact hf_cone _ hq_mem
  · have hLp : L p = f x := congrArg f <| funext fun α ↦ by
      simp [x, e, p_sub, Module.Basis.equivFun_apply,
        MvPolynomial.basisRestrictTotalDegree_repr_apply]
    rw [hLp]
    exact hfx.trans hu_neg

/-- Any linear functional nonnegative on `IsBoundedDegreeSOS d` that is negative on a polynomial `f`
of total degree at most `d` satisfies `0 < L 1`. -/
theorem linearMap_pos_one_of_sos {σ : Type*} [Finite σ] {d : ℕ} {f : MvPolynomial σ ℝ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hd : f.totalDegree ≤ d)
    (hL_sos : ∀ q, IsBoundedDegreeSOS d q → 0 ≤ L q) (hLf : L f < 0) :
    0 < L 1 := by
  have h1_nn : 0 ≤ L 1 := hL_sos 1 (isBoundedDegreeSOS_one d)
  refine lt_of_le_of_ne h1_nn fun h1_eq ↦ ?_
  have h1_zero : L 1 = 0 := h1_eq.symm
  have hmon_zero : ∀ α : σ →₀ ℕ, α.degree ≤ d → L (monomial α 1) = 0 := fun α hα ↦ by
    have hdeg : (monomial α (1 : ℝ)).totalDegree ≤ d := (totalDegree_monomial_le α 1).trans hα
    have hcs := cauchy_schwarz_riesz_sq hL_sos
      (by simp : (1 : MvPolynomial σ ℝ).totalDegree ≤ d) hdeg
    rw [one_pow, h1_zero, zero_mul, one_mul] at hcs
    exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
  have hL_f0 : L f = 0 := by
    rw [f.as_sum, map_sum]
    exact Finset.sum_eq_zero fun α hα ↦ by
      rw [← mul_one (f.coeff α), ← C_mul_monomial, ← smul_eq_C_mul, map_smul,
        hmon_zero α ((le_totalDegree hα).trans hd), smul_zero]
  linarith

private lemma linearMap_of_monomial_values {σ : Type*} (y : (σ →₀ ℕ) → ℝ) :
    ∃ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ, ∀ α : σ →₀ ℕ, L (monomial α 1) = y α := by
  classical
  refine ⟨{
    toFun := fun p ↦ ∑ α ∈ p.support, p.coeff α * y α
    map_add' := fun p q ↦ by
      have hsub1 : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
      have hsub2 : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
      have hsub12 : (p + q).support ⊆ p.support ∪ q.support := Finsupp.support_add
      have hcadd : ∀ α, (p + q).coeff α = p.coeff α + q.coeff α := fun α ↦
        (lcoeff ℝ α).map_add p q
      calc ∑ α ∈ (p + q).support, (p + q).coeff α * y α
          = ∑ α ∈ p.support ∪ q.support, (p.coeff α + q.coeff α) * y α := by
              rw [Finset.sum_subset hsub12 fun α _ hα ↦ by
                rw [notMem_support_iff.mp hα, zero_mul]]
              exact Finset.sum_congr rfl fun α _ ↦ by rw [hcadd α]
        _ = (∑ α ∈ p.support ∪ q.support, p.coeff α * y α) +
              (∑ α ∈ p.support ∪ q.support, q.coeff α * y α) := by
              simp_rw [add_mul, Finset.sum_add_distrib]
        _ = (∑ α ∈ p.support, p.coeff α * y α) + (∑ α ∈ q.support, q.coeff α * y α) := by
              congr 1
              · exact (Finset.sum_subset hsub1 fun α _ hα ↦ by
                  rw [notMem_support_iff.mp hα, zero_mul]).symm
              · exact (Finset.sum_subset hsub2 fun α _ hα ↦ by
                  rw [notMem_support_iff.mp hα, zero_mul]).symm
    map_smul' := fun r p ↦ by
      simp only [RingHom.id_apply, smul_eq_mul]
      have hsub : (r • p).support ⊆ p.support := support_smul
      calc ∑ α ∈ (r • p).support, (r • p).coeff α * y α
          = ∑ α ∈ p.support, (r * p.coeff α) * y α := by
              rw [Finset.sum_subset hsub fun α _ hα ↦ by
                rw [notMem_support_iff.mp hα, zero_mul]]
              exact Finset.sum_congr rfl fun α _ ↦ by
                rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        _ = r * ∑ α ∈ p.support, p.coeff α * y α := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun α _ ↦ by ring
  }, fun α ↦ by
    have hsupp : (monomial α (1 : ℝ)).support = {α} := by
      rw [support_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero]
    simp [hsupp]⟩

private lemma linearMap_apply_eq_sum_monomial {σ : Type*} (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (p : MvPolynomial σ ℝ) :
    L p = ∑ α ∈ p.support, p.coeff α * L (monomial α 1) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← mul_one (p.coeff α), ← C_mul_monomial, mul_one, ← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- Diagonal cluster-point extraction for sequences of linear functionals bounded on each
monomial basis element. -/
theorem linearMap_cluster_of_bounded {σ : Type*} [Finite σ]
    (L_seq : ℕ → MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (C : (σ →₀ ℕ) → ℝ)
    (hC_nn : ∀ α, 0 ≤ C α)
    (hbound : ∀ α : σ →₀ ℕ, ∀ᶠ n in atTop, |L_seq n (monomial α 1)| ≤ C α)
    (h1 : ∀ n, L_seq n 1 = 1)
    (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (hsos : ∀ n q, IsBoundedDegreeSOS (r n) q → 0 ≤ L_seq n q) :
    ∃ (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      L 1 = 1 ∧
      (∀ g : MvPolynomial σ ℝ, 0 ≤ L (g ^ 2)) ∧
      (∀ p : MvPolynomial σ ℝ, Tendsto (fun n ↦ L_seq (φ n) p) atTop (𝓝 (L p))) := by
  classical
  cases nonempty_fintype σ
  have : Countable σ := Finite.to_countable
  have : Encodable σ := Encodable.ofCountable σ
  have : Encodable (σ →₀ ℕ) := inferInstance
  let e : ℕ → (σ →₀ ℕ) := fun k ↦ (Encodable.decode (α := σ →₀ ℕ) k).getD 0
  let clamp : (σ →₀ ℕ) → ℝ → ℝ := fun α t ↦ max (-C α) (min (C α) t)
  have hclamp_mem : ∀ α t, clamp α t ∈ Set.Icc (-C α) (C α) := fun α t ↦ by
    refine ⟨le_max_left _ _, max_le (by linarith [hC_nn α]) (min_le_left _ _)⟩
  have hclamp_eq : ∀ α t, |t| ≤ C α → clamp α t = t := fun α t ht ↦ by
    have hlo : -C α ≤ t := (abs_le.mp ht).1
    have hhi : t ≤ C α := (abs_le.mp ht).2
    simp [clamp, min_eq_right hhi, max_eq_right hlo]
  let y_seq : ℕ → (σ →₀ ℕ) → ℝ := fun n α ↦ clamp α (L_seq n (monomial α 1))
  have hstep : ∀ (k : ℕ) (ψ : ℕ → ℕ),
      ∃ (y_k : ℝ) (χ : ℕ → ℕ), StrictMono χ ∧
        Tendsto (fun n ↦ y_seq (ψ (χ n)) (e k)) atTop (𝓝 y_k) := fun k ψ ↦ by
    obtain ⟨y_k, -, χ, hχ, hlim⟩ := isCompact_Icc.tendsto_subseq
      (fun n ↦ hclamp_mem (e k) (L_seq (ψ n) (monomial (e k) 1)))
    exact ⟨y_k, χ, hχ, hlim⟩
  let nextSub : ℕ → (ℕ → ℕ) → (ℕ → ℕ) := fun k ψ ↦ (hstep k ψ).choose_spec.choose
  have hnext_mono : ∀ k ψ, StrictMono (nextSub k ψ) := fun k ψ ↦
    (hstep k ψ).choose_spec.choose_spec.1
  have hnext_lim : ∀ k ψ,
      Tendsto (fun n ↦ y_seq (ψ (nextSub k ψ n)) (e k)) atTop (𝓝 (hstep k ψ).choose) :=
    fun k ψ ↦ (hstep k ψ).choose_spec.choose_spec.2
  let subs : ℕ → (ℕ → ℕ) := Nat.rec id fun k prev ↦ prev ∘ nextSub k prev
  have hsubs_mono : ∀ k : ℕ, StrictMono (subs k) := fun k ↦ by
    induction k with
    | zero => exact strictMono_id
    | succ k ih => exact ih.comp (hnext_mono k (subs k))
  let tail : ∀ k m : ℕ, ℕ → ℕ := fun k ↦
    Nat.rec id fun m prev ↦ prev ∘ nextSub (k + m) (subs (k + m))
  have htail_mono : ∀ k m : ℕ, StrictMono (tail k m) := fun k m ↦ by
    induction m with
    | zero => exact strictMono_id
    | succ m ih => exact ih.comp (hnext_mono (k + m) (subs (k + m)))
  have hsubs_add : ∀ k m : ℕ, subs (k + m) = subs k ∘ tail k m := fun k m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      calc subs (k + (m + 1)) = subs (k + m) ∘ nextSub (k + m) (subs (k + m)) := rfl
        _ = (subs k ∘ tail k m) ∘ nextSub (k + m) (subs (k + m)) := by rw [ih]
        _ = subs k ∘ (tail k m ∘ nextSub (k + m) (subs (k + m))) := rfl
  let φ : ℕ → ℕ := fun n ↦ subs (n + 1) n
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ by
    have hlt : subs (n + 1) n < subs (n + 1) (nextSub (n + 1) (subs (n + 1)) (n + 1)) :=
      (hsubs_mono (n + 1)) (lt_of_lt_of_le (Nat.lt_succ_self n)
        ((hnext_mono (n + 1) (subs (n + 1))).id_le (n + 1)))
    exact hlt
  let y : (σ →₀ ℕ) → ℝ := fun α ↦ (hstep (Encodable.encode α) (subs (Encodable.encode α))).choose
  have hlim_mon : ∀ α : σ →₀ ℕ,
      Tendsto (fun n ↦ L_seq (φ n) (monomial α 1)) atTop (𝓝 (y α)) := fun α ↦ by
    let k := Encodable.encode α
    have hek : e k = α := by simp [e, k]
    have hsub_lim : Tendsto (fun m ↦ y_seq (φ (m + k)) α) atTop (𝓝 (y α)) := by
      let idx : ℕ → ℕ := fun m ↦ tail (k + 1) m (m + k)
      have hidx_ge : ∀ m : ℕ, m ≤ idx m := fun m ↦
        le_trans (Nat.le_add_right m k) ((htail_mono (k + 1) m).id_le (m + k))
      have hidx_lim : Tendsto idx atTop atTop := tendsto_atTop_mono hidx_ge tendsto_id
      have heq_fun : (fun m ↦ y_seq (φ (m + k)) α) =
          fun m ↦ y_seq (subs k (nextSub k (subs k) (idx m))) (e k) := by
        ext m
        have h1 : m + k + 1 = (k + 1) + m := by omega
        have h2 : φ (m + k) = subs (k + 1) (idx m) := by
          dsimp only [φ, idx]
          rw [h1, hsubs_add (k + 1) m]
          rfl
        rw [h2, hek]
        rfl
      rw [heq_fun]
      exact (hnext_lim k (subs k)).comp hidx_lim
    have hy_lim : Tendsto (fun n ↦ y_seq (φ n) α) atTop (𝓝 (y α)) :=
      (tendsto_add_atTop_iff_nat k).mp hsub_lim
    have hev : ∀ᶠ n in atTop, y_seq (φ n) α = L_seq (φ n) (monomial α 1) := by
      filter_upwards [(hφ_mono.tendsto_atTop).eventually (hbound α)] with n hn
      exact hclamp_eq α _ hn
    exact hy_lim.congr' hev
  obtain ⟨L, hL_mon⟩ := linearMap_of_monomial_values (σ := σ) y
  have hlim : ∀ p : MvPolynomial σ ℝ, Tendsto (fun n ↦ L_seq (φ n) p) atTop (𝓝 (L p)) := fun p ↦ by
    have hsum_fn : (fun n ↦ L_seq (φ n) p) =
        fun n ↦ ∑ α ∈ p.support, p.coeff α * L_seq (φ n) (monomial α 1) := by
      ext n; exact linearMap_apply_eq_sum_monomial _ _
    rw [hsum_fn, linearMap_apply_eq_sum_monomial]
    refine tendsto_finsetSum p.support fun α _ ↦ ?_
    exact tendsto_const_nhds.mul (by simpa only [hL_mon α] using hlim_mon α)
  have hL1 : L 1 = 1 := tendsto_nhds_unique (hlim 1)
    (by simp_rw [h1]; exact tendsto_const_nhds)
  have hL_sq : ∀ g : MvPolynomial σ ℝ, 0 ≤ L (g ^ 2) := fun g ↦ by
    have hev : ∀ᶠ n in atTop, 0 ≤ L_seq (φ n) (g ^ 2) := by
      filter_upwards [(hr.comp hφ_mono.tendsto_atTop).eventually
          (eventually_ge_atTop g.totalDegree)] with n hn
      exact hsos (φ n) (g ^ 2) (isBoundedDegreeSOS_sq hn)
    exact ge_of_tendsto (hlim (g ^ 2)) hev
  exact ⟨L, φ, hφ_mono, hL1, hL_sq, hlim⟩

/-- A bounded nonnegative log-convex sequence satisfies `a 1 ≤ a 0`. -/
theorem logConvex_bounded_first_le_zero {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n)
    (ha_lc : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2)) {M : ℝ} (ha_bd : ∀ n, a n ≤ M) :
    a 1 ≤ a 0 := by
  by_contra! hlt
  have ha1_pos : 0 < a 1 := lt_of_le_of_lt (ha_nn 0) hlt
  have ha0_pos : 0 < a 0 := by
    refine lt_of_le_of_ne (ha_nn 0) fun h0 ↦ ?_
    have hsq := ha_lc 0
    rw [← h0, zero_mul] at hsq
    exact ha1_pos.ne' (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  let q : ℝ := a 1 / a 0
  have hq_gt : 1 < q := (one_lt_div ha0_pos).mpr hlt
  have hratio : ∀ n : ℕ, q ≤ a (n + 1) / a n ∧ 0 < a n := fun n ↦ by
    induction n with
    | zero => exact ⟨le_rfl, ha0_pos⟩
    | succ n ih =>
      rcases ih with ⟨hr, hpos⟩
      have han1_pos : 0 < a (n + 1) := by
        have hmul : q * a n ≤ a (n + 1) := (le_div_iff₀ hpos).mp hr
        exact lt_of_lt_of_le (mul_pos (by linarith) hpos) hmul
      have hnext : a (n + 1) / a n ≤ a (n + 2) / a (n + 1) := by
        rw [div_le_div_iff₀ hpos han1_pos, ← sq, mul_comm (a (n + 2)) (a n)]
        exact ha_lc n
      exact ⟨hr.trans hnext, han1_pos⟩
  have hgeom : ∀ n : ℕ, a 0 * q ^ n ≤ a n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : q * a n ≤ a (n + 1) := (le_div_iff₀ (hratio n).2).mp (hratio n).1
      calc a 0 * q ^ (n + 1) = q * (a 0 * q ^ n) := by rw [pow_succ]; ring
        _ ≤ q * a n := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ a (n + 1) := hstep
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (max M 0 / a 0 + 1) hq_gt
  have h1 : a 0 * q ^ N ≤ a N := hgeom N
  have h2 : a N ≤ M := ha_bd N
  have h3 : max M 0 < a 0 * (max M 0 / a 0 + 1) := by
    rw [mul_add, mul_div_cancel₀ _ ha0_pos.ne', mul_one]
    linarith
  have h4 : a 0 * (max M 0 / a 0 + 1) < a 0 * q ^ N :=
    mul_lt_mul_of_pos_left hN ha0_pos
  linarith [le_max_left M 0]

end SeparationAndCluster

end Optimization.SumOfSquares
