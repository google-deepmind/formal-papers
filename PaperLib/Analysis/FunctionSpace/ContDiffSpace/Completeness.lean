module

public import PaperLib.Analysis.FunctionSpace.ContDiffSpace.Basic

import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Completeness of `C^m(U, F)` Spaces on Compact Convex Domains

When `F` is a Banach space and `U : Set E` is a compact convex subset of a real normed space `E`
(with `(interior U).Nonempty` when `m ≥ 1`), `PaperLib.ContDiffCompactMap m U F` is complete:
1. For `m = 0`, completeness follows by isometric identification with `U →ᵇ F`.
2. For `m ≥ 1`, uniform convergence of each derivative field `derivWithin k` (`0 ≤ k ≤ m`) yields
   continuous limit fields `g k` on `U`, Fréchet differentiability on `interior U` via
   `hasFDerivAt_of_tendstoUniformlyOn`, extension to `U = closure (interior U)` via
   `hasFDerivWithinAt_closure_of_tendsto_fderiv`, and a formal Taylor series
   `HasFTaylorSeriesUpToOn` whose `C^m` restriction is the `PaperLib.ContDiffCompactMap` limit.

## Main results

* `PaperLib.ContDiffCompactMap.instCompleteSpace`: completeness of
  `PaperLib.ContDiffCompactMap m U F` on compact convex sets (with nonempty interior when `m ≥ 1`)
  when `F` is complete.

## References

* H. Brézis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010, doi:10.1007/978-0-387-70914-7.
* Jochen Schmid, Miltiadis Poursanidis, *Approximate solutions of convex semi-infinite
  optimization problems in finitely many iterations*, arXiv:2105.08417 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BoundedContinuousFunction ContDiff

namespace PaperLib

namespace ContDiffCompactMap

section Completeness

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem completeSpace_zero_order [CompleteSpace F] [CompactSpace U] :
    CompleteSpace (ContDiffCompactMap 0 U F) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  let J (g : ContDiffCompactMap 0 U F) : U →ᵇ F :=
    BoundedContinuousFunction.mkOfCompact g.toContinuousMap
  have hJ_dist (g₁ g₂ : ContDiffCompactMap 0 U F) : dist (J g₁) (J g₂) = dist g₁ g₂ := by
    have hsub : J g₁ - J g₂ = J (g₁ - g₂) := by
      ext u
      simp [J, toContinuousMap_apply]
    rw [dist_eq_norm, hsub, BoundedContinuousFunction.norm_mkOfCompact,
      ← norm_zero_order_eq_toContinuousMap, dist_eq_norm]
  have hCau : CauchySeq (fun n ↦ J (f n)) := by
    rw [Metric.cauchySeq_iff] at hf ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hf ε hε
    exact ⟨N, fun i hi j hj ↦ by rw [hJ_dist]; exact hN i hi j hj⟩
  obtain ⟨φ, hφ⟩ := cauchySeq_tendsto_of_complete hCau
  have hcont : ContDiffOn ℝ 0 (Function.extend Subtype.val (⇑φ) 0) U := by
    rw [contDiffOn_zero, continuousOn_iff_continuous_domRestrict]
    have hfun : U.domRestrict (Function.extend Subtype.val (⇑φ) 0) = ⇑φ := by
      ext u
      exact Subtype.val_injective.extend_apply ⇑φ 0 u
    rw [hfun]
    exact φ.continuous
  let g : ContDiffCompactMap 0 U F := ⟨φ, hcont⟩
  refine ⟨g, ?_⟩
  have hJg : J g = φ := by ext u; rfl
  rw [tendsto_iff_dist_tendsto_zero]
  have hdist : (fun n ↦ dist (f n) g) = fun n ↦ dist (J (f n)) φ := by
    ext n
    rw [← hJ_dist (f n) g, hJg]
  rw [hdist, ← tendsto_iff_dist_tendsto_zero]
  exact hφ

private theorem completeSpace_succ_order [CompleteSpace F] [CompactSpace U]
    [hconv : Fact (Convex ℝ U)] [hint : Fact ((m + 1) = 0 ∨ (interior U).Nonempty)] :
    CompleteSpace (ContDiffCompactMap (m + 1) U F) := by
  have hU_int : (interior U).Nonempty := hint.out.resolve_left (Nat.succ_ne_zero m)
  have hU_uniq : UniqueDiffOn ℝ U := uniqueDiffOn_convex hconv.out hU_int
  have hU_comp : IsCompact U := isCompact_iff_compactSpace.mpr inferInstance
  have hU_clos : closure (interior U) = U :=
    (hconv.out.closure_interior_eq_closure_of_nonempty_interior hU_int).trans
      hU_comp.isClosed.closure_eq
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  let D (k : ℕ) (g : ContDiffCompactMap (m + 1) U F) : U →ᵇ (E [×k]→L[ℝ] F) :=
    if hk : k ≤ m + 1 then
      BoundedContinuousFunction.mkOfCompact ⟨fun u ↦ g.derivWithin k u, g.continuous_derivWithin hk⟩
    else 0
  have hCau : ∀ k ≤ m + 1, CauchySeq (fun n ↦ D k (f n)) := fun k hk ↦ by
    rw [Metric.cauchySeq_iff] at hf ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hf ε hε
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    rw [dist_eq_norm]
    refine (BoundedContinuousFunction.norm_lt_iff_of_compact hε).mpr fun u ↦ ?_
    have heq : (D k (f i) - D k (f j)) u = (f i - f j).derivWithin k u := by
      simp [D, hk, derivWithin_sub hk]
    rw [heq]
    exact ((f i - f j).norm_derivWithin_le hk u).trans_lt
      (by simpa [dist_eq_norm] using hN i hi j hj)
  have hlim_ex : ∀ k ≤ m + 1, ∃ g : U →ᵇ (E [×k]→L[ℝ] F),
      Tendsto (fun n ↦ D k (f n)) atTop (𝓝 g) :=
    fun k hk ↦ cauchySeq_tendsto_of_complete (hCau k hk)
  choose g hg using hlim_ex
  let p (x : E) (k : ℕ) : E [×k]→L[ℝ] F :=
    if hk : k ≤ m + 1 then Function.extend Subtype.val (g k hk) 0 x else 0
  let flim : E → F := fun x ↦ (p x 0).curry0
  have hp_cont : ∀ k ≤ m + 1, ContinuousOn (fun x ↦ p x k) U := fun k hk ↦ by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : U.domRestrict (fun x ↦ p x k) = ⇑(g k hk) := by
      ext u v
      simp only [Set.domRestrict_apply, p, dite_eq_left hk, Subtype.val_injective.extend_apply]
    rw [hfun]
    exact (g k hk).continuous
  have hp_unif : ∀ k ≤ m + 1,
      TendstoUniformlyOn (fun n x ↦ iteratedFDerivWithin ℝ k
        (Function.extend Subtype.val (f n) 0) U x) (fun x ↦ p x k) atTop U := fun k hk ↦ by
    have ht := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (hg k hk)
    rw [Metric.tendstoUniformlyOn_iff]
    rw [Metric.tendstoUniformly_iff] at ht
    intro ε hε
    refine (ht ε hε).mono fun n hn x hx ↦ ?_
    have hn' := hn ⟨x, hx⟩
    have h1 : p x k = g k hk ⟨x, hx⟩ := by
      simp only [p, dite_eq_left hk]
      exact Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩
    have h2 : iteratedFDerivWithin ℝ k (Function.extend Subtype.val (f n) 0) U x =
        D k (f n) ⟨x, hx⟩ := by
      simp only [D, dite_eq_left hk, BoundedContinuousFunction.mkOfCompact_apply,
        ContinuousMap.coe_mk, derivWithin_def]
    rwa [h1, h2]
  have hp_fderiv_int : ∀ k < m + 1, ∀ y ∈ interior U,
      HasFDerivAt (fun x ↦ p x k) (p y (k + 1)).curryLeft y := fun k hk y hy ↦ by
    have hc :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F).isometry.uniformContinuous
    have hlim_cur : TendstoUniformlyOn
        (fun n x ↦ (iteratedFDerivWithin ℝ (k + 1)
          (Function.extend Subtype.val (f n) 0) U x).curryLeft)
        (fun x ↦ (p x (k + 1)).curryLeft) atTop (interior U) :=
      (hc.comp_tendstoUniformlyOn (hp_unif (k + 1) hk)).mono interior_subset
    refine hasFDerivAt_of_tendstoUniformlyOn
      (f := fun n x ↦ iteratedFDerivWithin ℝ k (Function.extend Subtype.val (f n) 0) U x)
      isOpen_interior hlim_cur ?_ ?_ hy
    · intro n z hz
      exact (((f n).contDiffOn.ftaylorSeriesWithin hU_uniq).fderivWithin k
        (by exact_mod_cast hk) z (interior_subset hz)).hasFDerivAt
        (mem_of_superset (isOpen_interior.mem_nhds hz) interior_subset)
    · intro z hz
      exact (hp_unif k hk.le).tendsto_at (interior_subset hz)
  have hp_taylor : HasFTaylorSeriesUpToOn ((m + 1 : ℕ) : WithTop ℕ∞) flim p U := by
    constructor
    · intro x _
      rfl
    · intro k hk x hx
      have hkn : k < m + 1 := by exact_mod_cast hk
      have hdiff_int : DifferentiableOn ℝ (fun z ↦ p z k) (interior U) := fun z hz ↦
        (hp_fderiv_int k hkn z hz).differentiableAt.differentiableWithinAt
      have hcont_clos : ∀ z ∈ closure (interior U),
          ContinuousWithinAt (fun w ↦ p w k) (interior U) z := fun z hz ↦
        ((hp_cont k hkn.le) z (hU_clos ▸ hz)).mono interior_subset
      have htend : Tendsto (fun z ↦ fderiv ℝ (fun w ↦ p w k) z) (𝓝[interior U] x)
          (𝓝 (p x (k + 1)).curryLeft) := by
        have hcont_cur : ContinuousWithinAt (fun z ↦ (p z (k + 1)).curryLeft) (interior U) x :=
          (((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E)
            F).continuous.comp_continuousOn (hp_cont (k + 1) hkn)) x hx).mono interior_subset
        refine hcont_cur.tendsto.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact (hp_fderiv_int k hkn z hz).fderiv.symm
      rw [← hU_clos]
      exact hasFDerivWithinAt_closure_of_tendsto_fderiv hdiff_int hconv.out.interior
        isOpen_interior hcont_clos htend
    · intro k hk
      exact hp_cont k (by exact_mod_cast hk)
  let f_res : ContDiffCompactMap (m + 1) U F :=
    mkOfContDiffOn (m + 1) U hp_taylor.contDiffOn
  refine ⟨f_res, ?_⟩
  have hderiv_res : ∀ (k : ℕ) (hk : k ≤ m + 1) (u : U),
      f_res.derivWithin k u = g k hk u := fun k hk u ↦ by
    dsimp only [f_res]
    rw [derivWithin_mkOfContDiffOn]
    have heq := hp_taylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k)
      (by exact_mod_cast hk) hU_uniq u.property
    rw [← heq]
    simp only [p, dite_eq_left hk]
    exact Subtype.val_injective.extend_apply _ _ u
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hterm : ∀ k ∈ Finset.range (m + 2),
      Tendsto (fun n ↦ sSup ((fun u : U ↦ ‖(f n - f_res).derivWithin k u‖) '' Set.univ))
        atTop (𝓝 0) := fun k hk ↦ by
    have hkm : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have heq : (fun n ↦ sSup ((fun u : U ↦ ‖(f n - f_res).derivWithin k u‖) '' Set.univ)) =
        fun n ↦ dist (D k (f n)) (g k hkm) := by
      ext n
      rw [dist_eq_norm, BoundedContinuousFunction.norm_eq_iSup_norm]
      have hpt : (fun u : U ↦ ‖(f n - f_res).derivWithin k u‖) =
          fun u : U ↦ ‖(D k (f n) - g k hkm) u‖ := by
        ext u
        rw [derivWithin_sub hkm, hderiv_res k hkm u]
        simp [D, hkm]
      rw [hpt]
      have hset : (fun u : U ↦ ‖(D k (f n) - g k hkm) u‖) '' Set.univ =
          Set.range (fun u : U ↦ ‖(D k (f n) - g k hkm) u‖) := by
        ext y; simp
      rw [hset, iSup]
    rw [heq]
    exact tendsto_iff_dist_tendsto_zero.mp (hg k hkm)
  have hsum := tendsto_finsetSum (Finset.range (m + 2)) hterm
  simpa only [Finset.sum_const_zero, ← norm_def] using hsum

/-- `ContDiffCompactMap m U F` is complete whenever `F` is complete, `U` is compact convex, and
(when `m ≥ 1`) `U` has nonempty interior. -/
instance instCompleteSpace [CompleteSpace F] [CompactSpace U] [Fact (Convex ℝ U)]
    [Fact (m = 0 ∨ (interior U).Nonempty)] : CompleteSpace (ContDiffCompactMap m U F) := by
  cases m with
  | zero => exact completeSpace_zero_order
  | succ m => exact completeSpace_succ_order

end Completeness

end ContDiffCompactMap

end PaperLib
