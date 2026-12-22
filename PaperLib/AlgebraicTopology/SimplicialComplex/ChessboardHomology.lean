/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Chessboard
public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import PaperLib.AlgebraicTopology.SimplicialComplex.Orientability
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap
public import TauCeti.AlgebraicTopology.Singular.BettiNumber

import PaperLib.AlgebraicTopology.SimplicialComplex.NerveTheorem
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.Defs
import Mathlib.Order.WellFoundedSet
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex

/-!
# Low-Degree Homology, Betti Numbers, and Fundamental Cycles of Chessboard Complexes

This module develops the homological theory of chessboard complexes $\Delta_{m, k}$
(`chessboardComplex m k`), together with general simplicial-homology tools:

1. **Skeletal homology invariance and general homology criteria**: for every $q < d$ and ring $R$,
   $H_q(\lvert K^{(d)} \rvert; R) \cong H_q(\lvert K \rvert; R)$ (`singularHomologySkeletonIso`),
   yielding low-degree homology equivalence with star-cover subcomplexes
   (`chessboardStarCoverSubcomplexSingularHomologyIso`); $\beta_0(K; \mathbb{F}) = 1$ under
   `1`-skeleton connectedness (`bettiNumber_zero_eq_one_of_oneSkeleton_connected`); positive
   rational Betti numbers force non-vanishing integral homology
   (`not_isZero_singularHomology_int_of_bettiNumber_rat_pos`); and a basepoint `1`-chain
   contraction criterion for simplicial $H_1$ vanishing
   (`ker_boundary_zero_le_range_of_basepoint_fill`).
2. **Vanishing of $H_1(\lvert \Delta_{m, k} \rvert; R)$**: for all $m \ge 3$, $k \ge 3$ with
   $m + k \ge 8$ and every ring $R$, every `4`-cycle in `chessboardGraph m k` is a `2`-boundary
   and $H_1(\lvert \Delta_{m, k} \rvert; R) = 0$ (`isZero_singularHomology_one_chessboardComplex`).
3. **Fundamental $d$-cycle of $\Delta_{d + 2,\, d + 1}$**: for all $d \ge 1$ and nontrivial rings
   $R$, `chessboardFundCycle d R` is a nonzero top-dimensional $d$-cycle, proving
   $H_d(\lvert \Delta_{d + 2,\, d + 1} \rvert; R) \neq 0$ and
   $H_d(\lvert \Delta_{d + 1,\, d + 2} \rvert; R) \neq 0$.
4. **Sharp low-degree Betti numbers and integral non-vanishing**: non-vanishing of integral $H_1$
   on $\Delta_{2, k}$, $\Delta_{k, 2}$ ($k \ge 3$), $\Delta_{3, 3}$, $\Delta_{4, 3}$, and
   $\Delta_{3, 4}$; exact $\beta_2(\lvert \Delta_{m, 3} \rvert; \mathbb{F}) = m(m - 2)(m - 4) - 1$
   for $m \ge 5$; and non-vanishing of integral $H_2$ on $\Delta_{m, 3}$ and $\Delta_{3, k}$ for
   all $m, k \ge 4$.

## Main declarations

- `AbstractSimplicialComplex.isIso_orderedSimplicialChainComplexMap_skeleton_homology`,
  `AbstractSimplicialComplex.isIso_singularHomology_map_skeleton`,
  `AbstractSimplicialComplex.singularHomologySkeletonIso`,
  `AbstractSimplicialComplex.chessboardStarCoverSubcomplexSingularHomologyIso`,
  `AbstractSimplicialComplex.bettiNumber_zero_eq_one_of_oneSkeleton_connected`,
  `AbstractSimplicialComplex.nontrivial_orderedSimplicialHomology_int_of_bettiNumber_rat_pos`,
  `AbstractSimplicialComplex.not_isZero_singularHomology_int_of_bettiNumber_rat_pos`,
  `AbstractSimplicialComplex.ker_boundary_zero_le_range_of_basepoint_fill`.
- `AbstractSimplicialComplex.chessboardComplexLex`,
  `AbstractSimplicialComplex.isZero_singularHomology_one_chessboardComplex`,
  `AbstractSimplicialComplex.bettiNumber_one_chessboardComplexLex_eq_zero`,
  `AbstractSimplicialComplex.bettiNumber_one_realization_chessboardComplex_eq_zero`.
- `AbstractSimplicialComplex.chessboardFundCycle`,
  `AbstractSimplicialComplex.outBoundary_chessboardFundCycle`,
  `AbstractSimplicialComplex.chessboardFundCycle_ne_zero`,
  `AbstractSimplicialComplex.not_isZero_singularHomology_chessboardComplex_succ`,
  `AbstractSimplicialComplex.not_isZero_singularHomology_chessboardComplex_succ_symm`.
- `AbstractSimplicialComplex.not_isZero_singularHomology_one_chessboardComplex_two_left`,
  `AbstractSimplicialComplex.not_isZero_singularHomology_one_chessboardComplex_two_right`,
  `AbstractSimplicialComplex.not_isZero_singularHomology_one_chessboardComplex_three_three`,
  `AbstractSimplicialComplex.not_isZero_singularHomology_one_chessboardComplex_four_three`,
  `AbstractSimplicialComplex.not_isZero_singularHomology_one_chessboardComplex_three_four`,
  `AbstractSimplicialComplex.bettiNumber_two_chessboardComplexLex_three_right`,
  `AbstractSimplicialComplex.bettiNumber_two_realization_chessboardComplex_three_right`,
  `AbstractSimplicialComplex.not_isZero_singularHomology_two_chessboardComplex_three_right`,
  `AbstractSimplicialComplex.not_isZero_singularHomology_two_chessboardComplex_three_left`.

## References

* Nicholas Wawrykow, *Homology Generators and Relations for the Ordered Configuration Space of a
  Star Graph*, arXiv:2401.13821 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

universe u v

open CategoryTheory Limits AlgebraicTopology TauCeti.SetLike PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

/-! ### 1. Skeletal homology invariance and general homology criteria -/

section SkeletonHomology

private lemma isIso_orderedSimplicialChainComplexMap_skeleton_f {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] {d n : ℕ} (hnd : n ≤ d) :
    IsIso ((TauCeti.orderedSimplicialChainComplexMap R
      (SimplicialMap.inclusion (K.skeleton_le d))).f n) := by
  let incl := SimplicialMap.inclusion (K.skeleton_le d)
  have hincl_inj : ∀ c : RealizationCell (K.skeleton d) n, Set.InjOn incl (↑c.val.val : Set ι) :=
    fun _ _ _ _ _ h ↦ by simpa [incl] using h
  let eCell : RealizationCell (K.skeleton d) n ≃ RealizationCell K n :=
    { toFun := fun c ↦ c.map incl (hincl_inj c)
      invFun := fun c ↦ ⟨⟨c.val.val, mem_skeleton.mpr ⟨c.val.property, by omega⟩⟩, c.property⟩
      left_inv := fun c ↦ RealizationCell.ext (by
        dsimp only
        rw [RealizationCell.map_face]
        simp [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply, incl])
      right_inv := fun c ↦ RealizationCell.ext (by
        dsimp only
        rw [RealizationCell.map_face]
        simp [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply, incl]) }
  have hmap_eq : TauCeti.OrderedSimplicialChain.map R incl n =
      (Finsupp.domLCongr eCell : TauCeti.OrderedSimplicialChain (K.skeleton d) R n ≃ₗ[R]
        TauCeti.OrderedSimplicialChain K R n).toLinearMap := by
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      LinearEquiv.coe_toLinearMap, Finsupp.domLCongr_single]
    have hsm : StrictMonoOn incl (↑c.val.val : Set ι) := fun _ _ _ _ hlt ↦ by simpa [incl] using hlt
    exact TauCeti.OrderedSimplicialChain.map_single_of_strictMonoOn incl c hsm 1
  rw [TauCeti.orderedSimplicialChainComplexMap_f, hmap_eq]
  have : IsIso (ModuleCat.ofHom (Finsupp.domLCongr eCell :
      TauCeti.OrderedSimplicialChain (K.skeleton d) R n ≃ₗ[R]
        TauCeti.OrderedSimplicialChain K R n).toLinearMap) :=
    inferInstanceAs (IsIso (Finsupp.domLCongr eCell :
      TauCeti.OrderedSimplicialChain (K.skeleton d) R n ≃ₗ[R]
        TauCeti.OrderedSimplicialChain K R n).toModuleIso.hom)
  infer_instance

/-- **Skeletal invariance of ordered simplicial homology.** For any `q < d` and any ring `R`, the
inclusion `K.skeleton d ≤ K` induces an isomorphism on degree-`q` ordered simplicial homology. -/
theorem isIso_orderedSimplicialChainComplexMap_skeleton_homology {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] {q d : ℕ} (hqd : q < d) :
    IsIso (HomologicalComplex.homologyMap
      (TauCeti.orderedSimplicialChainComplexMap R
        (SimplicialMap.inclusion (K.skeleton_le d))) q) := by
  let φ := TauCeti.orderedSimplicialChainComplexMap R
    (SimplicialMap.inclusion (K.skeleton_le d))
  have hprev_le : (ComplexShape.down ℕ).prev q ≤ d := by
    have : (ComplexShape.down ℕ).prev q = q + 1 := (ComplexShape.down ℕ).prev_eq' rfl
    omega
  have hnext_le : (ComplexShape.down ℕ).next q ≤ d := by
    cases q with
    | zero =>
      have : (ComplexShape.down ℕ).next 0 = 0 :=
        (ComplexShape.down ℕ).next_eq_self 0 (by simp)
      omega
    | succ m =>
      have : (ComplexShape.down ℕ).next (m + 1) = m := (ComplexShape.down ℕ).next_eq' rfl
      omega
  have h1 : IsIso (φ.f ((ComplexShape.down ℕ).prev q)) :=
    isIso_orderedSimplicialChainComplexMap_skeleton_f K R hprev_le
  have h2 : IsIso (φ.f q) := isIso_orderedSimplicialChainComplexMap_skeleton_f K R hqd.le
  have h3 : IsIso (φ.f ((ComplexShape.down ℕ).next q)) :=
    isIso_orderedSimplicialChainComplexMap_skeleton_f K R hnext_le
  let fSc := (HomologicalComplex.shortComplexFunctor _ _ q).map φ
  let isoSc : (HomologicalComplex.shortComplexFunctor _ _ q).obj
        (TauCeti.orderedSimplicialChainComplex (K.skeleton d) R) ≅
      (HomologicalComplex.shortComplexFunctor _ _ q).obj
        (TauCeti.orderedSimplicialChainComplex K R) :=
    ShortComplex.isoMk (@asIso _ _ _ _ fSc.τ₁ h1) (@asIso _ _ _ _ fSc.τ₂ h2)
      (@asIso _ _ _ _ fSc.τ₃ h3) fSc.comm₁₂ fSc.comm₂₃
  have : IsIso fSc := by
    have heq : fSc = isoSc.hom := rfl
    rw [heq]; infer_instance
  exact inferInstanceAs (IsIso (ShortComplex.homologyMap fSc))

private lemma isIso_singularHomology_map_skeleton_of_linearOrder {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type u) [Ring R] {q d : ℕ} (hqd : q < d) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
      (TopCat.ofHom (SimplicialMap.inclusion (K.skeleton_le d)).realizationMap)) := by
  let incl := SimplicialMap.inclusion (K.skeleton_le d)
  have hmono : ∀ n (c : RealizationCell (K.skeleton d) n), StrictMonoOn incl (↑c.val.val : Set ι) :=
    fun _ _ _ _ _ _ hlt ↦ by simpa [incl] using hlt
  have hnat := orderedSimplicialHomologyIsoSingularHomology_hom_naturality incl hmono R q
  have : IsIso (HomologicalComplex.homologyMap
      (TauCeti.orderedSimplicialChainComplexMap R incl) q) :=
    isIso_orderedSimplicialChainComplexMap_skeleton_homology K R hqd
  have hfac : ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
        (TopCat.ofHom incl.realizationMap) =
      (TauCeti.orderedSimplicialHomologyIsoSingularHomology (K.skeleton d) R q).inv ≫
        HomologicalComplex.homologyMap (TauCeti.orderedSimplicialChainComplexMap R incl) q ≫
          (TauCeti.orderedSimplicialHomologyIsoSingularHomology K R q).hom := by
    rw [hnat, Iso.inv_hom_id_assoc]
  rw [hfac]
  infer_instance

/-- **Skeletal invariance of singular homology.** For any abstract simplicial complex `K` on `ι`,
any ring `R : Type u`, and `q < d`, the inclusion `Realization (K.skeleton d) → Realization K`
induces an isomorphism on `q`-th singular homology with coefficients in `R`. -/
theorem isIso_singularHomology_map_skeleton {ι : Type u} [dι : DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (R : Type u) [Ring R] {q d : ℕ} (hqd : q < d) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
      (TopCat.ofHom (SimplicialMap.inclusion (K.skeleton_le d)).realizationMap)) := by
  classical
  let hlo : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have h := @isIso_singularHomology_map_skeleton_of_linearOrder ι hlo K R _ q d hqd
  have hdec : hlo.toDecidableEq = dι := Subsingleton.elim _ _
  have hmap : @SimplicialMap.realizationMap ι ι hlo.toDecidableEq (K.skeleton d) K
      (@SimplicialMap.inclusion ι _ _ hlo.toDecidableEq (K.skeleton_le d)) =
      (SimplicialMap.inclusion (K.skeleton_le d)).realizationMap := by
    cases hdec; rfl
  rwa [hmap] at h

/-- Canonical isomorphism `H_q(|K.skeleton d|; R) ≅ H_q(|K|; R)` for `q < d`, induced by the
skeletal inclusion. -/
def singularHomologySkeletonIso {ι : Type u} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (R : Type u) [Ring R] {q d : ℕ} (hqd : q < d) :
    ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (K.skeleton d))) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization K)) :=
  @asIso _ _ _ _ _ (isIso_singularHomology_map_skeleton K R hqd)

/-- **Low-degree singular homology equivalence with the star-cover subcomplex.** Whenever
`q < d` and `d + 1 < m` (in particular, `q ≤ 2` for `d = 3` and `5 ≤ m`), the star-cover
subcomplex has canonically isomorphic `q`-th singular homology to `chessboardComplex m k` over
any ring `R : Type`. -/
def chessboardStarCoverSubcomplexSingularHomologyIso {m k d q : ℕ} (hm : 2 ≤ m) (hdm : d + 1 < m)
    (hqd : q < d) (j₀ : Fin k) (R : Type) [Ring R] :
    ((singularHomologyFunctor.{0} (ModuleCat.{0} R) q).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (chessboardStarCoverSubcomplex m k hm j₀))) ≅
      ((singularHomologyFunctor.{0} (ModuleCat.{0} R) q).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (chessboardComplex m k))) :=
  (singularHomologySkeletonIso (chessboardStarCoverSubcomplex m k hm j₀) R hqd).symm ≪≫
    eqToIso (congrArg
      (fun K ↦ ((singularHomologyFunctor.{0} (ModuleCat.{0} R) q).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization K)))
      (skeleton_chessboardStarCoverSubcomplex_eq hm hdm j₀)) ≪≫
    singularHomologySkeletonIso (chessboardComplex m k) R hqd

end SkeletonHomology

section GeneralCriteria

/-- For any `K` with connected `1`-skeleton and any division ring `𝔽`, `β_0(K; 𝔽) = 1`. -/
theorem bettiNumber_zero_eq_one_of_oneSkeleton_connected {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (𝔽 : Type v) [DivisionRing 𝔽]
    (hconn : K.oneSkeleton.Connected) : K.bettiNumber 𝔽 0 = 1 := by
  obtain ⟨v₀⟩ := hconn.nonempty
  let ε : TauCeti.OrderedSimplicialChain K 𝔽 0 →ₗ[𝔽] 𝔽 :=
    Finsupp.linearCombination 𝔽 (fun _ ↦ (1 : 𝔽))
  have hadj_mem : ∀ {a b : ι}, K.oneSkeleton.Adj a b →
      Finsupp.single (RealizationCell.vertex K b) (1 : 𝔽) -
        Finsupp.single (RealizationCell.vertex K a) 1 ∈
        LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 0) := by
    intro a b hab
    have hmem : ({a, b} : Finset ι) ∈ K := (oneSkeleton_adj.mp hab).2
    rcases lt_or_gt_of_ne hab.ne with hlt | hgt
    · have hins : insert b (RealizationCell.vertex K a).val.val ∈ K := by
        simpa [Finset.pair_comm] using hmem
      have hlt' : ∀ u ∈ (RealizationCell.vertex K a).val.val, u < b := by
        intro u hu; rw [RealizationCell.vertex_val, Finset.mem_singleton] at hu; exact hu ▸ hlt
      let e : RealizationCell K 1 := (RealizationCell.vertex K a).cone b hlt' hins
      refine ⟨Finsupp.single e 1, ?_⟩
      have hf0 : e.face 0 = RealizationCell.vertex K b :=
        RealizationCell.face_cone_zero _ b hlt' hins
      have hf1 : e.face 1 = RealizationCell.vertex K a :=
        RealizationCell.face_cone_last _ b hlt' hins
      rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two, hf0, hf1]
      simp [sub_eq_add_neg]
    · have hins : insert a (RealizationCell.vertex K b).val.val ∈ K := by simpa using hmem
      have hlt' : ∀ u ∈ (RealizationCell.vertex K b).val.val, u < a := by
        intro u hu; rw [RealizationCell.vertex_val, Finset.mem_singleton] at hu; exact hu ▸ hgt
      let e : RealizationCell K 1 := (RealizationCell.vertex K b).cone a hlt' hins
      refine ⟨-Finsupp.single e 1, ?_⟩
      have hf0 : e.face 0 = RealizationCell.vertex K a :=
        RealizationCell.face_cone_zero _ a hlt' hins
      have hf1 : e.face 1 = RealizationCell.vertex K b :=
        RealizationCell.face_cone_last _ a hlt' hins
      rw [map_neg, TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two, hf0, hf1]
      simp [sub_eq_add_neg]
  have hwalk_mem : ∀ {a b : ι}, K.oneSkeleton.Walk a b →
      Finsupp.single (RealizationCell.vertex K b) (1 : 𝔽) -
        Finsupp.single (RealizationCell.vertex K a) 1 ∈
        LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 0) := by
    intro a b p
    induction p with
    | nil => simp
    | @cons u v w huv _ ih =>
      have hsum : Finsupp.single (RealizationCell.vertex K w) (1 : 𝔽) -
          Finsupp.single (RealizationCell.vertex K u) 1 =
          (Finsupp.single (RealizationCell.vertex K w) 1 -
            Finsupp.single (RealizationCell.vertex K v) 1) +
          (Finsupp.single (RealizationCell.vertex K v) 1 -
            Finsupp.single (RealizationCell.vertex K u) 1) := by abel
      rw [hsum]
      exact Submodule.add_mem _ ih (hadj_mem huv)
  have hrange : LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 0) =
      LinearMap.ker ε := by
    apply le_antisymm
    · rw [LinearMap.range_le_ker_iff]
      exact TauCeti.OrderedSimplicialChain.augmentation_comp_boundary 𝔽
    · intro z hz
      rw [LinearMap.mem_ker] at hz
      have hdecomp : z = ε z • Finsupp.single (RealizationCell.vertex K v₀) 1 +
          ∑ c ∈ z.support, z c •
            (Finsupp.single c 1 - Finsupp.single (RealizationCell.vertex K v₀) 1) := by
        classical
        have hε : ε z = ∑ c ∈ z.support, z c := by
          simp [ε, Finsupp.linearCombination_apply, Finsupp.sum]
        rw [hε, Finset.sum_smul]
        conv_lhs => rw [← z.sum_single]
        simp only [Finsupp.sum, smul_sub, Finset.sum_sub_distrib, Finsupp.smul_single,
          smul_eq_mul, mul_one]
        abel
      rw [hz, zero_smul, zero_add] at hdecomp
      rw [hdecomp]
      refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ ?_
      rw [c.eq_vertex]
      exact hwalk_mem (hconn v₀ (c.vertexEmbedding 0)).some
  have hsurj : Function.Surjective ε := fun a ↦
    ⟨Finsupp.single (RealizationCell.vertex K v₀) a, by simp [ε]⟩
  have hker_out : LinearMap.ker (K.orderedOutBoundary 𝔽 0) = ⊤ := by ext x; simp
  let eTop : (LinearMap.ker (K.orderedOutBoundary 𝔽 0) : Type (max u v)) ≃ₗ[𝔽]
      TauCeti.OrderedSimplicialChain K 𝔽 0 :=
    { toFun := Subtype.val
      invFun := fun z ↦ ⟨z, hker_out ▸ Submodule.mem_top⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eHom : K.SimplicialHomology 𝔽 0 ≃ₗ[𝔽] 𝔽 :=
    (Submodule.Quotient.equiv _ (LinearMap.ker ε) eTop (by
      ext x
      rw [Submodule.mem_map, LinearMap.mem_ker]
      refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ⟨⟨x, hker_out ▸ Submodule.mem_top⟩, ?_, rfl⟩⟩
      · rw [Submodule.mem_comap, Submodule.coe_subtype, hrange, LinearMap.mem_ker] at hy
        exact hxy ▸ hy
      · rw [Submodule.mem_comap, Submodule.coe_subtype, hrange, LinearMap.mem_ker]; exact hx)).trans
      (ε.quotKerEquivOfSurjective hsurj)
  rw [bettiNumber_def, eHom.finrank_eq, Module.finrank_self]

private lemma mapRange_intCast_boundary {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (n : ℕ) (w : TauCeti.OrderedSimplicialChain K ℤ (n + 1)) :
    Finsupp.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero
        (TauCeti.OrderedSimplicialChain.boundary ℤ n w) =
      TauCeti.OrderedSimplicialChain.boundary ℚ n
        (Finsupp.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero w) := by
  let f : TauCeti.OrderedSimplicialChain K ℤ (n + 1) →+ TauCeti.OrderedSimplicialChain K ℚ n :=
    (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)).comp
      (TauCeti.OrderedSimplicialChain.boundary (K := K) ℤ n).toAddMonoidHom
  let g : TauCeti.OrderedSimplicialChain K ℤ (n + 1) →+ TauCeti.OrderedSimplicialChain K ℚ n :=
    (TauCeti.OrderedSimplicialChain.boundary (K := K) ℚ n).toAddMonoidHom.comp
      (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ))
  suffices h : f = g from DFunLike.congr_fun h w
  refine Finsupp.addHom_ext fun c a ↦ ?_
  simp only [f, g, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single, Int.coe_castAddHom,
    TauCeti.OrderedSimplicialChain.boundary_single, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ext d
  simp [Finsupp.single_apply]

/-- **Clearing denominators: positive rational Betti number implies nontrivial integral homology.**
If `0 < K.bettiNumber ℚ q`, then `(TauCeti.orderedSimplicialChainComplex K ℤ).homology q` is
nontrivial. -/
theorem nontrivial_orderedSimplicialHomology_int_of_bettiNumber_rat_pos {ι : Type u}
    [LinearOrder ι] {K : AbstractSimplicialComplex ι} {q : ℕ} (hpos : 0 < K.bettiNumber ℚ q) :
    Nontrivial ((TauCeti.orderedSimplicialChainComplex K ℤ).homology q) := by
  classical
  have hnt : Nontrivial (K.SimplicialHomology ℚ q) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    rw [bettiNumber_def, Module.finrank_zero_of_subsingleton] at hpos
    omega
  obtain ⟨x, hx0⟩ := exists_ne (0 : K.SimplicialHomology ℚ q)
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hnot_bdry : z ∉ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℚ q) := by
    intro hmem
    exact hx0 ((Submodule.Quotient.mk_eq_zero _).mpr hmem)
  let N : ℕ := ∏ c ∈ z.support, (z c).den
  have hNpos : 0 < N := Finset.prod_pos fun c _ ↦ (z c).den_pos
  have hNne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  let zZ : TauCeti.OrderedSimplicialChain K ℤ q :=
    Finsupp.onFinset z.support (fun c ↦ if c ∈ z.support then
      (z c).num * ((N / (z c).den : ℕ) : ℤ) else 0) fun c hc ↦ by
        by_contra hnc; exact hc (by simp [hnc])
  have hcast : Finsupp.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero zZ = (N : ℚ) • z := by
    ext c
    simp only [Finsupp.mapRange_apply, smul_apply, smul_eq_mul, zZ,
      Finsupp.onFinset_apply]
    split_ifs with hc
    · have hdvd : (z c).den ∣ N := Finset.dvd_prod_of_mem (fun a ↦ (z a).den) hc
      have hden0 : ((z c).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (z c).den_pos.ne'
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden0,
        ← mul_div_assoc, mul_comm ((z c).num : ℚ), mul_div_assoc, Rat.num_div_den]
    · rw [Int.cast_zero, Finsupp.notMem_support_iff.mp hc, mul_zero]
  have houtZ : K.outBoundary ℤ q zZ = 0 := by
    cases q with
    | zero => simp
    | succ m =>
      have hinj : Function.Injective
          (Finsupp.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero :
            TauCeti.OrderedSimplicialChain K ℤ m → TauCeti.OrderedSimplicialChain K ℚ m) :=
        Finsupp.mapRange_injective (Int.cast : ℤ → ℚ) Int.cast_zero Int.cast_injective
      apply hinj
      rw [outBoundary_succ, mapRange_intCast_boundary, hcast, map_smul, Finsupp.mapRange_zero]
      have hz' : TauCeti.OrderedSimplicialChain.boundary (K := K) ℚ m z = 0 :=
        LinearMap.mem_ker.mp hz
      rw [hz', smul_zero]
  have hcls : K.cycleHomologyClass q zZ houtZ ≠ 0 := by
    rw [ne_eq, cycleHomologyClass_eq_zero_iff]
    rintro ⟨w, hw⟩
    apply hnot_bdry
    refine ⟨(N : ℚ)⁻¹ • Finsupp.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero w, ?_⟩
    rw [map_smul, ← mapRange_intCast_boundary, hw, hcast, smul_smul, inv_mul_cancel₀ hNne, one_smul]
  exact ⟨⟨K.cycleHomologyClass q zZ houtZ, 0, hcls⟩⟩

/-- Positive rational Betti number implies non-vanishing integral singular homology of the
geometric realization. -/
theorem not_isZero_singularHomology_int_of_bettiNumber_rat_pos {ι : Type} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {q : ℕ} (hpos : 0 < K.bettiNumber ℚ q) :
    ¬ IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Realization K))) := by
  intro hz
  have hord : IsZero ((TauCeti.orderedSimplicialChainComplex K ℤ).homology q) :=
    hz.of_iso (TauCeti.orderedSimplicialHomologyIsoSingularHomology K ℤ q)
  have _ := nontrivial_orderedSimplicialHomology_int_of_bettiNumber_rat_pos hpos
  obtain ⟨x, hx⟩ := exists_ne (0 : (TauCeti.orderedSimplicialChainComplex K ℤ).homology q)
  have hid := hord.eq_of_src (𝟙 _) 0
  exact hx (by simpa using ConcreteCategory.congr_hom hid x)

/-- **Basepoint contraction criterion for vanishing of simplicial $H_1$.** If `P : ι → C₁(K; R)`
satisfies `P (c.vertexEmbedding 0) + [c] - P (c.vertexEmbedding 1) ∈ im ∂₂` for every `1`-cell
`c` of `K`, then every `1`-cycle of `K` over `R` is a `2`-boundary. -/
theorem ker_boundary_zero_le_range_of_basepoint_fill {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (R : Type v) [Ring R]
    (P : ι → TauCeti.OrderedSimplicialChain K R 1)
    (hP : ∀ c : RealizationCell K 1,
      P (c.vertexEmbedding 0) + Finsupp.single c 1 - P (c.vertexEmbedding 1) ∈
        LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) R 1)) :
    LinearMap.ker (K.orderedOutBoundary R 1) ≤
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) R 1) := by
  let φ : TauCeti.OrderedSimplicialChain K R 0 →ₗ[R] TauCeti.OrderedSimplicialChain K R 1 :=
    Finsupp.linearCombination R fun c₀ ↦ P (c₀.vertexEmbedding 0)
  have hsingle : ∀ c : RealizationCell K 1,
      Finsupp.single c 1 - φ (TauCeti.OrderedSimplicialChain.boundary R 0 (Finsupp.single c 1)) ∈
        LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) R 1) := by
    intro c
    have hf0 : c.face 0 = RealizationCell.vertex K (c.vertexEmbedding 1) := by
      apply RealizationCell.ext
      rw [RealizationCell.face_val, RealizationCell.vertex_val, ← c.image_vertexEmbedding]
      ext x
      simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hx0, i, rfl⟩; fin_cases i <;> simp_all
      · rintro rfl; exact ⟨(c.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)).ne', 1, rfl⟩
    have hf1 : c.face 1 = RealizationCell.vertex K (c.vertexEmbedding 0) := by
      apply RealizationCell.ext
      rw [RealizationCell.face_val, RealizationCell.vertex_val, ← c.image_vertexEmbedding]
      ext x
      simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hx1, i, rfl⟩; fin_cases i <;> simp_all
      · rintro rfl; exact ⟨(c.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)).ne, 0, rfl⟩
    rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two, hf0, hf1]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      map_add, map_neg, φ, Finsupp.linearCombination_single, RealizationCell.vertexEmbedding_vertex]
    have hrew : Finsupp.single c (1 : R) - (P (c.vertexEmbedding 1) + -P (c.vertexEmbedding 0)) =
        P (c.vertexEmbedding 0) + Finsupp.single c 1 - P (c.vertexEmbedding 1) := by abel
    rw [hrew]; exact hP c
  intro z hz
  have hz0 : TauCeti.OrderedSimplicialChain.boundary R 0 z = 0 := LinearMap.mem_ker.mp hz
  have hsub : z - φ (TauCeti.OrderedSimplicialChain.boundary R 0 z) ∈
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) R 1) := by
    let ψ : TauCeti.OrderedSimplicialChain K R 1 →ₗ[R] TauCeti.OrderedSimplicialChain K R 1 :=
      LinearMap.id - φ.comp (TauCeti.OrderedSimplicialChain.boundary R 0)
    change ψ z ∈ _
    rw [← z.sum_single, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun c _ ↦ ?_
    rw [show Finsupp.single c (z c) = z c • Finsupp.single c 1 by simp, map_smul]
    exact Submodule.smul_mem _ _ (hsingle c)
  simpa [hz0] using hsub

private lemma isZero_orderedSimplicialHomology_of_ker_le_range {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (R : Type v) [Ring R] {q : ℕ}
    (h : LinearMap.ker (K.orderedOutBoundary R q) ≤
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) R q)) :
    IsZero ((TauCeti.orderedSimplicialChainComplex K R).homology q) := by
  have hsub_conc : Subsingleton (K.SimplicialHomology R q) := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Submodule.Quotient.eq]
    exact h (Submodule.sub_mem _ x.property y.property)
  have _ : Subsingleton ((TauCeti.orderedSimplicialChainComplex K R).homology q) :=
    (K.orderedSimplicialChainComplexHomologyEquiv R q).toEquiv.subsingleton
  rw [IsZero.iff_id_eq_zero]
  exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)

end GeneralCriteria

/-! ### 2. Lexicographically ordered chessboard complex -/

section ChessboardLex

/-- The chessboard complex `Δ_{m, k}` equipped with the canonical lexicographic linear order on
`Lex (Fin m × Fin k)`, avoiding any `LinearOrder` instance diamond on `Prod`. -/
def chessboardComplexLex (m k : ℕ) : AbstractSimplicialComplex (Lex (Fin m × Fin k)) :=
  (chessboardComplex m k).relabelEquiv toLex

/-- Definitional equation for `AbstractSimplicialComplex.chessboardComplexLex`. -/
theorem chessboardComplexLex_def (m k : ℕ) :
    chessboardComplexLex m k = (chessboardComplex m k).relabelEquiv toLex := by rfl

/-- Homeomorphism between `Realization (chessboardComplex m k)` and
`Realization (chessboardComplexLex m k)`. -/
def chessboardComplexLexHomeomorph (m k : ℕ) :
    Realization (chessboardComplex m k) ≃ₜ Realization (chessboardComplexLex m k) :=
  (chessboardComplex m k).relabelEquivHomeomorph toLex

instance instFiniteFaceChessboardComplexLex (m k : ℕ) :
    Finite (Face (chessboardComplexLex m k)) :=
  finite_faces_relabelEquiv (chessboardComplex m k) toLex (finite_faces_chessboardComplex m k)

@[simp]
theorem eulerChar_chessboardComplexLex (m k : ℕ) :
    (chessboardComplexLex m k).eulerChar = (chessboardComplex m k).eulerChar :=
  eulerChar_relabelEquiv (chessboardComplex m k) toLex

/-- Singular homology of `|chessboardComplex m k|` is isomorphic to the ordered simplicial
homology of `chessboardComplexLex m k`. -/
def chessboardSingularHomologyIsoOrdered (m k : ℕ) (R : Type) [Ring R] (q : ℕ) :
    ((singularHomologyFunctor.{0} (ModuleCat.{0} R) q).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (chessboardComplex m k))) ≅
      (TauCeti.orderedSimplicialChainComplex (chessboardComplexLex m k) R).homology q :=
  ((chessboardComplexLexHomeomorph m k).toHomotopyEquiv.singularHomologyIso
    (ModuleCat.of R R) q) ≪≫
    (TauCeti.orderedSimplicialHomologyIsoSingularHomology (chessboardComplexLex m k) R q).symm

/-- For `2 ≤ m`, `2 ≤ k`, `5 ≤ m + k`, `chessboardComplexLex m k` has `β_0 = 1`. -/
theorem bettiNumber_zero_chessboardComplexLex {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    (hmk : 5 ≤ m + k) (𝔽 : Type v) [DivisionRing 𝔽] :
    (chessboardComplexLex m k).bettiNumber 𝔽 0 = 1 :=
  bettiNumber_zero_eq_one_of_oneSkeleton_connected 𝔽
    (oneSkeleton_relabelEquiv_connected _ toLex (oneSkeleton_chessboardComplex_connected hm hk hmk))

private lemma card_le_right_of_mem_chessboardComplexLex {m k : ℕ}
    {σ : Finset (Lex (Fin m × Fin k))} (hσ : σ ∈ chessboardComplexLex m k) : σ.card ≤ k := by
  have h := card_le_right_of_mem_chessboardComplex ((mem_relabelEquiv_iff _ _ _).mp hσ)
  simpa using h

private lemma card_le_left_of_mem_chessboardComplexLex {m k : ℕ}
    {σ : Finset (Lex (Fin m × Fin k))} (hσ : σ ∈ chessboardComplexLex m k) : σ.card ≤ m := by
  have h := card_le_left_of_mem_chessboardComplex ((mem_relabelEquiv_iff _ _ _).mp hσ)
  simpa using h

end ChessboardLex

/-! ### 3. Vanishing of `H₁(|Δ_{m, k}|; R)` for `m ≥ 3`, `k ≥ 3`, `m + k ≥ 8` -/

section FirstHomologyVanishingHelpers

variable {m k : ℕ} (R : Type v) [Ring R]

private abbrev bdry1 :
    Submodule R (TauCeti.OrderedSimplicialChain (chessboardComplexLex m k) R 1) :=
  LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := chessboardComplexLex m k) R 1)

private lemma mkAdj {u v : Fin m × Fin k} (h1 : u.1 ≠ v.1) (h2 : u.2 ≠ v.2) :
    (chessboardGraph m k).Adj u v :=
  (chessboardGraph_adj m k u v).mpr ⟨h1, h2⟩

private def edgeChain (u v : Fin m × Fin k) :
    TauCeti.OrderedSimplicialChain (chessboardComplexLex m k) R 1 :=
  TauCeti.OrderedSimplicialChain.tupleChain R ![toLex u, toLex v]

private def triChain (u v w : Fin m × Fin k) :
    TauCeti.OrderedSimplicialChain (chessboardComplexLex m k) R 2 :=
  TauCeti.OrderedSimplicialChain.tupleChain R ![toLex u, toLex v, toLex w]

private lemma edgeChain_swap (u v : Fin m × Fin k) : edgeChain R v u = -edgeChain R u v := by
  have hcomp : ![toLex v, toLex u] = ![toLex u, toLex v] ∘ Equiv.swap (0 : Fin 2) 1 := by
    ext i; fin_cases i <;> rfl
  rw [edgeChain, hcomp, TauCeti.OrderedSimplicialChain.tupleChain_comp_perm,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  simp [edgeChain]

private lemma mem_chessboardComplexLex_image_triple {u v w : Fin m × Fin k}
    (huv : (chessboardGraph m k).Adj u v) (hvw : (chessboardGraph m k).Adj v w)
    (hwu : (chessboardGraph m k).Adj w u) :
    Finset.univ.image ![toLex u, toLex v, toLex w] ∈ chessboardComplexLex m k := by
  rw [chessboardComplexLex_def, mem_relabelEquiv_iff]
  have himg : (Finset.univ.image ![toLex u, toLex v, toLex w]).map toLex.symm.toEmbedding =
      {u, v, w} := by
    ext x
    simp only [Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨toLex x, ⟨0, rfl⟩, rfl⟩
      · exact ⟨toLex x, ⟨1, rfl⟩, rfl⟩
      · exact ⟨toLex x, ⟨2, rfl⟩, rfl⟩
  rw [himg, triple_mem_chessboardComplex_iff]
  exact ⟨Or.inr ((chessboardGraph_adj m k u v).mp huv),
    Or.inr ((chessboardGraph_adj m k u w).mp hwu.symm),
    Or.inr ((chessboardGraph_adj m k v w).mp hvw)⟩

private lemma triangle_mem_range_boundary {u v w : Fin m × Fin k}
    (huv : (chessboardGraph m k).Adj u v) (hvw : (chessboardGraph m k).Adj v w)
    (hwu : (chessboardGraph m k).Adj w u) :
    edgeChain R u v + edgeChain R v w + edgeChain R w u ∈
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary
        (K := chessboardComplexLex m k) R 1) := by
  refine ⟨triChain R u v w, ?_⟩
  rw [triChain, TauCeti.OrderedSimplicialChain.boundary_tupleChain
    (mem_chessboardComplexLex_image_triple huv hvw hwu), Fin.sum_univ_three]
  have h0 : ![toLex u, toLex v, toLex w] ∘ (0 : Fin 3).succAbove = ![toLex v, toLex w] := by
    ext i; fin_cases i <;> rfl
  have h1 : ![toLex u, toLex v, toLex w] ∘ (1 : Fin 3).succAbove = ![toLex u, toLex w] := by
    ext i; fin_cases i <;> rfl
  have h2 : ![toLex u, toLex v, toLex w] ∘ (2 : Fin 3).succAbove = ![toLex u, toLex v] := by
    ext i; fin_cases i <;> rfl
  rw [h0, h1, h2]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Fin.val_two, show (-1 : R) ^ 2 = 1 by simp]
  change edgeChain R v w + -edgeChain R u w + edgeChain R u v = _
  rw [← edgeChain_swap R u w]
  abel

private lemma cone_fourCycle_mem_range_boundary {v₀ v₁ v₂ v₃ p : Fin m × Fin k}
    (h01 : (chessboardGraph m k).Adj v₀ v₁) (h12 : (chessboardGraph m k).Adj v₁ v₂)
    (h23 : (chessboardGraph m k).Adj v₂ v₃) (h30 : (chessboardGraph m k).Adj v₃ v₀)
    (hp0 : (chessboardGraph m k).Adj p v₀) (hp1 : (chessboardGraph m k).Adj p v₁)
    (hp2 : (chessboardGraph m k).Adj p v₂) (hp3 : (chessboardGraph m k).Adj p v₃) :
    edgeChain R v₀ v₁ + edgeChain R v₁ v₂ + edgeChain R v₂ v₃ + edgeChain R v₃ v₀ ∈
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary
        (K := chessboardComplexLex m k) R 1) := by
  have t1 := triangle_mem_range_boundary R h01 hp1.symm hp0
  have t2 := triangle_mem_range_boundary R h12 hp2.symm hp1
  have t3 := triangle_mem_range_boundary R h23 hp3.symm hp2
  have t4 := triangle_mem_range_boundary R h30 hp0.symm hp3
  have hsum := Submodule.add_mem _ (Submodule.add_mem _ t1 t2) (Submodule.add_mem _ t3 t4)
  have heq : (edgeChain R v₀ v₁ + edgeChain R v₁ p + edgeChain R p v₀) +
      (edgeChain R v₁ v₂ + edgeChain R v₂ p + edgeChain R p v₁) +
      ((edgeChain R v₂ v₃ + edgeChain R v₃ p + edgeChain R p v₂) +
      (edgeChain R v₃ v₀ + edgeChain R v₀ p + edgeChain R p v₃)) =
      edgeChain R v₀ v₁ + edgeChain R v₁ v₂ + edgeChain R v₂ v₃ + edgeChain R v₃ v₀ := by
    rw [edgeChain_swap R v₁ p, edgeChain_swap R v₂ p, edgeChain_swap R v₃ p, edgeChain_swap R v₀ p]
    abel
  rwa [heq] at hsum

private lemma octahedron_fourCycle_mem_range_boundary {v₀ v₁ v₂ v₃ p q : Fin m × Fin k}
    (h01 : (chessboardGraph m k).Adj v₀ v₁) (h12 : (chessboardGraph m k).Adj v₁ v₂)
    (h23 : (chessboardGraph m k).Adj v₂ v₃) (h30 : (chessboardGraph m k).Adj v₃ v₀)
    (hp0 : (chessboardGraph m k).Adj p v₀) (hp1 : (chessboardGraph m k).Adj p v₁)
    (hp2 : (chessboardGraph m k).Adj p v₂) (hq2 : (chessboardGraph m k).Adj q v₂)
    (hq3 : (chessboardGraph m k).Adj q v₃) (hq0 : (chessboardGraph m k).Adj q v₀)
    (hpq : (chessboardGraph m k).Adj p q) :
    edgeChain R v₀ v₁ + edgeChain R v₁ v₂ + edgeChain R v₂ v₃ + edgeChain R v₃ v₀ ∈
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary
        (K := chessboardComplexLex m k) R 1) := by
  have t1 := triangle_mem_range_boundary R h01 hp1.symm hp0
  have t2 := triangle_mem_range_boundary R h12 hp2.symm hp1
  have t3 := triangle_mem_range_boundary R h23 hq3.symm hq2
  have t4 := triangle_mem_range_boundary R h30 hq0.symm hq3
  have t5 := triangle_mem_range_boundary R hp0.symm hpq hq0
  have t6 := triangle_mem_range_boundary R hq2.symm hpq.symm hp2
  have hsum := Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ t1 t2)
    (Submodule.add_mem _ t3 t4)) (Submodule.add_mem _ t5 t6)
  have heq : ((edgeChain R v₀ v₁ + edgeChain R v₁ p + edgeChain R p v₀) +
      (edgeChain R v₁ v₂ + edgeChain R v₂ p + edgeChain R p v₁)) +
      ((edgeChain R v₂ v₃ + edgeChain R v₃ q + edgeChain R q v₂) +
      (edgeChain R v₃ v₀ + edgeChain R v₀ q + edgeChain R q v₃)) +
      ((edgeChain R v₀ p + edgeChain R p q + edgeChain R q v₀) +
      (edgeChain R v₂ q + edgeChain R q p + edgeChain R p v₂)) =
      edgeChain R v₀ v₁ + edgeChain R v₁ v₂ + edgeChain R v₂ v₃ + edgeChain R v₃ v₀ := by
    rw [edgeChain_swap R v₁ p, edgeChain_swap R v₀ p, edgeChain_swap R v₂ p,
      edgeChain_swap R v₃ q, edgeChain_swap R v₂ q, edgeChain_swap R v₀ q, edgeChain_swap R q p]
    abel
  rwa [heq] at hsum

private lemma exists_notMem_finset {n : ℕ} (s : Finset (Fin n)) (hs : s.card < n) :
    ∃ a : Fin n, a ∉ s := by
  have hlt : s.card < (Finset.univ : Finset (Fin n)).card := by simpa using hs
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨a, ha⟩

private lemma exists_two_notMem_finset {n : ℕ} (s : Finset (Fin n)) (hs : s.card + 1 < n) :
    ∃ a b : Fin n, a ≠ b ∧ a ∉ s ∧ b ∉ s := by
  obtain ⟨a, ha⟩ := exists_notMem_finset s (by omega)
  have hs' : (insert a s).card < n := by rw [Finset.card_insert_of_notMem ha]; omega
  obtain ⟨b, hb⟩ := exists_notMem_finset (insert a s) hs'
  rw [Finset.mem_insert, not_or] at hb
  exact ⟨a, b, Ne.symm hb.1, ha, hb.2⟩

private lemma card_triple_le {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α).card ≤ 3 :=
  (Finset.card_insert_le a {b, c}).trans (Nat.add_le_add_right Finset.card_le_two 1)

private lemma card_quad_le {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α).card ≤ 4 :=
  (Finset.card_insert_le a {b, c, d}).trans (Nat.add_le_add_right (card_triple_le b c d) 1)

private lemma fourCycle_row_col (hmk : 8 ≤ m + k) {v₀ v₁ v₂ v₃ : Fin m × Fin k}
    (h01 : (chessboardGraph m k).Adj v₀ v₁) (h12 : (chessboardGraph m k).Adj v₁ v₂)
    (h23 : (chessboardGraph m k).Adj v₂ v₃) (h30 : (chessboardGraph m k).Adj v₃ v₀)
    (h02eq : v₀ ≠ v₂) (h13eq : v₁ ≠ v₃) (hr02 : v₀.1 = v₂.1) (hc13 : v₁.2 = v₃.2) :
    edgeChain R v₀ v₁ + edgeChain R v₁ v₂ + edgeChain R v₂ v₃ + edgeChain R v₃ v₀ ∈
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary
        (K := chessboardComplexLex m k) R 1) := by
  have h01' := (chessboardGraph_adj m k v₀ v₁).mp h01
  have h12' := (chessboardGraph_adj m k v₁ v₂).mp h12
  have h23' := (chessboardGraph_adj m k v₂ v₃).mp h23
  have h30' := (chessboardGraph_adj m k v₃ v₀).mp h30
  have h44_or : (4 ≤ m ∧ 4 ≤ k) ∨ 5 ≤ m ∨ 5 ≤ k := by omega
  rcases h44_or with ⟨hm4, hk4⟩ | hm5 | hk5
  · obtain ⟨r, hr⟩ := exists_notMem_finset ({v₀.1, v₁.1, v₃.1} : Finset (Fin m))
      ((card_triple_le _ _ _).trans_lt (by omega))
    obtain ⟨c, hc⟩ := exists_notMem_finset ({v₀.2, v₁.2, v₂.2} : Finset (Fin k))
      ((card_triple_le _ _ _).trans_lt (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr hc
    exact cone_fourCycle_mem_range_boundary R (p := (r, c)) h01 h12 h23 h30
      (mkAdj hr.1 hc.1) (mkAdj hr.2.1 hc.2.1) (mkAdj (hr02 ▸ hr.1) hc.2.2)
      (mkAdj hr.2.2 (hc13 ▸ hc.2.1))
  · obtain ⟨ra, rb, hrab, hra, hrb⟩ := exists_two_notMem_finset
      ({v₀.1, v₁.1, v₃.1} : Finset (Fin m))
      (by have := card_triple_le v₀.1 v₁.1 v₃.1; omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hra hrb
    have hc02ne : v₀.2 ≠ v₂.2 := fun h ↦ h02eq (Prod.ext hr02 h)
    have hshift : edgeChain R v₁ v₂ + edgeChain R v₂ v₃ + edgeChain R v₃ v₀ + edgeChain R v₀ v₁ =
        edgeChain R v₀ v₁ + edgeChain R v₁ v₂ + edgeChain R v₂ v₃ + edgeChain R v₃ v₀ := by abel
    rw [← hshift]
    exact octahedron_fourCycle_mem_range_boundary R h12 h23 h30 h01
      (p := (ra, v₀.2)) (q := (rb, v₂.2))
      (mkAdj hra.2.1 h01'.2) (mkAdj (hr02 ▸ hra.1) hc02ne) (mkAdj hra.2.2 h30'.2.symm)
      (mkAdj hrb.2.2 h23'.2) (mkAdj hrb.1 hc02ne.symm) (mkAdj hrb.2.1 h12'.2.symm)
      (mkAdj hrab hc02ne)
  · obtain ⟨ca, cb, hcab, hca, hcb⟩ := exists_two_notMem_finset
      ({v₀.2, v₁.2, v₂.2} : Finset (Fin k))
      (by have := card_triple_le v₀.2 v₁.2 v₂.2; omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hca hcb
    have hr13ne : v₁.1 ≠ v₃.1 := fun h ↦ h13eq (Prod.ext h hc13)
    exact octahedron_fourCycle_mem_range_boundary R h01 h12 h23 h30
      (p := (v₃.1, ca)) (q := (v₁.1, cb))
      (mkAdj h30'.1 hca.1) (mkAdj hr13ne.symm hca.2.1) (mkAdj h23'.1.symm hca.2.2)
      (mkAdj h12'.1 hcb.2.2) (mkAdj hr13ne (hc13 ▸ hcb.2.1)) (mkAdj h01'.1.symm hcb.1)
      (mkAdj hr13ne.symm hcab)

/-- **Four-cycle filling in chessboard complexes.** Whenever `3 ≤ m`, `3 ≤ k`, and `8 ≤ m + k`,
every `4`-cycle in `chessboardGraph m k` is a simplicial `2`-boundary over any ring `R`. -/
private lemma fourCycle_mem_range_boundary (hm : 3 ≤ m) (hk : 3 ≤ k) (hmk : 8 ≤ m + k)
    {v₀ v₁ v₂ v₃ : Fin m × Fin k}
    (h01 : (chessboardGraph m k).Adj v₀ v₁) (h12 : (chessboardGraph m k).Adj v₁ v₂)
    (h23 : (chessboardGraph m k).Adj v₂ v₃) (h30 : (chessboardGraph m k).Adj v₃ v₀) :
    edgeChain R v₀ v₁ + edgeChain R v₁ v₂ + edgeChain R v₂ v₃ + edgeChain R v₃ v₀ ∈
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary
        (K := chessboardComplexLex m k) R 1) := by
  by_cases h02eq : v₀ = v₂
  · subst h02eq
    have : edgeChain R v₀ v₁ + edgeChain R v₁ v₀ + edgeChain R v₀ v₃ + edgeChain R v₃ v₀ = 0 := by
      rw [edgeChain_swap R v₁ v₀, edgeChain_swap R v₃ v₀]; abel
    rw [this]; exact Submodule.zero_mem _
  by_cases h13eq : v₁ = v₃
  · subst h13eq
    have : edgeChain R v₀ v₁ + edgeChain R v₁ v₂ + edgeChain R v₂ v₁ + edgeChain R v₁ v₀ = 0 := by
      rw [edgeChain_swap R v₂ v₁, edgeChain_swap R v₁ v₀]; abel
    rw [this]; exact Submodule.zero_mem _
  by_cases h02 : (chessboardGraph m k).Adj v₀ v₂
  · have hsum := Submodule.add_mem _ (triangle_mem_range_boundary R h01 h12 h02.symm)
      (triangle_mem_range_boundary R h23 h30 h02)
    have heq : (edgeChain R v₀ v₁ + edgeChain R v₁ v₂ + edgeChain R v₂ v₀) +
        (edgeChain R v₂ v₃ + edgeChain R v₃ v₀ + edgeChain R v₀ v₂) =
        edgeChain R v₀ v₁ + edgeChain R v₁ v₂ + edgeChain R v₂ v₃ + edgeChain R v₃ v₀ := by
      rw [edgeChain_swap R v₂ v₀]; abel
    rwa [heq] at hsum
  by_cases h13 : (chessboardGraph m k).Adj v₁ v₃
  · have hsum := Submodule.add_mem _ (triangle_mem_range_boundary R h01 h13 h30)
      (triangle_mem_range_boundary R h12 h23 h13.symm)
    have heq : (edgeChain R v₀ v₁ + edgeChain R v₁ v₃ + edgeChain R v₃ v₀) +
        (edgeChain R v₁ v₂ + edgeChain R v₂ v₃ + edgeChain R v₃ v₁) =
        edgeChain R v₀ v₁ + edgeChain R v₁ v₂ + edgeChain R v₂ v₃ + edgeChain R v₃ v₀ := by
      rw [edgeChain_swap R v₃ v₁]; abel
    rwa [heq] at hsum
  have h01' := (chessboardGraph_adj m k v₀ v₁).mp h01
  have h12' := (chessboardGraph_adj m k v₁ v₂).mp h12
  have h23' := (chessboardGraph_adj m k v₂ v₃).mp h23
  have h30' := (chessboardGraph_adj m k v₃ v₀).mp h30
  have h02' : v₀.1 = v₂.1 ∨ v₀.2 = v₂.2 := by
    rw [chessboardGraph_adj, not_and_or, not_ne_iff, not_ne_iff] at h02; exact h02
  have h13' : v₁.1 = v₃.1 ∨ v₁.2 = v₃.2 := by
    rw [chessboardGraph_adj, not_and_or, not_ne_iff, not_ne_iff] at h13; exact h13
  rcases h02' with hr02 | hc02 <;> rcases h13' with hr13 | hc13
  · by_cases hk5 : 5 ≤ k
    · obtain ⟨r, hr⟩ := exists_notMem_finset ({v₀.1, v₁.1} : Finset (Fin m))
        (Finset.card_le_two.trans_lt (by omega))
      obtain ⟨c, hc⟩ := exists_notMem_finset ({v₀.2, v₁.2, v₂.2, v₃.2} : Finset (Fin k))
        ((card_quad_le _ _ _ _).trans_lt (by omega))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr hc
      exact cone_fourCycle_mem_range_boundary R (p := (r, c)) h01 h12 h23 h30
        (mkAdj hr.1 hc.1) (mkAdj hr.2 hc.2.1) (mkAdj (hr02 ▸ hr.1) hc.2.2.1)
        (mkAdj (hr13 ▸ hr.2) hc.2.2.2)
    · obtain ⟨ra, rb, hrab, hra, hrb⟩ := exists_two_notMem_finset ({v₀.1, v₁.1} : Finset (Fin m))
        (by have := Finset.card_le_two (a := v₀.1) (b := v₁.1); omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hra hrb
      have hc13ne : v₁.2 ≠ v₃.2 := fun h ↦ h13eq (Prod.ext hr13 h)
      exact octahedron_fourCycle_mem_range_boundary R h01 h12 h23 h30
        (p := (ra, v₃.2)) (q := (rb, v₁.2))
        (mkAdj hra.1 h30'.2) (mkAdj hra.2 hc13ne.symm) (mkAdj (hr02 ▸ hra.1) h23'.2.symm)
        (mkAdj (hr02 ▸ hrb.1) h12'.2) (mkAdj (hr13 ▸ hrb.2) hc13ne) (mkAdj hrb.1 h01'.2.symm)
        (mkAdj hrab hc13ne.symm)
  · exact fourCycle_row_col R hmk h01 h12 h23 h30 h02eq h13eq hr02 hc13
  · have hshift : edgeChain R v₁ v₂ + edgeChain R v₂ v₃ + edgeChain R v₃ v₀ + edgeChain R v₀ v₁ =
        edgeChain R v₀ v₁ + edgeChain R v₁ v₂ + edgeChain R v₂ v₃ + edgeChain R v₃ v₀ := by abel
    rw [← hshift]
    exact fourCycle_row_col R hmk h12 h23 h30 h01 h13eq (Ne.symm h02eq) hr13 hc02.symm
  · by_cases hm5 : 5 ≤ m
    · obtain ⟨r, hr⟩ := exists_notMem_finset ({v₀.1, v₁.1, v₂.1, v₃.1} : Finset (Fin m))
        ((card_quad_le _ _ _ _).trans_lt (by omega))
      obtain ⟨c, hc⟩ := exists_notMem_finset ({v₀.2, v₁.2} : Finset (Fin k))
        (Finset.card_le_two.trans_lt (by omega))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr hc
      exact cone_fourCycle_mem_range_boundary R (p := (r, c)) h01 h12 h23 h30
        (mkAdj hr.1 hc.1) (mkAdj hr.2.1 hc.2) (mkAdj hr.2.2.1 (hc02 ▸ hc.1))
        (mkAdj hr.2.2.2 (hc13 ▸ hc.2))
    · obtain ⟨ca, cb, hcab, hca, hcb⟩ := exists_two_notMem_finset ({v₀.2, v₁.2} : Finset (Fin k))
        (by have := Finset.card_le_two (a := v₀.2) (b := v₁.2); omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hca hcb
      have hr13ne : v₁.1 ≠ v₃.1 := fun h ↦ h13eq (Prod.ext h hc13)
      exact octahedron_fourCycle_mem_range_boundary R h01 h12 h23 h30
        (p := (v₃.1, ca)) (q := (v₁.1, cb))
        (mkAdj h30'.1 hca.1) (mkAdj hr13ne.symm hca.2) (mkAdj h23'.1.symm (hc02 ▸ hca.1))
        (mkAdj h12'.1 (hc02 ▸ hcb.1)) (mkAdj hr13ne (hc13 ▸ hcb.2)) (mkAdj h01'.1.symm hcb.1)
        (mkAdj hr13ne.symm hcab)

private def chessboardBasepointPath (hm : 3 ≤ m) (hk : 3 ≤ k) (u : Fin m × Fin k) :
    TauCeti.OrderedSimplicialChain (chessboardComplexLex m k) R 1 :=
  let r0 : Fin m := ⟨0, by omega⟩
  let r1 : Fin m := ⟨1, by omega⟩
  let r2 : Fin m := ⟨2, by omega⟩
  let c0 : Fin k := ⟨0, by omega⟩
  let c1 : Fin k := ⟨1, by omega⟩
  let c2 : Fin k := ⟨2, by omega⟩
  let altRow (a : Fin m) : Fin m := if a = r1 then r2 else r1
  let altCol (b : Fin k) : Fin k := if b = c1 then c2 else c1
  if u.1 = r0 then
    if u.2 = c0 then 0
    else edgeChain R (r0, c0) (r1, altCol u.2) + edgeChain R (r1, altCol u.2) u
  else
    if u.2 = c0 then edgeChain R (r0, c0) (altRow u.1, c1) + edgeChain R (altRow u.1, c1) u
    else edgeChain R (r0, c0) u

private lemma chessboardBasepointPath_fill_edge (hm : 3 ≤ m) (hk : 3 ≤ k) (hmk : 8 ≤ m + k)
    (u w : Fin m × Fin k) (huw : (chessboardGraph m k).Adj u w) :
    chessboardBasepointPath R hm hk u + edgeChain R u w - chessboardBasepointPath R hm hk w ∈
      bdry1 (m := m) (k := k) R := by
  let r0 : Fin m := ⟨0, by omega⟩; let r1 : Fin m := ⟨1, by omega⟩; let r2 : Fin m := ⟨2, by omega⟩
  let c0 : Fin k := ⟨0, by omega⟩; let c1 : Fin k := ⟨1, by omega⟩; let c2 : Fin k := ⟨2, by omega⟩
  let altRow (a : Fin m) : Fin m := if a = r1 then r2 else r1
  let altCol (b : Fin k) : Fin k := if b = c1 then c2 else c1
  have hr10 : r1 ≠ r0 := mt (congrArg Fin.val) (by simp [r1, r0])
  have hr20 : r2 ≠ r0 := mt (congrArg Fin.val) (by simp [r2, r0])
  have hr21 : r2 ≠ r1 := mt (congrArg Fin.val) (by simp [r2, r1])
  have hc10 : c1 ≠ c0 := mt (congrArg Fin.val) (by simp [c1, c0])
  have hc20 : c2 ≠ c0 := mt (congrArg Fin.val) (by simp [c2, c0])
  have hc21 : c2 ≠ c1 := mt (congrArg Fin.val) (by simp [c2, c1])
  have haltRow0 : ∀ a, altRow a ≠ r0 := fun a ↦ by
    dsimp only [altRow]; split_ifs <;> [exact hr20; exact hr10]
  have haltRowSelf : ∀ a, altRow a ≠ a := fun a ↦ by
    dsimp only [altRow]; split_ifs with h <;> [exact h ▸ hr21; exact Ne.symm h]
  have haltCol0 : ∀ b, altCol b ≠ c0 := fun b ↦ by
    dsimp only [altCol]; split_ifs <;> [exact hc20; exact hc10]
  have haltColSelf : ∀ b, altCol b ≠ b := fun b ↦ by
    dsimp only [altCol]; split_ifs with h <;> [exact h ▸ hc21; exact Ne.symm h]
  let P := chessboardBasepointPath (m := m) (k := k) R hm hk
  have htype2 : ∀ (b : Fin k), b ≠ c0 → ∀ (v : Fin m × Fin k), v.1 ≠ r0 → v.2 ≠ c0 →
      (chessboardGraph m k).Adj (r0, b) v → P (r0, b) + edgeChain R (r0, b) v - P v ∈ bdry1 R := by
    intro b hb v hv1 hv2 hadj
    change (if r0 = r0 then if b = c0 then 0 else
        edgeChain R (r0, c0) (r1, altCol b) + edgeChain R (r1, altCol b) (r0, b)
      else _) + edgeChain R (r0, b) v -
      (if v.1 = r0 then _ else if v.2 = c0 then _ else edgeChain R (r0, c0) v) ∈ bdry1 R
    simp only [↓reduceIte, hb, hv1, hv2]
    have h4 := fourCycle_mem_range_boundary R hm hk hmk (v₀ := (r0, c0)) (v₁ := (r1, altCol b))
      (v₂ := (r0, b)) (v₃ := v) (mkAdj hr10.symm (haltCol0 b).symm)
      (mkAdj hr10 (haltColSelf b)) hadj (mkAdj hv1 hv2)
    have heq : edgeChain R (r0, c0) (r1, altCol b) + edgeChain R (r1, altCol b) (r0, b) +
        edgeChain R (r0, b) v - edgeChain R (r0, c0) v =
        edgeChain R (r0, c0) (r1, altCol b) + edgeChain R (r1, altCol b) (r0, b) +
        edgeChain R (r0, b) v + edgeChain R v (r0, c0) := by rw [edgeChain_swap R v (r0, c0)]; abel
    rwa [heq]
  have htype3 : ∀ (a : Fin m), a ≠ r0 → ∀ (v : Fin m × Fin k), v.1 ≠ r0 → v.2 ≠ c0 →
      (chessboardGraph m k).Adj (a, c0) v → P (a, c0) + edgeChain R (a, c0) v - P v ∈ bdry1 R := by
    intro a ha v hv1 hv2 hadj
    change (if a = r0 then _ else if c0 = c0 then
        edgeChain R (r0, c0) (altRow a, c1) + edgeChain R (altRow a, c1) (a, c0) else _) +
      edgeChain R (a, c0) v -
      (if v.1 = r0 then _ else if v.2 = c0 then _ else edgeChain R (r0, c0) v) ∈ bdry1 R
    simp only [↓reduceIte, ha, hv1, hv2]
    have h4 := fourCycle_mem_range_boundary R hm hk hmk (v₀ := (r0, c0)) (v₁ := (altRow a, c1))
      (v₂ := (a, c0)) (v₃ := v) (mkAdj (haltRow0 a).symm hc10.symm)
      (mkAdj (haltRowSelf a) hc10) hadj (mkAdj hv1 hv2)
    have heq : edgeChain R (r0, c0) (altRow a, c1) + edgeChain R (altRow a, c1) (a, c0) +
        edgeChain R (a, c0) v - edgeChain R (r0, c0) v =
        edgeChain R (r0, c0) (altRow a, c1) + edgeChain R (altRow a, c1) (a, c0) +
        edgeChain R (a, c0) v + edgeChain R v (r0, c0) := by rw [edgeChain_swap R v (r0, c0)]; abel
    rwa [heq]
  have htype4 : ∀ (a : Fin m), a ≠ r0 → ∀ (b : Fin k), b ≠ c0 →
      P (r0, b) + edgeChain R (r0, b) (a, c0) - P (a, c0) ∈ bdry1 R := by
    intro a ha b hb
    let x : Fin m × Fin k := (altRow a, altCol b)
    have hx_t := triangle_mem_range_boundary R (u := (r0, b)) (v := (a, c0)) (w := x)
      (mkAdj ha.symm hb) (mkAdj (haltRowSelf a).symm (haltCol0 b).symm)
      (mkAdj (haltRow0 a) (haltColSelf b))
    have h1 := htype2 b hb x (haltRow0 a) (haltCol0 b)
      (mkAdj (haltRow0 a).symm (haltColSelf b).symm)
    have h2 := htype3 a ha x (haltRow0 a) (haltCol0 b)
      (mkAdj (haltRowSelf a).symm (haltCol0 b).symm)
    have hcomb := Submodule.add_mem _ (Submodule.sub_mem _ h1 h2) hx_t
    have heq : (P (r0, b) + edgeChain R (r0, b) x - P x) -
        (P (a, c0) + edgeChain R (a, c0) x - P x) +
        (edgeChain R (r0, b) (a, c0) + edgeChain R (a, c0) x + edgeChain R x (r0, b)) =
        P (r0, b) + edgeChain R (r0, b) (a, c0) - P (a, c0) := by
      rw [edgeChain_swap R x (r0, b)]; abel
    rwa [heq] at hcomb
  have hneg : ∀ {x y : Fin m × Fin k},
      P y + edgeChain R y x - P x ∈ bdry1 R → P x + edgeChain R x y - P y ∈ bdry1 R := by
    intro x y h
    have heq : P x + edgeChain R x y - P y = -(P y + edgeChain R y x - P x) := by
      rw [edgeChain_swap R y x]; abel
    rw [heq]; exact Submodule.neg_mem _ h
  have hP0 : P (r0, c0) = 0 := by simp [P, chessboardBasepointPath, r0, c0]
  have hPne : ∀ (a : Fin m) (b : Fin k), a ≠ r0 → b ≠ c0 → P (a, b) = edgeChain R (r0, c0) (a, b) :=
    fun a b ha hb ↦ by
      change (if a = r0 then _ else if b = c0 then _ else edgeChain R (r0, c0) (a, b)) = _
      simp [ha, hb]
  have huw' := (chessboardGraph_adj m k u w).mp huw
  rcases u with ⟨a, b⟩; rcases w with ⟨a', b'⟩
  by_cases ha : a = r0 <;> by_cases hb : b = c0 <;>
    by_cases ha' : a' = r0 <;> by_cases hb' : b' = c0
  · exact absurd (ha.trans ha'.symm) huw'.1
  · exact absurd (ha.trans ha'.symm) huw'.1
  · exact absurd (hb.trans hb'.symm) huw'.2
  · subst ha hb
    change P (r0, c0) + edgeChain R (r0, c0) (a', b') - P (a', b') ∈ bdry1 R
    rw [hP0, hPne a' b' ha' hb', zero_add, sub_self]; exact Submodule.zero_mem _
  · exact absurd (ha.trans ha'.symm) huw'.1
  · exact absurd (ha.trans ha'.symm) huw'.1
  · subst ha hb'; exact htype4 a' ha' b hb
  · subst ha; exact htype2 b hb (a', b') ha' hb' huw
  · exact absurd (hb.trans hb'.symm) huw'.2
  · subst hb ha'; exact hneg (htype4 a ha b' hb')
  · exact absurd (hb.trans hb'.symm) huw'.2
  · subst hb; exact htype3 a ha (a', b') ha' hb' huw
  · subst ha' hb'; apply hneg
    rw [hP0, hPne a b ha hb, zero_add, sub_self]; exact Submodule.zero_mem _
  · subst ha'; exact hneg (htype2 b' hb' (a, b) ha hb huw.symm)
  · subst hb'; exact hneg (htype3 a' ha' (a, b) ha hb huw.symm)
  · change P (a, b) + edgeChain R (a, b) (a', b') - P (a', b') ∈ bdry1 R
    rw [hPne a b ha hb, hPne a' b' ha' hb']
    have htri := triangle_mem_range_boundary R (u := (r0, c0)) (v := (a, b)) (w := (a', b'))
      (mkAdj (Ne.symm ha) (Ne.symm hb)) huw (mkAdj ha' hb')
    have heq : edgeChain R (r0, c0) (a, b) + edgeChain R (a, b) (a', b') -
        edgeChain R (r0, c0) (a', b') =
        edgeChain R (r0, c0) (a, b) + edgeChain R (a, b) (a', b') +
        edgeChain R (a', b') (r0, c0) := by rw [edgeChain_swap R (a', b') (r0, c0)]; abel
    rwa [heq]

private lemma ker_outBoundary_one_le_range_chessboardComplexLex (hm : 3 ≤ m) (hk : 3 ≤ k)
    (hmk : 8 ≤ m + k) :
    LinearMap.ker ((chessboardComplexLex m k).orderedOutBoundary R 1) ≤
      bdry1 (m := m) (k := k) R := by
  refine ker_boundary_zero_le_range_of_basepoint_fill R
    (fun v ↦ chessboardBasepointPath R hm hk (ofLex v)) fun c ↦ ?_
  have hmem' : c.val.val.map toLex.symm.toEmbedding ∈ chessboardComplex m k :=
    (mem_relabelEquiv_iff _ _ _).mp c.val.property
  have hadj : (chessboardGraph m k).Adj (ofLex (c.vertexEmbedding 0))
      (ofLex (c.vertexEmbedding 1)) := by
    have h0 : ofLex (c.vertexEmbedding 0) ∈ c.val.val.map toLex.symm.toEmbedding :=
      Finset.mem_map.mpr ⟨c.vertexEmbedding 0, c.vertexEmbedding_mem 0, rfl⟩
    have h1 : ofLex (c.vertexEmbedding 1) ∈ c.val.val.map toLex.symm.toEmbedding :=
      Finset.mem_map.mpr ⟨c.vertexEmbedding 1, c.vertexEmbedding_mem 1, rfl⟩
    have hne : ofLex (c.vertexEmbedding 0) ≠ ofLex (c.vertexEmbedding 1) := fun h ↦
      (c.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)).ne (ofLex.injective h)
    exact (chessboardGraph_adj m k _ _).mpr ((mem_chessboardComplex_iff.mp hmem').2 _ h0 _ h1 hne)
  have hsingle : Finsupp.single c (1 : R) =
      edgeChain R (ofLex (c.vertexEmbedding 0)) (ofLex (c.vertexEmbedding 1)) := by
    rw [edgeChain, ← TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding (R := R) c]
    congr 1; ext i; fin_cases i <;> rfl
  rw [hsingle]
  exact chessboardBasepointPath_fill_edge R hm hk hmk _ _ hadj

end FirstHomologyVanishingHelpers

section FirstHomologyVanishing

/-- **First Betti number vanishing.** Whenever `3 ≤ m`, `3 ≤ k`, and `8 ≤ m + k`,
`(chessboardComplexLex m k).bettiNumber 𝔽 1 = 0` over every division ring `𝔽`. -/
theorem bettiNumber_one_chessboardComplexLex_eq_zero {m k : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k)
    (hmk : 8 ≤ m + k) (𝔽 : Type v) [DivisionRing 𝔽] :
    (chessboardComplexLex m k).bettiNumber 𝔽 1 = 0 := by
  have hle := ker_outBoundary_one_le_range_chessboardComplexLex 𝔽 hm hk hmk
  have : Subsingleton ((chessboardComplexLex m k).SimplicialHomology 𝔽 1) := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Submodule.Quotient.eq]
    exact hle (Submodule.sub_mem _ x.property y.property)
  rw [bettiNumber_def]
  exact Module.finrank_zero_of_subsingleton

/-- **First singular homology vanishing for chessboard complexes.** For all `3 ≤ m`, `3 ≤ k`
with `8 ≤ m + k` and every ring `R : Type`, the first singular homology
`H₁(|chessboardComplex m k|; R)` vanishes. -/
theorem isZero_singularHomology_one_chessboardComplex {m k : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k)
    (hmk : 8 ≤ m + k) (R : Type) [Ring R] :
    IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).obj
      (TopCat.of (Realization (chessboardComplex m k)))) := by
  have hord : IsZero
      ((TauCeti.orderedSimplicialChainComplex (chessboardComplexLex m k) R).homology 1) :=
    isZero_orderedSimplicialHomology_of_ker_le_range R
      (ker_outBoundary_one_le_range_chessboardComplexLex R hm hk hmk)
  exact hord.of_iso (chessboardSingularHomologyIsoOrdered m k R 1)

/-- The first singular Betti number of `Realization (chessboardComplex m k)` vanishes whenever
`3 ≤ m`, `3 ≤ k`, and `8 ≤ m + k`. -/
theorem bettiNumber_one_realization_chessboardComplex_eq_zero {m k : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k)
    (hmk : 8 ≤ m + k) (𝔽 : Type) [DivisionRing 𝔽] :
    TauCeti.bettiNumber 𝔽 (Realization (chessboardComplex m k)) 1 = 0 := by
  rw [TauCeti.bettiNumber_def,
    (chessboardSingularHomologyIsoOrdered m k 𝔽 1).toLinearEquiv.finrank_eq,
    finrank_orderedSimplicialChainComplex_homology,
    bettiNumber_one_chessboardComplexLex_eq_zero hm hk hmk 𝔽]

end FirstHomologyVanishing

/-! ### 4. Explicit fundamental `d`-cycle of `Δ_{d + 2, d + 1}` -/

section FundamentalCycle

private lemma sum_eq_zero_of_involution_neg {α M : Type*} [Fintype α] [AddCommGroup M]
    (σ : Equiv.Perm α) (hinv : ∀ a, σ (σ a) = a) (hfree : ∀ a, σ a ≠ a)
    {f : α → M} (hneg : ∀ a, f (σ a) = -f a) : ∑ a : α, f a = 0 := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let A : Finset α := Finset.univ.filter fun a ↦ e a < e (σ a)
  let B : Finset α := Finset.univ.filter fun a ↦ e (σ a) < e a
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact lt_asymm ha hb
  have hunion : A ∪ B = Finset.univ := by
    ext a
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne fun h ↦ hfree a (e.injective h.symm)
  have hB_eq : B = A.image σ := by
    ext a
    simp only [A, B, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ha ↦ ⟨σ a, by simpa [hinv a] using ha, hinv a⟩,
      fun ⟨b, hb, hba⟩ ↦ hba ▸ by simpa [hinv b] using hb⟩
  rw [← hunion, Finset.sum_union hdisj, hB_eq, Finset.sum_image (fun a _ b _ h ↦ σ.injective h),
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun a _ ↦ by rw [hneg a, add_neg_cancel]

private def permSimplexTuple (d : ℕ) (π : Equiv.Perm (Fin (d + 2))) :
    Fin (d + 1) → Lex (Fin (d + 2) × Fin (d + 1)) :=
  fun j ↦ toLex (π j.castSucc, j)

private lemma permSimplexTuple_mem (d : ℕ) (π : Equiv.Perm (Fin (d + 2))) :
    Finset.univ.image (permSimplexTuple d π) ∈ chessboardComplexLex (d + 2) (d + 1) := by
  rw [chessboardComplexLex_def, mem_relabelEquiv_iff, mem_chessboardComplex_iff]
  refine ⟨⟨(π (0 : Fin (d + 1)).castSucc, 0), Finset.mem_map.mpr
    ⟨permSimplexTuple d π 0, Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩⟩, ?_⟩
  intro a ha b hb hab
  obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha'
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb'
  have hij : i ≠ j := fun h ↦ hab (by rw [h])
  exact ⟨fun h ↦ hij (Fin.castSucc_injective _ (π.injective h)), hij⟩

/-- The **fundamental `d`-cycle** of `chessboardComplexLex (d + 2) (d + 1)` with coefficients in
a ring `R`: `∑ π : Perm (Fin (d + 2)), sign π • [(π 0, 0), ..., (π d, d)]`. -/
def chessboardFundCycle (d : ℕ) (R : Type v) [Ring R] :
    TauCeti.OrderedSimplicialChain (chessboardComplexLex (d + 2) (d + 1)) R d :=
  ∑ π : Equiv.Perm (Fin (d + 2)),
    (Equiv.Perm.sign π : R) •
      TauCeti.OrderedSimplicialChain.tupleChain R (permSimplexTuple d π)

/-- Definitional equation for `AbstractSimplicialComplex.chessboardFundCycle`. -/
theorem chessboardFundCycle_def (d : ℕ) (R : Type v) [Ring R] :
    chessboardFundCycle d R =
      ∑ π : Equiv.Perm (Fin (d + 2)),
        (Equiv.Perm.sign π : R) •
          TauCeti.OrderedSimplicialChain.tupleChain R
            (fun j : Fin (d + 1) ↦ toLex (π j.castSucc, j)) := by rfl

/-- For every `d ≥ 1` and every ring `R`, `chessboardFundCycle d R` is a `d`-cycle
(`outBoundary R d (chessboardFundCycle d R) = 0`). -/
theorem outBoundary_chessboardFundCycle {d : ℕ} (hd : 1 ≤ d) (R : Type v) [Ring R] :
    (chessboardComplexLex (d + 2) (d + 1)).outBoundary R d (chessboardFundCycle d R) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [outBoundary_succ, chessboardFundCycle, map_sum]
  simp_rw [map_smul, TauCeti.OrderedSimplicialChain.boundary_tupleChain (permSimplexTuple_mem _ _),
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  let τ : Equiv.Perm (Fin (m + 1 + 2)) := Equiv.swap j.castSucc (Fin.last (m + 1 + 1))
  have hne_jl : j.castSucc ≠ Fin.last (m + 1 + 1) := Fin.castSucc_ne_last j
  let σ : Equiv.Perm (Equiv.Perm (Fin (m + 1 + 2))) := Equiv.mulRight τ
  have hinv : ∀ π, σ (σ π) = π := fun π ↦ by
    change π * τ * τ = π; rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  have hfree : ∀ π, σ π ≠ π := fun π h ↦ by
    change π * τ = π at h
    have hτ1 : τ = 1 := mul_left_cancel (h.trans (mul_one π).symm)
    have hval := DFunLike.congr_fun hτ1 j.castSucc
    simp only [τ, Equiv.swap_apply_left, Equiv.Perm.one_apply] at hval
    exact hne_jl hval.symm
  refine sum_eq_zero_of_involution_neg σ hinv hfree fun π ↦ ?_
  have htuple : permSimplexTuple (m + 1) (σ π) ∘ j.succAbove =
      permSimplexTuple (m + 1) π ∘ j.succAbove := by
    ext i
    change toLex (π (τ (j.succAbove i).castSucc), j.succAbove i) =
      toLex (π (j.succAbove i).castSucc, j.succAbove i)
    have hne1 : (j.succAbove i).castSucc ≠ j.castSucc :=
      fun h ↦ j.succAbove_ne i (Fin.castSucc_injective _ h)
    rw [Equiv.swap_apply_of_ne_of_ne hne1 (Fin.castSucc_ne_last _)]
  have hsign : (Equiv.Perm.sign (σ π) : R) = -(Equiv.Perm.sign π : R) := by
    change ((Equiv.Perm.sign (π * τ) : ℤ) : R) = -((Equiv.Perm.sign π : ℤ) : R)
    rw [map_mul, Equiv.Perm.sign_swap hne_jl]; simp
  rw [htuple, hsign, neg_smul]

/-- For every `d : ℕ` and every nontrivial ring `R`, `chessboardFundCycle d R ≠ 0`. -/
theorem chessboardFundCycle_ne_zero (d : ℕ) (R : Type v) [Ring R] [Nontrivial R] :
    chessboardFundCycle d R ≠ 0 := by
  let c₀ : RealizationCell (chessboardComplexLex (d + 2) (d + 1)) d :=
    ⟨⟨Finset.univ.image (permSimplexTuple d 1), permSimplexTuple_mem d 1⟩, by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by
        have := congrArg (fun x ↦ (ofLex x).2) h; simpa [permSimplexTuple] using this),
        Finset.card_univ, Fintype.card_fin]⟩
  have hmono : StrictMono (permSimplexTuple d 1) := fun a b hab ↦ by
    change Prod.Lex (· < ·) (· < ·) (a.castSucc, a) (b.castSucc, b)
    exact Prod.Lex.left _ _ (Fin.castSucc_lt_castSucc_iff.mpr hab)
  have hvemb : ⇑c₀.vertexEmbedding = permSimplexTuple d 1 := by
    apply (c₀.strictMono_vertexEmbedding.range_inj_of_wellFoundedLT hmono).mp
    have himg : Finset.univ.image c₀.vertexEmbedding =
        Finset.univ.image (permSimplexTuple d 1) := c₀.image_vertexEmbedding
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
      congrArg (fun s : Finset (Lex (Fin (d + 2) × Fin (d + 1))) ↦
        (s : Set (Lex (Fin (d + 2) × Fin (d + 1))))) himg
  have hval : chessboardFundCycle d R c₀ = 1 := by
    rw [chessboardFundCycle, sum_apply,
      Finset.sum_eq_single (1 : Equiv.Perm (Fin (d + 2)))]
    · rw [smul_apply, map_one, Units.val_one, Int.cast_one, one_smul, ← hvemb,
        TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding, Finsupp.single_eq_same]
    · intro π _ hπ1
      rw [smul_apply, smul_eq_mul]
      have hnot : Finset.univ.image (permSimplexTuple d π) ≠ c₀.val.val := by
        intro himg; apply hπ1
        have hcast : ∀ j : Fin (d + 1), π j.castSucc = j.castSucc := fun j ↦ by
          have hmem : permSimplexTuple d π j ∈ c₀.val.val :=
            himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
          obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
          have hij : i = j := congrArg (fun x ↦ (ofLex x).2) hi
          subst hij
          exact (congrArg (fun x ↦ (ofLex x).1) hi).symm
        refine Equiv.ext fun x ↦ ?_
        induction x using Fin.lastCases with
        | cast j => exact hcast j
        | last =>
          by_contra hne
          have hlt : (π (Fin.last (d + 1))).val < d + 1 := by
            have := (π (Fin.last (d + 1))).isLt
            have hne' : (π (Fin.last (d + 1))).val ≠ d + 1 := fun hv ↦ hne (Fin.ext hv)
            omega
          let j : Fin (d + 1) := ⟨(π (Fin.last (d + 1))).val, hlt⟩
          exact Fin.castSucc_ne_last j (π.injective ((hcast j).trans (Fin.ext rfl)))
      have hzero : TauCeti.OrderedSimplicialChain.tupleChain
          (K := chessboardComplexLex (d + 2) (d + 1)) R (permSimplexTuple d π) c₀ = 0 := by
        have hinj : Function.Injective (permSimplexTuple d π) := fun a b h ↦ by
          have := congrArg (fun x ↦ (ofLex x).2) h; simpa [permSimplexTuple] using this
        obtain ⟨c, σ, hσ⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj
          (permSimplexTuple_mem d π)
        have hcne : c ≠ c₀ := fun heq ↦ hnot (by
          rw [hσ, ← Finset.image_image, Finset.image_univ_of_surjective σ.surjective,
            c.image_vertexEmbedding, heq])
        rw [hσ, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp,
          Units.smul_def, smul_apply, Finsupp.single_eq_of_ne hcne.symm, smul_zero]
      rw [hzero, mul_zero]
    · simp
  intro h0
  rw [h0, zero_apply] at hval
  exact zero_ne_one hval

/-- **Top-degree homology non-vanishing for $\Delta_{d + 2,\, d + 1}$.** For every `d ≥ 1` and
every nontrivial ring `R : Type`, `H_d(|chessboardComplex (d + 2) (d + 1)|; R) ≠ 0`. -/
theorem not_isZero_singularHomology_chessboardComplex_succ {d : ℕ} (hd : 1 ≤ d)
    (R : Type) [Ring R] [Nontrivial R] :
    ¬ IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} R) d).obj (ModuleCat.of R R)).obj
      (TopCat.of (Realization (chessboardComplex (d + 2) (d + 1))))) := by
  intro hz
  have hord : IsZero ((TauCeti.orderedSimplicialChainComplex
      (chessboardComplexLex (d + 2) (d + 1)) R).homology d) :=
    hz.of_iso (chessboardSingularHomologyIsoOrdered (d + 2) (d + 1) R d).symm
  let cls := (chessboardComplexLex (d + 2) (d + 1)).cycleHomologyClass d
    (chessboardFundCycle d R) (outBoundary_chessboardFundCycle hd R)
  have hcls0 : cls = 0 := by
    have hid := hord.eq_of_src (𝟙 _) 0
    simpa using ConcreteCategory.congr_hom hid cls
  rw [cycleHomologyClass_eq_zero_iff] at hcls0
  obtain ⟨y, hy⟩ := hcls0
  have _ : IsEmpty (RealizationCell (chessboardComplexLex (d + 2) (d + 1)) (d + 1)) :=
    ⟨fun c ↦ by have := card_le_right_of_mem_chessboardComplexLex c.val.property; have :=
        c.property; omega⟩
  rw [Subsingleton.elim y 0, map_zero] at hy
  exact chessboardFundCycle_ne_zero d R hy.symm

/-- Transpose counterpart: `H_d(|chessboardComplex (d + 1) (d + 2)|; R) ≠ 0` for `d ≥ 1` and
any nontrivial ring `R : Type`. -/
theorem not_isZero_singularHomology_chessboardComplex_succ_symm {d : ℕ} (hd : 1 ≤ d)
    (R : Type) [Ring R] [Nontrivial R] :
    ¬ IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} R) d).obj (ModuleCat.of R R)).obj
      (TopCat.of (Realization (chessboardComplex (d + 1) (d + 2))))) := fun hz ↦
  not_isZero_singularHomology_chessboardComplex_succ hd R
    (hz.of_iso (chessboardTransposeSingularHomologyIso (d + 2) (d + 1) (ModuleCat.of R R) d))

/-- Over any division ring `𝔽`, `β_d(Δ_{d + 2, d + 1}; 𝔽) > 0` for all `d ≥ 1`. -/
theorem bettiNumber_chessboardComplexLex_succ_pos {d : ℕ} (hd : 1 ≤ d) (𝔽 : Type v)
    [DivisionRing 𝔽] : 0 < (chessboardComplexLex (d + 2) (d + 1)).bettiNumber 𝔽 d := by
  have _ : IsEmpty (RealizationCell (chessboardComplexLex (d + 2) (d + 1)) (d + 1)) :=
    ⟨fun c ↦ by have := card_le_right_of_mem_chessboardComplexLex c.val.property; have :=
        c.property; omega⟩
  have hcls : (chessboardComplexLex (d + 2) (d + 1)).cycleHomologyClass d
      (chessboardFundCycle d 𝔽) (outBoundary_chessboardFundCycle hd 𝔽) ≠ 0 := by
    rw [ne_eq, cycleHomologyClass_eq_zero_iff]
    rintro ⟨y, hy⟩
    rw [Subsingleton.elim y 0, map_zero] at hy
    exact chessboardFundCycle_ne_zero d 𝔽 hy.symm
  let e := (chessboardComplexLex (d + 2) (d + 1)).orderedSimplicialChainComplexHomologyEquiv 𝔽 d
  have _ : Nontrivial ((chessboardComplexLex (d + 2) (d + 1)).SimplicialHomology 𝔽 d) :=
    ⟨⟨e _, e 0, fun h ↦ hcls (e.injective h)⟩⟩
  rw [bettiNumber_def]
  exact Module.finrank_pos

end FundamentalCycle

/-! ### 5. Low-degree Betti numbers and integral non-vanishing theorems -/

section LowDegreeBettiAndNonvanishing

/-- For `3 ≤ k`, `((chessboardComplexLex 2 k).bettiNumber 𝔽 1 : ℤ) = 1 - k * (3 - k) > 0`. -/
theorem bettiNumber_one_chessboardComplexLex_two_left {k : ℕ} (hk : 3 ≤ k) (𝔽 : Type v)
    [DivisionRing 𝔽] :
    ((chessboardComplexLex 2 k).bettiNumber 𝔽 1 : ℤ) = 1 - (k : ℤ) * (3 - k) := by
  have hd : ∀ σ ∈ chessboardComplexLex 2 k, σ.card ≤ 2 := fun _ hσ ↦
    card_le_left_of_mem_chessboardComplexLex hσ
  have hep := (chessboardComplexLex 2 k).eulerChar_eq_sum_bettiNumber 𝔽 hd
  rw [eulerChar_chessboardComplexLex, eulerChar_chessboardComplex_two_left,
    Finset.sum_range_succ, Finset.sum_range_one,
    bettiNumber_zero_chessboardComplexLex (by omega) (by omega) (by omega) 𝔽] at hep
  simp only [pow_zero, one_mul, pow_one, neg_mul, Nat.cast_one] at hep
  linarith

/-- For every `k ≥ 3`, `H₁(|chessboardComplex 2 k|; ℤ) ≠ 0`. -/
theorem not_isZero_singularHomology_one_chessboardComplex_two_left {k : ℕ} (hk : 3 ≤ k) :
    ¬ IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Realization (chessboardComplex 2 k)))) := by
  have hpos : 0 < (chessboardComplexLex 2 k).bettiNumber ℚ 1 := by
    have h := bettiNumber_one_chessboardComplexLex_two_left hk ℚ
    have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
    have : (0 : ℤ) < 1 - (k : ℤ) * (3 - k) := by nlinarith
    omega
  intro hz
  exact not_isZero_singularHomology_int_of_bettiNumber_rat_pos hpos
    (hz.of_iso ((chessboardComplexLexHomeomorph 2 k).toHomotopyEquiv.singularHomologyIso
      (ModuleCat.of ℤ ℤ) 1).symm)

/-- For every `m ≥ 3`, `H₁(|chessboardComplex m 2|; ℤ) ≠ 0`. -/
theorem not_isZero_singularHomology_one_chessboardComplex_two_right {m : ℕ} (hm : 3 ≤ m) :
    ¬ IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Realization (chessboardComplex m 2)))) := fun hz ↦
  not_isZero_singularHomology_one_chessboardComplex_two_left hm
    (hz.of_iso (chessboardTransposeSingularHomologyIso 2 m (ModuleCat.of ℤ ℤ) 1))

/-- For `Δ_{3, 3}`, `4 ≤ β_1(Δ_{3, 3}; 𝔽)` over any division ring `𝔽`. -/
theorem four_le_bettiNumber_one_chessboardComplexLex_three_three (𝔽 : Type v) [DivisionRing 𝔽] :
    4 ≤ (chessboardComplexLex 3 3).bettiNumber 𝔽 1 := by
  have hd : ∀ σ ∈ chessboardComplexLex 3 3, σ.card ≤ 3 := fun _ hσ ↦
    card_le_right_of_mem_chessboardComplexLex hσ
  have hep := (chessboardComplexLex 3 3).eulerChar_eq_sum_bettiNumber 𝔽 hd
  rw [eulerChar_chessboardComplexLex, eulerChar_chessboardComplex_three_right,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    bettiNumber_zero_chessboardComplexLex (by omega) (by omega) (by omega) 𝔽] at hep
  norm_num at hep
  omega

/-- `H₁(|chessboardComplex 3 3|; ℤ) ≠ 0`. -/
theorem not_isZero_singularHomology_one_chessboardComplex_three_three :
    ¬ IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Realization (chessboardComplex 3 3)))) := by
  have hpos : 0 < (chessboardComplexLex 3 3).bettiNumber ℚ 1 :=
    lt_of_lt_of_le (by omega) (four_le_bettiNumber_one_chessboardComplexLex_three_three ℚ)
  intro hz
  exact not_isZero_singularHomology_int_of_bettiNumber_rat_pos hpos
    (hz.of_iso ((chessboardComplexLexHomeomorph 3 3).toHomotopyEquiv.singularHomologyIso
      (ModuleCat.of ℤ ℤ) 1).symm)

/-- For the `12`-vertex torus `Δ_{4, 3}`, `2 ≤ β_1(Δ_{4, 3}; 𝔽)` over any division ring `𝔽`. -/
theorem two_le_bettiNumber_one_chessboardComplexLex_four_three (𝔽 : Type v) [DivisionRing 𝔽] :
    2 ≤ (chessboardComplexLex 4 3).bettiNumber 𝔽 1 := by
  have hd : ∀ σ ∈ chessboardComplexLex 4 3, σ.card ≤ 3 := fun _ hσ ↦
    card_le_right_of_mem_chessboardComplexLex hσ
  have hep := (chessboardComplexLex 4 3).eulerChar_eq_sum_bettiNumber 𝔽 hd
  rw [eulerChar_chessboardComplexLex, eulerChar_chessboardComplex_three_right,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    bettiNumber_zero_chessboardComplexLex (by omega) (by omega) (by omega) 𝔽] at hep
  have hb2 : 0 < (chessboardComplexLex 4 3).bettiNumber 𝔽 2 :=
    bettiNumber_chessboardComplexLex_succ_pos (d := 2) (by omega) 𝔽
  norm_num at hep
  omega

/-- `H₁(|chessboardComplex 4 3|; ℤ) ≠ 0`. -/
theorem not_isZero_singularHomology_one_chessboardComplex_four_three :
    ¬ IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Realization (chessboardComplex 4 3)))) := by
  have hpos : 0 < (chessboardComplexLex 4 3).bettiNumber ℚ 1 :=
    lt_of_lt_of_le (by omega) (two_le_bettiNumber_one_chessboardComplexLex_four_three ℚ)
  intro hz
  exact not_isZero_singularHomology_int_of_bettiNumber_rat_pos hpos
    (hz.of_iso ((chessboardComplexLexHomeomorph 4 3).toHomotopyEquiv.singularHomologyIso
      (ModuleCat.of ℤ ℤ) 1).symm)

/-- `H₁(|chessboardComplex 3 4|; ℤ) ≠ 0`. -/
theorem not_isZero_singularHomology_one_chessboardComplex_three_four :
    ¬ IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Realization (chessboardComplex 3 4)))) := fun hz ↦
  not_isZero_singularHomology_one_chessboardComplex_four_three
    (hz.of_iso (chessboardTransposeSingularHomologyIso 4 3 (ModuleCat.of ℤ ℤ) 1))

/-- **Exact second Betti number of `Δ_{m, 3}` (`m ≥ 5`).** Over every division ring `𝔽`,
`β_2(Δ_{m, 3}; 𝔽) = m(m - 2)(m - 4) - 1 = m³ - 6m² + 8m - 1`. -/
theorem bettiNumber_two_chessboardComplexLex_three_right {m : ℕ} (hm : 5 ≤ m) (𝔽 : Type v)
    [DivisionRing 𝔽] :
    ((chessboardComplexLex m 3).bettiNumber 𝔽 2 : ℤ) = (m : ℤ) * (m - 2) * (m - 4) - 1 := by
  have hd : ∀ σ ∈ chessboardComplexLex m 3, σ.card ≤ 3 := fun _ hσ ↦
    card_le_right_of_mem_chessboardComplexLex hσ
  have hep := (chessboardComplexLex m 3).eulerChar_eq_sum_bettiNumber 𝔽 hd
  rw [eulerChar_chessboardComplexLex, eulerChar_chessboardComplex_three_right,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    bettiNumber_zero_chessboardComplexLex (by omega) (by omega) (by omega) 𝔽,
    bettiNumber_one_chessboardComplexLex_eq_zero (by omega) (by omega) (by omega) 𝔽] at hep
  simp only [pow_zero, one_mul, pow_one, show (-1 : ℤ) ^ 2 = 1 by decide,
    Nat.cast_one, Nat.cast_zero, mul_zero, add_zero] at hep
  linarith

/-- Exact second singular Betti number of `Realization (chessboardComplex m 3)` for `m ≥ 5`. -/
theorem bettiNumber_two_realization_chessboardComplex_three_right {m : ℕ} (hm : 5 ≤ m)
    (𝔽 : Type) [DivisionRing 𝔽] :
    (TauCeti.bettiNumber 𝔽 (Realization (chessboardComplex m 3)) 2 : ℤ) =
      (m : ℤ) * (m - 2) * (m - 4) - 1 := by
  rw [TauCeti.bettiNumber_def,
    (chessboardSingularHomologyIsoOrdered m 3 𝔽 2).toLinearEquiv.finrank_eq,
    finrank_orderedSimplicialChainComplex_homology,
    bettiNumber_two_chessboardComplexLex_three_right hm 𝔽]

/-- **Second integral homology non-vanishing for `Δ_{m, 3}` (`m ≥ 4`).** For every `m ≥ 4`,
`H₂(|chessboardComplex m 3|; ℤ) ≠ 0`. -/
theorem not_isZero_singularHomology_two_chessboardComplex_three_right {m : ℕ} (hm : 4 ≤ m) :
    ¬ IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Realization (chessboardComplex m 3)))) := by
  by_cases hm4 : m = 4
  · subst hm4
    exact not_isZero_singularHomology_chessboardComplex_succ (d := 2) (by omega) ℤ
  · have hm5 : 5 ≤ m := by omega
    have hpos : 0 < (chessboardComplexLex m 3).bettiNumber ℚ 2 := by
      have h := bettiNumber_two_chessboardComplexLex_three_right hm5 ℚ
      have hm' : (5 : ℤ) ≤ m := by exact_mod_cast hm5
      have h1 : (15 : ℤ) ≤ (m : ℤ) * (m - 2) := by nlinarith
      have h2 : (1 : ℤ) ≤ (m : ℤ) - 4 := by omega
      have : (0 : ℤ) < (m : ℤ) * (m - 2) * (m - 4) - 1 := by nlinarith
      omega
    intro hz
    exact not_isZero_singularHomology_int_of_bettiNumber_rat_pos hpos
      (hz.of_iso ((chessboardComplexLexHomeomorph m 3).toHomotopyEquiv.singularHomologyIso
        (ModuleCat.of ℤ ℤ) 2).symm)

/-- **Second integral homology non-vanishing for `Δ_{3, k}` (`k ≥ 4`).** For every `k ≥ 4`,
`H₂(|chessboardComplex 3 k|; ℤ) ≠ 0`. -/
theorem not_isZero_singularHomology_two_chessboardComplex_three_left {k : ℕ} (hk : 4 ≤ k) :
    ¬ IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Realization (chessboardComplex 3 k)))) := fun hz ↦
  not_isZero_singularHomology_two_chessboardComplex_three_right hk
    (hz.of_iso (chessboardTransposeSingularHomologyIso k 3 (ModuleCat.of ℤ ℤ) 2))

end LowDegreeBettiAndNonvanishing

end AbstractSimplicialComplex
