/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Variety.GenericFiber
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Topology.Covering.Section
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Polynomial.SimpleRoots.Covering

/-!
# Unramified Analytic and Algebraic Branches of Dominant Affine Projections

Building on `PaperLib.AlgebraicGeometry.Variety.GenericFiber`, this module constructs global
analytic/algebraic branch parametrizations over simply connected complex domains and gives the
parabola degree, fiber-size, and punctured-plane monodromy witnesses:

1. **Unramified analytic and algebraic branches**: over `ℂ`, outside a proper Zariski-closed locus
   `W ⊆ Fin d → ℂ` (`topologicalKrullDim W < d`), on every open simply connected domain
   `U ⊆ Fin d → ℂ` disjoint from `W`, covering-space lifting of the separable root space yields
   `m = affineProjDegree V κ` global analytic section maps
   `G : Fin m → (Fin d → ℂ) → (Fin n → ℂ)` whose coordinate functions are algebraic, parametrizing
   `{x ∈ V | x ∘ κ ∈ U}` with pairwise distinct values above each `z ∈ U`, together with the
   first-`d`-coordinates splitting `F : Fin m → (Fin d → ℂ) → (Fin (n - d) → ℂ)`.
2. **Sharpness and ramification witnesses**: the parabola `{x : Fin 2 → ℂ | x 1 ^ 2 = x 0}` has
   projection degree `2`, generic fiber size `2` for `z ≠ 0`, ramified fiber size `1` at `0`, and
   admits no continuous square-root branch over `{z : ℂ | z ≠ 0}` by monodromy.

## Main results

* `AlgebraicGeometry.exists_analyticOnNhd_branches_of_dominant_proj`,
  `AlgebraicGeometry.exists_analyticOnNhd_branches_of_dominant_castLE`: global analytic and
  algebraic section branches over any open simply connected domain `U` disjoint from `W`.
* `AlgebraicGeometry.affineProjDegree_parabola_finTwo`,
  `AlgebraicGeometry.natCard_fiber_parabola_finTwo_of_ne_zero`,
  `AlgebraicGeometry.natCard_fiber_parabola_finTwo_zero`,
  `AlgebraicGeometry.not_exists_continuous_sq_eq_puncturedPlane`: parabola degree/fiber witnesses
  and punctured-plane monodromy obstruction.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1994,
  `doi:10.1002/9781118032527`.
* R. C. Gunning and H. Rossi, *Analytic Functions of Several Complex Variables*, AMS Chelsea
  Publishing, 2009, `doi:10.1090/chel/368`.
* D. Mumford, *The Red Book of Varieties and Schemes*, Lecture Notes in Mathematics 1358,
  Springer, 1999, `doi:10.1007/b62130`.
* I. R. Shafarevich, *Basic Algebraic Geometry 2: Schemes and Complex Manifolds*, Springer, 1994,
  `doi:10.1007/978-3-642-57956-1`.
* Vahagn Aslanyan, *Complex solutions of polynomial equations on the unit circle*,
  arXiv:2409.12867 (2024) (source licensed under CC BY 4.0).

## Tags

algebraic variety, dominant projection, analytic branches, covering space, monodromy
-/

public section

open Set
open scoped IntermediateField

namespace AlgebraicGeometry

/-! ### Unramified analytic and algebraic branches over simply connected domains -/

section AnalyticBranches

private lemma analyticOnNhd_mvPolynomial_eval {d : ℕ} (p : MvPolynomial (Fin d) ℂ) :
    AnalyticOnNhd ℂ (fun z : Fin d → ℂ ↦ MvPolynomial.eval z p) Set.univ := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using analyticOnNhd_const
  | add p₁ p₂ hp₁ hp₂ =>
    have heq : (fun z : Fin d → ℂ ↦ MvPolynomial.eval z (p₁ + p₂)) =
        (fun z ↦ MvPolynomial.eval z p₁) + (fun z ↦ MvPolynomial.eval z p₂) :=
      funext fun z ↦ map_add _ _ _
    rw [heq]
    exact hp₁.add hp₂
  | mul_X p₁ i hp₁ =>
    have hproj : AnalyticOnNhd ℂ (fun z : Fin d → ℂ ↦ z i) Set.univ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) i).analyticOnNhd Set.univ
    have heq : (fun z : Fin d → ℂ ↦ MvPolynomial.eval z (p₁ * MvPolynomial.X i)) =
        fun z ↦ MvPolynomial.eval z p₁ * z i :=
      funext fun z ↦ by simp only [map_mul, MvPolynomial.eval_X]
    rw [heq]
    exact hp₁.mul hproj

private lemma analyticOnNhd_map_mvPolynomial_coeff {d : ℕ}
    (P : Polynomial (MvPolynomial (Fin d) ℂ)) (i : ℕ) :
    AnalyticOnNhd ℂ (fun z : Fin d → ℂ ↦ (P.map (MvPolynomial.eval z)).coeff i) Set.univ := by
  have hcoeff : (fun z : Fin d → ℂ ↦ (P.map (MvPolynomial.eval z)).coeff i) =
      fun z ↦ MvPolynomial.eval z (P.coeff i) :=
    funext fun z ↦ by simp only [Polynomial.coeff_map]
  rw [hcoeff]
  exact analyticOnNhd_mvPolynomial_eval (P.coeff i)

private lemma analyticOnNhd_eval_map_mvPolynomial {d : ℕ} {U : Set (Fin d → ℂ)}
    {g : (Fin d → ℂ) → ℂ} (hg : AnalyticOnNhd ℂ g U)
    (P : Polynomial (MvPolynomial (Fin d) ℂ)) :
    AnalyticOnNhd ℂ (fun z ↦ (P.map (MvPolynomial.eval z)).eval (g z)) U := by
  have hid : (fun z : Fin d → ℂ ↦ (P.map (MvPolynomial.eval z)).eval (g z)) =
      ∑ i ∈ P.support, fun z ↦ MvPolynomial.eval z (P.coeff i) * (g z) ^ i := by
    ext z
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Finset.sum_apply]
    simp [Polynomial.sum_def]
  rw [hid]
  exact Finset.analyticOnNhd_sum P.support fun i _ ↦
    ((analyticOnNhd_mvPolynomial_eval (P.coeff i)).mono (Set.subset_univ _)).mul (hg.pow i)

private lemma card_roots_toFinset_eq_natDegree_of_separable {p : Polynomial ℂ} (hp : p.Separable) :
    p.roots.toFinset.card = p.natDegree := by
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hp),
    IsAlgClosed.card_roots_eq_natDegree]

private lemma mpoly_of_poly_eval {d : ℕ} (Q : Polynomial (MvPolynomial (Fin d) ℂ)) :
    ∃ p : MvPolynomial (Fin (d + 1)) ℂ,
      (Q ≠ 0 → p ≠ 0) ∧
      ∀ (z : Fin d → ℂ) (w : ℂ),
        MvPolynomial.eval (Fin.snoc z w) p = (Q.map (MvPolynomial.eval z)).eval w := by
  let p : MvPolynomial (Fin (d + 1)) ℂ :=
    Q.eval₂ (MvPolynomial.rename Fin.castSucc).toRingHom (MvPolynomial.X (Fin.last d))
  refine ⟨p, ?_, ?_⟩
  · intro hQ hp0
    let invHom : MvPolynomial (Fin (d + 1)) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Fin d) ℂ) :=
      MvPolynomial.aeval
        (Fin.lastCases Polynomial.X (fun i ↦ Polynomial.C (MvPolynomial.X i)))
    have hinv_cast (r : MvPolynomial (Fin d) ℂ) :
        invHom (MvPolynomial.rename Fin.castSucc r) = Polynomial.C r := by
      induction r using MvPolynomial.induction_on with
      | C c => simp [invHom]
      | add r₁ r₂ hr₁ hr₂ => simp [map_add, hr₁, hr₂]
      | mul_X r₁ i hr₁ =>
        simp [invHom, map_mul, hr₁, Fin.lastCases_castSucc]
    have hinv_eval (q : Polynomial (MvPolynomial (Fin d) ℂ)) :
        invHom (q.eval₂ (MvPolynomial.rename Fin.castSucc).toRingHom
          (MvPolynomial.X (Fin.last d))) = q := by
      refine Polynomial.induction_on' q ?_ ?_
      · intro q₁ q₂ hq₁ hq₂
        rw [Polynomial.eval₂_add, map_add, hq₁, hq₂]
      · intro k r
        rw [Polynomial.eval₂_monomial, map_mul, map_pow]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hinv_cast]
        simp [invHom, Polynomial.C_mul_X_pow_eq_monomial]
    apply hQ
    rw [← hinv_eval Q]
    change invHom p = 0
    rw [hp0, map_zero]
  · intro z w
    dsimp only [p]
    rw [Polynomial.eval_map, Polynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext fun r ↦ by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.eval_rename]
        have hcomp : Fin.snoc z w ∘ Fin.castSucc = z :=
          funext fun i ↦ by simp only [Function.comp_apply, Fin.snoc_castSucc]
        rw [hcomp]
    · simp

/-- Over `ℂ`, for a `d`-dimensional Zariski-closed irreducible variety `V ⊆ Fin n → ℂ` and a
dominant coordinate projection `κ : Fin d → Fin n`, there exists a proper Zariski-closed subset
`W ⊆ Fin d → ℂ` (`topologicalKrullDim W < d`) such that on every open simply connected domain
`U ⊆ Fin d → ℂ` disjoint from `W`, there exist `m = affineProjDegree V κ` global analytic maps
`G : Fin m → (Fin d → ℂ) → (Fin n → ℂ)` with algebraic coordinate functions, pairwise distinct on
`U`, that parametrize `{x ∈ V | (fun i ↦ x (κ i)) ∈ U}` fiberwise. -/
theorem exists_analyticOnNhd_branches_of_dominant_proj
    {n d : ℕ} {V : Set (Fin n → ℂ)} {κ : Fin d → Fin n}
    (hV_closed : @IsClosed (Fin n → ℂ) (affineZariskiTopology ℂ (Fin n)) V)
    (hV_irr : @IsIrreducible (Fin n → ℂ) (affineZariskiTopology ℂ (Fin n)) V)
    (hV_dim : @topologicalKrullDim {x // x ∈ V}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin n))) =
      (d : WithBot ℕ∞))
    (hdom : MvPolynomial.zariskiClosure ℂ ((fun x i ↦ x (κ i)) '' V) = Set.univ) :
    ∃ W : Set (Fin d → ℂ),
      @IsClosed (Fin d → ℂ) (affineZariskiTopology ℂ (Fin d)) W ∧
      @topologicalKrullDim {z // z ∈ W}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin d))) <
        (d : WithBot ℕ∞) ∧
      ∀ (U : Set (Fin d → ℂ)), IsOpen U → SimplyConnectedSpace U → Disjoint U W →
        ∃ G : Fin (affineProjDegree V κ) → (Fin d → ℂ) → (Fin n → ℂ),
          (∀ k, AnalyticOnNhd ℂ (G k) U) ∧
          (∀ k j, ∃ p : MvPolynomial (Fin (d + 1)) ℂ,
            p ≠ 0 ∧ ∀ z ∈ U, MvPolynomial.eval (Fin.snoc z (G k z j)) p = 0) ∧
          (∀ z ∈ U, Function.Injective (fun k ↦ G k z)) ∧
          (∀ z ∈ U, ∀ x : Fin n → ℂ,
            (x ∈ V ∧ (fun i ↦ x (κ i)) = z) ↔ ∃ k, G k z = x) := by
  classical
  -- Step 1: Extract the separable primitive-element parametrization and define `W = Z(D_all)`.
  obtain ⟨D_all, D_den, M, A_bez, B_bez, D_bez, H, P₀, Q_alg, hD_all_ne, _, _, _, hw_spec,
    hQ_van⟩ := exists_separable_fiber_parametrization hV_closed hV_irr hV_dim hdom
  let W : Set (Fin d → ℂ) := MvPolynomial.zeroLocus ℂ (Ideal.span {D_all})
  refine ⟨W, isClosed_affineZariski_zeroLocus _,
    topologicalKrullDim_zeroLocus_singleton_lt hD_all_ne, ?_⟩
  intro U hU_open hU_sc hUW
  have hU_eval_ne : ∀ z ∈ U, MvPolynomial.eval z D_all ≠ 0 := fun z hzU h0 ↦
    (Set.disjoint_left.1 hUW hzU) fun p hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hp
      simp [MvPolynomial.aeval_def, h0]
  -- Step 2: Establish covering-map structure for the specialized root locus over `U`.
  let m : ℕ := affineProjDegree V κ
  let F : U → Polynomial ℂ := fun z ↦ M.map (MvPolynomial.eval z.val)
  have hF_cont : ∀ i ≤ m, Continuous fun z : U ↦ (F z).coeff i := fun i _ ↦
    (continuousOn_univ.1 (analyticOnNhd_map_mvPolynomial_coeff M i).continuousOn).comp
      continuous_subtypeVal
  have hF_deg : ∀ z : U, (F z).natDegree = m := fun z ↦
    (hw_spec z.val (hU_eval_ne z.val z.property)).2.2.1
  have hF_sep : ∀ z : U, (F z).Separable := fun z ↦ by
    obtain ⟨_, hwD_bez, _, hBez_w, _⟩ := hw_spec z.val (hU_eval_ne z.val z.property)
    rw [Polynomial.separable_def]
    refine ⟨Polynomial.C (MvPolynomial.eval z.val D_bez)⁻¹ * A_bez.map (MvPolynomial.eval z.val),
      Polynomial.C (MvPolynomial.eval z.val D_bez)⁻¹ * B_bez.map (MvPolynomial.eval z.val), ?_⟩
    calc (Polynomial.C (MvPolynomial.eval z.val D_bez)⁻¹ * A_bez.map (MvPolynomial.eval z.val)) *
            F z +
          (Polynomial.C (MvPolynomial.eval z.val D_bez)⁻¹ * B_bez.map (MvPolynomial.eval z.val)) *
            (F z).derivative
        = Polynomial.C (MvPolynomial.eval z.val D_bez)⁻¹ *
            (A_bez.map (MvPolynomial.eval z.val) * F z +
              B_bez.map (MvPolynomial.eval z.val) * (F z).derivative) := by ring
      _ = Polynomial.C (MvPolynomial.eval z.val D_bez)⁻¹ *
            Polynomial.C (MvPolynomial.eval z.val D_bez) := by rw [hBez_w]
      _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hwD_bez, map_one]
  let covProj : {q : U × ℂ // (F q.1).IsRoot q.2} → U := fun q ↦ q.val.1
  have hcov : IsCoveringMap covProj :=
    TauCeti.Polynomial.isCoveringMap_fst_isRoot hF_cont hF_deg hF_sep
  -- Step 3: Trivialize the cover over `U` and lift `m` analytic root branches `g`.
  have _ : LocallyPathConnectedSpace U := hU_open.locallyPathConnectedSpace
  have htriv : IsGloballyTrivial covProj := hcov.isGloballyTrivial_of_simplyConnectedSpace
  have _ : Nonempty U := PathConnectedSpace.nonempty
  let z₀ : U := Classical.arbitrary U
  have hcard (z : U) : (F z).roots.toFinset.card = m :=
    (card_roots_toFinset_eq_natDegree_of_separable (hF_sep z)).trans (hF_deg z)
  let e₀ : (F z₀).roots.toFinset ≃ Fin m := (F z₀).roots.toFinset.equivFinOfCardEq (hcard z₀)
  let root₀ (k : Fin m) : ℂ := (e₀.symm k).val
  have hroot₀_isRoot (k : Fin m) : (F z₀).IsRoot (root₀ k) :=
    (Polynomial.mem_roots (hF_sep z₀).ne_zero).1 (Multiset.mem_toFinset.1 (e₀.symm k).property)
  have hsec_ex (k : Fin m) :=
    htriv.forall_existsUnique_section ⟨(z₀, root₀ k), hroot₀_isRoot k⟩
  let sec (k : Fin m) : C(U, {q : U × ℂ // (F q.1).IsRoot q.2}) := (hsec_ex k).choose
  have hsec_proj (k : Fin m) (z : U) : covProj (sec k z) = z :=
    (hsec_ex k).choose_spec.1.1 z
  have hsec_eval (k : Fin m) : sec k z₀ = ⟨(z₀, root₀ k), hroot₀_isRoot k⟩ :=
    (hsec_ex k).choose_spec.1.2
  let g (k : Fin m) : (Fin d → ℂ) → ℂ := fun z ↦
    if hz : z ∈ U then (sec k ⟨z, hz⟩).val.2 else 0
  have hg_cont (k : Fin m) : ContinuousOn (g k) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : U.domRestrict (g k) = fun z' : U ↦ (sec k z').val.2 := funext fun z' ↦ by
      simp [g, z'.property]
    rw [heq]
    exact continuous_snd.comp (continuous_subtypeVal.comp (sec k).continuous)
  have hg_root (k : Fin m) (z : Fin d → ℂ) (hz : z ∈ U) :
      (M.map (MvPolynomial.eval z)).IsRoot (g k z) := by
    have hfst : (sec k ⟨z, hz⟩).val.1 = ⟨z, hz⟩ := hsec_proj k ⟨z, hz⟩
    have hr := (sec k ⟨z, hz⟩).property
    rw [hfst] at hr
    simpa [g, hz, F] using hr
  have hg_analytic (k : Fin m) : AnalyticOnNhd ℂ (g k) U :=
    TauCeti.Polynomial.analyticOnNhd_of_continuousOn_isRoot (d := m) hU_open
      (F := fun z ↦ M.map (MvPolynomial.eval z))
      (fun i _ ↦ (analyticOnNhd_map_mvPolynomial_coeff M i).mono (Set.subset_univ _))
      (fun z hz ↦ (hw_spec z (hU_eval_ne z hz)).2.2.1.le)
      (hg_cont k) (hg_root k)
      (fun z hz ↦ (hw_spec z (hU_eval_ne z hz)).2.2.2.2.1 (g k z) (hg_root k z hz))
  have hinj_g : ∀ z ∈ U, Function.Injective (fun k ↦ g k z) := by
    intro z hz k₁ k₂ heq
    have hsec_eq_at : sec k₁ ⟨z, hz⟩ = sec k₂ ⟨z, hz⟩ := by
      apply Subtype.ext
      apply Prod.ext
      · change covProj (sec k₁ ⟨z, hz⟩) = covProj (sec k₂ ⟨z, hz⟩)
        rw [hsec_proj, hsec_proj]
      · simpa [g, hz] using heq
    have hsec_fun := hcov.eq_of_leftInverse_of_apply_eq (sec k₁).continuous
      (sec k₂).continuous (hsec_proj k₁) (hsec_proj k₂) hsec_eq_at
    have h0 := congrFun hsec_fun z₀
    rw [hsec_eval k₁, hsec_eval k₂] at h0
    exact e₀.symm.injective (Subtype.ext (congrArg (fun q ↦ q.val.2) h0))
  -- Step 4: Reconstruct the ambient variety branches `G` via `H / D_den` and check analyticity,
  -- coordinate algebraicity, pairwise distinctness, and exact fiber exhaustion.
  have hD_den_analytic : AnalyticOnNhd ℂ (fun z ↦ MvPolynomial.eval z D_den) U :=
    (analyticOnNhd_mvPolynomial_eval D_den).mono (Set.subset_univ _)
  let G (k : Fin m) (z : Fin d → ℂ) (j : Fin n) : ℂ :=
    ((H j).map (MvPolynomial.eval z)).eval (g k z) / MvPolynomial.eval z D_den
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro k
    refine AnalyticOnNhd.pi fun j ↦ ?_
    exact (analyticOnNhd_eval_map_mvPolynomial (hg_analytic k) (H j)).div
      hD_den_analytic fun z hz ↦ (hw_spec z (hU_eval_ne z hz)).1
  · intro k j
    obtain ⟨p, hp_ne, hp_eval⟩ := mpoly_of_poly_eval (Q_alg j)
    refine ⟨p, hp_ne (hQ_van j).1, fun z hz ↦ ?_⟩
    rw [hp_eval]
    obtain ⟨_, _, _, _, _, hroot_to_V, _⟩ := hw_spec z (hU_eval_ne z hz)
    obtain ⟨hxV, hxκ, _⟩ := hroot_to_V (g k z) (hg_root k z hz)
    have hv := (hQ_van j).2 (G k z) hxV
    rwa [hxκ] at hv
  · intro z hz k₁ k₂ hGk
    obtain ⟨_, _, _, _, _, hroot_to_V, _⟩ := hw_spec z (hU_eval_ne z hz)
    have hG1 := hroot_to_V (g k₁ z) (hg_root k₁ z hz)
    have hG2 := hroot_to_V (g k₂ z) (hg_root k₂ z hz)
    have hg_eq : g k₁ z = g k₂ z := by
      rw [← hG1.2.2, ← hG2.2.2]
      exact congrArg (fun x ↦ MvPolynomial.eval x P₀) hGk
    exact hinj_g z hz hg_eq
  · intro z hz x
    obtain ⟨_, _, _, _, _, hroot_to_V, hV_to_root⟩ := hw_spec z (hU_eval_ne z hz)
    constructor
    · rintro ⟨hxV, hxκ⟩
      obtain ⟨ht_root, hx_rec⟩ := hV_to_root x hxV hxκ
      let t := MvPolynomial.eval x P₀
      have hsub : ∀ k : Fin m, g k z ∈ (F ⟨z, hz⟩).roots.toFinset := fun k ↦
        Multiset.mem_toFinset.2 ((Polynomial.mem_roots (hF_sep ⟨z, hz⟩).ne_zero).2
          (hg_root k z hz))
      have hsurj : Finset.univ.image (fun k ↦ g k z) = (F ⟨z, hz⟩).roots.toFinset := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hy
          exact hsub k
        · rw [Finset.card_image_of_injective _ (hinj_g z hz), Finset.card_fin, hcard ⟨z, hz⟩]
      have ht_mem : t ∈ (F ⟨z, hz⟩).roots.toFinset :=
        Multiset.mem_toFinset.2 ((Polynomial.mem_roots (hF_sep ⟨z, hz⟩).ne_zero).2 ht_root)
      rw [← hsurj, Finset.mem_image] at ht_mem
      obtain ⟨k, _, hk_eq⟩ := ht_mem
      refine ⟨k, funext fun j ↦ ?_⟩
      change ((H j).map (MvPolynomial.eval z)).eval (g k z) / MvPolynomial.eval z D_den = x j
      rw [hk_eq]
      exact (hx_rec j).symm
    · rintro ⟨k, rfl⟩
      have hmem := hroot_to_V (g k z) (hg_root k z hz)
      exact ⟨hmem.1, hmem.2.1⟩

/-- Specialization of `exists_analyticOnNhd_branches_of_dominant_proj` to the first `d`
coordinates (`κ = Fin.castLE hd`), yielding global analytic and algebraic splitting maps
`F : Fin (affineProjDegree V (Fin.castLE hd)) → (Fin d → ℂ) → (Fin (n - d) → ℂ)` over any open
simply connected domain `U` disjoint from `W`. -/
theorem exists_analyticOnNhd_branches_of_dominant_castLE
    {n d : ℕ} (hd : d ≤ n) {V : Set (Fin n → ℂ)}
    (hV_closed : @IsClosed (Fin n → ℂ) (affineZariskiTopology ℂ (Fin n)) V)
    (hV_irr : @IsIrreducible (Fin n → ℂ) (affineZariskiTopology ℂ (Fin n)) V)
    (hV_dim : @topologicalKrullDim {x // x ∈ V}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin n))) =
      (d : WithBot ℕ∞))
    (hdom : MvPolynomial.zariskiClosure ℂ ((fun x i ↦ x (Fin.castLE hd i)) '' V) = Set.univ) :
    ∃ W : Set (Fin d → ℂ),
      @IsClosed (Fin d → ℂ) (affineZariskiTopology ℂ (Fin d)) W ∧
      @topologicalKrullDim {z // z ∈ W}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin d))) <
        (d : WithBot ℕ∞) ∧
      ∀ (U : Set (Fin d → ℂ)), IsOpen U → SimplyConnectedSpace U → Disjoint U W →
        ∃ F : Fin (affineProjDegree V (Fin.castLE hd)) → (Fin d → ℂ) → (Fin (n - d) → ℂ),
          (∀ k, AnalyticOnNhd ℂ (F k) U) ∧
          (∀ k l, ∃ p : MvPolynomial (Fin (d + 1)) ℂ,
            p ≠ 0 ∧ ∀ z ∈ U, MvPolynomial.eval (Fin.snoc z (F k z l)) p = 0) ∧
          (∀ z ∈ U, Function.Injective (fun k ↦ F k z)) ∧
          (∀ z ∈ U, ∀ w : Fin (n - d) → ℂ,
            (fun j : Fin n ↦
              (Fin.append z w) (j.cast (Nat.add_sub_of_le hd).symm)) ∈ V ↔
            ∃ k, F k z = w) := by
  obtain ⟨W, hW_closed, hW_dim, hbr⟩ :=
    exists_analyticOnNhd_branches_of_dominant_proj hV_closed hV_irr hV_dim hdom
  refine ⟨W, hW_closed, hW_dim, fun U hU_open hU_sc hUW ↦ ?_⟩
  obtain ⟨G, hG_an, hG_alg, hG_inj, hG_fib⟩ := hbr U hU_open hU_sc hUW
  let F : Fin (affineProjDegree V (Fin.castLE hd)) → (Fin d → ℂ) → (Fin (n - d) → ℂ) :=
    fun k z l ↦ G k z ⟨d + l.val, by omega⟩
  have hG_join (k) (z : Fin d → ℂ) (hz : z ∈ U) :
      (fun j : Fin n ↦
        (Fin.append z (F k z)) (j.cast (Nat.add_sub_of_le hd).symm)) = G k z := by
    have hmem := (hG_fib z hz (G k z)).2 ⟨k, rfl⟩
    ext j
    by_cases hj : j.val < d
    · have hidx : (j.cast (Nat.add_sub_of_le hd).symm) = Fin.castAdd (n - d) ⟨j.val, hj⟩ :=
        Fin.ext rfl
      rw [hidx, Fin.append_left]
      exact (congrFun hmem.2 ⟨j.val, hj⟩).symm
    · have hidx : (j.cast (Nat.add_sub_of_le hd).symm) =
          Fin.natAdd d ⟨j.val - d, by omega⟩ := by
        ext; simp; omega
      rw [hidx, Fin.append_right]
      simp only [F]
      congr 1
      ext; simp; omega
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro k
    refine AnalyticOnNhd.pi fun l ↦ ?_
    exact analyticOnNhd_pi_iff.1 (hG_an k) ⟨d + l.val, by omega⟩
  · intro k l
    exact hG_alg k ⟨d + l.val, by omega⟩
  · intro z hz k₁ k₂ hFk
    dsimp only at hFk
    apply hG_inj z hz
    change G k₁ z = G k₂ z
    rw [← hG_join k₁ z hz, ← hG_join k₂ z hz, hFk]
  · intro z hz w
    let x : Fin n → ℂ :=
      fun j ↦ (Fin.append z w) (j.cast (Nat.add_sub_of_le hd).symm)
    have hxκ : (fun i ↦ x (Fin.castLE hd i)) = z := by
      ext i
      have hidx : ((Fin.castLE hd i).cast (Nat.add_sub_of_le hd).symm) =
          Fin.castAdd (n - d) i := Fin.ext rfl
      simp [x, hidx, Fin.append_left]
    constructor
    · intro hxV
      obtain ⟨k, hk⟩ := (hG_fib z hz x).1 ⟨hxV, hxκ⟩
      refine ⟨k, funext fun l ↦ ?_⟩
      change G k z ⟨d + l.val, by omega⟩ = w l
      rw [hk]
      have hidx : ((⟨d + l.val, by omega⟩ : Fin n).cast (Nat.add_sub_of_le hd).symm) =
          Fin.natAdd d l := Fin.ext (by simp)
      simp [x, hidx, Fin.append_right]
    · rintro ⟨k, rfl⟩
      rw [hG_join k z hz]
      exact ((hG_fib z hz (G k z)).2 ⟨k, rfl⟩).1

end AnalyticBranches

/-! ### Parabola degree, fiber cardinality, and monodromy witnesses -/

section ParabolaWitnesses

private lemma parabola_aeval_eq (q : MvPolynomial (Fin 2) ℂ) (t : ℂ) :
    MvPolynomial.aeval ![t ^ 2, t] q =
      (MvPolynomial.aeval ![Polynomial.X ^ 2, Polynomial.X] q).eval t := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add q₁ q₂ h1 h2 => simp [map_add, h1, h2]
  | mul_X q₁ j h1 =>
    fin_cases j <;> simp [map_mul, h1]

private lemma parabola_aeval_on_eq {x : Fin 2 → ℂ} (hx : x 1 ^ 2 = x 0)
    (q : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.aeval x q =
      (MvPolynomial.aeval ![Polynomial.X ^ 2, Polynomial.X] q).eval (x 1) := by
  have hx' : x = ![x 1 ^ 2, x 1] := by
    ext i
    fin_cases i
    · exact hx.symm
    · rfl
  rw [hx']
  exact parabola_aeval_eq q (x 1)

private lemma vanishingIdeal_parabolaFinTwo :
    MvPolynomial.vanishingIdeal ℂ {x : Fin 2 → ℂ | x 1 ^ 2 = x 0} =
      Ideal.span {(MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)} := by
  let V : Set (Fin 2 → ℂ) := {x : Fin 2 → ℂ | x 1 ^ 2 = x 0}
  let p₀ : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0
  let φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval ![Polynomial.X ^ 2, Polynomial.X]
  have hker_sub : MvPolynomial.vanishingIdeal ℂ V ≤ Ideal.span {p₀} := by
    intro q hq
    have hφq : φ q = 0 := by
      apply Polynomial.funext
      intro t
      have hmem : ![t ^ 2, t] ∈ V := by simp [V]
      have hqt := hq ![t ^ 2, t] hmem
      change MvPolynomial.aeval ![t ^ 2, t] q = 0 at hqt
      rw [← parabola_aeval_eq q t, hqt, Polynomial.eval_zero]
    let ψ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.aeval ![MvPolynomial.X 1 ^ 2, MvPolynomial.X 1]
    have hmod_all : ∀ r : MvPolynomial (Fin 2) ℂ, r - ψ r ∈ Ideal.span {p₀} := by
      have hdiff_gen (j : Fin 2) :
          MvPolynomial.X j - ψ (MvPolynomial.X j) ∈ Ideal.span {p₀} := by
        fin_cases j
        · simp only [ψ, MvPolynomial.aeval_X]
          have hneg : MvPolynomial.X (0 : Fin 2) - (![MvPolynomial.X 1 ^ 2, MvPolynomial.X 1]
              (0 : Fin 2)) = -p₀ := by
            simp [p₀]
          change MvPolynomial.X (0 : Fin 2) -
            (![MvPolynomial.X 1 ^ 2, MvPolynomial.X 1] (0 : Fin 2)) ∈ Ideal.span {p₀}
          rw [hneg]
          exact (Ideal.span {p₀}).neg_mem (Ideal.subset_span rfl)
        · simp [ψ]
      intro r
      induction r using MvPolynomial.induction_on with
      | C c => simp [ψ]
      | add r₁ r₂ h1 h2 =>
        rw [map_add, add_sub_add_comm]
        exact Ideal.add_mem _ h1 h2
      | mul_X r₁ j h1 =>
        rw [map_mul]
        have hid : r₁ * MvPolynomial.X j - ψ r₁ * ψ (MvPolynomial.X j) =
            (r₁ - ψ r₁) * MvPolynomial.X j +
              ψ r₁ * (MvPolynomial.X j - ψ (MvPolynomial.X j)) := by
          ring
        rw [hid]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h1) (Ideal.mul_mem_left _ _ (hdiff_gen j))
    have hmod := hmod_all q
    have hψ_eq : ψ q = 0 := by
      let ι : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := Polynomial.aeval (MvPolynomial.X 1)
      have hcomp : ι.comp φ = ψ := by
        ext j
        fin_cases j <;> simp [ι, φ, ψ]
      have h0 : (ι.comp φ) q = 0 := by simp [hφq]
      rwa [hcomp] at h0
    rw [hψ_eq, sub_zero] at hmod
    exact hmod
  refine le_antisymm hker_sub ?_
  rw [Ideal.span_singleton_le_iff_mem]
  intro x hx
  have hx' : x 1 ^ 2 = x 0 := hx
  simp [MvPolynomial.aeval_def, hx']

private lemma isIrreducible_parabolaFinTwo :
    @IsIrreducible (Fin 2 → ℂ) (affineZariskiTopology ℂ (Fin 2))
      {x : Fin 2 → ℂ | x 1 ^ 2 = x 0} := by
  rw [isIrreducible_affineZariski_iff_isPrime_vanishingIdeal, vanishingIdeal_parabolaFinTwo]
  let φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval ![Polynomial.X ^ 2, Polynomial.X]
  have hker : RingHom.ker φ.toRingHom =
      Ideal.span {(MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)} := by
    rw [← vanishingIdeal_parabolaFinTwo]
    ext q
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.mem_vanishingIdeal_iff]
    constructor
    · intro hq x hx
      rw [parabola_aeval_on_eq hx q, hq, Polynomial.eval_zero]
    · intro hq
      apply Polynomial.funext
      intro t
      have ht := hq ![t ^ 2, t] (by simp)
      rw [← parabola_aeval_eq q t]
      simpa [MvPolynomial.aeval_def] using ht
  rw [← hker]
  exact RingHom.ker_isPrime φ.toRingHom

private lemma not_sq_eq_X0_fractionRing {K₀ : Type*} [Field K₀]
    [Algebra (MvPolynomial (Fin 1) ℂ) K₀] [IsFractionRing (MvPolynomial (Fin 1) ℂ) K₀]
    (k : K₀) : k ^ 2 ≠ algebraMap (MvPolynomial (Fin 1) ℂ) K₀ (MvPolynomial.X 0) := by
  intro heq_K₀
  let R := MvPolynomial (Fin 1) ℂ
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := R) k
  have hq0 : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 hq
  have hqK : algebraMap R K₀ q ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
  have heq_R : p ^ 2 = MvPolynomial.X 0 * q ^ 2 := by
    apply IsFractionRing.injective R K₀
    rw [map_pow, map_mul, map_pow]
    rw [← heq_K₀, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hqK)]
  let e : R →ₐ[ℂ] Polynomial ℂ := MvPolynomial.aeval fun _ ↦ Polynomial.X
  let eInv : Polynomial ℂ →ₐ[ℂ] R := Polynomial.aeval (MvPolynomial.X 0)
  have he_inv (r : R) : eInv (e r) = r := by
    induction r using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
    | add r₁ r₂ h1 h2 => simp only [map_add, h1, h2]
    | mul_X r₁ j h1 =>
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      dsimp only [e, eInv]
      rw [map_mul, map_mul, MvPolynomial.aeval_X, Polynomial.aeval_X, h1]
  have heq_poly := congrArg e heq_R
  simp only [map_pow, map_mul] at heq_poly
  have hX0 : e (MvPolynomial.X 0) = Polynomial.X := by
    dsimp only [e]
    rw [MvPolynomial.aeval_X]
  rw [hX0] at heq_poly
  have hq_poly_ne : e q ≠ 0 := fun h0 ↦ hq0 (by
    have h := congrArg eInv h0
    rwa [he_inv, map_zero] at h)
  have hdeg := congrArg Polynomial.natDegree heq_poly
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_mul (pow_ne_zero 2 hq_poly_ne),
    Polynomial.natDegree_pow] at hdeg
  omega

private lemma finrank_eq_two_of_sq_eq_and_adjoin_top
    {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    {x₀ : K₀} {x₁ : L}
    (hx₁_sq : x₁ ^ 2 = algebraMap K₀ L x₀)
    (hx₁_not_mem : ∀ k : K₀, algebraMap K₀ L k ≠ x₁)
    (htop : K₀⟮x₁⟯ = ⊤) :
    Module.finrank K₀ L = 2 := by
  have hx₁_int : IsIntegral K₀ x₁ := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C x₀, Polynomial.monic_X_pow_sub_C x₀ (by decide), ?_⟩
    simp [hx₁_sq]
  have hmin_deg : (minpoly K₀ x₁).natDegree = 2 := by
    have hdvd : minpoly K₀ x₁ ∣ Polynomial.X ^ 2 - Polynomial.C x₀ :=
      minpoly.dvd K₀ x₁ (by simp [hx₁_sq])
    have hle : (minpoly K₀ x₁).natDegree ≤ 2 := by
      calc (minpoly K₀ x₁).natDegree ≤ (Polynomial.X ^ 2 - Polynomial.C x₀).natDegree :=
            Polynomial.natDegree_le_of_dvd hdvd
              (Polynomial.monic_X_pow_sub_C x₀ (by decide)).ne_zero
        _ = 2 := Polynomial.natDegree_X_pow_sub_C x₀
    have hpos : 1 ≤ (minpoly K₀ x₁).natDegree := minpoly.natDegree_pos hx₁_int
    have hne1 : (minpoly K₀ x₁).natDegree ≠ 1 := by
      intro h1
      have ha := Polynomial.eq_X_add_C_of_natDegree_le_one h1.le
      have hcoeff1 : (minpoly K₀ x₁).coeff 1 = 1 := by
        have hlc := minpoly.monic hx₁_int
        rwa [Polynomial.Monic, Polynomial.leadingCoeff, h1] at hlc
      have haeval : Polynomial.aeval x₁ (minpoly K₀ x₁) = 0 := minpoly.aeval K₀ x₁
      rw [ha, hcoeff1] at haeval
      simp only [Polynomial.C_1, one_mul, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
        add_eq_zero_iff_eq_neg] at haeval
      exact hx₁_not_mem (-((minpoly K₀ x₁).coeff 0)) (by simpa [map_neg] using haeval.symm)
    omega
  rw [← LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv, ← htop,
    IntermediateField.adjoin.finrank hx₁_int, hmin_deg]

private lemma adjoin_parabola_eq_top
    {A K₀ L : Type*} [CommRing A] [IsDomain A] [Field K₀] [Field L]
    [Algebra (MvPolynomial (Fin 1) ℂ) K₀] [Algebra A L] [IsFractionRing A L] [Algebra K₀ L]
    (π : MvPolynomial (Fin 2) ℂ →+* A) (hπ_surj : Function.Surjective π)
    (hmapC : ∀ c : ℂ, algebraMap A L (π (MvPolynomial.C c)) =
      algebraMap K₀ L (algebraMap (MvPolynomial (Fin 1) ℂ) K₀ (MvPolynomial.C c)))
    (hmap0 : algebraMap A L (π (MvPolynomial.X 0)) =
      algebraMap K₀ L (algebraMap (MvPolynomial (Fin 1) ℂ) K₀ (MvPolynomial.X 0))) :
    K₀⟮algebraMap A L (π (MvPolynomial.X 1))⟯ = ⊤ := by
  let x₁ : L := algebraMap A L (π (MvPolynomial.X 1))
  rw [eq_top_iff]
  rintro z -
  obtain ⟨a, b, _hb, rfl⟩ := IsFractionRing.div_surjective (A := A) z
  have ha_mem (u : A) : algebraMap A L u ∈ K₀⟮x₁⟯ := by
    obtain ⟨p, rfl⟩ := hπ_surj u
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [hmapC c]
      exact IntermediateField.algebraMap_mem _ _
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add, map_add]
      exact IntermediateField.add_mem _ hp₁ hp₂
    | mul_X p₁ j hp₁ =>
      rw [map_mul, map_mul]
      refine IntermediateField.mul_mem _ hp₁ ?_
      fin_cases j
      · change algebraMap A L (π (MvPolynomial.X 0)) ∈ K₀⟮x₁⟯
        rw [hmap0]
        exact IntermediateField.algebraMap_mem _ _
      · exact IntermediateField.mem_adjoin_simple_self K₀ x₁
  exact IntermediateField.div_mem _ (ha_mem a) (ha_mem b)

/-- The parabola `{x : Fin 2 → ℂ | x 1 ^ 2 = x 0}` has generic fiber degree `2` under projection
to the `0`-th coordinate. -/
theorem affineProjDegree_parabola_finTwo :
    affineProjDegree {x : Fin 2 → ℂ | x 1 ^ 2 = x 0} (fun _ : Fin 1 ↦ (0 : Fin 2)) = 2 := by
  classical
  let V : Set (Fin 2 → ℂ) := {x : Fin 2 → ℂ | x 1 ^ 2 = x 0}
  let κ : Fin 1 → Fin 2 := fun _ ↦ 0
  let R := MvPolynomial (Fin 1) ℂ
  let I := MvPolynomial.vanishingIdeal ℂ V
  let A := MvPolynomial (Fin 2) ℂ ⧸ I
  have hdom : MvPolynomial.zariskiClosure ℂ ((fun x i ↦ x (κ i)) '' V) = Set.univ := by
    have himg : (fun x i ↦ x (κ i)) '' V = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro w
      obtain ⟨r, hr⟩ := IsAlgClosed.isSquare (w 0)
      refine ⟨![w 0, r], ?_, ?_⟩
      · change r ^ 2 = w 0
        rw [sq, ← hr]
      · ext i; fin_cases i; simp [κ]
    rw [himg]
    exact MvPolynomial.zariskiClosure_univ
  have hinj : Function.Injective (affineProjPullback V κ) :=
    affineProjPullback_injective_iff.2 hdom
  have hI_prime : I.IsPrime :=
    isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 isIrreducible_parabolaFinTwo
  let _ : IsDomain A := (Ideal.Quotient.isDomain_iff_prime I).2 hI_prime
  let K₀ := FractionRing R
  let L := FractionRing A
  let _ : Algebra R A := (affineProjPullback V κ).toRingHom.toAlgebra
  let mapKL : K₀ →+* L := IsFractionRing.map (K := K₀) (L := L)
    (j := (affineProjPullback V κ).toRingHom) hinj
  let _ : Algebra K₀ L := mapKL.toAlgebra
  have hmap_R (r : R) : algebraMap K₀ L (algebraMap R K₀ r) =
      algebraMap A L (affineProjPullback V κ r) := by
    change mapKL (algebraMap R K₀ r) = algebraMap A L (algebraMap R A r)
    dsimp only [mapKL]
    exact IsLocalization.map_eq _ r
  rw [affineProjDegree_eq_finrank_fractionRing isIrreducible_parabolaFinTwo hinj]
  let x₀ : K₀ := algebraMap R K₀ (MvPolynomial.X 0)
  let x₁ : L := algebraMap A L (Ideal.Quotient.mk I (MvPolynomial.X 1))
  have hmap0 : algebraMap K₀ L x₀ = algebraMap A L (Ideal.Quotient.mk I (MvPolynomial.X 0)) := by
    change algebraMap K₀ L (algebraMap R K₀ (MvPolynomial.X 0)) = _
    rw [hmap_R, affineProjPullback_X]
  have hx₁_sq : x₁ ^ 2 = algebraMap K₀ L x₀ := by
    have hmem : MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ∈ I := by
      change MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ∈ MvPolynomial.vanishingIdeal ℂ V
      rw [vanishingIdeal_parabolaFinTwo]
      exact Ideal.subset_span rfl
    have hq : Ideal.Quotient.mk I (MvPolynomial.X 1) ^ 2 =
        Ideal.Quotient.mk I (MvPolynomial.X 0) := by
      rw [← sub_eq_zero, ← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact hmem
    rw [hmap0, ← hq, map_pow]
  have hx₁_not_mem : ∀ k : K₀, algebraMap K₀ L k ≠ x₁ := by
    rintro k hk
    have hk2 : algebraMap K₀ L (k ^ 2) = algebraMap K₀ L x₀ := by rw [map_pow, hk, hx₁_sq]
    exact not_sq_eq_X0_fractionRing k (mapKL.injective hk2)
  have htop : K₀⟮x₁⟯ = ⊤ :=
    adjoin_parabola_eq_top (A := A) (K₀ := K₀) (L := L) (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective
      (fun c ↦ by
        rw [hmap_R]
        congr 1
        rw [affineProjPullback_def]
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.rename_C]
        rfl)
      hmap0.symm
  exact finrank_eq_two_of_sq_eq_and_adjoin_top hx₁_sq hx₁_not_mem htop

/-- Every nonzero point `w` has exactly `2` preimages in the parabola `{x | x 1 ^ 2 = x 0}` under
projection to the `0`-th coordinate. -/
theorem natCard_fiber_parabola_finTwo_of_ne_zero {w : ℂ} (hw : w ≠ 0) :
    Nat.card {x : Fin 2 → ℂ | x 1 ^ 2 = x 0 ∧ x 0 = w} = 2 := by
  classical
  obtain ⟨r, hr⟩ := IsAlgClosed.isSquare w
  have hr_sq : r ^ 2 = w := by rw [sq, ← hr]
  have hr_ne : r ≠ 0 := fun h0 ↦ hw (by rw [← hr_sq, h0]; norm_num)
  have hneg_ne : -r ≠ r := fun h ↦ hr_ne (by
    have h2 : (2 : ℂ) * r = 0 := by linear_combination -h
    exact (mul_eq_zero.1 h2).resolve_left (by norm_num))
  let p₁ : Fin 2 → ℂ := ![w, r]
  let p₂ : Fin 2 → ℂ := ![w, -r]
  have hp_ne : p₁ ≠ p₂ := fun h ↦ hneg_ne (congrFun h 1).symm
  have heq : {x : Fin 2 → ℂ | x 1 ^ 2 = x 0 ∧ x 0 = w} = {p₁, p₂} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx1, hx0⟩
      have hsq : x 1 ^ 2 = r ^ 2 := by rw [hx1, hx0, hr_sq]
      rw [sq_eq_sq_iff_eq_or_eq_neg] at hsq
      rcases hsq with h | h
      · left; ext i; fin_cases i <;> simp [p₁, hx0, h]
      · right; ext i; fin_cases i <;> simp [p₂, hx0, h]
    · rintro (rfl | rfl)
      · exact ⟨by simp [p₁, hr_sq], rfl⟩
      · exact ⟨by simp [p₂, hr_sq], rfl⟩
  have heq' : {x : Fin 2 → ℂ | x 1 ^ 2 = x 0 ∧ x 0 = w} =
      (({p₁, p₂} : Finset (Fin 2 → ℂ)) : Set (Fin 2 → ℂ)) := by
    simpa using heq
  rw [heq', Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair hp_ne]

/-- At `w = 0`, the parabola `{x | x 1 ^ 2 = x 0}` has a unique ramified fiber point. -/
theorem natCard_fiber_parabola_finTwo_zero :
    Nat.card {x : Fin 2 → ℂ | x 1 ^ 2 = x 0 ∧ x 0 = 0} = 1 := by
  have heq : {x : Fin 2 → ℂ | x 1 ^ 2 = x 0 ∧ x 0 = 0} = {(0 : Fin 2 → ℂ)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx1, hx0⟩
      rw [hx0, sq_eq_zero_iff] at hx1
      ext i; fin_cases i <;> simp [hx0, hx1]
    · rintro rfl
      simp
  rw [heq, Nat.card_unique]

/-- There is no continuous square-root branch `f : {z : ℂ | z ≠ 0} → ℂ` on the punctured complex
plane satisfying `(f z) ^ 2 = z` everywhere. -/
theorem not_exists_continuous_sq_eq_puncturedPlane :
    ¬ ∃ f : {z : ℂ // z ≠ 0} → ℂ, Continuous f ∧ ∀ z : {z : ℂ // z ≠ 0}, f z ^ 2 = z.val := by
  rintro ⟨f, hf_cont, hf_sq⟩
  -- Step 1: Pull `f` back along the unit loop `γ(t) = exp(2πit)` and normalize by `exp(-πit)`.
  let γ : unitInterval → {z : ℂ // z ≠ 0} := fun t ↦
    ⟨Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)), Complex.exp_ne_zero _⟩
  let h : unitInterval → ℂ := fun t ↦
    f (γ t) * Complex.exp (-(Real.pi * Complex.I * (t : ℝ)))
  have hγ_cont : Continuous γ := Continuous.subtype_mk
    (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtypeVal))) _
  have hh_cont : Continuous h :=
    (hf_cont.comp hγ_cont).mul (Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtypeVal)).neg))
  -- Step 2: Show `h t ∈ {1, -1}` for all `t ∈ [0, 1]` while `h 1 = -h 0`.
  have hh_sq (t : unitInterval) : h t ^ 2 = 1 := by
    simp only [h, mul_pow, hf_sq (γ t), γ, ← Complex.exp_natCast_mul]
    rw [← Complex.exp_add]
    have hexp : 2 * Real.pi * Complex.I * (t : ℝ) +
        (2 : ℕ) * -(Real.pi * Complex.I * (t : ℝ)) = 0 := by
      push_cast; ring
    rw [hexp, Complex.exp_zero]
  have hh_mem (t : unitInterval) : h t = 1 ∨ h t = -1 := by
    have h1 : h t ^ 2 = 1 ^ 2 := by simpa using hh_sq t
    exact sq_eq_sq_iff_eq_or_eq_neg.1 h1
  have hh1 : h 1 = -h 0 := by
    have h1_val : ((1 : unitInterval) : ℝ) = 1 := rfl
    have hγ0 : γ 0 = ⟨1, one_ne_zero⟩ := Subtype.ext (by simp [γ])
    have hγ1 : γ 1 = ⟨1, one_ne_zero⟩ := Subtype.ext (by
      simp only [γ, h1_val, Complex.ofReal_one, mul_one]
      exact Complex.exp_two_pi_mul_I)
    have hh0_val : h 0 = f ⟨1, one_ne_zero⟩ := by simp [h, hγ0]
    have hh1_val : h 1 = -f ⟨1, one_ne_zero⟩ := by simp [h, hγ1]
    rw [hh1_val, hh0_val]
  -- Step 3: Contradict connectedness of `unitInterval` using `dist (h 0) (-h 0) = 2`.
  let U₁ : Set unitInterval := h ⁻¹' Metric.ball (h 0) 1
  let U₂ : Set unitInterval := h ⁻¹' Metric.ball (-h 0) 1
  have hU₁ : IsOpen U₁ := Metric.isOpen_ball.preimage hh_cont
  have hU₂ : IsOpen U₂ := Metric.isOpen_ball.preimage hh_cont
  have hcov : (Set.univ : Set unitInterval) ⊆ U₁ ∪ U₂ := by
    intro t _
    rcases hh_mem t with ht | ht <;> rcases hh_mem 0 with h0 | h0
    · left; simp [U₁, ht, h0]
    · right; simp [U₂, ht, h0]
    · right; simp [U₂, ht, h0]
    · left; simp [U₁, ht, h0]
  have hdisj : (Set.univ ∩ (U₁ ∩ U₂)).Nonempty := by
    refine isPreconnected_univ U₁ U₂ hU₁ hU₂ hcov ?_ ?_
    · exact ⟨0, Set.mem_univ _, by simp [U₁]⟩
    · exact ⟨1, Set.mem_univ _, by simp [U₂, hh1]⟩
  obtain ⟨t, -, ht₁, ht₂⟩ := hdisj
  have hdist_le : dist (h 0) (-h 0) < 2 := by
    have htri := dist_triangle (h 0) (h t) (-h 0)
    have h1 : dist (h 0) (h t) < 1 := by simpa [U₁, dist_comm] using ht₁
    have h2 : dist (h t) (-h 0) < 1 := by simpa [U₂] using ht₂
    linarith
  have hdist_eq : dist (h 0) (-h 0) = 2 := by
    rw [Complex.dist_eq, sub_neg_eq_add, ← two_mul, Complex.norm_mul]
    have hnorm : ‖h 0‖ = 1 := by
      rcases hh_mem 0 with h0 | h0 <;> simp [h0]
    simp [hnorm]
  linarith

end ParabolaWitnesses

end AlgebraicGeometry
