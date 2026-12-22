/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.GenericMatrix
public import PaperLib.Combinatorics.Matroid.ProjectivePlane
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Projective Geometry Matroids, Standard Matrix Representations, and Critical Numbers

This module develops finite- and infinite-dimensional projective geometry matroids
$\mathrm{PG}(V)$ (`Matroid.projGeomMatroid`) over arbitrary division rings, the universal
restriction/minor embedding of simple representable matroids into $\mathrm{PG}(r - 1, K)$,
standard-form $[I_r \mid R]$ matrix representations and block contractions, and the critical
number $\chi_K(A)$ (`Matrix.criticalNumber`) of a matrix column family together with its
dot-product cover equivalence, invertible row-operation invariance, and monotonicity laws.

## Main declarations

- **Projective geometry matroid $\mathrm{PG}(V)$**: `Matroid.projGeomMatroid`, its
  definitional/independence/closure/rank/cardinality API (`projGeomMatroid_indep_iff`,
  `projGeomMatroid_indep_iff_independent`, `projGeomMatroid_fin_three_eq_projPlaneMatroid`,
  `instSimpleProjGeomMatroid`, `projGeomMatroid_rank_eq_finrank`, `projGeomMatroid_ncard_ground`).
- **Universal property & standard `[I_r | R]` representation**:
  `Matroid.exists_isRestriction_iso_projGeomMatroid_of_simple`,
  `Matroid.hasIsoMinor_projGeomMatroid_of_simple`,
  `Matroid.exists_standard_colMatroid_iso_of_isRepresentableOver`,
  `Matrix.fromCols_one_colMatroid_contract_isIso`,
  `Matrix.fromCols_one_colMatroid_contract_fin_add_isIso`.
- **Critical number**: `Matrix.criticalNumber`, `Matrix.criticalNumber_le_iff`,
  `Matrix.criticalNumber_eq_top_iff`, `Matrix.criticalNumber_eq_zero_iff`,
  `Matrix.criticalNumber_le_iff_exists_dotProduct_cover`,
  `Matrix.criticalNumber_mul_of_isUnit_det`, `Matrix.criticalNumber_submatrix_col_le`,
  `Matrix.criticalNumber_fromCols_le_add`, `Matrix.criticalNumber_add_col_le_add_one`,
  `Matrix.criticalNumber_eq_one_of_linearIndependent`.
- **Witnesses**: `Matroid.projGeomMatroid_zmod_two_fin_three_witness`,
  `Matrix.criticalNumber_one_fin_two_zmod_two`,
  `Matrix.criticalNumber_all_nonzero_fin_two_zmod_two`,
  `Matrix.criticalNumber_zero_fin_two_zmod_two`.

## References

* Pu Gao, Jacob Mausberg, Peter Nelson, *Evolution of random representable matroids: minors,
  circuits, connectivity and the critical number*, arXiv:2404.17024 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Set Function Submodule
open scoped LinearAlgebra.Projectivization

/-! ### 1. Projective Geometry Matroids `PG(V)` -/

namespace Matroid

section ProjGeom

variable (K : Type*) [DivisionRing K] (V : Type*) [AddCommGroup V] [Module K V]

/-- The projective geometry matroid $\mathrm{PG}(V)$ over a division ring `K` on a left
`K`-module `V`: the vector matroid on `ℙ K V` determined by the canonical representative map
`Projectivization.rep`. -/
noncomputable def projGeomMatroid : Matroid (ℙ K V) :=
  vectorMatroid K (fun p : ℙ K V ↦ p.rep) Set.univ

/-- Definitional expansion of `Matroid.projGeomMatroid`. -/
theorem projGeomMatroid_def :
    projGeomMatroid K V = vectorMatroid K (fun p : ℙ K V ↦ p.rep) Set.univ := rfl

/-- The ground set of `projGeomMatroid K V` is `Set.univ`. -/
@[simp, grind =]
theorem projGeomMatroid_ground : (projGeomMatroid K V).E = Set.univ := rfl

/-- Every projective geometry matroid `projGeomMatroid K V` is finitary. -/
instance instFinitaryProjGeomMatroid : (projGeomMatroid K V).Finitary := by
  rw [projGeomMatroid_def]; infer_instance

/-- Every projective geometry matroid `projGeomMatroid K V` is linearly representable over `K`. -/
theorem projGeomMatroid_isRepresentableOver : (projGeomMatroid K V).IsRepresentableOver K :=
  vectorMatroid_isRepresentableOver K (fun p : ℙ K V ↦ p.rep) Set.univ

variable {K V}

/-- A subset `I` of `ℙ K V` is independent in `projGeomMatroid K V` iff its representative vectors
are `K`-linearly independent. -/
@[simp, grind =]
theorem projGeomMatroid_indep_iff {I : Set (ℙ K V)} :
    (projGeomMatroid K V).Indep I ↔ LinearIndependent K (fun x : I ↦ x.val.rep) := by
  rw [projGeomMatroid_def, vectorMatroid_indep_iff, and_iff_right (subset_univ I)]

/-- Independence in `projGeomMatroid K V` coincides with `Projectivization.Independent`. -/
theorem projGeomMatroid_indep_iff_independent {I : Set (ℙ K V)} :
    (projGeomMatroid K V).Indep I ↔
      Projectivization.Independent (fun x : I ↦ (x : ℙ K V)) := by
  rw [projGeomMatroid_indep_iff, Projectivization.independent_iff]; rfl

/-- Rescaling `Projectivization.rep` point-by-point by units leaves `projGeomMatroid K V` equal. -/
theorem projGeomMatroid_eq_vectorMatroid_of_units_smul
    {f : ℙ K V → V} (hf : ∀ x, ∃ c : Kˣ, c • f x = x.rep) :
    vectorMatroid K f Set.univ = projGeomMatroid K V := by
  choose c hc using hf
  refine ext_indep rfl fun I _ ↦ ?_
  rw [vectorMatroid_indep_iff, and_iff_right (subset_univ I), projGeomMatroid_indep_iff,
    show (fun x : I ↦ x.val.rep) =
        fun x : I ↦ c x.val • f x.val from funext fun x ↦ (hc x.val).symm]
  exact ⟨fun h ↦ h.units_smul (fun x : I ↦ c x.val), fun h ↦ by
    convert h.units_smul (fun x : I ↦ (c x.val)⁻¹) using 1; ext x; simp⟩

/-- Any section `f` with `Projectivization.mk K (f x) (hne x) = x` defines `projGeomMatroid K V`.
-/
theorem projGeomMatroid_eq_vectorMatroid_of_mk
    {f : ℙ K V → V} (hne : ∀ x, f x ≠ 0)
    (hmk : ∀ x, Projectivization.mk K (f x) (hne x) = x) :
    vectorMatroid K f Set.univ = projGeomMatroid K V :=
  projGeomMatroid_eq_vectorMatroid_of_units_smul fun x ↦ by
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K (f x) (hne x)
    exact ⟨c, hc.trans (by rw [hmk x])⟩

/-- Closure membership in `projGeomMatroid K V` is `K`-linear span membership of representatives. -/
@[simp, grind =]
theorem mem_projGeomMatroid_closure_iff {X : Set (ℙ K V)} {e : ℙ K V} :
    e ∈ (projGeomMatroid K V).closure X ↔ e.rep ∈ span K (Projectivization.rep '' X) := by
  rw [projGeomMatroid_def, mem_vectorMatroid_closure_iff, inter_univ, and_iff_right (mem_univ e)]

/-- Explicit linear-span formula for the closure operator of `projGeomMatroid K V`. -/
theorem projGeomMatroid_closure_eq (X : Set (ℙ K V)) :
    (projGeomMatroid K V).closure X = {e | e.rep ∈ span K (Projectivization.rep '' X)} :=
  Set.ext fun _ ↦ mem_projGeomMatroid_closure_iff

variable (K V)

/-- On `Fin 3 → K`, `projGeomMatroid K (Fin 3 → K)` coincides with `projPlaneMatroid K`. -/
theorem projGeomMatroid_fin_three_eq_projPlaneMatroid :
    projGeomMatroid K (Fin 3 → K) = projPlaneMatroid K := by
  refine ext_indep (by simp) fun I _ ↦ ?_
  rw [projGeomMatroid_indep_iff, projPlaneMatroid_indep_iff]

/-- Every projective geometry matroid `projGeomMatroid K V` is simple. -/
instance instSimpleProjGeomMatroid : (projGeomMatroid K V).Simple := by
  refine simple_iff_loopless_and_forall_pair_indep.mpr ⟨?_, fun e f _ _ ↦ ?_⟩
  · rw [loopless_iff_forall_isNonloop]
    exact fun e _ ↦ indep_singleton.mp
      (projGeomMatroid_indep_iff.mpr (LinearIndepOn.singleton e.rep_ne_zero))
  · by_cases hef : e = f
    · subst hef; rw [pair_eq_singleton, projGeomMatroid_indep_iff]
      exact LinearIndepOn.singleton e.rep_ne_zero
    · rw [projGeomMatroid_indep_iff]
      change LinearIndepOn K Projectivization.rep {e, f}
      rw [linearIndepOn_insert (mem_singleton_iff.not.mpr hef)]
      refine ⟨LinearIndepOn.singleton f.rep_ne_zero, fun hmem ↦ hef ?_⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (image_singleton ▸ hmem)
      simpa only [Projectivization.mk_rep] using
        (Projectivization.mk_eq_mk_iff' K e.rep f.rep e.rep_ne_zero f.rep_ne_zero).mpr ⟨c, hc⟩

private lemma span_rep_univ_eq_top :
    span K (Projectivization.rep '' (Set.univ : Set (ℙ K V))) = ⊤ :=
  eq_top_iff.mpr fun v _ ↦ by
    by_cases hv : v = 0
    · subst hv; exact zero_mem _
    · obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
      rw [show v = (c⁻¹ : Kˣ) • (Projectivization.mk K v hv).rep by rw [← hc, inv_smul_smul]]
      exact Submodule.smul_mem _ (c⁻¹ : Kˣ).val (subset_span ⟨_, mem_univ _, rfl⟩)

/-- Over any finite-dimensional `K`-vector space `V`, `projGeomMatroid K V` has finite rank. -/
instance instRankFiniteProjGeomMatroid [FiniteDimensional K V] :
    (projGeomMatroid K V).RankFinite := by
  rw [projGeomMatroid_def]; infer_instance

/-- Subset rank in `projGeomMatroid K V` equals `Module.finrank` of the representative span. -/
theorem projGeomMatroid_rk_eq_finrank [FiniteDimensional K V] (X : Set (ℙ K V)) :
    (projGeomMatroid K V).rk X = Module.finrank K ↥(span K (Projectivization.rep '' X)) := by
  have h := vectorMatroid_rk_eq_finrank K (fun p : ℙ K V ↦ p.rep) Set.univ X
  rw [inter_univ] at h; exact h

/-- Over any finite-dimensional `K`-vector space `V`, `(projGeomMatroid K V).rank` equals
`Module.finrank K V`. -/
@[simp, grind =]
theorem projGeomMatroid_rank_eq_finrank [FiniteDimensional K V] :
    (projGeomMatroid K V).rank = Module.finrank K V := by
  rw [← rk_ground, projGeomMatroid_ground, projGeomMatroid_rk_eq_finrank,
    span_rep_univ_eq_top K V, finrank_top]

/-- Over any finite-dimensional `K`-vector space `V`, `(projGeomMatroid K V).eRank` equals
`(Module.finrank K V : ℕ∞)`. -/
@[simp, grind =]
theorem projGeomMatroid_eRank_eq_finrank [FiniteDimensional K V] :
    (projGeomMatroid K V).eRank = Module.finrank K V := by
  rw [← cast_rank_eq, projGeomMatroid_rank_eq_finrank]

/-- Over a finite division ring `K` and finite-dimensional `V`, `projGeomMatroid K V` is finite. -/
instance instFiniteProjGeomMatroid [Finite K] [FiniteDimensional K V] :
    (projGeomMatroid K V).Finite := by
  have : Finite V := Module.finite_of_finite K
  exact ⟨Set.toFinite _⟩

end ProjGeom

/-- Over a finite field `K`, the ground-set cardinality of `projGeomMatroid K V` equals the
Gaussian $q$-binomial coefficient `qBinom |K| (finrank K V) 1` (both equal `0` if `V` is infinite
dimensional). -/
theorem projGeomMatroid_ncard_ground (K : Type*) [Field K] [Fintype K]
    (V : Type*) [AddCommGroup V] [Module K V] :
    (projGeomMatroid K V).E.ncard = qBinom (Fintype.card K) (Module.finrank K V) 1 := by
  rw [projGeomMatroid_ground, ncard_univ,
    Projectivization.card_of_finrank K V rfl, qBinom_one_right, Fintype.card_eq_nat_card]

/-! ### 2. Universal Property of `PG(r - 1, K)` and Standard `[I_r | R]` Representations -/

section UniversalAndStandard

private lemma exists_vector_repr_fin_of_simple {K : Type*} [DivisionRing K]
    {α : Type*} {M : Matroid α} [M.RankFinite] (hrep : M.IsRepresentableOver K)
    (hsimp : M.Simple) {r : ℕ} (hrk : M.rank ≤ r) :
    ∃ w : α → (Fin r → K), M = vectorMatroid K w M.E ∧ ∀ a ∈ M.E, w a ≠ 0 := by
  classical
  obtain ⟨v, hv⟩ := hrep
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hBfin : B.Finite := hB.finite
  have hBE : B ⊆ M.E := hB.subset_ground
  have hspan : Submodule.span K (v '' M.E) = Submodule.span K (v '' B) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (image_mono hBE))
    rintro _ ⟨a, haE, rfl⟩
    have ha_cl : a ∈ M.closure B := hB.closure_eq.symm ▸ haE
    rw [hv, mem_vectorMatroid_closure_iff, inter_eq_self_of_subset_left hBE] at ha_cl
    exact ha_cl.2
  let S : Submodule K (M.E →₀ K) := Submodule.span K (v '' M.E)
  have hSfin : Module.Finite K S := by
    change Module.Finite K ↥(Submodule.span K (v '' M.E))
    rw [hspan]
    exact Module.Finite.span_of_finite K (hBfin.image v)
  have hM_rk : Module.finrank K S = M.rank := by
    have hr := vectorMatroid_rank_eq_finrank K v M.E
    rw [← hv] at hr
    exact hr.symm
  let b : Module.Basis (Fin M.rank) K S := Module.finBasisOfFinrankEq K S hM_rk
  let ιemb : Fin M.rank ↪ Fin r := ⟨Fin.castLE hrk, Fin.castLE_injective hrk⟩
  let embL : (Fin M.rank →₀ K) →ₗ[K] (Fin r → K) :=
    (Finsupp.linearEquivFunOnFinite K K (Fin r)).toLinearMap.comp
      (Finsupp.lmapDomain K K ιemb)
  have hembL_inj : Injective embL :=
    (Finsupp.linearEquivFunOnFinite K K (Fin r)).injective.comp
      (Finsupp.mapDomain_injective ιemb.injective)
  let φ : S →ₗ[K] (Fin r → K) := embL.comp b.repr.toLinearMap
  have hφ_inj : Injective φ := hembL_inj.comp b.repr.injective
  let w : α → (Fin r → K) := fun a ↦
    if ha : a ∈ M.E then φ ⟨v a, Submodule.subset_span (mem_image_of_mem v ha)⟩ else 0
  refine ⟨w, hv.trans (ext_indep rfl fun I hIE ↦ ?_), fun a ha h0 ↦ ?_⟩
  · rw [vectorMatroid_ground] at hIE
    rw [vectorMatroid_indep_iff, vectorMatroid_indep_iff, and_iff_right hIE, and_iff_right hIE]
    let fI : I → S := fun x ↦ ⟨v x, Submodule.subset_span (mem_image_of_mem v (hIE x.property))⟩
    have hvI : (fun x : I ↦ v x) = S.subtype ∘ fI := rfl
    have hwI : (fun x : I ↦ w x) = φ ∘ fI := funext fun x ↦ by simp [w, hIE x.property, fI]
    rw [hvI, hwI, LinearMap.linearIndependent_iff S.subtype S.ker_subtype,
      LinearMap.linearIndependent_iff φ (LinearMap.ker_eq_bot.mpr hφ_inj)]
  · have hind : M.Indep {a} := M.indep_of_encard_le_two (singleton_subset_iff.mpr ha) (by simp)
    rw [hv, vectorMatroid_indep_iff] at hind
    let fS : ({a} : Set α) → S := fun x ↦
      ⟨v x, Submodule.subset_span (mem_image_of_mem v
          ((mem_singleton_iff.mp x.property).symm ▸ ha))⟩
    have hwa : w a = φ (fS ⟨a, mem_singleton a⟩) := by simp [w, ha, fS]
    have hfa : fS ⟨a, mem_singleton a⟩ = 0 := hφ_inj (by rw [← hwa, h0, map_zero])
    exact hind.2.ne_zero ⟨a, mem_singleton a⟩ (congr_arg Subtype.val hfa)

private lemma vectorMatroid_indep_iff_projGeomMatroid_image {K : Type*} [DivisionRing K]
    {α V : Type*} [AddCommGroup V] [Module K V]
    {w : α → V} {E : Set α} (hw_ne : ∀ a ∈ E, w a ≠ 0)
    (p : E → ℙ K V) (hp : ∀ x : E, p x = Projectivization.mk K (w x.val) (hw_ne x.val x.property))
    (hp_inj : Injective p) (I : Set E) :
    (vectorMatroid K w E).Indep ((↑) '' I) ↔ (projGeomMatroid K V).Indep (p '' I) := by
  have hIE : ((↑) '' I : Set α) ⊆ E := by rintro a ⟨x, _, rfl⟩; exact x.property
  rw [vectorMatroid_indep_iff, and_iff_right hIE, projGeomMatroid_indep_iff]
  let e₁ : I ≃ ↑((↑) '' I : Set α) := Equiv.Set.image Subtype.val I Subtype.val_injective
  let e₂ : I ≃ ↑(p '' I) := Equiv.Set.image p I hp_inj
  rw [← linearIndependent_equiv e₁, ← linearIndependent_equiv e₂]
  have hc_fun : ∀ x : I, ∃ c : Kˣ, c • w x.val.val = (p x.val).rep := fun x ↦ by
    obtain ⟨c, hc⟩ :=
        Projectivization.exists_smul_eq_mk_rep K (w x.val.val) (hw_ne x.val.val x.val.property)
    exact ⟨c, hc.trans (by rw [hp x.val])⟩
  choose c hc using hc_fun
  have h1 : ((fun x : ↑((↑) '' I : Set α) ↦ w x.val) ∘ e₁) = fun x : I ↦ w x.val.val := rfl
  have h2 : ((fun q : ↑(p '' I) ↦ q.val.rep) ∘ e₂) = fun x : I ↦ c x • w x.val.val :=
    funext fun x ↦ (hc x).symm
  rw [h1, h2]
  exact ⟨fun h ↦ h.units_smul c, fun h ↦ by
    have h' := h.units_smul (fun x ↦ (c x)⁻¹)
    rw [show ((fun x : I ↦ (c x)⁻¹) • fun x : I ↦ c x • w x.val.val) = fun x : I ↦ w x.val.val from
      funext fun x ↦ inv_smul_smul (c x) (w x.val.val)] at h'
    exact h'⟩

/-- **Universal Property of Projective Geometry**: every finite-rank simple `K`-representable
matroid `M` of rank `≤ r` is isomorphic to a restriction of `projGeomMatroid K (Fin r → K)`. -/
theorem exists_isRestriction_iso_projGeomMatroid_of_simple {K : Type*} [DivisionRing K]
    {α : Type*} {M : Matroid α} [M.RankFinite] (hrep : M.IsRepresentableOver K)
    (hsimp : M.Simple) {r : ℕ} (hrk : M.rank ≤ r) :
    ∃ N, N ≤r projGeomMatroid K (Fin r → K) ∧ M.IsIso N := by
  classical
  obtain ⟨w, hMw, hw_ne⟩ := exists_vector_repr_fin_of_simple hrep hsimp hrk
  let p : M.E → ℙ K (Fin r → K) := fun x ↦ Projectivization.mk K (w x.val) (hw_ne x.val x.property)
  have hp_inj : Injective p := fun x y hxy ↦ by
    by_contra hne
    have hxy_val : x.val ≠ y.val := fun h ↦ hne (Subtype.ext h)
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hxy
    have hind : (vectorMatroid K w M.E).Indep {x.val, y.val} :=
        hMw ▸ pair_indep x.property y.property
    rw [vectorMatroid_indep_iff] at hind
    have hli : LinearIndepOn K w {x.val, y.val} := hind.2
    rw [linearIndepOn_insert (mem_singleton_iff.not.mpr hxy_val), image_singleton] at hli
    exact hli.2 (Submodule.mem_span_singleton.mpr ⟨c, hc⟩)
  let R : Set (ℙ K (Fin r → K)) := Set.range p
  let N : Matroid (ℙ K (Fin r → K)) := projGeomMatroid K (Fin r → K) ↾ R
  have hRE : R ⊆ (projGeomMatroid K (Fin r → K)).E := subset_univ R
  refine ⟨N, restrict_isRestriction (projGeomMatroid K (Fin r → K)) R hRE, ⟨?_⟩⟩
  have hNE : N.E = R := restrict_ground_eq
  let e : M.E ≃ N.E :=
    { toFun := fun x ↦ ⟨p x, hNE.symm.subset ⟨x, rfl⟩⟩
      invFun := fun y ↦ (hNE.subset y.property).choose
      left_inv := fun x ↦ hp_inj (hNE.subset (hNE.symm.subset ⟨x, rfl⟩)).choose_spec
      right_inv := fun y ↦ Subtype.ext (hNE.subset y.property).choose_spec }
  refine Iso.ofForallIndep e fun I ↦ ?_
  have heIR : ((↑) '' (e '' I) : Set (ℙ K (Fin r → K))) ⊆ R := by
    rintro q ⟨y, _, rfl⟩; exact hNE.subset y.property
  have himg_eq : ((↑) '' (e '' I) : Set (ℙ K (Fin r → K))) = p '' I := by
    ext q; constructor
    · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩; exact ⟨x, hxI, rfl⟩
    · rintro ⟨x, hxI, rfl⟩; exact ⟨e x, ⟨x, hxI, rfl⟩, rfl⟩
  dsimp only [N]
  rw [restrict_indep_iff, and_iff_left heIR, himg_eq]
  have hMw_indep : ∀ J : Set α, M.Indep J ↔ (vectorMatroid K w M.E).Indep J :=
    fun J ↦ iff_of_eq (congr_arg (fun L : Matroid α ↦ L.Indep J) hMw)
  rw [hMw_indep]
  exact vectorMatroid_indep_iff_projGeomMatroid_image hw_ne p (fun _ ↦ rfl) hp_inj I

/-- **Universal Minor Property of Projective Geometry**: every finite-rank simple
`K`-representable matroid `M` of rank `≤ r` is an isomorphic minor of
`projGeomMatroid K (Fin r → K)`. -/
theorem hasIsoMinor_projGeomMatroid_of_simple {K : Type*} [DivisionRing K]
    {α : Type*} {M : Matroid α} [M.RankFinite] (hrep : M.IsRepresentableOver K)
    (hsimp : M.Simple) {r : ℕ} (hrk : M.rank ≤ r) :
    (projGeomMatroid K (Fin r → K)).HasIsoMinor M := by
  obtain ⟨N, hNle, hIso⟩ := exists_isRestriction_iso_projGeomMatroid_of_simple hrep hsimp hrk
  obtain ⟨D, -, rfl⟩ := hNle.exists_eq_delete
  exact ⟨_, by simpa using contract_delete_isMinor (projGeomMatroid K (Fin r → K)) ∅ D, hIso.symm⟩

/-- **Standard-Form `[I_r | R]` Representation**: every finite `K`-representable matroid `M` is
isomorphic to the column matroid of a block matrix `Matrix.fromCols 1 R` with
`R : Matrix (Fin M.rank) (Fin (M.nullity M.E)) K`. -/
theorem exists_standard_colMatroid_iso_of_isRepresentableOver {K : Type*} [DivisionRing K]
    {α : Type*} {M : Matroid α} [M.Finite] (hrep : M.IsRepresentableOver K) :
    ∃ (R : Matrix (Fin M.rank) (Fin (M.nullity M.E)) K),
      M.IsIso (Matrix.fromCols (1 : Matrix (Fin M.rank) (Fin M.rank) K) R).colMatroid := by
  classical
  obtain ⟨v, hv⟩ := hrep
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hEfin : M.E.Finite := M.ground_finite
  have hBfin : B.Finite := hB.finite
  have hBE : B ⊆ M.E := hB.subset_ground
  have hCfin : (M.E \ B).Finite := hEfin.sdiff
  let _ : Fintype B := hBfin.fintype
  let _ : Fintype ↑(M.E \ B) := hCfin.fintype
  have hBcard : Fintype.card B = M.rank := by
    rw [← hB.ncard_eq_rank, ncard_eq_toFinset_card' B, toFinset_card]
  have hCcard : Fintype.card ↑(M.E \ B) = M.nullity M.E := by
    have hrk := M.rk_add_nullity (hEfin.inter_of_left M.E)
    rw [inter_self, rk_ground] at hrk
    have hsplit : B.ncard + (M.E \ B).ncard = M.E.ncard := by
      rw [← ncard_union_eq disjoint_sdiff_right hBfin hCfin, union_sdiff_cancel hBE]
    rw [hB.ncard_eq_rank] at hsplit
    rw [← toFinset_card, ← ncard_eq_toFinset_card' (M.E \ B)]
    omega
  let eB : Fin M.rank ≃ B := (Fintype.equivFinOfCardEq hBcard).symm
  let eC : Fin (M.nullity M.E) ≃ ↑(M.E \ B) := (Fintype.equivFinOfCardEq hCcard).symm
  let eE : Fin M.rank ⊕ Fin (M.nullity M.E) ≃ M.E :=
    { toFun := Sum.elim (fun i ↦ ⟨(eB i).val, hBE (eB i).property⟩) (fun j ↦ ⟨(eC j).val,
        (eC j).property.1⟩)
      invFun := fun x ↦ if hx : x.val ∈ B then Sum.inl (eB.symm ⟨x.val, hx⟩)
        else Sum.inr (eC.symm ⟨x.val, x.property, hx⟩)
      left_inv := fun x ↦ by
        rcases x with i | j
        · simp [(eB i).property]
        · simp [(eC j).property.2]
      right_inv := fun x ↦ by
        by_cases hx : x.val ∈ B <;> simp [hx] }
  let S : Submodule K (M.E →₀ K) := Submodule.span K (v '' M.E)
  have hspan : Submodule.span K (v '' B) = S := by
    refine le_antisymm (Submodule.span_mono (image_mono hBE)) (Submodule.span_le.mpr ?_)
    rintro _ ⟨a, haE, rfl⟩
    have ha_cl : a ∈ M.closure B := hB.closure_eq.symm ▸ haE
    rw [hv, mem_vectorMatroid_closure_iff, inter_eq_self_of_subset_left hBE] at ha_cl
    exact ha_cl.2
  have hBind : (vectorMatroid K v M.E).Indep B := hv ▸ hB.indep
  have hBli : LinearIndependent K (fun i : Fin M.rank ↦ v (eB i).val) :=
    hBind.2.comp eB eB.injective
  let bvec : Fin M.rank → S := fun i ↦ ⟨v (eB i).val, hspan ▸ Submodule.subset_span
    (mem_image_of_mem v (eB i).property)⟩
  obtain ⟨hS_basis, hS_basis_eq⟩ : ∃ b : Module.Basis (Fin M.rank) K S, ∀ i, b i = bvec i := by
    refine ⟨Module.Basis.mk (LinearIndependent.of_comp S.subtype (v := bvec) hBli)
      fun ⟨u, hu⟩ _ ↦ ?_, fun i ↦ by rw [Module.Basis.coe_mk]⟩
    have hmap : Submodule.map S.subtype (Submodule.span K (Set.range bvec)) =
        Submodule.span K (v '' B) := by
      rw [LinearMap.map_span, ← image_univ, ← image_comp]
      congr 1; ext z
      simp only [mem_image, mem_univ, true_and, comp_apply, Submodule.coe_subtype, bvec]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨(eB i).val, (eB i).property, hi⟩,
        fun ⟨a, haB, ha⟩ ↦ ⟨eB.symm ⟨a, haB⟩, by simpa using ha⟩⟩
    obtain ⟨w, hw, hw_eq⟩ := (hmap.symm ▸ hspan.symm ▸ hu :
      u ∈ Submodule.map S.subtype (Submodule.span K (Set.range bvec)))
    exact (Subtype.ext hw_eq : w = ⟨u, hu⟩) ▸ hw
  let φ : S ≃ₗ[K] (Fin M.rank → K) :=
    hS_basis.repr.trans (Finsupp.linearEquivFunOnFinite K K (Fin M.rank))
  let R : Matrix (Fin M.rank) (Fin (M.nullity M.E)) K :=
    Matrix.of fun i j ↦ φ ⟨v (eC j).val, Submodule.subset_span (mem_image_of_mem v
        (eC j).property.1)⟩ i
  refine ⟨R, ⟨?_⟩⟩
  let A : Matrix (Fin M.rank) (Fin M.rank ⊕ Fin (M.nullity M.E)) K :=
    Matrix.fromCols (1 : Matrix (Fin M.rank) (Fin M.rank) K) R
  have hcol_eq : ∀ x : Fin M.rank ⊕ Fin (M.nullity M.E),
      (fun i ↦ A i x) =
          φ ⟨v (eE x).val, Submodule.subset_span (mem_image_of_mem v (eE x).property)⟩ := by
    rintro (i | j)
    · ext k
      have hbk : (⟨v (eB i).val, Submodule.subset_span (mem_image_of_mem v (hBE
          (eB i).property))⟩ : S) =
          hS_basis i := (hS_basis_eq i).symm
      change (1 : Matrix (Fin M.rank) (Fin M.rank) K) k i = _
      rw [show (⟨v (eE (Sum.inl i)).val,
        Submodule.subset_span (mem_image_of_mem v (eE (Sum.inl i)).property)⟩ : S) =
            hS_basis i from hbk]
      simp [φ, Module.Basis.repr_self, Matrix.one_apply, Finsupp.single_apply, eq_comm]
    · ext k; rfl
  let e : M.E ≃ A.colMatroid.E :=
    { toFun := fun x ↦ ⟨eE.symm x, mem_univ _⟩
      invFun := fun y ↦ eE y.val
      left_inv := fun x ↦ eE.apply_symm_apply x
      right_inv := fun y ↦ Subtype.ext (eE.symm_apply_apply y.val) }
  refine Iso.ofForallIndep e fun I ↦ ?_
  have hIE : ((↑) '' I : Set α) ⊆ M.E := by rintro a ⟨x, _, rfl⟩; exact x.property
  have hv_indep : ∀ J : Set α, M.Indep J ↔ (vectorMatroid K v M.E).Indep J :=
    fun J ↦ iff_of_eq (congr_arg (fun N : Matroid α ↦ N.Indep J) hv)
  rw [hv_indep, vectorMatroid_indep_iff, and_iff_right hIE]
  have himg_eq : ((↑) '' (e '' I) : Set (Fin M.rank ⊕ Fin (M.nullity M.E))) = eE.symm '' I := by
    ext x; constructor
    · rintro ⟨_, ⟨y, hyI, rfl⟩, rfl⟩; exact ⟨y, hyI, rfl⟩
    · rintro ⟨y, hyI, rfl⟩; exact ⟨e y, ⟨y, hyI, rfl⟩, rfl⟩
  rw [himg_eq, Matrix.colMatroid_indep_iff]
  let g : ↑((↑) '' I : Set α) ≃ ↑(eE.symm '' I) :=
    { toFun := fun a ↦ ⟨eE.symm ⟨a.val, hIE a.property⟩, by
        rcases a.property with ⟨x, hxI, hxa⟩
        have hax : (⟨a.val, hIE a.property⟩ : M.E) = x := Subtype.ext hxa.symm
        rw [hax]; exact ⟨x, hxI, rfl⟩⟩
      invFun := fun y ↦ ⟨(eE y.val).val, by
        rcases y.property with ⟨x, hxI, hy⟩
        rw [← hy, eE.apply_symm_apply]; exact ⟨x, hxI, rfl⟩⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  let fI : ↑((↑) '' I : Set α) → S := fun a ↦
    ⟨v a.val, Submodule.subset_span (mem_image_of_mem v (hIE a.property))⟩
  have h1 : (fun a : ↑((↑) '' I : Set α) ↦ v a.val) = S.subtype ∘ fI := rfl
  have h2 : (fun y : ↑(eE.symm '' I) ↦ fun i ↦ A i y.val) ∘ g = φ.toLinearMap ∘ fI := by
    ext a k
    change A k (eE.symm ⟨a.val, hIE a.property⟩) = φ (fI a) k
    rw [congr_fun (hcol_eq (eE.symm ⟨a.val, hIE a.property⟩)) k]
    simp [fI]
  rw [← linearIndependent_equiv g, h1, h2,
    LinearMap.linearIndependent_iff S.subtype S.ker_subtype,
    LinearMap.linearIndependent_iff φ.toLinearMap (LinearMap.ker_eq_bot.mpr φ.injective)]

end UniversalAndStandard

end Matroid

namespace Matrix

section BlockContract

/-- **Matrix Block Contraction Lemma**: contracting the identity columns `Sum.inl '' S` in
`(Matrix.fromCols 1 B).colMatroid` yields a matroid isomorphic to the column matroid of
`Matrix.fromCols 1 (B.submatrix Subtype.val id)` on the complementary rows `{i : m // i ∉ S}`. -/
theorem fromCols_one_colMatroid_contract_isIso {K : Type*} [DivisionRing K]
    {m n : Type*} [Finite m] [DecidableEq m] (B : Matrix m n K) (S : Set m) :
    ((Matrix.fromCols (1 : Matrix m m K) B).colMatroid.contract (Sum.inl '' S)).IsIso
      (Matrix.fromCols (1 : Matrix {i : m // i ∉ S} {i : m // i ∉ S} K)
        (B.submatrix Subtype.val id)).colMatroid := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  let A : Matrix m (m ⊕ n) K := Matrix.fromCols (1 : Matrix m m K) B
  let A' : Matrix {i : m // i ∉ S} ({i : m // i ∉ S} ⊕ n) K :=
    Matrix.fromCols (1 : Matrix {i : m // i ∉ S} {i : m // i ∉ S} K) (B.submatrix Subtype.val id)
  let v : m ⊕ n → (m → K) := fun x i ↦ A i x
  let C : Set (m ⊕ n) := Sum.inl '' S
  let W : Submodule K (m → K) := Submodule.span K (v '' C)
  let π : (m → K) →ₗ[K] ({i : m // i ∉ S} → K) :=
    { toFun := fun u i ↦ u i.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hW_eq_ker : W = LinearMap.ker π := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun u hu ↦ ?_
    · rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      ext q
      have hqr : q.val ≠ r := fun hEq ↦ q.property (hEq ▸ hr)
      simp [π, v, A, one_apply_ne hqr]
    · have hu_eq : u = ∑ r ∈ Finset.univ.filter (· ∈ S), u r • v (Sum.inl r) := by
        ext q
        rw [Finset.sum_apply]
        by_cases hq : q ∈ S
        · rw [Finset.sum_eq_single q]
          · simp [v, A]
          · intro r _ hrq; simp [v, A, one_apply_ne hrq.symm]
          · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩)).elim
        · have huq : u q = 0 := congr_fun (LinearMap.mem_ker.mp hu) ⟨q, hq⟩
          rw [huq, eq_comm]
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hqr : q ≠ r := fun hEq ↦ hq (hEq ▸ (Finset.mem_filter.mp hr).2)
          simp [v, A, one_apply_ne hqr]
      rw [hu_eq]
      exact Submodule.sum_mem W fun r hr ↦ Submodule.smul_mem W (u r)
        (Submodule.subset_span ⟨Sum.inl r, ⟨r, (Finset.mem_filter.mp hr).2, rfl⟩, rfl⟩)
  let qmap : ((m → K) ⧸ W) →ₗ[K] ({i : m // i ∉ S} → K) :=
    Submodule.liftQ W π hW_eq_ker.le
  have hqmap_inj : Injective qmap := LinearMap.ker_eq_bot.mp (by
    rw [Submodule.ker_liftQ, ← hW_eq_ker, Submodule.mkQ_map_self])
  let fwd : {i : m // i ∉ S} ⊕ n → m ⊕ n := Sum.elim (fun i ↦ Sum.inl i.val) Sum.inr
  have hground : (A.colMatroid.contract C).E = Set.univ \ C := by
    rw [Matroid.contract_ground, colMatroid_ground]
  have hfwd_mem : ∀ x, fwd x ∈ (A.colMatroid.contract C).E := by
    intro x; rw [hground]
    rcases x with i | j
    · refine ⟨mem_univ _, ?_⟩
      rintro ⟨r, hr, hEq⟩
      exact i.property (Sum.inl.inj hEq ▸ hr)
    · exact ⟨mem_univ _, by rintro ⟨r, _, hEq⟩; exact Sum.inl_ne_inr hEq⟩
  let e : (A.colMatroid.contract C).E ≃ A'.colMatroid.E :=
    { toFun := fun x ↦ match hx : x.val with
        | .inl i => ⟨Sum.inl ⟨i, fun hiS ↦
            (hground.subset x.property).2 ⟨i, hiS, hx.symm⟩⟩, mem_univ _⟩
        | .inr j => ⟨Sum.inr j, mem_univ _⟩
      invFun := fun y ↦ ⟨fwd y.val, hfwd_mem y.val⟩
      left_inv := fun ⟨x, hx⟩ ↦ by rcases x with i | j <;> simp [fwd]
      right_inv := fun ⟨y, _⟩ ↦ by rcases y with i | j <;> simp [fwd] }
  have he_inl : ∀ (z : (A.colMatroid.contract C).E) (i : m) (hi : z.val = Sum.inl i),
      (e z).val = Sum.inl ⟨i, fun hiS ↦ (hground.subset z.property).2 ⟨i, hiS, hi.symm⟩⟩ := by
    rintro ⟨z, hz⟩ i hi
    rcases z with i' | j'
    · cases Sum.inl.inj hi; rfl
    · exact absurd hi Sum.inr_ne_inl
  have he_inr : ∀ (z : (A.colMatroid.contract C).E) (j : n) (hj : z.val = Sum.inr j),
      (e z).val = Sum.inr j := by
    rintro ⟨z, hz⟩ j hj
    rcases z with i' | j'
    · exact absurd hj Sum.inl_ne_inr
    · cases Sum.inr.inj hj; rfl
  refine ⟨Matroid.Iso.ofForallIndep e fun I ↦ ?_⟩
  have hI_sub : ((↑) '' I : Set (m ⊕ n)) ⊆ Set.univ \ C := by
    rintro _ ⟨x, _, rfl⟩; exact hground.subset x.property
  have hcon_eq : A.colMatroid.contract C =
      Matroid.vectorMatroid K (Submodule.mkQ W ∘ v) (Set.univ \ C) := by
    rw [colMatroid_def, Matroid.vectorMatroid_contract, inter_univ]
  have hcon_indep : ∀ J : Set (m ⊕ n), (A.colMatroid.contract C).Indep J ↔
      (Matroid.vectorMatroid K (Submodule.mkQ W ∘ v) (Set.univ \ C)).Indep J :=
    fun J ↦ by rw [hcon_eq]
  rw [hcon_indep, Matroid.vectorMatroid_indep_iff, and_iff_right hI_sub, colMatroid_indep_iff]
  let g : ↑((↑) '' I : Set (m ⊕ n)) ≃ ↑((↑) '' (e '' I) : Set ({i : m // i ∉ S} ⊕ n)) :=
    { toFun := fun x ↦ ⟨(e ⟨x.val, hground.symm.subset (hI_sub x.property)⟩).val, by
        rcases x.property with ⟨z, hzI, hzx⟩
        have hzx' : (⟨x.val, hground.symm.subset (hI_sub x.property)⟩ :
            (A.colMatroid.contract C).E) = z := Subtype.ext hzx.symm
        rw [hzx']; exact ⟨e z, ⟨z, hzI, rfl⟩, rfl⟩⟩
      invFun := fun y ↦ ⟨fwd y.val, by
        rcases y.property with ⟨_, ⟨z, hzI, rfl⟩, hy⟩
        have hfwd_eq : fwd (e z).val = z.val := congr_arg Subtype.val (e.left_inv z)
        rw [← hy, hfwd_eq]; exact ⟨z, hzI, rfl⟩⟩
      left_inv := fun x ↦ Subtype.ext (by
        dsimp only
        exact congr_arg Subtype.val (e.left_inv ⟨x.val, hground.symm.subset (hI_sub x.property)⟩))
      right_inv := fun y ↦ Subtype.ext (by
        dsimp only
        exact congr_arg Subtype.val (e.right_inv ⟨y.val, mem_univ _⟩)) }
  have hcomp : (fun y : ↑((↑) '' (e '' I) : Set ({i : m // i ∉ S} ⊕ n)) ↦
      fun k ↦ A' k y.val) ∘ g =
      qmap ∘ (fun x : ↑((↑) '' I : Set (m ⊕ n)) ↦ Submodule.mkQ W (v x.val)) := by
    ext x k
    change A' k (e ⟨x.val, hground.symm.subset (hI_sub x.property)⟩).val = π (v x.val) k
    have hcases : (∃ i, x.val = Sum.inl i) ∨ (∃ j, x.val = Sum.inr j) := by
      cases x.val with | inl i => exact Or.inl ⟨i, rfl⟩ | inr j => exact Or.inr ⟨j, rfl⟩
    rcases hcases with ⟨i, hi⟩ | ⟨j, hj⟩
    · rw [he_inl _ i hi]
      simp only [hi, π, v, A, A', Matrix.fromCols_apply_inl, Matrix.one_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hki : k.val = i <;> simp [hki, Subtype.ext_iff]
    · rw [he_inr _ j hj]
      simp [hj, π, v, A, A']
  rw [(linearIndependent_equiv g
      (f := fun y : ↑((↑) '' (e '' I) : Set ({i : m // i ∉ S} ⊕ n)) ↦ fun k ↦ A' k y.val)).symm,
    hcomp, LinearMap.linearIndependent_iff qmap (LinearMap.ker_eq_bot.mpr hqmap_inj)]
  rfl

/-- Specialization of `fromCols_one_colMatroid_contract_isIso` to `Fin (k + r)`: contracting the
first `k` identity columns leaves the block matrix `[I_r | B']` formed by the last `r` rows. -/
theorem fromCols_one_colMatroid_contract_fin_add_isIso {K : Type*} [DivisionRing K]
    {k r : ℕ} {n : Type*} (B : Matrix (Fin (k + r)) n K) :
    ((Matrix.fromCols (1 : Matrix (Fin (k + r)) (Fin (k + r)) K) B).colMatroid.contract
        (Sum.inl '' Set.range (Fin.castAdd r))).IsIso
      (Matrix.fromCols (1 : Matrix (Fin r) (Fin r) K)
        (B.submatrix (Fin.natAdd k) id)).colMatroid := by
  let S : Set (Fin (k + r)) := Set.range (Fin.castAdd r)
  have hnot_mem (j : Fin r) : Fin.natAdd k j ∉ S := by
    rintro ⟨i, hi⟩
    have := congr_arg Fin.val hi
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  let eRow : Fin r ≃ {i : Fin (k + r) // i ∉ S} :=
    { toFun := fun j ↦ ⟨Fin.natAdd k j, hnot_mem j⟩
      invFun := fun i ↦ ⟨i.val.val - k, by
        have hk : k ≤ i.val.val := by
          by_contra hlt
          exact i.property ⟨⟨i.val.val, by omega⟩, Fin.ext (by simp)⟩
        omega⟩
      left_inv := fun j ↦ Fin.ext (by simp)
      right_inv := fun i ↦ Subtype.ext (Fin.ext (by
        have hk : k ≤ i.val.val := by
          by_contra hlt
          exact i.property ⟨⟨i.val.val, by omega⟩, Fin.ext (by simp)⟩
        simp [hk])) }
  let M₁ := (Matrix.fromCols (1 : Matrix {i : Fin (k + r) // i ∉ S} {i : Fin (k + r) // i ∉ S} K)
    (B.submatrix Subtype.val id)).colMatroid
  let M₂ := (Matrix.fromCols (1 : Matrix (Fin r) (Fin r) K)
    (B.submatrix (Fin.natAdd k) id)).colMatroid
  have hsub : (Matrix.fromCols (1 : Matrix (Fin r) (Fin r) K) (B.submatrix (Fin.natAdd k) id)) =
      ((Matrix.fromCols (1 : Matrix {i : Fin (k + r) // i ∉ S} {i : Fin (k + r) // i ∉ S} K)
        (B.submatrix Subtype.val id)).submatrix eRow (Equiv.sumCongr eRow (Equiv.refl n))) := by
    ext i (j | j)
    · simp [Matrix.one_apply, eRow.injective.eq_iff]
    · rfl
  have hiso₁ := fromCols_one_colMatroid_contract_isIso B S
  have hmap : M₂.mapEquiv (Equiv.sumCongr eRow (Equiv.refl n)) = M₁ := by
    dsimp [M₂, M₁]
    rw [hsub]
    exact colMatroid_submatrix_equiv _ eRow (Equiv.sumCongr eRow (Equiv.refl n))
  have hiso₂ : M₁.IsIso M₂ := ⟨(Matroid.Iso.ofEquiv hmap).symm⟩
  exact hiso₁.trans hiso₂

end BlockContract

end Matrix

/-! ### 3. Critical Number of a Matrix -/

namespace Matrix

section CriticalNumber

variable {K : Type*} [DivisionRing K] {n : ℕ} {m : Type*}

/-- The critical number $\chi_K(A)$ of a matrix `A : Matrix (Fin n) m K` over a division ring `K`:
the minimum codimension `d` of a `K`-subspace `S ≤ (Fin n → K)` avoiding all columns of `A`
(taking `⊤` when `A` has a zero column). -/
noncomputable def criticalNumber (A : Matrix (Fin n) m K) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ (d : ℕ) (S : Submodule K (Fin n → K)),
    (d : ℕ∞) = k ∧ Module.finrank K S + d = n ∧ ∀ j : m, (fun i ↦ A i j) ∉ S}

/-- Definitional unfolding of `Matrix.criticalNumber`. -/
theorem criticalNumber_def (A : Matrix (Fin n) m K) :
    A.criticalNumber = sInf {k : ℕ∞ | ∃ (d : ℕ) (S : Submodule K (Fin n → K)),
      (d : ℕ∞) = k ∧ Module.finrank K S + d = n ∧ ∀ j : m, (fun i ↦ A i j) ∉ S} := rfl

private lemma criticalNumber_mem_of_ne_top {A : Matrix (Fin n) m K} (h : A.criticalNumber ≠ ⊤) :
    ∃ (d : ℕ) (S : Submodule K (Fin n → K)),
      (d : ℕ∞) = A.criticalNumber ∧ Module.finrank K S + d = n ∧
        ∀ j : m, (fun i ↦ A i j) ∉ S := by
  let T : Set ℕ∞ := {k : ℕ∞ | ∃ (d : ℕ) (S : Submodule K (Fin n → K)),
    (d : ℕ∞) = k ∧ Module.finrank K S + d = n ∧ ∀ j : m, (fun i ↦ A i j) ∉ S}
  have hne : T.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact h (by rw [criticalNumber_def]; change sInf T = ⊤; rw [hemp, sInf_empty])
  exact csInf_mem hne

/-- Characterization of `A.criticalNumber ≤ k` for `k ≤ n`: there exists a subspace `S` of
codimension `k` (`finrank K S + k = n`) containing no column of `A`. -/
theorem criticalNumber_le_iff (A : Matrix (Fin n) m K) {k : ℕ} (hk : k ≤ n) :
    A.criticalNumber ≤ k ↔
      ∃ S : Submodule K (Fin n → K), Module.finrank K S + k = n ∧ ∀ j : m, (fun i ↦ A i j) ∉ S := by
  refine ⟨fun hle ↦ ?_, fun ⟨S, hdim, hnot⟩ ↦ ?_⟩
  · have hne : A.criticalNumber ≠ ⊤ := fun htop ↦ by
      rw [htop] at hle; exact absurd hle (not_le_of_gt (ENat.natCast_lt_top k))
    obtain ⟨d, S₀, hd_eq, hdim₀, hnot₀⟩ := criticalNumber_mem_of_ne_top hne
    have hdk : d ≤ k := Nat.cast_le.mp (hd_eq.symm ▸ hle)
    have hle_dim : n - k ≤ Module.finrank K S₀ := by omega
    obtain ⟨S, hSS₀, hdimS⟩ := S₀.exists_le_and_finrank_eq hle_dim
    exact ⟨S, by omega, fun j hj ↦ hnot₀ j (hSS₀ hj)⟩
  · rw [criticalNumber_def]
    exact sInf_le ⟨k, S, rfl, hdim, hnot⟩

/-- `A.criticalNumber = ⊤` if and only if `A` has a zero column. -/
theorem criticalNumber_eq_top_iff (A : Matrix (Fin n) m K) :
    A.criticalNumber = ⊤ ↔ ∃ j : m, (fun i ↦ A i j) = 0 := by
  refine ⟨fun htop ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · by_contra hno; push Not at hno
    have hle : A.criticalNumber ≤ n := (criticalNumber_le_iff A le_rfl).mpr
      ⟨⊥, by simp, fun j hj ↦ hno j (by simpa using hj)⟩
    rw [htop] at hle
    exact absurd hle (not_le_of_gt (ENat.natCast_lt_top n))
  · rw [criticalNumber_def]
    have hemp : {k : ℕ∞ | ∃ (d : ℕ) (S : Submodule K (Fin n → K)),
        (d : ℕ∞) = k ∧ Module.finrank K S + d = n ∧ ∀ j' : m, (fun i ↦ A i j') ∉ S} = ∅ := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, S, _, _, hnot⟩
      exact hnot j (hj.symm ▸ S.zero_mem)
    rw [hemp, sInf_empty]

/-- If `A` has no zero column, then `A.criticalNumber ≤ n`. -/
theorem criticalNumber_le_of_no_zero_col (A : Matrix (Fin n) m K)
    (h : ∀ j : m, (fun i ↦ A i j) ≠ 0) : A.criticalNumber ≤ n :=
  (criticalNumber_le_iff A le_rfl).mpr ⟨⊥, by simp, fun j hj ↦ h j (by simpa using hj)⟩

/-- `A.criticalNumber = 0` if and only if `A` has no columns (`IsEmpty m`). -/
theorem criticalNumber_eq_zero_iff (A : Matrix (Fin n) m K) :
    A.criticalNumber = 0 ↔ IsEmpty m := by
  refine ⟨fun h0 ↦ ?_, fun hEmp ↦ ?_⟩
  · have hle : A.criticalNumber ≤ (0 : ℕ) := by simp [h0]
    obtain ⟨S, hdim, hnot⟩ := (criticalNumber_le_iff A (Nat.zero_le n)).mp hle
    have htop : S = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [Module.finrank_fin_fun]; omega)
    exact ⟨fun j ↦ hnot j (htop.symm ▸ Submodule.mem_top)⟩
  · exact le_antisymm ((criticalNumber_le_iff A (Nat.zero_le n)).mpr
      ⟨⊤, by simp, fun j ↦ (hEmp.false j).elim⟩) bot_le

/-- A matrix with empty column index type has critical number `0`. -/
@[simp]
theorem criticalNumber_eq_zero_of_isEmpty [IsEmpty m] (A : Matrix (Fin n) m K) :
    A.criticalNumber = 0 :=
  (criticalNumber_eq_zero_iff A).mpr ‹IsEmpty m›

/-- Any nonempty-column zero matrix has critical number `⊤`. -/
@[simp]
theorem criticalNumber_zero_of_nonempty [Nonempty m] :
    (0 : Matrix (Fin n) m K).criticalNumber = ⊤ :=
  (criticalNumber_eq_top_iff (0 : Matrix (Fin n) m K)).mpr
    ⟨Classical.arbitrary m, funext fun _ ↦ rfl⟩

private lemma criticalNumber_map_linearEquiv (e : (Fin n → K) ≃ₗ[K] (Fin n → K))
    (A B : Matrix (Fin n) m K) (hcol : ∀ j : m, (fun i ↦ B i j) = e (fun i ↦ A i j)) :
    B.criticalNumber = A.criticalNumber := by
  have hset : {k : ℕ∞ | ∃ (d : ℕ) (S : Submodule K (Fin n → K)),
      (d : ℕ∞) = k ∧ Module.finrank K S + d = n ∧ ∀ j : m, (fun i ↦ B i j) ∉ S} =
    {k : ℕ∞ | ∃ (d : ℕ) (S : Submodule K (Fin n → K)),
      (d : ℕ∞) = k ∧ Module.finrank K S + d = n ∧ ∀ j : m, (fun i ↦ A i j) ∉ S} := by
    ext k; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨d, S, rfl, hdim, hnot⟩
      refine ⟨d, S.map e.symm.toLinearMap, rfl, by rwa [LinearEquiv.finrank_map_eq],
        fun j ⟨y, hyS, hy⟩ ↦ ?_⟩
      have hyeq : (fun i ↦ B i j) = y := by rw [hcol j, ← hy]; exact e.apply_symm_apply y
      exact hnot j (hyeq ▸ hyS)
    · rintro ⟨d, S, rfl, hdim, hnot⟩
      refine ⟨d, S.map e.toLinearMap, rfl, by rwa [LinearEquiv.finrank_map_eq],
        fun j ⟨y, hyS, hy⟩ ↦ hnot j (e.injective ((hcol j).symm.trans hy.symm) ▸ hyS)⟩
  rw [criticalNumber_def, criticalNumber_def, hset]

/-- Column restriction decreases or preserves `Matrix.criticalNumber`. -/
theorem criticalNumber_submatrix_col_le {m' : Type*} (A : Matrix (Fin n) m K) (f : m' → m) :
    (A.submatrix id f).criticalNumber ≤ A.criticalNumber := by
  rw [criticalNumber_def, criticalNumber_def]
  exact sInf_le_sInf fun k ⟨d, S, hdk, hdim, hnot⟩ ↦
    ⟨d, S, hdk, hdim, fun j' ↦ hnot (f j')⟩

/-- Column equivalence preserves `Matrix.criticalNumber`. -/
theorem criticalNumber_submatrix_col_equiv {m' : Type*} (A : Matrix (Fin n) m K) (e : m' ≃ m) :
    (A.submatrix id e).criticalNumber = A.criticalNumber :=
  le_antisymm (criticalNumber_submatrix_col_le A e) <| by
    have h := criticalNumber_submatrix_col_le (A.submatrix id e) e.symm
    have he : e ∘ e.symm = id := funext e.apply_symm_apply
    rwa [submatrix_submatrix, Function.id_comp, he, submatrix_id_id] at h

/-- Subadditivity of `Matrix.criticalNumber` under column concatenation `Matrix.fromCols`. -/
theorem criticalNumber_fromCols_le_add {m₁ m₂ : Type*}
    (A : Matrix (Fin n) m₁ K) (B : Matrix (Fin n) m₂ K) :
    (Matrix.fromCols A B).criticalNumber ≤ A.criticalNumber + B.criticalNumber := by
  by_cases hA : A.criticalNumber = ⊤
  · rw [hA, top_add]; exact le_top
  by_cases hB : B.criticalNumber = ⊤
  · rw [hB, add_top]; exact le_top
  obtain ⟨d₁, S₁, hd₁_eq, hdim₁, hnot₁⟩ := criticalNumber_mem_of_ne_top hA
  obtain ⟨d₂, S₂, hd₂_eq, hdim₂, hnot₂⟩ := criticalNumber_mem_of_ne_top hB
  have hS_dim : Module.finrank K ↥(S₁ ⊓ S₂) ≤ n := by
    calc Module.finrank K ↥(S₁ ⊓ S₂) ≤ Module.finrank K (Fin n → K) := Submodule.finrank_le _
      _ = n := Module.finrank_fin_fun K
  let d := n - Module.finrank K ↥(S₁ ⊓ S₂)
  have hsum_dim : Module.finrank K ↥(S₁ ⊔ S₂) + Module.finrank K ↥(S₁ ⊓ S₂) =
      Module.finrank K S₁ + Module.finrank K S₂ :=
    Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
  have hsup_le : Module.finrank K ↥(S₁ ⊔ S₂) ≤ n := by
    calc Module.finrank K ↥(S₁ ⊔ S₂) ≤ Module.finrank K (Fin n → K) := Submodule.finrank_le _
      _ = n := Module.finrank_fin_fun K
  have hd_le : d ≤ d₁ + d₂ := by omega
  have hnot_ab : ∀ x : m₁ ⊕ m₂, (fun i ↦ Matrix.fromCols A B i x) ∉ S₁ ⊓ S₂ := by
    rintro (j₁ | j₂) hmem
    · exact hnot₁ j₁ hmem.1
    · exact hnot₂ j₂ hmem.2
  have hAB_le : (Matrix.fromCols A B).criticalNumber ≤ (d : ℕ∞) := by
    rw [criticalNumber_def]
    exact sInf_le ⟨d, S₁ ⊓ S₂, rfl, by omega, hnot_ab⟩
  rw [← hd₁_eq, ← hd₂_eq, ← Nat.cast_add]
  exact hAB_le.trans (Nat.cast_le.mpr hd_le)

/-- Any matrix with nonempty, `K`-linearly independent columns has critical number `1`. -/
theorem criticalNumber_eq_one_of_linearIndependent [Nonempty m] (A : Matrix (Fin n) m K)
    (hli : LinearIndependent K (fun j : m ↦ fun i ↦ A i j)) : A.criticalNumber = 1 := by
  classical
  have hne0 : A.criticalNumber ≠ 0 := fun h0 ↦
    not_isEmpty_of_nonempty m ((criticalNumber_eq_zero_iff A).mp h0)
  have h1le : 1 ≤ A.criticalNumber := Order.one_le_iff_ne_zero.mpr hne0
  let U : Submodule K (Fin n → K) := Submodule.span K (Set.range fun j : m ↦ fun i ↦ A i j)
  let b : Module.Basis m K U := Module.Basis.span hli
  let ψ : U →ₗ[K] K := b.constr ℕ (fun _ ↦ (1 : K))
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  let φ : (Fin n → K) →ₗ[K] K := ψ.comp (Submodule.projectionOnto U W hUW)
  have hφ_col : ∀ j : m, φ (fun i ↦ A i j) = 1 := fun j ↦ by
    have hjU : (fun i ↦ A i j) ∈ U := Submodule.subset_span ⟨j, rfl⟩
    have hproj : Submodule.projectionOnto U W hUW (fun i ↦ A i j) = ⟨fun i ↦ A i j, hjU⟩ :=
      Submodule.projectionOnto_apply_left hUW ⟨fun i ↦ A i j, hjU⟩
    have hbj : (⟨fun i ↦ A i j, hjU⟩ : U) = b j := (Module.Basis.span_apply hli j).symm
    change ψ (Submodule.projectionOnto U W hUW (fun i ↦ A i j)) = 1
    rw [hproj, hbj]
    simp [ψ]
  let j₀ : m := Classical.arbitrary m
  have hsurj : Function.Surjective φ := fun c ↦
    ⟨c • (fun i ↦ A i j₀), by rw [map_smul, hφ_col j₀, smul_eq_mul, mul_one]⟩
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hdim : Module.finrank K (LinearMap.ker φ) + 1 = n := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
    omega
  have hn_pos : 1 ≤ n := by omega
  have hle1 : A.criticalNumber ≤ (1 : ℕ) :=
    (criticalNumber_le_iff A hn_pos).mpr ⟨LinearMap.ker φ, hdim, fun j hj ↦ by
      have := hφ_col j; rw [LinearMap.mem_ker.mp hj] at this; exact zero_ne_one this⟩
  exact le_antisymm hle1 h1le

/-- Adjoining a nonzero column vector increases `Matrix.criticalNumber` by at most `1`. -/
theorem criticalNumber_add_col_le_add_one (A : Matrix (Fin n) m K) {u : Fin n → K} (hu : u ≠ 0) :
    (Matrix.fromCols A (Matrix.of fun i (_ : Fin 1) ↦ u i)).criticalNumber ≤
      A.criticalNumber + 1 := by
  let B : Matrix (Fin n) (Fin 1) K := Matrix.of fun i _ ↦ u i
  have hB : B.criticalNumber = 1 :=
    criticalNumber_eq_one_of_linearIndependent B (linearIndependent_unique_iff.mpr hu)
  exact (criticalNumber_fromCols_le_add A B).trans (by rw [hB])

end CriticalNumber

section CriticalNumberField

/-- **Dot-Product Cover Equivalence**: over any field `K`, for `k ≤ n`, `A.criticalNumber ≤ k`
holds if and only if there exist `k` vectors `v₀, ..., v_{k-1} ∈ K^n` such that every column of `A`
has nonzero dot product with at least one `v_t`. -/
theorem criticalNumber_le_iff_exists_dotProduct_cover {K : Type*} [Field K]
    {n : ℕ} {m : Type*} (A : Matrix (Fin n) m K) {k : ℕ} (hk : k ≤ n) :
    A.criticalNumber ≤ k ↔
      ∃ v : Fin k → (Fin n → K), ∀ j : m, ∃ t : Fin k, dotProduct (fun i ↦ A i j) (v t) ≠ 0 := by
  rw [criticalNumber_le_iff A hk]
  refine ⟨fun ⟨S, hdim, hnot⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · have hdual_dim : Module.finrank K S.dualAnnihilator = k := by
      have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq S
      rw [Module.finrank_fin_fun] at hsum
      omega
    let b : Module.Basis (Fin k) K S.dualAnnihilator :=
      Module.finBasisOfFinrankEq K S.dualAnnihilator hdual_dim
    let v : Fin k → (Fin n → K) := fun t i ↦ (b t : Module.Dual K (Fin n → K)) (Pi.single i 1)
    have hdot (t : Fin k) (x : Fin n → K) :
        dotProduct x (v t) = (b t : Module.Dual K (Fin n → K)) x := by
      have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : K) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hx, map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct, v]
    refine ⟨v, fun j ↦ ?_⟩
    by_contra hno; push Not at hno
    apply hnot j
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro φ hφ
    have hmem :
        φ ∈ Submodule.span K (Set.range fun t : Fin k ↦ (b t : Module.Dual K (Fin n → K))) := by
      have hrep : (∑ t : Fin k, b.repr ⟨φ, hφ⟩ t • (b t : Module.Dual K (Fin n → K))) = φ := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using
          congr_arg Subtype.val (b.sum_repr ⟨φ, hφ⟩)
      rw [← hrep]
      exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
      (fun _ _ _ h1 ↦ by simp [h1]) hmem
    rintro _ ⟨t, rfl⟩
    rw [← hdot t]
    exact hno t
  · let L : (Fin n → K) →ₗ[K] (Fin k → K) :=
      { toFun := fun x t ↦ dotProduct x (v t)
        map_add' := fun x y ↦ funext fun t ↦ add_dotProduct x y (v t)
        map_smul' := fun c x ↦ funext fun t ↦ smul_dotProduct c x (v t) }
    let S₀ : Submodule K (Fin n → K) := LinearMap.ker L
    have hdim₀ : Module.finrank K (LinearMap.range L) + Module.finrank K S₀ = n := by
      have h := LinearMap.finrank_range_add_finrank_ker L
      rwa [Module.finrank_fin_fun] at h
    have hr_le : Module.finrank K (LinearMap.range L) ≤ k := by
      calc Module.finrank K (LinearMap.range L)
          ≤ Module.finrank K (Fin k → K) := Submodule.finrank_le _
        _ = k := Module.finrank_fin_fun K
    have hle_dim : n - k ≤ Module.finrank K S₀ := by omega
    obtain ⟨S, hSS₀, hdimS⟩ := S₀.exists_le_and_finrank_eq hle_dim
    refine ⟨S, by omega, fun j hj ↦ ?_⟩
    obtain ⟨t, ht⟩ := hv j
    exact ht (congr_fun (LinearMap.mem_ker.mp (hSS₀ hj)) t)

/-- Invertible left multiplication (`IsUnit P.det`) preserves `Matrix.criticalNumber`. -/
theorem criticalNumber_mul_of_isUnit_det {K : Type*} [Field K] {n : ℕ} {m : Type*}
    (P : Matrix (Fin n) (Fin n) K) (hP : IsUnit P.det) (A : Matrix (Fin n) m K) :
    (P * A).criticalNumber = A.criticalNumber := by
  let e : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    { toFun := fun x ↦ P *ᵥ x
      invFun := fun y ↦ P⁻¹ *ᵥ y
      left_inv := fun x ↦ by dsimp only; rw [mulVec_mulVec, nonsing_inv_mul P hP, one_mulVec]
      right_inv := fun y ↦ by dsimp only; rw [mulVec_mulVec, mul_nonsing_inv P hP, one_mulVec]
      map_add' := fun x y ↦ mulVec_add P x y
      map_smul' := fun c x ↦ mulVec_smul P c x }
  exact criticalNumber_map_linearEquiv e A (P * A) fun j ↦ by
    ext i; exact Matrix.mul_apply

end CriticalNumberField

end Matrix

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

namespace Matroid

/-- Non-vacuity witness: the Fano projective geometry `projGeomMatroid (ZMod 2) (Fin 3 → ZMod 2)`
has rank `3`, ground-set cardinality `7`, and is `Simple`. -/
theorem projGeomMatroid_zmod_two_fin_three_witness :
    (projGeomMatroid (ZMod 2) (Fin 3 → ZMod 2)).rank = 3 ∧
      (projGeomMatroid (ZMod 2) (Fin 3 → ZMod 2)).E.ncard = 7 ∧
      (projGeomMatroid (ZMod 2) (Fin 3 → ZMod 2)).Simple := by
  refine ⟨?_, ?_, inferInstance⟩
  · rw [projGeomMatroid_rank_eq_finrank, Module.finrank_fin_fun]
  · rw [projGeomMatroid_ncard_ground, ZMod.card, Module.finrank_fin_fun]
    exact qBinom_two_three_one

end Matroid

namespace Matrix

/-- Positive witness: the `2 × 2` identity matrix over `ZMod 2` has critical number `1`. -/
theorem criticalNumber_one_fin_two_zmod_two :
    (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).criticalNumber = 1 := by
  refine criticalNumber_eq_one_of_linearIndependent _ ?_
  have hfun : (fun (j i : Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j) =
      Pi.basisFun (ZMod 2) (Fin 2) := by
    ext j i; simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
  rw [hfun]
  exact (Pi.basisFun (ZMod 2) (Fin 2)).linearIndependent

/-- Sharpness witness: the `2 × 3` matrix over `ZMod 2` containing all `3` nonzero vectors of
`(ZMod 2)^2` has critical number `2`. -/
theorem criticalNumber_all_nonzero_fin_two_zmod_two :
    (Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
      match j with
      | 0 => if i = 0 then (1 : ZMod 2) else 0
      | 1 => if i = 1 then 1 else 0
      | 2 => 1).criticalNumber = 2 := by
  let A : Matrix (Fin 2) (Fin 3) (ZMod 2) := Matrix.of fun i j ↦
    match j with
    | 0 => if i = 0 then 1 else 0
    | 1 => if i = 1 then 1 else 0
    | 2 => 1
  change A.criticalNumber = 2
  have hle : A.criticalNumber ≤ 2 :=
    criticalNumber_le_of_no_zero_col A fun j h0 ↦ by
      fin_cases j <;> exact one_ne_zero (by first | exact congr_fun h0 0 | exact congr_fun h0 1)
  have hge : 2 ≤ A.criticalNumber := by
    by_contra hlt
    have hle1 : A.criticalNumber ≤ (1 : ℕ) := Order.le_of_lt_add_one (by
      simpa [one_add_one_eq_two] using not_le.mp hlt)
    obtain ⟨v, hv⟩ := (criticalNumber_le_iff_exists_dotProduct_cover A (by decide)).mp hle1
    obtain ⟨t₀, hdot0⟩ := hv 0; obtain ⟨t₁, hdot1⟩ := hv 1; obtain ⟨t₂, hdot2⟩ := hv 2
    rw [Fin.eq_zero t₀] at hdot0; rw [Fin.eq_zero t₁] at hdot1; rw [Fin.eq_zero t₂] at hdot2
    simp only [A, Matrix.of_apply, dotProduct, Fin.sum_univ_two] at hdot0 hdot1 hdot2
    have hz2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    have hv0 : v 0 0 = 1 := hz2 (v 0 0) (by simpa using hdot0)
    have hv1 : v 0 1 = 1 := hz2 (v 0 1) (by simpa using hdot1)
    rw [hv0, hv1] at hdot2; exact hdot2 (by decide)
  exact le_antisymm hle hge

/-- Degenerate-column witness: the `2 × 1` zero matrix over `ZMod 2` has critical number `⊤`. -/
theorem criticalNumber_zero_fin_two_zmod_two :
    (0 : Matrix (Fin 2) (Fin 1) (ZMod 2)).criticalNumber = ⊤ :=
  criticalNumber_zero_of_nonempty

end Matrix

end Witnesses
