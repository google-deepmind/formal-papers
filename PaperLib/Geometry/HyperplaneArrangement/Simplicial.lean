/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldBMY
public import PaperLib.Geometry.HyperplaneArrangement.Melchior
public import PaperLib.Geometry.HyperplaneArrangement.SimplicialCentral
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Connected.Basic

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simplicial Real Projective Line Arrangements

Simplicial line arrangements in the real projective plane `ℙ ℝ (Fin 3 → ℝ)` under standard Lean
axioms: complement connected components as projectivized open cones, characterization of
simplicial arrangements via equality in Melchior's inequality, the triple-point lower bound for
non-near-pencil simplicial arrangements, and explicit triangle and quadrangle witnesses.

## Main declarations

- `Projectivization.lineComplement`, `Projectivization.lineComplement_def`,
  `Projectivization.mem_lineComplement_iff`
- `Projectivization.IsOpenProjSimplex`, `Projectivization.isOpenProjSimplex_def`,
  `Projectivization.isOpenProjSimplex_iff`
- `Projectivization.IsSimplicialLineArrangement`,
  `Projectivization.isSimplicialLineArrangement_def`,
  `Projectivization.isSimplicialLineArrangement_iff`
- `Projectivization.melchior_equality_lineArrangement_iff`,
  `Projectivization.melchior_equality_lineArrangement_nat_iff`
- `Projectivization.simplicial_triple_point_lower_bound`
- `Projectivization.exists_isSimplicialLineArrangement_triangle`,
  `Projectivization.exists_not_isSimplicialLineArrangement_four`

## References

* Marek Janasz, Izabela Leśniak, *On free line arrangements with double, triple and quadruple
  points*, arXiv:2504.05872 (2025) (source licensed under CC BY 4.0).
-/

public section
open scoped Finset

namespace Projectivization
open scoped LinearAlgebra.Projectivization
section ProjectiveSimplicial

/-- Complement in `ℙ ℝ (Fin 3 → ℝ)` of a finite projective line arrangement `𝒜`. -/
noncomputable def lineComplement (𝒜 : Finset (Subspace ℝ (Fin 3 → ℝ))) : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  (⋃ L ∈ 𝒜, (L : Set (ℙ ℝ (Fin 3 → ℝ))))ᶜ

theorem lineComplement_def (𝒜 : Finset (Subspace ℝ (Fin 3 → ℝ))) :
    lineComplement 𝒜 = (⋃ L ∈ 𝒜, (L : Set (ℙ ℝ (Fin 3 → ℝ))))ᶜ := by rfl

@[simp, grind =]
theorem mem_lineComplement_iff (𝒜 : Finset (Subspace ℝ (Fin 3 → ℝ))) (p : ℙ ℝ (Fin 3 → ℝ)) :
    p ∈ lineComplement 𝒜 ↔ ∀ L ∈ 𝒜, p ∉ L := by simp [lineComplement_def]

/-- Predicate that `U ⊆ ℙ ℝ (Fin 3 → ℝ)` is an open projective triangle (simplex), i.e., the
projectivized positive orthant `{ [v] | ∀ i, 0 < e v i }` for some `e : (Fin 3 → ℝ) ≃ₗ[ℝ]
(Fin 3 → ℝ)`. -/
def IsOpenProjSimplex (U : Set (ℙ ℝ (Fin 3 → ℝ))) : Prop :=
  ∃ e : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ),
    U = {p : ℙ ℝ (Fin 3 → ℝ) | ∃ (v : Fin 3 → ℝ) (hv : v ≠ 0),
      Projectivization.mk ℝ v hv = p ∧ ∀ i : Fin 3, 0 < e v i}

theorem isOpenProjSimplex_def (U : Set (ℙ ℝ (Fin 3 → ℝ))) :
    IsOpenProjSimplex U ↔ ∃ e : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ),
      U = {p : ℙ ℝ (Fin 3 → ℝ) | ∃ (v : Fin 3 → ℝ) (hv : v ≠ 0),
        Projectivization.mk ℝ v hv = p ∧ ∀ i : Fin 3, 0 < e v i} := Iff.rfl

@[simp, grind =]
theorem isOpenProjSimplex_iff (U : Set (ℙ ℝ (Fin 3 → ℝ))) :
    IsOpenProjSimplex U ↔ ∃ e : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ),
      U = {p : ℙ ℝ (Fin 3 → ℝ) | ∃ (v : Fin 3 → ℝ) (hv : v ≠ 0),
        Projectivization.mk ℝ v hv = p ∧ ∀ i : Fin 3, 0 < e v i} := Iff.rfl

/-- Predicate that every connected component of the arrangement complement `lineComplement 𝒜` is
an open projective simplex. -/
def IsSimplicialLineArrangement (𝒜 : Finset (Subspace ℝ (Fin 3 → ℝ))) : Prop :=
  ∀ p ∈ lineComplement 𝒜, IsOpenProjSimplex (connectedComponentIn (lineComplement 𝒜) p)

theorem isSimplicialLineArrangement_def (𝒜 : Finset (Subspace ℝ (Fin 3 → ℝ))) :
    IsSimplicialLineArrangement 𝒜 ↔
      ∀ p ∈ lineComplement 𝒜, IsOpenProjSimplex (connectedComponentIn (lineComplement 𝒜) p) :=
  Iff.rfl

@[simp, grind =]
theorem isSimplicialLineArrangement_iff (𝒜 : Finset (Subspace ℝ (Fin 3 → ℝ))) :
    IsSimplicialLineArrangement 𝒜 ↔
      ∀ p ∈ lineComplement 𝒜, IsOpenProjSimplex (connectedComponentIn (lineComplement 𝒜) p) :=
  Iff.rfl

private lemma sign_neg_real (r : ℝ) : SignType.sign (-r) = -SignType.sign r := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [sign_neg h, sign_pos (neg_pos.mpr h)]; rfl
  · simp
  · rw [sign_pos h, sign_neg (neg_lt_zero.mpr h)]

private lemma exists_eval_ne_zero {S : Type*} [AddCommGroup S] [Module ℝ S] {f : S →ₗ[ℝ] ℝ}
    (hf : f ≠ 0) : ∃ v : S, f v ≠ 0 := by
  by_contra h; push Not at h; exact hf (LinearMap.ext h)

private lemma finrank_ker_eq_pred {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {f : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    Module.finrank ℝ (LinearMap.ker f) + 1 = Module.finrank ℝ V := by
  obtain ⟨v, hv⟩ := exists_eval_ne_zero hf
  have htop : LinearMap.range f = ⊤ := Submodule.eq_top_iff'.mpr fun r ↦
    ⟨(r / f v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [htop, finrank_top, Module.finrank_self] at hrn; omega

open HyperplaneArrangement in
private lemma finrank_ker_dim_three {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hdim : Module.finrank ℝ V = 3)
    (hsimple : IsSimpleCentral A) (i : ι) :
    Module.finrank ℝ (LinearMap.ker (A i).1) = 2 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have hnz : (A i).1 ≠ 0 := (isNonzero_iff A).mp ((isSimpleCentral_iff A).mp hsimple).2.1 i
  have := finrank_ker_eq_pred hnz; omega

open HyperplaneArrangement in
private lemma finrank_inf_ker_dim_three {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hdim : Module.finrank ℝ V = 3)
    (hsimple : IsSimpleCentral A) {i j : ι} (hij : i ≠ j) :
    Module.finrank ℝ (LinearMap.ker (A i).1 ⊓ LinearMap.ker (A j).1 : Submodule ℝ V) = 1 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have hinj : Function.Injective (fun k ↦ LinearMap.ker (A k).1) :=
    ((isSimpleCentral_iff A).mp hsimple).2.2
  have hi := finrank_ker_dim_three hdim hsimple i
  have hj := finrank_ker_dim_three hdim hsimple j
  have hlt : LinearMap.ker (A i).1 < LinearMap.ker (A i).1 ⊔ LinearMap.ker (A j).1 :=
    lt_of_le_of_ne le_sup_left fun heq ↦ hinj.ne hij <|
      (Submodule.eq_of_le_of_finrank_eq (heq ▸ le_sup_right) (hj.trans hi.symm)).symm
  have hgt := hi ▸ Submodule.finrank_lt_finrank_of_lt hlt
  have hle :
      Module.finrank ℝ (LinearMap.ker (A i).1 ⊔ LinearMap.ker (A j).1 : Submodule ℝ V) ≤ 3 :=
    hdim ▸ Submodule.finrank_le _
  have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (A i).1) (LinearMap.ker (A j).1)
  omega

open HyperplaneArrangement in
private lemma signOfFace_faceOfDim_three_ne_zero {ι V : Type*} [Finite ι]
    [AddCommGroup V] [Module ℝ V] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A)
    (C : FaceOfDim A 3) (i : ι) : signOfFace A C.val i ≠ 0 := fun hi ↦ by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have hcent : IsCentral A := ((isSimpleCentral_iff A).mp hsimple).1
  have hfin := Submodule.finrank_mono (show zeroSubspace A (signOfFace A C.val) ≤
    LinearMap.ker (A i).1 from fun v hv ↦ (mem_zeroSubspace_iff ..).mp hv i hi)
  rw [← faceDim_eq_finrank_zeroSubspace hcent, C.property,
    finrank_ker_dim_three hdim hsimple i] at hfin; omega

open HyperplaneArrangement in
private lemma faceDim_faceAt_three_of_ne_zero {ι V : Type*} [Finite ι]
    [AddCommGroup V] [Module ℝ V] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hcent : IsCentral A) {x : V}
    (hne : ∀ j : ι, signVector A x j ≠ 0) : faceDim (faceAt A x).val = 3 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  rw [faceDim_eq_finrank_zeroSubspace hcent, signOfFace_faceAt,
    show zeroSubspace A (signVector A x) = ⊤ from
      eq_top_iff.mpr fun _ _ ↦ (mem_zeroSubspace_iff ..).mpr fun j hj ↦ (hne j hj).elim,
    finrank_top, hdim]

private noncomputable def realDualForm (a : ℙ ℝ (Fin 3 → ℝ)) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun v := v ⬝ᵥ a.rep
  map_add' u v := add_dotProduct u v a.rep
  map_smul' c u := by simp [smul_dotProduct]

private lemma mk_neg_eq {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    mk ℝ (-v) (neg_ne_zero.mpr hv) = mk ℝ v hv :=
  (mk_eq_mk_iff' ℝ (-v) v (neg_ne_zero.mpr hv) hv).mpr ⟨-1, by simp⟩

open HyperplaneArrangement in
private lemma signVector_neg {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hcent : IsCentral A) (v : V) :
    signVector A (-v) = -signVector A v := funext fun i ↦ by
  rw [Pi.neg_apply, signVector_apply, signVector_apply, eval_eq_of_isCentral hcent,
    eval_eq_of_isCentral hcent, map_neg]; exact sign_neg_real ((A i).1 v)

private noncomputable def projCentralArr {𝒜 : Finset (Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) : 𝒜 → ((Fin 3 → ℝ) →ₗ[ℝ] ℝ) × ℝ :=
  fun L ↦ (realDualForm (exists_dualLine_eq_of_finrank_two
    ((isProjectiveLineArrangement_iff 𝒜).mp h𝒜 L.val L.property)).choose, 0)

private lemma ker_projCentralArr {𝒜 : Finset (Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (L : 𝒜) :
    LinearMap.ker (projCentralArr h𝒜 L).1 = L.val.submodule := by
  have hex := exists_dualLine_eq_of_finrank_two
      ((isProjectiveLineArrangement_iff 𝒜).mp h𝒜 L.val L.property)
  rw [hex.choose_spec]; ext v; by_cases hv : v = 0
  · subst hv; simp
  · rw [Subspace.mem_submodule_iff _ hv, mem_dualLine_iff, LinearMap.mem_ker]
    conv_rhs => rw [← hex.choose.mk_rep]
    exact (orthogonal_mk hv hex.choose.rep_ne_zero).symm

open HyperplaneArrangement in
private lemma projCentralArr_invariants {𝒜 : Finset (Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hnp : ¬ ∃ p : ℙ ℝ (Fin 3 → ℝ), ∀ L ∈ 𝒜, p ∈ L) :
    IsSimpleCentral (projCentralArr h𝒜) ∧ IsEssential (projCentralArr h𝒜) ∧
      (∀ k : ℕ, multiplicityCount (projCentralArr h𝒜) k = concurrencyCount 𝒜 k) ∧
      (∀ M ∈ intersectionLines (projCentralArr h𝒜), ∃ p : ℙ ℝ (Fin 3 → ℝ),
        M = p.submodule ∧ lineMultiplicity (projCentralArr h𝒜) M = pointMultiplicity 𝒜 p) := by
  classical
  have h𝒜' := (isProjectiveLineArrangement_iff 𝒜).mp h𝒜; have hker := ker_projCentralArr h𝒜
  have hsub_le : ∀ (p : ℙ ℝ (Fin 3 → ℝ)) (L : Subspace ℝ (Fin 3 → ℝ)),
      p.submodule ≤ L.submodule ↔ p ∈ L := fun p L ↦ by
    rw [p.submodule_eq, Submodule.span_singleton_le_iff_mem,
      Subspace.mem_submodule_iff L p.rep_ne_zero, p.mk_rep]
  have hsimple : IsSimpleCentral (projCentralArr h𝒜) := (isSimpleCentral_iff _).mpr
    ⟨(isCentral_iff _).mpr fun _ ↦ rfl, (isNonzero_iff _).mpr fun L h0 ↦ by
        have h2 := h𝒜' L.val L.property
        rw [show L.val.submodule = ⊤ by rw [← hker L, h0]; exact LinearMap.ker_zero, finrank_top,
          Module.finrank_fin_fun] at h2; omega,
      fun L₁ L₂ hEq ↦ Subtype.ext <| Subspace.submodule.injective <| by
        dsimp only at hEq; rwa [← hker L₁, ← hker L₂]⟩
  have hess : IsEssential (projCentralArr h𝒜) := by
    rw [isEssential_iff, eq_bot_iff]; intro v hv; rw [Submodule.mem_bot]; by_contra hv0
    exact hnp ⟨mk ℝ v hv0, fun L hL ↦ (Subspace.mem_submodule_iff L hv0).mp
      (hker ⟨L, hL⟩ ▸ (Submodule.mem_iInf _).mp hv ⟨L, hL⟩)⟩
  have hmult_eq : ∀ p : ℙ ℝ (Fin 3 → ℝ),
      lineMultiplicity (projCentralArr h𝒜) p.submodule = pointMultiplicity 𝒜 p := fun p ↦ by
    rw [lineMultiplicity_def, pointMultiplicity_def]
    refine Finset.card_bij (fun (L : 𝒜) _ ↦ L.val) (fun L hL ↦ Finset.mem_filter.mpr
        ⟨L.property, (hsub_le p L.val).mp (hker L ▸ (Finset.mem_filter.mp hL).2)⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun L hL ↦
        ⟨⟨L, (Finset.mem_filter.mp hL).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hker ⟨L, (Finset.mem_filter.mp hL).1⟩ ▸
            (hsub_le p L).mpr (Finset.mem_filter.mp hL).2⟩, rfl⟩
  have hlines_eq : intersectionLines (projCentralArr h𝒜) =
      (singularPoints 𝒜).image Projectivization.submodule := by
    ext M; rw [intersectionLines_def, Finset.mem_image, Finset.mem_image]; constructor
    · rintro ⟨⟨L₁, L₂⟩, h12, rfl⟩; have hneL : L₁ ≠ L₂ := (Finset.mem_offDiag.mp h12).2.2
      have hdim1 := finrank_inf_ker_dim_three (Module.finrank_fin_fun ℝ) hsimple hneL
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (p := LinearMap.ker (projCentralArr h𝒜 L₁).1 ⊓ LinearMap.ker (projCentralArr h𝒜 L₂).1)
        fun hb ↦ by rw [hb, finrank_bot] at hdim1; omega
      exact ⟨mk ℝ v hv0, (mem_singularPoints_iff h𝒜 _).mpr ((two_le_pointMultiplicity_iff 𝒜 _).mpr
          ⟨L₁.val, L₁.property, L₂.val, L₂.property, fun h ↦ hneL (Subtype.ext h),
            (Subspace.mem_submodule_iff L₁.val hv0).mp (hker L₁ ▸ hv.1),
            (Subspace.mem_submodule_iff L₂.val hv0).mp (hker L₂ ▸ hv.2)⟩),
        Submodule.eq_of_le_of_finrank_eq
          (by rw [submodule_mk, Submodule.span_singleton_le_iff_mem]; exact hv)
          ((mk ℝ v hv0).finrank_submodule.trans hdim1.symm)⟩
    · rintro ⟨p, hp, rfl⟩
      rcases (two_le_pointMultiplicity_iff 𝒜 p).mp ((mem_singularPoints_iff h𝒜 p).mp hp) with
        ⟨L₁, hL₁, L₂, hL₂, hne, hp₁, hp₂⟩
      have hne' : (⟨L₁, hL₁⟩ : 𝒜) ≠ ⟨L₂, hL₂⟩ := fun h ↦ hne (congrArg Subtype.val h)
      exact ⟨(⟨L₁, hL₁⟩, ⟨L₂, hL₂⟩),
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne'⟩,
        (Submodule.eq_of_le_of_finrank_eq
          (le_inf (hker _ ▸ (hsub_le p L₁).mpr hp₁) (hker _ ▸ (hsub_le p L₂).mpr hp₂))
          (p.finrank_submodule.trans (finrank_inf_ker_dim_three
            (Module.finrank_fin_fun ℝ) hsimple hne').symm)).symm⟩
  refine ⟨hsimple, hess, fun k ↦ ?_, fun M hM ↦ ?_⟩
  · rw [multiplicityCount_def, concurrencyCount_def, hlines_eq,
      show ((singularPoints 𝒜).image Projectivization.submodule).filter
          (fun M ↦ lineMultiplicity (projCentralArr h𝒜) M = k) =
        ((singularPoints 𝒜).filter fun p ↦ pointMultiplicity 𝒜 p = k).image
          Projectivization.submodule by
        ext M; simp only [Finset.mem_filter, Finset.mem_image]
        exact ⟨fun ⟨⟨p, hp, hpeq⟩, hm⟩ ↦ ⟨p, ⟨hp, by subst hpeq; rwa [hmult_eq p] at hm⟩, hpeq⟩,
          fun ⟨p, ⟨hp, hm⟩, hpeq⟩ ↦ ⟨⟨p, hp, hpeq⟩, by subst hpeq; exact (hmult_eq p).trans hm⟩⟩,
      Finset.card_image_of_injective _ Projectivization.submodule_injective]
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (hlines_eq ▸ hM); exact ⟨p, rfl, hmult_eq p⟩

open HyperplaneArrangement in
private lemma isOpen_chamber_central {ι : Type*} [Finite ι]
    {A : ι → ((Fin 3 → ℝ) →ₗ[ℝ] ℝ) × ℝ} (hsimple : IsSimpleCentral A) (C : FaceOfDim A 3) :
    IsOpen C.val.val := by
  have hcent : IsCentral A := ((isSimpleCentral_iff A).mp hsimple).1
  rw [show C.val.val = ⋂ i : ι, {v : Fin 3 →
      ℝ | SignType.sign ((A i).1 v) = signOfFace A C.val i} from
    Set.ext fun v ↦ by
      rw [← faceOfSign_signOfFace A C.val, mem_faceOfSign_iff, funext_iff, Set.mem_iInter]
      exact forall_congr' fun i ↦ by
        rw [signVector_apply, eval_eq_of_isCentral hcent, Set.mem_ofPred_eq]]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have hcont : Continuous (fun v : Fin 3 → ℝ ↦ (A i).1 v) :=
    (A i).1.continuous_of_finiteDimensional
  have hnz := signOfFace_faceOfDim_three_ne_zero (Module.finrank_fin_fun ℝ) hsimple C i
  cases hσ : signOfFace A C.val i with
  | zero => exact (hnz hσ).elim
  | pos =>
    convert (isOpen_Ioi (a := (0 : ℝ))).preimage hcont using 1
    ext v; simp [SignType.pos_eq_one, sign_eq_one_iff]
  | neg =>
    convert (isOpen_Iio (a := (0 : ℝ))).preimage hcont using 1
    ext v; simp [SignType.neg_eq_neg_one, sign_eq_neg_one_iff]

private def projChamber {ι : Type*} {A : ι → ((Fin 3 → ℝ) →ₗ[ℝ] ℝ) × ℝ}
    (C : HyperplaneArrangement.FaceOfDim A 3) : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {p : ℙ ℝ (Fin 3 → ℝ) | ∃ (v : Fin 3 → ℝ) (hv : v ≠ 0), mk ℝ v hv = p ∧ v ∈ C.val.val}

open HyperplaneArrangement in
private lemma isOpenProjSimplex_projChamber_iff {ι : Type*}
    {A : ι → ((Fin 3 → ℝ) →ₗ[ℝ] ℝ) × ℝ} (hcent : IsCentral A)
    {C : FaceOfDim A 3} (h0C : (0 : Fin 3 → ℝ) ∉ C.val.val) :
    IsOpenProjSimplex (projChamber C) ↔
      ∃ e : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ), C.val.val = {x : Fin 3 →
          ℝ | ∀ k : Fin 3, 0 < e x k} := by
  refine ⟨?_, fun ⟨e, hC_eq⟩ ↦ ⟨e, Set.ext fun p ↦ by simp [projChamber, hC_eq]⟩⟩
  rintro ⟨e₀, hU₀⟩
  have hpos_or_neg : ∀ (e : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)),
      projChamber C =
        {p | ∃ (v : Fin 3 → ℝ) (hv : v ≠ 0), mk ℝ v hv = p ∧ ∀ k, 0 < e v k} →
      ∀ x ∈ C.val.val, (∀ k : Fin 3, 0 < e x k) ∨ (∀ k : Fin 3, e x k < 0) := fun e hU x hxC ↦ by
    have hx0 : x ≠ 0 := fun h ↦ h0C (h ▸ hxC)
    have hmem : mk ℝ x hx0 ∈ projChamber C := ⟨x, hx0, rfl, hxC⟩
    rw [hU] at hmem
    obtain ⟨v, hv, hmk, hv_pos⟩ := hmem
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℝ v x hv hx0).mp hmk
    have hmul : ∀ k, 0 < c * e x k := fun k ↦ by
      simpa [← hc, map_smul, Pi.smul_apply, smul_eq_mul] using hv_pos k
    rcases lt_or_gt_of_ne (fun h : c = 0 ↦ hv (by rw [← hc, h, zero_smul])) with hlt | hgt
    · exact Or.inr fun k ↦ neg_of_mul_pos_right (hmul k) hlt.le
    · exact Or.inl fun k ↦ pos_of_mul_pos_right (hmul k) hgt.le
  obtain ⟨x₀, hx₀C⟩ := C.val.property.1
  obtain ⟨e, hU, hpos0⟩ : ∃ e : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ),
      projChamber C =
        {p | ∃ (v : Fin 3 → ℝ) (hv : v ≠ 0), mk ℝ v hv = p ∧ ∀ k, 0 < e v k} ∧
        ∀ k : Fin 3, 0 < e x₀ k := by
    rcases hpos_or_neg e₀ hU₀ x₀ hx₀C with hp | hn
    · exact ⟨e₀, hU₀, hp⟩
    · let e' : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
        { toFun := fun v ↦ -e₀ v, invFun := fun v ↦ e₀.symm (-v),
          map_add' := fun x y ↦ by simp [add_comm], map_smul' := fun c x ↦ by simp,
          left_inv := fun x ↦ by simp, right_inv := fun x ↦ by simp }
      refine ⟨e', hU₀.trans (Set.ext fun p ↦ ⟨?_, ?_⟩), fun k ↦ by simpa [e'] using hn k⟩ <;>
        rintro ⟨v, hv, rfl, hvp⟩ <;>
        exact ⟨-v, neg_ne_zero.mpr hv, mk_neg_eq hv, fun k ↦ by simpa [e'] using hvp k⟩
  have hC_all_pos : ∀ x ∈ C.val.val, ∀ k : Fin 3, 0 < e x k := fun x hx k ↦
    C.val.property.convex.isPreconnected.lt_of_ne
      ((LinearMap.proj k).comp e.toLinearMap).continuous_of_finiteDimensional.continuousOn
      (fun y hy h0 ↦ (hpos_or_neg e hU y hy).elim (fun hp ↦ (hp k).ne' h0)
        (fun hn ↦ (hn k).ne h0))
      ⟨x₀, hx₀C, hpos0 k⟩ hx
  refine ⟨e, Set.ext fun x ↦ ⟨hC_all_pos x, fun hx_pos ↦ ?_⟩⟩
  have hx0 : x ≠ 0 := fun h ↦ by
    have := hx_pos 0; rw [h, map_zero] at this; exact lt_irrefl 0 this
  have hmem : mk ℝ x hx0 ∈ projChamber C := by rw [hU]; exact ⟨x, hx0, rfl, hx_pos⟩
  obtain ⟨v, hv, hmk, hvC⟩ := hmem
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℝ v x hv hx0).mp hmk
  have hcpos : 0 < c := pos_of_mul_pos_left (by
    simpa [← hc, map_smul, Pi.smul_apply, smul_eq_mul] using hC_all_pos v hvC 0) (hx_pos 0).le
  rw [← faceAt_eq_of_mem hvC, coe_faceAt, mem_faceOfPoint_iff,
    show x = c⁻¹ • v by rw [← hc, smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul]]
  exact signVector_smul_pos hcent (inv_pos.mpr hcpos) v

open HyperplaneArrangement in
private lemma connectedComponentIn_projChamber {𝒜 : Finset (Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hnp : ¬ ∃ p : ℙ ℝ (Fin 3 → ℝ), ∀ L ∈ 𝒜, p ∈ L) :
    let A := projCentralArr h𝒜
    (∀ C : FaceOfDim A 3, (0 : Fin 3 → ℝ) ∉ C.val.val) ∧
    (∀ C : FaceOfDim A 3, projChamber C ⊆ lineComplement 𝒜) ∧
    (∀ p ∈ lineComplement 𝒜, ∃ C : FaceOfDim A 3, p ∈ projChamber C) ∧
    (∀ C : FaceOfDim A 3, ∀ p ∈ projChamber C,
      connectedComponentIn (lineComplement 𝒜) p = projChamber C) := by
  obtain ⟨hsimple, -, -, -⟩ := projCentralArr_invariants h𝒜 hnp
  have hcent : IsCentral (projCentralArr h𝒜) := ((isSimpleCentral_iff _).mp hsimple).1
  let A := projCentralArr h𝒜; have hker := ker_projCentralArr h𝒜
  have h𝒜_ne : 𝒜.Nonempty := by
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
    exact hnp ⟨mk ℝ ![1, 0, 0] (by intro h; simpa using congr_fun h 0), fun L hL ↦ by
      rw [hem] at hL; exact (Finset.notMem_empty _ hL).elim⟩
  have hmem_L : ∀ (v : Fin 3 → ℝ) (hv : v ≠ 0) (L : 𝒜), mk ℝ v hv ∈ L.val ↔ (A L).1 v = 0 :=
    fun v hv L ↦ by rw [← Subspace.mem_submodule_iff L.val hv, ← hker L, LinearMap.mem_ker]
  have hC_nz_val : ∀ (C : FaceOfDim A 3) (v : Fin 3 → ℝ), v ∈ C.val.val → ∀ L : 𝒜, (A L).1 v ≠ 0 :=
    fun C v hvC L h0 ↦ signOfFace_faceOfDim_three_ne_zero (Module.finrank_fin_fun ℝ) hsimple C L
      (by rw [signOfFace_eq_signVector hvC, signVector_apply,
        eval_eq_of_isCentral hcent, h0, sign_zero])
  have hzero_not_mem : ∀ C : FaceOfDim A 3, (0 : Fin 3 → ℝ) ∉ C.val.val :=
    fun C h0C ↦ by obtain ⟨L₀, hL₀⟩ := h𝒜_ne; exact hC_nz_val C 0 h0C ⟨L₀, hL₀⟩ (map_zero _)
  have hC_sub_compl : ∀ C : FaceOfDim A 3, projChamber C ⊆ lineComplement 𝒜 :=
    fun C p ⟨v, hv, heq, hvC⟩ ↦ by
      subst heq; rw [mem_lineComplement_iff]; intro L hL hpL
      exact hC_nz_val C v hvC ⟨L, hL⟩ ((hmem_L v hv ⟨L, hL⟩).mp hpL)
  have himg_eq : ∀ C : FaceOfDim A 3,
      projChamber C = mk' ℝ '' (Subtype.val ⁻¹' C.val.val : Set {v : Fin 3 → ℝ // v ≠ 0}) :=
          fun C ↦ by
    ext p; simp only [projChamber, Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, mk'_eq_mk,
      Subtype.exists]
    exact ⟨fun ⟨v, hv, h1, h2⟩ ↦ ⟨v, hv, h2, h1⟩, fun ⟨v, hv, h1, h2⟩ ↦ ⟨v, hv, h2, h1⟩⟩
  have hC_open : ∀ C : FaceOfDim A 3, IsOpen (projChamber C) := fun C ↦
    himg_eq C ▸ isOpenQuotientMap_mk'.isOpenMap _
      ((isOpen_chamber_central hsimple C).preimage continuous_subtypeVal)
  have hC_conn : ∀ C : FaceOfDim A 3, IsConnected (projChamber C) := fun C ↦ by
    obtain ⟨v, hvC⟩ := C.val.property.1; let S : Set {v : Fin 3 → ℝ // v ≠ 0} :=
        Subtype.val ⁻¹' C.val.val
    have himg : Subtype.val '' S = C.val.val :=
      Set.image_preimage_eq_iff.mpr fun w hwC ↦ ⟨⟨w, fun h ↦ hzero_not_mem C (h ▸ hwC)⟩, rfl⟩
    rw [himg_eq C]
    have hpre : IsPreconnected S :=
      (⟨rfl⟩ : Topology.IsInducing
        (Subtype.val : {v : Fin 3 → ℝ // v ≠ 0} → Fin 3 → ℝ)).isPreconnected_image.mp
        (himg.symm ▸ C.val.property.convex.isPreconnected)
    have hconnS : IsConnected S := ⟨⟨⟨v, fun h ↦ hzero_not_mem C (h ▸ hvC)⟩, hvC⟩, hpre⟩
    exact hconnS.image (mk' ℝ) continuous_mk'.continuousOn
  have hmem_compl : ∀ p ∈ lineComplement 𝒜, ∃ C : FaceOfDim A 3, p ∈ projChamber C := fun p hp ↦ by
    induction p using ind with | h v hv =>
    refine ⟨⟨faceAt A v, faceDim_faceAt_three_of_ne_zero (Module.finrank_fin_fun ℝ) hcent
        fun L hL ↦ ?_⟩, v, hv, rfl, self_mem_faceOfPoint A v⟩
    rw [signVector_apply, eval_eq_of_isCentral hcent, sign_eq_zero_iff] at hL
    exact (mem_lineComplement_iff 𝒜 _).mp hp L.val L.property ((hmem_L v hv L).mpr hL)
  have hdisj_or_eq : ∀ C₁ C₂ : FaceOfDim A 3,
      projChamber C₁ = projChamber C₂ ∨ Disjoint (projChamber C₁) (projChamber C₂) := fun C₁ C₂ ↦ by
    by_cases hinter : (projChamber C₁ ∩ projChamber C₂).Nonempty
    · left; obtain ⟨_, ⟨v₁, hv₁, rfl, hv₁C⟩, ⟨v₂, hv₂, hmk, hv₂C⟩⟩ := hinter
      obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℝ v₂ v₁ hv₂ hv₁).mp hmk
      rcases lt_or_gt_of_ne (fun h : c = 0 ↦ hv₂ (by rw [← hc, h, zero_smul])) with hlt | hgt
      · have hnegC : ∀ w : Fin 3 → ℝ, w ∈ C₁.val.val ↔ -w ∈ C₂.val.val := fun w ↦ by
          have hrel : signOfFace A C₂.val = -signOfFace A C₁.val := by
            rw [signOfFace_eq_signVector hv₂C, ← hc, show c • v₁ = (-c) • (-v₁) by simp,
              signVector_smul_pos hcent (neg_pos.mpr hlt), signVector_neg hcent,
              signOfFace_eq_signVector hv₁C]
          rw [← faceOfSign_signOfFace A C₁.val, ← faceOfSign_signOfFace A C₂.val,
            mem_faceOfSign_iff, mem_faceOfSign_iff, signVector_neg hcent, hrel]
          exact ⟨fun h ↦ by rw [h], fun h ↦ neg_injective h⟩
        ext q; exact ⟨fun ⟨w, hw, heq, hwC⟩ ↦ ⟨-w, neg_ne_zero.mpr hw, (mk_neg_eq hw).trans heq,
          (hnegC w).mp hwC⟩, fun ⟨w, hw, heq, hwC⟩ ↦ ⟨-w, neg_ne_zero.mpr hw,
          (mk_neg_eq hw).trans heq, (hnegC (-w)).mpr (by simpa using hwC)⟩⟩
      · have : C₁ = C₂ := FaceOfDim.ext <| by
          rw [← faceAt_eq_of_mem hv₁C, ← faceAt_eq_of_mem hv₂C, faceAt_eq_iff, ← hc]
          exact (signVector_smul_pos hcent hgt v₁).symm
        exact this ▸ rfl
    · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hinter))
  refine ⟨hzero_not_mem, hC_sub_compl, hmem_compl, fun C p hp ↦ subset_antisymm ?_
    ((hC_conn C).isPreconnected.subset_connectedComponentIn hp (hC_sub_compl C))⟩
  have hclopen : IsClopen (Subtype.val ⁻¹' projChamber C : Set (lineComplement 𝒜)) := by
    refine ⟨?_, (hC_open C).preimage continuous_subtypeVal⟩
    rw [← isOpen_compl_iff, show (Subtype.val ⁻¹' projChamber C : Set (lineComplement 𝒜))ᶜ =
        ⋃ (D : FaceOfDim A 3) (_ : Disjoint (projChamber D) (projChamber C)),
          (Subtype.val ⁻¹' projChamber D : Set (lineComplement 𝒜)) by
      ext ⟨q, hq⟩; simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion, exists_prop]
      refine ⟨fun hnotC ↦ ?_, fun ⟨D, hDisj, hqD⟩ hqC ↦ Set.disjoint_left.mp hDisj hqD hqC⟩
      obtain ⟨D, hqD⟩ := hmem_compl q hq
      exact ⟨D, (hdisj_or_eq D C).resolve_left fun hEq ↦ hnotC (hEq ▸ hqD), hqD⟩]
    exact isOpen_iUnion fun D ↦ isOpen_iUnion fun _ ↦ (hC_open D).preimage continuous_subtypeVal
  rw [connectedComponentIn_eq_image (hC_sub_compl C hp)]
  rintro _ ⟨⟨q, hq⟩, hq_cc, rfl⟩; exact hclopen.connectedComponent_subset hp hq_cc

open HyperplaneArrangement in
private lemma isSimplicialLineArrangement_iff_central {𝒜 : Finset (Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hnp : ¬ ∃ p : ℙ ℝ (Fin 3 → ℝ), ∀ L ∈ 𝒜, p ∈ L) :
    IsSimplicialLineArrangement 𝒜 ↔
      ∀ C : FaceOfDim (projCentralArr h𝒜) 3, adjWallCount (projCentralArr h𝒜) C = 3 := by
  obtain ⟨hsimple, hess, -, -⟩ := projCentralArr_invariants h𝒜 hnp
  have hcent : IsCentral (projCentralArr h𝒜) := ((isSimpleCentral_iff _).mp hsimple).1
  obtain ⟨h0, hsub, hcov, hcc⟩ := connectedComponentIn_projChamber h𝒜 hnp
  refine ⟨fun hsimp C ↦ ?_, fun hwall p hp ↦ ?_⟩
  · obtain ⟨v, hvC⟩ := C.val.property.1; have hv0 : v ≠ 0 := fun h ↦ h0 C (h ▸ hvC)
    have hsimpC := hsimp (mk ℝ v hv0) (hsub C ⟨v, hv0, rfl, hvC⟩)
    rw [hcc C _ ⟨v, hv0, rfl, hvC⟩, isOpenProjSimplex_projChamber_iff hcent (h0 C)] at hsimpC
    exact (adjWallCount_eq_three_iff_exists_linearEquiv
      (Module.finrank_fin_fun ℝ) hsimple hess C).mpr hsimpC
  · obtain ⟨C, hpC⟩ := hcov p hp
    rw [hcc C p hpC, isOpenProjSimplex_projChamber_iff hcent (h0 C)]
    exact (adjWallCount_eq_three_iff_exists_linearEquiv
      (Module.finrank_fin_fun ℝ) hsimple hess C).mp (hwall C)

/-- **Melchior equality characterization of simplicial line arrangements**: a non-pencil finite
real projective line arrangement `𝒜` in `ℙ ℝ (Fin 3 → ℝ)` is simplicial if and only if it
attains equality in Melchior's inequality: `3 = ∑ k ∈ Finset.Icc 2 𝒜.card, (3 - k) t_k(𝒜)`. -/
theorem melchior_equality_lineArrangement_iff
    {𝒜 : Finset (Subspace ℝ (Fin 3 → ℝ))} (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hnp : ¬ ∃ p : ℙ ℝ (Fin 3 → ℝ), ∀ L ∈ 𝒜, p ∈ L) :
    IsSimplicialLineArrangement 𝒜 ↔
      (3 : ℤ) = ∑ k ∈ Finset.Icc 2 𝒜.card, (3 - (k : ℤ)) * (concurrencyCount 𝒜 k : ℤ) := by
  obtain ⟨hsimple, hess, hcount, -⟩ := projCentralArr_invariants h𝒜 hnp
  rw [isSimplicialLineArrangement_iff_central h𝒜 hnp]
  simpa only [Fintype.card_coe, hcount] using
    (HyperplaneArrangement.melchior_equality_central_iff
      (Module.finrank_fin_fun ℝ) hsimple hess).symm

/-- Natural-number form of the Melchior equality characterization: a non-pencil finite real
projective line arrangement `𝒜` is simplicial if and only if
`concurrencyCount 𝒜 2 = 3 + ∑ k ∈ Finset.Icc 4 𝒜.card, (k - 3) * concurrencyCount 𝒜 k`. -/
theorem melchior_equality_lineArrangement_nat_iff
    {𝒜 : Finset (Subspace ℝ (Fin 3 → ℝ))} (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hnp : ¬ ∃ p : ℙ ℝ (Fin 3 → ℝ), ∀ L ∈ 𝒜, p ∈ L) :
    IsSimplicialLineArrangement 𝒜 ↔
      concurrencyCount 𝒜 2 =
        3 + ∑ k ∈ Finset.Icc 4 𝒜.card, (k - 3) * concurrencyCount 𝒜 k := by
  rw [melchior_equality_lineArrangement_iff h𝒜 hnp]
  have hge2 : 2 ≤ 𝒜.card := by
    by_contra hlt; have hm := melchior_inequality_lineArrangement h𝒜 hnp
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty] at hm; omega
  rw [show Finset.Icc 2 𝒜.card = insert 2 (Finset.Icc 3 𝒜.card) from
    Finset.ext fun k ↦ by simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp)]
  have hsplit3 : ∑ k ∈ Finset.Icc 3 𝒜.card, (3 - (k : ℤ)) * (concurrencyCount 𝒜 k : ℤ) =
      - ∑ k ∈ Finset.Icc 4 𝒜.card, ((k : ℤ) - 3) * (concurrencyCount 𝒜 k : ℤ) := by
    rcases lt_or_ge 𝒜.card 3 with hlt3 | hge3
    · rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega),
        Finset.sum_empty, Finset.sum_empty, neg_zero]
    · rw [show Finset.Icc 3 𝒜.card = insert 3 (Finset.Icc 4 𝒜.card) from
        Finset.ext fun k ↦ by simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      simp only [Nat.cast_ofNat, sub_self, zero_mul, zero_add, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hcast : ((3 + ∑ k ∈ Finset.Icc 4 𝒜.card, (k - 3) * concurrencyCount 𝒜 k : ℕ) : ℤ) =
      (3 : ℤ) + ∑ k ∈ Finset.Icc 4 𝒜.card, ((k : ℤ) - 3) * (concurrencyCount 𝒜 k : ℤ) := by
    push_cast; congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Nat.cast_sub (by have := (Finset.mem_Icc.mp hk).1; omega)]; norm_num
  rw [← Int.ofNat_inj, hcast, hsplit3]; constructor <;> intro h <;> (norm_num at h ⊢; linarith)

/-- **Triple-point lower bound for simplicial projective line arrangements**: if `𝒜` is a
non-pencil simplicial line arrangement in `ℙ ℝ (Fin 3 → ℝ)` that is not a near-pencil
(`pointMultiplicity 𝒜 p < 𝒜.card - 1` for every `p`), then
`4 + ∑ k ∈ Finset.Icc 5 𝒜.card, (k - 4) * concurrencyCount 𝒜 k ≤ concurrencyCount 𝒜 3`. -/
theorem simplicial_triple_point_lower_bound
    {𝒜 : Finset (Subspace ℝ (Fin 3 → ℝ))} (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hnp : ¬ ∃ p : ℙ ℝ (Fin 3 → ℝ), ∀ L ∈ 𝒜, p ∈ L) (hsimp : IsSimplicialLineArrangement 𝒜)
    (hnnp : ∀ p : ℙ ℝ (Fin 3 → ℝ), pointMultiplicity 𝒜 p < 𝒜.card - 1) :
    4 + ∑ k ∈ Finset.Icc 5 𝒜.card, (k - 4) * concurrencyCount 𝒜 k ≤ concurrencyCount 𝒜 3 := by
  obtain ⟨hsimple, hess, hcount, hlines⟩ := projCentralArr_invariants h𝒜 hnp
  have hsimpA := (isSimplicialLineArrangement_iff_central h𝒜 hnp).mp hsimp
  have hnnpA : ∀ M ∈ HyperplaneArrangement.intersectionLines (projCentralArr h𝒜),
      HyperplaneArrangement.lineMultiplicity (projCentralArr h𝒜) M < Fintype.card 𝒜 - 1 := by
    intro M hM; obtain ⟨p, -, hm⟩ := hlines M hM; rw [hm, Fintype.card_coe]; exact hnnp p
  simpa only [Fintype.card_coe, hcount] using
    HyperplaneArrangement.simplicial_central_triple_point_lower_bound
      (Module.finrank_fin_fun ℝ) hsimple hess hsimpA hnnpA

private noncomputable def rPt (v : Fin 3 → ℝ) (i : Fin 3) (h : v i ≠ 0) : ℙ ℝ (Fin 3 → ℝ) :=
  mk ℝ v fun hv ↦ h (by rw [hv]; rfl)

private noncomputable abbrev rPt100 := rPt ![1, 0, 0] 0 one_ne_zero

private noncomputable abbrev rPt010 := rPt ![0, 1, 0] 1 one_ne_zero

private noncomputable abbrev rPt001 := rPt ![0, 0, 1] 2 one_ne_zero

private noncomputable abbrev rPt111 := rPt ![1, 1, 1] 0 one_ne_zero

private lemma fin3_eq_zero {v : Fin 3 → ℝ} (h0 : v 0 = 0) (h1 : v 1 = 0) (h2 : v 2 = 0) : v = 0 :=
  funext fun i ↦ by fin_cases i <;> assumption

private lemma rPt_ne_of_det2 {u v : Fin 3 → ℝ} {hu : u ≠ 0} {hv : v ≠ 0} (i j : Fin 3)
    (hd : u i * v j ≠ u j * v i) : mk ℝ u hu ≠ mk ℝ v hv := fun h ↦ by
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℝ u v hu hv).mp h
  have hi := congr_fun hc i; have hj := congr_fun hc j
  simp only [Pi.smul_apply, smul_eq_mul] at hi hj
  exact hd (by linear_combination -v j * hi + v i * hj)

private lemma rPt_pairwise_ne :
    rPt100 ≠ rPt010 ∧ rPt100 ≠ rPt001 ∧ rPt100 ≠ rPt111 ∧
      rPt010 ≠ rPt001 ∧ rPt010 ≠ rPt111 ∧ rPt001 ≠ rPt111 :=
  ⟨rPt_ne_of_det2 0 1 (by norm_num), rPt_ne_of_det2 0 2 (by norm_num),
   rPt_ne_of_det2 0 1 (by norm_num), rPt_ne_of_det2 1 2 (by norm_num),
   rPt_ne_of_det2 0 1 (by norm_num), rPt_ne_of_det2 0 2 (by norm_num)⟩

private lemma mem_dualLine_rPt_iff {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    (rPt100 ∈ dualLine (mk ℝ v hv) ↔ v 0 = 0) ∧ (rPt010 ∈ dualLine (mk ℝ v hv) ↔ v 1 = 0) ∧
    (rPt001 ∈ dualLine (mk ℝ v hv) ↔ v 2 = 0) ∧
    (rPt111 ∈ dualLine (mk ℝ v hv) ↔ v 0 + v 1 + v 2 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [rPt100, rPt010, rPt001, rPt111, rPt, mem_dualLine_iff, orthogonal_mk, dotProduct,
      Fin.sum_univ_three]

private lemma rPt_not_pencil {S : Finset (ℙ ℝ (Fin 3 → ℝ))}
    (h0 : rPt100 ∈ S) (h1 : rPt010 ∈ S) (h2 : rPt001 ∈ S) :
    ¬ ∃ p : ℙ ℝ (Fin 3 → ℝ), ∀ L ∈ dualLineArrangement S, p ∈ L := by
  classical rintro ⟨p, hp⟩; induction p using ind with | h v hv =>
  have hp' : ∀ a ∈ S, a ∈ dualLine (mk ℝ v hv) := fun a ha ↦ mem_dualLine_iff.mpr <|
    orthogonal_comm.mp <| mem_dualLine_iff.mp <|
      hp (dualLine a) (dualLineArrangement_def S ▸ Finset.mem_image_of_mem _ ha)
  exact hv (fin3_eq_zero ((mem_dualLine_rPt_iff hv).1.mp (hp' rPt100 h0))
    ((mem_dualLine_rPt_iff hv).2.1.mp (hp' rPt010 h1))
    ((mem_dualLine_rPt_iff hv).2.2.1.mp (hp' rPt001 h2)))

private lemma concurrencyCount_of_general_position {𝒜 : Finset (Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (h2 : 2 ≤ 𝒜.card)
    (hle : ∀ p : ℙ ℝ (Fin 3 → ℝ), pointMultiplicity 𝒜 p ≤ 2) :
    (∀ k ≥ 3, concurrencyCount 𝒜 k = 0) ∧ 2 * concurrencyCount 𝒜 2 = 𝒜.card * (𝒜.card - 1) := by
  have hk0 : ∀ k ≥ 3, concurrencyCount 𝒜 k = 0 := fun k hk ↦ by
    rw [concurrencyCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hpk; have := hle p; omega
  refine ⟨hk0, ?_⟩
  have hpair := sum_sq_sub_mul_concurrencyCount h𝒜
  rw [show Finset.Icc 2 𝒜.card = insert 2 (Finset.Icc 3 𝒜.card) from
      Finset.ext fun k ↦ by simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp),
    Finset.sum_eq_zero fun k hk ↦ by rw [hk0 k (Finset.mem_Icc.mp hk).1]; simp, add_zero] at hpair
  have hq : ((2 * concurrencyCount 𝒜 2 : ℕ) : ℚ) = ((𝒜.card * (𝒜.card - 1) : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast
    linear_combination hpair
  exact_mod_cast hq

/-- Positive witness under standard Lean axioms: the three coordinate lines in `ℙ ℝ (Fin 3 → ℝ)`
form a non-pencil simplicial line arrangement with `concurrencyCount 𝒜 2 = 3`. -/
theorem exists_isSimplicialLineArrangement_triangle :
    ∃ 𝒜 : Finset (Subspace ℝ (Fin 3 → ℝ)),
      IsProjectiveLineArrangement 𝒜 ∧ 𝒜.card = 3 ∧
        (¬ ∃ p : ℙ ℝ (Fin 3 → ℝ), ∀ L ∈ 𝒜, p ∈ L) ∧
        IsSimplicialLineArrangement 𝒜 ∧ concurrencyCount 𝒜 2 = 3 := by
  classical
  obtain ⟨h01, h02, _, h12, _, _⟩ := rPt_pairwise_ne
  let S : Finset (ℙ ℝ (Fin 3 → ℝ)) := {rPt100, rPt010, rPt001}; let 𝒜 := dualLineArrangement S
  have h𝒜 := isProjectiveLineArrangement_dualLineArrangement S
  have hcard : 𝒜.card = 3 := by
    rw [card_dualLineArrangement]; simp [S, Finset.card_insert_of_notMem, h01, h02, h12]
  have hnp := rPt_not_pencil (S := S) (by simp [S]) (by simp [S]) (by simp [S])
  obtain ⟨hk0, ht2_eq⟩ := concurrencyCount_of_general_position h𝒜
    (by change 2 ≤ 𝒜.card; omega) fun p ↦ by
      induction p using ind with | h v hv =>
      rw [pointMultiplicity_dualLineArrangement, projPointCount_def, Finset.card_eq_sum_ones,
        Finset.sum_filter, Finset.sum_insert (by simp [h01, h02]),
        Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
      simp only [mem_dualLine_rPt_iff hv]; split_ifs with k0 k1 k2
      · exact absurd (fin3_eq_zero k0 k1 k2) hv
      all_goals omega
  have ht2 : concurrencyCount 𝒜 2 = 3 := by
    change 2 * concurrencyCount 𝒜 2 = 𝒜.card * (𝒜.card - 1) at ht2_eq
    rw [hcard] at ht2_eq; omega
  refine ⟨𝒜, h𝒜, hcard, hnp, ?_, ht2⟩
  rw [melchior_equality_lineArrangement_nat_iff h𝒜 hnp, hcard,
    Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero, ht2]

/-- Negative witness under standard Lean axioms: the four general-position lines `x = 0`, `y = 0`,
`z = 0`, and `x + y + z = 0` in `ℙ ℝ (Fin 3 → ℝ)` form a non-pencil arrangement that is not
simplicial (`concurrencyCount 𝒜 2 = 6 ≠ 3`). -/
theorem exists_not_isSimplicialLineArrangement_four :
    ∃ 𝒜 : Finset (Subspace ℝ (Fin 3 → ℝ)),
      IsProjectiveLineArrangement 𝒜 ∧ 𝒜.card = 4 ∧
        (¬ ∃ p : ℙ ℝ (Fin 3 → ℝ), ∀ L ∈ 𝒜, p ∈ L) ∧
        ¬ IsSimplicialLineArrangement 𝒜 ∧ concurrencyCount 𝒜 2 = 6 := by
  classical
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := rPt_pairwise_ne
  let S : Finset (ℙ ℝ (Fin 3 → ℝ)) := {rPt100, rPt010, rPt001, rPt111}
  let 𝒜 := dualLineArrangement S; have h𝒜 := isProjectiveLineArrangement_dualLineArrangement S
  have hcard : 𝒜.card = 4 := by
    rw [card_dualLineArrangement]
    simp [S, Finset.card_insert_of_notMem, h01, h02, h03, h12, h13, h23]
  have hnp := rPt_not_pencil (S := S) (by simp [S]) (by simp [S]) (by simp [S])
  obtain ⟨hk0, ht2_eq⟩ := concurrencyCount_of_general_position h𝒜
    (by change 2 ≤ 𝒜.card; omega) fun p ↦ by
      induction p using ind with | h v hv =>
      rw [pointMultiplicity_dualLineArrangement, projPointCount_def, Finset.card_eq_sum_ones,
        Finset.sum_filter, Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
      simp only [mem_dualLine_rPt_iff hv]; split_ifs with k0 k1 k2 k3
      all_goals first | omega |
        exact absurd (fin3_eq_zero (by linarith) (by linarith) (by linarith)) hv
  have ht2 : concurrencyCount 𝒜 2 = 6 := by
    change 2 * concurrencyCount 𝒜 2 = 𝒜.card * (𝒜.card - 1) at ht2_eq
    rw [hcard] at ht2_eq; omega
  refine ⟨𝒜, h𝒜, hcard, hnp, ?_, ht2⟩
  rw [melchior_equality_lineArrangement_nat_iff h𝒜 hnp, hcard,
    (by decide : Finset.Icc 4 4 = {4}), Finset.sum_singleton, hk0 4 (by omega), ht2]; norm_num

end ProjectiveSimplicial
end Projectivization
