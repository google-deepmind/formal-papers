module

public import Mathlib.Algebra.Module.Lattice.Full
public import TauCeti.NumberTheory.NumberField.WorkedExamples.SqrtNegFive.ClassNumber

import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.PseudoBasis
import TauCeti.RingTheory.FractionalIdeal.Projective

/-!
# Lattice Determinants, Steinitz Classes, and Structure Theory over Dedekind Domains

This file develops the determinant fractional ideal `Submodule.det`, the Steinitz class
`Submodule.steinitzClass`, pseudo-bases (`Submodule.IsPseudoBasis`), and the Steinitz structure
theorems for full lattices and finitely generated modules over Dedekind domains, extending
`Mathlib.Algebra.Module.Lattice` and `TauCeti.RingTheory.DedekindDomain.PseudoBasis`.

## Main declarations

* `Submodule.IsFreeFullLattice`: full lattices that are free over the base ring.
* `Submodule.detSubmodule`, `Submodule.det`, `Submodule.IsLattice.detUnit`,
  `Submodule.steinitzClass`: lattice determinant submodule, fractional ideal, unit ideal, and
  Steinitz class in `ClassGroup R`.
* `Submodule.IsPseudoBasis`, `Submodule.IsLattice.exists_steinitz_pseudoBasis`: pseudo-basis
  theory and reduction to a single non-unit coefficient ideal.
* `Submodule.IsLattice.exists_linearEquiv_fin_prod_ideal`,
  `Submodule.IsLattice.isFreeFullLattice_iff_steinitzClass_eq_one`,
  `Module.exists_linearEquiv_fin_prod_ideal_prod_torsion`: Steinitz structure theorems for
  lattices and finitely generated modules over Dedekind domains.

## References

* Brody Lynch, *Equidistribution of realizable Steinitz classes for cyclic Kummer extensions*,
  arXiv:2506.12999 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Module
open scoped nonZeroDivisors Pointwise

namespace Submodule

section FreeFullLattice

section Basic

variable {R K V : Type*} [CommRing R] [CommRing K] [Algebra R K]
  [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V] {Λ : Submodule R V}

variable (K) (Λ) in
/-- A full `R`-lattice in `V` that is free as an `R`-module. -/
def IsFreeFullLattice : Prop := Submodule.IsFullLattice K Λ ∧ Module.Free R Λ

@[simp, grind =]
theorem isFreeFullLattice_iff :
    Λ.IsFreeFullLattice K ↔ Submodule.IsFullLattice K Λ ∧ Module.Free R Λ := Iff.rfl

theorem IsFreeFullLattice.isLattice (h : Λ.IsFreeFullLattice K) : Submodule.IsFullLattice K Λ := h.1

theorem IsFreeFullLattice.free (h : Λ.IsFreeFullLattice K) : Module.Free R Λ := h.2

theorem IsFreeFullLattice.fg (h : Λ.IsFreeFullLattice K) : Λ.FG := h.1.fg

theorem IsFreeFullLattice.span_eq_top (h : Λ.IsFreeFullLattice K) :
    Submodule.span K (Λ : Set V) = ⊤ := h.1.span_eq_top

end Basic

private lemma isLattice_map_linearEquiv {R K V W : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W]
    {Λ : Submodule R V} (h : Submodule.IsFullLattice K Λ) (e : V ≃ₗ[K] W) :
    Submodule.IsFullLattice K (Λ.map (e.toLinearMap.restrictScalars R)) where
  fg := h.fg.map _
  linearIndepOn s hs hli := by
    have hsub : e.symm '' s ⊆ (Λ : Set V) := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨v, hv, rfl⟩ := hs hw
      simpa using hv
    have hR : LinearIndepOn R id (e.symm '' s) :=
      LinearIndepOn.id_image (v := e.symm.toLinearMap.restrictScalars R)
        (hli.map' (e.symm.toLinearMap.restrictScalars R)
          (LinearMap.ker_eq_bot_of_injective e.symm.injective))
    have hK := (h.linearIndepOn (e.symm '' s) hsub hR).map' e.toLinearMap
      (LinearMap.ker_eq_bot_of_injective e.injective)
    have hK' := LinearIndepOn.id_image (v := e.toLinearMap) hK
    simpa only [Set.image_image, LinearEquiv.coe_toLinearMap, e.apply_symm_apply,
      Set.image_id'] using hK'
  span_eq_top := by
    rw [Submodule.map_coe, LinearMap.coe_restrictScalars, ← LinearMap.map_span, h.span_eq_top,
      Submodule.map_top, LinearEquiv.range]

section LinearEquivInvariance

variable {R K V W : Type*} [CommRing R] [CommRing K] [Algebra R K]
  [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W]

theorem IsFreeFullLattice.map_linearEquiv {Λ : Submodule R V} (h : Λ.IsFreeFullLattice K)
    (e : V ≃ₗ[K] W) : (Λ.map (e.toLinearMap.restrictScalars R)).IsFreeFullLattice K :=
  have := h.free
  ⟨isLattice_map_linearEquiv h.isLattice e,
    Module.Free.of_equiv ((e.restrictScalars R).submoduleMap Λ)⟩

theorem isFreeFullLattice_map_linearEquiv (e : V ≃ₗ[K] W) (Λ : Submodule R V) :
    (Λ.map (e.toLinearMap.restrictScalars R)).IsFreeFullLattice K ↔ Λ.IsFreeFullLattice K := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_linearEquiv e⟩
  have h' := h.map_linearEquiv e.symm
  rwa [← Submodule.map_comp, ← LinearMap.restrictScalars_comp, LinearEquiv.comp_coe,
    LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, LinearMap.restrictScalars_id,
    Submodule.map_id] at h'

end LinearEquivInvariance

section FractionRing

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

theorem isFreeFullLattice_span_range_basis {ι : Type*} [Finite ι] (b : Basis ι K V) :
    (Submodule.span R (Set.range b)).IsFreeFullLattice K :=
  ⟨Submodule.IsFullLattice.span_range_basis K b, Module.Free.of_basis
    (Basis.span ((LinearIndependent.iff_fractionRing R K).mpr b.linearIndependent))⟩

omit [IsFractionRing R K] in
theorem IsFreeFullLattice.finrank_eq [IsDomain R] {Λ : Submodule R V}
    (hΛ : Λ.IsFreeFullLattice K) : Module.finrank R Λ = Module.finrank K V := by
  have := hΛ.isLattice; have := hΛ.free; have := Module.Finite.iff_fg.mpr hΛ.fg
  rw [Module.finrank_eq_card_chooseBasisIndex,
    Module.finrank_eq_card_basis ((Module.Free.chooseBasis R Λ).extendOfIsFullLattice K)]

end FractionRing

end FreeFullLattice

section DeterminantSubmodule

variable {R K V : Type*} [CommRing R] [CommRing K] [Algebra R K]
  [AddCommGroup V] [Module R V] [Module K V]
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- The `R`-submodule of `K` generated by determinants `β.det v` of `ι`-tuples `v` in `Λ`. -/
noncomputable def detSubmodule (β : Basis ι K V) (Λ : Submodule R V) : Submodule R K :=
  Submodule.span R (Set.range fun v : ι → Λ ↦ β.det (fun i ↦ (v i : V)))

theorem detSubmodule_def (β : Basis ι K V) (Λ : Submodule R V) :
    Λ.detSubmodule β =
      Submodule.span R (Set.range fun v : ι → Λ ↦ β.det (fun i ↦ (v i : V))) := rfl

theorem det_mem_detSubmodule (β : Basis ι K V) {Λ : Submodule R V} {v : ι → V}
    (hv : ∀ i, v i ∈ Λ) : β.det v ∈ Λ.detSubmodule β :=
  Submodule.subset_span ⟨fun i ↦ ⟨v i, hv i⟩, rfl⟩

theorem detSubmodule_mono (β : Basis ι K V) {Λ₁ Λ₂ : Submodule R V} (h : Λ₁ ≤ Λ₂) :
    Λ₁.detSubmodule β ≤ Λ₂.detSubmodule β := by
  rw [detSubmodule_def, Submodule.span_le]
  rintro _ ⟨v, rfl⟩; exact det_mem_detSubmodule β fun i ↦ h (v i).property

theorem detSubmodule_reindex (β : Basis ι K V) (e : ι ≃ ι') (Λ : Submodule R V) :
    Λ.detSubmodule (β.reindex e) = Λ.detSubmodule β := by
  have hdet : ∀ w : ι' → V, (β.reindex e).det w = β.det (w ∘ e) := fun w ↦ by
    rw [Basis.det_apply, Basis.det_apply, ← Matrix.det_reindex_self e (β.toMatrix (w ∘ e))]
    congr 1; ext i' j'
    simp [Basis.toMatrix_apply, Basis.repr_reindex, Equiv.apply_symm_apply]
  rw [detSubmodule_def, detSubmodule_def]; congr 1; ext x; simp only [Set.mem_range, hdet]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v ∘ e, hv⟩,
    fun ⟨v, hv⟩ ↦ ⟨v ∘ e.symm, by simpa [Function.comp_def] using hv⟩⟩

theorem detSubmodule_changeBasis (β β' : Basis ι K V) (Λ : Submodule R V) :
    Λ.detSubmodule β' = (β'.det β) • Λ.detSubmodule β := by
  have hle : ∀ β₁ β₂ : Basis ι K V, Λ.detSubmodule β₂ ≤ (β₂.det β₁) • Λ.detSubmodule β₁ := by
    intro β₁ β₂; rw [detSubmodule_def, Submodule.span_le]; rintro _ ⟨v, rfl⟩; dsimp only
    rw [DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det β₁ β₂.det) (fun i ↦ (v i : V))]
    exact Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.subset_span ⟨v, rfl⟩)
  refine le_antisymm (hle β β') ?_
  calc (β'.det β) • Λ.detSubmodule β
    _ ≤ (β'.det β) • ((β.det β') • Λ.detSubmodule β') := CovariantClass.elim _ (hle β' β)
    _ = Λ.detSubmodule β' := by rw [smul_smul, β'.det_mul_det β β', β'.det_self, one_smul]

theorem detSubmodule_map [IsScalarTower R K V] (β : Basis ι K V) (f : V →ₗ[K] V)
    (Λ : Submodule R V) :
    (Λ.map (f.restrictScalars R)).detSubmodule β = (LinearMap.det f) • Λ.detSubmodule β := by
  rw [detSubmodule_def, detSubmodule_def, Submodule.smul_span]; congr 1; ext x
  simp only [Set.mem_range, Set.mem_smul_set, smul_eq_mul]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨_, ⟨v, rfl⟩, h⟩ ↦
    ⟨fun i ↦ ⟨f (v i), Submodule.mem_map_of_mem (v i).property⟩, (β.det_comp f _).trans h⟩⟩
  choose v hv hvf using fun i ↦ (w i).property
  exact ⟨β.det v, ⟨fun i ↦ ⟨v i, hv i⟩, rfl⟩,
    by rw [← hw, show (fun i ↦ (w i : V)) = f ∘ v from funext fun i ↦ (hvf i).symm, β.det_comp]⟩

theorem detSubmodule_map_linearEquiv [IsScalarTower R K V] {W : Type*} [AddCommGroup W]
    [Module R W] [Module K W] [IsScalarTower R K W] (β : Basis ι K V) (e : V ≃ₗ[K] W)
    (Λ : Submodule R V) :
    (Λ.map (e.toLinearMap.restrictScalars R)).detSubmodule (β.map e) = Λ.detSubmodule β := by
  have hdet : ∀ v : ι → V, (β.map e).det (e ∘ v) = β.det v := fun v ↦ by
    rw [Basis.det_apply, Basis.det_apply]; congr 1; ext i j; simp [Basis.toMatrix_apply]
  rw [detSubmodule_def, detSubmodule_def]; congr 1; ext x; simp only [Set.mem_range]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_,
    fun ⟨v, hv⟩ ↦ ⟨fun i ↦ ⟨e (v i), Submodule.mem_map_of_mem (v i).property⟩, (hdet _).trans hv⟩⟩
  choose v hv hve using fun i ↦ (w i).property
  exact ⟨fun i ↦ ⟨v i, hv i⟩,
    by rw [← hw, show (fun i ↦ (w i : W)) = e ∘ v from funext fun i ↦ (hve i).symm, hdet]⟩

theorem detSubmodule_smul [IsScalarTower R K V] (β : Basis ι K V) (I : Submodule R K)
    (Λ : Submodule R V) :
    (I • Λ).detSubmodule β = I ^ Fintype.card ι * Λ.detSubmodule β := by
  let P (s : Finset ι) : Submodule R K :=
    Submodule.span R {x | ∃ w : ι → V, (∀ i ∈ s, w i ∈ I • Λ) ∧ (∀ i ∉ s, w i ∈ Λ) ∧ β.det w = x}
  have hP : ∀ s : Finset ι, P s = I ^ s.card * Λ.detSubmodule β := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.card_empty, pow_zero, one_mul, detSubmodule_def]
      apply congr_arg (Submodule.span R); ext x
      exact ⟨fun ⟨w, _, hw, hdet⟩ ↦ ⟨fun i ↦ ⟨w i, hw i (Finset.notMem_empty i)⟩, hdet⟩,
        fun ⟨v, hdet⟩ ↦ ⟨fun i ↦ (v i : V), fun _ hm ↦ (Finset.notMem_empty _ hm).elim,
          fun i _ ↦ (v i).property, hdet⟩⟩
    | insert j s hj ih =>
      rw [Finset.card_insert_of_notMem hj, pow_succ', mul_assoc, ← ih]
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]; rintro _ ⟨w, hw₁, hw₂, rfl⟩; rw [← Function.update_eq_self j w]
        refine Submodule.smul_induction_on
          (p := fun u ↦ β.det (Function.update w j u) ∈ I * P s)
          (hw₁ j (Finset.mem_insert_self j s)) (fun r hr n hn ↦ ?_)
          (fun _ _ hu₁ hu₂ ↦ by rw [β.det.map_update_add]; exact Submodule.add_mem _ hu₁ hu₂)
        rw [β.det.map_update_smul, smul_eq_mul]
        refine Submodule.mul_mem_mul hr (Submodule.subset_span ⟨Function.update w j n, ?_, ?_, rfl⟩)
        · intro i hi; rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
          exact hw₁ i (Finset.mem_insert_of_mem hi)
        · intro i hi; by_cases hij : i = j
          · subst hij; simpa using hn
          · rw [Function.update_of_ne hij]
            exact hw₂ i fun his ↦ (Finset.mem_insert.mp his).elim hij hi
      · rw [Submodule.mul_le]; intro r hr y hy
        induction hy using Submodule.span_induction with
        | mem _ h =>
          rcases h with ⟨w, hw₁, hw₂, rfl⟩
          rw [show r * β.det w = β.det (Function.update w j (r • w j)) by
            rw [β.det.map_update_smul, Function.update_eq_self, smul_eq_mul]]
          refine Submodule.subset_span ⟨Function.update w j (r • w j), ?_, ?_, rfl⟩
          · intro i hi; rcases Finset.mem_insert.mp hi with rfl | hi'
            · simpa using Submodule.smul_mem_smul hr (hw₂ i hj)
            · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi' hj)]; exact hw₁ i hi'
          · intro i hi
            rw [Function.update_of_ne (by rintro rfl; exact hi (Finset.mem_insert_self _ s))]
            exact hw₂ i fun his ↦ hi (Finset.mem_insert_of_mem his)
        | zero => rw [mul_zero]; exact Submodule.zero_mem _
        | add _ _ _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
        | smul c x _ hx =>
          rw [mul_comm r, smul_mul_assoc, mul_comm x r]; exact Submodule.smul_mem _ c hx
  have huniv : P Finset.univ = (I • Λ).detSubmodule β := by
    rw [detSubmodule_def]; apply congr_arg (Submodule.span R); ext x
    exact ⟨fun ⟨w, hw, _, hdet⟩ ↦ ⟨fun i ↦ ⟨w i, hw i (Finset.mem_univ i)⟩, hdet⟩,
      fun ⟨v, hdet⟩ ↦ ⟨fun i ↦ (v i : V), fun i _ ↦ (v i).property,
        fun _ hm ↦ (hm (Finset.mem_univ _)).elim, hdet⟩⟩
  rw [← huniv, hP Finset.univ, Finset.card_univ]

theorem fg_detSubmodule [IsScalarTower R K V] (β : Basis ι K V) {Λ : Submodule R V} (hΛ : Λ.FG) :
    (Λ.detSubmodule β).FG := by
  classical
  rcases hΛ with ⟨s, hs⟩
  refine ⟨(Fintype.piFinset fun _ : ι ↦ s).image (fun g ↦ β.det g), le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]; rintro _ hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨g, hg, rfl⟩
    exact det_mem_detSubmodule β fun i ↦ hs ▸ Submodule.subset_span ((Fintype.mem_piFinset.mp hg) i)
  · rw [detSubmodule_def, Submodule.span_le]; rintro _ ⟨v, rfl⟩; dsimp only
    choose c _ hc using fun i ↦ Submodule.mem_span_finset.mp (by rw [hs]; exact (v i).property)
    let f : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) K :=
      β.det.toMultilinearMap.restrictScalars R
    rw [show β.det (fun i ↦ (v i : V)) = f (fun i ↦ ∑ y ∈ s, c i y • y) from
      congr_arg β.det (funext fun i ↦ (hc i).symm), f.map_sum_finset]
    refine Submodule.sum_mem _ fun g hg ↦ ?_
    rw [f.map_smul_univ (fun i ↦ c i (g i)) g]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ hg)))

private lemma fg_smul_of_tower [IsScalarTower R K V] {I : Submodule R K} {Λ : Submodule R V}
    (hI : I.FG) (hΛ : Λ.FG) : (I • Λ).FG := by
  classical
  rcases hI with ⟨s, rfl⟩; rcases hΛ with ⟨t, rfl⟩
  refine ⟨Finset.image₂ (· • ·) s t, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ hx; rcases Finset.mem_image₂.mp (Finset.mem_coe.mp hx) with ⟨a, ha, b, hb, rfl⟩
    exact Submodule.smul_mem_smul (Submodule.subset_span ha) (Submodule.subset_span hb)
  · rw [Submodule.smul_le]; intro a ha b hb
    induction ha using Submodule.span_induction with
    | mem x hx =>
      induction hb using Submodule.span_induction with
      | mem y hy =>
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image₂_of_mem hx hy))
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [smul_add]; exact Submodule.add_mem _ h1 h2
      | smul r _ _ h1 => rw [smul_comm]; exact Submodule.smul_mem _ r h1
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [add_smul]; exact Submodule.add_mem _ h1 h2
    | smul r _ _ h1 => rw [smul_assoc]; exact Submodule.smul_mem _ r h1

end DeterminantSubmodule

section DeterminantFractionalIdeal

private lemma fg_map_linearEquiv_iff {R K V W : Type*} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W]
    (e : V ≃ₗ[K] W) (Λ : Submodule R V) :
    (Λ.map (e.toLinearMap.restrictScalars R)).FG ↔ Λ.FG := by
  refine ⟨fun hm ↦ ?_, fun h ↦ h.map _⟩
  have h' := hm.map (e.symm.toLinearMap.restrictScalars R)
  rwa [← Submodule.map_comp, ← LinearMap.restrictScalars_comp, LinearEquiv.comp_coe,
    LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, LinearMap.restrictScalars_id,
    Submodule.map_id] at h'

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- Determinant fractional ideal of an `R`-submodule `Λ ⊆ V` relative to a `K`-basis `β`. -/
noncomputable def det (β : Basis ι K V) (Λ : Submodule R V) : FractionalIdeal R⁰ K := by
  classical
  exact if h : Λ.FG then
    ⟨Λ.detSubmodule β, FractionalIdeal.isFractional_of_fg (Λ.fg_detSubmodule β h)⟩
  else 0

theorem det_def (β : Basis ι K V) (Λ : Submodule R V) :
    Λ.det β = by
      classical
      exact if h : Λ.FG then
        ⟨Λ.detSubmodule β, FractionalIdeal.isFractional_of_fg (Λ.fg_detSubmodule β h)⟩
      else 0 := rfl

@[simp, grind =]
theorem coe_det_of_fg (β : Basis ι K V) {Λ : Submodule R V} (h : Λ.FG) :
    (Λ.det β : Submodule R K) = Λ.detSubmodule β := by
  classical simp only [det, h, ↓reduceDIte]; rfl

@[simp]
theorem det_of_not_fg (β : Basis ι K V) {Λ : Submodule R V} (h : ¬ Λ.FG) : Λ.det β = 0 := by
  classical simp only [det, h, ↓reduceDIte]

theorem det_reindex (β : Basis ι K V) (e : ι ≃ ι') (Λ : Submodule R V) :
    Λ.det (β.reindex e) = Λ.det β := by
  by_cases h : Λ.FG
  · rw [← FractionalIdeal.coeToSubmodule_inj, coe_det_of_fg _ h, coe_det_of_fg _ h,
      detSubmodule_reindex]
  · rw [det_of_not_fg _ h, det_of_not_fg _ h]

theorem det_changeBasis (β β' : Basis ι K V) (Λ : Submodule R V) :
    Λ.det β' = FractionalIdeal.spanSingleton R⁰ (β'.det β) * Λ.det β := by
  by_cases h : Λ.FG
  · rw [← FractionalIdeal.coeToSubmodule_inj, coe_det_of_fg _ h, FractionalIdeal.coeToSubmodule_mul,
      coe_det_of_fg _ h, FractionalIdeal.coeToSubmodule_spanSingleton,
        detSubmodule_changeBasis β β' Λ,
      Submodule.span_singleton_mul]
  · rw [det_of_not_fg _ h, det_of_not_fg _ h, mul_zero]

theorem det_map_linearEquiv (β : Basis ι K V) (e : V ≃ₗ[K] V) (Λ : Submodule R V) :
    (Λ.map (e.toLinearMap.restrictScalars R)).det β =
      FractionalIdeal.spanSingleton R⁰ (LinearMap.det (e : V →ₗ[K] V)) * Λ.det β := by
  by_cases h : Λ.FG
  · rw [← FractionalIdeal.coeToSubmodule_inj, coe_det_of_fg _ (h.map _),
    FractionalIdeal.coeToSubmodule_mul,
      coe_det_of_fg _ h, FractionalIdeal.coeToSubmodule_spanSingleton,
        detSubmodule_map β e.toLinearMap Λ,
      Submodule.span_singleton_mul]
  · rw [det_of_not_fg _ (mt (fg_map_linearEquiv_iff e Λ).mp h), det_of_not_fg _ h, mul_zero]

theorem det_map_equiv {W : Type*} [AddCommGroup W] [Module R W] [Module K W]
    [IsScalarTower R K W] (β : Basis ι K V) (e : V ≃ₗ[K] W) (Λ : Submodule R V) :
    (Λ.map (e.toLinearMap.restrictScalars R)).det (β.map e) = Λ.det β := by
  by_cases h : Λ.FG
  · rw [← FractionalIdeal.coeToSubmodule_inj, coe_det_of_fg _ (h.map _), coe_det_of_fg _ h,
      detSubmodule_map_linearEquiv]
  · rw [det_of_not_fg _ (mt (fg_map_linearEquiv_iff e Λ).mp h), det_of_not_fg _ h]

theorem det_smul (β : Basis ι K V) {J : FractionalIdeal R⁰ K} (hJ : (J : Submodule R K).FG)
    {Λ : Submodule R V} (hΛ : Λ.FG) :
    ((J : Submodule R K) • Λ).det β = J ^ Fintype.card ι * Λ.det β := by
  rw [← FractionalIdeal.coeToSubmodule_inj, coe_det_of_fg _ (fg_smul_of_tower hJ hΛ),
    FractionalIdeal.coeToSubmodule_mul, FractionalIdeal.coeToSubmodule_pow, coe_det_of_fg _ hΛ,
      detSubmodule_smul]

theorem IsLattice.det_ne_zero [IsDomain R] {Λ : Submodule R V} (hΛ : Submodule.IsFullLattice K Λ)
    (β : Basis ι K V) : Λ.det β ≠ 0 := by
  have hclear : ∀ x ∈ Submodule.span K (Λ : Set V), ∃ d : R⁰, (d : R) • x ∈ Λ := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem y hy => exact ⟨1, by simpa using hy⟩
    | zero => exact ⟨1, by simp⟩
    | add y z _ _ hy hz =>
      rcases hy with ⟨d₁, hd₁⟩; rcases hz with ⟨d₂, hd₂⟩
      refine ⟨d₁ * d₂, ?_⟩
      rw [Submonoid.coe_mul, smul_add, mul_smul, mul_smul, smul_comm (d₁ : R) (d₂ : R) y]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hd₁) (Submodule.smul_mem _ _ hd₂)
    | smul c y _ hy =>
      rcases hy with ⟨d₁, hd₁⟩; obtain ⟨⟨a, d₂⟩, hcd⟩ := IsLocalization.surj R⁰ c
      refine ⟨d₂ * d₁, ?_⟩
      rw [Submonoid.coe_mul, mul_comm (d₂ : R), ← smul_smul, ← algebraMap_smul K (d₂ : R),
        smul_smul, mul_comm _ c, hcd, algebraMap_smul K a y, smul_comm (d₁ : R) a y]
      exact Submodule.smul_mem _ a hd₁
  choose d hd using fun i : ι ↦ hclear (β i) (by rw [hΛ.span_eq_top]; trivial)
  have hdet_mem : β.det (fun i ↦ (d i : R) • β i) ∈ (Λ.det β : Submodule R K) := by
    rw [coe_det_of_fg β hΛ.fg]; exact det_mem_detSubmodule β hd
  have hdet_eq : β.det (fun i ↦ (d i : R) • β i) = ∏ i, algebraMap R K (d i) := by
    rw [show (fun i ↦ (d i : R) • β i) = fun i ↦ algebraMap R K (d i) • β i from
      funext fun i ↦ (algebraMap_smul K (d i : R) (β i)).symm, β.det.map_smul_univ]
    simp [β.det_self]
  intro hzero; rw [hzero, FractionalIdeal.coeToSubmodule_zero, Submodule.mem_bot,
    hdet_eq] at hdet_mem
  exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (d i).property) hdet_mem

/-- The determinant fractional ideal of a full lattice `Λ` as a unit in `(FractionalIdeal R⁰ K)ˣ`.
-/
noncomputable def IsLattice.detUnit [IsDedekindDomain R] {Λ : Submodule R V}
    (hΛ : Submodule.IsFullLattice K Λ) (β : Basis ι K V) : (FractionalIdeal R⁰ K)ˣ :=
  Units.mk0 (Λ.det β) (IsLattice.det_ne_zero hΛ β)

theorem IsLattice.detUnit_def [IsDedekindDomain R] {Λ : Submodule R V}
    (hΛ : Submodule.IsFullLattice K Λ) (β : Basis ι K V) :
    IsLattice.detUnit hΛ β = Units.mk0 (Λ.det β) (IsLattice.det_ne_zero hΛ β) := rfl

@[simp, grind =]
theorem IsLattice.coe_detUnit [IsDedekindDomain R] {Λ : Submodule R V}
    (hΛ : Submodule.IsFullLattice K Λ) (β : Basis ι K V) :
    (IsLattice.detUnit hΛ β : FractionalIdeal R⁰ K) = Λ.det β := rfl

end DeterminantFractionalIdeal

section SteinitzClass

variable {R K V : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

private lemma mk_toPrincipalIdeal (x : Kˣ) : ClassGroup.mk K (toPrincipalIdeal R K x) = 1 := by
  rw [ClassGroup.mk_eq_one_iff, coe_toPrincipalIdeal, FractionalIdeal.coeToSubmodule_spanSingleton]
  exact ⟨⟨x, rfl⟩⟩

theorem IsLattice.mk_detUnit_eq {Λ : Submodule R V} (hΛ : Submodule.IsFullLattice K Λ)
    (β : Basis ι K V) (β' : Basis ι' K V) :
    ClassGroup.mk K (IsLattice.detUnit hΛ β') = ClassGroup.mk K (IsLattice.detUnit hΛ β) := by
  let e : ι ≃ ι' := Fintype.equivOfCardEq
    ((Module.finrank_eq_card_basis β).symm.trans (Module.finrank_eq_card_basis β'))
  rw [← show IsLattice.detUnit hΛ (β.reindex e) = IsLattice.detUnit hΛ β from
    Units.ext (det_reindex β e Λ)]
  have hchange : IsLattice.detUnit hΛ β' =
      toPrincipalIdeal R K (β'.isUnit_det (β.reindex e)).unit *
        IsLattice.detUnit hΛ (β.reindex e) := by
    apply Units.ext
    simp [IsLattice.coe_detUnit, det_changeBasis (β.reindex e) β' Λ, coe_toPrincipalIdeal]
  rw [hchange, map_mul, mk_toPrincipalIdeal, one_mul]

variable (K) in
/-- Steinitz class `[det_β(Λ)] ∈ ClassGroup R` of a full `R`-lattice `Λ`. -/
noncomputable def steinitzClass [FiniteDimensional K V] (Λ : Submodule R V) : ClassGroup R := by
  classical
  exact if hΛ : Submodule.IsFullLattice K Λ then
    ClassGroup.mk K (IsLattice.detUnit hΛ (Module.finBasis K V))
  else 1

variable (K) in
theorem steinitzClass_def [FiniteDimensional K V] (Λ : Submodule R V) :
    Λ.steinitzClass K = by
      classical
      exact if hΛ : Submodule.IsFullLattice K Λ then
        ClassGroup.mk K (IsLattice.detUnit hΛ (Module.finBasis K V))
      else 1 := rfl

variable (K) in
@[simp]
theorem steinitzClass_of_not_isLattice [FiniteDimensional K V] (Λ : Submodule R V)
    (hΛ : ¬ Submodule.IsFullLattice K Λ) : Λ.steinitzClass K = 1 := by
  classical simp only [steinitzClass, hΛ, ↓reduceDIte]

theorem IsLattice.steinitzClass_eq_mk [FiniteDimensional K V] {Λ : Submodule R V}
    (hΛ : Submodule.IsFullLattice K Λ) (β : Basis ι K V) :
    Λ.steinitzClass K = ClassGroup.mk K (IsLattice.detUnit hΛ β) := by
  classical
  simp only [steinitzClass, hΛ, ↓reduceDIte]
  exact IsLattice.mk_detUnit_eq hΛ β (Module.finBasis K V)

theorem IsLattice.steinitzClass_map_linearEquiv {W : Type*} [AddCommGroup W] [Module R W]
    [Module K W] [IsScalarTower R K W] [FiniteDimensional K V] [FiniteDimensional K W]
    {Λ : Submodule R V} (hΛ : Submodule.IsFullLattice K Λ) (e : V ≃ₗ[K] W) :
    (Λ.map (e.toLinearMap.restrictScalars R)).steinitzClass K = Λ.steinitzClass K := by
  let β := Module.finBasis K V
  rw [IsLattice.steinitzClass_eq_mk (isLattice_map_linearEquiv hΛ e) (β.map e),
    IsLattice.steinitzClass_eq_mk hΛ β]
  exact congr_arg (ClassGroup.mk K) (Units.ext (det_map_equiv β e Λ))

omit [IsDedekindDomain R] in
private lemma isLattice_fractionalIdeal_smul {Λ : Submodule R V} (hΛ : Submodule.IsFullLattice K Λ)
    (J : (FractionalIdeal R⁰ K)ˣ) :
    Submodule.IsFullLattice K (((J : FractionalIdeal R⁰ K) : Submodule R K) • Λ) where
  toIsLattice := Submodule.IsLattice.of_fg K (fg_smul_of_tower (FractionalIdeal.fg_unit J) hΛ.fg)
  span_eq_top := by
    obtain ⟨c, hcJ, hc0⟩ := (Submodule.ne_bot_iff _).mp
      (FractionalIdeal.coeToSubmodule_ne_bot.mpr (Units.ne_zero J))
    have hmul : ∀ u ∈ Submodule.span K (Λ : Set V),
        c • u ∈ Submodule.span K ((((J : FractionalIdeal R⁰ K) : Submodule R K) • Λ :
          Submodule R V) : Set V) := fun u hu ↦ by
      induction hu using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span (Submodule.smul_mem_smul hcJ hy)
      | zero => rw [smul_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ hy hz => rw [smul_add]; exact Submodule.add_mem _ hy hz
      | smul a _ _ hy => rw [smul_comm]; exact Submodule.smul_mem _ a hy
    rw [eq_top_iff]; intro x _
    rw [show x = c • (c⁻¹ • x) by rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]]
    exact hmul (c⁻¹ • x) (by rw [hΛ.span_eq_top]; trivial)

theorem IsLattice.steinitzClass_smul [FiniteDimensional K V] {Λ : Submodule R V}
    (hΛ : Submodule.IsFullLattice K Λ) (J : (FractionalIdeal R⁰ K)ˣ) :
    (((J : FractionalIdeal R⁰ K) : Submodule R K) • Λ).steinitzClass K =
      ClassGroup.mk K J ^ Module.finrank K V * Λ.steinitzClass K := by
  let β := Module.finBasis K V
  rw [IsLattice.steinitzClass_eq_mk (isLattice_fractionalIdeal_smul hΛ J) β,
    IsLattice.steinitzClass_eq_mk hΛ β, ← map_pow, ← map_mul]
  exact congr_arg (ClassGroup.mk K) (Units.ext
    (by simpa [β] using det_smul β (FractionalIdeal.fg_unit J) hΛ.fg))

end SteinitzClass

section PseudoBasis

section Basic

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup V] [Module R V] [Module K V] {ι : Type*}

/-- Pseudo-basis predicate `Λ = ∑ i, I i • b i` for fractional ideals `I i` along `b`. -/
def IsPseudoBasis (b : Basis ι K V) (I : ι → Submodule R K) (Λ : Submodule R V) : Prop :=
  ∀ x : V, x ∈ Λ ↔ ∀ i : ι, b.repr x i ∈ I i

@[simp, grind =]
theorem isPseudoBasis_iff {b : Basis ι K V} {I : ι → Submodule R K} {Λ : Submodule R V} :
    IsPseudoBasis b I Λ ↔ ∀ x : V, x ∈ Λ ↔ ∀ i : ι, b.repr x i ∈ I i := Iff.rfl

theorem IsPseudoBasis.detSubmodule_eq_prod [Fintype ι] [DecidableEq ι] {b : Basis ι K V}
    {I : ι → Submodule R K} {Λ : Submodule R V} (hP : IsPseudoBasis b I Λ) :
    Λ.detSubmodule b = ∏ i : ι, I i := by
  have hspan : (∏ i : ι, I i) = Submodule.span R (∏ i : ι, (I i : Set K)) := by
    conv_lhs => enter [2, i]; rw [← Submodule.span_eq (I i)]
    exact Submodule.prod_span Finset.univ fun i ↦ (I i : Set K)
  refine le_antisymm ?_ ?_
  · rw [detSubmodule_def, Submodule.span_le]; rintro _ ⟨v, rfl⟩; dsimp only
    rw [Basis.det_apply, Matrix.det_apply']
    refine Submodule.sum_mem _ fun σ _ ↦ ?_
    have hprod : (∏ i, b.toMatrix (fun k ↦ (v k : V)) (σ i) i) ∈ ∏ i : ι, I i := by
      rw [hspan]; refine Submodule.subset_span ((Set.mem_fintype_prod _ _).mpr ?_)
      refine ⟨fun i ↦ b.repr (v (σ⁻¹ i)).val i,
        fun i ↦ (hP (v (σ⁻¹ i)).val).mp (v (σ⁻¹ i)).property i, ?_⟩
      exact (Equiv.prod_comp σ fun i ↦ b.repr (v (σ⁻¹ i)).val i).symm.trans
        (Finset.prod_congr rfl fun i _ ↦ by simp [Basis.toMatrix_apply])
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simpa [hσ] using hprod
  · rw [hspan, Submodule.span_le]; intro x hx
    rcases (Set.mem_fintype_prod _ x).mp hx with ⟨g, hg, rfl⟩
    rw [← show b.det (fun i ↦ g i • b i) = ∏ i : ι, g i by
      simpa [b.det_self] using b.det.map_smul_univ g b]
    refine det_mem_detSubmodule b fun i ↦ (hP _).mpr fun j ↦ ?_
    rw [map_smul, Basis.repr_self, Finsupp.smul_single_one, Finsupp.single_apply]
    split_ifs with h
    · subst h; exact hg j
    · exact (I j).zero_mem

theorem IsPseudoBasis.unitsSMul {b : Basis ι K V} {c : ι → Kˣ} {Λ : Submodule R V}
    (hP : IsPseudoBasis b (fun i ↦ Submodule.span R {(c i : K)}) Λ) :
    IsPseudoBasis (b.unitsSMul c) (fun _ ↦ 1) Λ := fun x ↦ (hP x).trans <| forall_congr' fun i ↦ by
  rw [Basis.repr_unitsSMul, Submodule.mem_one, Submodule.mem_span_singleton]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, by
      rw [Units.smul_def, smul_eq_mul, ← hr, Algebra.smul_def, mul_comm (algebraMap R K r),
        Units.inv_mul_cancel_left]⟩,
    fun ⟨r, hr⟩ ↦ ⟨r, by
      rw [Algebra.smul_def, hr, Units.smul_def, smul_eq_mul, mul_comm _ (c i : K),
        Units.mul_inv_cancel_left]⟩⟩

theorem IsPseudoBasis.reindex {ι' : Type*} (e : ι ≃ ι') {b : Basis ι K V}
    {I : ι → Submodule R K} {Λ : Submodule R V} (hP : IsPseudoBasis b I Λ) :
    IsPseudoBasis (b.reindex e) (I ∘ e.symm) Λ := fun x ↦ (hP x).trans
  ⟨fun h i ↦ by simpa [Basis.repr_reindex_apply] using h (e.symm i),
   fun h i ↦ by simpa [Basis.repr_reindex_apply] using h (e i)⟩

end Basic

section Tower

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V] {ι : Type*}

theorem IsPseudoBasis.det_eq_prod [Fintype ι] [DecidableEq ι] [IsFractionRing R K]
    {b : Basis ι K V} {I : ι → FractionalIdeal R⁰ K} {Λ : Submodule R V} (hΛ : Λ.FG)
    (hP : IsPseudoBasis b (fun i ↦ (I i : Submodule R K)) Λ) :
    Λ.det b = ∏ i : ι, I i := by
  apply FractionalIdeal.coeToSubmodule_injective
  have hprod : ∀ s : Finset ι,
      ((∏ i ∈ s, I i : FractionalIdeal R⁰ K) : Submodule R K) = ∏ i ∈ s, (I i : Submodule R K) :=
    fun s ↦ by classical induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, FractionalIdeal.coeToSubmodule_mul, ih]
  change (Λ.det b : Submodule R K) = ((∏ i : ι, I i : FractionalIdeal R⁰ K) : Submodule R K)
  rw [coe_det_of_fg b hΛ, hP.detSubmodule_eq_prod, hprod Finset.univ]

theorem isPseudoBasis_span_range_basis [Finite ι] (β : Basis ι K V) :
    IsPseudoBasis β (fun _ ↦ 1) (Submodule.span R (Set.range β)) := by
  cases nonempty_fintype ι; classical
  intro x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · induction hx using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨i, rfl⟩; intro j; rw [Basis.repr_self, Finsupp.single_apply]
      split_ifs
      · exact Submodule.mem_one.mpr ⟨1, map_one _⟩
      · exact Submodule.zero_mem _
    | zero => intro j; simp
    | add _ _ _ _ hx hy =>
      intro j; rw [map_add, add_apply]; exact Submodule.add_mem _ (hx j) (hy j)
    | smul r x _ hx =>
      intro j; rw [← algebraMap_smul K r x, map_smul, algebraMap_smul, smul_apply]
      exact Submodule.smul_mem _ r (hx j)
  · choose r hr using fun i ↦ Submodule.mem_one.mp (hx i)
    rw [← β.sum_repr x]
    exact Submodule.sum_mem _ fun i _ ↦ by
      rw [← hr i, algebraMap_smul]
      exact Submodule.smul_mem _ (r i) (Submodule.subset_span ⟨i, rfl⟩)

theorem IsPseudoBasis.eq_span_range_of_ones [Finite ι] {b : Basis ι K V} {Λ : Submodule R V}
    (hP : IsPseudoBasis b (fun _ ↦ 1) Λ) : Λ = Submodule.span R (Set.range b) :=
  SetLike.ext fun x ↦ by rw [hP, isPseudoBasis_span_range_basis b]

theorem IsPseudoBasis.isFreeFullLattice_of_span_singleton [Finite ι] [IsFractionRing R K]
    {b : Basis ι K V} {c : ι → Kˣ} {Λ : Submodule R V}
    (hP : IsPseudoBasis b (fun i ↦ Submodule.span R {(c i : K)}) Λ) :
    Λ.IsFreeFullLattice K := by
  rw [hP.unitsSMul.eq_span_range_of_ones]; exact isFreeFullLattice_span_range_basis (b.unitsSMul c)

@[simp]
theorem detSubmodule_span_range_basis [Fintype ι] [DecidableEq ι] (β : Basis ι K V) :
    (Submodule.span R (Set.range β)).detSubmodule β = 1 := by
  rw [(isPseudoBasis_span_range_basis β).detSubmodule_eq_prod, Finset.prod_const_one]

@[simp]
theorem det_span_range_basis [Fintype ι] [DecidableEq ι] [IsFractionRing R K] (β : Basis ι K V) :
    (Submodule.span R (Set.range β)).det β = 1 := by
  rw [← FractionalIdeal.coeToSubmodule_inj,
    coe_det_of_fg _ (Submodule.IsFullLattice.span_range_basis K β).fg,
    detSubmodule_span_range_basis, FractionalIdeal.coeToSubmodule_one]

private lemma span_range_extendOfIsLattice [IsFractionRing R K] {Λ : Submodule R V}
    [Submodule.IsFullLattice K Λ] (b : Basis ι R Λ) :
    Submodule.span R (Set.range (b.extendOfIsFullLattice K)) = Λ := by
  have hrange : Set.range (b.extendOfIsFullLattice K) = (Λ.subtype : Λ → V) '' Set.range b := by
    ext x; simp
  rw [hrange, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

@[simp]
theorem IsLattice.det_extendOfIsLattice [Fintype ι] [DecidableEq ι] [IsFractionRing R K]
    {Λ : Submodule R V} [Submodule.IsFullLattice K Λ] (b : Basis ι R Λ) :
    Λ.det (b.extendOfIsFullLattice K) = 1 := by
  rw [← congr_arg (det (b.extendOfIsFullLattice K)) (span_range_extendOfIsLattice (K := K) b),
    det_span_range_basis]

theorem IsLattice.det_eq_spanSingleton_of_basis [Fintype ι] [DecidableEq ι]
    [IsFractionRing R K] {Λ : Submodule R V} (hΛ : Submodule.IsFullLattice K Λ)
    (b : Basis ι R Λ) (β : Basis ι K V) :
    Λ.det β = FractionalIdeal.spanSingleton R⁰ (β.det (fun i ↦ (b i : V))) := by
  have := hΛ
  rw [det_changeBasis (b.extendOfIsFullLattice K) β Λ, IsLattice.det_extendOfIsLattice b, mul_one,
    show (b.extendOfIsFullLattice K : ι → V) = fun i ↦ (b i : V) from
      funext (b.extendOfIsFullLattice_apply K)]

theorem IsFreeFullLattice.isPrincipal_det [Fintype ι] [DecidableEq ι] [IsFractionRing R K]
    {Λ : Submodule R V} (hΛ : Λ.IsFreeFullLattice K) (β : Basis ι K V) :
    (Λ.det β : Submodule R K).IsPrincipal := by
  have := hΛ.isLattice; have := hΛ.free; have := Module.Finite.iff_fg.mpr hΛ.fg
  let b₀ := Module.Free.chooseBasis R Λ
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex R Λ) = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis (b₀.extendOfIsFullLattice K),
      ← Module.finrank_eq_card_basis β]
  rw [IsLattice.det_eq_spanSingleton_of_basis hΛ.isLattice
      (b₀.reindex (Fintype.equivOfCardEq hcard)) β,
    FractionalIdeal.coeToSubmodule_spanSingleton]
  exact ⟨⟨_, rfl⟩⟩

theorem IsFreeFullLattice.steinitzClass_eq_one [IsDedekindDomain R] [IsFractionRing R K]
    [FiniteDimensional K V] {Λ : Submodule R V} (hΛ : Λ.IsFreeFullLattice K) :
    Λ.steinitzClass K = 1 := by
  rw [IsLattice.steinitzClass_eq_mk hΛ.isLattice (Module.finBasis K V), ClassGroup.mk_eq_one_iff]
  exact hΛ.isPrincipal_det (Module.finBasis K V)

end Tower

end PseudoBasis

section SteinitzAndFreeCriterion

variable {R K V : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

theorem IsLattice.exists_isPseudoBasis {ι : Type*} [Fintype ι]
    {Λ : Submodule R V} (hΛ : Submodule.IsFullLattice K Λ)
    (hι : Fintype.card ι = Module.finrank K V) :
    ∃ (b : Basis ι K V) (I : ι → (FractionalIdeal R⁰ K)ˣ),
      IsPseudoBasis b (fun i ↦ (I i : Submodule R K)) Λ := by
  obtain ⟨b, J, hJ, hP⟩ := Submodule.exists_pseudoBasis (ι := ι) (K := K) Λ hΛ.fg hΛ.span_eq_top
    (by rw [Nat.card_eq_fintype_card, hι])
  refine ⟨b, fun i ↦ Units.mk0 (J i : FractionalIdeal R⁰ K)
    (FractionalIdeal.coeIdeal_ne_zero.mpr (hJ i)), fun x ↦ (hP x).trans <| forall_congr' fun i ↦ ?_⟩
  change (b.repr x i ∈ IsLocalization.coeSubmodule K (J i)) ↔
    (b.repr x i ∈ ((J i : FractionalIdeal R⁰ K) : Submodule R K))
  rw [FractionalIdeal.coeToSubmodule_coeIdeal]

private lemma exists_bezout_of_units (I₁ I₂ : (FractionalIdeal R⁰ K)ˣ) :
    ∃ p ∈ (↑I₁⁻¹ : Submodule R K), ∃ q ∈ (↑I₂⁻¹ : Submodule R K),
      ∃ r ∈ (I₂ : Submodule R K), ∃ s ∈ (I₁ : Submodule R K), p * s - q * r = 1 := by
  obtain ⟨p, hp, hp0⟩ := (Submodule.ne_bot_iff _).mp
    (FractionalIdeal.coeToSubmodule_ne_bot.mpr (Units.ne_zero I₁⁻¹))
  let a : FractionalIdeal R⁰ K := FractionalIdeal.spanSingleton R⁰ p * (I₁ : FractionalIdeal R⁰ K)
  have ha_le : a ≤ 1 := (mul_le_mul_left (FractionalIdeal.spanSingleton_le_iff_mem.mpr hp) _).trans
    (Units.inv_mul I₁).le
  have ha_ne : a ≠ 0 :=
    mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hp0) (Units.ne_zero I₁)
  obtain ⟨q, hq_eq⟩ :=
    IsDedekindDomain.exists_add_spanSingleton_mul_eq ha_le ha_ne (Units.ne_zero I₂)
  have hq : q ∈ (↑I₂⁻¹ : Submodule R K) := by
    have hle1 : FractionalIdeal.spanSingleton R⁰ q * (I₂ : FractionalIdeal R⁰ K) ≤ 1 := by
      rw [← hq_eq, ← FractionalIdeal.sup_eq_add]; exact le_sup_right
    rw [FractionalIdeal.mem_coeToSubmodule, ← FractionalIdeal.spanSingleton_le_iff_mem]
    calc FractionalIdeal.spanSingleton R⁰ q
      _ = FractionalIdeal.spanSingleton R⁰ q * (I₂ : FractionalIdeal R⁰ K) * ↑I₂⁻¹ := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      _ ≤ ↑I₂⁻¹ := by simpa using mul_le_mul_left hle1 (↑I₂⁻¹ : FractionalIdeal R⁰ K)
  rcases (FractionalIdeal.mem_add _ _ _).mp (hq_eq.symm ▸ FractionalIdeal.one_mem_one R⁰) with
    ⟨u, hu, v, hv, huv⟩
  rw [← FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul,
    FractionalIdeal.coeToSubmodule_spanSingleton,
    Submodule.mem_span_singleton_mul] at hu hv
  rcases hu with ⟨s, hs, rfl⟩; rcases hv with ⟨r', hr', rfl⟩
  exact ⟨p, hp, q, hq, -r', Submodule.neg_mem _ hr', s, hs, by linear_combination huv⟩

private def shearEquiv {F ι : Type*} [Field F] [DecidableEq ι] (i₀ j₀ : ι) (hij : i₀ ≠ j₀)
    (p q r s : F) (hdet : p * s - q * r = 1) : (ι → F) ≃ₗ[F] (ι → F) where
  toFun f k :=
    if k = i₀ then p * f i₀ + q * f j₀ else if k = j₀ then r * f i₀ + s * f j₀ else f k
  invFun g k :=
    if k = i₀ then s * g i₀ - q * g j₀ else if k = j₀ then -r * g i₀ + p * g j₀ else g k
  map_add' _ _ := by ext k; dsimp; split_ifs <;> ring
  map_smul' _ _ := by ext k; dsimp; split_ifs <;> ring
  left_inv f := by
    ext k; dsimp; by_cases h₁ : k = i₀
    · rw [h₁]; simp only [ite_true, hij.symm, ite_false]; linear_combination f i₀ * hdet
    · by_cases h₂ : k = j₀
      · rw [h₂]; simp only [ite_false, ite_true, hij.symm]; linear_combination f j₀ * hdet
      · simp [h₁, h₂]
  right_inv g := by
    ext k; dsimp; by_cases h₁ : k = i₀
    · rw [h₁]; simp only [ite_true, hij.symm, ite_false]; linear_combination g i₀ * hdet
    · by_cases h₂ : k = j₀
      · rw [h₂]; simp only [ite_false, ite_true, hij.symm]; linear_combination g j₀ * hdet
      · simp [h₁, h₂]

omit [IsScalarTower R K V] in
private lemma exists_update_one_mul {ι : Type*} [Finite ι] {b : Basis ι K V}
    {I : ι → (FractionalIdeal R⁰ K)ˣ} {Λ : Submodule R V}
    (hP : IsPseudoBasis b (fun k ↦ (I k : Submodule R K)) Λ) {i₀ j₀ : ι} (hij : i₀ ≠ j₀) :
    ∃ (b' : Basis ι K V) (I' : ι → (FractionalIdeal R⁰ K)ˣ),
      IsPseudoBasis b' (fun k ↦ (I' k : Submodule R K)) Λ ∧
      I' i₀ = 1 ∧ ∀ k, k ≠ i₀ → k ≠ j₀ → I' k = I k := by
  cases nonempty_fintype ι; classical
  have mulMem : ∀ {A B C : (FractionalIdeal R⁰ K)ˣ} {x y : K}, A * B = C →
      x ∈ (A : Submodule R K) → y ∈ (B : Submodule R K) →
      x * y ∈ (C : Submodule R K) := fun h hx hy ↦ by
    rw [← h, Units.val_mul, FractionalIdeal.coeToSubmodule_mul]; exact Submodule.mul_mem_mul hx hy
  obtain ⟨p, hp, q, hq, r, hr, s, hs, hdet⟩ := exists_bezout_of_units (I i₀) (I j₀)
  let T := shearEquiv i₀ j₀ hij p q r s hdet
  let b' : Basis ι K V :=
    Basis.ofRepr (b.equivFun.trans (T.trans (Finsupp.linearEquivFunOnFinite K K ι).symm))
  let I' : ι → (FractionalIdeal R⁰ K)ˣ :=
    fun k ↦ if k = i₀ then 1 else if k = j₀ then I i₀ * I j₀ else I k
  refine ⟨b', I', fun x ↦ ?_, by simp [I'], fun k h₁ h₂ ↦ by simp [I', h₁, h₂]⟩
  rw [hP x]; let f : ι → K := b.repr x
  have hrepr : ∀ k : ι, b'.repr x k = T f k := fun _ ↦ rfl
  simp_rw [hrepr]; constructor
  · intro hf k
    change (if k = i₀ then p * f i₀ + q * f j₀ else if k = j₀ then r * f i₀ + s * f j₀
      else f k) ∈ (I' k : Submodule R K)
    dsimp only [I']; split_ifs with h₁ h₂
    · exact Submodule.add_mem _ (mulMem (inv_mul_cancel _) hp (hf i₀))
        (mulMem (inv_mul_cancel _) hq (hf j₀))
    · exact Submodule.add_mem _ (mulMem (mul_comm _ _) hr (hf i₀)) (mulMem rfl hs (hf j₀))
    · exact hf k
  · intro hg k
    have hg_i₀ : T f i₀ ∈ ((1 : (FractionalIdeal R⁰ K)ˣ) : Submodule R K) := by
      simpa [I'] using hg i₀
    have hg_j₀ : T f j₀ ∈ ((I i₀ * I j₀ : (FractionalIdeal R⁰ K)ˣ) : Submodule R K) := by
      simpa [I', hij.symm] using hg j₀
    rw [show (b.repr x) k = T.symm (T f) k from congr_fun (T.symm_apply_apply f).symm k]
    change (if k = i₀ then s * T f i₀ - q * T f j₀ else if k = j₀ then -r * T f i₀ + p * T f j₀
      else T f k) ∈ (I k : Submodule R K)
    split_ifs with h₁ h₂
    · subst h₁; refine Submodule.sub_mem _ (mulMem (mul_one _) hs hg_i₀) (mulMem ?_ hq hg_j₀)
      rw [mul_left_comm, inv_mul_cancel, mul_one]
    · subst h₂; rw [neg_mul]
      exact Submodule.add_mem _ (Submodule.neg_mem _ (mulMem (mul_one _) hr hg_i₀))
        (mulMem (inv_mul_cancel_left _ _) hp hg_j₀)
    · simpa [I', h₁, h₂] using hg k

omit [IsScalarTower R K V] in
theorem IsPseudoBasis.exists_steinitz {ι : Type*} [Finite ι] (j₀ : ι) {b : Basis ι K V}
    {I : ι → (FractionalIdeal R⁰ K)ˣ} {Λ : Submodule R V}
    (hP : IsPseudoBasis b (fun k ↦ (I k : Submodule R K)) Λ) :
    ∃ (b' : Basis ι K V) (I' : ι → (FractionalIdeal R⁰ K)ˣ),
      IsPseudoBasis b' (fun k ↦ (I' k : Submodule R K)) Λ ∧ ∀ k ≠ j₀, I' k = 1 := by
  cases nonempty_fintype ι; classical
  have haux : ∀ s : Finset ι, j₀ ∉ s →
      ∀ {b : Basis ι K V} {I : ι → (FractionalIdeal R⁰ K)ˣ},
      IsPseudoBasis b (fun k ↦ (I k : Submodule R K)) Λ →
      (∀ k ∉ s, k ≠ j₀ → I k = 1) →
      ∃ (b' : Basis ι K V) (I' : ι → (FractionalIdeal R⁰ K)ˣ),
        IsPseudoBasis b' (fun k ↦ (I' k : Submodule R K)) Λ ∧ ∀ k ≠ j₀, I' k = 1 := by
    intro s; induction s using Finset.induction_on with
    | empty => exact fun _ b I hP hs ↦ ⟨b, I, hP, fun k hk ↦ hs k (Finset.notMem_empty k) hk⟩
    | @insert i₀ s hi₀ ih =>
      intro hj₀ b I hP hs
      obtain ⟨b₁, I₁, hP₁, hI₁_i₀, hI₁_other⟩ :=
        exists_update_one_mul hP (fun h : i₀ = j₀ ↦ hj₀ (h ▸ Finset.mem_insert_self i₀ s))
      refine ih (fun h ↦ hj₀ (Finset.mem_insert_of_mem h)) hP₁ fun k hk_s hk_j₀ ↦ ?_
      by_cases hk : k = i₀
      · exact hk ▸ hI₁_i₀
      · rw [hI₁_other k hk hk_j₀]
        exact hs k (fun h ↦ (Finset.mem_insert.mp h).elim hk hk_s) hk_j₀
  exact haux (Finset.univ.erase j₀) (Finset.notMem_erase j₀ _) hP
    fun k hk hk_ne ↦ (hk (Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ k⟩)).elim

theorem IsLattice.exists_steinitz_pseudoBasis {Λ : Submodule R V}
    (hΛ : Submodule.IsFullLattice K Λ) (hpos : 0 < Module.finrank K V) :
    ∃ (b : Basis (Fin (Module.finrank K V)) K V) (J : (FractionalIdeal R⁰ K)ˣ),
      IsPseudoBasis b (fun i ↦ if i = ⟨0, hpos⟩ then (J : Submodule R K) else 1) Λ ∧
      (J : FractionalIdeal R⁰ K) = Λ.det b := by
  let j₀ : Fin (Module.finrank K V) := ⟨0, hpos⟩
  obtain ⟨b₀, I₀, hP₀⟩ :=
    IsLattice.exists_isPseudoBasis hΛ (Fintype.card_fin (Module.finrank K V))
  obtain ⟨b, I, hP, hI_one⟩ := hP₀.exists_steinitz j₀
  have hIfun : (fun i ↦ (I i : Submodule R K)) =
      fun i ↦ if i = j₀ then (I j₀ : Submodule R K) else 1 := by
    ext i; by_cases hi : i = j₀
    · subst hi; simp
    · simp only [hi, ite_false, hI_one i hi, Units.val_one, FractionalIdeal.coeToSubmodule_one]
  refine ⟨b, I j₀, hIfun ▸ hP, FractionalIdeal.coeToSubmodule_injective ?_⟩
  dsimp only; rw [coe_det_of_fg b hΛ.fg, hP.detSubmodule_eq_prod]
  exact (Finset.prod_eq_single j₀ (fun k _ hk ↦ by
    change ((I k : FractionalIdeal R⁰ K) : Submodule R K) = 1
    rw [hI_one k hk, Units.val_one, FractionalIdeal.coeToSubmodule_one])
    (fun h ↦ (h (Finset.mem_univ _)).elim)).symm

end SteinitzAndFreeCriterion

section SteinitzEquivs

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  {n : ℕ} (hpos : 0 < n) (b : Basis (Fin n) K V) {J : (FractionalIdeal R⁰ K)ˣ} {Λ : Submodule R V}

/-- The `R`-linear isomorphism `Λ ≃ₗ[R] (Fin (n - 1) → R) × J` induced by a Steinitz pseudo-basis.
-/
noncomputable def IsPseudoBasis.equivProdOfSteinitz
    (hP : IsPseudoBasis b (fun i ↦ if i = ⟨0, hpos⟩ then (J : Submodule R K) else 1) Λ) :
    Λ ≃ₗ[R] (Fin (n - 1) → R) × (J : Submodule R K) :=
  let I : Fin n → Submodule R K := fun i ↦ if i = ⟨0, hpos⟩ then (J : Submodule R K) else 1
  let eRepr : V ≃ₗ[R] (Fin n → K) := b.equivFun.restrictScalars R
  let eΛ : Λ ≃ₗ[R] (∀ i : Fin n, I i) :=
    { toFun x i := ⟨eRepr x.val i, (hP x.val).mp x.property i⟩
      invFun f := ⟨eRepr.symm (fun i ↦ (f i).val), (hP _).mpr fun i ↦ by
        simp [show b.repr (eRepr.symm (fun j ↦ (f j).val)) i = (f i).val from
          congr_fun (eRepr.apply_symm_apply (fun j ↦ (f j).val)) i]⟩
      map_add' x y := by ext i; exact map_add (b.coord i) x.val y.val
      map_smul' r x := by
        ext i; simp only [RingHom.id_apply, Pi.smul_apply, SetLike.val_smul]
        exact (eRepr.map_smul r x.val).symm ▸ rfl
      left_inv x := Subtype.ext (eRepr.symm_apply_apply x.val)
      right_inv f := by ext i; exact congr_fun (eRepr.apply_symm_apply (fun j ↦ (f j).val)) i }
  let eqvIdx : Fin 1 ⊕ Fin (n - 1) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  let eSplit := (LinearEquiv.piCongrLeft R (fun i ↦ I i) eqvIdx).symm.trans
    (LinearEquiv.sumPiEquivProdPi R (Fin 1) (Fin (n - 1)) (fun x ↦ I (eqvIdx x)))
  let eLeft : (∀ a : Fin 1, I (eqvIdx (Sum.inl a))) ≃ₗ[R] (J : Submodule R K) :=
    (LinearEquiv.piCongrRight fun a : Fin 1 ↦ LinearEquiv.ofEq _ _ (by
      rw [Subsingleton.elim a 0]
      simp [I, show eqvIdx (Sum.inl 0) = ⟨0, hpos⟩ by ext; simp [eqvIdx]])).trans
      (LinearEquiv.funUnique (Fin 1) R (J : Submodule R K))
  let eOne : (1 : Submodule R K) ≃ₗ[R] R :=
    ((LinearEquiv.ofInjective (Algebra.linearMap R K) (IsFractionRing.injective R K)).trans
      (LinearEquiv.ofEq _ _ Submodule.one_eq_range.symm)).symm
  let eRight : (∀ i : Fin (n - 1), I (eqvIdx (Sum.inr i))) ≃ₗ[R] (Fin (n - 1) → R) :=
    LinearEquiv.piCongrRight fun i ↦ (LinearEquiv.ofEq _ _ (by
      simp [I, show eqvIdx (Sum.inr i) ≠ ⟨0, hpos⟩ from fun h ↦ by
        have := congr_arg Fin.val h; simp [eqvIdx] at this])).trans eOne
  eΛ.trans (eSplit.trans ((eLeft.prodCongr eRight).trans (LinearEquiv.prodComm R _ _)))

@[simp]
theorem IsPseudoBasis.coe_snd_equivProdOfSteinitz_apply
    (hP : IsPseudoBasis b (fun i ↦ if i = ⟨0, hpos⟩ then (J : Submodule R K) else 1) Λ) (x : Λ) :
    ((hP.equivProdOfSteinitz hpos b x).2 : K) = b.repr x.val ⟨0, hpos⟩ := rfl

@[simp]
theorem IsPseudoBasis.algebraMap_fst_equivProdOfSteinitz_apply
    (hP : IsPseudoBasis b (fun i ↦ if i = ⟨0, hpos⟩ then (J : Submodule R K) else 1) Λ)
    (x : Λ) (i : Fin (n - 1)) :
    algebraMap R K ((hP.equivProdOfSteinitz hpos b x).1 i) =
      b.repr x.val ⟨1 + i.val, by omega⟩ := by
  let eInj := LinearEquiv.ofInjective (Algebra.linearMap R K) (IsFractionRing.injective R K)
  have hmem : b.repr x.val ⟨1 + i.val, by omega⟩ ∈ LinearMap.range (Algebra.linearMap R K) := by
    rw [← Submodule.one_eq_range]
    simpa [show (⟨1 + i.val, by omega⟩ : Fin n) ≠ ⟨0, hpos⟩ from fun h0 ↦ by
      have := congr_arg Fin.val h0; simp at this] using
      (hP x.val).mp x.property ⟨1 + i.val, by omega⟩
  have h : (Algebra.linearMap R K) ((hP.equivProdOfSteinitz hpos b x).1 i) =
      (eInj (eInj.symm ⟨b.repr x.val ⟨1 + i.val, by omega⟩, hmem⟩)).val := rfl
  simpa only [Algebra.linearMap_apply, LinearEquiv.apply_symm_apply] using h

@[simp]
theorem IsPseudoBasis.repr_coe_equivProdOfSteinitz_symm_zero
    (hP : IsPseudoBasis b (fun i ↦ if i = ⟨0, hpos⟩ then (J : Submodule R K) else 1) Λ)
    (p : (Fin (n - 1) → R) × (J : Submodule R K)) :
    b.repr ((hP.equivProdOfSteinitz hpos b).symm p).val ⟨0, hpos⟩ = p.2.val := by
  rw [← hP.coe_snd_equivProdOfSteinitz_apply hpos b, LinearEquiv.apply_symm_apply]

@[simp]
theorem IsPseudoBasis.repr_coe_equivProdOfSteinitz_symm_add_one
    (hP : IsPseudoBasis b (fun i ↦ if i = ⟨0, hpos⟩ then (J : Submodule R K) else 1) Λ)
    (p : (Fin (n - 1) → R) × (J : Submodule R K)) (i : Fin (n - 1)) :
    b.repr ((hP.equivProdOfSteinitz hpos b).symm p).val ⟨1 + i.val, by omega⟩ =
      algebraMap R K (p.1 i) := by
  rw [← hP.algebraMap_fst_equivProdOfSteinitz_apply hpos b _ i, LinearEquiv.apply_symm_apply]

end SteinitzEquivs

section SteinitzAndFreeCriterion

variable {R K V : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

private noncomputable def fractionalIdealEquivNum (J : (FractionalIdeal R⁰ K)ˣ) :
    (J : Submodule R K) ≃ₗ[R] J.val.num :=
  let dK : K := algebraMap R K J.val.den
  have hdK : dK ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors J.val.den.property
  have hmul := J.val.den_mul_self_eq_num'
  have hmem_iff : ∀ x : K, x ∈ (J : FractionalIdeal R⁰ K) ↔
      ∃ a ∈ J.val.num, algebraMap R K a = dK * x := fun x ↦
    ⟨fun hx ↦ (FractionalIdeal.mem_coeIdeal R⁰).mp
        (hmul ▸ FractionalIdeal.mem_singleton_mul.mpr ⟨x, hx, rfl⟩),
     fun ⟨a, ha, hadx⟩ ↦ by
        rcases FractionalIdeal.mem_singleton_mul.mp
          (hmul.symm ▸ (FractionalIdeal.mem_coeIdeal R⁰).mpr ⟨a, ha, hadx⟩) with ⟨z, hz, hzx⟩
        exact (mul_right_inj' hdK).mp hzx ▸ hz⟩
  let g : J.val.num →ₗ[R] (J : Submodule R K) :=
    { toFun a := ⟨dK⁻¹ * algebraMap R K a.val,
        (hmem_iff _).mpr ⟨a.val, a.property, by rw [← mul_assoc, mul_inv_cancel₀ hdK, one_mul]⟩⟩
      map_add' a b := Subtype.ext (by simp [mul_add])
      map_smul' r a := Subtype.ext (by
        dsimp only [RingHom.id_apply]
        rw [SetLike.val_smul, SetLike.val_smul, smul_eq_mul, map_mul, Algebra.smul_def]; ring) }
  (LinearEquiv.ofBijective g
    ⟨fun a b h ↦ Subtype.ext <| IsFractionRing.injective R K <|
        mul_left_cancel₀ (inv_ne_zero hdK) (Subtype.ext_iff.mp h),
     fun ⟨x, hx⟩ ↦ let ⟨a, ha, hadx⟩ := (hmem_iff x).mp hx
        ⟨⟨a, ha⟩, Subtype.ext (by
          dsimp [g]; rw [hadx, ← mul_assoc, inv_mul_cancel₀ hdK, one_mul])⟩⟩).symm

theorem IsLattice.exists_linearEquiv_fin_prod_fractionalIdeal [FiniteDimensional K V]
    {Λ : Submodule R V} (hΛ : Submodule.IsFullLattice K Λ) (hpos : 0 < Module.finrank K V) :
    ∃ J : (FractionalIdeal R⁰ K)ˣ, ClassGroup.mk K J = Λ.steinitzClass K ∧
      Nonempty (Λ ≃ₗ[R] (Fin (Module.finrank K V - 1) → R) × (J : Submodule R K)) := by
  obtain ⟨b, J, hP, hJ_det⟩ := IsLattice.exists_steinitz_pseudoBasis hΛ hpos
  exact ⟨J, (congr_arg (ClassGroup.mk K) (Units.ext hJ_det)).trans
    (IsLattice.steinitzClass_eq_mk hΛ b).symm, ⟨hP.equivProdOfSteinitz hpos b⟩⟩

theorem IsLattice.exists_linearEquiv_fin_prod_ideal [FiniteDimensional K V]
    {Λ : Submodule R V} (hΛ : Submodule.IsFullLattice K Λ) (hpos : 0 < Module.finrank K V) :
    ∃ I : (Ideal R)⁰, ClassGroup.mk0 I = Λ.steinitzClass K ∧
      Nonempty (Λ ≃ₗ[R] (Fin (Module.finrank K V - 1) → R) × (I : Ideal R)) := by
  obtain ⟨J, hJ_cls, ⟨e⟩⟩ := IsLattice.exists_linearEquiv_fin_prod_fractionalIdeal hΛ hpos
  have hden0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) J.val.den.property
  have hnum_ne : J.val.num ≠ ⊥ := fun h0 ↦ by
    have hmul := J.val.den_mul_self_eq_num'
    rw [h0, FractionalIdeal.coeIdeal_bot] at hmul
    exact (mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hden0) (Units.ne_zero J))
      (by simp at hmul)
  let I : (Ideal R)⁰ := ⟨J.val.num, mem_nonZeroDivisors_of_ne_zero hnum_ne⟩
  have hcls : ClassGroup.mk0 I = ClassGroup.mk K J := by
    rw [← ClassGroup.mk_mk0 K I, ← show toPrincipalIdeal R K (Units.mk0 _ hden0) * J =
      FractionalIdeal.mk0 K I from Units.ext (by simpa [I] using J.val.den_mul_self_eq_num'),
      map_mul, mk_toPrincipalIdeal, one_mul]
  exact ⟨I, hcls.trans hJ_cls,
    ⟨e.trans ((LinearEquiv.refl R _).prodCongr (fractionalIdealEquivNum J))⟩⟩

theorem IsLattice.isFreeFullLattice_of_steinitzClass_eq_one [FiniteDimensional K V]
    {Λ : Submodule R V} (hΛ : Submodule.IsFullLattice K Λ) (hdet : Λ.steinitzClass K = 1) :
    Λ.IsFreeFullLattice K := by
  rcases Nat.eq_zero_or_pos (Module.finrank K V) with h0 | hpos
  · obtain ⟨b₀, _, hP₀⟩ :=
      IsLattice.exists_isPseudoBasis (ι := Fin (Module.finrank K V)) hΛ (by simp)
    have : IsEmpty (Fin (Module.finrank K V)) := h0 ▸ Fin.isEmpty
    let c₀ : Fin (Module.finrank K V) → Kˣ := isEmptyElim
    exact (show IsPseudoBasis b₀ (fun i ↦ Submodule.span R {(c₀ i : K)}) Λ from
      fun x ↦ (hP₀ x).trans ⟨fun _ i ↦ isEmptyElim i, fun _ i ↦ isEmptyElim i⟩
      ).isFreeFullLattice_of_span_singleton
  · obtain ⟨b, J, hP, hJ_det⟩ := IsLattice.exists_steinitz_pseudoBasis hΛ hpos
    have hJ_prin : (J : Submodule R K).IsPrincipal := by
      have hmk : ClassGroup.mk K (IsLattice.detUnit hΛ b) = 1 := by
        rw [← IsLattice.steinitzClass_eq_mk hΛ b, hdet]
      simpa [← hJ_det] using ClassGroup.mk_eq_one_iff.mp hmk
    let g : K := Submodule.IsPrincipal.generator (J : Submodule R K)
    have hg : Submodule.span R {g} = (J : Submodule R K) :=
      Submodule.IsPrincipal.span_singleton_generator (J : Submodule R K)
    have hg_ne : g ≠ 0 := fun h0 ↦ FractionalIdeal.coeToSubmodule_ne_bot.mpr (Units.ne_zero J)
      (by rw [← hg, h0, Set.singleton_zero, Submodule.span_zero])
    let c : Fin (Module.finrank K V) → Kˣ := fun i ↦ if i = ⟨0, hpos⟩ then Units.mk0 g hg_ne else 1
    have hIfun : (fun i ↦ if i = ⟨0, hpos⟩ then (J : Submodule R K) else 1) =
        fun i ↦ Submodule.span R {(c i : K)} := by
      ext i; by_cases hi : i = ⟨0, hpos⟩
      · subst hi; simp [c, hg]
      · simp [c, hi, Submodule.one_eq_span]
    exact (hIfun ▸ hP).isFreeFullLattice_of_span_singleton

/-- A full `R`-lattice over a Dedekind domain is free iff its Steinitz class is trivial. -/
theorem IsLattice.isFreeFullLattice_iff_steinitzClass_eq_one [FiniteDimensional K V]
    {Λ : Submodule R V} (hΛ : Submodule.IsFullLattice K Λ) :
    Λ.IsFreeFullLattice K ↔ Λ.steinitzClass K = 1 :=
  ⟨fun h ↦ h.steinitzClass_eq_one, IsLattice.isFreeFullLattice_of_steinitzClass_eq_one hΛ⟩

theorem IsLattice.isFreeFullLattice_iff_isPrincipal_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Λ : Submodule R V} (hΛ : Submodule.IsFullLattice K Λ) (β : Basis ι K V) :
    Λ.IsFreeFullLattice K ↔ (Λ.det β : Submodule R K).IsPrincipal := by
  have : FiniteDimensional K V := Module.Finite.of_basis β
  rw [IsLattice.isFreeFullLattice_iff_steinitzClass_eq_one hΛ, IsLattice.steinitzClass_eq_mk hΛ β,
    ClassGroup.mk_eq_one_iff]
  rfl

end SteinitzAndFreeCriterion

end Submodule

section ModuleSteinitz

open scoped TensorProduct

namespace Module

private noncomputable def tensorQuotientTorsionEquiv {R K M : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup M] [Module R M] :
    (K ⊗[R] M) ≃ₗ[K] (K ⊗[R] (M ⧸ Submodule.torsion R M)) :=
  let fwd : (K ⊗[R] M) →ₗ[K] (K ⊗[R] (M ⧸ Submodule.torsion R M)) :=
    TensorProduct.AlgebraTensorModule.lTensor K K (Submodule.mkQ (Submodule.torsion R M))
  let g : (M ⧸ Submodule.torsion R M) →ₗ[R] (K ⊗[R] M) :=
    (Submodule.torsion R M).liftQ (TensorProduct.mk R K M 1) fun m ⟨a, ha⟩ ↦ by
      have ha0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) a.property
      rw [LinearMap.mem_ker, TensorProduct.mk_apply]
      calc (1 : K) ⊗ₜ[R] m
        _ = ((a : R) • (algebraMap R K (a : R))⁻¹) ⊗ₜ[R] m := by
          rw [Algebra.smul_def, mul_comm (algebraMap R K _), inv_mul_cancel₀ ha0]
        _ = (algebraMap R K (a : R))⁻¹ ⊗ₜ[R] ((a : R) • m) := TensorProduct.smul_tmul _ _ _
        _ = 0 := by rw [show (a : R) • m = 0 from ha, TensorProduct.tmul_zero]
  let bwd : (K ⊗[R] (M ⧸ Submodule.torsion R M)) →ₗ[K] (K ⊗[R] M) :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun k := k • g
        map_add' _ _ := by ext; simp [add_smul]
        map_smul' _ _ := by ext; simp [mul_smul] }
  LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul k q =>
        rcases Submodule.Quotient.mk_surjective _ q with ⟨m, rfl⟩
        simp [fwd, bwd, g, TensorProduct.smul_tmul']
      | add _ _ hx hy => simp [map_add, hx, hy])
    (LinearMap.ext fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul k m => simp [fwd, bwd, g, TensorProduct.smul_tmul']
      | add _ _ hx hy => simp [map_add, hx, hy])

private lemma isLattice_range_tensorProduct_mk (R K Q : Type*) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup Q] [Module R Q]
    [Module.Finite R Q] :
    Submodule.IsFullLattice K (LinearMap.range (TensorProduct.mk R K Q 1)) where
  toIsLattice := Submodule.IsLattice.of_fg K
    (by rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top (R := R) (M := Q)).map _)
  span_eq_top := by
    rw [eq_top_iff]; rintro z -
    induction z using TensorProduct.inductionOn with
    | tmul k q =>
      rw [← mul_one k, ← smul_eq_mul, ← TensorProduct.smul_tmul']
      exact Submodule.smul_mem _ k (Submodule.subset_span ⟨q, rfl⟩)
    | add _ _ hx hy => exact Submodule.add_mem _ hx hy

private lemma injective_tensorProduct_mk (R K Q : Type*) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup Q] [Module R Q]
    [Module.IsTorsionFree R Q] :
    Function.Injective (TensorProduct.mk R K Q 1) := by
  rw [IsLocalizedModule.injective_iff_isRegular R⁰ (TensorProduct.mk R K Q 1)]
  exact fun c _ _ hxy ↦ smul_right_injective Q (mem_nonZeroDivisors_iff_ne_zero.mp c.property) hxy

theorem exists_linearEquiv_fin_prod_ideal_of_isTorsionFree {R K Q : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup Q]
    [Module R Q] [Module.Finite R Q] [Module.IsTorsionFree R Q] {r : ℕ}
    (hr : Module.finrank K (K ⊗[R] Q) = r + 1) :
    ∃ I : Ideal R, I ≠ ⊥ ∧ Nonempty (Q ≃ₗ[R] (Fin r → R) × I) := by
  let f : Q →ₗ[R] (K ⊗[R] Q) := TensorProduct.mk R K Q 1
  have hΛ := isLattice_range_tensorProduct_mk R K Q
  have : FiniteDimensional K (K ⊗[R] Q) := by
    obtain ⟨s, hs⟩ := hΛ.fg
    exact Module.finite_def.mpr ⟨s, by rw [← Submodule.span_span_of_tower R K, hs, hΛ.span_eq_top]⟩
  obtain ⟨I, -, ⟨eΛ⟩⟩ :=
    Submodule.IsLattice.exists_linearEquiv_fin_prod_ideal hΛ (by rw [hr]; exact Nat.succ_pos r)
  have hsub : Module.finrank K (K ⊗[R] Q) - 1 = r := by omega
  exact ⟨I.val, mem_nonZeroDivisors_iff_ne_zero.mp I.property,
    ⟨(LinearEquiv.ofInjective f (injective_tensorProduct_mk R K Q)).trans
      (eΛ.trans ((LinearEquiv.funCongrLeft R R (finCongr hsub.symm)).prodCongr
        (LinearEquiv.refl R _)))⟩⟩

theorem projective_of_finite_of_isTorsionFree (R : Type*) {Q : Type*} [CommRing R]
    [IsDedekindDomain R] [AddCommGroup Q] [Module R Q] [Module.Finite R Q]
    [Module.IsTorsionFree R Q] : Module.Projective R Q := by
  let K := FractionRing R
  let f : Q →ₗ[R] (K ⊗[R] Q) := TensorProduct.mk R K Q 1
  have hinj := injective_tensorProduct_mk R K Q
  have hΛ := isLattice_range_tensorProduct_mk R K Q
  have : FiniteDimensional K (K ⊗[R] Q) := by
    obtain ⟨s, hs⟩ := hΛ.fg
    exact Module.finite_def.mpr ⟨s, by rw [← Submodule.span_span_of_tower R K, hs, hΛ.span_eq_top]⟩
  rcases Nat.eq_zero_or_pos (Module.finrank K (K ⊗[R] Q)) with h0 | hpos
  · have : Subsingleton (K ⊗[R] Q) := Module.finrank_zero_iff.mp h0
    have : Subsingleton Q := ⟨fun x y ↦ hinj (Subsingleton.elim (f x) (f y))⟩
    exact Module.Projective.of_free
  · obtain ⟨I, -, ⟨eΛ⟩⟩ := Submodule.IsLattice.exists_linearEquiv_fin_prod_ideal hΛ hpos
    have : Module.Projective R (I : Ideal R) := Ideal.projective (I : Ideal R)
    exact Module.Projective.of_equiv' ((LinearEquiv.ofInjective f hinj).trans eΛ).symm

theorem projective_quotient_torsion (R M : Type*) [CommRing R] [IsDedekindDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.Projective R (M ⧸ Submodule.torsion R M) :=
  projective_of_finite_of_isTorsionFree R

theorem equiv_torsion_prod_quotient (R M : Type*) [CommRing R] [IsDedekindDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Nonempty (M ≃ₗ[R] Submodule.torsion R M × (M ⧸ Submodule.torsion R M)) := by
  have := projective_quotient_torsion R M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (Submodule.mkQ (Submodule.torsion R M))
    LinearMap.id (Submodule.mkQ_surjective _)
  refine ⟨{
    toFun m :=
      (⟨m - s ((Submodule.torsion R M).mkQ m), by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub,
          ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]⟩,
       (Submodule.torsion R M).mkQ m)
    invFun p := p.1.val + s p.2
    map_add' _ _ := by ext <;> simp [sub_eq_add_neg]; abel
    map_smul' r m := by ext <;> simp [smul_sub]
    left_inv m := by simp
    right_inv p := by
      have hp : (Submodule.torsion R M).mkQ p.1.val = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr p.1.property
      have hs2 : (Submodule.torsion R M).mkQ (s p.2) = p.2 := LinearMap.congr_fun hs p.2
      ext <;> simp [map_add, hp, hs2] }⟩

theorem exists_torsion_compl (R M : Type*) [CommRing R] [IsDedekindDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ P : Submodule R M, Module.Finite R P ∧ Module.IsTorsionFree R P ∧ Module.Projective R P ∧
      Submodule.torsion R M ⊓ P = ⊥ ∧ Submodule.torsion R M ⊔ P = ⊤ ∧
      Nonempty (M ≃ₗ[R] Submodule.torsion R M × P) := by
  have := projective_quotient_torsion R M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (Submodule.mkQ (Submodule.torsion R M))
    LinearMap.id (Submodule.mkQ_surjective _)
  let P := LinearMap.range s
  let ePQ : (M ⧸ Submodule.torsion R M) ≃ₗ[R] P :=
    LinearEquiv.ofInjective s (Function.RightInverse.injective (LinearMap.congr_fun hs))
  have hinf : Submodule.torsion R M ⊓ P = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hxT, q, rfl⟩
    have hq := LinearMap.congr_fun hs q
    rw [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr hxT] at hq
    simp [← hq]
  have hsup : Submodule.torsion R M ⊔ P = ⊤ := by
    rw [eq_top_iff]; rintro m -
    have hm : m - s ((Submodule.torsion R M).mkQ m) ∈ Submodule.torsion R M := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub,
        ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]
    rw [show m = (m - s ((Submodule.torsion R M).mkQ m)) +
        s ((Submodule.torsion R M).mkQ m) by abel]
    exact Submodule.add_mem_sup hm ⟨_, rfl⟩
  obtain ⟨e⟩ := equiv_torsion_prod_quotient R M
  exact ⟨P, Module.Finite.equiv ePQ,
    Function.Injective.moduleIsTorsionFree ePQ.symm ePQ.symm.injective
      (fun r p ↦ ePQ.symm.map_smul r p),
    Module.Projective.of_equiv' ePQ, hinf, hsup, ⟨e.trans ((LinearEquiv.refl R _).prodCongr ePQ)⟩⟩

/-- Steinitz structure theorem for a finitely generated module over a Dedekind domain. -/
theorem exists_linearEquiv_fin_prod_ideal_prod_torsion {R K M : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup M]
    [Module R M] [Module.Finite R M] {r : ℕ}
    (hr : Module.finrank K (K ⊗[R] M) = r + 1) :
    ∃ I : Ideal R, I ≠ ⊥ ∧ Nonempty (M ≃ₗ[R] (Fin r → R) × I × Submodule.torsion R M) := by
  have hrQ : Module.finrank K (K ⊗[R] (M ⧸ Submodule.torsion R M)) = r + 1 := by
    rw [← (tensorQuotientTorsionEquiv (R := R) (K := K) (M := M)).finrank_eq, hr]
  obtain ⟨I, hI, ⟨eQ⟩⟩ := exists_linearEquiv_fin_prod_ideal_of_isTorsionFree (R := R) hrQ
  obtain ⟨eT⟩ := equiv_torsion_prod_quotient R M
  exact ⟨I, hI, ⟨eT.trans ((LinearEquiv.prodComm R _ _).trans
    ((eQ.prodCongr (LinearEquiv.refl R _)).trans (LinearEquiv.prodAssoc R _ _ _)))⟩⟩

end Module

end ModuleSteinitz

section Witnesses

open scoped NumberField

theorem Submodule.isFreeFullLattice_stdIntLattice (n : ℕ) [NeZero n] :
    let β := Pi.basisFun ℚ (Fin n)
    let Λ := Submodule.span ℤ (Set.range β)
    Nontrivial Λ ∧ Λ.IsFreeFullLattice ℚ ∧ Λ.det β = 1 ∧ Λ.steinitzClass ℚ = 1 ∧
      Module.finrank ℤ Λ = n := by
  intro β Λ
  have hfree : Λ.IsFreeFullLattice ℚ := Submodule.isFreeFullLattice_span_range_basis β
  have hnt : Nontrivial Λ :=
    ⟨⟨0, ⟨β ⟨0, NeZero.pos n⟩, Submodule.subset_span ⟨⟨0, NeZero.pos n⟩, rfl⟩⟩, fun h ↦ by
      have hval := congr_fun (congr_arg Subtype.val h) ⟨0, NeZero.pos n⟩; simp [β] at hval⟩⟩
  exact ⟨hnt, hfree, Submodule.det_span_range_basis β, hfree.steinitzClass_eq_one,
    by rw [hfree.finrank_eq, Module.finrank_eq_card_basis β, Fintype.card_fin]⟩

theorem Submodule.not_isLattice_top_int_rat :
    Nontrivial (⊤ : Submodule ℤ ℚ) ∧
      ¬ Submodule.IsFullLattice ℚ (⊤ : Submodule ℤ ℚ) ∧
      (⊤ : Submodule ℤ ℚ).det (Basis.singleton Unit ℚ) = 0 := by
  have hnot_fg : ¬ (⊤ : Submodule ℤ ℚ).FG := by
    rintro ⟨s, hs⟩
    let d : ℕ := ∏ x ∈ s, x.den
    have hd_pos : 0 < d := Finset.prod_pos fun x _ ↦ x.den_pos
    have hden_dvd : ∀ q ∈ Submodule.span ℤ (s : Set ℚ), (q * d).den = 1 := fun q hq ↦ by
      induction hq using Submodule.span_induction with
      | mem x hx =>
        rcases Finset.dvd_prod_of_mem (fun y ↦ y.den) hx with ⟨k, hk⟩
        have hqx : x * (d : ℚ) = ((x.num * (k : ℤ) : ℤ) : ℚ) := by
          dsimp only [d]; rw [hk, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]
          push_cast; rfl
        rw [hqx, Rat.den_intCast]
      | zero => simp
      | add _ _ _ _ hx hy =>
        rw [add_mul]
        exact Nat.eq_one_of_dvd_one ((Rat.add_den_dvd _ _).trans (by rw [hx, hy, one_mul]))
      | smul _ _ _ hx =>
        rw [zsmul_eq_mul, mul_assoc]
        exact Nat.eq_one_of_dvd_one
          ((Rat.mul_den_dvd _ _).trans (by rw [Rat.den_intCast, hx, one_mul]))
    have hbad := hden_dvd (((2 * d : ℕ) : ℚ)⁻¹) (by rw [hs]; trivial)
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    rw [show ((2 * d : ℕ) : ℚ)⁻¹ * (d : ℚ) = (2 : ℚ)⁻¹ by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_inv, mul_assoc, inv_mul_cancel₀ hd0, mul_one]] at hbad
    norm_num at hbad
  exact ⟨⟨⟨0, ⟨1, trivial⟩, fun h ↦ zero_ne_one (Subtype.ext_iff.mp h)⟩⟩,
    fun h ↦ hnot_fg h.fg, Submodule.det_of_not_fg _ hnot_fg⟩

theorem NumberField.not_isFreeFullLattice_prime_two_sqrtNegFive :
    let K := QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0
    let hsq : Squarefree (-5 : ℤ) :=
      (Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_five)).squarefree
    let e := QuadraticAlgebra.ringOfIntegersEquiv hsq (by decide)
    let 𝔭₀ : Ideal (QuadraticAlgebra ℤ (-5) 0) := Ideal.span {2, QuadraticAlgebra.omega - 1}
    let 𝔭 : Ideal (𝓞 K) := 𝔭₀.map e.symm.toRingHom
    let Λ : Submodule (𝓞 K) K := (𝔭 : FractionalIdeal (𝓞 K)⁰ K)
    Nontrivial Λ ∧ Submodule.IsFullLattice K Λ ∧ Λ.steinitzClass K ≠ 1 ∧
      ¬ Λ.IsFreeFullLattice K := by
  intro K hsq e 𝔭₀ 𝔭 Λ
  have h2_mem : (2 : 𝓞 K) ∈ 𝔭 := by
    have h := Ideal.mem_map_of_mem e.symm.toRingHom
      (Ideal.subset_span (by simp) : (2 : QuadraticAlgebra ℤ (-5) 0) ∈ 𝔭₀)
    rwa [show e.symm.toRingHom 2 = (2 : 𝓞 K) from map_ofNat e.symm.toRingHom 2] at h
  have h𝔭_ne : 𝔭 ≠ ⊥ := fun h ↦ two_ne_zero (Ideal.mem_bot.mp (h ▸ h2_mem))
  have hJ_ne : (𝔭 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr h𝔭_ne
  obtain ⟨x, hx, hx0⟩ :=
    (Submodule.ne_bot_iff Λ).mp (FractionalIdeal.coeToSubmodule_ne_bot.mpr hJ_ne)
  have hlat : Submodule.IsFullLattice K Λ :=
    { toIsLattice := Submodule.IsLattice.of_fg K
        (FractionalIdeal.fg_unit (Units.mk0 (𝔭 : FractionalIdeal (𝓞 K)⁰ K) hJ_ne))
      span_eq_top := eq_top_iff.mpr fun y _ ↦ by
        rw [show y = (y * x⁻¹) • x by rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx0, mul_one]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span hx) }
  let β : Basis Unit K K := Basis.singleton Unit K
  have hP : Submodule.IsPseudoBasis β (fun _ ↦ Λ) Λ := fun x ↦ by simp [β, Basis.singleton_repr]
  have hdet : Λ.det β = (𝔭 : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [hP.det_eq_prod hlat.fg, Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton]
  have hcls_ne : Λ.steinitzClass K ≠ 1 := by
    intro h1
    have hI0 : 𝔭 ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero h𝔭_ne
    have hmk : ClassGroup.mk K (Submodule.IsLattice.detUnit hlat β) = ClassGroup.mk0 ⟨𝔭, hI0⟩ := by
      rw [← ClassGroup.mk_mk0 K ⟨𝔭, hI0⟩]
      exact congr_arg (ClassGroup.mk K) (Units.ext hdet)
    rw [Submodule.IsLattice.steinitzClass_eq_mk hlat β, hmk, ClassGroup.mk0_eq_one_iff] at h1
    have hprin₀ := h1.map_ringHom e.toRingHom
    have hmap_eq : 𝔭.map e.toRingHom = 𝔭₀ := by
      dsimp only [𝔭]; rw [Ideal.map_map]
      rw [show e.toRingHom.comp e.symm.toRingHom = RingHom.id _ from
        RingHom.ext fun z ↦ e.apply_symm_apply z, Ideal.map_id]
    rw [hmap_eq] at hprin₀
    exact TauCeti.NumberField.SqrtNegFive.not_isPrincipal_span_two_omega_sub_one
      (by simpa [𝔭₀] using hprin₀)
  exact ⟨⟨⟨0, ⟨x, hx⟩, fun h ↦ hx0 (Subtype.ext_iff.mp h).symm⟩⟩, hlat, hcls_ne,
    mt Submodule.IsFreeFullLattice.steinitzClass_eq_one hcls_ne⟩

theorem Module.exists_steinitz_int_prod_zmod_two :
    Nontrivial (Submodule.torsion ℤ (ℤ × ZMod 2)) ∧
      ∃ I : Ideal ℤ, I ≠ ⊥ ∧
        Nonempty ((ℤ × ZMod 2) ≃ₗ[ℤ] (Fin 0 → ℤ) × I × Submodule.torsion ℤ (ℤ × ZMod 2)) := by
  open scoped TensorProduct in
  have hnt : Nontrivial (Submodule.torsion ℤ (ℤ × ZMod 2)) :=
    ⟨⟨0, ⟨(0, 1), ⟨⟨2, mem_nonZeroDivisors_of_ne_zero (by decide)⟩, by ext <;> decide⟩⟩,
      fun h ↦ zero_ne_one (congr_arg (fun z : Submodule.torsion ℤ (ℤ × ZMod 2) ↦ z.val.2) h)⟩⟩
  open scoped TensorProduct in
  have hr : Module.finrank ℚ (ℚ ⊗[ℤ] (ℤ × ZMod 2)) = 0 + 1 := by
    have hsub : Subsingleton (ℚ ⊗[ℤ] ZMod 2) := ⟨fun x y ↦ by
      suffices ∀ z : ℚ ⊗[ℤ] ZMod 2, z = 0 by rw [this x, this y]
      intro z; induction z using TensorProduct.inductionOn with
      | tmul q a =>
        have h2a : (2 : ℤ) • a = 0 := by fin_cases a <;> decide
        calc q ⊗ₜ[ℤ] a
          _ = ((2 : ℤ) • (q / 2)) ⊗ₜ[ℤ] a := by congr 1; push_cast [zsmul_eq_mul]; ring
          _ = (q / 2) ⊗ₜ[ℤ] ((2 : ℤ) • a) := TensorProduct.smul_tmul _ _ _
          _ = 0 := by rw [h2a, TensorProduct.tmul_zero]
      | add _ _ hx hy => rw [hx, hy, add_zero]⟩
    rw [(TensorProduct.prodRight ℤ ℚ ℚ ℤ (ZMod 2)).finrank_eq, Module.finrank_prod,
      (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).finrank_eq,
      Module.finrank_self, Module.finrank_zero_of_subsingleton, add_zero, zero_add]
  exact ⟨hnt, Module.exists_linearEquiv_fin_prod_ideal_prod_torsion (K := ℚ) hr⟩

end Witnesses
