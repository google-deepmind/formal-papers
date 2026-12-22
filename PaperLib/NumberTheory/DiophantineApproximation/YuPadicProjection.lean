/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicSlice

import Mathlib.LinearAlgebra.FreeModule.PID
import PaperLib.LinearAlgebra.IntegralLattice.KorkineZolotarev
import PaperLib.LinearAlgebra.IntegralLattice.SublatticeProjection
import PaperLib.NumberTheory.GeometryOfNumbers.OrthogonalityDefect

/-!
# Orthogonal Lattice Projection and Korkine–Zolotarev Projection Bases

Specialization of `PaperLib.ZLattice.exists_primitive_short_vector`,
`PaperLib.ZLattice.exists_orth_proj_lattice`, and
`PaperLib.ZLattice.exists_korkineZolotarev_basis` to weighted embeddings
`weightedEmbed h : (Fin n → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin n)` of integer sublattices
`Λ ≤ Fin n → ℤ`, proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.NumberField.YuPadic.exists_primitive_short_vector`: Minkowski's first theorem with
  primitive vector extraction in `EuclideanSpace ℝ (Fin m)`.
* `PaperLib.NumberField.YuPadic.exists_orth_proj_lattice`: orthogonal projection of `Λ₀` onto
  `(latSpan h Λ₁)ᗮ` is a `ℤ`-lattice of covolume `latCovolume h Λ₀ / latCovolume h Λ₁`.
* `PaperLib.NumberField.YuPadic.exists_kz_basis_of_optimal_sublattice`: Korkine–Zolotarev
  complementary basis for a saturated sublattice `Λ₁ ≤ Λ₀`, assuming an optimal-sublattice
  parameter `A > 0` satisfying
  `A ^ (finrank ℤ Λ₀ - finrank ℤ K) * latCovolume h Λ₀ ≤ latCovolume h K` for every
  intermediate `Λ₁ ≤ K ≤ Λ₀`; yields `V_N ≤ V_{Λ₁} * (r' / A) ^ I.card` for every intermediate
  span `N = Λ₁ ⊔ span {v_i : i ∈ I}`, where `V_N := latCovolume h N` and
  `V_{Λ₁} := latCovolume h Λ₁`.
-/

public section

open BigOperators MeasureTheory Metric Set
open scoped Matrix

namespace PaperLib.NumberField.YuPadic

open _root_.NumberField.YuPadic

section WeightedBridge

private noncomputable def embedSub {n : ℕ} (h : Fin n → ℝ) (Λ : Submodule ℤ (Fin n → ℤ)) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Λ.map (weightedEmbed h)

private theorem discreteTopology_embedSub {n : ℕ} {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) : DiscreteTopology (embedSub h Λ) := by
  by_cases hn : n = 0
  · subst hn; exact inferInstance
  · let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ weightedEmbed h (Pi.single i 1)
    have hpi : (fun i : Fin n ↦ Pi.single i (1 : ℤ)) = ⇑(Pi.basisFun ℤ (Fin n)) :=
      funext fun i ↦ (Pi.basisFun_apply ℤ (Fin n) i).symm
    have hli : LinearIndependent ℝ e :=
      linearIndependent_weightedEmbed hh
        (hpi ▸ (Pi.basisFun ℤ (Fin n)).linearIndependent)
    let bR : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
      basisOfLinearIndependentOfCardEqFinrank hli
        (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
    have htop : embedSub h ⊤ = Submodule.span ℤ (Set.range bR) := by
      ext z
      constructor
      · rintro ⟨x, -, rfl⟩
        have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℤ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hx, map_sum]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [map_zsmul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simp [bR, e]⟩)
      · intro hz
        refine Submodule.span_induction
          (fun _ ⟨i, hi⟩ ↦ ⟨Pi.single i 1, Submodule.mem_top, by simpa [bR, e] using hi⟩)
          ⟨0, Submodule.mem_top, map_zero _⟩
          (fun _ _ _ _ ⟨x₁, _, h₁⟩ ⟨x₂, _, h₂⟩ ↦
            ⟨x₁ + x₂, Submodule.mem_top, by rw [map_add, h₁, h₂]⟩)
          (fun c _ _ ⟨x, _, hx⟩ ↦ ⟨c • x, Submodule.mem_top, by rw [map_zsmul, hx]⟩) hz
    have : DiscreteTopology (embedSub h ⊤) := by rw [htop]; exact inferInstance
    have hle : embedSub h Λ ≤ embedSub h ⊤ := Submodule.map_mono le_top
    exact DiscreteTopology.of_continuous_injective
      (continuous_inclusion hle) (Set.inclusion_injective hle)

private noncomputable def embedEquiv {n : ℕ} {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) : Λ ≃ₗ[ℤ] embedSub h Λ :=
  let φ : Λ →ₗ[ℤ] EuclideanSpace ℝ (Fin n) := (weightedEmbed h).comp Λ.subtype
  have hφ_inj : Function.Injective φ := (weightedEmbed_injective hh).comp Subtype.val_injective
  have hrange : LinearMap.range φ = embedSub h Λ := by
    ext z
    simp only [LinearMap.mem_range, embedSub, Submodule.mem_map]
    exact ⟨fun ⟨⟨x, hx⟩, hxz⟩ ↦ ⟨x, hx, hxz⟩, fun ⟨x, hx, hxz⟩ ↦ ⟨⟨x, hx⟩, hxz⟩⟩
  (LinearEquiv.ofInjective φ hφ_inj).trans (LinearEquiv.ofEq _ _ hrange)

private theorem finrank_embedSub {n : ℕ} {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) :
    Module.finrank ℤ (embedSub h Λ) = Module.finrank ℤ Λ :=
  (embedEquiv hh Λ).symm.finrank_eq

private theorem span_embedSub {n : ℕ} {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) :
    Submodule.span ℝ (embedSub h Λ : Set (EuclideanSpace ℝ (Fin n))) = latSpan h Λ := by
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨x, hx, hx'⟩ ↦
      hx' ▸ mem_latSpan_of_mem hx) ?_
  let b := (Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) Λ).2
  rw [← latSpan_eq_span_basis hh Λ b]
  exact Submodule.span_mono (Set.range_subset_iff.mpr fun i ↦
    Submodule.mem_map_of_mem (b i).property)

private theorem sublatticeCovolume_embedSub {n : ℕ} {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) [DiscreteTopology (embedSub h Λ)] :
    PaperLib.ZLattice.sublatticeCovolume (embedSub h Λ) = latCovolume h Λ := by
  let b := (Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) Λ).2
  let b' := b.map (embedEquiv hh Λ)
  have hcoe : (fun i ↦ (b' i : EuclideanSpace ℝ (Fin n))) =
      fun i ↦ weightedEmbed h (b i : Fin n → ℤ) := by
    ext i j; rfl
  have hsq : PaperLib.ZLattice.sublatticeCovolume (embedSub h Λ) ^ 2 = latCovolume h Λ ^ 2 := by
    rw [PaperLib.ZLattice.sublatticeCovolume_sq_eq_det_gram (embedSub h Λ) b', hcoe,
      latCovolume_sq_eq_det_gram hh Λ b]
  nlinarith [PaperLib.ZLattice.sublatticeCovolume_pos (embedSub h Λ), latCovolume_pos hh Λ]

private theorem isSaturated_comap_embedSub {n : ℕ} {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    {Λ₀ Λ₁ : Submodule ℤ (Fin n → ℤ)}
    (hsat : ∀ x ∈ Λ₀, ∀ m : ℤ, m ≠ 0 → m • x ∈ Λ₁ → x ∈ Λ₁) :
    ((embedSub h Λ₁).comap (embedSub h Λ₀).subtype).IsSaturated := by
  rw [Submodule.isSaturated_iff_forall_ne_zero]
  intro c hc ⟨y, hy⟩ hcy
  rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
  rcases Submodule.mem_map.mp hcy with ⟨z, hz, hzx⟩
  change weightedEmbed h z = c • weightedEmbed h x at hzx
  rw [← map_zsmul] at hzx
  have hcx : c • x ∈ Λ₁ := (weightedEmbed_injective hh hzx) ▸ hz
  exact Submodule.mem_map_of_mem (hsat x hx c hc hcx)

end WeightedBridge

section KZProjectionBasis

/-- **Minkowski's first theorem** with primitive extraction in `EuclideanSpace ℝ (Fin m)`:
every full-rank `ℤ`-lattice `L` contains a primitive nonzero vector `v` with
`‖v‖ ≤ √m * (covolume L) ^ (1 / m)`. -/
theorem exists_primitive_short_vector {m : ℕ} (hm : 0 < m)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m)))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ v ∈ L, v ≠ 0 ∧
      (∀ (x : EuclideanSpace ℝ (Fin m)) (c : ℤ), x ∈ L → c • x = v → IsUnit c) ∧
      ‖v‖ ≤ Real.sqrt (m : ℝ) * (ZLattice.covolume L volume) ^ (1 / (m : ℝ)) := by
  have hm' : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [finrank_euclideanSpace_fin]; exact hm
  obtain ⟨v, hvL, hv0, hprim, hnorm⟩ := PaperLib.ZLattice.exists_primitive_short_vector hm' L
  rw [finrank_euclideanSpace_fin] at hnorm
  exact ⟨v, hvL, hv0, fun x c hx hcx ↦ hprim x hx c hcx, hnorm⟩

/-- Orthogonal projection of `Λ₀` onto `(latSpan h Λ₁)ᗮ` is a `ℤ`-lattice of covolume
`latCovolume h Λ₀ / latCovolume h Λ₁`. -/
theorem exists_orth_proj_lattice {n : ℕ} {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    {Λ₀ Λ₁ : Submodule ℤ (Fin n → ℤ)} (hle : Λ₁ ≤ Λ₀)
    (hsat : ∀ x ∈ Λ₀, ∀ m : ℤ, m ≠ 0 → m • x ∈ Λ₁ → x ∈ Λ₁)
    (hr'_pos : 0 < Module.finrank ℤ Λ₀ - Module.finrank ℤ Λ₁) :
    let r' := Module.finrank ℤ Λ₀ - Module.finrank ℤ Λ₁
    let W₁ := latSpan h Λ₁
    ∃ (projΛ₀ : Λ₀ →ₗ[ℤ] EuclideanSpace ℝ (Fin r'))
      (bPerp : Module.Basis (Fin r') ℝ (EuclideanSpace ℝ (Fin r'))),
      (∀ x : Λ₀, projΛ₀ x = 0 ↔ x.val ∈ Λ₁) ∧
      (∀ x : Λ₀, ‖projΛ₀ x‖ =
        ‖weightedEmbed h x.val - W₁.starProjection (weightedEmbed h x.val)‖) ∧
      (∀ x y : Λ₀, inner ℝ (projΛ₀ x) (projΛ₀ y) =
        inner ℝ (weightedEmbed h x.val - W₁.starProjection (weightedEmbed h x.val))
          (weightedEmbed h y.val - W₁.starProjection (weightedEmbed h y.val))) ∧
      LinearMap.range projΛ₀ = Submodule.span ℤ (Set.range bPerp) ∧
      ZLattice.covolume (Submodule.span ℤ (Set.range bPerp)) volume =
        latCovolume h Λ₀ / latCovolume h Λ₁ := by
  classical
  intro r' W₁
  have : DiscreteTopology (embedSub h Λ₀) := discreteTopology_embedSub hh Λ₀
  have : DiscreteTopology (embedSub h Λ₁) := discreteTopology_embedSub hh Λ₁
  have hle' : embedSub h Λ₁ ≤ embedSub h Λ₀ := Submodule.map_mono hle
  have hsat' : ((embedSub h Λ₁).comap (embedSub h Λ₀).subtype).IsSaturated :=
    isSaturated_comap_embedSub hh hsat
  have hr_eq : Module.finrank ℤ (embedSub h Λ₀) - Module.finrank ℤ (embedSub h Λ₁) = r' := by
    rw [finrank_embedSub hh Λ₀, finrank_embedSub hh Λ₁]
  have hr''_pos : 0 < Module.finrank ℤ (embedSub h Λ₀) - Module.finrank ℤ (embedSub h Λ₁) := by
    omega
  obtain ⟨proj', bPerp', hker', hnorm', hinner', hrange', hcov'⟩ :=
    PaperLib.ZLattice.exists_orth_proj_lattice hle' hsat' hr''_pos
  let iso : EuclideanSpace ℝ (Fin (Module.finrank ℤ (embedSub h Λ₀) -
      Module.finrank ℤ (embedSub h Λ₁))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r') :=
    ((EuclideanSpace.basisFun (Fin _) ℝ).reindex (finCongr hr_eq)).repr
  let projΛ₀ : Λ₀ →ₗ[ℤ] EuclideanSpace ℝ (Fin r') :=
    (iso.toLinearEquiv.toLinearMap.restrictScalars ℤ).comp
      (proj'.comp (embedEquiv hh Λ₀).toLinearMap)
  let bPerp : Module.Basis (Fin r') ℝ (EuclideanSpace ℝ (Fin r')) :=
    (bPerp'.reindex (finCongr hr_eq)).map iso.toLinearEquiv
  refine ⟨projΛ₀, bPerp, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have h1 : projΛ₀ x = 0 ↔ proj' (embedEquiv hh Λ₀ x) = 0 := by
      change iso (proj' (embedEquiv hh Λ₀ x)) = 0 ↔ _
      exact iso.map_eq_zero_iff
    rw [h1, hker']
    change weightedEmbed h x.val ∈ embedSub h Λ₁ ↔ x.val ∈ Λ₁
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ (weightedEmbed_injective hh hyx) ▸ hy, Submodule.mem_map_of_mem⟩
  · intro x
    change ‖iso (proj' (embedEquiv hh Λ₀ x))‖ = _
    rw [iso.norm_map, hnorm', span_embedSub hh]
    rfl
  · intro x y
    change inner ℝ (iso (proj' (embedEquiv hh Λ₀ x))) (iso (proj' (embedEquiv hh Λ₀ y))) = _
    rw [iso.inner_map_map, hinner', span_embedSub hh]
    rfl
  · have hrange_map : LinearMap.range projΛ₀ =
        (LinearMap.range proj').map (iso.toLinearEquiv.toLinearMap.restrictScalars ℤ) := by
      ext z
      simp only [projΛ₀, LinearMap.mem_range, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
        LinearMap.coe_restrictScalars, Function.comp_apply, Submodule.mem_map]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨proj' (embedEquiv hh Λ₀ x), ⟨embedEquiv hh Λ₀ x, rfl⟩, rfl⟩
      · rintro ⟨w, ⟨y, rfl⟩, rfl⟩
        exact ⟨(embedEquiv hh Λ₀).symm y, by simp⟩
    rw [hrange_map, hrange', Submodule.map_span, ← Set.range_comp]
    congr 1; ext z
    simp only [Set.mem_range, Function.comp_apply, bPerp, Module.Basis.map_apply,
      Module.Basis.reindex_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨finCongr hr_eq i, by simpa using hi⟩,
      fun ⟨j, hj⟩ ↦ ⟨(finCongr hr_eq).symm j, by simpa using hj⟩⟩
  · have heq : Submodule.span ℤ (Set.range bPerp) =
        _root_.ZLattice.mapLinearIsometryEquiv iso (Submodule.span ℤ (Set.range bPerp')) := by
      rw [_root_.ZLattice.mapLinearIsometryEquiv_def, Submodule.map_span, ← Set.range_comp]
      congr 1; ext z
      simp only [Set.mem_range, Function.comp_apply, bPerp, Module.Basis.map_apply,
        Module.Basis.reindex_apply]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨(finCongr hr_eq).symm j, by simpa using hj⟩,
        fun ⟨i, hi⟩ ↦ ⟨finCongr hr_eq i, by simpa using hi⟩⟩
    have hcov_iso : ZLattice.covolume (Submodule.span ℤ (Set.range bPerp)) volume =
        ZLattice.covolume (Submodule.span ℤ (Set.range bPerp')) volume := by
      rw [← _root_.ZLattice.covolume_mapLinearIsometryEquiv iso
        (Submodule.span ℤ (Set.range bPerp'))]
      congr 1
    rw [hcov_iso, hcov', sublatticeCovolume_embedSub hh Λ₀, sublatticeCovolume_embedSub hh Λ₁]

/-- **Korkine–Zolotarev projection basis** (zero `ω_{r'}` loss):
if `Λ₁ ≤ Λ₀` is saturated, `r' = finrank Λ₀ - finrank Λ₁`, and every intermediate
sublattice `Λ₁ ≤ K ≤ Λ₀` satisfies `A ^ (finrank Λ₀ - finrank K) * V_{Λ₀} ≤ V_K`, then there
exist `v : Fin r' → Λ₀` spanning `Λ₀` over `Λ₁` with orthogonal projection norms `≤ r' / A`,
so for every subset `I ⊆ Fin r'`, the sublattice `N = Λ₁ ⊔ span {v_i : i ∈ I}` is saturated in
`Λ₀`, has rank `finrank Λ₁ + I.card`, and satisfies `V_N ≤ V_{Λ₁} * (r' / A) ^ I.card`. -/
theorem exists_kz_basis_of_optimal_sublattice {n : ℕ} {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    {Λ₀ Λ₁ : Submodule ℤ (Fin n → ℤ)} (hle : Λ₁ ≤ Λ₀)
    (hsat : ∀ x ∈ Λ₀, ∀ m : ℤ, m ≠ 0 → m • x ∈ Λ₁ → x ∈ Λ₁)
    {A : ℝ} (hA : 0 < A)
    (hopt : ∀ K : Submodule ℤ (Fin n → ℤ), Λ₁ ≤ K → K ≤ Λ₀ →
      A ^ (Module.finrank ℤ Λ₀ - Module.finrank ℤ K) * latCovolume h Λ₀ ≤ latCovolume h K) :
    let r' := Module.finrank ℤ Λ₀ - Module.finrank ℤ Λ₁
    ∃ v : Fin r' → Λ₀,
      Λ₀ = Λ₁ ⊔ Submodule.span ℤ (Set.range fun i : Fin r' ↦ (v i : Fin n → ℤ)) ∧
      (∀ i : Fin r',
        ‖weightedEmbed h (v i : Fin n → ℤ) -
          (latSpan h Λ₁).starProjection (weightedEmbed h (v i : Fin n → ℤ))‖ ≤ (r' : ℝ) / A) ∧
      (∀ I : Finset (Fin r'),
        let N : Submodule ℤ (Fin n → ℤ) :=
          Λ₁ ⊔ Submodule.span ℤ (Set.range fun i : I ↦ (v i.val : Fin n → ℤ))
        Λ₁ ≤ N ∧ N ≤ Λ₀ ∧
        (∀ x ∈ Λ₀, ∀ m : ℤ, m ≠ 0 → m • x ∈ N → x ∈ N) ∧
        Module.finrank ℤ N = Module.finrank ℤ Λ₁ + I.card ∧
        latCovolume h N ≤ latCovolume h Λ₁ * ((r' : ℝ) / A) ^ I.card) := by
  classical
  set r' := Module.finrank ℤ Λ₀ - Module.finrank ℤ Λ₁
  have : DiscreteTopology (embedSub h Λ₀) := discreteTopology_embedSub hh Λ₀
  have : DiscreteTopology (embedSub h Λ₁) := discreteTopology_embedSub hh Λ₁
  have hle' : embedSub h Λ₁ ≤ embedSub h Λ₀ := Submodule.map_mono hle
  have hsat' : ((embedSub h Λ₁).comap (embedSub h Λ₀).subtype).IsSaturated :=
    isSaturated_comap_embedSub hh hsat
  have hr_eq : Module.finrank ℤ (embedSub h Λ₀) - Module.finrank ℤ (embedSub h Λ₁) = r' := by
    rw [finrank_embedSub hh Λ₀, finrank_embedSub hh Λ₁]
  have hopt' : ∀ (K' : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology K'],
      embedSub h Λ₁ ≤ K' → K' ≤ embedSub h Λ₀ →
      A ^ (Module.finrank ℤ (embedSub h Λ₀) - Module.finrank ℤ K') *
        PaperLib.ZLattice.sublatticeCovolume (embedSub h Λ₀) ≤
          PaperLib.ZLattice.sublatticeCovolume K' := by
    intro K' _ h1 h0
    let K : Submodule ℤ (Fin n → ℤ) := K'.comap (weightedEmbed h)
    have hΛ₁K : Λ₁ ≤ K := fun x hx ↦ h1 (Submodule.mem_map_of_mem hx)
    have hKΛ₀ : K ≤ Λ₀ := fun x hx ↦ by
      rcases Submodule.mem_map.mp (h0 hx) with ⟨y, hy, hyx⟩
      exact (weightedEmbed_injective hh hyx) ▸ hy
    have hK_eq : K' = embedSub h K := by
      ext z
      constructor
      · intro hz
        rcases Submodule.mem_map.mp (h0 hz) with ⟨y, _, hyz⟩
        exact ⟨y, by change weightedEmbed h y ∈ K'; rwa [hyz], hyz⟩
      · rintro ⟨y, hy, rfl⟩
        exact hy
    have hopt_K := hopt K hΛ₁K hKΛ₀
    rw [finrank_embedSub hh Λ₀, sublatticeCovolume_embedSub hh Λ₀]
    have hfinK : Module.finrank ℤ K' = Module.finrank ℤ K := by
      have : K' ≃ₗ[ℤ] embedSub h K := LinearEquiv.ofEq K' (embedSub h K) hK_eq
      rw [this.finrank_eq, finrank_embedSub hh K]
    have hcovK : PaperLib.ZLattice.sublatticeCovolume K' = latCovolume h K := by
      have : DiscreteTopology (embedSub h K) := discreteTopology_embedSub hh K
      rw [← sublatticeCovolume_embedSub hh K]
      congr 1
    rwa [hfinK, hcovK]
  obtain ⟨v', hspan', hnorm', hN'⟩ :=
    PaperLib.ZLattice.exists_korkineZolotarev_basis hle' hsat' hA hopt'
  let v : Fin r' → Λ₀ := fun i ↦ (embedEquiv hh Λ₀).symm (v' ((finCongr hr_eq).symm i))
  have hv_coe : ∀ i : Fin r', weightedEmbed h (v i : Fin n → ℤ) =
      (v' ((finCongr hr_eq).symm i) : EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ congrArg Subtype.val ((embedEquiv hh Λ₀).apply_symm_apply _)
  refine ⟨v, ?_, ?_, fun I ↦ ?_⟩
  · refine le_antisymm (fun x hx ↦ ?_) (sup_le hle (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦
        hi ▸ (v i).property))
    have hx' : weightedEmbed h x ∈ embedSub h Λ₀ := Submodule.mem_map_of_mem hx
    rw [hspan'] at hx'
    rcases Submodule.mem_sup.mp hx' with ⟨a, ha, b, hb, hab⟩
    rcases Submodule.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
    have hb_mem : b ∈ (Submodule.span ℤ (Set.range fun i : Fin r' ↦ (v i : Fin n → ℤ))).map
        (weightedEmbed h) := by
      refine Submodule.span_induction
        (fun _ ⟨j, hj⟩ ↦ ⟨(v (finCongr hr_eq j)).val,
          Submodule.subset_span ⟨finCongr hr_eq j, rfl⟩,
          by rw [hv_coe]; simpa using hj⟩)
        ⟨0, Submodule.zero_mem _, map_zero _⟩
        (fun _ _ _ _ ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩ ↦
          ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, by rw [map_add, h₁, h₂]⟩)
        (fun c _ _ ⟨y, hy, hy'⟩ ↦ ⟨c • y, Submodule.smul_mem _ c hy, by rw [map_zsmul, hy']⟩) hb
    rcases Submodule.mem_map.mp hb_mem with ⟨b₀, hb₀, rfl⟩
    rw [← map_add] at hab
    have hxeq := weightedEmbed_injective hh hab
    rw [← hxeq]
    exact Submodule.add_mem_sup ha₀ hb₀
  · intro i
    rw [hv_coe, ← span_embedSub hh]
    exact (hnorm' ((finCongr hr_eq).symm i)).trans_eq (by rw [hr_eq])
  · let I' : Finset (Fin (Module.finrank ℤ (embedSub h Λ₀) - Module.finrank ℤ (embedSub h Λ₁))) :=
      I.map (finCongr hr_eq).symm.toEmbedding
    let N : Submodule ℤ (Fin n → ℤ) :=
      Λ₁ ⊔ Submodule.span ℤ (Set.range fun i : I ↦ (v i.val : Fin n → ℤ))
    have hN_map : embedSub h N = embedSub h Λ₁ ⊔
        Submodule.span ℤ (Set.range fun i : I' ↦ (v' i.val : EuclideanSpace ℝ (Fin n))) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
        rw [map_add]
        refine Submodule.add_mem_sup (Submodule.mem_map_of_mem ha) ?_
        refine Submodule.span_induction
          (fun _ ⟨i, hi⟩ ↦ Submodule.subset_span
            ⟨⟨(finCongr hr_eq).symm i.val, Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩⟩,
              by simpa [← hi] using (hv_coe i.val).symm⟩)
          (by rw [map_zero]; exact Submodule.zero_mem _)
          (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
          (fun c _ _ h1 ↦ by rw [map_zsmul]; exact Submodule.smul_mem _ c h1) hb
      · intro hz
        rcases Submodule.mem_sup.mp hz with ⟨a, ha, b, hb, rfl⟩
        rcases Submodule.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
        have hb' : b ∈ (Submodule.span ℤ (Set.range fun i : I ↦ (v i.val : Fin n → ℤ))).map
            (weightedEmbed h) := by
          refine Submodule.span_induction
            (fun _ ⟨j, hj⟩ ↦ by
              rcases Finset.mem_map.mp j.property with ⟨i, hi, hij⟩
              refine ⟨(v i).val, Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩, ?_⟩
              have hij' : (finCongr hr_eq).symm i = j.val := hij
              rw [hv_coe, hij']; exact hj)
            ⟨0, Submodule.zero_mem _, map_zero _⟩
            (fun _ _ _ _ ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩ ↦
              ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, by rw [map_add, h₁, h₂]⟩)
            (fun c _ _ ⟨y, hy, hy'⟩ ↦ ⟨c • y, Submodule.smul_mem _ c hy, by rw [map_zsmul, hy']⟩)
            hb
        rcases Submodule.mem_map.mp hb' with ⟨b₀, hb₀, rfl⟩
        exact ⟨a₀ + b₀, Submodule.add_mem_sup ha₀ hb₀, map_add _ _ _⟩
    obtain ⟨hΛ₁N', hNΛ₀', hsatN', hrkN', hcovN'⟩ := hN' I'
    rw [← hN_map] at hΛ₁N' hNΛ₀' hsatN' hrkN' hcovN'
    have hΛ₁N : Λ₁ ≤ N := le_sup_left
    have hNΛ₀ : N ≤ Λ₀ := sup_le hle (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ (v i.val).property)
    have hsatN : ∀ x ∈ Λ₀, ∀ m : ℤ, m ≠ 0 → m • x ∈ N → x ∈ N := fun x hx m hm hmx ↦ by
      have hmx' : m • (⟨weightedEmbed h x, Submodule.mem_map_of_mem hx⟩ : embedSub h Λ₀) ∈
          (embedSub h N).comap (embedSub h Λ₀).subtype := by
        change m • weightedEmbed h x ∈ embedSub h N
        rw [← map_zsmul]
        exact Submodule.mem_map_of_mem hmx
      have hx' := (Submodule.isSaturated_iff_forall_ne_zero).mp hsatN' hm hmx'
      rcases Submodule.mem_map.mp hx' with ⟨y, hy, hyx⟩
      exact (weightedEmbed_injective hh hyx) ▸ hy
    have hrkN : Module.finrank ℤ N = Module.finrank ℤ Λ₁ + I.card := by
      have hI' : I'.card = I.card := Finset.card_map _
      rw [← finrank_embedSub hh N, ← finrank_embedSub hh Λ₁, ← hI']
      exact hrkN'
    have : DiscreteTopology (embedSub h N) := discreteTopology_embedSub hh N
    have hcovN : latCovolume h N ≤ latCovolume h Λ₁ * ((r' : ℝ) / A) ^ I.card := by
      have hI' : I'.card = I.card := Finset.card_map _
      rw [← sublatticeCovolume_embedSub hh N, ← sublatticeCovolume_embedSub hh Λ₁, ← hI', ← hr_eq]
      exact hcovN'
    exact ⟨hΛ₁N, hNΛ₀, hsatN, hrkN, hcovN⟩

end KZProjectionBasis

end PaperLib.NumberField.YuPadic
