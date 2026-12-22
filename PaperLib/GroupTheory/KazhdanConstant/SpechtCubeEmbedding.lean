module

public import PaperLib.GroupTheory.KazhdanConstant.Basic
public import PaperLib.GroupTheory.KazhdanConstant.CubeTupleMixing
public import PaperLib.GroupTheory.KazhdanConstant.UnboundedRankLinear
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

import PaperLib.GroupTheory.KazhdanConstant.BlockTransvection
import PaperLib.GroupTheory.KazhdanConstant.MatrixRingGeneration
import PaperLib.GroupTheory.KazhdanConstant.SymmetricLargeDepth
import PaperLib.GroupTheory.PropertyTau.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Combinatorics.Young.Kostka
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.RepresentationTheory.Continuous.Invariants
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Symmetric.PermutationModule.YoungRule
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose

/-!
# Specht Module Reductions, Kostka Tuple Embeddings, and Cube Affine Generators

This module establishes the Maschke orthogonal Specht reduction for Kazhdan constants of symmetric
groups, Kostka semistandard-tableau embeddings of small-depth Specht modules into `t`-tuple
permutation modules, and uniform even Kazhdan generators for cube coordinate affine subgroups
`ASL(3r, ZMod 2)`.

## Main declarations

* `Equiv.Perm.exists_mem_finset_disp_of_subgroup_disp`,
  `Equiv.Perm.kazhdanConstant_ge_of_irreducible_specht`
* `Equiv.Perm.exists_specht_isometry_embeddingPerm`,
  `Equiv.Perm.exists_specht_alternating_isometry_embeddingPerm`,
  `Equiv.Perm.norm_sub_eq_two_of_colLen_eq_of_sign_neg`
* `Equiv.Perm.exists_piBlockTransvection_thirty_three`,
  `Equiv.Perm.affPermHom`, `Equiv.Perm.aslSubgroup`, `Equiv.Perm.aslSubgroup_trans`,
  `Equiv.Perm.exists_cube_asl_generators`
* `Equiv.Perm.conj_viaFintypeEmbedding`, `Equiv.Perm.exists_perm_embedding_eq`

## References

* Sean Eberhard, Luca Sabatini, *Expanding groups with large diameter*, arXiv:2602.13582 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix commutatorElement

namespace Equiv.Perm

open PaperLib.Equiv.Perm (cubeCoordHom cubeCoordHom_apply_of_ne cubeCoordHom_apply_same
  cubeCoordHom_injective cubeCoordSubgroup embeddingPermHom)

/-! ### 1. Maschke Specht reduction and Kostka tuple embeddings -/

private theorem apply_mul_apply {G U : Type*} [Group G] [NormedAddCommGroup U]
    [NormedSpace ℂ U] (π : ContRepresentation ℂ G U) (a b : G) (u : U) :
    π (a * b) u = π a (π b u) := by
  rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

private theorem isUnitary_inner_map {G U : Type*} [Group G] [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] {π : ContRepresentation ℂ G U} (hπ : π.IsUnitary)
    (g : G) (u v : U) : ⟪π g u, π g v⟫_ℂ = ⟪u, v⟫_ℂ :=
  ({ toLinearMap := (π g).toLinearMap, norm_map' := hπ.norm_map g } : U →ₗᵢ[ℂ] U).inner_map_map u v

/-- Quantitative subgroup-to-generators Hilbert displacement transfer via orthogonal projection
onto `Γ`-invariants. -/
theorem exists_mem_finset_disp_of_subgroup_disp {G U : Type*} [Group G]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    {Γ : Subgroup G} [Finite Γ] {S_Γ : Finset Γ} {ε_Γ : ℝ} (hε_Γ : 0 < ε_Γ)
    (hkaz_Γ : ε_Γ ≤ Group.kazhdanConstant Γ (S_Γ : Set Γ))
    (π : ContRepresentation ℂ G U) (hπ : π.IsUnitary)
    {γ : G} (hγ : γ ∈ Γ) {u : U} {δ : ℝ} (hδ : δ ≤ ‖π γ u - u‖) :
    ∃ s ∈ S_Γ, ε_Γ * (δ / 2) ≤ ‖π s.val u - u‖ := by
  let _ : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
  let W := (π.restrict Γ.subtype).invariants
  let _ : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  let v : U := u - W.starProjection u
  have hv_orth : v ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal u
  have heq_disp (g : Γ) : π g.val u - u = π g.val v - v := by
    have hfix : π g.val (W.starProjection u) = W.starProjection u :=
      (Submodule.starProjection_apply_mem W u) g
    have hu_eq : u = v + W.starProjection u := by
      dsimp only [v]
      abel
    conv_lhs => rw [hu_eq]
    rw [map_add, hfix]
    abel
  have hv_ge : δ / 2 ≤ ‖v‖ := by
    have h1 : δ ≤ ‖π γ v - v‖ := hδ.trans_eq (congrArg (‖·‖) (heq_disp ⟨γ, hγ⟩))
    have h2 : ‖π γ v - v‖ ≤ 2 * ‖v‖ :=
      (norm_sub_le (π γ v) v).trans (by rw [hπ.norm_map γ v, two_mul])
    linarith
  have hunit_Γ : (π.restrict Γ.subtype).IsUnitary :=
    (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g x ↦ hπ.norm_map g.val x
  have hperp_inv : ∀ g : Γ, ∀ x ∈ Wᗮ, (π.restrict Γ.subtype) g x ∈ Wᗮ :=
    fun g x hx ↦ (Submodule.mem_orthogonal _ _).mpr fun w hw ↦ by
      change ⟪w, π g.val x⟫_ℂ = 0
      have hiso := isUnitary_inner_map hπ g.val (π g.val⁻¹ w) x
      have hcancel : π g.val (π g.val⁻¹ w) = w := by
        rw [← apply_mul_apply, mul_inv_cancel, map_one, one_apply_eq_self]
      have hw' : π g.val⁻¹ w = w := hw g⁻¹
      rw [hcancel, hw'] at hiso
      exact hiso.trans ((Submodule.mem_orthogonal _ _).mp hx w hw)
  have hS_ne : (S_Γ : Set Γ).Nonempty := Set.ne_empty_iff_nonempty.mp fun hemp ↦ by
    rw [hemp, Group.kazhdanConstant_empty] at hkaz_Γ
    linarith
  let ρ_perp := (π.restrict Γ.subtype).subrepresentation Wᗮ hperp_inv
  have hbot_perp : ρ_perp.invariants = ⊥ := eq_bot_iff.mpr fun ⟨x, hx⟩ hinv ↦ by
    have hx_in : x ∈ W := fun g ↦ by
      have hg := congrArg Subtype.val (hinv g)
      rwa [ContRepresentation.coe_subrepresentation_apply] at hg
    exact (Submodule.mem_bot ℂ).mpr (Subtype.ext ((Submodule.mem_bot ℂ).mp
      (Submodule.inf_orthogonal_eq_bot W ▸ ⟨hx_in, hx⟩)))
  obtain ⟨s, hs_set, hs_kaz⟩ := Group.exists_mem_kazhdanConstant_mul_norm_le_of_finite hS_ne
    ρ_perp (hunit_Γ.subrepresentation hperp_inv) hbot_perp (⟨v, hv_orth⟩ : Wᗮ)
  refine ⟨s, Finset.mem_coe.mp hs_set, ?_⟩
  have h1 : ε_Γ * (δ / 2) ≤ Group.kazhdanConstant Γ (S_Γ : Set Γ) * ‖(⟨v, hv_orth⟩ : Wᗮ)‖ :=
    (mul_le_mul_of_nonneg_left hv_ge hε_Γ.le).trans
      (mul_le_mul_of_nonneg_right hkaz_Γ (norm_nonneg v))
  have h2 : ‖ρ_perp s ⟨v, hv_orth⟩ - ⟨v, hv_orth⟩‖ = ‖π s.val u - u‖ := by
    rw [← Submodule.norm_coe, Submodule.coe_sub, ContRepresentation.coe_subrepresentation_apply]
    exact congrArg (‖·‖) (heq_disp s).symm
  exact h1.trans (hs_kaz.trans_eq h2)

private theorem simple_fdRep_of_irreducible {n : ℕ} {U : Type}
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [Nontrivial U]
    (ρ : Representation ℂ (Equiv.Perm (Fin n)) U)
    (hirr : ∀ W : Submodule ℂ U, (∀ g, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤) :
    CategoryTheory.Simple (FDRep.of ρ) := by
  let _ : Invertible (Nat.card (Equiv.Perm (Fin n)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hcard := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
  rw [ContRepresentation.finrank_intertwiningMap_self_eq_one ρ hirr, Nat.cast_one] at hcard
  have hN : (Nat.card (Equiv.Perm (Fin n)) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [FDRep.simple_iff_char_is_norm_one]
  simpa only [FDRep.character_of] using ((inv_mul_eq_one₀ hN).mp hcard).symm

private theorem invariants_eq_bot_of_specht_ne_indiscrete {n : ℕ} {U : Type}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U] [Nontrivial U]
    (π : ContRepresentation ℂ (Equiv.Perm (Fin n)) U)
    (hirr : ∀ W : Submodule ℂ U, (∀ g, ∀ w ∈ W, π g w ∈ W) → W = ⊥ ∨ W = ⊤)
    {μ : n.Partition} (hμ : μ ≠ Nat.Partition.indiscrete n)
    (hchar : ∀ σ : Equiv.Perm (Fin n),
      LinearMap.trace ℂ U (π σ).toLinearMap = (TauCeti.spechtChar μ σ : ℂ)) :
    π.invariants = ⊥ := by
  rcases hirr π.invariants (fun g w hw ↦ (hw g).symm ▸ hw) with hbot | htop
  · exact hbot
  · exfalso
    let ρ := π.toRepresentation ℂ (Equiv.Perm (Fin n)) U
    have _ : CategoryTheory.Simple (FDRep.of ρ) := simple_fdRep_of_irreducible ρ hirr
    have htriv : ∀ σ : Equiv.Perm (Fin n), (π σ).toLinearMap = LinearMap.id := fun σ ↦
      LinearMap.ext fun u ↦ (htop ▸ Submodule.mem_top : u ∈ π.invariants) σ
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : U)
    let W₀ : Submodule ℂ U := Submodule.span ℂ {v₀}
    have hW₀_ne : W₀ ≠ ⊥ := fun hb ↦
      hv₀ ((Submodule.mem_bot ℂ).mp (hb ▸ Submodule.subset_span (Set.mem_singleton v₀)))
    have hW₀_top : W₀ = ⊤ := (hirr W₀ fun g w hw ↦ by
      have hgw : π g w = w := LinearMap.congr_fun (htriv g) w
      rwa [hgw]).resolve_left hW₀_ne
    let eqv : ℂ ≃ₗ[ℂ] U :=
      { toFun := fun c ↦ c • v₀
        invFun := fun u ↦ Classical.choose (Submodule.mem_span_singleton.mp
          (hW₀_top ▸ Submodule.mem_top : u ∈ W₀))
        left_inv := fun c ↦ smul_left_injective ℂ hv₀
          (Classical.choose_spec (Submodule.mem_span_singleton.mp
            (hW₀_top ▸ Submodule.mem_top : c • v₀ ∈ W₀)))
        right_inv := fun u ↦ Classical.choose_spec (Submodule.mem_span_singleton.mp
          (hW₀_top ▸ Submodule.mem_top : u ∈ W₀))
        map_add' := fun a b ↦ add_smul a b v₀
        map_smul' := fun a b ↦ by simp only [RingHom.id_apply, smul_eq_mul, mul_smul] }
    have hdim1 : Module.finrank ℂ U = 1 := by rw [← eqv.finrank_eq, Module.finrank_self]
    have hc_ind : (FDRep.of ρ).character =
        (TauCeti.spechtModuleℂ (Nat.Partition.indiscrete n)).character := by
      ext σ
      rw [FDRep.character_of, TauCeti.character_spechtModuleℂ_intCast,
        TauCeti.spechtChar_indiscrete, Int.cast_one]
      change LinearMap.trace ℂ U (π σ).toLinearMap = 1
      rw [htriv σ, LinearMap.trace_id, hdim1, Nat.cast_one]
    have hc_μ : (FDRep.of ρ).character = (TauCeti.spechtModuleℂ μ).character := by
      ext σ
      rw [FDRep.character_of, TauCeti.character_spechtModuleℂ_intCast]
      exact hchar σ
    obtain ⟨i1⟩ := FDRep.nonempty_iso_of_character_eq_of_simple
      (FDRep.of ρ) (TauCeti.spechtModuleℂ μ) hc_μ
    obtain ⟨i2⟩ := FDRep.nonempty_iso_of_character_eq_of_simple
      (FDRep.of ρ) (TauCeti.spechtModuleℂ (Nat.Partition.indiscrete n)) hc_ind
    exact hμ ((TauCeti.spechtModuleℂ_iso_iff μ (Nat.Partition.indiscrete n)).mp ⟨i1.symm.trans i2⟩)

private theorem exists_specht_of_irreducible_unitary {n : ℕ} {U : Type}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U] [Nontrivial U]
    (π : ContRepresentation ℂ (Equiv.Perm (Fin n)) U)
    (hirr : ∀ W : Submodule ℂ U, (∀ g, ∀ w ∈ W, π g w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hbot : π.invariants = ⊥) :
    ∃ μ : n.Partition, μ ≠ Nat.Partition.indiscrete n ∧
      (∀ σ : Equiv.Perm (Fin n),
        LinearMap.trace ℂ U (π σ).toLinearMap = (TauCeti.spechtChar μ σ : ℂ)) ∧
      Module.finrank ℂ U = TauCeti.standardCount (YoungDiagram.ofPartition μ) := by
  let ρ := π.toRepresentation ℂ (Equiv.Perm (Fin n)) U
  have _ : CategoryTheory.Simple (FDRep.of ρ) := simple_fdRep_of_irreducible ρ hirr
  obtain ⟨μ, ⟨⟨iso⟩, _⟩⟩ := TauCeti.existsUnique_nonempty_iso_spechtModuleℂ (FDRep.of ρ)
  have hchar : ∀ σ : Equiv.Perm (Fin n),
      LinearMap.trace ℂ U (π σ).toLinearMap = (TauCeti.spechtChar μ σ : ℂ) := fun σ ↦ by
    have hc := congrFun (FDRep.char_iso iso) σ
    rwa [FDRep.character_of, TauCeti.character_spechtModuleℂ_intCast] at hc
  have hdim : Module.finrank ℂ U = TauCeti.standardCount (YoungDiagram.ofPartition μ) := by
    rw [(FDRep.isoToEquiv iso).toLinearEquiv.finrank_eq, TauCeti.finrank_spechtModuleℂ,
      TauCeti.finrank_spechtModule]
  refine ⟨μ, fun h_ind ↦ ?_, hchar, hdim⟩
  subst h_ind
  let avg : U →ₗ[ℂ] U := ∑ σ : Equiv.Perm (Fin n), (π σ).toLinearMap
  have htr_avg : LinearMap.trace ℂ U avg = (Fintype.card (Equiv.Perm (Fin n)) : ℂ) := by
    dsimp only [avg]
    rw [map_sum]
    have h1 : ∀ σ, LinearMap.trace ℂ U (π σ).toLinearMap = (1 : ℂ) := fun σ ↦ by
      rw [hchar σ, TauCeti.spechtChar_indiscrete, Int.cast_one]
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have havg_zero : avg = 0 := LinearMap.ext fun v ↦ by
    have hv_inv : avg v ∈ π.invariants := fun g ↦ by
      dsimp only [avg]
      rw [LinearMap.sum_apply, map_sum, Finset.sum_congr rfl fun σ _ ↦
        show π g ((π σ).toLinearMap v) = (π (g * σ)).toLinearMap v from
          (apply_mul_apply π g σ v).symm]
      exact Fintype.sum_equiv (Equiv.mulLeft g)
        (fun σ : Equiv.Perm (Fin n) ↦ (π (g * σ)).toLinearMap v)
        (fun σ : Equiv.Perm (Fin n) ↦ (π σ).toLinearMap v) (fun _ ↦ rfl)
    rw [hbot] at hv_inv
    exact (Submodule.mem_bot ℂ).mp hv_inv
  rw [havg_zero, map_zero] at htr_avg
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) htr_avg.symm

private theorem invariants_subrepresentation_eq_bot {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ G H) (hbot : π.invariants = ⊥)
    (W : Submodule ℂ H) (hW : ∀ g : G, ∀ w ∈ W, π g w ∈ W) :
    (π.subrepresentation W hW).invariants = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨w, hw⟩ hinv
  rw [Submodule.mem_bot]
  ext
  have hw_inv : w ∈ π.invariants := fun g ↦ by
    have hg := congrArg Subtype.val (hinv g)
    rwa [ContRepresentation.coe_subrepresentation_apply] at hg
  rw [hbot] at hw_inv
  exact (Submodule.mem_bot ℂ).mp hw_inv

private theorem sum_norm_sub_sq_ge_of_irreducible_specht {n : ℕ}
    {T : Finset (Equiv.Perm (Fin n))} {ε : ℝ} (hε : 0 ≤ ε)
    (hspecht : ∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
      [FiniteDimensional ℂ U] [Nontrivial U]
      (πU : ContRepresentation ℂ (Equiv.Perm (Fin n)) U),
      πU.IsUnitary →
      (∀ W : Submodule ℂ U, (∀ g, ∀ w ∈ W, πU g w ∈ W) → W = ⊥ ∨ W = ⊤) →
      ∀ μ : n.Partition, μ ≠ Nat.Partition.indiscrete n →
      (∀ σ, LinearMap.trace ℂ U (πU σ).toLinearMap = (TauCeti.spechtChar μ σ : ℂ)) →
      Module.finrank ℂ U = TauCeti.standardCount (YoungDiagram.ofPartition μ) →
      ∀ u : U, ‖u‖ = 1 → ∃ t ∈ T, ε ≤ ‖πU t u - u‖) :
    ∀ (d : ℕ) (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U],
      Module.finrank ℂ U = d →
      ∀ (πU : ContRepresentation ℂ (Equiv.Perm (Fin n)) U),
      πU.IsUnitary → πU.invariants = ⊥ →
      ∀ u : U, ε ^ 2 * ‖u‖ ^ 2 ≤ ∑ t ∈ T, ‖πU t u - u‖ ^ 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro U _ _ _ hd πU hπU hbot u
    let _ : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
    by_cases hsub : Subsingleton U
    · rw [Subsingleton.elim u 0]
      simp
    · have _ : Nontrivial U := not_subsingleton_iff_nontrivial.mp hsub
      by_cases hirr : ∀ W : Submodule ℂ U, (∀ g, ∀ w ∈ W, πU g w ∈ W) → W = ⊥ ∨ W = ⊤
      · by_cases hu0 : u = 0
        · subst hu0
          simp
        · obtain ⟨μ, hμ_ne, hchar, hdim⟩ := exists_specht_of_irreducible_unitary πU hirr hbot
          have hn_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
          let u₁ : U := (‖u‖ : ℂ)⁻¹ • u
          have hu₁_norm : ‖u₁‖ = 1 := by
            simp only [u₁, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos hn_pos, inv_mul_cancel₀ hn_pos.ne']
          obtain ⟨t₀, ht₀_mem, ht₀_ge⟩ := hspecht U πU hπU hirr μ hμ_ne hchar hdim u₁ hu₁_norm
          have ht₀_scaled : ε * ‖u‖ ≤ ‖πU t₀ u - u‖ := by
            have hmul := mul_le_mul_of_nonneg_right ht₀_ge hn_pos.le
            have hlin : ‖πU t₀ u₁ - u₁‖ * ‖u‖ = ‖πU t₀ u - u‖ := by
              have hsmul : πU t₀ u₁ - u₁ = (‖u‖ : ℂ)⁻¹ • (πU t₀ u - u) := by
                dsimp only [u₁]
                rw [map_smul, smul_sub]
              rw [hsmul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos hn_pos]
              field_simp [hn_pos.ne']
            rwa [hlin] at hmul
          have hsq : ε ^ 2 * ‖u‖ ^ 2 ≤ ‖πU t₀ u - u‖ ^ 2 := by
            simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg hε hn_pos.le) ht₀_scaled 2
          exact hsq.trans (Finset.single_le_sum (f := fun t ↦ ‖πU t u - u‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) ht₀_mem)
      · push Not at hirr
        obtain ⟨W, hW_inv, hW_ne_bot, hW_ne_top⟩ := hirr
        let Wperp : Submodule ℂ U := Wᗮ
        have hWperp_inv : ∀ g : Equiv.Perm (Fin n), ∀ v ∈ Wperp, πU g v ∈ Wperp := by
          intro g v hv
          rw [Submodule.mem_orthogonal] at hv ⊢
          intro w hw
          have hiso := isUnitary_inner_map hπU g (πU g⁻¹ w) v
          have hcancel : πU g (πU g⁻¹ w) = w := by
            rw [← apply_mul_apply, mul_inv_cancel, map_one, one_apply_eq_self]
          rw [hcancel] at hiso
          exact hiso.trans (hv (πU g⁻¹ w) (hW_inv g⁻¹ w hw))
        have _ : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW_ne_bot
        have hW_pos : 0 < Module.finrank ℂ W := Module.finrank_pos
        have hW_lt : Module.finrank ℂ W < d := hd ▸ Submodule.finrank_lt hW_ne_top
        have hsum_dim : Module.finrank ℂ W + Module.finrank ℂ Wperp = d :=
          hd ▸ Submodule.finrank_add_finrank_orthogonal W
        let _ : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
        let uW : W := ⟨W.starProjection u, Submodule.starProjection_apply_mem W u⟩
        let uP : Wperp := ⟨u - (uW : U), Submodule.sub_starProjection_mem_orthogonal u⟩
        have hdecomp : u = (uW : U) + (uP : U) := by simp [uP]
        have hnorm_sq_u : ‖u‖ ^ 2 = ‖uW‖ ^ 2 + ‖uP‖ ^ 2 := by
          have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (uW : U) (uP : U)
            ((Submodule.mem_orthogonal W (uP : U)).mp uP.property uW uW.property)
          rw [← hdecomp] at hp
          simpa only [sq, Submodule.norm_coe] using hp
        have ihW := ih (Module.finrank ℂ W) hW_lt W rfl
          (πU.subrepresentation W hW_inv) (hπU.subrepresentation hW_inv)
          (invariants_subrepresentation_eq_bot πU hbot W hW_inv) uW
        have ihP := ih (Module.finrank ℂ Wperp) (by omega) Wperp rfl
          (πU.subrepresentation Wperp hWperp_inv) (hπU.subrepresentation hWperp_inv)
          (invariants_subrepresentation_eq_bot πU hbot Wperp hWperp_inv) uP
        have hterm_eq (t : Equiv.Perm (Fin n)) :
            ‖πU t u - u‖ ^ 2 =
              ‖πU.subrepresentation W hW_inv t uW - uW‖ ^ 2 +
                ‖πU.subrepresentation Wperp hWperp_inv t uP - uP‖ ^ 2 := by
          let dW : W := πU.subrepresentation W hW_inv t uW - uW
          let dP : Wperp := πU.subrepresentation Wperp hWperp_inv t uP - uP
          have hsub_eq : πU t u - u = (dW : U) + (dP : U) := by
            conv_lhs => rw [hdecomp]
            rw [map_add]
            dsimp only [dW, dP]
            simp only [AddSubgroupClass.coe_sub, ContRepresentation.coe_subrepresentation_apply]
            abel
          rw [hsub_eq]
          simpa only [sq, Submodule.norm_coe] using
            norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (dW : U) (dP : U)
              ((Submodule.mem_orthogonal W (dP : U)).mp dP.property dW dW.property)
        calc
          ε ^ 2 * ‖u‖ ^ 2 = ε ^ 2 * ‖uW‖ ^ 2 + ε ^ 2 * ‖uP‖ ^ 2 := by rw [hnorm_sq_u, mul_add]
          _ ≤ (∑ t ∈ T, ‖πU.subrepresentation W hW_inv t uW - uW‖ ^ 2) +
              (∑ t ∈ T, ‖πU.subrepresentation Wperp hWperp_inv t uP - uP‖ ^ 2) := add_le_add ihW ihP
          _ = ∑ t ∈ T, ‖πU t u - u‖ ^ 2 := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun t _ ↦ (hterm_eq t).symm

/-- Orthogonal Maschke induction reducing `Group.kazhdanConstant (Equiv.Perm (Fin n)) T` to
pointwise displacement on nontrivial irreducible unitary Specht modules. -/
theorem kazhdanConstant_ge_of_irreducible_specht {n : ℕ} (hn : 2 ≤ n)
    {T : Finset (Equiv.Perm (Fin n))} (hT : T.Nonempty) {ε : ℝ} (hε : 0 < ε)
    (hspecht : ∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
      [FiniteDimensional ℂ U] [Nontrivial U]
      (πU : ContRepresentation ℂ (Equiv.Perm (Fin n)) U),
      πU.IsUnitary →
      (∀ W : Submodule ℂ U, (∀ g, ∀ w ∈ W, πU g w ∈ W) → W = ⊥ ∨ W = ⊤) →
      ∀ μ : n.Partition, μ ≠ Nat.Partition.indiscrete n →
      (∀ σ, LinearMap.trace ℂ U (πU σ).toLinearMap = (TauCeti.spechtChar μ σ : ℂ)) →
      Module.finrank ℂ U = TauCeti.standardCount (YoungDiagram.ofPartition μ) →
      ∀ u : U, ‖u‖ = 1 → ∃ t ∈ T, ε ≤ ‖πU t u - u‖) :
    ε / Real.sqrt (T.card : ℝ) ≤
      Group.kazhdanConstant (Equiv.Perm (Fin n)) (T : Set (Equiv.Perm (Fin n))) := by
  have _ : Nontrivial (Equiv.Perm (Fin n)) :=
    ⟨⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, 1, fun h ↦ by
      have h0 := congrArg (fun σ : Equiv.Perm (Fin n) ↦ (σ ⟨0, by omega⟩ : ℕ)) h
      simp at h0⟩⟩
  refine Group.kazhdanConstant_ge_of_isKazhdanPair ?_
  rw [Subgroup.isKazhdanPair_def]
  rintro H _ _ _ π hπ ⟨ξ, hξ1, hF⟩
  rw [ContRepresentation.invariants_restrict_top]
  by_contra hnot
  have hbot : π.invariants = ⊥ := eq_bot_iff.mpr fun v hv ↦
    Classical.not_not.mp fun hv0 ↦ hnot ⟨v, hv0, hv⟩
  let W : Submodule ℂ H := Submodule.span ℂ (Set.range fun g : Equiv.Perm (Fin n) ↦ π g ξ)
  have _ : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hW_inv : ∀ g : Equiv.Perm (Fin n), ∀ w ∈ W, π g w ∈ W := fun g w hw ↦
    Submodule.span_induction (p := fun w _ ↦ π g w ∈ W)
      (fun _ hx ↦ by
        obtain ⟨g', rfl⟩ := hx
        exact Submodule.subset_span ⟨g * g', apply_mul_apply π g g' ξ⟩)
      (by simp)
      (fun _ _ _ _ hx hy ↦ by
        rw [map_add]
        exact W.add_mem hx hy)
      (fun c _ _ hx ↦ by
        rw [map_smul]
        exact W.smul_mem c hx) hw
  let ξW : W := ⟨ξ, Submodule.subset_span ⟨1, by simp⟩⟩
  have hsum := sum_norm_sub_sq_ge_of_irreducible_specht hε.le hspecht
    (Module.finrank ℂ W) W rfl (π.subrepresentation W hW_inv) (hπ.subrepresentation hW_inv)
    (invariants_subrepresentation_eq_bot π hbot W hW_inv) ξW
  have hξW_norm : ‖ξW‖ = 1 := hξ1
  rw [hξW_norm, one_pow, mul_one] at hsum
  have hcard_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hsum_lt : (∑ t ∈ T, ‖π.subrepresentation W hW_inv t ξW - ξW‖ ^ 2) < ε ^ 2 := by
    calc
      (∑ t ∈ T, ‖π.subrepresentation W hW_inv t ξW - ξW‖ ^ 2) <
          ∑ _t ∈ T, (ε / Real.sqrt (T.card : ℝ)) ^ 2 :=
        Finset.sum_lt_sum_of_nonempty hT fun t ht ↦ by
          rw [← Submodule.norm_coe, AddSubgroupClass.coe_sub,
            ContRepresentation.coe_subrepresentation_apply]
          exact pow_lt_pow_left₀ (hF t ht) (norm_nonneg _) two_ne_zero
      _ = (T.card : ℝ) * (ε ^ 2 / (Real.sqrt (T.card : ℝ)) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, div_pow]
      _ = ε ^ 2 := by rw [Real.sq_sqrt hcard_pos.le, mul_div_cancel₀ _ hcard_pos.ne']
  linarith

private def hookContentPartition (n t : ℕ) (ht : t < n) : n.Partition where
  parts := (n - t) ::ₘ Multiset.replicate t 1
  parts_pos := fun {x} hx ↦ by
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · omega
    · rw [Multiset.eq_of_mem_replicate hx']
      omega
  parts_sum := by
    rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega

private theorem sort_parts_hookContentPartition {n t : ℕ} (ht : t < n) :
    (hookContentPartition n t ht).parts.sort (· ≥ ·) = (n - t) :: List.replicate t 1 := by
  let L : List ℕ := (n - t) :: List.replicate t 1
  have hperm : ((hookContentPartition n t ht).parts.sort (· ≥ ·)).Perm L := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    change (n - t) ::ₘ Multiset.replicate t 1 = ↑((n - t) :: List.replicate t 1)
    rw [← Multiset.coe_replicate, Multiset.cons_coe]
  refine hperm.eq_of_pairwise' ((hookContentPartition n t ht).parts.pairwise_sort (· ≥ ·)) ?_
  rw [List.pairwise_cons]
  refine ⟨fun a ha ↦ ?_, List.pairwise_replicate.mpr (Or.inr le_rfl)⟩
  rw [List.mem_replicate] at ha
  omega

private theorem kostkaNumber_hookContentPartition_pos {n t : ℕ} (ht : t < n)
    (μ : n.Partition) (hrow : (YoungDiagram.ofPartition μ).rowLen 0 = n - t) :
    0 < TauCeti.kostkaNumber μ (hookContentPartition n t ht) := by
  classical
  let D := YoungDiagram.ofPartition μ
  let rem : Finset (ℕ × ℕ) := D.cells.filter fun c ↦ 1 ≤ c.1
  have hrow0_card : (D.cells.filter fun c ↦ c.1 = 0).card = n - t := by
    have heq : D.cells.filter (fun c ↦ c.1 = 0) =
        (Finset.range (D.rowLen 0)).image (fun j ↦ (0, j)) := by
      ext ⟨r, j⟩
      simp only [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
        Finset.mem_image, Finset.mem_range]
      refine ⟨fun ⟨hmem, hr0⟩ ↦ ⟨j, hr0 ▸ hmem, by simp [hr0]⟩, ?_⟩
      rintro ⟨j', hj', hpair⟩
      cases hpair
      exact ⟨hj', rfl⟩
    rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ by injection h),
      Finset.card_range, hrow]
  have hrem_card : rem.card = t := by
    have hpart : D.cells = (D.cells.filter fun c ↦ c.1 = 0) ∪ rem := by
      ext c
      simp only [rem, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hc ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      by_cases hc0 : c.1 = 0
      · exact Or.inl ⟨hc, hc0⟩
      · exact Or.inr ⟨hc, by omega⟩
    have hdisj :=
      (Finset.disjoint_filter (s := D.cells) (p := fun c ↦ c.1 = 0) (q := fun c ↦ 1 ≤ c.1)).mpr
        fun _ _ hc0 hc1 ↦ by omega
    have htot : D.cells.card = n := YoungDiagram.card_ofPartition μ
    have hsum := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj, htot, hrow0_card] at hsum
    dsimp only [rem] at hsum ⊢
    omega
  let key (c : ℕ × ℕ) : ℕ := c.1 * (n + 1) + c.2
  have hkey_inj : ∀ a ∈ D.cells, ∀ b ∈ D.cells, key a = key b → a = b := by
    intro ⟨r₁, c₁⟩ ha ⟨r₂, c₂⟩ hb hk
    have hc₁ : c₁ < n + 1 := by
      have hlt : c₁ < D.rowLen r₁ := D.mem_iff_lt_rowLen.mp ((D.mem_cells _).mp ha)
      have hle : D.rowLen r₁ ≤ n - t := hrow ▸ D.rowLen_anti 0 r₁ (Nat.zero_le _)
      omega
    have hc₂ : c₂ < n + 1 := by
      have hlt : c₂ < D.rowLen r₂ := D.mem_iff_lt_rowLen.mp ((D.mem_cells _).mp hb)
      have hle : D.rowLen r₂ ≤ n - t := hrow ▸ D.rowLen_anti 0 r₂ (Nat.zero_le _)
      omega
    dsimp only [key] at hk
    have hr : r₁ = r₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · nlinarith [Nat.mul_le_mul_right (n + 1) hlt]
      · nlinarith [Nat.mul_le_mul_right (n + 1) hgt]
    subst hr
    exact Prod.ext rfl (by omega)
  let rank (c : ℕ × ℕ) : ℕ := 1 + (rem.filter fun d ↦ key d < key c).card
  have hrank_lt_of_key_lt : ∀ a ∈ rem, ∀ b ∈ rem, key a < key b → rank a < rank b := by
    intro a ha b hb hlt
    have hssub : (rem.filter fun d ↦ key d < key a) ⊂ (rem.filter fun d ↦ key d < key b) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨a, Finset.mem_filter.mpr ⟨ha, hlt⟩, fun h ↦ (Finset.mem_filter.mp h).2.false⟩
      · exact fun d hd ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1,
          (Finset.mem_filter.mp hd).2.trans hlt⟩
    exact Nat.add_lt_add_left (Finset.card_lt_card hssub) 1
  let entry (i j : ℕ) : ℕ := if (i, j) ∈ D then (if i = 0 then 0 else rank (i, j)) else 0
  let T : SemistandardYoungTableau D :=
    { entry := entry
      row_weak' := fun {i j₁ j₂} hj hmem2 ↦ by
        have hmem1 : (i, j₁) ∈ D := D.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, hj.le⟩) hmem2
        simp only [entry, hmem1, hmem2, ite_true]
        by_cases hi : i = 0
        · simp [hi]
        · simp only [hi, ite_false]
          exact (hrank_lt_of_key_lt _ (Finset.mem_filter.mpr ⟨(D.mem_cells _).mpr hmem1, by omega⟩)
            _ (Finset.mem_filter.mpr ⟨(D.mem_cells _).mpr hmem2, by omega⟩)
            (by
              dsimp only [key]
              omega)).le
      col_strict' := fun {i₁ i₂ j} hi hmem2 ↦ by
        have hmem1 : (i₁, j) ∈ D := D.isLowerSet (Prod.mk_le_mk.mpr ⟨hi.le, le_rfl⟩) hmem2
        have hi2 : i₂ ≠ 0 := by omega
        simp only [entry, hmem1, hmem2, ite_true, hi2, ite_false]
        by_cases hi1 : i₁ = 0
        · simp only [hi1, ite_true, rank]
          omega
        · simp only [hi1, ite_false]
          exact hrank_lt_of_key_lt _ (Finset.mem_filter.mpr ⟨(D.mem_cells _).mpr hmem1, by omega⟩)
            _ (Finset.mem_filter.mpr ⟨(D.mem_cells _).mpr hmem2, by omega⟩) (by
              dsimp only [key]
              have hmul : i₁ * (n + 1) < i₂ * (n + 1) := Nat.mul_lt_mul_of_pos_right hi (by omega)
              omega)
      zeros' := fun {_ _} hnot ↦ by simp [entry, hnot] }
  have hT_entry (r j : ℕ) : T r j = entry r j := rfl
  let ν := hookContentPartition n t ht
  have hν_rowLen (k : ℕ) : (YoungDiagram.ofPartition ν).rowLen k =
      if k = 0 then n - t else if k ≤ t then 1 else 0 := by
    rw [YoungDiagram.rowLen_ofPartition, sort_parts_hookContentPartition ht]
    rcases k with _ | k'
    · simp
    · simp only [Nat.succ_ne_zero, ite_false]
      by_cases hk' : k' < t
      · rw [ite_eq_left (by omega)]
        simp [hk']
      · rw [ite_eq_right (by omega)]
        simp [hk']
  have hrank_mem : ∀ c ∈ rem, rank c ∈ Finset.Icc 1 t := fun c hc ↦ by
    rw [Finset.mem_Icc]
    have hlt_card : (rem.filter fun d ↦ key d < key c).card < rem.card :=
      Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨c, hc, by simp⟩)
    rw [hrem_card] at hlt_card
    dsimp only [rank]
    omega
  have hrank_inj : Set.InjOn rank (rem : Set (ℕ × ℕ)) := fun a ha b hb heq ↦ by
    rw [Finset.mem_coe] at ha hb
    rcases lt_trichotomy (key a) (key b) with hlt | heqk | hgt
    · exact absurd heq (hrank_lt_of_key_lt a ha b hb hlt).ne
    · exact hkey_inj a (Finset.mem_of_mem_filter a ha) b (Finset.mem_of_mem_filter b hb) heqk
    · exact absurd heq (hrank_lt_of_key_lt b hb a ha hgt).ne'
  have hrank_img : rem.image rank = Finset.Icc 1 t := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
      exact hrank_mem c hc
    · rw [Finset.card_image_of_injOn hrank_inj, hrem_card, Nat.card_Icc]
      omega
  have hcontent (k : ℕ) : T.content k = (YoungDiagram.ofPartition ν).rowLen k := by
    rw [SemistandardYoungTableau.content_apply, hν_rowLen]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [ite_true]
      have hfilt : (D.cells.filter fun c ↦ T c.1 c.2 = 0) = D.cells.filter fun c ↦ c.1 = 0 := by
        ext ⟨r, j⟩
        simp only [Finset.mem_filter, YoungDiagram.mem_cells, hT_entry]
        refine ⟨fun ⟨hm, hT⟩ ↦ ⟨hm, ?_⟩, fun ⟨hm, hr0⟩ ↦ ⟨hm, by simp [entry, hr0]⟩⟩
        simp only [entry, hm, ite_true] at hT
        by_cases hr0 : r = 0
        · exact hr0
        · simp only [hr0, ite_false, rank] at hT
          omega
      rw [hfilt, hrow0_card]
    · simp only [hk0, ite_false]
      have hfilt : (D.cells.filter fun c ↦ T c.1 c.2 = k) = rem.filter fun c ↦ rank c = k := by
        ext ⟨r, j⟩
        simp only [rem, Finset.mem_filter, YoungDiagram.mem_cells, hT_entry]
        refine ⟨fun ⟨hm, hT⟩ ↦ ?_, fun ⟨⟨hm, hr1⟩, hrk⟩ ↦ ⟨hm, ?_⟩⟩
        · simp only [entry, hm, ite_true] at hT
          by_cases hr0 : r = 0
          · simp only [hr0, ite_true] at hT
            exact absurd hT.symm hk0
          · simp only [hr0, ite_false] at hT
            exact ⟨⟨hm, by omega⟩, hT⟩
        · have hr0 : r ≠ 0 := by omega
          simp [entry, hm, hr0, hrk]
      rw [hfilt]
      by_cases hkt : k ≤ t
      · simp only [hkt, ite_true]
        have hk_mem : k ∈ rem.image rank := by
          rw [hrank_img, Finset.mem_Icc]
          omega
        obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hk_mem
        have hsing : (rem.filter fun c ↦ rank c = rank c₀) = {c₀} := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨hc, heq⟩ ↦ hrank_inj hc hc₀ heq, fun h ↦ ⟨h ▸ hc₀, congrArg rank h⟩⟩
        rw [hsing, Finset.card_singleton]
      · simp only [hkt, ite_false, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c hc heq
        have hmem := Finset.mem_Icc.mp (hrank_mem c hc)
        omega
  exact Nat.pos_of_ne_zero (TauCeti.kostkaNumber_ne_zero_iff.mpr ⟨T, funext hcontent⟩)

private theorem char_embeddingPerm_eq_char_hookContent {n t : ℕ} (ht : t < n)
    (σ : Equiv.Perm (Fin n)) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin t ↪ Fin n))
      (ContRepresentation.ofPerm (embeddingPermHom (Fin t) (Fin n)) σ).toLinearMap =
      algebraMap ℚ ℂ ((TauCeti.permutationModule (R := ℚ)
        (hookContentPartition n t ht)).ρ.character σ) := by
  classical
  let ν := hookContentPartition n t ht
  let W := EuclideanSpace ℂ (Fin t ↪ Fin n)
  let πW := ContRepresentation.ofPerm (embeddingPermHom (Fin t) (Fin n))
  let b := EuclideanSpace.basisFun (Fin t ↪ Fin n) ℂ
  have htrace : LinearMap.trace ℂ W (πW σ).toLinearMap =
      (Nat.card {x : Fin t ↪ Fin n // embeddingPermHom (Fin t) (Fin n) σ x = x} : ℂ) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
    have hdiag (x : Fin t ↪ Fin n) :
        LinearMap.toMatrix b.toBasis b.toBasis (πW σ).toLinearMap x x =
          if embeddingPermHom (Fin t) (Fin n) σ x = x then 1 else 0 := by
      rw [LinearMap.toMatrix_apply]
      change (b.repr (πW σ (b x))).ofLp x = _
      rw [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
        ContRepresentation.ofPerm_apply_apply]
      by_cases hfix : embeddingPermHom (Fin t) (Fin n) σ x = x
      · have hsymm : (embeddingPermHom (Fin t) (Fin n) σ).symm x = x :=
          (Equiv.symm_apply_eq _).mpr hfix.symm
        simp [hfix, hsymm, EuclideanSpace.single]
      · have hsymm : (embeddingPermHom (Fin t) (Fin n) σ).symm x ≠ x := fun heq ↦
          hfix ((Equiv.symm_apply_eq _).mp heq).symm
        simp [hfix, hsymm, EuclideanSpace.single]
    simp_rw [Matrix.diag_apply, hdiag]
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsort_eq : (ν.parts.sort (· ≥ ·)) = (n - t) :: List.replicate t 1 :=
    sort_parts_hookContentPartition ht
  have hlen : (ν.parts.sort (· ≥ ·)).length = t + 1 := by simp [hsort_eq]
  have hidx (i : Fin t) : i.val + 1 < (ν.parts.sort (· ≥ ·)).length := by omega
  have hpart_succ (i : Fin t) : (ν.parts.sort (· ≥ ·)).get ⟨i.val + 1, hidx i⟩ = 1 := by
    have hget : ∀ (L : List ℕ) (hL : L = (n - t) :: List.replicate t 1)
        (hlt : i.val + 1 < L.length), L.get ⟨i.val + 1, hlt⟩ = 1 := by
      rintro _ rfl hlt
      simp
    exact hget _ hsort_eq (hidx i)
  have hpart_pos (i : Fin t) : 0 < (ν.parts.sort (· ≥ ·)).get ⟨i.val + 1, hidx i⟩ := by
    rw [hpart_succ i]
    omega
  let x₀ : Fin t ↪ Fin n :=
    { toFun := fun i ↦ TauCeti.youngBlocksEquiv ν ⟨⟨i.val + 1, hidx i⟩, ⟨0, hpart_pos i⟩⟩
      inj' := fun i₁ i₂ heq ↦ by
        have hinj := (TauCeti.youngBlocksEquiv ν).injective heq
        have hval : i₁.val + 1 = i₂.val + 1 := congrArg Fin.val (congrArg Sigma.fst hinj)
        exact Fin.ext (by omega) }
  have hx₀_block (i : Fin t) : (TauCeti.youngBlock ν (x₀ i) : ℕ) = i.val + 1 :=
    congrArg Fin.val (TauCeti.youngBlock_youngBlocksEquiv ν
      ⟨⟨i.val + 1, hidx i⟩, ⟨0, hpart_pos i⟩⟩)
  have hunique_in_block (i : Fin t) (y : Fin n)
      (hy : (TauCeti.youngBlock ν y : ℕ) = i.val + 1) : y = x₀ i := by
    obtain ⟨⟨k, loc⟩, rfl⟩ := (TauCeti.youngBlocksEquiv ν).surjective y
    rw [TauCeti.youngBlock_youngBlocksEquiv] at hy
    have hk : k = ⟨i.val + 1, hidx i⟩ := Fin.ext hy
    subst hk
    have hloc : loc = ⟨0, hpart_pos i⟩ :=
      Fin.ext (Nat.lt_one_iff.mp (loc.isLt.trans_eq (hpart_succ i)))
    subst hloc
    rfl
  have hmem_youngSubgroup (h : Equiv.Perm (Fin n)) :
      h ∈ TauCeti.youngSubgroup ν ↔ ∀ i : Fin t, h (x₀ i) = x₀ i := by
    rw [TauCeti.youngSubgroup_eq_fiberSubgroup, TauCeti.mem_fiberSubgroup]
    refine ⟨fun hfib i ↦ hunique_in_block i (h (x₀ i)) ?_, fun hfix y ↦ ?_⟩
    · rw [hfib (x₀ i), hx₀_block i]
    · by_cases hb0 : (TauCeti.youngBlock ν y : ℕ) = 0
      · have hhy0 : (TauCeti.youngBlock ν (h y) : ℕ) = 0 := by
          by_contra hne0
          have hlt_len : (TauCeti.youngBlock ν (h y) : ℕ) < t + 1 :=
            hlen ▸ (TauCeti.youngBlock ν (h y)).isLt
          let idx : Fin t := ⟨(TauCeti.youngBlock ν (h y) : ℕ) - 1, by omega⟩
          have hidx1 : (TauCeti.youngBlock ν (h y) : ℕ) = idx.val + 1 := by
            dsimp only [idx]
            omega
          have heq_x := hunique_in_block idx (h y) hidx1
          rw [← hfix idx] at heq_x
          have hby := hx₀_block idx
          rw [← h.injective heq_x, hb0] at hby
          omega
        exact Fin.ext (hhy0.trans hb0.symm)
      · have hlt_len : (TauCeti.youngBlock ν y : ℕ) < t + 1 :=
          hlen ▸ (TauCeti.youngBlock ν y).isLt
        let idx : Fin t := ⟨(TauCeti.youngBlock ν y : ℕ) - 1, by omega⟩
        have hidx1 : (TauCeti.youngBlock ν y : ℕ) = idx.val + 1 := by
          dsimp only [idx]
          omega
        rw [hunique_in_block idx y hidx1, hfix idx]
  let φ_quot : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup ν → (Fin t ↪ Fin n) := fun q ↦
    Quotient.liftOn' q (fun g ↦ embeddingPermHom (Fin t) (Fin n) g x₀) fun g₁ g₂ hrel ↦ by
      rw [QuotientGroup.leftRel_apply, hmem_youngSubgroup] at hrel
      refine Function.Embedding.ext fun i ↦ ?_
      have hi : (g₁⁻¹ * g₂) (x₀ i) = x₀ i := hrel i
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq] at hi
      exact hi.symm
  have hφ_inj : Function.Injective φ_quot := fun q₁ q₂ heq ↦ by
    refine Quotient.inductionOn₂ q₁ q₂ (fun g₁ g₂ h ↦ ?_) heq
    rw [Quotient.eq'', QuotientGroup.leftRel_apply, hmem_youngSubgroup]
    intro i
    have hi : g₁ (x₀ i) = g₂ (x₀ i) := DFunLike.congr_fun h i
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, hi]
  have hcard_eq : Fintype.card (Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup ν) =
      Fintype.card (Fin t ↪ Fin n) := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, TauCeti.youngSubgroup_index,
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    have hprod : (ν.parts.map Nat.factorial).prod = (n - t).factorial := by
      dsimp only [ν, hookContentPartition]
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_replicate, Nat.factorial_one,
        Multiset.prod_replicate, one_pow, mul_one]
    rw [hprod, Nat.descFactorial_eq_div (by omega)]
  let eqv_set : (Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup ν) ≃ (Fin t ↪ Fin n) :=
    Equiv.ofBijective φ_quot
      ((Fintype.bijective_iff_injective_and_card φ_quot).mpr ⟨hφ_inj, hcard_eq⟩)
  have heqv_act (q : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup ν) :
      eqv_set (σ • q) = embeddingPermHom (Fin t) (Fin n) σ (eqv_set q) := by
    refine QuotientGroup.induction_on q fun g ↦ ?_
    change embeddingPermHom (Fin t) (Fin n) (σ * g) x₀ =
      embeddingPermHom (Fin t) (Fin n) σ (embeddingPermHom (Fin t) (Fin n) g x₀)
    rw [map_mul]
    rfl
  let eqv_fix : {q : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup ν // σ • q = q} ≃
      {x : Fin t ↪ Fin n // embeddingPermHom (Fin t) (Fin n) σ x = x} :=
    { toFun := fun ⟨q, hq⟩ ↦ ⟨eqv_set q, by rw [← heqv_act q, hq]⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨eqv_set.symm x, eqv_set.injective (by
        rw [heqv_act, eqv_set.apply_symm_apply, hx])⟩
      left_inv := fun ⟨q, _⟩ ↦ Subtype.ext (eqv_set.symm_apply_apply q)
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (eqv_set.apply_symm_apply x) }
  rw [htrace, TauCeti.char_permutationModule, map_natCast, Nat.card_congr eqv_fix.symm]

/-- Equivariant linear isometry embedding any nontrivial unitary Specht module of first-row
depth `t = n - rowLen 0` into `(ofPerm (embeddingPermHom (Fin t) (Fin n))).invariantsᗮ`. -/
theorem exists_specht_isometry_embeddingPerm {n t : ℕ} (ht : t < n)
    {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U] [Nontrivial U]
    (π : ContRepresentation ℂ (Equiv.Perm (Fin n)) U) (hπ : π.IsUnitary)
    (hirr : ∀ W : Submodule ℂ U, (∀ g, ∀ w ∈ W, π g w ∈ W) → W = ⊥ ∨ W = ⊤)
    {μ : n.Partition} (hμ : μ ≠ Nat.Partition.indiscrete n)
    (hchar : ∀ σ : Equiv.Perm (Fin n),
      LinearMap.trace ℂ U (π σ).toLinearMap = (TauCeti.spechtChar μ σ : ℂ))
    (hrow : (YoungDiagram.ofPartition μ).rowLen 0 = n - t) :
    ∃ Φ : U →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin t ↪ Fin n),
      (∀ (g : Equiv.Perm (Fin n)) (u : U),
        Φ (π g u) = ContRepresentation.ofPerm (embeddingPermHom (Fin t) (Fin n)) g (Φ u)) ∧
      (∀ u : U,
        Φ u ∈ (ContRepresentation.ofPerm (embeddingPermHom (Fin t) (Fin n))).invariantsᗮ) := by
  let _ : Invertible (Nat.card (Equiv.Perm (Fin n)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let ν := hookContentPartition n t ht
  let W := EuclideanSpace ℂ (Fin t ↪ Fin n)
  let πW := ContRepresentation.ofPerm (embeddingPermHom (Fin t) (Fin n))
  have hπW : πW.IsUnitary := ContRepresentation.isUnitary_ofPerm _
  let ρU := π.toRepresentation ℂ (Equiv.Perm (Fin n)) U
  let ρW := πW.toRepresentation ℂ (Equiv.Perm (Fin n)) W
  have hpair := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρU ρW
  have hsum_eq : (∑ g : Equiv.Perm (Fin n), ρW.character g * ρU.character g⁻¹) =
      (n.factorial : ℂ) * (TauCeti.kostkaNumber μ ν : ℂ) := by
    have hterm (g : Equiv.Perm (Fin n)) :
        ρW.character g * ρU.character g⁻¹ =
          algebraMap ℚ ℂ ((TauCeti.spechtChar μ g : ℚ) *
            (TauCeti.permutationModule (R := ℚ) ν).ρ.character g) := by
      have hg_inv : TauCeti.spechtChar μ g⁻¹ = TauCeti.spechtChar μ g :=
        TauCeti.spechtChar_eq_of_isConj μ
          (Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv g))
      change LinearMap.trace ℂ W (πW g).toLinearMap *
        LinearMap.trace ℂ U (π g⁻¹).toLinearMap = _
      rw [char_embeddingPerm_eq_char_hookContent ht g, hchar g⁻¹, hg_inv, map_mul,
        map_intCast, mul_comm]
    simp_rw [hterm]
    rw [← map_sum, TauCeti.sum_spechtChar_mul_char_permutationModule, map_mul,
      map_natCast, map_natCast]
  have hcard_fac : (Nat.card (Equiv.Perm (Fin n)) : ℂ) = (n.factorial : ℂ) := by
    rw [Nat.card_perm, Nat.card_fin]
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  rw [hsum_eq, hcard_fac, inv_mul_cancel_left₀ hfac_ne] at hpair
  have hfinrank_eq : Module.finrank ℂ (ρU.IntertwiningMap ρW) = TauCeti.kostkaNumber μ ν := by
    exact_mod_cast hpair.symm
  obtain ⟨Φ, hΦ_eqv⟩ := ContRepresentation.exists_linearIsometry_of_finrank_intertwiningMap_pos
    π hπ hirr πW hπW (hfinrank_eq ▸ kostkaNumber_hookContentPartition_pos ht μ hrow)
  have hbot_U : π.invariants = ⊥ := invariants_eq_bot_of_specht_ne_indiscrete π hirr hμ hchar
  refine ⟨Φ, hΦ_eqv, fun u ↦ (Submodule.mem_orthogonal _ _).mpr fun y hy ↦ ?_⟩
  have hsum_U : (∑ g : Equiv.Perm (Fin n), π g u) = 0 := by
    have hmem : (∑ g : Equiv.Perm (Fin n), π g u) ∈ π.invariants := fun σ ↦ by
      rw [map_sum, Finset.sum_congr rfl fun g _ ↦ (apply_mul_apply π σ g u).symm]
      exact Fintype.sum_equiv (Equiv.mulLeft σ)
        (fun g : Equiv.Perm (Fin n) ↦ π (σ * g) u)
        (fun g : Equiv.Perm (Fin n) ↦ π g u) (fun _ ↦ rfl)
    rw [hbot_U] at hmem
    exact (Submodule.mem_bot ℂ).mp hmem
  have hsum_W : (∑ g : Equiv.Perm (Fin n), πW g (Φ u)) = 0 := by
    have hmap : Φ (∑ g : Equiv.Perm (Fin n), π g u) = ∑ g : Equiv.Perm (Fin n), πW g (Φ u) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun g _ ↦ hΦ_eqv g u
    rw [hsum_U, map_zero] at hmap
    exact hmap.symm
  have hinner_sum : (Fintype.card (Equiv.Perm (Fin n)) : ℂ) * ⟪y, Φ u⟫_ℂ = 0 := by
    have hterm (g : Equiv.Perm (Fin n)) : ⟪y, πW g (Φ u)⟫_ℂ = ⟪y, Φ u⟫_ℂ := by
      conv_lhs => rw [← hy g]
      exact isUnitary_inner_map hπW g y (Φ u)
    calc
      (Fintype.card (Equiv.Perm (Fin n)) : ℂ) * ⟪y, Φ u⟫_ℂ =
          ∑ g : Equiv.Perm (Fin n), ⟪y, πW g (Φ u)⟫_ℂ := by
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ⟪y, ∑ g : Equiv.Perm (Fin n), πW g (Φ u)⟫_ℂ := (inner_sum _ _ _).symm
      _ = 0 := by rw [hsum_W, inner_zero_right]
  exact (mul_eq_zero.mp hinner_sum).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Alternating-equivariant linear isometry embedding any unitary Specht module of first-column
depth `t = n - colLen 0` (`1 ≤ t < n`) into
`(ofPerm (embeddingPermHom (Fin t) (Fin n))).invariantsᗮ` via sign twist. -/
theorem exists_specht_alternating_isometry_embeddingPerm {n t : ℕ} (ht_pos : 1 ≤ t)
    (ht : t < n) {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [FiniteDimensional ℂ U] [Nontrivial U]
    (π : ContRepresentation ℂ (Equiv.Perm (Fin n)) U) (hπ : π.IsUnitary)
    (hirr : ∀ W : Submodule ℂ U, (∀ g, ∀ w ∈ W, π g w ∈ W) → W = ⊥ ∨ W = ⊤)
    {μ : n.Partition}
    (hchar : ∀ σ : Equiv.Perm (Fin n),
      LinearMap.trace ℂ U (π σ).toLinearMap = (TauCeti.spechtChar μ σ : ℂ))
    (hcol : (YoungDiagram.ofPartition μ).colLen 0 = n - t) :
    ∃ Φ : U →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin t ↪ Fin n),
      (∀ (g : Equiv.Perm (Fin n)), Equiv.Perm.sign g = 1 → ∀ u : U,
        Φ (π g u) = ContRepresentation.ofPerm (embeddingPermHom (Fin t) (Fin n)) g (Φ u)) ∧
      (∀ u : U,
        Φ u ∈ (ContRepresentation.ofPerm (embeddingPermHom (Fin t) (Fin n))).invariantsᗮ) := by
  let signC (σ : Equiv.Perm (Fin n)) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hsign_norm (σ : Equiv.Perm (Fin n)) : ‖signC σ‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · simp [signC, hs]
    · simp [signC, hs]
  have hsign_ne (σ : Equiv.Perm (Fin n)) : signC σ ≠ 0 := fun h0 ↦ by
    have hn := hsign_norm σ
    rw [h0, norm_zero] at hn
    norm_num at hn
  let π' : ContRepresentation ℂ (Equiv.Perm (Fin n)) U :=
    ContRepresentation.ofMonoidHom
      { toFun := fun σ ↦ signC σ • π σ
        map_one' := by simp [signC]
        map_mul' := fun a b ↦ by
          ext u
          change signC (a * b) • π (a * b) u = signC a • π a (signC b • π b u)
          simp only [signC, map_mul, Units.val_mul, Int.cast_mul, ContinuousLinearMap.mul_def,
            ContinuousLinearMap.comp_apply, map_smul, smul_smul] }
  have hπ'_apply (σ : Equiv.Perm (Fin n)) (u : U) : π' σ u = signC σ • π σ u := rfl
  have hπ'_unit : π'.IsUnitary :=
    (ContRepresentation.isUnitary_iff_norm_map _).mpr fun σ u ↦ by
      rw [hπ'_apply, norm_smul, hsign_norm σ, one_mul, hπ.norm_map]
  have hirr' : ∀ W : Submodule ℂ U, (∀ g, ∀ w ∈ W, π' g w ∈ W) → W = ⊥ ∨ W = ⊤ :=
    fun W hW ↦ hirr W fun g w hw ↦ by
      have hsmul := W.smul_mem (signC g)⁻¹ (hW g w hw)
      rwa [hπ'_apply, inv_smul_smul₀ (hsign_ne g)] at hsmul
  have hchar' (σ : Equiv.Perm (Fin n)) :
      LinearMap.trace ℂ U (π' σ).toLinearMap = (TauCeti.spechtChar μ.conjugate σ : ℂ) := by
    have hlin : (π' σ).toLinearMap = signC σ • (π σ).toLinearMap := rfl
    rw [hlin, map_smul, hchar σ, smul_eq_mul, TauCeti.spechtChar_conjugate, Int.cast_mul]
  have hrow' : (YoungDiagram.ofPartition μ.conjugate).rowLen 0 = n - t := by
    rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose, hcol]
  have hμ'_ne : μ.conjugate ≠ Nat.Partition.indiscrete n := fun heq ↦ by
    let D_ind := YoungDiagram.ofPartition (Nat.Partition.indiscrete n)
    have hle : D_ind.colLen 0 ≤ 1 := YoungDiagram.colLen_ofPartition_indiscrete_le_one n
    have hr0_eq : D_ind.cells = (Finset.range (D_ind.rowLen 0)).image (fun j ↦ (0, j)) := by
      ext ⟨r, j⟩
      simp only [YoungDiagram.mem_cells, Finset.mem_image, Finset.mem_range]
      refine ⟨fun hm ↦ ?_, ?_⟩
      · have hlt_col : r < D_ind.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
          (D_ind.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le j⟩) hm)
        have hr0 : r = 0 := by omega
        subst hr0
        exact ⟨j, YoungDiagram.mem_iff_lt_rowLen.mp hm, rfl⟩
      · rintro ⟨j', hj', hpair⟩
        cases hpair
        exact YoungDiagram.mem_iff_lt_rowLen.mpr hj'
    have hcard := congrArg Finset.card hr0_eq
    have htot : D_ind.cells.card = n := YoungDiagram.card_ofPartition (Nat.Partition.indiscrete n)
    rw [htot, Finset.card_image_of_injective _ (fun a b h ↦ by injection h),
      Finset.card_range] at hcard
    rw [heq] at hrow'
    change D_ind.rowLen 0 = n - t at hrow'
    omega
  obtain ⟨Φ, hΦ_eqv, hΦ_orth⟩ :=
    exists_specht_isometry_embeddingPerm ht π' hπ'_unit hirr' hμ'_ne hchar' hrow'
  refine ⟨Φ, fun g hg u ↦ ?_, hΦ_orth⟩
  have hg1 : signC g = 1 := by simp [signC, hg]
  have hact : π g u = π' g u := by rw [hπ'_apply, hg1, one_smul]
  rw [hact]
  exact hΦ_eqv g u

/-- Every odd permutation displaces every vector in the `1`-dimensional sign Specht module
(`colLen 0 = n`) by `2 * ‖u‖`. -/
theorem norm_sub_eq_two_of_colLen_eq_of_sign_neg {n : ℕ} (hn : 2 ≤ n)
    {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    (π : ContRepresentation ℂ (Equiv.Perm (Fin n)) U) {μ : n.Partition}
    (hchar : ∀ σ : Equiv.Perm (Fin n),
      LinearMap.trace ℂ U (π σ).toLinearMap = (TauCeti.spechtChar μ σ : ℂ))
    (hdim : Module.finrank ℂ U = TauCeti.standardCount (YoungDiagram.ofPartition μ))
    (hcol : (YoungDiagram.ofPartition μ).colLen 0 = n)
    {g : Equiv.Perm (Fin n)} (hg : Equiv.Perm.sign g = -1) (u : U) :
    ‖π g u - u‖ = 2 * ‖u‖ := by
  let D := YoungDiagram.ofPartition μ
  have hrow_le_one : D.rowLen 0 ≤ 1 := by
    by_contra! hgt
    have hm01 : (0, 1) ∈ D := D.mem_iff_lt_rowLen.mpr (by omega)
    let col0 : Finset (ℕ × ℕ) := (Finset.range n).image fun i ↦ (i, 0)
    have hsub : Insert.insert (0, 1) col0 ⊆ D.cells := fun x hx ↦ by
      rw [D.mem_cells]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hm01
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx'
        rw [Finset.mem_range, ← hcol] at hi
        exact D.mem_iff_lt_colLen.mpr hi
    have hnot : (0, 1) ∉ col0 := fun hm ↦ by
      obtain ⟨i, _, hpair⟩ := Finset.mem_image.mp hm
      injection hpair with _ h01
      omega
    have hcard_gt : n + 1 ≤ D.cells.card := by
      calc
        n + 1 = (Insert.insert (0, 1) col0).card := by
          rw [Finset.card_insert_of_notMem hnot,
            Finset.card_image_of_injective _ (fun a b h ↦ by injection h), Finset.card_range]
        _ ≤ D.cells.card := Finset.card_le_card hsub
    have hcard_eq : D.cells.card = n := YoungDiagram.card_ofPartition μ
    omega
  have hdim1 : Module.finrank ℂ U = 1 := by
    have htr_col : D.transpose.colLen 0 ≤ 1 := YoungDiagram.colLen_transpose D 0 ▸ hrow_le_one
    rw [hdim, ← TauCeti.standardCount_transpose D,
      TauCeti.standardCount_eq_one_of_colLen_le_one htr_col]
  have hconj_ind : μ.conjugate = Nat.Partition.indiscrete n := by
    have hrow_conj : (YoungDiagram.ofPartition μ.conjugate).rowLen 0 = n := by
      rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose, hcol]
    have hlen_pos : 0 < (μ.conjugate.parts.sort (· ≥ ·)).length := by
      rw [Multiset.length_sort]
      exact Multiset.card_pos.mpr fun hemp ↦ by
        have hsum := μ.conjugate.parts_sum
        rw [hemp, Multiset.sum_zero] at hsum
        omega
    have hn_mem : n ∈ μ.conjugate.parts := by
      have hget0 : (μ.conjugate.parts.sort (· ≥ ·))[0] = n := by
        rwa [YoungDiagram.rowLen_ofPartition, List.getD_eq_getElem _ _ hlen_pos] at hrow_conj
      have hmem0 : (μ.conjugate.parts.sort (· ≥ ·))[0] ∈ μ.conjugate.parts.sort (· ≥ ·) :=
        List.getElem_mem hlen_pos
      rwa [hget0, Multiset.mem_sort] at hmem0
    have herase : μ.conjugate.parts.erase n = 0 := by
      by_contra hne
      obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hne
      have hp_pos : 0 < p := μ.conjugate.parts_pos (Multiset.mem_of_mem_erase hp)
      have hsum := μ.conjugate.parts_sum
      rw [← Multiset.cons_erase hn_mem, Multiset.sum_cons] at hsum
      have hle : p ≤ (μ.conjugate.parts.erase n).sum := Multiset.le_sum_of_mem hp
      omega
    refine Nat.Partition.ext ?_
    rw [← Multiset.cons_erase hn_mem, herase, Nat.Partition.indiscrete_parts (by omega)]
    rfl
  let b := stdOrthonormalBasis ℂ U
  let i₀ : Fin (Module.finrank ℂ U) := ⟨0, by omega⟩
  have huniq : ∀ j : Fin (Module.finrank ℂ U), j = i₀ := fun _ ↦ Fin.ext (by omega)
  have htr_g : LinearMap.trace ℂ U (π g).toLinearMap = (-1 : ℂ) := by
    have h1 : TauCeti.spechtChar μ.conjugate g = 1 := by
      rw [hconj_ind, TauCeti.spechtChar_indiscrete]
    rw [TauCeti.spechtChar_conjugate, hg] at h1
    have hspecht : TauCeti.spechtChar μ g = -1 := by
      simp at h1
      omega
    rw [hchar g, hspecht, Int.cast_neg, Int.cast_one]
  have huniv : (Finset.univ : Finset (Fin (Module.finrank ℂ U))) = {i₀} := by
    ext j
    simp [huniq j]
  have hentry : LinearMap.toMatrix b.toBasis b.toBasis (π g).toLinearMap i₀ i₀ = -1 := by
    have htr_single : LinearMap.trace ℂ U (π g).toLinearMap =
        LinearMap.toMatrix b.toBasis b.toBasis (π g).toLinearMap i₀ i₀ := by
      rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace, huniv, Finset.sum_singleton,
        Matrix.diag_apply]
    exact htr_single.symm.trans htr_g
  have hact_neg : π g u = -u := by
    have hu_exp : u = b.repr u i₀ • b i₀ := by
      have hrepr := (b.sum_repr u).symm
      rwa [huniv, Finset.sum_singleton] at hrepr
    have hbi₀ : π g (b i₀) = -b i₀ := by
      have hgb := (b.sum_repr (π g (b i₀))).symm
      rw [huniv, Finset.sum_singleton] at hgb
      rw [LinearMap.toMatrix_apply] at hentry
      have hcoeff : b.repr (π g (b i₀)) i₀ = -1 := hentry
      rwa [hcoeff, neg_one_smul] at hgb
    conv_lhs => rw [hu_exp]
    rw [map_smul, hbi₀, smul_neg, ← hu_exp]
  have hneg2 : -u - u = (-2 : ℂ) • u := by module
  rw [hact_neg, hneg2, norm_smul]
  norm_num

/-! ### 2. Cube coordinate affine subgroups and tuple conjugation -/

private theorem vec_zmod2_add_self {n : Type*} (v : n → ZMod 2) : v + v = 0 := by
  ext i
  have h0 : ∀ x : ZMod 2, x + x = 0 := by decide
  exact h0 (v i)

private theorem blockTransvection_eq_piBlockTransvection {ι : Type*} {r : ℕ}
    (α β : Fin 3) (h : α ≠ β) (X : ι → Matrix (Fin r) (Fin r) (ZMod 2)) :
    Matrix.blockTransvection α β h X =
      Matrix.SpecialLinearGroup.piBlockTransvection (r := fun _ : ι ↦ r) α β h X := by
  funext i
  refine Subtype.ext (Matrix.ext fun p q ↦ ?_)
  rw [Matrix.blockTransvection_apply, Matrix.coe_singleBlockTransvection_apply,
    Matrix.SpecialLinearGroup.piBlockTransvection_apply,
    Matrix.SpecialLinearGroup.coe_blockTransvection, Matrix.add_apply, Matrix.of_apply]
  by_cases hpq : p.1 = q.1
  · by_cases hp2 : p.2 = q.2
    · have hp_eq : p = q := Prod.ext hpq hp2
      subst hp_eq
      simp
    · have hne : p ≠ q := fun h ↦ hp2 (congrArg Prod.snd h)
      simp [hpq, hp2, hne]
  · have hne : p ≠ q := fun h ↦ hpq (congrArg Prod.fst h)
    simp [hpq, hne]

/-- Universal `33`-step product block-transvection decomposition on
`SL(Fin 3 × Fin r, ZMod 2)^ι`. -/
theorem exists_piBlockTransvection_thirty_three {ι : Type*} {r : ℕ}
    (g : ι → Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)) :
    ∃ l : List (ι → Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)),
      l.length ≤ 33 ∧
      (∀ x ∈ l, x ∈ ⋃ (α : Fin 3) (β : Fin 3) (h : α ≠ β),
        Set.range (Matrix.SpecialLinearGroup.piBlockTransvection (r := fun _ : ι ↦ r) α β h)) ∧
      l.prod = g := by
  obtain ⟨l, hlen, hmem, hprod⟩ := Matrix.exists_list_blockTransvection_prod_eq g
  refine ⟨l, hlen, fun x hx ↦ ?_, hprod⟩
  obtain ⟨α, β, h, X, rfl⟩ := hmem x hx
  rw [blockTransvection_eq_piBlockTransvection]
  exact Set.mem_iUnion.mpr ⟨α, Set.mem_iUnion.mpr ⟨β, Set.mem_iUnion.mpr ⟨h, X, rfl⟩⟩⟩

/-- Canonical affine permutation action homomorphism of `ASL(n, ZMod 2)` on `n → ZMod 2`. -/
noncomputable def affPermHom {n : Type*} [Fintype n] [DecidableEq n] :
    (Multiplicative (n → ZMod 2) ⋊[Matrix.SpecialLinearGroup.mulVecAut]
      Matrix.SpecialLinearGroup n (ZMod 2)) →* Equiv.Perm (n → ZMod 2) where
  toFun x :=
    { toFun v := Multiplicative.toAdd x.left + (x.right : Matrix n n (ZMod 2)) *ᵥ v
      invFun v := ((x.right⁻¹ : Matrix.SpecialLinearGroup n (ZMod 2)) :
        Matrix n n (ZMod 2)) *ᵥ (Multiplicative.toAdd x.left + v)
      left_inv v := by
        dsimp only
        have hself : Multiplicative.toAdd x.left + Multiplicative.toAdd x.left = 0 :=
          funext fun i ↦ (by decide : ∀ z : ZMod 2, z + z = 0) _
        rw [← add_assoc, hself, zero_add, Matrix.mulVec_mulVec,
          ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
      right_inv v := by
        dsimp only
        have hself : Multiplicative.toAdd x.left + Multiplicative.toAdd x.left = 0 :=
          funext fun i ↦ (by decide : ∀ z : ZMod 2, z + z = 0) _
        rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, ← add_assoc, hself, zero_add] }
  map_one' := by
    ext v i
    change Multiplicative.toAdd (1 : Multiplicative (n → ZMod 2)) i +
      (((1 : Matrix.SpecialLinearGroup n (ZMod 2)) : Matrix n n (ZMod 2)) *ᵥ v) i = v i
    rw [toAdd_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Pi.zero_apply, zero_add]
  map_mul' x y := by
    ext v i
    change (Multiplicative.toAdd (x * y).left + ((x * y).right : Matrix n n (ZMod 2)) *ᵥ v) i =
      (Multiplicative.toAdd x.left + (x.right : Matrix n n (ZMod 2)) *ᵥ
        (Multiplicative.toAdd y.left + (y.right : Matrix n n (ZMod 2)) *ᵥ v)) i
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right, toAdd_mul,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← add_assoc]
    rfl

private theorem affPermHom_injective {n : Type*} [Fintype n] [DecidableEq n] :
    Function.Injective (affPermHom (n := n)) := fun x y hxy ↦ by
  have h0 : affPermHom x 0 = affPermHom y 0 := Equiv.congr_fun hxy 0
  change Multiplicative.toAdd x.left + (x.right : Matrix n n (ZMod 2)) *ᵥ 0 =
    Multiplicative.toAdd y.left + (y.right : Matrix n n (ZMod 2)) *ᵥ 0 at h0
  rw [Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, add_zero] at h0
  have hleft : x.left = y.left := Multiplicative.toAdd.injective h0
  have hmat : ∀ v : n → ZMod 2,
      (x.right : Matrix n n (ZMod 2)) *ᵥ v = (y.right : Matrix n n (ZMod 2)) *ᵥ v := fun v ↦ by
    have hv : affPermHom x v = affPermHom y v := Equiv.congr_fun hxy v
    change Multiplicative.toAdd x.left + (x.right : Matrix n n (ZMod 2)) *ᵥ v =
      Multiplicative.toAdd y.left + (y.right : Matrix n n (ZMod 2)) *ᵥ v at hv
    rw [h0] at hv
    exact add_left_cancel hv
  have hright : x.right = y.right :=
    Subtype.ext (Matrix.mulVecLin_injective (LinearMap.ext fun v ↦ by
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
      exact hmat v))
  exact SemidirectProduct.ext hleft hright

/-- Embedded affine special linear subgroup `ASL(Fin 3 × Fin r, ZMod 2)` inside
`Equiv.Perm (Fin 3 × Fin r → ZMod 2)`. -/
noncomputable def aslSubgroup (r : ℕ) : Subgroup (Equiv.Perm (Fin 3 × Fin r → ZMod 2)) :=
  (affPermHom (n := Fin 3 × Fin r)).range

/-- `aslSubgroup r` acts transitively on `Fin 3 × Fin r → ZMod 2` by translations. -/
theorem aslSubgroup_trans (r : ℕ) (a b : Fin 3 × Fin r → ZMod 2) :
    ∃ h ∈ aslSubgroup r, h a = b := by
  let x : Multiplicative (Fin 3 × Fin r → ZMod 2) ⋊[Matrix.SpecialLinearGroup.mulVecAut]
      Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2) :=
    SemidirectProduct.inl (Multiplicative.ofAdd (b - a))
  refine ⟨affPermHom x, ⟨x, rfl⟩, ?_⟩
  change (b - a) + ((1 : Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)) :
    Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2)) *ᵥ a = b
  rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, sub_add_cancel]

private theorem sign_eq_one_of_sq_eq_one_of_four_dvd_support {α : Type*} [Fintype α]
    [DecidableEq α] {g : Equiv.Perm α} (hsq : g * g = 1) (hdvd : 4 ∣ g.supportFinset.card) :
    Equiv.Perm.sign g = 1 := by
  have hall_two : ∀ m ∈ g.cycleType, m = 2 := fun m hm ↦ by
    have h2 : 2 ≤ m := Equiv.Perm.two_le_of_mem_cycleType hm
    have hd : m ∣ 2 := (Equiv.Perm.dvd_of_mem_cycleType hm).trans
      (orderOf_dvd_of_pow_eq_one (by rw [sq, hsq]))
    have hle : m ≤ 2 := Nat.le_of_dvd (by omega) hd
    omega
  have hrep : g.cycleType = Multiset.replicate (Multiset.card g.cycleType) 2 :=
    Multiset.eq_replicate.mpr ⟨rfl, hall_two⟩
  have hsum : g.cycleType.sum = 2 * Multiset.card g.cycleType := by
    conv_lhs => rw [hrep]
    rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
  have hsupp : g.cycleType.sum = g.supportFinset.card := Equiv.Perm.sum_cycleType g
  obtain ⟨k, hk⟩ := hdvd
  have hpar : Even (g.cycleType.sum + Multiset.card g.cycleType) :=
    ⟨3 * k, by omega⟩
  rw [Equiv.Perm.sign_of_cycleType, hpar.neg_one_pow]

private theorem mem_affineBlockFinset_iff {ι : Type*} [Fintype ι] {r : ι → ℕ} {k : ℕ}
    (gen : Fin k → ∀ i : ι, Matrix (Fin (r i)) (Fin (r i)) (ZMod 2))
    (f : ∀ i : ι,
      Multiplicative (Fin 3 × Fin (r i) → ZMod 2) ⋊[Matrix.SpecialLinearGroup.mulVecAut]
        Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2)) :
    f ∈ SemidirectProduct.affineBlockFinset gen ↔
      f = (fun i ↦ SemidirectProduct.inl
        (Multiplicative.ofAdd fun p : Fin 3 × Fin (r i) ↦
          if p.1 = 0 ∧ p.2.val = 0 then 1 else 0)) ∨
      ∃ g ∈ Group.elementaryWordTwoFinset gen
        (Matrix.SpecialLinearGroup.piBlockTransvection (r := r)),
        (fun i ↦ SemidirectProduct.inr (g i)) = f := by
  change f ∈ insert _ _ ↔ _
  rw [Finset.mem_insert, Finset.mem_image]

/-- Uniform `79`-element even Kazhdan generating sets on all `6` coordinate subgroups of
`aslSubgroup r` (`15 ≤ r`). -/
theorem exists_cube_asl_generators {r : ℕ} (hr : 15 ≤ r) :
    (∀ c : Fin 6, ∀ g ∈ cubeCoordSubgroup (aslSubgroup r) c, Equiv.Perm.sign g = 1) ∧
    ∀ c : Fin 6, ∃ S_c : Finset (cubeCoordSubgroup (aslSubgroup r) c),
      S_c.card ≤ 79 ∧
      (√2 / 48) * Group.elementaryThreeKazhdanBound 3 33 ≤
        Group.kazhdanConstant (cubeCoordSubgroup (aslSubgroup r) c)
          (S_c : Set (cubeCoordSubgroup (aslSubgroup r) c)) := by
  classical
  let Ω₀ := Fin 3 × Fin r → ZMod 2
  let Ω := Fin 6 → Ω₀
  let ASL := Multiplicative Ω₀ ⋊[Matrix.SpecialLinearGroup.mulVecAut]
    Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)
  have hcard_Ω₀ : Fintype.card Ω₀ = 2 ^ (3 * r) := by
    simp [Ω₀, ZMod.card, mul_comm]
  have hconstruct (c : Fin 6) :
      ∃ S_c : Finset (cubeCoordSubgroup (aslSubgroup r) c),
        S_c.card ≤ 79 ∧
        Subgroup.closure (S_c : Set (cubeCoordSubgroup (aslSubgroup r) c)) = ⊤ ∧
        (∀ s ∈ S_c, Equiv.Perm.sign (s.val : Equiv.Perm Ω) = 1) ∧
        (√2 / 48) * Group.elementaryThreeKazhdanBound 3 33 ≤
          Group.kazhdanConstant (cubeCoordSubgroup (aslSubgroup r) c)
            (S_c : Set (cubeCoordSubgroup (aslSubgroup r) c)) := by
    let ι_c := {i : Fin 6 // i ≠ c} → Ω₀
    have hcard_compl : Fintype.card {i : Fin 6 // i ≠ c} = 5 := by
      revert c
      decide
    have hcard_ι : Fintype.card ι_c ≤ 2 ^ (r ^ 2) := by
      have h1 : Fintype.card ι_c = 2 ^ (15 * r) := by
        rw [Fintype.card_fun, hcard_Ω₀, hcard_compl, ← pow_mul]
        ring_nf
      rw [h1]
      exact Nat.pow_le_pow_right (by omega) (by nlinarith)
    obtain ⟨C_sep, hC_sep⟩ :=
      (Matrix.exists_sepMat_subring_closure_eq_top_iff (ι := ι_c) (by omega : 1 ≤ r)).mpr hcard_ι
    let gen : Fin 3 → ι_c → Matrix (Fin r) (Fin r) (ZMod 2) :=
      ![Matrix.shiftMat ι_c r, Matrix.unitZeroMat ι_c r, Matrix.sepMat C_sep]
    have hgen_set : insert (1 : ι_c → Matrix (Fin r) (Fin r) (ZMod 2)) (Set.range gen) =
        {1, Matrix.shiftMat ι_c r, Matrix.unitZeroMat ι_c r, Matrix.sepMat C_sep} := by
      ext M
      simp [gen]
      tauto
    have hgen : Subring.closure
        (insert (1 : ι_c → Matrix (Fin r) (Fin r) (ZMod 2)) (Set.range gen)) = ⊤ := by
      rwa [hgen_set]
    have _ : Nonempty ι_c := ⟨fun _ ↦ 0⟩
    have hkaz_aff := SemidirectProduct.kazhdanConstant_pi_affine_fin_three_zmod_two_ge
      (ι := ι_c) (r := fun _ ↦ r) (fun _ ↦ by omega) gen hgen
      exists_piBlockTransvection_thirty_three
    let piAff : (ι_c → ASL) →* (ι_c → aslSubgroup r) :=
      { toFun f y := affPermHom.rangeRestrict (f y)
        map_one' := funext fun _ ↦ map_one affPermHom.rangeRestrict
        map_mul' f g := funext fun y ↦ map_mul affPermHom.rangeRestrict (f y) (g y) }
    let ψ : (ι_c → ASL) →* Equiv.Perm Ω := (cubeCoordHom (aslSubgroup r) c).comp piAff
    have hψ_inj : Function.Injective ψ :=
      (cubeCoordHom_injective (aslSubgroup r) c).comp fun f₁ f₂ hf ↦ funext fun y ↦
        affPermHom_injective (congrArg Subtype.val (congrFun hf y))
    have hψ_rng : ψ.range = cubeCoordSubgroup (aslSubgroup r) c := by
      change ψ.range = (cubeCoordHom (aslSubgroup r) c).range
      ext g
      simp only [ψ, MonoidHom.mem_range, MonoidHom.comp_apply]
      refine ⟨fun ⟨f, hf⟩ ↦ ⟨_, hf⟩, fun ⟨α, hα⟩ ↦ ?_⟩
      choose f hf using fun y ↦ (α y).property
      refine ⟨f, ?_⟩
      have heq : piAff f = α := funext fun y ↦ Subtype.ext (hf y)
      rwa [heq]
    let iso : (ι_c → ASL) ≃* cubeCoordSubgroup (aslSubgroup r) c :=
      (MonoidHom.ofInjective hψ_inj).trans (MulEquiv.subgroupCongr hψ_rng)
    let S_aff := SemidirectProduct.affineBlockFinset (r := fun _ : ι_c ↦ r) gen
    let S_c : Finset (cubeCoordSubgroup (aslSubgroup r) c) := S_aff.map iso.toEquiv.toEmbedding
    have hSc_coe : (S_c : Set (cubeCoordSubgroup (aslSubgroup r) c)) =
        iso '' (S_aff : Set (ι_c → ASL)) := by simp [S_c]
    have hSc_card : S_c.card ≤ 79 :=
      (Finset.card_map _).trans_le
        ((SemidirectProduct.card_affineBlockFinset_le gen).trans (by norm_num))
    have hSc_gen : Subgroup.closure (S_c : Set (cubeCoordSubgroup (aslSubgroup r) c)) = ⊤ := by
      rw [hSc_coe]
      change Subgroup.closure (iso.toMonoidHom '' (S_aff : Set (ι_c → ASL))) = ⊤
      rw [← MonoidHom.map_closure iso.toMonoidHom, hkaz_aff.2]
      exact eq_top_iff.mpr fun x _ ↦ ⟨iso.symm x, Subgroup.mem_top _, iso.apply_symm_apply x⟩
    have hSc_kaz : (√2 / 48) * Group.elementaryThreeKazhdanBound 3 33 ≤
        Group.kazhdanConstant (cubeCoordSubgroup (aslSubgroup r) c)
          (S_c : Set (cubeCoordSubgroup (aslSubgroup r) c)) := by
      have _ : Finite ASL := Finite.of_equiv _ SemidirectProduct.equivProd.symm
      rw [hSc_coe, MulEquiv.kazhdanConstant_image_of_finite iso]
      exact hkaz_aff.1
    refine ⟨S_c, hSc_card, hSc_gen, fun s hs ↦ ?_, hSc_kaz⟩
    obtain ⟨f, hf_mem, rfl⟩ := Finset.mem_map.mp hs
    have hiso_val : ((iso.toEquiv.toEmbedding f : cubeCoordSubgroup (aslSubgroup r) c) :
        Equiv.Perm Ω) = ψ f := rfl
    rw [hiso_val]
    rcases (mem_affineBlockFinset_iff gen f).mp hf_mem with rfl | ⟨g_bt, hg_bt, rfl⟩
    · let e₀ : Ω₀ := fun p ↦ if p.1 = 0 ∧ p.2.val = 0 then 1 else 0
      have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
        have h1 : e₀ ((0 : Fin 3), ⟨0, by omega⟩) = 0 := congrFun h0 ((0 : Fin 3), ⟨0, by omega⟩)
        simp [e₀] at h1
      have hψ_act (ω : Ω) :
          (ψ fun _ ↦ SemidirectProduct.inl (Multiplicative.ofAdd e₀)) ω =
            Function.update ω c (e₀ + ω c) :=
        funext fun i ↦ by
        by_cases hi : i = c
        · subst hi
          rw [Function.update_self]
          change cubeCoordHom (aslSubgroup r) i (piAff _) ω i = e₀ + ω i
          rw [cubeCoordHom_apply_same]
          change e₀ + ((1 : Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)) :
            Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2)) *ᵥ ω i = e₀ + ω i
          rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
        · rw [Function.update_of_ne hi]
          exact cubeCoordHom_apply_of_ne (aslSubgroup r) c (piAff _) ω hi
      have hsq : (ψ fun _ ↦ SemidirectProduct.inl (Multiplicative.ofAdd e₀)) *
          (ψ fun _ ↦ SemidirectProduct.inl (Multiplicative.ofAdd e₀)) = 1 := by
        ext ω i
        rw [Equiv.Perm.mul_apply, hψ_act, hψ_act, Function.update_self, Function.update_idem,
          ← add_assoc, vec_zmod2_add_self, zero_add, Function.update_eq_self,
          Equiv.Perm.one_apply]
      have hsupp_univ :
          (ψ fun _ ↦ SemidirectProduct.inl (Multiplicative.ofAdd e₀)).supportFinset =
            Finset.univ := by
        ext ω
        simp only [Equiv.Perm.mem_supportFinset_iff, Finset.mem_univ, iff_true]
        intro heq
        have hc := congrFun heq c
        rw [hψ_act, Function.update_self] at hc
        have hc' : (e₀ + ω c) - ω c = ω c - ω c := congrArg (· - ω c) hc
        rw [add_sub_cancel_right, sub_self] at hc'
        exact he₀_ne hc'
      have h4_dvd : 4 ∣ Fintype.card Ω := by
        have hcΩ : Fintype.card Ω = 2 ^ (18 * r) := by
          rw [Fintype.card_fun, hcard_Ω₀, Fintype.card_fin, ← pow_mul]
          exact congrArg (2 ^ ·) (by omega)
        rw [hcΩ]
        refine ⟨2 ^ (18 * r - 2), ?_⟩
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
        exact congrArg (2 ^ ·) (by omega)
      refine sign_eq_one_of_sq_eq_one_of_four_dvd_support hsq ?_
      rwa [hsupp_univ, Finset.card_univ]
    · simp only [Group.elementaryWordTwoFinset_def, Finset.mem_biUnion, Finset.mem_univ,
        true_and] at hg_bt
      obtain ⟨⟨⟨α₀, β₀⟩, hαβ⟩, hmem_root⟩ := hg_bt
      have hex_M : ∃ M : ι_c → Matrix (Fin r) (Fin r) (ZMod 2),
          g_bt = Matrix.SpecialLinearGroup.piBlockTransvection α₀ β₀ hαβ M := by
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hmem_root
        rcases hmem_root with rfl | (⟨i, _, rfl⟩ | ⟨q, _, rfl⟩)
        · exact ⟨1, rfl⟩
        · exact ⟨gen i, rfl⟩
        · exact ⟨gen q.1 * gen q.2, rfl⟩
      obtain ⟨M, rfl⟩ := hex_M
      have hex_γ : ∃ γ₀ : Fin 3, α₀ ≠ γ₀ ∧ γ₀ ≠ β₀ := by
        fin_cases α₀
        · fin_cases β₀
          · exact False.elim (hαβ rfl)
          · exact ⟨2, by decide, by decide⟩
          · exact ⟨1, by decide, by decide⟩
        · fin_cases β₀
          · exact ⟨2, by decide, by decide⟩
          · exact False.elim (hαβ rfl)
          · exact ⟨0, by decide, by decide⟩
        · fin_cases β₀
          · exact ⟨1, by decide, by decide⟩
          · exact ⟨0, by decide, by decide⟩
          · exact False.elim (hαβ rfl)
      obtain ⟨γ₀, hαγ, hγβ⟩ := hex_γ
      let ψ_sl : (ι_c → Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)) →* Equiv.Perm Ω :=
        ψ.comp
          { toFun g y := SemidirectProduct.inr (g y)
            map_one' := rfl
            map_mul' g₁ g₂ := funext fun y ↦ SemidirectProduct.inr.map_mul (g₁ y) (g₂ y) }
      have heq_comm : ψ (fun y ↦ SemidirectProduct.inr
          (Matrix.SpecialLinearGroup.piBlockTransvection α₀ β₀ hαβ M y)) =
          ψ_sl ⁅Matrix.blockTransvection α₀ γ₀ hαγ M, Matrix.blockTransvection γ₀ β₀ hγβ 1⁆ := by
        change ψ_sl (Matrix.SpecialLinearGroup.piBlockTransvection α₀ β₀ hαβ M) = _
        rw [← blockTransvection_eq_piBlockTransvection, ← mul_one M,
          ← Matrix.commutatorElement_blockTransvection α₀ γ₀ β₀ hαγ hγβ hαβ M 1, mul_one]
      rw [heq_comm, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv,
        map_mul, map_mul, map_mul, map_inv, map_inv]
      set u : ℤˣ := Equiv.Perm.sign (ψ_sl (Matrix.blockTransvection α₀ γ₀ hαγ M))
      set v : ℤˣ := Equiv.Perm.sign (ψ_sl (Matrix.blockTransvection γ₀ β₀ hγβ 1))
      rw [mul_right_comm u v u⁻¹, mul_inv_cancel, one_mul, mul_inv_cancel]
  choose S_c hSc_card hSc_gen hSc_even hSc_kaz using hconstruct
  refine ⟨fun c g hg ↦ ?_, fun c ↦ ⟨S_c c, hSc_card c, hSc_kaz c⟩⟩
  let K_even : Subgroup (cubeCoordSubgroup (aslSubgroup r) c) :=
    (Equiv.Perm.sign.comp (cubeCoordSubgroup (aslSubgroup r) c).subtype).ker
  have htop_le : (⊤ : Subgroup (cubeCoordSubgroup (aslSubgroup r) c)) ≤ K_even := by
    rw [← hSc_gen c, Subgroup.closure_le]
    intro s hs
    exact hSc_even c s hs
  exact htop_le (Subgroup.mem_top ⟨g, hg⟩)

/-- Conjugating `σ.viaFintypeEmbedding x` by `γ` transports the embedding along
`embeddingPermHom`. -/
theorem conj_viaFintypeEmbedding {α β : Type*} [Fintype α] [DecidableEq β]
    (σ : Equiv.Perm α) (x : α ↪ β) (γ : Equiv.Perm β) :
    γ * σ.viaFintypeEmbedding x * γ⁻¹ = σ.viaFintypeEmbedding (embeddingPermHom α β γ x) := by
  ext b
  by_cases hb : b ∈ Set.range (embeddingPermHom α β γ x)
  · obtain ⟨a, rfl⟩ := hb
    change γ (σ.viaFintypeEmbedding x (γ.symm (γ (x a)))) =
      (σ.viaFintypeEmbedding (embeddingPermHom α β γ x)) ((embeddingPermHom α β γ x) a)
    rw [γ.symm_apply_apply, Equiv.Perm.viaFintypeEmbedding_apply_image,
      Equiv.Perm.viaFintypeEmbedding_apply_image]
    rfl
  · have hb' : γ.symm b ∉ Set.range x := fun ⟨a, ha⟩ ↦ hb ⟨a, by
      change γ (x a) = b
      rw [ha, γ.apply_symm_apply]⟩
    change γ (σ.viaFintypeEmbedding x (γ.symm b)) = _
    rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range σ x hb', γ.apply_symm_apply,
      Equiv.Perm.viaFintypeEmbedding_apply_notMem_range σ _ hb]

/-- Transitivity of `Equiv.Perm Ω` on injective `k`-tuples `Fin k ↪ Ω`. -/
theorem exists_perm_embedding_eq {k : ℕ} {Ω : Type*} [Finite Ω]
    (x y : Fin k ↪ Ω) : ∃ w : Equiv.Perm Ω, embeddingPermHom (Fin k) Ω w x = y := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have hcard_x : Fintype.card (Set.range x) = k :=
    (Set.card_range_of_injective x.injective).trans (Fintype.card_fin k)
  have hcard_y : Fintype.card (Set.range y) = k :=
    (Set.card_range_of_injective y.injective).trans (Fintype.card_fin k)
  have hcard_compl : Fintype.card {z : Ω // z ∉ Set.range x} =
      Fintype.card {z : Ω // z ∉ Set.range y} := by
    change Fintype.card ↑(Set.range x)ᶜ = Fintype.card ↑(Set.range y)ᶜ
    rw [Fintype.card_compl_set, Fintype.card_compl_set, hcard_x, hcard_y]
  let e_in : {z : Ω // z ∈ Set.range x} ≃ {z : Ω // z ∈ Set.range y} :=
    (Equiv.ofInjective x x.injective).symm.trans (Equiv.ofInjective y y.injective)
  let e_out := Fintype.equivOfCardEq hcard_compl
  let w : Equiv.Perm Ω :=
    (Equiv.sumCompl (· ∈ Set.range x)).symm.trans
      ((e_in.sumCongr e_out).trans (Equiv.sumCompl (· ∈ Set.range y)))
  refine ⟨w, Function.Embedding.ext fun i ↦ ?_⟩
  change w (x i) = y i
  have hmem : x i ∈ Set.range x := ⟨i, rfl⟩
  have hsymm : (Equiv.sumCompl (· ∈ Set.range x)).symm (x i) = Sum.inl ⟨x i, hmem⟩ :=
    (Equiv.symm_apply_eq _).mpr rfl
  rw [Equiv.trans_apply, hsymm, Equiv.trans_apply]
  change Equiv.sumCompl (· ∈ Set.range y) (Sum.inl (e_in ⟨x i, hmem⟩)) = y i
  have hin : (Equiv.ofInjective x x.injective).symm ⟨x i, hmem⟩ = i :=
    (Equiv.symm_apply_eq _).mpr rfl
  simp [e_in, hin]

end Equiv.Perm

end
