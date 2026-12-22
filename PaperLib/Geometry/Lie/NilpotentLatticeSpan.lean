module

public import PaperLib.Geometry.Lie.NilpotentExponential
public import PaperLib.GroupTheory.ArithmeticLattice.Cocompact

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Vector-Space Uniform Lattices and Vandermonde Interpolation for Nilpotent Lie Subgroups

This module establishes the abelian and Lie-algebraic span foundations for uniform lattices in
connected, simply connected nilpotent smooth real Lie groups modeled on `EuclideanSpace ℝ (Fin d)`
(`d ≥ 0`) 1-to-1:

1. Discrete cocompact subgroups of finite-dimensional real normed vector spaces
   (`PaperLib.AddSubgroup.isCocompact_of_span_eq_top`,
   `PaperLib.AddSubgroup.exists_basis_of_isUniformLattice`).
2. Vandermonde polynomial interpolation for subgroup logarithms
   (`PaperLib.LieGroup.lieSubalgebra_span_log`,
   `PaperLib.LieGroup.span_log_lowerCentralFiltration_eq`).

## Main results

- `PaperLib.AddSubgroup.isCocompact_of_span_eq_top`: full real span implies cocompactness.
- `PaperLib.AddSubgroup.exists_basis_of_isUniformLattice`: every uniform lattice in a
  finite-dimensional real normed vector space is the `ℤ`-span of an `ℝ`-basis.
- `PaperLib.LieGroup.lieSubalgebra_span_log`: `span ℝ (log '' H)` is closed under Lie brackets.
- `PaperLib.LieGroup.span_log_lowerCentralFiltration_eq`: `span ℝ (log H) = 𝔤` implies
  `span ℝ (log γ_i(H)) = γ_i(𝔤)` for all `i ≥ 0`.

## References

- L. J. Corwin and F. P. Greenleaf, *Representations of Nilpotent Lie Groups and Their
  Applications*, Cambridge University Press, 1990, Section 5.1.
- M. S. Raghunathan, *Discrete Subgroups of Lie Groups*, Springer, 1972, Chapter II.
* Charlotte Deconinck, Karel Dekimpe, *Nielsen numbers of affine n-valued maps on nilmanifolds*,
  arXiv:2304.04438 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Manifold Set TopologicalSpace Topology
open scoped ContDiff Manifold Pointwise commutatorElement

namespace PaperLib

/-! ### 1. Discrete Cocompact Subgroups of Real Vector Spaces -/

namespace AddSubgroup

private lemma isDiscrete_of_discreteTopology {X : Type*} [TopologicalSpace X] {s : Set X}
    [DiscreteTopology s] : IsDiscrete s :=
  isDiscrete_iff_discreteTopology.mpr inferInstance

private lemma continuous_sum_smul {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] (v : ι → E) :
    Continuous (fun t : ι → ℝ ↦ ∑ r : ι, t r • v r) := by
  classical
  have hS : ∀ S : Finset ι, Continuous (fun t : ι → ℝ ↦ ∑ r ∈ S, t r • v r) := fun S ↦ by
    induction S using Finset.induction with
    | empty => simp [continuous_const]
    | insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_apply a).smul continuous_const).add ih
  exact hS Finset.univ

private lemma exists_finBasis_subset_of_span_eq_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s : Set E} (hspan : Submodule.span ℝ s = ⊤) :
    ∃ v : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E, ∀ r, v r ∈ s := by
  obtain ⟨b, hb_sub, hb_span, hb_ind⟩ := exists_linearIndependent ℝ s
  have htop : Submodule.span ℝ (Set.range (Subtype.val : b → E)) = ⊤ := by
    simpa [Subtype.range_coe] using hb_span.trans hspan
  have hfin : b.Finite := hb_ind.finite
  let _ : Fintype b := hfin.fintype
  let B₀ : Module.Basis b ℝ E := Module.Basis.mk hb_ind (le_of_eq htop.symm)
  let e : b ≃ Fin (Module.finrank ℝ E) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis B₀).symm
  refine ⟨B₀.reindex e, fun r ↦ ?_⟩
  simpa [B₀] using hb_sub (e.symm r).property

/-- A subgroup of a finite-dimensional real normed vector space whose `ℝ`-span is the whole space
is cocompact. -/
theorem isCocompact_of_span_eq_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Λ : _root_.AddSubgroup E}
    (hspan : Submodule.span ℝ (Λ : Set E) = ⊤) :
    _root_.AddSubgroup.IsCocompact Λ := by
  obtain ⟨v, hv⟩ := exists_finBasis_subset_of_span_eq_top hspan
  let f : (Fin (Module.finrank ℝ E) → ℝ) → E := fun t ↦ ∑ r, t r • v r
  let C : Set (Fin (Module.finrank ℝ E) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  let K : Set E := f '' C
  have hC : IsCompact C := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK : IsCompact K := hC.image (continuous_sum_smul v)
  have hsurj : QuotientAddGroup.mk '' K = (Set.univ : Set (E ⧸ Λ)) := by
    refine Set.eq_univ_iff_forall.mpr fun q ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    let k : Fin (Module.finrank ℝ E) → ℤ := fun r ↦ Int.floor (v.repr x r)
    let u : E := ∑ r, k r • v r
    have hu : u ∈ Λ := Λ.sum_mem fun r _ ↦ Λ.zsmul_mem (hv r) (k r)
    let t : Fin (Module.finrank ℝ E) → ℝ := fun r ↦ v.repr x r - (k r : ℝ)
    have htC : t ∈ C := fun r _ ↦
      ⟨sub_nonneg.mpr (Int.floor_le _),
        (sub_le_iff_le_add.mpr (by rw [add_comm]; exact (Int.lt_floor_add_one _).le))⟩
    have hft : f t = x - u := by
      have hx : x = ∑ r, v.repr x r • v r := (v.sum_repr x).symm
      dsimp only [f, t, u]
      simp_rw [sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul]
      rw [← hx]
    refine ⟨x - u, ⟨t, htC, hft⟩, ?_⟩
    rw [QuotientAddGroup.eq, neg_sub, sub_add_cancel]
    exact hu
  refine ⟨isCompact_univ_iff.mp ?_⟩
  rw [← hsurj]
  exact hK.image QuotientAddGroup.continuous_mk

/-- Every uniform lattice in a finite-dimensional real normed vector space of dimension `d` is the
`ℤ`-span of an `ℝ`-basis `(b₁, …, b_d)`. -/
theorem exists_basis_of_isUniformLattice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : _root_.AddSubgroup E) [hΛ : Λ.IsUniformLattice] :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      (Λ : Set E) = Set.range (fun k : Fin (Module.finrank ℝ E) → ℤ ↦ ∑ r, (k r : ℝ) • b r) := by
  let _ : CompactSpace (E ⧸ Λ) := hΛ.compactSpace_quotient
  let _ : DiscreteTopology Λ := hΛ.discreteTopology
  let d := Module.finrank ℝ E
  by_cases hd : d = 0
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hd
    refine ⟨(Module.Basis.empty E).reindex
      (finZeroEquiv.symm.trans (Equiv.cast (congrArg Fin hd.symm))), ?_⟩
    ext x
    simp only [SetLike.mem_coe, Set.mem_range]
    exact ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun ⟨_, _⟩ ↦ (Subsingleton.elim x 0) ▸ Λ.zero_mem⟩
  have hspan : Submodule.span ℝ (Λ : Set E) = ⊤ := by
    by_contra hne
    let W := Submodule.span ℝ (Λ : Set E)
    have hlt : W < ⊤ := lt_top_iff_ne_top.mpr hne
    have _ : Nontrivial (E ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr hlt.ne
    have hq_pos : 0 < Module.finrank ℝ (E ⧸ W) := Module.finrank_pos
    let bQ := Module.finBasis ℝ (E ⧸ W)
    let f : E →ₗ[ℝ] ℝ := (bQ.coord ⟨0, hq_pos⟩).comp W.mkQ
    have hf_surj : Function.Surjective f := fun c ↦ by
      obtain ⟨x₀, hx₀⟩ := Submodule.Quotient.mk_surjective W (bQ ⟨0, hq_pos⟩)
      refine ⟨c • x₀, ?_⟩
      simp only [f, LinearMap.comp_apply, map_smul, Module.Basis.coord_apply]
      change c * (bQ.repr (Submodule.Quotient.mk x₀)) ⟨0, hq_pos⟩ = c
      rw [hx₀, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
    have hf_ker : ∀ u ∈ Λ, f.toAddMonoidHom u = 0 := fun u hu ↦ by
      have huW : u ∈ W := Submodule.subset_span hu
      simp [f, (Submodule.Quotient.mk_eq_zero W).mpr huW]
    let g : E ⧸ Λ → ℝ := QuotientAddGroup.lift Λ f.toAddMonoidHom hf_ker
    have hg_cont : Continuous g :=
      (QuotientAddGroup.isQuotientMap_mk Λ).continuous_iff.mpr f.continuous_of_finiteDimensional
    have hg_surj : Function.Surjective g := fun c ↦
      let ⟨x, hx⟩ := hf_surj c
      ⟨QuotientAddGroup.mk x, hx⟩
    have hc_univ : IsCompact (Set.univ : Set ℝ) := by
      rw [← Set.range_eq_univ.mpr hg_surj, ← Set.image_univ]
      exact isCompact_univ.image hg_cont
    exact (not_compactSpace_iff.mpr inferInstance) (isCompact_univ_iff.mp hc_univ)
  obtain ⟨v, hv⟩ := exists_finBasis_subset_of_span_eq_top hspan
  let L₀ : _root_.AddSubgroup E :=
    { carrier := Set.range (fun k : Fin d → ℤ ↦ ∑ r, k r • v r)
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
        exact ⟨k₁ + k₂, by simp [add_zsmul, Finset.sum_add_distrib]⟩
      neg_mem' := by
        rintro _ ⟨k, rfl⟩
        exact ⟨-k, by simp [Finset.sum_neg_distrib]⟩ }
  have hL₀_le : L₀ ≤ Λ := by
    rintro _ ⟨k, rfl⟩
    exact Λ.sum_mem fun r _ ↦ Λ.zsmul_mem (hv r) (k r)
  let P : Set E := (fun t : Fin d → ℝ ↦ ∑ r, t r • v r) '' Set.pi Set.univ fun _ ↦ Set.Icc 0 1
  have hP_comp : IsCompact P :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (continuous_sum_smul v)
  have hΛ_closed : IsClosed (Λ : Set E) := Λ.isClosed_of_discreteTopology
  have hF_comp : IsCompact ((Λ : Set E) ∩ P) := hP_comp.inter_left hΛ_closed
  have _ : DiscreteTopology ↥((Λ : Set E) ∩ P) := by
    let ι : ↥((Λ : Set E) ∩ P) → Λ := fun x ↦ ⟨x.val, x.property.1⟩
    have hcont : Continuous ι := continuous_subtypeVal.subtype_mk _
    have hinj : Function.Injective ι := fun a b hab ↦
      Subtype.ext (congrArg (Subtype.val : Λ → E) hab)
    exact DiscreteTopology.of_continuous_injective hcont hinj
  have hF_fin : ((Λ : Set E) ∩ P).Finite := hF_comp.finite (isDiscrete_of_discreteTopology)
  let L₀' : _root_.AddSubgroup Λ := L₀.comap Λ.subtype
  have hq_fin : Finite (Λ ⧸ L₀') := by
    let φ : ↥((Λ : Set E) ∩ P) → Λ ⧸ L₀' := fun x ↦ QuotientAddGroup.mk ⟨x.val, x.property.1⟩
    have hφ_surj : Function.Surjective φ := fun q ↦ by
      obtain ⟨⟨x, hxΛ⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
      let k : Fin d → ℤ := fun r ↦ Int.floor (v.repr x r)
      let u : E := ∑ r, k r • v r
      have hu_L₀ : u ∈ L₀ := ⟨k, rfl⟩
      have hu_Λ : u ∈ Λ := hL₀_le hu_L₀
      let t : Fin d → ℝ := fun r ↦ v.repr x r - (k r : ℝ)
      have htP : t ∈ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := fun r _ ↦
        ⟨sub_nonneg.mpr (Int.floor_le _),
          sub_le_iff_le_add.mpr (by rw [add_comm]; exact (Int.lt_floor_add_one _).le)⟩
      have hxu : x - u = ∑ r, t r • v r := by
        have hx : x = ∑ r, v.repr x r • v r := (v.sum_repr x).symm
        dsimp only [t, u]
        simp_rw [sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul]
        rw [← hx]
      have hxu_P : x - u ∈ P := ⟨t, htP, hxu.symm⟩
      have hxu_Λ : x - u ∈ Λ := Λ.sub_mem hxΛ hu_Λ
      refine ⟨⟨x - u, hxu_Λ, hxu_P⟩, ?_⟩
      dsimp only [φ]
      rw [QuotientAddGroup.eq]
      change -(x - u) + x ∈ L₀
      rw [neg_sub, sub_add_cancel]
      exact hu_L₀
    have _ : Finite ↥((Λ : Set E) ∩ P) := hF_fin.to_subtype
    exact Finite.of_surjective φ hφ_surj
  let _ : Fintype (Λ ⧸ L₀') := Fintype.ofFinite _
  let D : ℕ := Fintype.card (Λ ⧸ L₀')
  have hD_pos : 0 < D := Fintype.card_pos
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hD_mem : ∀ x ∈ Λ, (D : ℕ) • x ∈ L₀ := fun x hx ↦ by
    have hq : (D • (QuotientAddGroup.mk ⟨x, hx⟩ : Λ ⧸ L₀')) = 0 := card_nsmul_eq_zero
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hq
    exact hq
  let w : Fin d → E := fun r ↦ ((D : ℝ)⁻¹) • v r
  let uD : Fin d → ℝˣ := fun _ ↦ Units.mk0 ((D : ℝ)⁻¹) (inv_ne_zero hD_ne)
  let vw : Module.Basis (Fin d) ℝ E := v.unitsSMul uD
  have hvw : ∀ r, vw r = w r := fun r ↦ by
    simp [vw, w, uD, Module.Basis.unitsSMul_apply]
  have hw_ind_Z : LinearIndependent ℤ w := by
    have hR : LinearIndependent ℝ w := by
      convert vw.linearIndependent using 1
      ext r; exact (hvw r).symm
    rw [Fintype.linearIndependent_iff] at hR ⊢
    intro g hg i
    have hR' : ∑ r : Fin d, ((g r : ℤ) : ℝ) • w r = 0 := by
      simpa [Int.cast_smul_eq_zsmul] using hg
    exact Int.cast_eq_zero.mp (hR (fun r ↦ (g r : ℝ)) hR' i)
  let Mw : Submodule ℤ E := Submodule.span ℤ (Set.range w)
  let bw : Module.Basis (Fin d) ℤ Mw := Module.Basis.span hw_ind_Z
  have hΛ_sub_Mw : Λ.toIntSubmodule ≤ Mw := fun x hx ↦ by
    obtain ⟨k, hk⟩ := hD_mem x hx
    have hkx : x = ∑ r, k r • w r := by
      have hsm : (D : ℝ) • x = ∑ r, (k r : ℝ) • v r := by
        simpa [Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul] using hk.symm
      calc x = ((D : ℝ)⁻¹) • ((D : ℝ) • x) := by rw [smul_smul, inv_mul_cancel₀ hD_ne, one_smul]
        _ = ((D : ℝ)⁻¹) • ∑ r, (k r : ℝ) • v r := by rw [hsm]
        _ = ∑ r, ((D : ℝ)⁻¹) • ((k r : ℝ) • v r) := Finset.smul_sum
        _ = ∑ r, (k r : ℝ) • (((D : ℝ)⁻¹) • v r) :=
          Finset.sum_congr rfl fun r _ ↦ smul_comm _ _ _
        _ = ∑ r, k r • w r := by simp [w, Int.cast_smul_eq_zsmul]
    rw [hkx]
    exact Mw.sum_mem fun r _ ↦ Mw.smul_mem _ (Submodule.subset_span ⟨r, rfl⟩)
  let Λ_sub : Submodule ℤ Mw := Λ.toIntSubmodule.comap Mw.subtype
  obtain ⟨n, b_sub⟩ := Submodule.basisOfPid bw Λ_sub
  let b₀ : Fin n → E := fun j ↦ ((b_sub j : Mw) : E)
  have hb₀_mem : ∀ j, b₀ j ∈ Λ := fun j ↦ (b_sub j).property
  have hb₀_span_R : Submodule.span ℝ (Set.range b₀) = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← hspan, Submodule.span_le]
    intro x hx
    let xM : Mw := ⟨x, hΛ_sub_Mw hx⟩
    let xΛ : Λ_sub := ⟨xM, hx⟩
    have hx_eq : x = ∑ j : Fin n, (b_sub.repr xΛ j : ℤ) • b₀ j := by
      let φ₀ : Λ_sub →ₗ[ℤ] E := Mw.subtype.comp Λ_sub.subtype
      have h2 : x = φ₀ (∑ j : Fin n, b_sub.repr xΛ j • b_sub j) :=
        congrArg φ₀ (b_sub.sum_repr xΛ).symm
      rw [h2, map_sum]
      simp [φ₀, b₀]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun j _ ↦ by
      rw [← Int.cast_smul_eq_zsmul ℝ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hd_le_n : d ≤ n := by
    let _ : Fintype (Set.range b₀) := (Set.finite_range b₀).fintype
    have h1 := finrank_span_le_card (R := ℝ) (s := Set.range b₀)
    rw [hb₀_span_R, finrank_top] at h1
    exact h1.trans (by simpa using Fintype.card_range_le b₀)
  have hn_le_d : n ≤ d := by
    let φ : Mw →ₗ[ℤ] (Fin d → ℚ) :=
      { toFun := fun y r ↦ (bw.repr y r : ℚ)
        map_add' := fun y₁ y₂ ↦ by ext r; simp
        map_smul' := fun c y ↦ by ext r; simp }
    have hφ_ind : LinearIndependent ℚ (fun j : Fin n ↦ φ (b_sub j : Mw)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      let m : ℕ := ∏ i : Fin n, (c i).den
      have hm_pos : 0 < m := Finset.prod_pos fun i _ ↦ (c i).den_pos
      let cZ : Fin n → ℤ := fun i ↦ (c i).num * ((m / (c i).den : ℕ) : ℤ)
      have hcZ : ∀ i, (cZ i : ℚ) = (m : ℚ) * c i := fun i ↦ by
        have hdiv : ((m / (c i).den : ℕ) : ℚ) * ((c i).den : ℚ) = (m : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
        have hden : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).den_nz
        have h1 : (cZ i : ℚ) * ((c i).den : ℚ) = ((m : ℚ) * c i) * ((c i).den : ℚ) := by
          dsimp only [cZ]; push_cast
          calc ((c i).num : ℚ) * ((m / (c i).den : ℕ) : ℚ) * ((c i).den : ℚ)
            _ = ((c i).num : ℚ) * (((m / (c i).den : ℕ) : ℚ) * ((c i).den : ℚ)) := by ring
            _ = ((c i).num : ℚ) * (m : ℚ) := by rw [hdiv]
            _ = (m : ℚ) * (c i * ((c i).den : ℚ)) := by
                rw [Rat.mul_den_eq_num]; ring
            _ = (m : ℚ) * c i * ((c i).den : ℚ) := by ring
        exact mul_right_cancel₀ hden h1
      have hsum_Q : ∑ i : Fin n, (cZ i : ℚ) • φ (b_sub i : Mw) = 0 := by
        have h := congrArg ((m : ℚ) • ·) hc
        rw [smul_zero, Finset.smul_sum] at h
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h
        rw [smul_smul, hcZ i]
      have hsum_Z : ∑ i : Fin n, cZ i • b_sub i = 0 := by
        apply Subtype.ext
        apply bw.repr.injective; ext r
        have hr := congrFun hsum_Q r
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, φ] at hr
        have hZ : ((∑ i : Fin n, cZ i • bw.repr (b_sub i : Mw) r : ℤ) : ℚ) = 0 := by
          simpa using hr
        have hZ' := Int.cast_eq_zero.mp hZ
        simpa [map_sum, map_zsmul] using hZ'
      have hcZj : cZ j = 0 := Fintype.linearIndependent_iff.mp b_sub.linearIndependent cZ hsum_Z j
      have hmj : (m : ℚ) * c j = 0 := by rw [← hcZ j, hcZj, Int.cast_zero]
      exact (mul_eq_zero.mp hmj).resolve_left (Nat.cast_ne_zero.mpr hm_pos.ne')
    simpa using hφ_ind.fintype_card_le_finrank
  have hnd : n = d := le_antisymm hn_le_d hd_le_n
  let eFin : Fin n ≃ Fin d := Fin.castOrderIso hnd |>.toEquiv
  let bVec : Fin d → E := b₀ ∘ eFin.symm
  have hbVec_span : ⊤ ≤ Submodule.span ℝ (Set.range bVec) := by
    have hrange : Set.range bVec = Set.range b₀ := eFin.symm.surjective.range_comp b₀
    rw [hrange, hb₀_span_R]
  let b : Module.Basis (Fin d) ℝ E :=
    basisOfTopLeSpanOfCardEqFinrank bVec hbVec_span (Fintype.card_fin d)
  refine ⟨b, ?_⟩
  ext x
  simp only [SetLike.mem_coe, Set.mem_range]
  constructor
  · intro hx
    let xM : Mw := ⟨x, hΛ_sub_Mw hx⟩
    let xΛ : Λ_sub := ⟨xM, hx⟩
    let k : Fin d → ℤ := fun r ↦ b_sub.repr xΛ (eFin.symm r)
    refine ⟨k, ?_⟩
    have hx_eq : x = ∑ j : Fin n, (b_sub.repr xΛ j : ℝ) • b₀ j := by
      let φ₀ : Λ_sub →ₗ[ℤ] E := Mw.subtype.comp Λ_sub.subtype
      have h2 : x = φ₀ (∑ j : Fin n, b_sub.repr xΛ j • b_sub j) :=
        congrArg φ₀ (b_sub.sum_repr xΛ).symm
      rw [h2, map_sum]
      simp [φ₀, b₀, Int.cast_smul_eq_zsmul]
    rw [hx_eq]
    refine (Fintype.sum_equiv eFin _ _ fun j ↦ ?_).symm
    simp [k, b, bVec, Equiv.symm_apply_apply]
  · rintro ⟨k, rfl⟩
    exact Λ.sum_mem fun r _ ↦ by
      rw [Int.cast_smul_eq_zsmul ℝ]
      have hbr : b r = b₀ (eFin.symm r) := by simp [b, bVec]
      rw [hbr]
      exact Λ.zsmul_mem (hb₀_mem (eFin.symm r)) (k r)

end AddSubgroup

/-! ### 2. Lie-Algebra Span, Cocompactness, and Lower Central Isolators -/

namespace LieGroup

section NilpotentLattice

private lemma log_pow_eq_nsmul {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {log : G → LeftInvariantDerivation (𝓡 d) G}
    (hleft : Function.LeftInverse log (lieExp (I := 𝓡 d) (G := G)))
    (hright : Function.RightInverse log (lieExp (I := 𝓡 d) (G := G)))
    (g : G) (n : ℕ) :
    log (g ^ n) = (n : ℝ) • log g := by
  apply hleft.injective
  rw [hright, Nat.cast_smul_eq_nsmul, lieExp_nsmul, hright]

private lemma log_mul_eq_bch {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G] [Group.IsNilpotent G]
    {log : G → LeftInvariantDerivation (𝓡 d) G}
    (hleft : Function.LeftInverse log (lieExp (I := 𝓡 d) (G := G)))
    (hright : Function.RightInverse log (lieExp (I := 𝓡 d) (G := G)))
    (g₁ g₂ : G) :
    log (g₁ * g₂) = _root_.LieAlgebra.bch (log g₁) (log g₂) := by
  let _ : LieModule.IsNilpotent (LeftInvariantDerivation (𝓡 d) G)
      (LeftInvariantDerivation (𝓡 d) G) := isLieNilpotent_of_isNilpotent (𝓡 d)
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  apply hleft.injective
  rw [hright, ← (LieAlgebra.bchConverges_of_isNilpotent (log g₁) (log g₂)).lieExp_mul_lieExp_eq_bch,
    hright, hright]

private lemma log_one_eq_zero {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {log : G → LeftInvariantDerivation (𝓡 d) G}
    (hleft : Function.LeftInverse log (lieExp (I := 𝓡 d) (G := G))) :
    log 1 = 0 := by
  calc log 1 = log (lieExp (I := 𝓡 d) (0 : LeftInvariantDerivation (𝓡 d) G)) := by
        rw [lieExp_zero]
    _ = 0 := hleft 0

/-- **Vandermonde Interpolation for Subgroup Logarithms (Subalgebra Closure)**: for any subgroup
`H ≤ G`, `Submodule.span ℝ (log '' (H : Set G))` is closed under Lie brackets. -/
theorem lieSubalgebra_span_log {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G] [Group.IsNilpotent G]
    {log : G → LeftInvariantDerivation (𝓡 d) G}
    (hleft : Function.LeftInverse log (lieExp (I := 𝓡 d) (G := G)))
    (hright : Function.RightInverse log (lieExp (I := 𝓡 d) (G := G)))
    (H : Subgroup G) :
    ∀ u ∈ Submodule.span ℝ (log '' (H : Set G)),
      ∀ v ∈ Submodule.span ℝ (log '' (H : Set G)),
        ⁅u, v⁆ ∈ Submodule.span ℝ (log '' (H : Set G)) := by
  let 𝔤 := LeftInvariantDerivation (𝓡 d) G
  let _ : FiniteDimensional ℝ 𝔤 :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : LieModule.IsNilpotent 𝔤 𝔤 := isLieNilpotent_of_isNilpotent (𝓡 d)
  obtain ⟨s, hs⟩ := (LieModule.isNilpotent_iff ℝ 𝔤 𝔤).mp inferInstance
  have hbot : (_root_.LieAlgebra.lowerCentralFiltration ℝ 𝔤 (s + 1)).toSubmodule = ⊥ := by
    rw [_root_.LieAlgebra.lowerCentralFiltration_succ, hs]; rfl
  let W : Submodule ℝ 𝔤 := Submodule.span ℝ (log '' (H : Set G))
  have hgen : ∀ u ∈ log '' (H : Set G), ∀ v ∈ log '' (H : Set G), ⁅u, v⁆ ∈ W := by
    rintro _ ⟨h₁, hh₁, rfl⟩ _ ⟨h₂, hh₂, rfl⟩
    let u := log h₁
    let v := log h₂
    rcases le_or_gt s 1 with hs1 | hs1
    · have h2bot : (_root_.LieAlgebra.lowerCentralFiltration ℝ 𝔤 2).toSubmodule = ⊥ :=
        eq_bot_iff.mpr (hbot ▸ LieAlgebra.antitone_lowerCentralFiltration ℝ 𝔤 (by omega))
      have hmem : ⁅u, v⁆ ∈ (_root_.LieAlgebra.lowerCentralFiltration ℝ 𝔤 2).toSubmodule := by
        rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos (by omega : 1 ≤ 1)]
        exact LieSubmodule.lie_mem_lie trivial trivial
      have hmem' : ⁅u, v⁆ ∈ (⊥ : Submodule ℝ 𝔤) := h2bot ▸ hmem
      rw [(Submodule.mem_bot ℝ).mp hmem']
      exact W.zero_mem
    · let V : Matrix (Fin s) (Fin s) ℝ := Matrix.vandermonde (fun i : Fin s ↦ (i.val + 1 : ℝ))
      have hdet : V.det ≠ 0 := by
        rw [Matrix.det_vandermonde]
        refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
        have hij : i < j := (Finset.mem_Ioi.mp hj)
        exact sub_ne_zero.mpr (by exact_mod_cast (Nat.succ_lt_succ hij).ne')
      have hV_inv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hdet)
      have hrow : ∀ i : Fin s,
          ∑ j : Fin s, V i j • _root_.LieAlgebra.bchTerm (j.val + 1) u v ∈ W := fun i ↦ by
        let m : ℕ := i.val + 1
        have hm_pos : (0 : ℝ) < m := by positivity
        have hmem_mul : log (h₁ ^ m * h₂ ^ m) ∈ W :=
          Submodule.subset_span ⟨h₁ ^ m * h₂ ^ m, H.mul_mem (H.pow_mem hh₁ m) (H.pow_mem hh₂ m),
            rfl⟩
        have heq_sum : log (h₁ ^ m * h₂ ^ m) =
            (m : ℝ) • ∑ j : Fin s, V i j • _root_.LieAlgebra.bchTerm (j.val + 1) u v := by
          rw [log_mul_eq_bch hleft hright, log_pow_eq_nsmul hleft hright,
            log_pow_eq_nsmul hleft hright, LieAlgebra.bch_eq_sum_of_lowerCentral_eq_bot hbot,
            Finset.sum_range_succ', _root_.LieAlgebra.bchTerm_zero, add_zero, Finset.smul_sum]
          have h1 : (∑ j : Fin s, (m : ℝ) • V i j • _root_.LieAlgebra.bchTerm (j.val + 1) u v) =
              ∑ j : Fin s, _root_.LieAlgebra.bchTerm (j.val + 1) ((m : ℝ) • u) ((m : ℝ) • v) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [V]
            rw [_root_.LieAlgebra.bchTerm_smul, smul_smul, Matrix.vandermonde_apply]
            congr 1
            simpa [m] using (pow_succ' (m : ℝ) j.val).symm
          rw [h1, Fin.sum_univ_eq_sum_range (fun j ↦
            _root_.LieAlgebra.bchTerm (j + 1) ((m : ℝ) • u) ((m : ℝ) • v)) s]
        rw [heq_sum] at hmem_mul
        have hinv := W.smul_mem ((m : ℝ)⁻¹) hmem_mul
        rwa [smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul] at hinv
      have hbch2 : _root_.LieAlgebra.bchTerm 2 u v ∈ W := by
        let k : Fin s := ⟨1, hs1⟩
        have hcomb : _root_.LieAlgebra.bchTerm (k.val + 1) u v =
            ∑ i : Fin s, V⁻¹ k i • ∑ j : Fin s,
              V i j • _root_.LieAlgebra.bchTerm (j.val + 1) u v := by
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          have hkr : ∀ j : Fin s, (∑ i : Fin s, V⁻¹ k i * V i j) •
              _root_.LieAlgebra.bchTerm (j.val + 1) u v =
              (if k = j then _root_.LieAlgebra.bchTerm (j.val + 1) u v else 0) := fun j ↦ by
            have hmul := congrFun (congrFun hV_inv k) j
            rw [Matrix.mul_apply] at hmul
            rw [hmul, Matrix.one_apply]
            split_ifs <;> simp
          simp_rw [← Finset.sum_smul, hkr]
          simp
        rw [show (2 : ℕ) = k.val + 1 from rfl, hcomb]
        exact W.sum_mem fun i _ ↦ W.smul_mem _ (hrow i)
      have h2_eq : ⁅u, v⁆ = (2 : ℝ) • _root_.LieAlgebra.bchTerm 2 u v := by
        rw [_root_.LieAlgebra.bchTerm_two, smul_smul]
        norm_num
      rw [h2_eq]
      exact W.smul_mem _ hbch2
  intro u hu v hv
  refine Submodule.span_induction (p := fun u _ ↦ ⁅u, v⁆ ∈ W)
    (fun u hu_gen ↦ Submodule.span_induction (p := fun v _ ↦ ⁅u, v⁆ ∈ W)
      (fun v hv_gen ↦ hgen u hu_gen v hv_gen)
      (by simp [W.zero_mem])
      (fun a b _ _ ha hb ↦ by rw [lie_add]; exact W.add_mem ha hb)
      (fun c a _ ha ↦ by rw [lie_smul]; exact W.smul_mem c ha) hv)
    (by simp [W.zero_mem])
    (fun a b _ _ ha hb ↦ by rw [add_lie]; exact W.add_mem ha hb)
    (fun c a _ ha ↦ by rw [smul_lie]; exact W.smul_mem c ha) hu

private def IsPolySeq {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤] (f : ℝ → 𝔤) : Prop :=
  ∃ (N : ℕ) (c : ℕ → 𝔤), ∀ t : ℝ, f t = ∑ r ∈ Finset.range N, t ^ r • c r

private lemma isPolySeq_zero {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤] :
    IsPolySeq (fun _ : ℝ ↦ (0 : 𝔤)) :=
  ⟨0, fun _ ↦ 0, fun _ ↦ by simp⟩

private lemma isPolySeq_smul_id {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤] (x : 𝔤) :
    IsPolySeq (fun t : ℝ ↦ t • x) :=
  ⟨2, fun r ↦ if r = 1 then x else 0, fun t ↦ by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp⟩

private lemma isPolySeq_neg {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤] {f : ℝ → 𝔤}
    (hf : IsPolySeq f) : IsPolySeq (fun t ↦ -(f t)) := by
  obtain ⟨N, c, hc⟩ := hf
  refine ⟨N, fun r ↦ -(c r), fun t ↦ ?_⟩
  dsimp only
  rw [hc, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ (smul_neg (t ^ r) (c r)).symm

private lemma isPolySeq_add {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤] {f g : ℝ → 𝔤}
    (hf : IsPolySeq f) (hg : IsPolySeq g) : IsPolySeq (fun t ↦ f t + g t) := by
  obtain ⟨N₁, c₁, hc₁⟩ := hf
  obtain ⟨N₂, c₂, hc₂⟩ := hg
  let N := max N₁ N₂
  let d₁ : ℕ → 𝔤 := fun r ↦ if r < N₁ then c₁ r else 0
  let d₂ : ℕ → 𝔤 := fun r ↦ if r < N₂ then c₂ r else 0
  refine ⟨N, fun r ↦ d₁ r + d₂ r, fun t ↦ ?_⟩
  have h1 : f t = ∑ r ∈ Finset.range N, t ^ r • d₁ r := by
    rw [hc₁, ← Finset.sum_subset (Finset.range_mono (le_max_left N₁ N₂))]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      simp [d₁, Finset.mem_range.mp hr]
    · intro r _ hr
      simp [d₁, Finset.mem_range.not.mp hr]
  have h2 : g t = ∑ r ∈ Finset.range N, t ^ r • d₂ r := by
    rw [hc₂, ← Finset.sum_subset (Finset.range_mono (le_max_right N₁ N₂))]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      simp [d₂, Finset.mem_range.mp hr]
    · intro r _ hr
      simp [d₂, Finset.mem_range.not.mp hr]
  dsimp only
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ by rw [smul_add]

private lemma isPolySeq_smul_const {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤] (a : ℝ) {f : ℝ → 𝔤}
    (hf : IsPolySeq f) : IsPolySeq (fun t ↦ a • f t) := by
  obtain ⟨N, c, hc⟩ := hf
  refine ⟨N, fun r ↦ a • c r, fun t ↦ ?_⟩
  dsimp only
  rw [hc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ smul_comm a (t ^ r) (c r)

private lemma sum_lie {𝔤 ι : Type*} [LieRing 𝔤] (S : Finset ι)
    (f : ι → 𝔤) (y : 𝔤) :
    ⁅∑ i ∈ S, f i, y⁆ = ∑ i ∈ S, ⁅f i, y⁆ := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih => simp [Finset.sum_insert ha, add_lie, ih]

private lemma lie_sum {𝔤 ι : Type*} [LieRing 𝔤] (x : 𝔤) (S : Finset ι)
    (f : ι → 𝔤) :
    ⁅x, ∑ i ∈ S, f i⁆ = ∑ i ∈ S, ⁅x, f i⁆ := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih => simp [Finset.sum_insert ha, lie_add, ih]

private lemma isPolySeq_lie {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {f g : ℝ → 𝔤}
    (hf : IsPolySeq f) (hg : IsPolySeq g) : IsPolySeq (fun t ↦ ⁅f t, g t⁆) := by
  obtain ⟨N₁, c₁, hc₁⟩ := hf
  obtain ⟨N₂, c₂, hc₂⟩ := hg
  refine ⟨N₁ + N₂, fun r ↦ ∑ i ∈ Finset.range (r + 1),
      if i < N₁ ∧ r - i < N₂ then ⁅c₁ i, c₂ (r - i)⁆ else 0, fun t ↦ ?_⟩
  dsimp only
  rw [hc₁, hc₂, sum_lie]
  simp_rw [lie_sum, smul_lie, lie_smul, smul_smul, ← pow_add]
  have hanti : ∑ r ∈ Finset.range (N₁ + N₂), t ^ r • ∑ i ∈ Finset.range (r + 1),
      (if i < N₁ ∧ r - i < N₂ then ⁅c₁ i, c₂ (r - i)⁆ else 0) =
      ∑ p ∈ Finset.range N₁ ×ˢ Finset.range N₂, t ^ (p.1 + p.2) • ⁅c₁ p.1, c₂ p.2⁆ := by
    simp_rw [Finset.smul_sum, smul_ite, smul_zero]
    have hsig : ∑ r ∈ Finset.range (N₁ + N₂), ∑ i ∈ Finset.range (r + 1),
        (if i < N₁ ∧ r - i < N₂ then t ^ r • ⁅c₁ i, c₂ (r - i)⁆ else 0) =
        ∑ q ∈ (Finset.range (N₁ + N₂)).sigma (fun x ↦ Finset.range (x + 1)),
          (if q.2 < N₁ ∧ q.1 - q.2 < N₂ then t ^ q.1 • ⁅c₁ q.2, c₂ (q.1 - q.2)⁆ else 0) :=
      (Finset.sum_sigma (Finset.range (N₁ + N₂)) (fun x ↦ Finset.range (x + 1))
        (fun q ↦ if q.2 < N₁ ∧ q.1 - q.2 < N₂ then t ^ q.1 • ⁅c₁ q.2, c₂ (q.1 - q.2)⁆ else 0)).symm
    rw [hsig]
    refine (Finset.sum_of_injOn (fun p ↦ ⟨p.1 + p.2, p.1⟩)
      (fun _ _ _ _ h ↦ by simp only [Sigma.ext_iff, heq_eq_eq] at h; ext <;> omega)
      (fun _ hp ↦ ?_) (fun p hp hp_mem ↦ ?_) (fun p hp ↦ ?_)).symm
    · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · simp only [Finset.mem_sigma, Finset.mem_range] at hp
      split_ifs with hcond
      · exfalso; apply hp_mem
        refine ⟨(p.2, p.1 - p.2), ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]; exact hcond
        · exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
      · rfl
    · simp only [Finset.mem_product, Finset.mem_range] at hp
      simp [hp.1, hp.2]
  rw [hanti, Finset.sum_product]

private lemma isPolySeq_bchBracketCoeff_of_pos {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {H : ℕ → ℝ → 𝔤} (k r : ℕ) (hk : 1 ≤ k)
    (hH : ∀ j, 1 ≤ j → j ≤ r → IsPolySeq (H j)) :
    IsPolySeq (fun t ↦ _root_.LieAlgebra.bchBracketCoeff (fun j ↦ H j t) k r) := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    simp_rw [_root_.LieAlgebra.bchBracketCoeff_succ]
    have hS : ∀ S : Finset ℕ, (∀ a ∈ S, 1 ≤ a ∧ a ≤ r) →
        IsPolySeq (fun t ↦ ∑ a ∈ S, ⁅H a t,
          _root_.LieAlgebra.bchBracketCoeff (fun j ↦ H j t) k (r - a)⁆) := fun S hSr ↦ by
      induction S using Finset.induction with
      | empty => simpa using isPolySeq_zero
      | insert a S ha ihS =>
        have ha_r := hSr a (Finset.mem_insert_self a S)
        have h1 : IsPolySeq (H a) := hH a ha_r.1 ha_r.2
        have h2 : IsPolySeq (fun t ↦
            _root_.LieAlgebra.bchBracketCoeff (fun j ↦ H j t) k (r - a)) := by
          rcases eq_or_ne k 0 with rfl | hk0
          · simp_rw [_root_.LieAlgebra.bchBracketCoeff_zero]
            simpa [Nat.cast_add, Nat.cast_one] using
              isPolySeq_smul_const (((r - a : ℕ) : ℝ) + 1)
                (hH (r - a + 1) (by omega) (by omega))
          · exact ih (r - a) (Nat.pos_of_ne_zero hk0) fun j hj1 hj2 ↦ hH j hj1 (by omega)
        simp_rw [Finset.sum_insert ha]
        exact isPolySeq_add (isPolySeq_lie h1 h2)
          (ihS fun b hb ↦ hSr b (Finset.mem_insert_of_mem hb))
    exact hS (Finset.Icc 1 r) fun a ha ↦ Finset.mem_Icc.mp ha

private lemma isPolySeq_ad_pow {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {f g : ℝ → 𝔤} (hf : IsPolySeq f) (hg : IsPolySeq g) (k : ℕ) :
    IsPolySeq (fun t ↦ ((_root_.LieAlgebra.ad ℝ 𝔤 (g t)) ^ k) (f t)) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    simp_rw [pow_succ', mul_apply_eq_comp, _root_.LieAlgebra.ad_apply]
    exact isPolySeq_lie hg ih

private lemma isPolySeq_bchTerm {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {f g : ℝ → 𝔤} (hf : IsPolySeq f) (hg : IsPolySeq g) (n : ℕ) :
    IsPolySeq (fun t ↦ _root_.LieAlgebra.bchTerm n (f t) (g t)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simpa [_root_.LieAlgebra.bchTerm_zero] using isPolySeq_zero
    · simpa [_root_.LieAlgebra.bchTerm_one] using isPolySeq_add hf hg
    · simp_rw [_root_.LieAlgebra.bchTerm_succ_succ]
      have h1 : IsPolySeq (fun t ↦ ((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) •
          ((_root_.LieAlgebra.ad ℝ 𝔤 (g t)) ^ (m + 1)) (f t)) :=
        isPolySeq_smul_const ((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ))
          (isPolySeq_ad_pow hf hg (m + 1))
      have hsum : ∀ S : Finset ℕ, (∀ k ∈ S, 1 ≤ k ∧ k ≤ m + 1) →
          IsPolySeq (fun t ↦ ∑ k ∈ S, ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) •
            _root_.LieAlgebra.bchBracketCoeff
              (fun j ↦ _root_.LieAlgebra.bchTerm j (f t) (g t)) k (m + 1)) := fun S hS ↦ by
        induction S using Finset.induction with
        | empty => simpa using isPolySeq_zero
        | insert k S hk ihS =>
          have hk_r := hS k (Finset.mem_insert_self k S)
          have hbc := isPolySeq_bchBracketCoeff_of_pos k (m + 1) hk_r.1
            (fun j _ hj2 ↦ ih j (by omega))
          simp_rw [Finset.sum_insert hk]
          exact isPolySeq_add
            (isPolySeq_smul_const ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) hbc)
            (ihS fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))
      have h2 := hsum (Finset.Icc 1 (m + 1)) fun k hk ↦ Finset.mem_Icc.mp hk
      have hsub := isPolySeq_add h1 (isPolySeq_neg h2)
      simpa [sub_eq_add_neg, Nat.cast_add, Nat.cast_ofNat] using
        isPolySeq_smul_const (((m + 2 : ℕ) : ℝ)⁻¹) hsub

private lemma isPolySeq_bch {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    [TopologicalSpace 𝔤]
    {s : ℕ} (hbot : (_root_.LieAlgebra.lowerCentralFiltration ℝ 𝔤 (s + 1)).toSubmodule = ⊥)
    {f g : ℝ → 𝔤} (hf : IsPolySeq f) (hg : IsPolySeq g) :
    IsPolySeq (fun t ↦ _root_.LieAlgebra.bch (f t) (g t)) := by
  simp_rw [LieAlgebra.bch_eq_sum_of_lowerCentral_eq_bot hbot]
  have hS : ∀ S : Finset ℕ, IsPolySeq (fun t ↦
      ∑ n ∈ S, _root_.LieAlgebra.bchTerm n (f t) (g t)) := fun S ↦ by
    induction S using Finset.induction with
    | empty => simpa using isPolySeq_zero
    | insert a S ha ihS =>
      simp_rw [Finset.sum_insert ha]
      exact isPolySeq_add (isPolySeq_bchTerm hf hg a) ihS
  exact hS (Finset.range (s + 1))

private lemma exists_lie_norm_bound (d : ℕ) (G : Type*) [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : LeftInvariantDerivation (𝓡 d) G, ‖⁅u, v⁆‖ ≤ C * ‖u‖ * ‖v‖ := by
  let 𝔤 := LeftInvariantDerivation (𝓡 d) G
  let _ : FiniteDimensional ℝ 𝔤 :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let b := Module.finBasis ℝ 𝔤
  have hcoord : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : 𝔤, |b.repr x i| ≤ M * ‖x‖ := fun i ↦ by
    let f : 𝔤 →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
    refine ⟨‖f‖, norm_nonneg _, fun x ↦ ?_⟩
    simpa [f, Real.norm_eq_abs] using f.le_opNorm x
  choose M hM_nonneg hM_bound using hcoord
  refine ⟨∑ i, ∑ j, M i * M j * ‖⁅b i, b j⁆‖,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hM_nonneg i) (hM_nonneg j)) (norm_nonneg _), fun u v ↦ ?_⟩
  have hrep : ⁅u, v⁆ = ∑ i, ∑ j, (b.repr u i * b.repr v j) • ⁅b i, b j⁆ := by
    conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
    simp_rw [sum_lie, lie_sum, smul_lie, lie_smul, smul_smul]
  rw [hrep]
  calc ‖∑ i, ∑ j, (b.repr u i * b.repr v j) • ⁅b i, b j⁆‖
    _ ≤ ∑ i, ‖∑ j, (b.repr u i * b.repr v j) • ⁅b i, b j⁆‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖(b.repr u i * b.repr v j) • ⁅b i, b j⁆‖ :=
      Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
    _ = ∑ i, ∑ j, |b.repr u i| * |b.repr v j| * ‖⁅b i, b j⁆‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
    _ ≤ ∑ i, ∑ j, (M i * ‖u‖) * (M j * ‖v‖) * ‖⁅b i, b j⁆‖ :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right
          (mul_le_mul (hM_bound i u) (hM_bound j v) (abs_nonneg _)
            (mul_nonneg (hM_nonneg i) (norm_nonneg _)))
          (norm_nonneg _)
    _ = (∑ i, ∑ j, M i * M j * ‖⁅b i, b j⁆‖) * ‖u‖ * ‖v‖ := by
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma isBigO_lie {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {f g : ℝ → LeftInvariantDerivation (𝓡 d) G} {a b : ℕ}
    (hf : f =O[𝓝 0] fun t : ℝ ↦ |t| ^ a) (hg : g =O[𝓝 0] fun t : ℝ ↦ |t| ^ b) :
    (fun t ↦ ⁅f t, g t⁆) =O[𝓝 0] fun t : ℝ ↦ |t| ^ (a + b) := by
  obtain ⟨C, hC_nonneg, hC⟩ := exists_lie_norm_bound d G
  obtain ⟨Cf, hCf⟩ := Asymptotics.isBigO_iff.mp hf
  obtain ⟨Cg, hCg⟩ := Asymptotics.isBigO_iff.mp hg
  refine Asymptotics.isBigO_iff.mpr ⟨C * max Cf 0 * max Cg 0, ?_⟩
  filter_upwards [hCf, hCg] with t htf htg
  have ht1 : ‖f t‖ ≤ max Cf 0 * |t| ^ a := htf.trans (by
    have hnorm : ‖|t| ^ a‖ = |t| ^ a := Real.norm_of_nonneg (by positivity)
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have ht2 : ‖g t‖ ≤ max Cg 0 * |t| ^ b := htg.trans (by
    have hnorm : ‖|t| ^ b‖ = |t| ^ b := Real.norm_of_nonneg (by positivity)
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hnorm : ‖|t| ^ (a + b)‖ = |t| ^ (a + b) := Real.norm_of_nonneg (by positivity)
  rw [hnorm]
  calc ‖⁅f t, g t⁆‖ ≤ C * ‖f t‖ * ‖g t‖ := hC _ _
    _ ≤ C * (max Cf 0 * |t| ^ a) * (max Cg 0 * |t| ^ b) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ht1 hC_nonneg) ht2 (norm_nonneg _) (by positivity)
    _ = C * max Cf 0 * max Cg 0 * |t| ^ (a + b) := by rw [pow_add]; ring

private lemma isBigO_const_smul_fn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {f : ℝ → E} {g : ℝ → ℝ} (h : f =O[𝓝 0] g) :
    (fun t ↦ c • f t) =O[𝓝 0] g :=
  h.const_smul_left c

private lemma isBigO_bchTerm_pow {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {f g : ℝ → LeftInvariantDerivation (𝓡 d) G}
    (hf : f =O[𝓝 0] fun t : ℝ ↦ |t| ^ 1) (hg : g =O[𝓝 0] fun t : ℝ ↦ |t| ^ 1) :
    ∀ n : ℕ, 1 ≤ n →
      (fun t ↦ _root_.LieAlgebra.bchTerm n (f t) (g t)) =O[𝓝 0] fun t : ℝ ↦ |t| ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases n with _ | _ | m
    · omega
    · simpa [_root_.LieAlgebra.bchTerm_one] using hf.add hg
    · simp_rw [_root_.LieAlgebra.bchTerm_succ_succ]
      have had : ∀ k : ℕ, (fun t ↦
          ((_root_.LieAlgebra.ad ℝ (LeftInvariantDerivation (𝓡 d) G) (g t)) ^ k) (f t)) =O[𝓝 0]
          fun t : ℝ ↦ |t| ^ (k + 1) := fun k ↦ by
        induction k with
        | zero => simpa using hf
        | succ k ihk =>
          simp_rw [pow_succ' (_root_.LieAlgebra.ad ℝ (LeftInvariantDerivation (𝓡 d) G) (g _)) k,
            mul_apply_eq_comp, _root_.LieAlgebra.ad_apply]
          have hlie := isBigO_lie hg ihk
          rw [Nat.add_comm 1 (k + 1)] at hlie
          exact hlie
      have hterm1 : (fun t ↦ ((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) •
          ((_root_.LieAlgebra.ad ℝ (LeftInvariantDerivation (𝓡 d) G) (g t)) ^ (m + 1))
            (f t)) =O[𝓝 0]
          fun t : ℝ ↦ |t| ^ (m + 2) :=
        isBigO_const_smul_fn ((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) (had (m + 1))
      have hbr : ∀ k r : ℕ, 1 ≤ k →
          (∀ j, 1 ≤ j → j ≤ r →
            (fun t ↦ _root_.LieAlgebra.bchTerm j (f t) (g t)) =O[𝓝 0] fun t : ℝ ↦ |t| ^ j) →
          (fun t ↦ _root_.LieAlgebra.bchBracketCoeff
            (fun j ↦ _root_.LieAlgebra.bchTerm j (f t) (g t)) k r) =O[𝓝 0]
            fun t : ℝ ↦ |t| ^ (r + 1) := by
        intro k
        induction k with
        | zero => intro _ hk; omega
        | succ k ihk =>
          intro r _ hH
          simp_rw [_root_.LieAlgebra.bchBracketCoeff_succ]
          have hS : ∀ S : Finset ℕ, (∀ a ∈ S, 1 ≤ a ∧ a ≤ r) →
              (fun t ↦ ∑ a ∈ S, ⁅_root_.LieAlgebra.bchTerm a (f t) (g t),
                _root_.LieAlgebra.bchBracketCoeff
                  (fun j ↦ _root_.LieAlgebra.bchTerm j (f t) (g t)) k (r - a)⁆) =O[𝓝 0]
                fun t : ℝ ↦ |t| ^ (r + 1) := fun S hSr ↦ by
            induction S using Finset.induction with
            | empty => simp [Asymptotics.isBigO_zero]
            | insert a S ha ihS =>
              have ha_r := hSr a (Finset.mem_insert_self a S)
              simp_rw [Finset.sum_insert ha]
              have h1 := hH a ha_r.1 ha_r.2
              have h2 : (fun t ↦ _root_.LieAlgebra.bchBracketCoeff
                  (fun j ↦ _root_.LieAlgebra.bchTerm j (f t) (g t)) k (r - a)) =O[𝓝 0]
                  fun t : ℝ ↦ |t| ^ (r - a + 1) := by
                rcases eq_or_ne k 0 with rfl | hk0
                · simp_rw [_root_.LieAlgebra.bchBracketCoeff_zero]
                  simpa [Nat.cast_add, Nat.cast_one] using
                    isBigO_const_smul_fn (((r - a : ℕ) : ℝ) + 1)
                      (hH (r - a + 1) (by omega) (by omega))
                · exact ihk (r - a) (Nat.pos_of_ne_zero hk0) fun j hj1 hj2 ↦
                    hH j hj1 (by omega)
              have hlie := isBigO_lie h1 h2
              rw [show a + (r - a + 1) = r + 1 by omega] at hlie
              exact hlie.add (ihS fun b hb ↦ hSr b (Finset.mem_insert_of_mem hb))
          exact hS (Finset.Icc 1 r) fun a ha ↦ Finset.mem_Icc.mp ha
      have hS_m : ∀ S : Finset ℕ, (∀ k ∈ S, 1 ≤ k ∧ k ≤ m + 1) →
          (fun t ↦ ∑ k ∈ S, ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) •
            _root_.LieAlgebra.bchBracketCoeff
              (fun j ↦ _root_.LieAlgebra.bchTerm j (f t) (g t)) k (m + 1)) =O[𝓝 0]
            fun t : ℝ ↦ |t| ^ (m + 2) := fun S hSr ↦ by
        induction S using Finset.induction with
        | empty => simp [Asymptotics.isBigO_zero]
        | insert k S hk ihS =>
          have hk_r := hSr k (Finset.mem_insert_self k S)
          simp_rw [Finset.sum_insert hk]
          have hbc := hbr k (m + 1) hk_r.1 fun j hj1 hj2 ↦ ih j (by omega) hj1
          exact (isBigO_const_smul_fn ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) hbc).add
            (ihS fun b hb ↦ hSr b (Finset.mem_insert_of_mem hb))
      have hterm2 := hS_m (Finset.Icc 1 (m + 1)) fun k hk ↦ Finset.mem_Icc.mp hk
      simpa [Nat.cast_add, Nat.cast_ofNat] using
        isBigO_const_smul_fn (((m + 2 : ℕ) : ℝ)⁻¹) (hterm1.sub hterm2)

private lemma isBigO_bch_sub {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G] {s : ℕ}
    (hbot : (_root_.LieAlgebra.lowerCentralFiltration ℝ
      (LeftInvariantDerivation (𝓡 d) G) (s + 1)).toSubmodule = ⊥)
    {f g : ℝ → LeftInvariantDerivation (𝓡 d) G} (hf : f =O[𝓝 0] fun t : ℝ ↦ |t| ^ 1)
    (hg : g =O[𝓝 0] fun t : ℝ ↦ |t| ^ 1) :
    (fun t ↦ _root_.LieAlgebra.bch (f t) (g t) - (f t + g t + (2⁻¹ : ℝ) • ⁅f t, g t⁆)) =O[𝓝 0]
      fun t : ℝ ↦ |t| ^ 3 := by
  have hdiff : ∀ t : ℝ, _root_.LieAlgebra.bch (f t) (g t) -
      (f t + g t + (2⁻¹ : ℝ) • ⁅f t, g t⁆) =
      ∑ n ∈ Finset.Ico 3 (s + 1), _root_.LieAlgebra.bchTerm n (f t) (g t) := fun t ↦ by
    rw [LieAlgebra.bch_eq_sum_of_lowerCentral_eq_bot hbot]
    have h03 : ∑ n ∈ Finset.range 3, _root_.LieAlgebra.bchTerm n (f t) (g t) =
        f t + g t + (2⁻¹ : ℝ) • ⁅f t, g t⁆ := by
      simp [Finset.sum_range_succ, _root_.LieAlgebra.bchTerm_zero,
        _root_.LieAlgebra.bchTerm_one, _root_.LieAlgebra.bchTerm_two]
    rcases le_or_gt (s + 1) 3 with hs3 | hs3
    · have hsum_eq : ∑ n ∈ Finset.range (s + 1), _root_.LieAlgebra.bchTerm n (f t) (g t) =
          ∑ n ∈ Finset.range 3, _root_.LieAlgebra.bchTerm n (f t) (g t) := by
        refine Finset.sum_subset (Finset.range_mono hs3) fun n _ hns ↦ ?_
        rw [Finset.mem_range, not_lt] at hns
        exact LieAlgebra.bchTerm_eq_zero_of_lowerCentral_eq_bot hbot _ _ hns
      rw [hsum_eq, h03, Finset.Ico_eq_empty_of_le hs3, Finset.sum_empty, sub_self]
    · rw [← Finset.sum_range_add_sum_Ico _ (by omega : 3 ≤ s + 1), h03, add_sub_cancel_left]
  simp_rw [hdiff]
  have hsum_fn : (fun t : ℝ ↦ ∑ n ∈ Finset.Ico 3 (s + 1),
      _root_.LieAlgebra.bchTerm n (f t) (g t)) =
      ∑ n ∈ Finset.Ico 3 (s + 1), fun t : ℝ ↦ _root_.LieAlgebra.bchTerm n (f t) (g t) := by
    funext t; simp [Finset.sum_apply]
  rw [hsum_fn]
  refine Asymptotics.IsBigO.sum fun n hn ↦ ?_
  have hn3 : 3 ≤ n := (Finset.mem_Ico.mp hn).1
  have hpow : (fun t : ℝ ↦ |t| ^ n) =O[𝓝 0] fun t : ℝ ↦ |t| ^ 3 := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact pow_le_pow_of_le_one (abs_nonneg t) ht.le hn3
  exact (isBigO_bchTerm_pow hf hg n (by omega)).trans hpow

private lemma isBigO_smul_id {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤] (x : 𝔤) :
    (fun t : ℝ ↦ t • x) =O[𝓝 0] fun t : ℝ ↦ |t| ^ 1 := by
  refine Asymptotics.isBigO_iff.mpr ⟨‖x‖, Eventually.of_forall fun t ↦ ?_⟩
  rw [norm_smul, Real.norm_eq_abs, pow_one, Real.norm_of_nonneg (abs_nonneg t), mul_comm]

private lemma commutator_poly_coeff_two {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [T2Space G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G] {s N : ℕ}
    (hbot : (_root_.LieAlgebra.lowerCentralFiltration ℝ
      (LeftInvariantDerivation (𝓡 d) G) (s + 1)).toSubmodule = ⊥)
    (u v : LeftInvariantDerivation (𝓡 d) G) (c : ℕ → LeftInvariantDerivation (𝓡 d) G)
    (hc : ∀ t : ℝ, _root_.LieAlgebra.bch (_root_.LieAlgebra.bch
        (_root_.LieAlgebra.bch (t • u) (t • v)) (-(t • u))) (-(t • v)) =
      ∑ r ∈ Finset.range N, t ^ r • c r) :
    (3 ≤ N → c 2 = ⁅u, v⁆) ∧ (N ≤ 2 → ⁅u, v⁆ = 0) := by
  let 𝔤 := LeftInvariantDerivation (𝓡 d) G
  set f₁ : ℝ → 𝔤 := fun t ↦ _root_.LieAlgebra.bch (t • u) (t • v)
  set f₂ : ℝ → 𝔤 := fun t ↦ _root_.LieAlgebra.bch (f₁ t) (-(t • u))
  set P : ℝ → 𝔤 := fun t ↦ _root_.LieAlgebra.bch (f₂ t) (-(t • v))
  have hf₁_0 : f₁ =O[𝓝 0] fun t : ℝ ↦ |t| ^ 1 := by
    have hb := isBigO_bch_sub hbot (isBigO_smul_id u) (isBigO_smul_id v)
    have hpow3 : (fun t : ℝ ↦ |t| ^ 3) =O[𝓝 0] fun t : ℝ ↦ |t| ^ 1 := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
      exact pow_le_pow_of_le_one (abs_nonneg t) ht.le (by omega)
    have hpow2 : (fun t : ℝ ↦ (2⁻¹ : ℝ) • ⁅t • u, t • v⁆) =O[𝓝 0] fun t : ℝ ↦ |t| ^ 1 :=
      ((isBigO_lie (isBigO_smul_id u) (isBigO_smul_id v)).const_smul_left (2⁻¹ : ℝ)).trans
        (by
          refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
          rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
          exact pow_le_pow_of_le_one (abs_nonneg t) ht.le (by omega))
    have h1 := ((hb.trans hpow3).add ((isBigO_smul_id u).add (isBigO_smul_id v))).add hpow2
    refine h1.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    simp only [f₁]
    abel_nf
  have hf₁_exp : (fun t : ℝ ↦ f₁ t - (t • (u + v) + (2⁻¹ : ℝ) • t ^ 2 • ⁅u, v⁆)) =O[𝓝 0]
      fun t : ℝ ↦ |t| ^ 3 := by
    refine (isBigO_bch_sub hbot (isBigO_smul_id u) (isBigO_smul_id v)).congr'
      (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    simp [f₁, smul_add, smul_lie, lie_smul, smul_smul]; ring_nf
  have hf₂_exp : (fun t : ℝ ↦ f₂ t - (t • v + t ^ 2 • ⁅u, v⁆)) =O[𝓝 0]
      fun t : ℝ ↦ |t| ^ 3 := by
    have hsub : (fun t : ℝ ↦ f₁ t - t • (u + v)) =O[𝓝 0] fun t : ℝ ↦ |t| ^ 2 := by
      have hpow32 : (fun t : ℝ ↦ |t| ^ 3) =O[𝓝 0] fun t : ℝ ↦ |t| ^ 2 := by
        refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
        exact pow_le_pow_of_le_one (abs_nonneg t) ht.le (by omega)
      have h1' := ((hf₁_exp.trans hpow32).add ((isBigO_lie (isBigO_smul_id u)
        (isBigO_smul_id v)).const_smul_left (2⁻¹ : ℝ)))
      refine h1'.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
      dsimp only [Pi.smul_apply]
      simp only [smul_lie, lie_smul, smul_smul]
      rw [show (2⁻¹ : ℝ) * (t * t) = 2⁻¹ * t ^ 2 by ring]
      module
    have hlie1 : (fun t : ℝ ↦ ⁅f₁ t - t • (u + v), -(t • u)⁆) =O[𝓝 0]
        fun t : ℝ ↦ |t| ^ 3 :=
      isBigO_lie hsub (isBigO_smul_id u).neg_left
    have hneg_u : (fun t : ℝ ↦ -(t • u)) =O[𝓝 0] fun t : ℝ ↦ |t| ^ 1 :=
      (isBigO_smul_id u).neg_left
    have hb2 := isBigO_bch_sub hbot hf₁_0 hneg_u
    have hsum := (hb2.add hf₁_exp).add (hlie1.const_smul_left (2⁻¹ : ℝ))
    refine hsum.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only [Pi.smul_apply]
    simp only [f₂, sub_lie, add_lie, smul_add, smul_lie, lie_smul, lie_neg, smul_neg, smul_sub,
      smul_smul, lie_self, smul_zero, zero_add]
    rw [← lie_skew v u]
    simp only [smul_neg]
    rw [show (2⁻¹ : ℝ) * (t * t) = 2⁻¹ * t ^ 2 by ring]
    module
  have hf₂_0 : f₂ =O[𝓝 0] fun t : ℝ ↦ |t| ^ 1 := by
    have hpow31 : (fun t : ℝ ↦ |t| ^ 3) =O[𝓝 0] fun t : ℝ ↦ |t| ^ 1 := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
      exact pow_le_pow_of_le_one (abs_nonneg t) ht.le (by omega)
    have hpow21 : (fun t : ℝ ↦ t ^ 2 • ⁅u, v⁆) =O[𝓝 0] fun t : ℝ ↦ |t| ^ 1 := by
      refine Asymptotics.isBigO_iff.mpr ⟨‖⁅u, v⁆‖, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      rw [norm_smul, Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (abs_nonneg t) ht.le (by norm_num : 1 ≤ 2)) (norm_nonneg _)
    exact ((hf₂_exp.trans hpow31).add ((isBigO_smul_id v).add hpow21)).congr'
      (Eventually.of_forall fun t ↦ by simp) EventuallyEq.rfl
  have hP_exp : (fun t : ℝ ↦ P t - t ^ 2 • ⁅u, v⁆) =O[𝓝 0] fun t : ℝ ↦ |t| ^ 3 := by
    have hsub2 : (fun t : ℝ ↦ f₂ t - t • v) =O[𝓝 0] fun t : ℝ ↦ |t| ^ 2 := by
      have hpow32 : (fun t : ℝ ↦ |t| ^ 3) =O[𝓝 0] fun t : ℝ ↦ |t| ^ 2 := by
        refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
        exact pow_le_pow_of_le_one (abs_nonneg t) ht.le (by omega)
      have h2 : (fun t : ℝ ↦ t ^ 2 • ⁅u, v⁆) =O[𝓝 0] fun t : ℝ ↦ |t| ^ 2 := by
        refine Asymptotics.isBigO_iff.mpr ⟨‖⁅u, v⁆‖, Eventually.of_forall fun t ↦ ?_⟩
        rw [norm_smul, Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (by positivity), mul_comm]
      exact ((hf₂_exp.trans hpow32).add h2).congr' (Eventually.of_forall fun t ↦ by simp; abel)
        EventuallyEq.rfl
    have hlie2 : (fun t : ℝ ↦ ⁅f₂ t - t • v, -(t • v)⁆) =O[𝓝 0] fun t : ℝ ↦ |t| ^ 3 :=
      isBigO_lie hsub2 (isBigO_smul_id v).neg_left
    have hb3 := isBigO_bch_sub hbot hf₂_0 (isBigO_smul_id v).neg_left
    have hsum := (hb3.add hf₂_exp).add (hlie2.const_smul_left (2⁻¹ : ℝ))
    refine hsum.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only [Pi.smul_apply]
    simp only [P, sub_lie, lie_neg, smul_lie, lie_smul, lie_self, smul_zero, sub_zero]
    module
  have hpoly_vanish : ∀ (a₀ a₁ a₂ : 𝔤) {M : ℕ} (d : ℕ → 𝔤),
      (fun t : ℝ ↦ a₀ + t • a₁ + t ^ 2 • a₂ + t ^ 3 • ∑ k ∈ Finset.range M, t ^ k • d k) =O[𝓝 0]
        (fun t : ℝ ↦ |t| ^ 3) →
      a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 := by
    intro a₀ a₁ a₂ M d hO
    have htail : (fun t : ℝ ↦ t ^ 3 • ∑ k ∈ Finset.range M, t ^ k • d k) =O[𝓝 0]
        fun t : ℝ ↦ |t| ^ 3 := by
      refine Asymptotics.isBigO_iff.mpr ⟨∑ k ∈ Finset.range M, ‖d k‖, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      rw [norm_smul, Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (by positivity), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg t) ht.le)
    have h3 : (fun t : ℝ ↦ a₀ + t • a₁ + t ^ 2 • a₂) =O[𝓝 0] fun t : ℝ ↦ |t| ^ 3 :=
      (hO.sub htail).congr' (Eventually.of_forall fun t ↦ by dsimp only; abel) EventuallyEq.rfl
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp h3
    rw [Metric.eventually_nhds_iff_ball] at hC
    obtain ⟨δ, hδ, hball⟩ := hC
    have ha0 : a₀ = 0 := by
      have h0 := hball 0 (Metric.mem_ball_self hδ)
      simpa using h0
    subst ha0
    have h3' : ∀ t ∈ Metric.ball (0 : ℝ) δ, ‖t • a₁ + t ^ 2 • a₂‖ ≤ C * |t| ^ 3 := fun t ht ↦ by
      simpa [Real.norm_of_nonneg (by positivity : 0 ≤ |t| ^ 3)] using hball t ht
    have hbound₁ : ∀ t : ℝ, 0 < t → t ≤ 1 → t < δ → ‖a₁‖ ≤ t * (‖a₂‖ + |C| + 1) := by
      intro t ht_pos ht_le1 ht_lt
      have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht_pos]
        exact ht_lt
      have hb := h3' t ht_ball
      rw [abs_of_pos ht_pos] at hb
      have htri : t * ‖a₁‖ ≤ ‖t • a₁ + t ^ 2 • a₂‖ + ‖t ^ 2 • a₂‖ := by
        have h := norm_add_le (t • a₁ + t ^ 2 • a₂) (-(t ^ 2 • a₂))
        rw [add_neg_cancel_right, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos ht_pos] at h
        exact h
      have hnorm2 : ‖t ^ 2 • a₂‖ = t ^ 2 * ‖a₂‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos ht_pos]
      have hC3 : C * t ^ 3 ≤ |C| * t ^ 2 := by
        have h1 : t ^ 3 ≤ t ^ 2 := by nlinarith [ht_pos, ht_le1]
        calc C * t ^ 3 ≤ |C| * t ^ 3 :=
              mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
          _ ≤ |C| * t ^ 2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
      have ht2 : t * ‖a₁‖ ≤ t * (t * (‖a₂‖ + |C| + 1)) := by
        calc t * ‖a₁‖ ≤ C * t ^ 3 + t ^ 2 * ‖a₂‖ := by
              rw [← hnorm2]; exact htri.trans (add_le_add hb le_rfl)
          _ ≤ |C| * t ^ 2 + t ^ 2 * ‖a₂‖ := by linarith
          _ ≤ t * (t * (‖a₂‖ + |C| + 1)) := by nlinarith [sq_nonneg t, ht_pos]
      exact le_of_mul_le_mul_left ht2 ht_pos
    have ha1 : a₁ = 0 := by
      rw [← norm_eq_zero]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
      let t := min (δ / 2) (min 1 (ε / (‖a₂‖ + |C| + 1)))
      have ht_pos : 0 < t := lt_min (by linarith) (lt_min zero_lt_one (div_pos hε (by positivity)))
      have ht_le1 : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have ht_lt : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hdiv := hbound₁ t ht_pos ht_le1 ht_lt
      calc ‖a₁‖ ≤ t * (‖a₂‖ + |C| + 1) := hdiv
        _ ≤ (ε / (‖a₂‖ + |C| + 1)) * (‖a₂‖ + |C| + 1) :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)
        _ = ε := div_mul_cancel₀ _ (by positivity)
        _ ≤ 0 + ε := by linarith
    subst ha1
    have ha2 : a₂ = 0 := by
      rw [← norm_eq_zero]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
      let t := min (δ / 2) (ε / (|C| + 1))
      have ht_pos : 0 < t := lt_min (by linarith) (div_pos hε (by positivity))
      have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hb := h3' t ht_ball
      rw [smul_zero, zero_add, norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos ht_pos] at hb
      have hdiv : ‖a₂‖ ≤ |C| * t := by
        have h1 : t ^ 2 * ‖a₂‖ ≤ t ^ 2 * (|C| * t) :=
          hb.trans (by
            have hC' : C * t ^ 3 ≤ |C| * t ^ 3 :=
              mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
            linarith [show |C| * t ^ 3 = t ^ 2 * (|C| * t) by ring])
        exact le_of_mul_le_mul_left h1 (sq_pos_of_pos ht_pos)
      calc ‖a₂‖ ≤ |C| * t := hdiv
        _ ≤ (|C| + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
        _ ≤ (|C| + 1) * (ε / (|C| + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)
        _ ≤ 0 + ε := by linarith
    exact ⟨rfl, rfl, ha2⟩
  let d_seq : ℕ → 𝔤 := fun r ↦ if r < N then c r else 0
  have hP_eq : ∀ t : ℝ, P t = d_seq 0 + t • d_seq 1 + t ^ 2 • d_seq 2 +
      t ^ 3 • ∑ k ∈ Finset.range N, t ^ k • d_seq (k + 3) := fun t ↦ by
    have hsplit : P t = ∑ r ∈ Finset.range (max N 3), t ^ r • d_seq r := by
      rw [show P t = ∑ r ∈ Finset.range N, t ^ r • c r from hc t,
        ← Finset.sum_subset (Finset.range_mono (le_max_left N 3))]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        simp [d_seq, Finset.mem_range.mp hr]
      · intro r _ hr
        simp [d_seq, Finset.mem_range.not.mp hr]
    rw [hsplit]
    have hmax : max N 3 = 3 + (max N 3 - 3) := by omega
    rw [hmax, Finset.sum_range_add]
    have h03 : ∑ r ∈ Finset.range 3, t ^ r • d_seq r =
        d_seq 0 + t • d_seq 1 + t ^ 2 • d_seq 2 := by
      simp [Finset.sum_range_succ]
    rw [h03]
    congr 1
    rw [Finset.smul_sum]
    have hsub : ∑ x ∈ Finset.range (max N 3 - 3), t ^ (3 + x) • d_seq (3 + x) =
        ∑ x ∈ Finset.range N, t ^ 3 • t ^ x • d_seq (x + 3) := by
      by_cases hN3 : N ≤ 3
      · have hm : max N 3 - 3 = 0 := by omega
        rw [hm, Finset.range_zero, Finset.sum_empty]
        refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
        simp [d_seq, show ¬ (k + 3 < N) by omega]
      · have hm : max N 3 - 3 = N - 3 := by omega
        rw [hm, ← Finset.sum_subset (Finset.range_mono (by omega : N - 3 ≤ N))]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_smul, ← pow_add, add_comm 3 k]
        · intro k hk hnk
          simp only [Finset.mem_range, not_lt] at hk hnk
          simp [d_seq, show ¬ (k + 3 < N) by omega]
    exact hsub
  have hO_d : (fun t : ℝ ↦ d_seq 0 + t • d_seq 1 + (t ^ 2 • (d_seq 2 - ⁅u, v⁆)) +
      t ^ 3 • ∑ k ∈ Finset.range N, t ^ k • d_seq (k + 3)) =O[𝓝 0] fun t : ℝ ↦ |t| ^ 3 := by
    refine hP_exp.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [hP_eq t, smul_sub]
    abel
  obtain ⟨_, _, ha2⟩ := hpoly_vanish (d_seq 0) (d_seq 1) (d_seq 2 - ⁅u, v⁆)
    (fun k ↦ d_seq (k + 3)) hO_d
  have hc2_eq : d_seq 2 = ⁅u, v⁆ := sub_eq_zero.mp ha2
  exact ⟨fun h3 ↦ by simpa [d_seq, show 2 < N by omega] using hc2_eq,
    fun h2 ↦ by simpa [d_seq, show ¬ (2 < N) by omega] using hc2_eq.symm⟩

/-- **Vandermonde Interpolation for Lower Central Subgroups**: if `span ℝ (log '' H) = ⊤`, then
`span ℝ (log '' γ_i(H)) = γ_i(𝔤)` for every `i ≥ 0`. -/
theorem span_log_lowerCentralFiltration_eq {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [T2Space G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] [SimplyConnectedSpace G] [Group.IsNilpotent G]
    {log : G → LeftInvariantDerivation (𝓡 d) G}
    (hleft : Function.LeftInverse log (lieExp (I := 𝓡 d) (G := G)))
    (hright : Function.RightInverse log (lieExp (I := 𝓡 d) (G := G)))
    {H : Subgroup G} (hspan : Submodule.span ℝ (log '' (H : Set G)) = ⊤) (i : ℕ) :
    Submodule.span ℝ (log '' ((Group.lowerCentralFiltration H i).map H.subtype : Set G)) =
      (LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) i).toSubmodule := by
  let 𝔤 := LeftInvariantDerivation (𝓡 d) G
  let _ : FiniteDimensional ℝ 𝔤 :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : LieModule.IsNilpotent 𝔤 𝔤 := isLieNilpotent_of_isNilpotent (𝓡 d)
  obtain ⟨s, hs⟩ := (LieModule.isNilpotent_iff ℝ 𝔤 𝔤).mp inferInstance
  have hbot : (_root_.LieAlgebra.lowerCentralFiltration ℝ 𝔤 (s + 1)).toSubmodule = ⊥ := by
    rw [_root_.LieAlgebra.lowerCentralFiltration_succ, hs]; rfl
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    have hgG : g ∈ Group.lowerCentralFiltration G i := by
      rcases i with _ | k
      · rw [Group.lowerCentralFiltration_zero]; trivial
      · obtain ⟨x, hx, rfl⟩ := hg
        rw [Group.lowerCentralFiltration_succ] at hx ⊢
        have hle : Subgroup.map H.subtype ((⊤ : Subgroup H).lowerCentralSeries k) ≤
            (⊤ : Subgroup G).lowerCentralSeries k := by
          rw [Subgroup.map_lowerCentralSeries]
          exact Subgroup.lowerCentralSeries_mono k le_top
        exact hle ⟨x, hx, rfl⟩
    rw [← SetLike.mem_coe, nilpotent_lowerCentralFiltration_eq_image_lieExp d G i] at hgG
    obtain ⟨v, hv, hvg⟩ := hgG
    rw [← hvg, hleft v]
    exact hv
  · induction i with
    | zero =>
      rw [_root_.LieAlgebra.lowerCentralFiltration_zero, Group.lowerCentralFiltration_zero,
        Subgroup.map_top, Subgroup.range_subtype, hspan]
      rfl
    | succ i ih =>
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · rw [_root_.LieAlgebra.lowerCentralFiltration_one, Group.lowerCentralFiltration_one,
          Subgroup.map_top, Subgroup.range_subtype, hspan]
        rfl
      · let W : Submodule ℝ 𝔤 :=
          Submodule.span ℝ (log '' ((Group.lowerCentralFiltration H (i + 1)).map H.subtype : Set G))
        change (LieAlgebra.lowerCentralFiltration ℝ 𝔤 (i + 1)).toSubmodule ≤ W
        rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos hi_pos]
        rw [LieSubmodule.lieIdeal_oper_eq_linear_span']
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨u, -, v, hv, rfl⟩
        have hstep : ∀ u' ∈ Submodule.span ℝ (log '' (H : Set G)),
            ∀ v' ∈ Submodule.span ℝ
              (log '' ((Group.lowerCentralFiltration H i).map H.subtype : Set G)),
            ⁅u', v'⁆ ∈ W := fun u' hu' v' hv' ↦ by
          refine Submodule.span_induction (p := fun u' _ ↦ ⁅u', v'⁆ ∈ W)
            (fun u' hu'_gen ↦ Submodule.span_induction (p := fun v' _ ↦ ⁅u', v'⁆ ∈ W)
              (fun v' hv'_gen ↦ ?_)
              (by simp [W.zero_mem])
              (fun a b _ _ ha hb ↦ by rw [lie_add]; exact W.add_mem ha hb)
              (fun c a _ ha ↦ by rw [lie_smul]; exact W.smul_mem c ha) hv')
            (by simp [W.zero_mem])
            (fun a b _ _ ha hb ↦ by rw [add_lie]; exact W.add_mem ha hb)
            (fun c a _ ha ↦ by rw [smul_lie]; exact W.smul_mem c ha) hu'
          obtain ⟨h₁, hh₁, rfl⟩ := hu'_gen
          obtain ⟨h₂, hh₂, rfl⟩ := hv'_gen
          obtain ⟨h₂', hh₂', rfl⟩ := hh₂
          let u₀ := log h₁
          let v₀ := log h₂'.val
          let P : ℝ → 𝔤 := fun t ↦ _root_.LieAlgebra.bch (_root_.LieAlgebra.bch
            (_root_.LieAlgebra.bch (t • u₀) (t • v₀)) (-(t • u₀))) (-(t • v₀))
          have hP_poly : IsPolySeq P :=
            isPolySeq_bch hbot
              (isPolySeq_bch hbot
                (isPolySeq_bch hbot (isPolySeq_smul_id u₀) (isPolySeq_smul_id v₀))
                (isPolySeq_neg (isPolySeq_smul_id u₀)))
              (isPolySeq_neg (isPolySeq_smul_id v₀))
          obtain ⟨N, c, hc⟩ := hP_poly
          have hc2 := commutator_poly_coeff_two hbot u₀ v₀ c hc
          change ⁅u₀, v₀⁆ ∈ W
          rcases le_or_gt N 2 with hN2 | hN3
          · rw [hc2.2 hN2]; exact W.zero_mem
          · have hPm_mem : ∀ m : ℕ, P (m : ℝ) ∈ W := fun m ↦ by
              have hcomm_mem : ⁅h₁ ^ m, h₂'.val ^ m⁆ ∈
                  (Group.lowerCentralFiltration H (i + 1)).map H.subtype := by
                let g₁ : H := ⟨h₁, hh₁⟩
                have hg_comm : ⁅g₁ ^ m, h₂' ^ m⁆ ∈ Group.lowerCentralFiltration H (i + 1) := by
                  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi_pos.ne'
                  rw [Group.lowerCentralFiltration_succ, hj, Subgroup.lowerCentralSeries_succ,
                    Subgroup.commutator_comm]
                  have hm_i : h₂' ^ m ∈ (⊤ : Subgroup H).lowerCentralSeries j := by
                    rw [← Group.lowerCentralFiltration_succ, show j + 1 = i from hj.symm]
                    exact Subgroup.pow_mem _ hh₂' m
                  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top (g₁ ^ m)) hm_i
                exact ⟨⁅g₁ ^ m, h₂' ^ m⁆, hg_comm, rfl⟩
              have hP_eq : P (m : ℝ) = log ⁅h₁ ^ m, h₂'.val ^ m⁆ := by
                have hpow₁ : lieExp (I := 𝓡 d) ((m : ℝ) • u₀) = h₁ ^ m := by
                  rw [Nat.cast_smul_eq_nsmul, lieExp_nsmul, hright]
                have hpow₂ : lieExp (I := 𝓡 d) ((m : ℝ) • v₀) = h₂'.val ^ m := by
                  rw [Nat.cast_smul_eq_nsmul, lieExp_nsmul, hright]
                apply hleft.injective
                rw [hright]
                have hb1 := (LieAlgebra.bchConverges_of_isNilpotent ((m : ℝ) • u₀)
                  ((m : ℝ) • v₀)).lieExp_mul_lieExp_eq_bch
                have hb2 := (LieAlgebra.bchConverges_of_isNilpotent
                  (_root_.LieAlgebra.bch ((m : ℝ) • u₀) ((m : ℝ) • v₀))
                  (-((m : ℝ) • u₀))).lieExp_mul_lieExp_eq_bch
                have hb3 := (LieAlgebra.bchConverges_of_isNilpotent
                  (_root_.LieAlgebra.bch (_root_.LieAlgebra.bch ((m : ℝ) • u₀) ((m : ℝ) • v₀))
                    (-((m : ℝ) • u₀)))
                  (-((m : ℝ) • v₀))).lieExp_mul_lieExp_eq_bch
                dsimp only [P]
                rw [← hb3, ← hb2, ← hb1, lieExp_neg, lieExp_neg, hpow₁, hpow₂,
                  commutatorElement_def]
              rw [hP_eq]
              exact Submodule.subset_span ⟨⁅h₁ ^ m, h₂'.val ^ m⁆, hcomm_mem, rfl⟩
            let V : Matrix (Fin N) (Fin N) ℝ := Matrix.vandermonde (fun k : Fin N ↦ (k.val : ℝ))
            have hdet : V.det ≠ 0 := by
              rw [Matrix.det_vandermonde]
              refine Finset.prod_ne_zero_iff.mpr fun a _ ↦
                Finset.prod_ne_zero_iff.mpr fun b hb ↦ ?_
              have hab : a < b := Finset.mem_Ioi.mp hb
              have hne : (b.val : ℝ) ≠ (a.val : ℝ) := by
                exact_mod_cast (Fin.val_strictMono hab).ne'
              exact sub_ne_zero.mpr hne
            have hV_inv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hdet)
            have hc_W : c 2 ∈ W := by
              let k : Fin N := ⟨2, hN3⟩
              have hcomb : c k.val = ∑ a : Fin N, V⁻¹ k a • P (a.val : ℝ) := by
                have hsum_a : ∀ a : Fin N, P (a.val : ℝ) = ∑ b : Fin N, V a b • c b.val :=
                    fun a ↦ by
                  rw [hc (a.val : ℝ),
                    ← Fin.sum_univ_eq_sum_range (fun r ↦ (a.val : ℝ) ^ r • c r) N]
                  refine Finset.sum_congr rfl fun b _ ↦ ?_
                  simp [V, Matrix.vandermonde_apply]
                simp_rw [hsum_a, Finset.smul_sum, smul_smul]
                rw [Finset.sum_comm]
                have hkr : ∀ b : Fin N, (∑ a : Fin N, V⁻¹ k a * V a b) • c b.val =
                    if k = b then c b.val else 0 := fun b ↦ by
                  have hmul : (∑ a : Fin N, V⁻¹ k a * V a b) = if k = b then 1 else 0 := by
                    have h1 := congrFun (congrFun hV_inv k) b
                    rw [Matrix.mul_apply, Matrix.one_apply] at h1
                    exact h1
                  rw [hmul]
                  split_ifs <;> simp
                simp_rw [← Finset.sum_smul, hkr]
                simp
              rw [show (2 : ℕ) = k.val from rfl, hcomb]
              exact W.sum_mem fun a _ ↦ W.smul_mem _ (hPm_mem a.val)
            rw [← hc2.1 hN3]
            exact hc_W
        exact hstep u (hspan ▸ Submodule.mem_top) v (ih hv)

end NilpotentLattice

end LieGroup

end PaperLib
