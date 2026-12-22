/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronFieldDim
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import TauCeti.RingTheory.LocalRing.Etale
public import TauCeti.RingTheory.RegularLocalRing.Flat

/-!
# Characteristic `p` Tower Primitives: Separability, `p`-Basis Stages, and Local Étale Lifts

This module provides the local-ring and field-separability building blocks for the
characteristic-`p` Cauchy tower (Case II, `r = d + 1`) used in Néron–Popescu desingularization.

## Main declarations

- `Algebra.subring_closure_pow_eq_top_of_finite_etale_local`: for a finite étale local
  homomorphism `R₀ → B` of prime characteristic `p` with separable residue field extension, `B`
  is generated as a subring by `R₀` and `p`-th powers `B^p`.
- `Algebra.isSeparable_of_eq_adjoinPow`: if a finitely generated `K / k` satisfies
  `K = K^p(Λ̄₀ ∪ Z)` for finite `Z ⊆ K`, then `K / k(Z)` is finite separable and
  `trdeg k (k(Z)) = trdeg k K`.
- `Algebra.exists_stage_pBasis`: extends a finite `p`-independent subset `W₀ ⊆ K` to disjoint
  finite subsets `W, V ⊆ K` of total cardinality `D + trdeg k K` with `Λ̄₀ ∪ W` `p`-independent
  in `κ`, `V ⊆ κ^p(Λ̄₀ ∪ W)`, and `K = K^p(Λ̄₀ ∪ W ∪ V)`.
- `Algebra.exists_stage_local_etale`: constructs the regular local polynomial localization
  `R_loc = (k[W ⊔ V])_Q` of Krull dimension `D` together with a finite étale local
  `R_loc`-algebra `B` having residue field `K` and `B = R_loc · B^p`.
-/

public section

universe u

open scoped Polynomial
open IsLocalRing

namespace Algebra

section FiniteEtalePow

/-- For a finite étale local homomorphism `R₀ → B` of prime characteristic `p` whose residue field
extension is separable, `B` is generated as a subring by `R₀` and `p`-th powers `B^p`. -/
theorem subring_closure_pow_eq_top_of_finite_etale_local {R₀ B : Type u} [CommRing R₀]
    [IsLocalRing R₀] [CommRing B] [IsLocalRing B] [Algebra R₀ B]
    [IsLocalHom (algebraMap R₀ B)] [Module.Finite R₀ B] [Algebra.Etale R₀ B]
    [Algebra.IsSeparable (ResidueField R₀) (ResidueField B)]
    (p : ℕ) [Fact p.Prime] [CharP R₀ p] :
    Subring.closure (Set.range (algebraMap R₀ B) ∪ Set.range (fun b : B ↦ b ^ p)) = ⊤ := by
  have hp : p.Prime := Fact.out
  set S : Subring B :=
    Subring.closure (Set.range (algebraMap R₀ B) ∪ Set.range (fun b : B ↦ b ^ p))
  have hunit_mem : ∀ {x : B}, x ∈ S → IsUnit x → ∀ y : B, x * y = 1 → y ∈ S := by
    intro x hx _ y hxy
    have hy : y = x ^ (p - 1) * y ^ p := by
      have h1 : x ^ (p - 1) * y ^ p = (x * y) ^ (p - 1) * y := by
        rw [mul_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.one_le]
      rw [h1, hxy, one_pow, one_mul]
    rw [hy]
    exact S.mul_mem (S.pow_mem hx (p - 1)) (Subring.subset_closure (Or.inr ⟨y, rfl⟩))
  have hS_unit_iff : ∀ a : S, IsUnit a ↔ IsUnit (a : B) := by
    intro a
    refine ⟨fun h ↦ h.map S.subtype, fun h ↦ ?_⟩
    obtain ⟨u, hu⟩ := h
    have hinv_mem : (↑u⁻¹ : B) ∈ S :=
      hunit_mem a.property (hu ▸ u.isUnit) ↑u⁻¹ (by rw [← hu]; exact u.mul_inv)
    have hmul : a * ⟨↑u⁻¹, hinv_mem⟩ = 1 :=
      Subtype.ext (by change (a : B) * ↑u⁻¹ = 1; rw [← hu]; exact u.mul_inv)
    exact ⟨⟨a, ⟨↑u⁻¹, hinv_mem⟩, hmul, mul_comm a ⟨↑u⁻¹, hinv_mem⟩ ▸ hmul⟩, rfl⟩
  have hS_local : IsLocalRing S :=
    IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ by
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (a : B) with h | h
      · exact Or.inl ((hS_unit_iff a).mpr h)
      · exact Or.inr ((hS_unit_iff (1 - a)).mpr h)
  have hS_localHom : IsLocalHom S.subtype :=
    ⟨fun a ha ↦ (hS_unit_iff a).mpr ha⟩
  let φR₀S : R₀ →+* S :=
    (algebraMap R₀ B).codRestrict S fun r ↦ Subring.subset_closure (Or.inl ⟨r, rfl⟩)
  let : Algebra R₀ S := φR₀S.toAlgebra
  let : Algebra S B := S.subtype.toAlgebra
  have : IsScalarTower R₀ S B := IsScalarTower.of_algebraMap_eq' rfl
  have hφ_local : IsLocalHom (algebraMap R₀ S) :=
    ⟨fun r hr ↦ isUnit_of_map_unit (algebraMap R₀ B) r ((hS_unit_iff _).mp hr)⟩
  have hFin_SB : Module.Finite S B := Module.Finite.of_restrictScalars_finite R₀ S B
  have hmap_max : (maximalIdeal S).map (algebraMap S B) = maximalIdeal B := by
    have h1 : (maximalIdeal R₀).map (algebraMap R₀ B) = maximalIdeal B :=
      Algebra.FormallyUnramified.map_maximalIdeal (R := R₀) (S := B)
    have h2 : (maximalIdeal R₀).map (algebraMap R₀ S) ≤ maximalIdeal S :=
      Ideal.map_le_iff_le_comap.mpr fun r hr ↦ by
        rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        exact (mem_nonunits_iff.mp (mem_maximalIdeal _ |>.mp hr))
          (isUnit_of_map_unit (algebraMap R₀ S) r hu)
    have h3 : (maximalIdeal S).map (algebraMap S B) ≤ maximalIdeal B :=
      Ideal.map_le_iff_le_comap.mpr fun s hs ↦ by
        rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        exact (mem_nonunits_iff.mp (mem_maximalIdeal _ |>.mp hs))
          (isUnit_of_map_unit (algebraMap S B) s hu)
    refine le_antisymm h3 ?_
    rw [← h1, IsScalarTower.algebraMap_eq R₀ S B, ← Ideal.map_map]
    exact Ideal.map_mono h2
  have : IsScalarTower (ResidueField R₀) (ResidueField S) (ResidueField B) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      obtain ⟨r, rfl⟩ := residue_surjective x
      change ResidueField.map (algebraMap R₀ B) (residue R₀ r) =
        ResidueField.map (algebraMap S B) (ResidueField.map (algebraMap R₀ S) (residue R₀ r))
      rw [ResidueField.map_residue, ResidueField.map_residue, ResidueField.map_residue]
      rfl
  have hSep_SB : Algebra.IsSeparable (ResidueField S) (ResidueField B) :=
    Algebra.isSeparable_tower_top_of_isSeparable (ResidueField R₀) (ResidueField S) (ResidueField B)
  have hCharResB : CharP (ResidueField B) p :=
    (CharP.charP_iff_prime_eq_zero hp).mpr (by
      rw [← map_natCast ((residue B).comp (algebraMap R₀ B)), CharP.cast_eq_zero, map_zero])
  have hCharResS : CharP (ResidueField S) p :=
    (CharP.charP_iff_prime_eq_zero hp).mpr (by
      rw [← map_natCast ((residue S).comp (algebraMap R₀ S)), CharP.cast_eq_zero, map_zero])
  have : ExpChar (ResidueField S) p := .prime hp
  have : ExpChar (ResidueField B) p := .prime hp
  have hPI_SB : IsPurelyInseparable (ResidueField S) (ResidueField B) := by
    rw [isPurelyInseparable_iff_pow_mem (ResidueField S) p]
    intro y
    obtain ⟨b, rfl⟩ := residue_surjective y
    refine ⟨1, residue S ⟨b ^ p, Subring.subset_closure (Or.inr ⟨b, rfl⟩)⟩, ?_⟩
    change ResidueField.map S.subtype (residue S ⟨b ^ p, _⟩) = (residue B b) ^ (p ^ 1)
    rw [pow_one, ResidueField.map_residue]
    exact map_pow (residue B) b p
  have hRes_surj : Function.Surjective (algebraMap (ResidueField S) (ResidueField B)) :=
    fun y ↦ IsPurelyInseparable.inseparable (ResidueField S) y
      (Algebra.IsSeparable.isSeparable (ResidueField S) y)
  let N : Submodule S B := Submodule.span S {(1 : B)}
  have htop_le : (⊤ : Submodule S B) ≤ N ⊔ maximalIdeal S • (⊤ : Submodule S B) := by
    intro b _
    obtain ⟨a₀, ha₀⟩ := hRes_surj (residue B b)
    obtain ⟨a, rfl⟩ := residue_surjective a₀
    have hdiff : b - (a : B) ∈ maximalIdeal B := by
      rw [← residue_eq_zero_iff, map_sub]
      have hEq : residue B (a : B) = residue B b := by
        rw [← ha₀]
        exact (ResidueField.map_residue (algebraMap S B) a).symm
      rw [hEq, sub_self]
    have hmem_N : (a : B) ∈ N := by
      rw [show (a : B) = a • (1 : B) from (mul_one _).symm]
      exact Submodule.smul_mem N a (Submodule.subset_span rfl)
    have hmem_smul : b - (a : B) ∈ maximalIdeal S • (⊤ : Submodule S B) := by
      rw [Ideal.smul_top_eq_map]
      exact hmap_max.symm ▸ hdiff
    simpa [add_sub_cancel] using Submodule.add_mem_sup hmem_N hmem_smul
  have hN_top : N = ⊤ := by
    have hfg : (⊤ : Submodule S B).FG := Module.Finite.fg_top
    have hle : (⊤ : Submodule S B) ≤ N :=
      Submodule.le_of_le_smul_of_le_jacobson hfg (ringJacobson_eq_maximalIdeal S).ge htop_le
    exact le_antisymm le_top hle
  refine le_antisymm le_top fun b _ ↦ ?_
  have hb : b ∈ N := hN_top.symm ▸ trivial
  rw [Submodule.mem_span_singleton] at hb
  obtain ⟨a, ha⟩ := hb
  rw [← ha]
  change (a : B) * 1 ∈ S
  rw [mul_one]
  exact a.property

end FiniteEtalePow

section StagePBasis

private lemma isAlgebraic_of_eq_adjoinPow {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (K : IntermediateField k κ) [CharP K p] (hK_fg : K.FG)
    (FK_if : IntermediateField k K)
    (hFK_top : adjoinPow p K (FK_if : Set K) = ⊤) :
    Algebra.IsAlgebraic FK_if K := by
  classical
  have hp : p.Prime := Fact.out
  have hFinTr : FinTrdeg FK_if K := by
    obtain ⟨S, hS⟩ := hK_fg
    let S_K : Finset K := S.attach.image fun x ↦
      ⟨x.val, hS ▸ IntermediateField.subset_adjoin k (S : Set κ) x.property⟩
    refine ⟨IntermediateField.adjoin FK_if (S_K : Set K),
      IntermediateField.fg_adjoin_of_finite S_K.finite_toSet, ?_⟩
    have htop : IntermediateField.adjoin FK_if (S_K : Set K) = ⊤ := by
      refine le_antisymm le_top fun x _ ↦ ?_
      have hx_in : (x : κ) ∈ IntermediateField.adjoin k (S : Set κ) := hS ▸ x.property
      let E_κ : IntermediateField k κ :=
        ((IntermediateField.adjoin FK_if (S_K : Set K)).restrictScalars k).map K.val
      have hle : IntermediateField.adjoin k (S : Set κ) ≤ E_κ := by
        rw [IntermediateField.adjoin_le_iff]
        intro s hs
        have hsK : s ∈ K := hS ▸ IntermediateField.subset_adjoin k (S : Set κ) hs
        refine ⟨⟨s, hsK⟩, IntermediateField.subset_adjoin FK_if (S_K : Set K)
          (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩)), rfl⟩
      obtain ⟨y, hy, hyx⟩ := hle hx_in
      exact (Subtype.ext hyx) ▸ hy
    rw [htop]
    infer_instance
  obtain ⟨Y, hY⟩ := exists_finset_isTranscendenceBasis FK_if K
  have hY0 : Y.card = 0 := by
    let M : Subfield K := Subfield.closure ((FK_if.toSubfield : Set K) ∪ (Y : Set K))
    let FM : Subfield K :=
      Subfield.closure ((fun x : M ↦ (x : K) ^ p) '' Set.univ ∪ (FK_if.toSubfield : Set K))
    have hFM_le_M : FM ≤ M := Subfield.closure_le.mpr (Set.union_subset
      (by rintro _ ⟨x, -, rfl⟩; exact M.pow_mem x.property p)
      (fun x hx ↦ Subfield.subset_closure (Or.inl hx)))
    let : Algebra FM M := (Subfield.inclusion hFM_le_M).toAlgebra
    have : IsScalarTower FM M K := IsScalarTower.of_algebraMap_eq' rfl
    have hfin_FM_M : Module.finrank FM M = p ^ Y.card := by
      let instA : Algebra FK_if.toSubfield FK_if.toSubfield := (Subfield.inclusion le_rfl).toAlgebra
      have hinst : instA = Algebra.id FK_if.toSubfield := Algebra.algebra_ext _ _ fun _ ↦ rfl
      have hfin1 : @Module.Finite FK_if.toSubfield FK_if.toSubfield _ _ instA.toModule :=
        hinst.symm ▸ (inferInstance : Module.Finite FK_if.toSubfield FK_if.toSubfield)
      have hfr1 : @Module.finrank FK_if.toSubfield FK_if.toSubfield _ _ instA.toModule = 1 :=
        hinst.symm ▸ Module.finrank_self FK_if.toSubfield
      have h1 := @finrank_adjoin_over_pow_base K _ p _ _ FK_if.toSubfield FK_if.toSubfield le_rfl
        (fun x hx ↦ FK_if.toSubfield.pow_mem hx p) Y hY.1 hfin1
      dsimp only at h1
      rw [hfr1, one_mul] at h1
      exact h1
    let M_if : IntermediateField FK_if K :=
      IntermediateField.adjoin FK_if (Set.range ((↑) : Y → K))
    have hM_if_eq : M_if.toSubfield = M := by
      refine le_antisymm ?_ ?_
      · intro x hx
        let M_int : IntermediateField FK_if K :=
          { M with algebraMap_mem' := fun r ↦ Subfield.subset_closure (Or.inl r.property) }
        have hle : M_if ≤ M_int := IntermediateField.adjoin_le_iff.mpr (by
          rintro _ ⟨y, rfl⟩; exact Subfield.subset_closure (Or.inr y.property))
        exact hle hx
      · refine Subfield.closure_le.mpr (Set.union_subset
          (fun x hx ↦ IntermediateField.algebraMap_mem M_if ⟨x, hx⟩)
          (fun y hy ↦ IntermediateField.subset_adjoin FK_if _ ⟨⟨y, hy⟩, rfl⟩))
    have hAlg_M : Algebra.IsAlgebraic (M_if.restrictScalars k) K := hY.isAlgebraic_field
    have hFin_M_if : Module.Finite M_if K :=
      finiteDimensional_of_fg_of_isAlgebraic K hK_fg (M_if.restrictScalars k)
    have hFin_M : FiniteDimensional M K := by
      let eM : M_if ≃+* M :=
        { toFun := fun a ↦ ⟨a.val, (SetLike.ext_iff.mp hM_if_eq a.val).mp a.property⟩
          invFun := fun a ↦ ⟨a.val, (SetLike.ext_iff.mp hM_if_eq a.val).mpr a.property⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
      let fM : K →ₛₗ[eM.toRingHom] K :=
        { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      exact Module.Finite.of_surjective fM Function.surjective_id
    let Mpow : Subfield K := Subfield.map (frobenius K p) M
    let Kpow : Subfield K := (frobenius K p).fieldRange
    have hMpow_le_Kpow : Mpow ≤ Kpow := by rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩
    let : Algebra Mpow Kpow := (Subfield.inclusion hMpow_le_Kpow).toAlgebra
    have hfin_pow : Module.finrank Mpow Kpow = Module.finrank M K := by
      let eMp : M ≃+* Mpow :=
        { toFun := fun x ↦ ⟨x.val ^ p, ⟨x.val, x.property, rfl⟩⟩
          invFun := fun y ↦ ⟨y.property.choose, y.property.choose_spec.1⟩
          left_inv := fun x ↦ Subtype.ext ((frobenius_inj K p) (by
            change (Exists.choose _ : K) ^ p = x.val ^ p
            exact (Exists.choose_spec (⟨x.val, x.property, rfl⟩ : ∃ a ∈ M, frobenius K p a =
              x.val ^ p)).2))
          right_inv := fun y ↦ Subtype.ext y.property.choose_spec.2
          map_mul' := fun x y ↦ Subtype.ext (mul_pow x.val y.val p)
          map_add' := fun x y ↦ Subtype.ext (add_pow_char x.val y.val p) }
      let eKp : K ≃ Kpow :=
        { toFun := fun x ↦ ⟨x ^ p, ⟨x, rfl⟩⟩
          invFun := fun y ↦ y.property.choose
          left_inv := fun x ↦ (frobenius_inj K p) (by
            change (Exists.choose _ : K) ^ p = x ^ p
            exact Exists.choose_spec (⟨x, rfl⟩ : ∃ a : K, frobenius K p a = x ^ p))
          right_inv := fun y ↦ Subtype.ext y.property.choose_spec }
      exact (finrank_eq_of_semilinearEquiv eMp eKp
        (fun x y ↦ Subtype.ext (add_pow_char x y p))
        (fun r x ↦ Subtype.ext (mul_pow r.val x p))).symm
    have hfin_Kpow_inst : FiniteDimensional Mpow Kpow :=
      FiniteDimensional.of_finrank_pos (by rw [hfin_pow]; exact Module.finrank_pos)
    let n := Module.finrank M K
    let bPow : Module.Basis (Fin n) Mpow Kpow :=
      (Module.finBasis Mpow Kpow).reindex (finCongr hfin_pow)
    let eK : Fin n → K := fun i ↦ (bPow i : K)
    have hspan_K : Submodule.span FM (Set.range eK) = ⊤ := by
      let V : Submodule FM K := Submodule.span FM (Set.range eK)
      have hV_fin : Module.Finite FM V := Module.Finite.span_of_finite FM (Set.finite_range _)
      have hKpow_sub : ∀ z : Kpow, (z : K) ∈ V := by
        intro z
        have hz_eq : (z : K) = ∑ i : Fin n, (⟨(bPow.repr z i : K), by
            obtain ⟨a, ha, ha_eq⟩ := (bPow.repr z i).property
            rw [← ha_eq]
            exact Subfield.subset_closure (Or.inl ⟨⟨a, ha⟩, trivial, rfl⟩)⟩ : FM) • eK i := by
          have h1 : Kpow.subtype (∑ i : Fin n, bPow.repr z i • bPow i) = (z : K) := by
            rw [bPow.sum_repr]; rfl
          rw [map_sum] at h1
          exact h1.symm
        rw [hz_eq]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hV_one : (1 : K) ∈ V := hKpow_sub 1
      have hV_mul : ∀ x ∈ V, ∀ y ∈ V, x * y ∈ V :=
        span_mul_closed eK fun i j ↦ hKpow_sub (bPow i * bPow j)
      let SF : Subfield K :=
        { carrier := V, zero_mem' := V.zero_mem, one_mem' := hV_one, add_mem' := V.add_mem,
          neg_mem' := V.neg_mem, mul_mem' := fun hx hy ↦ hV_mul _ hx _ hy,
          inv_mem' := fun {x} hx ↦ inv_mem_of_finite_mul_closed V hV_one hV_mul hx }
      have htop_SF : adjoinPow p K (FK_if : Set K) ≤ SF := adjoinPow_le_iff.mpr ⟨
        fun a ↦ hKpow_sub ⟨a ^ p, ⟨a, rfl⟩⟩,
        fun y hy ↦ by
          have : y = (⟨y, Subfield.subset_closure (Or.inr hy)⟩ : FM) • (1 : K) := by
            change y = y * 1; rw [mul_one]
          rw [this]
          exact Submodule.smul_mem V _ hV_one⟩
      rw [hFK_top] at htop_SF
      exact le_antisymm le_top fun x _ ↦ htop_SF trivial
    have hfin_FM_M_inst : FiniteDimensional FM M :=
      FiniteDimensional.of_finrank_pos (by rw [hfin_FM_M]; exact pow_pos hp.pos _)
    have hfin_FM_K_inst : FiniteDimensional FM K := Module.Finite.trans M K
    have hle_n : Module.finrank FM K ≤ n := by
      have h1 := finrank_span_le_card (R := FM) (Set.range eK)
      rw [hspan_K, finrank_top, Set.toFinset_card] at h1
      have h2 : Fintype.card (Set.range eK) ≤ n := by
        simpa [Fintype.card_fin] using Fintype.card_range_le eK
      exact h1.trans h2
    rw [← Module.finrank_mul_finrank FM M K, hfin_FM_M] at hle_n
    have hp_le : p ^ Y.card ≤ 1 := by
      have hn_pos : 0 < n := Module.finrank_pos
      nlinarith
    by_contra hne
    have h1 : p ≤ p ^ Y.card := by
      simpa using Nat.pow_le_pow_right hp.pos (Nat.pos_of_ne_zero hne)
    have h2 : 1 < p := hp.one_lt
    omega
  have htrdeg0 : Algebra.trdeg FK_if K = 0 := by
    have hc := hY.cardinalMk_eq_trdeg
    rw [Cardinal.mk_fintype, Fintype.card_coe, hY0, Nat.cast_zero] at hc
    exact hc.symm
  exact trdeg_eq_zero_iff.mp htrdeg0

/-- If a finitely generated intermediate field `K : IntermediateField k κ` in prime characteristic
`p` satisfies `adjoinPow p K (algebraMap k K '' Λ₀ ∪ {x : K | (x : κ) ∈ Z}) = ⊤` for a finite
`Z ⊆ K`, then setting `F = IntermediateField.adjoin k (Z : Set κ) ≤ K`, the extension `K / F` is
algebraic, finite, and separable, and `Algebra.trdeg k F = Algebra.trdeg k K`. -/
theorem isSeparable_of_eq_adjoinPow {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP κ p]
    {Λ₀ : Set k} (K : IntermediateField k κ) (hK_fg : K.FG)
    (Z : Finset κ) (hZ_sub : (Z : Set κ) ⊆ K)
    (hZ_top : adjoinPow p K (algebraMap k K '' Λ₀ ∪ {x : K | (x : κ) ∈ Z}) = ⊤) :
    let F : IntermediateField k κ := IntermediateField.adjoin k (Z : Set κ)
    ∃ hFK : F ≤ K,
      let : Algebra F K := (IntermediateField.inclusion hFK).toAlgebra
      Algebra.IsAlgebraic F K ∧ Module.Finite F K ∧ Algebra.IsSeparable F K ∧
        Algebra.trdeg k F = Algebra.trdeg k K := by
  classical
  have hp : p.Prime := Fact.out
  have hCharK : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  intro F
  have hFK : F ≤ K := IntermediateField.adjoin_le_iff.mpr hZ_sub
  let : Algebra F K := (IntermediateField.inclusion hFK).toAlgebra
  have : IsScalarTower k F K := IsScalarTower.of_algebraMap_eq' rfl
  let FK_if : IntermediateField k K :=
    IntermediateField.adjoin k {x : K | (x : κ) ∈ Z}
  have hF_eq : FK_if.map K.val = F := by
    refine le_antisymm ?_ ?_
    · rw [IntermediateField.map_le_iff_le_comap, IntermediateField.adjoin_le_iff]
      intro x hx
      exact IntermediateField.subset_adjoin k (Z : Set κ) hx
    · rw [IntermediateField.adjoin_le_iff]
      intro z hz
      exact ⟨⟨z, hZ_sub hz⟩, IntermediateField.subset_adjoin k _ hz, rfl⟩
  have hFK_top : adjoinPow p K (FK_if : Set K) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← hZ_top]
    refine adjoinPow_mono (Set.union_subset ?_ ?_)
    · rintro _ ⟨a, -, rfl⟩; exact IntermediateField.algebraMap_mem FK_if a
    · intro x hx; exact IntermediateField.subset_adjoin k _ hx
  have hAlg_FK : Algebra.IsAlgebraic FK_if K :=
    isAlgebraic_of_eq_adjoinPow p K hK_fg FK_if hFK_top
  have hFin_FK : Module.Finite FK_if K := finiteDimensional_of_fg_of_isAlgebraic K hK_fg FK_if
  have hSep_FK : Algebra.IsSeparable FK_if K := by
    have : ExpChar FK_if p := .prime hp
    have : ExpChar K p := .prime hp
    set S_sep := separableClosure FK_if K
    have : IsPurelyInseparable S_sep K := separableClosure.isPurelyInseparable FK_if K
    have hpow_gen : ∀ m : ℕ,
        Subfield.closure (Set.range (fun a : K ↦ a ^ (p ^ m)) ∪ (FK_if : Set K)) = ⊤ := by
      intro m
      induction m with
      | zero =>
        refine le_antisymm le_top fun x _ ↦
          Subfield.subset_closure (Or.inl ⟨x, by simp⟩)
      | succ m ihm =>
        let E_m : Subfield K :=
          Subfield.closure (Set.range (fun a : K ↦ a ^ (p ^ (m + 1))) ∪ (FK_if : Set K))
        have hFrob_le : ∀ a : K, a ^ p ∈ E_m := fun a ↦ by
          let S_pre : Subfield K := E_m.comap (frobenius K p)
          have htop_pre : Subfield.closure (Set.range (fun b : K ↦ b ^ (p ^ m)) ∪ (FK_if : Set K)) ≤
              S_pre := Subfield.closure_le.mpr (Set.union_subset
            (by
              rintro _ ⟨b, rfl⟩
              change (b ^ (p ^ m)) ^ p ∈ E_m
              rw [← pow_mul, ← pow_succ]
              exact Subfield.subset_closure (Or.inl ⟨b, rfl⟩))
            (fun y hy ↦ by
              change y ^ p ∈ E_m
              exact Subfield.subset_closure (Or.inr (pow_mem hy p))))
          rw [ihm] at htop_pre
          exact htop_pre trivial
        have hle : adjoinPow p K (FK_if : Set K) ≤ E_m :=
          adjoinPow_le_iff.mpr ⟨hFrob_le, fun y hy ↦ Subfield.subset_closure (Or.inr hy)⟩
        rw [hFK_top] at hle
        exact le_antisymm le_top hle
    let bK := Module.finBasis FK_if K
    have hex_m : ∀ i, ∃ m : ℕ, (bK i) ^ (p ^ m) ∈ S_sep := fun i ↦ by
      obtain ⟨m, ⟨s, hs⟩⟩ := (isPurelyInseparable_iff_pow_mem S_sep p).mp inferInstance (bK i)
      exact ⟨m, hs ▸ s.property⟩
    choose m_of hm_of using hex_m
    let M_exp : ℕ := Finset.univ.sup m_of
    have hpow_S : ∀ a : K, a ^ (p ^ M_exp) ∈ S_sep := fun a ↦ by
      rw [← bK.sum_repr a, sum_pow_char_pow]
      refine S_sep.sum_mem fun i _ ↦ ?_
      change ((bK.repr a i : K) * bK i) ^ (p ^ M_exp) ∈ S_sep
      rw [mul_pow]
      refine S_sep.mul_mem
        (pow_mem (IntermediateField.algebraMap_mem S_sep (bK.repr a i)) _) ?_
      have hle : m_of i ≤ M_exp := Finset.le_sup (f := m_of) (Finset.mem_univ i)
      have hpow_eq : (bK i) ^ (p ^ M_exp) = ((bK i) ^ (p ^ m_of i)) ^ (p ^ (M_exp - m_of i)) := by
        rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hle]
      rw [hpow_eq]
      exact pow_mem (hm_of i) _
    have hS_top : S_sep = ⊤ := by
      have hle : Subfield.closure (Set.range (fun a : K ↦ a ^ (p ^ M_exp)) ∪ (FK_if : Set K)) ≤
          S_sep.toSubfield := Subfield.closure_le.mpr (Set.union_subset
        (by rintro _ ⟨a, rfl⟩; exact hpow_S a)
        (fun y hy ↦ IntermediateField.algebraMap_mem S_sep ⟨y, hy⟩))
      rw [hpow_gen M_exp] at hle
      exact le_antisymm le_top fun x _ ↦ hle trivial
    exact (separableClosure.eq_top_iff FK_if K).mp hS_top
  let eF : F ≃ₐ[k] FK_if :=
    { toFun := fun a ↦ ⟨⟨a.val, hFK a.property⟩, by
        have h1 : a.val ∈ FK_if.map K.val := hF_eq.symm ▸ a.property
        obtain ⟨b, hb, hba⟩ := h1
        exact (Subtype.ext hba : b = ⟨a.val, hFK a.property⟩) ▸ hb⟩
      invFun := fun a ↦ ⟨a.val.val, hF_eq ▸ ⟨a.val, a.property, rfl⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcomp_eF : (algebraMap F K).comp eF.symm.toRingHom = algebraMap FK_if K := by
    ext a; rfl
  have hAlg_F : Algebra.IsAlgebraic F K := ⟨fun x ↦ by
    obtain ⟨P, hPne, hPx⟩ := hAlg_FK.isAlgebraic x
    refine ⟨P.map eF.symm.toRingHom, ?_, ?_⟩
    · intro h0
      exact hPne (Polynomial.map_injective eF.symm.toRingHom eF.symm.injective (by simpa using h0))
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp_eF, ← Polynomial.aeval_def]
      exact hPx⟩
  have hFin_F : Module.Finite F K := by
    let fF : K →ₛₗ[eF.symm.toRingHom] K :=
      { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact Module.Finite.of_surjective fF Function.surjective_id
  have hSep_F : Algebra.IsSeparable F K := ⟨fun x ↦ by
    have hPsep : Polynomial.Separable (minpoly FK_if x) := Algebra.IsSeparable.isSeparable FK_if x
    have hmap_sep : Polynomial.Separable ((minpoly FK_if x).map eF.symm.toRingHom) :=
      Polynomial.Separable.map hPsep
    have hroot : Polynomial.aeval (R := F) x ((minpoly FK_if x).map eF.symm.toRingHom) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp_eF, ← Polynomial.aeval_def]
      exact minpoly.aeval FK_if x
    exact Polynomial.Separable.of_dvd hmap_sep (minpoly.dvd F x hroot)⟩
  have htrdeg_eq : Algebra.trdeg k F = Algebra.trdeg k K := by
    rw [← trdeg_add_eq k F (A := K), trdeg_eq_zero_iff.mpr hAlg_F, add_zero]
  exact ⟨hFK, hAlg_F, hFin_F, hSep_F, htrdeg_eq⟩

/-- **Stage `p`-basis construction**: Given a `p`-basis `Λ₀ ⊔ Set.range t` of `k` (with
`t : Fin D → k` injective) in prime characteristic `p`, a finitely generated intermediate field
`K : IntermediateField k κ`, and a finite `W₀ ⊆ K` disjoint from `Λ̄₀` with `Λ̄₀ ∪ W₀`
`p`-independent in `κ`, extends `W₀` to disjoint finite subsets `W, V ⊆ K` disjoint from `Λ̄₀`
with `W.card + V.card = D + (Algebra.trdeg k K).toNat`, `Λ̄₀ ∪ W` `p`-independent in `κ`,
`V ⊆ κ^p(Λ̄₀ ∪ W)`, and `K = K^p(Λ̄₀ ∪ W ∪ V)`. -/
theorem exists_stage_pBasis {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP κ p]
    {Λ₀ : Set k} {D : ℕ} {t : Fin D → k} (ht_inj : Function.Injective t)
    (hdisj : Disjoint Λ₀ (Set.range t))
    (hΛ_pi_k : PIndep p k (Λ₀ ∪ Set.range t))
    (hΛ_top_k : adjoinPow p k (Λ₀ ∪ Set.range t) = ⊤)
    (hΛ₀_pi_κ : PIndep p κ (algebraMap k κ '' Λ₀))
    (K : IntermediateField k κ) (hK_fg : K.FG)
    (W₀ : Finset κ) (hW₀_sub : (W₀ : Set κ) ⊆ K)
    (hW₀_disj : Disjoint (algebraMap k κ '' Λ₀) (W₀ : Set κ))
    (hW₀_pi : PIndep p κ (algebraMap k κ '' Λ₀ ∪ (W₀ : Set κ))) :
    ∃ W V : Finset κ,
      W₀ ⊆ W ∧ (W : Set κ) ⊆ K ∧ (V : Set κ) ⊆ K ∧
      Disjoint (algebraMap k κ '' Λ₀) (W : Set κ) ∧
      Disjoint (algebraMap k κ '' Λ₀) (V : Set κ) ∧
      Disjoint W V ∧
      W.card + V.card = D + (Algebra.trdeg k K).toNat ∧
      PIndep p κ (algebraMap k κ '' Λ₀ ∪ (W : Set κ)) ∧
      (∀ v ∈ V, v ∈ adjoinPow p κ (algebraMap k κ '' Λ₀ ∪ (W : Set κ))) ∧
      adjoinPow p K (algebraMap k K '' Λ₀ ∪ {x : K | (x : κ) ∈ (W : Set κ) ∪ (V : Set κ)}) = ⊤ := by
  classical
  have hp : p.Prime := Fact.out
  have hCharK : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  set r := (Algebra.trdeg k K).toNat
  set FK : Subfield K := adjoinPow p K (algebraMap k K '' Λ₀)
  have hfin_K : Module.finrank FK K = p ^ (D + r) :=
    finrank_adjoinPow_eq p ht_inj hdisj hΛ_pi_k hΛ_top_k hΛ₀_pi_κ K hK_fg
  have hfin_K_inst : FiniteDimensional FK K :=
    FiniteDimensional.of_finrank_pos (by rw [hfin_K]; exact pow_pos hp.pos _)
  have hstep_dim : ∀ (U : Finset K),
      Disjoint (algebraMap k K '' Λ₀) (U : Set K) →
      PIndep p K (algebraMap k K '' Λ₀ ∪ (U : Set K)) →
      let EU : Subfield K := adjoinPow p K (algebraMap k K '' Λ₀ ∪ (U : Set K))
      let : Algebra FK EU := (Subfield.inclusion (adjoinPow_mono Set.subset_union_left)).toAlgebra
      Module.finrank FK EU = p ^ U.card := by
    intro U hU_disj hU_pi
    induction U using Finset.induction with
    | empty =>
      intro EU _
      have hEU : EU = FK := by simp [EU, FK]
      let e0 : EU ≃ₗ[FK] FK :=
        { toFun := fun x ↦ ⟨x.val, (SetLike.ext_iff.mp hEU x.val).mp x.property⟩
          invFun := fun x ↦ ⟨x.val, (SetLike.ext_iff.mp hEU x.val).mpr x.property⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      simpa using e0.finrank_eq.trans (Module.finrank_self FK)
    | @insert a U' ha_not ih =>
      intro EU _
      have hU'_disj : Disjoint (algebraMap k K '' Λ₀) (U' : Set K) :=
        hU_disj.mono_right (Finset.coe_subset.mpr (Finset.subset_insert a U'))
      have hU'_pi : PIndep p K (algebraMap k K '' Λ₀ ∪ (U' : Set K)) :=
        hU_pi.mono (Set.union_subset_union_right _
          (Finset.coe_subset.mpr (Finset.subset_insert a U')))
      let EU' : Subfield K := adjoinPow p K (algebraMap k K '' Λ₀ ∪ (U' : Set K))
      let : Algebra FK EU' :=
        (Subfield.inclusion (adjoinPow_mono Set.subset_union_left)).toAlgebra
      have hle' : EU' ≤ EU := adjoinPow_mono (Set.union_subset_union_right _
        (Finset.coe_subset.mpr (Finset.subset_insert a U')))
      let : Algebra EU' EU := (Subfield.inclusion hle').toAlgebra
      have : IsScalarTower FK EU' EU := IsScalarTower.of_algebraMap_eq' rfl
      have hih := ih hU'_disj hU'_pi
      have ha_not_EU' : a ∉ EU' := by
        have ha_in : a ∈ algebraMap k K '' Λ₀ ∪ ((insert a U' : Finset K) : Set K) :=
          Or.inr (Finset.mem_coe.mpr (Finset.mem_insert_self a U'))
        have hdiff : (algebraMap k K '' Λ₀ ∪ ((insert a U' : Finset K) : Set K)) \ {a} =
            algebraMap k K '' Λ₀ ∪ (U' : Set K) := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_union, Finset.mem_coe, Finset.mem_insert,
            Set.mem_singleton_iff]
          constructor
          · rintro ⟨hΛ | (rfl | hx'), hne⟩
            · exact Or.inl hΛ
            · exact absurd rfl hne
            · exact Or.inr hx'
          · rintro (hΛ | hx')
            · exact ⟨Or.inl hΛ, fun h ↦ Set.disjoint_left.mp hU_disj
                (h ▸ hΛ) (Finset.mem_coe.mpr (Finset.mem_insert_self a U'))⟩
            · exact ⟨Or.inr (Or.inr hx'), fun h ↦ ha_not (h ▸ hx')⟩
        have hnot := (pIndep_iff.mp hU_pi) a ha_in
        rwa [hdiff] at hnot
      have hEU_eq : EU = (IntermediateField.adjoin EU' ({a} : Set K)).toSubfield := by
        have h1 : algebraMap k K '' Λ₀ ∪ ((insert a U' : Finset K) : Set K) =
            insert a (algebraMap k K '' Λ₀ ∪ (U' : Set K)) := by
          ext x; simp [or_comm]
        rw [show EU = adjoinPow p K (insert a (algebraMap k K '' Λ₀ ∪ (U' : Set K))) by
          dsimp only [EU]; rw [h1]]
        exact adjoinPow_insert_eq_adjoin _ a
      have hfin_step : Module.finrank EU' EU = p := by
        have h1 := (minpoly_and_finrank_of_pow_mem
          (frobenius_range_le_adjoinPow (p := p) (algebraMap k K '' Λ₀ ∪ (U' : Set K)))
          ha_not_EU').2.2
        have h2 : Module.finrank EU' EU =
            Module.finrank EU' (IntermediateField.adjoin EU' ({a} : Set K)) := by
          let eE : ↥(IntermediateField.adjoin EU' ({a} : Set K)) ≃ₗ[EU'] EU :=
            { toFun := fun x ↦ ⟨x.val, (SetLike.ext_iff.mp hEU_eq x.val).mpr x.property⟩
              invFun := fun x ↦ ⟨x.val, (SetLike.ext_iff.mp hEU_eq x.val).mp x.property⟩
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
              map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          exact eE.finrank_eq.symm
        exact h2.trans h1
      have hfin_EU' : FiniteDimensional FK EU' :=
        FiniteDimensional.of_finrank_pos (by rw [hih]; exact pow_pos hp.pos _)
      have hfin_step_inst : FiniteDimensional EU' EU :=
        FiniteDimensional.of_finrank_pos (by rw [hfin_step]; exact hp.pos)
      rw [← Module.finrank_mul_finrank FK EU' EU, hih, hfin_step,
        Finset.card_insert_of_notMem ha_not, pow_succ]
  have hpIndep_K_of_κ : ∀ (U : Finset κ), (U : Set κ) ⊆ K →
      PIndep p κ (algebraMap k κ '' Λ₀ ∪ (U : Set κ)) →
      PIndep p K (algebraMap k K '' Λ₀ ∪ {x : K | (x : κ) ∈ U}) := by
    intro U _ hpi
    rw [pIndep_iff]
    intro x hx hx_mem
    have hpush : ∀ z ∈ adjoinPow p K ((algebraMap k K '' Λ₀ ∪ {y : K | (y : κ) ∈ U}) \ {x}),
        (z : κ) ∈ adjoinPow p κ ((algebraMap k κ '' Λ₀ ∪ (U : Set κ)) \ {(x : κ)}) := by
      let S_pre : Subfield K :=
        (adjoinPow p κ ((algebraMap k κ '' Λ₀ ∪ (U : Set κ)) \ {(x : κ)})).comap K.val.toRingHom
      have hle : adjoinPow p K ((algebraMap k K '' Λ₀ ∪ {y : K | (y : κ) ∈ U}) \ {x}) ≤ S_pre :=
        adjoinPow_le_iff.mpr ⟨
          fun a ↦ by
            change ((a ^ p : K) : κ) ∈ adjoinPow p κ _
            rw [SubmonoidClass.coe_pow]
            exact pow_mem_adjoinPow _ (a : κ),
          by
            rintro y ⟨hy, hyne⟩
            refine subset_adjoinPow _ ⟨?_, fun h ↦ hyne (Subtype.ext h)⟩
            rcases hy with ⟨a, ha, rfl⟩ | hyU
            · exact Or.inl ⟨a, ha, rfl⟩
            · exact Or.inr hyU⟩
      intro z hz; exact hle hz
    have hx_in : (x : κ) ∈ algebraMap k κ '' Λ₀ ∪ (U : Set κ) := by
      rcases hx with ⟨a, ha, rfl⟩ | hxU
      · exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inr hxU
    exact (pIndep_iff.mp hpi) (x : κ) hx_in (hpush x hx_mem)
  have hcard_le : ∀ (U : Finset K),
      Disjoint (algebraMap k K '' Λ₀) (U : Set K) →
      PIndep p K (algebraMap k K '' Λ₀ ∪ (U : Set K)) →
      U.card ≤ D + r := by
    intro U hUd hUpi
    let EU : Subfield K := adjoinPow p K (algebraMap k K '' Λ₀ ∪ (U : Set K))
    let : Algebra FK EU := (Subfield.inclusion (adjoinPow_mono Set.subset_union_left)).toAlgebra
    have : IsScalarTower FK EU K := IsScalarTower.of_algebraMap_eq' rfl
    have hEU_dim := hstep_dim U hUd hUpi
    have hfin_EU : FiniteDimensional FK EU :=
      FiniteDimensional.of_finrank_pos (by rw [hEU_dim]; exact pow_pos hp.pos _)
    have hfin_EK : FiniteDimensional EU K := Module.Finite.of_restrictScalars_finite FK EU K
    have hle : p ^ U.card ≤ p ^ (D + r) := by
      rw [← hEU_dim, ← hfin_K, ← Module.finrank_mul_finrank FK EU K]
      exact Nat.le_mul_of_pos_right _ Module.finrank_pos
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
  have hW_exists : ∃ W : Finset κ, W₀ ⊆ W ∧ (W : Set κ) ⊆ K ∧
      Disjoint (algebraMap k κ '' Λ₀) (W : Set κ) ∧
      PIndep p κ (algebraMap k κ '' Λ₀ ∪ (W : Set κ)) ∧
      ∀ y ∈ K, y ∈ adjoinPow p κ (algebraMap k κ '' Λ₀ ∪ (W : Set κ)) := by
    let P_W (n : ℕ) : Prop := ∃ W : Finset κ, W.card = n ∧ W₀ ⊆ W ∧ (W : Set κ) ⊆ K ∧
      Disjoint (algebraMap k κ '' Λ₀) (W : Set κ) ∧
      PIndep p κ (algebraMap k κ '' Λ₀ ∪ (W : Set κ))
    have hPW_bdd : ∀ n, P_W n → n ≤ D + r := by
      rintro n ⟨W, rfl, -, hWK, hWdisj, hWpi⟩
      have hWK' : ∀ x ∈ W, x ∈ K := fun x hx ↦ hWK hx
      let WK : Finset K := W.attach.image fun x ↦ ⟨x.val, hWK' x.val x.property⟩
      have hWK_card : WK.card = W.card := by
        dsimp only [WK]
        rw [Finset.card_image_of_injective
          (f := fun x : {x // x ∈ W} ↦ (⟨x.val, hWK' x.val x.property⟩ : K)) W.attach
          (fun _ _ h ↦ Subtype.ext (congrArg (fun z : K ↦ (z : κ)) h)), Finset.card_attach]
      have hWK_set : (WK : Set K) = {x : K | (x : κ) ∈ W} := by
        ext x
        simp only [WK, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and,
          Subtype.exists, Set.mem_ofPred_eq]
        exact ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun hx ↦ ⟨x.val, hx, Subtype.ext rfl⟩⟩
      have hWK_disj : Disjoint (algebraMap k K '' Λ₀) (WK : Set K) := by
        rw [Set.disjoint_left]
        rintro _ ⟨a, ha, rfl⟩ hx
        rw [hWK_set] at hx
        exact Set.disjoint_left.mp hWdisj ⟨a, ha, rfl⟩ hx
      rw [← hWK_card]
      exact hcard_le WK hWK_disj (hWK_set ▸ hpIndep_K_of_κ W hWK hWpi)
    let m₀ := Nat.findGreatest P_W (D + r)
    have hm₀ : P_W m₀ := Nat.findGreatest_spec
      (hPW_bdd W₀.card ⟨W₀, rfl, Finset.Subset.refl _, hW₀_sub, hW₀_disj, hW₀_pi⟩)
      ⟨W₀, rfl, Finset.Subset.refl _, hW₀_sub, hW₀_disj, hW₀_pi⟩
    obtain ⟨W, hW_card, hW₀W, hWK, hWdisj, hWpi⟩ := hm₀
    refine ⟨W, hW₀W, hWK, hWdisj, hWpi, fun y hyK ↦ ?_⟩
    by_contra hy_not
    have hy_notW : y ∉ W := fun h ↦ hy_not (subset_adjoinPow _ (Or.inr h))
    have hy_notΛ : y ∉ algebraMap k κ '' Λ₀ := fun h ↦ hy_not (subset_adjoinPow _ (Or.inl h))
    have hW'_pi : PIndep p κ (algebraMap k κ '' Λ₀ ∪ ((insert y W : Finset κ) : Set κ)) := by
      have h1 : algebraMap k κ '' Λ₀ ∪ ((insert y W : Finset κ) : Set κ) =
          insert y (algebraMap k κ '' Λ₀ ∪ (W : Set κ)) := by
        ext x; simp [or_comm]
      rw [h1]
      exact pIndep_insert_of_notMem hWpi hy_not
    have hW'_disj : Disjoint (algebraMap k κ '' Λ₀) ((insert y W : Finset κ) : Set κ) := by
      rw [Set.disjoint_left]
      intro x hxΛ hx
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxW
      · exact hy_notΛ hxΛ
      · exact Set.disjoint_left.mp hWdisj hxΛ hxW
    have hW'_sub : ((insert y W : Finset κ) : Set κ) ⊆ K := by
      intro x hx
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxW
      · exact hyK
      · exact hWK hxW
    have hP_succ : P_W (m₀ + 1) :=
      ⟨insert y W, by rw [Finset.card_insert_of_notMem hy_notW, hW_card],
        hW₀W.trans (Finset.subset_insert y W), hW'_sub, hW'_disj, hW'_pi⟩
    have hle : m₀ + 1 ≤ m₀ := Nat.le_findGreatest (hPW_bdd _ hP_succ) hP_succ
    omega
  obtain ⟨W, hW₀W, hWK, hWdisj, hWpi, hWmax⟩ := hW_exists
  have hWK' : ∀ x ∈ W, x ∈ K := fun x hx ↦ hWK hx
  let WK : Finset K := W.attach.image fun x ↦ ⟨x.val, hWK' x.val x.property⟩
  have hWK_set : (WK : Set K) = {x : K | (x : κ) ∈ W} := by
    ext x
    simp only [WK, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and,
      Subtype.exists, Set.mem_ofPred_eq]
    exact ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun hx ↦ ⟨x.val, hx, Subtype.ext rfl⟩⟩
  have hWK_disj : Disjoint (algebraMap k K '' Λ₀) (WK : Set K) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ hx
    rw [hWK_set] at hx
    exact Set.disjoint_left.mp hWdisj ⟨a, ha, rfl⟩ hx
  have hWK_pi : PIndep p K (algebraMap k K '' Λ₀ ∪ (WK : Set K)) :=
    hWK_set ▸ hpIndep_K_of_κ W hWK hWpi
  let P_Z (n : ℕ) : Prop := ∃ Z : Finset K, Z.card = n ∧ WK ⊆ Z ∧
    Disjoint (algebraMap k K '' Λ₀) (Z : Set K) ∧
    PIndep p K (algebraMap k K '' Λ₀ ∪ (Z : Set K))
  have hPZ_bdd : ∀ n, P_Z n → n ≤ D + r := by
    rintro n ⟨Z, rfl, -, hZd, hZpi⟩; exact hcard_le Z hZd hZpi
  let m₁ := Nat.findGreatest P_Z (D + r)
  have hm₁ : P_Z m₁ := Nat.findGreatest_spec
    (hcard_le WK hWK_disj hWK_pi) ⟨WK, rfl, Finset.Subset.refl _, hWK_disj, hWK_pi⟩
  obtain ⟨ZK, hZK_card, hWK_ZK, hZK_disj, hZK_pi⟩ := hm₁
  have hZK_top : adjoinPow p K (algebraMap k K '' Λ₀ ∪ (ZK : Set K)) = ⊤ := by
    refine le_antisymm le_top fun y _ ↦ ?_
    by_contra hy_not
    have hy_notZ : y ∉ ZK := fun h ↦ hy_not (subset_adjoinPow _ (Or.inr h))
    have hy_notΛ : y ∉ algebraMap k K '' Λ₀ := fun h ↦ hy_not (subset_adjoinPow _ (Or.inl h))
    have hZ'_pi : PIndep p K (algebraMap k K '' Λ₀ ∪ ((insert y ZK : Finset K) : Set K)) := by
      have h1 : algebraMap k K '' Λ₀ ∪ ((insert y ZK : Finset K) : Set K) =
          insert y (algebraMap k K '' Λ₀ ∪ (ZK : Set K)) := by
        ext x; simp [or_comm]
      rw [h1]
      exact pIndep_insert_of_notMem hZK_pi hy_not
    have hZ'_disj : Disjoint (algebraMap k K '' Λ₀) ((insert y ZK : Finset K) : Set K) := by
      rw [Set.disjoint_left]
      intro x hxΛ hx
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxZ
      · exact hy_notΛ hxΛ
      · exact Set.disjoint_left.mp hZK_disj hxΛ hxZ
    have hP_succ : P_Z (m₁ + 1) := ⟨insert y ZK,
      by rw [Finset.card_insert_of_notMem hy_notZ, hZK_card],
      hWK_ZK.trans (Finset.subset_insert y ZK), hZ'_disj, hZ'_pi⟩
    have hle : m₁ + 1 ≤ m₁ := Nat.le_findGreatest (hPZ_bdd _ hP_succ) hP_succ
    omega
  have hZK_card_eq : ZK.card = D + r := by
    let : Algebra FK (adjoinPow p K (algebraMap k K '' Λ₀ ∪ (ZK : Set K))) :=
      (Subfield.inclusion (adjoinPow_mono Set.subset_union_left)).toAlgebra
    have hdim := hstep_dim ZK hZK_disj hZK_pi
    dsimp only at hdim
    have htop_eq : Module.finrank FK (adjoinPow p K (algebraMap k K '' Λ₀ ∪ (ZK : Set K))) =
        Module.finrank FK K := by
      let eTop : ↥(adjoinPow p K (algebraMap k K '' Λ₀ ∪ (ZK : Set K))) ≃ₗ[FK] K :=
        { toFun := fun x ↦ x.val
          invFun := fun x ↦ ⟨x, hZK_top.symm ▸ trivial⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      exact eTop.finrank_eq
    rw [htop_eq, hfin_K] at hdim
    exact (Nat.pow_right_injective hp.one_lt) hdim.symm
  let V : Finset κ := (ZK \ WK).image K.val
  have hV_sub : (V : Set κ) ⊆ K := by
    rintro _ hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact a.property
  have hV_disjΛ : Disjoint (algebraMap k κ '' Λ₀) (V : Set κ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ hxV
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxV)
    have hbe : b = algebraMap k K a := Subtype.ext hba
    exact Set.disjoint_left.mp hZK_disj ⟨a, ha, hbe.symm⟩ (Finset.mem_sdiff.mp hb).1
  have hWV_disj : Disjoint W V := Finset.disjoint_left.mpr fun x hxW hxV ↦ by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hxV
    have hbWK : b ∈ WK := by
      have : b ∈ (WK : Set K) := hWK_set.symm ▸ hxW
      exact this
    exact (Finset.mem_sdiff.mp hb).2 hbWK
  have hWV_card : W.card + V.card = D + r := by
    have hWK_card : WK.card = W.card := by
      dsimp only [WK]
      rw [Finset.card_image_of_injective
        (f := fun x : {x // x ∈ W} ↦ (⟨x.val, hWK' x.val x.property⟩ : K)) W.attach
        (fun _ _ h ↦ Subtype.ext (congrArg (fun z : K ↦ (z : κ)) h)), Finset.card_attach]
    have hV_card : V.card = (ZK \ WK).card :=
      Finset.card_image_of_injective _ K.val.injective
    rw [← hWK_card, hV_card, Finset.card_sdiff, Finset.inter_eq_left.mpr hWK_ZK,
      Nat.add_sub_of_le (Finset.card_le_card hWK_ZK), hZK_card_eq]
  have hWV_set : {x : K | (x : κ) ∈ (W : Set κ) ∪ (V : Set κ)} = (ZK : Set K) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe]
    constructor
    · rintro (hxW | hxV)
      · exact hWK_ZK (by have : x ∈ (WK : Set K) := hWK_set.symm ▸ hxW; exact this)
      · obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp hxV
        exact (Subtype.ext hbx : b = x) ▸ (Finset.mem_sdiff.mp hb).1
    · intro hxZ
      by_cases hxW : x ∈ WK
      · have hxW' : x ∈ {y : K | (y : κ) ∈ W} := hWK_set ▸ (Finset.mem_coe.mpr hxW)
        exact Or.inl hxW'
      · exact Or.inr (Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxZ, hxW⟩, rfl⟩)
  refine ⟨W, V, hW₀W, hWK, hV_sub, hWdisj, hV_disjΛ, hWV_disj, hWV_card, hWpi,
    fun v hv ↦ hWmax v (hV_sub hv), by rwa [hWV_set]⟩

end StagePBasis

section StageLocalEtale

/-- **Local étale stage construction**: Given a finitely generated intermediate field
`K : IntermediateField k κ` in prime characteristic `p` and finite subsets `W, V ⊆ K` with
`W.card + V.card = D + (Algebra.trdeg k K).toNat` such that `K = K^p(Λ̄₀ ∪ W ∪ V)`, the polynomial
localization `R_loc = (k[W ⊔ V])_Q` at `Q = ker(k[W ⊔ V] → κ)` is a regular local ring of Krull
dimension `D`, and there exists a finite étale local `R_loc`-algebra `B` with residue field `K`
and `B = R_loc · B^p`. -/
theorem exists_stage_local_etale {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP κ p]
    {Λ₀ : Set k} {D : ℕ}
    (K : IntermediateField k κ) (hK_fg : K.FG)
    (W V : Finset κ) (hW_sub : (W : Set κ) ⊆ K) (hV_sub : (V : Set κ) ⊆ K)
    (hcard : W.card + V.card = D + (Algebra.trdeg k K).toNat)
    (hWV_top : adjoinPow p K
      (algebraMap k K '' Λ₀ ∪ {x : K | (x : κ) ∈ (W : Set κ) ∪ (V : Set κ)}) = ⊤) :
    let S := MvPolynomial (↥W ⊕ ↥V) k
    let ev : S →ₐ[k] κ := MvPolynomial.aeval (Sum.elim (fun w : W ↦ (w : κ)) (fun v : V ↦ (v : κ)))
    let Q : Ideal S := RingHom.ker ev.toRingHom
    have : Q.IsPrime := RingHom.ker_isPrime ev.toRingHom
    let R_loc := Localization.AtPrime Q
    let ρ_R : R_loc →ₐ[k] κ :=
      (Ideal.ResidueField.liftₐ Q ev le_rfl (fun _ hx ↦ isUnit_iff_ne_zero.mpr hx)).comp
        (IsScalarTower.toAlgHom k R_loc Q.ResidueField)
    IsRegularLocalRing R_loc ∧
    ringKrullDim R_loc = (D : WithBot ℕ∞) ∧
    (∀ f : S, ρ_R (algebraMap S R_loc f) = ev f) ∧
    RingHom.ker ρ_R.toRingHom = maximalIdeal R_loc ∧
    ∃ (B : Type u) (_ : CommRing B) (_ : IsLocalRing B) (_ : Algebra k B)
      (_ : Algebra R_loc B) (_ : IsScalarTower k R_loc B) (_ : IsLocalHom (algebraMap R_loc B))
      (ρ_B : B →ₐ[k] κ),
      Module.Finite R_loc B ∧ Algebra.Etale R_loc B ∧
      RingHom.ker ρ_B.toRingHom = maximalIdeal B ∧
      Set.range ρ_B = (K : Set κ) ∧
      (∀ x : R_loc, ρ_B (algebraMap R_loc B x) = ρ_R x) ∧
      Subring.closure (Set.range (algebraMap R_loc B) ∪ Set.range (fun b : B ↦ b ^ p)) = ⊤ := by
  classical
  intro S ev Q hQ R_loc ρ_R
  have hZ_sub : ((W ∪ V : Finset κ) : Set κ) ⊆ K := by
    rw [Finset.coe_union]; exact Set.union_subset hW_sub hV_sub
  have hWV_top' : adjoinPow p K (algebraMap k K '' Λ₀ ∪ {x : K | (x : κ) ∈ W ∪ V}) = ⊤ := by
    simpa only [Finset.mem_union, Set.mem_union, Finset.mem_coe] using hWV_top
  obtain ⟨hFK, hAlg_F, hFin_F, hSep_F, htrdeg_F⟩ :=
    isSeparable_of_eq_adjoinPow p K hK_fg (W ∪ V) hZ_sub hWV_top'
  set F : IntermediateField k κ := IntermediateField.adjoin k ((W ∪ V : Finset κ) : Set κ)
  let : Algebra F K := (IntermediateField.inclusion hFK).toAlgebra
  let ρ_Q : Q.ResidueField →ₐ[k] κ :=
    Ideal.ResidueField.liftₐ Q ev le_rfl (fun _ hx ↦ isUnit_iff_ne_zero.mpr hx)
  have hρ_R_eq : ∀ f : S, ρ_R (algebraMap S R_loc f) = ev f := fun f ↦ by
    dsimp only [ρ_R, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply]
    exact Ideal.ResidueField.liftₐ_algebraMap Q ev le_rfl _ f
  have hker_ρ_R : RingHom.ker ρ_R.toRingHom = maximalIdeal R_loc := by
    ext x
    rw [RingHom.mem_ker]
    change ρ_Q (residue R_loc x) = 0 ↔ x ∈ maximalIdeal R_loc
    rw [map_eq_zero_iff ρ_Q ρ_Q.toRingHom.injective, residue_eq_zero_iff]
  have hrange_ρ_Q : Set.range ρ_Q = (F : Set κ) := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := residue_surjective z
      obtain ⟨⟨f, s⟩, hxs⟩ := IsLocalization.surj Q.primeCompl x
      have hρs_ne : ev s.val ≠ 0 := s.property
      have hmul : ρ_Q (residue R_loc x) * ev s.val = ev f := by
        have h1 := congrArg ρ_R hxs
        rw [map_mul, hρ_R_eq, hρ_R_eq] at h1
        exact h1
      have hev_in : ∀ g : S, ev g ∈ F := fun g ↦ by
        induction g using MvPolynomial.induction_on' with
        | monomial d c =>
          rw [MvPolynomial.aeval_monomial]
          refine F.mul_mem (IntermediateField.algebraMap_mem F c) ?_
          rw [Finsupp.prod]
          refine F.prod_mem fun i _ ↦ pow_mem ?_ _
          rcases i with w | v
          · exact IntermediateField.subset_adjoin k _
              (Finset.mem_coe.mpr (Finset.mem_union_left V w.property))
          · exact IntermediateField.subset_adjoin k _
              (Finset.mem_coe.mpr (Finset.mem_union_right W v.property))
        | add g₁ g₂ h₁ h₂ => rw [map_add]; exact F.add_mem h₁ h₂
      have heq : ρ_Q (residue R_loc x) = ev f * (ev s.val)⁻¹ :=
        (eq_mul_inv_iff_mul_eq₀ hρs_ne).mpr hmul
      rw [heq]
      exact F.mul_mem (hev_in f) (F.inv_mem (hev_in s.val))
    · intro hy
      let E_img : IntermediateField k κ := ρ_Q.fieldRange
      have hle : F ≤ E_img := IntermediateField.adjoin_le_iff.mpr fun a ha ↦ by
        rcases Finset.mem_union.mp (Finset.mem_coe.mp ha) with hw | hv
        · exact ⟨residue R_loc (algebraMap S R_loc (MvPolynomial.X (Sum.inl ⟨a, hw⟩))), by
            change ρ_R (algebraMap S R_loc _) = a
            rw [hρ_R_eq, MvPolynomial.aeval_X]; rfl⟩
        · exact ⟨residue R_loc (algebraMap S R_loc (MvPolynomial.X (Sum.inr ⟨a, hv⟩))), by
            change ρ_R (algebraMap S R_loc _) = a
            rw [hρ_R_eq, MvPolynomial.aeval_X]; rfl⟩
      exact hle hy
  let eQF : Q.ResidueField ≃ₐ[k] F := AlgEquiv.ofBijective
    { toRingHom := ρ_Q.toRingHom.codRestrict F.toSubfield.toSubring
        fun z ↦ by
          have hz : ρ_Q z ∈ (F : Set κ) := hrange_ρ_Q ▸ Set.mem_range_self z
          exact hz
      commutes' := fun c ↦ Subtype.ext (ρ_Q.commutes c) }
    ⟨fun a b h ↦ ρ_Q.toRingHom.injective (congrArg Subtype.val h),
      fun ⟨y, hy⟩ ↦ by
        have hy' : y ∈ Set.range ρ_Q := hrange_ρ_Q.symm ▸ hy
        obtain ⟨z, hz⟩ := hy'
        exact ⟨z, Subtype.ext hz⟩⟩
  -- Dimension of `R_loc` is `D`.
  have hReg_S : IsRegularRing S := inferInstance
  have hReg_R : IsRegularLocalRing R_loc := (isRegularRing_iff.mp hReg_S) Q
  have htrdeg_Q : Algebra.trdeg k Q.ResidueField = Algebra.trdeg k K := by
    rw [← htrdeg_F]
    exact eQF.trdeg_eq
  have hdim_S : ringKrullDim S = ((D + (Algebra.trdeg k K).toNat : ℕ) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
      hcard]
  have hdim_R : ringKrullDim R_loc = (D : WithBot ℕ∞) := by
    have hsum := Ideal.height_add_ringKrullDim_quotient_of_finiteType k Q
    rw [Ideal.ringKrullDim_quotient_eq_toNat_trdeg_residueField k Q, htrdeg_Q, hdim_S] at hsum
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q R_loc]
    have hfin : Q.height ≠ ⊤ := by
      have : (Q.height : WithBot ℕ∞) ≤ ((D + (Algebra.trdeg k K).toNat : ℕ) : WithBot ℕ∞) := by
        rw [← hsum]
        change (Q.height : WithBot ℕ∞) ≤
          (Q.height : WithBot ℕ∞) + (((Algebra.trdeg k K).toNat : ℕ∞) : WithBot ℕ∞)
        rw [← WithBot.coe_add]
        exact WithBot.coe_le_coe.mpr le_self_add
      intro htop
      rw [htop] at this
      exact not_le_of_gt (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)) this
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
    rw [← hn] at hsum ⊢
    have hnat : n + (Algebra.trdeg k K).toNat = D + (Algebra.trdeg k K).toNat := by
      exact_mod_cast hsum
    have hEq : n = D := Nat.add_right_cancel hnat
    rw [hEq]
    rfl
  -- Build finite étale local `B` over `R_loc` with residue field `K`.
  let ιQK : ResidueField R_loc →ₐ[k] K := (IntermediateField.inclusion hFK).comp eQF.toAlgHom
  let : Algebra (ResidueField R_loc) K := ιQK.toRingHom.toAlgebra
  have hFin_QK : FiniteDimensional (ResidueField R_loc) K := by
    let fQK : K →ₛₗ[eQF.symm.toRingHom] K :=
      { toFun := fun x ↦ x
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun r x ↦ by
          change (IntermediateField.inclusion hFK r) * x =
            (IntermediateField.inclusion hFK (eQF (eQF.symm r))) * x
          rw [eQF.apply_symm_apply] }
    exact Module.Finite.of_surjective fQK Function.surjective_id
  have hSep_QK : Algebra.IsSeparable (ResidueField R_loc) K := ⟨fun x ↦ by
    have hPsep : Polynomial.Separable (minpoly F x) := Algebra.IsSeparable.isSeparable F x
    have hmap_sep : Polynomial.Separable ((minpoly F x).map eQF.symm.toRingHom) :=
      Polynomial.Separable.map hPsep
    have hcomp : (algebraMap (ResidueField R_loc) K).comp eQF.symm.toRingHom = algebraMap F K := by
      ext a
      exact congrArg (fun z : F ↦ (z : κ)) (eQF.apply_symm_apply a)
    have hroot : Polynomial.aeval (R := ResidueField R_loc) x
        ((minpoly F x).map eQF.symm.toRingHom) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def]
      exact minpoly.aeval F x
    exact Polynomial.Separable.of_dvd hmap_sep (minpoly.dvd (ResidueField R_loc) x hroot)⟩
  obtain ⟨B, _, _, _, _, hFin_B, hEt_B, ⟨eBK⟩⟩ :=
    TauCeti.IsLocalRing.exists_etale_residueField_algEquiv R_loc K
  let : Algebra k B := ((algebraMap R_loc B).comp (algebraMap k R_loc)).toAlgebra
  have : IsScalarTower k R_loc B := IsScalarTower.of_algebraMap_eq' rfl
  let ρ_B : B →ₐ[k] κ :=
    { toRingHom := K.val.toRingHom.comp (eBK.toRingHom.comp (residue B))
      commutes' := fun c ↦ by
        change (eBK (residue B (algebraMap R_loc B (algebraMap k R_loc c))) : κ) = algebraMap k κ c
        have h1 : residue B (algebraMap R_loc B (algebraMap k R_loc c)) =
            algebraMap (ResidueField R_loc) (ResidueField B)
              (residue R_loc (algebraMap k R_loc c)) :=
          (ResidueField.map_residue (algebraMap R_loc B) _).symm
        rw [h1, eBK.commutes]
        change ρ_R (algebraMap k R_loc c) = algebraMap k κ c
        exact ρ_R.commutes c }
  have hker_ρ_B : RingHom.ker ρ_B.toRingHom = maximalIdeal B := by
    ext b
    rw [RingHom.mem_ker]
    change K.val (eBK (residue B b)) = 0 ↔ b ∈ maximalIdeal B
    rw [map_eq_zero_iff K.val K.val.injective, map_eq_zero_iff eBK eBK.injective,
      residue_eq_zero_iff]
  have hrange_ρ_B : Set.range ρ_B = (K : Set κ) := by
    ext y
    constructor
    · rintro ⟨b, rfl⟩; exact (eBK (residue B b)).property
    · intro hy
      obtain ⟨z, hz⟩ := eBK.surjective ⟨y, hy⟩
      obtain ⟨b, rfl⟩ := residue_surjective z
      exact ⟨b, by change (eBK (residue B b) : κ) = y; rw [hz]⟩
  have hcompat_B : ∀ x : R_loc, ρ_B (algebraMap R_loc B x) = ρ_R x := fun x ↦ by
    change (eBK (residue B (algebraMap R_loc B x)) : κ) = ρ_Q (residue R_loc x)
    have h1 : residue B (algebraMap R_loc B x) =
        algebraMap (ResidueField R_loc) (ResidueField B) (residue R_loc x) :=
      (ResidueField.map_residue (algebraMap R_loc B) x).symm
    rw [h1, eBK.commutes]
    rfl
  have hSep_resB : Algebra.IsSeparable (ResidueField R_loc) (ResidueField B) :=
    (AlgEquiv.Algebra.isSeparable_iff eBK).mpr hSep_QK
  have hCharR_loc : CharP R_loc p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
      rw [← map_natCast (algebraMap k R_loc), CharP.cast_eq_zero, map_zero])
  have hpow_B := subring_closure_pow_eq_top_of_finite_etale_local (R₀ := R_loc) (B := B) p
  exact ⟨hReg_R, hdim_R, hρ_R_eq, hker_ρ_R,
    B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ρ_B, hFin_B, hEt_B, hker_ρ_B, hrange_ρ_B, hcompat_B, hpow_B⟩

end StageLocalEtale

end Algebra
