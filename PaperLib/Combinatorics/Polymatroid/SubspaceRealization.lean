module

public import PaperLib.Combinatorics.Polymatroid.InducedMatroid
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.Combinatorics.Matroid.Representable
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear and Dual Subspace Realizations of Polymatroids

Primal vector-subspace realizations `Polymatroid.ofSubspaces`, quotient subspace families
`Polymatroid.quotientSubspaces`, quotient contraction compatibility
`Polymatroid.ofSubspaces_contract`, Rado's subspace transversal theorem
`Polymatroid.ofSubspaces_inducedMatroid_indep_iff_exists_linearIndependent`, dual-subspace
realizations `Polymatroid.ofDualSubspaces`, dual-annihilator equivalence
`Polymatroid.ofDualSubspaces_eq_ofSubspaces_dualAnnihilator_of_finiteDimensional`, and concrete
positive and negative benchmarks on `Fin 3 → ℚ`.

## Main declarations

- `Polymatroid.ofSubspaces`, `Polymatroid.quotientSubspaces`, `Polymatroid.ofSubspaces_contract`:
  primal subspace realizations and quotient contraction compatibility.
- `Polymatroid.ofSubspaces_inducedMatroid_indep_iff_exists_linearIndependent`: Rado's subspace
  transversal theorem characterizing independence in the ground-set induced matroid via linearly
  independent transversals.
- `Polymatroid.ofDualSubspaces`,
  `Polymatroid.ofDualSubspaces_eq_ofSubspaces_dualAnnihilator_of_finiteDimensional`,
  `Polymatroid.ofDualSubspaces_eq_ofSubspaces_dualAnnihilator`: dual subspace realizations and the
  dual-annihilator equivalence.
- `Polymatroid.exists_ofSubspaces_rat_three_indep`,
  `Polymatroid.exists_ofSubspaces_rat_three_dep_pairwise_indep`: concrete realizable subspace
  benchmarks on `Fin 3 → ℚ`.

## References

* Vladislav Pokidkin, *Combinatorics behind discriminants of polynomial systems*,
  arXiv:2509.02963 (2025) (source licensed under CC BY 4.0).
-/

open Set Function Set.Notation
open scoped Matroid

namespace Polymatroid

@[expose] public section

section SubspaceRealization

section PrimalSubspaces
variable {K V α : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

private lemma biSup_empty_eq (L : α → Submodule K V) : (⨆ i ∈ (∅ : Set α), L i) = ⊥ := by simp

private lemma finiteDimensional_biSup_of_finite {S : Set α} (hS : S.Finite)
    (L : α → Submodule K V) (hL : ∀ i ∈ S, FiniteDimensional K (L i)) :
    FiniteDimensional K ↥(⨆ i ∈ S, L i) := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty => rw [biSup_empty_eq]; infer_instance
  | @insert a s _ _ ih =>
    rw [iSup_insert]
    have : FiniteDimensional K (L a) := hL a (mem_insert a s)
    have : FiniteDimensional K ↥(⨆ i ∈ s, L i) := ih fun i hi ↦ hL i (mem_insert_of_mem a hi)
    infer_instance

private lemma finrank_le_of_le_of_finiteDimensional {U₁ U₂ : Submodule K V}
    (hle : U₁ ≤ U₂) [FiniteDimensional K U₂] :
    Module.finrank K U₁ ≤ Module.finrank K U₂ :=
  LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hle)

private lemma finiteDimensional_of_le_of_finiteDimensional {U₁ U₂ : Submodule K V}
    (hle : U₁ ≤ U₂) [FiniteDimensional K U₂] :
    FiniteDimensional K U₁ :=
  Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private lemma biSup_union_eq (L : α → Submodule K V) (X Y : Set α) :
    (⨆ i ∈ X ∪ Y, L i) = (⨆ i ∈ X, L i) ⊔ (⨆ i ∈ Y, L i) := by
  simp only [mem_union, iSup_or, iSup_sup_eq]

/-- Polymatroid `ofSubspaces E hE L hL` realized by a family of finite-dimensional subspaces
`L : α → Submodule K V` indexed by a finite ground set `E : Set α`, with rank
`X ↦ Module.finrank K (⨆ i ∈ X ∩ E, L i)`. -/
noncomputable def ofSubspaces (E : Set α) (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (L i)) : Polymatroid α :=
  ofSetRank E hE (fun X ↦ Module.finrank K ↥(⨆ i ∈ X, L i))
    (by rw [biSup_empty_eq, finrank_bot])
    (fun X Y hXY hYE ↦ by
      have : FiniteDimensional K ↥(⨆ i ∈ Y, L i) :=
        finiteDimensional_biSup_of_finite (hE.subset hYE) L fun i hi ↦ hL i (hYE hi)
      exact finrank_le_of_le_of_finiteDimensional (biSup_mono hXY))
    (fun X Y hXE hYE ↦ by
      have : FiniteDimensional K ↥(⨆ i ∈ X, L i) :=
        finiteDimensional_biSup_of_finite (hE.subset hXE) L fun i hi ↦ hL i (hXE hi)
      have : FiniteDimensional K ↥(⨆ i ∈ Y, L i) :=
        finiteDimensional_biSup_of_finite (hE.subset hYE) L fun i hi ↦ hL i (hYE hi)
      have : FiniteDimensional K ↥((⨆ i ∈ X, L i) ⊓ (⨆ i ∈ Y, L i)) :=
        finiteDimensional_of_le_of_finiteDimensional inf_le_left
      have hle_inf : Module.finrank K ↥(⨆ i ∈ X ∩ Y, L i) ≤
          Module.finrank K ↥((⨆ i ∈ X, L i) ⊓ (⨆ i ∈ Y, L i)) :=
        finrank_le_of_le_of_finiteDimensional
          (le_inf (biSup_mono inter_subset_left) (biSup_mono inter_subset_right))
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq (⨆ i ∈ X, L i) (⨆ i ∈ Y, L i)
      rw [biSup_union_eq]; omega)

@[simp] lemma ofSubspaces_ground (E : Set α) (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (L i)) :
    (ofSubspaces E hE L hL).E = E := by rfl

@[simp] lemma ofSubspaces_rk (E : Set α) (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (L i)) (X : Set α) :
    (ofSubspaces E hE L hL).rk X = Module.finrank K ↥(⨆ i ∈ X ∩ E, L i) := by rfl

/-- On subsets `X ⊆ E`, `(ofSubspaces E hE L hL).rk X = Module.finrank K (⨆ i ∈ X, L i)`. -/
lemma ofSubspaces_rk_of_subset {E : Set α} (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (L i)) {X : Set α} (hX : X ⊆ E) :
    (ofSubspaces E hE L hL).rk X = Module.finrank K ↥(⨆ i ∈ X, L i) := by
  rw [ofSubspaces_rk, inter_eq_self_of_subset_left hX]

/-- Quotient family of subspaces `j ↦ (L j).map (⨆ i ∈ I, L i).mkQ` in `V ⧸ (⨆ i ∈ I, L i)`. -/
def quotientSubspaces (I : Set α) (L : α → Submodule K V) :
    α → Submodule K (V ⧸ (⨆ i ∈ I, L i)) :=
  fun j ↦ (L j).map (⨆ i ∈ I, L i).mkQ

/-- Unfolded definition of `Polymatroid.quotientSubspaces`. -/
lemma quotientSubspaces_def (I : Set α) (L : α → Submodule K V) :
    quotientSubspaces I L = fun j ↦ (L j).map (⨆ i ∈ I, L i).mkQ := by rfl

@[simp, grind =] lemma quotientSubspaces_apply (I : Set α) (L : α → Submodule K V) (j : α) :
    quotientSubspaces I L j = (L j).map (⨆ i ∈ I, L i).mkQ := by rfl

/-- Projecting a finite-dimensional subspace `L j` to `V ⧸ (⨆ i ∈ I, L i)` preserves
finite-dimensionality. -/
theorem finiteDimensional_quotientSubspaces (I : Set α) (L : α → Submodule K V) {j : α}
    (hj : FiniteDimensional K (L j)) :
    FiniteDimensional K (quotientSubspaces I L j) := by
  rw [quotientSubspaces_apply]; infer_instance

/-- Contraction of a subspace polymatroid `(ofSubspaces E hE L hL).contract I` (`I ⊆ E`) is
canonically realized by `quotientSubspaces I L` in `V ⧸ (⨆ i ∈ I, L i)`. -/
theorem ofSubspaces_contract {E I : Set α} (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (L i)) (hIE : I ⊆ E) :
    (ofSubspaces E hE L hL).contract I =
      ofSubspaces (E \ I) hE.sdiff (quotientSubspaces I L)
        (fun j hj ↦ finiteDimensional_quotientSubspaces I L (hL j hj.1)) := by
  refine Polymatroid.ext (by simp) fun X hX ↦ ?_
  rw [contract_ground, ofSubspaces_ground] at hX
  have hXE : X ⊆ E := hX.trans sdiff_subset
  let W_I : Submodule K V := ⨆ i ∈ I, L i
  let W_X : Submodule K V := ⨆ j ∈ X, L j
  have : FiniteDimensional K W_I :=
    finiteDimensional_biSup_of_finite (hE.subset hIE) L fun i hi ↦ hL i (hIE hi)
  have : FiniteDimensional K W_X :=
    finiteDimensional_biSup_of_finite (hE.subset hXE) L fun j hj ↦ hL j (hXE hj)
  rw [contract_rk, ofSubspaces_rk_of_subset hE L hL (union_subset hXE hIE),
    ofSubspaces_rk_of_subset hE L hL hIE,
    ofSubspaces_rk_of_subset hE.sdiff (quotientSubspaces I L) _ hX]
  have hmap_sup : (⨆ j ∈ X, quotientSubspaces I L j) = W_X.map W_I.mkQ := by
    simp only [quotientSubspaces_apply, ← Submodule.map_iSup]; rfl
  let f : W_X →ₗ[K] V ⧸ W_I := W_I.mkQ.comp W_X.subtype
  have hrange : LinearMap.range f = W_X.map W_I.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hker_equiv : ↥(LinearMap.ker f) ≃ₗ[K] ↥(W_X ⊓ W_I) :=
    { toFun := fun x ↦ ⟨x.val.val, x.val.property,
        (Submodule.Quotient.mk_eq_zero W_I).mp x.property⟩
      invFun := fun y ↦ ⟨⟨y.val, y.property.1⟩,
          (Submodule.Quotient.mk_eq_zero W_I).mpr y.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker_equiv.finrank_eq] at hrn
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq W_X W_I
  have hle_sup : Module.finrank K W_I ≤ Module.finrank K ↥(W_X ⊔ W_I) :=
    finrank_le_of_le_of_finiteDimensional le_sup_right
  rw [biSup_union_eq, hmap_sup]
  dsimp only [W_X, W_I] at hrn hmod hle_sup ⊢; omega

private lemma isMatroidRankOn_ncard_fst_image {ι : Type*} [Finite ι] {κ : ι → Type*}
    [∀ i, Finite (κ i)] :
    Matroid.IsMatroidRankOn (univ : Set (Σ i : ι, κ i))
      (fun X ↦ (Sigma.fst '' X).ncard) := by
  refine ⟨by simp, fun X _ p _ ↦ ?_, fun X _ Y _ ↦ ?_⟩
  · dsimp only; rw [image_insert_eq]
    exact ⟨ncard_le_ncard (subset_insert p.1 _) (toFinite _), ncard_insert_le _ _⟩
  · dsimp only; rw [image_union]
    have hcard := ncard_union_add_ncard_inter (Sigma.fst '' X) (Sigma.fst '' Y)
      (toFinite _) (toFinite _)
    have hle := ncard_le_ncard (image_inter_subset Sigma.fst X Y) (toFinite _)
    omega

/-- **Rado's Subspace Transversal Theorem**: for any finite-dimensional subspace family
`L : α → Submodule K V` over a division ring `K` and any subset `I ⊆ E`, `I` is independent in
`(ofSubspaces E hE L hL).inducedMatroid` if and only if there exists a `K`-linearly independent
transversal `v : I → V` with `v i ∈ L i.1` for all `i : I`. -/
theorem ofSubspaces_inducedMatroid_indep_iff_exists_linearIndependent {E I : Set α}
    (hE : E.Finite) (L : α → Submodule K V) (hL : ∀ i ∈ E, FiniteDimensional K (L i))
    (hIE : I ⊆ E) :
    (ofSubspaces E hE L hL).inducedMatroid.Indep I ↔
      ∃ v : I → V, (∀ i : I, v i ∈ L i.val) ∧ LinearIndependent K v := by
  classical
  rw [inducedMatroid_indep_iff_ncard_le_rk, ofSubspaces_ground, and_iff_right hIE]
  have hIfin : I.Finite := hE.subset hIE
  refine ⟨fun hall ↦ ?_, fun ⟨v, hvL, hli⟩ J hJI ↦ ?_⟩
  · have : Finite I := hIfin.to_subtype
    have hIcard : (univ : Set I).ncard = I.ncard := by
      rw [← ncard_image_of_injective univ Subtype.val_injective, Subtype.coe_image_univ]
    let b : ∀ i : I, Module.Basis (Fin (Module.finrank K (L i.val))) K (L i.val) := fun i ↦
      let _ : FiniteDimensional K (L i.val) := hL i.val (hIE i.property)
      Module.finBasis K (L i.val)
    let W := Σ i : I, Fin (Module.finrank K (L i.val))
    let u : W → V := fun p ↦ (b p.1 p.2 : V)
    let M₁ : Matroid W :=
      Matroid.ofSubmodularRank finite_univ (fun X ↦ (Sigma.fst '' X).ncard)
        isMatroidRankOn_ncard_fst_image
    let M₂ : Matroid W := Matroid.vectorMatroid K u univ
    have hcommon : ∃ S, M₁.Indep S ∧ M₂.Indep S ∧ S.ncard = I.ncard := by
      rw [Matroid.exists_common_indep_ncard_eq_iff]
      intro X _
      have hM₁rk : M₁.rk X = (Sigma.fst '' X).ncard :=
        Matroid.ofSubmodularRank_rk_eq (subset_univ X)
      let A : Set I := Sigma.fst '' X
      let J : Set α := (↑) '' ((univ : Set I) \ A)
      have hJI : J ⊆ I := by rintro _ ⟨⟨a, ha⟩, _, rfl⟩; exact ha
      have hJcard : (Sigma.fst '' X).ncard + J.ncard = I.ncard := by
        have h1 : J.ncard = ((univ : Set I) \ A).ncard :=
          ncard_image_of_injective _ Subtype.val_injective
        have h2 : A.ncard + ((univ : Set I) \ A).ncard = (univ : Set I).ncard := by
          rw [← ncard_union_eq disjoint_sdiff_right (toFinite A) (toFinite _),
            union_sdiff_cancel (subset_univ A)]
        dsimp only [A] at h1 h2; omega
      have hJrk : J.ncard ≤ Module.finrank K ↥(⨆ a ∈ J, L a) := by
        have h := hall J hJI
        rwa [ofSubspaces_rk_of_subset hE L hL (hJI.trans hIE)] at h
      have : Module.Finite K ↥(Submodule.span K (u '' ((univ \ X) ∩ univ))) :=
        Module.Finite.span_of_finite K (toFinite _)
      have hM₂rk : M₂.rk (M₁.E \ X) =
          Module.finrank K ↥(Submodule.span K (u '' ((univ \ X) ∩ univ))) :=
        Matroid.vectorMatroid_rk_eq_finrank K u univ (univ \ X)
      have hspan_le : (⨆ a ∈ J, L a) ≤ Submodule.span K (u '' ((univ \ X) ∩ univ)) := by
        refine iSup₂_le fun a haJ ↦ ?_
        obtain ⟨i, ⟨_, hiA⟩, rfl⟩ := haJ
        have hbi : L i.val = Submodule.span K (range fun k ↦ (b i k : V)) := by
          have h1 := congr_arg (Submodule.map (L i.val).subtype) (b i).span_eq
          rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype,
            ← image_univ, ← image_comp, image_univ] at h1
          exact h1.symm
        rw [hbi, Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        have hkX : (⟨i, k⟩ : W) ∉ X := fun hmem ↦ hiA ⟨⟨i, k⟩, hmem, rfl⟩
        exact Submodule.subset_span ⟨⟨i, k⟩, ⟨⟨trivial, hkX⟩, trivial⟩, rfl⟩
      have hfin_le : Module.finrank K ↥(⨆ a ∈ J, L a) ≤ M₂.rk (M₁.E \ X) := by
        rw [hM₂rk]; exact finrank_le_of_le_of_finiteDimensional hspan_le
      rw [hM₁rk]; omega
    obtain ⟨S, hS₁, hS₂, hScard⟩ := hcommon
    have hSimg : Sigma.fst '' S = (univ : Set I) := by
      have h1 := (Matroid.ofSubmodularRank_indep_iff.mp hS₁).2
      exact eq_of_subset_of_ncard_le (subset_univ _) (by omega) (toFinite _)
    have hex : ∀ i : I, ∃ p ∈ S, p.1 = i := fun i ↦ by rw [← mem_image, hSimg]; trivial
    let g : I → S := fun i ↦ ⟨Classical.choose (hex i), (Classical.choose_spec (hex i)).1⟩
    have hgfst : ∀ i : I, (g i).val.1 = i := fun i ↦ (Classical.choose_spec (hex i)).2
    have hg_inj : Injective g := LeftInverse.injective (g := fun q : S ↦ q.val.1) hgfst
    have hS₂_li : LinearIndependent K (fun q : S ↦ u q.val) :=
      (Matroid.vectorMatroid_indep_iff.mp hS₂).2
    refine ⟨fun i ↦ u (g i).val, fun i ↦ ?_, hS₂_li.comp g hg_inj⟩
    have hmem : u (g i).val ∈ L (g i).val.1.val := (b (g i).val.1 (g i).val.2).property
    rwa [hgfst i] at hmem
  · have hJE : J ⊆ E := hJI.trans hIE
    have hJfin : J.Finite := hE.subset hJE
    let _ : Fintype J := hJfin.fintype
    let U_J : Submodule K V := ⨆ j ∈ J, L j
    have : FiniteDimensional K U_J :=
      finiteDimensional_biSup_of_finite hJfin L fun j hj ↦ hL j (hJE hj)
    let w : J → U_J := fun j ↦
      ⟨v ⟨j.val, hJI j.property⟩, Submodule.mem_iSup_of_mem j.val <|
        Submodule.mem_iSup_of_mem j.property (hvL ⟨j.val, hJI j.property⟩)⟩
    have hw_li : LinearIndependent K w :=
      LinearIndependent.of_comp U_J.subtype
        (hli.comp (Set.inclusion hJI) (Set.inclusion_injective hJI))
    rw [ofSubspaces_rk_of_subset hE L hL hJE, ncard_eq_toFinset_card' J, toFinset_card]
    exact hw_li.fintype_card_le_finrank

end PrimalSubspaces

section DualSubspaces
variable {K V α : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

private lemma finiteDimensional_quotient_inf {U W : Submodule K V}
    [FiniteDimensional K (V ⧸ U)] [FiniteDimensional K (V ⧸ W)] :
    FiniteDimensional K (V ⧸ (U ⊓ W : Submodule K V)) := by
  let f : V →ₗ[K] (V ⧸ U) × (V ⧸ W) := U.mkQ.prod W.mkQ
  have hle : U ⊓ W ≤ LinearMap.ker f := by simp [f, LinearMap.ker_prod]
  have hker : LinearMap.ker f ≤ U ⊓ W := by simp [f, LinearMap.ker_prod]
  let φ : (V ⧸ (U ⊓ W : Submodule K V)) →ₗ[K] (V ⧸ U) × (V ⧸ W) := (U ⊓ W).liftQ f hle
  have hφ_inj : Injective φ :=
    LinearMap.ker_eq_bot.mp ((U ⊓ W).ker_liftQ_eq_bot f hle hker)
  exact Module.Finite.of_injective φ hφ_inj

private lemma finiteDimensional_quotient_biInf_of_finite {S : Set α} (hS : S.Finite)
    (L : α → Submodule K V) (hL : ∀ i ∈ S, FiniteDimensional K (V ⧸ L i)) :
    FiniteDimensional K (V ⧸ (⨅ i ∈ S, L i)) := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    have htop : (⨅ i ∈ (∅ : Set α), L i) = ⊤ := by simp
    rw [htop]
    have : Subsingleton (V ⧸ (⊤ : Submodule K V)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    infer_instance
  | @insert a s _ _ ih =>
    rw [iInf_insert]
    have : FiniteDimensional K (V ⧸ L a) := hL a (mem_insert a s)
    have : FiniteDimensional K (V ⧸ (⨅ i ∈ s, L i)) :=
      ih fun i hi ↦ hL i (mem_insert_of_mem a hi)
    exact finiteDimensional_quotient_inf

private lemma finrank_quotient_add_finrank_map_mkQ {S T : Submodule K V} (hST : S ≤ T)
    [FiniteDimensional K (V ⧸ S)] :
    Module.finrank K (V ⧸ T) + Module.finrank K ↥(T.map S.mkQ) = Module.finrank K (V ⧸ S) := by
  rw [← (Submodule.quotientQuotientEquivQuotient S T hST).finrank_eq]
  exact (T.map S.mkQ).finrank_quotient_add_finrank

private lemma finrank_quotient_sup_add_finrank_quotient_inf (U W : Submodule K V)
    [FiniteDimensional K (V ⧸ U)] [FiniteDimensional K (V ⧸ W)] :
    Module.finrank K (V ⧸ (U ⊔ W : Submodule K V)) +
      Module.finrank K (V ⧸ (U ⊓ W : Submodule K V)) =
      Module.finrank K (V ⧸ U) + Module.finrank K (V ⧸ W) := by
  have : FiniteDimensional K (V ⧸ (U ⊓ W : Submodule K V)) := finiteDimensional_quotient_inf
  have hU := finrank_quotient_add_finrank_map_mkQ (inf_le_left : U ⊓ W ≤ U)
  have hW := finrank_quotient_add_finrank_map_mkQ (inf_le_right : U ⊓ W ≤ W)
  have hUW := finrank_quotient_add_finrank_map_mkQ (inf_le_left.trans le_sup_left : U ⊓ W ≤ U ⊔ W)
  have hdisj : U.map (U ⊓ W).mkQ ⊓ W.map (U ⊓ W).mkQ = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨⟨u, hu, rfl⟩, ⟨w, hw, hw_eq⟩⟩
    have hsub : w - u ∈ U ⊓ W := (Submodule.Quotient.eq (U ⊓ W)).mp hw_eq
    have huW : u ∈ W := by
      have hw' : w - (w - u) ∈ W := W.sub_mem hw hsub.2
      rwa [sub_sub_cancel] at hw'
    exact (Submodule.Quotient.mk_eq_zero (U ⊓ W)).mpr ⟨hu, huW⟩
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (U.map (U ⊓ W).mkQ) (W.map (U ⊓ W).mkQ)
  rw [← Submodule.map_sup, hdisj, finrank_bot, add_zero] at hmod
  omega

private lemma biInf_union_eq (L : α → Submodule K V) (X Y : Set α) :
    (⨅ i ∈ X ∪ Y, L i) = (⨅ i ∈ X, L i) ⊓ (⨅ i ∈ Y, L i) := by
  simp only [mem_union, iInf_or, iInf_inf_eq]

/-- Dual subspace polymatroid `ofDualSubspaces E hE L hL` realized by finite-codimension subspaces
`L : α → Submodule K V` indexed by a finite set `E`, with rank
`X ↦ Module.finrank K (V ⧸ (⨅ i ∈ X ∩ E, L i))`. -/
noncomputable def ofDualSubspaces (E : Set α) (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (V ⧸ L i)) : Polymatroid α :=
  ofSetRank E hE (fun X ↦ Module.finrank K (V ⧸ (⨅ i ∈ X, L i)))
    (by
      have htop : (⨅ i ∈ (∅ : Set α), L i) = ⊤ := by simp
      rw [htop]
      have : Subsingleton (V ⧸ (⊤ : Submodule K V)) := Submodule.Quotient.subsingleton_iff.mpr rfl
      exact Module.finrank_zero_of_subsingleton)
    (fun X Y hXY hYE ↦ by
      have : FiniteDimensional K (V ⧸ (⨅ i ∈ Y, L i)) :=
        finiteDimensional_quotient_biInf_of_finite (hE.subset hYE) L fun i hi ↦ hL i (hYE hi)
      have h := finrank_quotient_add_finrank_map_mkQ
        (biInf_mono hXY : (⨅ i ∈ Y, L i) ≤ ⨅ i ∈ X, L i)
      omega)
    (fun X Y hXE hYE ↦ by
      have : FiniteDimensional K (V ⧸ (⨅ i ∈ X, L i)) :=
        finiteDimensional_quotient_biInf_of_finite (hE.subset hXE) L fun i hi ↦ hL i (hXE hi)
      have : FiniteDimensional K (V ⧸ (⨅ i ∈ Y, L i)) :=
        finiteDimensional_quotient_biInf_of_finite (hE.subset hYE) L fun i hi ↦ hL i (hYE hi)
      have : FiniteDimensional K (V ⧸ ((⨅ i ∈ X, L i) ⊔ (⨅ i ∈ Y, L i) : Submodule K V)) :=
        Module.Finite.of_surjective
          (Submodule.mapQ (⨅ i ∈ X, L i) ((⨅ i ∈ X, L i) ⊔ (⨅ i ∈ Y, L i))
            LinearMap.id le_sup_left)
          (fun q ↦ Submodule.Quotient.induction_on _ q fun v ↦ ⟨Submodule.Quotient.mk v, rfl⟩)
      have hsup : (⨅ i ∈ X, L i) ⊔ (⨅ i ∈ Y, L i) ≤ ⨅ i ∈ X ∩ Y, L i :=
        le_iInf₂ fun i hi ↦ sup_le (iInf₂_le i hi.1) (iInf₂_le i hi.2)
      have hle := finrank_quotient_add_finrank_map_mkQ hsup
      have hmod := finrank_quotient_sup_add_finrank_quotient_inf (⨅ i ∈ X, L i) (⨅ i ∈ Y, L i)
      rw [biInf_union_eq]; omega)

@[simp] lemma ofDualSubspaces_ground (E : Set α) (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (V ⧸ L i)) :
    (ofDualSubspaces E hE L hL).E = E := by rfl

@[simp] lemma ofDualSubspaces_rk (E : Set α) (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (V ⧸ L i)) (X : Set α) :
    (ofDualSubspaces E hE L hL).rk X = Module.finrank K (V ⧸ (⨅ i ∈ X ∩ E, L i)) := by rfl

/-- On subsets `X ⊆ E`, `(ofDualSubspaces E hE L hL).rk X = Module.finrank K (V ⧸ ⨅ i ∈ X, L i)`. -/
lemma ofDualSubspaces_rk_of_subset {E : Set α} (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (V ⧸ L i)) {X : Set α} (hX : X ⊆ E) :
    (ofDualSubspaces E hE L hL).rk X = Module.finrank K (V ⧸ (⨅ i ∈ X, L i)) := by
  rw [ofDualSubspaces_rk, inter_eq_self_of_subset_left hX]

end DualSubspaces

section DualAnnihilatorBridge

/-- Any subspace `W : Submodule K V` of finite codimension over a field `K` has finite-dimensional
dual annihilator `W.dualAnnihilator`. -/
theorem finiteDimensional_dualAnnihilator_of_quotient {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {W : Submodule K V} (hW : FiniteDimensional K (V ⧸ W)) :
    FiniteDimensional K W.dualAnnihilator :=
  LinearEquiv.finiteDimensional W.dualQuotEquivDualAnnihilator

/-- General `dualAnnihilator` bridge over any field `K` (without requiring `V` itself to be
finite-dimensional): `ofDualSubspaces` coincides with `ofSubspaces` applied to
`i ↦ (L i).dualAnnihilator` inside `Module.Dual K V`. -/
theorem ofDualSubspaces_eq_ofSubspaces_dualAnnihilator_of_finiteDimensional
    {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    {E : Set α} (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (V ⧸ L i)) :
    ofDualSubspaces E hE L hL =
      ofSubspaces E hE (fun i ↦ (L i).dualAnnihilator)
        (fun i hi ↦ finiteDimensional_dualAnnihilator_of_quotient (hL i hi)) := by
  refine Polymatroid.ext rfl fun X hXE ↦ ?_
  rw [ofDualSubspaces_ground] at hXE
  rw [ofDualSubspaces_rk_of_subset hE L hL hXE,
    ofSubspaces_rk_of_subset hE (fun i ↦ (L i).dualAnnihilator) _ hXE]
  have : Finite X := (hE.subset hXE).to_subtype
  let W : Submodule K V := ⨅ i ∈ X, L i
  have : FiniteDimensional K (V ⧸ W) :=
    finiteDimensional_quotient_biInf_of_finite (hE.subset hXE) L fun i hi ↦ hL i (hXE hi)
  have hann : W.dualAnnihilator = ⨆ i ∈ X, (L i).dualAnnihilator := by
    change (⨅ i ∈ X, L i).dualAnnihilator = ⨆ i ∈ X, (L i).dualAnnihilator
    rw [iInf_subtype', iSup_subtype', Subspace.dualAnnihilator_iInf_eq]
  rw [← hann, ← (Submodule.dualQuotEquivDualAnnihilator W).finrank_eq, Subspace.dual_finrank_eq]

/-- Finite-dimensional `dualAnnihilator` bridge: when `V` is finite-dimensional over a field `K`,
`ofDualSubspaces E hE L _` equals `ofSubspaces E hE (fun i ↦ (L i).dualAnnihilator) _`. -/
theorem ofDualSubspaces_eq_ofSubspaces_dualAnnihilator
    {K V α : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (E : Set α) (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (V ⧸ L i) := fun _ _ ↦ inferInstance)
    (hL' : ∀ i ∈ E, FiniteDimensional K (L i).dualAnnihilator := fun _ _ ↦ inferInstance) :
    ofDualSubspaces E hE L hL = ofSubspaces E hE (fun i ↦ (L i).dualAnnihilator) hL' :=
  ofDualSubspaces_eq_ofSubspaces_dualAnnihilator_of_finiteDimensional hE L hL

end DualAnnihilatorBridge

/-! ### Concrete Non-Vacuity Benchmarks on `Fin 3 → ℚ` -/

section Benchmarks

private def ratBasisVec (i : Fin 3) : Fin 3 → ℚ := Pi.single i 1

private def coordPlanes : Fin 3 → Submodule ℚ (Fin 3 → ℚ)
  | 0 => Submodule.span ℚ {ratBasisVec 0, ratBasisVec 1}
  | 1 => Submodule.span ℚ {ratBasisVec 1, ratBasisVec 2}
  | 2 => Submodule.span ℚ {ratBasisVec 0, ratBasisVec 2}

private def coplanarLines : Fin 3 → Submodule ℚ (Fin 3 → ℚ)
  | 0 => Submodule.span ℚ {ratBasisVec 0}
  | 1 => Submodule.span ℚ {ratBasisVec 1}
  | 2 => Submodule.span ℚ {ratBasisVec 0 + ratBasisVec 1}

private lemma finrank_span_ratBasisVec_zero_one :
    Module.finrank ℚ ↥(Submodule.span ℚ {ratBasisVec 0, ratBasisVec 1}) = 2 := by
  have hli : LinearIndependent ℚ ![ratBasisVec 0, ratBasisVec 1] := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    fin_cases i
    · simpa [ratBasisVec, Fin.sum_univ_two] using congr_fun hg 0
    · simpa [ratBasisVec, Fin.sum_univ_two] using congr_fun hg 1
  have hrange : ({ratBasisVec 0, ratBasisVec 1} : Set (Fin 3 → ℚ)) =
      range ![ratBasisVec 0, ratBasisVec 1] := by
    ext x
    simp only [mem_insert_iff, mem_singleton_iff, mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  rw [hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- Positive concrete benchmark on `Fin 3 → ℚ`: three coordinate planes define a genuine
`2`-polymatroid (`P.rk {0} = 2`) whose ground set `Set.univ` is independent in `P.inducedMatroid`
and admits a `ℚ`-linearly independent transversal. -/
theorem exists_ofSubspaces_rat_three_indep :
    ∃ L : Fin 3 → Submodule ℚ (Fin 3 → ℚ),
      let P := ofSubspaces (univ : Set (Fin 3)) finite_univ L (fun _ _ ↦ inferInstance)
      P.rk {0} = 2 ∧ P.inducedMatroid.Indep univ ∧
        ∃ v : ↥(univ : Set (Fin 3)) → (Fin 3 → ℚ),
          (∀ i, v i ∈ L i.val) ∧ LinearIndependent ℚ v := by
  refine ⟨coordPlanes, ?_⟩
  let P := ofSubspaces (univ : Set (Fin 3)) finite_univ coordPlanes (fun _ _ ↦ inferInstance)
  have hrk0 : P.rk {0} = 2 := by
    rw [ofSubspaces_rk_of_subset finite_univ coordPlanes _ (subset_univ {0}), iSup_singleton]
    exact finrank_span_ratBasisVec_zero_one
  have hv_mem : ∀ i : ↥(univ : Set (Fin 3)), ratBasisVec i.val ∈ coordPlanes i.val := by
    rintro ⟨i, _⟩
    fin_cases i
    · exact Submodule.subset_span (mem_insert _ _)
    · exact Submodule.subset_span (mem_insert _ _)
    · exact Submodule.subset_span (mem_insert_of_mem _ (mem_singleton _))
  have hv_li : LinearIndependent ℚ (fun i : ↥(univ : Set (Fin 3)) ↦ ratBasisVec i.val) := by
    have hfun : (fun i : ↥(univ : Set (Fin 3)) ↦ ratBasisVec i.val) =
        (Pi.basisFun ℚ (Fin 3)) ∘ Subtype.val :=
      funext fun i ↦ (Pi.basisFun_apply ℚ (Fin 3) i.val).symm
    rw [hfun]
    exact (Pi.basisFun ℚ (Fin 3)).linearIndependent.comp Subtype.val Subtype.val_injective
  have hind : P.inducedMatroid.Indep univ :=
    (ofSubspaces_inducedMatroid_indep_iff_exists_linearIndependent finite_univ coordPlanes
      (fun _ _ ↦ inferInstance) Subset.rfl).mpr ⟨fun i ↦ ratBasisVec i.val, hv_mem, hv_li⟩
  exact ⟨hrk0, hind, ⟨fun i ↦ ratBasisVec i.val, hv_mem, hv_li⟩⟩

/-- Negative concrete benchmark on `Fin 3 → ℚ`: three distinct coplanar lines in the `(0, 1)`-plane
define a subspace polymatroid whose `2`-element subsets are all independent in `P.inducedMatroid`,
while `Set.univ` has negative defect `P.defect univ = -1` and admits no linearly independent
transversal. -/
theorem exists_ofSubspaces_rat_three_dep_pairwise_indep :
    ∃ L : Fin 3 → Submodule ℚ (Fin 3 → ℚ),
      let P := ofSubspaces (univ : Set (Fin 3)) finite_univ L (fun _ _ ↦ inferInstance)
      (∀ i : Fin 3, P.inducedMatroid.Indep (univ \ {i})) ∧
        P.defect univ = -1 ∧ P.inducedMatroid.Dep univ := by
  refine ⟨coplanarLines, ?_⟩
  let P := ofSubspaces (univ : Set (Fin 3)) finite_univ coplanarLines (fun _ _ ↦ inferInstance)
  have hpair : ∀ i : Fin 3, P.inducedMatroid.Indep (univ \ {i}) := by
    intro i
    rw [ofSubspaces_inducedMatroid_indep_iff_exists_linearIndependent finite_univ coplanarLines
      (fun _ _ ↦ inferInstance) (subset_univ _)]
    let w : Fin 3 → (Fin 3 → ℚ)
      | 0 => ratBasisVec 0
      | 1 => ratBasisVec 1
      | 2 => ratBasisVec 0 + ratBasisVec 1
    have hw_mem : ∀ j : ↥((univ : Set (Fin 3)) \ {i}), w j.val ∈ coplanarLines j.val := by
      rintro ⟨j, _⟩; fin_cases j <;> exact Submodule.subset_span (mem_singleton _)
    refine ⟨fun j ↦ w j.val, hw_mem, Fintype.linearIndependent_iff.mpr fun g hg ⟨j, hj⟩ ↦ ?_⟩
    let g' : Fin 3 → ℚ := fun k ↦ if hk : k ≠ i then g ⟨k, ⟨trivial, hk⟩⟩ else 0
    have hgi : g' i = 0 := by simp [g']
    have hgj : g' j = g ⟨j, hj⟩ := by
      dsimp only [g']; split_ifs with hji
      · rfl
      · exact (hji (mem_singleton_iff.mp.mt hj.2)).elim
    have hsum_eq : (∑ k : Fin 3, g' k • w k) =
        ∑ c : ↥((univ : Set (Fin 3)) \ {i}), g c • w c.val := by
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ g' k • w k) (Finset.mem_univ i),
        hgi, zero_smul, zero_add]
      exact Finset.sum_bij (fun k hk ↦ ⟨k, trivial, (Finset.mem_erase.mp hk).1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
        (fun c _ ↦ ⟨c.val, Finset.mem_erase.mpr ⟨c.property.2, Finset.mem_univ _⟩, rfl⟩)
        (fun k hk ↦ by simp [g', (Finset.mem_erase.mp hk).1])
    have hg' : ∑ k : Fin 3, g' k • w k = 0 := hsum_eq.trans hg
    have hc0 : g' 0 + g' 2 = 0 := by
      simpa [Fin.sum_univ_three, w, ratBasisVec] using congr_fun hg' 0
    have hc1 : g' 1 + g' 2 = 0 := by
      simpa [Fin.sum_univ_three, w, ratBasisVec] using congr_fun hg' 1
    rw [← hgj]
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 => exact (hj.2 rfl).elim
    | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => linarith
  have hplane : (⨆ j ∈ (univ : Set (Fin 3)), coplanarLines j) =
      Submodule.span ℚ {ratBasisVec 0, ratBasisVec 1} := by
    refine le_antisymm (iSup₂_le fun j _ ↦ ?_) ?_
    · fin_cases j
      · exact Submodule.span_mono (singleton_subset_iff.mpr (mem_insert _ _))
      · exact Submodule.span_mono
          (singleton_subset_iff.mpr (mem_insert_of_mem _ (mem_singleton _)))
      · change Submodule.span ℚ {ratBasisVec 0 + ratBasisVec 1} ≤ _
        rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.add_mem _ (Submodule.subset_span (mem_insert _ _))
          (Submodule.subset_span (mem_insert_of_mem _ (mem_singleton _)))
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · exact Submodule.mem_iSup_of_mem (0 : Fin 3) <|
          Submodule.mem_iSup_of_mem trivial (Submodule.subset_span (mem_singleton _))
      · exact Submodule.mem_iSup_of_mem (1 : Fin 3) <|
          Submodule.mem_iSup_of_mem trivial (Submodule.subset_span (mem_singleton _))
  have hrk_univ : P.rk univ = 2 := by
    rw [ofSubspaces_rk_of_subset finite_univ coplanarLines _ Subset.rfl, hplane]
    exact finrank_span_ratBasisVec_zero_one
  have hPE : univ ⊆ P.E := by rw [ofSubspaces_ground]
  have hdef : P.defect univ = -1 := by
    rw [defect_of_subset hPE, hrk_univ, ncard_univ, Nat.card_fin]; rfl
  have hdep : P.inducedMatroid.Dep univ :=
    (inducedMatroid_dep_iff P).mpr ⟨hPE, univ, Subset.rfl, by omega⟩
  exact ⟨hpair, hdef, hdep⟩

end Benchmarks

end SubspaceRealization

end

end Polymatroid
