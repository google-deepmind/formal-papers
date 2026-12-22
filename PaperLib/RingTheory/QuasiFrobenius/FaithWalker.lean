module

public import PaperLib.RingTheory.QuasiFrobenius.BassPapp
public import PaperLib.RingTheory.QuasiFrobenius.Nakayama

import Mathlib.Algebra.Category.Grp.Injective
import TauCeti.RingTheory.Idempotents.Simple.Basic

/-!
# The Faith--Walker Projective-Injective Equivalence and Frobenius Module Categories

Over a quasi-Frobenius ring `R`, every simple left `R`-module is isomorphic to the simple essential
socle of an indecomposable projective-injective left ideal `Ideal.span {eᵢ}`, so any embedding of a
simple module into an injective (or Baer) left `R`-module extends to an embedding of
`Ideal.span {eᵢ}`.
Applying Zorn's lemma together with Bass--Papp direct-sum injectivity shows that every Baer (in
particular, every injective) left `R`-module—without any finite-generation restriction—decomposes
as an internal direct sum of nonzero projective-injective submodules, embeds as a direct summand
into a free left `R`-module, and is therefore projective.

Combining this injective-to-projective theorem with projective-to-injective permanence and the
Bass--Papp converse establishes the **Faith--Walker theorem**: over any quasi-Frobenius ring `R`,
projective and injective left (and right) `R`-modules coincide across all module universes and the
canonical abelian exact structure on `ModuleCat R` is a Frobenius exact category; conversely, under
semiprimary, left Artinian, commutative, or right Noetherian right self-injective hypotheses,
coincidence of projective and injective left `R`-modules (or Frobeniusness of `ModuleCat R`) is
equivalent to `R` being quasi-Frobenius.

## Main declarations

* **Simple-socle extensions and direct-sum decompositions of injectives**:
  `CompleteOrthogonalIdempotents.exists_extension_of_isSimpleModule_of_baer`,
  `CompleteOrthogonalIdempotents.exists_extension_of_isSimpleModule`,
  `Ring.exists_isPrimitiveIdempotent_injective_extension_of_baer`,
  `Ring.exists_isPrimitiveIdempotent_injective_extension`,
  `Ring.IsQuasiFrobenius.exists_iSupIndep_projective_injective_of_baer`,
  `Ring.IsQuasiFrobenius.exists_dfinsupp_linearEquiv_of_baer`,
  `Ring.IsQuasiFrobenius.exists_iSupIndep_projective_injective`,
  `Ring.IsQuasiFrobenius.moduleProjective_of_baer`,
  `Ring.IsQuasiFrobenius.moduleProjective_of_injective`,
  `Ring.IsQuasiFrobenius.exists_split_injective_finsupp`.
* **Faith--Walker projective-injective equivalence and Frobenius `ModuleCat R`**:
  `Ring.IsQuasiFrobenius.moduleProjective_iff_moduleBaer`,
  `Ring.IsQuasiFrobenius.moduleProjective_iff_moduleInjective`,
  `Ring.IsQuasiFrobenius.moduleProjective_iff_moduleInjective_univ`,
  `Ring.IsQuasiFrobenius.moduleProjective_op_iff_moduleBaer`,
  `Ring.IsQuasiFrobenius.moduleProjective_op_iff_moduleInjective`,
  `ModuleCat.abelian_isFrobenius_of_isQuasiFrobenius`,
  `ModuleCat.abelian_isFrobenius_univ_of_isQuasiFrobenius`,
  `ModuleCat.abelian_isFrobenius_op_of_isQuasiFrobenius`.
* **Multi-way characterizations (`List.TFAE` and `iff`s) and separation witnesses**:
  `Ring.isQuasiFrobenius_tfae_of_isSemiprimaryRing`,
  `Ring.isQuasiFrobenius_tfae_of_isArtinianRing`,
  `CommRing.isQuasiFrobenius_tfae`,
  `Ring.isQuasiFrobenius_tfae_of_op`,
  `Ring.projective_iff_injective_zmod_four_and_isFrobenius`,
  `Ring.projective_iff_injective_matrix_rat_and_isFrobenius`,
  `Ring.moduleInjective_int_rat_and_not_moduleProjective`,
  `Ring.isArtinianRing_trivSqZeroExt_and_not_isFrobenius`.
-/

public section

universe u v w

/-! ### Extending simple embeddings to primitive idempotent summands -/

section SimpleExtension

variable {R : Type u} [Ring R] [IsArtinianRing R] [Ring.IsLeftSelfInjective R]

/-- **Simple-socle embedding extension along primitive idempotents (`Module.Baer` form)**:
given a complete family `e : ι → R` of primitive orthogonal idempotents over a left Artinian left
self-injective ring `R`, each `(TauCeti.socle R (Ideal.span {e i})).subtype` is an injective
envelope, and any injective `R`-linear map `j : T →ₗ[R] K` from a simple left `R`-module `T` into a
Baer left `R`-module `K` extends along an isomorphism
`α : T ≃ₗ[R] TauCeti.socle R (Ideal.span {e i})`
to an injective `R`-linear map `ψ : Ideal.span {e i} →ₗ[R] K`, with zero smallness assumptions. -/
theorem CompleteOrthogonalIdempotents.exists_extension_of_isSimpleModule_of_baer
    {ι : Type*} [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) (hprim : ∀ i, TauCeti.IsPrimitiveIdempotent (e i))
    {T : Type v} [AddCommGroup T] [Module R T] [IsSimpleModule R T]
    {K : Type w} [AddCommGroup K] [Module R K] (hK : Module.Baer R K)
    (j : T →ₗ[R] K) (hj : Function.Injective j) :
    (∀ i, TauCeti.IsInjectiveEnvelope (TauCeti.socle R (Ideal.span {e i} : Ideal R)).subtype) ∧
      ∃ (i : ι) (α : T ≃ₗ[R] TauCeti.socle R (Ideal.span {e i} : Ideal R))
        (ψ : (Ideal.span {e i} : Ideal R) →ₗ[R] K),
        ψ ∘ₗ (TauCeti.socle R (Ideal.span {e i} : Ideal R)).subtype ∘ₗ α.toLinearMap = j ∧
          Function.Injective ψ := by
  refine ⟨fun i ↦ (hprim i).isInjectiveEnvelope_socle_span_singleton, ?_⟩
  obtain ⟨i, ⟨α⟩⟩ := he.exists_linearEquiv_socle_span_singleton_of_isSimpleModule hprim T
  let S := TauCeti.socle R (Ideal.span {e i} : Ideal R)
  let g : S →ₗ[R] K := j ∘ₗ α.symm.toLinearMap
  have hg : Function.Injective g := hj.comp α.symm.injective
  obtain ⟨ψ, hψ⟩ := hK.extension_property S.subtype S.injective_subtype g
  have hEss : TauCeti.IsEssential (LinearMap.range S.subtype) := by
    rw [Submodule.range_subtype]
    exact (hprim i).isEssential_socle_span_singleton
  refine ⟨i, α, ψ, ?_, hEss.injective_of_injective_comp (hψ.symm ▸ hg)⟩
  ext t
  change (ψ ∘ₗ S.subtype) (α t) = j t
  rw [hψ]
  simp [g]

/-- **Simple-socle embedding extension along primitive orthogonal idempotents (`Module.Injective`
form)**: over a left Artinian left self-injective `w`-small ring `R` (automatic at `w = u`), any
embedding `j : T →ₗ[R] K` of a simple left `R`-module into an injective `R`-module `K : Type w`
extends to an embedding of some `Ideal.span {e i}` into `K`. -/
theorem CompleteOrthogonalIdempotents.exists_extension_of_isSimpleModule
    {ι : Type*} [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) (hprim : ∀ i, TauCeti.IsPrimitiveIdempotent (e i))
    {T : Type v} [AddCommGroup T] [Module R T] [IsSimpleModule R T]
    {K : Type w} [AddCommGroup K] [Module R K] [Small.{w} R] [Module.Injective R K]
    (j : T →ₗ[R] K) (hj : Function.Injective j) :
    (∀ i, TauCeti.IsInjectiveEnvelope (TauCeti.socle R (Ideal.span {e i} : Ideal R)).subtype) ∧
      ∃ (i : ι) (α : T ≃ₗ[R] TauCeti.socle R (Ideal.span {e i} : Ideal R))
        (ψ : (Ideal.span {e i} : Ideal R) →ₗ[R] K),
        ψ ∘ₗ (TauCeti.socle R (Ideal.span {e i} : Ideal R)).subtype ∘ₗ α.toLinearMap = j ∧
          Function.Injective ψ :=
  he.exists_extension_of_isSimpleModule_of_baer hprim
    (Module.Baer.of_injective (inferInstance : Module.Injective R K)) j hj

/-- Idempotent-free simple-embedding extension into a Baer module `K` over a left Artinian left
self-injective ring `R`, with zero universe-smallness assumptions. -/
theorem Ring.exists_isPrimitiveIdempotent_injective_extension_of_baer
    {T : Type v} [AddCommGroup T] [Module R T] [IsSimpleModule R T]
    {K : Type w} [AddCommGroup K] [Module R K] (hK : Module.Baer R K)
    (j : T →ₗ[R] K) (hj : Function.Injective j) :
    ∃ (e : R), TauCeti.IsPrimitiveIdempotent e ∧
      TauCeti.IsInjectiveEnvelope (TauCeti.socle R (Ideal.span {e} : Ideal R)).subtype ∧
      ∃ (α : T ≃ₗ[R] TauCeti.socle R (Ideal.span {e} : Ideal R))
        (ψ : (Ideal.span {e} : Ideal R) →ₗ[R] K),
        ψ ∘ₗ (TauCeti.socle R (Ideal.span {e} : Ideal R)).subtype ∘ₗ α.toLinearMap = j ∧
          Function.Injective ψ := by
  obtain ⟨_, e, he, hprim⟩ := TauCeti.exists_completeOrthogonalIdempotents_isPrimitiveIdempotent R
  obtain ⟨henv, i, α, ψ, hcomp, hinj⟩ :=
    he.exists_extension_of_isSimpleModule_of_baer hprim hK j hj
  exact ⟨e i, hprim i, henv i, α, ψ, hcomp, hinj⟩

/-- Idempotent-free simple-embedding extension into an injective module `K : Type w` over a left
Artinian left self-injective `w`-small ring `R` (automatic at `w = u`). -/
theorem Ring.exists_isPrimitiveIdempotent_injective_extension
    {T : Type v} [AddCommGroup T] [Module R T] [IsSimpleModule R T]
    {K : Type w} [AddCommGroup K] [Module R K] [Small.{w} R] [Module.Injective R K]
    (j : T →ₗ[R] K) (hj : Function.Injective j) :
    ∃ (e : R), TauCeti.IsPrimitiveIdempotent e ∧
      TauCeti.IsInjectiveEnvelope (TauCeti.socle R (Ideal.span {e} : Ideal R)).subtype ∧
      ∃ (α : T ≃ₗ[R] TauCeti.socle R (Ideal.span {e} : Ideal R))
        (ψ : (Ideal.span {e} : Ideal R) →ₗ[R] K),
        ψ ∘ₗ (TauCeti.socle R (Ideal.span {e} : Ideal R)).subtype ∘ₗ α.toLinearMap = j ∧
          Function.Injective ψ :=
  Ring.exists_isPrimitiveIdempotent_injective_extension_of_baer
    (Module.Baer.of_injective (inferInstance : Module.Injective R K)) j hj

end SimpleExtension

/-! ### Direct-sum decomposition and projectivity of injective modules over QF rings -/

section ZornHelpers

variable {R : Type u} [Ring R] {E : Type v} [AddCommGroup E] [Module R E]

/-- A union `⋃₀ 𝒟` of a chain `𝒟` of independent sets of submodules is independent. -/
private theorem iSupIndep_sUnion_of_isChain {𝒟 : Set (Set (Submodule R E))}
    (hc : IsChain (· ⊆ ·) 𝒟)
    (hInd : ∀ 𝒞 ∈ 𝒟, iSupIndep (Subtype.val : 𝒞 → Submodule R E)) :
    iSupIndep (Subtype.val : ⋃₀ 𝒟 → Submodule R E) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum q₀ hq₀
  choose C hCD hqC using fun q : {q // q ∈ s} ↦ q.val.property
  have hexM : ∀ t : Finset {q // q ∈ s}, ∃ M ∈ 𝒟, ∀ q ∈ t, C q ⊆ M := fun t ↦
    Finset.induction ⟨C ⟨q₀, hq₀⟩, hCD ⟨q₀, hq₀⟩, by simp⟩
      (fun a _ _ ⟨M, hMD, hM⟩ ↦
        let ⟨M', hM'D, haM', hMM'⟩ := hc.directedOn _ (hCD a) _ hMD
        ⟨M', hM'D, fun q hq ↦ by
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact haM'
          · exact (hM q hq').trans hMM'⟩) t
  obtain ⟨M, hMD, hleM⟩ := hexM Finset.univ
  let emb : {q // q ∈ s} → M := fun q ↦ ⟨q.val.val, hleM q (Finset.mem_univ _) (hqC q)⟩
  have hemb : Function.Injective emb := fun a b h ↦
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : M → Submodule R E) h))
  have hInd_s : iSupIndep (fun q : {q // q ∈ s} ↦ q.val.val) := (hInd M hMD).comp hemb
  have hsum_u : ∑ q : {q // q ∈ s}, v q.val = 0 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach s v]
    exact hsum
  exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hInd_s Finset.univ
    (fun q ↦ v q.val) (fun q _ ↦ hv q.val q.property) hsum_u ⟨q₀, hq₀⟩ (Finset.mem_univ _)

/-- Adjoining a submodule `Q₀` disjoint from `⨆ Q : 𝒞, Q.1` preserves independence. -/
private theorem iSupIndep_insert_of_disjoint {𝒞 : Set (Submodule R E)} {Q₀ : Submodule R E}
    (h𝒞 : iSupIndep (Subtype.val : 𝒞 → Submodule R E))
    (hdisj : Disjoint Q₀ (⨆ Q : 𝒞, Q.val)) :
    iSupIndep (Subtype.val : ↥(insert Q₀ 𝒞) → Submodule R E) := by
  classical
  have hsum : iSupIndep (Sum.elim (fun _ : Unit ↦ Q₀) (Subtype.val : 𝒞 → Submodule R E)) :=
    (iSupIndep_subsingleton (fun _ : Unit ↦ Q₀)).sum_elim h𝒞 (by rwa [iSup_const])
  let emb : ↥(insert Q₀ 𝒞) → Unit ⊕ ↥𝒞 := fun q ↦
    if h : q.val = Q₀ then Sum.inl ()
    else Sum.inr ⟨q.val, (Set.mem_insert_iff.mp q.property).resolve_left h⟩
  have hemb_inj : Function.Injective emb := fun a b hab ↦ by
    by_cases ha : a.val = Q₀ <;> by_cases hb : b.val = Q₀ <;>
      simp only [emb, ha, hb, ↓reduceDIte, reduceCtorEq, Sum.inr.injEq, Subtype.mk.injEq] at hab
    · exact Subtype.ext (ha.trans hb.symm)
    · exact Subtype.ext hab
  have hcomp : Sum.elim (fun _ : Unit ↦ Q₀) (Subtype.val : 𝒞 → Submodule R E) ∘ emb =
      (Subtype.val : ↥(insert Q₀ 𝒞) → Submodule R E) := by
    ext q : 1
    dsimp [emb]
    split_ifs with h
    · exact h.symm
    · rfl
  exact hcomp ▸ hsum.comp hemb_inj

end ZornHelpers

namespace Ring.IsQuasiFrobenius

section InjectiveDecomposition

variable {R : Type u} [Ring R] [Ring.IsQuasiFrobenius R]
  {E : Type v} [AddCommGroup E] [Module R E]

/-- **Direct-sum decomposition of Baer modules over a quasi-Frobenius ring**: every Baer left
`R`-module `E : Type v` (with zero finite-generation or smallness assumptions) is the internal
supremum of an independent family of nontrivial projective Baer (hence injective) submodules. -/
theorem exists_iSupIndep_projective_injective_of_baer (hE : Module.Baer R E) :
    ∃ 𝒞 : Set (Submodule R E),
      (∀ Q ∈ 𝒞, Nontrivial Q ∧ Module.Projective R Q ∧ Module.Baer R Q ∧ Module.Injective R Q) ∧
      iSupIndep (Subtype.val : 𝒞 → Submodule R E) ∧
      (⨆ Q : 𝒞, Q.val) = ⊤ := by
  let ℱ : Set (Set (Submodule R E)) :=
    {𝒞 | (∀ Q ∈ 𝒞, Nontrivial Q ∧ Module.Projective R Q ∧ Module.Baer R Q) ∧
      iSupIndep (Subtype.val : 𝒞 → Submodule R E)}
  obtain ⟨𝒞, h𝒞⟩ := zorn_subset ℱ fun 𝒟 h𝒟 hc ↦
    ⟨⋃₀ 𝒟, ⟨fun Q ⟨𝒞, h𝒞D, hQ𝒞⟩ ↦ (h𝒟 h𝒞D).1 Q hQ𝒞,
      iSupIndep_sUnion_of_isChain hc fun 𝒞 h𝒞D ↦ (h𝒟 h𝒞D).2⟩,
      fun 𝒞 h𝒞 ↦ Set.subset_sUnion_of_mem h𝒞⟩
  have h𝒞F : 𝒞 ∈ ℱ := h𝒞.prop
  let S : Submodule R E := ⨆ Q : 𝒞, Q.val
  have hS_baer : Module.Baer R S := h𝒞F.2.moduleBaer_iSup fun Q ↦ (h𝒞F.1 Q.val Q.property).2.2
  obtain ⟨ρ, hρ⟩ := hS_baer.extension_property S.subtype S.injective_subtype LinearMap.id
  let K : Submodule R E := LinearMap.ker ρ
  have hdisj : Disjoint S K := Submodule.disjoint_def.mpr fun x hxS hxK ↦ by
    have hx0 : (⟨x, hxS⟩ : S) = 0 :=
      (LinearMap.congr_fun hρ ⟨x, hxS⟩).symm.trans (LinearMap.mem_ker.mp hxK)
    exact congrArg Subtype.val hx0
  have hsup : S ⊔ K = ⊤ := top_unique fun x _ ↦ by
    have hxK : x - S.subtype (ρ x) ∈ K := by
      rw [LinearMap.mem_ker, map_sub]
      change ρ x - (ρ ∘ₗ S.subtype) (ρ x) = 0
      rw [hρ, LinearMap.id_apply, sub_self]
    rw [show x = S.subtype (ρ x) + (x - S.subtype (ρ x)) by abel]
    exact Submodule.add_mem_sup (ρ x).property hxK
  let πK : E →ₗ[R] K := (LinearMap.id - S.subtype ∘ₗ ρ).codRestrict K fun x ↦ by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub]
    change ρ x - (ρ ∘ₗ S.subtype) (ρ x) = 0
    rw [hρ, LinearMap.id_apply, sub_self]
  have hK_baer : Module.Baer R K := hE.of_leftInverse K.subtype πK fun k ↦ Subtype.ext <| by
    change k.val - S.subtype (ρ k.val) = k.val
    rw [LinearMap.mem_ker.mp k.property, map_zero, sub_zero]
  have hK_bot : K = ⊥ := by
    by_contra hK_ne
    obtain ⟨k₀, hk₀K, hk₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne
    let x : K := ⟨k₀, hk₀K⟩
    have hx0 : x ≠ 0 := fun h0 ↦ hk₀0 (congrArg Subtype.val h0)
    let C : Submodule R K := LinearMap.range (LinearMap.toSpanSingleton R K x)
    have : IsArtinian R C := isArtinian_range (LinearMap.toSpanSingleton R K x)
    have : Nontrivial C :=
      ⟨⟨0, C.zero_mem⟩, ⟨x, ⟨1, one_smul R x⟩⟩, fun h ↦ hx0 (Subtype.ext_iff.mp h).symm⟩
    obtain ⟨T₀, hT₀_atom, -⟩ :=
      (eq_bot_or_exists_atom_le (⊤ : Submodule R C)).resolve_left top_ne_bot
    have : IsSimpleModule R T₀ := isSimpleModule_iff_isAtom.mpr hT₀_atom
    obtain ⟨e, he, -, -, ψ, -, hψ_inj⟩ :=
      Ring.exists_isPrimitiveIdempotent_injective_extension_of_baer (T := T₀) hK_baer
        (C.subtype ∘ₗ T₀.subtype) (C.injective_subtype.comp T₀.injective_subtype)
    let Q₀ : Submodule R E := LinearMap.range (K.subtype ∘ₗ ψ)
    let φ : (Ideal.span {e} : Ideal R) ≃ₗ[R] Q₀ :=
      LinearEquiv.ofInjective (K.subtype ∘ₗ ψ) (K.injective_subtype.comp hψ_inj)
    have hQ₀_le_K : Q₀ ≤ K := by rintro _ ⟨y, rfl⟩; exact (ψ y).property
    have hQ₀_nt : Nontrivial Q₀ :=
      have := he.isIndecomposableModule.nontrivial
      φ.symm.surjective.nontrivial
    have hQ₀_proj : Module.Projective R Q₀ :=
      have := he.isIdempotentElem.projective_span_singleton
      Module.Projective.of_equiv' φ
    have hQ₀_baer : Module.Baer R Q₀ :=
      (Ring.IsLeftSelfInjective.baer_self.of_isIdempotentElem he.isIdempotentElem
        fun _ ↦ TauCeti.mem_span_singleton_iff_mul_eq_self he.isIdempotentElem).of_equiv φ
    have hQ₀_not_mem : Q₀ ∉ 𝒞 := fun hmem ↦
      (Q₀.nontrivial_iff_ne_bot.mp hQ₀_nt)
        (le_bot_iff.mp (hdisj (le_iSup (Subtype.val : 𝒞 → Submodule R E) ⟨Q₀, hmem⟩) hQ₀_le_K))
    have hins : insert Q₀ 𝒞 ∈ ℱ :=
      ⟨fun Q hQ ↦ (Set.mem_insert_iff.mp hQ).elim
        (fun hQe ↦ hQe ▸ ⟨hQ₀_nt, hQ₀_proj, hQ₀_baer⟩) (h𝒞F.1 Q),
       iSupIndep_insert_of_disjoint h𝒞F.2 (hdisj.symm.mono_left hQ₀_le_K)⟩
    exact hQ₀_not_mem (h𝒞.eq_of_subset hins (Set.subset_insert Q₀ 𝒞) ▸ Set.mem_insert Q₀ 𝒞)
  have hS_top : S = ⊤ := by rwa [hK_bot, sup_bot_eq] at hsup
  exact ⟨𝒞, fun Q hQ ↦ ⟨(h𝒞F.1 Q hQ).1, (h𝒞F.1 Q hQ).2.1, (h𝒞F.1 Q hQ).2.2,
    (h𝒞F.1 Q hQ).2.2.injective⟩, h𝒞F.2, hS_top⟩

/-- External `DFinsupp` direct-sum isomorphism `(Π₀ Q : 𝒞, Q.1) ≃ₗ[R] E` for any Baer left
`R`-module `E` over a quasi-Frobenius ring `R`, with zero smallness assumptions. -/
theorem exists_dfinsupp_linearEquiv_of_baer (hE : Module.Baer R E) :
    ∃ 𝒞 : Set (Submodule R E),
      (∀ Q ∈ 𝒞, Nontrivial Q ∧ Module.Projective R Q ∧ Module.Baer R Q ∧ Module.Injective R Q) ∧
      iSupIndep (Subtype.val : 𝒞 → Submodule R E) ∧
      Nonempty ((Π₀ Q : 𝒞, Q.val) ≃ₗ[R] E) := by
  obtain ⟨𝒞, hQ, hInd, hTop⟩ := exists_iSupIndep_projective_injective_of_baer hE
  exact ⟨𝒞, hQ, hInd,
    ⟨hInd.dfinsuppLinearEquiv.trans ((LinearEquiv.ofEq _ ⊤ hTop).trans Submodule.topEquiv)⟩⟩

/-- **Direct-sum decomposition of injective modules over a quasi-Frobenius ring**: every injective
left `R`-module `E : Type v` (for `R` `v`-small, automatic at `v = u`) decomposes as an internal
direct sum of nontrivial projective-injective submodules. -/
theorem exists_iSupIndep_projective_injective [Small.{v} R] [Module.Injective R E] :
    ∃ 𝒞 : Set (Submodule R E),
      (∀ Q ∈ 𝒞, Nontrivial Q ∧ Module.Projective R Q ∧ Module.Injective R Q) ∧
      iSupIndep (Subtype.val : 𝒞 → Submodule R E) ∧
      (⨆ Q : 𝒞, Q.val) = ⊤ ∧
      Nonempty ((Π₀ Q : 𝒞, Q.val) ≃ₗ[R] E) := by
  obtain ⟨𝒞, hQ, hInd, hTop⟩ := exists_iSupIndep_projective_injective_of_baer
    (Module.Baer.of_injective (inferInstance : Module.Injective R E))
  exact ⟨𝒞, fun Q hQ𝒞 ↦ ⟨(hQ Q hQ𝒞).1, (hQ Q hQ𝒞).2.1, (hQ Q hQ𝒞).2.2.2⟩, hInd, hTop,
    ⟨hInd.dfinsuppLinearEquiv.trans ((LinearEquiv.ofEq _ ⊤ hTop).trans Submodule.topEquiv)⟩⟩

/-- **Baer modules over a quasi-Frobenius ring are projective**: every Baer left `R`-module
`E : Type v` (with zero finite-generation or universe-smallness assumptions) is projective. -/
theorem moduleProjective_of_baer (hE : Module.Baer R E) : Module.Projective R E := by
  obtain ⟨𝒞, hQ, hInd, hTop⟩ := exists_iSupIndep_projective_injective_of_baer hE
  have : ∀ Q : 𝒞, Module.Projective R ↥Q.val := fun Q ↦ (hQ Q.val Q.property).2.1
  have : Module.Projective R ↥(⨆ Q : 𝒞, Q.val) := hInd.moduleProjective_iSup
  exact Module.Projective.of_equiv' ((LinearEquiv.ofEq _ ⊤ hTop).trans Submodule.topEquiv)

/-- **Injective modules over a quasi-Frobenius ring are projective**: every injective left
`R`-module `E : Type v` (for `R` `v`-small, automatic at `v = u`, with zero finite-generation
restriction) is projective. -/
theorem moduleProjective_of_injective [Small.{v} R] [Module.Injective R E] :
    Module.Projective R E :=
  moduleProjective_of_baer (Module.Baer.of_injective (inferInstance : Module.Injective R E))

/-- Same-universe specialization: over a quasi-Frobenius ring `R : Type u` (with zero smallness
assumptions), every injective left `R`-module `M : Type u` is projective. -/
theorem moduleProjective_of_injective_univ {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Injective R M] : Module.Projective R M :=
  moduleProjective_of_injective

/-- Every Baer left `R`-module `E` over a quasi-Frobenius ring embeds `R`-linearly as a direct
summand into the free module `E →₀ R`, with zero smallness assumptions. -/
theorem exists_split_injective_finsupp_of_baer (hE : Module.Baer R E) :
    ∃ s : E →ₗ[R] (E →₀ R), Function.Injective s ∧
      Function.LeftInverse (Finsupp.linearCombination R id) s := by
  obtain ⟨s, hs⟩ := Module.projective_def.mp (moduleProjective_of_baer hE)
  exact ⟨s, hs.injective, hs⟩

/-- Every injective left `R`-module `E : Type v` over a `v`-small quasi-Frobenius ring `R`
(automatic at `v = u`) embeds `R`-linearly as a direct summand into the free module `E →₀ R`. -/
theorem exists_split_injective_finsupp [Small.{v} R] [Module.Injective R E] :
    ∃ s : E →ₗ[R] (E →₀ R), Function.Injective s ∧
      Function.LeftInverse (Finsupp.linearCombination R id) s :=
  exists_split_injective_finsupp_of_baer
    (Module.Baer.of_injective (inferInstance : Module.Injective R E))

end InjectiveDecomposition

/-! ### The Faith--Walker projective-injective equivalence and Frobenius module categories -/

section FaithWalkerForward

variable {R : Type u} [Ring R] [Ring.IsQuasiFrobenius R]

/-- **Faith--Walker theorem (universe-free Baer form)**: over a quasi-Frobenius ring `R`, an
arbitrary left `R`-module `M : Type v` is projective if and only if it satisfies `Module.Baer`,
with zero finite-generation or universe-smallness assumptions. -/
theorem moduleProjective_iff_moduleBaer (M : Type v) [AddCommGroup M] [Module R M] :
    Module.Projective R M ↔ Module.Baer R M :=
  ⟨fun h ↦
    have : Module.Projective R M := h
    Module.Baer.of_projective,
   moduleProjective_of_baer⟩

/-- **Faith--Walker projective-injective equivalence**: over a `v`-small quasi-Frobenius ring `R`
(automatic at `v = u`), a left `R`-module `M : Type v` is projective if and only if it is
injective. -/
theorem moduleProjective_iff_moduleInjective [Small.{v} R] (M : Type v)
    [AddCommGroup M] [Module R M] :
    Module.Projective R M ↔ Module.Injective R M :=
  (moduleProjective_iff_moduleBaer (R := R) M).trans Module.Baer.iff_injective

/-- **Faith--Walker projective-injective equivalence (ring universe)**: over any quasi-Frobenius
ring `R : Type u` (with zero smallness assumptions), a left `R`-module `M : Type u` is projective
if and only if it is injective. -/
theorem moduleProjective_iff_moduleInjective_univ (M : Type u) [AddCommGroup M] [Module R M] :
    Module.Projective R M ↔ Module.Injective R M :=
  moduleProjective_iff_moduleInjective M

/-- Right-module (`Rᵐᵒᵖ`) Faith--Walker equivalence (`Module.Baer` form, zero smallness). -/
theorem moduleProjective_op_iff_moduleBaer (M : Type v) [AddCommGroup M] [Module Rᵐᵒᵖ M] :
    Module.Projective Rᵐᵒᵖ M ↔ Module.Baer Rᵐᵒᵖ M :=
  moduleProjective_iff_moduleBaer (R := Rᵐᵒᵖ) M

/-- Right-module (`Rᵐᵒᵖ`) Faith--Walker equivalence (`Module.Injective` form under `[Small.{v} R]`,
automatic at `v = u`). -/
theorem moduleProjective_op_iff_moduleInjective [Small.{v} R] (M : Type v)
    [AddCommGroup M] [Module Rᵐᵒᵖ M] :
    Module.Projective Rᵐᵒᵖ M ↔ Module.Injective Rᵐᵒᵖ M := by
  have : Small.{v} Rᵐᵒᵖ := ⟨⟨Shrink.{v} R, ⟨MulOpposite.opEquiv.symm.trans (equivShrink R)⟩⟩⟩
  exact moduleProjective_iff_moduleInjective (R := Rᵐᵒᵖ) M

/-- Right-module (`Rᵐᵒᵖ`) Faith--Walker equivalence in `Type u` (zero smallness assumptions). -/
theorem moduleProjective_op_iff_moduleInjective_univ (M : Type u)
    [AddCommGroup M] [Module Rᵐᵒᵖ M] :
    Module.Projective Rᵐᵒᵖ M ↔ Module.Injective Rᵐᵒᵖ M :=
  moduleProjective_op_iff_moduleInjective M

end FaithWalkerForward

end Ring.IsQuasiFrobenius

namespace ModuleCat

section FrobeniusModuleCat

variable (R : Type u) [Ring R] [Ring.IsQuasiFrobenius R]

/-- **All left modules over a quasi-Frobenius ring form a Frobenius abelian category**: for any
`v`-small quasi-Frobenius ring `R` (automatic at `v = u`),
`ExactStructure.abelian (ModuleCat.{v} R)`
is a Frobenius exact structure. -/
theorem abelian_isFrobenius_of_isQuasiFrobenius [Small.{v} R] :
    (TauCeti.ExactStructure.abelian (ModuleCat.{v} R)).IsFrobenius :=
  abelian_isFrobenius_iff.mpr fun M _ _ ↦
    Ring.IsQuasiFrobenius.moduleProjective_iff_moduleInjective M

/-- Specialization at `ModuleCat.{u} R` with zero smallness hypotheses. -/
theorem abelian_isFrobenius_univ_of_isQuasiFrobenius :
    (TauCeti.ExactStructure.abelian (ModuleCat.{u} R)).IsFrobenius :=
  abelian_isFrobenius_of_isQuasiFrobenius R

/-- All right modules (`ModuleCat.{v} Rᵐᵒᵖ`) over a `v`-small quasi-Frobenius ring `R` form a
Frobenius exact category. -/
theorem abelian_isFrobenius_op_of_isQuasiFrobenius [Small.{v} R] :
    (TauCeti.ExactStructure.abelian (ModuleCat.{v} Rᵐᵒᵖ)).IsFrobenius := by
  have : Small.{v} Rᵐᵒᵖ := ⟨⟨Shrink.{v} R, ⟨MulOpposite.opEquiv.symm.trans (equivShrink R)⟩⟩⟩
  exact abelian_isFrobenius_of_isQuasiFrobenius Rᵐᵒᵖ

/-- All right modules (`ModuleCat.{u} Rᵐᵒᵖ`) over a quasi-Frobenius ring `R : Type u` form a
Frobenius exact category (with zero smallness hypotheses). -/
theorem abelian_isFrobenius_op_univ_of_isQuasiFrobenius :
    (TauCeti.ExactStructure.abelian (ModuleCat.{u} Rᵐᵒᵖ)).IsFrobenius :=
  abelian_isFrobenius_op_of_isQuasiFrobenius R

end FrobeniusModuleCat

end ModuleCat

/-! ### Multi-way Faith--Walker characterizations (`List.TFAE` and `iff`s) -/

namespace Ring

section Semiprimary

variable {R : Type u} [Ring R]

/-- **Faith--Walker equivalence over semiprimary rings**: a `v`-small semiprimary ring `R`
(automatic at `v = u`) is quasi-Frobenius if and only if projective and injective left `R`-modules
in `Type v` coincide. -/
theorem isQuasiFrobenius_iff_projective_iff_injective_of_isSemiprimaryRing
    [IsSemiprimaryRing R] [Small.{v} R] :
    IsQuasiFrobenius R ↔
      ∀ (M : Type v) [AddCommGroup M] [Module R M],
        Module.Projective R M ↔ Module.Injective R M := by
  refine ⟨fun h M _ _ ↦ ?_, fun h ↦ ?_⟩
  · have : IsQuasiFrobenius R := h
    exact IsQuasiFrobenius.moduleProjective_iff_moduleInjective M
  · obtain ⟨hSelf, hNoeth, -⟩ :=
      isLeftSelfInjective_and_isNoetherian_of_projective_iff_injective h
    have : IsLeftSelfInjective R := hSelf
    have : IsArtinianRing R := isArtinianRing_iff.mpr
      (IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp (isNoetherianRing_iff.mp hNoeth))
    exact IsQuasiFrobenius.of_isArtinianRing_of_isLeftSelfInjective

/-- Over a `v`-small semiprimary ring `R`, `IsQuasiFrobenius R` is equivalent to
`(TauCeti.ExactStructure.abelian (ModuleCat.{v} R)).IsFrobenius`. -/
theorem isQuasiFrobenius_iff_abelian_isFrobenius_of_isSemiprimaryRing
    [IsSemiprimaryRing R] [Small.{v} R] :
    IsQuasiFrobenius R ↔ (TauCeti.ExactStructure.abelian (ModuleCat.{v} R)).IsFrobenius :=
  isQuasiFrobenius_iff_projective_iff_injective_of_isSemiprimaryRing.trans
    ModuleCat.abelian_isFrobenius_iff.symm

/-- **Faith--Walker three-way `TFAE` over semiprimary rings** (`R : Type u`). -/
theorem isQuasiFrobenius_tfae_of_isSemiprimaryRing [IsSemiprimaryRing R] :
    List.TFAE
      [IsQuasiFrobenius R,
       ∀ (M : Type u) [AddCommGroup M] [Module R M],
         Module.Projective R M ↔ Module.Injective R M,
       (TauCeti.ExactStructure.abelian (ModuleCat.{u} R)).IsFrobenius] := by
  tfae_have 1 ↔ 2 := isQuasiFrobenius_iff_projective_iff_injective_of_isSemiprimaryRing
  tfae_have 2 ↔ 3 := ModuleCat.abelian_isFrobenius_iff_univ.symm
  tfae_finish

end Semiprimary

section Artinian

variable {R : Type u} [Ring R] [IsArtinianRing R]

/-- Over a `v`-small left Artinian ring `R`, `IsQuasiFrobenius R` holds iff every projective left
`R`-module in `Type v` is injective. -/
theorem isQuasiFrobenius_iff_forall_projective_injective_of_isArtinianRing [Small.{v} R] :
    IsQuasiFrobenius R ↔
      ∀ (M : Type v) [AddCommGroup M] [Module R M],
        Module.Projective R M → Module.Injective R M := by
  refine ⟨fun h M _ _ hP ↦ ?_, fun h ↦ ?_⟩
  · have : IsQuasiFrobenius R := h
    have : Module.Projective R M := hP
    exact Module.Injective.of_projective
  · have : IsLeftSelfInjective R :=
      IsLeftSelfInjective.of_forall_projective_injective.{u, v} fun P _ _ hP ↦ h P hP
    exact IsQuasiFrobenius.of_isArtinianRing_of_isLeftSelfInjective

/-- **Faith--Walker four-way `TFAE` over left Artinian rings** (`R : Type u`). -/
theorem isQuasiFrobenius_tfae_of_isArtinianRing :
    List.TFAE
      [IsQuasiFrobenius R,
       ∀ (M : Type u) [AddCommGroup M] [Module R M],
         Module.Projective R M ↔ Module.Injective R M,
       (TauCeti.ExactStructure.abelian (ModuleCat.{u} R)).IsFrobenius,
       ∀ (M : Type u) [AddCommGroup M] [Module R M],
         Module.Projective R M → Module.Injective R M] := by
  tfae_have 1 ↔ 2 := isQuasiFrobenius_iff_projective_iff_injective_of_isSemiprimaryRing
  tfae_have 2 ↔ 3 := ModuleCat.abelian_isFrobenius_iff_univ.symm
  tfae_have 1 ↔ 4 := isQuasiFrobenius_iff_forall_projective_injective_of_isArtinianRing
  tfae_finish

end Artinian

section RightNoetherianRightSelfInjective

variable {R : Type u} [Ring R]

/-- **Faith--Walker equivalence over right Noetherian right self-injective rings**: for `R`
`v`-small (automatic at `v = u`), `IsQuasiFrobenius R` holds iff projective and injective left
`R`-modules in `Type v` coincide. -/
theorem isQuasiFrobenius_iff_projective_iff_injective_of_op
    [IsNoetherianRing Rᵐᵒᵖ] [IsRightSelfInjective R] [Small.{v} R] :
    IsQuasiFrobenius R ↔
      ∀ (M : Type v) [AddCommGroup M] [Module R M],
        Module.Projective R M ↔ Module.Injective R M := by
  refine ⟨fun h M _ _ ↦ ?_, fun h ↦ ?_⟩
  · have : IsQuasiFrobenius R := h
    exact IsQuasiFrobenius.moduleProjective_iff_moduleInjective M
  · obtain ⟨hSelf, hNoeth, -⟩ :=
      isLeftSelfInjective_and_isNoetherian_of_projective_iff_injective h
    have : IsNoetherianRing R := hNoeth
    have : IsSelfInjective R := isSelfInjective_iff.mpr ⟨hSelf, inferInstance⟩
    exact IsQuasiFrobenius.of_isNoetherianRing_of_isSelfInjective

/-- Over a `v`-small right Noetherian right self-injective ring `R`, `IsQuasiFrobenius R` holds iff
`(TauCeti.ExactStructure.abelian (ModuleCat.{v} R)).IsFrobenius`. -/
theorem isQuasiFrobenius_iff_abelian_isFrobenius_of_op
    [IsNoetherianRing Rᵐᵒᵖ] [IsRightSelfInjective R] [Small.{v} R] :
    IsQuasiFrobenius R ↔ (TauCeti.ExactStructure.abelian (ModuleCat.{v} R)).IsFrobenius :=
  isQuasiFrobenius_iff_projective_iff_injective_of_op.trans
    ModuleCat.abelian_isFrobenius_iff.symm

/-- **Faith--Walker three-way `TFAE` over right Noetherian right self-injective rings**. -/
theorem isQuasiFrobenius_tfae_of_op [IsNoetherianRing Rᵐᵒᵖ] [IsRightSelfInjective R] :
    List.TFAE
      [IsQuasiFrobenius R,
       ∀ (M : Type u) [AddCommGroup M] [Module R M],
         Module.Projective R M ↔ Module.Injective R M,
       (TauCeti.ExactStructure.abelian (ModuleCat.{u} R)).IsFrobenius] := by
  tfae_have 1 ↔ 2 := isQuasiFrobenius_iff_projective_iff_injective_of_op
  tfae_have 2 ↔ 3 := ModuleCat.abelian_isFrobenius_iff_univ.symm
  tfae_finish

end RightNoetherianRightSelfInjective

end Ring

namespace CommRing

section CommutativeFaithWalker

variable {R : Type u} [CommRing R]

/-- **Faith--Walker equivalence over commutative rings**: a `v`-small commutative ring `R`
(automatic at `v = u`) satisfies `Ring.IsQuasiFrobenius R` if and only if projective and injective
`R`-modules in `Type v` coincide (with zero finiteness assumptions on `R` or on modules!). -/
theorem isQuasiFrobenius_iff_projective_iff_injective [Small.{v} R] :
    Ring.IsQuasiFrobenius R ↔
      ∀ (M : Type v) [AddCommGroup M] [Module R M],
        Module.Projective R M ↔ Module.Injective R M := by
  refine ⟨fun h M _ _ ↦ ?_, fun h ↦ ?_⟩
  · have : Ring.IsQuasiFrobenius R := h
    exact Ring.IsQuasiFrobenius.moduleProjective_iff_moduleInjective M
  · obtain ⟨hSelf, hNoeth, -⟩ :=
      Ring.isLeftSelfInjective_and_isNoetherian_of_projective_iff_injective h
    have : IsNoetherianRing R := hNoeth
    have : IsNoetherianRing Rᵐᵒᵖ := isNoetherianRing_of_ringEquiv R (RingEquiv.toOpposite R)
    have : Ring.IsLeftSelfInjective R := hSelf
    have : Ring.IsSelfInjective R := isSelfInjective_of_isLeftSelfInjective
    exact Ring.IsQuasiFrobenius.of_isNoetherianRing_of_isSelfInjective

/-- Over a `v`-small commutative ring `R`, `IsQuasiFrobeniusRing R` holds iff projective and
injective `R`-modules in `Type v` coincide. -/
theorem isQuasiFrobeniusRing_iff_projective_iff_injective [Small.{v} R] :
    IsQuasiFrobeniusRing R ↔
      ∀ (M : Type v) [AddCommGroup M] [Module R M],
        Module.Projective R M ↔ Module.Injective R M :=
  isQuasiFrobenius_iff_isQuasiFrobeniusRing.symm.trans
    isQuasiFrobenius_iff_projective_iff_injective

/-- Over a `v`-small commutative ring `R`, `Ring.IsQuasiFrobenius R` holds iff
`(TauCeti.ExactStructure.abelian (ModuleCat.{v} R)).IsFrobenius`. -/
theorem isQuasiFrobenius_iff_abelian_isFrobenius [Small.{v} R] :
    Ring.IsQuasiFrobenius R ↔ (TauCeti.ExactStructure.abelian (ModuleCat.{v} R)).IsFrobenius :=
  isQuasiFrobenius_iff_projective_iff_injective.trans ModuleCat.abelian_isFrobenius_iff.symm

/-- Over a `v`-small commutative ring `R`, `IsQuasiFrobeniusRing R` holds iff
`(TauCeti.ExactStructure.abelian (ModuleCat.{v} R)).IsFrobenius`. -/
theorem isQuasiFrobeniusRing_iff_abelian_isFrobenius [Small.{v} R] :
    IsQuasiFrobeniusRing R ↔ (TauCeti.ExactStructure.abelian (ModuleCat.{v} R)).IsFrobenius :=
  isQuasiFrobenius_iff_isQuasiFrobeniusRing.symm.trans isQuasiFrobenius_iff_abelian_isFrobenius

/-- **Faith--Walker four-way `TFAE` over commutative rings** (`R : Type u`). -/
theorem isQuasiFrobenius_tfae :
    List.TFAE
      [Ring.IsQuasiFrobenius R,
       IsQuasiFrobeniusRing R,
       ∀ (M : Type u) [AddCommGroup M] [Module R M],
         Module.Projective R M ↔ Module.Injective R M,
       (TauCeti.ExactStructure.abelian (ModuleCat.{u} R)).IsFrobenius] := by
  tfae_have 1 ↔ 2 := isQuasiFrobenius_iff_isQuasiFrobeniusRing
  tfae_have 1 ↔ 3 := isQuasiFrobenius_iff_projective_iff_injective
  tfae_have 3 ↔ 4 := ModuleCat.abelian_isFrobenius_iff_univ.symm
  tfae_finish

end CommutativeFaithWalker

end CommRing

/-! ### Concrete nontrivial positive and negative witnesses -/

namespace Ring

/-- **Nontrivial non-semisimple commutative Faith--Walker witness (`ZMod 4`)**: `ℤ/4ℤ` is
nontrivial and not semisimple, yet `ModuleCat.{0} (ZMod 4)` is Frobenius and projective and
injective `ZMod 4`-modules coincide in every universe `Type v`. -/
theorem projective_iff_injective_zmod_four_and_isFrobenius :
    Nontrivial (ZMod 4) ∧ ¬ IsSemisimpleRing (ZMod 4) ∧
      (TauCeti.ExactStructure.abelian (ModuleCat.{0} (ZMod 4))).IsFrobenius ∧
      ∀ (M : Type v) [AddCommGroup M] [Module (ZMod 4) M],
        Module.Projective (ZMod 4) M ↔ Module.Injective (ZMod 4) M := by
  have : Small.{v} (ZMod 4) := small_of_injective (Fintype.equivFin (ZMod 4)).injective
  exact ⟨⟨⟨0, 1, by decide⟩⟩, isQuasiFrobenius_zmod_four_and_not_isSemisimpleRing.2,
    ModuleCat.abelian_isFrobenius_univ_of_isQuasiFrobenius (ZMod 4),
    fun M _ _ ↦ IsQuasiFrobenius.moduleProjective_iff_moduleInjective M⟩

/-- **Nontrivial noncommutative Faith--Walker witness (`Matrix (Fin 2) (Fin 2) ℚ`)**: `M₂(ℚ)` is
nontrivial and noncommutative, yet `ModuleCat.{0} (Matrix (Fin 2) (Fin 2) ℚ)` is Frobenius and
projective and injective `M₂(ℚ)`-modules coincide. -/
theorem projective_iff_injective_matrix_rat_and_isFrobenius :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℚ) ∧
      (∃ A B : Matrix (Fin 2) (Fin 2) ℚ, A * B ≠ B * A) ∧
      (TauCeti.ExactStructure.abelian (ModuleCat.{0} (Matrix (Fin 2) (Fin 2) ℚ))).IsFrobenius ∧
      ∀ (M : Type) [AddCommGroup M] [Module (Matrix (Fin 2) (Fin 2) ℚ) M],
        Module.Projective (Matrix (Fin 2) (Fin 2) ℚ) M ↔
          Module.Injective (Matrix (Fin 2) (Fin 2) ℚ) M := by
  have : IsQuasiFrobenius (Matrix (Fin 2) (Fin 2) ℚ) := Matrix.isQuasiFrobenius (Fin 2) ℚ
  have hnc : ∃ A B : Matrix (Fin 2) (Fin 2) ℚ, A * B ≠ B * A := by
    refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, fun h ↦ ?_⟩
    have h00 := congr_fun (congr_fun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
  exact ⟨inferInstance, hnc,
    ModuleCat.abelian_isFrobenius_univ_of_isQuasiFrobenius (Matrix (Fin 2) (Fin 2) ℚ),
    fun M _ _ ↦ IsQuasiFrobenius.moduleProjective_iff_moduleInjective_univ M⟩

/-- **Negative witness on `ℤ` (`ℚ` is injective over `ℤ` yet not projective over `ℤ`)**: over the
nontrivial Noetherian ring `ℤ`, the divisible module `ℚ` is injective (`Module.Injective ℤ ℚ`), yet
every `ℤ`-linear map `ℚ →ₗ[ℤ] ℤ` vanishes so `ℚ` is not projective over `ℤ`. -/
theorem moduleInjective_int_rat_and_not_moduleProjective :
    Nontrivial ℤ ∧ Module.Injective ℤ ℚ ∧ ¬ Module.Projective ℤ ℚ := by
  refine ⟨inferInstance, (Module.Baer.of_isDivisibleBy ℚ).injective, fun hP ↦ ?_⟩
  obtain ⟨s, hs⟩ := Module.projective_def.mp hP
  have hs1 : s 1 ≠ 0 := fun h0 ↦ by
    have h10 : (1 : ℚ) = 0 := by
      calc (1 : ℚ) = Finsupp.linearCombination ℤ id (s 1) := (hs 1).symm
        _ = 0 := by rw [h0, map_zero]
    norm_num at h10
  obtain ⟨q₀, hq₀⟩ := Finsupp.support_nonempty_iff.mpr hs1
  let n : ℤ := s 1 q₀
  have hn0 : n ≠ 0 := Finsupp.mem_support_iff.mp hq₀
  let m : ℕ := n.natAbs + 1
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hq : (1 : ℚ) = (m : ℤ) • ((m : ℚ)⁻¹) := by
    rw [zsmul_eq_mul, Int.cast_natCast, mul_inv_cancel₀ hm0]
  have hdiv : n = (m : ℤ) * (s ((m : ℚ)⁻¹) q₀) := by
    calc n = (FunLike.evalLinearMap ℤ (ℚ →₀ ℤ) q₀ ∘ₗ s) 1 := rfl
      _ = (FunLike.evalLinearMap ℤ (ℚ →₀ ℤ) q₀ ∘ₗ s) ((m : ℤ) • ((m : ℚ)⁻¹)) := by rw [← hq]
      _ = (m : ℤ) * (s ((m : ℚ)⁻¹) q₀) := by rw [map_smul, smul_eq_mul]; rfl
  have habs : n.natAbs = m * (s ((m : ℚ)⁻¹) q₀).natAbs := by
    have h1 := congrArg Int.natAbs hdiv
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
  rcases Nat.eq_zero_or_pos (s ((m : ℚ)⁻¹) q₀).natAbs with h0 | hpos
  · rw [h0, mul_zero] at habs
    exact hn0 (Int.natAbs_eq_zero.mp habs)
  · have hle : m ≤ n.natAbs := habs ▸ Nat.le_mul_of_pos_right m hpos
    omega

/-- **Negative Artinian non-QF witness (`TrivSqZeroExt ℚ (ℚ × ℚ)`)**: the `3`-dimensional
commutative Artinian local algebra `ℚ ⋉ (ℚ × ℚ)` is nontrivial and Artinian, yet its module
category `ModuleCat.{0} (TrivSqZeroExt ℚ (ℚ × ℚ))` is not a Frobenius exact category. -/
theorem isArtinianRing_trivSqZeroExt_and_not_isFrobenius :
    Nontrivial (TrivSqZeroExt ℚ (ℚ × ℚ)) ∧
      IsArtinianRing (TrivSqZeroExt ℚ (ℚ × ℚ)) ∧
      ¬ (TauCeti.ExactStructure.abelian (ModuleCat.{0} (TrivSqZeroExt ℚ (ℚ × ℚ)))).IsFrobenius := by
  obtain ⟨hArt, _, hnotQF⟩ := isArtinianRing_trivSqZeroExt_rat_prod_and_not_isLeftSelfInjective
  have : IsArtinianRing (TrivSqZeroExt ℚ (ℚ × ℚ)) := hArt
  exact ⟨inferInstance, hArt,
    fun hF ↦ hnotQF (isQuasiFrobenius_iff_abelian_isFrobenius_of_isSemiprimaryRing.mpr hF)⟩

end Ring

end
