module

public import PaperLib.Combinatorics.Matroid.Rank
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.Matroid.Minor.Order
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.Finiteness.Defs

import PaperLib.Combinatorics.Matroid.Flat
import Mathlib.LinearAlgebra.Dual.Lemmas
/-!
# Vector Matroids, Linear Representability, Dual Orthogonality, and Binary Matroids

This module develops linear representations of matroids over division rings and fields, quotient
contractions and minor permanence, orthogonal duality of finite field-representable matroids, and
circuit–cocircuit parity for binary matroids together with $U_{2,4}$ (`Matroid.unif 2 4`).

## Main declarations
- `Matroid.vectorMatroid`, `Matroid.IsRepresentableOver`, `Matroid.IsBinary`: vector matroids over
  a division ring `K`, `K`-representability, binary matroids, and
  `IsRepresentableOver.of_vectorMatroid`.
- `Matroid.vectorMatroid_closure_eq`, `Matroid.vectorMatroid_isRkFinite`,
  `Matroid.vectorMatroid_rk_eq_finrank`, `Matroid.vectorMatroid_contract`,
  `Matroid.IsRepresentableOver.minor`: span closure, finite-rank permanence, `finrank` rank bridge,
  quotient-module contraction, and permanence under isomorphisms, sums, and minors.
- `Matroid.IsRepresentableOver.dual`, `Matroid.isRepresentableOver_dual_iff`: orthogonal duality of
  finite field-representable matroids.
- `Matroid.IsBinary.even_ncard_inter_of_isCircuit_of_isCocircuit`,
  `Matroid.isBinary_iff_forall_isCircuit_isCocircuit_even`: circuit–cocircuit intersection parity.
- `Matroid.not_isBinary_unif_two_four`, `Matroid.not_isBinary_of_unif_two_four_minor`,
  `Matroid.isRepresentableOver_unif_two_four_zmod_three`,
  `Matroid.isRepresentableOver_unif_two_four_rat`: non-binarity and representations of `unif 2 4`.

## References

* Himadri Shekhar Chakraborty, Tsuyoshi Miezaki, Chong Zheng, *Weighted Tutte-Grothendieck
  polynomials of graphs*, arXiv:2203.14366 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function Submodule

namespace Matroid

/-! ### 1. Vector Matroids and Linear Representability -/

section VectorMatroid

universe u v

variable {α : Type u}

/-- The vector matroid on ground set `E : Set α` determined by `K`-linear independence of an
indexed family of vectors `v : α → V` over a division ring `K`. -/
def vectorMatroid (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V] [Module K V]
    (v : α → V) (E : Set α) : Matroid α :=
  (IndepMatroid.ofFinitary E
    (fun I ↦ I ⊆ E ∧ LinearIndepOn K v I)
    ⟨empty_subset E, linearIndepOn_empty K v⟩
    (fun _ _ hJ hIJ ↦ ⟨hIJ.trans hJ.1, hJ.2.mono hIJ⟩)
    (by
      intro I B hI hImax hBmax
      obtain ⟨e, heI, hins⟩ := exists_insert_of_not_maximal
        (fun _ _ hJ hIJ ↦ ⟨hIJ.trans hJ.1, hJ.2.mono hIJ⟩) hI hImax
      by_cases heB : e ∈ B
      · exact ⟨e, ⟨heB, heI⟩, hins⟩
      have heE : e ∈ E := hins.1 (mem_insert e I)
      have he_not_spanI : v e ∉ span K (v '' I) := ((linearIndepOn_insert heI).mp hins.2).2
      have hnotB : ¬ (insert e B ⊆ E ∧ LinearIndepOn K v (insert e B)) :=
        fun hBins ↦ hBmax.not_prop_of_ssuperset (ssubset_insert heB) hBins
      have he_spanB : v e ∈ span K (v '' B) := by
        by_contra hnot
        exact hnotB ⟨insert_subset heE hBmax.1.1, (linearIndepOn_insert heB).mpr ⟨hBmax.1.2, hnot⟩⟩
      have hnot_sub : ¬ v '' B ⊆ span K (v '' I) :=
        fun hsub ↦ he_not_spanI (span_le.mpr hsub he_spanB)
      obtain ⟨_, ⟨x, hxB, rfl⟩, hx_not_spanI⟩ := not_subset.mp hnot_sub
      have hxI : x ∉ I := fun hx ↦ hx_not_spanI (subset_span (mem_image_of_mem v hx))
      exact ⟨x, ⟨hxB, hxI⟩, insert_subset (hBmax.1.1 hxB) hI.1,
        (linearIndepOn_insert hxI).mpr ⟨hI.2, hx_not_spanI⟩⟩)
    (fun I hfin ↦ ⟨fun x hx ↦ (hfin {x} (singleton_subset_iff.mpr hx) (finite_singleton x)).1 rfl,
      linearIndepOn_of_finite I fun J hJI hJfin ↦ (hfin J hJI hJfin).2⟩)
    (fun _ hI ↦ hI.1)).matroid

/-- The ground set of `vectorMatroid K v E` is `E`. -/
@[simp, grind =]
theorem vectorMatroid_ground (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V] [Module K V]
    (v : α → V) (E : Set α) : (vectorMatroid K v E).E = E := rfl

/-- Every vector matroid over a division ring is finitary. -/
instance instFinitaryVectorMatroid (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] (v : α → V) (E : Set α) : Finitary (vectorMatroid K v E) := by
  dsimp [vectorMatroid]; infer_instance

section VectorMatroidBasic

variable {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- A set `I` is independent in `vectorMatroid K v E` if and only if `I ⊆ E` and the restricted
family `fun x : I ↦ v x` is `K`-linearly independent. -/
@[simp, grind =]
theorem vectorMatroid_indep_iff {v : α → V} {E I : Set α} :
    (vectorMatroid K v E).Indep I ↔ I ⊆ E ∧ LinearIndependent K (fun x : I ↦ v x) := Iff.rfl

/-- `LinearIndepOn` reformulation of independence in `vectorMatroid K v E`. -/
theorem vectorMatroid_indep_iff_linearIndepOn {v : α → V} {E I : Set α} :
    (vectorMatroid K v E).Indep I ↔ I ⊆ E ∧ LinearIndepOn K v I := Iff.rfl

/-- `vectorMatroid K v E` depends only on the values of `v` on `E`. -/
theorem vectorMatroid_congr {v₁ v₂ : α → V} {E : Set α} (h : EqOn v₁ v₂ E) :
    vectorMatroid K v₁ E = vectorMatroid K v₂ E :=
  ext_indep rfl fun I hIE ↦ by
    have hfun : (fun x : I ↦ v₁ x) = fun x : I ↦ v₂ x := funext fun x ↦ h (hIE x.property)
    rw [vectorMatroid_indep_iff, vectorMatroid_indep_iff, hfun]

/-- Composing `v` with an injective `K`-linear map leaves `vectorMatroid K v E` unchanged. -/
theorem vectorMatroid_comp_of_injective (f : V →ₗ[K] W) (hf : Injective f) (v : α → V) (E : Set α) :
    vectorMatroid K (f ∘ v) E = vectorMatroid K v E :=
  ext_indep rfl fun _ _ ↦ and_congr_right fun _ ↦
    LinearMap.linearIndependent_iff f (LinearMap.ker_eq_bot.mpr hf)

private lemma span_image_isBasis' {v : α → V} {E I X : Set α}
    (hI : (vectorMatroid K v E).IsBasis' I X) :
    span K (v '' I) = span K (v '' (X ∩ E)) := by
  have hIB : (vectorMatroid K v E).IsBasis I (X ∩ E) := hI.isBasis_inter_ground
  refine le_antisymm (span_mono (image_mono hIB.subset)) (span_le.mpr ?_)
  rintro _ ⟨x, hxXE, rfl⟩
  rw [SetLike.mem_coe]
  by_cases hxI : x ∈ I
  · exact subset_span (mem_image_of_mem v hxI)
  · have hnot : ¬ (vectorMatroid K v E).Indep (insert x I) := fun hind ↦
      hxI (hIB.eq_of_subset_indep hind (subset_insert x I) (insert_subset hxXE hIB.subset) ▸
        mem_insert x I)
    rw [vectorMatroid_indep_iff] at hnot
    have hli : LinearIndepOn K v I := hI.indep.2
    rw [hli.mem_span_iff]
    exact fun hins ↦ (hnot ⟨insert_subset hxXE.2 hIB.indep.subset_ground, hins⟩).elim

private noncomputable def submoduleBasisOfSpanEq {v : α → V} {I : Set α} {S : Submodule K V}
    (hli : LinearIndepOn K v I) (hspan : span K (v '' I) = S) : Module.Basis I K S :=
  let bvec : I → S := fun x ↦ ⟨v x, hspan ▸ subset_span (mem_image_of_mem v x.property)⟩
  have hcomp : S.subtype ∘ bvec = fun x : I ↦ v x := rfl
  Module.Basis.mk (LinearIndependent.of_comp S.subtype (by rw [hcomp]; exact hli))
    fun ⟨u, hu⟩ _ ↦ by
    have hmap : Submodule.map S.subtype (span K (range bvec)) = span K (v '' I) := by
      rw [LinearMap.map_span, ← image_univ, ← image_comp]; congr 1; ext z; simp [bvec]
    obtain ⟨w, hw, hw_eq⟩ := (hmap.symm ▸ hspan.symm ▸ hu :
      u ∈ Submodule.map S.subtype (span K (range bvec)))
    exact (Subtype.ext hw_eq : w = ⟨u, hu⟩) ▸ hw

end VectorMatroidBasic

/-- A matroid `M : Matroid α` is linearly representable over a division ring `K` if `M` arises as
`vectorMatroid K v M.E` for a vector family `v : α → (M.E →₀ K)`. -/
def IsRepresentableOver (K : Type*) [DivisionRing K] (M : Matroid α) : Prop :=
  ∃ v : α → (M.E →₀ K), M = vectorMatroid K v M.E

/-- Unfolded definition of `Matroid.IsRepresentableOver`. -/
theorem isRepresentableOver_def (K : Type*) [DivisionRing K] (M : Matroid α) :
    M.IsRepresentableOver K ↔ ∃ v : α → (M.E →₀ K), M = vectorMatroid K v M.E := Iff.rfl

private lemma exists_eq_vectorMatroid {K : Type v} [DivisionRing K] {M : Matroid α}
    (hM : M.IsRepresentableOver K) :
    ∃ (E : Set α) (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module K V) (v : α → V),
      M = vectorMatroid K v E :=
  let ⟨v, hv⟩ := hM; ⟨M.E, M.E →₀ K, inferInstance, inferInstance, v, hv⟩

/-- Any matroid realized as `vectorMatroid K v M.E` in an arbitrary `K`-module `V` (in any
universe) satisfies `M.IsRepresentableOver K`. -/
theorem IsRepresentableOver.of_vectorMatroid {K : Type*} [DivisionRing K]
    {V : Type*} [AddCommGroup V] [Module K V] {M : Matroid α} {v : α → V}
    (hM : M = vectorMatroid K v M.E) : M.IsRepresentableOver K := by
  classical
  obtain ⟨B, hB⟩ := (vectorMatroid K v M.E).exists_isBase
  have hBE : B ⊆ M.E := hB.subset_ground
  let S := span K (v '' M.E)
  have hspan : span K (v '' B) = S := by
    simpa [inter_self] using span_image_isBasis' hB.isBasis_ground.isBasis'
  let b : Module.Basis B K S := submoduleBasisOfSpanEq hB.indep.2 hspan
  let φ : S →ₗ[K] (M.E →₀ K) :=
    (Finsupp.lmapDomain K K (Set.inclusion hBE)).comp b.repr.toLinearMap
  have hφ_inj : Injective φ :=
    (Finsupp.mapDomain_injective (Set.inclusion_injective hBE)).comp b.repr.injective
  let v' : α → (M.E →₀ K) := fun a ↦
    if ha : a ∈ M.E then φ ⟨v a, subset_span (mem_image_of_mem v ha)⟩ else 0
  refine ⟨v', hM.trans <| ext_indep rfl fun I hIE ↦ ?_⟩
  rw [vectorMatroid_ground] at hIE
  rw [vectorMatroid_indep_iff, vectorMatroid_indep_iff, and_iff_right hIE, and_iff_right hIE]
  let fI : I → S := fun x ↦ ⟨v x, subset_span (mem_image_of_mem v (hIE x.property))⟩
  have hvI : (fun x : I ↦ v x) = S.subtype ∘ fI := rfl
  have hv'I : (fun x : I ↦ v' x) = φ ∘ fI := funext fun x ↦ by
    simp only [v', hIE x.property, ↓reduceDIte, comp_apply, fI]
  rw [hvI, hv'I, LinearMap.linearIndependent_iff S.subtype S.ker_subtype,
    LinearMap.linearIndependent_iff φ (LinearMap.ker_eq_bot.mpr hφ_inj)]

/-- Every `vectorMatroid K v E` is representable over `K`. -/
theorem vectorMatroid_isRepresentableOver (K : Type*) [DivisionRing K] {V : Type*}
    [AddCommGroup V] [Module K V] (v : α → V) (E : Set α) :
    (vectorMatroid K v E).IsRepresentableOver K :=
  IsRepresentableOver.of_vectorMatroid rfl

/-- Universe-exact module characterization of `IsRepresentableOver`: `M : Matroid α` (`α : Type u`)
is representable over `K : Type v` if and only if `M = vectorMatroid K v M.E` for some `K`-module
`V : Type (max u v)` and family `v : α → V`. -/
theorem isRepresentableOver_iff_exists_module (K : Type v) [DivisionRing K] {M : Matroid α} :
    M.IsRepresentableOver K ↔
      ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module K V) (v : α → V),
        M = vectorMatroid K v M.E where
  mp := fun ⟨v, hv⟩ ↦ ⟨M.E →₀ K, inferInstance, inferInstance, v, hv⟩
  mpr := fun ⟨_, _, _, _, hv⟩ ↦ IsRepresentableOver.of_vectorMatroid hv

/-- Every matroid representable over a division ring is finitary. -/
theorem IsRepresentableOver.finitary {K : Type v} [DivisionRing K] {M : Matroid α}
    (hM : M.IsRepresentableOver K) : M.Finitary := by
  obtain ⟨_, _, _, _, _, rfl⟩ := exists_eq_vectorMatroid hM; infer_instance

/-- Every free matroid `freeOn E` is representable over every division ring `K`. -/
@[simp]
theorem isRepresentableOver_freeOn (K : Type*) [DivisionRing K] (E : Set α) :
    (freeOn E).IsRepresentableOver K := by
  classical
  let v : α → (E →₀ K) := fun a ↦ if ha : a ∈ E then Finsupp.single ⟨a, ha⟩ 1 else 0
  refine IsRepresentableOver.of_vectorMatroid (v := v) (ext_indep rfl fun I hIE ↦ ?_)
  rw [freeOn_ground] at hIE
  rw [freeOn_indep_iff, freeOn_ground, vectorMatroid_indep_iff, and_iff_right hIE]
  refine iff_of_true hIE ?_
  have hvI : (fun x : I ↦ v x) =
      (Finsupp.basisSingleOne : Module.Basis E K (E →₀ K)) ∘ Set.inclusion hIE :=
    funext fun x ↦ by simp [v, hIE x.property]
  rw [hvI]
  exact (Finsupp.basisSingleOne (R := K) (ι := E)).linearIndependent.comp
    (Set.inclusion hIE) (Set.inclusion_injective hIE)

/-- A matroid `M` is *binary* if it is linearly representable over `ZMod 2`. -/
def IsBinary (M : Matroid α) : Prop := M.IsRepresentableOver (ZMod 2)

/-- Unfolded definition of `Matroid.IsBinary`. -/
theorem isBinary_def (M : Matroid α) : M.IsBinary = M.IsRepresentableOver (ZMod 2) := rfl

/-- Equivalence between `Matroid.IsBinary` and linear representability over `ZMod 2`. -/
@[simp, grind =]
theorem isBinary_iff {M : Matroid α} : M.IsBinary ↔ M.IsRepresentableOver (ZMod 2) := Iff.rfl

/-- Every binary matroid is finitary. -/
theorem IsBinary.finitary {M : Matroid α} (hM : M.IsBinary) : M.Finitary :=
  IsRepresentableOver.finitary hM

/-- Every free matroid `freeOn E` is binary. -/
theorem isBinary_freeOn (E : Set α) : (freeOn E).IsBinary := isRepresentableOver_freeOn (ZMod 2) E

end VectorMatroid

/-! ### 2. Closure, Rank, Quotient Contraction, and Minor Permanence -/

section Permanence

variable {α β : Type*}

section VectorClosure

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Membership in `(vectorMatroid K v E).closure X` is `K`-linear span membership inside `E`. -/
@[simp, grind =]
theorem mem_vectorMatroid_closure_iff {v : α → V} {E X : Set α} {e : α} :
    e ∈ (vectorMatroid K v E).closure X ↔ e ∈ E ∧ v e ∈ span K (v '' (X ∩ E)) := by
  obtain ⟨I, hI⟩ := (vectorMatroid K v E).exists_isBasis' X
  have hli : LinearIndepOn K v I := hI.indep.2
  rw [← hI.closure_eq_closure, hI.indep.mem_closure_iff', vectorMatroid_ground,
    ← span_image_isBasis' hI, hli.mem_span_iff]
  exact and_congr_right fun heE ↦ by
    rw [vectorMatroid_indep_iff, and_iff_right (insert_subset heE hI.indep.subset_ground)]; rfl

end VectorClosure

section VectorOps

variable (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Explicit linear-span formula for the closure operator of `vectorMatroid K v E`. -/
theorem vectorMatroid_closure_eq (v : α → V) (E X : Set α) :
    (vectorMatroid K v E).closure X = {e ∈ E | v e ∈ span K (v '' (X ∩ E))} :=
  Set.ext fun _ ↦ mem_vectorMatroid_closure_iff

/-- Whenever `span K (v '' (X ∩ E))` is finite-dimensional over `K`, `X` has finite rank in
`vectorMatroid K v E`. -/
theorem vectorMatroid_isRkFinite (v : α → V) (E X : Set α)
    [Module.Finite K ↥(span K (v '' (X ∩ E)))] :
    (vectorMatroid K v E).IsRkFinite X := by
  obtain ⟨I, hI⟩ := (vectorMatroid K v E).exists_isBasis' X
  have : Finite I :=
    Module.Finite.finite_basis (submoduleBasisOfSpanEq hI.indep.2 (span_image_isBasis' hI))
  exact hI.isRkFinite_of_finite (Set.toFinite I)

/-- Whenever `span K (v '' E)` is finite-dimensional over `K`, `vectorMatroid K v E` has finite
rank. -/
instance instRankFiniteVectorMatroid (v : α → V) (E : Set α)
    [Module.Finite K ↥(span K (v '' E))] : RankFinite (vectorMatroid K v E) := by
  have : Module.Finite K ↥(span K (v '' (E ∩ E))) := by rwa [inter_self]
  exact isRkFinite_ground_iff_rankFinite.mp (vectorMatroid_isRkFinite K v E E)

/-- Whenever `span K (v '' (X ∩ E))` is finite-dimensional over `K`, the natural-number matroid
rank `(vectorMatroid K v E).rk X` equals `Module.finrank K (span K (v '' (X ∩ E)))`. -/
theorem vectorMatroid_rk_eq_finrank (v : α → V) (E X : Set α)
    [Module.Finite K ↥(span K (v '' (X ∩ E)))] :
    (vectorMatroid K v E).rk X = Module.finrank K ↥(span K (v '' (X ∩ E))) := by
  obtain ⟨I, hI, hIfin⟩ := (vectorMatroid_isRkFinite K v E X).exists_finite_isBasis'
  let b := submoduleBasisOfSpanEq hI.indep.2 (span_image_isBasis' hI)
  let _ : Fintype I := hIfin.fintype
  rw [hI.rk_eq_ncard, Module.finrank_eq_card_basis b, ncard_eq_toFinset_card', toFinset_card]

/-- Whenever `span K (v '' E)` is finite-dimensional over `K`, `(vectorMatroid K v E).rank` equals
`Module.finrank K (span K (v '' E))`. -/
theorem vectorMatroid_rank_eq_finrank (v : α → V) (E : Set α) [Module.Finite K ↥(span K (v '' E))] :
    (vectorMatroid K v E).rank = Module.finrank K ↥(span K (v '' E)) := by
  have : Module.Finite K ↥(span K (v '' (E ∩ E))) := by rwa [inter_self]
  have h := vectorMatroid_rk_eq_finrank K v E E
  rw [inter_self] at h
  rw [← rk_ground, vectorMatroid_ground, h]

/-- Restricting `vectorMatroid K v E` to a subset `R ⊆ E` yields `vectorMatroid K v R`. -/
theorem vectorMatroid_restrict (v : α → V) {E R : Set α} (hR : R ⊆ E) :
    (vectorMatroid K v E) ↾ R = vectorMatroid K v R :=
  ext_indep rfl fun I hIR ↦ by
    rw [restrict_ground_eq] at hIR
    rw [restrict_indep_iff, vectorMatroid_indep_iff, vectorMatroid_indep_iff,
      and_iff_left hIR, and_iff_right (hIR.trans hR), and_iff_right hIR]

/-- Deleting `D` from `vectorMatroid K v E` restricts the ground set to `E \ D`. -/
@[simp]
theorem vectorMatroid_delete (v : α → V) (E D : Set α) :
    (vectorMatroid K v E) ＼ D = vectorMatroid K v (E \ D) := by
  rw [delete_eq_restrict, vectorMatroid_ground, vectorMatroid_restrict K v sdiff_subset]

/-- Contracting `C` in `vectorMatroid K v E` corresponds to projecting `v` modulo the subspace
`span K (v '' (C ∩ E))` on the remaining ground set `E \ C`. -/
theorem vectorMatroid_contract (v : α → V) (E C : Set α) :
    (vectorMatroid K v E) ／ C =
      vectorMatroid K (Submodule.mkQ (span K (v '' (C ∩ E))) ∘ v) (E \ C) := by
  obtain ⟨J, hJ⟩ := (vectorMatroid K v E).exists_isBasis' C
  have hspan : span K (v '' J) = span K (v '' (C ∩ E)) := span_image_isBasis' hJ
  have hliJ : LinearIndepOn K v J := hJ.indep.2
  refine ext_indep rfl fun I hIE ↦ ?_
  rw [contract_ground, vectorMatroid_ground] at hIE
  have hdisjCI : Disjoint C I := disjoint_sdiff_right.mono_right hIE
  have hdisjJI : Disjoint J I := hdisjCI.mono_left hJ.subset
  have hIJE : I ∪ J ⊆ E := union_subset (hIE.trans sdiff_subset) hJ.indep.subset_ground
  rw [hJ.contract_indep_iff, vectorMatroid_indep_iff, vectorMatroid_indep_iff,
    and_iff_left hdisjCI, and_iff_right hIJE, and_iff_right hIE, union_comm]
  change LinearIndepOn K v (J ∪ I) ↔ LinearIndepOn K (mkQ (span K (v '' (C ∩ E))) ∘ v) I
  rw [← hspan, hliJ.quotient_iff_union hdisjJI]

end VectorOps

private lemma isRepresentableOver_of_iso {K : Type*} [DivisionRing K] {M : Matroid α}
    {N : Matroid β} (e : M.Iso N) (hM : M.IsRepresentableOver K) : N.IsRepresentableOver K := by
  classical
  obtain ⟨E, V, _, _, v, rfl⟩ := exists_eq_vectorMatroid hM
  let w : β → V := fun b ↦ if hb : b ∈ N.E then v (e.toEquiv.symm ⟨b, hb⟩).val else 0
  refine IsRepresentableOver.of_vectorMatroid (v := w) (ext_indep rfl fun J hJN ↦ ?_)
  rw [← e.symm.indep_image_iff hJN]
  have himgE : e.symm.image J ⊆ E := e.symm.image_subset_ground J
  rw [vectorMatroid_indep_iff, vectorMatroid_indep_iff, and_iff_right himgE, and_iff_right hJN]
  let g : J ≃ ↑(e.symm.image J) :=
    { toFun := fun y ↦ ⟨(e.toEquiv.symm ⟨y.val, hJN y.property⟩).val, by
        rw [Iso.image_def, Iso.symm_toEquiv]
        exact ⟨e.toEquiv.symm ⟨y.val, hJN y.property⟩, ⟨⟨y.val, hJN y.property⟩, y.property, rfl⟩,
            rfl⟩⟩
      invFun := fun x ↦ ⟨(e.toEquiv ⟨x.val, himgE x.property⟩).val, by
        obtain ⟨_, ⟨⟨b, hbN⟩, hbJ, rfl⟩, hval⟩ := x.property
        have hsub : (⟨x.val, himgE x.property⟩ : (vectorMatroid K v E).E) =
            e.toEquiv.symm ⟨b, hbN⟩ :=
          Subtype.ext hval.symm
        have hb_eq : (e.toEquiv ⟨x.val, himgE x.property⟩).val = b := by
            rw [hsub, Equiv.apply_symm_apply]
        exact hb_eq ▸ hbJ⟩
      left_inv := fun _ ↦ by
        apply Subtype.ext; simp only
        exact congr_arg Subtype.val (e.toEquiv.apply_symm_apply _)
      right_inv := fun _ ↦ by
        apply Subtype.ext; simp only
        exact congr_arg Subtype.val (e.toEquiv.symm_apply_apply _) }
  have hw_comp : (fun y : J ↦ w y) = (fun x : ↑(e.symm.image J) ↦ v x) ∘ g :=
    funext fun y ↦ by simp [w, hJN y.property, g]
  rw [hw_comp, linearIndependent_equiv g]

/-- Bundled matroid isomorphisms preserve linear representability over any division ring `K`. -/
theorem Iso.isRepresentableOver_iff {K : Type*} [DivisionRing K] {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) : M.IsRepresentableOver K ↔ N.IsRepresentableOver K :=
  ⟨isRepresentableOver_of_iso e, isRepresentableOver_of_iso e.symm⟩

/-- Propositional matroid isomorphism (`IsIso`) preserves linear representability over `K`. -/
theorem IsIso.isRepresentableOver_iff {K : Type*} [DivisionRing K] {M : Matroid α} {N : Matroid β}
    (h : M.IsIso N) : M.IsRepresentableOver K ↔ N.IsRepresentableOver K :=
  let ⟨e⟩ := h; e.isRepresentableOver_iff

/-- Bundled matroid isomorphisms preserve binarity. -/
theorem Iso.isBinary_iff {M : Matroid α} {N : Matroid β} (e : M.Iso N) :
    M.IsBinary ↔ N.IsBinary := e.isRepresentableOver_iff

/-- Propositional matroid isomorphism (`IsIso`) preserves binarity. -/
theorem IsIso.isBinary_iff {M : Matroid α} {N : Matroid β} (h : M.IsIso N) :
    M.IsBinary ↔ N.IsBinary := h.isRepresentableOver_iff

/-- Disjoint direct sums of `K`-representable matroids are `K`-representable. -/
theorem IsRepresentableOver.disjointSum {K : Type*} [DivisionRing K] {M N : Matroid α}
    (h : Disjoint M.E N.E) (hM : M.IsRepresentableOver K) (hN : N.IsRepresentableOver K) :
    (M.disjointSum N h).IsRepresentableOver K := by
  classical
  obtain ⟨E₁, V₁, _, _, v₁, rfl⟩ := exists_eq_vectorMatroid hM
  obtain ⟨E₂, V₂, _, _, v₂, rfl⟩ := exists_eq_vectorMatroid hN
  have hE : Disjoint E₁ E₂ := h
  let u : α → V₁ × V₂ := fun a ↦ if a ∈ E₁ then (v₁ a, 0) else (0, v₂ a)
  refine IsRepresentableOver.of_vectorMatroid (v := u) (ext_indep rfl fun I hI ↦ ?_)
  rw [disjointSum_ground_eq, vectorMatroid_ground, vectorMatroid_ground] at hI
  rw [disjointSum_indep_iff, disjointSum_ground_eq, vectorMatroid_ground, vectorMatroid_ground,
    vectorMatroid_indep_iff_linearIndepOn, vectorMatroid_indep_iff_linearIndepOn,
    vectorMatroid_indep_iff_linearIndepOn, and_iff_left hI, and_iff_right hI,
    and_iff_right inter_subset_right, and_iff_right inter_subset_right]
  have hsplit : I = (I ∩ E₁) ∪ (I ∩ E₂) := by
    rw [← inter_union_distrib_left, inter_eq_self_of_subset_left hI]
  have hdisj : Disjoint (I ∩ E₁) (I ∩ E₂) := hE.mono inter_subset_right inter_subset_right
  have h₁ : LinearIndepOn K v₁ (I ∩ E₁) ↔ LinearIndepOn K u (I ∩ E₁) := by
    have hu₁ : (fun x : ↑(I ∩ E₁) ↦ u x) = LinearMap.inl K V₁ V₂ ∘ fun x : ↑(I ∩ E₁) ↦ v₁ x :=
      funext fun x ↦ by simp [u, x.property.2]
    exact (LinearMap.linearIndependent_iff (LinearMap.inl K V₁ V₂)
      (LinearMap.ker_eq_bot.mpr LinearMap.inl_injective)).symm.trans (by rw [← hu₁]; rfl)
  have h₂ : LinearIndepOn K v₂ (I ∩ E₂) ↔ LinearIndepOn K u (I ∩ E₂) := by
    have hu₂ : (fun x : ↑(I ∩ E₂) ↦ u x) = LinearMap.inr K V₁ V₂ ∘ fun x : ↑(I ∩ E₂) ↦ v₂ x :=
      funext fun x ↦ by simp [u, Set.disjoint_left.mp hE.symm x.property.2]
    exact (LinearMap.linearIndependent_iff (LinearMap.inr K V₁ V₂)
      (LinearMap.ker_eq_bot.mpr LinearMap.inr_injective)).symm.trans (by rw [← hu₂]; rfl)
  rw [h₁, h₂]
  conv_rhs => rw [hsplit]
  rw [linearIndepOn_union_iff hdisj]
  refine and_congr_right fun _ ↦ (and_iff_left (Submodule.disjoint_def.mpr fun z hz₁ hz₂ ↦ ?_)).symm
  have hz₁' : z.2 = 0 :=
    (span_le (p := LinearMap.ker (LinearMap.snd K V₁ V₂))).mpr
      (by rintro _ ⟨x, hx, rfl⟩; simp [u, hx.2]) hz₁
  have hz₂' : z.1 = 0 :=
    (span_le (p := LinearMap.ker (LinearMap.fst K V₁ V₂))).mpr
      (by rintro _ ⟨x, hx, rfl⟩; simp [u, Set.disjoint_left.mp hE.symm hx.2]) hz₂
  exact Prod.ext hz₂' hz₁'

/-- Restricting a `K`-representable matroid `M` to a subset `R ⊆ M.E` preserves
`K`-representability. -/
theorem IsRepresentableOver.restrict {K : Type*} [DivisionRing K] {M : Matroid α} {R : Set α}
    (hR : R ⊆ M.E) (hM : M.IsRepresentableOver K) : (M ↾ R).IsRepresentableOver K := by
  obtain ⟨E, V, _, _, v, rfl⟩ := exists_eq_vectorMatroid hM
  exact IsRepresentableOver.of_vectorMatroid (vectorMatroid_restrict K v hR)

/-- Deleting any set `D` from a `K`-representable matroid preserves `K`-representability. -/
theorem IsRepresentableOver.delete {K : Type*} [DivisionRing K] {M : Matroid α}
    (hM : M.IsRepresentableOver K) (D : Set α) : (M ＼ D).IsRepresentableOver K := by
  rw [delete_eq_restrict]; exact hM.restrict sdiff_subset

/-- Contracting any set `C` from a `K`-representable matroid preserves `K`-representability. -/
theorem IsRepresentableOver.contract {K : Type*} [DivisionRing K] {M : Matroid α}
    (hM : M.IsRepresentableOver K) (C : Set α) : (M ／ C).IsRepresentableOver K := by
  obtain ⟨E, V, _, _, v, rfl⟩ := exists_eq_vectorMatroid hM
  exact IsRepresentableOver.of_vectorMatroid (vectorMatroid_contract K v E C)

/-- **Minor permanence of linear representability**: every minor of a `K`-representable matroid
over a division ring `K` is `K`-representable. -/
theorem IsRepresentableOver.minor {K : Type*} [DivisionRing K] {M N : Matroid α}
    (hNM : N ≤m M) (hM : M.IsRepresentableOver K) : N.IsRepresentableOver K := by
  obtain ⟨C, D, rfl⟩ := hNM; exact (hM.contract C).delete D

/-- Every minor of a binary matroid is binary. -/
theorem IsBinary.minor {M N : Matroid α} (hNM : N ≤m M) (hM : M.IsBinary) : N.IsBinary :=
  IsRepresentableOver.minor hNM hM

end Permanence

/-! ### 3. Orthogonal Duality of Finite Field-Representable Matroids -/

section Dual

variable {α : Type*}

private lemma sum_restrict_sdiff_eq {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    {E J : Set α} [Fintype E] [Fintype ↑(E \ J)]
    (v : α → V) (g : E → K) (hg : ∀ e : E, (e : α) ∈ J → g e = 0) :
    ∑ y : ↑(E \ J), g ⟨y.val, y.property.1⟩ • v y = ∑ e : E, g e • v e := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset E))
    (p := fun e : E ↦ (e : α) ∈ J)]
  have hzero : ∑ x ∈ Finset.univ.filter (fun e : E ↦ (e : α) ∈ J), g x • v x = 0 :=
    Finset.sum_eq_zero fun e he ↦ by rw [hg e (Finset.mem_filter.mp he).2, zero_smul]
  rw [hzero, zero_add]
  exact Finset.sum_bij (fun (y : ↑(E \ J)) _ ↦ (⟨y.val, y.property.1⟩ : E))
    (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun e he ↦ ⟨⟨e.val, e.property, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private noncomputable def evalPiLinear (K : Type*) [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] (v : α → V) (S : Set α) [Fintype S] : (S → K) →ₗ[K] V :=
  (Finsupp.linearCombination K (fun y : S ↦ v y)).comp
    (Finsupp.linearEquivFunOnFinite K K S).symm.toLinearMap

private lemma evalPiLinear_apply (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (v : α → V) (S : Set α) [Fintype S] (g : S → K) :
    evalPiLinear K v S g = ∑ y : S, g y • v y := by
  simp [evalPiLinear, Finsupp.linearCombination_apply, Finsupp.sum_fintype]

private lemma rk_add_finrank_ker_evalPiLinear {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {v : α → V} {E S : Set α} (hSE : S ⊆ E) [Fintype S] :
    (vectorMatroid K v E).rk S +
      Module.finrank K ↥(LinearMap.ker (evalPiLinear K v S)) = S.ncard := by
  have hrange : LinearMap.range (evalPiLinear K v S) = span K (v '' S) := by
    rw [evalPiLinear, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
      Finsupp.range_linearCombination]
    congr 1; ext u; simp
  have hrk : Module.finrank K ↥(span K (v '' S)) = (vectorMatroid K v E).rk S := by
    have h1 := vectorMatroid_rk_eq_finrank K v E S
    rw [inter_eq_self_of_subset_left hSE] at h1; exact h1.symm
  have h1 := LinearMap.finrank_range_add_finrank_ker (evalPiLinear K v S)
  rwa [hrange, hrk, Module.finrank_pi, ← toFinset_card, ← ncard_eq_toFinset_card' S] at h1

/-- For any finite matroid `M` representable over a field `K`, the dual matroid `M✶` is also
representable over `K` (constructed via coordinate functionals on the space of `K`-linear
dependencies). -/
theorem IsRepresentableOver.dual {K : Type*} [Field K] {M : Matroid α} [M.Finite]
    (hM : M.IsRepresentableOver K) : M✶.IsRepresentableOver K := by
  classical
  obtain ⟨v₀, hMv⟩ := hM
  let E : Set α := M.E
  let V : Type _ := E →₀ K
  let v : α → V := v₀
  have hMv' : M = vectorMatroid K v E := hMv
  have hEfin : E.Finite := M.ground_finite
  let _ : Fintype E := hEfin.fintype
  let L : (E → K) →ₗ[K] V := evalPiLinear K v E
  let W : Subspace K (E → K) := LinearMap.ker L
  let w : α → Module.Dual K W := fun a ↦
    if ha : a ∈ E then (LinearMap.proj (R := K) (⟨a, ha⟩ : E)).comp W.subtype else 0
  have hdual_eq : M✶ = vectorMatroid K w M✶.E := by
    let N := vectorMatroid K w E
    change M✶ = N
    refine ext_indep rfl fun J hJE ↦ ?_
    rw [dual_ground] at hJE
    have hJfin : J.Finite := hEfin.subset hJE
    have hNfin : N.Finite := ⟨hEfin⟩
    rw [← M✶.nullity_eq_zero_iff_indep hJE hJfin, ← N.nullity_eq_zero_iff_indep hJE hJfin]
    suffices hrk : N.rk J = M✶.rk J by
      rw [nullity_def, nullity_def, dual_ground, vectorMatroid_ground, hrk]
    have hN_rk : N.rk J = Module.finrank K ↥(span K (w '' J)) := by
      have h1 := vectorMatroid_rk_eq_finrank K w E J
      rwa [inter_eq_self_of_subset_left hJE] at h1
    let Φ : Subspace K (Module.Dual K W) := span K (w '' J)
    have hcoann := Subspace.finrank_add_finrank_dualCoannihilator_eq Φ
    have hkerL : M.rank + Module.finrank K ↥W = E.ncard := by
      rw [← M.rk_ground, show M.E = E from rfl, hMv']
      exact rk_add_finrank_ker_evalPiLinear Subset.rfl
    let _ : Fintype ↑(E \ J) := hEfin.sdiff.fintype
    let L' : (↑(E \ J) → K) →ₗ[K] V := evalPiLinear K v (E \ J)
    have hkerL' : M.rk (E \ J) + Module.finrank K ↥(LinearMap.ker L') = (E \ J).ncard := by
      rw [hMv']; exact rk_add_finrank_ker_evalPiLinear sdiff_subset
    have hcoann_mem (g : W) : g ∈ Φ.dualCoannihilator ↔ ∀ e : E, (e : α) ∈ J → g.val e = 0 := by
      rw [Submodule.mem_dualCoannihilator]
      refine ⟨fun hg e heJ ↦ ?_, fun hg φ hφ ↦ ?_⟩
      · have hw_eq : w (e : α) = (LinearMap.proj (R := K) e).comp W.subtype := by
          simp [w, e.property]
        have hz := hg (w (e : α)) (subset_span (mem_image_of_mem w heJ))
        rwa [hw_eq] at hz
      · refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
          (fun _ _ _ h1 ↦ by simp [h1]) hφ
        rintro _ ⟨a, haJ, rfl⟩
        have haE : a ∈ E := hJE haJ
        have hw_eq : w a = (LinearMap.proj (R := K) ⟨a, haE⟩).comp W.subtype := by simp [w, haE]
        rw [hw_eq]; exact hg ⟨a, haE⟩ haJ
    let extZero (f : ↑(E \ J) → K) : E → K :=
      fun e ↦ if h : (e : α) ∈ J then 0 else f ⟨e.val, e.property, h⟩
    have hext_zero (f : ↑(E \ J) → K) (e : E) (heJ : (e : α) ∈ J) : extZero f e = 0 := by
      simp [extZero, heJ]
    have hext_L (f : ↑(E \ J) → K) : L (extZero f) = L' f := by
      rw [evalPiLinear_apply, evalPiLinear_apply,
        ← sum_restrict_sdiff_eq v (extZero f) (hext_zero f)]
      exact Finset.sum_congr rfl fun y _ ↦ by simp [extZero, y.property.2]
    have hcoann_eq_ker :
        Module.finrank K ↥Φ.dualCoannihilator = Module.finrank K ↥(LinearMap.ker L') :=
      LinearEquiv.finrank_eq
        { toFun := fun g ↦ ⟨fun y ↦ g.val.val ⟨y.val, y.property.1⟩, by
            rw [LinearMap.mem_ker, evalPiLinear_apply,
              sum_restrict_sdiff_eq v g.val.val
                  ((hcoann_mem g.val).mp g.property), ← evalPiLinear_apply]
            exact g.val.property⟩
          invFun := fun f ↦
            ⟨⟨extZero f.val, by rw [LinearMap.mem_ker, hext_L]; exact f.property⟩,
              (hcoann_mem _).mpr (hext_zero f.val)⟩
          left_inv := fun g ↦ by
            ext e; by_cases heJ : (e : α) ∈ J <;> simp [extZero, heJ,
                (hcoann_mem g.val).mp g.property e]
          right_inv := fun f ↦ by ext y; simp [extZero, y.property.2]
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    have hdual_rk : M✶.rk J + M.rank = M.rk (E \ J) + J.ncard := M.dual_rk_add_rank hJE
    have hcard_split : J.ncard + (E \ J).ncard = E.ncard := by
      rw [← ncard_union_eq disjoint_sdiff_right hJfin hEfin.sdiff, union_sdiff_cancel hJE]
    rw [hN_rk]; change Module.finrank K ↥Φ = M✶.rk J; omega
  exact IsRepresentableOver.of_vectorMatroid hdual_eq

/-- **Orthogonal Duality of Finite Field-Representable Matroids**: for any finite matroid `M` and
field `K`, `M✶` is representable over `K` if and only if `M` is representable over `K`. -/
@[simp]
theorem isRepresentableOver_dual_iff {K : Type*} [Field K] {M : Matroid α} [M.Finite] :
    M✶.IsRepresentableOver K ↔ M.IsRepresentableOver K :=
  ⟨fun h ↦ M.dual_dual ▸ h.dual, IsRepresentableOver.dual⟩

/-- The dual of a finite binary matroid is binary. -/
theorem IsBinary.dual {M : Matroid α} [M.Finite] (hM : M.IsBinary) : M✶.IsBinary :=
  IsRepresentableOver.dual hM

/-- A finite matroid `M` is binary if and only if its dual `M✶` is binary. -/
theorem isBinary_dual_iff {M : Matroid α} [M.Finite] : M✶.IsBinary ↔ M.IsBinary :=
  isRepresentableOver_dual_iff

end Dual

/-! ### 4. Binary Matroids, Circuit–Cocircuit Parity, and Non-Binarity of $U_{2,4}$ -/

section Binary

variable {α : Type*}

private lemma zmod_two_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (hx rfl).elim
  · rfl

private lemma even_iff_natCast_zmod_two_eq_zero {n : ℕ} : Even n ↔ (n : ZMod 2) = 0 := by
  rw [even_iff_two_dvd, ZMod.natCast_eq_zero_iff]

private lemma sum_filter_ne_zero_eq_zero {ι V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {s : Finset ι} {g : ι → ZMod 2} {f : ι → V} [DecidablePred fun x ↦ g x ≠ 0]
    (hsum : ∑ x ∈ s, g x • f x = 0) : ∑ x ∈ s.filter (fun x ↦ g x ≠ 0), f x = 0 := by
  classical
  rw [← hsum, ← Finset.sum_filter_add_sum_filter_not s (fun x ↦ g x ≠ 0)]
  have h0 : ∑ x ∈ s.filter (fun x ↦ ¬ g x ≠ 0), g x • f x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by rw [not_not.mp (Finset.mem_filter.mp hx).2, zero_smul]
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun x hx ↦ by
    rw [zmod_two_eq_one_of_ne_zero (Finset.mem_filter.mp hx).2, one_smul]

/-- In any binary matroid `M` (without ground-set finiteness assumptions), every circuit `C` of `M`
is finite. -/
theorem IsBinary.finite_of_isCircuit {M : Matroid α} {C : Set α} (hM : M.IsBinary)
    (hC : M.IsCircuit C) : C.Finite := by
  have := hM.finitary; exact hC.finite

private lemma sum_circuit_eq_zero_of_vectorMatroid_zmod_two {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {v : α → V} {E C : Set α}
    (hC : (vectorMatroid (ZMod 2) v E).IsCircuit C) (hCfin : C.Finite) :
    ∑ x ∈ hCfin.toFinset, v x = 0 := by
  classical
  have hCE : C ⊆ E := hC.subset_ground
  have hdep : ¬ LinearIndependent (ZMod 2) (fun x : C ↦ v x) := fun hli ↦ hC.not_indep ⟨hCE, hli⟩
  rw [linearIndependent_iff'] at hdep; push Not at hdep
  obtain ⟨s, g, hsum, x₀, hx₀s, hx₀_ne⟩ := hdep
  let _ : Fintype C := hCfin.fintype
  let s' : Finset C := s.filter fun x ↦ g x ≠ 0
  have hsum_s' : ∑ x ∈ s', v x = 0 := sum_filter_ne_zero_eq_zero hsum
  have hs'_univ : s' = Finset.univ := Finset.eq_univ_iff_forall.mpr fun y ↦ by
    by_contra hy
    let f : s' → ↑(C \ {y.val}) := fun z ↦
      ⟨z.val.val, z.val.property, fun h ↦ hy ((Subtype.ext h : z.val = y) ▸ z.property)⟩
    have hf_inj : Injective f := fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    have hli : LinearIndependent (ZMod 2) (fun z : s' ↦ v z.val.val) :=
      (hC.sdiff_singleton_indep y.property).2.comp f hf_inj
    have h0 : ∑ z : s', (1 : ZMod 2) • v z.val.val = 0 := by
      simpa [one_smul, Finset.sum_attach s' (fun x : C ↦ v x.val)] using hsum_s'
    exact one_ne_zero (linearIndependent_iff'.mp hli Finset.univ (fun _ ↦ 1) h0
      ⟨x₀, Finset.mem_filter.mpr ⟨hx₀s, hx₀_ne⟩⟩ (Finset.mem_univ _))
  rw [hs'_univ] at hsum_s'
  rw [← hsum_s']
  exact Finset.sum_bij (fun a ha ↦ (⟨a, hCfin.mem_toFinset.mp ha⟩ : C))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
    (fun x _ ↦ ⟨x.val, hCfin.mem_toFinset.mpr x.property, rfl⟩) (fun _ _ ↦ rfl)

/-- **Circuit–Cocircuit Parity in Arbitrary Binary Matroids**: in every binary matroid `M`
(including infinite binary matroids), the intersection `C ∩ K` of any circuit `C` and any cocircuit
`K` has even cardinality. -/
theorem IsBinary.even_ncard_inter_of_isCircuit_of_isCocircuit {M : Matroid α} {C K : Set α}
    (hM : M.IsBinary) (hC : M.IsCircuit C) (hK : M.IsCocircuit K) :
    Even (C ∩ K).ncard := by
  classical
  obtain ⟨E, V, _, _, v, rfl⟩ := exists_eq_vectorMatroid (isBinary_iff.mp hM)
  have hCfin : C.Finite := hC.finite
  have hCE : C ⊆ E := hC.subset_ground
  obtain ⟨hH, hKE⟩ := isCocircuit_iff_compl_isHyperplane.mp hK
  rw [vectorMatroid_ground] at hH hKE
  obtain ⟨x₀, hx₀K⟩ := hK.nonempty
  have hx₀EH : x₀ ∈ E \ (E \ K) := ⟨hKE hx₀K, fun h ↦ h.2 hx₀K⟩
  let H := E \ K
  let W := span (ZMod 2) (v '' H)
  let π := Submodule.mkQ W
  have hπx₀_ne : π (v x₀) ≠ 0 := fun h0 ↦ by
    have hx₀_cl : x₀ ∈ (vectorMatroid (ZMod 2) v E).closure H := by
      rw [mem_vectorMatroid_closure_iff, inter_eq_self_of_subset_left sdiff_subset]
      exact ⟨hKE hx₀K, (Submodule.Quotient.mk_eq_zero W).mp h0⟩
    rw [hH.isFlat.closure] at hx₀_cl; exact hx₀EH.2 hx₀_cl
  have hcl_ins : (vectorMatroid (ZMod 2) v E).closure (insert x₀ H) = E :=
    hH.closure_insert_eq_ground hx₀EH
  have hπH {e : α} (heH : e ∈ H) : π (v e) = 0 :=
    (Submodule.Quotient.mk_eq_zero W).mpr (subset_span (mem_image_of_mem v heH))
  have hπK {e : α} (heK : e ∈ K) : π (v e) = π (v x₀) := by
    have he_cl : e ∈ (vectorMatroid (ZMod 2) v E).closure (insert x₀ H) := by
      rw [hcl_ins]; exact hKE heK
    rw [mem_vectorMatroid_closure_iff,
      inter_eq_self_of_subset_left (insert_subset (hKE hx₀K) sdiff_subset),
      Set.image_insert_eq, Submodule.mem_span_insert] at he_cl
    obtain ⟨c, u, huW, hve⟩ := he_cl.2
    have hc_ne : c ≠ 0 := by
      rintro rfl; rw [zero_smul, zero_add] at hve
      have he_clH : e ∈ (vectorMatroid (ZMod 2) v E).closure H := by
        rw [mem_vectorMatroid_closure_iff, inter_eq_self_of_subset_left sdiff_subset]
        exact ⟨hKE heK, hve ▸ huW⟩
      rw [hH.isFlat.closure] at he_clH; exact he_clH.2 heK
    have hπu : π u = 0 := (Submodule.Quotient.mk_eq_zero W).mpr huW
    rw [hve, zmod_two_eq_one_of_ne_zero hc_ne, one_smul, map_add, hπu, add_zero]
  have hsum0 : π (∑ x ∈ hCfin.toFinset, v x) = 0 := by
    rw [sum_circuit_eq_zero_of_vectorMatroid_zmod_two hC hCfin, map_zero]
  rw [map_sum, ← Finset.sum_filter_add_sum_filter_not (s := hCfin.toFinset) (p := (· ∈ K))]
    at hsum0
  have hsum_notK : ∑ x ∈ hCfin.toFinset.filter (· ∉ K), π (v x) = 0 :=
    Finset.sum_eq_zero fun x hx ↦
      hπH ⟨hCE (hCfin.mem_toFinset.mp (Finset.mem_filter.mp hx).1), (Finset.mem_filter.mp hx).2⟩
  have hsum_K : ∑ x ∈ hCfin.toFinset.filter (· ∈ K), π (v x) =
      ((C ∩ K).ncard : ZMod 2) • π (v x₀) := by
    have hcongr : ∑ x ∈ hCfin.toFinset.filter (· ∈ K), π (v x) =
        ∑ _x ∈ hCfin.toFinset.filter (· ∈ K), π (v x₀) :=
      Finset.sum_congr rfl fun x hx ↦ hπK (Finset.mem_filter.mp hx).2
    have hcard : (hCfin.toFinset.filter (· ∈ K)).card = (C ∩ K).ncard := by
      rw [ncard_eq_toFinset_card (C ∩ K) (hCfin.subset inter_subset_left)]; congr 1; ext x; simp
    rw [hcongr, Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul (ZMod 2)]
  rw [hsum_notK, add_zero, hsum_K, smul_eq_zero] at hsum0
  exact even_iff_natCast_zmod_two_eq_zero.mpr (hsum0.resolve_right hπx₀_ne)

private lemma fundCocircuit_indicator_eval {M : Matroid α} [M.Finite] {B K' : Set α}
    (hB : M.IsBase B) [Fintype B]
    (heven : ∀ ⦃C K : Set α⦄, M.IsCircuit C → M.IsCocircuit K → Even (C ∩ K).ncard)
    (hK' : M.IsCocircuit K') {e : α} (heE : e ∈ M.E) (v : α → B → ZMod 2)
    (hv : ∀ b : B, v e b = @ite _ (e ∈ M.fundCocircuit b B) (Classical.propDecidable _) 1 0) :
    (∑ b : B, @ite _ ((b : α) ∈ K') (Classical.propDecidable _) (v e b) 0) =
      @ite _ (e ∈ K') (Classical.propDecidable _) 1 0 := by
  classical
  have hEfin : M.E.Finite := M.ground_finite
  simp_rw [hv]
  by_cases heB : e ∈ B
  · have hcongr :
        (∑ b : B,
          if (b : α) ∈ K' then (if e ∈ M.fundCocircuit b B then (1 : ZMod 2) else 0) else 0) =
        ∑ b : B, if b = ⟨e, heB⟩ then (if e ∈ K' then (1 : ZMod 2) else 0) else 0 :=
      Finset.sum_congr rfl fun b _ ↦ by
        have hinter := M.fundCocircuit_inter_eq b.property
        have hmem_iff : e ∈ M.fundCocircuit b B ↔ b = ⟨e, heB⟩ :=
          ⟨fun hem ↦ Subtype.ext (mem_singleton_iff.mp (hinter ▸ ⟨hem, heB⟩)).symm,
            fun h ↦ by subst h; exact M.mem_fundCocircuit _ _⟩
        by_cases hbe : b = ⟨e, heB⟩
        · subst hbe; simp [hmem_iff]
        · simp [hmem_iff, hbe]
    rw [hcongr, Finset.sum_ite_eq']; simp
  · have hCe : M.IsCircuit (M.fundCircuit e B) :=
      hB.indep.fundCircuit_isCircuit (by rwa [hB.closure_eq]) heB
    have he_mem : e ∈ M.fundCircuit e B := M.mem_fundCircuit e B
    have hCe_fin : (M.fundCircuit e B).Finite := hEfin.subset hCe.subset_ground
    have heven_Ce : ((M.fundCircuit e B ∩ K').ncard : ZMod 2) = 0 :=
      even_iff_natCast_zmod_two_eq_zero.mp (heven hCe hK')
    have hrewrite (b : B) :
        (if (b : α) ∈ K' then if e ∈ M.fundCocircuit b B then (1 : ZMod 2) else 0 else 0) =
          if (b : α) ∈ (M.fundCircuit e B \ {e}) ∩ K' then 1 else 0 := by
      simp only [hB.mem_fundCocircuit_iff_mem_fundCircuit]
      have hb_ne_e : (b : α) ≠ e := fun h ↦ heB (h ▸ b.property)
      by_cases hbK : (b : α) ∈ K' <;> by_cases hbC : (b : α) ∈ M.fundCircuit e B <;>
        simp [hbK, hbC, hb_ne_e]
    simp_rw [hrewrite, Finset.sum_boole]
    let T := (M.fundCircuit e B \ {e}) ∩ K'
    have hTB : T ⊆ B := fun z hz ↦ (M.fundCircuit_subset_insert e B hz.1.1).resolve_left hz.1.2
    have hTfin : T.Finite := hEfin.subset (hTB.trans hB.subset_ground)
    have hcard : (Finset.univ.filter fun b : B ↦ (b : α) ∈ T).card = T.ncard := by
      rw [ncard_eq_toFinset_card T hTfin]
      exact Finset.card_bij (fun b _ ↦ (b : α))
        (fun b hb ↦ hTfin.mem_toFinset.mpr (Finset.mem_filter.mp hb).2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun z hz ↦ ⟨⟨z, hTB (hTfin.mem_toFinset.mp hz)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTfin.mem_toFinset.mp hz⟩, rfl⟩)
    rw [hcard]
    by_cases heK' : e ∈ K'
    · have hins_eq : M.fundCircuit e B ∩ K' = insert e T := by
        ext z; simp only [T, mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
        exact ⟨fun ⟨hzC, hzK⟩ ↦ (eq_or_ne z e).imp_right fun hne ↦ ⟨⟨hzC, hne⟩, hzK⟩,
          fun h ↦ h.elim (fun hze ↦ by subst hze; exact ⟨he_mem, heK'⟩)
            fun ⟨⟨hzC, _⟩, hzK⟩ ↦ ⟨hzC, hzK⟩⟩
      rw [hins_eq, ncard_insert_of_notMem (fun (h : e ∈ T) ↦ h.1.2 rfl)
        (hCe_fin.sdiff.subset inter_subset_left), Nat.cast_add, Nat.cast_one] at heven_Ce
      have hval : (T.ncard : ZMod 2) = 1 := eq_neg_of_add_eq_zero_left heven_Ce
      simp [heK', hval]
    · have h_eq : T = M.fundCircuit e B ∩ K' := by
        ext z; simp only [T, mem_inter_iff, mem_sdiff, mem_singleton_iff]
        exact ⟨fun ⟨⟨hzC, _⟩, hzK⟩ ↦ ⟨hzC, hzK⟩,
          fun ⟨hzC, hzK⟩ ↦ ⟨⟨hzC, fun hze ↦ heK' (hze ▸ hzK)⟩, hzK⟩⟩
      simp [heK', h_eq, heven_Ce]

/-- **Circuit–Cocircuit Parity Characterization of Finite Binary Matroids**: a finite matroid `M`
is binary if and only if `|C ∩ K|` is even for every circuit `C` and cocircuit `K` of `M`. -/
theorem isBinary_iff_forall_isCircuit_isCocircuit_even {M : Matroid α} [M.Finite] :
    M.IsBinary ↔ ∀ ⦃C K : Set α⦄, M.IsCircuit C → M.IsCocircuit K → Even (C ∩ K).ncard where
  mp hM _ _ hC hK := hM.even_ncard_inter_of_isCircuit_of_isCocircuit hC hK
  mpr heven := by
    classical
    obtain ⟨B, hB⟩ := M.exists_isBase
    have hEfin : M.E.Finite := M.ground_finite
    let _ : Fintype B := (hEfin.subset hB.subset_ground).fintype
    let v : α → (B → ZMod 2) := fun a ↦
      if a ∈ M.E then fun b : B ↦ if a ∈ M.fundCocircuit b B then 1 else 0 else 0
    rw [isBinary_iff]
    refine IsRepresentableOver.of_vectorMatroid (K := ZMod 2) (v := v)
      (ext_indep rfl fun I hIE ↦ ?_)
    rw [vectorMatroid_indep_iff, and_iff_right hIE]
    constructor
    · intro hI
      rw [linearIndependent_iff']
      intro s g hsum x₀ hx₀s
      by_contra hx₀_ne
      let supp : Finset I := s.filter fun x ↦ g x ≠ 0
      have hx₀_supp : x₀ ∈ supp := Finset.mem_filter.mpr ⟨hx₀s, hx₀_ne⟩
      have hsum_v : ∑ x ∈ supp, v x = 0 := sum_filter_ne_zero_eq_zero hsum
      let S : Set α := (↑) '' (supp : Set I)
      have hSI : S ⊆ I := by rintro _ ⟨x, -, rfl⟩; exact x.property
      obtain ⟨K', hK', hK'S⟩ := (hI.subset hSI).exists_isCocircuit_inter_eq_mem ⟨x₀, hx₀_supp, rfl⟩
      let φ (u : B → ZMod 2) : ZMod 2 := ∑ b : B, if (b : α) ∈ K' then u b else 0
      have hφ_zero : ∑ x ∈ supp, φ (v x) = 0 := by
        have h0 : φ (∑ x ∈ supp, v x) = 0 := by simp [hsum_v, φ]
        rw [← h0]; simp only [φ, Finset.sum_apply]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ ↦ by by_cases hbK' : (b : α) ∈ K' <;> simp [hbK']
      have hφ_sum_one : ∑ x ∈ supp, φ (v x) = 1 := by
        have hcongr : ∑ x ∈ supp, φ (v x) =
            ∑ x ∈ supp, if x = x₀ then (1 : ZMod 2) else 0 :=
          Finset.sum_congr rfl fun x hx ↦ by
            have hvx : φ (v x) = if (x : α) ∈ K' then 1 else 0 :=
              fundCocircuit_indicator_eval hB heven hK'
                  (hIE x.property) v fun b ↦ by simp [v, hIE x.property]
            have hiff : (x : α) ∈ K' ↔ x = x₀ :=
              ⟨fun hxK' ↦ Subtype.ext (mem_singleton_iff.mp (hK'S ▸ ⟨hxK', ⟨x, hx, rfl⟩⟩)),
                fun h ↦ h ▸ (hK'S.symm.subset rfl).1⟩
            rw [hvx]; simp [hiff]
        rw [hcongr, Finset.sum_ite_eq']; simp [hx₀_supp]
      exact one_ne_zero (hφ_sum_one.symm.trans hφ_zero)
    · intro hli
      by_contra hnotI
      obtain ⟨C, hCI, hC⟩ := (dep_iff.mpr ⟨hnotI, hIE⟩).exists_isCircuit_subset
      have hCfin : C.Finite := hEfin.subset hC.subset_ground
      let _ : Fintype I := (hEfin.subset hIE).fintype
      let sC : Finset I := Finset.univ.filter fun x : I ↦ (x : α) ∈ C
      obtain ⟨e₀, he₀C⟩ := hC.nonempty
      have hsum0 : ∑ x ∈ sC, (1 : ZMod 2) • v x = 0 := by
        ext b; simp only [Finset.sum_apply, Pi.zero_apply, one_smul]
        have hsum_eq : ∑ x ∈ sC, v x b =
            ∑ a ∈ hCfin.toFinset, if a ∈ M.fundCocircuit b B then (1 : ZMod 2) else 0 :=
          Finset.sum_bij (fun (x : I) _ ↦ (x : α))
            (fun x hx ↦ hCfin.mem_toFinset.mpr (Finset.mem_filter.mp hx).2)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun a ha ↦ ⟨⟨a, hCI (hCfin.mem_toFinset.mp ha)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCfin.mem_toFinset.mp ha⟩, rfl⟩)
            (fun x _ ↦ by simp [v, hIE x.property])
        rw [hsum_eq, Finset.sum_boole]
        have hcard : (hCfin.toFinset.filter (· ∈ M.fundCocircuit b B)).card =
            (C ∩ M.fundCocircuit b B).ncard := by
          rw [ncard_eq_toFinset_card _ (hCfin.subset inter_subset_left)]; congr 1; ext a; simp
        rw [hcard]
        exact even_iff_natCast_zmod_two_eq_zero.mp
          (heven hC (M.fundCocircuit_isCocircuit b.property hB))
      exact one_ne_zero (linearIndependent_iff'.mp hli sC (fun _ ↦ 1) hsum0
        ⟨e₀, hCI he₀C⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀C⟩))

/-- **Tutte's Excluded-Minor Obstruction (Base Case)**: the uniform matroid `unif 2 4` ($U_{2,4}$)
is not binary. -/
theorem not_isBinary_unif_two_four : ¬ (unif 2 4).IsBinary := by
  intro hbin
  let s₂ : Set (Fin 4) := {(2 : Fin 4)}
  let s₁₂ : Set (Fin 4) := insert (1 : Fin 4) s₂
  let C : Set (Fin 4) := insert (0 : Fin 4) s₁₂
  have h012 : (0 : Fin 4) ∉ s₁₂ := by decide
  have h12 : (1 : Fin 4) ∉ s₂ := by decide
  have hencard : C.encard = 3 := by
    rw [encard_insert_of_notMem h012, encard_insert_of_notMem h12, encard_singleton]; norm_num
  have hC : (unif 2 4).IsCircuit C := unif_isCircuit_iff.mpr hencard
  have hK : (unif 2 4).IsCocircuit C := by
    rw [isCocircuit_def, unif_dual_eq (by omega)]; exact unif_isCircuit_iff.mpr hencard
  have heven : Even (C ∩ C).ncard := hbin.even_ncard_inter_of_isCircuit_of_isCocircuit hC hK
  rw [inter_self, ncard_def, hencard] at heven
  obtain ⟨k, hk⟩ := heven; change 3 = k + k at hk; omega

/-- No matroid admitting a minor isomorphic to `unif 2 4` ($U_{2,4}$) is binary. -/
theorem not_isBinary_of_unif_two_four_minor {M N : Matroid α} (hNM : N ≤m M)
    (hiso : (unif 2 4).IsIso N) : ¬ M.IsBinary :=
  fun hM ↦ not_isBinary_unif_two_four (hiso.isBinary_iff.mpr (hM.minor hNM))

private def unifTwoFourVec {K : Type*} [Zero K] [One K] (a : K) : Fin 4 → Fin 2 → K
  | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 | 2, _ => 1 | 3, 0 => 1 | 3, 1 => a

/-- Over any division ring `K` containing an element `a` distinct from `0` and `1`, the four-point
line `unif 2 4` ($U_{2,4}$) is linearly representable over `K`. -/
theorem isRepresentableOver_unif_two_four_of_exists_ne {K : Type*} [DivisionRing K]
    {a : K} (ha0 : a ≠ 0) (ha1 : a ≠ 1) : (unif 2 4).IsRepresentableOver K := by
  let v : Fin 4 → Fin 2 → K := unifTwoFourVec a
  refine IsRepresentableOver.of_vectorMatroid (v := v) (ext_indep rfl fun I _ ↦ ?_)
  rw [unif_ground, unif_indep_iff, vectorMatroid_indep_iff, and_iff_right (subset_univ I)]
  have hv_ne (i : Fin 4) : v i ≠ 0 := by
    fin_cases i <;> intro h0 <;>
      [exact one_ne_zero (congr_fun h0 0); exact one_ne_zero (congr_fun h0 1);
       exact one_ne_zero (congr_fun h0 0); exact one_ne_zero (congr_fun h0 0)]
  constructor
  · intro hle
    rcases le_or_gt I.encard 1 with h1 | h2
    · rcases encard_le_one_iff_eq.mp h1 with rfl | ⟨i, rfl⟩
      · exact linearIndependent_empty_type
      · exact LinearIndepOn.singleton (hv_ne i)
    · obtain ⟨i, j, hij, rfl⟩ := encard_eq_two.mp (le_antisymm hle (Order.add_one_le_of_lt h2))
      change LinearIndepOn K v {i, j}
      rw [linearIndepOn_insert (mem_singleton_iff.not.mpr hij)]
      refine ⟨LinearIndepOn.singleton (hv_ne j), ?_⟩
      rw [image_singleton, mem_span_singleton]
      rintro ⟨c, hc⟩
      have h0 : c * v j 0 = v i 0 := congr_fun hc 0
      have h1 : c * v j 1 = v i 1 := congr_fun hc 1
      fin_cases j <;> fin_cases i <;> simp_all [v, unifTwoFourVec]
  · intro hli
    let _ : Fintype I := Set.Finite.fintype (Set.toFinite I)
    have hcard : Fintype.card I ≤ 2 := by
      simpa [Module.finrank_fin_fun] using hli.fintype_card_le_finrank
    rw [← (Set.toFinite I).cast_ncard_eq, ncard_eq_toFinset_card' I, toFinset_card]
    exact Nat.cast_le.mpr hcard

/-- Over any division ring `K` with `3 ≤ ENat.card K` (covering all infinite division rings and all
finite fields of order at least `3`), `unif 2 4` is linearly representable over `K`. -/
theorem isRepresentableOver_unif_two_four_of_three_le_card {K : Type*} [DivisionRing K]
    (hK : 3 ≤ ENat.card K) : (unif 2 4).IsRepresentableOver K := by
  have hnot_sub : ¬ (univ : Set K) ⊆ ({0, 1} : Set K) := fun hsub ↦ by
    have hle2 : (univ : Set K).encard ≤ 2 :=
      (encard_mono hsub).trans ((encard_insert_le {1} 0).trans (by simp [one_add_one_eq_two]))
    rw [encard_univ] at hle2; exact absurd (hK.trans hle2) (by norm_num)
  obtain ⟨a, -, ha⟩ := not_subset.mp hnot_sub
  rw [mem_insert_iff, mem_singleton_iff, not_or] at ha
  exact isRepresentableOver_unif_two_four_of_exists_ne ha.1 ha.2

/-- The four-point line `unif 2 4` ($U_{2,4}$) is ternary (representable over `ZMod 3`). -/
theorem isRepresentableOver_unif_two_four_zmod_three :
    (unif 2 4).IsRepresentableOver (ZMod 3) :=
  isRepresentableOver_unif_two_four_of_exists_ne (a := (2 : ZMod 3)) (by decide) (by decide)

/-- The four-point line `unif 2 4` ($U_{2,4}$) is representable over `ℚ`. -/
theorem isRepresentableOver_unif_two_four_rat : (unif 2 4).IsRepresentableOver ℚ :=
  isRepresentableOver_unif_two_four_of_exists_ne (a := (2 : ℚ)) (by norm_num) (by norm_num)

/-- Non-vacuity witness: on any nontrivial carrier `α`, there exists a nonempty loopless binary
matroid. -/
theorem exists_nonempty_isBinary [Nontrivial α] :
    ∃ M : Matroid α, M.Nonempty ∧ M.Loopless ∧ M.IsBinary := by
  obtain ⟨a, b, _⟩ := exists_pair_ne α
  exact ⟨freeOn {a, b}, ⟨⟨a, mem_insert a _⟩⟩, inferInstance, isBinary_freeOn {a, b}⟩

/-- Separation witness on `Fin 4`: there exists a finite matroid (`unif 2 4`) that is representable
over `ZMod 3` and `ℚ` yet is not binary. -/
theorem exists_isRepresentableOver_and_not_isBinary :
    ∃ M : Matroid (Fin 4),
      M.IsRepresentableOver (ZMod 3) ∧ M.IsRepresentableOver ℚ ∧ ¬ M.IsBinary :=
  ⟨unif 2 4, isRepresentableOver_unif_two_four_zmod_three,
    isRepresentableOver_unif_two_four_rat, not_isBinary_unif_two_four⟩

/-- Combined positive and negative witness for `Matroid.IsRepresentableOver`: on `Fin 4` over
`ZMod 2`, there exist matroids (`freeOn univ` and `unif 2 4`) sharing a nontrivial ground set such
that the first is representable over `ZMod 2` while the second is not. -/
theorem exists_nontrivial_isRepresentableOver_and_not_isRepresentableOver :
    ∃ (M₁ M₂ : Matroid (Fin 4)),
      M₁.E.Nontrivial ∧ M₁.E = M₂.E ∧
        M₁.IsRepresentableOver (ZMod 2) ∧ ¬ M₂.IsRepresentableOver (ZMod 2) :=
  ⟨freeOn univ, unif 2 4, ⟨0, mem_univ 0, 1, mem_univ 1, by decide⟩, rfl,
    isRepresentableOver_freeOn (ZMod 2) univ, not_isBinary_unif_two_four⟩

end Binary

end Matroid
