/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Polymatroid.MatroidMinor
public import Mathlib.LinearAlgebra.Projectivization.Independence

import PaperLib.Combinatorics.Matroid.Connectivity
import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Ring.Shrink
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Projective Plane Matroids, Characteristic Uniqueness, and Rota's Conjecture

Linear representability permanence under direct sums and division-ring homomorphisms, the
projective plane matroid $\mathrm{PG}(2, K)$ (`Matroid.projPlaneMatroid`) over any division ring
`K`, characteristic uniqueness for prime projective planes $\mathrm{PG}(2, p)$ over arbitrary
division rings via an additive von Staudt coordinate proof, universal non-representability of
$\mathrm{PG}(2, p) \oplus \mathrm{PG}(2, q)$ ($p \neq q$), and the canonical (Lean with standard
axioms) `Prop`
formulation of Rota's conjecture (`Matroid.RotaExcludedMinorConjectureFor`,
`Matroid.RotaExcludedMinorConjecture`) with its unconditional binary base case.

## Main declarations

- **Permanence**: `isRepresentableOver_disjointSum_iff`, `isRepresentableOver_sum_iff`,
  `IsRepresentableOver.sum`, `IsRepresentableOver.of_divisionRingHom`,
  `IsRepresentableOver.of_zmod_charP`, `isMinorClosedClass_isRepresentableOver`,
  `isDualClosedClass_isRepresentableOver`.
- **Projective plane $\mathrm{PG}(2, K)$**: `projPlaneMatroid`, `projPlaneMatroid_indep_iff`,
  `projPlaneMatroid_indep_iff_independent`, `projPlaneMatroid_eq_vectorMatroid_of_units_smul`,
  `projPlaneMatroid_eq_vectorMatroid_of_mk`, `projPlaneMatroid_rk_eq_finrank`,
  `projPlaneMatroid_rank_eq_three`, `instSimpleProjPlaneMatroid`, `projPlaneMatroid_ncard_ground`,
  `fanoMatroidIsoProjPlane`.
- **Characteristic uniqueness**: `charP_of_isRepresentableOver_projPlaneMatroid`,
  `isRepresentableOver_projPlaneMatroid_iff_charP`,
  `isRepresentableOver_projPlaneMatroid_iff_ringChar`,
  `not_both_isRepresentableOver_projPlaneMatroid`, `not_isRepresentableOver_sum_projPlaneMatroid`,
  `not_isRepresentableOver_disjointSum_of_isIso_projPlaneMatroid`.
- **Rota's conjecture**: `RotaExcludedMinorConjectureFor`, `RotaExcludedMinorConjecture`,
  `RotaExcludedMinorConjecture.for_field`, `rotaExcludedMinorConjectureFor_iff_forall_finite`,
  `rotaExcludedMinorConjectureFor_iff_bddAbove_ncard`,
  `rotaExcludedMinorConjectureFor_iff_exists_finset_hasIsoMinor`,
  `rotaExcludedMinorConjectureFor_zmod_two`.
-/

@[expose] public section

open Set Function Submodule
open scoped LinearAlgebra.Projectivization

namespace Matroid

/-! ### 1. Direct Sums and Division-Ring Homomorphism Permanence -/

section RepPermanence

variable {α β : Type*}

/-- `M.disjointSum N h` is linearly representable over `K` iff both `M` and `N` are. -/
@[simp]
theorem isRepresentableOver_disjointSum_iff {K : Type*} [DivisionRing K]
    {M N : Matroid α} (h : Disjoint M.E N.E) :
    (M.disjointSum N h).IsRepresentableOver K ↔
      M.IsRepresentableOver K ∧ N.IsRepresentableOver K where
  mp hsum :=
    ⟨disjointSum_restrict_left M N h ▸
        hsum.restrict (disjointSum_ground_eq.symm ▸ subset_union_left),
      disjointSum_restrict_right M N h ▸
        hsum.restrict (disjointSum_ground_eq.symm ▸ subset_union_right)⟩
  mpr hMN := hMN.1.disjointSum h hMN.2

private noncomputable def isoMapEmbedding (M : Matroid α) (f : α ↪ β) :
    M.Iso (M.mapEmbedding f) := by
  let e : M.E ≃ (M.mapEmbedding f).E :=
    (Equiv.Set.image f M.E f.injective).trans
      (Equiv.subtypeEquivRight fun _ ↦ by rw [mapEmbedding_ground_eq])
  refine Iso.ofForallIndep e fun I ↦ ?_
  have himg : Subtype.val '' (e '' I) = f '' (Subtype.val '' I) := by
    ext y; simp only [mem_image, e, Equiv.trans_apply, Equiv.Set.image_apply,
      Equiv.subtypeEquivRight_apply]
    exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.val, ⟨x, hx, rfl⟩, rfl⟩,
      by rintro ⟨a, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩
  rw [mapEmbedding_indep_iff, himg, preimage_image_eq _ f.injective,
    and_iff_left (image_subset_range _ _)]

/-- `M.sum N` on `α ⊕ β` is linearly representable over `K` iff both summands are. -/
@[simp]
theorem isRepresentableOver_sum_iff {K : Type*} [DivisionRing K]
    {M : Matroid α} {N : Matroid β} :
    (M.sum N).IsRepresentableOver K ↔ M.IsRepresentableOver K ∧ N.IsRepresentableOver K := by
  let inlE : α ↪ α ⊕ β := Function.Embedding.inl
  let inrE : β ↪ α ⊕ β := Function.Embedding.inr
  let M' := M.mapEmbedding inlE
  let N' := N.mapEmbedding inrE
  have hdisj : Disjoint M'.E N'.E := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    rcases h₁ with ⟨_, _, rfl⟩; rcases h₂ with ⟨_, _, h⟩; cases h
  have hsum : M.sum N = M'.disjointSum N' hdisj := by
    refine ext_indep (by simp [M', N', inlE, inrE]) fun I hI ↦ ?_
    rw [sum_ground] at hI
    have hL : I ∩ M'.E = inlE '' (Sum.inl ⁻¹' I) := Set.ext fun x ↦ match x with
      | .inl _ => by
        simpa [M', inlE] using fun ha ↦ match hI ha with
          | .inl ⟨_, ha₀, he⟩ => Sum.inl.inj he ▸ ha₀
          | .inr ⟨_, _, he⟩ => nomatch he
      | .inr _ => by simp [M', inlE]
    have hR : I ∩ N'.E = inrE '' (Sum.inr ⁻¹' I) := Set.ext fun x ↦ match x with
      | .inl _ => by simp [N', inrE]
      | .inr _ => by
        simpa [N', inrE] using fun hb ↦ match hI hb with
          | .inl ⟨_, _, he⟩ => nomatch he
          | .inr ⟨_, hb₀, he⟩ => Sum.inr.inj he ▸ hb₀
    have hsub : I ⊆ M'.E ∪ N'.E := by simpa [M', N', inlE, inrE] using hI
    rw [sum_indep_iff, disjointSum_indep_iff, and_iff_left hsub, hL, hR,
      mapEmbedding_indep_iff, mapEmbedding_indep_iff,
      preimage_image_eq _ inlE.injective, preimage_image_eq _ inrE.injective,
      and_iff_left (image_subset_range _ _), and_iff_left (image_subset_range _ _)]
  rw [hsum, isRepresentableOver_disjointSum_iff,
    ← (isoMapEmbedding M inlE).isRepresentableOver_iff,
    ← (isoMapEmbedding N inrE).isRepresentableOver_iff]

/-- The direct sum `M.sum N` on `α ⊕ β` of two `K`-representable matroids is `K`-representable. -/
theorem IsRepresentableOver.sum {K : Type*} [DivisionRing K] {M : Matroid α} {N : Matroid β}
    (hM : M.IsRepresentableOver K) (hN : N.IsRepresentableOver K) :
    (M.sum N).IsRepresentableOver K :=
  isRepresentableOver_sum_iff.mpr ⟨hM, hN⟩

@[instance_reducible]
private def rightMulOppositeModule {K L : Type*} [DivisionRing K] [DivisionRing L]
    (σ : K →+* L) : Module Kᵐᵒᵖ L where
  smul c y := y * σ (MulOpposite.unop c)
  one_smul y := by change y * σ 1 = y; simp
  mul_smul c₁ c₂ y := by
    change y * σ (MulOpposite.unop (c₁ * c₂)) =
      (y * σ (MulOpposite.unop c₂)) * σ (MulOpposite.unop c₁)
    rw [MulOpposite.unop_mul, map_mul, mul_assoc]
  smul_zero _ := by change (0 : L) * _ = 0; simp
  smul_add _ _ _ := add_mul _ _ _
  add_smul c₁ c₂ y := by
    change y * σ (MulOpposite.unop c₁ + MulOpposite.unop c₂) =
      y * σ (MulOpposite.unop c₁) + y * σ (MulOpposite.unop c₂)
    rw [map_add, mul_add]
  zero_smul y := by change y * σ 0 = 0; simp

/-- Pushing a linear representation forward along any ring homomorphism `σ : K →+* L` between
arbitrary division rings preserves linear representability (no commutativity assumed). -/
theorem IsRepresentableOver.of_divisionRingHom {K L : Type*} [DivisionRing K] [DivisionRing L]
    {M : Matroid α} (σ : K →+* L) (hM : M.IsRepresentableOver K) : M.IsRepresentableOver L := by
  classical
  obtain ⟨v, hMv⟩ := hM
  let w : α → (M.E →₀ L) := fun a ↦ (v a).mapRange σ σ.map_zero
  refine IsRepresentableOver.of_vectorMatroid (v := w) (hMv.trans (ext_indep rfl fun I hIE ↦ ?_))
  rw [vectorMatroid_ground] at hIE
  rw [vectorMatroid_indep_iff, vectorMatroid_indep_iff, and_iff_right hIE, and_iff_right hIE]
  refine ⟨fun hli ↦ ?_, fun hli ↦ linearIndependent_iff'.mpr fun s c hsum x₀ hx₀ ↦ ?_⟩
  · let _ : Module Kᵐᵒᵖ L := rightMulOppositeModule σ
    let b := Module.Basis.ofVectorSpace Kᵐᵒᵖ L
    refine linearIndependent_iff'.mpr fun s c hsum x₀ hx₀ ↦ ?_
    let T := s.biUnion fun x ↦ (b.repr (c x)).support
    have hc_exp (x : I) (hx : x ∈ s) :
        c x = ∑ t ∈ T, b t * σ (MulOpposite.unop (b.repr (c x) t)) := by
      conv_lhs => rw [← b.linearCombination_repr (c x)]
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      exact Finset.sum_subset (Finset.subset_biUnion_of_mem (fun y : I ↦ (b.repr (c y)).support) hx)
        fun t _ ht ↦ by rw [Finsupp.notMem_support_iff.mp ht]; exact zero_smul _ _
    have hzero (t) (ht : t ∈ T) : ∀ x ∈ s, MulOpposite.unop (b.repr (c x) t) = 0 := by
      refine linearIndependent_iff'.mp hli s (fun x ↦ MulOpposite.unop (b.repr (c x) t)) ?_
      ext r; have hr := Finsupp.ext_iff.mp hsum r
      simp only [sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        FunLike.coe_zero, Pi.zero_apply, w, Finsupp.mapRange_apply] at hr
      have hcomb : ∑ t' ∈ T, (MulOpposite.op
          (∑ x ∈ s, MulOpposite.unop (b.repr (c x) t') * v x.val r)) • b t' = 0 := calc
        _ = ∑ t' ∈ T, b t' * σ (∑ x ∈ s, MulOpposite.unop (b.repr (c x) t') * v x.val r) := rfl
        _ = ∑ t' ∈ T, ∑ x ∈ s, b t' * σ (MulOpposite.unop (b.repr (c x) t')) * σ (v x.val r) :=
            Finset.sum_congr rfl fun _ _ ↦ by
              rw [map_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul, mul_assoc]
        _ = ∑ x ∈ s, ∑ t' ∈ T, b t' * σ (MulOpposite.unop (b.repr (c x) t')) * σ (v x.val r) :=
            Finset.sum_comm
        _ = ∑ x ∈ s, (∑ t' ∈ T, b t' * σ (MulOpposite.unop (b.repr (c x) t'))) * σ (v x.val r) :=
            Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm
        _ = ∑ x ∈ s, c x * σ (v x.val r) := Finset.sum_congr rfl fun x hx ↦ by rw [← hc_exp x hx]
        _ = 0 := hr
      simpa [sum_apply] using congr_arg MulOpposite.unop
        (linearIndependent_iff'.mp b.linearIndependent T _ hcomb t ht)
    rw [hc_exp x₀ hx₀]
    exact Finset.sum_eq_zero fun t ht ↦ by rw [hzero t ht x₀ hx₀, map_zero, mul_zero]
  · have hsum' : ∑ x ∈ s, σ (c x) • w x.val = 0 := by
      ext r; have hr := congr_arg σ (Finsupp.ext_iff.mp hsum r)
      simp only [sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        FunLike.coe_zero, Pi.zero_apply, map_sum, map_mul, map_zero] at hr
      simpa [w, sum_apply, Finsupp.mapRange_apply] using hr
    exact σ.injective (by
      rw [map_zero]; exact linearIndependent_iff'.mp hli s (fun x ↦ σ (c x)) hsum' x₀ hx₀)

/-- Any matroid representable over `ZMod p` (prime `p`) is representable over every division ring
`L` of characteristic `p`. -/
theorem IsRepresentableOver.of_zmod_charP {p : ℕ} [Fact p.Prime] {L : Type*} [DivisionRing L]
    [CharP L p] {M : Matroid α} (hM : M.IsRepresentableOver (ZMod p)) : M.IsRepresentableOver L :=
  hM.of_divisionRingHom (ZMod.castHom dvd_rfl L)

universe u

/-- For any division ring `K`, `K`-representable matroids form a minor-closed class. -/
theorem isMinorClosedClass_isRepresentableOver (K : Type*) [DivisionRing K] :
    IsMinorClosedClass (fun {γ : Type u} (M : Matroid γ) ↦ M.IsRepresentableOver K) :=
  fun hMN hM ↦ hM.of_hasIsoMinor hMN

/-- For any field `K`, `K`-representable matroids form a dual-closed class on finite matroids. -/
theorem isDualClosedClass_isRepresentableOver (K : Type*) [Field K] :
    IsDualClosedClass (fun {γ : Type u} (M : Matroid γ) ↦ M.IsRepresentableOver K) :=
  fun _ hM ↦ hM.dual

end RepPermanence

/-! ### 2. The Projective Plane Matroid `PG(2, K)` -/

section ProjectivePlane

variable (K : Type*) [DivisionRing K]

/-- The projective plane matroid $\mathrm{PG}(2, K)$ over a division ring `K`: the vector matroid
on `ℙ K (Fin 3 → K)` determined by the canonical representative map `Projectivization.rep`. -/
noncomputable def projPlaneMatroid : Matroid (ℙ K (Fin 3 → K)) :=
  vectorMatroid K Projectivization.rep Set.univ

/-- Definitional expansion of `Matroid.projPlaneMatroid`. -/
theorem projPlaneMatroid_def :
    projPlaneMatroid K = vectorMatroid K Projectivization.rep Set.univ := rfl

/-- The ground set of `projPlaneMatroid K` is `Set.univ`. -/
@[simp, grind =]
theorem projPlaneMatroid_ground : (projPlaneMatroid K).E = Set.univ := rfl

/-- The projective plane matroid `projPlaneMatroid K` is finitary. -/
instance instFinitaryProjPlaneMatroid : (projPlaneMatroid K).Finitary := by
  rw [projPlaneMatroid_def]; infer_instance

/-- Every projective plane matroid `projPlaneMatroid K` is linearly representable over `K`. -/
theorem projPlaneMatroid_isRepresentableOver : (projPlaneMatroid K).IsRepresentableOver K :=
  vectorMatroid_isRepresentableOver K Projectivization.rep Set.univ

variable {K}

/-- A subset `I` of `ℙ K (Fin 3 → K)` is independent in `projPlaneMatroid K` iff its
representative vectors are `K`-linearly independent. -/
@[simp, grind =]
theorem projPlaneMatroid_indep_iff {I : Set (ℙ K (Fin 3 → K))} :
    (projPlaneMatroid K).Indep I ↔ LinearIndependent K (fun x : I ↦ x.val.rep) := by
  rw [projPlaneMatroid_def, vectorMatroid_indep_iff, and_iff_right (subset_univ I)]

/-- Independence in `projPlaneMatroid K` coincides with `Projectivization.Independent`. -/
theorem projPlaneMatroid_indep_iff_independent {I : Set (ℙ K (Fin 3 → K))} :
    (projPlaneMatroid K).Indep I ↔
      Projectivization.Independent (fun x : I ↦ (x : ℙ K (Fin 3 → K))) := by
  rw [projPlaneMatroid_indep_iff, Projectivization.independent_iff]; rfl

/-- Rescaling `Projectivization.rep` point-by-point by units leaves `projPlaneMatroid K` equal. -/
theorem projPlaneMatroid_eq_vectorMatroid_of_units_smul
    {f : ℙ K (Fin 3 → K) → (Fin 3 → K)} (hf : ∀ x, ∃ c : Kˣ, c • f x = x.rep) :
    vectorMatroid K f Set.univ = projPlaneMatroid K := by
  choose c hc using hf
  refine ext_indep rfl fun I _ ↦ ?_
  rw [vectorMatroid_indep_iff, and_iff_right (subset_univ I), projPlaneMatroid_indep_iff,
    show (fun x : I ↦ x.val.rep) =
        fun x : I ↦ c x.val • f x.val from funext fun x ↦ (hc x.val).symm]
  exact ⟨fun h ↦ h.units_smul (fun x : I ↦ c x.val), fun h ↦ by
    convert h.units_smul (fun x : I ↦ (c x.val)⁻¹) using 1; ext x; simp⟩

/-- Any section `f` with `mk K (f x) (hne x) = x` defines the same matroid `projPlaneMatroid K`. -/
theorem projPlaneMatroid_eq_vectorMatroid_of_mk
    {f : ℙ K (Fin 3 → K) → (Fin 3 → K)} (hne : ∀ x, f x ≠ 0)
    (hmk : ∀ x, Projectivization.mk K (f x) (hne x) = x) :
    vectorMatroid K f Set.univ = projPlaneMatroid K :=
  projPlaneMatroid_eq_vectorMatroid_of_units_smul fun x ↦ by
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K (f x) (hne x)
    exact ⟨c, hc.trans (by rw [hmk x])⟩

/-- Closure membership in `projPlaneMatroid K` is `K`-linear span membership of representatives. -/
@[simp, grind =]
theorem mem_projPlaneMatroid_closure_iff {X : Set (ℙ K (Fin 3 → K))} {e : ℙ K (Fin 3 → K)} :
    e ∈ (projPlaneMatroid K).closure X ↔ e.rep ∈ span K (Projectivization.rep '' X) := by
  rw [projPlaneMatroid_def, mem_vectorMatroid_closure_iff, inter_univ, and_iff_right (mem_univ e)]

/-- Explicit linear-span formula for the closure operator of `projPlaneMatroid K`. -/
theorem projPlaneMatroid_closure_eq (X : Set (ℙ K (Fin 3 → K))) :
    (projPlaneMatroid K).closure X = {e | e.rep ∈ span K (Projectivization.rep '' X)} :=
  Set.ext fun _ ↦ mem_projPlaneMatroid_closure_iff

variable (K)

private lemma span_rep_univ_eq_top :
    span K (Projectivization.rep '' (Set.univ : Set (ℙ K (Fin 3 → K)))) = ⊤ :=
  eq_top_iff.mpr fun v _ ↦ by
    by_cases hv : v = 0
    · subst hv; exact zero_mem _
    · obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
      rw [show v = (c⁻¹ : Kˣ) • (Projectivization.mk K v hv).rep by rw [← hc, inv_smul_smul]]
      exact Submodule.smul_mem _ (c⁻¹ : Kˣ).val (subset_span ⟨_, mem_univ _, rfl⟩)

/-- Every projective plane matroid has finite rank. -/
instance instRankFiniteProjPlaneMatroid : (projPlaneMatroid K).RankFinite := by
  rw [projPlaneMatroid_def]; infer_instance

/-- Subset rank in `projPlaneMatroid K` equals `Module.finrank` of the representative span. -/
theorem projPlaneMatroid_rk_eq_finrank (X : Set (ℙ K (Fin 3 → K))) :
    (projPlaneMatroid K).rk X = Module.finrank K ↥(span K (Projectivization.rep '' X)) := by
  have h := vectorMatroid_rk_eq_finrank K Projectivization.rep Set.univ X
  rw [inter_univ] at h; exact h

/-- The projective plane matroid `projPlaneMatroid K` has natural-number rank `3`. -/
@[simp, grind =]
theorem projPlaneMatroid_rank_eq_three : (projPlaneMatroid K).rank = 3 := by
  rw [← rk_ground, projPlaneMatroid_ground, projPlaneMatroid_rk_eq_finrank,
    span_rep_univ_eq_top K, finrank_top, Module.finrank_fin_fun]

/-- The projective plane matroid `projPlaneMatroid K` has extended rank `3`. -/
@[simp, grind =]
theorem projPlaneMatroid_eRank_eq_three : (projPlaneMatroid K).eRank = 3 := by
  rw [← cast_rank_eq, projPlaneMatroid_rank_eq_three]; rfl

/-- Every projective plane matroid `projPlaneMatroid K` is simple. -/
instance instSimpleProjPlaneMatroid : (projPlaneMatroid K).Simple := by
  refine simple_iff_loopless_and_forall_pair_indep.mpr ⟨?_, fun e f _ _ ↦ ?_⟩
  · rw [loopless_iff_forall_isNonloop]
    exact fun e _ ↦ indep_singleton.mp
      (projPlaneMatroid_indep_iff.mpr (LinearIndepOn.singleton e.rep_ne_zero))
  · by_cases hef : e = f
    · subst hef; rw [pair_eq_singleton, projPlaneMatroid_indep_iff]
      exact LinearIndepOn.singleton e.rep_ne_zero
    · rw [projPlaneMatroid_indep_iff]
      change LinearIndepOn K Projectivization.rep {e, f}
      rw [linearIndepOn_insert (mem_singleton_iff.not.mpr hef)]
      refine ⟨LinearIndepOn.singleton f.rep_ne_zero, fun hmem ↦ hef ?_⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (image_singleton ▸ hmem)
      simpa only [Projectivization.mk_rep] using
        (Projectivization.mk_eq_mk_iff' K e.rep f.rep e.rep_ne_zero f.rep_ne_zero).mpr ⟨c, hc⟩

/-- Over any finite division ring `K`, `projPlaneMatroid K` is a finite matroid. -/
instance instFiniteProjPlaneMatroid [Finite K] : (projPlaneMatroid K).Finite := ⟨Set.toFinite _⟩

/-- Over any finite division ring `K`, `projPlaneMatroid K` has `q^2 + q + 1` points. -/
theorem projPlaneMatroid_ncard_ground [Finite K] :
    (projPlaneMatroid K).E.ncard = Nat.card K ^ 2 + Nat.card K + 1 := by
  rw [projPlaneMatroid_ground, ncard_univ]
  have hcard := Projectivization.card K (Fin 3 → K)
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have hmul : (Nat.card K ^ 2 + Nat.card K + 1) * (Nat.card K - 1) = Nat.card K ^ 3 - 1 := by
    zify [Nat.one_le_of_lt hq, show 1 ≤ Nat.card K ^ 3 from Nat.one_le_pow 3 _ (by omega)]; ring
  rw [show Nat.card (Fin 3 → K) = Nat.card K ^ 3 by simp [Nat.card_fun], ← hmul] at hcard
  exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hq) hcard.symm

/-- `Fintype.card` version of `projPlaneMatroid_ncard_ground`. -/
theorem projPlaneMatroid_fintype_card_ground [Fintype K] :
    (projPlaneMatroid K).E.ncard = Fintype.card K ^ 2 + Fintype.card K + 1 := by
  rw [projPlaneMatroid_ncard_ground, Nat.card_eq_fintype_card]

/-- Explicit matroid isomorphism between `fanoMatroid` and `projPlaneMatroid (ZMod 2)`. -/
noncomputable def fanoMatroidIsoProjPlane : fanoMatroid.Iso (projPlaneMatroid (ZMod 2)) := by
  have hne : ∀ i : Fin 7, fanoVec i ≠ 0 := fun i h0 ↦
    let ⟨j, hj⟩ := (by decide : ∀ x : Fin 7, ∃ j : Fin 3, fanoVec x j ≠ 0) i
    hj (congr_fun h0 j)
  have hinj_v : Injective fanoVec := fun a b hab ↦
    (by decide : ∀ x y : Fin 7, (∀ j : Fin 3, fanoVec x j = fanoVec y j) → x = y) a b
      (congr_fun hab)
  have hunit : ∀ c : (ZMod 2)ˣ, c = 1 := fun c ↦ Units.ext <|
    ((by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) c.val).resolve_left c.ne_zero
  let f : Fin 7 → ℙ (ZMod 2) (Fin 3 → ZMod 2) := fun i ↦ Projectivization.mk _ (fanoVec i) (hne i)
  have hf_bij : Bijective f := ⟨fun i j hij ↦ by
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff (ZMod 2) _ _ _ _).mp hij
      rw [hunit c, one_smul] at hc; exact hinj_v hc.symm,
    fun p ↦ by
      have hall : ∀ (a b c : ZMod 2), (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
          ∃ i : Fin 7, fanoVec i 0 = a ∧ fanoVec i 1 = b ∧ fanoVec i 2 = c := by decide
      have hnz : p.rep 0 ≠ 0 ∨ p.rep 1 ≠ 0 ∨ p.rep 2 ≠ 0 := by
        by_contra h; push Not at h
        exact p.rep_ne_zero (funext fun j ↦ by fin_cases j <;> simp [h])
      obtain ⟨i, h0, h1, h2⟩ := hall (p.rep 0) (p.rep 1) (p.rep 2) hnz
      have hi : fanoVec i = p.rep := funext fun j ↦ by fin_cases j <;> assumption
      refine ⟨i, ?_⟩; rw [← p.mk_rep]
      exact (Projectivization.mk_eq_mk_iff (ZMod 2) _ _ _ _).mpr ⟨1, by simp [hi]⟩⟩
  let eFin : Fin 7 ≃ ℙ (ZMod 2) (Fin 3 → ZMod 2) := Equiv.ofBijective f hf_bij
  have hrep_eq (i : Fin 7) : (eFin i).rep = fanoVec i := by
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 2) (fanoVec i) (hne i)
    rw [hunit c, one_smul] at hc; exact hc.symm
  refine Iso.ofEquiv (f := eFin) (ext_indep (by simp) fun I _ ↦ ?_)
  rw [mapEquiv_indep_iff, projPlaneMatroid_indep_iff]
  change (vectorMatroid (ZMod 2) fanoVec Set.univ).Indep (eFin.symm '' I) ↔ _
  rw [vectorMatroid_indep_iff, and_iff_right (subset_univ _)]
  let g := (Equiv.Set.image eFin.symm I eFin.symm.injective).symm
  have hcomp : (fun x : ↑(eFin.symm '' I) ↦ fanoVec x.val) = (fun y : I ↦ y.val.rep) ∘ g := by
    ext x j; rcases x with ⟨i, ⟨p, hp, rfl⟩⟩
    have hg : g ⟨eFin.symm p, ⟨p, hp, rfl⟩⟩ = ⟨p, hp⟩ :=
      (Equiv.symm_apply_eq _).mpr (Subtype.ext rfl)
    rw [Function.comp_apply, hg, ← hrep_eq (eFin.symm p), eFin.apply_symm_apply]
  rw [hcomp, linearIndependent_equiv g]

/-- The binary Fano matroid `fanoMatroid` is isomorphic to `projPlaneMatroid (ZMod 2)`. -/
theorem isIso_fanoMatroid_projPlaneMatroid_zmod_two :
    fanoMatroid.IsIso (projPlaneMatroid (ZMod 2)) := ⟨fanoMatroidIsoProjPlane⟩

end ProjectivePlane

/-! ### 3. Characteristic Uniqueness of Prime Projective Planes -/

section CharacteristicUniqueness

variable {p : ℕ} [Fact p.Prime]

private lemma vec3_ne_zero {a b c : ZMod p} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    (![a, b, c] : Fin 3 → ZMod p) ≠ 0 := fun h0 ↦ by
  rcases h with ha | hb | hc
  exacts [ha (congr_fun h0 0), hb (congr_fun h0 1), hc (congr_fun h0 2)]

private def pgPt (a b c : ZMod p) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : ℙ (ZMod p) (Fin 3 → ZMod p) :=
  Projectivization.mk (ZMod p) ![a, b, c] (vec3_ne_zero h)

private lemma exists_unit_smul_pgPt (a b c : ZMod p) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ u : (ZMod p)ˣ, u • (![a, b, c] : Fin 3 → ZMod p) = (pgPt a b c h).rep :=
  Projectivization.exists_smul_eq_mk_rep (ZMod p) ![a, b, c] (vec3_ne_zero h)

private lemma pgPt_span_pair {L : Type*} [DivisionRing L]
    {w : ℙ (ZMod p) (Fin 3 → ZMod p) → (Fin 3 → L)}
    (hw : projPlaneMatroid (ZMod p) = vectorMatroid L w Set.univ)
    {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ZMod p}
    {h₁ : a₁ ≠ 0 ∨ b₁ ≠ 0 ∨ c₁ ≠ 0} {h₂ : a₂ ≠ 0 ∨ b₂ ≠ 0 ∨ c₂ ≠ 0}
    {h₃ : a₃ ≠ 0 ∨ b₃ ≠ 0 ∨ c₃ ≠ 0} (s t : ZMod p)
    (hcomb : (![a₁, b₁, c₁] : Fin 3 → ZMod p) = s • ![a₂, b₂, c₂] + t • ![a₃, b₃, c₃]) :
    ∃ r q : L, r • w (pgPt a₂ b₂ c₂ h₂) + q • w (pgPt a₃ b₃ c₃ h₃) = w (pgPt a₁ b₁ c₁ h₁) := by
  have hmem : pgPt a₁ b₁ c₁ h₁ ∈ (projPlaneMatroid (ZMod p)).closure
      {pgPt a₂ b₂ c₂ h₂, pgPt a₃ b₃ c₃ h₃} := by
    rw [mem_projPlaneMatroid_closure_iff, image_pair]
    obtain ⟨u₁, hu₁⟩ := exists_unit_smul_pgPt a₁ b₁ c₁ h₁
    obtain ⟨u₂, hu₂⟩ := exists_unit_smul_pgPt a₂ b₂ c₂ h₂
    obtain ⟨u₃, hu₃⟩ := exists_unit_smul_pgPt a₃ b₃ c₃ h₃
    refine Submodule.mem_span_pair.mpr ⟨(u₁ : ZMod p) * s * (u₂⁻¹ : (ZMod p)ˣ),
      (u₁ : ZMod p) * t * (u₃⁻¹ : (ZMod p)ˣ), ?_⟩
    rw [← hu₁, ← hu₂, ← hu₃, hcomb]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul]
    linear_combination (u₁ : ZMod p) * s * ![a₂, b₂, c₂] i * Units.inv_mul u₂ +
      (u₁ : ZMod p) * t * ![a₃, b₃, c₃] i * Units.inv_mul u₃
  rw [hw, mem_vectorMatroid_closure_iff, inter_univ, image_pair] at hmem
  exact Submodule.mem_span_pair.mp hmem.2

private lemma pgPt_not_mem_closure_of_coord {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ZMod p}
    (h₁ : a₁ ≠ 0 ∨ b₁ ≠ 0 ∨ c₁ ≠ 0) (h₂ : a₂ ≠ 0 ∨ b₂ ≠ 0 ∨ c₂ ≠ 0)
    (h₃ : a₃ ≠ 0 ∨ b₃ ≠ 0 ∨ c₃ ≠ 0) (i : Fin 3)
    (hi₁ : (![a₁, b₁, c₁] : Fin 3 → ZMod p) i ≠ 0)
    (hi₂ : (![a₂, b₂, c₂] : Fin 3 → ZMod p) i = 0)
    (hi₃ : (![a₃, b₃, c₃] : Fin 3 → ZMod p) i = 0) :
    pgPt a₁ b₁ c₁ h₁ ∉ (projPlaneMatroid (ZMod p)).closure
      {pgPt a₂ b₂ c₂ h₂, pgPt a₃ b₃ c₃ h₃} := by
  rw [mem_projPlaneMatroid_closure_iff, image_pair]
  intro hmem; obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.mp hmem
  obtain ⟨u₁, hu₁⟩ := exists_unit_smul_pgPt a₁ b₁ c₁ h₁
  obtain ⟨u₂, hu₂⟩ := exists_unit_smul_pgPt a₂ b₂ c₂ h₂
  obtain ⟨u₃, hu₃⟩ := exists_unit_smul_pgPt a₃ b₃ c₃ h₃
  rw [← hu₁, ← hu₂, ← hu₃] at hrs
  have hi := congr_fun hrs i
  simp only [Pi.add_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul, hi₂, hi₃,
    mul_zero, add_zero] at hi
  exact mul_ne_zero u₁.ne_zero hi₁ hi.symm

private lemma e012_linearIndep :
    LinearIndependent (ZMod p)
      ![(pgPt (p := p) 1 0 0 (Or.inl one_ne_zero)).rep,
        (pgPt (p := p) 0 1 0 (Or.inr (Or.inl one_ne_zero))).rep,
        (pgPt (p := p) 0 0 1 (Or.inr (Or.inr one_ne_zero))).rep] := by
  obtain ⟨u₀, hu₀⟩ := exists_unit_smul_pgPt (p := p) 1 0 0 (Or.inl one_ne_zero)
  obtain ⟨u₁, hu₁⟩ := exists_unit_smul_pgPt (p := p) 0 1 0 (Or.inr (Or.inl one_ne_zero))
  obtain ⟨u₂, hu₂⟩ := exists_unit_smul_pgPt (p := p) 0 0 1 (Or.inr (Or.inr one_ne_zero))
  have hstd : LinearIndependent (ZMod p)
      (![![(1 : ZMod p), 0, 0], ![0, 1, 0], ![0, 0, 1]] : Fin 3 → Fin 3 → ZMod p) := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have hi := congr_fun hg i; fin_cases i <;> simpa [Fin.sum_univ_three] using hi
  convert hstd.units_smul ![u₀, u₁, u₂] using 1
  ext i j; fin_cases i
  · exact (congr_fun hu₀ j).symm
  · exact (congr_fun hu₁ j).symm
  · exact (congr_fun hu₂ j).symm

private lemma projPlaneMatroid_coord_rep {L V : Type*} [DivisionRing L] [AddCommGroup V]
    [Module L V] {v : ℙ (ZMod p) (Fin 3 → ZMod p) → V}
    (hv : projPlaneMatroid (ZMod p) = vectorMatroid L v Set.univ) :
    ∃ w : ℙ (ZMod p) (Fin 3 → ZMod p) → (Fin 3 → L),
      projPlaneMatroid (ZMod p) = vectorMatroid L w Set.univ ∧
      w (pgPt 1 0 0 (Or.inl one_ne_zero)) 1 = 0 ∧ w (pgPt 1 0 0 (Or.inl one_ne_zero)) 2 = 0 ∧
      w (pgPt 0 1 0 (Or.inr (Or.inl one_ne_zero))) 0 = 0 ∧
      w (pgPt 0 1 0 (Or.inr (Or.inl one_ne_zero))) 2 = 0 ∧
      w (pgPt 0 0 1 (Or.inr (Or.inr one_ne_zero))) 0 = 0 ∧
      w (pgPt 0 0 1 (Or.inr (Or.inr one_ne_zero))) 1 = 0 ∧
      w (pgPt 1 1 1 (Or.inl one_ne_zero)) = ![1, 1, 1] := by
  classical
  let e₀ := pgPt (p := p) 1 0 0 (Or.inl one_ne_zero)
  let e₁ := pgPt (p := p) 0 1 0 (Or.inr (Or.inl one_ne_zero))
  let e₂ := pgPt (p := p) 0 0 1 (Or.inr (Or.inr one_ne_zero))
  let u := pgPt (p := p) 1 1 1 (Or.inl one_ne_zero)
  have hli_z : LinearIndependent (ZMod p) ![e₀.rep, e₁.rep, e₂.rep] := e012_linearIndep
  let E3 : Set (ℙ (ZMod p) (Fin 3 → ZMod p)) := {e₀, e₁, e₂}
  let f : Fin 3 → E3 := ![⟨e₀, by simp [E3]⟩, ⟨e₁, by simp [E3]⟩, ⟨e₂, by simp [E3]⟩]
  have hf_bij : Bijective f := ⟨fun i j hij ↦ hli_z.injective <| by
      have := congr_arg Subtype.val hij; fin_cases i <;> fin_cases j <;> simp_all [f],
    fun ⟨_, hy⟩ ↦ by rcases hy with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
  have hE3_indep_z : (projPlaneMatroid (ZMod p)).Indep E3 := by
    rw [projPlaneMatroid_indep_iff, ← linearIndependent_equiv (Equiv.ofBijective f hf_bij)]
    rwa [show (fun x : E3 ↦ x.val.rep) ∘ Equiv.ofBijective f hf_bij = ![e₀.rep, e₁.rep, e₂.rep] from
      funext fun i ↦ by fin_cases i <;> rfl]
  have hE3_indep_L : LinearIndependent L ![v e₀, v e₁, v e₂] := by
    rw [hv, vectorMatroid_indep_iff, and_iff_right (subset_univ E3)] at hE3_indep_z
    rw [show ![v e₀, v e₁, v e₂] = (fun x : E3 ↦ v x.val) ∘ f from
      funext fun i ↦ by fin_cases i <;> rfl]
    exact hE3_indep_z.comp f hf_bij.1
  have hspan_top : span (ZMod p) (Projectivization.rep '' E3) = ⊤ := by
    rw [show Projectivization.rep '' E3 = Set.range ![e₀.rep, e₁.rep, e₂.rep] by
      ext _; simp [E3]; tauto]
    exact Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_span_eq_card hli_z, Fintype.card_fin, Module.finrank_fin_fun]
  have hv_mem_span (P : ℙ (ZMod p) (Fin 3 → ZMod p)) :
      v P ∈ span L (Set.range ![v e₀, v e₁, v e₂]) := by
    have hcl : P ∈ (projPlaneMatroid (ZMod p)).closure E3 := by
      rw [mem_projPlaneMatroid_closure_iff, hspan_top]; trivial
    rw [hv, mem_vectorMatroid_closure_iff, inter_univ,
      show v '' E3 = Set.range ![v e₀, v e₁, v e₂] by ext _; simp [E3]; tauto] at hcl
    exact hcl.2
  let S := span L (Set.range ![v e₀, v e₁, v e₂])
  let B : Module.Basis (Fin 3) L S := Module.Basis.span hE3_indep_L
  have hB (i : Fin 3) : (B i : V) = ![v e₀, v e₁, v e₂] i :=
    Module.Basis.coe_span_apply hE3_indep_L i
  let coord (P : ℙ (ZMod p) (Fin 3 → ZMod p)) : Fin 3 → L := B.equivFun ⟨v P, hv_mem_span P⟩
  have hcoord_eq (P : ℙ (ZMod p) (Fin 3 → ZMod p)) :
      v P = coord P 0 • v e₀ + coord P 1 • v e₁ + coord P 2 • v e₂ := by
    have h1 := congr_arg Subtype.val (B.sum_equivFun ⟨v P, hv_mem_span P⟩)
    simp only [Fin.sum_univ_three, Submodule.coe_add, Submodule.coe_smul_of_tower, hB] at h1
    exact h1.symm
  have hα_ne : ∀ i : Fin 3, coord u i ≠ 0 := fun i hi ↦ by
    have hcl (P Q : ℙ (ZMod p) (Fin 3 → ZMod p)) (a b : L) (hab : v u = a • v P + b • v Q) :
        u ∈ (projPlaneMatroid (ZMod p)).closure {P, Q} := by
      rw [hv, mem_vectorMatroid_closure_iff, inter_univ, image_pair]
      exact ⟨trivial, Submodule.mem_span_pair.mpr ⟨a, b, hab.symm⟩⟩
    fin_cases i
    · exact pgPt_not_mem_closure_of_coord _ _ _ 0 one_ne_zero rfl rfl
        (hcl e₁ e₂ _ _ (by rw [hcoord_eq u, show coord u 0 = 0 from hi, zero_smul, zero_add]))
    · exact pgPt_not_mem_closure_of_coord _ _ _ 1 one_ne_zero rfl rfl
        (hcl e₀ e₂ _ _ (by rw [hcoord_eq u, show coord u 1 = 0 from hi, zero_smul, add_zero]))
    · exact pgPt_not_mem_closure_of_coord _ _ _ 2 one_ne_zero rfl rfl
        (hcl e₀ e₁ _ _ (by rw [hcoord_eq u, show coord u 2 = 0 from hi, zero_smul, add_zero]))
  let scale : (Fin 3 → L) →ₗ[L] (Fin 3 → L) :=
    { toFun := fun x i ↦ x i * (coord u i)⁻¹
      map_add' := fun _ _ ↦ funext fun _ ↦ add_mul _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc] }
  have hscale_inj : Injective scale := fun _ _ hxy ↦ funext fun i ↦
    mul_right_cancel₀ (inv_ne_zero (hα_ne i)) (congr_fun hxy i)
  let φ : S →ₗ[L] (Fin 3 → L) := scale.comp B.equivFun.toLinearMap
  let w (P : ℙ (ZMod p) (Fin 3 → ZMod p)) : Fin 3 → L := φ ⟨v P, hv_mem_span P⟩
  have hw_eq : vectorMatroid L w Set.univ = vectorMatroid L v Set.univ := by
    let vS : ℙ (ZMod p) (Fin 3 → ZMod p) → S := fun P ↦ ⟨v P, hv_mem_span P⟩
    exact (vectorMatroid_comp_of_injective φ (hscale_inj.comp B.equivFun.injective) vS _).trans
      (vectorMatroid_comp_of_injective S.subtype Subtype.val_injective vS _).symm
  have hB_e (i : Fin 3) (P : ℙ (ZMod p) (Fin 3 → ZMod p))
      (hP : v P = ![v e₀, v e₁, v e₂] i) (j : Fin 3) (hji : j ≠ i) : w P j = 0 := by
    have hsub : (⟨v P, hv_mem_span P⟩ : S) = B i := Subtype.ext (hP.trans (hB i).symm)
    change (B.equivFun ⟨v P, hv_mem_span P⟩ j) * (coord u j)⁻¹ = 0
    rw [hsub, show B.equivFun (B i) j = 0 by simp [hji.symm], zero_mul]
  refine ⟨w, hv.trans hw_eq.symm, hB_e 0 e₀ rfl 1 (by decide), hB_e 0 e₀ rfl 2 (by decide),
    hB_e 1 e₁ rfl 0 (by decide), hB_e 1 e₁ rfl 2 (by decide),
    hB_e 2 e₂ rfl 0 (by decide), hB_e 2 e₂ rfl 1 (by decide), ?_⟩
  ext i; change coord u i * (coord u i)⁻¹ = ![1, 1, 1] i
  rw [mul_inv_cancel₀ (hα_ne i)]; fin_cases i <;> rfl

/-- **Characteristic Uniqueness of Prime Projective Planes**: if $\mathrm{PG}(2, p)$ (prime `p`)
is linearly representable over a division ring `L`, then `CharP L p` (additive von Staudt proof,
valid uniformly for all primes `p` including `p = 2` and possibly noncommutative `L`). -/
theorem charP_of_isRepresentableOver_projPlaneMatroid {L : Type*} [DivisionRing L]
    (h : (projPlaneMatroid (ZMod p)).IsRepresentableOver L) : CharP L p := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨w, hw, he01, he02, he10, he12, he20, he21, hu⟩ :=
    projPlaneMatroid_coord_rep (p := p) hv
  let e₀ := pgPt (p := p) 1 0 0 (Or.inl one_ne_zero)
  let e₁ := pgPt (p := p) 0 1 0 (Or.inr (Or.inl one_ne_zero))
  let e₂ := pgPt (p := p) 0 0 1 (Or.inr (Or.inr one_ne_zero))
  let p₀₂ := pgPt (p := p) 1 0 1 (Or.inl one_ne_zero)
  let p₁₂ := pgPt (p := p) 0 1 1 (Or.inr (Or.inl one_ne_zero))
  let m := pgPt (p := p) 1 (-1) 0 (Or.inl one_ne_zero)
  let X (x : ZMod p) := pgPt x 0 1 (Or.inr (Or.inr one_ne_zero))
  let Y (x : ZMod p) := pgPt x 1 1 (Or.inr (Or.inl one_ne_zero))
  have hzero {P Q R : ℙ (ZMod p) (Fin 3 → ZMod p)} {i : Fin 3}
      (hQ : w Q i = 0) (hR : w R i = 0) (hs : ∃ r s : L, r • w Q + s • w R = w P) :
      w P i = 0 := by obtain ⟨r, s, hrs⟩ := hs; simpa [hQ, hR] using (congr_fun hrs i).symm
  have heq_coord {P Q R : ℙ (ZMod p) (Fin 3 → ZMod p)} {i j : Fin 3}
      (hRi : w R i = 0) (hRj : w R j = 0) (hQ : w Q i = w Q j)
      (hs : ∃ r s : L, r • w Q + s • w R = w P) : w P i = w P j := by
    obtain ⟨r, s, hrs⟩ := hs
    have hi : r * w Q i + s * w R i = w P i := congr_fun hrs i
    have hj : r * w Q j + s * w R j = w P j := congr_fun hrs j
    rw [hRi, mul_zero, add_zero] at hi; rw [hRj, mul_zero, add_zero] at hj
    rw [← hi, ← hj, hQ]
  have hp02_1 : w p₀₂ 1 = 0 :=
    hzero he01 he21 (pgPt_span_pair hw 1 1 (by ext i; fin_cases i <;> simp))
  have hp02_02 : w p₀₂ 0 = w p₀₂ 2 :=
    heq_coord he10 he12 (by rw [hu]; rfl)
      (pgPt_span_pair hw 1 (-1) (by ext i; fin_cases i <;> simp))
  have hp12_0 : w p₁₂ 0 = 0 :=
    hzero he10 he20 (pgPt_span_pair hw 1 1 (by ext i; fin_cases i <;> simp))
  have hp12_12 : w p₁₂ 1 = w p₁₂ 2 :=
    heq_coord he01 he02 (by rw [hu]; rfl)
      (pgPt_span_pair hw 1 (-1) (by ext i; fin_cases i <;> simp))
  have hm_2 : w m 2 = 0 :=
    hzero he02 he12 (pgPt_span_pair hw 1 (-1) (by ext i; fin_cases i <;> simp))
  have hm_01 : w m 0 + w m 1 = 0 := by
    obtain ⟨r, s, hrs⟩ : ∃ r s : L, r • w p₀₂ + s • w p₁₂ = w m :=
      pgPt_span_pair hw 1 (-1) (by ext i; fin_cases i <;> simp)
    have h0 : r * w p₀₂ 0 + s * w p₁₂ 0 = w m 0 := congr_fun hrs 0
    have h1 : r * w p₀₂ 1 + s * w p₁₂ 1 = w m 1 := congr_fun hrs 1
    have h2 : r * w p₀₂ 2 + s * w p₁₂ 2 = w m 2 := congr_fun hrs 2
    rw [hp12_0, mul_zero, add_zero, hp02_02] at h0
    rw [hp02_1, mul_zero, zero_add, hp12_12] at h1
    rw [hm_2] at h2; rw [← h0, ← h1, h2]
  have hX_1 (x : ZMod p) : w (X x) 1 = 0 :=
    hzero he01 he21 (pgPt_span_pair hw x 1 (by ext i; fin_cases i <;> simp))
  have hX_2_ne (x : ZMod p) : w (X x) 2 ≠ 0 := fun h2 ↦ by
    have he00 : w e₀ 0 ≠ 0 := fun h0 ↦ by
      have hind : (projPlaneMatroid (ZMod p)).Indep {e₀} :=
        projPlaneMatroid_indep_iff.mpr (LinearIndepOn.singleton e₀.rep_ne_zero)
      rw [hw, vectorMatroid_indep_iff, and_iff_right (subset_univ _)] at hind
      exact hind.ne_zero ⟨e₀, mem_singleton e₀⟩ (funext fun i ↦ by fin_cases i <;> assumption)
    have hmem : X x ∈ (projPlaneMatroid (ZMod p)).closure {e₀, e₀} := by
      rw [pair_eq_singleton, hw, mem_vectorMatroid_closure_iff, inter_univ, image_singleton]
      refine ⟨trivial, Submodule.mem_span_singleton.mpr
        ⟨w (X x) 0 * (w e₀ 0)⁻¹, funext fun i ↦ ?_⟩⟩
      fin_cases i
      · change (w (X x) 0 * (w e₀ 0)⁻¹) * w e₀ 0 = w (X x) 0
        rw [mul_assoc, inv_mul_cancel₀ he00, mul_one]
      · change (w (X x) 0 * (w e₀ 0)⁻¹) * w e₀ 1 = w (X x) 1; rw [he01, hX_1 x, mul_zero]
      · change (w (X x) 0 * (w e₀ 0)⁻¹) * w e₀ 2 = w (X x) 2; rw [he02, h2, mul_zero]
    exact pgPt_not_mem_closure_of_coord _ _ _ 2 one_ne_zero rfl rfl hmem
  let ϕ : ZMod p → L := fun x ↦ (w (X x) 2)⁻¹ * w (X x) 0
  have hϕ_zero : ϕ 0 = 0 := by change (w e₂ 2)⁻¹ * w e₂ 0 = 0; rw [he20, mul_zero]
  have hY_12 (x : ZMod p) : w (Y x) 1 = w (Y x) 2 :=
    heq_coord he01 he02 hp12_12 (pgPt_span_pair hw 1 x (by ext i; fin_cases i <;> simp))
  have hY_0 (x : ZMod p) : w (Y x) 0 = w (Y x) 2 * ϕ x := by
    obtain ⟨r, s, hrs⟩ : ∃ r s : L, r • w (X x) + s • w e₁ = w (Y x) :=
      pgPt_span_pair hw 1 1 (by ext i; fin_cases i <;> simp)
    have h0 : r * w (X x) 0 + s * w e₁ 0 = w (Y x) 0 := congr_fun hrs 0
    have h2 : r * w (X x) 2 + s * w e₁ 2 = w (Y x) 2 := congr_fun hrs 2
    rw [he10, mul_zero, add_zero] at h0; rw [he12, mul_zero, add_zero] at h2
    rw [← h0, ← h2, show w (X x) 0 = w (X x) 2 * ϕ x by
      simp [ϕ, mul_inv_cancel_left₀ (hX_2_ne x)], mul_assoc]
  have hϕ_succ (x : ZMod p) : ϕ (x + 1) = ϕ x + 1 := by
    obtain ⟨r, s, hrs⟩ : ∃ r s : L, r • w (Y x) + s • w m = w (X (x + 1)) :=
      pgPt_span_pair hw 1 1 (by ext i; fin_cases i <;> simp)
    have h0 : r * w (Y x) 0 + s * w m 0 = w (X (x + 1)) 0 := congr_fun hrs 0
    have h1 : r * w (Y x) 1 + s * w m 1 = w (X (x + 1)) 1 := congr_fun hrs 1
    have h2 : r * w (Y x) 2 + s * w m 2 = w (X (x + 1)) 2 := congr_fun hrs 2
    rw [hm_2, mul_zero, add_zero] at h2
    rw [hX_1 (x + 1), hY_12 x, eq_neg_of_add_eq_zero_right hm_01, mul_neg, ← sub_eq_add_neg] at h1
    have h0' : w (X (x + 1)) 0 = w (X (x + 1)) 2 * (ϕ x + 1) := by
      rw [← h0, hY_0 x, (eq_of_sub_eq_zero h1).symm, ← mul_assoc, h2, mul_add, mul_one]
    simp only [ϕ, h0', inv_mul_cancel_left₀ (hX_2_ne (x + 1))]
  have hϕ_nat : ∀ n : ℕ, ϕ (n : ZMod p) = (n : L) := fun n ↦ by
    induction n with
    | zero => simpa using hϕ_zero
    | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, hϕ_succ, ih]
  exact (CharP.charP_iff_prime_eq_zero Fact.out).mpr <| by
    have h1 := hϕ_nat p; rw [ZMod.natCast_self] at h1; exact h1.symm.trans hϕ_zero

/-- If `projPlaneMatroid (ZMod p)` is representable over a division ring `L`, `ringChar L = p`. -/
theorem ringChar_eq_of_isRepresentableOver_projPlaneMatroid {L : Type*} [DivisionRing L]
    (h : (projPlaneMatroid (ZMod p)).IsRepresentableOver L) : ringChar L = p :=
  have : CharP L p := charP_of_isRepresentableOver_projPlaneMatroid h
  ringChar.eq L p

/-- $\mathrm{PG}(2, p)$ is linearly representable over a division ring `L` iff `CharP L p`. -/
theorem isRepresentableOver_projPlaneMatroid_iff_charP {L : Type*} [DivisionRing L] :
    (projPlaneMatroid (ZMod p)).IsRepresentableOver L ↔ CharP L p where
  mp := charP_of_isRepresentableOver_projPlaneMatroid
  mpr _ := (projPlaneMatroid_isRepresentableOver (ZMod p)).of_zmod_charP

/-- $\mathrm{PG}(2, p)$ is linearly representable over a division ring `L` iff `ringChar L = p`. -/
theorem isRepresentableOver_projPlaneMatroid_iff_ringChar {L : Type*} [DivisionRing L] :
    (projPlaneMatroid (ZMod p)).IsRepresentableOver L ↔ ringChar L = p where
  mp := ringChar_eq_of_isRepresentableOver_projPlaneMatroid
  mpr h := by
    have : CharP L p := h ▸ ringChar.charP L
    exact (projPlaneMatroid_isRepresentableOver (ZMod p)).of_zmod_charP

/-- $\mathrm{PG}(2, p)$ is not representable over any division ring of characteristic `≠ p`. -/
theorem not_isRepresentableOver_projPlaneMatroid_of_ringChar_ne {L : Type*} [DivisionRing L]
    (hne : ringChar L ≠ p) : ¬ (projPlaneMatroid (ZMod p)).IsRepresentableOver L :=
  fun h ↦ hne (ringChar_eq_of_isRepresentableOver_projPlaneMatroid h)

/-- $\mathrm{PG}(2, p)$ is not representable over any division ring of characteristic zero. -/
theorem not_isRepresentableOver_projPlaneMatroid_of_charZero {L : Type*} [DivisionRing L]
    [CharZero L] : ¬ (projPlaneMatroid (ZMod p)).IsRepresentableOver L :=
  not_isRepresentableOver_projPlaneMatroid_of_ringChar_ne (by
    rw [ringChar.eq_zero]; exact (Fact.out : p.Prime).ne_zero.symm)

/-- For distinct primes `p ≠ q`, no division ring represents both $\mathrm{PG}(2, p)$ and
$\mathrm{PG}(2, q)$. -/
theorem not_both_isRepresentableOver_projPlaneMatroid {q : ℕ} [Fact q.Prime] (hpq : p ≠ q)
    (L : Type*) [DivisionRing L] :
    ¬ ((projPlaneMatroid (ZMod p)).IsRepresentableOver L ∧
        (projPlaneMatroid (ZMod q)).IsRepresentableOver L) := fun ⟨hp, hq⟩ ↦
  hpq ((ringChar_eq_of_isRepresentableOver_projPlaneMatroid hp).symm.trans
    (ringChar_eq_of_isRepresentableOver_projPlaneMatroid hq))

/-- $\mathrm{PG}(2, p) \oplus \mathrm{PG}(2, p)$ is representable over any division ring `L` of
characteristic `p`. -/
theorem isRepresentableOver_sum_projPlaneMatroid_self {L : Type*} [DivisionRing L] [CharP L p] :
    ((projPlaneMatroid (ZMod p)).sum (projPlaneMatroid (ZMod p))).IsRepresentableOver L :=
  let h := (projPlaneMatroid_isRepresentableOver (ZMod p)).of_zmod_charP (L := L); h.sum h

/-- For distinct primes `p ≠ q`, $\mathrm{PG}(2, p) \oplus \mathrm{PG}(2, q)$ is not representable
over any division ring `L`. -/
theorem not_isRepresentableOver_sum_projPlaneMatroid {q : ℕ} [Fact q.Prime] (hpq : p ≠ q)
    (L : Type*) [DivisionRing L] :
    ¬ ((projPlaneMatroid (ZMod p)).sum (projPlaneMatroid (ZMod q))).IsRepresentableOver L := by
  rw [isRepresentableOver_sum_iff]; exact not_both_isRepresentableOver_projPlaneMatroid hpq L

/-- For distinct primes `p ≠ q`, a disjoint direct sum of copies of $\mathrm{PG}(2, p)$ and
$\mathrm{PG}(2, q)$ is not representable over any division ring `L`. -/
theorem not_isRepresentableOver_disjointSum_of_isIso_projPlaneMatroid {α : Type*}
    {q : ℕ} [Fact q.Prime] (hpq : p ≠ q) {M N : Matroid α} (hdisj : Disjoint M.E N.E)
    (hM : M.IsIso (projPlaneMatroid (ZMod p))) (hN : N.IsIso (projPlaneMatroid (ZMod q)))
    (L : Type*) [DivisionRing L] :
    ¬ (M.disjointSum N hdisj).IsRepresentableOver L := by
  rw [isRepresentableOver_disjointSum_iff, hM.isRepresentableOver_iff, hN.isRepresentableOver_iff]
  exact not_both_isRepresentableOver_projPlaneMatroid hpq L

end CharacteristicUniqueness

/-! ### 4. Rota's Conjecture as a Canonical standard Lean axioms Predicate -/

section RotaConjecture

private lemma iso_exists_strictMinor_isIso {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {M' : Matroid α} (hM' : M' ≤m M) (hne : M' ≠ M) :
    ∃ N' : Matroid β, N' ≤m N ∧ N' ≠ N ∧ M'.IsIso N' := by
  obtain ⟨C, D, rfl⟩ := hM'
  let C' := C ∩ M.E; let D' := D ∩ (M ／ C').E
  have hCD : M ／ C ＼ D = M ／ C' ＼ D' := by
    rw [← M.contract_inter_ground_eq C, ← delete_inter_ground_eq]
  let eC := e.contract (inter_subset_right : C' ⊆ M.E)
  refine ⟨N ／ e.image C' ＼ eC.image D', contract_delete_isMinor N _ _, fun hEq ↦ ?_,
    ⟨hCD ▸ eC.delete (inter_subset_right : D' ⊆ (M ／ C').E)⟩⟩
  obtain ⟨x, hxM, hxnot⟩ := Set.exists_of_ssubset (hCD ▸ (isStrictMinor_iff_isMinor_ssubset.mp
    (isStrictMinor_iff_isMinor_ne.mpr ⟨contract_delete_isMinor M C D, hne⟩)).2)
  have hmem : (e.toEquiv ⟨x, hxM⟩ : β) ∈ (N ／ e.image C' ＼ eC.image D').E :=
    hEq.symm ▸ (e.toEquiv ⟨x, hxM⟩).property
  rw [delete_ground, contract_ground] at hmem
  by_cases hxC : x ∈ C'
  · exact hmem.1.2 ⟨e.toEquiv ⟨x, hxM⟩, ⟨⟨x, hxM⟩, hxC, rfl⟩, rfl⟩
  · have hxMC : x ∈ (M ／ C').E := by rw [contract_ground]; exact ⟨hxM, hxC⟩
    have hxD : x ∈ D' := by_contra fun hnotD ↦ hxnot (by rw [delete_ground]; exact ⟨hxMC, hnotD⟩)
    exact hmem.2 ⟨eC.toEquiv ⟨x, hxMC⟩, ⟨⟨x, hxMC⟩, hxD, rfl⟩, rfl⟩

private lemma isExcludedMinorOf_isRepresentableOver_of_isIso {α β K : Type*} [DivisionRing K]
    {M : Matroid α} {N : Matroid β} (hiso : M.IsIso N)
    (hM : IsExcludedMinorOf (fun {_} P ↦ P.IsRepresentableOver K) M) :
    IsExcludedMinorOf (fun {_} P ↦ P.IsRepresentableOver K) N := by
  obtain ⟨e⟩ := hiso
  refine ⟨fun hN ↦ hM.1 (e.isRepresentableOver_iff.mpr hN), fun N' hN'N hN'ne ↦ ?_⟩
  obtain ⟨M', hM'M, hM'ne, hM'N'⟩ := iso_exists_strictMinor_isIso e.symm hN'N hN'ne
  exact hM'N'.isRepresentableOver_iff.mpr (hM.2 hM'M hM'ne)

private lemma exists_iso_fin_univ {α : Type*} (M : Matroid α) [M.Finite] :
    ∃ (n : ℕ) (M₀ : Matroid (Fin n)), M₀.E = Set.univ ∧ M.IsIso M₀ := by
  classical
  let _ : Fintype M.E := M.ground_finite.fintype
  let e : M.E ≃ Fin (Fintype.card M.E) := Fintype.equivFin M.E
  let Msub : Matroid M.E := M.restrictSubtype M.E
  have hEsub : Msub.E = Set.univ := by simp [Msub, restrictSubtype]
  have hE₀ : (Msub.mapEquiv e).E = Set.univ := by
    rw [mapEquiv_ground_eq, hEsub, image_univ, e.range_eq_univ]
  let f : M.E ≃ Msub.E :=
    { toFun := fun x ↦ ⟨x, hEsub.symm ▸ mem_univ x⟩, invFun := fun x ↦ x.val,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  have h1 : M.Iso Msub := Iso.ofForallIndep f fun I ↦ by
    rw [restrictSubtype_indep_iff, show Subtype.val '' (Subtype.val '' (f '' I)) =
      Subtype.val '' I by ext a; simp only [mem_image]; exact
        ⟨by rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩,
         by rintro ⟨y, hy, rfl⟩; exact ⟨y, ⟨f y, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩⟩]
  exact ⟨Fintype.card M.E, Msub.mapEquiv e, hE₀, ⟨h1.trans (Iso.ofEquiv rfl)⟩⟩

private lemma finite_matroid_fin (n : ℕ) : Finite (Matroid (Fin n)) :=
  Finite.of_injective (fun M : Matroid (Fin n) ↦ (M.E, M.Indep)) fun M N h ↦ by
    have hI : M.Indep = N.Indep := congr_arg Prod.snd h
    exact ext_indep (congr_arg Prod.fst h) fun _ _ ↦ by rw [hI]

/-- **Rota's Excluded-Minor Finiteness Property for a field `F`** (canonical open-conjecture
`Prop` predicate following the `Mathlib` `RiemannHypothesis` pattern, never `megatheorem` or
`axiom`): the class of finite `F`-representable matroids has only finitely many excluded minors
up to isomorphism. Over finite fields this is Rota's Conjecture (`RotaExcludedMinorConjecture`);
over infinite fields it is known to fail. -/
def RotaExcludedMinorConjectureFor (F : Type*) [Field F] : Prop :=
  ∃ S : Finset (Σ n : ℕ, {M : Matroid (Fin n) // M.E = Set.univ}),
    ∀ {α : Type} (M : Matroid α) [M.Finite],
      IsExcludedMinorOf (fun {_} N ↦ N.IsRepresentableOver F) M →
        ∃ s ∈ S, M.IsIso s.2.val

/-- Definitional expansion of `Matroid.RotaExcludedMinorConjectureFor`. -/
theorem rotaExcludedMinorConjectureFor_def (F : Type*) [Field F] :
    RotaExcludedMinorConjectureFor F ↔
      ∃ S : Finset (Σ n : ℕ, {M : Matroid (Fin n) // M.E = Set.univ}),
        ∀ {α : Type} (M : Matroid α) [M.Finite],
          IsExcludedMinorOf (fun {_} N ↦ N.IsRepresentableOver F) M →
            ∃ s ∈ S, M.IsIso s.2.val := Iff.rfl

/-- **Rota's Conjecture** (canonical global open-conjecture `Prop` predicate): every finite field
`F` (quantified in `Type`, covering every finite field in any universe via `.for_field`) satisfies
`RotaExcludedMinorConjectureFor F`. -/
def RotaExcludedMinorConjecture : Prop :=
  ∀ (F : Type) [Field F] [Finite F], RotaExcludedMinorConjectureFor F

/-- Definitional expansion of `Matroid.RotaExcludedMinorConjecture`. -/
theorem rotaExcludedMinorConjecture_def :
    RotaExcludedMinorConjecture ↔
      ∀ (F : Type) [Field F] [Finite F], RotaExcludedMinorConjectureFor F := Iff.rfl

/-- `RotaExcludedMinorConjectureFor` is invariant under ring isomorphism of fields. -/
theorem rotaExcludedMinorConjectureFor_congr {F₁ F₂ : Type*} [Field F₁]
    [Field F₂] (e : F₁ ≃+* F₂) :
    RotaExcludedMinorConjectureFor F₁ ↔ RotaExcludedMinorConjectureFor F₂ := by
  have heq : (fun {γ : Type} (N : Matroid γ) ↦ N.IsRepresentableOver F₁) =
      (fun {γ : Type} (N : Matroid γ) ↦ N.IsRepresentableOver F₂) := by
    funext γ N
    exact propext ⟨fun h ↦ h.of_ringHom e.toRingHom, fun h ↦ h.of_ringHom e.symm.toRingHom⟩
  simp only [rotaExcludedMinorConjectureFor_def, heq]

/-- The global `RotaExcludedMinorConjecture` implies `RotaExcludedMinorConjectureFor F` in any
universe. -/
theorem RotaExcludedMinorConjecture.for_field (h : RotaExcludedMinorConjecture)
    (F : Type*) [Field F] [Finite F] : RotaExcludedMinorConjectureFor F := by
  have _ : Finite (Shrink.{0} F) := Finite.of_equiv F (equivShrink.{0} F)
  exact (rotaExcludedMinorConjectureFor_congr (Shrink.ringEquiv.{0} F)).mp (h (Shrink.{0} F))

/-- Universe-polymorphic characterization of `RotaExcludedMinorConjectureFor F`. -/
theorem rotaExcludedMinorConjectureFor_iff_forall_finite.{u, v}
    (F : Type v) [Field F] :
    RotaExcludedMinorConjectureFor F ↔
      ∃ S : Finset (Σ n : ℕ, {M : Matroid (Fin n) // M.E = Set.univ}),
        ∀ {α : Type u} (M : Matroid α) [M.Finite],
          IsExcludedMinorOf (fun {_} N ↦ N.IsRepresentableOver F) M →
            ∃ s ∈ S, M.IsIso s.2.val where
  mp := fun ⟨S, hS⟩ ↦ ⟨S, fun {α} M _ hM ↦ by
    obtain ⟨n, M₀, _, hIso⟩ := exists_iso_fin_univ M
    obtain ⟨s, hsS, hsIso⟩ := hS M₀ (isExcludedMinorOf_isRepresentableOver_of_isIso hIso hM)
    exact ⟨s, hsS, hIso.trans hsIso⟩⟩
  mpr := fun ⟨S, hS⟩ ↦ ⟨S, fun {α} M _ hM ↦ by
    let M' : Matroid (ULift.{u} α) := M.mapEquiv Equiv.ulift.symm
    have hIso : M.IsIso M' := ⟨Iso.ofEquiv rfl⟩
    have _ : M'.Finite := ⟨by rw [mapEquiv_ground_eq]; exact M.ground_finite.image _⟩
    obtain ⟨s, hsS, hsIso⟩ := hS M' (isExcludedMinorOf_isRepresentableOver_of_isIso hIso hM)
    exact ⟨s, hsS, hIso.trans hsIso⟩⟩

/-- Bounded-cardinality characterization: `RotaExcludedMinorConjectureFor F` holds iff ground-set
sizes of finite excluded minors for `F` are uniformly bounded. -/
theorem rotaExcludedMinorConjectureFor_iff_bddAbove_ncard.{u, v}
    (F : Type v) [Field F] :
    RotaExcludedMinorConjectureFor F ↔
      ∃ N : ℕ, ∀ {α : Type u} (M : Matroid α) [M.Finite],
        IsExcludedMinorOf (fun {_} K ↦ K.IsRepresentableOver F) M → M.E.ncard ≤ N := by
  classical
  rw [rotaExcludedMinorConjectureFor_iff_forall_finite.{u, v}]
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨S.sup (fun s ↦ s.1), fun {α} M _ hM ↦ ?_⟩, fun ⟨N, hN⟩ ↦ ?_⟩
  · obtain ⟨s, hsS, ⟨e⟩⟩ := hS M hM
    have h1 := e.ncard_image Subset.rfl
    rw [e.image_ground, s.2.property, ncard_univ, Nat.card_fin] at h1
    rw [← h1]; exact Finset.le_sup (f := fun t ↦ t.1) hsS
  · let pool : Finset (Σ n : ℕ, {M : Matroid (Fin n) // M.E = Set.univ}) :=
      (Finset.range (N + 1)).biUnion fun k ↦
        have _ : Finite (Matroid (Fin k)) := finite_matroid_fin k
        (Set.toFinite (Set.univ : Set {M : Matroid (Fin k) // M.E = Set.univ})).toFinset.image
          (fun x ↦ ⟨k, x⟩)
    refine ⟨pool, fun {α} M _ hM ↦ ?_⟩
    obtain ⟨k, M₀, hE, ⟨e⟩⟩ := exists_iso_fin_univ M
    have h1 := e.ncard_image Subset.rfl
    rw [e.image_ground, hE, ncard_univ, Nat.card_fin] at h1
    exact ⟨⟨k, ⟨M₀, hE⟩⟩, Finset.mem_biUnion.mpr ⟨k,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (h1 ▸ hN M hM)),
      Finset.mem_image.mpr ⟨⟨M₀, hE⟩, by simp, rfl⟩⟩, ⟨e⟩⟩

/-- Finite-obstruction characterization: `RotaExcludedMinorConjectureFor F` holds iff there is a
finite list `S` of excluded minors for `F` characterizing `F`-representability by absence of
isomorphic minors. -/
theorem rotaExcludedMinorConjectureFor_iff_exists_finset_hasIsoMinor.{u, v}
    (F : Type v) [Field F] :
    RotaExcludedMinorConjectureFor F ↔
      ∃ S : Finset (Σ n : ℕ, {M : Matroid (Fin n) // M.E = Set.univ}),
        (∀ s ∈ S, IsExcludedMinorOf (fun {_} K ↦ K.IsRepresentableOver F) s.2.val) ∧
        ∀ {α : Type u} (M : Matroid α) [M.Finite],
          M.IsRepresentableOver F ↔ ∀ s ∈ S, ¬ M.HasIsoMinor s.2.val := by
  classical
  rw [rotaExcludedMinorConjectureFor_iff_forall_finite.{u, v}]
  constructor
  · rintro ⟨S, hS⟩
    let S' := S.filter fun s ↦ IsExcludedMinorOf (fun {_} K ↦ K.IsRepresentableOver F) s.2.val
    refine ⟨S', fun s hs ↦ (Finset.mem_filter.mp hs).2, fun {α} M _ ↦
      ⟨fun hM s hs hmin ↦ (Finset.mem_filter.mp hs).2.1 (hM.of_hasIsoMinor hmin),
       fun hno ↦ by_contra fun hnot ↦ ?_⟩⟩
    have hmc : IsMinorClosedClass (fun {γ : Type u} (K : Matroid γ) ↦
        K.IsRepresentableOver F) := isMinorClosedClass_isRepresentableOver F
    obtain ⟨N, hNM, hNex⟩ := hmc.exists_isExcludedMinorOf_of_not.mp hnot
    have _ : N.Finite := ⟨M.ground_finite.subset hNM.subset⟩
    obtain ⟨s, hsS, hIso⟩ := hS N hNex
    exact hno s (Finset.mem_filter.mpr
      ⟨hsS, isExcludedMinorOf_isRepresentableOver_of_isIso hIso hNex⟩) ⟨N, hNM, hIso⟩
  · rintro ⟨S, hSex, hchar⟩
    refine ⟨S, fun {α} M _ hM ↦ ?_⟩
    have hnot : ¬ ∀ s ∈ S, ¬ M.HasIsoMinor s.2.val := fun hno ↦ hM.1 ((hchar M).mpr hno)
    push Not at hnot
    obtain ⟨s, hsS, N, hNM, hIso⟩ := hnot
    by_cases hEq : N = M
    · exact ⟨s, hsS, hEq ▸ hIso⟩
    · exact False.elim ((hSex s hsS).1 (hIso.isRepresentableOver_iff.mp (hM.2 hNM hEq)))

/-- **Unconditional Base Case (under standard Lean axioms) of Rota's Conjecture**: `ZMod 2`
  satisfies
`RotaExcludedMinorConjectureFor`, with unique excluded minor `unif 2 4` ($U_{2,4}$). -/
theorem rotaExcludedMinorConjectureFor_zmod_two : RotaExcludedMinorConjectureFor (ZMod 2) :=
  ⟨{⟨4, ⟨unif 2 4, unif_ground 2 4⟩⟩}, fun _ _ hM ↦
    ⟨⟨4, ⟨unif 2 4, unif_ground 2 4⟩⟩, Finset.mem_singleton_self _,
      isExcludedMinorOf_isBinary_iff.mp hM⟩⟩

end RotaConjecture

/-! ### 5. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- The Fano plane $\mathrm{PG}(2, 2)$ has exactly `7` points. -/
theorem projPlaneMatroid_zmod_two_ncard : (projPlaneMatroid (ZMod 2)).E.ncard = 7 := by
  rw [projPlaneMatroid_fintype_card_ground, ZMod.card]; norm_num

/-- The projective plane $\mathrm{PG}(2, 3)$ has exactly `13` points. -/
theorem projPlaneMatroid_zmod_three_ncard : (projPlaneMatroid (ZMod 3)).E.ncard = 13 := by
  rw [projPlaneMatroid_fintype_card_ground, ZMod.card]; norm_num

/-- Separation witness: $\mathrm{PG}(2, 2)$ is representable over `ZMod 2` and NOT over `ZMod 3`. -/
theorem not_isRepresentableOver_projPlaneMatroid_zmod_two_zmod_three :
    (projPlaneMatroid (ZMod 2)).IsRepresentableOver (ZMod 2) ∧
      ¬ (projPlaneMatroid (ZMod 2)).IsRepresentableOver (ZMod 3) :=
  ⟨projPlaneMatroid_isRepresentableOver (ZMod 2),
    not_isRepresentableOver_projPlaneMatroid_of_ringChar_ne (by rw [ZMod.ringChar_zmod_n]; decide)⟩

/-- Separation witness: $\mathrm{PG}(2, 2)$ is NOT representable over `ℚ`. -/
theorem not_isRepresentableOver_projPlaneMatroid_zmod_two_rat :
    ¬ (projPlaneMatroid (ZMod 2)).IsRepresentableOver ℚ :=
  not_isRepresentableOver_projPlaneMatroid_of_charZero

/-- Separation witness: $\mathrm{PG}(2, 3)$ is representable over `ZMod 3` and NOT binary. -/
theorem not_isBinary_projPlaneMatroid_zmod_three :
    (projPlaneMatroid (ZMod 3)).IsRepresentableOver (ZMod 3) ∧
      ¬ (projPlaneMatroid (ZMod 3)).IsBinary :=
  ⟨projPlaneMatroid_isRepresentableOver (ZMod 3),
    not_isRepresentableOver_projPlaneMatroid_of_ringChar_ne (by rw [ZMod.ringChar_zmod_n]; decide)⟩

/-- Combined witness: $\mathrm{PG}(2, 2) \oplus \mathrm{PG}(2, 2)$ is representable over `ZMod 2`,
while the `20`-element matroid $\mathrm{PG}(2, 2) \oplus \mathrm{PG}(2, 3)$ is not representable
over any division ring `L`. -/
theorem exists_finite_projPlane_sum_not_representable :
    ((projPlaneMatroid (ZMod 2)).sum (projPlaneMatroid (ZMod 2))).IsRepresentableOver (ZMod 2) ∧
      ((projPlaneMatroid (ZMod 2)).sum (projPlaneMatroid (ZMod 3))).E.ncard = 20 ∧
      ∀ (L : Type*) [DivisionRing L],
        ¬ ((projPlaneMatroid (ZMod 2)).sum (projPlaneMatroid (ZMod 3))).IsRepresentableOver L := by
  refine ⟨isRepresentableOver_sum_projPlaneMatroid_self, ?_, fun L _ ↦
    not_isRepresentableOver_sum_projPlaneMatroid (p := 2) (q := 3) (by decide) L⟩
  rw [sum_ground, ncard_union_eq (Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      rcases h₁ with ⟨_, _, rfl⟩; rcases h₂ with ⟨_, _, h⟩; cases h)
    ((projPlaneMatroid (ZMod 2)).ground_finite.image _)
    ((projPlaneMatroid (ZMod 3)).ground_finite.image _),
    ncard_image_of_injective _ Sum.inl_injective, ncard_image_of_injective _ Sum.inr_injective,
    projPlaneMatroid_zmod_two_ncard, projPlaneMatroid_zmod_three_ncard]

end Witnesses

end Matroid
