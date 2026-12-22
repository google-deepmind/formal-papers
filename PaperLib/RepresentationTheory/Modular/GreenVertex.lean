module

public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType
public import PaperLib.RepresentationTheory.Induction.RelativeProjectivity
public import PaperLib.RingTheory.Artinian.ProjectiveFree
public import Mathlib.RingTheory.Henselian
public import TauCeti.CategoryTheory.Preadditive.Indecomposable
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.TwoSidedIdeal.BigOperators
import TauCeti.Algebra.MonoidAlgebra.LocalRing
import TauCeti.RepresentationTheory.FiniteIndex
import TauCeti.RepresentationTheory.Induction.Mackey.Basic
import TauCeti.RepresentationTheory.Induction.TrivialSubgroup
import TauCeti.RepresentationTheory.NormSplit.Basic
import TauCeti.RingTheory.KrullSchmidt.Henselian

/-!
# Green Vertices, Rosenberg's Lemma, and the Stable Endomorphism Algebra

Rosenberg's lemma for two-sided ideals of local rings, Fitting–Henselian local endomorphism ring
criteria in `Rep k G`, relative trace endomorphism ideals `Rep.relTraceEndIdeal H M` and Mackey
ideal product inclusions, Green vertices `Rep.IsGreenVertex P M` with Green's $p$-group theorem and
Green–Rosenberg subconjugacy/uniqueness, and the projective endomorphism ideal
`Rep.projectiveEndIdeal M` and stable endomorphism ring `Rep.StableEnd M`.

## Main declarations

- `IsLocalRing.exists_eq_top_of_sum_eq_one_twoSidedIdeal`, `Rep.endRingEquivAsModuleEnd`,
  `Rep.indecomposable_iff_isLocalRing_end_of_henselianRing`: Rosenberg's lemma and local `End M`.
- `Rep.relTraceEndIdeal`, `Rep.isRelProjective_of_le_of_isUnit_relIndex`,
  `Rep.mul_mem_iSup_relTraceEndIdeal`, `Rep.isRelProjective_bot_iff_projective`: trace ideals.
- `Subgroup.IsStrictSubconjugate`, `Rep.IsGreenVertex`, `Rep.IsGreenVertex.isPGroup`,
  `Rep.IsGreenVertex.iff_isConjugate`, `Rep.StableEnd.isLocalRing`: Green vertices & `StableEnd`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped MonoidAlgebra Pointwise

namespace IsLocalRing
section RosenbergLemma
variable {E : Type*} [Ring E] [IsLocalRing E]

/-- **Rosenberg's lemma**: `∑ j ∈ s, a j = 1` with `a j ∈ I j` gives `∃ j ∈ s, I j = ⊤`. -/
theorem exists_eq_top_of_sum_eq_one_twoSidedIdeal {ι : Type*} (s : Finset ι)
    (I : ι → TwoSidedIdeal E) (a : ι → E) (ha : ∀ j ∈ s, a j ∈ I j) (hsum : ∑ j ∈ s, a j = 1) :
    ∃ j ∈ s, I j = ⊤ := by
  obtain ⟨j, hj, ⟨u, hu⟩⟩ := IsLocalRing.exists_of_isUnit_sum (hsum.symm ▸ isUnit_one)
  exact ⟨j, hj, (I j).one_mem_iff.mp ((by rw [← hu, Units.inv_mul] : ↑u⁻¹ * a j = 1) ▸
    (I j).mul_mem_left _ _ (ha j hj))⟩

/-- **Rosenberg's lemma** (binary join form): in a local ring `E`, `I ⊔ J = ⊤ → I = ⊤ ∨ J = ⊤`. -/
theorem eq_top_or_eq_top_of_sup_twoSidedIdeal_eq_top {I J : TwoSidedIdeal E} (h : I ⊔ J = ⊤) :
    I = ⊤ ∨ J = ⊤ := by
  rcases TwoSidedIdeal.mem_sup.mp (h ▸ TwoSidedIdeal.mem_top E : (1 : E) ∈ I ⊔ J) with
    ⟨y, hy, z, hz, hyz⟩
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hyz with ⟨u, hu⟩ | ⟨u, hu⟩
  · exact Or.inl (I.one_mem_iff.mp ((by rw [← hu, Units.inv_mul] : ↑u⁻¹ * y = 1) ▸
      I.mul_mem_left _ _ hy))
  · exact Or.inr (J.one_mem_iff.mp ((by rw [← hu, Units.inv_mul] : ↑u⁻¹ * z = 1) ▸
      J.mul_mem_left _ _ hz))

/-- **Rosenberg's lemma** (`Finset` supremum): if `⨆ j ∈ s, I j = ⊤`, then `∃ j ∈ s, I j = ⊤`. -/
theorem exists_eq_top_of_iSup_twoSidedIdeal_eq_top {ι : Type*} (s : Finset ι)
    (I : ι → TwoSidedIdeal E) (h : (⨆ j ∈ s, I j) = ⊤) : ∃ j ∈ s, I j = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot] at h
    exact absurd ((TwoSidedIdeal.one_mem_iff ⊥).mpr h) (by simp)
  | insert k t _ ih =>
    rcases eq_top_or_eq_top_of_sup_twoSidedIdeal_eq_top (by rwa [Finset.iSup_insert] at h) with
      hk | ht
    · exact ⟨k, Finset.mem_insert_self k t, hk⟩
    · obtain ⟨j, hjt, hj⟩ := ih ht; exact ⟨j, Finset.mem_insert_of_mem hjt, hj⟩

/-- **Rosenberg's lemma** (`[Finite ι]` supremum): if `⨆ j : ι, I j = ⊤`, then `∃ j, I j = ⊤`. -/
theorem exists_eq_top_of_iSup_twoSidedIdeal_eq_top_of_finite {ι : Type*} [Finite ι]
    (I : ι → TwoSidedIdeal E) (h : (⨆ j : ι, I j) = ⊤) : ∃ j : ι, I j = ⊤ := by
  cases nonempty_fintype ι
  obtain ⟨j, _, hj⟩ := exists_eq_top_of_iSup_twoSidedIdeal_eq_top Finset.univ I (by simpa using h)
  exact ⟨j, hj⟩

end RosenbergLemma
end IsLocalRing

namespace Subgroup
section StrictSubconjugacy
variable {G : Type*} [Group G]

/-- Pointwise conjugation by `g : G` preserves finite index of subgroups. -/
instance finiteIndex_conj_smul (g : G) (H : Subgroup G) [H.FiniteIndex] :
    (MulAut.conj g • H : Subgroup G).FiniteIndex := by
  rw [Subgroup.pointwise_smul_def H]
  exact Subgroup.FiniteIndex.map_of_surjective H (MulAut.conj g).surjective

/-- Strict `G`-subconjugacy (`H₁ ≺_G H₂`): `IsSubconjugate H₁ H₂ ∧ ¬ IsConjugate H₁ H₂`. -/
def IsStrictSubconjugate (H₁ H₂ : Subgroup G) : Prop := IsSubconjugate H₁ H₂ ∧ ¬ IsConjugate H₁ H₂

theorem isStrictSubconjugate_def (H₁ H₂ : Subgroup G) :
    IsStrictSubconjugate H₁ H₂ = (IsSubconjugate H₁ H₂ ∧ ¬ IsConjugate H₁ H₂) := rfl

@[simp, grind =] theorem isStrictSubconjugate_iff {H₁ H₂ : Subgroup G} :
    IsStrictSubconjugate H₁ H₂ ↔ IsSubconjugate H₁ H₂ ∧ ¬ IsConjugate H₁ H₂ := Iff.rfl

/-- Strict subconjugacy is irreflexive. -/
theorem IsStrictSubconjugate.irrefl (H : Subgroup G) : ¬ IsStrictSubconjugate H H :=
  fun h ↦ h.2 (isConjugate_refl H)

/-- A subgroup subconjugate to a finite subgroup is finite. -/
theorem IsSubconjugate.finite {H₁ H₂ : Subgroup G} [Finite H₂]
    (h : IsSubconjugate H₁ H₂) : Finite H₁ := by
  rcases isSubconjugate_iff.mp h with ⟨g, hg⟩
  have : Finite (MulAut.conj g • H₁ : Subgroup G) :=
    Finite.of_injective (Subgroup.inclusion hg) (Subgroup.inclusion_injective hg)
  exact Finite.of_equiv _ (Subgroup.equivSMul (MulAut.conj g) H₁).symm.toEquiv

/-- Subconjugacy into a finite subgroup is monotone with respect to `Nat.card`. -/
theorem IsSubconjugate.card_le {H₁ H₂ : Subgroup G} [Finite H₂]
    (h : IsSubconjugate H₁ H₂) : Nat.card H₁ ≤ Nat.card H₂ := by
  rcases isSubconjugate_iff.mp h with ⟨g, hg⟩
  rw [← (IsConjugate.card_eq (isConjugate_iff.mpr ⟨g, rfl⟩)).symm]
  exact Subgroup.card_le_of_le hg

/-- Any subgroup subconjugate to `⊥` is trivial. -/
theorem IsSubconjugate.eq_bot {H : Subgroup G} (h : IsSubconjugate H ⊥) : H = ⊥ := by
  rcases isSubconjugate_iff.mp h with ⟨g, hg⟩
  calc H = MulAut.conj g⁻¹ • (MulAut.conj g • H) := by simp [← mul_smul]
    _ = ⊥ := by rw [le_bot_iff.mp hg]; simp

/-- Strict subconjugacy into a finite subgroup strictly decreases `Nat.card`. -/
theorem IsStrictSubconjugate.card_lt {H₁ H₂ : Subgroup G} [Finite H₂]
    (h : IsStrictSubconjugate H₁ H₂) : Nat.card H₁ < Nat.card H₂ := by
  rcases isSubconjugate_iff.mp h.1 with ⟨g, hg⟩
  rw [← (IsConjugate.card_eq (isConjugate_iff.mpr ⟨g, rfl⟩)).symm]
  refine lt_of_le_of_ne (Subgroup.card_le_of_le hg) fun heq ↦ h.2 ?_
  exact isConjugate_iff.mpr ⟨g, Subgroup.eq_of_le_of_card_ge hg heq.ge⟩

/-- Mutually `G`-subconjugate subgroups with `[Finite H₂]` are `G`-conjugate. -/
theorem isConjugate_of_isSubconjugate_antisymm {H₁ H₂ : Subgroup G} [Finite H₂]
    (h₁₂ : IsSubconjugate H₁ H₂) (h₂₁ : IsSubconjugate H₂ H₁) : IsConjugate H₁ H₂ := by
  by_contra hnc
  have : Finite H₁ := h₁₂.finite
  exact lt_asymm (IsStrictSubconjugate.card_lt ⟨h₁₂, hnc⟩)
    (IsStrictSubconjugate.card_lt ⟨h₂₁, fun hc ↦ hnc (isConjugate_symm hc)⟩)

/-- Strict subconjugacy is asymmetric when the target subgroup is finite. -/
theorem IsStrictSubconjugate.asymm_of_finite {H₁ H₂ : Subgroup G} [Finite H₂]
    (h : IsStrictSubconjugate H₁ H₂) : ¬ IsStrictSubconjugate H₂ H₁ :=
  fun h' ↦ h.2 (isConjugate_of_isSubconjugate_antisymm h.1 h'.1)

/-- Strict subconjugacy is transitive when the outer subgroup is finite. -/
theorem IsStrictSubconjugate.trans_of_finite {H₁ H₂ H₃ : Subgroup G} [Finite H₃]
    (h₁₂ : IsStrictSubconjugate H₁ H₂) (h₂₃ : IsStrictSubconjugate H₂ H₃) :
    IsStrictSubconjugate H₁ H₃ := by
  refine ⟨isSubconjugate_trans h₁₂.1 h₂₃.1, fun hc ↦ ?_⟩
  have : Finite H₂ := h₂₃.1.finite
  exact (lt_trans h₁₂.card_lt h₂₃.card_lt).ne hc.card_eq

end StrictSubconjugacy
end Subgroup

namespace Rep
universe u v w
noncomputable section

section LocalEndomorphismRings
variable {k : Type u} {G : Type v} [CommRing k] [Group G]

/-- Over Noetherian `k`, `M ⟶ N` in `Rep k G` is `k`-finite when `M` and `N` are `k`-finite. -/
instance instModuleFiniteHom [IsNoetherianRing k] (M N : Rep.{w} k G)
    [Module.Finite k M] [Module.Finite k N] : Module.Finite k (M ⟶ N) :=
  have : IsNoetherian k N := isNoetherian_of_isNoetherianRing_of_finite k N
  Module.Finite.equiv (Rep.homLinearEquiv M N).symm

/-- Canonical ring isomorphism identifying `End M` with `Module.End k[G] M.ρ.asModule`. -/
def endRingEquivAsModuleEnd (M : Rep.{w} k G) : End M ≃+* Module.End k[G] M.ρ.asModule :=
  ({ toFun := fun f : End M ↦ f.asHom.hom, invFun := fun φ ↦ End.of (Rep.ofHom φ),
     left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
     map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl } :
    End M ≃+* M.ρ.IntertwiningMap M.ρ).trans
    (Representation.IntertwiningMap.equivAlgEnd M.ρ).toRingEquiv

theorem endRingEquivAsModuleEnd_def (M : Rep.{w} k G) :
    endRingEquivAsModuleEnd M =
      ({ toFun := fun f : End M ↦ f.asHom.hom, invFun := fun φ ↦ End.of (Rep.ofHom φ),
         left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
         map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl } :
        End M ≃+* M.ρ.IntertwiningMap M.ρ).trans
        (Representation.IntertwiningMap.equivAlgEnd M.ρ).toRingEquiv := rfl

/-- Evaluating `Rep.endRingEquivAsModuleEnd M f` via `asModuleEquiv` recovers `f.asHom.hom`. -/
theorem endRingEquivAsModuleEnd_apply_apply (M : Rep.{w} k G) (f : End M) (m : M.ρ.asModule) :
    M.ρ.asModuleEquiv (endRingEquivAsModuleEnd M f m) = f.asHom.hom (M.ρ.asModuleEquiv m) := by
  change M.ρ.asModuleEquiv ((Representation.IntertwiningMap.equivLinearMapAsModule M.ρ M.ρ)
    f.asHom.hom m) = _; rfl

/-- `M : Rep k G` is indecomposable iff `TauCeti.IsIndecomposableModule k[G] M.ρ.asModule`. -/
theorem indecomposable_iff_isIndecomposableModule_asModule (M : Rep.{w} k G) :
    Indecomposable M ↔ TauCeti.IsIndecomposableModule k[G] M.ρ.asModule := by
  rw [TauCeti.indecomposable_iff_idempotent_eq_zero_or_id,
    TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isIdempotentElem,
    Rep.isZero_iff, not_subsingleton_iff_nontrivial, M.ρ.asModuleEquiv.toEquiv.nontrivial_congr]
  refine and_congr_right fun _ ↦ ⟨fun h f hf ↦ ?_, fun h e he ↦ ?_⟩
  · let φ := endRingEquivAsModuleEnd M
    have hmul : φ.symm f * φ.symm f = φ.symm f := by rw [← φ.symm.map_mul, hf.eq]
    rcases h (φ.symm f).asHom (congrArg End.asHom hmul) with h0 | h1
    · exact Or.inl (by simpa [End.ext h0] using (φ.apply_symm_apply f).symm)
    · exact Or.inr (by simpa [End.ext h1] using (φ.apply_symm_apply f).symm)
  · let φ := endRingEquivAsModuleEnd M
    rcases h (φ (End.of e)) ((φ.map_mul _ _).symm.trans (congrArg φ (End.ext he))) with h0 | h1
    · exact Or.inl (congrArg End.asHom (φ.injective (h0.trans (map_zero _).symm)))
    · exact Or.inr (congrArg End.asHom (φ.injective (h1.trans (map_one _).symm)))

/-- **Fitting's lemma in `Rep k G`** (Artinian `k`): `Indecomposable M ↔ IsLocalRing (End M)`. -/
theorem indecomposable_iff_isLocalRing_end_of_isArtinianRing [IsArtinianRing k]
    (M : Rep.{w} k G) [Module.Finite k M] : Indecomposable M ↔ IsLocalRing (End M) :=
  ⟨fun hM ↦ TauCeti.isLocalRing_end_of_indecomposable (R := k) hM,
   fun _ ↦ TauCeti.indecomposable_of_isLocalRing_end⟩

/-- **Fitting's lemma in `Rep K G`** (field `K`): `Indecomposable M ↔ IsLocalRing (End M)`. -/
theorem indecomposable_iff_isLocalRing_end_of_field {K : Type u} [Field K]
    (M : Rep.{w} K G) [Module.Finite K M] : Indecomposable M ↔ IsLocalRing (End M) :=
  indecomposable_iff_isLocalRing_end_of_isArtinianRing M

/-- **Henselian local endomorphism theorem**: over Henselian local `k`, `k`-finite `M : Rep k G`
satisfies `Indecomposable M ↔ IsLocalRing (End M)`. -/
theorem indecomposable_iff_isLocalRing_end_of_henselianRing [IsLocalRing k]
    [HenselianRing k (maximalIdeal k)] (M : Rep.{w} k G) [Module.Finite k M] :
    Indecomposable M ↔ IsLocalRing (End M) := by
  refine ⟨fun hM ↦ ?_, fun _ ↦ TauCeti.indecomposable_of_isLocalRing_end⟩
  have hInd := (indecomposable_iff_isIndecomposableModule_asModule M).mp hM
  have : IsLocalRing (Module.End k[G] M.ρ.asModule) :=
    TauCeti.isLocalRing_end_of_isIndecomposable_of_henselianRing k hInd
  exact (endRingEquivAsModuleEnd M).symm.isLocalRing

/-- **Complete local endomorphism theorem**: over adically complete local `k`, `k`-finite
`M : Rep k G` satisfies `Indecomposable M ↔ IsLocalRing (End M)`. -/
theorem indecomposable_iff_isLocalRing_end_of_isAdicComplete [IsLocalRing k]
    [IsAdicComplete (maximalIdeal k) k] (M : Rep.{w} k G) [Module.Finite k M] :
    Indecomposable M ↔ IsLocalRing (End M) :=
  indecomposable_iff_isLocalRing_end_of_henselianRing M

end LocalEndomorphismRings

section RelTraceEndIdeal
variable {k : Type u} {G : Type v} [CommRing k] [Group G]

/-- Two-sided ideal `End_{G, H}(M) ≤ End M` of relative traces `Rep.relTrace H φ`. -/
def relTraceEndIdeal (H : Subgroup G) [H.FiniteIndex] (M : Rep.{w} k G) : TwoSidedIdeal (End M) :=
  .mk' {f | ∃ φ : Rep.res H.subtype M ⟶ Rep.res H.subtype M, Rep.relTrace H φ = f.asHom}
    ⟨0, by simp⟩ (fun {_ _} ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ ↦ ⟨φ₁ + φ₂, by rw [map_add, h₁, h₂]; rfl⟩)
    (fun {_} ⟨φ, h⟩ ↦ ⟨-φ, by rw [map_neg, h]; rfl⟩)
    (fun {x _} ⟨φ, h⟩ ↦ ⟨φ ≫ (Rep.resFunctor _).map x.asHom, by rw [Rep.relTrace_comp_res, h]; rfl⟩)
    (fun {_ y} ⟨φ, h⟩ ↦ ⟨(Rep.resFunctor _).map y.asHom ≫ φ, by rw [Rep.relTrace_res_comp, h]; rfl⟩)

theorem relTraceEndIdeal_def (H : Subgroup G) [H.FiniteIndex] (M : Rep.{w} k G) :
    relTraceEndIdeal H M = .mk'
      {f | ∃ φ : Rep.res H.subtype M ⟶ Rep.res H.subtype M, Rep.relTrace H φ = f.asHom}
      ⟨0, by simp⟩ (fun {_ _} ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ ↦ ⟨φ₁ + φ₂, by rw [map_add, h₁, h₂]; rfl⟩)
      (fun {_} ⟨φ, h⟩ ↦ ⟨-φ, by rw [map_neg, h]; rfl⟩)
      (fun {x _} ⟨φ, h⟩ ↦ ⟨φ ≫ (Rep.resFunctor _).map x.asHom, by
        rw [Rep.relTrace_comp_res, h]; rfl⟩)
      (fun {_ y} ⟨φ, h⟩ ↦ ⟨(Rep.resFunctor _).map y.asHom ≫ φ, by
        rw [Rep.relTrace_res_comp, h]; rfl⟩) := rfl

@[simp, grind =] theorem mem_relTraceEndIdeal_iff {H : Subgroup G} [H.FiniteIndex]
    {M : Rep.{w} k G} {f : End M} : f ∈ relTraceEndIdeal H M ↔
      ∃ φ : Rep.res H.subtype M ⟶ Rep.res H.subtype M, Rep.relTrace H φ = f.asHom :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ f

/-- `(1 : End M) ∈ Rep.relTraceEndIdeal H M` iff `∃ φ, Rep.relTrace H φ = 𝟙 M`. -/
theorem one_mem_relTraceEndIdeal_iff (H : Subgroup G) [H.FiniteIndex] (M : Rep.{w} k G) :
    (1 : End M) ∈ relTraceEndIdeal H M ↔
      ∃ φ : Rep.res H.subtype M ⟶ Rep.res H.subtype M, Rep.relTrace H φ = 𝟙 M :=
  mem_relTraceEndIdeal_iff

/-- `Rep.relTraceEndIdeal H M = ⊤` iff `∃ φ, Rep.relTrace H φ = 𝟙 M`. -/
theorem relTraceEndIdeal_eq_top_iff (H : Subgroup G) [H.FiniteIndex] (M : Rep.{w} k G) :
    relTraceEndIdeal H M = ⊤ ↔
      ∃ φ : Rep.res H.subtype M ⟶ Rep.res H.subtype M, Rep.relTrace H φ = 𝟙 M :=
  (TwoSidedIdeal.one_mem_iff (relTraceEndIdeal H M)).symm.trans (one_mem_relTraceEndIdeal_iff H M)

/-- **Higman's trace-ideal criterion**: `M.IsRelProjective H ↔ Rep.relTraceEndIdeal H M = ⊤`. -/
theorem isRelProjective_iff_relTraceEndIdeal_eq_top (H : Subgroup G) [H.FiniteIndex]
    (M : Rep.{max u v w} k G) : M.IsRelProjective H ↔ relTraceEndIdeal H M = ⊤ :=
  Rep.isRelProjective_iff_exists_relTrace_eq_id.trans (relTraceEndIdeal_eq_top_iff H M).symm

/-- **Gaschütz relative-index descent**: for `Q ≤ P ≤ G` with `IsUnit (Q.relIndex P : k)`,
`M.IsRelProjective P → M.IsRelProjective Q`. -/
theorem isRelProjective_of_le_of_isUnit_relIndex {Q P : Subgroup G} (hQP : Q ≤ P)
    [P.FiniteIndex] [(Q.subgroupOf P).FiniteIndex] (hu : IsUnit (Q.relIndex P : k))
    {M : Rep.{max u v w} k G} (hP : M.IsRelProjective P) : M.IsRelProjective Q := by
  let _ : Q.FiniteIndex := Subgroup.finiteIndex_of_finiteIndex_subgroupOf Q P
  obtain ⟨u, hu_eq⟩ := hu
  obtain ⟨ψ, hψ⟩ := Rep.isRelProjective_iff_exists_relTrace_eq_id.mp hP
  let ψQ : Rep.res Q.subtype M ⟶ Rep.res Q.subtype M :=
    (↑u⁻¹ : k) • Rep.ofHom ⟨ψ.hom.toLinearMap, fun x ↦ by
      ext m; exact Rep.hom_comm_apply ψ ⟨x.val, hQP x.property⟩ m⟩
  refine Rep.isRelProjective_iff_exists_relTrace_eq_id.mpr ⟨ψQ, ?_⟩
  rw [← Rep.relTrace_relTrace hQP ψQ]
  have hres : Rep.resSubgroupOf hQP ψQ =
      (↑u⁻¹ : k) • (Rep.resFunctor (Q.subgroupOf P).subtype).map ψ :=
    Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl))
  have hcard : (Q.subgroupOf P).index = Q.relIndex P := rfl
  rw [hres, map_smul, Rep.relTrace_res, hcard, ← Nat.cast_smul_eq_nsmul k, smul_smul, ← hu_eq,
    Units.inv_mul, one_smul, hψ]

private def conjResHom (g : G) {H : Subgroup G} {X Y : Rep.{w} k G}
    (φ : Rep.res H.subtype X ⟶ Rep.res H.subtype Y) :
    Rep.res (MulAut.conj g • H).subtype X ⟶ Rep.res (MulAut.conj g • H).subtype Y :=
  Rep.ofHom ⟨Y.ρ g ∘ₗ φ.hom.toLinearMap ∘ₗ X.ρ g⁻¹, fun u ↦ by
    ext x
    simp only [LinearMap.comp_apply, Rep.res_obj_ρ, MonoidHom.comp_apply, Subgroup.coe_subtype,
      Representation.IntertwiningMap.toLinearMap_apply]
    have hcomm := Rep.hom_comm_apply φ ⟨g⁻¹ * (u : G) * g,
      (TauCeti.mem_conj_smul g H u).mp u.property⟩ (X.ρ g⁻¹ x)
    simp only [Rep.res_obj_ρ, MonoidHom.comp_apply, Subgroup.coe_subtype] at hcomm
    have hm1 : X.ρ g⁻¹ (X.ρ (u : G) x) = X.ρ (g⁻¹ * (u : G) * g) (X.ρ g⁻¹ x) := by
      simp only [← mul_apply_eq_comp, ← map_mul]; group
    have hm2 : Y.ρ g (Y.ρ (g⁻¹ * (u : G) * g) (φ.hom (X.ρ g⁻¹ x))) =
        Y.ρ (u : G) (Y.ρ g (φ.hom (X.ρ g⁻¹ x))) := by
      simp only [← mul_apply_eq_comp, ← map_mul]; group
    rw [hm1, hcomm, hm2]⟩

/-- Conjugation transport of relative projectivity (for arbitrary subgroups `H ≤ G`). -/
theorem IsRelProjective.conj_smul {H : Subgroup G} {M : Rep.{max u v w} k G} (g : G)
    (hM : M.IsRelProjective H) : M.IsRelProjective (MulAut.conj g • H) := by
  rw [Rep.isRelProjective_iff_forall_lifting] at hM ⊢
  intro X Y p f ⟨sConj, hsConj⟩
  have hsub : MulAut.conj g⁻¹ • (MulAut.conj g • H) = H := by simp [← mul_smul]
  let sH : Rep.res H.subtype Y ⟶ Rep.res H.subtype X := Rep.ofHom
    ⟨(conjResHom g⁻¹ sConj).hom.toLinearMap, fun h ↦ by
      ext y; exact Rep.hom_comm_apply (conjResHom g⁻¹ sConj) ⟨h.val, hsub.symm ▸ h.property⟩ y⟩
  refine hM p f ⟨sH, Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun y ↦ ?_))⟩
  change p.hom (X.ρ g⁻¹ (sConj.hom (Y.ρ (g⁻¹)⁻¹ y))) = y
  rw [inv_inv, Rep.hom_comm_apply p g⁻¹]
  change Y.ρ g⁻¹ ((sConj ≫ (Rep.resFunctor (MulAut.conj g • H).subtype).map p).hom (Y.ρ g y)) = y
  rw [hsConj]; simp [← mul_apply_eq_comp, ← map_mul]

/-- Conjugating a subgroup by `g : G` preserves relative projectivity. -/
theorem isRelProjective_conj_smul_iff (g : G) (H : Subgroup G) (M : Rep.{max u v w} k G) :
    M.IsRelProjective (MulAut.conj g • H) ↔ M.IsRelProjective H :=
  ⟨fun h ↦ by simpa [← mul_smul] using h.conj_smul g⁻¹, fun h ↦ h.conj_smul g⟩

/-- Relative projectivity is preserved along `Subgroup.IsConjugate`. -/
theorem IsRelProjective.of_isConjugate {H₁ H₂ : Subgroup G} (h : Subgroup.IsConjugate H₁ H₂)
    {M : Rep.{max u v w} k G} (hM : M.IsRelProjective H₁) : M.IsRelProjective H₂ := by
  rcases Subgroup.isConjugate_iff.mp h with ⟨g, rfl⟩; exact hM.conj_smul g

/-- Relative projectivity is monotonic along `Subgroup.IsSubconjugate`. -/
theorem IsRelProjective.of_isSubconjugate {H₁ H₂ : Subgroup G} (h : Subgroup.IsSubconjugate H₁ H₂)
    {M : Rep.{max u v w} k G} (hM : M.IsRelProjective H₁) : M.IsRelProjective H₂ := by
  rcases Subgroup.isSubconjugate_iff.mp h with ⟨g, hg⟩; exact (hM.conj_smul g).mono hg

private lemma relTraceEndIdeal_congr {H₁ H₂ : Subgroup G} [H₁.FiniteIndex] [H₂.FiniteIndex]
    (h : H₁ = H₂) (M : Rep.{w} k G) : relTraceEndIdeal H₁ M = relTraceEndIdeal H₂ M := by
  subst h; congr

private lemma res_relTrace_eq_sum_mackey {P H : Subgroup G} [P.FiniteIndex] {M : Rep.{w} k G}
    (ψ : Rep.res P.subtype M ⟶ Rep.res P.subtype M)
    [Fintype (DoubleCoset.Quotient (H : Set G) (P : Set G))]
    [∀ D : DoubleCoset.Quotient (H : Set G) (P : Set G),
      ((TauCeti.mackeySubgroup D.out P H).subgroupOf H).FiniteIndex] :
    (Rep.resFunctor H.subtype).map (Rep.relTrace P ψ) =
      ∑ D : DoubleCoset.Quotient (H : Set G) (P : Set G),
        Rep.relTrace ((TauCeti.mackeySubgroup D.out P H).subgroupOf H)
          (Rep.resSubgroupOf TauCeti.mackeySubgroup_le_right
            (Rep.ofHom ⟨(conjResHom D.out ψ).hom.toLinearMap, fun u ↦ by
              ext m; exact Rep.hom_comm_apply (conjResHom D.out ψ)
                ⟨u.val, TauCeti.mackeySubgroup_le_conj u.property⟩ m⟩)) := by
  let _ := P.fintypeQuotientOfFiniteIndex
  let _ (D : DoubleCoset.Quotient (H : Set G) (P : Set G)) :=
    (TauCeti.mackeySubgroup D.out P H).subgroupOf H |>.fintypeQuotientOfFiniteIndex
  let r : DoubleCoset.Quotient (H : Set G) (P : Set G) → G := Quotient.out
  have hr : ∀ D, DoubleCoset.mk H P (r D) = D := DoubleCoset.out_eq'
  let e := TauCeti.mackeyQuotientEquiv P H r hr
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun m ↦ ?_))
  simp only [Representation.IntertwiningMap.toLinearMap_apply, Rep.sum_hom,
    Representation.IntertwiningMap.sum_apply]
  change (Rep.relTrace P ψ).hom m = _
  have hfn : (fun p : Σ D, H ⧸ (TauCeti.mackeySubgroup (r D) P H).subgroupOf H ↦
        (((p.2.out : H) : G) * r p.1 : G ⧸ P)) = e :=
    funext fun ⟨D, u⟩ ↦ ((TauCeti.mackeyQuotientEquiv_apply P H r hr ⟨D, u⟩).trans
      (TauCeti.mackeyCoset_out (r D) P H u)).symm
  rw [Rep.relTrace_eq_sum_of_bijective P _ (hfn ▸ e.bijective), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [Rep.relTrace_def]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  change M.ρ (((u.out : H) : G) * D.out) (ψ.hom (M.ρ (((u.out : H) : G) * D.out)⁻¹ m)) =
    M.ρ (u.out : G) (M.ρ D.out (ψ.hom (M.ρ D.out⁻¹ (M.ρ (u.out : G)⁻¹ m))))
  simp only [mul_inv_rev, map_mul, mul_apply_eq_comp]

/-- **Mackey relative-trace ideal product inclusion**: for finite-index subgroups `P, H ≤ G`,
products of `P`-traces and `H`-traces lie in `⨆ g, relTraceEndIdeal (MulAut.conj g • P ⊓ H) M`. -/
theorem mul_mem_iSup_relTraceEndIdeal {P H : Subgroup G} [P.FiniteIndex] [H.FiniteIndex]
    {M : Rep.{w} k G} {x y : End M}
    (hx : x ∈ relTraceEndIdeal P M) (hy : y ∈ relTraceEndIdeal H M) :
    x * y ∈ ⨆ g : G, relTraceEndIdeal (MulAut.conj g • P ⊓ H) M := by
  classical
  obtain ⟨θ, hθ⟩ := mem_relTraceEndIdeal_iff.mp hy
  obtain ⟨ψ, hψ⟩ := mem_relTraceEndIdeal_iff.mp hx
  let _ : Fintype (DoubleCoset.Quotient (H : Set G) (P : Set G)) := Fintype.ofFinite _
  have _ (D : DoubleCoset.Quotient (H : Set G) (P : Set G)) :
      ((TauCeti.mackeySubgroup D.out P H).subgroupOf H).FiniteIndex :=
    ⟨(TauCeti.instIsFiniteRelIndexMackeySubgroup D.out P H).relIndex_ne_zero⟩
  have hfinD (D : DoubleCoset.Quotient (H : Set G) (P : Set G)) :
      (TauCeti.mackeySubgroup D.out P H).FiniteIndex :=
    Subgroup.finiteIndex_of_finiteIndex_subgroupOf _ H
  let ψD (D : DoubleCoset.Quotient (H : Set G) (P : Set G)) :
      Rep.res (TauCeti.mackeySubgroup D.out P H).subtype M ⟶
        Rep.res (TauCeti.mackeySubgroup D.out P H).subtype M :=
    Rep.ofHom ⟨(conjResHom D.out ψ).hom.toLinearMap, fun u ↦ by
      ext m; exact Rep.hom_comm_apply (conjResHom D.out ψ)
        ⟨u.val, TauCeti.mackeySubgroup_le_conj u.property⟩ m⟩
  let χD (D : DoubleCoset.Quotient (H : Set G) (P : Set G)) :
      Rep.res (TauCeti.mackeySubgroup D.out P H).subtype M ⟶
        Rep.res (TauCeti.mackeySubgroup D.out P H).subtype M :=
    Rep.ofHom ⟨(ψD D).hom.toLinearMap ∘ₗ θ.hom.toLinearMap, fun u ↦ by
      ext m
      have h1 := Rep.hom_comm_apply θ ⟨u.val, TauCeti.mackeySubgroup_le_right u.property⟩ m
      have h2 := Rep.hom_comm_apply (ψD D) u (θ.hom m)
      simpa only [LinearMap.comp_apply, Rep.res_obj_ρ, MonoidHom.comp_apply, Subgroup.coe_subtype,
        Representation.IntertwiningMap.toLinearMap_apply] using
        (congrArg (ψD D).hom h1).trans h2⟩
  let fD (D : DoubleCoset.Quotient (H : Set G) (P : Set G)) : End M :=
    End.of (@Rep.relTrace k G _ _ (TauCeti.mackeySubgroup D.out P H) (hfinD D) M M (χD D))
  have hxy : x * y = ∑ D, fD D := End.ext <| by
    rw [End.mul_asHom, End.sum_asHom, ← hθ, ← hψ, ← Rep.relTrace_comp_res,
      res_relTrace_eq_sum_mackey, Preadditive.comp_sum, map_sum]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    have hstep : θ ≫ Rep.relTrace ((TauCeti.mackeySubgroup D.out P H).subgroupOf H)
        (Rep.resSubgroupOf TauCeti.mackeySubgroup_le_right (ψD D)) =
      Rep.relTrace ((TauCeti.mackeySubgroup D.out P H).subgroupOf H)
        (Rep.resSubgroupOf TauCeti.mackeySubgroup_le_right (χD D)) := by
      rw [← Rep.relTrace_res_comp]; congr 1
    rw [hstep]; exact Rep.relTrace_relTrace TauCeti.mackeySubgroup_le_right (χD D)
  rw [hxy]
  refine TwoSidedIdeal.finsetSum_mem _ Finset.univ fD fun D _ ↦ ?_
  have hmem : fD D ∈ @relTraceEndIdeal k G _ _ (TauCeti.mackeySubgroup D.out P H) (hfinD D) M :=
    (@mem_relTraceEndIdeal_iff k G _ _ _ (hfinD D) M (fD D)).mpr ⟨χD D, rfl⟩
  have hsub : MulAut.conj D.out • P ⊓ H = TauCeti.mackeySubgroup D.out P H := by
    rw [TauCeti.mackeySubgroup_def, inf_comm]
  have heq : relTraceEndIdeal (MulAut.conj D.out • P ⊓ H) M =
      @relTraceEndIdeal k G _ _ (TauCeti.mackeySubgroup D.out P H) (hfinD D) M :=
    @relTraceEndIdeal_congr k G _ _ _ _ inferInstance (hfinD D) hsub M
  exact (le_iSup (fun g : G ↦ relTraceEndIdeal (MulAut.conj g • P ⊓ H) M) D.out) (heq ▸ hmem)

/-- If `M` is relatively `P`- and `H`-projective for finite-index `P, H ≤ G`, then
`(1 : End M) ∈ ⨆ g : G, relTraceEndIdeal (MulAut.conj g • P ⊓ H) M`. -/
theorem one_mem_iSup_relTraceEndIdeal_of_isRelProjective {P H : Subgroup G}
    [P.FiniteIndex] [H.FiniteIndex] {M : Rep.{max u v w} k G}
    (hP : M.IsRelProjective P) (hH : M.IsRelProjective H) :
    (1 : End M) ∈ ⨆ g : G, relTraceEndIdeal (MulAut.conj g • P ⊓ H) M := by
  have h1P :=
    (relTraceEndIdeal P M).one_mem ((isRelProjective_iff_relTraceEndIdeal_eq_top P M).mp hP)
  have h1H :=
    (relTraceEndIdeal H M).one_mem ((isRelProjective_iff_relTraceEndIdeal_eq_top H M).mp hH)
  simpa only [mul_one] using mul_mem_iSup_relTraceEndIdeal h1P h1H

end RelTraceEndIdeal

section GreenVertices
variable {k : Type u} {G : Type v} [CommRing k] [Group G]

/-- `P ≤ G` is a **Green vertex** of `M` if `Indecomposable M` and `Minimal M.IsRelProjective P`. -/
def IsGreenVertex (P : Subgroup G) (M : Rep.{max u v w} k G) : Prop :=
  Indecomposable M ∧ Minimal (fun H : Subgroup G ↦ M.IsRelProjective H) P

theorem isGreenVertex_def (P : Subgroup G) (M : Rep.{max u v w} k G) :
    M.IsGreenVertex P = (Indecomposable M ∧ Minimal (fun H ↦ M.IsRelProjective H) P) := rfl

@[simp, grind =] theorem isGreenVertex_iff {P : Subgroup G} {M : Rep.{max u v w} k G} :
    M.IsGreenVertex P ↔ Indecomposable M ∧ Minimal (fun H ↦ M.IsRelProjective H) P := Iff.rfl

/-- A representation admitting a Green vertex is indecomposable in `Rep k G`. -/
theorem IsGreenVertex.indecomposable {P : Subgroup G} {M : Rep.{max u v w} k G}
    (hP : M.IsGreenVertex P) : Indecomposable M := hP.1

/-- Inclusion-minimality of a Green vertex `P` among relatively projective subgroups. -/
theorem IsGreenVertex.minimal {P : Subgroup G} {M : Rep.{max u v w} k G}
    (hP : M.IsGreenVertex P) : Minimal (fun H : Subgroup G ↦ M.IsRelProjective H) P := hP.2

/-- A representation is relatively projective with respect to any of its Green vertices. -/
theorem IsGreenVertex.isRelProjective {P : Subgroup G} {M : Rep.{max u v w} k G}
    (hP : M.IsGreenVertex P) : M.IsRelProjective P := hP.2.prop

/-- Minimality of a Green vertex `P`: if `Q ≤ P` and `M.IsRelProjective Q`, then `Q = P`. -/
theorem IsGreenVertex.eq_of_le_of_isRelProjective {P Q : Subgroup G} {M : Rep.{max u v w} k G}
    (hP : M.IsGreenVertex P) (hQP : Q ≤ P) (hQ : M.IsRelProjective Q) : Q = P :=
  le_antisymm hQP (hP.2.le_of_le hQ hQP)

/-- Green vertices are preserved along isomorphisms in `Rep k G`. -/
theorem IsGreenVertex.of_iso {P : Subgroup G} {M N : Rep.{max u v w} k G}
    (e : M ≅ N) (hP : M.IsGreenVertex P) : N.IsGreenVertex P :=
  ⟨hP.1.of_iso e, ⟨hP.2.prop.of_iso e, fun _ hQ hQP ↦ hP.2.le_of_le (hQ.of_iso e.symm) hQP⟩⟩

/-- Isomorphic representations in `Rep k G` have the same Green vertices. -/
theorem isGreenVertex_congr {P : Subgroup G} {M N : Rep.{max u v w} k G} (e : M ≅ N) :
    M.IsGreenVertex P ↔ N.IsGreenVertex P := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Conjugating a Green vertex `P` by `g : G` yields another Green vertex `MulAut.conj g • P`. -/
theorem IsGreenVertex.conj_smul {P : Subgroup G} {M : Rep.{max u v w} k G} (g : G)
    (hP : M.IsGreenVertex P) : M.IsGreenVertex (MulAut.conj g • P) := by
  refine ⟨hP.1, ⟨hP.2.prop.conj_smul g, fun Q hQ hQP ↦ ?_⟩⟩
  have hQ' : MulAut.conj g⁻¹ • Q ≤ P := Subgroup.pointwise_smul_le_pointwise_smul_iff.mp
    (by simpa [← mul_smul] using hQP : MulAut.conj g • (MulAut.conj g⁻¹ • Q) ≤ MulAut.conj g • P)
  have heq : MulAut.conj g⁻¹ • Q = P := hP.eq_of_le_of_isRelProjective hQ' (hQ.conj_smul g⁻¹)
  calc MulAut.conj g • P = MulAut.conj g • (MulAut.conj g⁻¹ • Q) := by rw [← heq]
    _ ≤ Q := by simp [← mul_smul]

/-- Conjugating a subgroup by `g : G` preserves the Green vertex predicate. -/
theorem isGreenVertex_conj_smul_iff (g : G) (P : Subgroup G) (M : Rep.{max u v w} k G) :
    M.IsGreenVertex (MulAut.conj g • P) ↔ M.IsGreenVertex P :=
  ⟨fun h ↦ by simpa [← mul_smul] using h.conj_smul g⁻¹, fun h ↦ h.conj_smul g⟩

/-- Green vertices transfer across `Subgroup.IsConjugate`. -/
theorem IsGreenVertex.of_isConjugate {P Q : Subgroup G} (h : Subgroup.IsConjugate P Q)
    {M : Rep.{max u v w} k G} (hP : M.IsGreenVertex P) : M.IsGreenVertex Q := by
  rcases Subgroup.isConjugate_iff.mp h with ⟨g, rfl⟩; exact hP.conj_smul g

/-- **Existence of Green vertices inside `H`**: for `[Finite G]`, indecomposable `M` with
`M.IsRelProjective H` admits a Green vertex `P ≤ H`. -/
theorem exists_isGreenVertex_le [Finite G] (H : Subgroup G) {M : Rep.{max u v w} k G}
    (hM : Indecomposable M) (hH : M.IsRelProjective H) :
    ∃ P : Subgroup G, P ≤ H ∧ M.IsGreenVertex P := by
  classical
  let _ : Fintype (Subgroup G) := Fintype.ofFinite _
  let S : Finset (Subgroup G) := Finset.univ.filter fun Q : Subgroup G ↦ Q ≤ H ∧ M.IsRelProjective Q
  obtain ⟨P, hPS, hmin⟩ := S.exists_min_image (fun Q : Subgroup G ↦ Nat.card Q)
    ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ H, le_rfl, hH⟩⟩
  rcases (Finset.mem_filter.mp hPS).2 with ⟨hPH, hPrel⟩
  exact ⟨P, hPH, hM, ⟨hPrel, fun Q hQ hQP ↦ (Subgroup.eq_of_le_of_card_ge hQP
    (hmin Q (Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hQP.trans hPH, hQ⟩))).ge⟩⟩

/-- **Existence of Green vertices**: for `[Finite G]`, indecomposable `M` has a Green vertex. -/
theorem exists_isGreenVertex [Finite G] {M : Rep.{max u v w} k G} (hM : Indecomposable M) :
    ∃ P : Subgroup G, M.IsGreenVertex P :=
  let ⟨P, _, hP⟩ := exists_isGreenVertex_le ⊤ hM (Rep.isRelProjective_top M); ⟨P, hP⟩

end GreenVertices

section TrivialSubgroupProjectivity
variable {k G : Type u} [CommRing k] [Group G]

/-- Every projective object `M` of `Rep k G` is relatively `⊥`-projective. -/
theorem isRelProjective_bot_of_projective (M : Rep.{u} k G) [Projective M] : M.IsRelProjective ⊥ :=
  Rep.isRelProjective_iff_exists_retract_ind.mpr ⟨Rep.trivial k (⊥ : Subgroup G) M.V,
    Projective.factorThru (𝟙 M) (Rep.indBotCounit M), Rep.indBotCounit M, by simp⟩

/-- For `[Finite G]` and `[Module.Projective k M.V]`, `M.IsRelProjective ⊥ → Projective M`. -/
theorem projective_of_isRelProjective_bot [Finite G] (M : Rep.{u} k G) [Module.Projective k M.V]
    (hM : M.IsRelProjective ⊥) : Projective M := by
  cases nonempty_fintype G
  obtain ⟨φ, hφ⟩ := Rep.isRelProjective_iff_exists_relTrace_eq_id.mp hM
  refine Rep.projective_of_id_mem_range_norm_linHom M ⟨φ.hom.toLinearMap, ?_⟩
  ext m; rw [Representation.norm_linHom_apply, LinearMap.id_apply]
  have ht : Function.Bijective (fun g : G ↦ (g : G ⧸ (⊥ : Subgroup G))) :=
    ⟨fun x y hxy ↦ by simpa [QuotientGroup.eq, Subgroup.mem_bot, mul_eq_one_iff_inv_eq] using hxy,
     QuotientGroup.mk_surjective⟩
  have hm := congrArg (fun f : M ⟶ M ↦ f.hom m) hφ
  rwa [Rep.relTrace_eq_sum_of_bijective (⊥ : Subgroup G) (fun g : G ↦ g) ht] at hm

/-- **Trivial-subgroup projectivity**: for `k`-projective `M`, `IsRelProjective ⊥ ↔ Projective`. -/
theorem isRelProjective_bot_iff_projective [Finite G] (M : Rep.{u} k G) [Module.Projective k M.V] :
    M.IsRelProjective ⊥ ↔ Projective M :=
  ⟨projective_of_isRelProjective_bot M, fun _ ↦ isRelProjective_bot_of_projective M⟩

/-- Over a field `K` and `[Finite G]`, `M.IsRelProjective ⊥ ↔ Projective M`. -/
theorem isRelProjective_bot_iff_projective_of_field {K : Type u} [Field K] [Finite G]
    (M : Rep.{u} K G) : M.IsRelProjective ⊥ ↔ Projective M := isRelProjective_bot_iff_projective M


/-- For `[Finite G]` and `k`-projective indecomposable `M`, `M.IsGreenVertex ⊥ ↔ Projective M`. -/
theorem isGreenVertex_bot_iff_projective [Finite G] {M : Rep.{u} k G} [Module.Projective k M.V]
    (hM : Indecomposable M) : M.IsGreenVertex ⊥ ↔ Projective M := by
  rw [← isRelProjective_bot_iff_projective M, isGreenVertex_iff]
  exact ⟨fun h ↦ h.2.prop, fun hbot ↦ ⟨hM, ⟨hbot, fun _ _ _ ↦ bot_le⟩⟩⟩

/-- Over `[Field K]` and `[Finite G]`, indecomposable `M` has `M.IsGreenVertex ⊥ ↔ Projective M`. -/
theorem isGreenVertex_bot_iff_projective_of_field {K : Type u} [Field K] [Finite G]
    {M : Rep.{u} K G} (hM : Indecomposable M) : M.IsGreenVertex ⊥ ↔ Projective M :=
  isGreenVertex_bot_iff_projective hM

/-- Nontrivial Green vertices (`P ≠ ⊥`) imply `Module.IsProjectiveFree k[G] M.ρ.asModule`. -/
theorem IsGreenVertex.isProjectiveFree_asModule {P : Subgroup G} {M : Rep.{u} k G}
    (hP : M.IsGreenVertex P) (hPne : P ≠ ⊥) : Module.IsProjectiveFree k[G] M.ρ.asModule := by
  have hIndMod := (indecomposable_iff_isIndecomposableModule_asModule M).mp hP.indecomposable
  rw [Module.isProjectiveFree_iff]; intro C ⟨D, hCD⟩ hprojC
  rcases hIndMod.eq_bot_or_eq_bot hCD with rfl | rfl
  · rfl
  · have hCTop : C = ⊤ := by simpa using hCD.sup_eq_top
    subst hCTop
    have hprojMod : Module.Projective k[G] M.ρ.asModule :=
      .of_equiv (Submodule.topEquiv : (⊤ : Submodule k[G] M.ρ.asModule) ≃ₗ[k[G]] _)
    have _ : Projective M := Rep.equivalenceModuleMonoidAlgebra.toAdjunction
      |>.projective_of_map_projective M ((IsProjective.iff_projective _).mp hprojMod)
    exact absurd (hP.eq_of_le_of_isRelProjective bot_le
      (isRelProjective_bot_of_projective M)).symm hPne

end TrivialSubgroupProjectivity

section PGroupAndUniqueness
variable {k : Type u} {G : Type v} [CommRing k] [Group G] [Finite G]

/-- **Green's $p$-group theorem** (residue char `p`): `M.IsGreenVertex P → IsPGroup p P`. -/
theorem IsGreenVertex.isPGroup_of_charP_residueField [IsLocalRing k] (p : ℕ) [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField k) p] {P : Subgroup G} {M : Rep.{max u v w} k G}
    (hP : M.IsGreenVertex P) : IsPGroup p P := by
  obtain ⟨S⟩ : Nonempty (Sylow p P) := inferInstance
  let Q : Subgroup G := S.toSubgroup.map P.subtype
  have hQP : Q ≤ P := Subgroup.map_subtype_le S.toSubgroup
  have hsub : Q.subgroupOf P = S.toSubgroup := by
    ext x; rw [Subgroup.mem_subgroupOf, Subgroup.mem_map]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ P.subtype_injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hu : IsUnit (Q.relIndex P : k) := by
    have hrel_eq : Q.relIndex P = S.toSubgroup.index := congrArg Subgroup.index hsub
    rw [hrel_eq, ← IsLocalRing.notMem_maximalIdeal]; intro hmem
    have hres := (IsLocalRing.residue_eq_zero_iff (S.toSubgroup.index : k)).mpr hmem
    rw [map_natCast] at hres
    exact S.not_dvd_index
      ((CharP.cast_eq_zero_iff (IsLocalRing.ResidueField k) p S.toSubgroup.index).mp hres)
  have hS_top : S.toSubgroup = ⊤ := by
    rw [← hsub, hP.eq_of_le_of_isRelProjective hQP
      (isRelProjective_of_le_of_isUnit_relIndex hQP hu hP.2.prop), Subgroup.subgroupOf_self]
  exact S.isPGroup.of_surjective S.toSubgroup.subtype
    fun x ↦ ⟨⟨x, hS_top.symm ▸ Subgroup.mem_top x⟩, rfl⟩

/-- **Green's $p$-group theorem** (fields): `[Field K]`, `[CharP K p]` gives `IsPGroup p P`. -/
theorem IsGreenVertex.isPGroup {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {P : Subgroup G} {M : Rep.{max u v w} K G} (hP : M.IsGreenVertex P) : IsPGroup p P := by
  have _ : CharP (IsLocalRing.ResidueField K) p := ⟨fun n ↦ by
    rw [← map_natCast (IsLocalRing.residue K), ← CharP.cast_eq_zero_iff K p n]
    exact ⟨fun h ↦ (IsLocalRing.residue K).injective (h.trans (map_zero _).symm),
      fun h ↦ by rw [h, map_zero]⟩⟩
  exact hP.isPGroup_of_charP_residueField p

/-- **Green–Rosenberg subconjugacy**: `M.IsGreenVertex P → M.IsRelProjective H → P ⪯_G H`. -/
theorem IsGreenVertex.isSubconjugate_of_isRelProjective {P H : Subgroup G}
    {M : Rep.{max u v w} k G} [IsLocalRing (End M)]
    (hP : M.IsGreenVertex P) (hH : M.IsRelProjective H) : Subgroup.IsSubconjugate P H := by
  have htop : (⨆ g : G, relTraceEndIdeal (MulAut.conj g • P ⊓ H) M) = ⊤ :=
    (TwoSidedIdeal.one_mem_iff _).mp
      (one_mem_iSup_relTraceEndIdeal_of_isRelProjective hP.isRelProjective hH)
  obtain ⟨g, hg_top⟩ := IsLocalRing.exists_eq_top_of_iSup_twoSidedIdeal_eq_top_of_finite _ htop
  have hrel_conj := ((isRelProjective_iff_relTraceEndIdeal_eq_top _ M).mpr hg_top).conj_smul g⁻¹
  have hle_P : MulAut.conj g⁻¹ • (MulAut.conj g • P ⊓ H) ≤ P :=
    (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr inf_le_left).trans_eq (by simp [← mul_smul])
  have heq_P := hP.eq_of_le_of_isRelProjective hle_P hrel_conj
  refine Subgroup.isSubconjugate_iff.mpr ⟨g, ?_⟩
  have hsmul : MulAut.conj g • P = MulAut.conj g • P ⊓ H := by
    conv_lhs => rw [← heq_P]
    simp [← mul_smul]
  exact hsmul ▸ inf_le_right

/-- **Green–Rosenberg $G$-conjugacy uniqueness**: Green vertices `P, Q` of `M` are `G`-conjugate. -/
theorem IsGreenVertex.isConjugate {P Q : Subgroup G} {M : Rep.{max u v w} k G}
    [IsLocalRing (End M)] (hP : M.IsGreenVertex P) (hQ : M.IsGreenVertex Q) :
    Subgroup.IsConjugate P Q :=
  Subgroup.isConjugate_of_isSubconjugate_antisymm
    (hP.isSubconjugate_of_isRelProjective hQ.isRelProjective)
    (hQ.isSubconjugate_of_isRelProjective hP.isRelProjective)

/-- Under `[IsLocalRing (End M)]` and `hP : M.IsGreenVertex P`, `M.IsGreenVertex Q ↔ P ~_G Q`. -/
theorem IsGreenVertex.iff_isConjugate {P Q : Subgroup G} {M : Rep.{max u v w} k G}
    [IsLocalRing (End M)] (hP : M.IsGreenVertex P) :
    M.IsGreenVertex Q ↔ Subgroup.IsConjugate P Q := ⟨hP.isConjugate, hP.of_isConjugate⟩

/-- **Green–Rosenberg subconjugacy over fields**. -/
theorem IsGreenVertex.isSubconjugate_of_isRelProjective_of_field {K : Type u} [Field K]
    {P H : Subgroup G} {M : Rep.{max u v w} K G} [Module.Finite K M]
    (hP : M.IsGreenVertex P) (hH : M.IsRelProjective H) : Subgroup.IsSubconjugate P H :=
  have : IsLocalRing (End M) := (indecomposable_iff_isLocalRing_end_of_field M).mp hP.indecomposable
  hP.isSubconjugate_of_isRelProjective hH

/-- **Green's vertex uniqueness over fields**. -/
theorem IsGreenVertex.isConjugate_of_field {K : Type u} [Field K] {P Q : Subgroup G}
    {M : Rep.{max u v w} K G} [Module.Finite K M]
    (hP : M.IsGreenVertex P) (hQ : M.IsGreenVertex Q) : Subgroup.IsConjugate P Q :=
  have := (indecomposable_iff_isLocalRing_end_of_field M).mp hP.indecomposable; hP.isConjugate hQ

/-- Over `[Field K]` and `[Finite G]`, `M.IsGreenVertex Q ↔ Subgroup.IsConjugate P Q`. -/
theorem IsGreenVertex.iff_isConjugate_of_field {K : Type u} [Field K] {P Q : Subgroup G}
    {M : Rep.{max u v w} K G} [Module.Finite K M] (hP : M.IsGreenVertex P) :
    M.IsGreenVertex Q ↔ Subgroup.IsConjugate P Q := ⟨hP.isConjugate_of_field, hP.of_isConjugate⟩

/-- **Green–Rosenberg subconjugacy over Henselian local rings**. -/
theorem IsGreenVertex.isSubconjugate_of_isRelProjective_of_henselianRing [IsLocalRing k]
    [HenselianRing k (maximalIdeal k)] {P H : Subgroup G} {M : Rep.{max u v w} k G}
    [Module.Finite k M] (hP : M.IsGreenVertex P) (hH : M.IsRelProjective H) :
    Subgroup.IsSubconjugate P H :=
  have := (indecomposable_iff_isLocalRing_end_of_henselianRing M).mp hP.indecomposable
  hP.isSubconjugate_of_isRelProjective hH

/-- **Green's vertex uniqueness over Henselian local rings**. -/
theorem IsGreenVertex.isConjugate_of_henselianRing [IsLocalRing k]
    [HenselianRing k (maximalIdeal k)] {P Q : Subgroup G} {M : Rep.{max u v w} k G}
    [Module.Finite k M] (hP : M.IsGreenVertex P) (hQ : M.IsGreenVertex Q) :
    Subgroup.IsConjugate P Q :=
  have := (indecomposable_iff_isLocalRing_end_of_henselianRing M).mp hP.indecomposable
  hP.isConjugate hQ

/-- Over Henselian local `k` and `[Finite G]`, `M.IsGreenVertex Q ↔ Subgroup.IsConjugate P Q`. -/
theorem IsGreenVertex.iff_isConjugate_of_henselianRing [IsLocalRing k]
    [HenselianRing k (maximalIdeal k)] {P Q : Subgroup G} {M : Rep.{max u v w} k G}
    [Module.Finite k M] (hP : M.IsGreenVertex P) : M.IsGreenVertex Q ↔ Subgroup.IsConjugate P Q :=
  ⟨hP.isConjugate_of_henselianRing, hP.of_isConjugate⟩

end PGroupAndUniqueness

section SeparationWitnesses

/-- Over local `k`, the rank-one trivial representation `Rep.trivial k G k` is indecomposable. -/
theorem indecomposable_trivial {k : Type u} {G : Type v} [CommRing k] [IsLocalRing k] [Group G] :
    Indecomposable (Rep.trivial k G k) := by
  have hloc : IsLocalRing (End (Rep.trivial k G k)) := by
    let φ : k →+* End (Rep.trivial k G k) := algebraMap k (End (Rep.trivial k G k))
    have hsurj : Function.Surjective φ := fun f ↦ by
      refine ⟨f.asHom.hom 1, End.ext (Rep.hom_ext
        (Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)))⟩
      change (f.asHom.hom 1 • 𝟙 (Rep.trivial k G k)).hom x = f.asHom.hom x
      have hx : x = x • (1 : k) := (mul_one x).symm
      conv_rhs => rw [hx, map_smul]
      simp [Rep.smul_hom, mul_comm]
    have : Nontrivial (End (Rep.trivial k G k)) :=
      ⟨⟨0, 1, fun h ↦ zero_ne_one (α := k)
        (congrArg (fun g : End (Rep.trivial k G k) ↦ g.asHom.hom (1 : k)) h)⟩⟩
    exact IsLocalRing.of_surjective' φ hsurj
  exact TauCeti.indecomposable_of_isLocalRing_end

/-- Over local `k` (`¬IsUnit (p : k)`), `Rep.leftRegular k Q` of a `p`-group is indecomposable. -/
theorem indecomposable_leftRegular_of_isPGroup {k Q : Type u} [CommRing k] [IsLocalRing k]
    {p : ℕ} [Fact p.Prime] [CommGroup Q] [Finite Q] (hp : ¬ IsUnit (p : k)) (hQ : IsPGroup p Q) :
    Indecomposable (Rep.leftRegular k Q) := by
  have : IsLocalRing k[Q] := TauCeti.MonoidAlgebra.isLocalRing_of_isPGroup hp hQ
  rw [indecomposable_iff_isIndecomposableModule_asModule]
  exact (TauCeti.isIndecomposableModule_self k[Q]).of_linearEquiv
    Representation.ofMulActionSelfAsModuleEquiv.symm

/-- On `C₂ = Multiplicative (ZMod 2)` over `ZMod 2`, `Rep.trivial` has Green vertex `⊤`. -/
theorem isGreenVertex_top_trivial_zmod_two :
    (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)).IsGreenVertex ⊤ := by
  let G₂ := Multiplicative (ZMod 2)
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨indecomposable_trivial,
    ⟨Rep.isRelProjective_top (Rep.trivial (ZMod 2) G₂ (ZMod 2)), fun H hH _ ↦ ?_⟩⟩
  by_contra hne
  have hcard_top : Nat.card (⊤ : Subgroup G₂) = 2 := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, ZMod.card]
  have hle : Nat.card H ≤ 2 := (Subgroup.card_le_of_le (le_top : H ≤ ⊤)).trans_eq hcard_top
  have hne_two : Nat.card H ≠ 2 := fun heq ↦
    hne (Subgroup.eq_of_le_of_card_ge (le_top : H ≤ ⊤) (hcard_top.trans heq.symm).le).ge
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hbot : H = ⊥ := Subgroup.card_eq_one.mp (by omega)
  exact Rep.not_isRelProjective_bot_trivial_zmod_two (hbot ▸ hH)

/-- On `C₂` over `ZMod 2`, `⊥` is not a Green vertex of `Rep.trivial`. -/
theorem not_isGreenVertex_bot_trivial_zmod_two :
    ¬ (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)).IsGreenVertex ⊥ :=
  fun h ↦ Rep.not_isRelProjective_bot_trivial_zmod_two h.isRelProjective

/-- On `C₂` over `ZMod 2`, `Rep.leftRegular` has Green vertex `⊥`. -/
theorem isGreenVertex_bot_leftRegular_zmod_two :
    (Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2))).IsGreenVertex ⊥ := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : ¬ IsUnit ((2 : ℕ) : ZMod 2) := by
    rw [CharP.cast_eq_zero (ZMod 2) 2]; exact not_isUnit_zero
  have hP2 : IsPGroup 2 (Multiplicative (ZMod 2)) := IsPGroup.of_card (n := 1) <| by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card, pow_one]
  exact ⟨indecomposable_leftRegular_of_isPGroup hp hP2,
    ⟨Rep.isRelProjective_bot_leftRegular_zmod_two, fun _ _ _ ↦ bot_le⟩⟩

/-- On `C₂` over `ZMod 2`, `⊤` is not a Green vertex of `Rep.leftRegular`. -/
theorem not_isGreenVertex_top_leftRegular_zmod_two :
    ¬ (Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2))).IsGreenVertex ⊤ := fun htop ↦
  bot_ne_top (htop.eq_of_le_of_isRelProjective bot_le Rep.isRelProjective_bot_leftRegular_zmod_two)

/-- Non-vacuity witness for `Rep.IsGreenVertex` on a nontrivial representation carrier. -/
theorem exists_nontrivial_isGreenVertex : ∃ (P : Subgroup (Multiplicative (ZMod 2)))
    (M : Rep.{0} (ZMod 2) (Multiplicative (ZMod 2))), Nontrivial M.V ∧ M.IsGreenVertex P :=
  ⟨⊤, Rep.trivial _ _ (ZMod 2), inferInstance, isGreenVertex_top_trivial_zmod_two⟩

/-- Non-tautology witness for `Rep.IsGreenVertex` on a nontrivial representation carrier. -/
theorem exists_nontrivial_not_isGreenVertex : ∃ (P : Subgroup (Multiplicative (ZMod 2)))
    (M : Rep.{0} (ZMod 2) (Multiplicative (ZMod 2))), Nontrivial M.V ∧ ¬ M.IsGreenVertex P :=
  ⟨⊥, Rep.trivial _ _ (ZMod 2), inferInstance, not_isGreenVertex_bot_trivial_zmod_two⟩

end SeparationWitnesses

section StableEndomorphismAlgebra
variable {k G : Type u} [CommRing k] [Group G]

/-- Every `f ∈ relTraceEndIdeal H M` factors through `Rep.ind H.subtype (Rep.res H.subtype M)`. -/
theorem exists_factor_ind_of_mem_relTraceEndIdeal {H : Subgroup G} [H.FiniteIndex]
    {M : Rep.{u} k G} {f : End M} (hf : f ∈ relTraceEndIdeal H M) :
    ∃ (α : M ⟶ Rep.ind H.subtype (Rep.res H.subtype M))
      (β : Rep.ind H.subtype (Rep.res H.subtype M) ⟶ M), α ≫ β = f.asHom := by
  classical
  let _ := H.fintypeQuotientOfFiniteIndex
  obtain ⟨φ, hφ⟩ := mem_relTraceEndIdeal_iff.mp hf
  refine ⟨(Rep.resCoindAdjunction.{u} k H.subtype).unit.app M ≫
      (Rep.coindFunctor k H.subtype).map φ ≫ (Rep.indCoindIso.{u} (Rep.res H.subtype M)).inv,
    (Rep.indResAdjunction k H.subtype).counit.app M, ?_⟩
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun m ↦ ?_))
  simp only [Representation.IntertwiningMap.toLinearMap_apply, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  change ((Rep.coindResAdjunction.{u, u, u} k H).counit.app M).hom
    (((Rep.coindFunctor k H.subtype).map φ).hom
      (((Rep.resCoindAdjunction.{u} k H.subtype).unit.app M).hom m)) = _
  rw [Subgroup.coindResAdjunction_counit_app_hom_apply H M]
  have htr := congrArg (fun g : M ⟶ M ↦ g.hom m) hφ
  rw [Rep.relTrace_eq_sum_rightRel H] at htr
  exact htr

/-- Endomorphisms factoring through relatively `H`-projective `Q` lie in `relTraceEndIdeal H M`. -/
theorem mem_relTraceEndIdeal_of_factor_isRelProjective {H : Subgroup G} [H.FiniteIndex]
    {M Q : Rep.{u} k G} (hQ : Q.IsRelProjective H) (α : M ⟶ Q) (β : Q ⟶ M) :
    End.of (α ≫ β) ∈ relTraceEndIdeal H M := by
  obtain ⟨χ, hχ⟩ := Rep.isRelProjective_iff_exists_relTrace_eq_id.mp hQ
  refine mem_relTraceEndIdeal_iff.mpr
    ⟨(Rep.resFunctor H.subtype).map α ≫ χ ≫ (Rep.resFunctor H.subtype).map β, ?_⟩
  rw [Rep.relTrace_res_comp, Rep.relTrace_comp_res, hχ, Category.id_comp]

/-- **Factorization characterization of `Rep.relTraceEndIdeal H M` (`List.TFAE` form)**. -/
theorem mem_relTraceEndIdeal_tfae (H : Subgroup G) [H.FiniteIndex] {M : Rep.{u} k G} (f : End M) :
    List.TFAE
      [f ∈ relTraceEndIdeal H M,
       ∃ (α : M ⟶ Rep.ind H.subtype (Rep.res H.subtype M))
         (β : Rep.ind H.subtype (Rep.res H.subtype M) ⟶ M), α ≫ β = f.asHom,
       ∃ Q : Rep.{u} k G, Q.IsRelProjective H ∧ ∃ (α : M ⟶ Q) (β : Q ⟶ M), α ≫ β = f.asHom] := by
  tfae_have 1 → 2 := exists_factor_ind_of_mem_relTraceEndIdeal
  tfae_have 2 → 3 := fun ⟨α, β, hαβ⟩ ↦
    ⟨Rep.ind H.subtype (Rep.res H.subtype M), Rep.isRelProjective_ind H _, α, β, hαβ⟩
  tfae_have 3 → 1 := fun ⟨Q, hQ, α, β, hαβ⟩ ↦
    (End.ext hαβ : End.of (α ≫ β) = f) ▸ mem_relTraceEndIdeal_of_factor_isRelProjective hQ α β
  tfae_finish

variable [Finite G]

/-- The **projective endomorphism ideal** `Rep.projectiveEndIdeal M := Rep.relTraceEndIdeal ⊥ M`. -/
def projectiveEndIdeal (M : Rep.{u} k G) : TwoSidedIdeal (End M) := relTraceEndIdeal ⊥ M

theorem projectiveEndIdeal_def (M : Rep.{u} k G) :
    projectiveEndIdeal M = relTraceEndIdeal ⊥ M := rfl

@[simp, grind =] theorem mem_projectiveEndIdeal_iff {M : Rep.{u} k G} {f : End M} :
    f ∈ projectiveEndIdeal M ↔
      ∃ φ : Rep.res (⊥ : Subgroup G).subtype M ⟶ Rep.res (⊥ : Subgroup G).subtype M,
        Rep.relTrace (⊥ : Subgroup G) φ = f.asHom := mem_relTraceEndIdeal_iff

/-- `f ∈ projectiveEndIdeal M` iff `f.asHom` factors via induction from `⊥`. -/
theorem mem_projectiveEndIdeal_iff_exists_factor_ind {M : Rep.{u} k G} (f : End M) :
    f ∈ projectiveEndIdeal M ↔
      ∃ (α : M ⟶ Rep.ind (⊥ : Subgroup G).subtype (Rep.res (⊥ : Subgroup G).subtype M))
        (β : Rep.ind (⊥ : Subgroup G).subtype (Rep.res (⊥ : Subgroup G).subtype M) ⟶ M),
        α ≫ β = f.asHom := (mem_relTraceEndIdeal_tfae (⊥ : Subgroup G) f).out 1 2

/-- `f ∈ projectiveEndIdeal M` iff `f.asHom` factors through some `Q` with `Q.IsRelProjective ⊥`. -/
theorem mem_projectiveEndIdeal_iff_exists_factor_isRelProjective_bot {M : Rep.{u} k G} (f : End M) :
    f ∈ projectiveEndIdeal M ↔
      ∃ Q : Rep.{u} k G, Q.IsRelProjective ⊥ ∧ ∃ (α : M ⟶ Q) (β : Q ⟶ M), α ≫ β = f.asHom :=
  (mem_relTraceEndIdeal_tfae (⊥ : Subgroup G) f).out 1 3

/-- **Factorization characterization of `Rep.projectiveEndIdeal M` (`List.TFAE` form)**. -/
theorem mem_projectiveEndIdeal_tfae {M : Rep.{u} k G} (f : End M) :
    List.TFAE
      [f ∈ projectiveEndIdeal M,
       ∃ (α : M ⟶ Rep.ind (⊥ : Subgroup G).subtype (Rep.res (⊥ : Subgroup G).subtype M))
         (β : Rep.ind (⊥ : Subgroup G).subtype (Rep.res (⊥ : Subgroup G).subtype M) ⟶ M),
         α ≫ β = f.asHom,
       ∃ Q : Rep.{u} k G, Q.IsRelProjective ⊥ ∧ ∃ (α : M ⟶ Q) (β : Q ⟶ M), α ≫ β = f.asHom] :=
  mem_relTraceEndIdeal_tfae (⊥ : Subgroup G) f

/-- The **stable endomorphism ring** `Rep.StableEnd M := End M ⧸ Rep.projectiveEndIdeal M`. -/
abbrev StableEnd (M : Rep.{u} k G) : Type u := End M ⧸ projectiveEndIdeal M

namespace StableEnd

/-- Canonical surjective ring homomorphism `End M →+* Rep.StableEnd M`. -/
def mkRingHom (M : Rep.{u} k G) : End M →+* StableEnd M :=
  TwoSidedIdeal.Quotient.mkRingHom (projectiveEndIdeal M)

theorem mkRingHom_def (M : Rep.{u} k G) :
    mkRingHom M = TwoSidedIdeal.Quotient.mkRingHom (projectiveEndIdeal M) := rfl

/-- `Rep.StableEnd.mkRingHom M` is surjective. -/
theorem mkRingHom_surjective (M : Rep.{u} k G) : Function.Surjective (mkRingHom M) :=
  (TwoSidedIdeal.Quotient.coe_mkRingHom (projectiveEndIdeal M)).symm ▸
    TwoSidedIdeal.Quotient.mk_surjective (projectiveEndIdeal M)

@[simp, grind =] theorem mkRingHom_eq_zero_iff {M : Rep.{u} k G} (f : End M) :
    mkRingHom M f = 0 ↔ f ∈ projectiveEndIdeal M := by
  rw [mkRingHom_def, congrFun (TwoSidedIdeal.Quotient.coe_mkRingHom (projectiveEndIdeal M)) f,
    TwoSidedIdeal.Quotient.eq_zero_iff_mem]

/-- Equality in `Rep.StableEnd M` iff the difference lies in `Rep.projectiveEndIdeal M`. -/
theorem mkRingHom_eq_iff {M : Rep.{u} k G} (f g : End M) :
    mkRingHom M f = mkRingHom M g ↔ f - g ∈ projectiveEndIdeal M := by
  rw [← sub_eq_zero, ← map_sub, mkRingHom_eq_zero_iff]

/-- **Vanishing of `Rep.StableEnd M`**: `Subsingleton (Rep.StableEnd M) ↔ M.IsRelProjective ⊥`. -/
theorem subsingleton_iff_isRelProjective_bot (M : Rep.{u} k G) :
    Subsingleton (StableEnd M) ↔ M.IsRelProjective ⊥ := by
  rw [← subsingleton_iff_zero_eq_one, @eq_comm (StableEnd M) 0 1, ← map_one (mkRingHom M),
    mkRingHom_eq_zero_iff, projectiveEndIdeal_def, TwoSidedIdeal.one_mem_iff,
    isRelProjective_iff_relTraceEndIdeal_eq_top]

/-- `Nontrivial (Rep.StableEnd M) ↔ ¬ M.IsRelProjective ⊥`. -/
theorem nontrivial_iff_not_isRelProjective_bot (M : Rep.{u} k G) :
    Nontrivial (StableEnd M) ↔ ¬ M.IsRelProjective ⊥ := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_iff_isRelProjective_bot]

/-- **Locality of `Rep.StableEnd M`** when `[IsLocalRing (End M)]` and `¬ M.IsRelProjective ⊥`. -/
theorem isLocalRing {M : Rep.{u} k G} [IsLocalRing (End M)] (hnot : ¬ M.IsRelProjective ⊥) :
    IsLocalRing (StableEnd M) :=
  have : Nontrivial (StableEnd M) := (nontrivial_iff_not_isRelProjective_bot M).mpr hnot
  IsLocalRing.of_surjective' (mkRingHom M) (mkRingHom_surjective M)

/-- Locality of `Rep.StableEnd M` over a field `K` for `K`-finite indecomposable `M`. -/
theorem isLocalRing_of_field {K : Type u} [Field K] {M : Rep.{u} K G} [Module.Finite K M]
    (hM : Indecomposable M) (hnot : ¬ M.IsRelProjective ⊥) : IsLocalRing (StableEnd M) :=
  have := (indecomposable_iff_isLocalRing_end_of_field M).mp hM; isLocalRing hnot

/-- Locality of `Rep.StableEnd M` over Henselian local `k` for `k`-finite indecomposable `M`. -/
theorem isLocalRing_of_henselianRing {M : Rep.{u} k G} [IsLocalRing k]
    [HenselianRing k (maximalIdeal k)] [Module.Finite k M] (hM : Indecomposable M)
    (hnot : ¬ M.IsRelProjective ⊥) : IsLocalRing (StableEnd M) :=
  have := (indecomposable_iff_isLocalRing_end_of_henselianRing M).mp hM; isLocalRing hnot

end StableEnd
end StableEndomorphismAlgebra
end
end Rep
