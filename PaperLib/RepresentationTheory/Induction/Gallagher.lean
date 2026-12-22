module

public import PaperLib.RepresentationTheory.Induction.Duality
public import PaperLib.RepresentationTheory.ProjectiveRepresentation.Abelian
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.GroupTheory.Index.Two
public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.Induction.Clifford.ProjectiveCorrespondence
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Projection
public import TauCeti.RepresentationTheory.Induction.LiesOver
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.GroupTheory.Perm.FinThree.Basic
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.Clifford.Alternating.Basic
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Cyclic-Quotient Clifford Extension, Gallagher's Theorem, and the Index-Two Dichotomy

Building on `TauCeti.RepresentationTheory.Induction.Clifford`,
`TauCeti.RepresentationTheory.Induction.FiniteDimensional.Projection`, and
`PaperLib.RepresentationTheory.ProjectiveRepresentation.Abelian`, this module develops:

1. **Cyclic-quotient Clifford extension**: over an algebraically closed field `k`, every
   `TauCeti.FactorSet` on a finite cyclic group has trivial cohomology class, so
   `cliffordObstruction A hScalar = 0` whenever `inertia A ⧸ N` is finite cyclic, and `A` extends
   to an ordinary representation of `inertia A`.
2. **Inflation, the projection formula, and Gallagher's theorem**: for `N ⊴ G`, inflation
   `TauCeti.inflFDRep N U` pulls representations of `G ⧸ N` back to `G`. Whenever `B : FDRep k G`
   extends a simple `A : FDRep k N` over an algebraically closed field `k`, the trivial-cocycle
   specialization of `TauCeti.RepresentationTheory.Induction.Clifford.ProjectiveCorrespondence`
   establishes Gallagher's bijection, multiplicity formula, projection formula, and character
   decomposition over `Irr(G ⧸ N)`.
3. **Index-two normal subgroup dichotomy**: for `N ≤ G` of index `2` (without assuming `G`
   finite), `TauCeti.indexTwoSignChar k N hindex : G →* kˣ` cuts out `N` when `2 ≠ 0` in `k`, and
   every simple `A : FDRep k N` satisfies either `inertia A = ⊤` (splitting into two
   non-isomorphic simple extensions `B₁`, `B₂ ≅ charTwist χ B₁` with `indFDRep A ≅ B₁ ⊞ B₂`) or
   `inertia A = N` (with `indFDRep A` simple, restricting to `A ⊞ conjNormalFDRep s⁻¹ A`, and
   unique over `A`).
4. **Domain-authentic witnesses on `A₃ ◁ S₃`**: concrete realizations of both branches over `ℂ` on
   `alternatingGroup (Fin 3) ◁ Equiv.Perm (Fin 3)`.

## Main declarations

* `TauCeti.FactorSet.cohomologyClass_eq_zero_of_isCyclic`,
  `TauCeti.cliffordObstruction_eq_zero_of_isCyclic_quotient`,
  `TauCeti.exists_extension_of_isCyclic_quotient`,
  `TauCeti.exists_extension_of_simple_of_isCyclic_quotient`,
  `TauCeti.exists_fdRep_extension_of_isCyclic_quotient`,
  `TauCeti.exists_extension_to_top_of_isCyclic_quotient`.
* `TauCeti.inflFDRep`, `TauCeti.inflFDRep_def`, `TauCeti.inflFDRep_ρ_apply`,
  `TauCeti.character_inflFDRep`, `TauCeti.finrank_inflFDRep`, `TauCeti.inflFDRepIso`,
  `TauCeti.simple_inflFDRep_iff`.
* `TauCeti.gallagher_simple_tensor_infl_iff`, `TauCeti.gallagher_simple_tensor_infl`,
  `TauCeti.gallagher_nonempty_iso_tensor_infl_iff`, `TauCeti.gallagher_liesOver_tensor_infl`,
  `TauCeti.gallagher_exists_simple_iso_tensor_infl`, `TauCeti.gallagher_liesOver_iff`,
  `TauCeti.gallagher_finrank_hom_indFDRep`.
* `TauCeti.indFDRepResFDRepIso`, `TauCeti.character_indFDRep_resFDRep`,
  `TauCeti.character_indFDRep_trivial_of_normal`, `TauCeti.gallagher_character_indFDRep`.
* `TauCeti.indexTwoSignChar`, `TauCeti.indexTwoSignChar_def`, `TauCeti.indexTwoSignChar_of_mem`,
  `TauCeti.indexTwoSignChar_of_notMem`, `TauCeti.indexTwoSignChar_mul_self`,
  `TauCeti.indexTwoSignChar_comp_subtype`, `TauCeti.ker_indexTwoSignChar`,
  `TauCeti.indexTwoSignChar_ne_one`, `TauCeti.eq_one_or_eq_indexTwoSignChar_of_le_ker`.
* `TauCeti.inertia_eq_top_or_eq_self_of_index_two`,
  `TauCeti.character_indFDRep_resFDRep_of_index_two`,
  `TauCeti.indFDRep_resFDRep_iso_biprod_charTwist_of_index_two`,
  `TauCeti.not_nonempty_iso_charTwist_indexTwoSignChar`,
  `TauCeti.liesOver_iff_of_extension_of_index_two`, `TauCeti.index_two_invariant_dichotomy`,
  `TauCeti.resFDRep_indFDRep_iso_biprod_conjNormal_of_index_two`,
  `TauCeti.simple_indFDRep_of_inertia_eq_self_of_index_two`,
  `TauCeti.liesOver_iff_nonempty_iso_indFDRep_of_index_two`, `TauCeti.index_two_dichotomy`.
* `TauCeti.s3_trivial_index_two_invariant_witness`,
  `TauCeti.s3_order_three_index_two_noninvariant_witness`.

## Source correspondence

* I. M. Isaacs, *Character Theory of Finite Groups*, AMS Chelsea (1976), Cor. 6.17 & Cor. 11.22.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped MonoidAlgebra

namespace TauCeti

universe u v w

/-! ### Private Helpers -/

section Helpers

private theorem isIrreducible_comp_iff_of_surjective {k : Type u} {G : Type v} {H : Type w}
    [Field k] [Group G] [Group H] {V : Type*} [AddCommGroup V] [Module k V]
    (σ : Representation k G V) {φ : H →* G} (hφ : Function.Surjective φ) :
    Representation.IsIrreducible (σ.comp φ) ↔ Representation.IsIrreducible σ := by
  let eSub : Subrepresentation (σ.comp φ) ≃o Subrepresentation σ :=
    { toFun W := ⟨W.toSubmodule, fun g _ hv ↦ by
        obtain ⟨h, rfl⟩ := hφ g; exact W.apply_mem_toSubmodule h hv⟩
      invFun W := ⟨W.toSubmodule, fun h _ hv ↦ W.apply_mem_toSubmodule (φ h) hv⟩
      left_inv _ := Subrepresentation.toSubmodule_injective rfl
      right_inv _ := Subrepresentation.toSubmodule_injective rfl
      map_rel_iff' := Iff.rfl }
  exact OrderIso.isSimpleOrder_iff eSub

private theorem isIrreducible_of_comp {k : Type u} {G : Type v} {H : Type w}
    [Field k] [Group G] [Group H] {V : Type*} [AddCommGroup V] [Module k V]
    {σ : Representation k G V} {φ : H →* G} (h : Representation.IsIrreducible (σ.comp φ)) :
    Representation.IsIrreducible σ where
  exists_pair_ne := by
    have := h.nontrivial; obtain ⟨v, hv⟩ := exists_ne (0 : V)
    refine ⟨⊥, ⊤, fun hbt ↦ hv ?_⟩
    have hv' : v ∈ (⊤ : Subrepresentation σ).toSubmodule := by
      rw [Subrepresentation.toSubmodule_top]; exact Submodule.mem_top
    rwa [← hbt, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hv'
  eq_bot_or_eq_top W := by
    let W' : Subrepresentation (σ.comp φ) :=
      ⟨W.toSubmodule, fun x _ hv ↦ W.apply_mem_toSubmodule (φ x) hv⟩
    rcases h.eq_bot_or_eq_top W' with hW | hW
    · exact Or.inl (Subrepresentation.toSubmodule_injective
        (by simpa [W'] using congrArg Subrepresentation.toSubmodule hW))
    · exact Or.inr (Subrepresentation.toSubmodule_injective
        (by simpa [W'] using congrArg Subrepresentation.toSubmodule hW))

private noncomputable def inertiaTopEquiv {k : Type u} {G : Type v} [Field k] [Group G]
    {N : Subgroup G} [N.Normal] {A : FDRep k N} (hT : inertia A = ⊤) : inertia A ≃* G :=
  (MulEquiv.subgroupCongr hT).trans Subgroup.topEquiv

private noncomputable def inertiaQuotientEquiv {k : Type u} {G : Type v} [Field k] [Group G]
    {N : Subgroup G} [N.Normal] {A : FDRep k N} (hT : inertia A = ⊤) :
    (inertia A ⧸ N.subgroupOf (inertia A)) ≃* (G ⧸ N) :=
  QuotientGroup.congr (N.subgroupOf (inertia A)) N (inertiaTopEquiv hT) <| by
    ext g; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
    exact ⟨fun ⟨_, hx, hxg⟩ ↦ hxg ▸ hx,
      fun hg ↦ ⟨⟨g, hT ▸ Subgroup.mem_top g⟩, hg, rfl⟩⟩

private theorem inertiaQuotientEquiv_mk {k : Type u} {G : Type v} [Field k] [Group G]
    {N : Subgroup G} [N.Normal] {A : FDRep k N} (hT : inertia A = ⊤) (t : inertia A) :
    inertiaQuotientEquiv hT (QuotientGroup.mk t) = QuotientGroup.mk (t : G) :=
  rfl

private theorem exists_notMem_of_index_two {G : Type v} [Group G] {N : Subgroup G}
    (hindex : N.index = 2) : ∃ s : G, s ∉ N := by
  by_contra! hall
  rw [(Subgroup.eq_top_iff' N).mpr hall, Subgroup.index_top] at hindex; omega

/-- Canonical representation equivalence `(X ⊞ Y).ρ ≃ Representation.prod X.ρ Y.ρ`. -/
private noncomputable def biprodEquivProd {k : Type u} {G : Type v} [Field k] [Group G]
    (X Y : FDRep k G) : Representation.Equiv (X ⊞ Y).ρ (Representation.prod X.ρ Y.ρ) := by
  let p₁ : X ⊞ Y ⟶ X := biprod.fst
  let p₂ : X ⊞ Y ⟶ Y := biprod.snd
  let i₁ : X ⟶ X ⊞ Y := biprod.inl
  let i₂ : Y ⟶ X ⊞ Y := biprod.inr
  let eLin : (X ⊞ Y : FDRep k G) ≃ₗ[k] X × Y :=
    { toFun w := (p₁.hom.hom.hom w, p₂.hom.hom.hom w)
      invFun p := i₁.hom.hom.hom p.1 + i₂.hom.hom.hom p.2
      map_add' _ _ := by ext <;> simp
      map_smul' _ _ := by ext <;> simp
      left_inv w :=
        congrArg (fun f : X ⊞ Y ⟶ X ⊞ Y ↦ f.hom.hom.hom w) (biprod.total (X := X) (Y := Y))
      right_inv p := by
        have h11 := congrArg (fun f : X ⟶ X ↦ f.hom.hom.hom p.1) (biprod.inl_fst (X := X) (Y := Y))
        have h21 := congrArg (fun f : Y ⟶ X ↦ f.hom.hom.hom p.2) (biprod.inr_fst (X := X) (Y := Y))
        have h12 := congrArg (fun f : X ⟶ Y ↦ f.hom.hom.hom p.1) (biprod.inl_snd (X := X) (Y := Y))
        have h22 := congrArg (fun f : Y ⟶ Y ↦ f.hom.hom.hom p.2) (biprod.inr_snd (X := X) (Y := Y))
        refine Prod.ext ?_ ?_
        · change p₁.hom.hom.hom (i₁.hom.hom.hom p.1 + i₂.hom.hom.hom p.2) = p.1
          rw [map_add]; exact (congrArg₂ (· + ·) h11 h21).trans (add_zero p.1)
        · change p₂.hom.hom.hom (i₁.hom.hom.hom p.1 + i₂.hom.hom.hom p.2) = p.2
          rw [map_add]; exact (congrArg₂ (· + ·) h12 h22).trans (zero_add p.2) }
  refine Representation.Equiv.mk eLin fun g ↦ LinearMap.ext fun w ↦ Prod.ext ?_ ?_
  · exact congrArg (fun f : (X ⊞ Y).V ⟶ X.V ↦ f.hom.hom w) (p₁.comm g)
  · exact congrArg (fun f : (X ⊞ Y).V ⟶ Y.V ↦ f.hom.hom w) (p₂.comm g)

private theorem nonempty_iso_biprod_of_equiv {k : Type u} {G : Type v} [Field k] [Group G]
    {X Y Z : FDRep k G} (e : Representation.Equiv Z.ρ (Representation.prod X.ρ Y.ρ)) :
    Nonempty (Z ≅ X ⊞ Y) :=
  nonempty_fdRepIso_iff.mpr ⟨e.trans (biprodEquivProd X Y).symm⟩

private noncomputable def tensorBiprodIso {k : Type u} {G : Type v} [Field k] [Group G]
    (B X Y : FDRep k G) : B ⊗ (X ⊞ Y) ≅ (B ⊗ X) ⊞ (B ⊗ Y) := by
  let f : B ⊗ (X ⊞ Y) ⟶ (B ⊗ X) ⊞ (B ⊗ Y) :=
    biprod.lift (B ◁ biprod.fst) (B ◁ biprod.snd)
  let g : (B ⊗ X) ⊞ (B ⊗ Y) ⟶ B ⊗ (X ⊞ Y) :=
    biprod.desc (B ◁ biprod.inl) (B ◁ biprod.inr)
  have hadd {U V : FDRep k G} (u v : U ⟶ V) : B ◁ (u + v) = (B ◁ u) + (B ◁ v) := by
    apply Action.Hom.ext; apply FGModuleCat.hom_ext; apply TensorProduct.ext'; intro b x; simp
  have hzero {U V : FDRep k G} : B ◁ (0 : U ⟶ V) = 0 := by
    apply Action.Hom.ext; apply FGModuleCat.hom_ext; apply TensorProduct.ext'; intro b x; simp
  refine ⟨f, g, ?_, ?_⟩
  · simp only [f, g, biprod.lift_desc, ← whiskerLeft_comp, ← hadd, biprod.total,
      whiskerLeft_id]
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [f, g, ← whiskerLeft_comp, hzero]

private theorem tensorOfLinearCharacterIsoCharTwist {k : Type u} {G : Type v}
    [Field k] [Group G] (B : FDRep k G) (χ : G →* kˣ) :
    Nonempty (B ⊗ FDRep.ofLinearCharacter χ ≅ FDRep.charTwist χ B) := by
  rw [FDRep.ofLinearCharacter_def, FDRep.charTwist_def]
  exact nonempty_fdRepIso_iff.mpr ⟨Representation.tprodOfLinearCharacterEquivCharTwist χ B.ρ⟩

private theorem resOfLinearCharacterIso {k : Type u} {G : Type v} {H : Type w}
    [Field k] [Group G] [Group H] (φ : H →* G) (ψ : G →* kˣ) :
    Nonempty ((Action.res (FGModuleCat k) φ).obj (FDRep.ofLinearCharacter ψ) ≅
      FDRep.ofLinearCharacter (ψ.comp φ)) := by
  rw [FDRep.ofLinearCharacter_def, FDRep.ofLinearCharacter_def]
  refine nonempty_fdRepIso_iff.mpr ⟨Representation.Equiv.mk (LinearEquiv.refl k k) fun h ↦
    LinearMap.ext fun x ↦ ?_⟩
  let r : k := x
  change Representation.ofLinearCharacter ψ (φ h) r =
    Representation.ofLinearCharacter (ψ.comp φ) h r
  simp [Representation.ofLinearCharacter_apply]

end Helpers

/-! ### Section 1: Cyclic-Quotient Clifford Extension -/

section CyclicObstruction

attribute [local instance] trivialMulDistribMulAction

/-- Every normalized factor set on a finite cyclic group over an algebraically closed field has
vanishing cohomology class in the Schur multiplier. -/
theorem FactorSet.cohomologyClass_eq_zero_of_isCyclic {k G : Type} [Field k] [IsAlgClosed k]
    [Group G] [Finite G] [IsCyclic G] (γ : FactorSet G kˣ) :
    γ.cohomologyClass = 0 :=
  schurMultiplier_eq_zero_of_isCyclic γ.cohomologyClass

/-- **Vanishing of the Clifford obstruction for a finite cyclic inertia quotient.** If `N ⊴ G`
and the inertia quotient `inertia A ⧸ N` of a nonzero finite-dimensional representation `A` with
scalar endomorphisms is finite cyclic over an algebraically closed field, then
`cliffordObstruction A hScalar = 0`. -/
theorem cliffordObstruction_eq_zero_of_isCyclic_quotient {k G : Type} [Field k] [IsAlgClosed k]
    [Group G] {N : Subgroup G} [N.Normal] (A : FDRep k N) [Nontrivial A]
    (hScalar : ∀ f : A ⟶ A, ∃ c : k, c • 𝟙 A = f)
    [Finite (inertia A ⧸ N.subgroupOf (inertia A))]
    [IsCyclic (inertia A ⧸ N.subgroupOf (inertia A))] :
    cliffordObstruction A hScalar = 0 :=
  schurMultiplier_eq_zero_of_isCyclic (cliffordObstruction A hScalar)

end CyclicObstruction

section CyclicExtension

variable {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [Group G] {N : Subgroup G} [N.Normal]

/-- **Cyclic-quotient Clifford extension (scalar-endomorphism form).** Let `N ⊴ G` and let
`A : FDRep k N` be a nonzero finite-dimensional representation over an algebraically closed field
`k` whose `N`-endomorphisms are scalars. If the inertia quotient `inertia A ⧸ N` is finite cyclic,
then `A` extends to an ordinary representation of `inertia A` on the same underlying space. -/
theorem exists_extension_of_isCyclic_quotient (A : FDRep k N) [Nontrivial A]
    (hScalar : ∀ f : A ⟶ A, ∃ c : k, c • 𝟙 A = f)
    [Finite (inertia A ⧸ N.subgroupOf (inertia A))]
    [IsCyclic (inertia A ⧸ N.subgroupOf (inertia A))] :
    ∃ σ : Representation k (inertia A) A, σ.comp (Subgroup.inclusion (le_inertia A)) = A.ρ := by
  obtain ⟨ρ, β, h⟩ := exists_isProjectiveInertiaExtension A hScalar
  let := h.isFactorSet
  obtain ⟨c, hc1, hc⟩ := IsFactorSet.exists_coboundary_of_isCyclic β
  have hmk_one (n : N) :
      ((Subgroup.inclusion (le_inertia A) n : inertia A) :
        inertia A ⧸ N.subgroupOf (inertia A)) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 n.property)
  have hrs := h.isProjectiveRep.rescale (fun t : inertia A ↦ (c t)⁻¹) (by simp [hc1])
  have htriv : (fun s t : inertia A ↦
      (c s)⁻¹ * (c t)⁻¹ * ((c (s * t : inertia A))⁻¹)⁻¹ * β s t) = 1 := by
    funext s t
    simp only [Pi.one_apply, inv_inv, QuotientGroup.mk_mul,
      hc (s : inertia A ⧸ _) (t : inertia A ⧸ _)]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_one]; abel
  rw [htriv] at hrs
  refine ⟨LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp hrs.toMonoidHom, ?_⟩
  ext n x
  have hval := congrFun hrs.coe_toMonoidHom (Subgroup.inclusion (le_inertia A) n)
  simp only [MonoidHom.comp_apply, LinearEquiv.automorphismGroup.toLinearMapMonoidHom_apply,
    hval, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearEquiv.smulOfUnit_apply,
    hmk_one, hc1, inv_one, Units.val_one, one_smul, h.apply_inclusion]

/-- **Cyclic-quotient Clifford extension for simple representations.** If `A : FDRep k N` is
simple over an algebraically closed field `k` and `inertia A ⧸ N` is finite cyclic, then `A`
extends to an ordinary representation of `inertia A` on the same carrier. -/
theorem exists_extension_of_simple_of_isCyclic_quotient (A : FDRep k N) [Simple A]
    [Finite (inertia A ⧸ N.subgroupOf (inertia A))]
    [IsCyclic (inertia A ⧸ N.subgroupOf (inertia A))] :
    ∃ σ : Representation k (inertia A) A, σ.comp (Subgroup.inclusion (le_inertia A)) = A.ρ := by
  have : Nontrivial A := (FDRep.isIrreducible_of_simple A).nontrivial
  exact exists_extension_of_isCyclic_quotient A
    (fun f ↦ CategoryTheory.endomorphism_simple_eq_smul_id k f)

/-- **Bundled `FDRep` cyclic-quotient Clifford extension.** Under the hypotheses of
`TauCeti.exists_extension_of_simple_of_isCyclic_quotient`, `A` extends to a simple object
`B : FDRep k (inertia A)` whose restriction to `N` is isomorphic to `A`. -/
theorem exists_fdRep_extension_of_isCyclic_quotient (A : FDRep k N) [Simple A]
    [Finite (inertia A ⧸ N.subgroupOf (inertia A))]
    [IsCyclic (inertia A ⧸ N.subgroupOf (inertia A))] :
    ∃ B : FDRep k (inertia A), Simple B ∧
      Nonempty ((Action.res (FGModuleCat k) (Subgroup.inclusion (le_inertia A))).obj B ≅ A) := by
  obtain ⟨σ, hσ⟩ := exists_extension_of_simple_of_isCyclic_quotient A
  refine ⟨FDRep.of σ, (FDRep.simple_iff_isIrreducible _).mpr <| by
    rw [FDRep.of_ρ']
    exact isIrreducible_of_comp (φ := Subgroup.inclusion (le_inertia A))
      (hσ.symm ▸ FDRep.isIrreducible_of_simple A),
    nonempty_fdRepIso_iff.mpr ⟨Representation.Equiv.mk (LinearEquiv.refl k A) fun n ↦
      LinearMap.ext fun x ↦ LinearMap.congr_fun (DFunLike.congr_fun hσ n) x⟩⟩

/-- **Full-inertia cyclic-quotient extension.** If `A : FDRep k N` is simple over an algebraically
closed field `k`, `inertia A = ⊤`, and `G ⧸ N` is finite cyclic, then `A` extends to a simple
representation `B : FDRep k G` with `N.resFDRep B ≅ A`. -/
theorem exists_extension_to_top_of_isCyclic_quotient (A : FDRep k N) [Simple A]
    (hT : inertia A = ⊤) [Finite (G ⧸ N)] [IsCyclic (G ⧸ N)] :
    ∃ B : FDRep k G, Simple B ∧ Nonempty (N.resFDRep B ≅ A) := by
  let eTop := inertiaTopEquiv hT
  let eQ := inertiaQuotientEquiv hT
  have : Finite (inertia A ⧸ N.subgroupOf (inertia A)) := Finite.of_equiv _ eQ.symm.toEquiv
  have : IsCyclic (inertia A ⧸ N.subgroupOf (inertia A)) :=
    isCyclic_of_surjective eQ.symm eQ.symm.surjective
  obtain ⟨σ, hσ⟩ := exists_extension_of_simple_of_isCyclic_quotient A
  let σG : Representation k G A := σ.comp eTop.symm.toMonoidHom
  have hcomp : σG.comp N.subtype = A.ρ := by
    ext n x
    have hsub : eTop.symm (n : G) = Subgroup.inclusion (le_inertia A) n := Subtype.ext rfl
    change σ (eTop.symm (n : G)) x = A.ρ n x
    rw [hsub]; exact LinearMap.congr_fun (DFunLike.congr_fun hσ n) x
  refine ⟨FDRep.of σG, (FDRep.simple_iff_isIrreducible _).mpr <| by
    rw [FDRep.of_ρ']
    exact isIrreducible_of_comp (φ := N.subtype) (hcomp.symm ▸ FDRep.isIrreducible_of_simple A),
    nonempty_fdRepIso_iff.mpr ⟨Representation.Equiv.mk (LinearEquiv.refl k A) fun n ↦
      LinearMap.ext fun x ↦ LinearMap.congr_fun (DFunLike.congr_fun hcomp n) x⟩⟩

end CyclicExtension

/-! ### Section 2: Inflation, Projection Formula, and Gallagher's Theorem -/

section Inflation

variable {k : Type u} {G : Type v} [Field k] [Group G] (N : Subgroup G) [N.Normal]

/-- **Inflation of a quotient representation**: pulls a finite-dimensional representation
`U : FDRep k (G ⧸ N)` back along `QuotientGroup.mk' N` to `FDRep k G`. -/
@[expose]
noncomputable def inflFDRep (U : FDRep k (G ⧸ N)) : FDRep k G :=
  (Action.res (FGModuleCat k) (QuotientGroup.mk' N)).obj U

/-- Definitional unfolding of `TauCeti.inflFDRep`. -/
theorem inflFDRep_def (U : FDRep k (G ⧸ N)) :
    inflFDRep N U = (Action.res (FGModuleCat k) (QuotientGroup.mk' N)).obj U := rfl

/-- The action of `g : G` on `inflFDRep N U` is the action of `QuotientGroup.mk g` on `U`. -/
@[simp] theorem inflFDRep_ρ_apply (U : FDRep k (G ⧸ N)) (g : G) (x : U) :
    (inflFDRep N U).ρ g x = U.ρ (QuotientGroup.mk g) x := rfl

/-- The character of an inflated representation is the pullback of the quotient character. -/
@[simp] theorem character_inflFDRep (U : FDRep k (G ⧸ N)) (g : G) :
    (inflFDRep N U).character g = U.character (QuotientGroup.mk g) := rfl

/-- Inflation preserves the vector-space dimension. -/
@[simp] theorem finrank_inflFDRep (U : FDRep k (G ⧸ N)) :
    Module.finrank k (inflFDRep N U) = Module.finrank k U := rfl

/-- Functoriality of `TauCeti.inflFDRep` on isomorphisms. -/
noncomputable def inflFDRepIso {U₁ U₂ : FDRep k (G ⧸ N)} (e : U₁ ≅ U₂) :
    inflFDRep N U₁ ≅ inflFDRep N U₂ :=
  (Action.res (FGModuleCat k) (QuotientGroup.mk' N)).mapIso e

/-- An inflated representation is simple if and only if the underlying quotient representation is
simple. -/
@[simp]
theorem simple_inflFDRep_iff (U : FDRep k (G ⧸ N)) :
    Simple (inflFDRep N U) ↔ Simple U := by
  rw [FDRep.simple_iff_isIrreducible, FDRep.simple_iff_isIrreducible]
  exact isIrreducible_comp_iff_of_surjective U.ρ (QuotientGroup.mk'_surjective N)

end Inflation

section GallagherHelpers

open scoped TensorProduct

variable {k : Type u} {G : Type v} [Field k] [Group G] {N : Subgroup G} [N.Normal]

private theorem inertia_eq_top_of_extension {A : FDRep k N} {B : FDRep k G}
    (hExt : Nonempty (N.resFDRep B ≅ A)) : inertia A = ⊤ := by
  obtain ⟨e⟩ := hExt; rw [← inertia_congr e, FDRep.inertia_resFDRep]

private noncomputable def resCarrierEquiv {A : FDRep k N} {B : FDRep k G}
    (e : Representation.Equiv (N.resFDRep B).ρ A.ρ) : B ≃ₗ[k] A := e.toLinearEquiv

private noncomputable def inflCarrierEquiv (U : FDRep k (G ⧸ N)) : inflFDRep N U ≃ₗ[k] U :=
  LinearEquiv.refl k U

private theorem projectiveExtensionOfExtension {A : FDRep k N} {B : FDRep k G}
    (e : Representation.Equiv (N.resFDRep B).ρ A.ρ) :
    IsProjectiveInertiaExtension A
      (fun t : inertia A ↦ (resCarrierEquiv e).symm.trans
        (((LinearMap.GeneralLinearGroup.generalLinearEquiv k B).toMonoidHom
          (B.ρ.toHomUnits (t : G))).trans (resCarrierEquiv e))) 1 := by
  let eB : B ≃ₗ[k] A := resCarrierEquiv e
  let π : inertia A →* (A ≃ₗ[k] A) :=
    { toFun t := eB.symm.trans
        (((LinearMap.GeneralLinearGroup.generalLinearEquiv k B).toMonoidHom
          (B.ρ.toHomUnits (t : G))).trans eB)
      map_one' := by
        ext x; change eB (B.ρ 1 (eB.symm x)) = x; rw [map_one]; exact eB.apply_symm_apply x
      map_mul' s t := by
        ext x
        change eB (B.ρ ((s : G) * (t : G)) (eB.symm x)) =
          eB (B.ρ (s : G) (eB.symm (eB (B.ρ (t : G) (eB.symm x)))))
        rw [map_mul, mul_apply_eq_comp, eB.symm_apply_apply] }
  refine ⟨IsProjectiveRep.of_monoidHom π, fun n x ↦ ?_⟩
  change eB (B.ρ (n : G) (eB.symm x)) = A.ρ n x
  have hinter : eB (B.ρ (n : G) (eB.symm x)) = A.ρ n (eB (eB.symm x)) :=
    LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' n) (eB.symm x)
  simpa using hinter

private noncomputable def inertiaQuotientAut {A : FDRep k N} (hT : inertia A = ⊤)
    (U : FDRep k (G ⧸ N)) :
    (inertia A ⧸ N.subgroupOf (inertia A)) →* (U ≃ₗ[k] U) :=
  ((LinearMap.GeneralLinearGroup.generalLinearEquiv k U).toMonoidHom.comp U.ρ.toHomUnits).comp
    (inertiaQuotientEquiv hT).toMonoidHom

private theorem isProjectiveRep_inertiaQuotientAut {A : FDRep k N} (hT : inertia A = ⊤)
    (U : FDRep k (G ⧸ N)) :
    IsProjectiveRep (inertiaQuotientAut hT U)
      (fun a b : inertia A ⧸ N.subgroupOf (inertia A) ↦
        ((1 : (inertia A ⧸ N.subgroupOf (inertia A)) →
          (inertia A ⧸ N.subgroupOf (inertia A)) → kˣ) a b)⁻¹) := by
  convert IsProjectiveRep.of_monoidHom (inertiaQuotientAut hT U)

private noncomputable def tensorInflEquivTensorRep {A : FDRep k N} {B : FDRep k G}
    (e : Representation.Equiv (N.resFDRep B).ρ A.ρ) (hT : inertia A = ⊤) (U : FDRep k (G ⧸ N)) :
    Representation.Equiv (((B ⊗ inflFDRep N U : FDRep k G).ρ).comp (inertia A).subtype)
      ((projectiveExtensionOfExtension e).tensorRep (isProjectiveRep_inertiaQuotientAut hT U)) := by
  refine Representation.Equiv.mk (TensorProduct.congr (resCarrierEquiv e) (inflCarrierEquiv U))
    fun t ↦ TensorProduct.ext' fun b y ↦ ?_
  change (resCarrierEquiv e) (B.ρ (t : G) b) ⊗ₜ[k] U.ρ (QuotientGroup.mk (t : G))
      (inflCarrierEquiv U y) =
    (projectiveExtensionOfExtension e).tensorRep (isProjectiveRep_inertiaQuotientAut hT U) t
      ((resCarrierEquiv e) b ⊗ₜ[k] (inflCarrierEquiv U y))
  rw [IsProjectiveInertiaExtension.tensorRep_tmul]
  simp [inertiaQuotientAut, inertiaQuotientEquiv_mk]

end GallagherHelpers

section GallagherBijection

variable {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [Group G] {N : Subgroup G} [N.Normal]

/-- **Gallagher's irreducibility theorem.** Let `N ⊴ G`, let `A : FDRep k N` be simple over an
algebraically closed field `k`, and let `B : FDRep k G` extend `A` (`N.resFDRep B ≅ A`). Then for
every `U : FDRep k (G ⧸ N)`, `B ⊗ inflFDRep N U` is simple if and only if `U` is simple. -/
theorem gallagher_simple_tensor_infl_iff {A : FDRep k N} [Simple A] {B : FDRep k G}
    (hExt : Nonempty (N.resFDRep B ≅ A)) (U : FDRep k (G ⧸ N)) :
    Simple (B ⊗ inflFDRep N U) ↔ Simple U := by
  have hT : inertia A = ⊤ := inertia_eq_top_of_extension hExt
  obtain ⟨e⟩ := nonempty_fdRepIso_iff.mp hExt
  let h := projectiveExtensionOfExtension e
  let hU' := isProjectiveRep_inertiaQuotientAut hT U
  have hbridge := tensorInflEquivTensorRep e hT U
  have hsub_surj : Function.Surjective (inertia A).subtype := fun g ↦
    ⟨⟨g, hT ▸ Subgroup.mem_top g⟩, rfl⟩
  rw [FDRep.simple_iff_isIrreducible, FDRep.simple_iff_isIrreducible,
    ← isIrreducible_comp_iff_of_surjective (B ⊗ inflFDRep N U).ρ hsub_surj]
  have heq : Representation.IsIrreducible ((B ⊗ inflFDRep N U).ρ.comp (inertia A).subtype) ↔
      Representation.IsIrreducible (h.tensorRep hU') :=
    ⟨fun hi ↦ Representation.isIrreducible_of_linearEquiv hbridge.toLinearEquiv
        hbridge.toIntertwiningMap.isIntertwining hi,
     fun hi ↦ Representation.isIrreducible_of_linearEquiv hbridge.symm.toLinearEquiv
        hbridge.symm.toIntertwiningMap.isIntertwining hi⟩
  rw [heq, h.isIrreducible_tensorRep_iff hU']
  let eQ := inertiaQuotientEquiv hT
  constructor
  · rintro ⟨_, hsub⟩
    refine { exists_pair_ne := ?_, eq_bot_or_eq_top := fun W ↦ ?_ }
    · obtain ⟨y, hy⟩ := exists_ne (0 : U)
      refine ⟨⊥, ⊤, fun hbt ↦ hy ?_⟩
      have hy' : y ∈ (⊤ : Subrepresentation U.ρ).toSubmodule := by
        rw [Subrepresentation.toSubmodule_top]; exact Submodule.mem_top
      rwa [← hbt, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hy'
    · rcases hsub W.toSubmodule (fun q y hy ↦ W.apply_mem_toSubmodule (eQ q) hy) with hW | hW
      · exact Or.inl (Subrepresentation.toSubmodule_injective hW)
      · exact Or.inr (Subrepresentation.toSubmodule_injective hW)
  · intro hUirr
    refine ⟨hUirr.nontrivial, fun p hp ↦ ?_⟩
    let W : Subrepresentation U.ρ := ⟨p, fun q _ hy ↦ by
      have := hp (eQ.symm q) _ hy; simpa [inertiaQuotientAut, eQ] using this⟩
    rcases hUirr.eq_bot_or_eq_top W with hW | hW
    · exact Or.inl (congrArg Subrepresentation.toSubmodule hW)
    · exact Or.inr (congrArg Subrepresentation.toSubmodule hW)

/-- Instance-friendly form of `TauCeti.gallagher_simple_tensor_infl_iff`: tensoring an extension
`B` of a simple `A` with an inflated simple representation yields a simple representation. -/
theorem gallagher_simple_tensor_infl {A : FDRep k N} [Simple A] {B : FDRep k G}
    (hExt : Nonempty (N.resFDRep B ≅ A)) (U : FDRep k (G ⧸ N)) [Simple U] :
    Simple (B ⊗ inflFDRep N U) :=
  (gallagher_simple_tensor_infl_iff hExt U).mpr inferInstance

/-- **Gallagher's uniqueness (injectivity) theorem.** Let `N ⊴ G`, let `A : FDRep k N` be simple
over an algebraically closed field `k`, and let `B : FDRep k G` extend `A`. Then for any
`U₁, U₂ : FDRep k (G ⧸ N)`, `B ⊗ inflFDRep N U₁ ≅ B ⊗ inflFDRep N U₂` if and only if
`U₁ ≅ U₂`. -/
theorem gallagher_nonempty_iso_tensor_infl_iff {A : FDRep k N} [Simple A] {B : FDRep k G}
    (hExt : Nonempty (N.resFDRep B ≅ A)) (U₁ U₂ : FDRep k (G ⧸ N)) :
    Nonempty (B ⊗ inflFDRep N U₁ ≅ B ⊗ inflFDRep N U₂) ↔ Nonempty (U₁ ≅ U₂) := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨eU⟩ ↦ ⟨Iso.refl B ⊗ᵢ inflFDRepIso N eU⟩⟩
  have hT : inertia A = ⊤ := inertia_eq_top_of_extension hExt
  obtain ⟨e⟩ := nonempty_fdRepIso_iff.mp hExt
  let h := projectiveExtensionOfExtension e
  let eQ := inertiaQuotientEquiv hT
  let hU₁ := isProjectiveRep_inertiaQuotientAut hT U₁
  let hU₂ := isProjectiveRep_inertiaQuotientAut hT U₂
  obtain ⟨φe⟩ := nonempty_fdRepIso_iff.mp ⟨φ⟩
  let φres : Representation.Equiv ((B ⊗ inflFDRep N U₁).ρ.comp (inertia A).subtype)
      ((B ⊗ inflFDRep N U₂).ρ.comp (inertia A).subtype) :=
    Representation.Equiv.mk φe.toLinearEquiv fun t ↦ φe.toIntertwiningMap.isIntertwining' t.val
  let ψ : Representation.Equiv (h.tensorRep hU₁) (h.tensorRep hU₂) :=
    ((tensorInflEquivTensorRep e hT U₁).symm.trans φres).trans (tensorInflEquivTensorRep e hT U₂)
  let ψN : Representation.Equiv ((h.tensorRep hU₁).comp (Subgroup.inclusion (le_inertia A)))
      ((h.tensorRep hU₂).comp (Subgroup.inclusion (le_inertia A))) :=
    Representation.Equiv.mk ψ.toLinearEquiv fun n ↦
      ψ.toIntertwiningMap.isIntertwining' (Subgroup.inclusion (le_inertia A) n)
  let post : Representation.IntertwiningMap A.ρ
        ((h.tensorRep hU₁).comp (Subgroup.inclusion (le_inertia A))) ≃ₗ[k]
      Representation.IntertwiningMap A.ρ
        ((h.tensorRep hU₂).comp (Subgroup.inclusion (le_inertia A))) :=
    { toFun f := ψN.toIntertwiningMap.comp f
      invFun g := ψN.symm.toIntertwiningMap.comp g
      map_add' f g := by ext x; exact map_add ψ (f x) (g x)
      map_smul' c f := by ext x; exact map_smul ψ c (f x)
      left_inv f := by ext x; exact ψ.symm_apply_apply (f x)
      right_inv g := by ext x; exact ψ.apply_symm_apply (g x) }
  have hpost_comm (q : inertia A ⧸ N.subgroupOf (inertia A))
      (f : Representation.IntertwiningMap A.ρ
        ((h.tensorRep hU₁).comp (Subgroup.inclusion (le_inertia A)))) :
      post (h.homAction (h.tensorRep hU₁) q f) = h.homAction (h.tensorRep hU₂) q (post f) := by
    induction q using QuotientGroup.induction_on with | H t =>
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)
    change ψ (h.homAction (h.tensorRep hU₁) t f x) = h.homAction (h.tensorRep hU₂) t (post f) x
    rw [h.homAction_mk_apply, h.homAction_mk_apply]
    exact LinearMap.congr_fun (ψ.toIntertwiningMap.isIntertwining' t) _
  let t₁ := LinearEquiv.ofBijective (h.tmulIntertwining hU₁) (h.tmulIntertwining_bijective hU₁)
  let t₂ := LinearEquiv.ofBijective (h.tmulIntertwining hU₂) (h.tmulIntertwining_bijective hU₂)
  let eU : U₁ ≃ₗ[k] U₂ := (t₁.trans post).trans t₂.symm
  refine nonempty_fdRepIso_iff.mpr ⟨Representation.Equiv.mk eU fun q ↦ LinearMap.ext fun y ↦ ?_⟩
  change eU (U₁.ρ q y) = U₂.ρ q (eU y)
  have hq : U₁.ρ q y = inertiaQuotientAut hT U₁ (eQ.symm q) y := by simp [inertiaQuotientAut, eQ]
  have hq₂ (z : U₂) : U₂.ρ q z = inertiaQuotientAut hT U₂ (eQ.symm q) z := by
    simp [inertiaQuotientAut, eQ]
  rw [hq, hq₂]
  apply t₂.injective
  have h1 (z : U₁) : t₂ (eU z) = post (t₁ z) := t₂.apply_symm_apply _
  have ht₁ (z : U₁) : t₁ z = h.tmulIntertwining hU₁ z := rfl
  have ht₂ (z : U₂) : t₂ z = h.tmulIntertwining hU₂ z := rfl
  rw [h1, ht₁, ← h.homAction_tmulIntertwining hU₁, hpost_comm, ← ht₁, ← h1, ht₂, ht₂,
    h.homAction_tmulIntertwining hU₂]

/-- For a nontrivial representation `U` of `G ⧸ N` and an extension `B` of a simple `A`, the
tensor product `B ⊗ inflFDRep N U` lies over `A`. -/
theorem gallagher_liesOver_tensor_infl {A : FDRep k N} [Simple A] {B : FDRep k G}
    (hExt : Nonempty (N.resFDRep B ≅ A)) (U : FDRep k (G ⧸ N)) [Nontrivial U] :
    (B ⊗ inflFDRep N U).LiesOver N.subtype A := by
  open scoped TensorProduct in
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : U)
  obtain ⟨e⟩ := nonempty_fdRepIso_iff.mp hExt
  have hT : inertia A = ⊤ := inertia_eq_top_of_extension hExt
  let h := projectiveExtensionOfExtension e
  let hU' := isProjectiveRep_inertiaQuotientAut hT U
  let eB : B ≃ₗ[k] A := resCarrierEquiv e
  let fLin : A →ₗ[k] (B ⊗ inflFDRep N U : FDRep k G) :=
    ((TensorProduct.mk k B U).flip y₀).comp eB.symm.toLinearMap
  let fInt : Representation.IntertwiningMap A.ρ (N.resFDRep (B ⊗ inflFDRep N U)).ρ :=
    fLin.intertwiningMap_of_isIntertwiningMap _ _ fun n x ↦ by
      have hmk : (QuotientGroup.mk (n : G) : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).2 n.property
      change eB.symm (A.ρ n x) ⊗ₜ y₀ =
        B.ρ (n : G) (eB.symm x) ⊗ₜ U.ρ (QuotientGroup.mk (n : G)) y₀
      rw [hmk, map_one, one_apply_eq_self]
      congr 1; exact LinearMap.congr_fun (e.symm.toIntertwiningMap.isIntertwining' n) x
  refine FDRep.liesOver_iff.mpr
    ⟨FDRep.forget₂HomLinearEquiv A (N.resFDRep (B ⊗ inflFDRep N U)) (Rep.ofHom fInt), fun hzero ↦
      hy₀ ((h.tmulIntertwining_bijective hU').1
        (Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)))⟩
  have hx : TensorProduct.tmul k (eB.symm x) y₀ = 0 := ConcreteCategory.congr_hom hzero x
  have hx' := congrArg (TensorProduct.congr eB (LinearEquiv.refl k U)) hx
  simp only [TensorProduct.congr_tmul, LinearEquiv.apply_symm_apply, LinearEquiv.refl_apply,
    map_zero] at hx'
  change h.tmulIntertwining hU' y₀ x = h.tmulIntertwining hU' 0 x
  rw [h.tmulIntertwining_apply_apply, h.tmulIntertwining_apply_apply, TensorProduct.tmul_zero]
  exact hx'

/-- **Gallagher's surjectivity (classification) theorem.** Let `N ⊴ G`, let `A : FDRep k N` be
simple over an algebraically closed field `k`, and let `B : FDRep k G` extend `A`. Every simple
`W : FDRep k G` lying over `A` is isomorphic to `B ⊗ inflFDRep N U` for some simple
`U : FDRep k (G ⧸ N)`. -/
theorem gallagher_exists_simple_iso_tensor_infl {A : FDRep k N} [Simple A] {B : FDRep k G}
    (hExt : Nonempty (N.resFDRep B ≅ A)) (W : FDRep k G) [Simple W]
    (hW : W.LiesOver N.subtype A) :
    ∃ U : FDRep k (G ⧸ N), Simple U ∧ Nonempty (B ⊗ inflFDRep N U ≅ W) := by
  have hT : inertia A = ⊤ := inertia_eq_top_of_extension hExt
  obtain ⟨e⟩ := nonempty_fdRepIso_iff.mp hExt
  let h := projectiveExtensionOfExtension e
  let eQ := inertiaQuotientEquiv hT
  let σ : Representation k (inertia A) W := W.ρ.comp (inertia A).subtype
  have hσirr : Representation.IsIrreducible σ :=
    (isIrreducible_comp_iff_of_surjective W.ρ
      fun g ↦ ⟨⟨g, hT ▸ Subgroup.mem_top g⟩, rfl⟩).mpr (FDRep.isIrreducible_of_simple W)
  obtain ⟨fCat, hfCat⟩ := FDRep.liesOver_iff.mp hW
  let φ : Representation.IntertwiningMap A.ρ (σ.comp (Subgroup.inclusion (le_inertia A))) :=
    ((FDRep.forget₂HomLinearEquiv A (N.resFDRep W)).symm fCat).hom
  have hφ : φ ≠ 0 := fun h0 ↦ hfCat
    (by apply Action.Hom.ext; ext x; exact DFunLike.congr_fun h0 x)
  let M := Representation.IntertwiningMap A.ρ (σ.comp (Subgroup.inclusion (le_inertia A)))
  have : Module.Finite k M := Module.Finite.of_injective
    ({ toFun := Representation.IntertwiningMap.toLinearMap
       map_add' _ _ := rfl
       map_smul' _ _ := rfl } : M →ₗ[k] (A →ₗ[k] W))
    fun _ _ h' ↦ Representation.IntertwiningMap.ext h'
  have hproj : IsProjectiveRep (h.homAction σ)
      (1 : (inertia A ⧸ N.subgroupOf (inertia A)) →
        (inertia A ⧸ N.subgroupOf (inertia A)) → kˣ) := by
    convert h.isProjectiveRep_homAction σ
  let ρU : Representation k (G ⧸ N) M :=
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp hproj.toMonoidHom).comp
      eQ.symm.toMonoidHom
  let U : FDRep k (G ⧸ N) := FDRep.of ρU
  have hUirr : Representation.IsIrreducible U.ρ := by
    rw [FDRep.of_ρ']
    refine { exists_pair_ne := ?_, eq_bot_or_eq_top := fun S ↦ ?_ }
    · refine ⟨⊥, ⊤, fun hbt ↦ hφ ?_⟩
      have hmem : φ ∈ (⊤ : Subrepresentation ρU).toSubmodule := by
        rw [Subrepresentation.toSubmodule_top]; exact Submodule.mem_top
      rwa [← hbt, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hmem
    · have hstab : ∀ q, ∀ ψ ∈ S.toSubmodule, h.homAction σ q ψ ∈ S.toSubmodule := fun q ψ hψ ↦ by
        have hact := S.apply_mem_toSubmodule (eQ q) hψ
        have hval := congrFun hproj.coe_toMonoidHom q
        simpa [ρU, hval] using hact
      rcases h.eq_bot_or_eq_top_of_homAction_mem σ hφ S.toSubmodule hstab with hS | hS
      · exact Or.inl (Subrepresentation.toSubmodule_injective hS)
      · exact Or.inr (Subrepresentation.toSubmodule_injective hS)
  let hU' := isProjectiveRep_inertiaQuotientAut hT U
  have hten_eq : h.tensorRep hU' = h.tensorRep (h.isProjectiveRep_homAction σ) := by
    refine MonoidHom.ext fun t ↦ TensorProduct.ext' fun a ψ ↦ ?_
    rw [h.tensorRep_tmul, h.tensorRep_tmul]; congr 1
    change ρU (eQ (QuotientGroup.mk t)) ψ = h.homAction σ (QuotientGroup.mk t) ψ
    simp [ρU]
  let eTensor : Representation.Equiv ((B ⊗ inflFDRep N U).ρ.comp (inertia A).subtype) σ :=
    (tensorInflEquivTensorRep e hT U).trans
      ((Representation.Equiv.mk (LinearEquiv.refl k _) fun t ↦ by rw [hten_eq]; rfl).trans
        (h.tensorRepEquiv σ hφ))
  refine ⟨U, (FDRep.simple_iff_isIrreducible U).mpr hUirr,
    nonempty_fdRepIso_iff.mpr ⟨Representation.Equiv.mk eTensor.toLinearEquiv
      fun g ↦ eTensor.toIntertwiningMap.isIntertwining' ⟨g, hT ▸ Subgroup.mem_top g⟩⟩⟩

/-- **Combined Gallagher correspondence.** For a simple `A : FDRep k N` extending to
`B : FDRep k G` over an algebraically closed field `k`, a simple `W : FDRep k G` lies over `A` if
and only if `W ≅ B ⊗ inflFDRep N U` for some simple `U : FDRep k (G ⧸ N)`. -/
theorem gallagher_liesOver_iff {A : FDRep k N} [Simple A] {B : FDRep k G}
    (hExt : Nonempty (N.resFDRep B ≅ A)) (W : FDRep k G) [Simple W] :
    W.LiesOver N.subtype A ↔
      ∃ U : FDRep k (G ⧸ N), Simple U ∧ Nonempty (B ⊗ inflFDRep N U ≅ W) := by
  refine ⟨gallagher_exists_simple_iso_tensor_infl hExt W, fun ⟨U, _, ⟨eU⟩⟩ ↦ ?_⟩
  have : Nontrivial U := (FDRep.isIrreducible_of_simple U).nontrivial
  exact (gallagher_liesOver_tensor_infl hExt U).of_iso_left eU

/-- **Gallagher's multiplicity identity.** For a finite-index normal subgroup `N ⊴ G`, a simple
`A : FDRep k N` extending to `B : FDRep k G` over an algebraically closed field `k`, and any
`U : FDRep k (G ⧸ N)`, the dimension of `indFDRep A ⟶ B ⊗ inflFDRep N U` equals
`Module.finrank k U`. -/
theorem gallagher_finrank_hom_indFDRep [N.FiniteIndex] {A : FDRep k N} [Simple A]
    {B : FDRep k G} (hExt : Nonempty (N.resFDRep B ≅ A)) (U : FDRep k (G ⧸ N)) :
    Module.finrank k (indFDRep A ⟶ B ⊗ inflFDRep N U) = Module.finrank k U := by
  rw [FDRep.finrank_hom_indFDRep]
  have hT : inertia A = ⊤ := inertia_eq_top_of_extension hExt
  obtain ⟨e⟩ := nonempty_fdRepIso_iff.mp hExt
  let h := projectiveExtensionOfExtension e
  let hU' := isProjectiveRep_inertiaQuotientAut hT U
  let eBridge := tensorInflEquivTensorRep e hT U
  let eBridgeN : Representation.Equiv (N.resFDRep (B ⊗ inflFDRep N U)).ρ
      ((h.tensorRep hU').comp (Subgroup.inclusion (le_inertia A))) :=
    Representation.Equiv.mk eBridge.toLinearEquiv fun n ↦
      eBridge.toIntertwiningMap.isIntertwining' (Subgroup.inclusion (le_inertia A) n)
  let eHom : (A ⟶ N.resFDRep (B ⊗ inflFDRep N U)) ≃ₗ[k]
      Representation.IntertwiningMap A.ρ
        ((h.tensorRep hU').comp (Subgroup.inclusion (le_inertia A))) :=
    { toFun f := eBridgeN.toIntertwiningMap.comp
        ((FDRep.forget₂HomLinearEquiv A (N.resFDRep (B ⊗ inflFDRep N U))).symm f).hom
      invFun g := FDRep.forget₂HomLinearEquiv A (N.resFDRep (B ⊗ inflFDRep N U))
        (Rep.ofHom (eBridgeN.symm.toIntertwiningMap.comp g))
      map_add' f g := by ext x; exact map_add eBridge (f.hom.hom.hom x) (g.hom.hom.hom x)
      map_smul' c f := by ext x; exact map_smul eBridge c (f.hom.hom.hom x)
      left_inv f := by
        apply Action.Hom.ext; ext x; exact eBridge.symm_apply_apply (f.hom.hom.hom x)
      right_inv g := by ext x; exact eBridge.apply_symm_apply (g x) }
  rw [LinearEquiv.finrank_eq eHom, ← LinearEquiv.finrank_eq
    (LinearEquiv.ofBijective (h.tmulIntertwining hU') (h.tmulIntertwining_bijective hU'))]

end GallagherBijection

section ProjectionAndCharacter

/-- **Finite-dimensional projection formula for restricted representations.** For any finite-index
subgroup `S ≤ G` and `B : FDRep k G`, `indFDRep (S.resFDRep B) ≅ B ⊗ indFDRep (𝟙_ (FDRep k S))`. -/
noncomputable def indFDRepResFDRepIso {k G : Type u} [Field k] [Group G] (S : Subgroup G)
    [S.FiniteIndex] (B : FDRep k G) :
    indFDRep (S.resFDRep B) ≅ B ⊗ indFDRep (𝟙_ (FDRep k S)) :=
  eqToIso (indFDRepFunctor_obj (S.resFDRep B)).symm ≪≫
    (indFDRepFunctor (k := k) (S := S)).mapIso (λ_ (S.resFDRep B)).symm ≪≫
    eqToIso (indFDRepFunctor_obj (𝟙_ (FDRep k S) ⊗ S.resFDRep B)) ≪≫
    indFDRepProjection (𝟙_ (FDRep k S)) B ≪≫ β_ (indFDRep (𝟙_ (FDRep k S))) B

/-- **Character-level projection formula.** For any finite-index subgroup `S ≤ G` and
`B : FDRep k G` over any field `k`, the character of `indFDRep (S.resFDRep B)` is the pointwise
product of `B.character` and the permutation character of `indFDRep (trivial)`. -/
theorem character_indFDRep_resFDRep {k : Type u} {G : Type v} [Field k] [Group G]
    (S : Subgroup G) [S.FiniteIndex] (B : FDRep k G) (g : G) :
    (indFDRep (S.resFDRep B)).character g =
      B.character g * (indFDRep (FDRep.of (Representation.trivial k S k))).character g := by
  have hB : B.character ∈ ClassFunction k G := ClassFunction.mem_iff.mpr B.char_conj
  have hchar : (S.resFDRep B).character =
      (B.character ∘ S.subtype) * (FDRep.of (Representation.trivial k S k)).character :=
    funext fun s ↦ by
      rw [Pi.mul_apply, Function.comp_apply, FDRep.character_of_trivial, mul_one]
      exact B.character_actionRes S.subtype s
  rw [← Subgroup.indClassFun_ofFDRep_character, ← Subgroup.indClassFun_ofFDRep_character, hchar]
  exact congrFun (Subgroup.indClassFun_comp_subtype_mul S hB _) g

/-- **Induced trivial character of a finite-index normal subgroup.** For `N ⊴ G` of finite index,
the character of `indFDRep (trivial)` evaluates to `(N.index : k)` on `N` and `0` off `N`. -/
theorem character_indFDRep_trivial_of_normal {k : Type u} {G : Type v} [Field k] [Group G]
    (N : Subgroup G) [N.Normal] [N.FiniteIndex] (g : G) :
    (indFDRep (FDRep.of (Representation.trivial k N k))).character g =
      by classical exact if g ∈ N then (N.index : k) else 0 := by
  classical
  rw [character_indFDRep, FDRep.of_ρ', char_ind_trivial]
  by_cases hg : g ∈ N
  · rw [ite_eq_left hg]
    have hfix : ∀ q : G ⧸ N, g • q = q := fun q ↦ by
      induction q using QuotientGroup.induction_on with | H x =>
      change (QuotientGroup.mk (g * x) : G ⧸ N) = QuotientGroup.mk x
      rw [QuotientGroup.eq, show (g * x)⁻¹ * x = x⁻¹ * g⁻¹ * x by group]
      exact (inferInstance : N.Normal).conj_mem' g⁻¹ (N.inv_mem hg) x
    rw [Nat.card_congr ⟨Subtype.val, fun q ↦ ⟨q, hfix q⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      Subgroup.index_eq_card]
  · rw [ite_eq_right hg]
    have : IsEmpty {q : G ⧸ N // g • q = q} := ⟨fun ⟨q, hq⟩ ↦ by
      induction q using QuotientGroup.induction_on with | H x =>
      change (QuotientGroup.mk (g * x) : G ⧸ N) = QuotientGroup.mk x at hq
      rw [QuotientGroup.eq] at hq
      have h1 := (inferInstance : N.Normal).conj_mem _ hq x
      rw [show x * ((g * x)⁻¹ * x) * x⁻¹ = g⁻¹ by group] at h1
      exact hg (N.inv_mem_iff.mp h1)⟩
    simp

/-- **Gallagher's character decomposition.** Let `N ⊴ G` be a finite-index normal subgroup over an
algebraically closed field `k` in which `[G : N]` is invertible, and let `B : FDRep k G` extend
`A : FDRep k N`. Then the character of `indFDRep A` decomposes over `Irr(G ⧸ N)` as
`χ_{Ind A} = ∑_i deg(β_i) · χ_{B ⊗ infl β_i}`. -/
theorem gallagher_character_indFDRep {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [Group G]
    {N : Subgroup G} [N.Normal] [N.FiniteIndex] [Invertible (Nat.card (G ⧸ N) : k)]
    {A : FDRep k N} {B : FDRep k G} (hExt : Nonempty (N.resFDRep B ≅ A)) (g : G) :
    (indFDRep A).character g =
      ∑ i : Fin (Nat.card (ConjClasses (G ⧸ N))),
        (characterDegree k (G := G ⧸ N) i : k) *
          (B ⊗ inflFDRep N
            (FDRep.of (irreducibleRepresentation k (G := G ⧸ N) i))).character g := by
  classical
  obtain ⟨e⟩ := hExt
  obtain ⟨eInd⟩ := nonempty_iso_indFDRep (S := N) e
  rw [← FDRep.char_iso eInd, character_indFDRep_resFDRep, character_indFDRep_trivial_of_normal]
  let q : G ⧸ N := QuotientGroup.mk g
  have hcol := card_conjClass_mul_sum_characterTable_mul_characterTable_inv
    (k := k) (1 : G ⧸ N) q⁻¹
  have hcard1 : Nat.card (ConjClasses.mk (1 : G ⧸ N)).carrier = 1 := by
    rw [show (ConjClasses.mk (1 : G ⧸ N)).carrier = {1} by ext x; simp]; exact Nat.card_unique
  have hconj1 : IsConj (1 : G ⧸ N) q⁻¹ ↔ g ∈ N := by
    rw [isConj_one_right, inv_eq_one]; exact QuotientGroup.eq_one_iff g
  have hdeg (i : Fin (Nat.card (ConjClasses (G ⧸ N)))) :
      characterTable k (G ⧸ N) i (ConjClasses.mk (1 : G ⧸ N)) =
        (characterDegree k (G := G ⧸ N) i : k) := characterTable_one (k := k) (G := G ⧸ N) i
  simp only [hcard1, Nat.cast_one, one_mul, inv_inv, hdeg, characterTable_apply,
    hconj1, ← Subgroup.index_eq_card] at hcol
  rw [← hcol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [FDRep.char_tensor, Pi.mul_apply, character_inflFDRep, FDRep.character_of,
    character_irreducibleRepresentation]; ring

end ProjectionAndCharacter

/-! ### Section 3: Index-Two Normal Subgroup Dichotomy -/

section IndexTwoSignChar

variable (k : Type u) [CommRing k] {G : Type v} [Group G] (N : Subgroup G)

/-- **The sign character of an index-two subgroup**: the homomorphism `G →* kˣ` sending elements
of `N` to `1` and elements outside `N` to `-1`. -/
@[expose]
noncomputable def indexTwoSignChar (hindex : N.index = 2) : G →* kˣ :=
  (Units.map (Int.castRingHom k).toMonoidHom).comp (N.signIndicatorHom (hindex ▸ dvd_rfl))

/-- Definitional unfolding of `TauCeti.indexTwoSignChar`. -/
theorem indexTwoSignChar_def (hindex : N.index = 2) :
    indexTwoSignChar k N hindex =
      (Units.map (Int.castRingHom k).toMonoidHom).comp (N.signIndicatorHom (hindex ▸ dvd_rfl)) :=
  rfl

variable {k N}

@[simp] theorem indexTwoSignChar_of_mem (hindex : N.index = 2) {g : G} (hg : g ∈ N) :
    indexTwoSignChar k N hindex g = 1 := by simp [indexTwoSignChar, hg]

@[simp] theorem indexTwoSignChar_of_notMem (hindex : N.index = 2) {g : G} (hg : g ∉ N) :
    indexTwoSignChar k N hindex g = -1 := by simp [indexTwoSignChar, hg]

@[simp] theorem indexTwoSignChar_mul_self (hindex : N.index = 2) :
    indexTwoSignChar k N hindex * indexTwoSignChar k N hindex = 1 := by
  ext g; by_cases hg : g ∈ N <;> simp [hg]

@[simp] theorem indexTwoSignChar_comp_subtype (hindex : N.index = 2) :
    (indexTwoSignChar k N hindex).comp N.subtype = 1 := by ext n; simp [n.property]

@[simp] theorem ker_indexTwoSignChar [NeZero (2 : k)] (hindex : N.index = 2) :
    (indexTwoSignChar k N hindex).ker = N := by
  ext g; simp only [MonoidHom.mem_ker]
  by_cases hg : g ∈ N
  · simp [hg]
  · simp only [hg, iff_false, indexTwoSignChar_of_notMem hindex hg]
    intro hneg
    have hval : (-1 : k) = 1 := by simpa using congrArg Units.val hneg
    exact NeZero.ne (2 : k) (by linear_combination -hval)

/-- When `2 ≠ 0` in `k`, `indexTwoSignChar k N hindex` is nontrivial. -/
theorem indexTwoSignChar_ne_one [NeZero (2 : k)] (hindex : N.index = 2) :
    indexTwoSignChar k N hindex ≠ 1 := by
  intro h1
  have htop : N = ⊤ := by rw [← ker_indexTwoSignChar (k := k) hindex, h1, MonoidHom.ker_one]
  rw [htop, Subgroup.index_top] at hindex; omega

/-- Over a field `k`, every linear character `ψ : G →* kˣ` vanishing on an index-two subgroup `N`
is either trivial or `indexTwoSignChar k N hindex`. -/
theorem eq_one_or_eq_indexTwoSignChar_of_le_ker {K : Type u} [Field K] (hindex : N.index = 2)
    {ψ : G →* Kˣ} (hker : N ≤ ψ.ker) :
    ψ = 1 ∨ ψ = indexTwoSignChar K N hindex := by
  obtain ⟨s, hs⟩ := exists_notMem_of_index_two hindex
  have hsq : ((ψ s : K)) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow,
      MonoidHom.mem_ker.mp (hker (Subgroup.sq_mem_of_index_two hindex s)), Units.val_one]
  have hcoset (g : G) (hg : g ∉ N) : ψ g = ψ s := by
    have hgs : s⁻¹ * g ∈ N :=
      (Subgroup.mul_mem_iff_of_index_two hindex).mpr (iff_of_false (mt N.inv_mem_iff.mp hs) hg)
    rw [show g = s * (s⁻¹ * g) by group, map_mul, MonoidHom.mem_ker.mp (hker hgs), mul_one]
  rcases sq_eq_one_iff.mp hsq with hs1 | hsm1
  · refine Or.inl (MonoidHom.ext fun g ↦ ?_)
    by_cases hg : g ∈ N
    · exact MonoidHom.mem_ker.mp (hker hg)
    · rw [hcoset g hg]; exact Units.ext hs1
  · refine Or.inr (MonoidHom.ext fun g ↦ ?_)
    by_cases hg : g ∈ N
    · rw [indexTwoSignChar_of_mem hindex hg]; exact MonoidHom.mem_ker.mp (hker hg)
    · rw [indexTwoSignChar_of_notMem hindex hg, hcoset g hg]; exact Units.ext hsm1

end IndexTwoSignChar

section IndexTwoInertia

/-- For a normal subgroup `N ⊴ G` of index `2`, the inertia group of any `A : FDRep k N` is
either `⊤` or `N`. -/
theorem inertia_eq_top_or_eq_self_of_index_two {k : Type u} {G : Type v} [Field k] [Group G]
    {N : Subgroup G} [N.Normal] (hindex : N.index = 2) (A : FDRep k N) :
    inertia A = ⊤ ∨ inertia A = N := by
  have hdvd : (inertia A).index ∣ 2 := hindex ▸ Subgroup.index_dvd_of_le (le_inertia A)
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact Or.inl (Subgroup.index_eq_one.mp h1)
  · refine Or.inr (le_antisymm ?_ (le_inertia A))
    have hrel := Subgroup.relIndex_mul_index (le_inertia A)
    rw [h2, hindex] at hrel
    have hsub : N.subgroupOf (inertia A) = ⊤ :=
      Subgroup.index_eq_one.mp (show N.relIndex (inertia A) = 1 by omega)
    intro g hg
    exact Subgroup.mem_subgroupOf.mp (hsub ▸ Subgroup.mem_top (⟨g, hg⟩ : inertia A))

end IndexTwoInertia

section IndexTwoInvariant

/-- **Character of `indFDRep (N.resFDRep B)` for an index-two subgroup.** Over any field `k`,
inducing the restriction of `B` to an index-two subgroup `N` has character
`χ_B + χ_{indexTwoSignChar} · χ_B`. -/
theorem character_indFDRep_resFDRep_of_index_two {k : Type u} {G : Type v} [Field k] [Group G]
    {N : Subgroup G} [N.FiniteIndex] (hindex : N.index = 2) (B : FDRep k G) (g : G) :
    (indFDRep (N.resFDRep B)).character g =
      B.character g + (indexTwoSignChar k N hindex g : k) * B.character g := by
  have : N.Normal := Subgroup.normal_of_index_eq_two hindex
  rw [character_indFDRep_resFDRep, character_indFDRep_trivial_of_normal, hindex]
  by_cases hg : g ∈ N <;> simp [hg, mul_two]

private noncomputable def ofMulActionQuotientIndexTwoEquiv {k : Type u} {G : Type v} [Field k]
    [NeZero (2 : k)] [Group G] {N : Subgroup G} (hindex : N.index = 2) {s : G} (hs : s ∉ N) :
    Representation.Equiv (Representation.ofMulAction k G (G ⧸ N))
      (Representation.prod (Representation.trivial k G k)
        (Representation.ofLinearCharacter (indexTwoSignChar k N hindex))) := by
  classical
  have h2 : (2 : k) ≠ 0 := NeZero.ne 2
  let q₁ : G ⧸ N := QuotientGroup.mk 1; let qₛ : G ⧸ N := QuotientGroup.mk s
  have hqne : qₛ ≠ q₁ := mk_ne_mk_one_of_notMem hs
  let toLin : k[G ⧸ N] →ₗ[k] k × k :=
    Finsupp.linearCombination k (fun q : G ⧸ N ↦
      if q = q₁ then ((1 : k), (1 : k)) else ((1 : k), (-1 : k))) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
  let invLin : k × k →ₗ[k] k[G ⧸ N] :=
    { toFun p := ((2 : k)⁻¹ * (p.1 + p.2)) • MonoidAlgebra.single q₁ (1 : k) +
        ((2 : k)⁻¹ * (p.1 - p.2)) • MonoidAlgebra.single qₛ (1 : k)
      map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add]; module
      map_smul' _ _ := by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; module }
  have hto_single (q : G ⧸ N) (r : k) :
      toLin (MonoidAlgebra.single q r) =
        r • (if q = q₁ then ((1 : k), (1 : k)) else ((1 : k), (-1 : k))) := by simp [toLin]
  have hhalf : (2 : k)⁻¹ * (1 + 1) = 1 := by rw [← two_mul, mul_one, inv_mul_cancel₀ h2]
  have hinv_to (q : G ⧸ N) : invLin (toLin (MonoidAlgebra.single q (1 : k))) =
      MonoidAlgebra.single q (1 : k) := by
    rw [hto_single, one_smul]
    rcases eq_mk_one_or_eq_mk_of_index_two hindex hs q with hq | hq <;> rw [hq]
    · rw [ite_eq_left rfl]; simp only [invLin, LinearMap.coe_mk, AddHom.coe_mk, hhalf, one_smul,
        sub_self, mul_zero, zero_smul, add_zero]; rfl
    · rw [ite_eq_right hqne]; simp only [invLin, LinearMap.coe_mk, AddHom.coe_mk, add_neg_cancel,
        mul_zero, zero_smul, zero_add, sub_neg_eq_add, hhalf, one_smul]; rfl
  refine Representation.Equiv.mk (LinearEquiv.ofLinearMap toLin invLin ?_ ?_) fun g ↦ ?_
  · refine LinearMap.ext fun ⟨a, b⟩ ↦ Prod.ext ?_ ?_
    · change (toLin (invLin (a, b))).1 = a
      simp only [invLin, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, hto_single,
        ↓reduceIte, ite_eq_right hqne, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one]
      rw [show (2 : k)⁻¹ * (a + b) + (2 : k)⁻¹ * (a - b) = (2 : k)⁻¹ * 2 * a by ring,
        inv_mul_cancel₀ h2, one_mul]
    · change (toLin (invLin (a, b))).2 = b
      simp only [invLin, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, hto_single,
        ↓reduceIte, ite_eq_right hqne, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, mul_neg]
      rw [show (2 : k)⁻¹ * (a + b) + -((2 : k)⁻¹ * (a - b)) = (2 : k)⁻¹ * 2 * b by ring,
        inv_mul_cancel₀ h2, one_mul]
  · exact MonoidAlgebra.lhom_ext' fun q ↦ LinearMap.ext_ring (hinv_to q)
  · refine MonoidAlgebra.lhom_ext' fun q ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, Representation.ofMulAction_single]
    change toLin (MonoidAlgebra.single (g • q) (1 : k)) =
      (Representation.trivial k G k g (toLin (MonoidAlgebra.single q (1 : k))).1,
        Representation.ofLinearCharacter (indexTwoSignChar k N hindex) g
          (toLin (MonoidAlgebra.single q (1 : k))).2)
    simp only [Representation.trivial_apply, Representation.ofLinearCharacter_apply, hto_single,
      one_smul]
    rcases eq_mk_one_or_eq_mk_of_index_two hindex hs q with hq | hq <;> rw [hq]
    · by_cases hg : g ∈ N
      · have hfix : g • q₁ = q₁ := by
          change (QuotientGroup.mk (g * 1) : G ⧸ N) = QuotientGroup.mk 1
          rw [mul_one, QuotientGroup.eq]; simpa using N.inv_mem hg
        simp [q₁, hfix, hg]
      · have hact : g • q₁ = qₛ := smul_mk_one_of_notMem_of_index_two hindex hs hg
        change (if g • q₁ = q₁ then (1, 1) else (1, -1)) = ((if q₁ = q₁ then (1, 1) else (1, -1)).1,
          (indexTwoSignChar k N hindex g : k) * (if q₁ = q₁ then (1, 1) else (1, -1)).2)
        rw [hact, ite_eq_right hqne, ite_eq_left rfl, indexTwoSignChar_of_notMem hindex hg]; simp
    · by_cases hg : g ∈ N
      · have hN : N.Normal := Subgroup.normal_of_index_eq_two hindex
        have hfix : g • qₛ = qₛ := by
          change (QuotientGroup.mk (g * s) : G ⧸ N) = QuotientGroup.mk s
          rw [QuotientGroup.eq, show (g * s)⁻¹ * s = s⁻¹ * g⁻¹ * s by group]
          exact hN.conj_mem' g⁻¹ (N.inv_mem hg) s
        simp [qₛ, hfix, hg]
      · have hact : g • qₛ = q₁ := smul_mk_of_notMem_of_index_two hindex hs hg
        change (if g • qₛ = q₁ then (1, 1) else (1, -1)) = ((if qₛ = q₁ then (1, 1) else (1, -1)).1,
          (indexTwoSignChar k N hindex g : k) * (if qₛ = q₁ then (1, 1) else (1, -1)).2)
        rw [hact, ite_eq_left rfl, ite_eq_right hqne, indexTwoSignChar_of_notMem hindex hg]; simp

/-- **Splitting of `indFDRep (N.resFDRep B)` for an index-two subgroup.** Over any field `k` with
`2 ≠ 0` and any group `G` (not necessarily finite), inducing the restriction of `B : FDRep k G` to
an index-two subgroup `N` splits as `B ⊞ FDRep.charTwist (indexTwoSignChar k N hindex) B`. -/
theorem indFDRep_resFDRep_iso_biprod_charTwist_of_index_two {k G : Type u} [Field k]
    [NeZero (2 : k)] [Group G] {N : Subgroup G} [N.FiniteIndex] (hindex : N.index = 2)
    (B : FDRep k G) :
    Nonempty (indFDRep (N.resFDRep B) ≅
      B ⊞ FDRep.charTwist (indexTwoSignChar k N hindex) B) := by
  obtain ⟨s, hs⟩ := exists_notMem_of_index_two hindex
  let χ := indexTwoSignChar k N hindex
  have hind1 : Nonempty (indFDRep (𝟙_ (FDRep k N)) ≅
      FDRep.of (Representation.trivial k G k) ⊞ FDRep.ofLinearCharacter χ) := by
    rw [FDRep.ofLinearCharacter_def]
    let eRaw := ((indFDRepForgetEquiv (𝟙_ (FDRep k N))).trans (indTrivialEquiv k N)).trans
      (ofMulActionQuotientIndexTwoEquiv (k := k) hindex hs)
    exact nonempty_iso_biprod_of_equiv <| Representation.Equiv.mk
      (show (indFDRep (𝟙_ (FDRep k N)) : Type u) ≃ₗ[k]
        (FDRep.of (Representation.trivial k G k) : Type u) ×
          (FDRep.of (Representation.ofLinearCharacter χ) : Type u) from eRaw.toLinearEquiv)
      fun g ↦ by rw [FDRep.of_ρ', FDRep.of_ρ']; exact eRaw.toIntertwiningMap.isIntertwining' g
  obtain ⟨e1⟩ := hind1
  obtain ⟨eB1⟩ := tensorOfLinearCharacterIsoCharTwist B (1 : G →* kˣ)
  rw [FDRep.ofLinearCharacter_def, Representation.ofLinearCharacter_one, FDRep.charTwist_one] at eB1
  obtain ⟨eB2⟩ := tensorOfLinearCharacterIsoCharTwist B χ
  exact ⟨indFDRepResFDRepIso N B ≪≫ (Iso.refl B ⊗ᵢ e1) ≪≫
    tensorBiprodIso B (FDRep.of (Representation.trivial k G k)) (FDRep.ofLinearCharacter χ) ≪≫
    biprod.mapIso eB1 eB2⟩

private theorem exists_iso_ofLinearCharacter_of_commGroup {k : Type u} {Q : Type v} [Field k]
    [IsAlgClosed k] [CommGroup Q] (U : FDRep k Q) [Simple U] :
    ∃ ψ : Q →* kˣ, Nonempty (U ≅ FDRep.ofLinearCharacter ψ) := by
  have hUirr := FDRep.isIrreducible_of_simple U
  have : Nontrivial U := hUirr.nontrivial
  have hsc (q : Q) : ∃ c : k, ∀ x : U, U.ρ q x = c • x :=
    hUirr.exists_forall_apply_eq_smul (U.ρ q) fun q' x ↦ by
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm]
  choose c hc using hsc
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : U)
  have hc_one : c 1 = 1 := by
    have h1 := hc 1 v₀; rw [map_one, one_apply_eq_self] at h1
    exact smul_left_injective k hv₀ (h1.symm.trans (one_smul k v₀).symm)
  have hc_mul (q₁ q₂ : Q) : c (q₁ * q₂) = c q₁ * c q₂ := by
    have h1 := hc (q₁ * q₂) v₀
    rw [map_mul, mul_apply_eq_comp, hc q₂, map_smul, hc q₁, smul_smul, mul_comm (c q₂)] at h1
    exact smul_left_injective k hv₀ h1.symm
  have hc_ne (q : Q) : c q ≠ 0 := fun h0 ↦ by
    have h := hc_mul q q⁻¹; rw [mul_inv_cancel, hc_one, h0, zero_mul] at h; exact one_ne_zero h
  let ψ : Q →* kˣ := ⟨⟨fun q ↦ Units.mk0 (c q) (hc_ne q), Units.ext hc_one⟩,
    fun q₁ q₂ ↦ Units.ext (hc_mul q₁ q₂)⟩
  let L : Subrepresentation U.ρ :=
    ⟨Submodule.span k {v₀}, fun q _ hx ↦ by rw [hc q]; exact Submodule.smul_mem _ _ hx⟩
  have hLne : L ≠ ⊥ := fun hbot ↦ hv₀ <| by
    have hmem : v₀ ∈ L.toSubmodule := Submodule.subset_span (Set.mem_singleton v₀)
    rwa [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hmem
  have hLtop : Submodule.span k {v₀} = ⊤ :=
    congrArg Subrepresentation.toSubmodule ((hUirr.eq_bot_or_eq_top L).resolve_left hLne)
  let eLin : k ≃ₗ[k] U := LinearEquiv.ofBijective (LinearMap.toSpanSingleton k U v₀)
    ⟨fun _ _ hab ↦ smul_left_injective k hv₀ hab, fun x ↦
      Submodule.mem_span_singleton.mp (by rw [hLtop]; exact Submodule.mem_top)⟩
  refine ⟨ψ, ?_⟩; rw [FDRep.ofLinearCharacter_def]
  refine nonempty_fdRepIso_iff.mpr ⟨(Representation.Equiv.mk
    (ρ := Representation.ofLinearCharacter ψ) (σ := U.ρ) eLin fun q ↦ LinearMap.ext fun a ↦ by
      change eLin ((Representation.ofLinearCharacter ψ q) a) = U.ρ q (eLin a)
      rw [Representation.ofLinearCharacter_apply, hc q]
      change (c q * a) • v₀ = c q • (a • v₀); rw [mul_smul]).symm⟩

private noncomputable def quotientIndexTwoSignChar (k : Type u) [CommRing k] {G : Type v}
    [Group G] (N : Subgroup G) [N.Normal] (hindex : N.index = 2) : (G ⧸ N) →* kˣ :=
  QuotientGroup.lift N (indexTwoSignChar k N hindex) fun _ hn ↦ indexTwoSignChar_of_mem hindex hn

private theorem quotientIndexTwoSignChar_mk {k : Type u} [CommRing k] {G : Type v} [Group G]
    {N : Subgroup G} [N.Normal] (hindex : N.index = 2) (g : G) :
    quotientIndexTwoSignChar k N hindex (QuotientGroup.mk g) = indexTwoSignChar k N hindex g := rfl

/-- Twisting an extension `B` of a simple `A : FDRep k N` by `indexTwoSignChar` produces a
non-isomorphic representation whenever `k` is algebraically closed with `2 ≠ 0`. -/
theorem not_nonempty_iso_charTwist_indexTwoSignChar {k : Type u} {G : Type v} [Field k]
    [IsAlgClosed k] [NeZero (2 : k)] [Group G] {N : Subgroup G} [N.Normal]
    (hindex : N.index = 2) {A : FDRep k N} [Simple A] {B : FDRep k G}
    (hExt : Nonempty (N.resFDRep B ≅ A)) :
    ¬ Nonempty (B ≅ FDRep.charTwist (indexTwoSignChar k N hindex) B) := by
  intro ⟨e⟩
  let χbar := quotientIndexTwoSignChar k N hindex
  obtain ⟨eInfl1⟩ := resOfLinearCharacterIso (QuotientGroup.mk' N) (1 : (G ⧸ N) →* kˣ)
  obtain ⟨eInfl2⟩ := resOfLinearCharacterIso (QuotientGroup.mk' N) χbar
  rw [show (1 : (G ⧸ N) →* kˣ).comp (QuotientGroup.mk' N) = 1 from rfl] at eInfl1
  rw [show χbar.comp (QuotientGroup.mk' N) = indexTwoSignChar k N hindex from rfl] at eInfl2
  obtain ⟨e1⟩ := tensorOfLinearCharacterIsoCharTwist B (1 : G →* kˣ)
  rw [FDRep.charTwist_one] at e1
  obtain ⟨e2⟩ := tensorOfLinearCharacterIsoCharTwist B (indexTwoSignChar k N hindex)
  have hU : Nonempty (FDRep.ofLinearCharacter (1 : (G ⧸ N) →* kˣ) ≅
      FDRep.ofLinearCharacter χbar) := (gallagher_nonempty_iso_tensor_infl_iff hExt _ _).mp
    ⟨(Iso.refl B ⊗ᵢ eInfl1) ≪≫ e1 ≪≫ e ≪≫ e2.symm ≪≫ (Iso.refl B ⊗ᵢ eInfl2.symm)⟩
  have heq : (1 : (G ⧸ N) →* kˣ) = χbar := (FDRep.nonempty_iso_ofLinearCharacter_iff _ _).mp hU
  apply indexTwoSignChar_ne_one (k := k) (N := N) hindex; ext g
  simpa only [MonoidHom.one_apply, χbar, quotientIndexTwoSignChar_mk] using
    congrArg Units.val (congrArg (fun f : (G ⧸ N) →* kˣ ↦ f (QuotientGroup.mk g)) heq).symm

/-- For an index-two normal subgroup `N ⊴ G` and an extension `B` of a simple `A : FDRep k N` over
an algebraically closed field `k`, a simple `W : FDRep k G` lies over `A` if and only if it is
isomorphic to `B` or `FDRep.charTwist (indexTwoSignChar k N hindex) B`. -/
theorem liesOver_iff_of_extension_of_index_two {k : Type u} {G : Type v} [Field k] [IsAlgClosed k]
    [Group G] {N : Subgroup G} [N.Normal] (hindex : N.index = 2) {A : FDRep k N} [Simple A]
    {B : FDRep k G} (hExt : Nonempty (N.resFDRep B ≅ A)) (W : FDRep k G) [Simple W] :
    W.LiesOver N.subtype A ↔
      Nonempty (B ≅ W) ∨ Nonempty (FDRep.charTwist (indexTwoSignChar k N hindex) B ≅ W) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic (G ⧸ N) := isCyclic_of_prime_card (by rw [← Subgroup.index_eq_card, hindex])
  let : CommGroup (G ⧸ N) := IsCyclic.commGroup
  let χ := indexTwoSignChar k N hindex
  constructor
  · intro hW
    obtain ⟨U, _, ⟨eU⟩⟩ := gallagher_exists_simple_iso_tensor_infl hExt W hW
    obtain ⟨ψ, ⟨eψ⟩⟩ := exists_iso_ofLinearCharacter_of_commGroup U
    have hψker : N ≤ (ψ.comp (QuotientGroup.mk' N)).ker := fun n hn ↦ by
      simp [MonoidHom.mem_ker, (QuotientGroup.eq_one_iff n).mpr hn]
    obtain ⟨eInfl⟩ := resOfLinearCharacterIso (QuotientGroup.mk' N) ψ
    obtain ⟨et⟩ := tensorOfLinearCharacterIsoCharTwist B (ψ.comp (QuotientGroup.mk' N))
    let eh := (Iso.refl B ⊗ᵢ (inflFDRepIso N eψ ≪≫ eInfl)) ≪≫ et
    rcases eq_one_or_eq_indexTwoSignChar_of_le_ker hindex hψker with h1 | h2
    · rw [h1, FDRep.charTwist_one] at eh; exact Or.inl ⟨eh.symm ≪≫ eU⟩
    · rw [h2] at eh; exact Or.inr ⟨eh.symm ≪≫ eU⟩
  · have : Nontrivial A := (FDRep.isIrreducible_of_simple A).nontrivial
    obtain ⟨eExt⟩ := hExt
    have : Nontrivial B :=
      Function.Injective.nontrivial (nonempty_fdRepIso_iff.mp ⟨eExt⟩).some.symm.injective
    rintro (h | h)
    · obtain ⟨e⟩ := h
      exact ((FDRep.liesOver_res_self B N.subtype).of_iso_right eExt).of_iso_left e
    · obtain ⟨e⟩ := h
      have : Nontrivial (FDRep.charTwist χ B) := inferInstanceAs (Nontrivial B)
      have hres : N.resFDRep (FDRep.charTwist χ B) = N.resFDRep B := by
        rw [FDRep.resFDRep_charTwist, indexTwoSignChar_comp_subtype, FDRep.charTwist_one]
      exact ((FDRep.liesOver_res_self (FDRep.charTwist χ B) N.subtype).of_iso_right
        (eqToIso hres ≪≫ eExt)).of_iso_left e

/-- **Index-two dichotomy, invariant branch.** Let `N ⊴ G` have index `2`, let `k` be an
algebraically closed field with `2 ≠ 0`, and let `A : FDRep k N` be simple with `inertia A = ⊤`.
Then `A` extends to two non-isomorphic simple `G`-representations `B₁` and `B₂` related by the
sign character `indexTwoSignChar k N hindex`, `indFDRep A ≅ B₁ ⊞ B₂`, and every simple
`W : FDRep k G` lying over `A` is isomorphic to `B₁` or `B₂`. -/
theorem index_two_invariant_dichotomy {k G : Type u} [Field k] [IsAlgClosed k] [NeZero (2 : k)]
    [Group G] {N : Subgroup G} [N.Normal] [N.FiniteIndex] (hindex : N.index = 2)
    (A : FDRep k N) [Simple A] (hT : inertia A = ⊤) :
    ∃ B₁ B₂ : FDRep k G,
      Simple B₁ ∧ Simple B₂ ∧
      Nonempty (N.resFDRep B₁ ≅ A) ∧ Nonempty (N.resFDRep B₂ ≅ A) ∧
      Nonempty (B₂ ≅ FDRep.charTwist (indexTwoSignChar k N hindex) B₁) ∧
      ¬ Nonempty (B₁ ≅ B₂) ∧
      Nonempty (indFDRep A ≅ B₁ ⊞ B₂) ∧
      ∀ (W : FDRep k G) [Simple W],
        W.LiesOver N.subtype A ↔ Nonempty (B₁ ≅ W) ∨ Nonempty (B₂ ≅ W) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic (G ⧸ N) := isCyclic_of_prime_card (by rw [← Subgroup.index_eq_card, hindex])
  obtain ⟨B₁, hB₁simple, hExt₁⟩ := exists_extension_to_top_of_isCyclic_quotient A hT
  let χ := indexTwoSignChar k N hindex
  let B₂ : FDRep k G := FDRep.charTwist χ B₁
  have hB₂simple : Simple B₂ := by
    rw [FDRep.simple_iff_isIrreducible]
    change Representation.IsIrreducible (FDRep.of (Representation.charTwist χ B₁.ρ)).ρ
    rw [FDRep.of_ρ', Representation.isIrreducible_charTwist_iff]
    exact FDRep.isIrreducible_of_simple B₁
  have hExt₂ : Nonempty (N.resFDRep B₂ ≅ A) := by
    obtain ⟨e⟩ := hExt₁
    have hres : N.resFDRep B₂ = N.resFDRep B₁ := by
      rw [FDRep.resFDRep_charTwist, indexTwoSignChar_comp_subtype, FDRep.charTwist_one]
    exact ⟨eqToIso hres ≪≫ e⟩
  have hind : Nonempty (indFDRep A ≅ B₁ ⊞ B₂) := by
    obtain ⟨e⟩ := hExt₁; obtain ⟨eInd⟩ := nonempty_iso_indFDRep (S := N) e.symm
    obtain ⟨eSplit⟩ := indFDRep_resFDRep_iso_biprod_charTwist_of_index_two (k := k) hindex B₁
    exact ⟨eInd ≪≫ eSplit⟩
  exact ⟨B₁, B₂, hB₁simple, hB₂simple, hExt₁, hExt₂, ⟨Iso.refl B₂⟩,
    not_nonempty_iso_charTwist_indexTwoSignChar hindex hExt₁, hind,
    fun W _ ↦ liesOver_iff_of_extension_of_index_two hindex hExt₁ W⟩

end IndexTwoInvariant

section IndexTwoNonInvariant

variable {k : Type u} {G : Type v} [Field k] [Group G] {N : Subgroup G} [N.Normal]

private noncomputable def conjNormalCarrierEquiv (s : G) (A : FDRep k N) :
    conjNormalFDRep s⁻¹ A ≃ₗ[k] A :=
  LinearEquiv.refl k A

private noncomputable def coindIndexTwoEquiv (hindex : N.index = 2) {s : G} (hs : s ∉ N)
    (A : FDRep k N) :
    Representation.coindV N.subtype A.ρ ≃ₗ[k] A × conjNormalFDRep s⁻¹ A := by
  classical
  have hsinv : s⁻¹ ∉ N := mt N.inv_mem_iff.mp hs
  let eB := conjNormalCarrierEquiv s A
  let mkFn (p : A × conjNormalFDRep s⁻¹ A) (g : G) : A :=
    if hg : g ∈ N then A.ρ ⟨g, hg⟩ p.1
    else A.ρ ⟨g * s⁻¹, (Subgroup.mul_mem_iff_of_index_two hindex).mpr
      (iff_of_false hg hsinv)⟩ (eB p.2)
  refine
    { toFun f := (f.val 1, eB.symm (f.val s))
      invFun p := ⟨mkFn p, fun n g ↦ by
        dsimp only [mkFn]
        by_cases hg : g ∈ N
        · have hng : N.subtype n * g ∈ N := N.mul_mem n.property hg
          rw [dite_eq_left hng, dite_eq_left hg, ← mul_apply_eq_comp, ← map_mul]; rfl
        · have hng : N.subtype n * g ∉ N := fun h ↦
            hg (by simpa [mul_assoc] using N.mul_mem (N.inv_mem n.property) h)
          rw [dite_eq_right hng, dite_eq_right hg, ← mul_apply_eq_comp, ← map_mul]
          congr 2; exact Subtype.ext (mul_assoc (n : G) g s⁻¹)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv f := by
        ext g; dsimp only [mkFn]
        by_cases hg : g ∈ N
        · rw [dite_eq_left hg]; simpa using (f.property ⟨g, hg⟩ 1).symm
        · rw [dite_eq_right hg, eB.apply_symm_apply]
          have hgs : g * s⁻¹ ∈ N :=
            (Subgroup.mul_mem_iff_of_index_two hindex).mpr (iff_of_false hg hsinv)
          simpa [mul_assoc] using (f.property ⟨g * s⁻¹, hgs⟩ s).symm
      right_inv p := by
        refine Prod.ext ?_ ?_
        · dsimp only [mkFn]; rw [dite_eq_left N.one_mem]; change A.ρ 1 p.1 = p.1; simp
        · apply eB.injective; dsimp only [mkFn]
          rw [eB.apply_symm_apply, dite_eq_right hs,
            show (⟨s * s⁻¹, _⟩ : N) = 1 from Subtype.ext (mul_inv_cancel s),
            map_one, one_apply_eq_self] }

private theorem coindIndexTwoEquiv_N (hindex : N.index = 2) {s : G} (hs : s ∉ N) (A : FDRep k N)
    (n : N) (f : Representation.coindV N.subtype A.ρ) :
    coindIndexTwoEquiv hindex hs A (Representation.coind N.subtype A.ρ (n : G) f) =
      (A.ρ n (coindIndexTwoEquiv hindex hs A f).1,
        (conjNormalFDRep s⁻¹ A).ρ n (coindIndexTwoEquiv hindex hs A f).2) := by
  refine Prod.ext (by change f.val (1 * (n : G)) = A.ρ n (f.val 1); simpa using f.property n 1) ?_
  apply (conjNormalCarrierEquiv s A).injective
  change f.val (s * (n : G)) = (conjNormalCarrierEquiv s A)
    ((conjNormalFDRep s⁻¹ A).ρ n ((conjNormalCarrierEquiv s A).symm (f.val s)))
  rw [conjNormalFDRep_ρ, inv_inv,
    show s * (n : G) = ((MulAut.conjNormal s n : N) : G) * s by simp [mul_assoc]]
  exact f.property (MulAut.conjNormal s n) s

/-- **Restriction of `indFDRep A` from an index-two normal subgroup.** For any field `k`, normal
subgroup `N ⊴ G` of index `2`, `s ∉ N`, and `A : FDRep k N`, the restriction of `indFDRep A` to
`N` splits as `A ⊞ conjNormalFDRep s⁻¹ A`. -/
theorem resFDRep_indFDRep_iso_biprod_conjNormal_of_index_two [N.FiniteIndex] (hindex : N.index = 2)
    {s : G} (hs : s ∉ N) (A : FDRep k N) :
    Nonempty (N.resFDRep (indFDRep A) ≅ A ⊞ conjNormalFDRep s⁻¹ A) := by
  classical
  let e1 : Representation.Equiv (N.resFDRep (indFDRep A)).ρ
      ((Representation.ind N.subtype A.ρ).comp N.subtype) :=
    Representation.Equiv.mk (indFDRepForgetEquiv A).toLinearEquiv fun n ↦
      (indFDRepForgetEquiv A).toIntertwiningMap.isIntertwining' n.val
  let eIC := Representation.equivOfIso
    (Rep.indCoindIso.{0, u, v} ((forget₂ (FDRep k N) (Rep k N)).obj A))
  let e2 : Representation.Equiv ((Representation.ind N.subtype A.ρ).comp N.subtype)
      ((Representation.coind N.subtype A.ρ).comp N.subtype) :=
    Representation.Equiv.mk eIC.toLinearEquiv fun n ↦ eIC.toIntertwiningMap.isIntertwining' n.val
  let e3 : Representation.Equiv ((Representation.coind N.subtype A.ρ).comp N.subtype)
      (Representation.prod A.ρ (conjNormalFDRep s⁻¹ A).ρ) :=
    Representation.Equiv.mk (coindIndexTwoEquiv hindex hs A) fun n ↦ LinearMap.ext fun f ↦
      coindIndexTwoEquiv_N hindex hs A n f
  exact nonempty_iso_biprod_of_equiv ((e1.trans e2).trans e3)

/-- **Index-two dichotomy, non-invariant irreducibility.** Over any field `k` and any group `G`
(not necessarily finite), if `N ⊴ G` has index `2` and `A : FDRep k N` is simple with
`inertia A = N`, then `indFDRep A` is simple. -/
theorem simple_indFDRep_of_inertia_eq_self_of_index_two [N.FiniteIndex] (hindex : N.index = 2)
    (A : FDRep k N) [Simple A] (hT : inertia A = N) :
    Simple (indFDRep A) := by
  classical
  obtain ⟨s, hs⟩ := exists_notMem_of_index_two hindex
  have hnot_iso : ¬ Nonempty (conjNormalFDRep s⁻¹ A ≅ A) := by
    rw [← mem_inertia_iff, hT]; exact mt N.inv_mem_iff.mp hs
  have hAirr : Representation.IsIrreducible A.ρ := FDRep.isIrreducible_of_simple A
  let B : FDRep k N := conjNormalFDRep s⁻¹ A
  let eBA : B ≃ₗ[k] A := conjNormalCarrierEquiv s A
  have hBirr : Representation.IsIrreducible B.ρ := by
    have hcomp : B.ρ = A.ρ.comp (MulAut.conjNormal s).toMonoidHom := by
      ext n x; change (conjNormalFDRep s⁻¹ A).ρ n x = A.ρ (MulAut.conjNormal s n) x
      rw [conjNormalFDRep_ρ, inv_inv]; rfl
    rw [hcomp]
    exact (isIrreducible_comp_iff_of_surjective A.ρ (MulAut.conjNormal s).surjective).mpr hAirr
  let eTot : Representation.Equiv (indFDRep A).ρ (Representation.coind N.subtype A.ρ) :=
    (indFDRepForgetEquiv A).trans (Representation.equivOfIso
      (Rep.indCoindIso.{0, u, v} ((forget₂ (FDRep k N) (Rep k N)).obj A)))
  rw [FDRep.simple_iff_isIrreducible]
  refine Representation.isIrreducible_of_linearEquiv eTot.symm.toLinearEquiv
    eTot.symm.toIntertwiningMap.isIntertwining ?_
  let eC : Representation.coindV N.subtype A.ρ ≃ₗ[k] A × B := coindIndexTwoEquiv hindex hs A
  have heC_s (f : Representation.coindV N.subtype A.ρ) :
      eC (Representation.coind N.subtype A.ρ s f) =
        (eBA (eC f).2, eBA.symm (A.ρ ⟨s ^ 2, Subgroup.sq_mem_of_index_two hindex s⟩ (eC f).1)) := by
    refine Prod.ext (by change f.val (1 * s) = f.val s; rw [one_mul]) ?_
    apply eBA.injective
    change f.val (s * s) = A.ρ ⟨s ^ 2, Subgroup.sq_mem_of_index_two hindex s⟩ (f.val 1)
    simpa [pow_two] using f.property ⟨s ^ 2, Subgroup.sq_mem_of_index_two hindex s⟩ 1
  have : Nontrivial A := hAirr.nontrivial
  refine { exists_pair_ne := ?_, eq_bot_or_eq_top := fun W ↦ ?_ }
  · obtain ⟨a, ha⟩ := exists_ne (0 : A)
    refine ⟨⊥, ⊤, fun hbt ↦ ha ?_⟩
    have hmem : eC.symm (a, 0) ∈
        (⊤ : Subrepresentation (Representation.coind N.subtype A.ρ)).toSubmodule := by
      rw [Subrepresentation.toSubmodule_top]; exact Submodule.mem_top
    rw [← hbt, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hmem
    simpa using congrArg (fun p : A × B ↦ p.1) (congrArg eC hmem)
  · refine or_iff_not_imp_left.mpr fun hWbot ↦ ?_
    let W' : Subrepresentation (Representation.prod A.ρ B.ρ) :=
      ⟨W.toSubmodule.map eC.toLinearMap, fun n p ⟨f, hf, hfe⟩ ↦ hfe ▸
        ⟨Representation.coind N.subtype A.ρ (n : G) f, W.apply_mem_toSubmodule (n : G) hf,
          coindIndexTwoEquiv_N hindex hs A n f⟩⟩
    have hW'ne : W' ≠ ⊥ := fun h0 ↦ hWbot <| Subrepresentation.toSubmodule_injective <| by
      rw [Subrepresentation.toSubmodule_bot, Submodule.eq_bot_iff]; intro f hf
      have hf' : eC f ∈ W'.toSubmodule := ⟨f, hf, rfl⟩
      rw [h0, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hf'
      exact eC.injective (hf'.trans eC.map_zero.symm)
    let K₁ : Subrepresentation A.ρ := ⟨W'.toSubmodule.comap (LinearMap.inl k A B),
      fun n _ ha ↦ by simpa using W'.apply_mem_toSubmodule n ha⟩
    let K₂ : Subrepresentation B.ρ := ⟨W'.toSubmodule.comap (LinearMap.inr k A B),
      fun n _ hb ↦ by simpa using W'.apply_mem_toSubmodule n hb⟩
    have hK₁_or_K₂ : K₁ = ⊤ ∨ K₂ = ⊤ := by
      rcases hAirr.eq_bot_or_eq_top K₁ with h1 | h1
      · rcases hBirr.eq_bot_or_eq_top K₂ with h2 | h2
        · let p₁ : Representation.IntertwiningMap W'.toRepresentation A.ρ :=
            ((LinearMap.fst k A B).comp W'.toSubmodule.subtype).intertwiningMap_of_isIntertwiningMap
              _ _ fun _ _ ↦ rfl
          let p₂ : Representation.IntertwiningMap W'.toRepresentation B.ρ :=
            ((LinearMap.snd k A B).comp W'.toSubmodule.subtype).intertwiningMap_of_isIntertwiningMap
              _ _ fun _ _ ↦ rfl
          have hp₁_inj : Function.Injective p₁ := (injective_iff_map_eq_zero p₁).mpr fun
              ⟨⟨a, b⟩, hab⟩ h0 ↦ by
            have ha0 : a = 0 := h0; subst ha0
            have hbK : b ∈ K₂.toSubmodule := hab
            rw [h2, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hbK; subst hbK; rfl
          have hp₂_inj : Function.Injective p₂ := (injective_iff_map_eq_zero p₂).mpr fun
              ⟨⟨a, b⟩, hab⟩ h0 ↦ by
            have hb0 : b = 0 := h0; subst hb0
            have haK : a ∈ K₁.toSubmodule := hab
            rw [h1, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at haK; subst haK; rfl
          obtain ⟨p, hpW, hpne⟩ := W'.toSubmodule.exists_mem_ne_zero_of_ne_bot fun hb ↦
            hW'ne (Subrepresentation.toSubmodule_injective
              (hb.trans Subrepresentation.toSubmodule_bot.symm))
          have hp0 : (⟨p, hpW⟩ : W'.toSubmodule) ≠ 0 := fun h0 ↦ hpne (congrArg Subtype.val h0)
          have hp₁_ne : p₁ ≠ 0 := fun h0 ↦ hp0 (hp₁_inj (by rw [h0]; simp))
          have hp₂_ne : p₂ ≠ 0 := fun h0 ↦ hp0 (hp₂_inj (by rw [h0]; simp))
          let e₁ := p₁.ofBijective ⟨hp₁_inj, (hAirr.surjective_or_eq_zero p₁).resolve_right hp₁_ne⟩
          let e₂ := p₂.ofBijective ⟨hp₂_inj, (hBirr.surjective_or_eq_zero p₂).resolve_right hp₂_ne⟩
          exact (hnot_iso (nonempty_fdRepIso_iff.mpr ⟨e₂.symm.trans e₁⟩)).elim
        · exact Or.inr h2
      · exact Or.inl h1
    have hboth : (∀ a : A, (a, (0 : B)) ∈ W'.toSubmodule) ∧
        (∀ b : B, ((0 : A), b) ∈ W'.toSubmodule) := by
      rcases hK₁_or_K₂ with h1 | h2
      · have hA : ∀ a : A, (a, (0 : B)) ∈ W'.toSubmodule := fun a ↦ by
          change a ∈ K₁.toSubmodule; rw [h1, Subrepresentation.toSubmodule_top]
          exact Submodule.mem_top
        refine ⟨hA, fun b ↦ ?_⟩
        obtain ⟨f, hfW, hfe⟩ := hA (A.ρ ⟨s ^ 2, Subgroup.sq_mem_of_index_two hindex s⟩⁻¹ (eBA b))
        refine ⟨Representation.coind N.subtype A.ρ s f, W.apply_mem_toSubmodule s hfW, ?_⟩
        change eC (Representation.coind N.subtype A.ρ s f) = (0, b)
        rw [heC_s, show eC f = _ from hfe]
        refine Prod.ext (map_zero eBA) (eBA.injective ?_)
        rw [eBA.apply_symm_apply, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
          one_apply_eq_self]
      · have hB : ∀ b : B, ((0 : A), b) ∈ W'.toSubmodule := fun b ↦ by
          change b ∈ K₂.toSubmodule; rw [h2, Subrepresentation.toSubmodule_top]
          exact Submodule.mem_top
        refine ⟨fun a ↦ ?_, hB⟩
        obtain ⟨f, hfW, hfe⟩ := hB (eBA.symm a)
        refine ⟨Representation.coind N.subtype A.ρ s f, W.apply_mem_toSubmodule s hfW, ?_⟩
        change eC (Representation.coind N.subtype A.ρ s f) = (a, 0)
        rw [heC_s, show eC f = _ from hfe]
        exact Prod.ext (eBA.apply_symm_apply a) (by simp)
    refine Subrepresentation.toSubmodule_injective (eq_top_iff.mpr fun f _ ↦ ?_)
    have hsum : eC f = ((eC f).1, (0 : B)) + ((0 : A), (eC f).2) := by ext <;> simp
    obtain ⟨f', hf'W, hf'eq⟩ := hsum ▸ W'.toSubmodule.add_mem (hboth.1 _) (hboth.2 _)
    rwa [eC.injective hf'eq] at hf'W

/-- **Index-two dichotomy, non-invariant classification.** Over any field `k` and any group `G`,
if `N ⊴ G` has index `2` and `A : FDRep k N` is simple with `inertia A = N`, then a simple
`W : FDRep k G` lies over `A` if and only if `indFDRep A ≅ W`. -/
theorem liesOver_iff_nonempty_iso_indFDRep_of_index_two [N.FiniteIndex] (hindex : N.index = 2)
    (A : FDRep k N) [Simple A] (hT : inertia A = N) (W : FDRep k G) [Simple W] :
    W.LiesOver N.subtype A ↔ Nonempty (indFDRep A ≅ W) := by
  have : Simple (indFDRep A) := simple_indFDRep_of_inertia_eq_self_of_index_two hindex A hT
  constructor
  · intro hW
    obtain ⟨f, hf⟩ := FDRep.liesOver_iff.mp hW
    let g : indFDRep A ⟶ W := (FDRep.indResFDRepHomEquiv A W).symm f
    have hg : g ≠ 0 := fun h0 ↦ hf <| by
      have := congrArg (FDRep.indResFDRepHomEquiv A W) h0
      rw [LinearEquiv.apply_symm_apply, map_zero] at this; exact this
    have := CategoryTheory.isIso_of_hom_simple hg
    exact ⟨asIso g⟩
  · rintro ⟨e⟩
    have hind : (indFDRep A).LiesOver N.subtype A := by
      refine FDRep.liesOver_iff.mpr
        ⟨FDRep.indResFDRepHomEquiv A (indFDRep A) (𝟙 (indFDRep A)), fun h0 ↦ ?_⟩
      have hid0 : (𝟙 (indFDRep A) : indFDRep A ⟶ indFDRep A) = 0 :=
        (FDRep.indResFDRepHomEquiv A (indFDRep A)).injective (h0.trans (map_zero _).symm)
      have : Nontrivial (indFDRep A) := (FDRep.isIrreducible_of_simple (indFDRep A)).nontrivial
      obtain ⟨v, hv⟩ := exists_ne (0 : indFDRep A)
      exact hv (congrArg (fun f : indFDRep A ⟶ indFDRep A ↦ f.hom.hom.hom v) hid0)
    exact hind.of_iso_left e

end IndexTwoNonInvariant

section IndexTwoCombined

/-- **Index-two normal subgroup dichotomy.** Let `N ⊴ G` have index `2`, let `k` be an
algebraically closed field with `2 ≠ 0`, and let `A : FDRep k N` be simple. Then either:
1. `inertia A = ⊤`, in which case `A` admits two non-isomorphic simple extensions `B₁` and
   `B₂ ≅ charTwist (indexTwoSignChar k N hindex) B₁` with `indFDRep A ≅ B₁ ⊞ B₂` exhausting all
   simple `G`-representations lying over `A`; or
2. `inertia A = N`, in which case `indFDRep A` is simple and is the unique simple
   `G`-representation lying over `A`. -/
theorem index_two_dichotomy {k G : Type u} [Field k] [IsAlgClosed k] [NeZero (2 : k)] [Group G]
    {N : Subgroup G} [N.Normal] [N.FiniteIndex] (hindex : N.index = 2) (A : FDRep k N)
    [Simple A] :
    (inertia A = ⊤ ∧
      ∃ B₁ B₂ : FDRep k G,
        Simple B₁ ∧ Simple B₂ ∧
        Nonempty (N.resFDRep B₁ ≅ A) ∧ Nonempty (N.resFDRep B₂ ≅ A) ∧
        Nonempty (B₂ ≅ FDRep.charTwist (indexTwoSignChar k N hindex) B₁) ∧
        ¬ Nonempty (B₁ ≅ B₂) ∧
        Nonempty (indFDRep A ≅ B₁ ⊞ B₂) ∧
        ∀ (W : FDRep k G) [Simple W],
          W.LiesOver N.subtype A ↔ Nonempty (B₁ ≅ W) ∨ Nonempty (B₂ ≅ W)) ∨
    (inertia A = N ∧
      Simple (indFDRep A) ∧
      ∀ (W : FDRep k G) [Simple W],
        W.LiesOver N.subtype A ↔ Nonempty (indFDRep A ≅ W)) := by
  rcases inertia_eq_top_or_eq_self_of_index_two hindex A with hT | hT
  · exact Or.inl ⟨hT, index_two_invariant_dichotomy hindex A hT⟩
  · exact Or.inr ⟨hT, simple_indFDRep_of_inertia_eq_self_of_index_two hindex A hT,
      fun W _ ↦ liesOver_iff_nonempty_iso_indFDRep_of_index_two hindex A hT W⟩

end IndexTwoCombined

/-! ### Section 4: Domain-Authentic Witnesses on `A₃ ◁ S₃` -/

section S3Witnesses

/-- **Invariant-branch witness on `A₃ ◁ S₃` over `ℂ`.** The trivial character of
`alternatingGroup (Fin 3)` has full inertia `⊤` in `Equiv.Perm (Fin 3)`, extends to the two
non-isomorphic one-dimensional simple representations `1` and `sign`, and its induction splits as
`1 ⊞ sign`. -/
theorem s3_trivial_index_two_invariant_witness :
    let N : Subgroup (Equiv.Perm (Fin 3)) := alternatingGroup (Fin 3)
    let A : FDRep ℂ N := FDRep.ofLinearCharacter (1 : N →* ℂˣ)
    let B₁ : FDRep ℂ (Equiv.Perm (Fin 3)) := FDRep.ofLinearCharacter (1 : Equiv.Perm (Fin 3) →* ℂˣ)
    let B₂ : FDRep ℂ (Equiv.Perm (Fin 3)) :=
      FDRep.ofLinearCharacter (indexTwoSignChar ℂ N alternatingGroup.index_eq_two)
    inertia A = ⊤ ∧
      Simple B₁ ∧ Simple B₂ ∧
      Nonempty (N.resFDRep B₁ ≅ A) ∧ Nonempty (N.resFDRep B₂ ≅ A) ∧
      ¬ Nonempty (B₁ ≅ B₂) ∧
      Nonempty (indFDRep A ≅ B₁ ⊞ B₂) := by
  intro N A B₁ B₂
  have hExt₁ : Nonempty (N.resFDRep B₁ ≅ A) :=
    resOfLinearCharacterIso N.subtype (1 : Equiv.Perm (Fin 3) →* ℂˣ)
  have hB₂_eq : B₂ = FDRep.charTwist (indexTwoSignChar ℂ N alternatingGroup.index_eq_two) B₁ := by
    simp [B₁, B₂]
  have hExt₂ : Nonempty (N.resFDRep B₂ ≅ A) := by
    obtain ⟨e1⟩ := hExt₁
    have hres2 : N.resFDRep B₂ = N.resFDRep B₁ := by
      rw [hB₂_eq, FDRep.resFDRep_charTwist, indexTwoSignChar_comp_subtype, FDRep.charTwist_one]
    exact ⟨eqToIso hres2 ≪≫ e1⟩
  have hind : Nonempty (indFDRep A ≅ B₁ ⊞ B₂) := by
    obtain ⟨e⟩ := hExt₁
    obtain ⟨eInd⟩ := nonempty_iso_indFDRep (S := N) e.symm
    obtain ⟨eSplit⟩ :=
      indFDRep_resFDRep_iso_biprod_charTwist_of_index_two (k := ℂ) alternatingGroup.index_eq_two B₁
    rw [← hB₂_eq] at eSplit
    exact ⟨eInd ≪≫ eSplit⟩
  exact ⟨inertia_eq_top_of_extension hExt₁, inferInstance, inferInstance, hExt₁, hExt₂,
    hB₂_eq ▸ not_nonempty_iso_charTwist_indexTwoSignChar alternatingGroup.index_eq_two hExt₁, hind⟩

/-- **Non-invariant-branch witness on `A₃ ◁ S₃` over `ℂ`.** There exists a nontrivial order-`3`
linear character `χ` of `alternatingGroup (Fin 3)` whose inertia group in `Equiv.Perm (Fin 3)` is
`alternatingGroup (Fin 3)` itself, whose induction to `Equiv.Perm (Fin 3)` is a simple
two-dimensional representation, and which is the unique simple representation lying over `χ`. -/
theorem s3_order_three_index_two_noninvariant_witness :
    ∃ χ : alternatingGroup (Fin 3) →* ℂˣ,
      χ ≠ 1 ∧ χ ^ 3 = 1 ∧
      inertia (FDRep.ofLinearCharacter (k := ℂ) χ) = alternatingGroup (Fin 3) ∧
      Simple (indFDRep (FDRep.ofLinearCharacter (k := ℂ) χ)) ∧
      Module.finrank ℂ (indFDRep (FDRep.ofLinearCharacter (k := ℂ) χ)) = 2 ∧
      ∀ (W : FDRep ℂ (Equiv.Perm (Fin 3))) [Simple W],
        W.LiesOver (alternatingGroup (Fin 3)).subtype (FDRep.ofLinearCharacter (k := ℂ) χ) ↔
          Nonempty (indFDRep (FDRep.ofLinearCharacter (k := ℂ) χ) ≅ W) := by
  have hcard3 : Nat.card (alternatingGroup (Fin 3)) = 3 := card_alternatingGroup_fin_three
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsCyclic (alternatingGroup (Fin 3)) := isCyclic_of_prime_card hcard3
  let : CommGroup (alternatingGroup (Fin 3)) := IsCyclic.commGroup
  have hcardHom : Nat.card (alternatingGroup (Fin 3) →* ℂˣ) = 3 := by
    have : NeZero ((Monoid.exponent (alternatingGroup (Fin 3)) : ℕ) : ℂ) :=
      ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, hcard3]
  have : Nontrivial (alternatingGroup (Fin 3) →* ℂˣ) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨χ, hχ⟩ := exists_ne (1 : alternatingGroup (Fin 3) →* ℂˣ)
  have hfc : Fintype.card (alternatingGroup (Fin 3)) = 3 :=
    (Nat.card_eq_fintype_card (α := alternatingGroup (Fin 3))).symm.trans hcard3
  have hχ3 : χ ^ 3 = 1 := MonoidHom.ext fun g ↦ by
    have hg3 : g ^ 3 = 1 := by
      have hpow := pow_card_eq_one (x := g)
      rwa [hfc] at hpow
    rw [MonoidHom.pow_apply, ← map_pow, hg3, map_one, MonoidHom.one_apply]
  have hT : inertia (FDRep.ofLinearCharacter (k := ℂ) χ) = alternatingGroup (Fin 3) :=
    inertia_ofLinearCharacter_alternatingGroup hχ
  refine ⟨χ, hχ, hχ3, hT,
    simple_indFDRep_of_inertia_eq_self_of_index_two alternatingGroup.index_eq_two _ hT,
    by rw [finrank_indFDRep_ofLinearCharacter, alternatingGroup.index_eq_two], fun W _ ↦
      liesOver_iff_nonempty_iso_indFDRep_of_index_two alternatingGroup.index_eq_two _ hT W⟩

end S3Witnesses

end TauCeti
