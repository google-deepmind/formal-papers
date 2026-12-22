module

public import PaperLib.InformationTheory.Coding.ProjectiveMultiset
public import PaperLib.InformationTheory.Coding.ResidualGriesmer

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.InformationTheory.Coding.MinimumDistance.Operations

/-!
# Subspace-Complement and Subgroup-Scaled Projective Linear Codes

Develops the affine and subgroup-scaled projective linear codes obtained by deleting the nonzero
vectors of a family of subspaces `S : Fin h → Submodule F (Fin k → F)` from `Fin k → F`:

1. **Affine and subgroup-scaled subspace-complement codes**: `CodingTheory.SubspaceComplementCoord`,
   `CodingTheory.subspaceComplementCode`, `CodingTheory.SubgroupComplementCoord`, and
   `CodingTheory.subgroupComplementCode`, together with their exact permutation and monomial
   equivalences to `(e • solomonStifflerMultiset 1 S).toLinearCode`.
2. **Exact cardinality and hyperplane weight formulas**: length identities, exact codeword weight
   sums over hyperplanes avoiding `CodingTheory.orthAvoidSet S a`, the `2 ^ h` distinct-weight
   upper bound, and exact direct-sum (`iSupIndep`) weight enumeration.
3. **Projectivity, subspace realizations, and cyclic unit subgroups**: projectivity for
   multiplicity-at-most-one point multisets, existence of direct-sum subspaces, pairwise disjoint
   lines, `(1, 2, m)` triples, and subgroups of `Fˣ` of prescribed divisor order.
4. **Griesmer defect and puncturing helpers**: `CodingTheory.griesmerDefect`, distance-optimality
   obstructions, divisibility ceiling-jump bounds, and puncturing parameter preservation.

## Main declarations

* `CodingTheory.SubspaceComplementCoord`, `CodingTheory.subspaceComplementEvalMap`,
  `CodingTheory.subspaceComplementCode`, `CodingTheory.SubgroupComplementCoord`,
  `CodingTheory.subgroupComplementEvalMap`, `CodingTheory.subgroupComplementCode`,
  `CodingTheory.subspaceComplementEquivTopSubgroup`, `CodingTheory.orthAvoidSet`.
* `CodingTheory.isPermutationEquivalent_subspaceComplementCode`,
  `CodingTheory.isMonomialEquivalent_subgroupComplementCode`,
  `CodingTheory.isMonomialEquivalent_subspaceComplementCode`,
  `CodingTheory.card_solomonStifflerOne_add`, `CodingTheory.card_subspaceComplementCoord`,
  `CodingTheory.card_subgroupComplementCoord_eq`, `CodingTheory.card_subgroupComplementCoord`.
* `CodingTheory.hammingNorm_solomonStifflerOne_evalLinearMap_add`,
  `CodingTheory.hammingNorm_nsmul_solomonStifflerOne_evalLinearMap_add`,
  `CodingTheory.ncard_nonzeroWeights_le_two_pow`,
  `CodingTheory.card_filter_orthAvoidSet_of_iSupIndep`,
  `CodingTheory.weightDistribution_nsmul_solomonStifflerOne_of_iSupIndep`.
* `CodingTheory.isProjective_pointMultiset_toLinearCode`,
  `CodingTheory.exists_iSupIndep_subspaces`, `CodingTheory.exists_pairwise_disjoint_lines`,
  `CodingTheory.exists_three_subspaces_disjoint_one_two`,
  `CodingTheory.exists_subgroup_units_card_eq`.
* `CodingTheory.griesmerDefect`, `CodingTheory.not_hasLinearCodeParams_of_lt_griesmerBound`,
  `CodingTheory.le_add_griesmerDefect_of_hasLinearCodeParams`,
  `CodingTheory.griesmerBound_add_one_ge_of_pow_dvd`,
  `CodingTheory.hasLinearCodeParams_puncture_of_lt`,
  `CodingTheory.hasLinearCodeParams_punctureAt_sub_one_of_exists`.

## References

* Hao Chen, *Griesmer and Optimal Linear Codes from the Affine Solomon-Stiffler Construction*,
  arXiv:2406.10825 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

open Finset Function TauCeti

namespace CodingTheory

private lemma submodule_proj_ne_bot {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (P : Projectivization F V) : P.submodule ≠ ⊥ := fun h ↦ by
  have hmem : P.rep ∈ P.submodule := by rw [P.submodule_eq]; exact Submodule.subset_span rfl
  exact P.rep_ne_zero ((Submodule.mem_bot F).mp (h ▸ hmem))

private lemma filter_proj_card_le_one {F : Type*} [DivisionRing F] {k h : ℕ}
    {S : Fin h → Submodule F (Fin k → F)}
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (P : Projectivization F (Fin k → F)) :
    (by classical exact (Finset.univ.filter fun j : Fin h ↦ P.submodule ≤ S j).card) ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro i hi j hj
  by_contra hij
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact submodule_proj_ne_bot P (le_bot_iff.mp ((hdisj hij) hi hj))

/-! ### Subspace-complement and subgroup-scaled coordinate types and codes -/

section SubspaceComplementDefs

/-- Nonzero vectors in `Fin k → F` lying outside every subspace `S i`. -/
def SubspaceComplementCoord {F : Type*} [Semiring F] {k h : ℕ}
    (S : Fin h → Submodule F (Fin k → F)) : Type _ :=
  {v : Fin k → F // v ≠ 0 ∧ ∀ i : Fin h, v ∉ S i}

@[ext]
theorem SubspaceComplementCoord.ext {F : Type*} [Semiring F] {k h : ℕ}
    {S : Fin h → Submodule F (Fin k → F)} {u v : SubspaceComplementCoord S}
    (huv : u.val = v.val) : u = v :=
  Subtype.ext huv

/-- Finite-type instance on `SubspaceComplementCoord S`. -/
noncomputable instance instFintypeSubspaceComplementCoord {F : Type*} [Semiring F] [Finite F]
    {k h : ℕ} (S : Fin h → Submodule F (Fin k → F)) :
    Fintype (SubspaceComplementCoord S) :=
  let _ : Finite (SubspaceComplementCoord S) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  Fintype.ofFinite _

/-- Decidable equality on `SubspaceComplementCoord S`. -/
instance instDecidableEqSubspaceComplementCoord {F : Type*} [Semiring F] [DecidableEq F]
    {k h : ℕ} (S : Fin h → Submodule F (Fin k → F)) :
    DecidableEq (SubspaceComplementCoord S) :=
  fun u v ↦ decidable_of_iff (u.val = v.val) ⟨Subtype.ext, congrArg Subtype.val⟩

/-- Nonzero vectors of the form `(u : F) • P.rep` with `u ∈ H` and `P` outside every `S i`. -/
def SubgroupComplementCoord {F : Type*} [Field F] {k h : ℕ}
    (H : Subgroup Fˣ) (S : Fin h → Submodule F (Fin k → F)) : Type _ :=
  {v : Fin k → F //
    ∃ (u : H) (P : Projectivization F (Fin k → F)),
      (∀ i : Fin h, ¬ P.submodule ≤ S i) ∧ v = (u.val : F) • P.rep}

@[ext]
theorem SubgroupComplementCoord.ext {F : Type*} [Field F] {k h : ℕ} {H : Subgroup Fˣ}
    {S : Fin h → Submodule F (Fin k → F)} {u v : SubgroupComplementCoord H S}
    (huv : u.val = v.val) : u = v :=
  Subtype.ext huv

/-- Finite-type instance on `SubgroupComplementCoord H S`. -/
noncomputable instance instFintypeSubgroupComplementCoord {F : Type*} [Field F] [Finite F]
    {k h : ℕ} (H : Subgroup Fˣ) (S : Fin h → Submodule F (Fin k → F)) :
    Fintype (SubgroupComplementCoord H S) :=
  let _ : Finite (SubgroupComplementCoord H S) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  Fintype.ofFinite _

/-- Decidable equality on `SubgroupComplementCoord H S`. -/
instance instDecidableEqSubgroupComplementCoord {F : Type*} [Field F] [DecidableEq F]
    {k h : ℕ} (H : Subgroup Fˣ) (S : Fin h → Submodule F (Fin k → F)) :
    DecidableEq (SubgroupComplementCoord H S) :=
  fun u v ↦ decidable_of_iff (u.val = v.val) ⟨Subtype.ext, congrArg Subtype.val⟩

variable {F : Type*} [Field F] {k h : ℕ}

/-- Linear evaluation map `(Fin k → F) →ₗ[F] (SubspaceComplementCoord S → F)`. -/
def subspaceComplementEvalMap (S : Fin h → Submodule F (Fin k → F)) :
    (Fin k → F) →ₗ[F] (SubspaceComplementCoord S → F) where
  toFun a v := a ⬝ᵥ v.val
  map_add' a b := by ext v; exact add_dotProduct a b v.val
  map_smul' c a := by ext v; simp [smul_dotProduct]

theorem subspaceComplementEvalMap_def (S : Fin h → Submodule F (Fin k → F)) :
    subspaceComplementEvalMap S =
      { toFun := fun a v ↦ a ⬝ᵥ v.val
        map_add' := fun a b ↦ by ext v; exact add_dotProduct a b v.val
        map_smul' := fun c a ↦ by ext v; simp [smul_dotProduct] } := rfl

@[simp, grind =]
theorem subspaceComplementEvalMap_apply (S : Fin h → Submodule F (Fin k → F))
    (a : Fin k → F) (v : SubspaceComplementCoord S) :
    subspaceComplementEvalMap S a v = a ⬝ᵥ v.val := rfl

/-- The affine subspace-complement linear code formed by evaluating linear forms on
`SubspaceComplementCoord S`. -/
def subspaceComplementCode (S : Fin h → Submodule F (Fin k → F)) :
    LinearCode F (SubspaceComplementCoord S) :=
  LinearMap.range (subspaceComplementEvalMap S)

theorem subspaceComplementCode_def (S : Fin h → Submodule F (Fin k → F)) :
    subspaceComplementCode S = LinearMap.range (subspaceComplementEvalMap S) := rfl

@[simp, grind =]
theorem mem_subspaceComplementCode {S : Fin h → Submodule F (Fin k → F)}
    {w : SubspaceComplementCoord S → F} :
    w ∈ subspaceComplementCode S ↔ ∃ a : Fin k → F, subspaceComplementEvalMap S a = w :=
  LinearMap.mem_range

/-- Linear evaluation map `(Fin k → F) →ₗ[F] (SubgroupComplementCoord H S → F)`. -/
def subgroupComplementEvalMap (H : Subgroup Fˣ) (S : Fin h → Submodule F (Fin k → F)) :
    (Fin k → F) →ₗ[F] (SubgroupComplementCoord H S → F) where
  toFun a v := a ⬝ᵥ v.val
  map_add' a b := by ext v; exact add_dotProduct a b v.val
  map_smul' c a := by ext v; simp [smul_dotProduct]

theorem subgroupComplementEvalMap_def (H : Subgroup Fˣ)
    (S : Fin h → Submodule F (Fin k → F)) :
    subgroupComplementEvalMap H S =
      { toFun := fun a v ↦ a ⬝ᵥ v.val
        map_add' := fun a b ↦ by ext v; exact add_dotProduct a b v.val
        map_smul' := fun c a ↦ by ext v; simp [smul_dotProduct] } := rfl

@[simp, grind =]
theorem subgroupComplementEvalMap_apply (H : Subgroup Fˣ)
    (S : Fin h → Submodule F (Fin k → F)) (a : Fin k → F) (v : SubgroupComplementCoord H S) :
    subgroupComplementEvalMap H S a v = a ⬝ᵥ v.val := rfl

/-- The modified affine subspace-complement linear code obtained by restricting column scalars
to a multiplicative subgroup `H : Subgroup Fˣ`. -/
def subgroupComplementCode (H : Subgroup Fˣ) (S : Fin h → Submodule F (Fin k → F)) :
    LinearCode F (SubgroupComplementCoord H S) :=
  LinearMap.range (subgroupComplementEvalMap H S)

theorem subgroupComplementCode_def (H : Subgroup Fˣ) (S : Fin h → Submodule F (Fin k → F)) :
    subgroupComplementCode H S = LinearMap.range (subgroupComplementEvalMap H S) := rfl

@[simp, grind =]
theorem mem_subgroupComplementCode {H : Subgroup Fˣ} {S : Fin h → Submodule F (Fin k → F)}
    {w : SubgroupComplementCoord H S → F} :
    w ∈ subgroupComplementCode H S ↔ ∃ a : Fin k → F, subgroupComplementEvalMap H S a = w :=
  LinearMap.mem_range

/-- Finset of subspace indices `j : Fin h` whose subspace `S j` is not contained in
`orthHyperplane a`. -/
noncomputable def orthAvoidSet (S : Fin h → Submodule F (Fin k → F)) (a : Fin k → F) :
    Finset (Fin h) := by
  classical exact Finset.univ.filter fun j ↦ ¬ S j ≤ orthHyperplane a

theorem orthAvoidSet_def (S : Fin h → Submodule F (Fin k → F)) (a : Fin k → F)
    [DecidablePred fun j : Fin h ↦ ¬ S j ≤ orthHyperplane a] :
    orthAvoidSet S a = Finset.univ.filter fun j ↦ ¬ S j ≤ orthHyperplane a := by
  classical ext j; simp [orthAvoidSet]

@[simp, grind =]
theorem mem_orthAvoidSet {S : Fin h → Submodule F (Fin k → F)} {a : Fin k → F} {j : Fin h} :
    j ∈ orthAvoidSet S a ↔ ¬ S j ≤ orthHyperplane a := by
  classical simp [orthAvoidSet]

@[simp]
theorem orthAvoidSet_zero (S : Fin h → Submodule F (Fin k → F)) :
    orthAvoidSet S (0 : Fin k → F) = ∅ := by
  ext j
  simp [mem_orthAvoidSet, le_iff_mem_imp_mem]

end SubspaceComplementDefs

/-! ### Coordinate equivalences and bridges to `solomonStifflerMultiset` -/

section Equivalences

variable {F : Type*} [Field F] {k h : ℕ}

/-- Canonical bijection between `SubspaceComplementCoord S` and
`SubgroupComplementCoord ⊤ S`. -/
noncomputable def subspaceComplementEquivTopSubgroup (S : Fin h → Submodule F (Fin k → F)) :
    SubspaceComplementCoord S ≃ SubgroupComplementCoord (⊤ : Subgroup Fˣ) S where
  toFun v := ⟨v.val, by
    obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep F v.val v.property.1
    have hveq : v.val = ((u⁻¹ : Fˣ) : F) • (Projectivization.mk F v.val v.property.1).rep := by
      rw [← Units.smul_def, ← hu, inv_smul_smul]
    refine ⟨⟨u⁻¹, Subgroup.mem_top _⟩, Projectivization.mk F v.val v.property.1,
      fun i hle ↦ v.property.2 i ?_, hveq⟩
    have hmem : (Projectivization.mk F v.val v.property.1).rep ∈ S i :=
      (rep_mem_iff_submodule_le _ (S i)).mpr hle
    exact hveq ▸ (S i).smul_mem ((u⁻¹ : Fˣ) : F) hmem⟩
  invFun v := ⟨v.val, by
    obtain ⟨u, P, hP, hveq⟩ := v.property
    rw [hveq]
    refine ⟨smul_ne_zero u.val.ne_zero P.rep_ne_zero, fun i hmem ↦ hP i ?_⟩
    rw [← rep_mem_iff_submodule_le]
    have hin : ((u.val⁻¹ : Fˣ) : F) • ((u.val : F) • P.rep) ∈ S i := (S i).smul_mem _ hmem
    simpa [smul_smul] using hin⟩
  left_inv _ := SubspaceComplementCoord.ext rfl
  right_inv _ := SubgroupComplementCoord.ext rfl

@[simp, grind =]
theorem subspaceComplementEquivTopSubgroup_apply_coe
    (S : Fin h → Submodule F (Fin k → F)) (v : SubspaceComplementCoord S) :
    (subspaceComplementEquivTopSubgroup S v).val = v.val := rfl

@[simp, grind =]
theorem subspaceComplementEquivTopSubgroup_symm_apply_coe
    (S : Fin h → Submodule F (Fin k → F))
    (v : SubgroupComplementCoord (⊤ : Subgroup Fˣ) S) :
    ((subspaceComplementEquivTopSubgroup S).symm v).val = v.val := rfl

/-- `subspaceComplementCode S` is permutation-equivalent to `subgroupComplementCode ⊤ S`. -/
theorem isPermutationEquivalent_subspaceComplementCode
    (S : Fin h → Submodule F (Fin k → F)) :
    IsPermutationEquivalent (subspaceComplementCode S)
      (subgroupComplementCode (⊤ : Subgroup Fˣ) S) := by
  let e := subspaceComplementEquivTopSubgroup S
  rw [isPermutationEquivalent_iff]
  refine ⟨e, ?_⟩
  ext w
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, mem_subspaceComplementCode,
    mem_subgroupComplementCode]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    refine ⟨a, ?_⟩
    ext v
    simp [e, LinearEquiv.funCongrLeft_apply]
  · rintro ⟨a, rfl⟩
    refine ⟨subspaceComplementEvalMap S a, ⟨a, rfl⟩, ?_⟩
    ext v
    simp [e, LinearEquiv.funCongrLeft_apply]

private lemma unit_smul_rep_inj {k : ℕ} {u₁ u₂ : Fˣ}
    {P₁ P₂ : Projectivization F (Fin k → F)}
    (heq : (u₁ : F) • P₁.rep = (u₂ : F) • P₂.rep) : u₁ = u₂ ∧ P₁ = P₂ := by
  have hP : P₁ = P₂ := by
    rw [← P₁.mk_rep, ← P₂.mk_rep, Projectivization.mk_eq_mk_iff]
    exact ⟨u₁⁻¹ * u₂, by
      rw [mul_smul, Units.smul_def u₂ P₂.rep, ← heq, ← Units.smul_def u₁ P₁.rep, inv_smul_smul]⟩
  subst hP
  have hdiff : ((u₁ : F) - (u₂ : F)) • P₁.rep = 0 := by
    rw [sub_smul, heq, sub_self]
  have hu : (u₁ : F) = (u₂ : F) :=
    sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right P₁.rep_ne_zero)
  exact ⟨Units.ext hu, rfl⟩

/-- Pointwise multiplicity formula for `e • solomonStifflerMultiset 1 S`. -/
theorem nsmul_solomonStifflerOne_apply (e : ℕ) (S : Fin h → Submodule F (Fin k → F))
    (P : Projectivization F (Fin k → F)) :
    (e • solomonStifflerMultiset 1 S) P =
      by classical exact if ∀ i : Fin h, ¬ P.submodule ≤ S i then e else 0 := by
  classical
  change e * solomonStifflerMultiset 1 S P = _
  rw [solomonStifflerMultiset_def]
  by_cases hP : ∀ i : Fin h, ¬ P.submodule ≤ S i
  · have hflt : (Finset.univ.filter fun j : Fin h ↦ P.submodule ≤ S j) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j _ ↦ hP j
    rw [hflt, Finset.card_empty]
    simp [hP]
  · push Not at hP
    obtain ⟨j, hj⟩ := hP
    have hpos : 0 < (Finset.univ.filter fun i : Fin h ↦ P.submodule ≤ S i).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hsub : 1 - (Finset.univ.filter fun i : Fin h ↦ P.submodule ≤ S i).card = 0 := by omega
    have hnot : ¬ ∀ i : Fin h, ¬ P.submodule ≤ S i := by push Not; exact ⟨j, hj⟩
    simp [hsub, hnot]

section FiniteFieldEquiv

variable [Finite F]

private noncomputable def subgroupComplementCoordEquivAndUnit (H : Subgroup Fˣ)
    (S : Fin h → Submodule F (Fin k → F)) :
    {σ : SubgroupComplementCoord H S ≃
        (Nat.card H • solomonStifflerMultiset 1 S).Coord //
      ∃ u : SubgroupComplementCoord H S → Fˣ,
        ∀ v : SubgroupComplementCoord H S, v.val = (u v : F) • (σ v).1.rep} := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let eH : ↥H ≃ Fin (Nat.card H) :=
    (Fintype.equivFin H).trans (finCongr Nat.card_eq_fintype_card.symm)
  let PSub := {P : Projectivization F (Fin k → F) // ∀ i : Fin h, ¬ P.submodule ≤ S i}
  let g : ↥H × PSub → SubgroupComplementCoord H S :=
    fun p ↦ ⟨(p.1.val : F) • p.2.val.rep, ⟨p.1, p.2.val, p.2.property, rfl⟩⟩
  have hg_bij : Function.Bijective g := by
    refine ⟨fun p₁ p₂ hp ↦ ?_, fun v ↦ ?_⟩
    · have hv := congrArg Subtype.val hp
      obtain ⟨hu, hP⟩ := unit_smul_rep_inj hv
      exact Prod.ext (Subtype.ext hu) (Subtype.ext hP)
    · obtain ⟨u, P, hP, huv⟩ := v.property
      exact ⟨⟨u, ⟨P, hP⟩⟩, SubgroupComplementCoord.ext huv.symm⟩
  let e1 : SubgroupComplementCoord H S ≃ ↥H × PSub := (Equiv.ofBijective g hg_bij).symm
  have he1_val : ∀ v : SubgroupComplementCoord H S,
      v.val = ((e1 v).1.val : F) • (e1 v).2.val.rep := fun v ↦
    (congrArg Subtype.val ((Equiv.ofBijective g hg_bij).apply_symm_apply v)).symm
  let M := Nat.card H • solomonStifflerMultiset 1 S
  have hM_pos : ∀ P : Projectivization F (Fin k → F),
      M P = if ∀ i : Fin h, ¬ P.submodule ≤ S i then Nat.card H else 0 :=
    nsmul_solomonStifflerOne_apply (Nat.card H) S
  have hcastM : ∀ P : Projectivization F (Fin k → F),
      (∀ i : Fin h, ¬ P.submodule ≤ S i) → M P = Nat.card H := fun P hP ↦ by
    rw [hM_pos P]; simp [hP]
  let f2 : ↥H × PSub → M.Coord := fun p ↦
    ⟨p.2.val, Fin.cast (hcastM p.2.val p.2.property).symm (eH p.1)⟩
  have hf2_bij : Function.Bijective f2 := by
    refine ⟨fun p₁ p₂ hp ↦ ?_, fun ⟨P, idx⟩ ↦ ?_⟩
    · have hP : p₁.2.val = p₂.2.val := congrArg Sigma.fst hp
      have hPsub : p₁.2 = p₂.2 := Subtype.ext hP
      have hcast : ∀ (q : PSub), q = p₁.2 → ∀ (i₁ : Fin (Nat.card H)),
          (⟨p₁.2.val, Fin.cast (hcastM p₁.2.val p₁.2.property).symm i₁⟩ : M.Coord) =
            ⟨q.val, Fin.cast (hcastM q.val q.property).symm (eH p₂.1)⟩ →
          i₁ = eH p₂.1 := by
        rintro q rfl i₁ h1
        have hs := eq_of_heq (Sigma.ext_iff.mp h1).2
        exact Fin.ext (by simpa using congrArg Fin.val hs)
      have hi := hcast p₂.2 hPsub.symm (eH p₁.1) hp
      exact Prod.ext (eH.injective hi) hPsub
    · have hMnz : M P ≠ 0 := Nat.pos_iff_ne_zero.mp (Fin.pos idx)
      have hP : ∀ i : Fin h, ¬ P.submodule ≤ S i := by
        by_contra hnot
        simp [hM_pos P, hnot] at hMnz
      let idx' : Fin (Nat.card H) := Fin.cast (hcastM P hP) idx
      refine ⟨⟨eH.symm idx', ⟨P, hP⟩⟩, ?_⟩
      refine Sigma.ext rfl (heq_of_eq ?_)
      simp [f2, idx']
  let σ : SubgroupComplementCoord H S ≃ M.Coord := e1.trans (Equiv.ofBijective f2 hf2_bij)
  refine ⟨σ, fun v ↦ (e1 v).1.val, fun v ↦ ?_⟩
  have hfst : (σ v).1 = (e1 v).2.val := rfl
  rw [hfst]
  exact he1_val v

/-- `subgroupComplementCode H S` is monomially equivalent to
`(Nat.card H • solomonStifflerMultiset 1 S).toLinearCode`. -/
theorem isMonomialEquivalent_subgroupComplementCode (H : Subgroup Fˣ)
    (S : Fin h → Submodule F (Fin k → F)) :
    IsMonomialEquivalent (subgroupComplementCode H S)
      ((Nat.card H • solomonStifflerMultiset 1 S).toLinearCode) := by
  obtain ⟨σ, u, hu⟩ := subgroupComplementCoordEquivAndUnit H S
  rw [isMonomialEquivalent_iff]
  refine ⟨fun v ↦ (u v)⁻¹, σ, ?_⟩
  ext w
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, mem_subgroupComplementCode,
    PointMultiset.mem_toLinearCode]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    refine ⟨a, ?_⟩
    ext x
    have hx := hu (σ.symm x)
    rw [σ.apply_symm_apply] at hx
    rw [PointMultiset.evalLinearMap_apply, monomialEquiv_apply, subgroupComplementEvalMap_apply,
      Units.val_inv_eq_inv_val, hx, dotProduct_smul, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (u (σ.symm x)).ne_zero, one_mul]
  · rintro ⟨a, rfl⟩
    refine ⟨subgroupComplementEvalMap H S a, ⟨a, rfl⟩, ?_⟩
    ext x
    have hx := hu (σ.symm x)
    rw [σ.apply_symm_apply] at hx
    rw [monomialEquiv_apply, subgroupComplementEvalMap_apply, Units.val_inv_eq_inv_val, hx,
      dotProduct_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (u (σ.symm x)).ne_zero,
      one_mul, PointMultiset.evalLinearMap_apply]

end FiniteFieldEquiv

/-- `subspaceComplementCode S` is monomially equivalent to
`((Fintype.card F - 1) • solomonStifflerMultiset 1 S).toLinearCode`. -/
theorem isMonomialEquivalent_subspaceComplementCode [Fintype F]
    (S : Fin h → Submodule F (Fin k → F)) :
    IsMonomialEquivalent (subspaceComplementCode S)
      (((Fintype.card F - 1) • solomonStifflerMultiset 1 S).toLinearCode) := by
  classical
  have h1 := (isPermutationEquivalent_subspaceComplementCode S).isMonomialEquivalent
  have h2 := isMonomialEquivalent_subgroupComplementCode (⊤ : Subgroup Fˣ) S
  have hcard : Nat.card (⊤ : Subgroup Fˣ) = Fintype.card F - 1 := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_units]
  rw [hcard] at h2
  exact h1.trans h2

end Equivalences

/-! ### Exact lengths, hyperplane weights, and direct-sum weight distributions -/

section LengthAndWeights

section SubgroupCardEq

variable {F : Type*} [Field F] [Finite F] {k h : ℕ}

/-- Cardinality of `SubgroupComplementCoord H S` equals
`Nat.card H * (solomonStifflerMultiset 1 S).card`. -/
theorem card_subgroupComplementCoord_eq (H : Subgroup Fˣ)
    (S : Fin h → Submodule F (Fin k → F)) [Fintype (Projectivization F (Fin k → F))] :
    Fintype.card (SubgroupComplementCoord H S) =
      Nat.card H * (solomonStifflerMultiset 1 S).card := by
  obtain ⟨σ, _, _⟩ := subgroupComplementCoordEquivAndUnit H S
  rw [Fintype.card_congr σ, PointMultiset.card_coord, PointMultiset.card_def,
    PointMultiset.evalSubspace_nsmul, ← PointMultiset.card_def]

end SubgroupCardEq

private lemma evalLinearMap_nsmul_eq {F : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (e : ℕ) (M : PointMultiset F (Fin k → F)) [Fintype (Projectivization F (Fin k → F))]
    (a : Fin k → F) :
    hammingNorm ((e • M).evalLinearMap a) = e * hammingNorm (M.evalLinearMap a) := by
  have h1 := (e • M).hammingNorm_evalLinearMap_add a
  have h2 := M.hammingNorm_evalLinearMap_add a
  rw [PointMultiset.card_def, PointMultiset.evalSubspace_nsmul,
    PointMultiset.evalSubspace_nsmul, ← PointMultiset.card_def] at h1
  have hle : (e • M).evalSubspace (orthHyperplane a) ≤ (e • M).card :=
    (e • M).evalSubspace_le_card _
  rw [PointMultiset.card_def, PointMultiset.evalSubspace_nsmul,
    PointMultiset.evalSubspace_nsmul, ← PointMultiset.card_def] at hle
  have hmul := congrArg (e * ·) h2
  rw [Nat.mul_add] at hmul
  omega

section FintypeLengthAndWeights

variable {F : Type*} [Field F] [Fintype F] {k h : ℕ}

private lemma card_solomonStifflerOne_mul_sub_one
    [Fintype (Projectivization F (Fin k → F))]
    {S : Fin h → Submodule F (Fin k → F)}
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j))) :
    (solomonStifflerMultiset 1 S).card * (Fintype.card F - 1) +
        ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) =
      Fintype.card F ^ k - 1 := by
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hcard := card_solomonStifflerMultiset (filter_proj_card_le_one hdisj)
  have hmul := congrArg (· * (Fintype.card F - 1)) hcard
  simp only [Nat.add_mul, one_mul, Finset.sum_mul] at hmul
  have hterm : ∀ i : Fin h,
      (∑ j ∈ Finset.range (Module.finrank F (S i)), Fintype.card F ^ j) *
          (Fintype.card F - 1) =
        Fintype.card F ^ Module.finrank F (S i) - 1 := fun i ↦ by
    have hq1 := sub_one_mul_qarySimplexLength_add_one hq (Module.finrank F (S i))
    rw [qarySimplexLength_def] at hq1
    rw [mul_comm]; omega
  have htop : (∑ j ∈ Finset.range k, Fintype.card F ^ j) * (Fintype.card F - 1) =
      Fintype.card F ^ k - 1 := by
    have hq1 := sub_one_mul_qarySimplexLength_add_one hq k
    rw [qarySimplexLength_def] at hq1
    rw [mul_comm]; omega
  have hsum : (∑ x : Fin h, ∑ i ∈ Finset.range (Module.finrank F (S x)),
        Fintype.card F ^ i * (Fintype.card F - 1)) =
      ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul]; exact hterm i
  rw [hsum, ← Finset.sum_mul, htop] at hmul
  exact hmul

/-- Additive length formula for `solomonStifflerMultiset 1 S` via `qarySimplexLength`. -/
theorem card_solomonStifflerOne_add
    {S : Fin h → Submodule F (Fin k → F)}
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    [Fintype (Projectivization F (Fin k → F))] :
    (solomonStifflerMultiset 1 S).card +
        ∑ i : Fin h, qarySimplexLength (Fintype.card F) (Module.finrank F (S i)) =
      qarySimplexLength (Fintype.card F) k := by
  simpa only [one_mul, qarySimplexLength_def] using
    card_solomonStifflerMultiset (filter_proj_card_le_one hdisj)

/-- Cardinality of `SubspaceComplementCoord S` under pairwise disjointness of `S`. -/
theorem card_subspaceComplementCoord {S : Fin h → Submodule F (Fin k → F)}
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j))) :
    Fintype.card (SubspaceComplementCoord S) +
        ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) =
      Fintype.card F ^ k - 1 := by
  classical
  let _ : Fintype (Projectivization F (Fin k → F)) := Fintype.ofFinite _
  have hperm := isMonomialEquivalent_subspaceComplementCode S
  have hc1 : Fintype.card (SubspaceComplementCoord S) =
      ((Fintype.card F - 1) • solomonStifflerMultiset 1 S).card := by
    obtain ⟨_, σ, -⟩ := isMonomialEquivalent_iff.mp hperm
    rw [Fintype.card_congr σ, PointMultiset.card_coord]
  have hc2 : ((Fintype.card F - 1) • solomonStifflerMultiset 1 S).card =
      (Fintype.card F - 1) * (solomonStifflerMultiset 1 S).card := by
    rw [PointMultiset.card_def, PointMultiset.evalSubspace_nsmul, ← PointMultiset.card_def]
  rw [hc1, hc2, mul_comm]
  exact card_solomonStifflerOne_mul_sub_one hdisj

/-- Exact cleared-denominator length formula for `SubgroupComplementCoord H S`. -/
theorem card_subgroupComplementCoord {H : Subgroup Fˣ}
    {S : Fin h → Submodule F (Fin k → F)}
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j))) :
    Fintype.card (SubgroupComplementCoord H S) * (Fintype.card F - 1) +
        Nat.card H * ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) =
      Nat.card H * (Fintype.card F ^ k - 1) := by
  classical
  let _ : Fintype (Projectivization F (Fin k → F)) := Fintype.ofFinite _
  rw [card_subgroupComplementCoord_eq H S, mul_assoc,
    ← Nat.mul_add, card_solomonStifflerOne_mul_sub_one hdisj]

/-- Additive weight formula for `(solomonStifflerMultiset 1 S).evalLinearMap a`:
each subspace `S j` not contained in `orthHyperplane a` deducts `q ^ (finrank F (S j) - 1)` from
`q ^ (k - 1)`. -/
theorem hammingNorm_solomonStifflerOne_evalLinearMap_add [DecidableEq F] (hk : 1 ≤ k)
    [Fintype (Projectivization F (Fin k → F))] {S : Fin h → Submodule F (Fin k → F)}
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hdim : ∀ i : Fin h, 1 ≤ Module.finrank F (S i)) {a : Fin k → F} (ha : a ≠ 0) :
    hammingNorm ((solomonStifflerMultiset 1 S).evalLinearMap a) +
        ∑ j ∈ orthAvoidSet S a, Fintype.card F ^ (Module.finrank F (S j) - 1) =
      Fintype.card F ^ (k - 1) := by
  classical
  have htop := evalSubspace_solomonStifflerMultiset_add (filter_proj_card_le_one hdisj)
    (⊤ : Submodule F (Fin k → F))
  have hH := evalSubspace_solomonStifflerMultiset_add (filter_proj_card_le_one hdisj)
    (orthHyperplane a)
  have hwt := (solomonStifflerMultiset 1 S).hammingNorm_evalLinearMap_add a
  rw [PointMultiset.card_def] at hwt
  have hHtop : (subspaceIndicator (⊤ : Submodule F (Fin k → F))).evalSubspace ⊤ =
      (subspaceIndicator (⊤ : Submodule F (Fin k → F))).evalSubspace (orthHyperplane a) +
        Fintype.card F ^ (k - 1) := by
    rw [evalSubspace_subspaceIndicator, evalSubspace_subspaceIndicator, top_inf_eq, inf_top_eq,
      finrank_top, Module.finrank_fin_fun,
      show Module.finrank F (orthHyperplane a) = k - 1 by
        have := finrank_orthHyperplane_add_one ha; omega,
      show k = (k - 1) + 1 by omega, Finset.sum_range_succ]
    simp
  have hSdiff : ∀ j : Fin h,
      (subspaceIndicator (S j)).evalSubspace ⊤ =
        (subspaceIndicator (S j)).evalSubspace (orthHyperplane a) +
          if j ∈ orthAvoidSet S a then Fintype.card F ^ (Module.finrank F (S j) - 1) else 0 := by
    intro j
    rw [evalSubspace_subspaceIndicator, evalSubspace_subspaceIndicator, top_inf_eq]
    by_cases hj : S j ≤ orthHyperplane a
    · have hinf : orthHyperplane a ⊓ S j = S j := inf_eq_right.mpr hj
      rw [hinf]
      simp [hj]
    · have hsup_top : orthHyperplane a ⊔ S j = ⊤ := by
        by_contra hne
        have hlt := Submodule.finrank_lt hne
        have hle := Submodule.finrank_mono (le_sup_left : orthHyperplane a ≤ orthHyperplane a ⊔ S j)
        have ha_dim := finrank_orthHyperplane_add_one ha
        rw [Module.finrank_fin_fun] at hlt
        have heq : orthHyperplane a = orthHyperplane a ⊔ S j :=
          Submodule.eq_of_le_of_finrank_eq le_sup_left (by omega)
        exact hj (le_sup_right.trans heq.symm.le)
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (orthHyperplane a) (S j)
      rw [hsup_top, finrank_top, Module.finrank_fin_fun] at hgrass
      have ha_dim := finrank_orthHyperplane_add_one ha
      have hinf_dim : Module.finrank F ↥(orthHyperplane a ⊓ S j) =
          Module.finrank F (S j) - 1 := by omega
      have hite :
          (if j ∈ orthAvoidSet S a then Fintype.card F ^ (Module.finrank F (S j) - 1) else 0) =
            Fintype.card F ^ (Module.finrank F (S j) - 1) := by simp [hj]
      rw [hinf_dim, hite]
      conv_lhs => rw [← Nat.sub_add_cancel (hdim j), Finset.sum_range_succ]
  have hsum_j :
      (∑ j : Fin h, (subspaceIndicator (S j)).evalSubspace ⊤) =
        (∑ j : Fin h, (subspaceIndicator (S j)).evalSubspace (orthHyperplane a)) +
          ∑ j ∈ orthAvoidSet S a, Fintype.card F ^ (Module.finrank F (S j) - 1) := by
    simp_rw [hSdiff, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hHtop, hsum_j, one_mul] at htop
  rw [one_mul] at hH
  omega

/-- Scaled weight formula for `(e • solomonStifflerMultiset 1 S).evalLinearMap a`. -/
theorem hammingNorm_nsmul_solomonStifflerOne_evalLinearMap_add [DecidableEq F] (e : ℕ)
    (hk : 1 ≤ k) [Fintype (Projectivization F (Fin k → F))]
    {S : Fin h → Submodule F (Fin k → F)}
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hdim : ∀ i : Fin h, 1 ≤ Module.finrank F (S i)) {a : Fin k → F} (ha : a ≠ 0) :
    hammingNorm ((e • solomonStifflerMultiset 1 S).evalLinearMap a) +
        e * ∑ j ∈ orthAvoidSet S a, Fintype.card F ^ (Module.finrank F (S j) - 1) =
      e * Fintype.card F ^ (k - 1) := by
  rw [evalLinearMap_nsmul_eq, ← Nat.mul_add,
    hammingNorm_solomonStifflerOne_evalLinearMap_add hk hdisj hdim ha]

end FintypeLengthAndWeights

section FiniteWeights

/-- **At most `2 ^ h` distinct nonzero weights** for
`(e • solomonStifflerMultiset 1 S).toLinearCode` (and any code monomially equivalent to it). -/
theorem ncard_nonzeroWeights_le_two_pow {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {k h : ℕ} (e : ℕ) (hk : 1 ≤ k) [Fintype (Projectivization F (Fin k → F))]
    {S : Fin h → Submodule F (Fin k → F)}
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hdim : ∀ i : Fin h, 1 ≤ Module.finrank F (S i)) :
    {w : ℕ | 0 < w ∧
      ((e • solomonStifflerMultiset 1 S).toLinearCode :
        Set ((e • solomonStifflerMultiset 1 S).Coord → F)).weightDistribution w ≠ 0}.ncard ≤
        2 ^ h := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let M := e • solomonStifflerMultiset 1 S
  let f : Finset (Fin h) → ℕ := fun J ↦
    e * Fintype.card F ^ (k - 1) -
      e * ∑ j ∈ J, Fintype.card F ^ (Module.finrank F (S j) - 1)
  have hsub :
      {w : ℕ | 0 < w ∧ (M.toLinearCode : Set (M.Coord → F)).weightDistribution w ≠ 0} ⊆
        f '' ((Finset.univ : Finset (Finset (Fin h))) : Set (Finset (Fin h))) := by
    intro w ⟨hwpos, hne⟩
    obtain ⟨c, hcM, hcw⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hne
    obtain ⟨a, rfl⟩ := (PointMultiset.mem_toLinearCode M).mp hcM
    have ha : a ≠ 0 := fun ha0 ↦ by simp [ha0] at hcw; omega
    let J : Finset (Fin h) := orthAvoidSet S a
    refine ⟨J, Finset.mem_coe.mpr (Finset.mem_univ J), ?_⟩
    have hwt := hammingNorm_nsmul_solomonStifflerOne_evalLinearMap_add e hk hdisj hdim ha
    change hammingNorm (M.evalLinearMap a) = w at hcw
    dsimp [f, J]
    rw [← hcw, ← hwt, Nat.add_sub_cancel]
  calc
    {w : ℕ | 0 < w ∧ (M.toLinearCode : Set (M.Coord → F)).weightDistribution w ≠ 0}.ncard
      ≤ (f '' ((Finset.univ : Finset (Finset (Fin h))) : Set (Finset (Fin h)))).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ ((Finset.univ : Finset (Finset (Fin h))) : Set (Finset (Fin h))).ncard :=
        Set.ncard_image_le
    _ = 2 ^ h := by
        rw [Set.ncard_coe_finset, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

end FiniteWeights

section DirectSumWeightEnum

variable {F : Type*} [Field F] [Fintype F] {k h : ℕ}

/-- Exact hyperplane-avoidance enumeration for `iSupIndep` subspace families:
the number of `a : Fin k → F` whose orthogonal hyperplane avoids precisely the subcollection `J`
of subspaces `S j` equals `q ^ (k - ∑ j, u j) * ∏ j ∈ J, (q ^ u j - 1)`. -/
theorem card_filter_orthAvoidSet_of_iSupIndep {S : Fin h → Submodule F (Fin k → F)}
    (hiSup : iSupIndep S) :
    ∀ J : Finset (Fin h),
      (Finset.univ.filter fun a : Fin k → F ↦ orthAvoidSet S a = J).card =
      Fintype.card F ^ (k - ∑ j : Fin h, Module.finrank F (S j)) *
        ∏ j ∈ J, (Fintype.card F ^ Module.finrank F (S j) - 1) := by
  classical
  let φ : (Fin k → F) →ₗ[F] (Π j : Fin h, S j →ₗ[F] F) :=
    { toFun := fun a j ↦
        ({ toFun := fun v ↦ a ⬝ᵥ v.val
           map_add' := fun x y ↦ dotProduct_add a x.val y.val
           map_smul' := fun c x ↦ by simp [dotProduct_smul] } : S j →ₗ[F] F)
      map_add' := fun a b ↦ by ext j x; exact add_dotProduct a b x.val
      map_smul' := fun c a ↦ by ext j x; simp [smul_dotProduct] }
  have hsum_map_le : ∀ a : Fin k → F, ∀ j : Fin h, φ a j = 0 ↔ S j ≤ orthHyperplane a :=
    fun a j ↦ ⟨fun h v hv ↦ by simpa [φ] using LinearMap.ext_iff.mp h ⟨v, hv⟩,
      fun h ↦ LinearMap.ext fun v ↦ h v.property⟩
  have hsurj : Function.Surjective φ := by
    intro g
    let gSum : (Π₀ j : Fin h, ↥(S j)) →ₗ[F] F := DFinsupp.lsum F g
    let lsum : (Π₀ j : Fin h, ↥(S j)) →ₗ[F] (Fin k → F) :=
      DFinsupp.lsum F fun j ↦ (S j).subtype
    have hlsum_inj : Function.Injective lsum := hiSup.dfinsupp_lsum_injective
    obtain ⟨fLeft, hfLeft⟩ := LinearMap.exists_leftInverse_of_injective lsum
      (LinearMap.ker_eq_bot.mpr hlsum_inj)
    let f : (Fin k → F) →ₗ[F] F := gSum.comp fLeft
    let a : Fin k → F := fun i ↦ f (Pi.single i 1)
    refine ⟨a, ?_⟩
    ext j x
    have hx : f x.val = g j x := by
      have h1 := LinearMap.congr_fun hfLeft (DFinsupp.single j x)
      rw [LinearMap.comp_apply, LinearMap.id_apply] at h1
      have hls : lsum (DFinsupp.single j x) = x.val := by simp [lsum]
      have hgs : gSum (DFinsupp.single j x) = g j x := by simp [gSum]
      calc f x.val = gSum (fLeft (lsum (DFinsupp.single j x))) := by simp [f, hls]
        _ = gSum (DFinsupp.single j x) := by rw [h1]
        _ = g j x := hgs
    have hdot : a ⬝ᵥ x.val = f x.val := by
      calc a ⬝ᵥ x.val = ∑ i : Fin k, (x.val i) • f (Pi.single i 1) := by
            simp [a, dotProduct, mul_comm, smul_eq_mul]
        _ = f (∑ i : Fin k, (x.val i) • Pi.single i 1) := by rw [map_sum]; simp [map_smul]
        _ = f x.val := by
            congr 1
            funext m
            simp [Finset.sum_apply, Pi.single_apply]
    simp [φ, hdot.trans hx]
  have hfin_cod : Module.finrank F (Π j : Fin h, S j →ₗ[F] F) =
      ∑ j : Fin h, Module.finrank F (S j) := by
    rw [Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (Module.finBasis F (S j) |>.dualBasis.equivFun).finrank_eq.trans
      (Module.finrank_fin_fun F)
  have hker_dim : Module.finrank F (LinearMap.ker φ) = k - ∑ j : Fin h, Module.finrank F (S j) := by
    have hr := φ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hfin_cod, Module.finrank_fin_fun] at hr
    omega
  have hker_card : Nat.card (LinearMap.ker φ) =
      Fintype.card F ^ (k - ∑ j : Fin h, Module.finrank F (S j)) := by
    have e := LinearEquiv.ofFinrankEq (LinearMap.ker φ)
      (Fin (k - ∑ j : Fin h, Module.finrank F (S j)) → F)
      (by rw [hker_dim, Module.finrank_fin_fun])
    rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hfiber : ∀ g : Π j : Fin h, S j →ₗ[F] F,
      (Finset.univ.filter fun a : Fin k → F ↦ φ a = g).card =
        Fintype.card F ^ (k - ∑ j : Fin h, Module.finrank F (S j)) := fun g ↦ by
    obtain ⟨a₀, rfl⟩ := hsurj g
    have heq : (Finset.univ.filter fun a : Fin k → F ↦ φ a = φ a₀) =
        (Finset.univ.filter fun z : Fin k → F ↦ φ z = 0).image (· + a₀) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun h ↦ ⟨a - a₀, by simp [h], sub_add_cancel a a₀⟩,
        fun ⟨z, hz, hza⟩ ↦ by rw [← hza, map_add, hz, zero_add]⟩
    rw [heq, Finset.card_image_of_injective _ (add_left_injective a₀)]
    have hcard_ker : (Finset.univ.filter fun z : Fin k → F ↦ φ z = 0).card =
        Nat.card (LinearMap.ker φ) := by
      rw [← Fintype.card_coe (Finset.univ.filter fun z : Fin k → F ↦ φ z = 0),
        ← Nat.card_eq_fintype_card]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun z ↦ ?_)
      simp [LinearMap.mem_ker]
    rw [hcard_ker, hker_card]
  have hfin_dual : ∀ j : Fin h, Finite (S j →ₗ[F] F) := fun j ↦
    Finite.of_equiv _ (Module.finBasis F (S j) |>.dualBasis.equivFun).toEquiv.symm
  let _ : ∀ j : Fin h, Fintype (S j →ₗ[F] F) := fun j ↦ Fintype.ofFinite _
  let _ : Fintype (Π j : Fin h, S j →ₗ[F] F) := Pi.instFintype
  intro J
  let good : Finset (Π j : Fin h, S j →ₗ[F] F) :=
    Finset.univ.filter fun g ↦ (Finset.univ.filter fun j : Fin h ↦ g j ≠ 0) = J
  have hpart :
      (Finset.univ.filter fun a : Fin k → F ↦ orthAvoidSet S a = J).card =
        ∑ g ∈ good, (Finset.univ.filter fun a : Fin k → F ↦ φ a = g).card := by
    have hsub : ∀ a : Fin k → F,
        orthAvoidSet S a = Finset.univ.filter (fun j : Fin h ↦ φ a j ≠ 0) :=
      fun a ↦ by ext j; simp [mem_orthAvoidSet, hsum_map_le]
    have hflt_eq : (Finset.univ.filter fun a : Fin k → F ↦ orthAvoidSet S a = J) =
        Finset.univ.filter fun a : Fin k → F ↦ φ a ∈ good := by
      ext a
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hsub]
    rw [hflt_eq, Finset.card_filter, Finset.sum_congr rfl fun a _ ↦
      show (if φ a ∈ good then 1 else 0) = ∑ g ∈ good, if φ a = g then 1 else 0 from by simp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ by rw [Finset.card_filter]
  rw [hpart, Finset.sum_congr rfl fun g _ ↦ hfiber g, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  have hgood_eq : good = Fintype.piFinset (fun j : Fin h ↦
      if j ∈ J then Finset.univ.erase (0 : S j →ₗ[F] F) else {0}) := by
    ext g
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.ext_iff, ne_eq]
    refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
    · split_ifs with hj
      · simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true]
        exact (h j).mpr hj
      · simp only [Finset.mem_singleton]
        by_contra hne
        exact hj ((h j).mp hne)
    · have hj := h j
      split_ifs at hj with hmem
      · simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true] at hj
        exact ⟨fun _ ↦ hmem, fun _ ↦ hj⟩
      · simp only [Finset.mem_singleton] at hj
        exact ⟨fun hne ↦ absurd hj hne, fun hmem' ↦ absurd hmem' hmem⟩
  have hcard_dual : ∀ j : Fin h,
      Fintype.card (S j →ₗ[F] F) = Fintype.card F ^ Module.finrank F (S j) := fun j ↦ by
    rw [← Nat.card_eq_fintype_card,
      Nat.card_congr (Module.finBasis F (S j) |>.dualBasis.equivFun).toEquiv,
      Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_fin]
  have hprod_eq :
      (∏ j : Fin h, (if j ∈ J then Finset.univ.erase (0 : S j →ₗ[F] F) else {0}).card) =
        ∏ j ∈ J, (Fintype.card F ^ Module.finrank F (S j) - 1) := by
    have hterm : ∀ j : Fin h,
        (if j ∈ J then Finset.univ.erase (0 : S j →ₗ[F] F) else {0}).card =
          if j ∈ J then Fintype.card F ^ Module.finrank F (S j) - 1 else 1 := fun j ↦ by
      split_ifs with hj
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_dual]
      · simp
    rw [Finset.prod_congr rfl fun j _ ↦ hterm j, Finset.prod_ite, Finset.prod_const_one, mul_one]
    refine Finset.prod_congr (by ext j; simp) fun _ _ ↦ rfl
  rw [hgood_eq, Fintype.card_piFinset]
  exact hprod_eq

/-- Exact additive weight distribution formula for `(e • solomonStifflerMultiset 1 S).toLinearCode`
whenever `S` is a direct-sum family (`iSupIndep S`), `1 ≤ finrank F (S i)`, and `w > 0`. The
`(if w = e * q ^ (k - 1) then 1 else 0)` summand accounts for `a = 0`, whose orthogonal hyperplane
is `⊤` and therefore lies in the `J = ∅` fiber. -/
theorem weightDistribution_nsmul_solomonStifflerOne_of_iSupIndep [DecidableEq F]
    {e : ℕ} (he : 1 ≤ e) (hk : 1 ≤ k) [Fintype (Projectivization F (Fin k → F))]
    {S : Fin h → Submodule F (Fin k → F)} (hiSup : iSupIndep S)
    (hdim : ∀ i : Fin h, 1 ≤ Module.finrank F (S i))
    (hspan : (e • solomonStifflerMultiset 1 S).IsSpanning) {w : ℕ} (hw : 0 < w) :
    ((e • solomonStifflerMultiset 1 S).toLinearCode :
        Set ((e • solomonStifflerMultiset 1 S).Coord → F)).weightDistribution w +
        (if w = e * Fintype.card F ^ (k - 1) then 1 else 0) =
      Fintype.card F ^ (k - ∑ j : Fin h, Module.finrank F (S j)) *
        ∑ J ∈ (Finset.univ : Finset (Finset (Fin h))).filter (fun J ↦
          e * (Fintype.card F ^ (k - 1) -
            ∑ j ∈ J, Fintype.card F ^ (Module.finrank F (S j) - 1)) = w),
          ∏ j ∈ J, (Fintype.card F ^ Module.finrank F (S j) - 1) := by
  classical
  let M := e • solomonStifflerMultiset 1 S
  have hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)) := hiSup.pairwiseDisjoint
  have hinj : Function.Injective M.evalLinearMap :=
    M.isSpanning_iff_injective_evalLinearMap.mp hspan
  rw [Set.weightDistribution_eq_card_filter (Set.toFinite _)]
  have himg : {x ∈ (Set.toFinite (M.toLinearCode : Set (M.Coord → F))).toFinset |
        hammingNorm x = w} =
      (Finset.univ.filter fun a : Fin k → F ↦ hammingNorm (M.evalLinearMap a) = w).image
        M.evalLinearMap := by
    ext c
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe,
      PointMultiset.mem_toLinearCode, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, rfl⟩, hwt⟩; exact ⟨a, hwt, rfl⟩
    · rintro ⟨a, hwt, rfl⟩; exact ⟨⟨a, rfl⟩, hwt⟩
  rw [himg, Finset.card_image_of_injective _ hinj]
  let goodJ := (Finset.univ : Finset (Finset (Fin h))).filter fun J ↦
    e * (Fintype.card F ^ (k - 1) -
      ∑ j ∈ J, Fintype.card F ^ (Module.finrank F (S j) - 1)) = w
  have hflt : (Finset.univ.filter fun a : Fin k → F ↦ a ≠ 0 ∧ orthAvoidSet S a ∈ goodJ) =
      Finset.univ.filter fun a : Fin k → F ↦ hammingNorm (M.evalLinearMap a) = w := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodJ]
    constructor
    · rintro ⟨ha, hwt⟩
      have hsum := hammingNorm_nsmul_solomonStifflerOne_evalLinearMap_add e hk hdisj hdim ha
      have hle : ∑ j ∈ orthAvoidSet S a, Fintype.card F ^ (Module.finrank F (S j) - 1) ≤
          Fintype.card F ^ (k - 1) :=
        Nat.le_of_mul_le_mul_left (by omega : e * _ ≤ e * _) he
      change hammingNorm (M.evalLinearMap a) +
        e * ∑ j ∈ orthAvoidSet S a, Fintype.card F ^ (Module.finrank F (S j) - 1) =
        e * Fintype.card F ^ (k - 1) at hsum
      have hsub : hammingNorm (M.evalLinearMap a) =
          e * (Fintype.card F ^ (k - 1) -
            ∑ j ∈ orthAvoidSet S a, Fintype.card F ^ (Module.finrank F (S j) - 1)) := by
        rw [Nat.mul_sub_left_distrib]; omega
      exact hsub.trans hwt
    · intro hwt
      have ha : a ≠ 0 := fun ha0 ↦ by simp [ha0] at hwt; omega
      have hsum := hammingNorm_nsmul_solomonStifflerOne_evalLinearMap_add e hk hdisj hdim ha
      change hammingNorm (M.evalLinearMap a) +
        e * ∑ j ∈ orthAvoidSet S a, Fintype.card F ^ (Module.finrank F (S j) - 1) =
        e * Fintype.card F ^ (k - 1) at hsum
      refine ⟨ha, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
  have hadd0 :
      (Finset.univ.filter fun a : Fin k → F ↦ hammingNorm (M.evalLinearMap a) = w).card +
          (if w = e * Fintype.card F ^ (k - 1) then 1 else 0) =
        (Finset.univ.filter fun a : Fin k → F ↦ orthAvoidSet S a ∈ goodJ).card := by
    rw [← hflt]
    by_cases hw_max : w = e * Fintype.card F ^ (k - 1)
    · have h0in :
          (0 : Fin k → F) ∈ Finset.univ.filter fun a : Fin k → F ↦ orthAvoidSet S a ∈ goodJ := by
        simp [goodJ, hw_max]
      have hite : (if w = e * Fintype.card F ^ (k - 1) then 1 else 0) = 1 := by simp [hw_max]
      rw [hite, ← Finset.card_erase_add_one h0in]
      refine congrArg (· + 1) (congrArg Finset.card ?_)
      ext a; simp [Finset.mem_erase]
    · have h0not :
          (0 : Fin k → F) ∉ Finset.univ.filter fun a : Fin k → F ↦ orthAvoidSet S a ∈ goodJ := by
        simp [goodJ, Ne.symm hw_max]
      have hite : (if w = e * Fintype.card F ^ (k - 1) then 1 else 0) = 0 := by simp [hw_max]
      rw [hite, add_zero]
      congr 1; ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun ha0 ↦ h0not (by simpa [ha0] using h), h⟩⟩
  rw [hadd0, Finset.card_filter, Finset.sum_congr rfl fun a _ ↦
    show (if orthAvoidSet S a ∈ goodJ then 1 else 0) =
        ∑ J ∈ goodJ, if orthAvoidSet S a = J then 1 else 0 from by simp,
    Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hcardJ := card_filter_orthAvoidSet_of_iSupIndep hiSup J
  change (∑ a : Fin k → F, if orthAvoidSet S a = J then 1 else 0) = _
  rw [← Finset.card_filter]
  exact hcardJ

end DirectSumWeightEnum

end LengthAndWeights

/-! ### Projectivity, subspace realizations, and cyclic unit subgroups -/

section ProjectiveAndRealizations

/-- Every `PointMultiset` with all multiplicities at most `1` yields a projective linear code. -/
theorem isProjective_pointMultiset_toLinearCode {F : Type*} [Field F] {k : ℕ}
    {M : PointMultiset F (Fin k → F)}
    (hm : ∀ P : Projectivization F (Fin k → F), M P ≤ 1) :
    M.toLinearCode.IsProjective := by
  rw [LinearCode.isProjective_iff, LinearCode.isFullLength_iff]
  refine ⟨fun x ↦ M.exists_apply_ne_zero_of_coord x, fun x y hxy ⟨a, ha⟩ ↦ ?_⟩
  have hPneq : x.1 ≠ y.1 := by
    intro hP
    apply hxy
    rcases x with ⟨Px, ix⟩
    rcases y with ⟨Py, iy⟩
    dsimp only at hP
    subst hP
    have hix : ix.val = 0 := by have := hm Px; omega
    have hiy : iy.val = 0 := by have := hm Px; omega
    congr 1
    exact Fin.ext (hix.trans hiy.symm)
  have hall : ∀ b : Fin k → F, b ⬝ᵥ (x.1.rep - a • y.1.rep) = 0 := fun b ↦ by
    have h := ha (M.evalLinearMap b) ⟨b, rfl⟩
    simp only [PointMultiset.evalLinearMap_apply] at h
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, h, sub_self]
  have hzero : x.1.rep - a • y.1.rep = 0 := funext fun i ↦ by
    simpa [single_dotProduct] using hall (Pi.single i 1)
  have hreq : x.1.rep = a • y.1.rep := sub_eq_zero.mp hzero
  have ha0 : a ≠ 0 := fun ha0 ↦ x.1.rep_ne_zero (by rw [hreq, ha0, zero_smul])
  let u : Fˣ := Units.mk0 a ha0
  have hmk : x.1 = y.1 := by
    rw [← x.1.mk_rep, ← y.1.mk_rep, Projectivization.mk_eq_mk_iff]
    exact ⟨u, by rw [Units.smul_def, show (u : F) = a from rfl, ← hreq]⟩
  exact hPneq hmk

/-- Coordinate-block realization of any `u : Fin h → ℕ` with `∑ i, u i ≤ k` as an `iSupIndep`
family of subspaces of `Fin k → F`. -/
theorem exists_iSupIndep_subspaces {F : Type*} [Field F] {k h : ℕ} {u : Fin h → ℕ}
    (hu : ∑ i : Fin h, u i ≤ k) :
    ∃ S : Fin h → Submodule F (Fin k → F),
      iSupIndep S ∧ ∀ i : Fin h, Module.finrank F (S i) = u i := by
  classical
  let off : Fin h → ℕ := fun i ↦ ∑ j ∈ Finset.univ.filter (· < i), u j
  have hoff_add : ∀ i : Fin h, off i + u i ≤ k := fun i ↦ by
    have hle : off i + u i = ∑ j ∈ Finset.univ.filter (· ≤ i), u j := by
      have hunion : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact le_iff_eq_or_lt
      rw [hunion, Finset.sum_insert (by simp), add_comm]
    exact hle ▸ (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans hu
  have hoff_disj : ∀ {i₁ i₂ : Fin h}, i₁ < i₂ → off i₁ + u i₁ ≤ off i₂ := fun {i₁ i₂} h12 ↦ by
    have hsub : insert i₁ (Finset.univ.filter (· < i₁)) ⊆ Finset.univ.filter (· < i₂) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases hj with rfl | hj1
      · exact h12
      · exact hj1.trans h12
    have hsum := Finset.sum_le_sum_of_subset hsub (f := u)
    rwa [Finset.sum_insert (by simp), add_comm] at hsum
  let coordSet : Fin h → Set (Fin k) :=
    fun i ↦ {m : Fin k | off i ≤ m.val ∧ m.val < off i + u i}
  have hdisj_set : ∀ {i₁ i₂ : Fin h}, i₁ ≠ i₂ → Disjoint (coordSet i₁) (coordSet i₂) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    rintro m ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hoff_disj hlt; omega
    · have := hoff_disj hlt; omega
  let S : Fin h → Submodule F (Fin k → F) := fun i ↦
    Submodule.pi Set.univ fun m ↦ if m ∈ coordSet i then (⊤ : Submodule F F) else ⊥
  refine ⟨S, ?_, fun i ↦ ?_⟩
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hvsum i hi
    ext m
    by_cases hm : m ∈ coordSet i
    · have hother : ∀ j ∈ s, j ≠ i → v j m = 0 := fun j hj hji ↦ by
        have hm' : m ∉ coordSet j := Set.disjoint_left.mp (hdisj_set hji.symm) hm
        have hmem := Submodule.mem_pi.mp (hv j hj) m (Set.mem_univ m)
        simpa [hm'] using hmem
      have htot := congrFun hvsum m
      rw [Finset.sum_apply, Pi.zero_apply, ← Finset.add_sum_erase _ _ hi] at htot
      have hzero : ∑ j ∈ s.erase i, v j m = 0 :=
        Finset.sum_eq_zero fun j hj ↦
          hother j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
      rw [hzero, add_zero] at htot
      exact htot
    · have hmem := Submodule.mem_pi.mp (hv i hi) m (Set.mem_univ m)
      simpa [hm] using hmem
  · let e : (Fin (u i) → F) ≃ₗ[F] ↥(S i) :=
      { toFun := fun x ↦ ⟨fun m ↦ if hm : m ∈ coordSet i then
            x ⟨m.val - off i, by have := hm.1; have := hm.2; omega⟩ else 0,
          Submodule.mem_pi.mpr fun m _ ↦ by
            by_cases hm : m ∈ coordSet i <;> simp [hm]⟩
        invFun := fun y t ↦ y.val ⟨off i + t.val, by have := hoff_add i; have := t.isLt; omega⟩
        map_add' := fun x y ↦ Subtype.ext <| funext fun m ↦ by
          by_cases hm : m ∈ coordSet i <;> simp [hm]
        map_smul' := fun c x ↦ Subtype.ext <| funext fun m ↦ by
          by_cases hm : m ∈ coordSet i <;> simp [hm]
        left_inv := fun x ↦ funext fun t ↦ by
          have hm : (⟨off i + t.val, by have := hoff_add i; have := t.isLt; omega⟩ : Fin k) ∈
              coordSet i := by
            simp [coordSet, t.isLt]
          simp [hm]
        right_inv := fun y ↦ Subtype.ext <| funext fun m ↦ by
          by_cases hm : m ∈ coordSet i
          · simp only [hm, ↓reduceDIte]
            exact congrArg y.val (Fin.ext (Nat.add_sub_of_le hm.1))
          · simp only [hm, ↓reduceDIte]
            have hmem := Submodule.mem_pi.mp y.property m (Set.mem_univ m)
            simp only [hm, ↓reduceIte, Submodule.mem_bot] at hmem
            exact hmem.symm }
    rw [← LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

/-- Realization of `h ≤ qarySimplexLength q k` pairwise disjoint `1`-dimensional lines in
`Fin k → F`. -/
theorem exists_pairwise_disjoint_lines {F : Type*} [Field F] [Fintype F] {k h : ℕ}
    (hh : h ≤ qarySimplexLength (Fintype.card F) k) :
    ∃ S : Fin h → Submodule F (Fin k → F),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧ ∀ i : Fin h, Module.finrank F (S i) = 1 := by
  classical
  let _ : Fintype (Projectivization F (Fin k → F)) := Fintype.ofFinite _
  have hcard : Fintype.card (Projectivization F (Fin k → F)) =
      qarySimplexLength (Fintype.card F) k := by
    rw [qarySimplexLength_def, Fintype.card_eq_nat_card,
      Projectivization.card_of_finrank F (Fin k → F) (@Module.finrank_fin_fun F _ _ k)]
    simp [Nat.card_eq_fintype_card]
  let e : Projectivization F (Fin k → F) ≃ Fin (qarySimplexLength (Fintype.card F) k) :=
    Fintype.equivFinOfCardEq hcard
  let f : Fin h → Projectivization F (Fin k → F) := fun i ↦ e.symm (Fin.castLE hh i)
  have hf_inj : Function.Injective f := e.symm.injective.comp (Fin.castLE_injective hh)
  refine ⟨fun i ↦ (f i).submodule, fun i j hij ↦ ?_, fun i ↦ (f i).finrank_submodule⟩
  dsimp only
  rw [disjoint_iff]
  by_contra hbot
  have hpos : 0 < Module.finrank F ↥((f i).submodule ⊓ (f j).submodule) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hbot)
  have hle1 : Module.finrank F ↥((f i).submodule ⊓ (f j).submodule) ≤ 1 := by
    rw [← (f i).finrank_submodule]; exact Submodule.finrank_mono inf_le_left
  have hle2 : Module.finrank F ↥((f i).submodule ⊓ (f j).submodule) ≤ 1 := by
    rw [← (f j).finrank_submodule]; exact Submodule.finrank_mono inf_le_right
  have heq1 : (f i).submodule ⊓ (f j).submodule = (f i).submodule :=
    Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [(f i).finrank_submodule]; omega)
  have heq2 : (f i).submodule ⊓ (f j).submodule = (f j).submodule :=
    Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [(f j).finrank_submodule]; omega)
  exact hij (hf_inj (Projectivization.submodule_injective (heq1.symm.trans heq2)))

/-- Constructive triple of pairwise disjoint subspaces of dimensions `1, 2, m` inside
`Fin (m + 2) → F` for any `1 ≤ m`. -/
theorem exists_three_subspaces_disjoint_one_two {F : Type*} [Field F] {m : ℕ} (hm : 1 ≤ m) :
    ∃ S : Fin 3 → Submodule F (Fin (m + 2) → F),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
        Module.finrank F (S 0) = 1 ∧ Module.finrank F (S 1) = 2 ∧
        Module.finrank F (S 2) = m := by
  let S0 : Submodule F (Fin (m + 2) → F) := Submodule.span F {fun _ ↦ (1 : F)}
  let S1 : Submodule F (Fin (m + 2) → F) :=
    Submodule.pi Set.univ fun t ↦ if t.val < 2 then (⊤ : Submodule F F) else ⊥
  let S2 : Submodule F (Fin (m + 2) → F) :=
    Submodule.pi Set.univ fun t ↦ if 2 ≤ t.val then (⊤ : Submodule F F) else ⊥
  let S : Fin 3 → Submodule F (Fin (m + 2) → F) := ![S0, S1, S2]
  have h12 : Disjoint S1 S2 := by
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    ext t
    by_cases ht : t.val < 2
    · have hmem := Submodule.mem_pi.mp hx2 t (Set.mem_univ t)
      simp only [show ¬ 2 ≤ t.val by omega, ↓reduceIte, Submodule.mem_bot] at hmem
      exact hmem
    · have hmem := Submodule.mem_pi.mp hx1 t (Set.mem_univ t)
      simp only [ht, ↓reduceIte, Submodule.mem_bot] at hmem
      exact hmem
  have h01 : Disjoint S0 S1 := by
    rw [Submodule.disjoint_def]
    rintro x hx0 hx1
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx0
    have hmem := Submodule.mem_pi.mp hx1 ⟨2, by omega⟩ (Set.mem_univ _)
    simp only [show ¬ (2 : ℕ) < 2 by omega, ↓reduceIte, Submodule.mem_bot] at hmem
    have hc : c = 0 := by simpa using hmem
    subst hc; simp
  have h02 : Disjoint S0 S2 := by
    rw [Submodule.disjoint_def]
    rintro x hx0 hx2
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx0
    have hmem := Submodule.mem_pi.mp hx2 ⟨0, by omega⟩ (Set.mem_univ _)
    simp only [show ¬ (2 : ℕ) ≤ 0 by omega, ↓reduceIte, Submodule.mem_bot] at hmem
    have hc : c = 0 := by simpa using hmem
    subst hc; simp
  have hdim0 : Module.finrank F S0 = 1 :=
    finrank_span_singleton (fun h ↦ one_ne_zero (congrFun h ⟨0, by omega⟩))
  have hdim1 : Module.finrank F S1 = 2 := by
    let e : (Fin 2 → F) ≃ₗ[F] ↥S1 :=
      { toFun := fun x ↦ ⟨fun t ↦ if ht : t.val < 2 then x ⟨t.val, ht⟩ else 0,
          Submodule.mem_pi.mpr fun t _ ↦ by by_cases ht : t.val < 2 <;> simp [ht]⟩
        invFun := fun y t ↦ y.val ⟨t.val, by omega⟩
        map_add' := fun x y ↦ Subtype.ext <| funext fun t ↦ by
          by_cases ht : t.val < 2
          · simp only [ht, ↓reduceDIte, Pi.add_apply, Submodule.coe_add]
          · simp only [ht, ↓reduceDIte, Pi.add_apply, Submodule.coe_add, add_zero]
        map_smul' := fun c x ↦ Subtype.ext <| funext fun t ↦ by
          by_cases ht : t.val < 2
          · simp only [ht, ↓reduceDIte, Pi.smul_apply, SetLike.val_smul, RingHom.id_apply]
          · simp only [ht, ↓reduceDIte, Pi.smul_apply, SetLike.val_smul, RingHom.id_apply,
              smul_zero]
        left_inv := fun x ↦ funext fun t ↦ by simp [t.isLt]
        right_inv := fun y ↦ Subtype.ext <| funext fun t ↦ by
          by_cases ht : t.val < 2
          · simp only [ht, ↓reduceDIte]
          · simp only [ht, ↓reduceDIte]
            have hmem := Submodule.mem_pi.mp y.property t (Set.mem_univ t)
            simp only [ht, ↓reduceIte, Submodule.mem_bot] at hmem
            exact hmem.symm }
    rw [← LinearEquiv.finrank_eq e, Module.finrank_fin_fun]
  have hdim2 : Module.finrank F S2 = m := by
    let e : (Fin m → F) ≃ₗ[F] ↥S2 :=
      { toFun := fun x ↦ ⟨fun t ↦ if ht : 2 ≤ t.val then x ⟨t.val - 2, by omega⟩ else 0,
          Submodule.mem_pi.mpr fun t _ ↦ by by_cases ht : 2 ≤ t.val <;> simp [ht]⟩
        invFun := fun y t ↦ y.val ⟨t.val + 2, by have := t.isLt; omega⟩
        map_add' := fun x y ↦ Subtype.ext <| funext fun t ↦ by
          by_cases ht : 2 ≤ t.val <;> simp [ht]
        map_smul' := fun c x ↦ Subtype.ext <| funext fun t ↦ by
          by_cases ht : 2 ≤ t.val <;> simp [ht]
        left_inv := fun x ↦ funext fun t ↦ by simp
        right_inv := fun y ↦ Subtype.ext <| funext fun t ↦ by
          by_cases ht : 2 ≤ t.val
          · simp only [ht, ↓reduceDIte]
            exact congrArg y.val (Fin.ext (Nat.sub_add_cancel ht))
          · simp only [ht, ↓reduceDIte]
            have hmem := Submodule.mem_pi.mp y.property t (Set.mem_univ t)
            simp only [ht, ↓reduceIte, Submodule.mem_bot] at hmem
            exact hmem.symm }
    rw [← LinearEquiv.finrank_eq e, Module.finrank_fin_fun]
  refine ⟨S, ?_, hdim0, hdim1, hdim2⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact h01
    | exact h02
    | exact h12
    | exact h01.symm
    | exact h02.symm
    | exact h12.symm

/-- Existence of a subgroup `H : Subgroup Fˣ` of cardinality `e` for any divisor
`e ∣ Fintype.card F - 1`. -/
theorem exists_subgroup_units_card_eq {F : Type*} [Field F] [Fintype F] {e : ℕ}
    (hdvd : e ∣ Fintype.card F - 1) :
    ∃ H : Subgroup Fˣ, Nat.card H = e := by
  classical
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | hpos
    · rw [zero_dvd_iff] at hdvd; omega
    · exact hpos
  obtain ⟨r, hr⟩ := hdvd
  have hrpos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · rw [mul_zero] at hr; omega
    · exact hpos
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Fˣ)
  have hord : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_zpowers_eq_top hg, Nat.card_eq_fintype_card, Fintype.card_units]
  refine ⟨Subgroup.zpowers (g ^ r), ?_⟩
  rw [Nat.card_zpowers, orderOf_pow, hord, hr, Nat.gcd_mul_left_left,
    Nat.mul_div_cancel _ hrpos]

end ProjectiveAndRealizations

/-! ### Griesmer defect and puncturing parameter helpers -/

section DefectAndPuncture

/-- Griesmer defect `n - g_q(k, d)`. -/
def griesmerDefect (q k d n : ℕ) : ℕ := n - griesmerBound q k d

theorem griesmerDefect_def (q k d n : ℕ) :
    griesmerDefect q k d n = n - griesmerBound q k d := rfl

@[simp, grind =]
theorem griesmerDefect_zero_right (q k n : ℕ) :
    griesmerDefect q k 0 n = n := by
  simp [griesmerDefect_def]

@[simp, grind =]
theorem griesmerDefect_self (q k d : ℕ) :
    griesmerDefect q k d (griesmerBound q k d) = 0 := by
  simp [griesmerDefect_def]

/-- If `n < g_q(k, d)` and `1 ≤ k`, no linear `[n, k, ≥ d]_q` code exists. -/
theorem not_hasLinearCodeParams_of_lt_griesmerBound {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n k d : ℕ} (hk : 1 ≤ k) (h : n < griesmerBound (Fintype.card F) k d) :
    ¬ HasLinearCodeParams F n k d := by
  intro hparams
  have hle := (griesmerBound_le_minLinearCodeLength (F := F) hk).trans
    (minLinearCodeLength_le_of_exists hparams)
  omega

/-- **Upper bound on optimal distance via Griesmer defect**: if an `[n, k, d]_q` code has
`griesmerBound q k d ≤ n` (`n = g_q(k, d) + g`), then any `[n, k, d']_q` code has `d' ≤ d + g`
whenever `1 ≤ k`. -/
theorem le_add_griesmerDefect_of_hasLinearCodeParams {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n k d d' : ℕ} (hk : 1 ≤ k)
    (hge : griesmerBound (Fintype.card F) k d ≤ n)
    (h : HasLinearCodeParams F n k d') :
    d' ≤ d + griesmerDefect (Fintype.card F) k d n := by
  by_contra hlt
  push Not at hlt
  have hgr_C : griesmerBound (Fintype.card F) k d' ≤ n :=
    (griesmerBound_le_minLinearCodeLength (F := F) hk).trans
      (minLinearCodeLength_le_of_exists h)
  let t := griesmerDefect (Fintype.card F) k d n + 1
  have hstep : griesmerBound (Fintype.card F) k d + t ≤
      griesmerBound (Fintype.card F) k (d + t) := by
    have hrec : ∀ s : ℕ,
        griesmerBound (Fintype.card F) k d + s ≤ griesmerBound (Fintype.card F) k (d + s) := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        have hlt_s : griesmerBound (Fintype.card F) k (d + s) + 1 ≤
            griesmerBound (Fintype.card F) k (d + (s + 1)) := by
          rw [griesmerBound_def, griesmerBound_def]
          have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr hk
          rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0, add_right_comm]
          refine Nat.add_le_add ?_ (Finset.sum_le_sum fun j _ ↦ Nat.div_le_div_right (by omega))
          simp
        omega
    exact hrec t
  have hdt : n + 1 ≤ griesmerBound (Fintype.card F) k (d + t) := by
    have ht_eq : t = n - griesmerBound (Fintype.card F) k d + 1 := by
      dsimp [t]; rw [griesmerDefect_def]
    omega
  have hmono : griesmerBound (Fintype.card F) k (d + t) ≤ griesmerBound (Fintype.card F) k d' :=
    griesmerBound_mono_right (by dsimp [t]; rw [griesmerDefect_def] at hlt ⊢; omega) _ _
  omega

/-- Divisibility ceiling-jump bound: if `2 ≤ q`, `m ≤ k`, and `q ^ (m - 1) ∣ d`, then
`g_q(k, d) + m ≤ g_q(k, d + 1)`. -/
theorem griesmerBound_add_one_ge_of_pow_dvd {q : ℕ} (hq : 2 ≤ q) {k m d : ℕ} (hm : m ≤ k)
    (hdvd : q ^ (m - 1) ∣ d) :
    griesmerBound q k d + m ≤ griesmerBound q k (d + 1) := by
  have hq0 : 0 < q := by omega
  have hterm_ge : ∀ i ∈ Finset.range k,
      (d + q ^ i - 1) / q ^ i + (if i < m then 1 else 0) ≤ (d + 1 + q ^ i - 1) / q ^ i := by
    intro i hi
    have hpi : 0 < q ^ i := Nat.pow_pos hq0
    split_ifs with him
    · have hi_le : i ≤ m - 1 := by omega
      have hdvd_i : q ^ i ∣ d := (pow_dvd_pow q hi_le).trans hdvd
      rcases hdvd_i with ⟨c, rfl⟩
      have hlhs : (q ^ i * c + q ^ i - 1) / q ^ i = c := by
        rw [show q ^ i * c + q ^ i - 1 = (q ^ i - 1) + q ^ i * c by omega,
          Nat.add_mul_div_left _ _ hpi, Nat.div_eq_of_lt (Nat.sub_lt hpi one_pos), zero_add]
      have hrhs : (q ^ i * c + 1 + q ^ i - 1) / q ^ i = c + 1 := by
        rw [show q ^ i * c + 1 + q ^ i - 1 = q ^ i * (c + 1) by rw [Nat.mul_add, mul_one]; omega,
          Nat.mul_div_right _ hpi]
      rw [hlhs, hrhs]
    · rw [add_zero]
      exact Nat.div_le_div_right (by omega)
  have hsum := Finset.sum_le_sum hterm_ge
  rw [Finset.sum_add_distrib, ← griesmerBound_def, ← griesmerBound_def] at hsum
  have hcnt : ∑ i ∈ Finset.range k, (if i < m then (1 : ℕ) else 0) = m := by
    rw [← Finset.sum_filter, show (Finset.range k).filter (· < m) = Finset.range m by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    simp
  rwa [hcnt] at hsum

/-- Multi-coordinate puncturing preserves dimension and lowers minimum distance by at most `r`
when retaining `s` with `sᶜ.ncard = r < d`. -/
theorem hasLinearCodeParams_puncture_of_lt {F : Type*} [Field F] [DecidableEq F]
    {n k d r : ℕ} (hrn : r ≤ n) (hrd : r < d) (hC : HasLinearCodeParams F n k d) :
    HasLinearCodeParams F (n - r) k (d - r) := by
  classical
  rw [hasLinearCodeParams_iff] at hC
  obtain ⟨C, hdim, hdist⟩ := hC
  let s : Set (Fin n) := {i : Fin n | r ≤ i.val}
  have hcard_s : Fintype.card ↥s = n - r := by
    have hbij : ↥s ≃ Fin (n - r) :=
      { toFun := fun i ↦ ⟨i.val.val - r, by
          have h1 : r ≤ i.val.val := i.property; have h2 := i.val.isLt; omega⟩
        invFun := fun j ↦ ⟨⟨r + j.val, by have := j.isLt; omega⟩, by simp [s]⟩
        left_inv := fun i ↦ Subtype.ext (Fin.ext (Nat.add_sub_of_le i.property))
        right_inv := fun j ↦ Fin.ext (by simp) }
    rw [Fintype.card_congr hbij, Fintype.card_fin]
  have hcard_compl : Fintype.card ↥sᶜ = r := by
    have htot := Fintype.card_compl_set s
    rw [Fintype.card_fin] at htot
    omega
  have hdim_punc : Module.finrank F (puncture C s) = k := by
    rw [finrank_puncture_eq C s, hdim]
    intro x hx hx0
    by_contra hxne
    have hwt_le : hammingNorm x ≤ r := by
      have hsub : Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0) ⊆
          Finset.univ.filter (fun i : Fin n ↦ i ∈ sᶜ) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff] at hi ⊢
        exact fun his ↦ hi (hx0 ⟨i, his⟩)
      calc hammingNorm x ≤ (Finset.univ.filter (fun i : Fin n ↦ i ∈ sᶜ)).card :=
            Finset.card_le_card hsub
        _ = Fintype.card ↥sᶜ := by simp [Fintype.card_subtype]
        _ = r := hcard_compl
    have := hdist x hx hxne
    omega
  have hdist_punc : ∀ y ∈ puncture C s, y ≠ 0 → d - r ≤ hammingNorm y := by
    intro y hy hy0
    by_cases hbot : puncture C s = ⊥
    · exfalso; exact hy0 (by rwa [hbot, Submodule.mem_bot] at hy)
    have hC_ne : C ≠ ⊥ := by
      intro hc
      apply hbot
      rw [hc, puncture_bot]
    have hd_min : d ≤ (C : Set (Fin n → F)).hammingMinDist := by
      rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm
        (fun h ↦ hC_ne (Submodule.toAddSubgroup_injective h))]
      exact fun c hc hc0 ↦ hdist c hc hc0
    have hp_min := hammingMinDist_le_hammingMinDist_puncture_add_card_compl C s
    rw [hcard_compl] at hp_min
    have hy_ge := Set.hammingMinDist_le_hammingNorm (puncture C s).zero_mem hy hy0
    omega
  exact hasLinearCodeParams_of_fintype hcard_s (puncture C s) hdim_punc hdist_punc

/-- Single-coordinate puncturing at a nonzero entry of a minimum-weight codeword gives an exact
`[n - 1, k, d - 1]` code when `1 ≤ k` and `2 ≤ d`. -/
theorem hasLinearCodeParams_punctureAt_sub_one_of_exists {F : Type*} [Field F] [DecidableEq F]
    {n k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) (C : LinearCode F (Fin n))
    (hdim : Module.finrank F C = k)
    (hmin : (C : Set (Fin n → F)).hammingMinDist = d) :
    ∃ D : LinearCode F (Fin (n - 1)),
      Module.finrank F D = k ∧ (D : Set (Fin (n - 1) → F)).hammingMinDist = d - 1 := by
  classical
  have hC_ne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  have hadd : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC_ne (Submodule.toAddSubgroup_injective h)
  obtain ⟨c, hc, hc0, hcw⟩ := Set.exists_hammingNorm_eq_hammingMinDist hadd
  have hcpos : 0 < hammingNorm c := hammingNorm_pos_iff.mpr hc0
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hcpos
  have hci : c i ≠ 0 := by simpa using hi
  have hcard : Fintype.card ↥({i}ᶜ : Set (Fin n)) = n - 1 := by
    rw [Fintype.card_compl_set, Fintype.card_fin, Set.card_singleton]
  let e : Fin (n - 1) ≃ ↥({i}ᶜ : Set (Fin n)) := (Fintype.equivFinOfCardEq hcard).symm
  let D := reindex (punctureAt C i) e
  have hd_min : 2 ≤ (C : Set (Fin n → F)).hammingMinDist := hmin ▸ hd
  have hdim_punc : Module.finrank F (punctureAt C i) = k := by
    rw [finrank_punctureAt_eq C i hd_min, hdim]
  have hdist_punc : (punctureAt C i : Set (↥({i}ᶜ : Set (Fin n)) → F)).hammingMinDist + 1 =
      (C : Set (Fin n → F)).hammingMinDist :=
    hammingMinDist_punctureAt_add_one_eq C i hd_min hc hcw hci
  refine ⟨D, by rw [finrank_reindex, hdim_punc], ?_⟩
  rw [hammingMinDist_reindex]
  omega

end DefectAndPuncture

end CodingTheory
