module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.RepresentationTheory.CharacterTable.Kernel
public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.Character.Twist

import TauCeti.RepresentationTheory.Induction.IndexTwo
import TauCeti.RepresentationTheory.Induction.Mackey.Dihedral

/-!
# Scalar-Action Centers, Extremal Character Norms, and Center Recovery

Let `k` be a commutative semiring, `G` a group, and `V` a left `k`-module carrying a `k`-linear
representation `ρ : Representation k G V`. While the representation kernel `ρ.ker` consists of
group elements acting as `1 : Module.End k V`, the **scalar-action center** `ρ.scalarCenter`
consists of all group elements acting by invertible homotheties `(u : k) • 1` (`u : kˣ`).

This module develops `Representation.scalarCenter` and its bundled `FDRep.scalarCenter`
counterpart, establishes its normality, invariance properties, field characterization, extracted
scalar character `Representation.scalarCenterHom`, and cyclic faithful quotient modulo `ρ.ker`,
proves the complex extremal character-norm criterion on elements of finite order, recovers the
group center `Subgroup.center G` and centralizer orders `Nat.card (Subgroup.centralizer {g})`
directly from the character table `TauCeti.characterTable`, and exhibits strict separation
witnesses on `DihedralGroup 4`.

## Main declarations

* `Representation.scalarCenter` and `FDRep.scalarCenter`: the normal subgroup of `G` consisting of
  group elements acting by unit scalar multiples of the identity operator.
* `Representation.ker_le_scalarCenter`, `Representation.commute_apply_of_mem_scalarCenter`,
  `Representation.commutatorElement_mem_ker_of_mem_scalarCenter`: containment of `ρ.ker`,
  commutation of scalar-central operators with all `ρ x`, and triviality of commutators modulo
  `ρ.ker`.
* `Representation.scalarCenter_eq_of_equiv`, `FDRep.scalarCenter_eq_of_iso`,
  `Representation.scalarCenter_charTwist`, `Representation.scalarCenter_ofLinearCharacter`,
  `Representation.scalarCenter_trivial`: invariance under linear equivalence and character twisting,
  and evaluation on one-dimensional and trivial representations.
* `Representation.mem_scalarCenter_iff_exists_smul`: over a field `k`, `g ∈ ρ.scalarCenter` holds
  if and only if `ρ g = c • 1` for some arbitrary scalar `c : k`.
* `Representation.scalarCenterHom` and `Representation.scalarCenterQuotientHom`: when `V` is
  nontrivial over a field `k`, the homomorphism `ρ.scalarCenter →* kˣ` extracting the unique unit
  scalar of `ρ g`, its kernel identification `ρ.ker.comap ρ.scalarCenter.subtype`, its injective
  quotient homomorphism into `kˣ`, cyclicity `Representation.isCyclic_scalarCenter_quotient` for
  finite `G`, and trace character formula `Representation.char_apply_of_mem_scalarCenter`.
* `Representation.mem_scalarCenter_iff_norm_char_eq_finrank`,
  `Representation.mem_scalarCenter_iff_norm_char_eq_norm_char_one`,
  `FDRep.mem_scalarCenter_iff_norm_char_eq`, `FDRep.coe_scalarCenter`,
  `FDRep.scalarCenter_eq_scalarCenter_of_char_eq`, and `FDRep.coe_iInf_scalarCenter`: complex
  character-norm criteria for `Z(ρ)` on elements of finite order and torsion groups.
* `Representation.center_le_scalarCenter`, `TauCeti.iInf_ker_irreducibleRepresentation`, and
  `TauCeti.iInf_scalarCenter_irreducibleRepresentation`: Schur inclusion `Z(G) ≤ Z(ρ)` for
  finite-dimensional irreducible representations over algebraically closed fields, common-kernel
  faithfulness of the enumerated irreducible representations via Wedderburn blocks, and exact
  recovery `⨅ i, (irreducibleRepresentation k i).scalarCenter = Subgroup.center G`.
* `TauCeti.mem_center_iff_forall_norm_irreducibleCharacter_eq`,
  `TauCeti.mem_center_iff_forall_norm_characterTable_eq`,
  `TauCeti.sum_characterTable_mul_conj_mk_self_eq_card_centralizer`,
  `TauCeti.sum_norm_sq_irreducibleCharacter_eq_card_centralizer`, and
  `TauCeti.mem_center_iff_sum_norm_sq_irreducibleCharacter_eq_card`: complex character-table
  criteria for `Z(G)` and column-orthogonality formulas for `|C_G(g)|`.
* `TauCeti.exists_irreducibleRepresentation_dihedralGroupFour_ker_lt_scalarCenter` and
  `TauCeti.center_lt_scalarCenter_trivial_dihedralGroupFour`: concrete strict-inclusion witnesses
  `ker(ρ) < Z(ρ)` and `Z(G) < Z(ρ_χ)` on `DihedralGroup 4`.
-/

public section

open Module

universe u v w

/-! ### Definition and Basic Properties of the Scalar-Action Center -/

namespace Representation

section CommSemiring

variable {k : Type u} {G : Type v} {V : Type w} [CommSemiring k] [Group G] [AddCommMonoid V]
  [Module k V]

/-- The **scalar-action center** (or character center) `Z(ρ)` of a representation
`ρ : Representation k G V`: the subgroup of group elements acting on `V` via multiplication by a
unit scalar in `kˣ`. -/
def scalarCenter (ρ : Representation k G V) : Subgroup G where
  carrier := {g : G | ∃ u : kˣ, ρ g = (u : k) • (1 : Module.End k V)}
  mul_mem' := by
    rintro g₁ g₂ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
    refine ⟨u₁ * u₂, ?_⟩
    ext v
    simp only [map_mul, mul_apply_eq_comp, hu₁, hu₂, LinearMap.smul_apply, one_apply_eq_self,
      map_smul, smul_smul, Units.val_mul, mul_comm]
  one_mem' := ⟨1, by simp⟩
  inv_mem' := by
    rintro g ⟨u, hu⟩
    refine ⟨u⁻¹, ?_⟩
    ext v
    have hv : (u : k) • (ρ g⁻¹ v) = v := by
      have h1 := DFunLike.congr_fun hu (ρ g⁻¹ v)
      simpa using h1.symm
    have hv' := congrArg ((↑u⁻¹ : k) • ·) hv
    rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at hv'

/-- Defining carrier characterization of `Representation.scalarCenter`. -/
theorem scalarCenter_def (ρ : Representation k G V) :
    (ρ.scalarCenter : Set G) = {g : G | ∃ u : kˣ, ρ g = (u : k) • (1 : Module.End k V)} := by
  rw [scalarCenter]
  rfl

/-- An element `g : G` belongs to `ρ.scalarCenter` if and only if `ρ g` acts as multiplication by
some unit scalar `u : kˣ`. -/
@[simp, grind =]
theorem mem_scalarCenter_iff {ρ : Representation k G V} {g : G} :
    g ∈ ρ.scalarCenter ↔ ∃ u : kˣ, ρ g = (u : k) • (1 : Module.End k V) := by
  rw [← SetLike.mem_coe, scalarCenter_def]
  rfl

/-- The scalar-action center `ρ.scalarCenter` is a normal subgroup of `G`. -/
instance instNormalScalarCenter (ρ : Representation k G V) : ρ.scalarCenter.Normal := by
  refine ⟨fun g hg x ↦ ?_⟩
  obtain ⟨u, hu⟩ := hg
  refine ⟨u, ?_⟩
  ext v
  simp only [map_mul, mul_apply_eq_comp, hu, LinearMap.smul_apply, one_apply_eq_self, map_smul,
    Representation.self_inv_apply]

/-- The kernel `ρ.ker` is contained in the scalar-action center `ρ.scalarCenter`. -/
theorem ker_le_scalarCenter (ρ : Representation k G V) : ρ.ker ≤ ρ.scalarCenter :=
  fun _ hg ↦ ⟨1, by rw [MonoidHom.mem_ker.mp hg, Units.val_one, one_smul]⟩

/-- Every element in `ρ.scalarCenter` acts by an operator commuting with `ρ x` for all `x : G`. -/
theorem commute_apply_of_mem_scalarCenter {ρ : Representation k G V} {g : G}
    (hg : g ∈ ρ.scalarCenter) (x : G) : Commute (ρ g) (ρ x) := by
  obtain ⟨u, hu⟩ := hg
  rw [Commute, SemiconjBy, hu]
  ext v
  simp

/-- If `g ∈ ρ.scalarCenter`, then for every `x : G` the group commutator `g * x * g⁻¹ * x⁻¹`
lies in `ρ.ker`. -/
theorem commutatorElement_mem_ker_of_mem_scalarCenter {ρ : Representation k G V} {g : G}
    (hg : g ∈ ρ.scalarCenter) (x : G) : g * x * g⁻¹ * x⁻¹ ∈ ρ.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul,
    (commute_apply_of_mem_scalarCenter hg x).eq, mul_assoc (ρ x), ← map_mul, mul_inv_cancel,
    map_one, mul_one, ← map_mul, mul_inv_cancel, map_one]

private theorem scalarCenter_le_of_equiv {W : Type*} [AddCommMonoid W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (e : ρ.Equiv σ) :
    ρ.scalarCenter ≤ σ.scalarCenter := by
  rintro g ⟨u, hu⟩
  refine ⟨u, ?_⟩
  rw [← e.conj_apply_self g, hu, map_smul, Module.End.one_eq_id, LinearEquiv.conj_id]
  rfl

/-- Linearly equivalent representations have identical scalar-action centers. -/
theorem scalarCenter_eq_of_equiv {W : Type*} [AddCommMonoid W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (e : ρ.Equiv σ) :
    ρ.scalarCenter = σ.scalarCenter :=
  le_antisymm (scalarCenter_le_of_equiv e) (scalarCenter_le_of_equiv e.symm)

/-- Twisting a representation by a linear character `χ : G →* kˣ` preserves its scalar-action
center. -/
@[simp]
theorem scalarCenter_charTwist (χ : G →* kˣ) (ρ : Representation k G V) :
    (charTwist χ ρ).scalarCenter = ρ.scalarCenter := by
  ext g
  simp only [mem_scalarCenter_iff, charTwist_apply]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨(χ g)⁻¹ * u, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨χ g * u, ?_⟩⟩
  · have h1 := congrArg (((↑(χ g)⁻¹ : k)) • ·) hu
    rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul,
      smul_smul, ← Units.val_mul] at h1
  · rw [hu, smul_smul, Units.val_mul]

/-- The one-dimensional representation attached to a linear character `χ : G →* kˣ` has
scalar-action center equal to `⊤`. -/
@[simp]
theorem scalarCenter_ofLinearCharacter (χ : G →* kˣ) :
    (ofLinearCharacter χ).scalarCenter = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  refine ⟨χ g, ?_⟩
  apply LinearMap.ext
  intro x
  simp [smul_eq_mul]

/-- Any trivial representation has scalar-action center equal to `⊤`. -/
@[simp]
theorem scalarCenter_trivial : (trivial k G V).scalarCenter = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  refine ⟨1, ?_⟩
  ext v
  simp

end CommSemiring

end Representation

namespace FDRep

section CommRing

variable {k : Type u} {G : Type v} [CommRing k] [Group G]

/-- The **scalar-action center** `Z(W)` of a bundled finite-dimensional representation
`W : FDRep k G`, defined as the scalar-action center `Representation.scalarCenter W.ρ` of its
underlying representation. -/
noncomputable def scalarCenter (W : FDRep k G) : Subgroup G :=
  Representation.scalarCenter W.ρ

/-- Defining equation of `FDRep.scalarCenter`. -/
theorem scalarCenter_def (W : FDRep k G) : W.scalarCenter = Representation.scalarCenter W.ρ := by
  rw [scalarCenter]

/-- An element `g : G` belongs to `W.scalarCenter` if and only if `W.ρ g` acts as multiplication by
some unit scalar `u : kˣ`. -/
@[simp, grind =]
theorem mem_scalarCenter_iff {W : FDRep k G} {g : G} :
    g ∈ W.scalarCenter ↔ ∃ u : kˣ, W.ρ g = (u : k) • (1 : Module.End k W) := by
  rw [scalarCenter_def, Representation.mem_scalarCenter_iff]

/-- The scalar-action center `W.scalarCenter` of `W : FDRep k G` is a normal subgroup of `G`. -/
instance instNormalScalarCenter (W : FDRep k G) : W.scalarCenter.Normal :=
  Representation.instNormalScalarCenter W.ρ

/-- The kernel `W.ρ.ker` is contained in `W.scalarCenter`. -/
theorem ker_le_scalarCenter (W : FDRep k G) : W.ρ.ker ≤ W.scalarCenter :=
  Representation.ker_le_scalarCenter W.ρ

/-- Isomorphic objects in `FDRep k G` have identical scalar-action centers. -/
theorem scalarCenter_eq_of_iso {W₁ W₂ : FDRep k G} (e : W₁ ≅ W₂) :
    W₁.scalarCenter = W₂.scalarCenter :=
  Representation.scalarCenter_eq_of_equiv (FDRep.isoToEquiv e)

end CommRing

end FDRep

/-! ### Field Characterization, Extracted Scalar Character, and Cyclic Quotient -/

namespace Representation

section Field

variable {k : Type u} {G : Type v} {V : Type w} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- Over a field `k`, an element `g : G` belongs to `ρ.scalarCenter` if and only if `ρ g` acts as
multiplication by some (not necessarily nonzero) scalar `c : k`. When `c = 0`, invertibility of
`ρ g` forces `V` to be subsingleton so `1 : kˣ` also witnesses scalar action. -/
theorem mem_scalarCenter_iff_exists_smul {ρ : Representation k G V} {g : G} :
    g ∈ ρ.scalarCenter ↔ ∃ c : k, ρ g = c • (1 : Module.End k V) := by
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, hu⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  by_cases hc0 : c = 0
  · subst hc0
    rw [zero_smul] at hc
    refine ⟨1, ?_⟩
    ext v
    have hv : v = 0 := by
      have h0 := DFunLike.congr_fun hc v
      have hinv := ρ.inv_self_apply g v
      rw [h0, LinearMap.zero_apply, map_zero] at hinv
      exact hinv.symm
    simp [hv]
  · exact ⟨Units.mk0 c hc0, hc⟩

section Nontrivial

variable [Nontrivial V]

/-- On a nontrivial vector space `V` over a field `k`, every `g ∈ ρ.scalarCenter` acts by a
unique unit scalar `u : kˣ`. -/
theorem existsUnique_units_smul_of_mem_scalarCenter (ρ : Representation k G V) {g : G}
    (hg : g ∈ ρ.scalarCenter) :
    ∃! u : kˣ, ρ g = (u : k) • (1 : Module.End k V) := by
  obtain ⟨u, hu⟩ := hg
  refine ⟨u, hu, fun u' (hu' : ρ g = (u' : k) • (1 : Module.End k V)) ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  apply Units.ext
  refine smul_left_injective k hv ?_
  have h1 := DFunLike.congr_fun (hu'.symm.trans hu) v
  simpa using h1

private noncomputable def scalarCenterUnit (ρ : Representation k G V) (g : ρ.scalarCenter) : kˣ :=
  (existsUnique_units_smul_of_mem_scalarCenter ρ g.property).choose

private theorem scalarCenterUnit_spec (ρ : Representation k G V) (g : ρ.scalarCenter) :
    ρ (g : G) = (scalarCenterUnit ρ g : k) • (1 : Module.End k V) :=
  (existsUnique_units_smul_of_mem_scalarCenter ρ g.property).choose_spec.1

/-- For a representation `ρ` on a nontrivial `k`-vector space `V`, `ρ.scalarCenterHom` is the
group homomorphism `ρ.scalarCenter →* kˣ` sending each `g ∈ ρ.scalarCenter` to the unique unit
scalar by which `ρ g` acts on `V`. -/
noncomputable def scalarCenterHom (ρ : Representation k G V) : ρ.scalarCenter →* kˣ where
  toFun := scalarCenterUnit ρ
  map_one' :=
    (existsUnique_units_smul_of_mem_scalarCenter ρ (one_mem ρ.scalarCenter)).unique
      (scalarCenterUnit_spec ρ 1) (by simp)
  map_mul' g₁ g₂ := by
    refine (existsUnique_units_smul_of_mem_scalarCenter ρ (mul_mem g₁.property g₂.property)).unique
      (scalarCenterUnit_spec ρ (g₁ * g₂)) ?_
    ext v
    rw [map_mul, mul_apply_eq_comp, scalarCenterUnit_spec ρ g₁, scalarCenterUnit_spec ρ g₂]
    simp [smul_smul, mul_comm]

/-- Defining specification of `Representation.scalarCenterHom`: every `g : ρ.scalarCenter` acts on
`V` by `(ρ.scalarCenterHom g : k) • 1`. -/
@[simp, grind =]
theorem apply_coe_eq_scalarCenterHom_smul (ρ : Representation k G V) (g : ρ.scalarCenter) :
    ρ (g : G) = (ρ.scalarCenterHom g : k) • (1 : Module.End k V) := by
  rw [scalarCenterHom]
  exact scalarCenterUnit_spec ρ g

/-- Uniqueness characterization of `Representation.scalarCenterHom`: if `ρ g = (u : k) • 1`, then
`ρ.scalarCenterHom ⟨g, hg⟩ = u`. -/
theorem scalarCenterHom_eq_of_smul (ρ : Representation k G V) {g : ρ.scalarCenter} {u : kˣ}
    (hu : ρ (g : G) = (u : k) • (1 : Module.End k V)) :
    ρ.scalarCenterHom g = u :=
  (existsUnique_units_smul_of_mem_scalarCenter ρ g.property).unique
    (apply_coe_eq_scalarCenterHom_smul ρ g) hu

/-- The kernel of `ρ.scalarCenterHom` is the pullback `ρ.ker.comap ρ.scalarCenter.subtype` of
`ρ.ker` to `ρ.scalarCenter`. -/
theorem ker_scalarCenterHom (ρ : Representation k G V) :
    ρ.scalarCenterHom.ker = ρ.ker.comap ρ.scalarCenter.subtype := by
  ext g
  simp only [MonoidHom.mem_ker, Subgroup.mem_comap, Subgroup.coe_subtype]
  refine ⟨fun hg ↦ ?_, fun hg ↦ scalarCenterHom_eq_of_smul ρ (by simp [hg])⟩
  rw [apply_coe_eq_scalarCenterHom_smul ρ g, hg, Units.val_one, one_smul]

/-- Membership in `ρ.scalarCenterHom.ker` holds if and only if `(g : G) ∈ ρ.ker`. -/
theorem mem_ker_scalarCenterHom_iff {ρ : Representation k G V} {g : ρ.scalarCenter} :
    g ∈ ρ.scalarCenterHom.ker ↔ (g : G) ∈ ρ.ker := by
  rw [ker_scalarCenterHom, Subgroup.mem_comap, Subgroup.coe_subtype]

/-- `ρ.scalarCenterHom g = 1` holds if and only if `ρ (g : G) = 1`. -/
@[simp, grind =]
theorem scalarCenterHom_eq_one_iff {ρ : Representation k G V} {g : ρ.scalarCenter} :
    ρ.scalarCenterHom g = 1 ↔ ρ (g : G) = 1 := by
  rw [← MonoidHom.mem_ker, mem_ker_scalarCenterHom_iff, MonoidHom.mem_ker]

/-- Normal subgroup instance on the restricted kernel `ρ.ker.comap ρ.scalarCenter.subtype`. -/
instance instNormalComapKerScalarCenter (ρ : Representation k G V) :
    (ρ.ker.comap ρ.scalarCenter.subtype).Normal :=
  Subgroup.Normal.comap inferInstance ρ.scalarCenter.subtype

/-- The injective group homomorphism `Z(ρ) / ker(ρ|_{Z(ρ)}) →* kˣ` induced by
`Representation.scalarCenterHom`. -/
noncomputable def scalarCenterQuotientHom (ρ : Representation k G V) :
    ρ.scalarCenter ⧸ (ρ.ker.comap ρ.scalarCenter.subtype) →* kˣ :=
  QuotientGroup.lift (ρ.ker.comap ρ.scalarCenter.subtype) ρ.scalarCenterHom
    fun _ hx ↦ by rwa [← ker_scalarCenterHom] at hx

/-- Evaluation of `Representation.scalarCenterQuotientHom` on a coset `QuotientGroup.mk g`.
Not `@[simp]` because `Subgroup.comap_subtype` rewrites the dependent quotient type
`ρ.scalarCenter ⧸ (ρ.ker.comap ρ.scalarCenter.subtype)` to `ρ.scalarCenter ⧸ ρ.ker.subgroupOf _`. -/
@[grind =]
theorem scalarCenterQuotientHom_mk (ρ : Representation k G V) (g : ρ.scalarCenter) :
    ρ.scalarCenterQuotientHom (QuotientGroup.mk g) = ρ.scalarCenterHom g := by
  rw [scalarCenterQuotientHom, QuotientGroup.lift_mk]

/-- The quotient homomorphism `Representation.scalarCenterQuotientHom` embeds
`Z(ρ) / ker(ρ|_{Z(ρ)})` injectively into `kˣ`. -/
theorem scalarCenterQuotientHom_injective (ρ : Representation k G V) :
    Function.Injective ρ.scalarCenterQuotientHom := by
  rw [injective_iff_map_eq_one]
  intro q hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [scalarCenterQuotientHom_mk] at hq
  have hg : g ∈ ρ.scalarCenterHom.ker := hq
  rw [ker_scalarCenterHom] at hg
  exact (QuotientGroup.eq_one_iff g).mpr hg

/-- When `G` is finite, the quotient `Z(ρ) / ker(ρ|_{Z(ρ)})` embeds as a finite subgroup of `kˣ`
over the field `k`, and is therefore cyclic. -/
theorem isCyclic_scalarCenter_quotient [Finite G] (ρ : Representation k G V) :
    IsCyclic (ρ.scalarCenter ⧸ (ρ.ker.comap ρ.scalarCenter.subtype)) :=
  isCyclic_of_injective_ringHom ((Units.coeHom k).comp ρ.scalarCenterQuotientHom)
    (Units.val_injective.comp (scalarCenterQuotientHom_injective ρ))

/-- On a finite-dimensional nontrivial representation `ρ`, the trace character at any
`g : ρ.scalarCenter` equals `(Module.finrank k V : k) * (ρ.scalarCenterHom g : k)`. -/
theorem char_apply_of_mem_scalarCenter [FiniteDimensional k V] (ρ : Representation k G V)
    (g : ρ.scalarCenter) :
    ρ.character (g : G) = (finrank k V : k) * (ρ.scalarCenterHom g : k) := by
  rw [Representation.character, apply_coe_eq_scalarCenterHom_smul, map_smul, LinearMap.trace_one,
    smul_eq_mul, mul_comm]

end Nontrivial

end Field

/-! ### Complex Character-Norm Criterion for the Scalar-Action Center -/

section Complex

variable {G : Type v} {V : Type w} [Group G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

/-- **Complex character-norm criterion for `Z(ρ)` at an element satisfying `g ^ n = 1` (`n ≠ 0`).**
An element `g : G` of finite order dividing `n` belongs to `ρ.scalarCenter` if and only if
`‖ρ.character g‖ = Module.finrank ℂ V`. -/
theorem mem_scalarCenter_iff_norm_char_eq_finrank_of_pow_eq_one (ρ : Representation ℂ G V)
    {g : G} {n : ℕ} (hn : n ≠ 0) (hg : g ^ n = 1) :
    g ∈ ρ.scalarCenter ↔ ‖ρ.character g‖ = (finrank ℂ V : ℝ) := by
  refine ⟨fun hmem ↦ ?_, fun hnorm ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hmem
    by_cases hV : Nontrivial V
    · obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have hun : (u : ℂ) ^ n = 1 := by
        refine smul_left_injective ℂ hv ?_
        have hpow : (ρ g ^ n) v = (((u : ℂ) • (1 : Module.End ℂ V)) ^ n) v :=
          congrArg (fun f : Module.End ℂ V ↦ (f ^ n) v) hu
        rw [← map_pow, hg, map_one, smul_pow, one_pow] at hpow
        simpa using hpow.symm
      have hu_norm : ‖(u : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hun hn
      rw [Representation.character, hu, map_smul, LinearMap.trace_one, smul_eq_mul, norm_mul,
        hu_norm, one_mul, Complex.norm_natCast]
    · rw [not_nontrivial_iff_subsingleton] at hV
      rw [finrank_zero_of_subsingleton, Nat.cast_zero, Representation.character,
        Subsingleton.elim (ρ g) 0, map_zero, norm_zero]
  · obtain ⟨μ, hμn, hρ⟩ := exists_apply_eq_smul_of_norm_char_eq_finrank ρ hn hg hnorm
    have hμ0 : μ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow hn] at hμn
      exact zero_ne_one hμn
    exact ⟨Units.mk0 μ hμ0, hρ⟩

/-- **Complex character-norm criterion for `Z(ρ)` at an element of finite order**:
`g ∈ ρ.scalarCenter ↔ ‖ρ.character g‖ = Module.finrank ℂ V`. -/
theorem mem_scalarCenter_iff_norm_char_eq_finrank (ρ : Representation ℂ G V) {g : G}
    (hg : IsOfFinOrder g) :
    g ∈ ρ.scalarCenter ↔ ‖ρ.character g‖ = (finrank ℂ V : ℝ) :=
  mem_scalarCenter_iff_norm_char_eq_finrank_of_pow_eq_one ρ hg.orderOf_pos.ne'
    (pow_orderOf_eq_one g)

/-- **Complex character-norm criterion for `Z(ρ)`** in degree-free form: for an element `g : G` of
finite order, `g ∈ ρ.scalarCenter ↔ ‖ρ.character g‖ = ‖ρ.character 1‖`. -/
theorem mem_scalarCenter_iff_norm_char_eq_norm_char_one (ρ : Representation ℂ G V) {g : G}
    (hg : IsOfFinOrder g) :
    g ∈ ρ.scalarCenter ↔ ‖ρ.character g‖ = ‖ρ.character 1‖ := by
  rw [char_one, Complex.norm_natCast]
  exact mem_scalarCenter_iff_norm_char_eq_finrank ρ hg

end Complex

end Representation

namespace FDRep

section Complex

variable {G : Type u} [Group G]

/-- An element `g` of finite order lies in `W.scalarCenter` for `W : FDRep ℂ G` if and only if
`‖W.character g‖ = ‖W.character 1‖`. -/
theorem mem_scalarCenter_iff_norm_char_eq (W : FDRep ℂ G) {g : G} (hg : IsOfFinOrder g) :
    g ∈ W.scalarCenter ↔ ‖W.character g‖ = ‖W.character 1‖ := by
  rw [scalarCenter_def, ← FDRep.character_ρ W g, ← FDRep.character_ρ W 1]
  exact Representation.mem_scalarCenter_iff_norm_char_eq_norm_char_one W.ρ hg

/-- On a torsion group `G`, the underlying set of `W.scalarCenter` is the locus where
`‖W.character g‖ = ‖W.character 1‖`. -/
theorem coe_scalarCenter (W : FDRep ℂ G) (hG : IsMulTorsion G) :
    (W.scalarCenter : Set G) = {g : G | ‖W.character g‖ = ‖W.character 1‖} :=
  Set.ext fun g ↦ mem_scalarCenter_iff_norm_char_eq W (hG g)

/-- Two finite-dimensional complex representations of a torsion group with equal characters have
equal scalar-action centers. -/
theorem scalarCenter_eq_scalarCenter_of_char_eq (hG : IsMulTorsion G) {W₁ W₂ : FDRep ℂ G}
    (h : W₁.character = W₂.character) : W₁.scalarCenter = W₂.scalarCenter :=
  SetLike.ext fun g ↦ by
    rw [mem_scalarCenter_iff_norm_char_eq W₁ (hG g),
      mem_scalarCenter_iff_norm_char_eq W₂ (hG g), h]

/-- For any indexed family `W : ι → FDRep ℂ G` of finite-dimensional complex representations of a
torsion group `G`, the intersection `⨅ i, (W i).scalarCenter` is cut out by the extremal
character-norm equations `∀ i, ‖(W i).character g‖ = ‖(W i).character 1‖`. -/
theorem coe_iInf_scalarCenter {ι : Type*} (W : ι → FDRep ℂ G) (hG : IsMulTorsion G) :
    ((⨅ i, (W i).scalarCenter : Subgroup G) : Set G) =
      {g : G | ∀ i, ‖(W i).character g‖ = ‖(W i).character 1‖} :=
  Set.ext fun g ↦ by
    rw [SetLike.mem_coe, Subgroup.mem_iInf]
    exact forall_congr' fun i ↦ mem_scalarCenter_iff_norm_char_eq (W i) (hG g)

end Complex

end FDRep

/-! ### Group Center Recovery and Centralizer Order Formula -/

namespace Representation

/-- **Schur inclusion `Z(G) ≤ Z(ρ)`**: for every finite-dimensional irreducible representation `ρ`
of a group `G` over an algebraically closed field `k`, the group center `Subgroup.center G` is
contained in `ρ.scalarCenter`. -/
theorem center_le_scalarCenter {k : Type u} {G : Type v} {V : Type w} [Field k] [IsAlgClosed k]
    [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) [ρ.IsIrreducible] :
    Subgroup.center G ≤ ρ.scalarCenter := by
  intro z hz
  obtain ⟨c, hc⟩ := IsIrreducible.exists_forall_apply_eq_smul (ρ := ρ) (ρ z) fun g v ↦ by
    rw [← mul_apply_eq_comp, ← map_mul, ← Subgroup.mem_center_iff.mp hz g, map_mul,
      mul_apply_eq_comp]
  exact mem_scalarCenter_iff_exists_smul.mpr ⟨c, LinearMap.ext hc⟩

end Representation

namespace TauCeti

section AlgClosed

variable (k : Type u) {G : Type v} [Field k] [IsAlgClosed k] [Group G] [Finite G]
  [Invertible (Nat.card G : k)]

/-- **Common-kernel faithfulness of the enumerated irreducible representations.** Over an
algebraically closed field `k` in which `|G|` is invertible, the intersection of the kernels of
`TauCeti.irreducibleRepresentation k i` across all rows `i` of the character table is trivial. -/
theorem iInf_ker_irreducibleRepresentation :
    (⨅ i : Fin (Nat.card (ConjClasses G)), (irreducibleRepresentation k i).ker) = ⊥ := by
  have : NeZero (Nat.card G : k) := ⟨Invertible.ne_zero _⟩
  obtain ⟨n, d, hd, ⟨e⟩⟩ := exists_algEquiv_pi_matrix k G
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  rw [Subgroup.mem_iInf] at hg
  have he : e (MonoidAlgebra.of k G g) = 1 := by
    funext a
    have : NeZero (d a) := hd a
    have : (blockRepresentation e a).IsIrreducible := isIrreducible_blockRepresentation e a
    obtain ⟨i, ⟨φ⟩⟩ := ClassFunction.exists_nonempty_equiv (irreducibleRepresentation k)
      (pairwise_isEmpty_equiv_irreducibleRepresentation k) (by simp) (blockRepresentation e a)
    have hker : g ∈ (blockRepresentation e a).ker := by
      rw [MonoidHom.mem_ker]
      have hgi : irreducibleRepresentation k i g = 1 := MonoidHom.mem_ker.mp (hg i)
      rw [← φ.symm.conj_apply_self g, hgi, Module.End.one_eq_id, LinearEquiv.conj_id]
      rfl
    have hlin : Matrix.toLinAlgEquiv' (e (MonoidAlgebra.of k G g) a) = 1 := by
      rw [← blockRepresentation_apply, MonoidHom.mem_ker.mp hker]
    exact Matrix.toLinAlgEquiv'.injective (hlin.trans (map_one _).symm)
  exact MonoidAlgebra.of_injective (e.injective (he.trans (map_one e).symm))

/-- **Recovery of the group center `Z(G)` from irreducible scalar-action centers.** Over an
algebraically closed field `k` in which `|G|` is invertible, intersecting the scalar-action centers
of `TauCeti.irreducibleRepresentation k i` across all rows `i` recovers `Subgroup.center G`. -/
theorem iInf_scalarCenter_irreducibleRepresentation :
    (⨅ i : Fin (Nat.card (ConjClasses G)), (irreducibleRepresentation k i).scalarCenter) =
      Subgroup.center G := by
  refine le_antisymm ?_ (le_iInf fun i ↦ (irreducibleRepresentation k i).center_le_scalarCenter)
  intro g hg
  rw [Subgroup.mem_iInf] at hg
  rw [Subgroup.mem_center_iff]
  intro x
  have hcomm_ker : g * x * g⁻¹ * x⁻¹ ∈
      ⨅ i : Fin (Nat.card (ConjClasses G)), (irreducibleRepresentation k i).ker := by
    rw [Subgroup.mem_iInf]
    exact fun i ↦ Representation.commutatorElement_mem_ker_of_mem_scalarCenter (hg i) x
  rw [iInf_ker_irreducibleRepresentation k, Subgroup.mem_bot] at hcomm_ker
  have hconj : g * x * g⁻¹ = x := mul_inv_eq_one.mp hcomm_ker
  exact (eq_mul_of_mul_inv_eq hconj).symm

end AlgClosed

section Complex

variable {G : Type v} [Group G] [Finite G]

/-- **Complex character-table criterion for the group center `Z(G)`.** An element `g : G` of a
finite group lies in `Subgroup.center G` if and only if every irreducible character attains its
degree in norm at `g`: `‖irreducibleCharacter ℂ i g‖ = characterDegree ℂ i`. -/
theorem mem_center_iff_forall_norm_irreducibleCharacter_eq {g : G} :
    g ∈ Subgroup.center G ↔
      ∀ i : Fin (Nat.card (ConjClasses G)),
        ‖irreducibleCharacter ℂ i g‖ = (characterDegree ℂ i : ℝ) := by
  rw [← iInf_scalarCenter_irreducibleRepresentation ℂ, Subgroup.mem_iInf]
  refine forall_congr' fun i ↦ ?_
  rw [(irreducibleRepresentation ℂ i).mem_scalarCenter_iff_norm_char_eq_finrank
    (isOfFinOrder_of_finite g), character_irreducibleRepresentation]
  simp

/-- Character-table matrix form of `TauCeti.mem_center_iff_forall_norm_irreducibleCharacter_eq`. -/
theorem mem_center_iff_forall_norm_characterTable_eq {g : G} :
    g ∈ Subgroup.center G ↔
      ∀ i : Fin (Nat.card (ConjClasses G)),
        ‖characterTable ℂ G i (ConjClasses.mk g)‖ = (characterDegree ℂ i : ℝ) := by
  simp only [characterTable_apply]
  exact mem_center_iff_forall_norm_irreducibleCharacter_eq

/-- **Hermitian column orthogonality at a single conjugacy class gives the centralizer order.**
For every `g : G` in a finite group, summing `characterTable ℂ G i [g] * conj (characterTable ...)`
across all rows `i` evaluates to `(Nat.card (Subgroup.centralizer {g}) : ℂ)`. -/
theorem sum_characterTable_mul_conj_mk_self_eq_card_centralizer (g : G) :
    ∑ i : Fin (Nat.card (ConjClasses G)),
        characterTable ℂ G i (ConjClasses.mk g) *
          (starRingEnd ℂ) (characterTable ℂ G i (ConjClasses.mk g)) =
      (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℂ) := by
  have hcol := sum_characterTable_mul_conj (G := G) (ConjClasses.mk g) (ConjClasses.mk g)
  rw [ite_eq_left rfl] at hcol
  have hmul : (Nat.card G : ℂ) =
      (Nat.card (ConjClasses.mk g).carrier : ℂ) *
        (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℂ) := by
    rw [ConjClasses.card_carrier_mk]
    exact_mod_cast (Subgroup.index_mul_card (Subgroup.centralizer ({g} : Set G))).symm
  have hne : (Nat.card (ConjClasses.mk g).carrier : ℂ) ≠ 0 :=
    ConjClasses.card_carrier_cast_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [hcol, hmul, mul_div_cancel_left₀ _ hne]

/-- **Centralizer order formula on the complex character table**: for every `g : G` in a finite
group, `∑ i, ‖irreducibleCharacter ℂ i g‖ ^ 2 = Nat.card (Subgroup.centralizer {g})`. -/
theorem sum_norm_sq_irreducibleCharacter_eq_card_centralizer (g : G) :
    ∑ i : Fin (Nat.card (ConjClasses G)), ‖irreducibleCharacter ℂ i g‖ ^ 2 =
      (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℝ) := by
  have hterm : ∀ i : Fin (Nat.card (ConjClasses G)),
      characterTable ℂ G i (ConjClasses.mk g) *
        (starRingEnd ℂ) (characterTable ℂ G i (ConjClasses.mk g)) =
      (‖irreducibleCharacter ℂ i g‖ : ℂ) ^ 2 := fun i ↦ by
    rw [characterTable_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  apply Complex.ofReal_injective
  push_cast
  rw [← Finset.sum_congr rfl fun i _ ↦ hterm i,
    sum_characterTable_mul_conj_mk_self_eq_card_centralizer]

/-- **Column-norm characterization of `Z(G)`**: an element `g` of a finite group `G` lies in
`Subgroup.center G` if and only if `∑ i, ‖irreducibleCharacter ℂ i g‖ ^ 2 = Nat.card G`. -/
theorem mem_center_iff_sum_norm_sq_irreducibleCharacter_eq_card {g : G} :
    g ∈ Subgroup.center G ↔
      ∑ i : Fin (Nat.card (ConjClasses G)), ‖irreducibleCharacter ℂ i g‖ ^ 2 =
        (Nat.card G : ℝ) := by
  rw [sum_norm_sq_irreducibleCharacter_eq_card_centralizer, Nat.cast_inj]
  refine ⟨fun hg ↦ ?_, fun hcard ↦ ?_⟩
  · have htop : Subgroup.centralizer ({g} : Set G) = ⊤ := by
      rw [Subgroup.eq_top_iff']
      intro x
      exact Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_center_iff.mp hg x)
    rw [htop, Subgroup.card_top]
  · have htop : Subgroup.centralizer ({g} : Set G) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ hcard
    rw [Subgroup.mem_center_iff]
    intro x
    exact Subgroup.mem_centralizer_singleton_iff.mp (htop.symm ▸ Subgroup.mem_top x)

end Complex

/-! ### Nontrivial Separation Witnesses on `DihedralGroup 4` -/

section DihedralSeparation

private theorem ker_indFDRep_dihedralGroupFourRotationChar_eq_bot :
    (indFDRep (FDRep.ofLinearCharacter dihedralGroupFourRotationChar)).ρ.ker = ⊥ := by
  let W := indFDRep (FDRep.ofLinearCharacter dihedralGroupFourRotationChar)
  rw [FDRep.ker_eq_bot_iff W fun g ↦ isOfFinOrder_of_finite g]
  intro g hg
  rw [FDRep.char_one, finrank_indFDRep_ofLinearCharacter_dihedralGroupFourRotationChar] at hg
  by_cases hrot : g ∈ dihedralRotations 4
  · obtain ⟨a, rfl⟩ := mem_dihedralRotations_iff.mp hrot
    have hval := character_indFDRep_ofLinearCharacter_eq_add_inv_of_mem_of_conj_eq_inv
      (index_dihedralRotations 4) (sr_notMem_dihedralRotations 0)
      (fun x hx ↦ conj_eq_inv_of_notMem_dihedralRotations (sr_notMem_dihedralRotations 0) hx)
      dihedralGroupFourRotationChar (r_mem_dihedralRotations a)
    rw [hval, Units.val_inv_eq_inv_val, coe_dihedralGroupFourRotationChar_r] at hg
    have ha : a.val < 4 := a.val_lt
    interval_cases hval_a : a.val
    · exact congrArg DihedralGroup.r (ZMod.val_injective 4 (hval_a.trans ZMod.val_zero.symm))
    · exfalso
      rw [pow_one, Complex.inv_I, add_neg_cancel] at hg
      norm_num at hg
    · exfalso
      rw [Complex.I_sq] at hg
      norm_num at hg
    · exfalso
      have hI3 : Complex.I ^ 3 = -Complex.I := by
        calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
          _ = -Complex.I := by rw [Complex.I_sq]; ring
      rw [hI3, inv_neg, Complex.inv_I, neg_neg, neg_add_cancel] at hg
      norm_num at hg
  · have h0 := character_indFDRep_eq_zero_of_notMem_of_index_two (index_dihedralRotations 4)
      (FDRep.ofLinearCharacter dihedralGroupFourRotationChar) hrot
    rw [h0] at hg
    norm_num at hg

/-- **Strict separation `ker(ρ_i) < Z(ρ_i)` on `DihedralGroup 4`**: the enumerated two-dimensional
irreducible complex representation `ρ_i` of `DihedralGroup 4` is faithful (`ker(ρ_i) = ⊥`) while
its scalar-action center contains the nontrivial central rotation `r 2`, hence
`ker(ρ_i) < Z(ρ_i)`. -/
theorem exists_irreducibleRepresentation_dihedralGroupFour_ker_lt_scalarCenter :
    ∃ i : Fin (Nat.card (ConjClasses (DihedralGroup 4))),
      characterDegree ℂ i = 2 ∧
      (irreducibleRepresentation ℂ i).ker = ⊥ ∧
      (irreducibleRepresentation ℂ i).ker < (irreducibleRepresentation ℂ i).scalarCenter := by
  let W := indFDRep (FDRep.ofLinearCharacter dihedralGroupFourRotationChar)
  have : CategoryTheory.Simple W := simple_indFDRep_ofLinearCharacter_dihedralGroupFourRotationChar
  obtain ⟨i, hi⟩ := exists_irreducibleCharacter_eq ℂ (FDRep.character_mem_irreducibleCharacters W)
  have hdeg : characterDegree ℂ i = 2 := by
    have h1 := congrFun hi 1
    rw [irreducibleCharacter_one, FDRep.char_one,
      finrank_indFDRep_ofLinearCharacter_dihedralGroupFourRotationChar] at h1
    exact_mod_cast h1
  have hker : (irreducibleRepresentation ℂ i).ker = ⊥ := by
    have hchar_eq : (FDRep.of (irreducibleRepresentation ℂ i)).character = W.character := by
      rw [FDRep.character_of, character_irreducibleRepresentation, hi]
    have heq := FDRep.ker_eq_ker_of_char_eq (fun g ↦ isOfFinOrder_of_finite g) hchar_eq
    exact heq.trans ker_indFDRep_dihedralGroupFourRotationChar_eq_bot
  refine ⟨i, hdeg, hker, ?_⟩
  rw [hker, bot_lt_iff_ne_bot, Subgroup.ne_bot_iff_exists_ne_one]
  have hr2_center : DihedralGroup.r (2 : ZMod 4) ∈ Subgroup.center (DihedralGroup 4) := by
    rw [DihedralGroup.center_eq_closure_of_even_ne_two (by decide) (by decide)]
    exact Subgroup.mem_zpowers (DihedralGroup.r 2)
  refine ⟨⟨DihedralGroup.r 2,
      (irreducibleRepresentation ℂ i).center_le_scalarCenter hr2_center⟩, ?_⟩
  intro hc
  have hr2 : DihedralGroup.r (2 : ZMod 4) = 1 := congrArg Subtype.val hc
  revert hr2
  decide

/-- **Strict separation `Z(D_4) < Z(ρ_χ)` for any linear character `χ` of `DihedralGroup 4`**:
every one-dimensional representation `Representation.ofLinearCharacter χ` has scalar-action center
`⊤`, strictly containing `Subgroup.center (DihedralGroup 4)`. -/
theorem center_lt_scalarCenter_ofLinearCharacter_dihedralGroupFour
    (χ : DihedralGroup 4 →* ℂˣ) :
    Subgroup.center (DihedralGroup 4) < (Representation.ofLinearCharacter χ).scalarCenter := by
  rw [Representation.scalarCenter_ofLinearCharacter, lt_top_iff_ne_top]
  intro htop
  have hsr : DihedralGroup.sr (0 : ZMod 4) ∈ Subgroup.center (DihedralGroup 4) :=
    htop ▸ Subgroup.mem_top _
  have hcomm := Subgroup.mem_center_iff.mp hsr (DihedralGroup.r 1)
  revert hcomm
  decide

/-- **Strict separation `Z(D_4) < Z(1)` for the trivial representation of `DihedralGroup 4`.** -/
theorem center_lt_scalarCenter_trivial_dihedralGroupFour :
    Subgroup.center (DihedralGroup 4) <
      (Representation.trivial ℂ (DihedralGroup 4) ℂ).scalarCenter := by
  rw [← Representation.ofLinearCharacter_one]
  exact center_lt_scalarCenter_ofLinearCharacter_dihedralGroupFour 1

end DihedralSeparation

end TauCeti
