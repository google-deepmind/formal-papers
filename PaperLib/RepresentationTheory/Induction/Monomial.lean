module

public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
public import TauCeti.RepresentationTheory.Induction.LinearCharacter
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Tactic.Group
public import TauCeti.GroupTheory.Index.Basic
import TauCeti.RepresentationTheory.FiniteIndex
public import TauCeti.RepresentationTheory.Induction.Restriction
import TauCeti.RepresentationTheory.Induction.Transitivity

/-!
# Monomial Representations, Imprimitivity, Tower Transitivity, and Kernel Normal Cores

This module develops the foundational predicates of induced, imprimitive, primitive, and monomial
finite-dimensional representations of groups over arbitrary fields, together with the $M$-group
predicate, universe-polymorphic tower transitivity of finite-dimensional subgroup induction, and
the exact normal core formula for kernels of induced representations.

## Main declarations

* `FDRep.IsInducedFrom`: predicate that `W : FDRep k G` is isomorphic to `TauCeti.indFDRep A` for
  some finite-index subgroup `H ≤ G` and `A : FDRep k H`.
* `FDRep.IsImprimitive` and `FDRep.IsPrimitiveRep`: imprimitivity (induction from a proper
  subgroup `H ≠ ⊤`) and primitivity (`Simple W ∧ ¬ W.IsImprimitive`) in `FDRep k G`.
* `FDRep.IsMonomial` and `FDRep.IsMGroup`: monomiality (induction of `FDRep.ofLinearCharacter χ`
  from a finite-index subgroup) and the $M$-group property that every simple `W : FDRep k G` is
  monomial.
* `FDRep.indFDRepSubgroupOfIso` and `FDRep.IsMonomial.indFDRep`: tower transitivity of
  `TauCeti.indFDRep` along `K ≤ H ≤ G` across arbitrary universes, and closure of induced and
  monomial representations under finite-index induction.
* `Representation.ker_ind_eq_normalCore_map_ker` and `FDRep.ker_indFDRep_eq_normalCore`:
  exact normal core formula $\ker(\mathrm{Ind}_H^G(\rho)) = \mathrm{Core}_G(\ker(\rho))$ for
  nontrivial representations without finiteness assumptions on `G` or `H`.
-/

public section

open CategoryTheory

universe u v w

/-! ### Kernel Normal Core Formula for Unbundled Induced Representations -/

namespace Representation

section KernelNormalCore

variable {k : Type u} {G : Type v} {V : Type w} [CommRing k] [Group G]
  [AddCommGroup V] [Module k V] (H : Subgroup G) (ρ : Representation k H V)

/-- Unconditional inclusion of the ambient normal core of `ker ρ` into the kernel of the induced
representation `ρ.ind H.subtype`, over any commutative ring and subgroup `H ≤ G`. -/
theorem normalCore_map_ker_le_ker_ind :
    (ρ.ker.map H.subtype).normalCore ≤ (ρ.ind H.subtype).ker := by
  intro g hg
  rw [MonoidHom.mem_ker]
  refine Representation.IndV.hom_ext H.subtype ρ fun x ↦ LinearMap.ext fun v ↦ ?_
  change (ρ.ind H.subtype) g (Representation.IndV.mk H.subtype ρ x v) =
    Representation.IndV.mk H.subtype ρ x v
  rw [Representation.ind_mk]
  have hconj : x * g⁻¹ * x⁻¹ ∈ (ρ.ker.map H.subtype).normalCore :=
    (Subgroup.normalCore_normal _).conj_mem g⁻¹ (inv_mem hg) x
  obtain ⟨s, hs, hs_eq⟩ := Subgroup.mem_map.mp
    (Subgroup.normalCore_le (ρ.ker.map H.subtype) hconj)
  have hmul : x * g⁻¹ = H.subtype s * x := by
    calc x * g⁻¹ = (x * g⁻¹ * x⁻¹) * x := by group
      _ = H.subtype s * x := by rw [hs_eq]
  rw [hmul, ← TauCeti.indV_mk_apply_inv H.subtype ρ s x v]
  have hsinv : ρ s⁻¹ = 1 := MonoidHom.mem_ker.mp (inv_mem hs)
  rw [hsinv, _root_.one_apply_eq_self]

/-- For a nontrivial carrier `V`, every element of the kernel of `ρ.ind H.subtype` lies in the
ambient normal core of `ker ρ`, with no finiteness assumption on `G` or `H`. -/
theorem ker_ind_le_normalCore_map_ker [Nontrivial V] :
    (ρ.ind H.subtype).ker ≤ (ρ.ker.map H.subtype).normalCore := by
  classical
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  refine Subgroup.normal_le_normalCore.mpr fun g hg ↦ ?_
  have hginv : g⁻¹ ∈ (ρ.ind H.subtype).ker := inv_mem hg
  have hmk : ∀ v : V,
      Representation.IndV.mk H.subtype ρ g v = Representation.IndV.mk H.subtype ρ 1 v := by
    intro v
    have hev := LinearMap.congr_fun (MonoidHom.mem_ker.mp hginv)
      (Representation.IndV.mk H.subtype ρ 1 v)
    simpa [Representation.ind_mk] using hev
  have hgH : g ∈ H := by
    by_contra hgH
    have hnotrel : ¬(QuotientGroup.rightRel H).r 1 g := by
      rw [QuotientGroup.rightRel_apply]
      simpa using hgH
    have heq := congrArg (fun z ↦ (Rep.indToCoind (Rep.of ρ) z).val 1) (hmk v₀)
    rw [congrFun (TauCeti.indToCoind_mk (A := Rep.of ρ) g v₀) 1,
      congrFun (TauCeti.indToCoind_mk (A := Rep.of ρ) 1 v₀) 1,
      Rep.indToCoindAux_of_not_rel (A := Rep.of ρ) g 1 v₀ hnotrel,
      Rep.indToCoindAux_self (A := Rep.of ρ) 1 v₀] at heq
    exact hv₀ heq.symm
  refine Subgroup.mem_map.mpr ⟨⟨g, hgH⟩, ?_, rfl⟩
  rw [← inv_mem_iff, MonoidHom.mem_ker]
  ext v
  apply Representation.IndV.mk_one_injective H.subtype_injective ρ
  rw [TauCeti.indV_mk_apply_inv H.subtype ρ ⟨g, hgH⟩ 1 v, Subgroup.coe_subtype, mul_one,
    _root_.one_apply_eq_self]
  exact hmk v

/-- Exact normal core formula for the kernel of an induced representation on a nontrivial module
over a commutative ring: `ker (Ind_H^G ρ) = Core_G (ker ρ)`. -/
@[simp, grind =]
theorem ker_ind_eq_normalCore_map_ker [Nontrivial V] :
    (ρ.ind H.subtype).ker = (ρ.ker.map H.subtype).normalCore :=
  le_antisymm (ker_ind_le_normalCore_map_ker H ρ) (normalCore_map_ker_le_ker_ind H ρ)

/-- For a nontrivial module `V`, the kernel of `ρ.ind H.subtype` is contained in `H`. -/
theorem ker_ind_le_subgroup [Nontrivial V] :
    (ρ.ind H.subtype).ker ≤ H := by
  rw [ker_ind_eq_normalCore_map_ker]
  exact (Subgroup.normalCore_le _).trans (Subgroup.map_subtype_le ρ.ker)

end KernelNormalCore

end Representation

/-! ### Induced, Imprimitive, Primitive, and Monomial Objects in `FDRep` -/

namespace FDRep

section CoindBridge

variable {k : Type u} {G : Type v} [Field k] [Group G]

/-- Equivariant linear equivalence between the small induced carrier `TauCeti.indFDRep A` and the
coinduced carrier `Representation.coind S.subtype A.ρ` for a finite-index subgroup `S ≤ G`. -/
noncomputable def indFDRepEquivCoind {S : Subgroup G} [S.FiniteIndex] (A : FDRep k S) :
    Representation.Equiv (TauCeti.indFDRep A).ρ
      (Representation.coind S.subtype ((forget₂ (FDRep k S) (Rep k S)).obj A).ρ) := by
  classical
  exact (TauCeti.indFDRepForgetEquiv A).trans
    (Representation.equivOfIso
      (Rep.indCoindIso.{0, u, v} ((forget₂ (FDRep k S) (Rep k S)).obj A)))

/-- Canonical isomorphism `W ≅ Ind_⊤^G (Res_⊤ W)` in `FDRep k G` witnessing that every
finite-dimensional representation is induced from the improper subgroup `⊤`. -/
noncomputable def indFDRepTopResIso (W : FDRep k G) :
    W ≅ TauCeti.indFDRep (Subgroup.resFDRep (⊤ : Subgroup G) W) := by
  let Wtop := Subgroup.resFDRep (⊤ : Subgroup G) W
  have eCoind := indFDRepEquivCoind Wtop
  let toCoind : W →ₗ[k]
      Representation.coindV (⊤ : Subgroup G).subtype ((forget₂ (FDRep k _) (Rep k _)).obj Wtop).ρ :=
    { toFun w := ⟨fun g ↦ W.ρ g w, fun s g ↦ by
        change W.ρ (s.val * g) w = W.ρ s.val (W.ρ g w)
        rw [map_mul, mul_apply_eq_comp]⟩
      map_add' w₁ w₂ := by ext g; exact map_add (W.ρ g) w₁ w₂
      map_smul' c w := by ext g; exact map_smul (W.ρ g) c w }
  let fromCoind :
      Representation.coindV (⊤ : Subgroup G).subtype ((forget₂ (FDRep k _) (Rep k _)).obj Wtop).ρ
        →ₗ[k] W :=
    { toFun f := f.val 1
      map_add' f₁ f₂ := rfl
      map_smul' c f := rfl }
  let linEquiv : W ≃ₗ[k]
      Representation.coindV (⊤ : Subgroup G).subtype
        ((forget₂ (FDRep k _) (Rep k _)).obj Wtop).ρ :=
    LinearEquiv.ofLinearMap toCoind fromCoind
      (by
        ext f g
        have hf := f.property ⟨g, Subgroup.mem_top g⟩ 1
        change f.val (g * 1) = W.ρ g (f.val 1) at hf
        rw [mul_one] at hf
        exact hf.symm)
      (by
        ext w
        change W.ρ 1 w = w
        rw [map_one, _root_.one_apply_eq_self])
  refine (linEquiv.trans eCoind.symm.toLinearEquiv).toFDRepIso fun g w ↦ ?_
  have hi : eCoind.symm.toLinearEquiv
      (Representation.coind (⊤ : Subgroup G).subtype
        ((forget₂ (FDRep k _) (Rep k _)).obj Wtop).ρ g (linEquiv w)) =
      (TauCeti.indFDRep Wtop).ρ g (eCoind.symm.toLinearEquiv (linEquiv w)) :=
    Representation.IntertwiningMap.isIntertwining _ _ eCoind.symm.toIntertwiningMap g (linEquiv w)
  change eCoind.symm.toLinearEquiv (linEquiv (W.ρ g w)) =
    (TauCeti.indFDRep Wtop).ρ g (eCoind.symm.toLinearEquiv (linEquiv w))
  rw [← hi]
  congr 1
  ext x
  change W.ρ x (W.ρ g w) = W.ρ (x * g) w
  rw [map_mul, mul_apply_eq_comp]

end CoindBridge

section Definitions

variable {k : Type u} {G : Type v} [Field k] [Group G]

/-- A finite-dimensional representation `W : FDRep k G` is *induced from* a subgroup `H ≤ G` if `H`
has finite index in `G` and `W` is isomorphic to `TauCeti.indFDRep A` for some `A : FDRep k H`. -/
@[expose]
def IsInducedFrom (H : Subgroup G) (W : FDRep k G) : Prop :=
  ∃ (hH : H.FiniteIndex) (A : FDRep k H), Nonempty (W ≅ @TauCeti.indFDRep k G _ _ H hH A)

/-- Definitional unfolding of `FDRep.IsInducedFrom`. -/
theorem isInducedFrom_def (H : Subgroup G) (W : FDRep k G) :
    W.IsInducedFrom H =
      ∃ (hH : H.FiniteIndex) (A : FDRep k H), Nonempty (W ≅ @TauCeti.indFDRep k G _ _ H hH A) :=
  rfl

/-- Characterization of `FDRep.IsInducedFrom`. -/
@[simp, grind =]
theorem isInducedFrom_iff (H : Subgroup G) (W : FDRep k G) :
    W.IsInducedFrom H ↔
      ∃ (hH : H.FiniteIndex) (A : FDRep k H), Nonempty (W ≅ @TauCeti.indFDRep k G _ _ H hH A) :=
  Iff.rfl

/-- `FDRep.IsInducedFrom` transfers across isomorphisms in `FDRep k G`. -/
theorem IsInducedFrom.of_iso {H : Subgroup G} {W W' : FDRep k G} (h : W.IsInducedFrom H)
    (e : W ≅ W') : W'.IsInducedFrom H := by
  rcases h with ⟨hH, A, ⟨i⟩⟩
  exact ⟨hH, A, ⟨e.symm ≪≫ i⟩⟩

/-- Isomorphic objects of `FDRep k G` are induced from the same subgroups. -/
theorem isInducedFrom_congr {H : Subgroup G} {W W' : FDRep k G} (e : W ≅ W') :
    W.IsInducedFrom H ↔ W'.IsInducedFrom H :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Every finite-dimensional representation `W : FDRep k G` is induced from `⊤ : Subgroup G`. -/
theorem isInducedFrom_top (W : FDRep k G) : W.IsInducedFrom ⊤ :=
  ⟨inferInstance, Subgroup.resFDRep ⊤ W, ⟨indFDRepTopResIso W⟩⟩

/-- If `W : FDRep k G` is induced from `H`, then `H.index` divides `Module.finrank k W`. -/
theorem IsInducedFrom.index_dvd_finrank {H : Subgroup G} {W : FDRep k G}
    (h : W.IsInducedFrom H) : H.index ∣ Module.finrank k W := by
  rcases h with ⟨hH, A, ⟨e⟩⟩
  refine ⟨Module.finrank k A, ?_⟩
  rw [(FDRep.isoToLinearEquiv e).finrank_eq]
  exact @TauCeti.finrank_indFDRep k G _ _ H hH A

/-- A finite-dimensional representation `W : FDRep k G` is *imprimitive* if it is induced from some
proper subgroup `H < G` (`H ≠ ⊤`). -/
@[expose]
def IsImprimitive (W : FDRep k G) : Prop :=
  ∃ H : Subgroup G, H ≠ ⊤ ∧ W.IsInducedFrom H

/-- Definitional unfolding of `FDRep.IsImprimitive`. -/
theorem isImprimitive_def (W : FDRep k G) :
    W.IsImprimitive = ∃ H : Subgroup G, H ≠ ⊤ ∧ W.IsInducedFrom H :=
  rfl

/-- Characterization of `FDRep.IsImprimitive`. -/
@[simp, grind =]
theorem isImprimitive_iff (W : FDRep k G) :
    W.IsImprimitive ↔ ∃ H : Subgroup G, H ≠ ⊤ ∧ W.IsInducedFrom H :=
  Iff.rfl

/-- `FDRep.IsImprimitive` transfers across isomorphisms in `FDRep k G`. -/
theorem IsImprimitive.of_iso {W W' : FDRep k G} (h : W.IsImprimitive) (e : W ≅ W') :
    W'.IsImprimitive := by
  rcases h with ⟨H, hHtop, hInd⟩
  exact ⟨H, hHtop, hInd.of_iso e⟩

/-- Isomorphic objects of `FDRep k G` have the same imprimitivity status. -/
theorem isImprimitive_congr {W W' : FDRep k G} (e : W ≅ W') :
    W.IsImprimitive ↔ W'.IsImprimitive :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- A finite-dimensional representation `W : FDRep k G` is *primitive* if it is simple
(irreducible) and not imprimitive. -/
@[expose]
def IsPrimitiveRep (W : FDRep k G) : Prop :=
  Simple W ∧ ¬ W.IsImprimitive

/-- Definitional unfolding of `FDRep.IsPrimitiveRep`. -/
theorem isPrimitiveRep_def (W : FDRep k G) :
    W.IsPrimitiveRep = (Simple W ∧ ¬ W.IsImprimitive) :=
  rfl

/-- Characterization of `FDRep.IsPrimitiveRep`. -/
@[simp, grind =]
theorem isPrimitiveRep_iff (W : FDRep k G) :
    W.IsPrimitiveRep ↔ Simple W ∧ ¬ W.IsImprimitive :=
  Iff.rfl

/-- A primitive representation is simple in `FDRep k G`. -/
theorem IsPrimitiveRep.simple {W : FDRep k G} (h : W.IsPrimitiveRep) : Simple W :=
  h.1

/-- A primitive representation is not imprimitive. -/
theorem IsPrimitiveRep.not_isImprimitive {W : FDRep k G} (h : W.IsPrimitiveRep) :
    ¬ W.IsImprimitive :=
  h.2

/-- `FDRep.IsPrimitiveRep` transfers across isomorphisms in `FDRep k G`. -/
theorem IsPrimitiveRep.of_iso {W W' : FDRep k G} (h : W.IsPrimitiveRep) (e : W ≅ W') :
    W'.IsPrimitiveRep := by
  have : Simple W := h.1
  exact ⟨Simple.of_iso e.symm, fun himp ↦ h.2 (himp.of_iso e.symm)⟩

/-- Isomorphic objects of `FDRep k G` have the same primitivity status. -/
theorem isPrimitiveRep_congr {W W' : FDRep k G} (e : W ≅ W') :
    W.IsPrimitiveRep ↔ W'.IsPrimitiveRep :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- A finite-dimensional representation `W : FDRep k G` is *monomial* if it is isomorphic to the
induction `TauCeti.indFDRep (FDRep.ofLinearCharacter χ)` of a linear character `χ : H →* kˣ` from
some finite-index subgroup `H ≤ G`. -/
@[expose]
def IsMonomial (W : FDRep k G) : Prop :=
  ∃ (H : Subgroup G) (hH : H.FiniteIndex) (χ : H →* kˣ),
    Nonempty (W ≅ @TauCeti.indFDRep k G _ _ H hH (FDRep.ofLinearCharacter χ))

/-- Definitional unfolding of `FDRep.IsMonomial`. -/
theorem isMonomial_def (W : FDRep k G) :
    W.IsMonomial =
      ∃ (H : Subgroup G) (hH : H.FiniteIndex) (χ : H →* kˣ),
        Nonempty (W ≅ @TauCeti.indFDRep k G _ _ H hH (FDRep.ofLinearCharacter χ)) :=
  rfl

/-- Characterization of `FDRep.IsMonomial`. -/
@[simp, grind =]
theorem isMonomial_iff (W : FDRep k G) :
    W.IsMonomial ↔
      ∃ (H : Subgroup G) (hH : H.FiniteIndex) (χ : H →* kˣ),
        Nonempty (W ≅ @TauCeti.indFDRep k G _ _ H hH (FDRep.ofLinearCharacter χ)) :=
  Iff.rfl

/-- `FDRep.IsMonomial` transfers across isomorphisms in `FDRep k G`. -/
theorem IsMonomial.of_iso {W W' : FDRep k G} (h : W.IsMonomial) (e : W ≅ W') : W'.IsMonomial := by
  rcases h with ⟨H, hH, χ, ⟨i⟩⟩
  exact ⟨H, hH, χ, ⟨e.symm ≪≫ i⟩⟩

/-- Isomorphic objects of `FDRep k G` have the same monomiality status. -/
theorem isMonomial_congr {W W' : FDRep k G} (e : W ≅ W') :
    W.IsMonomial ↔ W'.IsMonomial :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Every one-dimensional representation `FDRep.ofLinearCharacter χ` attached to a linear character
`χ : G →* kˣ` is monomial (induced from `⊤`). -/
theorem isMonomial_ofLinearCharacter (χ : G →* kˣ) :
    (FDRep.ofLinearCharacter (k := k) χ).IsMonomial := by
  have hres : Subgroup.resFDRep (⊤ : Subgroup G) (FDRep.ofLinearCharacter χ) =
      FDRep.ofLinearCharacter (χ.comp (⊤ : Subgroup G).subtype) :=
    FDRep.actionRes_obj_ofLinearCharacter (⊤ : Subgroup G).subtype χ
  obtain ⟨eRes⟩ := TauCeti.nonempty_iso_indFDRep (eqToIso hres)
  exact ⟨⊤, inferInstance, χ.comp (⊤ : Subgroup G).subtype,
    ⟨indFDRepTopResIso (FDRep.ofLinearCharacter χ) ≪≫ eRes⟩⟩

/-- Every monomial representation `W` is induced from a finite-index subgroup `H ≤ G` whose index
equals `Module.finrank k W`. -/
theorem IsMonomial.isInducedFrom_and_finrank_eq_index {W : FDRep k G} (h : W.IsMonomial) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ W.IsInducedFrom H ∧ Module.finrank k W = H.index := by
  rcases h with ⟨H, hH, χ, ⟨e⟩⟩
  refine ⟨H, hH, ⟨hH, FDRep.ofLinearCharacter χ, ⟨e⟩⟩, ?_⟩
  rw [(FDRep.isoToLinearEquiv e).finrank_eq]
  exact @TauCeti.finrank_indFDRep_ofLinearCharacter k G _ _ H hH χ

/-- Every monomial representation `W : FDRep k G` admits a finite-index subgroup `H ≤ G` with
`H.index = Module.finrank k W`. -/
theorem IsMonomial.exists_subgroup_index_eq_finrank {W : FDRep k G} (h : W.IsMonomial) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ H.index = Module.finrank k W := by
  obtain ⟨H, hH, -, hdim⟩ := h.isInducedFrom_and_finrank_eq_index
  exact ⟨H, hH, hdim.symm⟩

/-- Every monomial representation has strictly positive dimension. -/
theorem IsMonomial.finrank_pos {W : FDRep k G} (h : W.IsMonomial) :
    0 < Module.finrank k W := by
  obtain ⟨H, hH, hidx⟩ := h.exists_subgroup_index_eq_finrank
  rw [← hidx]
  exact Nat.pos_of_ne_zero hH.index_ne_zero

/-- Over an arbitrary field `k` (including modular characteristic dividing `Nat.card G`), the
dimension of any monomial representation of a group `G` divides `Nat.card G`. -/
theorem IsMonomial.finrank_dvd_card {W : FDRep k G} (h : W.IsMonomial) :
    Module.finrank k W ∣ Nat.card G := by
  obtain ⟨H, -, hidx⟩ := h.exists_subgroup_index_eq_finrank
  rw [← hidx]
  exact H.index_dvd_card

/-- Every monomial representation of dimension strictly greater than `1` is imprimitive. -/
theorem IsMonomial.isImprimitive_of_finrank_gt_one {W : FDRep k G} (h : W.IsMonomial)
    (hdim : 1 < Module.finrank k W) : W.IsImprimitive := by
  obtain ⟨H, -, hInd, hidx⟩ := h.isInducedFrom_and_finrank_eq_index
  refine ⟨H, fun htop ↦ ?_, hInd⟩
  rw [htop, Subgroup.index_top] at hidx
  omega

/-- Every representation that is both primitive and monomial is one-dimensional. -/
theorem IsPrimitiveRep.finrank_eq_one_of_isMonomial {W : FDRep k G} (hprim : W.IsPrimitiveRep)
    (hmon : W.IsMonomial) : Module.finrank k W = 1 := by
  have hpos := hmon.finrank_pos
  by_contra hne
  have hgt : 1 < Module.finrank k W := by omega
  exact hprim.not_isImprimitive (hmon.isImprimitive_of_finrank_gt_one hgt)

variable (k G) in
/-- A group `G` is an *$M$-group over `k`* if every simple finite-dimensional representation
`W : FDRep k G` is monomial. -/
@[expose]
def IsMGroup : Prop :=
  ∀ W : FDRep k G, Simple W → W.IsMonomial

variable (k G) in
/-- Definitional unfolding of `FDRep.IsMGroup`. -/
theorem isMGroup_def :
    IsMGroup k G = ∀ W : FDRep k G, Simple W → W.IsMonomial :=
  rfl

variable (k G) in
/-- Characterization of `FDRep.IsMGroup`. -/
@[simp, grind =]
theorem isMGroup_iff :
    IsMGroup k G ↔ ∀ W : FDRep k G, Simple W → W.IsMonomial :=
  Iff.rfl

/-- In an $M$-group over `k`, every simple `W : FDRep k G` is monomial. -/
theorem IsMGroup.isMonomial {W : FDRep k G} [Simple W] (hG : IsMGroup k G) : W.IsMonomial :=
  hG W ‹Simple W›

end Definitions

/-! ### Tower Transitivity of `indFDRep` and Monomial Induction Closure -/

section Transitivity

variable {k : Type u} {G : Type v} [Field k] [Group G]

private noncomputable def fdRepInclusion (L : Type v) [Group L] :
    FDRep k L ⥤ Rep.{max u v} k L :=
  (forget₂ (FGModuleCat k) (ModuleCat k) ⋙ ModuleCat.uliftFunctor.{v, u} k).mapAction L ⋙
    Rep.ActionToRep k L

private noncomputable def fdRepInclusionEquiv {L : Type v} [Group L] (A : FDRep k L) :
    ((fdRepInclusion L).obj A).ρ.Equiv ((forget₂ (FDRep k L) (Rep k L)).obj A).ρ :=
  .mk (ULift.moduleEquiv : ULift.{v} A ≃ₗ[k] A) fun g ↦ by ext x; rfl

private noncomputable def indFDRepInclusionIso {L : Type v} [Group L] {S : Subgroup L}
    [S.FiniteIndex] (A : FDRep k S) :
    Rep.ind S.subtype ((fdRepInclusion S).obj A) ≅
      (fdRepInclusion L).obj (TauCeti.indFDRep A) := by
  let e := fdRepInclusionEquiv A
  let f := Representation.Coinvariants.map _ _
    ((Representation.IntertwiningMap.id ((Representation.leftRegular k L).comp S.subtype)).tensor
      e.toIntertwiningMap)
  let g := Representation.Coinvariants.map _ _
    ((Representation.IntertwiningMap.id ((Representation.leftRegular k L).comp S.subtype)).tensor
      e.symm.toIntertwiningMap)
  have eInd : (((fdRepInclusion S).obj A).ρ.ind S.subtype).Equiv
      (((forget₂ (FDRep k S) (Rep k S)).obj A).ρ.ind S.subtype) :=
    .mk (LinearEquiv.ofLinearMap f g (by ext h x; simp [f, g]) (by ext h x; simp [f, g]))
      fun h ↦ by ext h' x; simp [f, Representation.ind]
  exact Rep.mkIso (eInd.trans
    ((TauCeti.indFDRepForgetEquiv A).symm.trans (fdRepInclusionEquiv (TauCeti.indFDRep A)).symm))

/-- Tower transitivity of finite-dimensional induction: for finite-index subgroups `K ≤ H ≤ G` and
`A : FDRep k K`, inducing `A` (restricted along `K.subgroupOf H ≃* K`) first from `K` to `H` and
then from `H` to `G` is isomorphic in `FDRep k G` to inducing `A` directly from `K` to `G`. -/
noncomputable def indFDRepSubgroupOfIso {K H : Subgroup G} [H.FiniteIndex] [K.FiniteIndex]
    (hKH : K ≤ H) (A : FDRep k K) :
    TauCeti.indFDRep (TauCeti.indFDRep
      ((Action.res (FGModuleCat k) (Subgroup.subgroupOfEquivOfLe hKH).toMonoidHom).obj A)) ≅
      TauCeti.indFDRep A := by
  let eSub := Subgroup.subgroupOfEquivOfLe hKH
  let AKH : FDRep k (K.subgroupOf H) := (Action.res (FGModuleCat k) eSub.toMonoidHom).obj A
  have heSub : eSub.toMonoidHom.comp eSub.symm.toMonoidHom = MonoidHom.id K :=
    MulEquiv.toMonoidHom_comp_toMonoidHom_symm eSub
  have hres : Rep.res eSub.symm.toMonoidHom ((fdRepInclusion (K.subgroupOf H)).obj AKH) =
      (fdRepInclusion K).obj A := by
    change ((Rep.resFunctor eSub.toMonoidHom ⋙ Rep.resFunctor eSub.symm.toMonoidHom).obj
      ((fdRepInclusion K).obj A)) = _
    rw [← MonoidHom.resFunctor_comp, heSub, MonoidHom.resFunctor_id]
    rfl
  let isoRep : (fdRepInclusion G).obj (TauCeti.indFDRep (TauCeti.indFDRep AKH)) ≅
      (fdRepInclusion G).obj (TauCeti.indFDRep A) :=
    (indFDRepInclusionIso (TauCeti.indFDRep AKH)).symm ≪≫
      (Rep.indFunctor k H.subtype).mapIso (indFDRepInclusionIso AKH).symm ≪≫
      (TauCeti.Rep.indFunctorSubgroupOfIso hKH).app ((fdRepInclusion (K.subgroupOf H)).obj AKH) ≪≫
      (Rep.indFunctor k K.subtype).mapIso (eqToIso hres) ≪≫
      indFDRepInclusionIso A
  let eqv : Representation.Equiv (TauCeti.indFDRep (TauCeti.indFDRep AKH)).ρ
      (TauCeti.indFDRep A).ρ :=
    (fdRepInclusionEquiv _).symm.trans ((Representation.equivOfIso isoRep).trans
      (fdRepInclusionEquiv _))
  exact eqv.toLinearEquiv.toFDRepIso fun g x ↦
    Representation.IntertwiningMap.isIntertwining _ _ eqv.toIntertwiningMap g x

/-- Subgroup-first formulation of tower transitivity of `TauCeti.indFDRep` assuming only
`[H.FiniteIndex]` and `[(K.subgroupOf H).FiniteIndex]`: inducing `A : FDRep k (K.subgroupOf H)` in
stages through `H` is isomorphic to inducing `A` directly from `K`. -/
noncomputable def indFDRepSubgroupOfIsoOfSubgroupOf {K H : Subgroup G} [H.FiniteIndex]
    [(K.subgroupOf H).FiniteIndex] (hKH : K ≤ H) (A : FDRep k (K.subgroupOf H)) :
    TauCeti.indFDRep (TauCeti.indFDRep A) ≅
      @TauCeti.indFDRep k G _ _ K (Subgroup.finiteIndex_of_finiteIndex_subgroupOf K H)
        ((Action.res (FGModuleCat k)
          (Subgroup.subgroupOfEquivOfLe hKH).symm.toMonoidHom).obj A) := by
  have : K.FiniteIndex := Subgroup.finiteIndex_of_finiteIndex_subgroupOf K H
  let eSub := Subgroup.subgroupOfEquivOfLe hKH
  let AK : FDRep k K := (Action.res (FGModuleCat k) eSub.symm.toMonoidHom).obj A
  have hcomp : eSub.symm.toMonoidHom.comp eSub.toMonoidHom = MonoidHom.id (K.subgroupOf H) :=
    MulEquiv.toMonoidHom_symm_comp_toMonoidHom eSub
  have hAK : (Action.res (FGModuleCat k) eSub.toMonoidHom).obj AK = A := by
    change ((Action.res (FGModuleCat k) eSub.symm.toMonoidHom ⋙
      Action.res (FGModuleCat k) eSub.toMonoidHom).obj A) = A
    rw [← MonoidHom.actionRes_comp, hcomp, MonoidHom.actionRes_id]
    rfl
  let isoInner : TauCeti.indFDRep A ≅
      TauCeti.indFDRep ((Action.res (FGModuleCat k) eSub.toMonoidHom).obj AK) :=
    (eqToIso (TauCeti.indFDRepFunctor_obj A)).symm ≪≫
      (TauCeti.indFDRepFunctor (k := k) (S := K.subgroupOf H)).mapIso (eqToIso hAK).symm ≪≫
      eqToIso (TauCeti.indFDRepFunctor_obj _)
  let isoOuter : TauCeti.indFDRep (TauCeti.indFDRep A) ≅
      TauCeti.indFDRep (TauCeti.indFDRep ((Action.res (FGModuleCat k) eSub.toMonoidHom).obj AK)) :=
    (eqToIso (TauCeti.indFDRepFunctor_obj (TauCeti.indFDRep A))).symm ≪≫
      (TauCeti.indFDRepFunctor (k := k) (S := H)).mapIso isoInner ≪≫
      eqToIso (TauCeti.indFDRepFunctor_obj _)
  exact isoOuter ≪≫ indFDRepSubgroupOfIso hKH AK

/-- If `K ≤ H ≤ G` with `[H.FiniteIndex]` and `B : FDRep k H` is induced from `K.subgroupOf H`,
then `TauCeti.indFDRep B` is induced from `K`. -/
theorem IsInducedFrom.indFDRep {K H : Subgroup G} [H.FiniteIndex] (hKH : K ≤ H) {B : FDRep k H}
    (hB : B.IsInducedFrom (K.subgroupOf H)) : (TauCeti.indFDRep B).IsInducedFrom K := by
  rcases hB with ⟨hKH_fin, A, ⟨eB⟩⟩
  have hK_fin : K.FiniteIndex := Subgroup.finiteIndex_of_finiteIndex_subgroupOf K H
  obtain ⟨eInd⟩ := TauCeti.nonempty_iso_indFDRep eB
  exact ⟨hK_fin,
    (Action.res (FGModuleCat k) (Subgroup.subgroupOfEquivOfLe hKH).symm.toMonoidHom).obj A,
    ⟨eInd ≪≫ indFDRepSubgroupOfIsoOfSubgroupOf hKH A⟩⟩

/-- Inducing a monomial representation from a finite-index subgroup produces a monomial
representation. -/
theorem IsMonomial.indFDRep {H : Subgroup G} [H.FiniteIndex] {B : FDRep k H}
    (hB : B.IsMonomial) : (TauCeti.indFDRep B).IsMonomial := by
  rcases hB with ⟨K₀, hK₀, χ₀, ⟨eB⟩⟩
  let K : Subgroup G := K₀.map H.subtype
  have hKH : K ≤ H := H.map_subtype_le K₀
  have hKsub : K.subgroupOf H = K₀ :=
    Subgroup.comap_map_eq_self_of_injective H.subtype_injective K₀
  have : (K.subgroupOf H).FiniteIndex := hKsub ▸ hK₀
  have hK_fin : K.FiniteIndex := Subgroup.finiteIndex_of_finiteIndex_subgroupOf K H
  let eSub : K₀ ≃* K :=
    (MulEquiv.subgroupCongr hKsub.symm).trans (Subgroup.subgroupOfEquivOfLe hKH)
  let χ : K →* kˣ := χ₀.comp eSub.symm.toMonoidHom
  have hχ₀ : (Action.res (FGModuleCat k)
      (Subgroup.subgroupOfEquivOfLe hKH).symm.toMonoidHom).obj
      ((Action.res (FGModuleCat k) (MulEquiv.subgroupCongr hKsub).toMonoidHom).obj
        (FDRep.ofLinearCharacter χ₀)) = FDRep.ofLinearCharacter χ := by
    rw [FDRep.actionRes_obj_ofLinearCharacter, FDRep.actionRes_obj_ofLinearCharacter]
    refine congrArg FDRep.ofLinearCharacter (MonoidHom.ext fun x ↦ ?_)
    change χ₀ (MulEquiv.subgroupCongr hKsub ((Subgroup.subgroupOfEquivOfLe hKH).symm x)) =
      χ₀ (eSub.symm x)
    congr 1
  have hindCongr : ∀ (L₁ L₂ : Subgroup H) (hL : L₁ = L₂) (i₁ : L₁.FiniteIndex)
      (i₂ : L₂.FiniteIndex)
      (ψ : L₂ →* kˣ),
      Nonempty (@TauCeti.indFDRep k H _ _ L₂ i₂ (FDRep.ofLinearCharacter ψ) ≅
        @TauCeti.indFDRep k H _ _ L₁ i₁
          ((Action.res (FGModuleCat k) (MulEquiv.subgroupCongr hL).toMonoidHom).obj
            (FDRep.ofLinearCharacter ψ))) := by
    rintro L₁ _ rfl i₁ i₂ ψ
    obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
    have hid : (Action.res (FGModuleCat k) (MulEquiv.subgroupCongr rfl).toMonoidHom).obj
        (FDRep.ofLinearCharacter ψ) = FDRep.ofLinearCharacter ψ := by
      rw [FDRep.actionRes_obj_ofLinearCharacter]
      rfl
    exact ⟨(eqToIso (congrArg (@TauCeti.indFDRep k H _ _ L₁ i₁) hid)).symm⟩
  obtain ⟨eCongr⟩ := hindCongr (K.subgroupOf H) K₀ hKsub ‹_› hK₀ χ₀
  obtain ⟨e1⟩ := TauCeti.nonempty_iso_indFDRep (S := H) (eB ≪≫ eCongr)
  let eTrans := indFDRepSubgroupOfIsoOfSubgroupOf hKH
    ((Action.res (FGModuleCat k) (MulEquiv.subgroupCongr hKsub).toMonoidHom).obj
      (FDRep.ofLinearCharacter χ₀))
  obtain ⟨e3⟩ := @TauCeti.nonempty_iso_indFDRep k G _ _ K hK_fin _ _ (eqToIso hχ₀)
  exact ⟨K, hK_fin, χ, ⟨e1 ≪≫ eTrans ≪≫ e3⟩⟩

end Transitivity

/-! ### Kernel Normal Core Formula in `FDRep` -/

section KernelNormalCore

variable {k : Type u} {G : Type v} [Field k] [Group G]

/-- The kernel of `TauCeti.indFDRep A` coincides with the kernel of Mathlib's induced
representation on the forgotten carrier. -/
theorem ker_indFDRep_eq_ker_ind {H : Subgroup G} [H.FiniteIndex] (A : FDRep k H) :
    (TauCeti.indFDRep A).ρ.ker =
      (((forget₂ (FDRep k H) (Rep k H)).obj A).ρ.ind H.subtype).ker :=
  (TauCeti.indFDRepForgetEquiv A).ker_eq

/-- Unconditional inclusion `Core_G (ker A) ≤ ker (indFDRep A)` for any finite-index subgroup
`H ≤ G` and `A : FDRep k H`. -/
theorem normalCore_map_ker_le_ker_indFDRep {H : Subgroup G} [H.FiniteIndex] (A : FDRep k H) :
    (A.ρ.ker.map H.subtype).normalCore ≤ (TauCeti.indFDRep A).ρ.ker := by
  rw [ker_indFDRep_eq_ker_ind]
  exact Representation.normalCore_map_ker_le_ker_ind H ((forget₂ (FDRep k H) (Rep k H)).obj A).ρ

/-- Exact normal core formula for the kernel of `TauCeti.indFDRep A` when `A` is nontrivial:
`(TauCeti.indFDRep A).ρ.ker = (A.ρ.ker.map H.subtype).normalCore`. -/
@[simp, grind =]
theorem ker_indFDRep_eq_normalCore {H : Subgroup G} [H.FiniteIndex] (A : FDRep k H)
    [Nontrivial A] :
    (TauCeti.indFDRep A).ρ.ker = (A.ρ.ker.map H.subtype).normalCore := by
  rw [ker_indFDRep_eq_ker_ind]
  have hNontriv : Nontrivial ((forget₂ (FDRep k H) (Rep k H)).obj A) := ‹Nontrivial A›
  exact Representation.ker_ind_eq_normalCore_map_ker H ((forget₂ (FDRep k H) (Rep k H)).obj A).ρ

/-- For any nontrivial `A : FDRep k H` of a finite-index subgroup `H ≤ G`, the kernel of
`TauCeti.indFDRep A` is contained in `H`. -/
theorem ker_indFDRep_le_subgroup {H : Subgroup G} [H.FiniteIndex] (A : FDRep k H) [Nontrivial A] :
    (TauCeti.indFDRep A).ρ.ker ≤ H := by
  rw [ker_indFDRep_eq_normalCore]
  exact (Subgroup.normalCore_le _).trans (Subgroup.map_subtype_le A.ρ.ker)

/-- The kernel of `FDRep.ofLinearCharacter χ` equals `χ.ker`. -/
@[simp, grind =]
theorem ker_ofLinearCharacter (χ : G →* kˣ) :
    (FDRep.ofLinearCharacter (k := k) χ).ρ.ker = χ.ker := by
  rw [FDRep.ofLinearCharacter_def]
  exact Representation.ker_ofLinearCharacter χ

/-- The kernel of the monomial representation `TauCeti.indFDRep (FDRep.ofLinearCharacter χ)` is
the normal core in `G` of `χ.ker`. -/
theorem ker_indFDRep_ofLinearCharacter {H : Subgroup G} [H.FiniteIndex] (χ : H →* kˣ) :
    (TauCeti.indFDRep (FDRep.ofLinearCharacter χ)).ρ.ker = (χ.ker.map H.subtype).normalCore := by
  have : Nontrivial (FDRep.ofLinearCharacter (k := k) χ) := by
    rw [FDRep.ofLinearCharacter_def]
    exact inferInstanceAs (Nontrivial k)
  rw [ker_indFDRep_eq_normalCore, ker_ofLinearCharacter]

end KernelNormalCore
end FDRep
