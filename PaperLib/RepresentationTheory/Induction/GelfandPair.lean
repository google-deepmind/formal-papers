module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.Induction.LinearCharacter
public import TauCeti.RepresentationTheory.Induction.Restriction
import PaperLib.RepresentationTheory.CharacterTable.LinearDegree
import PaperLib.RepresentationTheory.Induction.Gallagher
import PaperLib.RepresentationTheory.Induction.Monomial
import Mathlib.GroupTheory.IndexNormal
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.GroupTheory.Perm.FinThree.Basic
import TauCeti.RepresentationTheory.Induction.IndexTwo
import TauCeti.RepresentationTheory.Induction.Mackey.LinearCharacter

/-!
# Multiplicity-Free Induced Representations, Finite Gelfand Pairs, and Strong Gelfand Pairs

Multiplicity-free finite-dimensional representations, field-parametric Gelfand and strong Gelfand
subgroups, complex finite-group Gelfand and strong Gelfand pairs, character-pairing and Hermitian
inner-product equivalences, Barton–Humphries upward subgroup monotonicity, abelian rigidity, and
the classification of strong Gelfand pairs for index-two subgroups inverted by conjugation.

## Main declarations

* `FDRep.IsMultiplicityFree`, `FDRep.isMultiplicityFree_of_finrank_le_one`,
  `FDRep.isMultiplicityFree_of_simple`, `FDRep.isMultiplicityFree_biprod_ofLinearCharacter_iff`.
* `FDRep.IsGelfandSubgroup`, `FDRep.IsStrongGelfandSubgroup`,
  `FDRep.isGelfandSubgroup_iff_finrank_invariants`, `FDRep.isStrongGelfandSubgroup_iff_resFDRep`,
  `FDRep.IsGelfandSubgroup.mono`, `FDRep.IsStrongGelfandSubgroup.mono`,
  `FDRep.isStrongGelfandSubgroup_of_isMulCommutative`.
* `Subgroup.IsGelfandPair`, `Subgroup.IsStrongGelfandPair`, `Subgroup.IsStrongGelfandSubgroup`,
  `Subgroup.isStrongGelfandPair_iff_characterPairing`,
  `Subgroup.isStrongGelfandPair_iff_innerProduct_le_one`,
  `Subgroup.isGelfandPair_iff_characterPairing`, `Subgroup.isGelfandPair_iff_innerProduct_le_one`,
  `Subgroup.IsStrongGelfandPair.mono`, `Subgroup.IsGelfandPair.mono`,
  `MulEquiv.isStrongGelfandPair_map_iff`, `MulEquiv.isGelfandPair_map_iff`,
  `Subgroup.isStrongGelfandPair_of_isMulCommutative`,
  `Subgroup.isGelfandPair_bot_iff_isMulCommutative`,
  `Subgroup.isStrongGelfandPair_bot_iff_isMulCommutative`.
* `Subgroup.isStrongGelfandPair_of_not_le_of_index_two_conj_eq_inv`,
  `Subgroup.isStrongGelfandPair_iff_of_le_of_index_two_conj_eq_inv`,
  `Subgroup.isStrongGelfandPair_iff_of_le_cyclic_of_index_two_conj_eq_inv`,
  `Subgroup.isStrongGelfandPair_perm_fin_three_alternating`,
  `Subgroup.isStrongGelfandPair_perm_fin_three_swap`,
  `Subgroup.not_isGelfandPair_perm_fin_three_bot`.

## Source correspondence

* T. Ceccherini-Silberstein, F. Scarabotti, and F. Tolli, *Harmonic Analysis on Finite Groups:
  Representation Theory, Gelfand Pairs and Markov Chains*, Cambridge Univ. Press (2008).

## References

* Joseph E. Marrow, *Strong Gelfand Pairs of the Dihedral and Dicyclic Groups*, arXiv:2508.10756
  (2025) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory CategoryTheory.Limits
universe u v w

/-! ### Private Helpers -/

section PrivateHelpers
private theorem finrank_invariants_dual_tprod_aux {k : Type u} {G : Type v} [Field k] [Group G]
    (X Y : FDRep k G) :
    Module.finrank k (Representation.invariants (V := TensorProduct k (Module.Dual k X) Y)
      (Representation.tprod (Representation.dual X.ρ) Y.ρ)) = Module.finrank k (X ⟶ Y) :=
  ((Representation.Equiv.dualTensorHom X.ρ Y.ρ).invariantsLinearEquiv.trans
    (Representation.linHom.invariantsEquivFDRepHom X Y)).finrank_eq

private theorem finrank_hom_symm_of_invertible {k : Type u} {G : Type v} [Field k] [Group G]
    [Invertible (Nat.card G : k)] (X Y : FDRep k G) :
    Module.finrank k (X ⟶ Y) = Module.finrank k (Y ⟶ X) := by
  rw [← finrank_invariants_dual_tprod_aux X Y, ← finrank_invariants_dual_tprod_aux Y X,
    (Representation.Equiv.invariantsLinearEquiv (V := TensorProduct k (Module.Dual k Y) X)
      (Representation.dualTprodEquivDualDualTprod X.ρ Y.ρ)).finrank_eq,
    TauCeti.Representation.finrank_invariants_dual (V := TensorProduct k (Module.Dual k X) Y)]

private theorem finrank_hom_trivial_eq_finrank_invariants {k : Type u} {G : Type v} [Field k]
    [Group G] (B : FDRep k G) :
    Module.finrank k (FDRep.of (Representation.trivial k G k) ⟶ B) =
      Module.finrank k (Representation.invariants B.ρ) :=
  ((FDRep.forget₂HomLinearEquiv _ B).symm.trans
    (Rep.trivialHomEquivInvariants ((forget₂ (FDRep k G) (Rep k G)).obj B))).finrank_eq

private noncomputable def homBiprodLinearEquiv {k : Type u} {G : Type v} [Field k] [Group G]
    (V X Y : FDRep k G) : (V ⟶ X ⊞ Y) ≃ₗ[k] (V ⟶ X) × (V ⟶ Y) where
  toFun f := (f ≫ biprod.fst, f ≫ biprod.snd)
  invFun p := biprod.lift p.1 p.2
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  left_inv f := by apply biprod.hom_ext <;> simp
  right_inv p := by ext <;> simp

private theorem exists_simple_liesOver {k : Type u} {N : Type v} {H : Type w} [Field k]
    [Group N] [Group H] (U : FDRep k H) [Nontrivial U] (φ : N →* H) :
    ∃ V : FDRep k N, Simple V ∧ U.LiesOver φ V := by
  let S : Set ℕ := {d | ∃ σ : Subrepresentation (U.ρ.comp φ),
    σ ≠ ⊥ ∧ Module.finrank k σ.toSubmodule = d}
  have htop_ne : (⊤ : Subrepresentation (U.ρ.comp φ)) ≠ ⊥ := by
    obtain ⟨u, hu⟩ := exists_ne (0 : U); intro hbt
    have hmem : u ∈ (⊤ : Subrepresentation (U.ρ.comp φ)).toSubmodule := by
      rw [Subrepresentation.toSubmodule_top]; exact Submodule.mem_top
    rw [hbt, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hmem; exact hu hmem
  have hSne : S.Nonempty := ⟨_, ⊤, htop_ne, rfl⟩; classical
  obtain ⟨σ, hσ_ne, hσ_dim⟩ := Nat.find_spec hSne
  have hσ_irr : Representation.IsIrreducible σ.toRepresentation := by
    refine { exists_pair_ne := ⟨⊥, ⊤, fun h ↦ hσ_ne ?_⟩, eq_bot_or_eq_top := fun τ ↦ ?_ }
    · refine Subrepresentation.toSubmodule_injective ((Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_)
      have hmem : (⟨x, hx⟩ : σ.toSubmodule) ∈
          (⊤ : Subrepresentation σ.toRepresentation).toSubmodule := by
        rw [Subrepresentation.toSubmodule_top]; exact Submodule.mem_top
      rw [← h, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hmem
      exact congrArg Subtype.val hmem
    · refine or_iff_not_imp_left.mpr fun hτ_ne ↦ ?_
      let τU : Subrepresentation (U.ρ.comp φ) :=
        ⟨τ.toSubmodule.map σ.toSubmodule.subtype, fun n _ ⟨y, hy, hye⟩ ↦
          hye ▸ ⟨σ.toRepresentation n y, τ.apply_mem_toSubmodule n hy, rfl⟩⟩
      have hτU_ne : τU ≠ ⊥ := fun h0 ↦ hτ_ne <| Subrepresentation.toSubmodule_injective <|
        (Submodule.eq_bot_iff _).mpr fun y hy ↦ by
          have hyU : (y : U) ∈ τU.toSubmodule := ⟨y, hy, rfl⟩
          rw [h0, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hyU
          exact Subtype.ext hyU
      have hmin : Nat.find hSne ≤ Module.finrank k (τ.toSubmodule.map σ.toSubmodule.subtype) :=
        Nat.find_min' hSne ⟨τU, hτU_ne, rfl⟩
      have heq_map := (Submodule.equivMapOfInjective σ.toSubmodule.subtype Subtype.coe_injective
        τ.toSubmodule).finrank_eq
      have hle := (Submodule.finrank_le τ.toSubmodule).trans_eq hσ_dim
      have htop_τ : τ.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hσ_dim]; omega)
      exact Subrepresentation.toSubmodule_injective
        (htop_τ.trans Subrepresentation.toSubmodule_top.symm)
  exact ⟨FDRep.of σ.toRepresentation,
    (FDRep.simple_iff_isIrreducible _).mpr (by rw [FDRep.of_ρ']; exact hσ_irr),
    FDRep.liesOver_of_ne_bot U φ hσ_ne⟩

private theorem exists_iso_ofLinearCharacter_of_isMulCommutative {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [Group G] [IsMulCommutative G] (W : FDRep k G) [Simple W] :
    ∃ χ : G →* kˣ, Nonempty (W ≅ FDRep.ofLinearCharacter χ) := by
  have hW := FDRep.isIrreducible_of_simple W; have : Nontrivial W := hW.nontrivial
  have hcomm : ∀ g h : G, Commute (W.ρ g) (W.ρ h) := fun g h ↦ by
    change W.ρ g * W.ρ h = W.ρ h * W.ρ g; rw [← map_mul, ← map_mul, mul_comm' g h]
  choose c hc using fun g ↦ hW.exists_forall_apply_eq_smul (W.ρ g) fun h v ↦ by
    rw [← mul_apply_eq_comp, (hcomm g h).eq, mul_apply_eq_comp]
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : W)
  have hone : c 1 = 1 := smul_left_injective k hv₀ (by simp [← hc])
  have hmul (g h : G) : c (g * h) = c g * c h := smul_left_injective k hv₀ (by
    dsimp only; rw [← hc, map_mul, mul_apply_eq_comp, hc h, map_smul, hc g, smul_smul, mul_comm])
  let χ : G →* kˣ := MonoidHom.toHomUnits { toFun := c, map_one' := hone, map_mul' := hmul }
  obtain ⟨e⟩ := (hW.nonempty_equiv_ofLinearCharacter_iff χ).mpr fun g ↦ LinearMap.ext (hc g)
  refine ⟨χ, ?_⟩; rw [FDRep.ofLinearCharacter_def]
  exact ⟨e.toLinearEquiv.toFDRepIso fun g x ↦ by
    rw [FDRep.of_ρ']
    exact Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g x⟩

private theorem simple_actionRes_iff_of_surjective {k : Type u} {G : Type v} {H : Type w}
    [Field k] [Group G] [Group H] {φ : H →* G} (hφ : Function.Surjective φ) (V : FDRep k G) :
    Simple ((Action.res (FGModuleCat k) φ).obj V) ↔ Simple V := by
  rw [FDRep.simple_iff_isIrreducible, FDRep.simple_iff_isIrreducible]
  exact OrderIso.isSimpleOrder_iff
    { toFun W := ⟨W.toSubmodule, fun g _ hv ↦ by
        obtain ⟨h, rfl⟩ := hφ g; exact W.apply_mem_toSubmodule h hv⟩
      invFun W := ⟨W.toSubmodule, fun h _ hv ↦ W.apply_mem_toSubmodule (φ h) hv⟩
      left_inv _ := Subrepresentation.toSubmodule_injective rfl
      right_inv _ := Subrepresentation.toSubmodule_injective rfl
      map_rel_iff' := Iff.rfl }
end PrivateHelpers

/-! ### Part 1: Multiplicity-Free Representations & Field-Parametric Gelfand Subgroups -/

namespace FDRep

section MultiplicityFree
variable {k : Type u} {G : Type v} [Field k] [Group G]
/-- A finite-dimensional representation `W : FDRep k G` is *multiplicity-free* if every simple
object `V : FDRep k G` satisfies `Module.finrank k (V ⟶ W) ≤ 1`. -/
@[expose]
def IsMultiplicityFree (W : FDRep k G) : Prop :=
  ∀ (V : FDRep k G) [Simple V], Module.finrank k (V ⟶ W) ≤ 1

theorem isMultiplicityFree_def (W : FDRep k G) :
    W.IsMultiplicityFree = ∀ (V : FDRep k G) [Simple V], Module.finrank k (V ⟶ W) ≤ 1 := rfl

@[simp, grind =]
theorem isMultiplicityFree_iff (W : FDRep k G) :
    W.IsMultiplicityFree ↔ ∀ (V : FDRep k G) [Simple V], Module.finrank k (V ⟶ W) ≤ 1 := Iff.rfl

/-- `FDRep.IsMultiplicityFree` transfers across isomorphisms in `FDRep k G`. -/
theorem IsMultiplicityFree.of_iso {W W' : FDRep k G} (h : W.IsMultiplicityFree) (e : W ≅ W') :
    W'.IsMultiplicityFree := fun V _ ↦ by
  rw [← (Linear.homCongr k (Iso.refl V) e).finrank_eq]; exact h V

/-- Isomorphic objects of `FDRep k G` have the same multiplicity-freeness. -/
theorem isMultiplicityFree_congr {W W' : FDRep k G} (e : W ≅ W') :
    W.IsMultiplicityFree ↔ W'.IsMultiplicityFree :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Over any field `k`, every `W : FDRep k G` with `Module.finrank k W ≤ 1` is multiplicity-free. -/
theorem isMultiplicityFree_of_finrank_le_one {W : FDRep k G} (hW : Module.finrank k W ≤ 1) :
    W.IsMultiplicityFree := fun V _ ↦ by
  have hV := FDRep.isIrreducible_of_simple V; have : Nontrivial V := hV.nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let ev : (V ⟶ W) →ₗ[k] W :=
    { toFun f := f.hom.hom.hom v₀, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hev_inj : Function.Injective ev := (injective_iff_map_eq_zero ev).mpr fun f hf0 ↦ by
    by_contra hf_ne; let fRep := (forget₂ (FDRep k G) (Rep k G)).map f
    have hfRep_ne : fRep.hom ≠ 0 := fun h0 ↦ hf_ne <|
      (forget₂ (FDRep k G) (Rep k G)).map_injective (Rep.hom_ext h0)
    exact hv₀ (((hV.injective_or_eq_zero fRep.hom).resolve_right hfRep_ne)
      (hf0.trans (map_zero fRep.hom).symm))
  exact (LinearMap.finrank_le_finrank_of_injective hev_inj).trans hW

/-- Over an algebraically closed field `k`, every simple `W : FDRep k G` is multiplicity-free. -/
theorem isMultiplicityFree_of_simple [IsAlgClosed k] (W : FDRep k G) [Simple W] :
    W.IsMultiplicityFree := fun V _ ↦ by
  classical rw [FDRep.finrank_hom_simple_simple V W]; split_ifs <;> omega

private theorem finrank_hom_ofLinearCharacter_eq_ite (V : FDRep k G) [Simple V] (μ : G →* kˣ) :
    Module.finrank k (V ⟶ FDRep.ofLinearCharacter μ) =
      by classical exact if Nonempty (V ≅ FDRep.ofLinearCharacter μ) then 1 else 0 := by
  classical
  by_cases hiso : Nonempty (V ≅ FDRep.ofLinearCharacter μ)
  · rw [ite_eq_left hiso]; obtain ⟨e⟩ := hiso
    rw [(Linear.homCongr k e (Iso.refl (FDRep.ofLinearCharacter μ))).finrank_eq]
    have hle := isMultiplicityFree_of_finrank_le_one
      (W := FDRep.ofLinearCharacter μ) (by rw [FDRep.finrank_ofLinearCharacter])
      (FDRep.ofLinearCharacter μ)
    have hid_ne : (𝟙 (FDRep.ofLinearCharacter μ) :
        FDRep.ofLinearCharacter μ ⟶ FDRep.ofLinearCharacter μ) ≠ 0 :=
      (Simple.mono_isIso_iff_nonzero (𝟙 (FDRep.ofLinearCharacter μ))).mp inferInstance
    have hpos := Module.finrank_pos_iff_exists_ne_zero (R := k).mpr ⟨_, hid_ne⟩; omega
  · rw [ite_eq_right hiso]
    exact CategoryTheory.finrank_hom_simple_simple_eq_zero_of_not_iso k fun e ↦ hiso ⟨e⟩

/-- Over any field `k`, `FDRep.ofLinearCharacter μ₁ ⊞ FDRep.ofLinearCharacter μ₂` is
multiplicity-free if and only if `μ₁ ≠ μ₂`. -/
theorem isMultiplicityFree_biprod_ofLinearCharacter_iff (μ₁ μ₂ : G →* kˣ) :
    (FDRep.ofLinearCharacter μ₁ ⊞ FDRep.ofLinearCharacter μ₂).IsMultiplicityFree ↔ μ₁ ≠ μ₂ := by
  classical
  refine ⟨?_, fun hne V _ ↦ ?_⟩
  · rintro hmf rfl; have hle := hmf (FDRep.ofLinearCharacter μ₁)
    rw [(homBiprodLinearEquiv _ _ _).finrank_eq, Module.finrank_prod,
      finrank_hom_ofLinearCharacter_eq_ite, ite_eq_left ⟨Iso.refl _⟩] at hle; omega
  · rw [(homBiprodLinearEquiv _ _ _).finrank_eq, Module.finrank_prod,
      finrank_hom_ofLinearCharacter_eq_ite, finrank_hom_ofLinearCharacter_eq_ite]
    by_cases h1 : Nonempty (V ≅ FDRep.ofLinearCharacter μ₁)
    · have h2 : ¬ Nonempty (V ≅ FDRep.ofLinearCharacter μ₂) := fun ⟨e₂⟩ ↦ by
        obtain ⟨e₁⟩ := h1
        exact hne ((FDRep.nonempty_iso_ofLinearCharacter_iff μ₁ μ₂).mp ⟨e₁.symm ≪≫ e₂⟩)
      simp [h1, h2]
    · by_cases h2 : Nonempty (V ≅ FDRep.ofLinearCharacter μ₂) <;> simp [h1, h2]
end MultiplicityFree

section GelfandSubgroups
/-- A subgroup `H ≤ G` is a *Gelfand subgroup over `k`* if `H` has finite index in `G` and
`Ind_H^G (1_H)` is multiplicity-free in `FDRep k G`. -/
@[expose]
def IsGelfandSubgroup (k : Type u) {G : Type v} [Field k] [Group G] (H : Subgroup G) : Prop :=
  ∃ (hH : H.FiniteIndex),
    (@TauCeti.indFDRep k G _ _ H hH (FDRep.of (Representation.trivial k H k))).IsMultiplicityFree

theorem isGelfandSubgroup_def (k : Type u) {G : Type v} [Field k] [Group G] (H : Subgroup G) :
    IsGelfandSubgroup k H = ∃ (hH : H.FiniteIndex),
      (@TauCeti.indFDRep k G _ _ H hH
        (FDRep.of (Representation.trivial k H k))).IsMultiplicityFree := rfl

@[simp, grind =]
theorem isGelfandSubgroup_iff (k : Type u) {G : Type v} [Field k] [Group G] (H : Subgroup G) :
    IsGelfandSubgroup k H ↔ ∃ (hH : H.FiniteIndex),
      (@TauCeti.indFDRep k G _ _ H hH
        (FDRep.of (Representation.trivial k H k))).IsMultiplicityFree := Iff.rfl

/-- For `[H.FiniteIndex]`, `FDRep.IsGelfandSubgroup k H` holds iff `Ind_H^G (1_H)` is
multiplicity-free. -/
theorem isGelfandSubgroup_iff_of_finiteIndex (k : Type u) {G : Type v} [Field k] [Group G]
    (H : Subgroup G) [hH : H.FiniteIndex] :
    IsGelfandSubgroup k H ↔
      (TauCeti.indFDRep (FDRep.of (Representation.trivial k H k))).IsMultiplicityFree :=
  ⟨fun ⟨hH', h⟩ ↦ Subsingleton.elim hH' hH ▸ h, fun h ↦ ⟨hH, h⟩⟩

/-- A subgroup `H ≤ G` is a *strong Gelfand subgroup over `k`* if `H` has finite index in `G` and
`Ind_H^G W` is multiplicity-free in `FDRep k G` for every simple `W : FDRep k H`. -/
@[expose]
def IsStrongGelfandSubgroup (k : Type u) {G : Type v} [Field k] [Group G] (H : Subgroup G) :
    Prop :=
  ∃ (hH : H.FiniteIndex), ∀ (W : FDRep k H) [Simple W],
    (@TauCeti.indFDRep k G _ _ H hH W).IsMultiplicityFree

theorem isStrongGelfandSubgroup_def (k : Type u) {G : Type v} [Field k] [Group G]
    (H : Subgroup G) :
    IsStrongGelfandSubgroup k H = ∃ (hH : H.FiniteIndex), ∀ (W : FDRep k H) [Simple W],
      (@TauCeti.indFDRep k G _ _ H hH W).IsMultiplicityFree := rfl

@[simp, grind =]
theorem isStrongGelfandSubgroup_iff (k : Type u) {G : Type v} [Field k] [Group G]
    (H : Subgroup G) :
    IsStrongGelfandSubgroup k H ↔ ∃ (hH : H.FiniteIndex), ∀ (W : FDRep k H) [Simple W],
      (@TauCeti.indFDRep k G _ _ H hH W).IsMultiplicityFree := Iff.rfl

/-- For `[H.FiniteIndex]`, `FDRep.IsStrongGelfandSubgroup k H` holds iff `TauCeti.indFDRep W` is
multiplicity-free for every simple `W : FDRep k H`. -/
theorem isStrongGelfandSubgroup_iff_of_finiteIndex (k : Type u) {G : Type v} [Field k] [Group G]
    (H : Subgroup G) [hH : H.FiniteIndex] :
    IsStrongGelfandSubgroup k H ↔
      ∀ (W : FDRep k H) [Simple W], (TauCeti.indFDRep W).IsMultiplicityFree :=
  ⟨fun ⟨hH', h⟩ ↦ Subsingleton.elim hH' hH ▸ h, fun h ↦ ⟨hH, h⟩⟩

/-- Every strong Gelfand subgroup over `k` is a Gelfand subgroup over `k`. -/
theorem IsStrongGelfandSubgroup.isGelfandSubgroup {k : Type u} {G : Type v} [Field k] [Group G]
    {H : Subgroup G} (h : IsStrongGelfandSubgroup k H) : IsGelfandSubgroup k H := by
  rcases h with ⟨hH, hall⟩
  have htriv : FDRep.of (Representation.trivial k H k) = FDRep.ofLinearCharacter (1 : H →* kˣ) := by
    rw [FDRep.ofLinearCharacter_def, Representation.ofLinearCharacter_one]
  exact ⟨hH, htriv ▸ hall (FDRep.ofLinearCharacter (1 : H →* kˣ))⟩

/-- Over an algebraically closed field `k`, `⊤ : Subgroup G` is a strong Gelfand subgroup. -/
theorem isStrongGelfandSubgroup_top (k : Type u) {G : Type v} [Field k] [IsAlgClosed k]
    [Group G] : IsStrongGelfandSubgroup k (⊤ : Subgroup G) := by
  refine ⟨inferInstance, fun W _ V _ ↦ ?_⟩; rw [← FDRep.finrank_hom_resFDRep]
  have : Simple (Subgroup.resFDRep (⊤ : Subgroup G) V) :=
    (simple_actionRes_iff_of_surjective Subgroup.topEquiv.surjective V).mpr inferInstance
  exact isMultiplicityFree_of_simple W (Subgroup.resFDRep ⊤ V)

/-- Over an algebraically closed field `k`, `⊤ : Subgroup G` is a Gelfand subgroup. -/
theorem isGelfandSubgroup_top (k : Type u) {G : Type v} [Field k] [IsAlgClosed k] [Group G] :
    IsGelfandSubgroup k (⊤ : Subgroup G) := (isStrongGelfandSubgroup_top k).isGelfandSubgroup

/-- **Frobenius reciprocity characterization of `IsGelfandSubgroup` over any field.** -/
theorem isGelfandSubgroup_iff_finrank_hom_trivial (k : Type u) {G : Type v} [Field k] [Group G]
    (H : Subgroup G) [H.FiniteIndex] :
    IsGelfandSubgroup k H ↔ ∀ (V : FDRep k G) [Simple V],
      Module.finrank k (Subgroup.resFDRep H V ⟶ FDRep.of (Representation.trivial k H k)) ≤ 1 := by
  rw [isGelfandSubgroup_iff_of_finiteIndex, isMultiplicityFree_iff]
  exact forall₂_congr fun V _ ↦ by rw [FDRep.finrank_hom_resFDRep]

/-- **Frobenius reciprocity characterization of `IsStrongGelfandSubgroup` over any field.** -/
theorem isStrongGelfandSubgroup_iff_finrank_hom_resFDRep (k : Type u) {G : Type v} [Field k]
    [Group G] (H : Subgroup G) [H.FiniteIndex] :
    IsStrongGelfandSubgroup k H ↔ ∀ (V : FDRep k G) [Simple V] (W : FDRep k H) [Simple W],
      Module.finrank k (Subgroup.resFDRep H V ⟶ W) ≤ 1 := by
  rw [isStrongGelfandSubgroup_iff_of_finiteIndex]
  simp only [isMultiplicityFree_iff, ← FDRep.finrank_hom_resFDRep]
  exact ⟨fun h V _ W _ ↦ h W V, fun h W _ V _ ↦ h V W⟩

/-- **Invariant-subspace characterization of `IsGelfandSubgroup`** when `(Nat.card G : k)` is
invertible in `k`. -/
theorem isGelfandSubgroup_iff_finrank_invariants (k : Type u) {G : Type v} [Field k] [Group G]
    [Invertible (Nat.card G : k)] (H : Subgroup G) :
    IsGelfandSubgroup k H ↔ ∀ (V : FDRep k G) [Simple V],
      Module.finrank k (Representation.invariants (V.ρ.comp H.subtype)) ≤ 1 := by
  have : Finite G :=
    Nat.finite_of_card_ne_zero fun h ↦ Invertible.ne_zero (Nat.card G : k) (by simp [h])
  let _ : Invertible (Nat.card H : k) :=
    (TauCeti.isUnit_natCard_subgroup H (isUnit_of_invertible (Nat.card G : k))).invertible
  rw [isGelfandSubgroup_iff_finrank_hom_trivial]; refine forall₂_congr fun V _ ↦ ?_
  rw [finrank_hom_symm_of_invertible, finrank_hom_trivial_eq_finrank_invariants]; rfl

/-- **Restriction multiplicity-freeness characterization of `IsStrongGelfandSubgroup`** when
`(Nat.card G : k)` is invertible in `k`. -/
theorem isStrongGelfandSubgroup_iff_resFDRep (k : Type u) {G : Type v} [Field k] [Group G]
    [Invertible (Nat.card G : k)] (H : Subgroup G) :
    IsStrongGelfandSubgroup k H ↔
      ∀ (V : FDRep k G) [Simple V], (Subgroup.resFDRep H V).IsMultiplicityFree := by
  have : Finite G :=
    Nat.finite_of_card_ne_zero fun h ↦ Invertible.ne_zero (Nat.card G : k) (by simp [h])
  let _ : Invertible (Nat.card H : k) :=
    (TauCeti.isUnit_natCard_subgroup H (isUnit_of_invertible (Nat.card G : k))).invertible
  rw [isStrongGelfandSubgroup_iff_finrank_hom_resFDRep]; simp only [isMultiplicityFree_iff]
  exact forall₂_congr fun V _ ↦ forall₂_congr fun W _ ↦ by rw [finrank_hom_symm_of_invertible]

/-- **Upward subgroup monotonicity for Gelfand subgroups** when `(Nat.card G : k)` is invertible. -/
theorem IsGelfandSubgroup.mono {k : Type u} {G : Type v} [Field k] [Group G]
    [Invertible (Nat.card G : k)] {K H : Subgroup G} (hKH : K ≤ H)
    (hGK : IsGelfandSubgroup k K) : IsGelfandSubgroup k H := by
  rw [isGelfandSubgroup_iff_finrank_invariants] at hGK ⊢; intro V _
  have hle : Representation.invariants (V.ρ.comp H.subtype) ≤
      Representation.invariants (V.ρ.comp K.subtype) := fun v hv x ↦ hv ⟨(x : G), hKH x.property⟩
  exact (Submodule.finrank_mono hle).trans (hGK V)

/-- **Barton–Humphries upward subgroup monotonicity for strong Gelfand subgroups** when
`(Nat.card G : k)` is invertible. -/
theorem IsStrongGelfandSubgroup.mono {k : Type u} {G : Type v} [Field k] [Group G]
    [Invertible (Nat.card G : k)] {K H : Subgroup G} (hKH : K ≤ H)
    (hGK : IsStrongGelfandSubgroup k K) : IsStrongGelfandSubgroup k H := by
  have : Finite G :=
    Nat.finite_of_card_ne_zero fun h ↦ Invertible.ne_zero (Nat.card G : k) (by simp [h])
  let K' : Subgroup H := K.subgroupOf H
  let _ : Invertible (Nat.card H : k) :=
    (TauCeti.isUnit_natCard_subgroup H (isUnit_of_invertible (Nat.card G : k))).invertible
  let _ : Invertible (Nat.card K' : k) :=
    (TauCeti.isUnit_natCard_subgroup K' (isUnit_of_invertible (Nat.card H : k))).invertible
  rw [isStrongGelfandSubgroup_iff_of_finiteIndex] at hGK ⊢; intro W _ V _
  have : Nontrivial W := (FDRep.isIrreducible_of_simple W).nontrivial
  obtain ⟨U₀, hU₀_simple, hLies⟩ := exists_simple_liesOver W K'.subtype
  obtain ⟨f, hf_ne⟩ := FDRep.liesOver_iff.mp hLies
  have hpos := Module.finrank_pos_iff_exists_ne_zero (R := k).mpr ⟨f, hf_ne⟩
  rw [finrank_hom_symm_of_invertible] at hpos
  obtain ⟨g, hg_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  let j : W ⟶ TauCeti.indFDRep U₀ := FDRep.resIndFDRepHomEquiv U₀ W g
  have hj_ne : j ≠ 0 := fun h0 ↦ hg_ne ((FDRep.resIndFDRepHomEquiv U₀ W).injective
    (h0.trans (map_zero _).symm))
  have : Mono j := mono_of_ne_zero_from_simple hj_ne
  let F := TauCeti.indFDRepFunctor (k := k) (S := H)
  let jInd : TauCeti.indFDRep W ⟶ TauCeti.indFDRep (TauCeti.indFDRep U₀) :=
    eqToHom (TauCeti.indFDRepFunctor_obj W).symm ≫ F.map j ≫
      eqToHom (TauCeti.indFDRepFunctor_obj (TauCeti.indFDRep U₀))
  have : Mono (F.map j) := F.map_mono j; have : Mono jInd := mono_comp _ _
  let eSub := Subgroup.subgroupOfEquivOfLe hKH
  let U : FDRep k K := (Action.res (FGModuleCat k) eSub.symm.toMonoidHom).obj U₀
  have : Simple U := (simple_actionRes_iff_of_surjective eSub.symm.surjective U₀).mpr hU₀_simple
  let m : TauCeti.indFDRep W ⟶ TauCeti.indFDRep U :=
    jInd ≫ (FDRep.indFDRepSubgroupOfIsoOfSubgroupOf hKH U₀).hom
  have : Mono m := mono_comp _ _
  let post : (V ⟶ TauCeti.indFDRep W) →ₗ[k] (V ⟶ TauCeti.indFDRep U) :=
    { toFun φ := φ ≫ m, map_add' _ _ := Preadditive.add_comp _ _ _ _ _ m,
      map_smul' _ _ := Linear.smul_comp _ _ _ _ _ m }
  exact (LinearMap.finrank_le_finrank_of_injective (f := post)
    fun _ _ hφ ↦ (cancel_mono m).mp hφ).trans (hGK U V)

/-- Over an algebraically closed field `k`, every finite-index subgroup of a group `G` with
commutative multiplication is a strong Gelfand subgroup over `k`. -/
theorem isStrongGelfandSubgroup_of_isMulCommutative (k : Type u) {G : Type v} [Field k]
    [IsAlgClosed k] [Group G] [IsMulCommutative G] (H : Subgroup G) [H.FiniteIndex] :
    IsStrongGelfandSubgroup k H := by
  rw [isStrongGelfandSubgroup_iff_finrank_hom_resFDRep]; intro V _ W _
  have : IsMulCommutative H := ⟨⟨fun x y ↦ Subtype.ext (mul_comm' (x : G) (y : G))⟩⟩
  obtain ⟨χ, ⟨eW⟩⟩ := exists_iso_ofLinearCharacter_of_isMulCommutative W
  obtain ⟨ψ, ⟨eV⟩⟩ := exists_iso_ofLinearCharacter_of_isMulCommutative V
  have hdim : Module.finrank k W ≤ 1 := by
    rw [(FDRep.isoToLinearEquiv eW).finrank_eq, FDRep.finrank_ofLinearCharacter]
  have : Simple (Subgroup.resFDRep H V) := Simple.of_iso
    ((Action.res (FGModuleCat k) H.subtype).mapIso eV ≪≫
      eqToIso (FDRep.actionRes_obj_ofLinearCharacter H.subtype ψ))
  exact isMultiplicityFree_of_finrank_le_one hdim (Subgroup.resFDRep H V)
end GelfandSubgroups

end FDRep

/-! ### Part 2: Canonical Complex Finite-Group Gelfand & Strong Gelfand Pairs -/

namespace Subgroup

section Definitions
/-- `(G, H)` is a *(finite) Gelfand pair* if `G` is finite and `H` is a Gelfand subgroup over `ℂ`.
-/
@[expose]
def IsGelfandPair (G : Type v) [Group G] (H : Subgroup G) : Prop :=
  Finite G ∧ FDRep.IsGelfandSubgroup ℂ H

theorem isGelfandPair_def (G : Type v) [Group G] (H : Subgroup G) :
    IsGelfandPair G H = (Finite G ∧ FDRep.IsGelfandSubgroup ℂ H) := rfl

@[simp, grind =]
theorem isGelfandPair_iff (G : Type v) [Group G] (H : Subgroup G) :
    IsGelfandPair G H ↔ Finite G ∧ FDRep.IsGelfandSubgroup ℂ H := Iff.rfl

/-- `(G, H)` is a *(finite) strong Gelfand pair* if `G` is finite and `H` is a strong Gelfand
subgroup over `ℂ`. -/
@[expose]
def IsStrongGelfandPair (G : Type v) [Group G] (H : Subgroup G) : Prop :=
  Finite G ∧ FDRep.IsStrongGelfandSubgroup ℂ H

theorem isStrongGelfandPair_def (G : Type v) [Group G] (H : Subgroup G) :
    IsStrongGelfandPair G H = (Finite G ∧ FDRep.IsStrongGelfandSubgroup ℂ H) := rfl

@[simp, grind =]
theorem isStrongGelfandPair_iff (G : Type v) [Group G] (H : Subgroup G) :
    IsStrongGelfandPair G H ↔ Finite G ∧ FDRep.IsStrongGelfandSubgroup ℂ H := Iff.rfl

/-- Subgroup-first spelling of `Subgroup.IsStrongGelfandPair`. -/
@[expose]
def IsStrongGelfandSubgroup {G : Type v} [Group G] (H : Subgroup G) : Prop :=
  IsStrongGelfandPair G H

theorem isStrongGelfandSubgroup_def {G : Type v} [Group G] (H : Subgroup G) :
    H.IsStrongGelfandSubgroup = IsStrongGelfandPair G H := rfl

@[simp, grind =]
theorem isStrongGelfandSubgroup_iff {G : Type v} [Group G] (H : Subgroup G) :
    H.IsStrongGelfandSubgroup ↔ IsStrongGelfandPair G H := Iff.rfl

/-- If `(G, H)` is a Gelfand pair, then `G` is finite. -/
theorem IsGelfandPair.finite {G : Type v} [Group G] {H : Subgroup G} (h : IsGelfandPair G H) :
    Finite G := h.1

/-- If `(G, H)` is a strong Gelfand pair, then `G` is finite. -/
theorem IsStrongGelfandPair.finite {G : Type v} [Group G] {H : Subgroup G}
    (h : IsStrongGelfandPair G H) : Finite G := h.1

/-- Every strong Gelfand pair `(G, H)` is a Gelfand pair. -/
theorem IsStrongGelfandPair.isGelfandPair {G : Type v} [Group G] {H : Subgroup G}
    (h : IsStrongGelfandPair G H) : IsGelfandPair G H := ⟨h.1, h.2.isGelfandSubgroup⟩

/-- For any finite group `G`, `(G, ⊤)` is a strong Gelfand pair. -/
theorem isStrongGelfandPair_top (G : Type v) [Group G] [Finite G] :
    IsStrongGelfandPair G ⊤ := ⟨‹Finite G›, FDRep.isStrongGelfandSubgroup_top ℂ⟩

/-- For any finite group `G`, `(G, ⊤)` is a Gelfand pair. -/
theorem isGelfandPair_top (G : Type v) [Group G] [Finite G] :
    IsGelfandPair G ⊤ := (isStrongGelfandPair_top G).isGelfandPair

/-- Over a finite group `G`, `(G, H)` is a Gelfand pair iff every simple `V : FDRep ℂ G` has at
most a one-dimensional subspace of `H`-invariant vectors. -/
theorem isGelfandPair_iff_finrank_invariants {G : Type v} [Group G] [Finite G] (H : Subgroup G) :
    IsGelfandPair G H ↔ ∀ (V : FDRep ℂ G) [Simple V],
      Module.finrank ℂ (Representation.invariants (V.ρ.comp H.subtype)) ≤ 1 := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [isGelfandPair_iff, and_iff_right ‹Finite G›, FDRep.isGelfandSubgroup_iff_finrank_invariants]

/-- Over a finite group `G`, `(G, H)` is a strong Gelfand pair iff `Subgroup.resFDRep H V` is
multiplicity-free for every simple `V : FDRep ℂ G`. -/
theorem isStrongGelfandPair_iff_resFDRep {G : Type v} [Group G] [Finite G] (H : Subgroup G) :
    IsStrongGelfandPair G H ↔
      ∀ (V : FDRep ℂ G) [Simple V], (Subgroup.resFDRep H V).IsMultiplicityFree := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [isStrongGelfandPair_iff, and_iff_right ‹Finite G›,
    FDRep.isStrongGelfandSubgroup_iff_resFDRep]
end Definitions

/-! ### Character-Pairing & Hermitian Inner-Product Equivalences -/

section CharacterCriteria
variable {G : Type v} [Group G] [Fintype G] (H : Subgroup G)
private theorem card_inv_mul_sum_indClassFun_character_eq_finrank (W : FDRep ℂ H) (V : FDRep ℂ G) :
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, Subgroup.indClassFun H W.character g * V.character g⁻¹ =
      (Module.finrank ℂ (V ⟶ TauCeti.indFDRep W) : ℂ) := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [Subgroup.indClassFun_ofFDRep_character, ← TauCeti.ClassFunction.characterPairing_ofFDRep,
    TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank]

private theorem exists_pairing_le_one_iff_star_re_le_one {f : H → ℂ} (W : FDRep ℂ H)
    (hf : W.character = f) (V : FDRep ℂ G) :
    (∃ m : ℕ, m ≤ 1 ∧ (Nat.card G : ℂ)⁻¹ * ∑ g : G, Subgroup.indClassFun H f g * V.character g⁻¹ =
      (m : ℂ)) ↔
      ((Nat.card G : ℂ)⁻¹ * ∑ g : G, Subgroup.indClassFun H f g * star (V.character g)).re ≤ 1 := by
  subst hf
  have hsum : ∑ g : G, Subgroup.indClassFun H W.character g * star (V.character g) =
      ∑ g : G, Subgroup.indClassFun H W.character g * V.character g⁻¹ :=
    Finset.sum_congr rfl fun g _ ↦ by rw [Complex.star_def, FDRep.conj_char V g]
  rw [hsum, card_inv_mul_sum_indClassFun_character_eq_finrank H W V, Complex.natCast_re]
  exact ⟨fun ⟨m, hm, heq⟩ ↦ by exact_mod_cast (Nat.cast_injective heq).trans_le hm,
    fun hle ↦ ⟨Module.finrank ℂ (V ⟶ TauCeti.indFDRep W), by exact_mod_cast hle, rfl⟩⟩

/-- **Character-pairing criterion for strong Gelfand pairs** over a finite group `G`. -/
theorem isStrongGelfandPair_iff_characterPairing :
    IsStrongGelfandPair G H ↔
      ∀ ψ ∈ TauCeti.irreducibleCharacters ℂ H, ∀ χ ∈ TauCeti.irreducibleCharacters ℂ G,
        ∃ m : ℕ, m ≤ 1 ∧
          (Nat.card G : ℂ)⁻¹ * ∑ g : G, Subgroup.indClassFun H ψ g * χ g⁻¹ = (m : ℂ) := by
  rw [isStrongGelfandPair_iff, and_iff_right (inferInstanceAs (Finite G)),
    FDRep.isStrongGelfandSubgroup_iff_of_finiteIndex]
  constructor
  · intro h ψ hψ χ hχ
    obtain ⟨nW, ρW, hρW, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hψ
    obtain ⟨nV, ρV, hρV, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hχ
    let W : FDRep ℂ H := FDRep.of ρW; let V : FDRep ℂ G := FDRep.of ρV
    have : Simple W := (FDRep.simple_iff_isIrreducible W).mpr (by rw [FDRep.of_ρ']; exact hρW)
    have : Simple V := (FDRep.simple_iff_isIrreducible V).mpr (by rw [FDRep.of_ρ']; exact hρV)
    exact ⟨Module.finrank ℂ (V ⟶ TauCeti.indFDRep W), h W V,
      card_inv_mul_sum_indClassFun_character_eq_finrank H W V⟩
  · intro h W _ V _
    obtain ⟨m, hm1, hpair⟩ := h W.character (FDRep.character_mem_irreducibleCharacters W)
      V.character (FDRep.character_mem_irreducibleCharacters V)
    rw [card_inv_mul_sum_indClassFun_character_eq_finrank H W V] at hpair
    exact (Nat.cast_injective hpair).trans_le hm1

/-- **Hermitian inner-product criterion for strong Gelfand pairs** over a finite group `G`. -/
theorem isStrongGelfandPair_iff_innerProduct_le_one :
    IsStrongGelfandPair G H ↔
      ∀ ψ ∈ TauCeti.irreducibleCharacters ℂ H, ∀ χ ∈ TauCeti.irreducibleCharacters ℂ G,
        ((Nat.card G : ℂ)⁻¹ * ∑ g : G, Subgroup.indClassFun H ψ g * star (χ g)).re ≤ 1 := by
  rw [isStrongGelfandPair_iff_characterPairing]
  refine forall₂_congr fun ψ hψ ↦ forall₂_congr fun χ hχ ↦ ?_
  obtain ⟨nW, ρW, -, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hψ
  obtain ⟨nV, ρV, -, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hχ
  exact exists_pairing_le_one_iff_star_re_le_one H (FDRep.of ρW) rfl (FDRep.of ρV)

/-- **Character-pairing criterion for Gelfand pairs** over a finite group `G`. -/
theorem isGelfandPair_iff_characterPairing :
    IsGelfandPair G H ↔ ∀ χ ∈ TauCeti.irreducibleCharacters ℂ G, ∃ m : ℕ, m ≤ 1 ∧
      (Nat.card G : ℂ)⁻¹ * ∑ g : G, Subgroup.indClassFun H 1 g * χ g⁻¹ = (m : ℂ) := by
  rw [isGelfandPair_iff, and_iff_right (inferInstanceAs (Finite G)),
    FDRep.isGelfandSubgroup_iff_of_finiteIndex, FDRep.isMultiplicityFree_iff]
  let trivH : FDRep ℂ H := FDRep.of (Representation.trivial ℂ H ℂ)
  have htriv_char : trivH.character = (1 : H → ℂ) := funext FDRep.character_of_trivial
  constructor
  · intro h χ hχ
    obtain ⟨nV, ρV, hρV, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hχ
    let V : FDRep ℂ G := FDRep.of ρV
    have : Simple V := (FDRep.simple_iff_isIrreducible V).mpr (by rw [FDRep.of_ρ']; exact hρV)
    exact ⟨Module.finrank ℂ (V ⟶ TauCeti.indFDRep trivH), h V,
      htriv_char ▸ card_inv_mul_sum_indClassFun_character_eq_finrank H trivH V⟩
  · intro h V _
    obtain ⟨m, hm1, hpair⟩ := h V.character (FDRep.character_mem_irreducibleCharacters V)
    rw [← htriv_char, card_inv_mul_sum_indClassFun_character_eq_finrank H trivH V] at hpair
    exact (Nat.cast_injective hpair).trans_le hm1

/-- **Hermitian inner-product criterion for Gelfand pairs** over a finite group `G`. -/
theorem isGelfandPair_iff_innerProduct_le_one :
    IsGelfandPair G H ↔ ∀ χ ∈ TauCeti.irreducibleCharacters ℂ G,
      ((Nat.card G : ℂ)⁻¹ * ∑ g : G, Subgroup.indClassFun H 1 g * star (χ g)).re ≤ 1 := by
  rw [isGelfandPair_iff_characterPairing]; refine forall₂_congr fun χ hχ ↦ ?_
  obtain ⟨nV, ρV, -, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hχ
  exact exists_pairing_le_one_iff_star_re_le_one H (FDRep.of (Representation.trivial ℂ H ℂ))
    (funext FDRep.character_of_trivial) (FDRep.of ρV)
end CharacterCriteria

/-! ### Tower Monotonicity, Isomorphism Invariance, and Abelian Rigidity -/

section StructuralProperties
/-- **Barton–Humphries upward subgroup monotonicity for strong Gelfand pairs**: if `K ≤ H ≤ G` and
`(G, K)` is a strong Gelfand pair, then `(G, H)` is a strong Gelfand pair. -/
theorem IsStrongGelfandPair.mono {G : Type v} [Group G] {K H : Subgroup G} (hKH : K ≤ H)
    (hGK : IsStrongGelfandPair G K) : IsStrongGelfandPair G H := by
  have : Finite G := hGK.1
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact ⟨‹Finite G›, hGK.2.mono hKH⟩

/-- Contrapositive of `Subgroup.IsStrongGelfandPair.mono`. -/
theorem not_isStrongGelfandPair_of_le {G : Type v} [Group G] {K H : Subgroup G} (hKH : K ≤ H)
    (hGH : ¬ IsStrongGelfandPair G H) : ¬ IsStrongGelfandPair G K := fun hGK ↦ hGH (hGK.mono hKH)

/-- Subgroup-predicate contrapositive of `Subgroup.IsStrongGelfandPair.mono`. -/
theorem not_isStrongGelfandSubgroup_of_le {G : Type v} [Group G] {K H : Subgroup G} (hKH : K ≤ H)
    (hH : ¬ H.IsStrongGelfandSubgroup) : ¬ K.IsStrongGelfandSubgroup :=
  not_isStrongGelfandPair_of_le hKH hH

/-- **Upward subgroup monotonicity for Gelfand pairs**: if `K ≤ H ≤ G` and `(G, K)` is a Gelfand
pair, then `(G, H)` is a Gelfand pair. -/
theorem IsGelfandPair.mono {G : Type v} [Group G] {K H : Subgroup G} (hKH : K ≤ H)
    (hGK : IsGelfandPair G K) : IsGelfandPair G H := by
  have : Finite G := hGK.1
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact ⟨‹Finite G›, hGK.2.mono hKH⟩

/-- Contrapositive of `Subgroup.IsGelfandPair.mono`. -/
theorem not_isGelfandPair_of_le {G : Type v} [Group G] {K H : Subgroup G} (hKH : K ≤ H)
    (hGH : ¬ IsGelfandPair G H) : ¬ IsGelfandPair G K := fun hGK ↦ hGH (hGK.mono hKH)

private theorem isStrongGelfandPair_map_of_mulEquiv {G : Type v} {G' : Type w} [Group G] [Group G']
    (e : G ≃* G') {H : Subgroup G} (h : IsStrongGelfandPair G H) :
    IsStrongGelfandPair G' (H.map e.toMonoidHom) := by
  have : Finite G := h.1; have : Finite G' := Finite.of_equiv G e.toEquiv
  rw [isStrongGelfandPair_iff_resFDRep] at h ⊢; intro V' _ W' _
  let eH : H ≃* H.map e.toMonoidHom := Subgroup.equivMapOfInjective H e.toMonoidHom e.injective
  let V : FDRep ℂ G := (Action.res (FGModuleCat ℂ) e.toMonoidHom).obj V'
  let W : FDRep ℂ H := (Action.res (FGModuleCat ℂ) eH.toMonoidHom).obj W'
  have : Simple V := (simple_actionRes_iff_of_surjective e.surjective V').mpr inferInstance
  have : Simple W := (simple_actionRes_iff_of_surjective eH.surjective W').mpr inferInstance
  have hres_eq : (Action.res (FGModuleCat ℂ) eH.toMonoidHom).obj
      (Subgroup.resFDRep (H.map e.toMonoidHom) V') = Subgroup.resFDRep H V := rfl
  rw [← eH.toMonoidHom.finrank_hom_actionRes_of_surjective eH.surjective W'
    (Subgroup.resFDRep (H.map e.toMonoidHom) V'), hres_eq]; exact h V W

/-- **Isomorphism invariance of `Subgroup.IsStrongGelfandPair`.** -/
theorem _root_.MulEquiv.isStrongGelfandPair_map_iff {G : Type v} {G' : Type w} [Group G] [Group G']
    (e : G ≃* G') (H : Subgroup G) :
    IsStrongGelfandPair G' (H.map e.toMonoidHom) ↔ IsStrongGelfandPair G H := by
  refine ⟨fun h' ↦ ?_, isStrongGelfandPair_map_of_mulEquiv e⟩
  have hmap : (H.map e.toMonoidHom).map e.symm.toMonoidHom = H := by ext x; simp
  exact hmap ▸ isStrongGelfandPair_map_of_mulEquiv e.symm h'

private theorem isGelfandPair_map_of_mulEquiv {G : Type v} {G' : Type w} [Group G] [Group G']
    (e : G ≃* G') {H : Subgroup G} (h : IsGelfandPair G H) :
    IsGelfandPair G' (H.map e.toMonoidHom) := by
  have : Finite G := h.1; have : Finite G' := Finite.of_equiv G e.toEquiv
  rw [isGelfandPair_iff_finrank_invariants] at h ⊢; intro V' _
  let eH : H ≃* H.map e.toMonoidHom := Subgroup.equivMapOfInjective H e.toMonoidHom e.injective
  let V : FDRep ℂ G := (Action.res (FGModuleCat ℂ) e.toMonoidHom).obj V'
  have : Simple V := (simple_actionRes_iff_of_surjective e.surjective V').mpr inferInstance
  have hcomp : (V'.ρ.comp (H.map e.toMonoidHom).subtype).comp eH.toMonoidHom =
      V.ρ.comp H.subtype := rfl
  rw [← Representation.invariants_comp_of_surjective (V'.ρ.comp (H.map e.toMonoidHom).subtype)
    eH.toMonoidHom eH.surjective, hcomp]; exact h V

/-- **Isomorphism invariance of `Subgroup.IsGelfandPair`.** -/
theorem _root_.MulEquiv.isGelfandPair_map_iff {G : Type v} {G' : Type w} [Group G] [Group G']
    (e : G ≃* G') (H : Subgroup G) :
    IsGelfandPair G' (H.map e.toMonoidHom) ↔ IsGelfandPair G H := by
  refine ⟨fun h' ↦ ?_, isGelfandPair_map_of_mulEquiv e⟩
  have hmap : (H.map e.toMonoidHom).map e.symm.toMonoidHom = H := by ext x; simp
  exact hmap ▸ isGelfandPair_map_of_mulEquiv e.symm h'

/-- Every subgroup `H` of a finite abelian group `G` forms a strong Gelfand pair `(G, H)`. -/
theorem isStrongGelfandPair_of_isMulCommutative (G : Type v) [Group G] [Finite G]
    [IsMulCommutative G] (H : Subgroup G) : IsStrongGelfandPair G H :=
  ⟨‹Finite G›, FDRep.isStrongGelfandSubgroup_of_isMulCommutative ℂ H⟩

/-- Every subgroup `H` of a finite abelian group `G` forms a Gelfand pair `(G, H)`. -/
theorem isGelfandPair_of_isMulCommutative (G : Type v) [Group G] [Finite G] [IsMulCommutative G]
    (H : Subgroup G) : IsGelfandPair G H :=
  (isStrongGelfandPair_of_isMulCommutative G H).isGelfandPair

/-- **Trivial-subgroup criterion for Gelfand pairs**: `(G, ⊥)` is a Gelfand pair iff `G` is
abelian. -/
theorem isGelfandPair_bot_iff_isMulCommutative (G : Type v) [Group G] [Finite G] :
    IsGelfandPair G ⊥ ↔ IsMulCommutative G := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isGelfandPair_of_isMulCommutative G ⊥⟩
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [isGelfandPair_iff_finrank_invariants] at h
  refine (TauCeti.isMulCommutative_iff_forall_characterDegree_eq_one (k := ℂ) (G := G)).mpr
    fun i ↦ ?_
  let V : FDRep ℂ G := FDRep.of (TauCeti.irreducibleRepresentation ℂ (G := G) i)
  have : Simple V :=
    (FDRep.simple_iff_isIrreducible V).mpr (by rw [FDRep.of_ρ']; exact inferInstance)
  have hinv_top : Representation.invariants (V.ρ.comp (⊥ : Subgroup G).subtype) = ⊤ := by
    ext v; simp only [Representation.mem_invariants, Submodule.mem_top, iff_true]
    intro x; obtain rfl : x = 1 := Subsingleton.elim x 1; simp
  have hle := h V; rw [hinv_top, finrank_top] at hle
  have hrank : Module.finrank ℂ V = TauCeti.characterDegree ℂ (G := G) i := by
    change Module.finrank ℂ (Fin (TauCeti.characterDegree ℂ i) → ℂ) = _; rw [Module.finrank_fin_fun]
  have hpos := TauCeti.characterDegree_pos ℂ (G := G) i; omega

/-- **Trivial-subgroup criterion for strong Gelfand pairs**: `(G, ⊥)` is a strong Gelfand pair iff
`G` is abelian. -/
theorem isStrongGelfandPair_bot_iff_isMulCommutative (G : Type v) [Group G] [Finite G] :
    IsStrongGelfandPair G ⊥ ↔ IsMulCommutative G :=
  ⟨fun h ↦ (isGelfandPair_bot_iff_isMulCommutative G).mp h.isGelfandPair,
    fun _ ↦ isStrongGelfandPair_of_isMulCommutative G ⊥⟩
end StructuralProperties

/-! ### Part 3: Classification for Index-Two Inverted Abelian / Cyclic Subgroups & `S₃` Witnesses -/

section IndexTwoInvertedClassification
private noncomputable def actionResBiprodIso {k : Type u} {G : Type v} {H : Type w} [Field k]
    [Group G] [Group H] (φ : H →* G) (X Y : FDRep k G) :
    (Action.res (FGModuleCat k) φ).obj (X ⊞ Y) ≅
      (Action.res (FGModuleCat k) φ).obj X ⊞ (Action.res (FGModuleCat k) φ).obj Y := by
  have hadd {U V : FDRep k G} (u v : U ⟶ V) :
      (Action.res (FGModuleCat k) φ).map (u + v) =
        (Action.res (FGModuleCat k) φ).map u + (Action.res (FGModuleCat k) φ).map v := rfl
  have hzero {U V : FDRep k G} : (Action.res (FGModuleCat k) φ).map (0 : U ⟶ V) = 0 := rfl
  refine ⟨biprod.lift ((Action.res (FGModuleCat k) φ).map biprod.fst)
      ((Action.res (FGModuleCat k) φ).map biprod.snd),
    biprod.desc ((Action.res (FGModuleCat k) φ).map biprod.inl)
      ((Action.res (FGModuleCat k) φ).map biprod.inr), ?_, ?_⟩
  · simp only [biprod.lift_desc, ← Functor.map_comp, ← hadd, biprod.total]
    exact (Action.res (FGModuleCat k) φ).map_id (X ⊞ Y)
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [← Functor.map_comp, hzero]

private theorem resFDRep_indFDRep_ofLinearCharacter_iso_biprod {G : Type} [Group G]
    {N : Subgroup G} [N.FiniteIndex] (hindex : N.index = 2) {s : G} (hs : s ∉ N)
    (hinv : ∀ x ∈ N, s * x * s⁻¹ = x⁻¹) {H : Subgroup G} (hHN : H ≤ N) (ψ : N →* ℂˣ) :
    Nonempty (H.resFDRep (TauCeti.indFDRep (FDRep.ofLinearCharacter ψ)) ≅
      FDRep.ofLinearCharacter (ψ.comp (Subgroup.inclusion hHN)) ⊞
        FDRep.ofLinearCharacter (ψ⁻¹.comp (Subgroup.inclusion hHN))) := by
  let _ : N.Normal := Subgroup.normal_of_index_eq_two hindex
  obtain ⟨eN⟩ := TauCeti.resFDRep_indFDRep_iso_biprod_conjNormal_of_index_two hindex hs
    (FDRep.ofLinearCharacter ψ)
  have hconj : TauCeti.conjNormalFDRep s⁻¹ (FDRep.ofLinearCharacter ψ) =
      FDRep.ofLinearCharacter ψ⁻¹ := by
    rw [TauCeti.conjNormalFDRep_ofLinearCharacter, inv_inv]
    refine congrArg FDRep.ofLinearCharacter (MonoidHom.ext fun y ↦ ?_)
    have hy : MulAut.conjNormal s y = y⁻¹ :=
      Subtype.ext (by rw [MulAut.conjNormal_apply]; exact hinv y y.property)
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hy, map_inv, MonoidHom.inv_apply]
  let F := Action.res (FGModuleCat ℂ) (Subgroup.inclusion hHN)
  have hcomp : F.obj (N.resFDRep (TauCeti.indFDRep (FDRep.ofLinearCharacter ψ))) =
      H.resFDRep (TauCeti.indFDRep (FDRep.ofLinearCharacter ψ)) := rfl
  let e1 : H.resFDRep (TauCeti.indFDRep (FDRep.ofLinearCharacter ψ)) ≅
      F.obj (FDRep.ofLinearCharacter ψ ⊞ FDRep.ofLinearCharacter ψ⁻¹) :=
    eqToIso hcomp.symm ≪≫ F.mapIso (eN ≪≫ biprod.mapIso (Iso.refl _) (eqToIso hconj))
  exact ⟨e1 ≪≫ actionResBiprodIso (Subgroup.inclusion hHN) _ _ ≪≫
    biprod.mapIso (eqToIso (FDRep.actionRes_obj_ofLinearCharacter _ _))
      (eqToIso (FDRep.actionRes_obj_ofLinearCharacter _ _))⟩

private theorem isMultiplicityFree_resFDRep_of_ext {G : Type} [Group G] {N K : Subgroup G}
    {B₁ B₂ V : FDRep ℂ G} {ψ : N →* ℂˣ} (eRes₁ : N.resFDRep B₁ ≅ FDRep.ofLinearCharacter ψ)
    (eRes₂ : N.resFDRep B₂ ≅ FDRep.ofLinearCharacter ψ)
    (hV : Nonempty (B₁ ≅ V) ∨ Nonempty (B₂ ≅ V)) :
    (Subgroup.resFDRep K V).IsMultiplicityFree := by
  have hdimV : Module.finrank ℂ V = 1 := by
    cases hV with
    | inl h1 =>
      obtain ⟨eV⟩ := h1; rw [← (FDRep.isoToLinearEquiv eV).finrank_eq]
      exact (FDRep.isoToLinearEquiv eRes₁).finrank_eq.trans (FDRep.finrank_ofLinearCharacter ψ)
    | inr h2 =>
      obtain ⟨eV⟩ := h2; rw [← (FDRep.isoToLinearEquiv eV).finrank_eq]
      exact (FDRep.isoToLinearEquiv eRes₂).finrank_eq.trans (FDRep.finrank_ofLinearCharacter ψ)
  exact FDRep.isMultiplicityFree_of_finrank_le_one (by change Module.finrank ℂ V ≤ 1; omega)

/-- **Non-contained subgroups for index-two inverted subgroups.** Let `G` be a finite group, `N ≤ G`
a subgroup of index `2`, and `s ∉ N` an element inverting `N` under conjugation
(`∀ x ∈ N, s * x * s⁻¹ = x⁻¹`). Then every subgroup `H ≤ G` with `¬ H ≤ N` forms a strong Gelfand
pair `(G, H)`. -/
theorem isStrongGelfandPair_of_not_le_of_index_two_conj_eq_inv {G : Type} [Group G] [Finite G]
    {N : Subgroup G} (hindex : N.index = 2) {s : G} (hs : s ∉ N)
    (hinv : ∀ x ∈ N, s * x * s⁻¹ = x⁻¹) {H : Subgroup G} (hHN : ¬ H ≤ N) :
    IsStrongGelfandPair G H := by
  classical
  have : IsMulCommutative N := TauCeti.isMulCommutative_of_conj_eq_inv hinv
  let _ : N.Normal := Subgroup.normal_of_index_eq_two hindex
  obtain ⟨x, hxH, hxN⟩ : ∃ x ∈ H, x ∉ N := by by_contra! hall; exact hHN hall
  let K : Subgroup G := Subgroup.zpowers x; let K₀ : Subgroup K := N.subgroupOf K
  have hK₀_idx : K₀.index = 2 := Subgroup.index_eq_two_of_mul_mem
    (fun a b ha hb ↦ Subgroup.mem_subgroupOf.mpr <|
      (Subgroup.mul_mem_iff_of_index_two hindex).mpr (iff_of_false ha hb))
    (a := ⟨x, Subgroup.mem_zpowers x⟩) hxN
  refine IsStrongGelfandPair.mono (Subgroup.zpowers_le.mpr hxH) ?_
  rw [isStrongGelfandPair_iff_resFDRep]; intro V _
  have : Nontrivial V := (FDRep.isIrreducible_of_simple V).nontrivial
  obtain ⟨A, _, hLies⟩ := exists_simple_liesOver V N.subtype
  obtain ⟨ψ, ⟨eA⟩⟩ := exists_iso_ofLinearCharacter_of_isMulCommutative A
  have hLiesψ : V.LiesOver N.subtype (FDRep.ofLinearCharacter ψ) := hLies.of_iso_right eA
  rcases TauCeti.index_two_dichotomy (k := ℂ) hindex (FDRep.ofLinearCharacter ψ) with
    ⟨-, B₁, B₂, -, -, ⟨eRes₁⟩, ⟨eRes₂⟩, -, -, -, hclass⟩ | ⟨-, -, hclass⟩
  · exact isMultiplicityFree_resFDRep_of_ext eRes₁ eRes₂ ((hclass V).mp hLiesψ)
  · obtain ⟨eV⟩ := (hclass V).mp hLiesψ
    intro W _
    have : IsCyclic K := Subgroup.isCyclic_zpowers x
    let _ : CommGroup K := IsCyclic.commGroup
    obtain ⟨μ, ⟨eW⟩⟩ := exists_iso_ofLinearCharacter_of_isMulCommutative W
    rw [(Linear.homCongr ℂ eW ((Action.res (FGModuleCat ℂ) K.subtype).mapIso eV.symm)).finrank_eq]
    let _ : Fintype K := Fintype.ofFinite K
    let _ : Invertible (Nat.card K : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    let _ : Invertible (Nat.card K₀ : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    let φK₀ : K₀ →* N :=
      { toFun y := ⟨(y : G), Subgroup.mem_subgroupOf.mp y.property⟩, map_one' := rfl,
        map_mul' _ _ := rfl }
    let ψ₁ : K₀ →* ℂˣ := ψ.comp φK₀; let ψ₂ : K₀ →* ℂˣ := ψ⁻¹.comp φK₀
    let μ₀ : K₀ →* ℂˣ := μ.comp K₀.subtype
    let Vψ := TauCeti.indFDRep (FDRep.ofLinearCharacter ψ)
    have hpairK := (TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank
      (Subgroup.resFDRep K Vψ) (FDRep.ofLinearCharacter μ)).symm.trans
      (TauCeti.ClassFunction.characterPairing_ofFDRep _ _)
    have hpair₁ := (TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank
      (FDRep.ofLinearCharacter ψ₁) (FDRep.ofLinearCharacter μ₀)).symm.trans
      (TauCeti.ClassFunction.characterPairing_ofFDRep _ _)
    have hpair₂ := (TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank
      (FDRep.ofLinearCharacter ψ₂) (FDRep.ofLinearCharacter μ₀)).symm.trans
      (TauCeti.ClassFunction.characterPairing_ofFDRep _ _)
    have hsum_split :
        ∑ k : K, (Subgroup.resFDRep K Vψ).character k *
            (FDRep.ofLinearCharacter μ).character k⁻¹ =
          (∑ y : K₀, (FDRep.ofLinearCharacter ψ₁).character y *
              (FDRep.ofLinearCharacter μ₀).character y⁻¹) +
            ∑ y : K₀, (FDRep.ofLinearCharacter ψ₂).character y *
              (FDRep.ofLinearCharacter μ₀).character y⁻¹ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr_set (K₀ : Set K)
        (fun k ↦ (Subgroup.resFDRep K Vψ).character k * (FDRep.ofLinearCharacter μ).character k⁻¹)
        (fun y ↦ (FDRep.ofLinearCharacter ψ₁).character y *
            (FDRep.ofLinearCharacter μ₀).character y⁻¹ +
          (FDRep.ofLinearCharacter ψ₂).character y *
            (FDRep.ofLinearCharacter μ₀).character y⁻¹)
        (fun k hk ↦ by
          have hkN : (k : G) ∈ N := Subgroup.mem_subgroupOf.mp hk
          have hval := TauCeti.character_indFDRep_ofLinearCharacter_eq_add_inv_of_mem_of_conj_eq_inv
            hindex hs hinv ψ hkN
          have hphi : φK₀ ⟨k, hk⟩ = ⟨(k : G), hkN⟩ := rfl
          simp only [FDRep.character_actionRes, Subgroup.coe_subtype, FDRep.char_ofLinearCharacter,
            ψ₁, ψ₂, μ₀, MonoidHom.comp_apply, MonoidHom.inv_apply, Subgroup.coe_inv]
          change (TauCeti.indFDRep (FDRep.ofLinearCharacter ψ)).character (k : G) * (μ k⁻¹ : ℂ) = _
          rw [hphi, ← add_mul]; exact congrArg (· * _) hval)
        (fun k hk ↦ by
          have hkN : (k : G) ∉ N := hk
          have hval := TauCeti.character_indFDRep_eq_zero_of_notMem_of_index_two
            hindex (FDRep.ofLinearCharacter ψ) hkN
          rw [FDRep.character_actionRes, Subgroup.coe_subtype]
          change (TauCeti.indFDRep (FDRep.ofLinearCharacter ψ)).character (k : G) * _ = 0
          rw [hval, zero_mul])
    have hcardK : (Nat.card K : ℂ) = (Nat.card K₀ : ℂ) * 2 := by
      have hm := K₀.card_mul_index; rw [hK₀_idx] at hm; exact_mod_cast hm.symm
    have hK₀_ne : (Nat.card K₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hmul2 : ((Module.finrank ℂ (FDRep.ofLinearCharacter μ ⟶ Subgroup.resFDRep K Vψ) * 2 :
        ℕ) : ℂ) = ((Module.finrank ℂ (FDRep.ofLinearCharacter μ₀ ⟶ FDRep.ofLinearCharacter ψ₁) +
          Module.finrank ℂ (FDRep.ofLinearCharacter μ₀ ⟶ FDRep.ofLinearCharacter ψ₂) : ℕ) : ℂ) := by
      push_cast; rw [hpairK, hpair₁, hpair₂, hsum_split, hcardK]; field_simp [hK₀_ne]
    have hnat := Nat.cast_injective hmul2
    have hm1 := FDRep.isMultiplicityFree_of_simple (FDRep.ofLinearCharacter ψ₁)
      (FDRep.ofLinearCharacter μ₀)
    have hm2 := FDRep.isMultiplicityFree_of_simple (FDRep.ofLinearCharacter ψ₂)
      (FDRep.ofLinearCharacter μ₀)
    change Module.finrank ℂ (FDRep.ofLinearCharacter μ ⟶ Subgroup.resFDRep K Vψ) ≤ 1; omega

/-- **Contained-subgroup character criterion for index-two inverted subgroups.** Let `G` be a finite
group, `N ≤ G` a subgroup of index `2`, `s ∉ N` an element inverting `N` under conjugation, and
`H ≤ N`. Then `(G, H)` is a strong Gelfand pair if and only if every linear character
`ψ : N →* ℂˣ` satisfying `ψ(h)^2 = 1` on `H` satisfies `ψ(y)^2 = 1` on all of `N`. -/
theorem isStrongGelfandPair_iff_of_le_of_index_two_conj_eq_inv {G : Type} [Group G] [Finite G]
    {N : Subgroup G} (hindex : N.index = 2) {s : G} (hs : s ∉ N)
    (hinv : ∀ x ∈ N, s * x * s⁻¹ = x⁻¹) {H : Subgroup G} (hHN : H ≤ N) :
    IsStrongGelfandPair G H ↔
      ∀ ψ : N →* ℂˣ, (∀ h : H, ψ ⟨(h : G), hHN h.property⟩ ^ 2 = 1) → ∀ y : N, ψ y ^ 2 = 1 := by
  have : IsMulCommutative N := TauCeti.isMulCommutative_of_conj_eq_inv hinv
  let _ : N.Normal := Subgroup.normal_of_index_eq_two hindex
  let _ : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have hsq_iff : ∀ u : ℂˣ, u ^ 2 = 1 ↔ u = u⁻¹ := fun u ↦ by rw [sq, mul_eq_one_iff_eq_inv]
  constructor
  · intro hGH ψ hψH y; by_contra hy_ne
    have : Simple (TauCeti.indFDRep (FDRep.ofLinearCharacter ψ)) :=
      (TauCeti.simple_indFDRep_ofLinearCharacter_iff_of_conj_eq_inv hindex hs hinv ψ).mpr
        ⟨y, hy_ne⟩
    have hmf := (isStrongGelfandPair_iff_resFDRep H).mp hGH
      (TauCeti.indFDRep (FDRep.ofLinearCharacter ψ))
    obtain ⟨eIso⟩ := resFDRep_indFDRep_ofLinearCharacter_iso_biprod hindex hs hinv hHN ψ
    have hne := (FDRep.isMultiplicityFree_biprod_ofLinearCharacter_iff _ _).mp (hmf.of_iso eIso)
    exact hne (MonoidHom.ext fun h ↦ (hsq_iff (ψ ⟨(h : G), hHN h.property⟩)).mp (hψH h))
  · intro hcrit; rw [isStrongGelfandPair_iff_resFDRep]; intro V _
    have : Nontrivial V := (FDRep.isIrreducible_of_simple V).nontrivial
    obtain ⟨A, _, hLies⟩ := exists_simple_liesOver V N.subtype
    obtain ⟨ψ, ⟨eA⟩⟩ := exists_iso_ofLinearCharacter_of_isMulCommutative A
    have hLiesψ : V.LiesOver N.subtype (FDRep.ofLinearCharacter ψ) := hLies.of_iso_right eA
    rcases TauCeti.index_two_dichotomy (k := ℂ) hindex (FDRep.ofLinearCharacter ψ) with
      ⟨-, B₁, B₂, -, -, ⟨eRes₁⟩, ⟨eRes₂⟩, -, -, -, hclass⟩ | ⟨-, hSimpleInd, hclass⟩
    · exact isMultiplicityFree_resFDRep_of_ext eRes₁ eRes₂ ((hclass V).mp hLiesψ)
    · obtain ⟨eV⟩ := (hclass V).mp hLiesψ
      obtain ⟨y, hy_ne⟩ :=
        (TauCeti.simple_indFDRep_ofLinearCharacter_iff_of_conj_eq_inv hindex hs hinv ψ).mp
          hSimpleInd
      have hnot_all : ¬ ∀ h : H, ψ ⟨(h : G), hHN h.property⟩ ^ 2 = 1 :=
          fun hall ↦ hy_ne (hcrit ψ hall y)
      push Not at hnot_all; obtain ⟨h₀, hh₀⟩ := hnot_all
      have hne_comp : ψ.comp (Subgroup.inclusion hHN) ≠ ψ⁻¹.comp (Subgroup.inclusion hHN) :=
        fun heq ↦ hh₀ ((hsq_iff _).mpr (DFunLike.congr_fun heq h₀))
      obtain ⟨eIso⟩ := resFDRep_indFDRep_ofLinearCharacter_iso_biprod hindex hs hinv hHN ψ
      have hmf := (FDRep.isMultiplicityFree_biprod_ofLinearCharacter_iff _ _).mpr hne_comp
      exact (hmf.of_iso eIso.symm).of_iso ((Action.res (FGModuleCat ℂ) H.subtype).mapIso eV)

/-- **Arithmetic index-parity classification for cyclic index-two inverted subgroups.** Let `G` be a
finite group, `N ≤ G` a cyclic subgroup of index `2`, `s ∉ N` an element inverting `N` under
conjugation, and `H ≤ N`. Then `(G, H)` is a strong Gelfand pair if and only if `H = N` or
`(H.relIndex N = 2 ∧ Odd (Nat.card H))`. -/
theorem isStrongGelfandPair_iff_of_le_cyclic_of_index_two_conj_eq_inv {G : Type} [Group G]
    [Finite G] {N : Subgroup G} (hindex : N.index = 2) [IsCyclic N] {s : G} (hs : s ∉ N)
    (hinv : ∀ x ∈ N, s * x * s⁻¹ = x⁻¹) {H : Subgroup G} (hHN : H ≤ N) :
    IsStrongGelfandPair G H ↔ H = N ∨ (H.relIndex N = 2 ∧ Odd (Nat.card H)) := by
  rw [isStrongGelfandPair_iff_of_le_of_index_two_conj_eq_inv hindex hs hinv hHN]
  set M : ℕ := Nat.card N; let H' : Subgroup N := H.subgroupOf N
  set d : ℕ := Nat.card H; set q : ℕ := H.relIndex N
  have hM_pos : 0 < M := Nat.card_pos; have hd_pos : 0 < d := Nat.card_pos
  have hcard_H' : Nat.card H' = d := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHN).toEquiv
  have hdq : d * q = M := hcard_H' ▸ H'.card_mul_index
  have hq_pos : 0 < q := by
    by_contra hq0; have hq_eq : q = 0 := by omega
    rw [hq_eq, mul_zero] at hdq; omega
  have hH_eq_N_iff : H = N ↔ q = 1 := by
    change H = N ↔ H'.index = 1; rw [Subgroup.index_eq_one]
    exact ⟨fun h ↦ by subst h; ext y; simp [H'], fun h ↦
      le_antisymm hHN fun x hx ↦ Subgroup.mem_subgroupOf.mp (h ▸ Subgroup.mem_top (⟨x, hx⟩ : N))⟩
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := N)
  have hord_g₀ : orderOf g₀ = M := orderOf_eq_card_of_forall_mem_zpowers hg₀
  have hg₀_q_mem : g₀ ^ q ∈ H' := by
    have hq_card : Nat.card (N ⧸ H') = q := Subgroup.index_eq_card H'
    have hpow : (QuotientGroup.mk g₀ : N ⧸ H') ^ q = 1 := by
      let _ : Fintype (N ⧸ H') := Fintype.ofFinite (N ⧸ H')
      rw [← hq_card, Nat.card_eq_fintype_card]; exact pow_card_eq_one
    rw [← QuotientGroup.mk_pow] at hpow; exact (QuotientGroup.eq_one_iff _).mp hpow
  have hH'_eq_zpowers : H' = Subgroup.zpowers (g₀ ^ q) := by
    have hcard_Z : Nat.card (Subgroup.zpowers (g₀ ^ q)) = d := by
      rw [Nat.card_zpowers, orderOf_pow, hord_g₀,
        Nat.gcd_eq_right ⟨d, hdq.symm.trans (mul_comm d q)⟩, ← hdq, Nat.mul_div_cancel _ hq_pos]
    exact (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hg₀_q_mem)
      (by rw [hcard_Z, hcard_H'])).symm
  have hexp : ∀ y : N, ∃ n : ℤ, g₀ ^ n = y := fun y ↦ Subgroup.mem_zpowers_iff.mp (hg₀ y)
  have hmk_hom : ∀ (z : ℂˣ), z ^ M = 1 → ∃ ψ : N →* ℂˣ, ψ g₀ = z := fun z hz ↦ by
    have hwd : ∀ n₁ n₂ : ℤ, g₀ ^ n₁ = g₀ ^ n₂ → z ^ n₁ = z ^ n₂ := fun n₁ n₂ heq ↦ by
      have hsub : g₀ ^ (n₁ - n₂) = 1 := by rw [zpow_sub, heq, mul_inv_cancel]
      obtain ⟨c, hc⟩ := orderOf_dvd_iff_zpow_eq_one.mpr hsub; rw [hord_g₀] at hc
      have hzsub : z ^ (n₁ - n₂) = 1 := by rw [hc, zpow_mul, zpow_natCast, hz, one_zpow]
      exact mul_inv_eq_one.mp (by rwa [zpow_sub] at hzsub)
    exact ⟨{ toFun := fun y ↦ z ^ (hexp y).choose
             map_one' := by simpa using hwd _ 0 ((hexp 1).choose_spec.trans (zpow_zero g₀).symm)
             map_mul' := fun x y ↦ by
               rw [hwd _ ((hexp x).choose + (hexp y).choose) ((hexp (x * y)).choose_spec.trans
                 (by rw [zpow_add, (hexp x).choose_spec, (hexp y).choose_spec])), zpow_add] },
      by simpa using hwd (hexp g₀).choose 1 ((hexp g₀).choose_spec.trans (zpow_one g₀).symm)⟩
  have hzpow_sq : ∀ (u : ℂˣ) (m : ℤ), (u ^ m) ^ 2 = (u ^ 2) ^ m := fun u m ↦ by
    rw [← zpow_natCast _ 2, ← zpow_mul, mul_comm m (2 : ℕ), zpow_mul, zpow_natCast]
  have hchar_iff :
      (∀ ψ : N →* ℂˣ, (∀ h : H, ψ ⟨(h : G), hHN h.property⟩ ^ 2 = 1) → ∀ y : N, ψ y ^ 2 = 1) ↔
        ∀ z : ℂˣ, z ^ M = 1 → z ^ (2 * q) = 1 → z ^ 2 = 1 := by
    refine ⟨fun hcrit z hzM hz2q ↦ ?_, fun hz ψ hψH y ↦ ?_⟩
    · obtain ⟨ψ, rfl⟩ := hmk_hom z hzM; refine hcrit ψ (fun h ↦ ?_) g₀
      have hh' : (⟨(h : G), hHN h.property⟩ : N) ∈ H' := Subgroup.mem_subgroupOf.mpr h.property
      rw [hH'_eq_zpowers, Subgroup.mem_zpowers_iff] at hh'; obtain ⟨m, hm⟩ := hh'
      have hsq_q : (ψ (g₀ ^ q)) ^ 2 = 1 := by rw [map_pow, ← pow_mul, mul_comm q 2]; exact hz2q
      rw [← hm, map_zpow, hzpow_sq, hsq_q, one_zpow]
    · obtain ⟨m, rfl⟩ := hexp y
      have hzM : (ψ g₀) ^ M = 1 := by rw [← map_pow, ← hord_g₀, pow_orderOf_eq_one, map_one]
      have hh_mem : ((g₀ ^ q : N) : G) ∈ H := Subgroup.mem_subgroupOf.mp hg₀_q_mem
      have hsq := hψH ⟨((g₀ ^ q : N) : G), hh_mem⟩
      have hsub : (⟨((g₀ ^ q : N) : G), hHN hh_mem⟩ : N) = g₀ ^ q := rfl
      rw [hsub, map_pow, ← pow_mul, mul_comm q 2] at hsq
      rw [map_zpow, hzpow_sq, hz (ψ g₀) hzM hsq, one_zpow]
  rw [hchar_iff, hH_eq_N_iff]; refine ⟨fun hz ↦ ?_, ?_⟩
  · let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / M)
    have hprim : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M hM_pos.ne'
    let u₀ : ℂˣ := Units.mk0 ζ (hprim.ne_zero hM_pos.ne')
    have hprim_u : IsPrimitiveRoot u₀ M := IsPrimitiveRoot.coe_units_iff.mp hprim
    have hz1M : (u₀ ^ d) ^ M = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hprim_u.pow_eq_one, one_pow]
    have hmul : d * (2 * q) = M * 2 := by rw [← hdq]; ring
    have hz1_2q : (u₀ ^ d) ^ (2 * q) = 1 := by
      rw [← pow_mul, hmul, pow_mul, hprim_u.pow_eq_one, one_pow]
    have hdvd1 := (hprim_u.pow_eq_one_iff_dvd (d * 2)).mp
      (by rw [pow_mul]; exact hz (u₀ ^ d) hz1M hz1_2q)
    rw [← hdq] at hdvd1
    have hle : q ≤ 2 := Nat.le_of_dvd (by omega) ((Nat.mul_dvd_mul_iff_left hd_pos).mp hdvd1)
    rcases (show q = 1 ∨ q = 2 by omega) with hq1 | hq2
    · exact Or.inl hq1
    · refine Or.inr ⟨hq2, ?_⟩; by_contra hnot_odd
      obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hnot_odd
      have hd_eq : d = 2 * t := by omega
      have hM_eq : M = 4 * t := by rw [← hdq, hd_eq, hq2]; ring
      have hz2M : (u₀ ^ t) ^ M = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hprim_u.pow_eq_one, one_pow]
      have hz2_4 : (u₀ ^ t) ^ (2 * q) = 1 := by
        rw [hq2, show 2 * 2 = 4 from rfl, ← pow_mul, mul_comm t 4, ← hM_eq, hprim_u.pow_eq_one]
      have hdvd2 := (hprim_u.pow_eq_one_iff_dvd (t * 2)).mp
        (by rw [pow_mul]; exact hz (u₀ ^ t) hz2M hz2_4)
      rw [hM_eq] at hdvd2; have hle2 : 4 * t ≤ t * 2 := Nat.le_of_dvd (by omega) hdvd2; omega
  · rintro (hq1 | ⟨hq2, t, hd_odd⟩) z hzM hz2q
    · rwa [hq1, mul_one] at hz2q
    · have hM_odd : M = 4 * t + 2 := by rw [← hdq, hd_odd, hq2]; ring
      have hz4 : z ^ 4 = 1 := by rwa [hq2] at hz2q
      rw [hM_odd, pow_add, pow_mul, hz4, one_pow, one_mul] at hzM; exact hzM

/-! ### Domain-Authentic Witnesses on `Equiv.Perm (Fin 3)` -/

private theorem swap01_notMem_alternatingGroup_fin_three :
    Equiv.swap (0 : Fin 3) 1 ∉ alternatingGroup (Fin 3) := by
  rw [Equiv.Perm.mem_alternatingGroup]; decide

private theorem swap01_conj_eq_inv_alternatingGroup_fin_three :
    ∀ x ∈ alternatingGroup (Fin 3),
      Equiv.swap (0 : Fin 3) 1 * x * (Equiv.swap (0 : Fin 3) 1)⁻¹ = x⁻¹ := by
  intro x hx; revert hx; revert x; simp only [Equiv.Perm.mem_alternatingGroup]; decide

/-- `(S₃, A₃)` (`(Equiv.Perm (Fin 3), alternatingGroup (Fin 3))`) is a strong Gelfand pair. -/
theorem isStrongGelfandPair_perm_fin_three_alternating :
    IsStrongGelfandPair (Equiv.Perm (Fin 3)) (alternatingGroup (Fin 3)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsCyclic (alternatingGroup (Fin 3)) :=
    isCyclic_of_prime_card TauCeti.card_alternatingGroup_fin_three
  exact (isStrongGelfandPair_iff_of_le_cyclic_of_index_two_conj_eq_inv
    alternatingGroup.index_eq_two swap01_notMem_alternatingGroup_fin_three
    swap01_conj_eq_inv_alternatingGroup_fin_three le_rfl).mpr (Or.inl rfl)

/-- `(S₃, ⟨(0 1)⟩)` (`(Equiv.Perm (Fin 3), Subgroup.zpowers (Equiv.swap 0 1))`) is a strong
Gelfand pair. -/
theorem isStrongGelfandPair_perm_fin_three_swap :
    IsStrongGelfandPair (Equiv.Perm (Fin 3)) (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) :=
  isStrongGelfandPair_of_not_le_of_index_two_conj_eq_inv
    alternatingGroup.index_eq_two swap01_notMem_alternatingGroup_fin_three
    swap01_conj_eq_inv_alternatingGroup_fin_three
    fun hle ↦ swap01_notMem_alternatingGroup_fin_three (hle (Subgroup.mem_zpowers _))

/-- `(S₃, ⊥)` (`(Equiv.Perm (Fin 3), ⊥)`) is *not* a Gelfand pair, because `S₃` is nonabelian. -/
theorem not_isGelfandPair_perm_fin_three_bot :
    ¬ IsGelfandPair (Equiv.Perm (Fin 3)) ⊥ := by
  rw [isGelfandPair_bot_iff_isMulCommutative]; intro hcomm
  have hne : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
      Equiv.swap 1 2 * Equiv.swap (0 : Fin 3) 1 := by decide
  exact hne (mul_comm' _ _)

/-- `(S₃, ⊥)` is *not* a strong Gelfand pair. -/
theorem not_isStrongGelfandPair_perm_fin_three_bot :
    ¬ IsStrongGelfandPair (Equiv.Perm (Fin 3)) ⊥ :=
  fun h ↦ not_isGelfandPair_perm_fin_three_bot h.isGelfandPair
end IndexTwoInvertedClassification

end Subgroup
