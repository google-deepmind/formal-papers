/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Lattice.ResiduatedSpectrum.Basic
public import PaperLib.Topology.Category.DirectedInverseLimit
public import Mathlib.Order.DirectedInverseSystem

/-!
# Subdirect Products and Directed Inverse Limits of Residuated Lattices

This module formalizes subdirect embeddings and subdirect products of bounded commutative integral
residuated lattices, proves the filter-intersection characterization of subdirect products
(`isRLSubdirectProduct_iff_exists_filters`), and constructs the coordinatewise bounded commutative
integral residuated lattice structure, projection homomorphisms, and cofinal restriction
isomorphism (`Topology.DirectedInverseLimit.cofinalRLIso`) on directed inverse limits. All results
are proved unconditionally under standard Lean axioms.

## Main definitions

- `IsRLSubdirectEmbedding`, `IsRLSubdirectProduct`: subdirect embeddings and subdirect products of
  bounded commutative residuated lattices.
- `RLInverseSystem`: inverse systems of bounded commutative residuated lattices whose transition
  maps satisfy `IsRLHom`.
- `Topology.DirectedInverseLimit.instLattice`, `Topology.DirectedInverseLimit.instBoundedOrder`,
  `Topology.DirectedInverseLimit.instCommResiduatedLattice`,
  `Topology.DirectedInverseLimit.instIsIntegralResiduated`,
  `Topology.DirectedInverseLimit.projRLHom`, `Topology.DirectedInverseLimit.cofinalRLIso`:
  bounded commutative integral residuated lattice structure, coordinate projection homomorphisms,
  and cofinal restriction isomorphism on `Topology.DirectedInverseLimit`.

## Main results

- `isRLSubdirectProduct_iff_exists_filters`: characterization of subdirect products via filter
  families `F : ι → RLFilter L` satisfying `⨅ i, F i = ⊥` and `QuotientRL (F i).toCon ≃ Q i`.
- `RLInverseSystem.of_rlHom`: constructor for `RLInverseSystem` from a functorial family of
  `RLHom`s.
- `Topology.DirectedInverseLimit.cofinalRLIso_symm_apply_of_le`: coordinate evaluation of the
  inverse of `cofinalRLIso` at any cofinal upper bound.
- `isRLSubdirectProduct_bool_prod_bool`, `not_isRLSubdirectProduct_bool_prod_unit_bool`,
  `exists_cofinalRLIso_nat_even_bool`: positive and negative witnesses on `Bool` and `ℕ`.

## References

- G. Birkhoff, *Subdirect unions in universal algebra*, Bull. Amer. Math. Soc. **50** (1944),
  764–768, `doi:10.1090/s0002-9904-1944-08235-9`.
- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in
  Mathematics **78**, Springer-Verlag, New York, 1981, `doi:10.1007/978-1-4613-8130-3`.
- N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Studies in Logic and the Foundations of Mathematics **151**, Elsevier,
  Amsterdam, 2007, `doi:10.1016/s0049-237x(07)x8002-9`.
- G. Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  `doi:10.1007/978-3-0348-0018-1`, `ISBN 978-3-0348-0018-1`.
* Jiang Yang, Pengfei He, Juntao Wang, *On profiniteness and Hausdorffness of topological
  residuated lattices*, arXiv:2302.11333 (2023) (source licensed under CC BY 4.0).
-/

public section

section SubdirectAndInverseLimits

open ResiduatedLattice

/-- A homomorphism `e : RLHom L (∀ i, Q i)` is a subdirect embedding if it is injective and
every coordinate projection `(RLHom.proj Q i).comp e` is surjective. -/
@[expose] def IsRLSubdirectEmbedding {L : Type*} {ι : Type*} {Q : ι → Type*}
    [CommResiduatedLattice L] [BoundedOrder L]
    [∀ i, CommResiduatedLattice (Q i)] [∀ i, BoundedOrder (Q i)]
    (e : RLHom L (∀ i, Q i)) : Prop :=
  Function.Injective e ∧ ∀ i : ι, Function.Surjective ((RLHom.proj Q i).comp e)

/-- Characterization of `IsRLSubdirectEmbedding e` by injectivity and coordinate surjectivity. -/
@[simp, grind =] lemma isRLSubdirectEmbedding_iff {L : Type*} {ι : Type*} {Q : ι → Type*}
    [CommResiduatedLattice L] [BoundedOrder L]
    [∀ i, CommResiduatedLattice (Q i)] [∀ i, BoundedOrder (Q i)] {e : RLHom L (∀ i, Q i)} :
    IsRLSubdirectEmbedding e ↔
      Function.Injective e ∧ ∀ i : ι, Function.Surjective ((RLHom.proj Q i).comp e) := Iff.rfl

/-- An algebra `L` is a subdirect product of `(Q i)_{i ∈ ι}` if there exists a subdirect embedding
`e : RLHom L (∀ i, Q i)`. -/
@[expose] def IsRLSubdirectProduct (L : Type*) {ι : Type*} (Q : ι → Type*)
    [CommResiduatedLattice L] [BoundedOrder L]
    [∀ i, CommResiduatedLattice (Q i)] [∀ i, BoundedOrder (Q i)] : Prop :=
  ∃ e : RLHom L (∀ i, Q i), IsRLSubdirectEmbedding e

/-- Characterization of `IsRLSubdirectProduct L Q` by existence of a subdirect embedding. -/
@[simp, grind =] lemma isRLSubdirectProduct_iff (L : Type*) {ι : Type*} (Q : ι → Type*)
    [CommResiduatedLattice L] [BoundedOrder L]
    [∀ i, CommResiduatedLattice (Q i)] [∀ i, BoundedOrder (Q i)] :
    IsRLSubdirectProduct L Q ↔ ∃ e : RLHom L (∀ i, Q i), IsRLSubdirectEmbedding e := Iff.rfl

/-- Subdirect product characterization via filters: `L` is a subdirect product of `(Q i)_{i ∈ ι}`
if and only if there exists `F : ι → RLFilter L` with `⨅ i, F i = ⊥` and `QuotientRL (F i).toCon ≃
Q i` for all `i`. -/
theorem isRLSubdirectProduct_iff_exists_filters (L : Type*) {ι : Type*} (Q : ι → Type*)
    [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L]
    [∀ i, CommResiduatedLattice (Q i)] [∀ i, BoundedOrder (Q i)]
    [∀ i, IsIntegralResiduated (Q i)] :
    IsRLSubdirectProduct L Q ↔
      ∃ F : ι → RLFilter L,
        (⨅ i, F i) = ⊥ ∧ ∀ i, Nonempty (RLIso (QuotientRL (F i).toCon) (Q i)) := by
  constructor
  · -- Step 1: Take kernels of the coordinate projections of a subdirect embedding.
    rintro ⟨e, hinj, hsurj⟩
    refine ⟨fun i ↦ ((RLHom.proj Q i).comp e).ker, ?_, fun i ↦ ?_⟩
    · ext x
      rw [iInf, RLFilter.mem_sInf_iff, RLFilter.mem_bot_iff_eq_one]
      refine ⟨fun hx ↦ hinj ((funext fun i ↦ ?_).trans e.map_one.symm), ?_⟩
      · exact hx (((RLHom.proj Q i).comp e).ker) ⟨i, rfl⟩
      · rintro rfl _ ⟨i, rfl⟩
        change e 1 i = 1
        rw [e.map_one]
        rfl
    · let g := (RLHom.proj Q i).comp e
      exact ⟨g.quotientKerIsoRange.trans
        { toEquiv := ⟨RLHom.range.val, fun y ↦ ⟨y, hsurj i y⟩, fun _ ↦ RLHom.range.ext rfl,
            fun _ ↦ rfl⟩
          map_sup' := fun _ _ ↦ rfl, map_inf' := fun _ _ ↦ rfl, map_mul' := fun _ _ ↦ rfl,
          map_himp' := fun _ _ ↦ rfl, map_bot' := rfl, map_top' := rfl }⟩
  · -- Step 2: Assemble the product homomorphism from quotient projections and chosen isomorphisms.
    rintro ⟨F, hinf, hiso⟩
    let φ : ∀ i, RLIso (QuotientRL (F i).toCon) (Q i) := fun i ↦ Classical.choice (hiso i)
    let f : ∀ i, RLHom L (Q i) := fun i ↦ (φ i).toRLHom.comp (QuotientRL.mkRLHom (F i).toCon)
    refine ⟨RLHom.pi f, ?_, fun i ↦ ?_⟩
    · rw [RLHom.injective_iff_ker_eq_bot]
      ext x
      rw [RLHom.mem_ker_iff, RLFilter.mem_bot_iff_eq_one]
      have hx : x ∈ (⨅ i, F i) ↔ x = 1 := by rw [hinf, RLFilter.mem_bot_iff_eq_one]
      rw [← hx, iInf, RLFilter.mem_sInf_iff]
      refine ⟨?_, ?_⟩
      · rintro h _ ⟨i, rfl⟩
        have hmk : QuotientRL.mk (F i).toCon x = 1 :=
          (EquivLike.injective (φ i)) ((congrFun h i).trans (φ i).map_one.symm)
        have hmem := (QuotientRL.mk_eq_one_iff (F i).toCon).mp hmk
        rwa [RLFilter.toCon_def, upOneOfRLCon_cTheta, RLFilter.mem_toNormalRLFilter] at hmem
      · intro h
        ext i
        change (φ i) (QuotientRL.mk (F i).toCon x) = 1
        have hmem : x ∈ upOneOfRLCon (F i).toCon := by
          rw [RLFilter.toCon_def, upOneOfRLCon_cTheta]
          exact h (F i) ⟨i, rfl⟩
        rw [(QuotientRL.mk_eq_one_iff (F i).toCon).mpr hmem, (φ i).map_one]
    · rw [RLHom.proj_comp_pi]
      exact (EquivLike.surjective (φ i)).comp (QuotientRL.mkRLHom_surjective (F i).toCon)

/-- An inverse system `(P, f)` of bounded commutative residuated lattices is an `InverseSystem f`
whose bonding maps satisfy `IsRLHom`. -/
@[expose] def RLInverseSystem {Γ : Type*} [Preorder Γ] {P : Γ → Type*}
    [∀ γ, CommResiduatedLattice (P γ)] [∀ γ, BoundedOrder (P γ)]
    (f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁) : Prop :=
  InverseSystem f ∧ ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), IsRLHom (f h)

/-- Characterization of `RLInverseSystem f` via `InverseSystem f` and `IsRLHom` on bonding maps. -/
@[simp, grind =] lemma rlInverseSystem_iff {Γ : Type*} [Preorder Γ] {P : Γ → Type*}
    [∀ γ, CommResiduatedLattice (P γ)] [∀ γ, BoundedOrder (P γ)]
    {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁} :
    RLInverseSystem f ↔ InverseSystem f ∧ ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), IsRLHom (f h) := Iff.rfl

/-- Constructor for `RLInverseSystem` from a functorial family of `RLHom`s. -/
theorem RLInverseSystem.of_rlHom {Γ : Type*} [Preorder Γ] {P : Γ → Type*}
    [∀ γ, CommResiduatedLattice (P γ)] [∀ γ, BoundedOrder (P γ)]
    (f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → RLHom (P γ₂) (P γ₁))
    (h_self : ∀ (γ : Γ) (x : P γ), f le_rfl x = x)
    (h_comp : ∀ ⦃γ₁ γ₂ γ₃ : Γ⦄ (h₁₂ : γ₁ ≤ γ₂) (h₂₃ : γ₂ ≤ γ₃) (x : P γ₃),
      f h₁₂ (f h₂₃ x) = f (h₁₂.trans h₂₃) x) :
    RLInverseSystem (fun ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂) ↦ (f h : P γ₂ → P γ₁)) :=
  ⟨⟨h_self, h_comp⟩, fun _ _ h ↦ (f h).isRLHom⟩

namespace Topology.DirectedInverseLimit

section InverseSystemInstances
variable {Γ : Type*} [Preorder Γ] {P : Γ → Type*}
  [∀ γ, CommResiduatedLattice (P γ)] [∀ γ, BoundedOrder (P γ)]
  {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁} [hf : Fact (RLInverseSystem f)]

/-- Lattice instance on `DirectedInverseLimit P f` with coordinatewise operations. -/
instance instLattice : Lattice (DirectedInverseLimit P f) where
  le x y := ∀ γ, proj γ x ≤ proj γ y
  lt x y := (∀ γ, proj γ x ≤ proj γ y) ∧ ¬ (∀ γ, proj γ y ≤ proj γ x)
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ γ := (h₁ γ).trans (h₂ γ)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h₁ h₂ := ext fun γ ↦ le_antisymm (h₁ γ) (h₂ γ)
  sup x y := ⟨fun γ ↦ proj γ x ⊔ proj γ y, fun _ _ h ↦
    ((hf.out.2 h).1 (proj _ x) (proj _ y)).trans (congrArg₂ (· ⊔ ·) (x.bond h) (y.bond h))⟩
  le_sup_left x y γ := le_sup_left (a := proj γ x) (b := proj γ y)
  le_sup_right x y γ := le_sup_right (a := proj γ x) (b := proj γ y)
  sup_le _ _ _ h₁ h₂ γ := sup_le (h₁ γ) (h₂ γ)
  inf x y := ⟨fun γ ↦ proj γ x ⊓ proj γ y, fun _ _ h ↦
    ((hf.out.2 h).2.1 (proj _ x) (proj _ y)).trans (congrArg₂ (· ⊓ ·) (x.bond h) (y.bond h))⟩
  inf_le_left x y γ := inf_le_left (a := proj γ x) (b := proj γ y)
  inf_le_right x y γ := inf_le_right (a := proj γ x) (b := proj γ y)
  le_inf _ _ _ h₁ h₂ γ := le_inf (h₁ γ) (h₂ γ)

/-- Bounded-order instance on `DirectedInverseLimit P f`. -/
instance instBoundedOrder : BoundedOrder (DirectedInverseLimit P f) where
  bot := ⟨fun _ ↦ ⊥, fun _ _ h ↦ (hf.out.2 h).2.2.2.2.1⟩
  bot_le _ _ := bot_le
  top := ⟨fun _ ↦ ⊤, fun _ _ h ↦ (hf.out.2 h).2.2.2.2.2⟩
  le_top _ _ := le_top

@[simp, grind =]
lemma le_iff {x y : DirectedInverseLimit P f} : x ≤ y ↔ ∀ γ : Γ, x.val γ ≤ y.val γ := Iff.rfl

@[simp] lemma proj_bot (γ : Γ) : (⊥ : DirectedInverseLimit P f).val γ = ⊥ := rfl

@[simp] lemma proj_top (γ : Γ) : (⊤ : DirectedInverseLimit P f).val γ = ⊤ := rfl

@[simp, grind =]
lemma proj_sup (x y : DirectedInverseLimit P f) (γ : Γ) : (x ⊔ y).val γ = x.val γ ⊔ y.val γ := rfl

@[simp, grind =]
lemma proj_inf (x y : DirectedInverseLimit P f) (γ : Γ) : (x ⊓ y).val γ = x.val γ ⊓ y.val γ := rfl

section Integral
variable [∀ γ, IsIntegralResiduated (P γ)]

/-- Commutative residuated lattice instance on `DirectedInverseLimit P f`. -/
instance instCommResiduatedLattice : CommResiduatedLattice (DirectedInverseLimit P f) where
  mul x y := ⟨fun γ ↦ proj γ x * proj γ y, fun _ _ h ↦
    ((hf.out.2 h).2.2.1 (proj _ x) (proj _ y)).trans (congrArg₂ (· * ·) (x.bond h) (y.bond h))⟩
  one := ⟨fun _ ↦ 1, fun _ _ h ↦ (hf.out.2 h).map_one⟩
  himp x y := ⟨fun γ ↦ proj γ x ⇨ proj γ y, fun _ _ h ↦
    ((hf.out.2 h).2.2.2.1 (proj _ x) (proj _ y)).trans (congrArg₂ (· ⇨ ·) (x.bond h) (y.bond h))⟩
  mul_assoc _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  one_mul _ := ext fun _ ↦ one_mul _
  mul_one _ := ext fun _ ↦ mul_one _
  mul_comm _ _ := ext fun _ ↦ mul_comm _ _
  mul_le_iff_le_himp := forall_congr' fun _ ↦ CommResiduatedLattice.mul_le_iff_le_himp

/-- `DirectedInverseLimit P f` is an integral residuated lattice. -/
instance instIsIntegralResiduated : IsIntegralResiduated (DirectedInverseLimit P f) :=
  ⟨fun x γ ↦ IsIntegralResiduated.le_one (proj γ x)⟩

@[simp] lemma proj_one (γ : Γ) : (1 : DirectedInverseLimit P f).val γ = 1 := rfl

@[simp, grind =]
lemma proj_mul (x y : DirectedInverseLimit P f) (γ : Γ) : (x * y).val γ = x.val γ * y.val γ := rfl

@[simp, grind =]
lemma proj_himp (x y : DirectedInverseLimit P f) (γ : Γ) : (x ⇨ y).val γ = x.val γ ⇨ y.val γ := rfl

/-- Coordinate projection `DirectedInverseLimit P f → P γ` bundled as an `RLHom`. -/
@[expose] def projRLHom (γ : Γ) : RLHom (DirectedInverseLimit P f) (P γ) :=
  ⟨proj γ, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, rfl⟩

@[simp, grind =] lemma projRLHom_apply (γ : Γ) (x : DirectedInverseLimit P f) :
    projRLHom (f := f) γ x = x.val γ := rfl

/-- Restricted inverse system over a subset `Γ' ⊆ Γ` satisfies `RLInverseSystem`. -/
instance instFactRLInverseSystemRestrict (Γ' : Set Γ) :
    Fact (RLInverseSystem (P := fun γ' : Γ' ↦ P γ'.val) (fun _ _ h ↦ f h)) where
  out := ⟨⟨fun _ x ↦ hf.out.1.map_self x, fun _ _ _ h₁₂ h₂₃ x ↦ hf.out.1.map_map h₁₂ h₂₃ x⟩,
    fun _ _ h ↦ hf.out.2 h⟩

/-- Cofinal restriction isomorphism `DirectedInverseLimit P f ≃ DirectedInverseLimit P|_{Γ'}`
as a bundled `RLIso`. -/
@[expose] noncomputable def cofinalRLIso [IsDirected Γ (· ≤ ·)] {Γ' : Set Γ}
    (h_cof : ∀ γ : Γ, ∃ γ' ∈ Γ', γ ≤ γ') :
    RLIso (DirectedInverseLimit P f)
      (DirectedInverseLimit (fun γ' : Γ' ↦ P γ'.val) (fun _ _ h ↦ f h)) :=
  { cofinalEquiv h_cof (fun _ _ _ h₁₂ h₂₃ x ↦ (hf.out.1.map_map h₁₂ h₂₃ x).symm) with
    map_sup' := fun _ _ ↦ rfl, map_inf' := fun _ _ ↦ rfl, map_mul' := fun _ _ ↦ rfl,
    map_himp' := fun _ _ ↦ rfl, map_bot' := rfl, map_top' := rfl }

@[simp, grind =] lemma cofinalRLIso_apply [IsDirected Γ (· ≤ ·)] {Γ' : Set Γ}
    (h_cof : ∀ γ : Γ, ∃ γ' ∈ Γ', γ ≤ γ') (x : DirectedInverseLimit P f) (γ' : Γ') :
    (cofinalRLIso h_cof x).val γ' = x.val γ'.val := rfl

@[simp, grind =] lemma cofinalRLIso_symm_apply [IsDirected Γ (· ≤ ·)] {Γ' : Set Γ}
    (h_cof : ∀ γ : Γ, ∃ γ' ∈ Γ', γ ≤ γ')
    (y : DirectedInverseLimit (fun γ' : Γ' ↦ P γ'.val) (fun _ _ h ↦ f h)) (γ : Γ) :
    (RLIso.symm (cofinalRLIso h_cof) y).val γ = (cofinalExtend h_cof
      (fun _ _ _ h₁₂ h₂₃ x ↦ (hf.out.1.map_map h₁₂ h₂₃ x).symm) y).val γ := rfl

/-- Coordinate evaluation of `(cofinalRLIso h_cof).symm y` at any cofinal upper bound `γ' ≥ γ`. -/
theorem cofinalRLIso_symm_apply_of_le [IsDirected Γ (· ≤ ·)] {Γ' : Set Γ}
    (h_cof : ∀ γ : Γ, ∃ γ' ∈ Γ', γ ≤ γ')
    (y : DirectedInverseLimit (fun γ' : Γ' ↦ P γ'.val) (fun _ _ h ↦ f h))
    {γ : Γ} {γ' : Γ'} (h : γ ≤ γ'.val) :
    proj γ (RLIso.symm (cofinalRLIso h_cof) y) = f h (proj γ' y) :=
  cofinalExtend_apply_of_le h_cof (fun _ _ _ h₁₂ h₂₃ x ↦ (hf.out.1.map_map h₁₂ h₂₃ x).symm) y h

end Integral

end InverseSystemInstances

end Topology.DirectedInverseLimit

section Witnesses

/-- Positive subdirect product witness: `Bool × Bool` is a subdirect product of
`fun _ : Bool ↦ Bool`. -/
theorem isRLSubdirectProduct_bool_prod_bool :
    IsRLSubdirectProduct (Bool × Bool) (fun _ : Bool ↦ Bool) := by
  refine ⟨RLHom.pi (fun b ↦ if b then
    ⟨Prod.fst, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, rfl⟩ else
    ⟨Prod.snd, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, rfl⟩),
    fun x y h ↦ Prod.ext (congrFun h true) (congrFun h false), fun b y ↦ ?_⟩
  cases b
  · exact ⟨(false, y), rfl⟩
  · exact ⟨(y, false), rfl⟩

/-- Negative subdirect product witness: `Bool × Bool` is not a subdirect product of
`fun _ : Unit ↦ Bool`. -/
theorem not_isRLSubdirectProduct_bool_prod_unit_bool :
    ¬ IsRLSubdirectProduct (Bool × Bool) (fun _ : Unit ↦ Bool) := by
  rintro ⟨e, hinj, -⟩
  exact absurd (Fintype.card_le_of_injective e hinj) (by decide)

/-- Constant inverse system `(fun _ : Γ ↦ X, id)` satisfies `RLInverseSystem`. -/
instance Topology.DirectedInverseLimit.instFactRLInverseSystemConst (Γ X : Type*) [Preorder Γ]
    [CommResiduatedLattice X] [BoundedOrder X] :
    Fact (RLInverseSystem (P := fun _ : Γ ↦ X) (fun _ _ _ ↦ id)) where
  out := ⟨⟨fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩,
    fun _ _ _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, rfl⟩⟩

/-- Positive witness for `RLInverseSystem` and `cofinalRLIso` on `ℕ` and even natural numbers. -/
theorem exists_cofinalRLIso_nat_even_bool :
    Nontrivial (Topology.DirectedInverseLimit (fun _ : ℕ ↦ Bool) (fun _ _ _ ↦ id)) ∧
      Nonempty (RLIso (Topology.DirectedInverseLimit (fun _ : ℕ ↦ Bool) (fun _ _ _ ↦ id))
        (Topology.DirectedInverseLimit (fun _ : {n : ℕ | ∃ k, n = 2 * k} ↦ Bool)
          (fun _ _ _ ↦ id))) :=
  ⟨inferInstance, ⟨Topology.DirectedInverseLimit.cofinalRLIso
    (Γ' := {n : ℕ | ∃ k, n = 2 * k})
    fun n ↦ ⟨2 * n, ⟨n, rfl⟩, Nat.le_mul_of_pos_left n (by decide)⟩⟩⟩

end Witnesses

end SubdirectAndInverseLimits
