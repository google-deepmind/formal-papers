module

public import PaperLib.Combinatorics.DifferenceSet.Defs
public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.GroupTheory.Holomorph.Basic
public import Mathlib.Algebra.Group.Equiv.Finite

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group

/-!
# Cayley Digraph Characterization and Combinatorial Transfer for Difference Sets

This module develops the right-translation Cayley digraph and right-action semidirect product
framework for combinatorial transfer of difference sets, partial difference sets (including regular
and Type II PDSs), relative difference sets, and external (partial) difference families:

1. **Right-translation Cayley digraphs (`Digraph.rightCayley`)**: the digraph with arc `x → y` iff
   `y * x⁻¹ ∈ S`, bridged explicitly to `Digraph.cayley` via `rightCayleyIsoCayleyOp` and
   `rightCayleyIsoCayleyInv`, Frattini factorization of `Aut(rightCayley G S)`, common in-neighbor
   count `|N⁻(y) ∩ N⁻(x)| = mulDiffCount D D (y * x⁻¹)`, and walk characterizations of DSs, PDSs,
   and RDSs.
2. **Right-action semidirect product (`RightAutSemidirect`) and `Holomorph` bridge**: `Aut(G) ⋉ G`
   with `(φ₁, g₁) * (φ₂, g₂) = (φ₂ * φ₁, φ₂ g₁ * g₂)`, explicit isomorphism
   `mulEquivHolomorphOp : RightAutSemidirect G ≃* (Holomorph G)ᵐᵒᵖ`, faithful right action `act` /
   `toPerm`, and stabilizer characterization `toPerm z ∈ autSubgroup (rightCayley G D) ↔
   z ∈ stabilizerSubgroup D`.
3. **Translation core, coset action, and regular base-orbit criterion**: `translationCore`,
   `actCoset` on `G ⧸ translationCore calG`, `IsTransitiveRightCosetAction`, and equivalence with
   `IsRegularBaseOrbit`.
4. **Bidirectional combinatorial transfer theorems**: `transferFinset`, `transferSubgroup`, the
   intrinsic forbidden locus `Finset.rdsNonTwoStepSet`, and `↔` transfer theorems for DSs, PDSs,
   regular/Type II PDSs, RDSs (including unconditional forward transfer when `l ≠ 0`), EDFs, and
   EPDFs.
5. **Equivariant cyclic and index-2 subgroup constructors & witnesses**: `cyclicExtensionSubgroup`,
   `indexTwoSubgroup`, regularity/non-commutativity criteria, and `[Nontrivial]` witnesses.

## References

* Eric Swartz, James A. Davis, John Polhill, Ken W. Smith, *Combinatorial transfer: a new method
  for constructing infinite families of nonabelian difference sets, partial difference sets, and
  relative difference sets*, arXiv:2407.18385 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

/-! ### Right-translation Cayley digraphs and walk characterizations -/

namespace Digraph

section RightCayleyExplicit

open scoped Pointwise

/-- The right-translation invariant Cayley digraph of `G` with connection set `S`, having a
directed arc `x → y` if and only if `y * x⁻¹ ∈ S`. -/
def rightCayley (G : Type*) [Group G] (S : Set G) : Digraph G where
  Adj x y := y * x⁻¹ ∈ S

/-- Definitional unfolding of `Digraph.rightCayley`. -/
lemma rightCayley_def (G : Type*) [Group G] (S : Set G) :
    rightCayley G S = ⟨fun x y ↦ y * x⁻¹ ∈ S⟩ := rfl

/-- Digraph isomorphism between `Digraph.rightCayley G S` and
`Digraph.cayley Gᵐᵒᵖ (MulOpposite.op '' S)` via `MulOpposite.op`. -/
def rightCayleyIsoCayleyOp (G : Type*) [Group G] (S : Set G) :
    (rightCayley G S).Iso (cayley Gᵐᵒᵖ (MulOpposite.op '' S)) where
  toEquiv := MulOpposite.opEquiv
  map_rel_iff' := by
    intro x y
    change (MulOpposite.op x)⁻¹ * MulOpposite.op y ∈ MulOpposite.op '' S ↔ y * x⁻¹ ∈ S
    simp only [← MulOpposite.op_inv, ← MulOpposite.op_mul, Set.mem_image, MulOpposite.op_inj,
      exists_eq_right]

/-- Digraph isomorphism between `Digraph.rightCayley G S` and `Digraph.cayley G S⁻¹` via
inversion `x ↦ x⁻¹`. -/
def rightCayleyIsoCayleyInv (G : Type*) [Group G] (S : Set G) :
    (rightCayley G S).Iso (cayley G S⁻¹) where
  toEquiv := Equiv.inv G
  map_rel_iff' := by
    intro x y
    change (x⁻¹)⁻¹ * y⁻¹ ∈ S⁻¹ ↔ y * x⁻¹ ∈ S
    simp only [inv_inv, Set.mem_inv, mul_inv_rev]

/-- Right multiplication by `g : G` as an automorphism of `Digraph.rightCayley G S`. -/
def rightCayleyMulRightIso (G : Type*) [Group G] (S : Set G) (g : G) :
    (rightCayley G S).Iso (rightCayley G S) where
  toEquiv := Equiv.mulRight g
  map_rel_iff' := by
    intro x y
    change (y * g) * (x * g)⁻¹ ∈ S ↔ y * x⁻¹ ∈ S
    simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left]

/-- Every right-translation Cayley digraph `Digraph.rightCayley G S` is vertex-transitive. -/
theorem isVertexTransitive_rightCayley (G : Type*) [Group G] (S : Set G) :
    (rightCayley G S).IsVertexTransitive := fun u v ↦
  ⟨rightCayleyMulRightIso G S (u⁻¹ * v), by simp [rightCayleyMulRightIso]⟩

/-- The automorphism group `Aut(Γ) ≤ Equiv.Perm V` of a digraph `Γ`. -/
def autSubgroup {V : Type*} (Γ : Digraph V) : Subgroup (Equiv.Perm V) where
  carrier := {e : Equiv.Perm V | ∀ x y : V, Γ.Adj (e x) (e y) ↔ Γ.Adj x y}
  one_mem' _ _ := Iff.rfl
  mul_mem' {e₁ e₂} he₁ he₂ x y := (he₁ (e₂ x) (e₂ y)).trans (he₂ x y)
  inv_mem' {e} he x y := (he (e⁻¹ x) (e⁻¹ y)).symm.trans (by simp)

/-- Carrier equality unfolding `Digraph.autSubgroup`. -/
lemma autSubgroup_def {V : Type*} (Γ : Digraph V) :
    (autSubgroup Γ : Set (Equiv.Perm V)) =
      {e : Equiv.Perm V | ∀ x y : V, Γ.Adj (e x) (e y) ↔ Γ.Adj x y} := rfl

@[simp, grind =]
theorem mem_autSubgroup_iff {V : Type*} {Γ : Digraph V} {e : Equiv.Perm V} :
    e ∈ autSubgroup Γ ↔ ∀ x y : V, Γ.Adj (e x) (e y) ↔ Γ.Adj x y := Iff.rfl

/-- The base-vertex stabilizer `A₁ ≤ Aut(rightCayley G S)` fixing `1 : G`. -/
def rightCayleyBaseStabilizer (G : Type*) [Group G] (S : Set G) : Subgroup (Equiv.Perm G) where
  carrier := {e : Equiv.Perm G | e ∈ autSubgroup (rightCayley G S) ∧ e 1 = 1}
  one_mem' := ⟨(autSubgroup (rightCayley G S)).one_mem, rfl⟩
  mul_mem' {e₁ e₂} he₁ he₂ :=
    ⟨(autSubgroup _).mul_mem he₁.1 he₂.1, by simp [Equiv.Perm.mul_apply, he₂.2, he₁.2]⟩
  inv_mem' {e} he :=
    ⟨(autSubgroup _).inv_mem he.1, by calc e⁻¹ 1 = e⁻¹ (e 1) := by rw [he.2]
      _ = 1 := by simp⟩

/-- Carrier equality unfolding `Digraph.rightCayleyBaseStabilizer`. -/
lemma rightCayleyBaseStabilizer_def (G : Type*) [Group G] (S : Set G) :
    (rightCayleyBaseStabilizer G S : Set (Equiv.Perm G)) =
      {e : Equiv.Perm G | e ∈ autSubgroup (rightCayley G S) ∧ e 1 = 1} := rfl

end RightCayleyExplicit

section RightCayley

variable {G : Type*} [Group G]

@[simp, grind =] theorem rightCayley_adj (S : Set G) (x y : G) :
    (rightCayley G S).Adj x y ↔ y * x⁻¹ ∈ S := Iff.rfl

@[simp, grind =] theorem rightCayleyIsoCayleyOp_apply (S : Set G) (x : G) :
    rightCayleyIsoCayleyOp G S x = MulOpposite.op x := rfl

@[simp, grind =] theorem rightCayleyIsoCayleyOp_symm_apply (S : Set G) (x : Gᵐᵒᵖ) :
    (rightCayleyIsoCayleyOp G S).symm x = MulOpposite.unop x := rfl

@[simp, grind =] theorem rightCayleyIsoCayleyInv_apply (S : Set G) (x : G) :
    rightCayleyIsoCayleyInv G S x = x⁻¹ := rfl

@[simp, grind =] theorem rightCayleyIsoCayleyInv_symm_apply (S : Set G) (x : G) :
    (rightCayleyIsoCayleyInv G S).symm x = x⁻¹ := rfl

@[simp, grind =] theorem rightCayleyMulRightIso_apply (S : Set G) (g x : G) :
    rightCayleyMulRightIso G S g x = x * g := rfl

@[simp, grind =] theorem rightCayleyMulRightIso_symm_apply (S : Set G) (g x : G) :
    (rightCayleyMulRightIso G S g).symm x = x * g⁻¹ := rfl

@[simp, grind =]
theorem mem_rightCayleyBaseStabilizer_iff {S : Set G} {e : Equiv.Perm G} :
    e ∈ rightCayleyBaseStabilizer G S ↔ e ∈ autSubgroup (rightCayley G S) ∧ e 1 = 1 := Iff.rfl

/-- Right multiplication by `g : G` belongs to `Digraph.autSubgroup (Digraph.rightCayley G S)`. -/
theorem mulRight_mem_autSubgroup_rightCayley (S : Set G) (g : G) :
    Equiv.mulRight g ∈ autSubgroup (rightCayley G S) := fun _ _ ↦
  (rightCayleyMulRightIso G S g).map_rel_iff

/-- **Frattini factorization** for `Aut(rightCayley G S)`: every automorphism `a` factors uniquely
as `b * Equiv.mulRight g` with `b ∈ rightCayleyBaseStabilizer G S` and `g : G`. -/
theorem frattini_factorization_rightCayley {S : Set G} {a : Equiv.Perm G}
    (ha : a ∈ autSubgroup (rightCayley G S)) :
    ∃! p : rightCayleyBaseStabilizer G S × G, a = p.1.val * Equiv.mulRight p.2 := by
  let b : Equiv.Perm G := a * Equiv.mulRight (a⁻¹ 1)
  have hb : b ∈ rightCayleyBaseStabilizer G S :=
    ⟨(autSubgroup _).mul_mem ha (mulRight_mem_autSubgroup_rightCayley S _), by
      simp [b, Equiv.Perm.mul_apply]⟩
  refine ⟨(⟨b, hb⟩, (a⁻¹ 1)⁻¹), by ext x; simp [b, Equiv.Perm.mul_apply, mul_assoc], ?_⟩
  rintro ⟨⟨b', hb'⟩, g'⟩ hbg
  have hg' : g' = (a⁻¹ 1)⁻¹ := by
    have h1 := Equiv.Perm.ext_iff.mp hbg (a⁻¹ 1)
    have ha1 : a (a⁻¹ 1) = 1 := a.apply_symm_apply 1
    rw [ha1, Equiv.Perm.mul_apply, Equiv.coe_mulRight] at h1
    exact eq_inv_of_mul_eq_one_right (b'.injective (h1.symm.trans hb'.2.symm))
  subst hg'
  refine Prod.ext (Subtype.ext ?_) rfl
  calc b' = b' * (Equiv.mulRight (a⁻¹ 1)⁻¹ * Equiv.mulRight (a⁻¹ 1)) := by
        rw [← Equiv.mulRight_mul, mul_inv_cancel, Equiv.mulRight_one, mul_one]
    _ = (b' * Equiv.mulRight (a⁻¹ 1)⁻¹) * Equiv.mulRight (a⁻¹ 1) := (mul_assoc _ _ _).symm
    _ = b := by rw [← hbg]

/-- Finite out-neighborhood `N⁺(x) = D * x` in `Digraph.rightCayley G D`. -/
def rightCayleyOutNeighbors (D : Finset G) (x : G) : Finset G :=
  D.map (mulRightEmbedding x)

/-- Definitional unfolding of `Digraph.rightCayleyOutNeighbors`. -/
lemma rightCayleyOutNeighbors_def (D : Finset G) (x : G) :
    rightCayleyOutNeighbors D x = D.map (mulRightEmbedding x) := rfl

@[simp, grind =]
theorem mem_rightCayleyOutNeighbors_iff (D : Finset G) (x y : G) :
    y ∈ rightCayleyOutNeighbors D x ↔ (rightCayley G (D : Set G)).Adj x y := by
  simp only [rightCayleyOutNeighbors, mem_map, mulRightEmbedding_apply, rightCayley_adj, mem_coe]
  exact ⟨fun ⟨d, hd, hdx⟩ ↦ hdx ▸ by simpa using hd, fun h ↦ ⟨y * x⁻¹, h, inv_mul_cancel_right y x⟩⟩

@[simp] theorem card_rightCayleyOutNeighbors (D : Finset G) (x : G) :
    #(rightCayleyOutNeighbors D x) = #D := card_map _

@[simp] theorem rightCayleyOutNeighbors_one (D : Finset G) :
    rightCayleyOutNeighbors D 1 = D := by ext y; simp

/-- Finite in-neighborhood `N⁻(x) = {z : G | x * z⁻¹ ∈ D}` in `Digraph.rightCayley G D`. -/
def rightCayleyInNeighbors [Fintype G] [DecidableEq G] (D : Finset G) (x : G) : Finset G :=
  univ.filter fun z : G ↦ x * z⁻¹ ∈ D

/-- Definitional unfolding of `Digraph.rightCayleyInNeighbors`. -/
lemma rightCayleyInNeighbors_def [Fintype G] [DecidableEq G] (D : Finset G) (x : G) :
    rightCayleyInNeighbors D x = univ.filter fun z : G ↦ x * z⁻¹ ∈ D := rfl

@[simp, grind =]
theorem mem_rightCayleyInNeighbors_iff [Fintype G] [DecidableEq G] (D : Finset G) (x z : G) :
    z ∈ rightCayleyInNeighbors D x ↔ (rightCayley G (D : Set G)).Adj z x := by
  simp [rightCayleyInNeighbors]

/-- The number of common in-neighbors `z ∈ N⁻(y) ∩ N⁻(x)` (directed 2-walks `y ← z → x`) in
`Digraph.rightCayley G D` equals `Finset.mulDiffCount D D (y * x⁻¹)`. -/
theorem card_inter_rightCayleyInNeighbors [Fintype G] [DecidableEq G] (D : Finset G) (x y : G) :
    #(rightCayleyInNeighbors D y ∩ rightCayleyInNeighbors D x) = mulDiffCount D D (y * x⁻¹) := by
  rw [mulDiffCount_def]
  refine Finset.card_bij (fun z _ ↦ (y * z⁻¹, x * z⁻¹)) ?_ ?_ ?_
  · intro z hz
    simp only [mem_inter, mem_rightCayleyInNeighbors_iff, rightCayley_adj, mem_coe] at hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hz.1, hz.2⟩, by dsimp only; group⟩
  · intro z₁ _ z₂ _ heq
    exact inv_injective (mul_left_cancel (congrArg Prod.snd heq))
  · rintro ⟨a, b⟩ hab
    rw [mem_filter, mem_product] at hab
    have ha : y * (b⁻¹ * x)⁻¹ = a := by
      calc y * (b⁻¹ * x)⁻¹ = y * x⁻¹ * b := by group
        _ = a * b⁻¹ * b := by rw [← hab.2]
        _ = a := by group
    have hb : x * (b⁻¹ * x)⁻¹ = b := by group
    refine ⟨b⁻¹ * x, ?_, Prod.ext ha hb⟩
    simp only [mem_inter, mem_rightCayleyInNeighbors_iff, rightCayley_adj, mem_coe, ha, hb]
    exact hab.1

end RightCayley

end Digraph

/-! ### Cayley walk characterizations of DSs, PDSs, and RDSs -/

namespace Finset

section CayleyWalkCharacterizations

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Walk characterization of multiplicative `(v, k, l)`-difference sets via common in-neighbors
in `Digraph.rightCayley G D`. -/
theorem isMulDifferenceSet_iff_rightCayleyInNeighbors (D : Finset G) (v k l : ℕ) :
    D.IsMulDifferenceSet v k l ↔
      Fintype.card G = v ∧ #D = k ∧
        ∀ x y : G, x ≠ y →
          #(Digraph.rightCayleyInNeighbors D y ∩ Digraph.rightCayleyInNeighbors D x) = l := by
  rw [isMulDifferenceSet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x y hxy ↦ ?_, fun h g hg ↦ ?_⟩
  · rw [Digraph.card_inter_rightCayleyInNeighbors]
    exact h (y * x⁻¹) (mul_inv_eq_one.not.mpr hxy.symm)
  · simpa [Digraph.card_inter_rightCayleyInNeighbors] using h 1 g hg.symm

/-- Walk characterization of multiplicative `(v, k, l, m)`-partial difference sets via adjacency
and common in-neighbors in `Digraph.rightCayley G D`. -/
theorem isMulPartialDifferenceSet_iff_rightCayleyInNeighbors (D : Finset G) (v k l m : ℕ) :
    D.IsMulPartialDifferenceSet v k l m ↔
      Fintype.card G = v ∧ #D = k ∧
        ∀ x y : G, x ≠ y →
          ((Digraph.rightCayley G (D : Set G)).Adj x y →
            #(Digraph.rightCayleyInNeighbors D y ∩ Digraph.rightCayleyInNeighbors D x) = l) ∧
          (¬ (Digraph.rightCayley G (D : Set G)).Adj x y →
            #(Digraph.rightCayleyInNeighbors D y ∩ Digraph.rightCayleyInNeighbors D x) = m) := by
  rw [isMulPartialDifferenceSet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x y hxy ↦ ?_, fun h g hg ↦ ?_⟩
  · rw [Digraph.card_inter_rightCayleyInNeighbors, Digraph.rightCayley_adj, mem_coe]
    exact h (y * x⁻¹) (mul_inv_eq_one.not.mpr hxy.symm)
  · simpa [Digraph.card_inter_rightCayleyInNeighbors] using h 1 g hg.symm

/-- Walk characterization of multiplicative `(m, u, k, l)`-relative difference sets via common
in-neighbors in `Digraph.rightCayley G R`. -/
theorem isMulRelativeDifferenceSet_iff_rightCayleyInNeighbors (R : Finset G) (U : Subgroup G)
    (m u k l : ℕ) :
    R.IsMulRelativeDifferenceSet m u k l U ↔
      Fintype.card G = m * u ∧ Nat.card U = u ∧ #R = k ∧
        ∀ x y : G, x ≠ y →
          (y * x⁻¹ ∈ U →
            #(Digraph.rightCayleyInNeighbors R y ∩ Digraph.rightCayleyInNeighbors R x) = 0) ∧
          (y * x⁻¹ ∉ U →
            #(Digraph.rightCayleyInNeighbors R y ∩ Digraph.rightCayleyInNeighbors R x) = l) := by
  rw [isMulRelativeDifferenceSet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h x y hxy ↦ ?_, fun h g hg ↦ ?_⟩
  · rw [Digraph.card_inter_rightCayleyInNeighbors]
    exact h (y * x⁻¹) (mul_inv_eq_one.not.mpr hxy.symm)
  · simpa [Digraph.card_inter_rightCayleyInNeighbors] using h 1 g hg.symm

end CayleyWalkCharacterizations

/-! ### Automorphism stabilizer of a finite subset -/

section MulAutStabilizer

/-- The subgroup `Aut(G)_D ≤ MulAut G` of group automorphisms fixing a finite subset `D ⊆ G`
setwise (`∀ g, φ g ∈ D ↔ g ∈ D`). -/
@[to_additive
/-- The subgroup `AddAut(G)_D ≤ AddAut G` of additive automorphisms fixing a finite subset
`D ⊆ G` setwise (`∀ g, φ g ∈ D ↔ g ∈ D`). -/]
def mulAutStabilizer {G : Type*} [Group G] (D : Finset G) : Subgroup (MulAut G) where
  carrier := {φ : MulAut G | ∀ g : G, φ g ∈ D ↔ g ∈ D}
  one_mem' _ := Iff.rfl
  mul_mem' {φ ψ} hφ hψ g := (hφ (ψ g)).trans (hψ g)
  inv_mem' {φ} hφ g := (hφ (φ⁻¹ g)).symm.trans (by simp)

/-- Carrier equality unfolding `Finset.mulAutStabilizer`. -/
@[to_additive]
lemma mulAutStabilizer_def {G : Type*} [Group G] (D : Finset G) :
    (D.mulAutStabilizer : Set (MulAut G)) = {φ : MulAut G | ∀ g : G, φ g ∈ D ↔ g ∈ D} := rfl

@[to_additive (attr := simp, grind =)]
theorem mem_mulAutStabilizer_iff {G : Type*} [Group G] {D : Finset G} {φ : MulAut G} :
    φ ∈ D.mulAutStabilizer ↔ ∀ g : G, φ g ∈ D ↔ g ∈ D := Iff.rfl

/-- An automorphism `φ` stabilizes `D` setwise if and only if `D.map φ.toEmbedding = D`. -/
@[to_additive
/-- An additive automorphism `φ` stabilizes `D` setwise if and only if
`D.map φ.toEmbedding = D`. -/]
theorem mem_mulAutStabilizer_iff_map_eq {G : Type*} [Group G] {D : Finset G} {φ : MulAut G} :
    φ ∈ D.mulAutStabilizer ↔ D.map φ.toEmbedding = D := by
  rw [mem_mulAutStabilizer_iff, Finset.ext_iff]
  constructor
  · intro h x
    simp only [mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨g, hg, hgx⟩ ↦ hgx ▸ (h g).mpr hg,
      fun hx ↦ ⟨φ⁻¹ x, (h (φ⁻¹ x)).mp (by simpa using hx), by simp⟩⟩
  · intro h g
    rw [← h (φ g)]
    simp only [mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨x, hx, hxe⟩ ↦ φ.injective hxe ▸ hx, fun hg ↦ ⟨g, hg, rfl⟩⟩

/-- A group automorphism `φ` stabilizes `D` setwise if and only if `φ.toEquiv` lies in
`Digraph.rightCayleyBaseStabilizer G (D : Set G)`. -/
theorem toEquiv_mem_rightCayleyBaseStabilizer_iff {G : Type*} [Group G] (D : Finset G)
    (φ : MulAut G) :
    φ.toEquiv ∈ Digraph.rightCayleyBaseStabilizer G (D : Set G) ↔ φ ∈ D.mulAutStabilizer := by
  simp only [Digraph.mem_rightCayleyBaseStabilizer_iff, Digraph.mem_autSubgroup_iff,
    Digraph.rightCayley_adj, mem_coe, mem_mulAutStabilizer_iff]
  refine ⟨fun ⟨h, _⟩ g ↦ by simpa using h 1 g, fun h ↦ ⟨fun x y ↦ ?_, by simp⟩⟩
  have hmul : φ.toEquiv y * (φ.toEquiv x)⁻¹ = φ (y * x⁻¹) := by simp [map_mul, map_inv]
  rw [hmul]
  exact h (y * x⁻¹)

end MulAutStabilizer

/-! ### Intrinsic forbidden locus `rdsNonTwoStepSet` for relative difference sets -/

section ForbiddenSubgroupLocus

variable {G : Type*} [Group G]

/-- The non-two-step vertex locus `Υ(R) = {g ∈ G | g = 1 ∨ mulDiffCount R R g = 0}` associated
to a subset `R ⊆ G`. -/
def rdsNonTwoStepSet [DecidableEq G] (R : Finset G) : Set G :=
  {g : G | g = 1 ∨ mulDiffCount R R g = 0}

/-- Definitional unfolding of `Finset.rdsNonTwoStepSet`. -/
lemma rdsNonTwoStepSet_def [DecidableEq G] (R : Finset G) :
    rdsNonTwoStepSet R = {g : G | g = 1 ∨ mulDiffCount R R g = 0} := rfl

@[simp, grind =]
theorem mem_rdsNonTwoStepSet_iff [DecidableEq G] (R : Finset G) (g : G) :
    g ∈ rdsNonTwoStepSet R ↔ g = 1 ∨ mulDiffCount R R g = 0 := Iff.rfl

/-- For an `(m, u, k, l)`-RDS `R` relative to `U` with `l ≠ 0`, `g ∈ U ↔ g ∈ rdsNonTwoStepSet R`. -/
theorem IsMulRelativeDifferenceSet.mem_subgroup_iff_rdsNonTwoStepSet [Fintype G] [DecidableEq G]
    {m u k l : ℕ} {R : Finset G} {U : Subgroup G}
    (hR : R.IsMulRelativeDifferenceSet m u k l U) (hl : l ≠ 0) (g : G) :
    g ∈ U ↔ g ∈ rdsNonTwoStepSet R := by
  rw [mem_rdsNonTwoStepSet_iff]
  refine ⟨fun hgU ↦ by_cases Or.inl fun hg1 ↦ Or.inr (hR.mulDiffCount_eq_zero hg1 hgU), ?_⟩
  rintro (rfl | h0)
  · exact U.one_mem
  · by_contra hgU; exact hl (hR.mulDiffCount_eq hgU ▸ h0)

/-- When `l ≠ 0`, the forbidden subgroup `U` of an `(m, u, k, l)`-RDS `R` is uniquely determined. -/
theorem IsMulRelativeDifferenceSet.unique_forbidden_subgroup [Fintype G] [DecidableEq G]
    {m₁ u₁ l₁ m₂ u₂ l₂ k : ℕ} {R : Finset G} {U₁ U₂ : Subgroup G}
    (hR₁ : R.IsMulRelativeDifferenceSet m₁ u₁ k l₁ U₁) (hl₁ : l₁ ≠ 0)
    (hR₂ : R.IsMulRelativeDifferenceSet m₂ u₂ k l₂ U₂) (hl₂ : l₂ ≠ 0) :
    U₁ = U₂ := by
  ext g
  rw [hR₁.mem_subgroup_iff_rdsNonTwoStepSet hl₁, hR₂.mem_subgroup_iff_rdsNonTwoStepSet hl₂]

/-- When `l ≠ 0`, every `φ ∈ R.mulAutStabilizer` stabilizes `U` (`φ g ∈ U ↔ g ∈ U`). -/
theorem IsMulRelativeDifferenceSet.aut_mem_subgroup_iff_of_ne_zero [Fintype G] [DecidableEq G]
    {m u k l : ℕ} {R : Finset G} {U : Subgroup G}
    (hR : R.IsMulRelativeDifferenceSet m u k l U) (hl : l ≠ 0)
    {φ : MulAut G} (hφ : φ ∈ R.mulAutStabilizer) (g : G) :
    φ g ∈ U ↔ g ∈ U := by
  rw [hR.mem_subgroup_iff_rdsNonTwoStepSet hl, hR.mem_subgroup_iff_rdsNonTwoStepSet hl,
    mem_rdsNonTwoStepSet_iff, mem_rdsNonTwoStepSet_iff]
  have hcnt := mulDiffCount_map_mulEquiv φ R R g
  rw [mem_mulAutStabilizer_iff_map_eq.mp hφ] at hcnt
  rw [hcnt]
  exact or_congr_left ⟨fun h ↦ φ.injective (h.trans (map_one φ).symm), fun h ↦ h ▸ map_one φ⟩

/-- Forward implication of `IsMulRelativeDifferenceSet.aut_mem_subgroup_iff_of_ne_zero`. -/
theorem IsMulRelativeDifferenceSet.aut_mem_subgroup_of_ne_zero [Fintype G] [DecidableEq G]
    {m u k l : ℕ} {R : Finset G} {U : Subgroup G}
    (hR : R.IsMulRelativeDifferenceSet m u k l U) (hl : l ≠ 0)
    {φ : MulAut G} (hφ : φ ∈ R.mulAutStabilizer) {g : G} (hg : g ∈ U) :
    φ g ∈ U :=
  (hR.aut_mem_subgroup_iff_of_ne_zero hl hφ g).mpr hg

end ForbiddenSubgroupLocus

end Finset

/-! ### Right-action semidirect product `RightAutSemidirect G` and `Holomorph` bridge -/

/-- The right-action semidirect product `Aut(G) ⋉ G` on a group `G`, with multiplication
`(φ₁, g₁) * (φ₂, g₂) = (φ₂ * φ₁, φ₂ g₁ * g₂)` matching `h ↦ φ(h) * g`. -/
@[ext]
structure RightAutSemidirect (G : Type*) [Group G] where
  /-- The automorphism component `φ ∈ MulAut G`. -/
  aut : MulAut G
  /-- The right-translation component `g ∈ G`. -/
  elem : G

namespace RightAutSemidirect

section GroupStructure

variable {G : Type*} [Group G]

/-- Decidable equality on `RightAutSemidirect G` when `G` is finite with decidable equality. -/
instance instDecidableEq [Fintype G] [DecidableEq G] : DecidableEq (RightAutSemidirect G) :=
  fun x y ↦ decidable_of_iff (x.aut = y.aut ∧ x.elem = y.elem)
    ⟨fun ⟨ha, he⟩ ↦ RightAutSemidirect.ext ha he, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

instance instOne : One (RightAutSemidirect G) := ⟨⟨1, 1⟩⟩

instance instMul : Mul (RightAutSemidirect G) :=
  ⟨fun x y ↦ ⟨y.aut * x.aut, y.aut x.elem * y.elem⟩⟩

instance instInv : Inv (RightAutSemidirect G) := ⟨fun x ↦ ⟨x.aut⁻¹, x.aut⁻¹ x.elem⁻¹⟩⟩

@[simp, grind =] lemma one_aut : (1 : RightAutSemidirect G).aut = 1 := rfl

@[simp, grind =] lemma one_elem : (1 : RightAutSemidirect G).elem = 1 := rfl

@[simp, grind =] lemma mul_aut (x y : RightAutSemidirect G) : (x * y).aut = y.aut * x.aut := rfl

@[simp, grind =] lemma mul_elem (x y : RightAutSemidirect G) :
    (x * y).elem = y.aut x.elem * y.elem := rfl

@[simp, grind =] lemma inv_aut (x : RightAutSemidirect G) : x⁻¹.aut = x.aut⁻¹ := rfl

@[simp, grind =] lemma inv_elem (x : RightAutSemidirect G) : x⁻¹.elem = x.aut⁻¹ x.elem⁻¹ := rfl

/-- Group structure on `RightAutSemidirect G`. -/
instance instGroup : Group (RightAutSemidirect G) where
  mul_assoc a b c := by
    refine RightAutSemidirect.ext (mul_assoc c.aut b.aut a.aut).symm ?_
    simp [map_mul, mul_assoc]
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by ext <;> simp [map_inv]

/-- When `G` is nontrivial, `RightAutSemidirect G` is nontrivial. -/
instance instNontrivial [Nontrivial G] : Nontrivial (RightAutSemidirect G) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne G
  exact ⟨⟨1, a⟩, ⟨1, b⟩, fun h ↦ hab (congrArg RightAutSemidirect.elem h)⟩

end GroupStructure

section HolomorphBridge

/-- Explicit group isomorphism `RightAutSemidirect G ≃* (Holomorph G)ᵐᵒᵖ`, sending
`(φ, g) ↦ MulOpposite.op ⟨g⁻¹, φ⟩`. -/
def mulEquivHolomorphOp (G : Type*) [Group G] : RightAutSemidirect G ≃* (Holomorph G)ᵐᵒᵖ where
  toFun x := MulOpposite.op ⟨x.elem⁻¹, x.aut⟩
  invFun w := ⟨(MulOpposite.unop w).right, (MulOpposite.unop w).left⁻¹⟩
  left_inv x := by ext <;> simp
  right_inv w := by apply MulOpposite.unop_injective; ext <;> simp
  map_mul' x y := by apply MulOpposite.unop_injective; ext <;> simp [mul_inv_rev, map_inv]

/-- Canonical right-translation embedding `g ↦ (1, g)` of `G` into `RightAutSemidirect G`. -/
def translationHom (G : Type*) [Group G] : G →* RightAutSemidirect G where
  toFun g := ⟨1, g⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp

/-- The normal subgroup `1 × G ≤ RightAutSemidirect G` of pure right translations. -/
def translationSubgroup (G : Type*) [Group G] : Subgroup (RightAutSemidirect G) :=
  (translationHom G).range

/-- Definitional unfolding of `RightAutSemidirect.translationSubgroup`. -/
lemma translationSubgroup_def (G : Type*) [Group G] :
    translationSubgroup G = (translationHom G).range := rfl

/-- Canonical group isomorphism `G ≃* RightAutSemidirect.translationSubgroup G`. -/
def translationEquiv (G : Type*) [Group G] : G ≃* translationSubgroup G where
  toFun g := ⟨translationHom G g, g, rfl⟩
  invFun z := z.val.elem
  left_inv _ := rfl
  right_inv z := by rcases z with ⟨z, g, rfl⟩; rfl
  map_mul' _ _ := Subtype.ext (map_mul (translationHom G) _ _)

end HolomorphBridge

section ActionAndStabilizer

variable {G : Type*} [Group G]

lemma mulEquivHolomorphOp_def (x : RightAutSemidirect G) :
    mulEquivHolomorphOp G x = MulOpposite.op ⟨x.elem⁻¹, x.aut⟩ := rfl

@[simp, grind =] theorem mulEquivHolomorphOp_apply (x : RightAutSemidirect G) :
    mulEquivHolomorphOp G x = MulOpposite.op ⟨x.elem⁻¹, x.aut⟩ := rfl

@[simp, grind =] theorem mulEquivHolomorphOp_symm_apply (w : (Holomorph G)ᵐᵒᵖ) :
    (mulEquivHolomorphOp G).symm w =
      ⟨(MulOpposite.unop w).right, (MulOpposite.unop w).left⁻¹⟩ := rfl

/-- When `G` is finite, `RightAutSemidirect G` is finite (transported from `Holomorph G`). -/
instance instFinite [Finite G] : Finite (RightAutSemidirect G) :=
  Finite.of_equiv (Holomorph G)
    ((mulEquivHolomorphOp G).toEquiv.trans MulOpposite.opEquiv.symm).symm

lemma translationHom_def (g : G) : translationHom G g = ⟨1, g⟩ := rfl

@[simp, grind =] lemma translationHom_aut (g : G) : (translationHom G g).aut = 1 := rfl

@[simp, grind =] lemma translationHom_elem (g : G) : (translationHom G g).elem = g := rfl

/-- `RightAutSemidirect.translationHom G` is injective. -/
theorem translationHom_injective : Function.Injective (translationHom G) :=
  fun _ _ h ↦ congrArg RightAutSemidirect.elem h

@[simp, grind =]
theorem mem_translationSubgroup_iff {z : RightAutSemidirect G} :
    z ∈ translationSubgroup G ↔ z.aut = 1 := by
  rw [translationSubgroup_def, MonoidHom.mem_range]
  exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ rfl, fun hz ↦ ⟨z.elem, RightAutSemidirect.ext hz.symm rfl⟩⟩

@[simp, grind =] theorem translationEquiv_apply (g : G) :
    (translationEquiv G g : RightAutSemidirect G) = translationHom G g := rfl

@[simp, grind =] theorem translationEquiv_symm_apply (z : translationSubgroup G) :
    (translationEquiv G).symm z = z.val.elem := rfl

/-- Conjugation formula `(φ, g)⁻¹ * (1, x) * (φ, g) = (1, g⁻¹ * φ x * g)`. -/
theorem conj_translationHom (z : RightAutSemidirect G) (x : G) :
    z⁻¹ * translationHom G x * z = translationHom G (z.elem⁻¹ * z.aut x * z.elem) := by
  ext <;> simp [map_mul, map_inv, mul_assoc]

/-- The pure translation subgroup `1 × G` is normal in `RightAutSemidirect G`. -/
instance instNormalTranslationSubgroup : (translationSubgroup G).Normal where
  conj_mem _ hz _ := by rcases hz with ⟨x, rfl⟩; rw [mem_translationSubgroup_iff]; simp

/-- The right-affine action of `RightAutSemidirect G` on `G`, `act (φ, g) h = φ h * g`. -/
def act (z : RightAutSemidirect G) (h : G) : G := z.aut h * z.elem

/-- Definitional unfolding of `RightAutSemidirect.act`. -/
lemma act_def (z : RightAutSemidirect G) (h : G) : act z h = z.aut h * z.elem := rfl

@[simp, grind =] lemma act_one_left (h : G) : act (1 : RightAutSemidirect G) h = h := by simp [act]

@[simp, grind =] lemma act_one_right (z : RightAutSemidirect G) : act z 1 = z.elem := by simp [act]

@[simp, grind =] lemma act_mul (x y : RightAutSemidirect G) (h : G) :
    act (x * y) h = act y (act x h) := by simp [act, map_mul, mul_assoc]

/-- Quotient law for the right-affine action: `act z y * (act z x)⁻¹ = z.aut (y * x⁻¹)`. -/
theorem act_mul_act_inv (z : RightAutSemidirect G) (x y : G) :
    act z y * (act z x)⁻¹ = z.aut (y * x⁻¹) := by
  simp only [act, map_mul, map_inv, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

/-- The permutation of `G` induced by `z : RightAutSemidirect G` via `h ↦ act z h`. -/
def toPerm (z : RightAutSemidirect G) : Equiv.Perm G where
  toFun := act z
  invFun := act z⁻¹
  left_inv h := by rw [← act_mul, mul_inv_cancel, act_one_left]
  right_inv h := by rw [← act_mul, inv_mul_cancel, act_one_left]

lemma toPerm_def (z : RightAutSemidirect G) : (toPerm z : G → G) = act z := rfl

@[simp, grind =] theorem toPerm_apply (z : RightAutSemidirect G) (h : G) :
    toPerm z h = act z h := rfl

@[simp, grind =] theorem toPerm_symm_apply (z : RightAutSemidirect G) (h : G) :
    (toPerm z).symm h = act z⁻¹ h := rfl

@[simp] theorem toPerm_one : toPerm (1 : RightAutSemidirect G) = 1 := by ext h; simp

theorem toPerm_mul (x y : RightAutSemidirect G) :
    toPerm (x * y) = toPerm y * toPerm x := by ext h; simp [Equiv.Perm.mul_apply]

/-- The right-affine permutation representation `toPerm` is faithful. -/
theorem toPerm_injective : Function.Injective (toPerm (G := G)) := by
  intro x y hxy
  have helem : x.elem = y.elem := by simpa using Equiv.Perm.ext_iff.mp hxy 1
  refine RightAutSemidirect.ext (MulEquiv.ext fun g ↦ ?_) helem
  have hg := Equiv.Perm.ext_iff.mp hxy g
  simp only [toPerm_apply, act, helem] at hg
  exact mul_right_cancel hg

/-- The stabilizer ambient subgroup `Aut(G)_D ⋉ G ≤ RightAutSemidirect G`. -/
def stabilizerSubgroup (D : Finset G) : Subgroup (RightAutSemidirect G) where
  carrier := {z : RightAutSemidirect G | z.aut ∈ D.mulAutStabilizer}
  one_mem' := D.mulAutStabilizer.one_mem
  mul_mem' hx hy := D.mulAutStabilizer.mul_mem hy hx
  inv_mem' hx := D.mulAutStabilizer.inv_mem hx

/-- Carrier equality unfolding `RightAutSemidirect.stabilizerSubgroup`. -/
lemma stabilizerSubgroup_def (D : Finset G) :
    (stabilizerSubgroup D : Set (RightAutSemidirect G)) =
      {z : RightAutSemidirect G | z.aut ∈ D.mulAutStabilizer} := rfl

@[simp, grind =]
theorem mem_stabilizerSubgroup_iff {D : Finset G} {z : RightAutSemidirect G} :
    z ∈ stabilizerSubgroup D ↔ z.aut ∈ D.mulAutStabilizer := Iff.rfl

/-- Pure right translations stabilize every subset `D`. -/
theorem translationSubgroup_le_stabilizerSubgroup (D : Finset G) :
    translationSubgroup G ≤ stabilizerSubgroup D := fun _ hz ↦ by
  rw [mem_stabilizerSubgroup_iff, mem_translationSubgroup_iff.mp hz]
  exact D.mulAutStabilizer.one_mem

/-- An element `z ∈ RightAutSemidirect G` acts as a digraph automorphism of
`Digraph.rightCayley G D` if and only if `z ∈ stabilizerSubgroup D`. -/
theorem toPerm_mem_autSubgroup_rightCayley_iff (D : Finset G) (z : RightAutSemidirect G) :
    toPerm z ∈ Digraph.autSubgroup (Digraph.rightCayley G (D : Set G)) ↔
      z ∈ stabilizerSubgroup D := by
  simp only [Digraph.mem_autSubgroup_iff, Digraph.rightCayley_adj, mem_coe, toPerm_apply,
    act_mul_act_inv, mem_stabilizerSubgroup_iff, mem_mulAutStabilizer_iff]
  exact ⟨fun h g ↦ by simpa using h 1 g, fun h x y ↦ h (y * x⁻¹)⟩

end ActionAndStabilizer

/-! ### Translation core, right coset action, and regular base-orbit criterion -/

section CoreAndCosetAction

variable {G : Type*} [Group G]

/-- The translation core `X = {x ∈ G | (1, x) ∈ calG} ≤ G` of a subgroup `calG`. -/
def translationCore (calG : Subgroup (RightAutSemidirect G)) : Subgroup G :=
  calG.comap (translationHom G)

/-- Definitional unfolding of `RightAutSemidirect.translationCore`. -/
lemma translationCore_def (calG : Subgroup (RightAutSemidirect G)) :
    translationCore calG = calG.comap (translationHom G) := rfl

@[simp, grind =]
theorem mem_translationCore_iff {calG : Subgroup (RightAutSemidirect G)} {x : G} :
    x ∈ translationCore calG ↔ translationHom G x ∈ calG := Iff.rfl

/-- For `z ∈ calG` and `x ∈ translationCore calG`, `z.elem⁻¹ * z.aut x * z.elem` lies in
`translationCore calG`. -/
theorem conj_mem_translationCore {calG : Subgroup (RightAutSemidirect G)}
    {z : RightAutSemidirect G} (hz : z ∈ calG) {x : G} (hx : x ∈ translationCore calG) :
    z.elem⁻¹ * z.aut x * z.elem ∈ translationCore calG := by
  rw [mem_translationCore_iff, ← conj_translationHom]
  exact calG.mul_mem (calG.mul_mem (calG.inv_mem hz) hx) hz

/-- If `translationCore calG` is normal in `G`, then every `z ∈ calG` stabilizes it via `z.aut`. -/
theorem aut_mem_translationCore {calG : Subgroup (RightAutSemidirect G)}
    [hN : (translationCore calG).Normal] {z : RightAutSemidirect G} (hz : z ∈ calG)
    {x : G} (hx : x ∈ translationCore calG) :
    z.aut x ∈ translationCore calG := by
  have hconj := hN.conj_mem _ (conj_mem_translationCore hz hx) z.elem
  have heq : z.elem * (z.elem⁻¹ * z.aut x * z.elem) * z.elem⁻¹ = z.aut x := by group
  rwa [heq] at hconj

/-- The right coset action `(X h)^(φ, g) = X (φ h * g)` of `calG` on `G ⧸ translationCore calG`. -/
def actCoset (calG : Subgroup (RightAutSemidirect G))
    [hN : (translationCore calG).Normal]
    (c : G ⧸ translationCore calG) (z : calG) : G ⧸ translationCore calG :=
  Quotient.liftOn' c (fun h ↦ QuotientGroup.mk (act z.val h)) fun a b hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab
    rw [QuotientGroup.eq]
    have haut := aut_mem_translationCore z.property (hN.mem_comm_iff.mp hab)
    rw [← act_mul_act_inv z.val a b] at haut
    exact hN.mem_comm_iff.mp haut

@[simp, grind =] theorem actCoset_mk (calG : Subgroup (RightAutSemidirect G))
    [(translationCore calG).Normal] (h : G) (z : calG) :
    actCoset calG (QuotientGroup.mk h) z = QuotientGroup.mk (act z.val h) := rfl

@[simp, grind =] theorem actCoset_one (calG : Subgroup (RightAutSemidirect G))
    [(translationCore calG).Normal] (c : G ⧸ translationCore calG) :
    actCoset calG c 1 = c :=
  QuotientGroup.induction_on c fun _ ↦ by rw [actCoset_mk, OneMemClass.coe_one, act_one_left]

@[simp, grind =] theorem actCoset_mul (calG : Subgroup (RightAutSemidirect G))
    [(translationCore calG).Normal] (c : G ⧸ translationCore calG) (z₁ z₂ : calG) :
    actCoset calG c (z₁ * z₂) = actCoset calG (actCoset calG c z₁) z₂ :=
  QuotientGroup.induction_on c fun _ ↦ by
    rw [actCoset_mk, actCoset_mk, actCoset_mk, Subgroup.coe_mul, act_mul]

/-- Transitivity of the right coset action `actCoset calG` on `G ⧸ translationCore calG`. -/
def IsTransitiveRightCosetAction (calG : Subgroup (RightAutSemidirect G))
    [(translationCore calG).Normal] : Prop :=
  ∀ c : G ⧸ translationCore calG, ∃ z : calG, actCoset calG (QuotientGroup.mk 1) z = c

/-- Definitional unfolding of `RightAutSemidirect.IsTransitiveRightCosetAction`. -/
lemma isTransitiveRightCosetAction_def (calG : Subgroup (RightAutSemidirect G))
    [(translationCore calG).Normal] :
    IsTransitiveRightCosetAction calG =
      ∀ c : G ⧸ translationCore calG, ∃ z : calG, actCoset calG (QuotientGroup.mk 1) z = c := rfl

@[simp, grind =]
theorem isTransitiveRightCosetAction_iff (calG : Subgroup (RightAutSemidirect G))
    [(translationCore calG).Normal] :
    IsTransitiveRightCosetAction calG ↔
      ∀ c : G ⧸ translationCore calG, ∃ z : calG, actCoset calG (QuotientGroup.mk 1) z = c :=
  Iff.rfl

/-- `IsTransitiveRightCosetAction calG` holds iff any coset `c₁` maps to any `c₂`. -/
theorem isTransitiveRightCosetAction_iff_forall_coset (calG : Subgroup (RightAutSemidirect G))
    [(translationCore calG).Normal] :
    IsTransitiveRightCosetAction calG ↔
      ∀ c₁ c₂ : G ⧸ translationCore calG, ∃ z : calG, actCoset calG c₁ z = c₂ := by
  refine ⟨fun h c₁ c₂ ↦ ?_, fun h c ↦ h (QuotientGroup.mk 1) c⟩
  obtain ⟨z₁, hz₁⟩ := h c₁
  obtain ⟨z₂, hz₂⟩ := h c₂
  exact ⟨z₁⁻¹ * z₂, by rw [← hz₁, ← actCoset_mul, mul_inv_cancel_left, hz₂]⟩

/-- Regularity of the base orbit of `1 : G` under `calG`: `z ↦ z.1.elem` is a bijection `calG → G`.
-/
def IsRegularBaseOrbit (calG : Subgroup (RightAutSemidirect G)) : Prop :=
  Function.Bijective (fun z : calG ↦ z.val.elem)

/-- Definitional unfolding of `RightAutSemidirect.IsRegularBaseOrbit`. -/
lemma isRegularBaseOrbit_def (calG : Subgroup (RightAutSemidirect G)) :
    IsRegularBaseOrbit calG = Function.Bijective (fun z : calG ↦ z.val.elem) := rfl

@[simp, grind =] theorem isRegularBaseOrbit_iff (calG : Subgroup (RightAutSemidirect G)) :
    IsRegularBaseOrbit calG ↔ Function.Bijective (fun z : calG ↦ z.val.elem) := Iff.rfl

/-- The orbit bijection `calG ≃ G` induced by `IsRegularBaseOrbit calG`. -/
noncomputable def IsRegularBaseOrbit.equiv {calG : Subgroup (RightAutSemidirect G)}
    (hreg : IsRegularBaseOrbit calG) : calG ≃ G :=
  Equiv.ofBijective (fun z : calG ↦ z.val.elem) hreg

@[simp, grind =] theorem IsRegularBaseOrbit.equiv_apply {calG : Subgroup (RightAutSemidirect G)}
    (hreg : IsRegularBaseOrbit calG) (z : calG) : hreg.equiv z = z.val.elem := rfl

@[simp] theorem IsRegularBaseOrbit.equiv_one {calG : Subgroup (RightAutSemidirect G)}
    (hreg : IsRegularBaseOrbit calG) : hreg.equiv 1 = 1 := rfl

/-- In a regular base-orbit subgroup, `z = 1` if and only if `z.1.elem = 1`. -/
theorem IsRegularBaseOrbit.eq_one_iff_elem_eq_one {calG : Subgroup (RightAutSemidirect G)}
    (hreg : IsRegularBaseOrbit calG) (z : calG) : z = 1 ↔ z.val.elem = 1 :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ hreg.1 h⟩

/-- A regular base-orbit subgroup has the same cardinality as `G`. -/
theorem IsRegularBaseOrbit.card_eq [Fintype G] {calG : Subgroup (RightAutSemidirect G)}
    [Fintype calG] (hreg : IsRegularBaseOrbit calG) : Fintype.card calG = Fintype.card G :=
  Fintype.card_of_bijective hreg

/-- In a finite group `G`, `IsRegularBaseOrbit calG` iff `Fintype.card calG = Fintype.card G` and
`z ↦ z.1.elem` is surjective. -/
theorem isRegularBaseOrbit_iff_card_and_surjective [Fintype G]
    (calG : Subgroup (RightAutSemidirect G)) [Fintype calG] :
    IsRegularBaseOrbit calG ↔
      Fintype.card calG = Fintype.card G ∧ Function.Surjective (fun z : calG ↦ z.val.elem) :=
  ⟨fun h ↦ ⟨h.card_eq, h.2⟩,
    fun ⟨hc, hs⟩ ↦ (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hs, hc⟩⟩

/-- If `translationCore calG` is normal and `calG` acts transitively on cosets, then
`z ↦ z.1.elem` is surjective onto `G`. -/
theorem surjective_elem_of_isTransitiveRightCosetAction {calG : Subgroup (RightAutSemidirect G)}
    [(translationCore calG).Normal] (htrans : IsTransitiveRightCosetAction calG) :
    Function.Surjective (fun z : calG ↦ z.val.elem) := by
  intro g
  obtain ⟨z, hz⟩ := htrans (QuotientGroup.mk g)
  rw [actCoset_mk, act_one_right, QuotientGroup.eq] at hz
  exact ⟨⟨z.val * translationHom G (z.val.elem⁻¹ * g),
    calG.mul_mem z.property (mem_translationCore_iff.mp hz)⟩, by simp⟩

/-- Conversely, if `z ↦ z.1.elem` is surjective and `translationCore calG` is normal, then
`calG` acts transitively on `G ⧸ translationCore calG`. -/
theorem isTransitiveRightCosetAction_of_surjective_elem {calG : Subgroup (RightAutSemidirect G)}
    [(translationCore calG).Normal] (hsurj : Function.Surjective (fun z : calG ↦ z.val.elem)) :
    IsTransitiveRightCosetAction calG := fun c ↦
  QuotientGroup.induction_on c fun g ↦ by
    obtain ⟨z, hz⟩ := hsurj g
    dsimp only at hz
    exact ⟨z, by rw [actCoset_mk, act_one_right, hz]⟩

/-- **Regularity criterion via coset transitivity**: when `translationCore calG` is normal in a
finite group `G`, `IsRegularBaseOrbit calG` iff `Fintype.card calG = Fintype.card G` and
`IsTransitiveRightCosetAction calG`. -/
theorem isRegularBaseOrbit_iff_card_and_isTransitiveRightCosetAction [Fintype G]
    (calG : Subgroup (RightAutSemidirect G)) [Fintype calG] [(translationCore calG).Normal] :
    IsRegularBaseOrbit calG ↔
      Fintype.card calG = Fintype.card G ∧ IsTransitiveRightCosetAction calG := by
  rw [isRegularBaseOrbit_iff_card_and_surjective]
  exact and_congr_right fun _ ↦
    ⟨isTransitiveRightCosetAction_of_surjective_elem,
      surjective_elem_of_isTransitiveRightCosetAction⟩

end CoreAndCosetAction

section TranslationSubgroupCore

/-- The canonical translation subgroup `1 × G` always has a regular base orbit. -/
theorem isRegularBaseOrbit_translationSubgroup (G : Type*) [Group G] :
    IsRegularBaseOrbit (translationSubgroup G) :=
  (translationEquiv G).symm.bijective

@[simp] theorem translationCore_translationSubgroup (G : Type*) [Group G] :
    translationCore (translationSubgroup G) = ⊤ := by ext x; simp

end TranslationSubgroupCore

/-! ### Transferred subsets, subgroups, and bidirectional transfer theorems -/

section CombinatorialTransfer

variable {G : Type*} [Group G]

/-- The transferred subset `𝒟 = {z ∈ calG | z.1.elem ∈ D}` in a finite subgroup
`calG ≤ RightAutSemidirect G`. -/
def transferFinset [DecidableEq G] (D : Finset G) (calG : Subgroup (RightAutSemidirect G))
    [Fintype calG] : Finset calG :=
  univ.filter fun z : calG ↦ z.val.elem ∈ D

/-- Definitional unfolding of `RightAutSemidirect.transferFinset`. -/
lemma transferFinset_def [DecidableEq G] (D : Finset G) (calG : Subgroup (RightAutSemidirect G))
    [Fintype calG] :
    transferFinset D calG = univ.filter fun z : calG ↦ z.val.elem ∈ D := rfl

@[simp, grind =] theorem mem_transferFinset_iff [DecidableEq G] {D : Finset G}
    {calG : Subgroup (RightAutSemidirect G)} [Fintype calG] {z : calG} :
    z ∈ transferFinset D calG ↔ z.val.elem ∈ D := by simp [transferFinset]

/-- An element `z : calG` lies in `transferFinset D calG` iff `1 → toPerm z.1 1` in
`Digraph.rightCayley G D`. -/
theorem mem_transferFinset_iff_rightCayley_adj [DecidableEq G] (D : Finset G)
    (calG : Subgroup (RightAutSemidirect G)) [Fintype calG] (z : calG) :
    z ∈ transferFinset D calG ↔ (Digraph.rightCayley G (D : Set G)).Adj 1 (toPerm z.val 1) := by
  simp

/-- The transferred subgroup `𝒰 = {z ∈ calG | z.1.elem ∈ U} ≤ calG` for `U ≤ G` stabilized by
the automorphism components of `calG`. -/
def transferSubgroup (U : Subgroup G) (calG : Subgroup (RightAutSemidirect G))
    (hU : ∀ z ∈ calG, ∀ u ∈ U, z.aut u ∈ U) : Subgroup calG where
  carrier := {z : calG | z.val.elem ∈ U}
  one_mem' := U.one_mem
  mul_mem' {x y} hx hy := U.mul_mem (hU y.val y.property x.val.elem hx) hy
  inv_mem' {x} hx := hU x.val⁻¹ (calG.inv_mem x.property) x.val.elem⁻¹ (U.inv_mem hx)

/-- Carrier equality unfolding `RightAutSemidirect.transferSubgroup`. -/
lemma transferSubgroup_def (U : Subgroup G) (calG : Subgroup (RightAutSemidirect G))
    (hU : ∀ z ∈ calG, ∀ u ∈ U, z.aut u ∈ U) :
    (transferSubgroup U calG hU : Set calG) = {z : calG | z.val.elem ∈ U} := rfl

@[simp, grind =] theorem mem_transferSubgroup_iff {U : Subgroup G}
    {calG : Subgroup (RightAutSemidirect G)} (hU : ∀ z ∈ calG, ∀ u ∈ U, z.aut u ∈ U) {z : calG} :
    z ∈ transferSubgroup U calG hU ↔ z.val.elem ∈ U := Iff.rfl

/-- Under `IsRegularBaseOrbit calG`, `transferFinset D calG` has the same cardinality as `D`. -/
theorem IsRegularBaseOrbit.card_transferFinset [DecidableEq G] (D : Finset G)
    {calG : Subgroup (RightAutSemidirect G)} [Fintype calG] (hreg : IsRegularBaseOrbit calG) :
    #(transferFinset D calG) = #D :=
  Finset.card_bij (fun z _ ↦ z.val.elem) (fun _ hz ↦ mem_transferFinset_iff.mp hz)
    (fun _ _ _ _ h ↦ hreg.1 h) fun d hd ↦ by
      obtain ⟨z, hz⟩ := hreg.2 d
      dsimp only at hz
      exact ⟨z, mem_transferFinset_iff.mpr (hz.symm ▸ hd), hz⟩

/-- Under `IsRegularBaseOrbit calG`, `transferSubgroup U calG hU` has the same `Nat.card` as
`U`. -/
theorem IsRegularBaseOrbit.natCard_transferSubgroup (U : Subgroup G)
    {calG : Subgroup (RightAutSemidirect G)} (hreg : IsRegularBaseOrbit calG)
    (hU : ∀ z ∈ calG, ∀ u ∈ U, z.aut u ∈ U) :
    Nat.card (transferSubgroup U calG hU) = Nat.card U :=
  Nat.card_congr
    { toFun := fun z ↦ ⟨z.val.val.elem, z.property⟩
      invFun := fun u ↦ ⟨hreg.equiv.symm u.val, by
        rw [mem_transferSubgroup_iff, ← hreg.equiv_apply, hreg.equiv.apply_symm_apply]; exact
            u.property⟩
      left_inv := fun z ↦ Subtype.ext (hreg.equiv.symm_apply_apply z.val)
      right_inv := fun u ↦ Subtype.ext (hreg.equiv.apply_symm_apply u.val) }

/-- Under `IsRegularBaseOrbit calG`, `transferFinset A calG` and `transferFinset B calG` are
disjoint iff `A` and `B` are disjoint. -/
theorem IsRegularBaseOrbit.disjoint_transferFinset_iff [DecidableEq G] {A B : Finset G}
    {calG : Subgroup (RightAutSemidirect G)} [Fintype calG] (hreg : IsRegularBaseOrbit calG) :
    Disjoint (transferFinset A calG) (transferFinset B calG) ↔ Disjoint A B := by
  simp only [Finset.disjoint_left, mem_transferFinset_iff]
  refine ⟨fun h a ha hb ↦ ?_, fun h _ ha hb ↦ h ha hb⟩
  obtain ⟨z, rfl⟩ := hreg.2 a
  exact h ha hb

/-- Under `IsRegularBaseOrbit calG` with `calG ≤ stabilizerSubgroup D`, `transferFinset D calG` is
inverse-closed iff `D` is inverse-closed. -/
theorem IsRegularBaseOrbit.isInvClosed_transferFinset_iff [DecidableEq G] (D : Finset G)
    {calG : Subgroup (RightAutSemidirect G)} [Fintype calG] (hreg : IsRegularBaseOrbit calG)
    (hsub : calG ≤ stabilizerSubgroup D) :
    (transferFinset D calG).IsInvClosed ↔ D.IsInvClosed := by
  simp only [Finset.isInvClosed_iff, mem_transferFinset_iff, Subgroup.coe_inv, inv_elem]
  constructor
  · intro h d hd
    obtain ⟨z, rfl⟩ := hreg.2 d
    exact (mem_mulAutStabilizer_iff.mp (D.mulAutStabilizer.inv_mem
        (hsub z.property)) z.val.elem⁻¹).mp
      (h hd)
  · intro h z hz
    exact (mem_mulAutStabilizer_iff.mp (D.mulAutStabilizer.inv_mem
        (hsub z.property)) z.val.elem⁻¹).mpr
      (h hz)

/-- **Cayley isomorphism**: if `calG ≤ stabilizerSubgroup D` has a regular base orbit, then
`hreg.equiv` is a digraph isomorphism
`Digraph.rightCayley calG (transferFinset D calG) ≃r Digraph.rightCayley G D`. -/
noncomputable def IsRegularBaseOrbit.rightCayleyIso [DecidableEq G] (D : Finset G)
    {calG : Subgroup (RightAutSemidirect G)} [Fintype calG]
    (hreg : IsRegularBaseOrbit calG) (hsub : calG ≤ stabilizerSubgroup D) :
    (Digraph.rightCayley calG (transferFinset D calG : Set calG)).Iso
      (Digraph.rightCayley G (D : Set G)) where
  toEquiv := hreg.equiv
  map_rel_iff' := by
    intro x y
    simp only [IsRegularBaseOrbit.equiv_apply, Digraph.rightCayley_adj, mem_coe,
      mem_transferFinset_iff, Subgroup.coe_mul, Subgroup.coe_inv, mul_elem, inv_aut, inv_elem]
    have hinv : x.val.aut⁻¹ y.val.elem * x.val.aut⁻¹ x.val.elem⁻¹ =
        x.val.aut⁻¹ (y.val.elem * x.val.elem⁻¹) := by
      rw [map_mul, map_inv]
    rw [hinv]
    exact (mem_mulAutStabilizer_iff.mp (D.mulAutStabilizer.inv_mem (hsub x.property)) _).symm

private lemma mulDiffCount_eq_card_filter_right {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (A B : Finset H) (g : H) :
    mulDiffCount A B g = #(univ.filter fun y : H ↦ y ∈ B ∧ g * y ∈ A) := by
  rw [mulDiffCount_def]
  refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
  · rintro ⟨a, y⟩ hp
    rw [mem_filter, mem_product] at hp
    have hay : g * y = a := by rw [← hp.2, inv_mul_cancel_right]
    exact mem_filter.mpr ⟨mem_univ _, hp.1.2, hay ▸ hp.1.1⟩
  · rintro ⟨a₁, y₁⟩ hp₁ ⟨a₂, y₂⟩ hp₂ (rfl : y₁ = y₂)
    rw [mem_filter] at hp₁ hp₂
    exact Prod.ext (by rw [← inv_mul_cancel_right a₁ y₁, hp₁.2, ← hp₂.2, inv_mul_cancel_right]) rfl
  · intro y hy
    rw [mem_filter] at hy
    exact ⟨(g * y, y), mem_filter.mpr ⟨mem_product.mpr ⟨hy.2.2, hy.2.1⟩,
      mul_inv_cancel_right g y⟩, rfl⟩

/-- **Master cross-difference preservation identity**: if `calG ≤ stabilizerSubgroup A` and
`calG ≤ stabilizerSubgroup B` with `IsRegularBaseOrbit calG`, then for every `w : calG`,
`mulDiffCount (transferFinset A calG) (transferFinset B calG) w = mulDiffCount A B w.1.elem`. -/
theorem IsRegularBaseOrbit.mulDiffCount_transferFinset [Fintype G] [DecidableEq G]
    (A B : Finset G) {calG : Subgroup (RightAutSemidirect G)} [Fintype calG]
    (hreg : IsRegularBaseOrbit calG)
    (hA : calG ≤ stabilizerSubgroup A) (hB : calG ≤ stabilizerSubgroup B) (w : calG) :
    mulDiffCount (transferFinset A calG) (transferFinset B calG) w =
      mulDiffCount A B w.val.elem := by
  rw [mulDiffCount_eq_card_filter_right, mulDiffCount_eq_card_filter_right]
  refine Finset.card_bij (fun b _ ↦ b.val.aut⁻¹ b.val.elem) ?_ ?_ ?_
  · intro b hb
    rw [mem_filter] at hb ⊢
    refine ⟨mem_univ _, ?_, ?_⟩
    · exact (mem_mulAutStabilizer_iff.mp (B.mulAutStabilizer.inv_mem
        (hB b.property)) b.val.elem).mpr
        (mem_transferFinset_iff.mp hb.2.1)
    · have hwb : b.val.aut w.val.elem * b.val.elem ∈ A := by
        simpa [mem_transferFinset_iff, Subgroup.coe_mul] using hb.2.2
      have himg := (mem_mulAutStabilizer_iff.mp (A.mulAutStabilizer.inv_mem
          (hA b.property)) _).mpr hwb
      simpa [map_mul] using himg
  · intro b₁ _ b₂ _ heq
    have hinv : (b₁⁻¹).val.elem = (b₂⁻¹).val.elem := by
      simp only [Subgroup.coe_inv, inv_elem, map_inv, inv_inj]; exact heq
    exact inv_injective (hreg.1 hinv)
  · intro y hy
    rw [mem_filter] at hy
    obtain ⟨c, hc⟩ := hreg.2 y⁻¹
    dsimp only at hc
    let b : calG := c⁻¹
    have hbelem : b.val.aut⁻¹ b.val.elem = y := by
      simp only [b, Subgroup.coe_inv, inv_aut, inv_elem, inv_inv, MulAut.apply_inv_self, hc]
    refine ⟨b, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, hbelem⟩
    · have hbB := B.mulAutStabilizer.inv_mem (hB b.property)
      rw [mem_transferFinset_iff]
      exact (mem_mulAutStabilizer_iff.mp hbB b.val.elem).mp (by rw [hbelem]; exact hy.2.1)
    · have hbA := A.mulAutStabilizer.inv_mem (hA b.property)
      have himg : b.val.aut⁻¹ (w * b).val.elem = w.val.elem * y := by
        simp only [Subgroup.coe_mul, mul_elem, map_mul, MulAut.inv_apply_self, hbelem]
      rw [mem_transferFinset_iff]
      exact (mem_mulAutStabilizer_iff.mp hbA (w * b).val.elem).mp (by rw [himg]; exact hy.2.2)

/-- **Bidirectional combinatorial transfer for difference sets** (regular base-orbit form). -/
theorem isMulDifferenceSet_transferFinset_iff [Fintype G] [DecidableEq G] (D : Finset G)
    {calG : Subgroup (RightAutSemidirect G)} [Fintype calG]
    (hreg : IsRegularBaseOrbit calG) (hsub : calG ≤ stabilizerSubgroup D) (v k l : ℕ) :
    (transferFinset D calG).IsMulDifferenceSet v k l ↔ D.IsMulDifferenceSet v k l := by
  simp only [isMulDifferenceSet_iff, hreg.card_eq, hreg.card_transferFinset D]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h g hg ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := hreg.2 g
    rw [← hreg.mulDiffCount_transferFinset D D hsub hsub w]
    exact h w fun hw1 ↦ hg (hw1 ▸ rfl)
  · rw [hreg.mulDiffCount_transferFinset D D hsub hsub w]
    exact h w.val.elem fun h1 ↦ hw ((hreg.eq_one_iff_elem_eq_one w).mpr h1)

/-- **Bidirectional combinatorial transfer for partial difference sets** (regular base-orbit
form). -/
theorem isMulPartialDifferenceSet_transferFinset_iff [Fintype G] [DecidableEq G] (D : Finset G)
    {calG : Subgroup (RightAutSemidirect G)} [Fintype calG]
    (hreg : IsRegularBaseOrbit calG) (hsub : calG ≤ stabilizerSubgroup D) (v k l m : ℕ) :
    (transferFinset D calG).IsMulPartialDifferenceSet v k l m ↔
      D.IsMulPartialDifferenceSet v k l m := by
  simp only [isMulPartialDifferenceSet_iff, hreg.card_eq, hreg.card_transferFinset D]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h g hg ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := hreg.2 g
    rw [← hreg.mulDiffCount_transferFinset D D hsub hsub w]
    simpa [mem_transferFinset_iff] using h w fun hw1 ↦ hg (hw1 ▸ rfl)
  · rw [hreg.mulDiffCount_transferFinset D D hsub hsub w]
    simpa [mem_transferFinset_iff] using
      h w.val.elem fun h1 ↦ hw ((hreg.eq_one_iff_elem_eq_one w).mpr h1)

/-- **Bidirectional combinatorial transfer for regular PDSs** (regular base-orbit form). -/
theorem isRegularMulPDS_transferFinset_iff [Fintype G] [DecidableEq G] (D : Finset G)
    {calG : Subgroup (RightAutSemidirect G)} [Fintype calG]
    (hreg : IsRegularBaseOrbit calG) (hsub : calG ≤ stabilizerSubgroup D) (v k l m : ℕ) :
    (transferFinset D calG).IsRegularMulPDS v k l m ↔ D.IsRegularMulPDS v k l m := by
  simp only [isRegularMulPDS_iff, isMulPartialDifferenceSet_transferFinset_iff D hreg hsub,
    hreg.isInvClosed_transferFinset_iff D hsub, mem_transferFinset_iff, OneMemClass.coe_one,
    one_elem]

/-- **Bidirectional combinatorial transfer for Type II PDSs** (regular base-orbit form). -/
theorem isTypeIIMulPDS_transferFinset_iff [Fintype G] [DecidableEq G] (D : Finset G)
    {calG : Subgroup (RightAutSemidirect G)} [Fintype calG]
    (hreg : IsRegularBaseOrbit calG) (hsub : calG ≤ stabilizerSubgroup D) (v k l m : ℕ) :
    (transferFinset D calG).IsTypeIIMulPDS v k l m ↔ D.IsTypeIIMulPDS v k l m := by
  simp only [isTypeIIMulPDS_iff, isRegularMulPDS_transferFinset_iff D hreg hsub]

/-- **Bidirectional combinatorial transfer for relative difference sets** (regular base-orbit
form, given `calG`-invariance of `U`). -/
theorem isMulRelativeDifferenceSet_transferFinset_iff [Fintype G] [DecidableEq G] (R : Finset G)
    (U : Subgroup G) {calG : Subgroup (RightAutSemidirect G)} [Fintype calG]
    (hreg : IsRegularBaseOrbit calG) (hsub : calG ≤ stabilizerSubgroup R)
    (hU : ∀ z ∈ calG, ∀ u ∈ U, z.aut u ∈ U) (m u k l : ℕ) :
    (transferFinset R calG).IsMulRelativeDifferenceSet m u k l (transferSubgroup U calG hU) ↔
      R.IsMulRelativeDifferenceSet m u k l U := by
  simp only [isMulRelativeDifferenceSet_iff, hreg.card_eq, hreg.natCard_transferSubgroup U hU,
    hreg.card_transferFinset R]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h g hg ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := hreg.2 g
    rw [← hreg.mulDiffCount_transferFinset R R hsub hsub w]
    simpa [mem_transferSubgroup_iff] using h w fun hw1 ↦ hg (hw1 ▸ rfl)
  · rw [hreg.mulDiffCount_transferFinset R R hsub hsub w]
    simpa [mem_transferSubgroup_iff] using
      h w.val.elem fun h1 ↦ hw ((hreg.eq_one_iff_elem_eq_one w).mpr h1)

/-- **Unconditional forward RDS transfer when `l ≠ 0`** (regular base-orbit form). -/
theorem isMulRelativeDifferenceSet_transferFinset_of_ne_zero [Fintype G] [DecidableEq G]
    {R : Finset G} {U : Subgroup G} {m u k l : ℕ}
    (hR : R.IsMulRelativeDifferenceSet m u k l U) (hl : l ≠ 0)
    {calG : Subgroup (RightAutSemidirect G)} [Fintype calG]
    (hreg : IsRegularBaseOrbit calG) (hsub : calG ≤ stabilizerSubgroup R) :
    (transferFinset R calG).IsMulRelativeDifferenceSet m u k l
      (transferSubgroup U calG fun _ hz _ hu ↦ hR.aut_mem_subgroup_of_ne_zero hl (hsub hz) hu) :=
  (isMulRelativeDifferenceSet_transferFinset_iff R U hreg hsub _ m u k l).mpr hR

/-- **Bidirectional combinatorial transfer for external difference families** (regular base-orbit
form). -/
theorem isMulExternalDifferenceFamily_transferFinset_iff [Fintype G] [DecidableEq G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → Finset G)
    {calG : Subgroup (RightAutSemidirect G)} [Fintype calG]
    (hreg : IsRegularBaseOrbit calG) (hsub : ∀ i : ι, calG ≤ stabilizerSubgroup (F i))
    (v m k l : ℕ) :
    IsMulExternalDifferenceFamily v m k l (fun i ↦ transferFinset (F i) calG) ↔
      IsMulExternalDifferenceFamily v m k l F := by
  have hdisj : Pairwise (fun i j ↦ Disjoint (transferFinset (F i) calG)
      (transferFinset (F j) calG)) ↔ Pairwise (fun i j ↦ Disjoint (F i) (F j)) := by
    simp only [Pairwise, hreg.disjoint_transferFinset_iff]
  simp only [isMulExternalDifferenceFamily_iff, hreg.card_eq, hreg.card_transferFinset, hdisj]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h g hg ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := hreg.2 g
    have hsum : ∀ i : ι, ∀ j ∈ (univ : Finset ι).erase i,
        mulDiffCount (transferFinset (F i) calG) (transferFinset (F j) calG) w =
          mulDiffCount (F i) (F j) w.val.elem :=
      fun i j _ ↦ hreg.mulDiffCount_transferFinset (F i) (F j) (hsub i) (hsub j) w
    simpa only [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl (hsum i)] using
      h w fun hw1 ↦ hg (hw1 ▸ rfl)
  · have hsum : ∀ i : ι, ∀ j ∈ (univ : Finset ι).erase i,
        mulDiffCount (transferFinset (F i) calG) (transferFinset (F j) calG) w =
          mulDiffCount (F i) (F j) w.val.elem :=
      fun i j _ ↦ hreg.mulDiffCount_transferFinset (F i) (F j) (hsub i) (hsub j) w
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl (hsum i)]
    exact h w.val.elem fun h1 ↦ hw ((hreg.eq_one_iff_elem_eq_one w).mpr h1)

/-- **Bidirectional combinatorial transfer for external partial difference families** (regular
base-orbit form). -/
theorem isMulExternalPartialDifferenceFamily_transferFinset_iff [Fintype G] [DecidableEq G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → Finset G)
    {calG : Subgroup (RightAutSemidirect G)} [Fintype calG]
    (hreg : IsRegularBaseOrbit calG) (hsub : ∀ i : ι, calG ≤ stabilizerSubgroup (F i))
    (v m k l μ : ℕ) :
    IsMulExternalPartialDifferenceFamily v m k l μ (fun i ↦ transferFinset (F i) calG) ↔
      IsMulExternalPartialDifferenceFamily v m k l μ F := by
  have hdisj : Pairwise (fun i j ↦ Disjoint (transferFinset (F i) calG)
      (transferFinset (F j) calG)) ↔ Pairwise (fun i j ↦ Disjoint (F i) (F j)) := by
    simp only [Pairwise, hreg.disjoint_transferFinset_iff]
  simp only [isMulExternalPartialDifferenceFamily_iff, hreg.card_eq, hreg.card_transferFinset,
    hdisj]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h g hg ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := hreg.2 g
    have hmem : w ∈ univ.biUnion (fun i ↦ transferFinset (F i) calG) ↔
        w.val.elem ∈ univ.biUnion F := by simp [mem_biUnion]
    have hsum : ∀ i : ι, ∀ j ∈ (univ : Finset ι).erase i,
        mulDiffCount (transferFinset (F i) calG) (transferFinset (F j) calG) w =
          mulDiffCount (F i) (F j) w.val.elem :=
      fun i j _ ↦ hreg.mulDiffCount_transferFinset (F i) (F j) (hsub i) (hsub j) w
    simpa only [hmem, Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl (hsum i)] using
      h w fun hw1 ↦ hg (hw1 ▸ rfl)
  · have hmem : w ∈ univ.biUnion (fun i ↦ transferFinset (F i) calG) ↔
        w.val.elem ∈ univ.biUnion F := by simp [mem_biUnion]
    have hsum : ∀ i : ι, ∀ j ∈ (univ : Finset ι).erase i,
        mulDiffCount (transferFinset (F i) calG) (transferFinset (F j) calG) w =
          mulDiffCount (F i) (F j) w.val.elem :=
      fun i j _ ↦ hreg.mulDiffCount_transferFinset (F i) (F j) (hsub i) (hsub j) w
    rw [hmem, Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl (hsum i)]
    exact h w.val.elem fun h1 ↦ hw ((hreg.eq_one_iff_elem_eq_one w).mpr h1)

/-! #### Coset-transitivity forms of combinatorial transfer -/

/-- **Combinatorial transfer for difference sets** (coset-transitivity form). -/
theorem isMulDifferenceSet_transferFinset_iff_of_cosetAction [Fintype G] [DecidableEq G]
    (D : Finset G) {calG : Subgroup (RightAutSemidirect G)} [Fintype calG]
    (hsub : calG ≤ stabilizerSubgroup D) (hcard : Fintype.card calG = Fintype.card G)
    [(translationCore calG).Normal] (htrans : IsTransitiveRightCosetAction calG) (v k l : ℕ) :
    (transferFinset D calG).IsMulDifferenceSet v k l ↔ D.IsMulDifferenceSet v k l :=
  isMulDifferenceSet_transferFinset_iff D
    ((isRegularBaseOrbit_iff_card_and_isTransitiveRightCosetAction calG).mpr ⟨hcard, htrans⟩)
    hsub v k l

/-- **Combinatorial transfer for partial difference sets** (coset-transitivity form). -/
theorem isMulPartialDifferenceSet_transferFinset_iff_of_cosetAction [Fintype G] [DecidableEq G]
    (D : Finset G) {calG : Subgroup (RightAutSemidirect G)} [Fintype calG]
    (hsub : calG ≤ stabilizerSubgroup D) (hcard : Fintype.card calG = Fintype.card G)
    [(translationCore calG).Normal] (htrans : IsTransitiveRightCosetAction calG) (v k l m : ℕ) :
    (transferFinset D calG).IsMulPartialDifferenceSet v k l m ↔
      D.IsMulPartialDifferenceSet v k l m :=
  isMulPartialDifferenceSet_transferFinset_iff D
    ((isRegularBaseOrbit_iff_card_and_isTransitiveRightCosetAction calG).mpr ⟨hcard, htrans⟩)
    hsub v k l m

/-- **Combinatorial transfer for regular PDSs** (coset-transitivity form). -/
theorem isRegularMulPDS_transferFinset_iff_of_cosetAction [Fintype G] [DecidableEq G]
    (D : Finset G) {calG : Subgroup (RightAutSemidirect G)} [Fintype calG]
    (hsub : calG ≤ stabilizerSubgroup D) (hcard : Fintype.card calG = Fintype.card G)
    [(translationCore calG).Normal] (htrans : IsTransitiveRightCosetAction calG) (v k l m : ℕ) :
    (transferFinset D calG).IsRegularMulPDS v k l m ↔ D.IsRegularMulPDS v k l m :=
  isRegularMulPDS_transferFinset_iff D
    ((isRegularBaseOrbit_iff_card_and_isTransitiveRightCosetAction calG).mpr ⟨hcard, htrans⟩)
    hsub v k l m

/-- **Combinatorial transfer for Type II PDSs** (coset-transitivity form). -/
theorem isTypeIIMulPDS_transferFinset_iff_of_cosetAction [Fintype G] [DecidableEq G]
    (D : Finset G) {calG : Subgroup (RightAutSemidirect G)} [Fintype calG]
    (hsub : calG ≤ stabilizerSubgroup D) (hcard : Fintype.card calG = Fintype.card G)
    [(translationCore calG).Normal] (htrans : IsTransitiveRightCosetAction calG) (v k l m : ℕ) :
    (transferFinset D calG).IsTypeIIMulPDS v k l m ↔ D.IsTypeIIMulPDS v k l m :=
  isTypeIIMulPDS_transferFinset_iff D
    ((isRegularBaseOrbit_iff_card_and_isTransitiveRightCosetAction calG).mpr ⟨hcard, htrans⟩)
    hsub v k l m

/-- **Combinatorial transfer for relative difference sets** (coset-transitivity form). -/
theorem isMulRelativeDifferenceSet_transferFinset_iff_of_cosetAction [Fintype G] [DecidableEq G]
    (R : Finset G) (U : Subgroup G) {calG : Subgroup (RightAutSemidirect G)} [Fintype calG]
    (hsub : calG ≤ stabilizerSubgroup R) (hU : ∀ z ∈ calG, ∀ u ∈ U, z.aut u ∈ U)
    (hcard : Fintype.card calG = Fintype.card G) [(translationCore calG).Normal]
    (htrans : IsTransitiveRightCosetAction calG) (m u k l : ℕ) :
    (transferFinset R calG).IsMulRelativeDifferenceSet m u k l (transferSubgroup U calG hU) ↔
      R.IsMulRelativeDifferenceSet m u k l U :=
  isMulRelativeDifferenceSet_transferFinset_iff R U
    ((isRegularBaseOrbit_iff_card_and_isTransitiveRightCosetAction calG).mpr ⟨hcard, htrans⟩)
    hsub hU m u k l

/-- **Unconditional forward RDS transfer when `l ≠ 0`** (coset-transitivity form). -/
theorem isMulRelativeDifferenceSet_transferFinset_of_cosetAction_of_ne_zero
    [Fintype G] [DecidableEq G] {R : Finset G} {U : Subgroup G} {m u k l : ℕ}
    (hR : R.IsMulRelativeDifferenceSet m u k l U) (hl : l ≠ 0)
    {calG : Subgroup (RightAutSemidirect G)} [Fintype calG]
    (hsub : calG ≤ stabilizerSubgroup R) (hcard : Fintype.card calG = Fintype.card G)
    [(translationCore calG).Normal] (htrans : IsTransitiveRightCosetAction calG) :
    (transferFinset R calG).IsMulRelativeDifferenceSet m u k l
      (transferSubgroup U calG fun _ hz _ hu ↦ hR.aut_mem_subgroup_of_ne_zero hl (hsub hz) hu) :=
  isMulRelativeDifferenceSet_transferFinset_of_ne_zero hR hl
    ((isRegularBaseOrbit_iff_card_and_isTransitiveRightCosetAction calG).mpr ⟨hcard, htrans⟩) hsub

/-- **Combinatorial transfer for external difference families** (coset-transitivity form). -/
theorem isMulExternalDifferenceFamily_transferFinset_iff_of_cosetAction [Fintype G] [DecidableEq G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → Finset G)
    {calG : Subgroup (RightAutSemidirect G)} [Fintype calG]
    (hsub : ∀ i : ι, calG ≤ stabilizerSubgroup (F i))
    (hcard : Fintype.card calG = Fintype.card G) [(translationCore calG).Normal]
    (htrans : IsTransitiveRightCosetAction calG) (v m k l : ℕ) :
    IsMulExternalDifferenceFamily v m k l (fun i ↦ transferFinset (F i) calG) ↔
      IsMulExternalDifferenceFamily v m k l F :=
  isMulExternalDifferenceFamily_transferFinset_iff F
    ((isRegularBaseOrbit_iff_card_and_isTransitiveRightCosetAction calG).mpr ⟨hcard, htrans⟩)
    hsub v m k l

/-- **Combinatorial transfer for external partial difference families** (coset-transitivity
form). -/
theorem isMulExternalPartialDifferenceFamily_transferFinset_iff_of_cosetAction
    [Fintype G] [DecidableEq G] {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → Finset G)
    {calG : Subgroup (RightAutSemidirect G)} [Fintype calG]
    (hsub : ∀ i : ι, calG ≤ stabilizerSubgroup (F i))
    (hcard : Fintype.card calG = Fintype.card G) [(translationCore calG).Normal]
    (htrans : IsTransitiveRightCosetAction calG) (v m k l μ : ℕ) :
    IsMulExternalPartialDifferenceFamily v m k l μ (fun i ↦ transferFinset (F i) calG) ↔
      IsMulExternalPartialDifferenceFamily v m k l μ F :=
  isMulExternalPartialDifferenceFamily_transferFinset_iff F
    ((isRegularBaseOrbit_iff_card_and_isTransitiveRightCosetAction calG).mpr ⟨hcard, htrans⟩)
    hsub v m k l μ

end CombinatorialTransfer

/-! ### Equivariant cyclic and index-2 transfer subgroup constructors -/

section EquivariantSubgroups

variable {G : Type*} [Group G]

private lemma apply_pow_eq_of_comm {m : ℕ} [NeZero m] (π : G →* Multiplicative (ZMod m))
    (φ : MulAut G) (hπφ : ∀ g : G, π (φ g) = π g) :
    ∀ n : ℕ, ∀ g : G, π ((φ ^ n) g) = π g
  | 0, _ => by simp
  | n + 1, g => by rw [pow_succ', MulAut.mul_apply, hπφ, apply_pow_eq_of_comm π φ hπφ n]

/-- The **equivariant cyclic extension subgroup** `calG(π, φ) ≤ RightAutSemidirect G` attached to
`π : G →* Multiplicative (ZMod m)` (`m ≥ 1`) and `φ : MulAut G` with `φ ^ m = 1` and
`∀ g, π (φ g) = π g`, consisting of `(φ ^ (π g).toAdd.val, g)`. -/
def cyclicExtensionSubgroup {m : ℕ} [NeZero m] (π : G →* Multiplicative (ZMod m)) (φ : MulAut G)
    (hφm : φ ^ m = 1) (hπφ : ∀ g : G, π (φ g) = π g) :
    Subgroup (RightAutSemidirect G) where
  carrier := {z : RightAutSemidirect G | z.aut = φ ^ (π z.elem).toAdd.val}
  one_mem' := by change (1 : MulAut G) = φ ^ (π 1).toAdd.val; simp
  mul_mem' {x y} hx hy := by
    change y.aut * x.aut = φ ^ (π (y.aut x.elem * y.elem)).toAdd.val
    have hx' : x.aut = φ ^ (π x.elem).toAdd.val := hx
    have hy' : y.aut = φ ^ (π y.elem).toAdd.val := hy
    have hπmul : π (y.aut x.elem * y.elem) = π x.elem * π y.elem := by
      rw [map_mul, hy', apply_pow_eq_of_comm π φ hπφ]
    rw [hπmul, hy', hx', ← pow_add, toAdd_mul, ZMod.val_add]
    have hmod : ∀ a : ℕ, φ ^ (a % m) = φ ^ a := fun a ↦ by
      conv_rhs => rw [← Nat.div_add_mod a m]
      rw [pow_add, pow_mul, hφm, one_pow, one_mul]
    rw [hmod, add_comm]
  inv_mem' {x} hx := by
    change x.aut⁻¹ = φ ^ (π (x.aut⁻¹ x.elem⁻¹)).toAdd.val
    have hx' : x.aut = φ ^ (π x.elem).toAdd.val := hx
    have hpow_inv : ∀ n : ℕ, ∀ g : G, π ((φ ^ n)⁻¹ g) = π g := fun n g ↦ by
      simpa [MulAut.apply_inv_self] using (apply_pow_eq_of_comm π φ hπφ n ((φ ^ n)⁻¹ g)).symm
    rw [show π (x.aut⁻¹ x.elem⁻¹) = (π x.elem)⁻¹ by rw [hx', hpow_inv, map_inv], hx', toAdd_inv]
    have hval_add : (-(π x.elem).toAdd).val + (π x.elem).toAdd.val ≡ 0 [MOD m] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, neg_add_cancel, Nat.cast_zero]
    rcases Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hval_add) with ⟨q, hq⟩
    have hmul1 : φ ^ (-(π x.elem).toAdd).val * φ ^ (π x.elem).toAdd.val = 1 := by
      rw [← pow_add, hq, pow_mul, hφm, one_pow]
    exact (eq_inv_of_mul_eq_one_left hmul1).symm

/-- Carrier equality unfolding `RightAutSemidirect.cyclicExtensionSubgroup`. -/
lemma cyclicExtensionSubgroup_def {m : ℕ} [NeZero m] (π : G →* Multiplicative (ZMod m))
    (φ : MulAut G) (hφm : φ ^ m = 1) (hπφ : ∀ g : G, π (φ g) = π g) :
    (cyclicExtensionSubgroup π φ hφm hπφ : Set (RightAutSemidirect G)) =
      {z : RightAutSemidirect G | z.aut = φ ^ (π z.elem).toAdd.val} := rfl

@[simp, grind =]
theorem mem_cyclicExtensionSubgroup_iff {m : ℕ} [NeZero m] (π : G →* Multiplicative (ZMod m))
    (φ : MulAut G) (hφm : φ ^ m = 1) (hπφ : ∀ g : G, π (φ g) = π g)
    {z : RightAutSemidirect G} :
    z ∈ cyclicExtensionSubgroup π φ hφm hπφ ↔ z.aut = φ ^ (π z.elem).toAdd.val := Iff.rfl

/-- Every `cyclicExtensionSubgroup π φ hφm hπφ` automatically has a regular base orbit. -/
theorem isRegularBaseOrbit_cyclicExtensionSubgroup {m : ℕ} [NeZero m]
    (π : G →* Multiplicative (ZMod m)) (φ : MulAut G) (hφm : φ ^ m = 1)
    (hπφ : ∀ g : G, π (φ g) = π g) :
    IsRegularBaseOrbit (cyclicExtensionSubgroup π φ hφm hπφ) := by
  refine ⟨fun x y hxy ↦ Subtype.ext ?_, fun g ↦ ⟨⟨⟨φ ^ (π g).toAdd.val, g⟩, rfl⟩, rfl⟩⟩
  dsimp only at hxy
  refine RightAutSemidirect.ext ?_ hxy
  rw [(mem_cyclicExtensionSubgroup_iff π φ hφm hπφ).mp x.property,
    (mem_cyclicExtensionSubgroup_iff π φ hφm hπφ).mp y.property, hxy]

/-- If `φ ∈ D.mulAutStabilizer`, then `cyclicExtensionSubgroup π φ hφm hπφ ≤ stabilizerSubgroup D`.
-/
theorem cyclicExtensionSubgroup_le_stabilizerSubgroup {m : ℕ} [NeZero m]
    (π : G →* Multiplicative (ZMod m)) (φ : MulAut G) (hφm : φ ^ m = 1)
    (hπφ : ∀ g : G, π (φ g) = π g) {D : Finset G} (hφD : φ ∈ D.mulAutStabilizer) :
    cyclicExtensionSubgroup π φ hφm hπφ ≤ stabilizerSubgroup D := fun _ hz ↦ by
  rw [mem_stabilizerSubgroup_iff, (mem_cyclicExtensionSubgroup_iff π φ hφm hπφ).mp hz]
  exact D.mulAutStabilizer.pow_mem hφD _

/-- The translation core of `cyclicExtensionSubgroup π φ hφm hπφ` contains `π.ker`. -/
theorem ker_le_translationCore_cyclicExtensionSubgroup {m : ℕ} [NeZero m]
    (π : G →* Multiplicative (ZMod m)) (φ : MulAut G) (hφm : φ ^ m = 1)
    (hπφ : ∀ g : G, π (φ g) = π g) :
    π.ker ≤ translationCore (cyclicExtensionSubgroup π φ hφm hπφ) := fun _ hg ↦ by
  rw [mem_translationCore_iff, mem_cyclicExtensionSubgroup_iff, translationHom_aut,
    translationHom_elem, MonoidHom.mem_ker.mp hg]
  simp

/-- Non-commutativity criterion for `cyclicExtensionSubgroup π φ hφm hπφ`: if `x ∈ π.ker` and
`g ∈ G` satisfy `(φ ^ (π g).toAdd.val) x * g ≠ g * x`, then the group is non-abelian. -/
theorem not_commute_cyclicExtensionSubgroup {m : ℕ} [NeZero m]
    (π : G →* Multiplicative (ZMod m)) (φ : MulAut G) (hφm : φ ^ m = 1)
    (hπφ : ∀ g : G, π (φ g) = π g) {x g : G} (hx : x ∈ π.ker)
    (hne : (φ ^ (π g).toAdd.val) x * g ≠ g * x) :
    ¬ ∀ a b : cyclicExtensionSubgroup π φ hφm hπφ, a * b = b * a := by
  intro hcomm
  let a : cyclicExtensionSubgroup π φ hφm hπφ :=
    ⟨translationHom G x, ker_le_translationCore_cyclicExtensionSubgroup π φ hφm hπφ hx⟩
  let b : cyclicExtensionSubgroup π φ hφm hπφ := ⟨⟨φ ^ (π g).toAdd.val, g⟩, rfl⟩
  have hab := congrArg (fun z : cyclicExtensionSubgroup π φ hφm hπφ ↦ z.val.elem) (hcomm a b)
  simp only [Subgroup.coe_mul, mul_elem, a, b, translationHom_aut, translationHom_elem,
    MulAut.one_apply] at hab
  exact hne hab

/-- Index-2 specialization `indexTwoSubgroup π φ hφ2 hπφ` of `cyclicExtensionSubgroup` for an
involution `φ` (`φ ^ 2 = 1`) commuting with `π : G →* Multiplicative (ZMod 2)`. -/
def indexTwoSubgroup (π : G →* Multiplicative (ZMod 2)) (φ : MulAut G)
    (hφ2 : φ ^ 2 = 1) (hπφ : ∀ g : G, π (φ g) = π g) :
    Subgroup (RightAutSemidirect G) :=
  cyclicExtensionSubgroup π φ hφ2 hπφ

/-- Definitional unfolding of `RightAutSemidirect.indexTwoSubgroup`. -/
lemma indexTwoSubgroup_def (π : G →* Multiplicative (ZMod 2)) (φ : MulAut G)
    (hφ2 : φ ^ 2 = 1) (hπφ : ∀ g : G, π (φ g) = π g) :
    indexTwoSubgroup π φ hφ2 hπφ = cyclicExtensionSubgroup π φ hφ2 hπφ := rfl

@[simp, grind =]
theorem mem_indexTwoSubgroup_iff (π : G →* Multiplicative (ZMod 2)) (φ : MulAut G)
    (hφ2 : φ ^ 2 = 1) (hπφ : ∀ g : G, π (φ g) = π g) {z : RightAutSemidirect G} :
    z ∈ indexTwoSubgroup π φ hφ2 hπφ ↔ z.aut = φ ^ (π z.elem).toAdd.val := Iff.rfl

/-- Every `indexTwoSubgroup π φ hφ2 hπφ` has a regular base orbit. -/
theorem isRegularBaseOrbit_indexTwoSubgroup (π : G →* Multiplicative (ZMod 2)) (φ : MulAut G)
    (hφ2 : φ ^ 2 = 1) (hπφ : ∀ g : G, π (φ g) = π g) :
    IsRegularBaseOrbit (indexTwoSubgroup π φ hφ2 hπφ) :=
  isRegularBaseOrbit_cyclicExtensionSubgroup π φ hφ2 hπφ

/-- If `φ ∈ D.mulAutStabilizer`, then `indexTwoSubgroup π φ hφ2 hπφ ≤ stabilizerSubgroup D`. -/
theorem indexTwoSubgroup_le_stabilizerSubgroup (π : G →* Multiplicative (ZMod 2)) (φ : MulAut G)
    (hφ2 : φ ^ 2 = 1) (hπφ : ∀ g : G, π (φ g) = π g) {D : Finset G}
    (hφD : φ ∈ D.mulAutStabilizer) :
    indexTwoSubgroup π φ hφ2 hπφ ≤ stabilizerSubgroup D :=
  cyclicExtensionSubgroup_le_stabilizerSubgroup π φ hφ2 hπφ hφD

end EquivariantSubgroups

/-! ### Concrete `[Nontrivial]` positive and negative witnesses -/

section Witnesses

/-- Positive witness: `translationSubgroup (Multiplicative (ZMod 3))` acts transitively on cosets
of its translation core. -/
theorem isTransitiveRightCosetAction_translationSubgroup_zmod_three :
    let _ : (translationCore (translationSubgroup (Multiplicative (ZMod 3)))).Normal := by
      rw [translationCore_translationSubgroup]; infer_instance
    IsTransitiveRightCosetAction (translationSubgroup (Multiplicative (ZMod 3))) :=
  isTransitiveRightCosetAction_of_surjective_elem
    (isRegularBaseOrbit_translationSubgroup (Multiplicative (ZMod 3))).2

/-- Negative witness: `⊥ ≤ RightAutSemidirect (Multiplicative (ZMod 3))` does not have a regular
base orbit. -/
theorem not_isRegularBaseOrbit_bot_zmod_three :
    ¬ IsRegularBaseOrbit (⊥ : Subgroup (RightAutSemidirect (Multiplicative (ZMod 3)))) := by
  intro hreg
  obtain ⟨⟨z, hz⟩, helem⟩ := hreg.2 (Multiplicative.ofAdd (1 : ZMod 3))
  rw [Subgroup.mem_bot] at hz
  subst hz
  exact zero_ne_one (congrArg Multiplicative.toAdd helem)

/-- Positive witness for `transferFinset` RDS transfer on `Multiplicative (ZMod 4)`: transporting
`{0, 1} ⊆ ZMod 4` along `translationSubgroup` yields a `(2, 2, 2, 1)`-RDS. -/
theorem isMulRelativeDifferenceSet_transferFinset_zmod_four :
    let R : Finset (Multiplicative (ZMod 4)) :=
      ({0, 1} : Finset (ZMod 4)).map Multiplicative.ofAdd.toEmbedding
    let U : Subgroup (Multiplicative (ZMod 4)) :=
      (AddSubgroup.zmultiples (2 : ZMod 4)).toSubgroup
    let calG := translationSubgroup (Multiplicative (ZMod 4))
    let _ : Fintype calG := Fintype.ofEquiv _ (translationEquiv (Multiplicative (ZMod 4))).toEquiv
    (transferFinset R calG).IsMulRelativeDifferenceSet 2 2 2 1
      (transferSubgroup U calG fun _ hz _ hu ↦
        Finset.isMulRelativeDifferenceSet_zmod_four.aut_mem_subgroup_of_ne_zero (by decide)
          (translationSubgroup_le_stabilizerSubgroup R hz) hu) := by
  let R : Finset (Multiplicative (ZMod 4)) :=
    ({0, 1} : Finset (ZMod 4)).map Multiplicative.ofAdd.toEmbedding
  let calG := translationSubgroup (Multiplicative (ZMod 4))
  let _ : Fintype calG := Fintype.ofEquiv _ (translationEquiv (Multiplicative (ZMod 4))).toEquiv
  exact isMulRelativeDifferenceSet_transferFinset_of_ne_zero
    Finset.isMulRelativeDifferenceSet_zmod_four (by decide)
    (isRegularBaseOrbit_translationSubgroup _) (translationSubgroup_le_stabilizerSubgroup R)

/-- Positive witness for index-2 transfer on `Multiplicative (ZMod 4)`: inversion stabilizes the
Type II `(4, 2, 0, 2)`-PDS `{1, 3} ⊆ ZMod 4`, yielding a transferred Type II PDS. -/
theorem exists_indexTwoSubgroup_isTypeIIMulPDS_zmod_four :
    let D : Finset (Multiplicative (ZMod 4)) :=
      ({1, 3} : Finset (ZMod 4)).map Multiplicative.ofAdd.toEmbedding
    ∃ (calG : Subgroup (RightAutSemidirect (Multiplicative (ZMod 4)))) (_ : Fintype calG),
      IsRegularBaseOrbit calG ∧ (transferFinset D calG).IsTypeIIMulPDS 4 2 0 2 := by
  let G := Multiplicative (ZMod 4)
  let D : Finset G := ({1, 3} : Finset (ZMod 4)).map Multiplicative.ofAdd.toEmbedding
  let π : G →* Multiplicative (ZMod 2) :=
    (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toAddMonoidHom.toMultiplicative
  let φ : MulAut G := (AddEquiv.neg (ZMod 4)).toMultiplicative
  have hφ2 : φ ^ 2 = 1 := by
    ext x; change Multiplicative.ofAdd (- -Multiplicative.toAdd x) = x; simp
  have hπφ : ∀ g : G, π (φ g) = π g := fun g ↦ Multiplicative.toAdd.injective (by
    change ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (-g.toAdd) =
      ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) g.toAdd
    rw [map_neg]
    exact (by decide : ∀ a : ZMod 2, -a = a) _)
  have hφD : φ ∈ D.mulAutStabilizer := Finset.mem_mulAutStabilizer_iff.mpr fun g ↦
    ⟨fun h ↦ inv_inv g ▸ Finset.isTypeIIMulPDS_zmod_four.1.isInvClosed h,
      fun h ↦ Finset.isTypeIIMulPDS_zmod_four.1.isInvClosed h⟩
  let calG := indexTwoSubgroup π φ hφ2 hπφ
  have hreg := isRegularBaseOrbit_indexTwoSubgroup π φ hφ2 hπφ
  let _ : Fintype calG := Fintype.ofEquiv G hreg.equiv.symm
  exact ⟨calG, inferInstance, hreg,
    (isTypeIIMulPDS_transferFinset_iff D hreg
      (indexTwoSubgroup_le_stabilizerSubgroup π φ hφ2 hπφ hφD) 4 2 0 2).mpr
      Finset.isTypeIIMulPDS_zmod_four⟩

end Witnesses

end RightAutSemidirect
