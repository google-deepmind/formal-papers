module

public import PaperLib.Algebra.Quandle.Constructions

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Commutative and Latin Quandles, Generalized Alexander Quandles, and Operation Composition

Building on `PaperLib.Algebra.Quandle.Basic` and `PaperLib.Algebra.Quandle.Constructions`,
this module develops commutative and Latin shelves, racks, and quandles, constructs generalized
Alexander quandles over arbitrary groups alongside additive Alexander quandles over abelian groups,
establishes the canonical inversion isomorphism between a conjugation quandle and its opposite, and
formalizes the left-action composition of mutually distributive quandle operations on a shared
carrier.

## Main declarations
- `Shelf.IsCommutative`, `Shelf.isCommutative_iff`, `Shelf.IsCommutative.of_surjective`,
  `Shelf.isCommutative_congr`, `Shelf.IsLatin`, `Shelf.isLatin_iff`, `Shelf.isLatin_congr`,
  `Shelf.IsCommutative.isLatin`, `Shelf.IsLatin.isFaithful`, `Shelf.IsLatin.isConnected`:
  commutative and Latin shelves, racks, and quandles, closure under products, and dihedral/trivial
  `[Nontrivial]` witnesses (`Quandle.isCommutative_dihedral_three`,
  `Quandle.isLatin_dihedral_of_odd`, `Quandle.not_isLatin_dihedral_four`,
  `Quandle.not_isCommutative_dihedral_five`).
- `Quandle.GenAlexander`, `Quandle.GenAlexander.equiv`, `Quandle.GenAlexander.instQuandle`,
  `Quandle.GenAlexander.map`, `Quandle.GenAlexander.mapEquiv`, `Shelf.isLatin_genAlexander_iff`:
  generalized Alexander quandles `(G, φ)` with `x ◃ y = φ (y * x⁻¹) * x` and Latin criterion.
- `Quandle.AddAlexander`, `Quandle.AddAlexander.equiv`, `Quandle.AddAlexander.instQuandle`,
  `Quandle.AddAlexander.map`, `Quandle.AddAlexander.mapEquiv`,
  `Quandle.AddAlexander.equivGenAlexander`, `Quandle.AddAlexander.equivAlexander`,
  `Rack.isAbelian_addAlexander`, `Rack.isFaithful_addAlexander_iff`,
  `Rack.isConnected_addAlexander_iff`, `Shelf.isLatin_addAlexander_iff`: additive Alexander
  quandles `(M, φ)` with `x ◃ y = φ y + x - φ x`, mediality, faithfulness, connectedness, Latin
  criterion, and bridges to `GenAlexander` and module `Alexander` quandles.
- `Quandle.conjEquivOpposite`: canonical quandle isomorphism `Conj G ≃◃ (Conj G)ᵐᵒᵖ` via group
  inversion `x ↦ MulOpposite.op x⁻¹`.
- `Quandle.compOp`, `Quandle.compOp₃`, `Quandle.IsDistributiveOver`, `Quandle.comp`,
  `Quandle.comp₃`: binary and ternary composition of operations on a carrier, mutual left
  distributivity, composed quandle structures, and `[Nontrivial]` witnesses on `ZMod 3` and
  `ZMod 5`.

## References

* V. Bardakov, B. Chuzinov, I. Emel'yanenkov, M. Ivanov, T. Kozlovskaya, et al.,
  *Set-theoretical solutions of simplex equations*, arXiv:2206.08906 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Quandles

/-! ### Commutative and Latin Shelves, Racks, and Quandles -/

namespace Shelf

/-- A shelf `S` is commutative if `x ◃ y = y ◃ x` holds for all `x y : S`. -/
def IsCommutative (S : Type*) [Shelf S] : Prop := ∀ x y : S, x ◃ y = y ◃ x

/-- Definitional unfolding of `Shelf.IsCommutative`. -/
theorem isCommutative_def (S : Type*) [Shelf S] :
    IsCommutative S = ∀ x y : S, x ◃ y = y ◃ x := rfl

/-- Characterization of `Shelf.IsCommutative S` as `∀ x y : S, x ◃ y = y ◃ x`. -/
@[simp, grind =] theorem isCommutative_iff {S : Type*} [Shelf S] :
    IsCommutative S ↔ ∀ x y : S, x ◃ y = y ◃ x := Iff.rfl

/-- Symmetry of `◃` in a commutative shelf. -/
theorem IsCommutative.act_comm {S : Type*} [Shelf S] (h : IsCommutative S) (x y : S) :
    x ◃ y = y ◃ x := h x y

/-- Commutativity descends along surjective shelf homomorphisms. -/
theorem IsCommutative.of_surjective {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂]
    (h : IsCommutative S₁) (f : S₁ →◃ S₂) (hf : Function.Surjective f) : IsCommutative S₂ := by
  intro u v; obtain ⟨x, rfl⟩ := hf u; obtain ⟨y, rfl⟩ := hf v
  rw [← f.map_act, ← f.map_act, h x y]

/-- Commutativity is invariant under shelf equivalence. -/
theorem isCommutative_congr {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂] (e : S₁ ≃◃ S₂) :
    IsCommutative S₁ ↔ IsCommutative S₂ :=
  ⟨fun h ↦ h.of_surjective e.toShelfHom e.surjective,
    fun h ↦ h.of_surjective e.symm.toShelfHom e.symm.surjective⟩

/-- Binary Cartesian product of commutative shelves is commutative. -/
theorem IsCommutative.prod {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂]
    (h₁ : IsCommutative S₁) (h₂ : IsCommutative S₂) : IsCommutative (S₁ × S₂) :=
  fun p q ↦ Prod.ext (h₁ p.1 q.1) (h₂ p.2 q.2)

/-- Indexed direct product of commutative shelves is commutative. -/
theorem IsCommutative.pi {ι : Type*} {S : ι → Type*} [∀ i, Shelf (S i)]
    (h : ∀ i, IsCommutative (S i)) : IsCommutative (∀ i, S i) :=
  fun f g ↦ funext fun i ↦ h i (f i) (g i)

/-- A shelf `S` is Latin (right-quasigroup in the left-action convention) if right translation
`x ↦ x ◃ y` is bijective for every `y : S`. -/
def IsLatin (S : Type*) [Shelf S] : Prop := ∀ y : S, Function.Bijective (fun x : S ↦ x ◃ y)

/-- Definitional unfolding of `Shelf.IsLatin`. -/
theorem isLatin_def (S : Type*) [Shelf S] :
    IsLatin S = ∀ y : S, Function.Bijective (fun x : S ↦ x ◃ y) := rfl

/-- Characterization of `Shelf.IsLatin S` by bijectivity of every right translation `x ↦ x ◃ y`. -/
@[simp, grind =] theorem isLatin_iff {S : Type*} [Shelf S] :
    IsLatin S ↔ ∀ y : S, Function.Bijective (fun x : S ↦ x ◃ y) := Iff.rfl

/-- Being Latin transfers along a shelf equivalence. -/
theorem IsLatin.of_equiv {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂]
    (h : IsLatin S₁) (e : S₁ ≃◃ S₂) : IsLatin S₂ := by
  intro v
  have hcomp : (fun u : S₂ ↦ u ◃ v) = e ∘ (fun x : S₁ ↦ x ◃ e.symm v) ∘ e.symm := by
    ext u; simp
  rw [hcomp]
  exact e.bijective.comp ((h (e.symm v)).comp e.symm.bijective)

/-- Being Latin is invariant under shelf equivalence. -/
theorem isLatin_congr {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂] (e : S₁ ≃◃ S₂) :
    IsLatin S₁ ↔ IsLatin S₂ :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- Binary Cartesian product of Latin shelves is Latin. -/
theorem IsLatin.prod {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂]
    (h₁ : IsLatin S₁) (h₂ : IsLatin S₂) : IsLatin (S₁ × S₂) :=
  fun q ↦ (h₁ q.1).prodMap (h₂ q.2)

/-- Indexed direct product of Latin shelves is Latin. -/
theorem IsLatin.pi {ι : Type*} {S : ι → Type*} [∀ i, Shelf (S i)]
    (h : ∀ i, IsLatin (S i)) : IsLatin (∀ i, S i) := fun g ↦ by
  classical
  exact (Equiv.piCongrRight fun i ↦ Equiv.ofBijective (· ◃ g i) (h i (g i))).bijective

/-- Every commutative rack is Latin: right translation `x ↦ x ◃ y` agrees with the bijective left
translation `Rack.act' y`. -/
theorem IsCommutative.isLatin {R : Type*} [Rack R] (h : IsCommutative R) : IsLatin R := fun y ↦ by
  have heq : (fun x : R ↦ x ◃ y) = ⇑(Rack.act' y) := funext fun x ↦ h x y
  rw [heq]; exact (Rack.act' y).bijective

/-- Every Latin rack is faithful. -/
theorem IsLatin.isFaithful {R : Type*} [Rack R] (h : IsLatin R) : Rack.IsFaithful R :=
  Rack.isFaithful_iff.mpr fun x _ hxy ↦ (h x).injective (hxy x)

/-- Every nonempty Latin rack is connected (`Rack.IsConnected`). -/
theorem IsLatin.isConnected {R : Type*} [Rack R] [Nonempty R] (h : IsLatin R) :
    Rack.IsConnected R := by
  rw [Rack.isConnected_iff]; refine ⟨inferInstance, fun x y ↦ ?_⟩
  obtain ⟨z, hz⟩ := (h x).surjective y
  exact ⟨⟨Rack.innerAut z, Rack.innerAut_mem_innerAutSubgroup z⟩, hz⟩

/-- For any nontrivial type `X`, the trivial quandle `Shelf.Trivial X` is not commutative. -/
theorem not_isCommutative_trivial_of_nontrivial {X : Type*} [Nontrivial X] :
    ¬ IsCommutative (Trivial X) := by
  intro h; obtain ⟨a, b, hab⟩ := exists_pair_ne X
  exact hab (congrArg Trivial.val (h (.ofVal b) (.ofVal a)))

/-- For any nontrivial type `X`, the trivial quandle `Shelf.Trivial X` is not Latin. -/
theorem not_isLatin_trivial_of_nontrivial {X : Type*} [Nontrivial X] :
    ¬ IsLatin (Trivial X) := by
  intro h; obtain ⟨a, b, hab⟩ := exists_pair_ne X
  exact hab (congrArg Trivial.val ((h (.ofVal a)).injective rfl))

end Shelf

namespace Quandle

/-- The three-element dihedral quandle `Quandle.Dihedral 3` is commutative (`2 * x - y = -x - y`
in `ZMod 3`). -/
theorem isCommutative_dihedral_three : Shelf.IsCommutative (Dihedral 3) := by
  intro x y; ext; simp only [Dihedral.toZMod_act]
  rw [(by decide : (2 : ZMod 3) = -1)]; ring

/-- For every odd `n : ℕ`, the dihedral quandle `Quandle.Dihedral n` is Latin. -/
theorem isLatin_dihedral_of_odd {n : ℕ} (hn : Odd n) : Shelf.IsLatin (Dihedral n) := by
  intro y
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime 2 hn.coprime_two_left
  have hu : (u : ZMod n) = 2 :=
    (ZMod.coe_unitOfCoprime 2 hn.coprime_two_left).trans Nat.cast_two
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun z ↦ Dihedral.ofZMod (↑u⁻¹ * (Dihedral.toZMod z + Dihedral.toZMod y)),
      fun x ↦ Dihedral.ext ?_, fun z ↦ Dihedral.ext ?_⟩
  · simp only [Dihedral.toZMod_ofZMod, Dihedral.toZMod_act, sub_add_cancel, ← hu,
      Units.inv_mul_cancel_left]
  · simp only [Dihedral.toZMod_act, Dihedral.toZMod_ofZMod, ← hu, ← mul_assoc, Units.mul_inv,
      one_mul, add_sub_cancel_right]

/-- `Quandle.Dihedral 3` is Latin. -/
theorem isLatin_dihedral_three : Shelf.IsLatin (Dihedral 3) :=
  isCommutative_dihedral_three.isLatin

/-- `Quandle.Dihedral 4` is not Latin. -/
theorem not_isLatin_dihedral_four : ¬ Shelf.IsLatin (Dihedral 4) :=
  fun h ↦ not_isFaithful_dihedral_four h.isFaithful

/-- `Quandle.Dihedral 4` is not commutative. -/
theorem not_isCommutative_dihedral_four : ¬ Shelf.IsCommutative (Dihedral 4) :=
  fun h ↦ not_isLatin_dihedral_four h.isLatin

/-- `Quandle.Dihedral 5` is not commutative, witnessing that a Latin quandle need not be
commutative. -/
theorem not_isCommutative_dihedral_five : ¬ Shelf.IsCommutative (Dihedral 5) := by
  intro h
  have h01 := congrArg Dihedral.toZMod (h (Dihedral.ofZMod 0) (Dihedral.ofZMod 1))
  simp only [Dihedral.toZMod_act, Dihedral.toZMod_ofZMod] at h01
  exact absurd h01 (by decide)

/-- Nontrivial positive and negative witnesses for `Shelf.IsCommutative`. -/
theorem exists_nontrivial_isCommutative_and_not :
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q), Shelf.IsCommutative Q) ∧
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q), ¬ Shelf.IsCommutative Q) :=
  ⟨⟨Dihedral 3, inferInstance, inferInstance, isCommutative_dihedral_three⟩,
   ⟨Shelf.Trivial Bool, inferInstance, inferInstance,
    Shelf.not_isCommutative_trivial_of_nontrivial⟩⟩

/-- Nontrivial positive and negative witnesses for `Shelf.IsLatin`, together with a Latin
non-commutative quandle (`Dihedral 5`). -/
theorem exists_nontrivial_isLatin_and_not :
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q),
      Shelf.IsLatin Q ∧ ¬ Shelf.IsCommutative Q) ∧
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q), ¬ Shelf.IsLatin Q) :=
  have : Fact (1 < 5) := ⟨by decide⟩
  ⟨⟨Dihedral 5, inferInstance, inferInstance,
    isLatin_dihedral_of_odd ⟨2, rfl⟩, not_isCommutative_dihedral_five⟩,
   ⟨Shelf.Trivial Bool, inferInstance, inferInstance, Shelf.not_isLatin_trivial_of_nontrivial⟩⟩

/-! ### Generalized and Additive Alexander Quandles, and Opposite Conjugation -/

/-- Type wrapper equipping a group `G` and a group automorphism `φ : MulAut G` with the
generalized Alexander quandle `x ◃ y = φ (y * x⁻¹) * x`. -/
@[ext]
structure GenAlexander (G : Type*) [Group G] (φ : MulAut G) where
  /-- Wraps an element of `G` into `Quandle.GenAlexander G φ`. -/
  ofVal ::
  /-- Extracts the underlying element of `G`. -/
  val : G

namespace GenAlexander
section Group
variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- Extracting `.val` after `Quandle.GenAlexander.ofVal` recovers `g`. -/
@[simp] theorem val_ofVal {φ : MulAut G} (g : G) : (ofVal g : GenAlexander G φ).val = g := rfl

/-- Wrapping `x.val` via `Quandle.GenAlexander.ofVal` recovers `x`. -/
@[simp] theorem ofVal_val {φ : MulAut G} (x : GenAlexander G φ) : ofVal x.val = x := rfl

variable (G) in
/-- Canonical bijection between `Quandle.GenAlexander G φ` and `G`. -/
def equiv (φ : MulAut G) : GenAlexander G φ ≃ G := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `Quandle.GenAlexander.equiv G φ`. -/
@[simp, grind =] theorem equiv_apply {φ : MulAut G} (x : GenAlexander G φ) :
    equiv G φ x = x.val := rfl

/-- Evaluation of `(Quandle.GenAlexander.equiv G φ).symm`. -/
@[simp, grind =] theorem equiv_symm_apply {φ : MulAut G} (g : G) :
    (equiv G φ).symm g = ofVal g := rfl

/-- `Quandle.GenAlexander G φ` is always nonempty (`ofVal 1`). -/
instance instNonempty (φ : MulAut G) : Nonempty (GenAlexander G φ) := ⟨ofVal 1⟩

/-- `Quandle.GenAlexander G φ` is inhabited by `ofVal 1`. -/
instance instInhabited (φ : MulAut G) : Inhabited (GenAlexander G φ) := ⟨ofVal 1⟩

/-- `Quandle.GenAlexander G φ` is a subsingleton whenever `G` is a subsingleton. -/
instance instSubsingleton (φ : MulAut G) [Subsingleton G] : Subsingleton (GenAlexander G φ) :=
  (equiv G φ).injective.subsingleton

/-- `Quandle.GenAlexander G φ` is nontrivial whenever `G` is nontrivial. -/
instance instNontrivial (φ : MulAut G) [Nontrivial G] : Nontrivial (GenAlexander G φ) :=
  (equiv G φ).symm.injective.nontrivial

/-- `Quandle.GenAlexander G φ` is finite whenever `G` is finite. -/
instance instFinite (φ : MulAut G) [Finite G] : Finite (GenAlexander G φ) :=
  Finite.of_equiv G (equiv G φ).symm

/-- `Quandle.GenAlexander G φ` carries a canonical `Fintype` structure whenever `G` does. -/
instance instFintype (φ : MulAut G) [Fintype G] : Fintype (GenAlexander G φ) :=
  Fintype.ofEquiv G (equiv G φ).symm

/-- `Quandle.GenAlexander G φ` inherits decidable equality from `G`. -/
instance instDecidableEq (φ : MulAut G) [DecidableEq G] : DecidableEq (GenAlexander G φ) :=
  (equiv G φ).decidableEq

/-- Generalized Alexander quandle structure on `Quandle.GenAlexander G φ`, with forward operation
`x ◃ y = φ (y * x⁻¹) * x` and inverse operation `x ◃⁻¹ y = φ.symm (y * x⁻¹) * x`. -/
instance instQuandle (φ : MulAut G) : Quandle (GenAlexander G φ) where
  act x y := ofVal (φ (y.val * x.val⁻¹) * x.val)
  invAct x y := ofVal (φ.symm (y.val * x.val⁻¹) * x.val)
  self_distrib {x y z} := GenAlexander.ext <| by
    dsimp
    have hinner :
        φ (z.val * x.val⁻¹) * x.val * (φ (y.val * x.val⁻¹) * x.val)⁻¹ =
          φ (z.val * y.val⁻¹) := by
      calc φ (z.val * x.val⁻¹) * x.val * (φ (y.val * x.val⁻¹) * x.val)⁻¹ =
            φ (z.val * x.val⁻¹) * (φ (y.val * x.val⁻¹))⁻¹ := by group
        _ = φ ((z.val * x.val⁻¹) * (y.val * x.val⁻¹)⁻¹) := by rw [← map_inv, ← map_mul]
        _ = φ (z.val * y.val⁻¹) := by congr 1; group
    rw [hinner, mul_assoc (φ (z.val * y.val⁻¹)) y.val x.val⁻¹, map_mul, mul_assoc]
  left_inv x y := GenAlexander.ext <| by
    dsimp; rw [mul_inv_cancel_right, φ.symm_apply_apply, inv_mul_cancel_right]
  right_inv x y := GenAlexander.ext <| by
    dsimp; rw [mul_inv_cancel_right, φ.apply_symm_apply, inv_mul_cancel_right]
  fix {x} := GenAlexander.ext <| by
    dsimp; rw [mul_inv_cancel, map_one, one_mul]

/-- Forward quandle operation on `Quandle.GenAlexander G φ`: `φ (y * x⁻¹) * x`. -/
@[simp, grind =] theorem act_eq {φ : MulAut G} (x y : GenAlexander G φ) :
    x ◃ y = ofVal (φ (y.val * x.val⁻¹) * x.val) := rfl

/-- Inverse quandle operation on `Quandle.GenAlexander G φ`: `φ.symm (y * x⁻¹) * x`. -/
@[simp, grind =] theorem invAct_eq {φ : MulAut G} (x y : GenAlexander G φ) :
    x ◃⁻¹ y = ofVal (φ.symm (y.val * x.val⁻¹) * x.val) := rfl

/-- Every group homomorphism `f : G →* H` intertwining `φ` and `ψ` induces a quandle homomorphism
`GenAlexander G φ →◃ GenAlexander H ψ`. -/
def map (φ : MulAut G) (ψ : MulAut H) (f : G →* H) (hf : ∀ g, f (φ g) = ψ (f g)) :
    GenAlexander G φ →◃ GenAlexander H ψ where
  toFun x := ofVal (f x.val)
  map_act' {x y} := by ext; simp [hf]

/-- Evaluation of `Quandle.GenAlexander.map φ ψ f hf`. -/
@[simp, grind =] theorem map_apply (φ : MulAut G) (ψ : MulAut H) (f : G →* H)
    (hf : ∀ g, f (φ g) = ψ (f g)) (x : GenAlexander G φ) :
    map φ ψ f hf x = ofVal (φ := ψ) (f x.val) := rfl

/-- `Quandle.GenAlexander.map` sends `MonoidHom.id G` to `ShelfHom.id (GenAlexander G φ)`. -/
@[simp] theorem map_id (φ : MulAut G) :
    map φ φ (MonoidHom.id G) (fun _ ↦ rfl) = ShelfHom.id (GenAlexander G φ) := by ext x; rfl

/-- Composition law for `Quandle.GenAlexander.map`. -/
theorem map_comp (φ : MulAut G) (ψ : MulAut H) (χ : MulAut K)
    (g : H →* K) (hg : ∀ h, g (ψ h) = χ (g h))
    (f : G →* H) (hf : ∀ x, f (φ x) = ψ (f x)) :
    map φ χ (g.comp f) (fun x ↦ by simp [hf, hg]) = (map ψ χ g hg).comp (map φ ψ f hf) := by
  ext x; rfl

/-- Every group isomorphism `e : G ≃* H` intertwining `φ` and `ψ` induces a quandle isomorphism
`GenAlexander G φ ≃◃ GenAlexander H ψ`. -/
def mapEquiv (φ : MulAut G) (ψ : MulAut H) (e : G ≃* H) (he : ∀ g, e (φ g) = ψ (e g)) :
    GenAlexander G φ ≃◃ GenAlexander H ψ :=
  { (equiv G φ).trans (e.toEquiv.trans (equiv H ψ).symm) with
    map_act' := by intro x y; ext; simp [he] }

/-- Evaluation of `Quandle.GenAlexander.mapEquiv φ ψ e he`. -/
@[simp, grind =] theorem mapEquiv_apply (φ : MulAut G) (ψ : MulAut H) (e : G ≃* H)
    (he : ∀ g, e (φ g) = ψ (e g)) (x : GenAlexander G φ) :
    mapEquiv φ ψ e he x = ofVal (φ := ψ) (e x.val) := rfl

/-- Evaluation of `(Quandle.GenAlexander.mapEquiv φ ψ e he).symm`. -/
@[simp, grind =] theorem mapEquiv_symm_apply (φ : MulAut G) (ψ : MulAut H) (e : G ≃* H)
    (he : ∀ g, e (φ g) = ψ (e g)) (y : GenAlexander H ψ) :
    (mapEquiv φ ψ e he).symm y = ofVal (φ := φ) (e.symm y.val) := rfl

/-- `Quandle.GenAlexander.mapEquiv` preserves `MulEquiv.refl G`. -/
@[simp] theorem mapEquiv_refl (φ : MulAut G) :
    mapEquiv φ φ (MulEquiv.refl G) (fun _ ↦ rfl) = ShelfEquiv.refl (GenAlexander G φ) := by
  ext x; rfl

/-- Composition law for `Quandle.GenAlexander.mapEquiv`. -/
theorem mapEquiv_trans (φ : MulAut G) (ψ : MulAut H) (χ : MulAut K)
    (e₁ : G ≃* H) (he₁ : ∀ g, e₁ (φ g) = ψ (e₁ g))
    (e₂ : H ≃* K) (he₂ : ∀ h, e₂ (ψ h) = χ (e₂ h)) :
    mapEquiv φ χ (e₁.trans e₂) (fun g ↦ by simp [he₁, he₂]) =
      (mapEquiv φ ψ e₁ he₁).trans (mapEquiv ψ χ e₂ he₂) := by ext x; rfl

end Group
end GenAlexander

/-- Type wrapper equipping an additive commutative group `M` and an additive group automorphism
`φ : AddAut M` with the additive Alexander quandle `x ◃ y = φ y + x - φ x`. -/
@[ext]
structure AddAlexander (M : Type*) [AddCommGroup M] (φ : AddAut M) where
  /-- Wraps an element of `M` into `Quandle.AddAlexander M φ`. -/
  ofVal ::
  /-- Extracts the underlying element of `M`. -/
  val : M

namespace AddAlexander
section AddCommGroup
variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

/-- Extracting `.val` after `Quandle.AddAlexander.ofVal` recovers `m`. -/
@[simp] theorem val_ofVal {φ : AddAut M} (m : M) : (ofVal m : AddAlexander M φ).val = m := rfl

/-- Wrapping `x.val` via `Quandle.AddAlexander.ofVal` recovers `x`. -/
@[simp] theorem ofVal_val {φ : AddAut M} (x : AddAlexander M φ) : ofVal x.val = x := rfl

variable (M) in
/-- Canonical bijection between `Quandle.AddAlexander M φ` and `M`. -/
def equiv (φ : AddAut M) : AddAlexander M φ ≃ M := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `Quandle.AddAlexander.equiv M φ`. -/
@[simp, grind =] theorem equiv_apply {φ : AddAut M} (x : AddAlexander M φ) :
    equiv M φ x = x.val := rfl

/-- Evaluation of `(Quandle.AddAlexander.equiv M φ).symm`. -/
@[simp, grind =] theorem equiv_symm_apply {φ : AddAut M} (m : M) :
    (equiv M φ).symm m = ofVal m := rfl

/-- `Quandle.AddAlexander M φ` is always nonempty (`ofVal 0`). -/
instance instNonempty (φ : AddAut M) : Nonempty (AddAlexander M φ) := ⟨ofVal 0⟩

/-- `Quandle.AddAlexander M φ` is inhabited by `ofVal 0`. -/
instance instInhabited (φ : AddAut M) : Inhabited (AddAlexander M φ) := ⟨ofVal 0⟩

/-- `Quandle.AddAlexander M φ` is a subsingleton whenever `M` is a subsingleton. -/
instance instSubsingleton (φ : AddAut M) [Subsingleton M] : Subsingleton (AddAlexander M φ) :=
  (equiv M φ).injective.subsingleton

/-- `Quandle.AddAlexander M φ` is nontrivial whenever `M` is nontrivial. -/
instance instNontrivial (φ : AddAut M) [Nontrivial M] : Nontrivial (AddAlexander M φ) :=
  (equiv M φ).symm.injective.nontrivial

/-- `Quandle.AddAlexander M φ` is finite whenever `M` is finite. -/
instance instFinite (φ : AddAut M) [Finite M] : Finite (AddAlexander M φ) :=
  Finite.of_equiv M (equiv M φ).symm

/-- `Quandle.AddAlexander M φ` carries a canonical `Fintype` structure whenever `M` does. -/
instance instFintype (φ : AddAut M) [Fintype M] : Fintype (AddAlexander M φ) :=
  Fintype.ofEquiv M (equiv M φ).symm

/-- `Quandle.AddAlexander M φ` inherits decidable equality from `M`. -/
instance instDecidableEq (φ : AddAut M) [DecidableEq M] : DecidableEq (AddAlexander M φ) :=
  (equiv M φ).decidableEq

/-- Additive Alexander quandle structure on `Quandle.AddAlexander M φ`, with forward operation
`x ◃ y = φ y + x - φ x` and inverse operation `x ◃⁻¹ y = φ.symm y + x - φ.symm x`. -/
instance instQuandle (φ : AddAut M) : Quandle (AddAlexander M φ) where
  act x y := ofVal (φ y.val + x.val - φ x.val)
  invAct x y := ofVal (φ.symm y.val + x.val - φ.symm x.val)
  self_distrib := AddAlexander.ext <| by dsimp; simp only [map_sub, map_add]; abel
  left_inv _ _ := AddAlexander.ext <| by
    dsimp; simp only [map_sub, map_add, AddEquiv.symm_apply_apply]; abel
  right_inv _ _ := AddAlexander.ext <| by
    dsimp; simp only [map_sub, map_add, AddEquiv.apply_symm_apply]; abel
  fix := AddAlexander.ext <| by dsimp; abel

/-- Forward quandle operation on `Quandle.AddAlexander M φ`: `φ y + x - φ x`. -/
@[simp, grind =] theorem act_eq {φ : AddAut M} (x y : AddAlexander M φ) :
    x ◃ y = ofVal (φ y.val + x.val - φ x.val) := rfl

/-- Inverse quandle operation on `Quandle.AddAlexander M φ`: `φ.symm y + x - φ.symm x`. -/
@[simp, grind =] theorem invAct_eq {φ : AddAut M} (x y : AddAlexander M φ) :
    x ◃⁻¹ y = ofVal (φ.symm y.val + x.val - φ.symm x.val) := rfl

/-- Every additive group homomorphism `f : M →+ N` intertwining `φ` and `ψ` induces a quandle
homomorphism `AddAlexander M φ →◃ AddAlexander N ψ`. -/
def map (φ : AddAut M) (ψ : AddAut N) (f : M →+ N) (hf : ∀ m, f (φ m) = ψ (f m)) :
    AddAlexander M φ →◃ AddAlexander N ψ where
  toFun x := ofVal (f x.val)
  map_act' {x y} := by ext; simp [hf]

/-- Evaluation of `Quandle.AddAlexander.map φ ψ f hf`. -/
@[simp, grind =] theorem map_apply (φ : AddAut M) (ψ : AddAut N) (f : M →+ N)
    (hf : ∀ m, f (φ m) = ψ (f m)) (x : AddAlexander M φ) :
    map φ ψ f hf x = ofVal (φ := ψ) (f x.val) := rfl

/-- `Quandle.AddAlexander.map` sends `AddMonoidHom.id M` to `ShelfHom.id (AddAlexander M φ)`. -/
@[simp] theorem map_id (φ : AddAut M) :
    map φ φ (AddMonoidHom.id M) (fun _ ↦ rfl) = ShelfHom.id (AddAlexander M φ) := by ext x; rfl

/-- Composition law for `Quandle.AddAlexander.map`. -/
theorem map_comp (φ : AddAut M) (ψ : AddAut N) (χ : AddAut P)
    (g : N →+ P) (hg : ∀ n, g (ψ n) = χ (g n))
    (f : M →+ N) (hf : ∀ m, f (φ m) = ψ (f m)) :
    map φ χ (g.comp f) (fun m ↦ by simp [hf, hg]) = (map ψ χ g hg).comp (map φ ψ f hf) := by
  ext x; rfl

/-- Every additive group isomorphism `e : M ≃+ N` intertwining `φ` and `ψ` induces a quandle
isomorphism `AddAlexander M φ ≃◃ AddAlexander N ψ`. -/
def mapEquiv (φ : AddAut M) (ψ : AddAut N) (e : M ≃+ N) (he : ∀ m, e (φ m) = ψ (e m)) :
    AddAlexander M φ ≃◃ AddAlexander N ψ :=
  { (equiv M φ).trans (e.toEquiv.trans (equiv N ψ).symm) with
    map_act' := by intro x y; ext; simp [he] }

/-- Evaluation of `Quandle.AddAlexander.mapEquiv φ ψ e he`. -/
@[simp, grind =] theorem mapEquiv_apply (φ : AddAut M) (ψ : AddAut N) (e : M ≃+ N)
    (he : ∀ m, e (φ m) = ψ (e m)) (x : AddAlexander M φ) :
    mapEquiv φ ψ e he x = ofVal (φ := ψ) (e x.val) := rfl

/-- Evaluation of `(Quandle.AddAlexander.mapEquiv φ ψ e he).symm`. -/
@[simp, grind =] theorem mapEquiv_symm_apply (φ : AddAut M) (ψ : AddAut N) (e : M ≃+ N)
    (he : ∀ m, e (φ m) = ψ (e m)) (y : AddAlexander N ψ) :
    (mapEquiv φ ψ e he).symm y = ofVal (φ := φ) (e.symm y.val) := rfl

/-- `Quandle.AddAlexander.mapEquiv` preserves `AddEquiv.refl M`. -/
@[simp] theorem mapEquiv_refl (φ : AddAut M) :
    mapEquiv φ φ (AddEquiv.refl M) (fun _ ↦ rfl) = ShelfEquiv.refl (AddAlexander M φ) := by
  ext x; rfl

/-- Composition law for `Quandle.AddAlexander.mapEquiv`. -/
theorem mapEquiv_trans (φ : AddAut M) (ψ : AddAut N) (χ : AddAut P)
    (e₁ : M ≃+ N) (he₁ : ∀ m, e₁ (φ m) = ψ (e₁ m))
    (e₂ : N ≃+ P) (he₂ : ∀ n, e₂ (ψ n) = χ (e₂ n)) :
    mapEquiv φ χ (e₁.trans e₂) (fun m ↦ by simp [he₁, he₂]) =
      (mapEquiv φ ψ e₁ he₁).trans (mapEquiv ψ χ e₂ he₂) := by ext x; rfl

end AddCommGroup

/-- Canonical quandle isomorphism identifying `Quandle.AddAlexander M φ` with the generalized
Alexander quandle `Quandle.GenAlexander (Multiplicative M) φ.toMultiplicative`. -/
def equivGenAlexander (M : Type*) [AddCommGroup M] (φ : AddAut M) :
    AddAlexander M φ ≃◃ GenAlexander (Multiplicative M) φ.toMultiplicative where
  toFun x := GenAlexander.ofVal (Multiplicative.ofAdd x.val)
  invFun y := ofVal (Multiplicative.toAdd y.val)
  left_inv _ := rfl
  right_inv _ := rfl
  map_act' {x y} := GenAlexander.ext <| by
    change Multiplicative.ofAdd (φ y.val + x.val - φ x.val) =
      Multiplicative.ofAdd (φ (y.val + -x.val) + x.val)
    congr 1; rw [← sub_eq_add_neg, map_sub]; abel

/-- Evaluation of `Quandle.AddAlexander.equivGenAlexander M φ`. -/
@[simp, grind =] theorem equivGenAlexander_apply {M : Type*} [AddCommGroup M] {φ : AddAut M}
    (x : AddAlexander M φ) :
    equivGenAlexander M φ x =
      GenAlexander.ofVal (φ := φ.toMultiplicative) (Multiplicative.ofAdd x.val) := rfl

/-- Evaluation of `(Quandle.AddAlexander.equivGenAlexander M φ).symm`. -/
@[simp, grind =] theorem equivGenAlexander_symm_apply {M : Type*} [AddCommGroup M] {φ : AddAut M}
    (y : GenAlexander (Multiplicative M) φ.toMultiplicative) :
    (equivGenAlexander M φ).symm y = ofVal (φ := φ) (Multiplicative.toAdd y.val) := rfl

/-- Canonical quandle isomorphism identifying
`Quandle.AddAlexander M (DistribMulAction.toAddEquiv M t)` with the module Alexander quandle
`Quandle.Alexander R M t` for a unit `t : Rˣ`. -/
def equivAlexander (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] (t : Rˣ) :
    AddAlexander M (DistribMulAction.toAddEquiv M t) ≃◃ Alexander R M t where
  toFun x := Alexander.ofVal x.val
  invFun y := ofVal y.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_act' {x y} := Alexander.ext <| by
    simp only [act_eq, val_ofVal, Alexander.act_eq, Alexander.val_ofVal,
      DistribMulAction.toAddEquiv_apply, Units.smul_def, sub_smul, one_smul, add_sub_assoc]

/-- Evaluation of `Quandle.AddAlexander.equivAlexander R M t`. -/
@[simp, grind =] theorem equivAlexander_apply {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (t : Rˣ) (x : AddAlexander M (DistribMulAction.toAddEquiv M t)) :
    equivAlexander R M t x = Alexander.ofVal (t := t) x.val := rfl

/-- Evaluation of `(Quandle.AddAlexander.equivAlexander R M t).symm`. -/
@[simp, grind =] theorem equivAlexander_symm_apply {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (t : Rˣ) (y : Alexander R M t) :
    (equivAlexander R M t).symm y = ofVal (φ := DistribMulAction.toAddEquiv M t) y.val := rfl

end AddAlexander

/-- Canonical quandle isomorphism `Conj G ≃◃ (Conj G)ᵐᵒᵖ` given by group inversion
`x ↦ MulOpposite.op x⁻¹`. -/
def conjEquivOpposite (G : Type*) [Group G] : Conj G ≃◃ (Conj G)ᵐᵒᵖ where
  toFun x := MulOpposite.op ((x : G)⁻¹ : Conj G)
  invFun y := (((MulOpposite.unop y : Conj G) : G)⁻¹ : Conj G)
  left_inv x := inv_inv (x : G)
  right_inv y := MulOpposite.rec' (fun x ↦ congrArg MulOpposite.op (inv_inv (x : G))) y
  map_act' {x y} := by
    rw [Rack.op_act_op_eq, conj_act_eq_conj, conj_invAct_eq]
    exact congrArg MulOpposite.op (by group : ((x : G) * (y : G) * (x : G)⁻¹)⁻¹ = _)

/-- Evaluation of `Quandle.conjEquivOpposite G` at `x : Conj G`. -/
@[simp, grind =] theorem conjEquivOpposite_apply {G : Type*} [Group G] (x : Conj G) :
    conjEquivOpposite G x = MulOpposite.op ((x : G)⁻¹ : Conj G) := rfl

/-- Evaluation of `(Quandle.conjEquivOpposite G).symm` at `y : (Conj G)ᵐᵒᵖ`. -/
@[simp, grind =] theorem conjEquivOpposite_symm_apply {G : Type*} [Group G] (y : (Conj G)ᵐᵒᵖ) :
    (conjEquivOpposite G).symm y = (((MulOpposite.unop y : Conj G) : G)⁻¹ : Conj G) := rfl

end Quandle

namespace Shelf

/-- `Quandle.GenAlexander G φ` is Latin iff the map `x ↦ φ x⁻¹ * x` on `G` is bijective. -/
theorem isLatin_genAlexander_iff {G : Type*} [Group G] (φ : MulAut G) :
    IsLatin (Quandle.GenAlexander G φ) ↔ Function.Bijective (fun x : G ↦ φ x⁻¹ * x) := by
  rw [isLatin_iff]
  let e := Quandle.GenAlexander.equiv G φ
  refine ⟨fun h ↦ ?_, fun hf y ↦ ?_⟩
  · have h1 : (fun x : G ↦ φ x⁻¹ * x) =
        e ∘ (fun u : Quandle.GenAlexander G φ ↦ u ◃ .ofVal 1) ∘ e.symm := by
      ext x; simp [e]
    rw [h1]; exact e.bijective.comp ((h (.ofVal 1)).comp e.symm.bijective)
  · let rMul : G ≃ G := ⟨(· * y.val), (· * y.val⁻¹), fun x ↦ by group, fun x ↦ by group⟩
    have hy : (fun u : Quandle.GenAlexander G φ ↦ u ◃ y) =
        e.symm ∘ rMul ∘ (fun x : G ↦ φ x⁻¹ * x) ∘ rMul.symm ∘ e := by
      ext u; dsimp [e, rMul]
      rw [show (u.val * y.val⁻¹)⁻¹ = y.val * u.val⁻¹ by group]; group
    rw [hy]
    exact e.symm.bijective.comp (rMul.bijective.comp
      (hf.comp (rMul.symm.bijective.comp e.bijective)))

/-- `Quandle.AddAlexander M φ` is Latin iff `x ↦ x - φ x` (`id - φ`) on `M` is bijective. -/
theorem isLatin_addAlexander_iff {M : Type*} [AddCommGroup M] (φ : AddAut M) :
    IsLatin (Quandle.AddAlexander M φ) ↔ Function.Bijective (fun x : M ↦ x - φ x) := by
  rw [isLatin_iff]
  let e := Quandle.AddAlexander.equiv M φ
  refine ⟨fun h ↦ ?_, fun hf y ↦ ?_⟩
  · have h0 : (fun x : M ↦ x - φ x) =
        e ∘ (fun u : Quandle.AddAlexander M φ ↦ u ◃ .ofVal 0) ∘ e.symm := by
      ext x; simp [e]
    rw [h0]; exact e.bijective.comp ((h (.ofVal 0)).comp e.symm.bijective)
  · let lAdd : M ≃ M :=
      ⟨(φ y.val + ·), (-(φ y.val) + ·), neg_add_cancel_left (φ y.val),
        add_neg_cancel_left (φ y.val)⟩
    have hy : (fun u : Quandle.AddAlexander M φ ↦ u ◃ y) =
        e.symm ∘ lAdd ∘ (fun x : M ↦ x - φ x) ∘ e := by
      ext u; dsimp [e, lAdd]; rw [add_sub_assoc]
    rw [hy]; exact e.symm.bijective.comp (lAdd.bijective.comp (hf.comp e.bijective))

end Shelf

namespace Rack
section AddAlexander
variable {M : Type*} [AddCommGroup M]

/-- Every additive Alexander quandle `Quandle.AddAlexander M φ` is medial (`Rack.IsAbelian`). -/
theorem isAbelian_addAlexander (φ : AddAut M) :
    Rack.IsAbelian (Quandle.AddAlexander M φ) := by
  rw [Rack.isAbelian_iff]; intro x y z w; ext
  simp only [Quandle.AddAlexander.act_eq, Quandle.AddAlexander.val_ofVal, map_sub, map_add]; abel

/-- `Quandle.AddAlexander M φ` is faithful iff `x ↦ x - φ x` on `M` is injective. -/
theorem isFaithful_addAlexander_iff (φ : AddAut M) :
    Rack.IsFaithful (Quandle.AddAlexander M φ) ↔ Function.Injective (fun x : M ↦ x - φ x) := by
  rw [Rack.isFaithful_iff]
  refine ⟨fun h m₁ m₂ hm ↦ ?_, fun hinj x y hxy ↦ ?_⟩
  · have hm' : m₁ - φ m₁ = m₂ - φ m₂ := hm
    refine congrArg Quandle.AddAlexander.val (h (.ofVal m₁) (.ofVal m₂) fun z ↦ ?_)
    ext; simp only [Quandle.AddAlexander.act_eq, Quandle.AddAlexander.val_ofVal, add_sub_assoc, hm']
  · ext; apply hinj
    simpa only [Quandle.AddAlexander.act_eq, Quandle.AddAlexander.val_ofVal, map_zero, zero_add]
      using congrArg Quandle.AddAlexander.val (hxy (.ofVal 0))

private lemma addAlexander_range_id_sub_invariant (φ : AddAut M)
    {g : Quandle.AddAlexander M φ ≃◃ Quandle.AddAlexander M φ}
    (hg : g ∈ Rack.innerAutSubgroup (Quandle.AddAlexander M φ)) :
    ∀ u : Quandle.AddAlexander M φ,
      u.val ∈ Set.range (fun m : M ↦ m - φ m) ↔
        (g u).val ∈ Set.range (fun m : M ↦ m - φ m) := by
  rw [Rack.innerAutSubgroup_def] at hg
  induction hg using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨x, rfl⟩ := hw; intro u; refine ⟨?_, ?_⟩
    · rintro ⟨m, hm⟩
      have hm' : m - φ m = u.val := hm
      refine ⟨φ m + x.val, ?_⟩
      change (φ m + x.val) - φ (φ m + x.val) = (Rack.innerAut x u).val
      rw [map_add, sub_add_eq_sub_sub, Rack.innerAut_apply, Quandle.AddAlexander.act_eq,
        Quandle.AddAlexander.val_ofVal, ← hm', map_sub]
      simp only [sub_eq_add_neg]; abel
    · rintro ⟨m, hm⟩
      have hm' : m - φ m = (x ◃ u).val := hm
      refine ⟨φ.symm m - φ.symm x.val, ?_⟩
      have hinv : u.val = φ.symm (x ◃ u).val + x.val - φ.symm x.val := by
        simpa only [Quandle.AddAlexander.invAct_eq, Quandle.AddAlexander.val_ofVal] using
          congrArg Quandle.AddAlexander.val (Rack.invAct_act_eq x u).symm
      change (φ.symm m - φ.symm x.val) - φ (φ.symm m - φ.symm x.val) = u.val
      rw [hinv, ← hm', map_sub, map_sub, AddEquiv.symm_apply_apply, AddEquiv.apply_symm_apply,
        AddEquiv.apply_symm_apply, sub_sub_eq_add_sub]; abel
  | one => exact fun _ ↦ Iff.rfl
  | mul g₁ g₂ _ _ ih₁ ih₂ => exact fun u ↦ (ih₂ u).trans (ih₁ (g₂ u))
  | inv g₁ _ ih => exact fun u ↦ by simpa only [ShelfEquiv.apply_inv_self] using (ih (g₁⁻¹ u)).symm

/-- `Quandle.AddAlexander M φ` is connected (`Rack.IsConnected`) iff `x ↦ x - φ x` on `M` is
surjective. -/
theorem isConnected_addAlexander_iff (φ : AddAut M) :
    Rack.IsConnected (Quandle.AddAlexander M φ) ↔ Function.Surjective (fun x : M ↦ x - φ x) := by
  rw [Rack.isConnected_iff]
  refine ⟨fun ⟨_, htr⟩ y ↦ ?_, fun hsurj ↦ ⟨inferInstance, fun x y ↦ ?_⟩⟩
  · obtain ⟨⟨g, hg⟩, hgy⟩ := htr (.ofVal 0) (.ofVal y)
    have hmem := (addAlexander_range_id_sub_invariant φ hg (.ofVal 0)).mp ⟨0, by simp⟩
    have hg_eq : g (.ofVal 0) = .ofVal y := hgy
    rwa [hg_eq] at hmem
  · obtain ⟨a, ha⟩ := hsurj x.val; obtain ⟨b, hb⟩ := hsurj y.val
    let xa : Quandle.AddAlexander M φ := .ofVal a; let xb : Quandle.AddAlexander M φ := .ofVal b
    refine ⟨⟨Rack.innerAut xb * (Rack.innerAut xa)⁻¹,
      Subgroup.mul_mem _ (Rack.innerAut_mem_innerAutSubgroup xb)
        (Subgroup.inv_mem _ (Rack.innerAut_mem_innerAutSubgroup xa))⟩, ?_⟩
    have ha0 : Rack.innerAut xa (.ofVal 0) = x := by ext; simp [xa, ha]
    have hb0 : Rack.innerAut xb (.ofVal 0) = y := by ext; simp [xb, hb]
    change Rack.innerAut xb ((Rack.innerAut xa)⁻¹ x) = y
    rw [← ha0, ShelfEquiv.inv_apply_self, hb0]

end AddAlexander
end Rack

/-! ### Composition of Quandle Operations -/

namespace Quandle

/-- Left-action composition of two binary operations `op₁, op₂ : Q → Q → Q` on the same carrier:
`compOp op₁ op₂ x y = op₂ x (op₁ x y)`, so left translation by `x` is `(op₂ x) ∘ (op₁ x)`. -/
def compOp {Q : Type*} (op₁ op₂ : Q → Q → Q) (x y : Q) : Q := op₂ x (op₁ x y)

/-- Definitional unfolding of `Quandle.compOp`. -/
theorem compOp_def {Q : Type*} (op₁ op₂ : Q → Q → Q) :
    compOp op₁ op₂ = fun x y ↦ op₂ x (op₁ x y) := rfl

/-- Evaluation of `Quandle.compOp op₁ op₂` on `x y : Q`. -/
@[simp, grind =] theorem compOp_apply {Q : Type*} (op₁ op₂ : Q → Q → Q) (x y : Q) :
    compOp op₁ op₂ x y = op₂ x (op₁ x y) := rfl

/-- Associativity of binary operation composition `Quandle.compOp`. -/
theorem compOp_assoc {Q : Type*} (op₁ op₂ op₃ : Q → Q → Q) :
    compOp (compOp op₁ op₂) op₃ = compOp op₁ (compOp op₂ op₃) := rfl

/-- Left-action composition of three binary operations `op₁, op₂, op₃ : Q → Q → Q` on `Q`:
`compOp₃ op₁ op₂ op₃ x y = op₃ x (op₂ x (op₁ x y))`. -/
def compOp₃ {Q : Type*} (op₁ op₂ op₃ : Q → Q → Q) (x y : Q) : Q := op₃ x (op₂ x (op₁ x y))

/-- Definitional unfolding of `Quandle.compOp₃`. -/
theorem compOp₃_def {Q : Type*} (op₁ op₂ op₃ : Q → Q → Q) :
    compOp₃ op₁ op₂ op₃ = fun x y ↦ op₃ x (op₂ x (op₁ x y)) := rfl

/-- Evaluation of `Quandle.compOp₃ op₁ op₂ op₃` on `x y : Q`. -/
@[simp, grind =] theorem compOp₃_apply {Q : Type*} (op₁ op₂ op₃ : Q → Q → Q) (x y : Q) :
    compOp₃ op₁ op₂ op₃ x y = op₃ x (op₂ x (op₁ x y)) := rfl

/-- Left-associated factorization of `Quandle.compOp₃` via `Quandle.compOp`. -/
theorem compOp₃_eq_compOp_left {Q : Type*} (op₁ op₂ op₃ : Q → Q → Q) :
    compOp₃ op₁ op₂ op₃ = compOp (compOp op₁ op₂) op₃ := rfl

/-- Right-associated factorization of `Quandle.compOp₃` via `Quandle.compOp`. -/
theorem compOp₃_eq_compOp_right {Q : Type*} (op₁ op₂ op₃ : Q → Q → Q) :
    compOp₃ op₁ op₂ op₃ = compOp op₁ (compOp op₂ op₃) := rfl

/-- A binary operation `op₂` is left-distributive over `op₁` on `Q` if every left translation
`op₂ x` is an endomorphism with respect to `op₁`:
`op₂ x (op₁ y z) = op₁ (op₂ x y) (op₂ x z)` for all `x y z : Q`. -/
def IsDistributiveOver {Q : Type*} (op₂ op₁ : Q → Q → Q) : Prop :=
  ∀ x y z : Q, op₂ x (op₁ y z) = op₁ (op₂ x y) (op₂ x z)

/-- Definitional unfolding of `Quandle.IsDistributiveOver`. -/
theorem isDistributiveOver_def {Q : Type*} (op₂ op₁ : Q → Q → Q) :
    IsDistributiveOver op₂ op₁ = ∀ x y z : Q, op₂ x (op₁ y z) = op₁ (op₂ x y) (op₂ x z) := rfl

/-- Characterization of `Quandle.IsDistributiveOver op₂ op₁`. -/
@[simp, grind =] theorem isDistributiveOver_iff {Q : Type*} {op₂ op₁ : Q → Q → Q} :
    IsDistributiveOver op₂ op₁ ↔ ∀ x y z : Q, op₂ x (op₁ y z) = op₁ (op₂ x y) (op₂ x z) :=
  Iff.rfl

/-- Every shelf operation `Shelf.act` is left-distributive over itself. -/
theorem isDistributiveOver_self {S : Type*} [Shelf S] :
    IsDistributiveOver (Shelf.act : S → S → S) Shelf.act :=
  fun _ _ _ ↦ Shelf.self_distrib

/-- If the forward action of a rack `r₂` distributes over `op₁`, then so does its inverse action
`r₂.invAct`. -/
theorem IsDistributiveOver.invAct_left {Q : Type*} (r₂ : Rack Q) {op₁ : Q → Q → Q}
    (h : IsDistributiveOver r₂.act op₁) : IsDistributiveOver r₂.invAct op₁ := by
  intro x y z
  refine (@Rack.left_cancel Q r₂ x _ _).mp ?_
  rw [r₂.right_inv x, h x, r₂.right_inv x, r₂.right_inv x]

/-- If `op₂` distributes over the forward action of a rack `r₁`, then `op₂` also distributes over
its inverse action `r₁.invAct`. -/
theorem IsDistributiveOver.invAct_right {Q : Type*} {op₂ : Q → Q → Q} (r₁ : Rack Q)
    (h : IsDistributiveOver op₂ r₁.act) : IsDistributiveOver op₂ r₁.invAct := by
  intro x y z
  refine (@Rack.left_cancel Q r₁ (op₂ x y) _ _).mp ?_
  rw [r₁.right_inv (op₂ x y), ← h x y (r₁.invAct y z), r₁.right_inv y]

/-- If both `op₁` and `op₂` distribute over `op₃`, then so does `compOp op₁ op₂`. -/
theorem IsDistributiveOver.compOp_left {Q : Type*} {op₁ op₂ op₃ : Q → Q → Q}
    (h₁ : IsDistributiveOver op₁ op₃) (h₂ : IsDistributiveOver op₂ op₃) :
    IsDistributiveOver (compOp op₁ op₂) op₃ :=
  fun x y z ↦ by simp only [compOp_apply, h₁ x y z, h₂ x (op₁ x y) (op₁ x z)]

/-- If `op₃` distributes over both `op₁` and `op₂`, then `op₃` distributes over `compOp op₁ op₂`. -/
theorem IsDistributiveOver.compOp_right {Q : Type*} {op₁ op₂ op₃ : Q → Q → Q}
    (h₁ : IsDistributiveOver op₃ op₁) (h₂ : IsDistributiveOver op₃ op₂) :
    IsDistributiveOver op₃ (compOp op₁ op₂) :=
  fun x y z ↦ by simp only [compOp_apply, h₂ x y (op₁ y z), h₁ x y z]

/-- Composition of two quandle structures `q₁, q₂ : Quandle Q` satisfying mutual left
distributivity (`q₂.act` distributes over `q₁.act` and `q₁.act` distributes over `q₂.act`), with
forward action `compOp q₁.act q₂.act` and inverse action `compOp q₂.invAct q₁.invAct`. -/
@[instance_reducible]
def comp {Q : Type*} (q₁ q₂ : Quandle Q)
    (h₁₂ : IsDistributiveOver q₂.act q₁.act) (h₂₁ : IsDistributiveOver q₁.act q₂.act) :
    Quandle Q where
  act := compOp q₁.act q₂.act
  invAct := compOp q₂.invAct q₁.invAct
  self_distrib {x y z} := by
    change q₂.act x (q₁.act x (q₂.act y (q₁.act y z))) =
      q₂.act (q₂.act x (q₁.act x y)) (q₁.act (q₂.act x (q₁.act x y)) (q₂.act x (q₁.act x z)))
    rw [h₂₁ x y (q₁.act y z), q₁.self_distrib, q₂.self_distrib, h₁₂ x (q₁.act x y) (q₁.act x z)]
  left_inv x y := by
    change q₁.invAct x (q₂.invAct x (q₂.act x (q₁.act x y))) = y
    rw [q₂.left_inv x, q₁.left_inv x]
  right_inv x y := by
    change q₂.act x (q₁.act x (q₁.invAct x (q₂.invAct x y))) = y
    rw [q₁.right_inv x, q₂.right_inv x]
  fix {x} := by
    change q₂.act x (q₁.act x x) = x
    rw [q₁.fix, q₂.fix]

/-- Forward action of `Quandle.comp q₁ q₂ h₁₂ h₂₁` is `Quandle.compOp q₁.act q₂.act`. -/
@[simp] theorem comp_act {Q : Type*} (q₁ q₂ : Quandle Q)
    (h₁₂ : IsDistributiveOver q₂.act q₁.act) (h₂₁ : IsDistributiveOver q₁.act q₂.act) :
    (comp q₁ q₂ h₁₂ h₂₁).act = compOp q₁.act q₂.act := rfl

/-- Inverse action of `Quandle.comp q₁ q₂ h₁₂ h₂₁` is `Quandle.compOp q₂.invAct q₁.invAct`. -/
@[simp] theorem comp_invAct {Q : Type*} (q₁ q₂ : Quandle Q)
    (h₁₂ : IsDistributiveOver q₂.act q₁.act) (h₂₁ : IsDistributiveOver q₁.act q₂.act) :
    (comp q₁ q₂ h₁₂ h₂₁).invAct = compOp q₂.invAct q₁.invAct := rfl

/-- Pointwise evaluation of `(Quandle.comp q₁ q₂ h₁₂ h₂₁).act x y`. -/
@[grind =] theorem comp_act_apply {Q : Type*} (q₁ q₂ : Quandle Q)
    (h₁₂ : IsDistributiveOver q₂.act q₁.act) (h₂₁ : IsDistributiveOver q₁.act q₂.act) (x y : Q) :
    (comp q₁ q₂ h₁₂ h₂₁).act x y = q₂.act x (q₁.act x y) := rfl

/-- Pointwise evaluation of `(Quandle.comp q₁ q₂ h₁₂ h₂₁).invAct x y`. -/
@[grind =] theorem comp_invAct_apply {Q : Type*} (q₁ q₂ : Quandle Q)
    (h₁₂ : IsDistributiveOver q₂.act q₁.act) (h₂₁ : IsDistributiveOver q₁.act q₂.act) (x y : Q) :
    (comp q₁ q₂ h₁₂ h₂₁).invAct x y = q₁.invAct x (q₂.invAct x y) := rfl

/-- Ternary composition of three pairwise mutually distributive quandle structures on `Q`, with
forward action `compOp₃ q₁.act q₂.act q₃.act` and inverse action
`compOp₃ q₃.invAct q₂.invAct q₁.invAct`. -/
@[instance_reducible]
def comp₃ {Q : Type*} (q₁ q₂ q₃ : Quandle Q)
    (h₁₂ : IsDistributiveOver q₂.act q₁.act) (h₂₁ : IsDistributiveOver q₁.act q₂.act)
    (h₁₃ : IsDistributiveOver q₃.act q₁.act) (h₃₁ : IsDistributiveOver q₁.act q₃.act)
    (h₂₃ : IsDistributiveOver q₃.act q₂.act) (h₃₂ : IsDistributiveOver q₂.act q₃.act) :
    Quandle Q :=
  let q := comp (comp q₁ q₂ h₁₂ h₂₁) q₃ (h₁₃.compOp_right h₂₃) (h₃₁.compOp_left h₃₂)
  { act := compOp₃ q₁.act q₂.act q₃.act
    invAct := compOp₃ q₃.invAct q₂.invAct q₁.invAct
    self_distrib := q.self_distrib
    left_inv := q.left_inv
    right_inv := q.right_inv
    fix := q.fix }

/-- Forward action of `Quandle.comp₃` is `Quandle.compOp₃ q₁.act q₂.act q₃.act`. -/
@[simp] theorem comp₃_act {Q : Type*} (q₁ q₂ q₃ : Quandle Q)
    (h₁₂ : IsDistributiveOver q₂.act q₁.act) (h₂₁ : IsDistributiveOver q₁.act q₂.act)
    (h₁₃ : IsDistributiveOver q₃.act q₁.act) (h₃₁ : IsDistributiveOver q₁.act q₃.act)
    (h₂₃ : IsDistributiveOver q₃.act q₂.act) (h₃₂ : IsDistributiveOver q₂.act q₃.act) :
    (comp₃ q₁ q₂ q₃ h₁₂ h₂₁ h₁₃ h₃₁ h₂₃ h₃₂).act = compOp₃ q₁.act q₂.act q₃.act := rfl

/-- Inverse action of `Quandle.comp₃` is `Quandle.compOp₃ q₃.invAct q₂.invAct q₁.invAct`. -/
@[simp] theorem comp₃_invAct {Q : Type*} (q₁ q₂ q₃ : Quandle Q)
    (h₁₂ : IsDistributiveOver q₂.act q₁.act) (h₂₁ : IsDistributiveOver q₁.act q₂.act)
    (h₁₃ : IsDistributiveOver q₃.act q₁.act) (h₃₁ : IsDistributiveOver q₁.act q₃.act)
    (h₂₃ : IsDistributiveOver q₃.act q₂.act) (h₃₂ : IsDistributiveOver q₂.act q₃.act) :
    (comp₃ q₁ q₂ q₃ h₁₂ h₂₁ h₁₃ h₃₁ h₂₃ h₃₂).invAct = compOp₃ q₃.invAct q₂.invAct q₁.invAct := rfl

/-- Pointwise evaluation of `(Quandle.comp₃ ...).act x y`. -/
@[grind =] theorem comp₃_act_apply {Q : Type*} (q₁ q₂ q₃ : Quandle Q)
    (h₁₂ : IsDistributiveOver q₂.act q₁.act) (h₂₁ : IsDistributiveOver q₁.act q₂.act)
    (h₁₃ : IsDistributiveOver q₃.act q₁.act) (h₃₁ : IsDistributiveOver q₁.act q₃.act)
    (h₂₃ : IsDistributiveOver q₃.act q₂.act) (h₃₂ : IsDistributiveOver q₂.act q₃.act) (x y : Q) :
    (comp₃ q₁ q₂ q₃ h₁₂ h₂₁ h₁₃ h₃₁ h₂₃ h₃₂).act x y = q₃.act x (q₂.act x (q₁.act x y)) := rfl

/-- Pointwise evaluation of `(Quandle.comp₃ ...).invAct x y`. -/
@[grind =] theorem comp₃_invAct_apply {Q : Type*} (q₁ q₂ q₃ : Quandle Q)
    (h₁₂ : IsDistributiveOver q₂.act q₁.act) (h₂₁ : IsDistributiveOver q₁.act q₂.act)
    (h₁₃ : IsDistributiveOver q₃.act q₁.act) (h₃₁ : IsDistributiveOver q₁.act q₃.act)
    (h₂₃ : IsDistributiveOver q₃.act q₂.act) (h₃₂ : IsDistributiveOver q₂.act q₃.act) (x y : Q) :
    (comp₃ q₁ q₂ q₃ h₁₂ h₂₁ h₁₃ h₃₁ h₂₃ h₃₂).invAct x y =
      q₁.invAct x (q₂.invAct x (q₃.invAct x y)) := rfl

/-- Two additive Alexander quandle operations on `M` satisfy `IsDistributiveOver` iff the
underlying automorphisms `φ₁, φ₂ : AddAut M` commute pointwise on `M`. -/
theorem isDistributiveOver_addAlexander_iff {M : Type*} [AddCommGroup M] (φ₂ φ₁ : AddAut M) :
    IsDistributiveOver
      (fun x y : M ↦ φ₂ y + x - φ₂ x) (fun x y : M ↦ φ₁ y + x - φ₁ x) ↔
      ∀ m : M, φ₂ (φ₁ m) = φ₁ (φ₂ m) := by
  rw [isDistributiveOver_iff]
  refine ⟨fun h m ↦ ?_, fun hcomm x y z ↦ ?_⟩
  · simpa only [map_zero, add_zero, sub_zero] using h 0 0 m
  · simp only [map_sub, map_add, hcomm z, hcomm y]; abel

/-- Nontrivial positive and negative witnesses for `Quandle.IsDistributiveOver` on `ZMod 3` and
`ZMod 5`: on `ZMod 3`, two distinct quandle structures `q₁, q₂` satisfy
`IsDistributiveOver q₂.act q₁.act` while `¬ IsDistributiveOver q₁.act q₂.act` (and their
composition fails self-distributivity); on `ZMod 5`, two distinct nontrivial quandle structures
satisfy mutual distributivity simultaneously. -/
theorem exists_nontrivial_isDistributiveOver_and_not :
    (∃ (Q : Type) (_ : Nontrivial Q) (q₁ q₂ : Quandle Q),
      q₁.act ≠ q₂.act ∧ IsDistributiveOver q₂.act q₁.act ∧ ¬ IsDistributiveOver q₁.act q₂.act ∧
      ∃ x y z : Q,
        compOp q₁.act q₂.act x (compOp q₁.act q₂.act y z) ≠
          compOp q₁.act q₂.act (compOp q₁.act q₂.act x y) (compOp q₁.act q₂.act x z)) ∧
    (∃ (Q : Type) (_ : Nontrivial Q) (q₁ q₂ : Quandle Q),
      q₁.act ≠ q₂.act ∧ IsDistributiveOver q₂.act q₁.act ∧ IsDistributiveOver q₁.act q₂.act) := by
  refine ⟨?_, ?_⟩
  · let q₁ : Quandle (ZMod 3) :=
      { act := fun x y ↦ 2 * x - y, invAct := fun x y ↦ 2 * x - y
        self_distrib := fun {x y z} ↦ by revert x y z; decide
        left_inv := fun x y ↦ by revert x y; decide
        right_inv := fun x y ↦ by revert x y; decide
        fix := fun {x} ↦ by revert x; decide }
    let q₂ : Quandle (ZMod 3) :=
      { act := fun x y ↦ if x = 2 then 1 - y else y
        invAct := fun x y ↦ if x = 2 then 1 - y else y
        self_distrib := fun {x y z} ↦ by revert x y z; decide
        left_inv := fun x y ↦ by revert x y; decide
        right_inv := fun x y ↦ by revert x y; decide
        fix := fun {x} ↦ by revert x; decide }
    refine ⟨ZMod 3, inferInstance, q₁, q₂, ?_, ?_, ?_, 0, 1, 0, ?_⟩
    · exact fun h ↦ absurd (congrFun (congrFun h 0) 1) (by decide)
    · rw [isDistributiveOver_iff]; intro x y z; revert x y z; decide
    · rw [isDistributiveOver_iff]; exact fun h ↦ absurd (h 0 2 0) (by decide)
    · change q₂.act 0 (q₁.act 0 (q₂.act 1 (q₁.act 1 0))) ≠
        q₂.act (q₂.act 0 (q₁.act 0 1))
          (q₁.act (q₂.act 0 (q₁.act 0 1)) (q₂.act 0 (q₁.act 0 0)))
      decide
  · have : Fact (1 < 5) := ⟨by decide⟩
    let q₁ : Quandle (ZMod 5) :=
      { act := fun x y ↦ 2 * x - y, invAct := fun x y ↦ 2 * x - y
        self_distrib := by intro x y z; ring
        left_inv := fun x y ↦ by ring
        right_inv := fun x y ↦ by ring
        fix := by intro x; ring }
    let q₂ : Quandle (ZMod 5) :=
      { act := fun x y ↦ 3 * (x + y), invAct := fun x y ↦ 2 * y - x
        self_distrib := fun {x y z} ↦ by
          calc (3 : ZMod 5) * (x + 3 * (y + z)) = 3 * x + 9 * (y + z) := by ring
            _ = 9 * (2 * x + y + z) := by rw [(by decide : (3 : ZMod 5) = 18)]; ring
            _ = 3 * (3 * (x + y) + 3 * (x + z)) := by ring
        left_inv := fun x y ↦ by
          change (2 : ZMod 5) * (3 * (x + y)) - x = y
          calc (2 : ZMod 5) * (3 * (x + y)) - x = 6 * y + 5 * x := by ring
            _ = y := by rw [(by decide : (6 : ZMod 5) = 1), (by decide : (5 : ZMod 5) = 0)]; ring
        right_inv := fun x y ↦ by
          change (3 : ZMod 5) * (x + (2 * y - x)) = y
          calc (3 : ZMod 5) * (x + (2 * y - x)) = 6 * y := by ring
            _ = y := by rw [(by decide : (6 : ZMod 5) = 1), one_mul]
        fix := fun {x} ↦ by
          calc (3 : ZMod 5) * (x + x) = 6 * x := by ring
            _ = x := by rw [(by decide : (6 : ZMod 5) = 1), one_mul] }
    refine ⟨ZMod 5, inferInstance, q₁, q₂,
      fun h ↦ absurd (congrFun (congrFun h 0) 1) (by decide), ?_, ?_⟩
    · rw [isDistributiveOver_iff]; intro x y z
      change (3 : ZMod 5) * (x + (2 * y - z)) = 2 * (3 * (x + y)) - 3 * (x + z); ring
    · rw [isDistributiveOver_iff]; intro x y z
      change (2 : ZMod 5) * x - 3 * (y + z) = 3 * ((2 * x - y) + (2 * x - z))
      calc (2 : ZMod 5) * x - 3 * (y + z) = 12 * x - 3 * (y + z) := by
            rw [(by decide : (12 : ZMod 5) = 2)]
        _ = 3 * ((2 * x - y) + (2 * x - z)) := by ring

end Quandle

end
