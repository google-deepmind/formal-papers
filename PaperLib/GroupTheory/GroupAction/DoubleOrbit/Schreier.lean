module

public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.GroupAction.Defs
public import TauCeti.Algebra.GroupAction.Trivial

import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Simply Transitive Actions and Schreier Stabilizer Cocycles

This module develops simply transitive group actions and canonical Schreier orbit-transporter
cocycles on `Mathlib` and `TauCeti` carriers:

1. **Simply transitive actions**: `MulAction.IsSimplyTransitive`, its unique-transporter
   characterization and basepoint bijection `G ≃ X`, and nontrivial separation against the trivial
   action `TauCeti.trivialMulDistribMulAction`.
2. **Schreier representatives, transporters, and stabilizer cocycles**: canonical `Quotient.out`
   representatives `MulAction.orbitRep`, chosen transporters `MulAction.orbitTransporter`,
   stabilizer conjugation, and the twisted $1$-cocycle `MulAction.schreierCocycle`.

## Main declarations

- `MulAction.IsSimplyTransitive`, `MulAction.isSimplyTransitive_iff`,
  `MulAction.instIsSimplyTransitiveSelf`, `MulAction.isSimplyTransitive_iff_existsUnique`,
  `MulAction.simplyTransitiveEquiv`, `MulAction.simplyTransitive_and_trivial_action_witness`.
- `MulAction.orbitRep`, `MulAction.exists_smul_orbitRep`, `MulAction.orbitTransporter`,
  `MulAction.schreierCocycle`, `MulAction.orbitRep_mem_orbit`, `MulAction.orbitRep_smul`,
  `MulAction.orbitRep_eq_iff`, `MulAction.orbitTransporter_smul_orbitRep`,
  `MulAction.inv_orbitTransporter_smul`, `MulAction.stabilizer_eq_map_conj_orbitTransporter`,
  `MulAction.schreierCocycle_mem_stabilizer`, `MulAction.schreierCocycle_one`,
  `MulAction.mul_orbitTransporter_eq`, `MulAction.schreierCocycle_mul`,
  `MulAction.schreierCocycle_inv_smul`.

## References

* Aleks Kleyn, *Covariance in Non-Commutative Algebra*, arXiv:2306.00880 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace MulAction

/-! ### Simply transitive actions and basepoint equivalences -/

section SimplyTransitive

/-- A left action of a group `G` on a type `X` is simply transitive if it is both pretransitive
(`MulAction.IsPretransitive G X`) and free (`IsCancelSMul G X`). -/
class IsSimplyTransitive (G X : Type*) [Group G] [MulAction G X] : Prop
    extends IsPretransitive G X, IsCancelSMul G X

/-- `MulAction.IsSimplyTransitive G X` is equivalent to the conjunction of pretransitivity and
freeness. -/
@[simp, grind =]
theorem isSimplyTransitive_iff (G X : Type*) [Group G] [MulAction G X] :
    IsSimplyTransitive G X ↔ IsPretransitive G X ∧ IsCancelSMul G X :=
  ⟨fun h ↦ ⟨h.toIsPretransitive, h.toIsCancelSMul⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsPretransitive := h₁, toIsCancelSMul := h₂ }⟩

/-- Left multiplication of any group `G` on itself is simply transitive. -/
instance instIsSimplyTransitiveSelf (G : Type*) [Group G] : IsSimplyTransitive G G where

/-- A group action of `G` on `X` is simply transitive if and only if every ordered pair
`(x, y) : X × X` admits a unique transporter `g : G` satisfying `g • x = y`. -/
theorem isSimplyTransitive_iff_existsUnique (G X : Type*) [Group G] [MulAction G X] :
    IsSimplyTransitive G X ↔ ∀ x y : X, ∃! g : G, g • x = y := by
  rw [isSimplyTransitive_iff]
  refine ⟨fun ⟨htrans, hfree⟩ x y ↦ ?_,
    fun h ↦ ⟨⟨fun x y ↦ ?_⟩, ⟨fun g₁ g₂ x h12 ↦ ?_⟩⟩⟩
  · obtain ⟨g, rfl⟩ := htrans.exists_smul_eq x y
    exact ⟨g, rfl, fun g' hg' ↦ hfree.right_cancel g' g x hg'⟩
  · obtain ⟨g, hg, -⟩ := h x y
    exact ⟨g, hg⟩
  · obtain ⟨g, -, hunique⟩ := h x (g₂ • x)
    exact (hunique g₁ h12).trans (hunique g₂ rfl).symm

/-- For a simply transitive action of `G` on `X` and a basepoint `x₀ : X`, the orbit map
`g ↦ g • x₀` is a bijection `G ≃ X`. -/
noncomputable def simplyTransitiveEquiv (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [IsSimplyTransitive G X] (x₀ : X) : G ≃ X :=
  Equiv.ofBijective (fun g : G ↦ g • x₀)
    ⟨fun g₁ g₂ h ↦ IsCancelSMul.right_cancel g₁ g₂ x₀ h,
      fun y ↦ IsPretransitive.exists_smul_eq x₀ y⟩

/-- `MulAction.simplyTransitiveEquiv` evaluates at `g : G` to `g • x₀`. -/
@[simp, grind =]
theorem simplyTransitiveEquiv_apply (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [IsSimplyTransitive G X] (x₀ : X) (g : G) :
    simplyTransitiveEquiv G x₀ g = g • x₀ :=
  (rfl)

/-- `MulAction.simplyTransitiveEquiv` maps `1 : G` to the basepoint `x₀`. -/
@[grind =]
theorem simplyTransitiveEquiv_one (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [IsSimplyTransitive G X] (x₀ : X) :
    simplyTransitiveEquiv G x₀ 1 = x₀ :=
  one_smul G x₀

/-- `MulAction.simplyTransitiveEquiv` is left `G`-equivariant. -/
theorem simplyTransitiveEquiv_mul (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [IsSimplyTransitive G X] (x₀ : X) (h g : G) :
    simplyTransitiveEquiv G x₀ (h * g) = h • simplyTransitiveEquiv G x₀ g :=
  mul_smul h g x₀

/-- The inverse of `MulAction.simplyTransitiveEquiv` sends `g • x₀` back to `g`. -/
@[simp, grind =]
theorem simplyTransitiveEquiv_symm_smul (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [IsSimplyTransitive G X] (x₀ : X) (g : G) :
    (simplyTransitiveEquiv G x₀).symm (g • x₀) = g :=
  (simplyTransitiveEquiv G x₀).symm_apply_apply g

/-- The inverse of `simplyTransitiveEquiv G x₀` maps `x₀` to `1`. -/
@[simp, grind =]
theorem simplyTransitiveEquiv_symm_self (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [IsSimplyTransitive G X] (x₀ : X) :
    (simplyTransitiveEquiv G x₀).symm x₀ = 1 := by
  simpa using simplyTransitiveEquiv_symm_smul G x₀ (1 : G)

/-- The transporter `(simplyTransitiveEquiv G x₀).symm y` maps `x₀` to `y`. -/
@[simp, grind =]
theorem simplyTransitiveEquiv_symm_apply_smul (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [IsSimplyTransitive G X] (x₀ y : X) :
    (simplyTransitiveEquiv G x₀).symm y • x₀ = y :=
  (simplyTransitiveEquiv G x₀).apply_symm_apply y

/-- The inverse of `MulAction.simplyTransitiveEquiv` returns the unique transporter from `x₀` to
`y`. -/
theorem simplyTransitiveEquiv_symm_eq_iff (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [IsSimplyTransitive G X] (x₀ y : X) (g : G) :
    (simplyTransitiveEquiv G x₀).symm y = g ↔ g • x₀ = y :=
  (simplyTransitiveEquiv G x₀).symm_apply_eq.trans eq_comm

/-- A trivial group action on a nontrivial carrier is not pretransitive. -/
theorem not_isPretransitive_of_smul_eq_self {G X : Type*} [Group G] [MulAction G X]
    [Nontrivial X] (htriv : ∀ (g : G) (x : X), g • x = x) :
    ¬ IsPretransitive G X := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨g, hg⟩ := h.exists_smul_eq x y
  rw [htriv g x] at hg
  exact hxy hg

/-- A trivial action of a nontrivial group on a nonempty carrier is not free (`IsCancelSMul`). -/
theorem not_isCancelSMul_of_smul_eq_self {G X : Type*} [Group G] [MulAction G X]
    [Nontrivial G] [Nonempty X] (htriv : ∀ (g : G) (x : X), g • x = x) :
    ¬ IsCancelSMul G X := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨x⟩ := ‹Nonempty X›
  refine hg (h.right_cancel g 1 x ?_)
  rw [htriv g x, one_smul]

/-- A trivial action on a nontrivial carrier is not simply transitive. -/
theorem not_isSimplyTransitive_of_smul_eq_self {G X : Type*} [Group G] [MulAction G X]
    [Nontrivial X] (htriv : ∀ (g : G) (x : X), g • x = x) :
    ¬ IsSimplyTransitive G X :=
  fun h ↦ not_isPretransitive_of_smul_eq_self htriv h.toIsPretransitive

/-- Over any nontrivial group `G`, left multiplication on `G` is simply transitive, whereas the
trivial action `TauCeti.trivialMulDistribMulAction G G` on `G` is neither pretransitive nor free
(and hence not simply transitive). -/
theorem simplyTransitive_and_trivial_action_witness (G : Type*) [Group G] [Nontrivial G] :
    IsSimplyTransitive G G ∧
      ¬ @IsPretransitive G G (TauCeti.trivialMulDistribMulAction G G).toSMul ∧
      ¬ @IsCancelSMul G G (TauCeti.trivialMulDistribMulAction G G).toSMul ∧
      ¬ @IsSimplyTransitive G G _ (TauCeti.trivialMulDistribMulAction G G).toMulAction := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · exact @not_isPretransitive_of_smul_eq_self G G _
      (TauCeti.trivialMulDistribMulAction G G).toMulAction _ fun _ _ ↦ rfl
  · exact @not_isCancelSMul_of_smul_eq_self G G _
      (TauCeti.trivialMulDistribMulAction G G).toMulAction _ ⟨1⟩ fun _ _ ↦ rfl
  · exact @not_isSimplyTransitive_of_smul_eq_self G G _
      (TauCeti.trivialMulDistribMulAction G G).toMulAction _ fun _ _ ↦ rfl

end SimplyTransitive

/-! ### Canonical orbit representatives, transporters, and Schreier stabilizer cocycles -/

section Schreier

variable (G : Type*) {X : Type*} [Group G] [MulAction G X]

/-- The canonical representative `rep_G(x) := out(⟦x⟧)` of the `G`-orbit of `x : X`. -/
noncomputable def orbitRep (x : X) : X :=
  (Quotient.mk (orbitRel G X) x).out

/-- Structural unfolding of `MulAction.orbitRep` via `Quotient.out` on `orbitRel.Quotient G X`. -/
theorem orbitRep_def (x : X) :
    orbitRep G x = (Quotient.mk (orbitRel G X) x).out :=
  (rfl)

/-- Every element `x : X` is a `G`-translate of its canonical orbit representative `orbitRep G x`.
-/
theorem exists_smul_orbitRep (x : X) : ∃ g : G, g • orbitRep G x = x :=
  TauCeti.MulAction.exists_smul_out_eq rfl

/-- A chosen canonical orbit transporter `t_G(x) : G` sending `orbitRep G x` to `x`. -/
noncomputable def orbitTransporter (x : X) : G :=
  (exists_smul_orbitRep G x).choose

/-- Structural characterization of `MulAction.orbitTransporter` as the chosen witness of
`MulAction.exists_smul_orbitRep`. -/
theorem orbitTransporter_def (x : X) :
    orbitTransporter G x = (exists_smul_orbitRep G x).choose :=
  (rfl)

/-- The Schreier stabilizer $1$-cocycle `κ_G(g, x) := t_G(g • x)⁻¹ * g * t_G(x) : G`. -/
noncomputable def schreierCocycle (g : G) (x : X) : G :=
  (orbitTransporter G (g • x))⁻¹ * g * orbitTransporter G x

/-- Structural unfolding of `MulAction.schreierCocycle`. -/
theorem schreierCocycle_def (g : G) (x : X) :
    schreierCocycle G g x = (orbitTransporter G (g • x))⁻¹ * g * orbitTransporter G x :=
  (rfl)

/-- The canonical orbit representative `orbitRep G x` lies in the `G`-orbit of `x`. -/
theorem orbitRep_mem_orbit (x : X) : orbitRep G x ∈ orbit G x :=
  orbitRel_apply.mp (Quotient.exact (Quotient.out_eq' (Quotient.mk (orbitRel G X) x)))

/-- The canonical orbit representative is constant along `G`-orbits. -/
@[simp, grind =]
theorem orbitRep_smul (g : G) (x : X) : orbitRep G (g • x) = orbitRep G x :=
  congrArg Quotient.out (orbitRel.Quotient.quotient_smul_eq (g := g) (a := x))

/-- Two points have the same canonical orbit representative if and only if they project to the same
class in `orbitRel.Quotient G X`. -/
theorem orbitRep_eq_iff (x y : X) :
    orbitRep G x = orbitRep G y ↔
      Quotient.mk (orbitRel G X) x = Quotient.mk (orbitRel G X) y :=
  Quotient.out_inj

/-- Acting by `orbitTransporter G x` carries `orbitRep G x` to `x`. -/
@[simp, grind =]
theorem orbitTransporter_smul_orbitRep (x : X) :
    orbitTransporter G x • orbitRep G x = x :=
  (exists_smul_orbitRep G x).choose_spec

/-- Acting by `(orbitTransporter G x)⁻¹` carries `x` back to `orbitRep G x`. -/
@[simp, grind =]
theorem inv_orbitTransporter_smul (x : X) :
    (orbitTransporter G x)⁻¹ • x = orbitRep G x := by
  have h := congrArg ((orbitTransporter G x)⁻¹ • ·) (orbitTransporter_smul_orbitRep G x)
  rwa [inv_smul_smul, eq_comm] at h

/-- The point stabilizer of `x` is the conjugate of the stabilizer of `orbitRep G x` by
`orbitTransporter G x`. -/
theorem stabilizer_eq_map_conj_orbitTransporter (x : X) :
    stabilizer G x =
      (stabilizer G (orbitRep G x)).map (MulAut.conj (orbitTransporter G x)).toMonoidHom := by
  conv_lhs => rw [← orbitTransporter_smul_orbitRep G x]
  exact stabilizer_smul_eq_stabilizer_map_conj (orbitTransporter G x) (orbitRep G x)

/-- Every value `schreierCocycle G g x` lies in the stabilizer of `orbitRep G x`. -/
theorem schreierCocycle_mem_stabilizer (g : G) (x : X) :
    schreierCocycle G g x ∈ stabilizer G (orbitRep G x) := by
  rw [mem_stabilizer_iff, schreierCocycle, mul_smul, mul_smul, orbitTransporter_smul_orbitRep,
    inv_orbitTransporter_smul, orbitRep_smul]

/-- At the identity group element `1`, the Schreier cocycle evaluates to `1`. -/
@[simp, grind =]
theorem schreierCocycle_one (x : X) : schreierCocycle G 1 x = 1 := by
  simp [schreierCocycle]

/-- Transporter twisting law `g * t_G(x) = t_G(g • x) * κ_G(g, x)`. -/
theorem mul_orbitTransporter_eq (g : G) (x : X) :
    g * orbitTransporter G x = orbitTransporter G (g • x) * schreierCocycle G g x := by
  simp [schreierCocycle, mul_assoc]

/-- Twisted $1$-cocycle multiplication law
`κ_G(g₁ * g₂, x) = κ_G(g₁, g₂ • x) * κ_G(g₂, x)`. -/
theorem schreierCocycle_mul (g₁ g₂ : G) (x : X) :
    schreierCocycle G (g₁ * g₂) x =
      schreierCocycle G g₁ (g₂ • x) * schreierCocycle G g₂ x := by
  simp [schreierCocycle, mul_smul, mul_assoc]

/-- Inversion law `κ_G(g⁻¹, g • x) = κ_G(g, x)⁻¹` for the Schreier stabilizer cocycle. -/
@[simp, grind =]
theorem schreierCocycle_inv_smul (g : G) (x : X) :
    schreierCocycle G g⁻¹ (g • x) = (schreierCocycle G g x)⁻¹ := by
  apply mul_right_cancel (b := schreierCocycle G g x)
  rw [← schreierCocycle_mul, inv_mul_cancel, schreierCocycle_one, inv_mul_cancel]

end Schreier

end MulAction
