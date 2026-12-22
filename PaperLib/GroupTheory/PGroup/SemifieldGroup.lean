/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.NonAssociative.Division
public import PaperLib.GroupTheory.PGroup.SemiExtraspecial
public import Mathlib.Algebra.Algebra.Bilinear

import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.Commutator.Map
import TauCeti.GroupTheory.Commutator.Product
import TauCeti.GroupTheory.Commutator.Subgroup

/-!
# Generalized Semifield Groups

Given a commutative semiring $R$, an $R$-module $V$, and $R$-bilinear maps
$\alpha, \beta : V \times V \to V$ with $\beta(y, y) = 0$ for all $y \in V$, the
*generalized semifield group* $G(\alpha, \beta)$ on $V \times V \times V$ carries the
multiplication
\[
  (x_1, y_1, z_1) \cdot (x_2, y_2, z_2)
  = \bigl(x_1 + x_2,\; y_1 + y_2,\; z_1 + z_2 + \alpha(x_1, y_2) + \beta(y_1, y_2)\bigr).
\]
This group has nilpotency class at most $2$, power formula
$(x, y, z)^k = (k x, k y, k z + \binom{k}{2} \alpha(x, y))$, and commutator formula
$[(x_1, y_1, z_1), (x_2, y_2, z_2)] =
(0, 0, \alpha(x_1, y_2) - \alpha(x_2, y_1) + 2 \beta(y_1, y_2))$.

When $R = \mathbb{Z} / p\mathbb{Z}$ for an odd prime $p$, $V$ is finite and nontrivial, and
$\alpha$ is left and right nondegenerate (meaning $u \mapsto \alpha(u, \cdot)$ and
$v \mapsto \alpha(\cdot, v)$ are bijective for nonzero arguments), every quotient by a coatom of
$Z(G) = \{(0, 0, z) \mid z \in V\}$ is extraspecial, making $G(\alpha, \beta)$ an ultraspecial
$p$-group of exponent $p$ and order $|V|^3$. Whenever $v_0 \in V \setminus \{0\}$ annihilates
$\beta(v_0, \cdot)$, the centralizer of $(0, v_0, 0)$ is the subgroup
$B = \{(0, y, z) \mid y, z \in V\}$ of order $|V|^2$, which is abelian when $\beta = 0$ and can be
nonabelian when $\beta \ne 0$. Specializing $\alpha$ to multiplication (`LinearMap.mul`) in a
finite nonassociative division ring (semifield) or Galois field $\mathbb{F}_{p^n}$ yields a broad
family of ultraspecial $p$-groups.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Group.GeneralizedSemifieldGroup`: carrier $V \times V \times V$ equipped with group structure
  `Group.GeneralizedSemifieldGroup.instGroup`, product equivalence
  `Group.GeneralizedSemifieldGroup.equivProd`, and finiteness/nontriviality instances.
* `Group.GeneralizedSemifieldGroup.zAxis`: canonical central $z$-axis subgroup
  $\{(0, 0, z) \mid z \in V\}$.
* `Group.GeneralizedSemifieldGroup.subgroupB`: canonical subgroup $\{(0, y, z) \mid y, z \in V\}$.

## Main results

* `Group.GeneralizedSemifieldGroup.natCard_eq`, `Group.GeneralizedSemifieldGroup.pow_eq`,
  `Group.GeneralizedSemifieldGroup.commutatorElement_eq`: order $|V|^3$, power, and commutator
  laws.
* `Group.GeneralizedSemifieldGroup.zAxis_le_center`,
  `Group.GeneralizedSemifieldGroup.commutator_le_zAxis`,
  `Group.GeneralizedSemifieldGroup.natCard_zAxis`,
  `Group.GeneralizedSemifieldGroup.natCard_subgroupB`,
  `Group.GeneralizedSemifieldGroup.isMulCommutative_subgroupB_zero`: structural properties of $Z$
  and $B$.
* `Group.GeneralizedSemifieldGroup.pow_prime_eq_one`,
  `Group.GeneralizedSemifieldGroup.isPGroup`, `Group.GeneralizedSemifieldGroup.center_eq_zAxis`,
  `Group.GeneralizedSemifieldGroup.commutator_eq_zAxis`,
  `Group.GeneralizedSemifieldGroup.isSemiExtraspecialPGroup`,
  `Group.GeneralizedSemifieldGroup.isUltraspecialPGroup`,
  `Group.GeneralizedSemifieldGroup.centralizer_zero_left`: odd-prime exponent $p$, center and
  derived subgroup identification, ultraspecial structure, and centralizer $C_G(0, v_0, 0) = B$.
* `Group.GeneralizedSemifieldGroup.isUltraspecialPGroup_of_isDivisionRing`,
  `Group.GeneralizedSemifieldGroup.isUltraspecialPGroup_galoisField`: specialization to finite
  nonassociative division rings (semifields) and Galois fields $\mathbb{F}_{p^n}$.
* `Group.GeneralizedSemifieldGroup.isUltraspecialPGroup_semifieldGroup_zmod_three`,
  `Group.GeneralizedSemifieldGroup.exists_ultraspecial_galoisField_three_three_alt`,
  `Group.GeneralizedSemifieldGroup.exists_pow_two_ne_one_semifieldGroup_zmod_two`: concrete
  positive and sharpness witnesses.

## References

* B. Beisiegel, *Semi-extraspezielle $p$-Gruppen*, Math. Z. 156 (1977), 247–254,
  `doi:10.1007/bf01214412`.
* D. E. Knuth, *Finite semifields and projective planes*, J. Algebra 2 (1965), 182–217,
  `doi:10.1016/0021-8693(65)90018-9`.
* L. Verardi, *Gruppi semiextraspeciali di esponente $p$*, Ann. Mat. Pura Appl. 148 (1987),
  131–171, `doi:10.1007/bf01774287`.
* Mark L. Lewis, *A lower bound on the size of maximal abelian subgroups*, arXiv:2402.12221
  (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement

namespace Group

/-- The **generalized semifield group** on $V \times V \times V$ associated to $R$-bilinear maps
$\alpha, \beta : V \times V \to V$ with $\beta(y, y) = 0$ for all $y \in V$, equipped with the
multiplication $(x_1, y_1, z_1)(x_2, y_2, z_2) =
(x_1 + x_2, y_1 + y_2, z_1 + z_2 + \alpha(x_1, y_2) + \beta(y_1, y_2))$. -/
@[ext]
structure GeneralizedSemifieldGroup {R V : Type*} [CommSemiring R] [AddCommGroup V]
    [Module R V] (α β : V →ₗ[R] V →ₗ[R] V) (hβ : ∀ y : V, β y y = 0) where
  /-- The first coordinate in $V$. -/
  x : V
  /-- The second coordinate in $V$. -/
  y : V
  /-- The central coordinate in $V$. -/
  z : V

namespace GeneralizedSemifieldGroup

section Basic

variable {R V : Type*} [CommSemiring R] [AddCommGroup V] [Module R V]
  {α β : V →ₗ[R] V →ₗ[R] V} {hβ : ∀ y : V, β y y = 0}

/-- Equivalence between `GeneralizedSemifieldGroup α β hβ` and the triple product `V × V × V`. -/
@[expose]
def equivProd : GeneralizedSemifieldGroup α β hβ ≃ V × V × V where
  toFun g := (g.x, g.y, g.z)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivProd_apply (g : GeneralizedSemifieldGroup α β hβ) :
    equivProd g = (g.x, g.y, g.z) := rfl

@[simp, grind =] theorem equivProd_symm_apply (t : V × V × V) :
    (equivProd (α := α) (β := β) (hβ := hβ)).symm t = ⟨t.1, t.2.1, t.2.2⟩ := rfl

/-- `Fintype` instance on `GeneralizedSemifieldGroup α β hβ` inherited from `V`. -/
instance instFintype [Fintype V] : Fintype (GeneralizedSemifieldGroup α β hβ) :=
  Fintype.ofEquiv _ equivProd.symm

/-- `Finite` instance on `GeneralizedSemifieldGroup α β hβ` inherited from `V`. -/
instance instFinite [Finite V] : Finite (GeneralizedSemifieldGroup α β hβ) :=
  Finite.of_equiv _ equivProd.symm

/-- `Nontrivial` instance on `GeneralizedSemifieldGroup α β hβ` inherited from `V`. -/
instance instNontrivial [Nontrivial V] : Nontrivial (GeneralizedSemifieldGroup α β hβ) :=
  equivProd.symm.injective.nontrivial

/-- The cardinality of `GeneralizedSemifieldGroup α β hβ` equals `(Nat.card V) ^ 3`. -/
theorem natCard_eq : Nat.card (GeneralizedSemifieldGroup α β hβ) = Nat.card V ^ 3 := by
  rw [Nat.card_congr equivProd, Nat.card_prod, Nat.card_prod]
  ring

/-- Group structure on `GeneralizedSemifieldGroup α β hβ` with identity `(0, 0, 0)`,
multiplication `(x₁ + x₂, y₁ + y₂, z₁ + z₂ + α x₁ y₂ + β y₁ y₂)`, and inverse
`(-x, -y, -z + α x y)`. -/
instance instGroup : Group (GeneralizedSemifieldGroup α β hβ) where
  mul g₁ g₂ := ⟨g₁.x + g₂.x, g₁.y + g₂.y, g₁.z + g₂.z + α g₁.x g₂.y + β g₁.y g₂.y⟩
  one := ⟨0, 0, 0⟩
  inv g := ⟨-g.x, -g.y, -g.z + α g.x g.y⟩
  mul_assoc g₁ g₂ g₃ := by
    ext
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · change (g₁.z + g₂.z + α g₁.x g₂.y + β g₁.y g₂.y) + g₃.z +
          α (g₁.x + g₂.x) g₃.y + β (g₁.y + g₂.y) g₃.y =
        g₁.z + (g₂.z + g₃.z + α g₂.x g₃.y + β g₂.y g₃.y) +
          α g₁.x (g₂.y + g₃.y) + β g₁.y (g₂.y + g₃.y)
      simp only [map_add, LinearMap.add_apply]
      abel
  one_mul g := by
    ext
    · exact zero_add _
    · exact zero_add _
    · change 0 + g.z + α 0 g.y + β 0 g.y = g.z
      simp only [zero_add, map_zero, LinearMap.zero_apply, add_zero]
  mul_one g := by
    ext
    · exact add_zero _
    · exact add_zero _
    · change g.z + 0 + α g.x 0 + β g.y 0 = g.z
      simp only [add_zero, map_zero]
  inv_mul_cancel g := by
    ext
    · exact neg_add_cancel g.x
    · exact neg_add_cancel g.y
    · change (-g.z + α g.x g.y) + g.z + α (-g.x) g.y + β (-g.y) g.y = 0
      simp only [map_neg, LinearMap.neg_apply, hβ g.y, neg_zero, add_zero]
      abel

/-- Definitional formula for multiplication in `GeneralizedSemifieldGroup α β hβ`. -/
theorem mul_def (g₁ g₂ : GeneralizedSemifieldGroup α β hβ) :
    g₁ * g₂ = ⟨g₁.x + g₂.x, g₁.y + g₂.y, g₁.z + g₂.z + α g₁.x g₂.y + β g₁.y g₂.y⟩ := rfl

/-- Definitional formula for the identity element of `GeneralizedSemifieldGroup α β hβ`. -/
theorem one_def : (1 : GeneralizedSemifieldGroup α β hβ) = ⟨0, 0, 0⟩ := rfl

/-- Definitional formula for inversion in `GeneralizedSemifieldGroup α β hβ`. -/
theorem inv_def (g : GeneralizedSemifieldGroup α β hβ) :
    g⁻¹ = ⟨-g.x, -g.y, -g.z + α g.x g.y⟩ := rfl

@[simp, grind =] theorem mul_x (g₁ g₂ : GeneralizedSemifieldGroup α β hβ) :
    (g₁ * g₂).x = g₁.x + g₂.x := rfl

@[simp, grind =] theorem mul_y (g₁ g₂ : GeneralizedSemifieldGroup α β hβ) :
    (g₁ * g₂).y = g₁.y + g₂.y := rfl

@[simp, grind =] theorem mul_z (g₁ g₂ : GeneralizedSemifieldGroup α β hβ) :
    (g₁ * g₂).z = g₁.z + g₂.z + α g₁.x g₂.y + β g₁.y g₂.y := rfl

@[simp, grind =] theorem one_x : (1 : GeneralizedSemifieldGroup α β hβ).x = 0 := rfl

@[simp, grind =] theorem one_y : (1 : GeneralizedSemifieldGroup α β hβ).y = 0 := rfl

@[simp, grind =] theorem one_z : (1 : GeneralizedSemifieldGroup α β hβ).z = 0 := rfl

@[simp, grind =] theorem inv_x (g : GeneralizedSemifieldGroup α β hβ) : g⁻¹.x = -g.x := rfl

@[simp, grind =] theorem inv_y (g : GeneralizedSemifieldGroup α β hβ) : g⁻¹.y = -g.y := rfl

@[simp, grind =] theorem inv_z (g : GeneralizedSemifieldGroup α β hβ) :
    g⁻¹.z = -g.z + α g.x g.y := rfl

/-- Power formula in `GeneralizedSemifieldGroup α β hβ`:
`g ^ k = ⟨k • g.x, k • g.y, k • g.z + (k.choose 2) • α g.x g.y⟩`. -/
theorem pow_eq (g : GeneralizedSemifieldGroup α β hβ) (k : ℕ) :
    g ^ k = ⟨k • g.x, k • g.y, k • g.z + (k.choose 2) • α g.x g.y⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.choose_succ_succ' k 1, Nat.choose_one_right]
    ext <;> dsimp only [mul_x, mul_y, mul_z]
    · rw [succ_nsmul]
    · rw [succ_nsmul]
    · have hβ0 : β (k • g.y) g.y = 0 := by
        rw [LinearMap.map_smul_of_tower, LinearMap.smul_apply, hβ g.y, smul_zero]
      have hαk : α (k • g.x) g.y = k • α g.x g.y := by
        rw [LinearMap.map_smul_of_tower, LinearMap.smul_apply]
      rw [hβ0, hαk, add_zero, succ_nsmul, add_nsmul]
      abel

@[simp, grind =] theorem pow_x (g : GeneralizedSemifieldGroup α β hβ) (k : ℕ) :
    (g ^ k).x = k • g.x := by rw [pow_eq]

@[simp, grind =] theorem pow_y (g : GeneralizedSemifieldGroup α β hβ) (k : ℕ) :
    (g ^ k).y = k • g.y := by rw [pow_eq]

@[simp, grind =] theorem pow_z (g : GeneralizedSemifieldGroup α β hβ) (k : ℕ) :
    (g ^ k).z = k • g.z + (k.choose 2) • α g.x g.y := by rw [pow_eq]

/-- Commutator formula in `GeneralizedSemifieldGroup α β hβ`:
`⁅g₁, g₂⁆ = ⟨0, 0, α g₁.x g₂.y - α g₂.x g₁.y + (2 : ℕ) • β g₁.y g₂.y⟩`. -/
theorem commutatorElement_eq (g₁ g₂ : GeneralizedSemifieldGroup α β hβ) :
    ⁅g₁, g₂⁆ = ⟨0, 0, α g₁.x g₂.y - α g₂.x g₁.y + (2 : ℕ) • β g₁.y g₂.y⟩ := by
  rw [commutatorElement_def, mul_assoc (g₁ * g₂) g₁⁻¹ g₂⁻¹]
  ext <;> simp only [mul_x, mul_y, mul_z, inv_x, inv_y, inv_z]
  · abel
  · abel
  · have hβneg : β (g₁.y + g₂.y) (-g₁.y + -g₂.y) = 0 := by
      rw [← neg_add, map_neg, hβ (g₁.y + g₂.y), neg_zero]
    simp only [map_neg, map_add, LinearMap.neg_apply, LinearMap.add_apply, neg_neg] at *
    rw [hβneg, add_zero, two_smul]
    abel

@[simp, grind =] theorem commutatorElement_x (g₁ g₂ : GeneralizedSemifieldGroup α β hβ) :
    ⁅g₁, g₂⁆.x = 0 := by rw [commutatorElement_eq]

@[simp, grind =] theorem commutatorElement_y (g₁ g₂ : GeneralizedSemifieldGroup α β hβ) :
    ⁅g₁, g₂⁆.y = 0 := by rw [commutatorElement_eq]

@[simp, grind =] theorem commutatorElement_z (g₁ g₂ : GeneralizedSemifieldGroup α β hβ) :
    ⁅g₁, g₂⁆.z = α g₁.x g₂.y - α g₂.x g₁.y + (2 : ℕ) • β g₁.y g₂.y := by
  rw [commutatorElement_eq]

end Basic

section Subgroups

variable {R V : Type*} [CommSemiring R] [AddCommGroup V] [Module R V]
  (α β : V →ₗ[R] V →ₗ[R] V) (hβ : ∀ y : V, β y y = 0)

/-- The canonical central $z$-axis subgroup `{(0, 0, z) | z ∈ V}`. -/
def zAxis : Subgroup (GeneralizedSemifieldGroup α β hβ) where
  carrier := {g | g.x = 0 ∧ g.y = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := by rintro g₁ g₂ ⟨hx₁, hy₁⟩ ⟨hx₂, hy₂⟩; simp [hx₁, hy₁, hx₂, hy₂]
  inv_mem' := by rintro g ⟨hx, hy⟩; simp [hx, hy]

@[simp, grind =] theorem mem_zAxis_iff {g : GeneralizedSemifieldGroup α β hβ} :
    g ∈ zAxis α β hβ ↔ g.x = 0 ∧ g.y = 0 := Iff.rfl

/-- The $z$-axis `zAxis α β hβ` is contained in the center of
`GeneralizedSemifieldGroup α β hβ`. -/
theorem zAxis_le_center :
    zAxis α β hβ ≤ Subgroup.center (GeneralizedSemifieldGroup α β hβ) := by
  rintro g ⟨hx, hy⟩
  rw [Subgroup.mem_center_iff]
  intro h
  ext <;> simp [hx, hy, add_comm]

/-- Every commutator lies on `zAxis α β hβ`. -/
theorem commutatorElement_mem_zAxis (g₁ g₂ : GeneralizedSemifieldGroup α β hβ) :
    ⁅g₁, g₂⁆ ∈ zAxis α β hβ := by
  rw [mem_zAxis_iff]
  exact ⟨commutatorElement_x g₁ g₂, commutatorElement_y g₁ g₂⟩

/-- The commutator subgroup is contained in `zAxis α β hβ`, so `GeneralizedSemifieldGroup α β hβ`
has nilpotency class at most $2$. -/
theorem commutator_le_zAxis :
    commutator (GeneralizedSemifieldGroup α β hβ) ≤ zAxis α β hβ := by
  rw [_root_.commutator_def, Subgroup.commutator_le]
  exact fun g₁ _ g₂ _ ↦ commutatorElement_mem_zAxis α β hβ g₁ g₂

/-- The $z$-axis `zAxis α β hβ` has cardinality `Nat.card V`. -/
theorem natCard_zAxis : Nat.card ↥(zAxis α β hβ) = Nat.card V := by
  let e : ↥(zAxis α β hβ) ≃ V :=
    { toFun := fun g ↦ g.val.z
      invFun := fun z ↦ ⟨⟨0, 0, z⟩, rfl, rfl⟩
      left_inv := fun ⟨g, hx, hy⟩ ↦
        Subtype.ext (GeneralizedSemifieldGroup.ext hx.symm hy.symm rfl)
      right_inv := fun _ ↦ rfl }
  exact Nat.card_congr e

/-- The canonical subgroup `subgroupB α β hβ = {(0, y, z) | y, z ∈ V}`. -/
def subgroupB : Subgroup (GeneralizedSemifieldGroup α β hβ) where
  carrier := {g | g.x = 0}
  one_mem' := rfl
  mul_mem' := by rintro g₁ g₂ (hx₁ : g₁.x = 0) (hx₂ : g₂.x = 0); simp [hx₁, hx₂]
  inv_mem' := by rintro g (hx : g.x = 0); simp [hx]

@[simp, grind =] theorem mem_subgroupB_iff {g : GeneralizedSemifieldGroup α β hβ} :
    g ∈ subgroupB α β hβ ↔ g.x = 0 := Iff.rfl

/-- `zAxis α β hβ` is contained in `subgroupB α β hβ`. -/
theorem zAxis_le_subgroupB : zAxis α β hβ ≤ subgroupB α β hβ :=
  fun _ hg ↦ hg.1

/-- The subgroup `subgroupB α β hβ` has cardinality `Nat.card V ^ 2`. -/
theorem natCard_subgroupB : Nat.card ↥(subgroupB α β hβ) = Nat.card V ^ 2 := by
  let e : ↥(subgroupB α β hβ) ≃ V × V :=
    { toFun := fun g ↦ (g.val.y, g.val.z)
      invFun := fun t ↦ ⟨⟨0, t.1, t.2⟩, rfl⟩
      left_inv := fun ⟨g, hx⟩ ↦ Subtype.ext (GeneralizedSemifieldGroup.ext hx.symm rfl rfl)
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod, sq]

/-- When `β = 0`, `subgroupB` is commutative. -/
theorem isMulCommutative_subgroupB_zero :
    IsMulCommutative ↥(subgroupB α (0 : V →ₗ[R] V →ₗ[R] V) fun _ ↦ rfl) := by
  refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
  have ha : a.val.x = 0 := a.property
  have hb : b.val.x = 0 := b.property
  ext <;> simp [ha, hb, add_comm]

end Subgroups

section NondegenerateAndCentralizer

variable {R V : Type*} [CommSemiring R] [AddCommGroup V] [Module R V]
  {α β : V →ₗ[R] V →ₗ[R] V} {hβ : ∀ y : V, β y y = 0}

/-- When `α` is left and right nondegenerate (injective at nonzero arguments), the center of
`GeneralizedSemifieldGroup α β hβ` equals `zAxis α β hβ`. -/
theorem center_eq_zAxis
    (hαL : ∀ u : V, u ≠ 0 → Function.Bijective (α u))
    (hαR : ∀ v : V, v ≠ 0 → Function.Bijective (α.flip v)) :
    Subgroup.center (GeneralizedSemifieldGroup α β hβ) = zAxis α β hβ := by
  refine le_antisymm (fun g hg ↦ ?_) (zAxis_le_center α β hβ)
  have hgy : g.y = 0 := by
    by_contra hne
    have hcomm : ⁅g, (⟨g.y, 0, 0⟩ : GeneralizedSemifieldGroup α β hβ)⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hg _).symm
    have hz := congrArg z hcomm
    simp only [commutatorElement_z, map_zero, smul_zero, zero_sub, add_zero, one_z,
      neg_eq_zero] at hz
    have hinj := (hαR g.y hne).1
    exact hne (hinj (by simpa [LinearMap.flip_apply] using hz))
  have hgx : g.x = 0 := by
    by_contra hne
    have hcomm : ⁅g, (⟨0, g.x, 0⟩ : GeneralizedSemifieldGroup α β hβ)⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hg _).symm
    have hz := congrArg z hcomm
    simp only [commutatorElement_z, hgy, map_zero, LinearMap.zero_apply, sub_zero, smul_zero,
      add_zero, one_z] at hz
    have hinj := (hαL g.x hne).1
    exact hne (hinj (by simpa using hz))
  exact ⟨hgx, hgy⟩

/-- When `V` is nontrivial and `α` is left nondegenerate, the commutator subgroup of
`GeneralizedSemifieldGroup α β hβ` equals `zAxis α β hβ`. -/
theorem commutator_eq_zAxis [Nontrivial V]
    (hαL : ∀ u : V, u ≠ 0 → Function.Bijective (α u)) :
    commutator (GeneralizedSemifieldGroup α β hβ) = zAxis α β hβ := by
  refine le_antisymm (commutator_le_zAxis α β hβ) fun g hg ↦ ?_
  obtain ⟨hx, hy⟩ := (mem_zAxis_iff α β hβ).mp hg
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : V)
  obtain ⟨v, hv⟩ := (hαL u₀ hu₀).2 g.z
  have hcomm : ⁅(⟨u₀, 0, 0⟩ : GeneralizedSemifieldGroup α β hβ), ⟨0, v, 0⟩⁆ = g := by
    ext <;> simp [hx, hy, hv]
  rw [← hcomm]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- If `v₀ ≠ 0` satisfies `∀ w : V, β v₀ w = 0` and `α` is right nondegenerate, then the
centralizer of `⟨0, v₀, 0⟩` in `GeneralizedSemifieldGroup α β hβ` is `subgroupB α β hβ`. -/
theorem centralizer_zero_left
    (hαR : ∀ v : V, v ≠ 0 → Function.Bijective (α.flip v))
    {v₀ : V} (hv₀ : v₀ ≠ 0) (hβ₀ : ∀ w : V, β v₀ w = 0) :
    Subgroup.centralizer ({⟨0, v₀, 0⟩} : Set (GeneralizedSemifieldGroup α β hβ)) =
      subgroupB α β hβ := by
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, mem_subgroupB_iff,
    commutatorElement_eq_one_iff_mul_comm.symm, GeneralizedSemifieldGroup.ext_iff]
  have hβswap : β g.y v₀ = 0 := by
    rw [← LinearMap.IsAlt.neg hβ v₀ g.y, hβ₀ g.y, neg_zero]
  simp only [commutatorElement_x, one_x, commutatorElement_y, one_y, commutatorElement_z,
    map_zero, LinearMap.zero_apply, sub_zero, hβswap, smul_zero, add_zero, one_z, true_and]
  refine ⟨fun h ↦ (hαR v₀ hv₀).1 ?_, fun hgx ↦ by simp [hgx]⟩
  simpa [LinearMap.flip_apply] using h

private lemma center_quotient_eq_map_center
    (hαL : ∀ u : V, u ≠ 0 → Function.Bijective (α u))
    (hαR : ∀ v : V, v ≠ 0 → Function.Bijective (α.flip v))
    {N : Subgroup ↥(Subgroup.center (GeneralizedSemifieldGroup α β hβ))}
    (hN : N ≠ ⊤)
    [(N.map (Subgroup.center (GeneralizedSemifieldGroup α β hβ)).subtype).Normal] :
    Subgroup.center
        (GeneralizedSemifieldGroup α β hβ ⧸
          N.map (Subgroup.center (GeneralizedSemifieldGroup α β hβ)).subtype) =
      (Subgroup.center (GeneralizedSemifieldGroup α β hβ)).map
        (QuotientGroup.mk'
          (N.map (Subgroup.center (GeneralizedSemifieldGroup α β hβ)).subtype)) := by
  let G := GeneralizedSemifieldGroup α β hβ
  let N' : Subgroup G := N.map (Subgroup.center G).subtype
  have hZ : Subgroup.center G = zAxis α β hβ := center_eq_zAxis hαL hαR
  refine le_antisymm (fun q hq ↦ ?_) ?_
  · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    have htop_of_mem : (∀ z : V, (⟨0, 0, z⟩ : G) ∈ N') → False := fun hmem ↦ hN <| by
      rw [Subgroup.eq_top_iff']
      rintro ⟨⟨x, y, z⟩, hz⟩
      obtain ⟨hx0, hy0⟩ := (mem_zAxis_iff α β hβ).mp (hZ ▸ hz)
      obtain ⟨w, hwN, hw⟩ := hmem z
      have h0 : (⟨x, y, z⟩ : G) = ⟨0, 0, z⟩ := GeneralizedSemifieldGroup.ext hx0 hy0 rfl
      have hw_eq : (⟨⟨x, y, z⟩, hz⟩ : ↥(Subgroup.center G)) = w := Subtype.ext (h0.trans hw.symm)
      exact hw_eq ▸ hwN
    have hcomm_mem : ∀ b : G, ⁅a, b⁆ ∈ N' := fun b ↦ by
      rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply N', map_commutatorElement,
        QuotientGroup.mk'_apply, QuotientGroup.mk'_apply]
      exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hq _).symm
    have hay : a.y = 0 := by
      by_contra hay0
      refine htop_of_mem fun z ↦ ?_
      obtain ⟨u, hu⟩ := (hαR a.y hay0).2 (-z)
      have hu' : -α u a.y = z := by
        have : α u a.y = -z := by simpa [LinearMap.flip_apply] using hu
        rw [this, neg_neg]
      have heq : ⁅a, (⟨u, 0, 0⟩ : G)⁆ = ⟨0, 0, z⟩ := by
        rw [commutatorElement_eq]
        simp [hu']
      exact heq ▸ hcomm_mem ⟨u, 0, 0⟩
    have hax : a.x = 0 := by
      by_contra hax0
      refine htop_of_mem fun z ↦ ?_
      obtain ⟨v, hv⟩ := (hαL a.x hax0).2 z
      have heq : ⁅a, (⟨0, v, 0⟩ : G)⁆ = ⟨0, 0, z⟩ := by
        rw [commutatorElement_eq]
        simp [hay, hv]
      exact heq ▸ hcomm_mem ⟨0, v, 0⟩
    exact ⟨a, hZ.symm ▸ (mem_zAxis_iff α β hβ).mpr ⟨hax, hay⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk'_apply N' x, ← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz x]

end NondegenerateAndCentralizer

section PGroupAndUltraspecial

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
  {α β : V →ₗ[ZMod p] V →ₗ[ZMod p] V} {hβ : ∀ y : V, β y y = 0}

private lemma zmod_nsmul_prime_eq_zero (v : V) : p • v = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p) p v, ZMod.natCast_self, zero_smul]

private lemma prime_dvd_choose_two (hp2 : p ≠ 2) : p ∣ p.choose 2 := by
  have hp : p.Prime := Fact.out
  have h2 : 2 ∣ p - 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    exact ⟨k, by omega⟩
  rw [Nat.choose_two_right, Nat.mul_div_assoc p h2]
  exact dvd_mul_right p _

/-- For an odd prime $p$, every element of `GeneralizedSemifieldGroup α β hβ` over $\mathbb{Z}/p$
satisfies `g ^ p = 1`. -/
theorem pow_prime_eq_one (hp2 : p ≠ 2) (g : GeneralizedSemifieldGroup α β hβ) : g ^ p = 1 := by
  rw [pow_eq]
  obtain ⟨m, hm⟩ := prime_dvd_choose_two (p := p) hp2
  ext <;> dsimp only
  · exact zmod_nsmul_prime_eq_zero g.x
  · exact zmod_nsmul_prime_eq_zero g.y
  · rw [zmod_nsmul_prime_eq_zero g.z, hm, mul_nsmul,
      zmod_nsmul_prime_eq_zero (p := p) (α g.x g.y), smul_zero, add_zero, one_z]

/-- For an odd prime $p$, `GeneralizedSemifieldGroup α β hβ` over $\mathbb{Z}/p$ is a
$p$-group. -/
theorem isPGroup (hp2 : p ≠ 2) : IsPGroup p (GeneralizedSemifieldGroup α β hβ) :=
  fun g ↦ ⟨1, by rw [pow_one]; exact pow_prime_eq_one hp2 g⟩

variable [Finite V] [Nontrivial V]

/-- For an odd prime $p$, a finite nontrivial $(\mathbb{Z}/p)$-module $V$, and left and right
nondegenerate `α`, `GeneralizedSemifieldGroup α β hβ` is a semi-extraspecial $p$-group. -/
theorem isSemiExtraspecialPGroup (hp2 : p ≠ 2)
    (hαL : ∀ u : V, u ≠ 0 → Function.Bijective (α u))
    (hαR : ∀ v : V, v ≠ 0 → Function.Bijective (α.flip v)) :
    IsSemiExtraspecialPGroup p (GeneralizedSemifieldGroup α β hβ) := by
  let G := GeneralizedSemifieldGroup α β hβ
  have hGP : IsPGroup p G := isPGroup hp2
  have hZ : Subgroup.center G = zAxis α β hβ := center_eq_zAxis hαL hαR
  have hcommG : commutator G = zAxis α β hβ := commutator_eq_zAxis hαL
  have hntZ : Nontrivial ↥(Subgroup.center G) := by
    have h1lt : 1 < Nat.card ↥(Subgroup.center G) := by
      rw [hZ, natCard_zAxis]
      exact Finite.one_lt_card
    exact Finite.one_lt_card_iff_nontrivial.mp h1lt
  refine isSemiExtraspecialPGroup_iff.mpr ⟨inferInstance, hGP, hntZ, fun N hN ↦ ?_⟩
  let N' : Subgroup G := N.map (Subgroup.center G).subtype
  have _ : N'.Normal := Subgroup.normal_of_le_center (Subgroup.map_subtype_le N)
  let π := QuotientGroup.mk' N'
  -- Step 1: Identify Z(G / N') = π(Z(G)).
  have hZQ : Subgroup.center (G ⧸ N') = (Subgroup.center G).map π :=
    center_quotient_eq_map_center hαL hαR hN.1
  -- Step 2: Identify [G / N', G / N'] = Z(G / N').
  have hcommQ : commutator (G ⧸ N') = Subgroup.center (G ⧸ N') := by
    rw [hZQ, hZ, ← hcommG, _root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective N')]
  -- Step 3: Identify Φ(G / N') = [G / N', G / N'] from exponent p.
  have hfratQ : frattini (G ⧸ N') = commutator (G ⧸ N') := by
    have hQP : IsPGroup p (G ⧸ N') := hGP.to_quotient N'
    rw [hQP.frattini_eq_top_agemo_sup_commutator, sup_eq_right, Subgroup.agemo_le_iff]
    intro q _
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    rw [pow_one, ← QuotientGroup.mk'_apply N' a, ← map_pow, pow_prime_eq_one hp2 a, map_one]
    exact one_mem _
  -- Step 4: Compute |Z(G / N')| = [Z(G) : N] = p.
  have hZcardQ : Nat.card ↥(Subgroup.center (G ⧸ N')) = p := by
    let φ : ↥(Subgroup.center G) →* (G ⧸ N') := π.comp (Subgroup.center G).subtype
    have hker_res : φ.ker = N := by
      ext z
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact ⟨fun ⟨w, hwN, hw⟩ ↦ (Subgroup.center G).subtype_injective hw ▸ hwN,
        fun hzN ↦ ⟨z, hzN, rfl⟩⟩
    have hrange : φ.range = Subgroup.center (G ⧸ N') := by
      rw [hZQ]
      ext q
      exact ⟨fun ⟨z, hz⟩ ↦ ⟨z.val, z.property, hz⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, hxy⟩⟩
    have hNidx : N.index = p :=
      ((hGP.to_subgroup (Subgroup.center G)).normal_and_index_eq_prime_of_isCoatom hN).2
    rw [← hrange, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv,
      hker_res, ← Subgroup.index_eq_card, hNidx]
  exact isExtraspecialPGroup_iff.mpr ⟨hGP.to_quotient N', hfratQ, hcommQ, hZcardQ⟩

/-- For an odd prime $p$, a finite nontrivial $(\mathbb{Z}/p)$-module $V$, and left and right
nondegenerate `α`, `GeneralizedSemifieldGroup α β hβ` is an ultraspecial $p$-group. -/
theorem isUltraspecialPGroup (hp2 : p ≠ 2)
    (hαL : ∀ u : V, u ≠ 0 → Function.Bijective (α u))
    (hαR : ∀ v : V, v ≠ 0 → Function.Bijective (α.flip v)) :
    IsUltraspecialPGroup p (GeneralizedSemifieldGroup α β hβ) := by
  let G := GeneralizedSemifieldGroup α β hβ
  have hZ : Subgroup.center G = zAxis α β hβ := center_eq_zAxis hαL hαR
  have hZcard : Nat.card ↥(Subgroup.center G) = Nat.card V := by
    rw [hZ, natCard_zAxis]
  have hidx : (Subgroup.center G).index = Nat.card ↥(Subgroup.center G) ^ 2 := by
    have hmul := (Subgroup.center G).card_mul_index
    rw [natCard_eq, hZcard] at hmul
    exact Nat.mul_left_cancel Nat.card_pos (hmul.trans (by rw [hZcard]; ring))
  exact isUltraspecialPGroup_iff.mpr ⟨isSemiExtraspecialPGroup hp2 hαL hαR, hidx⟩

end PGroupAndUltraspecial

section DivisionRingAndGaloisField

/-- For an odd prime $p$ and any finite nonassociative division ring (semifield) `F` over
$\mathbb{Z}/p$, `GeneralizedSemifieldGroup (LinearMap.mul (ZMod p) F) β hβ` is an ultraspecial
$p$-group. -/
theorem isUltraspecialPGroup_of_isDivisionRing {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {F : Type*} [NonUnitalNonAssocRing F] [NonAssocRing.IsDivisionRing F] [Finite F]
    [Module (ZMod p) F] [IsScalarTower (ZMod p) F F] [SMulCommClass (ZMod p) F F]
    (β : F →ₗ[ZMod p] F →ₗ[ZMod p] F) (hβ : ∀ y : F, β y y = 0) :
    IsUltraspecialPGroup p (GeneralizedSemifieldGroup (LinearMap.mul (ZMod p) F) β hβ) := by
  refine isUltraspecialPGroup hp2 ?_ ?_
  · intro u hu
    have hfn : ⇑(LinearMap.mul (ZMod p) F u) = (u * ·) := rfl
    rw [hfn]
    exact NonAssocRing.IsLeftDivisionRing.bijective_mul_left u hu
  · intro v hv
    have hfn : ⇑((LinearMap.mul (ZMod p) F).flip v) = (· * v) := rfl
    rw [hfn]
    exact NonAssocRing.IsRightDivisionRing.bijective_mul_right v hv

/-- For an odd prime $p$, $n \ge 1$, and any alternating $(\mathbb{Z}/p)$-bilinear map `β` on
`GaloisField p n`, `GeneralizedSemifieldGroup (LinearMap.mul (ZMod p) (GaloisField p n)) β hβ` is
an ultraspecial $p$-group of order $p^{3n}$. -/
theorem isUltraspecialPGroup_galoisField {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hn : 1 ≤ n)
    (β : GaloisField p n →ₗ[ZMod p] GaloisField p n →ₗ[ZMod p] GaloisField p n)
    (hβ : ∀ y : GaloisField p n, β y y = 0) :
    IsUltraspecialPGroup p
      (GeneralizedSemifieldGroup (LinearMap.mul (ZMod p) (GaloisField p n)) β hβ) ∧
      Nat.card (GeneralizedSemifieldGroup (LinearMap.mul (ZMod p) (GaloisField p n)) β hβ) =
        p ^ (3 * n) := by
  refine ⟨isUltraspecialPGroup_of_isDivisionRing hp2 β hβ, ?_⟩
  rw [natCard_eq, GaloisField.card p n (by omega), ← pow_mul, mul_comm]

end DivisionRingAndGaloisField

section Witnesses

/-- Concrete witness: the classical semifield group over `ZMod 3` (`β = 0`) is an ultraspecial
$3$-group of order $27$. -/
theorem isUltraspecialPGroup_semifieldGroup_zmod_three :
    IsUltraspecialPGroup 3
      (GeneralizedSemifieldGroup (LinearMap.mul (ZMod 3) (ZMod 3)) 0 fun _ ↦ rfl) ∧
      Nat.card (GeneralizedSemifieldGroup (LinearMap.mul (ZMod 3) (ZMod 3)) 0 fun _ ↦ rfl) =
        27 := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨isUltraspecialPGroup_of_isDivisionRing (p := 3) (by decide) 0 fun _ ↦ rfl, ?_⟩
  rw [natCard_eq, Nat.card_zmod]
  norm_num

/-- Concrete nontrivial-`β` witness over `GaloisField 3 3`: there exists a nonzero alternating
`(ZMod 3)`-bilinear map `β` on `GaloisField 3 3` yielding an ultraspecial $3$-group of order
$3^9$ and a nonzero $v_0$ annihilating `β v₀` whose centralizer is `subgroupB` (which is
nonabelian, unlike the `β = 0` case). -/
theorem exists_ultraspecial_galoisField_three_three_alt :
    ∃ (β : GaloisField 3 3 →ₗ[ZMod 3] GaloisField 3 3 →ₗ[ZMod 3] GaloisField 3 3)
      (hβ : ∀ y, β y y = 0), β ≠ 0 ∧
      IsUltraspecialPGroup 3
        (GeneralizedSemifieldGroup (LinearMap.mul (ZMod 3) (GaloisField 3 3)) β hβ) ∧
      Nat.card (GeneralizedSemifieldGroup (LinearMap.mul (ZMod 3) (GaloisField 3 3)) β hβ) =
        3 ^ 9 ∧
      ∃ v₀ : GaloisField 3 3, v₀ ≠ 0 ∧ (∀ w, β v₀ w = 0) ∧
        Subgroup.centralizer
          ({⟨0, v₀, 0⟩} :
            Set (GeneralizedSemifieldGroup (LinearMap.mul (ZMod 3) (GaloisField 3 3)) β hβ)) =
          subgroupB (LinearMap.mul (ZMod 3) (GaloisField 3 3)) β hβ ∧
        ¬ IsMulCommutative
          ↥(subgroupB (LinearMap.mul (ZMod 3) (GaloisField 3 3)) β hβ) := by
  -- Step 1: Construct a nonzero alternating (ZMod 3)-bilinear form β on F = GF(3³).
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let F := GaloisField 3 3
  have hdim : Module.finrank (ZMod 3) F = 3 := GaloisField.finrank 3 (by decide)
  let b : Module.Basis (Fin 3) (ZMod 3) F := Module.finBasisOfFinrankEq (ZMod 3) F hdim
  let β : F →ₗ[ZMod 3] F →ₗ[ZMod 3] F :=
    LinearMap.mk₂ (ZMod 3)
      (fun u v ↦ (b.coord 1 u * b.coord 2 v - b.coord 2 u * b.coord 1 v) • b 0)
      (fun _ _ _ ↦ by simp only [map_add]; rw [← add_smul]; congr 1; ring)
      (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul, smul_smul]; congr 1; ring)
      (fun _ _ _ ↦ by simp only [map_add]; rw [← add_smul]; congr 1; ring)
      (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul, smul_smul]; congr 1; ring)
  have hβ : ∀ y : F, β y y = 0 := fun y ↦ by
    change (b.coord 1 y * b.coord 2 y - b.coord 2 y * b.coord 1 y) • b 0 = 0
    rw [mul_comm (b.coord 2 y), sub_self, zero_smul]
  have hbcoord : ∀ i j : Fin 3, b.coord i (b j) = if i = j then 1 else 0 := fun i j ↦ by
    simp [b.coord_apply, b.repr_self, Finsupp.single_apply]
  have hβ12 : β (b 1) (b 2) = b 0 := by
    change (b.coord 1 (b 1) * b.coord 2 (b 2) - b.coord 2 (b 1) * b.coord 1 (b 2)) • b 0 = b 0
    simp [hbcoord]
  have hβne : β ≠ 0 := fun h0 ↦ by
    have hval : β (b 1) (b 2) = 0 := by rw [h0]; rfl
    exact b.ne_zero 0 (hβ12.symm.trans hval)
  -- Step 2: Deduce ultraspecial structure and order 3⁹ from isUltraspecialPGroup_galoisField.
  obtain ⟨hU, hcard⟩ := isUltraspecialPGroup_galoisField (p := 3) (n := 3) (by decide)
    (by decide) β hβ
  -- Step 3: Verify centralizer C_G(0, b 0, 0) = subgroupB.
  have hαR : ∀ v : F, v ≠ 0 → Function.Bijective ((LinearMap.mul (ZMod 3) F).flip v) :=
    fun v hv ↦ NonAssocRing.IsRightDivisionRing.bijective_mul_right v hv
  have hv₀ : ∀ w : F, β (b 0) w = 0 := fun w ↦ by
    change (b.coord 1 (b 0) * b.coord 2 w - b.coord 2 (b 0) * b.coord 1 w) • b 0 = 0
    simp [hbcoord]
  have hcent := centralizer_zero_left (α := LinearMap.mul (ZMod 3) F) (β := β) (hβ := hβ)
    hαR (b.ne_zero 0) hv₀
  -- Step 4: Verify subgroupB is nonabelian via [(0, b 1, 0), (0, b 2, 0)] = (0, 0, 2 • b 0) ≠ 1.
  have hnc : ¬ IsMulCommutative ↥(subgroupB (LinearMap.mul (ZMod 3) F) β hβ) := by
    intro hcomm
    let g₁ : ↥(subgroupB (LinearMap.mul (ZMod 3) F) β hβ) := ⟨⟨0, b 1, 0⟩, rfl⟩
    let g₂ : ↥(subgroupB (LinearMap.mul (ZMod 3) F) β hβ) := ⟨⟨0, b 2, 0⟩, rfl⟩
    have hcomm1 : ⁅g₁.val, g₂.val⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr (congrArg Subtype.val (mul_comm' g₁ g₂))
    have hz := congrArg GeneralizedSemifieldGroup.z hcomm1
    simp only [commutatorElement_z, g₁, g₂, map_zero, LinearMap.zero_apply, sub_zero, zero_add,
      one_z, hβ12] at hz
    have h3 : (3 : ℕ) • b 0 = 0 := zmod_nsmul_prime_eq_zero (p := 3) (b 0)
    have h1 : b 0 + (2 : ℕ) • b 0 = (3 : ℕ) • b 0 := (succ_nsmul' (b 0) 2).symm
    rw [hz, add_zero, h3] at h1
    exact b.ne_zero 0 h1
  exact ⟨β, hβ, hβne, hU, hcard, b 0, b.ne_zero 0, hv₀, hcent, hnc⟩

/-- Sharpness witness for `pow_prime_eq_one`: at `p = 2`, the semifield group over `ZMod 2`
contains elements of order exceeding $2$. -/
theorem exists_pow_two_ne_one_semifieldGroup_zmod_two :
    ∃ g : GeneralizedSemifieldGroup (LinearMap.mul (ZMod 2) (ZMod 2)) 0 fun _ ↦ rfl,
      g ^ 2 ≠ 1 := by
  refine ⟨⟨1, 1, 0⟩, fun h ↦ ?_⟩
  have hz := congrArg z h
  simp only [pow_z, nsmul_zero, show Nat.choose 2 2 = 1 by decide, zero_add,
    LinearMap.mul_apply', mul_one, one_smul, one_z] at hz
  exact one_ne_zero hz

end Witnesses

end GeneralizedSemifieldGroup

end Group
