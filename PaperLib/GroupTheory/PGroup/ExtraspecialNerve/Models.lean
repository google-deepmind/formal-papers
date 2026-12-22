module

public import PaperLib.GroupTheory.PGroup.Extraspecial
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

/-!
# Explicit Cocycle Models of Extraspecial and Almost Extraspecial $p$-Groups

Concrete coordinate cocycle models for $E_n^+(p)$, $E_n^-$,
$E_n^0 = E_n^+(2) \circ \mathbb{Z}/4\mathbb{Z}$, and the twisted diagonal subgroup
$\widehat{G} \le G \times G$.

## Main declarations

* `symplecticCocycle`, `stdSympBilin`, `isAlt_stdSympBilin`, `nondegenerate_stdSympBilin`.
* `ExtraspecialPlus`, `ExtraspecialPlus.centralGen`, `ExtraspecialPlus.xGen`,
  `ExtraspecialPlus.yGen`, `ExtraspecialPlus.commutatorElement_eq`, `ExtraspecialPlus.pow_eq`,
  `ExtraspecialPlus.pow_prime_eq_one_of_odd`, `ExtraspecialPlus.natCard_eq`,
  `ExtraspecialPlus.mulEquivHeisenbergGroup`, `ExtraspecialPlus.mulEquivDihedralGroupFour`,
  `ExtraspecialPlus.mulEquivCentralProductSucc`,
  `ExtraspecialPlus.mulEquivCentralProductDihedralFour`, `ExtraspecialPlus.isExtraspecialPGroup`,
  `ExtraspecialPlus.natCard_twoTorsion_two`, `ExtraspecialPlus.centralDiagSubgroup`,
  `ExtraspecialPlus.twistedDiagQuotientCentralMulEquiv`.
* `ExtraspecialMinusTwo`, `ExtraspecialMinusTwo.centralGen`, `ExtraspecialMinusTwo.xGen`,
  `ExtraspecialMinusTwo.yGen`, `ExtraspecialMinusTwo.commutatorElement_eq`,
  `ExtraspecialMinusTwo.sq_eq`, `ExtraspecialMinusTwo.natCard_eq`,
  `ExtraspecialMinusTwo.mulEquivQuaternionGroupTwo`,
  `ExtraspecialMinusTwo.mulEquivCentralProductSucc`, `ExtraspecialMinusTwo.isExtraspecialPGroup`,
  `ExtraspecialMinusTwo.shiftSucc`.
* `zmodTwoToFour`, `AlmostExtraspecialTwo`, `AlmostExtraspecialTwo.centralGen`,
  `AlmostExtraspecialTwo.xGen`, `AlmostExtraspecialTwo.yGen`,
  `AlmostExtraspecialTwo.commutatorElement_eq`, `AlmostExtraspecialTwo.sq_eq`,
  `AlmostExtraspecialTwo.natCard_eq`, `AlmostExtraspecialTwo.commutator_eq`,
  `AlmostExtraspecialTwo.natCard_commutator`, `AlmostExtraspecialTwo.ofExtraspecialPlus`,
  `AlmostExtraspecialTwo.mulEquivCentralProductZModFour`,
  `AlmostExtraspecialTwo.natCard_twoTorsion_two`,
  `AlmostExtraspecialTwo.natCard_twoTorsion_two_ne_extraspecialPlus`.
* `twistedDiagSubgroup`, `mem_twistedDiagSubgroup_iff`, `natCard_twistedDiagSubgroup`,
  `natCard_twistedDiagSubgroup_extraspecialPlus`,
  `natCard_twistedDiagSubgroup_almostExtraspecialTwo`,
  `natCard_twistedDiagSubgroup_almostExtraspecialTwo_two`,
  `commutator_twistedDiagSubgroup_le_diag`.

## References

* Ho Yiu Chung, Cihan Okay, Igor Sikora, *Simplicial techniques for operator solutions of linear
  constraint systems*, arXiv:2305.07974 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped commutatorElement BigOperators

/-! ### Standard symplectic cocycle and bilinear form -/

section SymplecticCocycle

/-- The standard hyperbolic bilinear cocycle $(u, v) \mapsto \sum_i u_{i,1} v_{i,2}$ on
`Fin n → ZMod p × ZMod p`. -/
def symplecticCocycle (p n : ℕ) (u v : Fin n → ZMod p × ZMod p) : ZMod p :=
  ∑ i : Fin n, (u i).1 * (v i).2

theorem symplecticCocycle_def (p n : ℕ) (u v : Fin n → ZMod p × ZMod p) :
    symplecticCocycle p n u v = ∑ i : Fin n, (u i).1 * (v i).2 := rfl

@[simp, grind =] theorem symplecticCocycle_zero_left (p n : ℕ) (v : Fin n → ZMod p × ZMod p) :
    symplecticCocycle p n 0 v = 0 := by simp [symplecticCocycle]

@[simp, grind =] theorem symplecticCocycle_zero_right (p n : ℕ) (u : Fin n → ZMod p × ZMod p) :
    symplecticCocycle p n u 0 = 0 := by simp [symplecticCocycle]

theorem symplecticCocycle_add_left (p n : ℕ) (u₁ u₂ v : Fin n → ZMod p × ZMod p) :
    symplecticCocycle p n (u₁ + u₂) v =
      symplecticCocycle p n u₁ v + symplecticCocycle p n u₂ v := by
  simp only [symplecticCocycle, Pi.add_apply, Prod.fst_add, add_mul, Finset.sum_add_distrib]

theorem symplecticCocycle_add_right (p n : ℕ) (u v₁ v₂ : Fin n → ZMod p × ZMod p) :
    symplecticCocycle p n u (v₁ + v₂) =
      symplecticCocycle p n u v₁ + symplecticCocycle p n u v₂ := by
  simp only [symplecticCocycle, Pi.add_apply, Prod.snd_add, mul_add, Finset.sum_add_distrib]

@[simp] theorem symplecticCocycle_neg_left (p n : ℕ) (u v : Fin n → ZMod p × ZMod p) :
    symplecticCocycle p n (-u) v = -symplecticCocycle p n u v := by
  simp only [symplecticCocycle, Pi.neg_apply, Prod.fst_neg, neg_mul, Finset.sum_neg_distrib]

@[simp] theorem symplecticCocycle_neg_right (p n : ℕ) (u v : Fin n → ZMod p × ZMod p) :
    symplecticCocycle p n u (-v) = -symplecticCocycle p n u v := by
  simp only [symplecticCocycle, Pi.neg_apply, Prod.snd_neg, mul_neg, Finset.sum_neg_distrib]

theorem symplecticCocycle_smul_left (p n : ℕ) (c : ZMod p) (u v : Fin n → ZMod p × ZMod p) :
    symplecticCocycle p n (c • u) v = c * symplecticCocycle p n u v := by
  simp only [symplecticCocycle, Pi.smul_apply, Prod.smul_fst, smul_eq_mul, mul_assoc,
    Finset.mul_sum]

theorem symplecticCocycle_smul_right (p n : ℕ) (c : ZMod p) (u v : Fin n → ZMod p × ZMod p) :
    symplecticCocycle p n u (c • v) = c * symplecticCocycle p n u v := by
  simp only [symplecticCocycle, Pi.smul_apply, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The standard nondegenerate alternating bilinear form
$B(u, v) = \sum_i (u_{i,1} v_{i,2} - v_{i,1} u_{i,2})$. -/
def stdSympBilin (p n : ℕ) : LinearMap.BilinForm (ZMod p) (Fin n → ZMod p × ZMod p) :=
  LinearMap.mk₂ (ZMod p)
    (fun u v ↦ symplecticCocycle p n u v - symplecticCocycle p n v u)
    (fun u₁ u₂ v ↦ by rw [symplecticCocycle_add_left, symplecticCocycle_add_right]; ring)
    (fun c u v ↦ by
      rw [symplecticCocycle_smul_left, symplecticCocycle_smul_right, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by rw [symplecticCocycle_add_right, symplecticCocycle_add_left]; ring)
    (fun c u v ↦ by
      rw [symplecticCocycle_smul_right, symplecticCocycle_smul_left, smul_eq_mul]; ring)

theorem stdSympBilin_def (p n : ℕ) (u v : Fin n → ZMod p × ZMod p) :
    stdSympBilin p n u v = symplecticCocycle p n u v - symplecticCocycle p n v u := rfl

@[simp, grind =] theorem stdSympBilin_apply (p n : ℕ) (u v : Fin n → ZMod p × ZMod p) :
    stdSympBilin p n u v = ∑ i : Fin n, ((u i).1 * (v i).2 - (v i).1 * (u i).2) := by
  rw [stdSympBilin_def, symplecticCocycle, symplecticCocycle, ← Finset.sum_sub_distrib]

theorem isAlt_stdSympBilin (p n : ℕ) : (stdSympBilin p n).IsAlt := fun u ↦ by
  rw [stdSympBilin_def, sub_self]

theorem stdSympBilin_single_snd (p n : ℕ) (u : Fin n → ZMod p × ZMod p) (i : Fin n) :
    stdSympBilin p n u (Pi.single i (0, 1)) = (u i).1 := by
  rw [stdSympBilin_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem stdSympBilin_single_fst (p n : ℕ) (u : Fin n → ZMod p × ZMod p) (i : Fin n) :
    stdSympBilin p n u (Pi.single i (1, 0)) = -(u i).2 := by
  rw [stdSympBilin_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem nondegenerate_stdSympBilin (p n : ℕ) : (stdSympBilin p n).Nondegenerate := by
  have hsep : (stdSympBilin p n).SeparatingLeft := fun u hu ↦ funext fun i ↦
    Prod.ext (by have := hu (Pi.single i (0, 1)); rwa [stdSympBilin_single_snd] at this)
      (neg_eq_zero.mp (by have := hu (Pi.single i (1, 0)); rwa [stdSympBilin_single_fst] at this))
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ (isAlt_stdSympBilin p n).isRefl u v (hv u)⟩

private lemma pi_single_ne {α : Type*} [DecidableEq α] {β : Type*} [Zero β] {i k : α} (h : k ≠ i)
    (b : β) : Pi.single (M := fun _ ↦ β) i b k = 0 :=
  Pi.single_eq_of_ne (M := fun _ ↦ β) h b

theorem stdSympBilin_disjoint_support {p n : ℕ} {u v : Fin n → ZMod p × ZMod p}
    (h : ∀ k, u k = 0 ∨ v k = 0) : stdSympBilin p n u v = 0 := by
  rw [stdSympBilin_apply, Finset.sum_eq_zero]
  intro k _; rcases h k with hk | hk <;> simp [hk]

theorem symplecticCocycle_disjoint_support {p n : ℕ} {u v : Fin n → ZMod p × ZMod p}
    (h : ∀ k, u k = 0 ∨ v k = 0) : symplecticCocycle p n u v = 0 := by
  rw [symplecticCocycle_def, Finset.sum_eq_zero]
  intro k _; rcases h k with hk | hk <;> simp [hk]

theorem symplecticCocycle_single_ne {p n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (a b : ZMod p × ZMod p) :
    symplecticCocycle p n (Pi.single i a) (Pi.single j b) = 0 :=
  symplecticCocycle_disjoint_support fun k ↦ by
    by_cases hk : k = i
    · subst hk; exact Or.inr (pi_single_ne hij b)
    · exact Or.inl (pi_single_ne hk a)

@[simp] theorem symplecticCocycle_single_self {p n : ℕ} (i : Fin n) (a b : ZMod p × ZMod p) :
    symplecticCocycle p n (Pi.single i a) (Pi.single i b) = a.1 * b.2 := by
  rw [symplecticCocycle_def, Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [pi_single_ne hki a]
  · intro h; exact absurd (Finset.mem_univ i) h

end SymplecticCocycle

/-- Every element of `ZMod 2` equals `0` or `1`. -/
theorem zmod_two_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide

/-! ### Plus-type extraspecial $p$-group $E_n^+(p)$ -/

/-- Explicit cocycle model for the plus-type extraspecial $p$-group $E_n^+(p)$ of order
$p^{2n+1}$ ($n \ge 1$, $p$ prime): pairs `(vec, z)` with
`(u, a) * (v, b) = (u + v, a + b + ∑ i, (u i).1 * (v i).2)`. -/
@[ext]
structure ExtraspecialPlus (p n : ℕ) where
  /-- The symplectic quotient coordinate in `Fin n → ZMod p × ZMod p`. -/
  vec : Fin n → ZMod p × ZMod p
  /-- The central coordinate in `ZMod p`. -/
  z : ZMod p
deriving DecidableEq

namespace ExtraspecialPlus

variable {p n : ℕ}

/-- Coordinate equivalence `ExtraspecialPlus p n ≃ (Fin n → ZMod p × ZMod p) × ZMod p`. -/
def equivProd (p n : ℕ) : ExtraspecialPlus p n ≃ (Fin n → ZMod p × ZMod p) × ZMod p where
  toFun g := (g.vec, g.z)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivProd_apply (g : ExtraspecialPlus p n) :
    equivProd p n g = (g.vec, g.z) := rfl

@[simp, grind =] theorem equivProd_symm_apply (x : (Fin n → ZMod p × ZMod p) × ZMod p) :
    (equivProd p n).symm x = ⟨x.1, x.2⟩ := rfl

instance [NeZero p] : Fintype (ExtraspecialPlus p n) := Fintype.ofEquiv _ (equivProd p n).symm

instance : Group (ExtraspecialPlus p n) where
  mul a b := ⟨a.vec + b.vec, a.z + b.z + symplecticCocycle p n a.vec b.vec⟩
  one := ⟨0, 0⟩
  inv a := ⟨-a.vec, -a.z + symplecticCocycle p n a.vec a.vec⟩
  mul_assoc a b c := by
    ext : 1
    · exact add_assoc a.vec b.vec c.vec
    · change a.z + b.z + symplecticCocycle p n a.vec b.vec + c.z +
          symplecticCocycle p n (a.vec + b.vec) c.vec =
        a.z + (b.z + c.z + symplecticCocycle p n b.vec c.vec) +
          symplecticCocycle p n a.vec (b.vec + c.vec)
      rw [symplecticCocycle_add_left, symplecticCocycle_add_right]; ring
  one_mul a := by
    ext : 1
    · exact zero_add a.vec
    · change 0 + a.z + symplecticCocycle p n 0 a.vec = a.z; simp
  mul_one a := by
    ext : 1
    · exact add_zero a.vec
    · change a.z + 0 + symplecticCocycle p n a.vec 0 = a.z; simp
  inv_mul_cancel a := by
    ext : 1
    · exact neg_add_cancel a.vec
    · change -a.z + symplecticCocycle p n a.vec a.vec + a.z +
        symplecticCocycle p n (-a.vec) a.vec = 0
      rw [symplecticCocycle_neg_left]; ring

@[simp, grind =] theorem mul_vec (a b : ExtraspecialPlus p n) : (a * b).vec = a.vec + b.vec := rfl

@[simp, grind =] theorem mul_z (a b : ExtraspecialPlus p n) :
    (a * b).z = a.z + b.z + symplecticCocycle p n a.vec b.vec := rfl

@[simp, grind =] theorem one_vec : (1 : ExtraspecialPlus p n).vec = 0 := rfl

@[simp, grind =] theorem one_z : (1 : ExtraspecialPlus p n).z = 0 := rfl

@[simp, grind =] theorem inv_vec (a : ExtraspecialPlus p n) : a⁻¹.vec = -a.vec := rfl

@[simp, grind =] theorem inv_z (a : ExtraspecialPlus p n) :
    a⁻¹.z = -a.z + symplecticCocycle p n a.vec a.vec := rfl

/-- Canonical central generator `⟨0, 1⟩` of `ExtraspecialPlus p n`. -/
def centralGen (p n : ℕ) : ExtraspecialPlus p n := ⟨0, 1⟩

theorem centralGen_def (p n : ℕ) : centralGen p n = ⟨0, 1⟩ := rfl

@[simp, grind =] theorem centralGen_vec : (centralGen p n).vec = 0 := rfl

@[simp, grind =] theorem centralGen_z : (centralGen p n).z = 1 := rfl

/-- Standard $x$-generator `⟨Pi.single i (1, 0), 0⟩` of `ExtraspecialPlus p n`. -/
def xGen (p : ℕ) (i : Fin n) : ExtraspecialPlus p n := ⟨Pi.single i (1, 0), 0⟩

/-- Standard $y$-generator `⟨Pi.single i (0, 1), 0⟩` of `ExtraspecialPlus p n`. -/
def yGen (p : ℕ) (i : Fin n) : ExtraspecialPlus p n := ⟨Pi.single i (0, 1), 0⟩

theorem xGen_def (p : ℕ) (i : Fin n) : xGen p i = ⟨Pi.single i (1, 0), 0⟩ := rfl

theorem yGen_def (p : ℕ) (i : Fin n) : yGen p i = ⟨Pi.single i (0, 1), 0⟩ := rfl

@[simp, grind =] theorem xGen_vec (i : Fin n) : (xGen p i).vec = Pi.single i (1, 0) := rfl

@[simp, grind =] theorem xGen_z (i : Fin n) : (xGen p i).z = 0 := rfl

@[simp, grind =] theorem yGen_vec (i : Fin n) : (yGen p i).vec = Pi.single i (0, 1) := rfl

@[simp, grind =] theorem yGen_z (i : Fin n) : (yGen p i).z = 0 := rfl

@[simp, grind =] theorem commutatorElement_eq (a b : ExtraspecialPlus p n) :
    ⁅a, b⁆ = ⟨0, stdSympBilin p n a.vec b.vec⟩ := by
  rw [commutatorElement_def]; ext : 1
  · simp [add_assoc]
  · simp only [mul_z, mul_vec, inv_z, inv_vec, stdSympBilin_def,
      symplecticCocycle_add_left, symplecticCocycle_neg_left, symplecticCocycle_neg_right]; ring

theorem commute_iff (a b : ExtraspecialPlus p n) :
    Commute a b ↔ stdSympBilin p n a.vec b.vec = 0 := by
  rw [Commute, SemiconjBy, ← commutatorElement_eq_one_iff_mul_comm, commutatorElement_eq,
    ExtraspecialPlus.ext_iff]; simp

theorem pow_eq (a : ExtraspecialPlus p n) (k : ℕ) :
    a ^ k = ⟨(k : ZMod p) • a.vec,
      (k : ZMod p) * a.z + ((k.choose 2 : ℕ) : ZMod p) * symplecticCocycle p n a.vec a.vec⟩ := by
  induction k with
  | zero => ext : 1 <;> simp
  | succ k ih =>
    rw [pow_succ, ih]; ext : 1
    · simp only [mul_vec, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    · simp only [mul_z, symplecticCocycle_smul_left, Nat.choose_succ_succ, Nat.choose_one_right,
        Nat.cast_add, Nat.cast_one]; ring

theorem sq_eq_two (a : ExtraspecialPlus 2 n) :
    a ^ 2 = ⟨0, symplecticCocycle 2 n a.vec a.vec⟩ := by
  rw [pow_eq]; ext : 1 <;> simp [show (2 : ZMod 2) = 0 from rfl]

/-- For an odd prime $p$, every element of `ExtraspecialPlus p n` satisfies $a^p = 1$. -/
theorem pow_prime_eq_one_of_odd (hp : Nat.Prime p) (hp2 : 2 < p) (a : ExtraspecialPlus p n) :
    a ^ p = 1 := by
  rw [pow_eq]
  have hch : ((p.choose 2 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_self (by omega) (by omega))
  ext : 1 <;> simp [hch]

theorem mem_center_iff (a : ExtraspecialPlus p n) :
    a ∈ Subgroup.center (ExtraspecialPlus p n) ↔ a.vec = 0 := by
  rw [Subgroup.mem_center_iff]
  exact ⟨fun h ↦ (nondegenerate_stdSympBilin p n).1 a.vec fun v ↦
    (commute_iff a ⟨v, 0⟩).mp (h ⟨v, 0⟩).symm, fun ha b ↦
    ((commute_iff b a).mpr (by rw [ha, map_zero])).eq⟩

@[simp] theorem centralGen_mem_center :
    centralGen p n ∈ Subgroup.center (ExtraspecialPlus p n) := (mem_center_iff _).mpr rfl

theorem natCard_eq : Nat.card (ExtraspecialPlus p n) = p ^ (2 * n + 1) := by
  rw [Nat.card_congr (equivProd p n), Nat.card_prod, Nat.card_fun, Nat.card_prod, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin, ← sq, ← pow_mul, ← pow_succ]

/-- Explicit isomorphism `ExtraspecialPlus p 1 ≃* TauCeti.HeisenbergGroup (ZMod p)`. -/
def mulEquivHeisenbergGroup (p : ℕ) :
    ExtraspecialPlus p 1 ≃* TauCeti.HeisenbergGroup (ZMod p) where
  toFun a := ⟨(a.vec 0).1, (a.vec 0).2, a.z⟩
  invFun h := ⟨fun _ ↦ (h.x, h.y), h.z⟩
  left_inv a := by ext i <;> [rw [Fin.eq_zero i]; rw [Fin.eq_zero i]; rfl]
  right_inv _ := rfl
  map_mul' a b := by ext <;> [rfl; rfl; simp [TauCeti.HeisenbergGroup.mul_z, symplecticCocycle]]

@[simp, grind =] theorem mulEquivHeisenbergGroup_apply (a : ExtraspecialPlus p 1) :
    mulEquivHeisenbergGroup p a = ⟨(a.vec 0).1, (a.vec 0).2, a.z⟩ := rfl

@[simp, grind =] theorem mulEquivHeisenbergGroup_symm_apply
    (h : TauCeti.HeisenbergGroup (ZMod p)) :
    (mulEquivHeisenbergGroup p).symm h = ⟨fun _ ↦ (h.x, h.y), h.z⟩ := rfl

/-- Explicit forward map `ExtraspecialPlus 2 1 → DihedralGroup 4`. -/
def toDihedralFour (a : ExtraspecialPlus 2 1) : DihedralGroup 4 :=
  match (a.vec 0).1, (a.vec 0).2, a.z with
  | 0, 0, 0 => .r 0 | 0, 0, 1 => .r 2 | 1, 1, 0 => .r 3 | 1, 1, 1 => .r 1
  | 1, 0, 0 => .sr 0 | 1, 0, 1 => .sr 2 | 0, 1, 0 => .sr 1 | 0, 1, 1 => .sr 3

/-- Explicit inverse map `DihedralGroup 4 → ExtraspecialPlus 2 1`. -/
def ofDihedralFour : DihedralGroup 4 → ExtraspecialPlus 2 1
  | .r 0 => ⟨fun _ ↦ (0, 0), 0⟩ | .r 1 => ⟨fun _ ↦ (1, 1), 1⟩
  | .r 2 => ⟨fun _ ↦ (0, 0), 1⟩ | .r 3 => ⟨fun _ ↦ (1, 1), 0⟩
  | .sr 0 => ⟨fun _ ↦ (1, 0), 0⟩ | .sr 1 => ⟨fun _ ↦ (0, 1), 0⟩
  | .sr 2 => ⟨fun _ ↦ (1, 0), 1⟩ | .sr 3 => ⟨fun _ ↦ (0, 1), 1⟩

/-- Explicit isomorphism `ExtraspecialPlus 2 1 ≃* DihedralGroup 4`. -/
def mulEquivDihedralGroupFour : ExtraspecialPlus 2 1 ≃* DihedralGroup 4 where
  toFun := toDihedralFour
  invFun := ofDihedralFour
  left_inv a := by
    have ha : a = ⟨fun _ ↦ a.vec 0, a.z⟩ := by
      ext i <;> [rw [Fin.eq_zero i]; rw [Fin.eq_zero i]; rfl]
    rw [ha]; generalize a.vec 0 = u, a.z = az; revert u az; decide
  right_inv d := by revert d; decide
  map_mul' a b := by
    have ha : a = ⟨fun _ ↦ a.vec 0, a.z⟩ := by
      ext i <;> [rw [Fin.eq_zero i]; rw [Fin.eq_zero i]; rfl]
    have hb : b = ⟨fun _ ↦ b.vec 0, b.z⟩ := by
      ext i <;> [rw [Fin.eq_zero i]; rw [Fin.eq_zero i]; rfl]
    rw [ha, hb]; generalize a.vec 0 = u, a.z = az, b.vec 0 = v, b.z = bz
    revert u az v bz; decide

/-- Canonical center isomorphism between `ExtraspecialPlus p n` and `ExtraspecialPlus p m`. -/
def centerEquiv (p n m : ℕ) :
    ↥(Subgroup.center (ExtraspecialPlus p n)) ≃* ↥(Subgroup.center (ExtraspecialPlus p m)) where
  toFun z := ⟨⟨0, z.val.z⟩, (mem_center_iff _).mpr rfl⟩
  invFun z := ⟨⟨0, z.val.z⟩, (mem_center_iff _).mpr rfl⟩
  left_inv z := Subtype.ext (ExtraspecialPlus.ext ((mem_center_iff z.val).mp z.property).symm rfl)
  right_inv z := Subtype.ext (ExtraspecialPlus.ext ((mem_center_iff z.val).mp z.property).symm rfl)
  map_mul' a b := Subtype.ext (ExtraspecialPlus.ext (by simp)
    (by simp [(mem_center_iff a.val).mp a.property, (mem_center_iff b.val).mp b.property]))

/-- Central-product decomposition
`ExtraspecialPlus p (n + 1) ≃* CentralProduct (ExtraspecialPlus p n) (ExtraspecialPlus p 1)`. -/
noncomputable def mulEquivCentralProductSucc (p n : ℕ) :
    ExtraspecialPlus p (n + 1) ≃*
      Group.CentralProduct (le_refl (Subgroup.center (ExtraspecialPlus p n)))
        (le_refl (Subgroup.center (ExtraspecialPlus p 1))) (centerEquiv p n 1) := by
  let f : ExtraspecialPlus p n × ExtraspecialPlus p 1 →* ExtraspecialPlus p (n + 1) :=
    { toFun := fun q ↦ ⟨Fin.snoc q.1.vec (q.2.vec 0), q.1.z + q.2.z⟩
      map_one' := by
        ext i <;> [refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp;
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp; simp]
      map_mul' := fun a b ↦ by
        ext i
        · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        · have h1 : symplecticCocycle p 1 a.2.vec b.2.vec = (a.2.vec 0).1 * (b.2.vec 0).2 := by
            simp [symplecticCocycle]
          simp only [Prod.fst_mul, Prod.snd_mul, mul_z, h1]
          simp only [symplecticCocycle, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
          ring }
  have hker : f.ker = Subgroup.centralProductDiag (le_refl _) (le_refl _) (centerEquiv p n 1) := by
    ext ⟨a, b⟩
    simp only [MonoidHom.mem_ker, Subgroup.mem_centralProductDiag_iff, f, MonoidHom.coe_mk,
      OneHom.coe_mk]
    constructor
    · intro h
      have hvec : (Fin.snoc a.vec (b.vec 0) : Fin (n + 1) → ZMod p × ZMod p) = 0 := by
        simpa using congrArg ExtraspecialPlus.vec h
      have ha : a.vec = 0 := funext fun j ↦ by simpa using congrFun hvec j.castSucc
      have hb : b.vec = 0 := funext fun j ↦ by
        rw [Fin.eq_zero j]; simpa using congrFun hvec (Fin.last n)
      have hz : a.z + b.z = 0 := by simpa using congrArg ExtraspecialPlus.z h
      refine ⟨⟨a, (mem_center_iff a).mpr ha⟩, Prod.ext rfl ?_⟩
      ext : 1 <;> [simp [centerEquiv, hb];
        simp [centerEquiv, show b.z = -a.z from eq_neg_of_add_eq_zero_right hz]]
    · rintro ⟨z, h⟩
      have ha : z.val = a := congrArg Prod.fst h
      have hb : (centerEquiv p n 1 z : ExtraspecialPlus p 1)⁻¹ = b := congrArg Prod.snd h
      subst ha; subst hb; have hz0 : z.val.vec = 0 := (mem_center_iff z.val).mp z.property
      ext i <;> [refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [hz0, centerEquiv];
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [hz0, centerEquiv]; simp [centerEquiv]]
  have hsurj : Function.Surjective f := fun g ↦
    ⟨(⟨Fin.init g.vec, g.z⟩, ⟨fun _ ↦ g.vec (Fin.last n), 0⟩), by
      ext i
      · change (Fin.snoc (Fin.init g.vec) (g.vec (Fin.last n)) i).1 = (g.vec i).1
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.init]
      · change (Fin.snoc (Fin.init g.vec) (g.vec (Fin.last n)) i).2 = (g.vec i).2
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.init]
      · change g.z + 0 = g.z; exact add_zero g.z⟩
  exact (QuotientGroup.quotientKerEquivOfSurjective f hsurj).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hker)

/-- For every prime $p$ and every $n \ge 1$, `ExtraspecialPlus p n` is an extraspecial $p$-group. -/
theorem isExtraspecialPGroup [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    IsExtraspecialPGroup p (ExtraspecialPlus p n) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      exact (isExtraspecialPGroup_congr (mulEquivHeisenbergGroup p)).mpr
        isExtraspecialPGroup_heisenbergGroup_zmod
    | succ k =>
      have h1 : IsExtraspecialPGroup p (ExtraspecialPlus p 1) :=
        (isExtraspecialPGroup_congr (mulEquivHeisenbergGroup p)).mpr
          isExtraspecialPGroup_heisenbergGroup_zmod
      exact (isExtraspecialPGroup_congr (mulEquivCentralProductSucc p (k + 1))).mpr
        (Group.CentralProduct.isExtraspecialPGroup (ih (by omega)) h1 (centerEquiv p (k + 1) 1))

/-- Explicit isomorphism identifying `ExtraspecialPlus 2 2` with $D_8 \circ D_8$. -/
noncomputable def mulEquivCentralProductDihedralFour :
    ExtraspecialPlus 2 2 ≃*
      Group.CentralProduct (le_refl (Subgroup.center (DihedralGroup 4)))
        (le_refl (Subgroup.center (DihedralGroup 4))) (MulEquiv.refl _) := by
  let e := mulEquivDihedralGroupFour; let θ := centerEquiv 2 1 1
  have hθ : ∀ z : Subgroup.center (ExtraspecialPlus 2 1), (θ z : ExtraspecialPlus 2 1) = z.val :=
    fun z ↦ ExtraspecialPlus.ext ((mem_center_iff z.val).mp z.property).symm rfl
  let g : ExtraspecialPlus 2 1 × ExtraspecialPlus 2 1 ≃* DihedralGroup 4 × DihedralGroup 4 :=
    MulEquiv.prodCongr e e
  have hmap : (Subgroup.centralProductDiag (le_refl _) (le_refl _) θ).map g.toMonoidHom =
      Subgroup.centralProductDiag (le_refl _) (le_refl _) (MulEquiv.refl _) := by
    ext ⟨x, y⟩
    simp only [Subgroup.mem_map, Subgroup.mem_centralProductDiag_iff, MulEquiv.coe_toMonoidHom,
      MulEquiv.refl_apply, g]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, hxy⟩
      have hx : e z.val = x := congrArg Prod.fst hxy
      have hy : e (θ z : ExtraspecialPlus 2 1)⁻¹ = y := congrArg Prod.snd hxy
      refine ⟨⟨x, ?_⟩, Prod.ext rfl ?_⟩
      · rw [← hx, Subgroup.mem_center_iff]; intro d
        simpa using congrArg e (Subgroup.mem_center_iff.mp z.property (e.symm d))
      · change x⁻¹ = y; rw [← hy, map_inv, hθ z, hx]
    · rintro ⟨z, hxy⟩
      have hx : z.val = x := congrArg Prod.fst hxy; have hy : z.val⁻¹ = y := congrArg Prod.snd hxy
      let w : Subgroup.center (ExtraspecialPlus 2 1) :=
        ⟨e.symm z.val, Subgroup.mem_center_iff.mpr fun d ↦ e.injective <| by
          simpa using Subgroup.mem_center_iff.mp z.property (e d)⟩
      refine ⟨(w.val, (θ w : ExtraspecialPlus 2 1)⁻¹), ⟨w, rfl⟩, Prod.ext ?_ ?_⟩
      · change e w.val = x; simp [w, hx]
      · change e (θ w : ExtraspecialPlus 2 1)⁻¹ = y; rw [map_inv, hθ w]; simp [w, hy]
  exact (mulEquivCentralProductSucc 2 1).trans (QuotientGroup.congr _ _ g hmap)

@[simp] theorem xGen_sq_two {n : ℕ} (i : Fin n) : (xGen 2 i : ExtraspecialPlus 2 n) ^ 2 = 1 := by
  rw [sq_eq_two]
  exact ExtraspecialPlus.ext rfl (by simp [xGen_vec])

@[simp] theorem yGen_sq_two {n : ℕ} (i : Fin n) : (yGen 2 i : ExtraspecialPlus 2 n) ^ 2 = 1 := by
  rw [sq_eq_two]
  exact ExtraspecialPlus.ext rfl (by simp [yGen_vec])

@[simp] theorem centralGen_sq_two (n : ℕ) : (centralGen 2 n) ^ 2 = 1 := by
  rw [sq_eq_two]
  exact ExtraspecialPlus.ext rfl (by simp [centralGen_vec])

theorem commute_xGen_xGen {p n : ℕ} (i j : Fin n) :
    Commute (xGen p i : ExtraspecialPlus p n) (xGen p j) := by
  rw [commute_iff, xGen_vec, xGen_vec, stdSympBilin_def]
  by_cases hij : i = j
  · subst hij; simp
  · simp [symplecticCocycle_single_ne hij, symplecticCocycle_single_ne (Ne.symm hij)]

theorem commute_yGen_yGen {p n : ℕ} (i j : Fin n) :
    Commute (yGen p i : ExtraspecialPlus p n) (yGen p j) := by
  rw [commute_iff, yGen_vec, yGen_vec, stdSympBilin_def]
  by_cases hij : i = j
  · subst hij; simp
  · simp [symplecticCocycle_single_ne hij, symplecticCocycle_single_ne (Ne.symm hij)]

theorem commute_xGen_yGen_of_ne {p n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Commute (xGen p i : ExtraspecialPlus p n) (yGen p j) := by
  rw [commute_iff, xGen_vec, yGen_vec, stdSympBilin_def,
    symplecticCocycle_single_ne hij, symplecticCocycle_single_ne hij.symm, sub_zero]

/-- The group `ExtraspecialPlus 2 2` has exactly `20` elements satisfying `g ^ 2 = 1`. -/
theorem natCard_twoTorsion_two :
    Nat.card { g : ExtraspecialPlus 2 2 // g ^ 2 = 1 } = 20 := by
  let e : { g : ExtraspecialPlus 2 2 // g ^ 2 = 1 } ≃
      { q : ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) × ZMod 2 //
        q.1.1.1 * q.1.1.2 + q.1.2.1 * q.1.2.2 = 0 } :=
    { toFun := fun ⟨g, hg⟩ ↦ ⟨((g.vec 0, g.vec 1), g.z), by
        have hz : symplecticCocycle 2 2 g.vec g.vec = 0 := by
          simpa [sq_eq_two] using congrArg ExtraspecialPlus.z hg
        simpa [symplecticCocycle_def, Fin.sum_univ_two] using hz⟩
      invFun := fun ⟨q, hq⟩ ↦ ⟨⟨![q.1.1, q.1.2], q.2⟩, by
        rw [sq_eq_two]; refine ExtraspecialPlus.ext rfl ?_
        simpa [symplecticCocycle_def, Fin.sum_univ_two] using hq⟩
      left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (ExtraspecialPlus.ext
        (funext fun i ↦ by fin_cases i <;> rfl) rfl)
      right_inv := fun ⟨q, _⟩ ↦ Subtype.ext (Prod.ext (Prod.ext rfl rfl) rfl) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

end ExtraspecialPlus

/-! ### Minus-type extraspecial $2$-group $E_n^-$ -/

/-- The minus-type bilinear cocycle on `Fin n → ZMod 2 × ZMod 2`, adding $u_{0,1} v_{0,1} +
u_{0,2} v_{0,2}$ on coordinate $0$ whenever $n \ge 1$. -/
def minusTwoCocycle (n : ℕ) (u v : Fin n → ZMod 2 × ZMod 2) : ZMod 2 :=
  symplecticCocycle 2 n u v +
    if h : 0 < n then (u ⟨0, h⟩).1 * (v ⟨0, h⟩).1 + (u ⟨0, h⟩).2 * (v ⟨0, h⟩).2 else 0

theorem minusTwoCocycle_def (n : ℕ) (u v : Fin n → ZMod 2 × ZMod 2) :
    minusTwoCocycle n u v = symplecticCocycle 2 n u v +
      if h : 0 < n then (u ⟨0, h⟩).1 * (v ⟨0, h⟩).1 + (u ⟨0, h⟩).2 * (v ⟨0, h⟩).2 else 0 := rfl

@[simp, grind =] theorem minusTwoCocycle_zero_left (n : ℕ) (v : Fin n → ZMod 2 × ZMod 2) :
    minusTwoCocycle n 0 v = 0 := by simp [minusTwoCocycle]

@[simp, grind =] theorem minusTwoCocycle_zero_right (n : ℕ) (u : Fin n → ZMod 2 × ZMod 2) :
    minusTwoCocycle n u 0 = 0 := by simp [minusTwoCocycle]

theorem minusTwoCocycle_add_left (n : ℕ) (u₁ u₂ v : Fin n → ZMod 2 × ZMod 2) :
    minusTwoCocycle n (u₁ + u₂) v = minusTwoCocycle n u₁ v + minusTwoCocycle n u₂ v := by
  simp only [minusTwoCocycle, symplecticCocycle_add_left]
  split_ifs <;> [simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; skip] <;> ring

theorem minusTwoCocycle_add_right (n : ℕ) (u v₁ v₂ : Fin n → ZMod 2 × ZMod 2) :
    minusTwoCocycle n u (v₁ + v₂) = minusTwoCocycle n u v₁ + minusTwoCocycle n u v₂ := by
  simp only [minusTwoCocycle, symplecticCocycle_add_right]
  split_ifs <;> [simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; skip] <;> ring

theorem minusTwoCocycle_smul_left (n : ℕ) (c : ZMod 2) (u v : Fin n → ZMod 2 × ZMod 2) :
    minusTwoCocycle n (c • u) v = c * minusTwoCocycle n u v := by
  simp only [minusTwoCocycle, symplecticCocycle_smul_left]
  split_ifs <;> [simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; skip] <;>
    ring

theorem minusTwoCocycle_smul_right (n : ℕ) (c : ZMod 2) (u v : Fin n → ZMod 2 × ZMod 2) :
    minusTwoCocycle n u (c • v) = c * minusTwoCocycle n u v := by
  simp only [minusTwoCocycle, symplecticCocycle_smul_right]
  split_ifs <;> [simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; skip] <;>
    ring

theorem minusTwoCocycle_sub_swap (n : ℕ) (u v : Fin n → ZMod 2 × ZMod 2) :
    minusTwoCocycle n u v - minusTwoCocycle n v u = stdSympBilin 2 n u v := by
  simp only [minusTwoCocycle, stdSympBilin_def]; split_ifs <;> ring

/-- Explicit cocycle model for $E_n^- \cong Q_8 \circ D_8^{\circ (n-1)}$ ($n \ge 1$). -/
@[ext]
structure ExtraspecialMinusTwo (n : ℕ) where
  /-- The symplectic quotient coordinate in `Fin n → ZMod 2 × ZMod 2`. -/
  vec : Fin n → ZMod 2 × ZMod 2
  /-- The central coordinate in `ZMod 2`. -/
  z : ZMod 2
deriving DecidableEq

namespace ExtraspecialMinusTwo

variable {n : ℕ}

/-- Coordinate equivalence `ExtraspecialMinusTwo n ≃ (Fin n → ZMod 2 × ZMod 2) × ZMod 2`. -/
def equivProd (n : ℕ) : ExtraspecialMinusTwo n ≃ (Fin n → ZMod 2 × ZMod 2) × ZMod 2 where
  toFun g := (g.vec, g.z)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivProd_apply (g : ExtraspecialMinusTwo n) :
    equivProd n g = (g.vec, g.z) := rfl

@[simp, grind =] theorem equivProd_symm_apply (x : (Fin n → ZMod 2 × ZMod 2) × ZMod 2) :
    (equivProd n).symm x = ⟨x.1, x.2⟩ := rfl

instance : Fintype (ExtraspecialMinusTwo n) := Fintype.ofEquiv _ (equivProd n).symm

instance : Group (ExtraspecialMinusTwo n) where
  mul a b := ⟨a.vec + b.vec, a.z + b.z + minusTwoCocycle n a.vec b.vec⟩
  one := ⟨0, 0⟩
  inv a := ⟨a.vec, a.z + minusTwoCocycle n a.vec a.vec⟩
  mul_assoc a b c := by
    ext : 1
    · exact add_assoc a.vec b.vec c.vec
    · change a.z + b.z + minusTwoCocycle n a.vec b.vec + c.z +
          minusTwoCocycle n (a.vec + b.vec) c.vec =
        a.z + (b.z + c.z + minusTwoCocycle n b.vec c.vec) +
          minusTwoCocycle n a.vec (b.vec + c.vec)
      rw [minusTwoCocycle_add_left, minusTwoCocycle_add_right]; ring
  one_mul a := by
    ext : 1
    · exact zero_add a.vec
    · change 0 + a.z + minusTwoCocycle n 0 a.vec = a.z; simp
  mul_one a := by
    ext : 1
    · exact add_zero a.vec
    · change a.z + 0 + minusTwoCocycle n a.vec 0 = a.z; simp
  inv_mul_cancel a := by
    ext i
    · exact CharTwo.add_self_eq_zero (a.vec i).1
    · exact CharTwo.add_self_eq_zero (a.vec i).2
    · change a.z + minusTwoCocycle n a.vec a.vec + a.z + minusTwoCocycle n a.vec a.vec = 0
      rw [show a.z + minusTwoCocycle n a.vec a.vec + a.z + minusTwoCocycle n a.vec a.vec =
        (a.z + a.z) + (minusTwoCocycle n a.vec a.vec + minusTwoCocycle n a.vec a.vec) by ring,
        CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

@[simp, grind =] theorem mul_vec (a b : ExtraspecialMinusTwo n) : (a * b).vec = a.vec + b.vec := rfl

@[simp, grind =] theorem mul_z (a b : ExtraspecialMinusTwo n) :
    (a * b).z = a.z + b.z + minusTwoCocycle n a.vec b.vec := rfl

@[simp, grind =] theorem one_vec : (1 : ExtraspecialMinusTwo n).vec = 0 := rfl

@[simp, grind =] theorem one_z : (1 : ExtraspecialMinusTwo n).z = 0 := rfl

@[simp, grind =] theorem inv_vec (a : ExtraspecialMinusTwo n) : a⁻¹.vec = a.vec := rfl

@[simp, grind =] theorem inv_z (a : ExtraspecialMinusTwo n) :
    a⁻¹.z = a.z + minusTwoCocycle n a.vec a.vec := rfl

/-- Canonical central generator `⟨0, 1⟩` of `ExtraspecialMinusTwo n`. -/
def centralGen (n : ℕ) : ExtraspecialMinusTwo n := ⟨0, 1⟩

theorem centralGen_def (n : ℕ) : centralGen n = ⟨0, 1⟩ := rfl

@[simp, grind =] theorem centralGen_vec : (centralGen n).vec = 0 := rfl

@[simp, grind =] theorem centralGen_z : (centralGen n).z = 1 := rfl

/-- Standard $x$-generator `⟨Pi.single i (1, 0), 0⟩` of `ExtraspecialMinusTwo n`. -/
def xGen (i : Fin n) : ExtraspecialMinusTwo n := ⟨Pi.single i (1, 0), 0⟩

/-- Standard $y$-generator `⟨Pi.single i (0, 1), 0⟩` of `ExtraspecialMinusTwo n`. -/
def yGen (i : Fin n) : ExtraspecialMinusTwo n := ⟨Pi.single i (0, 1), 0⟩

theorem xGen_def (i : Fin n) : xGen i = ⟨Pi.single i (1, 0), 0⟩ := rfl

theorem yGen_def (i : Fin n) : yGen i = ⟨Pi.single i (0, 1), 0⟩ := rfl

@[simp, grind =] theorem xGen_vec (i : Fin n) : (xGen i).vec = Pi.single i (1, 0) := rfl

@[simp, grind =] theorem xGen_z (i : Fin n) : (xGen i).z = 0 := rfl

@[simp, grind =] theorem yGen_vec (i : Fin n) : (yGen i).vec = Pi.single i (0, 1) := rfl

@[simp, grind =] theorem yGen_z (i : Fin n) : (yGen i).z = 0 := rfl

@[simp, grind =] theorem commutatorElement_eq (a b : ExtraspecialMinusTwo n) :
    ⁅a, b⁆ = ⟨0, stdSympBilin 2 n a.vec b.vec⟩ := by
  rw [commutatorElement_def]; ext i
  · change (a.vec i).1 + (b.vec i).1 + (a.vec i).1 + (b.vec i).1 = 0
    rw [show (a.vec i).1 + (b.vec i).1 + (a.vec i).1 + (b.vec i).1 =
      ((a.vec i).1 + (a.vec i).1) + ((b.vec i).1 + (b.vec i).1) by ring,
      CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
  · change (a.vec i).2 + (b.vec i).2 + (a.vec i).2 + (b.vec i).2 = 0
    rw [show (a.vec i).2 + (b.vec i).2 + (a.vec i).2 + (b.vec i).2 =
      ((a.vec i).2 + (a.vec i).2) + ((b.vec i).2 + (b.vec i).2) by ring,
      CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
  · simp only [mul_z, mul_vec, inv_z, inv_vec, minusTwoCocycle_add_left]
    rw [← minusTwoCocycle_sub_swap]
    have h2 : ∀ x : ZMod 2, x + x = 0 := CharTwo.add_self_eq_zero
    have hneg : ∀ x : ZMod 2, -x = x := CharTwo.neg_eq
    calc a.z + b.z + minusTwoCocycle n a.vec b.vec + (a.z + minusTwoCocycle n a.vec a.vec) +
          (minusTwoCocycle n a.vec a.vec + minusTwoCocycle n b.vec a.vec) +
          (b.z + minusTwoCocycle n b.vec b.vec) +
          (minusTwoCocycle n a.vec b.vec + minusTwoCocycle n b.vec b.vec +
            minusTwoCocycle n a.vec b.vec)
        = (a.z + a.z) + (b.z + b.z) +
          (minusTwoCocycle n a.vec a.vec + minusTwoCocycle n a.vec a.vec) +
          (minusTwoCocycle n b.vec b.vec + minusTwoCocycle n b.vec b.vec) +
          (minusTwoCocycle n a.vec b.vec + minusTwoCocycle n a.vec b.vec) +
          (minusTwoCocycle n a.vec b.vec + minusTwoCocycle n b.vec a.vec) := by ring
      _ = minusTwoCocycle n a.vec b.vec - minusTwoCocycle n b.vec a.vec := by
          simp [h2, sub_eq_add_neg, hneg]

theorem commute_iff (a b : ExtraspecialMinusTwo n) :
    Commute a b ↔ stdSympBilin 2 n a.vec b.vec = 0 := by
  rw [Commute, SemiconjBy, ← commutatorElement_eq_one_iff_mul_comm, commutatorElement_eq,
    ExtraspecialMinusTwo.ext_iff]; simp

@[simp, grind =] theorem sq_eq (a : ExtraspecialMinusTwo n) :
    a ^ 2 = ⟨0, minusTwoCocycle n a.vec a.vec⟩ := by
  rw [sq]; ext i
  · exact CharTwo.add_self_eq_zero (a.vec i).1
  · exact CharTwo.add_self_eq_zero (a.vec i).2
  · simp [CharTwo.add_self_eq_zero]

theorem mem_center_iff (a : ExtraspecialMinusTwo n) :
    a ∈ Subgroup.center (ExtraspecialMinusTwo n) ↔ a.vec = 0 := by
  rw [Subgroup.mem_center_iff]
  exact ⟨fun h ↦ (nondegenerate_stdSympBilin 2 n).1 a.vec fun v ↦
    (commute_iff a ⟨v, 0⟩).mp (h ⟨v, 0⟩).symm, fun ha b ↦
    ((commute_iff b a).mpr (by rw [ha, map_zero])).eq⟩

@[simp] theorem centralGen_mem_center :
    centralGen n ∈ Subgroup.center (ExtraspecialMinusTwo n) := (mem_center_iff _).mpr rfl

theorem natCard_eq : Nat.card (ExtraspecialMinusTwo n) = 2 ^ (2 * n + 1) := by
  rw [Nat.card_congr (equivProd n), Nat.card_prod, Nat.card_fun, Nat.card_prod, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin, ← sq, ← pow_mul, ← pow_succ]

/-- Explicit forward map `ExtraspecialMinusTwo 1 → QuaternionGroup 2`. -/
def toQuaternionTwo (a : ExtraspecialMinusTwo 1) : QuaternionGroup 2 :=
  match (a.vec 0).1, (a.vec 0).2, a.z with
  | 0, 0, 0 => .a 0 | 0, 0, 1 => .a 2 | 1, 0, 0 => .a 1 | 1, 0, 1 => .a 3
  | 0, 1, 0 => .xa 0 | 0, 1, 1 => .xa 2 | 1, 1, 1 => .xa 3 | 1, 1, 0 => .xa 1

/-- Explicit inverse map `QuaternionGroup 2 → ExtraspecialMinusTwo 1`. -/
def ofQuaternionTwo : QuaternionGroup 2 → ExtraspecialMinusTwo 1
  | .a 0 => ⟨fun _ ↦ (0, 0), 0⟩ | .a 1 => ⟨fun _ ↦ (1, 0), 0⟩
  | .a 2 => ⟨fun _ ↦ (0, 0), 1⟩ | .a 3 => ⟨fun _ ↦ (1, 0), 1⟩
  | .xa 0 => ⟨fun _ ↦ (0, 1), 0⟩ | .xa 1 => ⟨fun _ ↦ (1, 1), 0⟩
  | .xa 2 => ⟨fun _ ↦ (0, 1), 1⟩ | .xa 3 => ⟨fun _ ↦ (1, 1), 1⟩

/-- Explicit isomorphism `ExtraspecialMinusTwo 1 ≃* QuaternionGroup 2`. -/
def mulEquivQuaternionGroupTwo : ExtraspecialMinusTwo 1 ≃* QuaternionGroup 2 where
  toFun := toQuaternionTwo
  invFun := ofQuaternionTwo
  left_inv a := by
    have ha : a = ⟨fun _ ↦ a.vec 0, a.z⟩ := by
      ext i <;> [rw [Fin.eq_zero i]; rw [Fin.eq_zero i]; rfl]
    rw [ha]; generalize a.vec 0 = u, a.z = az; revert u az; decide
  right_inv q := by revert q; decide
  map_mul' a b := by
    have ha : a = ⟨fun _ ↦ a.vec 0, a.z⟩ := by
      ext i <;> [rw [Fin.eq_zero i]; rw [Fin.eq_zero i]; rfl]
    have hb : b = ⟨fun _ ↦ b.vec 0, b.z⟩ := by
      ext i <;> [rw [Fin.eq_zero i]; rw [Fin.eq_zero i]; rfl]
    rw [ha, hb]; generalize a.vec 0 = u, a.z = az, b.vec 0 = v, b.z = bz
    revert u az v bz; decide

/-- Canonical center isomorphism between `ExtraspecialMinusTwo n` and `ExtraspecialPlus 2 1`. -/
def centerEquivPlusOne (n : ℕ) :
    ↥(Subgroup.center (ExtraspecialMinusTwo n)) ≃* ↥(Subgroup.center (ExtraspecialPlus 2 1)) where
  toFun z := ⟨⟨0, z.val.z⟩, (ExtraspecialPlus.mem_center_iff _).mpr rfl⟩
  invFun z := ⟨⟨0, z.val.z⟩, (mem_center_iff _).mpr rfl⟩
  left_inv z := Subtype.ext (ExtraspecialMinusTwo.ext
      ((mem_center_iff z.val).mp z.property).symm rfl)
  right_inv z := Subtype.ext
    (ExtraspecialPlus.ext ((ExtraspecialPlus.mem_center_iff z.val).mp z.property).symm rfl)
  map_mul' a b := Subtype.ext (ExtraspecialPlus.ext (by simp)
    (by simp [(mem_center_iff a.val).mp a.property, (mem_center_iff b.val).mp b.property]))

/-- Central-product decomposition for $n \ge 1$:
`ExtraspecialMinusTwo (n + 1) ≃* CentralProduct (ExtraspecialMinusTwo n) (ExtraspecialPlus 2 1)`. -/
noncomputable def mulEquivCentralProductSucc {n : ℕ} (hn : 1 ≤ n) :
    ExtraspecialMinusTwo (n + 1) ≃*
      Group.CentralProduct (le_refl (Subgroup.center (ExtraspecialMinusTwo n)))
        (le_refl (Subgroup.center (ExtraspecialPlus 2 1))) (centerEquivPlusOne n) := by
  let f : ExtraspecialMinusTwo n × ExtraspecialPlus 2 1 →* ExtraspecialMinusTwo (n + 1) :=
    { toFun := fun q ↦ ⟨Fin.snoc q.1.vec (q.2.vec 0), q.1.z + q.2.z⟩
      map_one' := by
        ext i <;> [refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp;
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp; simp]
      map_mul' := fun a b ↦ by
        ext i
        · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        · have h0 : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).castSucc := rfl
          have h1 : symplecticCocycle 2 1 a.2.vec b.2.vec = (a.2.vec 0).1 * (b.2.vec 0).2 := by
            simp [symplecticCocycle]
          simp only [Prod.fst_mul, Prod.snd_mul, mul_z, ExtraspecialPlus.mul_z, minusTwoCocycle,
            h1, Nat.succ_pos n, show 0 < n from hn, ↓reduceDIte, h0]
          simp only [symplecticCocycle, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
          ring }
  have hker : f.ker =
      Subgroup.centralProductDiag (le_refl _) (le_refl _) (centerEquivPlusOne n) := by
    ext ⟨a, b⟩
    simp only [MonoidHom.mem_ker, Subgroup.mem_centralProductDiag_iff, f, MonoidHom.coe_mk,
      OneHom.coe_mk]
    constructor
    · intro h
      have hvec : (Fin.snoc a.vec (b.vec 0) : Fin (n + 1) → ZMod 2 × ZMod 2) = 0 := by
        simpa using congrArg ExtraspecialMinusTwo.vec h
      have ha : a.vec = 0 := funext fun j ↦ by simpa using congrFun hvec j.castSucc
      have hb : b.vec = 0 := funext fun j ↦ by
        rw [Fin.eq_zero j]; simpa using congrFun hvec (Fin.last n)
      have hz : a.z + b.z = 0 := by simpa using congrArg ExtraspecialMinusTwo.z h
      refine ⟨⟨a, (mem_center_iff a).mpr ha⟩, Prod.ext rfl ?_⟩
      ext : 1 <;> [simp [centerEquivPlusOne, hb];
        simp [centerEquivPlusOne, show b.z = -a.z from eq_neg_of_add_eq_zero_right hz]]
    · rintro ⟨z, h⟩
      have ha : z.val = a := congrArg Prod.fst h
      have hb : (centerEquivPlusOne n z : ExtraspecialPlus 2 1)⁻¹ = b := congrArg Prod.snd h
      subst ha; subst hb; have hz0 : z.val.vec = 0 := (mem_center_iff z.val).mp z.property
      ext i
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [hz0, centerEquivPlusOne]
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [hz0, centerEquivPlusOne]
      · simp only [centerEquivPlusOne, MulEquiv.coe_mk, Equiv.coe_fn_mk, ExtraspecialPlus.inv_z,
          symplecticCocycle_zero_left, add_zero, one_z]
        exact add_neg_cancel _
  have hsurj : Function.Surjective f := fun g ↦
    ⟨(⟨Fin.init g.vec, g.z⟩, ⟨fun _ ↦ g.vec (Fin.last n), 0⟩), by
      ext i
      · change (Fin.snoc (Fin.init g.vec) (g.vec (Fin.last n)) i).1 = (g.vec i).1
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.init]
      · change (Fin.snoc (Fin.init g.vec) (g.vec (Fin.last n)) i).2 = (g.vec i).2
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.init]
      · change g.z + 0 = g.z; exact add_zero g.z⟩
  exact (QuotientGroup.quotientKerEquivOfSurjective f hsurj).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hker)

/-- For every $n \ge 1$, `ExtraspecialMinusTwo n` is an extraspecial $2$-group. -/
theorem isExtraspecialPGroup {n : ℕ} (hn : 1 ≤ n) :
    IsExtraspecialPGroup 2 (ExtraspecialMinusTwo n) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      exact (isExtraspecialPGroup_congr mulEquivQuaternionGroupTwo).mpr
        isExtraspecialPGroup_two_quaternionGroup_two
    | succ k =>
      have h1 : IsExtraspecialPGroup 2 (ExtraspecialPlus 2 1) :=
        ExtraspecialPlus.isExtraspecialPGroup (by omega)
      exact (isExtraspecialPGroup_congr (mulEquivCentralProductSucc (by omega : 1 ≤ k + 1))).mpr
        (Group.CentralProduct.isExtraspecialPGroup (ih (by omega)) h1 (centerEquivPlusOne (k + 1)))

/-- Canonical injective group homomorphism embedding `ExtraspecialPlus 2 m` into
`ExtraspecialMinusTwo (m + 1)` along coordinates `1, ..., m` (`Fin.cons 0`). -/
def shiftSucc (m : ℕ) : ExtraspecialPlus 2 m →* ExtraspecialMinusTwo (m + 1) where
  toFun g := ⟨Fin.cons 0 g.vec, g.z⟩
  map_one' := ExtraspecialMinusTwo.ext (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i) rfl
  map_mul' a b := by
    refine ExtraspecialMinusTwo.ext
      (funext fun i ↦ Fin.cases (by simp) (fun _ ↦ rfl) i) ?_
    simp only [mul_z, ExtraspecialPlus.mul_z, minusTwoCocycle, Nat.succ_pos m, ↓reduceDIte]
    have h0 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 := rfl
    rw [h0, Fin.cons_zero, Fin.cons_zero]
    simp [symplecticCocycle_def, Fin.sum_univ_succ]

@[simp, grind =] theorem shiftSucc_vec {m : ℕ} (g : ExtraspecialPlus 2 m) :
    (shiftSucc m g).vec = Fin.cons 0 g.vec := rfl

@[simp, grind =] theorem shiftSucc_z {m : ℕ} (g : ExtraspecialPlus 2 m) :
    (shiftSucc m g).z = g.z := rfl

@[simp] theorem shiftSucc_centralGen (m : ℕ) :
    shiftSucc m (ExtraspecialPlus.centralGen 2 m) = centralGen (m + 1) :=
  ExtraspecialMinusTwo.ext (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i) rfl

@[simp] theorem shiftSucc_xGen {m : ℕ} (k : Fin m) :
    shiftSucc m (ExtraspecialPlus.xGen 2 k) = xGen k.succ :=
  ExtraspecialMinusTwo.ext (funext fun i ↦ Fin.cases (by simp)
    (fun j ↦ by
      simp only [shiftSucc_vec, Fin.cons_succ, ExtraspecialPlus.xGen_vec, xGen_vec]
      by_cases hjk : j = k
      · subst hjk; simp
      · rw [pi_single_ne hjk, pi_single_ne fun h ↦ hjk (Fin.succ_injective m h)]) i) rfl

@[simp] theorem shiftSucc_yGen {m : ℕ} (k : Fin m) :
    shiftSucc m (ExtraspecialPlus.yGen 2 k) = yGen k.succ :=
  ExtraspecialMinusTwo.ext (funext fun i ↦ Fin.cases (by simp)
    (fun j ↦ by
      simp only [shiftSucc_vec, Fin.cons_succ, ExtraspecialPlus.yGen_vec, yGen_vec]
      by_cases hjk : j = k
      · subst hjk; simp
      · rw [pi_single_ne hjk, pi_single_ne fun h ↦ hjk (Fin.succ_injective m h)]) i) rfl

end ExtraspecialMinusTwo

/-! ### Almost extraspecial $2$-group $E_n^0 = E_n^+(2) \circ \mathbb{Z}/4\mathbb{Z}$ -/

/-- Canonical additive embedding $\mathbb{Z}/2\mathbb{Z} \hookrightarrow \mathbb{Z}/4\mathbb{Z}$. -/
def zmodTwoToFour : ZMod 2 →+ ZMod 4 where
  toFun c := 2 * (c.val : ZMod 4)
  map_zero' := rfl
  map_add' a b := by revert a b; decide

@[simp, grind =] theorem zmodTwoToFour_zero : zmodTwoToFour 0 = 0 := rfl

@[simp, grind =] theorem zmodTwoToFour_one : zmodTwoToFour 1 = 2 := rfl

theorem zmodTwoToFour_injective : Function.Injective zmodTwoToFour := by
  intro a b h; revert a b h; decide

@[simp] theorem two_mul_zmodTwoToFour (c : ZMod 2) : 2 * zmodTwoToFour c = 0 := by revert c; decide

/-- Explicit cocycle model for $E_n^0 = E_n^+(2) \circ \mathbb{Z}/4\mathbb{Z}$ of order
$2^{2n+2}$. -/
@[ext]
structure AlmostExtraspecialTwo (n : ℕ) where
  /-- The symplectic quotient coordinate in `Fin n → ZMod 2 × ZMod 2`. -/
  vec : Fin n → ZMod 2 × ZMod 2
  /-- The cyclic central coordinate in `ZMod 4`. -/
  z : ZMod 4
deriving DecidableEq

namespace AlmostExtraspecialTwo

variable {n : ℕ}

/-- Coordinate equivalence `AlmostExtraspecialTwo n ≃ (Fin n → ZMod 2 × ZMod 2) × ZMod 4`. -/
def equivProd (n : ℕ) : AlmostExtraspecialTwo n ≃ (Fin n → ZMod 2 × ZMod 2) × ZMod 4 where
  toFun g := (g.vec, g.z)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivProd_apply (g : AlmostExtraspecialTwo n) :
    equivProd n g = (g.vec, g.z) := rfl

@[simp, grind =] theorem equivProd_symm_apply (x : (Fin n → ZMod 2 × ZMod 2) × ZMod 4) :
    (equivProd n).symm x = ⟨x.1, x.2⟩ := rfl

instance : Fintype (AlmostExtraspecialTwo n) := Fintype.ofEquiv _ (equivProd n).symm

instance : Group (AlmostExtraspecialTwo n) where
  mul a b := ⟨a.vec + b.vec, a.z + b.z + zmodTwoToFour (symplecticCocycle 2 n a.vec b.vec)⟩
  one := ⟨0, 0⟩
  inv a := ⟨a.vec, -a.z + zmodTwoToFour (symplecticCocycle 2 n a.vec a.vec)⟩
  mul_assoc a b c := by
    ext : 1
    · exact add_assoc a.vec b.vec c.vec
    · change a.z + b.z + zmodTwoToFour (symplecticCocycle 2 n a.vec b.vec) + c.z +
          zmodTwoToFour (symplecticCocycle 2 n (a.vec + b.vec) c.vec) =
        a.z + (b.z + c.z + zmodTwoToFour (symplecticCocycle 2 n b.vec c.vec)) +
          zmodTwoToFour (symplecticCocycle 2 n a.vec (b.vec + c.vec))
      rw [symplecticCocycle_add_left, symplecticCocycle_add_right, map_add, map_add]; ring
  one_mul a := by
    ext : 1 <;> [exact zero_add a.vec;
      exact (by change 0 + a.z + zmodTwoToFour (symplecticCocycle 2 n 0 a.vec) = a.z; simp)]
  mul_one a := by
    ext : 1 <;> [exact add_zero a.vec;
      exact (by change a.z + 0 + zmodTwoToFour (symplecticCocycle 2 n a.vec 0) = a.z; simp)]
  inv_mul_cancel a := by
    ext i
    · exact CharTwo.add_self_eq_zero (a.vec i).1
    · exact CharTwo.add_self_eq_zero (a.vec i).2
    · change -a.z + zmodTwoToFour (symplecticCocycle 2 n a.vec a.vec) + a.z +
          zmodTwoToFour (symplecticCocycle 2 n a.vec a.vec) = 0
      rw [show -a.z + zmodTwoToFour (symplecticCocycle 2 n a.vec a.vec) + a.z +
        zmodTwoToFour (symplecticCocycle 2 n a.vec a.vec) =
        2 * zmodTwoToFour (symplecticCocycle 2 n a.vec a.vec) by ring, two_mul_zmodTwoToFour]

@[simp, grind =] theorem mul_vec (a b : AlmostExtraspecialTwo n) :
    (a * b).vec = a.vec + b.vec := rfl

@[simp, grind =] theorem mul_z (a b : AlmostExtraspecialTwo n) :
    (a * b).z = a.z + b.z + zmodTwoToFour (symplecticCocycle 2 n a.vec b.vec) := rfl

@[simp, grind =] theorem one_vec : (1 : AlmostExtraspecialTwo n).vec = 0 := rfl

@[simp, grind =] theorem one_z : (1 : AlmostExtraspecialTwo n).z = 0 := rfl

@[simp, grind =] theorem inv_vec (a : AlmostExtraspecialTwo n) : a⁻¹.vec = a.vec := rfl

@[simp, grind =] theorem inv_z (a : AlmostExtraspecialTwo n) :
    a⁻¹.z = -a.z + zmodTwoToFour (symplecticCocycle 2 n a.vec a.vec) := rfl

/-- Canonical central commutator generator `⟨0, 2⟩` of `AlmostExtraspecialTwo n`. -/
def centralGen (n : ℕ) : AlmostExtraspecialTwo n := ⟨0, 2⟩

theorem centralGen_def (n : ℕ) : centralGen n = ⟨0, 2⟩ := rfl

@[simp, grind =] theorem centralGen_vec : (centralGen n).vec = 0 := rfl

@[simp, grind =] theorem centralGen_z : (centralGen n).z = 2 := rfl

/-- Standard $x$-generator `⟨Pi.single i (1, 0), 0⟩` of `AlmostExtraspecialTwo n`. -/
def xGen (i : Fin n) : AlmostExtraspecialTwo n := ⟨Pi.single i (1, 0), 0⟩

/-- Standard $y$-generator `⟨Pi.single i (0, 1), 0⟩` of `AlmostExtraspecialTwo n`. -/
def yGen (i : Fin n) : AlmostExtraspecialTwo n := ⟨Pi.single i (0, 1), 0⟩

theorem xGen_def (i : Fin n) : xGen i = ⟨Pi.single i (1, 0), 0⟩ := rfl

theorem yGen_def (i : Fin n) : yGen i = ⟨Pi.single i (0, 1), 0⟩ := rfl

@[simp, grind =] theorem xGen_vec (i : Fin n) : (xGen i).vec = Pi.single i (1, 0) := rfl

@[simp, grind =] theorem xGen_z (i : Fin n) : (xGen i).z = 0 := rfl

@[simp, grind =] theorem yGen_vec (i : Fin n) : (yGen i).vec = Pi.single i (0, 1) := rfl

@[simp, grind =] theorem yGen_z (i : Fin n) : (yGen i).z = 0 := rfl

@[simp, grind =] theorem commutatorElement_eq (a b : AlmostExtraspecialTwo n) :
    ⁅a, b⁆ = ⟨0, zmodTwoToFour (stdSympBilin 2 n a.vec b.vec)⟩ := by
  rw [commutatorElement_def]; ext i
  · change (a.vec i).1 + (b.vec i).1 + (a.vec i).1 + (b.vec i).1 = 0
    rw [show (a.vec i).1 + (b.vec i).1 + (a.vec i).1 + (b.vec i).1 =
      ((a.vec i).1 + (a.vec i).1) + ((b.vec i).1 + (b.vec i).1) by ring,
      CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
  · change (a.vec i).2 + (b.vec i).2 + (a.vec i).2 + (b.vec i).2 = 0
    rw [show (a.vec i).2 + (b.vec i).2 + (a.vec i).2 + (b.vec i).2 =
      ((a.vec i).2 + (a.vec i).2) + ((b.vec i).2 + (b.vec i).2) by ring,
      CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
  · simp only [mul_z, mul_vec, inv_z, inv_vec, symplecticCocycle_add_left, map_add,
      stdSympBilin_def, map_sub]
    have hneg : ∀ c : ZMod 2, -zmodTwoToFour c = zmodTwoToFour c := fun c ↦ by revert c; decide
    calc a.z + b.z + zmodTwoToFour (symplecticCocycle 2 n a.vec b.vec) +
          (-a.z + zmodTwoToFour (symplecticCocycle 2 n a.vec a.vec)) +
          (zmodTwoToFour (symplecticCocycle 2 n a.vec a.vec) +
            zmodTwoToFour (symplecticCocycle 2 n b.vec a.vec)) +
          (-b.z + zmodTwoToFour (symplecticCocycle 2 n b.vec b.vec)) +
          (zmodTwoToFour (symplecticCocycle 2 n a.vec b.vec) +
            zmodTwoToFour (symplecticCocycle 2 n b.vec b.vec) +
            zmodTwoToFour (symplecticCocycle 2 n a.vec b.vec))
        = 2 * zmodTwoToFour (symplecticCocycle 2 n a.vec a.vec) +
          2 * zmodTwoToFour (symplecticCocycle 2 n b.vec b.vec) +
          2 * zmodTwoToFour (symplecticCocycle 2 n a.vec b.vec) +
          (zmodTwoToFour (symplecticCocycle 2 n a.vec b.vec) +
            zmodTwoToFour (symplecticCocycle 2 n b.vec a.vec)) := by ring
      _ = zmodTwoToFour (symplecticCocycle 2 n a.vec b.vec) -
          zmodTwoToFour (symplecticCocycle 2 n b.vec a.vec) := by
          simp only [two_mul_zmodTwoToFour, zero_add, sub_eq_add_neg, hneg]

theorem commute_iff (a b : AlmostExtraspecialTwo n) :
    Commute a b ↔ stdSympBilin 2 n a.vec b.vec = 0 := by
  rw [Commute, SemiconjBy, ← commutatorElement_eq_one_iff_mul_comm, commutatorElement_eq,
    AlmostExtraspecialTwo.ext_iff]; simp only [one_vec, one_z, true_and]
  exact ⟨fun h ↦ zmodTwoToFour_injective (h.trans zmodTwoToFour_zero.symm),
    fun h ↦ by rw [h, zmodTwoToFour_zero]⟩

@[simp, grind =] theorem sq_eq (a : AlmostExtraspecialTwo n) :
    a ^ 2 = ⟨0, 2 * a.z + zmodTwoToFour (symplecticCocycle 2 n a.vec a.vec)⟩ := by
  rw [sq]; ext i
  · exact CharTwo.add_self_eq_zero (a.vec i).1
  · exact CharTwo.add_self_eq_zero (a.vec i).2
  · simp only [mul_z]; ring

theorem mem_center_iff (a : AlmostExtraspecialTwo n) :
    a ∈ Subgroup.center (AlmostExtraspecialTwo n) ↔ a.vec = 0 := by
  rw [Subgroup.mem_center_iff]
  exact ⟨fun h ↦ (nondegenerate_stdSympBilin 2 n).1 a.vec fun v ↦
    (commute_iff a ⟨v, 0⟩).mp (h ⟨v, 0⟩).symm, fun ha b ↦
    ((commute_iff b a).mpr (by rw [ha, map_zero])).eq⟩

@[simp] theorem centralGen_mem_center :
    centralGen n ∈ Subgroup.center (AlmostExtraspecialTwo n) := (mem_center_iff _).mpr rfl

theorem natCard_eq : Nat.card (AlmostExtraspecialTwo n) = 2 ^ (2 * n + 2) := by
  rw [Nat.card_congr (equivProd n), Nat.card_prod, Nat.card_fun, Nat.card_prod, Nat.card_zmod,
    Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin, ← sq, ← pow_mul,
    show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]

theorem commutator_eq {n : ℕ} (hn : 1 ≤ n) :
    commutator (AlmostExtraspecialTwo n) = Subgroup.zpowers (centralGen n) := by
  refine le_antisymm ?_ ?_
  · rw [_root_.commutator_def, Subgroup.commutator_le]; intro a _ b _; rw [commutatorElement_eq]
    rcases zmod_two_eq_zero_or_one (stdSympBilin 2 n a.vec b.vec) with hc | hc
    · rw [hc, zmodTwoToFour_zero]; exact one_mem _
    · rw [hc, zmodTwoToFour_one]; exact Subgroup.mem_zpowers (centralGen n)
  · rw [Subgroup.zpowers_le]; let i0 : Fin n := ⟨0, hn⟩
    have hcomm : ⁅xGen i0, yGen i0⁆ = centralGen n := by
      rw [commutatorElement_eq]; ext : 1
      · rfl
      · change zmodTwoToFour (stdSympBilin 2 n (Pi.single i0 (1, 0)) (Pi.single i0 (0, 1))) = 2
        rw [stdSympBilin_single_snd]; simp
    rw [← hcomm, _root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem natCard_commutator {n : ℕ} (hn : 1 ≤ n) :
    Nat.card ↥(commutator (AlmostExtraspecialTwo n)) = 2 := by
  rw [commutator_eq hn, Nat.card_zpowers]
  refine orderOf_eq_prime ?_ (fun h ↦ by
    have hz : (2 : ZMod 4) = 0 := congrArg AlmostExtraspecialTwo.z h; revert hz; decide)
  rw [sq_eq]; ext : 1
  · rfl
  · simp only [centralGen_vec, centralGen_z, symplecticCocycle_zero_left, zmodTwoToFour_zero,
      add_zero, one_z]; decide

/-- Canonical inclusion `ExtraspecialPlus 2 n →* AlmostExtraspecialTwo n`. -/
def ofExtraspecialPlus (n : ℕ) : ExtraspecialPlus 2 n →* AlmostExtraspecialTwo n where
  toFun g := ⟨g.vec, zmodTwoToFour g.z⟩
  map_one' := rfl
  map_mul' a b := by ext : 1 <;> [rfl; simp [map_add]]

@[simp, grind =] theorem ofExtraspecialPlus_apply (g : ExtraspecialPlus 2 n) :
    ofExtraspecialPlus n g = ⟨g.vec, zmodTwoToFour g.z⟩ := rfl

theorem ofExtraspecialPlus_injective (n : ℕ) : Function.Injective (ofExtraspecialPlus n) :=
  fun _ _ h ↦ ExtraspecialPlus.ext (congrArg AlmostExtraspecialTwo.vec h)
    (zmodTwoToFour_injective (congrArg AlmostExtraspecialTwo.z h))

/-- Canonical isomorphism from the center of `ExtraspecialPlus 2 n` to
`⟨2⟩ ≤ Multiplicative (ZMod 4)`. -/
def centerEquivZModFour (n : ℕ) :
    ↥(Subgroup.center (ExtraspecialPlus 2 n)) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))) where
  toFun z := ⟨Multiplicative.ofAdd (zmodTwoToFour z.val.z), by
    rcases zmod_two_eq_zero_or_one z.val.z with h | h <;>
      [exact ⟨0, by simp [h]⟩; exact ⟨1, by simp [h]⟩]⟩
  invFun w := ⟨⟨0, if Multiplicative.toAdd w.val = 0 then 0 else 1⟩,
    (ExtraspecialPlus.mem_center_iff _).mpr rfl⟩
  left_inv z := by
    apply Subtype.ext; ext : 1
    · exact ((ExtraspecialPlus.mem_center_iff z.val).mp z.property).symm
    · rcases zmod_two_eq_zero_or_one z.val.z with h | h
      · simp [h]
      · simp only [h, zmodTwoToFour_one, toAdd_ofAdd]; decide
  right_inv w := by
    apply Subtype.ext; obtain ⟨k, hk⟩ := w.property
    have hw : Multiplicative.toAdd w.val = 0 ∨ Multiplicative.toAdd w.val = 2 := by
      rw [← hk, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul]
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left; push_cast
        calc ((m : ZMod 4) + (m : ZMod 4)) * 2 = (m : ZMod 4) * (2 + 2) := by ring
          _ = 0 := by simp [show (2 : ZMod 4) + 2 = 0 by decide]
      · right; push_cast
        calc (2 * (m : ZMod 4) + 1) * 2 = (m : ZMod 4) * (2 + 2) + 2 := by ring
          _ = 2 := by simp [show (2 : ZMod 4) + 2 = 0 by decide]
    apply Multiplicative.toAdd.injective
    rcases hw with hw | hw <;> [simp [hw]; exact (by simp only [hw, toAdd_ofAdd]; decide)]
  map_mul' a b := Subtype.ext (by
    simp [(ExtraspecialPlus.mem_center_iff a.val).mp a.property,
      (ExtraspecialPlus.mem_center_iff b.val).mp b.property, ← ofAdd_add])

/-- Central-product decomposition `AlmostExtraspecialTwo n ≃* ExtraspecialPlus 2 n * ZMod 4`. -/
noncomputable def mulEquivCentralProductZModFour (n : ℕ) :
    AlmostExtraspecialTwo n ≃*
      Group.CentralProduct (le_refl (Subgroup.center (ExtraspecialPlus 2 n)))
        (by rw [Subgroup.center_eq_top]; exact le_top) (centerEquivZModFour n) := by
  let f : ExtraspecialPlus 2 n × Multiplicative (ZMod 4) →* AlmostExtraspecialTwo n :=
    { toFun := fun q ↦ ⟨q.1.vec, zmodTwoToFour q.1.z + Multiplicative.toAdd q.2⟩
      map_one' := by ext : 1 <;> simp
      map_mul' := fun a b ↦ by
        ext : 1 <;> [rfl; exact (by simp only [Prod.fst_mul, Prod.snd_mul, ExtraspecialPlus.mul_z,
          mul_z, map_add, toAdd_mul]; ring)] }
  have hker : f.ker = Subgroup.centralProductDiag (le_refl _)
      (by rw [Subgroup.center_eq_top]; exact le_top) (centerEquivZModFour n) := by
    ext ⟨a, b⟩
    simp only [MonoidHom.mem_ker, Subgroup.mem_centralProductDiag_iff, f, MonoidHom.coe_mk,
      OneHom.coe_mk]
    constructor
    · intro h
      have ha : a.vec = 0 := congrArg AlmostExtraspecialTwo.vec h
      have hz : zmodTwoToFour a.z + Multiplicative.toAdd b = 0 := congrArg AlmostExtraspecialTwo.z h
      refine ⟨⟨a, (ExtraspecialPlus.mem_center_iff a).mpr ha⟩, Prod.ext rfl ?_⟩
      apply Multiplicative.toAdd.injective
      simp only [centerEquivZModFour, MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_inv, toAdd_ofAdd]
      have hneg : -zmodTwoToFour a.z = zmodTwoToFour a.z := by
        rcases zmod_two_eq_zero_or_one a.z with h' | h'
        · simp [h']
        · rw [h', zmodTwoToFour_one]; decide
      rw [eq_neg_of_add_eq_zero_right hz, hneg]
    · rintro ⟨z, h⟩
      have ha : z.val = a := congrArg Prod.fst h
      have hb : (centerEquivZModFour n z : Multiplicative (ZMod 4))⁻¹ = b := congrArg Prod.snd h
      subst ha; subst hb
      ext : 1 <;> [exact (ExtraspecialPlus.mem_center_iff z.val).mp z.property; simp
          [centerEquivZModFour]]
  have hsurj : Function.Surjective f := fun g ↦
    ⟨(⟨g.vec, 0⟩, Multiplicative.ofAdd g.z), by
      ext : 1 <;> [rfl; exact (by change zmodTwoToFour 0 + g.z = g.z; simp)]⟩
  exact (QuotientGroup.quotientKerEquivOfSurjective f hsurj).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hker)

theorem ofExtraspecialPlus_centralGen (n : ℕ) :
    ofExtraspecialPlus n (ExtraspecialPlus.centralGen 2 n) = centralGen n := rfl

theorem ofExtraspecialPlus_xGen {n : ℕ} (i : Fin n) :
    ofExtraspecialPlus n (ExtraspecialPlus.xGen 2 i) = xGen i := rfl

theorem ofExtraspecialPlus_yGen {n : ℕ} (i : Fin n) :
    ofExtraspecialPlus n (ExtraspecialPlus.yGen 2 i) = yGen i := rfl

/-- The almost extraspecial group `AlmostExtraspecialTwo 2` ($E_2^0$) has `32` elements satisfying
`g ^ 2 = 1`. -/
theorem natCard_twoTorsion_two :
    Nat.card { g : AlmostExtraspecialTwo 2 // g ^ 2 = 1 } = 32 := by
  let e : { g : AlmostExtraspecialTwo 2 // g ^ 2 = 1 } ≃
      { q : ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) × ZMod 4 //
        2 * q.2 + zmodTwoToFour (q.1.1.1 * q.1.1.2 + q.1.2.1 * q.1.2.2) = 0 } :=
    { toFun := fun ⟨g, hg⟩ ↦ ⟨((g.vec 0, g.vec 1), g.z), by
        have hz : 2 * g.z + zmodTwoToFour (symplecticCocycle 2 2 g.vec g.vec) = 0 := by
          simpa [sq_eq] using congrArg AlmostExtraspecialTwo.z hg
        simpa [symplecticCocycle_def, Fin.sum_univ_two] using hz⟩
      invFun := fun ⟨q, hq⟩ ↦ ⟨⟨![q.1.1, q.1.2], q.2⟩, by
        rw [sq_eq]; refine AlmostExtraspecialTwo.ext rfl ?_
        simpa [symplecticCocycle_def, Fin.sum_univ_two] using hq⟩
      left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (AlmostExtraspecialTwo.ext
        (funext fun i ↦ by fin_cases i <;> rfl) rfl)
      right_inv := fun ⟨q, _⟩ ↦ Subtype.ext (Prod.ext (Prod.ext rfl rfl) rfl) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

/-- `AlmostExtraspecialTwo 2` and `ExtraspecialPlus 2 2` have different numbers of $2$-torsion
elements (`32 ≠ 20`), so $N(\mathbb{Z}_2, E_2^0) \not\cong N(\mathbb{Z}_2, E_2^+)$. -/
theorem natCard_twoTorsion_two_ne_extraspecialPlus :
    Nat.card { g : AlmostExtraspecialTwo 2 // g ^ 2 = 1 } ≠
      Nat.card { g : ExtraspecialPlus 2 2 // g ^ 2 = 1 } := by
  rw [natCard_twoTorsion_two, ExtraspecialPlus.natCard_twoTorsion_two]; decide

end AlmostExtraspecialTwo

/-! ### Twisted diagonal subgroup $\widehat{G} = \langle (g, g^{-1}) \mid g \in G \rangle$ -/

section TwistedDiagonal

/-- The twisted diagonal subgroup $\widehat{G} = \langle (g, g^{-1}) \mid g \in G \rangle \le
G \times G$. -/
def twistedDiagSubgroup (G : Type*) [Group G] : Subgroup (G × G) :=
  Subgroup.closure {p : G × G | ∃ g : G, p = (g, g⁻¹)}

theorem twistedDiagSubgroup_def (G : Type*) [Group G] :
    twistedDiagSubgroup G = Subgroup.closure {p : G × G | ∃ g : G, p = (g, g⁻¹)} := rfl

section TwistedDiagonalAPI

variable {G : Type*} [Group G]

theorem mk_inv_mem_twistedDiagSubgroup (g : G) :
    (g, g⁻¹) ∈ twistedDiagSubgroup G := Subgroup.subset_closure ⟨g, rfl⟩

@[simp, grind =] theorem mem_twistedDiagSubgroup_iff {x : G × G} :
    x ∈ twistedDiagSubgroup G ↔ x.1 * x.2 ∈ commutator G := by
  let H : Subgroup (G × G) :=
    { carrier := {p : G × G | p.1 * p.2 ∈ commutator G}
      one_mem' := by simp
      mul_mem' := fun {p q} hp hq ↦ by
        change (p.1 * q.1) * (p.2 * q.2) ∈ commutator G
        have h1 : (p.1 * q.1) * (p.2 * q.2) = (p.1 * p.2) * ⁅p.2⁻¹, q.1⁆ * (q.1 * q.2) := by
          rw [commutatorElement_def]; group
        rw [h1]; refine mul_mem (mul_mem hp ?_) hq
        rw [_root_.commutator_def]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      inv_mem' := fun {p} hp ↦ by
        change p.1⁻¹ * p.2⁻¹ ∈ commutator G
        have h1 : p.1⁻¹ * p.2⁻¹ = p.1⁻¹ * (p.1 * p.2)⁻¹ * p.1 := by group
        rw [h1]; exact Subgroup.Normal.conj_mem' inferInstance _ (inv_mem hp) p.1 }
  constructor
  · intro hx
    exact ((Subgroup.closure_le H).2 (by rintro p ⟨g, rfl⟩; change g * g⁻¹ ∈ commutator G; simp)) hx
  · intro hx
    have hcomm : ∀ c ∈ commutator G, ((1 : G), c) ∈ twistedDiagSubgroup G := by
      have hle : commutator G ≤ (twistedDiagSubgroup G).comap (MonoidHom.inr G G) := by
        rw [_root_.commutator_def, Subgroup.commutator_le]; intro g _ h _
        change ((1 : G), ⁅g, h⁆) ∈ twistedDiagSubgroup G
        have heq : ((1 : G), ⁅g, h⁆) =
            (g⁻¹, g) * (h⁻¹, h) * (g⁻¹ * h⁻¹, (g⁻¹ * h⁻¹)⁻¹)⁻¹ := by
          ext <;> simp [commutatorElement_def, mul_assoc]
        rw [heq]
        refine mul_mem (mul_mem ?_ ?_) (inv_mem (mk_inv_mem_twistedDiagSubgroup (g⁻¹ * h⁻¹)))
        · simpa using mk_inv_mem_twistedDiagSubgroup g⁻¹
        · simpa using mk_inv_mem_twistedDiagSubgroup h⁻¹
      exact fun c hc ↦ hle hc
    rw [show x = (x.1, x.1⁻¹) * ((1 : G), x.1 * x.2) by ext <;> simp]
    exact mul_mem (mk_inv_mem_twistedDiagSubgroup x.1) (hcomm _ hx)

end TwistedDiagonalAPI

theorem natCard_twistedDiagSubgroup (G : Type*) [Group G] :
    Nat.card ↥(twistedDiagSubgroup G) = Nat.card G * Nat.card ↥(commutator G) := by
  let e : ↥(twistedDiagSubgroup G) ≃ G × ↥(commutator G) :=
    { toFun := fun x ↦ (x.val.1, ⟨x.val.1 * x.val.2, mem_twistedDiagSubgroup_iff.mp x.property⟩)
      invFun := fun q ↦ ⟨(q.1, q.1⁻¹ * q.2.val), mem_twistedDiagSubgroup_iff.mpr
          (by simp [q.2.property])⟩
      left_inv := fun x ↦ by apply Subtype.ext; ext <;> simp
      right_inv := fun q ↦ by ext <;> simp }
  rw [Nat.card_congr e, Nat.card_prod]

theorem natCard_twistedDiagSubgroup_extraspecialPlus {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) :
    Nat.card ↥(twistedDiagSubgroup (ExtraspecialPlus p n)) = p ^ (2 * n + 2) := by
  have hE := isExtraspecialPGroup_iff.mp (ExtraspecialPlus.isExtraspecialPGroup (p := p) hn)
  rw [natCard_twistedDiagSubgroup, ExtraspecialPlus.natCard_eq, hE.2.2.1, hE.2.2.2, ← pow_succ]

theorem natCard_twistedDiagSubgroup_almostExtraspecialTwo {n : ℕ} (hn : 1 ≤ n) :
    Nat.card ↥(twistedDiagSubgroup (AlmostExtraspecialTwo n)) = 2 ^ (2 * n + 3) := by
  rw [natCard_twistedDiagSubgroup, AlmostExtraspecialTwo.natCard_eq,
    AlmostExtraspecialTwo.natCard_commutator hn, ← pow_succ]

theorem natCard_twistedDiagSubgroup_almostExtraspecialTwo_two :
    Nat.card ↥(twistedDiagSubgroup (AlmostExtraspecialTwo 2)) = 128 := by
  rw [natCard_twistedDiagSubgroup_almostExtraspecialTwo (by omega)]; decide

theorem commutator_twistedDiagSubgroup_le_diag {G : Type*} [Group G]
    (hc : commutator G ≤ Subgroup.center G) :
    commutator ↥(twistedDiagSubgroup G) ≤
      (Subgroup.closure {p : G × G | ∃ c ∈ commutator G, p = (c, c)}).comap
        (twistedDiagSubgroup G).subtype := by
  rw [_root_.commutator_def, Subgroup.commutator_le]
  rintro ⟨⟨a₁, b₁⟩, h₁⟩ _ ⟨⟨a₂, b₂⟩, h₂⟩ _
  change (⁅a₁, a₂⁆, ⁅b₁, b₂⁆) ∈ Subgroup.closure _
  have hc₁ : a₁ * b₁ ∈ Subgroup.center G := hc (mem_twistedDiagSubgroup_iff.mp h₁)
  have hc₂ : a₂ * b₂ ∈ Subgroup.center G := hc (mem_twistedDiagSubgroup_iff.mp h₂)
  have hb₁ : b₁ = a₁⁻¹ * (a₁ * b₁) := by group
  have hb₂ : b₂ = a₂⁻¹ * (a₂ * b₂) := by group
  have hcomm_b : ⁅b₁, b₂⁆ = ⁅a₁, a₂⁆ := by
    have hz1 : ⁅a₁⁻¹, a₂ * b₂⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hc₂ a₁⁻¹)
    have hz2 : ⁅a₁ * b₁, b₂⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hc₁ b₂).symm
    have hinv_l : ⁅a₁⁻¹, a₂⁻¹⁆ = ⁅a₁, a₂⁻¹⁆⁻¹ := by
      have h0 : ⁅a₁⁻¹ * a₁, a₂⁻¹⁆ = 1 := by simp
      rw [commutatorElement_mul_left_of_commutator_le_center hc] at h0
      exact eq_inv_of_mul_eq_one_left h0
    have hinv_r : ⁅a₁, a₂⁻¹⁆ = ⁅a₁, a₂⁆⁻¹ := by
      have h0 : ⁅a₁, a₂⁻¹ * a₂⁆ = 1 := by simp
      rw [commutatorElement_mul_right_of_commutator_le_center hc] at h0
      exact eq_inv_of_mul_eq_one_left h0
    calc ⁅b₁, b₂⁆ = ⁅a₁⁻¹ * (a₁ * b₁), b₂⁆ := by rw [← hb₁]
      _ = ⁅a₁⁻¹, b₂⁆ * ⁅a₁ * b₁, b₂⁆ :=
          commutatorElement_mul_left_of_commutator_le_center hc _ _ _
      _ = ⁅a₁⁻¹, a₂⁻¹ * (a₂ * b₂)⁆ := by rw [hz2, mul_one, ← hb₂]
      _ = ⁅a₁⁻¹, a₂⁻¹⁆ * ⁅a₁⁻¹, a₂ * b₂⁆ :=
          commutatorElement_mul_right_of_commutator_le_center hc _ _ _
      _ = ⁅a₁, a₂⁆ := by rw [hz1, mul_one, hinv_l, hinv_r, inv_inv]
  rw [hcomm_b]
  refine Subgroup.subset_closure ⟨⁅a₁, a₂⁆, ?_, rfl⟩
  rw [_root_.commutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

namespace ExtraspecialPlus

/-- Central subgroup $\langle (1, z) \rangle \le \widehat{E}_n^+(p)$, equal to the kernel of the
first projection $\widehat{E}_n^+(p) \to E_n^+(p)$. -/
def centralDiagSubgroup (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    Subgroup ↥(twistedDiagSubgroup (ExtraspecialPlus p n)) :=
  Subgroup.zpowers ⟨(1, centralGen p n), by
    have hE := isExtraspecialPGroup_iff.mp (isExtraspecialPGroup (p := p) hn)
    exact mem_twistedDiagSubgroup_iff.mpr (by rw [one_mul, hE.2.2.1]; exact centralGen_mem_center)⟩

instance normal_centralDiagSubgroup (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    (centralDiagSubgroup p n hn).Normal := by
  constructor; intro x hx y
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  let gen : ↥(twistedDiagSubgroup (ExtraspecialPlus p n)) := ⟨(1, centralGen p n), by
    have hE := isExtraspecialPGroup_iff.mp (isExtraspecialPGroup (p := p) hn)
    exact mem_twistedDiagSubgroup_iff.mpr (by rw [one_mul, hE.2.2.1]; exact centralGen_mem_center)⟩
  have hcomm : Commute y gen := Subtype.ext <| Prod.ext (Commute.one_right y.val.1)
    (Subgroup.mem_center_iff.mp centralGen_mem_center y.val.2)
  change y * gen ^ k * y⁻¹ ∈ Subgroup.zpowers gen
  rw [(hcomm.zpow_right k).eq, mul_inv_cancel_right]
  exact Subgroup.zpow_mem_zpowers gen k

/-- For any prime $p$ and $n \ge 1$, the quotient of `twistedDiagSubgroup (ExtraspecialPlus p n)` by
`centralDiagSubgroup p n hn` is canonically isomorphic to `ExtraspecialPlus p n` via the first
projection. -/
noncomputable def twistedDiagQuotientCentralMulEquiv {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) :
    (↥(twistedDiagSubgroup (ExtraspecialPlus p n)) ⧸ centralDiagSubgroup p n hn) ≃*
      ExtraspecialPlus p n := by
  have hE := isExtraspecialPGroup_iff.mp (isExtraspecialPGroup (p := p) hn)
  let φ : ↥(twistedDiagSubgroup (ExtraspecialPlus p n)) →* ExtraspecialPlus p n :=
    (MonoidHom.fst _ _).comp (twistedDiagSubgroup _).subtype
  have hsurj : Function.Surjective φ := fun g ↦
    ⟨⟨(g, g⁻¹), mk_inv_mem_twistedDiagSubgroup g⟩, rfl⟩
  let gen : ↥(twistedDiagSubgroup (ExtraspecialPlus p n)) := ⟨(1, centralGen p n), by
    exact mem_twistedDiagSubgroup_iff.mpr (by rw [one_mul, hE.2.2.1]; exact centralGen_mem_center)⟩
  have hker : φ.ker = centralDiagSubgroup p n hn := by
    ext x; simp only [MonoidHom.mem_ker, φ, MonoidHom.coe_comp, Subgroup.coe_subtype,
      Function.comp_apply, MonoidHom.coe_fst]
    constructor
    · intro hx1
      have hx2_mem : x.val.2 ∈ Subgroup.center (ExtraspecialPlus p n) := by
        have hm := mem_twistedDiagSubgroup_iff.mp x.property; rwa [hx1, one_mul, hE.2.2.1] at hm
      have hv2 : x.val.2.vec = 0 := (mem_center_iff _).mp hx2_mem
      refine Subgroup.mem_zpowers_iff.mpr ⟨(x.val.2.z.val : ℤ), Subtype.ext ?_⟩
      change (gen ^ (x.val.2.z.val : ℤ)).val = x.val
      rw [zpow_natCast, Subgroup.coe_pow]
      change ((1 : ExtraspecialPlus p n) ^ x.val.2.z.val, (centralGen p n) ^ x.val.2.z.val) = x.val
      rw [one_pow, pow_eq]
      exact Prod.ext hx1.symm (ExtraspecialPlus.ext (by simp [centralGen_vec, hv2])
        (by simp [centralGen_vec]))
    · intro hx
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      change (gen ^ k).val.1 = 1
      have : ∀ m : ℤ, (gen ^ m).val.1 = 1 := fun m ↦ by cases m <;> simp [gen]
      exact this k
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)

end ExtraspecialPlus

end TwistedDiagonal

end
