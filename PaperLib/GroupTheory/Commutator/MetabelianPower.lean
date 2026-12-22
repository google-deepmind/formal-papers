/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Solvable.DerivedLength

import Mathlib.Algebra.Group.Hom.End

/-!
# Metabelian Power-Commutator Expansion

This module develops the right-action element commutator `Group.rightComm`, the bi-indexed
left-normed right iterated commutator `Group.rightIteratedComm`, and Xu's exact binomial
power-commutator expansion in metabelian groups:
$$(a b^{-1})^n = a^n \Biggl(\prod_{\substack{i \ge 1,\; j \ge 1 \\ i + j \le n}}
  [i a, j b]^{\binom{n}{i + j}}\Biggr) b^{-n},$$
where $[x, y] := x^{-1} y^{-1} x y$ and $[i a, j b] = [a, b, \underbrace{a, \dots, a}_{i - 1},
\underbrace{b, \dots, b}_{j - 1}]$.

## Main definitions

* `Group.rightComm`: the right-action element commutator `a⁻¹ * b⁻¹ * a * b`.
* `Group.rightIteratedComm`: the bi-indexed left-normed right iterated commutator `[i a, j b]`.
* `Group.metabelianCommProd`: the metabelian binomial commutator product
  `∏_{1 ≤ i, j ≤ n, i + j ≤ n} [i a, j b] ^ n.choose (i + j)`.

## Main results

* `Group.IsMetabelian.mul_inv_pow_eq`, `Group.IsMetabelian.mul_pow_eq`: the metabelian
  power-commutator expansion for `(a * b⁻¹) ^ n` and `(a * b) ^ n`.
* `Group.IsMetabelian.mul_inv_sq_eq`, `Group.IsMetabelian.mul_inv_cube_eq`: quadratic and cubic
  specializations.
* `DihedralGroup.rightComm_sr_zero_r_one_four`, `DihedralGroup.mul_inv_sq_sr_zero_r_one_four`,
  `DihedralGroup.mul_inv_cube_sr_zero_r_one_three`: nontrivial metabelian witnesses on
  `DihedralGroup 4` and `DihedralGroup 3`.
* `Equiv.Perm.not_mul_inv_cube_eq_fin_four`, `Equiv.Perm.exists_not_mul_inv_cube_eq_fin_four`:
  sharpness counterexample showing metabelianity cannot be dropped for `n ≥ 3` (in `S₄`).

## References

* P. Hall, *A Contribution to the Theory of Groups of Prime-Power Order*,
  Proc. London Math. Soc. (2) **36** (1934), 29–95. `doi:10.1112/plms/s2-36.1.29`
* B. Huppert, *Endliche Gruppen I*, Springer, 1967. `doi:10.1007/978-3-642-64981-3`
* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Springer, 1996.
  `doi:10.1007/978-1-4419-8594-1`
* M. Y. Xu, *A theorem on metabelian $p$-groups and some consequences*,
  Chinese Ann. Math. Ser. B **5** (1984), 1–6.
* Lifang Wang, Lijian An, *Finite groups which have maximal covers*, arXiv:2103.10598 (2021)
  (source licensed under CC BY 4.0).

## Tags

metabelian group, commutator, power-commutator formula, Hall-Petrescu
-/

public section

open scoped commutatorElement BigOperators

/-! ### 1. Right-Action Element Commutator -/

namespace Group

section RightComm

variable {G : Type*} [Group G]

/-- The right-action element commutator of `a` and `b` in a group `G`, defined by
`a⁻¹ * b⁻¹ * a * b`. -/
@[expose] def rightComm (a b : G) : G :=
  a⁻¹ * b⁻¹ * a * b

/-- Definitional unfolding of `Group.rightComm`. -/
theorem rightComm_def (a b : G) : rightComm a b = a⁻¹ * b⁻¹ * a * b := rfl

/-- Relation between `Group.rightComm` and Mathlib's left-action commutator `⁅a⁻¹, b⁻¹⁆`. -/
theorem rightComm_eq_commutatorElement_inv (a b : G) : rightComm a b = ⁅a⁻¹, b⁻¹⁆ := by
  rw [rightComm_def, commutatorElement_def, inv_inv, inv_inv]

/-- Right-commutation identity `a * b = b * a * Group.rightComm a b`. -/
theorem mul_eq_mul_rightComm (a b : G) : a * b = b * a * rightComm a b := by
  rw [rightComm_def]; group

/-- Every right-action element commutator lies in `_root_.commutator G`. -/
theorem rightComm_mem_commutator (a b : G) : rightComm a b ∈ _root_.commutator G := by
  rw [rightComm_eq_commutatorElement_inv, _root_.commutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

@[simp, grind =]
theorem rightComm_self (a : G) : rightComm a a = 1 := by
  rw [rightComm_def]; group

@[simp, grind =]
theorem rightComm_one_left (b : G) : rightComm (1 : G) b = 1 := by
  rw [rightComm_def]; group

@[simp, grind =]
theorem rightComm_one_right (a : G) : rightComm a (1 : G) = 1 := by
  rw [rightComm_def]; group

@[simp, grind =]
theorem rightComm_inv (a b : G) : (rightComm a b)⁻¹ = rightComm b a := by
  rw [rightComm_def, rightComm_def]; group

/-- `Group.rightComm a b = 1` if and only if `a` and `b` commute (`a * b = b * a`). -/
theorem rightComm_eq_one_iff_mul_comm (a b : G) : rightComm a b = 1 ↔ a * b = b * a := by
  rw [rightComm_eq_commutatorElement_inv, commutatorElement_eq_one_iff_mul_comm]
  constructor
  · intro h
    calc a * b = (a⁻¹)⁻¹ * (b⁻¹)⁻¹ := by simp
      _ = (b⁻¹ * a⁻¹)⁻¹ := by rw [mul_inv_rev]
      _ = (a⁻¹ * b⁻¹)⁻¹ := by rw [h]
      _ = b * a := by simp
  · intro h
    calc a⁻¹ * b⁻¹ = (b * a)⁻¹ := by rw [mul_inv_rev]
      _ = (a * b)⁻¹ := by rw [h]
      _ = b⁻¹ * a⁻¹ := by rw [mul_inv_rev]

/-- `Group.rightComm a b = 1` if and only if `Commute a b`. -/
theorem rightComm_eq_one_iff_commute (a b : G) : rightComm a b = 1 ↔ Commute a b :=
  rightComm_eq_one_iff_mul_comm a b

end RightComm

end Group

namespace MonoidHom

/-- Group homomorphisms preserve `Group.rightComm`. -/
@[simp, grind =]
theorem map_rightComm {G H F : Type*} [Group G] [Group H] [FunLike F G H]
    [MonoidHomClass F G H] (f : F) (a b : G) :
    f (Group.rightComm a b) = Group.rightComm (f a) (f b) := by
  simp only [Group.rightComm_def, map_mul, map_inv]

end MonoidHom

/-! ### 2. Bi-Indexed Left-Normed Right Iterated Commutators -/

namespace Group

section RightIteratedComm

variable {G : Type*} [Group G]

/-- Bi-indexed left-normed right iterated commutator `[i a, j b]` in a group `G`, representing
`[a, b, a, ..., a, b, ..., b]` with `i` entries `a` (starting with `a, b`) followed by `j - 1`
entries `b`, and returning `1` whenever `i = 0` or `j = 0`. -/
@[expose] def rightIteratedComm (a b : G) : ℕ → ℕ → G
  | 0, _ => 1
  | _, 0 => 1
  | 1, 1 => rightComm a b
  | i + 2, 1 => rightComm (rightIteratedComm a b (i + 1) 1) a
  | i + 1, j + 2 => rightComm (rightIteratedComm a b (i + 1) (j + 1)) b

@[simp, grind =]
theorem rightIteratedComm_zero_left (a b : G) (j : ℕ) : rightIteratedComm a b 0 j = 1 := by
  rw [rightIteratedComm]

@[simp, grind =]
theorem rightIteratedComm_zero_right (a b : G) (i : ℕ) : rightIteratedComm a b i 0 = 1 := by
  cases i <;> simp [rightIteratedComm]

@[simp, grind =]
theorem rightIteratedComm_one_one (a b : G) : rightIteratedComm a b 1 1 = rightComm a b := by
  rw [rightIteratedComm]

@[simp, grind =]
theorem rightIteratedComm_succ_one (a b : G) (i : ℕ) :
    rightIteratedComm a b (i + 2) 1 = rightComm (rightIteratedComm a b (i + 1) 1) a := by
  rw [rightIteratedComm]

@[simp, grind =]
theorem rightIteratedComm_succ_right (a b : G) (i j : ℕ) :
    rightIteratedComm a b (i + 1) (j + 2) =
      rightComm (rightIteratedComm a b (i + 1) (j + 1)) b := by
  rw [rightIteratedComm]

/-- Every bi-indexed right iterated commutator lies in `_root_.commutator G`. -/
theorem rightIteratedComm_mem_commutator (a b : G) :
    ∀ i j : ℕ, rightIteratedComm a b i j ∈ _root_.commutator G
  | 0, _ => by rw [rightIteratedComm_zero_left]; exact (_root_.commutator G).one_mem
  | _ + 1, 0 => by rw [rightIteratedComm_zero_right]; exact (_root_.commutator G).one_mem
  | 1, 1 => by rw [rightIteratedComm_one_one]; exact rightComm_mem_commutator a b
  | i + 2, 1 => by
    rw [rightIteratedComm_succ_one]; exact rightComm_mem_commutator _ a
  | i + 1, j + 2 => by
    rw [rightIteratedComm_succ_right]; exact rightComm_mem_commutator _ b

end RightIteratedComm

end Group

namespace MonoidHom

/-- Group homomorphisms preserve `Group.rightIteratedComm`. -/
@[simp, grind =]
theorem map_rightIteratedComm {G H F : Type*} [Group G] [Group H] [FunLike F G H]
    [MonoidHomClass F G H] (f : F) (a b : G) :
    ∀ i j : ℕ, f (Group.rightIteratedComm a b i j) = Group.rightIteratedComm (f a) (f b) i j
  | 0, _ => by rw [Group.rightIteratedComm_zero_left, map_one, Group.rightIteratedComm_zero_left]
  | _ + 1, 0 => by
    rw [Group.rightIteratedComm_zero_right, map_one, Group.rightIteratedComm_zero_right]
  | 1, 1 => by
    rw [Group.rightIteratedComm_one_one, map_rightComm, Group.rightIteratedComm_one_one]
  | i + 2, 1 => by
    rw [Group.rightIteratedComm_succ_one, map_rightComm, map_rightIteratedComm f a b (i + 1) 1,
      Group.rightIteratedComm_succ_one]
  | i + 1, j + 2 => by
    rw [Group.rightIteratedComm_succ_right, map_rightComm,
      map_rightIteratedComm f a b (i + 1) (j + 1), Group.rightIteratedComm_succ_right]

end MonoidHom

/-! ### 3. Metabelian Commutator Product and Xu's Power-Commutator Formula -/

namespace Group

section MetabelianCommProd

open scoped IsMulCommutative

variable {G : Type*} [Group G]

/-- Pairwise commutation of the factors `rightIteratedComm a b p.1 p.2 ^ n.choose (p.1 + p.2)`
in a metabelian group `G`. -/
theorem rightIteratedComm_pow_pairwise_commute (hG : IsMetabelian G) (a b : G) (n : ℕ) :
    (((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p ↦ p.1 + p.2 ≤ n :
        Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).Pairwise
      (Function.onFun Commute
        fun p ↦ rightIteratedComm a b p.1 p.2 ^ n.choose (p.1 + p.2)) :=
  fun p _ q _ _ ↦ by
    have : IsMulCommutative (_root_.commutator G) := hG.isMulCommutative_commutator
    exact Commute.pow_pow
      (Subtype.ext_iff.mp (mul_comm'
        (⟨rightIteratedComm a b p.1 p.2,
          rightIteratedComm_mem_commutator a b p.1 p.2⟩ : _root_.commutator G)
        ⟨rightIteratedComm a b q.1 q.2,
          rightIteratedComm_mem_commutator a b q.1 q.2⟩))
      _ _

/-- The metabelian commutator product
`∏_{i ≥ 1, j ≥ 1, i + j ≤ n} [i a, j b] ^ (n.choose (i + j))`.
Because `IsMetabelian G` makes `_root_.commutator G` abelian, all factors commute pairwise. -/
@[expose] def metabelianCommProd (hG : IsMetabelian G) (a b : G) (n : ℕ) : G :=
  Finset.noncommProd
    ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p ↦ p.1 + p.2 ≤ n)
    (fun p ↦ rightIteratedComm a b p.1 p.2 ^ n.choose (p.1 + p.2))
    (rightIteratedComm_pow_pairwise_commute hG a b n)

/-- Definitional unfolding of `Group.metabelianCommProd`. -/
theorem metabelianCommProd_def (hG : IsMetabelian G) (a b : G) (n : ℕ) :
    metabelianCommProd hG a b n =
      Finset.noncommProd
        ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p ↦ p.1 + p.2 ≤ n)
        (fun p ↦ rightIteratedComm a b p.1 p.2 ^ n.choose (p.1 + p.2))
        (rightIteratedComm_pow_pairwise_commute hG a b n) := rfl

/-- `Group.metabelianCommProd` lies in `_root_.commutator G`. -/
theorem metabelianCommProd_mem_commutator (hG : IsMetabelian G) (a b : G) (n : ℕ) :
    metabelianCommProd hG a b n ∈ _root_.commutator G :=
  Finset.noncommProd_induction _ _ _ _ (fun _ _ ↦ (_root_.commutator G).mul_mem)
    (_root_.commutator G).one_mem fun p _ ↦
      (_root_.commutator G).pow_mem (rightIteratedComm_mem_commutator a b p.1 p.2) _

/-- Expresses `Group.metabelianCommProd` as the coercion of a commutative `Finset.prod` inside
`_root_.commutator G`. -/
theorem metabelianCommProd_eq_subtype_prod (hG : IsMetabelian G) (a b : G) (n : ℕ) :
    metabelianCommProd hG a b n =
      ((∏ p ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p ↦ p.1 + p.2 ≤ n,
          (⟨rightIteratedComm a b p.1 p.2,
            rightIteratedComm_mem_commutator a b p.1 p.2⟩ : _root_.commutator G) ^
              n.choose (p.1 + p.2) : _root_.commutator G) : G) := by
  have : IsMulCommutative (_root_.commutator G) := hG.isMulCommutative_commutator
  have hcomm :
      (((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p ↦ p.1 + p.2 ≤ n :
          Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).Pairwise
        (Function.onFun Commute fun p ↦
          (⟨rightIteratedComm a b p.1 p.2,
            rightIteratedComm_mem_commutator a b p.1 p.2⟩ : _root_.commutator G) ^
              n.choose (p.1 + p.2)) :=
    fun _ _ _ _ _ ↦ Commute.all _ _
  have hprod :
      Finset.noncommProd
          ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p ↦ p.1 + p.2 ≤ n)
          (fun p ↦
            (⟨rightIteratedComm a b p.1 p.2,
              rightIteratedComm_mem_commutator a b p.1 p.2⟩ : _root_.commutator G) ^
                n.choose (p.1 + p.2))
          hcomm =
        ∏ p ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p ↦ p.1 + p.2 ≤ n,
          (⟨rightIteratedComm a b p.1 p.2,
            rightIteratedComm_mem_commutator a b p.1 p.2⟩ : _root_.commutator G) ^
              n.choose (p.1 + p.2) :=
    Finset.noncommProd_eq_prod _ _
  have hmap := Finset.map_noncommProd
    ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p ↦ p.1 + p.2 ≤ n)
    (fun p ↦
      (⟨rightIteratedComm a b p.1 p.2,
        rightIteratedComm_mem_commutator a b p.1 p.2⟩ : _root_.commutator G) ^
          n.choose (p.1 + p.2))
    hcomm (_root_.commutator G).subtype
  rw [hprod] at hmap
  rw [metabelianCommProd_def]
  change _ = (_root_.commutator G).subtype _
  rw [hmap]
  refine Finset.noncommProd_congr rfl (fun p _ ↦ ?_) _
  simp

@[simp]
theorem metabelianCommProd_zero (hG : IsMetabelian G) (a b : G) :
    metabelianCommProd hG a b 0 = 1 := by
  have hempty : ((Finset.Icc 1 0 ×ˢ Finset.Icc 1 0).filter fun p ↦ p.1 + p.2 ≤ 0) = ∅ := by
    decide
  rw [metabelianCommProd_def]
  have hcongr := Finset.noncommProd_congr hempty
    (f := fun p ↦ rightIteratedComm a b p.1 p.2 ^ Nat.choose 0 (p.1 + p.2))
    (g := fun p ↦ rightIteratedComm a b p.1 p.2 ^ Nat.choose 0 (p.1 + p.2))
    (fun _ _ ↦ rfl) (rightIteratedComm_pow_pairwise_commute hG a b 0)
  rw [hcongr]
  rfl

@[simp]
theorem metabelianCommProd_one (hG : IsMetabelian G) (a b : G) :
    metabelianCommProd hG a b 1 = 1 := by
  have hempty : ((Finset.Icc 1 1 ×ˢ Finset.Icc 1 1).filter fun p ↦ p.1 + p.2 ≤ 1) = ∅ := by
    decide
  rw [metabelianCommProd_def]
  have hcongr := Finset.noncommProd_congr hempty
    (f := fun p ↦ rightIteratedComm a b p.1 p.2 ^ Nat.choose 1 (p.1 + p.2))
    (g := fun p ↦ rightIteratedComm a b p.1 p.2 ^ Nat.choose 1 (p.1 + p.2))
    (fun _ _ ↦ rfl) (rightIteratedComm_pow_pairwise_commute hG a b 1)
  rw [hcongr]
  rfl

/-- Specialization of `Group.metabelianCommProd` at `n = 2`. -/
theorem metabelianCommProd_two (hG : IsMetabelian G) (a b : G) :
    metabelianCommProd hG a b 2 = rightComm a b := by
  have hs : ((Finset.Icc 1 2 ×ˢ Finset.Icc 1 2).filter fun p ↦ p.1 + p.2 ≤ 2) = {(1, 1)} := by
    decide
  rw [metabelianCommProd_def]
  have hcongr := Finset.noncommProd_congr hs
    (f := fun p ↦ rightIteratedComm a b p.1 p.2 ^ Nat.choose 2 (p.1 + p.2))
    (g := fun p ↦ rightIteratedComm a b p.1 p.2 ^ Nat.choose 2 (p.1 + p.2))
    (fun _ _ ↦ rfl) (rightIteratedComm_pow_pairwise_commute hG a b 2)
  rw [hcongr, Finset.noncommProd_singleton]
  simp [rightIteratedComm_one_one]

/-- Specialization of `Group.metabelianCommProd` at `n = 3`. -/
theorem metabelianCommProd_three (hG : IsMetabelian G) (a b : G) :
    metabelianCommProd hG a b 3 =
      rightComm a b ^ 3 * rightIteratedComm a b 2 1 * rightIteratedComm a b 1 2 := by
  have hs : ((Finset.Icc 1 3 ×ˢ Finset.Icc 1 3).filter fun p ↦ p.1 + p.2 ≤ 3) =
      {(1, 1), (2, 1), (1, 2)} := by
    decide
  have : IsMulCommutative (_root_.commutator G) := hG.isMulCommutative_commutator
  rw [metabelianCommProd_eq_subtype_prod]
  let f : ℕ × ℕ → _root_.commutator G := fun p ↦
    (⟨rightIteratedComm a b p.1 p.2,
      rightIteratedComm_mem_commutator a b p.1 p.2⟩ : _root_.commutator G) ^
        Nat.choose 3 (p.1 + p.2)
  change ((∏ p ∈ (Finset.Icc 1 3 ×ˢ Finset.Icc 1 3).filter fun p ↦ p.1 + p.2 ≤ 3,
      f p : _root_.commutator G) : G) = _
  rw [Finset.prod_congr hs (fun _ _ ↦ rfl),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [f, Subgroup.coe_mul, Subgroup.coe_pow, rightIteratedComm_one_one]
  norm_num [mul_assoc]

end MetabelianCommProd

end Group

namespace MonoidHom

/-- Group homomorphisms between metabelian groups preserve `Group.metabelianCommProd`. -/
theorem map_metabelianCommProd {G H F : Type*} [Group G] [Group H] [FunLike F G H]
    [MonoidHomClass F G H] (f : F) (hG : Group.IsMetabelian G) (hH : Group.IsMetabelian H)
    (a b : G) (n : ℕ) :
    f (Group.metabelianCommProd hG a b n) = Group.metabelianCommProd hH (f a) (f b) n := by
  rw [Group.metabelianCommProd_def, Group.metabelianCommProd_def]
  have hmap := Finset.map_noncommProd
    ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p ↦ p.1 + p.2 ≤ n)
    (fun p ↦ Group.rightIteratedComm a b p.1 p.2 ^ n.choose (p.1 + p.2))
    (Group.rightIteratedComm_pow_pairwise_commute hG a b n) f
  rw [hmap]
  refine Finset.noncommProd_congr rfl (fun p _ ↦ ?_) _
  rw [map_pow, map_rightIteratedComm]

end MonoidHom

namespace Group

section MetabelianPowerProof

open scoped IsMulCommutative

private theorem additive_commutator_ext {G : Type*} [Group G]
    {x y : Additive (_root_.commutator G)} (h : (x.toMul : G) = (y.toMul : G)) : x = y :=
  Additive.toMul.injective (Subtype.ext h)

private theorem end_mul_apply {M : Type*} [AddMonoid M] (f g : AddMonoid.End M) (x : M) :
    (f * g) x = f (g x) := rfl

private theorem end_add_apply {M : Type*} [AddCommGroup M] (f g : AddMonoid.End M) (x : M) :
    (f + g) x = f x + g x := rfl

private theorem end_one_apply {M : Type*} [AddMonoid M] (x : M) :
    (1 : AddMonoid.End M) x = x := rfl

/-- Right conjugation by `g : G` on the additive version `Additive (_root_.commutator G)` of the
abelian derived subgroup of a metabelian group `G`. -/
private def rightConjEnd {G : Type*} [Group G] (g : G) :
    AddMonoid.End (Additive (_root_.commutator G)) where
  toFun x := Additive.ofMul
    ⟨g⁻¹ * (x.toMul : G) * g,
      (Subgroup.derivedSeries_normal G 1).conj_mem' _ x.toMul.property g⟩
  map_zero' := by apply additive_commutator_ext; simp
  map_add' x y := by apply additive_commutator_ext; simp [mul_assoc]

private theorem rightConjEnd_apply {G : Type*} [Group G] (g : G)
    (x : Additive (_root_.commutator G)) :
    ((rightConjEnd g x).toMul : G) = g⁻¹ * (x.toMul : G) * g := rfl

private theorem rightConjEnd_mul {G : Type*} [Group G] (g₁ g₂ : G) :
    rightConjEnd (g₁ * g₂) = rightConjEnd g₂ * rightConjEnd g₁ := by
  ext x
  rw [end_mul_apply, rightConjEnd_apply, rightConjEnd_apply, rightConjEnd_apply]
  group

private theorem rightConjEnd_eq_one_of_mem {G : Type*} [Group G] [IsMetabelian G] {c : G}
    (hc : c ∈ _root_.commutator G) : rightConjEnd c = 1 := by
  ext x
  have hcomm : Commute c (x.toMul : G) :=
    Subtype.ext_iff.mp (mul_comm' (⟨c, hc⟩ : _root_.commutator G) x.toMul)
  rw [rightConjEnd_apply, end_one_apply, mul_assoc, hcomm.symm.eq, inv_mul_cancel_left]

private theorem rightConjEnd_commute {G : Type*} [Group G] [IsMetabelian G] (a b : G) :
    Commute (rightConjEnd a) (rightConjEnd b) := by
  have h1 : rightConjEnd (a * b) = rightConjEnd (b * a * rightComm a b) := by
    rw [← mul_eq_mul_rightComm]
  rw [rightConjEnd_mul, rightConjEnd_mul, rightConjEnd_mul,
    rightConjEnd_eq_one_of_mem (rightComm_mem_commutator a b), one_mul] at h1
  exact h1.symm

/-- Difference operator `T_g - 1` on `Additive (_root_.commutator G)`. -/
private def diffEnd {G : Type*} [Group G] [IsMetabelian G] (g : G) :
    AddMonoid.End (Additive (_root_.commutator G)) :=
  rightConjEnd g - 1

private theorem rightConjEnd_eq_add_one {G : Type*} [Group G] [IsMetabelian G] (g : G) :
    rightConjEnd g = diffEnd g + 1 := by
  simp [diffEnd]

private theorem diffEnd_commute {G : Type*} [Group G] [IsMetabelian G] (a b : G) :
    Commute (diffEnd a) (diffEnd b) :=
  ((rightConjEnd_commute a b).sub_left (Commute.one_left _)).sub_right (Commute.one_right _)

private theorem diffEnd_apply {G : Type*} [Group G] [IsMetabelian G] (g : G)
    (x : Additive (_root_.commutator G)) :
    diffEnd g x = Additive.ofMul
      ⟨rightComm (x.toMul : G) g, rightComm_mem_commutator _ g⟩ := by
  apply additive_commutator_ext
  have hsub : ((rightConjEnd g x - x).toMul : G) =
      ((rightConjEnd g x).toMul : G) * (x.toMul : G)⁻¹ := by
    rw [toMul_sub, div_eq_mul_inv, Subgroup.coe_mul, Subgroup.coe_inv]
  have hcomm : Commute ((rightConjEnd g x).toMul : G) (x.toMul : G)⁻¹ :=
    Subtype.ext_iff.mp (mul_comm' (rightConjEnd g x).toMul x.toMul⁻¹)
  change ((rightConjEnd g x - x).toMul : G) = rightComm (x.toMul : G) g
  rw [hsub, hcomm.eq, rightConjEnd_apply, rightComm_def]
  simp only [mul_assoc]

private theorem diffEnd_pow_apply_rightIteratedComm {G : Type*} [Group G] [IsMetabelian G]
    (a b : G) (i j : ℕ) :
    (diffEnd a ^ i * diffEnd b ^ j)
        (Additive.ofMul ⟨rightComm a b, rightComm_mem_commutator a b⟩) =
      Additive.ofMul ⟨rightIteratedComm a b (i + 1) (j + 1),
        rightIteratedComm_mem_commutator a b (i + 1) (j + 1)⟩ := by
  induction j generalizing i with
  | zero =>
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_assoc, end_mul_apply, ih, diffEnd_apply]
      apply additive_commutator_ext
      simp [rightIteratedComm_succ_one]
  | succ j ih =>
    have hcomm : diffEnd a ^ i * diffEnd b ^ (j + 1) =
        diffEnd b * (diffEnd a ^ i * diffEnd b ^ j) := by
      rw [pow_succ', ← mul_assoc, ((diffEnd_commute a b).pow_left i).eq, mul_assoc]
    rw [hcomm, end_mul_apply, ih i, diffEnd_apply]
    apply additive_commutator_ext
    simp [rightIteratedComm_succ_right]

private def dElem {G : Type*} [Group G] (a b : G) (n : ℕ) : _root_.commutator G :=
  ⟨a⁻¹ * b⁻¹ ^ n * a * b ^ n, by
    simpa [rightComm_def, inv_pow] using rightComm_mem_commutator a (b ^ n)⟩

private theorem dElem_zero {G : Type*} [Group G] (a b : G) : dElem a b 0 = 1 := by
  ext; simp [dElem]

private theorem dElem_succ {G : Type*} [Group G] (a b : G) (n : ℕ) :
    Additive.ofMul (dElem a b (n + 1)) =
      Additive.ofMul ⟨rightComm a b, rightComm_mem_commutator a b⟩ +
        rightConjEnd b (Additive.ofMul (dElem a b n)) := by
  apply additive_commutator_ext
  simp only [toMul_ofMul, toMul_add, Subgroup.coe_mul]
  rw [rightConjEnd_apply, toMul_ofMul]
  change a⁻¹ * b⁻¹ ^ (n + 1) * a * b ^ (n + 1) =
    rightComm a b * (b⁻¹ * (a⁻¹ * b⁻¹ ^ n * a * b ^ n) * b)
  rw [rightComm_def, pow_succ' b⁻¹, pow_succ b]
  group

private theorem dElem_eq_sum {G : Type*} [Group G] [IsMetabelian G] (a b : G) (n : ℕ) :
    Additive.ofMul (dElem a b n) =
      ∑ j ∈ Finset.range n,
        n.choose (j + 1) • ((diffEnd b ^ j)
          (Additive.ofMul ⟨rightComm a b, rightComm_mem_commutator a b⟩)) := by
  let u₀ : Additive (_root_.commutator G) :=
    Additive.ofMul ⟨rightComm a b, rightComm_mem_commutator a b⟩
  induction n with
  | zero => simp [dElem_zero]
  | succ n ih =>
    rw [dElem_succ, ih, rightConjEnd_eq_add_one, end_add_apply, end_one_apply, map_sum]
    simp only [map_nsmul, ← end_mul_apply, ← pow_succ']
    have hsplit : ∑ j ∈ Finset.range (n + 1), (n + 1).choose (j + 1) • (diffEnd b ^ j) u₀ =
        (∑ j ∈ Finset.range (n + 1), n.choose (j + 1) • (diffEnd b ^ j) u₀) +
          ∑ j ∈ Finset.range (n + 1), n.choose j • (diffEnd b ^ j) u₀ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [add_comm (n.choose (j + 1) • _), Nat.choose_succ_succ', add_nsmul]
    have h1 : ∑ j ∈ Finset.range (n + 1), n.choose (j + 1) • (diffEnd b ^ j) u₀ =
        ∑ j ∈ Finset.range n, n.choose (j + 1) • (diffEnd b ^ j) u₀ := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), zero_smul, add_zero]
    have h2 : ∑ j ∈ Finset.range (n + 1), n.choose j • (diffEnd b ^ j) u₀ =
        u₀ + ∑ j ∈ Finset.range n, n.choose (j + 1) • (diffEnd b ^ (j + 1)) u₀ := by
      rw [Finset.sum_range_succ', Nat.choose_zero_right, one_smul, pow_zero, end_one_apply,
        add_comm]
    rw [hsplit, h1, h2]
    abel

private theorem cElem_mem_commutator {G : Type*} [Group G] (a b : G) (n : ℕ) :
    a⁻¹ ^ n * (a * b⁻¹) ^ n * b ^ n ∈ _root_.commutator G := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec : a⁻¹ ^ (n + 1) * (a * b⁻¹) ^ (n + 1) * b ^ (n + 1) =
        (a⁻¹ * (a⁻¹ ^ n * (a * b⁻¹) ^ n * b ^ n) * a) * (dElem a b n : G) := by
      change _ = (a⁻¹ * (a⁻¹ ^ n * (a * b⁻¹) ^ n * b ^ n) * a) *
        (a⁻¹ * b⁻¹ ^ n * a * b ^ n)
      rw [pow_succ' a⁻¹, pow_succ (a * b⁻¹), pow_succ' b]
      group
    rw [hrec]
    exact (_root_.commutator G).mul_mem
      ((Subgroup.derivedSeries_normal G 1).conj_mem' _ ih a)
      (dElem a b n).property

private def cElem {G : Type*} [Group G] (a b : G) (n : ℕ) : _root_.commutator G :=
  ⟨a⁻¹ ^ n * (a * b⁻¹) ^ n * b ^ n, cElem_mem_commutator a b n⟩

private theorem cElem_zero {G : Type*} [Group G] (a b : G) : cElem a b 0 = 1 := by
  ext; simp [cElem]

private theorem cElem_succ {G : Type*} [Group G] (a b : G) (n : ℕ) :
    Additive.ofMul (cElem a b (n + 1)) =
      rightConjEnd a (Additive.ofMul (cElem a b n)) + Additive.ofMul (dElem a b n) := by
  apply additive_commutator_ext
  simp only [toMul_ofMul, toMul_add, Subgroup.coe_mul, rightConjEnd_apply]
  change a⁻¹ ^ (n + 1) * (a * b⁻¹) ^ (n + 1) * b ^ (n + 1) =
    (a⁻¹ * (a⁻¹ ^ n * (a * b⁻¹) ^ n * b ^ n) * a) * (a⁻¹ * b⁻¹ ^ n * a * b ^ n)
  rw [pow_succ' a⁻¹, pow_succ (a * b⁻¹), pow_succ' b]
  group

private theorem cElem_eq_sum {G : Type*} [Group G] [IsMetabelian G] (a b : G) (n : ℕ) :
    Additive.ofMul (cElem a b n) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        n.choose (i + j + 2) • ((diffEnd a ^ i * diffEnd b ^ j)
          (Additive.ofMul ⟨rightComm a b, rightComm_mem_commutator a b⟩)) := by
  let u₀ : Additive (_root_.commutator G) :=
    Additive.ofMul ⟨rightComm a b, rightComm_mem_commutator a b⟩
  let f : ℕ → ℕ → Additive (_root_.commutator G) :=
    fun i j ↦ (diffEnd a ^ i * diffEnd b ^ j) u₀
  induction n with
  | zero => simp [cElem_zero]
  | succ n ih =>
    -- Step 1: Apply `T_a = Δ_a + 1` to the induction hypothesis and substitute `dElem_eq_sum`.
    rw [cElem_succ, ih, rightConjEnd_eq_add_one, end_add_apply, end_one_apply, dElem_eq_sum]
    have hmap : diffEnd a
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, n.choose (i + j + 2) • f i j) =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          n.choose (i + j + 2) • f (i + 1) j := by
      simp only [map_sum, map_nsmul, f, ← end_mul_apply, ← mul_assoc, ← pow_succ']
    -- Step 2: Pad both double sums to `range (n + 1) × range (n + 1)` using vanishing binomials.
    have hpad_c :
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, n.choose (i + j + 2) • f i j) =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          n.choose (i + j + 2) • f i j := by
      rw [Finset.sum_range_succ]
      have hlast : ∑ j ∈ Finset.range (n + 1), n.choose (n + j + 2) • f n j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [Nat.choose_eq_zero_of_lt (by omega), zero_smul]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega), zero_smul, add_zero]
    have hpad_diff :
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, n.choose (i + j + 2) • f (i + 1) j) +
          ∑ j ∈ Finset.range n, n.choose (j + 1) • ((diffEnd b ^ j) u₀) =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          n.choose (i + j + 1) • f i j := by
      have hinner : ∀ i ∈ Finset.range n,
          (∑ j ∈ Finset.range n, n.choose (i + j + 2) • f (i + 1) j) =
          ∑ j ∈ Finset.range (n + 1), n.choose ((i + 1) + j + 1) • f (i + 1) j := by
        intro i _
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega), zero_smul, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ by ring_nf
      have hd_pad :
          (∑ j ∈ Finset.range n, n.choose (j + 1) • ((diffEnd b ^ j) u₀)) =
          ∑ j ∈ Finset.range (n + 1), n.choose (0 + j + 1) • f 0 j := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega), zero_smul, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [f]
      rw [Finset.sum_congr rfl hinner, hd_pad]
      symm
      rw [Finset.sum_range_succ', add_comm]
    -- Step 3: Combine the padded double sums termwise via Pascal's identity.
    change diffEnd a
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, n.choose (i + j + 2) • f i j) +
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, n.choose (i + j + 2) • f i j) +
      (∑ j ∈ Finset.range n, n.choose (j + 1) • (diffEnd b ^ j) u₀) = _
    rw [hmap, add_right_comm, hpad_diff, hpad_c, add_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_nsmul, add_comm (n.choose (i + j + 2)), ← Nat.choose_succ_succ' n (i + j + 1)]

end MetabelianPowerProof

namespace IsMetabelian

open scoped IsMulCommutative

/-- **Xu's Metabelian Power-Commutator Formula**: in any metabelian group `G`, for all `a, b : G`
and `n : ℕ`,
`(a * b⁻¹) ^ n = a ^ n * metabelianCommProd hG a b n * b⁻¹ ^ n`. -/
theorem mul_inv_pow_eq {G : Type*} [Group G] (hG : IsMetabelian G) (a b : G) (n : ℕ) :
    (a * b⁻¹) ^ n = a ^ n * metabelianCommProd hG a b n * b⁻¹ ^ n := by
  have : IsMulCommutative (_root_.commutator G) := hG.isMulCommutative_commutator
  -- Step 1: Identify `cElem a b n` with the commutative product in `_root_.commutator G`.
  have hc : cElem a b n =
      ∏ p ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p ↦ p.1 + p.2 ≤ n,
        (⟨rightIteratedComm a b p.1 p.2,
          rightIteratedComm_mem_commutator a b p.1 p.2⟩ : _root_.commutator G) ^
            n.choose (p.1 + p.2) := by
    have hsum : Additive.ofMul (cElem a b n) =
        ∑ p ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p ↦ p.1 + p.2 ≤ n,
          n.choose (p.1 + p.2) • Additive.ofMul
            (⟨rightIteratedComm a b p.1 p.2,
              rightIteratedComm_mem_commutator a b p.1 p.2⟩ : _root_.commutator G) := by
      rw [cElem_eq_sum]
      simp_rw [diffEnd_pow_apply_rightIteratedComm]
      rw [← Finset.sum_product']
      have hfilt :
          (∑ p ∈ Finset.range n ×ˢ Finset.range n,
            n.choose (p.1 + p.2 + 2) • Additive.ofMul
              (⟨rightIteratedComm a b (p.1 + 1) (p.2 + 1),
                rightIteratedComm_mem_commutator a b (p.1 + 1) (p.2 + 1)⟩ :
                  _root_.commutator G)) =
          ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 + 2 ≤ n),
            n.choose (p.1 + p.2 + 2) • Additive.ofMul
              (⟨rightIteratedComm a b (p.1 + 1) (p.2 + 1),
                rightIteratedComm_mem_commutator a b (p.1 + 1) (p.2 + 1)⟩ :
                  _root_.commutator G) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n ×ˢ Finset.range n)
          (fun p ↦ p.1 + p.2 + 2 ≤ n)]
        have hzero :
            ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ ¬ p.1 + p.2 + 2 ≤ n),
              n.choose (p.1 + p.2 + 2) • Additive.ofMul
                (⟨rightIteratedComm a b (p.1 + 1) (p.2 + 1),
                  rightIteratedComm_mem_commutator a b (p.1 + 1) (p.2 + 1)⟩ :
                    _root_.commutator G) = 0 :=
          Finset.sum_eq_zero fun p hp ↦ by
            have hlt : n < p.1 + p.2 + 2 := by
              have := (Finset.mem_filter.mp hp).2; omega
            rw [Nat.choose_eq_zero_of_lt hlt, zero_smul]
        rw [hzero, add_zero]
      rw [hfilt]
      refine Finset.sum_bij' (fun p _ ↦ (p.1 + 1, p.2 + 1)) (fun q _ ↦ (q.1 - 1, q.2 - 1))
        (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl) (fun q hq ↦ ?_) (fun p _ ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢
        omega
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hq ⊢
        omega
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
        ext <;> simp <;> omega
      · simp [Nat.add_add_add_comm]
    have hmul := congrArg Additive.toMul hsum
    simp only [toMul_ofMul, toMul_sum, toMul_nsmul] at hmul
    exact hmul
  -- Step 2: Coerce to `G` and isolate `(a * b⁻¹) ^ n`.
  have hval := congrArg Subtype.val hc
  rw [← metabelianCommProd_eq_subtype_prod] at hval
  change a⁻¹ ^ n * (a * b⁻¹) ^ n * b ^ n = metabelianCommProd hG a b n at hval
  calc (a * b⁻¹) ^ n
      = (a ^ n * (a⁻¹ ^ n * (a * b⁻¹) ^ n * b ^ n)) * b⁻¹ ^ n := by
        simp only [inv_pow, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
    _ = a ^ n * metabelianCommProd hG a b n * b⁻¹ ^ n := by rw [hval]

/-- Variant of Xu's metabelian power-commutator formula for `(a * b) ^ n`. -/
theorem mul_pow_eq {G : Type*} [Group G] (hG : IsMetabelian G) (a b : G) (n : ℕ) :
    (a * b) ^ n = a ^ n * metabelianCommProd hG a b⁻¹ n * b ^ n := by
  have h := mul_inv_pow_eq hG a b⁻¹ n
  simpa only [inv_inv] using h

/-- Quadratic specialization of Xu's metabelian power-commutator formula (`n = 2`). -/
theorem mul_inv_sq_eq {G : Type*} [Group G] (hG : IsMetabelian G) (a b : G) :
    (a * b⁻¹) ^ 2 = a ^ 2 * rightComm a b * b⁻¹ ^ 2 := by
  rw [mul_inv_pow_eq hG a b 2, metabelianCommProd_two]

/-- Cubic specialization of Xu's metabelian power-commutator formula (`n = 3`). -/
theorem mul_inv_cube_eq {G : Type*} [Group G] (hG : IsMetabelian G) (a b : G) :
    (a * b⁻¹) ^ 3 =
      a ^ 3 * rightComm a b ^ 3 * rightIteratedComm a b 2 1 *
        rightIteratedComm a b 1 2 * b⁻¹ ^ 3 := by
  rw [mul_inv_pow_eq hG a b 3, metabelianCommProd_three]
  simp only [mul_assoc]

end IsMetabelian

end Group

/-! ### 4. Concrete Witnesses and Non-Metabelian Sharpness -/

section ConcreteWitnesses

namespace DihedralGroup

/-- In the metabelian non-abelian group `DihedralGroup 4`, `Group.rightComm (sr 0) (r 1) = r 2`
is nontrivial. -/
theorem rightComm_sr_zero_r_one_four :
    Group.rightComm (sr 0 : DihedralGroup 4) (r 1) = r 2 := by
  decide

/-- Positive witness of Xu's quadratic formula on `DihedralGroup 4` with nontrivial commutator
factor `r 2 ≠ 1`. -/
theorem mul_inv_sq_sr_zero_r_one_four :
    (sr 0 * (r 1 : DihedralGroup 4)⁻¹) ^ 2 =
      sr 0 ^ 2 * Group.rightComm (sr 0) (r 1) * (r 1)⁻¹ ^ 2 ∧
      Group.rightComm (sr 0 : DihedralGroup 4) (r 1) ≠ 1 := by
  refine ⟨(DihedralGroup.isMetabelian 4).mul_inv_sq_eq (sr 0) (r 1), ?_⟩
  rw [rightComm_sr_zero_r_one_four]
  decide

/-- Positive cubic witness on `DihedralGroup 3` exhibiting a nontrivial depth-`3` iterated
commutator `Group.rightIteratedComm (sr 0) (r 1) 2 1 = r 2 ≠ 1` in Xu's cubic expansion. -/
theorem mul_inv_cube_sr_zero_r_one_three :
    (sr 0 * (r 1 : DihedralGroup 3)⁻¹) ^ 3 =
      sr 0 ^ 3 * Group.rightComm (sr 0) (r 1) ^ 3 *
        Group.rightIteratedComm (sr 0) (r 1) 2 1 *
        Group.rightIteratedComm (sr 0) (r 1) 1 2 * (r 1)⁻¹ ^ 3 ∧
      Group.rightIteratedComm (sr 0 : DihedralGroup 3) (r 1) 2 1 ≠ 1 := by
  refine ⟨DihedralGroup.isMetabelian_three.mul_inv_cube_eq (sr 0) (r 1), ?_⟩
  rw [Group.rightIteratedComm_succ_one, Group.rightIteratedComm_one_one, Group.rightComm_def]
  decide

end DihedralGroup

namespace Equiv.Perm

/-- Sharpness witness on the non-metabelian group `Equiv.Perm (Fin 4)`: Xu's cubic
power-commutator identity fails for `a = Equiv.swap 0 1 * Equiv.swap 1 2` and
`b = Equiv.swap 2 3`. -/
theorem not_mul_inv_cube_eq_fin_four :
    let a : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
    let b : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    (a * b⁻¹) ^ 3 ≠
      a ^ 3 * Group.rightComm a b ^ 3 * Group.rightIteratedComm a b 2 1 *
        Group.rightIteratedComm a b 1 2 * b⁻¹ ^ 3 := by
  intro a b h
  have ha3 : a ^ 3 = 1 := by
    ext i; fin_cases i <;> decide
  have hb : b⁻¹ = b := Equiv.swap_inv 2 3
  have hu : Group.rightComm a b = Equiv.swap 1 3 * Equiv.swap 3 2 := by
    rw [Group.rightComm_def]; ext i; fin_cases i <;> decide
  have hu3 : Group.rightComm a b ^ 3 = 1 := by
    rw [hu]; ext i; fin_cases i <;> decide
  have hu21 : Group.rightIteratedComm a b 2 1 = Equiv.swap 0 1 * Equiv.swap 2 3 := by
    rw [Group.rightIteratedComm_succ_one, Group.rightIteratedComm_one_one, hu, Group.rightComm_def]
    ext i; fin_cases i <;> decide
  have hu12 : Group.rightIteratedComm a b 1 2 = Equiv.swap 1 3 * Equiv.swap 3 2 := by
    rw [Group.rightIteratedComm_succ_right, Group.rightIteratedComm_one_one, hu,
      Group.rightComm_def]
    ext i; fin_cases i <;> decide
  have hL : ((a * b⁻¹) ^ 3) 0 = 3 := by
    rw [hb]; decide
  have hR : (a ^ 3 * Group.rightComm a b ^ 3 * Group.rightIteratedComm a b 2 1 *
      Group.rightIteratedComm a b 1 2 * b⁻¹ ^ 3) 0 = 1 := by
    rw [ha3, hu3, hu21, hu12, hb]
    decide
  have h0 := congrArg (fun σ ↦ σ (0 : Fin 4)) h
  rw [hL, hR] at h0
  exact absurd h0 (by decide)

/-- There exist elements in `Equiv.Perm (Fin 4)` violating Xu's cubic power-commutator
expansion, showing that `Group.IsMetabelian` cannot be dropped for `n ≥ 3`. -/
theorem exists_not_mul_inv_cube_eq_fin_four :
    ∃ a b : Equiv.Perm (Fin 4),
      (a * b⁻¹) ^ 3 ≠
        a ^ 3 * Group.rightComm a b ^ 3 * Group.rightIteratedComm a b 2 1 *
          Group.rightIteratedComm a b 1 2 * b⁻¹ ^ 3 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 2 3, not_mul_inv_cube_eq_fin_four⟩

end Equiv.Perm

end ConcreteWitnesses
