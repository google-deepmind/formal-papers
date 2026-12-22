module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod

/-!
# Carlet's $p$-ary Gray Map, Mixed-Alphabet Extension, and Homogeneous Isometry

This module develops Carlet's generalized $p$-ary Gray map $\phi \colon \mathbb{Z}_{p^2} \to
\mathbb{Z}_p^p$, its mixed-alphabet extension $\Phi \colon \mathbb{Z}_p^{\alpha_1} \times
\mathbb{Z}_{p^2}^{\alpha_2} \to \mathbb{Z}_p^{\alpha_1 + p\alpha_2}$, the $p$-ary carry
operation $\odot_p$, and the homogeneous weight $\mathrm{wt}^*$ and distance $d^*$:

1. **$p$-ary digits and carry operation $\odot_p$**: `Coding.pAryLow`, `Coding.pAryHigh`,
   digit bounds and reconstruction `Coding.pAryLow_add_mul_p`, the carry `Coding.pAryCarry`,
   and the mixed-alphabet carry `Coding.mixedCarry`.
2. **Carlet's $p$-ary Gray map and matrix form**: `Coding.carletGrayMap`, the $2 \times p$
   generator matrix `Coding.carletGrayMatrix`, and the vector-matrix identity
   `Coding.carletGrayMap_eq_vecMul`.
3. **Algebraic and difference identities**: linearity along $p\mathbb{Z}_{p^2}$
   (`Coding.carletGrayMap_add_nat_mul_p`, `Coding.carletGrayMap_add_mul_p`,
   `Coding.carletGrayMap_mul_mul_p`), addition and carry formulas
   (`Coding.carletGrayMap_add_eq_sub_carry`, `Coding.carletGrayMap_p_mul_add`,
   `Coding.carletGrayMap_add`), difference distribution
   (`Coding.carletGrayMap_sub_eq_of_eq_mul_p`, `Coding.bijective_sub_carletGrayMap_of_not_dvd`,
   `Coding.count_sub_carletGrayMap`, `Coding.hammingDist_carletGrayMap`), and injectivity
   `Coding.carletGrayMap_injective`.
4. **Mixed-alphabet Gray map $\Phi$**: the canonical index equivalence
   `Coding.mixedGrayIndexEquiv`, the mixed Gray map `Coding.mixedGrayMap`, injectivity
   `Coding.mixedGrayMap_injective`, and constant-shift equivariance
   `Coding.mixedGrayMap_add_const_shift`.
5. **Homogeneous metric and isometry**: `Coding.homogeneousWeight`,
   `Coding.vecHomogeneousWeight`, `Coding.vecHomogeneousDist`,
   `Coding.mixedHomogeneousWeight`, `Coding.mixedHomogeneousDist`, the isometry theorems
   `Coding.hammingNorm_carletGrayMap`, `Coding.hammingDist_carletGrayMap_eq`,
   `Coding.hammingNorm_mixedGrayMap`, `Coding.hammingDist_mixedGrayMap`, and distance
   invariance and minimum-distance preservation on additive subgroups
   (`Coding.hammingDist_mixedGrayMap_mem_sub`, `Coding.hammingMinDist_image_mixedGrayMap`).

## Main declarations

* `Coding.pAryLow`, `Coding.pAryLow_def`, `Coding.pAryLow_zero`, `Coding.pAryLow_lt`,
  `Coding.pAryHigh`, `Coding.pAryHigh_def`, `Coding.pAryHigh_zero`, `Coding.pAryHigh_lt`,
  `Coding.pAryLow_add_mul_p`, `Coding.pAryCarry`, `Coding.pAryCarry_def`,
  `Coding.pAryCarry_comm`, `Coding.mixedCarry`, `Coding.mixedCarry_def`,
  `Coding.mixedCarry_fst`, `Coding.mixedCarry_snd`.
* `Coding.carletGrayMap`, `Coding.carletGrayMap_def`, `Coding.carletGrayMap_apply`,
  `Coding.carletGrayMap_zero`, `Coding.carletGrayMatrix`, `Coding.carletGrayMatrix_def`,
  `Coding.carletGrayMatrix_apply_zero`, `Coding.carletGrayMatrix_apply_one`,
  `Coding.carletGrayMap_eq_vecMul`.
* `Coding.carletGrayMap_add_nat_mul_p`, `Coding.carletGrayMap_add_mul_p`,
  `Coding.carletGrayMap_mul_mul_p`, `Coding.carletGrayMap_add_eq_sub_carry`,
  `Coding.carletGrayMap_p_mul_add`, `Coding.carletGrayMap_add`,
  `Coding.carletGrayMap_sub_eq_of_eq_mul_p`, `Coding.bijective_sub_carletGrayMap_of_not_dvd`,
  `Coding.count_sub_carletGrayMap`, `Coding.hammingDist_carletGrayMap`,
  `Coding.carletGrayMap_injective`.
* `Coding.mixedGrayIndexEquiv`, `Coding.mixedGrayIndexEquiv_def`,
  `Coding.mixedGrayIndexEquiv_inl`, `Coding.mixedGrayIndexEquiv_inr`,
  `Coding.mixedGrayMap`, `Coding.mixedGrayMap_def`, `Coding.mixedGrayMap_inl`,
  `Coding.mixedGrayMap_inr`, `Coding.mixedGrayMap_zero`, `Coding.mixedGrayMap_injective`,
  `Coding.mixedGrayMap_add_const_shift`.
* `Coding.homogeneousWeight`, `Coding.homogeneousWeight_def`, `Coding.homogeneousWeight_zero`,
  `Coding.homogeneousWeight_neg`, `Coding.vecHomogeneousWeight`,
  `Coding.vecHomogeneousWeight_def`, `Coding.vecHomogeneousDist`,
  `Coding.vecHomogeneousDist_def`, `Coding.mixedHomogeneousWeight`,
  `Coding.mixedHomogeneousWeight_def`, `Coding.mixedHomogeneousWeight_zero`,
  `Coding.mixedHomogeneousWeight_eq_zero_iff`, `Coding.mixedHomogeneousDist`,
  `Coding.mixedHomogeneousDist_def`, `Coding.mixedHomogeneousDist_eq_mixedHomogeneousWeight_sub`,
  `Coding.hammingNorm_carletGrayMap`, `Coding.hammingDist_carletGrayMap_eq`,
  `Coding.hammingNorm_mixedGrayMap`, `Coding.hammingDist_mixedGrayMap`,
  `Coding.hammingDist_mixedGrayMap_mem_sub`, `Coding.hammingMinDist_image_mixedGrayMap`,
  `Coding.carletGrayMap_two_witness`, `Coding.carletGrayMap_three_witness`,
  `Coding.mixedGrayMap_two_one_one_witness`.

## References

* Dipak K. Bhunia, Cristina Fernández-Córdoba, Mercè Villanueva, *Construction and Linearity of
  Z_pZ_{p^2}-Linear Generalized Hadamard Codes*, arXiv:2203.15657 (2022) (source licensed under
  CC BY 4.0).
-/

public section

open Finset Function Matrix

namespace Coding

/-! ### $p$-ary expansion digits and carry operation -/

section PAryDigits

/-- The low $p$-ary digit $u_0 = u \bmod p$ of $u \in \mathbb{Z}_{p^2}$. -/
def pAryLow (p : ℕ) (u : ZMod (p ^ 2)) : ℕ :=
  u.val % p

/-- Definitional expansion of `Coding.pAryLow`. -/
theorem pAryLow_def (p : ℕ) (u : ZMod (p ^ 2)) :
    pAryLow p u = u.val % p := (rfl)

@[simp]
theorem pAryLow_zero (p : ℕ) : pAryLow p 0 = 0 := by
  simp [pAryLow_def]

/-- For `0 < p`, the low $p$-ary digit `pAryLow p u` is strictly less than `p`. -/
theorem pAryLow_lt {p : ℕ} (hp : 0 < p) (u : ZMod (p ^ 2)) :
    pAryLow p u < p :=
  Nat.mod_lt u.val hp

/-- The high $p$-ary digit $u_1 = \lfloor u / p \rfloor$ of $u \in \mathbb{Z}_{p^2}$. -/
def pAryHigh (p : ℕ) (u : ZMod (p ^ 2)) : ℕ :=
  u.val / p

/-- Definitional expansion of `Coding.pAryHigh`. -/
theorem pAryHigh_def (p : ℕ) (u : ZMod (p ^ 2)) :
    pAryHigh p u = u.val / p := (rfl)

@[simp]
theorem pAryHigh_zero (p : ℕ) : pAryHigh p 0 = 0 := by
  simp [pAryHigh_def]

/-- For `0 < p`, the high $p$-ary digit `pAryHigh p u` is strictly less than `p`. -/
theorem pAryHigh_lt {p : ℕ} (hp : 0 < p) (u : ZMod (p ^ 2)) :
    pAryHigh p u < p := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne'⟩
  rw [pAryHigh_def]
  exact Nat.div_lt_of_lt_mul (by simpa only [sq] using ZMod.val_lt u)

/-- For `0 < p`, every $u \in \mathbb{Z}_{p^2}$ decomposes as $u_0 + u_1 p$. -/
theorem pAryLow_add_mul_p {p : ℕ} (hp : 0 < p) (u : ZMod (p ^ 2)) :
    (pAryLow p u + pAryHigh p u * p : ZMod (p ^ 2)) = u := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne'⟩
  rw [pAryLow_def, pAryHigh_def]
  norm_cast
  rw [Nat.mod_add_div']
  exact ZMod.natCast_zmod_val u

private lemma pAryLow_add_nat_mul_p {p : ℕ} (hp : 0 < p) (u : ZMod (p ^ 2)) (k : ℕ) :
    pAryLow p (u + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = pAryLow p u := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne'⟩
  have hu : u + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) =
      ((u.val + k * p : ℕ) : ZMod (p ^ 2)) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [pAryLow_def, pAryLow_def, hu, ZMod.val_natCast,
    Nat.mod_mod_of_dvd _ (dvd_pow_self p (by decide : 2 ≠ 0)), Nat.add_mul_mod_self_right]

private lemma pAryHigh_add_nat_mul_p_cast {p : ℕ} (hp : 0 < p) (u : ZMod (p ^ 2)) (k : ℕ) :
    (pAryHigh p (u + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) : ZMod p) =
      (pAryHigh p u : ZMod p) + (k : ZMod p) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne'⟩
  let x : ℕ := u.val + k * p
  have hu : u + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = (x : ZMod (p ^ 2)) := by
    dsimp [x]; push_cast; rw [ZMod.natCast_zmod_val]
  have hx_decomp : x = x % (p ^ 2) + (x / (p ^ 2) * p) * p := by
    rw [sq, Nat.mul_assoc]; exact (Nat.mod_add_div' x (p * p)).symm
  have hx_div_p : x / p = (x % (p ^ 2)) / p + x / (p ^ 2) * p := by
    conv_lhs => rw [hx_decomp]
    exact Nat.add_mul_div_right (x % (p ^ 2)) (x / (p ^ 2) * p) hp
  have hx_cast : ((x / p : ℕ) : ZMod p) = ((x % (p ^ 2) / p : ℕ) : ZMod p) := by
    rw [hx_div_p]; push_cast; rw [ZMod.natCast_self, mul_zero, add_zero]
  rw [pAryHigh_def, pAryHigh_def, hu, ZMod.val_natCast, ← hx_cast,
    Nat.add_mul_div_right u.val k hp]
  push_cast; rfl

private lemma exists_eq_mul_p_of_mod_eq_zero {p : ℕ} (hp : 0 < p) {w : ZMod (p ^ 2)}
    (hw : w.val % p = 0) :
    ∃ lam : ZMod p, w = (lam.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
  have : NeZero p := ⟨hp.ne'⟩
  refine ⟨(pAryHigh p w : ZMod p), ?_⟩
  have hval : ((pAryHigh p w : ZMod p)).val = pAryHigh p w :=
    ZMod.val_natCast_of_lt (pAryHigh_lt hp w)
  have hlow : pAryLow p w = 0 := hw
  have hdecomp := pAryLow_add_mul_p hp w
  rw [hlow, Nat.cast_zero, zero_add] at hdecomp
  rw [hval]
  exact hdecomp.symm

/-- The $p$-ary carry operation $u \odot_p v$ on $\mathbb{Z}_{p^2}$. -/
def pAryCarry (p : ℕ) (u v : ZMod (p ^ 2)) : ZMod (p ^ 2) :=
  ((if p ≤ pAryLow p u + pAryLow p v then 1 else 0) +
    (if p ≤ pAryHigh p u + pAryHigh p v then 1 else 0) * p : ℕ)

/-- Definitional expansion of `Coding.pAryCarry`. -/
theorem pAryCarry_def (p : ℕ) (u v : ZMod (p ^ 2)) :
    pAryCarry p u v = ((if p ≤ pAryLow p u + pAryLow p v then 1 else 0) +
      (if p ≤ pAryHigh p u + pAryHigh p v then 1 else 0) * p : ℕ) := (rfl)

/-- The $p$-ary carry operation `pAryCarry` is commutative. -/
theorem pAryCarry_comm (p : ℕ) (u v : ZMod (p ^ 2)) :
    pAryCarry p u v = pAryCarry p v u := by
  simp only [pAryCarry_def, Nat.add_comm]

@[simp]
theorem pAryCarry_zero_left {p : ℕ} [Fact p.Prime] (u : ZMod (p ^ 2)) :
    pAryCarry p 0 u = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h1 : ¬ p ≤ pAryLow p u := not_le.mpr (pAryLow_lt hp u)
  have h2 : ¬ p ≤ pAryHigh p u := not_le.mpr (pAryHigh_lt hp u)
  simp [pAryCarry_def, h1, h2]

@[simp]
theorem pAryCarry_zero_right {p : ℕ} [Fact p.Prime] (u : ZMod (p ^ 2)) :
    pAryCarry p u 0 = 0 := by
  rw [pAryCarry_comm, pAryCarry_zero_left]

/-- The component-wise mixed-alphabet carry operation on
`((Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2)))`. -/
def mixedCarry (p α₁ α₂ : ℕ)
    (x y : (Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2))) :
    (Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2)) :=
  (0, fun k ↦ pAryCarry p (x.2 k) (y.2 k))

/-- Definitional expansion of `Coding.mixedCarry`. -/
theorem mixedCarry_def (p α₁ α₂ : ℕ)
    (x y : (Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2))) :
    mixedCarry p α₁ α₂ x y = (0, fun k ↦ pAryCarry p (x.2 k) (y.2 k)) := (rfl)

@[simp, grind =]
theorem mixedCarry_fst (p α₁ α₂ : ℕ)
    (x y : (Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2))) :
    (mixedCarry p α₁ α₂ x y).1 = 0 := (rfl)

@[simp, grind =]
theorem mixedCarry_snd (p α₁ α₂ : ℕ)
    (x y : (Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2))) :
    (mixedCarry p α₁ α₂ x y).2 = fun k ↦ pAryCarry p (x.2 k) (y.2 k) := (rfl)

/-- The mixed-alphabet carry operation `mixedCarry` is commutative. -/
theorem mixedCarry_comm (p α₁ α₂ : ℕ)
    (x y : (Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2))) :
    mixedCarry p α₁ α₂ x y = mixedCarry p α₁ α₂ y x := by
  ext <;> simp [pAryCarry_comm]

end PAryDigits

/-! ### Carlet's $p$-ary Gray map and matrix representation -/

section CarletGrayMap

/-- Carlet's generalized $p$-ary Gray map $\phi \colon \mathbb{Z}_{p^2} \to \mathbb{Z}_p^p$,
sending $u = u_0 + u_1 p$ to $j \mapsto j u_0 + u_1 \pmod{p}$. -/
def carletGrayMap (p : ℕ) (u : ZMod (p ^ 2)) : Fin p → ZMod p :=
  fun j ↦ (j.val : ZMod p) * (pAryLow p u : ZMod p) + (pAryHigh p u : ZMod p)

/-- Definitional expansion of `Coding.carletGrayMap`. -/
theorem carletGrayMap_def (p : ℕ) (u : ZMod (p ^ 2)) :
    carletGrayMap p u =
      fun j ↦ (j.val : ZMod p) * (pAryLow p u : ZMod p) + (pAryHigh p u : ZMod p) := (rfl)

@[simp, grind =]
theorem carletGrayMap_apply (p : ℕ) (u : ZMod (p ^ 2)) (j : Fin p) :
    carletGrayMap p u j =
      (j.val : ZMod p) * (pAryLow p u : ZMod p) + (pAryHigh p u : ZMod p) := (rfl)

@[simp]
theorem carletGrayMap_zero (p : ℕ) : carletGrayMap p 0 = 0 := by
  ext j
  simp [carletGrayMap_apply]

/-- The $2 \times p$ generator matrix over $\mathbb{Z}_p$ for Carlet's $p$-ary Gray map,
whose $j$-th column is $(j, 1)^{\mathsf{T}}$. -/
def carletGrayMatrix (p : ℕ) : Matrix (Fin 2) (Fin p) (ZMod p) :=
  Matrix.of ![fun j ↦ (j.val : ZMod p), fun _ ↦ 1]

/-- Definitional expansion of `Coding.carletGrayMatrix`. -/
theorem carletGrayMatrix_def (p : ℕ) :
    carletGrayMatrix p = Matrix.of ![fun j ↦ (j.val : ZMod p), fun _ ↦ 1] := (rfl)

@[simp, grind =]
theorem carletGrayMatrix_apply_zero (p : ℕ) (j : Fin p) :
    carletGrayMatrix p 0 j = (j.val : ZMod p) := (rfl)

@[simp, grind =]
theorem carletGrayMatrix_apply_one (p : ℕ) (j : Fin p) :
    carletGrayMatrix p 1 j = 1 := (rfl)

/-- Matrix representation of Carlet's $p$-ary Gray map as $\phi(u) = (u_0, u_1) M$. -/
theorem carletGrayMap_eq_vecMul (p : ℕ) (u : ZMod (p ^ 2)) :
    carletGrayMap p u =
      ![(pAryLow p u : ZMod p), (pAryHigh p u : ZMod p)] ᵥ* carletGrayMatrix p := by
  ext j
  simp [carletGrayMap_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm]

end CarletGrayMap

/-! ### Algebraic and difference identities for Carlet's Gray map -/

section CarletGrayIdentities

private lemma carletGrayMap_add_nat_mul_p_aux {p : ℕ} (hp : 0 < p) (u : ZMod (p ^ 2))
    (k : ℕ) (j : Fin p) :
    carletGrayMap p (u + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) j =
      carletGrayMap p u j + (k : ZMod p) := by
  simp only [carletGrayMap_apply, pAryLow_add_nat_mul_p hp u k,
    pAryHigh_add_nat_mul_p_cast hp u k, add_assoc]

/-- Adding $\lambda p$ in $\mathbb{Z}_{p^2}$ shifts every entry of `carletGrayMap p u` by
$\lambda \in \mathbb{Z}_p$. -/
theorem carletGrayMap_add_nat_mul_p {p : ℕ} [Fact p.Prime] (u : ZMod (p ^ 2))
    (lam : ZMod p) (j : Fin p) :
    carletGrayMap p (u + (lam.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) j =
      carletGrayMap p u j + lam := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp.ne'⟩
  rw [carletGrayMap_add_nat_mul_p_aux hp u lam.val j, ZMod.natCast_zmod_val]

/-- Vector form of `carletGrayMap_add_nat_mul_p`:
$\phi(u + \lambda p) = \phi(u) + (\lambda, \dots, \lambda)$. -/
theorem carletGrayMap_add_mul_p {p : ℕ} [Fact p.Prime] (u : ZMod (p ^ 2)) (lam : ZMod p) :
    carletGrayMap p (u + (lam.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) =
      carletGrayMap p u + fun _ ↦ lam := by
  ext j
  exact carletGrayMap_add_nat_mul_p u lam j

/-- Evaluating `carletGrayMap p` at $(\lambda \cdot \mu) p \in p\mathbb{Z}_{p^2}$ yields the
constant vector $(\lambda\mu, \dots, \lambda\mu)$. -/
theorem carletGrayMap_mul_mul_p {p : ℕ} [Fact p.Prime] (lam mu : ZMod p) :
    carletGrayMap p ((lam.val * mu.val : ℕ) * (p : ZMod (p ^ 2))) = fun _ ↦ lam * mu := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp.ne'⟩
  ext j
  have h := carletGrayMap_add_nat_mul_p_aux hp 0 (lam.val * mu.val) j
  simpa [carletGrayMap_zero, ZMod.natCast_zmod_val] using h

/-- Scalar-multiplication relation $\phi(\lambda\mu p) = \lambda \cdot \phi(\mu p)$. -/
theorem carletGrayMap_mul_mul_p_eq_smul {p : ℕ} [Fact p.Prime] (lam mu : ZMod p) :
    carletGrayMap p ((lam.val * mu.val : ℕ) * (p : ZMod (p ^ 2))) =
      lam • carletGrayMap p ((mu.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by
  have hmu : carletGrayMap p ((mu.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = fun _ ↦ mu := by
    simpa using carletGrayMap_add_mul_p 0 mu
  rw [carletGrayMap_mul_mul_p, hmu]
  ext j
  simp

/-- Scalar-multiplication relation $\phi(\lambda\mu p) = (\lambda\mu) \cdot \phi(p)$. -/
theorem carletGrayMap_mul_mul_p_eq_mul_smul {p : ℕ} [Fact p.Prime] (lam mu : ZMod p) :
    carletGrayMap p ((lam.val * mu.val : ℕ) * (p : ZMod (p ^ 2))) =
      (lam * mu) • carletGrayMap p (p : ZMod (p ^ 2)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h1 : carletGrayMap p (p : ZMod (p ^ 2)) = fun _ ↦ 1 := by
    ext j
    simpa using carletGrayMap_add_nat_mul_p_aux hp 0 1 j
  rw [carletGrayMap_mul_mul_p, h1]
  ext j
  simp

private lemma mod_add_carry_mul_eq {a b p : ℕ} (ha : a < p) (hb : b < p) :
    (a + b) % p + (if p ≤ a + b then 1 else 0) * p = a + b := by
  split_ifs with h
  · have hlt : a + b - p < p := by omega
    have hmod : (a + b) % p = a + b - p := by
      rw [← Nat.mod_eq_of_lt hlt]
      conv_lhs => rw [show a + b = (a + b - p) + 1 * p by omega]
      rw [Nat.add_mul_mod_self_right]
    rw [hmod]
    omega
  · rw [Nat.mod_eq_of_lt (not_le.mp h)]
    omega

/-- Addition with carry subtraction:
$\phi(u) + \phi(v) = \phi(u + v - p(u \odot_p v))$. -/
theorem carletGrayMap_add_eq_sub_carry {p : ℕ} [Fact p.Prime] (u v : ZMod (p ^ 2)) :
    carletGrayMap p u + carletGrayMap p v =
      carletGrayMap p (u + v - (p : ZMod (p ^ 2)) * pAryCarry p u v) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne'⟩
  let u₀ := pAryLow p u
  let u₁ := pAryHigh p u
  let v₀ := pAryLow p v
  let v₁ := pAryHigh p v
  let t₀ : ℕ := if p ≤ u₀ + v₀ then 1 else 0
  let t₁ : ℕ := if p ≤ u₁ + v₁ then 1 else 0
  let w₀ := (u₀ + v₀) % p
  let w₁ := (u₁ + v₁) % p
  have hw₀ : w₀ < p := Nat.mod_lt _ hp
  have hw₁ : w₁ < p := Nat.mod_lt _ hp
  have hw_lt : w₀ + w₁ * p < p ^ 2 := by
    have h1 : w₀ + w₁ * p ≤ (p - 1) + (p - 1) * p := by gcongr <;> omega
    rcases p with _ | p
    · exact absurd hp (lt_irrefl 0)
    · rw [sq] at *; simp at h1 ⊢; nlinarith
  have hnat0 : u₀ + v₀ = w₀ + t₀ * p :=
    (mod_add_carry_mul_eq (pAryLow_lt hp u) (pAryLow_lt hp v)).symm
  have hnat1 : u₁ + v₁ = w₁ + t₁ * p :=
    (mod_add_carry_mul_eq (pAryHigh_lt hp u) (pAryHigh_lt hp v)).symm
  have h0 : (u₀ : ZMod (p ^ 2)) + v₀ = w₀ + t₀ * p := by
    simpa only [Nat.cast_add, Nat.cast_mul] using
      congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hnat0
  have h1 : (u₁ : ZMod (p ^ 2)) + v₁ = w₁ + t₁ * p := by
    simpa only [Nat.cast_add, Nat.cast_mul] using
      congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hnat1
  have hsub_eq : u + v - (p : ZMod (p ^ 2)) * pAryCarry p u v =
      ((w₀ + w₁ * p : ℕ) : ZMod (p ^ 2)) := by
    calc
      u + v - (p : ZMod (p ^ 2)) * pAryCarry p u v
          = ((u₀ : ZMod (p ^ 2)) + u₁ * p) + ((v₀ : ZMod (p ^ 2)) + v₁ * p) -
              (p : ZMod (p ^ 2)) * ((t₀ + t₁ * p : ℕ) : ZMod (p ^ 2)) := by
            rw [pAryLow_add_mul_p hp u, pAryLow_add_mul_p hp v, pAryCarry_def]
      _ = ((u₀ : ZMod (p ^ 2)) + v₀) + ((u₁ : ZMod (p ^ 2)) + v₁) * (p : ZMod (p ^ 2)) -
            (p : ZMod (p ^ 2)) * ((t₀ : ZMod (p ^ 2)) + t₁ * (p : ZMod (p ^ 2))) := by
            push_cast; ring
      _ = ((w₀ : ZMod (p ^ 2)) + t₀ * p) + ((w₁ : ZMod (p ^ 2)) + t₁ * p) * (p : ZMod (p ^ 2)) -
            (p : ZMod (p ^ 2)) * ((t₀ : ZMod (p ^ 2)) + t₁ * (p : ZMod (p ^ 2))) := by
            rw [h0, h1]
      _ = ((w₀ + w₁ * p : ℕ) : ZMod (p ^ 2)) := by push_cast; ring
  have hval : (u + v - (p : ZMod (p ^ 2)) * pAryCarry p u v).val = w₀ + w₁ * p := by
    rw [hsub_eq, ZMod.val_natCast_of_lt hw_lt]
  have hlow : pAryLow p (u + v - (p : ZMod (p ^ 2)) * pAryCarry p u v) = w₀ := by
    rw [pAryLow_def, hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw₀]
  have hhigh : pAryHigh p (u + v - (p : ZMod (p ^ 2)) * pAryCarry p u v) = w₁ := by
    rw [pAryHigh_def, hval, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hw₀, zero_add]
  ext j
  simp only [Pi.add_apply, carletGrayMap_apply, hlow, hhigh]
  dsimp [w₀, w₁, u₀, u₁, v₀, v₁]
  simp only [ZMod.natCast_mod]
  push_cast
  ring

/-- Addition formula for `carletGrayMap p`:
$\phi(u + v) = \phi(u) + \phi(v) + (t_0, \dots, t_0)$, where $t_0 = 1$ if $u_0 + v_0 \ge p$ and
$0$ otherwise. -/
theorem carletGrayMap_add {p : ℕ} [Fact p.Prime] (u v : ZMod (p ^ 2)) :
    carletGrayMap p (u + v) =
      carletGrayMap p u + carletGrayMap p v +
        fun _ ↦ if p ≤ pAryLow p u + pAryLow p v then 1 else 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let t₀ : ℕ := if p ≤ pAryLow p u + pAryLow p v then 1 else 0
  let t₁ : ℕ := if p ≤ pAryHigh p u + pAryHigh p v then 1 else 0
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by exact_mod_cast ZMod.natCast_self (p ^ 2)
  have huv : u + v =
      (u + v - (p : ZMod (p ^ 2)) * pAryCarry p u v) +
        (t₀ : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
    have hcarry : pAryCarry p u v = ((t₀ + t₁ * p : ℕ) : ZMod (p ^ 2)) := rfl
    have hc : (p : ZMod (p ^ 2)) * pAryCarry p u v = (t₀ : ZMod (p ^ 2)) * p := by
      rw [hcarry]
      push_cast
      calc
        (p : ZMod (p ^ 2)) * ((t₀ : ZMod (p ^ 2)) + t₁ * p)
            = (t₀ : ZMod (p ^ 2)) * p + (p : ZMod (p ^ 2)) ^ 2 * t₁ := by ring
        _ = (t₀ : ZMod (p ^ 2)) * p := by rw [hp2, zero_mul, add_zero]
    rw [hc, sub_add_cancel]
  ext j
  rw [huv, carletGrayMap_add_nat_mul_p_aux hp _ t₀ j, ← carletGrayMap_add_eq_sub_carry]
  simp only [Pi.add_apply, t₀]
  split_ifs <;> simp

/-- Linearity of `carletGrayMap p` on sums of the form $pu + v$:
$\phi(pu + v) = \phi(pu) + \phi(v)$. -/
theorem carletGrayMap_p_mul_add {p : ℕ} [Fact p.Prime] (u v : ZMod (p ^ 2)) :
    carletGrayMap p ((p : ZMod (p ^ 2)) * u + v) =
      carletGrayMap p ((p : ZMod (p ^ 2)) * u) + carletGrayMap p v := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne'⟩
  have hpu : (p : ZMod (p ^ 2)) * u = ((p * u.val : ℕ) : ZMod (p ^ 2)) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hlow : pAryLow p ((p : ZMod (p ^ 2)) * u) = 0 := by
    rw [pAryLow_def, hpu, ZMod.val_natCast,
      Nat.mod_mod_of_dvd _ (dvd_pow_self p (by decide : 2 ≠ 0)), Nat.mul_mod_right]
  have hnot : ¬ p ≤ pAryLow p ((p : ZMod (p ^ 2)) * u) + pAryLow p v := by
    rw [hlow, zero_add]
    exact not_le.mpr (pAryLow_lt hp v)
  rw [carletGrayMap_add]
  ext j
  simp [hnot]

/-- If $u - v = \lambda p \in p\mathbb{Z}_{p^2}$, then $\phi(u) - \phi(v) = \phi(u - v)$. -/
theorem carletGrayMap_sub_eq_of_eq_mul_p {p : ℕ} [Fact p.Prime] {u v : ZMod (p ^ 2)}
    {lam : ZMod p} (h : u - v = (lam.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) :
    carletGrayMap p u - carletGrayMap p v = carletGrayMap p (u - v) := by
  have hu : u = v + (lam.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) :=
    (sub_eq_iff_eq_add.mp h).trans (add_comm _ v)
  have h1 : carletGrayMap p u - carletGrayMap p v = fun _ ↦ lam := by
    rw [hu, carletGrayMap_add_mul_p]
    ext j
    simp
  have h2 : carletGrayMap p (u - v) = fun _ ↦ lam := by
    rw [h]
    simpa using carletGrayMap_add_mul_p 0 lam
  exact h1.trans h2.symm

/-- If $u - v = \lambda p \in p\mathbb{Z}_{p^2}$, then
$\phi(u) - \phi(v) = (\lambda, \dots, \lambda)$. -/
theorem carletGrayMap_sub_eq_const_of_eq_mul_p {p : ℕ} [Fact p.Prime] {u v : ZMod (p ^ 2)}
    {lam : ZMod p} (h : u - v = (lam.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) :
    carletGrayMap p u - carletGrayMap p v = fun _ ↦ lam := by
  rw [carletGrayMap_sub_eq_of_eq_mul_p h, h]
  simpa using carletGrayMap_add_mul_p 0 lam

/-- When $p$ is prime and $u - v \notin p\mathbb{Z}_{p^2}$, the coordinate difference map
$j \mapsto \phi(u)_j - \phi(v)_j$ is a bijection `Fin p → ZMod p`. -/
theorem bijective_sub_carletGrayMap_of_not_dvd {p : ℕ} [Fact p.Prime] {u v : ZMod (p ^ 2)}
    (h : (u - v).val % p ≠ 0) :
    Function.Bijective (fun j : Fin p ↦ carletGrayMap p u j - carletGrayMap p v j) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let a : ZMod p := (pAryLow p u : ZMod p) - (pAryLow p v : ZMod p)
  let b : ZMod p := (pAryHigh p u : ZMod p) - (pAryHigh p v : ZMod p)
  have ha : a ≠ 0 := by
    intro ha0
    have huv_low : (u.val : ZMod p) = (v.val : ZMod p) := by
      simpa only [pAryLow_def, ZMod.natCast_mod] using sub_eq_zero.mp ha0
    have hu_eq : u = ((v.val + (u - v).val : ℕ) : ZMod (p ^ 2)) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_sub_cancel]
    have hu_mod : u.val % p = (v.val + (u - v).val) % p := by
      conv_lhs => rw [hu_eq, ZMod.val_natCast]
      exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by decide : 2 ≠ 0))
    have hcast : (u.val : ZMod p) = (v.val : ZMod p) + ((u - v).val : ZMod p) := by
      rw [← ZMod.natCast_mod u.val p, hu_mod, ZMod.natCast_mod]; push_cast; rfl
    have hw0 : ((u - v).val : ZMod p) = 0 := by
      rw [← huv_low] at hcast; exact left_eq_add.mp hcast
    exact h (by rw [← ZMod.val_natCast p (u - v).val, hw0, ZMod.val_zero])
  have hinj : Function.Injective (fun j : Fin p ↦ carletGrayMap p u j - carletGrayMap p v j) := by
    intro j₁ j₂ hj
    have hsub : ∀ j : Fin p, carletGrayMap p u j - carletGrayMap p v j =
        (j.val : ZMod p) * a + b := fun j ↦ by
      simp only [carletGrayMap_apply, a, b]; ring
    have hj_eq : carletGrayMap p u j₁ - carletGrayMap p v j₁ =
        carletGrayMap p u j₂ - carletGrayMap p v j₂ := hj
    rw [hsub j₁, hsub j₂] at hj_eq
    have hj_cast : (j₁.val : ZMod p) = (j₂.val : ZMod p) :=
      mul_right_cancel₀ ha (add_right_cancel hj_eq)
    exact Fin.ext (by
      rw [← ZMod.val_natCast_of_lt j₁.isLt, ← ZMod.val_natCast_of_lt j₂.isLt, hj_cast])
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by rw [Fintype.card_fin, ZMod.card]⟩

private lemma card_filter_eq_of_bijective {α β : Type*} [Fintype α] [DecidableEq β]
    {f : α → β} (hf : Function.Bijective f) (a : β) :
    #{x : α | f x = a} = 1 := by
  obtain ⟨x₀, rfl⟩ := hf.surjective a
  have hfilt : (Finset.univ.filter fun x : α ↦ f x = f x₀) = {x₀} := by
    ext x
    simp [hf.injective.eq_iff]
  rw [hfilt, Finset.card_singleton]

/-- For $p$ prime and all $u, v \in \mathbb{Z}_{p^2}$ and $a \in \mathbb{Z}_p$, the coordinate
difference $\phi(u) - \phi(v)$ takes each value $a$ the same number of times as $\phi(u - v)$. -/
theorem count_sub_carletGrayMap {p : ℕ} [Fact p.Prime] (u v : ZMod (p ^ 2)) (a : ZMod p) :
    #{j : Fin p | carletGrayMap p u j - carletGrayMap p v j = a} =
      #{j : Fin p | carletGrayMap p (u - v) j = a} := by
  by_cases h : (u - v).val % p = 0
  · obtain ⟨lam, hlam⟩ := exists_eq_mul_p_of_mod_eq_zero (Fact.out : p.Prime).pos h
    have hsub := carletGrayMap_sub_eq_of_eq_mul_p hlam
    have hj : ∀ j : Fin p, carletGrayMap p u j - carletGrayMap p v j =
        carletGrayMap p (u - v) j := fun j ↦ congrFun hsub j
    simp_rw [hj]
  · have hb₁ :
        Function.Bijective (fun j : Fin p ↦ carletGrayMap p u j - carletGrayMap p v j) :=
      bijective_sub_carletGrayMap_of_not_dvd h
    have hb₂ : Function.Bijective (fun j : Fin p ↦ carletGrayMap p (u - v) j) := by
      have h0 : ((u - v) - 0).val % p ≠ 0 := by simpa using h
      simpa [carletGrayMap_zero] using bijective_sub_carletGrayMap_of_not_dvd h0
    rw [card_filter_eq_of_bijective hb₁ a, card_filter_eq_of_bijective hb₂ a]

/-- For $p$ prime and all $u, v \in \mathbb{Z}_{p^2}$,
$d_{\mathrm{H}}(\phi(u), \phi(v)) = \mathrm{wt}_{\mathrm{H}}(\phi(u - v))$. -/
theorem hammingDist_carletGrayMap {p : ℕ} [Fact p.Prime] (u v : ZMod (p ^ 2)) :
    hammingDist (carletGrayMap p u) (carletGrayMap p v) =
      hammingNorm (carletGrayMap p (u - v)) := by
  have h0 := count_sub_carletGrayMap u v 0
  have heq : #{j : Fin p | carletGrayMap p u j = carletGrayMap p v j} =
      #{j : Fin p | carletGrayMap p (u - v) j = 0} := by
    simpa only [sub_eq_zero] using h0
  have h1 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun j : Fin p ↦ carletGrayMap p u j = carletGrayMap p v j)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun j : Fin p ↦ carletGrayMap p (u - v) j = 0)
  simp only [← ne_eq] at h1 h2
  rw [hammingDist, hammingNorm]
  omega

/-- For $p$ prime, Carlet's $p$-ary Gray map `carletGrayMap p` is injective. -/
theorem carletGrayMap_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (carletGrayMap p) := by
  intro u v h
  have hp : p.Prime := Fact.out
  have hhigh_cast : (pAryHigh p u : ZMod p) = (pAryHigh p v : ZMod p) := by
    simpa [carletGrayMap_apply] using congrFun h ⟨0, hp.pos⟩
  have hhigh : pAryHigh p u = pAryHigh p v := by
    rw [← ZMod.val_natCast_of_lt (pAryHigh_lt hp.pos u),
      ← ZMod.val_natCast_of_lt (pAryHigh_lt hp.pos v), hhigh_cast]
  have hlow_cast : (pAryLow p u : ZMod p) = (pAryLow p v : ZMod p) := by
    have h1 := congrFun h ⟨1, hp.one_lt⟩
    simp only [carletGrayMap_apply, Nat.cast_one, one_mul, hhigh_cast] at h1
    exact add_right_cancel h1
  have hlow : pAryLow p u = pAryLow p v := by
    rw [← ZMod.val_natCast_of_lt (pAryLow_lt hp.pos u),
      ← ZMod.val_natCast_of_lt (pAryLow_lt hp.pos v), hlow_cast]
  rw [← pAryLow_add_mul_p hp.pos u, ← pAryLow_add_mul_p hp.pos v, hlow, hhigh]

end CarletGrayIdentities

/-! ### Mixed-alphabet Gray map -/

section MixedGrayMap

/-- Canonical index equivalence identifying `Fin α₁ ⊕ (Fin α₂ × Fin p)` with
`Fin (α₁ + p * α₂)`. -/
def mixedGrayIndexEquiv (p α₁ α₂ : ℕ) :
    Fin α₁ ⊕ (Fin α₂ × Fin p) ≃ Fin (α₁ + p * α₂) :=
  (Equiv.sumCongr (Equiv.refl (Fin α₁))
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm α₂ p)))).trans finSumFinEquiv

/-- Definitional expansion of `Coding.mixedGrayIndexEquiv`. -/
theorem mixedGrayIndexEquiv_def (p α₁ α₂ : ℕ) :
    mixedGrayIndexEquiv p α₁ α₂ =
      (Equiv.sumCongr (Equiv.refl (Fin α₁))
        (finProdFinEquiv.trans (finCongr (Nat.mul_comm α₂ p)))).trans finSumFinEquiv := (rfl)

@[simp, grind =]
theorem mixedGrayIndexEquiv_inl (p α₁ α₂ : ℕ) (i : Fin α₁) :
    (mixedGrayIndexEquiv p α₁ α₂ (Sum.inl i) : ℕ) = i.val := (rfl)

@[simp, grind =]
theorem mixedGrayIndexEquiv_inr (p α₁ α₂ : ℕ) (k : Fin α₂) (j : Fin p) :
    (mixedGrayIndexEquiv p α₁ α₂ (Sum.inr (k, j)) : ℕ) = α₁ + (p * k.val + j.val) := by
  simp [mixedGrayIndexEquiv_def, Nat.add_comm]

/-- Mixed-alphabet Gray map $\Phi \colon \mathbb{Z}_p^{\alpha_1} \times \mathbb{Z}_{p^2}^{\alpha_2}
\to \mathbb{Z}_p^{\alpha_1 + p\alpha_2}$ concatenating $x \in \mathbb{Z}_p^{\alpha_1}$ with
$(\phi(y_0), \dots, \phi(y_{\alpha_2 - 1}))$. -/
def mixedGrayMap (p α₁ α₂ : ℕ)
    (w : (Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2))) :
    Fin (α₁ + p * α₂) → ZMod p :=
  Sum.elim w.1 (fun kj ↦ carletGrayMap p (w.2 kj.1) kj.2) ∘
    (mixedGrayIndexEquiv p α₁ α₂).symm

/-- Definitional expansion of `Coding.mixedGrayMap`. -/
theorem mixedGrayMap_def (p α₁ α₂ : ℕ)
    (w : (Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2))) :
    mixedGrayMap p α₁ α₂ w =
      Sum.elim w.1 (fun kj ↦ carletGrayMap p (w.2 kj.1) kj.2) ∘
        (mixedGrayIndexEquiv p α₁ α₂).symm := (rfl)

@[simp, grind =]
theorem mixedGrayMap_inl (p α₁ α₂ : ℕ)
    (w : (Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2))) (i : Fin α₁) :
    mixedGrayMap p α₁ α₂ w (mixedGrayIndexEquiv p α₁ α₂ (Sum.inl i)) = w.1 i := by
  simp [mixedGrayMap_def]

@[simp, grind =]
theorem mixedGrayMap_inr (p α₁ α₂ : ℕ)
    (w : (Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2))) (k : Fin α₂) (j : Fin p) :
    mixedGrayMap p α₁ α₂ w (mixedGrayIndexEquiv p α₁ α₂ (Sum.inr (k, j))) =
      carletGrayMap p (w.2 k) j := by
  simp [mixedGrayMap_def]

@[simp]
theorem mixedGrayMap_zero (p α₁ α₂ : ℕ) :
    mixedGrayMap p α₁ α₂ 0 = 0 := by
  ext idx
  obtain ⟨x, rfl⟩ := (mixedGrayIndexEquiv p α₁ α₂).surjective idx
  rcases x with i | ⟨k, j⟩ <;> simp

/-- For $p$ prime, the mixed-alphabet Gray map `mixedGrayMap p α₁ α₂` is injective. -/
theorem mixedGrayMap_injective (p α₁ α₂ : ℕ) [Fact p.Prime] :
    Function.Injective (mixedGrayMap p α₁ α₂) := by
  intro w w' h
  ext i
  · have hi := congrFun h (mixedGrayIndexEquiv p α₁ α₂ (Sum.inl i))
    simpa using hi
  · apply carletGrayMap_injective p
    ext j
    have hkj := congrFun h (mixedGrayIndexEquiv p α₁ α₂ (Sum.inr (i, j)))
    simpa using hkj

/-- Adding `(fun _ ↦ lam, fun _ ↦ (lam.val : ZMod (p ^ 2)) * p)` shifts every coordinate of
`mixedGrayMap p α₁ α₂ w` by `lam`. -/
theorem mixedGrayMap_add_const_shift {p α₁ α₂ : ℕ} [Fact p.Prime]
    (w : (Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2))) (lam : ZMod p) :
    mixedGrayMap p α₁ α₂
        (w + (fun _ ↦ lam, fun _ ↦ (lam.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)))) =
      mixedGrayMap p α₁ α₂ w + fun _ ↦ lam := by
  ext idx
  obtain ⟨x, rfl⟩ := (mixedGrayIndexEquiv p α₁ α₂).surjective idx
  rcases x with i | ⟨k, j⟩
  · simp
  · simp only [mixedGrayMap_inr, Prod.snd_add, Pi.add_apply, carletGrayMap_add_nat_mul_p]

end MixedGrayMap

/-! ### Homogeneous weight, distance, and mixed Gray isometry -/

section HomogeneousMetric

/-- The homogeneous weight $\mathrm{wt}^*(u)$ on $\mathbb{Z}_{p^2}$: $0$ if $u = 0$, $p$ if
$u \in p\mathbb{Z}_{p^2} \setminus \{0\}$, and $p - 1$ otherwise. -/
def homogeneousWeight (p : ℕ) (u : ZMod (p ^ 2)) : ℕ :=
  if u = 0 then 0 else if u.val % p = 0 then p else p - 1

/-- Definitional expansion of `Coding.homogeneousWeight`. -/
theorem homogeneousWeight_def (p : ℕ) (u : ZMod (p ^ 2)) :
    homogeneousWeight p u =
      if u = 0 then 0 else if u.val % p = 0 then p else p - 1 := (rfl)

@[simp]
theorem homogeneousWeight_zero (p : ℕ) :
    homogeneousWeight p 0 = 0 := by
  simp [homogeneousWeight_def]

/-- Negation preserves the homogeneous weight on $\mathbb{Z}_{p^2}$. -/
theorem homogeneousWeight_neg (p : ℕ) (u : ZMod (p ^ 2)) :
    homogeneousWeight p (-u) = homogeneousWeight p u := by
  by_cases hu : u = 0
  · subst hu; simp
  have hneg : -u ≠ 0 := neg_ne_zero.mpr hu
  have hmod : (-u).val % p = 0 ↔ u.val % p = 0 := by
    rcases eq_or_ne p 0 with rfl | hp
    · simp [ZMod.val_neg']
    · have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp⟩
      have hsum : ((u.val + (-u).val : ℕ) : ZMod (p ^ 2)) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_neg_cancel]
      have hdvd2 : p ^ 2 ∣ u.val + (-u).val :=
        (ZMod.natCast_eq_zero_iff (u.val + (-u).val) (p ^ 2)).mp hsum
      have hdvd : p ∣ u.val + (-u).val :=
        dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hdvd2
      rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero]
      exact ⟨fun h ↦ (Nat.dvd_add_left h).mp hdvd, fun h ↦ (Nat.dvd_add_right h).mp hdvd⟩
  simp only [homogeneousWeight_def, hu, hneg, ↓reduceIte, hmod]

/-- For $p$ prime, `homogeneousWeight p u = 0` if and only if `u = 0`. -/
theorem homogeneousWeight_eq_zero_iff {p : ℕ} [Fact p.Prime] (u : ZMod (p ^ 2)) :
    homogeneousWeight p u = 0 ↔ u = 0 := by
  have hp : p.Prime := Fact.out
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ homogeneousWeight_zero p⟩
  by_contra hu
  simp only [homogeneousWeight_def, hu, ↓reduceIte] at h
  split_ifs at h
  · exact hp.ne_zero h
  · have h1 : 1 < p := hp.one_lt
    omega

/-- The homogeneous weight $\mathrm{wt}^*(y) = \sum_k \mathrm{wt}^*(y_k)$ on
$\mathbb{Z}_{p^2}^n$. -/
def vecHomogeneousWeight (p n : ℕ) (y : Fin n → ZMod (p ^ 2)) : ℕ :=
  ∑ k, homogeneousWeight p (y k)

/-- Definitional expansion of `Coding.vecHomogeneousWeight`. -/
theorem vecHomogeneousWeight_def (p n : ℕ) (y : Fin n → ZMod (p ^ 2)) :
    vecHomogeneousWeight p n y = ∑ k, homogeneousWeight p (y k) := (rfl)

@[simp]
theorem vecHomogeneousWeight_zero (p n : ℕ) :
    vecHomogeneousWeight p n 0 = 0 := by
  simp [vecHomogeneousWeight_def]

/-- The homogeneous distance $d^*(y, y') = \sum_k \mathrm{wt}^*(y_k - y'_k)$ on
$\mathbb{Z}_{p^2}^n$. -/
def vecHomogeneousDist (p n : ℕ) (y y' : Fin n → ZMod (p ^ 2)) : ℕ :=
  ∑ k, homogeneousWeight p (y k - y' k)

/-- Definitional expansion of `Coding.vecHomogeneousDist`. -/
theorem vecHomogeneousDist_def (p n : ℕ) (y y' : Fin n → ZMod (p ^ 2)) :
    vecHomogeneousDist p n y y' = ∑ k, homogeneousWeight p (y k - y' k) := (rfl)

@[simp]
theorem vecHomogeneousDist_self (p n : ℕ) (y : Fin n → ZMod (p ^ 2)) :
    vecHomogeneousDist p n y y = 0 := by
  simp [vecHomogeneousDist_def]

/-- The mixed-alphabet homogeneous weight
$\mathrm{wt}^*(x, y) = \mathrm{wt}_{\mathrm{H}}(x) + \mathrm{wt}^*(y)$ on
$\mathbb{Z}_p^{\alpha_1} \times \mathbb{Z}_{p^2}^{\alpha_2}$. -/
def mixedHomogeneousWeight (p α₁ α₂ : ℕ)
    (w : (Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2))) : ℕ :=
  hammingNorm w.1 + vecHomogeneousWeight p α₂ w.2

/-- Definitional expansion of `Coding.mixedHomogeneousWeight`. -/
theorem mixedHomogeneousWeight_def (p α₁ α₂ : ℕ)
    (w : (Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2))) :
    mixedHomogeneousWeight p α₁ α₂ w = hammingNorm w.1 + vecHomogeneousWeight p α₂ w.2 := (rfl)

@[simp]
theorem mixedHomogeneousWeight_zero (p α₁ α₂ : ℕ) :
    mixedHomogeneousWeight p α₁ α₂ 0 = 0 := by
  simp [mixedHomogeneousWeight_def]

/-- For $p$ prime, `mixedHomogeneousWeight p α₁ α₂ w = 0` if and only if `w = 0`. -/
theorem mixedHomogeneousWeight_eq_zero_iff {p α₁ α₂ : ℕ} [Fact p.Prime]
    (w : (Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2))) :
    mixedHomogeneousWeight p α₁ α₂ w = 0 ↔ w = 0 := by
  rw [mixedHomogeneousWeight_def, Nat.add_eq_zero_iff, hammingNorm_eq_zero,
    vecHomogeneousWeight_def, Finset.sum_eq_zero_iff]
  simp [homogeneousWeight_eq_zero_iff, Prod.ext_iff, funext_iff]

/-- The mixed-alphabet homogeneous distance
$d^*((x, y), (x', y')) = d_{\mathrm{H}}(x, x') + d^*(y, y')$ on
$\mathbb{Z}_p^{\alpha_1} \times \mathbb{Z}_{p^2}^{\alpha_2}$. -/
def mixedHomogeneousDist (p α₁ α₂ : ℕ)
    (w w' : (Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2))) : ℕ :=
  hammingDist w.1 w'.1 + vecHomogeneousDist p α₂ w.2 w'.2

/-- Definitional expansion of `Coding.mixedHomogeneousDist`. -/
theorem mixedHomogeneousDist_def (p α₁ α₂ : ℕ)
    (w w' : (Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2))) :
    mixedHomogeneousDist p α₁ α₂ w w' =
      hammingDist w.1 w'.1 + vecHomogeneousDist p α₂ w.2 w'.2 := (rfl)

@[simp]
theorem mixedHomogeneousDist_self (p α₁ α₂ : ℕ)
    (w : (Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2))) :
    mixedHomogeneousDist p α₁ α₂ w w = 0 := by
  simp [mixedHomogeneousDist_def]

/-- Mixed-alphabet homogeneous distance equals the homogeneous weight of the difference:
$d^*(\mathbf{u}, \mathbf{v}) = \mathrm{wt}^*(\mathbf{u} - \mathbf{v})$. -/
theorem mixedHomogeneousDist_eq_mixedHomogeneousWeight_sub (p α₁ α₂ : ℕ)
    (w w' : (Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2))) :
    mixedHomogeneousDist p α₁ α₂ w w' = mixedHomogeneousWeight p α₁ α₂ (w - w') := by
  rw [mixedHomogeneousDist_def, mixedHomogeneousWeight_def, hammingDist_comm,
    hammingDist_eq_hammingNorm, ← sub_eq_neg_add, vecHomogeneousDist_def,
    vecHomogeneousWeight_def]
  rfl

/-- For $p$ prime, Carlet's $p$-ary Gray map preserves weight:
$\mathrm{wt}_{\mathrm{H}}(\phi(u)) = \mathrm{wt}^*(u)$. -/
theorem hammingNorm_carletGrayMap {p : ℕ} [Fact p.Prime] (u : ZMod (p ^ 2)) :
    hammingNorm (carletGrayMap p u) = homogeneousWeight p u := by
  have hp : p.Prime := Fact.out
  by_cases hu : u = 0
  · subst hu; simp
  simp only [homogeneousWeight_def, hu, ↓reduceIte]
  split_ifs with hmod
  · obtain ⟨lam, hlam⟩ := exists_eq_mul_p_of_mod_eq_zero hp.pos hmod
    have hlam0 : lam ≠ 0 := by
      rintro rfl
      simp only [ZMod.val_zero, Nat.cast_zero, zero_mul] at hlam
      exact hu hlam
    have hconst : carletGrayMap p u = fun _ ↦ lam := by
      rw [hlam]
      simpa using carletGrayMap_add_mul_p 0 lam
    rw [hammingNorm, hconst]
    have hfilt : (Finset.univ.filter fun _ : Fin p ↦ lam ≠ 0) = Finset.univ := by
      ext j
      simp [hlam0]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  · have hb : Function.Bijective (fun j : Fin p ↦ carletGrayMap p u j) := by
      have h0 : (u - 0).val % p ≠ 0 := by simpa using hmod
      simpa [carletGrayMap_zero] using bijective_sub_carletGrayMap_of_not_dvd h0
    have hzero : #{j : Fin p | carletGrayMap p u j = 0} = 1 :=
      card_filter_eq_of_bijective hb 0
    have hsum := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (fun j : Fin p ↦ carletGrayMap p u j = 0)
    simp only [← ne_eq] at hsum
    rw [Finset.card_univ, Fintype.card_fin, hzero] at hsum
    rw [hammingNorm]
    omega

/-- For $p$ prime, Carlet's $p$-ary Gray map is an isometry from $(\mathbb{Z}_{p^2}, d^*)$ to
$(\mathbb{Z}_p^p, d_{\mathrm{H}})$: $d_{\mathrm{H}}(\phi(u), \phi(v)) = \mathrm{wt}^*(u - v)$. -/
theorem hammingDist_carletGrayMap_eq {p : ℕ} [Fact p.Prime] (u v : ZMod (p ^ 2)) :
    hammingDist (carletGrayMap p u) (carletGrayMap p v) = homogeneousWeight p (u - v) := by
  rw [hammingDist_carletGrayMap, hammingNorm_carletGrayMap]

/-- For $p$ prime, the mixed-alphabet Gray map preserves weight:
$\mathrm{wt}_{\mathrm{H}}(\Phi(\mathbf{u})) = \mathrm{wt}^*(\mathbf{u})$. -/
theorem hammingNorm_mixedGrayMap {p α₁ α₂ : ℕ} [Fact p.Prime]
    (w : (Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2))) :
    hammingNorm (mixedGrayMap p α₁ α₂ w) = mixedHomogeneousWeight p α₁ α₂ w := by
  classical
  rw [hammingNorm, Finset.card_filter]
  rw [← Equiv.sum_comp (mixedGrayIndexEquiv p α₁ α₂)
    (fun idx : Fin (α₁ + p * α₂) ↦ if mixedGrayMap p α₁ α₂ w idx ≠ 0 then 1 else 0)]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [mixedGrayMap_inl, mixedGrayMap_inr]
  have h1 : (∑ i : Fin α₁, if w.1 i ≠ 0 then 1 else 0) = hammingNorm w.1 := by
    rw [hammingNorm, Finset.card_filter]
  have h2 : (∑ k : Fin α₂, ∑ j : Fin p, if carletGrayMap p (w.2 k) j ≠ 0 then 1 else 0) =
      ∑ k : Fin α₂, hammingNorm (carletGrayMap p (w.2 k)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hammingNorm, Finset.card_filter]
  rw [h1, h2]
  simp_rw [hammingNorm_carletGrayMap]
  rfl

/-- For $p$ prime, the mixed-alphabet Gray map is an isometry from
$(\mathbb{Z}_p^{\alpha_1} \times \mathbb{Z}_{p^2}^{\alpha_2}, d^*)$ to
$(\mathbb{Z}_p^{\alpha_1 + p\alpha_2}, d_{\mathrm{H}})$:
$d_{\mathrm{H}}(\Phi(\mathbf{u}), \Phi(\mathbf{v})) = d^*(\mathbf{u}, \mathbf{v})$. -/
theorem hammingDist_mixedGrayMap {p α₁ α₂ : ℕ} [Fact p.Prime]
    (w w' : (Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2))) :
    hammingDist (mixedGrayMap p α₁ α₂ w) (mixedGrayMap p α₁ α₂ w') =
      mixedHomogeneousDist p α₁ α₂ w w' := by
  classical
  rw [hammingDist, Finset.card_filter]
  rw [← Equiv.sum_comp (mixedGrayIndexEquiv p α₁ α₂)
    (fun idx : Fin (α₁ + p * α₂) ↦
      if mixedGrayMap p α₁ α₂ w idx ≠ mixedGrayMap p α₁ α₂ w' idx then 1 else 0)]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [mixedGrayMap_inl, mixedGrayMap_inr]
  have h1 : (∑ i : Fin α₁, if w.1 i ≠ w'.1 i then 1 else 0) = hammingDist w.1 w'.1 := by
    rw [hammingDist, Finset.card_filter]
  have h2 : (∑ k : Fin α₂, ∑ j : Fin p,
      if carletGrayMap p (w.2 k) j ≠ carletGrayMap p (w'.2 k) j then 1 else 0) =
      ∑ k : Fin α₂, hammingDist (carletGrayMap p (w.2 k)) (carletGrayMap p (w'.2 k)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hammingDist, Finset.card_filter]
  rw [h1, h2]
  simp_rw [hammingDist_carletGrayMap_eq]
  rfl

private lemma hammingDist_mixedGrayMap_coe_sub {p α₁ α₂ : ℕ} [Fact p.Prime]
    (C : AddSubgroup ((Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2))))
    (u v : C) :
    hammingDist (mixedGrayMap p α₁ α₂ u.val) (mixedGrayMap p α₁ α₂ v.val) =
      hammingNorm (mixedGrayMap p α₁ α₂ (u - v).val) := by
  rw [AddSubgroup.coe_sub, hammingDist_mixedGrayMap,
    mixedHomogeneousDist_eq_mixedHomogeneousWeight_sub, hammingNorm_mixedGrayMap]

/-- Distance invariance of the mixed-alphabet Gray image of an additive subgroup: for
$\mathbf{u}, \mathbf{v} \in \mathcal{C}$,
$d_{\mathrm{H}}(\Phi(\mathbf{u}), \Phi(\mathbf{v})) =
\mathrm{wt}_{\mathrm{H}}(\Phi(\mathbf{u} - \mathbf{v}))$. -/
theorem hammingDist_mixedGrayMap_mem_sub {p α₁ α₂ : ℕ} [Fact p.Prime]
    (C : AddSubgroup ((Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2))))
    {w w' : (Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2))}
    (hw : w ∈ C) (hw' : w' ∈ C) :
    hammingDist (mixedGrayMap p α₁ α₂ w) (mixedGrayMap p α₁ α₂ w') =
      hammingNorm (mixedGrayMap p α₁ α₂ (w - w')) :=
  hammingDist_mixedGrayMap_coe_sub C ⟨w, hw⟩ ⟨w', hw'⟩

/-- The minimum Hamming distance of the mixed-alphabet Gray image $\Phi(\mathcal{C})$ of a
nontrivial additive subgroup $\mathcal{C} \le \mathbb{Z}_p^{\alpha_1} \times
\mathbb{Z}_{p^2}^{\alpha_2}$ equals the minimum nonzero homogeneous weight in $\mathcal{C}$. -/
theorem hammingMinDist_image_mixedGrayMap {p α₁ α₂ : ℕ} [Fact p.Prime]
    (C : AddSubgroup ((Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2))))
    (hC : (C : Set ((Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2)))).Nontrivial) :
    Set.hammingMinDist
        (mixedGrayMap p α₁ α₂ '' (C : Set ((Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2))))) =
      sInf {d | ∃ w ∈ C, w ≠ 0 ∧ mixedHomogeneousWeight p α₁ α₂ w = d} := by
  classical
  let S : Set (Fin (α₁ + p * α₂) → ZMod p) :=
    mixedGrayMap p α₁ α₂ '' (C : Set ((Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2))))
  let T : Set ℕ := {d | ∃ w ∈ C, w ≠ 0 ∧ mixedHomogeneousWeight p α₁ α₂ w = d}
  have hS : S.Nontrivial := hC.image (mixedGrayMap_injective p α₁ α₂)
  apply le_antisymm
  · obtain ⟨u, hu, v, hv, huv⟩ := hC
    have hTne : T.Nonempty :=
      ⟨mixedHomogeneousWeight p α₁ α₂ (u - v), u - v, C.sub_mem hu hv, sub_ne_zero.mpr huv, rfl⟩
    refine le_csInf hTne ?_
    rintro d ⟨w, hw, hw0, rfl⟩
    have hle := Set.hammingMinDist_le (C := S)
      (Set.mem_image_of_mem _ hw) (Set.mem_image_of_mem _ C.zero_mem)
      ((mixedGrayMap_injective p α₁ α₂).ne hw0)
    rwa [hammingDist_mixedGrayMap, mixedHomogeneousDist_eq_mixedHomogeneousWeight_sub,
      sub_zero] at hle
  · obtain ⟨x, hx, y, hy, hxy, hmin⟩ := Set.exists_hammingDist_eq_hammingMinDist hS
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    refine Nat.sInf_le ⟨u - v, C.sub_mem hu hv, fun h0 ↦ hxy (congrArg _ (sub_eq_zero.mp h0)), ?_⟩
    rw [← mixedHomogeneousDist_eq_mixedHomogeneousWeight_sub, ← hammingDist_mixedGrayMap, hmin]

end HomogeneousMetric

/-! ### Concrete benchmark witnesses -/

section ConcreteWitnesses

/-- Quaternary Gray map witness on $\mathbb{Z}_4$ ($p = 2$):
$\phi(0) = (0, 0)$, $\phi(1) = (0, 1)$, $\phi(2) = (1, 1)$, $\phi(3) = (1, 0)$. -/
theorem carletGrayMap_two_witness :
    carletGrayMap 2 0 = ![0, 0] ∧ carletGrayMap 2 1 = ![0, 1] ∧
      carletGrayMap 2 2 = ![1, 1] ∧ carletGrayMap 2 3 = ![1, 0] := by
  decide

/-- Ternary Gray map and homogeneous weight witness on $\mathbb{Z}_9$ ($p = 3$):
$\phi(4) = (1, 2, 0)$ and $\mathrm{wt}^*(4) = 2$. -/
theorem carletGrayMap_three_witness :
    carletGrayMap 3 4 = ![1, 2, 0] ∧ homogeneousWeight 3 4 = 2 := by
  decide

/-- Mixed-alphabet homogeneous distance witness on $\mathbb{Z}_2^1 \times \mathbb{Z}_4^1$:
$d_{\mathrm{H}}(\Phi(1, 2), \Phi(0, 1)) = 2$. -/
theorem mixedGrayMap_two_one_one_witness :
    hammingDist (mixedGrayMap 2 1 1 (fun _ ↦ 1, fun _ ↦ 2))
      (mixedGrayMap 2 1 1 (fun _ ↦ 0, fun _ ↦ 1)) = 2 := by
  decide

end ConcreteWitnesses

end Coding
