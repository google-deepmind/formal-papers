/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Euclidean.PermutohedralLattice.Basic
public import PaperLib.NumberTheory.GeometryOfNumbers.VoronoiCovering
public import Mathlib.Data.ZMod.Units
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.LinearAlgebra.Matrix.Cartan.Classical

/-!
# Covolumes, Voronoi Cell Volume, and Extended Cyclic Permutations for $A^*_d$

Exact covolumes of the root lattice $A_d$ and its dual permutohedral lattice $A^*_d$ in the
zero-sum hyperplane $H_d$, the $d$-dimensional Euclidean volume and homothety scaling law of the
closed Voronoi cell of $A^*_d$, and the group of extended cyclic coordinate permutations on
`Fin d`.

## Main declarations

- **Covolumes of $A_d$ and $A^*_d$**: `Euclidean.gram_rootLatticeABasis`,
  `Euclidean.covolume_rootLatticeA`, `Euclidean.covolume_permutohedralLattice`.
- **Voronoi cell volume of $A^*_d$**: `Euclidean.volume_voronoiCell_permutohedralLattice`,
  `Euclidean.volume_voronoiCell_permutohedralLattice_pred`,
  `Euclidean.ennreal_volume_voronoiCell_permutohedralLattice`,
  `Euclidean.volume_smul_voronoiCell_permutohedralLattice`.
- **Extended cyclic permutations**: `Euclidean.extendedCyclicPerm`,
  `Euclidean.extendedCyclicPerm_def`, `Euclidean.extendedCyclicPerm_apply`,
  `Euclidean.val_extendedCyclicPerm_apply`, `Euclidean.extendedCyclicPerm_congr`,
  `Euclidean.extendedCyclicPerm_mul`, `Euclidean.extendedCyclicPerm_one_zero`,
  `Euclidean.extendedCyclicPerm_inv`, `Euclidean.extendedCyclicPerm_inv_of_modEq`.

## References

* Jan Kristian Haugland, *A generalization of the hexastix arrangement to higher dimensions*,
  arXiv:2408.07112 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Euclidean

open Finset MeasureTheory Module Submodule
open scoped EuclideanSpace Pointwise RealInnerProductSpace

/-! ### 1. Covolumes of $A_d$ and $A^*_d$ -/

section Covolumes

private lemma sum_ite_one_mul_ite_one {n : ℕ} (p q : Fin n) :
    ∑ k : Fin n, (if k = p then (1 : ℝ) else 0) * (if k = q then 1 else 0) =
      if p = q then 1 else 0 := by
  rw [Finset.sum_eq_single p]
  · simp
  · intro k _ hkp
    simp [hkp]
  · simp

/-- The Gram matrix of the simple-root basis `Euclidean.rootLatticeABasis d` of $A_d$ equals the
type-$A_d$ Cartan matrix cast to `ℝ`. -/
theorem gram_rootLatticeABasis (d : ℕ) :
    Matrix.gram ℝ (fun i : Fin d ↦ (rootLatticeABasis d i : zeroSumHyperplane d)) =
      (CartanMatrix.A d).map Int.cast := by
  ext i j
  rw [Matrix.gram_apply, coe_rootLatticeABasis_apply, coe_rootLatticeABasis_apply,
    Matrix.map_apply, CartanMatrix.A, Matrix.of_apply]
  change ⟪(rootLatticeASimpleRoot d i : EuclideanSpace ℝ (Fin (d + 1))),
    (rootLatticeASimpleRoot d j : EuclideanSpace ℝ (Fin (d + 1)))⟫ = _
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, coe_rootLatticeASimpleRoot_apply]
  have hterm : ∀ k : Fin (d + 1),
      ((if k = j.castSucc then (1 : ℝ) else 0) - (if k = j.succ then 1 else 0)) *
        ((if k = i.castSucc then 1 else 0) - (if k = i.succ then 1 else 0)) =
      (if k = j.castSucc then (1 : ℝ) else 0) * (if k = i.castSucc then 1 else 0) -
        (if k = j.castSucc then (1 : ℝ) else 0) * (if k = i.succ then 1 else 0) -
        (if k = j.succ then (1 : ℝ) else 0) * (if k = i.castSucc then 1 else 0) +
        (if k = j.succ then (1 : ℝ) else 0) * (if k = i.succ then 1 else 0) := fun k ↦ by
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, sum_ite_one_mul_ite_one, sum_ite_one_mul_ite_one,
    sum_ite_one_mul_ite_one, sum_ite_one_mul_ite_one]
  have h1 : j.castSucc = i.castSucc ↔ i = j := by
    simp only [Fin.ext_iff, Fin.val_castSucc]
    omega
  have h2 : j.succ = i.succ ↔ i = j := by
    simp only [Fin.ext_iff, Fin.val_succ]
    omega
  have h3 : j.castSucc = i.succ ↔ i.val + 1 = j.val := by
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    omega
  have h4 : j.succ = i.castSucc ↔ j.val + 1 = i.val := by
    simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  simp only [h1, h2, h3, h4]
  by_cases hij : i = j
  · subst hij
    have hlt : ¬ (i.val + 1 = i.val) := by omega
    simp only [↓reduceIte, hlt, sub_zero]
    norm_num
  · simp only [hij, ↓reduceIte, zero_sub, add_zero]
    by_cases hij1 : i.val + 1 = j.val
    · have hji1 : ¬ (j.val + 1 = i.val) := by omega
      simp [hij1, hji1]
    · by_cases hji1 : j.val + 1 = i.val
      · simp [hij1, hji1]
      · simp [hij1, hji1]

/-- The covolume of the root lattice $A_d$ in `Euclidean.zeroSumHyperplane d` equals
`Real.sqrt ((d : ℝ) + 1)`. -/
@[simp]
theorem covolume_rootLatticeA (d : ℕ) :
    ZLattice.covolume (rootLatticeA d) = Real.sqrt ((d : ℝ) + 1) := by
  have hsq : ZLattice.covolume (rootLatticeA d) ^ 2 = (d : ℝ) + 1 := by
    have hmap : (CartanMatrix.A d).map (Int.cast : ℤ → ℝ) =
        (Int.castRingHom ℝ).mapMatrix (CartanMatrix.A d) := rfl
    rw [ZLattice.covolume_sq_eq_det_gram (rootLatticeA d) (rootLatticeABasis d),
      gram_rootLatticeABasis, hmap, ← RingHom.map_det, CartanMatrix.A_det]
    simp
  rw [← Real.sqrt_sq (ZLattice.covolume_pos (rootLatticeA d) volume).le, hsq]

/-- The covolume of the permutohedral lattice $A^*_d$ in `Euclidean.zeroSumHyperplane d` equals
`(Real.sqrt ((d : ℝ) + 1))⁻¹`. -/
@[simp]
theorem covolume_permutohedralLattice (d : ℕ) :
    ZLattice.covolume (permutohedralLattice d) = (Real.sqrt ((d : ℝ) + 1))⁻¹ := by
  rw [permutohedralLattice_def, ZLattice.covolume_dual, covolume_rootLatticeA]

end Covolumes

/-! ### 2. Volume and scaling law of the Voronoi cell of $A^*_d$ -/

section VoronoiVolume

/-- The $d$-dimensional Euclidean volume of the closed Voronoi cell of $A^*_d$ equals
`1 / Real.sqrt ((d : ℝ) + 1)`. -/
@[simp]
theorem volume_voronoiCell_permutohedralLattice (d : ℕ) :
    volume.real (ZLattice.voronoiCell (permutohedralLattice d)) =
      1 / Real.sqrt ((d : ℝ) + 1) := by
  rw [ZLattice.volume_voronoiCell_eq_covolume (permutohedralLattice d),
    covolume_permutohedralLattice, one_div]

/-- For positive `n`, the $(n - 1)$-dimensional Euclidean volume of the closed Voronoi cell of
$A^*_{n-1}$ equals `1 / Real.sqrt (n : ℝ)`. -/
theorem volume_voronoiCell_permutohedralLattice_pred (n : ℕ) [NeZero n] :
    volume.real (ZLattice.voronoiCell (permutohedralLattice (n - 1))) =
      1 / Real.sqrt (n : ℝ) := by
  have hn : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (NeZero.pos n)
  rw [volume_voronoiCell_permutohedralLattice, hn]

/-- The `ENNReal` volume of the closed Voronoi cell of $A^*_d$ equals
`ENNReal.ofReal (1 / Real.sqrt ((d : ℝ) + 1))`. -/
theorem ennreal_volume_voronoiCell_permutohedralLattice (d : ℕ) :
    volume (ZLattice.voronoiCell (permutohedralLattice d)) =
      ENNReal.ofReal (1 / Real.sqrt ((d : ℝ) + 1)) := by
  have hne : volume (ZLattice.voronoiCell (permutohedralLattice d)) ≠ ⊤ :=
    (ZLattice.isCompact_voronoiCell (permutohedralLattice d)).measure_lt_top.ne
  rw [← ENNReal.ofReal_toReal hne, ← measureReal_def,
    volume_voronoiCell_permutohedralLattice]

/-- Homothety scaling law for the closed Voronoi cell of $A^*_d$: for `0 ≤ c`, scaling by `c`
multiplies the $d$-dimensional volume by `c ^ d`. -/
theorem volume_smul_voronoiCell_permutohedralLattice (d : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    volume.real (c • ZLattice.voronoiCell (permutohedralLattice d)) =
      c ^ d / Real.sqrt ((d : ℝ) + 1) := by
  rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume hc, finrank_zeroSumHyperplane,
    ennreal_volume_voronoiCell_permutohedralLattice, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hc d), ENNReal.toReal_ofReal (by positivity)]
  ring

end VoronoiVolume

/-! ### 3. Extended cyclic permutations on `Fin d` -/

section ExtendedCyclicPerm

private def extendedCyclicFun (d : ℕ) (a b : ℤ) (i : Fin d) : Fin d :=
  ⟨Int.natMod (a * ((i : ℕ) + 1) + b - 1) d, Int.natMod_lt (Fin.pos i).ne'⟩

private lemma extendedCyclicFun_congr {d : ℕ} {a₁ a₂ b₁ b₂ : ℤ}
    (ha : a₁ % (d : ℤ) = a₂ % (d : ℤ)) (hb : b₁ % (d : ℤ) = b₂ % (d : ℤ)) (i : Fin d) :
    extendedCyclicFun d a₁ b₁ i = extendedCyclicFun d a₂ b₂ i := by
  ext
  simp only [extendedCyclicFun, Int.natMod]
  congr 1
  rw [Int.sub_emod, Int.add_emod, Int.mul_emod a₁, ha, hb,
    ← Int.mul_emod a₂, ← Int.add_emod, ← Int.sub_emod]

private lemma extendedCyclicFun_comp (d : ℕ) (a₁ b₁ a₂ b₂ : ℤ) (i : Fin d) :
    extendedCyclicFun d a₁ b₁ (extendedCyclicFun d a₂ b₂ i) =
      extendedCyclicFun d (a₁ * a₂) (a₁ * b₂ + b₁) i := by
  ext
  simp only [extendedCyclicFun, Int.natMod]
  congr 1
  have hd : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos i).ne'
  set u : ℤ := a₂ * ((i : ℕ) + 1) + b₂ - 1
  have hu_nonneg : 0 ≤ u % (d : ℤ) := Int.emod_nonneg u hd
  rw [Int.toNat_of_nonneg hu_nonneg]
  have hdiv : u % (d : ℤ) + (d : ℤ) * (u / (d : ℤ)) = u := Int.emod_add_mul_ediv u d
  have heq : a₁ * (u % (d : ℤ) + 1) + b₁ - 1 + (a₁ * (u / (d : ℤ))) * (d : ℤ) =
      (a₁ * a₂) * ((i : ℕ) + 1) + (a₁ * b₂ + b₁) - 1 := by
    calc a₁ * (u % (d : ℤ) + 1) + b₁ - 1 + (a₁ * (u / (d : ℤ))) * (d : ℤ)
        = a₁ * (u % (d : ℤ) + (d : ℤ) * (u / (d : ℤ)) + 1) + b₁ - 1 := by ring
      _ = a₁ * (u + 1) + b₁ - 1 := by rw [hdiv]
      _ = (a₁ * a₂) * ((i : ℕ) + 1) + (a₁ * b₂ + b₁) - 1 := by simp only [u]; ring
  rw [← heq, Int.add_mul_emod_self_right]

private lemma extendedCyclicFun_one_zero (d : ℕ) (i : Fin d) :
    extendedCyclicFun d 1 0 i = i := by
  ext
  simp only [extendedCyclicFun, Int.natMod, one_mul, add_zero, add_sub_cancel_right]
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 i.isLt), Int.toNat_natCast]

private lemma mul_inv_val_emod {d : ℕ} (hd : d ≠ 0) (a : ℤ) (ha : Nat.Coprime a.natAbs d) :
    (a * (((a : ZMod d)⁻¹).val : ℤ)) % (d : ℤ) = 1 % (d : ℤ) := by
  have : NeZero d := ⟨hd⟩
  have hz : ((a * (((a : ZMod d)⁻¹).val : ℤ) : ℤ) : ZMod d) = ((1 : ℤ) : ZMod d) := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.intCast_mul_inv_eq_one (Int.isCoprime_iff_gcd_eq_one.2 ha), Int.cast_one]
  have hcast := congrArg (ZMod.cast : ZMod d → ℤ) hz
  rw [ZMod.coe_intCast, ZMod.coe_intCast] at hcast
  exact hcast

private lemma extendedCyclicFun_left_inv (d : ℕ) (a b : ℤ) (ha : Nat.Coprime a.natAbs d)
    (i : Fin d) :
    extendedCyclicFun d (((a : ZMod d)⁻¹).val : ℤ) (-(((a : ZMod d)⁻¹).val : ℤ) * b)
      (extendedCyclicFun d a b i) = i := by
  let a' : ℤ := (((a : ZMod d)⁻¹).val : ℤ)
  rw [extendedCyclicFun_comp]
  have ha_mul : (a' * a) % (d : ℤ) = 1 % (d : ℤ) := by
    rw [mul_comm]
    exact mul_inv_val_emod (Fin.pos i).ne' a ha
  have hb_zero : a' * b + -a' * b = 0 := by ring
  rw [hb_zero, extendedCyclicFun_congr ha_mul rfl, extendedCyclicFun_one_zero]

private lemma extendedCyclicFun_right_inv (d : ℕ) (a b : ℤ) (ha : Nat.Coprime a.natAbs d)
    (i : Fin d) :
    extendedCyclicFun d a b
      (extendedCyclicFun d (((a : ZMod d)⁻¹).val : ℤ) (-(((a : ZMod d)⁻¹).val : ℤ) * b) i) =
      i := by
  let a' : ℤ := (((a : ZMod d)⁻¹).val : ℤ)
  rw [extendedCyclicFun_comp]
  have ha_mul : (a * a') % (d : ℤ) = 1 % (d : ℤ) :=
    mul_inv_val_emod (Fin.pos i).ne' a ha
  have hb_mod : (a * (-a' * b) + b) % (d : ℤ) = (0 : ℤ) % (d : ℤ) := by
    have hrew : a * (-a' * b) + b = (1 - a * a') * b := by ring
    rw [hrew, Int.mul_emod, Int.sub_emod, ha_mul, ← Int.sub_emod, sub_self, Int.zero_emod,
      zero_mul, Int.zero_emod]
  rw [extendedCyclicFun_congr ha_mul hb_mod, extendedCyclicFun_one_zero]

/-- The extended cyclic permutation on `Fin d` associated with integers `a, b` where `a` is
coprime to `d`. In 1-based indexing `1, ..., d`, it sends index `k` to the representative of
`a * k + b` modulo `d`. -/
def extendedCyclicPerm (d : ℕ) (a b : ℤ) (ha : Nat.Coprime a.natAbs d) :
    Equiv.Perm (Fin d) where
  toFun := extendedCyclicFun d a b
  invFun :=
    extendedCyclicFun d (((a : ZMod d)⁻¹).val : ℤ) (-(((a : ZMod d)⁻¹).val : ℤ) * b)
  left_inv := extendedCyclicFun_left_inv d a b ha
  right_inv := extendedCyclicFun_right_inv d a b ha

/-- Definitional characterization of `Euclidean.extendedCyclicPerm`. -/
theorem extendedCyclicPerm_def (d : ℕ) (a b : ℤ) (ha : Nat.Coprime a.natAbs d) :
    (extendedCyclicPerm d a b ha : Fin d → Fin d) =
      fun i ↦ ⟨Int.natMod (a * ((i : ℕ) + 1) + b - 1) d, Int.natMod_lt (Fin.pos i).ne'⟩ := by
  rfl

/-- Evaluation formula for `Euclidean.extendedCyclicPerm`. -/
@[simp, grind =]
theorem extendedCyclicPerm_apply (d : ℕ) (a b : ℤ) (ha : Nat.Coprime a.natAbs d)
    (i : Fin d) :
    extendedCyclicPerm d a b ha i =
      ⟨Int.natMod (a * ((i : ℕ) + 1) + b - 1) d, Int.natMod_lt (Fin.pos i).ne'⟩ := by
  rfl

/-- Natural-number value of `Euclidean.extendedCyclicPerm d a b ha i`. -/
theorem val_extendedCyclicPerm_apply (d : ℕ) (a b : ℤ) (ha : Nat.Coprime a.natAbs d)
    (i : Fin d) :
    (extendedCyclicPerm d a b ha i : ℕ) = Int.natMod (a * ((i : ℕ) + 1) + b - 1) d := by
  rfl

/-- Congruence of `Euclidean.extendedCyclicPerm` modulo `d`. -/
theorem extendedCyclicPerm_congr {d : ℕ} {a₁ a₂ b₁ b₂ : ℤ}
    (ha₁ : Nat.Coprime a₁.natAbs d) (ha₂ : Nat.Coprime a₂.natAbs d)
    (ha : a₁ ≡ a₂ [ZMOD d]) (hb : b₁ ≡ b₂ [ZMOD d]) :
    extendedCyclicPerm d a₁ b₁ ha₁ = extendedCyclicPerm d a₂ b₂ ha₂ := by
  ext1 i
  exact extendedCyclicFun_congr ha hb i

/-- Composition closure for `Euclidean.extendedCyclicPerm`. -/
theorem extendedCyclicPerm_mul (d : ℕ) (a₁ b₁ a₂ b₂ : ℤ)
    (ha₁ : Nat.Coprime a₁.natAbs d) (ha₂ : Nat.Coprime a₂.natAbs d) :
    extendedCyclicPerm d a₁ b₁ ha₁ * extendedCyclicPerm d a₂ b₂ ha₂ =
      extendedCyclicPerm d (a₁ * a₂) (a₁ * b₂ + b₁)
        (Int.natAbs_mul a₁ a₂ ▸ ha₁.mul_left ha₂) := by
  ext1 i
  exact extendedCyclicFun_comp d a₁ b₁ a₂ b₂ i

/-- The extended cyclic permutation with parameters `a = 1` and `b = 0` is the identity
permutation. -/
@[simp]
theorem extendedCyclicPerm_one_zero (d : ℕ) :
    extendedCyclicPerm d 1 0 (Nat.coprime_one_left d) = 1 := by
  ext1 i
  exact extendedCyclicFun_one_zero d i

/-- Explicit inverse formula for `Euclidean.extendedCyclicPerm` using the modular inverse of `a`
in `ZMod d`. -/
theorem extendedCyclicPerm_inv (d : ℕ) (a b : ℤ) (ha : Nat.Coprime a.natAbs d) :
    (extendedCyclicPerm d a b ha)⁻¹ =
      extendedCyclicPerm d (((a : ZMod d)⁻¹).val : ℤ) (-(((a : ZMod d)⁻¹).val : ℤ) * b)
        (ZMod.val_coe_unit_coprime
          (ZMod.unitOfIsCoprime a (Int.isCoprime_iff_gcd_eq_one.2 ha))⁻¹) := by
  ext1 i
  rfl

/-- Inverse formula for `Euclidean.extendedCyclicPerm` given any integer inverse `a'` of `a`
modulo `d`. -/
theorem extendedCyclicPerm_inv_of_modEq {d : ℕ} {a a' : ℤ} (b : ℤ)
    (ha : Nat.Coprime a.natAbs d) (ha' : Nat.Coprime a'.natAbs d)
    (hinv : a * a' ≡ 1 [ZMOD d]) :
    (extendedCyclicPerm d a b ha)⁻¹ = extendedCyclicPerm d a' (-a' * b) ha' := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [extendedCyclicPerm_mul]
  have hb : a * (-a' * b) + b ≡ 0 [ZMOD d] := by
    have hrew : a * (-a' * b) + b = (1 - a * a') * b := by ring
    rw [hrew]
    simpa using (Int.ModEq.sub_left 1 hinv).mul_right b
  rw [extendedCyclicPerm_congr (a₂ := 1) (b₂ := 0) _ (Nat.coprime_one_left d) hinv hb,
    extendedCyclicPerm_one_zero]

end ExtendedCyclicPerm

end Euclidean
