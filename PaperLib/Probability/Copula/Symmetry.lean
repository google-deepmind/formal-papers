module

public import PaperLib.Probability.Copula.Shuffle
public import PaperLib.Probability.Copula.Wasserstein
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Dihedral Symmetries, Supremum Geometry, and Shuffle Reflections of Bivariate Copulas

This module develops the dihedral `D₄` transformation group on bivariate copulas
`ProbabilityTheory.Copula`, uniform-norm (`L^∞`) isometries of the eight dihedral transformations,
symmetry predicates (exchangeability, radial symmetry, and full `D₄` symmetry), nonemptiness,
convexity, closedness, and Arzelà–Ascoli supremum-norm compactness of the space of bivariate
copulas in `C(unitInterval × unitInterval, ℝ)`, the extremal ordinal-sum copula
`Copula.ordinalMW` (`C_{(a)}`) and its `2`-piece shuffle representation, and reflection
equivariance and full `D₄` closure of Nelsen's shuffles of `M`.

## Main declarations

* `ProbabilityTheory.Copula.reflectFst`, `ProbabilityTheory.Copula.dihedralHom`,
  `ProbabilityTheory.Copula.instMulActionDihedralGroup`,
  `ProbabilityTheory.Copula.dihedralHom_injective`,
  `ProbabilityTheory.Copula.dihedralSubgroupEquiv`,
  `ProbabilityTheory.Copula.setOf_coe_dihedralHom_eq`: horizontal reflection and the faithful
  action of `DihedralGroup 4` on bivariate copulas.
* `ProbabilityTheory.Copula.IsExchangeable`, `ProbabilityTheory.Copula.IsRadiallySymmetric`,
  `ProbabilityTheory.Copula.IsDihedralSymmetric`: copula symmetry predicates and independence of
  exchangeability and radial symmetry.
* `ProbabilityTheory.Copula.toContinuousMap`,
  `ProbabilityTheory.Copula.dist_toContinuousMap_smul_dihedral`,
  `ProbabilityTheory.Copula.toContinuousMap_mix`,
  `ProbabilityTheory.Copula.nonempty_range_toContinuousMap`,
  `ProbabilityTheory.Copula.convex_range_toContinuousMap`,
  `ProbabilityTheory.Copula.isClosed_range_toContinuousMap`,
  `ProbabilityTheory.Copula.isCompact_range_toContinuousMap`: uniform-norm (`L^∞`) isometry of the
  `DihedralGroup 4` action and convexity, closedness, and compactness of the copula space.
* `ProbabilityTheory.Copula.ordinalMW`, `ProbabilityTheory.Copula.swap_ordinalMW`,
  `ProbabilityTheory.Copula.shuffleM_two_one_neg_one`,
  `ProbabilityTheory.Copula.reflectFst_shuffleM`,
  `ProbabilityTheory.Copula.reflectSnd_shuffleM`,
  `ProbabilityTheory.Copula.exists_shuffleM_smul_dihedral`: the ordinal-sum copula `C_{(a)}` of `M`
  and `W`, its `2`-piece shuffle recovery, horizontal and vertical reflection formulas for
  `Copula.shuffleM`, and closure of `n`-piece shuffles of `M` under `DihedralGroup 4`.

## References

* Damjana Kokol Bukovšek, Tomaž Košir, Blaž Mojškerc, Matjaž Omladič, *The relation between
  non-exchangeability and radial asymmetry of copulas*, arXiv:2610.16631 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Function Set Topology

namespace ProbabilityTheory

namespace Copula

/-! ### 1. Horizontal Reflection and Dihedral `D₄` Action on Bivariate Copulas -/

/-- The **horizontal reflection** `C.reflectFst` of a bivariate copula `C`, defined by
`(u, v) ↦ v - C(1 - u, v)`, corresponding to replacing `(U, V)` by `(1 - U, V)`. -/
def reflectFst (C : Copula) : Copula where
  toFun u v := (v : ℝ) - C (unitInterval.symm u) v
  zero_right' u := by simp
  zero_left' v := by simp
  one_right' u := by simp [unitInterval.coe_symm_eq]
  one_left' v := by simp
  rectVol_nonneg' _ _ _ _ hu hv := by
    have h := C.rectVol_nonneg (unitInterval.symm_le_symm.mpr hu) hv
    rw [rectVol_def] at h; linarith

/-- Pointwise evaluation of `Copula.reflectFst`. -/
@[simp, grind =] theorem reflectFst_apply (C : Copula) (u v : unitInterval) :
    C.reflectFst u v = (v : ℝ) - C (unitInterval.symm u) v := by
  rw [← Copula.toFun_eq_coe]; rfl

/-- Horizontal reflection of bivariate copulas is an involution. -/
@[simp, grind =] theorem reflectFst_reflectFst (C : Copula) : C.reflectFst.reflectFst = C := by
  ext u v; simp only [reflectFst_apply, unitInterval.symm_symm]; ring

/-- The independence copula is invariant under horizontal reflection. -/
@[simp, grind =] theorem reflectFst_indep : Copula.indep.reflectFst = Copula.indep := by
  ext u v; simp only [reflectFst_apply, indep_apply, unitInterval.coe_symm_eq]; ring

/-- Horizontal reflection sends `Copula.frechetUpper` (`M`) to `Copula.frechetLower` (`W`). -/
@[simp, grind =] theorem reflectFst_frechetUpper :
    Copula.frechetUpper.reflectFst = Copula.frechetLower := by
  ext u v
  simp only [reflectFst_apply, frechetUpper_apply, frechetLower_apply, unitInterval.coe_symm_eq]
  rcases le_total (1 - (u : ℝ)) v with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

/-- Horizontal reflection sends `Copula.frechetLower` (`W`) to `Copula.frechetUpper` (`M`). -/
@[simp, grind =] theorem reflectFst_frechetLower :
    Copula.frechetLower.reflectFst = Copula.frechetUpper := by
  rw [← reflectFst_frechetUpper, reflectFst_reflectFst]

/-- Horizontal reflection followed by vertical reflection produces the survival copula. -/
@[simp, grind =] theorem reflectSnd_reflectFst (C : Copula) :
    C.reflectFst.reflectSnd = C.survival := by
  ext u v
  simp only [reflectSnd_apply, reflectFst_apply, survival_apply, unitInterval.coe_symm_eq]; ring

/-- Vertical reflection followed by horizontal reflection produces the survival copula. -/
@[simp, grind =] theorem reflectFst_reflectSnd (C : Copula) :
    C.reflectSnd.reflectFst = C.survival := by
  ext u v
  simp only [reflectFst_apply, reflectSnd_apply, survival_apply, unitInterval.coe_symm_eq]; ring

/-- Transposing a horizontally reflected copula equals vertically reflecting its transpose. -/
@[simp, grind =] theorem swap_reflectFst (C : Copula) : C.reflectFst.swap = C.swap.reflectSnd := by
  ext u v; simp [reflectFst_apply, reflectSnd_apply]

/-- Transposing a vertically reflected copula equals horizontally reflecting its transpose. -/
@[simp, grind =] theorem swap_reflectSnd (C : Copula) : C.reflectSnd.swap = C.swap.reflectFst := by
  ext u v; simp [reflectFst_apply, reflectSnd_apply]

/-- The survival copula of `C.reflectFst` is `C.reflectSnd`. -/
@[simp, grind =] theorem survival_reflectFst (C : Copula) :
    C.reflectFst.survival = C.reflectSnd := by
  rw [← reflectSnd_reflectFst, reflectFst_reflectFst]

/-- The survival copula of `C.reflectSnd` is `C.reflectFst`. -/
@[simp, grind =] theorem survival_reflectSnd (C : Copula) :
    C.reflectSnd.survival = C.reflectFst := by
  rw [← reflectFst_reflectSnd, reflectSnd_reflectSnd]

/-- Horizontally reflecting `C.survival` recovers `C.reflectSnd`. -/
@[simp, grind =] theorem reflectFst_survival (C : Copula) :
    C.survival.reflectFst = C.reflectSnd := by
  rw [← reflectFst_reflectSnd, reflectFst_reflectFst]

/-- Vertically reflecting `C.survival` recovers `C.reflectFst`. -/
@[simp, grind =] theorem reflectSnd_survival (C : Copula) :
    C.survival.reflectSnd = C.reflectFst := by
  rw [← reflectSnd_reflectFst, reflectSnd_reflectSnd]

private def swapPerm : Equiv.Perm Copula := ⟨swap, swap, swap_swap, swap_swap⟩

private def reflectFstPerm : Equiv.Perm Copula :=
  ⟨reflectFst, reflectFst, reflectFst_reflectFst, reflectFst_reflectFst⟩

private def rotPerm : Equiv.Perm Copula := swapPerm * reflectFstPerm

private lemma swapPerm_mul_self : swapPerm * swapPerm = 1 := by ext C : 1; exact C.swap_swap

private lemma reflectFstPerm_mul_self : reflectFstPerm * reflectFstPerm = 1 := by
  ext C : 1; exact C.reflectFst_reflectFst

private lemma rotPerm_apply (C : Copula) : rotPerm C = C.reflectFst.swap := rfl

private lemma rotPerm_sq_apply (C : Copula) : (rotPerm ^ 2) C = C.survival := by
  rw [sq, Equiv.Perm.mul_apply, rotPerm_apply, rotPerm_apply, swap_reflectFst, swap_swap,
    reflectSnd_reflectFst]

private lemma rotPerm_cube_apply (C : Copula) : (rotPerm ^ 3) C = C.reflectSnd.swap := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Equiv.Perm.mul_apply, rotPerm_sq_apply,
    rotPerm_apply, ← swap_survival, survival_reflectFst]

private lemma rotPerm_pow_four : rotPerm ^ 4 = 1 := by
  ext C : 1
  rw [show (4 : ℕ) = 3 + 1 from rfl, pow_add, pow_one, Equiv.Perm.mul_apply, rotPerm_cube_apply,
    rotPerm_apply, swap_reflectFst, reflectSnd_reflectSnd, swap_swap, Equiv.Perm.one_apply]

private lemma rotPerm_zmod_add (i j : ZMod 4) :
    rotPerm ^ (i + j).val = rotPerm ^ i.val * rotPerm ^ j.val := by
  have hmod : ∀ k : ℕ, rotPerm ^ (k % 4) = rotPerm ^ k := fun k ↦ by
    conv_rhs => rw [← Nat.div_add_mod k 4]
    rw [pow_add, pow_mul, rotPerm_pow_four, one_pow, one_mul]
  rw [ZMod.val_add, hmod, pow_add]

private lemma rotPerm_zmod_sub (i j : ZMod 4) :
    rotPerm ^ (j - i).val = (rotPerm ^ i.val)⁻¹ * rotPerm ^ j.val := by
  have hneg : rotPerm ^ (-i).val = (rotPerm ^ i.val)⁻¹ := eq_inv_of_mul_eq_one_left
    (by rw [← rotPerm_zmod_add, neg_add_cancel, ZMod.val_zero, pow_zero])
  rw [sub_eq_neg_add, rotPerm_zmod_add, hneg]

private lemma rotPerm_pow_mul_swapPerm (k : ℕ) :
    rotPerm ^ k * swapPerm = swapPerm * (rotPerm ^ k)⁻¹ := by
  have h1 : rotPerm * swapPerm = swapPerm * rotPerm⁻¹ := by
    have hinv : rotPerm⁻¹ = reflectFstPerm * swapPerm := by
      rw [rotPerm, mul_inv_rev, inv_eq_iff_mul_eq_one.mpr reflectFstPerm_mul_self,
        inv_eq_iff_mul_eq_one.mpr swapPerm_mul_self]
    rw [hinv, rotPerm, mul_assoc]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, h1, ← mul_assoc, ih, mul_assoc, ← mul_inv_rev, ← pow_succ',
      ← pow_succ]

private def dihedralPerm : DihedralGroup 4 → Equiv.Perm Copula
  | .r i => rotPerm ^ i.val
  | .sr i => swapPerm * rotPerm ^ i.val

/-- Group homomorphism representing `DihedralGroup 4` as symmetry permutations of `Copula`, sending
the generator `.r 1` to `Copula.swap ∘ Copula.reflectFst` and `.sr 0` to `Copula.swap`. -/
def dihedralHom : DihedralGroup 4 →* Equiv.Perm Copula where
  toFun := dihedralPerm
  map_one' := by change rotPerm ^ (0 : ZMod 4).val = 1; simp
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j
    · exact rotPerm_zmod_add i j
    · rw [DihedralGroup.r_mul_sr]
      change swapPerm * rotPerm ^ (j - i).val = rotPerm ^ i.val * (swapPerm * rotPerm ^ j.val)
      rw [rotPerm_zmod_sub, ← mul_assoc, ← rotPerm_pow_mul_swapPerm, mul_assoc]
    · rw [DihedralGroup.sr_mul_r]
      change swapPerm * rotPerm ^ (i + j).val = (swapPerm * rotPerm ^ i.val) * rotPerm ^ j.val
      rw [rotPerm_zmod_add, mul_assoc]
    · rw [DihedralGroup.sr_mul_sr]
      change rotPerm ^ (j - i).val = (swapPerm * rotPerm ^ i.val) * (swapPerm * rotPerm ^ j.val)
      rw [rotPerm_zmod_sub]
      calc (rotPerm ^ i.val)⁻¹ * rotPerm ^ j.val
          = (swapPerm * swapPerm) * ((rotPerm ^ i.val)⁻¹ * rotPerm ^ j.val) := by
            rw [swapPerm_mul_self, one_mul]
        _ = swapPerm * (swapPerm * (rotPerm ^ i.val)⁻¹) * rotPerm ^ j.val := by simp [mul_assoc]
        _ = swapPerm * (rotPerm ^ i.val * swapPerm) * rotPerm ^ j.val := by
            rw [← rotPerm_pow_mul_swapPerm]
        _ = (swapPerm * rotPerm ^ i.val) * (swapPerm * rotPerm ^ j.val) := by simp [mul_assoc]

/-- Canonical `MulAction` of `DihedralGroup 4` on bivariate copulas induced by
`Copula.dihedralHom`. -/
instance instMulActionDihedralGroup : MulAction (DihedralGroup 4) Copula :=
  MulAction.compHom Copula dihedralHom

/-- Definitional unfolding of the `DihedralGroup 4` scalar action on `Copula`. -/
theorem smul_dihedral_def (g : DihedralGroup 4) (C : Copula) : g • C = dihedralHom g C := (rfl)

/-- The identity rotation `.r 0` in `DihedralGroup 4` acts as `id` on `Copula`. -/
theorem coe_dihedralHom_r_zero : (⇑(dihedralHom (.r 0)) : Copula → Copula) = id := by
  ext C : 1; change (rotPerm ^ (0 : ZMod 4).val) C = C; simp

/-- Action of `.r 0 : DihedralGroup 4` on a bivariate copula `C`. -/
theorem smul_r_zero (C : Copula) : (.r 0 : DihedralGroup 4) • C = C :=
  congrFun coe_dihedralHom_r_zero C

/-- The quarter-turn rotation `.r 1` acts as `swap ∘ reflectFst` on `Copula`. -/
theorem coe_dihedralHom_r_one :
    (⇑(dihedralHom (.r 1)) : Copula → Copula) = swap ∘ reflectFst := by
  ext C : 1; change (rotPerm ^ (1 : ZMod 4).val) C = C.reflectFst.swap
  rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]; rfl

/-- Action of `.r 1 : DihedralGroup 4` on a bivariate copula `C`. -/
@[simp, grind =] theorem smul_r_one (C : Copula) :
    (.r 1 : DihedralGroup 4) • C = C.swap.reflectSnd := by
  rw [← swap_reflectFst]; exact congrFun coe_dihedralHom_r_one C

/-- The half-turn rotation `.r 2` acts as `Copula.survival` on `Copula`. -/
theorem coe_dihedralHom_r_two : (⇑(dihedralHom (.r 2)) : Copula → Copula) = survival := by
  ext C : 1; change (rotPerm ^ (2 : ZMod 4).val) C = C.survival
  rw [show (2 : ZMod 4).val = 2 from rfl, rotPerm_sq_apply]

/-- Action of `.r 2 : DihedralGroup 4` on a bivariate copula `C`. -/
@[simp, grind =] theorem smul_r_two (C : Copula) : (.r 2 : DihedralGroup 4) • C = C.survival :=
  congrFun coe_dihedralHom_r_two C

/-- The three-quarter-turn rotation `.r 3` acts as `swap ∘ reflectSnd` on `Copula`. -/
theorem coe_dihedralHom_r_three :
    (⇑(dihedralHom (.r 3)) : Copula → Copula) = swap ∘ reflectSnd := by
  ext C : 1; change (rotPerm ^ (3 : ZMod 4).val) C = C.reflectSnd.swap
  rw [show (3 : ZMod 4).val = 3 from rfl, rotPerm_cube_apply]

/-- Action of `.r 3 : DihedralGroup 4` on a bivariate copula `C`. -/
@[simp, grind =] theorem smul_r_three (C : Copula) :
    (.r 3 : DihedralGroup 4) • C = C.swap.reflectFst := by
  rw [← swap_reflectSnd]; exact congrFun coe_dihedralHom_r_three C

/-- The diagonal reflection `.sr 0` acts as `Copula.swap` on `Copula`. -/
theorem coe_dihedralHom_sr_zero : (⇑(dihedralHom (.sr 0)) : Copula → Copula) = swap := by
  ext C : 1; change (swapPerm * rotPerm ^ (0 : ZMod 4).val) C = C.swap; simp [swapPerm]

/-- Action of `.sr 0 : DihedralGroup 4` on a bivariate copula `C`. -/
@[simp, grind =] theorem smul_sr_zero (C : Copula) : (.sr 0 : DihedralGroup 4) • C = C.swap :=
  congrFun coe_dihedralHom_sr_zero C

/-- The reflection `.sr 1` acts as `Copula.reflectFst` on `Copula`. -/
theorem coe_dihedralHom_sr_one : (⇑(dihedralHom (.sr 1)) : Copula → Copula) = reflectFst := by
  ext C : 1; change (swapPerm * rotPerm ^ (1 : ZMod 4).val) C = C.reflectFst
  rw [show (1 : ZMod 4).val = 1 from rfl, pow_one, Equiv.Perm.mul_apply, rotPerm_apply]
  exact C.reflectFst.swap_swap

/-- Action of `.sr 1 : DihedralGroup 4` on a bivariate copula `C`. -/
@[simp, grind =] theorem smul_sr_one (C : Copula) : (.sr 1 : DihedralGroup 4) • C = C.reflectFst :=
  congrFun coe_dihedralHom_sr_one C

/-- The anti-diagonal reflection `.sr 2` acts as `swap ∘ survival` on `Copula`. -/
theorem coe_dihedralHom_sr_two :
    (⇑(dihedralHom (.sr 2)) : Copula → Copula) = swap ∘ survival := by
  ext C : 1; change (swapPerm * rotPerm ^ (2 : ZMod 4).val) C = C.survival.swap
  rw [show (2 : ZMod 4).val = 2 from rfl, Equiv.Perm.mul_apply, rotPerm_sq_apply]; rfl

/-- Action of `.sr 2 : DihedralGroup 4` on a bivariate copula `C`. -/
@[simp, grind =] theorem smul_sr_two (C : Copula) :
    (.sr 2 : DihedralGroup 4) • C = C.survival.swap :=
  congrFun coe_dihedralHom_sr_two C

/-- The reflection `.sr 3` acts as `Copula.reflectSnd` on `Copula`. -/
theorem coe_dihedralHom_sr_three : (⇑(dihedralHom (.sr 3)) : Copula → Copula) = reflectSnd := by
  ext C : 1; change (swapPerm * rotPerm ^ (3 : ZMod 4).val) C = C.reflectSnd
  rw [show (3 : ZMod 4).val = 3 from rfl, Equiv.Perm.mul_apply, rotPerm_cube_apply]
  exact C.reflectSnd.swap_swap

/-- Action of `.sr 3 : DihedralGroup 4` on a bivariate copula `C`. -/
@[simp, grind =] theorem smul_sr_three (C : Copula) :
    (.sr 3 : DihedralGroup 4) • C = C.reflectSnd :=
  congrFun coe_dihedralHom_sr_three C

private def asymPolyCopula : Copula where
  toFun u v := (u : ℝ) * v + (1 / 12 : ℝ) * ((u : ℝ) ^ 2 * (1 - u)) * ((v : ℝ) ^ 3 * (1 - v))
  zero_right' u := by simp
  zero_left' v := by simp
  one_right' u := by simp
  one_left' v := by simp
  rectVol_nonneg' u₁ u₂ v₁ v₂ hu hv := by
    have hu0 := unitInterval.nonneg u₁; have hu1 := unitInterval.le_one u₁
    have hu20 := unitInterval.nonneg u₂; have hu21 := unitInterval.le_one u₂
    have hv0 := unitInterval.nonneg v₁; have hv1 := unitInterval.le_one v₁
    have hv20 := unitInterval.nonneg v₂; have hv21 := unitInterval.le_one v₂
    have hfac :
        ((u₂ : ℝ) * v₂ + (1 / 12 : ℝ) * ((u₂ : ℝ) ^ 2 * (1 - u₂)) * ((v₂ : ℝ) ^ 3 * (1 - v₂))) -
          ((u₂ : ℝ) * v₁ + (1 / 12 : ℝ) * ((u₂ : ℝ) ^ 2 * (1 - u₂)) * ((v₁ : ℝ) ^ 3 * (1 - v₁))) -
          ((u₁ : ℝ) * v₂ + (1 / 12 : ℝ) * ((u₁ : ℝ) ^ 2 * (1 - u₁)) * ((v₂ : ℝ) ^ 3 * (1 - v₂))) +
          ((u₁ : ℝ) * v₁ + (1 / 12 : ℝ) * ((u₁ : ℝ) ^ 2 * (1 - u₁)) * ((v₁ : ℝ) ^ 3 * (1 - v₁))) =
        ((u₂ : ℝ) - u₁) * ((v₂ : ℝ) - v₁) * (1 + (1 / 12 : ℝ) *
          ((u₂ : ℝ) + u₁ - ((u₂ : ℝ) ^ 2 + u₂ * u₁ + u₁ ^ 2)) *
          ((v₂ : ℝ) ^ 2 + v₂ * v₁ + v₁ ^ 2 -
            ((v₂ : ℝ) ^ 3 + v₂ ^ 2 * v₁ + v₂ * v₁ ^ 2 + v₁ ^ 3))) := by ring
    rw [hfac]
    have hA : |(u₂ : ℝ) + u₁ - ((u₂ : ℝ) ^ 2 + u₂ * u₁ + u₁ ^ 2)| ≤ 3 :=
      abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hB : |(v₂ : ℝ) ^ 2 + v₂ * v₁ + v₁ ^ 2 -
        ((v₂ : ℝ) ^ 3 + v₂ ^ 2 * v₁ + v₂ * v₁ ^ 2 + v₁ ^ 3)| ≤ 4 :=
      abs_le.mpr ⟨by nlinarith [mul_nonneg hv20 hv0], by nlinarith [mul_nonneg hv20 hv0]⟩
    have hprod : |(1 / 12 : ℝ) * ((u₂ : ℝ) + u₁ - ((u₂ : ℝ) ^ 2 + u₂ * u₁ + u₁ ^ 2)) *
        ((v₂ : ℝ) ^ 2 + v₂ * v₁ + v₁ ^ 2 -
          ((v₂ : ℝ) ^ 3 + v₂ ^ 2 * v₁ + v₂ * v₁ ^ 2 + v₁ ^ 3))| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 12)]
      calc (1 / 12 : ℝ) * |(u₂ : ℝ) + u₁ - ((u₂ : ℝ) ^ 2 + u₂ * u₁ + u₁ ^ 2)| *
            |(v₂ : ℝ) ^ 2 + v₂ * v₁ + v₁ ^ 2 -
              ((v₂ : ℝ) ^ 3 + v₂ ^ 2 * v₁ + v₂ * v₁ ^ 2 + v₁ ^ 3)|
          ≤ (1 / 12 : ℝ) * 3 * 4 := by gcongr
        _ = 1 := by norm_num
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv))
      (by linarith [(abs_le.mp hprod).1])

private lemma asymPolyCopula_apply (u v : unitInterval) :
    asymPolyCopula u v =
      (u : ℝ) * v + (1 / 12 : ℝ) * ((u : ℝ) ^ 2 * (1 - u)) * ((v : ℝ) ^ 3 * (1 - v)) := by
  rw [← Copula.toFun_eq_coe]; rfl

private lemma zmod4_cases (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- There exists a bivariate copula whose `DihedralGroup 4` orbit consists of `8` pairwise
distinct copulas. -/
theorem exists_copula_injective_smul_dihedral :
    ∃ C : Copula, Function.Injective (fun g : DihedralGroup 4 ↦ g • C) := by
  refine ⟨asymPolyCopula, fun g₁ g₂ h ↦ ?_⟩
  dsimp only at h
  suffices hstab : ∀ g : DihedralGroup 4, g • asymPolyCopula = asymPolyCopula → g = 1 by
    have h' : (g₁⁻¹ * g₂) • asymPolyCopula = asymPolyCopula := by
      rw [mul_smul, ← h, inv_smul_smul]
    exact inv_mul_eq_one.mp (hstab _ h')
  intro g hg
  let u₀ : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  let v₀ : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have hval := congrArg (fun D : Copula ↦ D u₀ v₀) hg
  rcases g with i | i <;> rcases zmod4_cases i with rfl | rfl | rfl | rfl
  · rfl
  · simp only [smul_r_one, reflectSnd_apply, swap_apply, asymPolyCopula_apply,
      unitInterval.coe_symm_eq, u₀, v₀] at hval; norm_num at hval
  · simp only [smul_r_two, survival_apply, asymPolyCopula_apply,
      unitInterval.coe_symm_eq, u₀, v₀] at hval; norm_num at hval
  · simp only [smul_r_three, reflectFst_apply, swap_apply, asymPolyCopula_apply,
      unitInterval.coe_symm_eq, u₀, v₀] at hval; norm_num at hval
  · simp only [smul_sr_zero, swap_apply, asymPolyCopula_apply, u₀, v₀] at hval; norm_num at hval
  · simp only [smul_sr_one, reflectFst_apply, asymPolyCopula_apply,
      unitInterval.coe_symm_eq, u₀, v₀] at hval; norm_num at hval
  · simp only [smul_sr_two, swap_apply, survival_apply, asymPolyCopula_apply,
      unitInterval.coe_symm_eq, u₀, v₀] at hval; norm_num at hval
  · simp only [smul_sr_three, reflectSnd_apply, asymPolyCopula_apply,
      unitInterval.coe_symm_eq, u₀, v₀] at hval; norm_num at hval

/-- The dihedral representation `Copula.dihedralHom : DihedralGroup 4 →* Equiv.Perm Copula` is
injective (faithful). -/
theorem dihedralHom_injective : Function.Injective Copula.dihedralHom := by
  obtain ⟨C, hC⟩ := exists_copula_injective_smul_dihedral
  exact fun g₁ g₂ h ↦ hC (by simpa only [smul_dihedral_def] using congrArg (fun σ ↦ σ C) h)

/-- Group isomorphism between `DihedralGroup 4` and the subgroup of `Equiv.Perm Copula` generated
by horizontal and vertical reflections, transposition, and survival duality. -/
def dihedralSubgroupEquiv : DihedralGroup 4 ≃* Copula.dihedralHom.range :=
  MulEquiv.ofBijective Copula.dihedralHom.rangeRestrict
    ⟨fun _ _ h ↦ dihedralHom_injective (Subtype.ext_iff.mp h),
      Copula.dihedralHom.rangeRestrict_surjective⟩

/-- Coercion of `Copula.dihedralSubgroupEquiv` to `Equiv.Perm Copula`. -/
@[simp] theorem coe_dihedralSubgroupEquiv (g : DihedralGroup 4) :
    (dihedralSubgroupEquiv g : Equiv.Perm Copula) = dihedralHom g := (rfl)

/-- The underlying transformations of `Copula.dihedralHom` are precisely the `8` classical symmetry
maps `{id, reflectFst, reflectSnd, survival, swap, swap ∘ reflectFst, swap ∘ reflectSnd,
swap ∘ survival}`. -/
theorem setOf_coe_dihedralHom_eq :
    {f : Copula → Copula |
      ∃ g : DihedralGroup 4, (⇑(Copula.dihedralHom g) : Copula → Copula) = f} =
      {id, Copula.reflectFst, Copula.reflectSnd, Copula.survival, Copula.swap,
        Copula.swap ∘ Copula.reflectFst, Copula.swap ∘ Copula.reflectSnd,
        Copula.swap ∘ Copula.survival} := by
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, rfl⟩
    rcases g with i | i <;> rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact Or.inl coe_dihedralHom_r_zero
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl coe_dihedralHom_r_one)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl coe_dihedralHom_r_two)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl coe_dihedralHom_r_three))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl coe_dihedralHom_sr_zero))))
    · exact Or.inr (Or.inl coe_dihedralHom_sr_one)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr coe_dihedralHom_sr_two))))))
    · exact Or.inr (Or.inr (Or.inl coe_dihedralHom_sr_three))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨.r 0, coe_dihedralHom_r_zero⟩
    · exact ⟨.sr 1, coe_dihedralHom_sr_one⟩
    · exact ⟨.sr 3, coe_dihedralHom_sr_three⟩
    · exact ⟨.r 2, coe_dihedralHom_r_two⟩
    · exact ⟨.sr 0, coe_dihedralHom_sr_zero⟩
    · exact ⟨.r 1, coe_dihedralHom_r_one⟩
    · exact ⟨.r 3, coe_dihedralHom_r_three⟩
    · exact ⟨.sr 2, coe_dihedralHom_sr_two⟩

/-! ### 2. Symmetry Predicates, `L^∞` Isometries, and Supremum-Norm Geometry -/

/-- A bivariate copula `C` is **exchangeable** (symmetric) if `C.swap = C`. -/
def IsExchangeable (C : Copula) : Prop := C.swap = C

/-- Definitional unfolding of `Copula.IsExchangeable`. -/
theorem isExchangeable_def (C : Copula) : C.IsExchangeable ↔ C.swap = C := Iff.rfl

/-- Characterization of `Copula.IsExchangeable` as `C.swap = C`. -/
@[simp, grind =] theorem isExchangeable_iff {C : Copula} : C.IsExchangeable ↔ C.swap = C := Iff.rfl

/-- Pointwise characterization of exchangeability: `C(v, u) = C(u, v)` for all `u, v`. -/
theorem isExchangeable_iff_forall {C : Copula} :
    C.IsExchangeable ↔ ∀ u v : unitInterval, C v u = C u v := by
  simp [isExchangeable_iff, Copula.ext_iff]

/-- A bivariate copula `C` is **radially symmetric** if `C.survival = C`. -/
def IsRadiallySymmetric (C : Copula) : Prop := C.survival = C

/-- Definitional unfolding of `Copula.IsRadiallySymmetric`. -/
theorem isRadiallySymmetric_def (C : Copula) : C.IsRadiallySymmetric ↔ C.survival = C := Iff.rfl

/-- Characterization of `Copula.IsRadiallySymmetric` as `C.survival = C`. -/
@[simp, grind =] theorem isRadiallySymmetric_iff {C : Copula} :
    C.IsRadiallySymmetric ↔ C.survival = C := Iff.rfl

/-- Pointwise characterization of radial symmetry. -/
theorem isRadiallySymmetric_iff_forall {C : Copula} :
    C.IsRadiallySymmetric ↔ ∀ u v : unitInterval, C.survival u v = C u v := by
  rw [isRadiallySymmetric_iff, Copula.ext_iff]

/-- A bivariate copula `C` is **`D₄`-symmetric** if it is fixed by every element of
`DihedralGroup 4`. -/
def IsDihedralSymmetric (C : Copula) : Prop := ∀ g : DihedralGroup 4, g • C = C

/-- Definitional unfolding of `Copula.IsDihedralSymmetric`. -/
theorem isDihedralSymmetric_def (C : Copula) :
    C.IsDihedralSymmetric ↔ ∀ g : DihedralGroup 4, g • C = C := Iff.rfl

/-- Characterization of `Copula.IsDihedralSymmetric` via fixed points of `DihedralGroup 4`. -/
theorem isDihedralSymmetric_iff {C : Copula} :
    C.IsDihedralSymmetric ↔ ∀ g : DihedralGroup 4, g • C = C := Iff.rfl

/-- Invariance under both horizontal and vertical reflection implies radial symmetry. -/
theorem isRadiallySymmetric_of_reflectFst_of_reflectSnd {C : Copula}
    (h₁ : C.reflectFst = C) (h₂ : C.reflectSnd = C) : C.IsRadiallySymmetric := by
  rw [isRadiallySymmetric_iff, ← reflectSnd_reflectFst, h₁, h₂]

/-- Every `D₄`-symmetric copula is exchangeable. -/
theorem IsDihedralSymmetric.isExchangeable {C : Copula} (h : C.IsDihedralSymmetric) :
    C.IsExchangeable := by simpa using h (.sr 0)

/-- Every `D₄`-symmetric copula is radially symmetric. -/
theorem IsDihedralSymmetric.isRadiallySymmetric {C : Copula} (h : C.IsDihedralSymmetric) :
    C.IsRadiallySymmetric := by simpa using h (.r 2)

/-- A bivariate copula is `D₄`-symmetric if and only if it is invariant under both coordinate swap
and horizontal reflection. -/
theorem isDihedralSymmetric_iff_swap_and_reflectFst {C : Copula} :
    C.IsDihedralSymmetric ↔ C.swap = C ∧ C.reflectFst = C := by
  refine ⟨fun h ↦ ⟨by simpa using h (.sr 0), by simpa using h (.sr 1)⟩, ?_⟩
  rintro ⟨hswap, hrefl⟩ g
  have h₂ : C.reflectSnd = C := by
    rw [← hswap, ← swap_reflectFst, hrefl, hswap]
  have hsurv : C.survival = C := by rw [← reflectSnd_reflectFst, hrefl, h₂]
  rcases g with i | i <;> rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
    simp [hswap, hrefl, h₂, hsurv]

/-- The independence copula `Π(u, v) = u v` is `D₄`-symmetric. -/
theorem isDihedralSymmetric_indep : Copula.indep.IsDihedralSymmetric :=
  isDihedralSymmetric_iff_swap_and_reflectFst.mpr ⟨swap_indep, reflectFst_indep⟩

/-- The independence copula is exchangeable. -/
theorem isExchangeable_indep : Copula.indep.IsExchangeable :=
  isDihedralSymmetric_indep.isExchangeable

/-- The independence copula is radially symmetric. -/
theorem isRadiallySymmetric_indep : Copula.indep.IsRadiallySymmetric :=
  isDihedralSymmetric_indep.isRadiallySymmetric

/-- The Fréchet–Hoeffding upper-bound copula `M` is exchangeable. -/
theorem isExchangeable_frechetUpper : Copula.frechetUpper.IsExchangeable := swap_frechetUpper

/-- The Fréchet–Hoeffding upper-bound copula `M` is radially symmetric. -/
theorem isRadiallySymmetric_frechetUpper : Copula.frechetUpper.IsRadiallySymmetric :=
  survival_frechetUpper

/-- The Fréchet–Hoeffding upper-bound copula `M` is not `D₄`-symmetric (`M.reflectFst = W ≠ M`). -/
theorem not_isDihedralSymmetric_frechetUpper : ¬ Copula.frechetUpper.IsDihedralSymmetric := by
  rw [isDihedralSymmetric_iff_swap_and_reflectFst, reflectFst_frechetUpper]
  exact fun ⟨_, h⟩ ↦ (frechetLower_lt_indep.trans indep_lt_frechetUpper).ne h

/-- The Fréchet–Hoeffding lower-bound copula `W` is exchangeable. -/
theorem isExchangeable_frechetLower : Copula.frechetLower.IsExchangeable := swap_frechetLower

/-- The Fréchet–Hoeffding lower-bound copula `W` is radially symmetric. -/
theorem isRadiallySymmetric_frechetLower : Copula.frechetLower.IsRadiallySymmetric :=
  survival_frechetLower

/-- The Fréchet–Hoeffding lower-bound copula `W` is not `D₄`-symmetric (`W.reflectFst = M ≠ W`). -/
theorem not_isDihedralSymmetric_frechetLower : ¬ Copula.frechetLower.IsDihedralSymmetric := by
  rw [isDihedralSymmetric_iff_swap_and_reflectFst, reflectFst_frechetLower]
  exact fun ⟨_, h⟩ ↦ (frechetLower_lt_indep.trans indep_lt_frechetUpper).ne' h

/-- Independence of symmetry notions: there exists an exchangeable copula that is not radially
symmetric. -/
theorem exists_isExchangeable_and_not_isRadiallySymmetric :
    ∃ C : Copula, C.IsExchangeable ∧ ¬ C.IsRadiallySymmetric := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨mix half asymPolyCopula asymPolyCopula.swap, ?_, fun h ↦ ?_⟩
  · ext u v; simp only [swap_apply, mix_apply, half]; ring
  · let u₀ : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
    let v₀ : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    have hval := congrArg (fun D : Copula ↦ D u₀ v₀) (isRadiallySymmetric_iff.mp h)
    simp only [survival_apply, mix_apply, swap_apply, asymPolyCopula_apply,
      unitInterval.coe_symm_eq, half, u₀, v₀] at hval; norm_num at hval

/-- Independence of symmetry notions: there exists a radially symmetric copula that is not
exchangeable. -/
theorem exists_isRadiallySymmetric_and_not_isExchangeable :
    ∃ C : Copula, C.IsRadiallySymmetric ∧ ¬ C.IsExchangeable := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨mix half asymPolyCopula asymPolyCopula.survival, ?_, fun h ↦ ?_⟩
  · ext u v
    simp only [survival_apply, mix_apply, unitInterval.coe_symm_eq, unitInterval.symm_symm, half]
    ring
  · let u₀ : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
    let v₀ : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    have hval := congrArg (fun D : Copula ↦ D u₀ v₀) (isExchangeable_iff.mp h)
    simp only [swap_apply, mix_apply, survival_apply, asymPolyCopula_apply,
      unitInterval.coe_symm_eq, half, u₀, v₀] at hval; norm_num at hval

/-- There exists a bivariate copula that is not exchangeable. -/
theorem exists_not_isExchangeable : ∃ C : Copula, ¬ C.IsExchangeable :=
  let ⟨C, _, hC⟩ := exists_isRadiallySymmetric_and_not_isExchangeable; ⟨C, hC⟩

/-- There exists a bivariate copula that is not radially symmetric. -/
theorem exists_not_isRadiallySymmetric : ∃ C : Copula, ¬ C.IsRadiallySymmetric :=
  let ⟨C, _, hC⟩ := exists_isExchangeable_and_not_isRadiallySymmetric; ⟨C, hC⟩

/-- Canonical embedding of a bivariate copula `C` into `C(unitInterval × unitInterval, ℝ)`. -/
def toContinuousMap (C : Copula) : C(unitInterval × unitInterval, ℝ) :=
  ⟨Function.uncurry C, C.continuous_uncurry⟩

/-- Definitional unfolding of `Copula.toContinuousMap`. -/
theorem toContinuousMap_def (C : Copula) :
    C.toContinuousMap = ⟨Function.uncurry C, C.continuous_uncurry⟩ := (rfl)

/-- Pointwise evaluation of `Copula.toContinuousMap`. -/
@[simp, grind =] theorem toContinuousMap_apply (C : Copula) (p : unitInterval × unitInterval) :
    C.toContinuousMap p = C p.1 p.2 := (rfl)

/-- The continuous-map embedding `Copula.toContinuousMap` is injective. -/
theorem toContinuousMap_injective : Function.Injective Copula.toContinuousMap := by
  intro C₁ C₂ h; ext u v
  exact congrArg (fun f : C(unitInterval × unitInterval, ℝ) ↦ f (u, v)) h

/-- Coordinate transposition acts as a uniform-norm (`L^∞`) isometry on bivariate copulas. -/
@[simp] theorem dist_toContinuousMap_swap (C₁ C₂ : Copula) :
    dist C₁.swap.toContinuousMap C₂.swap.toContinuousMap =
      dist C₁.toContinuousMap C₂.toContinuousMap := by
  have hle (D₁ D₂ : Copula) :
      dist D₁.swap.toContinuousMap D₂.swap.toContinuousMap ≤
        dist D₁.toContinuousMap D₂.toContinuousMap :=
    ContinuousMap.dist_le_iff_of_nonempty.mpr fun p ↦ by
      simpa only [toContinuousMap_apply, swap_apply] using
        ContinuousMap.dist_apply_le_dist (f := D₁.toContinuousMap)
          (g := D₂.toContinuousMap) (p.2, p.1)
  exact le_antisymm (hle C₁ C₂) (by simpa only [swap_swap] using hle C₁.swap C₂.swap)

/-- Horizontal reflection acts as a uniform-norm (`L^∞`) isometry on bivariate copulas. -/
@[simp] theorem dist_toContinuousMap_reflectFst (C₁ C₂ : Copula) :
    dist C₁.reflectFst.toContinuousMap C₂.reflectFst.toContinuousMap =
      dist C₁.toContinuousMap C₂.toContinuousMap := by
  have hle (D₁ D₂ : Copula) :
      dist D₁.reflectFst.toContinuousMap D₂.reflectFst.toContinuousMap ≤
        dist D₁.toContinuousMap D₂.toContinuousMap :=
    ContinuousMap.dist_le_iff_of_nonempty.mpr fun p ↦ by
      have h := ContinuousMap.dist_apply_le_dist (f := D₁.toContinuousMap)
        (g := D₂.toContinuousMap) (unitInterval.symm p.1, p.2)
      simpa only [Real.dist_eq, toContinuousMap_apply, reflectFst_apply,
        show (p.2 : ℝ) - D₁ (unitInterval.symm p.1) p.2 -
            ((p.2 : ℝ) - D₂ (unitInterval.symm p.1) p.2) =
          -(D₁ (unitInterval.symm p.1) p.2 - D₂ (unitInterval.symm p.1) p.2) by ring,
        abs_neg] using h
  exact le_antisymm (hle C₁ C₂)
    (by simpa only [reflectFst_reflectFst] using hle C₁.reflectFst C₂.reflectFst)

/-- Vertical reflection acts as a uniform-norm (`L^∞`) isometry on bivariate copulas. -/
@[simp] theorem dist_toContinuousMap_reflectSnd (C₁ C₂ : Copula) :
    dist C₁.reflectSnd.toContinuousMap C₂.reflectSnd.toContinuousMap =
      dist C₁.toContinuousMap C₂.toContinuousMap :=
  calc dist C₁.reflectSnd.toContinuousMap C₂.reflectSnd.toContinuousMap
      = dist C₁.reflectSnd.swap.toContinuousMap C₂.reflectSnd.swap.toContinuousMap :=
        (dist_toContinuousMap_swap _ _).symm
    _ = dist C₁.swap.reflectFst.toContinuousMap C₂.swap.reflectFst.toContinuousMap := by
        rw [swap_reflectSnd, swap_reflectSnd]
    _ = dist C₁.toContinuousMap C₂.toContinuousMap := by
        rw [dist_toContinuousMap_reflectFst, dist_toContinuousMap_swap]

/-- Survival duality acts as a uniform-norm (`L^∞`) isometry on bivariate copulas. -/
@[simp] theorem dist_toContinuousMap_survival (C₁ C₂ : Copula) :
    dist C₁.survival.toContinuousMap C₂.survival.toContinuousMap =
      dist C₁.toContinuousMap C₂.toContinuousMap := by
  rw [← reflectSnd_reflectFst, ← reflectSnd_reflectFst, dist_toContinuousMap_reflectSnd,
    dist_toContinuousMap_reflectFst]

/-- Every element of `DihedralGroup 4` acts as a uniform-norm (`L^∞`) isometry on `Copula`. -/
@[simp] theorem dist_toContinuousMap_smul_dihedral (g : DihedralGroup 4) (C₁ C₂ : Copula) :
    dist (g • C₁).toContinuousMap (g • C₂).toContinuousMap =
      dist C₁.toContinuousMap C₂.toContinuousMap := by
  rcases g with i | i <;> rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> simp

/-- `Copula.toContinuousMap` sends convex mixtures `Copula.mix t C₁ C₂` to the affine combinations
`(1 - t) • C₁ + t • C₂` in `C(unitInterval × unitInterval, ℝ)`. -/
theorem toContinuousMap_mix (t : unitInterval) (C₁ C₂ : Copula) :
    (Copula.mix t C₁ C₂).toContinuousMap =
      (1 - (t : ℝ)) • C₁.toContinuousMap + (t : ℝ) • C₂.toContinuousMap := by
  ext ⟨u, v⟩; simp

/-- The space of bivariate copulas `Set.range Copula.toContinuousMap` is nonempty in
`C(unitInterval × unitInterval, ℝ)`. -/
theorem nonempty_range_toContinuousMap : (Set.range Copula.toContinuousMap).Nonempty :=
  Set.range_nonempty Copula.toContinuousMap

/-- The space of bivariate copulas `Set.range Copula.toContinuousMap` is convex in
`C(unitInterval × unitInterval, ℝ)`. -/
theorem convex_range_toContinuousMap : Convex ℝ (Set.range Copula.toContinuousMap) := by
  rintro _ ⟨C₁, rfl⟩ _ ⟨C₂, rfl⟩ a b ha hb hab
  let t : unitInterval := ⟨b, hb, by linarith⟩
  refine ⟨Copula.mix t C₁ C₂, ?_⟩
  ext ⟨u, v⟩
  simp only [toContinuousMap_apply, mix_apply, add_apply, smul_apply,
    smul_eq_mul, t]
  rw [show 1 - b = a by linarith]

/-- **Supremum-norm compactness of bivariate copulas**: `Set.range Copula.toContinuousMap` is
compact in `C(unitInterval × unitInterval, ℝ)`. -/
theorem isCompact_range_toContinuousMap : IsCompact (Set.range Copula.toContinuousMap) := by
  refine ArzelaAscoli.isCompact_of_equicontinuous _ ?_ ?_
  · have himg : ContinuousMap.toFun '' Set.range Copula.toContinuousMap =
        {f : unitInterval × unitInterval → ℝ | IsCopula (Function.curry f)} := by
      ext f
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Set.mem_ofPred_eq]
      refine ⟨fun ⟨C, hC⟩ ↦ hC ▸ C.isCopula, fun hf ↦ ⟨ofIsCopula (Function.curry f) hf, ?_⟩⟩
      ext ⟨u, v⟩; exact ofIsCopula_apply (Function.curry f) hf u v
    rw [himg]
    have hK : IsCompact (Set.univ.pi fun _ : unitInterval × unitInterval ↦ Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    refine IsCompact.of_isClosed_subset hK ?_ ?_
    · have heq : {f : unitInterval × unitInterval → ℝ | IsCopula (Function.curry f)} =
          (⋂ u : unitInterval, {f | f (u, 0) = 0}) ∩
          (⋂ v : unitInterval, {f | f (0, v) = 0}) ∩
          (⋂ u : unitInterval, {f | f (u, 1) = (u : ℝ)}) ∩
          (⋂ v : unitInterval, {f | f (1, v) = (v : ℝ)}) ∩
          (⋂ (u₁ : unitInterval) (u₂ : unitInterval) (v₁ : unitInterval) (v₂ : unitInterval)
            (_ : u₁ ≤ u₂) (_ : v₁ ≤ v₂),
            {f | 0 ≤ f (u₂, v₂) - f (u₂, v₁) - f (u₁, v₂) + f (u₁, v₁)}) := by
        ext f
        simp only [Set.mem_ofPred_eq, isCopula_iff, Function.curry_apply, Set.mem_inter_iff,
          Set.mem_iInter, and_assoc]
      rw [heq]
      have hc1 : IsClosed (⋂ u : unitInterval, {f : unitInterval × unitInterval → ℝ |
          f (u, 0) = 0}) := isClosed_iInter fun u ↦ isClosed_eq (continuous_apply (u, 0))
            continuous_const
      have hc2 : IsClosed (⋂ v : unitInterval, {f : unitInterval × unitInterval → ℝ |
          f (0, v) = 0}) := isClosed_iInter fun v ↦ isClosed_eq (continuous_apply (0, v))
            continuous_const
      have hc3 : IsClosed (⋂ u : unitInterval, {f : unitInterval × unitInterval → ℝ |
          f (u, 1) = (u : ℝ)}) := isClosed_iInter fun u ↦ isClosed_eq (continuous_apply (u, 1))
            continuous_const
      have hc4 : IsClosed (⋂ v : unitInterval, {f : unitInterval × unitInterval → ℝ |
          f (1, v) = (v : ℝ)}) := isClosed_iInter fun v ↦ isClosed_eq (continuous_apply (1, v))
            continuous_const
      refine (((hc1.inter hc2).inter hc3).inter hc4).inter ?_
      exact isClosed_iInter fun u₁ ↦ isClosed_iInter fun u₂ ↦ isClosed_iInter fun v₁ ↦
        isClosed_iInter fun v₂ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
          isClosed_le continuous_const
            ((((continuous_apply (u₂, v₂)).sub (continuous_apply (u₂, v₁))).sub
              (continuous_apply (u₁, v₂))).add (continuous_apply (u₁, v₁)))
    · intro f hf p _
      simpa only [ofIsCopula_apply, Function.curry_apply] using
        (ofIsCopula (Function.curry f) hf).mem_Icc p.1 p.2
  · intro p
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun q hq ⟨_, C, rfl⟩ ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hq
    have h1 : dist (p.1 : ℝ) (q.1 : ℝ) < ε / 2 := dist_comm (q.1 : ℝ) (p.1 : ℝ) ▸ hq.1
    have h2 : dist (p.2 : ℝ) (q.2 : ℝ) < ε / 2 := dist_comm (q.2 : ℝ) (p.2 : ℝ) ▸ hq.2
    rw [Real.dist_eq] at h1 h2 ⊢
    exact (C.abs_sub_le q.1 p.1 q.2 p.2).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))

/-- The space of bivariate copulas `Set.range Copula.toContinuousMap` is closed in
`C(unitInterval × unitInterval, ℝ)` with respect to the uniform norm. -/
theorem isClosed_range_toContinuousMap : IsClosed (Set.range Copula.toContinuousMap) :=
  isCompact_range_toContinuousMap.isClosed

/-! ### 3. Ordinal-Sum Copula `C_{(a)}` and Dihedral Closure of Shuffles of `M` -/

private lemma shuffleM_two_one_neg_one_apply (a u v : unitInterval) :
    shuffleM (UnitPartition.two a) 1 ![1, -1] u v =
      min (min (u : ℝ) v) (max (a : ℝ) ((u : ℝ) + v - 1)) := by
  rw [shuffleM_apply, Fin.sum_univ_two,
    shuffleBlock_of_eq_one (UnitPartition.two a) 1 (i := 0) rfl,
    shuffleBlock_of_eq_neg_one (UnitPartition.two a) 1 (i := 1) rfl,
    (UnitPartition.two a).reindex_one]
  have hcast0 : (0 : Fin 2).castSucc = 0 := rfl
  have hcast1 : (1 : Fin 2).castSucc = 1 := rfl
  simp only [Equiv.Perm.one_apply, hcast0, hcast1, UnitPartition.pts_zero_eq,
    UnitPartition.pts_two_one, UnitPartition.pieceLen_two_zero, UnitPartition.pieceLen_two_one,
    Icc.coe_zero, sub_zero, max_eq_left (unitInterval.nonneg u),
    max_eq_left (unitInterval.nonneg v)]
  have hu1 := unitInterval.le_one u
  have hv1 := unitInterval.le_one v
  have ha1 := unitInterval.le_one a
  rw [min_eq_left (max_le (by linarith) (by linarith) : max ((u : ℝ) - a) 0 ≤ 1 - a),
    min_eq_left (max_le (by linarith) (by linarith) : max ((v : ℝ) - a) 0 ≤ 1 - a)]
  rcases le_total (u : ℝ) a with hua | hau <;> rcases le_total (v : ℝ) a with hva | hav
  · have hm : min (u : ℝ) v ≤ max (a : ℝ) ((u : ℝ) + v - 1) :=
      ((min_le_left _ _).trans hua).trans (le_max_left _ _)
    rw [min_eq_left hua, min_eq_left hva, max_eq_right (sub_nonpos.mpr hua),
      max_eq_right (sub_nonpos.mpr hva), max_eq_right (by linarith), add_zero, min_eq_left hm]
  · have hm : min (u : ℝ) v ≤ max (a : ℝ) ((u : ℝ) + v - 1) :=
      ((min_le_left _ _).trans hua).trans (le_max_left _ _)
    rw [min_eq_left hua, min_eq_right hav, min_eq_left hua, max_eq_right (sub_nonpos.mpr hua),
      max_eq_left (sub_nonneg.mpr hav), max_eq_right (by linarith), add_zero, min_eq_left hm,
      min_eq_left (hua.trans hav)]
  · have hm : min (u : ℝ) v ≤ max (a : ℝ) ((u : ℝ) + v - 1) :=
      ((min_le_right _ _).trans hva).trans (le_max_left _ _)
    rw [min_eq_right hau, min_eq_left hva, min_eq_right hva, max_eq_left (sub_nonneg.mpr hau),
      max_eq_right (sub_nonpos.mpr hva), max_eq_right (by linarith), add_zero, min_eq_left hm,
      min_eq_right (hva.trans hau)]
  · rw [min_eq_right hau, min_eq_right hav, min_self, max_eq_left (sub_nonneg.mpr hau),
      max_eq_left (sub_nonneg.mpr hav),
      min_eq_right (max_le (le_min hau hav) (le_min (by linarith) (by linarith)))]
    rcases le_total ((u : ℝ) + v - 1) a with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), add_zero]
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- For every `a ∈ unitInterval`, the ordinal-sum kernel
`(u, v) ↦ min(min(u, v), max(a, u + v - 1))` placing `M` on `[0, a]²` and `W` on `[a, 1]²`
satisfies `ProbabilityTheory.IsCopula`. -/
theorem isCopula_ordinalMW (a : unitInterval) :
    IsCopula (fun u v : unitInterval ↦
      min (min (u : ℝ) v) (max (a : ℝ) ((u : ℝ) + v - 1))) := by
  have heq : (fun u v : unitInterval ↦
        min (min (u : ℝ) v) (max (a : ℝ) ((u : ℝ) + v - 1))) =
      ⇑(shuffleM (UnitPartition.two a) 1 ![1, -1]) :=
    funext fun u ↦ funext fun v ↦ (shuffleM_two_one_neg_one_apply a u v).symm
  exact heq ▸ (shuffleM (UnitPartition.two a) 1 ![1, -1]).isCopula

/-- The **ordinal-sum copula** `C_{(a)}` placing `M` on `[0, a]²` and `W` on `[a, 1]²`, given by
`C_{(a)}(u, v) = min(min(u, v), max(a, u + v - 1))`. -/
def ordinalMW (a : unitInterval) : Copula :=
  ofIsCopula (fun u v ↦ min (min (u : ℝ) v) (max (a : ℝ) ((u : ℝ) + v - 1)))
    (isCopula_ordinalMW a)

/-- Definitional unfolding of `Copula.ordinalMW`. -/
theorem ordinalMW_def (a : unitInterval) :
    ordinalMW a =
      ofIsCopula (fun u v ↦ min (min (u : ℝ) v) (max (a : ℝ) ((u : ℝ) + v - 1)))
        (isCopula_ordinalMW a) := (rfl)

/-- Pointwise evaluation of `Copula.ordinalMW`. -/
@[simp, grind =] theorem ordinalMW_apply (a u v : unitInterval) :
    ordinalMW a u v = min (min (u : ℝ) v) (max (a : ℝ) ((u : ℝ) + v - 1)) :=
  ofIsCopula_apply _ _ u v

/-- Every ordinal-sum copula `Copula.ordinalMW a` is invariant under coordinate transposition. -/
@[simp] theorem swap_ordinalMW (a : unitInterval) : (ordinalMW a).swap = ordinalMW a := by
  ext u v; simp only [swap_apply, ordinalMW_apply, min_comm (v : ℝ), add_comm (v : ℝ)]

/-- Every ordinal-sum copula `Copula.ordinalMW a` is exchangeable. -/
theorem isExchangeable_ordinalMW (a : unitInterval) : (ordinalMW a).IsExchangeable :=
  swap_ordinalMW a

/-- The `2`-piece shuffle of `M` on `[0, a] ∪ [a, 1]` with identity permutation `1` and orientation
vector `![1, -1]` recovers `Copula.ordinalMW a`. -/
theorem shuffleM_two_one_neg_one (a : unitInterval) :
    Copula.shuffleM (UnitPartition.two a) 1 ![1, -1] = Copula.ordinalMW a := by
  ext u v; rw [ordinalMW_apply]; exact shuffleM_two_one_neg_one_apply a u v

private lemma clamp_one_sub {v a L : ℝ} (hL : 0 ≤ L) :
    min (max (1 - v - a) 0) L = L - min (max (v - (1 - a - L)) 0) L := by
  rcases le_total (v - (1 - a - L)) 0 with h1 | h1
  · rw [max_eq_right h1, min_eq_left hL, max_eq_left (by linarith), min_eq_right (by linarith)]
    ring
  · rcases le_total (v - (1 - a - L)) L with h2 | h2
    · rw [max_eq_left h1, min_eq_left h2, max_eq_left (by linarith), min_eq_left (by linarith)]
      ring
    · rw [max_eq_left h1, min_eq_right h2, max_eq_right (by linarith), min_eq_left hL]; ring

/-- **Vertical reflection formula** for shuffles of `M`: reflecting `shuffleM P π ω` vertically
keeps `P`, postcomposes `π` with `Fin.revPerm`, and negates the orientation vector `ω`. -/
theorem reflectSnd_shuffleM {n : ℕ} (P : UnitPartition n) (π : Equiv.Perm (Fin n))
    (ω : Fin n → ℤˣ) :
    (Copula.shuffleM P π ω).reflectSnd = Copula.shuffleM P (π.trans Fin.revPerm) (-ω) := by
  set π' : Equiv.Perm (Fin n) := π.trans Fin.revPerm
  ext u v
  rw [reflectSnd_apply, ← (shuffleM P π ω).one_right u, shuffleM_apply, shuffleM_apply,
    shuffleM_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hreind : P.reindex π' = (P.reindex π).rev :=
    (P.reindex_reindex π Fin.revPerm).symm.trans (P.reindex π).reindex_revPerm
  have hrev_idx : (π i).rev.castSucc.rev = (π i).succ := by ext; simp; omega
  have hpts : ((P.reindex π').pts (π' i).castSucc : ℝ) =
      1 - (P.reindex π).pts (π i).castSucc - P.pieceLen i := by
    have hpi : π' i = (π i).rev := rfl
    have hlen := P.pieceLen_reindex_apply π i
    rw [UnitPartition.pieceLen_apply] at hlen
    rw [hreind, hpi, UnitPartition.pts_rev, unitInterval.coe_symm_eq, hrev_idx]
    linarith
  have hL : 0 ≤ P.pieceLen i := P.pieceLen_nonneg i
  have htop : P.pieceLen i ≤ 1 - (P.reindex π).pts (π i).castSucc := by
    have hlen := P.pieceLen_reindex_apply π i
    rw [UnitPartition.pieceLen_apply] at hlen
    linarith [unitInterval.le_one ((P.reindex π).pts (π i).succ)]
  rw [shuffleBlock_def, shuffleBlock_def, shuffleBlock_def]
  simp only [Icc.coe_one, unitInterval.coe_symm_eq, hpts, Pi.neg_apply]
  set ξ := min (max ((u : ℝ) - P.pts i.castSucc) 0) (P.pieceLen i)
  set η' := min (max ((v : ℝ) - (1 - (P.reindex π).pts (π i).castSucc - P.pieceLen i)) 0)
    (P.pieceLen i)
  have hξ0 : 0 ≤ ξ := le_min (le_max_right _ _) hL
  have hξL : ξ ≤ P.pieceLen i := min_le_right _ _
  have hη0 : 0 ≤ η' := le_min (le_max_right _ _) hL
  have hηL : η' ≤ P.pieceLen i := min_le_right _ _
  have h1 : min (max (1 - ((P.reindex π).pts (π i).castSucc : ℝ)) 0) (P.pieceLen i) =
      P.pieceLen i := by
    rw [max_eq_left (hL.trans htop), min_eq_right htop]
  have hsym : min (max (1 - (v : ℝ) - (P.reindex π).pts (π i).castSucc) 0) (P.pieceLen i) =
      P.pieceLen i - η' := clamp_one_sub hL
  rw [h1, hsym]
  rcases Int.units_eq_one_or (ω i) with hω | hω
  · have hneg : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [hω, hneg, ↓reduceIte, min_eq_left hξL]
    rcases le_total ξ (P.pieceLen i - η') with h | h
    · rw [min_eq_left h, max_eq_right (by linarith), sub_self]
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  · have hpos : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [hω, hpos, neg_neg, ↓reduceIte, add_sub_cancel_right, max_eq_left hξ0]
    rcases le_total ξ η' with h | h
    · rw [max_eq_right (by linarith), min_eq_left h, sub_zero]
    · rw [max_eq_left (by linarith), min_eq_right h]; ring

/-- **Horizontal reflection formula** for shuffles of `M`: reflecting `shuffleM P π ω` horizontally
reverses `P`, precomposes `π` with `Fin.revPerm`, and negates the reversed orientation vector
`ω ∘ Fin.rev`. -/
theorem reflectFst_shuffleM {n : ℕ} (P : UnitPartition n) (π : Equiv.Perm (Fin n))
    (ω : Fin n → ℤˣ) :
    (Copula.shuffleM P π ω).reflectFst =
      Copula.shuffleM P.rev (Fin.revPerm.trans π) (-(ω ∘ Fin.rev)) := by
  have hperm : (Fin.revPerm.trans (π.trans Fin.revPerm)).trans Fin.revPerm =
      Fin.revPerm.trans π := by ext k; simp
  rw [← reflectSnd_survival, survival_shuffleM, reflectSnd_shuffleM, hperm]

/-- The class of `n`-piece shuffles of `M` is closed under the entire `DihedralGroup 4` action on
`Copula`. -/
theorem exists_shuffleM_smul_dihedral {n : ℕ} (g : DihedralGroup 4) (P : UnitPartition n)
    (π : Equiv.Perm (Fin n)) (ω : Fin n → ℤˣ) :
    ∃ (P' : UnitPartition n) (π' : Equiv.Perm (Fin n)) (ω' : Fin n → ℤˣ),
      g • Copula.shuffleM P π ω = Copula.shuffleM P' π' ω' := by
  rcases g with i | i <;> rcases zmod4_cases i with rfl | rfl | rfl | rfl
  · exact ⟨P, π, ω, smul_r_zero _⟩
  · rw [smul_r_one, swap_shuffleM, reflectSnd_shuffleM]; exact ⟨_, _, _, rfl⟩
  · rw [smul_r_two, survival_shuffleM]; exact ⟨_, _, _, rfl⟩
  · rw [smul_r_three, swap_shuffleM, reflectFst_shuffleM]; exact ⟨_, _, _, rfl⟩
  · rw [smul_sr_zero, swap_shuffleM]; exact ⟨_, _, _, rfl⟩
  · rw [smul_sr_one, reflectFst_shuffleM]; exact ⟨_, _, _, rfl⟩
  · rw [smul_sr_two, survival_shuffleM, swap_shuffleM]; exact ⟨_, _, _, rfl⟩
  · rw [smul_sr_three, reflectSnd_shuffleM]; exact ⟨_, _, _, rfl⟩

end Copula

end ProbabilityTheory
