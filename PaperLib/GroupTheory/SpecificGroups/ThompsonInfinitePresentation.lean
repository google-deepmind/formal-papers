module

public import PaperLib.GroupTheory.SpecificGroups.ThompsonF
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.GroupTheory.PresentedGroup
public import TauCeti.Algebra.Group.FreeAbelianCharacter

import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Infinite Presentation, Shift, Freyd–Heller Lemma, and $\mathbb{Z}^\infty$ Subgroup of $F$

This module develops the infinite presentation
$F_\infty = \langle x_0, x_1, \dots \mid x_i^{-1} x_j x_i = x_{j+1}\;(i < j) \rangle$ of
Richard Thompson's group $F$, the canonical shift endomorphism, the canonical isomorphism
$F_\infty \simeq F_{\mathbb{R}} \simeq F_{(0, 1)}$, the Freyd–Heller conjugacy reduction
lemma (Lemma L4), and the embedded countably infinite-rank free abelian subgroup
$\mathbb{Z}^{(\mathbb{N})} \hookrightarrow F$.

## Main declarations

- `ThompsonGroupF.thompsonShiftIoo`, `ThompsonGroupF.thompsonShiftIooHom`,
  `ThompsonGroupFUnit.shift`, `ThompsonGroupFReal.shift`, `ThompsonGroupFReal.shift_injective`,
  `ThompsonGroupFReal.shift_gamma`
- `ThompsonGroupF.thompsonInfRelator`, `ThompsonGroupF.thompsonInfRelators`,
  `ThompsonGroupF.ThompsonFInfinitePresented`, `ThompsonGroupF.ThompsonFInfinitePresented.of`,
  `ThompsonGroupF.ThompsonFInfinitePresented.rel_conj`,
  `ThompsonGroupF.ThompsonFInfinitePresented.shift`,
  `ThompsonGroupF.ThompsonFInfinitePresented.wordProd`,
  `ThompsonGroupF.ThompsonFInfinitePresented.exists_wordProd_mul_inv_sorted`,
  `ThompsonGroupF.ThompsonFInfinitePresented.gammaHom`,
  `ThompsonGroupF.ThompsonFInfinitePresented.gammaHom_injective`,
  `ThompsonGroupF.ThompsonFInfinitePresented.gammaHom_surjective`,
  `ThompsonGroupF.thompsonFInfinitePresentedMulEquivReal`,
  `ThompsonGroupF.thompsonFInfinitePresentedMulEquivUnit`
- `ThompsonGroupF.ThompsonFInfinitePresented.freydHeller_L4`,
  `ThompsonGroupFReal.freydHeller_L4`, `ThompsonGroupFUnit.freydHeller_L4`
- `ThompsonGroupFReal.freeAbelianGen`, `ThompsonGroupFReal.commute_freeAbelianGen`,
  `ThompsonGroupFReal.freeAbelianSubgroup`, `ThompsonGroupFReal.finsuppLift`,
  `ThompsonGroupFReal.finsuppLift_injective`, `ThompsonGroupFReal.freeAbelianLift`,
  `ThompsonGroupFReal.freeAbelianLift_injective`, `ThompsonGroupFReal.freeAbelianMulEquiv`,
  and the corresponding `ThompsonGroupF.ThompsonFInfinitePresented.*` declarations

## References

* Jerzy Dydak, *Splitting of homotopy idempotents revisited*, arXiv:2408.02785 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set

/-! ### 1. Shift endomorphism on $(0, 1)$, `ThompsonGroupFUnit`, and `ThompsonGroupFReal` -/

namespace ThompsonGroupF

private noncomputable def shiftIooAux
    (g : Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1) (t : Set.Ioo (0 : ℝ) 1) :
    Set.Ioo (0 : ℝ) 1 :=
  if h : t.val ≤ 1 / 2 then t else
    ⟨(1 + (g ⟨2 * t.val - 1, Set.mem_Ioo.mpr ⟨by linarith [not_le.mp h],
      by linarith [t.property.2]⟩⟩).val) / 2,
      Set.mem_Ioo.mpr
        ⟨by linarith [(g ⟨2 * t.val - 1, Set.mem_Ioo.mpr ⟨by linarith [not_le.mp h],
            by linarith [t.property.2]⟩⟩).property.1],
         by linarith [(g ⟨2 * t.val - 1, Set.mem_Ioo.mpr ⟨by linarith [not_le.mp h],
            by linarith [t.property.2]⟩⟩).property.2]⟩⟩

private theorem shiftIooAux_of_le (g : Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1)
    {t : Set.Ioo (0 : ℝ) 1} (ht : t.val ≤ 1 / 2) : shiftIooAux g t = t :=
  dite_eq_left_iff.mpr fun h ↦ absurd ht h

private theorem shiftIooAux_of_gt (g : Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1)
    {t : Set.Ioo (0 : ℝ) 1} (u : Set.Ioo (0 : ℝ) 1) (hu : 2 * t.val - 1 = u.val) :
    (shiftIooAux g t : ℝ) = (1 + (g u : ℝ)) / 2 := by
  have ht : ¬ t.val ≤ 1 / 2 := by linarith [u.property.1]
  dsimp only [shiftIooAux]; split_ifs with h
  · exact absurd h ht
  · exact congrArg (fun v ↦ (1 + (g v : ℝ)) / 2) (Subtype.ext hu)

private theorem shiftIooAux_left_inv (g : Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1)
    (t : Set.Ioo (0 : ℝ) 1) : shiftIooAux g.symm (shiftIooAux g t) = t := by
  by_cases ht : t.val ≤ 1 / 2
  · rw [shiftIooAux_of_le g ht, shiftIooAux_of_le g.symm ht]
  · let u : Set.Ioo (0 : ℝ) 1 :=
      ⟨2 * t.val - 1, ⟨by linarith [not_le.mp ht], by linarith [t.property.2]⟩⟩
    have hgt : (shiftIooAux g t : ℝ) = (1 + (g u : ℝ)) / 2 := shiftIooAux_of_gt g u rfl
    ext; rw [shiftIooAux_of_gt g.symm (g u) (by rw [hgt]; ring), g.symm_apply_apply]
    dsimp only [u]; ring

private theorem shiftIooAux_strictMono (g : Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1) :
    StrictMono (shiftIooAux g) := by
  intro a b hab; by_cases ha : a.val ≤ 1 / 2 <;> by_cases hb : b.val ≤ 1 / 2
  · rwa [shiftIooAux_of_le g ha, shiftIooAux_of_le g hb]
  · let ub : Set.Ioo (0 : ℝ) 1 :=
      ⟨2 * b.val - 1, ⟨by linarith [not_le.mp hb], by linarith [b.property.2]⟩⟩
    rw [shiftIooAux_of_le g ha]; change a.val < (shiftIooAux g b).val
    rw [shiftIooAux_of_gt g ub rfl]; linarith [(g ub).property.1]
  · exfalso; exact ha (le_of_lt (lt_of_lt_of_le (show a.val < b.val from hab) hb))
  · let ua : Set.Ioo (0 : ℝ) 1 :=
      ⟨2 * a.val - 1, ⟨by linarith [not_le.mp ha], by linarith [a.property.2]⟩⟩
    let ub : Set.Ioo (0 : ℝ) 1 :=
      ⟨2 * b.val - 1, ⟨by linarith [not_le.mp hb], by linarith [b.property.2]⟩⟩
    change (shiftIooAux g a).val < (shiftIooAux g b).val
    rw [shiftIooAux_of_gt g ua rfl, shiftIooAux_of_gt g ub rfl]
    have hlt : ua < ub := by
        change 2 * a.val - 1 < 2 * b.val - 1; linarith [show a.val < b.val from hab]
    linarith [show (g ua : ℝ) < (g ub : ℝ) from g.strictMono hlt]

/-- Canonical shift endomorphism on `Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1`, fixing
`(0, 1/2]` pointwise and acting as a rescaled copy of `g` on `(1/2, 1)`. -/
noncomputable def thompsonShiftIoo (g : Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1) :
    Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1 where
  toFun t := if h : t.val ≤ 1 / 2 then t else
    ⟨(1 + (g ⟨2 * t.val - 1, Set.mem_Ioo.mpr ⟨by linarith [not_le.mp h],
      by linarith [t.property.2]⟩⟩).val) / 2,
      Set.mem_Ioo.mpr
        ⟨by linarith [(g ⟨2 * t.val - 1, Set.mem_Ioo.mpr ⟨by linarith [not_le.mp h],
            by linarith [t.property.2]⟩⟩).property.1],
         by linarith [(g ⟨2 * t.val - 1, Set.mem_Ioo.mpr ⟨by linarith [not_le.mp h],
            by linarith [t.property.2]⟩⟩).property.2]⟩⟩
  invFun t := if h : t.val ≤ 1 / 2 then t else
    ⟨(1 + (g.symm ⟨2 * t.val - 1, Set.mem_Ioo.mpr ⟨by linarith [not_le.mp h],
      by linarith [t.property.2]⟩⟩).val) / 2,
      Set.mem_Ioo.mpr
        ⟨by linarith [(g.symm ⟨2 * t.val - 1, Set.mem_Ioo.mpr ⟨by linarith [not_le.mp h],
            by linarith [t.property.2]⟩⟩).property.1],
         by linarith [(g.symm ⟨2 * t.val - 1, Set.mem_Ioo.mpr ⟨by linarith [not_le.mp h],
            by linarith [t.property.2]⟩⟩).property.2]⟩⟩
  left_inv t := by exact shiftIooAux_left_inv g t
  right_inv t := by exact shiftIooAux_left_inv g.symm t
  map_rel_iff' := by exact (shiftIooAux_strictMono g).le_iff_le

theorem thompsonShiftIoo_apply_of_le (g : Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1)
    {t : Set.Ioo (0 : ℝ) 1} (ht : t.val ≤ 1 / 2) : thompsonShiftIoo g t = t :=
  shiftIooAux_of_le g ht
theorem thompsonShiftIoo_apply_of_gt (g : Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1)
    {t : Set.Ioo (0 : ℝ) 1} (u : Set.Ioo (0 : ℝ) 1) (hu : 2 * t.val - 1 = u.val) :
    (thompsonShiftIoo g t : ℝ) = (1 + (g u : ℝ)) / 2 :=
  shiftIooAux_of_gt g u hu

/-- The shift endomorphism `thompsonShiftIoo` as a group monomorphism on
`Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1`. -/
noncomputable def thompsonShiftIooHom :
    (Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1) →* (Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1) where
  toFun := thompsonShiftIoo
  map_one' := by
    ext t; by_cases ht : t.val ≤ 1 / 2
    · rw [thompsonShiftIoo_apply_of_le _ ht]; rfl
    · let u : Set.Ioo (0 : ℝ) 1 :=
        ⟨2 * t.val - 1, ⟨by linarith [not_le.mp ht], by linarith [t.property.2]⟩⟩
      rw [thompsonShiftIoo_apply_of_gt _ u rfl]; change (1 + (2 * t.val - 1)) / 2 = t.val; ring
  map_mul' f g := by
    ext t; rw [RelIso.mul_apply]; by_cases ht : t.val ≤ 1 / 2
    · rw [thompsonShiftIoo_apply_of_le (f * g) ht, thompsonShiftIoo_apply_of_le g ht,
        thompsonShiftIoo_apply_of_le f ht]
    · let u : Set.Ioo (0 : ℝ) 1 :=
        ⟨2 * t.val - 1, ⟨by linarith [not_le.mp ht], by linarith [t.property.2]⟩⟩
      have hg : (thompsonShiftIoo g t : ℝ) = (1 + (g u : ℝ)) / 2 :=
        thompsonShiftIoo_apply_of_gt g u rfl
      rw [thompsonShiftIoo_apply_of_gt (f * g) u rfl,
        thompsonShiftIoo_apply_of_gt f (g u) (by rw [hg]; ring), RelIso.mul_apply]
@[simp, grind =] theorem thompsonShiftIooHom_apply
    (g : Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1) :
    thompsonShiftIooHom g = thompsonShiftIoo g := rfl
theorem thompsonShiftIooHom_injective : Function.Injective thompsonShiftIooHom := by
  intro f g h; ext u
  let t : Set.Ioo (0 : ℝ) 1 :=
      ⟨(1 + u.val) / 2, ⟨by linarith [u.property.1], by linarith [u.property.2]⟩⟩
  have hu := congrArg (fun k ↦ (k t : ℝ)) h; dsimp only [thompsonShiftIooHom_apply] at hu
  rw [thompsonShiftIoo_apply_of_gt f u (by dsimp [t]; ring),
    thompsonShiftIoo_apply_of_gt g u (by dsimp [t]; ring)] at hu; linarith

private theorem val_thompsonSigmaUnit_apply (x : Set.Ioo (0 : ℝ) 1) :
    (thompsonSigmaUnit x : ℝ) =
      if x.val ≤ 1 / 2 then x.val / 2
      else if x.val ≤ 3 / 4 then x.val - 1 / 4 else 2 * x.val - 1 := rfl
private theorem val_thompsonSigmaUnit_symm_apply (x : Set.Ioo (0 : ℝ) 1) :
    (thompsonSigmaUnit.symm x : ℝ) =
      if x.val ≤ 1 / 4 then 2 * x.val
      else if x.val ≤ 1 / 2 then x.val + 1 / 4 else (x.val + 1) / 2 := rfl
private theorem val_thompsonTauUnit_apply (x : Set.Ioo (0 : ℝ) 1) :
    (thompsonTauUnit x : ℝ) =
      if x.val ≤ 1 / 2 then x.val
      else if x.val ≤ 3 / 4 then x.val / 2 + 1 / 4
      else if x.val ≤ 7 / 8 then x.val - 1 / 8 else 2 * x.val - 1 := rfl

theorem thompsonShiftIoo_sigmaUnit :
    thompsonShiftIooHom thompsonSigmaUnit = thompsonTauUnit := by
  ext t; dsimp only [thompsonShiftIooHom_apply]
  by_cases ht : t.val ≤ 1 / 2
  · rw [thompsonShiftIoo_apply_of_le _ ht, val_thompsonTauUnit_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  · let u : Set.Ioo (0 : ℝ) 1 :=
      ⟨2 * t.val - 1, ⟨by linarith [not_le.mp ht], by linarith [t.property.2]⟩⟩
    rw [thompsonShiftIoo_apply_of_gt _ u rfl, val_thompsonSigmaUnit_apply,
      val_thompsonTauUnit_apply]; dsimp only [u]; split_ifs <;> linarith

theorem thompsonShiftIoo_tauUnit :
    thompsonShiftIooHom thompsonTauUnit =
      thompsonSigmaUnit⁻¹ * thompsonTauUnit * thompsonSigmaUnit := by
  ext t; dsimp only [thompsonShiftIooHom_apply]; rw [RelIso.mul_apply, RelIso.mul_apply]
  change _ = (thompsonSigmaUnit.symm (thompsonTauUnit (thompsonSigmaUnit t)) : ℝ)
  by_cases h12 : t.val ≤ 1 / 2
  · rw [thompsonShiftIoo_apply_of_le _ h12]
    have hs : (thompsonSigmaUnit t : ℝ) = t.val / 2 := by
      rw [val_thompsonSigmaUnit_apply]; split_ifs; linarith
    have ht' : (thompsonTauUnit (thompsonSigmaUnit t) : ℝ) = t.val / 2 := by
      rw [val_thompsonTauUnit_apply, hs]; split_ifs <;> linarith
    rw [val_thompsonSigmaUnit_symm_apply, ht']; split_ifs <;> linarith
  · let u : Set.Ioo (0 : ℝ) 1 :=
      ⟨2 * t.val - 1, ⟨by linarith [not_le.mp h12], by linarith [t.property.2]⟩⟩
    rw [thompsonShiftIoo_apply_of_gt _ u rfl, val_thompsonTauUnit_apply]
    by_cases h34 : t.val ≤ 3 / 4
    · have hs : (thompsonSigmaUnit t : ℝ) = t.val - 1 / 4 := by
        rw [val_thompsonSigmaUnit_apply]; split_ifs; linarith
      have ht' : (thompsonTauUnit (thompsonSigmaUnit t) : ℝ) = t.val - 1 / 4 := by
        rw [val_thompsonTauUnit_apply, hs]; split_ifs <;> linarith
      rw [val_thompsonSigmaUnit_symm_apply, ht']; dsimp only [u]; split_ifs <;> linarith
    · have hs : (thompsonSigmaUnit t : ℝ) = 2 * t.val - 1 := by
        rw [val_thompsonSigmaUnit_apply]; split_ifs; linarith
      rw [val_thompsonSigmaUnit_symm_apply, val_thompsonTauUnit_apply, hs]
      dsimp only [u]; split_ifs <;> linarith

end ThompsonGroupF

open ThompsonGroupF

namespace ThompsonGroupFUnit

theorem closure_sigma_tau_eq_top :
    Subgroup.closure ({sigma, tau} : Set ThompsonGroupFUnit) = ⊤ := by
  rw [eq_top_iff]; rintro g -
  have hg : mulEquivReal g ∈ Subgroup.closure
      ({ThompsonGroupFReal.sigma, ThompsonGroupFReal.tau} : Set ThompsonGroupFReal) := by
    rw [ThompsonGroupFReal.closure_sigma_tau_eq_top]; trivial
  have himg : Subgroup.closure ({ThompsonGroupFReal.sigma, ThompsonGroupFReal.tau} :
      Set ThompsonGroupFReal) =
      (Subgroup.closure ({sigma, tau} : Set ThompsonGroupFUnit)).map
        mulEquivReal.toMonoidHom := by simp [MonoidHom.map_closure]
  rw [himg, Subgroup.mem_map] at hg
  rcases hg with ⟨g', hg', heq⟩; exact mulEquivReal.injective heq ▸ hg'

theorem thompsonShiftIoo_mem {g : Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1}
    (hg : g ∈ ThompsonGroupFUnit) : thompsonShiftIooHom g ∈ ThompsonGroupFUnit := by
  have hmem : ∀ y : ThompsonGroupFUnit,
      y ∈ Subgroup.closure ({sigma, tau} : Set ThompsonGroupFUnit) →
      thompsonShiftIooHom y.val ∈ ThompsonGroupFUnit := fun y hy ↦ by
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · rw [coe_sigma, thompsonShiftIoo_sigmaUnit]; exact tau.property
      · rw [coe_tau, thompsonShiftIoo_tauUnit]; exact (sigma⁻¹ * tau * sigma).property
    | one => rw [OneMemClass.coe_one, map_one]; exact one_mem _
    | mul _ _ _ _ hy₁ hy₂ => rw [Subgroup.coe_mul, map_mul]; exact mul_mem hy₁ hy₂
    | inv _ _ hy₁ => rw [InvMemClass.coe_inv, map_inv]; exact inv_mem hy₁
  exact hmem ⟨g, hg⟩ (by rw [closure_sigma_tau_eq_top]; trivial)

/-- Canonical shift endomorphism of `ThompsonGroupFUnit`, mapping `σ ↦ τ` and
`τ ↦ σ⁻¹ τ σ`. -/
noncomputable def shift : ThompsonGroupFUnit →* ThompsonGroupFUnit where
  toFun g := ⟨thompsonShiftIooHom g.val, thompsonShiftIoo_mem g.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

@[simp, grind =] theorem coe_shift (g : ThompsonGroupFUnit) :
    (shift g : Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1) = thompsonShiftIooHom g.val := rfl
@[simp, grind =] theorem shift_sigma : shift sigma = tau :=
  Subtype.ext (by rw [coe_shift, coe_sigma, thompsonShiftIoo_sigmaUnit]; rfl)
@[simp, grind =] theorem shift_tau : shift tau = sigma⁻¹ * tau * sigma :=
  Subtype.ext (by rw [coe_shift, coe_tau, thompsonShiftIoo_tauUnit]; rfl)
theorem shift_injective : Function.Injective shift := fun _ _ h ↦
  Subtype.ext (thompsonShiftIooHom_injective (congrArg Subtype.val h))

/-- Infinite generator sequence on `ThompsonGroupFUnit` transported from `ThompsonGroupFReal`. -/
noncomputable def gamma (n : ℕ) : ThompsonGroupFUnit :=
  mulEquivReal.symm (ThompsonGroupFReal.gamma n)

@[simp, grind =] theorem mulEquivReal_gamma (n : ℕ) :
    mulEquivReal (gamma n) = ThompsonGroupFReal.gamma n := mulEquivReal.apply_symm_apply _
@[simp, grind =] theorem gamma_zero : gamma 0 = sigma := by apply mulEquivReal.injective; simp
@[simp, grind =] theorem gamma_one : gamma 1 = tau := by
  apply mulEquivReal.injective
  rw [mulEquivReal_gamma, mulEquivReal_tau, ThompsonGroupFReal.gamma_of_pos Nat.one_pos]; simp

end ThompsonGroupFUnit

namespace ThompsonGroupFReal

@[simp, grind =] theorem gamma_one : gamma 1 = tau := by rw [gamma_of_pos Nat.one_pos]; simp

/-- Canonical shift endomorphism on `ThompsonGroupFReal`, obtained by transporting
`ThompsonGroupFUnit.shift` along `ThompsonGroupFUnit.mulEquivReal`. -/
noncomputable def shift : ThompsonGroupFReal →* ThompsonGroupFReal :=
  ThompsonGroupFUnit.mulEquivReal.toMonoidHom.comp
    (ThompsonGroupFUnit.shift.comp ThompsonGroupFUnit.mulEquivReal.symm.toMonoidHom)

theorem shift_def (g : ThompsonGroupFReal) :
    shift g = ThompsonGroupFUnit.mulEquivReal
      (ThompsonGroupFUnit.shift (ThompsonGroupFUnit.mulEquivReal.symm g)) := rfl
@[simp, grind =] theorem mulEquivReal_shift (g : ThompsonGroupFUnit) :
    ThompsonGroupFUnit.mulEquivReal (ThompsonGroupFUnit.shift g) =
      shift (ThompsonGroupFUnit.mulEquivReal g) := by simp [shift_def]
theorem shift_injective : Function.Injective shift :=
  ThompsonGroupFUnit.mulEquivReal.injective.comp
    (ThompsonGroupFUnit.shift_injective.comp ThompsonGroupFUnit.mulEquivReal.symm.injective)
@[simp, grind =] theorem shift_sigma : shift sigma = tau := by
  rw [← ThompsonGroupFUnit.mulEquivReal_sigma, ← mulEquivReal_shift,
    ThompsonGroupFUnit.shift_sigma, ThompsonGroupFUnit.mulEquivReal_tau]
@[simp, grind =] theorem shift_tau : shift tau = sigma⁻¹ * tau * sigma := by
  rw [← ThompsonGroupFUnit.mulEquivReal_tau, ← mulEquivReal_shift,
    ThompsonGroupFUnit.shift_tau, map_mul, map_mul, map_inv,
    ThompsonGroupFUnit.mulEquivReal_sigma, ThompsonGroupFUnit.mulEquivReal_tau]

@[simp, grind =] theorem shift_gamma (n : ℕ) : shift (gamma n) = gamma (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases k with _ | m
    · rw [gamma_one, shift_tau, ← gamma_zero, ← gamma_one]; exact gamma_conj_eq Nat.zero_lt_one
    · have hconj : gamma (m + 2) = (gamma 0)⁻¹ * gamma (m + 1) * gamma 0 :=
        (gamma_conj_eq (Nat.succ_pos m)).symm
      rw [hconj, map_mul, map_mul, map_inv, ih, gamma_zero, shift_sigma, ← gamma_one]
      exact gamma_conj_eq (by omega : 1 < m + 2)

theorem shift_gamma_unit (n : ℕ) :
    ThompsonGroupFUnit.shift (ThompsonGroupFUnit.gamma n) = ThompsonGroupFUnit.gamma (n + 1) := by
  apply ThompsonGroupFUnit.mulEquivReal.injective; simp [ThompsonGroupFUnit.mulEquivReal_gamma]

end ThompsonGroupFReal

/-! ### 2. Infinite presentation, seminormal form, and canonical isomorphism -/

namespace ThompsonGroupF

/-- The infinite-presentation relator $x_i^{-1} x_j x_i x_{j+1}^{-1}$ in `FreeGroup ℕ`. -/
def thompsonInfRelator (i j : ℕ) : FreeGroup ℕ :=
  (FreeGroup.of i)⁻¹ * FreeGroup.of j * FreeGroup.of i * (FreeGroup.of (j + 1))⁻¹
theorem thompsonInfRelator_def (i j : ℕ) :
    thompsonInfRelator i j =
      (FreeGroup.of i)⁻¹ * FreeGroup.of j * FreeGroup.of i * (FreeGroup.of (j + 1))⁻¹ := rfl

/-- The set of defining relators $\{ x_i^{-1} x_j x_i x_{j+1}^{-1} \mid i < j \}$ of $F_\infty$. -/
def thompsonInfRelators : Set (FreeGroup ℕ) :=
  { x : FreeGroup ℕ | ∃ i j : ℕ, i < j ∧ x = thompsonInfRelator i j }
@[simp, grind =] theorem mem_thompsonInfRelators_iff {x : FreeGroup ℕ} :
    x ∈ thompsonInfRelators ↔ ∃ i j : ℕ, i < j ∧ x = thompsonInfRelator i j := Iff.rfl

/-- The infinite presentation $F_\infty = \langle x_0, x_1, \dots \mid
x_i^{-1} x_j x_i = x_{j+1}\;(i < j) \rangle$ of Thompson's group $F$. -/
abbrev ThompsonFInfinitePresented : Type := PresentedGroup thompsonInfRelators

namespace ThompsonFInfinitePresented

/-- The $n$-th generator $x_n$ of `ThompsonFInfinitePresented`. -/
def of (n : ℕ) : ThompsonFInfinitePresented := PresentedGroup.of n
theorem of_def (n : ℕ) : of n = PresentedGroup.of n := rfl

/-- Universal property of `ThompsonFInfinitePresented`: any family `f : ℕ → G` satisfying
`(f i)⁻¹ * f j * f i = f (j + 1)` for `i < j` extends uniquely to a group homomorphism. -/
def toGroup {G : Type*} [Group G] (f : ℕ → G)
    (hf : ∀ {i j : ℕ}, i < j → (f i)⁻¹ * f j * f i = f (j + 1)) :
    ThompsonFInfinitePresented →* G :=
  PresentedGroup.toGroup (f := f) (by rintro _ ⟨i, j, hij, rfl⟩; simp [thompsonInfRelator, hf hij])
@[simp, grind =] theorem toGroup_of {G : Type*} [Group G] (f : ℕ → G)
    (hf : ∀ {i j : ℕ}, i < j → (f i)⁻¹ * f j * f i = f (j + 1)) (n : ℕ) :
    toGroup f hf (of n) = f n := PresentedGroup.toGroup.of _
@[ext] theorem hom_ext {G : Type*} [Group G] {φ ψ : ThompsonFInfinitePresented →* G}
    (h : ∀ n : ℕ, φ (of n) = ψ (of n)) : φ = ψ := PresentedGroup.ext h
theorem closure_range_of : Subgroup.closure (Set.range of) = ⊤ :=
  PresentedGroup.closure_range_of thompsonInfRelators

/-- Fundamental defining relation $x_i^{-1} x_j x_i = x_{j+1}$ for $i < j$. -/
theorem rel_conj {i j : ℕ} (hij : i < j) : (of i)⁻¹ * of j * of i = of (j + 1) := by
  have h1 : PresentedGroup.mk thompsonInfRelators (thompsonInfRelator i j) = 1 :=
    PresentedGroup.one_of_mem ⟨i, j, hij, rfl⟩
  rw [thompsonInfRelator] at h1; simp only [map_mul, map_inv] at h1
  exact eq_of_mul_inv_eq_one h1
theorem rel_conj_mul {i j : ℕ} (hij : i < j) : of j * of i = of i * of (j + 1) := by
  rw [← rel_conj hij]; group
theorem inv_mul_of_lt {i j : ℕ} (hij : i < j) : (of i)⁻¹ * of j = of (j + 1) * (of i)⁻¹ := by
  rw [← rel_conj hij]; group
theorem inv_mul_of_gt {i j : ℕ} (hji : j < i) : (of i)⁻¹ * of j = of j * (of (i + 1))⁻¹ := by
  rw [← rel_conj hji]; group
theorem inv_mul_inv_of_lt {i j : ℕ} (hij : i < j) :
    (of i)⁻¹ * (of j)⁻¹ = (of (j + 1))⁻¹ * (of i)⁻¹ := by
  rw [← rel_conj hij]; group

/-- The shift endomorphism of `ThompsonFInfinitePresented` sending `of n ↦ of (n + 1)`. -/
def shift : ThompsonFInfinitePresented →* ThompsonFInfinitePresented :=
  toGroup (fun n ↦ of (n + 1)) fun hij ↦ rel_conj (Nat.succ_lt_succ hij)
@[simp, grind =] theorem shift_of (n : ℕ) : shift (of n) = of (n + 1) :=
  toGroup_of (fun n ↦ of (n + 1)) (fun hij ↦ rel_conj (Nat.succ_lt_succ hij)) n
theorem shift_iterate_of (k n : ℕ) : (shift^[k]) (of n) = of (n + k) := by
  induction k generalizing n with
  | zero => simp | succ k ih => rw [Function.iterate_succ_apply, shift_of, ih]; ring_nf
theorem shift_iterate_one (k : ℕ) : (shift^[k]) (1 : ThompsonFInfinitePresented) = 1 := by
  induction k with | zero => rfl | succ _ ih => rw [Function.iterate_succ_apply', ih, map_one]
theorem shift_iterate_mul (k : ℕ) (x y : ThompsonFInfinitePresented) :
    (shift^[k]) (x * y) = (shift^[k]) x * (shift^[k]) y := by induction k with
  | zero => rfl | succ _ ih => simp only [Function.iterate_succ_apply', ih, map_mul]
theorem shift_iterate_inv (k : ℕ) (x : ThompsonFInfinitePresented) :
    (shift^[k]) x⁻¹ = ((shift^[k]) x)⁻¹ := by induction k with
  | zero => rfl | succ _ ih => simp only [Function.iterate_succ_apply', ih, map_inv]
theorem shift_iterate_zpow (k : ℕ) (x : ThompsonFInfinitePresented) (m : ℤ) :
    (shift^[k]) (x ^ m) = (shift^[k]) x ^ m := by induction k with
  | zero => rfl | succ _ ih => simp only [Function.iterate_succ_apply', ih, map_zpow]
theorem conj_shift (x : ThompsonFInfinitePresented) :
    (of 0)⁻¹ * shift x * of 0 = shift (shift x) := by
  have hhom : ((MulAut.conj (of 0)⁻¹).toMonoidHom.comp shift) = shift.comp shift := by
    ext n; simp only [MonoidHom.comp_apply, shift_of]; exact rel_conj (Nat.succ_pos n)
  exact DFunLike.congr_fun hhom x
theorem isConj_shift_shift (x : ThompsonFInfinitePresented) :
    IsConj (shift x) (shift (shift x)) :=
  isConj_iff.mpr ⟨(of 0)⁻¹, by simpa using conj_shift x⟩
theorem isConj_shift_iterate_succ (k : ℕ) (x : ThompsonFInfinitePresented) :
    IsConj (shift x) ((shift^[k + 1]) x) := by induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (by
      simpa [Function.iterate_succ_apply'] using isConj_shift_shift ((shift^[k]) x))

/-- Product of positive generators `of i` indexed by a list `l : List ℕ`. -/
def wordProd (l : List ℕ) : ThompsonFInfinitePresented := (l.map of).prod
/-- Product of inverse generators `(of i)⁻¹` indexed by a list `l : List ℕ`. -/
def invWordProd (l : List ℕ) : ThompsonFInfinitePresented := (l.map fun i ↦ (of i)⁻¹).prod

@[simp, grind =] theorem wordProd_nil : wordProd [] = 1 := rfl
@[simp, grind =] theorem wordProd_cons (a : ℕ) (l : List ℕ) :
    wordProd (a :: l) = of a * wordProd l := rfl
@[simp, grind =] theorem wordProd_append (l₁ l₂ : List ℕ) :
    wordProd (l₁ ++ l₂) = wordProd l₁ * wordProd l₂ := by simp [wordProd]
@[simp, grind =] theorem wordProd_replicate (n a : ℕ) :
    wordProd (List.replicate n a) = of a ^ n := by simp [wordProd]
@[simp, grind =] theorem wordProd_map_succ (l : List ℕ) :
    wordProd (l.map (· + 1)) = shift (wordProd l) := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]
@[simp, grind =] theorem wordProd_map_add (k : ℕ) (l : List ℕ) :
    wordProd (l.map (· + k)) = (shift^[k]) (wordProd l) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show l.map (· + (k + 1)) = (l.map (· + k)).map (· + 1) by rw [List.map_map]; rfl,
      wordProd_map_succ, ih, Function.iterate_succ_apply']
@[simp, grind =] theorem invWordProd_nil : invWordProd [] = 1 := rfl
@[simp, grind =] theorem invWordProd_cons (a : ℕ) (l : List ℕ) :
    invWordProd (a :: l) = (of a)⁻¹ * invWordProd l := rfl
@[simp, grind =] theorem invWordProd_append (l₁ l₂ : List ℕ) :
    invWordProd (l₁ ++ l₂) = invWordProd l₁ * invWordProd l₂ := by simp [invWordProd]
@[simp, grind =] theorem invWordProd_reverse (l : List ℕ) :
    invWordProd l.reverse = (wordProd l)⁻¹ := by
  induction l with | nil => simp | cons _ _ ih => simp [ih, mul_inv_rev]

private def insertSorted (k : ℕ) : List ℕ → List ℕ
  | [] => [k]
  | a :: l => if k ≤ a then k :: a :: l else a :: insertSorted (k + 1) l
private theorem wordProd_insertSorted (k : ℕ) (l : List ℕ) :
    wordProd (insertSorted k l) = of k * wordProd l := by
  induction l generalizing k with
  | nil => simp [insertSorted]
  | cons a l ih =>
    dsimp only [insertSorted]; split_ifs with hka
    · simp
    · rw [wordProd_cons, ih, ← mul_assoc, ← rel_conj_mul (not_le.mp hka), mul_assoc,
        ← wordProd_cons]
private theorem pairwise_insertSorted (k : ℕ) (l : List ℕ) (hl : l.Pairwise (· ≤ ·)) :
    (insertSorted k l).Pairwise (· ≤ ·) ∧
      ∀ {m : ℕ}, m ≤ k → (∀ x ∈ l, m ≤ x) → ∀ x ∈ insertSorted k l, m ≤ x := by
  induction l generalizing k with
  | nil =>
    refine ⟨List.pairwise_singleton _ _, fun hmk _ x hx ↦ ?_⟩
    simp only [insertSorted, List.mem_singleton] at hx; exact hx ▸ hmk
  | cons a l ih =>
    dsimp only [insertSorted]; split_ifs with hka
    · refine ⟨List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hl⟩, fun hmk hml x hx ↦ ?_⟩
      · rcases List.mem_cons.mp hx with hxa | hx
        · exact hxa ▸ hka
        · exact hka.trans ((List.pairwise_cons.mp hl).1 x hx)
      · rcases List.mem_cons.mp hx with hxk | hx
        · exact hxk ▸ hmk
        · exact hml x hx
    · have hl' := List.pairwise_cons.mp hl
      obtain ⟨hpw, hbd⟩ := ih (k + 1) hl'.2
      have hbd' := hbd (show a ≤ k + 1 by omega) hl'.1
      refine ⟨List.pairwise_cons.mpr ⟨hbd', hpw⟩, fun hmk hml x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with hxa | hx
      · exact hxa ▸ hml a List.mem_cons_self
      · exact (hml a List.mem_cons_self).trans (hbd' x hx)
private def insertInvSorted (k : ℕ) : List ℕ → List ℕ
  | [] => [k]
  | b :: l => if b ≤ k then k :: b :: l else (b + 1) :: insertInvSorted k l
private theorem invWordProd_insertInvSorted (k : ℕ) (l : List ℕ) :
    invWordProd (insertInvSorted k l) = (of k)⁻¹ * invWordProd l := by
  induction l with
  | nil => simp [insertInvSorted]
  | cons b l ih =>
    dsimp only [insertInvSorted]; split_ifs with hbk
    · simp
    · rw [invWordProd_cons, ih, ← mul_assoc, ← inv_mul_inv_of_lt (not_le.mp hbk), mul_assoc,
        ← invWordProd_cons]
private theorem pairwise_insertInvSorted (k : ℕ) (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) :
    (insertInvSorted k l).Pairwise (· ≥ ·) ∧
      ∀ {M : ℕ}, k ≤ M → (∀ x ∈ l, x ≤ M) → ∀ x ∈ insertInvSorted k l, x ≤ M + 1 := by
  induction l with
  | nil =>
    refine ⟨List.pairwise_singleton _ _, fun hkM _ x hx ↦ ?_⟩
    simp only [insertInvSorted, List.mem_singleton] at hx; omega
  | cons b l ih =>
    dsimp only [insertInvSorted]; split_ifs with hbk
    · refine ⟨List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hl⟩, fun hkM hbM x hx ↦ ?_⟩
      · rcases List.mem_cons.mp hx with hxb | hx
        · exact hxb ▸ hbk
        · exact ((List.pairwise_cons.mp hl).1 x hx).trans hbk
      · rcases List.mem_cons.mp hx with hxk | hx
        · omega
        · exact (hbM x hx).trans (Nat.le_succ _)
    · have hl' := List.pairwise_cons.mp hl
      obtain ⟨hpw, hbd⟩ := ih hl'.2; have hbd' := hbd (show k ≤ b by omega) hl'.1
      refine ⟨List.pairwise_cons.mpr ⟨hbd', hpw⟩, fun hkM hbM x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with hxb | hx
      · rw [hxb]; exact Nat.add_le_add_right (hbM b List.mem_cons_self) 1
      · exact (hbd' x hx).trans (Nat.add_le_add_right (hbM b List.mem_cons_self) 1)
private theorem inv_mul_wordProd_of_forall_lt (k : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, k < x) :
    (of k)⁻¹ * wordProd l = wordProd (l.map (· + 1)) * (of k)⁻¹ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [wordProd_cons, ← mul_assoc, inv_mul_of_lt (hl a List.mem_cons_self), mul_assoc,
      ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx), List.map_cons, wordProd_cons, mul_assoc]
private def invMulWord (k : ℕ) : List ℕ → List ℕ × Option ℕ
  | [] => ([], some k)
  | a :: l => if k = a then (l, none)
    else if k < a then ((a :: l).map (· + 1), some k)
    else let res := invMulWord (k + 1) l; (a :: res.1, res.2)
private def optInv : Option ℕ → ThompsonFInfinitePresented | none => 1 | some j => (of j)⁻¹
private theorem invMulWord_spec (k : ℕ) (u : List ℕ) (hu : u.Pairwise (· ≤ ·)) :
    (invMulWord k u).1.Pairwise (· ≤ ·) ∧
      (∀ {m : ℕ}, (∀ x ∈ u, m ≤ x) → ∀ x ∈ (invMulWord k u).1, m ≤ x) ∧
      wordProd (invMulWord k u).1 * optInv (invMulWord k u).2 = (of k)⁻¹ * wordProd u := by
  induction u generalizing k with
  | nil => simp [invMulWord, optInv]
  | cons a l ih =>
    dsimp only [invMulWord]; split_ifs with hka hlt
    · refine ⟨(List.pairwise_cons.mp hu).2, fun hm x hx ↦ hm x (List.mem_cons_of_mem a hx), ?_⟩
      subst hka; simp [optInv, ← mul_assoc]
    · have hu' := List.pairwise_cons.mp hu
      have hall : ∀ x ∈ a :: l, k < x := fun x hx ↦ by
        rcases List.mem_cons.mp hx with hxa | hx
        · exact hxa ▸ hlt
        · exact lt_of_lt_of_le hlt (hu'.1 x hx)
      refine ⟨hu.map (· + 1) (fun _ _ h ↦ Nat.add_le_add_right h 1), ?_,
        (inv_mul_wordProd_of_forall_lt k (a :: l) hall).symm⟩
      intro m hm x hx; rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact (hm y hy).trans (Nat.le_succ y)
    · have ha_lt : a < k := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hka)
      have hu' := List.pairwise_cons.mp hu
      obtain ⟨hpw, hbd, heq⟩ := ih (k + 1) hu'.2; have hbd' := hbd hu'.1
      refine ⟨List.pairwise_cons.mpr ⟨hbd', hpw⟩, fun hm x hx ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hx with hxa | hx
        · exact hxa ▸ hm a List.mem_cons_self
        · exact (hm a List.mem_cons_self).trans (hbd' x hx)
      · rw [wordProd_cons, mul_assoc, heq, ← mul_assoc, ← inv_mul_of_gt ha_lt, mul_assoc,
          ← wordProd_cons]
private theorem exists_wordProd_invWordProd_of_list (L : List (ℕ × Bool)) :
    ∃ u v : List ℕ, u.Pairwise (· ≤ ·) ∧ v.Pairwise (· ≥ ·) ∧
      PresentedGroup.mk thompsonInfRelators (FreeGroup.mk L) = wordProd u * invWordProd v := by
  induction L with
  | nil =>
    refine ⟨[], [], List.Pairwise.nil, List.Pairwise.nil, ?_⟩
    change PresentedGroup.mk thompsonInfRelators 1 = 1; simp
  | cons p L ih =>
    rcases p with ⟨k, b⟩; rcases ih with ⟨u, v, hu, hv, ih⟩
    cases b
    · have hstep : PresentedGroup.mk thompsonInfRelators (FreeGroup.mk ((k, false) :: L)) =
          (of k)⁻¹ * PresentedGroup.mk thompsonInfRelators (FreeGroup.mk L) := by
        rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul]
        change PresentedGroup.mk thompsonInfRelators
          (FreeGroup.mk (FreeGroup.invRev [(k, true)])) * _ = _
        rw [← FreeGroup.inv_mk, map_inv]; rfl
      rw [hstep, ih]; obtain ⟨hpw, _, heq⟩ := invMulWord_spec k u hu
      cases hopt : (invMulWord k u).2 with
      | none =>
        refine ⟨(invMulWord k u).1, v, hpw, hv, ?_⟩
        rw [← mul_assoc, ← heq, hopt, optInv, mul_one]
      | some j =>
        refine ⟨(invMulWord k u).1, insertInvSorted j v, hpw,
          (pairwise_insertInvSorted j v hv).1, ?_⟩
        rw [← mul_assoc, ← heq, hopt, optInv, mul_assoc, invWordProd_insertInvSorted]
    · have hstep : PresentedGroup.mk thompsonInfRelators (FreeGroup.mk ((k, true) :: L)) =
          of k * PresentedGroup.mk thompsonInfRelators (FreeGroup.mk L) := by
        rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul]; rfl
      exact ⟨insertSorted k u, v, (pairwise_insertSorted k u hu).1, hv, by
        rw [hstep, ih, ← mul_assoc, wordProd_insertSorted]⟩

/-- Every element of `ThompsonFInfinitePresented` admits a seminormal form
`wordProd u * (wordProd v)⁻¹` with `u, v : List ℕ` sorted non-decreasingly. -/
theorem exists_wordProd_mul_inv_sorted (x : ThompsonFInfinitePresented) :
    ∃ u v : List ℕ, u.Pairwise (· ≤ ·) ∧ v.Pairwise (· ≤ ·) ∧
      x = wordProd u * (wordProd v)⁻¹ := by
  induction x using PresentedGroup.induction_on with
  | H z =>
    induction z using Quot.inductionOn with
    | h L =>
      obtain ⟨u, v, hu, hv, h⟩ := exists_wordProd_invWordProd_of_list L
      refine ⟨u, v.reverse, hu, List.pairwise_reverse.mpr (by simpa using hv), ?_⟩
      rw [← invWordProd_reverse, List.reverse_reverse]; exact h

/-- Canonical homomorphism `ThompsonFInfinitePresented →* ThompsonGroupFReal` sending
`of n ↦ ThompsonGroupFReal.gamma n`. -/
noncomputable def gammaHom : ThompsonFInfinitePresented →* ThompsonGroupFReal :=
  toGroup ThompsonGroupFReal.gamma fun h ↦ ThompsonGroupFReal.gamma_conj_eq h
@[simp, grind =] theorem gammaHom_of (n : ℕ) :
    gammaHom (of n) = ThompsonGroupFReal.gamma n := toGroup_of _ _ n
theorem gammaHom_comp_shift :
    gammaHom.comp shift = ThompsonGroupFReal.shift.comp gammaHom := by ext n; simp
theorem gammaHom_shift (x : ThompsonFInfinitePresented) :
    gammaHom (shift x) = ThompsonGroupFReal.shift (gammaHom x) :=
  DFunLike.congr_fun gammaHom_comp_shift x
theorem gammaHom_shift_iterate (k : ℕ) (x : ThompsonFInfinitePresented) :
    gammaHom ((shift^[k]) x) = (ThompsonGroupFReal.shift^[k]) (gammaHom x) := by
  induction k with
  | zero => rfl
  | succ _ ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', gammaHom_shift, ih]

private theorem gamma_apply_of_pos_of_nonpos {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ≤ 0) :
    (ThompsonGroupFReal.gamma n : ℝ ≃o ℝ) x = x := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn
  rw [ThompsonGroupFReal.gamma_apply_of_pos hn, thompsonTauReal_of_nonpos (by linarith)]; ring
private theorem gammaHom_wordProd_apply_zero_of_ge_one {u : List ℕ} (hu : ∀ a ∈ u, 1 ≤ a) :
    (gammaHom (wordProd u) : ℝ ≃o ℝ) 0 = 0 := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [wordProd_cons, map_mul, Subgroup.coe_mul, RelIso.mul_apply,
      ih (fun x hx ↦ hu x (List.mem_cons_of_mem a hx)), gammaHom_of]
    exact gamma_apply_of_pos_of_nonpos (hu a List.mem_cons_self) le_rfl
private theorem splitSortedCountZero (u : List ℕ) (hu : u.Pairwise (· ≤ ·)) :
    ∃ (c : ℕ) (u' : List ℕ),
      u = List.replicate c 0 ++ u' ∧ u'.Pairwise (· ≤ ·) ∧ ∀ a ∈ u', 1 ≤ a := by
  induction u with
  | nil => exact ⟨0, [], rfl, List.Pairwise.nil, fun _ h ↦ by simp at h⟩
  | cons a u ih =>
    have hu' := List.pairwise_cons.mp hu
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · obtain ⟨c, u', hrec, hpw, hge⟩ := ih hu'.2
      exact ⟨c + 1, u', by rw [List.replicate_succ, List.cons_append, ← hrec], hpw, hge⟩
    · refine ⟨0, a :: u, rfl, hu, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with hxa | hx
      · exact hxa ▸ ha
      · exact Nat.lt_of_lt_of_le ha (hu'.1 x hx)
private theorem gammaHom_wordProd_apply_zero_of_sorted {u : List ℕ} (hu : u.Pairwise (· ≤ ·)) :
    ∃ c : ℕ, (c = 0 → ∀ a ∈ u, 1 ≤ a) ∧
      (c ≠ 0 → ∃ u' : List ℕ, u = 0 :: u' ∧ u'.Pairwise (· ≤ ·)) ∧
      (gammaHom (wordProd u) : ℝ ≃o ℝ) 0 = -(c : ℝ) := by
  obtain ⟨c, u', rfl, _, hge⟩ := splitSortedCountZero u hu
  refine ⟨c, ?_, ?_, ?_⟩
  · intro hc; subst hc; simpa using hge
  · intro hc; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
    rw [List.replicate_succ, List.cons_append] at hu
    exact ⟨List.replicate k 0 ++ u', rfl, (List.pairwise_cons.mp hu).2⟩
  · rw [wordProd_append, wordProd_replicate, map_mul, map_pow, Subgroup.coe_mul,
      Subgroup.coe_pow, RelIso.mul_apply, gammaHom_wordProd_apply_zero_of_ge_one hge,
      gammaHom_of, ThompsonGroupFReal.gamma_zero, ThompsonGroupFReal.coe_sigma]
    change (thompsonSigmaReal ^ (c : ℕ) : ℝ ≃o ℝ) 0 = -(c : ℝ)
    rw [← zpow_natCast, thompsonSigmaReal_zpow_apply]; simp
private theorem list_map_sub_add_cancel (u : List ℕ) (hge : ∀ a ∈ u, 1 ≤ a) :
    (u.map (· - 1)).map (· + 1) = u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have ha := hge a List.mem_cons_self
    rw [List.map_cons, List.map_cons, ih fun x hx ↦ hge x (List.mem_cons_of_mem a hx)]
    congr 1; omega
private theorem list_sum_map_sub_one (u : List ℕ) (hge : ∀ a ∈ u, 1 ≤ a) :
    (u.map (· - 1)).sum + u.length = u.sum := by
  induction u with
  | nil => simp
  | cons a u ih =>
    have ha := hge a List.mem_cons_self
    have ih' := ih (fun x hx ↦ hge x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons] at ih' ⊢; omega
private theorem eq_one_of_gammaHom_eq_one_aux :
    ∀ L S : ℕ, ∀ u v : List ℕ, u.length + v.length ≤ L → u.sum + v.sum ≤ S →
      u.Pairwise (· ≤ ·) → v.Pairwise (· ≤ ·) →
      gammaHom (wordProd u * (wordProd v)⁻¹) = 1 → wordProd u * (wordProd v)⁻¹ = 1 := by
  intro L; induction L using Nat.strong_induction_on with
  | ind L ihL =>
    intro S; induction S using Nat.strong_induction_on with
    | ind S ihS =>
      intro u v hlen hsum hu hv hker
      have heq : gammaHom (wordProd u) = gammaHom (wordProd v) := by
        rw [map_mul, map_inv, mul_inv_eq_one] at hker; exact hker
      obtain ⟨cu, hu0, huc, hval_u⟩ := gammaHom_wordProd_apply_zero_of_sorted hu
      obtain ⟨cv, hv0, hvc, hval_v⟩ := gammaHom_wordProd_apply_zero_of_sorted hv
      have hval_eq : (gammaHom (wordProd u) : ℝ ≃o ℝ) 0 = (gammaHom (wordProd v) : ℝ ≃o ℝ) 0 := by
        rw [heq]
      rw [hval_u, hval_v] at hval_eq
      have hceq : cu = cv := by exact_mod_cast (show (cu : ℝ) = (cv : ℝ) by linarith)
      subst hceq; by_cases hc : cu = 0
      · have hgeu := hu0 hc; have hgev := hv0 hc
        by_cases hemp : u.length + v.length = 0
        · simp [List.eq_nil_of_length_eq_zero (by omega : u.length = 0),
            List.eq_nil_of_length_eq_zero (by omega : v.length = 0)]
        · let u₁ : List ℕ := u.map (· - 1); let v₁ : List ℕ := v.map (· - 1)
          have hshift_eq : shift (wordProd u₁ * (wordProd v₁)⁻¹) =
              wordProd u * (wordProd v)⁻¹ := by
            rw [map_mul, map_inv, ← wordProd_map_succ, ← wordProd_map_succ,
              list_map_sub_add_cancel u hgeu, list_map_sub_add_cancel v hgev]
          have hker₁ : gammaHom (wordProd u₁ * (wordProd v₁)⁻¹) = 1 := by
            apply ThompsonGroupFReal.shift_injective
            rw [← gammaHom_shift, hshift_eq, hker, map_one]
          have hsu := list_sum_map_sub_one u hgeu; have hsv := list_sum_map_sub_one v hgev
          have hltS : u₁.sum + v₁.sum < S := by dsimp only [u₁, v₁]; omega
          have h1 := ihS (u₁.sum + v₁.sum) hltS u₁ v₁ (by simpa [u₁, v₁] using hlen)
            le_rfl (hu.map (· - 1) fun _ _ h ↦ Nat.sub_le_sub_right h 1)
            (hv.map (· - 1) fun _ _ h ↦ Nat.sub_le_sub_right h 1) hker₁
          rw [← hshift_eq, h1, map_one]
      · obtain ⟨u', rfl, hpu'⟩ := huc hc; obtain ⟨v', rfl, hpv'⟩ := hvc hc
        have hconj_word : wordProd (0 :: u') * (wordProd (0 :: v'))⁻¹ =
            of 0 * (wordProd u' * (wordProd v')⁻¹) * (of 0)⁻¹ := by simp [mul_inv_rev, mul_assoc]
        have hker' : gammaHom (wordProd u' * (wordProd v')⁻¹) = 1 := by
          rw [hconj_word, map_mul, map_mul, map_inv] at hker
          exact conj_injective (x := gammaHom (of 0)) (by simpa [mul_assoc] using hker)
        have hltL : u'.length + v'.length < L := by simp only [List.length_cons] at hlen; omega
        have h1 := ihL (u'.length + v'.length) hltL (u'.sum + v'.sum) u' v' le_rfl le_rfl
          hpu' hpv' hker'
        rw [hconj_word, h1, mul_one, mul_inv_cancel]

theorem gammaHom_injective : Function.Injective gammaHom := by
  rw [injective_iff_map_eq_one]; intro x hx
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_wordProd_mul_inv_sorted x
  exact eq_one_of_gammaHom_eq_one_aux (u.length + v.length) (u.sum + v.sum) u v le_rfl le_rfl
    hu hv hx
theorem gammaHom_surjective : Function.Surjective gammaHom := by
  intro g
  have hg : g ∈ Subgroup.closure
      ({ThompsonGroupFReal.sigma, ThompsonGroupFReal.tau} : Set ThompsonGroupFReal) := by
    rw [ThompsonGroupFReal.closure_sigma_tau_eq_top]; trivial
  have himg : Subgroup.closure ({ThompsonGroupFReal.sigma, ThompsonGroupFReal.tau} :
      Set ThompsonGroupFReal) ≤ gammaHom.range := by
    rw [Subgroup.closure_le]; rintro _ (rfl | rfl)
    · exact ⟨of 0, by simp⟩
    · exact ⟨of 1, by simp⟩
  exact himg hg

theorem shift_injective : Function.Injective shift := fun x y h ↦
  gammaHom_injective
    (ThompsonGroupFReal.shift_injective (by rw [← gammaHom_shift, ← gammaHom_shift, h]))

end ThompsonFInfinitePresented

/-- Canonical group isomorphism `ThompsonFInfinitePresented ≃* ThompsonGroupFReal` sending
`ThompsonFInfinitePresented.of n ↦ ThompsonGroupFReal.gamma n`. -/
noncomputable def thompsonFInfinitePresentedMulEquivReal :
    ThompsonFInfinitePresented ≃* ThompsonGroupFReal :=
  MulEquiv.ofBijective ThompsonFInfinitePresented.gammaHom
    ⟨ThompsonFInfinitePresented.gammaHom_injective,
      ThompsonFInfinitePresented.gammaHom_surjective⟩

@[simp, grind =] theorem thompsonFInfinitePresentedMulEquivReal_of (n : ℕ) :
    thompsonFInfinitePresentedMulEquivReal (ThompsonFInfinitePresented.of n) =
      ThompsonGroupFReal.gamma n := ThompsonFInfinitePresented.gammaHom_of n
@[simp, grind =] theorem thompsonFInfinitePresentedMulEquivReal_shift
    (x : ThompsonFInfinitePresented) :
    thompsonFInfinitePresentedMulEquivReal (ThompsonFInfinitePresented.shift x) =
      ThompsonGroupFReal.shift (thompsonFInfinitePresentedMulEquivReal x) :=
  ThompsonFInfinitePresented.gammaHom_shift x

/-- Canonical group isomorphism `ThompsonFInfinitePresented ≃* ThompsonGroupFUnit` sending
`ThompsonFInfinitePresented.of n ↦ ThompsonGroupFUnit.gamma n`. -/
noncomputable def thompsonFInfinitePresentedMulEquivUnit :
    ThompsonFInfinitePresented ≃* ThompsonGroupFUnit :=
  thompsonFInfinitePresentedMulEquivReal.trans ThompsonGroupFUnit.mulEquivReal.symm

@[simp, grind =] theorem thompsonFInfinitePresentedMulEquivUnit_of (n : ℕ) :
    thompsonFInfinitePresentedMulEquivUnit (ThompsonFInfinitePresented.of n) =
      ThompsonGroupFUnit.gamma n := by
  simp [thompsonFInfinitePresentedMulEquivUnit, ThompsonGroupFUnit.gamma]
@[simp, grind =] theorem thompsonFInfinitePresentedMulEquivUnit_shift
    (x : ThompsonFInfinitePresented) :
    thompsonFInfinitePresentedMulEquivUnit (ThompsonFInfinitePresented.shift x) =
      ThompsonGroupFUnit.shift (thompsonFInfinitePresentedMulEquivUnit x) := by
  apply ThompsonGroupFUnit.mulEquivReal.injective; simp [thompsonFInfinitePresentedMulEquivUnit]

/-! ### 3. Freyd–Heller Lemma L4 -/

namespace ThompsonFInfinitePresented

private theorem exists_min_of_sorted_ne_nil (u v : List ℕ)
    (hu : u.Pairwise (· ≤ ·)) (hv : v.Pairwise (· ≤ ·)) (hne : u ≠ [] ∨ v ≠ []) :
    ∃ m : ℕ, (m ∈ u ∨ m ∈ v) ∧ (∀ a ∈ u, m ≤ a) ∧ (∀ b ∈ v, m ≤ b) := by
  cases u with
  | nil => cases v with
    | nil => rcases hne with h | h <;> exact absurd rfl h
    | cons b v =>
      exact ⟨b, Or.inr List.mem_cons_self, fun _ h ↦ by simp at h, fun x hx ↦ by
        rcases List.mem_cons.mp hx with hxb | hx
        · exact hxb ▸ le_rfl
        · exact (List.pairwise_cons.mp hv).1 x hx⟩
  | cons a u => cases v with
    | nil =>
      exact ⟨a, Or.inl List.mem_cons_self, fun x hx ↦ by
        rcases List.mem_cons.mp hx with hxa | hx
        · exact hxa ▸ le_rfl
        · exact (List.pairwise_cons.mp hu).1 x hx, fun _ h ↦ by simp at h⟩
    | cons b v =>
      refine ⟨min a b, ?_, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · rcases le_total a b with hab | hba
        · rw [min_eq_left hab]; exact Or.inl List.mem_cons_self
        · rw [min_eq_right hba]; exact Or.inr List.mem_cons_self
      · rcases List.mem_cons.mp hx with hxa | hx
        · exact hxa ▸ min_le_left a b
        · exact (min_le_left a b).trans ((List.pairwise_cons.mp hu).1 x hx)
      · rcases List.mem_cons.mp hy with hyb | hy
        · exact hyb ▸ min_le_right a b
        · exact (min_le_right a b).trans ((List.pairwise_cons.mp hv).1 y hy)

private theorem splitSortedMin (m : ℕ) (u : List ℕ) (hu : u.Pairwise (· ≤ ·))
    (hge : ∀ a ∈ u, m ≤ a) :
    ∃ (p : ℕ) (u' : List ℕ),
      u = List.replicate p m ++ u' ∧ u'.Pairwise (· ≤ ·) ∧ ∀ a ∈ u', m + 1 ≤ a := by
  induction u with
  | nil => exact ⟨0, [], rfl, List.Pairwise.nil, fun _ h ↦ by simp at h⟩
  | cons a u ih =>
    have hu' := List.pairwise_cons.mp hu
    by_cases ham : a = m
    · subst ham
      obtain ⟨p, u', hrec, hpw, hgt⟩ := ih hu'.2 (fun x hx ↦ hge x (List.mem_cons_of_mem a hx))
      exact ⟨p + 1, u', by rw [List.replicate_succ, List.cons_append, ← hrec], hpw, hgt⟩
    · have hma : m + 1 ≤ a := by have := hge a List.mem_cons_self; omega
      refine ⟨0, a :: u, rfl, hu, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with hxa | hx
      · exact hxa ▸ hma
      · exact hma.trans (hu'.1 x hx)

private theorem wordProd_map_sub_add (k : ℕ) (u : List ℕ) (hu : ∀ a ∈ u, k ≤ a) :
    (shift^[k]) (wordProd (u.map (· - k))) = wordProd u := by
  rw [← wordProd_map_add, List.map_map]
  have hid : u.map ((· + k) ∘ (· - k)) = u := by
    conv_rhs => rw [← List.map_id u]
    exact List.map_congr_left fun a ha ↦ Nat.sub_add_cancel (hu a ha)
  rw [hid]

private theorem freydHeller_L4_aux :
    ∀ L : ℕ, ∀ u v : List ℕ, u.length + v.length ≤ L →
      u.Pairwise (· ≤ ·) → v.Pairwise (· ≤ ·) → wordProd u * (wordProd v)⁻¹ ≠ 1 →
      ∃ (i : Fin 2) (n : ℤ) (b : ThompsonFInfinitePresented),
        n ≠ 0 ∧ IsConj (of i.val ^ n * (shift^[i.val + 1]) b) (wordProd u * (wordProd v)⁻¹) := by
  intro L; induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro u v hlen hu hv hne
    have hne_nil : u ≠ [] ∨ v ≠ [] := by
      by_contra h; push Not at h; simp [h.1, h.2] at hne
    obtain ⟨m, hm_mem, hmu, hmv⟩ := exists_min_of_sorted_ne_nil u v hu hv hne_nil
    have handle_le_one : ∀ (i : Fin 2) (u₀ v₀ : List ℕ),
        u₀.length + v₀.length ≤ L → u₀.Pairwise (· ≤ ·) → v₀.Pairwise (· ≤ ·) →
        (i.val ∈ u₀ ∨ i.val ∈ v₀) → (∀ a ∈ u₀, i.val ≤ a) → (∀ b ∈ v₀, i.val ≤ b) →
        wordProd u₀ * (wordProd v₀)⁻¹ ≠ 1 →
        ∃ (i' : Fin 2) (n' : ℤ) (b' : ThompsonFInfinitePresented),
          n' ≠ 0 ∧ IsConj (of i'.val ^ n' * (shift^[i'.val + 1]) b')
            (wordProd u₀ * (wordProd v₀)⁻¹) := by
      intro i u₀ v₀ hlen₀ hu₀ hv₀ hi_mem hiu hiv hne₀
      obtain ⟨p, u', rfl, hpu', hgt_u'⟩ := splitSortedMin i.val u₀ hu₀ hiu
      obtain ⟨q, v', rfl, hpv', hgt_v'⟩ := splitSortedMin i.val v₀ hv₀ hiv
      have hpq : p ≠ 0 ∨ q ≠ 0 := by
        rcases hi_mem with h | h <;> rw [List.mem_append, List.mem_replicate] at h
        · exact h.elim (fun h1 ↦ Or.inl h1.1) fun h1 ↦ absurd (hgt_u' i.val h1) (by omega)
        · exact h.elim (fun h1 ↦ Or.inr h1.1) fun h1 ↦ absurd (hgt_v' i.val h1) (by omega)
      let b₀ := wordProd (u'.map (· - (i.val + 1))) * (wordProd (v'.map (· - (i.val + 1))))⁻¹
      have hb₀ : (shift^[i.val + 1]) b₀ = wordProd u' * (wordProd v')⁻¹ := by
        dsimp only [b₀]; rw [shift_iterate_mul, shift_iterate_inv,
          wordProd_map_sub_add (i.val + 1) u' hgt_u', wordProd_map_sub_add (i.val + 1) v' hgt_v']
      have hconj_step : IsConj (of i.val ^ ((p : ℤ) - (q : ℤ)) * (shift^[i.val + 1]) b₀)
          (wordProd (List.replicate p i.val ++ u') * (wordProd
              (List.replicate q i.val ++ v'))⁻¹) := by
        rw [hb₀]; refine isConj_iff.mpr ⟨of i.val ^ (q : ℤ), ?_⟩
        rw [wordProd_append, wordProd_append, wordProd_replicate, wordProd_replicate,
          mul_inv_rev, zpow_sub, zpow_natCast, zpow_natCast]; group
      by_cases hneq : (p : ℤ) - (q : ℤ) ≠ 0
      · exact ⟨i, (p : ℤ) - (q : ℤ), b₀, hneq, hconj_step⟩
      · have hp_eq_q : p = q := by omega
        have hp_pos : 1 ≤ p := by omega
        have hconj_rem : IsConj (wordProd u' * (wordProd v')⁻¹)
            (wordProd (List.replicate p i.val ++ u') *
              (wordProd (List.replicate q i.val ++ v'))⁻¹) := by
          simpa [show (p : ℤ) - (q : ℤ) = 0 by omega, hb₀] using hconj_step
        have hne' : wordProd u' * (wordProd v')⁻¹ ≠ 1 := fun h1 ↦
          hne₀ (by rwa [h1, isConj_one_right] at hconj_rem)
        have hltL : u'.length + v'.length < L := by
          simp only [List.length_append, List.length_replicate] at hlen₀; omega
        obtain ⟨i', n', b', hn', hconj'⟩ :=
          ih (u'.length + v'.length) hltL u' v' le_rfl hpu' hpv' hne'
        exact ⟨i', n', b', hn', hconj'.trans hconj_rem⟩
    by_cases hm : m ≤ 1
    · exact handle_le_one ⟨m, Nat.lt_succ_of_le hm⟩ u v hlen hu hv hm_mem hmu hmv hne
    · let k : ℕ := m - 1; have hk1 : 1 ≤ k := by omega
      let u₁ : List ℕ := u.map (· - k); let v₁ : List ℕ := v.map (· - k)
      have hge1_u₁ : ∀ a ∈ u₁, 1 ≤ a := fun _ ha ↦ by
        rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩; have := hmu x hx; omega
      have hge1_v₁ : ∀ b ∈ v₁, 1 ≤ b := fun _ hb ↦ by
        rcases List.mem_map.mp hb with ⟨y, hy, rfl⟩; have := hmv y hy; omega
      have h1_mem : 1 ∈ u₁ ∨ 1 ∈ v₁ := hm_mem.elim
        (fun h ↦ Or.inl (List.mem_map.mpr ⟨m, h, by omega⟩))
        (fun h ↦ Or.inr (List.mem_map.mpr ⟨m, h, by omega⟩))
      let y₁ := wordProd u₁ * (wordProd v₁)⁻¹
      let z := wordProd (u₁.map (· - 1)) * (wordProd (v₁.map (· - 1)))⁻¹
      have hy₁_shift : y₁ = shift z := by
        dsimp only [y₁, z]; rw [map_mul, map_inv, ← Function.iterate_one shift,
          wordProd_map_sub_add 1 u₁ hge1_u₁, wordProd_map_sub_add 1 v₁ hge1_v₁]
      have hx_shift : wordProd u * (wordProd v)⁻¹ = (shift^[k]) y₁ := by
        dsimp only [y₁, u₁, v₁]; rw [shift_iterate_mul, shift_iterate_inv,
          wordProd_map_sub_add k u (fun a ha ↦ by have := hmu a ha; omega),
          wordProd_map_sub_add k v (fun b hb ↦ by have := hmv b hb; omega)]
      have hconj_y₁ : IsConj y₁ (wordProd u * (wordProd v)⁻¹) := by
        rw [hx_shift, hy₁_shift, ← Function.iterate_succ_apply shift k]
        exact isConj_shift_iterate_succ k z
      have hne₁ : y₁ ≠ 1 := fun h1 ↦ hne (by rwa [h1, isConj_one_right] at hconj_y₁)
      obtain ⟨i', n', b', hn', hconj'⟩ := handle_le_one 1 u₁ v₁ (by simpa [u₁, v₁] using hlen)
        (hu.map (· - k) fun _ _ h ↦ Nat.sub_le_sub_right h k)
        (hv.map (· - k) fun _ _ h ↦ Nat.sub_le_sub_right h k) h1_mem hge1_u₁ hge1_v₁ hne₁
      exact ⟨i', n', b', hn', hconj'.trans hconj_y₁⟩

/-- **Freyd–Heller Lemma L4** in `ThompsonFInfinitePresented`: every nontrivial element is
conjugate to `of i.1 ^ n * (shift^[i.1 + 1]) b` for some `i : Fin 2`, `n ≠ 0`, and `b`. -/
theorem freydHeller_L4 {x : ThompsonFInfinitePresented} (hx : x ≠ 1) :
    ∃ (i : Fin 2) (n : ℤ) (b : ThompsonFInfinitePresented),
      n ≠ 0 ∧ IsConj (of i.val ^ n * (shift^[i.val + 1]) b) x := by
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_wordProd_mul_inv_sorted x
  exact freydHeller_L4_aux (u.length + v.length) u v le_rfl hu hv hx

/-- Symmetric form of **Freyd–Heller Lemma L4** in `ThompsonFInfinitePresented`. -/
theorem freydHeller_L4_symm {x : ThompsonFInfinitePresented} (hx : x ≠ 1) :
    ∃ (i : Fin 2) (n : ℤ) (b : ThompsonFInfinitePresented),
      n ≠ 0 ∧ IsConj x (of i.val ^ n * (shift^[i.val + 1]) b) :=
  let ⟨i, n, b, hn, hc⟩ := freydHeller_L4 hx; ⟨i, n, b, hn, hc.symm⟩

end ThompsonFInfinitePresented

private theorem monoidHom_iterate_apply {G H : Type*} (e : G → H) (f : G → G) (g : H → H)
    (h : ∀ x, e (f x) = g (e x)) (k : ℕ) (x : G) : e ((f^[k]) x) = (g^[k]) (e x) := by
  induction k with
  | zero => rfl
  | succ _ ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, ih]

private theorem subgroup_mul_comm_of_commute {G : Type*} [Group G] (f : ℕ → G)
    (hf : ∀ i j : ℕ, Commute (f i) (f j)) (x y : Subgroup.closure (Set.range f)) :
    x * y = y * x := by
  have h1 : ∀ a ∈ Subgroup.closure (Set.range f), ∀ j : ℕ, Commute a (f j) := by
    intro a ha j
    induction ha using Subgroup.closure_induction with
    | mem g hg => rcases hg with ⟨i, rfl⟩; exact hf i j
    | one => exact Commute.one_left _
    | mul _ _ _ _ h₁ h₂ => exact h₁.mul_left h₂
    | inv _ _ h => exact h.inv_left
  have h2 : ∀ z ∈ Subgroup.closure (Set.range f), Commute x.val z := fun z hz ↦ by
    induction hz using Subgroup.closure_induction with
    | mem g hg => rcases hg with ⟨j, rfl⟩; exact h1 x.val x.property j
    | one => exact Commute.one_right _
    | mul _ _ _ _ h₁ h₂ => exact h₁.mul_right h₂
    | inv _ _ h => exact h.inv_right
  exact Subtype.ext (h2 y.val y.property).eq

end ThompsonGroupF

namespace ThompsonGroupFReal

/-- **Freyd–Heller Lemma L4** in `ThompsonGroupFReal`: every nontrivial `x ∈ F_ℝ` is
conjugate to `gamma i ^ n * (shift^[i.1 + 1]) b` for some `i : Fin 2`, `n ≠ 0`, and `b ∈ F_ℝ`. -/
theorem freydHeller_L4 {x : ThompsonGroupFReal} (hx : x ≠ 1) :
    ∃ (i : Fin 2) (n : ℤ) (b : ThompsonGroupFReal),
      n ≠ 0 ∧ IsConj (gamma i ^ n * (shift^[i.val + 1]) b) x := by
  have hx' : thompsonFInfinitePresentedMulEquivReal.symm x ≠ 1 :=
    fun h ↦ hx (by simpa using congrArg thompsonFInfinitePresentedMulEquivReal h)
  obtain ⟨i, n, b, hn, hconj⟩ := ThompsonFInfinitePresented.freydHeller_L4 hx'
  refine ⟨i, n, thompsonFInfinitePresentedMulEquivReal b, hn, ?_⟩
  have hmap := thompsonFInfinitePresentedMulEquivReal.toMonoidHom.map_isConj hconj
  have hsh := monoidHom_iterate_apply thompsonFInfinitePresentedMulEquivReal
    ThompsonFInfinitePresented.shift shift thompsonFInfinitePresentedMulEquivReal_shift (i.val +
        1) b
  simp only [map_mul, map_zpow, MulEquiv.coe_toMonoidHom,
    thompsonFInfinitePresentedMulEquivReal_of, MulEquiv.apply_symm_apply] at hmap
  rwa [hsh] at hmap

/-- Symmetric form of **Freyd–Heller Lemma L4** in `ThompsonGroupFReal`. -/
theorem freydHeller_L4_symm {x : ThompsonGroupFReal} (hx : x ≠ 1) :
    ∃ (i : Fin 2) (n : ℤ) (b : ThompsonGroupFReal),
      n ≠ 0 ∧ IsConj x (gamma i ^ n * (shift^[i.val + 1]) b) :=
  let ⟨i, n, b, hn, hc⟩ := freydHeller_L4 hx; ⟨i, n, b, hn, hc.symm⟩

end ThompsonGroupFReal

namespace ThompsonGroupFUnit

/-- **Freyd–Heller Lemma L4** in `ThompsonGroupFUnit`. -/
theorem freydHeller_L4 {x : ThompsonGroupFUnit} (hx : x ≠ 1) :
    ∃ (i : Fin 2) (n : ℤ) (b : ThompsonGroupFUnit),
      n ≠ 0 ∧ IsConj (gamma i ^ n * (shift^[i.val + 1]) b) x := by
  have hx' : thompsonFInfinitePresentedMulEquivUnit.symm x ≠ 1 :=
    fun h ↦ hx (by simpa using congrArg thompsonFInfinitePresentedMulEquivUnit h)
  obtain ⟨i, n, b, hn, hconj⟩ := ThompsonFInfinitePresented.freydHeller_L4 hx'
  refine ⟨i, n, thompsonFInfinitePresentedMulEquivUnit b, hn, ?_⟩
  have hmap := thompsonFInfinitePresentedMulEquivUnit.toMonoidHom.map_isConj hconj
  have hsh := monoidHom_iterate_apply thompsonFInfinitePresentedMulEquivUnit
    ThompsonFInfinitePresented.shift shift thompsonFInfinitePresentedMulEquivUnit_shift (i.val +
        1) b
  simp only [map_mul, map_zpow, MulEquiv.coe_toMonoidHom,
    thompsonFInfinitePresentedMulEquivUnit_of, MulEquiv.apply_symm_apply] at hmap
  rwa [hsh] at hmap

end ThompsonGroupFUnit

/-! ### 4. Countably infinite-rank free abelian subgroup $\mathbb{Z}^\infty \hookrightarrow F$ -/

namespace ThompsonGroupFReal

/-- Standard commuting generators $e_i = \gamma_{3i}^{-1} \gamma_{3i+1}$ ($i \in \mathbb{N}$)
of an embedded $\mathbb{Z}^\infty$ subgroup of `ThompsonGroupFReal`. -/
noncomputable def freeAbelianGen (i : ℕ) : ThompsonGroupFReal :=
  (gamma (3 * i))⁻¹ * gamma (3 * i + 1)

theorem freeAbelianGen_def (i : ℕ) :
    freeAbelianGen i = (gamma (3 * i))⁻¹ * gamma (3 * i + 1) := rfl
@[simp, grind =] theorem freeAbelianGen_zero : freeAbelianGen 0 = sigma⁻¹ * tau := by
  simp [freeAbelianGen_def]

/-- Open support interval in $\mathbb{R}$ of `freeAbelianGen i`: $(-\infty, 2)$ for $i = 0$
and $(3i - 1, 3i + 2)$ for $i \ge 1$. -/
def freeAbelianSupp (i : ℕ) : Set ℝ :=
  if i = 0 then Set.Iio 2 else Set.Ioo (3 * (i : ℝ) - 1) (3 * (i : ℝ) + 2)

theorem freeAbelianSupp_zero : freeAbelianSupp 0 = Set.Iio 2 := rfl
theorem freeAbelianSupp_of_pos {i : ℕ} (hi : 0 < i) :
    freeAbelianSupp i = Set.Ioo (3 * (i : ℝ) - 1) (3 * (i : ℝ) + 2) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hi.ne'

theorem testPt_mem_freeAbelianSupp (i : ℕ) : (3 * (i : ℝ)) ∈ freeAbelianSupp i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [freeAbelianSupp_zero]; norm_num
  · rw [freeAbelianSupp_of_pos hi]; exact ⟨by linarith, by linarith⟩

theorem disjoint_freeAbelianSupp {i j : ℕ} (hij : i ≠ j) :
    Disjoint (freeAbelianSupp i) (freeAbelianSupp j) := by
  wlog hlt : i < j with hsym
  · exact (hsym hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Set.disjoint_left]; intro x hxi hxj
  have hj_pos : 0 < j := Nat.zero_lt_of_lt hlt
  rw [freeAbelianSupp_of_pos hj_pos, Set.mem_Ioo] at hxj
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · rw [freeAbelianSupp_zero, Set.mem_Iio] at hxi
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj_pos
    linarith [hxj.1]
  · rw [freeAbelianSupp_of_pos hi_pos, Set.mem_Ioo] at hxi
    have hij_r : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
    linarith [hxi.2, hxj.1]

theorem freeAbelianGen_zero_apply (x : ℝ) :
    (freeAbelianGen 0 : ℝ ≃o ℝ) x =
      if x ≤ 0 then x + 1 else if x ≤ 2 then x / 2 + 1 else x := by
  rw [freeAbelianGen_zero, Subgroup.coe_mul, InvMemClass.coe_inv, coe_sigma, coe_tau,
    RelIso.mul_apply]
  change thompsonSigmaReal.symm (thompsonTauReal x) = _
  rw [thompsonSigmaReal_symm_apply, thompsonTauReal_apply]; split_ifs <;> linarith

theorem freeAbelianGen_apply_of_pos {i : ℕ} (hi : 0 < i) (x : ℝ) :
    (freeAbelianGen i : ℝ ≃o ℝ) x =
      if x ≤ 3 * (i : ℝ) - 1 then x
      else if x ≤ 3 * (i : ℝ) then 2 * x - (3 * (i : ℝ) - 1)
      else if x ≤ 3 * (i : ℝ) + 2 then (x + 3 * (i : ℝ)) / 2 + 1 else x := by
  rw [freeAbelianGen_def, Subgroup.coe_mul, InvMemClass.coe_inv, RelIso.mul_apply]
  change (gamma (3 * i) : ℝ ≃o ℝ)⁻¹ ((gamma (3 * i + 1) : ℝ ≃o ℝ) x) = _
  rw [gamma_apply_of_pos (by omega), gamma_inv_apply_of_pos (by omega), thompsonTauReal_apply,
    thompsonTauReal_symm_apply]
  push_cast; split_ifs <;> linarith

theorem freeAbelianGen_fix_of_notMem {i : ℕ} {x : ℝ} (hx : x ∉ freeAbelianSupp i) :
    (freeAbelianGen i : ℝ ≃o ℝ) x = x := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [freeAbelianSupp_zero, Set.mem_Iio, not_lt] at hx
    rw [freeAbelianGen_zero_apply]; split_ifs <;> linarith
  · rw [freeAbelianSupp_of_pos hi, Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rw [freeAbelianGen_apply_of_pos hi]; rcases hx with hx | hx <;> split_ifs <;> linarith

theorem freeAbelianGen_mem_supp_iff {i : ℕ} {x : ℝ} :
    (freeAbelianGen i : ℝ ≃o ℝ) x ∈ freeAbelianSupp i ↔ x ∈ freeAbelianSupp i := by
  let f : ℝ ≃o ℝ := freeAbelianGen i; change f x ∈ freeAbelianSupp i ↔ x ∈ freeAbelianSupp i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have h2 : f 2 = 2 := freeAbelianGen_fix_of_notMem (by rw [freeAbelianSupp_zero]; simp)
    rw [freeAbelianSupp_zero, Set.mem_Iio, Set.mem_Iio]
    conv_lhs => rw [← h2]
    exact f.lt_iff_lt
  · have hlo : f (3 * (i : ℝ) - 1) = 3 * (i : ℝ) - 1 :=
      freeAbelianGen_fix_of_notMem (by rw [freeAbelianSupp_of_pos hi]; simp)
    have hhi : f (3 * (i : ℝ) + 2) = 3 * (i : ℝ) + 2 :=
      freeAbelianGen_fix_of_notMem (by rw [freeAbelianSupp_of_pos hi]; simp)
    rw [freeAbelianSupp_of_pos hi, Set.mem_Ioo, Set.mem_Ioo]
    exact ⟨fun h ↦ ⟨f.lt_iff_lt.mp (by rw [hlo]; exact h.1),
        f.lt_iff_lt.mp (by rw [hhi]; exact h.2)⟩,
      fun h ↦ ⟨by rw [← hlo]; exact f.strictMono h.1, by rw [← hhi]; exact f.strictMono h.2⟩⟩

private theorem freeAbelianGen_lt_apply_of_mem {i : ℕ} {x : ℝ} (hx : x ∈ freeAbelianSupp i) :
    x < (freeAbelianGen i : ℝ ≃o ℝ) x := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [freeAbelianSupp_zero, Set.mem_Iio] at hx
    rw [freeAbelianGen_zero_apply]; split_ifs <;> linarith
  · rw [freeAbelianSupp_of_pos hi, Set.mem_Ioo] at hx
    rw [freeAbelianGen_apply_of_pos hi]; split_ifs <;> linarith

theorem commute_freeAbelianGen (i j : ℕ) : Commute (freeAbelianGen i) (freeAbelianGen j) := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  apply Subtype.ext; ext x; simp only [Subgroup.coe_mul, RelIso.mul_apply]
  have hdisj := disjoint_freeAbelianSupp hij
  by_cases hxi : x ∈ freeAbelianSupp i
  · have hxj := Set.disjoint_left.mp hdisj hxi
    have hfxj := Set.disjoint_left.mp hdisj (freeAbelianGen_mem_supp_iff.mpr hxi)
    rw [freeAbelianGen_fix_of_notMem hxj, freeAbelianGen_fix_of_notMem hfxj]
  · by_cases hxj : x ∈ freeAbelianSupp j
    · have hfxi := Set.disjoint_right.mp hdisj (freeAbelianGen_mem_supp_iff.mpr hxj)
      rw [freeAbelianGen_fix_of_notMem hxi, freeAbelianGen_fix_of_notMem hfxi]
    · simp only [freeAbelianGen_fix_of_notMem hxi, freeAbelianGen_fix_of_notMem hxj]

private theorem orderIso_zpow_apply_eq_iff_of_lt_on_set {f : ℝ ≃o ℝ} {S : Set ℝ}
    (hmem : ∀ x, f x ∈ S ↔ x ∈ S) (hlt : ∀ x ∈ S, x < f x) {x : ℝ} (hx : x ∈ S) (n : ℤ) :
    ((f ^ n : ℝ ≃o ℝ) x = x) ↔ n = 0 := by
  have hmem_symm : ∀ y, f.symm y ∈ S ↔ y ∈ S := fun y ↦ by
    have h1 := hmem (f.symm y); rw [f.apply_symm_apply] at h1; exact h1.symm
  have hsymm_lt : ∀ y ∈ S, f.symm y < y := fun y hy ↦ by
    have := hlt (f.symm y) ((hmem_symm y).mpr hy); rwa [f.apply_symm_apply] at this
  have hstep : ∀ (g : ℝ ≃o ℝ) (P : ℝ → ℝ → Prop), (∀ y ∈ S, g y ∈ S ∧ P y (g y)) →
      (∀ {a b c}, P a b → P b c → P a c) →
      ∀ k : ℕ, 0 < k → ∀ y ∈ S, (g ^ k : ℝ ≃o ℝ) y ∈ S ∧ P y ((g ^ k : ℝ ≃o ℝ) y) := by
    intro g P hg htr k hk; induction k, hk using Nat.le_induction with
    | base => intro y hy; rw [pow_one]; exact hg y hy
    | succ k _ ih =>
      intro y hy; obtain ⟨hyS, hp⟩ := ih y hy; rw [pow_succ', RelIso.mul_apply]
      obtain ⟨hgS, hp'⟩ := hg _ hyS; exact ⟨hgS, htr hp hp'⟩
  constructor
  · intro heq; rcases lt_trichotomy n 0 with hn | rfl | hn
    · lift -n to ℕ using (by omega) with k hk
      rw [show n = -(k : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow] at heq
      have ht := (hstep f⁻¹ (fun a b ↦ b < a) (fun y hy ↦ ⟨(hmem_symm y).mpr hy, hsymm_lt y hy⟩)
        (fun h1 h2 ↦ h2.trans h1) k (by omega) x hx).2
      linarith
    · rfl
    · lift n to ℕ using hn.le; rw [zpow_natCast] at heq
      have ht := (hstep f (fun a b ↦ a < b) (fun y hy ↦ ⟨(hmem y).mpr hy, hlt y hy⟩)
        (fun h1 h2 ↦ h1.trans h2) n (by exact_mod_cast hn) x hx).2
      linarith
  · rintro rfl; simp

theorem freeAbelianGen_zpow_apply_testPt_eq_iff (i : ℕ) (n : ℤ) :
    ((freeAbelianGen i ^ n : ThompsonGroupFReal) : ℝ ≃o ℝ) (3 * (i : ℝ)) = 3 * (i : ℝ) ↔
      n = 0 := by
  rw [Subgroup.coe_zpow]
  exact orderIso_zpow_apply_eq_iff_of_lt_on_set (fun _ ↦ freeAbelianGen_mem_supp_iff)
    (fun _ hx ↦ freeAbelianGen_lt_apply_of_mem hx) (testPt_mem_freeAbelianSupp i) n

/-- The free abelian subgroup $\langle e_i \mid i \in \mathbb{N} \rangle \le F_{\mathbb{R}}$
isomorphic to $\mathbb{Z}^{(\mathbb{N})}$. -/
noncomputable def freeAbelianSubgroup : Subgroup ThompsonGroupFReal :=
  Subgroup.closure (Set.range freeAbelianGen)
theorem freeAbelianGen_mem_freeAbelianSubgroup (i : ℕ) :
    freeAbelianGen i ∈ freeAbelianSubgroup := Subgroup.subset_closure ⟨i, rfl⟩
noncomputable instance instCommGroupFreeAbelianSubgroup : CommGroup freeAbelianSubgroup :=
  { (inferInstance : Group freeAbelianSubgroup) with
    mul_comm := by exact subgroup_mul_comm_of_commute freeAbelianGen commute_freeAbelianGen }

/-- Multiplicative homomorphism `Multiplicative (ℕ →₀ ℤ) →* freeAbelianSubgroup` sending
each standard basis vector to `freeAbelianGen i`. -/
noncomputable def freeAbelianSubgroupHom : Multiplicative (ℕ →₀ ℤ) →* freeAbelianSubgroup :=
  (TauCeti.freeAbelianCharEquiv (M := freeAbelianSubgroup)).symm
    fun i ↦ ⟨freeAbelianGen i, freeAbelianGen_mem_freeAbelianSubgroup i⟩

/-- Multiplicative homomorphism `Multiplicative (ℕ →₀ ℤ) →* ThompsonGroupFReal` sending
`single i 1 ↦ freeAbelianGen i`. -/
noncomputable def finsuppLift : Multiplicative (ℕ →₀ ℤ) →* ThompsonGroupFReal :=
  freeAbelianSubgroup.subtype.comp freeAbelianSubgroupHom
theorem finsuppLift_def (m : Multiplicative (ℕ →₀ ℤ)) :
    finsuppLift m = (freeAbelianSubgroupHom m : ThompsonGroupFReal) := rfl
@[simp, grind =] theorem finsuppLift_single (i : ℕ) (n : ℤ) :
    finsuppLift (Multiplicative.ofAdd (Finsupp.single i n)) = freeAbelianGen i ^ n := by
  rw [finsuppLift_def, freeAbelianSubgroupHom,
    TauCeti.freeAbelianCharEquiv_symm_apply_ofAdd, Finsupp.prod_single_index (zpow_zero _)]; simp

private theorem orderIso_zpow_fix {f : ℝ ≃o ℝ} {x : ℝ} (h : f x = x) (n : ℤ) :
    (f ^ n : ℝ ≃o ℝ) x = x := by
  have hs : f.symm x = x := (OrderIso.symm_apply_eq _).mpr h.symm
  have hp : ∀ (g : ℝ ≃o ℝ), g x = x → ∀ k : ℕ, (g ^ k : ℝ ≃o ℝ) x = x := fun g hg k ↦ by
    induction k with | zero => simp | succ _ ih => rw [pow_succ', RelIso.mul_apply, ih, hg]
  rcases lt_or_ge n 0 with hn | hn
  · lift -n to ℕ using (by omega) with k hk
    rw [show n = -(k : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow]; exact hp f⁻¹ hs k
  · lift n to ℕ using hn; rw [zpow_natCast]; exact hp f h n

private theorem prod_erase_fix_testPt (m : ℕ →₀ ℤ) (j : ℕ) :
    ((((m.erase j).prod fun i n ↦
        (⟨freeAbelianGen i, freeAbelianGen_mem_freeAbelianSubgroup i⟩ :
          freeAbelianSubgroup) ^ n : freeAbelianSubgroup) : ThompsonGroupFReal) : ℝ ≃o ℝ)
      (3 * (j : ℝ)) = 3 * (j : ℝ) := by
  dsimp only [Finsupp.prod]
  refine Finset.prod_induction _ (fun (y : freeAbelianSubgroup) ↦
      ((y : ThompsonGroupFReal) : ℝ ≃o ℝ) (3 * (j : ℝ)) = 3 * (j : ℝ))
    (fun a b ha hb ↦ by
      rw [show ((a * b : freeAbelianSubgroup) : ThompsonGroupFReal) = a.val * b.val from rfl,
        Subgroup.coe_mul, RelIso.mul_apply, hb, ha])
    rfl fun i hi ↦ ?_
  have hij : i ≠ j := fun h' ↦ by
    have hsup := Finsupp.mem_support_iff.mp hi; subst h'; simp at hsup
  have hfix : (freeAbelianGen i : ℝ ≃o ℝ) (3 * (j : ℝ)) = 3 * (j : ℝ) :=
    freeAbelianGen_fix_of_notMem
      (Set.disjoint_right.mp (disjoint_freeAbelianSupp hij) (testPt_mem_freeAbelianSupp j))
  change (((freeAbelianGen i ^ (m.erase j i) : ThompsonGroupFReal)) : ℝ ≃o ℝ) (3 * (j : ℝ)) = _
  rw [Subgroup.coe_zpow]; exact orderIso_zpow_fix hfix (m.erase j i)

theorem finsuppLift_injective : Function.Injective finsuppLift := by
  rw [injective_iff_map_eq_one]; intro m hm
  have hm_eq : m.toAdd = 0 := by
    ext j
    have hsplit := (Finsupp.mul_prod_erase' m.toAdd j
      (fun i n ↦ (⟨freeAbelianGen i, freeAbelianGen_mem_freeAbelianSubgroup i⟩ :
        freeAbelianSubgroup) ^ n) fun _ ↦ zpow_zero _).symm
    have hm1 : (finsuppLift m : ℝ ≃o ℝ) (3 * (j : ℝ)) = 3 * (j : ℝ) := by rw [hm]; rfl
    rw [finsuppLift_def, freeAbelianSubgroupHom,
      show m = Multiplicative.ofAdd m.toAdd from rfl,
      TauCeti.freeAbelianCharEquiv_symm_apply_ofAdd, hsplit] at hm1
    have hmul : ∀ u v : freeAbelianSubgroup,
        ((u * v : freeAbelianSubgroup) : ThompsonGroupFReal) = (u : ThompsonGroupFReal) * v :=
      fun _ _ ↦ rfl
    rw [hmul, Subgroup.coe_mul, RelIso.mul_apply, prod_erase_fix_testPt m.toAdd j] at hm1
    exact (freeAbelianGen_zpow_apply_testPt_eq_iff j (m.toAdd j)).mp hm1
  exact congrArg Multiplicative.ofAdd hm_eq

/-- Additive homomorphism `FreeAbelianGroup ℕ →+ Additive freeAbelianSubgroup` sending
`FreeAddCommGroup.of i ↦ freeAbelianGen i`. -/
noncomputable def freeAbelianLiftAdd : FreeAddCommGroup ℕ →+ Additive freeAbelianSubgroup :=
  FreeAddCommGroup.lift fun i ↦
    Additive.ofMul ⟨freeAbelianGen i, freeAbelianGen_mem_freeAbelianSubgroup i⟩

/-- Multiplicative homomorphism `Multiplicative (FreeAbelianGroup ℕ) →* ThompsonGroupFReal`
sending `Multiplicative.ofAdd (FreeAddCommGroup.of i) ↦ freeAbelianGen i`. -/
noncomputable def freeAbelianLift : Multiplicative (FreeAddCommGroup ℕ) →* ThompsonGroupFReal :=
  freeAbelianSubgroup.subtype.comp (AddMonoidHom.toMultiplicativeLeft freeAbelianLiftAdd)

@[simp, grind =] theorem freeAbelianLift_of (i : ℕ) :
    freeAbelianLift (Multiplicative.ofAdd (FreeAddCommGroup.of i)) = freeAbelianGen i := by
  simp [freeAbelianLift, freeAbelianLiftAdd]

theorem freeAbelianLift_eq_finsuppLift (a : Multiplicative (FreeAddCommGroup ℕ)) :
    freeAbelianLift a =
      finsuppLift (Multiplicative.ofAdd (FreeAddCommGroup.equivFinsupp ℕ a.toAdd)) := by
  induction a using Multiplicative.rec with | _ a =>
  induction a using FreeAddCommGroup.induction_on with
  | zero => simp
  | of i => simp [FreeAddCommGroup.equivFinsupp_apply]
  | neg i _ =>
    change freeAbelianLift ((Multiplicative.ofAdd (FreeAddCommGroup.of i))⁻¹) =
      finsuppLift (Multiplicative.ofAdd
        ((FreeAddCommGroup.equivFinsupp ℕ) (-FreeAddCommGroup.of i)))
    have h2 : (FreeAddCommGroup.equivFinsupp ℕ) (-FreeAddCommGroup.of i) =
        -(Finsupp.single i (1 : ℤ)) := by simp [FreeAddCommGroup.equivFinsupp_apply]
    have h3 : (Multiplicative.ofAdd (-(Finsupp.single i (1 : ℤ)))) =
        (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ)))⁻¹ := rfl
    rw [h2, h3, map_inv, map_inv, freeAbelianLift_of, finsuppLift_single, zpow_one]
  | add x y hx hy =>
    have h1 : Multiplicative.ofAdd (x + y) = Multiplicative.ofAdd x * Multiplicative.ofAdd y := rfl
    have h2 : (FreeAddCommGroup.equivFinsupp ℕ) (x + y) =
        FreeAddCommGroup.equivFinsupp ℕ x + FreeAddCommGroup.equivFinsupp ℕ y := map_add _ _ _
    have h3 : (Multiplicative.ofAdd (FreeAddCommGroup.equivFinsupp ℕ x +
        FreeAddCommGroup.equivFinsupp ℕ y)) =
        Multiplicative.ofAdd (FreeAddCommGroup.equivFinsupp ℕ x) *
          Multiplicative.ofAdd (FreeAddCommGroup.equivFinsupp ℕ y) := rfl
    change freeAbelianLift (Multiplicative.ofAdd (x + y)) =
      finsuppLift (Multiplicative.ofAdd ((FreeAddCommGroup.equivFinsupp ℕ) (x + y)))
    rw [h1, h2, h3, map_mul, map_mul]
    exact congrArg₂ (· * ·) hx hy

theorem freeAbelianLift_injective : Function.Injective freeAbelianLift := fun a b h ↦ by
  rw [freeAbelianLift_eq_finsuppLift, freeAbelianLift_eq_finsuppLift] at h
  exact (FreeAddCommGroup.equivFinsupp ℕ).injective
    (congrArg Multiplicative.toAdd (finsuppLift_injective h))
theorem freeAbelianLiftAdd_injective : Function.Injective freeAbelianLiftAdd := fun a b h ↦
  freeAbelianLift_injective (by
    change ((freeAbelianLiftAdd a).toMul : ThompsonGroupFReal) =
      ((freeAbelianLiftAdd b).toMul : ThompsonGroupFReal)
    rw [h])

/-- Explicit group isomorphism `Multiplicative (FreeAbelianGroup ℕ) ≃* freeAbelianSubgroup`. -/
noncomputable def freeAbelianMulEquiv :
    Multiplicative (FreeAddCommGroup ℕ) ≃* freeAbelianSubgroup :=
  MulEquiv.ofBijective (AddMonoidHom.toMultiplicativeLeft freeAbelianLiftAdd) ⟨
    fun _ _ h ↦ freeAbelianLiftAdd_injective (congrArg Additive.ofMul h),
    fun x ↦ by
      obtain ⟨g, hg⟩ := x
      have hsurj : ∀ y ∈ freeAbelianSubgroup,
          ∃ a, (AddMonoidHom.toMultiplicativeLeft freeAbelianLiftAdd a :
            ThompsonGroupFReal) = y := fun y hy ↦ by
        induction hy using Subgroup.closure_induction with
        | mem _ hmem =>
          rcases hmem with ⟨i, rfl⟩
          exact ⟨Multiplicative.ofAdd (FreeAddCommGroup.of i), by simp [freeAbelianLiftAdd]⟩
        | one => exact ⟨1, by simp⟩
        | mul _ _ _ _ ha hb =>
          rcases ha with ⟨a, ha⟩; rcases hb with ⟨b, hb⟩
          exact ⟨a * b, by rw [map_mul, Subgroup.coe_mul, ha, hb]⟩
        | inv _ _ ha =>
          rcases ha with ⟨a, ha⟩
          exact ⟨a⁻¹, by rw [map_inv, InvMemClass.coe_inv, ha]⟩
      obtain ⟨a, ha⟩ := hsurj g hg; exact ⟨a, Subtype.ext ha⟩⟩

end ThompsonGroupFReal

namespace ThompsonGroupF.ThompsonFInfinitePresented

/-- Standard commuting generators $e_i = x_{3i}^{-1} x_{3i+1}$ ($i \in \mathbb{N}$)
of an embedded $\mathbb{Z}^\infty$ subgroup of `ThompsonFInfinitePresented`. -/
def freeAbelianGen (i : ℕ) : ThompsonFInfinitePresented := (of (3 * i))⁻¹ * of (3 * i + 1)
theorem freeAbelianGen_def (i : ℕ) : freeAbelianGen i = (of (3 * i))⁻¹ * of (3 * i + 1) := rfl
@[simp, grind =] theorem gammaHom_freeAbelianGen (i : ℕ) :
    gammaHom (freeAbelianGen i) = ThompsonGroupFReal.freeAbelianGen i := by
  simp [freeAbelianGen_def, ThompsonGroupFReal.freeAbelianGen_def]
theorem commute_freeAbelianGen (i j : ℕ) : Commute (freeAbelianGen i) (freeAbelianGen j) := by
  apply gammaHom_injective; simp [(ThompsonGroupFReal.commute_freeAbelianGen i j).eq]

/-- The free abelian subgroup $\langle e_i \mid i \in \mathbb{N} \rangle \le F_\infty$. -/
def freeAbelianSubgroup : Subgroup ThompsonFInfinitePresented :=
  Subgroup.closure (Set.range freeAbelianGen)
theorem freeAbelianGen_mem_freeAbelianSubgroup (i : ℕ) :
    freeAbelianGen i ∈ freeAbelianSubgroup := Subgroup.subset_closure ⟨i, rfl⟩
noncomputable instance instCommGroupFreeAbelianSubgroup : CommGroup freeAbelianSubgroup :=
  { (inferInstance : Group freeAbelianSubgroup) with
    mul_comm := by exact subgroup_mul_comm_of_commute freeAbelianGen commute_freeAbelianGen }

/-- Multiplicative homomorphism `Multiplicative (ℕ →₀ ℤ) →* ThompsonFInfinitePresented` sending
`single i 1 ↦ freeAbelianGen i`. -/
noncomputable def finsuppLift : Multiplicative (ℕ →₀ ℤ) →* ThompsonFInfinitePresented :=
  freeAbelianSubgroup.subtype.comp
    ((TauCeti.freeAbelianCharEquiv (M := freeAbelianSubgroup)).symm
      fun i ↦ ⟨freeAbelianGen i, freeAbelianGen_mem_freeAbelianSubgroup i⟩)

@[simp, grind =] theorem finsuppLift_single (i : ℕ) (n : ℤ) :
    finsuppLift (Multiplicative.ofAdd (Finsupp.single i n)) = freeAbelianGen i ^ n := by
  change (((TauCeti.freeAbelianCharEquiv (M := freeAbelianSubgroup)).symm _
      (Multiplicative.ofAdd (Finsupp.single i n)) : freeAbelianSubgroup) :
      ThompsonFInfinitePresented) = _
  rw [TauCeti.freeAbelianCharEquiv_symm_apply_ofAdd, Finsupp.prod_single_index (zpow_zero _)]; simp

theorem gammaHom_finsuppLift (m : Multiplicative (ℕ →₀ ℤ)) :
    gammaHom (finsuppLift m) = ThompsonGroupFReal.finsuppLift m := by
  induction m using Multiplicative.rec with | _ m =>
  induction m using Finsupp.induction with
  | zero => simp
  | single_add i n m _ _ ih =>
    have hmul : (Multiplicative.ofAdd (Finsupp.single i n + m)) =
        Multiplicative.ofAdd (Finsupp.single i n) * Multiplicative.ofAdd m := rfl
    rw [hmul, map_mul, map_mul, map_mul, finsuppLift_single,
      ThompsonGroupFReal.finsuppLift_single, ih, map_zpow, gammaHom_freeAbelianGen]

theorem finsuppLift_injective : Function.Injective finsuppLift := fun a b h ↦
  ThompsonGroupFReal.finsuppLift_injective
    (by rw [← gammaHom_finsuppLift, ← gammaHom_finsuppLift, h])

/-- Additive homomorphism `FreeAbelianGroup ℕ →+ Additive freeAbelianSubgroup`. -/
noncomputable def freeAbelianLiftAdd : FreeAddCommGroup ℕ →+ Additive freeAbelianSubgroup :=
  FreeAddCommGroup.lift fun i ↦
    Additive.ofMul ⟨freeAbelianGen i, freeAbelianGen_mem_freeAbelianSubgroup i⟩

/-- Multiplicative homomorphism
`Multiplicative (FreeAbelianGroup ℕ) →* ThompsonFInfinitePresented`. -/
noncomputable def freeAbelianLift :
    Multiplicative (FreeAddCommGroup ℕ) →* ThompsonFInfinitePresented :=
  freeAbelianSubgroup.subtype.comp (AddMonoidHom.toMultiplicativeLeft freeAbelianLiftAdd)

@[simp, grind =] theorem freeAbelianLift_of (i : ℕ) :
    freeAbelianLift (Multiplicative.ofAdd (FreeAddCommGroup.of i)) = freeAbelianGen i := by
  simp [freeAbelianLift, freeAbelianLiftAdd]

theorem gammaHom_freeAbelianLift (a : Multiplicative (FreeAddCommGroup ℕ)) :
    gammaHom (freeAbelianLift a) = ThompsonGroupFReal.freeAbelianLift a := by
  induction a using Multiplicative.rec with | _ a =>
  induction a using FreeAddCommGroup.induction_on with
  | zero => simp
  | of i => simp
  | neg i _ =>
    have hneg : Multiplicative.ofAdd (-FreeAddCommGroup.of i) =
        (Multiplicative.ofAdd (FreeAddCommGroup.of i))⁻¹ := rfl
    rw [hneg, map_inv, map_inv, map_inv, freeAbelianLift_of,
      ThompsonGroupFReal.freeAbelianLift_of, gammaHom_freeAbelianGen]
  | add x y hx hy =>
    have hadd : Multiplicative.ofAdd (x + y) =
        Multiplicative.ofAdd x * Multiplicative.ofAdd y := rfl
    rw [hadd, map_mul, map_mul, map_mul, hx, hy]

theorem freeAbelianLift_injective : Function.Injective freeAbelianLift := fun a b h ↦
  ThompsonGroupFReal.freeAbelianLift_injective
    (by rw [← gammaHom_freeAbelianLift, ← gammaHom_freeAbelianLift, h])
theorem freeAbelianLiftAdd_injective : Function.Injective freeAbelianLiftAdd := fun a b h ↦
  freeAbelianLift_injective (by
    change ((freeAbelianLiftAdd a).toMul : ThompsonFInfinitePresented) =
      ((freeAbelianLiftAdd b).toMul : ThompsonFInfinitePresented)
    rw [h])

end ThompsonGroupF.ThompsonFInfinitePresented

/-! ### 5. Benchmark witnesses and sharpness checks -/

namespace ThompsonGroupFReal

theorem freeAbelianGen_zero_apply_zero : (freeAbelianGen 0 : ℝ ≃o ℝ) 0 = 1 := by
  rw [freeAbelianGen_zero_apply]; norm_num
theorem freeAbelianGen_one_apply_three : (freeAbelianGen 1 : ℝ ≃o ℝ) 3 = 4 := by
  rw [freeAbelianGen_apply_of_pos Nat.one_pos]; norm_num
theorem freeAbelianGen_ne_one (i : ℕ) : freeAbelianGen i ≠ 1 := fun h ↦ by
  have hev := (freeAbelianGen_zpow_apply_testPt_eq_iff i 1).mp (by rw [zpow_one, h]; rfl)
  omega
theorem freeAbelianGen_injective : Function.Injective freeAbelianGen := fun i j h ↦
  FreeAddCommGroup.of_injective (congrArg Multiplicative.toAdd (freeAbelianLift_injective
    (by simpa using h : freeAbelianLift (Multiplicative.ofAdd (FreeAddCommGroup.of i)) =
      freeAbelianLift (Multiplicative.ofAdd (FreeAddCommGroup.of j)))))

theorem sigma_notMem_range_shift : sigma ∉ MonoidHom.range shift := by
  rintro ⟨g, hg⟩
  have hfix : (shift g : ℝ ≃o ℝ) 0 = 0 := by
    obtain ⟨w, rfl⟩ := thompsonFInfinitePresentedMulEquivReal.surjective g
    rw [← thompsonFInfinitePresentedMulEquivReal_shift]
    obtain ⟨u, v, _, _, hw⟩ := ThompsonFInfinitePresented.exists_wordProd_mul_inv_sorted w
    have hgu := ThompsonFInfinitePresented.gammaHom_wordProd_apply_zero_of_ge_one
      (u := u.map (· + 1)) fun _ ha ↦ by rcases List.mem_map.mp ha with ⟨_, _, rfl⟩; omega
    have hgv := ThompsonFInfinitePresented.gammaHom_wordProd_apply_zero_of_ge_one
      (u := v.map (· + 1)) fun _ ha ↦ by rcases List.mem_map.mp ha with ⟨_, _, rfl⟩; omega
    change (ThompsonFInfinitePresented.gammaHom (ThompsonFInfinitePresented.shift w) : ℝ ≃o ℝ)
      0 = 0
    rw [hw, map_mul, map_inv, ← ThompsonFInfinitePresented.wordProd_map_succ,
      ← ThompsonFInfinitePresented.wordProd_map_succ, map_mul, map_inv, Subgroup.coe_mul,
      InvMemClass.coe_inv, RelIso.mul_apply]
    change (ThompsonFInfinitePresented.gammaHom _ : ℝ ≃o ℝ)
      ((ThompsonFInfinitePresented.gammaHom _ : ℝ ≃o ℝ).symm 0) = 0
    rw [(OrderIso.symm_apply_eq _).mpr hgv.symm, hgu]
  have hev := DFunLike.congr_fun (congrArg Subtype.val hg) 0
  rw [hfix, coe_sigma, thompsonSigmaReal_apply] at hev; norm_num at hev

theorem shift_not_surjective : ¬ Function.Surjective shift :=
  fun h ↦ sigma_notMem_range_shift (h sigma)

theorem not_commute_sigma_tau : ¬ Commute sigma tau := by
  intro h; have hev := DFunLike.congr_fun (congrArg Subtype.val h.eq) 1
  simp only [Subgroup.coe_mul, coe_sigma, coe_tau, RelIso.mul_apply, thompsonSigmaReal_apply] at hev
  rw [thompsonTauReal_of_mem_Icc zero_le_one (by norm_num),
    thompsonTauReal_of_nonpos (by norm_num)] at hev; norm_num at hev

theorem not_commute_spacing_two :
    ¬ Commute ((gamma 0)⁻¹ * gamma 1) ((gamma 2)⁻¹ * gamma 3) := by
  intro h; have hev := DFunLike.congr_fun (congrArg Subtype.val h.eq) 1
  have hev' : (((gamma 0)⁻¹ * gamma 1 : ThompsonGroupFReal) : ℝ ≃o ℝ)
      ((((gamma 2)⁻¹ * gamma 3 : ThompsonGroupFReal) : ℝ ≃o ℝ) 1) =
      (((gamma 2)⁻¹ * gamma 3 : ThompsonGroupFReal) : ℝ ≃o ℝ)
      ((((gamma 0)⁻¹ * gamma 1 : ThompsonGroupFReal) : ℝ ≃o ℝ) 1) := hev
  have hf1 : (((gamma 0)⁻¹ * gamma 1 : ThompsonGroupFReal) : ℝ ≃o ℝ) 1 = 3 / 2 := by
    rw [Subgroup.coe_mul, InvMemClass.coe_inv, gamma_zero, gamma_one, coe_sigma, coe_tau,
      RelIso.mul_apply]
    change thompsonSigmaReal.symm (thompsonTauReal 1) = 3 / 2
    rw [thompsonTauReal_of_mem_Icc zero_le_one (by norm_num), thompsonSigmaReal_symm_apply]
    norm_num
  have hg : ∀ y ≤ (3 / 2 : ℝ), (((gamma 2)⁻¹ * gamma 3 : ThompsonGroupFReal) : ℝ ≃o ℝ) y =
      if y ≤ 1 then y else 2 * y - 1 := fun y hy ↦ by
    rw [Subgroup.coe_mul, InvMemClass.coe_inv, RelIso.mul_apply]
    change (gamma 2 : ℝ ≃o ℝ)⁻¹ ((gamma 3 : ℝ ≃o ℝ) y) = _
    rw [gamma_apply_of_pos (by omega), gamma_inv_apply_of_pos (by omega),
      thompsonTauReal_of_nonpos (by norm_num; linarith), thompsonTauReal_symm_apply]
    push_cast; split_ifs <;> linarith
  rw [hg 1 (by norm_num), ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, hf1, hg (3 / 2) le_rfl,
    ite_eq_right_iff.mpr (by intro h'; linarith)] at hev'
  norm_num at hev'

theorem isConj_gamma_two_witness :
    IsConj (gamma 1 ^ (1 : ℤ) * (shift^[2]) 1) (gamma 2) := by
  rw [zpow_one, Function.iterate_succ_apply', Function.iterate_one, map_one, map_one, mul_one]
  exact isConj_iff.mpr ⟨(gamma 0)⁻¹, by simpa using gamma_conj_eq (show 0 < 1 by omega)⟩

end ThompsonGroupFReal
