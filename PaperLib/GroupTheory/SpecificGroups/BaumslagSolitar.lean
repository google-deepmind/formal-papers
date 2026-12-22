module

public import PaperLib.GroupTheory.Quotient.Hopfian
public import PaperLib.NumberTheory.ArithmeticInterpretability.BaumslagSolitar
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

import TauCeti.Data.ZMod.Units
import TauCeti.GroupTheory.Solvable.Basic
import TauCeti.GroupTheory.Solvable.Composition.Length
import TauCeti.GroupTheory.Solvable.Composition.Series
import TauCeti.GroupTheory.Solvable.DerivedLength
import TauCeti.GroupTheory.Solvable.Radical

/-!
# Baumslag–Solitar Groups: Universal Presentation, Unit-Parameter Hopficity, and Non-Hopfianity

This module formalizes the two-parameter Baumslag–Solitar one-relator groups
$\mathrm{BS}(m, n) = \langle a, t \mid t a^m t^{-1} = a^n \rangle$ (`BaumslagSolitar m n` for
`m n : ℤ`) on `FreeGroup (Fin 2)`, proves their universal property, symmetries, abelianization, and
specializations (including $\mathrm{BS}(1, n) \cong \mathbb{Z}[1/n] \rtimes_n \mathbb{Z}$ for
$n \neq 0$), proves solvability, residual finiteness, and Hopficity when $|m| = 1$ or $|n| = 1$ via
prime affine quotients `TauCeti.AffineGroup (ZMod p)`, and proves the coprime Baumslag–Solitar
non-Hopfian and non-residually-finite theorem via a Euclidean-division shift representation in
`Equiv.Perm (ℕ × ℤ)`.

## Main declarations

- `baumslagSolitarRelator`, `BaumslagSolitar`, `BaumslagSolitar.a`, `BaumslagSolitar.t`,
  `BaumslagSolitar.conj_t_a_zpow`, `BaumslagSolitar.closure_a_t`: presentation and generators.
- `BaumslagSolitar.instFG`, `BaumslagSolitar.lift`, `BaumslagSolitar.hom_ext`,
  `BaumslagSolitar.homEquiv`, `BaumslagSolitar.negMulEquiv`, `BaumslagSolitar.swapMulEquiv`,
  `BaumslagSolitar.abelianizationMulEquiv`: universal bijection, symmetries, and abelianization.
- `BaumslagSolitar.zeroZeroMulEquiv`, `BaumslagSolitar.oneZeroMulEquiv`,
  `BaumslagSolitar.oneOneMulEquiv`, `BaumslagSolitar.localizationScaleAction`,
  `BaumslagSolitar.oneRightMulEquiv`, `BaumslagSolitar.oneNatMulEquiv`: specializations and
  `BaumslagSolitarOne` bridge.
- `BaumslagSolitar.isSolvable_of_abs_eq_one`, `BaumslagSolitar.residuallyFinite_of_abs_eq_one`,
  `BaumslagSolitar.isHopfian_of_abs_eq_one`: unit-parameter solvability, residual finiteness, and
  Hopficity.
- `BaumslagSolitar.nonHopfianWitness`, `BaumslagSolitar.powerEnd`,
  `BaumslagSolitar.powerEnd_surjective`, `BaumslagSolitar.nonHopfianWitness_ne_one`,
  `BaumslagSolitar.not_isHopfian`, `BaumslagSolitar.not_residuallyFinite`,
  `BaumslagSolitar.not_isHopfian_two_three`, `BaumslagSolitar.not_residuallyFinite_two_three`:
  the Baumslag–Solitar non-Hopfian theorem and $(2, 3)$ specialization.

## References

* Eduardo Silva, *Subshifts and colorings on ascending HNN-extensions of finitely generated
  abelian groups*, arXiv:2103.04414 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement

/-- Defining relator $x_1 x_0^m x_1^{-1} x_0^{-n}$ of $\mathrm{BS}(m, n)$ in `FreeGroup (Fin 2)`. -/
@[expose] def baumslagSolitarRelator (m n : ℤ) : FreeGroup (Fin 2) :=
  FreeGroup.of 1 * (FreeGroup.of 0) ^ m * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0) ^ (-n)

/-- Unfolding equation for `baumslagSolitarRelator`. -/
theorem baumslagSolitarRelator_def (m n : ℤ) : baumslagSolitarRelator m n =
    FreeGroup.of 1 * (FreeGroup.of 0) ^ m * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0) ^ (-n) := rfl

/-- Evaluation of `FreeGroup.lift f` on `baumslagSolitarRelator m n`. -/
@[simp, grind =] theorem lift_baumslagSolitarRelator {G : Type*} [Group G] (f : Fin 2 → G)
    (m n : ℤ) :
    FreeGroup.lift f (baumslagSolitarRelator m n) = f 1 * (f 0) ^ m * (f 1)⁻¹ * (f 0) ^ (-n) := by
  simp [baumslagSolitarRelator_def]

/-- At `(0, 0)`, the Baumslag–Solitar relator is trivial (`1`). -/
@[simp, grind =] theorem baumslagSolitarRelator_zero_zero : baumslagSolitarRelator 0 0 = 1 := by
  simp [baumslagSolitarRelator_def]

/-- The two-parameter Baumslag–Solitar one-relator group
$\mathrm{BS}(m, n) = \langle a, t \mid t a^m t^{-1} = a^n \rangle$ on `FreeGroup (Fin 2)`. -/
abbrev BaumslagSolitar (m n : ℤ) : Type := PresentedGroup {baumslagSolitarRelator m n}

namespace BaumslagSolitar

/-- Base generator $a$ (the image of `0 : Fin 2`) of `BaumslagSolitar m n`. -/
@[expose] def a (m n : ℤ) : BaumslagSolitar m n := PresentedGroup.of 0

/-- Unfolding equation for the base generator `BaumslagSolitar.a`. -/
theorem a_def (m n : ℤ) : a m n = PresentedGroup.of 0 := rfl

/-- Conjugating generator $t$ (the image of `1 : Fin 2`) of `BaumslagSolitar m n`. -/
@[expose] def t (m n : ℤ) : BaumslagSolitar m n := PresentedGroup.of 1

/-- Unfolding equation for the conjugating generator `BaumslagSolitar.t`. -/
theorem t_def (m n : ℤ) : t m n = PresentedGroup.of 1 := rfl

/-- Defining conjugation relation $t a^m t^{-1} = a^n$ in `BaumslagSolitar m n`. -/
theorem conj_t_a_zpow (m n : ℤ) : t m n * (a m n) ^ m * (t m n)⁻¹ = (a m n) ^ n := by
  have hone : PresentedGroup.mk {baumslagSolitarRelator m n}
      (FreeGroup.of 1 * (FreeGroup.of 0) ^ m * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0) ^ (-n)) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_singleton _)
  simp only [map_mul, map_inv, map_zpow, zpow_neg] at hone; exact eq_of_mul_inv_eq_one hone

/-- Inverse conjugation relation $t^{-1} a^n t = a^m$ in `BaumslagSolitar m n`. -/
theorem conj_t_inv_a_zpow (m n : ℤ) : (t m n)⁻¹ * (a m n) ^ n * t m n = (a m n) ^ m := by
  rw [← conj_t_a_zpow m n]; group

/-- Conjugation of inverse powers $t a^{-m} t^{-1} = a^{-n}$ in `BaumslagSolitar m n`. -/
theorem conj_t_a_zpow_neg (m n : ℤ) : t m n * (a m n) ^ (-m) * (t m n)⁻¹ = (a m n) ^ (-n) := by
  rw [zpow_neg, zpow_neg, ← conj_t_a_zpow]; group

/-- The canonical generators `a m n` and `t m n` generate `BaumslagSolitar m n`. -/
@[simp] theorem closure_a_t (m n : ℤ) :
    Subgroup.closure ({a m n, t m n} : Set (BaumslagSolitar m n)) = ⊤ := by
  have hrange : Set.range (PresentedGroup.of : Fin 2 → BaumslagSolitar m n) = {a m n, t m n} := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff,
      Set.mem_singleton_iff, a_def, t_def]; tauto
  rw [← hrange, PresentedGroup.closure_range_of]

/-- Every Baumslag–Solitar group `BaumslagSolitar m n` is finitely generated. -/
instance instFG (m n : ℤ) : Group.FG (BaumslagSolitar m n) :=
  Group.fg_iff.mpr ⟨{a m n, t m n}, closure_a_t m n, Set.toFinite _⟩

/-- Universal homomorphism out of `BaumslagSolitar m n` sending `a ↦ g` and `t ↦ h` when
`h * g ^ m * h⁻¹ = g ^ n`. -/
@[expose] def lift {G : Type*} [Group G] {m n : ℤ} (g h : G) (hrel : h * g ^ m * h⁻¹ = g ^ n) :
    BaumslagSolitar m n →* G :=
  PresentedGroup.toGroup (f := ![g, h]) fun r hr ↦ by
    rw [Set.mem_singleton_iff.mp hr, lift_baumslagSolitarRelator]
    change h * g ^ m * h⁻¹ * g ^ (-n) = 1; rw [hrel, zpow_neg, mul_inv_cancel]

/-- Evaluation of `BaumslagSolitar.lift` on the base generator `a m n`. -/
@[simp, grind =] theorem lift_a {G : Type*} [Group G] {m n : ℤ} (g h : G)
    (hrel : h * g ^ m * h⁻¹ = g ^ n) : lift g h hrel (a m n) = g :=
  (PresentedGroup.toGroup.of (f := ![g, h]) _ (x := 0)).trans rfl

/-- Evaluation of `BaumslagSolitar.lift` on the conjugating generator `t m n`. -/
@[simp, grind =] theorem lift_t {G : Type*} [Group G] {m n : ℤ} (g h : G)
    (hrel : h * g ^ m * h⁻¹ = g ^ n) : lift g h hrel (t m n) = h :=
  (PresentedGroup.toGroup.of (f := ![g, h]) _ (x := 1)).trans rfl

/-- Two homomorphisms out of `BaumslagSolitar m n` are equal if they agree on `a m n` and
`t m n`. -/
@[ext] theorem hom_ext {G : Type*} [Group G] {m n : ℤ} {φ ψ : BaumslagSolitar m n →* G}
    (ha : φ (a m n) = ψ (a m n)) (ht : φ (t m n) = ψ (t m n)) : φ = ψ :=
  PresentedGroup.ext (Fin.forall_fin_two.mpr ⟨ha, ht⟩)

/-- Uniqueness of `BaumslagSolitar.lift` among homomorphisms sending `a m n ↦ g` and `t m n ↦ h`. -/
theorem lift_unique {G : Type*} [Group G] {m n : ℤ} {g h : G} (hrel : h * g ^ m * h⁻¹ = g ^ n)
    (φ : BaumslagSolitar m n →* G) (ha : φ (a m n) = g) (ht : φ (t m n) = h) : φ = lift g h hrel :=
  hom_ext (ha.trans (lift_a g h hrel).symm) (ht.trans (lift_t g h hrel).symm)

/-- Lifting the canonical generators `(a m n, t m n)` recovers the identity homomorphism. -/
@[simp, grind =] theorem lift_a_t (m n : ℤ) :
    lift (a m n) (t m n) (conj_t_a_zpow m n) = MonoidHom.id (BaumslagSolitar m n) := by ext <;> simp

/-- Universal bijection identifying `BaumslagSolitar m n →* G` with pairs `(g, h) : G × G`
satisfying `h * g ^ m * h⁻¹ = g ^ n` via evaluation at `(a m n, t m n)`. -/
@[expose] def homEquiv (m n : ℤ) (G : Type*) [Group G] :
    (BaumslagSolitar m n →* G) ≃ {p : G × G // p.2 * p.1 ^ m * p.2⁻¹ = p.1 ^ n} where
  toFun φ := ⟨(φ (a m n), φ (t m n)), by
    simpa only [map_mul, map_zpow, map_inv] using congrArg φ (conj_t_a_zpow m n)⟩
  invFun p := lift p.val.1 p.val.2 p.property
  left_inv φ := by ext <;> simp
  right_inv p := Subtype.ext (Prod.ext (lift_a p.val.1 p.val.2 p.property)
      (lift_t p.val.1 p.val.2 p.property))

/-- Underlying pair of `BaumslagSolitar.homEquiv m n G φ`. -/
@[simp, grind =] theorem homEquiv_apply (m n : ℤ) {G : Type*} [Group G]
    (φ : BaumslagSolitar m n →* G) : (homEquiv m n G φ : G × G) = (φ (a m n), φ (t m n)) := rfl

/-- Evaluation of `(BaumslagSolitar.homEquiv m n G).symm p` on `a m n`. -/
@[simp, grind =] theorem homEquiv_symm_apply_a (m n : ℤ) {G : Type*} [Group G]
    (p : {p : G × G // p.2 * p.1 ^ m * p.2⁻¹ = p.1 ^ n}) :
    (homEquiv m n G).symm p (a m n) = p.val.1 := lift_a p.val.1 p.val.2 p.property

/-- Evaluation of `(BaumslagSolitar.homEquiv m n G).symm p` on `t m n`. -/
@[simp, grind =] theorem homEquiv_symm_apply_t (m n : ℤ) {G : Type*} [Group G]
    (p : {p : G × G // p.2 * p.1 ^ m * p.2⁻¹ = p.1 ^ n}) :
    (homEquiv m n G).symm p (t m n) = p.val.2 := lift_t p.val.1 p.val.2 p.property

/-- Parameter-negation isomorphism `BaumslagSolitar (-m) (-n) ≃* BaumslagSolitar m n` fixing `a`
and `t`. -/
@[expose] def negMulEquiv (m n : ℤ) : BaumslagSolitar (-m) (-n) ≃* BaumslagSolitar m n :=
  MonoidHom.toMulEquiv (lift (a m n) (t m n) (conj_t_a_zpow_neg m n))
    (lift (a (-m) (-n)) (t (-m) (-n)) (by simpa only [neg_neg] using conj_t_a_zpow_neg (-m) (-n)))
    (by ext <;> simp) (by ext <;> simp)

/-- Forward evaluation of `BaumslagSolitar.negMulEquiv` on `a (-m) (-n)`. -/
@[simp, grind =] theorem negMulEquiv_a (m n : ℤ) : negMulEquiv m n (a (-m) (-n)) = a m n := by
  simp [negMulEquiv]

/-- Forward evaluation of `BaumslagSolitar.negMulEquiv` on `t (-m) (-n)`. -/
@[simp, grind =] theorem negMulEquiv_t (m n : ℤ) : negMulEquiv m n (t (-m) (-n)) = t m n := by
  simp [negMulEquiv]

/-- Inverse evaluation of `BaumslagSolitar.negMulEquiv` on `a m n`. -/
@[simp, grind =] theorem negMulEquiv_symm_a (m n : ℤ) :
    (negMulEquiv m n).symm (a m n) = a (-m) (-n) := by simp [negMulEquiv]

/-- Inverse evaluation of `BaumslagSolitar.negMulEquiv` on `t m n`. -/
@[simp, grind =] theorem negMulEquiv_symm_t (m n : ℤ) :
    (negMulEquiv m n).symm (t m n) = t (-m) (-n) := by simp [negMulEquiv]

/-- Parameter-swap isomorphism `BaumslagSolitar n m ≃* BaumslagSolitar m n` (`a ↦ a`, `t ↦ t⁻¹`). -/
@[expose] def swapMulEquiv (m n : ℤ) : BaumslagSolitar n m ≃* BaumslagSolitar m n :=
  MonoidHom.toMulEquiv
    (lift (a m n) (t m n)⁻¹ (by simpa only [inv_inv] using conj_t_inv_a_zpow m n))
    (lift (a n m) (t n m)⁻¹ (by simpa only [inv_inv] using conj_t_inv_a_zpow n m))
    (by ext <;> simp) (by ext <;> simp)

/-- Forward evaluation of `BaumslagSolitar.swapMulEquiv` on `a n m`. -/
@[simp, grind =] theorem swapMulEquiv_a (m n : ℤ) : swapMulEquiv m n (a n m) = a m n := by
  simp [swapMulEquiv]

/-- Forward evaluation of `BaumslagSolitar.swapMulEquiv` on `t n m`. -/
@[simp, grind =] theorem swapMulEquiv_t (m n : ℤ) : swapMulEquiv m n (t n m) = (t m n)⁻¹ := by
  simp [swapMulEquiv]

/-- Inverse evaluation of `BaumslagSolitar.swapMulEquiv` on `a m n`. -/
@[simp, grind =] theorem swapMulEquiv_symm_a (m n : ℤ) :
    (swapMulEquiv m n).symm (a m n) = a n m := by simp [swapMulEquiv]

/-- Inverse evaluation of `BaumslagSolitar.swapMulEquiv` on `t m n`. -/
@[simp, grind =] theorem swapMulEquiv_symm_t (m n : ℤ) :
    (swapMulEquiv m n).symm (t m n) = (t n m)⁻¹ := by simp [swapMulEquiv]

/-- The $t$-exponent homomorphism `BaumslagSolitar m n →* Multiplicative ℤ` (`a ↦ 1`, `t ↦ 1`). -/
@[expose] def exponentHom (m n : ℤ) : BaumslagSolitar m n →* Multiplicative ℤ :=
  lift 1 (Multiplicative.ofAdd 1) (by simp)

/-- Unfolding equation for `BaumslagSolitar.exponentHom`. -/
theorem exponentHom_def (m n : ℤ) : exponentHom m n = lift 1 (Multiplicative.ofAdd 1) (by simp) :=
  rfl

/-- Evaluation of `BaumslagSolitar.exponentHom` on `a m n`. -/
@[simp, grind =] theorem exponentHom_a (m n : ℤ) : exponentHom m n (a m n) = 1 :=
  lift_a (m := m) (n := n) _ _ _

/-- Evaluation of `BaumslagSolitar.exponentHom` on `t m n`. -/
@[simp, grind =] theorem exponentHom_t (m n : ℤ) :
    exponentHom m n (t m n) = Multiplicative.ofAdd 1 := lift_t (m := m) (n := n) _ _ _

/-- Integer powers of `t m n` inject `ℤ` into `BaumslagSolitar m n`. -/
theorem injective_t_zpow (m n : ℤ) : Function.Injective (fun k : ℤ ↦ (t m n) ^ k) := fun _ _ hjk ↦
  by
    have h := congrArg (fun x ↦ Multiplicative.toAdd (exponentHom m n x)) hjk
    simp only [map_zpow, exponentHom_t, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_one] at h
    exact h

/-- Every Baumslag–Solitar group `BaumslagSolitar m n` is infinite. -/
instance instInfinite (m n : ℤ) : Infinite (BaumslagSolitar m n) :=
  Infinite.of_injective (fun k : ℤ ↦ (t m n) ^ k) (injective_t_zpow m n)

private lemma abelianization_of_a_zpow_natAbs_sub (m n : ℤ) :
    (Group.Abelianization.of (a m n)) ^ ((m - n).natAbs : ℤ) = 1 := by
  have hcomm := congrArg Group.Abelianization.of (conj_t_a_zpow m n)
  simp only [map_mul, map_zpow, map_inv] at hcomm
  have hmn : (Group.Abelianization.of (a m n)) ^ m = (Group.Abelianization.of (a m n)) ^ n := by
    rw [← hcomm, mul_comm (Group.Abelianization.of (t m n)), mul_assoc, mul_inv_cancel, mul_one]
  have hsub : (Group.Abelianization.of (a m n)) ^ (m - n) = 1 := by
    rw [zpow_sub, hmn, mul_inv_cancel]
  rcases Int.natAbs_eq (m - n) with h | h
  · rwa [← h]
  · rw [show ((m - n).natAbs : ℤ) = -(m - n) by omega, zpow_neg, hsub, inv_one]

private lemma abelianization_of_a_zpow_cast (m n k : ℤ) :
    (Group.Abelianization.of (a m n)) ^ (ZMod.cast (k : ZMod (m - n).natAbs) : ℤ) =
      (Group.Abelianization.of (a m n)) ^ k := by
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub k _ (m - n).natAbs).mp
    (ZMod.intCast_zmod_cast (k : ZMod (m - n).natAbs)).symm
  rw [show (ZMod.cast (k : ZMod (m - n).natAbs) : ℤ) = k + ((m - n).natAbs : ℤ) * q by linarith,
    zpow_add, zpow_mul, abelianization_of_a_zpow_natAbs_sub, one_zpow, mul_one]

/-- Canonical group isomorphism identifying `Abelianization (BaumslagSolitar m n)` with
`Multiplicative ℤ × Multiplicative (ZMod (m - n).natAbs)` via `t ↦ (1, 0)` and `a ↦ (0, 1)`. -/
def abelianizationMulEquiv (m n : ℤ) :
    Group.Abelianization (BaumslagSolitar m n) ≃*
      Multiplicative ℤ × Multiplicative (ZMod (m - n).natAbs) :=
  MonoidHom.toMulEquiv
    (Group.Abelianization.lift (lift
      ((1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ZMod (m - n).natAbs))
      (Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative (ZMod (m - n).natAbs)))
      (Prod.ext (by simp) (Multiplicative.toAdd.injective (by
        change Multiplicative.toAdd
          ((1 : Multiplicative (ZMod (m - n).natAbs)) * (Multiplicative.ofAdd 1) ^ m * 1⁻¹) =
            Multiplicative.toAdd ((Multiplicative.ofAdd 1) ^ n)
        simp only [one_mul, inv_one, mul_one, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul]
        rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact Int.dvd_natAbs.mp dvd_rfl)))))
    { toFun := fun p ↦ (Group.Abelianization.of (t m n)) ^ Multiplicative.toAdd p.1 *
        (Group.Abelianization.of (a m n)) ^ (ZMod.cast (Multiplicative.toAdd p.2) : ℤ)
      map_one' := by simp
      map_mul' := fun p q ↦ by
        have ha := abelianization_of_a_zpow_cast m n
          ((ZMod.cast (Multiplicative.toAdd p.2) : ℤ) + ZMod.cast (Multiplicative.toAdd q.2))
        rw [Int.cast_add, ZMod.intCast_zmod_cast, ZMod.intCast_zmod_cast] at ha
        simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, ha, zpow_add, mul_assoc]; congr 1
        rw [← mul_assoc ((Group.Abelianization.of (t m n)) ^ Multiplicative.toAdd q.1),
          mul_comm ((Group.Abelianization.of (t m n)) ^ Multiplicative.toAdd q.1), mul_assoc] }
    (by
      apply Group.Abelianization.hom_ext; ext
      · simpa using (by simpa using abelianization_of_a_zpow_cast m n 1)
      · simp)
    (MonoidHom.ext fun ⟨x, y⟩ ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_zpow,
        Group.Abelianization.lift_apply_of, lift_t, lift_a, MonoidHom.id_apply]
      exact Prod.ext (Multiplicative.toAdd.injective (by simp))
        (Multiplicative.toAdd.injective (by simp)))

/-- Evaluation of `BaumslagSolitar.abelianizationMulEquiv` on `Abelianization.of (a m n)`. -/
@[simp, grind =] theorem abelianizationMulEquiv_of_a (m n : ℤ) :
    abelianizationMulEquiv m n (Group.Abelianization.of (a m n)) = (1, Multiplicative.ofAdd 1) := by
  simp [abelianizationMulEquiv]

/-- Evaluation of `BaumslagSolitar.abelianizationMulEquiv` on `Abelianization.of (t m n)`. -/
@[simp, grind =] theorem abelianizationMulEquiv_of_t (m n : ℤ) :
    abelianizationMulEquiv m n (Group.Abelianization.of (t m n)) = (Multiplicative.ofAdd 1, 1) := by
  simp [abelianizationMulEquiv]

/-- Inverse evaluation of `BaumslagSolitar.abelianizationMulEquiv` on `(ofAdd j, ofAdd k)`. -/
@[simp, grind =] theorem abelianizationMulEquiv_symm_ofAdd_intCast (m n j k : ℤ) :
    (abelianizationMulEquiv m n).symm
        (Multiplicative.ofAdd j, Multiplicative.ofAdd (k : ZMod (m - n).natAbs)) =
      (Group.Abelianization.of (t m n)) ^ j * (Group.Abelianization.of (a m n)) ^ k := by
  simp [abelianizationMulEquiv, abelianization_of_a_zpow_cast]

/-- At `(0, 0)`, `BaumslagSolitar 0 0` is canonically isomorphic to `FreeGroup (Fin 2)`. -/
def zeroZeroMulEquiv : BaumslagSolitar 0 0 ≃* FreeGroup (Fin 2) :=
  MonoidHom.toMulEquiv (lift (m := 0) (n := 0) (FreeGroup.of 0) (FreeGroup.of 1) (by simp))
    (PresentedGroup.mk {baumslagSolitarRelator 0 0})
    (hom_ext (congrArg _ (lift_a (m := 0) (n := 0) _ _ (by simp)))
      (congrArg _ (lift_t (m := 0) (n := 0) _ _ (by simp))))
    (FreeGroup.ext_hom _ _ (Fin.forall_fin_two.mpr
      ⟨lift_a (m := 0) (n := 0) _ _ (by simp), lift_t (m := 0) (n := 0) _ _ (by simp)⟩))

/-- Forward evaluation of `BaumslagSolitar.zeroZeroMulEquiv` on `a 0 0`. -/
@[simp, grind =] theorem zeroZeroMulEquiv_a : zeroZeroMulEquiv (a 0 0) = FreeGroup.of 0 := by
  simp [zeroZeroMulEquiv]

/-- Forward evaluation of `BaumslagSolitar.zeroZeroMulEquiv` on `t 0 0`. -/
@[simp, grind =] theorem zeroZeroMulEquiv_t : zeroZeroMulEquiv (t 0 0) = FreeGroup.of 1 := by
  simp [zeroZeroMulEquiv]

/-- Inverse evaluation of `BaumslagSolitar.zeroZeroMulEquiv` on `FreeGroup.of 0`. -/
@[simp, grind =] theorem zeroZeroMulEquiv_symm_of_zero :
    zeroZeroMulEquiv.symm (FreeGroup.of 0) = a 0 0 := zeroZeroMulEquiv.injective (by simp)

/-- Inverse evaluation of `BaumslagSolitar.zeroZeroMulEquiv` on `FreeGroup.of 1`. -/
@[simp, grind =] theorem zeroZeroMulEquiv_symm_of_one :
    zeroZeroMulEquiv.symm (FreeGroup.of 1) = t 0 0 := zeroZeroMulEquiv.injective (by simp)

/-- In `BaumslagSolitar 1 0`, the relation $t a t^{-1} = 1$ forces $a = 1$. -/
theorem a_one_zero : a 1 0 = 1 := by
  simpa only [zpow_zero, mul_one, inv_mul_cancel, zpow_one] using (conj_t_inv_a_zpow 1 0).symm

/-- At `(1, 0)`, `BaumslagSolitar 1 0` is canonically isomorphic to `Multiplicative ℤ` (`a ↦ 1`,
`t ↦ ofAdd 1`). -/
@[expose] def oneZeroMulEquiv : BaumslagSolitar 1 0 ≃* Multiplicative ℤ :=
  MonoidHom.toMulEquiv (exponentHom 1 0) (zpowersHom (BaumslagSolitar 1 0) (t 1 0))
    (by ext <;> simp [a_one_zero])
    (MonoidHom.ext fun x ↦ Multiplicative.toAdd.injective (by
      rw [show x = Multiplicative.ofAdd (Multiplicative.toAdd x) from rfl]; simp))

/-- Forward evaluation of `BaumslagSolitar.oneZeroMulEquiv` on `a 1 0`. -/
@[simp, grind =] theorem oneZeroMulEquiv_a : oneZeroMulEquiv (a 1 0) = 1 := exponentHom_a 1 0

/-- Forward evaluation of `BaumslagSolitar.oneZeroMulEquiv` on `t 1 0`. -/
@[simp, grind =] theorem oneZeroMulEquiv_t :
    oneZeroMulEquiv (t 1 0) = Multiplicative.ofAdd 1 := exponentHom_t 1 0

/-- Inverse evaluation of `BaumslagSolitar.oneZeroMulEquiv` on `Multiplicative.ofAdd k`. -/
@[simp, grind =] theorem oneZeroMulEquiv_symm_ofAdd (k : ℤ) :
    oneZeroMulEquiv.symm (Multiplicative.ofAdd k) = (t 1 0) ^ k := rfl

/-- In `BaumslagSolitar 1 1`, the canonical generators `a 1 1` and `t 1 1` commute. -/
theorem commute_a_t_one_one : Commute (a 1 1) (t 1 1) :=
  (eq_mul_of_mul_inv_eq (by simpa using conj_t_a_zpow 1 1)).symm

/-- At `(1, 1)`, `BaumslagSolitar 1 1` is canonically isomorphic to
`Multiplicative ℤ × Multiplicative ℤ`. -/
def oneOneMulEquiv : BaumslagSolitar 1 1 ≃* Multiplicative ℤ × Multiplicative ℤ :=
  MonoidHom.toMulEquiv
    (lift (m := 1) (n := 1) (Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ))
      ((1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ℤ)) (by simp))
    { toFun := fun p ↦ (a 1 1) ^ Multiplicative.toAdd p.1 * (t 1 1) ^ Multiplicative.toAdd p.2
      map_one' := by simp
      map_mul' := fun p q ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, zpow_add, mul_assoc]; congr 1
        rw [← mul_assoc ((a 1 1) ^ Multiplicative.toAdd q.1),
          (commute_a_t_one_one.zpow_zpow _ _).eq, mul_assoc] }
    (by ext <;> simp)
    (MonoidHom.ext fun ⟨x, y⟩ ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_zpow, lift_a,
        lift_t, MonoidHom.id_apply]
      exact Prod.ext (Multiplicative.toAdd.injective (by simp))
        (Multiplicative.toAdd.injective (by simp)))

/-- Forward evaluation of `BaumslagSolitar.oneOneMulEquiv` on `a 1 1`. -/
@[simp, grind =] theorem oneOneMulEquiv_a :
    oneOneMulEquiv (a 1 1) = (Multiplicative.ofAdd 1, 1) := by simp [oneOneMulEquiv]

/-- Forward evaluation of `BaumslagSolitar.oneOneMulEquiv` on `t 1 1`. -/
@[simp, grind =] theorem oneOneMulEquiv_t :
    oneOneMulEquiv (t 1 1) = (1, Multiplicative.ofAdd 1) := by simp [oneOneMulEquiv]

/-- Inverse evaluation of `BaumslagSolitar.oneOneMulEquiv` on `(ofAdd j, ofAdd k)`. -/
@[simp, grind =] theorem oneOneMulEquiv_symm_apply (j k : ℤ) :
    oneOneMulEquiv.symm (Multiplicative.ofAdd j, Multiplicative.ofAdd k) =
      (a 1 1) ^ j * (t 1 1) ^ k := by simp [oneOneMulEquiv]

/-- Canonical invertible image of `n : ℤ` in `Localization.Away n`. -/
@[expose] noncomputable def localizationScaleUnit (n : ℤ) : (Localization.Away n)ˣ where
  val := (n : Localization.Away n)
  inv := IsLocalization.Away.invSelf n
  val_inv := by simpa using IsLocalization.Away.mul_invSelf (S := Localization.Away n) n
  inv_val := by
    rw [mul_comm]; simpa using IsLocalization.Away.mul_invSelf (S := Localization.Away n) n

/-- Underlying ring value of `BaumslagSolitar.localizationScaleUnit n`. -/
@[simp, grind =] theorem val_localizationScaleUnit (n : ℤ) :
    ((localizationScaleUnit n : (Localization.Away n)ˣ) : Localization.Away n) =
      (n : Localization.Away n) := rfl

/-- Additive automorphism of `Localization.Away n` given by multiplication by `n`. -/
@[expose] noncomputable def localizationScaleAddEquiv (n : ℤ) :
    Localization.Away n ≃+ Localization.Away n :=
  DistribMulAction.toAddEquiv (Localization.Away n) (localizationScaleUnit n)

/-- Forward evaluation of `BaumslagSolitar.localizationScaleAddEquiv n`. -/
@[simp, grind =] theorem localizationScaleAddEquiv_apply (n : ℤ) (x : Localization.Away n) :
    localizationScaleAddEquiv n x = (n : Localization.Away n) * x := rfl

/-- Inverse evaluation of `BaumslagSolitar.localizationScaleAddEquiv n`. -/
@[simp, grind =] theorem localizationScaleAddEquiv_symm_apply (n : ℤ) (x : Localization.Away n) :
    (localizationScaleAddEquiv n).symm x =
      (((localizationScaleUnit n)⁻¹ : (Localization.Away n)ˣ) : Localization.Away n) * x := rfl

/-- Multiplicative automorphism of `Multiplicative (Localization.Away n)` induced by
`localizationScaleAddEquiv n`. -/
@[expose] noncomputable def localizationScaleMulAut (n : ℤ) :
    MulAut (Multiplicative (Localization.Away n)) :=
  TauCeti.affineAction (Localization.Away n) (localizationScaleUnit n)

/-- Evaluation of `BaumslagSolitar.localizationScaleMulAut n` on `Multiplicative.ofAdd x`. -/
@[simp, grind =] theorem localizationScaleMulAut_apply_ofAdd (n : ℤ) (x : Localization.Away n) :
    localizationScaleMulAut n (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd ((n : Localization.Away n) * x) :=
  Multiplicative.toAdd.injective (by simp [localizationScaleMulAut])

/-- Semidirect-product scaling action of `Multiplicative ℤ` on
`Multiplicative (Localization.Away n)` where `Multiplicative.ofAdd 1` multiplies by `n`. -/
@[expose] noncomputable def localizationScaleAction (n : ℤ) :
    Multiplicative ℤ →* MulAut (Multiplicative (Localization.Away n)) :=
  zpowersHom _ (localizationScaleMulAut n)

/-- Evaluation of `BaumslagSolitar.localizationScaleAction n` on `(ofAdd k, ofAdd x)`. -/
@[simp, grind =] theorem localizationScaleAction_apply_ofAdd (n k : ℤ) (x : Localization.Away n) :
    localizationScaleAction n (Multiplicative.ofAdd k) (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd
        (((localizationScaleUnit n ^ k : (Localization.Away n)ˣ) : Localization.Away n) * x) := by
  apply Multiplicative.toAdd.injective
  change (((localizationScaleMulAut n) ^ k) (Multiplicative.ofAdd x)).toAdd = _
  rw [localizationScaleMulAut, ← map_zpow, TauCeti.affineAction_apply_toAdd]; rfl

private def conjNegPowGen (n : ℤ) (r : ℕ) : BaumslagSolitar 1 n :=
  (t 1 n) ^ (-(r : ℤ)) * a 1 n * (t 1 n) ^ (r : ℤ)

private lemma conj_t_conjNegPowGen (n : ℤ) (r : ℕ) :
    t 1 n * conjNegPowGen n r * (t 1 n)⁻¹ = (conjNegPowGen n r) ^ n := by
  have hrel : t 1 n * a 1 n * (t 1 n)⁻¹ = (a 1 n) ^ n := by simpa using conj_t_a_zpow 1 n
  calc t 1 n * conjNegPowGen n r * (t 1 n)⁻¹
      = MulAut.conj ((t 1 n) ^ (-(r : ℤ))) (t 1 n * a 1 n * (t 1 n)⁻¹) := by
          simp only [conjNegPowGen, MulAut.conj_apply, zpow_neg, inv_inv]; group
    _ = (conjNegPowGen n r) ^ n := by
      rw [hrel, map_zpow, MulAut.conj_apply, conjNegPowGen, zpow_neg, inv_inv]

private lemma conjNegPowGen_add_zpow_pow (n : ℤ) (r d : ℕ) :
    (conjNegPowGen n (r + d)) ^ (n ^ d) = conjNegPowGen n r := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : (conjNegPowGen n (r + d + 1)) ^ n = conjNegPowGen n (r + d) := by
      rw [← conj_t_conjNegPowGen n (r + d + 1)]
      simp only [conjNegPowGen, Nat.cast_add, Nat.cast_one, neg_add_rev, zpow_add, zpow_one,
        zpow_neg]; group
    rw [pow_succ', zpow_mul, ← add_assoc, hstep, ih]

private lemma conjNegPowGen_eq_of_localization_eq {n : ℤ} (hn : n ≠ 0) {x : Localization.Away n}
    {r s : ℕ} {p q : ℤ}
    (hr : x * algebraMap ℤ (Localization.Away n) n ^ r = algebraMap ℤ (Localization.Away n) p)
    (hs : x * algebraMap ℤ (Localization.Away n) n ^ s = algebraMap ℤ (Localization.Away n) q) :
    (conjNegPowGen n r) ^ p = (conjNegPowGen n s) ^ q := by
  have halg : algebraMap ℤ (Localization.Away n) (p * n ^ s) =
      algebraMap ℤ (Localization.Away n) (q * n ^ r) := by
    rw [map_mul, map_pow, map_mul, map_pow, ← hr, ← hs]; ring
  obtain ⟨d, hd⟩ := IsLocalization.Away.exists_of_eq n halg
  have hpq : p * n ^ s = q * n ^ r := mul_left_cancel₀ (pow_ne_zero d hn) hd
  rw [← conjNegPowGen_add_zpow_pow n r s, ← zpow_mul, add_comm r s,
    show n ^ s * p = n ^ r * q by linarith, zpow_mul, conjNegPowGen_add_zpow_pow]

private noncomputable def localizationBaseHom {n : ℤ} (hn : n ≠ 0) :
    Multiplicative (Localization.Away n) →* BaumslagSolitar 1 n where
  toFun u :=
    let x : Localization.Away n := Multiplicative.toAdd u
    (conjNegPowGen n (IsLocalization.Away.surj n x).choose) ^
      (IsLocalization.Away.surj n x).choose_spec.choose
  map_one' := by
    have h0 : (0 : Localization.Away n) * algebraMap ℤ (Localization.Away n) n ^ 0 =
        algebraMap ℤ (Localization.Away n) 0 := by simp
    simpa only [zpow_zero] using conjNegPowGen_eq_of_localization_eq hn
      (IsLocalization.Away.surj n (0 : Localization.Away n)).choose_spec.choose_spec h0
  map_mul' u v := by
    let sx := IsLocalization.Away.surj n (Multiplicative.toAdd u)
    let sy := IsLocalization.Away.surj n (Multiplicative.toAdd v)
    have hxy : (Multiplicative.toAdd u + Multiplicative.toAdd v) *
          algebraMap ℤ (Localization.Away n) n ^ (sx.choose + sy.choose) =
        algebraMap ℤ (Localization.Away n)
          (sx.choose_spec.choose * n ^ sy.choose + sy.choose_spec.choose * n ^ sx.choose) := by
      rw [map_add, map_mul, map_pow, map_mul, map_pow, ← sx.choose_spec.choose_spec,
        ← sy.choose_spec.choose_spec, pow_add]; ring
    let sxy := IsLocalization.Away.surj n (Multiplicative.toAdd u + Multiplicative.toAdd v)
    have heq := conjNegPowGen_eq_of_localization_eq hn sxy.choose_spec.choose_spec hxy
    dsimp only; rw [heq, zpow_add, mul_comm _ (n ^ _), mul_comm _ (n ^ _), zpow_mul, zpow_mul,
      conjNegPowGen_add_zpow_pow, add_comm, conjNegPowGen_add_zpow_pow]

private lemma localizationBaseHom_spec {n : ℤ} (hn : n ≠ 0) {x : Localization.Away n}
    {r : ℕ} {p : ℤ}
    (hr : x * algebraMap ℤ (Localization.Away n) n ^ r = algebraMap ℤ (Localization.Away n) p) :
    localizationBaseHom hn (Multiplicative.ofAdd x) = (conjNegPowGen n r) ^ p :=
  conjNegPowGen_eq_of_localization_eq hn
    (IsLocalization.Away.surj n x).choose_spec.choose_spec hr

private lemma localizationBaseHom_equivariant {n : ℤ} (hn : n ≠ 0) (q : Multiplicative ℤ) :
    (localizationBaseHom hn).comp (localizationScaleAction n q).toMonoidHom =
      (MulAut.conj (zpowersHom (BaumslagSolitar 1 n) (t 1 n) q)).toMonoidHom.comp
        (localizationBaseHom hn) := by
  have h1 : ∀ u, localizationBaseHom hn (localizationScaleAction n (Multiplicative.ofAdd 1) u) =
      MulAut.conj (t 1 n) (localizationBaseHom hn u) := fun u ↦ by
    obtain ⟨r, p, hr⟩ := IsLocalization.Away.surj n (Multiplicative.toAdd u)
    have hnx : ((n : Localization.Away n) * Multiplicative.toAdd u) *
          algebraMap ℤ (Localization.Away n) n ^ r =
        algebraMap ℤ (Localization.Away n) (n * p) := by rw [mul_assoc, hr, map_mul]; simp
    rw [show u = Multiplicative.ofAdd (Multiplicative.toAdd u) from rfl,
      localizationScaleAction_apply_ofAdd, zpow_one, val_localizationScaleUnit,
      localizationBaseHom_spec hn hnx, localizationBaseHom_spec hn hr, ← MulEquiv.coe_toMonoidHom,
      map_zpow, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, conj_t_conjNegPowGen, zpow_mul]
  rw [show q = Multiplicative.ofAdd (Multiplicative.toAdd q) from rfl]
  refine MonoidHom.ext fun u ↦ ?_
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, zpowersHom_apply, toAdd_ofAdd]
  induction Multiplicative.toAdd q using Int.induction_on generalizing u with
  | zero => simp [ofAdd_zero]
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, ofAdd_add, map_mul, MulAut.mul_apply, h1, ih, zpow_add, zpow_one,
      map_mul, MulAut.mul_apply]
  | pred m ih =>
    have hinv (v) : localizationBaseHom hn ((localizationScaleAction n (Multiplicative.ofAdd 1))⁻¹
        v) = (MulAut.conj (t 1 n))⁻¹ (localizationBaseHom hn v) :=
      (MulAut.conj (t 1 n)).injective (by rw [MulAut.apply_inv_self, ← h1, MulAut.apply_inv_self])
    rw [show -(m : ℤ) - 1 = (-1 : ℤ) + -(m : ℤ) by omega, ofAdd_add, map_mul, ofAdd_neg, map_inv,
      MulAut.mul_apply, hinv, ih, zpow_add, zpow_neg_one, map_mul, map_inv, MulAut.mul_apply]

private lemma ofAdd_one_zpow (k : ℤ) :
    (Multiplicative.ofAdd (1 : ℤ)) ^ k = Multiplicative.ofAdd k :=
  Multiplicative.toAdd.injective (by simp)

/-- For every nonzero integer `n ≠ 0`, `BaumslagSolitar 1 n` is canonically isomorphic to
`Multiplicative (Localization.Away n) ⋊[localizationScaleAction n] Multiplicative ℤ`. -/
noncomputable def oneRightMulEquiv {n : ℤ} (hn : n ≠ 0) :
    BaumslagSolitar 1 n ≃*
      Multiplicative (Localization.Away n) ⋊[localizationScaleAction n] Multiplicative ℤ :=
  MonoidHom.toMulEquiv
    (lift (m := 1) (n := n) (SemidirectProduct.inl (Multiplicative.ofAdd (1 : Localization.Away n)))
      (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))) (by
        rw [zpow_one, ← map_inv, ← SemidirectProduct.inl_aut, localizationScaleAction_apply_ofAdd,
          zpow_one, val_localizationScaleUnit, mul_one, ← map_zpow]
        congr 1; exact Multiplicative.toAdd.injective (by simp)))
    (SemidirectProduct.lift (localizationBaseHom hn) (zpowersHom (BaumslagSolitar 1 n) (t 1 n))
      (localizationBaseHom_equivariant hn))
    (by
      ext
      · have h1 : (1 : Localization.Away n) * algebraMap ℤ (Localization.Away n) n ^ 0 =
            algebraMap ℤ (Localization.Away n) 1 := by simp
        simp [localizationBaseHom_spec hn h1, conjNegPowGen]
      · simp)
    (SemidirectProduct.hom_ext
      (MonoidHom.ext fun u ↦ by
        let x : Localization.Away n := Multiplicative.toAdd u
        obtain ⟨r, p, hr⟩ := IsLocalization.Away.surj n x
        rw [show u = Multiplicative.ofAdd x from rfl]
        simp only [MonoidHom.comp_apply, SemidirectProduct.lift_inl, localizationBaseHom_spec hn hr,
          map_zpow, conjNegPowGen, map_mul, lift_t, lift_a, MonoidHom.id_apply,
          ← SemidirectProduct.inr.map_zpow, ofAdd_one_zpow]
        rw [show Multiplicative.ofAdd (r : ℤ) = (Multiplicative.ofAdd (-(r : ℤ)))⁻¹ from
          Multiplicative.toAdd.injective (by simp), ← SemidirectProduct.inl_aut,
          localizationScaleAction_apply_ofAdd, mul_one, ← map_zpow]
        congr 1; apply Multiplicative.toAdd.injective
        simp only [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul]
        have hr' : x * ((localizationScaleUnit n ^ (r : ℤ) : (Localization.Away n)ˣ) :
            Localization.Away n) = (p : Localization.Away n) := by simpa [zpow_natCast] using hr
        rw [← hr', mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
          mul_one])
      (MonoidHom.ext fun q ↦ by
        rw [show q = Multiplicative.ofAdd (Multiplicative.toAdd q) from rfl]
        simp [← SemidirectProduct.inr.map_zpow, ofAdd_one_zpow]))

/-- Forward evaluation of `BaumslagSolitar.oneRightMulEquiv` on `a 1 n`. -/
@[simp, grind =] theorem oneRightMulEquiv_a {n : ℤ} (hn : n ≠ 0) :
    oneRightMulEquiv hn (a 1 n) = SemidirectProduct.inl (Multiplicative.ofAdd 1) := by
  simp [oneRightMulEquiv]

/-- Forward evaluation of `BaumslagSolitar.oneRightMulEquiv` on `t 1 n`. -/
@[simp, grind =] theorem oneRightMulEquiv_t {n : ℤ} (hn : n ≠ 0) :
    oneRightMulEquiv hn (t 1 n) = SemidirectProduct.inr (Multiplicative.ofAdd 1) := by
  simp [oneRightMulEquiv]

/-- Inverse evaluation of `BaumslagSolitar.oneRightMulEquiv` on `inl (ofAdd 1)`. -/
@[simp, grind =] theorem oneRightMulEquiv_symm_inl_ofAdd_one {n : ℤ} (hn : n ≠ 0) :
    (oneRightMulEquiv hn).symm (SemidirectProduct.inl (Multiplicative.ofAdd 1)) = a 1 n :=
  (oneRightMulEquiv hn).injective (by simp)

/-- Inverse evaluation of `BaumslagSolitar.oneRightMulEquiv` on `inr (ofAdd k)`. -/
@[simp, grind =] theorem oneRightMulEquiv_symm_inr_ofAdd {n : ℤ} (hn : n ≠ 0) (k : ℤ) :
    (oneRightMulEquiv hn).symm (SemidirectProduct.inr (Multiplicative.ofAdd k)) = (t 1 n) ^ k :=
  (oneRightMulEquiv hn).injective (by
    rw [MulEquiv.apply_symm_apply, map_zpow, oneRightMulEquiv_t, ← SemidirectProduct.inr.map_zpow,
      ofAdd_one_zpow])

/-- Bridge isomorphism identifying `BaumslagSolitar 1 (k : ℤ)` with `BaumslagSolitarOne k` for
`k ≠ 0`. -/
noncomputable def oneNatMulEquiv {k : ℕ} (hk : k ≠ 0) :
    BaumslagSolitar 1 (k : ℤ) ≃* BaumslagSolitarOne k :=
  (oneRightMulEquiv (Nat.cast_ne_zero.mpr hk)).trans <|
    SemidirectProduct.congr (MulEquiv.refl _) (MulEquiv.refl _) fun q ↦ by
      ext u
      have hunit : localizationScaleUnit (k : ℤ) = BaumslagSolitarOne.scaleUnit k := by ext; simp
      rw [show q = Multiplicative.ofAdd (Multiplicative.toAdd q) from rfl,
        show u = Multiplicative.ofAdd (Multiplicative.toAdd u) from rfl]
      simp only [MulEquiv.trans_apply, MulEquiv.refl_apply,
        localizationScaleAction_apply_ofAdd, BaumslagSolitarOne.scaleAction_apply_ofAdd, hunit]

/-- Forward evaluation of `BaumslagSolitar.oneNatMulEquiv` on `a 1 (k : ℤ)`. -/
@[simp, grind =] theorem oneNatMulEquiv_a {k : ℕ} (hk : k ≠ 0) :
    oneNatMulEquiv hk (a 1 (k : ℤ)) = BaumslagSolitarOne.a k := by
  ext <;> simp [oneNatMulEquiv, BaumslagSolitarOne.a_def]

/-- Forward evaluation of `BaumslagSolitar.oneNatMulEquiv` on `t 1 (k : ℤ)`. -/
@[simp, grind =] theorem oneNatMulEquiv_t {k : ℕ} (hk : k ≠ 0) :
    oneNatMulEquiv hk (t 1 (k : ℤ)) = BaumslagSolitarOne.b k := by
  ext <;> simp [oneNatMulEquiv, BaumslagSolitarOne.b_def]

/-- Inverse evaluation of `BaumslagSolitar.oneNatMulEquiv` on `BaumslagSolitarOne.a k`. -/
@[simp, grind =] theorem oneNatMulEquiv_symm_a {k : ℕ} (hk : k ≠ 0) :
    (oneNatMulEquiv hk).symm (BaumslagSolitarOne.a k) = a 1 (k : ℤ) :=
  (oneNatMulEquiv hk).injective (by simp)

/-- Inverse evaluation of `BaumslagSolitar.oneNatMulEquiv` on `BaumslagSolitarOne.b k`. -/
@[simp, grind =] theorem oneNatMulEquiv_symm_b {k : ℕ} (hk : k ≠ 0) :
    (oneNatMulEquiv hk).symm (BaumslagSolitarOne.b k) = t 1 (k : ℤ) :=
  (oneNatMulEquiv hk).injective (by simp)

/-- For every integer `n`, `BaumslagSolitar 1 n` is solvable. -/
instance instIsSolvableOneLeft (n : ℤ) : Group.IsSolvable (BaumslagSolitar 1 n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact (MulEquiv.isSolvable_congr oneZeroMulEquiv).mpr inferInstance
  · have : Group.IsSolvable
        (Multiplicative (Localization.Away n) ⋊[localizationScaleAction n] Multiplicative ℤ) :=
      Group.isSolvable_of_ker_le_range SemidirectProduct.inl SemidirectProduct.rightHom
        SemidirectProduct.range_inl_eq_ker_rightHom.ge
    exact (MulEquiv.isSolvable_congr (oneRightMulEquiv hn)).mpr inferInstance

private lemma intCast_zmod_ne_zero_of_natAbs_lt {z : ℤ} (hz : z ≠ 0) {M : ℕ}
    (hM : z.natAbs < M) : (z : ZMod M) ≠ 0 := fun h0 ↦ by
  have hdvd : (M : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z M).mp h0
  have hle : M ≤ z.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natCast_dvd.mp hdvd); omega

private noncomputable def primeAffineHom {n : ℤ} {p : ℕ}
    (hu : IsUnit ((Int.castRingHom (ZMod p)) n)) :
    Multiplicative (Localization.Away n) ⋊[localizationScaleAction n] Multiplicative ℤ →*
      TauCeti.AffineGroup (ZMod p) :=
  let ρ : Localization.Away n →+* ZMod p := IsLocalization.Away.lift n hu
  SemidirectProduct.map (AddMonoidHom.toMultiplicative ρ.toAddMonoidHom)
    (zpowersHom (ZMod p)ˣ hu.unit) fun q ↦ MonoidHom.ext fun y ↦ by
      have hunit : Units.map ρ.toMonoidHom (localizationScaleUnit n) = hu.unit := by ext; simp [ρ]
      apply Multiplicative.toAdd.injective
      rw [show q = Multiplicative.ofAdd (Multiplicative.toAdd q) from rfl,
        show y = Multiplicative.ofAdd (Multiplicative.toAdd y) from rfl]
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        localizationScaleAction_apply_ofAdd, zpowersHom_apply, TauCeti.affineAction_apply_toAdd]
      exact (map_mul ρ _ _).trans (by rw [← hunit, ← map_zpow]; rfl)

private lemma residuallyFinite_semidirect_localization {n : ℤ} (hn : n ≠ 0) :
    Group.ResiduallyFinite
      (Multiplicative (Localization.Away n) ⋊[localizationScaleAction n] Multiplicative ℤ) := by
  refine Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0} fun g hg ↦ ?_
  by_cases hright : g.right = 1
  · let x : Localization.Away n := Multiplicative.toAdd g.left
    have hx : x ≠ 0 := fun hx0 ↦ hg (SemidirectProduct.ext (Multiplicative.toAdd.injective hx0)
      hright)
    obtain ⟨r, c, hrc⟩ := IsLocalization.Away.surj n x
    have hc : c ≠ 0 := fun hc0 ↦ hx <| by
      have h0 := congrArg (· * (((localizationScaleUnit n)⁻¹ ^ r : (Localization.Away n)ˣ) :
        Localization.Away n)) (by simpa [hc0] using hrc :
          x * ((localizationScaleUnit n ^ r : (Localization.Away n)ˣ) : Localization.Away n) = 0)
      rwa [mul_assoc, ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one, mul_one,
        zero_mul] at h0
    obtain ⟨p, hple, hp⟩ := Nat.exists_infinite_primes (max n.natAbs c.natAbs + 1)
    have : NeZero p := ⟨hp.ne_zero⟩
    have hndvd : ¬ p ∣ n.natAbs := fun hdvd ↦ (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hdvd).not_gt
      (lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_of_succ_le hple))
    have hu : IsUnit ((Int.castRingHom (ZMod p)) n) := Int.isUnit_intCast_iff_gcd_eq_one.mpr
      (by simpa [Int.gcd] using (hp.coprime_iff_not_dvd.mpr hndvd).symm)
    refine ⟨TauCeti.AffineGroup (ZMod p), inferInstance, inferInstance, primeAffineHom hu,
      fun hmap ↦ intCast_zmod_ne_zero_of_natAbs_lt hc
        (lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_of_succ_le hple)) ?_⟩
    have hρx : IsLocalization.Away.lift n hu x = 0 := by
      simpa [primeAffineHom, x] using
        congrArg (fun z : TauCeti.AffineGroup (ZMod p) ↦ z.left.toAdd) hmap
    have h1 := congrArg (IsLocalization.Away.lift n hu) hrc
    rw [IsLocalization.Away.lift_eq n hu c, map_mul, hρx, zero_mul] at h1; exact h1.symm
  · let k : ℤ := Multiplicative.toAdd g.right
    have hk : k ≠ 0 := fun hk0 ↦ hright (Multiplicative.toAdd.injective hk0)
    have : NeZero (k.natAbs + 1) := ⟨Nat.succ_ne_zero _⟩
    refine ⟨Multiplicative (ZMod (k.natAbs + 1)), inferInstance, inferInstance,
      (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod (k.natAbs + 1)))).comp
        SemidirectProduct.rightHom,
      fun hmap ↦ intCast_zmod_ne_zero_of_natAbs_lt hk (Nat.lt_succ_self k.natAbs) ?_⟩
    simpa [k] using congrArg Multiplicative.toAdd hmap

/-- For every integer `n`, `BaumslagSolitar 1 n` is residually finite. -/
instance instResiduallyFiniteOneLeft (n : ℤ) : Group.ResiduallyFinite (BaumslagSolitar 1 n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact (MulEquiv.residuallyFinite_iff oneZeroMulEquiv).mpr inferInstance
  · have := residuallyFinite_semidirect_localization hn
    exact (MulEquiv.residuallyFinite_iff (oneRightMulEquiv hn)).mpr inferInstance

private lemma exists_mulEquiv_one_left {m n : ℤ} (h : |m| = 1 ∨ |n| = 1) :
    ∃ k : ℤ, Nonempty (BaumslagSolitar m n ≃* BaumslagSolitar 1 k) := by
  have hleft : ∀ {x : ℤ}, |x| = 1 → ∀ y : ℤ,
      ∃ k : ℤ, Nonempty (BaumslagSolitar x y ≃* BaumslagSolitar 1 k) := by
    intro x hx y; rcases eq_or_eq_neg_of_abs_eq hx with rfl | rfl
    · exact ⟨y, ⟨MulEquiv.refl _⟩⟩
    · exact ⟨-y, ⟨(negMulEquiv (-1) y).symm⟩⟩
  rcases h with hm | hn
  · exact hleft hm n
  · obtain ⟨k, ⟨e⟩⟩ := hleft hn m; exact ⟨k, ⟨(swapMulEquiv m n).symm.trans e⟩⟩

/-- Whenever `|m| = 1` or `|n| = 1`, `BaumslagSolitar m n` is solvable. -/
theorem isSolvable_of_abs_eq_one {m n : ℤ} (h : |m| = 1 ∨ |n| = 1) :
    Group.IsSolvable (BaumslagSolitar m n) := by
  obtain ⟨_, ⟨e⟩⟩ := exists_mulEquiv_one_left h
  exact (MulEquiv.isSolvable_congr e).mpr inferInstance

/-- Whenever `|m| = 1` or `|n| = 1`, `BaumslagSolitar m n` is residually finite. -/
theorem residuallyFinite_of_abs_eq_one {m n : ℤ} (h : |m| = 1 ∨ |n| = 1) :
    Group.ResiduallyFinite (BaumslagSolitar m n) := by
  obtain ⟨_, ⟨e⟩⟩ := exists_mulEquiv_one_left h
  exact (MulEquiv.residuallyFinite_iff e).mpr inferInstance

/-- Whenever `|m| = 1` or `|n| = 1`, `BaumslagSolitar m n` is Hopfian. -/
theorem isHopfian_of_abs_eq_one {m n : ℤ} (h : |m| = 1 ∨ |n| = 1) :
    Group.IsHopfian (BaumslagSolitar m n) :=
  Group.ResiduallyFinite.isHopfian (residuallyFinite_of_abs_eq_one h)

/-- Commutator witness $w_{m, n} = (t a t^{-1})^{-1} a^{-1} (t a t^{-1}) a$ in
`BaumslagSolitar m n`. -/
@[expose] def nonHopfianWitness (m n : ℤ) : BaumslagSolitar m n :=
  (t m n * a m n * (t m n)⁻¹)⁻¹ * (a m n)⁻¹ * (t m n * a m n * (t m n)⁻¹) * a m n

/-- Unfolding equation for `BaumslagSolitar.nonHopfianWitness`. -/
theorem nonHopfianWitness_def (m n : ℤ) : nonHopfianWitness m n =
    (t m n * a m n * (t m n)⁻¹)⁻¹ * (a m n)⁻¹ * (t m n * a m n * (t m n)⁻¹) * a m n := rfl

/-- `BaumslagSolitar.nonHopfianWitness m n` is trivial iff `t m n * a m n * (t m n)⁻¹` commutes
with `a m n`. -/
theorem nonHopfianWitness_eq_one_iff_commute (m n : ℤ) :
    nonHopfianWitness m n = 1 ↔ Commute (t m n * a m n * (t m n)⁻¹) (a m n) := by
  rw [nonHopfianWitness_def, commute_iff_eq,
    show (t m n * a m n * (t m n)⁻¹)⁻¹ * (a m n)⁻¹ * (t m n * a m n * (t m n)⁻¹) * a m n =
      (a m n * (t m n * a m n * (t m n)⁻¹))⁻¹ * ((t m n * a m n * (t m n)⁻¹) * a m n) by group,
    inv_mul_eq_one, eq_comm]

/-- `BaumslagSolitar.nonHopfianWitness m n` is trivial iff `⁅t m n * a m n * (t m n)⁻¹, a m n⁆ = 1`.
-/
theorem nonHopfianWitness_eq_one_iff_commutatorElement_eq_one (m n : ℤ) :
    nonHopfianWitness m n = 1 ↔ ⁅t m n * a m n * (t m n)⁻¹, a m n⁆ = 1 :=
  (nonHopfianWitness_eq_one_iff_commute m n).trans commutatorElement_eq_one_iff_commute.symm

/-- The Baumslag–Solitar power endomorphism $\phi_{m, n}$ (`a ↦ a ^ m`, `t ↦ t`). -/
@[expose] def powerEnd (m n : ℤ) : BaumslagSolitar m n →* BaumslagSolitar m n :=
  lift ((a m n) ^ m) (t m n) (by
    have hconj := map_zpow (MulAut.conj (t m n)).toMonoidHom ((a m n) ^ m) m
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hconj
    rw [hconj, conj_t_a_zpow, ← zpow_mul, ← zpow_mul, mul_comm n m])

/-- Evaluation of `BaumslagSolitar.powerEnd m n` on `a m n`. -/
@[simp, grind =] theorem powerEnd_a (m n : ℤ) : powerEnd m n (a m n) = (a m n) ^ m := by
  simp [powerEnd]

/-- Evaluation of `BaumslagSolitar.powerEnd m n` on `t m n`. -/
@[simp, grind =] theorem powerEnd_t (m n : ℤ) : powerEnd m n (t m n) = t m n := by
  simp [powerEnd]

/-- `BaumslagSolitar.powerEnd m n` is the unique endomorphism sending `a ↦ a ^ m` and `t ↦ t`. -/
theorem powerEnd_unique {m n : ℤ} (φ : BaumslagSolitar m n →* BaumslagSolitar m n)
    (ha : φ (a m n) = (a m n) ^ m) (ht : φ (t m n) = t m n) : φ = powerEnd m n :=
  hom_ext (ha.trans (powerEnd_a m n).symm) (ht.trans (powerEnd_t m n).symm)

/-- Evaluation of `BaumslagSolitar.powerEnd m n` on `nonHopfianWitness m n` is trivial. -/
@[simp, grind =] theorem powerEnd_nonHopfianWitness (m n : ℤ) :
    powerEnd m n (nonHopfianWitness m n) = 1 := by
  rw [nonHopfianWitness_def]
  simp only [map_mul, map_inv, powerEnd_t, powerEnd_a, conj_t_a_zpow]
  rw [← zpow_neg, ← zpow_neg, ← zpow_add, ← zpow_add, ← zpow_add, show -n + -m + n + m = 0 by ring,
    zpow_zero]

/-- The commutator witness `nonHopfianWitness m n` always lies in the kernel of `powerEnd m n`. -/
theorem nonHopfianWitness_mem_ker_powerEnd (m n : ℤ) :
    nonHopfianWitness m n ∈ (powerEnd m n).ker :=
  MonoidHom.mem_ker.mpr (powerEnd_nonHopfianWitness m n)

/-- Whenever `Int.gcd m n = 1`, `powerEnd m n` is surjective. -/
theorem powerEnd_surjective {m n : ℤ} (hcop : Int.gcd m n = 1) :
    Function.Surjective (powerEnd m n) := by
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_a_t m n, Subgroup.closure_le]
  rintro x (rfl | rfl)
  · have ht : t m n ∈ (powerEnd m n).range := ⟨t m n, powerEnd_t m n⟩
    have ham : (a m n) ^ m ∈ (powerEnd m n).range := ⟨a m n, powerEnd_a m n⟩
    have han : (a m n) ^ n ∈ (powerEnd m n).range := by
      rw [← conj_t_a_zpow m n]; exact mul_mem (mul_mem ht ham) (inv_mem ht)
    rw [show a m n = ((a m n) ^ m) ^ u * ((a m n) ^ n) ^ v by
      rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm m u, mul_comm n v, huv, zpow_one]]
    exact mul_mem (zpow_mem ham u) (zpow_mem han v)
  · exact ⟨t m n, powerEnd_t m n⟩

private def unitShiftPerm : Equiv.Perm (ℕ × ℤ) := (Equiv.refl ℕ).prodCongr (Equiv.addRight 1)

private lemma unitShiftPerm_zpow_apply (k : ℤ) (j : ℕ) (x : ℤ) :
    (unitShiftPerm ^ k) (j, x) = (j, x + k) := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply,
      show unitShiftPerm (j, x) = (j, x + 1) from rfl, ih]; exact Prod.ext rfl (by omega)
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
      show unitShiftPerm⁻¹ (j, x) = (j, x + -1) from rfl, ih]; exact Prod.ext rfl (by omega)

private def negSecondPerm : Equiv.Perm (ℕ × ℤ) := (Equiv.refl ℕ).prodCongr (Equiv.neg ℤ)

private lemma negSecondPerm_inv : negSecondPerm⁻¹ = negSecondPerm := by ext ⟨j, x⟩ <;> rfl

private def posShiftEquiv (d : ℕ) (hd : 0 < d) : Equiv.Perm (ℕ × ℤ) where
  toFun p := (d * p.1 + (p.2 % (d : ℤ)).toNat, p.2 / (d : ℤ))
  invFun q := (q.1 / d, (d : ℤ) * q.2 + ((q.1 % d : ℕ) : ℤ))
  left_inv := fun ⟨j, x⟩ ↦ by
    have hd0 : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hr : (x % (d : ℤ)).toNat < d := by
      have := Int.emod_lt_of_pos x (Nat.cast_pos.mpr hd); omega
    refine Prod.ext (by simp [Nat.mul_add_div hd, Nat.div_eq_of_lt hr]) ?_
    change (d : ℤ) * (x / (d : ℤ)) + (((d * j + (x % (d : ℤ)).toNat) % d : ℕ) : ℤ) = x
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Int.toNat_of_nonneg (Int.emod_nonneg x hd0),
      Int.mul_ediv_add_emod]
  right_inv := fun ⟨l, q⟩ ↦ by
    have hd0 : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hr : ((l % d : ℕ) : ℤ) < (d : ℤ) := Nat.cast_lt.mpr (Nat.mod_lt l hd)
    refine Prod.ext ?_ ?_
    · change d * (l / d) + (((d : ℤ) * q + ((l % d : ℕ) : ℤ)) % (d : ℤ)).toNat = l
      rw [add_comm ((d : ℤ) * q), Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) hr, Int.toNat_natCast, Nat.div_add_mod]
    · change ((d : ℤ) * q + ((l % d : ℕ) : ℤ)) / (d : ℤ) = q
      rw [add_comm ((d : ℤ) * q), Int.add_mul_ediv_left _ _ hd0,
        Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) hr, zero_add]

private lemma posShiftEquiv_zero_zero (d : ℕ) (hd : 0 < d) :
    posShiftEquiv d hd (0, 0) = (0, 0) := by
  change (d * 0 + ((0 : ℤ) % (d : ℤ)).toNat, (0 : ℤ) / (d : ℤ)) = (0, 0); simp

private lemma posShiftEquiv_zero_one {d : ℕ} (hd : 2 ≤ d) :
    posShiftEquiv d (by omega) (0, 1) = (1, 0) := by
  change (d * 0 + ((1 : ℤ) % (d : ℤ)).toNat, (1 : ℤ) / (d : ℤ)) = (1, 0)
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]; rfl

private lemma posShiftEquiv_self (d : ℕ) (hd : 0 < d) (j : ℕ) :
    posShiftEquiv d hd (j, (d : ℤ)) = (d * j, 1) := by
  change (d * j + ((d : ℤ) % (d : ℤ)).toNat, (d : ℤ) / (d : ℤ)) = (d * j, 1)
  rw [Int.emod_self, Int.toNat_zero, add_zero, Int.ediv_self (by omega)]

private lemma posShiftEquiv_pred {d : ℕ} (hd : 2 ≤ d) (j : ℕ) :
    posShiftEquiv d (by omega) (j, (d : ℤ) - 1) = (d * j + d - 1, 0) := by
  change (d * j + (((d : ℤ) - 1) % (d : ℤ)).toNat, ((d : ℤ) - 1) / (d : ℤ)) = (d * j + d - 1, 0)
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  exact Prod.ext (by omega) rfl

private lemma posShiftEquiv_conj_zpow (d : ℕ) (hd : 0 < d) :
    posShiftEquiv d hd * unitShiftPerm ^ (d : ℤ) * (posShiftEquiv d hd)⁻¹ = unitShiftPerm := by
  apply Equiv.Perm.ext; rintro ⟨l, q⟩; simp only [Equiv.Perm.mul_apply]
  have hstep : (unitShiftPerm ^ (d : ℤ)) ((posShiftEquiv d hd)⁻¹ (l, q)) =
      (posShiftEquiv d hd)⁻¹ (l, q + 1) := by
    change (unitShiftPerm ^ (d : ℤ)) (l / d, (d : ℤ) * q + ((l % d : ℕ) : ℤ)) =
      (l / d, (d : ℤ) * (q + 1) + ((l % d : ℕ) : ℤ))
    rw [unitShiftPerm_zpow_apply]; exact Prod.ext rfl (by dsimp only; ring)
  rw [hstep]; exact (posShiftEquiv d hd).apply_symm_apply (l, q + 1)

private def signedShiftEquiv (n : ℤ) (hn : 0 < n.natAbs) : Equiv.Perm (ℕ × ℤ) :=
  if 0 ≤ n then posShiftEquiv n.natAbs hn else posShiftEquiv n.natAbs hn * negSecondPerm

private lemma signedShiftEquiv_conj_zpow (n : ℤ) (hn : 0 < n.natAbs) :
    signedShiftEquiv n hn * unitShiftPerm ^ n * (signedShiftEquiv n hn)⁻¹ = unitShiftPerm := by
  dsimp only [signedShiftEquiv]; split_ifs with hnonneg
  · rw [congrArg (unitShiftPerm ^ ·) (Int.natAbs_of_nonneg hnonneg).symm]
    exact posShiftEquiv_conj_zpow n.natAbs hn
  · have hneg : negSecondPerm * unitShiftPerm ^ (-(n.natAbs : ℤ)) * negSecondPerm⁻¹ =
        unitShiftPerm ^ (n.natAbs : ℤ) := Equiv.Perm.ext fun ⟨j, x⟩ ↦ by
      rw [negSecondPerm_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        show negSecondPerm (j, x) = (j, -x) from rfl, unitShiftPerm_zpow_apply,
        unitShiftPerm_zpow_apply]
      exact Prod.ext rfl (by change -(-x + -(n.natAbs : ℤ)) = x + (n.natAbs : ℤ); omega)
    rw [congrArg (unitShiftPerm ^ ·) (by omega : n = -(n.natAbs : ℤ)),
      show posShiftEquiv n.natAbs hn * negSecondPerm * unitShiftPerm ^ (-(n.natAbs : ℤ)) *
          (posShiftEquiv n.natAbs hn * negSecondPerm)⁻¹ = posShiftEquiv n.natAbs hn *
          (negSecondPerm * unitShiftPerm ^ (-(n.natAbs : ℤ)) * negSecondPerm⁻¹) *
          (posShiftEquiv n.natAbs hn)⁻¹ by group, hneg, posShiftEquiv_conj_zpow]

private lemma signedShiftEquiv_evals {M : ℕ} {n : ℤ} (hk : 2 ≤ n.natAbs) :
    signedShiftEquiv n (by omega) (0, 0) = (0, 0) ∧
    signedShiftEquiv n (by omega) (0, if 0 ≤ n then 1 else -1) = (1, 0) ∧
    (signedShiftEquiv n (by omega))⁻¹ (2 * M * n.natAbs, 1) = (2 * M, n) ∧
    signedShiftEquiv n (by omega) (2 * M, n - if 0 ≤ n then 1 else -1) =
      (2 * M * n.natAbs + n.natAbs - 1, 0) := by
  have hk0 : 0 < n.natAbs := by omega
  have hinv : (posShiftEquiv n.natAbs hk0)⁻¹ (2 * M * n.natAbs, 1) = (2 * M, (n.natAbs : ℤ)) :=
    (posShiftEquiv n.natAbs hk0).symm_apply_eq.mpr
      (by rw [posShiftEquiv_self, mul_comm n.natAbs (2 * M)])
  have hsub : posShiftEquiv n.natAbs hk0 (2 * M, (n.natAbs : ℤ) - 1) =
      (2 * M * n.natAbs + n.natAbs - 1, 0) := by
    simpa [mul_comm n.natAbs (2 * M)] using posShiftEquiv_pred hk (2 * M)
  by_cases hnonneg : 0 ≤ n
  · simp only [signedShiftEquiv, hnonneg, ↓reduceIte]
    exact ⟨posShiftEquiv_zero_zero _ hk0, posShiftEquiv_zero_one hk,
      by rw [hinv, Int.natAbs_of_nonneg hnonneg],
      by rw [show n - 1 = (n.natAbs : ℤ) - 1 by omega]; exact hsub⟩
  · simp only [signedShiftEquiv, hnonneg, ↓reduceIte, Equiv.Perm.mul_apply, mul_inv_rev,
      negSecondPerm_inv]
    exact ⟨by rw [show negSecondPerm (0, 0) = (0, 0) from rfl, posShiftEquiv_zero_zero],
      by rw [show negSecondPerm (0, -1) = (0, 1) from rfl, posShiftEquiv_zero_one hk],
      by rw [hinv]; exact Prod.ext rfl (by change -(n.natAbs : ℤ) = n; omega),
      by rw [show negSecondPerm (2 * M, n - -1) = (2 * M, (n.natAbs : ℤ) - 1) from
        Prod.ext rfl (by change -(n - -1) = (n.natAbs : ℤ) - 1; omega)]; exact hsub⟩

private lemma not_commute_conj_t_a_of_two_le_left {M : ℕ} (hM : 2 ≤ M) {n : ℤ}
    (hk : 2 ≤ n.natAbs) (hMk : M ≠ n.natAbs) :
    ¬ Commute (t (M : ℤ) n * a (M : ℤ) n * (t (M : ℤ) n)⁻¹) (a (M : ℤ) n) := by
  let k : ℕ := n.natAbs
  have hM0 : 0 < M := by omega
  have hk0 : 0 < k := by omega
  have hMk4 : 4 ≤ M * k := Nat.mul_le_mul hM hk
  obtain ⟨he00, he0ε, heinv, hesub⟩ := signedShiftEquiv_evals (M := M) hk
  let L : ℕ := 2 * M * k + M - 1
  let σ : Equiv.Perm (ℕ × ℤ) := (Equiv.swap (1 : ℕ) L).prodCongr (Equiv.refl ℤ)
  have hσ_inv : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right <|
    Equiv.Perm.ext fun ⟨l, q⟩ ↦ Prod.ext (Equiv.swap_apply_self 1 L l) rfl
  have hσ_comm : σ * unitShiftPerm = unitShiftPerm * σ := by ext ⟨l, q⟩ <;> rfl
  let τ : Equiv.Perm (ℕ × ℤ) := (signedShiftEquiv n hk0)⁻¹ * σ * posShiftEquiv M hM0
  have hrel : τ * unitShiftPerm ^ (M : ℤ) * τ⁻¹ = unitShiftPerm ^ n := by
    have hσ_conj : σ * unitShiftPerm * σ⁻¹ = unitShiftPerm := by
      rw [hσ_comm, mul_assoc, mul_inv_cancel, mul_one]
    have he_inv : (signedShiftEquiv n hk0)⁻¹ * unitShiftPerm * signedShiftEquiv n hk0 =
        unitShiftPerm ^ n := by
      conv_lhs => rw [← signedShiftEquiv_conj_zpow n hk0]
      group
    rw [show τ * unitShiftPerm ^ (M : ℤ) * τ⁻¹ = (signedShiftEquiv n hk0)⁻¹ *
        (σ * (posShiftEquiv M hM0 * unitShiftPerm ^ (M : ℤ) * (posShiftEquiv M hM0)⁻¹) * σ⁻¹) *
        signedShiftEquiv n hk0 by simp only [τ]; group,
      posShiftEquiv_conj_zpow M hM0, hσ_conj, he_inv]
  let ρ : BaumslagSolitar (M : ℤ) n →* Equiv.Perm (ℕ × ℤ) := lift unitShiftPerm τ hrel
  let β : Equiv.Perm (ℕ × ℤ) := τ * unitShiftPerm * τ⁻¹
  have hτ_expand : β = (signedShiftEquiv n hk0)⁻¹ * σ * posShiftEquiv M hM0 * unitShiftPerm *
      (posShiftEquiv M hM0)⁻¹ * σ * signedShiftEquiv n hk0 := by
    simp only [β, τ]; rw [mul_inv_rev, mul_inv_rev, inv_inv, hσ_inv]; group
  have hβ0 : signedShiftEquiv n hk0 (β (0, 0)) = (L, 0) := by
    change (signedShiftEquiv n hk0 * β) (0, 0) = (L, 0)
    rw [show signedShiftEquiv n hk0 * β = σ * posShiftEquiv M hM0 * unitShiftPerm *
        (posShiftEquiv M hM0)⁻¹ * σ * signedShiftEquiv n hk0 by rw [hτ_expand]; group]
    simp only [Equiv.Perm.mul_apply, he00]
    rw [show σ (0, 0) = (0, 0) from Prod.ext
          (Equiv.swap_apply_of_ne_of_ne (by omega : (0 : ℕ) ≠ 1) (by omega : (0 : ℕ) ≠ L)) rfl,
      show (posShiftEquiv M hM0)⁻¹ (0, 0) = (0, 0) from
        (posShiftEquiv M hM0).symm_apply_eq.mpr (posShiftEquiv_zero_zero M hM0).symm,
      show unitShiftPerm (0, 0) = (0, 1) from rfl, posShiftEquiv_zero_one hM]
    exact Prod.ext (Equiv.swap_apply_left 1 L) rfl
  let ε : ℤ := if 0 ≤ n then 1 else -1
  have hβε : β (0, ε) = (2 * M, n) := by
    rw [hτ_expand]; simp only [Equiv.Perm.mul_apply]
    have hmul : M * (2 * k) = 2 * M * k := by ring
    have heM_invL : (posShiftEquiv M hM0)⁻¹ (L, 0) = (2 * k, (M : ℤ) - 1) :=
      (posShiftEquiv M hM0).symm_apply_eq.mpr
        (by simpa [L, hmul] using (posShiftEquiv_pred hM (2 * k)).symm)
    have heM_M : posShiftEquiv M hM0 (2 * k, (M : ℤ)) = (2 * M * k, 1) := by
      simpa [hmul] using posShiftEquiv_self M hM0 (2 * k)
    have h2Mk : 2 * M * k = 2 * (M * k) := mul_assoc 2 M k
    rw [he0ε, show σ (1, 0) = (L, 0) from Prod.ext (Equiv.swap_apply_left 1 L) rfl, heM_invL,
      show unitShiftPerm (2 * k, (M : ℤ) - 1) = (2 * k, (M : ℤ)) from
        Prod.ext rfl (sub_add_cancel (M : ℤ) 1), heM_M,
      show σ (2 * M * k, 1) = (2 * M * k, 1) from
        Prod.ext (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)) rfl, heinv]
  intro hcomm
  have hcomm_ε : β * unitShiftPerm ^ ε = unitShiftPerm ^ ε * β :=
    (show Commute β unitShiftPerm by
      simpa only [ρ, map_mul, map_inv, lift_t, lift_a] using hcomm.map ρ).zpow_right ε
  have hβ0_val : β (0, 0) = (2 * M, n - ε) := by
    have h1 : (unitShiftPerm ^ ε) (β (0, 0)) = (2 * M, n) := by
      rw [← Equiv.Perm.mul_apply, ← hcomm_ε, Equiv.Perm.mul_apply, unitShiftPerm_zpow_apply,
        zero_add, hβε]
    have h2 := congrArg (unitShiftPerm ^ (-ε)) h1
    rwa [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply,
      unitShiftPerm_zpow_apply, ← sub_eq_add_neg] at h2
  have heq_fst : 2 * M * k + M - 1 = 2 * M * k + k - 1 :=
    congrArg Prod.fst (hβ0.symm.trans ((congrArg (signedShiftEquiv n hk0) hβ0_val).trans hesub))
  exact hMk (by omega)

/-- Whenever `2 ≤ |m|`, `2 ≤ |n|`, and `|m| ≠ |n|`, `t m n * a m n * (t m n)⁻¹` does not commute
with `a m n` in `BaumslagSolitar m n`. -/
theorem not_commute_conj_t_a {m n : ℤ} (hm : 2 ≤ |m|) (hn : 2 ≤ |n|) (hmn : |m| ≠ |n|) :
    ¬ Commute (t m n * a m n * (t m n)⁻¹) (a m n) := by
  have hmabs := Int.natCast_natAbs m; have hnabs := Int.natCast_natAbs n
  have hm' : 2 ≤ m.natAbs := by omega
  have hn' : 2 ≤ n.natAbs := by omega
  have hmn' : m.natAbs ≠ n.natAbs := by omega
  rcases le_or_gt 0 m with hm0 | hm0
  · rw [← Int.natAbs_of_nonneg hm0]; exact not_commute_conj_t_a_of_two_le_left hm' hn' hmn'
  · intro hcomm
    have hcomm_neg : Commute (t (-m) (-n) * a (-m) (-n) * (t (-m) (-n))⁻¹) (a (-m) (-n)) := by
      simpa only [MulEquiv.coe_toMonoidHom, map_mul, map_inv, negMulEquiv_symm_t,
        negMulEquiv_symm_a] using hcomm.map (negMulEquiv m n).symm.toMonoidHom
    rw [show -m = (m.natAbs : ℤ) by omega] at hcomm_neg
    exact not_commute_conj_t_a_of_two_le_left hm' (by simpa only [Int.natAbs_neg] using hn')
      (by simpa only [Int.natAbs_neg] using hmn') hcomm_neg

/-- Whenever `2 ≤ |m|`, `2 ≤ |n|`, and `|m| ≠ |n|`, `nonHopfianWitness m n ≠ 1`. -/
theorem nonHopfianWitness_ne_one {m n : ℤ} (hm : 2 ≤ |m|) (hn : 2 ≤ |n|) (hmn : |m| ≠ |n|) :
    nonHopfianWitness m n ≠ 1 :=
  fun h1 ↦ not_commute_conj_t_a hm hn hmn ((nonHopfianWitness_eq_one_iff_commute m n).mp h1)

/-- Whenever `2 ≤ |m|`, `2 ≤ |n|`, and `|m| ≠ |n|`, `⁅t m n * a m n * (t m n)⁻¹, a m n⁆ ≠ 1`. -/
theorem commutatorElement_conj_t_a_ne_one {m n : ℤ} (hm : 2 ≤ |m|) (hn : 2 ≤ |n|)
    (hmn : |m| ≠ |n|) : ⁅t m n * a m n * (t m n)⁻¹, a m n⁆ ≠ 1 :=
  fun h1 ↦ nonHopfianWitness_ne_one hm hn hmn
    ((nonHopfianWitness_eq_one_iff_commutatorElement_eq_one m n).mpr h1)

/-- **Baumslag–Solitar non-Hopfian theorem**: for coprime `m, n : ℤ` with `2 ≤ |m|` and `2 ≤ |n|`,
`BaumslagSolitar m n` is not Hopfian. -/
theorem not_isHopfian {m n : ℤ} (hm : 2 ≤ |m|) (hn : 2 ≤ |n|) (hcop : Int.gcd m n = 1) :
    ¬ Group.IsHopfian (BaumslagSolitar m n) := by
  have hmn : |m| ≠ |n| := fun heq ↦ by
    have hmabs := Int.natCast_natAbs m; have hnabs := Int.natCast_natAbs n
    have hgcd : Int.gcd m n = m.natAbs := by
      rw [Int.gcd, show n.natAbs = m.natAbs by omega, Nat.gcd_self]
    omega
  exact fun hhopf ↦ nonHopfianWitness_ne_one hm hn hmn
    ((hhopf.injective_of_surjective (powerEnd_surjective hcop))
      ((powerEnd_nonHopfianWitness m n).trans (map_one (powerEnd m n)).symm))

/-- **Baumslag–Solitar non-residual-finiteness theorem**: for coprime `m, n : ℤ` with `2 ≤ |m|`
and `2 ≤ |n|`, `BaumslagSolitar m n` is not residually finite. -/
theorem not_residuallyFinite {m n : ℤ} (hm : 2 ≤ |m|) (hn : 2 ≤ |n|) (hcop : Int.gcd m n = 1) :
    ¬ Group.ResiduallyFinite (BaumslagSolitar m n) :=
  fun hrf ↦ not_isHopfian hm hn hcop (Group.ResiduallyFinite.isHopfian hrf)

/-- The classical finitely presented one-relator group `BaumslagSolitar 2 3` is not Hopfian. -/
theorem not_isHopfian_two_three : ¬ Group.IsHopfian (BaumslagSolitar 2 3) :=
  not_isHopfian (by decide) (by decide) (by decide)

/-- The classical finitely presented one-relator group `BaumslagSolitar 2 3` is not residually
finite. -/
theorem not_residuallyFinite_two_three : ¬ Group.ResiduallyFinite (BaumslagSolitar 2 3) :=
  not_residuallyFinite (by decide) (by decide) (by decide)

end BaumslagSolitar

end
