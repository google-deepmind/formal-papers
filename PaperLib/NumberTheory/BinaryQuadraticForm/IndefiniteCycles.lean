module

public import TauCeti.NumberTheory.BinaryQuadraticForm.IndefiniteReduction.Basic
public import TauCeti.NumberTheory.BinaryQuadraticForm.IndefiniteReduction.Cycles
public import TauCeti.NumberTheory.BinaryQuadraticForm.IndefiniteReduction.Root
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Narrow.Equivalence
import Mathlib.Data.Int.Order.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Cycles of Gauss Reduced Indefinite Binary Quadratic Forms and Narrow Class Bijections

An integral binary quadratic form $f(x, y) = a x^2 + b x y + c y^2$ of positive nonsquare
discriminant $D = b^2 - 4 a c$ has two irrational real roots
$\xi(f) = (-b + \sqrt{D}) / (2 a)$ (`firstRoot`) and $\eta(f) = (-b - \sqrt{D}) / (2 a)$
(`secondRoot`). Under the proper left action $(f \mapsto f \circ \gamma^{-1})$ of
$\mathrm{SL}_2(\mathbb{Z})$, both roots transform covariantly by fractional linear transformations
(`firstRoot_smul`, `secondRoot_smul`), and $f$ is Gauss reduced (`IsGaussReduced`) if and only if
$|\xi(f)| < 1 < |\eta(f)|$ and $\xi(f) \eta(f) < 0$ (`isGaussReduced_iff_roots`).

This module establishes:

* the root characterization of Gauss reducedness and $\mathrm{SL}_2(\mathbb{Z})$ Möbius
  equivariance of `firstRoot` and `secondRoot`;
* Gauss's cycle completeness theorem (`sameCycle_reductionPerm_of_smul_eq`,
  `exists_smul_eq_iff_sameCycle_reductionPerm`): two Gauss reduced forms of nonsquare discriminant
  $D$ are $\mathrm{SL}_2(\mathbb{Z})$-equivalent if and only if they lie in the same cycle of
  `reductionPerm D`, proved by strong induction on the bottom-row $\ell^1$ complexity
  $|\gamma_{1,0}| + |\gamma_{1,1}|$;
* restriction of the reduction permutation to primitive Gauss reduced forms
  (`primitiveGaussReducedForms`, `primitiveReductionPerm`, `primitiveGaussCycleSetoid`), explicit
  bijections with proper equivalence classes (`primitiveGaussCycleEquivProperClass`) and with the
  narrow Picard group of the quadratic order (`primitiveGaussCycleEquivNarrowPic`), finite cycle
  cardinality certificates (`natCard_properClass_eq_of_cycles`, `natCard_narrowPic_eq_of_cycles`),
  computable reduction and reducedness helpers (`reductionStepExplicit`,
  `isPrimitiveGaussReducedBool`), and concrete narrow class counts at $D = 5$ and $D = 12$ under
  standard Lean axioms.

## Main declarations

* `TauCeti.BinaryQuadraticForm.firstRoot`, `TauCeti.BinaryQuadraticForm.secondRoot`,
  `TauCeti.BinaryQuadraticForm.isGaussReduced_iff_roots`,
  `TauCeti.BinaryQuadraticForm.firstRoot_smul`, `TauCeti.BinaryQuadraticForm.secondRoot_smul`.
* `TauCeti.BinaryQuadraticForm.sameCycle_reductionPerm_of_smul_eq`,
  `TauCeti.BinaryQuadraticForm.exists_smul_eq_iff_sameCycle_reductionPerm`.
* `TauCeti.BinaryQuadraticForm.primitiveGaussReducedForms`,
  `TauCeti.BinaryQuadraticForm.primitiveReductionPerm`,
  `TauCeti.BinaryQuadraticForm.primitiveGaussCycleSetoid`,
  `TauCeti.BinaryQuadraticForm.primitiveGaussCycleEquivProperClass`,
  `TauCeti.BinaryQuadraticForm.primitiveGaussCycleEquivNarrowPic`,
  `TauCeti.BinaryQuadraticForm.natCard_properClass_eq_of_cycles`,
  `TauCeti.BinaryQuadraticForm.natCard_narrowPic_eq_of_cycles`,
  `TauCeti.BinaryQuadraticForm.reductionStepExplicit`,
  `TauCeti.BinaryQuadraticForm.isPrimitiveGaussReducedBool`.

## Source correspondence

### Literature references

* C. F. Gauss, *Disquisitiones Arithmeticae*, arts. 183–197.
* H. Cohen, *A Course in Computational Algebraic Number Theory*, Graduate Texts in Mathematics
  138, Springer, 1993, §5.6.
* J. Buchmann and U. Vollmer, *Binary Quadratic Forms: An Algorithmic Approach*, Springer, 2007,
  Chapter 6.

## References

* Malik Amir, Yang-Hui He, Kyu-Hwan Lee, Thomas Oliver, Eldar Sultanow, *Machine Learning Class
  Numbers of Real Quadratic Fields*, arXiv:2209.09283 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset Matrix MulAction
open scoped MatrixGroups

namespace TauCeti.BinaryQuadraticForm

/-! ### Roots of Indefinite Forms and Möbius Equivariance -/

private theorem sq_sqrt_discrim {f : BinaryQuadraticForm ℤ} (hd : 0 ≤ f.discrim) :
    √(f.discrim : ℝ) ^ 2 = (f.b : ℝ) ^ 2 - 4 * f.a * f.c := by
  have hd' : (0 : ℝ) ≤ f.discrim := by exact_mod_cast hd
  rw [Real.sq_sqrt hd', discrim_def, discrim]
  push_cast
  ring

/-- For a form of nonnegative nonsquare discriminant, `firstRoot` is nonzero. -/
theorem firstRoot_ne_zero {f : BinaryQuadraticForm ℤ} (hd : 0 ≤ f.discrim)
    (hD : ¬ IsSquare f.discrim) : f.firstRoot ≠ 0 := by
  have ha := a_ne_zero_of_not_isSquare_discrim hD
  have hc := c_ne_zero_of_not_isSquare_discrim hD
  have hmul := firstRoot_mul_secondRoot hd
  intro h0
  rw [h0, zero_mul] at hmul
  exact div_ne_zero (Int.cast_ne_zero.mpr hc) (Int.cast_ne_zero.mpr ha) hmul.symm

/-- For a form of nonnegative nonsquare discriminant, `secondRoot` is nonzero. -/
theorem secondRoot_ne_zero {f : BinaryQuadraticForm ℤ} (hd : 0 ≤ f.discrim)
    (hD : ¬ IsSquare f.discrim) : f.secondRoot ≠ 0 := by
  have ha := a_ne_zero_of_not_isSquare_discrim hD
  have hc := c_ne_zero_of_not_isSquare_discrim hD
  have hmul := firstRoot_mul_secondRoot hd
  intro h0
  rw [h0, mul_zero] at hmul
  exact div_ne_zero (Int.cast_ne_zero.mpr hc) (Int.cast_ne_zero.mpr ha) hmul.symm

/-- For a Gauss reduced form `f`, `f.a` and `f.firstRoot` have the same strict sign. -/
theorem IsGaussReduced.mul_firstRoot_pos {f : BinaryQuadraticForm ℤ} (hf : f.IsGaussReduced) :
    0 < (f.a : ℝ) * f.firstRoot := by
  have ha : (f.a : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (left_ne_zero_of_mul (isGaussReduced_iff.mp hf).1.ne)
  have hb := (isGaussReduced_iff_abs_sqrt_sub_lt.mp hf).2
  have hmul : (f.a : ℝ) * f.firstRoot = (-(f.b : ℝ) + √(f.discrim : ℝ)) / 2 := by
    rw [firstRoot_def]; field_simp
  linarith

/-- For a Gauss reduced form `f`, `f.a` and `f.secondRoot` have opposite strict signs. -/
theorem IsGaussReduced.mul_secondRoot_neg {f : BinaryQuadraticForm ℤ} (hf : f.IsGaussReduced) :
    (f.a : ℝ) * f.secondRoot < 0 := by
  have ha : (f.a : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (left_ne_zero_of_mul (isGaussReduced_iff.mp hf).1.ne)
  have hb₀ : (0 : ℝ) < f.b := Int.cast_pos.mpr hf.b_pos
  have hs₀ : 0 ≤ √(f.discrim : ℝ) := Real.sqrt_nonneg _
  have hmul : (f.a : ℝ) * f.secondRoot = (-(f.b : ℝ) - √(f.discrim : ℝ)) / 2 := by
    rw [secondRoot_def]; field_simp
  linarith

/-- Factorization of `(γ • f).a` through the Möbius denominators at `firstRoot` and
`secondRoot`. -/
theorem mul_denom_firstRoot_mul_denom_secondRoot {f : BinaryQuadraticForm ℤ} (ha : f.a ≠ 0)
    (hd : 0 ≤ f.discrim) (γ : SL(2, ℤ)) :
    (f.a : ℝ) * ((γ 1 0 : ℝ) * f.firstRoot + γ 1 1) *
        ((γ 1 0 : ℝ) * f.secondRoot + γ 1 1) = ((γ • f).a : ℝ) := by
  have ha' : (f.a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hsq := sq_sqrt_discrim hd
  rw [firstRoot_def, secondRoot_def, smul_a]
  push_cast
  field_simp
  linear_combination -(γ 1 0 : ℝ) ^ 2 * hsq

private theorem coe_T_zpow_mul_S (k : ℤ) :
    ((ModularGroup.T ^ k * ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![k, -1], ![1, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, ModularGroup.coe_S,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- Action of `reductionStep` on `firstRoot`: `ξ(f.reductionStep) = k - 1 / ξ(f)` where
`k = -((⌊√D⌋ + b) / (2 c))`. -/
theorem firstRoot_reductionStep {f : BinaryQuadraticForm ℤ} (hpos : 0 < f.discrim)
    (hD : ¬ IsSquare f.discrim) :
    f.reductionStep.firstRoot =
      -(((Int.sqrt f.discrim + f.b) / (2 * f.c) : ℤ) : ℝ) - 1 / f.firstRoot := by
  set k : ℤ := -((Int.sqrt f.discrim + f.b) / (2 * f.c))
  have hξ := firstRoot_ne_zero hpos.le hD
  have hmat := coe_T_zpow_mul_S k
  rw [reductionStep_eq_smul, firstRoot_smul hpos.le hD,
    congrFun (congrFun hmat 0) 0, congrFun (congrFun hmat 0) 1,
    congrFun (congrFun hmat 1) 0, congrFun (congrFun hmat 1) 1]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, k, Int.cast_neg,
    Int.cast_one, Int.cast_zero, one_mul, add_zero]
  field_simp; ring

/-- Action of `reductionStep` on `secondRoot`: `η(f.reductionStep) = k - 1 / η(f)` where
`k = -((⌊√D⌋ + b) / (2 c))`. -/
theorem secondRoot_reductionStep {f : BinaryQuadraticForm ℤ} (hpos : 0 < f.discrim)
    (hD : ¬ IsSquare f.discrim) :
    f.reductionStep.secondRoot =
      -(((Int.sqrt f.discrim + f.b) / (2 * f.c) : ℤ) : ℝ) - 1 / f.secondRoot := by
  set k : ℤ := -((Int.sqrt f.discrim + f.b) / (2 * f.c))
  have hη := secondRoot_ne_zero hpos.le hD
  have hmat := coe_T_zpow_mul_S k
  rw [reductionStep_eq_smul, secondRoot_smul hpos.le hD,
    congrFun (congrFun hmat 0) 0, congrFun (congrFun hmat 0) 1,
    congrFun (congrFun hmat 1) 0, congrFun (congrFun hmat 1) 1]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, k, Int.cast_neg,
    Int.cast_one, Int.cast_zero, one_mul, add_zero]
  field_simp; ring

/-- **Gauss's cycle completeness theorem**: two Gauss reduced forms of nonsquare discriminant `D`
are properly equivalent under `SL(2, ℤ)` if and only if they lie in the same cycle of
`reductionPerm D`. -/
theorem exists_smul_eq_iff_sameCycle_reductionPerm {D : ℤ} [Fact (¬ IsSquare D)]
    {f g : gaussReducedForms D} :
    (∃ γ : SL(2, ℤ), γ • (f : BinaryQuadraticForm ℤ) = g) ↔
      (reductionPerm D).SameCycle f g :=
  ⟨fun ⟨_, hγ⟩ ↦ sameCycle_reductionPerm_of_smul_eq hγ, exists_smul_eq_of_sameCycle⟩

/-! ### Primitive Reduced Forms, Cycle Quotient, and Narrow Picard Bijection -/

/-- The reduction step preserves primitivity. -/
@[scoped simp] theorem isPrimitive_reductionStep_iff (f : BinaryQuadraticForm ℤ) :
    f.reductionStep.IsPrimitive ↔ f.IsPrimitive := by
  rw [reductionStep_eq_smul]
  exact isPrimitive_smul_iff f _

/-- Iterating `primitiveReductionPerm D` `n` times acts via `reductionStep^[n]`. -/
@[simp] theorem coe_primitiveReductionPerm_pow_apply {D : ℤ} [Fact (¬ IsSquare D)] (n : ℕ)
    (f : primitiveGaussReducedForms D) :
    ((primitiveReductionPerm D ^ n) f : BinaryQuadraticForm ℤ) =
      (reductionStep^[n]) (f : BinaryQuadraticForm ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, coe_primitiveReductionPerm_apply, ih,
      Function.iterate_succ_apply']

private theorem coe_reductionPerm_pow_apply {D : ℤ} [Fact (¬ IsSquare D)] (n : ℕ)
    (f : gaussReducedForms D) :
    ((reductionPerm D ^ n) f : BinaryQuadraticForm ℤ) =
      (reductionStep^[n]) (f : BinaryQuadraticForm ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, coe_reductionPerm_apply, ih,
      Function.iterate_succ_apply']

/-- Two primitive Gauss reduced forms lie in the same cycle of `primitiveReductionPerm D` if and
only if an iterate of `reductionStep` sends one to the other. -/
theorem sameCycle_primitiveReductionPerm_iff_exists_iterate {D : ℤ} [Fact (¬ IsSquare D)]
    {f g : primitiveGaussReducedForms D} :
    (primitiveReductionPerm D).SameCycle f g ↔
      ∃ n : ℕ, (reductionStep^[n]) (f : BinaryQuadraticForm ℤ) = g := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    exact ⟨n, (coe_primitiveReductionPerm_pow_apply n f).symm⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, Subtype.ext ?_⟩
    rw [zpow_natCast, coe_primitiveReductionPerm_pow_apply, hn]

/-- Two primitive Gauss reduced forms of nonsquare discriminant `D` are properly equivalent under
`SL(2, ℤ)` if and only if they lie in the same cycle of `primitiveReductionPerm D`. -/
theorem exists_smul_eq_iff_sameCycle_primitiveReductionPerm {D : ℤ} [Fact (¬ IsSquare D)]
    {f g : primitiveGaussReducedForms D} :
    (∃ γ : SL(2, ℤ), γ • (f : BinaryQuadraticForm ℤ) = g) ↔
      (primitiveReductionPerm D).SameCycle f g := by
  let f' : gaussReducedForms D :=
    ⟨f.val, primitiveGaussReducedForms_subset_gaussReducedForms D f.property⟩
  let g' : gaussReducedForms D :=
    ⟨g.val, primitiveGaussReducedForms_subset_gaussReducedForms D g.property⟩
  change (∃ γ : SL(2, ℤ), γ • (f' : BinaryQuadraticForm ℤ) = g') ↔ _
  rw [exists_smul_eq_iff_sameCycle_reductionPerm,
    sameCycle_primitiveReductionPerm_iff_exists_iterate]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    exact ⟨n, by simpa [coe_reductionPerm_pow_apply] using congrArg Subtype.val hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, Subtype.ext <| by simpa [zpow_natCast, coe_reductionPerm_pow_apply] using hn⟩

/-- Cycle equivalence setoid on `primitiveGaussReducedForms D` induced by
`(primitiveReductionPerm D).SameCycle`. -/
noncomputable def primitiveGaussCycleSetoid (D : ℤ) [Fact (¬ IsSquare D)] :
    Setoid (primitiveGaussReducedForms D) where
  r := (primitiveReductionPerm D).SameCycle
  iseqv := ⟨fun _ ↦ Equiv.Perm.SameCycle.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Two primitive Gauss reduced forms are related by `primitiveGaussCycleSetoid D` iff they lie in
the same cycle of `primitiveReductionPerm D`. -/
@[simp] theorem primitiveGaussCycleSetoid_rel {D : ℤ} [Fact (¬ IsSquare D)]
    (f g : primitiveGaussReducedForms D) :
    (primitiveGaussCycleSetoid D).r f g ↔ (primitiveReductionPerm D).SameCycle f g := by
  rfl

/-- Inclusion of `primitiveGaussReducedForms D` into the `SL(2, ℤ)`-subaction `primitiveForms D`. -/
def toPrimitiveForms {D : ℤ} (f : primitiveGaussReducedForms D) : primitiveForms D :=
  ⟨f.val, (mem_primitiveForms D f.val).mpr
    ⟨(mem_primitiveGaussReducedForms.mp f.property).1,
      (mem_primitiveGaussReducedForms.mp f.property).2.2⟩⟩

/-- Coercing `toPrimitiveForms f` back to `BinaryQuadraticForm ℤ` recovers `f`. -/
@[simp] theorem coe_toPrimitiveForms {D : ℤ} (f : primitiveGaussReducedForms D) :
    (toPrimitiveForms f : BinaryQuadraticForm ℤ) = f := by
  rfl

/-- **Bijection between cycles of primitive Gauss reduced forms and proper equivalence classes**:
for positive nonsquare discriminant `D`, the cycle quotient of `primitiveGaussReducedForms D` is
naturally in bijection with `MulAction.orbitRel.Quotient SL(2, ℤ) (primitiveForms D)`. -/
noncomputable def primitiveGaussCycleEquivProperClass (D : ℤ) [Fact (¬ IsSquare D)]
    (hpos : 0 < D) :
    Quotient (primitiveGaussCycleSetoid D) ≃
      MulAction.orbitRel.Quotient SL(2, ℤ) (primitiveForms D) :=
  Equiv.ofBijective
    (Quotient.lift (fun f ↦ Quotient.mk'' (toPrimitiveForms f)) fun f g h ↦ by
      obtain ⟨γ, hγ⟩ := exists_smul_eq_iff_sameCycle_primitiveReductionPerm.mpr h
      exact Quotient.sound ⟨γ⁻¹, Subtype.ext <| by simp [← hγ]⟩)
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun f g h ↦ by
      apply Quotient.sound
      change (primitiveReductionPerm D).SameCycle f g
      rw [← exists_smul_eq_iff_sameCycle_primitiveReductionPerm]
      obtain ⟨γ, hγ⟩ := Quotient.exact h
      have hγ' : γ • (g : BinaryQuadraticForm ℤ) = f := by simpa using congrArg Subtype.val hγ
      exact ⟨γ⁻¹, by rw [← hγ', inv_smul_smul]⟩,
      fun q ↦ Quotient.inductionOn q fun f₀ ↦ by
        obtain ⟨hf₀D, hf₀p⟩ := (mem_primitiveForms D f₀.val).mp f₀.property
        obtain ⟨γ, hγ⟩ := exists_smul_mem_primitiveGaussReducedForms
          (by rw [hf₀D]; exact hpos) (by rw [hf₀D]; exact Fact.out) hf₀p
        rw [hf₀D] at hγ
        exact ⟨Quotient.mk (primitiveGaussCycleSetoid D) ⟨γ • f₀.val, hγ⟩,
          Quotient.sound ⟨γ, Subtype.ext <| by simp⟩⟩⟩

/-- `primitiveGaussCycleEquivProperClass` sends the cycle class of `f` to the `SL(2, ℤ)`-orbit of
`toPrimitiveForms f`. -/
@[simp] theorem primitiveGaussCycleEquivProperClass_mk {D : ℤ} [Fact (¬ IsSquare D)]
    (hpos : 0 < D) (f : primitiveGaussReducedForms D) :
    primitiveGaussCycleEquivProperClass D hpos (Quotient.mk (primitiveGaussCycleSetoid D) f) =
      Quotient.mk'' (toPrimitiveForms f) := by rfl

/-- **Bijection between cycles of primitive Gauss reduced forms and the narrow Picard group**:
for `D > 0` nonsquare with `D ≡ 0, 1 (mod 4)`, cycles of `primitiveReductionPerm D` are in
bijection with `NarrowPic` of the quadratic order of discriminant `D`. -/
noncomputable def primitiveGaussCycleEquivNarrowPic (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (hpos : 0 < D) :
    Quotient (primitiveGaussCycleSetoid D) ≃
      GlobalNumberFields.NarrowPic (QuadraticOrder.numberFieldOrder D hD) :=
  (primitiveGaussCycleEquivProperClass D hpos).trans (properClassEquivNarrowPic D hD hpos)

/-- Definitional evaluation of `primitiveGaussCycleEquivNarrowPic` via `properClassEquivNarrowPic`.
-/
@[simp] theorem primitiveGaussCycleEquivNarrowPic_apply {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (hpos : 0 < D) (q : Quotient (primitiveGaussCycleSetoid D)) :
    primitiveGaussCycleEquivNarrowPic D hD hpos q =
      properClassEquivNarrowPic D hD hpos (primitiveGaussCycleEquivProperClass D hpos q) := by rfl

/-- Given a finite transversal `reps : Finset (primitiveGaussReducedForms D)` of the cycles of
`primitiveReductionPerm D`, the number of proper equivalence classes of primitive forms of
discriminant `D` equals `reps.card`. -/
theorem natCard_properClass_eq_of_finset_reps {D : ℤ} [Fact (¬ IsSquare D)] (hpos : 0 < D)
    (reps : Finset (primitiveGaussReducedForms D))
    (hcov : ∀ f : primitiveGaussReducedForms D, ∃ r ∈ reps,
      (primitiveReductionPerm D).SameCycle r f)
    (hdisj : (reps : Set (primitiveGaussReducedForms D)).Pairwise fun r₁ r₂ ↦
      ¬ (primitiveReductionPerm D).SameCycle r₁ r₂) :
    Nat.card (MulAction.orbitRel.Quotient SL(2, ℤ) (primitiveForms D)) = reps.card := by
  have heq : Quotient (primitiveGaussCycleSetoid D) ≃ reps :=
    (Equiv.ofBijective (fun r : reps ↦ Quotient.mk (primitiveGaussCycleSetoid D) r.val)
      ⟨fun r₁ r₂ h ↦ by
        by_contra hne
        exact hdisj r₁.property r₂.property (Subtype.coe_ne_coe.mpr hne) (Quotient.exact h),
       fun q ↦ Quotient.inductionOn q fun f ↦ by
        obtain ⟨r, hr, hrf⟩ := hcov f; exact ⟨⟨r, hr⟩, Quotient.sound hrf⟩⟩).symm
  rw [← Nat.card_congr (primitiveGaussCycleEquivProperClass D hpos), Nat.card_congr heq,
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Finite-certificate formula for the number of proper classes of primitive forms of positive
nonsquare discriminant `D` from a `Finset` of cycle representatives under `reductionStep`. -/
theorem natCard_properClass_eq_of_cycles {D : ℤ} [Fact (¬ IsSquare D)] (hpos : 0 < D)
    (reps : Finset (BinaryQuadraticForm ℤ))
    (hsub : reps ⊆ primitiveGaussReducedForms D)
    (hcov : ∀ f ∈ primitiveGaussReducedForms D, ∃ r ∈ reps, ∃ n : ℕ, (reductionStep^[n]) r = f)
    (hdisj : (reps : Set (BinaryQuadraticForm ℤ)).Pairwise fun r₁ r₂ ↦
      ∀ n : ℕ, (reductionStep^[n]) r₁ ≠ r₂) :
    Nat.card (MulAction.orbitRel.Quotient SL(2, ℤ) (primitiveForms D)) = reps.card := by
  classical
  let reps' : Finset (primitiveGaussReducedForms D) := reps.attach.map
    ⟨fun r ↦ ⟨r.val, hsub r.property⟩,
      fun r₁ r₂ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  rw [← (by simp [reps'] : reps'.card = reps.card)]
  refine natCard_properClass_eq_of_finset_reps hpos reps' (fun f ↦ ?_) (fun r₁ hr₁ r₂ hr₂ hne ↦ ?_)
  · obtain ⟨r, hr, n, hn⟩ := hcov f.val f.property
    refine ⟨⟨r, hsub hr⟩, ?_, sameCycle_primitiveReductionPerm_iff_exists_iterate.mpr ⟨n, hn⟩⟩
    simp only [reps', mem_map, mem_attach, true_and]; exact ⟨⟨r, hr⟩, rfl⟩
  · simp only [mem_coe, reps', mem_map, mem_attach, true_and] at hr₁ hr₂
    obtain ⟨⟨a₁, ha₁⟩, rfl⟩ := hr₁; obtain ⟨⟨a₂, ha₂⟩, rfl⟩ := hr₂
    rw [sameCycle_primitiveReductionPerm_iff_exists_iterate]
    rintro ⟨n, hn⟩; exact hdisj ha₁ ha₂ (fun h ↦ hne (Subtype.ext h)) n hn

/-- Finite-certificate formula for the narrow class number of the quadratic order of positive
nonsquare discriminant `D ≡ 0, 1 (mod 4)` from a `Finset` of Gauss cycle representatives. -/
theorem natCard_narrowPic_eq_of_cycles {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (hpos : 0 < D) (reps : Finset (BinaryQuadraticForm ℤ))
    (hsub : reps ⊆ primitiveGaussReducedForms D)
    (hcov : ∀ f ∈ primitiveGaussReducedForms D, ∃ r ∈ reps, ∃ n : ℕ, (reductionStep^[n]) r = f)
    (hdisj : (reps : Set (BinaryQuadraticForm ℤ)).Pairwise fun r₁ r₂ ↦
      ∀ n : ℕ, (reductionStep^[n]) r₁ ≠ r₂) :
    Nat.card (GlobalNumberFields.NarrowPic (QuadraticOrder.numberFieldOrder D hD)) = reps.card := by
  rw [← Nat.card_congr (properClassEquivNarrowPic D hD hpos),
    natCard_properClass_eq_of_cycles hpos reps hsub hcov hdisj]

/-- Explicit computable Gauss reduction step at a given discriminant `D`, avoiding repeated
recomputation of `f.discrim`. Agrees with `f.reductionStep` whenever `f.discrim = D`. -/
@[expose] def reductionStepExplicit (D : ℤ) (f : BinaryQuadraticForm ℤ) :
    BinaryQuadraticForm ℤ :=
  ⟨f.c, Int.sqrt D - (Int.sqrt D + f.b) % (2 * f.c),
    f.c * ((Int.sqrt D + f.b) / (2 * f.c)) ^ 2 -
      f.b * ((Int.sqrt D + f.b) / (2 * f.c)) + f.a⟩

/-- Definitional formula for `reductionStepExplicit`. -/
theorem reductionStepExplicit_def (D : ℤ) (f : BinaryQuadraticForm ℤ) :
    reductionStepExplicit D f =
      ⟨f.c, Int.sqrt D - (Int.sqrt D + f.b) % (2 * f.c),
        f.c * ((Int.sqrt D + f.b) / (2 * f.c)) ^ 2 -
          f.b * ((Int.sqrt D + f.b) / (2 * f.c)) + f.a⟩ := rfl

/-- On any form of discriminant `D`, `reductionStepExplicit D f` equals `f.reductionStep`. -/
@[simp] theorem reductionStepExplicit_eq_reductionStep {D : ℤ} {f : BinaryQuadraticForm ℤ}
    (hD : f.discrim = D) : reductionStepExplicit D f = f.reductionStep := by
  ext <;> simp [reductionStepExplicit_def, reductionStep_a, reductionStep_b, reductionStep_c, hD]

private theorem discrim_reductionStep_iterate (f : BinaryQuadraticForm ℤ) (n : ℕ) :
    ((reductionStep^[n]) f).discrim = f.discrim := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', discrim_reductionStep, ih]

/-- Iterating `reductionStepExplicit D` agrees with iterating `reductionStep` on any form of
discriminant `D`. -/
theorem reductionStepExplicit_iterate_eq {D : ℤ} {f : BinaryQuadraticForm ℤ}
    (hD : f.discrim = D) (n : ℕ) :
    (reductionStepExplicit D)^[n] f = (reductionStep^[n]) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      reductionStepExplicit_eq_reductionStep ((discrim_reductionStep_iterate f n).trans hD)]

/-- Computable Boolean test for membership in `primitiveGaussReducedForms D`. -/
@[expose] def isPrimitiveGaussReducedBool (D : ℤ) (f : BinaryQuadraticForm ℤ) : Bool :=
  (f.b ^ 2 - 4 * f.a * f.c == D) && decide (f.a * f.c < 0) && decide (|f.a + f.c| < f.b) &&
    (Int.gcd f.a (Int.gcd f.b f.c) == 1)

/-- Definitional formula for `isPrimitiveGaussReducedBool`. -/
theorem isPrimitiveGaussReducedBool_def (D : ℤ) (f : BinaryQuadraticForm ℤ) :
    isPrimitiveGaussReducedBool D f =
      ((f.b ^ 2 - 4 * f.a * f.c == D) && decide (f.a * f.c < 0) &&
        decide (|f.a + f.c| < f.b) && (Int.gcd f.a (Int.gcd f.b f.c) == 1)) := rfl

/-- `isPrimitiveGaussReducedBool D f` returns `true` iff `f ∈ primitiveGaussReducedForms D`. -/
@[simp] theorem isPrimitiveGaussReducedBool_eq_true_iff {D : ℤ} {f : BinaryQuadraticForm ℤ} :
    isPrimitiveGaussReducedBool D f = true ↔ f ∈ primitiveGaussReducedForms D := by
  simp [isPrimitiveGaussReducedBool_def, mem_primitiveGaussReducedForms, discrim_def, discrim,
    isGaussReduced_iff, isPrimitive_iff, content_def, and_assoc]

/-- Computable `Finset` characterization of `primitiveGaussReducedForms D` over the grid
`(a, b) ∈ [-⌊√D⌋, ⌊√D⌋] × [1, ⌊√D⌋]` with `c = (b² - D) / (4 a)`. -/
theorem primitiveGaussReducedForms_eq_filter_map (D : ℤ) :
    primitiveGaussReducedForms D =
      {f ∈ (Icc (-Int.sqrt D) (Int.sqrt D) ×ˢ Icc 1 (Int.sqrt D)).map
          ⟨fun p : ℤ × ℤ ↦ (⟨p.1, p.2, (p.2 ^ 2 - D) / (4 * p.1)⟩ : BinaryQuadraticForm ℤ),
            fun p₁ p₂ h ↦ Prod.ext (congrArg BinaryQuadraticForm.a h : p₁.1 = p₂.1)
              (congrArg BinaryQuadraticForm.b h : p₁.2 = p₂.2)⟩ |
        isPrimitiveGaussReducedBool D f} := by
  ext f; simp only [mem_filter, isPrimitiveGaussReducedBool_eq_true_iff]
  refine ⟨fun hf ↦ ⟨?_, hf⟩, fun h ↦ h.2⟩
  obtain ⟨hd, hred, -⟩ := mem_primitiveGaussReducedForms.mp hf; subst hd
  have hb := hred.b_pos
  have hsq := hred.sq_abs_add_abs_lt
  have hb' := (isGaussReduced_iff_sq_lt.mp hred).2.1
  have hD₀ := hred.discrim_pos.le
  have ha_le : |f.a| ≤ Int.sqrt f.discrim := (Int.abs_le_sqrt hD₀).mpr
    (by have := sq_abs f.a; have := abs_nonneg f.a; have := abs_nonneg f.c; nlinarith)
  have hb_le : f.b ≤ Int.sqrt f.discrim :=
    (le_abs_self _).trans ((Int.abs_le_sqrt hD₀).mpr (by nlinarith))
  have ha0 : 4 * f.a ≠ 0 :=
    mul_ne_zero (by norm_num) (left_ne_zero_of_mul (isGaussReduced_iff.mp hred).1.ne)
  have hc_eq : (f.b ^ 2 - f.discrim) / (4 * f.a) = f.c := by
    rw [show f.b ^ 2 - f.discrim = 4 * f.a * f.c by rw [discrim_def, discrim]; ring,
      Int.mul_ediv_cancel_left _ ha0]
  rw [mem_map]
  exact ⟨(f.a, f.b), mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp ha_le), mem_Icc.mpr ⟨hb, hb_le⟩⟩,
    BinaryQuadraticForm.ext rfl rfl hc_eq⟩

/-! ### Concrete Cycle Computations at Discriminants 5 and 12 -/

private theorem not_isSquare_five : ¬ IsSquare (5 : ℤ) := by
  rintro ⟨n, hn⟩
  have : -2 ≤ n ∧ n ≤ 2 := ⟨by by_contra h; nlinarith, by by_contra h; nlinarith⟩
  rcases this with ⟨hlo, hhi⟩; interval_cases n <;> omega

private theorem not_isSquare_twelve : ¬ IsSquare (12 : ℤ) := by
  rintro ⟨n, hn⟩
  have : -3 ≤ n ∧ n ≤ 3 := ⟨by by_contra h; nlinarith, by by_contra h; nlinarith⟩
  rcases this with ⟨hlo, hhi⟩; interval_cases n <;> omega

local instance instFactNotIsSquareFive : Fact (¬ IsSquare (5 : ℤ)) := ⟨not_isSquare_five⟩

local instance instFactNotIsSquareTwelve : Fact (¬ IsSquare (12 : ℤ)) := ⟨not_isSquare_twelve⟩

private theorem iterate_mem_of_closed {C : Set (BinaryQuadraticForm ℤ)}
    (hC : ∀ f ∈ C, f.reductionStep ∈ C) {f : BinaryQuadraticForm ℤ} (hf : f ∈ C) (n : ℕ) :
    (reductionStep^[n]) f ∈ C := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact hC _ ih

/-- The primitive Gauss reduced forms of discriminant `5` are `(1, 1, -1)` and `(-1, 1, 1)`. -/
theorem primitiveGaussReducedForms_five :
    primitiveGaussReducedForms 5 = {⟨1, 1, -1⟩, ⟨-1, 1, 1⟩} := by
  have hs : Int.sqrt 5 = 2 :=
    congrArg Nat.cast (Nat.eq_sqrt.mpr (by norm_num) : 2 = Nat.sqrt 5).symm
  ext f; rw [mem_insert, mem_singleton]; constructor
  · intro hf
    obtain ⟨hd, hred, -⟩ := mem_primitiveGaussReducedForms.mp hf
    obtain ⟨hb₁, hb₂, hb₃⟩ := (isGaussReduced_iff_le_sqrt (hd ▸ not_isSquare_five)).mp hred
    have hb_pos := hred.b_pos
    rw [hd, hs] at hb₁ hb₂ hb₃; rw [discrim_def, discrim] at hd
    have hb_eq : f.b = 1 := by
      interval_cases f.b
      · rfl
      · exfalso; have : 4 * (f.a * f.c) = -1 := by linarith
        omega
    rw [hb_eq] at hd hb₂ hb₃
    have hac : f.a * f.c = -1 := by linarith
    obtain ⟨a, b, c⟩ := f; dsimp only at hb_eq hac hb₃; subst hb_eq
    have hlo : -2 ≤ a := by linarith [le_abs_self (-a), abs_neg a]
    have hhi : a ≤ 2 := by linarith [le_abs_self a]
    interval_cases a
    · exfalso; omega
    · right; exact BinaryQuadraticForm.ext rfl rfl (show c = 1 by omega)
    · exfalso; omega
    · left; exact BinaryQuadraticForm.ext rfl rfl (show c = -1 by omega)
    · exfalso; omega
  · rintro (rfl | rfl) <;> exact isPrimitiveGaussReducedBool_eq_true_iff.mp (by decide)

/-- The quadratic order of discriminant `5` has narrow class number `1` (a single primitive Gauss
cycle of length `2`). -/
theorem natCard_narrowPic_five :
    Nat.card (GlobalNumberFields.NarrowPic (QuadraticOrder.numberFieldOrder 5 (Or.inr rfl))) =
      1 := by
  have hs : Nat.sqrt 5 = 2 := (Nat.eq_sqrt.mpr (by norm_num)).symm
  have hstep : (⟨1, 1, -1⟩ : BinaryQuadraticForm ℤ).reductionStep = ⟨-1, 1, 1⟩ := by
    ext <;> simp [discrim_def, discrim, hs]
  refine (natCard_narrowPic_eq_of_cycles (Or.inr rfl) (by norm_num) {⟨1, 1, -1⟩} ?_ ?_ ?_).trans
    (card_singleton _)
  · rw [singleton_subset_iff, primitiveGaussReducedForms_five]; simp
  · intro f hf; rw [primitiveGaussReducedForms_five, mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact ⟨⟨1, 1, -1⟩, mem_singleton_self _, 0, rfl⟩
    · exact ⟨⟨1, 1, -1⟩, mem_singleton_self _, 1, hstep⟩
  · simp

/-- The primitive Gauss reduced forms of discriminant `12` are `(1, 2, -2)`, `(-2, 2, 1)`,
`(-1, 2, 2)`, and `(2, 2, -1)`. -/
theorem primitiveGaussReducedForms_twelve :
    primitiveGaussReducedForms 12 = {⟨1, 2, -2⟩, ⟨-2, 2, 1⟩, ⟨-1, 2, 2⟩, ⟨2, 2, -1⟩} := by
  have hs : Int.sqrt 12 = 3 :=
    congrArg Nat.cast (Nat.eq_sqrt.mpr (by norm_num) : 3 = Nat.sqrt 12).symm
  ext f; simp only [mem_insert, mem_singleton]; constructor
  · intro hf
    obtain ⟨hd, hred, -⟩ := mem_primitiveGaussReducedForms.mp hf
    obtain ⟨hb₁, hb₂, hb₃⟩ := (isGaussReduced_iff_le_sqrt (hd ▸ not_isSquare_twelve)).mp hred
    have hb_pos := hred.b_pos
    rw [hd, hs] at hb₁ hb₂ hb₃; rw [discrim_def, discrim] at hd
    have hb_eq : f.b = 2 := by
      interval_cases f.b
      · exfalso; have : 4 * (f.a * f.c) = -11 := by linarith
        omega
      · rfl
      · exfalso; have : 4 * (f.a * f.c) = -3 := by linarith
        omega
    rw [hb_eq] at hd hb₂ hb₃
    have hac : f.a * f.c = -2 := by linarith
    obtain ⟨a, b, c⟩ := f; dsimp only at hb_eq hac hb₃; subst hb_eq
    have hlo : -2 ≤ a := by linarith [le_abs_self (-a), abs_neg a]
    have hhi : a ≤ 2 := by linarith [le_abs_self a]
    interval_cases a
    · right; left; exact BinaryQuadraticForm.ext rfl rfl (show c = 1 by omega)
    · right; right; left; exact BinaryQuadraticForm.ext rfl rfl (show c = 2 by omega)
    · exfalso; omega
    · left; exact BinaryQuadraticForm.ext rfl rfl (show c = -2 by omega)
    · right; right; right; exact BinaryQuadraticForm.ext rfl rfl (show c = -1 by omega)
  · rintro (rfl | rfl | rfl | rfl) <;>
      exact isPrimitiveGaussReducedBool_eq_true_iff.mp (by decide)

/-- The quadratic order of discriminant `12` has narrow class number `2` (two primitive Gauss
cycles of length `2`). -/
theorem natCard_narrowPic_twelve :
    Nat.card (GlobalNumberFields.NarrowPic (QuadraticOrder.numberFieldOrder 12 (Or.inl rfl))) =
      2 := by
  have hs : Nat.sqrt 12 = 3 := (Nat.eq_sqrt.mpr (by norm_num)).symm
  have hstep₁ : (⟨1, 2, -2⟩ : BinaryQuadraticForm ℤ).reductionStep = ⟨-2, 2, 1⟩ := by
    ext <;> simp [discrim_def, discrim, hs]
  have hstep₂ : (⟨-2, 2, 1⟩ : BinaryQuadraticForm ℤ).reductionStep = ⟨1, 2, -2⟩ := by
    ext <;> simp [discrim_def, discrim, hs]
  have hstep₃ : (⟨-1, 2, 2⟩ : BinaryQuadraticForm ℤ).reductionStep = ⟨2, 2, -1⟩ := by
    ext <;> simp [discrim_def, discrim, hs]
  have hstep₄ : (⟨2, 2, -1⟩ : BinaryQuadraticForm ℤ).reductionStep = ⟨-1, 2, 2⟩ := by
    ext <;> simp [discrim_def, discrim, hs]
  have hC₁ : ∀ f ∈ ({⟨1, 2, -2⟩, ⟨-2, 2, 1⟩} : Set (BinaryQuadraticForm ℤ)),
      f.reductionStep ∈ ({⟨1, 2, -2⟩, ⟨-2, 2, 1⟩} : Set (BinaryQuadraticForm ℤ)) := by
    rintro f (rfl | rfl); exacts [Or.inr hstep₁, Or.inl hstep₂]
  have hC₂ : ∀ f ∈ ({⟨-1, 2, 2⟩, ⟨2, 2, -1⟩} : Set (BinaryQuadraticForm ℤ)),
      f.reductionStep ∈ ({⟨-1, 2, 2⟩, ⟨2, 2, -1⟩} : Set (BinaryQuadraticForm ℤ)) := by
    rintro f (rfl | rfl); exacts [Or.inr hstep₃, Or.inl hstep₄]
  refine (natCard_narrowPic_eq_of_cycles (Or.inl rfl) (by norm_num)
    {⟨1, 2, -2⟩, ⟨-1, 2, 2⟩} ?_ ?_ ?_).trans
      (card_pair fun h ↦ by have := congrArg BinaryQuadraticForm.a h; norm_num at this)
  · intro f hf; rw [primitiveGaussReducedForms_twelve]
    simp only [mem_insert, mem_singleton] at hf ⊢
    rcases hf with rfl | rfl; exacts [Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))]
  · intro f hf; rw [primitiveGaussReducedForms_twelve] at hf
    simp only [mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨⟨1, 2, -2⟩, by simp, 0, rfl⟩
    · exact ⟨⟨1, 2, -2⟩, by simp, 1, hstep₁⟩
    · exact ⟨⟨-1, 2, 2⟩, by simp, 0, rfl⟩
    · exact ⟨⟨-1, 2, 2⟩, by simp, 1, hstep₃⟩
  · intro r₁ hr₁ r₂ hr₂ hne n heq
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hr₁ hr₂
    rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
    · exact hne rfl
    · have hmem := heq ▸ iterate_mem_of_closed hC₁ (Or.inl rfl) n
      rcases hmem with h | h <;> exact absurd (congrArg BinaryQuadraticForm.a h) (by norm_num)
    · have hmem := heq ▸ iterate_mem_of_closed hC₂ (Or.inl rfl) n
      rcases hmem with h | h <;> exact absurd (congrArg BinaryQuadraticForm.a h) (by norm_num)
    · exact hne rfl

end TauCeti.BinaryQuadraticForm
