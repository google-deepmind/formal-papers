module

public import PaperLib.Analysis.FockSpace.ExponentialType
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Weighted Exponential-Type Spaces, Infinite-Order Differential Operators, and Superoscillations

Develops the weighted supremum-norm Banach spaces $A_{1,B}$, inductive-limit convergence and
continuous linear operators on $A_1 = \bigcup_{B > 0} A_{1,B}$, the quantitative Cauchy equivalence
between $A_{1,B}$ and $E_r^{(1)}$, Taylor-coefficient and power-series characterizations of $A_1$,
infinite-order differential operators $g(-i \mathcal{D}_w)$, and convergence of the canonical
superoscillating sequence $F_n(w, a)$ to $e^{i a w}$ in $A_1$.

## Main declarations

* `Complex.expTypeNorm`, `Complex.HasExpTypeBound`, `Complex.ExpTypeSpace`,
  `Complex.ExpTypeSpace.instCompleteSpace`, `Complex.ExpTypeSpace.instNontrivial`,
  `Complex.not_hasExpTypeBound_exp_sq`: weighted norm $\|f\|_B = \sup_{w \in \mathbb{C}}
  |f(w)| e^{-B|w|}$, $A_{1,B}$ Banach space structure, and positive/negative witnesses.
* `Complex.TendstoInExpType`, `Complex.IsContinuousOnExpType`,
  `Complex.TendstoInExpType.tendsto_eval`, `Complex.IsContinuousOnExpType.tendstoInExpType`:
  sequential convergence and continuous linear operators on $A_1$.
* `Complex.hasFiniteDerivTypeNorm1_of_hasExpTypeBound`, `Complex.derivTypeNorm1_le_expTypeNorm`,
  `Complex.norm_iteratedDeriv_zero_le_expTypeNorm`,
  `Complex.hasExpTypeBound_of_hasFiniteDerivTypeNorm1`, `Complex.expTypeNorm_le_derivTypeNorm1`,
  `Complex.isExponentialType1_iff_exists_taylorCoeff_bound`,
  `Complex.isExponentialType1_iff_exists_taylorCoeff_gamma_bound`,
  `Complex.isExponentialType1_iff_exists_powerSeries_bound`: Cauchy equivalence and Taylor
  characterizations of $A_1$.
* `Complex.entireTaylorMajorant`, `Complex.infOrderDiffOp`, `Complex.summable_entireTaylorMajorant`,
  `Complex.summable_infOrderDiffOp`, `Complex.iteratedDeriv_infOrderDiffOp`,
  `Complex.hasFiniteDerivTypeNorm1_infOrderDiffOp`, `Complex.derivTypeNorm1_infOrderDiffOp_le`,
  `Complex.hasFiniteDerivTypeNorm1_iterate_infOrderDiffOp`,
  `Complex.derivTypeNorm1_iterate_infOrderDiffOp_le`,
  `Complex.isContinuousOnExpType_infOrderDiffOp`, `Complex.infOrderDiffOp_exp_mul`,
  `Complex.iterate_infOrderDiffOp_exp_mul`: $g(-i\mathcal{D}_w)$ continuity and eigenfunctions.
* `Complex.superoscCoeff`, `Complex.superoscFn`, `Complex.superoscFn_eq_pow`,
  `Complex.norm_superoscFn_le`, `Complex.tendstoInExpType_superoscFn`: canonical superoscillating
  sequence, trigonometric closed form, uniform bound, and convergence in $A_1$.

## References

* Fabrizio Colombo, Elodie Pozzi, Irene Sabadini, Brett D. Wick, *Aharonov-Bohm effect and
  superoscillations*, arXiv:2404.17828 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Complex

/-! ### Weighted Supremum-Norm Spaces $A_{1,B}$ -/

section WeightedSpace

/-- The weighted exponential-type supremum seminorm
$\|f\|_B = \sup_{w \in \mathbb{C}} |f(w)| e^{-B |w|}$ on functions `ℂ → ℂ`. -/
noncomputable def expTypeNorm (B : ℝ) (f : ℂ → ℂ) : ℝ := ⨆ w : ℂ, ‖f w‖ * Real.exp (-B * ‖w‖)

/-- Definitional unfolding of `Complex.expTypeNorm`. -/
theorem expTypeNorm_def (B : ℝ) (f : ℂ → ℂ) :
    expTypeNorm B f = ⨆ w : ℂ, ‖f w‖ * Real.exp (-B * ‖w‖) := by rw [expTypeNorm]

/-- Predicate asserting that `f : ℂ → ℂ` is entire and has finite weighted supremum norm
`expTypeNorm B f`, defining membership in the Banach space $A_{1,B}$. -/
def HasExpTypeBound (B : ℝ) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ BddAbove (Set.range fun w : ℂ ↦ ‖f w‖ * Real.exp (-B * ‖w‖))

/-- Definitional unfolding of `Complex.HasExpTypeBound`. -/
theorem hasExpTypeBound_def (B : ℝ) (f : ℂ → ℂ) :
    HasExpTypeBound B f ↔
      Differentiable ℂ f ∧ BddAbove (Set.range fun w : ℂ ↦ ‖f w‖ * Real.exp (-B * ‖w‖)) := by
  rw [HasExpTypeBound]

/-- Every function satisfying `HasExpTypeBound B f` is entire. -/
theorem HasExpTypeBound.differentiable {B : ℝ} {f : ℂ → ℂ} (hf : HasExpTypeBound B f) :
    Differentiable ℂ f := hf.1

/-- Nonnegativity of `expTypeNorm B f` for all `B : ℝ` and `f : ℂ → ℂ`. -/
theorem expTypeNorm_nonneg (B : ℝ) (f : ℂ → ℂ) : 0 ≤ expTypeNorm B f := by
  rw [expTypeNorm_def]
  exact Real.iSup_nonneg fun w ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

/-- Weighted pointwise upper bound from `expTypeNorm B f`. -/
theorem norm_mul_exp_le_expTypeNorm {B : ℝ} {f : ℂ → ℂ} (hf : HasExpTypeBound B f) (w : ℂ) :
    ‖f w‖ * Real.exp (-B * ‖w‖) ≤ expTypeNorm B f := by rw [expTypeNorm_def]; exact le_ciSup hf.2 w

/-- Pointwise exponential growth bound from `expTypeNorm B f`:
`‖f w‖ ≤ expTypeNorm B f * Real.exp (B * ‖w‖)`. -/
theorem norm_le_expTypeNorm_mul_exp {B : ℝ} {f : ℂ → ℂ} (hf : HasExpTypeBound B f) (w : ℂ) :
    ‖f w‖ ≤ expTypeNorm B f * Real.exp (B * ‖w‖) := by
  have h := mul_le_mul_of_nonneg_right
    (norm_mul_exp_le_expTypeNorm hf w) (Real.exp_pos (B * ‖w‖)).le
  rwa [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one] at h

/-- Upper-bound introduction rule for `expTypeNorm B f`. -/
theorem expTypeNorm_le_of_forall {B M : ℝ} {f : ℂ → ℂ}
    (h : ∀ w : ℂ, ‖f w‖ * Real.exp (-B * ‖w‖) ≤ M) : expTypeNorm B f ≤ M :=
  (expTypeNorm_def B f).symm ▸ ciSup_le h

@[simp, grind =]
theorem expTypeNorm_zero (B : ℝ) : expTypeNorm B (0 : ℂ → ℂ) = 0 := by rw [expTypeNorm_def]; simp

/-- Homogeneity of `expTypeNorm B`: `expTypeNorm B (c • f) = ‖c‖ * expTypeNorm B f`. -/
theorem expTypeNorm_smul (B : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    expTypeNorm B (c • f) = ‖c‖ * expTypeNorm B f := by
  rw [expTypeNorm_def, expTypeNorm_def, Real.mul_iSup_of_nonneg (norm_nonneg c)]
  exact iSup_congr fun w ↦ by simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]

@[simp]
theorem expTypeNorm_neg (B : ℝ) (f : ℂ → ℂ) : expTypeNorm B (-f) = expTypeNorm B f := by
  rw [expTypeNorm_def, expTypeNorm_def]; simp

private lemma norm_add_mul_exp_le {B : ℝ} {f g : ℂ → ℂ} (hf : HasExpTypeBound B f)
    (hg : HasExpTypeBound B g) (w : ℂ) :
    ‖(f + g) w‖ * Real.exp (-B * ‖w‖) ≤ expTypeNorm B f + expTypeNorm B g :=
  calc ‖(f + g) w‖ * Real.exp (-B * ‖w‖)
      ≤ (‖f w‖ + ‖g w‖) * Real.exp (-B * ‖w‖) :=
        mul_le_mul_of_nonneg_right (norm_add_le (f w) (g w)) (Real.exp_pos _).le
    _ = ‖f w‖ * Real.exp (-B * ‖w‖) + ‖g w‖ * Real.exp (-B * ‖w‖) := add_mul _ _ _
    _ ≤ expTypeNorm B f + expTypeNorm B g :=
        add_le_add (norm_mul_exp_le_expTypeNorm hf w) (norm_mul_exp_le_expTypeNorm hg w)

private lemma norm_mul_mul_exp_le {B₁ B₂ : ℝ} {f g : ℂ → ℂ} (hf : HasExpTypeBound B₁ f)
    (hg : HasExpTypeBound B₂ g) (w : ℂ) :
    ‖(f * g) w‖ * Real.exp (-(B₁ + B₂) * ‖w‖) ≤ expTypeNorm B₁ f * expTypeNorm B₂ g := by
  rw [show ‖(f * g) w‖ * Real.exp (-(B₁ + B₂) * ‖w‖) =
      (‖f w‖ * Real.exp (-B₁ * ‖w‖)) * (‖g w‖ * Real.exp (-B₂ * ‖w‖)) by
    rw [Pi.mul_apply, norm_mul, show -(B₁ + B₂) * ‖w‖ = -B₁ * ‖w‖ + -B₂ * ‖w‖ by ring,
      Real.exp_add]; ring]
  exact mul_le_mul (norm_mul_exp_le_expTypeNorm hf w) (norm_mul_exp_le_expTypeNorm hg w)
    (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (expTypeNorm_nonneg B₁ f)

/-- Triangle inequality for `expTypeNorm B` on $A_{1,B}$. -/
theorem expTypeNorm_add_le {B : ℝ} {f g : ℂ → ℂ} (hf : HasExpTypeBound B f)
    (hg : HasExpTypeBound B g) : expTypeNorm B (f + g) ≤ expTypeNorm B f + expTypeNorm B g :=
  expTypeNorm_le_of_forall (norm_add_mul_exp_le hf hg)

/-- Antitonicity of `expTypeNorm` in the weight parameter `B`: for `B₁ ≤ B₂` and `f ∈ A_{1,B₁}`,
`expTypeNorm B₂ f ≤ expTypeNorm B₁ f`. -/
theorem expTypeNorm_anti {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) {f : ℂ → ℂ} (hf : HasExpTypeBound B₁ f) :
    expTypeNorm B₂ f ≤ expTypeNorm B₁ f :=
  expTypeNorm_le_of_forall fun w ↦ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hB) (norm_nonneg w))) (norm_nonneg _)).trans
    (norm_mul_exp_le_expTypeNorm hf w)

/-- Positive definiteness of `expTypeNorm B` on $A_{1,B}$: if `expTypeNorm B f = 0`,
then `f = 0`. -/
theorem eq_zero_of_expTypeNorm_eq_zero {B : ℝ} {f : ℂ → ℂ} (hf : HasExpTypeBound B f)
    (h0 : expTypeNorm B f = 0) : f = 0 :=
  funext fun w ↦ norm_le_zero_iff.mp
    (by simpa only [h0, zero_mul] using norm_le_expTypeNorm_mul_exp hf w)

/-- Existential growth characterization of `HasExpTypeBound B f`. -/
theorem hasExpTypeBound_iff_exists (B : ℝ) (f : ℂ → ℂ) :
    HasExpTypeBound B f ↔
      Differentiable ℂ f ∧ ∃ C : ℝ, ∀ w : ℂ, ‖f w‖ ≤ C * Real.exp (B * ‖w‖) := by
  refine ⟨fun hf ↦ ⟨hf.1, expTypeNorm B f, norm_le_expTypeNorm_mul_exp hf⟩, fun ⟨hd, C, hC⟩ ↦ ?_⟩
  refine ⟨hd, ⟨C, ?_⟩⟩; rintro _ ⟨w, rfl⟩; dsimp only
  calc ‖f w‖ * Real.exp (-B * ‖w‖) ≤ C * Real.exp (B * ‖w‖) * Real.exp (-B * ‖w‖) :=
        mul_le_mul_of_nonneg_right (hC w) (Real.exp_pos _).le
    _ = C := by rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]

/-- Positive-constant existential growth characterization of `HasExpTypeBound B f`. -/
theorem hasExpTypeBound_iff_exists_pos (B : ℝ) (f : ℂ → ℂ) :
    HasExpTypeBound B f ↔
      Differentiable ℂ f ∧ ∃ C > 0, ∀ w : ℂ, ‖f w‖ ≤ C * Real.exp (B * ‖w‖) := by
  rw [hasExpTypeBound_iff_exists]; exact and_congr_right fun _ ↦
    ⟨fun ⟨C, hC⟩ ↦ ⟨max C 1, by positivity, fun w ↦ (hC w).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_pos _).le)⟩, fun ⟨C, _, hC⟩ ↦ ⟨C, hC⟩⟩

/-- Characterization of the one-variable exponential-type space $A_1 = \bigcup_{B > 0} A_{1,B}$. -/
theorem isExponentialType1_iff_exists_hasExpTypeBound (f : ℂ → ℂ) :
    IsExponentialType1 f ↔ ∃ B > 0, HasExpTypeBound B f := by
  rw [isExponentialType1_def]; exact ⟨fun ⟨hd, C, hC, B, hB, hb⟩ ↦
      ⟨B, hB, (hasExpTypeBound_iff_exists_pos B f).mpr ⟨hd, C, hC, hb⟩⟩,
    fun ⟨B, hB, hf⟩ ↦ let ⟨hd, C, hC, hb⟩ := (hasExpTypeBound_iff_exists_pos B f).mp hf
      ⟨hd, C, hC, B, hB, hb⟩⟩

/-- Any function in $A_{1,B}$ with $B > 0$ belongs to $A_1$. -/
theorem HasExpTypeBound.isExponentialType1 {B : ℝ} (hB : 0 < B) {f : ℂ → ℂ}
    (hf : HasExpTypeBound B f) : IsExponentialType1 f :=
  (isExponentialType1_iff_exists_hasExpTypeBound f).mpr ⟨B, hB, hf⟩

/-- Monotonicity of `HasExpTypeBound` in the weight parameter `B`. -/
theorem HasExpTypeBound.mono {B₁ B₂ : ℝ} {f : ℂ → ℂ} (hf : HasExpTypeBound B₁ f) (hB : B₁ ≤ B₂) :
    HasExpTypeBound B₂ f := by
  refine ⟨hf.1, ⟨expTypeNorm B₁ f, ?_⟩⟩; rintro _ ⟨w, rfl⟩; dsimp only
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hB) (norm_nonneg w))) (norm_nonneg _)).trans
    (norm_mul_exp_le_expTypeNorm hf w)

/-- The zero function belongs to $A_{1,B}$ for every `B : ℝ`. -/
theorem HasExpTypeBound.zero (B : ℝ) : HasExpTypeBound B (0 : ℂ → ℂ) :=
  ⟨differentiable_const 0, ⟨0, by rintro _ ⟨w, rfl⟩; simp⟩⟩

/-- Closure of $A_{1,B}$ under addition. -/
theorem HasExpTypeBound.add {B : ℝ} {f g : ℂ → ℂ} (hf : HasExpTypeBound B f)
    (hg : HasExpTypeBound B g) : HasExpTypeBound B (f + g) :=
  ⟨hf.1.add hg.1, ⟨expTypeNorm B f + expTypeNorm B g,
    by rintro _ ⟨w, rfl⟩; exact norm_add_mul_exp_le hf hg w⟩⟩

/-- Closure of $A_{1,B}$ under scalar multiplication. -/
theorem HasExpTypeBound.smul {B : ℝ} {f : ℂ → ℂ} (hf : HasExpTypeBound B f) (c : ℂ) :
    HasExpTypeBound B (c • f) :=
  ⟨hf.1.const_smul c, ⟨‖c‖ * expTypeNorm B f, by
    rintro _ ⟨w, rfl⟩; simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_mul_exp_le_expTypeNorm hf w) (norm_nonneg c)⟩⟩

/-- Closure of $A_{1,B}$ under negation. -/
theorem HasExpTypeBound.neg {B : ℝ} {f : ℂ → ℂ} (hf : HasExpTypeBound B f) :
    HasExpTypeBound B (-f) := by simpa using hf.smul (-1 : ℂ)

/-- Closure of $A_{1,B}$ under subtraction. -/
theorem HasExpTypeBound.sub {B : ℝ} {f g : ℂ → ℂ} (hf : HasExpTypeBound B f)
    (hg : HasExpTypeBound B g) : HasExpTypeBound B (f - g) :=
  (sub_eq_add_neg f g).symm ▸ hf.add hg.neg

/-- Closure under pointwise multiplication: if `f ∈ A_{1,B₁}` and `g ∈ A_{1,B₂}`, then
`f * g ∈ A_{1, B₁ + B₂}`. -/
theorem HasExpTypeBound.mul {B₁ B₂ : ℝ} {f g : ℂ → ℂ} (hf : HasExpTypeBound B₁ f)
    (hg : HasExpTypeBound B₂ g) : HasExpTypeBound (B₁ + B₂) (f * g) :=
  ⟨hf.1.mul hg.1, ⟨expTypeNorm B₁ f * expTypeNorm B₂ g,
    fun _ ⟨w, hw⟩ ↦ hw ▸ norm_mul_mul_exp_le hf hg w⟩⟩

/-- Submultiplicativity of the weighted exponential-type norms:
`expTypeNorm (B₁ + B₂) (f * g) ≤ expTypeNorm B₁ f * expTypeNorm B₂ g`. -/
theorem expTypeNorm_mul_le {B₁ B₂ : ℝ} {f g : ℂ → ℂ} (hf : HasExpTypeBound B₁ f)
    (hg : HasExpTypeBound B₂ g) :
    expTypeNorm (B₁ + B₂) (f * g) ≤ expTypeNorm B₁ f * expTypeNorm B₂ g :=
  expTypeNorm_le_of_forall (norm_mul_mul_exp_le hf hg)

/-- Every exponential function `w ↦ Complex.exp (a * w)` belongs to $A_{1,B}$ whenever `‖a‖ ≤ B`. -/
theorem hasExpTypeBound_exp_mul {B : ℝ} {a : ℂ} (ha : ‖a‖ ≤ B) :
    HasExpTypeBound B (fun w : ℂ ↦ Complex.exp (a * w)) :=
  (hasExpTypeBound_iff_exists B _).mpr
    ⟨((differentiable_const a).mul differentiable_id).cexp, 1, fun w ↦ by
      rw [one_mul, Complex.norm_exp, Real.exp_le_exp]
      exact (Complex.re_le_norm (a * w)).trans
        (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right ha (norm_nonneg w))⟩

/-- The bundled complex Banach space $A_{1,B}$ of entire functions `f : ℂ → ℂ` with finite weighted
supremum norm `expTypeNorm B f`. -/
@[expose] def ExpTypeSpace (B : ℝ) : Type := {f : ℂ → ℂ // HasExpTypeBound B f}

namespace ExpTypeSpace

/-- Definitional unfolding of `Complex.ExpTypeSpace`. -/
theorem expTypeSpace_def (B : ℝ) : ExpTypeSpace B = {f : ℂ → ℂ // HasExpTypeBound B f} := rfl

/-- `FunLike` instance coercing elements of `ExpTypeSpace B` to functions `ℂ → ℂ`. -/
instance instFunLike (B : ℝ) : FunLike (ExpTypeSpace B) ℂ ℂ where
  coe f := f.val
  coe_injective _ _ h := Subtype.ext h

/-- Extensionality for `ExpTypeSpace B` by pointwise equality. -/
@[ext]
theorem ext {B : ℝ} {f g : ExpTypeSpace B} (h : ∀ w : ℂ, f w = g w) : f = g := DFunLike.ext f g h

@[simp] theorem coe_mk {B : ℝ} (f : ℂ → ℂ) (hf : HasExpTypeBound B f) :
    ((⟨f, hf⟩ : ExpTypeSpace B) : ℂ → ℂ) = f := rfl

/-- Every element of `ExpTypeSpace B` is entire. -/
theorem differentiable {B : ℝ} (f : ExpTypeSpace B) : Differentiable ℂ (f : ℂ → ℂ) := f.property.1

/-- Every element of `ExpTypeSpace B` satisfies `HasExpTypeBound B`. -/
theorem hasExpTypeBound {B : ℝ} (f : ExpTypeSpace B) : HasExpTypeBound B (f : ℂ → ℂ) := f.property

instance instZero (B : ℝ) : Zero (ExpTypeSpace B) := ⟨⟨0, HasExpTypeBound.zero B⟩⟩

instance instAdd (B : ℝ) : Add (ExpTypeSpace B) :=
  ⟨fun f g ↦ ⟨⇑f + ⇑g, f.hasExpTypeBound.add g.hasExpTypeBound⟩⟩

instance instNeg (B : ℝ) : Neg (ExpTypeSpace B) := ⟨fun f ↦ ⟨-⇑f, f.hasExpTypeBound.neg⟩⟩

instance instSub (B : ℝ) : Sub (ExpTypeSpace B) :=
  ⟨fun f g ↦ ⟨⇑f - ⇑g, f.hasExpTypeBound.sub g.hasExpTypeBound⟩⟩

instance instSMul (B : ℝ) : SMul ℂ (ExpTypeSpace B) :=
  ⟨fun c f ↦ ⟨c • ⇑f, f.hasExpTypeBound.smul c⟩⟩

instance instNSMul (B : ℝ) : SMul ℕ (ExpTypeSpace B) := ⟨fun n f ↦ (n : ℂ) • f⟩

instance instZSMul (B : ℝ) : SMul ℤ (ExpTypeSpace B) := ⟨fun n f ↦ (n : ℂ) • f⟩

@[simp] theorem coe_zero (B : ℝ) : ⇑(0 : ExpTypeSpace B) = (0 : ℂ → ℂ) := rfl

@[simp] theorem coe_add {B : ℝ} (f g : ExpTypeSpace B) : ⇑(f + g) = ⇑f + ⇑g := rfl

@[simp] theorem coe_neg {B : ℝ} (f : ExpTypeSpace B) : ⇑(-f) = -⇑f := rfl

@[simp] theorem coe_sub {B : ℝ} (f g : ExpTypeSpace B) : ⇑(f - g) = ⇑f - ⇑g := rfl

@[simp] theorem coe_smul {B : ℝ} (c : ℂ) (f : ExpTypeSpace B) : ⇑(c • f) = c • ⇑f := rfl

/-- Additive commutative group structure on `ExpTypeSpace B`. -/
instance instAddCommGroup (B : ℝ) : AddCommGroup (ExpTypeSpace B) :=
  Function.Injective.addCommGroup DFunLike.coe DFunLike.coe_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun f n ↦ funext fun w ↦ by change (n : ℂ) * f w = n • f w; rw [nsmul_eq_mul])
    (fun f n ↦ funext fun w ↦ by change (n : ℂ) * f w = n • f w; rw [zsmul_eq_mul])

/-- `NormedAddCommGroup` structure on `ExpTypeSpace B` induced by `expTypeNorm B`. -/
noncomputable instance instNormedAddCommGroup (B : ℝ) : NormedAddCommGroup (ExpTypeSpace B) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun f ↦ expTypeNorm B f, map_zero' := expTypeNorm_zero B
      add_le' := fun f g ↦ expTypeNorm_add_le f.hasExpTypeBound g.hasExpTypeBound
      neg' := fun f ↦ expTypeNorm_neg B f
      eq_zero_of_map_eq_zero' := fun f h0 ↦
        DFunLike.coe_injective (eq_zero_of_expTypeNorm_eq_zero f.hasExpTypeBound h0) }

@[simp] theorem norm_eq {B : ℝ} (f : ExpTypeSpace B) : ‖f‖ = expTypeNorm B f := rfl

/-- The distance on `ExpTypeSpace B` equals `expTypeNorm B (f - g)`. -/
theorem dist_eq {B : ℝ} (f g : ExpTypeSpace B) : dist f g = expTypeNorm B (⇑f - ⇑g) := by
  rw [_root_.dist_eq_norm, norm_eq, coe_sub]

/-- Complex vector space structure on `ExpTypeSpace B`. -/
instance instModule (B : ℝ) : Module ℂ (ExpTypeSpace B) :=
  Function.Injective.module ℂ
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    DFunLike.coe_injective (fun _ _ ↦ rfl)

/-- `NormedSpace ℂ` structure on `ExpTypeSpace B`. -/
noncomputable instance instNormedSpace (B : ℝ) : NormedSpace ℂ (ExpTypeSpace B) :=
  ⟨fun c f ↦ (expTypeNorm_smul B c f).le⟩

/-- Completeness of the weighted exponential-type Banach space `ExpTypeSpace B` ($A_{1,B}$)
for every `B : ℝ`. -/
instance instCompleteSpace (B : ℝ) : CompleteSpace (ExpTypeSpace B) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy_pt (w : ℂ) : CauchySeq fun n ↦ u n w := by
    rw [Metric.cauchySeq_iff] at hu ⊢; intro ε hε
    obtain ⟨N, hN⟩ := hu (ε * Real.exp (-B * ‖w‖)) (mul_pos hε (Real.exp_pos _))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmn : expTypeNorm B (⇑(u m) - ⇑(u n)) < ε * Real.exp (-B * ‖w‖) := by
      rw [← dist_eq]; exact hN m hm n hn
    calc dist (u m w) (u n w) = ‖(⇑(u m) - ⇑(u n)) w‖ := by rw [_root_.dist_eq_norm]; rfl
      _ ≤ expTypeNorm B (⇑(u m) - ⇑(u n)) * Real.exp (B * ‖w‖) :=
          norm_le_expTypeNorm_mul_exp ((u m).hasExpTypeBound.sub (u n).hasExpTypeBound) w
      _ < (ε * Real.exp (-B * ‖w‖)) * Real.exp (B * ‖w‖) :=
          mul_lt_mul_of_pos_right hmn (Real.exp_pos _)
      _ = ε := by rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
  choose g hg using fun w ↦ cauchySeq_tendsto_of_complete (hcauchy_pt w)
  have htail : ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ w : ℂ, ‖g w - u n w‖ * Real.exp (-B * ‖w‖) ≤ δ := by
    intro δ hδ; rw [Metric.cauchySeq_iff] at hu; obtain ⟨N, hN⟩ := hu δ hδ
    refine ⟨N, fun n hn w ↦ le_of_tendsto ((((hg w).sub_const (u n w)).norm).mul_const _)
      (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)⟩
    exact (norm_mul_exp_le_expTypeNorm ((u m).hasExpTypeBound.sub (u n).hasExpTypeBound) w).trans
      (by rw [← dist_eq]; exact (hN m hm n hn).le)
  have hdiff : Differentiable ℂ g := fun z ↦ by
    have hunif : TendstoUniformlyOn (fun n w ↦ u n w) g atTop (Metric.ball z 1) :=
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
        let K : ℝ := Real.exp (|B| * (‖z‖ + 1)); have hK : 0 < K := Real.exp_pos _
        obtain ⟨N, hN⟩ := htail (ε / (2 * K)) (by positivity)
        refine eventually_atTop.mpr ⟨N, fun n hn w hw ↦ ?_⟩
        have hw_norm : ‖w‖ ≤ ‖z‖ + 1 := by
          have hdist : ‖w - z‖ < 1 := by simpa [Metric.mem_ball, _root_.dist_eq_norm] using hw
          calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
            _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
            _ ≤ ‖z‖ + 1 := by linarith
        have hexp : Real.exp (B * ‖w‖) ≤ K := Real.exp_le_exp.mpr
          (mul_le_mul (le_abs_self B) hw_norm (norm_nonneg w) (abs_nonneg B))
        have h1 := mul_le_mul_of_nonneg_right (hN n hn w) (Real.exp_pos (B * ‖w‖)).le
        rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one] at h1
        calc dist (g w) (u n w) = ‖g w - u n w‖ := _root_.dist_eq_norm _ _
          _ ≤ ε / (2 * K) * Real.exp (B * ‖w‖) := h1
          _ ≤ ε / (2 * K) * K := mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = ε / 2 := by field_simp [hK.ne']
          _ < ε := half_lt_self hε
    exact ((TendstoUniformlyOn.tendstoLocallyUniformlyOn hunif).differentiableOn
      (Eventually.of_forall fun n ↦ (u n).differentiable.differentiableOn) isOpen_ball
      ).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have hbdd : HasExpTypeBound B g := by
    obtain ⟨N, hN⟩ := htail 1 zero_lt_one
    refine ⟨hdiff, ⟨1 + expTypeNorm B (u N), by rintro _ ⟨w, rfl⟩; calc
      ‖g w‖ * Real.exp (-B * ‖w‖) = ‖(g w - u N w) + u N w‖ * Real.exp (-B * ‖w‖) := by ring_nf
      _ ≤ (‖g w - u N w‖ + ‖u N w‖) * Real.exp (-B * ‖w‖) :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_pos _).le
      _ = ‖g w - u N w‖ * Real.exp (-B * ‖w‖) + ‖u N w‖ * Real.exp (-B * ‖w‖) := add_mul _ _ _
      _ ≤ 1 + expTypeNorm B (u N) :=
          add_le_add (hN N le_rfl w) (norm_mul_exp_le_expTypeNorm (u N).hasExpTypeBound w)⟩⟩
  let gSpace : ExpTypeSpace B := ⟨g, hbdd⟩
  refine ⟨gSpace, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε); refine ⟨N, fun n hn ↦ lt_of_le_of_lt ?_
    (half_lt_self hε)⟩; rw [dist_eq]; exact expTypeNorm_le_of_forall fun w ↦ by
      rw [Pi.sub_apply, norm_sub_rev]; exact hN n hn w

/-- Non-vacuity witness: for every `B > 0`, the non-constant entire function
`w ↦ Complex.exp ((B : ℂ) * w)` belongs to `ExpTypeSpace B`, establishing
`Nontrivial (ExpTypeSpace B)`. -/
instance instNontrivial (B : ℝ) [hB : Fact (0 < B)] : Nontrivial (ExpTypeSpace B) := by
  have hb : HasExpTypeBound B (fun w : ℂ ↦ Complex.exp ((B : ℂ) * w)) :=
    hasExpTypeBound_exp_mul (by rw [Complex.norm_real, Real.norm_of_nonneg hB.out.le])
  refine ⟨⟨fun w ↦ Complex.exp ((B : ℂ) * w), hb⟩, 0, fun heq ↦ ?_⟩
  have h0 : Complex.exp ((B : ℂ) * 0) = 0 := congr_fun (congr_arg DFunLike.coe heq) 0; simp at h0

end ExpTypeSpace

/-- Negative witness: `z ↦ Complex.exp (z ^ 2)` does not belong to $A_{1,B}$ for any `B : ℝ`. -/
theorem not_hasExpTypeBound_exp_sq (B : ℝ) :
    ¬ HasExpTypeBound B (fun z : ℂ ↦ Complex.exp (z ^ 2)) := fun h ↦
  not_isExponentialType1_exp_sq
    ((h.mono (le_max_left B 1)).isExponentialType1 (lt_of_lt_of_le zero_lt_one (le_max_right B 1)))

end WeightedSpace

/-! ### Convergence and Continuous Linear Operators on $A_1$ -/

section ConvergenceAndContinuity

/-- Sequential convergence in the inductive-limit space $A_1 = \bigcup_{B > 0} A_{1,B}$:
there exists `B > 0` such that `g` and every `f n` lie in $A_{1,B}$ and
`expTypeNorm B (f n - g) → 0`. -/
def TendstoInExpType (f : ℕ → ℂ → ℂ) (g : ℂ → ℂ) : Prop :=
  ∃ B > 0, HasExpTypeBound B g ∧ (∀ n, HasExpTypeBound B (f n)) ∧
    Tendsto (fun n ↦ expTypeNorm B (f n - g)) atTop (𝓝 0)

/-- Definitional unfolding of `Complex.TendstoInExpType`. -/
theorem tendstoInExpType_def (f : ℕ → ℂ → ℂ) (g : ℂ → ℂ) :
    TendstoInExpType f g ↔
      ∃ B > 0, HasExpTypeBound B g ∧ (∀ n, HasExpTypeBound B (f n)) ∧
        Tendsto (fun n ↦ expTypeNorm B (f n - g)) atTop (𝓝 0) := by rw [TendstoInExpType]

/-- Convergence in $A_1$ implies pointwise convergence everywhere on `ℂ`. -/
theorem TendstoInExpType.tendsto_eval {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hfg : TendstoInExpType f g) (w : ℂ) : Tendsto (fun n ↦ f n w) atTop (𝓝 (g w)) := by
  obtain ⟨B, _, hg, hf, htend⟩ := hfg; rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_le_expTypeNorm_mul_exp ((hf n).sub hg) w)
    (by simpa only [zero_mul] using htend.mul_const (Real.exp (B * ‖w‖)))

/-- Continuity of a linear operator `U : (ℂ → ℂ) → (ℂ → ℂ)` on $A_1$: `U` is `ℂ`-linear on
`IsExponentialType1` and maps each Banach space $A_{1,B}$ (`B > 0`) boundedly into some
$A_{1,B'}$ (`B' > 0`). -/
def IsContinuousOnExpType (U : (ℂ → ℂ) → (ℂ → ℂ)) : Prop :=
  (∀ f g, IsExponentialType1 f → IsExponentialType1 g → U (f + g) = U f + U g) ∧
  (∀ (c : ℂ) f, IsExponentialType1 f → U (c • f) = c • U f) ∧
  (∀ B > 0, ∃ B' > 0, ∃ C > 0, ∀ f, HasExpTypeBound B f →
    HasExpTypeBound B' (U f) ∧ expTypeNorm B' (U f) ≤ C * expTypeNorm B f)

/-- Definitional unfolding of `Complex.IsContinuousOnExpType`. -/
theorem isContinuousOnExpType_def (U : (ℂ → ℂ) → (ℂ → ℂ)) :
    IsContinuousOnExpType U ↔
      (∀ f g, IsExponentialType1 f → IsExponentialType1 g → U (f + g) = U f + U g) ∧
      (∀ (c : ℂ) f, IsExponentialType1 f → U (c • f) = c • U f) ∧
      (∀ B > 0, ∃ B' > 0, ∃ C > 0, ∀ f, HasExpTypeBound B f →
        HasExpTypeBound B' (U f) ∧ expTypeNorm B' (U f) ≤ C * expTypeNorm B f) := by
  rw [IsContinuousOnExpType]

/-- A continuous linear operator on $A_1$ preserves `IsExponentialType1`. -/
theorem IsContinuousOnExpType.map_isExponentialType1 {U : (ℂ → ℂ) → (ℂ → ℂ)}
    (hU : IsContinuousOnExpType U) {f : ℂ → ℂ} (hf : IsExponentialType1 f) :
    IsExponentialType1 (U f) := by
  obtain ⟨B, hB, hfB⟩ := (isExponentialType1_iff_exists_hasExpTypeBound f).mp hf
  obtain ⟨B', hB', _, _, hbound⟩ := hU.2.2 B hB; exact (hbound f hfB).1.isExponentialType1 hB'

/-- A continuous linear operator on $A_1$ preserves subtraction on `IsExponentialType1`. -/
theorem IsContinuousOnExpType.map_sub {U : (ℂ → ℂ) → (ℂ → ℂ)} (hU : IsContinuousOnExpType U)
    {f g : ℂ → ℂ} (hf : IsExponentialType1 f) (hg : IsExponentialType1 g) :
    U (f - g) = U f - U g := by
  obtain ⟨B, hB, hgB⟩ := (isExponentialType1_iff_exists_hasExpTypeBound g).mp hg
  rw [sub_eq_add_neg, hU.1 f (-g) hf (hgB.neg.isExponentialType1 hB),
    show -g = (-1 : ℂ) • g by simp, hU.2.1 (-1) g hg]; simp [sub_eq_add_neg]

/-- Every continuous linear operator on $A_1$ preserves sequential convergence in $A_1$. -/
theorem IsContinuousOnExpType.tendstoInExpType {U : (ℂ → ℂ) → (ℂ → ℂ)}
    (hU : IsContinuousOnExpType U) {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hfg : TendstoInExpType f g) :
    TendstoInExpType (fun n ↦ U (f n)) (U g) := by
  obtain ⟨B, hB, hg, hf, htend⟩ := hfg; obtain ⟨B', hB', C, _, hbound⟩ := hU.2.2 B hB
  refine ⟨B', hB', (hbound g hg).1, fun n ↦ (hbound (f n) (hf n)).1,
    squeeze_zero (fun _ ↦ expTypeNorm_nonneg B' _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using htend.const_mul C)⟩
  rw [← hU.map_sub ((hf n).isExponentialType1 hB) (hg.isExponentialType1 hB)]
  exact (hbound (f n - g) ((hf n).sub hg)).2

/-- Composition of continuous linear operators on $A_1$ is continuous on $A_1$. -/
theorem IsContinuousOnExpType.comp {U V : (ℂ → ℂ) → (ℂ → ℂ)} (hU : IsContinuousOnExpType U)
    (hV : IsContinuousOnExpType V) : IsContinuousOnExpType (U ∘ V) := by
  refine ⟨fun f g hf hg ↦ ?_, fun c f hf ↦ ?_, fun B hB ↦ ?_⟩
  · simp only [Function.comp_apply, hV.1 f g hf hg,
      hU.1 _ _ (hV.map_isExponentialType1 hf) (hV.map_isExponentialType1 hg)]
  · simp only [Function.comp_apply, hV.2.1 c f hf, hU.2.1 c _ (hV.map_isExponentialType1 hf)]
  · obtain ⟨B₁, hB₁, C₁, hC₁, hb₁⟩ := hV.2.2 B hB; obtain ⟨B₂, hB₂, C₂, hC₂, hb₂⟩ := hU.2.2 B₁ hB₁
    refine ⟨B₂, hB₂, C₂ * C₁, mul_pos hC₂ hC₁, fun f hf ↦ ?_⟩
    obtain ⟨hVf, hnormV⟩ := hb₁ f hf; obtain ⟨hUVf, hnormUV⟩ := hb₂ (V f) hVf
    exact ⟨hUVf, hnormUV.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnormV hC₂.le)⟩

/-- Every natural-number iterate of a continuous linear operator on $A_1$ is continuous on $A_1$. -/
theorem IsContinuousOnExpType.iterate {U : (ℂ → ℂ) → (ℂ → ℂ)} (hU : IsContinuousOnExpType U)
    (n : ℕ) : IsContinuousOnExpType (U^[n]) := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
      fun B hB ↦ ⟨B, hB, 1, zero_lt_one, fun f hf ↦ ⟨hf, by simp⟩⟩⟩
  | succ n ih => rw [Function.iterate_succ']; exact hU.comp ih

end ConvergenceAndContinuity

/-! ### Quantitative Cauchy Bounds and Taylor-Coefficient Characterization of $A_1$ -/

section TaylorCharacterization

private lemma norm_mul_exp_comp_zero {B : ℝ} {f : ℂ → ℂ} (hf : HasExpTypeBound B f)
    (z : Fin 1 → ℂ) : ‖f (z 0)‖ ≤ expTypeNorm B f * Real.exp (B * ∑ j, ‖z j‖) := by
  simpa only [Fin.sum_univ_one] using norm_le_expTypeNorm_mul_exp hf (z 0)

/-- Quantitative Cauchy inclusion $A_{1,B} \hookrightarrow E_{e B}^{(1)}$ for `B > 0`. -/
theorem hasFiniteDerivTypeNorm1_of_hasExpTypeBound {B : ℝ} (hB : 0 < B) {f : ℂ → ℂ}
    (hf : HasExpTypeBound B f) : HasFiniteDerivTypeNorm1 (Real.exp 1 * B) f := by
  rw [hasFiniteDerivTypeNorm1_iff_comp]; exact hasFiniteDerivTypeNorm_of_exp_bound
    (hf.1.comp (differentiable_apply 0)) (expTypeNorm_nonneg B f) hB (norm_mul_exp_comp_zero hf)

/-- Quantitative Cauchy estimate: for `B > 0` and `f ∈ A_{1,B}`,
`derivTypeNorm1 (Real.exp 1 * B) f ≤ expTypeNorm B f`. -/
theorem derivTypeNorm1_le_expTypeNorm {B : ℝ} (hB : 0 < B) {f : ℂ → ℂ}
    (hf : HasExpTypeBound B f) : derivTypeNorm1 (Real.exp 1 * B) f ≤ expTypeNorm B f := by
  rw [derivTypeNorm1_eq_derivTypeNorm (Real.exp 1 * B) hf.1]; exact derivTypeNorm_le_of_exp_bound
    (hf.1.comp (differentiable_apply 0)) (expTypeNorm_nonneg B f) hB (norm_mul_exp_comp_zero hf)

/-- Quantitative Cauchy bound on iterated derivatives at the origin: for `B > 0` and `f ∈ A_{1,B}`,
`‖iteratedDeriv j f 0‖ ≤ expTypeNorm B f * (Real.exp 1 * B) ^ j`. -/
theorem norm_iteratedDeriv_zero_le_expTypeNorm {B : ℝ} (hB : 0 < B) {f : ℂ → ℂ}
    (hf : HasExpTypeBound B f) (j : ℕ) :
    ‖iteratedDeriv j f 0‖ ≤ expTypeNorm B f * (Real.exp 1 * B) ^ j :=
  (norm_iteratedDeriv_zero_le (mul_pos (Real.exp_pos 1) hB)
    (hasFiniteDerivTypeNorm1_of_hasExpTypeBound hB hf) j).trans
    (mul_le_mul_of_nonneg_right (derivTypeNorm1_le_expTypeNorm hB hf)
      (pow_nonneg (mul_pos (Real.exp_pos 1) hB).le j))

private lemma norm_le_derivTypeNorm1_mul_exp {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : HasFiniteDerivTypeNorm1 r f) (w : ℂ) :
    ‖f w‖ ≤ derivTypeNorm1 r f * Real.exp (r * ‖w‖) := by
  have hd : Differentiable ℂ f := ((hasFiniteDerivTypeNorm1_def r f).mp hf).1
  have h1 := norm_le_derivTypeNorm_mul_exp hr ((hasFiniteDerivTypeNorm1_iff_comp r f).mp hf)
    (fun _ : Fin 1 ↦ w)
  rwa [← derivTypeNorm1_eq_derivTypeNorm r hd, Fin.sum_univ_one] at h1

/-- Reverse inclusion $E_r^{(1)} \hookrightarrow A_{1,r}$ for `r > 0`. -/
theorem hasExpTypeBound_of_hasFiniteDerivTypeNorm1 {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : HasFiniteDerivTypeNorm1 r f) : HasExpTypeBound r f :=
  (hasExpTypeBound_iff_exists r f).mpr ⟨((hasFiniteDerivTypeNorm1_def r f).mp hf).1,
    derivTypeNorm1 r f, norm_le_derivTypeNorm1_mul_exp hr hf⟩

/-- Quantitative reverse estimate: for `r > 0` and `f ∈ E_r^{(1)}`,
`expTypeNorm r f ≤ derivTypeNorm1 r f`. -/
theorem expTypeNorm_le_derivTypeNorm1 {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : HasFiniteDerivTypeNorm1 r f) : expTypeNorm r f ≤ derivTypeNorm1 r f :=
  expTypeNorm_le_of_forall fun w ↦ calc
    ‖f w‖ * Real.exp (-r * ‖w‖) ≤ derivTypeNorm1 r f * Real.exp (r * ‖w‖) * Real.exp (-r * ‖w‖) :=
      mul_le_mul_of_nonneg_right (norm_le_derivTypeNorm1_mul_exp hr hf w) (Real.exp_pos _).le
    _ = derivTypeNorm1 r f * Real.exp (r * ‖w‖ + -r * ‖w‖) := by rw [mul_assoc, Real.exp_add]
    _ = derivTypeNorm1 r f := by rw [neg_mul, add_neg_cancel, Real.exp_zero, mul_one]

/-- **Taylor-coefficient characterization of $A_1$ (factorial form)**: an entire function
`f : ℂ → ℂ` is of exponential type if and only if its Taylor coefficients satisfy
`‖iteratedDeriv j f 0 / j!‖ ≤ C * b ^ j / j!` for some `C > 0` and `b > 0`. -/
theorem isExponentialType1_iff_exists_taylorCoeff_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    IsExponentialType1 f ↔
      ∃ C > 0, ∃ b > 0, ∀ j : ℕ,
        ‖iteratedDeriv j f 0 / (j.factorial : ℂ)‖ ≤ C * b ^ j / (j.factorial : ℝ) := by
  rw [isExponentialType1_iff_exists_hasFiniteDerivTypeNorm1]; constructor
  · rintro ⟨b, hb, hfin⟩
    have hnn : 0 ≤ derivTypeNorm1 b f := by
      rw [derivTypeNorm1_def]
      exact Real.iSup_nonneg fun n ↦ div_nonneg (norm_nonneg _) (pow_nonneg hb.le n)
    refine ⟨derivTypeNorm1 b f + 1, by linarith, b, hb, fun j ↦ ?_⟩
    rw [norm_div, Complex.norm_natCast]; exact div_le_div_of_nonneg_right
      ((norm_iteratedDeriv_zero_le hb hfin j).trans
        (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hb.le j))) (Nat.cast_nonneg _)
  · rintro ⟨C, _, b, hb, hbound⟩
    refine ⟨b, hb, (hasFiniteDerivTypeNorm1_def b f).mpr ⟨hf, ⟨C, ?_⟩⟩⟩
    rintro _ ⟨j, rfl⟩; dsimp only; have hj := hbound j
    rw [norm_div, Complex.norm_natCast,
      div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (Nat.factorial_pos j))] at hj
    exact (div_le_iff₀ (pow_pos hb j)).mpr hj

/-- **Taylor-coefficient characterization of $A_1$ (Gamma form)**: an entire function
`f : ℂ → ℂ` is of exponential type if and only if its Taylor coefficients satisfy
`‖iteratedDeriv j f 0 / j!‖ ≤ C * b ^ j / Γ(j + 1)` for some `C > 0` and `b > 0`. -/
theorem isExponentialType1_iff_exists_taylorCoeff_gamma_bound {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) :
    IsExponentialType1 f ↔
      ∃ C > 0, ∃ b > 0, ∀ j : ℕ,
        ‖iteratedDeriv j f 0 / (j.factorial : ℂ)‖ ≤ C * b ^ j / Real.Gamma ((j : ℝ) + 1) := by
  rw [isExponentialType1_iff_exists_taylorCoeff_bound hf]; simp_rw [Real.Gamma_nat_eq_factorial]

/-- **Power-series characterization of $A_1$**: if `f : ℂ → ℂ` is represented everywhere on `ℂ`
by the power series `∑ j, c j * z ^ j`, then `f` is entire of exponential type if and only if
there exist `C > 0` and `b > 0` such that `‖c j‖ ≤ C * b ^ j / Γ(j + 1)` for all `j : ℕ`. -/
theorem isExponentialType1_iff_exists_powerSeries_bound {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hc : ∀ z : ℂ, HasSum (fun j : ℕ ↦ c j * z ^ j) (f z)) :
    IsExponentialType1 f ↔
      ∃ C > 0, ∃ b > 0, ∀ j : ℕ, ‖c j‖ ≤ C * b ^ j / Real.Gamma ((j : ℝ) + 1) := by
  have hf_eq : f = FormalMultilinearSeries.ofScalarsSum (E := ℂ) c := funext fun z ↦ by
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    simpa only [smul_eq_mul] using (hc z).tsum_eq.symm
  have hrad : (FormalMultilinearSeries.ofScalars ℂ c).radius = ⊤ := by
    refine eq_top_iff.mpr (ENNReal.le_of_forall_nnreal_lt fun r _ ↦ ?_)
    have htend : Tendsto (fun j : ℕ ↦ ‖c j * (r : ℂ) ^ j‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using (hc (r : ℂ)).summable.tendsto_atTop_zero.norm
    obtain ⟨C, hC⟩ := htend.bddAbove_range
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun j ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    simpa only [norm_mul, norm_pow, Complex.norm_real, NNReal.norm_eq] using hC ⟨j, rfl⟩
  have hr_pos : 0 < (FormalMultilinearSeries.ofScalars ℂ c).radius := by simp [hrad]
  have hdiff : Differentiable ℂ f := fun z ↦ by
    rw [hf_eq]; exact ((FormalMultilinearSeries.ofScalars ℂ c).hasFPowerSeriesOnBall hr_pos
      ).differentiableOn.differentiableAt (isOpen_eball.mem_nhds (by simp [hrad]))
  have hcoeff (j : ℕ) : c j = iteratedDeriv j f 0 / (j.factorial : ℂ) := by
    rw [hf_eq, FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero c hr_pos j]
    exact (mul_div_cancel_left₀ (c j) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))).symm
  rw [isExponentialType1_iff_exists_taylorCoeff_gamma_bound hdiff]; simp_rw [hcoeff]

end TaylorCharacterization

/-! ### Infinite-Order Differential Operators $g(-i \mathcal{D}_w)$ on $A_1$ -/

section InfOrderDiffOp

/-- The Taylor majorant $\widetilde{g}(b) = \sum_{u=0}^{\infty} |g^{(u)}(0) / u!| \, b^u$ of an
entire symbol `g : ℂ → ℂ` at radius `b : ℝ`. -/
noncomputable def entireTaylorMajorant (g : ℂ → ℂ) (b : ℝ) : ℝ :=
  ∑' u : ℕ, ‖iteratedDeriv u g 0 / (u.factorial : ℂ)‖ * b ^ u

/-- Definitional unfolding of `Complex.entireTaylorMajorant`. -/
theorem entireTaylorMajorant_def (g : ℂ → ℂ) (b : ℝ) :
    entireTaylorMajorant g b = ∑' u : ℕ, ‖iteratedDeriv u g 0 / (u.factorial : ℂ)‖ * b ^ u := by
  rw [entireTaylorMajorant]

/-- The infinite-order differential operator $g(-i \mathcal{D}_w)$ associated to a symbol
`g : ℂ → ℂ`, defined formally by
$$g(-i \mathcal{D}_w) f(w) = \sum_{u=0}^{\infty} \frac{g^{(u)}(0)}{u! \, i^u} f^{(u)}(w).$$ -/
noncomputable def infOrderDiffOp (g : ℂ → ℂ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  ∑' u : ℕ, (iteratedDeriv u g 0 / ((u.factorial : ℂ) * Complex.I ^ u)) * iteratedDeriv u f w

/-- Definitional unfolding of `Complex.infOrderDiffOp`. -/
theorem infOrderDiffOp_def (g : ℂ → ℂ) (f : ℂ → ℂ) :
    infOrderDiffOp g f = fun w ↦ ∑' u : ℕ,
      (iteratedDeriv u g 0 / ((u.factorial : ℂ) * Complex.I ^ u)) * iteratedDeriv u f w := by
  ext w; rw [infOrderDiffOp]

/-- Nonnegativity of `entireTaylorMajorant g b` whenever `0 ≤ b`. -/
theorem entireTaylorMajorant_nonneg (g : ℂ → ℂ) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ entireTaylorMajorant g b := by
  rw [entireTaylorMajorant_def]
  exact tsum_nonneg fun u ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hb _)

/-- Summability of the Taylor majorant series of any entire function `g : ℂ → ℂ` at any `b : ℝ`. -/
theorem summable_entireTaylorMajorant {g : ℂ → ℂ} (hg : Differentiable ℂ g) (b : ℝ) :
    Summable fun u : ℕ ↦ ‖iteratedDeriv u g 0 / (u.factorial : ℂ)‖ * b ^ u := by
  let R : ℝ := |b| + 1; have hR : 0 < R := by dsimp [R]; positivity
  have hs := (Complex.hasSum_taylorSeries_of_entire hg 0 (R : ℂ)).summable.tendsto_atTop_zero.norm
  obtain ⟨M, hM⟩ := hs.bddAbove_range
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (div_nonneg (abs_nonneg b) hR.le)
    ((div_lt_one hR).mpr (by dsimp [R]; linarith))).mul_left M) fun u ↦ ?_
  have hMu : ‖iteratedDeriv u g 0 / (u.factorial : ℂ)‖ * R ^ u ≤ M := by
    have h1 := hM ⟨u, rfl⟩; dsimp only at h1
    rw [sub_zero, smul_eq_mul, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_mul,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le] at h1
    rw [norm_div, Complex.norm_natCast, div_eq_inv_mul]; linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), abs_pow, div_pow]
  calc ‖iteratedDeriv u g 0 / (u.factorial : ℂ)‖ * |b| ^ u
      = (‖iteratedDeriv u g 0 / (u.factorial : ℂ)‖ * R ^ u) * (|b| ^ u / R ^ u) := by
        field_simp [hR.ne']
    _ ≤ M * (|b| ^ u / R ^ u) := mul_le_mul_of_nonneg_right hMu (by positivity)

private lemma norm_iteratedDeriv_le_of_hasFiniteDerivTypeNorm1 {b : ℝ} (hb : 0 < b)
    {f : ℂ → ℂ} (hf : HasFiniteDerivTypeNorm1 b f) (m : ℕ) (w : ℂ) :
    ‖iteratedDeriv m f w‖ ≤ b ^ m * derivTypeNorm1 b f * Real.exp (b * ‖w‖) := by
  have hdm := hasFiniteDerivTypeNorm1_iteratedDeriv hb hf m
  exact (norm_le_expTypeNorm_mul_exp (hasExpTypeBound_of_hasFiniteDerivTypeNorm1 hb hdm) w).trans
    (mul_le_mul_of_nonneg_right
      ((expTypeNorm_le_derivTypeNorm1 hb hdm).trans (derivTypeNorm1_iteratedDeriv_le hb hf m))
      (Real.exp_pos _).le)

private lemma norm_infOrderDiffOp_term_le {g f : ℂ → ℂ} {b R : ℝ} (hb : 0 < b)
    (hf : HasFiniteDerivTypeNorm1 b f) (u k : ℕ) {w : ℂ} (hw : ‖w‖ ≤ R) :
    ‖(iteratedDeriv u g 0 / ((u.factorial : ℂ) * Complex.I ^ u)) * iteratedDeriv (u + k) f w‖ ≤
      (‖iteratedDeriv u g 0 / (u.factorial : ℂ)‖ * b ^ u) *
        (b ^ k * derivTypeNorm1 b f * Real.exp (b * R)) := by
  have hdnn : 0 ≤ derivTypeNorm1 b f := by
    rw [derivTypeNorm1_def]
    exact Real.iSup_nonneg fun n ↦ div_nonneg (norm_nonneg _) (pow_nonneg hb.le n)
  rw [norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, ← norm_div]
  calc ‖iteratedDeriv u g 0 / (u.factorial : ℂ)‖ * ‖iteratedDeriv (u + k) f w‖
      ≤ ‖iteratedDeriv u g 0 / (u.factorial : ℂ)‖ *
          (b ^ (u + k) * derivTypeNorm1 b f * Real.exp (b * ‖w‖)) :=
        mul_le_mul_of_nonneg_left
          (norm_iteratedDeriv_le_of_hasFiniteDerivTypeNorm1 hb hf (u + k) w) (norm_nonneg _)
    _ ≤ ‖iteratedDeriv u g 0 / (u.factorial : ℂ)‖ *
          (b ^ (u + k) * derivTypeNorm1 b f * Real.exp (b * R)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw hb.le)) (by positivity))
          (norm_nonneg _)
    _ = (‖iteratedDeriv u g 0 / (u.factorial : ℂ)‖ * b ^ u) *
          (b ^ k * derivTypeNorm1 b f * Real.exp (b * R)) := by rw [pow_add]; ring

/-- Absolute summability of the defining series of `infOrderDiffOp g f w` for every entire `g`,
`b > 0`, `f ∈ E_b^{(1)}`, and `w : ℂ`. -/
theorem summable_infOrderDiffOp {g f : ℂ → ℂ} {b : ℝ} (hg : Differentiable ℂ g) (hb : 0 < b)
    (hf : HasFiniteDerivTypeNorm1 b f) (w : ℂ) :
    Summable fun u : ℕ ↦
      (iteratedDeriv u g 0 / ((u.factorial : ℂ) * Complex.I ^ u)) * iteratedDeriv u f w :=
  Summable.of_norm_bounded ((summable_entireTaylorMajorant hg b).mul_right
    (b ^ 0 * derivTypeNorm1 b f * Real.exp (b * ‖w‖)))
    fun u ↦ by simpa only [add_zero] using norm_infOrderDiffOp_term_le hb hf u 0 le_rfl

/-- Exact termwise iterated derivative formula for `infOrderDiffOp g f`: for entire `g`, `b > 0`,
`f ∈ E_b^{(1)}`, and any `k : ℕ` and `w : ℂ`,
`iteratedDeriv k (infOrderDiffOp g f) w = ∑' u, (g^(u)(0) / (u! * i^u)) * f^(u + k)(w)`. -/
theorem iteratedDeriv_infOrderDiffOp {g f : ℂ → ℂ} {b : ℝ} (hg : Differentiable ℂ g) (hb : 0 < b)
    (hf : HasFiniteDerivTypeNorm1 b f) (k : ℕ) (w : ℂ) :
    iteratedDeriv k (infOrderDiffOp g f) w = ∑' u : ℕ,
      (iteratedDeriv u g 0 / ((u.factorial : ℂ) * Complex.I ^ u)) * iteratedDeriv (u + k) f w := by
  have hdf : Differentiable ℂ f := ((hasFiniteDerivTypeNorm1_def b f).mp hf).1
  induction k generalizing w with
  | zero => simp [infOrderDiffOp_def]
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (infOrderDiffOp g f) = fun z ↦ ∑' u : ℕ,
      (iteratedDeriv u g 0 / ((u.factorial : ℂ) * Complex.I ^ u)) *
        iteratedDeriv (u + k) f z from funext ih]
    let R : ℝ := ‖w‖ + 1
    have hsum := Complex.hasSum_deriv_of_summable_norm (F := fun u z ↦
        (iteratedDeriv u g 0 / ((u.factorial : ℂ) * Complex.I ^ u)) * iteratedDeriv (u + k) f z)
      (U := Metric.ball (0 : ℂ) R) (z := w) ((summable_entireTaylorMajorant hg b).mul_right
        (b ^ k * derivTypeNorm1 b f * Real.exp (b * R)))
      (fun u ↦ ((differentiable_const _).mul
        ((hdf.contDiff (n := ⊤)).differentiable_iteratedDeriv (u + k) (by simp))).differentiableOn)
      isOpen_ball (fun u z hz ↦ norm_infOrderDiffOp_term_le hb hf u k
        (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)))
      (by simp [R, Metric.mem_ball])
    rw [← hsum.tsum_eq]; exact tsum_congr fun u ↦ by
      rw [deriv_const_mul _ ((hdf.contDiff (n := ⊤)).differentiable_iteratedDeriv (u + k)
        (by simp) w), ← iteratedDeriv_succ, show u + k + 1 = u + (k + 1) by omega]

/-- For entire `g`, `b > 0`, and `f ∈ E_b^{(1)}`, `infOrderDiffOp g f` is entire. -/
theorem differentiable_infOrderDiffOp {g f : ℂ → ℂ} {b : ℝ} (hg : Differentiable ℂ g) (hb : 0 < b)
    (hf : HasFiniteDerivTypeNorm1 b f) : Differentiable ℂ (infOrderDiffOp g f) := fun w ↦ by
  have hdf : Differentiable ℂ f := ((hasFiniteDerivTypeNorm1_def b f).mp hf).1
  let R : ℝ := ‖w‖ + 1
  have hdiffOn : DifferentiableOn ℂ (infOrderDiffOp g f) (Metric.ball 0 R) := by
    rw [infOrderDiffOp_def]; refine Complex.differentiableOn_tsum_of_summable_norm
      ((summable_entireTaylorMajorant hg b).mul_right (derivTypeNorm1 b f * Real.exp (b * R)))
      (fun u ↦ ((differentiable_const _).mul
        ((hdf.contDiff (n := ⊤)).differentiable_iteratedDeriv u (by simp))).differentiableOn)
      isOpen_ball fun u z hz ↦ by
        simpa only [add_zero, pow_zero, one_mul] using norm_infOrderDiffOp_term_le hb hf u 0
          (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz))
  exact hdiffOn.differentiableAt (isOpen_ball.mem_nhds (by simp [R, Metric.mem_ball]))

private lemma norm_iteratedDeriv_infOrderDiffOp_zero_le {g f : ℂ → ℂ} {b : ℝ}
    (hg : Differentiable ℂ g) (hb : 0 < b) (hf : HasFiniteDerivTypeNorm1 b f) (k : ℕ) :
    ‖iteratedDeriv k (infOrderDiffOp g f) 0‖ ≤
      entireTaylorMajorant g b * derivTypeNorm1 b f * b ^ k := by
  rw [iteratedDeriv_infOrderDiffOp hg hb hf k 0]
  have hmaj := (summable_entireTaylorMajorant hg b).mul_right (derivTypeNorm1 b f * b ^ k)
  have hterm (u : ℕ) : ‖(iteratedDeriv u g 0 / ((u.factorial : ℂ) * Complex.I ^ u)) *
      iteratedDeriv (u + k) f 0‖ ≤
      (‖iteratedDeriv u g 0 / (u.factorial : ℂ)‖ * b ^ u) * (derivTypeNorm1 b f * b ^ k) := by
    simpa only [mul_zero, Real.exp_zero, mul_one, mul_comm (b ^ k)] using
      norm_infOrderDiffOp_term_le (g := g) (R := 0) (w := 0) hb hf u k (by simp)
  have hsn : Summable fun u : ℕ ↦ ‖(iteratedDeriv u g 0 / ((u.factorial : ℂ) * Complex.I ^ u)) *
      iteratedDeriv (u + k) f 0‖ := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hmaj
  calc ‖∑' u : ℕ, (iteratedDeriv u g 0 / ((u.factorial : ℂ) * Complex.I ^ u)) *
          iteratedDeriv (u + k) f 0‖
      ≤ ∑' u : ℕ, ‖(iteratedDeriv u g 0 / ((u.factorial : ℂ) * Complex.I ^ u)) *
          iteratedDeriv (u + k) f 0‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' u : ℕ, (‖iteratedDeriv u g 0 / (u.factorial : ℂ)‖ * b ^ u) *
          (derivTypeNorm1 b f * b ^ k) := hsn.tsum_le_tsum hterm hmaj
    _ = entireTaylorMajorant g b * derivTypeNorm1 b f * b ^ k := by
        rw [tsum_mul_right, entireTaylorMajorant_def, mul_assoc]

/-- Closure of $E_b^{(1)}$ under the infinite-order differential operator `infOrderDiffOp g`. -/
theorem hasFiniteDerivTypeNorm1_infOrderDiffOp {g f : ℂ → ℂ} {b : ℝ} (hg : Differentiable ℂ g)
    (hb : 0 < b) (hf : HasFiniteDerivTypeNorm1 b f) :
    HasFiniteDerivTypeNorm1 b (infOrderDiffOp g f) := by
  rw [hasFiniteDerivTypeNorm1_def]
  refine ⟨differentiable_infOrderDiffOp hg hb hf, ⟨entireTaylorMajorant g b * derivTypeNorm1 b f,
    fun _ ⟨k, hk⟩ ↦ hk ▸ (div_le_iff₀ (pow_pos hb k)).mpr
      (norm_iteratedDeriv_infOrderDiffOp_zero_le hg hb hf k)⟩⟩

/-- Operator bound for `infOrderDiffOp g` on $E_b^{(1)}$:
`derivTypeNorm1 b (infOrderDiffOp g f) ≤ entireTaylorMajorant g b * derivTypeNorm1 b f`. -/
theorem derivTypeNorm1_infOrderDiffOp_le {g f : ℂ → ℂ} {b : ℝ} (hg : Differentiable ℂ g)
    (hb : 0 < b) (hf : HasFiniteDerivTypeNorm1 b f) :
    derivTypeNorm1 b (infOrderDiffOp g f) ≤ entireTaylorMajorant g b * derivTypeNorm1 b f := by
  rw [derivTypeNorm1_def]; exact ciSup_le fun k ↦
    (div_le_iff₀ (pow_pos hb k)).mpr (norm_iteratedDeriv_infOrderDiffOp_zero_le hg hb hf k)

/-- Closure of $E_b^{(1)}$ under all iterates `(infOrderDiffOp g)^[n]`. -/
theorem hasFiniteDerivTypeNorm1_iterate_infOrderDiffOp {g f : ℂ → ℂ} {b : ℝ}
    (hg : Differentiable ℂ g) (hb : 0 < b) (hf : HasFiniteDerivTypeNorm1 b f) (n : ℕ) :
    HasFiniteDerivTypeNorm1 b ((infOrderDiffOp g)^[n] f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']; exact hasFiniteDerivTypeNorm1_infOrderDiffOp hg hb ih

/-- Iterated operator bound on $E_b^{(1)}$: `derivTypeNorm1 b ((infOrderDiffOp g)^[n] f)` is at
most `entireTaylorMajorant g b ^ n * derivTypeNorm1 b f`. -/
theorem derivTypeNorm1_iterate_infOrderDiffOp_le {g f : ℂ → ℂ} {b : ℝ}
    (hg : Differentiable ℂ g) (hb : 0 < b) (hf : HasFiniteDerivTypeNorm1 b f) (n : ℕ) :
    derivTypeNorm1 b ((infOrderDiffOp g)^[n] f) ≤
      entireTaylorMajorant g b ^ n * derivTypeNorm1 b f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (derivTypeNorm1_infOrderDiffOp_le hg hb
      (hasFiniteDerivTypeNorm1_iterate_infOrderDiffOp hg hb hf n)).trans
      (mul_le_mul_of_nonneg_left ih (entireTaylorMajorant_nonneg g hb.le))

/-- Additivity of `infOrderDiffOp g` on `IsExponentialType1`. -/
theorem infOrderDiffOp_add {g f₁ f₂ : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hf₁ : IsExponentialType1 f₁) (hf₂ : IsExponentialType1 f₂) :
    infOrderDiffOp g (f₁ + f₂) = infOrderDiffOp g f₁ + infOrderDiffOp g f₂ := by
  obtain ⟨b₁, hb₁, hfin₁⟩ := (isExponentialType1_iff_exists_hasFiniteDerivTypeNorm1 f₁).mp hf₁
  obtain ⟨b₂, hb₂, hfin₂⟩ := (isExponentialType1_iff_exists_hasFiniteDerivTypeNorm1 f₂).mp hf₂
  have hd₁ : Differentiable ℂ f₁ := ((hasFiniteDerivTypeNorm1_def b₁ f₁).mp hfin₁).1
  have hd₂ : Differentiable ℂ f₂ := ((hasFiniteDerivTypeNorm1_def b₂ f₂).mp hfin₂).1
  ext w; simp only [infOrderDiffOp_def, Pi.add_apply]
  rw [← (summable_infOrderDiffOp hg hb₁ hfin₁ w).tsum_add (summable_infOrderDiffOp hg hb₂ hfin₂ w)]
  exact tsum_congr fun u ↦ by
    rw [iteratedDeriv_add ((hd₁.contDiff (n := ⊤)).contDiffAt.of_le le_top)
      ((hd₂.contDiff (n := ⊤)).contDiffAt.of_le le_top), mul_add]

/-- Homogeneity of `infOrderDiffOp g` for arbitrary `g, f : ℂ → ℂ` and scalar `c : ℂ`. -/
theorem infOrderDiffOp_smul (g : ℂ → ℂ) (c : ℂ) (f : ℂ → ℂ) :
    infOrderDiffOp g (c • f) = c • infOrderDiffOp g f := by
  ext w; simp only [infOrderDiffOp_def, Pi.smul_apply, smul_eq_mul]; rw [← tsum_mul_left]
  exact tsum_congr fun u ↦ by
    have hsmul : c • f = fun z ↦ c * f z := rfl
    rw [hsmul, iteratedDeriv_const_mul_field]; ring

/-- **Continuity of infinite-order differential operators on $A_1$**: for every entire symbol
`g : ℂ → ℂ`, `infOrderDiffOp g` is a continuous linear operator on $A_1$. -/
theorem isContinuousOnExpType_infOrderDiffOp {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    IsContinuousOnExpType (infOrderDiffOp g) := by
  refine ⟨fun f₁ f₂ hf₁ hf₂ ↦ infOrderDiffOp_add hg hf₁ hf₂,
    fun c f _ ↦ infOrderDiffOp_smul g c f, fun B hB ↦ ?_⟩
  let B' : ℝ := Real.exp 1 * B; have hB' : 0 < B' := mul_pos (Real.exp_pos 1) hB
  refine ⟨B', hB', entireTaylorMajorant g B' + 1,
    by linarith [entireTaylorMajorant_nonneg g hB'.le], fun f hf ↦ ?_⟩
  have hfin := hasFiniteDerivTypeNorm1_of_hasExpTypeBound hB hf
  have hfinU := hasFiniteDerivTypeNorm1_infOrderDiffOp hg hB' hfin
  refine ⟨hasExpTypeBound_of_hasFiniteDerivTypeNorm1 hB' hfinU, ?_⟩
  calc expTypeNorm B' (infOrderDiffOp g f)
      ≤ derivTypeNorm1 B' (infOrderDiffOp g f) := expTypeNorm_le_derivTypeNorm1 hB' hfinU
    _ ≤ entireTaylorMajorant g B' * derivTypeNorm1 B' f :=
        derivTypeNorm1_infOrderDiffOp_le hg hB' hfin
    _ ≤ entireTaylorMajorant g B' * expTypeNorm B f := mul_le_mul_of_nonneg_left
        (derivTypeNorm1_le_expTypeNorm hB hf) (entireTaylorMajorant_nonneg g hB'.le)
    _ ≤ (entireTaylorMajorant g B' + 1) * expTypeNorm B f :=
        mul_le_mul_of_nonneg_right (by linarith) (expTypeNorm_nonneg B f)

/-- Additivity of the `n`-th iterate `(infOrderDiffOp g)^[n]` on `IsExponentialType1`. -/
theorem iterate_infOrderDiffOp_add {g f₁ f₂ : ℂ → ℂ} (hg : Differentiable ℂ g) (n : ℕ)
    (hf₁ : IsExponentialType1 f₁) (hf₂ : IsExponentialType1 f₂) :
    (infOrderDiffOp g)^[n] (f₁ + f₂) = (infOrderDiffOp g)^[n] f₁ + (infOrderDiffOp g)^[n] f₂ :=
  ((isContinuousOnExpType_infOrderDiffOp hg).iterate n).1 f₁ f₂ hf₁ hf₂

/-- Homogeneity of the `n`-th iterate `(infOrderDiffOp g)^[n]` on `IsExponentialType1`. -/
theorem iterate_infOrderDiffOp_smul {g f : ℂ → ℂ} (hg : Differentiable ℂ g) (n : ℕ) (c : ℂ)
    (hf : IsExponentialType1 f) :
    (infOrderDiffOp g)^[n] (c • f) = c • (infOrderDiffOp g)^[n] f :=
  ((isContinuousOnExpType_infOrderDiffOp hg).iterate n).2.1 c f hf

private lemma iteratedDeriv_exp_mul (c : ℂ) (u : ℕ) (w : ℂ) :
    iteratedDeriv u (fun z : ℂ ↦ Complex.exp (c * z)) w = c ^ u * Complex.exp (c * w) := by
  induction u generalizing w with
  | zero => simp
  | succ u ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv u (fun z : ℂ ↦ Complex.exp (c * z)) =
        fun z ↦ c ^ u * Complex.exp (c * z) from funext ih]
    have h1 : HasDerivAt (fun z : ℂ ↦ c * z) c w := by
      simpa only [mul_one] using (hasDerivAt_id' w).const_mul c
    exact (by convert h1.cexp.const_mul (c ^ u) using 1; rw [pow_succ]; ring :
      HasDerivAt (fun z ↦ c ^ u * Complex.exp (c * z)) (c ^ (u + 1) * Complex.exp (c * w)) w
      ).deriv

/-- **Plane-wave eigenfunction identity**: for every entire symbol `g : ℂ → ℂ` and every `a : ℂ`,
$$g(-i \mathcal{D}_w) e^{i a w} = g(a) e^{i a w}.$$ -/
theorem infOrderDiffOp_exp_mul {g : ℂ → ℂ} (hg : Differentiable ℂ g) (a : ℂ) :
    infOrderDiffOp g (fun w ↦ Complex.exp (Complex.I * a * w)) =
      fun w ↦ g a * Complex.exp (Complex.I * a * w) := by
  ext w; rw [infOrderDiffOp_def]
  have hterm (u : ℕ) : (iteratedDeriv u g 0 / ((u.factorial : ℂ) * Complex.I ^ u)) *
      iteratedDeriv u (fun z ↦ Complex.exp (Complex.I * a * z)) w =
      ((u.factorial : ℂ)⁻¹ * iteratedDeriv u g 0 * (a - 0) ^ u) *
        Complex.exp (Complex.I * a * w) := by
    rw [iteratedDeriv_exp_mul (Complex.I * a) u w, mul_pow, sub_zero]
    field_simp [pow_ne_zero u Complex.I_ne_zero]
  simp_rw [hterm]; rw [tsum_mul_right, Complex.taylorSeries_eq_of_entire' (c := 0) (z := a) hg]

/-- **Iterated plane-wave eigenfunction identity**: for every entire symbol `g : ℂ → ℂ`,
`n : ℕ`, and `a : ℂ`,
$$\bigl(g(-i \mathcal{D}_w)\bigr)^n e^{i a w} = g(a)^n e^{i a w}.$$ -/
theorem iterate_infOrderDiffOp_exp_mul {g : ℂ → ℂ} (hg : Differentiable ℂ g) (n : ℕ) (a : ℂ) :
    (infOrderDiffOp g)^[n] (fun w ↦ Complex.exp (Complex.I * a * w)) =
      fun w ↦ g a ^ n * Complex.exp (Complex.I * a * w) := by
  induction n with
  | zero => ext w; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change infOrderDiffOp g ((g a ^ n) • fun w ↦ Complex.exp (Complex.I * a * w)) = _
    rw [infOrderDiffOp_smul g (g a ^ n), infOrderDiffOp_exp_mul hg a]
    ext w; simp only [Pi.smul_apply, smul_eq_mul, pow_succ, mul_assoc]

end InfOrderDiffOp

/-! ### Superoscillating Sequences and Convergence in $A_1$ -/

section SuperoscillatingSequence

/-- The `j`-th coefficient $C_j(n, a) = \binom{n}{j} \left(\frac{1+a}{2}\right)^{n-j}
\left(\frac{1-a}{2}\right)^j$ of the canonical superoscillating sequence. -/
noncomputable def superoscCoeff (n j : ℕ) (a : ℂ) : ℂ :=
  (Nat.choose n j : ℂ) * ((1 + a) / 2) ^ (n - j) * ((1 - a) / 2) ^ j

/-- Definitional unfolding of `Complex.superoscCoeff`. -/
theorem superoscCoeff_def (n j : ℕ) (a : ℂ) :
    superoscCoeff n j a =
      (Nat.choose n j : ℂ) * ((1 + a) / 2) ^ (n - j) * ((1 - a) / 2) ^ j := by rw [superoscCoeff]

/-- The canonical superoscillating sequence
$$F_n(w, a) = \sum_{j=0}^{n} C_j(n, a) e^{i (1 - 2j/n) w}.$$ -/
noncomputable def superoscFn (n : ℕ) (a w : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1),
    superoscCoeff n j a * Complex.exp (Complex.I * (1 - 2 * (j : ℂ) / (n : ℂ)) * w)

/-- Definitional unfolding of `Complex.superoscFn`. -/
theorem superoscFn_def (n : ℕ) (a : ℂ) :
    superoscFn n a = fun w ↦ ∑ j ∈ Finset.range (n + 1),
      superoscCoeff n j a * Complex.exp (Complex.I * (1 - 2 * (j : ℂ) / (n : ℂ)) * w) := by
  ext w; rw [superoscFn]

/-- Every superoscillating function `w ↦ superoscFn n a w` is entire. -/
theorem differentiable_superoscFn (n : ℕ) (a : ℂ) : Differentiable ℂ (superoscFn n a) := by
  rw [superoscFn_def]; exact Differentiable.fun_sum fun j _ ↦
    (differentiable_const _).mul (((differentiable_const _).mul differentiable_id).cexp)

/-- **Trigonometric closed form of the superoscillating sequence**: for every `n ≥ 1` and
`a, w : ℂ`,
$$F_n(w, a) = \bigl(\cos(w/n) + i a \sin(w/n)\bigr)^n.$$ -/
theorem superoscFn_eq_pow {n : ℕ} (hn : 1 ≤ n) (a w : ℂ) :
    superoscFn n a w = (Complex.cos (w / n) + Complex.I * a * Complex.sin (w / n)) ^ n := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let x : ℂ := ((1 - a) / 2) * Complex.exp (-(w / n * Complex.I))
  let y : ℂ := ((1 + a) / 2) * Complex.exp (w / n * Complex.I)
  have hxy : Complex.cos (w / n) + Complex.I * a * Complex.sin (w / n) = x + y := by
    rw [Complex.cos, Complex.sin]; dsimp [x, y]
    rw [show -((w / (n : ℂ)) * Complex.I) = -(w / (n : ℂ)) * Complex.I by ring]
    linear_combination ((a * Complex.exp (-(w / (n : ℂ)) * Complex.I)) / 2 -
      a * Complex.exp (w / (n : ℂ) * Complex.I) / 2) * Complex.I_sq
  rw [hxy, add_pow, superoscFn]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hexp : Complex.exp (-(w / n * Complex.I)) ^ j * Complex.exp (w / n * Complex.I) ^ (n - j) =
      Complex.exp (Complex.I * (1 - 2 * (j : ℂ) / (n : ℂ)) * w) := by
    rw [← exp_natCast_mul, ← exp_natCast_mul, ← Complex.exp_add]
    congr 1; rw [Nat.cast_sub hjn]; field_simp [hn0]; ring
  dsimp [x, y]; rw [mul_pow, mul_pow, superoscCoeff_def, ← hexp]; ring

private lemma norm_cos_sin_rem_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.cos z - 1‖ ≤ ‖z‖ ^ 2 ∧ ‖Complex.sin z - z‖ ≤ ‖z‖ ^ 2 := by
  have h1 : ‖Complex.exp (z * Complex.I) - 1 - z * Complex.I‖ ≤ ‖z‖ ^ 2 := by
    simpa [Complex.norm_I] using Complex.norm_exp_sub_one_sub_id_le (x := z * Complex.I) (by simpa)
  have h2 : ‖Complex.exp (-z * Complex.I) - 1 - (-z * Complex.I)‖ ≤ ‖z‖ ^ 2 := by
    simpa [Complex.norm_I] using Complex.norm_exp_sub_one_sub_id_le (x := -z * Complex.I) (by simpa)
  exact ⟨by
    rw [show Complex.cos z - 1 = ((Complex.exp (z * Complex.I) - 1 - z * Complex.I) +
        (Complex.exp (-z * Complex.I) - 1 - (-z * Complex.I))) / 2 by rw [Complex.cos]; ring,
      norm_div, Complex.norm_ofNat]; linarith [norm_add_le
      (Complex.exp (z * Complex.I) - 1 - z * Complex.I)
      (Complex.exp (-z * Complex.I) - 1 - (-z * Complex.I))], by
    rw [show Complex.sin z - z = ((Complex.exp (-z * Complex.I) - 1 - (-z * Complex.I)) -
        (Complex.exp (z * Complex.I) - 1 - z * Complex.I)) * Complex.I / 2 by
      rw [Complex.sin]; linear_combination -z * Complex.I_sq,
      norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    linarith [norm_sub_le (Complex.exp (-z * Complex.I) - 1 - (-z * Complex.I))
      (Complex.exp (z * Complex.I) - 1 - z * Complex.I)]⟩

private lemma norm_exp_mul_I_le_exp (z : ℂ) : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.norm_exp, Real.exp_le_exp]; exact (Complex.re_le_norm _).trans (by simp)

private lemma norm_cos_add_I_mul_sin_le (a z : ℂ) :
    ‖Complex.cos z + Complex.I * a * Complex.sin z‖ ≤ Real.exp ((2 + 2 * ‖a‖) * ‖z‖) := by
  by_cases hz : ‖z‖ ≤ 1
  · have h1 : ‖Complex.exp (z * Complex.I) - 1‖ ≤ 2 * ‖z‖ := by
      simpa [Complex.norm_I] using Complex.norm_exp_sub_one_le (x := z * Complex.I) (by simpa)
    have h2 : ‖Complex.exp (-z * Complex.I) - 1‖ ≤ 2 * ‖z‖ := by
      simpa [Complex.norm_I] using Complex.norm_exp_sub_one_le (x := -z * Complex.I) (by simpa)
    have hcos : ‖Complex.cos z - 1‖ ≤ 2 * ‖z‖ := by
      rw [show Complex.cos z - 1 = ((Complex.exp (z * Complex.I) - 1) +
          (Complex.exp (-z * Complex.I) - 1)) / 2 by rw [Complex.cos]; ring, norm_div]
      rw [Complex.norm_ofNat]; linarith [norm_add_le
        (Complex.exp (z * Complex.I) - 1) (Complex.exp (-z * Complex.I) - 1)]
    have hsin : ‖Complex.sin z‖ ≤ 2 * ‖z‖ := by
      rw [show Complex.sin z = ((Complex.exp (-z * Complex.I) - 1) -
          (Complex.exp (z * Complex.I) - 1)) * Complex.I / 2 by rw [Complex.sin]; ring,
        norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
      linarith [norm_sub_le (Complex.exp (-z * Complex.I) - 1) (Complex.exp (z * Complex.I) - 1)]
    have hle : ‖Complex.cos z + Complex.I * a * Complex.sin z‖ ≤ 1 + (2 + 2 * ‖a‖) * ‖z‖ := by
      rw [show Complex.cos z + Complex.I * a * Complex.sin z =
          1 + (Complex.cos z - 1) + Complex.I * a * Complex.sin z by ring]
      calc ‖1 + (Complex.cos z - 1) + Complex.I * a * Complex.sin z‖
          ≤ ‖1 + (Complex.cos z - 1)‖ + ‖Complex.I * a * Complex.sin z‖ := norm_add_le _ _
        _ ≤ (‖(1 : ℂ)‖ + ‖Complex.cos z - 1‖) + ‖a‖ * ‖Complex.sin z‖ := by
            gcongr; exacts [norm_add_le _ _, by simp [Complex.norm_I]]
        _ ≤ 1 + (2 + 2 * ‖a‖) * ‖z‖ := by rw [norm_one]; nlinarith [norm_nonneg a]
    exact hle.trans (by linarith [Real.add_one_le_exp ((2 + 2 * ‖a‖) * ‖z‖)])
  · push Not at hz
    have hpos := norm_exp_mul_I_le_exp z
    have hneg : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
      simpa only [norm_neg] using norm_exp_mul_I_le_exp (-z)
    have hcos : ‖Complex.cos z‖ ≤ Real.exp ‖z‖ := by
      rw [Complex.cos, norm_div, Complex.norm_ofNat]
      linarith [norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))]
    have hsin : ‖Complex.sin z‖ ≤ Real.exp ‖z‖ := by
      rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
      linarith [norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))]
    calc ‖Complex.cos z + Complex.I * a * Complex.sin z‖
        ≤ ‖Complex.cos z‖ + ‖a‖ * ‖Complex.sin z‖ :=
          (norm_add_le _ _).trans (by simp [Complex.norm_I])
      _ ≤ (1 + ‖a‖) * Real.exp ‖z‖ := by nlinarith [norm_nonneg a]
      _ ≤ Real.exp ‖a‖ * Real.exp ‖z‖ :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ‖a‖]) (Real.exp_pos _).le
      _ = Real.exp (‖a‖ + ‖z‖) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((2 + 2 * ‖a‖) * ‖z‖) := Real.exp_le_exp.mpr (by nlinarith [norm_nonneg a])

/-- Uniform exponential-type growth estimate for the superoscillating sequence:
for every `n : ℕ` and `a, w : ℂ`, `‖superoscFn n a w‖ ≤ Real.exp ((2 + 2 * ‖a‖) * ‖w‖)`. -/
theorem norm_superoscFn_le (n : ℕ) (a w : ℂ) :
    ‖superoscFn n a w‖ ≤ Real.exp ((2 + 2 * ‖a‖) * ‖w‖) := by
  cases n with
  | zero =>
    have h0 : superoscFn 0 a w = Complex.exp (Complex.I * w) := by
      simp [superoscFn, superoscCoeff_def]
    rw [h0, Complex.norm_exp, Real.exp_le_exp]
    have hre : (Complex.I * w).re ≤ ‖w‖ := (Complex.re_le_norm _).trans (by simp [Complex.norm_I])
    nlinarith [norm_nonneg a, norm_nonneg w]
  | succ k =>
    let n : ℕ := k + 1; have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    rw [superoscFn_eq_pow (Nat.succ_pos k), norm_pow]
    calc ‖Complex.cos (w / (n : ℂ)) + Complex.I * a * Complex.sin (w / (n : ℂ))‖ ^ n
        ≤ (Real.exp ((2 + 2 * ‖a‖) * ‖w / (n : ℂ)‖)) ^ n :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_cos_add_I_mul_sin_le a (w / (n : ℂ))) n
      _ = Real.exp ((2 + 2 * ‖a‖) * ‖w‖) := by
          rw [← Real.exp_natCast_mul, norm_div, Complex.norm_natCast]; congr 1; field_simp [hn.ne']

/-- Every member of the superoscillating sequence belongs to $A_{1, 2 + 2|a|}$. -/
theorem hasExpTypeBound_superoscFn (n : ℕ) (a : ℂ) :
    HasExpTypeBound (2 + 2 * ‖a‖) (superoscFn n a) :=
  (hasExpTypeBound_iff_exists _ _).mpr
    ⟨differentiable_superoscFn n a, 1, fun w ↦ by rw [one_mul]; exact norm_superoscFn_le n a w⟩

private lemma norm_pow_sub_pow_le {u v : ℂ} {M : ℝ} (hM : 0 ≤ M) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    ∀ n : ℕ, ‖u ^ n - v ^ n‖ ≤ (n : ℝ) * M ^ (n - 1) * ‖u - v‖ := by
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ k =>
      have ih' : ‖u ^ (k + 1) - v ^ (k + 1)‖ ≤ ((k + 1 : ℕ) : ℝ) * M ^ k * ‖u - v‖ := by
        simpa only [Nat.add_sub_cancel] using ih
      rw [show u ^ (k + 2) - v ^ (k + 2) =
        u * (u ^ (k + 1) - v ^ (k + 1)) + (u - v) * v ^ (k + 1) by ring]
      calc ‖u * (u ^ (k + 1) - v ^ (k + 1)) + (u - v) * v ^ (k + 1)‖
          ≤ ‖u‖ * ‖u ^ (k + 1) - v ^ (k + 1)‖ + ‖u - v‖ * ‖v‖ ^ (k + 1) := by
            simpa only [norm_mul, norm_pow] using
              norm_add_le (u * (u ^ (k + 1) - v ^ (k + 1))) ((u - v) * v ^ (k + 1))
        _ ≤ M * (((k + 1 : ℕ) : ℝ) * M ^ k * ‖u - v‖) + ‖u - v‖ * M ^ (k + 1) := by gcongr
        _ = ((k + 2 : ℕ) : ℝ) * M ^ (k + 1) * ‖u - v‖ := by push_cast; rw [pow_succ]; ring

private lemma norm_superoscStep_sub_exp_le {a z : ℂ} (hz : ‖z‖ ≤ 1) (haz : ‖a‖ * ‖z‖ ≤ 1) :
    ‖(Complex.cos z + Complex.I * a * Complex.sin z) - Complex.exp (Complex.I * a * z)‖ ≤
      (1 + ‖a‖ + ‖a‖ ^ 2) * ‖z‖ ^ 2 := by
  obtain ⟨hcos, hsin⟩ := norm_cos_sin_rem_le hz
  have hnorm : ‖Complex.I * a * z‖ = ‖a‖ * ‖z‖ := by simp [Complex.norm_I]
  have hexp : ‖Complex.exp (Complex.I * a * z) - 1 - Complex.I * a * z‖ ≤ ‖a‖ ^ 2 * ‖z‖ ^ 2 := by
    simpa only [hnorm, mul_pow] using
      Complex.norm_exp_sub_one_sub_id_le (x := Complex.I * a * z) (by rwa [hnorm])
  rw [show (Complex.cos z + Complex.I * a * Complex.sin z) - Complex.exp (Complex.I * a * z) =
      (Complex.cos z - 1) + Complex.I * a * (Complex.sin z - z) -
        (Complex.exp (Complex.I * a * z) - 1 - Complex.I * a * z) by ring]
  calc ‖(Complex.cos z - 1) + Complex.I * a * (Complex.sin z - z) -
          (Complex.exp (Complex.I * a * z) - 1 - Complex.I * a * z)‖
      ≤ ‖(Complex.cos z - 1) + Complex.I * a * (Complex.sin z - z)‖ +
          ‖Complex.exp (Complex.I * a * z) - 1 - Complex.I * a * z‖ := norm_sub_le _ _
    _ ≤ (‖Complex.cos z - 1‖ + ‖a‖ * ‖Complex.sin z - z‖) +
          ‖Complex.exp (Complex.I * a * z) - 1 - Complex.I * a * z‖ := by
        gcongr; exact (norm_add_le _ _).trans (by simp [Complex.norm_I])
    _ ≤ (1 + ‖a‖ + ‖a‖ ^ 2) * ‖z‖ ^ 2 := by nlinarith [norm_nonneg a]

/-- **Convergence of the canonical superoscillating sequence in $A_1$**: for every `a : ℂ`,
$$F_n(\cdot, a) \longrightarrow e^{i a (\cdot)} \qquad \text{in } A_1 \text{ as } n \to \infty.$$ -/
theorem tendstoInExpType_superoscFn (a : ℂ) :
    TendstoInExpType (fun n w ↦ superoscFn n a w) (fun w ↦ Complex.exp (Complex.I * a * w)) := by
  let B₀ : ℝ := 2 + 2 * ‖a‖; let B : ℝ := 3 + 2 * ‖a‖
  have hB₀_le : B₀ ≤ B := by dsimp [B₀, B]; linarith
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hgB₀ : HasExpTypeBound B₀ (fun w ↦ Complex.exp (Complex.I * a * w)) :=
    hasExpTypeBound_exp_mul (by simp [B₀]; linarith [norm_nonneg a])
  refine ⟨B, hB_pos, hgB₀.mono hB₀_le, fun n ↦ (hasExpTypeBound_superoscFn n a).mono hB₀_le, ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  let R : ℝ := max 1 (Real.log (4 / ε)); have hR_pos : 0 < R := by positivity
  let K : ℝ := Real.exp (B₀ * R) * (1 + ‖a‖ + ‖a‖ ^ 2) * R ^ 2
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((1 + ‖a‖) * R); obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * K / ε)
  refine ⟨max 1 (max N₁ N₂), fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (expTypeNorm_nonneg B _)]
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hnN₁ : (1 + ‖a‖) * R < (n : ℝ) :=
    hN₁.trans_le (Nat.cast_le.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn))
  have hnN₂ : 2 * K / ε < (n : ℝ) :=
    hN₂.trans_le (Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn))
  refine lt_of_le_of_lt (expTypeNorm_le_of_forall fun w ↦ ?_) (half_lt_self hε)
  by_cases hw : ‖w‖ ≤ R
  · let z : ℂ := w / (n : ℂ); have hz_norm : ‖z‖ = ‖w‖ / (n : ℝ) := by simp [z]
    have hz1 : ‖z‖ ≤ 1 := by rw [hz_norm, div_le_one hn_pos]; nlinarith [norm_nonneg a]
    have haz1 : ‖a‖ * ‖z‖ ≤ 1 := by
      rw [hz_norm, mul_div_assoc', div_le_one hn_pos]; nlinarith [norm_nonneg a]
    let u : ℂ := Complex.cos z + Complex.I * a * Complex.sin z
    let v : ℂ := Complex.exp (Complex.I * a * z); let M : ℝ := Real.exp (B₀ * (R / (n : ℝ)))
    have hM1 : 1 ≤ M := Real.one_le_exp (by dsimp [B₀]; positivity)
    have huM : ‖u‖ ≤ M := (norm_cos_add_I_mul_sin_le a z).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by rw [hz_norm]; gcongr) (by positivity)))
    have hvM : ‖v‖ ≤ M := by
      rw [Complex.norm_exp, Real.exp_le_exp]
      have hre : (Complex.I * a * z).re ≤ ‖a‖ * (‖w‖ / (n : ℝ)) :=
        (Complex.re_le_norm _).trans (by simp [Complex.norm_I, hz_norm])
      have hdiv : ‖w‖ / (n : ℝ) ≤ R / (n : ℝ) := by gcongr
      dsimp [B₀]; nlinarith [norm_nonneg a, div_nonneg (norm_nonneg w) hn_pos.le]
    have hpow_v : v ^ n = Complex.exp (Complex.I * a * w) := by
      dsimp [v, z]; rw [← exp_natCast_mul]; congr 1
      field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
    have hMpow : M ^ (n - 1) ≤ Real.exp (B₀ * R) :=
      (pow_le_pow_right₀ hM1 (Nat.sub_le n 1)).trans_eq
        (by rw [← Real.exp_natCast_mul]; congr 1; field_simp [hn_pos.ne'])
    have hdiff_le : ‖superoscFn n a w - Complex.exp (Complex.I * a * w)‖ ≤ ε / 2 := by
      rw [superoscFn_eq_pow hn1, ← hpow_v]
      calc ‖u ^ n - v ^ n‖
          ≤ (n : ℝ) * M ^ (n - 1) * ‖u - v‖ := norm_pow_sub_pow_le (by positivity) huM hvM n
        _ ≤ (n : ℝ) * Real.exp (B₀ * R) * ((1 + ‖a‖ + ‖a‖ ^ 2) * (R / (n : ℝ)) ^ 2) := by
            gcongr; exact (norm_superoscStep_sub_exp_le hz1 haz1).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg z) (by rw [hz_norm]; gcongr) 2) (by positivity))
        _ = K / (n : ℝ) := by dsimp [K]; field_simp [hn_pos.ne']
        _ ≤ ε / 2 := by rw [div_le_div_iff₀ hn_pos zero_lt_two]; linarith [(div_lt_iff₀ hε).mp hnN₂]
    simpa only [Pi.sub_apply] using (mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg w])) (norm_nonneg _)).trans
        (by simpa only [mul_one] using hdiff_le)
  · push Not at hw
    have hg_le : ‖Complex.exp (Complex.I * a * w)‖ ≤ Real.exp (B₀ * ‖w‖) := by
      rw [Complex.norm_exp, Real.exp_le_exp]
      have hre : (Complex.I * a * w).re ≤ ‖a‖ * ‖w‖ :=
        (Complex.re_le_norm _).trans (by simp [Complex.norm_I])
      dsimp [B₀]; nlinarith [norm_nonneg a, norm_nonneg w]
    have hexp_tail : Real.exp (-‖w‖) ≤ ε / 4 :=
      (Real.exp_le_exp.mpr (neg_le_neg ((le_max_right 1 _).trans hw.le))).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hε.ne'])
    have hrew : Real.exp (B₀ * ‖w‖) * Real.exp (-B * ‖w‖) = Real.exp (-‖w‖) := by
      rw [← Real.exp_add]; congr 1; dsimp [B₀, B]; ring
    simp only [Pi.sub_apply]
    calc ‖superoscFn n a w - Complex.exp (Complex.I * a * w)‖ * Real.exp (-B * ‖w‖)
        ≤ (‖superoscFn n a w‖ + ‖Complex.exp (Complex.I * a * w)‖) * Real.exp (-B * ‖w‖) :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.exp_pos _).le
      _ ≤ (Real.exp (B₀ * ‖w‖) + Real.exp (B₀ * ‖w‖)) * Real.exp (-B * ‖w‖) :=
          mul_le_mul_of_nonneg_right
            (add_le_add (norm_superoscFn_le n a w) hg_le) (Real.exp_pos _).le
      _ = 2 * Real.exp (-‖w‖) := by linarith [hrew]
      _ ≤ ε / 2 := by linarith

end SuperoscillatingSequence
end Complex
