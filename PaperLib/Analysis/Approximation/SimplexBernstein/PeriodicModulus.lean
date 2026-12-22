module

public import PaperLib.Analysis.Approximation.Jackson.Basic

import PaperLib.Analysis.Approximation.Jackson.Bernstein
import PaperLib.Analysis.Fourier.Summability.Convergence
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Higher-Order Periodic Moduli of Smoothness and Jackson–Bernstein Equivalence

Under standard Lean axioms, approximation theory infrastructure on `AddCircle T`:
iterated forward differences (`AddCircle.iterDiff`, `AddCircle.iterDiffReal`), $r$-th order
periodic moduli of smoothness (`AddCircle.smoothModulus`, `AddCircle.smoothModulusReal`),
higher-power Fejér kernels and generalized Jackson singular integral operators
(`AddCircle.powerFejerNormConst`, `AddCircle.powerFejerKernel`, `AddCircle.genJacksonOp`),
the direct $r$-th order Jackson theorem (`AddCircle.bestTrigError_le_smoothModulus`), the
Bernstein iterated-difference inequality (`AddCircle.norm_iterDiff_le_of_mem_trigPolySubspace`),
the inverse Bernstein theorem (`AddCircle.smoothModulus_le_of_bestTrigError_rate`), and their
combined Jackson–Bernstein equivalence (`AddCircle.bestTrigError_rate_iff_smoothModulus_rate`).

## Main declarations

* `AddCircle.iterDiff`, `AddCircle.iterDiffReal`, `AddCircle.iterDiff_succ`,
  `AddCircle.iterDiff_const`, `AddCircle.norm_iterDiff_le_of_norm_le`: periodic $r$-th order
  forward differences and basic API.
* `AddCircle.smoothModulus`, `AddCircle.smoothModulusReal`,
  `AddCircle.smoothModulus_le_two_pow_mul_norm`, `AddCircle.smoothModulus_const`,
  `AddCircle.smoothModulus_one_fourier_one_pos`, `AddCircle.smoothModulus_nat_mul_le`,
  `AddCircle.smoothModulus_mul_le`: $r$-th order periodic modulus of smoothness, dilation
  bounds, and nontrivial witnesses.
* `AddCircle.powerFejerNormConst`, `AddCircle.powerFejerKernel`,
  `AddCircle.continuous_powerFejerKernel`, `AddCircle.genJacksonOp`,
  `AddCircle.genJacksonOp_mem_trigPolySubspace`, `AddCircle.genJacksonOp_even`,
  `AddCircle.genJacksonOp_im_eq_zero`, `AddCircle.norm_genJacksonOp_le`,
  `AddCircle.norm_sub_genJacksonOp_le`: higher-power Fejér kernels and generalized Jackson
  singular integral operators.
* `AddCircle.bestTrigError_le_smoothModulus`, `AddCircle.norm_iterDiff_le_of_mem_trigPolySubspace`,
  `AddCircle.smoothModulus_le_of_bestTrigError_rate`,
  `AddCircle.bestTrigError_rate_iff_smoothModulus_rate`: direct $r$-th order Jackson theorem,
  Bernstein iterated-difference inequality, inverse Bernstein theorem, and Jackson–Bernstein
  equivalence.

## References

* Jessica Taylor, *Dice enterprises and polynomial approximation: uniform query tails*,
  arXiv:2610.38964 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate Finset NNReal Real Topology

namespace AddCircle

/-! ### Iterated Forward Differences and $r$-th Order Modulus of Smoothness -/

section IterDiff

variable {T : ℝ}

private lemma norm_neg_one_pow_choose (r j : ℕ) :
    ‖((-1 : ℝ) ^ j * (r.choose j : ℝ) : ℂ)‖ = (r.choose j : ℝ) := by
  rw [show ((-1 : ℝ) ^ j * (r.choose j : ℝ) : ℂ) = (((-1 : ℝ) ^ j * (r.choose j : ℝ) : ℝ) : ℂ) by
    push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg_one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]

private lemma norm_sum_Icc_choose_mul_le (r : ℕ) {g : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ j ∈ Finset.Icc 1 r, ‖g j‖ ≤ M) :
    ‖∑ j ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (j + 1) * (r.choose j : ℝ) : ℂ) * g j‖ ≤
      (2 : ℝ) ^ r * M := by
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_sum (g := fun j ↦ (r.choose j : ℝ) * M) fun j hj ↦ ?_).trans ?_)
  · rw [norm_mul, show ((-1 : ℝ) ^ (j + 1) * (r.choose j : ℝ) : ℂ) =
      -(((-1 : ℝ) ^ j * (r.choose j : ℝ) : ℂ)) by rw [pow_succ]; push_cast; ring,
      norm_neg, norm_neg_one_pow_choose]
    exact mul_le_mul_of_nonneg_left (hg j hj) (Nat.cast_nonneg _)
  · refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (r + 1))
      (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2))
      (fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) hM)).trans_eq ?_
    rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose r

/-- The `r`-th order periodic forward difference `(Δ_h^r f)(x)` on `AddCircle T`. -/
def iterDiff (r : ℕ) (h : ℝ) (f : AddCircle T → ℂ) (x : AddCircle T) : ℂ :=
  ∑ j ∈ Finset.range (r + 1),
    ((-1 : ℝ) ^ j * (r.choose j : ℝ) : ℂ) * f (x + ((j : ℝ) * h : AddCircle T))

/-- Definitional formula for `AddCircle.iterDiff`. -/
theorem iterDiff_def (r : ℕ) (h : ℝ) (f : AddCircle T → ℂ) (x : AddCircle T) :
    iterDiff r h f x = ∑ j ∈ Finset.range (r + 1),
      ((-1 : ℝ) ^ j * (r.choose j : ℝ) : ℂ) * f (x + ((j : ℝ) * h : AddCircle T)) := by rfl

/-- The `r`-th order periodic forward difference on `AddCircle T` for real-valued functions. -/
def iterDiffReal (r : ℕ) (h : ℝ) (f : AddCircle T → ℝ) (x : AddCircle T) : ℝ :=
  ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * (r.choose j : ℝ) * f (x + ((j : ℝ) * h : AddCircle T))

/-- Definitional formula for `AddCircle.iterDiffReal`. -/
theorem iterDiffReal_def (r : ℕ) (h : ℝ) (f : AddCircle T → ℝ) (x : AddCircle T) :
    iterDiffReal r h f x = ∑ j ∈ Finset.range (r + 1),
      (-1 : ℝ) ^ j * (r.choose j : ℝ) * f (x + ((j : ℝ) * h : AddCircle T)) := by rfl

/-- Coercing `iterDiffReal` to `ℂ` agrees with `iterDiff` of the coerced function. -/
theorem ofReal_iterDiffReal (r : ℕ) (h : ℝ) (f : AddCircle T → ℝ) (x : AddCircle T) :
    ((iterDiffReal r h f x : ℝ) : ℂ) = iterDiff r h (fun y ↦ (f y : ℂ)) x := by
  rw [iterDiffReal_def, iterDiff_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl

@[simp, grind =] theorem iterDiff_zero (h : ℝ) (f : AddCircle T → ℂ) (x : AddCircle T) :
    iterDiff 0 h f x = f x := by simp [iterDiff]

@[simp, grind =] theorem iterDiffReal_zero (h : ℝ) (f : AddCircle T → ℝ) (x : AddCircle T) :
    iterDiffReal 0 h f x = f x := by simp [iterDiffReal]

/-- Recurrence `iterDiff (r + 1) h f x = iterDiff r h f x - iterDiff r h f (x + h)`. -/
theorem iterDiff_succ (r : ℕ) (h : ℝ) (f : AddCircle T → ℂ) (x : AddCircle T) :
    iterDiff (r + 1) h f x = iterDiff r h f x - iterDiff r h f (x + (h : AddCircle T)) := by
  have hsh (j : ℕ) : x + (h : AddCircle T) + ((j : ℝ) * h : AddCircle T) =
      x + (((j + 1 : ℕ) : ℝ) * h : AddCircle T) := by
    rw [add_assoc, ← AddCircle.coe_add]; congr 2; push_cast; ring
  rw [iterDiff_def, iterDiff_def, iterDiff_def, Finset.sum_range_succ', Finset.sum_range_succ'
    (f := fun j ↦ ((-1 : ℝ) ^ j * (r.choose j : ℝ) : ℂ) * f (x + ((j : ℝ) * h : AddCircle T)))]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero, zero_mul,
    AddCircle.coe_zero, add_zero, Complex.ofReal_one, one_mul, hsh]
  rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun j ↦
    ((-1 : ℝ) ^ j * (r.choose j : ℝ) : ℂ) * f (x + (((j + 1 : ℕ) : ℝ) * h : AddCircle T))),
    Finset.sum_congr rfl (g := fun j ↦ ((-1 : ℝ) ^ (j + 1) * (r.choose (j + 1) : ℝ) : ℂ) *
      f (x + (((j + 1 : ℕ) : ℝ) * h : AddCircle T)) -
      ((-1 : ℝ) ^ j * (r.choose j : ℝ) : ℂ) * f (x + (((j + 1 : ℕ) : ℝ) * h : AddCircle T)))
      (fun j _ ↦ by rw [Nat.choose_succ_succ]; push_cast; ring),
    Finset.sum_sub_distrib, Nat.choose_self, Nat.choose_self]; push_cast; ring

/-- Additivity of `AddCircle.iterDiff` in the function argument. -/
theorem iterDiff_add (r : ℕ) (h : ℝ) (f g : AddCircle T → ℂ) (x : AddCircle T) :
    iterDiff r h (fun y ↦ f y + g y) x = iterDiff r h f x + iterDiff r h g x := by
  simp only [iterDiff_def, mul_add, Finset.sum_add_distrib]

/-- Subtractivity of `AddCircle.iterDiff` in the function argument. -/
theorem iterDiff_sub (r : ℕ) (h : ℝ) (f g : AddCircle T → ℂ) (x : AddCircle T) :
    iterDiff r h (fun y ↦ f y - g y) x = iterDiff r h f x - iterDiff r h g x := by
  simp only [iterDiff_def, mul_sub, Finset.sum_sub_distrib]

/-- Translation equivariance of `AddCircle.iterDiff`. -/
theorem iterDiff_translate (r : ℕ) (h : ℝ) (a : AddCircle T) (f : AddCircle T → ℂ)
    (x : AddCircle T) : iterDiff r h (fun y ↦ f (y + a)) x = iterDiff r h f (x + a) := by
  simp only [iterDiff_def]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [add_right_comm]

/-- For `1 ≤ r`, `iterDiff r 0 f x = 0`. -/
@[simp, grind =] theorem iterDiff_zero_step {r : ℕ} (hr : 1 ≤ r) (f : AddCircle T → ℂ)
    (x : AddCircle T) : iterDiff r 0 f x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  rw [iterDiff_succ, AddCircle.coe_zero, add_zero, sub_self]

/-- For `1 ≤ r`, any constant function has vanishing `r`-th forward difference. -/
theorem iterDiff_const {r : ℕ} (hr : 1 ≤ r) (h : ℝ) (c : ℂ) (x : AddCircle T) :
    iterDiff r h (fun _ ↦ c) x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr); clear hr
  induction k generalizing x with
  | zero => rw [iterDiff_succ, iterDiff_zero, iterDiff_zero, sub_self]
  | succ m ih => rw [iterDiff_succ, ih x, ih (x + (h : AddCircle T)), sub_self]

/-- Pointwise bound `‖iterDiff r h f x‖ ≤ 2 ^ r * M` when `∀ y, ‖f y‖ ≤ M`. -/
theorem norm_iterDiff_le_of_norm_le (r : ℕ) (h : ℝ) {f : AddCircle T → ℂ} {M : ℝ}
    (hf : ∀ y, ‖f y‖ ≤ M) (x : AddCircle T) : ‖iterDiff r h f x‖ ≤ (2 : ℝ) ^ r * M := by
  rw [iterDiff_def]
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_sum (g := fun j ↦ (r.choose j : ℝ) * M) fun j _ ↦ ?_).trans_eq ?_)
  · rw [norm_mul, norm_neg_one_pow_choose]
    exact mul_le_mul_of_nonneg_left (hf _) (Nat.cast_nonneg _)
  · rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose r

private lemma norm_iterDiff_nat_mul_le (r m : ℕ) (h : ℝ) :
    ∀ (f : AddCircle T → ℂ) (M : ℝ), (∀ y, ‖iterDiff r h f y‖ ≤ M) →
      ∀ x, ‖iterDiff r ((m : ℝ) * h) f x‖ ≤ (m : ℝ) ^ r * M := by
  induction r with
  | zero => intro f M hf x; simpa using hf x
  | succ k ih =>
    intro f M hf x; set g : AddCircle T → ℂ := fun y ↦ f y - f (y + (h : AddCircle T))
    rw [show iterDiff (k + 1) ((m : ℝ) * h) f x =
        ∑ i ∈ Finset.range m, iterDiff k ((m : ℝ) * h) g (x + ((i : ℝ) * h : AddCircle T)) by
      rw [iterDiff_succ, Finset.sum_congr rfl (g := fun i : ℕ ↦
        iterDiff k ((m : ℝ) * h) f (x + ((i : ℝ) * h : AddCircle T)) -
          iterDiff k ((m : ℝ) * h) f (x + (((i + 1 : ℕ) : ℝ) * h : AddCircle T))) (fun i _ ↦ by
        rw [iterDiff_sub, iterDiff_translate, show x + ((i : ℝ) * h : AddCircle T) +
            (h : AddCircle T) = x + (((i + 1 : ℕ) : ℝ) * h : AddCircle T) by
          rw [add_assoc, ← AddCircle.coe_add]; congr 2; push_cast; ring]),
        Finset.sum_range_sub'
          (fun i : ℕ ↦ iterDiff k ((m : ℝ) * h) f (x + ((i : ℝ) * h : AddCircle T))) m]; simp]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ ↦ ih g M (fun y ↦ by
      rw [iterDiff_sub, iterDiff_translate, ← iterDiff_succ]; exact hf y) _).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ']; ring

/-- The `r`-th order periodic **modulus of smoothness** `ω_r(f, t)`. -/
def smoothModulus (r : ℕ) (f : C(AddCircle T, ℂ)) (t : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (h : ℝ) (x : AddCircle T), |h| ≤ max 0 t ∧ v = ‖iterDiff r h f x‖}

/-- Definitional formula for `AddCircle.smoothModulus`. -/
theorem smoothModulus_def (r : ℕ) (f : C(AddCircle T, ℂ)) (t : ℝ) :
    smoothModulus r f t =
      sSup {v : ℝ | ∃ (h : ℝ) (x : AddCircle T), |h| ≤ max 0 t ∧ v = ‖iterDiff r h f x‖} := by rfl

/-- Real-valued `r`-th order periodic modulus of smoothness on `C(AddCircle T, ℝ)`. -/
def smoothModulusReal (r : ℕ) (f : C(AddCircle T, ℝ)) (t : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (h : ℝ) (x : AddCircle T), |h| ≤ max 0 t ∧ v = |iterDiffReal r h f x|}

/-- Definitional formula for `AddCircle.smoothModulusReal`. -/
theorem smoothModulusReal_def (r : ℕ) (f : C(AddCircle T, ℝ)) (t : ℝ) :
    smoothModulusReal r f t =
      sSup {v : ℝ | ∃ (h : ℝ) (x : AddCircle T), |h| ≤ max 0 t ∧ v = |iterDiffReal r h f x|} := by
  rfl

/-- `smoothModulusReal` coincides with `smoothModulus` of the complexified function. -/
theorem smoothModulusReal_eq_smoothModulus (r : ℕ) (f : C(AddCircle T, ℝ)) (t : ℝ) :
    smoothModulusReal r f t =
      smoothModulus r ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩ t := by
  rw [smoothModulusReal_def, smoothModulus_def]; congr 1; ext v
  simp only [Set.mem_ofPred_eq, ContinuousMap.coe_mk]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ by
    rw [← ofReal_iterDiffReal, Complex.norm_real, Real.norm_eq_abs]

/-- Upper-bound characterization of `AddCircle.smoothModulus`. -/
theorem smoothModulus_le (r : ℕ) (f : C(AddCircle T, ℂ)) (t : ℝ) {M : ℝ}
    (hM : ∀ (h : ℝ) (x : AddCircle T), |h| ≤ max 0 t → ‖iterDiff r h f x‖ ≤ M) :
    smoothModulus r f t ≤ M :=
  csSup_le ⟨‖iterDiff r 0 f 0‖, 0, 0, by simp, rfl⟩ (by rintro v ⟨h, x, hh, rfl⟩; exact hM h x hh)

section SmoothModulusAPI
variable [hT : Fact (0 < T)]
private lemma smoothModulus_set_bddAbove (r : ℕ) (f : C(AddCircle T, ℂ)) (t : ℝ) :
    BddAbove {v : ℝ | ∃ (h : ℝ) (x : AddCircle T), |h| ≤ max 0 t ∧ v = ‖iterDiff r h f x‖} :=
  ⟨(2 : ℝ) ^ r * ‖f‖, by
    rintro v ⟨h, x, -, rfl⟩; exact norm_iterDiff_le_of_norm_le r h f.norm_coe_le_norm x⟩

/-- Pointwise bound `‖iterDiff r h f x‖ ≤ smoothModulus r f t` whenever `|h| ≤ max 0 t`. -/
theorem norm_iterDiff_le_smoothModulus (r : ℕ) (f : C(AddCircle T, ℂ)) {t h : ℝ}
    (hh : |h| ≤ max 0 t) (x : AddCircle T) : ‖iterDiff r h f x‖ ≤ smoothModulus r f t :=
  le_csSup (smoothModulus_set_bddAbove r f t) ⟨h, x, hh, rfl⟩

/-- Nonnegativity `0 ≤ smoothModulus r f t`. -/
theorem smoothModulus_nonneg (r : ℕ) (f : C(AddCircle T, ℂ)) (t : ℝ) : 0 ≤ smoothModulus r f t :=
  (norm_nonneg _).trans (norm_iterDiff_le_smoothModulus r f (h := 0) (by simp) 0)

/-- Nonnegativity `0 ≤ smoothModulusReal r f t`. -/
theorem smoothModulusReal_nonneg (r : ℕ) (f : C(AddCircle T, ℝ)) (t : ℝ) :
    0 ≤ smoothModulusReal r f t := by
  rw [smoothModulusReal_eq_smoothModulus]; exact smoothModulus_nonneg _ _ _

/-- Monotonicity of `AddCircle.smoothModulus` in the step bound `t`. -/
theorem smoothModulus_mono (r : ℕ) (f : C(AddCircle T, ℂ)) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    smoothModulus r f t₁ ≤ smoothModulus r f t₂ :=
  smoothModulus_le r f t₁ fun _ x hh ↦
    norm_iterDiff_le_smoothModulus r f (hh.trans (max_le_max_left 0 ht)) x

/-- Uniform bound `smoothModulus r f t ≤ 2 ^ r * ‖f‖`. -/
theorem smoothModulus_le_two_pow_mul_norm (r : ℕ) (f : C(AddCircle T, ℂ)) (t : ℝ) :
    smoothModulus r f t ≤ (2 : ℝ) ^ r * ‖f‖ :=
  smoothModulus_le r f t fun h x _ ↦ norm_iterDiff_le_of_norm_le r h f.norm_coe_le_norm x

/-- Subadditivity of `AddCircle.smoothModulus` in `f`. -/
theorem smoothModulus_add_le (r : ℕ) (f g : C(AddCircle T, ℂ)) (t : ℝ) :
    smoothModulus r (f + g) t ≤ smoothModulus r f t + smoothModulus r g t :=
  smoothModulus_le r (f + g) t fun h x hh ↦ by
    rw [show iterDiff r h (⇑(f + g)) x = iterDiff r h f x + iterDiff r h g x from
      iterDiff_add r h f g x]
    exact (norm_add_le _ _).trans (add_le_add (norm_iterDiff_le_smoothModulus r f hh x)
      (norm_iterDiff_le_smoothModulus r g hh x))

/-- For `1 ≤ r`, `smoothModulus r f 0 = 0`. -/
@[simp, grind =] theorem smoothModulus_zero_right {r : ℕ} (hr : 1 ≤ r) (f : C(AddCircle T, ℂ)) :
    smoothModulus r f 0 = 0 :=
  le_antisymm (smoothModulus_le r f 0 fun h x hh ↦ by
    rw [max_self, abs_nonpos_iff] at hh; simp [hh, iterDiff_zero_step hr])
    (smoothModulus_nonneg r f 0)

/-- Vanishing witness: for `1 ≤ r`, any constant function on `AddCircle T` has zero `r`-th
modulus of smoothness. -/
@[simp, grind =] theorem smoothModulus_const {r : ℕ} (hr : 1 ≤ r) (c : ℂ) (t : ℝ) :
    smoothModulus r (ContinuousMap.const (AddCircle T) c) t = 0 :=
  le_antisymm (smoothModulus_le r _ t fun h x _ ↦ by
    change ‖iterDiff r h (fun _ ↦ c) x‖ ≤ 0; rw [iterDiff_const hr, norm_zero])
    (smoothModulus_nonneg r _ t)

/-- Nontriviality witness: for any `t > 0`, the fundamental Fourier character `fourier 1` on
`AddCircle T` has strictly positive first-order modulus of smoothness. -/
theorem smoothModulus_one_fourier_one_pos {t : ℝ} (ht : 0 < t) :
    0 < smoothModulus (T := T) 1 (fourier 1) t := by
  have hT_pos := hT.out; set h : ℝ := min t (T / 2)
  have hh_pos : 0 < h := lt_min ht (half_pos hT_pos)
  have hh_le : |h| ≤ max 0 t := by
    rw [abs_of_pos hh_pos, max_eq_right ht.le]; exact min_le_left t (T / 2)
  have hne : iterDiff 1 h (fourier (T := T) 1) 0 ≠ 0 := by
    rw [iterDiff_succ, iterDiff_zero, iterDiff_zero, zero_add, fourier_eval_zero,
      fourier_coe_apply, sub_ne_zero]; intro h1
    have hexp : Complex.exp (((h / T : ℝ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
      rw [← h1.symm]; congr 1; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hT_pos.ne']
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
    have hreal : h / T = (n : ℝ) := by
      exact_mod_cast mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := hreal ▸ div_pos hh_pos hT_pos
    have hn_le : (n : ℝ) ≤ 1 / 2 := by
      rw [← hreal, div_le_iff₀ hT_pos]; linarith [min_le_right t (T / 2)]
    linarith [show (1 : ℝ) ≤ (n : ℝ) by
      exact_mod_cast Int.add_one_le_of_lt (by exact_mod_cast hn_pos : (0 : ℤ) < n)]
  exact (norm_pos_iff.mpr hne).trans_le (norm_iterDiff_le_smoothModulus 1 (fourier 1) hh_le 0)

/-- Natural-number dilation bound `smoothModulus r f (m * t) ≤ m ^ r * smoothModulus r f t`. -/
theorem smoothModulus_nat_mul_le (r m : ℕ) (f : C(AddCircle T, ℂ)) {t : ℝ} (ht : 0 ≤ t) :
    smoothModulus r f ((m : ℝ) * t) ≤ (m : ℝ) ^ r * smoothModulus r f t := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · simpa using smoothModulus_mono 0 f ht
    · simp [smoothModulus_zero_right hr, zero_pow (Nat.ne_of_gt hr)]
  · have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    refine smoothModulus_le r f ((m : ℝ) * t) fun h x hh ↦ ?_
    rw [max_eq_right (mul_nonneg hm_pos.le ht)] at hh
    have hh' : |h / m| ≤ max 0 t := by
      rw [max_eq_right ht, abs_div, abs_of_pos hm_pos]
      exact (div_le_iff₀ hm_pos).mpr (by linarith)
    rw [show h = (m : ℝ) * (h / m) from (mul_div_cancel₀ h hm_pos.ne').symm]
    exact norm_iterDiff_nat_mul_le r m (h / m) f (smoothModulus r f t)
      (fun y ↦ norm_iterDiff_le_smoothModulus r f hh' y) x

/-- Real-scale dilation bound `smoothModulus r f (lam * t) ≤ (1 + lam) ^ r * smoothModulus r f t`.
-/
theorem smoothModulus_mul_le (r : ℕ) (f : C(AddCircle T, ℂ)) {lam t : ℝ} (hlam : 0 ≤ lam)
    (ht : 0 ≤ t) : smoothModulus r f (lam * t) ≤ (1 + lam) ^ r * smoothModulus r f t :=
  (smoothModulus_mono r f (mul_le_mul_of_nonneg_right
    (by push_cast; exact (Nat.lt_floor_add_one lam).le : lam ≤ ((⌊lam⌋₊ + 1 : ℕ) : ℝ)) ht)).trans
    ((smoothModulus_nat_mul_le r (⌊lam⌋₊ + 1) f ht).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by push_cast; linarith [Nat.floor_le hlam]) r)
      (smoothModulus_nonneg r f t)))

end SmoothModulusAPI

private lemma re_circleFejerKernel_le_m (m : ℕ) (u : AddCircle T) :
    (circleFejerKernel (T := T) m u).re ≤ m := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  have h0 := congrArg Complex.re (circleFejerKernel_zero_right (T := T) m)
  rw [circleFejerKernel_def] at h0
  simp only [fourier_eval_zero, mul_one, ← Complex.ofReal_sum, Complex.ofReal_re,
    Complex.natCast_re] at h0
  refine (Complex.re_le_norm _).trans ?_; rw [circleFejerKernel_def]
  refine (norm_sum_le _ _).trans_eq ((Finset.sum_congr rfl fun k hk ↦ ?_).trans h0)
  rw [Finset.mem_Ioo] at hk
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hm_pos).mpr
    (abs_le.mpr ⟨by exact_mod_cast hk.1.le, by exact_mod_cast hk.2.le⟩))), fourier_apply,
    Circle.norm_coe, mul_one]

private lemma translate_mem_trigPolySubspace {N : ℕ} {P : C(AddCircle T, ℂ)}
    (hP : P ∈ trigPolySubspace T N) (a : AddCircle T) :
    (⟨fun x ↦ P (x + a), P.continuous.comp (continuous_id.add continuous_const)⟩ :
      C(AddCircle T, ℂ)) ∈ trigPolySubspace T N := by
  rw [trigPolySubspace_def] at hP
  induction hP using Submodule.span_induction with
  | mem _ hg =>
    rcases hg with ⟨k, hk, rfl⟩; rw [Finset.mem_coe, Finset.mem_Icc] at hk
    rw [show (⟨fun x ↦ fourier (T := T) k (x + a), _⟩ : C(AddCircle T, ℂ)) =
        fourier (T := T) k a • fourier (T := T) k by
      ext x; simp only [ContinuousMap.coe_mk, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [← TauCeti.fourierAddChar_apply, AddChar.map_add_eq_mul, TauCeti.fourierAddChar_apply,
        TauCeti.fourierAddChar_apply, mul_comm]]
    exact Submodule.smul_mem _ _ (fourier_mem_trigPolySubspace (abs_le.mpr hk))
  | zero => exact (trigPolySubspace T N).zero_mem
  | add _ _ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih => exact Submodule.smul_mem _ c ih

private lemma continuous_iterDiff (r : ℕ) (h : ℝ) (P : C(AddCircle T, ℂ)) :
    Continuous fun x : AddCircle T ↦ iterDiff r h P x := by unfold iterDiff; fun_prop

private lemma iterDiff_mem_trigPolySubspace {N : ℕ} {P : C(AddCircle T, ℂ)}
    (hP : P ∈ trigPolySubspace T N) (r : ℕ) (h : ℝ) :
    (⟨fun x ↦ iterDiff r h P x, continuous_iterDiff r h P⟩ : C(AddCircle T, ℂ)) ∈
      trigPolySubspace T N := by
  rw [show (⟨fun x ↦ iterDiff r h P x, continuous_iterDiff r h P⟩ : C(AddCircle T, ℂ)) =
      ∑ j ∈ Finset.range (r + 1), ((-1 : ℝ) ^ j * (r.choose j : ℝ) : ℂ) •
        (⟨fun x ↦ P (x + ((j : ℝ) * h : AddCircle T)),
          P.continuous.comp (continuous_id.add continuous_const)⟩ : C(AddCircle T, ℂ)) by
    ext x; simp [iterDiff_def]]
  exact Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (translate_mem_trigPolySubspace hP _)
end IterDiff

/-! ### Higher-Power Fejér Kernel, Moments, and Generalized Jackson Operator -/

section JacksonBernstein

/-- Normalization constant `∫_{AddCircle T} (F_m(u).re)^p ∂haarAddCircle`. -/
def powerFejerNormConst (T : ℝ) [Fact (0 < T)] (m p : ℕ) : ℝ :=
  ∫ u : AddCircle T, (circleFejerKernel (T := T) m u).re ^ p ∂haarAddCircle

variable {T : ℝ} [hT : Fact (0 < T)]

/-- Definitional formula for `AddCircle.powerFejerNormConst`. -/
theorem powerFejerNormConst_def (m p : ℕ) : powerFejerNormConst T m p =
    ∫ u : AddCircle T, (circleFejerKernel (T := T) m u).re ^ p ∂haarAddCircle := by rfl

/-- Normalized `p`-th power Fejér kernel `K_{m,p}(u) = c_{m,p}⁻¹ * (F_m(u))^p`. -/
def powerFejerKernel (m p : ℕ) (u : AddCircle T) : ℂ :=
  if m = 0 then 0 else ((powerFejerNormConst T m p)⁻¹ : ℂ) * (circleFejerKernel m u) ^ p

/-- Definitional formula for `AddCircle.powerFejerKernel`. -/
theorem powerFejerKernel_def (m p : ℕ) (u : AddCircle T) : powerFejerKernel (T := T) m p u =
    if m = 0 then 0 else ((powerFejerNormConst T m p)⁻¹ : ℂ) * (circleFejerKernel m u) ^ p := by
  rfl

private lemma integral_even_addCircle (g : AddCircle T → ℝ) (hg : Continuous g)
    (heven : ∀ u, g (-u) = g u) :
    ∫ u : AddCircle T, g u ∂haarAddCircle =
      2 * T⁻¹ * ∫ x in (0 : ℝ)..(T / 2), g (x : AddCircle T) := by
  have hcr : Continuous fun x : ℝ ↦ g (x : AddCircle T) := hg.comp (AddCircle.continuous_mk' T)
  rw [AddCircle.integral_haarAddCircle, smul_eq_mul,
    ← AddCircle.intervalIntegral_preimage T (-(T / 2)) g, show -(T / 2) + T = T / 2 by ring,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcr.intervalIntegrable (-(T / 2)) 0) (hcr.intervalIntegrable 0 (T / 2))]
  have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T / 2)
    (fun x : ℝ ↦ g (x : AddCircle T)); simp only [neg_zero] at hneg
  rw [show (∫ x in (-(T / 2))..(0 : ℝ), g (x : AddCircle T)) =
      ∫ x in (0 : ℝ)..(T / 2), g (x : AddCircle T) by
    rw [← hneg]; exact intervalIntegral.integral_congr fun x _ ↦ by rw [AddCircle.coe_neg, heven]]
  ring

private lemma re_circleFejerKernel_ge_on_small {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ T / (2 * (m : ℝ))) :
    (4 / Real.pi ^ 2) * (m : ℝ) ≤ (circleFejerKernel (T := T) m (x : AddCircle T)).re := by
  have hT_pos := hT.out; have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rw [AddCircle.coe_zero, circleFejerKernel_zero_right, Complex.natCast_re]
    nlinarith [(div_le_one (sq_pos_of_pos Real.pi_pos)).mpr
      (by nlinarith [Real.pi_gt_three] : (4 : ℝ) ≤ Real.pi ^ 2)]
  · have hmx_le : (m : ℝ) * Real.pi * x / T ≤ Real.pi / 2 := by
      rw [div_le_iff₀ hT_pos]; nlinarith [Real.pi_pos, (le_div_iff₀ (by positivity)).mp hx]
    have h1 : Real.pi * x ≤ (m : ℝ) * Real.pi * x := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      simpa [one_mul, mul_assoc] using
        mul_le_mul_of_nonneg_right hm1 (mul_nonneg Real.pi_pos.le hx_pos.le)
    have hx_le_half : Real.pi * x / T ≤ Real.pi / 2 :=
      (div_le_div_of_nonneg_right h1 hT_pos.le).trans hmx_le
    have hsin_pos : 0 < Real.sin (Real.pi * x / T) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hjordan : 2 * (m : ℝ) * x / T ≤ Real.sin ((m : ℝ) * Real.pi * x / T) := by
      simpa [show 2 / Real.pi * ((m : ℝ) * Real.pi * x / T) = 2 * (m : ℝ) * x / T by
        field_simp [Real.pi_ne_zero]] using Real.mul_le_sin (by positivity) hmx_le
    have hquot : 2 * (m : ℝ) / Real.pi ≤
        Real.sin ((m : ℝ) * Real.pi * x / T) / Real.sin (Real.pi * x / T) := by
      rw [show 2 * (m : ℝ) / Real.pi = (2 * (m : ℝ) * x / T) / (Real.pi * x / T) by
        field_simp [hT_pos.ne', hx_pos.ne']]
      exact div_le_div₀ (le_trans (by positivity) hjordan) hjordan hsin_pos
        (Real.sin_le (by positivity))
    rw [circleFejerKernel_coe_of_sin_ne_zero hm hsin_pos.ne', Complex.ofReal_re]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hquot 2) (inv_nonneg.mpr hm_pos.le))
    field_simp [hm_pos.ne', Real.pi_ne_zero]; ring_nf; exact le_rfl

private lemma powerFejerNormConst_ge {m p : ℕ} (hm : 1 ≤ m) :
    (4 / Real.pi ^ 2) ^ p * (m : ℝ) ^ (p - 1) ≤ powerFejerNormConst T m p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp; · simp [powerFejerNormConst]
  have hT_pos := hT.out; have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  set g : AddCircle T → ℝ := fun u ↦ (circleFejerKernel (T := T) m u).re ^ p
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  rw [powerFejerNormConst_def, integral_even_addCircle g hg_cont
    (fun u ↦ by dsimp only [g]; rw [circleFejerKernel_neg])]
  set δ : ℝ := T / (2 * (m : ℝ)); have hδ_pos : 0 < δ := by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hδ_le : δ ≤ T / 2 := div_le_div_of_nonneg_left hT_pos.le zero_lt_two (by linarith)
  have hcr : Continuous fun x : ℝ ↦ g (x : AddCircle T) := hg_cont.comp (AddCircle.continuous_mk' T)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcr.intervalIntegrable 0 δ) (hcr.intervalIntegrable δ (T / 2))]
  have hpart2 : 0 ≤ ∫ x in δ..(T / 2), g (x : AddCircle T) :=
    intervalIntegral.integral_nonneg hδ_le fun _ _ ↦ pow_nonneg (circleFejerKernel_re_nonneg m _) p
  have hpart1 : δ * ((4 / Real.pi ^ 2) * (m : ℝ)) ^ p ≤ ∫ x in (0 : ℝ)..δ, g (x : AddCircle T) := by
    rw [show δ * ((4 / Real.pi ^ 2) * (m : ℝ)) ^ p =
      ∫ _x in (0 : ℝ)..δ, ((4 / Real.pi ^ 2) * (m : ℝ)) ^ p by simp [smul_eq_mul]]
    exact intervalIntegral.integral_mono_on hδ_pos.le intervalIntegrable_const
      (hcr.intervalIntegrable 0 δ) fun x hx ↦
      pow_le_pow_left₀ (by positivity) (re_circleFejerKernel_ge_on_small hm hx.1 hx.2) p
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (by linarith :
    δ * ((4 / Real.pi ^ 2) * (m : ℝ)) ^ p ≤ (∫ x in (0 : ℝ)..δ, g (x : AddCircle T)) +
      ∫ x in δ..(T / 2), g (x : AddCircle T)) (by positivity : (0 : ℝ) ≤ 2 * T⁻¹))
  rw [mul_pow, show (m : ℝ) ^ p = (m : ℝ) * (m : ℝ) ^ (p - 1) by
    conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ']]
  dsimp only [δ]; field_simp [hT_pos.ne', hm_pos.ne']; exact le_rfl

private lemma powerFejerNormConst_pos {m p : ℕ} (hm : 1 ≤ m) : 0 < powerFejerNormConst T m p := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  exact lt_of_lt_of_le (by positivity) (powerFejerNormConst_ge (T := T) (p := p) hm)

/-- Continuity of the normalized `p`-th power Fejér kernel `AddCircle.powerFejerKernel`. -/
@[fun_prop] theorem continuous_powerFejerKernel (m p : ℕ) :
    Continuous (powerFejerKernel (T := T) m p) := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [show powerFejerKernel (T := T) 0 p = 0 by ext u; simp [powerFejerKernel]]; fun_prop
  · rw [show powerFejerKernel (T := T) m p =
        fun u ↦ ((powerFejerNormConst T m p)⁻¹ : ℂ) * (circleFejerKernel m u) ^ p by
      ext u; simp [powerFejerKernel, hm]]
    exact continuous_const.mul ((continuous_circleFejerKernel m).pow p)

private lemma powerFejerKernel_neg (m p : ℕ) (u : AddCircle T) :
    powerFejerKernel (T := T) m p (-u) = powerFejerKernel (T := T) m p u := by
  simp [powerFejerKernel, circleFejerKernel_neg]

private lemma powerFejerKernel_im (m p : ℕ) (u : AddCircle T) :
    (powerFejerKernel (T := T) m p u).im = 0 := by
  rcases eq_or_ne m 0 with rfl | hm; · simp [powerFejerKernel]
  simp only [powerFejerKernel, hm, ↓reduceIte]
  rw [← ofReal_re_circleFejerKernel m u, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_im]

private lemma powerFejerKernel_re_eq {m p : ℕ} (hm : 1 ≤ m) (u : AddCircle T) :
    (powerFejerKernel (T := T) m p u).re =
      (powerFejerNormConst T m p)⁻¹ * (circleFejerKernel (T := T) m u).re ^ p := by
  simp only [powerFejerKernel, Nat.ne_of_gt hm, ↓reduceIte]
  conv_lhs => rw [← ofReal_re_circleFejerKernel m u]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma powerFejerKernel_re_nonneg (m p : ℕ) (u : AddCircle T) :
    0 ≤ (powerFejerKernel (T := T) m p u).re := by
  rcases eq_or_ne m 0 with rfl | hm; · simp [powerFejerKernel]
  have hm1 := Nat.one_le_iff_ne_zero.mpr hm
  rw [powerFejerKernel_re_eq hm1]
  exact mul_nonneg (inv_nonneg.mpr (powerFejerNormConst_pos (T := T) (p := p) hm1).le)
    (pow_nonneg (circleFejerKernel_re_nonneg m u) p)

private lemma norm_powerFejerKernel (m p : ℕ) (u : AddCircle T) :
    ‖powerFejerKernel (T := T) m p u‖ = (powerFejerKernel (T := T) m p u).re := by
  have heq : ((powerFejerKernel (T := T) m p u).re : ℂ) = powerFejerKernel (T := T) m p u :=
    Complex.ext rfl (powerFejerKernel_im m p u).symm
  conv_lhs => rw [← heq]
  rw [Complex.norm_real, Real.norm_of_nonneg (powerFejerKernel_re_nonneg m p u)]

private lemma integral_re_powerFejerKernel {m p : ℕ} (hm : 1 ≤ m) :
    ∫ u : AddCircle T, (powerFejerKernel (T := T) m p u).re ∂haarAddCircle = 1 := by
  simp_rw [powerFejerKernel_re_eq hm]
  rw [integral_const_mul, ← powerFejerNormConst_def,
    inv_mul_cancel₀ (powerFejerNormConst_pos (T := T) hm).ne']

private lemma integral_powerFejerKernel {m p : ℕ} (hm : 1 ≤ m) :
    ∫ u : AddCircle T, powerFejerKernel (T := T) m p u ∂haarAddCircle = 1 := by
  have hint : Integrable (powerFejerKernel (T := T) m p) haarAddCircle :=
    (continuous_powerFejerKernel m p).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine Complex.ext ?_ ?_
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    exact integral_re_powerFejerKernel hm
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]; simp [powerFejerKernel_im]

private lemma powerFejerKernel_mem_trigPolySubspace {m p : ℕ} (hm : 1 ≤ m) :
    (⟨powerFejerKernel (T := T) m p, continuous_powerFejerKernel m p⟩ : C(AddCircle T, ℂ)) ∈
      trigPolySubspace T (p * (m - 1)) := by
  set F : C(AddCircle T, ℂ) := ⟨circleFejerKernel m, continuous_circleFejerKernel m⟩
  have hpow : ∀ q : ℕ, F ^ q ∈ trigPolySubspace T (q * (m - 1)) := fun q ↦ by
    induction q with
    | zero => simpa using one_mem_trigPolySubspace T 0
    | succ k ih =>
      rw [pow_succ, show (k + 1) * (m - 1) = k * (m - 1) + (m - 1) by ring]
      exact mul_mem_trigPolySubspace ih (circleFejerKernel_mem_trigPolySubspace hm)
  rw [show (⟨powerFejerKernel (T := T) m p, continuous_powerFejerKernel m p⟩ : C(AddCircle T, ℂ)) =
      ((powerFejerNormConst T m p)⁻¹ : ℂ) • (F ^ p) by
    ext u; simp [F, powerFejerKernel, Nat.ne_of_gt hm]]
  exact Submodule.smul_mem _ _ (hpow p)

private lemma integral_dist_pow_mul_powerFejerKernel_le {m r p : ℕ} (hm : 1 ≤ m)
    (hp : r + 2 ≤ 2 * p) :
    ∫ u : AddCircle T, dist u 0 ^ r * (powerFejerKernel (T := T) m p u).re ∂haarAddCircle ≤
      2 * (Real.pi ^ 2 / 4) ^ p * (T / (m : ℝ)) ^ r := by
  have hT_pos := hT.out; have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hp_pos : 1 ≤ p := by omega
  set g : AddCircle T → ℝ := fun u ↦ dist u 0 ^ r * (circleFejerKernel (T := T) m u).re ^ p
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hnum_le : ∫ u : AddCircle T, g u ∂haarAddCircle ≤
      2 * T ^ r * (m : ℝ) ^ (p - 1) / (m : ℝ) ^ r := by
    rw [integral_even_addCircle g hg_cont (fun u ↦ by
      dsimp only [g]; rw [dist_zero_right, dist_zero_right, norm_neg, circleFejerKernel_neg])]
    set δ : ℝ := T / (2 * (m : ℝ)); have hδ_pos : 0 < δ := by positivity
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hδ_le : δ ≤ T / 2 := div_le_div_of_nonneg_left hT_pos.le zero_lt_two (by linarith)
    have hcr : Continuous fun x : ℝ ↦ g (x : AddCircle T) :=
      hg_cont.comp (AddCircle.continuous_mk' T)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcr.intervalIntegrable 0 δ) (hcr.intervalIntegrable δ (T / 2))]
    have hnorm_eq {x : ℝ} (hx0 : 0 ≤ x) (hxT : x ≤ T / 2) : dist (x : AddCircle T) 0 = x := by
      rw [dist_zero_right, (norm_coe_eq_abs_iff (p := T) hT_pos.ne').mpr
        (by rw [abs_of_nonneg hx0, abs_of_pos hT_pos]; exact hxT), abs_of_nonneg hx0]
    have hpart1 : ∫ x in (0 : ℝ)..δ, g (x : AddCircle T) ≤
        (m : ℝ) ^ p * (δ ^ (r + 1) / ((r : ℝ) + 1)) := by
      refine (intervalIntegral.integral_mono_on hδ_pos.le (hcr.intervalIntegrable 0 δ)
        (Continuous.intervalIntegrable (by fun_prop) 0 δ :
          IntervalIntegrable (fun x : ℝ ↦ (m : ℝ) ^ p * x ^ r) volume 0 δ) fun x hx ↦ ?_).trans_eq
        (by rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num)
      dsimp only [g]; rw [hnorm_eq hx.1 (hx.2.trans hδ_le), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (circleFejerKernel_re_nonneg m _) (re_circleFejerKernel_le_m m _) p)
        (pow_nonneg hx.1 r)
    set k : ℕ := 2 * p - r - 1
    have hk1 : 1 ≤ k := by omega
    have hk_eq : 2 * p = r + k + 1 := by omega
    have hpart2 : ∫ x in δ..(T / 2), g (x : AddCircle T) ≤
        (T ^ 2 / (4 * (m : ℝ))) ^ p * (δ ^ (-(k : ℤ)) / (k : ℝ)) := by
      have hinv : ContinuousOn (fun x : ℝ ↦ x ^ (-((k + 1 : ℕ) : ℤ))) (Set.uIcc δ (T / 2)) := by
        rw [Set.uIcc_of_le hδ_le]; exact (continuousOn_zpow₀ _).mono fun x hx ↦
          Set.mem_compl_singleton_iff.mpr (lt_of_lt_of_le hδ_pos hx.1).ne'
      have hle_on : ∀ x ∈ Set.Icc δ (T / 2), g (x : AddCircle T) ≤
          (T ^ 2 / (4 * (m : ℝ))) ^ p * x ^ (-((k + 1 : ℕ) : ℤ)) := fun x hx ↦ by
        have hx_pos : 0 < x := lt_of_lt_of_le hδ_pos hx.1; dsimp only [g]
        rw [hnorm_eq hx_pos.le hx.2]
        have hjordan := Real.mul_le_sin (by positivity) ((div_le_iff₀ hT_pos).mpr
          ((mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le).trans_eq (by ring)))
        rw [show 2 / Real.pi * (Real.pi * x / T) = 2 * x / T by field_simp [Real.pi_ne_zero]]
          at hjordan
        have hsin_pos : 0 < Real.sin (Real.pi * x / T) := lt_of_lt_of_le (by positivity) hjordan
        have hfej : (circleFejerKernel (T := T) m (x : AddCircle T)).re ≤
            T ^ 2 / (4 * (m : ℝ) * x ^ 2) := by
          rw [circleFejerKernel_coe_of_sin_ne_zero hm hsin_pos.ne', Complex.ofReal_re, div_pow]
          refine (mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_one (Real.sin_sq_le_one _)
            (by positivity) (pow_le_pow_left₀ (by positivity) hjordan 2))
            (by positivity)).trans_eq ?_
          field_simp [hT_pos.ne', hm_pos.ne', hx_pos.ne']; ring
        refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (circleFejerKernel_re_nonneg m _)
          hfej p) (pow_nonneg hx_pos.le r)).trans_eq ?_
        rw [show T ^ 2 / (4 * (m : ℝ) * x ^ 2) = (T ^ 2 / (4 * (m : ℝ))) / x ^ 2 by ring, div_pow,
          ← pow_mul, show 2 * p = r + (k + 1) by omega, pow_add, zpow_neg, zpow_natCast]
        field_simp [hx_pos.ne']
      have h0_not : (0 : ℝ) ∉ Set.uIcc δ (T / 2) := by
        rw [Set.uIcc_of_le hδ_le]; rintro ⟨h1, _⟩; linarith
      refine (intervalIntegral.integral_mono_on hδ_le (hcr.intervalIntegrable δ (T / 2))
        ((hinv.const_mul _).intervalIntegrable (μ := volume)) hle_on).trans ?_
      rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by omega, h0_not⟩),
        show (-((k + 1 : ℕ) : ℤ) + 1) = -(k : ℤ) by omega,
        show (((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) + 1) = -(k : ℝ) by push_cast; ring,
        show ((T / 2) ^ (-(k : ℤ)) - δ ^ (-(k : ℤ))) / -(k : ℝ) =
          (δ ^ (-(k : ℤ)) - (T / 2) ^ (-(k : ℤ))) / (k : ℝ) by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (sub_le_self _ (zpow_nonneg (by positivity) _)) (Nat.cast_nonneg k)) (by positivity)
    have h2r_le : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ one_le_two
    have h1_bound : 2 * T⁻¹ * ((m : ℝ) ^ p * (δ ^ (r + 1) / ((r : ℝ) + 1))) ≤
        T ^ r * (m : ℝ) ^ (p - 1) / (m : ℝ) ^ r := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (div_le_self (pow_nonneg hδ_pos.le _) (by linarith [Nat.cast_nonneg (α := ℝ) r]))
        (by positivity)) (by positivity)).trans ?_
      dsimp only [δ]; rw [div_pow, mul_pow, pow_succ, pow_succ, pow_succ,
        show (m : ℝ) ^ p = (m : ℝ) ^ (p - 1) * (m : ℝ) by
          conv_lhs => rw [← Nat.sub_add_cancel hp_pos, pow_succ],
        show 2 * T⁻¹ * ((m : ℝ) ^ (p - 1) * (m : ℝ) *
            (T ^ r * T / ((2 : ℝ) ^ r * 2 * ((m : ℝ) ^ r * (m : ℝ))))) =
          (T ^ r * (m : ℝ) ^ (p - 1) / (m : ℝ) ^ r) / (2 : ℝ) ^ r by
          field_simp [hT_pos.ne', hm_pos.ne']]
      exact div_le_self (by positivity) h2r_le
    have h2_bound : 2 * T⁻¹ * ((T ^ 2 / (4 * (m : ℝ))) ^ p * (δ ^ (-(k : ℤ)) / (k : ℝ))) ≤
        T ^ r * (m : ℝ) ^ (p - 1) / (m : ℝ) ^ r := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (div_le_self (zpow_nonneg hδ_pos.le _) (by exact_mod_cast hk1))
        (by positivity)) (by positivity)).trans ?_
      dsimp only [δ]; rw [zpow_neg, zpow_natCast, ← inv_pow, inv_div, div_pow, mul_pow, div_pow,
        mul_pow, ← pow_mul, show (4 : ℝ) ^ p = (2 : ℝ) ^ (2 * p) by rw [pow_mul]; norm_num,
        show T ^ (2 * p) = T ^ r * T ^ k * T by rw [hk_eq, pow_succ, pow_add],
        show (2 : ℝ) ^ (2 * p) = (2 : ℝ) ^ r * (2 : ℝ) ^ k * 2 by rw [hk_eq, pow_succ, pow_add],
        show (m : ℝ) ^ k = (m : ℝ) ^ (p - 1) * (m : ℝ) ^ p / (m : ℝ) ^ r by
          rw [eq_div_iff (pow_ne_zero r hm_pos.ne'), ← pow_add, ← pow_add]; congr 1; omega,
        show 2 * T⁻¹ * (T ^ r * T ^ k * T / ((2 : ℝ) ^ r * (2 : ℝ) ^ k * 2 * (m : ℝ) ^ p) *
            ((2 : ℝ) ^ k * ((m : ℝ) ^ (p - 1) * (m : ℝ) ^ p / (m : ℝ) ^ r) / T ^ k)) =
          (T ^ r * (m : ℝ) ^ (p - 1) / (m : ℝ) ^ r) / (2 : ℝ) ^ r by
          field_simp [hT_pos.ne', hm_pos.ne']]
      exact div_le_self (by positivity) h2r_le
    have hsum := mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2)
      (by positivity : (0 : ℝ) ≤ 2 * T⁻¹)
    rw [mul_add] at hsum; linarith [show 2 * T ^ r * (m : ℝ) ^ (p - 1) / (m : ℝ) ^ r =
      T ^ r * (m : ℝ) ^ (p - 1) / (m : ℝ) ^ r + T ^ r * (m : ℝ) ^ (p - 1) / (m : ℝ) ^ r by ring]
  simp_rw [powerFejerKernel_re_eq hm, show ∀ u : AddCircle T, dist u 0 ^ r *
    ((powerFejerNormConst T m p)⁻¹ * (circleFejerKernel (T := T) m u).re ^ p) =
    (powerFejerNormConst T m p)⁻¹ * g u from fun u ↦ by dsimp only [g]; ring]
  rw [integral_const_mul]
  have hc_pos := powerFejerNormConst_pos (T := T) (p := p) hm
  refine (mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr hc_pos.le)).trans ?_
  rw [inv_mul_le_iff₀ hc_pos]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (powerFejerNormConst_ge (T := T) (p := p) hm)
    (by positivity))
  have hpi4 : (4 / Real.pi ^ 2) ^ p * (Real.pi ^ 2 / 4) ^ p = 1 := by
    rw [← mul_pow, show (4 / Real.pi ^ 2) * (Real.pi ^ 2 / 4) = 1 by
      field_simp [Real.pi_ne_zero], one_pow]
  rw [div_pow (T : ℝ)]
  linear_combination 2 * T ^ r * (m : ℝ) ^ (p - 1) / (m : ℝ) ^ r * hpi4.symm

/-- Generalized Jackson singular integral operator `Q_{m, r, p} f` on `C(AddCircle T, ℂ)`. -/
def genJacksonOp (m r p : ℕ) (f : C(AddCircle T, ℂ)) : C(AddCircle T, ℂ) where
  toFun x := ∫ u : AddCircle T, powerFejerKernel (T := T) m p u *
    (∑ j ∈ Finset.Icc 1 r,
      ((-1 : ℝ) ^ (j + 1) * (r.choose j : ℝ) : ℂ) * f (x + j • u)) ∂haarAddCircle
  continuous_toFun := by
    set K : C(AddCircle T, ℂ) := ⟨powerFejerKernel (T := T) m p, continuous_powerFejerKernel m p⟩
    refine continuous_of_dominated (bound := fun _ ↦ ‖K‖ * ((2 : ℝ) ^ r * ‖f‖))
      (fun x ↦ (by fun_prop : Continuous fun u : AddCircle T ↦ powerFejerKernel (T := T) m p u *
        ∑ j ∈ Finset.Icc 1 r,
          ((-1 : ℝ) ^ (j + 1) * (r.choose j : ℝ) : ℂ) * f (x + j • u)).aestronglyMeasurable)
      (fun x ↦ Eventually.of_forall fun u ↦ by
        rw [norm_mul]
        exact mul_le_mul (K.norm_coe_le_norm u)
          (norm_sum_Icc_choose_mul_le r (norm_nonneg f) fun _ _ ↦ f.norm_coe_le_norm _)
          (norm_nonneg _) (norm_nonneg K))
      (integrable_const _) (Eventually.of_forall fun u ↦ by fun_prop)

/-- Pointwise evaluation of `AddCircle.genJacksonOp`. -/
theorem genJacksonOp_apply (m r p : ℕ) (f : C(AddCircle T, ℂ)) (x : AddCircle T) :
    genJacksonOp m r p f x = ∫ u : AddCircle T, powerFejerKernel (T := T) m p u *
      (∑ j ∈ Finset.Icc 1 r,
        ((-1 : ℝ) ^ (j + 1) * (r.choose j : ℝ) : ℂ) * f (x + j • u)) ∂haarAddCircle := by rfl

private lemma integral_comp_nsmul {j : ℕ} (hj : 1 ≤ j) (g : AddCircle T → ℂ) (hg : Continuous g) :
    ∫ u : AddCircle T, g (j • u) ∂haarAddCircle = ∫ u : AddCircle T, g u ∂haarAddCircle := by
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
  have hper : Function.Periodic (fun t : ℝ ↦ g (t : AddCircle T)) T := fun t ↦ by simp
  have hcr : Continuous fun t : ℝ ↦ g (t : AddCircle T) := hg.comp (AddCircle.continuous_mk' T)
  have hper_mul : ∀ n : ℕ, ∫ s in (0 : ℝ)..((n : ℝ) * T), g (s : AddCircle T) =
      (n : ℝ) • ∫ s in (0 : ℝ)..T, g (s : AddCircle T) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← intervalIntegral.integral_add_adjacent_intervals
        (hcr.intervalIntegrable 0 ((k : ℝ) * T))
        (hcr.intervalIntegrable ((k : ℝ) * T) ((k : ℝ) * T + T)), ih,
        show ∫ s in ((k : ℝ) * T)..((k : ℝ) * T + T), g (s : AddCircle T) =
          ∫ s in (0 : ℝ)..T, g (s : AddCircle T) by
            simpa [zero_add] using hper.intervalIntegral_add_eq ((k : ℝ) * T) 0,
        add_smul, one_smul]
  rw [AddCircle.integral_haarAddCircle, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage T 0 (fun u ↦ g (j • u)),
    ← AddCircle.intervalIntegral_preimage T 0 g, zero_add,
    show (fun t : ℝ ↦ g (j • (t : AddCircle T))) =
      fun t : ℝ ↦ g (((j : ℝ) * t : ℝ) : AddCircle T) from
        funext fun t ↦ by rw [← AddCircle.coe_nsmul, nsmul_eq_mul],
    intervalIntegral.integral_comp_mul_left (fun s : ℝ ↦ g (s : AddCircle T)) hj_pos.ne',
    mul_zero, hper_mul j, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hj_pos.ne', mul_one]

private lemma integral_fourier_mul_comp_nsmul {k : ℤ} {j : ℕ} (hj : 1 ≤ j)
    (f : C(AddCircle T, ℂ)) : ∃ (c : ℂ) (n : ℤ), |n| ≤ |k| ∧ ∀ x : AddCircle T,
      ∫ u : AddCircle T, fourier (T := T) k u * f (x + j • u) ∂haarAddCircle =
        c * fourier (T := T) n x := by
  have hT_pos := hT.out; have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
  by_cases hdvd : (j : ℤ) ∣ k
  · rcases hdvd with ⟨q, rfl⟩
    refine ⟨fourierCoeff f (-q), -q, ?_, fun x ↦ ?_⟩
    · rw [abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) j)]
      exact le_mul_of_one_le_left (abs_nonneg q) (by exact_mod_cast hj)
    · have hchar (u : AddCircle T) :
          fourier (T := T) ((j : ℤ) * q) u = fourier (T := T) q (j • u) := by
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
        change fourier (T := T) ((j : ℤ) * q) (t : AddCircle T) =
          fourier (T := T) q (j • (t : AddCircle T))
        rw [← AddCircle.coe_nsmul, nsmul_eq_mul, fourier_coe_apply, fourier_coe_apply]
        congr 1; push_cast; ring
      simp_rw [hchar]
      rw [integral_comp_nsmul hj (fun v ↦ fourier (T := T) q v * f (x + v)) (by fun_prop),
        ← integral_add_right_eq_self (μ := haarAddCircle)
          (fun v ↦ fourier (T := T) q v * f (x + v)) (-x)]
      have hsimp (v : AddCircle T) : fourier (T := T) q (v + -x) * f (x + (v + -x)) =
          fourier (T := T) (-q) x * (fourier (T := T) q v * f v) := by
        rw [show x + (v + -x) = v by abel, ← TauCeti.fourierAddChar_apply, AddChar.map_add_eq_mul,
          TauCeti.fourierAddChar_apply, TauCeti.fourierAddChar_apply,
          fourier_apply (x := -x), smul_neg, ← neg_smul, ← fourier_apply]; ring
      simp_rw [hsimp, integral_const_mul, mul_comm (fourier (T := T) (-q) x)]
      congr 1; simp [fourierCoeff]
  · refine ⟨0, 0, by simp, fun x ↦ ?_⟩; rw [zero_mul]
    set a : AddCircle T := ((T / (j : ℝ) : ℝ) : AddCircle T)
    have hja : j • a = 0 := by
      dsimp only [a]; rw [← AddCircle.coe_nsmul, nsmul_eq_mul,
        mul_div_cancel₀ T hj_pos.ne', AddCircle.coe_period]
    set ζ : ℂ := fourier (T := T) k a
    have hζ_ne : ζ ≠ 1 := by
      dsimp only [ζ, a]; rw [fourier_coe_apply]; intro h1
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((T / (j : ℝ) : ℝ) : ℂ) / (T : ℂ) =
          (((k : ℝ) / (j : ℝ)) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hT_pos.ne',
          Complex.ofReal_ne_zero.mpr hj_pos.ne'], Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) at hn
      have hmul : (k : ℝ) = (n : ℝ) * (j : ℝ) := (div_eq_iff hj_pos.ne').mp (by exact_mod_cast hn)
      exact hdvd ⟨n, by exact_mod_cast (show (k : ℝ) = ((j : ℤ) * n : ℤ) by push_cast; linarith)⟩
    set I : ℂ := ∫ u : AddCircle T, fourier (T := T) k u * f (x + j • u) ∂haarAddCircle
    have hshift : I = ζ * I :=
      (((integral_add_right_eq_self (μ := haarAddCircle)
        (fun u ↦ fourier (T := T) k u * f (x + j • u)) a).symm.trans
        (integral_congr_ae (Eventually.of_forall fun u ↦ by
          dsimp only [ζ]; rw [smul_add, hja, add_zero, ← TauCeti.fourierAddChar_apply,
            AddChar.map_add_eq_mul, TauCeti.fourierAddChar_apply,
            TauCeti.fourierAddChar_apply]; ring))).trans (integral_const_mul ζ _))
    exact (mul_eq_zero.mp (by linear_combination -hshift : (ζ - 1) * I = 0)).resolve_left
      (sub_ne_zero.mpr hζ_ne)

private lemma continuous_genJacksonOp_term (j : ℕ) (K f : C(AddCircle T, ℂ)) :
    Continuous fun x : AddCircle T ↦ ∫ u : AddCircle T, K u * f (x + j • u) ∂haarAddCircle :=
  continuous_of_dominated (bound := fun _ ↦ ‖K‖ * ‖f‖)
    (fun x ↦ (by fun_prop : Continuous fun u : AddCircle T ↦
      K u * f (x + j • u)).aestronglyMeasurable)
    (fun x ↦ Eventually.of_forall fun u ↦ by
      rw [norm_mul]; exact mul_le_mul (K.norm_coe_le_norm u) (f.norm_coe_le_norm _)
        (norm_nonneg _) (norm_nonneg K))
    (integrable_const _) (Eventually.of_forall fun u ↦ by fun_prop)

private lemma genJacksonOp_term_mem_trigPolySubspace {N j : ℕ} (hj : 1 ≤ j)
    {K : C(AddCircle T, ℂ)} (hK : K ∈ trigPolySubspace T N) (f : C(AddCircle T, ℂ)) :
    (⟨fun x ↦ ∫ u : AddCircle T, K u * f (x + j • u) ∂haarAddCircle,
      continuous_genJacksonOp_term j K f⟩ : C(AddCircle T, ℂ)) ∈ trigPolySubspace T N := by
  rw [trigPolySubspace_def] at hK
  induction hK using Submodule.span_induction with
  | mem _ hg =>
    rcases hg with ⟨k, hk, rfl⟩; rw [Finset.mem_coe, Finset.mem_Icc] at hk
    obtain ⟨c, n, hnk, heq⟩ := integral_fourier_mul_comp_nsmul (T := T) (k := k) hj f
    rw [show (⟨fun x ↦ ∫ u : AddCircle T, fourier (T := T) k u * f (x + j • u) ∂haarAddCircle,
      continuous_genJacksonOp_term j (fourier (T := T) k) f⟩ : C(AddCircle T, ℂ)) =
      c • fourier (T := T) n by ext x; exact heq x]
    exact Submodule.smul_mem _ c (fourier_mem_trigPolySubspace (hnk.trans (abs_le.mpr hk)))
  | zero =>
    rw [show (⟨fun x ↦ ∫ u : AddCircle T, (0 : C(AddCircle T, ℂ)) u * f (x + j • u) ∂haarAddCircle,
      continuous_genJacksonOp_term j 0 f⟩ : C(AddCircle T, ℂ)) = 0 by ext x; simp]
    exact (trigPolySubspace T N).zero_mem
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    rw [show (⟨fun x ↦ ∫ u : AddCircle T, (g₁ + g₂) u * f (x + j • u) ∂haarAddCircle,
        continuous_genJacksonOp_term j (g₁ + g₂) f⟩ : C(AddCircle T, ℂ)) =
      ⟨_, continuous_genJacksonOp_term j g₁ f⟩ + ⟨_, continuous_genJacksonOp_term j g₂ f⟩ by
      ext x; simp only [ContinuousMap.coe_mk, add_apply, add_mul]
      exact integral_add
        ((by fun_prop : Continuous fun u ↦ g₁ u * f (x + j • u)).integrable_of_hasCompactSupport
          (.of_compactSpace _))
        ((by fun_prop : Continuous fun u ↦ g₂ u * f (x + j • u)).integrable_of_hasCompactSupport
          (.of_compactSpace _))]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul c g _ ih =>
    rw [show (⟨fun x ↦ ∫ u : AddCircle T, (c • g) u * f (x + j • u) ∂haarAddCircle,
        continuous_genJacksonOp_term j (c • g) f⟩ : C(AddCircle T, ℂ)) =
      c • ⟨_, continuous_genJacksonOp_term j g f⟩ by
      ext x; simp only [ContinuousMap.coe_mk, smul_apply, smul_eq_mul, mul_assoc,
        integral_const_mul]]
    exact Submodule.smul_mem _ c ih

/-- **Degree bound of `genJacksonOp`**: for `1 ≤ m`, `genJacksonOp m r p f` lies in
`trigPolySubspace T (p * (m - 1))`. -/
theorem genJacksonOp_mem_trigPolySubspace {m : ℕ} (hm : 1 ≤ m) (r p : ℕ)
    (f : C(AddCircle T, ℂ)) :
    genJacksonOp (T := T) m r p f ∈ trigPolySubspace T (p * (m - 1)) := by
  set K : C(AddCircle T, ℂ) := ⟨powerFejerKernel (T := T) m p, continuous_powerFejerKernel m p⟩
  rw [show genJacksonOp (T := T) m r p f = ∑ j ∈ Finset.Icc 1 r,
      ((-1 : ℝ) ^ (j + 1) * (r.choose j : ℝ) : ℂ) •
        (⟨fun x ↦ ∫ u : AddCircle T, K u * f (x + j • u) ∂haarAddCircle,
          continuous_genJacksonOp_term j K f⟩ : C(AddCircle T, ℂ)) by
    ext x; rw [genJacksonOp_apply, FunLike.coe_sum, Finset.sum_apply]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousMap.coe_mk, smul_eq_mul,
      Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ ↦
      (by fun_prop : Continuous fun u : AddCircle T ↦ powerFejerKernel (T := T) m p u *
        (((-1 : ℝ) ^ (j + 1) * (r.choose j : ℝ) : ℂ) * f (x + j • u)))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ by
      change powerFejerKernel (T := T) m p u * _ = _ * (powerFejerKernel (T := T) m p u * _); ring)]
  exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
    (genJacksonOp_term_mem_trigPolySubspace (Finset.mem_Icc.mp hj).1
      (powerFejerKernel_mem_trigPolySubspace hm) f)

/-- `genJacksonOp` preserves evenness. -/
theorem genJacksonOp_even (m r p : ℕ) {f : C(AddCircle T, ℂ)} (heven : ∀ x, f (-x) = f x)
    (x : AddCircle T) : genJacksonOp (T := T) m r p f (-x) = genJacksonOp (T := T) m r p f x := by
  rw [genJacksonOp_apply, genJacksonOp_apply, ← integral_neg_eq_self (μ := haarAddCircle)]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [powerFejerKernel_neg]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_neg, show -x + -(j • u) = -(x + j • u) by abel, heven]

/-- `genJacksonOp` preserves real-valuedness. -/
theorem genJacksonOp_im_eq_zero (m r p : ℕ) {f : C(AddCircle T, ℂ)}
    (hreal : ∀ x, (f x).im = 0) (x : AddCircle T) : (genJacksonOp (T := T) m r p f x).im = 0 := by
  rw [genJacksonOp_apply]
  have hint : Integrable (fun u : AddCircle T ↦ powerFejerKernel (T := T) m p u *
      ∑ j ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (j + 1) * (r.choose j : ℝ) : ℂ) * f (x + j • u))
      haarAddCircle :=
    (by fun_prop : Continuous fun u : AddCircle T ↦ _).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
  refine (integral_congr_ae (Eventually.of_forall fun u ↦ ?_)).trans
    (MeasureTheory.integral_zero _ _)
  dsimp only [Complex.imCLM_apply]
  rw [Complex.mul_im, powerFejerKernel_im, zero_mul, add_zero, Complex.im_sum,
    Finset.sum_eq_zero fun j _ ↦ by
      rw [Complex.mul_im, show ((-1 : ℝ) ^ (j + 1) * (r.choose j : ℝ) : ℂ) =
        (((-1 : ℝ) ^ (j + 1) * (r.choose j : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_im, zero_mul, hreal, mul_zero, add_zero], mul_zero]

/-- Uniform operator bound `‖genJacksonOp m r p f‖ ≤ 2 ^ r * ‖f‖` for `1 ≤ m`. -/
theorem norm_genJacksonOp_le {m : ℕ} (hm : 1 ≤ m) (r p : ℕ) (f : C(AddCircle T, ℂ)) :
    ‖genJacksonOp (T := T) m r p f‖ ≤ (2 : ℝ) ^ r * ‖f‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]; intro x; rw [genJacksonOp_apply]
  have hdom : Integrable (fun u : AddCircle T ↦
      (powerFejerKernel (T := T) m p u).re * ((2 : ℝ) ^ r * ‖f‖)) haarAddCircle :=
    (Complex.continuous_re.comp (continuous_powerFejerKernel m p)).integrable_of_hasCompactSupport
      (.of_compactSpace _) |>.mul_const _
  refine (norm_integral_le_of_norm_le hdom (Eventually.of_forall fun u ↦ ?_)).trans_eq ?_
  · rw [norm_mul, norm_powerFejerKernel]
    exact mul_le_mul_of_nonneg_left
      (norm_sum_Icc_choose_mul_le r (norm_nonneg f) fun _ _ ↦ f.norm_coe_le_norm _)
      (powerFejerKernel_re_nonneg m p u)
  · rw [integral_mul_const, integral_re_powerFejerKernel hm, one_mul]

/-- Error bound for the generalized Jackson operator `genJacksonOp m r p` when `2 * p ≥ r + 2`. -/
theorem norm_sub_genJacksonOp_le {m r p : ℕ} (hm : 1 ≤ m) (hp : r + 2 ≤ 2 * p)
    (f : C(AddCircle T, ℂ)) :
    ‖f - genJacksonOp (T := T) m r p f‖ ≤
      (2 : ℝ) ^ r * (1 + 2 * (Real.pi ^ 2 / 4) ^ p) * smoothModulus r f (T / (m : ℝ)) := by
  have hT_pos := hT.out; have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  set δ : ℝ := T / (m : ℝ); have hδ_pos : 0 < δ := div_pos hT_pos hm_pos
  rw [ContinuousMap.norm_le _ (mul_nonneg (by positivity) (smoothModulus_nonneg r f δ))]; intro x
  have hfx_eq : f x - genJacksonOp (T := T) m r p f x =
      ∫ u : AddCircle T, powerFejerKernel (T := T) m p u *
        iterDiff r (equivIoc T (-(T / 2)) u : ℝ) f x ∂haarAddCircle := by
    rw [genJacksonOp_apply, show f x = ∫ u : AddCircle T,
        powerFejerKernel (T := T) m p u * f x ∂haarAddCircle by
      rw [integral_mul_const, integral_powerFejerKernel hm, one_mul],
      ← integral_sub ((by fun_prop : Continuous fun u ↦ _).integrable_of_hasCompactSupport
        (.of_compactSpace _))
      ((by fun_prop : Continuous fun u ↦ _).integrable_of_hasCompactSupport (.of_compactSpace _))]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [← mul_sub]; congr 1
    rw [iterDiff_def, Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero, zero_mul,
      AddCircle.coe_zero, add_zero, Complex.ofReal_one, one_mul]
    have hsh : ∀ j ∈ Finset.range r,
        ((-1 : ℝ) ^ (j + 1) * (r.choose (j + 1) : ℝ) : ℂ) *
          f (x + (((j + 1 : ℕ) : ℝ) * (equivIoc T (-(T / 2)) u : ℝ) : AddCircle T)) =
        - (((-1 : ℝ) ^ ((j + 1) + 1) * (r.choose (j + 1) : ℝ) : ℂ) *
          f (x + (j + 1) • u)) := fun j _ ↦ by
      rw [show ((((j + 1 : ℕ) : ℝ) * (equivIoc T (-(T / 2)) u : ℝ) : ℝ) : AddCircle T) =
        (j + 1) • u by rw [← nsmul_eq_mul, AddCircle.coe_nsmul, coe_equivIoc], pow_succ]
      push_cast; ring
    have hIcc : Finset.Icc 1 r = (Finset.range r).map (addRightEmbedding 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addRightEmbedding_apply]
      exact ⟨fun hj ↦ ⟨j - 1, by omega, by omega⟩, by rintro ⟨i, hi, rfl⟩; omega⟩
    rw [Finset.sum_congr rfl hsh, Finset.sum_neg_distrib, add_comm, ← sub_eq_add_neg, hIcc,
      Finset.sum_map]; rfl
  rw [sub_apply, hfx_eq]
  have hK_int : Integrable (fun u : AddCircle T ↦ (powerFejerKernel (T := T) m p u).re)
      haarAddCircle :=
    (Complex.continuous_re.comp (continuous_powerFejerKernel m p)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hM_int : Integrable (fun u : AddCircle T ↦
      dist u 0 ^ r * (powerFejerKernel (T := T) m p u).re) haarAddCircle :=
    (by fun_prop : Continuous fun u ↦ _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hdom : Integrable (fun u : AddCircle T ↦ (2 : ℝ) ^ r *
      ((powerFejerKernel (T := T) m p u).re +
        δ ^ (-(r : ℤ)) * (dist u 0 ^ r * (powerFejerKernel (T := T) m p u).re)) *
      smoothModulus r f δ) haarAddCircle :=
    ((hK_int.add (hM_int.const_mul _)).const_mul _).mul_const _
  refine (norm_integral_le_of_norm_le hdom (Eventually.of_forall fun u ↦ ?_)).trans ?_
  · set h : ℝ := (equivIoc T (-(T / 2)) u : ℝ)
    have hh_abs : |h| = dist u 0 := by
      have hbd : |h| ≤ |T| / 2 := by
        rw [abs_of_pos hT_pos, abs_le]
        exact ⟨by linarith [(equivIoc T (-(T / 2)) u).property.1],
          by linarith [(equivIoc T (-(T / 2)) u).property.2]⟩
      rw [dist_zero_right, ← coe_equivIoc (p := T) (a := -(T / 2)) (y := u)]
      exact ((norm_coe_eq_abs_iff (p := T) hT_pos.ne').mpr hbd).symm
    have hdiff : ‖iterDiff r h f x‖ ≤ (1 + dist u 0 / δ) ^ r * smoothModulus r f δ := by
      refine (norm_iterDiff_le_smoothModulus r f (t := |h|) (by simp) x).trans ?_
      rw [hh_abs]
      have hmul := smoothModulus_mul_le r f (lam := dist u 0 / δ)
        (div_nonneg dist_nonneg hδ_pos.le) hδ_pos.le
      rwa [div_mul_cancel₀ _ hδ_pos.ne'] at hmul
    have hpow : (1 + dist u 0 / δ) ^ r ≤ (2 : ℝ) ^ r * (1 + dist u 0 ^ r / δ ^ r) := by
      refine (pow_le_pow_left₀ (by positivity)
        (by linarith [le_max_left 1 (dist u 0 / δ), le_max_right 1 (dist u 0 / δ)] :
          1 + dist u 0 / δ ≤ 2 * max 1 (dist u 0 / δ)) r).trans ?_
      rw [mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases le_total 1 (dist u 0 / δ) with h1 | h1
      · rw [max_eq_right h1, div_pow]; linarith
      · rw [max_eq_left h1, one_pow]; linarith [show 0 ≤ dist u 0 ^ r / δ ^ r by positivity]
    rw [norm_mul, norm_powerFejerKernel]
    refine (mul_le_mul_of_nonneg_left (hdiff.trans
      (mul_le_mul_of_nonneg_right hpow (smoothModulus_nonneg r f δ)))
      (powerFejerKernel_re_nonneg m p u)).trans_eq ?_
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv]; ring
  · rw [integral_mul_const, integral_const_mul, integral_add hK_int (hM_int.const_mul _),
      integral_re_powerFejerKernel hm, integral_const_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
      (by positivity)) (smoothModulus_nonneg r f δ)
    refine (mul_le_mul_of_nonneg_left (integral_dist_pow_mul_powerFejerKernel_le hm hp)
      (zpow_nonneg hδ_pos.le _)).trans_eq ?_
    dsimp only [δ]; rw [zpow_neg, zpow_natCast]; field_simp [hδ_pos.ne']

/-- **Direct $r$-th order Jackson Theorem on `AddCircle T`**: for `1 ≤ r`, there exists `C > 0`
(depending only on `r`) such that for every `1 ≤ N` and `f : C(AddCircle T, ℂ)`,
`bestTrigError N f ≤ C * smoothModulus r f (T / N)`. -/
theorem bestTrigError_le_smoothModulus {r : ℕ} (hr : 1 ≤ r) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∀ f : C(AddCircle T, ℂ),
      bestTrigError N f ≤ C * smoothModulus r f (T / (N : ℝ)) := by
  have hT_pos := hT.out; set p : ℕ := (r + 3) / 2
  have hp_ge : r + 2 ≤ 2 * p := by omega
  have hp_pos : 0 < p := by omega
  refine ⟨(2 * (p : ℝ)) ^ r * (1 + 2 * (Real.pi ^ 2 / 4) ^ p), by positivity, fun N hN f ↦ ?_⟩
  set m : ℕ := N / p + 1; have hm : 1 ≤ m := Nat.le_add_left 1 _
  have hmem : genJacksonOp (T := T) m r p f ∈ trigPolySubspace T N :=
    trigPolySubspace_mono (by rw [show m - 1 = N / p by omega]; exact Nat.mul_div_le N p)
      (genJacksonOp_mem_trigPolySubspace hm r p f)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hscale : T / (m : ℝ) ≤ (p : ℝ) * (T / (N : ℝ)) := by
    rw [mul_div_assoc', div_le_div_iff₀ hm_pos hN_pos]
    nlinarith [hT_pos, (by exact_mod_cast (Nat.lt_mul_div_succ N hp_pos).le :
      (N : ℝ) ≤ (p : ℝ) * (m : ℝ))]
  have hmod :=
    (smoothModulus_mono r f hscale).trans (smoothModulus_nat_mul_le r p f (by positivity))
  exact (bestTrigError_le_norm_sub f hmem).trans ((norm_sub_genJacksonOp_le hm hp_ge f).trans
    ((mul_le_mul_of_nonneg_left hmod (by positivity)).trans_eq (by rw [mul_pow]; ring)))

private lemma norm_sub_translate_le_of_mem_trigPolySubspace {N : ℕ} {Q : C(AddCircle T, ℂ)}
    (hQ : Q ∈ trigPolySubspace T N) (h : ℝ) (x : AddCircle T) :
    ‖Q x - Q (x + (h : AddCircle T))‖ ≤ (2 * Real.pi * (N : ℝ) / T * |h|) * ‖Q‖ := by
  have hT_pos := hT.out; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  set M : ℝ≥0 := ⟨(2 * Real.pi * (N : ℝ) / T) * ‖Q‖, by positivity⟩
  have hlip : LipschitzWith M (fun u : ℝ ↦ Q (u : AddCircle T)) :=
    lipschitzWith_of_nnNorm_deriv_le (fun u ↦ (hasDerivAt_coe_trigPoly ⟨Q, hQ⟩ u).differentiableAt)
      fun u ↦ by
        rw [(hasDerivAt_coe_trigPoly ⟨Q, hQ⟩ u).deriv, ← NNReal.coe_le_coe, coe_nnNorm]
        exact ((trigPolyDeriv (T := T) N ⟨Q, hQ⟩ : C(AddCircle T, ℂ)).norm_coe_le_norm _).trans
          (norm_trigPolyDeriv_le N ⟨Q, hQ⟩)
  have hdist := hlip.dist_le_mul t (t + h)
  rw [dist_eq_norm, Real.dist_eq, sub_add_cancel_left, abs_neg] at hdist
  change ‖Q (t : AddCircle T) - Q ((t : AddCircle T) + (h : AddCircle T))‖ ≤ _
  rw [← AddCircle.coe_add]
  exact hdist.trans_eq (by change ((2 * Real.pi * (N : ℝ) / T) * ‖Q‖) * |h| = _; ring)

/-- **Bernstein iterated-difference inequality** for `P ∈ trigPolySubspace T N`. -/
theorem norm_iterDiff_le_of_mem_trigPolySubspace {N : ℕ} {P : C(AddCircle T, ℂ)}
    (hP : P ∈ trigPolySubspace T N) (r : ℕ) (h : ℝ) (x : AddCircle T) :
    ‖iterDiff r h P x‖ ≤ (2 * Real.pi * (N : ℝ) / T * |h|) ^ r * ‖P‖ := by
  have hT_pos := hT.out
  induction r generalizing x with
  | zero => simp [P.norm_coe_le_norm x]
  | succ k ih =>
    set Q : C(AddCircle T, ℂ) := ⟨fun y ↦ iterDiff k h P y, continuous_iterDiff k h P⟩
    have hQ_norm : ‖Q‖ ≤ (2 * Real.pi * (N : ℝ) / T * |h|) ^ k * ‖P‖ :=
      (ContinuousMap.norm_le Q (by positivity)).mpr fun y ↦ ih y
    rw [iterDiff_succ]
    exact (norm_sub_translate_le_of_mem_trigPolySubspace
      (iterDiff_mem_trigPolySubspace hP k h) h x).trans
      ((mul_le_mul_of_nonneg_left hQ_norm (by positivity)).trans_eq (by rw [pow_succ']; ring))

/-- **Inverse Bernstein Theorem on `AddCircle T`**: if `0 < s < r` and
`bestTrigError k f ≤ C * k ^ (-s)` for all `1 ≤ k`, then `smoothModulus r f t ≤ C' * t ^ s` for
all `t > 0`. -/
theorem smoothModulus_le_of_bestTrigError_rate {r : ℕ} {s : ℝ}
    (hs0 : 0 < s) (hsr : s < (r : ℝ)) (f : C(AddCircle T, ℂ))
    (hbest : ∃ C > 0, ∀ k : ℕ, 1 ≤ k → bestTrigError k f ≤ C * (k : ℝ) ^ (-s)) :
    ∃ C' > 0, ∀ t : ℝ, 0 < t → smoothModulus r f t ≤ C' * t ^ s := by
  have hT_pos := hT.out; obtain ⟨C, hC_pos, hC⟩ := hbest
  choose P hP_mem hP_err using fun k : ℕ ↦ exists_mem_trigPolySubspace_norm_sub_eq (T := T) k f
  set Q : ℕ → C(AddCircle T, ℂ) := fun j ↦ P (2 ^ j)
  have hQ_mem (j : ℕ) : Q j ∈ trigPolySubspace T (2 ^ j) := hP_mem (2 ^ j)
  have hQ_err (j : ℕ) : ‖f - Q j‖ ≤ C * ((2 ^ j : ℕ) : ℝ) ^ (-s) := by
    rw [hP_err (2 ^ j)]; exact hC (2 ^ j) (Nat.one_le_pow j 2 two_pos)
  set a : ℝ := (2 : ℝ) ^ ((r : ℝ) - s)
  have ha_gt : 1 < a := Real.one_lt_rpow one_lt_two (sub_pos.mpr hsr)
  have ha_sub_pos : 0 < a - 1 := sub_pos.mpr ha_gt
  set C₁ : ℝ := (2 : ℝ) ^ r * ‖f‖ * T ^ (-s)
  set C₂ : ℝ := (2 : ℝ) ^ r * C * (2 / T) ^ s
  set C₃ : ℝ := (2 * Real.pi) ^ r * ‖Q 0‖ * T ^ (-s)
  set C₄ : ℝ := 2 * C * (4 * Real.pi) ^ r * (2 / T) ^ s / (a - 1)
  refine ⟨C₁ + C₂ + C₃ + C₄, by positivity, fun t ht ↦ ?_⟩
  rcases le_or_gt T t with hTt | htT
  · refine (smoothModulus_le_two_pow_mul_norm r f t).trans ?_
    have h1 : (2 : ℝ) ^ r * ‖f‖ ≤ C₁ * t ^ s := by
      conv_lhs => rw [show (2 : ℝ) ^ r * ‖f‖ = C₁ * T ^ s by
        dsimp only [C₁]; rw [mul_assoc, ← Real.rpow_add hT_pos, neg_add_cancel, Real.rpow_zero,
          mul_one]]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT_pos.le hTt hs0.le) (by positivity)
    linarith [show 0 ≤ (C₂ + C₃ + C₄) * t ^ s by positivity]
  · set q : ℕ := ⌊T / t⌋₊
    have hq_ge : 1 ≤ q := (Nat.le_floor_iff (div_nonneg hT_pos.le ht.le)).mpr
      (by exact_mod_cast (one_le_div ht).mpr htT.le)
    set m : ℕ := Nat.log 2 q
    have h2m_le : (2 : ℝ) ^ m ≤ T / t := by
      exact_mod_cast (Nat.cast_le (α := ℝ).mpr (Nat.pow_log_le_self 2 (Nat.ne_of_gt hq_ge))).trans
        (Nat.floor_le (div_nonneg hT_pos.le ht.le))
    have h2m_t : (2 : ℝ) ^ m * t ≤ T := (le_div_iff₀ ht).mp h2m_le
    have hlt_2ms : T / t < (2 : ℝ) ^ (m + 1) :=
      (Nat.lt_floor_add_one (T / t)).trans_le
        (by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two q)
    have h2m_inv : ((2 : ℝ) ^ m) ^ (-s) ≤ (2 / T) ^ s * t ^ s := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
        ← Real.mul_rpow (by positivity) ht.le]
      refine Real.rpow_le_rpow (by positivity) ?_ hs0.le
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      rw [div_lt_iff₀ ht, pow_succ] at hlt_2ms
      rw [show (2 / T) * t * (2 : ℝ) ^ m = ((2 : ℝ) ^ m * 2 * t) / T by ring, one_le_div hT_pos]
      linarith
    refine smoothModulus_le r f t fun h x hh ↦ ?_
    rw [max_eq_right ht.le] at hh
    have hsum_diff (k : ℕ) : iterDiff r h (fun y ↦ ∑ j ∈ Finset.range k, (Q (j + 1) - Q j) y) x =
        ∑ j ∈ Finset.range k, iterDiff r h (Q (j + 1) - Q j) x := by
      induction k with
      | zero => simp [iterDiff_def]
      | succ n ih =>
        rw [show (fun y ↦ ∑ j ∈ Finset.range (n + 1), (Q (j + 1) - Q j) y) =
          fun y ↦ (∑ j ∈ Finset.range n, (Q (j + 1) - Q j) y) + (Q (n + 1) - Q n) y from
            funext fun y ↦ Finset.sum_range_succ _ n, iterDiff_add, ih, Finset.sum_range_succ]
    rw [show iterDiff r h f x = iterDiff r h (f - Q m) x + iterDiff r h (Q 0) x +
        ∑ j ∈ Finset.range m, iterDiff r h (Q (j + 1) - Q j) x by
      conv_lhs => rw [show (⇑f : AddCircle T → ℂ) =
        fun y ↦ (f - Q m) y + Q 0 y + ∑ j ∈ Finset.range m, (Q (j + 1) - Q j) y by
        ext y; simp only [sub_apply, Finset.sum_range_sub (fun j ↦ Q j y)]; ring]
      rw [iterDiff_add, iterDiff_add, hsum_diff]]
    have hb1 : ‖iterDiff r h (f - Q m) x‖ ≤ C₂ * t ^ s := by
      refine (norm_iterDiff_le_of_norm_le r h (f - Q m).norm_coe_le_norm x).trans
        ((mul_le_mul_of_nonneg_left (hQ_err m) (by positivity)).trans ?_)
      rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left h2m_inv (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ r * C)).trans_eq
        (by dsimp only [C₂]; ring)
    have hb2 : ‖iterDiff r h (Q 0) x‖ ≤ C₃ * t ^ s := by
      refine (norm_iterDiff_le_of_mem_trigPolySubspace (hQ_mem 0) r h x).trans ?_
      rw [pow_zero, Nat.cast_one, mul_one]
      have hle_t : (2 * Real.pi / T * |h|) ^ r ≤ (2 * Real.pi) ^ r * (t / T) ^ s := by
        rw [show 2 * Real.pi / T * |h| = (2 * Real.pi) * (|h| / T) by ring, mul_pow]
        refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right hh hT_pos.le) r).trans ?_) (by positivity)
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge (div_pos ht hT_pos)
          ((div_le_one hT_pos).mpr htT.le) hsr.le
      refine (mul_le_mul_of_nonneg_right hle_t (norm_nonneg _)).trans_eq ?_
      dsimp only [C₃]; rw [Real.div_rpow ht.le hT_pos.le, Real.rpow_neg hT_pos.le, div_eq_mul_inv]
      ring
    have ha_pow (k : ℕ) : ((2 : ℝ) ^ k) ^ r * ((2 : ℝ) ^ k) ^ (-s) = a ^ k := by
      dsimp only [a]; rw [← Real.rpow_natCast ((2 : ℝ) ^ k) r, ← Real.rpow_add (by positivity),
        ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_natCast ((2 : ℝ) ^ ((r : ℝ) - s)) k, ← Real.rpow_mul two_pos.le]; congr 1; ring
    have hb3 : ‖∑ j ∈ Finset.range m, iterDiff r h (Q (j + 1) - Q j) x‖ ≤ C₄ * t ^ s := by
      have hterm (j : ℕ) : ‖iterDiff r h (Q (j + 1) - Q j) x‖ ≤
          2 * C * (4 * Real.pi / T) ^ r * t ^ r * a ^ j := by
        have hmem_diff : Q (j + 1) - Q j ∈ trigPolySubspace T (2 ^ (j + 1)) :=
          Submodule.sub_mem _ (hQ_mem (j + 1))
            (trigPolySubspace_mono (Nat.pow_le_pow_right two_pos (Nat.le_succ j)) (hQ_mem j))
        have hnorm_diff : ‖Q (j + 1) - Q j‖ ≤ 2 * C * ((2 ^ j : ℕ) : ℝ) ^ (-s) := by
          rw [show Q (j + 1) - Q j = (f - Q j) - (f - Q (j + 1)) by abel]
          have h1 := norm_sub_le (f - Q j) (f - Q (j + 1)); rw [hP_err, hP_err] at h1
          linarith [h1, bestTrigError_antitone f (Nat.pow_le_pow_right two_pos (Nat.le_succ j)),
            hC (2 ^ j) (Nat.one_le_pow j 2 two_pos)]
        have hbase : 2 * Real.pi * ((2 ^ (j + 1) : ℕ) : ℝ) / T * |h| ≤
            (4 * Real.pi / T) * t * (2 : ℝ) ^ j := by
          rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ]
          exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)
        refine (norm_iterDiff_le_of_mem_trigPolySubspace hmem_diff r h x).trans
          ((mul_le_mul (pow_le_pow_left₀ (by positivity) hbase r) hnorm_diff
            (norm_nonneg _) (by positivity)).trans_eq ?_)
        rw [mul_pow, mul_pow, Nat.cast_pow, Nat.cast_ofNat,
          show (4 * Real.pi / T) ^ r * t ^ r * ((2 : ℝ) ^ j) ^ r * (2 * C * ((2 : ℝ) ^ j) ^ (-s)) =
            2 * C * (4 * Real.pi / T) ^ r * t ^ r * (((2 : ℝ) ^ j) ^ r * ((2 : ℝ) ^ j) ^ (-s)) by
            ring, ha_pow j]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_)
      rw [← Finset.mul_sum, geom_sum_eq ha_gt.ne']
      refine (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) ha_sub_pos.le)
        (by positivity)).trans ?_
      have ham : t ^ r * a ^ m ≤ T ^ r * ((2 / T) ^ s * t ^ s) := by
        rw [← ha_pow m, ← mul_assoc, ← mul_pow, mul_comm t]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) h2m_t r) h2m_inv
          (by positivity) (by positivity)
      rw [show 2 * C * (4 * Real.pi / T) ^ r * t ^ r * (a ^ m / (a - 1)) =
        (2 * C * (4 * Real.pi / T) ^ r / (a - 1)) * (t ^ r * a ^ m) by ring]
      refine (mul_le_mul_of_nonneg_left ham (by positivity)).trans_eq ?_
      dsimp only [C₄]; rw [div_pow]; field_simp [hT_pos.ne', ha_sub_pos.ne']
    have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hb1 hb2))
      hb3)
    linarith [show 0 ≤ C₁ * t ^ s by positivity]

/-- **Jackson–Bernstein Equivalence on `AddCircle T`**: for `1 ≤ r` and `0 < s < r`, polynomial
decay `O(k ^ (-s))` of best trigonometric approximation errors is equivalent to `O(t ^ s)` decay of
the `r`-th order modulus of smoothness. -/
theorem bestTrigError_rate_iff_smoothModulus_rate {r : ℕ} (hr : 1 ≤ r) {s : ℝ}
    (hs0 : 0 < s) (hsr : s < (r : ℝ)) (f : C(AddCircle T, ℂ)) :
    (∃ C > 0, ∀ k : ℕ, 1 ≤ k → bestTrigError k f ≤ C * (k : ℝ) ^ (-s)) ↔
      (∃ C > 0, ∀ t : ℝ, 0 < t → smoothModulus r f t ≤ C * t ^ s) := by
  refine ⟨smoothModulus_le_of_bestTrigError_rate hs0 hsr f, fun ⟨C, hC_pos, hC⟩ ↦ ?_⟩
  obtain ⟨C₁, hC₁_pos, hJ⟩ := bestTrigError_le_smoothModulus (T := T) hr
  have hT_pos := hT.out; refine ⟨C₁ * C * T ^ s, by positivity, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  refine (hJ k hk f).trans ((mul_le_mul_of_nonneg_left (hC (T / (k : ℝ)) (div_pos hT_pos hk_pos))
    hC₁_pos.le).trans_eq ?_)
  rw [Real.div_rpow hT_pos.le hk_pos.le, Real.rpow_neg hk_pos.le, div_eq_mul_inv]; ring

end JacksonBernstein

end AddCircle
