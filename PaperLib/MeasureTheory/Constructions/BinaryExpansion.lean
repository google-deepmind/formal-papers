module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.Real.OfDigits
public import TauCeti.Probability.Process.PathLaw.Basic
public import TauCeti.Topology.Instances.CantorSpace

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.MeasureTheory.Constructions.Basic
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Ergodic.Bernoulli.Action
import TauCeti.Probability.Ergodic.Bernoulli.Shift

/-!
# Binary Expansions and Mutual Singularity of Biased Bernoulli Laws on Cantor Space

This module develops the binary evaluation map
$\Phi: (\mathbb{N} \to \mathrm{Bool}) \to \mathbb{R}$, its canonical digit section
$\Psi: \mathbb{R} \to (\mathbb{N} \to \mathrm{Bool})$, big-endian values
of finite binary words, the fair coin-tossing product measure `MeasureTheory.cantorUniformMeasure`,
homogeneous biased Bernoulli product measures `MeasureTheory.cantorBernoulliMeasure`, and mutual
singularity of biased Bernoulli laws with both `cantorUniformMeasure` and Lebesgue measure on
$\mathbb{R}$:

1. **Binary Evaluation and Canonical Digit Section**: `MeasureTheory.binaryCantorToReal` via
   `Real.ofDigits (b:= 2)`, `MeasureTheory.realToCantor`, continuity, Borel measurability,
   surjectivity onto $[0, 1]$, non-injectivity on dyadic rationals (`1000...` vs `0111...`), and
   countability of the non-canonical complement $(\Psi([0, 1]))^{\mathsf{c}}$.
2. **Dyadic Cylinders and Uniform–Lebesgue Pushforwards**: `MeasureTheory.binaryWordToNat`,
   decomposition of `binaryCantorToReal` on `PiNat.wordCylinder`, characterization of
   `realToCantor x ∈ wordCylinder w` on $[0, 1)$, and pushforward identities
   `(volume.restrict (Icc 0 1)).map realToCantor = cantorUniformMeasure` and
   `cantorUniformMeasure.map binaryCantorToReal = volume.restrict (Icc 0 1)`.
3. **Ergodicity and Mutual Singularity of Biased Bernoulli Laws**: ergodicity under
   `TauCeti.Probability.shift Bool` via `Measure.ergodic_shift_infinitePi_const`, Birkhoff pointwise
   ergodic proof of `cantorBernoulliMeasure p ⟂ₘ cantorUniformMeasure` for $p \ne 2^{-1}$, and
   mutual singularity of `(cantorBernoulliMeasure p).map binaryCantorToReal` with `volume` and
   `volume.restrict (Icc 0 1)`.

## Main declarations

- `MeasureTheory.binaryCantorToReal`, `MeasureTheory.realToCantor`,
  `MeasureTheory.binaryWordToNat`: binary evaluation map, canonical digit section, and big-endian
  natural-number value of a finite binary word.
- `MeasureTheory.uniformBoolPMF`, `MeasureTheory.cantorUniformMeasure`,
  `MeasureTheory.cantorBernoulliPMF`, `MeasureTheory.cantorBernoulliMeasure`: uniform and
  homogeneous Bernoulli product probability measures on `ℕ → Bool`.
- `MeasureTheory.map_realToCantor_volume_restrict_Icc`,
  `MeasureTheory.map_binaryCantorToReal_cantorUniformMeasure`: pushforward compatibility between
  `cantorUniformMeasure` and restricted Lebesgue measure on $[0, 1]$.
- `MeasureTheory.mutuallySingular_cantorBernoulliMeasure_cantorUniformMeasure`,
  `MeasureTheory.mutuallySingular_map_binaryCantorToReal_cantorBernoulliMeasure_volume`,
  `MeasureTheory.mutuallySingular_map_binaryCantorToReal_cantorBernoulliMeasure_restrict_Icc`:
  mutual singularity of biased Bernoulli product measures ($p \ne 2^{-1}$) and their binary
  pushforwards.

## Source correspondence

- module overview of binary expansions and Bernoulli
  singularity on Cantor space.
- `MeasureTheory.binaryWordToNat`,
  `MeasureTheory.binaryWordToNat_def`, `MeasureTheory.binaryWordToNat_nil`,
  `MeasureTheory.binaryWordToNat_cons`, `MeasureTheory.binaryWordToNat_append_singleton`,
  `MeasureTheory.binaryWordToNat_lt_two_pow`.
-
  `MeasureTheory.binaryCantorToReal`, `MeasureTheory.binaryCantorToReal_def`,
  `MeasureTheory.binaryCantorToReal_apply`, `MeasureTheory.binaryCantorToReal_const_false`,
  `MeasureTheory.binaryCantorToReal_const_true`, `MeasureTheory.binaryCantorToReal_mem_Icc`,
  `MeasureTheory.continuous_binaryCantorToReal`, `MeasureTheory.measurable_binaryCantorToReal`,
  `MeasureTheory.realToCantor`, `MeasureTheory.realToCantor_def`,
  `MeasureTheory.realToCantor_apply`, `MeasureTheory.realToCantor_of_nonpos`,
  `MeasureTheory.realToCantor_of_one_le`, `MeasureTheory.realToCantor_of_mem_Ico`,
  `MeasureTheory.measurable_realToCantor`, `MeasureTheory.binaryCantorToReal_realToCantor`,
  `MeasureTheory.surjective_binaryCantorToReal_Icc`,
  `MeasureTheory.binaryCantorToReal_true_cons_false`,
  `MeasureTheory.binaryCantorToReal_false_cons_true`,
  `MeasureTheory.not_injective_binaryCantorToReal`,
  `MeasureTheory.binaryCantorToReal_of_mem_wordCylinder`,
  `MeasureTheory.realToCantor_mem_wordCylinder_iff_of_mem_Ico`,
  `MeasureTheory.uniformBoolPMF`, `MeasureTheory.uniformBoolPMF_def`,
  `MeasureTheory.uniformBoolPMF_apply`, `MeasureTheory.cantorUniformMeasure`,
  `MeasureTheory.cantorUniformMeasure_def`, `MeasureTheory.instIsProbabilityMeasureCantorUniform`,
  `MeasureTheory.cantorUniformMeasure_wordCylinder`,
  `MeasureTheory.cantorBernoulliPMF`, `MeasureTheory.cantorBernoulliPMF_def`,
  `MeasureTheory.cantorBernoulliPMF_apply`,
  `MeasureTheory.cantorBernoulliPMF_apply_false`, `MeasureTheory.cantorBernoulliPMF_apply_true`,
  `MeasureTheory.cantorBernoulliMeasure`, `MeasureTheory.cantorBernoulliMeasure_def`,
  `MeasureTheory.instIsProbabilityMeasureCantorBernoulli`,
  `MeasureTheory.cantorBernoulliMeasure_wordCylinder`,
  `MeasureTheory.cantorBernoulliMeasure_half`,
  `MeasureTheory.map_realToCantor_volume_restrict_Icc`,
  `MeasureTheory.map_binaryCantorToReal_cantorUniformMeasure`,
  `MeasureTheory.countable_compl_image_realToCantor_Icc`,
  `MeasureTheory.ergodic_shift_cantorUniformMeasure`,
  `MeasureTheory.ergodic_shift_cantorBernoulliMeasure`,
  `MeasureTheory.mutuallySingular_cantorBernoulliMeasure_cantorUniformMeasure`,
  `MeasureTheory.mutuallySingular_map_binaryCantorToReal_cantorBernoulliMeasure_volume`,
  `MeasureTheory.mutuallySingular_map_binaryCantorToReal_cantorBernoulliMeasure_restrict_Icc`.

## References

* T. J. Sullivan, *Hille's theorem for Bochner integrals of functions with values in locally
  convex spaces*, arXiv:2401.01845 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function PiNat ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section BinaryDigits

/-- Binary evaluation map $\Phi : (\mathbb{N} \to \mathrm{Bool}) \to \mathbb{R}$ sending a binary
sequence $\alpha$ to $\sum_{n=0}^\infty \alpha_n 2^{-(n+1)}$ via `Real.ofDigits (b := 2)`. -/
noncomputable def binaryCantorToReal (α : ℕ → Bool) : ℝ :=
  Real.ofDigits (b := 2) fun n ↦ if α n then (1 : Fin 2) else 0

/-- Definitional formula for `MeasureTheory.binaryCantorToReal`. -/
lemma binaryCantorToReal_def :
    binaryCantorToReal = fun α : ℕ → Bool ↦
      Real.ofDigits (b := 2) fun n ↦ if α n then (1 : Fin 2) else 0 :=
  rfl

/-- Pointwise evaluation formula for `MeasureTheory.binaryCantorToReal` via
`Real.ofDigits (b := 2)`. -/
lemma binaryCantorToReal_apply (α : ℕ → Bool) :
    binaryCantorToReal α = Real.ofDigits (b := 2) fun n ↦ if α n then (1 : Fin 2) else 0 :=
  rfl

/-- The all-`false` binary sequence evaluates to $0$. -/
@[simp, grind =]
lemma binaryCantorToReal_const_false : binaryCantorToReal (fun _ ↦ false) = 0 := by
  simp [binaryCantorToReal]

/-- The all-`true` binary sequence evaluates to $1$. -/
@[simp, grind =]
lemma binaryCantorToReal_const_true : binaryCantorToReal (fun _ ↦ true) = 1 := by
  simpa [binaryCantorToReal] using Real.ofDigits_const_last_eq_one' (b := 2) one_lt_two

/-- Every binary sequence evaluates to a real number in $[0, 1]$. -/
lemma binaryCantorToReal_mem_Icc (α : ℕ → Bool) :
    binaryCantorToReal α ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

/-- Continuity of `binaryCantorToReal : (ℕ → Bool) → ℝ`. -/
@[fun_prop]
theorem continuous_binaryCantorToReal : Continuous binaryCantorToReal := by
  rw [binaryCantorToReal_def]
  refine Real.continuous_ofDigits.comp (continuous_pi fun n ↦ ?_)
  exact (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : Fin 2) else 0)).comp
    (continuous_apply n)

/-- Borel measurability of `binaryCantorToReal : (ℕ → Bool) → ℝ`. -/
@[fun_prop]
lemma measurable_binaryCantorToReal : Measurable binaryCantorToReal :=
  continuous_binaryCantorToReal.measurable

/-- Canonical binary digit section $\Psi : \mathbb{R} \to (\mathbb{N} \to \mathrm{Bool})$ sending
$x \le 0$ to constant `false`, $x \ge 1$ to constant `true`, and $x \in (0, 1)$ to
$n \mapsto (\lfloor 2^{n+1} x \rfloor \bmod 2 = 1)$. -/
noncomputable def realToCantor (x : ℝ) : ℕ → Bool :=
  fun n ↦
    if x ≤ 0 then false
    else if 1 ≤ x then true
    else decide (⌊(2 : ℝ) ^ (n + 1) * x⌋₊ % 2 = 1)

/-- Definitional formula for `MeasureTheory.realToCantor`. -/
lemma realToCantor_def (x : ℝ) :
    realToCantor x = fun n ↦
      if x ≤ 0 then false
      else if 1 ≤ x then true
      else decide (⌊(2 : ℝ) ^ (n + 1) * x⌋₊ % 2 = 1) :=
  rfl

/-- Coordinatewise formula for the $n$-th binary digit `realToCantor x n`. -/
lemma realToCantor_apply (x : ℝ) (n : ℕ) :
    realToCantor x n =
      if x ≤ 0 then false
      else if 1 ≤ x then true
      else decide (⌊(2 : ℝ) ^ (n + 1) * x⌋₊ % 2 = 1) :=
  rfl

/-- For $x \le 0$, every digit of `realToCantor x` is `false`. -/
@[simp]
lemma realToCantor_of_nonpos {x : ℝ} (hx : x ≤ 0) (n : ℕ) : realToCantor x n = false := by
  simp [realToCantor, hx]

/-- For $x \ge 1$, every digit of `realToCantor x` is `true`. -/
@[simp]
lemma realToCantor_of_one_le {x : ℝ} (hx : 1 ≤ x) (n : ℕ) : realToCantor x n = true := by
  have hnot : ¬ x ≤ 0 := by linarith
  simp [realToCantor, hnot, hx]

/-- For $x \in [0, 1)$, the $n$-th digit of `realToCantor x` is
`decide (⌊(2 : ℝ) ^ (n + 1) * x⌋₊ % 2 = 1)`. -/
lemma realToCantor_of_mem_Ico {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    realToCantor x n = decide (⌊(2 : ℝ) ^ (n + 1) * x⌋₊ % 2 = 1) := by
  by_cases h0 : x ≤ 0
  · have hx_zero : x = 0 := le_antisymm h0 hx0
    simp [realToCantor, hx_zero]
  · simp [realToCantor, h0, not_le.mpr hx1]

/-- Borel measurability of `realToCantor : ℝ → (ℕ → Bool)`. -/
@[fun_prop]
lemma measurable_realToCantor : Measurable realToCantor := by
  refine Measurable.of_eval fun n ↦ ?_
  have h : (fun x : ℝ ↦ realToCantor x n) =
      fun x : ℝ ↦ if 1 ≤ x then true else decide (⌊(2 : ℝ) ^ (n + 1) * max x 0⌋₊ % 2 = 1) := by
    ext x
    by_cases hx : 1 ≤ x
    · simp [hx]
    · by_cases hx0 : 0 ≤ x
      · simp [realToCantor_of_mem_Ico hx0 (lt_of_not_ge hx), hx, max_eq_left hx0]
      · simp [realToCantor_of_nonpos (le_of_not_ge hx0), hx, max_eq_right (le_of_not_ge hx0)]
  rw [h]
  refine Measurable.ite measurableSet_Ici measurable_const ?_
  exact (Measurable.of_discrete (f := fun m : ℕ ↦ decide (m % 2 = 1))).comp
    (Nat.measurable_floor.comp (measurable_const.mul (measurable_id.max measurable_const)))

/-- `realToCantor` is a right inverse to `binaryCantorToReal` on $[0, 1]$. -/
@[simp]
lemma binaryCantorToReal_realToCantor {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    binaryCantorToReal (realToCantor x) = x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · have htrue : realToCantor 1 = fun _ ↦ true := funext (realToCantor_of_one_le le_rfl)
    rw [htrue, binaryCantorToReal_const_true]
  · have hdig : (fun n ↦ if realToCantor x n then (1 : Fin 2) else 0) = Real.digits x 2 := by
      ext n
      rw [realToCantor_of_mem_Ico hx.1 hx1 n, Real.digits, Fin.val_ofNat]
      have hcomm : x * ((2 : ℕ) : ℝ) ^ (n + 1) = (2 : ℝ) ^ (n + 1) * x := by
        rw [Nat.cast_ofNat, mul_comm]
      rw [hcomm]
      rcases Nat.mod_two_eq_zero_or_one ⌊(2 : ℝ) ^ (n + 1) * x⌋₊ with hmod | hmod <;>
        simp [hmod]
    rw [binaryCantorToReal_apply, hdig]
    exact Real.ofDigits_digits one_lt_two ⟨hx.1, hx1⟩

/-- The corestriction of `binaryCantorToReal` to $[0, 1]$ is surjective. -/
theorem surjective_binaryCantorToReal_Icc :
    Surjective (fun α : ℕ → Bool ↦
      (⟨binaryCantorToReal α, binaryCantorToReal_mem_Icc α⟩ : Icc (0 : ℝ) 1)) := by
  rintro ⟨x, hx⟩
  exact ⟨realToCantor x, Subtype.ext (binaryCantorToReal_realToCantor hx)⟩

/-- Dyadic sequence `1000...` evaluates to $1/2$. -/
lemma binaryCantorToReal_true_cons_false :
    binaryCantorToReal (fun n ↦ decide (n = 0)) = 2⁻¹ := by
  have hd := Real.ofDigits_eq_sum_add_ofDigits
    (b := 2) (fun n ↦ if decide (n = 0) then (1 : Fin 2) else 0) 1
  have htail : (fun i ↦ if decide (i + 1 = 0) then (1 : Fin 2) else 0) = fun _ ↦ 0 := by
    ext i; simp
  rw [binaryCantorToReal_apply, hd, htail, Real.ofDigits_const_zero]
  simp [Real.ofDigitsTerm]

/-- Dyadic sequence `0111...` evaluates to $1/2$. -/
lemma binaryCantorToReal_false_cons_true :
    binaryCantorToReal (fun n ↦ decide (n ≠ 0)) = 2⁻¹ := by
  have hd := Real.ofDigits_eq_sum_add_ofDigits
    (b := 2) (fun n ↦ if decide (n ≠ 0) then (1 : Fin 2) else 0) 1
  have htail : (fun i ↦ if decide (i + 1 ≠ 0) then (1 : Fin 2) else 0) = fun _ ↦ 1 := by
    ext i; simp
  have hone : Real.ofDigits (b := 2) (fun _ ↦ (1 : Fin 2)) = 1 := by
    simpa using Real.ofDigits_const_last_eq_one' (b := 2) one_lt_two
  rw [binaryCantorToReal_apply, hd, htail, hone]
  simp [Real.ofDigitsTerm]

/-- `binaryCantorToReal` is not injective. -/
theorem not_injective_binaryCantorToReal : ¬ Injective binaryCantorToReal := by
  intro hinj
  have heq :=
    hinj (binaryCantorToReal_true_cons_false.trans binaryCantorToReal_false_cons_true.symm)
  simpa using congr_fun heq 0

/-- Big-endian natural-number value $\sum_{i < |w|} w_i 2^{|w| - 1 - i}$ of a finite binary word
`w : List Bool`. -/
def binaryWordToNat : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 1 else 0) * 2 ^ w.length + binaryWordToNat w

/-- Definitional recursion formula for `MeasureTheory.binaryWordToNat`. -/
lemma binaryWordToNat_def (w : List Bool) :
    binaryWordToNat w = match w with
      | [] => 0
      | b :: u => (if b then 1 else 0) * 2 ^ u.length + binaryWordToNat u := by
  cases w <;> rfl

/-- The empty binary word has big-endian value $0$. -/
@[simp, grind =]
lemma binaryWordToNat_nil : binaryWordToNat [] = 0 := rfl

/-- Prepending a bit `b` to a binary word `w` adds $(b ? 1 : 0) \cdot 2^{|w|}$ to its big-endian
value. -/
@[simp, grind =]
lemma binaryWordToNat_cons (b : Bool) (w : List Bool) :
    binaryWordToNat (b :: w) = (if b then 1 else 0) * 2 ^ w.length + binaryWordToNat w := rfl

/-- Appending a bit `b` to a binary word `w` doubles its big-endian value and adds $1$ if `b` is
`true`. -/
@[simp, grind =]
lemma binaryWordToNat_append_singleton (w : List Bool) (b : Bool) :
    binaryWordToNat (w ++ [b]) = 2 * binaryWordToNat w + if b then 1 else 0 := by
  induction w with
  | nil => simp
  | cons c u ih =>
    simp only [List.cons_append, binaryWordToNat_cons, List.length_append, List.length_singleton,
      ih, pow_succ]
    ring

/-- For every finite binary word `w`, `binaryWordToNat w < 2 ^ w.length`. -/
lemma binaryWordToNat_lt_two_pow : ∀ w : List Bool, binaryWordToNat w < 2 ^ w.length
  | [] => by simp
  | false :: w => by
    have ih := binaryWordToNat_lt_two_pow w
    rw [binaryWordToNat_cons, List.length_cons, pow_succ']
    simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
    omega
  | true :: w => by
    have ih := binaryWordToNat_lt_two_pow w
    rw [binaryWordToNat_cons, List.length_cons, pow_succ']
    simp only [↓reduceIte, one_mul]
    omega

private lemma sum_ofDigitsTerm_eq_binaryWordToNat_div (α : ℕ → Bool) :
    ∀ k : ℕ,
      (∑ i ∈ Finset.range k,
        Real.ofDigitsTerm (b := 2) (fun n ↦ if α n then (1 : Fin 2) else 0) i) =
        (binaryWordToNat (List.ofFn fun i : Fin k ↦ α i) : ℝ) / (2 : ℝ) ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_ofDigitsTerm_eq_binaryWordToNat_div α k, List.ofFn_succ',
      List.concat_eq_append, binaryWordToNat_append_singleton, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, pow_succ, Fin.val_last]
    simp_rw [Fin.val_castSucc]
    have hpos : (2 : ℝ) ^ k ≠ 0 := by positivity
    cases hα : α k
    · simp only [Real.ofDigitsTerm, hα, Bool.false_eq_true, ↓reduceIte, Fin.val_zero,
        Nat.cast_zero, zero_mul, add_zero]
      field_simp [hpos]
    · simp only [Real.ofDigitsTerm, hα, ↓reduceIte, Fin.val_one, Nat.cast_one, one_mul,
        Nat.cast_ofNat, pow_succ]
      field_simp [hpos]

/-- Decomposition of `binaryCantorToReal` on `PiNat.wordCylinder w`: for $\alpha \in [w]$,
$\Phi(\alpha) = V(w)/2^{|w|} + \Phi(S^{|w|}\alpha)/2^{|w|}$. -/
lemma binaryCantorToReal_of_mem_wordCylinder {w : List Bool} {α : ℕ → Bool}
    (hα : α ∈ wordCylinder w) :
    binaryCantorToReal α =
      (binaryWordToNat w : ℝ) / (2 : ℝ) ^ w.length +
        binaryCantorToReal ((shift Bool)^[w.length] α) / (2 : ℝ) ^ w.length := by
  have hd := Real.ofDigits_eq_sum_add_ofDigits
    (b := 2) (fun n ↦ if α n then (1 : Fin 2) else 0) w.length
  have hw_eq : (List.ofFn fun i : Fin w.length ↦ α i) = w :=
    List.ext_getElem (by simp) fun i _ hi ↦ by
      rw [List.getElem_ofFn, mem_wordCylinder_iff.mp hα i hi]
  rw [binaryCantorToReal_apply, hd, sum_ofDigitsTerm_eq_binaryWordToNat_div α w.length, hw_eq,
    shift_iterate_eq_reindex, binaryCantorToReal_apply]
  simp [div_eq_inv_mul]

private lemma natFloor_two_mul_div_two {y : ℝ} (hy : 0 ≤ y) : ⌊2 * y⌋₊ / 2 = ⌊y⌋₊ := by
  have hnn : 0 ≤ 2 * y := by linarith
  have hlo : (2 * ⌊y⌋₊ : ℕ) ≤ ⌊2 * y⌋₊ := Nat.le_floor <| by push_cast; linarith [Nat.floor_le hy]
  have hhi : ⌊2 * y⌋₊ < 2 * (⌊y⌋₊ + 1) := by
    rw [← @Nat.cast_lt ℝ]; push_cast; linarith [Nat.floor_le hnn, Nat.lt_floor_add_one y]
  omega

private lemma wordCylinder_append_singleton {A : Type*} (u : List A) (b : A) :
    wordCylinder (u ++ [b]) = wordCylinder u ∩ {x : ℕ → A | x u.length = b} := by
  ext x
  simp only [mem_wordCylinder_iff, mem_inter_iff, mem_ofPred_eq, List.length_append,
    List.length_singleton]
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, ?_⟩, fun ⟨hu, hb⟩ i hi ↦ ?_⟩
  · rw [h i (Nat.lt_succ_of_lt hi), List.getElem_append_left hi]
  · simpa using h u.length (Nat.lt_succ_self u.length)
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [hu i hlt, List.getElem_append_left hlt]
    · simpa using hb

/-- For $x \in [0, 1)$, `realToCantor x ∈ wordCylinder w` iff
$x \in [V(w)/2^{|w|}, (V(w)+1)/2^{|w|})$. -/
lemma realToCantor_mem_wordCylinder_iff_of_mem_Ico {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (w : List Bool) :
    realToCantor x ∈ wordCylinder w ↔
      x ∈ Ico ((binaryWordToNat w : ℝ) / (2 : ℝ) ^ w.length)
        ((binaryWordToNat w + 1 : ℝ) / (2 : ℝ) ^ w.length) := by
  induction w using List.reverseRecOn with
  | nil => simp [hx]
  | append_singleton u b ih =>
    have hx0 : 0 ≤ x := hx.1
    have hlen : (u ++ [b]).length = u.length + 1 := by simp
    have hpos_u : (0 : ℝ) < (2 : ℝ) ^ u.length := by positivity
    have hpos_b : (0 : ℝ) < (2 : ℝ) ^ (u.length + 1) := by positivity
    have hnn_u : 0 ≤ (2 : ℝ) ^ u.length * x := mul_nonneg hpos_u.le hx0
    have hnn_b : 0 ≤ (2 : ℝ) ^ (u.length + 1) * x := mul_nonneg hpos_b.le hx0
    have hp : (2 : ℝ) ^ (u.length + 1) = 2 * (2 : ℝ) ^ u.length := by ring
    simp only [wordCylinder_append_singleton, mem_inter_iff, ih, mem_ofPred_eq, hlen,
      binaryWordToNat_append_singleton, realToCantor_of_mem_Ico hx.1 hx.2 u.length]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hbit⟩
      have hlo' := (div_le_iff₀ hpos_u).mp hlo
      have hhi' := (lt_div_iff₀ hpos_u).mp hhi
      have hfl_u : ⌊(2 : ℝ) ^ u.length * x⌋₊ = binaryWordToNat u :=
        (Nat.floor_eq_iff hnn_u).mpr ⟨by linarith, by linarith⟩
      have hdiv : ⌊(2 : ℝ) ^ (u.length + 1) * x⌋₊ / 2 = binaryWordToNat u := by
        rw [show (2 : ℝ) ^ (u.length + 1) * x = 2 * ((2 : ℝ) ^ u.length * x) by ring,
          natFloor_two_mul_div_two hnn_u, hfl_u]
      cases b
      · have hmod : ⌊(2 : ℝ) ^ (u.length + 1) * x⌋₊ % 2 ≠ 1 := by simpa using hbit
        have hfl_next : ⌊(2 : ℝ) ^ (u.length + 1) * x⌋₊ = 2 * binaryWordToNat u := by omega
        obtain ⟨h1, h2⟩ := (Nat.floor_eq_iff hnn_b).mp hfl_next
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_mul,
          Nat.cast_ofNat] at h1 h2 ⊢
        exact ⟨(div_le_iff₀ hpos_b).mpr (by linarith), (lt_div_iff₀ hpos_b).mpr (by linarith)⟩
      · have hmod : ⌊(2 : ℝ) ^ (u.length + 1) * x⌋₊ % 2 = 1 := of_decide_eq_true hbit
        have hfl_next : ⌊(2 : ℝ) ^ (u.length + 1) * x⌋₊ = 2 * binaryWordToNat u + 1 := by omega
        obtain ⟨h1, h2⟩ := (Nat.floor_eq_iff hnn_b).mp hfl_next
        simp only [↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1 h2 ⊢
        exact ⟨(div_le_iff₀ hpos_b).mpr (by linarith), (lt_div_iff₀ hpos_b).mpr (by linarith)⟩
    · rintro ⟨hlo, hhi⟩
      have hmul_lo := (div_le_iff₀ hpos_b).mp hlo
      have hmul_hi := (lt_div_iff₀ hpos_b).mp hhi
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_mul, Nat.cast_ofNat]
          at hmul_lo hmul_hi ⊢
        have hfl_next : ⌊(2 : ℝ) ^ (u.length + 1) * x⌋₊ = 2 * binaryWordToNat u :=
          (Nat.floor_eq_iff hnn_b).mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        exact ⟨⟨(div_le_iff₀ hpos_u).mpr (by nlinarith),
          (lt_div_iff₀ hpos_u).mpr (by nlinarith)⟩, by simp [hfl_next]⟩
      · simp only [↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          at hmul_lo hmul_hi ⊢
        have hfl_next : ⌊(2 : ℝ) ^ (u.length + 1) * x⌋₊ = 2 * binaryWordToNat u + 1 :=
          (Nat.floor_eq_iff hnn_b).mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        exact ⟨⟨(div_le_iff₀ hpos_u).mpr (by nlinarith),
          (lt_div_iff₀ hpos_u).mpr (by nlinarith)⟩, by simp [hfl_next]⟩

end BinaryDigits

section CantorProductMeasures

/-- Fair coin-flip `PMF` on `Bool` assigning probability $1/2$ to both `false` and `true`. -/
noncomputable def uniformBoolPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞))
    (by rw [Fintype.sum_bool, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])

/-- Definitional formula for `MeasureTheory.uniformBoolPMF`. -/
lemma uniformBoolPMF_def :
    uniformBoolPMF = PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞))
      (by rw [Fintype.sum_bool, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]) :=
  rfl

/-- `MeasureTheory.uniformBoolPMF` assigns probability $2^{-1}$ to each boolean value. -/
@[simp, grind =]
lemma uniformBoolPMF_apply (b : Bool) : uniformBoolPMF b = 2⁻¹ := by
  rw [uniformBoolPMF_def, PMF.ofFintype_apply]

/-- Fair coin-tossing product probability measure $\lambda_{\mathrm{unif}}$ on `ℕ → Bool`. -/
noncomputable def cantorUniformMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformBoolPMF.toMeasure

/-- Definitional formula for `MeasureTheory.cantorUniformMeasure`. -/
lemma cantorUniformMeasure_def :
    cantorUniformMeasure = Measure.infinitePi fun _ : ℕ ↦ uniformBoolPMF.toMeasure :=
  rfl

/-- `cantorUniformMeasure` is a Borel probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureCantorUniform : IsProbabilityMeasure cantorUniformMeasure := by
  rw [cantorUniformMeasure_def]
  infer_instance

/-- Bernoulli `PMF` on `Bool` assigning mass $\min(p, 1)$ to `false` ($0$) and $1 - \min(p, 1)$ to
`true` ($1$), matching $B_p$ for $p \in [0, 1]$. -/
noncomputable def cantorBernoulliPMF (p : ℝ≥0) : PMF Bool :=
  PMF.ofFintype
    (fun b : Bool ↦ if b then ((1 - min p 1 : ℝ≥0) : ℝ≥0∞) else ((min p 1 : ℝ≥0) : ℝ≥0∞))
    (by
      rw [Fintype.sum_bool]
      simp only [Bool.false_eq_true, ↓reduceIte, ← ENNReal.coe_add]
      rw [tsub_add_cancel_of_le (min_le_right p 1), ENNReal.coe_one])

/-- Definitional formula for `MeasureTheory.cantorBernoulliPMF`. -/
lemma cantorBernoulliPMF_def (p : ℝ≥0) :
    cantorBernoulliPMF p = PMF.ofFintype
      (fun b : Bool ↦ if b then ((1 - min p 1 : ℝ≥0) : ℝ≥0∞) else ((min p 1 : ℝ≥0) : ℝ≥0∞))
      (by
        rw [Fintype.sum_bool]
        simp only [Bool.false_eq_true, ↓reduceIte, ← ENNReal.coe_add]
        rw [tsub_add_cancel_of_le (min_le_right p 1), ENNReal.coe_one]) :=
  rfl

/-- Pointwise mass formula for `MeasureTheory.cantorBernoulliPMF`. -/
lemma cantorBernoulliPMF_apply (p : ℝ≥0) (b : Bool) :
    cantorBernoulliPMF p b =
      if b then ((1 - min p 1 : ℝ≥0) : ℝ≥0∞) else ((min p 1 : ℝ≥0) : ℝ≥0∞) := by
  rw [cantorBernoulliPMF_def, PMF.ofFintype_apply]

/-- For $p \le 1$, `cantorBernoulliPMF p` assigns probability $p$ to `false`. -/
@[simp, grind =]
lemma cantorBernoulliPMF_apply_false {p : ℝ≥0} (hp : p ≤ 1) :
    cantorBernoulliPMF p false = (p : ℝ≥0∞) := by
  rw [cantorBernoulliPMF_apply]
  simp [min_eq_left hp]

/-- For $p \le 1$, `cantorBernoulliPMF p` assigns probability $1 - p$ to `true`. -/
@[simp, grind =]
lemma cantorBernoulliPMF_apply_true {p : ℝ≥0} (hp : p ≤ 1) :
    cantorBernoulliPMF p true = ((1 - p : ℝ≥0) : ℝ≥0∞) := by
  rw [cantorBernoulliPMF_apply]
  simp [min_eq_left hp]

/-- Homogeneous Bernoulli product probability measure $B_p$ on `ℕ → Bool` assigning coordinate
probability $p$ to `false` ($0$) and $1 - p$ to `true` ($1$) when $p \le 1$. -/
noncomputable def cantorBernoulliMeasure (p : ℝ≥0) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ (cantorBernoulliPMF p).toMeasure

/-- Definitional formula for `MeasureTheory.cantorBernoulliMeasure`. -/
lemma cantorBernoulliMeasure_def (p : ℝ≥0) :
    cantorBernoulliMeasure p = Measure.infinitePi fun _ : ℕ ↦ (cantorBernoulliPMF p).toMeasure :=
  rfl

/-- `cantorBernoulliMeasure p` is a Borel probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureCantorBernoulli (p : ℝ≥0) :
    IsProbabilityMeasure (cantorBernoulliMeasure p) := by
  rw [cantorBernoulliMeasure_def]
  infer_instance

/-- `cantorUniformMeasure` assigns mass $2^{-|w|}$ to every `wordCylinder w`. -/
@[simp, grind =]
lemma cantorUniformMeasure_wordCylinder (w : List Bool) :
    cantorUniformMeasure (wordCylinder w) = (2⁻¹ : ℝ≥0∞) ^ w.length := by
  rw [cantorUniformMeasure, infinitePi_wordCylinder]
  have h1 : ∀ i : Fin w.length, uniformBoolPMF.toMeasure {w[i.val]'i.isLt} = 2⁻¹ := fun i ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), uniformBoolPMF_apply]
  simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- For $p \le 1$, `cantorBernoulliMeasure p` assigns mass $\prod_{i < |w|} (w_i ? 1 - p : p)$ to
`wordCylinder w`. -/
@[simp, grind =]
lemma cantorBernoulliMeasure_wordCylinder {p : ℝ≥0} (hp : p ≤ 1) (w : List Bool) :
    cantorBernoulliMeasure p (wordCylinder w) =
      ∏ i : Fin w.length,
        if w[i.val]'i.isLt then ((1 - p : ℝ≥0) : ℝ≥0∞) else (p : ℝ≥0∞) := by
  rw [cantorBernoulliMeasure, infinitePi_wordCylinder]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  cases w[i.val]'i.isLt <;> simp [hp]

/-- At $p = 2^{-1}$, `cantorBernoulliMeasure` coincides with `cantorUniformMeasure`. -/
@[simp, grind =]
lemma cantorBernoulliMeasure_half : cantorBernoulliMeasure (2⁻¹ : ℝ≥0) = cantorUniformMeasure := by
  have hp : (2⁻¹ : ℝ≥0) ≤ 1 := by norm_num
  have hsub : (1 - (2⁻¹ : ℝ≥0) : ℝ≥0) = 2⁻¹ := by ext; norm_num
  refine measure_ext_of_wordCylinder fun w ↦ ?_
  rw [cantorBernoulliMeasure_wordCylinder hp, cantorUniformMeasure_wordCylinder]
  have hprod : (∏ i : Fin w.length,
      if w[i.val]'i.isLt then ((1 - (2⁻¹ : ℝ≥0) : ℝ≥0) : ℝ≥0∞) else ((2⁻¹ : ℝ≥0) : ℝ≥0∞)) =
      ∏ _ : Fin w.length, (2⁻¹ : ℝ≥0∞) :=
    Finset.prod_congr rfl fun i _ ↦ by cases w[i.val]'i.isLt <;> simp [hsub]
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Pushing restricted Lebesgue measure on $[0, 1]$ forward along `realToCantor` yields
`cantorUniformMeasure`. -/
theorem map_realToCantor_volume_restrict_Icc :
    (volume.restrict (Icc (0 : ℝ) 1)).map realToCantor = cantorUniformMeasure := by
  rw [Measure.restrict_congr_set Ico_ae_eq_Icc.symm]
  have : IsFiniteMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure ((volume.restrict (Ico (0 : ℝ) 1)).map realToCantor) :=
    Measure.isFiniteMeasure_map _ _
  refine measure_ext_of_wordCylinder fun w ↦ ?_
  rw [Measure.map_apply measurable_realToCantor (measurableSet_wordCylinder w),
    Measure.restrict_apply' measurableSet_Ico, cantorUniformMeasure_wordCylinder]
  have hset : realToCantor ⁻¹' wordCylinder w ∩ Ico (0 : ℝ) 1 =
      Ico ((binaryWordToNat w : ℝ) / (2 : ℝ) ^ w.length)
        ((binaryWordToNat w + 1 : ℝ) / (2 : ℝ) ^ w.length) := by
    ext x
    refine ⟨fun ⟨hxw, hxI⟩ ↦ (realToCantor_mem_wordCylinder_iff_of_mem_Ico hxI w).mp hxw,
      fun hxI ↦ ?_⟩
    have hlt := binaryWordToNat_lt_two_pow w
    have hpos : (0 : ℝ) < (2 : ℝ) ^ w.length := by positivity
    have hx0 : 0 ≤ x := le_trans (by positivity) hxI.1
    have hx1 : x < 1 := lt_of_lt_of_le hxI.2 ((div_le_one hpos).mpr (by exact_mod_cast hlt))
    exact ⟨(realToCantor_mem_wordCylinder_iff_of_mem_Ico ⟨hx0, hx1⟩ w).mpr hxI, hx0, hx1⟩
  rw [hset, Real.volume_Ico]
  have hsub : ((binaryWordToNat w + 1 : ℝ) / (2 : ℝ) ^ w.length) -
      ((binaryWordToNat w : ℝ) / (2 : ℝ) ^ w.length) = (2⁻¹ : ℝ) ^ w.length := by
    rw [inv_pow]; ring
  rw [hsub, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

/-- Pushing `cantorUniformMeasure` forward along `binaryCantorToReal` yields restricted Lebesgue
measure on $[0, 1]$. -/
theorem map_binaryCantorToReal_cantorUniformMeasure :
    cantorUniformMeasure.map binaryCantorToReal = volume.restrict (Icc (0 : ℝ) 1) := by
  rw [← map_realToCantor_volume_restrict_Icc,
    Measure.map_map measurable_binaryCantorToReal measurable_realToCantor]
  refine Eq.trans (Measure.map_congr ?_) Measure.map_id
  exact ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ binaryCantorToReal_realToCantor hx

private lemma binaryCantorToReal_lt_one_of_eq_false {α : ℕ → Bool} {n : ℕ} (hn : α n = false) :
    binaryCantorToReal α < 1 := by
  let w : List Bool := List.ofFn fun i : Fin (n + 1) ↦ α i
  have hw_len : w.length = n + 1 := List.length_ofFn
  have hα_mem : α ∈ wordCylinder w :=
    mem_wordCylinder_iff.mpr fun i hi ↦ by rw [List.getElem_ofFn]
  have hd := binaryCantorToReal_of_mem_wordCylinder hα_mem
  have hval_lt : binaryWordToNat w < 2 ^ (n + 1) - 1 := by
    let u : List Bool := List.ofFn fun i : Fin n ↦ α i
    have h1 := binaryWordToNat_lt_two_pow u
    rw [List.length_ofFn] at h1
    have hw_eq : w = u ++ [α n] := by
      dsimp only [w, u]
      rw [List.ofFn_succ', List.concat_eq_append, Fin.val_last]
      simp_rw [Fin.val_castSucc]
    rw [hw_eq, binaryWordToNat_append_singleton, hn]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, pow_succ']
    omega
  have htail_le : binaryCantorToReal ((shift Bool)^[n + 1] α) ≤ 1 :=
    (binaryCantorToReal_mem_Icc _).2
  rw [hd, hw_len]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  have hpow_ge : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
  have hnat : (binaryWordToNat w : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) - 1 := by
    have hcast : ((binaryWordToNat w + 1 : ℕ) : ℝ) ≤ ((2 ^ (n + 1) - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hval_lt
    rwa [Nat.cast_add, Nat.cast_one, Nat.cast_sub hpow_ge, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one] at hcast
  calc
    (binaryWordToNat w : ℝ) / (2 : ℝ) ^ (n + 1) +
        binaryCantorToReal ((shift Bool)^[n + 1] α) / (2 : ℝ) ^ (n + 1) ≤
      ((binaryWordToNat w : ℝ) + 1) / (2 : ℝ) ^ (n + 1) := by
        rw [add_div]; gcongr
    _ ≤ ((2 : ℝ) ^ (n + 1) - 1) / (2 : ℝ) ^ (n + 1) := by gcongr
    _ < 1 := by rw [div_lt_one hpos]; linarith

/-- The complement of `realToCantor '' [0, 1]` in `ℕ → Bool` is countable. -/
lemma countable_compl_image_realToCantor_Icc :
    ((realToCantor '' Icc (0 : ℝ) 1)ᶜ : Set (ℕ → Bool)).Countable := by
  have hsub : (realToCantor '' Icc (0 : ℝ) 1)ᶜ ⊆
      ⋃ w : List Bool, {α : ℕ → Bool | α ∈ wordCylinder w ∧ ∀ k ≥ w.length, α k = true} := by
    intro α hα
    by_cases hall_not : ∃ n, α n = false
    · by_contra hnot_ev
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_and, not_forall] at hnot_ev
      have hinf : ∀ m : ℕ, ∃ k ≥ m, α k = false := fun m ↦ by
        let wm : List Bool := List.ofFn fun i : Fin m ↦ α i
        have hwm : α ∈ wordCylinder wm :=
          mem_wordCylinder_iff.mpr fun i _ ↦ by rw [List.getElem_ofFn]
        obtain ⟨k, hkm, hk⟩ := hnot_ev wm hwm
        exact ⟨k, by simpa [wm] using hkm, Bool.eq_false_iff.mpr hk⟩
      obtain ⟨n, hn⟩ := hall_not
      have hlt1 : binaryCantorToReal α < 1 := binaryCantorToReal_lt_one_of_eq_false hn
      have hrec : realToCantor (binaryCantorToReal α) = α := by
        ext m
        have hmem_Ico : binaryCantorToReal α ∈ Ico (0 : ℝ) 1 :=
          ⟨(binaryCantorToReal_mem_Icc α).1, hlt1⟩
        let wm : List Bool := List.ofFn fun i : Fin (m + 1) ↦ α i
        have hwm_len : wm.length = m + 1 := List.length_ofFn
        have hwm_mem : α ∈ wordCylinder wm :=
          mem_wordCylinder_iff.mpr fun i _ ↦ by rw [List.getElem_ofFn]
        have hcyl : realToCantor (binaryCantorToReal α) ∈ wordCylinder wm := by
          rw [realToCantor_mem_wordCylinder_iff_of_mem_Ico hmem_Ico]
          have hd := binaryCantorToReal_of_mem_wordCylinder hwm_mem
          rw [hwm_len] at hd ⊢
          refine ⟨?_, ?_⟩
          · rw [hd]
            have h0 : 0 ≤ binaryCantorToReal ((shift Bool)^[m + 1] α) / (2 : ℝ) ^ (m + 1) :=
              div_nonneg (binaryCantorToReal_mem_Icc _).1 (by positivity)
            linarith
          · obtain ⟨k, hkm, hk⟩ := hinf (m + 1)
            obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
            have hkj : ((shift Bool)^[m + 1] α) j = false := by
              rw [shift_iterate_apply, add_comm]
              exact hk
            have htail_lt := binaryCantorToReal_lt_one_of_eq_false hkj
            rw [hd, add_div]; gcongr
        have hm_eq := mem_wordCylinder_iff.mp hcyl m (by rw [hwm_len]; exact Nat.lt_succ_self m)
        rwa [List.getElem_ofFn] at hm_eq
      exact hα ⟨binaryCantorToReal α, binaryCantorToReal_mem_Icc α, hrec⟩
    · push Not at hall_not
      have hα_true : α = fun _ ↦ true := funext fun n ↦ Bool.eq_true_of_ne_false (hall_not n)
      exact (hα ⟨1, right_mem_Icc.mpr zero_le_one,
        (funext (realToCantor_of_one_le le_rfl)).trans hα_true.symm⟩).elim
  refine Countable.mono hsub (countable_iUnion fun w ↦ ?_)
  refine Set.Subsingleton.countable fun α hα β hβ ↦ funext fun k ↦ ?_
  by_cases hk : k < w.length
  · exact (mem_wordCylinder_iff.mp hα.1 k hk).trans (mem_wordCylinder_iff.mp hβ.1 k hk).symm
  · rw [hα.2 k (le_of_not_gt hk), hβ.2 k (le_of_not_gt hk)]

end CantorProductMeasures

section BernoulliSingularity

/-- `cantorUniformMeasure` is ergodic for the one-sided left shift `TauCeti.Probability.shift Bool`.
-/
theorem ergodic_shift_cantorUniformMeasure : Ergodic (shift Bool) cantorUniformMeasure :=
  Measure.ergodic_shift_infinitePi_const _

/-- `cantorBernoulliMeasure p` is ergodic for the one-sided left shift
`TauCeti.Probability.shift Bool`. -/
theorem ergodic_shift_cantorBernoulliMeasure (p : ℝ≥0) :
    Ergodic (shift Bool) (cantorBernoulliMeasure p) :=
  Measure.ergodic_shift_infinitePi_const _

/-- **Mutual Singularity of Biased Bernoulli Measures**: for $p \le 1$ with $p \ne 2^{-1}$,
`cantorBernoulliMeasure p` is mutually singular with `cantorUniformMeasure` on `ℕ → Bool`, proved
via Birkhoff's pointwise ergodic theorem for the occupation frequency of `[false]`. -/
theorem mutuallySingular_cantorBernoulliMeasure_cantorUniformMeasure
    (p : ℝ≥0) (hp : p ≤ 1) (hne : p ≠ 2⁻¹) :
    Measure.MutuallySingular (cantorBernoulliMeasure p) cantorUniformMeasure := by
  let A : Set (ℕ → Bool) := wordCylinder [false]
  have hA : MeasurableSet A := measurableSet_wordCylinder [false]
  have hae_b :=
    (ergodic_shift_cantorBernoulliMeasure p).ae_tendsto_birkhoffAverage_indicator_prob hA
  have hae_u := ergodic_shift_cantorUniformMeasure.ae_tendsto_birkhoffAverage_indicator_prob hA
  let E : Set (ℕ → Bool) :=
    {x | Tendsto (fun n ↦ birkhoffAverage ℝ (shift Bool) (A.indicator 1) n x) atTop (𝓝 (p : ℝ))}
  have hE_meas : MeasurableSet E := by
    refine measurableSet_tendsto (𝓝 (p : ℝ)) fun n ↦ ?_
    have hfun : birkhoffAverage ℝ (shift Bool) (A.indicator (1 : (ℕ → Bool) → ℝ)) n =
        fun x ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          ((A.indicator (1 : (ℕ → Bool) → ℝ)) ∘ (shift Bool)^[i]) x := by
      ext x
      simp [birkhoffAverage, birkhoffSum, smul_eq_mul]
    rw [hfun]
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (measurable_const.indicator hA).comp (measurable_shift_iterate i))
  have hb_A : (cantorBernoulliMeasure p).real A = (p : ℝ) := by
    simp [A, Measure.real, cantorBernoulliMeasure_wordCylinder hp]
  have hu_A : cantorUniformMeasure.real A = (2⁻¹ : ℝ) := by
    simp [A, Measure.real, cantorUniformMeasure_wordCylinder]
  rw [hb_A] at hae_b
  rw [hu_A] at hae_u
  refine ⟨Eᶜ, hE_meas.compl, ae_iff.mp hae_b, ?_⟩
  rw [compl_compl]
  have hsub : E ⊆ {x | ¬ Tendsto (fun n ↦ birkhoffAverage ℝ (shift Bool) (A.indicator 1) n x)
      atTop (𝓝 (2⁻¹ : ℝ))} := fun x hx hx_u ↦
    hne (NNReal.coe_injective (by simpa using tendsto_nhds_unique hx hx_u))
  exact measure_mono_null hsub (ae_iff.mp hae_u)

private lemma cantorBernoulliMeasure_eq_dirac_of_bit {p : ℝ≥0} (hp : p ≤ 1) (b : Bool)
    (hbp : if b then p = 0 else p = 1) :
    cantorBernoulliMeasure p = Measure.dirac (fun _ ↦ b) := by
  refine measure_ext_of_wordCylinder fun w ↦ ?_
  rw [cantorBernoulliMeasure_wordCylinder hp,
    Measure.dirac_apply' _ (measurableSet_wordCylinder w)]
  by_cases hall : (fun _ : ℕ ↦ b) ∈ wordCylinder w
  · rw [indicator_of_mem hall, Pi.one_apply]
    have h1 : ∀ i : Fin w.length,
        (if w[i.val]'i.isLt then ((1 - p : ℝ≥0) : ℝ≥0∞) else (p : ℝ≥0∞)) = 1 := fun i ↦ by
      have hwi : w[i.val]'i.isLt = b := (mem_wordCylinder_iff.mp hall i.val i.isLt).symm
      rw [hwi]
      cases b <;> simp_all
    simp_rw [h1, Finset.prod_const_one]
  · rw [indicator_of_notMem hall]
    rw [mem_wordCylinder_iff] at hall
    push Not at hall
    obtain ⟨i, hi, hwi⟩ := hall
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨i, hi⟩ : Fin w.length)) ?_
    cases b <;> cases hbit : w[i]'hi <;> simp_all

/-- **Mutual Singularity of Binary-Expansion Pushforwards**: for $p \le 1$ with $p \ne 2^{-1}$,
the pushforward `(cantorBernoulliMeasure p).map binaryCantorToReal` is mutually singular with
Lebesgue measure `volume` on $\mathbb{R}$. -/
theorem mutuallySingular_map_binaryCantorToReal_cantorBernoulliMeasure_volume
    (p : ℝ≥0) (hp : p ≤ 1) (hne : p ≠ 2⁻¹) :
    Measure.MutuallySingular ((cantorBernoulliMeasure p).map binaryCantorToReal) volume := by
  by_cases hp0 : p = 0
  · refine ⟨({1} : Set ℝ)ᶜ, (measurableSet_singleton 1).compl, ?_, by simp⟩
    rw [cantorBernoulliMeasure_eq_dirac_of_bit hp true (by simp [hp0]),
      Measure.map_dirac' measurable_binaryCantorToReal, binaryCantorToReal_const_true]
    simp
  · by_cases hp1 : p = 1
    · refine ⟨({0} : Set ℝ)ᶜ, (measurableSet_singleton 0).compl, ?_, by simp⟩
      rw [cantorBernoulliMeasure_eq_dirac_of_bit hp false (by simp [hp1]),
        Measure.map_dirac' measurable_binaryCantorToReal, binaryCantorToReal_const_false]
      simp
    · obtain ⟨E, hE_meas, hE_bern, hE_unif⟩ :=
        mutuallySingular_cantorBernoulliMeasure_cantorUniformMeasure p hp hne
      let D : Set (ℕ → Bool) := (realToCantor '' Icc (0 : ℝ) 1)ᶜ
      have hD_cnt : D.Countable := countable_compl_image_realToCantor_Icc
      let B : Set ℝ := (Icc (0 : ℝ) 1 ∩ realToCantor ⁻¹' Eᶜ) \ binaryCantorToReal '' D
      have hB_meas : MeasurableSet B :=
        (measurableSet_Icc.inter (measurable_realToCantor hE_meas.compl)).diff
          (hD_cnt.image binaryCantorToReal).measurableSet
      have hp_pos : 0 < p := pos_iff_ne_zero.mpr hp0
      have hp_lt : p < 1 := lt_of_le_of_ne hp hp1
      have h_atomless : ∀ z : ℕ → Bool, cantorBernoulliMeasure p {z} = 0 := fun z ↦ by
        let r : ℝ≥0∞ := max (p : ℝ≥0∞) ((1 - p : ℝ≥0) : ℝ≥0∞)
        have hr_lt : r < 1 := by
          rw [max_lt_iff, ENNReal.coe_lt_one_iff, ENNReal.coe_lt_one_iff]
          exact ⟨hp_lt, tsub_lt_self zero_lt_one hp_pos⟩
        have hle : ∀ n : ℕ,
            cantorBernoulliMeasure p (wordCylinder (List.ofFn fun i : Fin n ↦ z i)) ≤ r ^ n := by
          intro n
          rw [cantorBernoulliMeasure_wordCylinder hp]
          have hprod :
              (∏ i : Fin (List.ofFn fun j : Fin n ↦ z j).length,
                if (List.ofFn fun j : Fin n ↦ z j)[i.val]'i.isLt
                then ((1 - p : ℝ≥0) : ℝ≥0∞) else (p : ℝ≥0∞)) ≤
              ∏ _ : Fin (List.ofFn fun j : Fin n ↦ z j).length, r :=
            Finset.prod_le_prod fun i _ ↦ by
              cases (List.ofFn fun j : Fin n ↦ z j)[i.val]'i.isLt
              · exact le_max_left _ _
              · exact le_max_right _ _
          simpa [Finset.prod_const] using hprod
        exact nonpos_iff_eq_zero.mp <| ge_of_tendsto
          (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr_lt) <|
          Eventually.of_forall fun n ↦
            (measure_mono (singleton_subset_iff.mpr
              (mem_wordCylinder_iff.mpr fun i _ ↦ by rw [List.getElem_ofFn]))).trans (hle n)
      have : NullSingletonClass (cantorBernoulliMeasure p) := ⟨h_atomless⟩
      refine ⟨Bᶜ, hB_meas.compl, ?_, ?_⟩
      · rw [Measure.map_apply measurable_binaryCantorToReal hB_meas.compl]
        have hsub : binaryCantorToReal ⁻¹' Bᶜ ⊆
            E ∪ (D ∪ realToCantor '' ((binaryCantorToReal '' D) ∩ Icc (0 : ℝ) 1)) := by
          intro α hα
          by_cases hαD : α ∈ D
          · exact Or.inr (Or.inl hαD)
          · simp only [D, mem_compl_iff, not_not] at hαD
            obtain ⟨x, hxI, rfl⟩ := hαD
            by_cases hxN : binaryCantorToReal (realToCantor x) ∈ binaryCantorToReal '' D
            · rw [binaryCantorToReal_realToCantor hxI] at hxN
              exact Or.inr (Or.inr ⟨x, ⟨hxN, hxI⟩, rfl⟩)
            · left
              have hx_not : binaryCantorToReal (realToCantor x) ∉
                  Icc (0 : ℝ) 1 ∩ realToCantor ⁻¹' Eᶜ := fun hxA ↦ hα ⟨hxA, hxN⟩
              rw [binaryCantorToReal_realToCantor hxI] at hx_not
              by_contra hnotE
              exact hx_not ⟨hxI, hnotE⟩
        have hcnt_extra :
            (D ∪ realToCantor '' ((binaryCantorToReal '' D) ∩ Icc (0 : ℝ) 1)).Countable :=
          hD_cnt.union
            (((hD_cnt.image binaryCantorToReal).mono inter_subset_left).image realToCantor)
        exact measure_mono_null hsub (measure_union_null hE_bern (hcnt_extra.measure_zero _))
      · rw [compl_compl]
        have hvol_B : volume B = (volume.restrict (Icc (0 : ℝ) 1)) B := by
          rw [Measure.restrict_apply hB_meas,
            inter_eq_self_of_subset_left fun _ (hx : _ ∈ B) ↦ hx.1.1]
        have hmap_Ec : (volume.restrict (Icc (0 : ℝ) 1)) (realToCantor ⁻¹' Eᶜ) =
            cantorUniformMeasure Eᶜ := by
          rw [← map_realToCantor_volume_restrict_Icc,
            Measure.map_apply measurable_realToCantor hE_meas.compl]
        rw [hvol_B]
        exact measure_mono_null (fun _ (hx : _ ∈ B) ↦ hx.1.2) (hmap_Ec ▸ hE_unif)

/-- For $p \le 1$ with $p \ne 2^{-1}$, `(cantorBernoulliMeasure p).map binaryCantorToReal` is
mutually singular with restricted Lebesgue measure on $[0, 1]$. -/
theorem mutuallySingular_map_binaryCantorToReal_cantorBernoulliMeasure_restrict_Icc
    (p : ℝ≥0) (hp : p ≤ 1) (hne : p ≠ 2⁻¹) :
    Measure.MutuallySingular ((cantorBernoulliMeasure p).map binaryCantorToReal)
      (volume.restrict (Icc (0 : ℝ) 1)) :=
  (mutuallySingular_map_binaryCantorToReal_cantorBernoulliMeasure_volume p hp hne).mono_ac
    Measure.AbsolutelyContinuous.rfl Measure.restrict_le_self.absolutelyContinuous

end BernoulliSingularity

end MeasureTheory
