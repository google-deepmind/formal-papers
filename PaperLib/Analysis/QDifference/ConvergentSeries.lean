module

public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.RingTheory.LaurentSeries.Rescale
public import TauCeti.RingTheory.PowerSeries.Radius
public import TauCeti.RingTheory.PowerSeries.Rescale

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Order

/-!
# Convergent Power Series $\mathbb{C}\{x\}$ and Meromorphic Laurent Germs $\mathbb{C}[x^{-1}]\{x\}$

Foundational theory of formal power series and Laurent series with positive radius of convergence
over normed rings and normed fields, modeling the analytic germs $\mathbb{C}\{x\}$ and their
fraction field $\mathbb{C}[x^{-1}]\{x\}$ inside `K⟦X⟧` and `K⸨X⸩`:

1. **Convergent power series (`PowerSeries.IsConvergent`)**: defined by positivity of
   `PowerSeries.radius f`, closed under the ring operations, scalar multiplication, polynomials,
   monomial shifts $X^k f$, rescalings $f(c X)$, and power-series inversion whenever the constant
   coefficient is nonzero (`PowerSeries.IsConvergent.inv`), packaged as
   `PowerSeries.convergentSubalgebra`.
2. **Convergent Laurent germs (`LaurentSeries.IsConvergent`)**: defined by convergence of the
   canonical power-series part `LaurentSeries.powerSeriesPart f` (equivalently $f = x^n g$ for
   some $n \in \mathbb{Z}$ and convergent power series $g$), forming the subfield
   `LaurentSeries.convergentSubfield` of `K⸨X⸩` stable under unit rescaling $f \mapsto f(q x)$.
3. **Positive and negative witnesses**: geometric series $(1 - x)^{-1}$ and its Laurent shift
   $x^{-1}(1 - x)^{-1}$ are convergent, while the divergent Euler series $\sum (-1)^n n! x^n$
   fails convergence both in `ℂ⟦X⟧` and in `ℂ⸨X⸩`.

## Main declarations

* `PowerSeries.IsConvergent`, `PowerSeries.isConvergent_def`, `PowerSeries.isConvergent_iff`:
  positive-radius convergence predicate on `R⟦X⟧`.
* `PowerSeries.IsConvergent.inv`: multiplicative inversion of convergent power series with nonzero
  constant term over a normed field.
* `PowerSeries.IsConvergent.rescale`: stability under variable rescaling $X \mapsto c X$.
* `PowerSeries.convergentSubalgebra`: the $K$-subalgebra $K\{x\} \subseteq K⟦X⟧$ of convergent
  power series.
* `LaurentSeries.IsConvergent`, `LaurentSeries.isConvergent_iff_exists_single_mul`: convergence of
  formal Laurent series and characterization via $x^n g$.
* `LaurentSeries.convergentSubfield`, `LaurentSeries.convergentSubalgebra`: the subfield
  $K[x^{-1}]\{x\} \subseteq K⸨X⸩$ of convergent Laurent germs.

## References

* Changgui Zhang, *On the positive powers of $q$-analogs of Euler series*, arXiv:2107.03536
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset
open scoped LaurentSeries PowerSeries NNReal ENNReal

namespace PowerSeries

section NormedRing

variable {R : Type*} [NormedRing R] {f g : R⟦X⟧}

/-- A formal power series `f : R⟦X⟧` over a normed ring is *convergent* when its radius of
convergence is strictly positive. -/
def IsConvergent (f : R⟦X⟧) : Prop :=
  0 < f.radius

/-- Definitional unfolding of `PowerSeries.IsConvergent`. -/
theorem isConvergent_def (f : R⟦X⟧) : f.IsConvergent ↔ 0 < f.radius :=
  Iff.rfl

/-- Characterization of `PowerSeries.IsConvergent` via positive radius of convergence. -/
@[grind =]
theorem isConvergent_iff (f : R⟦X⟧) : f.IsConvergent ↔ 0 < f.radius :=
  Iff.rfl

/-- Characterization of convergence via restrictedness at some positive radius. -/
theorem isConvergent_iff_exists_isRestricted (f : R⟦X⟧) :
    f.IsConvergent ↔ ∃ r : ℝ, 0 < r ∧ f.IsRestricted r :=
  radius_pos_iff

/-- An entire power series is convergent. -/
theorem IsEntire.isConvergent (hf : f.IsEntire) : f.IsConvergent := by
  rw [isConvergent_iff, radius_eq_top_iff.mpr hf]
  exact ENNReal.zero_lt_top

/-- The zero power series is convergent. -/
@[simp]
theorem isConvergent_zero : (0 : R⟦X⟧).IsConvergent :=
  isEntire_zero.isConvergent

/-- The constant power series `1` is convergent. -/
@[simp]
theorem isConvergent_one : (1 : R⟦X⟧).IsConvergent :=
  isEntire_one.isConvergent

/-- Every constant power series `C a` is convergent. -/
@[simp]
theorem isConvergent_C (a : R) : (C a).IsConvergent :=
  (isEntire_C a).isConvergent

/-- Every monomial power series is convergent. -/
@[simp]
theorem isConvergent_monomial (n : ℕ) (a : R) : (monomial n a).IsConvergent :=
  (isEntire_monomial n a).isConvergent

/-- The variable `X` is convergent. -/
@[simp]
theorem isConvergent_X : (X : R⟦X⟧).IsConvergent :=
  isEntire_X.isConvergent

/-- Every polynomial is convergent as a power series. -/
@[simp]
theorem isConvergent_coe (p : Polynomial R) : (p : R⟦X⟧).IsConvergent :=
  (isEntire_coe p).isConvergent

/-- Sum of two convergent power series is convergent. -/
theorem IsConvergent.add (hf : f.IsConvergent) (hg : g.IsConvergent) : (f + g).IsConvergent :=
  (lt_min hf hg).trans_le (min_radius_le_radius_add f g)

/-- Negation preserves convergence of power series. -/
theorem IsConvergent.neg (hf : f.IsConvergent) : (-f).IsConvergent := by
  rw [isConvergent_iff] at hf ⊢
  obtain ⟨r, hr, hfr⟩ := radius_pos_iff.mp hf
  exact radius_pos_iff.mpr ⟨r, hr, hfr.neg⟩

@[simp]
theorem isConvergent_neg_iff (f : R⟦X⟧) : (-f).IsConvergent ↔ f.IsConvergent :=
  ⟨fun h ↦ neg_neg f ▸ h.neg, IsConvergent.neg⟩

/-- Difference of two convergent power series is convergent. -/
theorem IsConvergent.sub (hf : f.IsConvergent) (hg : g.IsConvergent) : (f - g).IsConvergent := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Product of two convergent power series is convergent. -/
theorem IsConvergent.mul (hf : f.IsConvergent) (hg : g.IsConvergent) : (f * g).IsConvergent :=
  (lt_min hf hg).trans_le (min_radius_le_radius_mul f g)

/-- Left scalar multiplication by `a : R` preserves convergence. -/
theorem IsConvergent.smul (a : R) (hf : f.IsConvergent) : (a • f).IsConvergent := by
  rw [show a • f = C a * f by ext n; simp [smul_eq_mul]]
  exact (isConvergent_C a).mul hf

/-- Finite powers of convergent power series are convergent. -/
theorem IsConvergent.pow (hf : f.IsConvergent) (n : ℕ) : (f ^ n).IsConvergent := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact ih.mul hf

/-- Finite sums of convergent power series are convergent. -/
theorem isConvergent_sum {ι : Type*} (s : Finset ι) (u : ι → R⟦X⟧)
    (hu : ∀ i ∈ s, (u i).IsConvergent) : (∑ i ∈ s, u i).IsConvergent := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

private lemma isRestricted_X_pow_mul_iff {r : ℝ} (hr : r ≠ 0) (k : ℕ) (f : R⟦X⟧) :
    (X ^ k * f).IsRestricted r ↔ f.IsRestricted r := by
  have hpow : (r ^ k) ≠ 0 := pow_ne_zero k hr
  have heq : (fun n : ℕ ↦ ‖coeff (n + k) (X ^ k * f)‖ * r ^ (n + k)) =
      fun n : ℕ ↦ (‖coeff n f‖ * r ^ n) * r ^ k := by
    ext n
    rw [coeff_X_pow_mul', ite_eq_left (Nat.le_add_left k n), Nat.add_sub_cancel, pow_add]
    ring
  rw [PowerSeries.isRestricted_iff', PowerSeries.isRestricted_iff',
    ← tendsto_add_atTop_iff_nat k, heq]
  constructor
  · intro h
    have hm := h.mul_const (r ^ k)⁻¹
    simpa only [zero_mul, mul_assoc, mul_inv_cancel₀ hpow, mul_one] using hm
  · intro h
    simpa only [zero_mul] using h.mul_const (r ^ k)

/-- Multiplication by `X ^ k` preserves and reflects convergence of power series. -/
@[simp]
theorem isConvergent_X_pow_mul_iff (k : ℕ) (f : R⟦X⟧) :
    (X ^ k * f).IsConvergent ↔ f.IsConvergent := by
  simp only [isConvergent_iff, radius_pos_iff]
  constructor
  · rintro ⟨r, hr, hres⟩
    exact ⟨r, hr, (isRestricted_X_pow_mul_iff hr.ne' k f).mp hres⟩
  · rintro ⟨r, hr, hres⟩
    exact ⟨r, hr, (isRestricted_X_pow_mul_iff hr.ne' k f).mpr hres⟩

/-- Coefficient norms of a convergent power series satisfy an exponential-type bound
`‖coeff n f‖ ≤ C * A ^ n`. -/
theorem IsConvergent.exists_bound (hf : f.IsConvergent) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 < A ∧ ∀ n : ℕ, ‖coeff n f‖ ≤ C * A ^ n := by
  obtain ⟨r, hr, hres⟩ := (isConvergent_iff_exists_isRestricted f).mp hf
  obtain ⟨C, hC0, hC⟩ := hres.exists_nonneg_norm_coeff_mul_pow_le
  refine ⟨C, r⁻¹, hC0, inv_pos.mpr hr, fun n ↦ ?_⟩
  have hrn : 0 < r ^ n := pow_pos hr n
  have hle := hC n
  rw [abs_of_pos hr] at hle
  calc ‖coeff n f‖ = (‖coeff n f‖ * r ^ n) * (r⁻¹) ^ n := by
        rw [inv_pow, mul_assoc, mul_inv_cancel₀ hrn.ne', mul_one]
    _ ≤ C * (r⁻¹) ^ n := mul_le_mul_of_nonneg_right hle (by positivity)

end NormedRing

section NormedCommRing

variable {R : Type*} [NormedCommRing R] {f : R⟦X⟧}

/-- Rescaling the variable `X ↦ c X` preserves convergence over any normed commutative ring. -/
theorem IsConvergent.rescale (c : R) (hf : f.IsConvergent) : (rescale c f).IsConvergent := by
  obtain ⟨C, A, hC0, hA, hbd⟩ := hf.exists_bound
  let B : ℝ≥0 := ⟨(‖c‖ + 1) * A, by positivity⟩
  have hB : 0 < B := by change 0 < (‖c‖ + 1) * A; positivity
  let r : ℝ≥0 := B⁻¹
  have hr : (0 : ℝ≥0∞) < (r : ℝ≥0∞) := ENNReal.coe_pos.mpr (inv_pos.mpr hB)
  refine lt_of_lt_of_le hr (le_radius_of_bound (max C 1 * (‖(1 : R)‖ + 1)) (r := r) fun n ↦ ?_)
  rw [coeff_rescale]
  have hcn : ‖c ^ n‖ ≤ (‖(1 : R)‖ + 1) * (‖c‖ + 1) ^ n := by
    cases n with
    | zero => simp [le_add_of_nonneg_right zero_le_one]
    | succ n =>
      calc ‖c ^ (n + 1)‖ ≤ ‖c‖ ^ (n + 1) := norm_pow_le' c (Nat.succ_pos n)
        _ ≤ (‖c‖ + 1) ^ (n + 1) := by gcongr; linarith
        _ ≤ (‖(1 : R)‖ + 1) * (‖c‖ + 1) ^ (n + 1) :=
          le_mul_of_one_le_left (by positivity) (by linarith [norm_nonneg (1 : R)])
  have hmul : ‖c ^ n * coeff n f‖ * (r : ℝ) ^ n ≤
      ((‖(1 : R)‖ + 1) * (‖c‖ + 1) ^ n * (C * A ^ n)) * (r : ℝ) ^ n := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (norm_mul_le _ _).trans (mul_le_mul hcn (hbd n) (norm_nonneg _) (by positivity))
  have hr_eq : (r : ℝ) = ((‖c‖ + 1) * A)⁻¹ := rfl
  have hcancel : (‖c‖ + 1) ^ n * A ^ n * (r : ℝ) ^ n = 1 := by
    rw [hr_eq, ← mul_pow, ← mul_pow, mul_inv_cancel₀]
    · simp
    · positivity
  calc ‖c ^ n * coeff n f‖ * (r : ℝ) ^ n
      ≤ C * (‖(1 : R)‖ + 1) * ((‖c‖ + 1) ^ n * A ^ n * (r : ℝ) ^ n) := by
        nlinarith [hmul]
    _ = C * (‖(1 : R)‖ + 1) := by rw [hcancel, mul_one]
    _ ≤ max C 1 * (‖(1 : R)‖ + 1) := by gcongr; exact le_max_left C 1

end NormedCommRing

section NormedField

variable {K : Type*} [NormedField K] {f g : K⟦X⟧}

/-- Multiplicative inversion of a convergent power series over a normed field is convergent
(including the totalized inverse `0` when the constant coefficient vanishes). -/
theorem IsConvergent.inv (hf : f.IsConvergent) : f⁻¹.IsConvergent := by
  by_cases hf0 : constantCoeff f = 0
  · rw [PowerSeries.inv_eq_zero.mpr hf0]
    exact isConvergent_zero
  obtain ⟨C, A, hC0, hA, hbd⟩ := hf.exists_bound
  set M : ℝ := ‖(constantCoeff f)⁻¹‖
  have hM0 : 0 ≤ M := norm_nonneg _
  set B : ℝ := A * (1 + C * M)
  have hCM : 1 ≤ 1 + C * M := le_add_of_nonneg_right (mul_nonneg hC0 hM0)
  have hB : 0 < B := mul_pos hA (by linarith)
  have hinv_bd : ∀ k : ℕ, ‖coeff k f⁻¹‖ ≤ M * B ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [coeff_inv, ite_eq_left rfl, pow_zero, mul_one]
    · rw [coeff_inv, ite_eq_right hk.ne', neg_mul, norm_neg, norm_mul]
      have hterm : ∀ x ∈ antidiagonal k,
          ‖if x.2 < k then coeff x.1 f * coeff x.2 f⁻¹ else 0‖ ≤
            if x.2 < k then C * M * A ^ k * (1 + C * M) ^ x.2 else 0 := by
        intro x hx
        split_ifs with hx2
        · have hxsum : x.1 + x.2 = k := mem_antidiagonal.mp hx
          have h1 : ‖coeff x.1 f‖ ≤ C * A ^ x.1 := hbd x.1
          have h2 : ‖coeff x.2 f⁻¹‖ ≤ M * (A * (1 + C * M)) ^ x.2 := ih x.2 hx2
          calc ‖coeff x.1 f * coeff x.2 f⁻¹‖
              ≤ (C * A ^ x.1) * (M * (A * (1 + C * M)) ^ x.2) :=
                (norm_mul_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
            _ = C * M * (A ^ x.1 * A ^ x.2) * (1 + C * M) ^ x.2 := by
                rw [mul_pow]; ring
            _ = C * M * A ^ k * (1 + C * M) ^ x.2 := by
                rw [← pow_add, hxsum]
        · rw [norm_zero]
      have hsum_le : ∑ x ∈ antidiagonal k, ‖if x.2 < k then coeff x.1 f * coeff x.2 f⁻¹ else 0‖ ≤
          ∑ j ∈ range k, C * M * A ^ k * (1 + C * M) ^ j := by
        let G : ℕ → ℝ := fun j ↦ if j < k then C * M * A ^ k * (1 + C * M) ^ j else 0
        calc ∑ x ∈ antidiagonal k, ‖if x.2 < k then coeff x.1 f * coeff x.2 f⁻¹ else 0‖
            ≤ ∑ x ∈ antidiagonal k, G x.2 := Finset.sum_le_sum hterm
          _ = ∑ i ∈ range (k + 1), G (k - i) :=
              Nat.sum_antidiagonal_eq_sum_range_succ (fun _ j ↦ G j) k
          _ = ∑ j ∈ range (k + 1), G j := by
              rw [← Finset.sum_range_reflect G (k + 1)]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hi' : i < k + 1 := Finset.mem_range.mp hi
              rw [show k + 1 - 1 - i = k - i by omega]
          _ = ∑ j ∈ range k, C * M * A ^ k * (1 + C * M) ^ j := by
              rw [Finset.sum_range_succ]
              simp only [G, ite_eq_right (lt_irrefl k), add_zero]
              exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_range.mp hj)
      have htelescope : ∑ j ∈ range k, (C * M) * (1 + C * M) ^ j ≤ (1 + C * M) ^ k := by
        have hstep : ∀ j : ℕ, (C * M) * (1 + C * M) ^ j = (1 + C * M) ^ (j + 1) - (1 + C * M) ^ j
            := fun j ↦ by rw [pow_succ]; ring
        have hsum_tel : ∑ j ∈ range k, (C * M) * (1 + C * M) ^ j = (1 + C * M) ^ k - 1 := by
          trans ∑ j ∈ range k, ((1 + C * M) ^ (j + 1) - (1 + C * M) ^ j)
          · exact Finset.sum_congr rfl fun j _ ↦ hstep j
          · exact Finset.sum_range_sub (fun j ↦ (1 + C * M) ^ j) k
        linarith
      calc ‖(constantCoeff f)⁻¹‖ *
              ‖∑ x ∈ antidiagonal k, if x.2 < k then coeff x.1 f * coeff x.2 f⁻¹ else 0‖
          ≤ M * ∑ x ∈ antidiagonal k, ‖if x.2 < k then coeff x.1 f * coeff x.2 f⁻¹ else 0‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) hM0
        _ ≤ M * ∑ j ∈ range k, C * M * A ^ k * (1 + C * M) ^ j :=
            mul_le_mul_of_nonneg_left hsum_le hM0
        _ = M * A ^ k * ∑ j ∈ range k, (C * M) * (1 + C * M) ^ j := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ M * A ^ k * (1 + C * M) ^ k :=
            mul_le_mul_of_nonneg_left htelescope (by positivity)
        _ = M * B ^ k := by rw [mul_pow]; ring
  let r : ℝ≥0 := ⟨B⁻¹, (inv_pos.mpr hB).le⟩
  have hr : (0 : ℝ≥0∞) < (r : ℝ≥0∞) := ENNReal.coe_pos.mpr (inv_pos.mpr hB)
  refine lt_of_lt_of_le hr (le_radius_of_bound M (r := r) fun n ↦ ?_)
  have hr_coe : (r : ℝ) = B⁻¹ := rfl
  rw [hr_coe, inv_pow]
  calc ‖coeff n f⁻¹‖ * (B ^ n)⁻¹ ≤ (M * B ^ n) * (B ^ n)⁻¹ :=
        mul_le_mul_of_nonneg_right (hinv_bd n) (by positivity)
    _ = M := by rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hB.ne'), mul_one]

/-- Rescaling by a nonzero unit `q : Kˣ` preserves and reflects convergence. -/
@[simp]
theorem isConvergent_rescale_iff (q : Kˣ) (f : K⟦X⟧) :
    (rescale (q : K) f).IsConvergent ↔ f.IsConvergent := by
  refine ⟨fun h ↦ ?_, IsConvergent.rescale (q : K)⟩
  have h1 : rescale ((q⁻¹ : Kˣ) : K) (rescale (q : K) f) = f := by
    rw [rescale_rescale, Units.val_inv_eq_inv_val, mul_inv_cancel₀ q.ne_zero, rescale_one]
    rfl
  exact h1 ▸ h.rescale ((q⁻¹ : Kˣ) : K)

variable (K) in
/-- The $K$-subalgebra $K\{x\} \subseteq K⟦X⟧$ of convergent formal power series over a normed
field `K`. -/
noncomputable def convergentSubalgebra : Subalgebra K K⟦X⟧ where
  carrier := {f : K⟦X⟧ | f.IsConvergent}
  mul_mem' hf hg := hf.mul hg
  one_mem' := isConvergent_one
  add_mem' hf hg := hf.add hg
  zero_mem' := isConvergent_zero
  algebraMap_mem' a := by rw [algebraMap_eq]; exact isConvergent_C a

/-- Membership in `PowerSeries.convergentSubalgebra K` means `f.IsConvergent`. -/
@[simp, grind =]
theorem mem_convergentSubalgebra_iff (f : K⟦X⟧) :
    f ∈ convergentSubalgebra K ↔ f.IsConvergent :=
  Iff.rfl

/-- Multiplicative inverse inside `PowerSeries.convergentSubalgebra K`. -/
noncomputable def convergentInv (f : convergentSubalgebra K) : convergentSubalgebra K :=
  ⟨(f : K⟦X⟧)⁻¹, PowerSeries.IsConvergent.inv f.property⟩

@[simp]
theorem coe_convergentInv (f : convergentSubalgebra K) :
    ((convergentInv f : convergentSubalgebra K) : K⟦X⟧) = (f : K⟦X⟧)⁻¹ :=
  rfl

/-- Multiplication of `f` by its convergent inverse equals `1` when `constantCoeff f ≠ 0`. -/
@[simp]
theorem mul_convergentInv (f : convergentSubalgebra K) (hf0 : constantCoeff (f : K⟦X⟧) ≠ 0) :
    f * convergentInv f = 1 :=
  Subtype.ext (PowerSeries.mul_inv_cancel (f : K⟦X⟧) hf0)

/-- The rescaling $K$-algebra automorphism $f(x) \mapsto f(q x)$ on
`PowerSeries.convergentSubalgebra K` for a unit $q \in K^\times$. -/
noncomputable def convergentRescale (q : Kˣ) :
    convergentSubalgebra K ≃ₐ[K] convergentSubalgebra K where
  toFun f := ⟨rescale (q : K) (f : K⟦X⟧),
    (isConvergent_rescale_iff q (f : K⟦X⟧)).mpr ((mem_convergentSubalgebra_iff _).mp f.property)⟩
  invFun f := ⟨rescale ((q⁻¹ : Kˣ) : K) (f : K⟦X⟧),
    (isConvergent_rescale_iff q⁻¹ (f : K⟦X⟧)).mpr ((mem_convergentSubalgebra_iff _).mp f.property)⟩
  left_inv f := Subtype.ext <| by
    dsimp only
    rw [rescale_rescale, Units.val_inv_eq_inv_val, mul_inv_cancel₀ q.ne_zero, rescale_one]
    rfl
  right_inv f := Subtype.ext <| by
    dsimp only
    rw [rescale_rescale, Units.val_inv_eq_inv_val, inv_mul_cancel₀ q.ne_zero, rescale_one]
    rfl
  map_mul' f g := Subtype.ext (map_mul _ _ _)
  map_add' f g := Subtype.ext (map_add _ _ _)
  map_smul' a f := Subtype.ext (by simp [Algebra.smul_def, algebraMap_eq])

/-- Coercion of `convergentRescale q f` to `K⟦X⟧` equals `PowerSeries.rescale q f`. -/
@[simp, grind =]
theorem coe_convergentRescale (q : Kˣ) (f : convergentSubalgebra K) :
    ((convergentRescale q f : convergentSubalgebra K) : K⟦X⟧) = rescale (q : K) (f : K⟦X⟧) :=
  rfl

/-- Coercion of `(convergentRescale q).symm f` to `K⟦X⟧` equals `PowerSeries.rescale q⁻¹ f`. -/
@[simp, grind =]
theorem coe_convergentRescale_symm (q : Kˣ) (f : convergentSubalgebra K) :
    (((convergentRescale q).symm f : convergentSubalgebra K) : K⟦X⟧) =
      rescale ((q : K)⁻¹) (f : K⟦X⟧) := by
  change rescale ((q⁻¹ : Kˣ) : K) (f : K⟦X⟧) = rescale ((q : K)⁻¹) (f : K⟦X⟧)
  rw [Units.val_inv_eq_inv_val]

end NormedField

end PowerSeries

namespace LaurentSeries

section NormedField

variable {K : Type*} [NormedField K] {f g : K⸨X⸩}

/-- A formal Laurent series `f : K⸨X⸩` over a normed field is *convergent* when its power-series
part has positive radius of convergence. -/
def IsConvergent (f : K⸨X⸩) : Prop :=
  PowerSeries.IsConvergent (LaurentSeries.powerSeriesPart f)

/-- Definitional unfolding of `LaurentSeries.IsConvergent`. -/
theorem isConvergent_def (f : K⸨X⸩) :
    f.IsConvergent ↔ PowerSeries.IsConvergent (LaurentSeries.powerSeriesPart f) :=
  Iff.rfl

/-- Characterization of `LaurentSeries.IsConvergent` via `LaurentSeries.powerSeriesPart`. -/
@[grind =]
theorem isConvergent_iff (f : K⸨X⸩) :
    f.IsConvergent ↔ PowerSeries.IsConvergent (LaurentSeries.powerSeriesPart f) :=
  Iff.rfl

private lemma powerSeriesPart_coe (g : K⟦X⟧) :
    LaurentSeries.powerSeriesPart (g : K⸨X⸩) = PowerSeries.divXPowOrder g := by
  ext n
  by_cases hg : g = 0
  · subst hg; simp
  have hord : (g : K⸨X⸩).order = (g.order.toNat : ℤ) := PowerSeries.order_coe g
  rw [LaurentSeries.powerSeriesPart_coeff, hord, ← Nat.cast_add, PowerSeries.coeff_coe,
    ite_eq_right (Int.natCast_nonneg _).not_gt, Int.natAbs_natCast,
    PowerSeries.coeff_divXPowOrder, add_comm n g.order.toNat]

private lemma isConvergent_divXPowOrder_iff (g : K⟦X⟧) :
    (PowerSeries.divXPowOrder g).IsConvergent ↔ g.IsConvergent := by
  by_cases hg : g = 0
  · subst hg; simp
  have h := PowerSeries.isConvergent_X_pow_mul_iff g.order.toNat (PowerSeries.divXPowOrder g)
  rw [PowerSeries.X_pow_order_mul_divXPowOrder] at h
  exact h.symm

/-- Coercing a power series `g : K⟦X⟧` into `K⸨X⸩` preserves and reflects convergence. -/
@[simp]
theorem isConvergent_coe_iff (g : K⟦X⟧) :
    IsConvergent (g : K⸨X⸩) ↔ g.IsConvergent := by
  rw [isConvergent_iff, powerSeriesPart_coe, isConvergent_divXPowOrder_iff]

/-- Every single-term Laurent monomial `c Xⁿ` is convergent. -/
@[simp]
theorem isConvergent_single (n : ℤ) (c : K) :
    IsConvergent (HahnSeries.single n c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [IsConvergent]
  have hpart : LaurentSeries.powerSeriesPart (HahnSeries.single n c) = PowerSeries.C c := by
    ext k
    rw [LaurentSeries.powerSeriesPart_coeff, HahnSeries.order_single hc, PowerSeries.coeff_C]
    rcases k with _ | k
    · simp
    · rw [HahnSeries.coeff_single_of_ne (show n + ((k + 1 : ℕ) : ℤ) ≠ n by omega),
        ite_eq_right (Nat.succ_ne_zero k)]
  rw [isConvergent_iff, hpart]
  exact PowerSeries.isConvergent_C c

/-- The zero Laurent series is convergent. -/
@[simp]
theorem isConvergent_zero : IsConvergent (0 : K⸨X⸩) := by
  simp [IsConvergent]

/-- The unit Laurent series `1` is convergent. -/
@[simp]
theorem isConvergent_one : IsConvergent (1 : K⸨X⸩) := by
  simpa using isConvergent_single 0 (1 : K)

private lemma isConvergent_single_mul_coe (n : ℤ) {g : K⟦X⟧} (hg : g.IsConvergent) :
    IsConvergent (HahnSeries.single n (1 : K) * (g : K⸨X⸩)) := by
  by_cases hg0 : g = 0
  · subst hg0; simp
  have hgnz : (g : K⸨X⸩) ≠ 0 := fun h ↦
    hg0 (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by rw [map_zero]; exact h))
  have h1 : LaurentSeries.powerSeriesPart (HahnSeries.single n (1 : K) * (g : K⸨X⸩)) =
      PowerSeries.divXPowOrder g := by
    ext k
    have hord : (HahnSeries.single n (1 : K) * (g : K⸨X⸩)).order =
        n + (g.order.toNat : ℤ) := by
      rw [HahnSeries.order_mul (by simp) hgnz, HahnSeries.order_single one_ne_zero,
        PowerSeries.order_coe]
    rw [LaurentSeries.powerSeriesPart_coeff, hord, add_assoc, add_comm n,
      HahnSeries.coeff_single_mul_add, one_mul, ← Nat.cast_add, PowerSeries.coeff_coe,
      ite_eq_right (Int.natCast_nonneg _).not_gt, Int.natAbs_natCast,
      PowerSeries.coeff_divXPowOrder, add_comm k g.order.toNat]
  rw [isConvergent_iff, h1]
  exact (isConvergent_divXPowOrder_iff g).mpr hg

/-- A formal Laurent series is convergent if and only if it is `Xⁿ * g` for some `n : ℤ` and a
convergent power series `g : K⟦X⟧`. -/
theorem isConvergent_iff_exists_single_mul (f : K⸨X⸩) :
    f.IsConvergent ↔
      ∃ (n : ℤ) (g : K⟦X⟧), g.IsConvergent ∧ f = HahnSeries.single n 1 * (g : K⸨X⸩) := by
  refine ⟨fun hf ↦ ⟨f.order, LaurentSeries.powerSeriesPart f, hf, ?_⟩, ?_⟩
  · exact (LaurentSeries.single_order_mul_powerSeriesPart f).symm
  · rintro ⟨n, g, hg, rfl⟩
    exact isConvergent_single_mul_coe n hg

/-- Sum of two convergent Laurent series is convergent. -/
theorem IsConvergent.add (hf : f.IsConvergent) (hg : g.IsConvergent) :
    (f + g).IsConvergent := by
  obtain ⟨m, u, hu, rfl⟩ := (isConvergent_iff_exists_single_mul f).mp hf
  obtain ⟨n, v, hv, rfl⟩ := (isConvergent_iff_exists_single_mul g).mp hg
  set k : ℤ := min m n
  have hm : 0 ≤ m - k := sub_nonneg.mpr (min_le_left m n)
  have hn : 0 ≤ n - k := sub_nonneg.mpr (min_le_right m n)
  have hsingle (d : ℤ) (hd : 0 ≤ d) (w : K⟦X⟧) :
      HahnSeries.single (k + d) (1 : K) * (w : K⸨X⸩) =
        HahnSeries.single k (1 : K) * ((PowerSeries.X ^ d.toNat * w : K⟦X⟧) : K⸨X⸩) := by
    rw [PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_X,
      HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow, Int.toNat_of_nonneg hd,
      ← mul_assoc, HahnSeries.single_mul_single, one_mul]
  have hsum :
      HahnSeries.single m (1 : K) * (u : K⸨X⸩) + HahnSeries.single n (1 : K) * (v : K⸨X⸩) =
        HahnSeries.single k (1 : K) *
          (((PowerSeries.X ^ (m - k).toNat * u + PowerSeries.X ^ (n - k).toNat * v : K⟦X⟧)) :
            K⸨X⸩) := by
    calc HahnSeries.single m (1 : K) * (u : K⸨X⸩) + HahnSeries.single n (1 : K) * (v : K⸨X⸩)
        = HahnSeries.single (k + (m - k)) (1 : K) * (u : K⸨X⸩) +
            HahnSeries.single (k + (n - k)) (1 : K) * (v : K⸨X⸩) := by simp
      _ = HahnSeries.single k (1 : K) * ((PowerSeries.X ^ (m - k).toNat * u : K⟦X⟧) : K⸨X⸩) +
            HahnSeries.single k (1 : K) * ((PowerSeries.X ^ (n - k).toNat * v : K⟦X⟧) : K⸨X⸩)
          := by rw [hsingle (m - k) hm u, hsingle (n - k) hn v]
      _ = _ := by rw [PowerSeries.coe_add, mul_add]
  rw [hsum]
  exact isConvergent_single_mul_coe k
    (((PowerSeries.isConvergent_X_pow_mul_iff _ u).mpr hu).add
      ((PowerSeries.isConvergent_X_pow_mul_iff _ v).mpr hv))

/-- Negation preserves convergence of Laurent series. -/
theorem IsConvergent.neg (hf : f.IsConvergent) : (-f).IsConvergent := by
  obtain ⟨n, g, hg, rfl⟩ := (isConvergent_iff_exists_single_mul f).mp hf
  rw [show -(HahnSeries.single n (1 : K) * (g : K⸨X⸩)) =
    HahnSeries.single n (1 : K) * ((-g : K⟦X⟧) : K⸨X⸩) by simp [PowerSeries.coe_neg]]
  exact isConvergent_single_mul_coe n hg.neg

/-- Difference of two convergent Laurent series is convergent. -/
theorem IsConvergent.sub (hf : f.IsConvergent) (hg : g.IsConvergent) :
    (f - g).IsConvergent := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Product of two convergent Laurent series is convergent. -/
theorem IsConvergent.mul (hf : f.IsConvergent) (hg : g.IsConvergent) :
    (f * g).IsConvergent := by
  obtain ⟨m, u, hu, rfl⟩ := (isConvergent_iff_exists_single_mul f).mp hf
  obtain ⟨n, v, hv, rfl⟩ := (isConvergent_iff_exists_single_mul g).mp hg
  have hprod :
      (HahnSeries.single m (1 : K) * (u : K⸨X⸩)) * (HahnSeries.single n (1 : K) * (v : K⸨X⸩)) =
        HahnSeries.single (m + n) (1 : K) * ((u * v : K⟦X⟧) : K⸨X⸩) := by
    rw [PowerSeries.coe_mul]
    calc (HahnSeries.single m (1 : K) * (u : K⸨X⸩)) * (HahnSeries.single n (1 : K) * (v : K⸨X⸩))
        = (HahnSeries.single m (1 : K) * HahnSeries.single n (1 : K)) *
            ((u : K⸨X⸩) * (v : K⸨X⸩)) := by ring
      _ = HahnSeries.single (m + n) (1 : K) * ((u : K⸨X⸩) * (v : K⸨X⸩)) := by
            rw [HahnSeries.single_mul_single, one_mul]
  rw [hprod]
  exact isConvergent_single_mul_coe (m + n) (hu.mul hv)

/-- Multiplicative inverse of a convergent Laurent series is convergent. -/
theorem IsConvergent.inv (hf : f.IsConvergent) : f⁻¹.IsConvergent := by
  by_cases hf0 : f = 0
  · subst hf0; simp
  have hpart0 : PowerSeries.constantCoeff (LaurentSeries.powerSeriesPart f) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff,
      Nat.cast_zero, add_zero]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hf0
  have hinv_eq : f⁻¹ = HahnSeries.single (-f.order) (1 : K) *
      (((LaurentSeries.powerSeriesPart f)⁻¹ : K⟦X⟧) : K⸨X⸩) := by
    refine inv_eq_of_mul_eq_one_right ?_
    calc f * (HahnSeries.single (-f.order) (1 : K) *
            (((LaurentSeries.powerSeriesPart f)⁻¹ : K⟦X⟧) : K⸨X⸩))
        = (HahnSeries.single f.order (1 : K) * (LaurentSeries.powerSeriesPart f : K⸨X⸩)) *
            (HahnSeries.single (-f.order) (1 : K) *
              (((LaurentSeries.powerSeriesPart f)⁻¹ : K⟦X⟧) : K⸨X⸩)) := by
          rw [LaurentSeries.single_order_mul_powerSeriesPart]
      _ = (HahnSeries.single f.order (1 : K) * HahnSeries.single (-f.order) (1 : K)) *
            (((LaurentSeries.powerSeriesPart f *
              (LaurentSeries.powerSeriesPart f)⁻¹ : K⟦X⟧) : K⸨X⸩)) := by
          rw [PowerSeries.coe_mul]; ring
      _ = 1 := by
          rw [HahnSeries.single_mul_single, add_neg_cancel, one_mul,
            PowerSeries.mul_inv_cancel _ hpart0, PowerSeries.coe_one, HahnSeries.single_zero_one,
            mul_one]
  rw [hinv_eq]
  exact isConvergent_single_mul_coe (-f.order) (PowerSeries.IsConvergent.inv hf)

/-- Division of two convergent Laurent series is convergent. -/
theorem IsConvergent.div (hf : f.IsConvergent) (hg : g.IsConvergent) :
    (f / g).IsConvergent := by
  rw [div_eq_mul_inv]
  exact hf.mul hg.inv

/-- Rescaling by a nonzero unit `q : Kˣ` preserves and reflects convergence of Laurent series. -/
@[simp]
theorem isConvergent_rescale_iff (q : Kˣ) (f : K⸨X⸩) :
    IsConvergent (TauCeti.LaurentSeries.rescale q f) ↔ f.IsConvergent := by
  have hf_res : ∀ (u : Kˣ) (h : K⸨X⸩), h.IsConvergent →
      IsConvergent (TauCeti.LaurentSeries.rescale u h) := by
    intro u h hh
    obtain ⟨n, g, hg, rfl⟩ := (isConvergent_iff_exists_single_mul h).mp hh
    have hs : HahnSeries.single n ((↑(u ^ n) : K) * 1) *
          TauCeti.LaurentSeries.rescale u (g : K⸨X⸩) =
        HahnSeries.single n (1 : K) *
          ((((u ^ n : Kˣ) : K) • PowerSeries.rescale (u : K) g : K⟦X⟧) : K⸨X⸩) := by
      rw [TauCeti.LaurentSeries.rescale_coe, PowerSeries.coe_smul]
      change HahnSeries.single n ((↑(u ^ n) : K) * 1) *
            ((PowerSeries.rescale (u : K) g : K⟦X⟧) : K⸨X⸩) =
          HahnSeries.single n (1 : K) *
            (((u ^ n : Kˣ) : K) • ((PowerSeries.rescale (u : K) g : K⟦X⟧) : K⸨X⸩))
      rw [← TauCeti.laurentSeries_algebraMap_mul_eq_smul,
        show HahnSeries.single n ((↑(u ^ n) : K) * 1) =
          algebraMap K K⸨X⸩ ((u ^ n : Kˣ) : K) * HahnSeries.single n 1 by
            ext m
            rw [TauCeti.LaurentSeries.coeff_algebraMap_mul]
            simp [HahnSeries.coeff_single],
        mul_assoc, mul_left_comm (HahnSeries.single n 1)]
    rw [map_mul, TauCeti.LaurentSeries.rescale_single, hs]
    exact isConvergent_single_mul_coe n
      (((PowerSeries.isConvergent_rescale_iff u g).mpr hg).smul _)
  refine ⟨fun h ↦ ?_, hf_res q f⟩
  have hinv := hf_res q⁻¹ _ h
  simpa [← AlgEquiv.mul_apply, ← map_mul] using hinv

variable (K) in
/-- The subfield $K[x^{-1}]\{x\} \subseteq K⸨X⸩$ of convergent formal Laurent series over a
normed field `K`. -/
noncomputable def convergentSubfield : Subfield K⸨X⸩ where
  carrier := {f : K⸨X⸩ | f.IsConvergent}
  mul_mem' hf hg := hf.mul hg
  one_mem' := isConvergent_one
  add_mem' hf hg := hf.add hg
  zero_mem' := isConvergent_zero
  neg_mem' hf := hf.neg
  inv_mem' := @fun _ hf ↦ LaurentSeries.IsConvergent.inv hf

/-- Membership in `LaurentSeries.convergentSubfield K` means `f.IsConvergent`. -/
@[simp, grind =]
theorem mem_convergentSubfield_iff (f : K⸨X⸩) :
    f ∈ convergentSubfield K ↔ f.IsConvergent :=
  Iff.rfl

variable (K) in
/-- The $K$-subalgebra $K[x^{-1}]\{x\} \subseteq K⸨X⸩$ of convergent Laurent series over `K`. -/
noncomputable def convergentSubalgebra : Subalgebra K K⸨X⸩ where
  __ := convergentSubfield K
  algebraMap_mem' a := by
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq]
    change ((PowerSeries.C a : K⟦X⟧) : K⸨X⸩) ∈ convergentSubfield K
    rw [mem_convergentSubfield_iff, PowerSeries.coe_C, HahnSeries.C_apply]
    exact isConvergent_single 0 a

/-- Membership in `LaurentSeries.convergentSubalgebra K` means `f.IsConvergent`. -/
@[simp, grind =]
theorem mem_convergentSubalgebra_iff (f : K⸨X⸩) :
    f ∈ convergentSubalgebra K ↔ f.IsConvergent :=
  Iff.rfl

end NormedField

end LaurentSeries

/-! ### Positive and negative convergence witnesses -/

section Witnesses

/-- Positive witness: the geometric power series $\sum_{n \ge 0} x^n$ is convergent in
`ℂ⟦X⟧`. -/
theorem PowerSeries.isConvergent_geom : (PowerSeries.mk fun _ : ℕ ↦ (1 : ℂ)).IsConvergent := by
  rw [PowerSeries.isConvergent_iff,
    show (PowerSeries.mk fun _ : ℕ ↦ (1 : ℂ)) = PowerSeries.mk fun n : ℕ ↦ (1 : ℂ) ^ n by
      ext n; simp,
    PowerSeries.radius_mk_pow (1 : ℂ)]
  simp

/-- Positive witness: the meromorphic Laurent series $x^{-1} \sum_{n \ge 0} x^n$ is convergent in
`ℂ⸨X⸩`. -/
theorem LaurentSeries.isConvergent_inv_X_mul_geom :
    LaurentSeries.IsConvergent
      (HahnSeries.single (-1) (1 : ℂ) * ((PowerSeries.mk fun _ : ℕ ↦ (1 : ℂ) : ℂ⟦X⟧) : ℂ⸨X⸩))
    :=
  (LaurentSeries.isConvergent_single (-1) 1).mul
    ((LaurentSeries.isConvergent_coe_iff _).mpr PowerSeries.isConvergent_geom)

private lemma euler_not_isRestricted {r : ℝ} (hr : 0 < r) :
    ¬ (PowerSeries.mk fun n : ℕ ↦ (-1 : ℂ) ^ n * (n.factorial : ℂ)).IsRestricted r := by
  intro hres
  obtain ⟨C, _, hbd⟩ := hres.exists_nonneg_norm_coeff_mul_pow_le
  let M : ℝ := max C 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨k, hk⟩ := ((Real.summable_pow_div_factorial r⁻¹).tendsto_atTop_zero.eventually
    (gt_mem_nhds (inv_pos.mpr hM))).exists
  have hfac : (k.factorial : ℝ) * r ^ k ≤ M := by
    have h1 := hbd k
    rw [PowerSeries.coeff_mk, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, abs_of_pos hr] at h1
    exact h1.trans (le_max_left _ _)
  have hinv : M⁻¹ ≤ (r⁻¹) ^ k / (k.factorial : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr k.factorial_pos)]
    calc M⁻¹ * (k.factorial : ℝ) ≤ (((k.factorial : ℝ) * r ^ k)⁻¹) * (k.factorial : ℝ) := by
          gcongr
      _ = (r⁻¹) ^ k := by
          rw [mul_inv, inv_pow]; field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
  exact hinv.not_gt hk

/-- Negative witness: Euler's divergent power series $\sum_{n \ge 0} (-1)^n n! x^n$ is not
convergent in `ℂ⟦X⟧`. -/
theorem PowerSeries.not_isConvergent_euler :
    ¬ (PowerSeries.mk fun n : ℕ ↦ (-1 : ℂ) ^ n * (n.factorial : ℂ)).IsConvergent := by
  rw [PowerSeries.isConvergent_iff_exists_isRestricted]
  rintro ⟨r, hr, hres⟩
  exact euler_not_isRestricted hr hres

/-- Negative witness: Euler's divergent power series coerced to `ℂ⸨X⸩` is not convergent. -/
theorem LaurentSeries.not_isConvergent_euler :
    ¬ LaurentSeries.IsConvergent
      ((PowerSeries.mk fun n : ℕ ↦ (-1 : ℂ) ^ n * (n.factorial : ℂ) : ℂ⟦X⟧) : ℂ⸨X⸩) := by
  rw [LaurentSeries.isConvergent_coe_iff]
  exact PowerSeries.not_isConvergent_euler

end Witnesses
