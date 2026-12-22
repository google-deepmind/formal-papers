module

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Kingman Coalescent Pure-Death Generator and Fisher–Wright Polynomial Moments

This module constructs the Kingman coalescent pure-death rate matrix and the exact polynomial
moment semigroup of the one-dimensional Fisher–Wright diffusion on $[0, 1]$ with diffusion
parameter $D \ge 0$ (infinitesimal generator $(L_D f)(s) = D\,s(1 - s)\,f''(s)$):

1. **Kingman coalescent pure-death generator**: `ProbabilityTheory.coalescentDeathGenerator`,
   explicit row action `ProbabilityTheory.coalescentDeathGenerator_mulVec`, and Markov generator
   property `ProbabilityTheory.isMarkovGenerator_coalescentDeathGenerator` for $D \ge 0$.
2. **Fisher–Wright polynomial moment semigroup**: `ProbabilityTheory.fwPolyMomentReal` and
   `ProbabilityTheory.fwPolyMoment`, consistency across truncation dimensions, exact Kolmogorov
   differential equation `ProbabilityTheory.hasDerivAt_fwPolyMomentReal`, closed-form low-degree
   moments ($n = 0, 1, 2$), $[0, 1]$-bounds, the Chapman–Kolmogorov identity
   `ProbabilityTheory.fwPolyMoment_add`, sharp centered second-moment and fourth-moment bounds,
   and joint continuity.
3. **Evaluation and parameter-sharpness witnesses**: `ProbabilityTheory.fwPolyMoment_half_witness`
   and `ProbabilityTheory.not_isMarkovGenerator_coalescentDeathGenerator_neg`.

Every result in this module is proved under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `ProbabilityTheory.coalescentDeathGenerator`,
  `ProbabilityTheory.coalescentDeathGenerator_mulVec`,
  `ProbabilityTheory.isMarkovGenerator_coalescentDeathGenerator`.
* `ProbabilityTheory.fwPolyMomentReal`, `ProbabilityTheory.fwPolyMoment`,
  `ProbabilityTheory.fwPolyMomentReal_eq_sum_of_le`, `ProbabilityTheory.fwPolyMoment_eq_sum_of_le`,
  `ProbabilityTheory.hasDerivAt_fwPolyMomentReal`, `ProbabilityTheory.fwPolyMoment_deg_zero`,
  `ProbabilityTheory.fwPolyMoment_deg_one`, `ProbabilityTheory.fwPolyMoment_deg_two`,
  `ProbabilityTheory.fwPolyMoment_nonneg`, `ProbabilityTheory.fwPolyMoment_le_one`,
  `ProbabilityTheory.fwPolyMoment_add`.
* `ProbabilityTheory.fwPolyMoment_centered_two_eq`,
  `ProbabilityTheory.fwPolyMoment_centered_two_nonneg`,
  `ProbabilityTheory.fwPolyMoment_centered_two_le`,
  `ProbabilityTheory.fwPolyMoment_centered_four_le`,
  `ProbabilityTheory.continuous_fwPolyMomentReal`, `ProbabilityTheory.continuous_fwPolyMoment`.
* `ProbabilityTheory.fwPolyMoment_half_witness`,
  `ProbabilityTheory.not_isMarkovGenerator_coalescentDeathGenerator_neg`.

## References

* Siva Athreya, Frank den Hollander, Adrian Röllin, *The Moran model with random resampling
  rates*, arXiv:2402.01333 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped Matrix NNReal Topology unitInterval

namespace ProbabilityTheory

/-! ### 1. Kingman coalescent pure-death generator and polynomial moment semigroup -/

section CoalescentGenerator

/-- **Kingman coalescent pure-death generator** on `Fin (m + 1)` with diffusion parameter `D : ℝ`:
state `i ≥ 2` transitions to `i - 1` at rate `D * i * (i - 1)`, diagonal entries equal
`-D * i * (i - 1)`, and states `0` and `1` are absorbing. -/
def coalescentDeathGenerator (D : ℝ) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    if 2 ≤ i.val ∧ j.val + 1 = i.val then D * (i.val : ℝ) * ((i.val : ℝ) - 1)
    else if j = i then -(D * (i.val : ℝ) * ((i.val : ℝ) - 1))
    else 0

/-- Definitional expansion of `ProbabilityTheory.coalescentDeathGenerator`. -/
theorem coalescentDeathGenerator_def (D : ℝ) (m : ℕ) :
    coalescentDeathGenerator D m = Matrix.of fun i j : Fin (m + 1) ↦
      if 2 ≤ i.val ∧ j.val + 1 = i.val then D * (i.val : ℝ) * ((i.val : ℝ) - 1)
      else if j = i then -(D * (i.val : ℝ) * ((i.val : ℝ) - 1))
      else 0 := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.coalescentDeathGenerator`. -/
@[simp, grind =]
theorem coalescentDeathGenerator_apply (D : ℝ) (m : ℕ) (i j : Fin (m + 1)) :
    coalescentDeathGenerator D m i j =
      if 2 ≤ i.val ∧ j.val + 1 = i.val then D * (i.val : ℝ) * ((i.val : ℝ) - 1)
      else if j = i then -(D * (i.val : ℝ) * ((i.val : ℝ) - 1))
      else 0 := by rfl

/-- Every row `i` with `i.val < 2` of `coalescentDeathGenerator D m` vanishes identically. -/
theorem coalescentDeathGenerator_apply_of_lt_two (D : ℝ) (m : ℕ) {i : Fin (m + 1)}
    (hi : i.val < 2) (j : Fin (m + 1)) : coalescentDeathGenerator D m i j = 0 := by
  rw [coalescentDeathGenerator_apply]
  split_ifs with h1 h2
  · omega
  · have hcases : i.val = 0 ∨ i.val = 1 := by omega
    rcases hcases with h0 | h0 <;> simp [h0]
  · rfl

/-- Action of `coalescentDeathGenerator D m` on a column vector `v : Fin (m + 1) → ℝ`: vanishes
for `i.val < 2` and equals `D * i * (i - 1) * (v (i - 1) - v i)` for `2 ≤ i.val`. -/
theorem coalescentDeathGenerator_mulVec (D : ℝ) (m : ℕ) (v : Fin (m + 1) → ℝ)
    (i : Fin (m + 1)) :
    (coalescentDeathGenerator D m *ᵥ v) i =
      if h : 2 ≤ i.val then
        D * (i.val : ℝ) * ((i.val : ℝ) - 1) * (v ⟨i.val - 1, by omega⟩ - v i)
      else 0 := by
  simp only [Matrix.mulVec, dotProduct]
  split_ifs with hi
  · let prev : Fin (m + 1) := ⟨i.val - 1, by omega⟩
    have hprev_ne : prev ≠ i := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [prev] at this; omega
    have hsum : ∑ j : Fin (m + 1), coalescentDeathGenerator D m i j * v j =
        coalescentDeathGenerator D m i prev * v prev +
          coalescentDeathGenerator D m i i * v i := by
      have hpair : ∑ j ∈ ({prev, i} : Finset (Fin (m + 1))),
          coalescentDeathGenerator D m i j * v j =
          coalescentDeathGenerator D m i prev * v prev +
            coalescentDeathGenerator D m i i * v i :=
        Finset.sum_pair hprev_ne
      rw [← hpair]
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hj1 : j.val + 1 ≠ i.val := fun heq ↦ hj.1 (Fin.ext (by dsimp only [prev]; omega))
      simp [coalescentDeathGenerator_apply, hj1, hj.2]
    rw [hsum, coalescentDeathGenerator_apply, coalescentDeathGenerator_apply]
    have hprev_eq : 2 ≤ i.val ∧ prev.val + 1 = i.val := ⟨hi, by dsimp only [prev]; omega⟩
    have hi_ne : ¬ (2 ≤ i.val ∧ i.val + 1 = i.val) := fun h ↦ by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hprev_eq h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hi_ne,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    ring
  · push Not at hi
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [coalescentDeathGenerator_apply_of_lt_two D m hi j, zero_mul]

/-- For every `0 ≤ D` and `m : ℕ`, `coalescentDeathGenerator D m` is a finite-state Markov
generator (`Matrix.IsMarkovGenerator`). -/
theorem isMarkovGenerator_coalescentDeathGenerator {D : ℝ} (hD : 0 ≤ D) (m : ℕ) :
    (coalescentDeathGenerator D m).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [coalescentDeathGenerator_apply]
    split_ifs with h1 h2
    · have hi1 : (0 : ℝ) ≤ (i.val : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast (show 1 ≤ i.val by omega)
        linarith
      exact mul_nonneg (mul_nonneg hD (Nat.cast_nonneg _)) hi1
    · exact absurd h2.symm hij
    · exact le_rfl
  · have hmul := coalescentDeathGenerator_mulVec D m (fun _ ↦ (1 : ℝ)) i
    simp only [Matrix.mulVec, dotProduct, mul_one, sub_self, mul_zero] at hmul
    rw [hmul]; split_ifs <;> rfl

private lemma coalescentDeathGenerator_pow_embed (D : ℝ) {n m : ℕ} (hnm : n ≤ m) (k : ℕ) :
    (∀ (i : Fin (n + 1)) (j : Fin (m + 1)), n < j.val →
      (coalescentDeathGenerator D m ^ k) (Fin.castLE (Nat.succ_le_succ hnm) i) j = 0) ∧
    (∀ (i j : Fin (n + 1)),
      (coalescentDeathGenerator D m ^ k)
          (Fin.castLE (Nat.succ_le_succ hnm) i) (Fin.castLE (Nat.succ_le_succ hnm) j) =
        (coalescentDeathGenerator D n ^ k) i j) := by
  let hnm1 : n + 1 ≤ m + 1 := Nat.succ_le_succ hnm
  induction k with
  | zero =>
    refine ⟨fun i j hj ↦ ?_, fun i j ↦ ?_⟩
    · rw [pow_zero, Matrix.one_apply_ne]
      intro h; have := congrArg Fin.val h; simp at this; omega
    · simp only [pow_zero, Matrix.one_apply]
      congr 1; exact propext ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h),
        fun h ↦ by subst h; rfl⟩
  | succ k ih =>
    have hstep_zero : ∀ (r : Fin (n + 1)) (j : Fin (m + 1)), n < j.val →
        coalescentDeathGenerator D m (Fin.castLE hnm1 r) j = 0 := fun r j hj ↦ by
      rw [coalescentDeathGenerator_apply]
      split_ifs with h1 h2
      · simp at h1; omega
      · have := congrArg Fin.val h2; simp at this; omega
      · rfl
    have hstep_eq : ∀ (r j : Fin (n + 1)),
        coalescentDeathGenerator D m (Fin.castLE hnm1 r) (Fin.castLE hnm1 j) =
          coalescentDeathGenerator D n r j := fun r j ↦ by
      simp only [coalescentDeathGenerator_apply, Fin.val_castLE]
      congr 2; exact propext ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h),
        fun h ↦ by subst h; rfl⟩
    refine ⟨fun i j hj ↦ ?_, fun i j ↦ ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hr : n < r.val
      · rw [ih.1 i r hr, zero_mul]
      · push Not at hr
        let r' : Fin (n + 1) := ⟨r.val, by omega⟩
        have hr_eq : r = Fin.castLE hnm1 r' := Fin.ext rfl
        rw [hr_eq, hstep_zero r' j hj, mul_zero]
    · rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      let emb : Fin (n + 1) ↪ Fin (m + 1) :=
        ⟨Fin.castLE hnm1, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hsub :
          ∑ r ∈ Finset.univ.map emb,
              (coalescentDeathGenerator D m ^ k) (Fin.castLE hnm1 i) r *
                coalescentDeathGenerator D m r (Fin.castLE hnm1 j) =
            ∑ r : Fin (m + 1),
              (coalescentDeathGenerator D m ^ k) (Fin.castLE hnm1 i) r *
                coalescentDeathGenerator D m r (Fin.castLE hnm1 j) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
        have hr_gt : n < r.val := by
          by_contra hle; push Not at hle
          exact hr (Finset.mem_map.mpr ⟨⟨r.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        rw [ih.1 i r hr_gt, zero_mul]
      rw [← hsub, Finset.sum_map]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change (coalescentDeathGenerator D m ^ k) (Fin.castLE hnm1 i) (Fin.castLE hnm1 r) *
          coalescentDeathGenerator D m (Fin.castLE hnm1 r) (Fin.castLE hnm1 j) = _
      rw [ih.2 i r, hstep_eq r j]

private lemma exp_coalescentDeathGenerator_embed (D u : ℝ) {n m : ℕ} (hnm : n ≤ m) :
    (∀ (i : Fin (n + 1)) (j : Fin (m + 1)), n < j.val →
      NormedSpace.exp (u • coalescentDeathGenerator D m)
        (Fin.castLE (Nat.succ_le_succ hnm) i) j = 0) ∧
    (∀ (i j : Fin (n + 1)),
      NormedSpace.exp (u • coalescentDeathGenerator D m)
          (Fin.castLE (Nat.succ_le_succ hnm) i) (Fin.castLE (Nat.succ_le_succ hnm) j) =
        NormedSpace.exp (u • coalescentDeathGenerator D n) i j) := by
  let hnm1 : n + 1 ≤ m + 1 := Nat.succ_le_succ hnm
  have hhas (d : ℕ) (a b : Fin (d + 1)) :
      HasSum (fun k : ℕ ↦
          ((k.factorial : ℝ)⁻¹ * u ^ k) * (coalescentDeathGenerator D d ^ k) a b)
        (NormedSpace.exp (u • coalescentDeathGenerator D d) a b) := by
    let eval : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ →+ ℝ :=
      ⟨⟨fun A ↦ A a b, rfl⟩, fun _ _ ↦ rfl⟩
    have hseries : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) •
        (u • coalescentDeathGenerator D d) ^ k)
        (NormedSpace.exp (u • coalescentDeathGenerator D d)) := by
      open scoped Matrix.Norms.Operator in
      exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (u • coalescentDeathGenerator D d)
    have hcont : Continuous eval :=
      (continuous_apply b).comp (continuous_apply a)
    refine (hseries.map eval hcont).congr_fun fun k ↦ ?_
    change ((k.factorial : ℝ)⁻¹ * u ^ k) * (coalescentDeathGenerator D d ^ k) a b =
      (((k.factorial : ℝ)⁻¹) • ((u • coalescentDeathGenerator D d) ^ k)) a b
    rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
  refine ⟨fun i j hj ↦ ?_, fun i j ↦ ?_⟩
  · have h0 : HasSum (fun k : ℕ ↦
        ((k.factorial : ℝ)⁻¹ * u ^ k) *
          (coalescentDeathGenerator D m ^ k) (Fin.castLE hnm1 i) j) 0 := by
      simp [(coalescentDeathGenerator_pow_embed D hnm _).1 i j hj]
    exact (hhas m (Fin.castLE hnm1 i) j).unique h0
  · have heq := (hhas m (Fin.castLE hnm1 i) (Fin.castLE hnm1 j)).congr_fun fun k ↦ by
      rw [(coalescentDeathGenerator_pow_embed D hnm k).2 i j]
    exact heq.unique (hhas n i j)

/-- Real-time extension of the Fisher–Wright polynomial moment semigroup. -/
def fwPolyMomentReal (D u : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  ∑ j : Fin (n + 1),
    NormedSpace.exp (u • coalescentDeathGenerator D n) (Fin.last n) j * s ^ j.val

/-- Definitional expansion of `ProbabilityTheory.fwPolyMomentReal`. -/
theorem fwPolyMomentReal_def (D u : ℝ) (n : ℕ) (s : ℝ) :
    fwPolyMomentReal D u n s =
      ∑ j : Fin (n + 1),
        NormedSpace.exp (u • coalescentDeathGenerator D n) (Fin.last n) j * s ^ j.val := by rfl

/-- **Fisher–Wright polynomial moment** of degree `n` at nonnegative time `t : ℝ≥0`, parameter
`D : ℝ`, and initial allele frequency `s : ℝ`:
`∑ j : Fin (n + 1), exp (t • coalescentDeathGenerator D n) (Fin.last n) j * s ^ j.val`. -/
def fwPolyMoment (D : ℝ) (t : ℝ≥0) (n : ℕ) (s : ℝ) : ℝ :=
  ∑ j : Fin (n + 1),
    NormedSpace.exp ((t : ℝ) • coalescentDeathGenerator D n) (Fin.last n) j * s ^ j.val

/-- Definitional expansion of `ProbabilityTheory.fwPolyMoment`. -/
theorem fwPolyMoment_def (D : ℝ) (t : ℝ≥0) (n : ℕ) (s : ℝ) :
    fwPolyMoment D t n s =
      ∑ j : Fin (n + 1),
        NormedSpace.exp ((t : ℝ) • coalescentDeathGenerator D n) (Fin.last n) j * s ^ j.val := by
  rfl

/-- `fwPolyMomentReal` at nonnegative real time `(t : ℝ)` coincides with `fwPolyMoment`. -/
@[simp, grind =]
theorem fwPolyMomentReal_coe (D : ℝ) (t : ℝ≥0) (n : ℕ) (s : ℝ) :
    fwPolyMomentReal D (t : ℝ) n s = fwPolyMoment D t n s := by rfl

/-- Truncation consistency for `fwPolyMomentReal`: for every `n ≤ m`, row `n` of
`exp (u • coalescentDeathGenerator D m)` acting on `j ↦ s ^ j.val` equals `fwPolyMomentReal`. -/
theorem fwPolyMomentReal_eq_sum_of_le (D u : ℝ) {n m : ℕ} (hnm : n ≤ m) (s : ℝ) :
    ∑ j : Fin (m + 1),
        NormedSpace.exp (u • coalescentDeathGenerator D m) ⟨n, by omega⟩ j * s ^ j.val =
      fwPolyMomentReal D u n s := by
  let hnm1 : n + 1 ≤ m + 1 := Nat.succ_le_succ hnm
  let emb : Fin (n + 1) ↪ Fin (m + 1) :=
    ⟨Fin.castLE hnm1, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hlast : (⟨n, by omega⟩ : Fin (m + 1)) = Fin.castLE hnm1 (Fin.last n) := Fin.ext rfl
  rw [hlast]
  have hsub :
      ∑ j ∈ Finset.univ.map emb,
          NormedSpace.exp (u • coalescentDeathGenerator D m)
            (Fin.castLE hnm1 (Fin.last n)) j * s ^ j.val =
        ∑ j : Fin (m + 1),
          NormedSpace.exp (u • coalescentDeathGenerator D m)
            (Fin.castLE hnm1 (Fin.last n)) j * s ^ j.val := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have hj_gt : n < j.val := by
      by_contra hle; push Not at hle
      exact hj (Finset.mem_map.mpr ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [(exp_coalescentDeathGenerator_embed D u hnm).1 (Fin.last n) j hj_gt, zero_mul]
  rw [← hsub, Finset.sum_map, fwPolyMomentReal_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change NormedSpace.exp (u • coalescentDeathGenerator D m)
      (Fin.castLE hnm1 (Fin.last n)) (Fin.castLE hnm1 j) *
      s ^ (Fin.castLE hnm1 j).val = _
  rw [(exp_coalescentDeathGenerator_embed D u hnm).2 (Fin.last n) j, Fin.val_castLE]

/-- Truncation consistency for `fwPolyMoment`: for every `n ≤ m`, row `n` of
`exp ((t : ℝ) • coalescentDeathGenerator D m)` acting on `j ↦ s ^ j.val` equals
`fwPolyMoment D t n s`. -/
theorem fwPolyMoment_eq_sum_of_le (D : ℝ) (t : ℝ≥0) {n m : ℕ} (hnm : n ≤ m) (s : ℝ) :
    ∑ j : Fin (m + 1),
        NormedSpace.exp ((t : ℝ) • coalescentDeathGenerator D m) ⟨n, by omega⟩ j * s ^ j.val =
      fwPolyMoment D t n s :=
  fwPolyMomentReal_eq_sum_of_le D (t : ℝ) hnm s

/-- At time `0`, `fwPolyMomentReal` evaluates to the monomial `s ^ n`. -/
@[simp, grind =]
theorem fwPolyMomentReal_zero (D : ℝ) (n : ℕ) (s : ℝ) : fwPolyMomentReal D 0 n s = s ^ n := by
  rw [fwPolyMomentReal_def]
  simp [Matrix.one_apply]

/-- At time `0`, `fwPolyMoment` evaluates to the monomial `s ^ n`. -/
@[simp, grind =]
theorem fwPolyMoment_zero (D : ℝ) (n : ℕ) (s : ℝ) : fwPolyMoment D 0 n s = s ^ n := by
  simpa only [← fwPolyMomentReal_coe, NNReal.coe_zero] using fwPolyMomentReal_zero D n s

/-- **Exact Kolmogorov ODE** for `fwPolyMomentReal`:
`d/du fwPolyMomentReal D u n s = 0` for `n < 2` and
`D * n * (n - 1) * (fwPolyMomentReal D u (n - 1) s - fwPolyMomentReal D u n s)` for `2 ≤ n`. -/
theorem hasDerivAt_fwPolyMomentReal (D u : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ fwPolyMomentReal D r n s)
      (if 2 ≤ n then
        D * (n : ℝ) * ((n : ℝ) - 1) *
          (fwPolyMomentReal D u (n - 1) s - fwPolyMomentReal D u n s)
      else 0) u := by
  let Q := coalescentDeathGenerator D n
  have hterm (j : Fin (n + 1)) :
      HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • Q) (Fin.last n) j * s ^ j.val)
        (((Q * NormedSpace.exp (u • Q)) (Fin.last n) j) * s ^ j.val) u := by
    have hmat := Matrix.hasDerivAt_exp_smul_apply Q (Fin.last n) j u
    rw [Matrix.exp_smul_mul_self Q u] at hmat
    exact hmat.mul_const (s ^ j.val)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
  refine hsum.congr_deriv ?_
  have hrearr :
      ∑ j : Fin (n + 1), (Q * NormedSpace.exp (u • Q)) (Fin.last n) j * s ^ j.val =
        (Q *ᵥ (fun k : Fin (n + 1) ↦
          ∑ j : Fin (n + 1), NormedSpace.exp (u • Q) k j * s ^ j.val)) (Fin.last n) := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
      mul_assoc]
    exact Finset.sum_comm
  rw [hrearr, coalescentDeathGenerator_mulVec]
  simp only [Fin.val_last]
  split_ifs with hn
  · congr 1
    have h1 := fwPolyMomentReal_eq_sum_of_le D u (show n - 1 ≤ n by omega) s
    have h2 : ∑ j : Fin (n + 1), NormedSpace.exp (u • Q) (Fin.last n) j * s ^ j.val =
        fwPolyMomentReal D u n s := rfl
    rw [h2]
    exact congrArg (· - fwPolyMomentReal D u n s) h1
  · rfl

private lemma hasDerivAt_exp_const_mul_D (c D r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (c * D * x)) (Real.exp (c * D * r) * (c * D)) r := by
  simpa [mul_comm] using ((hasDerivAt_id r).const_mul (c * D)).exp

/-- The zeroth Fisher–Wright polynomial moment is identically `1`. -/
@[simp, grind =]
theorem fwPolyMomentReal_deg_zero (D u s : ℝ) : fwPolyMomentReal D u 0 s = 1 := by
  have hderiv : ∀ r : ℝ, HasDerivAt (fun r : ℝ ↦ fwPolyMomentReal D r 0 s) 0 r := fun r ↦ by
    simpa using hasDerivAt_fwPolyMomentReal D r 0 s
  have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hderiv r).differentiableAt)
    (fun r ↦ (hderiv r).deriv) u 0
  simpa using hconst

/-- The zeroth Fisher–Wright polynomial moment is identically `1`. -/
@[simp, grind =]
theorem fwPolyMoment_deg_zero (D : ℝ) (t : ℝ≥0) (s : ℝ) : fwPolyMoment D t 0 s = 1 :=
  fwPolyMomentReal_deg_zero D (t : ℝ) s

/-- The first Fisher–Wright polynomial moment is identically `s` (martingale property). -/
@[simp, grind =]
theorem fwPolyMomentReal_deg_one (D u s : ℝ) : fwPolyMomentReal D u 1 s = s := by
  have hderiv : ∀ r : ℝ, HasDerivAt (fun r : ℝ ↦ fwPolyMomentReal D r 1 s) 0 r := fun r ↦ by
    simpa using hasDerivAt_fwPolyMomentReal D r 1 s
  have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hderiv r).differentiableAt)
    (fun r ↦ (hderiv r).deriv) u 0
  simpa using hconst

/-- The first Fisher–Wright polynomial moment is identically `s` (martingale property). -/
@[simp, grind =]
theorem fwPolyMoment_deg_one (D : ℝ) (t : ℝ≥0) (s : ℝ) : fwPolyMoment D t 1 s = s :=
  fwPolyMomentReal_deg_one D (t : ℝ) s

/-- Exact closed form for the second Fisher–Wright polynomial moment:
`fwPolyMomentReal D u 2 s = s - s * (1 - s) * Real.exp (-2 * D * u)`. -/
theorem fwPolyMomentReal_deg_two (D u s : ℝ) :
    fwPolyMomentReal D u 2 s = s - s * (1 - s) * Real.exp (-2 * D * u) := by
  let g : ℝ → ℝ := fun r ↦ Real.exp (2 * D * r) * (fwPolyMomentReal D r 2 s - s)
  have hderiv : ∀ r : ℝ, HasDerivAt g 0 r := fun r ↦ by
    have h1 := hasDerivAt_exp_const_mul_D 2 D r
    have h2 : HasDerivAt (fun r : ℝ ↦ fwPolyMomentReal D r 2 s - s)
        (2 * D * (s - fwPolyMomentReal D r 2 s)) r := by
      have hraw := hasDerivAt_fwPolyMomentReal D r 2 s
      simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.cast_ofNat, Nat.add_one_sub_one,
        fwPolyMomentReal_deg_one] at hraw
      exact (hraw.sub_const s).congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hderiv r).differentiableAt)
    (fun r ↦ (hderiv r).deriv) u 0
  dsimp only [g] at hconst
  simp only [mul_zero, Real.exp_zero, one_mul, fwPolyMomentReal_zero] at hconst
  have hmul : fwPolyMomentReal D u 2 s - s =
      Real.exp (-2 * D * u) * (s ^ 2 - s) := by
    have hinv : Real.exp (-2 * D * u) * Real.exp (2 * D * u) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc fwPolyMomentReal D u 2 s - s
        = (Real.exp (-2 * D * u) * Real.exp (2 * D * u)) * (fwPolyMomentReal D u 2 s - s) := by
          rw [hinv, one_mul]
      _ = Real.exp (-2 * D * u) * (Real.exp (2 * D * u) * (fwPolyMomentReal D u 2 s - s)) := by
          ring
      _ = Real.exp (-2 * D * u) * (s ^ 2 - s) := by rw [hconst]
  linarith

/-- Exact closed form for the second Fisher–Wright polynomial moment:
`fwPolyMoment D t 2 s = s - s * (1 - s) * Real.exp (-2 * D * (t : ℝ))`. -/
theorem fwPolyMoment_deg_two (D : ℝ) (t : ℝ≥0) (s : ℝ) :
    fwPolyMoment D t 2 s = s - s * (1 - s) * Real.exp (-2 * D * (t : ℝ)) :=
  fwPolyMomentReal_deg_two D (t : ℝ) s

/-- For `0 ≤ D` and `s ∈ [0, 1]`, `fwPolyMoment D t n s` is nonnegative. -/
theorem fwPolyMoment_nonneg {D : ℝ} (hD : 0 ≤ D) (t : ℝ≥0) (n : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ fwPolyMoment D t n s := by
  rw [fwPolyMoment_def]
  have hstoch := Matrix.isStochasticMatrix_exp_smul
    (isMarkovGenerator_coalescentDeathGenerator hD n) t.coe_nonneg
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hstoch.nonneg _ _) (pow_nonneg hs.1 _)

/-- For `0 ≤ D` and `s ∈ [0, 1]`, `fwPolyMoment D t n s ≤ 1`. -/
theorem fwPolyMoment_le_one {D : ℝ} (hD : 0 ≤ D) (t : ℝ≥0) (n : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : fwPolyMoment D t n s ≤ 1 := by
  rw [fwPolyMoment_def]
  have hstoch := Matrix.isStochasticMatrix_exp_smul
    (isMarkovGenerator_coalescentDeathGenerator hD n) t.coe_nonneg
  calc ∑ j : Fin (n + 1),
        NormedSpace.exp ((t : ℝ) • coalescentDeathGenerator D n) (Fin.last n) j * s ^ j.val
      ≤ ∑ j : Fin (n + 1),
        NormedSpace.exp ((t : ℝ) • coalescentDeathGenerator D n) (Fin.last n) j * 1 :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (pow_le_one₀ hs.1 hs.2) (hstoch.nonneg _ _)
    _ = 1 := by simp [hstoch.row_sum]

/-- **Chapman–Kolmogorov identity** for `fwPolyMoment`: evolving by `t₁ + t₂` equals applying the
time-`t₁` coalescent weights to the time-`t₂` polynomial moments. -/
theorem fwPolyMoment_add (D : ℝ) (t₁ t₂ : ℝ≥0) (n : ℕ) (s : ℝ) :
    fwPolyMoment D (t₁ + t₂) n s =
      ∑ j : Fin (n + 1),
        NormedSpace.exp ((t₁ : ℝ) • coalescentDeathGenerator D n) (Fin.last n) j *
          fwPolyMoment D t₂ j.val s := by
  rw [fwPolyMoment_def, NNReal.coe_add, Matrix.exp_add_smul]
  simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  exact fwPolyMoment_eq_sum_of_le D t₂ (Nat.le_of_lt_succ j.isLt) s

/-- Exact second centered Fisher–Wright polynomial moment. -/
theorem fwPolyMoment_centered_two_eq (D : ℝ) (t : ℝ≥0) (s : ℝ) :
    fwPolyMoment D t 2 s - 2 * s * fwPolyMoment D t 1 s + s ^ 2 =
      s * (1 - s) * (1 - Real.exp (-2 * D * (t : ℝ))) := by
  rw [fwPolyMoment_deg_two, fwPolyMoment_deg_one]; ring

/-- Nonnegativity of the second centered Fisher–Wright polynomial moment for `0 ≤ D` and
`s ∈ [0, 1]`. -/
theorem fwPolyMoment_centered_two_nonneg {D : ℝ} (hD : 0 ≤ D) (t : ℝ≥0) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ fwPolyMoment D t 2 s - 2 * s * fwPolyMoment D t 1 s + s ^ 2 := by
  rw [fwPolyMoment_centered_two_eq]
  have hs_nn : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  have hexp_le : Real.exp (-2 * D * (t : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
  exact mul_nonneg hs_nn (sub_nonneg.mpr hexp_le)

/-- Sharp upper bound on the second centered Fisher–Wright polynomial moment for `0 ≤ D`:
bounded above by `(D / 2) * (t : ℝ)`. -/
theorem fwPolyMoment_centered_two_le {D : ℝ} (hD : 0 ≤ D) (t : ℝ≥0) (s : ℝ) :
    fwPolyMoment D t 2 s - 2 * s * fwPolyMoment D t 1 s + s ^ 2 ≤ (D / 2) * (t : ℝ) := by
  rw [fwPolyMoment_centered_two_eq]
  have hs_prod : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have hexp : 1 - Real.exp (-2 * D * (t : ℝ)) ≤ 2 * D * (t : ℝ) := by
    have h1 := Real.add_one_le_exp (-2 * D * (t : ℝ)); linarith
  have hexp_nn : 0 ≤ 1 - Real.exp (-2 * D * (t : ℝ)) := by
    have : Real.exp (-2 * D * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
    linarith
  calc s * (1 - s) * (1 - Real.exp (-2 * D * (t : ℝ)))
      ≤ (1 / 4) * (2 * D * (t : ℝ)) :=
        mul_le_mul hs_prod hexp hexp_nn (by norm_num)
    _ = (D / 2) * (t : ℝ) := by ring

private theorem fwPolyMomentReal_deg_three (D u s : ℝ) :
    fwPolyMomentReal D u 3 s =
      s ^ 3 + 3 * s * fwPolyMomentReal D u 2 s - 3 * s ^ 2 * fwPolyMomentReal D u 1 s +
        s * (1 - s) * (1 - 2 * s) *
          (1 - 3 / 2 * Real.exp (-2 * D * u) + 1 / 2 * Real.exp (-6 * D * u)) := by
  let V3 : ℝ → ℝ := fun r ↦
    fwPolyMomentReal D r 3 s - 3 * s * fwPolyMomentReal D r 2 s +
      3 * s ^ 2 * fwPolyMomentReal D r 1 s - s ^ 3
  let target : ℝ → ℝ := fun r ↦
    s * (1 - s) * (1 - 2 * s) *
      (1 - 3 / 2 * Real.exp (-2 * D * r) + 1 / 2 * Real.exp (-6 * D * r))
  let g : ℝ → ℝ := fun r ↦ Real.exp (6 * D * r) * (V3 r - target r)
  have hderiv : ∀ r : ℝ, HasDerivAt g 0 r := fun r ↦ by
    have hV3 : HasDerivAt V3
        (6 * D * (s * (1 - s) * (1 - 2 * s) * (1 - Real.exp (-2 * D * r)) - V3 r)) r := by
      have hd3 := hasDerivAt_fwPolyMomentReal D r 3 s
      have hd2 := hasDerivAt_fwPolyMomentReal D r 2 s
      have hd1 := hasDerivAt_fwPolyMomentReal D r 1 s
      simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.cast_ofNat, Nat.add_one_sub_one,
        fwPolyMomentReal_deg_one] at hd3 hd2
      simp only [Nat.reduceLeDiff, ↓reduceIte] at hd1
      have hcomb :=
        ((hd3.sub ((hd2.const_mul (3 * s)))).add (hd1.const_mul (3 * s ^ 2))).sub_const (s ^ 3)
      refine hcomb.congr_deriv ?_
      dsimp only [V3]
      rw [fwPolyMomentReal_deg_two, fwPolyMomentReal_deg_one]
      ring
    have htarg : HasDerivAt target
        (6 * D * (s * (1 - s) * (1 - 2 * s) * (1 - Real.exp (-2 * D * r)) - target r)) r := by
      have he1 := hasDerivAt_exp_const_mul_D (-2) D r
      have he3 := hasDerivAt_exp_const_mul_D (-6) D r
      have hsub := ((hasDerivAt_const r (1 : ℝ)).sub (he1.const_mul (3 / 2 : ℝ))).add
        (he3.const_mul (1 / 2 : ℝ))
      exact (hsub.const_mul (s * (1 - s) * (1 - 2 * s))).congr_deriv (by
        dsimp only [target]; ring)
    have he6 := hasDerivAt_exp_const_mul_D 6 D r
    exact (he6.mul (hV3.sub htarg)).congr_deriv (by
      change Real.exp (6 * D * r) * (6 * D) * (V3 r - target r) + Real.exp (6 * D * r) *
          (6 * D * (s * (1 - s) * (1 - 2 * s) * (1 - Real.exp (-2 * D * r)) - V3 r) -
            6 * D * (s * (1 - s) * (1 - 2 * s) * (1 - Real.exp (-2 * D * r)) - target r)) =
        0
      ring)
  have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hderiv r).differentiableAt)
    (fun r ↦ (hderiv r).deriv) u 0
  dsimp only [g] at hconst
  have h0 : V3 0 - target 0 = 0 := by
    dsimp only [V3, target]
    simp [fwPolyMomentReal_zero]
    ring
  rw [mul_zero, Real.exp_zero, one_mul, h0] at hconst
  have hzero : V3 u - target u = 0 := by
    rcases mul_eq_zero.mp hconst with h | h
    · exact absurd h (Real.exp_ne_zero _)
    · exact h
  dsimp only [V3, target] at hzero
  linarith

private theorem fwPolyMomentReal_centered_four_eq (D u s : ℝ) :
    fwPolyMomentReal D u 4 s - 4 * s * fwPolyMomentReal D u 3 s +
        6 * s ^ 2 * fwPolyMomentReal D u 2 s - 4 * s ^ 3 * fwPolyMomentReal D u 1 s + s ^ 4 =
      (s * (1 - s)) * (1 - 9 / 5 * Real.exp (-2 * D * u) + Real.exp (-6 * D * u) -
          1 / 5 * Real.exp (-12 * D * u)) +
        (s * (1 - s)) ^ 2 * (-3 + 6 * Real.exp (-2 * D * u) - 4 * Real.exp (-6 * D * u) +
          Real.exp (-12 * D * u)) := by
  let a : ℝ := s * (1 - s)
  let V4 : ℝ → ℝ := fun r ↦
    fwPolyMomentReal D r 4 s - 4 * s * fwPolyMomentReal D r 3 s +
      6 * s ^ 2 * fwPolyMomentReal D r 2 s - 4 * s ^ 3 * fwPolyMomentReal D r 1 s + s ^ 4
  let target : ℝ → ℝ := fun r ↦
    a * (1 - 9 / 5 * Real.exp (-2 * D * r) + Real.exp (-6 * D * r) -
        1 / 5 * Real.exp (-12 * D * r)) +
      a ^ 2 * (-3 + 6 * Real.exp (-2 * D * r) - 4 * Real.exp (-6 * D * r) +
        Real.exp (-12 * D * r))
  let g : ℝ → ℝ := fun r ↦ Real.exp (12 * D * r) * (V4 r - target r)
  have hrhs_alg (r : ℝ) :
      12 * D * (fwPolyMomentReal D r 3 s - fwPolyMomentReal D r 4 s) -
          4 * s * (6 * D * (fwPolyMomentReal D r 2 s - fwPolyMomentReal D r 3 s)) +
          6 * s ^ 2 * (2 * D * (s - fwPolyMomentReal D r 2 s)) =
        12 * D * (a * (1 - 3 / 2 * Real.exp (-2 * D * r) + 1 / 2 * Real.exp (-6 * D * r)) +
          a ^ 2 * (-3 + 5 * Real.exp (-2 * D * r) - 2 * Real.exp (-6 * D * r)) - V4 r) := by
    have h3 := fwPolyMomentReal_deg_three D r s
    have h2 := fwPolyMomentReal_deg_two D r s
    have h1 := fwPolyMomentReal_deg_one D r s
    have ha_sq : (1 - 2 * s) ^ 2 = 1 - 4 * a := by dsimp only [a]; ring
    dsimp only [V4]
    rw [h3, h2, h1]
    linear_combination 12 * D * a * (1 - 3 / 2 * Real.exp (-2 * D * r) +
      1 / 2 * Real.exp (-6 * D * r)) * ha_sq
  have hderiv : ∀ r : ℝ, HasDerivAt g 0 r := fun r ↦ by
    have hV4 : HasDerivAt V4
        (12 * D * (a * (1 - 3 / 2 * Real.exp (-2 * D * r) + 1 / 2 * Real.exp (-6 * D * r)) +
          a ^ 2 * (-3 + 5 * Real.exp (-2 * D * r) - 2 * Real.exp (-6 * D * r)) - V4 r)) r := by
      have hd4 := hasDerivAt_fwPolyMomentReal D r 4 s
      have hd3 := hasDerivAt_fwPolyMomentReal D r 3 s
      have hd2 := hasDerivAt_fwPolyMomentReal D r 2 s
      have hd1 := hasDerivAt_fwPolyMomentReal D r 1 s
      simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.cast_ofNat, Nat.add_one_sub_one,
        fwPolyMomentReal_deg_one] at hd4 hd3 hd2
      simp only [Nat.reduceLeDiff, ↓reduceIte] at hd1
      have hcomb := (((hd4.sub (hd3.const_mul (4 * s))).add (hd2.const_mul (6 * s ^ 2))).sub
        (hd1.const_mul (4 * s ^ 3))).add_const (s ^ 4)
      refine hcomb.congr_deriv ?_
      rw [← hrhs_alg r]; ring
    have htarg : HasDerivAt target
        (12 * D * (a * (1 - 3 / 2 * Real.exp (-2 * D * r) + 1 / 2 * Real.exp (-6 * D * r)) +
          a ^ 2 * (-3 + 5 * Real.exp (-2 * D * r) - 2 * Real.exp (-6 * D * r)) - target r)) r := by
      have he1 := hasDerivAt_exp_const_mul_D (-2) D r
      have he3 := hasDerivAt_exp_const_mul_D (-6) D r
      have he6 := hasDerivAt_exp_const_mul_D (-12) D r
      have ht1 := (((hasDerivAt_const r (1 : ℝ)).sub (he1.const_mul (9 / 5 : ℝ))).add
        he3).sub (he6.const_mul (1 / 5 : ℝ))
      have ht2 := (((hasDerivAt_const r (-3 : ℝ)).add (he1.const_mul (6 : ℝ))).sub
        (he3.const_mul (4 : ℝ))).add he6
      exact ((ht1.const_mul a).add (ht2.const_mul (a ^ 2))).congr_deriv (by
        dsimp only [target]; ring)
    have he12 := hasDerivAt_exp_const_mul_D 12 D r
    exact (he12.mul (hV4.sub htarg)).congr_deriv (by
      change Real.exp (12 * D * r) * (12 * D) * (V4 r - target r) + Real.exp (12 * D * r) *
          (12 * D * (a * (1 - 3 / 2 * Real.exp (-2 * D * r) + 1 / 2 * Real.exp (-6 * D * r)) +
              a ^ 2 * (-3 + 5 * Real.exp (-2 * D * r) - 2 * Real.exp (-6 * D * r)) - V4 r) -
            12 * D * (a * (1 - 3 / 2 * Real.exp (-2 * D * r) + 1 / 2 * Real.exp (-6 * D * r)) +
              a ^ 2 * (-3 + 5 * Real.exp (-2 * D * r) - 2 * Real.exp (-6 * D * r)) -
                target r)) =
        0
      ring)
  have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hderiv r).differentiableAt)
    (fun r ↦ (hderiv r).deriv) u 0
  dsimp only [g] at hconst
  have h0 : V4 0 - target 0 = 0 := by
    dsimp only [V4, target]
    simp [fwPolyMomentReal_zero]
    ring
  rw [mul_zero, Real.exp_zero, one_mul, h0] at hconst
  have hzero : V4 u - target u = 0 := by
    rcases mul_eq_zero.mp hconst with h | h
    · exact absurd h (Real.exp_ne_zero _)
    · exact h
  dsimp only [V4, target, a] at hzero
  linarith

/-- Sharp upper bound on the fourth centered Fisher–Wright polynomial moment for `0 ≤ D` and
`s ∈ [0, 1]`: bounded above by `(3 / 4) * D ^ 2 * (t : ℝ) ^ 2`. -/
theorem fwPolyMoment_centered_four_le {D : ℝ} (hD : 0 ≤ D) (t : ℝ≥0) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    fwPolyMoment D t 4 s - 4 * s * fwPolyMoment D t 3 s +
        6 * s ^ 2 * fwPolyMoment D t 2 s - 4 * s ^ 3 * fwPolyMoment D t 1 s + s ^ 4 ≤
      (3 / 4 : ℝ) * D ^ 2 * (t : ℝ) ^ 2 := by
  let a : ℝ := s * (1 - s)
  have ha0 : 0 ≤ a := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  have ha_le : a ≤ 1 / 4 := by dsimp only [a]; nlinarith [sq_nonneg (s - 1 / 2)]
  have ha4_nonneg : 0 ≤ 1 - 4 * a := by linarith
  let Φ : ℝ → ℝ := fun r ↦
    a * (1 - 9 / 5 * Real.exp (-2 * D * r) + Real.exp (-6 * D * r) -
        1 / 5 * Real.exp (-12 * D * r)) +
      a ^ 2 * (-3 + 6 * Real.exp (-2 * D * r) - 4 * Real.exp (-6 * D * r) +
        Real.exp (-12 * D * r))
  let Ψ : ℝ → ℝ := fun r ↦ (3 / 4 : ℝ) * D ^ 2 * r ^ 2 - Φ r
  have hΨ_deriv : ∀ r : ℝ, 0 ≤ r →
      ∃ d : ℝ, HasDerivAt Ψ d r ∧ 0 ≤ d := fun r hr ↦ by
    let y : ℝ := Real.exp (-2 * D * r)
    have hy0 : 0 ≤ y := Real.exp_nonneg _
    have hy1 : y ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hy_sq : Real.exp (-6 * D * r) = y ^ 3 := by
      dsimp only [y]; rw [← Real.exp_natCast_mul]; congr 1; ring
    have hy_six : Real.exp (-12 * D * r) = y ^ 6 := by
      dsimp only [y]; rw [← Real.exp_natCast_mul]; congr 1; ring
    have he1 := hasDerivAt_exp_const_mul_D (-2) D r
    have he3 := hasDerivAt_exp_const_mul_D (-6) D r
    have he6 := hasDerivAt_exp_const_mul_D (-12) D r
    have hΦ : HasDerivAt Φ
        (2 * D * y * (a * (9 / 5 - 3 * y ^ 2 + 6 / 5 * y ^ 5) +
          a ^ 2 * (-6 + 12 * y ^ 2 - 6 * y ^ 5))) r := by
      have ht1 := (((hasDerivAt_const r (1 : ℝ)).sub (he1.const_mul (9 / 5 : ℝ))).add
        he3).sub (he6.const_mul (1 / 5 : ℝ))
      have ht2 := (((hasDerivAt_const r (-3 : ℝ)).add (he1.const_mul (6 : ℝ))).sub
        (he3.const_mul (4 : ℝ))).add he6
      refine ((ht1.const_mul a).add (ht2.const_mul (a ^ 2))).congr_deriv ?_
      rw [show Real.exp (-6 * D * r) = y ^ 3 from hy_sq,
        show Real.exp (-12 * D * r) = y ^ 6 from hy_six]
      change a * (0 - 9 / 5 * (y * (-2 * D)) + y ^ 3 * (-6 * D) -
            1 / 5 * (y ^ 6 * (-12 * D))) +
          a ^ 2 * (0 + 6 * (y * (-2 * D)) - 4 * (y ^ 3 * (-6 * D)) + y ^ 6 * (-12 * D)) =
        2 * D * y *
          (a * (9 / 5 - 3 * y ^ 2 + 6 / 5 * y ^ 5) + a ^ 2 * (-6 + 12 * y ^ 2 - 6 * y ^ 5))
      ring
    have hΨ_base : HasDerivAt (fun r : ℝ ↦ (3 / 4 : ℝ) * D ^ 2 * r ^ 2)
        ((3 / 2 : ℝ) * D ^ 2 * r) r := by
      simpa using ((hasDerivAt_pow 2 r).const_mul ((3 / 4 : ℝ) * D ^ 2)).congr_deriv (by ring)
    refine ⟨(3 / 2 : ℝ) * D ^ 2 * r -
        2 * D * y * (a * (9 / 5 - 3 * y ^ 2 + 6 / 5 * y ^ 5) +
          a ^ 2 * (-6 + 12 * y ^ 2 - 6 * y ^ 5)), hΨ_base.sub hΦ, ?_⟩
    have h1y_ge : 3 * a * (1 - y) ≤ (3 / 4 : ℝ) * (2 * D * r) := by
      have h1_le : 1 - y ≤ 2 * D * r := by
        have := Real.add_one_le_exp (-2 * D * r)
        dsimp only [y]; linarith
      calc 3 * a * (1 - y) ≤ 3 * (1 / 4) * (2 * D * r) :=
            mul_le_mul (by linarith) h1_le (by linarith) (by norm_num)
        _ = (3 / 4 : ℝ) * (2 * D * r) := by ring
    have hpoly : 0 ≤ 3 * (1 - y) - 2 * y * ((9 / 5 - 3 * y ^ 2 + 6 / 5 * y ^ 5) +
        a * (-6 + 12 * y ^ 2 - 6 * y ^ 5)) := by
      have halg : 3 * (1 - y) - 2 * y * ((9 / 5 - 3 * y ^ 2 + 6 / 5 * y ^ 5) +
          a * (-6 + 12 * y ^ 2 - 6 * y ^ 5)) =
          (1 - y) * ((1 - 4 * a) * (3 / 5) *
              ((2 * y ^ 2 + y - 2) ^ 2 + (1 - y) ^ 2 + 4 * y ^ 5) +
            4 * a * (3 / 5) * (5 - y - y ^ 2 - y ^ 3 - y ^ 4 - y ^ 5)) := by ring
      rw [halg]
      have h5 : 0 ≤ 5 - y - y ^ 2 - y ^ 3 - y ^ 4 - y ^ 5 := by
        have : y ^ 2 ≤ 1 := pow_le_one₀ hy0 hy1
        have : y ^ 3 ≤ 1 := pow_le_one₀ hy0 hy1
        have : y ^ 4 ≤ 1 := pow_le_one₀ hy0 hy1
        have : y ^ 5 ≤ 1 := pow_le_one₀ hy0 hy1
        linarith
      refine mul_nonneg (sub_nonneg.mpr hy1) (add_nonneg ?_ ?_)
      · refine mul_nonneg (mul_nonneg ha4_nonneg (by norm_num)) ?_
        exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (by norm_num)
          (pow_nonneg hy0 5))
      · exact mul_nonneg (mul_nonneg (by linarith) (by norm_num)) h5
    have hcomp : 0 ≤ D * a * (3 * (1 - y) - 2 * y * ((9 / 5 - 3 * y ^ 2 + 6 / 5 * y ^ 5) +
        a * (-6 + 12 * y ^ 2 - 6 * y ^ 5))) :=
      mul_nonneg (mul_nonneg hD ha0) hpoly
    have hmul_bound : D * (3 * a * (1 - y)) ≤ (3 / 2 : ℝ) * D ^ 2 * r := by
      calc D * (3 * a * (1 - y)) ≤ D * ((3 / 4 : ℝ) * (2 * D * r)) :=
            mul_le_mul_of_nonneg_left h1y_ge hD
        _ = (3 / 2 : ℝ) * D ^ 2 * r := by ring
    linarith
  have hmono : MonotoneOn Ψ (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine ((continuous_const.mul (continuous_pow 2)).sub ?_).continuousOn
      fun_prop
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      exact (hΨ_deriv x hx0).elim fun d ⟨hd, _⟩ ↦ hd.differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      rcases hΨ_deriv x hx0 with ⟨d, hd, hd0⟩
      rwa [hd.deriv]
  have hΨ0 : Ψ 0 = 0 := by dsimp only [Ψ, Φ]; simp; ring
  have hΨt : Ψ 0 ≤ Ψ (t : ℝ) := hmono (Set.mem_Ici.mpr le_rfl) t.coe_nonneg t.coe_nonneg
  rw [hΨ0] at hΨt
  have hle : Φ (t : ℝ) ≤ (3 / 4 : ℝ) * D ^ 2 * (t : ℝ) ^ 2 := sub_nonneg.mp hΨt
  rw [← fwPolyMomentReal_coe, ← fwPolyMomentReal_coe, ← fwPolyMomentReal_coe,
    ← fwPolyMomentReal_coe]
  rw [fwPolyMomentReal_centered_four_eq D (t : ℝ) s]
  exact hle

/-- Joint continuity of `(u, s) ↦ fwPolyMomentReal D u n s` on `ℝ × ℝ`. -/
@[fun_prop]
theorem continuous_fwPolyMomentReal (D : ℝ) (n : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ fwPolyMomentReal D p.1 n p.2) := by
  simp only [fwPolyMomentReal_def]
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  have hexp : Continuous (fun u : ℝ ↦ NormedSpace.exp (u • coalescentDeathGenerator D n)) :=
    Matrix.continuous_exp_smul _
  have hentry : Continuous (fun p : ℝ × ℝ ↦
      NormedSpace.exp (p.1 • coalescentDeathGenerator D n) (Fin.last n) j) :=
    ((continuous_apply j).comp ((continuous_apply (Fin.last n)).comp hexp)).comp continuous_fst
  exact hentry.mul (continuous_snd.pow j.val)

/-- Joint continuity of `(t, s) ↦ fwPolyMoment D t n s` on `ℝ≥0 × unitInterval`. -/
@[fun_prop]
theorem continuous_fwPolyMoment (D : ℝ) (n : ℕ) :
    Continuous (fun p : ℝ≥0 × unitInterval ↦ fwPolyMoment D p.1 n (p.2 : ℝ)) := by
  have h : (fun p : ℝ≥0 × unitInterval ↦ fwPolyMoment D p.1 n (p.2 : ℝ)) =
      fun p : ℝ≥0 × unitInterval ↦ fwPolyMomentReal D (p.1 : ℝ) n (p.2 : ℝ) := rfl
  rw [h]
  exact (continuous_fwPolyMomentReal D n).comp
    ((NNReal.continuous_coe.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))

/-- Concrete interior evaluation witness at `D = 1`, `t = 1`, and `s = 1 / 2`: the first moment
equals `1 / 2`, the second moment equals `1 / 2 - (1 / 4) * Real.exp (-2)`, and the second moment
lies strictly between `(1 / 2) ^ 2` and `1 / 2`. -/
theorem fwPolyMoment_half_witness :
    fwPolyMoment 1 1 1 (1 / 2 : ℝ) = 1 / 2 ∧
      fwPolyMoment 1 1 2 (1 / 2 : ℝ) = 1 / 2 - (1 / 4 : ℝ) * Real.exp (-2) ∧
      (1 / 2 : ℝ) ^ 2 < fwPolyMoment 1 1 2 (1 / 2 : ℝ) ∧
      fwPolyMoment 1 1 2 (1 / 2 : ℝ) < 1 / 2 := by
  have hexp_pos : 0 < Real.exp (-2 : ℝ) := Real.exp_pos _
  have hexp_lt : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h2 : fwPolyMoment 1 1 2 (1 / 2 : ℝ) = 1 / 2 - (1 / 4 : ℝ) * Real.exp (-2) := by
    rw [fwPolyMoment_deg_two, NNReal.coe_one, show (-2 : ℝ) * 1 * 1 = -2 by ring]
    ring
  refine ⟨fwPolyMoment_deg_one 1 1 (1 / 2), h2, ?_, ?_⟩
  · rw [h2]; nlinarith
  · rw [h2]; nlinarith

/-- Parameter-sharpness witness: for every `D < 0` and `2 ≤ m`, `coalescentDeathGenerator D m` is
not a Markov generator because its off-diagonal transition rate from `2` to `1` is negative. -/
theorem not_isMarkovGenerator_coalescentDeathGenerator_neg {D : ℝ} (hD : D < 0) {m : ℕ}
    (hm : 2 ≤ m) : ¬ (coalescentDeathGenerator D m).IsMarkovGenerator := by
  intro hgen
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff] at hgen
  let i : Fin (m + 1) := ⟨2, by omega⟩
  let j : Fin (m + 1) := ⟨1, by omega⟩
  have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp only [i, j] at this; omega
  have hnonneg := hgen.1 i j hij
  have heval : coalescentDeathGenerator D m i j = 2 * D := by
    rw [coalescentDeathGenerator_apply]
    have hcond : 2 ≤ i.val ∧ j.val + 1 = i.val := ⟨by simp [i], by simp [i, j]⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    dsimp [i]
    ring
  linarith

end CoalescentGenerator

end ProbabilityTheory
