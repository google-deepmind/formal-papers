module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Vinogradov Mean Value Solution Counts, Orthogonality, Shift Invariance, and Base Cases

This module establishes the foundational Finset-based definitions and theory under standard Lean
axioms for Vinogradov's mean value system of degree $k$ in $s$ variables over integer intervals
$[a, b] \cap \mathbb{Z}$:

- **Solution sets and counting functions**: `CircleMethod.vinogradovSolFinset`,
  `CircleMethod.vinogradovCountWithTarget`, `CircleMethod.vinogradovCount`, and
  `CircleMethod.vinogradovCenteredCount`, together with complete `_def`, `@[simp, grind =]`,
  monotonicity, degree-antitonicity, and boundary-evaluation APIs.
- **Multivariate Weyl sum and orthogonality inequality**: `CircleMethod.vinogradovWeylSum` built
  from `CircleMethod.stdExp`, the multivariate Parseval representation on $[0, 1]^k$, and the
  orthogonality inequality `CircleMethod.vinogradovCountWithTarget_le` showing
  $J_{s, k}(X; h) \le J_{s, k}(X)$.
- **Translation invariance**: the coordinate-shift bijection
  `CircleMethod.vinogradovSolFinsetShiftEquiv` via the binomial theorem, yielding the centered-box
  comparison `CircleMethod.vinogradovCenteredCount_le` and
  `CircleMethod.vinogradovCenteredCount_le_of_nonneg`.
- **Unconditional base cases and sharpness (under standard Lean axioms)**:
  the diagonal lower bound `CircleMethod.floor_pow_le_vinogradovCount`, the subcritical
  exponent-sharpness obstructions `CircleMethod.not_vinogradovCount_bound_of_lt` and
  `CircleMethod.not_vinogradovCount_forall_eps_of_lt`, the degree-$1$ upper bound
  `CircleMethod.vinogradovCount_deg_one_le`, and the degree-$2$ supercritical bound
  `CircleMethod.vinogradovCount_deg_two_le` derived via
  `Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow`.

## Main declarations

- `CircleMethod.vinogradovSolFinset`, `CircleMethod.vinogradovCountWithTarget`,
  `CircleMethod.vinogradovCount`, `CircleMethod.vinogradovCenteredCount`: Finset of solutions to
  the Tarry--Vinogradov power-sum system and its positive, target-shifted, and centered counts.
- `CircleMethod.vinogradovWeylSum`, `CircleMethod.vinogradovCountWithTarget_le`: degree-$k$ Weyl
  exponential sum on $[0, 1]^k$ and orthogonality domination by the homogeneous count.
- `CircleMethod.vinogradovSolFinsetShiftEquiv`, `CircleMethod.vinogradovCenteredCount_eq`,
  `CircleMethod.vinogradovCenteredCount_le`, `CircleMethod.vinogradovCenteredCount_le_of_nonneg`:
  translation invariance under uniform coordinate shifts and centered-to-positive interval
  reduction.
- `CircleMethod.floor_pow_le_vinogradovCount`, `CircleMethod.not_vinogradovCount_bound_of_lt`,
  `CircleMethod.not_vinogradovCount_forall_eps_of_lt`, `CircleMethod.vinogradovCount_deg_one_le`,
  `CircleMethod.vinogradovCount_three_two_le`, `CircleMethod.vinogradovCount_deg_two_le`:
  diagonal lower bound, subcritical sharpness counterexamples, and degree-$1$ and degree-$2$ upper
  bounds under standard Lean axioms.

## References

* Ataleshvara Bhargava, *Mean Value Estimates for a Real-Exponent Analogue of Waring's Problem*,
  arXiv:2608.18356 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CircleMethod

private lemma card_Icc_one_nat (N : ℕ) : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by
  rw [Int.card_Icc]
  omega

/-! ### Solution finsets and counting functions -/

/-- The finite set of integer pairs `(x, y)` with all coordinates in `[a, b] ∩ ℤ` satisfying the
shifted Vinogradov power-sum system `∑ i, x_i ^ (j + 1) = ∑ i, y_i ^ (j + 1) + h_j` for all
`j : Fin k`. -/
def vinogradovSolFinset (s k : ℕ) (a b : ℤ) (h : Fin k → ℤ) :
    Finset ((Fin s → ℤ) × (Fin s → ℤ)) :=
  let box := Fintype.piFinset fun _ : Fin s ↦ Finset.Icc a b
  (box ×ˢ box).filter fun p ↦
    ∀ j : Fin k, ∑ i : Fin s, p.1 i ^ (j.val + 1) = ∑ i : Fin s, p.2 i ^ (j.val + 1) + h j

/-- Definitional equality for `CircleMethod.vinogradovSolFinset`. -/
theorem vinogradovSolFinset_def (s k : ℕ) (a b : ℤ) (h : Fin k → ℤ) :
    vinogradovSolFinset s k a b h =
      ((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc a b) ×ˢ
        (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc a b)).filter fun p ↦
          ∀ j : Fin k,
            ∑ i : Fin s, p.1 i ^ (j.val + 1) = ∑ i : Fin s, p.2 i ^ (j.val + 1) + h j :=
  rfl

/-- Membership characterization for `CircleMethod.vinogradovSolFinset`. -/
@[simp, grind =]
theorem mem_vinogradovSolFinset {s k : ℕ} {a b : ℤ} {h : Fin k → ℤ}
    {p : (Fin s → ℤ) × (Fin s → ℤ)} :
    p ∈ vinogradovSolFinset s k a b h ↔
      (∀ i : Fin s, p.1 i ∈ Finset.Icc a b) ∧
        (∀ i : Fin s, p.2 i ∈ Finset.Icc a b) ∧
        ∀ j : Fin k,
          ∑ i : Fin s, p.1 i ^ (j.val + 1) = ∑ i : Fin s, p.2 i ^ (j.val + 1) + h j := by
  simp only [vinogradovSolFinset_def, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset]
  tauto

/-- Interval monotonicity of `CircleMethod.vinogradovSolFinset`: enlarging `[a, b]` only increases
the solution finset. -/
theorem vinogradovSolFinset_mono {s k : ℕ} {a₁ a₂ b₁ b₂ : ℤ} {h : Fin k → ℤ}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    vinogradovSolFinset s k a₁ b₁ h ⊆ vinogradovSolFinset s k a₂ b₂ h := by
  intro p hp
  rw [mem_vinogradovSolFinset] at hp ⊢
  refine ⟨fun i ↦ Finset.Icc_subset_Icc ha hb (hp.1 i),
    fun i ↦ Finset.Icc_subset_Icc ha hb (hp.2.1 i), hp.2.2⟩

/-- Antitonicity of `CircleMethod.vinogradovSolFinset` in the degree `k`: restricting to the first
`k₁ ≤ k₂` equations enlarges the solution finset. -/
theorem vinogradovSolFinset_anti_degree {s k₁ k₂ : ℕ} {a b : ℤ} {h : Fin k₂ → ℤ} (hk : k₁ ≤ k₂) :
    vinogradovSolFinset s k₂ a b h ⊆
      vinogradovSolFinset s k₁ a b (fun j ↦ h (Fin.castLE hk j)) := by
  intro p hp
  rw [mem_vinogradovSolFinset] at hp ⊢
  exact ⟨hp.1, hp.2.1, fun j ↦ hp.2.2 (Fin.castLE hk j)⟩

/-- When `1 ≤ s` and the interval `[a, b]` is empty (`b < a`), `CircleMethod.vinogradovSolFinset`
is empty. -/
@[simp, grind =]
theorem vinogradovSolFinset_eq_empty_of_lt {s k : ℕ} (hs : 1 ≤ s) {a b : ℤ} (hab : b < a)
    (h : Fin k → ℤ) : vinogradovSolFinset s k a b h = ∅ := by
  ext p
  simp only [mem_vinogradovSolFinset, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
  intro hp _ _
  have := hp ⟨0, hs⟩
  omega

/-- With `s = 0` variables, `CircleMethod.vinogradovSolFinset` has cardinality `1` when `h = 0` and
`0` otherwise. -/
@[simp, grind =]
theorem card_vinogradovSolFinset_zero_left (k : ℕ) (a b : ℤ) (h : Fin k → ℤ) :
    (vinogradovSolFinset 0 k a b h).card = if h = 0 then 1 else 0 := by
  by_cases hh : h = 0
  · subst hh
    have hset : vinogradovSolFinset 0 k a b 0 = Finset.univ := by
      ext p
      simp
    rw [hset, Finset.card_univ]
    simp
  · have hset : vinogradovSolFinset 0 k a b h = ∅ := by
      ext p
      simp only [mem_vinogradovSolFinset, IsEmpty.forall_iff, Finset.univ_eq_empty,
        Finset.sum_empty, zero_add, true_and, Finset.notMem_empty, iff_false]
      intro hp
      apply hh
      ext j
      exact (hp j).symm
    simp [hset, hh]

/-- At degree `k = 0` (no equations), `CircleMethod.vinogradovSolFinset` counts all pairs of
`s`-tuples in `[a, b] ∩ ℤ`. -/
@[simp, grind =]
theorem card_vinogradovSolFinset_zero_degree (s : ℕ) (a b : ℤ) (h : Fin 0 → ℤ) :
    (vinogradovSolFinset s 0 a b h).card = (Finset.Icc a b).card ^ (2 * s) := by
  have hset : vinogradovSolFinset s 0 a b h =
      (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc a b) ×ˢ
        (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc a b) := by
    ext p
    simp [vinogradovSolFinset_def]
  rw [hset, Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_add, two_mul]

/-- Trivial upper bound on the cardinality of `CircleMethod.vinogradovSolFinset`. -/
theorem card_vinogradovSolFinset_le (s k : ℕ) (a b : ℤ) (h : Fin k → ℤ) :
    (vinogradovSolFinset s k a b h).card ≤ (Finset.Icc a b).card ^ (2 * s) := by
  calc (vinogradovSolFinset s k a b h).card
      ≤ ((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc a b) ×ˢ
          (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc a b)).card :=
        Finset.card_filter_le _ _
    _ = (Finset.Icc a b).card ^ (2 * s) := by
        rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← pow_add, two_mul]

/-- Target-shifted Vinogradov solution count $J_{s, k}(X; h)$ over
$\{1, \dots, \lfloor X \rfloor_+\}$. -/
noncomputable def vinogradovCountWithTarget (s k : ℕ) (X : ℝ) (h : Fin k → ℤ) : ℕ :=
  (vinogradovSolFinset s k 1 (⌊X⌋₊ : ℤ) h).card

/-- Definitional equality for `CircleMethod.vinogradovCountWithTarget`. -/
theorem vinogradovCountWithTarget_def (s k : ℕ) (X : ℝ) (h : Fin k → ℤ) :
    vinogradovCountWithTarget s k X h = (vinogradovSolFinset s k 1 (⌊X⌋₊ : ℤ) h).card :=
  rfl

/-- Monotonicity of `CircleMethod.vinogradovCountWithTarget` in the cutoff `X`. -/
theorem vinogradovCountWithTarget_mono {s k : ℕ} {X₁ X₂ : ℝ} (hX : X₁ ≤ X₂) (h : Fin k → ℤ) :
    vinogradovCountWithTarget s k X₁ h ≤ vinogradovCountWithTarget s k X₂ h := by
  rw [vinogradovCountWithTarget_def, vinogradovCountWithTarget_def]
  exact Finset.card_le_card
    (vinogradovSolFinset_mono le_rfl (Int.ofNat_le.mpr (Nat.floor_mono hX)))

/-- When `1 ≤ s` and `X < 1`, the interval `[1, ⌊X⌋₊]` is empty so
`CircleMethod.vinogradovCountWithTarget` vanishes. -/
@[simp, grind =]
theorem vinogradovCountWithTarget_of_lt_one {s k : ℕ} (hs : 1 ≤ s) {X : ℝ} (hX : X < 1)
    (h : Fin k → ℤ) : vinogradovCountWithTarget s k X h = 0 := by
  have hfl : ⌊X⌋₊ = 0 := Nat.floor_eq_zero.mpr hX
  rw [vinogradovCountWithTarget_def, hfl, Nat.cast_zero,
    vinogradovSolFinset_eq_empty_of_lt hs (by norm_num : (0 : ℤ) < 1) h, Finset.card_empty]

/-- The homogeneous Vinogradov solution count $J_{s, k}(X) = J_{s, k}(X; 0)$ over
$\{1, \dots, \lfloor X \rfloor_+\}$. -/
noncomputable def vinogradovCount (s k : ℕ) (X : ℝ) : ℕ :=
  vinogradovCountWithTarget s k X 0

/-- Definitional equality for `CircleMethod.vinogradovCount`. -/
theorem vinogradovCount_def (s k : ℕ) (X : ℝ) :
    vinogradovCount s k X = vinogradovCountWithTarget s k X 0 :=
  rfl

/-- Finset cardinality form of `CircleMethod.vinogradovCount`. -/
theorem vinogradovCount_eq_card (s k : ℕ) (X : ℝ) :
    vinogradovCount s k X = (vinogradovSolFinset s k 1 (⌊X⌋₊ : ℤ) 0).card :=
  rfl

/-- `CircleMethod.vinogradovCount` depends on `X` only through `⌊X⌋₊`. -/
theorem vinogradovCount_eq_floor (s k : ℕ) (X : ℝ) :
    vinogradovCount s k X = vinogradovCount s k (⌊X⌋₊ : ℝ) := by
  simp only [vinogradovCount_def, vinogradovCountWithTarget_def, Nat.floor_natCast]

/-- Monotonicity of `CircleMethod.vinogradovCount` in the real range `X`. -/
theorem vinogradovCount_mono_right {s k : ℕ} {X₁ X₂ : ℝ} (hX : X₁ ≤ X₂) :
    vinogradovCount s k X₁ ≤ vinogradovCount s k X₂ :=
  vinogradovCountWithTarget_mono hX 0

/-- Antitonicity of `CircleMethod.vinogradovCount` in the degree `k`. -/
theorem vinogradovCount_anti_degree {s k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (X : ℝ) :
    vinogradovCount s k₂ X ≤ vinogradovCount s k₁ X := by
  rw [vinogradovCount_eq_card, vinogradovCount_eq_card]
  have hsub := vinogradovSolFinset_anti_degree (s := s) (a := 1) (b := (⌊X⌋₊ : ℤ)) (h := 0) hk
  have h0 : (fun j : Fin k₁ ↦ (0 : Fin k₂ → ℤ) (Fin.castLE hk j)) = 0 := rfl
  rw [h0] at hsub
  exact Finset.card_le_card hsub

/-- With `s = 0` variables, `CircleMethod.vinogradovCount` equals `1`. -/
@[simp, grind =]
theorem vinogradovCount_zero_left (k : ℕ) (X : ℝ) : vinogradovCount 0 k X = 1 := by
  simp [vinogradovCount_eq_card]

/-- At degree `k = 0`, `CircleMethod.vinogradovCount` equals `⌊X⌋₊ ^ (2 * s)`. -/
@[simp, grind =]
theorem vinogradovCount_zero_degree (s : ℕ) (X : ℝ) :
    vinogradovCount s 0 X = ⌊X⌋₊ ^ (2 * s) := by
  rw [vinogradovCount_eq_card, card_vinogradovSolFinset_zero_degree, card_Icc_one_nat]

/-- At cutoff `X = 1`, `CircleMethod.vinogradovCount` equals `1`. -/
@[simp, grind =]
theorem vinogradovCount_one_right (s k : ℕ) : vinogradovCount s k 1 = 1 := by
  by_cases hs : s = 0
  · subst hs; simp
  · rw [vinogradovCount_eq_card, Nat.floor_one]
    have hset : vinogradovSolFinset s k 1 (1 : ℕ) 0 =
        {(fun _ ↦ 1, fun _ ↦ 1)} := by
      ext p
      simp only [mem_vinogradovSolFinset, Nat.cast_one, Finset.mem_Icc,
        Finset.mem_singleton, Prod.ext_iff, funext_iff]
      constructor
      · rintro ⟨h1, h2, -⟩
        exact ⟨fun i ↦ le_antisymm (h1 i).2 (h1 i).1,
          fun i ↦ le_antisymm (h2 i).2 (h2 i).1⟩
      · rintro ⟨h1, h2⟩
        simp only [h1, h2]
        exact ⟨fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ by simp⟩
    rw [hset, Finset.card_singleton]

/-- Trivial upper bound `J_{s, k}(X) ≤ ⌊X⌋₊ ^ (2 * s)`. -/
theorem vinogradovCount_le_pow (s k : ℕ) (X : ℝ) :
    vinogradovCount s k X ≤ ⌊X⌋₊ ^ (2 * s) := by
  rw [vinogradovCount_eq_card]
  simpa [card_Icc_one_nat] using card_vinogradovSolFinset_le s k 1 (⌊X⌋₊ : ℤ) 0

/-- Centered-interval Vinogradov solution count over `[-(⌊C₀ * Y⌋₊), ⌊C₀ * Y⌋₊] ∩ ℤ`. -/
noncomputable def vinogradovCenteredCount (s k : ℕ) (C₀ Y : ℝ) : ℕ :=
  (vinogradovSolFinset s k (-(⌊C₀ * Y⌋₊ : ℤ)) (⌊C₀ * Y⌋₊ : ℤ) 0).card

/-- Definitional equality for `CircleMethod.vinogradovCenteredCount`. -/
theorem vinogradovCenteredCount_def (s k : ℕ) (C₀ Y : ℝ) :
    vinogradovCenteredCount s k C₀ Y =
      (vinogradovSolFinset s k (-(⌊C₀ * Y⌋₊ : ℤ)) (⌊C₀ * Y⌋₊ : ℤ) 0).card :=
  rfl

/-- With `s = 0` variables, `CircleMethod.vinogradovCenteredCount` equals `1`. -/
@[simp, grind =]
theorem vinogradovCenteredCount_zero_left (k : ℕ) (C₀ Y : ℝ) :
    vinogradovCenteredCount 0 k C₀ Y = 1 := by
  simp [vinogradovCenteredCount_def]

/-! ### Multivariate Weyl exponential sum and orthogonality inequality -/

/-- Multivariate degree-`k` Weyl exponential sum over `[a, b] ∩ ℤ`:
`∑ n ∈ Finset.Icc a b, stdExp (∑ j : Fin k, α j * (n : ℝ) ^ (j.val + 1))`. -/
noncomputable def vinogradovWeylSum (k : ℕ) (a b : ℤ) (α : Fin k → ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc a b, stdExp (∑ j : Fin k, α j * (n : ℝ) ^ (j.val + 1))

/-- Definitional equality for `CircleMethod.vinogradovWeylSum`. -/
theorem vinogradovWeylSum_def (k : ℕ) (a b : ℤ) (α : Fin k → ℝ) :
    vinogradovWeylSum k a b α =
      ∑ n ∈ Finset.Icc a b, stdExp (∑ j : Fin k, α j * (n : ℝ) ^ (j.val + 1)) :=
  rfl

/-- Over an empty interval `b < a`, `CircleMethod.vinogradovWeylSum` vanishes identically. -/
@[simp, grind =]
theorem vinogradovWeylSum_eq_zero_of_lt (k : ℕ) {a b : ℤ} (hab : b < a) (α : Fin k → ℝ) :
    vinogradovWeylSum k a b α = 0 := by
  simp [vinogradovWeylSum_def, Finset.Icc_eq_empty_of_lt hab]

/-- Continuity of `CircleMethod.vinogradovWeylSum` in the frequency vector `α : Fin k → ℝ`. -/
@[fun_prop]
theorem continuous_vinogradovWeylSum (k : ℕ) (a b : ℤ) :
    Continuous (vinogradovWeylSum k a b) := by
  rw [show vinogradovWeylSum k a b =
      fun α ↦ ∑ n ∈ Finset.Icc a b, stdExp (∑ j : Fin k, α j * (n : ℝ) ^ (j.val + 1)) from
    funext (vinogradovWeylSum_def k a b)]
  fun_prop

/-- Triangle-inequality bound `‖vinogradovWeylSum k a b α‖ ≤ (Finset.Icc a b).card`. -/
theorem norm_vinogradovWeylSum_le (k : ℕ) (a b : ℤ) (α : Fin k → ℝ) :
    ‖vinogradovWeylSum k a b α‖ ≤ (Finset.Icc a b).card := by
  rw [vinogradovWeylSum_def]
  exact (norm_sum_le _ _).trans (by simp)

private lemma prod_stdExp_univ {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ s, stdExp (f i) = stdExp (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, stdExp_add]

private lemma integral_Icc_zero_one_stdExp_mul_int (m : ℤ) :
    ∫ β in Set.Icc (0 : ℝ) 1, stdExp (β * m) = if m = 0 then (1 : ℂ) else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hm : m = 0
  · subst hm
    simp
  · simp only [hm, ↓reduceIte]
    set c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hm]
    set F : ℝ → ℂ := fun β ↦ stdExp (β * m) / c
    have hF_cont : ContinuousOn F (Set.Icc 0 1) := by dsimp [F]; fun_prop
    have hF_deriv : ∀ β ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (stdExp (β * m)) β := fun β _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ t * (m : ℝ)) (1 * (m : ℝ)) β :=
        (hasDerivAt_id β).mul_const (m : ℝ)
      have hdiv := ((hasDerivAt_stdExp (β * m)).scomp β hlin).div_const c
      have hd_eq : ((1 * (m : ℝ)) • (2 * Real.pi * Complex.I * stdExp (β * m))) / c =
          stdExp (β * m) := by
        rw [Complex.real_smul]
        dsimp [c]
        push_cast
        field_simp [hc]
      simpa only [Function.comp_def, hd_eq] using hdiv
    have hint : IntervalIntegrable (fun β : ℝ ↦ stdExp (β * m)) MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous fun β : ℝ ↦ stdExp (β * m)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv hint]
    dsimp [F]
    simp [one_mul, zero_mul]

private lemma integral_pi_Icc_prod_stdExp (k : ℕ) (m : Fin k → ℤ) :
    ∫ α in Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1),
      ∏ j : Fin k, stdExp (α j * (m j : ℝ)) =
      if ∀ j : Fin k, m j = 0 then (1 : ℂ) else 0 := by
  have hpi :
      (MeasureTheory.volume : MeasureTheory.Measure (Fin k → ℝ)).restrict
          (Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1)) =
        MeasureTheory.Measure.pi
          (fun _ : Fin k ↦ (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict
            (Set.Icc (0 : ℝ) 1)) := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Measure.restrict_pi_pi
      (μ := fun _ : Fin k ↦ (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1)
  rw [hpi, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun j (t : ℝ) ↦ stdExp (t * (m j : ℝ)))]
  simp_rw [integral_Icc_zero_one_stdExp_mul_int]
  by_cases h : ∀ j : Fin k, m j = 0
  · simp [h]
  · simp only [h, ↓reduceIte]
    push Not at h
    rcases h with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private lemma weylSum_pow_mul_star_pow_mul_stdExp (s k : ℕ) (a b : ℤ) (h : Fin k → ℤ)
    (α : Fin k → ℝ) :
    vinogradovWeylSum k a b α ^ s * star (vinogradovWeylSum k a b α) ^ s *
        stdExp (- ∑ j : Fin k, α j * (h j : ℝ)) =
      ∑ p ∈ (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc a b) ×ˢ
          (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc a b),
        ∏ j : Fin k,
          stdExp (α j * (((∑ i : Fin s, p.1 i ^ (j.val + 1) -
            (∑ i : Fin s, p.2 i ^ (j.val + 1) + h j) : ℤ) : ℝ))) := by
  let B := Fintype.piFinset fun _ : Fin s ↦ Finset.Icc a b
  let e : ℤ → ℂ := fun n ↦ stdExp (∑ j : Fin k, α j * (n : ℝ) ^ (j.val + 1))
  have h1 : vinogradovWeylSum k a b α ^ s = ∑ x ∈ B, ∏ i : Fin s, e (x i) := by
    rw [vinogradovWeylSum_def]
    simpa [B, e] using
      (Finset.prod_univ_sum (fun (_ : Fin s) ↦ Finset.Icc a b) (fun _ (n : ℤ) ↦ e n))
  have hstar_def : star (vinogradovWeylSum k a b α) = ∑ n ∈ Finset.Icc a b, star (e n) := by
    rw [vinogradovWeylSum_def, star_sum]
  have h2 : star (vinogradovWeylSum k a b α) ^ s = ∑ y ∈ B, ∏ i : Fin s, star (e (y i)) := by
    rw [hstar_def]
    simpa [B] using
      (Finset.prod_univ_sum (fun (_ : Fin s) ↦ Finset.Icc a b)
        (fun _ (n : ℤ) ↦ star (e n)))
  rw [h1, h2, Finset.sum_mul_sum, Finset.sum_mul]
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have he_prod : ∏ i : Fin s, e (p.1 i) =
      stdExp (∑ j : Fin k, α j * ((∑ i : Fin s, p.1 i ^ (j.val + 1) : ℤ) : ℝ)) := by
    simp only [e, prod_stdExp_univ]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]
    push_cast
    rfl
  have hstar_prod : ∏ i : Fin s, star (e (p.2 i)) =
      stdExp (- ∑ j : Fin k, α j * ((∑ i : Fin s, p.2 i ^ (j.val + 1) : ℤ) : ℝ)) := by
    have hstar_e : ∀ n : ℤ, star (e n) = stdExp (- ∑ j : Fin k, α j * (n : ℝ) ^ (j.val + 1)) :=
      fun n ↦ star_stdExp _
    simp only [hstar_e, prod_stdExp_univ, Finset.sum_neg_distrib]
    congr 2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]
    push_cast
    rfl
  rw [he_prod, hstar_prod, ← stdExp_add, ← stdExp_add, prod_stdExp_univ]
  congr 1
  simp only [Int.cast_sub, Int.cast_add, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  ring

/-- Exact multivariate Parseval integral identity for the solution count of
`CircleMethod.vinogradovSolFinset s k a b h` over the unit cube $[0, 1]^k$. -/
theorem card_vinogradovSolFinset_eq_integral (s k : ℕ) (a b : ℤ) (h : Fin k → ℤ) :
    ((vinogradovSolFinset s k a b h).card : ℂ) =
      ∫ α in Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1),
        vinogradovWeylSum k a b α ^ s * star (vinogradovWeylSum k a b α) ^ s *
          stdExp (- ∑ j : Fin k, α j * (h j : ℝ)) := by
  let S : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1)
  have hS_compact : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_Icc
  simp_rw [weylSum_pow_mul_star_pow_mul_stdExp]
  rw [MeasureTheory.integral_finsetSum]
  · simp_rw [integral_pi_Icc_prod_stdExp]
    rw [vinogradovSolFinset_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hiff :
        (∀ j : Fin k,
          ∑ i : Fin s, p.1 i ^ (j.val + 1) - (∑ i : Fin s, p.2 i ^ (j.val + 1) + h j) = 0) ↔
          (∀ j : Fin k,
            ∑ i : Fin s, p.1 i ^ (j.val + 1) = ∑ i : Fin s, p.2 i ^ (j.val + 1) + h j) := by
      simp only [sub_eq_zero]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd (hiff.mpr h1) h2
    · exact absurd (hiff.mp h2) h1
    · simp
  · intro p _
    have hcont : Continuous fun α : Fin k → ℝ ↦
        ∏ j : Fin k, stdExp (α j * (((∑ i : Fin s, p.1 i ^ (j.val + 1) -
          (∑ i : Fin s, p.2 i ^ (j.val + 1) + h j) : ℤ) : ℝ))) := by
      fun_prop
    exact hcont.continuousOn.integrableOn_compact hS_compact

/-- Orthogonality domination on any integer box `[a, b]`: shifting the target vector by `h`
never increases the solution count relative to `h = 0`. -/
theorem card_vinogradovSolFinset_le_zero (s k : ℕ) (a b : ℤ) (h : Fin k → ℤ) :
    (vinogradovSolFinset s k a b h).card ≤ (vinogradovSolFinset s k a b 0).card := by
  let S : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1)
  have hS_compact : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hzero_int : ((vinogradovSolFinset s k a b 0).card : ℝ) =
      ∫ α in S, ‖vinogradovWeylSum k a b α‖ ^ (2 * s) := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, Complex.ofReal_natCast,
      card_vinogradovSolFinset_eq_integral s k a b 0]
    refine MeasureTheory.setIntegral_congr_fun hS_compact.measurableSet fun α _ ↦ ?_
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, neg_zero,
      stdExp_zero, mul_one]
    rw [← mul_pow, Complex.star_def, Complex.mul_conj', ← pow_mul, ← Complex.ofReal_pow, two_mul]
  have hnorm_le : ((vinogradovSolFinset s k a b h).card : ℝ) ≤
      ∫ α in S, ‖vinogradovWeylSum k a b α‖ ^ (2 * s) := by
    calc ((vinogradovSolFinset s k a b h).card : ℝ)
        = ‖((vinogradovSolFinset s k a b h).card : ℂ)‖ := by simp
      _ = ‖∫ α in S, vinogradovWeylSum k a b α ^ s * star (vinogradovWeylSum k a b α) ^ s *
            stdExp (- ∑ j : Fin k, α j * (h j : ℝ))‖ := by
          rw [card_vinogradovSolFinset_eq_integral]
      _ ≤ ∫ α in S, ‖vinogradovWeylSum k a b α ^ s * star (vinogradovWeylSum k a b α) ^ s *
            stdExp (- ∑ j : Fin k, α j * (h j : ℝ))‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ α in S, ‖vinogradovWeylSum k a b α‖ ^ (2 * s) := by
          refine MeasureTheory.setIntegral_congr_fun hS_compact.measurableSet fun α _ ↦ ?_
          rw [norm_mul, norm_mul, norm_stdExp, mul_one, norm_pow, norm_pow, norm_star,
            ← pow_add, two_mul]
  exact_mod_cast hnorm_le.trans_eq hzero_int.symm

/-- **Orthogonality inequality**: for every target vector `h : Fin k → ℤ`, the inhomogeneous
Vinogradov count is bounded by the homogeneous count,
`vinogradovCountWithTarget s k X h ≤ vinogradovCount s k X`. -/
theorem vinogradovCountWithTarget_le (s k : ℕ) (X : ℝ) (h : Fin k → ℤ) :
    vinogradovCountWithTarget s k X h ≤ vinogradovCount s k X :=
  card_vinogradovSolFinset_le_zero s k 1 (⌊X⌋₊ : ℤ) h

/-! ### Translation invariance and centered-count reduction -/

private lemma sum_add_const_pow_eq_of_powerSums_eq {s k : ℕ} {x y : Fin s → ℤ} (c : ℤ)
    (hxy : ∀ j : Fin k, ∑ i : Fin s, x i ^ (j.val + 1) = ∑ i : Fin s, y i ^ (j.val + 1))
    (j : Fin k) :
    ∑ i : Fin s, (x i + c) ^ (j.val + 1) = ∑ i : Fin s, (y i + c) ^ (j.val + 1) := by
  have hexp : ∀ z : Fin s → ℤ,
      ∑ i : Fin s, (z i + c) ^ (j.val + 1) =
        ∑ r ∈ Finset.range (j.val + 2),
          (∑ i : Fin s, z i ^ r) * (c ^ (j.val + 1 - r) * ↑((j.val + 1).choose r)) := by
    intro z
    simp_rw [add_pow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hexp x, hexp y]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  congr 1
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp only [pow_zero]
  · have hr_lt : r - 1 < k := by
      have hr' := Finset.mem_range.mp hr
      omega
    have hpow := hxy ⟨r - 1, hr_lt⟩
    simpa [Nat.sub_add_cancel hr_pos] using hpow

/-- **Translation invariance**: shifting every coordinate of `(x, y)` by `c : ℤ` yields an explicit
bijection between homogeneous Vinogradov solution finsets on `[a, b]` and `[a + c, b + c]`. -/
def vinogradovSolFinsetShiftEquiv (s k : ℕ) (a b c : ℤ) :
    vinogradovSolFinset s k a b 0 ≃ vinogradovSolFinset s k (a + c) (b + c) 0 where
  toFun p :=
    ⟨(fun i ↦ p.val.1 i + c, fun i ↦ p.val.2 i + c), by
      have hp := mem_vinogradovSolFinset.mp p.property
      rw [mem_vinogradovSolFinset]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
      · have hi := Finset.mem_Icc.mp (hp.1 i)
        exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩
      · have hi := Finset.mem_Icc.mp (hp.2.1 i)
        exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩
      · simpa only [Pi.zero_apply, add_zero] using
          sum_add_const_pow_eq_of_powerSums_eq c (by simpa using hp.2.2) j⟩
  invFun q :=
    ⟨(fun i ↦ q.val.1 i - c, fun i ↦ q.val.2 i - c), by
      have hq := mem_vinogradovSolFinset.mp q.property
      rw [mem_vinogradovSolFinset]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
      · have hi := Finset.mem_Icc.mp (hq.1 i)
        exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩
      · have hi := Finset.mem_Icc.mp (hq.2.1 i)
        exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩
      · simp_rw [sub_eq_add_neg]
        simpa only [Pi.zero_apply, add_zero] using
          sum_add_const_pow_eq_of_powerSums_eq (-c) (by simpa using hq.2.2) j⟩
  left_inv p := by
    ext i <;> simp
  right_inv q := by
    ext i <;> simp

/-- Forward evaluation formula for `CircleMethod.vinogradovSolFinsetShiftEquiv`. -/
@[simp, grind =]
theorem vinogradovSolFinsetShiftEquiv_apply (s k : ℕ) (a b c : ℤ)
    (p : vinogradovSolFinset s k a b 0) :
    ((vinogradovSolFinsetShiftEquiv s k a b c p : (Fin s → ℤ) × (Fin s → ℤ))) =
      (fun i ↦ p.val.1 i + c, fun i ↦ p.val.2 i + c) :=
  rfl

/-- Inverse evaluation formula for `CircleMethod.vinogradovSolFinsetShiftEquiv`. -/
@[simp, grind =]
theorem vinogradovSolFinsetShiftEquiv_symm_apply (s k : ℕ) (a b c : ℤ)
    (q : vinogradovSolFinset s k (a + c) (b + c) 0) :
    (((vinogradovSolFinsetShiftEquiv s k a b c).symm q : (Fin s → ℤ) × (Fin s → ℤ))) =
      (fun i ↦ q.val.1 i - c, fun i ↦ q.val.2 i - c) :=
  rfl

/-- Translation invariance of solution counts:
`(vinogradovSolFinset s k (a + c) (b + c) 0).card = (vinogradovSolFinset s k a b 0).card`. -/
theorem card_vinogradovSolFinset_shift (s k : ℕ) (a b c : ℤ) :
    (vinogradovSolFinset s k (a + c) (b + c) 0).card = (vinogradovSolFinset s k a b 0).card := by
  simpa using Fintype.card_congr (vinogradovSolFinsetShiftEquiv s k a b c).symm

/-- Exact translation identity identifying the centered Vinogradov count on `[-M, M]` with the
positive-interval count on `[1, 2M + 1]`, where `M = ⌊C₀ * Y⌋₊`. -/
theorem vinogradovCenteredCount_eq (s k : ℕ) (C₀ Y : ℝ) :
    vinogradovCenteredCount s k C₀ Y = vinogradovCount s k (2 * (⌊C₀ * Y⌋₊ : ℝ) + 1) := by
  let M : ℕ := ⌊C₀ * Y⌋₊
  have hfl : ⌊2 * (M : ℝ) + 1⌋₊ = 2 * M + 1 := by
    exact_mod_cast Nat.floor_natCast (2 * M + 1)
  have hshift := card_vinogradovSolFinset_shift s k (-(M : ℤ)) (M : ℤ) ((M : ℤ) + 1)
  have hlo : -(M : ℤ) + ((M : ℤ) + 1) = 1 := by omega
  have hhi : (M : ℤ) + ((M : ℤ) + 1) = ((2 * M + 1 : ℕ) : ℤ) := by push_cast; omega
  rw [hlo, hhi] at hshift
  rw [vinogradovCenteredCount_def, vinogradovCount_eq_card, hfl]
  exact hshift.symm

/-- Centered-count upper bound in terms of the positive-interval count at cutoff
`2 * ⌊C₀ * Y⌋₊ + 1`. -/
theorem vinogradovCenteredCount_le (s k : ℕ) (C₀ Y : ℝ) :
    vinogradovCenteredCount s k C₀ Y ≤ vinogradovCount s k (2 * (⌊C₀ * Y⌋₊ : ℝ) + 1) :=
  (vinogradovCenteredCount_eq s k C₀ Y).le

/-- When `0 ≤ C₀` and `0 ≤ Y`, the centered Vinogradov count is bounded by
`vinogradovCount s k (2 * C₀ * Y + 1)`. -/
theorem vinogradovCenteredCount_le_of_nonneg (s k : ℕ) {C₀ Y : ℝ} (hC₀ : 0 ≤ C₀) (hY : 0 ≤ Y) :
    vinogradovCenteredCount s k C₀ Y ≤ vinogradovCount s k (2 * C₀ * Y + 1) := by
  refine (vinogradovCenteredCount_le s k C₀ Y).trans (vinogradovCount_mono_right ?_)
  have hfl : (⌊C₀ * Y⌋₊ : ℝ) ≤ C₀ * Y := Nat.floor_le (mul_nonneg hC₀ hY)
  linarith

/-! ### Unconditional base cases and sharpness obstructions (under standard Lean axioms) -/

/-- **Diagonal lower bound** (under standard Lean axioms): every tuple `x ∈ {1, ..., ⌊X⌋₊}^s`
yields a diagonal solution `(x, x)`, so `⌊X⌋₊ ^ s ≤ vinogradovCount s k X`. -/
theorem floor_pow_le_vinogradovCount (s k : ℕ) (X : ℝ) :
    ⌊X⌋₊ ^ s ≤ vinogradovCount s k X := by
  rw [vinogradovCount_eq_card]
  let box : Finset (Fin s → ℤ) := Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 (⌊X⌋₊ : ℤ)
  have hcard : box.card = ⌊X⌋₊ ^ s := by
    simp [box, Fintype.card_piFinset]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun x ↦ (x, x)) ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Fintype.mem_piFinset, box] at hx
    simp [hx]
  · intro x _ y _ hxy
    exact congr_arg Prod.fst hxy

private lemma exists_nat_rpow_gt_real {η : ℝ} (hη : 0 < η) (M : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ M < (N : ℝ) ^ η := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (max M 1 ^ η⁻¹))
  refine ⟨N, ?_, ?_⟩
  · have h1 : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    exact_mod_cast h1.le
  · have hM1 : (0 : ℝ) < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hlt : max M 1 ^ η⁻¹ < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hM1.le _) hlt hη
    rw [← Real.rpow_mul hM1.le, inv_mul_cancel₀ hη.ne', Real.rpow_one] at hpow
    exact lt_of_le_of_lt (le_max_left M 1) hpow

/-- **Subcritical hypothesis-sharpness counterexample** (under standard Lean axioms): whenever
`ε < k * (k + 1) / 2 - s`, no uniform bound
`vinogradovCount s k X ≤ C * X ^ (2 * s - k * (k + 1) / 2 + ε)` holds for all `X ≥ 1`. -/
theorem not_vinogradovCount_bound_of_lt {s k : ℕ} {ε : ℝ}
    (hε : ε < ((k * (k + 1) / 2 : ℕ) : ℝ) - s) :
    ¬ ∃ C > 0, ∀ X : ℝ, 1 ≤ X →
      (vinogradovCount s k X : ℝ) ≤ C * X ^ ((2 * s : ℝ) - (k * (k + 1) / 2 : ℕ) + ε) := by
  rintro ⟨C, -, hC⟩
  let η : ℝ := ((k * (k + 1) / 2 : ℕ) : ℝ) - s - ε
  have hη : 0 < η := sub_pos.mpr hε
  obtain ⟨N, hN1, hNgt⟩ := exists_nat_rpow_gt_real hη C
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1R
  have hlow : (N : ℝ) ^ (s : ℝ) ≤ (vinogradovCount s k N : ℝ) := by
    rw [Real.rpow_natCast]
    have hdiag := floor_pow_le_vinogradovCount s k (N : ℝ)
    rw [Nat.floor_natCast] at hdiag
    exact_mod_cast hdiag
  have hup := hC (N : ℝ) hN1R
  have hchain : (N : ℝ) ^ (s : ℝ) ≤ C * (N : ℝ) ^ ((2 * s : ℝ) - (k * (k + 1) / 2 : ℕ) + ε) :=
    hlow.trans hup
  have hsplit : (N : ℝ) ^ (s : ℝ) =
      (N : ℝ) ^ η * (N : ℝ) ^ ((2 * s : ℝ) - (k * (k + 1) / 2 : ℕ) + ε) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    dsimp [η]
    ring
  rw [hsplit] at hchain
  have hle := le_of_mul_le_mul_right hchain (Real.rpow_pos_of_pos hNpos _)
  linarith

/-- **Subcritical regime obstruction for all `ε > 0`** (under standard Lean axioms): whenever
`s < k * (k + 1) / 2`, the supercritical Vinogradov exponent `2 * s - k * (k + 1) / 2 + ε` fails
for every sufficiently small `ε > 0`. -/
theorem not_vinogradovCount_forall_eps_of_lt {s k : ℕ} (hlt : s < k * (k + 1) / 2) :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ X : ℝ, 1 ≤ X →
      (vinogradovCount s k X : ℝ) ≤ C * X ^ ((2 * s : ℝ) - (k * (k + 1) / 2 : ℕ) + ε) := by
  intro hall
  have hgap : (1 : ℝ) ≤ ((k * (k + 1) / 2 : ℕ) : ℝ) - s := by
    have hnat : s + 1 ≤ k * (k + 1) / 2 := hlt
    have hcast : (s : ℝ) + 1 ≤ ((k * (k + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  exact not_vinogradovCount_bound_of_lt (s := s) (k := k) (ε := (1 / 2 : ℝ)) (by linarith)
    (hall (1 / 2) (by norm_num))

/-- **Nontrivial base case 1 (`k = 1`, under standard Lean axioms)**: for `1 ≤ s` and `1 ≤ X`,
fixing `x` and the last `s - 1` coordinates of `y` uniquely determines `y₀`, giving
`(vinogradovCount s 1 X : ℝ) ≤ X ^ ((2 * s : ℝ) - 1)`. -/
theorem vinogradovCount_deg_one_le {s : ℕ} (hs : 1 ≤ s) {X : ℝ} (hX : 1 ≤ X) :
    (vinogradovCount s 1 X : ℝ) ≤ X ^ ((2 * s : ℝ) - 1) := by
  let N : ℕ := ⌊X⌋₊
  let i₀ : Fin s := ⟨0, hs⟩
  let I : Finset ℤ := Finset.Icc 1 (N : ℤ)
  let cod : Finset ((Fin s → ℤ) × ({i : Fin s // i ≠ i₀} → ℤ)) :=
    (Fintype.piFinset fun _ : Fin s ↦ I) ×ˢ (Fintype.piFinset fun _ : {i : Fin s // i ≠ i₀} ↦ I)
  let proj : (Fin s → ℤ) × (Fin s → ℤ) → (Fin s → ℤ) × ({i : Fin s // i ≠ i₀} → ℤ) :=
    fun p ↦ (p.1, fun i ↦ p.2 i.val)
  have hcount_le : vinogradovCount s 1 X ≤ N ^ (2 * s - 1) := by
    rw [vinogradovCount_eq_card]
    calc (vinogradovSolFinset s 1 1 (N : ℤ) 0).card
        ≤ cod.card := by
          refine Finset.card_le_card_of_injOn proj ?_ ?_
          · intro p hp
            rw [Finset.mem_coe, mem_vinogradovSolFinset] at hp
            simp only [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset, proj, cod]
            exact ⟨hp.1, fun i ↦ hp.2.1 i.val⟩
          · intro p hp q hq hpq
            rw [Finset.mem_coe, mem_vinogradovSolFinset] at hp hq
            have h1 : p.1 = q.1 := by simpa [proj] using congr_arg Prod.fst hpq
            have h2 : ∀ i : Fin s, i ≠ i₀ → p.2 i = q.2 i := fun i hi ↦ by
              simpa [proj] using congr_fun (congr_arg Prod.snd hpq) ⟨i, hi⟩
            have hp0 := hp.2.2 0
            have hq0 := hq.2.2 0
            simp only [Fin.val_zero, zero_add, pow_one, Pi.zero_apply, add_zero] at hp0 hq0
            rw [h1] at hp0
            have hsum_eq : ∑ i : Fin s, p.2 i = ∑ i : Fin s, q.2 i := hp0.symm.trans hq0
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum_eq
            have herase :
                ∑ i ∈ Finset.univ.erase i₀, p.2 i = ∑ i ∈ Finset.univ.erase i₀, q.2 i :=
              Finset.sum_congr rfl fun i hi ↦ h2 i (Finset.ne_of_mem_erase hi)
            rw [herase] at hsum_eq
            have hi₀ : p.2 i₀ = q.2 i₀ := by linarith
            refine Prod.ext h1 (funext fun i ↦ ?_)
            by_cases hi : i = i₀
            · exact hi ▸ hi₀
            · exact h2 i hi
      _ = N ^ (2 * s - 1) := by
          rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset,
            Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
            Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique,
            ← pow_add]
          simp only [I, card_Icc_one_nat]
          congr 1
          omega
  have hNleX : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hexp : ((2 * s - 1 : ℕ) : ℝ) = (2 * s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  calc (vinogradovCount s 1 X : ℝ)
      ≤ ((N ^ (2 * s - 1) : ℕ) : ℝ) := by exact_mod_cast hcount_le
    _ = (N : ℝ) ^ ((2 * s : ℝ) - 1) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, hexp]
    _ ≤ X ^ ((2 * s : ℝ) - 1) := by
        refine Real.rpow_le_rpow (Nat.cast_nonneg N) hNleX ?_
        have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
        linarith

private lemma deg_two_three_cross_prod {x y : Fin 3 → ℤ}
    (h1 : x 0 + x 1 + x 2 = y 0 + y 1 + y 2)
    (h2 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) :
    (x 2 - y 0) * (x 2 - y 1) = (y 2 - x 0) * (y 2 - x 1) := by
  have hsq : (x 0 + x 1 + x 2) ^ 2 = (y 0 + y 1 + y 2) ^ 2 := by rw [h1]
  have hpair : x 0 * x 1 + x 0 * x 2 + x 1 * x 2 = y 0 * y 1 + y 0 * y 2 + y 1 * y 2 := by
    linarith
  have hy01 : y 0 + y 1 = x 0 + x 1 + x 2 - y 2 := by linarith
  have hx01 : x 0 + x 1 = y 0 + y 1 + y 2 - x 2 := by linarith
  have hlhs : (x 2 - y 0) * (x 2 - y 1) =
      x 2 * y 2 - x 2 * x 0 - x 2 * x 1 + y 0 * y 1 := by
    rw [show (x 2 - y 0) * (x 2 - y 1) = x 2 ^ 2 - x 2 * (y 0 + y 1) + y 0 * y 1 by ring, hy01]
    ring
  have hrhs : (y 2 - x 0) * (y 2 - x 1) =
      x 2 * y 2 - y 2 * y 0 - y 2 * y 1 + x 0 * x 1 := by
    rw [show (y 2 - x 0) * (y 2 - x 1) = y 2 ^ 2 - y 2 * (x 0 + x 1) + x 0 * x 1 by ring, hx01]
    ring
  rw [hlhs, hrhs]
  linarith [hpair]

private lemma deg_two_three_zero_branch_card (N : ℕ) :
    ((vinogradovSolFinset 3 2 1 (N : ℤ) 0).filter
      fun p ↦ (p.2 2 - p.1 0) * (p.2 2 - p.1 1) = 0).card ≤ 4 * N ^ 3 := by
  let I : Finset ℤ := Finset.Icc 1 (N : ℤ)
  let box3 : Finset (ℤ × ℤ × ℤ) := I ×ˢ I ×ˢ I
  let cod : Finset ((ℤ × ℤ × ℤ) × Fin 4) := box3 ×ˢ Finset.univ
  let tag : (Fin 3 → ℤ) × (Fin 3 → ℤ) → Fin 4 := fun p ↦
    if p.2 2 = p.1 0 then (if p.1 2 = p.2 0 then 0 else 1)
    else (if p.1 2 = p.2 0 then 2 else 3)
  let proj : (Fin 3 → ℤ) × (Fin 3 → ℤ) → (ℤ × ℤ × ℤ) × Fin 4 :=
    fun p ↦ ((p.1 0, p.1 1, p.1 2), tag p)
  have hcod : cod.card = 4 * N ^ 3 := by
    simp only [cod, box3, Finset.card_product, Finset.card_univ, Fintype.card_fin, I,
      card_Icc_one_nat]
    ring
  rw [← hcod]
  refine Finset.card_le_card_of_injOn proj ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter, mem_vinogradovSolFinset] at hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true, proj, cod, box3]
    exact ⟨hp.1.1 0, hp.1.1 1, hp.1.1 2⟩
  · intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_filter, mem_vinogradovSolFinset] at hp hq
    have hx0 : p.1 0 = q.1 0 := congr_arg (fun z ↦ z.1.1) hpq
    have hx1 : p.1 1 = q.1 1 := congr_arg (fun z ↦ z.1.2.1) hpq
    have hx2 : p.1 2 = q.1 2 := congr_arg (fun z ↦ z.1.2.2) hpq
    have hx : p.1 = q.1 := by
      ext i
      fin_cases i <;> assumption
    have htag : tag p = tag q := congr_arg Prod.snd hpq
    have hp1 : p.1 0 + p.1 1 + p.1 2 = p.2 0 + p.2 1 + p.2 2 := by
      simpa [Fin.sum_univ_three] using hp.1.2.2 0
    have hp2 : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 := by
      simpa [Fin.sum_univ_three] using hp.1.2.2 1
    have hq1 : q.1 0 + q.1 1 + q.1 2 = q.2 0 + q.2 1 + q.2 2 := by
      simpa [Fin.sum_univ_three] using hq.1.2.2 0
    have hq2 : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 = q.2 0 ^ 2 + q.2 1 ^ 2 + q.2 2 ^ 2 := by
      simpa [Fin.sum_univ_three] using hq.1.2.2 1
    have hpc : (p.1 2 - p.2 0) * (p.1 2 - p.2 1) = 0 := by
      rw [deg_two_three_cross_prod hp1 hp2]; exact hp.2
    have hqc : (q.1 2 - q.2 0) * (q.1 2 - q.2 1) = 0 := by
      rw [deg_two_three_cross_prod hq1 hq2]; exact hq.2
    have hpy : p.2 2 = p.1 0 ∨ p.2 2 = p.1 1 := by
      rcases mul_eq_zero.mp hp.2 with h | h <;> [left; right] <;> linarith
    have hqy : q.2 2 = q.1 0 ∨ q.2 2 = q.1 1 := by
      rcases mul_eq_zero.mp hq.2 with h | h <;> [left; right] <;> linarith
    have hpx : p.1 2 = p.2 0 ∨ p.1 2 = p.2 1 := by
      rcases mul_eq_zero.mp hpc with h | h <;> [left; right] <;> linarith
    have hqx : q.1 2 = q.2 0 ∨ q.1 2 = q.2 1 := by
      rcases mul_eq_zero.mp hqc with h | h <;> [left; right] <;> linarith
    have hy : p.2 = q.2 := by
      ext i
      by_cases hpa : p.2 2 = p.1 0 <;> by_cases hpb : p.1 2 = p.2 0 <;>
        by_cases hqa : q.2 2 = q.1 0 <;> by_cases hqb : q.1 2 = q.2 0
      all_goals simp only [tag, hpa, hpb, hqa, hqb, ↓reduceIte] at htag
      all_goals try exact absurd htag (by decide)
      · fin_cases i <;> dsimp <;> linarith
      · have hp12 : p.1 2 = p.2 1 := hpx.resolve_left hpb
        have hq12 : q.1 2 = q.2 1 := hqx.resolve_left hqb
        fin_cases i <;> dsimp <;> linarith
      · have hp22 : p.2 2 = p.1 1 := hpy.resolve_left hpa
        have hq22 : q.2 2 = q.1 1 := hqy.resolve_left hqa
        fin_cases i <;> dsimp <;> linarith
      · have hp22 : p.2 2 = p.1 1 := hpy.resolve_left hpa
        have hq22 : q.2 2 = q.1 1 := hqy.resolve_left hqa
        have hp12 : p.1 2 = p.2 1 := hpx.resolve_left hpb
        have hq12 : q.1 2 = q.2 1 := hqx.resolve_left hqb
        fin_cases i <;> dsimp <;> linarith
    exact Prod.ext hx hy

private lemma deg_two_three_nonzero_branch_card {N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (((vinogradovSolFinset 3 2 1 (N : ℤ) 0).filter
      fun p ↦ (p.2 2 - p.1 0) * (p.2 2 - p.1 1) ≠ 0).card : ℝ) ≤
      2 * Nat.divisorRpowBoundConst (ε / 2) * (N : ℝ) ^ (3 + ε) := by
  let I : Finset ℤ := Finset.Icc 1 (N : ℤ)
  let box3 : Finset (ℤ × ℤ × ℤ) := I ×ˢ I ×ˢ I
  let Mfn : ℤ × ℤ × ℤ → ℤ := fun t ↦ (t.1 - t.2.1) * (t.1 - t.2.2)
  let target : Finset ((ℤ × ℤ × ℤ) × ℤ) :=
    box3.biUnion fun t ↦
      ((Mfn t).natAbs.divisors ×ˢ (Finset.univ : Finset Bool)).image
        fun b ↦ (t, if b.2 then (b.1 : ℤ) else -(b.1 : ℤ))
  let proj : (Fin 3 → ℤ) × (Fin 3 → ℤ) → (ℤ × ℤ × ℤ) × ℤ :=
    fun p ↦ ((p.2 2, p.1 0, p.1 1), p.1 2 - p.2 0)
  have hle_target :
      ((vinogradovSolFinset 3 2 1 (N : ℤ) 0).filter
        fun p ↦ (p.2 2 - p.1 0) * (p.2 2 - p.1 1) ≠ 0).card ≤ target.card := by
    refine Finset.card_le_card_of_injOn proj ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, mem_vinogradovSolFinset] at hp
      have hp1 : p.1 0 + p.1 1 + p.1 2 = p.2 0 + p.2 1 + p.2 2 := by
        simpa [Fin.sum_univ_three] using hp.1.2.2 0
      have hp2 : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 := by
        simpa [Fin.sum_univ_three] using hp.1.2.2 1
      have hcross := deg_two_three_cross_prod hp1 hp2
      have hM_ne : Mfn (p.2 2, p.1 0, p.1 1) ≠ 0 := hp.2
      have hdvd : (p.1 2 - p.2 0).natAbs ∣ (Mfn (p.2 2, p.1 0, p.1 1)).natAbs :=
        Int.natAbs_dvd_natAbs.mpr ⟨p.1 2 - p.2 1, hcross.symm⟩
      have hmem_div : (p.1 2 - p.2 0).natAbs ∈ (Mfn (p.2 2, p.1 0, p.1 1)).natAbs.divisors :=
        Nat.mem_divisors.mpr ⟨hdvd, Int.natAbs_ne_zero.mpr hM_ne⟩
      rw [Finset.mem_coe]
      refine Finset.mem_biUnion.mpr ⟨(p.2 2, p.1 0, p.1 1), ?_, ?_⟩
      · simp only [box3, Finset.mem_product]
        exact ⟨hp.1.2.1 2, hp.1.1 0, hp.1.1 1⟩
      · rw [Finset.mem_image]
        by_cases hnonneg : 0 ≤ p.1 2 - p.2 0
        · refine ⟨((p.1 2 - p.2 0).natAbs, true),
            Finset.mem_product.mpr ⟨hmem_div, Finset.mem_univ _⟩, ?_⟩
          simp [proj, Int.natAbs_of_nonneg hnonneg]
        · refine ⟨((p.1 2 - p.2 0).natAbs, false),
            Finset.mem_product.mpr ⟨hmem_div, Finset.mem_univ _⟩, ?_⟩
          have hneg : p.1 2 - p.2 0 ≤ 0 := le_of_not_ge hnonneg
          simp [proj, Int.ofNat_natAbs_of_nonpos hneg]
    · intro p hp q hq hpq
      rw [Finset.mem_coe, Finset.mem_filter, mem_vinogradovSolFinset] at hp hq
      have hy2 : p.2 2 = q.2 2 := congr_arg (fun z ↦ z.1.1) hpq
      have hx0 : p.1 0 = q.1 0 := congr_arg (fun z ↦ z.1.2.1) hpq
      have hx1 : p.1 1 = q.1 1 := congr_arg (fun z ↦ z.1.2.2) hpq
      have hd1 : p.1 2 - p.2 0 = q.1 2 - q.2 0 := congr_arg Prod.snd hpq
      have hp1 : p.1 0 + p.1 1 + p.1 2 = p.2 0 + p.2 1 + p.2 2 := by
        simpa [Fin.sum_univ_three] using hp.1.2.2 0
      have hp2 : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 := by
        simpa [Fin.sum_univ_three] using hp.1.2.2 1
      have hq1 : q.1 0 + q.1 1 + q.1 2 = q.2 0 + q.2 1 + q.2 2 := by
        simpa [Fin.sum_univ_three] using hq.1.2.2 0
      have hq2 : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 = q.2 0 ^ 2 + q.2 1 ^ 2 + q.2 2 ^ 2 := by
        simpa [Fin.sum_univ_three] using hq.1.2.2 1
      have hpc := deg_two_three_cross_prod hp1 hp2
      have hqc := deg_two_three_cross_prod hq1 hq2
      have hM_eq : (p.2 2 - p.1 0) * (p.2 2 - p.1 1) = (q.2 2 - q.1 0) * (q.2 2 - q.1 1) := by
        rw [hy2, hx0, hx1]
      have hd1_ne : p.1 2 - p.2 0 ≠ 0 := by
        intro h0
        apply hp.2
        rw [← hpc, h0, zero_mul]
      have hd2 : p.1 2 - p.2 1 = q.1 2 - q.2 1 := by
        apply mul_left_cancel₀ hd1_ne
        rw [hpc, hM_eq, ← hqc, hd1]
      have hx2 : p.1 2 = q.1 2 := by linarith
      have hy0 : p.2 0 = q.2 0 := by linarith
      have hy1 : p.2 1 = q.2 1 := by linarith
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · fin_cases i <;> assumption
      · fin_cases i <;> assumption
  have htarget_nat :
      target.card ≤ ∑ t ∈ box3, 2 * (Mfn t).natAbs.divisors.card := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ ↦ ?_)
    refine Finset.card_image_le.trans_eq ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  have hM_bound : ∀ t ∈ box3, (Mfn t).natAbs ≤ N ^ 2 := by
    intro t ht
    simp only [box3, I, Finset.mem_product, Finset.mem_Icc] at ht
    have h1 : (t.1 - t.2.1).natAbs ≤ N := by
      rcases ht with ⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩, _⟩
      omega
    have h2 : (t.1 - t.2.2).natAbs ≤ N := by
      rcases ht with ⟨⟨ha1, haN⟩, _, ⟨hc1, hcN⟩⟩
      omega
    calc (Mfn t).natAbs
        = (t.1 - t.2.1).natAbs * (t.1 - t.2.2).natAbs := Int.natAbs_mul _ _
      _ ≤ N * N := Nat.mul_le_mul h1 h2
      _ = N ^ 2 := (sq N).symm
  have hbox3_card : box3.card = N ^ 3 := by
    simp only [box3, Finset.card_product, I, card_Icc_one_nat]
    ring
  have hdiv_bound : ∀ t ∈ box3,
      ((Mfn t).natAbs.divisors.card : ℝ) ≤
        Nat.divisorRpowBoundConst (ε / 2) * (N : ℝ) ^ ε := by
    intro t ht
    have hsub := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (half_pos hε) (Mfn t).natAbs
    have hCpos := Nat.divisorRpowBoundConst_pos (half_pos hε)
    have hrpow : (((Mfn t).natAbs : ℝ) ^ (ε / 2)) ≤ (N : ℝ) ^ ε := by
      calc (((Mfn t).natAbs : ℝ) ^ (ε / 2))
          ≤ ((N ^ 2 : ℕ) : ℝ) ^ (ε / 2) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hM_bound t ht) (by positivity)
        _ = ((N : ℝ) ^ (2 : ℝ)) ^ (ε / 2) := by rw [Nat.cast_pow, Real.rpow_two]
        _ = (N : ℝ) ^ ε := by
            rw [← Real.rpow_mul (Nat.cast_nonneg N)]
            congr 1
            ring
    exact hsub.trans (mul_le_mul_of_nonneg_left hrpow hCpos.le)
  calc (((vinogradovSolFinset 3 2 1 (N : ℤ) 0).filter
          fun p ↦ (p.2 2 - p.1 0) * (p.2 2 - p.1 1) ≠ 0).card : ℝ)
      ≤ (target.card : ℝ) := by exact_mod_cast hle_target
    _ ≤ ∑ t ∈ box3, (2 : ℝ) * ((Mfn t).natAbs.divisors.card : ℝ) := by
        exact_mod_cast htarget_nat
    _ ≤ ∑ _t ∈ box3, (2 : ℝ) * (Nat.divisorRpowBoundConst (ε / 2) * (N : ℝ) ^ ε) :=
        Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (hdiv_bound t ht) zero_le_two
    _ = 2 * Nat.divisorRpowBoundConst (ε / 2) * (N : ℝ) ^ (3 + ε) := by
        rw [Finset.sum_const, hbox3_card, nsmul_eq_mul]
        have hexp : (N : ℝ) ^ 3 * (N : ℝ) ^ ε = (N : ℝ) ^ (3 + ε) := by
          rcases eq_or_ne N 0 with rfl | hN0
          · simp [Real.zero_rpow (by linarith : (3 : ℝ) + ε ≠ 0)]
          · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
            rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_add hNpos]
            norm_num
        calc ((N ^ 3 : ℕ) : ℝ) * (2 * (Nat.divisorRpowBoundConst (ε / 2) * (N : ℝ) ^ ε))
            = 2 * Nat.divisorRpowBoundConst (ε / 2) * ((N : ℝ) ^ 3 * (N : ℝ) ^ ε) := by
              push_cast; ring
          _ = 2 * Nat.divisorRpowBoundConst (ε / 2) * (N : ℝ) ^ (3 + ε) := by rw [hexp]

/-- **Base case `s = 3, k = 2`** (under standard Lean axioms): for every `ε > 0`, there exists
`C > 0` such that `vinogradovCount 3 2 X ≤ C * X ^ (3 + ε)` for all `X ≥ 1`. -/
theorem vinogradovCount_three_two_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ X : ℝ, 1 ≤ X → (vinogradovCount 3 2 X : ℝ) ≤ C * X ^ (3 + ε) := by
  refine ⟨4 + 2 * Nat.divisorRpowBoundConst (ε / 2), ?_, fun X hX ↦ ?_⟩
  · have hCpos := Nat.divisorRpowBoundConst_pos (half_pos hε)
    linarith
  · let N : ℕ := ⌊X⌋₊
    have hN1 : 1 ≤ N := Nat.le_floor (by simpa using hX)
    have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hNleX : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
    have hsplit_gen : ∀ S : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)), S.card =
        (S.filter fun p ↦ (p.2 2 - p.1 0) * (p.2 2 - p.1 1) = 0).card +
        (S.filter fun p ↦ (p.2 2 - p.1 0) * (p.2 2 - p.1 1) ≠ 0).card := fun S ↦ by
      simpa only [ne_eq] using
        (Finset.card_filter_add_card_filter_not (s := S)
          (fun p ↦ (p.2 2 - p.1 0) * (p.2 2 - p.1 1) = 0)).symm
    have hsplit := hsplit_gen (vinogradovSolFinset 3 2 1 (N : ℤ) 0)
    have h0R : (((vinogradovSolFinset 3 2 1 (N : ℤ) 0).filter
        fun p ↦ (p.2 2 - p.1 0) * (p.2 2 - p.1 1) = 0).card : ℝ) ≤ 4 * (N : ℝ) ^ (3 + ε) := by
      have h0N : (((vinogradovSolFinset 3 2 1 (N : ℤ) 0).filter
          fun p ↦ (p.2 2 - p.1 0) * (p.2 2 - p.1 1) = 0).card : ℝ) ≤ 4 * (N : ℝ) ^ 3 := by
        exact_mod_cast deg_two_three_zero_branch_card N
      have hrpow : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ (3 + ε) := by
        rw [← Real.rpow_natCast (N : ℝ) 3]
        exact Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num; linarith)
      linarith
    have h1R := deg_two_three_nonzero_branch_card (N := N) hε
    have hN_pow_X : (N : ℝ) ^ (3 + ε) ≤ X ^ (3 + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg N) hNleX (by linarith)
    have hN_bd : (vinogradovCount 3 2 X : ℝ) ≤
        (4 + 2 * Nat.divisorRpowBoundConst (ε / 2)) * (N : ℝ) ^ (3 + ε) := by
      rw [vinogradovCount_eq_card, hsplit, Nat.cast_add]
      linarith
    have hCpos := Nat.divisorRpowBoundConst_pos (half_pos hε)
    exact hN_bd.trans (mul_le_mul_of_nonneg_left hN_pow_X (by linarith))

private lemma vinogradovCount_add_three_deg_two_le (r : ℕ) (X : ℝ) :
    vinogradovCount (r + 3) 2 X ≤ ⌊X⌋₊ ^ (2 * r) * vinogradovCount 3 2 X := by
  let N : ℕ := ⌊X⌋₊
  let I : Finset ℤ := Finset.Icc 1 (N : ℤ)
  let tailBox : Finset ((Fin r → ℤ) × (Fin r → ℤ)) :=
    (Fintype.piFinset fun _ : Fin r ↦ I) ×ˢ (Fintype.piFinset fun _ : Fin r ↦ I)
  let hTail : ((Fin r → ℤ) × (Fin r → ℤ)) → Fin 2 → ℤ := fun t j ↦
    ∑ i : Fin r, t.2 i ^ (j.val + 1) - ∑ i : Fin r, t.1 i ^ (j.val + 1)
  let S_sig := tailBox.sigma fun t ↦ vinogradovSolFinset 3 2 1 (N : ℤ) (hTail t)
  let splitMap : (Fin (r + 3) → ℤ) × (Fin (r + 3) → ℤ) →
      Σ _ : (Fin r → ℤ) × (Fin r → ℤ), (Fin 3 → ℤ) × (Fin 3 → ℤ) :=
    fun p ↦
      ⟨(fun i ↦ p.1 (Fin.castAdd 3 i), fun i ↦ p.2 (Fin.castAdd 3 i)),
        (fun i ↦ p.1 (Fin.natAdd r i), fun i ↦ p.2 (Fin.natAdd r i))⟩
  have hle_sig : (vinogradovSolFinset (r + 3) 2 1 (N : ℤ) 0).card ≤ S_sig.card := by
    refine Finset.card_le_card_of_injOn splitMap ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, mem_vinogradovSolFinset] at hp
      rw [Finset.mem_coe, Finset.mem_sigma]
      refine ⟨?_, ?_⟩
      · simp only [tailBox, Finset.mem_product, Fintype.mem_piFinset]
        exact ⟨fun i ↦ hp.1 _, fun i ↦ hp.2.1 _⟩
      · rw [mem_vinogradovSolFinset]
        refine ⟨fun i ↦ hp.1 _, fun i ↦ hp.2.1 _, fun j ↦ ?_⟩
        have hj := hp.2.2 j
        simp only [Pi.zero_apply, add_zero, Fin.sum_univ_add] at hj
        dsimp [splitMap, hTail]
        linarith
    · intro p _ q _ hpq
      have hfst : (splitMap p).1 = (splitMap q).1 := congr_arg Sigma.fst hpq
      have hsnd : (splitMap p).2 = (splitMap q).2 := by
        have hSigma : HEq (splitMap p).2 (splitMap q).2 := (Sigma.ext_iff.mp hpq).2
        exact eq_of_heq hSigma
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
        · exact congr_fun (congr_arg Prod.fst hfst) a
        · exact congr_fun (congr_arg Prod.fst hsnd) b
      · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
        · exact congr_fun (congr_arg Prod.snd hfst) a
        · exact congr_fun (congr_arg Prod.snd hsnd) b
  have htail_card : tailBox.card = N ^ (2 * r) := by
    simp only [tailBox, Finset.card_product, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, I, card_Icc_one_nat, ← pow_add, two_mul]
  rw [vinogradovCount_eq_card, vinogradovCount_eq_card]
  calc (vinogradovSolFinset (r + 3) 2 1 (N : ℤ) 0).card
      ≤ S_sig.card := hle_sig
    _ = ∑ t ∈ tailBox, (vinogradovSolFinset 3 2 1 (N : ℤ) (hTail t)).card :=
        Finset.card_sigma _ _
    _ ≤ ∑ _t ∈ tailBox, (vinogradovSolFinset 3 2 1 (N : ℤ) 0).card :=
        Finset.sum_le_sum fun t _ ↦ card_vinogradovSolFinset_le_zero 3 2 1 (N : ℤ) (hTail t)
    _ = N ^ (2 * r) * (vinogradovSolFinset 3 2 1 (N : ℤ) 0).card := by
        rw [Finset.sum_const, htail_card, smul_eq_mul]

/-- **Nontrivial base case 2 (`k = 2, 3 ≤ s`, under standard Lean axioms)**: for every `s ≥ 3` and
`ε > 0`, there exists `C > 0` such that
`(vinogradovCount s 2 X : ℝ) ≤ C * X ^ ((2 * s : ℝ) - 3 + ε)` for all `X ≥ 1`. -/
theorem vinogradovCount_deg_two_le {s : ℕ} (hs : 3 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ X : ℝ, 1 ≤ X → (vinogradovCount s 2 X : ℝ) ≤ C * X ^ ((2 * s : ℝ) - 3 + ε) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, r + 3 = s := ⟨s - 3, Nat.sub_add_cancel hs⟩
  obtain ⟨C, hCpos, hC⟩ := vinogradovCount_three_two_le hε
  refine ⟨C, hCpos, fun X hX ↦ ?_⟩
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hNleX : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hred : (vinogradovCount (r + 3) 2 X : ℝ) ≤
      (⌊X⌋₊ : ℝ) ^ (2 * r) * (vinogradovCount 3 2 X : ℝ) := by
    exact_mod_cast vinogradovCount_add_three_deg_two_le r X
  have hpowX : (⌊X⌋₊ : ℝ) ^ (2 * r) ≤ X ^ (2 * r) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hNleX (2 * r)
  have hmul : (⌊X⌋₊ : ℝ) ^ (2 * r) * (vinogradovCount 3 2 X : ℝ) ≤
      X ^ (2 * r) * (C * X ^ (3 + ε)) :=
    mul_le_mul hpowX (hC X hX) (Nat.cast_nonneg _) (pow_nonneg hX_pos.le _)
  have hexp : X ^ (2 * r) * (C * X ^ (3 + ε)) =
      C * X ^ ((2 * (r + 3 : ℕ) : ℝ) - 3 + ε) := by
    rw [← Real.rpow_natCast X (2 * r), mul_left_comm, ← Real.rpow_add hX_pos]
    congr 2
    push_cast
    ring
  exact hred.trans (hmul.trans_eq hexp)

end CircleMethod
