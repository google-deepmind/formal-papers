module

public import PaperLib.Probability.ArakInequality.Concentration
public import PaperLib.Probability.ArakInequality.Progressions

import PaperLib.Combinatorics.Additive.GeneralizedProgression.Freiman
import PaperLib.Probability.AntiConcentration.LeastCommonDenom
import PaperLib.Probability.ArakInequality.FourierLevelSet
import PaperLib.Probability.ArakInequality.GapGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Optimal Inverse Littlewood–Offord Theory in Euclidean Space

This module proves the continuous optimal inverse Littlewood–Offord theorem of Nguyen and Vu
(`nguyen_vu_optimal_inverse_littlewood_offord`) on Euclidean spaces `EuclideanSpace ℝ (Fin d)`
together with its coordinatewise $\ell^\infty$-neighborhood corollary
(`nguyen_vu_optimal_inverse_closedNhbdInf`), alongside base-case and hypothesis-sharpness
results, all unconditionally under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.mem_closedNhbdInf_of_norm_sub_le`,
  `ProbabilityTheory.ncard_norm_sub_le_ncard_closedNhbdInf`: comparison between Euclidean
  $\tau$-neighborhoods and coordinatewise $\ell^\infty$ closed $\tau$-neighborhoods
  `closedNhbdInf`.
* `ProbabilityTheory.exists_proper_symmGAP_const_weight`: base case under standard Lean axioms
  constructing a proper symmetric GAP of rank at most $1$ and size at most $3$ whose image
  contains every term of a constant weight family.
* `ProbabilityTheory.weightedSumLaw_dirac_zero`,
  `ProbabilityTheory.concFunc_weightedSumLaw_dirac_zero`,
  `ProbabilityTheory.symmLaw_dirac_zero`: degenerate Dirac concentration identities under
  standard Lean axioms.
* `ProbabilityTheory.sepWeights`, `ProbabilityTheory.sepWeights_def`,
  `ProbabilityTheory.sepWeights_apply`, `ProbabilityTheory.ncard_sepWeights_norm_sub_le`,
  `ProbabilityTheory.sharpness_nguyen_vu_degenerate_dirac`,
  `ProbabilityTheory.not_nguyen_vu_without_nondegeneracy`: separated Euclidean weights and
  sharpness counterexamples under standard Lean axioms demonstrating that the symmetrized
  non-degeneracy hypothesis in the inverse Littlewood–Offord theorem cannot be omitted.
* `ProbabilityTheory.nguyen_vu_optimal_inverse_littlewood_offord`: continuous optimal inverse
  Littlewood–Offord theorem of Nguyen and Vu (*Adv. Math.* 226(6) (2011), 5298–5319), proved
  unconditionally under standard Lean axioms via `FourierLevelSet` and `GapGeometry`.
* `ProbabilityTheory.nguyen_vu_optimal_inverse_closedNhbdInf`: simultaneous Euclidean and
  coordinatewise $\ell^\infty$ (`closedNhbdInf`) approximation corollary.

## References

* Friedrich Götze, Andrei Yu. Zaitsev, *Improved applications of Arak's inequalities to the
  Littlewood--Offord problem*, arXiv:2304.02268 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Euclidean versus Coordinatewise Closed Neighborhoods -/

/-- Any vector within Euclidean distance `τ` of an element of `K` belongs to the coordinatewise
closed `τ`-neighborhood `closedNhbdInf K τ`. -/
theorem mem_closedNhbdInf_of_norm_sub_le {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {τ : ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ K) (hxy : ‖x - y‖ ≤ τ) :
    x ∈ closedNhbdInf K τ := by
  rw [mem_closedNhbdInf_iff]
  refine ⟨y, hy, fun j ↦ ?_⟩
  have hj : ‖(x - y) j‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) j
  simpa [Real.norm_eq_abs] using hj.trans hxy

/-- The number of indices `k : Fin n` at Euclidean distance at most `τ` from `K` is bounded
above by the number of indices lying in `closedNhbdInf K τ`. -/
theorem ncard_norm_sub_le_ncard_closedNhbdInf {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    {k : Fin n | ∃ y ∈ K, ‖a k - y‖ ≤ τ}.ncard ≤
      {k : Fin n | a k ∈ closedNhbdInf K τ}.ncard := by
  refine Set.ncard_le_ncard (fun k hk ↦ ?_) (Set.toFinite _)
  rcases hk with ⟨y, hy, hxy⟩
  exact mem_closedNhbdInf_of_norm_sub_le hy hxy

/-! ### 2. Base Case Under Standard Lean Axioms: Constant Weight Sequences -/

private lemma isProper_unitCube_fin_one {E : Type*} [AddCommGroup E] [Module ℝ E] {v : E}
    (hv : v ≠ 0) : (SymmGAP.unitCube (fun _ : Fin 1 ↦ v)).IsProper := by
  rw [SymmGAP.isProper_def]
  intro m₁ _ m₂ _ heq
  have hgen : (SymmGAP.unitCube (fun _ : Fin 1 ↦ v)).gen 0 = v := rfl
  simp only [SymmGAP.eval_apply, Fin.sum_univ_one, hgen] at heq
  have hsmul : (m₁ 0 : ℝ) • v = (m₂ 0 : ℝ) • v := by
    simpa [Int.cast_smul_eq_zsmul ℝ] using heq
  have hcast : (m₁ 0 : ℝ) = (m₂ 0 : ℝ) := smul_left_injective ℝ hv hsmul
  have hm0 : m₁ 0 = m₂ 0 := Int.cast_injective hcast
  ext j
  rw [Fin.eq_zero j, hm0]

/-- For any dimension `d`, length `n`, and constant weight vector `v`, there exists a proper
symmetric GAP `P` of rank at most `1` and size at most `3` whose image contains every term of the
constant family `fun _ : Fin n ↦ v`, and hence covers all `n` elements within radius `τ` for
every `τ ≥ 0`. -/
theorem exists_proper_symmGAP_const_weight (d n : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    ∃ (r : ℕ) (P : SymmGAP (EuclideanSpace ℝ (Fin d)) r),
      r ≤ 1 ∧
      P.IsProper ∧
      P.size ≤ 3 ∧
      (∀ k : Fin n, (fun _ : Fin n ↦ v) k ∈ P.image) ∧
      ∀ {τ : ℝ}, 0 ≤ τ →
        ({k : Fin n | ∃ y ∈ P.image, ‖(fun _ : Fin n ↦ v) k - y‖ ≤ τ}.ncard : ℝ) = n := by
  by_cases hv : v = 0
  · subst hv
    refine ⟨0, SymmGAP.zero (EuclideanSpace ℝ (Fin d)), Nat.zero_le 1, SymmGAP.isProper_zero, ?_,
      fun _ ↦ SymmGAP.zero_mem_image _, fun {τ} hτ ↦ ?_⟩
    · rw [SymmGAP.size_zero]
      omega
    · have huniv : {k : Fin n | ∃ y ∈ (SymmGAP.zero (EuclideanSpace ℝ (Fin d))).image,
          ‖(0 : EuclideanSpace ℝ (Fin d)) - y‖ ≤ τ} = Set.univ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact ⟨0, SymmGAP.zero_mem_image _, by simpa using hτ⟩
      rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · refine ⟨1, SymmGAP.unitCube (fun _ : Fin 1 ↦ v), le_rfl, isProper_unitCube_fin_one hv, ?_,
      ?_, fun {τ} hτ ↦ ?_⟩
    · simpa using SymmGAP.size_unitCube_le (fun _ : Fin 1 ↦ v)
    · intro _
      rw [SymmGAP.mem_image_unitCube_iff]
      refine ⟨fun _ ↦ 1, fun _ ↦ by simp, ?_⟩
      simp
    · have hv_mem : v ∈ (SymmGAP.unitCube (fun _ : Fin 1 ↦ v)).image := by
        rw [SymmGAP.mem_image_unitCube_iff]
        exact ⟨fun _ ↦ 1, fun _ ↦ by simp, by simp⟩
      have huniv : {k : Fin n | ∃ y ∈ (SymmGAP.unitCube (fun _ : Fin 1 ↦ v)).image,
          ‖v - y‖ ≤ τ} = Set.univ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact ⟨v, hv_mem, by simpa using hτ⟩
      rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### 3. Sharpness Counterexamples Under Standard Lean Axioms -/

private lemma pi_dirac_zero (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ Measure.dirac (0 : ℝ)) =
      Measure.dirac (fun _ : Fin n ↦ (0 : ℝ)) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  classical
  by_cases h0 : ∀ i : Fin n, (0 : ℝ) ∈ s i
  · have hmem : (fun _ : Fin n ↦ (0 : ℝ)) ∈ Set.univ.pi s := fun i _ ↦ h0 i
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_of_mem hmem, Pi.one_apply]
    symm
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem (h0 i), Pi.one_apply]
  · push Not at h0
    rcases h0 with ⟨i₀, hi₀⟩
    have hnotmem : (fun _ : Fin n ↦ (0 : ℝ)) ∉ Set.univ.pi s := fun hm ↦ hi₀ (hm i₀ trivial)
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_of_notMem hnotmem]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [Measure.dirac_apply' _ (hs i₀), Set.indicator_of_notMem hi₀]

/-- Under the degenerate step law `Measure.dirac (0 : ℝ)`, every weighted sum has distribution
`Measure.dirac 0`. -/
theorem weightedSumLaw_dirac_zero {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) :
    weightedSumLaw (Measure.dirac (0 : ℝ)) a = Measure.dirac 0 := by
  rw [weightedSumLaw_def, pi_dirac_zero]
  have hmeas : Measurable (fun x : Fin n → ℝ ↦ ∑ k : Fin n, x k • a k) := by
    fun_prop
  rw [Measure.map_dirac' hmeas]
  simp

/-- Under `Measure.dirac (0 : ℝ)`, the concentration function of any weighted sum equals `1`
at every nonnegative scale `τ ≥ 0`. -/
theorem concFunc_weightedSumLaw_dirac_zero {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    concFunc (weightedSumLaw (Measure.dirac (0 : ℝ)) a) τ = 1 := by
  rw [weightedSumLaw_dirac_zero, concFunc_dirac 0 hτ]

/-- The symmetrization of `Measure.dirac (0 : ℝ)` is `Measure.dirac (0 : ℝ)`. -/
theorem symmLaw_dirac_zero : symmLaw (Measure.dirac (0 : ℝ)) = Measure.dirac 0 := by
  rw [symmLaw_def, Measure.map_dirac' measurable_neg, neg_zero, Measure.dirac_conv_dirac, add_zero]

/-- Separated Euclidean weight sequence placing the `k`-th vector along the first basis coordinate
with spacing `3 * τ`. -/
def sepWeights {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (τ : ℝ) (k : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  ((3 * (k : ℝ)) * τ) • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)

theorem sepWeights_def {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (τ : ℝ) :
    sepWeights hd n τ =
      fun k : Fin n ↦ ((3 * (k : ℝ)) * τ) • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) := by
  unfold sepWeights; rfl

@[simp, grind =]
theorem sepWeights_apply {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (τ : ℝ) (k : Fin n) :
    sepWeights hd n τ k =
      ((3 * (k : ℝ)) * τ) • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) := by
  unfold sepWeights; rfl

private lemma three_mul_le_norm_sepWeights_sub {d : ℕ} (hd : 1 ≤ d) {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) :
    3 * τ ≤ ‖sepWeights hd n τ k₁ - sepWeights hd n τ k₂‖ := by
  have hsub : sepWeights hd n τ k₁ - sepWeights hd n τ k₂ =
      (3 * ((k₁ : ℝ) - (k₂ : ℝ)) * τ) • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) := by
    rw [sepWeights_apply, sepWeights_apply, ← sub_smul]
    congr 1
    ring
  have hnorm1 : ‖(EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
    rw [← EuclideanSpace.basisFun_apply]
    exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 ⟨0, hd⟩
  rw [hsub, norm_smul, hnorm1, Real.norm_eq_abs, mul_one, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hτ]
  have hdiff : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
    have hval : (k₁ : ℕ) ≠ (k₂ : ℕ) := Fin.val_ne_of_ne hne
    rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
    · have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hle : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_of_nonneg (by linarith)]
      linarith
  nlinarith

private lemma eq_of_norm_sepWeights_sub_le {d : ℕ} (hd : 1 ≤ d) {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {k₁ k₂ : Fin n} {y : EuclideanSpace ℝ (Fin d)}
    (hk₁ : ‖sepWeights hd n τ k₁ - y‖ ≤ τ) (hk₂ : ‖sepWeights hd n τ k₂ - y‖ ≤ τ) :
    k₁ = k₂ := by
  by_contra hne
  have hsep := three_mul_le_norm_sepWeights_sub hd hτ hne
  have htri : ‖sepWeights hd n τ k₁ - sepWeights hd n τ k₂‖ ≤
      ‖sepWeights hd n τ k₁ - y‖ + ‖sepWeights hd n τ k₂ - y‖ := by
    calc
      ‖sepWeights hd n τ k₁ - sepWeights hd n τ k₂‖
        = ‖(sepWeights hd n τ k₁ - y) - (sepWeights hd n τ k₂ - y)‖ := by abel_nf
      _ ≤ ‖sepWeights hd n τ k₁ - y‖ + ‖sepWeights hd n τ k₂ - y‖ := norm_sub_le _ _
  linarith

/-- Because distinct points of `sepWeights hd n τ` are separated by at least `3 * τ > 2 * τ`,
every point of a finite set `K` lies within distance `τ` of at most one element of
`sepWeights hd n τ`. -/
theorem ncard_sepWeights_norm_sub_le {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K.Finite) :
    {k : Fin n | ∃ y ∈ K, ‖sepWeights hd n τ k - y‖ ≤ τ}.ncard ≤ K.ncard := by
  classical
  let S : Set (Fin n) := {k : Fin n | ∃ y ∈ K, ‖sepWeights hd n τ k - y‖ ≤ τ}
  let f : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ if hk : k ∈ S then hk.choose else 0
  refine Set.ncard_le_ncard_of_injOn f (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_) hK
  · dsimp only [f]
    rw [dite_eq_left_of_eq_true (eq_true hk)]
    exact hk.choose_spec.1
  · dsimp only [f] at heq
    rw [dite_eq_left_of_eq_true (eq_true hk₁), dite_eq_left_of_eq_true (eq_true hk₂)] at heq
    have h₁ : ‖sepWeights hd n τ k₁ - hk₁.choose‖ ≤ τ := hk₁.choose_spec.2
    have h₂ : ‖sepWeights hd n τ k₂ - hk₁.choose‖ ≤ τ := by
      rw [heq]; exact hk₂.choose_spec.2
    exact eq_of_norm_sepWeights_sub_le hd hτ h₁ h₂

/-- Sharpness of the symmetrized non-degeneracy hypothesis under `Measure.dirac (0 : ℝ)`:
although `concFunc (weightedSumLaw (Measure.dirac 0) a) τ = 1 ≥ n ^ (-A)` holds for every weight
sequence `a` and every `A, τ > 0`, the separated sequence `sepWeights hd n τ` meets the closed
`τ`-neighborhood of any finite set `K` in at most `K.ncard` indices, so for `n' = n / 2` and
`n > 2 * B` no symmetric GAP of size at most `B` covers `n - n'` weights. -/
theorem sharpness_nguyen_vu_degenerate_dirac {d : ℕ} (hd : 1 ≤ d) :
    (∀ {n : ℕ}, 1 ≤ n → ∀ (a : Fin n → EuclideanSpace ℝ (Fin d)) {τ : ℝ}, 0 < τ →
      weightedSumLaw (Measure.dirac (0 : ℝ)) a = Measure.dirac 0 ∧
      concFunc (weightedSumLaw (Measure.dirac (0 : ℝ)) a) τ = 1 ∧
      ∀ {A : ℝ}, 0 < A →
        (n : ℝ) ^ (-A) ≤ concFunc (weightedSumLaw (Measure.dirac (0 : ℝ)) a) τ) ∧
    (∀ (n : ℕ) {τ : ℝ}, 0 < τ →
      ∀ {K : Set (EuclideanSpace ℝ (Fin d))}, K.Finite →
        {k : Fin n | ∃ y ∈ K, ‖sepWeights hd n τ k - y‖ ≤ τ}.ncard ≤ K.ncard) ∧
    (∀ {n : ℕ} {B : ℝ}, 2 * B < (n : ℝ) → ∀ {τ : ℝ}, 0 < τ →
      ¬ ∃ (r : ℕ) (P : SymmGAP (EuclideanSpace ℝ (Fin d)) r),
        (P.size : ℝ) ≤ B ∧
        (n : ℝ) - (n : ℝ) / 2 ≤
          ({k : Fin n | ∃ y ∈ P.image, ‖sepWeights hd n τ k - y‖ ≤ τ}.ncard : ℝ)) := by
  refine ⟨fun {n} hn a {τ} hτ ↦ ⟨weightedSumLaw_dirac_zero a,
    concFunc_weightedSumLaw_dirac_zero a hτ.le, fun {A} hA ↦ ?_⟩,
    fun n {τ} hτ {K} hK ↦ ncard_sepWeights_norm_sub_le hd n hτ hK,
    fun {n} {B} hB {τ} hτ ↦ ?_⟩
  · rw [concFunc_weightedSumLaw_dirac_zero a hτ.le]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  · rintro ⟨r, P, hsize, hcov⟩
    have hcard : ({k : Fin n | ∃ y ∈ P.image, ‖sepWeights hd n τ k - y‖ ≤ τ}.ncard : ℝ) ≤
        (P.size : ℝ) := by
      rw [P.size_def]
      exact_mod_cast ncard_sepWeights_norm_sub_le hd n hτ P.finite_image
    linarith

/-- Dropping the symmetrized non-degeneracy hypothesis `C₃ ≤ (symmLaw μ).real {C₁ < |x| < C₂}`
falsifies the conclusion of the optimal inverse Littlewood–Offord theorem for every choice of
parameters `d ≥ 1`, `0 < ε < 1`, `A > 0`, rank bound `R`, and constant `C > 0`. -/
theorem not_nguyen_vu_without_nondegeneracy {d : ℕ} (hd : 1 ≤ d) {ε A : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hA : 0 < A) (R : ℕ) {C : ℝ} (hC : 0 < C) :
    ¬ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      ∀ {n : ℕ}, 1 ≤ n → ∀ (a : Fin n → EuclideanSpace ℝ (Fin d)) {τ : ℝ}, 0 < τ →
        (n : ℝ) ^ (-A) ≤ concFunc (weightedSumLaw μ a) τ →
        ∀ {n' : ℝ}, (n : ℝ) ^ ε ≤ n' → n' ≤ (n : ℝ) →
          ∃ (r : ℕ) (P : SymmGAP (EuclideanSpace ℝ (Fin d)) r),
            r ≤ R ∧
            P.IsProper ∧
            (n : ℝ) - n' ≤
              ({k : Fin n | ∃ y ∈ P.image, ‖a k - y‖ ≤ τ}.ncard : ℝ) ∧
            (P.size : ℝ) ≤
              max (C * (concFunc (weightedSumLaw μ a) τ)⁻¹ * n' ^ (-(1 / 2 : ℝ))) 1 := by
  intro hall
  let B : ℝ := max C 1
  let n : ℕ := max (Nat.ceil ((2 : ℝ) ^ ((1 - ε)⁻¹))) (Nat.floor (2 * B) + 1) + 2
  have hn1 : 1 ≤ n := by omega
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
    have : 2 ≤ n := by omega
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnB : 2 * B < (n : ℝ) := by
    have hfl : 2 * B < (Nat.floor (2 * B) : ℝ) + 1 := Nat.lt_floor_add_one (2 * B)
    have hle : (Nat.floor (2 * B) : ℝ) + 1 ≤ (n : ℝ) := by
      have : Nat.floor (2 * B) + 1 ≤ n := le_trans (le_max_right _ _) (Nat.le_add_right _ 2)
      exact_mod_cast this
    linarith
  have hn_eps : (n : ℝ) ^ ε ≤ (n : ℝ) / 2 := by
    have h1e : 0 < 1 - ε := by linarith
    have hceil : (2 : ℝ) ^ ((1 - ε)⁻¹) ≤ (n : ℝ) := by
      have h1 : (2 : ℝ) ^ ((1 - ε)⁻¹) ≤ (Nat.ceil ((2 : ℝ) ^ ((1 - ε)⁻¹)) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil ((2 : ℝ) ^ ((1 - ε)⁻¹)) : ℝ) ≤ (n : ℝ) := by
        have : Nat.ceil ((2 : ℝ) ^ ((1 - ε)⁻¹)) ≤ n :=
          le_trans (le_max_left _ _) (Nat.le_add_right _ 2)
        exact_mod_cast this
      linarith
    have hpow2 : (2 : ℝ) ≤ (n : ℝ) ^ (1 - ε) := by
      have h2eq : ((2 : ℝ) ^ ((1 - ε)⁻¹)) ^ (1 - ε) = (2 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), inv_mul_cancel₀ h1e.ne',
          Real.rpow_one]
      calc
        (2 : ℝ) = ((2 : ℝ) ^ ((1 - ε)⁻¹)) ^ (1 - ε) := h2eq.symm
        _ ≤ (n : ℝ) ^ (1 - ε) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hceil h1e.le
    have hmul : 2 * (n : ℝ) ^ ε ≤ (n : ℝ) := by
      calc
        2 * (n : ℝ) ^ ε ≤ (n : ℝ) ^ (1 - ε) * (n : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_right hpow2 (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ ((1 - ε) + ε) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) := by simp
    linarith
  have hconc1 : concFunc (weightedSumLaw (Measure.dirac (0 : ℝ)) (sepWeights hd n 1)) 1 = 1 :=
    concFunc_weightedSumLaw_dirac_zero _ zero_le_one
  have hconc_lb : (n : ℝ) ^ (-A) ≤
      concFunc (weightedSumLaw (Measure.dirac (0 : ℝ)) (sepWeights hd n 1)) 1 := by
    rw [hconc1]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  obtain ⟨r, P, _, _, hcov, hsize⟩ :=
    hall (Measure.dirac (0 : ℝ)) hn1 (sepWeights hd n 1) zero_lt_one hconc_lb
      hn_eps (by linarith)
  have hsizeB : (P.size : ℝ) ≤ B := by
    rw [hconc1, inv_one, mul_one] at hsize
    have hrpow : ((n : ℝ) / 2) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hCB : C * ((n : ℝ) / 2) ^ (-(1 / 2 : ℝ)) ≤ C := by
      simpa using mul_le_mul_of_nonneg_left hrpow hC.le
    exact hsize.trans (max_le (hCB.trans (le_max_left C 1)) (le_max_right C 1))
  exact (sharpness_nguyen_vu_degenerate_dirac hd).2.2 hnB zero_lt_one ⟨r, P, hsizeB, hcov⟩

/-! ### 4. Nguyen–Vu Optimal Inverse Littlewood–Offord Theorem and Corollary -/

private lemma weightedSumLaw_smul {d n : ℕ} (μ : Measure ℝ) (c : ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) :
    weightedSumLaw μ (fun k ↦ c • a k) = (weightedSumLaw μ a).map (c • ·) := by
  rw [weightedSumLaw_def, weightedSumLaw_def]
  have h1 : Measurable (fun x : Fin n → ℝ ↦ ∑ k : Fin n, x k • a k) := by fun_prop
  have h2 : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ c • v) := by fun_prop
  rw [Measure.map_map h2 h1]
  congr 1
  ext x
  simp only [Function.comp_apply, Finset.smul_sum, smul_comm c]

private lemma concFunc_weightedSumLaw_inv_smul {d n : ℕ} (μ : Measure ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) {τ : ℝ} (hτ : 0 < τ) :
    concFunc (weightedSumLaw μ (fun k ↦ τ⁻¹ • a k)) 1 =
      concFunc (weightedSumLaw μ a) τ := by
  rw [weightedSumLaw_smul, concFunc_map_smul _ (inv_ne_zero hτ.ne'), abs_inv, abs_of_pos hτ,
    div_inv_eq_mul, one_mul]

private def scaleSymmGAP {d r : ℕ} (τ : ℝ) (P : SymmGAP (EuclideanSpace ℝ (Fin d)) r) :
    SymmGAP (EuclideanSpace ℝ (Fin d)) r where
  dims := P.dims
  dims_pos := P.dims_pos
  gen := fun j ↦ τ • P.gen j

private lemma scaleSymmGAP_eval {d r : ℕ} (τ : ℝ) (P : SymmGAP (EuclideanSpace ℝ (Fin d)) r)
    (m : Fin r → ℤ) :
    (scaleSymmGAP τ P).eval m = τ • P.eval m := by
  simp only [scaleSymmGAP, SymmGAP.eval_apply, Finset.smul_sum, smul_comm τ]

private lemma scaleSymmGAP_image {d r : ℕ} (τ : ℝ) (P : SymmGAP (EuclideanSpace ℝ (Fin d)) r) :
    (scaleSymmGAP τ P).image = (τ • ·) '' P.image := by
  ext x
  simp only [SymmGAP.image_def, Set.mem_image, scaleSymmGAP_eval]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨P.eval m, ⟨m, hm, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨m, hm, rfl⟩

private lemma scaleSymmGAP_isProper {d r : ℕ} {τ : ℝ} (hτ : τ ≠ 0)
    {P : SymmGAP (EuclideanSpace ℝ (Fin d)) r} (hP : P.IsProper) :
    (scaleSymmGAP τ P).IsProper := by
  rw [SymmGAP.isProper_def] at hP ⊢
  intro m₁ hm₁ m₂ hm₂ heq
  rw [scaleSymmGAP_eval, scaleSymmGAP_eval] at heq
  exact hP hm₁ hm₂ (smul_right_injective (EuclideanSpace ℝ (Fin d)) hτ heq)

private lemma scaleSymmGAP_size {d r : ℕ} {τ : ℝ} (hτ : τ ≠ 0)
    (P : SymmGAP (EuclideanSpace ℝ (Fin d)) r) :
    (scaleSymmGAP τ P).size = P.size := by
  rw [SymmGAP.size_def, SymmGAP.size_def, scaleSymmGAP_image]
  exact Set.ncard_image_of_injective _ (smul_right_injective _ hτ)

private lemma mem_iterSum_iff_exists_sum {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X : Finset G) :
    ∀ (k : ℕ) (y : G),
      y ∈ Finset.iterSum k X ↔ ∃ x : Fin k → G, (∀ i, x i ∈ X) ∧ ∑ i, x i = y := by
  intro k
  induction k with
  | zero =>
    intro y
    rw [Finset.iterSum_zero, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩
    · rintro ⟨_, _, hy⟩; simpa using hy.symm
  | succ k ih =>
    intro y
    rw [Finset.iterSum_succ, Finset.mem_add]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (ih u).mp hu
      refine ⟨Fin.snoc x v,
        fun i ↦ Fin.lastCases (by simpa using hv) (fun j ↦ by simpa using hx j) i,
        ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨∑ i : Fin k, x i.castSucc, (ih _).mpr ⟨fun i ↦ x i.castSucc, fun i ↦ hx _, rfl⟩,
        x (Fin.last k), hx _, ?_⟩
      rw [Fin.sum_univ_castSucc]

private lemma exists_large_n_threshold {c₀ B_vol A ε C_M : ℝ}
    (hc₀ : 0 < c₀) (hB : 0 < B_vol) (hA : 0 < A) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      let M_cap : ℝ := (1 / c₀) * max 0 (Real.log (B_vol * (n : ℝ) ^ A)) + 2
      0 < M_cap ∧
      (16 : ℝ) ≤ (1 / 40 : ℝ) * Real.sqrt ((n : ℝ) ^ ε / M_cap) ∧
      (n : ℝ) ^ (ε / 3) ≤ (1 / 80 : ℝ) * Real.sqrt ((n : ℝ) ^ ε / M_cap) ∧
      C_M ≤ (n : ℝ) ^ (ε / 3) := by
  let M_cap_fn : ℝ → ℝ := fun x ↦ (1 / c₀) * max 0 (Real.log (B_vol * x ^ A)) + 2
  have hlog_zero :
      Tendsto (fun x : ℝ ↦ Real.log x / x ^ (ε / 3)) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num : (1 : ℝ) ≠ 0) |> fun _ ↦
      by
        have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < ε / 3 by positivity)
        exact h1.tendsto_div_nhds_zero
  have hMcap_div :
      Tendsto (fun x : ℝ ↦ M_cap_fn x / x ^ (ε / 3)) atTop (𝓝 0) := by
    have hconst_zero : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x ^ (ε / 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by positivity))
    have hbound : ∀ᶠ x : ℝ in atTop,
        0 ≤ M_cap_fn x / x ^ (ε / 3) ∧
        M_cap_fn x / x ^ (ε / 3) ≤
          ((1 / c₀) * |Real.log B_vol| + 2) * (1 / x ^ (ε / 3)) +
            ((1 / c₀) * A) * (Real.log x / x ^ (ε / 3)) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx1
      have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
      have hxp_pos : 0 < x ^ (ε / 3) := Real.rpow_pos_of_pos hxpos _
      have hlog_eq : Real.log (B_vol * x ^ A) = Real.log B_vol + A * Real.log x := by
        rw [Real.log_mul hB.ne' (Real.rpow_pos_of_pos hxpos A).ne', Real.log_rpow hxpos]
      have hmax_le : max 0 (Real.log (B_vol * x ^ A)) ≤ |Real.log B_vol| + A * Real.log x := by
        rw [hlog_eq]
        exact max_le (by positivity) (by linarith [le_abs_self (Real.log B_vol)])
      have hM_nn : 0 ≤ M_cap_fn x := by
        dsimp only [M_cap_fn]; positivity
      refine ⟨div_nonneg hM_nn hxp_pos.le, ?_⟩
      have hnum : M_cap_fn x ≤ ((1 / c₀) * |Real.log B_vol| + 2) + ((1 / c₀) * A) * Real.log x := by
        dsimp only [M_cap_fn]
        have hmul := mul_le_mul_of_nonneg_left hmax_le (by positivity : 0 ≤ 1 / c₀)
        linarith
      calc M_cap_fn x / x ^ (ε / 3)
          ≤ (((1 / c₀) * |Real.log B_vol| + 2) + ((1 / c₀) * A) * Real.log x) / x ^ (ε / 3) :=
            div_le_div_of_nonneg_right hnum hxp_pos.le
        _ = ((1 / c₀) * |Real.log B_vol| + 2) * (1 / x ^ (ε / 3)) +
              ((1 / c₀) * A) * (Real.log x / x ^ (ε / 3)) := by ring
    have hrhs : Tendsto (fun x : ℝ ↦
        ((1 / c₀) * |Real.log B_vol| + 2) * (1 / x ^ (ε / 3)) +
          ((1 / c₀) * A) * (Real.log x / x ^ (ε / 3))) atTop (𝓝 0) := by
      simpa using (hconst_zero.const_mul ((1 / c₀) * |Real.log B_vol| + 2)).add
        (hlog_zero.const_mul ((1 / c₀) * A))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  have hev_small : ∀ᶠ x : ℝ in atTop, M_cap_fn x / x ^ (ε / 3) ≤ 1 / 6400 :=
    hMcap_div.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6400))
  have hev_pow : ∀ᶠ x : ℝ in atTop, max 16 C_M ≤ x ^ (ε / 3) :=
    (tendsto_rpow_atTop (show (0 : ℝ) < ε / 3 by positivity)).eventually_ge_atTop (max 16 C_M)
  have hev_nat : ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ M_cap_fn (n : ℝ) / (n : ℝ) ^ (ε / 3) ≤ 1 / 6400 ∧
      max 16 C_M ≤ (n : ℝ) ^ (ε / 3) := by
    have h1 := tendsto_natCast_atTop_atTop.eventually hev_small
    have h2 := tendsto_natCast_atTop_atTop.eventually hev_pow
    filter_upwards [Filter.eventually_ge_atTop 2, h1, h2] with n hn2 hs hp
    exact ⟨hn2, hs, hp⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_nat
  refine ⟨max N₀ 2, le_max_right _ _, fun n hn ↦ ?_⟩
  obtain ⟨hn2, hdiv, hpow⟩ := hN₀ n ((le_max_left N₀ 2).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : 0 < M_cap_fn (n : ℝ) := by dsimp only [M_cap_fn]; positivity
  have h16_le : (16 : ℝ) ≤ (n : ℝ) ^ (ε / 3) := (le_max_left 16 C_M).trans hpow
  have hCM_le : C_M ≤ (n : ℝ) ^ (ε / 3) := (le_max_right 16 C_M).trans hpow
  have h6400 : 6400 * M_cap_fn (n : ℝ) ≤ (n : ℝ) ^ (ε / 3) := by
    have hxp : 0 < (n : ℝ) ^ (ε / 3) := Real.rpow_pos_of_pos hn_pos _
    have hmul := (div_le_iff₀ hxp).mp hdiv
    linarith
  have hsq_lb : 6400 * ((n : ℝ) ^ (ε / 3)) ^ 2 ≤ (n : ℝ) ^ ε / M_cap_fn (n : ℝ) := by
    rw [le_div_iff₀ hM_pos]
    have hpow_eq : ((n : ℝ) ^ (ε / 3)) ^ 2 * (n : ℝ) ^ (ε / 3) = (n : ℝ) ^ ε := by
      rw [sq, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      congr 1; ring
    calc 6400 * ((n : ℝ) ^ (ε / 3)) ^ 2 * M_cap_fn (n : ℝ)
        = ((n : ℝ) ^ (ε / 3)) ^ 2 * (6400 * M_cap_fn (n : ℝ)) := by ring
      _ ≤ ((n : ℝ) ^ (ε / 3)) ^ 2 * (n : ℝ) ^ (ε / 3) :=
          mul_le_mul_of_nonneg_left h6400 (sq_nonneg _)
      _ = (n : ℝ) ^ ε := hpow_eq
  have hsqrt_ge : 80 * (n : ℝ) ^ (ε / 3) ≤ Real.sqrt ((n : ℝ) ^ ε / M_cap_fn (n : ℝ)) := by
    have h80_eq : 80 * (n : ℝ) ^ (ε / 3) = Real.sqrt (6400 * ((n : ℝ) ^ (ε / 3)) ^ 2) := by
      rw [Real.sqrt_mul (by norm_num), show (6400 : ℝ) = 80 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num), Real.sqrt_sq (Real.rpow_nonneg hn_pos.le _)]
    rw [h80_eq]
    exact Real.sqrt_le_sqrt hsq_lb
  refine ⟨hM_pos, ?_, ?_, hCM_le⟩
  · linarith
  · linarith

/-- **Nguyen–Vu Continuous Optimal Inverse Littlewood–Offord Theorem** (H. H. Nguyen and V. H. Vu,
*Optimal inverse Littlewood–Offord theorems*, Adv. Math. 226(6) (2011), 5298–5319): for any
dimension `d ≥ 1`, non-degeneracy parameters `C₁, C₂, C₃ > 0`, and exponents `0 < ε < 1` and
`A > 0`, there exist a rank bound `R : ℕ` and a constant `C > 0` such that whenever a probability
measure `μ` on `ℝ` satisfies `C₃ ≤ (symmLaw μ).real {x | C₁ < |x| ∧ |x| < C₂}` and a weight
tuple `a : Fin n → EuclideanSpace ℝ (Fin d)` (`n ≥ 1`) has small-ball concentration
`(n : ℝ) ^ (-A) ≤ concFunc (weightedSumLaw μ a) τ` at scale `τ > 0`, then for every
`(n : ℝ) ^ ε ≤ n' ≤ n` there exists a proper symmetric GAP `P` of rank `r ≤ R` covering at least
`n - n'` terms of `a` within Euclidean distance `τ` and having size at most
`max (C * (concFunc (weightedSumLaw μ a) τ)⁻¹ * n' ^ (-1/2)) 1`. -/
theorem nguyen_vu_optimal_inverse_littlewood_offord
    {d : ℕ} (hd : 1 ≤ d) {C₁ C₂ C₃ ε A : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hA : 0 < A) :
    ∃ (R : ℕ) (C : ℝ), 0 < C ∧
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
        C₃ ≤ (symmLaw μ).real {x : ℝ | C₁ < |x| ∧ |x| < C₂} →
        ∀ {n : ℕ}, 1 ≤ n → ∀ (a : Fin n → EuclideanSpace ℝ (Fin d))
          {τ : ℝ}, 0 < τ →
          (n : ℝ) ^ (-A) ≤ concFunc (weightedSumLaw μ a) τ →
          ∀ {n' : ℝ}, (n : ℝ) ^ ε ≤ n' → n' ≤ (n : ℝ) →
            ∃ (r : ℕ) (P : SymmGAP (EuclideanSpace ℝ (Fin d)) r),
              r ≤ R ∧
              P.IsProper ∧
              (n : ℝ) - n' ≤
                ({k : Fin n | ∃ y ∈ P.image, ‖a k - y‖ ≤ τ}.ncard : ℝ) ∧
              (P.size : ℝ) ≤
                max (C * (concFunc (weightedSumLaw μ a) τ)⁻¹ * n' ^ (-(1 / 2 : ℝ))) 1 := by
  by_cases hC₁₂ : C₁ < C₂
  · let E := EuclideanSpace ℝ (Fin d)
    have : IsAddTorsionFree E :=
      ⟨fun {m} hm {x y} _ hxy ↦ by
        ext i
        have hi : m • x i = m • y i := congrArg (fun v : E ↦ v i) hxy
        rw [nsmul_eq_mul, nsmul_eq_mul] at hi
        exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm) hi⟩
    set R₀ : ℝ := C₂ / (2 * Real.pi)
    have hR₀ : 0 < R₀ := by positivity
    set c₀ : ℝ := 4 * C₃
    have hc₀ : 0 < c₀ := by positivity
    set C_ess : ℝ := (4 * max 1 (Real.sqrt d)) ^ d * (2 * Real.pi / C₁) ^ d
    have hC_ess : 0 < C_ess := by positivity
    set volB : ℝ := MeasureTheory.volume.real (Metric.closedBall (0 : E) R₀)
    have hvolB_pos : 0 < volB :=
      ENNReal.toReal_pos
        (ne_of_gt (lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : E) hR₀)
          (measure_mono Metric.ball_subset_closedBall)))
        (isCompact_closedBall (0 : E) R₀).measure_lt_top.ne
    set c_lvl : ℝ := (1 - Real.exp (-(c₀ / 2))) * Real.exp (-(c₀ / 2)) / (2 * C_ess)
    have hc_lvl_pos : 0 < c_lvl := by
      have hlt : Real.exp (-(c₀ / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      exact div_pos (mul_pos (sub_pos.mpr hlt) (Real.exp_pos _)) (by positivity)
    set δ_fej : ℝ := min (1 / (2 * Real.sqrt d)) (1 / (2 * max 1 R₀))
    have hδ_fej_pos : 0 < δ_fej := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      exact lt_min (by positivity) (by positivity)
    set C_fej : ℝ := 2 * (Real.pi ^ 2 / (4 * δ_fej)) ^ d
    have hC_fej_pos : 0 < C_fej := by positivity
    set C_M : ℝ := C_fej / c_lvl
    have hC_M_pos : 0 < C_M := div_pos hC_fej_pos hc_lvl_pos
    set D : ℕ := Nat.ceil (3 * A / ε) + 2
    have hD1 : 1 ≤ D := by omega
    obtain ⟨R_lr, C_lr, hC_lr_pos, hlr⟩ := exists_long_range_proper_gap hd hD1
    obtain ⟨N₀, hN₀_ge2, hN₀⟩ :=
      exists_large_n_threshold (B_vol := 2 * C_ess * volB) hc₀ (by positivity) hA hε₀ (C_M := C_M)
    let C_small : ℝ :=
      (AddCommGroup.GeneralizedProgression.properCompressionBound N₀ : ℝ) *
        (3 : ℝ) ^ N₀ * Real.sqrt (N₀ : ℝ)
    let C_large : ℝ := 160 * C_lr * C_M / c₀
    refine ⟨max R_lr N₀, max C_small C_large, lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
    intro μ _ hμ n hn a τ hτ hconc_lb n' hn'_lo hn'_hi
    set q : ℝ := concFunc (weightedSumLaw μ a) τ
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_pos : 0 < q := (Real.rpow_pos_of_pos hn_pos (-A)).trans_le hconc_lb
    have hq_le1 : q ≤ 1 := concFunc_le_one (weightedSumLaw μ a) τ
    have hn'_pos : 0 < n' := (Real.rpow_pos_of_pos hn_pos ε).trans_le hn'_lo
    -- Rescale weights to unit scale `τ = 1`
    let a' : Fin n → E := fun k ↦ τ⁻¹ • a k
    have hq_eq : concFunc (weightedSumLaw μ a') 1 = q :=
      concFunc_weightedSumLaw_inv_smul μ a hτ
    by_cases hn_lt : n < N₀
    · -- Small `n < N₀`: embed unit-cube progression on `a'` into a proper centered progression
      let Q₀ : AddCommGroup.CenteredProgression E := ⟨n, a', fun _ ↦ 1⟩
      obtain ⟨Q, hQ₀_sub, _, hQ_prop, hQ_dim, _, hQ_vol⟩ :=
        AddCommGroup.CenteredProgression.exists_isProper_subset_le_dim Q₀
      let P : SymmGAP E Q.dim := scaleSymmGAP τ Q.toSymmGAP
      have hP_prop : P.IsProper :=
        scaleSymmGAP_isProper hτ.ne' (Q.toSymmGAP_isProper_iff.mpr hQ_prop)
      have hP_cov : ∀ k : Fin n, ∃ y ∈ P.image, ‖a k - y‖ ≤ τ := fun k ↦ by
        have ha'_mem : a' k ∈ Q₀.toFinset := by
          rw [AddCommGroup.CenteredProgression.mem_toFinset]
          refine ⟨Pi.single k 1, fun j ↦ ?_, ?_⟩
          · by_cases hjk : j = k
            · subst hjk; simp [Q₀]
            · simp [Q₀, Pi.single_eq_of_ne hjk]
          · simp only [AddCommGroup.CenteredProgression.eval_def, Q₀]
            rw [Finset.sum_eq_single k]
            · simp
            · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
            · intro hk; exact absurd (Finset.mem_univ k) hk
        have ha'_img : a' k ∈ Q.toSymmGAP.image := by
          rw [Q.toSymmGAP_image, ← Q.coe_toFinset]
          exact Finset.mem_coe.mpr (hQ₀_sub ha'_mem)
        refine ⟨τ • a' k, ?_, ?_⟩
        · rw [scaleSymmGAP_image]; exact ⟨a' k, ha'_img, rfl⟩
        · have heq : τ • a' k = a k := smul_inv_smul₀ hτ.ne' (a k)
          rw [heq, sub_self, norm_zero]
          exact hτ.le
      have hcov_card : (n : ℝ) - n' ≤
          ({k : Fin n | ∃ y ∈ P.image, ‖a k - y‖ ≤ τ}.ncard : ℝ) := by
        have huniv : {k : Fin n | ∃ y ∈ P.image, ‖a k - y‖ ≤ τ} = Set.univ := by
          ext k; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact hP_cov k
        rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
        linarith
      have hQ₀_vol : Q₀.volume = 3 ^ n := by
        simp [AddCommGroup.CenteredProgression.volume_def, Q₀]
      have hP_size_le : (P.size : ℝ) ≤
          (AddCommGroup.GeneralizedProgression.properCompressionBound N₀ : ℝ) * (3 : ℝ) ^ N₀ := by
        rw [scaleSymmGAP_size hτ.ne', Q.toSymmGAP_size, hQ_prop.card_toFinset_eq_volume]
        have hcomp_le : AddCommGroup.GeneralizedProgression.properCompressionBound n ≤
            AddCommGroup.GeneralizedProgression.properCompressionBound N₀ :=
          AddCommGroup.GeneralizedProgression.properCompressionBound_mono hn_lt.le
        have h3_le : 3 ^ n ≤ 3 ^ N₀ := Nat.pow_le_pow_right (by omega) hn_lt.le
        have hnat : Q.volume ≤
            AddCommGroup.GeneralizedProgression.properCompressionBound N₀ * 3 ^ N₀ := by
          calc Q.volume
              ≤ AddCommGroup.GeneralizedProgression.properCompressionBound n * Q₀.volume := hQ_vol
            _ = AddCommGroup.GeneralizedProgression.properCompressionBound n * 3 ^ n := by
                rw [hQ₀_vol]
            _ ≤ AddCommGroup.GeneralizedProgression.properCompressionBound N₀ * 3 ^ N₀ :=
                Nat.mul_le_mul hcomp_le h3_le
        exact_mod_cast hnat
      have hP_size : (P.size : ℝ) ≤
          max (max C_small C_large * q⁻¹ * n' ^ (-(1 / 2 : ℝ))) 1 := by
        have hqinv : (1 : ℝ) ≤ q⁻¹ := (one_le_inv₀ hq_pos).mpr hq_le1
        have hn'_le_N₀ : n' ≤ (N₀ : ℝ) := hn'_hi.trans (by exact_mod_cast hn_lt.le)
        have hsqrt_le : Real.sqrt n' ≤ Real.sqrt (N₀ : ℝ) := Real.sqrt_le_sqrt hn'_le_N₀
        have hrpow_ge : (Real.sqrt (N₀ : ℝ))⁻¹ ≤ n' ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg hn'_pos.le, ← Real.sqrt_eq_rpow]
          exact inv_anti₀ (Real.sqrt_pos.mpr hn'_pos) hsqrt_le
        have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsmall_le : (P.size : ℝ) ≤ C_small * q⁻¹ * n' ^ (-(1 / 2 : ℝ)) := by
          calc (P.size : ℝ)
              ≤ (AddCommGroup.GeneralizedProgression.properCompressionBound N₀ : ℝ) *
                  (3 : ℝ) ^ N₀ := hP_size_le
            _ = C_small * 1 * (Real.sqrt (N₀ : ℝ))⁻¹ := by
                dsimp only [C_small]
                field_simp [(Real.sqrt_pos.mpr hN₀_pos).ne']
            _ ≤ C_small * q⁻¹ * n' ^ (-(1 / 2 : ℝ)) := by
                have hCsm_nn : 0 ≤ C_small := by positivity
                exact mul_le_mul (mul_le_mul_of_nonneg_left hqinv hCsm_nn) hrpow_ge
                  (by positivity) (by positivity)
        have hC_mono : C_small * q⁻¹ * n' ^ (-(1 / 2 : ℝ)) ≤
            max C_small C_large * q⁻¹ * n' ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
        exact (hsmall_le.trans hC_mono).trans (le_max_left _ _)
      exact ⟨Q.dim, P, (hQ_dim.trans hn_lt.le).trans (le_max_right _ _), hP_prop, hcov_card,
        hP_size⟩
    · -- Large `n ≥ N₀`: Fourier level set + Fejér packing + continuous long-range inverse theorem
      push Not at hn_lt
      obtain ⟨hMcap_pos, h16_le, hneps_le, hCM_le⟩ := hN₀ n hn_lt
      set M_cap : ℝ := (1 / c₀) * max 0 (Real.log (2 * C_ess * volB * (n : ℝ) ^ A)) + 2
      have hFourier : q ≤ C_ess * ∫ u in Metric.closedBall (0 : E) R₀,
          Real.exp (-c₀ * ∑ k : Fin n, torusDist (inner ℝ u (a' k)) ^ 2) := by
        rw [← hq_eq]
        exact concFunc_weightedSumLaw_le_integral_torusDist hd hC₁ hC₃ μ hμ a'
      obtain ⟨m, V, hm_ge1, hm_le_ceil, hS_meas, hS_vol_lb, hV_card, hV_avg⟩ :=
        exists_levelSet_and_good_indices hR₀ hc₀ hC_ess hq_pos hn'_pos a' hFourier
      let S : Set E :=
        {u ∈ Metric.closedBall 0 R₀ | ∑ k : Fin n, torusDist (inner ℝ u (a' k)) ^ 2 ≤ (m : ℝ)}
      have hS_sub : S ⊆ Metric.closedBall (0 : E) R₀ := fun _ hu ↦ hu.1
      have hS_fin : MeasureTheory.volume S ≠ ⊤ :=
        ne_top_of_le_ne_top (isCompact_closedBall (0 : E) R₀).measure_lt_top.ne
          (measure_mono hS_sub)
      have hS_vol_pos : 0 < MeasureTheory.volume.real S :=
        lt_of_lt_of_le (by positivity) hS_vol_lb
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm_le_Mcap : (m : ℝ) ≤ M_cap := by
        have hq_div : 2 * C_ess * volB / q ≤ 2 * C_ess * volB * (n : ℝ) ^ A := by
          rw [div_le_iff₀ hq_pos]
          have h1 : (1 : ℝ) ≤ q * (n : ℝ) ^ A := by
            calc (1 : ℝ) = (n : ℝ) ^ (-A) * (n : ℝ) ^ A := by
                  rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
              _ ≤ q * (n : ℝ) ^ A :=
                  mul_le_mul_of_nonneg_right hconc_lb (Real.rpow_nonneg hn_pos.le _)
          calc 2 * C_ess * volB = 2 * C_ess * volB * 1 := (mul_one _).symm
            _ ≤ 2 * C_ess * volB * (q * (n : ℝ) ^ A) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 2 * C_ess * volB * (n : ℝ) ^ A * q := by ring
        have hlog_le :
            max 0 (Real.log (2 * C_ess * volB / q)) ≤
              max 0 (Real.log (2 * C_ess * volB * (n : ℝ) ^ A)) :=
          max_le_max_left 0 (Real.log_le_log (by positivity) hq_div)
        have hceil_lt :
            (Nat.ceil ((1 / c₀) * max 0 (Real.log (2 * C_ess * volB / q))) : ℝ) <
              (1 / c₀) * max 0 (Real.log (2 * C_ess * volB / q)) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hm_r : (m : ℝ) ≤
            (Nat.ceil ((1 / c₀) * max 0 (Real.log (2 * C_ess * volB / q))) : ℝ) + 1 := by
          exact_mod_cast hm_le_ceil
        have hmul_le := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 1 / c₀)
        dsimp only [M_cap]
        linarith
      -- Define symmetric finset `X` and step length `L`
      classical
      let X : Finset E :=
        ({0} : Finset E) ∪ V.image a' ∪ V.image (fun k ↦ -a' k)
      have h0X : (0 : E) ∈ X := by simp [X]
      have hsymmX : ∀ x ∈ X, -x ∈ X := by
        intro x hx
        simp only [X, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hx ⊢
        rcases hx with (rfl | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
        · exact Or.inl (Or.inl neg_zero)
        · exact Or.inr ⟨k, hk, rfl⟩
        · exact Or.inl (Or.inr ⟨k, hk, (neg_neg _).symm⟩)
      have hX_avg : ∀ x ∈ X,
          (MeasureTheory.volume.real S)⁻¹ * ∫ u in S, torusDist (inner ℝ u x) ^ 2 ≤
            (m : ℝ) / n' := by
        intro x hx
        simp only [X, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hx
        rcases hx with (rfl | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
        · simp only [inner_zero_right, torusDist_zero, zero_pow (by decide : 2 ≠ 0),
            integral_zero, mul_zero]
          positivity
        · exact hV_avg k hk
        · have hneg : (fun u : E ↦ torusDist (inner ℝ u (-a' k)) ^ 2) =
              (fun u : E ↦ torusDist (inner ℝ u (a' k)) ^ 2) := by
            ext u; rw [inner_neg_right, torusDist_neg]
          rw [hneg]
          exact hV_avg k hk
      set L_real : ℝ := (1 / 40 : ℝ) * Real.sqrt (n' / (m : ℝ))
      let L : ℕ := Nat.floor L_real
      have hratio_ge : (n : ℝ) ^ ε / M_cap ≤ n' / (m : ℝ) := by
        calc (n : ℝ) ^ ε / M_cap
            ≤ n' / M_cap := div_le_div_of_nonneg_right hn'_lo hMcap_pos.le
          _ ≤ n' / (m : ℝ) := div_le_div_of_nonneg_left hn'_pos.le hm_pos hm_le_Mcap
      have hL_real_ge16 : (16 : ℝ) ≤ L_real :=
        h16_le.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hratio_ge) (by positivity))
      have hL_ge16 : 16 ≤ L := Nat.le_floor hL_real_ge16
      have hL_le : (L : ℝ) ≤ L_real := Nat.floor_le (by linarith)
      have hL_ge_half : L_real / 2 ≤ (L : ℝ) := by
        have hlt := Nat.lt_floor_add_one L_real
        change L_real < (L : ℝ) + 1 at hlt
        linarith
      have hL_ge_neps : (n : ℝ) ^ (ε / 3) ≤ (L : ℝ) := by
        have h1 : (1 / 80 : ℝ) * Real.sqrt ((n : ℝ) ^ ε / M_cap) ≤ L_real / 2 := by
          have hs := Real.sqrt_le_sqrt hratio_ge
          dsimp only [L_real]; linarith
        exact (hneps_le.trans h1).trans hL_ge_half
      -- Packing bound parameter `M_raw`
      set M_raw : ℝ := C_M * q⁻¹ * Real.exp (-(c₀ / 2) * (m : ℝ))
      have hCfej_le_Mraw : C_fej / MeasureTheory.volume.real S ≤ M_raw := by
        have h1 : C_fej / MeasureTheory.volume.real S ≤
            C_fej / (c_lvl * q * Real.exp ((c₀ / 2) * (m : ℝ))) :=
          div_le_div_of_nonneg_left hC_fej_pos.le (by positivity) hS_vol_lb
        refine h1.trans_eq ?_
        dsimp only [M_raw, C_M]
        rw [neg_mul, Real.exp_neg]
        field_simp [hc_lvl_pos.ne', hq_pos.ne', (Real.exp_pos _).ne']
      have hpacking : ∀ Y : Finset E,
          (∀ y ∈ Y, y ∈ Finset.iterSum L X) →
          (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → 1 ≤ ‖y₁ - y₂‖) →
          (Y.card : ℝ) ≤ M_raw := by
        intro Y hY_sub hY_sep
        have hY_avg : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
            (MeasureTheory.volume.real S)⁻¹ * ∫ u in S, torusDist (inner ℝ u (y₁ - y₂)) ^ 2 ≤
              1 / 400 := by
          intro y₁ hy₁ y₂ hy₂
          have hdiff_mem : y₁ - y₂ ∈ Finset.iterSum (2 * L) X := by
            rw [two_mul, Finset.iterSum_add, sub_eq_add_neg]
            exact Finset.add_mem_add (hY_sub y₁ hy₁)
              (Finset.neg_mem_iterSum_of_symm hsymmX (hY_sub y₂ hy₂))
          obtain ⟨xs, hxs_mem, hxs_sum⟩ := (mem_iterSum_iff_exists_sum X (2 * L) (y₁ - y₂)).mp
            hdiff_mem
          rw [← hxs_sum]
          have hsub := avg_torusDist_sq_sum_le hS_meas hS_vol_pos hS_fin
            (by positivity : 0 ≤ (m : ℝ) / n') (fun i ↦ hX_avg (xs i) (hxs_mem i))
          refine hsub.trans ?_
          have h2L_sq : ((2 * L : ℕ) : ℝ) ^ 2 * ((m : ℝ) / n') ≤ 1 / 400 := by
            push_cast
            have hL_sq : (L : ℝ) ^ 2 ≤ (1 / 1600 : ℝ) * (n' / (m : ℝ)) := by
              have hsq := pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le 2
              dsimp only [L_real] at hsq
              rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
              linarith
            calc (2 * (L : ℝ)) ^ 2 * ((m : ℝ) / n')
                = 4 * (L : ℝ) ^ 2 * ((m : ℝ) / n') := by ring
              _ ≤ 4 * ((1 / 1600 : ℝ) * (n' / (m : ℝ))) * ((m : ℝ) / n') := by
                  gcongr
              _ = 1 / 400 := by field_simp [hm_pos.ne', hn'_pos.ne']; ring
          exact h2L_sq
        exact (card_separated_le_of_avg_torusDist_sq_le hd hR₀ hS_meas hS_sub hS_vol_pos
          hY_sep hY_avg).trans hCfej_le_Mraw
      have hM_ge1 : 1 ≤ M_raw := by
        have h0 := hpacking {0} (fun y hy ↦ by
          rw [Finset.mem_singleton.mp hy]; exact Finset.zero_mem_iterSum h0X L)
          (fun y₁ hy₁ y₂ hy₂ hne ↦ absurd
            ((Finset.mem_singleton.mp hy₁).trans (Finset.mem_singleton.mp hy₂).symm) hne)
        simpa using h0
      have hM_le_LD : M_raw ≤ (L : ℝ) ^ D := by
        have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
        have hL_pos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le zero_lt_one hL_ge1
        have hexp_le1 : Real.exp (-(c₀ / 2) * (m : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        have hqinv_le : q⁻¹ ≤ (n : ℝ) ^ A := by
          have h1 := inv_anti₀ (Real.rpow_pos_of_pos hn_pos (-A)) hconc_lb
          rwa [← Real.rpow_neg hn_pos.le, neg_neg] at h1
        have hnA_le : (n : ℝ) ^ A ≤ (L : ℝ) ^ (3 * A / ε) := by
          have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hL_ge_neps
            (show (0 : ℝ) ≤ 3 * A / ε by positivity)
          rw [← Real.rpow_mul hn_pos.le,
            show ε / 3 * (3 * A / ε) = A by field_simp [hε₀.ne']] at h1
          exact h1
        have hM_le_prod : M_raw ≤ (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (3 * A / ε) := by
          calc M_raw = C_M * q⁻¹ * Real.exp (-(c₀ / 2) * (m : ℝ)) := rfl
            _ ≤ C_M * q⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
            _ = C_M * q⁻¹ := mul_one _
            _ ≤ (L : ℝ) * (n : ℝ) ^ A :=
                mul_le_mul (hCM_le.trans hL_ge_neps) hqinv_le (by positivity) hL_pos.le
            _ ≤ (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (3 * A / ε) := by
                rw [Real.rpow_one]
                exact mul_le_mul_of_nonneg_left hnA_le hL_pos.le
        have hexp_D : 1 + 3 * A / ε ≤ (D : ℝ) := by
          have hceil := Nat.le_ceil (3 * A / ε)
          have hD_cast : (D : ℝ) = (Nat.ceil (3 * A / ε) : ℝ) + 2 := by
            dsimp only [D]; push_cast; ring
          linarith
        calc M_raw ≤ (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (3 * A / ε) := hM_le_prod
          _ = (L : ℝ) ^ (1 + 3 * A / ε) := (Real.rpow_add hL_pos _ _).symm
          _ ≤ (L : ℝ) ^ (D : ℝ) := Real.rpow_le_rpow_of_exponent_le hL_ge1 hexp_D
          _ = (L : ℝ) ^ D := Real.rpow_natCast (L : ℝ) D
      -- Apply the continuous long-range inverse Freiman theorem
      obtain ⟨r, P', hr_le, hP'_prop, hP'_cov, hP'_size⟩ :=
        hlr h0X hsymmX hL_ge16 hM_ge1 hM_le_LD hpacking
      let P : SymmGAP E r := scaleSymmGAP τ P'
      have hP_prop : P.IsProper := scaleSymmGAP_isProper hτ.ne' hP'_prop
      have hcov_card : (n : ℝ) - n' ≤
          ({k : Fin n | ∃ y ∈ P.image, ‖a k - y‖ ≤ τ}.ncard : ℝ) := by
        have hV_sub : (V : Set (Fin n)) ⊆ {k : Fin n | ∃ y ∈ P.image, ‖a k - y‖ ≤ τ} := by
          intro k hk
          have ha'k : a' k ∈ X := by
            simp only [X, Finset.mem_union, Finset.mem_image]
            exact Or.inl (Or.inr ⟨k, Finset.mem_coe.mp hk, rfl⟩)
          obtain ⟨y', hy'_img, hy'_dist⟩ := hP'_cov (a' k) ha'k
          refine ⟨τ • y', ?_, ?_⟩
          · rw [scaleSymmGAP_image]; exact ⟨y', hy'_img, rfl⟩
          · have hsub_eq : a k - τ • y' = τ • (a' k - y') := by
              rw [smul_sub, smul_inv_smul₀ hτ.ne']
            rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
            simpa using mul_le_mul_of_nonneg_left hy'_dist hτ.le
        have hcard_le : (V.card : ℝ) ≤
            ({k : Fin n | ∃ y ∈ P.image, ‖a k - y‖ ≤ τ}.ncard : ℝ) := by
          rw [← Set.ncard_coe_finset]
          exact_mod_cast Set.ncard_le_ncard hV_sub (Set.toFinite _)
        exact hV_card.trans hcard_le
      have hP_size : (P.size : ℝ) ≤
          max (max C_small C_large * q⁻¹ * n' ^ (-(1 / 2 : ℝ))) 1 := by
        rw [scaleSymmGAP_size hτ.ne']
        refine hP'_size.trans (max_le_max_right 1 ?_)
        -- Show `C_lr * M_raw / L ≤ C_large * q⁻¹ * n' ^ (-1/2)`
        have hsqrt_exp : Real.sqrt (m : ℝ) * Real.exp (-(c₀ / 2) * (m : ℝ)) ≤ 2 / c₀ := by
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm_ge1
          have hsqrt_le_m : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
            calc Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) ^ 2) :=
                  Real.sqrt_le_sqrt (by nlinarith only [hm1])
              _ = (m : ℝ) := Real.sqrt_sq hm_pos.le
          have hexp_lb : (c₀ / 2) * (m : ℝ) ≤ Real.exp ((c₀ / 2) * (m : ℝ)) := by
            have h1 := Real.add_one_le_exp ((c₀ / 2) * (m : ℝ))
            linarith only [h1]
          rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
          calc Real.sqrt (m : ℝ) / Real.exp ((c₀ / 2) * (m : ℝ))
              ≤ (m : ℝ) / ((c₀ / 2) * (m : ℝ)) :=
                div_le_div₀ hm_pos.le hsqrt_le_m (by positivity) hexp_lb
            _ = 2 / c₀ := by field_simp [hc₀.ne', hm_pos.ne']
        have hL_ge_sqrt : (1 / 80 : ℝ) * Real.sqrt (n' / (m : ℝ)) ≤ (L : ℝ) := by
          dsimp only [L_real] at hL_ge_half; linarith only [hL_ge_half]
        have hdiv_le : C_lr * M_raw / (L : ℝ) ≤ C_large * q⁻¹ * n' ^ (-(1 / 2 : ℝ)) := by
          calc C_lr * M_raw / (L : ℝ)
              ≤ C_lr * M_raw / ((1 / 80 : ℝ) * Real.sqrt (n' / (m : ℝ))) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hL_ge_sqrt
            _ = 80 * C_lr * C_M * (Real.sqrt (m : ℝ) * Real.exp (-(c₀ / 2) * (m : ℝ))) *
                  q⁻¹ * n' ^ (-(1 / 2 : ℝ)) := by
                dsimp only [M_raw]
                rw [Real.sqrt_div hn'_pos.le, Real.rpow_neg hn'_pos.le, ← Real.sqrt_eq_rpow]
                field_simp [(Real.sqrt_pos.mpr hn'_pos).ne', (Real.sqrt_pos.mpr hm_pos).ne',
                  hq_pos.ne']
            _ ≤ 80 * C_lr * C_M * (2 / c₀) * q⁻¹ * n' ^ (-(1 / 2 : ℝ)) := by
                have hnn : 0 ≤ 80 * C_lr * C_M := by positivity
                have hnn2 : 0 ≤ q⁻¹ * n' ^ (-(1 / 2 : ℝ)) := by positivity
                calc 80 * C_lr * C_M * (Real.sqrt (m : ℝ) * Real.exp (-(c₀ / 2) * (m : ℝ))) *
                        q⁻¹ * n' ^ (-(1 / 2 : ℝ))
                    = (80 * C_lr * C_M * (Real.sqrt (m : ℝ) * Real.exp (-(c₀ / 2) * (m : ℝ)))) *
                        (q⁻¹ * n' ^ (-(1 / 2 : ℝ))) := by ring
                  _ ≤ (80 * C_lr * C_M * (2 / c₀)) * (q⁻¹ * n' ^ (-(1 / 2 : ℝ))) :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hsqrt_exp hnn) hnn2
                  _ = 80 * C_lr * C_M * (2 / c₀) * q⁻¹ * n' ^ (-(1 / 2 : ℝ)) := by ring
            _ = C_large * q⁻¹ * n' ^ (-(1 / 2 : ℝ)) := by
                dsimp only [C_large]; ring
        exact hdiv_le.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right C_small C_large) (by positivity))
          (by positivity))
      exact ⟨r, P, hr_le.trans (le_max_left _ _), hP_prop, hcov_card, hP_size⟩
  · -- Vacuous case `C₂ ≤ C₁`: `{x | C₁ < |x| ∧ |x| < C₂} = ∅`, contradicting `0 < C₃`
    push Not at hC₁₂
    refine ⟨0, 1, zero_lt_one, fun μ _ hμ ↦ ?_⟩
    have hemp : {x : ℝ | C₁ < |x| ∧ |x| < C₂} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro h; linarith
    rw [hemp, measureReal_empty] at hμ
    linarith

/-- Coordinatewise $\ell^\infty$-neighborhood corollary of
`nguyen_vu_optimal_inverse_littlewood_offord`: the proper symmetric GAP `P` simultaneously covers
at least `n - n'` terms of `a` both in Euclidean distance `τ` and in the coordinatewise closed
neighborhood `closedNhbdInf P.image τ`. -/
theorem nguyen_vu_optimal_inverse_closedNhbdInf
    {d : ℕ} (hd : 1 ≤ d) {C₁ C₂ C₃ ε A : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hA : 0 < A) :
    ∃ (R : ℕ) (C : ℝ), 0 < C ∧
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
        C₃ ≤ (symmLaw μ).real {x : ℝ | C₁ < |x| ∧ |x| < C₂} →
        ∀ {n : ℕ}, 1 ≤ n → ∀ (a : Fin n → EuclideanSpace ℝ (Fin d))
          {τ : ℝ}, 0 < τ →
          (n : ℝ) ^ (-A) ≤ concFunc (weightedSumLaw μ a) τ →
          ∀ {n' : ℝ}, (n : ℝ) ^ ε ≤ n' → n' ≤ (n : ℝ) →
            ∃ (r : ℕ) (P : SymmGAP (EuclideanSpace ℝ (Fin d)) r),
              r ≤ R ∧
              P.IsProper ∧
              (n : ℝ) - n' ≤
                ({k : Fin n | ∃ y ∈ P.image, ‖a k - y‖ ≤ τ}.ncard : ℝ) ∧
              (n : ℝ) - n' ≤
                ({k : Fin n | a k ∈ closedNhbdInf P.image τ}.ncard : ℝ) ∧
              (P.size : ℝ) ≤
                max (C * (concFunc (weightedSumLaw μ a) τ)⁻¹ * n' ^ (-(1 / 2 : ℝ))) 1 := by
  obtain ⟨R, C, hC, hmain⟩ :=
    nguyen_vu_optimal_inverse_littlewood_offord hd hC₁ hC₂ hC₃ hε₀ hε₁ hA
  refine ⟨R, C, hC, fun μ _ hμ {n} hn a {τ} hτ hconc {n'} hn'₀ hn'₁ ↦ ?_⟩
  obtain ⟨r, P, hr, hprop, hcov, hsize⟩ := hmain μ hμ hn a hτ hconc hn'₀ hn'₁
  have hle : ({k : Fin n | ∃ y ∈ P.image, ‖a k - y‖ ≤ τ}.ncard : ℝ) ≤
      ({k : Fin n | a k ∈ closedNhbdInf P.image τ}.ncard : ℝ) := by
    exact_mod_cast ncard_norm_sub_le_ncard_closedNhbdInf a P.image τ
  exact ⟨r, P, hr, hprop, hcov, hcov.trans hle, hsize⟩

end ProbabilityTheory

end
