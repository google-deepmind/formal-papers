module

public import PaperLib.Probability.RandomMatrixUniversality.BeyFluctuation
public import PaperLib.Probability.RandomMatrixUniversality.StochasticDomination

import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Unconditional Single-Point Large-Deviation Events for the Local Law

Foundations (under standard Lean axioms) for the unconditional single-point large-deviation bounds
used in the
local semicircle law:

1. **Product-space variance matrix** (`wignerVarianceMatrix`, `wignerVarianceMatrix_symm`,
   `wignerVarianceMatrix_nonneg`).
2. **Unconditional single-point large-deviation event** (`localLawLDEvent`,
   `measureReal_localLawLDEvent_compl_le`): scale-invariant `L^{2q}` Markov bounds for matrix
   entries, column `ℓ²` norms, diagonal/off-diagonal quadratic forms, and off-diagonal bilinear
   forms via Tonelli and `QuadraticMoments`, requiring no a priori good event.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Product-space variance matrix -/

section VarianceMatrix

/-- Variance matrix `S i j = ∫ x, ‖hermMatrixOfUpper x i j‖² ∂ν` on the product space. -/
def wignerVarianceMatrix {N : ℕ} (ν : Measure (BUpIdx N → ℂ)) (i j : Fin N) : ℝ :=
  ∫ x, ‖hermMatrixOfUpper x i j‖ ^ 2 ∂ν

/-- Definitional expansion of `ProbabilityTheory.wignerVarianceMatrix`. -/
theorem wignerVarianceMatrix_def {N : ℕ} (ν : Measure (BUpIdx N → ℂ)) (i j : Fin N) :
    wignerVarianceMatrix ν i j = ∫ x, ‖hermMatrixOfUpper x i j‖ ^ 2 ∂ν := (rfl)

/-- Symmetry of `wignerVarianceMatrix ν`. -/
theorem wignerVarianceMatrix_symm {N : ℕ} (ν : Measure (BUpIdx N → ℂ)) (i j : Fin N) :
    wignerVarianceMatrix ν i j = wignerVarianceMatrix ν j i := by
  rw [wignerVarianceMatrix_def, wignerVarianceMatrix_def]
  refine integral_congr_ae (ae_of_all ν fun x ↦ ?_)
  dsimp only
  have hstar : star (hermMatrixOfUpper x j i) = hermMatrixOfUpper x i j := by
    simpa [Matrix.conjTranspose_apply] using
      congr_fun (congr_fun (isHermitian_hermMatrixOfUpper x) i) j
  rw [← hstar, norm_star]

/-- Nonnegativity of `wignerVarianceMatrix ν`. -/
theorem wignerVarianceMatrix_nonneg {N : ℕ} (ν : Measure (BUpIdx N → ℂ)) (i j : Fin N) :
    0 ≤ wignerVarianceMatrix ν i j :=
  integral_nonneg fun _ ↦ sq_nonneg _

end VarianceMatrix

/-! ### Unconditional single-point large-deviation event and Tonelli bounds -/

section LargeDeviation

/-- Replace all upper-triangular entries incident to row `i` or row `j` in `x` by those from `y`. -/
def mergeTwoRows {N : ℕ} (i j : Fin N) (x y : BUpIdx N → ℂ) : BUpIdx N → ℂ :=
  fun p ↦ if p ∈ rowSet i ∪ rowSet j then y p else x p

/-- Definitional expansion of `ProbabilityTheory.mergeTwoRows`. -/
theorem mergeTwoRows_def {N : ℕ} (i j : Fin N) (x y : BUpIdx N → ℂ) (p : BUpIdx N) :
    mergeTwoRows i j x y p = if p ∈ rowSet i ∪ rowSet j then y p else x p := (rfl)

/-- Merging a configuration with itself is the identity. -/
@[simp] theorem mergeTwoRows_self {N : ℕ} (i j : Fin N) (x : BUpIdx N → ℂ) :
    mergeTwoRows i j x x = x := by
  ext p
  simp [mergeTwoRows_def]

/-- `bMinRes (hermMatrixOfUpper (mergeTwoRows i j x y)) S z` is independent of `y` when
`i ∈ S` and `j ∈ S`. -/
theorem minorRes_hermMatrixOfUpper_mergeTwoRows_of_mem {N : ℕ} (S : Finset (Fin N)) (z : ℂ)
    {i j : Fin N} (hi : i ∈ S) (hj : j ∈ S) (x y : BUpIdx N → ℂ) :
    bMinRes (hermMatrixOfUpper (mergeTwoRows i j x y)) S z =
      bMinRes (hermMatrixOfUpper x) S z := by
  refine minorRes_congr_outside S z fun a b ha hb ↦ ?_
  have hai : a ≠ i := fun h ↦ ha (h ▸ hi)
  have haj : a ≠ j := fun h ↦ ha (h ▸ hj)
  have hbi : b ≠ i := fun h ↦ hb (h ▸ hi)
  have hbj : b ≠ j := fun h ↦ hb (h ▸ hj)
  rw [hermMatrixOfUpper_def, hermMatrixOfUpper_def]
  split_ifs with h1 h2
  · have hnot : (⟨(a, b), h1⟩ : BUpIdx N) ∉ rowSet i ∪ rowSet j := by
      simp [rowSet_def, hai, haj, hbi, hbj]
    simp [mergeTwoRows_def, hnot]
  · have hnot : (⟨(a, b), h1⟩ : BUpIdx N) ∉ rowSet i ∪ rowSet j := by
      simp [rowSet_def, hai, haj, hbi, hbj]
    simp [mergeTwoRows_def, hnot]
  · have hnot : (⟨(b, a), le_of_not_ge h1⟩ : BUpIdx N) ∉ rowSet i ∪ rowSet j := by
      simp [rowSet_def, hai, haj, hbi, hbj]
    simp [mergeTwoRows_def, hnot]

/-- `mergeTwoRows i j` is measure-preserving from `ν.prod ν` to `ν` for `ν = Measure.pi μ`. -/
theorem measurePreserving_mergeTwoRows {N : ℕ} (μ : BUpIdx N → Measure ℂ)
    [∀ p, IsProbabilityMeasure (μ p)] (i j : Fin N) :
    MeasurePreserving (fun z : (BUpIdx N → ℂ) × (BUpIdx N → ℂ) ↦ mergeTwoRows i j z.1 z.2)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  have hm : Measurable (fun z : (BUpIdx N → ℂ) × (BUpIdx N → ℂ) ↦
      mergeTwoRows i j z.1 z.2) := by
    refine measurable_pi_iff.mpr fun p ↦ ?_
    simp only [mergeTwoRows_def]
    split_ifs
    · exact (measurable_pi_apply p).comp measurable_snd
    · exact (measurable_pi_apply p).comp measurable_fst
  refine ⟨hm, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let s₁ : BUpIdx N → Set ℂ := fun p ↦ if p ∈ rowSet i ∪ rowSet j then Set.univ else s p
  let s₂ : BUpIdx N → Set ℂ := fun p ↦ if p ∈ rowSet i ∪ rowSet j then s p else Set.univ
  have hpre : (fun z : (BUpIdx N → ℂ) × (BUpIdx N → ℂ) ↦ mergeTwoRows i j z.1 z.2) ⁻¹'
      Set.univ.pi s = (Set.univ.pi s₁) ×ˢ (Set.univ.pi s₂) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
      mergeTwoRows_def, s₁, s₂]
    constructor
    · intro h
      refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
      · by_cases hp : p ∈ rowSet i ∪ rowSet j
        · simp [hp]
        · simpa [hp] using h p
      · by_cases hp : p ∈ rowSet i ∪ rowSet j
        · simpa [hp] using h p
        · simp [hp]
    · rintro ⟨h1, h2⟩ p
      by_cases hp : p ∈ rowSet i ∪ rowSet j
      · simpa [hp] using h2 p
      · simpa [hp] using h1 p
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  dsimp only [s₁, s₂]
  by_cases hp : p ∈ rowSet i ∪ rowSet j
  · simp [hp]
  · simp [hp]

/-- Markov's inequality for a nonnegative measurable function from a `lintegral` bound. -/
theorem markov_of_lintegral_ofReal_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {h : α → ℝ} (hm : Measurable h)
    {K t : ℝ} (hK : 0 ≤ K) (ht : 0 < t)
    (hlint : ∫⁻ x, ENNReal.ofReal (h x) ∂ν ≤ ENNReal.ofReal K) :
    ν.real {x | t ≤ h x} ≤ K / t := by
  have hset : {x | t ≤ h x} ⊆ {x | ENNReal.ofReal t ≤ ENNReal.ofReal (h x)} :=
    fun x hx ↦ ENNReal.ofReal_le_ofReal hx
  have hmk :=
    mul_meas_ge_le_lintegral (μ := ν) (ENNReal.measurable_ofReal.comp hm) (ENNReal.ofReal t)
  have hle_enn : ENNReal.ofReal t * ν {x | t ≤ h x} ≤ ENNReal.ofReal K :=
    ((mul_le_mul_right (measure_mono hset) _).trans hmk).trans hlint
  have hmul : t * ν.real {x | t ≤ h x} ≤ K := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le, ENNReal.toReal_ofReal hK,
      ← measureReal_def] at htr
  exact (le_div_iff₀ ht).mpr (by linarith)

private lemma measureReal_ratio_gt_of_merge_bound {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν]
    {N q : ℕ} (hN : 1 ≤ N) {ε₁ K0 : ℝ} (hK0 : 0 ≤ K0)
    {merge : α → α → α} (hmp : MeasurePreserving (fun p : α × α ↦ merge p.1 p.2) (ν.prod ν) ν)
    {F : α → ℂ} {D : α → ℝ} (hF : Measurable F) (hD : Measurable D)
    (hD_nn : ∀ x, 0 ≤ D x) (hzero : ∀ x, D x = 0 → F x = 0)
    (hinner : ∀ x, ∫⁻ y, ENNReal.ofReal ((‖F (merge x y)‖ / D (merge x y)) ^ (2 * q)) ∂ν ≤
      ENNReal.ofReal (K0 / (N : ℝ) ^ (2 * q))) :
    ν.real {x | (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ * D x < ‖F x‖} ≤
      K0 * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hratio_meas : Measurable (fun x ↦ (‖F x‖ / D x) ^ (2 * q)) :=
    (hF.norm.div hD).pow_const (2 * q)
  have hK_nn : 0 ≤ K0 / (N : ℝ) ^ (2 * q) := by positivity
  have hlint : ∫⁻ x, ENNReal.ofReal ((‖F x‖ / D x) ^ (2 * q)) ∂ν ≤
      ENNReal.ofReal (K0 / (N : ℝ) ^ (2 * q)) := by
    calc ∫⁻ x, ENNReal.ofReal ((‖F x‖ / D x) ^ (2 * q)) ∂ν
        = ∫⁻ p, ENNReal.ofReal ((‖F (merge p.1 p.2)‖ / D (merge p.1 p.2)) ^ (2 * q))
            ∂(ν.prod ν) := (hmp.lintegral_comp (ENNReal.measurable_ofReal.comp hratio_meas)).symm
      _ = ∫⁻ x, ∫⁻ y,
            ENNReal.ofReal ((‖F (merge x y)‖ / D (merge x y)) ^ (2 * q)) ∂ν ∂ν :=
          lintegral_prod _
            ((ENNReal.measurable_ofReal.comp hratio_meas).comp hmp.measurable).aemeasurable
      _ ≤ ∫⁻ _x, ENNReal.ofReal (K0 / (N : ℝ) ^ (2 * q)) ∂ν := lintegral_mono hinner
      _ = ENNReal.ofReal (K0 / (N : ℝ) ^ (2 * q)) := by simp
  have hsub : {x | (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ * D x < ‖F x‖} ⊆
      {x | ((N : ℝ) ^ ε₁ * (N : ℝ)⁻¹) ^ (2 * q) ≤ (‖F x‖ / D x) ^ (2 * q)} := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx
    have hD_pos : 0 < D x := by
      by_contra hle
      have hD0 : D x = 0 := le_antisymm (not_lt.mp hle) (hD_nn x)
      have hF0 : F x = 0 := hzero x hD0
      rw [hF0, norm_zero, hD0, mul_zero] at hx
      exact lt_irrefl 0 hx
    have hlt : (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ < ‖F x‖ / D x := (lt_div_iff₀ hD_pos).mpr hx
    exact pow_le_pow_left₀ (by positivity) (le_of_lt hlt) (2 * q)
  have hmk := markov_of_lintegral_ofReal_le hratio_meas hK_nn
    (by positivity : 0 < ((N : ℝ) ^ ε₁ * (N : ℝ)⁻¹) ^ (2 * q)) hlint
  calc ν.real {x | (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ * D x < ‖F x‖}
      ≤ ν.real {x | ((N : ℝ) ^ ε₁ * (N : ℝ)⁻¹) ^ (2 * q) ≤ (‖F x‖ / D x) ^ (2 * q)} :=
        measureReal_mono hsub
    _ ≤ (K0 / (N : ℝ) ^ (2 * q)) / ((N : ℝ) ^ ε₁ * (N : ℝ)⁻¹) ^ (2 * q) := hmk
    _ = K0 * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁)) := by
        rw [mul_pow, inv_pow, ← Real.rpow_natCast ((N : ℝ) ^ ε₁), ← Real.rpow_mul hN_pos.le,
          Real.rpow_neg hN_pos.le]
        have hpow_ne : (N : ℝ) ^ (2 * q) ≠ 0 := pow_ne_zero _ hN_pos.ne'
        have hexp : ε₁ * (2 * q : ℕ) = 2 * (q : ℝ) * ε₁ := by push_cast; ring
        rw [hexp]
        field_simp [hpow_ne]

/-- Canonical `BUpIdx N` coordinate corresponding to unordered matrix entry `(i, j)`. -/
def upperIdxOfPair {N : ℕ} (i j : Fin N) : BUpIdx N :=
  if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩

/-- Transform applied to the canonical `BUpIdx N` coordinate to recover `hermMatrixOfUpper`. -/
def entryOfUpper {N : ℕ} (i j : Fin N) (w : ℂ) : ℂ :=
  if i ≤ j then
    if i = j then (w.re : ℂ) else w
  else star w

/-- Recovery of `hermMatrixOfUpper x i j` from `entryOfUpper` and `upperIdxOfPair`. -/
theorem hermMatrixOfUpper_eq_entryOfUpper {N : ℕ} (x : BUpIdx N → ℂ) (i j : Fin N) :
    hermMatrixOfUpper x i j = entryOfUpper i j (x (upperIdxOfPair i j)) := by
  rw [hermMatrixOfUpper_def, entryOfUpper, upperIdxOfPair]
  split_ifs <;> rfl

private lemma norm_entryOfUpper_le {N : ℕ} (i j : Fin N) (w : ℂ) :
    ‖entryOfUpper i j w‖ ≤ ‖w‖ := by
  rw [entryOfUpper]
  split_ifs
  · simpa [Complex.norm_real] using Complex.abs_re_le_norm w
  · exact le_rfl
  · simp

/-- Measurability of `entryOfUpper i j`. -/
theorem measurable_entryOfUpper {N : ℕ} (i j : Fin N) :
    Measurable (entryOfUpper i j) := by
  unfold entryOfUpper
  split_ifs <;> fun_prop

/-- Row and column `i` of `hermMatrixOfUpper (mergeRow i x y)` come from `y`. -/
theorem hermMatrixOfUpper_mergeRow_row {N : ℕ} (i : Fin N) (x y : BUpIdx N → ℂ)
    (a : Fin N) :
    hermMatrixOfUpper (mergeRow i x y) i a = hermMatrixOfUpper y i a ∧
    hermMatrixOfUpper (mergeRow i x y) a i = hermMatrixOfUpper y a i := by
  constructor
  · rw [hermMatrixOfUpper_def, hermMatrixOfUpper_def]
    split_ifs with h1 h2
    · have hp : (⟨(i, a), h1⟩ : BUpIdx N) ∈ rowSet i := by simp [rowSet_def]
      simp [mergeRow_def, hp]
    · have hp : (⟨(i, a), h1⟩ : BUpIdx N) ∈ rowSet i := by simp [rowSet_def]
      simp [mergeRow_def, hp]
    · have hp : (⟨(a, i), le_of_not_ge h1⟩ : BUpIdx N) ∈ rowSet i := by simp [rowSet_def]
      simp [mergeRow_def, hp]
  · rw [hermMatrixOfUpper_def, hermMatrixOfUpper_def]
    split_ifs with h1 h2
    · have hp : (⟨(a, i), h1⟩ : BUpIdx N) ∈ rowSet i := by simp [rowSet_def]
      simp [mergeRow_def, hp]
    · have hp : (⟨(a, i), h1⟩ : BUpIdx N) ∈ rowSet i := by simp [rowSet_def]
      simp [mergeRow_def, hp]
    · have hp : (⟨(i, a), le_of_not_ge h1⟩ : BUpIdx N) ∈ rowSet i := by simp [rowSet_def]
      simp [mergeRow_def, hp]

private lemma hermMatrixOfUpper_mergeTwoRows_rows {N : ℕ} (i j : Fin N) (x y : BUpIdx N → ℂ)
    (a : Fin N) :
    hermMatrixOfUpper (mergeTwoRows i j x y) i a = hermMatrixOfUpper y i a ∧
    hermMatrixOfUpper (mergeTwoRows i j x y) a j = hermMatrixOfUpper y a j := by
  constructor
  · rw [hermMatrixOfUpper_def, hermMatrixOfUpper_def]
    split_ifs with h1 h2
    · have hp : (⟨(i, a), h1⟩ : BUpIdx N) ∈ rowSet i ∪ rowSet j :=
        Finset.mem_union_left _ (by simp [rowSet_def])
      simp [mergeTwoRows_def, hp]
    · have hp : (⟨(i, a), h1⟩ : BUpIdx N) ∈ rowSet i ∪ rowSet j :=
        Finset.mem_union_left _ (by simp [rowSet_def])
      simp [mergeTwoRows_def, hp]
    · have hp : (⟨(a, i), le_of_not_ge h1⟩ : BUpIdx N) ∈ rowSet i ∪ rowSet j :=
        Finset.mem_union_left _ (by simp [rowSet_def])
      simp [mergeTwoRows_def, hp]
  · rw [hermMatrixOfUpper_def, hermMatrixOfUpper_def]
    split_ifs with h1 h2
    · have hp : (⟨(a, j), h1⟩ : BUpIdx N) ∈ rowSet i ∪ rowSet j :=
        Finset.mem_union_right _ (by simp [rowSet_def])
      simp [mergeTwoRows_def, hp]
    · have hp : (⟨(a, j), h1⟩ : BUpIdx N) ∈ rowSet i ∪ rowSet j :=
        Finset.mem_union_right _ (by simp [rowSet_def])
      simp [mergeTwoRows_def, hp]
    · have hp : (⟨(j, a), le_of_not_ge h1⟩ : BUpIdx N) ∈ rowSet i ∪ rowSet j :=
        Finset.mem_union_right _ (by simp [rowSet_def])
      simp [mergeTwoRows_def, hp]

/-- Along a fixed row `i`, `a ↦ upperIdxOfPair i a` is injective. -/
theorem upperIdxOfPair_injective_row {N : ℕ} (i : Fin N) :
    Function.Injective (fun a : Fin N ↦ upperIdxOfPair i a) := by
  intro a b hab
  dsimp only at hab
  unfold upperIdxOfPair at hab
  split_ifs at hab with h1 h2 h2
  · exact congrArg (fun p : BUpIdx N ↦ p.val.2) hab
  · have hia : i = b := congrArg (fun p : BUpIdx N ↦ p.val.1) hab
    have hai : a = i := congrArg (fun p : BUpIdx N ↦ p.val.2) hab
    exact hai.trans hia
  · have hbi : a = i := congrArg (fun p : BUpIdx N ↦ p.val.1) hab
    have hib : i = b := congrArg (fun p : BUpIdx N ↦ p.val.2) hab
    exact hbi.trans hib
  · exact congrArg (fun p : BUpIdx N ↦ p.val.1) hab

/-- Symmetry of `upperIdxOfPair`. -/
theorem upperIdxOfPair_comm {N : ℕ} (a b : Fin N) :
    upperIdxOfPair a b = upperIdxOfPair b a := by
  unfold upperIdxOfPair
  split_ifs with h1 h2 h2
  · have hab : a = b := le_antisymm h1 h2
    subst hab; rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h2

private lemma upperIdxOfPair_injective_twoRows {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    Function.Injective (Sum.elim
      (fun a : {a : Fin N // a ≠ i ∧ a ≠ j} ↦ upperIdxOfPair a.val i)
      (fun b : {b : Fin N // b ≠ i ∧ b ≠ j} ↦ upperIdxOfPair b.val j)) := by
  have hrow_inj (k : Fin N) : Function.Injective (fun a : Fin N ↦ upperIdxOfPair a k) := by
    intro a b hab
    dsimp only at hab
    rw [upperIdxOfPair_comm a k, upperIdxOfPair_comm b k] at hab
    exact upperIdxOfPair_injective_row k hab
  intro u v huv
  rcases u with a | a <;> rcases v with b | b
  · simp only [Sum.elim_inl] at huv
    exact congrArg Sum.inl (Subtype.ext (hrow_inj i huv))
  · simp only [Sum.elim_inl, Sum.elim_inr] at huv
    unfold upperIdxOfPair at huv
    split_ifs at huv with h1 h2 h2
    · have h12 := congrArg (fun p : BUpIdx N ↦ p.val.2) huv
      exact absurd h12 hij
    · have h11 := congrArg (fun p : BUpIdx N ↦ p.val.1) huv
      exact absurd h11 a.property.2
    · have h11 := congrArg (fun p : BUpIdx N ↦ p.val.1) huv
      exact absurd h11.symm b.property.1
    · have h11 := congrArg (fun p : BUpIdx N ↦ p.val.1) huv
      exact absurd h11 hij
  · simp only [Sum.elim_inl, Sum.elim_inr] at huv
    unfold upperIdxOfPair at huv
    split_ifs at huv with h1 h2 h2
    · have h12 := congrArg (fun p : BUpIdx N ↦ p.val.2) huv
      exact absurd h12.symm hij
    · have h11 := congrArg (fun p : BUpIdx N ↦ p.val.1) huv
      exact absurd h11 a.property.1
    · have h11 := congrArg (fun p : BUpIdx N ↦ p.val.1) huv
      exact absurd h11.symm b.property.2
    · have h11 := congrArg (fun p : BUpIdx N ↦ p.val.1) huv
      exact absurd h11.symm hij
  · simp only [Sum.elim_inr] at huv
    exact congrArg Sum.inr (Subtype.ext (hrow_inj j huv))

/-- Zero mean of every entry of `hermMatrixOfUpper` under a centered product measure. -/
theorem integral_hermMatrixOfUpper_eq_zero {N : ℕ} (μ : BUpIdx N → Measure ℂ)
    [∀ p, IsProbabilityMeasure (μ p)]
    (hmean : ∀ p : BUpIdx N, ∫ w, w ∂(μ p) = 0)
    (hint : ∀ p : BUpIdx N, Integrable (fun w : ℂ ↦ w) (μ p)) (i j : Fin N) :
    ∫ x, hermMatrixOfUpper x i j ∂(Measure.pi μ) = 0 := by
  have heval : MeasurePreserving (fun x : BUpIdx N → ℂ ↦ x (upperIdxOfPair i j))
      (Measure.pi μ) (μ (upperIdxOfPair i j)) :=
    MeasureTheory.measurePreserving_eval μ (upperIdxOfPair i j)
  have hcomp :=
    integral_map (μ := Measure.pi μ) heval.measurable.aemeasurable
      (measurable_entryOfUpper i j).aestronglyMeasurable
  rw [heval.map_eq] at hcomp
  have hrew : (fun x : BUpIdx N → ℂ ↦ hermMatrixOfUpper x i j) =
      fun x ↦ entryOfUpper i j (x (upperIdxOfPair i j)) :=
    funext fun x ↦ hermMatrixOfUpper_eq_entryOfUpper x i j
  rw [hrew, ← hcomp]
  unfold entryOfUpper
  split_ifs
  · have hre : ∫ w, (w.re : ℂ) ∂(μ (upperIdxOfPair i j)) =
        (((∫ w, w ∂(μ (upperIdxOfPair i j))).re : ℝ) : ℂ) := by
      refine (integral_ofReal (𝕜 := ℂ) (f := fun w : ℂ ↦ w.re)).trans ?_
      congr 1
      simpa [Complex.reCLM_apply] using
        ContinuousLinearMap.integral_comp_comm Complex.reCLM (hint (upperIdxOfPair i j))
    rw [hre, hmean, Complex.zero_re, Complex.ofReal_zero]
  · exact hmean _
  · have hst : ∫ w, star w ∂(μ (upperIdxOfPair i j)) =
        star (∫ w, w ∂(μ (upperIdxOfPair i j))) := by
      simpa [Complex.star_def] using
        ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap (hint _)
    rw [hst, hmean, star_zero]

/-- `L^p` integrability of every entry of `hermMatrixOfUpper` under `Measure.pi μ`. -/
theorem memLp_hermMatrixOfUpper {N p : ℕ} (μ : BUpIdx N → Measure ℂ)
    [∀ e, IsProbabilityMeasure (μ e)]
    (hLp : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) (p : ℝ≥0∞) (μ e)) (i j : Fin N) :
    MemLp (fun x : BUpIdx N → ℂ ↦ hermMatrixOfUpper x i j) (p : ℝ≥0∞) (Measure.pi μ) := by
  have heval : MeasurePreserving (fun x : BUpIdx N → ℂ ↦ x (upperIdxOfPair i j))
      (Measure.pi μ) (μ (upperIdxOfPair i j)) :=
    MeasureTheory.measurePreserving_eval μ (upperIdxOfPair i j)
  have hcomp : MemLp (fun x : BUpIdx N → ℂ ↦ x (upperIdxOfPair i j)) (p : ℝ≥0∞) (Measure.pi μ) :=
    (hLp (upperIdxOfPair i j)).comp_measurePreserving heval
  exact hcomp.mono (continuous_hermMatrixOfUpper_apply i j).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [hermMatrixOfUpper_eq_entryOfUpper]
      exact norm_entryOfUpper_le i j _)

private lemma integral_norm_hermMatrixOfUpper_pow_le {N p : ℕ} (hN : 1 ≤ N) (hp : 1 ≤ p)
    (μ : BUpIdx N → Measure ℂ) [∀ e, IsProbabilityMeasure (μ e)]
    (hLp : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) (p : ℝ≥0∞) (μ e))
    {M : ℝ} (hM : ∀ e : BUpIdx N, ∫ w, ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ p ∂(μ e) ≤ M)
    (i j : Fin N) :
    ∫ x, ‖hermMatrixOfUpper x i j‖ ^ p ∂(Measure.pi μ) ≤
      M / (Real.sqrt N) ^ p := by
  have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have heval : MeasurePreserving (fun x : BUpIdx N → ℂ ↦ x (upperIdxOfPair i j))
      (Measure.pi μ) (μ (upperIdxOfPair i j)) :=
    MeasureTheory.measurePreserving_eval μ (upperIdxOfPair i j)
  have hcomp := integral_map (μ := Measure.pi μ) heval.measurable.aemeasurable
    ((measurable_entryOfUpper i j).norm.pow_const p).aestronglyMeasurable
  rw [heval.map_eq] at hcomp
  have hrew : (fun x : BUpIdx N → ℂ ↦ ‖hermMatrixOfUpper x i j‖ ^ p) =
      fun x ↦ ‖entryOfUpper i j (x (upperIdxOfPair i j))‖ ^ p :=
    funext fun x ↦ by rw [hermMatrixOfUpper_eq_entryOfUpper]
  rw [hrew, ← hcomp]
  have hint : Integrable (fun w : ℂ ↦ ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ p)
      (μ (upperIdxOfPair i j)) :=
    ((hLp _).const_mul ((Real.sqrt N : ℝ) : ℂ)).integrable_norm_pow (by omega)
  have hscale : ∀ w : ℂ, ‖entryOfUpper i j w‖ ^ p ≤
      ((Real.sqrt N) ^ p)⁻¹ * ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ p := fun w ↦ by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_entryOfUpper_le i j w) p
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsq_pos.le, mul_pow,
      inv_mul_cancel_left₀ (pow_ne_zero p hsq_pos.ne')]
    exact h1
  have hint_lhs : Integrable (fun w : ℂ ↦ ‖entryOfUpper i j w‖ ^ p) (μ (upperIdxOfPair i j)) :=
    Integrable.mono' (hint.const_mul ((Real.sqrt N) ^ p)⁻¹)
      ((measurable_entryOfUpper i j).norm.pow_const p).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hscale w)
  calc ∫ w, ‖entryOfUpper i j w‖ ^ p ∂(μ (upperIdxOfPair i j))
      ≤ ∫ w, ((Real.sqrt N) ^ p)⁻¹ * ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ p
          ∂(μ (upperIdxOfPair i j)) :=
        integral_mono hint_lhs (hint.const_mul _) hscale
    _ = ((Real.sqrt N) ^ p)⁻¹ *
          ∫ w, ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ p ∂(μ (upperIdxOfPair i j)) :=
        integral_const_mul _ _
    _ ≤ ((Real.sqrt N) ^ p)⁻¹ * M := by gcongr; exact hM _
    _ = M / (Real.sqrt N) ^ p := by ring

/-- Coordinate evaluations are jointly independent under `Measure.pi μ`. -/
theorem iIndepFun_eval_pi {N : ℕ} (μ : BUpIdx N → Measure ℂ)
    [∀ e, IsProbabilityMeasure (μ e)] :
    iIndepFun (fun e : BUpIdx N ↦ fun x : BUpIdx N → ℂ ↦ x e) (Measure.pi μ) :=
  iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)

private lemma memLp_centered_normSq {N q : ℕ} (hq : 1 ≤ q) (μ : BUpIdx N → Measure ℂ)
    [∀ e, IsProbabilityMeasure (μ e)]
    (hLp : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) ((4 * q : ℕ) : ℝ≥0∞) (μ e))
    (i j : Fin N) :
    MemLp (fun x : BUpIdx N → ℂ ↦
      ((‖hermMatrixOfUpper x i j‖ ^ 2 - wignerVarianceMatrix (Measure.pi μ) i j : ℝ) : ℂ))
      ((2 * q : ℕ) : ℝ≥0∞) (Measure.pi μ) := by
  set ν := Measure.pi μ
  have hA := memLp_hermMatrixOfUpper μ hLp i j
  have hsq : MemLp (fun x : BUpIdx N → ℂ ↦ ((‖hermMatrixOfUpper x i j‖ ^ 2 : ℝ) : ℂ))
      ((2 * q : ℕ) : ℝ≥0∞) ν := by
    have hcont : Continuous (fun x : BUpIdx N → ℂ ↦ ((‖hermMatrixOfUpper x i j‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_hermMatrixOfUpper_apply i j).norm.pow 2)
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top
      (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _) hcont.aestronglyMeasurable]
    have h4q := hA.integrable_norm_pow (by omega : 4 * q ≠ 0)
    have hlin : ∫⁻ x, ‖((‖hermMatrixOfUpper x i j‖ ^ 2 : ℝ) : ℂ)‖ₑ ^ ((2 * q : ℕ) : ℝ) ∂ν =
        ∫⁻ x, ENNReal.ofReal (‖hermMatrixOfUpper x i j‖ ^ (4 * q)) ∂ν := by
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (Nat.cast_nonneg _), Real.rpow_natCast,
        ← pow_mul, show 2 * (2 * q) = 4 * q by ring]
    simp only [ENNReal.toReal_natCast, hlin]
    rw [← ofReal_integral_eq_lintegral_ofReal h4q (ae_of_all ν fun _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  have hsub : (fun x : BUpIdx N → ℂ ↦
      ((‖hermMatrixOfUpper x i j‖ ^ 2 - wignerVarianceMatrix ν i j : ℝ) : ℂ)) =
      fun x ↦ ((‖hermMatrixOfUpper x i j‖ ^ 2 : ℝ) : ℂ) - ((wignerVarianceMatrix ν i j : ℝ) : ℂ) :=
    funext fun _ ↦ Complex.ofReal_sub _ _
  rw [hsub]
  exact hsq.sub (memLp_const _)

private lemma integral_norm_centered_normSq_pow_le {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q)
    (μ : BUpIdx N → Measure ℂ) [∀ e, IsProbabilityMeasure (μ e)]
    (hLp : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) ((4 * q : ℕ) : ℝ≥0∞) (μ e))
    {M c₂ : ℝ}
    (hM : ∀ e : BUpIdx N, ∫ w, ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ (4 * q) ∂(μ e) ≤ M)
    (hS_hi : ∀ a b : Fin N, wignerVarianceMatrix (Measure.pi μ) a b ≤ c₂ / N) (i j : Fin N) :
    ∫ x, ‖((‖hermMatrixOfUpper x i j‖ ^ 2 -
        wignerVarianceMatrix (Measure.pi μ) i j : ℝ) : ℂ)‖ ^ (2 * q) ∂(Measure.pi μ) ≤
      (2 : ℝ) ^ (2 * q) * (M + c₂ ^ (2 * q)) / (N : ℝ) ^ (2 * q) := by
  set ν := Measure.pi μ
  have hA4q := integral_norm_hermMatrixOfUpper_pow_le hN (by omega : 1 ≤ 4 * q) μ hLp hM i j
  have hsq_pow : (Real.sqrt N) ^ (4 * q) = (N : ℝ) ^ (2 * q) := by
    rw [show 4 * q = 2 * (2 * q) by ring, pow_mul, Real.sq_sqrt (Nat.cast_nonneg N)]
  rw [hsq_pow] at hA4q
  have hS_nn : 0 ≤ wignerVarianceMatrix ν i j := wignerVarianceMatrix_nonneg ν i j
  have hS_pow : wignerVarianceMatrix ν i j ^ (2 * q) ≤ (c₂ / N) ^ (2 * q) :=
    pow_le_pow_left₀ hS_nn (hS_hi i j) (2 * q)
  have hpt : ∀ x,
      ‖((‖hermMatrixOfUpper x i j‖ ^ 2 - wignerVarianceMatrix ν i j : ℝ) : ℂ)‖ ^ (2 * q) ≤
      (2 : ℝ) ^ (2 * q) * (‖hermMatrixOfUpper x i j‖ ^ (4 * q) +
        wignerVarianceMatrix ν i j ^ (2 * q)) := fun x ↦ by
    have habs : ‖((‖hermMatrixOfUpper x i j‖ ^ 2 - wignerVarianceMatrix ν i j : ℝ) : ℂ)‖ ≤
        ‖hermMatrixOfUpper x i j‖ ^ 2 + wignerVarianceMatrix ν i j := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg hS_nn])
    have hpow := (pow_le_pow_left₀ (norm_nonneg _) habs (2 * q)).trans
      (add2_pow_le (sq_nonneg _) hS_nn (2 * q))
    rwa [← pow_mul, show 2 * (2 * q) = 4 * q by ring] at hpow
  have hint_lhs : Integrable (fun x ↦
      ‖((‖hermMatrixOfUpper x i j‖ ^ 2 - wignerVarianceMatrix ν i j : ℝ) : ℂ)‖ ^ (2 * q)) ν :=
    (memLp_centered_normSq hq μ hLp i j).integrable_norm_pow (by omega)
  have hint_4q : Integrable (fun x ↦ ‖hermMatrixOfUpper x i j‖ ^ (4 * q)) ν :=
    (memLp_hermMatrixOfUpper μ hLp i j).integrable_norm_pow (by omega)
  calc ∫ x, ‖((‖hermMatrixOfUpper x i j‖ ^ 2 - wignerVarianceMatrix ν i j : ℝ) : ℂ)‖ ^ (2 * q) ∂ν
      ≤ ∫ x, (2 : ℝ) ^ (2 * q) * (‖hermMatrixOfUpper x i j‖ ^ (4 * q) +
          wignerVarianceMatrix ν i j ^ (2 * q)) ∂ν :=
        integral_mono hint_lhs ((hint_4q.add (integrable_const _)).const_mul _) hpt
    _ = (2 : ℝ) ^ (2 * q) * ((∫ x, ‖hermMatrixOfUpper x i j‖ ^ (4 * q) ∂ν) +
          wignerVarianceMatrix ν i j ^ (2 * q)) := by
        rw [integral_const_mul, integral_add hint_4q (integrable_const _), integral_const]
        simp
    _ ≤ (2 : ℝ) ^ (2 * q) * (M / (N : ℝ) ^ (2 * q) + (c₂ / N) ^ (2 * q)) := by gcongr
    _ = (2 : ℝ) ^ (2 * q) * (M + c₂ ^ (2 * q)) / (N : ℝ) ^ (2 * q) := by
        rw [div_pow]; ring

/-- Single-entry tail bound on `Measure.pi μ`. -/
theorem measureReal_entry_gt_le {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q)
    (μ : BUpIdx N → Measure ℂ) [∀ e, IsProbabilityMeasure (μ e)]
    (hLp : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) ((4 * q : ℕ) : ℝ≥0∞) (μ e))
    {M : ℝ}
    (hM : ∀ e : BUpIdx N, ∫ w, ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ (4 * q) ∂(μ e) ≤ M)
    (ε₁ : ℝ) (i j : Fin N) :
    (Measure.pi μ).real {x | (N : ℝ) ^ ε₁ / Real.sqrt N < ‖hermMatrixOfUpper x i j‖} ≤
      M * (N : ℝ) ^ (-(4 * (q : ℝ) * ε₁)) := by
  set ν := Measure.pi μ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have h4q := integral_norm_hermMatrixOfUpper_pow_le hN (by omega : 1 ≤ 4 * q) μ hLp hM i j
  have ht_pos : 0 < ((N : ℝ) ^ ε₁ / Real.sqrt N) ^ (4 * q) := by positivity
  have hsub : {x : BUpIdx N → ℂ | (N : ℝ) ^ ε₁ / Real.sqrt N < ‖hermMatrixOfUpper x i j‖} ⊆
      {x | ((N : ℝ) ^ ε₁ / Real.sqrt N) ^ (4 * q) ≤ ‖hermMatrixOfUpper x i j‖ ^ (4 * q)} :=
    fun x hx ↦ pow_le_pow_left₀ (div_nonneg (Real.rpow_nonneg hN_pos.le _) hsq_pos.le)
      (le_of_lt hx) (4 * q)
  have hint : Integrable (fun x ↦ ‖hermMatrixOfUpper x i j‖ ^ (4 * q)) ν :=
    (memLp_hermMatrixOfUpper μ hLp i j).integrable_norm_pow (by omega)
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all ν fun _ ↦ by positivity) hint
    (((N : ℝ) ^ ε₁ / Real.sqrt N) ^ (4 * q))
  have hle : ν.real {x | (N : ℝ) ^ ε₁ / Real.sqrt N < ‖hermMatrixOfUpper x i j‖} ≤
      (M / (Real.sqrt N) ^ (4 * q)) / ((N : ℝ) ^ ε₁ / Real.sqrt N) ^ (4 * q) := by
    refine (measureReal_mono hsub).trans ?_
    rw [le_div_iff₀ ht_pos]
    linarith [hmk, h4q]
  refine hle.trans_eq ?_
  rw [div_pow, div_div_div_cancel_right₀ (pow_ne_zero _ hsq_pos.ne'),
    ← Real.rpow_natCast ((N : ℝ) ^ ε₁), ← Real.rpow_mul hN_pos.le, div_eq_mul_inv,
    ← Real.rpow_neg hN_pos.le]
  congr 2; push_cast; ring

/-- Column squared-norm concentration bound on `Measure.pi μ`. -/
theorem measureReal_rowNormSq_gt_le {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q)
    (μ : BUpIdx N → Measure ℂ) [∀ e, IsProbabilityMeasure (μ e)]
    (hLp : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) ((4 * q : ℕ) : ℝ≥0∞) (μ e))
    {M c₂ : ℝ} (hM_ge : 1 ≤ M) (hc₂ : 0 ≤ c₂)
    (hM : ∀ e : BUpIdx N, ∫ w, ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ (4 * q) ∂(μ e) ≤ M)
    (hS_hi : ∀ a b : Fin N, wignerVarianceMatrix (Measure.pi μ) a b ≤ c₂ / N) (j : Fin N) :
    (Measure.pi μ).real {x | 1 < ‖∑ a : Fin N,
        ((‖hermMatrixOfUpper x a j‖ ^ 2 -
          wignerVarianceMatrix (Measure.pi μ) a j : ℝ) : ℂ)‖} ≤
      (2 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (M + c₂ ^ (2 * q))) * ((2 * q : ℝ) ^ (2 * q)) *
        (N : ℝ) ^ (-(q : ℝ)) := by
  set ν := Measure.pi μ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let ξ : Fin N → (BUpIdx N → ℂ) → ℂ := fun a x ↦
    ((‖hermMatrixOfUpper x a j‖ ^ 2 - wignerVarianceMatrix ν a j : ℝ) : ℂ)
  have hindep : iIndepFun ξ ν := by
    have h1 := (iIndepFun_eval_pi μ).precomp (g := fun a : Fin N ↦ upperIdxOfPair a j)
      (by
        intro a b hab
        dsimp only at hab
        rw [upperIdxOfPair_comm a j, upperIdxOfPair_comm b j] at hab
        exact upperIdxOfPair_injective_row j hab)
    have h2 := h1.comp
      (fun a w ↦ ((‖entryOfUpper a j w‖ ^ 2 - wignerVarianceMatrix ν a j : ℝ) : ℂ))
      (fun a ↦ Complex.measurable_ofReal.comp
        (((measurable_entryOfUpper a j).norm.pow_const 2).sub measurable_const))
    refine h2.congr fun a ↦ ae_of_all ν fun x ↦ ?_
    simp only [Function.comp_apply, ξ, hermMatrixOfUpper_eq_entryOfUpper]
  have hmean : ∀ a, ∫ x, ξ a x ∂ν = 0 := fun a ↦ by
    have hsq_int : Integrable (fun x ↦ ‖hermMatrixOfUpper x a j‖ ^ 2) ν := by
      have h2 : MemLp (fun x ↦ hermMatrixOfUpper x a j) (2 : ℝ≥0∞) ν :=
        (memLp_hermMatrixOfUpper μ hLp a j).mono_exponent (by
          have : (2 : ℕ) ≤ 4 * q := by omega
          exact_mod_cast this)
      exact h2.integrable_norm_pow two_ne_zero
    dsimp only [ξ]
    refine (integral_ofReal (𝕜 := ℂ) (f := fun x ↦ ‖hermMatrixOfUpper x a j‖ ^ 2 -
      wignerVarianceMatrix ν a j)).trans ?_
    rw [integral_sub hsq_int (integrable_const _), integral_const,
      Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
      ← wignerVarianceMatrix_def, sub_self]; simp
  have hLp_ξ : ∀ a, MemLp (ξ a) (2 * q) ν := fun a ↦ by
    simpa [ξ] using memLp_centered_normSq hq μ hLp a j
  have hM_ξ : ∀ a, ∫ x, ‖ξ a x‖ ^ (2 * q) ∂ν ≤
      (2 : ℝ) ^ (2 * q) * (M + c₂ ^ (2 * q)) / (N : ℝ) ^ (2 * q) :=
    fun a ↦ integral_norm_centered_normSq_pow_le hN hq μ hLp hM hS_hi a j
  have hlin := integral_norm_linearForm_pow_le hq (fun _ : Fin N ↦ (1 : ℂ)) hindep hmean hLp_ξ
    (by positivity) hM_ξ
  simp only [one_mul, norm_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hlin
  have hint_sum : Integrable (fun x ↦ ‖∑ a : Fin N, ξ a x‖ ^ (2 * q)) ν :=
    (memLp_finsetSum Finset.univ fun a _ ↦ by
      simpa using hLp_ξ a).integrable_norm_pow'
  have hsub : {x | 1 < ‖∑ a : Fin N, ξ a x‖} ⊆ {x | (1 : ℝ) ≤ ‖∑ a : Fin N, ξ a x‖ ^ (2 * q)} :=
    fun x hx ↦ by
      have h1 : (1 : ℝ) ^ (2 * q) ≤ ‖∑ a : Fin N, ξ a x‖ ^ (2 * q) :=
        pow_le_pow_left₀ zero_le_one (le_of_lt hx) (2 * q)
      simpa using h1
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all ν fun _ ↦ by positivity) hint_sum 1
  rw [one_mul] at hmk
  calc ν.real {x | 1 < ‖∑ a : Fin N, ξ a x‖}
      ≤ ν.real {x | 1 ≤ ‖∑ a : Fin N, ξ a x‖ ^ (2 * q)} := measureReal_mono hsub
    _ ≤ ∫ x, ‖∑ a : Fin N, ξ a x‖ ^ (2 * q) ∂ν := hmk
    _ ≤ (2 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (M + c₂ ^ (2 * q)) / (N : ℝ) ^ (2 * q)) *
          ((2 * q : ℝ) ^ (2 * q)) * (N : ℝ) ^ q := hlin
    _ = (2 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (M + c₂ ^ (2 * q))) * ((2 * q : ℝ) ^ (2 * q)) *
          (N : ℝ) ^ (-(q : ℝ)) := by
        rw [Real.rpow_neg hN_pos.le, Real.rpow_natCast,
          show (N : ℝ) ^ (2 * q) = (N : ℝ) ^ q * (N : ℝ) ^ q by rw [← pow_add]; congr 1; omega]
        field_simp [pow_ne_zero q hN_pos.ne']

/-- Unconditional scale-invariant tail bound for the diagonal quadratic fluctuation in row `i`. -/
theorem measureReal_diagQuad_gt_le {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q)
    (μ : BUpIdx N → Measure ℂ) [∀ e, IsProbabilityMeasure (μ e)]
    {z : ℂ} (hz : 0 < z.im)
    (hLp : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) ((4 * q : ℕ) : ℝ≥0∞) (μ e))
    {M c₂ : ℝ} (hM_ge : 1 ≤ M) (hc₂ : 0 ≤ c₂)
    (hM : ∀ e : BUpIdx N, ∫ w, ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ (4 * q) ∂(μ e) ≤ M)
    (hS_hi : ∀ a b : Fin N, wignerVarianceMatrix (Measure.pi μ) a b ≤ c₂ / N)
    (ε₁ : ℝ) (i : Fin N) :
    (Measure.pi μ).real {x | (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ *
        Real.sqrt (∑ a ∈ Finset.univ.erase i,
          ‖bMinRes (hermMatrixOfUpper x) {i} z a a‖ ^ 2) <
        ‖∑ a ∈ Finset.univ.erase i,
          ((‖hermMatrixOfUpper x i a‖ ^ 2 -
            wignerVarianceMatrix (Measure.pi μ) i a : ℝ) : ℂ) *
            bMinRes (hermMatrixOfUpper x) {i} z a a‖} ≤
      (2 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (M + c₂ ^ (2 * q))) * ((2 * q : ℝ) ^ (2 * q)) *
        (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁)) := by
  set ν := Measure.pi μ
  let F : (BUpIdx N → ℂ) → ℂ := fun x ↦
    ∑ a ∈ Finset.univ.erase i,
      ((‖hermMatrixOfUpper x i a‖ ^ 2 - wignerVarianceMatrix ν i a : ℝ) : ℂ) *
        bMinRes (hermMatrixOfUpper x) {i} z a a
  let D : (BUpIdx N → ℂ) → ℝ := fun x ↦
    Real.sqrt (∑ a ∈ Finset.univ.erase i, ‖bMinRes (hermMatrixOfUpper x) {i} z a a‖ ^ 2)
  let K0 : ℝ := (2 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (M + c₂ ^ (2 * q))) * ((2 * q : ℝ) ^ (2 * q))
  have hA (a b : Fin N) : Continuous (fun x : BUpIdx N → ℂ ↦ hermMatrixOfUpper x a b) :=
    continuous_hermMatrixOfUpper_apply a b
  have hG (a b : Fin N) :
      Continuous (fun x : BUpIdx N → ℂ ↦ bMinRes (hermMatrixOfUpper x) {i} z a b) :=
    continuous_minorRes_hermMatrixOfUpper_apply {i} hz a b
  have hF_cont : Continuous F := by dsimp only [F]; fun_prop
  have hD_cont : Continuous D := by dsimp only [D]; fun_prop
  -- Independence, mean zero, and moment bounds for row `i` squared entries under `y ~ ν`.
  let ξ : {a : Fin N // a ≠ i} → (BUpIdx N → ℂ) → ℂ := fun a y ↦
    ((‖hermMatrixOfUpper y i a.val‖ ^ 2 - wignerVarianceMatrix ν i a.val : ℝ) : ℂ)
  have hindep : iIndepFun ξ ν := by
    have h1 := (iIndepFun_eval_pi μ).precomp (g := fun a : {a : Fin N // a ≠ i} ↦
        upperIdxOfPair i a.val)
      (fun a b hab ↦ Subtype.ext (upperIdxOfPair_injective_row i hab))
    have h2 := h1.comp
      (fun a w ↦ ((‖entryOfUpper i a.val w‖ ^ 2 - wignerVarianceMatrix ν i a.val : ℝ) : ℂ))
      (fun a ↦ Complex.measurable_ofReal.comp
        (((measurable_entryOfUpper i a.val).norm.pow_const 2).sub measurable_const))
    refine h2.congr fun a ↦ ae_of_all ν fun y ↦ ?_
    simp only [Function.comp_apply, ξ, hermMatrixOfUpper_eq_entryOfUpper]
  have hmean : ∀ a, ∫ y, ξ a y ∂ν = 0 := fun a ↦ by
    have hsq_int : Integrable (fun y ↦ ‖hermMatrixOfUpper y i a.val‖ ^ 2) ν := by
      have h2 : MemLp (fun y ↦ hermMatrixOfUpper y i a.val) (2 : ℝ≥0∞) ν :=
        (memLp_hermMatrixOfUpper μ hLp i a.val).mono_exponent (by
          have : (2 : ℕ) ≤ 4 * q := by omega
          exact_mod_cast this)
      exact h2.integrable_norm_pow two_ne_zero
    dsimp only [ξ]
    refine (integral_ofReal (𝕜 := ℂ) (f := fun y ↦ ‖hermMatrixOfUpper y i a.val‖ ^ 2 -
      wignerVarianceMatrix ν i a.val)).trans ?_
    rw [integral_sub hsq_int (integrable_const _), integral_const,
      Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
      ← wignerVarianceMatrix_def, sub_self]; simp
  have hLp_ξ : ∀ a, MemLp (ξ a) (2 * q) ν := fun a ↦ by
    simpa [ξ] using memLp_centered_normSq hq μ hLp i a.val
  have hM_ξ : ∀ a, ∫ y, ‖ξ a y‖ ^ (2 * q) ∂ν ≤
      (2 : ℝ) ^ (2 * q) * (M + c₂ ^ (2 * q)) / (N : ℝ) ^ (2 * q) :=
    fun a ↦ integral_norm_centered_normSq_pow_le hN hq μ hLp hM hS_hi i a.val
  refine measureReal_ratio_gt_of_merge_bound hN (by positivity : 0 ≤ K0)
    (measurePreserving_mergeRow μ i) hF_cont.measurable hD_cont.measurable
    (fun _ ↦ Real.sqrt_nonneg _) (fun x hD0 ↦ ?_) (fun x ↦ ?_)
  · have hsum0 : ∑ a ∈ Finset.univ.erase i,
        ‖bMinRes (hermMatrixOfUpper x) {i} z a a‖ ^ 2 = 0 :=
      (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hD0
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 a ha
    rw [norm_eq_zero.mp (sq_eq_zero_iff.mp h1), mul_zero]
  · have hD_eq (y : BUpIdx N → ℂ) : D (mergeRow i x y) = D x := by
      dsimp only [D]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [minorRes_hermMatrixOfUpper_mergeRow_of_mem {i} z (Finset.mem_singleton_self i) x y]
    have hF_eq (y : BUpIdx N → ℂ) :
        F (mergeRow i x y) = ∑ a : {a : Fin N // a ≠ i},
          bMinRes (hermMatrixOfUpper x) {i} z a.val a.val * ξ a y := by
      dsimp only [F]
      rw [Finset.sum_subtype (Finset.univ.erase i) (p := fun a : Fin N ↦ a ≠ i)
        (fun a ↦ by simp)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [(hermMatrixOfUpper_mergeRow_row i x y a.val).1,
        minorRes_hermMatrixOfUpper_mergeRow_of_mem {i} z (Finset.mem_singleton_self i) x y,
        mul_comm]
    by_cases hD0 : D x = 0
    · have h0 : ∀ y, ENNReal.ofReal ((‖F (mergeRow i x y)‖ / D (mergeRow i x y)) ^ (2 * q)) = 0 :=
        fun y ↦ by rw [hD_eq y, hD0, div_zero, zero_pow (by omega), ENNReal.ofReal_zero]
      rw [lintegral_congr h0, lintegral_zero]
      exact bot_le
    · have hD_pos : 0 < D x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hD0)
      let coeff : {a : Fin N // a ≠ i} → ℂ := fun a ↦
        ((D x : ℂ)⁻¹) * bMinRes (hermMatrixOfUpper x) {i} z a.val a.val
      have hnorm_eq (y : BUpIdx N → ℂ) :
          (‖F (mergeRow i x y)‖ / D (mergeRow i x y)) ^ (2 * q) =
            ‖∑ a : {a : Fin N // a ≠ i}, coeff a * ξ a y‖ ^ (2 * q) := by
        rw [hD_eq y, hF_eq y]
        have hfact : ∑ a : {a : Fin N // a ≠ i}, coeff a * ξ a y =
            ((D x : ℂ)⁻¹) * ∑ a : {a : Fin N // a ≠ i},
              bMinRes (hermMatrixOfUpper x) {i} z a.val a.val * ξ a y := by
          simp only [coeff, mul_assoc, Finset.mul_sum]
        rw [hfact, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hD_pos.le, div_eq_inv_mul]
      have hsum_coeff : ∑ a : {a : Fin N // a ≠ i}, ‖coeff a‖ ^ 2 = 1 := by
        have hsq : D x ^ 2 = ∑ a : {a : Fin N // a ≠ i},
            ‖bMinRes (hermMatrixOfUpper x) {i} z a.val a.val‖ ^ 2 := by
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            Finset.sum_subtype (Finset.univ.erase i) (p := fun a : Fin N ↦ a ≠ i)
              (fun a ↦ by simp)]
        calc ∑ a : {a : Fin N // a ≠ i}, ‖coeff a‖ ^ 2
            = (D x ^ 2)⁻¹ * ∑ a : {a : Fin N // a ≠ i},
                ‖bMinRes (hermMatrixOfUpper x) {i} z a.val a.val‖ ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              simp only [coeff, norm_mul, mul_pow, norm_inv, Complex.norm_real,
                Real.norm_of_nonneg hD_pos.le, inv_pow]
          _ = (D x ^ 2)⁻¹ * D x ^ 2 := by rw [← hsq]
          _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hD_pos.ne')
      have hlin := integral_norm_linearForm_pow_le hq coeff hindep hmean hLp_ξ (by positivity) hM_ξ
      rw [hsum_coeff, one_pow, mul_one] at hlin
      have hint_y : Integrable
          (fun y ↦ ‖∑ a : {a : Fin N // a ≠ i}, coeff a * ξ a y‖ ^ (2 * q)) ν :=
        (memLp_finsetSum Finset.univ fun a _ ↦
          (by simpa using hLp_ξ a : MemLp (ξ a) ((2 * q : ℕ) : ℝ≥0∞) ν).const_mul
            (coeff a)).integrable_norm_pow'
      rw [lintegral_congr fun y ↦ congrArg ENNReal.ofReal (hnorm_eq y)]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all ν fun _ ↦ by positivity)]
      exact ENNReal.ofReal_le_ofReal (hlin.trans_eq (by dsimp only [K0]; ring))

/-- Unconditional scale-invariant tail bound for the off-diagonal quadratic form in row `i`. -/
theorem measureReal_offDiagQuad_gt_le {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q)
    (μ : BUpIdx N → Measure ℂ) [∀ e, IsProbabilityMeasure (μ e)]
    {z : ℂ} (hz : 0 < z.im)
    (hmean : ∀ e : BUpIdx N, ∫ w, w ∂(μ e) = 0)
    (hLp : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) ((4 * q : ℕ) : ℝ≥0∞) (μ e))
    {M : ℝ} (hM_ge : 1 ≤ M)
    (hM : ∀ e : BUpIdx N, ∫ w, ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ (4 * q) ∂(μ e) ≤ M)
    (ε₁ : ℝ) (i : Fin N) :
    (Measure.pi μ).real {x | (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ *
        Real.sqrt (∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
          ‖bMinRes (hermMatrixOfUpper x) {i} z a b‖ ^ 2) <
        ‖∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
          hermMatrixOfUpper x i a * bMinRes (hermMatrixOfUpper x) {i} z a b *
            hermMatrixOfUpper x b i‖} ≤
      (4 * q : ℝ) * M * ((4 * q : ℝ) ^ (4 * q)) * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁)) := by
  set ν := Measure.pi μ
  let F : (BUpIdx N → ℂ) → ℂ := fun x ↦
    ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
      hermMatrixOfUpper x i a * bMinRes (hermMatrixOfUpper x) {i} z a b * hermMatrixOfUpper x b i
  let D : (BUpIdx N → ℂ) → ℝ := fun x ↦
    Real.sqrt (∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
      ‖bMinRes (hermMatrixOfUpper x) {i} z a b‖ ^ 2)
  let K0 : ℝ := (4 * q : ℝ) * M * ((4 * q : ℝ) ^ (4 * q))
  have hA (a b : Fin N) : Continuous (fun x : BUpIdx N → ℂ ↦ hermMatrixOfUpper x a b) :=
    continuous_hermMatrixOfUpper_apply a b
  have hG (a b : Fin N) :
      Continuous (fun x : BUpIdx N → ℂ ↦ bMinRes (hermMatrixOfUpper x) {i} z a b) :=
    continuous_minorRes_hermMatrixOfUpper_apply {i} hz a b
  have hF_cont : Continuous F := by dsimp only [F]; fun_prop
  have hD_cont : Continuous D := by dsimp only [D]; fun_prop
  let ξ : {a : Fin N // a ≠ i} → (BUpIdx N → ℂ) → ℂ := fun a y ↦ hermMatrixOfUpper y a.val i
  have hindep : iIndepFun ξ ν := by
    have h1 := (iIndepFun_eval_pi μ).precomp (g := fun a : {a : Fin N // a ≠ i} ↦
        upperIdxOfPair a.val i)
      (fun a b hab ↦ by
        dsimp only at hab
        rw [upperIdxOfPair_comm a.val i, upperIdxOfPair_comm b.val i] at hab
        exact Subtype.ext (upperIdxOfPair_injective_row i hab))
    have h2 := h1.comp (fun a w ↦ entryOfUpper a.val i w) (fun a ↦ measurable_entryOfUpper a.val i)
    refine h2.congr fun a ↦ ae_of_all ν fun y ↦ ?_
    simp only [Function.comp_apply, ξ, hermMatrixOfUpper_eq_entryOfUpper]
  have hint1 : ∀ e : BUpIdx N, Integrable (fun w : ℂ ↦ w) (μ e) := fun e ↦
    ((hLp e).mono_exponent (by exact_mod_cast (by omega : (1 : ℕ) ≤ 4 * q))).integrable le_rfl
  have hmean_ξ : ∀ a, ∫ y, ξ a y ∂ν = 0 := fun a ↦
    integral_hermMatrixOfUpper_eq_zero μ hmean hint1 a.val i
  have hLp_ξ_nat : ∀ a, MemLp (ξ a) ((4 * q : ℕ) : ℝ≥0∞) ν := fun a ↦
    memLp_hermMatrixOfUpper μ hLp a.val i
  have hLp_ξ : ∀ a, MemLp (ξ a) (4 * q) ν := fun a ↦ by simpa using hLp_ξ_nat a
  have hM_ξ : ∀ a, ∫ y, ‖ξ a y‖ ^ (4 * q) ∂ν ≤ M / (N : ℝ) ^ (2 * q) := fun a ↦ by
    have h := integral_norm_hermMatrixOfUpper_pow_le hN (by omega : 1 ≤ 4 * q) μ hLp hM a.val i
    have hpow : (Real.sqrt N) ^ (4 * q) = (N : ℝ) ^ (2 * q) := by
      rw [show 4 * q = 2 * (2 * q) by ring, pow_mul, Real.sq_sqrt (Nat.cast_nonneg N)]
    rwa [hpow] at h
  have hpq : ((4 * q : ℕ) : ℝ≥0∞)⁻¹ + ((4 * q : ℕ) : ℝ≥0∞)⁻¹ = ((2 * q : ℕ) : ℝ≥0∞)⁻¹ := by
    have h4 : ((4 * q : ℕ) : ℝ≥0∞) = 2 * ((2 * q : ℕ) : ℝ≥0∞) := by
      rw [show 4 * q = 2 * (2 * q) by omega, Nat.cast_mul]; norm_num
    rw [h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  refine measureReal_ratio_gt_of_merge_bound hN (by positivity : 0 ≤ K0)
    (measurePreserving_mergeRow μ i) hF_cont.measurable hD_cont.measurable
    (fun _ ↦ Real.sqrt_nonneg _) (fun x hD0 ↦ ?_) (fun x ↦ ?_)
  · have hsum0 : ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
        ‖bMinRes (hermMatrixOfUpper x) {i} z a b‖ ^ 2 = 0 :=
      (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        sq_nonneg _)).mp hD0
    refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 a ha
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h1 b hb
    rw [norm_eq_zero.mp (sq_eq_zero_iff.mp h2), mul_zero, zero_mul]
  · have hD_eq (y : BUpIdx N → ℂ) : D (mergeRow i x y) = D x := by
      dsimp only [D]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [minorRes_hermMatrixOfUpper_mergeRow_of_mem {i} z (Finset.mem_singleton_self i) x y]
    by_cases hD0 : D x = 0
    · have h0 : ∀ y, ENNReal.ofReal ((‖F (mergeRow i x y)‖ / D (mergeRow i x y)) ^ (2 * q)) = 0 :=
        fun y ↦ by rw [hD_eq y, hD0, div_zero, zero_pow (by omega), ENNReal.ofReal_zero]
      rw [lintegral_congr h0, lintegral_zero]
      exact bot_le
    · have hD_pos : 0 < D x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hD0)
      let B : Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ := fun a b ↦
        ((D x : ℂ)⁻¹) * bMinRes (hermMatrixOfUpper x) {i} z a.val b.val
      have hF_eq (y : BUpIdx N → ℂ) :
          ((D x : ℂ)⁻¹) * F (mergeRow i x y) = offDiagQuadForm B ξ y := by
        rw [offDiagQuadForm_def]
        dsimp only [F]
        rw [Finset.mul_sum, Finset.sum_subtype (Finset.univ.erase i) (p := fun a : Fin N ↦ a ≠ i)
          (fun a ↦ by simp)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun b hb ↦ ⟨b, (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1⟩)
          (fun b hb ↦ Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp hb).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun b hb ↦ ⟨b.val, Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp hb).1 (Subtype.ext h),
              Finset.mem_erase.mpr ⟨b.property, Finset.mem_univ _⟩⟩, rfl⟩)
          fun b _ ↦ ?_
        rw [(hermMatrixOfUpper_mergeRow_row i x y a.val).1,
          (hermMatrixOfUpper_mergeRow_row i x y b).2,
          minorRes_hermMatrixOfUpper_mergeRow_of_mem {i} z (Finset.mem_singleton_self i) x y]
        have hst : star (hermMatrixOfUpper y a.val i) = hermMatrixOfUpper y i a.val := by
          simpa [Matrix.conjTranspose_apply] using
            congr_fun (congr_fun (isHermitian_hermMatrixOfUpper y) i) a.val
        dsimp only [B, ξ]
        rw [hst]; ring
      have hB_sq : ∑ a : {a : Fin N // a ≠ i}, ∑ b ∈ Finset.univ.erase a, ‖B a b‖ ^ 2 = 1 := by
        have hsum_eq : ∑ a : {a : Fin N // a ≠ i}, ∑ b ∈ Finset.univ.erase a,
            ‖bMinRes (hermMatrixOfUpper x) {i} z a.val b.val‖ ^ 2 = D x ^ 2 := by
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            Finset.sum_subtype (Finset.univ.erase i) (p := fun a : Fin N ↦ a ≠ i) (fun a ↦ by simp)]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          refine (Finset.sum_bij
            (fun b hb ↦ ⟨b, (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1⟩)
            (fun b hb ↦ Finset.mem_erase.mpr
              ⟨fun h ↦ (Finset.mem_erase.mp hb).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun b hb ↦ ⟨b.val, Finset.mem_erase.mpr
              ⟨fun h ↦ (Finset.mem_erase.mp hb).1 (Subtype.ext h),
                Finset.mem_erase.mpr ⟨b.property, Finset.mem_univ _⟩⟩, rfl⟩)
            (fun _ _ ↦ rfl)).symm
        calc ∑ a : {a : Fin N // a ≠ i}, ∑ b ∈ Finset.univ.erase a, ‖B a b‖ ^ 2
            = (D x ^ 2)⁻¹ * ∑ a : {a : Fin N // a ≠ i}, ∑ b ∈ Finset.univ.erase a,
                ‖bMinRes (hermMatrixOfUpper x) {i} z a.val b.val‖ ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              simp only [B, norm_mul, mul_pow, norm_inv, Complex.norm_real,
                Real.norm_of_nonneg hD_pos.le, inv_pow]
          _ = (D x ^ 2)⁻¹ * D x ^ 2 := by rw [hsum_eq]
          _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hD_pos.ne')
      have hquad := bulk_int_norm_offDiagQuad_pow_le hq B hindep hmean_ξ hLp_ξ
        (by positivity) hM_ξ
      rw [hB_sq, one_pow, mul_one] at hquad
      have hnorm_eq (y : BUpIdx N → ℂ) :
          (‖F (mergeRow i x y)‖ / D (mergeRow i x y)) ^ (2 * q) =
            ‖offDiagQuadForm B ξ y‖ ^ (2 * q) := by
        rw [hD_eq y, ← hF_eq y, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hD_pos.le, div_eq_inv_mul]
      have hint_y : Integrable (fun y ↦ ‖offDiagQuadForm B ξ y‖ ^ (2 * q)) ν := by
        have hLp_off : MemLp (offDiagQuadForm B ξ) ((2 * q : ℕ) : ℝ≥0∞) ν := by
          rw [show offDiagQuadForm B ξ =
              fun y ↦ ∑ a : {a : Fin N // a ≠ i}, ∑ b ∈ Finset.univ.erase a,
                B a b * (star (ξ a y) * ξ b y) from funext fun y ↦ by
            rw [offDiagQuadForm_def]
            exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring]
          refine memLp_finsetSum _ fun a _ ↦ memLp_finsetSum _ fun b _ ↦ ?_
          have hprod : MemLp (fun y ↦ star (ξ a y) * ξ b y) ((2 * q : ℕ) : ℝ≥0∞) ν :=
            MemLp.fun_mul (hpqr := ⟨hpq⟩) (hLp_ξ_nat a).star (hLp_ξ_nat b)
          exact hprod.const_mul (B a b)
        exact hLp_off.integrable_norm_pow'
      rw [lintegral_congr fun y ↦ congrArg ENNReal.ofReal (hnorm_eq y)]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all ν fun _ ↦ by positivity)]
      exact ENNReal.ofReal_le_ofReal (hquad.trans_eq (by dsimp only [K0]; ring))

/-- Unconditional scale-invariant tail bound for the off-diagonal bilinear form for `i ≠ j`. -/
theorem bulk_mReal_bilin_gt_le {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q)
    (μ : BUpIdx N → Measure ℂ) [∀ e, IsProbabilityMeasure (μ e)]
    {z : ℂ} (hz : 0 < z.im)
    (hmean : ∀ e : BUpIdx N, ∫ w, w ∂(μ e) = 0)
    (hLp : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) ((4 * q : ℕ) : ℝ≥0∞) (μ e))
    {M : ℝ} (hM_ge : 1 ≤ M)
    (hM : ∀ e : BUpIdx N, ∫ w, ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ (4 * q) ∂(μ e) ≤ M)
    (ε₁ : ℝ) {i j : Fin N} (hij : i ≠ j) :
    let Sij : Finset (Fin N) := insert j (insert i ∅)
    let Fij : Finset (Fin N) := Finset.univ.filter (fun a : Fin N ↦ a ∉ Sij)
    (Measure.pi μ).real {x | (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ *
        Real.sqrt (∑ a ∈ Fij, ∑ b ∈ Fij, ‖bMinRes (hermMatrixOfUpper x) Sij z a b‖ ^ 2) <
        ‖∑ a ∈ Fij, ∑ b ∈ Fij,
          hermMatrixOfUpper x i a * bMinRes (hermMatrixOfUpper x) Sij z a b *
            hermMatrixOfUpper x b j‖} ≤
      (4 * q : ℝ) * M * ((4 * q : ℝ) ^ (4 * q)) * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁)) := by
  intro Sij Fij
  set ν := Measure.pi μ
  let F : (BUpIdx N → ℂ) → ℂ := fun x ↦
    ∑ a ∈ Fij, ∑ b ∈ Fij,
      hermMatrixOfUpper x i a * bMinRes (hermMatrixOfUpper x) Sij z a b * hermMatrixOfUpper x b j
  let D : (BUpIdx N → ℂ) → ℝ := fun x ↦
    Real.sqrt (∑ a ∈ Fij, ∑ b ∈ Fij, ‖bMinRes (hermMatrixOfUpper x) Sij z a b‖ ^ 2)
  let K0 : ℝ := (4 * q : ℝ) * M * ((4 * q : ℝ) ^ (4 * q))
  have hA (a b : Fin N) : Continuous (fun x : BUpIdx N → ℂ ↦ hermMatrixOfUpper x a b) :=
    continuous_hermMatrixOfUpper_apply a b
  have hG (a b : Fin N) :
      Continuous (fun x : BUpIdx N → ℂ ↦ bMinRes (hermMatrixOfUpper x) Sij z a b) :=
    continuous_minorRes_hermMatrixOfUpper_apply Sij hz a b
  have hF_cont : Continuous F := by dsimp only [F]; fun_prop
  have hD_cont : Continuous D := by dsimp only [D]; fun_prop
  let Iij := {a : Fin N // a ≠ i ∧ a ≠ j}
  let ξ : Iij → (BUpIdx N → ℂ) → ℂ := fun a y ↦ hermMatrixOfUpper y a.val i
  let η : Iij → (BUpIdx N → ℂ) → ℂ := fun b y ↦ hermMatrixOfUpper y b.val j
  have hindep : iIndepFun (Sum.elim ξ η) ν := by
    have h1 := (iIndepFun_eval_pi μ).precomp (upperIdxOfPair_injective_twoRows hij)
    have h2 := h1.comp
      (fun s w ↦ match s with
        | Sum.inl a => entryOfUpper a.val i w
        | Sum.inr b => entryOfUpper b.val j w)
      (fun s ↦ by cases s with
        | inl a => exact measurable_entryOfUpper a.val i
        | inr b => exact measurable_entryOfUpper b.val j)
    refine h2.congr fun s ↦ ae_of_all ν fun y ↦ ?_
    cases s with
    | inl a => simp only [Function.comp_apply, Sum.elim_inl, ξ, hermMatrixOfUpper_eq_entryOfUpper]
    | inr b => simp only [Function.comp_apply, Sum.elim_inr, η, hermMatrixOfUpper_eq_entryOfUpper]
  have hint1 : ∀ e : BUpIdx N, Integrable (fun w : ℂ ↦ w) (μ e) := fun e ↦
    ((hLp e).mono_exponent (by exact_mod_cast (by omega : (1 : ℕ) ≤ 4 * q))).integrable le_rfl
  have hmean₁ : ∀ a, ∫ y, ξ a y ∂ν = 0 := fun a ↦
    integral_hermMatrixOfUpper_eq_zero μ hmean hint1 a.val i
  have hmean₂ : ∀ b, ∫ y, η b y ∂ν = 0 := fun b ↦
    integral_hermMatrixOfUpper_eq_zero μ hmean hint1 b.val j
  have hLp₁_nat : ∀ a, MemLp (ξ a) ((4 * q : ℕ) : ℝ≥0∞) ν := fun a ↦
    memLp_hermMatrixOfUpper μ hLp a.val i
  have hLp₂_nat : ∀ b, MemLp (η b) ((4 * q : ℕ) : ℝ≥0∞) ν := fun b ↦
    memLp_hermMatrixOfUpper μ hLp b.val j
  have hLp₁ : ∀ a, MemLp (ξ a) (4 * q) ν := fun a ↦ by simpa using hLp₁_nat a
  have hLp₂ : ∀ b, MemLp (η b) (4 * q) ν := fun b ↦ by simpa using hLp₂_nat b
  have hM₁ : ∀ a, ∫ y, ‖ξ a y‖ ^ (4 * q) ∂ν ≤ M / (N : ℝ) ^ (2 * q) := fun a ↦ by
    have h := integral_norm_hermMatrixOfUpper_pow_le hN (by omega : 1 ≤ 4 * q) μ hLp hM a.val i
    have hpow : (Real.sqrt N) ^ (4 * q) = (N : ℝ) ^ (2 * q) := by
      rw [show 4 * q = 2 * (2 * q) by ring, pow_mul, Real.sq_sqrt (Nat.cast_nonneg N)]
    rwa [hpow] at h
  have hM₂ : ∀ b, ∫ y, ‖η b y‖ ^ (4 * q) ∂ν ≤ M / (N : ℝ) ^ (2 * q) := fun b ↦ by
    have h := integral_norm_hermMatrixOfUpper_pow_le hN (by omega : 1 ≤ 4 * q) μ hLp hM b.val j
    have hpow : (Real.sqrt N) ^ (4 * q) = (N : ℝ) ^ (2 * q) := by
      rw [show 4 * q = 2 * (2 * q) by ring, pow_mul, Real.sq_sqrt (Nat.cast_nonneg N)]
    rwa [hpow] at h
  have hmem_Fij (a : Fin N) : a ∈ Fij ↔ a ≠ i ∧ a ≠ j := by
    simp only [Fij, Sij, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.notMem_empty, or_false, not_or]
    tauto
  have hpq : ((4 * q : ℕ) : ℝ≥0∞)⁻¹ + ((4 * q : ℕ) : ℝ≥0∞)⁻¹ = ((2 * q : ℕ) : ℝ≥0∞)⁻¹ := by
    have h4 : ((4 * q : ℕ) : ℝ≥0∞) = 2 * ((2 * q : ℕ) : ℝ≥0∞) := by
      rw [show 4 * q = 2 * (2 * q) by omega, Nat.cast_mul]; norm_num
    rw [h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  refine measureReal_ratio_gt_of_merge_bound hN (by positivity : 0 ≤ K0)
    (measurePreserving_mergeTwoRows μ i j) hF_cont.measurable hD_cont.measurable
    (fun _ ↦ Real.sqrt_nonneg _) (fun x hD0 ↦ ?_) (fun x ↦ ?_)
  · have hsum0 : ∑ a ∈ Fij, ∑ b ∈ Fij, ‖bMinRes (hermMatrixOfUpper x) Sij z a b‖ ^ 2 = 0 :=
      (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        sq_nonneg _)).mp hD0
    refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 a ha
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h1 b hb
    rw [norm_eq_zero.mp (sq_eq_zero_iff.mp h2), mul_zero, zero_mul]
  · have hiS : i ∈ Sij := by simp [Sij]
    have hjS : j ∈ Sij := by simp [Sij]
    have hD_eq (y : BUpIdx N → ℂ) : D (mergeTwoRows i j x y) = D x := by
      dsimp only [D]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [minorRes_hermMatrixOfUpper_mergeTwoRows_of_mem Sij z hiS hjS x y]
    by_cases hD0 : D x = 0
    · have h0 : ∀ y, ENNReal.ofReal ((‖F (mergeTwoRows i j x y)‖ /
          D (mergeTwoRows i j x y)) ^ (2 * q)) = 0 := fun y ↦ by
        rw [hD_eq y, hD0, div_zero, zero_pow (by omega), ENNReal.ofReal_zero]
      rw [lintegral_congr h0, lintegral_zero]
      exact bot_le
    · have hD_pos : 0 < D x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hD0)
      let B : Iij → Iij → ℂ := fun a b ↦
        ((D x : ℂ)⁻¹) * bMinRes (hermMatrixOfUpper x) Sij z a.val b.val
      have hF_eq (y : BUpIdx N → ℂ) :
          ((D x : ℂ)⁻¹) * F (mergeTwoRows i j x y) =
            ∑ a : Iij, ∑ b : Iij, star (ξ a y) * B a b * η b y := by
        dsimp only [F]
        rw [Finset.mul_sum, Finset.sum_subtype Fij hmem_Fij]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_subtype Fij hmem_Fij]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [(hermMatrixOfUpper_mergeTwoRows_rows i j x y a.val).1,
          (hermMatrixOfUpper_mergeTwoRows_rows i j x y b.val).2,
          minorRes_hermMatrixOfUpper_mergeTwoRows_of_mem Sij z hiS hjS x y]
        have hst : star (hermMatrixOfUpper y a.val i) = hermMatrixOfUpper y i a.val := by
          simpa [Matrix.conjTranspose_apply] using
            congr_fun (congr_fun (isHermitian_hermMatrixOfUpper y) i) a.val
        dsimp only [B, ξ, η]
        rw [hst]; ring
      have hB_sq : ∑ a : Iij, ∑ b : Iij, ‖B a b‖ ^ 2 = 1 := by
        have hsum_eq : ∑ a : Iij, ∑ b : Iij,
            ‖bMinRes (hermMatrixOfUpper x) Sij z a.val b.val‖ ^ 2 = D x ^ 2 := by
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            Finset.sum_subtype Fij hmem_Fij]
          refine Finset.sum_congr rfl fun a _ ↦
            (Finset.sum_subtype Fij hmem_Fij
              (fun b ↦ ‖bMinRes (hermMatrixOfUpper x) Sij z a.val b‖ ^ 2)).symm
        calc ∑ a : Iij, ∑ b : Iij, ‖B a b‖ ^ 2
            = (D x ^ 2)⁻¹ * ∑ a : Iij, ∑ b : Iij,
                ‖bMinRes (hermMatrixOfUpper x) Sij z a.val b.val‖ ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              simp only [B, norm_mul, mul_pow, norm_inv, Complex.norm_real,
                Real.norm_of_nonneg hD_pos.le, inv_pow]
          _ = (D x ^ 2)⁻¹ * D x ^ 2 := by rw [hsum_eq]
          _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hD_pos.ne')
      have hbil := integral_norm_bilinearForm_pow_le hq B hindep hmean₁ hmean₂ hLp₁ hLp₂
        (by positivity) hM₁ hM₂
      rw [hB_sq, one_pow, mul_one] at hbil
      have hnorm_eq (y : BUpIdx N → ℂ) :
          (‖F (mergeTwoRows i j x y)‖ / D (mergeTwoRows i j x y)) ^ (2 * q) =
            ‖∑ a : Iij, ∑ b : Iij, star (ξ a y) * B a b * η b y‖ ^ (2 * q) := by
        rw [hD_eq y, ← hF_eq y, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hD_pos.le, div_eq_inv_mul]
      have hint_y : Integrable
          (fun y ↦ ‖∑ a : Iij, ∑ b : Iij, star (ξ a y) * B a b * η b y‖ ^ (2 * q)) ν := by
        have hLp_bil : MemLp (fun y ↦ ∑ a : Iij, ∑ b : Iij, star (ξ a y) * B a b * η b y)
            ((2 * q : ℕ) : ℝ≥0∞) ν := by
          rw [show (fun y ↦ ∑ a : Iij, ∑ b : Iij, star (ξ a y) * B a b * η b y) =
              fun y ↦ ∑ a : Iij, ∑ b : Iij, B a b * (star (ξ a y) * η b y) from
            funext fun y ↦ Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring]
          refine memLp_finsetSum _ fun a _ ↦ memLp_finsetSum _ fun b _ ↦ ?_
          have hprod : MemLp (fun y ↦ star (ξ a y) * η b y) ((2 * q : ℕ) : ℝ≥0∞) ν :=
            MemLp.fun_mul (hpqr := ⟨hpq⟩) (hLp₁_nat a).star (hLp₂_nat b)
          exact hprod.const_mul (B a b)
        exact hLp_bil.integrable_norm_pow'
      rw [lintegral_congr fun y ↦ congrArg ENNReal.ofReal (hnorm_eq y)]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all ν fun _ ↦ by positivity)]
      exact ENNReal.ofReal_le_ofReal (hbil.trans_eq (by dsimp only [K0]; ring))

/-- Unconditional single-point large-deviation event at spectral parameter `z`, tolerance `ε₁`,
and variance matrix `S`. -/
def localLawLDEvent {N : ℕ} (z : ℂ) (ε₁ : ℝ) (S : Matrix (Fin N) (Fin N) ℝ) :
    Set (BUpIdx N → ℂ) :=
  {x |
    (∀ i j : Fin N, ‖hermMatrixOfUpper x i j‖ ≤ (N : ℝ) ^ ε₁ / Real.sqrt N) ∧
    (∀ j : Fin N, ‖∑ a : Fin N, ((‖hermMatrixOfUpper x a j‖ ^ 2 - S a j : ℝ) : ℂ)‖ ≤ 1) ∧
    (∀ i : Fin N,
      ‖∑ a ∈ Finset.univ.erase i,
        ((‖hermMatrixOfUpper x i a‖ ^ 2 - S i a : ℝ) : ℂ) *
          bMinRes (hermMatrixOfUpper x) {i} z a a‖ ≤
      (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ *
        Real.sqrt (∑ a ∈ Finset.univ.erase i,
          ‖bMinRes (hermMatrixOfUpper x) {i} z a a‖ ^ 2)) ∧
    (∀ i : Fin N,
      ‖∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
        hermMatrixOfUpper x i a * bMinRes (hermMatrixOfUpper x) {i} z a b *
          hermMatrixOfUpper x b i‖ ≤
      (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ *
        Real.sqrt (∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
          ‖bMinRes (hermMatrixOfUpper x) {i} z a b‖ ^ 2)) ∧
    (∀ i j : Fin N, i ≠ j →
      let Sij : Finset (Fin N) := insert j (insert i ∅)
      let Fij : Finset (Fin N) := Finset.univ.filter (fun a : Fin N ↦ a ∉ Sij)
      ‖∑ a ∈ Fij, ∑ b ∈ Fij,
        hermMatrixOfUpper x i a * bMinRes (hermMatrixOfUpper x) Sij z a b *
          hermMatrixOfUpper x b j‖ ≤
      (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ *
        Real.sqrt (∑ a ∈ Fij, ∑ b ∈ Fij, ‖bMinRes (hermMatrixOfUpper x) Sij z a b‖ ^ 2))}

/-- Membership characterization for `localLawLDEvent`. -/
theorem mem_localLawLDEvent_iff {N : ℕ} {z : ℂ} {ε₁ : ℝ} {S : Matrix (Fin N) (Fin N) ℝ}
    {x : BUpIdx N → ℂ} :
    x ∈ localLawLDEvent z ε₁ S ↔
      (∀ i j : Fin N, ‖hermMatrixOfUpper x i j‖ ≤ (N : ℝ) ^ ε₁ / Real.sqrt N) ∧
      (∀ j : Fin N, ‖∑ a : Fin N, ((‖hermMatrixOfUpper x a j‖ ^ 2 - S a j : ℝ) : ℂ)‖ ≤ 1) ∧
      (∀ i : Fin N,
        ‖∑ a ∈ Finset.univ.erase i,
          ((‖hermMatrixOfUpper x i a‖ ^ 2 - S i a : ℝ) : ℂ) *
            bMinRes (hermMatrixOfUpper x) {i} z a a‖ ≤
        (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ *
          Real.sqrt (∑ a ∈ Finset.univ.erase i,
            ‖bMinRes (hermMatrixOfUpper x) {i} z a a‖ ^ 2)) ∧
      (∀ i : Fin N,
        ‖∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
          hermMatrixOfUpper x i a * bMinRes (hermMatrixOfUpper x) {i} z a b *
            hermMatrixOfUpper x b i‖ ≤
        (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ *
          Real.sqrt (∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
            ‖bMinRes (hermMatrixOfUpper x) {i} z a b‖ ^ 2)) ∧
      (∀ i j : Fin N, i ≠ j →
        let Sij : Finset (Fin N) := insert j (insert i ∅)
        let Fij : Finset (Fin N) := Finset.univ.filter (fun a : Fin N ↦ a ∉ Sij)
        ‖∑ a ∈ Fij, ∑ b ∈ Fij,
          hermMatrixOfUpper x i a * bMinRes (hermMatrixOfUpper x) Sij z a b *
            hermMatrixOfUpper x b j‖ ≤
        (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ *
          Real.sqrt (∑ a ∈ Fij, ∑ b ∈ Fij, ‖bMinRes (hermMatrixOfUpper x) Sij z a b‖ ^ 2)) :=
  Iff.rfl

private lemma isClosed_setOf_forall {α : Type*} {ι : Sort*} [TopologicalSpace α] {p : ι → α → Prop}
    (h : ∀ i, IsClosed {x | p i x}) : IsClosed {x | ∀ i, p i x} := by
  have heq : (⋂ i, {x | p i x}) = {x | ∀ i, p i x} := by
    ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  exact heq ▸ isClosed_iInter h

/-- `localLawLDEvent z ε₁ S` is closed whenever `0 < z.im`. -/
theorem isClosed_localLawLDEvent {N : ℕ} {z : ℂ} (hz : 0 < z.im) (ε₁ : ℝ)
    (S : Matrix (Fin N) (Fin N) ℝ) :
    IsClosed (localLawLDEvent (N := N) z ε₁ S) := by
  have hA (a b : Fin N) : Continuous (fun x : BUpIdx N → ℂ ↦ hermMatrixOfUpper x a b) :=
    continuous_hermMatrixOfUpper_apply a b
  have hG (U : Finset (Fin N)) (a b : Fin N) :
      Continuous (fun x : BUpIdx N → ℂ ↦ bMinRes (hermMatrixOfUpper x) U z a b) :=
    continuous_minorRes_hermMatrixOfUpper_apply U hz a b
  have h1 : IsClosed {x : BUpIdx N → ℂ |
      ∀ i j : Fin N, ‖hermMatrixOfUpper x i j‖ ≤ (N : ℝ) ^ ε₁ / Real.sqrt N} :=
    isClosed_setOf_forall fun i ↦ isClosed_setOf_forall fun j ↦
      isClosed_le (hA i j).norm continuous_const
  have h2 : IsClosed {x : BUpIdx N → ℂ |
      ∀ j : Fin N, ‖∑ a : Fin N, ((‖hermMatrixOfUpper x a j‖ ^ 2 - S a j : ℝ) : ℂ)‖ ≤ 1} :=
    isClosed_setOf_forall fun j ↦ isClosed_le (by fun_prop) continuous_const
  have h3 : IsClosed {x : BUpIdx N → ℂ |
      ∀ i : Fin N,
        ‖∑ a ∈ Finset.univ.erase i,
          ((‖hermMatrixOfUpper x i a‖ ^ 2 - S i a : ℝ) : ℂ) *
            bMinRes (hermMatrixOfUpper x) {i} z a a‖ ≤
        (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ *
          Real.sqrt (∑ a ∈ Finset.univ.erase i,
            ‖bMinRes (hermMatrixOfUpper x) {i} z a a‖ ^ 2)} :=
    isClosed_setOf_forall fun i ↦ isClosed_le (by fun_prop) (by fun_prop)
  have h4 : IsClosed {x : BUpIdx N → ℂ |
      ∀ i : Fin N,
        ‖∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
          hermMatrixOfUpper x i a * bMinRes (hermMatrixOfUpper x) {i} z a b *
            hermMatrixOfUpper x b i‖ ≤
        (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ *
          Real.sqrt (∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
            ‖bMinRes (hermMatrixOfUpper x) {i} z a b‖ ^ 2)} :=
    isClosed_setOf_forall fun i ↦ isClosed_le (by fun_prop) (by fun_prop)
  have h5 : IsClosed {x : BUpIdx N → ℂ |
      ∀ i j : Fin N, i ≠ j →
        let Sij : Finset (Fin N) := insert j (insert i ∅)
        let Fij : Finset (Fin N) := Finset.univ.filter (fun a : Fin N ↦ a ∉ Sij)
        ‖∑ a ∈ Fij, ∑ b ∈ Fij,
          hermMatrixOfUpper x i a * bMinRes (hermMatrixOfUpper x) Sij z a b *
            hermMatrixOfUpper x b j‖ ≤
        (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ *
          Real.sqrt (∑ a ∈ Fij, ∑ b ∈ Fij, ‖bMinRes (hermMatrixOfUpper x) Sij z a b‖ ^ 2)} :=
    isClosed_setOf_forall fun i ↦ isClosed_setOf_forall fun j ↦ isClosed_setOf_forall fun _ ↦
      isClosed_le (by fun_prop) (by fun_prop)
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-- `localLawLDEvent z ε₁ S` is measurable whenever `0 < z.im`. -/
theorem measurableSet_localLawLDEvent {N : ℕ} {z : ℂ} (hz : 0 < z.im) (ε₁ : ℝ)
    (S : Matrix (Fin N) (Fin N) ℝ) :
    MeasurableSet (localLawLDEvent (N := N) z ε₁ S) :=
  (isClosed_localLawLDEvent hz ε₁ S).measurableSet

/-- Combined unconditional failure probability bound for `localLawLDEvent z ε₁ S`. -/
theorem measureReal_localLawLDEvent_compl_le {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q)
    (μ : BUpIdx N → Measure ℂ) [∀ e, IsProbabilityMeasure (μ e)]
    {z : ℂ} (hz : 0 < z.im)
    (hmean : ∀ e : BUpIdx N, ∫ w, w ∂(μ e) = 0)
    (hLp : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) ((4 * q : ℕ) : ℝ≥0∞) (μ e))
    {M c₂ : ℝ} (hM_ge : 1 ≤ M) (hc₂ : 0 ≤ c₂)
    (hM : ∀ e : BUpIdx N, ∫ w, ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ (4 * q) ∂(μ e) ≤ M)
    (hS_hi : ∀ a b : Fin N, wignerVarianceMatrix (Measure.pi μ) a b ≤ c₂ / N)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hε₁_half : ε₁ ≤ 1 / 2) :
    (Measure.pi μ).real (localLawLDEvent z ε₁ (wignerVarianceMatrix (Measure.pi μ)))ᶜ ≤
      5 * (N : ℝ) ^ 2 *
        ((4 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (M + c₂ ^ (2 * q))) * ((4 * q : ℝ) ^ (4 * q))) *
        (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁)) := by
  set ν := Measure.pi μ
  set S := wignerVarianceMatrix ν
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  let C0 : ℝ := (4 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (M + c₂ ^ (2 * q))) * ((4 * q : ℝ) ^ (4 * q))
  have hC0_nn : 0 ≤ C0 := by positivity
  have h1le_2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * q) := one_le_pow₀ (by norm_num)
  have h2q_le_4q : (2 * q : ℝ) ≤ 4 * q := by linarith
  have hpow_le : (2 * q : ℝ) ^ (2 * q) ≤ (4 * q : ℝ) ^ (4 * q) := by
    have h4q1 : (1 : ℝ) ≤ 4 * q := by
      have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
      linarith
    calc (2 * q : ℝ) ^ (2 * q)
        ≤ (4 * q : ℝ) ^ (2 * q) := pow_le_pow_left₀ (by positivity) h2q_le_4q _
      _ ≤ (4 * q : ℝ) ^ (4 * q) := pow_le_pow_right₀ h4q1 (by omega)
  have hM_le_C0 : M ≤ C0 := by
    have h4q1 : (1 : ℝ) ≤ 4 * q := by
      have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
      linarith
    have h4qp1 : (1 : ℝ) ≤ (4 * q : ℝ) ^ (4 * q) := one_le_pow₀ h4q1
    have hMc : M ≤ (2 : ℝ) ^ (2 * q) * (M + c₂ ^ (2 * q)) := by
      have : M ≤ M + c₂ ^ (2 * q) := le_add_of_nonneg_right (by positivity)
      exact this.trans (le_mul_of_one_le_left (by positivity) h1le_2pow)
    calc M ≤ (2 : ℝ) ^ (2 * q) * (M + c₂ ^ (2 * q)) := hMc
      _ = 1 * ((2 : ℝ) ^ (2 * q) * (M + c₂ ^ (2 * q))) * 1 := by ring
      _ ≤ (4 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (M + c₂ ^ (2 * q))) *
            ((4 * q : ℝ) ^ (4 * q)) := by gcongr
  have hA_le_C0 : (2 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (M + c₂ ^ (2 * q))) *
      ((2 * q : ℝ) ^ (2 * q)) ≤ C0 := by
    dsimp only [C0]; gcongr
  have hB_le_C0 : (4 * q : ℝ) * M * ((4 * q : ℝ) ^ (4 * q)) ≤ C0 := by
    have hMc : M ≤ (2 : ℝ) ^ (2 * q) * (M + c₂ ^ (2 * q)) := by
      have : M ≤ M + c₂ ^ (2 * q) := le_add_of_nonneg_right (by positivity)
      exact this.trans (le_mul_of_one_le_left (by positivity) h1le_2pow)
    dsimp only [C0]; gcongr
  have hrpow_4q : (N : ℝ) ^ (-(4 * (q : ℝ) * ε₁)) ≤ (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
  have hrpow_q : (N : ℝ) ^ (-(q : ℝ)) ≤ (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
  -- Express complement as union of the five families of bad events.
  let E1 (i j : Fin N) := {x : BUpIdx N → ℂ |
    (N : ℝ) ^ ε₁ / Real.sqrt N < ‖hermMatrixOfUpper x i j‖}
  let E2 (j : Fin N) := {x : BUpIdx N → ℂ |
    1 < ‖∑ a : Fin N, ((‖hermMatrixOfUpper x a j‖ ^ 2 - S a j : ℝ) : ℂ)‖}
  let E3 (i : Fin N) := {x : BUpIdx N → ℂ |
    (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ * Real.sqrt (∑ a ∈ Finset.univ.erase i,
      ‖bMinRes (hermMatrixOfUpper x) {i} z a a‖ ^ 2) <
    ‖∑ a ∈ Finset.univ.erase i, ((‖hermMatrixOfUpper x i a‖ ^ 2 - S i a : ℝ) : ℂ) *
      bMinRes (hermMatrixOfUpper x) {i} z a a‖}
  let E4 (i : Fin N) := {x : BUpIdx N → ℂ |
    (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ * Real.sqrt (∑ a ∈ Finset.univ.erase i,
      ∑ b ∈ (Finset.univ.erase i).erase a, ‖bMinRes (hermMatrixOfUpper x) {i} z a b‖ ^ 2) <
    ‖∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
      hermMatrixOfUpper x i a * bMinRes (hermMatrixOfUpper x) {i} z a b *
        hermMatrixOfUpper x b i‖}
  let E5 (i j : Fin N) := if i = j then (∅ : Set (BUpIdx N → ℂ)) else
    let Sij : Finset (Fin N) := insert j (insert i ∅)
    let Fij : Finset (Fin N) := Finset.univ.filter (fun a : Fin N ↦ a ∉ Sij)
    {x : BUpIdx N → ℂ |
      (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ * Real.sqrt (∑ a ∈ Fij, ∑ b ∈ Fij,
        ‖bMinRes (hermMatrixOfUpper x) Sij z a b‖ ^ 2) <
      ‖∑ a ∈ Fij, ∑ b ∈ Fij,
        hermMatrixOfUpper x i a * bMinRes (hermMatrixOfUpper x) Sij z a b *
          hermMatrixOfUpper x b j‖}
  have hsub : (localLawLDEvent z ε₁ S)ᶜ ⊆
      (⋃ p : Fin N × Fin N, E1 p.1 p.2) ∪
      (⋃ j : Fin N, E2 j) ∪
      (⋃ i : Fin N, E3 i) ∪
      (⋃ i : Fin N, E4 i) ∪
      (⋃ p : Fin N × Fin N, E5 p.1 p.2) := by
    intro x hx
    simp only [Set.mem_compl_iff, localLawLDEvent, Set.mem_ofPred_eq, not_and_or, not_forall,
      not_le] at hx
    rcases hx with ⟨i, j, h⟩ | ⟨j, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, j, hij, h⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨(i, j), h⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩))))
    · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, h⟩)))
    · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, h⟩))
    · refine Or.inr (Set.mem_iUnion.mpr ⟨(i, j), ?_⟩)
      simpa [E5, hij] using h
  have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hm1 : ν.real (⋃ p : Fin N × Fin N, E1 p.1 p.2) ≤
      (N : ℝ) ^ 2 * (C0 * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁))) := by
    calc ν.real (⋃ p : Fin N × Fin N, E1 p.1 p.2)
        ≤ ∑ p : Fin N × Fin N, ν.real (E1 p.1 p.2) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _p : Fin N × Fin N, (C0 * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁))) :=
          Finset.sum_le_sum fun p _ ↦
            (measureReal_entry_gt_le hN hq μ hLp hM ε₁ p.1 p.2).trans
              (mul_le_mul hM_le_C0 hrpow_4q (by positivity) hC0_nn)
      _ = (N : ℝ) ^ 2 * (C0 * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁))) := by
          simp [sq]
  have hm2 : ν.real (⋃ j : Fin N, E2 j) ≤
      (N : ℝ) ^ 2 * (C0 * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁))) := by
    calc ν.real (⋃ j : Fin N, E2 j)
        ≤ ∑ j : Fin N, ν.real (E2 j) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _j : Fin N, (C0 * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁))) :=
          Finset.sum_le_sum fun j _ ↦
            (measureReal_rowNormSq_gt_le hN hq μ hLp hM_ge hc₂ hM hS_hi j).trans
              (mul_le_mul hA_le_C0 hrpow_q (by positivity) hC0_nn)
      _ = (N : ℝ) * (C0 * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁))) := by simp
      _ ≤ (N : ℝ) ^ 2 * (C0 * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁))) := by gcongr
  have hm3 : ν.real (⋃ i : Fin N, E3 i) ≤
      (N : ℝ) ^ 2 * (C0 * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁))) := by
    calc ν.real (⋃ i : Fin N, E3 i)
        ≤ ∑ i : Fin N, ν.real (E3 i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin N, (C0 * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁))) :=
          Finset.sum_le_sum fun i _ ↦
            (measureReal_diagQuad_gt_le hN hq μ hz hLp hM_ge hc₂ hM hS_hi ε₁ i).trans
              (mul_le_mul_of_nonneg_right hA_le_C0 (by positivity))
      _ = (N : ℝ) * (C0 * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁))) := by simp
      _ ≤ (N : ℝ) ^ 2 * (C0 * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁))) := by gcongr
  have hm4 : ν.real (⋃ i : Fin N, E4 i) ≤
      (N : ℝ) ^ 2 * (C0 * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁))) := by
    calc ν.real (⋃ i : Fin N, E4 i)
        ≤ ∑ i : Fin N, ν.real (E4 i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin N, (C0 * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁))) :=
          Finset.sum_le_sum fun i _ ↦
            (measureReal_offDiagQuad_gt_le hN hq μ hz hmean hLp hM_ge hM ε₁ i).trans
              (mul_le_mul_of_nonneg_right hB_le_C0 (by positivity))
      _ = (N : ℝ) * (C0 * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁))) := by simp
      _ ≤ (N : ℝ) ^ 2 * (C0 * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁))) := by gcongr
  have hm5 : ν.real (⋃ p : Fin N × Fin N, E5 p.1 p.2) ≤
      (N : ℝ) ^ 2 * (C0 * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁))) := by
    calc ν.real (⋃ p : Fin N × Fin N, E5 p.1 p.2)
        ≤ ∑ p : Fin N × Fin N, ν.real (E5 p.1 p.2) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _p : Fin N × Fin N, (C0 * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁))) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          by_cases hp : p.1 = p.2
          · simp only [E5, hp, ↓reduceIte, measureReal_empty]; positivity
          · simp only [E5, hp, ↓reduceIte]
            exact (bulk_mReal_bilin_gt_le hN hq μ hz hmean hLp hM_ge hM ε₁ hp).trans
              (mul_le_mul_of_nonneg_right hB_le_C0 (by positivity))
      _ = (N : ℝ) ^ 2 * (C0 * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁))) := by simp [sq]
  have hunion : ν.real (localLawLDEvent z ε₁ S)ᶜ ≤
      ν.real (⋃ p : Fin N × Fin N, E1 p.1 p.2) + ν.real (⋃ j : Fin N, E2 j) +
      ν.real (⋃ i : Fin N, E3 i) + ν.real (⋃ i : Fin N, E4 i) +
      ν.real (⋃ p : Fin N × Fin N, E5 p.1 p.2) := by
    refine (measureReal_mono hsub).trans ?_
    have u1 := measureReal_union_le (μ := ν)
      ((⋃ p : Fin N × Fin N, E1 p.1 p.2) ∪ (⋃ j : Fin N, E2 j) ∪
        (⋃ i : Fin N, E3 i) ∪ (⋃ i : Fin N, E4 i)) (⋃ p : Fin N × Fin N, E5 p.1 p.2)
    have u2 := measureReal_union_le (μ := ν)
      ((⋃ p : Fin N × Fin N, E1 p.1 p.2) ∪ (⋃ j : Fin N, E2 j) ∪ (⋃ i : Fin N, E3 i))
      (⋃ i : Fin N, E4 i)
    have u3 := measureReal_union_le (μ := ν)
      ((⋃ p : Fin N × Fin N, E1 p.1 p.2) ∪ (⋃ j : Fin N, E2 j)) (⋃ i : Fin N, E3 i)
    have u4 := measureReal_union_le (μ := ν) (⋃ p : Fin N × Fin N, E1 p.1 p.2) (⋃ j : Fin N, E2 j)
    linarith
  calc ν.real (localLawLDEvent z ε₁ S)ᶜ
      ≤ 5 * ((N : ℝ) ^ 2 * (C0 * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁)))) := by linarith
    _ = 5 * (N : ℝ) ^ 2 * C0 * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁)) := by ring

end LargeDeviation

section ControlParameter

/-- Control parameter `Ψ_N(z) = N⁻¹/² + √(Im m_sc(z) / (N Im z)) + (N Im z)⁻¹`. -/
def localLawPsi (N : ℕ) (z : ℂ) : ℝ :=
  (Real.sqrt N)⁻¹ +
    Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) +
    ((N : ℝ) * z.im)⁻¹

/-- Definitional expansion of `ProbabilityTheory.localLawPsi`. -/
theorem localLawPsi_def (N : ℕ) (z : ℂ) :
    localLawPsi N z =
      (Real.sqrt N)⁻¹ +
        Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) +
        ((N : ℝ) * z.im)⁻¹ := (rfl)

/-- `localLawPsi N z` is nonnegative whenever `0 ≤ z.im`. -/
theorem localLawPsi_nonneg {N : ℕ} {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ localLawPsi N z := by
  rw [localLawPsi_def]; positivity

/-- `N⁻¹/² ≤ localLawPsi N z`. -/
theorem inv_sqrt_le_localLawPsi {N : ℕ} {z : ℂ} (hz : 0 ≤ z.im) :
    (Real.sqrt N)⁻¹ ≤ localLawPsi N z := by
  rw [localLawPsi_def]
  linarith [Real.sqrt_nonneg
      ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)),
    inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg N) hz)]

/-- `N⁻¹ ≤ localLawPsi N z` for `1 ≤ N`. -/
theorem inv_nat_le_localLawPsi {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : 0 ≤ z.im) :
    (N : ℝ)⁻¹ ≤ localLawPsi N z := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hsq : Real.sqrt N ≤ N := by
    have h := Real.sqrt_le_sqrt (show (N : ℝ) ≤ (N : ℝ) ^ 2 by nlinarith)
    rwa [Real.sqrt_sq hN_pos.le] at h
  exact (inv_anti₀ (Real.sqrt_pos.mpr hN_pos) hsq).trans (inv_sqrt_le_localLawPsi hz)

/-- `√(Im m_sc(z) / (N Im z)) ≤ localLawPsi N z`. -/
theorem sqrt_im_div_le_localLawPsi {N : ℕ} {z : ℂ} (hz : 0 ≤ z.im) :
    Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) ≤
      localLawPsi N z := by
  rw [localLawPsi_def]
  linarith [inv_nonneg.mpr (Real.sqrt_nonneg (N : ℝ)),
    inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg N) hz)]

/-- `(N Im z)⁻¹ ≤ localLawPsi N z`. -/
theorem inv_mul_im_le_localLawPsi {N : ℕ} {z : ℂ} :
    ((N : ℝ) * z.im)⁻¹ ≤ localLawPsi N z := by
  rw [localLawPsi_def]
  linarith [inv_nonneg.mpr (Real.sqrt_nonneg (N : ℝ)),
    Real.sqrt_nonneg ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im))]

end ControlParameter

end ProbabilityTheory
