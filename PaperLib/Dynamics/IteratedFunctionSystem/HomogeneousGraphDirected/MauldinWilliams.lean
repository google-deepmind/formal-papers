module

public import PaperLib.Dynamics.IteratedFunctionSystem.HomogeneousGraphDirected.Basic

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Bounded Walk-Hit Multiplicity and Mauldin–Williams Dimension Equality

This module develops bounded walk-hit multiplicity criteria for homogeneous graph-directed systems
and proves the Mauldin–Williams Hausdorff dimension equality:

1. **Bounded walk-hit multiplicity and lattice criteria**: `Dynamics.HasBoundedWalkHitMultiplicity`,
   `Dynamics.hasBoundedWalkHitMultiplicity_complex_gaussian`,
   `Dynamics.hasBoundedWalkHitMultiplicity_complex_gaussian_coDet`,
   `Dynamics.hasBoundedWalkHitMultiplicity_complex_gaussian_det_prod_coDet`, and
   `Dynamics.hasBoundedWalkHitMultiplicity_real_int`.
2. **Mauldin–Williams dimension lower bound, Perron integrality, and master theorems**:
   `Dynamics.le_dimH_stateLimitSet_of_isCommunicatingClass`,
   `Dynamics.one_le_and_isIntegral_perronRoot_of_isIrreducible`,
   `Dynamics.dimH_language_eq_of_isIrreducible`, and
   `Dynamics.exists_isIntegral_dimH_language_eq`.

## Main declarations

- `Dynamics.HasBoundedWalkHitMultiplicity`,
  `Dynamics.hasBoundedWalkHitMultiplicity_complex_gaussian`,
  `Dynamics.hasBoundedWalkHitMultiplicity_complex_gaussian_coDet`,
  `Dynamics.hasBoundedWalkHitMultiplicity_complex_gaussian_det_prod_coDet`,
  `Dynamics.hasBoundedWalkHitMultiplicity_real_int`.
- `Dynamics.le_dimH_stateLimitSet_of_isCommunicatingClass`,
  `Dynamics.one_le_and_isIntegral_perronRoot_of_isIrreducible`,
  `Dynamics.dimH_language_eq_of_isIrreducible`,
  `Dynamics.exists_isIntegral_dimH_language_eq`.

## Formalization notes

None.
-/

@[expose] public section

namespace Dynamics

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology Matrix

/-! ### 1. Bounded Walk-Hit Multiplicity and Lattice Criteria -/

section WalkHitMultiplicity

variable {A Q X : Type*}

/-- Bounded walk-hit multiplicity: there is a uniform bound `L : ℕ` such that for every starting
state `q₀ : Q`, step length `m : ℕ`, and target point `x : X`, at most `L` length-`m` walks from
`q₀` in `B` (measured via extended cardinality `Set.encard`) extend to an infinite word `w` with
`dist (homCodingMap Φ w) x ≤ r ^ m / r`. -/
def HasBoundedWalkHitMultiplicity [MetricSpace X] [Nonempty X]
    (Φ : A → X → X) (r : ℝ) (B : NBA A Q) : Prop :=
  ∃ L : ℕ, ∀ (q₀ : Q) (m : ℕ) (x : X),
    {walk : (Fin (m + 1) → Q) × (Fin m → A) |
      walk.1 0 = q₀ ∧
      (∀ k : Fin m, walk.1 k.succ ∈ B.step (walk.1 k.castSucc) (walk.2 k)) ∧
      ∃ w : ℕ → A, (∀ k : Fin m, w k = walk.2 k) ∧
        dist (homCodingMap Φ w) x ≤ r ^ m / r}.encard ≤ L

theorem hasBoundedWalkHitMultiplicity_def [MetricSpace X] [Nonempty X]
    (Φ : A → X → X) (r : ℝ) (B : NBA A Q) :
    HasBoundedWalkHitMultiplicity Φ r B =
      (∃ L : ℕ, ∀ (q₀ : Q) (m : ℕ) (x : X),
        {walk : (Fin (m + 1) → Q) × (Fin m → A) |
          walk.1 0 = q₀ ∧
          (∀ k : Fin m, walk.1 k.succ ∈ B.step (walk.1 k.castSucc) (walk.2 k)) ∧
          ∃ w : ℕ → A, (∀ k : Fin m, w k = walk.2 k) ∧
            dist (homCodingMap Φ w) x ≤ r ^ m / r}.encard ≤ L) :=
  rfl

@[simp, grind =]
theorem hasBoundedWalkHitMultiplicity_iff [MetricSpace X] [Nonempty X]
    {Φ : A → X → X} {r : ℝ} {B : NBA A Q} :
    HasBoundedWalkHitMultiplicity Φ r B ↔
      ∃ L : ℕ, ∀ (q₀ : Q) (m : ℕ) (x : X),
        {walk : (Fin (m + 1) → Q) × (Fin m → A) |
          walk.1 0 = q₀ ∧
          (∀ k : Fin m, walk.1 k.succ ∈ B.step (walk.1 k.castSucc) (walk.2 k)) ∧
          ∃ w : ℕ → A, (∀ k : Fin m, w k = walk.2 k) ∧
            dist (homCodingMap Φ w) x ≤ r ^ m / r}.encard ≤ L :=
  Iff.rfl

private lemma radixCoding_eq_div_add_tail {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    [Finite A] {β : 𝕜} (hβ : 1 < ‖β‖) (val : A → 𝕜) (w : ℕ → A) (m : ℕ) :
    β ^ m * homCodingMap (radixSimilarityBranch β val) w =
      (∑ k : Fin m, val (w k) * β ^ (m - 1 - (k : ℕ))) +
        homCodingMap (radixSimilarityBranch β val) (fun k ↦ w (m + k)) := by
  have hβpos : 0 < ‖β‖ := zero_lt_one.trans hβ
  have hr₀ : 0 < ‖β‖⁻¹ := inv_pos.mpr hβpos
  have hr₁ : ‖β‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hΦ := isContractingSimilarity_radixSimilarityBranch (A := A) hβ val
  rw [homCodingMap_shift hr₀ hr₁ hΦ m w, wordMap_radixSimilarityBranch_ofFn]
  set z := homCodingMap (radixSimilarityBranch β val) (fun k ↦ w (m + k))
  have hβne : β ≠ 0 := norm_ne_zero_iff.mp hβpos.ne'
  have hβm_ne : β ^ m ≠ 0 := pow_ne_zero m hβne
  have hsum : β ^ m * ∑ k ∈ Finset.range m, val (w k) / β ^ (k + 1) =
      ∑ k : Fin m, val (w k) * β ^ (m - 1 - (k : ℕ)) := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (k : ℕ) + 1 + (m - 1 - (k : ℕ)) = m := by omega
    have hpowm : β ^ m = β ^ ((k : ℕ) + 1) * β ^ (m - 1 - (k : ℕ)) := by
      rw [← pow_add, hk]
    calc β ^ m * (val (w k) / β ^ ((k : ℕ) + 1))
        = val (w k) * (β ^ ((k : ℕ) + 1) * β ^ (m - 1 - (k : ℕ)) / β ^ ((k : ℕ) + 1)) := by
            rw [hpowm]; ring
      _ = val (w k) * β ^ (m - 1 - (k : ℕ)) := by
            rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hβne)]
  calc β ^ m * (z / β ^ m + ∑ k ∈ Finset.range m, val (w k) / β ^ (k + 1))
      = β ^ m * (z / β ^ m) + β ^ m * ∑ k ∈ Finset.range m, val (w k) / β ^ (k + 1) :=
        mul_add _ _ _
    _ = z + ∑ k : Fin m, val (w k) * β ^ (m - 1 - (k : ℕ)) := by
        rw [mul_div_cancel₀ _ hβm_ne, hsum]
    _ = (∑ k : Fin m, val (w k) * β ^ (m - 1 - (k : ℕ))) + z := add_comm _ _

private lemma norm_homCodingMap_radixSimilarityBranch_le {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] [Finite A] {β : 𝕜} (hβ : 1 < ‖β‖) (val : A → 𝕜) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ w : ℕ → A, ‖homCodingMap (radixSimilarityBranch β val) w‖ ≤ R := by
  have hr₀ : 0 < ‖β‖⁻¹ := inv_pos.mpr (zero_lt_one.trans hβ)
  have hr₁ : ‖β‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hΦ := isContractingSimilarity_radixSimilarityBranch (A := A) hβ val
  obtain ⟨_, C, hC_nn, hC⟩ := tendsto_wordMap_ofFn hr₀ hr₁ hΦ (0 : 𝕜)
  refine ⟨C, hC_nn, fun w ↦ ?_⟩
  simpa [dist_zero_left] using hC w 0

private lemma hasBoundedWalkHitMultiplicity_of_fiber_bound [MetricSpace X]
    [Nonempty X] [Finite A] {Φ : A → X → X} {r : ℝ} (B : NBA A Q)
    {K M : ℕ}
    (hpath_bd : ∀ (q₀ : Q) (m : ℕ) (u : Fin m → A),
      {p : Fin (m + 1) → Q | p 0 = q₀ ∧
        ∀ k : Fin m, p k.succ ∈ B.step (p k.castSucc) (u k)}.encard ≤ K)
    (hword_bd : ∀ (m : ℕ) (x : X),
      {u : Fin m → A | ∃ w : ℕ → A, (∀ k : Fin m, w k = u k) ∧
        dist (homCodingMap Φ w) x ≤ r ^ m / r}.ncard ≤ M) :
    HasBoundedWalkHitMultiplicity Φ r B := by
  refine ⟨M * K, fun q₀ m x ↦ ?_⟩
  classical
  let W := {walk : (Fin (m + 1) → Q) × (Fin m → A) |
    walk.1 0 = q₀ ∧
    (∀ k : Fin m, walk.1 k.succ ∈ B.step (walk.1 k.castSucc) (walk.2 k)) ∧
    ∃ w : ℕ → A, (∀ k : Fin m, w k = walk.2 k) ∧
      dist (homCodingMap Φ w) x ≤ r ^ m / r}
  let U := {u : Fin m → A | ∃ w : ℕ → A, (∀ k : Fin m, w k = u k) ∧
    dist (homCodingMap Φ w) x ≤ r ^ m / r}
  let P : (Fin m → A) → Set (Fin (m + 1) → Q) := fun u ↦
    {p : Fin (m + 1) → Q | p 0 = q₀ ∧
      ∀ k : Fin m, p k.succ ∈ B.step (p k.castSucc) (u k)}
  have hUfin : U.Finite := Set.toFinite U
  have hPfin : ∀ u : Fin m → A, (P u).Finite :=
    fun u ↦ (Set.encard_le_coe_iff.mp (hpath_bd q₀ m u)).1
  have hPncard : ∀ u : Fin m → A, (P u).ncard ≤ K :=
    fun u ↦ Set.ncard_def _ ▸ ENat.toNat_le_of_le_natCast (hpath_bd q₀ m u)
  let F : Finset (Fin m → A) := hUfin.toFinset
  let piece : (Fin m → A) → Finset ((Fin (m + 1) → Q) × (Fin m → A)) :=
    fun u ↦ ((hPfin u).image fun p ↦ (p, u)).toFinset
  have hW_sub : W = ↑(F.biUnion piece) := by
    ext ⟨p, u⟩
    simp only [Finset.mem_coe, Finset.mem_biUnion, F, piece, Set.Finite.mem_toFinset, mem_image]
    constructor
    · intro hw
      exact ⟨u, hw.2.2, p, ⟨hw.1, hw.2.1⟩, rfl⟩
    · rintro ⟨u', hu', p', hp', hEq⟩
      rcases Prod.ext_iff.mp hEq with ⟨rfl, rfl⟩
      exact ⟨hp'.1, hp'.2, hu'⟩
  have hWfin : W.Finite := by
    rw [hW_sub]
    exact Finset.finite_toSet _
  have hW_ncard : W.ncard ≤ M * K := by
    rw [hW_sub, Set.ncard_coe_finset]
    calc (F.biUnion piece).card
        ≤ ∑ u ∈ F, (piece u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ F, K := Finset.sum_le_sum fun u _ ↦ by
          dsimp only [piece]
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
            Set.ncard_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)]
          exact hPncard u
      _ = F.card * K := by simp
      _ ≤ M * K := Nat.mul_le_mul_right K (by
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
          exact hword_bd m x)
  change W.encard ≤ (M * K : ℕ)
  exact hWfin.cast_ncard_eq ▸ Nat.cast_le.mpr hW_ncard

/-- **Complex Gaussian-integer radix criterion for bounded walk-hit multiplicity**:
if `β` and all digits `val d` are Gaussian integers (`a + b * i` with `a, b : ℤ`), `1 < ‖β‖`,
level-`m` weighted sums `u ↦ ∑ k, val (u k) * β ^ (m - 1 - k)` are injective for every `m`, and
at most `K` state sequences (via `Set.encard`) follow any finite word `u` from any `q₀`, then
`HasBoundedWalkHitMultiplicity (radixSimilarityBranch β val) (‖β‖⁻¹) B`. -/
theorem hasBoundedWalkHitMultiplicity_complex_gaussian [Finite A] (B : NBA A Q)
    {β : ℂ} (hβ : 1 < ‖β‖) (val : A → ℂ)
    (hβZ : ∃ a b : ℤ, β = (a : ℂ) + (b : ℂ) * Complex.I)
    (hvalZ : ∀ d : A, ∃ a b : ℤ, val d = (a : ℂ) + (b : ℂ) * Complex.I)
    (hinj : ∀ m : ℕ, Function.Injective fun u : Fin m → A ↦
      ∑ k : Fin m, val (u k) * β ^ (m - 1 - (k : ℕ)))
    (hmult : ∃ K : ℕ, ∀ (q₀ : Q) (m : ℕ) (u : Fin m → A),
      {p : Fin (m + 1) → Q | p 0 = q₀ ∧
        ∀ k : Fin m, p k.succ ∈ B.step (p k.castSucc) (u k)}.encard ≤ K) :
    HasBoundedWalkHitMultiplicity (radixSimilarityBranch β val) (‖β‖⁻¹) B := by
  classical
  obtain ⟨K, hK⟩ := hmult
  obtain ⟨aβ, bβ, hβ_eq⟩ := hβZ
  let βG : GaussianInt := ⟨aβ, bβ⟩
  have hβG : (βG : ℂ) = β := by simp [βG, GaussianInt.toComplex_def, hβ_eq]
  choose aval bval hval_eq using hvalZ
  let valG : A → GaussianInt := fun d ↦ ⟨aval d, bval d⟩
  have hvalG : ∀ d : A, (valG d : ℂ) = val d := fun d ↦ by
    simp [valG, GaussianInt.toComplex_def, hval_eq d]
  obtain ⟨R, hR_nn, hR⟩ := norm_homCodingMap_radixSimilarityBranch_le (A := A) hβ val
  let B₀ : ℝ := (R + ‖β‖) + 1
  have hB₀_pos : 0 < B₀ := by positivity
  let M₀ : ℤ := ⌈B₀⌉
  let box : Finset GaussianInt :=
    (Finset.Icc (-M₀) M₀ ×ˢ Finset.Icc (-M₀) M₀).map
      ⟨fun p ↦ (⟨p.1, p.2⟩ : GaussianInt), fun ⟨_, _⟩ ⟨_, _⟩ h ↦
        congrArg (fun z : GaussianInt ↦ (z.re, z.im)) h⟩
  refine hasBoundedWalkHitMultiplicity_of_fiber_bound B hK (M := box.card) fun m x ↦ ?_
  let S : (Fin m → A) → ℂ := fun u ↦ ∑ k : Fin m, val (u k) * β ^ (m - 1 - (k : ℕ))
  let SG : (Fin m → A) → GaussianInt :=
    fun u ↦ ∑ k : Fin m, valG (u k) * βG ^ (m - 1 - (k : ℕ))
  have hSG_coe : ∀ u : Fin m → A, (SG u : ℂ) = S u := fun u ↦ by
    dsimp [SG, S]
    simp only [map_sum, map_mul, map_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show GaussianInt.toComplex (valG (u k)) = val (u k) from hvalG (u k),
      show GaussianInt.toComplex βG = β from hβG]
  let c : ℂ := β ^ m * x
  let bC : GaussianInt := ⟨⌊c.re + 1 / 2⌋, ⌊c.im + 1 / 2⌋⟩
  have hsub_bd : ∀ u ∈ {u : Fin m → A | ∃ w : ℕ → A, (∀ k : Fin m, w k = u k) ∧
      dist (homCodingMap (radixSimilarityBranch β val) w) x ≤ (‖β‖⁻¹) ^ m / ‖β‖⁻¹},
      SG u - bC ∈ box := by
    rintro u ⟨w, hw, hdist⟩
    have hS_eq : S u = ∑ k : Fin m, val (w k) * β ^ (m - 1 - (k : ℕ)) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hw k]
    have hrad := radixCoding_eq_div_add_tail hβ val w m
    set z := homCodingMap (radixSimilarityBranch β val) (fun k ↦ w (m + k))
    have hnorm_diff : ‖S u - c‖ ≤ ‖β‖ + R := by
      have hdiff_eq :
          S u - c = β ^ m * (homCodingMap (radixSimilarityBranch β val) w - x) - z := by
        dsimp [c]
        rw [hS_eq]
        linear_combination -hrad
      have hβm_dist : ‖β ^ m * (homCodingMap (radixSimilarityBranch β val) w - x)‖ ≤ ‖β‖ := by
        rw [norm_mul, norm_pow, ← dist_eq_norm]
        have hβ_pos : 0 < ‖β‖ := zero_lt_one.trans hβ
        have hdist' : dist (homCodingMap (radixSimilarityBranch β val) w) x ≤
            ‖β‖ * (‖β‖⁻¹) ^ m := by
          simpa [div_eq_mul_inv, inv_inv, mul_comm] using hdist
        calc ‖β‖ ^ m * dist (homCodingMap (radixSimilarityBranch β val) w) x
            ≤ ‖β‖ ^ m * (‖β‖ * (‖β‖⁻¹) ^ m) :=
              mul_le_mul_of_nonneg_left hdist' (pow_nonneg hβ_pos.le m)
          _ = ‖β‖ := by
              rw [inv_pow]
              field_simp [hβ_pos.ne']
      calc ‖S u - c‖
          = ‖β ^ m * (homCodingMap (radixSimilarityBranch β val) w - x) - z‖ := by
              rw [hdiff_eq]
        _ ≤ ‖β ^ m * (homCodingMap (radixSimilarityBranch β val) w - x)‖ + ‖z‖ :=
              norm_sub_le _ _
        _ ≤ ‖β‖ + R := add_le_add hβm_dist (hR _)
    have hc_round : ‖c - (bC : ℂ)‖ ≤ 1 := by
      have hre : |c.re - (bC : ℂ).re| ≤ 1 / 2 := by
        have h1 : (bC : ℂ).re = (⌊c.re + 1 / 2⌋ : ℝ) := by simp [bC, GaussianInt.toComplex_def]
        rw [h1, abs_sub_le_iff]
        have hfl1 := Int.floor_le (c.re + 1 / 2)
        have hfl2 := Int.lt_floor_add_one (c.re + 1 / 2)
        constructor <;> linarith
      have him : |c.im - (bC : ℂ).im| ≤ 1 / 2 := by
        have h1 : (bC : ℂ).im = (⌊c.im + 1 / 2⌋ : ℝ) := by simp [bC, GaussianInt.toComplex_def]
        rw [h1, abs_sub_le_iff]
        have hfl1 := Int.floor_le (c.im + 1 / 2)
        have hfl2 := Int.lt_floor_add_one (c.im + 1 / 2)
        constructor <;> linarith
      have hsq : ‖c - (bC : ℂ)‖ ^ 2 ≤ 1 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        have h1 : (c.re - (bC : ℂ).re) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq.mpr (by simpa using hre)
        have h2 : (c.im - (bC : ℂ).im) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq.mpr (by simpa using him)
        change (c.re - (bC : ℂ).re) * (c.re - (bC : ℂ).re) +
            (c.im - (bC : ℂ).im) * (c.im - (bC : ℂ).im) ≤ 1 ^ 2
        rw [← sq, ← sq]
        linarith
      nlinarith [norm_nonneg (c - (bC : ℂ))]
    have hnormG : ‖((SG u - bC : GaussianInt) : ℂ)‖ ≤ B₀ := by
      rw [GaussianInt.toComplex_sub, hSG_coe]
      calc ‖S u - (bC : ℂ)‖
          = ‖(S u - c) + (c - (bC : ℂ))‖ := by ring_nf
        _ ≤ ‖S u - c‖ + ‖c - (bC : ℂ)‖ := norm_add_le _ _
        _ ≤ (‖β‖ + R) + 1 := add_le_add hnorm_diff hc_round
        _ = B₀ := by dsimp [B₀]; ring
    have hre_coe : ((SG u - bC : GaussianInt) : ℂ).re = (((SG u - bC).re : ℤ) : ℝ) := by
      rw [GaussianInt.toComplex_def]
      simp
    have him_coe : ((SG u - bC : GaussianInt) : ℂ).im = (((SG u - bC).im : ℤ) : ℝ) := by
      rw [GaussianInt.toComplex_def]
      simp
    have hre_le : |(SG u - bC).re| ≤ M₀ := by
      have habs : |((SG u - bC : GaussianInt) : ℂ).re| ≤ (M₀ : ℝ) :=
        (Complex.abs_re_le_norm _).trans (hnormG.trans (Int.le_ceil B₀))
      rw [hre_coe] at habs
      exact_mod_cast habs
    have him_le : |(SG u - bC).im| ≤ M₀ := by
      have habs : |((SG u - bC : GaussianInt) : ℂ).im| ≤ (M₀ : ℝ) :=
        (Complex.abs_im_le_norm _).trans (hnormG.trans (Int.le_ceil B₀))
      rw [him_coe] at habs
      exact_mod_cast habs
    simp only [box, Finset.mem_map, Finset.mem_product, Finset.mem_Icc]
    refine ⟨((SG u - bC).re, (SG u - bC).im), ⟨abs_le.mp hre_le, abs_le.mp him_le⟩, ?_⟩
    cases SG u - bC; rfl
  have hinj_sub : Function.Injective (fun u : Fin m → A ↦ SG u - bC) := by
    intro u₁ u₂ h
    have heq : SG u₁ = SG u₂ := sub_left_injective h
    have hC : S u₁ = S u₂ := by
      rw [← hSG_coe u₁, ← hSG_coe u₂, heq]
    exact hinj m hC
  calc {u : Fin m → A | ∃ w : ℕ → A, (∀ k : Fin m, w k = u k) ∧
        dist (homCodingMap (radixSimilarityBranch β val) w) x ≤ (‖β‖⁻¹) ^ m / ‖β‖⁻¹}.ncard
      ≤ ((box : Set GaussianInt)).ncard :=
        Set.ncard_le_ncard_of_injOn (fun u ↦ SG u - bC) hsub_bd
          (fun _ _ _ _ h ↦ hinj_sub h) (Set.toFinite _)
    _ = box.card := Set.ncard_coe_finset box

/-- Co-deterministic specialization of `hasBoundedWalkHitMultiplicity_complex_gaussian` over a
finite state type `Q`: under co-determinism, at most `Fintype.card Q` state sequences follow any
finite word `u` from `q₀`. -/
theorem hasBoundedWalkHitMultiplicity_complex_gaussian_coDet [Finite A] [Finite Q]
    {B : NBA A Q} (hco : B.IsCoDeterministic) {β : ℂ} (hβ : 1 < ‖β‖) (val : A → ℂ)
    (hβZ : ∃ a b : ℤ, β = (a : ℂ) + (b : ℂ) * Complex.I)
    (hvalZ : ∀ d : A, ∃ a b : ℤ, val d = (a : ℂ) + (b : ℂ) * Complex.I)
    (hinj : ∀ m : ℕ, Function.Injective fun u : Fin m → A ↦
      ∑ k : Fin m, val (u k) * β ^ (m - 1 - (k : ℕ))) :
    HasBoundedWalkHitMultiplicity (radixSimilarityBranch β val) (‖β‖⁻¹) B := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  refine hasBoundedWalkHitMultiplicity_complex_gaussian B hβ val hβZ hvalZ hinj ?_
  refine ⟨Fintype.card Q, fun q₀ m u ↦ ?_⟩
  let S := {p : Fin (m + 1) → Q | p 0 = q₀ ∧
    ∀ k : Fin m, p k.succ ∈ B.step (p k.castSucc) (u k)}
  let endQ : (Fin (m + 1) → Q) → Q := fun p ↦ p (Fin.last m)
  have hinj_end : Set.InjOn endQ S := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    have hsub := hco.finSeq_subsingleton (List.ofFn u) (endQ p₂)
    let f₁ : Fin ((List.ofFn u).length + 1) → Q := p₁ ∘ Fin.cast (by simp)
    let f₂ : Fin ((List.ofFn u).length + 1) → Q := p₂ ∘ Fin.cast (by simp)
    have hf₁ : f₁ ∈ {p : Fin ((List.ofFn u).length + 1) → Q |
        p (Fin.last (List.ofFn u).length) = endQ p₂ ∧
        ∀ k : Fin (List.ofFn u).length,
          p k.succ ∈ B.step (p k.castSucc) ((List.ofFn u).get k)} := by
      refine ⟨by simpa [f₁, endQ] using heq, fun k ↦ ?_⟩
      have hk := hp₁.2 ⟨k.val, by simpa using k.isLt⟩
      dsimp only [f₁, Function.comp_apply]
      rw [show (Fin.cast (by simp : (List.ofFn u).length + 1 = m + 1) k.castSucc) =
          (⟨k.val, by simpa using k.isLt⟩ : Fin m).castSucc from Fin.ext rfl,
        show (List.ofFn u).get k = u ⟨k.val, by simpa using k.isLt⟩ by simp [List.get_eq_getElem],
        show (Fin.cast (by simp : (List.ofFn u).length + 1 = m + 1) k.succ) =
          (⟨k.val, by simpa using k.isLt⟩ : Fin m).succ from Fin.ext rfl]
      exact hk
    have hf₂ : f₂ ∈ {p : Fin ((List.ofFn u).length + 1) → Q |
        p (Fin.last (List.ofFn u).length) = endQ p₂ ∧
        ∀ k : Fin (List.ofFn u).length,
          p k.succ ∈ B.step (p k.castSucc) ((List.ofFn u).get k)} := by
      refine ⟨by simp [f₂, endQ], fun k ↦ ?_⟩
      have hk := hp₂.2 ⟨k.val, by simpa using k.isLt⟩
      dsimp only [f₂, Function.comp_apply]
      rw [show (Fin.cast (by simp : (List.ofFn u).length + 1 = m + 1) k.castSucc) =
          (⟨k.val, by simpa using k.isLt⟩ : Fin m).castSucc from Fin.ext rfl,
        show (List.ofFn u).get k = u ⟨k.val, by simpa using k.isLt⟩ by simp [List.get_eq_getElem],
        show (Fin.cast (by simp : (List.ofFn u).length + 1 = m + 1) k.succ) =
          (⟨k.val, by simpa using k.isLt⟩ : Fin m).succ from Fin.ext rfl]
      exact hk
    have hfeq := hsub hf₁ hf₂
    ext i
    simpa [f₁, f₂] using congrFun hfeq (Fin.cast (by simp) i)
  have hS_ncard : S.ncard ≤ Fintype.card Q := calc
    S.ncard = (endQ '' S).ncard := hinj_end.ncard_image.symm
    _ ≤ (Set.univ : Set Q).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Fintype.card Q := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  exact (Set.toFinite S).cast_ncard_eq ▸ Nat.cast_le.mpr hS_ncard

/-- Deterministic-product-co-deterministic specialization of
`hasBoundedWalkHitMultiplicity_complex_gaussian`: for `B₁.prod B₂` where `B₁` has deterministic
transitions and `B₂` is co-deterministic with `[Finite Q₂]`, walk multiplicity per word is
bounded by `Nat.card Q₂` via `NBA.prod_finSeq_ncard_le_of_det_coDet`. -/
theorem hasBoundedWalkHitMultiplicity_complex_gaussian_det_prod_coDet {Q₁ Q₂ : Type*}
    [Finite A] [Finite Q₂] {B₁ : NBA A Q₁} {B₂ : NBA A Q₂}
    (hdet : B₁.HasDeterministicTransitions) (hco : B₂.IsCoDeterministic)
    {β : ℂ} (hβ : 1 < ‖β‖) (val : A → ℂ)
    (hβZ : ∃ a b : ℤ, β = (a : ℂ) + (b : ℂ) * Complex.I)
    (hvalZ : ∀ d : A, ∃ a b : ℤ, val d = (a : ℂ) + (b : ℂ) * Complex.I)
    (hinj : ∀ m : ℕ, Function.Injective fun u : Fin m → A ↦
      ∑ k : Fin m, val (u k) * β ^ (m - 1 - (k : ℕ))) :
    HasBoundedWalkHitMultiplicity (radixSimilarityBranch β val) (‖β‖⁻¹) (B₁.prod B₂) := by
  classical
  have : Fintype Q₂ := Fintype.ofFinite Q₂
  refine hasBoundedWalkHitMultiplicity_complex_gaussian (B₁.prod B₂) hβ val hβZ hvalZ hinj ?_
  refine ⟨Fintype.card Q₂, fun q₀ m u ↦ ?_⟩
  have hle := NBA.prod_finSeq_ncard_le_of_det_coDet hdet hco q₀ (List.ofFn u)
  let S := {p : Fin (m + 1) → Q₁ × Q₂ | p 0 = q₀ ∧
    ∀ k : Fin m, p k.succ ∈ (B₁.prod B₂).step (p k.castSucc) (u k)}
  let T := {p : Fin ((List.ofFn u).length + 1) → Q₁ × Q₂ | p 0 = q₀ ∧
    ∀ k : Fin (List.ofFn u).length,
      p k.succ ∈ (B₁.prod B₂).step (p k.castSucc) ((List.ofFn u).get k)}
  let mapS : (Fin (m + 1) → Q₁ × Q₂) → (Fin ((List.ofFn u).length + 1) → Q₁ × Q₂) :=
    fun p i ↦ p (Fin.cast (by simp) i)
  have hsub : mapS '' S ⊆ T := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨by simpa [mapS] using hp.1, fun k ↦ ?_⟩
    have hk := hp.2 ⟨k.val, by simpa using k.isLt⟩
    dsimp only [mapS]
    rw [show (Fin.cast (by simp : (List.ofFn u).length + 1 = m + 1) k.castSucc) =
        (⟨k.val, by simpa using k.isLt⟩ : Fin m).castSucc from Fin.ext rfl,
      show (List.ofFn u).get k = u ⟨k.val, by simpa using k.isLt⟩ by simp [List.get_eq_getElem],
      show (Fin.cast (by simp : (List.ofFn u).length + 1 = m + 1) k.succ) =
        (⟨k.val, by simpa using k.isLt⟩ : Fin m).succ from Fin.ext rfl]
    exact hk
  have hinj_map : Function.Injective mapS := fun p₁ p₂ h ↦ by
    ext i
    · simpa [mapS] using congrArg Prod.fst (congrFun h (Fin.cast (by simp) i))
    · simpa [mapS] using congrArg Prod.snd (congrFun h (Fin.cast (by simp) i))
  have hTfin : T.Finite := by
    let endSnd : (Fin ((List.ofFn u).length + 1) → Q₁ × Q₂) → Q₂ :=
      fun p ↦ (p (Fin.last (List.ofFn u).length)).2
    have hinjT : Set.InjOn endSnd T := fun p₁ hp₁ p₂ hp₂ heq ↦
      NBA.prod_finSeq_subsingleton_of_det_coDet hdet hco q₀ (endSnd p₂) (List.ofFn u)
        ⟨hp₁.1, heq, hp₁.2⟩ ⟨hp₂.1, rfl, hp₂.2⟩
    exact (Set.toFinite (endSnd '' T)).of_finite_image hinjT
  have hSfin : S.Finite := (hTfin.subset hsub).of_finite_image hinj_map.injOn
  have hS_ncard : S.ncard ≤ Fintype.card Q₂ := calc
    S.ncard = (mapS '' S).ncard := (Set.ncard_image_of_injective S hinj_map).symm
    _ ≤ T.ncard := Set.ncard_le_ncard hsub hTfin
    _ ≤ Fintype.card Q₂ := hle
  exact hSfin.cast_ncard_eq ▸ Nat.cast_le.mpr hS_ncard

/-- **Real integer radix criterion for bounded walk-hit multiplicity**:
if `β : ℝ` (`1 < |β|`) and all digits `val d : ℝ` are integers, level-`m` weighted sums
`u ↦ ∑ k, val (u k) * β ^ (m - 1 - k)` are injective for every `m`, and at most `K` state
sequences (via `Set.encard`) follow any finite word `u` from any `q₀`, then
`HasBoundedWalkHitMultiplicity (radixSimilarityBranch β val) (|β|⁻¹) B`. -/
theorem hasBoundedWalkHitMultiplicity_real_int [Finite A] (B : NBA A Q)
    {β : ℝ} (hβ : 1 < |β|) (val : A → ℝ)
    (hβZ : ∃ b : ℤ, β = b) (hvalZ : ∀ d : A, ∃ a : ℤ, val d = a)
    (hinj : ∀ m : ℕ, Function.Injective fun u : Fin m → A ↦
      ∑ k : Fin m, val (u k) * β ^ (m - 1 - (k : ℕ)))
    (hmult : ∃ K : ℕ, ∀ (q₀ : Q) (m : ℕ) (u : Fin m → A),
      {p : Fin (m + 1) → Q | p 0 = q₀ ∧
        ∀ k : Fin m, p k.succ ∈ B.step (p k.castSucc) (u k)}.encard ≤ K) :
    HasBoundedWalkHitMultiplicity (radixSimilarityBranch β val) (|β|⁻¹) B := by
  classical
  have hβ_norm : (1 : ℝ) < ‖β‖ := by simpa [Real.norm_eq_abs] using hβ
  obtain ⟨K, hK⟩ := hmult
  obtain ⟨bZ, hbZ⟩ := hβZ
  choose aZ haZ using hvalZ
  obtain ⟨R, hR_nn, hR⟩ := norm_homCodingMap_radixSimilarityBranch_le (A := A) hβ_norm val
  let B₀ : ℝ := (R + |β|) + 1
  have hB₀_pos : 0 < B₀ := by positivity
  let M₀ : ℤ := ⌈B₀⌉
  let box : Finset ℤ := Finset.Icc (-M₀) M₀
  refine hasBoundedWalkHitMultiplicity_of_fiber_bound B hK (M := box.card) fun m x ↦ ?_
  let S : (Fin m → A) → ℝ := fun u ↦ ∑ k : Fin m, val (u k) * β ^ (m - 1 - (k : ℕ))
  let SZ : (Fin m → A) → ℤ := fun u ↦ ∑ k : Fin m, aZ (u k) * bZ ^ (m - 1 - (k : ℕ))
  have hSZ_coe : ∀ u : Fin m → A, (SZ u : ℝ) = S u := fun u ↦ by
    simp [SZ, S, haZ, hbZ]
  let c : ℝ := β ^ m * x
  let bC : ℤ := ⌊c + 1 / 2⌋
  have hsub_bd : ∀ u ∈ {u : Fin m → A | ∃ w : ℕ → A, (∀ k : Fin m, w k = u k) ∧
      dist (homCodingMap (radixSimilarityBranch β val) w) x ≤ (|β|⁻¹) ^ m / |β|⁻¹},
      SZ u - bC ∈ box := by
    rintro u ⟨w, hw, hdist⟩
    have hS_eq : S u = ∑ k : Fin m, val (w k) * β ^ (m - 1 - (k : ℕ)) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hw k]
    have hrad := radixCoding_eq_div_add_tail hβ_norm val w m
    set z := homCodingMap (radixSimilarityBranch β val) (fun k ↦ w (m + k))
    have hnorm_diff : |S u - c| ≤ |β| + R := by
      have hdiff_eq :
          S u - c = β ^ m * (homCodingMap (radixSimilarityBranch β val) w - x) - z := by
        dsimp [c]
        rw [hS_eq]
        linear_combination -hrad
      have hβm_dist : |β ^ m * (homCodingMap (radixSimilarityBranch β val) w - x)| ≤ |β| := by
        rw [abs_mul, abs_pow, ← Real.dist_eq]
        have hβ_pos : 0 < |β| := zero_lt_one.trans hβ
        have hdist' : dist (homCodingMap (radixSimilarityBranch β val) w) x ≤
            |β| * (|β|⁻¹) ^ m := by
          simpa [div_eq_mul_inv, inv_inv, mul_comm] using hdist
        calc |β| ^ m * dist (homCodingMap (radixSimilarityBranch β val) w) x
            ≤ |β| ^ m * (|β| * (|β|⁻¹) ^ m) :=
              mul_le_mul_of_nonneg_left hdist' (pow_nonneg hβ_pos.le m)
          _ = |β| := by
              rw [inv_pow]
              field_simp [hβ_pos.ne']
      calc |S u - c|
          = |β ^ m * (homCodingMap (radixSimilarityBranch β val) w - x) - z| := by
              rw [hdiff_eq]
        _ ≤ |β ^ m * (homCodingMap (radixSimilarityBranch β val) w - x)| + |z| :=
              abs_sub _ _
        _ ≤ |β| + R := add_le_add hβm_dist (by simpa [Real.norm_eq_abs] using hR _)
    have hc_round : |c - (bC : ℝ)| ≤ 1 := by
      rw [abs_sub_le_iff]
      have hfl1 := Int.floor_le (c + 1 / 2)
      have hfl2 := Int.lt_floor_add_one (c + 1 / 2)
      constructor <;> linarith
    have habsZ : |(SZ u - bC : ℤ)| ≤ M₀ := by
      have hR_le : ((SZ u - bC : ℤ) : ℝ) ≤ (M₀ : ℝ) := by
        calc ((SZ u - bC : ℤ) : ℝ)
            = S u - (bC : ℝ) := by push_cast; rw [hSZ_coe]
          _ ≤ |S u - (bC : ℝ)| := le_abs_self _
          _ = |(S u - c) + (c - (bC : ℝ))| := by ring_nf
          _ ≤ |S u - c| + |c - (bC : ℝ)| := abs_add_le _ _
          _ ≤ (|β| + R) + 1 := add_le_add hnorm_diff hc_round
          _ = B₀ := by dsimp [B₀]; ring
          _ ≤ (M₀ : ℝ) := Int.le_ceil B₀
      have hR_ge : -(M₀ : ℝ) ≤ ((SZ u - bC : ℤ) : ℝ) := by
        have habsR : |S u - (bC : ℝ)| ≤ (M₀ : ℝ) := by
          calc |S u - (bC : ℝ)|
              = |(S u - c) + (c - (bC : ℝ))| := by ring_nf
            _ ≤ |S u - c| + |c - (bC : ℝ)| := abs_add_le _ _
            _ ≤ (|β| + R) + 1 := add_le_add hnorm_diff hc_round
            _ = B₀ := by dsimp [B₀]; ring
            _ ≤ (M₀ : ℝ) := Int.le_ceil B₀
        have h1 := (abs_le.mp habsR).1
        rw [← hSZ_coe] at h1
        exact_mod_cast h1
      exact abs_le.mpr ⟨by exact_mod_cast hR_ge, by exact_mod_cast hR_le⟩
    exact Finset.mem_Icc.mpr (abs_le.mp habsZ)
  have hinj_sub : Function.Injective (fun u : Fin m → A ↦ SZ u - bC) := by
    intro u₁ u₂ h
    have heq : SZ u₁ = SZ u₂ := sub_left_injective h
    have hR : S u₁ = S u₂ := by rw [← hSZ_coe u₁, ← hSZ_coe u₂, heq]
    exact hinj m hR
  simpa [Real.norm_eq_abs] using
    calc {u : Fin m → A | ∃ w : ℕ → A, (∀ k : Fin m, w k = u k) ∧
          dist (homCodingMap (radixSimilarityBranch β val) w) x ≤ (|β|⁻¹) ^ m / |β|⁻¹}.ncard
        ≤ ((box : Set ℤ)).ncard :=
          Set.ncard_le_ncard_of_injOn (fun u ↦ SZ u - bC) hsub_bd
            (fun _ _ _ _ h ↦ hinj_sub h) (Set.toFinite _)
      _ = box.card := Set.ncard_coe_finset box

end WalkHitMultiplicity

/-! ### 2. Mauldin–Williams Lower Bound, Integrality, Master Theorems, and Witnesses -/

section MauldinWilliams

variable {A Q X : Type*}

private lemma ofReal_le_hausdorffMeasure_of_isCompact_cover [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {K : Set X} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    {d R₀ W₀ : ℝ} (hd : 0 < d) (hR₀ : 0 < R₀)
    (hcover_bound : ∀ (ι : Type) (U : ι → Set X) (u : ι → ℝ) (F : Finset ι),
      F.Nonempty → (∀ i ∈ F, IsOpen (U i)) → (∀ i ∈ F, 0 < u i ∧ u i < R₀) →
      (∀ i ∈ F, ∀ y₁ ∈ U i, ∀ y₂ ∈ U i, dist y₁ y₂ ≤ u i) →
      K ⊆ ⋃ i ∈ F, U i → W₀ ≤ ∑ i ∈ F, u i ^ d) : ENNReal.ofReal W₀ ≤ μH[d] K := by
  classical
  let r₀ : ℝ := R₀ / 2
  have hr₀_pos : 0 < r₀ := half_pos hR₀
  rw [Measure.hausdorffMeasure_apply]
  refine le_iSup₂_of_le (ENNReal.ofReal r₀) (ENNReal.ofReal_pos.mpr hr₀_pos) <|
    le_iInf₂ fun t hcov ↦ le_iInf fun ht ↦ ENNReal.le_of_forall_pos_le_add fun ε hε_pos _ ↦ ?_
  let Idx : Type := {n : ℕ // (K ∩ t n).Nonempty}
  have hediam_lt : ∀ i : Idx, Metric.ediam (t i.val) ≠ ⊤ :=
    fun i ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht i.val)
  have hex_η : ∀ i : Idx, ∃ η : ℝ, 0 < η ∧ Metric.diam (t i.val) + η < R₀ ∧
      (Metric.diam (t i.val) + η) ^ d ≤
        Metric.diam (t i.val) ^ d + (ε : ℝ) * (1 / 2 : ℝ) ^ (i.val + 1) := fun i ↦ by
    have hd_lt : Metric.diam (t i.val) < R₀ :=
      (ENNReal.toReal_le_of_le_ofReal hr₀_pos.le (ht i.val)).trans_lt (half_lt_self hR₀)
    have hδ_pos : 0 < (ε : ℝ) * (1 / 2 : ℝ) ^ (i.val + 1) :=
      mul_pos (NNReal.coe_pos.mpr hε_pos) (pow_pos (by norm_num) (i.val + 1))
    obtain ⟨δ₁, hδ₁_pos, hball⟩ := Metric.continuousAt_iff.mp
      (Real.continuousAt_rpow_const (Metric.diam (t i.val)) d (Or.inr hd.le)) _ hδ_pos
    let η : ℝ := min (δ₁ / 2) ((R₀ - Metric.diam (t i.val)) / 2)
    have hη_pos : 0 < η := lt_min (half_pos hδ₁_pos) (half_pos (sub_pos.mpr hd_lt))
    have hlt := hball <| by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
    rw [Real.dist_eq] at hlt
    exact ⟨η, hη_pos, by linarith [min_le_right (δ₁ / 2) ((R₀ - Metric.diam (t i.val)) / 2)],
      by linarith [(abs_lt.mp hlt).2]⟩
  let η : Idx → ℝ := fun i ↦ (hex_η i).choose
  let u : Idx → ℝ := fun i ↦ Metric.diam (t i.val) + η i
  let U : Idx → Set X := fun i ↦ ⋃ x ∈ t i.val, Metric.ball x (η i / 2)
  have hU_open : ∀ i : Idx, IsOpen (U i) := fun _ ↦ isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hU_dist : ∀ i : Idx, ∀ y₁ ∈ U i, ∀ y₂ ∈ U i, dist y₁ y₂ ≤ u i := fun i y₁ hy₁ y₂ hy₂ ↦ by
    rcases mem_iUnion₂.mp hy₁ with ⟨x₁, hx₁, hd₁⟩
    rcases mem_iUnion₂.mp hy₂ with ⟨x₂, hx₂, hd₂⟩
    have hx_dist := Metric.dist_le_diam_of_mem
      (Metric.isBounded_iff_ediam_ne_top.mpr (hediam_lt i)) hx₁ hx₂
    have hy₂_lt : dist x₂ y₂ < η i / 2 := dist_comm x₂ y₂ ▸ Metric.mem_ball.mp hd₂
    have htri := dist_triangle4 y₁ x₁ x₂ y₂
    dsimp only [u]
    linarith [Metric.mem_ball.mp hd₁]
  have hK_cov_U : K ⊆ ⋃ i : Idx, U i := fun x hxK ↦ by
    obtain ⟨n, hxn⟩ := mem_iUnion.mp (hcov hxK)
    exact mem_iUnion.mpr ⟨⟨n, ⟨x, hxK, hxn⟩⟩, mem_iUnion₂.mpr
      ⟨x, hxn, Metric.mem_ball_self (half_pos (hex_η ⟨n, ⟨x, hxK, hxn⟩⟩).choose_spec.1)⟩⟩
  obtain ⟨F, hF_cov⟩ := hK_comp.elim_finite_subcover U hU_open hK_cov_U
  have hF_ne : F.Nonempty := by
    by_contra hF_emp
    rw [Finset.not_nonempty_iff_eq_empty.mp hF_emp] at hF_cov
    obtain ⟨x, hxK⟩ := hK_ne
    simpa using hF_cov hxK
  have hmul : W₀ ≤ ∑ i ∈ F, u i ^ d := hcover_bound Idx U u F hF_ne (fun i _ ↦ hU_open i)
    (fun i _ ↦ ⟨add_pos_of_nonneg_of_pos Metric.diam_nonneg (hex_η i).choose_spec.1,
      (hex_η i).choose_spec.2.1⟩) (fun i _ ↦ hU_dist i) hF_cov
  let Fnat : Finset ℕ := F.map ⟨Subtype.val, Subtype.val_injective⟩
  have hgeom : ∑ i ∈ F, (1 / 2 : ℝ) ^ (i.val + 1) ≤ 1 := by
    have hsumm : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
      (summable_geometric_two.mul_right (1 / 2)).congr fun _ ↦ by ring
    have hmap : ∑ i ∈ F, (1 / 2 : ℝ) ^ (i.val + 1) = ∑ n ∈ Fnat, (1 / 2 : ℝ) ^ (n + 1) := by
      simp [Fnat]; rfl
    rw [hmap]
    exact (hsumm.sum_le_tsum Fnat fun _ _ ↦ by positivity).trans_eq <| by
      rw [show (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = (∑' n : ℕ, (1 / 2 : ℝ) ^ n) * (1 / 2) from
        (tsum_mul_right.symm.trans (tsum_congr fun n ↦ pow_succ (1 / 2 : ℝ) n)).symm,
        tsum_geometric_two]
      norm_num
  have hW₀_le : W₀ ≤ (∑ i ∈ F, Metric.diam (t i.val) ^ d) + (ε : ℝ) := by
    have h1 := hmul.trans (Finset.sum_le_sum fun i _ ↦ (hex_η i).choose_spec.2.2)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    nlinarith [ε.coe_nonneg]
  calc ENNReal.ofReal W₀
      ≤ ENNReal.ofReal ((∑ i ∈ F, Metric.diam (t i.val) ^ d) + (ε : ℝ)) :=
        ENNReal.ofReal_le_ofReal hW₀_le
    _ = (∑ i ∈ F, ENNReal.ofReal (Metric.diam (t i.val) ^ d)) + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg Metric.diam_nonneg _)
            ε.coe_nonneg,
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg Metric.diam_nonneg _,
          ENNReal.ofReal_coe_nnreal]
    _ = (∑ n ∈ Fnat, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ d) + (ε : ℝ≥0∞) := by
        refine congrArg (· + (ε : ℝ≥0∞)) ((Finset.sum_congr rfl fun i _ ↦ ?_).trans
          (Finset.sum_map F ⟨Subtype.val, Subtype.val_injective⟩
            (fun n ↦ ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ d)).symm)
        dsimp only [Function.Embedding.coeFn_mk]
        rw [ciSup_pos (i.property.mono inter_subset_right),
          ← ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hd.le,
          Metric.diam, ENNReal.ofReal_toReal (hediam_lt i)]
    _ ≤ (∑' n : ℕ, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ d) + (ε : ℝ≥0∞) := by
        gcongr; exact sum_le_tsum Fnat

private lemma isIrreducible_submatrix_of_communicating {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {A : Matrix ι ι R} (hA : ∀ i j, 0 ≤ A i j) {J : Set ι}
    (hJcomm : ∀ i ∈ J, ∀ j ∈ J, Matrix.Communicates A i j)
    (hJclosed : ∀ i ∈ J, ∀ k, k ∉ J → ¬ Matrix.Communicates A i k) :
    (A.submatrix (Subtype.val : J → ι) (Subtype.val : J → ι)).IsIrreducible := by
  classical
  have _ : Fintype J := Fintype.ofFinite J
  have hpow : ∀ (k : ℕ) (i j : J),
      ((A.submatrix (Subtype.val : J → ι) (Subtype.val : J →
          ι)) ^ k) i j = (A ^ k) i.val j.val := by
    intro k
    induction k with
    | zero =>
      intro i j; by_cases h : i = j
      · subst h; simp
      · have h' : i.val ≠ j.val := fun heq ↦ h (Subtype.ext heq); simp [h, h']
    | succ k ih =>
      intro i j
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      have hzero : ∀ l : ι, l ∉ J → (A ^ k) i.val l * A l j.val = 0 := fun l hl ↦ by
        by_contra hne
        have hpos1 : 0 < (A ^ k) i.val l := lt_of_le_of_ne (Matrix.pow_apply_nonneg hA k i.val l)
          fun h0 ↦ hne (by rw [← h0, zero_mul])
        have hpos2 : 0 < A l j.val := lt_of_le_of_ne (hA l j.val)
          fun h0 ↦ hne (by rw [← h0, mul_zero])
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · by_cases heq : i.val = l
          · exact hl (heq ▸ i.property)
          · simp [heq] at hpos1
        · exact hJclosed i.val i.property l hl ⟨⟨k, hk, hpos1⟩,
            (Matrix.hasAccess_of_pos hpos2).trans hA (hJcomm j.val j.property i.val i.property).1⟩
      have hmap :
          ∑ l : J, ((A.submatrix (Subtype.val : J → ι) (Subtype.val : J → ι)) ^ k) i l *
            (A.submatrix (Subtype.val : J → ι) (Subtype.val : J → ι)) l j =
          ∑ l ∈ (Finset.univ : Finset J).map ⟨Subtype.val, Subtype.coe_injective⟩,
            (A ^ k) i.val l * A l j.val := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [ih i l, Matrix.submatrix_apply]; rfl
      rw [hmap]
      refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ hzero l fun hlJ ↦
        hl (Finset.mem_map.mpr ⟨⟨l, hlJ⟩, Finset.mem_univ _, rfl⟩)
  refine (Matrix.isIrreducible_iff_forall_hasAccess
    (A := A.submatrix (Subtype.val : J → ι) (Subtype.val : J → ι))
    fun i j ↦ hA i.val j.val).mpr fun i j ↦ ?_
  obtain ⟨m, hm1, hm⟩ := (hJcomm i.val i.property j.val j.property).1
  exact ⟨m, hm1, (hpow m i j).symm ▸ hm⟩

private lemma le_spectralRadius_toReal_of_le_rowSum {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {c : ℝ} (hrow : ∀ i, c ≤ ∑ j, A i j) :
    c ≤ (spectralRadius ℂ (A.map Complex.ofReal)).toReal := by
  classical
  have hy0 : (fun _ : ι ↦ (1 : ℝ)) ≠ 0 := fun h ↦
    one_ne_zero (congrFun h (Classical.arbitrary ι))
  have hmul : c • (fun _ : ι ↦ (1 : ℝ)) ≤ A *ᵥ (fun _ ↦ 1) := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using hrow i
  have hle := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hA (fun _ ↦ zero_le_one) hy0 hmul
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  have hspec : spectralRadius ℂ (A.map Complex.ofReal) =
      ENNReal.ofReal (gelfandRadius (A.map Complex.ofReal)) :=
    spectrum.spectralRadius_eq_gelfandRadius _
  rw [hspec] at hle ⊢
  exact ((ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg _)).mp hle).trans_eq
    (ENNReal.toReal_ofReal (gelfandRadius_nonneg _)).symm

private lemma one_le_spectralRadius_toReal_of_nat_isIrreducible {ι : Type*} [Fintype ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM_irr : M.IsIrreducible)
    (hM_nat : ∀ i j, ∃ n : ℕ, M i j = n) :
    1 ≤ (spectralRadius ℂ (M.map Complex.ofReal)).toReal := by
  classical
  refine le_spectralRadius_toReal_of_le_rowSum hM_irr.nonneg fun i ↦ ?_
  have hex : ∃ j : ι, 0 < M i j := by
    rcases subsingleton_or_nontrivial ι with _ | _
    · obtain ⟨_, _, hm⟩ := hM_irr.hasAccess i i
      refine ⟨i, lt_of_le_of_ne (hM_irr.nonneg i i) fun h0 ↦ ?_⟩
      have hM0 : M = 0 := by ext a b; rw [Subsingleton.elim a i, Subsingleton.elim b i, ← h0]; rfl
      rw [hM0, zero_pow (by omega)] at hm; simp at hm
    · exact hM_irr.exists_pos i
  obtain ⟨j, hj⟩ := hex
  obtain ⟨n, hn⟩ := hM_nat i j
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun hn0 ↦ by
    rw [hn, hn0, Nat.cast_zero] at hj; exact lt_irrefl _ hj
  exact (show (1 : ℝ) ≤ M i j by rw [hn]; exact_mod_cast hn1).trans
    (Finset.single_le_sum (fun k _ ↦ hM_irr.nonneg i k) (Finset.mem_univ j))

private lemma spectralRadius_toReal_pos_of_isIrreducible {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    0 < (spectralRadius ℂ (A.map Complex.ofReal)).toReal := by
  obtain ⟨r, hr, u, hu, hAu⟩ := hA.exists_mulVec_eq_smul
  rwa [Matrix.spectralRadius_eq_perronRoot hA hu hAu, ENNReal.toReal_ofReal hr.le]

private lemma spectralRadius_toReal_submatrix_le {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (J : Set ι) [Fintype J] :
    (spectralRadius ℂ
      ((A.submatrix (Subtype.val : J → ι) (Subtype.val : J → ι)).map Complex.ofReal)).toReal ≤
      (spectralRadius ℂ (A.map Complex.ofReal)).toReal := by
  classical
  rcases isEmpty_or_nonempty J with hJ | hJ
  · let _ : NormedRing (Matrix J J ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℂ (Matrix J J ℂ) := Matrix.linftyOpNormedAlgebra
    have hsub : ((A.submatrix (Subtype.val : J → ι) (Subtype.val : J → ι)).map
        Complex.ofReal) = 0 := by ext i; exact (hJ.false i).elim
    rw [hsub, spectrum.spectralRadius_eq_gelfandRadius, gelfandRadius_zero,
      ENNReal.ofReal_zero, ENNReal.toReal_zero]
    exact ENNReal.toReal_nonneg
  · obtain ⟨r, hr, hspecJ, v, hv, hv0, hMv⟩ :=
      Matrix.exists_mulVec_eq_smul_of_nonneg (fun i j : J ↦ hA i.val j.val)
    let v' : ι → ℝ := fun q ↦ if h : q ∈ J then v ⟨q, h⟩ else 0
    have hv' : 0 ≤ v' := fun q ↦ by dsimp [v']; split_ifs with h; exacts [hv ⟨q, h⟩, le_rfl]
    have hv'0 : v' ≠ 0 :=
        fun h ↦ hv0 (funext fun j ↦ by simpa [v', j.property] using congrFun h j.val)
    have hmul : r • v' ≤ A *ᵥ v' := fun q ↦ by
      dsimp only [v', Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      split_ifs with hq
      · have hsum : (∑ j : ι, A q j * v' j) = ∑ j : J, A q j.val * v j := by
          rw [← Finset.sum_subset (Finset.subset_univ
            (Finset.univ.map ⟨Subtype.val, Subtype.coe_injective⟩)) (fun j _ hj ↦ by
              have hj' : j ∉ J := fun hm ↦ hj (Finset.mem_map.mpr ⟨⟨j, hm⟩, Finset.mem_univ _, rfl⟩)
              simp [v', hj']), Finset.sum_map]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [v', j.property]
        rw [hsum]
        exact (by simpa [Matrix.mulVec, dotProduct] using congrFun hMv ⟨q, hq⟩ :
          ∑ j : J, A q j.val * v j = r * v ⟨q, hq⟩).ge
      · rw [mul_zero]; exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA q j) (hv' j)
    have hle := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hA hv' hv'0 hmul
    let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
    have hspec : spectralRadius ℂ (A.map Complex.ofReal) =
        ENNReal.ofReal (gelfandRadius (A.map Complex.ofReal)) :=
      spectrum.spectralRadius_eq_gelfandRadius _
    have hspecJ' : spectralRadius ℂ ((A.submatrix (Subtype.val : J → ι)
        (Subtype.val : J → ι)).map Complex.ofReal) = ENNReal.ofReal r := hspecJ
    rw [hspecJ', ENNReal.toReal_ofReal hr, hspec]
    rw [hspec] at hle
    exact ((ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg _)).mp hle).trans_eq
      (ENNReal.toReal_ofReal (gelfandRadius_nonneg _)).symm

private lemma exists_infiniteRun_of_classWalk [Finite A] [Fintype Q] [DecidableEq Q]
    {B : NBA A Q} {C : Set Q}
    (hCcomm : ∀ i ∈ C, ∀ j ∈ C, Matrix.Communicates B.adjacencyMatrix i j)
    (hCclosed : ∀ i ∈ C, ∀ k, k ∉ C → ¬ Matrix.Communicates B.adjacencyMatrix i k)
    {m : ℕ} {p : Fin (m + 1) → C} {u : Fin m → A}
    (hpe : ∀ k : Fin m, (p k.succ : Q) ∈ B.step (p k.castSucc : Q) (u k)) :
    ∃ (w : ℕ → A) (r : ℕ → Q),
      r 0 = (p 0 : Q) ∧ (∀ k : ℕ, r k ∈ C) ∧ B.IsInfiniteRun w r ∧ (∀ k : Fin m, w k = u k) := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let MC := B.adjacencyMatrix.submatrix (Subtype.val : C → Q) (Subtype.val : C → Q)
  have hMC_irr : MC.IsIrreducible :=
    isIrreducible_submatrix_of_communicating (fun i j ↦ B.adjacencyMatrix_nonneg i j)
      hCcomm hCclosed
  have hstep : ∀ q : C, ∃ (a : A) (q' : C), q'.val ∈ B.step q.val a := fun q ↦ by
    rcases subsingleton_or_nontrivial C with _ | _
    · obtain ⟨n, hn1, hnpos⟩ := hMC_irr.hasAccess q q
      have hpos : 0 < MC q q := by
        by_contra h0
        have hMC0 : MC q q = 0 := le_antisymm (not_lt.mp h0) (hMC_irr.nonneg q q)
        have hMC_eq0 : MC = 0 := by
          ext a b
          rw [Subsingleton.elim a q, Subsingleton.elim b q, hMC0, Matrix.zero_apply]
        rw [hMC_eq0, zero_pow (by omega)] at hnpos
        simp at hnpos
      obtain ⟨a, ha⟩ := (B.adjacencyMatrix_pos_iff q.val q.val).mp hpos
      exact ⟨a, q, ha⟩
    · obtain ⟨q', hqq'⟩ := hMC_irr.exists_pos q
      obtain ⟨a, ha⟩ := (B.adjacencyMatrix_pos_iff q.val q'.val).mp hqq'
      exact ⟨a, q', ha⟩
  choose nextA nextQ hnext using hstep
  let tail : ℕ → Σ' (a : A), C := fun n ↦
    Nat.rec ⟨nextA (p (Fin.last m)), nextQ (p (Fin.last m))⟩
      (fun _ prev ↦ ⟨nextA prev.2, nextQ prev.2⟩) n
  let rC : ℕ → C := fun n ↦
    if h : n ≤ m then p ⟨n, by omega⟩ else (tail (n - m - 1)).2
  let w : ℕ → A := fun n ↦
    if h : n < m then u ⟨n, h⟩ else (tail (n - m)).1
  refine ⟨w, fun n ↦ (rC n).val, ?_, fun n ↦ (rC n).property, fun k ↦ ?_, fun k ↦ ?_⟩
  · simp [rC]
  · by_cases hk : k < m
    · have hk1 : k + 1 ≤ m := by omega
      have hwk : w k = u ⟨k, hk⟩ := by simp [w, hk]
      have hrk : (rC k : Q) = (p ⟨k, by omega⟩ : Q) := by simp [rC, hk.le]
      have hrk1 : (rC (k + 1) : Q) = (p ⟨k + 1, by omega⟩ : Q) := by simp [rC, hk1]
      change (rC (k + 1) : Q) ∈ B.step (rC k : Q) (w k)
      rw [hwk, hrk, hrk1]
      exact hpe ⟨k, hk⟩
    · have hge : m ≤ k := not_lt.mp hk
      have hwk : w k = (tail (k - m)).1 := by simp [w, hk]
      have hk1_not : ¬ (k + 1 ≤ m) := by omega
      have hrk1 : (rC (k + 1) : Q) = ((tail (k - m)).2 : Q) := by
        simp [rC, hk1_not, show k + 1 - m - 1 = k - m by omega]
      rcases Nat.eq_or_lt_of_le hge with rfl | hgt
      · have hrk : (rC m : Q) = (p (Fin.last m) : Q) := by
          simp [rC, show Fin.last m = ⟨m, Nat.lt_succ_self _⟩ from rfl]
        change (rC (m + 1) : Q) ∈ B.step (rC m : Q) (w m)
        rw [hwk, hrk, hrk1]
        simpa [tail] using hnext (p (Fin.last m))
      · have hk_not : ¬ (k ≤ m) := by omega
        have hrk : (rC k : Q) = ((tail (k - m - 1)).2 : Q) := by simp [rC, hk_not]
        have hkm : k - m = (k - m - 1) + 1 := by omega
        change (rC (k + 1) : Q) ∈ B.step (rC k : Q) (w k)
        rw [hwk, hrk, hrk1, hkm]
        simpa [tail] using hnext (tail (k - m - 1)).2
  · simp [w, k.isLt]

/-- **Mauldin–Williams Hausdorff dimension lower bound on a communicating class**:
under `HasBoundedWalkHitMultiplicity Φ r B`, for any communicating class `C` of
`B.adjacencyMatrix` and `c₀ ∈ C`,
`ENNReal.ofReal (Real.log (spectralRadius ℂ ((B.adjacencyMatrix.submatrix Subtype.val
Subtype.val).map Complex.ofReal)).toReal / Real.log (1 / r))`
is at most `dimH (stateLimitSet Φ B C c₀)`. -/
theorem le_dimH_stateLimitSet_of_isCommunicatingClass [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] [Fintype Q] [DecidableEq Q] [Finite A]
    {Φ : A → X → X} {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hΦ : ∀ a : A, IsContractingSimilarity r (Φ a)) {B : NBA A Q}
    (hmult : HasBoundedWalkHitMultiplicity Φ r B) {C : Set Q} [Fintype C]
    (hCcomm : ∀ i ∈ C, ∀ j ∈ C, Matrix.Communicates B.adjacencyMatrix i j)
    (hCclosed : ∀ i ∈ C, ∀ k, k ∉ C → ¬ Matrix.Communicates B.adjacencyMatrix i k)
    {c₀ : Q} (hc₀ : c₀ ∈ C) :
    ENNReal.ofReal (Real.log
      (spectralRadius ℂ
        ((B.adjacencyMatrix.submatrix (Subtype.val : C → Q) (Subtype.val : C → Q)).map
          Complex.ofReal)).toReal /
      Real.log (1 / r)) ≤ dimH (stateLimitSet Φ B C c₀) := by
  classical
  let c₀C : C := ⟨c₀, hc₀⟩
  have _ : Nonempty C := ⟨c₀C⟩
  let M := B.adjacencyMatrix.submatrix (Subtype.val : C → Q) (Subtype.val : C → Q)
  have hM_irr : M.IsIrreducible :=
    isIrreducible_submatrix_of_communicating (fun i j ↦ B.adjacencyMatrix_nonneg i j)
      hCcomm hCclosed
  have hM_nat : ∀ i j : C, ∃ n : ℕ, M i j = n := fun i j ↦
    ⟨{a : A | j.val ∈ B.step i.val a}.ncard, B.adjacencyMatrix_apply i.val j.val⟩
  have hge1 : 1 ≤ (spectralRadius ℂ (M.map Complex.ofReal)).toReal :=
    one_le_spectralRadius_toReal_of_nat_isIrreducible hM_irr hM_nat
  have hlogr_pos : 0 < Real.log (1 / r) := Real.log_pos (one_lt_one_div hr₀ hr₁)
  rcases eq_or_lt_of_le hge1 with hβ1 | hβ1
  · rw [← hβ1, Real.log_one, zero_div, ENNReal.ofReal_zero]
    exact bot_le
  let β : ℝ := (spectralRadius ℂ (M.map Complex.ofReal)).toReal
  let s : ℝ := Real.log β / Real.log (1 / r)
  have hs_pos : 0 < s := div_pos (Real.log_pos hβ1) hlogr_pos
  have hβ_eq : (1 / r) ^ s = β := by
    rw [Real.rpow_def_of_pos (div_pos one_pos hr₀), mul_comm, div_mul_cancel₀ _ hlogr_pos.ne',
      Real.exp_log (zero_lt_one.trans hβ1)]
  have hrs : r ^ s = β⁻¹ := by
    have h1 : (r⁻¹) ^ s = β := by simpa [one_div] using hβ_eq
    rw [← h1, Real.inv_rpow hr₀.le, inv_inv]
  obtain ⟨rEig, hrEig_pos, v, hv_pos, hMv⟩ := hM_irr.exists_mulVec_eq_smul
  have hrEig_eq : rEig = β := by
    dsimp [β]
    rw [Matrix.spectralRadius_eq_perronRoot hM_irr hv_pos hMv, ENNReal.toReal_ofReal hrEig_pos.le]
  subst hrEig_eq
  let vmin : ℝ := Finset.univ.inf' Finset.univ_nonempty v
  let vmax : ℝ := Finset.univ.sup' Finset.univ_nonempty v
  have hvmin_pos : 0 < vmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun q _ ↦ hv_pos q
  have hv_bd : ∀ q : C, vmin ≤ v q ∧ v q ≤ vmax := fun q ↦
    ⟨Finset.inf'_le v (Finset.mem_univ q), Finset.le_sup' v (Finset.mem_univ q)⟩
  obtain ⟨L, hL⟩ := hmult
  let K : Set X := stateLimitSet Φ B C c₀
  have hK_comp : IsCompact K := isCompact_stateLimitSet hr₀ hr₁ hΦ B C c₀
  let walk0 : (Fin 1 → C) × (Fin 0 → A) := (fun _ ↦ c₀C, Fin.elim0)
  have hK_ne : K.Nonempty := by
    obtain ⟨w, rr, hrr0, hrrC, hpath, _⟩ :=
      exists_infiniteRun_of_classWalk hCcomm hCclosed (p := walk0.1) (u := walk0.2)
        (fun k ↦ Fin.elim0 k)
    exact ⟨homCodingMap Φ w, w, ⟨rr, hrr0, hrrC, hpath⟩, rfl⟩
  let R₀ : ℝ := 1
  have hR₀_pos : 0 < R₀ := one_pos
  have hvmax_pos : 0 < vmax := hvmin_pos.trans_le ((hv_bd c₀C).1.trans (hv_bd c₀C).2)
  have hrpos : 0 < (1 / r) ^ s := Real.rpow_pos_of_pos (div_pos one_pos hr₀) s
  let W₀ : ℝ := vmin / (vmax * (L + 1 : ℕ) * (1 / r) ^ s)
  have hW₀_pos : 0 < W₀ := by positivity
  have hmeas_pos : 0 < μH[s] K := by
    refine (ENNReal.ofReal_pos.mpr hW₀_pos).trans_le
      (ofReal_le_hausdorffMeasure_of_isCompact_cover hK_comp hK_ne hs_pos hR₀_pos ?_)
    intro ι U u F hF_ne _ hu_bd hU_dist hF_cov
    have hu_pos : ∀ i ∈ F, 0 < u i := fun i hi ↦ (hu_bd i hi).1
    let hex : ∀ i ∈ F, ∃ m : ℕ, r ^ m ≤ u i := fun i hi ↦
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁).eventually
        (gt_mem_nhds (hu_pos i hi)) |>.exists.imp fun m hm ↦ hm.le
    let m_i : ι → ℕ := fun i ↦ if h : i ∈ F then Nat.find (hex i h) else 0
    have hm_le : ∀ i ∈ F, r ^ (m_i i) ≤ u i := fun i hi ↦ by
      have hm_eq : m_i i = Nat.find (hex i hi) := by simp [m_i, hi]
      rw [hm_eq]
      exact Nat.find_spec (hex i hi)
    have hm_prev : ∀ i ∈ F, 0 < m_i i → u i < r ^ (m_i i - 1) := fun i hi hpos ↦ by
      have hm_eq : m_i i = Nat.find (hex i hi) := by simp [m_i, hi]
      rw [hm_eq] at hpos ⊢
      exact not_le.mp (Nat.find_min (hex i hi) (Nat.sub_lt hpos zero_lt_one))
    let M₁ : ℕ := F.sup' hF_ne m_i + 1
    let W_M_set := {walk : (Fin (M₁ + 1) → C) × (Fin M₁ → A) |
      walk.1 0 = c₀C ∧
      ∀ k : Fin M₁, (walk.1 k.succ : Q) ∈ B.step (walk.1 k.castSucc : Q) (walk.2 k)}
    have hW_M_fin : W_M_set.Finite := Set.toFinite _
    let W_M : Finset ((Fin (M₁ + 1) → C) × (Fin M₁ → A)) := hW_M_fin.toFinset
    let weight : ((Fin (M₁ + 1) → C) × (Fin M₁ → A)) → ℝ :=
      fun walk ↦ v (walk.1 (Fin.last M₁)) / (v c₀C * β ^ M₁)
    have hweight_nn : ∀ walk, 0 ≤ weight walk := fun walk ↦ by
      dsimp [weight]
      have h1 : 0 < v (walk.1 (Fin.last M₁)) := hv_pos _
      have h2 : 0 < v c₀C := hv_pos _
      have h3 : 0 < β ^ M₁ := pow_pos (zero_lt_one.trans hβ1) M₁
      positivity
    have hpow_eig : ∀ m : ℕ, (M ^ m) *ᵥ v = (β ^ m) • v := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
          rw [pow_succ, ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_smul, ih, smul_smul,
            ← pow_succ']
    have hsum_weight : ∑ walk ∈ W_M, weight walk = 1 := by
      have hwalk_sum : ∑ walk ∈ W_M, v (walk.1 (Fin.last M₁)) =
          ∑ q : C, ((M ^ M₁) c₀C q) * v q := by
        let part : C → Finset ((Fin (M₁ + 1) → C) × (Fin M₁ → A)) :=
          fun q ↦ (Set.toFinite (classWalkSet B C M₁ c₀C q)).toFinset
        have hW_eq : W_M = Finset.univ.biUnion part := by
          ext walk
          simp only [W_M, W_M_set, Finset.mem_biUnion, Finset.mem_univ, true_and, part,
            Set.Finite.mem_toFinset, mem_ofPred_eq, mem_classWalkSet_iff]
          exact ⟨fun ⟨h0, he⟩ ↦ ⟨walk.1 (Fin.last M₁), h0, rfl, he⟩,
            fun ⟨_, h0, _, he⟩ ↦ ⟨h0, he⟩⟩
        have hdisj :
            ∀ q ∈ Finset.univ, ∀ q' ∈ Finset.univ, q ≠ q' → Disjoint (part q) (part q') :=
          fun q _ q' _ hne ↦ Finset.disjoint_left.mpr fun walk h1 h2 ↦ by
            simp only [part, Set.Finite.mem_toFinset, mem_classWalkSet_iff] at h1 h2
            exact hne (h1.2.1.symm.trans h2.2.1)
        rw [hW_eq, Finset.sum_biUnion hdisj]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hconst : ∀ walk ∈ part q, v (walk.1 (Fin.last M₁)) = v q := fun walk hw ↦ by
          simp only [part, Set.Finite.mem_toFinset, mem_classWalkSet_iff] at hw
          rw [hw.2.1]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
          ← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_classWalkSet_eq_pow]
      calc ∑ walk ∈ W_M, weight walk
          = (∑ walk ∈ W_M, v (walk.1 (Fin.last M₁))) / (v c₀C * β ^ M₁) := by
              simp only [weight, Finset.sum_div]
        _ = (∑ q : C, (M ^ M₁) c₀C q * v q) / (v c₀C * β ^ M₁) := by rw [hwalk_sum]
        _ = ((M ^ M₁ *ᵥ v) c₀C) / (v c₀C * β ^ M₁) := by
              simp [Matrix.mulVec, dotProduct]
        _ = (β ^ M₁ * v c₀C) / (v c₀C * β ^ M₁) := by rw [hpow_eig M₁, Pi.smul_apply, smul_eq_mul]
        _ = 1 := by
              have hne : v c₀C * β ^ M₁ ≠ 0 :=
                mul_ne_zero (hv_pos c₀C).ne' (pow_pos (zero_lt_one.trans hβ1) M₁).ne'
              rw [mul_comm (β ^ M₁) (v c₀C), div_self hne]
    have hwalk_ext : ∀ walk ∈ W_M, ∃ w : ℕ → A, w ∈ stateOmegaSet B C c₀ ∧
        (∀ k : Fin M₁, w k = walk.2 k) := by
      intro walk hwalk
      have hwm : walk.1 0 = c₀C ∧
          ∀ k : Fin M₁, (walk.1 k.succ : Q) ∈ B.step (walk.1 k.castSucc : Q) (walk.2 k) := by
        simpa [W_M, W_M_set] using hwalk
      obtain ⟨w, rr, hrr0, hrrC, hrr_path, hww⟩ :=
        exists_infiniteRun_of_classWalk hCcomm hCclosed (p := walk.1) (u := walk.2) hwm.2
      exact ⟨w, ⟨rr, hrr0.trans (congrArg Subtype.val hwm.1), hrrC, hrr_path⟩, hww⟩
    have hcov_walk : ∀ walk ∈ W_M, ∃ i ∈ F, ∃ w : ℕ → A,
        (∀ k : Fin M₁, w k = walk.2 k) ∧ homCodingMap Φ w ∈ U i := by
      intro walk hwalk
      obtain ⟨w, hw_om, hww⟩ := hwalk_ext walk hwalk
      obtain ⟨i, hiF, hmemU⟩ := mem_iUnion₂.mp (hF_cov ⟨w, hw_om, rfl⟩)
      exact ⟨i, hiF, w, hww, hmemU⟩
    let hit : ι → ((Fin (M₁ + 1) → C) × (Fin M₁ → A)) → Prop := fun i walk ↦
      walk ∈ W_M ∧ ∃ w : ℕ → A, (∀ k : Fin M₁, w k = walk.2 k) ∧ homCodingMap Φ w ∈ U i
    have h1_le : (1 : ℝ) ≤ ∑ i ∈ F, ∑ walk ∈ W_M.filter (hit i), weight walk := by
      calc (1 : ℝ) = ∑ walk ∈ W_M, weight walk := hsum_weight.symm
        _ ≤ ∑ walk ∈ W_M, ∑ i ∈ F, if hit i walk then weight walk else 0 := by
            refine Finset.sum_le_sum fun walk hwalk ↦ ?_
            obtain ⟨i₀, hi₀, hw_hit⟩ := hcov_walk walk hwalk
            have hhit₀ : hit i₀ walk := ⟨hwalk, hw_hit⟩
            refine (Finset.single_le_sum (fun i _ ↦ ?_) hi₀).trans_eq' (by simp [hhit₀])
            split_ifs <;> [exact hweight_nn walk; exact le_rfl]
        _ = ∑ i ∈ F, ∑ walk ∈ W_M, if hit i walk then weight walk else 0 := Finset.sum_comm
        _ = ∑ i ∈ F, ∑ walk ∈ W_M.filter (hit i), weight walk := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_filter]
    have hblock_bound : ∀ i ∈ F,
        ∑ walk ∈ W_M.filter (hit i), weight walk ≤
          ((L + 1 : ℕ) : ℝ) * (vmax / vmin) * (1 / r) ^ s * u i ^ s := by
      intro i hiF
      let m := m_i i
      have hm_le_M : m ≤ M₁ := Nat.le_trans (Finset.le_sup' m_i hiF) (Nat.le_succ _)
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm_eq0 : m = 0 := by omega
        have hle := hm_le i hiF
        rw [show m_i i = 0 from hm_eq0, pow_zero] at hle
        linarith [(hu_bd i hiF).2]
      rcases (W_M.filter (hit i)).eq_empty_or_nonempty with hemp | hne
      · rw [hemp, Finset.sum_empty]
        have hupos : 0 ≤ u i ^ s := Real.rpow_nonneg (hu_pos i hiF).le s
        positivity
      let trunc : ((Fin (M₁ + 1) → C) × (Fin M₁ → A)) → ((Fin (m + 1) → C) × (Fin m → A)) :=
        fun walk ↦ (fun j ↦ walk.1 ⟨j.val, by omega⟩, fun k ↦ walk.2 ⟨k.val, by omega⟩)
      let T_i := (W_M.filter (hit i)).image trunc
      obtain ⟨walk₀, hwalk₀⟩ := hne
      obtain ⟨_, w₀, _, hw₀U⟩ := (Finset.mem_filter.mp hwalk₀).2
      let x_i : X := homCodingMap Φ w₀
      have hTi_card : T_i.card ≤ L := by
        let W_m_hit := {walk : (Fin (m + 1) → Q) × (Fin m → A) |
          walk.1 0 = c₀ ∧
          (∀ k : Fin m, walk.1 k.succ ∈ B.step (walk.1 k.castSucc) (walk.2 k)) ∧
          ∃ w : ℕ → A, (∀ k : Fin m, w k = walk.2 k) ∧
            dist (homCodingMap Φ w) x_i ≤ r ^ m / r}
        let liftQ : ((Fin (m + 1) → C) × (Fin m → A)) → ((Fin (m + 1) → Q) × (Fin m → A)) :=
          fun walk ↦ (fun j ↦ (walk.1 j).val, walk.2)
        have hlift_inj : Function.Injective liftQ := fun a b h ↦ by
          ext j
          · exact congrFun (congrArg Prod.fst h) j
          · exact congrFun (congrArg Prod.snd h) j
        have hsub_hit : liftQ '' (T_i : Set ((Fin (m + 1) → C) × (Fin m → A))) ⊆ W_m_hit := by
          rintro _ ⟨tw, htw, rfl⟩
          obtain ⟨walk, hwalk_mem, rfl⟩ := Finset.mem_image.mp htw
          obtain ⟨hwalkW, hhit⟩ := Finset.mem_filter.mp hwalk_mem
          have hwm : walk.1 0 = c₀C ∧
              ∀ k : Fin M₁, (walk.1 k.succ : Q) ∈ B.step (walk.1 k.castSucc : Q) (walk.2 k) := by
            simpa [W_M, W_M_set] using hwalkW
          obtain ⟨_, w, hw_walk, hwU⟩ := hhit
          refine ⟨congrArg Subtype.val hwm.1, fun k ↦ ?_, w, fun k ↦ ?_, ?_⟩
          · exact hwm.2 ⟨k.val, by omega⟩
          · exact hw_walk ⟨k.val, by omega⟩
          · have hdist_U : dist (homCodingMap Φ w) x_i ≤ u i :=
              hU_dist i hiF (homCodingMap Φ w) hwU x_i hw₀U
            have hu_lt : u i ≤ r ^ (m - 1) := (hm_prev i hiF hm_pos).le
            have hr_eq : r ^ m / r = r ^ (m - 1) := by
              obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
              rw [hm', pow_succ, mul_div_cancel_right₀ _ hr₀.ne', Nat.add_sub_cancel]
            exact (hdist_U.trans hu_lt).trans_eq hr_eq.symm
        calc T_i.card = ((T_i : Set ((Fin (m + 1) → C) × (Fin m → A)))).ncard :=
              (Set.ncard_coe_finset T_i).symm
          _ = (liftQ '' (T_i : Set ((Fin (m + 1) → C) × (Fin m → A)))).ncard :=
              (Set.ncard_image_of_injective _ hlift_inj).symm
          _ ≤ W_m_hit.ncard := Set.ncard_le_ncard hsub_hit (Set.toFinite _)
          _ ≤ L := Set.ncard_def _ ▸ ENat.toNat_le_of_le_natCast (hL c₀ m x_i)
      let rem : ℕ := M₁ - m
      have hrem_add : m + rem = M₁ := Nat.add_sub_cancel' hm_le_M
      have hfiber_weight : ∀ tw ∈ T_i,
          ∑ walk ∈ (W_M.filter (hit i)).filter (fun walk ↦ trunc walk = tw), weight walk ≤
            (vmax / vmin) * β ^ (- (m : ℤ)) := by
        intro tw _
        let qend : C := tw.1 (Fin.last m)
        let remWalks_set := {rwk : (Fin (rem + 1) → C) × (Fin rem → A) |
          rwk.1 0 = qend ∧
          ∀ k : Fin rem, (rwk.1 k.succ : Q) ∈ B.step (rwk.1 k.castSucc : Q) (rwk.2 k)}
        let remWalks : Finset ((Fin (rem + 1) → C) × (Fin rem → A)) :=
          (Set.toFinite remWalks_set).toFinset
        let tailOf : ((Fin (M₁ + 1) → C) × (Fin M₁ → A)) → ((Fin (rem + 1) → C) × (Fin rem → A)) :=
          fun walk ↦ (fun j ↦ walk.1 ⟨m + j.val, by omega⟩, fun k ↦ walk.2 ⟨m + k.val, by omega⟩)
        have htail_mem : ∀ walk ∈ (W_M.filter (hit i)).filter (fun walk ↦ trunc walk = tw),
            tailOf walk ∈ remWalks := by
          intro walk hwalk
          obtain ⟨hwalk_filt, htr⟩ := Finset.mem_filter.mp hwalk
          have hwalkW : walk ∈ W_M := (Finset.mem_filter.mp hwalk_filt).1
          have hwm : walk.1 0 = c₀C ∧
              ∀ k : Fin M₁, (walk.1 k.succ : Q) ∈ B.step (walk.1 k.castSucc : Q) (walk.2 k) := by
            simpa [W_M, W_M_set] using hwalkW
          rw [Set.Finite.mem_toFinset]
          refine ⟨?_, fun k ↦ ?_⟩
          · have hlast : (trunc walk).1 (Fin.last m) = tw.1 (Fin.last m) :=
              congrFun (congrArg Prod.fst htr) (Fin.last m)
            simpa [tailOf, trunc, qend, Fin.last] using hlast
          · exact hwm.2 ⟨m + k.val, by omega⟩
        have htail_inj :
            ∀ w₁ ∈ (W_M.filter (hit i)).filter (fun walk ↦ trunc walk = tw),
            ∀ w₂ ∈ (W_M.filter (hit i)).filter (fun walk ↦ trunc walk = tw),
              tailOf w₁ = tailOf w₂ → w₁ = w₂ := by
          intro w₁ hw₁ w₂ hw₂ hEq
          have htr1 : trunc w₁ = tw := (Finset.mem_filter.mp hw₁).2
          have htr2 : trunc w₂ = tw := (Finset.mem_filter.mp hw₂).2
          have htr12 : trunc w₁ = trunc w₂ := htr1.trans htr2.symm
          ext j
          · by_cases hj : (j : ℕ) ≤ m
            · exact congrArg Subtype.val
                (congrFun (congrArg Prod.fst htr12) ⟨j.val, Nat.lt_succ_of_le hj⟩)
            · have hm_lt : m < (j : ℕ) := lt_of_not_ge hj
              have hj' := congrFun (congrArg Prod.fst hEq) ⟨j.val - m, by omega⟩
              exact congrArg Subtype.val
                (by simpa [tailOf, show m + (j.val - m) = j.val by omega] using hj')
          · by_cases hk : (j : ℕ) < m
            · exact congrFun (congrArg Prod.snd htr12) ⟨j.val, hk⟩
            · have hm_le_k : m ≤ (j : ℕ) := not_lt.mp hk
              have hj' := congrFun (congrArg Prod.snd hEq) ⟨j.val - m, by omega⟩
              simpa [tailOf, show m + (j.val - m) = j.val by omega] using hj'
        have hrem_sum : ∑ rwk ∈ remWalks, v (rwk.1 (Fin.last rem)) = β ^ rem * v qend := by
          have hwalk_sum : ∑ rwk ∈ remWalks, v (rwk.1 (Fin.last rem)) =
              ∑ q : C, ((M ^ rem) qend q) * v q := by
            let part : C → Finset ((Fin (rem + 1) → C) × (Fin rem → A)) :=
              fun q ↦ (Set.toFinite (classWalkSet B C rem qend q)).toFinset
            have hW_eq : remWalks = Finset.univ.biUnion part := by
              ext rwk
              simp only [remWalks, remWalks_set, Finset.mem_biUnion, Finset.mem_univ, true_and,
                part, Set.Finite.mem_toFinset, mem_ofPred_eq, mem_classWalkSet_iff]
              exact ⟨fun ⟨h0, he⟩ ↦ ⟨rwk.1 (Fin.last rem), h0, rfl, he⟩,
                fun ⟨_, h0, _, he⟩ ↦ ⟨h0, he⟩⟩
            have hdisj :
                ∀ q ∈ Finset.univ, ∀ q' ∈ Finset.univ, q ≠ q' → Disjoint (part q) (part q') :=
              fun q _ q' _ hne ↦ Finset.disjoint_left.mpr fun walk h1 h2 ↦ by
                simp only [part, Set.Finite.mem_toFinset, mem_classWalkSet_iff] at h1 h2
                exact hne (h1.2.1.symm.trans h2.2.1)
            rw [hW_eq, Finset.sum_biUnion hdisj]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            have hconst : ∀ walk ∈ part q, v (walk.1 (Fin.last rem)) = v q := fun walk hw ↦ by
              simp only [part, Set.Finite.mem_toFinset, mem_classWalkSet_iff] at hw
              rw [hw.2.1]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
              ← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_classWalkSet_eq_pow]
          rw [hwalk_sum]
          calc ∑ q : C, (M ^ rem) qend q * v q
              = ((M ^ rem) *ᵥ v) qend := by simp [Matrix.mulVec, dotProduct]
            _ = β ^ rem * v qend := by rw [hpow_eig rem, Pi.smul_apply, smul_eq_mul]
        let S_tw := (W_M.filter (hit i)).filter (fun walk ↦ trunc walk = tw)
        have hsum_le_rem :
            ∑ walk ∈ S_tw, v (walk.1 (Fin.last M₁)) ≤
              ∑ rwk ∈ remWalks, v (rwk.1 (Fin.last rem)) := by
          have hterm_eq : ∀ walk ∈ S_tw,
              v (walk.1 (Fin.last M₁)) = v ((tailOf walk).1 (Fin.last rem)) := fun walk _ ↦ by
            congr 2
            exact congrArg walk.1 (Fin.ext (by simp [Fin.last, hrem_add]))
          rw [Finset.sum_congr rfl hterm_eq]
          rw [← Finset.sum_image (f := fun rwk ↦ v (rwk.1 (Fin.last rem))) htail_inj]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun rwk hrwk ↦ by
              obtain ⟨walk, hwalk, rfl⟩ := Finset.mem_image.mp hrwk
              exact htail_mem walk hwalk)
            fun rwk _ _ ↦ (hv_pos _).le
        have hβpos : 0 < β := zero_lt_one.trans hβ1
        have hden_pos : 0 < v c₀C * β ^ M₁ := mul_pos (hv_pos c₀C) (pow_pos hβpos M₁)
        calc ∑ walk ∈ S_tw, weight walk
            = (∑ walk ∈ S_tw, v (walk.1 (Fin.last M₁))) / (v c₀C * β ^ M₁) := by
                simp only [weight, Finset.sum_div]
          _ ≤ (β ^ rem * v qend) / (v c₀C * β ^ M₁) :=
                div_le_div_of_nonneg_right (hsum_le_rem.trans_eq hrem_sum) hden_pos.le
          _ = (v qend / v c₀C) * (β ^ rem / β ^ M₁) := by ring
          _ ≤ (vmax / vmin) * β ^ (- (m : ℤ)) := by
                have hvratio : v qend / v c₀C ≤ vmax / vmin :=
                  div_le_div₀ hvmax_pos.le (hv_bd qend).2 hvmin_pos (hv_bd c₀C).1
                have hpow_eq : β ^ rem / β ^ M₁ = β ^ (- (m : ℤ)) := by
                  rw [← hrem_add, pow_add, zpow_neg, zpow_natCast]
                  field_simp [hβpos.ne']
                rw [hpow_eq]
                exact mul_le_mul_of_nonneg_right hvratio (zpow_nonneg hβpos.le _)
      have hpart_sum :
          ∑ walk ∈ W_M.filter (hit i), weight walk =
            ∑ tw ∈ T_i, ∑ walk ∈ (W_M.filter (hit i)).filter (fun walk ↦ trunc walk = tw),
              weight walk := by
        rw [Finset.sum_fiberwise_of_maps_to (fun walk hw ↦ Finset.mem_image_of_mem trunc hw)]
      have hrs_bound : β ^ (- (m : ℤ)) ≤ (1 / r) ^ s * u i ^ s := by
        have h1 : β ^ (- (m : ℤ)) ≤ u i ^ s := by
          rw [zpow_neg, zpow_natCast, ← inv_pow, ← hrs, ← Real.rpow_natCast,
            ← Real.rpow_mul hr₀.le, mul_comm s (m : ℝ), Real.rpow_mul hr₀.le, Real.rpow_natCast]
          exact Real.rpow_le_rpow (pow_nonneg hr₀.le m) (hm_le i hiF) hs_pos.le
        exact h1.trans (le_mul_of_one_le_left (Real.rpow_nonneg (hu_pos i hiF).le s)
          (Real.one_le_rpow (one_lt_one_div hr₀ hr₁).le hs_pos.le))
      calc ∑ walk ∈ W_M.filter (hit i), weight walk
          = ∑ tw ∈ T_i, ∑ walk ∈ (W_M.filter (hit i)).filter (fun walk ↦ trunc walk = tw),
              weight walk := hpart_sum
        _ ≤ ∑ _tw ∈ T_i, (vmax / vmin) * β ^ (- (m : ℤ)) := Finset.sum_le_sum hfiber_weight
        _ = (T_i.card : ℝ) * ((vmax / vmin) * β ^ (- (m : ℤ))) := by simp
        _ ≤ (L : ℝ) * ((vmax / vmin) * ((1 / r) ^ s * u i ^ s)) := by
            have hnn2 : 0 ≤ vmax / vmin := div_nonneg hvmax_pos.le hvmin_pos.le
            exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hTi_card)
              (mul_nonneg hnn2 (zpow_nonneg (zero_lt_one.trans hβ1).le _))).trans
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrs_bound hnn2)
                (Nat.cast_nonneg L))
        _ ≤ ((L + 1 : ℕ) : ℝ) * (vmax / vmin) * (1 / r) ^ s * u i ^ s := by
            have hL1 : (L : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ L
            have hupos : 0 ≤ u i ^ s := Real.rpow_nonneg (hu_pos i hiF).le s
            calc (L : ℝ) * ((vmax / vmin) * ((1 / r) ^ s * u i ^ s))
                = (L : ℝ) * (vmax / vmin) * (1 / r) ^ s * u i ^ s := by ring
              _ ≤ ((L + 1 : ℕ) : ℝ) * (vmax / vmin) * (1 / r) ^ s * u i ^ s := by gcongr
    let Ccov : ℝ := ((L + 1 : ℕ) : ℝ) * (vmax / vmin) * (1 / r) ^ s
    have hCcov_pos : 0 < Ccov := by positivity
    have hsum_ui : (1 : ℝ) ≤ Ccov * ∑ i ∈ F, u i ^ s := by
      rw [Finset.mul_sum]
      exact h1_le.trans (Finset.sum_le_sum hblock_bound)
    have hW₀_eq : W₀ = Ccov⁻¹ := by dsimp [W₀, Ccov]; field_simp [hvmin_pos.ne']
    rw [hW₀_eq, inv_le_iff_one_le_mul₀' hCcov_pos]
    exact hsum_ui
  let s_nn : ℝ≥0 := ⟨s, hs_pos.le⟩
  have hdim_le : (s_nn : ℝ≥0∞) ≤ dimH K :=
    le_dimH_of_hausdorffMeasure_ne_zero (d := s_nn) (by
      change μH[s] K ≠ 0
      exact hmeas_pos.ne')
  have hcoe : ENNReal.ofReal s = (s_nn : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  exact hcoe ▸ hdim_le

/-- For any irreducible nonnegative integer matrix `M` on a nonempty finite index type,
`1 ≤ (spectralRadius ℂ (M.map Complex.ofReal)).toReal` and
`(spectralRadius ℂ (M.map Complex.ofReal)).toReal` is an algebraic integer. -/
theorem one_le_and_isIntegral_perronRoot_of_isIrreducible {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM_irr : M.IsIrreducible)
    (hM_nat : ∀ i j, ∃ n : ℕ, M i j = n) :
    1 ≤ (spectralRadius ℂ (M.map Complex.ofReal)).toReal ∧
      IsIntegral ℤ (spectralRadius ℂ (M.map Complex.ofReal)).toReal := by
  classical
  have hge1 : 1 ≤ (spectralRadius ℂ (M.map Complex.ofReal)).toReal :=
    one_le_spectralRadius_toReal_of_nat_isIrreducible hM_irr hM_nat
  refine ⟨hge1, ?_⟩
  obtain ⟨r, hr, v, hv, hMv⟩ := hM_irr.exists_mulVec_eq_smul
  have hreq : (spectralRadius ℂ (M.map Complex.ofReal)).toReal = r := by
    rw [Matrix.spectralRadius_eq_perronRoot hM_irr hv hMv, ENNReal.toReal_ofReal hr.le]
  rw [hreq]
  choose N hN using hM_nat
  let Mℤ : Matrix ι ι ℤ := Matrix.of fun i j ↦ (N i j : ℤ)
  have hmap : Mℤ.map (Int.castRingHom ℝ) = M := by
    ext i j
    simp [Mℤ, hN i j]
  have hchar : (Mℤ.charpoly).map (Int.castRingHom ℝ) = M.charpoly := by
    rw [← Matrix.charpoly_map, hmap]
  have hv_ne : v ≠ 0 := fun h ↦ (hv (Classical.arbitrary ι)).ne' (congrFun h _)
  have hrootR : M.charpoly.IsRoot r := by
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, ?_⟩
    rw [Matrix.sub_mulVec, hMv]
    ext i
    simp [Matrix.scalar_apply]
  refine ⟨Mℤ.charpoly, Matrix.charpoly_monic Mℤ, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map]
  change (Mℤ.charpoly.map (algebraMap ℤ ℝ)).eval r = 0
  have halg : algebraMap ℤ ℝ = Int.castRingHom ℝ := rfl
  rw [halg, hchar]
  exact hrootR.eq_zero

/-- **Master Mauldin–Williams dimension theorem for irreducible homogeneous graph-directed
systems**: if `B` has `B.accept = Set.univ`, `B.start.Nonempty`, irreducible adjacency matrix,
and bounded walk-hit multiplicity for a homogeneous contracting similarity system `Φ` with ratio
`r ∈ (0, 1)`, then
`dimH (homCodingMap Φ '' B.language) =
  ENNReal.ofReal (Real.log (spectralRadius ℂ (B.adjacencyMatrix.map Complex.ofReal)).toReal /
    Real.log (1 / r))`. -/
theorem dimH_language_eq_of_isIrreducible [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [Fintype Q] [Nonempty Q] [Finite A]
    {Φ : A → X → X} {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hΦ : ∀ a : A, IsContractingSimilarity r (Φ a))
    {B : NBA A Q} (hacc : B.accept = Set.univ) (hinit : B.start.Nonempty)
    (hirr : B.adjacencyMatrix.IsIrreducible) (hmult : HasBoundedWalkHitMultiplicity Φ r B) :
    dimH (homCodingMap Φ '' B.language) =
      ENNReal.ofReal (Real.log (spectralRadius ℂ (B.adjacencyMatrix.map Complex.ofReal)).toReal /
        Real.log (1 / r)) := by
  classical
  have hsub_le : dimH (homCodingMap Φ '' B.language) ≤
      ENNReal.ofReal (Real.log (spectralRadius ℂ (B.adjacencyMatrix.map Complex.ofReal)).toReal /
        Real.log (1 / r)) := by
    refine (dimH_language_le hr₀ hr₁ hΦ hacc).trans (iSup_le fun C ↦ ?_)
    have hlogr : 0 < Real.log (1 / r) := Real.log_pos (one_lt_one_div hr₀ hr₁)
    let _ : Fintype C.val := Fintype.ofFinite C.val
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hlogr.le)
    have hCirr : (B.adjacencyMatrix.submatrix (Subtype.val : C.val → Q)
        (Subtype.val : C.val → Q)).IsIrreducible :=
      isIrreducible_submatrix_of_communicating (fun i j ↦ B.adjacencyMatrix_nonneg i j)
        C.property.2.1 C.property.2.2.1
    obtain ⟨q₀, hq₀⟩ := C.property.1
    have _ : Nonempty C.val := ⟨⟨q₀, hq₀⟩⟩
    exact Real.log_le_log (spectralRadius_toReal_pos_of_isIrreducible hCirr)
      (spectralRadius_toReal_submatrix_le (fun i j ↦ B.adjacencyMatrix_nonneg i j) C.val)
  have huniv_comm : ∀ i ∈ (Set.univ : Set Q), ∀ j ∈ (Set.univ : Set Q),
      Matrix.Communicates B.adjacencyMatrix i j := fun i _ j _ ↦ hirr.communicates i j
  have huniv_closed : ∀ i ∈ (Set.univ : Set Q), ∀ k, k ∉ (Set.univ : Set Q) →
      ¬ Matrix.Communicates B.adjacencyMatrix i k := fun _ _ _ hk _ ↦ hk (Set.mem_univ _)
  obtain ⟨q₀, hq₀⟩ := hinit
  have hsub_set : stateLimitSet Φ B Set.univ q₀ ⊆ homCodingMap Φ '' B.language := by
    rintro x ⟨w, ⟨p, hp0, _, hpath⟩, rfl⟩
    exact ⟨w, (B.mem_language_iff_of_accept_eq_univ hacc w).mpr ⟨p, hp0 ▸ hq₀, hpath⟩, rfl⟩
  let valU : ↥(Set.univ : Set Q) → Q := Subtype.val
  have hle_state : ENNReal.ofReal
      (Real.log (spectralRadius ℂ ((B.adjacencyMatrix.submatrix valU valU).map
        Complex.ofReal)).toReal / Real.log (1 / r)) ≤
      dimH (stateLimitSet Φ B Set.univ q₀) :=
    le_dimH_stateLimitSet_of_isCommunicatingClass hr₀ hr₁ hΦ hmult huniv_comm huniv_closed
      (Set.mem_univ q₀)
  have hper_eq :
      (spectralRadius ℂ ((B.adjacencyMatrix.submatrix valU valU).map Complex.ofReal)).toReal =
        (spectralRadius ℂ (B.adjacencyMatrix.map Complex.ofReal)).toReal := by
    have hnn : ∀ i j, 0 ≤ B.adjacencyMatrix i j := fun i j ↦ B.adjacencyMatrix_nonneg i j
    have hMirr : (B.adjacencyMatrix.submatrix valU valU).IsIrreducible :=
      isIrreducible_submatrix_of_communicating hnn huniv_comm huniv_closed
    obtain ⟨ρ, hρ, v, hv, hMv⟩ := hirr.exists_mulVec_eq_smul
    have h1 : (spectralRadius ℂ (B.adjacencyMatrix.map Complex.ofReal)).toReal = ρ := by
      rw [Matrix.spectralRadius_eq_perronRoot hirr hv hMv, ENNReal.toReal_ofReal hρ.le]
    have hMv_sub : (B.adjacencyMatrix.submatrix valU valU) *ᵥ (fun x ↦ v x.val) =
        ρ • (fun x ↦ v x.val) := by
      ext y
      have hy' : (∑ i : Q, B.adjacencyMatrix y.val i * v i) = ρ * v y.val := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hMv y.val
      change (∑ x : ↥(Set.univ : Set Q), B.adjacencyMatrix y.val x.val * v x.val) = ρ * v y.val
      rw [← hy']
      exact Fintype.sum_equiv (Equiv.Set.univ Q) _ (fun i ↦ B.adjacencyMatrix y.val i * v i)
        fun _ ↦ rfl
    have h2 : (spectralRadius ℂ ((B.adjacencyMatrix.submatrix valU valU).map
        Complex.ofReal)).toReal = ρ := by
      rw [Matrix.spectralRadius_eq_perronRoot hMirr (fun x ↦ hv x.val) hMv_sub,
        ENNReal.toReal_ofReal hρ.le]
    exact h2.trans h1.symm
  rw [hper_eq] at hle_state
  exact le_antisymm hsub_le (hle_state.trans (dimH_mono hsub_set))

/-- **Master Mauldin–Williams algebraic-integer dimension theorem (general reducible Büchi
automaton)**: for any finite-state finite-alphabet full-accepting Büchi automaton `B` and
homogeneous contracting similarity system `Φ` with ratio `r ∈ (0, 1)` satisfying
`HasBoundedWalkHitMultiplicity Φ r B`, there exists an algebraic integer `β ≥ 1`
(`IsIntegral ℤ β`) such that
`dimH (homCodingMap Φ '' B.language) = ENNReal.ofReal (Real.log β / Real.log (1 / r))`. -/
theorem exists_isIntegral_dimH_language_eq [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [Finite Q] [Finite A]
    {Φ : A → X → X} {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hΦ : ∀ a : A, IsContractingSimilarity r (Φ a))
    {B : NBA A Q} (hacc : B.accept = Set.univ)
    (hmult : HasBoundedWalkHitMultiplicity Φ r B) :
    ∃ β : ℝ, 1 ≤ β ∧ IsIntegral ℤ β ∧
      dimH (homCodingMap Φ '' B.language) =
        ENNReal.ofReal (Real.log β / Real.log (1 / r)) := by
  classical
  have _ : Fintype Q := Fintype.ofFinite Q
  let Idx := {C : Set Q // C.Nonempty ∧
    (∀ i ∈ C, ∀ j ∈ C, Matrix.Communicates B.adjacencyMatrix i j) ∧
    (∀ i ∈ C, ∀ k, k ∉ C → ¬ Matrix.Communicates B.adjacencyMatrix i k) ∧
    ∃ q₀ ∈ B.start, ∃ c ∈ C, ∃ w : List A, B.HasFiniteRun q₀ c w}
  by_cases hne : Nonempty Idx
  · have hIdx_fin : Finite Idx := by
      let rep : Idx → Q := fun C ↦ C.property.1.some
      have hinj : Function.Injective rep := fun C₁ C₂ heq ↦ by
        apply Subtype.ext
        have hm₁ : rep C₁ ∈ C₁.val := C₁.property.1.some_mem
        have hm₂ : rep C₂ ∈ C₂.val := C₂.property.1.some_mem
        rw [← heq] at hm₂
        ext y
        constructor
        · intro hy; by_contra hy₂
          exact C₂.property.2.2.1 _ hm₂ y hy₂ (C₁.property.2.1 _ hm₁ y hy)
        · intro hy; by_contra hy₁
          exact C₁.property.2.2.1 _ hm₁ y hy₁ (C₂.property.2.1 _ hm₂ y hy)
      exact Finite.of_injective rep hinj
    have _ : Fintype Idx := Fintype.ofFinite Idx
    let _ : Nonempty Idx := hne
    let per : Idx → ℝ := fun C ↦
      let _ : Fintype C.val := Fintype.ofFinite C.val
      (spectralRadius ℂ ((B.adjacencyMatrix.submatrix (Subtype.val : C.val → Q)
        (Subtype.val : C.val → Q)).map Complex.ofReal)).toReal
    obtain ⟨C₀, _, hC₀_max⟩ := Finset.exists_max_image Finset.univ per Finset.univ_nonempty
    let _ : Fintype C₀.val := Fintype.ofFinite C₀.val
    have hC₀_irr : (B.adjacencyMatrix.submatrix (Subtype.val : C₀.val → Q)
        (Subtype.val : C₀.val → Q)).IsIrreducible :=
      isIrreducible_submatrix_of_communicating (fun i j ↦ B.adjacencyMatrix_nonneg i j)
        C₀.property.2.1 C₀.property.2.2.1
    obtain ⟨q₀_C, hq₀_C⟩ := C₀.property.1
    have _ : Nonempty C₀.val := ⟨⟨q₀_C, hq₀_C⟩⟩
    obtain ⟨hge1, hint⟩ := one_le_and_isIntegral_perronRoot_of_isIrreducible hC₀_irr
      (fun i j ↦ ⟨{a : A | j.val ∈ B.step i.val a}.ncard, B.adjacencyMatrix_apply i.val j.val⟩)
    refine ⟨per C₀, hge1, hint, ?_⟩
    have hlogr : 0 < Real.log (1 / r) := Real.log_pos (one_lt_one_div hr₀ hr₁)
    have hle : dimH (homCodingMap Φ '' B.language) ≤
        ENNReal.ofReal (Real.log (per C₀) / Real.log (1 / r)) := by
      refine (dimH_language_le hr₀ hr₁ hΦ hacc).trans (iSup_le fun C ↦ ?_)
      let _ : Fintype C.val := Fintype.ofFinite C.val
      have hC_irr : (B.adjacencyMatrix.submatrix (Subtype.val : C.val → Q)
          (Subtype.val : C.val → Q)).IsIrreducible :=
        isIrreducible_submatrix_of_communicating (fun i j ↦ B.adjacencyMatrix_nonneg i j)
          C.property.2.1 C.property.2.2.1
      obtain ⟨qC, hqC⟩ := C.property.1
      have _ : Nonempty C.val := ⟨⟨qC, hqC⟩⟩
      have hposC : 0 < per C := spectralRadius_toReal_pos_of_isIrreducible hC_irr
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (Real.log_le_log hposC (hC₀_max C (Finset.mem_univ C))) hlogr.le)
    obtain ⟨q_init, hq_init, c₀, hc₀, w₀, hpath₀⟩ := C₀.property.2.2.2
    have hsub_set : wordMap Φ w₀ '' stateLimitSet Φ B C₀.val c₀ ⊆
        homCodingMap Φ '' B.language := by
      rintro y ⟨x, ⟨w, ⟨p, hp0, _, hpath⟩, rfl⟩, rfl⟩
      let w' : ℕ → A := fun n ↦
        if h : n < w₀.length then w₀.get ⟨n, h⟩ else w (n - w₀.length)
      obtain ⟨p₀, hp₀_0, hp₀_l, hp₀_e⟩ :=
        (B.hasFiniteRun_iff_exists_finSeq q_init w₀ c₀).mp hpath₀
      let r' : ℕ → Q := fun n ↦
        if h : n ≤ w₀.length then p₀ ⟨n, Nat.lt_succ_of_le h⟩ else p (n - w₀.length)
      have hr'0 : r' 0 ∈ B.start := by simpa [r', hp₀_0] using hq_init
      have hr'path : B.IsInfiniteRun w' r' := fun k ↦ by
        by_cases hk : k < w₀.length
        · have hk1 : k + 1 ≤ w₀.length := by omega
          have hwk : w' k = w₀.get ⟨k, hk⟩ := by simp [w', hk]
          have hrk : r' k = p₀ ⟨k, Nat.lt_succ_of_le hk.le⟩ := by simp [r', hk.le]
          have hrk1 : r' (k + 1) = p₀ ⟨k + 1, Nat.lt_succ_of_le hk1⟩ := by simp [r', hk1]
          rw [hwk, hrk, hrk1]
          exact hp₀_e ⟨k, hk⟩
        · have hge : w₀.length ≤ k := not_lt.mp hk
          have hwk : w' k = w (k - w₀.length) := by simp [w', hk]
          have hk1_not : ¬ (k + 1 ≤ w₀.length) := by omega
          have hrk1 : r' (k + 1) = p (k + 1 - w₀.length) := by simp [r', hk1_not]
          rcases Nat.eq_or_lt_of_le hge with rfl | hgt
          · have hrk : r' w₀.length = p₀ (Fin.last w₀.length) := by
              simp [r', show Fin.last w₀.length = ⟨w₀.length, Nat.lt_succ_self _⟩ from rfl]
            rw [hwk, hrk, hrk1, hp₀_l, Nat.sub_self, show w₀.length + 1 - w₀.length = 1 by omega,
              ← hp0]
            exact hpath 0
          · have hk_not : ¬ (k ≤ w₀.length) := by omega
            have hrk : r' k = p (k - w₀.length) := by simp [r', hk_not]
            rw [hwk, hrk, hrk1, show k + 1 - w₀.length = k - w₀.length + 1 by omega]
            exact hpath (k - w₀.length)
      refine ⟨w', (B.mem_language_iff_of_accept_eq_univ hacc w').mpr ⟨r', hr'0, hr'path⟩, ?_⟩
      have hlist : (List.ofFn fun i : Fin w₀.length ↦ w' i) = w₀ := by
        apply List.ext_getElem
        · simp
        · intro i _ hi2
          have hi : i < w₀.length := hi2
          rw [List.getElem_ofFn]
          simp [w', hi]
      have hshift : (fun k ↦ w' (w₀.length + k)) = w := by
        ext k
        simp [w', show ¬ (w₀.length + k < w₀.length) by omega]
      rw [homCodingMap_shift hr₀ hr₁ hΦ w₀.length w', hlist, hshift]
    have hge_low : ENNReal.ofReal (Real.log (per C₀) / Real.log (1 / r)) ≤
        dimH (homCodingMap Φ '' B.language) := by
      have h1 := le_dimH_stateLimitSet_of_isCommunicatingClass hr₀ hr₁ hΦ hmult
        C₀.property.2.1 C₀.property.2.2.1 hc₀
      rw [← dimH_image_wordMap hr₀ hΦ w₀] at h1
      exact h1.trans (dimH_mono hsub_set)
    exact le_antisymm hle hge_low
  · have hemp : B.language = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
      obtain ⟨r, hr0, hrpath⟩ := (B.mem_language_iff_of_accept_eq_univ hacc w).mp hw
      obtain ⟨N, C, hCne, hCcomm, hCclosed, hpref, htail⟩ :=
        NBA.exists_communicatingClass_tail_of_isInfiniteRun hrpath
      exact hne ⟨⟨C, hCne, hCcomm, hCclosed, r 0, hr0, r N, htail N le_rfl,
        List.ofFn fun i : Fin N ↦ w i, hpref⟩⟩
    rw [hemp, image_empty, dimH_empty]
    refine ⟨1, le_rfl, isIntegral_one, ?_⟩
    simp

end MauldinWilliams

end Dynamics
