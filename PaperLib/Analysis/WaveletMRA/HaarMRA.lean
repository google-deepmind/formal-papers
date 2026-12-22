module

public import PaperLib.Analysis.WaveletMRA.MallatWavelet

/-!
# Haar Multiresolution Analysis and Haar Wavelet Hilbert Basis

Constructs the classical Haar multiresolution analysis (MRA) in $L^2(\mathbb{R}, \mathbb{C})$
from the scaling function $\varphi = \mathbf{1}_{[0, 1)}$ (`haarScalingLp`), defines the nested
dyadic piecewise-constant subspaces $V_k = \overline{\mathrm{span}}\{D_{2^k} T_n \varphi : n \in
\mathbb{Z}\}$, proves the five complex dyadic MRA axioms (`haarMRA_isComplexDyadicMRA`), evaluates
the Haar two-scale scaling and Mallat–Meyer wavelet coefficients, identifies the resulting mother
wavelet as $-\mathbf{1}_{[0, 1/2)} + \mathbf{1}_{[1/2, 1)}$ almost everywhere, and constructs the
Haar wavelet Hilbert basis of $L^2(\mathbb{R}, \mathbb{C})$.

## Main declarations

* `MeasureTheory.coeFn_dyadicAtomLp_haarScalingLp`,
  `MeasureTheory.dyadicAtomLp_haarScalingLp_twoScale`:
  almost-everywhere dyadic-interval indicator formula and two-scale refinement identity for
  `dyadicAtomLp haarScalingLp k n`.
* `MeasureTheory.haarMRASpace`, `MeasureTheory.haarMRASpace_def`,
  `MeasureTheory.isClosed_haarMRASpace`, `MeasureTheory.completeSpace_haarMRASpace`,
  `MeasureTheory.dyadicAtomLp_haarScalingLp_mem`, `MeasureTheory.haarMRASpace_mono`,
  `MeasureTheory.haarMRASpace_dilate_iff`,
  `MeasureTheory.iInter_haarMRASpace_eq_singleton_zero`,
  `MeasureTheory.closure_iUnion_haarMRASpace_eq_univ`:
  Haar MRA subspaces and verification of closedness, nesting, dyadic self-similarity, trivial
  intersection, and density.
* `MeasureTheory.haarMRA_isComplexDyadicMRA`:
  verification of `IsComplexDyadicMRA haarMRASpace haarScalingLp`.
* `MeasureTheory.mraScalingCoeff_haarScalingLp`,
  `MeasureTheory.mraScalingCoeff_haarScalingLp_zero`,
  `MeasureTheory.mraScalingCoeff_haarScalingLp_one`,
  `MeasureTheory.mraScalingCoeff_haarScalingLp_of_ne`,
  `MeasureTheory.mraWaveletCoeff_haarScalingLp`,
  `MeasureTheory.mraWaveletCoeff_haarScalingLp_zero`,
  `MeasureTheory.mraWaveletCoeff_haarScalingLp_one`,
  `MeasureTheory.mraWaveletCoeff_haarScalingLp_of_ne`,
  `MeasureTheory.mallatMotherWavelet_haarMRA_eq`,
  `MeasureTheory.coeFn_mallatMotherWavelet_haarMRA`:
  exact Haar scaling and Mallat–Meyer wavelet coefficients and explicit mother wavelet formula.
* `MeasureTheory.haarWaveletHilbertBasis`, `MeasureTheory.haarWaveletHilbertBasis_def`,
  `MeasureTheory.coe_haarWaveletHilbertBasis`, `MeasureTheory.haarScalingLp_mem_haarMRASpace_zero`,
  `MeasureTheory.mallatMotherWavelet_haarMRA_ne_zero`:
  Haar wavelet Hilbert basis of $L^2(\mathbb{R}, \mathbb{C})$ and concrete non-vacuity checks.

## References

* Vikash K. Sahu, Waseem Z. Lone, Amit K. Verma, *Special-Affine Wavelets: Multi-Resolution
  Analysis and Function Approximation in L^2(R)*, arXiv:2510.09612 (2025) (source licensed under
  CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace MeasureTheory

section Helpers

private lemma lp_norm_sq_eq_integral_norm_sq (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g x))

private lemma dyadic_mem_Ico_iff (k n : ℤ) (x : ℝ) :
    (2 : ℝ) ^ k * x - (n : ℝ) ∈ Set.Ico (0 : ℝ) 1 ↔
      x ∈ Set.Ico ((n : ℝ) * (2 : ℝ) ^ (-k)) (((n : ℝ) + 1) * (2 : ℝ) ^ (-k)) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hneg : (2 : ℝ) ^ (-k) = ((2 : ℝ) ^ k)⁻¹ := zpow_neg 2 k
  simp only [Set.mem_Ico, sub_nonneg, sub_lt_iff_lt_add', hneg]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(mul_inv_le_iff₀ hpos).mpr (by linarith),
      (lt_mul_inv_iff₀ hpos).mpr (by linarith)⟩
  · rintro ⟨h1, h2⟩
    rw [mul_comm ((2 : ℝ) ^ k) x]
    exact ⟨(mul_inv_le_iff₀ hpos).mp h1, (lt_mul_inv_iff₀ hpos).mp h2⟩

private lemma dyadic_half_left (k n : ℤ) :
    ((2 * n : ℤ) : ℝ) * (2 : ℝ) ^ (-(k + 1)) = (n : ℝ) * (2 : ℝ) ^ (-k) := by
  push_cast; rw [neg_add, zpow_add₀ two_ne_zero]; norm_num; ring

private lemma dyadic_half_mid (k n : ℤ) :
    (((2 * n : ℤ) : ℝ) + 1) * (2 : ℝ) ^ (-(k + 1)) = ((n : ℝ) + 1 / 2) * (2 : ℝ) ^ (-k) := by
  push_cast; rw [neg_add, zpow_add₀ two_ne_zero]; norm_num; ring

private lemma dyadic_half_right (k n : ℤ) :
    (((2 * n + 1 : ℤ) : ℝ) + 1) * (2 : ℝ) ^ (-(k + 1)) = ((n : ℝ) + 1) * (2 : ℝ) ^ (-k) := by
  push_cast; rw [neg_add, zpow_add₀ two_ne_zero]; norm_num; ring

private lemma rpow_succ_half_eq (k : ℤ) :
    (2 : ℝ) ^ (((k + 1 : ℤ) : ℝ) / 2) = Real.sqrt 2 * (2 : ℝ) ^ ((k : ℝ) / 2) := by
  rw [show (((k + 1 : ℤ) : ℝ) / 2) = (k : ℝ) / 2 + 1 / 2 by push_cast; ring,
    Real.rpow_add two_pos, Real.sqrt_eq_rpow, mul_comm]

private lemma dyadic_Ico_disjoint {k m n : ℤ} (hmn : m ≠ n) :
    Disjoint
      (Set.Ico ((m : ℝ) * (2 : ℝ) ^ (-k)) (((m : ℝ) + 1) * (2 : ℝ) ^ (-k)))
      (Set.Ico ((n : ℝ) * (2 : ℝ) ^ (-k)) (((n : ℝ) + 1) * (2 : ℝ) ^ (-k))) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-k) := zpow_pos two_pos (-k)
  rw [Set.disjoint_left]
  intro x ⟨hm1, hm2⟩ ⟨hn1, hn2⟩
  have h1 : (m : ℝ) < (n : ℝ) + 1 := (mul_lt_mul_iff_of_pos_right hpos).mp (hm1.trans_lt hn2)
  have h2 : (n : ℝ) < (m : ℝ) + 1 := (mul_lt_mul_iff_of_pos_right hpos).mp (hn1.trans_lt hm2)
  have h1' : m < n + 1 := by exact_mod_cast h1
  have h2' : n < m + 1 := by exact_mod_cast h2
  omega

private lemma exists_finset_sum_of_mem_span_range
    {v : ℤ → Lp ℂ 2 (volume : Measure ℝ)}
    {h : Lp ℂ 2 (volume : Measure ℝ)}
    (hh : h ∈ Submodule.span ℂ (Set.range v)) :
    ∃ (s : Finset ℤ) (c : ℤ → ℂ), h = ∑ n ∈ s, c n • v n := by
  classical
  induction hh using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨n, rfl⟩
    exact ⟨{n}, fun _ ↦ 1, by simp⟩
  | zero => exact ⟨∅, fun _ ↦ 0, by simp⟩
  | add x y _ _ hx hy =>
    rcases hx with ⟨s₁, c₁, rfl⟩
    rcases hy with ⟨s₂, c₂, rfl⟩
    refine ⟨s₁ ∪ s₂,
      fun n ↦ (if n ∈ s₁ then c₁ n else 0) + (if n ∈ s₂ then c₂ n else 0), ?_⟩
    simp_rw [add_smul, ite_smul, zero_smul]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_subset Finset.subset_union_left (fun n _ hn ↦ by simp [hn])]
      exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]
    · rw [← Finset.sum_subset Finset.subset_union_right (fun n _ hn ↦ by simp [hn])]
      exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]
  | smul a x _ hx =>
    rcases hx with ⟨s, c, rfl⟩
    exact ⟨s, fun n ↦ a * c n, by simp [Finset.smul_sum, smul_smul]⟩

private lemma floor_mul_zpow_bounds {M m : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ico (-((2 : ℝ) ^ M)) ((2 : ℝ) ^ M)) :
    let N : ℤ := (2 : ℤ) ^ (M + m);
    let n₀ : ℤ := ⌊x * (2 : ℝ) ^ (m : ℤ)⌋;
    -N ≤ n₀ ∧ n₀ < N ∧
      x ∈ Set.Ico ((n₀ : ℝ) * (2 : ℝ) ^ (-(m : ℤ)))
        (((n₀ : ℝ) + 1) * (2 : ℝ) ^ (-(m : ℤ))) := by
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (m : ℤ) := zpow_pos two_pos (m : ℤ)
  have hNK : (((2 : ℤ) ^ (M + m) : ℤ) : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) = (2 : ℝ) ^ M := by
    push_cast
    rw [pow_add, mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero m two_ne_zero),
      mul_one]
  have hmul_lo : -(((2 : ℤ) ^ (M + m) : ℤ) : ℝ) ≤ x * (2 : ℝ) ^ (m : ℤ) := by
    have hx1 : -((2 : ℝ) ^ M) ≤ x := hx.1
    rw [← hNK, ← neg_mul, zpow_neg] at hx1
    exact (mul_inv_le_iff₀ h2m_pos).mp hx1
  have hmul_hi : x * (2 : ℝ) ^ (m : ℤ) < (((2 : ℤ) ^ (M + m) : ℤ) : ℝ) := by
    have hx2 : x < (2 : ℝ) ^ M := hx.2
    rw [← hNK, zpow_neg] at hx2
    exact (lt_mul_inv_iff₀ h2m_pos).mp hx2
  refine ⟨Int.le_floor.mpr (by exact_mod_cast hmul_lo),
    by exact_mod_cast (Int.floor_le (x * (2 : ℝ) ^ (m : ℤ))).trans_lt hmul_hi,
    (by rw [zpow_neg]; exact (mul_inv_le_iff₀ h2m_pos).mpr (Int.floor_le _)),
    (by rw [zpow_neg]; exact (lt_mul_inv_iff₀ h2m_pos).mpr (Int.lt_floor_add_one _))⟩

end Helpers

/-! ### 1. Haar dyadic atoms and two-scale relation -/

section HaarAtoms

/-- Almost-everywhere evaluation formula for `dyadicAtomLp haarScalingLp k n`: it agrees a.e.
with `2^{k / 2}` times the indicator of `[n * 2^{-k}, (n + 1) * 2^{-k})`. -/
theorem coeFn_dyadicAtomLp_haarScalingLp (k n : ℤ) :
    (dyadicAtomLp haarScalingLp k n : ℝ → ℂ) =ᵐ[volume]
      (Set.Ico ((n : ℝ) * (2 : ℝ) ^ (-k)) (((n : ℝ) + 1) * (2 : ℝ) ^ (-k))).indicator
        (fun _ ↦ (((2 : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ)) := by
  have hq1 := (measurePreserving_sub_right (volume : Measure ℝ) (n : ℝ)).quasiMeasurePreserving
  have hq2 := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (zpow_ne_zero k two_ne_zero)
  filter_upwards [coeFn_dyadicAtomLp haarScalingLp k n,
    (hq1.comp hq2).ae_eq_comp coeFn_haarScalingLp] with x hx1 hx2
  dsimp only [Function.comp_apply, smul_eq_mul] at hx2
  rw [hx1, hx2]
  by_cases hmem : x ∈ Set.Ico ((n : ℝ) * (2 : ℝ) ^ (-k)) (((n : ℝ) + 1) * (2 : ℝ) ^ (-k))
  · have hmem' : (2 : ℝ) ^ k * x - (n : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
      (dyadic_mem_Ico_iff k n x).mpr hmem
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', mul_one]
  · have hmem' : (2 : ℝ) ^ k * x - (n : ℝ) ∉ Set.Ico (0 : ℝ) 1 := by
      rwa [dyadic_mem_Ico_iff k n x]
    rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem', mul_zero]

/-- **Two-scale refinement identity for Haar dyadic atoms**:
`dyadicAtomLp haarScalingLp k n = (√2)⁻¹ • (dyadicAtomLp haarScalingLp (k + 1) (2 * n) +
dyadicAtomLp haarScalingLp (k + 1) (2 * n + 1))`. -/
theorem dyadicAtomLp_haarScalingLp_twoScale (k n : ℤ) :
    dyadicAtomLp haarScalingLp k n =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (dyadicAtomLp haarScalingLp (k + 1) (2 * n) +
          dyadicAtomLp haarScalingLp (k + 1) (2 * n + 1)) := by
  apply Lp.ext
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hscale :
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((2 : ℝ) ^ (((k + 1 : ℤ) : ℝ) / 2) : ℝ) : ℂ) =
        (((2 : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, rpow_succ_half_eq, ← mul_assoc, inv_mul_cancel₀ hsq2.ne', one_mul]
  filter_upwards [coeFn_dyadicAtomLp_haarScalingLp k n,
    Lp.coeFn_smul (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      (dyadicAtomLp haarScalingLp (k + 1) (2 * n) +
        dyadicAtomLp haarScalingLp (k + 1) (2 * n + 1)),
    Lp.coeFn_add (dyadicAtomLp haarScalingLp (k + 1) (2 * n))
      (dyadicAtomLp haarScalingLp (k + 1) (2 * n + 1)),
    coeFn_dyadicAtomLp_haarScalingLp (k + 1) (2 * n),
    coeFn_dyadicAtomLp_haarScalingLp (k + 1) (2 * n + 1)] with x hx hsm hadd hL hR
  rw [hx, hsm, Pi.smul_apply, smul_eq_mul, hadd, Pi.add_apply, hL, hR,
    show ((2 * n + 1 : ℤ) : ℝ) = ((2 * n : ℤ) : ℝ) + 1 by push_cast; ring,
    dyadic_half_left, dyadic_half_mid,
    show ((2 * n : ℤ) : ℝ) + 1 + 1 = ((2 * n + 1 : ℤ) : ℝ) + 1 by push_cast; ring,
    dyadic_half_right]
  by_cases h1 : (n : ℝ) * (2 : ℝ) ^ (-k) ≤ x
  · by_cases h2 : x < ((n : ℝ) + 1 / 2) * (2 : ℝ) ^ (-k)
    · have h3 : x < ((n : ℝ) + 1) * (2 : ℝ) ^ (-k) := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (-k) := zpow_pos two_pos (-k)
        linarith
      have mI : x ∈ Set.Ico ((n : ℝ) * (2 : ℝ) ^ (-k)) (((n : ℝ) + 1) * (2 : ℝ) ^ (-k)) :=
        ⟨h1, h3⟩
      have mL : x ∈ Set.Ico ((n : ℝ) * (2 : ℝ) ^ (-k)) (((n : ℝ) + 1 / 2) * (2 : ℝ) ^ (-k)) :=
        ⟨h1, h2⟩
      have mR : x ∉ Set.Ico (((n : ℝ) + 1 / 2) * (2 : ℝ) ^ (-k))
          (((n : ℝ) + 1) * (2 : ℝ) ^ (-k)) := fun ⟨hge, _⟩ ↦ not_le_of_gt h2 hge
      rw [Set.indicator_of_mem mI, Set.indicator_of_mem mL, Set.indicator_of_notMem mR,
        add_zero, hscale]
    · have h2' : ((n : ℝ) + 1 / 2) * (2 : ℝ) ^ (-k) ≤ x := not_lt.mp h2
      by_cases h3 : x < ((n : ℝ) + 1) * (2 : ℝ) ^ (-k)
      · have mI : x ∈ Set.Ico ((n : ℝ) * (2 : ℝ) ^ (-k)) (((n : ℝ) + 1) * (2 : ℝ) ^ (-k)) :=
          ⟨h1, h3⟩
        have mL : x ∉ Set.Ico ((n : ℝ) * (2 : ℝ) ^ (-k))
            (((n : ℝ) + 1 / 2) * (2 : ℝ) ^ (-k)) := fun ⟨_, hlt⟩ ↦ not_lt_of_ge h2' hlt
        have mR : x ∈ Set.Ico (((n : ℝ) + 1 / 2) * (2 : ℝ) ^ (-k))
            (((n : ℝ) + 1) * (2 : ℝ) ^ (-k)) := ⟨h2', h3⟩
        rw [Set.indicator_of_mem mI, Set.indicator_of_notMem mL, Set.indicator_of_mem mR,
          zero_add, hscale]
      · have h3' : ((n : ℝ) + 1) * (2 : ℝ) ^ (-k) ≤ x := not_lt.mp h3
        have mI : x ∉ Set.Ico ((n : ℝ) * (2 : ℝ) ^ (-k)) (((n : ℝ) + 1) * (2 : ℝ) ^ (-k)) :=
          fun ⟨_, hlt⟩ ↦ not_lt_of_ge h3' hlt
        have mL : x ∉ Set.Ico ((n : ℝ) * (2 : ℝ) ^ (-k))
            (((n : ℝ) + 1 / 2) * (2 : ℝ) ^ (-k)) := by
          intro ⟨_, hlt⟩
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (-k) := zpow_pos two_pos (-k)
          linarith
        have mR : x ∉ Set.Ico (((n : ℝ) + 1 / 2) * (2 : ℝ) ^ (-k))
            (((n : ℝ) + 1) * (2 : ℝ) ^ (-k)) := fun ⟨_, hlt⟩ ↦ not_lt_of_ge h3' hlt
        rw [Set.indicator_of_notMem mI, Set.indicator_of_notMem mL, Set.indicator_of_notMem mR,
          add_zero, mul_zero]
  · have mI : x ∉ Set.Ico ((n : ℝ) * (2 : ℝ) ^ (-k)) (((n : ℝ) + 1) * (2 : ℝ) ^ (-k)) :=
      fun ⟨hge, _⟩ ↦ h1 hge
    have mL : x ∉ Set.Ico ((n : ℝ) * (2 : ℝ) ^ (-k)) (((n : ℝ) + 1 / 2) * (2 : ℝ) ^ (-k)) :=
      fun ⟨hge, _⟩ ↦ h1 hge
    have mR : x ∉ Set.Ico (((n : ℝ) + 1 / 2) * (2 : ℝ) ^ (-k))
        (((n : ℝ) + 1) * (2 : ℝ) ^ (-k)) := by
      intro ⟨hge, _⟩
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-k) := zpow_pos two_pos (-k)
      exact h1 (by linarith)
    rw [Set.indicator_of_notMem mI, Set.indicator_of_notMem mL, Set.indicator_of_notMem mR,
      add_zero, mul_zero]

end HaarAtoms

/-! ### 2. Haar MRA subspaces and axioms -/

section HaarMRA

/-- The level-`k` Haar MRA subspace of `L²(ℝ, ℂ)`: the closed `ℂ`-linear span of the dyadic
Haar scaling atoms `n ↦ dyadicAtomLp haarScalingLp k n`. -/
def haarMRASpace (k : ℤ) : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  (Submodule.span ℂ (Set.range (dyadicAtomLp haarScalingLp k))).topologicalClosure

/-- Definitional unfolding of `haarMRASpace`. -/
theorem haarMRASpace_def (k : ℤ) :
    haarMRASpace k =
      (Submodule.span ℂ (Set.range (dyadicAtomLp haarScalingLp k))).topologicalClosure := by
  rfl

/-- Each Haar MRA subspace `haarMRASpace k` is closed in `L²(ℝ, ℂ)`. -/
theorem isClosed_haarMRASpace (k : ℤ) :
    IsClosed (haarMRASpace k : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  rw [haarMRASpace_def]
  exact Submodule.isClosed_topologicalClosure _

/-- Each Haar MRA subspace `haarMRASpace k` is a complete Hilbert space. -/
instance completeSpace_haarMRASpace (k : ℤ) : CompleteSpace (haarMRASpace k) :=
  (isClosed_haarMRASpace k).completeSpace_coe

/-- Every dyadic Haar atom `dyadicAtomLp haarScalingLp k n` belongs to `haarMRASpace k`. -/
@[simp]
theorem dyadicAtomLp_haarScalingLp_mem (k n : ℤ) :
    dyadicAtomLp haarScalingLp k n ∈ haarMRASpace k :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)

/-- **Nesting of the Haar MRA**: `haarMRASpace k ≤ haarMRASpace (k + 1)` for every `k : ℤ`. -/
theorem haarMRASpace_mono (k : ℤ) : haarMRASpace k ≤ haarMRASpace (k + 1) := by
  rw [haarMRASpace_def]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (isClosed_haarMRASpace (k + 1))
  rintro f ⟨n, rfl⟩
  rw [dyadicAtomLp_haarScalingLp_twoScale k n]
  exact (haarMRASpace (k + 1)).smul_mem _ ((haarMRASpace (k + 1)).add_mem
    (dyadicAtomLp_haarScalingLp_mem (k + 1) (2 * n))
    (dyadicAtomLp_haarScalingLp_mem (k + 1) (2 * n + 1)))

/-- **Dyadic self-similarity of the Haar MRA**:
`f ∈ haarMRASpace k ↔ D₂ f ∈ haarMRASpace (k + 1)`. -/
theorem haarMRASpace_dilate_iff (k : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    f ∈ haarMRASpace k ↔
      Lp.dilateLinearIsometryEquiv ℝ ℂ 2 (by norm_num) f ∈ haarMRASpace (k + 1) := by
  let D2 := Lp.dilateLinearIsometryEquiv ℝ ℂ 2 (by norm_num)
  constructor
  · intro hf
    have hsub : Submodule.span ℂ (Set.range (dyadicAtomLp haarScalingLp k)) ≤
        (haarMRASpace (k + 1)).comap D2.toLinearMap := by
      rw [Submodule.span_le]
      rintro g ⟨n, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      change D2 (dyadicAtomLp haarScalingLp k n) ∈ haarMRASpace (k + 1)
      rw [dilate2_dyadicAtomLp]
      exact dyadicAtomLp_haarScalingLp_mem (k + 1) n
    have hcl : IsClosed (((haarMRASpace (k + 1)).comap D2.toLinearMap :
        Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))) : Set (Lp ℂ 2 (volume : Measure ℝ))) :=
      (isClosed_haarMRASpace (k + 1)).preimage D2.continuous
    have hle : haarMRASpace k ≤ (haarMRASpace (k + 1)).comap D2.toLinearMap := by
      rw [haarMRASpace_def]
      exact Submodule.topologicalClosure_minimal _ hsub hcl
    exact hle hf
  · intro hf
    have hsub : Submodule.span ℂ (Set.range (dyadicAtomLp haarScalingLp (k + 1))) ≤
        (haarMRASpace k).comap D2.symm.toLinearMap := by
      rw [Submodule.span_le]
      rintro g ⟨n, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      change D2.symm (dyadicAtomLp haarScalingLp (k + 1) n) ∈ haarMRASpace k
      have hsymm : D2.symm (dyadicAtomLp haarScalingLp (k + 1) n) =
          dyadicAtomLp haarScalingLp k n := by
        rw [← dilate2_dyadicAtomLp haarScalingLp k n]
        exact D2.symm_apply_apply _
      rw [hsymm]
      exact dyadicAtomLp_haarScalingLp_mem k n
    have hcl : IsClosed (((haarMRASpace k).comap D2.symm.toLinearMap :
        Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))) : Set (Lp ℂ 2 (volume : Measure ℝ))) :=
      (isClosed_haarMRASpace k).preimage D2.symm.continuous
    have hle : haarMRASpace (k + 1) ≤ (haarMRASpace k).comap D2.symm.toLinearMap := by
      rw [haarMRASpace_def]
      exact Submodule.topologicalClosure_minimal _ hsub hcl
    have hmem : D2.symm (D2 f) ∈ haarMRASpace k := hle hf
    rwa [D2.symm_apply_apply] at hmem

private lemma dyadicAtomLp_haarScalingLp_norm_sq_integral_le {k : ℤ} {R : ℝ}
    (hR : 0 ≤ R) (hRk : R ≤ (2 : ℝ) ^ (-k))
    {h : Lp ℂ 2 (volume : Measure ℝ)}
    (hh : h ∈ Submodule.span ℂ (Set.range (dyadicAtomLp haarScalingLp k))) :
    ∫ x in Set.Ico (-R) R, ‖h x‖ ^ 2 ≤ 2 * R * (2 : ℝ) ^ k * ‖h‖ ^ 2 := by
  classical
  obtain ⟨s, c, rfl⟩ := exists_finset_sum_of_mem_span_range hh
  let v := dyadicAtomLp haarScalingLp k
  have hv_orth : Orthonormal ℂ v :=
    orthonormal_dyadicAtomLp_level orthonormal_translateLp_haarScalingLp k
  have hcoeff_norm : ∀ m : ℤ, ‖if m ∈ s then c m else 0‖ ≤ ‖∑ n ∈ s, c n • v n‖ := fun m ↦ by
    have hinner : ⟪v m, ∑ n ∈ s, c n • v n⟫_ℂ = if m ∈ s then c m else 0 := by
      rw [inner_sum]
      simp only [inner_smul_right, orthonormal_iff_ite.mp hv_orth m, mul_ite, mul_one, mul_zero]
      simp
    rw [← hinner]
    calc ‖⟪v m, ∑ n ∈ s, c n • v n⟫_ℂ‖
        ≤ ‖v m‖ * ‖∑ n ∈ s, c n • v n‖ := norm_inner_le_norm _ _
      _ = ‖∑ n ∈ s, c n • v n‖ := by rw [hv_orth.norm_eq_one m, one_mul]
  let I : ℤ → Set ℝ :=
    fun n ↦ Set.Ico ((n : ℝ) * (2 : ℝ) ^ (-k)) (((n : ℝ) + 1) * (2 : ℝ) ^ (-k))
  have hae_eval : (⇑(∑ n ∈ s, c n • v n) : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ ∑ n ∈ s, c n * (I n).indicator (fun _ ↦ (((2 : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ)) x := by
    have hsm : ∀ᵐ x ∂volume, ∀ n ∈ s,
        (⇑(c n • v n) : ℝ → ℂ) x =
          c n * (I n).indicator (fun _ ↦ (((2 : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ)) x :=
      (ae_ball_iff s.countable_toSet).mpr fun n _ ↦ by
        filter_upwards [Lp.coeFn_smul (c n) (v n),
          coeFn_dyadicAtomLp_haarScalingLp k n] with x h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    filter_upwards [Lp.coeFn_fun_finsetSum s (fun n ↦ c n • v n), hsm] with x h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun n hn ↦ h2 n hn
  have hsq_rpow : ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
      show ((k : ℝ) / 2) * ((2 : ℕ) : ℝ) = (k : ℝ) by norm_num, Real.rpow_intCast]
  have hae_bd : ∀ᵐ x ∂(volume.restrict (Set.Ico (-R) R)),
      ‖(∑ n ∈ s, c n • v n) x‖ ^ 2 ≤ (2 : ℝ) ^ k * ‖∑ n ∈ s, c n • v n‖ ^ 2 := by
    filter_upwards [ae_restrict_of_ae hae_eval, ae_restrict_mem measurableSet_Ico] with x hx hmem
    rw [hx]
    have hx_le : ∃ m : ℤ, ∀ n ∈ s, n ≠ m → x ∉ I n := by
      by_cases hx0 : x < 0
      · refine ⟨-1, fun n _ hn hmemn ↦ ?_⟩
        have hm : x ∈ I (-1) := by
          simp only [I, Set.mem_Ico, Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_add_cancel,
            zero_mul]
          exact ⟨by linarith [hmem.1], hx0⟩
        exact (Set.disjoint_left.mp (dyadic_Ico_disjoint hn)) hmemn hm
      · refine ⟨0, fun n _ hn hmemn ↦ ?_⟩
        have hm : x ∈ I 0 := by
          simp only [I, Set.mem_Ico, Int.cast_zero, zero_mul, zero_add, one_mul]
          exact ⟨not_lt.mp hx0, by linarith [hmem.2]⟩
        exact (Set.disjoint_left.mp (dyadic_Ico_disjoint hn)) hmemn hm
    obtain ⟨m, hm_disj⟩ := hx_le
    have hsum_single :
        (∑ n ∈ s, c n * (I n).indicator (fun _ ↦ (((2 : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ)) x) =
          (if m ∈ s then c m else 0) * (I m).indicator
            (fun _ ↦ (((2 : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ)) x := by
      by_cases hms : m ∈ s
      · simp only [hms, ↓reduceIte]
        refine Finset.sum_eq_single m (fun n hns hnm ↦ ?_) (fun hmns ↦ absurd hms hmns)
        rw [Set.indicator_of_notMem (hm_disj n hns hnm), mul_zero]
      · simp only [hms, ↓reduceIte, zero_mul]
        refine Finset.sum_eq_zero fun n hns ↦ ?_
        have hnm : n ≠ m := fun heq ↦ hms (heq ▸ hns)
        rw [Set.indicator_of_notMem (hm_disj n hns hnm), mul_zero]
    rw [hsum_single, norm_mul, mul_pow]
    have hind_norm :
        ‖(I m).indicator (fun _ ↦ (((2 : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ)) x‖ ^ 2 ≤ (2 : ℝ) ^ k := by
      by_cases hxIm : x ∈ I m
      · rw [Set.indicator_of_mem hxIm, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg two_pos.le _), hsq_rpow]
      · rw [Set.indicator_of_notMem hxIm, norm_zero, zero_pow two_ne_zero]
        exact (zpow_pos two_pos k).le
    have hcn_sq : ‖if m ∈ s then c m else 0‖ ^ 2 ≤ ‖∑ n ∈ s, c n • v n‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hcoeff_norm m) 2
    calc ‖if m ∈ s then c m else 0‖ ^ 2 *
          ‖(I m).indicator (fun _ ↦ (((2 : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ)) x‖ ^ 2
        ≤ ‖∑ n ∈ s, c n • v n‖ ^ 2 * (2 : ℝ) ^ k :=
          mul_le_mul hcn_sq hind_norm (sq_nonneg _) (sq_nonneg _)
      _ = (2 : ℝ) ^ k * ‖∑ n ∈ s, c n • v n‖ ^ 2 := mul_comm _ _
  have hfin : volume (Set.Ico (-R) R) ≠ ⊤ := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  calc ∫ x in Set.Ico (-R) R, ‖(∑ n ∈ s, c n • v n) x‖ ^ 2
      ≤ ∫ _ in Set.Ico (-R) R, (2 : ℝ) ^ k * ‖∑ n ∈ s, c n • v n‖ ^ 2 :=
        integral_mono_ae ((Lp.memLp _).norm.integrable_sq.integrableOn)
          (integrableOn_const (hs := hfin)) hae_bd
    _ = 2 * R * (2 : ℝ) ^ k * ‖∑ n ∈ s, c n • v n‖ ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le (by linarith)]
        ring

/-- **Trivial intersection of the Haar MRA**: `⋂ k : ℤ, haarMRASpace k = {0}`. -/
theorem iInter_haarMRASpace_eq_singleton_zero :
    (⋂ k : ℤ, (haarMRASpace k : Set (Lp ℂ 2 (volume : Measure ℝ)))) = {0} := by
  ext f
  simp only [Set.mem_iInter, SetLike.mem_coe, Set.mem_singleton_iff]
  refine ⟨fun hf ↦ ?_, fun h k ↦ h ▸ (haarMRASpace k).zero_mem⟩
  have hzero_Ico : ∀ R : ℝ, 0 < R → ∫ x in Set.Ico (-R) R, ‖f x‖ ^ 2 = 0 := by
    intro R hR
    refine le_antisymm ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hpow_tend : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    let bound : ℝ := min R⁻¹ (ε / (8 * R * (‖f‖ + 1) ^ 2 + 1))
    have hbound_pos : 0 < bound := lt_min (inv_pos.mpr hR) (by positivity)
    obtain ⟨n, hn⟩ := (hpow_tend.eventually (gt_mem_nhds hbound_pos)).exists
    set k : ℤ := -(n : ℤ)
    have h2k_eq : (2 : ℝ) ^ k = ((2 : ℝ)⁻¹) ^ n := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    have h2k_lt_Rinv : (2 : ℝ) ^ k < R⁻¹ := h2k_eq ▸ hn.trans_le (min_le_left _ _)
    have h2k_lt_eps : (2 : ℝ) ^ k < ε / (8 * R * (‖f‖ + 1) ^ 2 + 1) :=
      h2k_eq ▸ hn.trans_le (min_le_right _ _)
    have hRk : R ≤ (2 : ℝ) ^ (-k) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
      rw [zpow_neg]
      exact (lt_inv_comm₀ hpos hR).mp h2k_lt_Rinv |>.le
    have hfk :
        f ∈ (Submodule.span ℂ (Set.range (dyadicAtomLp haarScalingLp k))).topologicalClosure := by
      rw [← haarMRASpace_def]
      exact hf k
    let δ : ℝ := min 1 (Real.sqrt (ε / 4))
    have hδ : 0 < δ := lt_min one_pos (Real.sqrt_pos.mpr (by positivity))
    obtain ⟨h, hh_mem, hh_dist⟩ := Metric.mem_closure_iff.mp hfk δ hδ
    have hh_sub : ‖f - h‖ < δ := by simpa [dist_eq_norm] using hh_dist
    have hh_sub_one : ‖f - h‖ ≤ 1 := (hh_sub.le).trans (min_le_left _ _)
    have hh_sub_sq : ‖f - h‖ ^ 2 < ε / 4 := by
      have hlt : ‖f - h‖ < Real.sqrt (ε / 4) := hh_sub.trans_le (min_le_right _ _)
      calc ‖f - h‖ ^ 2 < (Real.sqrt (ε / 4)) ^ 2 :=
            sq_lt_sq' (by linarith [norm_nonneg (f - h), Real.sqrt_nonneg (ε / 4)]) hlt
        _ = ε / 4 := Real.sq_sqrt (by positivity)
    have hh_norm : ‖h‖ ≤ ‖f‖ + 1 := by
      have htri : ‖h‖ ≤ ‖f‖ + ‖f - h‖ := by
        simpa [sub_eq_add_neg] using norm_sub_le f (f - h)
      linarith
    have hpw : ∀ᵐ x ∂(volume.restrict (Set.Ico (-R) R)),
        ‖f x‖ ^ 2 ≤ 2 * ‖(f - h) x‖ ^ 2 + 2 * ‖h x‖ ^ 2 := by
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub f h)] with x hx
      have htri : ‖f x‖ ≤ ‖(f - h) x‖ + ‖h x‖ := by
        have hfx : f x = (f - h) x + h x := by
          rw [hx, Pi.sub_apply, sub_add_cancel]
        rw [hfx]
        exact norm_add_le _ _
      nlinarith [norm_nonneg (f x), norm_nonneg ((f - h) x), norm_nonneg (h x),
        sq_nonneg (‖(f - h) x‖ - ‖h x‖)]
    have hint_le :
        (∫ x in Set.Ico (-R) R, ‖f x‖ ^ 2) ≤
          2 * (∫ x in Set.Ico (-R) R, ‖(f - h) x‖ ^ 2) +
            2 * (∫ x in Set.Ico (-R) R, ‖h x‖ ^ 2) := by
      have hi1 := (Lp.memLp (f - h)).norm.integrable_sq.integrableOn (s := Set.Ico (-R) R)
      have hi2 := (Lp.memLp h).norm.integrable_sq.integrableOn (s := Set.Ico (-R) R)
      have hiSum : IntegrableOn (fun x ↦ 2 * ‖(f - h) x‖ ^ 2 + 2 * ‖h x‖ ^ 2)
          (Set.Ico (-R) R) volume := (hi1.const_mul 2).add (hi2.const_mul 2)
      have hsum := integral_mono_ae ((Lp.memLp f).norm.integrable_sq.integrableOn) hiSum hpw
      simpa only [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul] using hsum
    have hterm1 : (∫ x in Set.Ico (-R) R, ‖(f - h) x‖ ^ 2) ≤ ‖f - h‖ ^ 2 := by
      rw [lp_norm_sq_eq_integral_norm_sq (f - h)]
      exact setIntegral_le_integral (Lp.memLp (f - h)).norm.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)
    have hterm2 : (∫ x in Set.Ico (-R) R, ‖h x‖ ^ 2) ≤ 2 * R * (2 : ℝ) ^ k * (‖f‖ + 1) ^ 2 := by
      have h0 := dyadicAtomLp_haarScalingLp_norm_sq_integral_le hR.le hRk hh_mem
      have hsq_h : ‖h‖ ^ 2 ≤ (‖f‖ + 1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg h) hh_norm 2
      have hcoeff_nn : 0 ≤ 2 * R * (2 : ℝ) ^ k := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
        positivity
      exact h0.trans (mul_le_mul_of_nonneg_left hsq_h hcoeff_nn)
    have hterm2_lt : 4 * R * (2 : ℝ) ^ k * (‖f‖ + 1) ^ 2 < ε / 2 := by
      have hpos_den : 0 < 8 * R * (‖f‖ + 1) ^ 2 + 1 := by positivity
      have hlt : (8 * R * (‖f‖ + 1) ^ 2 + 1) * (2 : ℝ) ^ k < ε := by
        simpa only [mul_comm ((2 : ℝ) ^ k)] using (lt_div_iff₀' hpos_den).mp h2k_lt_eps
      have h2k_pos : 0 < (2 : ℝ) ^ k := zpow_pos two_pos k
      linarith
    refine le_of_lt ?_
    calc ∫ x in Set.Ico (-R) R, ‖f x‖ ^ 2
        ≤ 2 * (∫ x in Set.Ico (-R) R, ‖(f - h) x‖ ^ 2) +
            2 * (∫ x in Set.Ico (-R) R, ‖h x‖ ^ 2) := hint_le
      _ ≤ 2 * ‖f - h‖ ^ 2 + 2 * (2 * R * (2 : ℝ) ^ k * (‖f‖ + 1) ^ 2) := by
          gcongr
      _ = 2 * ‖f - h‖ ^ 2 + 4 * R * (2 : ℝ) ^ k * (‖f‖ + 1) ^ 2 := by ring
      _ < 2 * (ε / 4) + ε / 2 := by linarith [hh_sub_sq, hterm2_lt]
      _ = ε := by ring
  have hae_Ico : ∀ N : ℕ, ∀ᵐ x ∂volume,
      x ∈ Set.Ico (-((N : ℝ) + 1)) ((N : ℝ) + 1) → f x = 0 := fun N ↦ by
    have hR : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hres : (fun x : ℝ ↦ ‖f x‖ ^ 2) =ᵐ[volume.restrict (Set.Ico (-((N : ℝ) + 1)) ((N : ℝ) + 1))]
        0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (Lp.memLp f).norm.integrable_sq.integrableOn).mp (hzero_Ico ((N : ℝ) + 1) hR)
    filter_upwards [(ae_restrict_iff' measurableSet_Ico).mp hres] with x hx hmem
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hx hmem))
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hae_Ico, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx h0
  rw [h0]
  refine hx ⌈|x|⌉₊ ⟨?_, ?_⟩
  · have h1 : -((⌈|x|⌉₊ : ℝ) + 1) < -|x| := by linarith [Nat.le_ceil |x|]
    linarith [neg_abs_le x]
  · have h1 : |x| < (⌈|x|⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil |x|]
    linarith [le_abs_self x]

/-- **Density of the Haar MRA**: `closure (⋃ k : ℤ, haarMRASpace k) = Set.univ`. -/
theorem closure_iUnion_haarMRASpace_eq_univ :
    closure (⋃ k : ℤ, (haarMRASpace k : Set (Lp ℂ 2 (volume : Measure ℝ)))) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun f ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  have hdense := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2)
    (μ := (volume : Measure ℝ)) ENNReal.ofNat_ne_top
  obtain ⟨g₀, hg₀, hdist₀⟩ := Metric.mem_closure_iff.mp
    (hdense.closure_eq ▸ Set.mem_univ f) (ε / 3) (by positivity)
  rcases hg₀ with ⟨φ, rfl⟩
  dsimp only [SchwartzMap.toLpCLM_apply] at hdist₀
  let B : ℕ → Set ℝ := fun M ↦ Set.Ico (-((2 : ℝ) ^ M)) ((2 : ℝ) ^ M)
  let φTrunc : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun M ↦
    ((φ.memLp 2 two_ne_zero volume).indicator measurableSet_Ico.nullMeasurableSet).toLp
      ((B M).indicator (φ : ℝ → ℂ))
  have hnorm_trunc : ∀ M : ℕ, ‖φ.toLp 2 volume - φTrunc M‖ ^ 2 =
      ∫ x : ℝ, ‖(φ : ℝ → ℂ) x - (B M).indicator (φ : ℝ → ℂ) x‖ ^ 2 := fun M ↦ by
    rw [lp_norm_sq_eq_integral_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (φ.toLp 2 volume) (φTrunc M),
      φ.coeFn_toLp (p := 2) two_ne_zero volume,
      ((φ.memLp 2 two_ne_zero volume).indicator measurableSet_Ico.nullMeasurableSet).coeFn_toLp]
      with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have htend_trunc : Tendsto (fun M : ℕ ↦ ‖φ.toLp 2 volume - φTrunc M‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hnorm_trunc]
    rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖(φ : ℝ → ℂ) x‖ ^ 2)
      (fun M ↦ ((φ.continuous.aestronglyMeasurable.sub
        (φ.continuous.aestronglyMeasurable.indicator measurableSet_Ico)).norm.pow 2))
      (φ.memLp 2 two_ne_zero volume).norm.integrable_sq
      (fun M ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hmem : x ∈ B M
      · simp [Set.indicator_of_mem hmem]
      · simp [Set.indicator_of_notMem hmem]
    · have hgrow : Tendsto (fun M : ℕ ↦ (2 : ℝ) ^ M) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt one_lt_two
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hgrow.eventually (eventually_gt_atTop |x|)] with M hM
      have hmem : x ∈ B M := ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
      simp [Set.indicator_of_mem hmem]
  obtain ⟨M, hM_sq⟩ := (htend_trunc.eventually (gt_mem_nhds (sq_pos_of_pos (show 0 < ε / 3 by
    positivity)))).exists
  have hM : ‖φ.toLp 2 volume - φTrunc M‖ < ε / 3 := by
    nlinarith [norm_nonneg (φ.toLp 2 volume - φTrunc M)]
  set K : ℝ := (2 : ℝ) ^ M
  let η : ℝ := ε / (3 * Real.sqrt (2 * K + 1))
  have hunif : UniformContinuousOn (φ : ℝ → ℂ) (Set.Icc (-K) K) :=
    isCompact_Icc.uniformContinuousOn_of_continuous φ.continuous.continuousOn
  obtain ⟨δ, hδ_pos, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif η (by positivity)
  have hpow_tend : Tendsto (fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨m, hm_lt⟩ := (hpow_tend.eventually (gt_mem_nhds hδ_pos)).exists
  have hm_zpow : (2 : ℝ) ^ (-(m : ℤ)) < δ := by rwa [zpow_neg, zpow_natCast, ← inv_pow]
  set N : ℤ := (2 : ℤ) ^ (M + m)
  let c : ℤ → ℂ := fun n ↦
    (((2 : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * φ ((n : ℝ) * (2 : ℝ) ^ (-(m : ℤ)))
  let g : Lp ℂ 2 (volume : Measure ℝ) :=
    ∑ n ∈ Finset.Ico (-N) N, c n • dyadicAtomLp haarScalingLp (m : ℤ) n
  have hg_mem : g ∈ ⋃ k : ℤ, (haarMRASpace k : Set (Lp ℂ 2 (volume : Measure ℝ))) :=
    Set.mem_iUnion.mpr ⟨(m : ℤ), SetLike.mem_coe.mpr (Submodule.sum_mem _ fun n _ ↦
      (haarMRASpace (m : ℤ)).smul_mem _ (dyadicAtomLp_haarScalingLp_mem (m : ℤ) n))⟩
  have hNK : (N : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) = K := by
    simp only [N, K]; push_cast
    rw [pow_add, mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero m two_ne_zero),
      mul_one]
  let I : ℤ → Set ℝ :=
    fun n ↦ Set.Ico ((n : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) (((n : ℝ) + 1) * (2 : ℝ) ^ (-(m : ℤ)))
  have hg_ae : (g : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ if x ∈ B M then φ ((⌊x * (2 : ℝ) ^ (m : ℤ)⌋ : ℝ) * (2 : ℝ) ^ (-(m : ℤ)))
        else 0 := by
    have hsm : ∀ᵐ x ∂volume, ∀ n ∈ Finset.Ico (-N) N,
        (⇑(c n • dyadicAtomLp haarScalingLp (m : ℤ) n) : ℝ → ℂ) x =
          c n * (I n).indicator (fun _ ↦ (((2 : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ)) x :=
      (ae_ball_iff (Finset.Ico (-N) N).countable_toSet).mpr fun n _ ↦ by
        filter_upwards [Lp.coeFn_smul (c n) (dyadicAtomLp haarScalingLp (m : ℤ) n),
          coeFn_dyadicAtomLp_haarScalingLp (m : ℤ) n] with x h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, h2]
        rfl
    have hrpow_cancel :
        (((2 : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * (((2 : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add two_pos, neg_div, neg_add_cancel, Real.rpow_zero,
        Complex.ofReal_one]
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.Ico (-N) N)
        (fun n ↦ c n • dyadicAtomLp haarScalingLp (m : ℤ) n), hsm] with x hsum hterms
    rw [hsum]
    have hsum_eq :
        (∑ n ∈ Finset.Ico (-N) N,
            (⇑(c n • dyadicAtomLp haarScalingLp (m : ℤ) n) : ℝ → ℂ) x) =
          ∑ n ∈ Finset.Ico (-N) N,
            c n * (I n).indicator (fun _ ↦ (((2 : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ)) x :=
      Finset.sum_congr rfl fun n hn ↦ hterms n hn
    rw [hsum_eq]
    by_cases hxB : x ∈ B M
    · simp only [hxB, ↓reduceIte]
      obtain ⟨hn₀_lo, hn₀_hi, hx_in⟩ := floor_mul_zpow_bounds (m := m) hxB
      let n₀ : ℤ := ⌊x * (2 : ℝ) ^ (m : ℤ)⌋
      have hn₀_mem : n₀ ∈ Finset.Ico (-N) N := Finset.mem_Ico.mpr ⟨hn₀_lo, hn₀_hi⟩
      rw [Finset.sum_eq_single n₀ (fun n _ hne ↦ ?_) (fun hnm ↦ absurd hn₀_mem hnm),
        Set.indicator_of_mem hx_in]
      · dsimp only [c]
        rw [mul_assoc, mul_comm (φ _), ← mul_assoc, hrpow_cancel, one_mul]
      · rw [Set.indicator_of_notMem, mul_zero]
        intro hxn
        exact (Set.disjoint_left.mp (dyadic_Ico_disjoint hne)) hxn hx_in
    · simp only [hxB, ↓reduceIte]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [Set.indicator_of_notMem, mul_zero]
      intro hxn
      apply hxB
      rw [Finset.mem_Ico] at hn
      have h2m_neg_pos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := zpow_pos two_pos (-(m : ℤ))
      have hlo : -K ≤ (n : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
        rw [← hNK, ← neg_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn.1) h2m_neg_pos.le
      have hhi : ((n : ℝ) + 1) * (2 : ℝ) ^ (-(m : ℤ)) ≤ K := by
        rw [← hNK]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n + 1 ≤ N))
          h2m_neg_pos.le
      exact ⟨hlo.trans hxn.1, hxn.2.trans_le hhi⟩
  have htrunc_sub_sq : ‖φTrunc M - g‖ ^ 2 ≤ (2 * K) * η ^ 2 := by
    rw [lp_norm_sq_eq_integral_norm_sq]
    have hcongr :
        (∫ x : ℝ, ‖(φTrunc M - g) x‖ ^ 2) =
          ∫ x in B M, ‖(φ : ℝ → ℂ) x -
            φ ((⌊x * (2 : ℝ) ^ (m : ℤ)⌋ : ℝ) * (2 : ℝ) ^ (-(m : ℤ)))‖ ^ 2 := by
      rw [← integral_indicator measurableSet_Ico]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (φTrunc M) g,
        ((φ.memLp 2 two_ne_zero volume).indicator measurableSet_Ico.nullMeasurableSet).coeFn_toLp,
        hg_ae] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
      by_cases hxB : x ∈ B M
      · simp only [hxB, ↓reduceIte]
        rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB]
      · simp only [hxB, ↓reduceIte]
        rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxB, sub_zero,
          norm_zero, zero_pow two_ne_zero]
    rw [hcongr]
    have hae_le : ∀ᵐ x ∂(volume.restrict (B M)),
        ‖(φ : ℝ → ℂ) x -
            φ ((⌊x * (2 : ℝ) ^ (m : ℤ)⌋ : ℝ) * (2 : ℝ) ^ (-(m : ℤ)))‖ ^ 2 ≤ η ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hxB
      have h2m_neg_pos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := zpow_pos two_pos (-(m : ℤ))
      obtain ⟨hn₀_lo, hn₀_hi, hx_ge, hx_lt⟩ := floor_mul_zpow_bounds (m := m) hxB
      let n₀ : ℤ := ⌊x * (2 : ℝ) ^ (m : ℤ)⌋
      have hn₀_lo' : -N ≤ n₀ := hn₀_lo
      have hn₀_hi' : n₀ ≤ N := hn₀_hi.le
      have hx_Icc : x ∈ Set.Icc (-K) K := ⟨hxB.1, hxB.2.le⟩
      have hgrid_Icc : (n₀ : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) ∈ Set.Icc (-K) K := by
        rw [← hNK]
        refine ⟨?_, ?_⟩
        · rw [← neg_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn₀_lo') h2m_neg_pos.le
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn₀_hi') h2m_neg_pos.le
      have hdist_lt : dist x ((n₀ : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx_ge)]
        have hsub_lt : x - (n₀ : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) < (2 : ℝ) ^ (-(m : ℤ)) := by
          linarith
        exact hsub_lt.trans hm_zpow
      have hnorm_lt :
          ‖(φ : ℝ → ℂ) x - φ ((n₀ : ℝ) * (2 : ℝ) ^ (-(m : ℤ)))‖ < η := by
        simpa only [dist_eq_norm] using hδ_unif x hx_Icc _ hgrid_Icc hdist_lt
      exact (sq_lt_sq' (by linarith [norm_nonneg ((φ : ℝ → ℂ) x -
        φ ((n₀ : ℝ) * (2 : ℝ) ^ (-(m : ℤ))))]) hnorm_lt).le
    have hfin : volume (B M) ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
    have hint_lhs : IntegrableOn
        (fun x ↦ ‖(φ : ℝ → ℂ) x -
          φ ((⌊x * (2 : ℝ) ^ (m : ℤ)⌋ : ℝ) * (2 : ℝ) ^ (-(m : ℤ)))‖ ^ 2)
        (B M) volume := by
      have hmeas_g : AEStronglyMeasurable
          (fun x ↦ φ ((⌊x * (2 : ℝ) ^ (m : ℤ)⌋ : ℝ) * (2 : ℝ) ^ (-(m : ℤ))))
          (volume.restrict (B M)) := by
        refine (Lp.aestronglyMeasurable g).restrict.congr ?_
        filter_upwards [ae_restrict_of_ae hg_ae, ae_restrict_mem measurableSet_Ico] with x hx1 hx2
        rw [hx1]; simp only [hx2, ↓reduceIte]
      exact (integrableOn_const (hs := hfin) (C := η ^ 2)).mono'
        ((φ.continuous.aestronglyMeasurable.sub hmeas_g).norm.pow 2)
        (hae_le.mono fun x hx ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
    calc ∫ x in B M, ‖(φ : ℝ → ℂ) x -
          φ ((⌊x * (2 : ℝ) ^ (m : ℤ)⌋ : ℝ) * (2 : ℝ) ^ (-(m : ℤ)))‖ ^ 2
        ≤ ∫ _ in B M, η ^ 2 := integral_mono_ae hint_lhs (integrableOn_const (hs := hfin)) hae_le
      _ = (2 * K) * η ^ 2 := by
          rw [setIntegral_const, smul_eq_mul,
            Real.volume_real_Ico_of_le (by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) M])]; ring
  have htrunc_sub : ‖φTrunc M - g‖ < ε / 3 := by
    have hsq_lt : (2 * K) * η ^ 2 < (ε / 3) ^ 2 := by
      have hden_pos : 0 < 2 * K + 1 := by positivity
      have hsq_rt : (Real.sqrt (2 * K + 1)) ^ 2 = 2 * K + 1 := Real.sq_sqrt hden_pos.le
      have hmul : (2 * K) * η ^ 2 = (2 * K / (2 * K + 1)) * (ε / 3) ^ 2 := by
        dsimp only [η]; rw [div_pow, mul_pow, hsq_rt]; field_simp [hden_pos.ne']
      rw [hmul]
      have hlt_one : 2 * K / (2 * K + 1) < 1 := (div_lt_one hden_pos).mpr (by linarith)
      nlinarith [sq_pos_of_pos (show 0 < ε / 3 by positivity)]
    nlinarith [norm_nonneg (φTrunc M - g), htrunc_sub_sq.trans_lt hsq_lt]
  refine ⟨g, hg_mem, ?_⟩
  rw [dist_eq_norm]
  have h0 : ‖f - φ.toLp 2 volume‖ < ε / 3 := by simpa [dist_eq_norm] using hdist₀
  linarith [norm_sub_le_norm_sub_add_norm_sub f (φTrunc M) g,
    norm_sub_le_norm_sub_add_norm_sub f (φ.toLp 2 volume) (φTrunc M)]

/-- **Haar MRA Theorem**: the nested dyadic Haar spaces `(haarMRASpace k)_{k ∈ ℤ}` with scaling
function `haarScalingLp` satisfy all axioms of `IsComplexDyadicMRA`. -/
theorem haarMRA_isComplexDyadicMRA : IsComplexDyadicMRA haarMRASpace haarScalingLp := by
  rw [isComplexDyadicMRA_def]
  refine ⟨isClosed_haarMRASpace, haarMRASpace_mono, haarMRASpace_dilate_iff,
    iInter_haarMRASpace_eq_singleton_zero, closure_iUnion_haarMRASpace_eq_univ, ?_⟩
  let v : ℤ → haarMRASpace 0 :=
    fun n ↦ ⟨dyadicAtomLp haarScalingLp 0 n, dyadicAtomLp_haarScalingLp_mem 0 n⟩
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro m n
    exact orthonormal_iff_ite.mp
      (orthonormal_dyadicAtomLp_level orthonormal_translateLp_haarScalingLp 0) m n
  have hbot : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    have horth_span :
        (Submodule.span ℂ (Set.range (dyadicAtomLp haarScalingLp 0)) :
            Set (Lp ℂ 2 (volume : Measure ℝ))) ⊆
          {g : Lp ℂ 2 (volume : Measure ℝ) | ⟪(f : Lp ℂ 2 (volume : Measure ℝ)), g⟫_ℂ = 0} := by
      intro g hg
      change ⟪(f : Lp ℂ 2 (volume : Measure ℝ)), g⟫_ℂ = 0
      obtain ⟨s, c, rfl⟩ := exists_finset_sum_of_mem_span_range hg
      rw [inner_sum]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [inner_smul_right]
      have h0 : ⟪(f : Lp ℂ 2 (volume : Measure ℝ)), dyadicAtomLp haarScalingLp 0 n⟫_ℂ = 0 :=
        inner_eq_zero_symm.mp
          ((Submodule.mem_orthogonal _ f).mp hf (v n) (Submodule.subset_span ⟨n, rfl⟩))
      rw [h0, mul_zero]
    have hclosed : IsClosed
        {g : Lp ℂ 2 (volume : Measure ℝ) | ⟪(f : Lp ℂ 2 (volume : Measure ℝ)), g⟫_ℂ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hcl_sub :
        closure (Submodule.span ℂ (Set.range (dyadicAtomLp haarScalingLp 0)) :
            Set (Lp ℂ 2 (volume : Measure ℝ))) ⊆
          {g : Lp ℂ 2 (volume : Measure ℝ) | ⟪(f : Lp ℂ 2 (volume : Measure ℝ)), g⟫_ℂ = 0} :=
      hclosed.closure_subset_iff.mpr horth_span
    have hf_mem : (f : Lp ℂ 2 (volume : Measure ℝ)) ∈
        closure (Submodule.span ℂ (Set.range (dyadicAtomLp haarScalingLp 0)) :
          Set (Lp ℂ 2 (volume : Measure ℝ))) := by
      rw [← Submodule.topologicalClosure_coe, ← haarMRASpace_def]
      exact f.property
    have hself : ⟪(f : Lp ℂ 2 (volume : Measure ℝ)), (f : Lp ℂ 2 (volume : Measure ℝ))⟫_ℂ = 0 :=
      hcl_sub hf_mem
    ext1
    exact inner_self_eq_zero.mp hself
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hv hbot, fun n ↦ ?_⟩
  have hcoe := congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv hbot) n
  have hval : (HilbertBasis.mkOfOrthogonalEqBot hv hbot n : Lp ℂ 2 (volume : Measure ℝ)) =
      (v n : Lp ℂ 2 (volume : Measure ℝ)) := congrArg Subtype.val hcoe
  rw [hval]
  exact dyadicAtomLp_zero haarScalingLp n

end HaarMRA

/-! ### 3. Haar filter coefficients, Mallat–Haar mother wavelet, and wavelet Hilbert basis -/

section HaarBasis

/-- Exact formula for the two-scale scaling coefficients of `haarScalingLp`:
`mraScalingCoeff haarScalingLp n = (√2)⁻¹` for `n ∈ {0, 1}` and `0` otherwise. -/
theorem mraScalingCoeff_haarScalingLp (n : ℤ) :
    mraScalingCoeff haarScalingLp n =
      if n = 0 ∨ n = 1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  rw [mraScalingCoeff_apply]
  have hphi : haarScalingLp =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (dyadicAtomLp haarScalingLp 1 0 + dyadicAtomLp haarScalingLp 1 1) := by
    have h0 := dyadicAtomLp_haarScalingLp_twoScale 0 0
    rw [dyadicAtomLp_zero, Int.cast_zero, Gabor.translateLp_zero, zero_add, mul_zero,
      zero_add] at h0
    exact h0
  have horth := orthonormal_iff_ite.mp
    (orthonormal_dyadicAtomLp_level orthonormal_translateLp_haarScalingLp 1)
  nth_rw 2 [hphi]
  rw [inner_smul_right, inner_add_right, horth n 0, horth n 1]
  by_cases hn0 : n = 0
  · subst hn0
    simp
  · by_cases hn1 : n = 1
    · subst hn1
      simp [hn0]
    · simp [hn0, hn1]

/-- Evaluation of `mraScalingCoeff haarScalingLp` at `n = 0`. -/
theorem mraScalingCoeff_haarScalingLp_zero :
    mraScalingCoeff haarScalingLp 0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rw [mraScalingCoeff_haarScalingLp]; simp

/-- Evaluation of `mraScalingCoeff haarScalingLp` at `n = 1`. -/
theorem mraScalingCoeff_haarScalingLp_one :
    mraScalingCoeff haarScalingLp 1 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rw [mraScalingCoeff_haarScalingLp]; simp

/-- Vanishing of `mraScalingCoeff haarScalingLp n` for `n ∉ {0, 1}`. -/
theorem mraScalingCoeff_haarScalingLp_of_ne {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) :
    mraScalingCoeff haarScalingLp n = 0 := by
  rw [mraScalingCoeff_haarScalingLp]; simp [hn0, hn1]

/-- Exact formula for the canonical Mallat–Meyer wavelet coefficients of `haarScalingLp`:
`d_0 = -(√2)⁻¹`, `d_1 = (√2)⁻¹`, and `d_k = 0` for `k ∉ {0, 1}`. -/
theorem mraWaveletCoeff_haarScalingLp (k : ℤ) :
    mraWaveletCoeff haarScalingLp k =
      if k = 0 then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else if k = 1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  rw [mraWaveletCoeff_apply, mraScalingCoeff_haarScalingLp]
  by_cases hk0 : k = 0
  · subst hk0; simp [Complex.conj_ofReal]
  · by_cases hk1 : k = 1
    · subst hk1; simp [Complex.conj_ofReal]
    · have hne0 : 1 - k ≠ 0 := by omega
      have hne1 : 1 - k ≠ 1 := by omega
      simp [hk0, hk1, hne0, hne1]

/-- Evaluation of `mraWaveletCoeff haarScalingLp` at `k = 0`. -/
theorem mraWaveletCoeff_haarScalingLp_zero :
    mraWaveletCoeff haarScalingLp 0 = -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rw [mraWaveletCoeff_haarScalingLp]; simp

/-- Evaluation of `mraWaveletCoeff haarScalingLp` at `k = 1`. -/
theorem mraWaveletCoeff_haarScalingLp_one :
    mraWaveletCoeff haarScalingLp 1 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rw [mraWaveletCoeff_haarScalingLp]; simp

/-- Vanishing of `mraWaveletCoeff haarScalingLp k` for `k ∉ {0, 1}`. -/
theorem mraWaveletCoeff_haarScalingLp_of_ne {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    mraWaveletCoeff haarScalingLp k = 0 := by
  rw [mraWaveletCoeff_haarScalingLp]; simp [hk0, hk1]

/-- Exact two-atom formula for `mallatMotherWavelet haarMRA_isComplexDyadicMRA` in `L²(ℝ, ℂ)`:
`ψ = -(√2)⁻¹ • φ_{1, 0} + (√2)⁻¹ • φ_{1, 1}`. -/
theorem mallatMotherWavelet_haarMRA_eq :
    mallatMotherWavelet haarMRA_isComplexDyadicMRA =
      -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • dyadicAtomLp haarScalingLp 1 0 +
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • dyadicAtomLp haarScalingLp 1 1 := by
  have hsum := hasSum_mallatMotherWavelet haarMRA_isComplexDyadicMRA
  have hfin : HasSum (fun k : ℤ ↦ mraWaveletCoeff haarScalingLp k • dyadicAtomLp haarScalingLp 1 k)
      (∑ k ∈ ({0, 1} : Finset ℤ),
        mraWaveletCoeff haarScalingLp k • dyadicAtomLp haarScalingLp 1 k) := by
    refine hasSum_sum_of_ne_finset_zero (s := ({0, 1} : Finset ℤ)) fun k hk ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [mraWaveletCoeff_haarScalingLp_of_ne hk.1 hk.2, zero_smul]
  have heq := hsum.unique hfin
  rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), mraWaveletCoeff_haarScalingLp_zero,
    mraWaveletCoeff_haarScalingLp_one] at heq
  exact heq

/-- **Explicit Haar mother wavelet formula**: `mallatMotherWavelet haarMRA_isComplexDyadicMRA`
agrees almost everywhere on `ℝ` with `-1` on `[0, 1/2)`, `1` on `[1/2, 1)`, and `0` elsewhere. -/
theorem coeFn_mallatMotherWavelet_haarMRA :
    (mallatMotherWavelet haarMRA_isComplexDyadicMRA : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ if x ∈ Set.Ico (0 : ℝ) (1 / 2) then (-1 : ℂ)
        else if x ∈ Set.Ico (1 / 2 : ℝ) 1 then 1 else 0 := by
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hpow : (2 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
  have hmul : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hsq2.ne', Complex.ofReal_one]
  rw [mallatMotherWavelet_haarMRA_eq]
  filter_upwards [Lp.coeFn_add
      (-(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • dyadicAtomLp haarScalingLp 1 0)
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • dyadicAtomLp haarScalingLp 1 1),
    Lp.coeFn_smul (-(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) (dyadicAtomLp haarScalingLp 1 0),
    Lp.coeFn_smul (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) (dyadicAtomLp haarScalingLp 1 1),
    coeFn_dyadicAtomLp_haarScalingLp 1 0,
    coeFn_dyadicAtomLp_haarScalingLp 1 1] with x hadd hsm0 hsm1 h0 h1
  rw [hadd, Pi.add_apply, hsm0, Pi.smul_apply, smul_eq_mul, hsm1, Pi.smul_apply, smul_eq_mul,
    h0, h1]
  have hI0 : Set.Ico (((0 : ℤ) : ℝ) * (2 : ℝ) ^ (-(1 : ℤ)))
      ((((0 : ℤ) : ℝ) + 1) * (2 : ℝ) ^ (-(1 : ℤ))) = Set.Ico (0 : ℝ) (1 / 2) := by norm_num
  have hI1 : Set.Ico (((1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(1 : ℤ)))
      ((((1 : ℤ) : ℝ) + 1) * (2 : ℝ) ^ (-(1 : ℤ))) = Set.Ico (1 / 2 : ℝ) 1 := by norm_num
  rw [hI0, hI1, show ((1 : ℤ) : ℝ) / 2 = (1 : ℝ) / 2 by norm_num, hpow]
  by_cases hx0 : x ∈ Set.Ico (0 : ℝ) (1 / 2)
  · have hx1 : x ∉ Set.Ico (1 / 2 : ℝ) 1 := fun ⟨hge, _⟩ ↦ not_le_of_gt hx0.2 hge
    simp only [hx0, ↓reduceIte]
    rw [Set.indicator_of_mem hx0, Set.indicator_of_notMem hx1, mul_zero, add_zero, neg_mul, hmul]
  · simp only [hx0, ↓reduceIte]
    rw [Set.indicator_of_notMem hx0, mul_zero, zero_add]
    by_cases hx1 : x ∈ Set.Ico (1 / 2 : ℝ) 1
    · simp only [hx1, ↓reduceIte]; rw [Set.indicator_of_mem hx1, hmul]
    · simp only [hx1, ↓reduceIte]; rw [Set.indicator_of_notMem hx1, mul_zero]

/-- **The Haar wavelet Hilbert basis** of `L²(ℝ, ℂ)` indexed by `(k, n) : ℤ × ℤ`, obtained by
applying the Mallat–Meyer construction `mallatWaveletHilbertBasis` to
`haarMRA_isComplexDyadicMRA`. -/
def haarWaveletHilbertBasis : HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  mallatWaveletHilbertBasis haarMRA_isComplexDyadicMRA

/-- Definitional unfolding of `haarWaveletHilbertBasis`. -/
theorem haarWaveletHilbertBasis_def :
    haarWaveletHilbertBasis = mallatWaveletHilbertBasis haarMRA_isComplexDyadicMRA := by rfl

/-- Evaluation of `haarWaveletHilbertBasis` at `(k, n) : ℤ × ℤ` is
`dyadicAtomLp (mallatMotherWavelet haarMRA_isComplexDyadicMRA) k n`. -/
@[simp, grind =]
theorem coe_haarWaveletHilbertBasis (k n : ℤ) :
    haarWaveletHilbertBasis (k, n) =
      dyadicAtomLp (mallatMotherWavelet haarMRA_isComplexDyadicMRA) k n := by
  rw [haarWaveletHilbertBasis_def]
  exact coe_mallatWaveletHilbertBasis haarMRA_isComplexDyadicMRA k n

/-- Concrete non-vacuity check: `haarScalingLp` belongs to `haarMRASpace 0`. -/
theorem haarScalingLp_mem_haarMRASpace_zero : haarScalingLp ∈ haarMRASpace 0 := by
  simpa only [dyadicAtomLp_zero, Int.cast_zero, Gabor.translateLp_zero] using
    dyadicAtomLp_haarScalingLp_mem 0 0

/-- Concrete non-vacuity check: `mallatMotherWavelet haarMRA_isComplexDyadicMRA` is nonzero in
`L²(ℝ, ℂ)`. -/
theorem mallatMotherWavelet_haarMRA_ne_zero :
    mallatMotherWavelet haarMRA_isComplexDyadicMRA ≠ 0 := by
  intro hzero
  have h1 : ‖haarWaveletHilbertBasis (0, 0)‖ = 1 := haarWaveletHilbertBasis.orthonormal.1 (0, 0)
  rw [coe_haarWaveletHilbertBasis, dyadicAtomLp_zero, Int.cast_zero, Gabor.translateLp_zero,
    hzero, norm_zero] at h1
  exact zero_ne_one h1

end HaarBasis

end MeasureTheory
