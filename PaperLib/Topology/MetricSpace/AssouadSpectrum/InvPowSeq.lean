module

public import PaperLib.Topology.MetricSpace.AssouadSpectrum.Continuity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Assouad Spectrum of Polynomial Sequences $F_p = \{(n + 1)^{-p} \mid n \in \mathbb{N}\}$

Computes the exact fractal dimensions, Assouad spectra, phase-transition threshold, and
three-parameter Assouad spectrum property for the polynomial sequences
$F_p = \{(n + 1)^{-p} \mid n \in \mathbb{N}\} \subset \mathbb{R}$ ($p > 0$).

## Main declarations

- `Metric.invPowSeq`: the polynomial sequence $F_p = \{(n + 1)^{-p} \mid n \in \mathbb{N}\}$,
  with `Metric.invPowSeq_def`, `Metric.mem_invPowSeq`, `Metric.invPowSeq_subset_Icc_zero_one`, and
  `Metric.isBounded_invPowSeq`.
- `Metric.assouadSpectrum_invPowSeq`, `Metric.upperAssouadSpectrum_invPowSeq`: exact Assouad and
  upper Assouad spectra $\min(1 / ((1 + p)(1 - \theta)), 1)$ for $\theta \in (0, 1)$.
- `Metric.upperBoxDim_invPowSeq`, `Metric.quasiAssouadDim_invPowSeq`,
  `Metric.assouadDim_invPowSeq`: exact upper box dimension $1 / (1 + p)$, quasi-Assouad dimension
  $1$, and Assouad dimension $1$.
- `Metric.assouadPhaseTransition_invPowSeq`,
  `Metric.hasThreeParameterAssouadSpectrum_invPowSeq`: exact phase-transition threshold
  $p / (1 + p)$ and the three-parameter Assouad spectrum property.
-/

@[expose] public section

open Bornology Filter Set
open scoped ENNReal NNReal Topology

namespace Metric

private lemma nnreal_rpow_pos {x : ℝ≥0} (hx : 0 < x) (p : ℝ) : 0 < x ^ p := by
  rw [← NNReal.coe_pos, NNReal.coe_rpow]; exact Real.rpow_pos_of_pos hx p

private lemma externalCoveringNumber_union_le {X : Type*} [PseudoMetricSpace X] (r : ℝ≥0)
    (U V : Set X) :
    externalCoveringNumber r (U ∪ V) ≤
      externalCoveringNumber r U + externalCoveringNumber r V := by
  by_cases hU : externalCoveringNumber r U = ⊤; · simp [hU]
  by_cases hV : externalCoveringNumber r V = ⊤; · simp [hV]
  have hex : ∀ {W : Set X}, externalCoveringNumber r W ≠ ⊤ →
      ∃ C : Set X, IsCover r W C ∧ C.encard = externalCoveringNumber r W := fun {W} hW ↦ by
    simp only [externalCoveringNumber, ne_eq, iInf_eq_top, encard_eq_top_iff, not_forall,
      not_infinite] at hW
    obtain ⟨C', hC'_cov, _⟩ := hW
    have : Nonempty { s : Set X // IsCover r W s } := ⟨C', hC'_cov⟩
    obtain ⟨C, hC⟩ :=
      ENat.exists_eq_iInf (fun C : { s : Set X // IsCover r W s } ↦ (C : Set X).encard)
    exact ⟨C, C.property, by rw [hC]; simp_rw [iInf_subtype]; rfl⟩
  obtain ⟨C₁, hC₁, hc₁⟩ := hex hU
  obtain ⟨C₂, hC₂, hc₂⟩ := hex hV
  have hcov : IsCover r (U ∪ V) (C₁ ∪ C₂) := by
    rw [isCover_iff_subset_iUnion_closedBall] at hC₁ hC₂ ⊢
    rintro x (hx | hx)
    · rcases mem_iUnion₂.mp (hC₁ hx) with ⟨y, hy, hxy⟩
      exact mem_iUnion₂.mpr ⟨y, .inl hy, hxy⟩
    · rcases mem_iUnion₂.mp (hC₂ hx) with ⟨y, hy, hxy⟩
      exact mem_iUnion₂.mpr ⟨y, .inr hy, hxy⟩
  exact hcov.externalCoveringNumber_le_encard.trans
    ((encard_union_le C₁ C₂).trans_eq (by rw [hc₁, hc₂]))

section InvPowSeq

/-- The polynomial sequence $F_p = \{(n + 1)^{-p} \mid n \in \mathbb{N}\} \subset \mathbb{R}$. -/
noncomputable def invPowSeq (p : ℝ) : Set ℝ :=
  Set.range fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-p)

/-- Definitional unfolding of `Metric.invPowSeq`. -/
theorem invPowSeq_def (p : ℝ) :
    invPowSeq p = Set.range fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-p) := rfl

@[simp, grind =]
theorem mem_invPowSeq {p x : ℝ} :
    x ∈ invPowSeq p ↔ ∃ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-p) = x := Iff.rfl

/-- For $p > 0$, $F_p \subseteq [0, 1]$. -/
theorem invPowSeq_subset_Icc_zero_one {p : ℝ} (hp : 0 < p) :
    invPowSeq p ⊆ Icc (0 : ℝ) 1 := by
  rintro _ ⟨n, rfl⟩
  exact ⟨(Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) _).le,
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.succ_pos n) (by linarith)⟩

/-- For $p > 0$, $F_p$ is bounded. -/
theorem isBounded_invPowSeq {p : ℝ} (hp : 0 < p) : Bornology.IsBounded (invPowSeq p) :=
  (Metric.isBounded_Icc (0 : ℝ) 1).subset (invPowSeq_subset_Icc_zero_one hp)

private lemma invPowSeq_strictAnti {p : ℝ} (hp : 0 < p) :
    StrictAnti fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-p) := fun m n hmn ↦
  Real.rpow_lt_rpow_of_neg (Nat.cast_pos.mpr (Nat.succ_pos m))
    (by exact_mod_cast Nat.succ_lt_succ hmn) (by linarith)

private lemma invPowSeq_gap_bounds {p : ℝ} (hp : 0 < p) (n : ℕ) :
    p * ((n + 2 : ℕ) : ℝ) ^ (-p - 1) ≤
        ((n + 1 : ℕ) : ℝ) ^ (-p) - ((n + 2 : ℕ) : ℝ) ^ (-p) ∧
      ((n + 1 : ℕ) : ℝ) ^ (-p) - ((n + 2 : ℕ) : ℝ) ^ (-p) ≤
        p * ((n + 1 : ℕ) : ℝ) ^ (-p - 1) := by
  have ha : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hab : ((n + 1 : ℕ) : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self (n + 1)
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (-p)) (Icc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)) :=
    continuousOn_id.rpow_const fun x hx ↦ Or.inl (ha.trans_le hx.1).ne'
  have hderiv : ∀ x ∈ Ioo ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
      HasDerivAt (fun t : ℝ ↦ t ^ (-p)) ((-p) * x ^ (-p - 1)) x := fun x hx ↦
    Real.hasDerivAt_rpow_const (Or.inl (ha.trans hx.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (-p)) _ hab hcont hderiv
  have hdiff : ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
  have heq : ((n + 1 : ℕ) : ℝ) ^ (-p) - ((n + 2 : ℕ) : ℝ) ^ (-p) = p * c ^ (-p - 1) := by
    rw [hdiff, div_one] at hslope; linarith
  rw [heq]
  exact ⟨mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (ha.trans hc.1) hc.2.le (by linarith)) hp.le,
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hc.1.le (by linarith)) hp.le⟩

private lemma tendsto_two_pow_inv_rpow {e : ℝ} (he : 0 < e) :
    Tendsto (fun k : ℕ ↦ (((2 : ℝ) ^ k)⁻¹) ^ e) atTop (𝓝 0) := by
  have hbase : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
      (by norm_num) (by norm_num)
  have h := (Real.continuous_rpow_const he.le).continuousAt.tendsto.comp hbase
  simpa [Function.comp_def, Real.zero_rpow he.ne'] using h

private lemma rpow_div_rpow_inv {R : ℝ≥0} (hR0 : 0 < R) {θ : ℝ} (hθ : 0 < θ) :
    (R : ℝ) / ((R ^ θ⁻¹ : ℝ≥0) : ℝ) = (R : ℝ) ^ (-((1 - θ) / θ)) := by
  have h := Real.rpow_sub (NNReal.coe_pos.mpr hR0) 1 θ⁻¹
  rw [Real.rpow_one] at h
  rw [NNReal.coe_rpow, ← h]; congr 1; field_simp [hθ.ne']; ring

private lemma rpow_p_div_rpow_inv {p c θ : ℝ} (hp : 0 < p) (hc : 0 < c) (hθ : 0 < θ)
    {R : ℝ≥0} (hR0 : 0 < R) :
    (p / (c * ((R ^ θ⁻¹ : ℝ≥0) : ℝ))) ^ (1 / (1 + p)) =
      (p / c) ^ (1 / (1 + p)) * (R : ℝ) ^ (-(1 / (θ * (1 + p)))) := by
  have hp1 : 0 < 1 + p := by linarith
  have h1 : p / (c * ((R ^ θ⁻¹ : ℝ≥0) : ℝ)) = (p / c) * ((R ^ θ⁻¹ : ℝ≥0) : ℝ)⁻¹ := by ring
  rw [h1, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
    NNReal.coe_rpow, ← Real.rpow_neg (by positivity), ← Real.rpow_mul R.coe_nonneg]
  congr 2; field_simp [hθ.ne', hp1.ne']

private lemma invPowSeq_Ico_card_le {p θ : ℝ} {C s : ℝ≥0} (hp : 0 < p)
    (hC : HasAssouadSpectrumScaling C θ s (invPowSeq p)) {R : ℝ≥0} (hR0 : 0 < R) (hR1 : R ≤ 1)
    {L U : ℕ}
    (hsub : ∀ n, L ≤ n → n < U →
      ((L + 1 : ℕ) : ℝ) ^ (-p) - ((n + 1 : ℕ) : ℝ) ^ (-p) ≤ (R : ℝ))
    (hsep : ∀ m, L ≤ m → m + 1 < U →
      2 * ((R ^ θ⁻¹ : ℝ≥0) : ℝ) < p * ((m + 2 : ℕ) : ℝ) ^ (-p - 1)) :
    ((U - L : ℕ) : ℝ) ≤ (C : ℝ) * ((R : ℝ) / ((R ^ θ⁻¹ : ℝ≥0) : ℝ)) ^ (s : ℝ) := by
  let a : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) ^ (-p)
  let r : ℝ≥0 := R ^ θ⁻¹
  let S : Set ℝ := a '' {n : ℕ | L ≤ n ∧ n < U}
  have hS_sub : S ⊆ invPowSeq p ∩ closedBall (a L) R := by
    rintro _ ⟨n, ⟨hnL, hnU⟩, rfl⟩
    refine ⟨⟨n, rfl⟩, ?_⟩
    rw [mem_closedBall, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr ((invPowSeq_strictAnti hp).antitone hnL)), neg_sub]
    exact hsub n hnL hnU
  have hS_sep : IsSeparated (2 * r) S := by
    rintro _ ⟨m, ⟨hmL, hmU⟩, rfl⟩ _ ⟨n, ⟨hnL, hnU⟩, rfl⟩ hne
    have hmn : m ≠ n := fun h ↦ hne (congrArg a h)
    wlog hlt_mn : m < n generalizing m n
    · rw [edist_comm]
      exact this n hnL hnU m hmL hmU hne.symm hmn.symm
        (lt_of_le_of_ne (not_lt.mp hlt_mn) hmn.symm)
    have hdist : 2 * (r : ℝ) < dist (a m) (a n) := by
      have h1 : a m - a (m + 1) ≤ dist (a m) (a n) := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (invPowSeq_strictAnti hp hlt_mn))]
        linarith [(invPowSeq_strictAnti hp).antitone (Nat.succ_le_of_lt hlt_mn)]
      linarith [(invPowSeq_gap_bounds hp m).1, hsep m hmL (by omega)]
    rw [edist_dist, show (2 : ℝ≥0∞) * (r : ℝ≥0∞) = ENNReal.ofReal (2 * (r : ℝ)) by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) hdist)).mpr hdist
  have hcard_le : (S.encard : ℝ≥0∞) ≤ (C : ℝ≥0∞) * ↑((R / r) ^ (s : ℝ)) := by
    have h1 := (hS_sep.encard_le_packingNumber hS_sub).trans
      (packingNumber_two_mul_le_externalCoveringNumber r _)
    refine (ENat.toENNReal_mono h1).trans ?_
    simpa [ENNReal.coe_mul, a, r] using hC.2 ⟨L, rfl⟩ hR0 hR1
  have hS_card : S.encard = ((U - L : ℕ) : ℕ∞) := by
    rw [(invPowSeq_strictAnti hp).injective.encard_image,
      show {n : ℕ | L ≤ n ∧ n < U} = (Finset.Ico L U : Set ℕ) by ext; simp,
      encard_coe_eq_coe_finsetCard, Nat.card_Ico]
  rw [hS_card, ENat.toENNReal_coe, ← ENNReal.coe_natCast, ← ENNReal.coe_mul,
    ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hcard_le
  simpa only [r, NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_div] using hcard_le

private lemma upperBoxDim_invPowSeq_le {p : ℝ} (hp : 0 < p) :
    upperBoxDim (invPowSeq p) ≤ ENNReal.ofReal (1 / (1 + p)) := by
  have hp1 : 0 < 1 + p := by linarith
  let s : ℝ≥0 := Real.toNNReal (1 / (1 + p))
  have hs_coe : (s : ℝ) = 1 / (1 + p) := Real.coe_toNNReal _ (by positivity)
  have hscale : HasBoxScaling 5 s (invPowSeq p) := by
    refine ⟨isBounded_invPowSeq hp, fun r hr0 hr1 ↦ ?_⟩
    have hr_pos : (0 : ℝ) < r := hr0
    let N : ℕ := ⌊(r : ℝ) ^ (-(1 / (1 + p)))⌋₊
    let a : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) ^ (-p)
    let A₁ : Set ℝ := a '' {n : ℕ | n < N}
    let A₂ : Set ℝ := a '' {n : ℕ | N ≤ n}
    have hsub : invPowSeq p ⊆ A₁ ∪ A₂ := by
      rintro _ ⟨n, rfl⟩
      rcases lt_or_ge n N with h | h
      · exact Or.inl ⟨n, h, rfl⟩
      · exact Or.inr ⟨n, h, rfl⟩
    have h1 : (externalCoveringNumber (r / 2) A₁ : ℝ≥0∞) ≤ ↑((r⁻¹ : ℝ≥0) ^ (s : ℝ)) := by
      have hcard : A₁.encard ≤ N := (encard_image_le a _).trans <| by
        rw [show {n : ℕ | n < N} = (Finset.range N : Set ℕ) by ext; simp,
          encard_coe_eq_coe_finsetCard, Finset.card_range]
      refine (ENat.toENNReal_mono ((externalCoveringNumber_le_encard_self _).trans hcard)).trans ?_
      rw [← ENNReal.ofReal_coe_nnreal, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ((Nat.floor_le (Real.rpow_nonneg hr_pos.le _)).trans_eq ?_)
      push_cast; rw [hs_coe, Real.inv_rpow hr_pos.le, Real.rpow_neg hr_pos.le]
    let R : ℝ≥0 := r ^ (p / (1 + p))
    have hA₂_sub : A₂ ⊆ (univ : Set ℝ) ∩ closedBall (0 : ℝ) R := by
      rintro _ ⟨n, hn, rfl⟩
      refine ⟨mem_univ _, ?_⟩
      rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have hN_lt : (r : ℝ) ^ (-(1 / (1 + p))) < (n + 1 : ℕ) :=
        (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_succ hn)
      have hle := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr_pos _) hN_lt.le
        (by linarith : -p ≤ 0)
      rw [← Real.rpow_mul hr_pos.le, show -(1 / (1 + p)) * -p = p / (1 + p) by ring] at hle
      simpa [R] using hle
    have hr2_le_R : r / 2 ≤ R := by
      rw [← NNReal.coe_le_coe]; push_cast
      have hle : (r : ℝ) ≤ (r : ℝ) ^ (p / (1 + p)) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr_pos hr1
          (show p / (1 + p) ≤ 1 by rw [div_le_one hp1]; linarith)
      have hR_coe : (R : ℝ) = (r : ℝ) ^ (p / (1 + p)) := rfl
      linarith [NNReal.coe_nonneg r]
    have h2 : (externalCoveringNumber (r / 2) A₂ : ℝ≥0∞) ≤ ↑(4 * (r⁻¹ : ℝ≥0) ^ (s : ℝ)) := by
      refine (ENat.toENNReal_mono (externalCoveringNumber_mono_set hA₂_sub)).trans ?_
      refine (isAssouadHomogeneous_two_one_univ_real (mem_univ (0 : ℝ)) (half_pos hr0)
        hr2_le_R).trans ?_
      rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]; push_cast
      rw [Real.rpow_one, hs_coe, Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le]
      have hR_coe : (R : ℝ) = (r : ℝ) ^ (p / (1 + p)) := rfl
      rw [hR_coe, show (2 : ℝ) * ((r : ℝ) ^ (p / (1 + p)) / ((r : ℝ) / 2)) =
          4 * ((r : ℝ) ^ (p / (1 + p)) / (r : ℝ)) by ring,
        ← Real.rpow_sub_one hr_pos.ne',
        show p / (1 + p) - 1 = -(1 / (1 + p)) by field_simp; ring]
    have hcov : (coveringNumber r (invPowSeq p) : ℝ≥0∞) ≤
        (externalCoveringNumber (r / 2) (invPowSeq p) : ℝ≥0∞) :=
      ENat.toENNReal_mono ((coveringNumber_two_mul_le_externalCoveringNumber (r / 2) _).trans_eq'
        (by rw [mul_div_cancel₀ _ two_ne_zero]))
    have hunion : (externalCoveringNumber (r / 2) (invPowSeq p) : ℝ≥0∞) ≤
        (externalCoveringNumber (r / 2) A₁ : ℝ≥0∞) +
          (externalCoveringNumber (r / 2) A₂ : ℝ≥0∞) := by
      rw [← ENat.toENNReal_add]
      exact ENat.toENNReal_mono
        ((externalCoveringNumber_mono_set hsub).trans (externalCoveringNumber_union_le _ _ _))
    calc (coveringNumber r (invPowSeq p) : ℝ≥0∞)
        ≤ (externalCoveringNumber (r / 2) A₁ : ℝ≥0∞) +
            (externalCoveringNumber (r / 2) A₂ : ℝ≥0∞) := hcov.trans hunion
      _ ≤ ↑((r⁻¹ : ℝ≥0) ^ (s : ℝ)) + ↑(4 * (r⁻¹ : ℝ≥0) ^ (s : ℝ)) := add_le_add h1 h2
      _ = ↑(5 * (r⁻¹ : ℝ≥0) ^ (s : ℝ)) := by rw [← ENNReal.coe_add]; congr 1; ring
  exact (upperBoxDim_le_of_hasBoxScaling hscale).trans_eq (by rw [ENNReal.ofReal])

private lemma upperAssouadSpectrum_invPowSeq_le {p θ : ℝ} (hp : 0 < p) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    upperAssouadSpectrum θ (invPowSeq p) ≤ ENNReal.ofReal (min (1 / ((1 + p) * (1 - θ))) 1) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  rw [show ENNReal.ofReal (min (1 / ((1 + p) * (1 - θ))) 1) =
      min (ENNReal.ofReal (1 / ((1 + p) * (1 - θ)))) 1 by
    rcases le_total (1 / ((1 + p) * (1 - θ))) 1 with h | h
    · rw [min_eq_left h, min_eq_left ((ENNReal.ofReal_le_ofReal h).trans_eq ENNReal.ofReal_one)]
    · rw [min_eq_right h, ENNReal.ofReal_one,
        min_eq_right (ENNReal.ofReal_one.symm.trans_le (ENNReal.ofReal_le_ofReal h))]]
  refine le_min ?_ ((upperAssouadSpectrum_le_quasiAssouadDim hθ _).trans
    ((isBounded_invPowSeq hp).quasiAssouadDim_le_assouadDim.trans
      ((assouadDim_mono (subset_univ _)).trans_eq assouadDim_univ_real)))
  refine (upperAssouadSpectrum_le_upperBoxDim_div hθ _).trans ?_
  refine (ENNReal.div_le_div_right (upperBoxDim_invPowSeq_le hp) _).trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos h1θ, div_div]

private lemma assouadSpectrum_invPowSeq_ge_of_lt {p θ : ℝ} (hp : 0 < p) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hlt : θ < p / (1 + p)) :
    ENNReal.ofReal (1 / ((1 + p) * (1 - θ))) ≤ assouadSpectrum θ (invPowSeq p) := by
  have hp1 : 0 < 1 + p := by linarith
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  rw [le_assouadSpectrum_iff]; intro s C hC; by_contra hlt_s
  rw [not_le, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hlt_s
  let α : ℝ := 1 / (θ * (1 + p))
  let β : ℝ := 1 / p
  let γ : ℝ := (s : ℝ) * (1 - θ) / θ
  let c₁ : ℝ := (p / 3) ^ (1 / (1 + p))
  have hc₁ : 0 < c₁ := Real.rpow_pos_of_pos (by positivity) _
  have hα : 0 < α := div_pos one_pos (mul_pos hθ.1 hp1)
  have hαβ : 0 < α - β := sub_pos.mpr <| by
    dsimp [α, β]; rw [one_div_lt_one_div hp (mul_pos hθ.1 hp1)]; exact (lt_div_iff₀ hp1).mp hlt
  have hαγ : 0 < α - γ := sub_pos.mpr <| by
    dsimp [α, γ]; rw [div_lt_div_iff₀ hθ.1 (mul_pos hθ.1 hp1), one_mul]
    have h1 := (lt_div_iff₀ (mul_pos hp1 h1θ)).mp hlt_s
    nlinarith [hθ.1]
  have hineq : ∀ k : ℕ, c₁ ≤ (C : ℝ) * (((2 : ℝ) ^ k)⁻¹) ^ (α - γ) +
      (((2 : ℝ) ^ k)⁻¹) ^ (α - β) + 4 * (((2 : ℝ) ^ k)⁻¹) ^ α := fun k ↦ by
    let R : ℝ≥0 := ((2 : ℝ≥0) ^ k)⁻¹
    have hR0 : 0 < R := inv_pos.mpr (pow_pos two_pos k)
    have hR1 : R ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2))
    have hR_coe : (R : ℝ) = ((2 : ℝ) ^ k)⁻¹ := rfl
    let r : ℝ≥0 := R ^ θ⁻¹
    have hr0 : 0 < r := nnreal_rpow_pos hR0 θ⁻¹
    let L : ℕ := ⌈(R : ℝ) ^ (-β)⌉₊
    let U : ℕ := ⌊(p / (3 * (r : ℝ))) ^ (1 / (1 + p))⌋₊
    have hnat_le : ((U - 1 - L : ℕ) : ℝ) ≤ (C : ℝ) * (R : ℝ) ^ (-γ) := by
      have hcard := invPowSeq_Ico_card_le hp hC hR0 hR1 (L := L) (U := U - 1)
        (fun n _ _ ↦ by
          have hL_ge : (R : ℝ) ^ (-β) ≤ ((L + 1 : ℕ) : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ L)
          have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hR0) _)
            hL_ge (by linarith : -p ≤ 0)
          rw [← Real.rpow_mul R.coe_nonneg, show -β * -p = 1 by dsimp [β]; field_simp,
            Real.rpow_one] at h1
          linarith [Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) (-p)])
        (fun m _ hmU ↦ by
          have hm2_le : ((m + 2 : ℕ) : ℝ) ≤ (p / (3 * (r : ℝ))) ^ (1 / (1 + p)) :=
            (by exact_mod_cast (by omega : m + 2 ≤ U) : ((m + 2 : ℕ) : ℝ) ≤ U).trans
              (Nat.floor_le (Real.rpow_nonneg (by positivity) _))
          have h1 := Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (Nat.succ_pos (m + 1))) hm2_le
            (by linarith : -p - 1 ≤ 0)
          rw [← Real.rpow_mul (by positivity), show 1 / (1 + p) * (-p - 1) = -1 by field_simp; ring,
            Real.rpow_neg_one, inv_div] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 hp.le
          rw [mul_div_cancel₀ _ hp.ne'] at h2
          linarith [NNReal.coe_pos.mpr hr0])
      refine hcard.trans_eq ?_; congr 1
      rw [rpow_div_rpow_inv hR0 hθ.1, ← Real.rpow_mul R.coe_nonneg]
      congr 1; dsimp [γ]; ring
    have hU_lb : c₁ * (R : ℝ) ^ (-α) - 1 < (U : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((p / (3 * (r : ℝ))) ^ (1 / (1 + p)))
      rw [rpow_p_div_rpow_inv hp (by norm_num : (0 : ℝ) < 3) hθ.1 hR0] at hfl
      have hU_eq : (U : ℝ) = ↑⌊c₁ * (R : ℝ) ^ (-α)⌋₊ := by
        dsimp [U, c₁, α]; rw [rpow_p_div_rpow_inv hp (by norm_num : (0 : ℝ) < 3) hθ.1 hR0]
      dsimp [c₁, α] at hU_eq ⊢; linarith
    have hL_ub : (L : ℝ) < (R : ℝ) ^ (-β) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hsub_lb : (U : ℝ) - 2 - (L : ℝ) ≤ ((U - 1 - L : ℕ) : ℝ) := by
      by_cases h : L + 1 ≤ U
      · have hU1 : 1 ≤ U := by omega
        have hLU : L ≤ U - 1 := by omega
        have h1 : ((U - 1 - L : ℕ) : ℝ) = (U : ℝ) - 1 - (L : ℝ) := by
          rw [Nat.cast_sub hLU, Nat.cast_sub hU1, Nat.cast_one]
        linarith
      · have hUL : (U : ℝ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp (not_le.mp h)
        linarith [Nat.cast_nonneg (α := ℝ) (U - 1 - L)]
    have hcomb : c₁ * (R : ℝ) ^ (-α) ≤ (C : ℝ) * (R : ℝ) ^ (-γ) + (R : ℝ) ^ (-β) + 4 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcomb
      (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hR0) α).le
    rw [mul_assoc, ← Real.rpow_add (NNReal.coe_pos.mpr hR0), neg_add_cancel, Real.rpow_zero,
      mul_one, add_mul, add_mul, mul_assoc, ← Real.rpow_add (NNReal.coe_pos.mpr hR0),
      ← Real.rpow_add (NNReal.coe_pos.mpr hR0)] at hmul
    simpa [hR_coe, sub_eq_neg_add] using hmul
  have htend : Tendsto (fun k : ℕ ↦ (C : ℝ) * (((2 : ℝ) ^ k)⁻¹) ^ (α - γ) +
      (((2 : ℝ) ^ k)⁻¹) ^ (α - β) + 4 * (((2 : ℝ) ^ k)⁻¹) ^ α) atTop (𝓝 0) := by
    simpa using (((tendsto_two_pow_inv_rpow hαγ).const_mul (C : ℝ)).add
      (tendsto_two_pow_inv_rpow hαβ)).add ((tendsto_two_pow_inv_rpow hα).const_mul 4)
  exact hc₁.not_ge (ge_of_tendsto' htend hineq)

private lemma assouadSpectrum_invPowSeq_ge_of_gt {p θ : ℝ} (hp : 0 < p) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hgt : p / (1 + p) < θ) : (1 : ℝ≥0∞) ≤ assouadSpectrum θ (invPowSeq p) := by
  have hp1 : 0 < 1 + p := by linarith
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  rw [le_assouadSpectrum_iff]; intro s C hC; by_contra hlt_s
  rw [not_le, ← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_one] at hlt_s
  let δ : ℝ := (1 - θ) / θ
  have hδ : 0 < δ := div_pos h1θ hθ.1
  have hα : 0 < 1 / (θ * (1 + p)) := div_pos one_pos (mul_pos hθ.1 hp1)
  let e_diff : ℝ := 1 / (θ * (1 + p)) - δ
  have he_diff : 0 < e_diff := sub_pos.mpr <| by
    dsimp [δ]; rw [div_lt_div_iff₀ hθ.1 (mul_pos hθ.1 hp1), one_mul]
    have h1 : (1 - θ) * (1 + p) < 1 := by have := (div_lt_iff₀ hp1).mp hgt; linarith
    nlinarith [hθ.1]
  let c₄ : ℝ := (p / 4) ^ (1 / (1 + p))
  have hc₄ : 0 < c₄ := Real.rpow_pos_of_pos (by positivity) _
  let ratio : ℕ → ℝ := fun k ↦
    ((1 / 4 : ℝ) * (((2 : ℝ) ^ k)⁻¹) ^ e_diff +
      2 * (((2 : ℝ) ^ k)⁻¹) ^ (1 / (θ * (1 + p)))) / c₄
  have hratio_tend : Tendsto ratio atTop (𝓝 0) := by
    simpa [ratio] using (((tendsto_two_pow_inv_rpow he_diff).const_mul (1 / 4 : ℝ)).add
      ((tendsto_two_pow_inv_rpow hα).const_mul 2)).div_const c₄
  have h2pow : (1 : ℝ) < (2 : ℝ) ^ (1 / (1 + p)) := Real.one_lt_rpow one_lt_two (by positivity)
  have hev : ∀ᶠ k : ℕ in atTop,
      (1 / 4 : ℝ) ≤ (C : ℝ) * (((2 : ℝ) ^ k)⁻¹) ^ (δ * (1 - (s : ℝ))) +
        (((2 : ℝ) ^ k)⁻¹) ^ δ := by
    filter_upwards [hratio_tend.eventually (eventually_lt_nhds (sub_pos.mpr h2pow))] with k hk
    let R : ℝ≥0 := ((2 : ℝ≥0) ^ k)⁻¹
    have hR0 : 0 < R := inv_pos.mpr (pow_pos two_pos k)
    have hR1 : R ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2))
    have hR_coe : (R : ℝ) = ((2 : ℝ) ^ k)⁻¹ := rfl
    let r : ℝ≥0 := R ^ θ⁻¹
    have hr0 : 0 < r := nnreal_rpow_pos hR0 θ⁻¹
    have hRr_eq : (R : ℝ) / (r : ℝ) = (R : ℝ) ^ (-δ) := rpow_div_rpow_inv hR0 hθ.1
    let M : ℝ := (p / (4 * (r : ℝ))) ^ (1 / (1 + p))
    have hM_eq : M = c₄ * (R : ℝ) ^ (-(1 / (θ * (1 + p)))) :=
      rpow_p_div_rpow_inv hp (by norm_num : (0 : ℝ) < 4) hθ.1 hR0
    have hM_pos : 0 < M := Real.rpow_pos_of_pos (by positivity) _
    let N : ℕ := ⌈M⌉₊
    let K : ℕ := ⌊(R : ℝ) / (4 * (r : ℝ))⌋₊
    have hK_le : (K : ℝ) ≤ (C : ℝ) * (R : ℝ) ^ (-δ * (s : ℝ)) := by
      have hcard := invPowSeq_Ico_card_le hp hC hR0 hR1 (L := N) (U := N + K)
        (fun n hnN hnK ↦ by
          have hstep_ub : ∀ j : ℕ, N ≤ j →
              ((j + 1 : ℕ) : ℝ) ^ (-p) - ((j + 2 : ℕ) : ℝ) ^ (-p) ≤ 4 * (r : ℝ) := fun j hj ↦ by
            refine (invPowSeq_gap_bounds hp j).2.trans ?_
            have hM_le : M ≤ ((j + 1 : ℕ) : ℝ) :=
              (Nat.le_ceil M).trans (by exact_mod_cast Nat.le_succ_of_le hj)
            have h1 := Real.rpow_le_rpow_of_nonpos hM_pos hM_le (by linarith : -p - 1 ≤ 0)
            rw [show M ^ (-p - 1) = (4 * (r : ℝ)) / p by
              dsimp [M]; rw [← Real.rpow_mul (by positivity),
                show 1 / (1 + p) * (-p - 1) = -1 by field_simp; ring, Real.rpow_neg_one, inv_div]]
              at h1
            exact (mul_le_mul_of_nonneg_left h1 hp.le).trans_eq (mul_div_cancel₀ _ hp.ne')
          have htelesc : ∀ d : ℕ, ((N + 1 : ℕ) : ℝ) ^ (-p) - ((N + d + 1 : ℕ) : ℝ) ^ (-p) ≤
              (d : ℝ) * (4 * (r : ℝ)) := fun d ↦ by
            induction d with
            | zero => simp
            | succ d ih =>
              have h1 := hstep_ub (N + d) (Nat.le_add_right N d)
              have hEq : N + (d + 1) + 1 = N + d + 2 := by omega
              rw [hEq]; push_cast at ih h1 ⊢; linarith
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnN
          have hd_le : (d : ℝ) ≤ (R : ℝ) / (4 * (r : ℝ)) :=
            (by exact_mod_cast (by omega : d ≤ K) : (d : ℝ) ≤ K).trans
              (Nat.floor_le (by positivity))
          exact (htelesc d).trans ((mul_le_mul_of_nonneg_right hd_le (by positivity)).trans_eq
            (div_mul_cancel₀ _ (by positivity))))
        (fun m _ hmK ↦ by
          have hN_ub : (N : ℝ) < M + 1 := Nat.ceil_lt_add_one hM_pos.le
          have hK_ub : (K : ℝ) ≤ (1 / 4 : ℝ) * (R : ℝ) ^ (-δ) := by
            refine (Nat.floor_le (by positivity)).trans_eq ?_
            rw [show (R : ℝ) / (4 * (r : ℝ)) = (1 / 4 : ℝ) * ((R : ℝ) / (r : ℝ)) by ring, hRr_eq]
          have hdiv_lt : ((K : ℝ) + 2) / M < (2 : ℝ) ^ (1 / (1 + p)) - 1 := by
            refine (div_le_div_of_nonneg_right (add_le_add hK_ub le_rfl) hM_pos.le).trans_lt ?_
            refine lt_of_le_of_lt ?_ hk
            rw [hM_eq, show (1 / 4 * (R : ℝ) ^ (-δ) + 2) / (c₄ * (R : ℝ) ^ (-(1 / (θ * (1 + p))))) =
                ((1 / 4 * (R : ℝ) ^ (-δ) + 2) * (R : ℝ) ^ (1 / (θ * (1 + p)))) / c₄ by
              rw [div_mul_eq_div_div, Real.rpow_neg R.coe_nonneg (1 / (θ * (1 + p))),
                div_inv_eq_mul, div_mul_eq_mul_div]]
            rw [add_mul, mul_assoc, ← Real.rpow_add (NNReal.coe_pos.mpr hR0),
              show -δ + 1 / (θ * (1 + p)) = e_diff by dsimp [e_diff]; ring, hR_coe]
          have hNK_lt : ((N + K + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (1 / (1 + p)) * M := by
            have := (div_lt_iff₀ hM_pos).mp hdiv_lt; push_cast; linarith
          have hm2_lt : ((m + 2 : ℕ) : ℝ) < (p / (2 * (r : ℝ))) ^ (1 / (1 + p)) := by
            refine (by exact_mod_cast (by omega : m + 2 ≤ N + K + 1) :
              ((m + 2 : ℕ) : ℝ) ≤ ((N + K + 1 : ℕ) : ℝ)).trans_lt (hNK_lt.trans_eq ?_)
            dsimp [M]; rw [← Real.mul_rpow zero_le_two (by positivity)]; congr 1; field_simp; ring
          have h1 := Real.rpow_lt_rpow_of_neg (Nat.cast_pos.mpr (Nat.succ_pos (m + 1))) hm2_lt
            (by linarith : -p - 1 < 0)
          rw [← Real.rpow_mul (by positivity), show 1 / (1 + p) * (-p - 1) = -1 by field_simp; ring,
            Real.rpow_neg_one, inv_div] at h1
          have h2 := mul_lt_mul_of_pos_left h1 hp
          rwa [mul_div_cancel₀ _ hp.ne'] at h2)
      rw [Nat.add_sub_cancel_left] at hcard
      refine hcard.trans_eq ?_; congr 1; rw [hRr_eq, ← Real.rpow_mul R.coe_nonneg]
    have hK_lb : (1 / 4 : ℝ) * (R : ℝ) ^ (-δ) - 1 < (K : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((R : ℝ) / (4 * (r : ℝ)))
      rw [show (R : ℝ) / (4 * (r : ℝ)) = (1 / 4 : ℝ) * ((R : ℝ) / (r : ℝ)) by ring, hRr_eq] at hfl
      have hK_eq : (K : ℝ) = ↑⌊(1 / 4 : ℝ) * (R : ℝ) ^ (-δ)⌋₊ := by
        dsimp [K]
        rw [show (R : ℝ) / (4 * (r : ℝ)) = (1 / 4 : ℝ) * ((R : ℝ) / (r : ℝ)) by ring, hRr_eq]
      linarith
    have hmul := mul_le_mul_of_nonneg_right (show (1 / 4 : ℝ) * (R : ℝ) ^ (-δ) ≤
        (C : ℝ) * (R : ℝ) ^ (-δ * (s : ℝ)) + 1 by linarith)
      (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hR0) δ).le
    rw [mul_assoc, ← Real.rpow_add (NNReal.coe_pos.mpr hR0), neg_add_cancel, Real.rpow_zero,
      mul_one, add_mul, one_mul, mul_assoc, ← Real.rpow_add (NNReal.coe_pos.mpr hR0),
      show -δ * (s : ℝ) + δ = δ * (1 - (s : ℝ)) by ring, hR_coe] at hmul
    exact hmul
  have htend : Tendsto (fun k : ℕ ↦ (C : ℝ) * (((2 : ℝ) ^ k)⁻¹) ^ (δ * (1 - (s : ℝ))) +
      (((2 : ℝ) ^ k)⁻¹) ^ δ) atTop (𝓝 0) := by
    simpa using ((tendsto_two_pow_inv_rpow (mul_pos hδ (sub_pos.mpr hlt_s))).const_mul (C : ℝ)).add
      (tendsto_two_pow_inv_rpow hδ)
  exact (by norm_num : (0 : ℝ) < 1 / 4).not_ge (ge_of_tendsto htend hev)

/-- Exact Assouad spectrum of $F_p = \{(n + 1)^{-p} \mid n \in \mathbb{N}\}$ ($p > 0$,
$\theta \in (0, 1)$): $\dim_{\mathrm{A}}^\theta(F_p) = \min\bigl(\frac{1}{(1 + p)(1 - \theta)},
1\bigr)$. -/
theorem assouadSpectrum_invPowSeq {p θ : ℝ} (hp : 0 < p) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    assouadSpectrum θ (invPowSeq p) = ENNReal.ofReal (min (1 / ((1 + p) * (1 - θ))) 1) := by
  refine le_antisymm ((assouadSpectrum_le_upperAssouadSpectrum θ _).trans
    (upperAssouadSpectrum_invPowSeq_le hp hθ)) ?_
  have hp1 : 0 < 1 + p := by linarith
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  rcases lt_trichotomy θ (p / (1 + p)) with hlt | heq | hgt
  · have hmin : min (1 / ((1 + p) * (1 - θ))) 1 = 1 / ((1 + p) * (1 - θ)) :=
      min_eq_left <| (div_le_one (by positivity)).mpr <| by
        have := (lt_div_iff₀ hp1).mp hlt; linarith
    rw [hmin]; exact assouadSpectrum_invPowSeq_ge_of_lt hp hθ hlt
  · have hval : 1 / ((1 + p) * (1 - θ)) = 1 := by rw [heq]; field_simp [hp1.ne']; ring
    rw [hval, min_self, ENNReal.ofReal_one]
    have hcont : ContinuousWithinAt (fun φ ↦ assouadSpectrum φ (invPowSeq p)) (Ioi θ) θ :=
      ((continuousOn_assouadSpectrum (invPowSeq p)).continuousAt
        (Ioo_mem_nhds hθ.1 hθ.2)).continuousWithinAt
    refine ge_of_tendsto hcont ?_
    filter_upwards [Ioo_mem_nhdsGT hθ.2] with φ hφ
    exact assouadSpectrum_invPowSeq_ge_of_gt hp ⟨hθ.1.trans hφ.1, hφ.2⟩ (heq ▸ hφ.1)
  · have hmin : min (1 / ((1 + p) * (1 - θ))) 1 = 1 :=
      min_eq_right <| (one_le_div (by positivity)).mpr <| by
        have := (div_lt_iff₀ hp1).mp hgt; linarith
    rw [hmin, ENNReal.ofReal_one]; exact assouadSpectrum_invPowSeq_ge_of_gt hp hθ hgt

/-- Exact upper Assouad spectrum of $F_p = \{(n + 1)^{-p} \mid n \in \mathbb{N}\}$ ($p > 0$). -/
theorem upperAssouadSpectrum_invPowSeq {p θ : ℝ} (hp : 0 < p) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    upperAssouadSpectrum θ (invPowSeq p) = ENNReal.ofReal (min (1 / ((1 + p) * (1 - θ))) 1) :=
  le_antisymm (upperAssouadSpectrum_invPowSeq_le hp hθ)
    ((assouadSpectrum_invPowSeq hp hθ).symm.trans_le (assouadSpectrum_le_upperAssouadSpectrum θ _))

/-- Exact upper box dimension of $F_p = \{(n + 1)^{-p} \mid n \in \mathbb{N}\}$ ($p > 0$):
$\overline{\dim}_{\mathrm{B}}(F_p) = \frac{1}{1 + p}$. -/
theorem upperBoxDim_invPowSeq {p : ℝ} (hp : 0 < p) :
    upperBoxDim (invPowSeq p) = ENNReal.ofReal (1 / (1 + p)) := by
  have hp1 : 0 < 1 + p := by linarith
  have h1 := tendsto_upperAssouadSpectrum_nhdsGT_zero (invPowSeq p)
  have h2 : Tendsto (fun θ : ℝ ↦ ENNReal.ofReal (min (1 / ((1 + p) * (1 - θ))) 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal (1 / (1 + p)))) := by
    have hdiv : ContinuousAt (fun θ : ℝ ↦ 1 / ((1 + p) * (1 - θ))) 0 :=
      continuousAt_const.div (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
        (by norm_num; linarith)
    have hc : ContinuousAt (fun θ : ℝ ↦ ENNReal.ofReal (min (1 / ((1 + p) * (1 - θ))) 1)) 0 :=
      ENNReal.continuous_ofReal.continuousAt.comp (hdiv.inf continuousAt_const)
    have h0 : ENNReal.ofReal (min (1 / ((1 + p) * (1 - (0 : ℝ)))) 1) =
        ENNReal.ofReal (1 / (1 + p)) := by
      rw [sub_zero, mul_one, min_eq_left ((div_le_one hp1).mpr (by linarith))]
    exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
  have h2' : Tendsto (fun θ ↦ upperAssouadSpectrum θ (invPowSeq p))
      (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal (1 / (1 + p)))) :=
    h2.congr' (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ
                  exact (upperAssouadSpectrum_invPowSeq hp hθ).symm)
  exact tendsto_nhds_unique h1 h2'

/-- Exact quasi-Assouad dimension of $F_p = \{(n + 1)^{-p} \mid n \in \mathbb{N}\}$ ($p > 0$):
$\dim_{\mathrm{qA}}(F_p) = 1$. -/
theorem quasiAssouadDim_invPowSeq {p : ℝ} (hp : 0 < p) :
    quasiAssouadDim (invPowSeq p) = 1 := by
  have hp1 : 0 < 1 + p := by linarith
  have hle : quasiAssouadDim (invPowSeq p) ≤ 1 :=
    (isBounded_invPowSeq hp).quasiAssouadDim_le_assouadDim.trans
      ((assouadDim_mono (subset_univ _)).trans_eq assouadDim_univ_real)
  let θ₀ : ℝ := (p / (1 + p) + 1) / 2
  have hlt1 : p / (1 + p) < 1 := (div_lt_one hp1).mpr (by linarith)
  have hθ₀_gt : p / (1 + p) < θ₀ := by dsimp [θ₀]; linarith
  have hθ₀_mem : θ₀ ∈ Ioo (0 : ℝ) 1 := ⟨(div_pos hp hp1).trans hθ₀_gt, by dsimp [θ₀]; linarith⟩
  have hge : (1 : ℝ≥0∞) ≤ quasiAssouadDim (invPowSeq p) :=
    (assouadSpectrum_invPowSeq_ge_of_gt hp hθ₀_mem hθ₀_gt).trans
      ((assouadSpectrum_le_upperAssouadSpectrum θ₀ _).trans
        (upperAssouadSpectrum_le_quasiAssouadDim hθ₀_mem _))
  exact le_antisymm hle hge

/-- Exact Assouad dimension of $F_p = \{(n + 1)^{-p} \mid n \in \mathbb{N}\}$ ($p > 0$):
$\dim_{\mathrm{A}}(F_p) = 1$. -/
theorem assouadDim_invPowSeq {p : ℝ} (hp : 0 < p) :
    assouadDim (invPowSeq p) = 1 :=
  le_antisymm ((assouadDim_mono (subset_univ _)).trans_eq assouadDim_univ_real)
    ((quasiAssouadDim_invPowSeq hp).symm.trans_le
      (isBounded_invPowSeq hp).quasiAssouadDim_le_assouadDim)

/-- Exact phase-transition threshold of $F_p = \{(n + 1)^{-p} \mid n \in \mathbb{N}\}$ ($p > 0$):
$\theta_{\mathrm{PT}}(F_p) = \frac{p}{1 + p}$. -/
theorem assouadPhaseTransition_invPowSeq {p : ℝ} (hp : 0 < p) :
    assouadPhaseTransition (invPowSeq p) = p / (1 + p) := by
  have hp1 : 0 < 1 + p := by linarith
  have hpt_pos : 0 < p / (1 + p) := div_pos hp hp1
  have hpt_lt1 : p / (1 + p) < 1 := (div_lt_one hp1).mpr (by linarith)
  have hset : insert (1 : ℝ) {θ ∈ Ioo (0 : ℝ) 1 |
      assouadSpectrum θ (invPowSeq p) = quasiAssouadDim (invPowSeq p)} =
      Icc (p / (1 + p)) 1 := by
    ext θ; simp only [mem_insert_iff, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro (rfl | ⟨hθ, heq⟩)
      · exact ⟨hpt_lt1.le, le_rfl⟩
      · refine ⟨?_, hθ.2.le⟩
        have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
        rw [assouadSpectrum_invPowSeq hp hθ, quasiAssouadDim_invPowSeq hp,
          ← ENNReal.ofReal_one, ENNReal.ofReal_eq_ofReal_iff (by positivity) zero_le_one] at heq
        have h1 : 1 ≤ 1 / ((1 + p) * (1 - θ)) := le_of_eq_of_le heq.symm (min_le_left _ _)
        exact (div_le_iff₀ hp1).mpr (by linarith [(one_le_div (mul_pos hp1 h1θ)).mp h1])
    · rintro ⟨hle, h1⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt1
      · exact Or.inl rfl
      · right
        have hθ : θ ∈ Ioo (0 : ℝ) 1 := ⟨hpt_pos.trans_le hle, hlt1⟩
        refine ⟨hθ, ?_⟩
        rw [assouadSpectrum_invPowSeq hp hθ, quasiAssouadDim_invPowSeq hp,
          min_eq_right ((one_le_div (mul_pos hp1 (sub_pos.mpr hlt1))).mpr (by
            have := (div_le_iff₀ hp1).mp hle; linarith)), ENNReal.ofReal_one]
  rw [assouadPhaseTransition_def, hset, csInf_Icc hpt_lt1.le]

/-- Every polynomial sequence $F_p = \{(n + 1)^{-p} \mid n \in \mathbb{N}\}$ ($p > 0$) has a
three-parameter Assouad spectrum. -/
theorem hasThreeParameterAssouadSpectrum_invPowSeq {p : ℝ} (hp : 0 < p) :
    HasThreeParameterAssouadSpectrum (invPowSeq p) := by
  right; intro θ hθ
  have hp1 : 0 < 1 + p := by linarith
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  rw [assouadSpectrum_invPowSeq hp hθ, upperBoxDim_invPowSeq hp, quasiAssouadDim_invPowSeq hp,
    assouadPhaseTransition_invPowSeq hp, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one]
  congr 1; field_simp [hp.ne', hp1.ne', h1θ.ne']; ring

end InvPowSeq

end Metric

end
