module

public import PaperLib.Analysis.MvPolynomial.SphereSobolev
public import PaperLib.NumericalAnalysis.SphericalDesign.AreaRegularPartition
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.PSeries

/-!
# Worst-Case Spherical Sobolev Error and Jittered Sampling Measures

Defines jittered quasi-Monte Carlo sampling laws over area-regular partitions on $S^d$
(`Quadrature.jitteredSampleMeasure`), worst-case squared quadrature error in fractional spherical
Sobolev spaces $H^s(S^d)$ (`Quadrature.sphereSobolevWceSq`), and root-mean-square error
(`Quadrature.qmcJitteredRmse`), and proves under standard Lean axioms for $d \ge 1$ and $s > d / 2$:

1. **Harmonic dimension growth and spherical Sobolev embedding**:
   `Quadrature.harmonics_finrank_le` and
   `Quadrature.continuousMap_norm_le_const_mul_sphereSobolevNorm`.
2. **Regularity, integrability, and deterministic node extraction**:
   boundedness `Quadrature.bddAbove_sphereSobolevWceSqSet`, continuity
   `Quadrature.continuous_sphereSobolevWceSq`, integrability
   `Quadrature.integrable_sphereSobolevWceSq`, and first-moment extraction
   `Quadrature.exists_mem_pi_sphereSobolevWceSq_le`.

## Main declarations

* `Quadrature.jitteredSampleMeasure`, `Quadrature.isProbabilityMeasure_jitteredSampleMeasure`,
  `Quadrature.jitteredSampleMeasure_pi`.
* `Quadrature.sphereSobolevWceSq`, `Quadrature.qmcJitteredRmse`,
  `Quadrature.qmcJitteredRmse_sq_eq_integral`.
* `Quadrature.harmonics_finrank_le`,
  `Quadrature.continuousMap_norm_le_const_mul_sphereSobolevNorm`.
* `Quadrature.bddAbove_sphereSobolevWceSqSet`, `Quadrature.le_sphereSobolevWceSq_of_mem`,
  `Quadrature.continuous_sphereSobolevWceSq`, `Quadrature.integrable_sphereSobolevWceSq`,
  `Quadrature.exists_mem_pi_sphereSobolevWceSq_le`.

## References

* Weibo Fu, Guanyang Wang, Jun Yan, *On the Minimax Spherical Designs*, arXiv:2102.04599 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal MvPolynomial RealInnerProductSpace Topology

namespace Quadrature

/-! ### 1. Jittered Sampling Measure and Worst-Case Spherical Sobolev Error -/

section Definitions

/-- Product probability law of independent jittered sample nodes drawn uniformly from the cells
`R i` (`i : Fin N`) under normalized spherical surface measure `sphereProbMeasure d`. -/
def jitteredSampleMeasure (d N : ℕ) (R : Fin N → Set (UnitSphere d)) :
    Measure (Fin N → UnitSphere d) :=
  Measure.pi fun i : Fin N ↦ ProbabilityTheory.cond (sphereProbMeasure d) (R i)

/-- Definitional unfolding of `Quadrature.jitteredSampleMeasure`. -/
theorem jitteredSampleMeasure_def (d N : ℕ) (R : Fin N → Set (UnitSphere d)) :
    jitteredSampleMeasure d N R =
      Measure.pi fun i : Fin N ↦ ProbabilityTheory.cond (sphereProbMeasure d) (R i) := by
  rfl

/-- `jitteredSampleMeasure d N R` is always a finite measure. -/
instance instIsFiniteMeasureJitteredSampleMeasure (d N : ℕ)
    (R : Fin N → Set (UnitSphere d)) :
    IsFiniteMeasure (jitteredSampleMeasure d N R) := by
  rw [jitteredSampleMeasure_def]
  infer_instance

/-- For every area-regular partition `R` of $S^d$, `jitteredSampleMeasure d N R` is a probability
measure. -/
theorem isProbabilityMeasure_jitteredSampleMeasure {d N : ℕ} {R : Fin N → Set (UnitSphere d)}
    (hR : IsAreaRegularPartition d N R) :
    IsProbabilityMeasure (jitteredSampleMeasure d N R) := by
  have hN : 1 ≤ N := hR.one_le
  have hcoord : ∀ i : Fin N, IsProbabilityMeasure
      (ProbabilityTheory.cond (sphereProbMeasure d) (R i)) := by
    intro i
    refine ProbabilityTheory.cond_isProbabilityMeasure ?_
    intro h0
    have hreal := hR.measureReal_eq i
    rw [Measure.real, h0, ENNReal.toReal_zero] at hreal
    have hpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
    linarith
  rw [jitteredSampleMeasure_def]
  exact @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ hcoord

/-- Evaluation of `jitteredSampleMeasure d N R` on measurable rectangles `Set.univ.pi S`. -/
@[simp]
theorem jitteredSampleMeasure_pi (d N : ℕ) (R : Fin N → Set (UnitSphere d))
    (S : Fin N → Set (UnitSphere d)) :
    jitteredSampleMeasure d N R (Set.univ.pi S) =
      ∏ i : Fin N, ProbabilityTheory.cond (sphereProbMeasure d) (R i) (S i) := by
  rw [jitteredSampleMeasure_def, Measure.pi_pi]

/-- Squared worst-case quadrature error on $S^d$ at node configuration `u : Fin N → UnitSphere d`
over the unit ball of the fractional spherical Sobolev space $H^s(S^d)$. -/
def sphereSobolevWceSq (d N : ℕ) (s : ℝ) (u : Fin N → UnitSphere d) : ℝ :=
  sSup { e : ℝ | ∃ g : C(UnitSphere d, ℝ),
    MvPolynomial.HasSphereSobolev (Fin (d + 1)) s
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) ∧
    MvPolynomial.sphereSobolevNorm (Fin (d + 1)) s
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) ≤ 1 ∧
    e = ((N : ℝ)⁻¹ * ∑ i : Fin N, g (u i) - ∫ y, g y ∂(sphereProbMeasure d)) ^ 2 }

/-- Definitional unfolding of `Quadrature.sphereSobolevWceSq`. -/
theorem sphereSobolevWceSq_def (d N : ℕ) (s : ℝ) (u : Fin N → UnitSphere d) :
    sphereSobolevWceSq d N s u =
      sSup { e : ℝ | ∃ g : C(UnitSphere d, ℝ),
        MvPolynomial.HasSphereSobolev (Fin (d + 1)) s
          (ContinuousMap.toLp 2
            (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) ∧
        MvPolynomial.sphereSobolevNorm (Fin (d + 1)) s
          (ContinuousMap.toLp 2
            (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) ≤ 1 ∧
        e = ((N : ℝ)⁻¹ * ∑ i : Fin N, g (u i) - ∫ y, g y ∂(sphereProbMeasure d)) ^ 2 } := by
  rfl

/-- Nonnegativity of `Quadrature.sphereSobolevWceSq`. -/
theorem sphereSobolevWceSq_nonneg (d N : ℕ) (s : ℝ) (u : Fin N → UnitSphere d) :
    0 ≤ sphereSobolevWceSq d N s u := by
  rw [sphereSobolevWceSq_def]
  refine Real.sSup_nonneg ?_
  rintro e ⟨_, _, _, rfl⟩
  exact sq_nonneg _

/-- Absolute value of `Quadrature.sphereSobolevWceSq` equals itself. -/
@[simp]
theorem abs_sphereSobolevWceSq (d N : ℕ) (s : ℝ) (u : Fin N → UnitSphere d) :
    |sphereSobolevWceSq d N s u| = sphereSobolevWceSq d N s u :=
  abs_of_nonneg (sphereSobolevWceSq_nonneg d N s u)

/-- Root-mean-square worst-case Sobolev quadrature error of jittered sampling over `R`. -/
def qmcJitteredRmse (d N : ℕ) (s : ℝ) (R : Fin N → Set (UnitSphere d)) : ℝ :=
  Real.sqrt (∫ u, sphereSobolevWceSq d N s u ∂(jitteredSampleMeasure d N R))

/-- Definitional unfolding of `Quadrature.qmcJitteredRmse`. -/
theorem qmcJitteredRmse_def (d N : ℕ) (s : ℝ) (R : Fin N → Set (UnitSphere d)) :
    qmcJitteredRmse d N s R =
      Real.sqrt (∫ u, sphereSobolevWceSq d N s u ∂(jitteredSampleMeasure d N R)) := by
  rfl

/-- Nonnegativity of `Quadrature.qmcJitteredRmse`. -/
theorem qmcJitteredRmse_nonneg (d N : ℕ) (s : ℝ) (R : Fin N → Set (UnitSphere d)) :
    0 ≤ qmcJitteredRmse d N s R :=
  Real.sqrt_nonneg _

/-- Absolute value of `Quadrature.qmcJitteredRmse` equals itself. -/
@[simp]
theorem abs_qmcJitteredRmse (d N : ℕ) (s : ℝ) (R : Fin N → Set (UnitSphere d)) :
    |qmcJitteredRmse d N s R| = qmcJitteredRmse d N s R :=
  abs_of_nonneg (qmcJitteredRmse_nonneg d N s R)

/-- Squared root-mean-square error equals the expected squared worst-case error. -/
@[simp, grind =]
theorem qmcJitteredRmse_sq_eq_integral (d N : ℕ) (s : ℝ) (R : Fin N → Set (UnitSphere d)) :
    qmcJitteredRmse d N s R ^ 2 =
      ∫ u, sphereSobolevWceSq d N s u ∂(jitteredSampleMeasure d N R) := by
  rw [qmcJitteredRmse_def]
  exact Real.sq_sqrt (integral_nonneg fun u ↦ sphereSobolevWceSq_nonneg d N s u)

end Definitions

/-! ### 2. Spherical Harmonic Dimension Bound and Spherical Sobolev Embedding -/

section SobolevEmbedding

private lemma choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul := Nat.choose_succ_right_eq n k
    have hle1 : n.choose (k + 1) ≤ n.choose (k + 1) * (k + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
    have hle2 : n.choose k * (n - k) ≤ n ^ k * n :=
      Nat.mul_le_mul ih (Nat.sub_le n k)
    calc n.choose (k + 1) ≤ n.choose (k + 1) * (k + 1) := hle1
      _ = n.choose k * (n - k) := hmul
      _ ≤ n ^ k * n := hle2
      _ = n ^ (k + 1) := (pow_succ n k).symm

/-- Polynomial degree growth bound for spherical harmonic subspaces on $S^d$ ($d \ge 1$):
$\dim \mathcal{H}_m(\mathbb{R}^{d+1}) \le 2 (d + 1)^{d - 1} (m + 1)^{d - 1}$. -/
theorem harmonics_finrank_le {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) ≤
      2 * (d + 1) ^ (d - 1) * (m + 1) ^ (d - 1) := by
  rcases m with _ | _ | e
  · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega), Fintype.card_fin,
      Nat.multichoose_zero_right]
    have hp : 1 ≤ (d + 1) ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
    simp only [zero_add, one_pow, mul_one]
    omega
  · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega), Fintype.card_fin,
      Nat.multichoose_one_right]
    rcases eq_or_lt_of_le hd with rfl | hd2
    · norm_num
    · have hp : d + 1 ≤ (d + 1) ^ (d - 1) :=
        Nat.le_self_pow (by omega) (d + 1)
      have hp2 : 1 ≤ (1 + 1) ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
      calc d + 1 ≤ (d + 1) ^ (d - 1) := hp
        _ ≤ 2 * (d + 1) ^ (d - 1) * 1 := by omega
        _ ≤ 2 * (d + 1) ^ (d - 1) * (1 + 1) ^ (d - 1) := Nat.mul_le_mul_left _ hp2
  · rw [MvPolynomial.finrank_harmonicSubmodule_add_two e, Fintype.card_fin,
      Nat.multichoose_eq, Nat.multichoose_eq]
    have h1 : (d + 1 + (e + 2) - 1).choose (e + 2) = (d + e + 2).choose d := by
      rw [show d + 1 + (e + 2) - 1 = d + (e + 2) by omega]
      exact (Nat.choose_symm_add (a := d) (b := e + 2)).symm
    have h2 : (d + 1 + e - 1).choose e = (d + e).choose d := by
      rw [show d + 1 + e - 1 = d + e by omega]
      exact (Nat.choose_symm_add (a := d) (b := e)).symm
    rw [h1, h2]
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hsub : d' + 1 - 1 = d' := by omega
    rw [hsub]
    set n := d' + 1 + e
    have hpasc : (n + 2).choose (d' + 1) - n.choose (d' + 1) =
        (n + 1).choose d' + n.choose d' := by
      rw [Nat.choose_succ_succ (n + 1) d', Nat.choose_succ_succ n d']
      simp only [Nat.succ_eq_add_one]
      omega
    rw [hpasc]
    have hmono : n.choose d' ≤ (n + 1).choose d' := Nat.choose_le_choose d' (Nat.le_succ n)
    have hpow : (n + 1).choose d' ≤ (n + 1) ^ d' := choose_le_pow (n + 1) d'
    have hn_le : n + 1 ≤ (d' + 2) * (e + 3) := by
      dsimp only [n]
      nlinarith
    have hpow_le : (n + 1) ^ d' ≤ (d' + 2) ^ d' * (e + 3) ^ d' := by
      calc (n + 1) ^ d' ≤ ((d' + 2) * (e + 3)) ^ d' := Nat.pow_le_pow_left hn_le d'
        _ = (d' + 2) ^ d' * (e + 3) ^ d' := Nat.mul_pow _ _ d'
    have he_eq : e + 2 + 1 = e + 3 := by omega
    have hd_eq : d' + 1 + 1 = d' + 2 := by omega
    rw [he_eq, hd_eq]
    calc (n + 1).choose d' + n.choose d'
        ≤ (n + 1).choose d' + (n + 1).choose d' := Nat.add_le_add_left hmono _
      _ = 2 * (n + 1).choose d' := by omega
      _ ≤ 2 * (n + 1) ^ d' := Nat.mul_le_mul_left 2 hpow
      _ ≤ 2 * ((d' + 2) ^ d' * (e + 3) ^ d') := Nat.mul_le_mul_left 2 hpow_le
      _ = 2 * (d' + 2) ^ d' * (e + 3) ^ d' := by ring

private noncomputable def sobolevP (d : ℕ) (s : ℝ) : ℝ :=
  2 * s - ((d : ℝ) - 1)

private lemma one_lt_sobolevP {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s) : 1 < sobolevP d s := by
  dsimp only [sobolevP]
  linarith

private lemma summable_sobolev_pseries {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s) :
    Summable fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ sobolevP d s)⁻¹ :=
  (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (one_lt_sobolevP hs))

private noncomputable def sobolevC0 (d : ℕ) (s : ℝ) : ℝ :=
  2 * ((d : ℝ) + 1) ^ (d - 1) * (2 : ℝ) ^ (2 * s)

private lemma sobolevC0_pos (d : ℕ) (s : ℝ) : 0 < sobolevC0 d s := by
  dsimp only [sobolevC0]
  positivity

private noncomputable def harmonicPiece {d : ℕ} (g : C(UnitSphere d, ℝ)) (m : ℕ) :
    C(UnitSphere d, ℝ) :=
  ((MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) m).symm
    ⟨MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g),
      MvPolynomial.sphereHarmonicProj_apply_mem m _⟩ : C(UnitSphere d, ℝ))

private lemma toLp_harmonicPiece {d : ℕ} (g : C(UnitSphere d, ℝ)) (m : ℕ) :
    ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ
        (harmonicPiece g m) =
      MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) := by
  let Y := (MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) m).symm
    ⟨MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g),
      MvPolynomial.sphereHarmonicProj_apply_mem m _⟩
  change ContinuousMap.toLp 2 _ ℝ (Y : C(UnitSphere d, ℝ)) = _
  rw [← MvPolynomial.coe_sphericalHarmonicEquivLp_apply, LinearEquiv.apply_symm_apply]

private noncomputable def harmonicBasisPiece (d : ℕ)
    (p : Σ m : ℕ, Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) m))) :
    C(UnitSphere d, ℝ) :=
  ((MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) p.1).symm
    ⟨MvPolynomial.sphericalHarmonicHilbertBasis p,
      MvPolynomial.sphericalHarmonicHilbertBasis_mem p⟩ : C(UnitSphere d, ℝ))

private lemma harmonicPiece_eq_sum_hilbertBasis {d : ℕ} (g : C(UnitSphere d, ℝ)) (m : ℕ) :
    harmonicPiece g m =
      ∑ j : Fin (Module.finrank ℝ
        (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) m)),
        MvPolynomial.sphericalHarmonicHilbertBasis.repr
          (ContinuousMap.toLp 2
            (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) ⟨m, j⟩ •
          harmonicBasisPiece d ⟨m, j⟩ := by
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ)
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
  refine (toLp_harmonicPiece g m).trans ((MvPolynomial.sphereHarmonicProj_eq_sum_repr m _).trans ?_)
  symm
  refine (map_sum (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ)
    _ _).trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine (map_smul (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ)
    _ _).trans ?_
  congr 1
  dsimp only [harmonicBasisPiece]
  exact (MvPolynomial.coe_sphericalHarmonicEquivLp_apply _ _).symm.trans
    (congrArg Subtype.val (LinearEquiv.apply_symm_apply _ _))

private lemma norm_harmonicPiece_le {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (g : C(UnitSphere d, ℝ)) (m : ℕ) :
    ‖harmonicPiece g m‖ ≤
      Real.sqrt (sobolevC0 d s * (((m + 1 : ℕ) : ℝ) ^ sobolevP d s)⁻¹) *
        Real.sqrt (((m : ℝ) ^ (2 * s) + 1) *
          ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m
            (ContinuousMap.toLp 2
              (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g)‖ ^ 2) := by
  let μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
  let f := ContinuousMap.toLp 2 μ ℝ g
  let Y := (MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) m).symm
    ⟨MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m f,
      MvPolynomial.sphereHarmonicProj_apply_mem m f⟩
  have hnik : ‖(Y : C(UnitSphere d, ℝ))‖ ≤
      Real.sqrt (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m)) *
        ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m f‖ := by
    have h0 := MvPolynomial.norm_le_sqrt_finrank_mul_norm_toLp m Y
    rwa [← MvPolynomial.coe_sphericalHarmonicEquivLp_apply,
      LinearEquiv.apply_symm_apply] at h0
  have hs_pos : 0 < 2 * s := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hfin_real : (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) ≤
      2 * ((d : ℝ) + 1) ^ (d - 1) * ((m + 1 : ℕ) : ℝ) ^ (d - 1) := by
    have hnat := harmonics_finrank_le hd m
    exact_mod_cast hnat
  have hwt : ((m + 1 : ℕ) : ℝ) ^ (2 * s) ≤ (2 : ℝ) ^ (2 * s) * ((m : ℝ) ^ (2 * s) + 1) := by
    rcases m with _ | m
    · simp only [Nat.cast_zero, zero_add, Nat.cast_one, Real.one_rpow,
        Real.zero_rpow hs_pos.ne', mul_one]
      exact Real.one_le_rpow (by norm_num) hs_pos.le
    · have hm_le : (((m + 1 + 1 : ℕ) : ℝ)) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have hrp := Real.rpow_le_rpow (by positivity) hm_le hs_pos.le
      rw [Real.mul_rpow (by norm_num) (by positivity)] at hrp
      have h1 : (2 : ℝ) ^ (2 * s) * ((m + 1 : ℕ) : ℝ) ^ (2 * s) ≤
          (2 : ℝ) ^ (2 * s) * (((m + 1 : ℕ) : ℝ) ^ (2 * s) + 1) := by
        gcongr; linarith
      exact hrp.trans h1
  have hpow_split : ((m + 1 : ℕ) : ℝ) ^ ((d - 1 : ℕ) : ℝ) =
      (((m + 1 : ℕ) : ℝ) ^ sobolevP d s)⁻¹ * ((m + 1 : ℕ) : ℝ) ^ (2 * s) := by
    rw [← Real.rpow_neg hm1_pos.le, ← Real.rpow_add hm1_pos]
    congr 1
    dsimp only [sobolevP]
    rw [Nat.cast_sub hd, Nat.cast_one]
    ring
  have hsq_bound :
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) *
          ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m f‖ ^ 2 ≤
        (sobolevC0 d s * (((m + 1 : ℕ) : ℝ) ^ sobolevP d s)⁻¹) *
          (((m : ℝ) ^ (2 * s) + 1) * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m f‖ ^ 2) := by
    have h1 : 2 * ((d : ℝ) + 1) ^ (d - 1) * ((m + 1 : ℕ) : ℝ) ^ (d - 1) ≤
        sobolevC0 d s * (((m + 1 : ℕ) : ℝ) ^ sobolevP d s)⁻¹ * ((m : ℝ) ^ (2 * s) + 1) := by
      rw [← Real.rpow_natCast ((m + 1 : ℕ) : ℝ) (d - 1), hpow_split]
      calc 2 * ((d : ℝ) + 1) ^ (d - 1) *
            ((((m + 1 : ℕ) : ℝ) ^ sobolevP d s)⁻¹ * ((m + 1 : ℕ) : ℝ) ^ (2 * s))
          ≤ 2 * ((d : ℝ) + 1) ^ (d - 1) *
              ((((m + 1 : ℕ) : ℝ) ^ sobolevP d s)⁻¹ *
                ((2 : ℝ) ^ (2 * s) * ((m : ℝ) ^ (2 * s) + 1))) := by gcongr
        _ = sobolevC0 d s * (((m + 1 : ℕ) : ℝ) ^ sobolevP d s)⁻¹ *
              ((m : ℝ) ^ (2 * s) + 1) := by dsimp only [sobolevC0]; ring
    calc (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) *
          ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m f‖ ^ 2
        ≤ (2 * ((d : ℝ) + 1) ^ (d - 1) * ((m + 1 : ℕ) : ℝ) ^ (d - 1)) *
            ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m f‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hfin_real (sq_nonneg _)
      _ ≤ (sobolevC0 d s * (((m + 1 : ℕ) : ℝ) ^ sobolevP d s)⁻¹ * ((m : ℝ) ^ (2 * s) + 1)) *
            ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m f‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = (sobolevC0 d s * (((m + 1 : ℕ) : ℝ) ^ sobolevP d s)⁻¹) *
            (((m : ℝ) ^ (2 * s) + 1) *
              ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m f‖ ^ 2) := by ring
  have hc0_nn : 0 ≤ sobolevC0 d s * (((m + 1 : ℕ) : ℝ) ^ sobolevP d s)⁻¹ :=
    mul_nonneg (sobolevC0_pos d s).le (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hsqrt_prod :
      Real.sqrt (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m)) *
          ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m f‖ ≤
        Real.sqrt (sobolevC0 d s * (((m + 1 : ℕ) : ℝ) ^ sobolevP d s)⁻¹) *
          Real.sqrt (((m : ℝ) ^ (2 * s) + 1) *
            ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m f‖ ^ 2) := by
    calc Real.sqrt (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m)) *
            ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m f‖
        = Real.sqrt (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m)) *
            Real.sqrt (‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m f‖ ^ 2) := by
          rw [Real.sqrt_sq (norm_nonneg _)]
      _ = Real.sqrt ((Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) *
            ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m f‖ ^ 2) :=
          (Real.sqrt_mul (Nat.cast_nonneg _) _).symm
      _ ≤ Real.sqrt ((sobolevC0 d s * (((m + 1 : ℕ) : ℝ) ^ sobolevP d s)⁻¹) *
            (((m : ℝ) ^ (2 * s) + 1) *
              ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m f‖ ^ 2)) :=
          Real.sqrt_le_sqrt hsq_bound
      _ = Real.sqrt (sobolevC0 d s * (((m + 1 : ℕ) : ℝ) ^ sobolevP d s)⁻¹) *
            Real.sqrt (((m : ℝ) ^ (2 * s) + 1) *
              ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m f‖ ^ 2) :=
          Real.sqrt_mul hc0_nn _
  exact hnik.trans hsqrt_prod

private lemma summable_and_tsum_harmonicPiece_tail {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) {g : C(UnitSphere d, ℝ)}
    (hg : MvPolynomial.HasSphereSobolev (Fin (d + 1)) s
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g))
    (M : ℕ) :
    (Summable fun k : ℕ ↦ ‖harmonicPiece g (M + k)‖) ∧
      ∑' k : ℕ, ‖harmonicPiece g (M + k)‖ ≤
        Real.sqrt (sobolevC0 d s * ∑' k : ℕ, (((M + k + 1 : ℕ) : ℝ) ^ sobolevP d s)⁻¹) *
          MvPolynomial.sphereSobolevNorm (Fin (d + 1)) s
            (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) := by
  let μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
  let f := ContinuousMap.toLp 2 μ ℝ g
  let a : ℕ → ℝ := fun k ↦ Real.sqrt (sobolevC0 d s * (((M + k + 1 : ℕ) : ℝ) ^ sobolevP d s)⁻¹)
  let b : ℕ → ℝ := fun k ↦ Real.sqrt ((((M + k : ℕ) : ℝ) ^ (2 * s) + 1) *
    ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) (M + k) f‖ ^ 2)
  have hc0_nn : 0 ≤ sobolevC0 d s := (sobolevC0_pos d s).le
  have ha_sum : Summable fun k : ℕ ↦ a k ^ 2 := by
    have hp := ((summable_nat_add_iff M).mpr (summable_sobolev_pseries hs)).mul_left
      (sobolevC0 d s)
    refine hp.congr fun k ↦ ?_
    dsimp only [a]
    have hnn : 0 ≤ sobolevC0 d s * (((M + k + 1 : ℕ) : ℝ) ^ sobolevP d s)⁻¹ :=
      mul_nonneg hc0_nn (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    rw [Real.sq_sqrt hnn, Nat.add_comm M k]
  have hb_sum : Summable fun k : ℕ ↦ b k ^ 2 := by
    have hsob := (summable_nat_add_iff M).mpr (MvPolynomial.hasSphereSobolev_iff_add_one.mp hg)
    refine hsob.congr fun k ↦ ?_
    dsimp only [b]
    rw [Real.sq_sqrt (mul_nonneg (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) zero_le_one)
      (sq_nonneg _)), Nat.add_comm k M]
  have ha_tsum : ∑' k : ℕ, a k ^ 2 =
      sobolevC0 d s * ∑' k : ℕ, (((M + k + 1 : ℕ) : ℝ) ^ sobolevP d s)⁻¹ := by
    have hcongr : (fun k : ℕ ↦ a k ^ 2) =
        fun k ↦ sobolevC0 d s * (((M + k + 1 : ℕ) : ℝ) ^ sobolevP d s)⁻¹ := by
      funext k; dsimp only [a]
      exact Real.sq_sqrt
        (mul_nonneg hc0_nn (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
    rw [hcongr, tsum_mul_left]
  have hb_tsum : ∑' k : ℕ, b k ^ 2 ≤ MvPolynomial.sphereSobolevNormSq (Fin (d + 1)) s f := by
    have hcongr : (fun k : ℕ ↦ b k ^ 2) =
        fun k ↦ (((k + M : ℕ) : ℝ) ^ (2 * s) + 1) *
          ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) (k + M) f‖ ^ 2 := by
      funext k; dsimp only [b]
      rw [Real.sq_sqrt (mul_nonneg (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) zero_le_one)
        (sq_nonneg _)), Nat.add_comm M k]
    rw [hcongr, MvPolynomial.sphereSobolevNormSq_def]
    have hsplit := (MvPolynomial.hasSphereSobolev_iff_add_one.mp hg).sum_add_tsum_nat_add M
    have hnn : 0 ≤ ∑ m ∈ Finset.range M,
        ((m : ℝ) ^ (2 * s) + 1) * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m f‖ ^ 2 :=
      Finset.sum_nonneg fun m _ ↦
        mul_nonneg (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) zero_le_one) (sq_nonneg _)
    linarith
  let rhs : ℝ := Real.sqrt (sobolevC0 d s * ∑' k : ℕ, (((M + k + 1 : ℕ) : ℝ) ^ sobolevP d s)⁻¹) *
    MvPolynomial.sphereSobolevNorm (Fin (d + 1)) s f
  have hrange (K : ℕ) : ∑ k ∈ Finset.range K, ‖harmonicPiece g (M + k)‖ ≤ rhs := by
    have hcs : (∑ k ∈ Finset.range K, a k * b k) ^ 2 ≤
        (∑ k ∈ Finset.range K, a k ^ 2) * (∑ k ∈ Finset.range K, b k ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K) a b
    have ha_part : ∑ k ∈ Finset.range K, a k ^ 2 ≤
        sobolevC0 d s * ∑' k : ℕ, (((M + k + 1 : ℕ) : ℝ) ^ sobolevP d s)⁻¹ := by
      rw [← ha_tsum]
      exact ha_sum.sum_le_tsum (Finset.range K) (fun _ _ ↦ sq_nonneg _)
    have hb_part : ∑ k ∈ Finset.range K, b k ^ 2 ≤
        MvPolynomial.sphereSobolevNormSq (Fin (d + 1)) s f :=
      (hb_sum.sum_le_tsum (Finset.range K) (fun _ _ ↦ sq_nonneg _)).trans hb_tsum
    have hprod_sq : (∑ k ∈ Finset.range K, a k * b k) ^ 2 ≤ rhs ^ 2 := by
      dsimp only [rhs]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hc0_nn (tsum_nonneg fun _ ↦ by positivity)),
        MvPolynomial.sphereSobolevNorm_def,
        Real.sq_sqrt (MvPolynomial.sphereSobolevNormSq_nonneg s f)]
      exact hcs.trans (mul_le_mul ha_part hb_part (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (mul_nonneg hc0_nn (tsum_nonneg fun _ ↦ by positivity)))
    have hrhs_nn : 0 ≤ rhs :=
      mul_nonneg (Real.sqrt_nonneg _) (MvPolynomial.sphereSobolevNorm_nonneg _ _)
    have hab_le : ∑ k ∈ Finset.range K, a k * b k ≤ rhs :=
      (Real.le_sqrt_of_sq_le hprod_sq).trans_eq (Real.sqrt_sq hrhs_nn)
    exact (Finset.sum_le_sum fun k _ ↦ norm_harmonicPiece_le hd hs g (M + k)).trans hab_le
  have hsum : Summable fun k : ℕ ↦ ‖harmonicPiece g (M + k)‖ :=
    summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hrange
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hrange⟩

private lemma hasSum_harmonicPiece {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {g : C(UnitSphere d, ℝ)}
    (hg : MvPolynomial.HasSphereSobolev (Fin (d + 1)) s
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g)) :
    HasSum (harmonicPiece g) g := by
  have hnorm_sum : Summable fun m : ℕ ↦ ‖harmonicPiece g m‖ := by
    simpa using (summable_and_tsum_harmonicPiece_tail hd hs hg 0).1
  have hsum : Summable (harmonicPiece g) := hnorm_sum.of_norm
  have hLp : HasSum
      (fun m : ℕ ↦
        ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ
          (harmonicPiece g m))
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) :=
    (MvPolynomial.hasSum_sphereHarmonicProj _).congr_fun fun m ↦ toLp_harmonicPiece g m
  exact ContinuousMap.hasSum_of_hasSum_Lp hsum hLp

/-- **Spherical Sobolev Embedding** into $C(S^d, \mathbb{R})$: for $d \ge 1$ and $s > d / 2$,
there exists a Sobolev constant $C_{\mathrm{sob}} > 0$ depending only on $d$ and $s$ such that
every continuous function $g$ in $H^s(S^d)$ satisfies $\|g\|_\infty \le C_{\mathrm{sob}}
\|g\|_{H^s(S^d)}$. -/
theorem continuousMap_norm_le_const_mul_sphereSobolevNorm {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) :
    ∃ C_sob > 0, ∀ g : C(UnitSphere d, ℝ),
      MvPolynomial.HasSphereSobolev (Fin (d + 1)) s
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) →
      ‖g‖ ≤ C_sob * MvPolynomial.sphereSobolevNorm (Fin (d + 1)) s
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) := by
  let S_p : ℝ := ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ sobolevP d s)⁻¹
  have hp_pos : 0 < S_p := by
    have h0 : (1 : ℝ) ≤ S_p := by
      have hterm0 : (1 : ℝ) = (((0 + 1 : ℕ) : ℝ) ^ sobolevP d s)⁻¹ := by simp
      rw [hterm0]
      exact (summable_sobolev_pseries hs).le_tsum 0 (fun _ _ ↦ by positivity)
    linarith
  refine ⟨Real.sqrt (sobolevC0 d s * S_p),
    Real.sqrt_pos.mpr (mul_pos (sobolevC0_pos d s) hp_pos), fun g hg ↦ ?_⟩
  have hhas := hasSum_harmonicPiece hd hs hg
  have htail := summable_and_tsum_harmonicPiece_tail hd hs hg 0
  have hnorm_sum : Summable fun m : ℕ ↦ ‖harmonicPiece g m‖ := by simpa using htail.1
  calc ‖g‖ = ‖∑' m : ℕ, harmonicPiece g m‖ := by rw [hhas.tsum_eq]
    _ ≤ ∑' m : ℕ, ‖harmonicPiece g m‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ Real.sqrt (sobolevC0 d s * S_p) * MvPolynomial.sphereSobolevNorm (Fin (d + 1)) s
          (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) := by
        simpa [S_p] using htail.2

/-- Upper boundedness of the squared worst-case quadrature error set in $H^s(S^d)$ for $d \ge 1$
and $s > d / 2$. -/
theorem bddAbove_sphereSobolevWceSqSet {d N : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : Fin N → UnitSphere d) :
    BddAbove { e : ℝ | ∃ g : C(UnitSphere d, ℝ),
      MvPolynomial.HasSphereSobolev (Fin (d + 1)) s
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) ∧
      MvPolynomial.sphereSobolevNorm (Fin (d + 1)) s
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) ≤ 1 ∧
      e = ((N : ℝ)⁻¹ * ∑ i : Fin N, g (u i) - ∫ y, g y ∂(sphereProbMeasure d)) ^ 2 } := by
  obtain ⟨C, hC_pos, hC⟩ := continuousMap_norm_le_const_mul_sphereSobolevNorm hd hs
  refine ⟨(2 * C) ^ 2, ?_⟩
  rintro e ⟨g, hg_sob, hg_norm, rfl⟩
  have hg_le : ‖g‖ ≤ C := (hC g hg_sob).trans (mul_le_of_le_one_right hC_pos.le hg_norm)
  have hpt (x : UnitSphere d) : |g x| ≤ C :=
    (Real.norm_eq_abs (g x) ▸ ContinuousMap.norm_coe_le_norm g x).trans hg_le
  have havg : |(N : ℝ)⁻¹ * ∑ i : Fin N, g (u i)| ≤ C := by
    rw [abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg N)]
    by_cases hN : N = 0
    · subst hN; simp [hC_pos.le]
    · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      calc (N : ℝ)⁻¹ * |∑ i : Fin N, g (u i)|
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |g (u i)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, C :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt (u i)) (by positivity)
        _ = C := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hN_pos.ne']
  have hint : |∫ y, g y ∂(sphereProbMeasure d)| ≤ C := by
    calc |∫ y, g y ∂(sphereProbMeasure d)|
        ≤ ∫ y, |g y| ∂(sphereProbMeasure d) := abs_integral_le_integral_abs
      _ ≤ ∫ _y : UnitSphere d, C ∂(sphereProbMeasure d) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const C)
            (ae_of_all _ hpt)
      _ = C := by simp
  have hdiff : |(N : ℝ)⁻¹ * ∑ i : Fin N, g (u i) - ∫ y, g y ∂(sphereProbMeasure d)| ≤ 2 * C := by
    calc |(N : ℝ)⁻¹ * ∑ i : Fin N, g (u i) - ∫ y, g y ∂(sphereProbMeasure d)|
        ≤ |(N : ℝ)⁻¹ * ∑ i : Fin N, g (u i)| + |∫ y, g y ∂(sphereProbMeasure d)| :=
          abs_sub _ _
      _ ≤ C + C := add_le_add havg hint
      _ = 2 * C := by ring
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2

/-- Any unit-ball function $g \in H^s(S^d)$ witnesses a lower bound on `sphereSobolevWceSq d N s u`
when $d \ge 1$ and $s > d / 2$. -/
theorem le_sphereSobolevWceSq_of_mem {d N : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {u : Fin N → UnitSphere d} {g : C(UnitSphere d, ℝ)}
    (hg_sob : MvPolynomial.HasSphereSobolev (Fin (d + 1)) s
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g))
    (hg_norm : MvPolynomial.sphereSobolevNorm (Fin (d + 1)) s
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) ≤ 1) :
    ((N : ℝ)⁻¹ * ∑ i : Fin N, g (u i) - ∫ y, g y ∂(sphereProbMeasure d)) ^ 2 ≤
      sphereSobolevWceSq d N s u := by
  rw [sphereSobolevWceSq_def]
  exact le_csSup (bddAbove_sphereSobolevWceSqSet hd hs u) ⟨g, hg_sob, hg_norm, rfl⟩

private lemma abs_repr_harmonicHilbertBasis_le_one {d : ℕ} {s : ℝ} {g : C(UnitSphere d, ℝ)}
    (hg_sob : MvPolynomial.HasSphereSobolev (Fin (d + 1)) s
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g))
    (hg_norm : MvPolynomial.sphereSobolevNorm (Fin (d + 1)) s
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) ≤ 1)
    (p : Σ m : ℕ, Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) m))) :
    |MvPolynomial.sphericalHarmonicHilbertBasis.repr
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) p| ≤
      1 := by
  obtain ⟨m, j⟩ := p
  let f := ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g
  let b := MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin (d + 1))
  have hsq1 : (b.repr f ⟨m, j⟩) ^ 2 ≤
      ∑ j' : Fin (Module.finrank ℝ
        (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) m)),
        (b.repr f ⟨m, j'⟩) ^ 2 :=
    Finset.single_le_sum (f := fun j' ↦ (b.repr f ⟨m, j'⟩) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hproj_sq :
      ∑ j' : Fin (Module.finrank ℝ
        (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) m)),
        (b.repr f ⟨m, j'⟩) ^ 2 =
        ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m f‖ ^ 2 :=
    (MvPolynomial.norm_sphereHarmonicProj_sq_eq_sum_repr m f).symm
  have hle_f : ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m f‖ ^ 2 ≤ ‖f‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (MvPolynomial.norm_sphereHarmonicProj_le m f) 2
  have hf_le1 : ‖f‖ ≤ 1 := (MvPolynomial.norm_le_sphereSobolevNorm hg_sob).trans hg_norm
  have hsq_le1 : (b.repr f ⟨m, j⟩) ^ 2 ≤ 1 :=
    hsq1.trans (hproj_sq.le.trans (hle_f.trans (pow_le_one₀ (norm_nonneg _) hf_le1)))
  exact abs_le.mpr (abs_le_of_sq_le_sq' (hsq_le1.trans_eq (one_pow 2).symm) zero_le_one)

private lemma sum_harmonicPiece_apply_eq {d : ℕ} (M : ℕ) (g : C(UnitSphere d, ℝ))
    (z : UnitSphere d) :
    (∑ m ∈ Finset.range M, harmonicPiece g m) z =
      ∑ p ∈ (Finset.range M).sigma (fun m ↦ (Finset.univ : Finset (Fin (Module.finrank ℝ
        (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) m))))),
        MvPolynomial.sphericalHarmonicHilbertBasis.repr
          (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g)
            p *
          harmonicBasisPiece d p z := by
  calc (∑ m ∈ Finset.range M, harmonicPiece g m) z
      = ∑ m ∈ Finset.range M, harmonicPiece g m z := by
          simp only [FunLike.coe_sum, Finset.sum_apply]
    _ = ∑ m ∈ Finset.range M, ∑ j : Fin (Module.finrank ℝ
          (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) m)),
          MvPolynomial.sphericalHarmonicHilbertBasis.repr
            (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g)
              ⟨m, j⟩ *
            harmonicBasisPiece d ⟨m, j⟩ z := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          refine (congrArg (fun h : C(UnitSphere d, ℝ) ↦ h z)
            (harmonicPiece_eq_sum_hilbertBasis g m)).trans ?_
          refine (congrFun (FunLike.coe_sum _ _) z).trans
            ((Finset.sum_apply z _ _).trans ?_)
          exact Finset.sum_congr rfl fun j _ ↦ rfl
    _ = _ :=
          (Finset.sum_sigma (Finset.range M)
            (fun m ↦ (Finset.univ : Finset (Fin (Module.finrank ℝ
              (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) m)))))
            (fun p ↦ MvPolynomial.sphericalHarmonicHilbertBasis.repr
              (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g)
                p *
              harmonicBasisPiece d p z)).symm

private lemma abs_sum_mul_sub_le {ι : Type*} (s : Finset ι) (c u v : ι → ℝ) {B : ℝ}
    (hc : ∀ p ∈ s, |c p| ≤ 1) (huv : ∀ p ∈ s, |u p - v p| ≤ B) :
    |∑ p ∈ s, c p * u p - ∑ p ∈ s, c p * v p| ≤ (s.card : ℝ) * B := by
  calc |∑ p ∈ s, c p * u p - ∑ p ∈ s, c p * v p|
      = |∑ p ∈ s, (c p * u p - c p * v p)| := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ p ∈ s, |c p * u p - c p * v p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ s, B := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        rw [← mul_sub, abs_mul]
        exact (mul_le_mul (hc p hp) (huv p hp) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = (s.card : ℝ) * B := by simp [nsmul_eq_mul]

private lemma sum_harmonicPiece_sub_abs_le {d : ℕ} (M : ℕ) (g : C(UnitSphere d, ℝ))
    (x y : UnitSphere d) {B : ℝ}
    (hcoeff : ∀ p : Σ m : ℕ, Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) m)),
      |MvPolynomial.sphericalHarmonicHilbertBasis.repr
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g)
          p| ≤ 1)
    (hdiff : ∀ p ∈ (Finset.range M).sigma (fun m ↦
      (Finset.univ : Finset (Fin (Module.finrank ℝ
        (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) m))))),
      |harmonicBasisPiece d p x - harmonicBasisPiece d p y| ≤ B) :
    |(∑ m ∈ Finset.range M, harmonicPiece g m) x -
        (∑ m ∈ Finset.range M, harmonicPiece g m) y| ≤
      (((Finset.range M).sigma fun m ↦ (Finset.univ : Finset (Fin (Module.finrank ℝ
        (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) m))))).card : ℝ) * B :=
  (congrArg abs (congrArg₂ (· - ·) (sum_harmonicPiece_apply_eq M g x)
    (sum_harmonicPiece_apply_eq M g y))).le.trans
    (abs_sum_mul_sub_le _ _ _ _ (fun p _ ↦ hcoeff p) hdiff)

private lemma sphereSobolev_unitBall_equicontinuous {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : C(UnitSphere d, ℝ),
      MvPolynomial.HasSphereSobolev (Fin (d + 1)) s
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) →
      MvPolynomial.sphereSobolevNorm (Fin (d + 1)) s
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) ≤ 1 →
      ∀ x y : UnitSphere d, dist x y < δ → |g x - g y| ≤ ε := by
  let fseq : ℕ → ℝ := fun m ↦ (((m + 1 : ℕ) : ℝ) ^ sobolevP d s)⁻¹
  have hf_sum : Summable fseq := summable_sobolev_pseries hs
  have htend : Filter.Tendsto (fun M : ℕ ↦ ∑' k : ℕ, fseq (M + k)) Filter.atTop (𝓝 0) := by
    have h1 := hf_sum.hasSum.tendsto_sum_nat
    have hsplit (M : ℕ) : (∑' k : ℕ, fseq (M + k)) =
        (∑' m : ℕ, fseq m) - ∑ m ∈ Finset.range M, fseq m := by
      have h := hf_sum.sum_add_tsum_nat_add M
      have hcomm : (∑' k : ℕ, fseq (M + k)) = ∑' k : ℕ, fseq (k + M) :=
        tsum_congr fun k ↦ by rw [Nat.add_comm M k]
      linarith
    simp_rw [hsplit]
    have hsub0 : (∑' m : ℕ, fseq m) - ∑' m : ℕ, fseq m = 0 := sub_self _
    simpa [hsub0] using (tendsto_const_nhds (x := ∑' m : ℕ, fseq m)).sub h1
  have htarget_pos : 0 < (ε / 3) ^ 2 / sobolevC0 d s :=
    div_pos (sq_pos_of_pos (by linarith)) (sobolevC0_pos d s)
  obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds htarget_pos)).exists
  let idxSet : Finset (Σ m : ℕ, Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) m))) :=
    (Finset.range M).sigma fun m ↦ Finset.univ
  let K : ℝ := (idxSet.card : ℝ) + 1
  have hK_pos : 0 < K := by positivity
  have huc : ∀ p ∈ idxSet, ∃ δ_p > 0, ∀ x y : UnitSphere d, dist x y < δ_p →
      |harmonicBasisPiece d p x - harmonicBasisPiece d p y| < ε / (3 * K) := by
    intro p _
    have hcont : Continuous (harmonicBasisPiece d p) := (harmonicBasisPiece d p).continuous
    have hunif := CompactSpace.uniformContinuous_of_continuous hcont
    exact Metric.uniformContinuous_iff.mp hunif (ε / (3 * K)) (div_pos hε (by positivity))
  choose δ_fn hδ_pos hδ_spec using huc
  let δ : ℝ := if hne : idxSet.Nonempty then
    idxSet.inf' hne (fun p ↦ if hp : p ∈ idxSet then δ_fn p hp else 1) else 1
  have hδ_gt0 : 0 < δ := by
    dsimp only [δ]
    split_ifs with hne
    · refine (Finset.lt_inf'_iff hne).mpr fun p hp ↦ ?_
      simp [hp, hδ_pos p hp]
    · exact one_pos
  refine ⟨δ, hδ_gt0, fun g hg_sob hg_norm x y hxy ↦ ?_⟩
  let f := ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g
  let g_M : C(UnitSphere d, ℝ) := ∑ m ∈ Finset.range M, harmonicPiece g m
  have htail_le : ‖g - g_M‖ ≤ ε / 3 := by
    have hsum := hasSum_harmonicPiece hd hs hg_sob
    have htail_norm := (summable_and_tsum_harmonicPiece_tail hd hs hg_sob M).2
    have hdiff_eq : g - g_M = ∑' k : ℕ, harmonicPiece g (M + k) := by
      have hsplit := hsum.summable.sum_add_tsum_nat_add M
      have hcomm : (∑' k : ℕ, harmonicPiece g (M + k)) = ∑' k : ℕ, harmonicPiece g (k + M) := by
        congr 1; funext k; rw [Nat.add_comm M k]
      rw [hcomm]
      exact sub_eq_of_eq_add' (hsum.tsum_eq.symm.trans hsplit.symm)
    have hsum_tail_norm : Summable fun k : ℕ ↦ ‖harmonicPiece g (M + k)‖ :=
      (summable_and_tsum_harmonicPiece_tail hd hs hg_sob M).1
    have hsqrt_le :
        Real.sqrt (sobolevC0 d s * ∑' k : ℕ, (((M + k + 1 : ℕ) : ℝ) ^ sobolevP d s)⁻¹) ≤
          ε / 3 := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      have hlt : sobolevC0 d s * ∑' k : ℕ, fseq (M + k) < (ε / 3) ^ 2 :=
        (lt_div_iff₀' (sobolevC0_pos d s)).mp hM
      exact hlt.le
    calc ‖g - g_M‖ = ‖∑' k : ℕ, harmonicPiece g (M + k)‖ := by rw [hdiff_eq]
      _ ≤ ∑' k : ℕ, ‖harmonicPiece g (M + k)‖ := norm_tsum_le_tsum_norm hsum_tail_norm
      _ ≤ Real.sqrt (sobolevC0 d s * ∑' k : ℕ, (((M + k + 1 : ℕ) : ℝ) ^ sobolevP d s)⁻¹) *
            MvPolynomial.sphereSobolevNorm (Fin (d + 1)) s f := htail_norm
      _ ≤ (ε / 3) * 1 := mul_le_mul hsqrt_le hg_norm (MvPolynomial.sphereSobolevNorm_nonneg _ _)
          (by linarith)
      _ = ε / 3 := mul_one _
  have hgM_diff : |g_M x - g_M y| ≤ ε / 3 := by
    have hbd := sum_harmonicPiece_sub_abs_le M g x y
      (abs_repr_harmonicHilbertBasis_le_one hg_sob hg_norm)
      fun p hp ↦ by
        refine (hδ_spec p hp x y ?_).le
        refine hxy.trans_le ?_
        have hne : idxSet.Nonempty := ⟨p, hp⟩
        dsimp only [δ]
        rw [dite_eq_left hne]
        exact (Finset.inf'_le _ hp).trans_eq (dite_eq_left hp)
    dsimp only [g_M]
    calc |(∑ m ∈ Finset.range M, harmonicPiece g m) x -
            (∑ m ∈ Finset.range M, harmonicPiece g m) y|
        ≤ (idxSet.card : ℝ) * (ε / (3 * K)) := hbd
      _ ≤ K * (ε / (3 * K)) :=
          mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (by positivity)
      _ = ε / 3 := by field_simp [hK_pos.ne']
  have hx_tail : |g x - g_M x| ≤ ε / 3 :=
    (Real.norm_eq_abs (g x - g_M x) ▸ ContinuousMap.norm_coe_le_norm (g - g_M) x).trans htail_le
  have hy_tail : |g y - g_M y| ≤ ε / 3 :=
    (Real.norm_eq_abs (g y - g_M y) ▸ ContinuousMap.norm_coe_le_norm (g - g_M) y).trans htail_le
  calc |g x - g y|
      = |(g x - g_M x) + (g_M x - g_M y) - (g y - g_M y)| := by ring_nf
    _ ≤ |(g x - g_M x) + (g_M x - g_M y)| + |g y - g_M y| := abs_sub _ _
    _ ≤ |g x - g_M x| + |g_M x - g_M y| + |g y - g_M y| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ε / 3 + ε / 3 + ε / 3 := add_le_add (add_le_add hx_tail hgM_diff) hy_tail
    _ = ε := by ring

/-- Continuity of the squared worst-case spherical Sobolev error `sphereSobolevWceSq d N s` on
$(S^d)^N$ for $d \ge 1$, $s > d / 2$, and $N \ge 1$. -/
theorem continuous_sphereSobolevWceSq {d N : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (hN : 1 ≤ N) :
    Continuous (sphereSobolevWceSq d N s) := by
  obtain ⟨C, hC_pos, hC⟩ := continuousMap_norm_le_const_mul_sphereSobolevNorm hd hs
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Metric.continuous_iff]
  intro u₀ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := sphereSobolev_unitBall_equicontinuous hd hs
    (ε := ε / (8 * C)) (by positivity)
  refine ⟨δ, hδ_pos, fun u hu ↦ ?_⟩
  let err (g : C(UnitSphere d, ℝ)) (v : Fin N → UnitSphere d) : ℝ :=
    (N : ℝ)⁻¹ * ∑ i : Fin N, g (v i) - ∫ y, g y ∂(sphereProbMeasure d)
  have herr_diff : ∀ g : C(UnitSphere d, ℝ),
      MvPolynomial.HasSphereSobolev (Fin (d + 1)) s
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) →
      MvPolynomial.sphereSobolevNorm (Fin (d + 1)) s
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) ≤ 1 →
      |err g u ^ 2 - err g u₀ ^ 2| ≤ ε / 2 := by
    intro g hg_sob hg_norm
    have hg_le : ‖g‖ ≤ C := (hC g hg_sob).trans (mul_le_of_le_one_right hC_pos.le hg_norm)
    have herr_bd (v : Fin N → UnitSphere d) : |err g v| ≤ 2 * C := by
      have hpt (x : UnitSphere d) : |g x| ≤ C :=
        (Real.norm_eq_abs (g x) ▸ ContinuousMap.norm_coe_le_norm g x).trans hg_le
      have havg : |(N : ℝ)⁻¹ * ∑ i : Fin N, g (v i)| ≤ C := by
        rw [abs_mul, abs_inv, abs_of_nonneg hN_pos.le]
        calc (N : ℝ)⁻¹ * |∑ i : Fin N, g (v i)|
            ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |g (v i)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, C :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt (v i)) (by positivity)
          _ = C := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hN_pos.ne']
      have hint : |∫ y, g y ∂(sphereProbMeasure d)| ≤ C :=
        abs_integral_le_integral_abs.trans
          ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const C)
            (ae_of_all _ hpt)).trans (by simp))
      exact (abs_sub _ _).trans (by linarith)
    have hdiff_lin : |err g u - err g u₀| ≤ ε / (8 * C) := by
      have hsub : err g u - err g u₀ = (N : ℝ)⁻¹ * ∑ i : Fin N, (g (u i) - g (u₀ i)) := by
        dsimp only [err]
        rw [sub_sub_sub_cancel_right, ← mul_sub, ← Finset.sum_sub_distrib]
      rw [hsub, abs_mul, abs_inv, abs_of_nonneg hN_pos.le]
      have hpt_i (i : Fin N) : |g (u i) - g (u₀ i)| ≤ ε / (8 * C) := by
        refine hδ g hg_sob hg_norm (u i) (u₀ i) ?_
        exact (dist_le_pi_dist u u₀ i).trans_lt hu
      calc (N : ℝ)⁻¹ * |∑ i : Fin N, (g (u i) - g (u₀ i))|
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |g (u i) - g (u₀ i)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (ε / (8 * C)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt_i i) (by positivity)
        _ = ε / (8 * C) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hN_pos.ne']
    have hsum_bd : |err g u + err g u₀| ≤ 4 * C :=
      (abs_add_le _ _).trans (by linarith [herr_bd u, herr_bd u₀])
    calc |err g u ^ 2 - err g u₀ ^ 2|
        = |err g u + err g u₀| * |err g u - err g u₀| := by
          rw [← abs_mul]; congr 1; ring
      _ ≤ (4 * C) * (ε / (8 * C)) := mul_le_mul hsum_bd hdiff_lin (abs_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp [hC_pos.ne']; ring
  have hnonempty (v : Fin N → UnitSphere d) :
      { e : ℝ | ∃ g : C(UnitSphere d, ℝ),
        MvPolynomial.HasSphereSobolev (Fin (d + 1)) s
          (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) ∧
        MvPolynomial.sphereSobolevNorm (Fin (d + 1)) s
          (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) ≤ 1 ∧
        e = err g v ^ 2 }.Nonempty := by
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · simp [MvPolynomial.HasSphereSobolev.zero]
    · simp
    · simp [err]
  have hle1 : sphereSobolevWceSq d N s u ≤ sphereSobolevWceSq d N s u₀ + ε / 2 := by
    rw [sphereSobolevWceSq_def]
    refine csSup_le (hnonempty u) ?_
    rintro _ ⟨g, hg_sob, hg_norm, rfl⟩
    have hmem : err g u₀ ^ 2 ≤ sphereSobolevWceSq d N s u₀ :=
      le_sphereSobolevWceSq_of_mem hd hs hg_sob hg_norm
    linarith [(abs_le.mp (herr_diff g hg_sob hg_norm)).2]
  have hle2 : sphereSobolevWceSq d N s u₀ ≤ sphereSobolevWceSq d N s u + ε / 2 := by
    rw [sphereSobolevWceSq_def]
    refine csSup_le (hnonempty u₀) ?_
    rintro _ ⟨g, hg_sob, hg_norm, rfl⟩
    have hmem : err g u ^ 2 ≤ sphereSobolevWceSq d N s u :=
      le_sphereSobolevWceSq_of_mem hd hs hg_sob hg_norm
    linarith [(abs_le.mp (herr_diff g hg_sob hg_norm)).1]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Integrability of `sphereSobolevWceSq d N s` with respect to `jitteredSampleMeasure d N R`
whenever $d \ge 1$, $s > d / 2$, and $N \ge 1$. -/
theorem integrable_sphereSobolevWceSq {d N : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (hN : 1 ≤ N) (R : Fin N → Set (UnitSphere d)) :
    Integrable (sphereSobolevWceSq d N s) (jitteredSampleMeasure d N R) :=
  (continuous_sphereSobolevWceSq hd hs hN).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Deterministic node extraction by the first-moment method: for any area-regular partition `R`
of $S^d$ ($d \ge 1$) and $s > d / 2$, there exists a deterministic configuration `u` with
`u i ∈ R i` whose worst-case Sobolev quadrature error is at most `qmcJitteredRmse d N s R`. -/
theorem exists_mem_pi_sphereSobolevWceSq_le {d N : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) {R : Fin N → Set (UnitSphere d)}
    (hR : IsAreaRegularPartition d N R) :
    ∃ u : Fin N → UnitSphere d,
      (∀ i : Fin N, u i ∈ R i) ∧
        Real.sqrt (sphereSobolevWceSq d N s u) ≤ qmcJitteredRmse d N s R := by
  have hN : 1 ≤ N := hR.one_le
  let μJ : Measure (Fin N → UnitSphere d) := jitteredSampleMeasure d N R
  have hprob : IsProbabilityMeasure μJ := isProbabilityMeasure_jitteredSampleMeasure hR
  let S : Set (Fin N → UnitSphere d) := Set.univ.pi R
  have hS_meas : MeasurableSet S :=
    MeasurableSet.univ_pi fun i ↦ (hR.isClosed_cell i).measurableSet
  have hS_prob : μJ S = 1 := by
    dsimp only [μJ, S]
    rw [jitteredSampleMeasure_pi]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    refine ProbabilityTheory.cond_apply_self ?_ (measure_ne_top _ _)
    intro h0
    have hreal := hR.measureReal_eq i
    rw [Measure.real, h0, ENNReal.toReal_zero] at hreal
    have hpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
    linarith
  have hS_ae : ∀ᵐ u ∂μJ, u ∈ S := by
    rw [ae_iff]
    have hcompl : μJ Sᶜ = 0 := by
      rw [measure_compl hS_meas (measure_ne_top μJ S), hS_prob, hprob.measure_univ, tsub_self]
    simpa [Set.compl_def] using hcompl
  by_contra hnone
  push Not at hnone
  have hlt_ae : ∀ᵐ u ∂μJ, qmcJitteredRmse d N s R ^ 2 < sphereSobolevWceSq d N s u := by
    filter_upwards [hS_ae] with u hu
    have hsqrt_lt : qmcJitteredRmse d N s R < Real.sqrt (sphereSobolevWceSq d N s u) :=
      hnone u (fun i ↦ hu i (Set.mem_univ i))
    have hsq := pow_lt_pow_left₀ hsqrt_lt (qmcJitteredRmse_nonneg d N s R) two_ne_zero
    rwa [Real.sq_sqrt (sphereSobolevWceSq_nonneg d N s u)] at hsq
  have hle_ae : (fun _ : Fin N → UnitSphere d ↦ qmcJitteredRmse d N s R ^ 2) ≤ᵐ[μJ]
      sphereSobolevWceSq d N s := by
    filter_upwards [hlt_ae] with u hu
    exact hu.le
  have hint_wce : Integrable (sphereSobolevWceSq d N s) μJ :=
    integrable_sphereSobolevWceSq hd hs hN R
  have heq_int : ∫ _ : Fin N → UnitSphere d, qmcJitteredRmse d N s R ^ 2 ∂μJ =
      ∫ u, sphereSobolevWceSq d N s u ∂μJ := by
    rw [integral_const, Measure.real, hprob.measure_univ, ENNReal.toReal_one, one_smul,
      ← qmcJitteredRmse_sq_eq_integral]
  have hae_eq := (integral_eq_iff_of_ae_le (integrable_const _) hint_wce hle_ae).mp heq_int
  have hfalse : ∀ᵐ u ∂μJ, False := by
    filter_upwards [hlt_ae, hae_eq] with u hlt heq
    exact hlt.ne heq
  have huniv0 : μJ Set.univ = 0 := by
    rw [ae_iff] at hfalse
    simpa only [not_false_eq_true, Set.ofPred_true] using hfalse
  exact one_ne_zero (hprob.measure_univ.symm.trans huniv0)

end SobolevEmbedding

end Quadrature

end
