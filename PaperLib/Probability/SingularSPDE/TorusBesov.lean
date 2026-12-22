module

public import PaperLib.Probability.SingularSPDE.Paraproduct
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.Kronecker

/-!
# Periodic Distributions, Littlewood–Paley Blocks, and Besov–Hölder Spaces on $\mathbb{T}^d$
Under standard Lean axioms, periodic harmonic analysis and paracontrolled foundations on the unit
$d$-torus
$\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$ (`UnitAddTorus (Fin d)` with Haar measure `volume`):
periodic distributions $\mathcal{S}'(\mathbb{T}^d)$, smooth dyadic Littlewood–Paley partitions
and finite-sum blocks, Besov–Hölder spaces $\mathcal{C}^\beta(\mathbb{T}^d)$ and little Besov
spaces $c^\beta(\mathbb{T}^d)$, periodic Bony paraproducts/resonant products/GIP commutators,
periodic Laplacian/Bessel inverse/heat semigroup, radial mollifiers, 2D PAM Wick constants, and
nontrivial positive and negative witnesses.

## Main declarations
* `ProbabilityTheory.torusFreqVec`, `ProbabilityTheory.IsTemperateFourierSeq`,
  `ProbabilityTheory.TorusDistribution`, `ProbabilityTheory.TorusDistribution.ofFun`,
  `ProbabilityTheory.TorusDistribution.ofRealFun`,
  `ProbabilityTheory.TorusDistribution.ofRealConst`,
  `ProbabilityTheory.TorusDistribution.singleMode`, `ProbabilityTheory.TorusDistribution.dirac`,
  `ProbabilityTheory.IsSmoothTorusDist`, `ProbabilityTheory.IsRealTorusDistribution`.
* `ProbabilityTheory.IsDyadicLPPartition`, `ProbabilityTheory.canonicalLPChi`,
  `ProbabilityTheory.canonicalLPRho`, `ProbabilityTheory.isDyadicLPPartition_canonical`,
  `ProbabilityTheory.lpSymbol`, `ProbabilityTheory.torusFreqCube`,
  `ProbabilityTheory.torusLPBlock`, `ProbabilityTheory.torusLPPartialSum`.
* `ProbabilityTheory.torusLPBlockSupNorm`, `ProbabilityTheory.MemTorusBesovHolder`,
  `ProbabilityTheory.torusBesovNorm`, `ProbabilityTheory.torusBesovDist`,
  `ProbabilityTheory.MemLittleTorusBesovHolder`, `ProbabilityTheory.IsContOnTorusBesov`,
  `ProbabilityTheory.torusContinuousRep`, `ProbabilityTheory.HasTorusContinuousRep`.
* `ProbabilityTheory.torusBlockMulHat`, `ProbabilityTheory.torusBlockMulDist`,
  `ProbabilityTheory.torusParaproduct`, `ProbabilityTheory.torusResonant`,
  `ProbabilityTheory.HasTorusResonantProduct`, `ProbabilityTheory.torusProduct`,
  `ProbabilityTheory.torusCommutatorShell`, `ProbabilityTheory.torusCommutator`,
  `ProbabilityTheory.HasTorusCommutator`, `ProbabilityTheory.torusProduct_ofRealConst`.
* `ProbabilityTheory.torusLaplacian`, `ProbabilityTheory.torusBesselInv`,
  `ProbabilityTheory.torusHeatSemigroup`, `ProbabilityTheory.IsRadialSmoothMollifier`,
  `ProbabilityTheory.rescaledMollifier`, `ProbabilityTheory.mollifierFourierTransform`,
  `ProbabilityTheory.torusMollify`, `ProbabilityTheory.pamWickConstant`.
* `ProbabilityTheory.exists_memLittleTorusBesovHolder_nontrivial`,
  `ProbabilityTheory.not_memTorusBesovHolder_dirac_zero`.

## References

* Yanghai Yu, Jinlu Li, Xing Wu, *Ill-posedness and inviscid limit of the basic equations of
  fluid dynamics in Besov spaces*, arXiv:2507.02247 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Topology UnitAddTorus
open scoped ContDiff ENNReal

namespace ProbabilityTheory

/-! ### Periodic distributions on `UnitAddTorus (Fin d)` -/

section TorusDistributions

variable {d : ℕ}

/-- Euclidean frequency vector $k \in \mathbb{Z}^d \hookrightarrow \mathbb{R}^d$. -/
noncomputable def torusFreqVec (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun m : Fin d ↦ (k m : ℝ))
@[simp, grind =] theorem torusFreqVec_apply (k : Fin d → ℤ) (m : Fin d) :
    (torusFreqVec k).ofLp m = (k m : ℝ) := rfl
@[simp, grind =] theorem torusFreqVec_zero : torusFreqVec (0 : Fin d → ℤ) = 0 := by
  ext m; simp [torusFreqVec]
@[simp, grind =] theorem torusFreqVec_neg (k : Fin d → ℤ) :
    torusFreqVec (-k) = -torusFreqVec k := by ext m; simp [torusFreqVec]
/-- Each coordinate magnitude $|k_m|$ is bounded by the Euclidean norm $\|k\|$. -/
theorem abs_le_norm_torusFreqVec (k : Fin d → ℤ) (m : Fin d) : |(k m : ℝ)| ≤ ‖torusFreqVec k‖ := by
  simpa [torusFreqVec, Real.norm_eq_abs] using PiLp.norm_apply_le (torusFreqVec k) m

/-- Temperate (polynomially bounded) Fourier growth characterizing $\mathcal{S}'(\mathbb{T}^d)$. -/
def IsTemperateFourierSeq (uHat : (Fin d → ℤ) → ℂ) : Prop :=
  ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ k : Fin d → ℤ, ‖uHat k‖ ≤ C * (1 + ‖torusFreqVec k‖) ^ M
@[simp, grind =] theorem isTemperateFourierSeq_iff (uHat : (Fin d → ℤ) → ℂ) :
    IsTemperateFourierSeq uHat ↔
      ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ k : Fin d → ℤ, ‖uHat k‖ ≤ C * (1 + ‖torusFreqVec k‖) ^ M :=
  Iff.rfl
/-- Every uniformly bounded Fourier sequence is temperate. -/
theorem isTemperateFourierSeq_of_bounded {uHat : (Fin d → ℤ) → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ k : Fin d → ℤ, ‖uHat k‖ ≤ C) : IsTemperateFourierSeq uHat :=
  ⟨0, C, hC, fun k ↦ by simpa using hb k⟩

/-- Pointwise multiplication of two temperate Fourier sequences is temperate. -/
theorem isTemperateFourierSeq_mul {m uHat : (Fin d → ℤ) → ℂ}
    (hm : IsTemperateFourierSeq m) (hu : IsTemperateFourierSeq uHat) :
    IsTemperateFourierSeq (fun k ↦ m k * uHat k) := by
  rcases hm with ⟨M₁, C₁, hC₁, hb₁⟩; rcases hu with ⟨M₂, C₂, hC₂, hb₂⟩
  refine ⟨M₁ + M₂, C₁ * C₂, mul_nonneg hC₁ hC₂, fun k ↦ ?_⟩
  rw [norm_mul, pow_add]
  exact (mul_le_mul (hb₁ k) (hb₂ k) (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Complex subspace of temperate Fourier coefficient sequences on $\mathbb{Z}^d$. -/
def temperateFourierSubmodule (d : ℕ) : Submodule ℂ ((Fin d → ℤ) → ℂ) where
  carrier := {uHat | IsTemperateFourierSeq uHat}
  zero_mem' := isTemperateFourierSeq_of_bounded le_rfl (fun _ ↦ by simp)
  add_mem' := fun ⟨M₁, C₁, hC₁, hb₁⟩ ⟨M₂, C₂, hC₂, hb₂⟩ ↦
    ⟨max M₁ M₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun k ↦ by
      have h1 : 1 ≤ 1 + ‖torusFreqVec k‖ := le_add_of_nonneg_right (norm_nonneg _)
      exact (norm_add_le _ _).trans ((add_le_add
        ((hb₁ k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_left _ _)) hC₁))
        ((hb₂ k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_right _ _)) hC₂))
        ).trans_eq (by ring))⟩
  smul_mem' := fun c _ ⟨M, C, hC, hb⟩ ↦
    ⟨M, ‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun k ↦ by
      rw [Pi.smul_apply, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb k) (norm_nonneg c)⟩

/-- Space $\mathcal{S}'(\mathbb{T}^d)$ of periodic distributions on $\mathbb{T}^d$. -/
abbrev TorusDistribution (d : ℕ) : Type := temperateFourierSubmodule d

/-- Canonical projection of a Fourier sequence into $\mathcal{S}'(\mathbb{T}^d)$ when temperate. -/
noncomputable def torusDistOfFourierSeq (wHat : (Fin d → ℤ) → ℂ) : TorusDistribution d := by
  classical exact if h : IsTemperateFourierSeq wHat then ⟨wHat, h⟩ else 0
@[simp] theorem torusDistOfFourierSeq_zero : torusDistOfFourierSeq (0 : (Fin d → ℤ) → ℂ) = 0 := by
  dsimp only [torusDistOfFourierSeq]; split_ifs <;> rfl
/-- On any temperate Fourier sequence, `torusDistOfFourierSeq` preserves the sequence verbatim. -/
theorem torusDistOfFourierSeq_val_of_temperate {wHat : (Fin d → ℤ) → ℂ}
    (hw : IsTemperateFourierSeq wHat) : (torusDistOfFourierSeq wHat).val = wHat := by
  dsimp only [torusDistOfFourierSeq]; split_ifs; rfl
private lemma norm_mFourier_apply (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    ‖mFourier k x‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, norm_prod, AddCircle.fourier_apply, Circle.norm_coe,
    Finset.prod_const_one]
private lemma integral_mFourier_neg_mul (k m : Fin d → ℤ) :
    ∫ x : UnitAddTorus (Fin d), mFourier (-k) x * mFourier m x = if k = m then 1 else 0 := by
  simp_rw [← mFourier_add]
  rw [TauCeti.UnitAddTorus.integral_mFourier (-k + m)]
  congr 1
  exact propext (neg_add_eq_zero)

/-- Temperateness of the Haar Fourier coefficients `UnitAddTorus.mFourierCoeff f`. -/
theorem isTemperateFourierSeq_mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) :
    IsTemperateFourierSeq (mFourierCoeff f) := by
  refine isTemperateFourierSeq_of_bounded (C := ∫ x : UnitAddTorus (Fin d), ‖f x‖)
    (MeasureTheory.integral_nonneg fun x ↦ norm_nonneg (f x)) fun k ↦ ?_
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact (MeasureTheory.norm_integral_le_integral_norm _).trans_eq <|
    congrArg _ (funext fun x ↦ by rw [smul_eq_mul, norm_mul, norm_mFourier_apply, one_mul])

namespace TorusDistribution

/-- Canonical embedding of $f : \mathbb{T}^d \to \mathbb{C}$ into $\mathcal{S}'(\mathbb{T}^d)$. -/
noncomputable def ofFun (f : UnitAddTorus (Fin d) → ℂ) : TorusDistribution d :=
  ⟨mFourierCoeff f, isTemperateFourierSeq_mFourierCoeff f⟩
@[simp, grind =] theorem ofFun_val (f : UnitAddTorus (Fin d) → ℂ) (k : Fin d → ℤ) :
    (ofFun f).val k = mFourierCoeff f k := rfl
@[simp] theorem ofFun_zero : ofFun (0 : UnitAddTorus (Fin d) → ℂ) = 0 := by
  ext k; simp [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
/-- Additivity of `TorusDistribution.ofFun` for Haar-integrable functions. -/
theorem ofFun_add {f g : UnitAddTorus (Fin d) → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) : ofFun (f + g) = ofFun f + ofFun g := by
  ext k; simp only [ofFun_val, Submodule.coe_add, Pi.add_apply,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, smul_eq_mul, mul_add]
  have hm : ∀ {h : UnitAddTorus (Fin d) → ℂ}, Integrable h volume →
      Integrable (fun x ↦ mFourier (-k) x * h x) volume := fun hh ↦
    hh.bdd_mul (mFourier (-k)).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by rw [norm_mFourier_apply])
  exact integral_add (hm hf) (hm hg)
/-- Complex scalar-multiplication homogeneity of `TorusDistribution.ofFun`. -/
theorem ofFun_smul (c : ℂ) (f : UnitAddTorus (Fin d) → ℂ) : ofFun (c • f) = c • ofFun f := by
  ext k; simp only [ofFun_val, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp_rw [mul_left_comm _ c]; exact integral_const_mul c _

/-- Canonical embedding of a real-valued periodic function $f : \mathbb{T}^d \to \mathbb{R}$. -/
noncomputable def ofRealFun (f : UnitAddTorus (Fin d) → ℝ) : TorusDistribution d :=
  ofFun fun x ↦ (f x : ℂ)
@[simp, grind =] theorem ofRealFun_val (f : UnitAddTorus (Fin d) → ℝ) (k : Fin d → ℤ) :
    (ofRealFun f).val k = mFourierCoeff (fun x ↦ (f x : ℂ)) k := rfl

/-- Single Fourier mode $e^{2\pi i k_0 \cdot x} \in \mathcal{S}'(\mathbb{T}^d)$. -/
noncomputable def singleMode (k₀ : Fin d → ℤ) : TorusDistribution d := by
  classical exact ⟨fun k ↦ if k = k₀ then 1 else 0,
    isTemperateFourierSeq_of_bounded zero_le_one fun k ↦ by by_cases hk : k = k₀ <;> simp [hk]⟩
@[simp, grind =] theorem singleMode_val (k₀ k : Fin d → ℤ) :
    (singleMode k₀).val k = if k = k₀ then 1 else 0 := by classical rfl
/-- Every single Fourier mode is nonzero in $\mathcal{S}'(\mathbb{T}^d)$. -/
theorem singleMode_ne_zero (k₀ : Fin d → ℤ) : singleMode k₀ ≠ (0 : TorusDistribution d) :=
  fun h ↦ by have hv := congr_arg (fun w : TorusDistribution d ↦ w.val k₀) h; simp at hv

/-- Real constant periodic distribution $x \mapsto c$ on $\mathbb{T}^d$. -/
noncomputable def ofRealConst (c : ℝ) : TorusDistribution d := (c : ℂ) • singleMode 0
@[simp, grind =] theorem ofRealConst_val (c : ℝ) (k : Fin d → ℤ) :
    (ofRealConst c).val k = if k = 0 then (c : ℂ) else 0 := by simp [ofRealConst]
@[simp] theorem ofRealConst_zero : ofRealConst (d := d) 0 = 0 := by simp [ofRealConst]
/-- `ofRealConst c` agrees with `ofRealFun (fun _ ↦ c)`. -/
theorem ofRealConst_eq_ofRealFun (c : ℝ) : ofRealConst (d := d) c = ofRealFun (fun _ ↦ c) := by
  ext k; rw [ofRealConst_val, ofRealFun_val, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have h := integral_mFourier_neg_mul k 0
  simp only [mFourier_zero, one_apply, mul_one] at h
  simp only [smul_eq_mul, integral_mul_const, h]; split_ifs <;> simp

/-- Periodic Dirac mass $\delta_{x_0} \in \mathcal{S}'(\mathbb{T}^d)$ at $x_0 \in \mathbb{T}^d$. -/
noncomputable def dirac (x₀ : UnitAddTorus (Fin d)) : TorusDistribution d :=
  ⟨fun k ↦ mFourier (-k) x₀,
    isTemperateFourierSeq_of_bounded zero_le_one fun k ↦ by rw [norm_mFourier_apply]⟩
@[simp, grind =] theorem dirac_val (x₀ : UnitAddTorus (Fin d)) (k : Fin d → ℤ) :
    (dirac x₀).val k = mFourier (-k) x₀ := rfl
/-- Every Fourier coefficient of the origin Dirac mass $\delta_0$ equals $1$. -/
theorem dirac_zero_val (k : Fin d → ℤ) : (dirac (0 : UnitAddTorus (Fin d))).val k = 1 := by
  simp [dirac, mFourier]
/-- Every periodic Dirac mass $\delta_{x_0}$ is nonzero in $\mathcal{S}'(\mathbb{T}^d)$. -/
theorem dirac_ne_zero (x₀ : UnitAddTorus (Fin d)) : dirac x₀ ≠ (0 : TorusDistribution d) :=
  fun h ↦ by
    have hv := congr_arg (fun w : TorusDistribution d ↦ w.val 0) h
    simp [dirac, mFourier_zero] at hv

end TorusDistribution

/-- Smooth periodic distribution $u \in C^\infty(\mathbb{T}^d)$ via rapid Fourier decay. -/
def IsSmoothTorusDist (u : TorusDistribution d) : Prop :=
  ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin d → ℤ, (1 + ‖torusFreqVec k‖) ^ M * ‖u.val k‖ ≤ C
@[simp, grind =] theorem isSmoothTorusDist_iff (u : TorusDistribution d) :
    IsSmoothTorusDist u ↔
      ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin d → ℤ, (1 + ‖torusFreqVec k‖) ^ M * ‖u.val k‖ ≤ C :=
  Iff.rfl

/-- Every periodic distribution with bounded Fourier support belongs to $C^\infty(\mathbb{T}^d)$. -/
theorem isSmoothTorusDist_of_bounded_freq {u : TorusDistribution d} (R : ℝ) (hR : 0 ≤ R)
    (hu : ∀ k : Fin d → ℤ, R < ‖torusFreqVec k‖ → u.val k = 0) : IsSmoothTorusDist u := fun M ↦ by
  obtain ⟨M₀, C₀, hC₀, hb₀⟩ := u.property
  refine ⟨C₀ * (1 + R) ^ (M + M₀), by positivity, fun k ↦ ?_⟩
  by_cases hk : R < ‖torusFreqVec k‖
  · rw [hu k hk, norm_zero, mul_zero]; positivity
  · push Not at hk
    calc (1 + ‖torusFreqVec k‖) ^ M * ‖u.val k‖
        ≤ (1 + ‖torusFreqVec k‖) ^ M * (C₀ * (1 + ‖torusFreqVec k‖) ^ M₀) :=
          mul_le_mul_of_nonneg_left (hb₀ k) (by positivity)
      _ = C₀ * (1 + ‖torusFreqVec k‖) ^ (M + M₀) := by rw [pow_add]; ring
      _ ≤ C₀ * (1 + R) ^ (M + M₀) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hC₀
/-- Every single Fourier mode is smooth in $\mathcal{S}'(\mathbb{T}^d)$. -/
theorem isSmoothTorusDist_singleMode (k₀ : Fin d → ℤ) :
    IsSmoothTorusDist (TorusDistribution.singleMode k₀) :=
  isSmoothTorusDist_of_bounded_freq ‖torusFreqVec k₀‖ (norm_nonneg _) fun k hk ↦ by
    simp [show k ≠ k₀ from fun h ↦ by subst h; exact lt_irrefl _ hk]
/-- Every real constant distribution is smooth in $\mathcal{S}'(\mathbb{T}^d)$. -/
theorem isSmoothTorusDist_ofRealConst (c : ℝ) :
    IsSmoothTorusDist (TorusDistribution.ofRealConst (d := d) c) :=
  isSmoothTorusDist_of_bounded_freq 0 le_rfl fun k hk ↦ by
    simp [show k ≠ 0 from fun h ↦ by subst h; simp at hk]

/-- Conjugate-symmetry predicate characterizing real-valued periodic distributions. -/
def IsRealTorusDistribution (u : TorusDistribution d) : Prop :=
  ∀ k : Fin d → ℤ, star (u.val k) = u.val (-k)
@[simp, grind =] theorem isRealTorusDistribution_iff (u : TorusDistribution d) :
    IsRealTorusDistribution u ↔ ∀ k : Fin d → ℤ, star (u.val k) = u.val (-k) := Iff.rfl
/-- Every real constant distribution satisfies `IsRealTorusDistribution`. -/
theorem isRealTorusDistribution_ofRealConst (c : ℝ) :
    IsRealTorusDistribution (TorusDistribution.ofRealConst (d := d) c) := fun k ↦ by
  by_cases hk : k = 0 <;> simp [hk]
/-- Every periodic Dirac mass satisfies `IsRealTorusDistribution`. -/
theorem isRealTorusDistribution_dirac (x₀ : UnitAddTorus (Fin d)) :
    IsRealTorusDistribution (TorusDistribution.dirac x₀) := fun k ↦ by
  simp only [TorusDistribution.dirac_val, neg_neg, mFourier_neg, Complex.star_def,
    starRingEnd_self_apply]

/-- Non-triviality of `UnitAddTorus (Fin d)` for $d \ge 1$. -/
theorem nontrivial_unitAddTorus_of_pos (hd : 1 ≤ d) : Nontrivial (UnitAddTorus (Fin d)) := by
  refine (nontrivial_iff_exists_ne (0 : UnitAddTorus (Fin d))).mpr ?_
  by_contra! hall
  have h1 := integral_mFourier_neg_mul (fun _ : Fin d ↦ (1 : ℤ)) 0
  have hne : (fun _ : Fin d ↦ (1 : ℤ)) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h ⟨0, by omega⟩)
  simp only [hne, ↓reduceIte] at h1
  rw [show (fun x : UnitAddTorus (Fin d) ↦ mFourier (-(fun _ ↦ (1 : ℤ))) x * mFourier 0 x) =
      fun _ ↦ 1 from funext fun x ↦ by rw [hall x]; simp [mFourier],
    MeasureTheory.integral_const] at h1; simp at h1

end TorusDistributions

/-! ### Smooth dyadic Littlewood–Paley partition and blocks -/

section LittlewoodPaley

/-- Smooth dyadic Littlewood–Paley partition of unity $(\chi, \varrho)$ on $\mathbb{R}^d$. -/
def IsDyadicLPPartition (d : ℕ) (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ϱ ∧
    tsupport χ ⊆ {ξ : EuclideanSpace ℝ (Fin d) | ‖ξ‖ ≤ 4 / 3} ∧
    tsupport ϱ ⊆ {ξ : EuclideanSpace ℝ (Fin d) | 3 / 4 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 8 / 3} ∧
    ∀ ξ : EuclideanSpace ℝ (Fin d),
      HasSum (fun j : ℕ ↦ ϱ (((2 : ℝ) ^ (-(j : ℤ))) • ξ)) (1 - χ ξ)
@[simp, grind =] theorem isDyadicLPPartition_iff (d : ℕ) (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsDyadicLPPartition d χ ϱ ↔
      ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ϱ ∧
        tsupport χ ⊆ {ξ : EuclideanSpace ℝ (Fin d) | ‖ξ‖ ≤ 4 / 3} ∧
        tsupport ϱ ⊆ {ξ : EuclideanSpace ℝ (Fin d) | 3 / 4 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 8 / 3} ∧
        ∀ ξ : EuclideanSpace ℝ (Fin d),
          HasSum (fun j : ℕ ↦ ϱ (((2 : ℝ) ^ (-(j : ℤ))) • ξ)) (1 - χ ξ) := Iff.rfl

/-- Canonical radial low-frequency cutoff $\chi$ on $\mathbb{R}^d$. -/
noncomputable def canonicalLPChi (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.smoothTransition ((25 / 16 - ‖ξ‖ ^ 2) / (25 / 16 - 16 / 25))
/-- Canonical radial dyadic annulus cutoff $\varrho(\xi) = \chi(\xi / 2) - \chi(\xi)$. -/
noncomputable def canonicalLPRho (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  canonicalLPChi d ((1 / 2 : ℝ) • ξ) - canonicalLPChi d ξ
/-- On the ball $\|\xi\| \le 4/5$, the canonical cutoff $\chi(\xi)$ equals $1$. -/
theorem canonicalLPChi_eq_one_of_norm_le {d : ℕ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ‖ξ‖ ≤ 4 / 5) : canonicalLPChi d ξ = 1 :=
  Real.smoothTransition.one_of_one_le <| (le_div_iff₀ (by norm_num)).mpr <| by
    nlinarith [norm_nonneg ξ]
/-- Outside the ball $\|\xi\| < 5/4$, the canonical cutoff $\chi(\xi)$ vanishes. -/
theorem canonicalLPChi_eq_zero_of_le_norm {d : ℕ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : 5 / 4 ≤ ‖ξ‖) : canonicalLPChi d ξ = 0 :=
  Real.smoothTransition.zero_of_nonpos <|
    div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg ξ]) (by norm_num)
/-- On the ball $\|\xi\| \le 4/5$, the canonical annulus symbol $\varrho(\xi)$ vanishes. -/
theorem canonicalLPRho_eq_zero_of_norm_le {d : ℕ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ‖ξ‖ ≤ 4 / 5) : canonicalLPRho d ξ = 0 := by
  have hh : ‖(1 / 2 : ℝ) • ξ‖ ≤ 4 / 5 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [norm_nonneg ξ]
  rw [canonicalLPRho, canonicalLPChi_eq_one_of_norm_le hh,
    canonicalLPChi_eq_one_of_norm_le hξ, sub_self]
/-- For $\|\xi\| \ge 5/2$, the canonical annulus symbol $\varrho(\xi)$ vanishes. -/
theorem canonicalLPRho_eq_zero_of_le_norm {d : ℕ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : 5 / 2 ≤ ‖ξ‖) : canonicalLPRho d ξ = 0 := by
  have hh : 5 / 4 ≤ ‖(1 / 2 : ℝ) • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
  rw [canonicalLPRho, canonicalLPChi_eq_zero_of_le_norm hh,
    canonicalLPChi_eq_zero_of_le_norm (by linarith : (5 / 4 : ℝ) ≤ ‖ξ‖), sub_self]
/-- The canonical dyadic annulus symbol $\varrho(\xi)$ is everywhere nonnegative. -/
theorem canonicalLPRho_nonneg (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) : 0 ≤ canonicalLPRho d ξ := by
  dsimp only [canonicalLPRho, canonicalLPChi]
  refine sub_nonneg.mpr
    (Real.smoothTransition.monotone (div_le_div_of_nonneg_right ?_ (by norm_num)))
  have hh : ‖(1 / 2 : ℝ) • ξ‖ ≤ ‖ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [norm_nonneg ξ]
  nlinarith [norm_nonneg ((1 / 2 : ℝ) • ξ), norm_nonneg ξ]
private lemma hasSum_canonicalLPRho (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    HasSum (fun j : ℕ ↦ canonicalLPRho d (((2 : ℝ) ^ (-(j : ℤ))) • ξ))
      (1 - canonicalLPChi d ξ) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * ‖ξ‖)
  have hle : ∀ j : ℕ, N₀ ≤ j → ‖((2 : ℝ) ^ (-(j : ℤ))) • ξ‖ ≤ 4 / 5 := fun j hj ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg, zpow_natCast,
      inv_mul_le_iff₀ (by positivity)]
    have hp : (2 : ℝ) * ‖ξ‖ ≤ (2 : ℝ) ^ j :=
      hN₀.le.trans ((Nat.cast_le.mpr hj).trans (by exact_mod_cast Nat.lt_two_pow_self.le))
    linarith [norm_nonneg ξ]
  have hstep : ∀ j : ℕ, canonicalLPRho d (((2 : ℝ) ^ (-(j : ℤ))) • ξ) =
      canonicalLPChi d (((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) • ξ) -
        canonicalLPChi d (((2 : ℝ) ^ (-(j : ℤ))) • ξ) := fun j ↦ by
    simp only [canonicalLPRho, smul_smul]; congr 2
    rw [show (-((j + 1 : ℕ) : ℤ)) = -1 + -(j : ℤ) by omega, zpow_add₀ (by norm_num)]; norm_num
  have hsum : (∑ j ∈ Finset.range N₀, canonicalLPRho d (((2 : ℝ) ^ (-(j : ℤ))) • ξ)) =
      1 - canonicalLPChi d ξ := by
    rw [Finset.sum_congr rfl fun j _ ↦ hstep j,
      Finset.sum_range_sub (fun j : ℕ ↦ canonicalLPChi d (((2 : ℝ) ^ (-(j : ℤ))) • ξ)) N₀,
      canonicalLPChi_eq_one_of_norm_le (hle N₀ le_rfl)]; simp
  exact hsum ▸ hasSum_sum_of_ne_finset_zero fun j hj ↦
    canonicalLPRho_eq_zero_of_norm_le (hle j (not_lt.mp (Finset.mem_range.not.mp hj)))

/-- `(canonicalLPChi d, canonicalLPRho d)` is a smooth dyadic Littlewood–Paley partition. -/
theorem isDyadicLPPartition_canonical (d : ℕ) :
    IsDyadicLPPartition d (canonicalLPChi d) (canonicalLPRho d) := by
  have hchi : ContDiff ℝ ∞ (canonicalLPChi d) :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const (25 / 16 - 16 / 25))
  refine ⟨hchi,
    (hchi.comp ((ContinuousLinearMap.lsmul ℝ ℝ (1 / 2 : ℝ)).contDiff (n := ∞))).sub hchi,
    closure_minimal (fun ξ hξ ↦ by
      simp only [Set.mem_ofPred_eq]; by_contra h
      exact hξ (canonicalLPChi_eq_zero_of_le_norm (by linarith)))
      (isClosed_le continuous_norm continuous_const),
    closure_minimal (fun ξ hξ ↦ by
      simp only [Set.mem_ofPred_eq]
      exact ⟨by by_contra h; exact hξ (canonicalLPRho_eq_zero_of_norm_le (by linarith)),
        by by_contra h; exact hξ (canonicalLPRho_eq_zero_of_le_norm (by linarith))⟩)
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)),
    hasSum_canonicalLPRho d⟩

variable {d : ℕ} (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Dyadic Littlewood–Paley symbol $\phi_j(\xi)$. -/
noncomputable def lpSymbol (j : ℤ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if j < -1 then 0 else if j = -1 then χ ξ else ϱ (((2 : ℝ) ^ (-j)) • ξ)
/-- The dyadic symbol $\phi_j$ vanishes identically for $j < -1$. -/
theorem lpSymbol_of_lt_neg_one {j : ℤ} (hj : j < -1) (ξ : EuclideanSpace ℝ (Fin d)) :
    lpSymbol χ ϱ j ξ = 0 := by simp [lpSymbol, hj]
@[simp, grind =] theorem lpSymbol_neg_one (ξ : EuclideanSpace ℝ (Fin d)) :
    lpSymbol χ ϱ (-1) ξ = χ ξ := by simp [lpSymbol]
/-- For $j \ge 0$, the dyadic symbol equals $\varrho(2^{-j}\xi)$. -/
theorem lpSymbol_of_nonneg {j : ℤ} (hj : 0 ≤ j) (ξ : EuclideanSpace ℝ (Fin d)) :
    lpSymbol χ ϱ j ξ = ϱ (((2 : ℝ) ^ (-j)) • ξ) := by
  simp [lpSymbol, show ¬ j < -1 by omega, show j ≠ -1 by omega]
/-- Partition-of-unity sum $\sum_{n=0}^\infty \phi_{n-1}(\xi) = 1$. -/
theorem hasSum_lpSymbol_shifted {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (ξ : EuclideanSpace ℝ (Fin d)) :
    HasSum (fun n : ℕ ↦ lpSymbol χ ϱ ((n : ℤ) - 1) ξ) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_sub, lpSymbol_neg_one, Nat.cast_add,
    Nat.cast_one, add_sub_cancel_right]
  exact (hLP.2.2.2.2 ξ).congr_fun fun j ↦ (lpSymbol_of_nonneg χ ϱ (Nat.cast_nonneg j) ξ).symm

/-- Finite lattice cube $\{k \in \mathbb{Z}^d : |k_m| \le 3 \cdot 2^{\max(j, 0)}\}$. -/
def torusFreqCube (d : ℕ) (j : ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ : Fin d ↦
    Finset.Icc (-(3 * (2 : ℤ) ^ j.toNat)) (3 * (2 : ℤ) ^ j.toNat))
/-- Cardinality upper bound $\#(\mathrm{torusFreqCube}\ d\ j) \le (7 \cdot 2^{\max(j,0)})^d$. -/
theorem card_torusFreqCube_le (d : ℕ) (j : ℤ) :
    ((torusFreqCube d j).card : ℝ) ≤ (7 : ℝ) ^ d * ((2 : ℝ) ^ j.toNat) ^ d := by
  dsimp only [torusFreqCube]
  simp only [Fintype.card_piFinset, Int.card_Icc, sub_neg_eq_add, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.cast_pow, ← mul_pow]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d
  have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ j.toNat := one_le_pow₀ (by norm_num)
  exact_mod_cast (show ((3 * (2 : ℤ) ^ j.toNat + 1 + 3 * (2 : ℤ) ^ j.toNat).toNat : ℤ) ≤
    7 * (2 : ℤ) ^ j.toNat by omega)
/-- Outside `torusFreqCube d j`, the dyadic symbol $\phi_j(k)$ vanishes. -/
theorem lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube
    {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} (hLP : IsDyadicLPPartition d χ ϱ) (j : ℤ)
    {k : Fin d → ℤ} (hk : k ∉ torusFreqCube d j) : lpSymbol χ ϱ j (torusFreqVec k) = 0 := by
  simp only [torusFreqCube, Fintype.mem_piFinset, Finset.mem_Icc, not_forall, not_and_or,
    not_le] at hk
  rcases hk with ⟨m, hm⟩
  have habs_int : 3 * (2 : ℤ) ^ j.toNat < |k m| :=
    hm.elim (fun h ↦ (lt_neg.mp h).trans_le (neg_le_abs _)) fun h ↦ h.trans_le (le_abs_self _)
  have hcoord := abs_le_norm_torusFreqVec k m
  rcases lt_trichotomy j (-1) with hjlt | rfl | hjgt
  · exact lpSymbol_of_lt_neg_one χ ϱ hjlt _
  · rw [lpSymbol_neg_one]; by_contra hne
    have hmem := hLP.2.2.1 (subset_tsupport χ hne)
    simp only [Set.mem_ofPred_eq] at hmem
    linarith [show (3 : ℝ) < |(k m : ℝ)| by exact_mod_cast habs_int]
  · have hj0 : 0 ≤ j := by omega
    rw [lpSymbol_of_nonneg χ ϱ hj0]; by_contra hne
    have hmem := (hLP.2.2.2.1 (subset_tsupport ϱ hne)).2
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← Int.toNat_of_nonneg hj0, zpow_neg,
      zpow_natCast, inv_mul_le_iff₀ (by positivity)] at hmem
    linarith [show (3 : ℝ) * (2 : ℝ) ^ j.toNat < |(k m : ℝ)| by exact_mod_cast habs_int,
      pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j.toNat]

/-- Finite-sum dyadic Littlewood–Paley block $\Delta_j u : \mathbb{T}^d \to \mathbb{C}$. -/
noncomputable def torusLPBlock (j : ℤ) (u : TorusDistribution d) (x : UnitAddTorus (Fin d)) : ℂ :=
  ∑ k ∈ torusFreqCube d j, (lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * u.val k * mFourier k x
theorem torusLPBlock_def (j : ℤ) (u : TorusDistribution d) (x : UnitAddTorus (Fin d)) :
    torusLPBlock χ ϱ j u x =
      ∑ k ∈ torusFreqCube d j, (lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * u.val k * mFourier k x := rfl
@[simp, grind =] theorem torusLPBlock_zero (j : ℤ) :
    torusLPBlock χ ϱ j (0 : TorusDistribution d) = 0 := by ext x; simp [torusLPBlock]
/-- Additivity of the dyadic block $\Delta_j(u + v) = \Delta_j u + \Delta_j v$. -/
theorem torusLPBlock_add (j : ℤ) (u v : TorusDistribution d) :
    torusLPBlock χ ϱ j (u + v) = torusLPBlock χ ϱ j u + torusLPBlock χ ϱ j v := by
  ext x; simp only [torusLPBlock, Submodule.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring
/-- Negation equivariance of the dyadic block $\Delta_j(-u) = -\Delta_j u$. -/
theorem torusLPBlock_neg (j : ℤ) (u : TorusDistribution d) :
    torusLPBlock χ ϱ j (-u) = -torusLPBlock χ ϱ j u := by
  ext x; simp only [torusLPBlock, Submodule.coe_neg, Pi.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring
/-- Subtraction equivariance of the dyadic block $\Delta_j(u - v) = \Delta_j u - \Delta_j v$. -/
theorem torusLPBlock_sub (j : ℤ) (u v : TorusDistribution d) :
    torusLPBlock χ ϱ j (u - v) = torusLPBlock χ ϱ j u - torusLPBlock χ ϱ j v := by
  rw [sub_eq_add_neg, torusLPBlock_add, torusLPBlock_neg, sub_eq_add_neg]
/-- Complex linearity of the dyadic block $\Delta_j(c u) = c \Delta_j u$. -/
theorem torusLPBlock_smul (j : ℤ) (c : ℂ) (u : TorusDistribution d) :
    torusLPBlock χ ϱ j (c • u) = c • torusLPBlock χ ϱ j u := by
  ext x; simp only [torusLPBlock, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
/-- Every Littlewood–Paley block $\Delta_j u$ is continuous on $\mathbb{T}^d$. -/
theorem continuous_torusLPBlock (j : ℤ) (u : TorusDistribution d) :
    Continuous (torusLPBlock χ ϱ j u) :=
  continuous_finsetSum _ fun k _ ↦ continuous_const.mul (mFourier k).continuous

/-- Exact Fourier coefficients $\widehat{\Delta_j u}(k) = \phi_j(k)\widehat{u}(k)$. -/
theorem mFourierCoeff_torusLPBlock {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (j : ℤ) (u : TorusDistribution d) (k : Fin d → ℤ) :
    mFourierCoeff (torusLPBlock χ ϱ j u) k = (lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * u.val k := by
  classical
  let term : (Fin d → ℤ) → UnitAddTorus (Fin d) → ℂ := fun m x ↦
    ((lpSymbol χ ϱ j (torusFreqVec m) : ℂ) * u.val m) * (mFourier (-k) x * mFourier m x)
  have hint : ∀ m ∈ torusFreqCube d j, Integrable (term m) volume := fun m _ ↦
    (((mFourier (-k)).continuous.mul (mFourier m).continuous).const_mul _
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexp : (fun x : UnitAddTorus (Fin d) ↦ mFourier (-k) x • torusLPBlock χ ϱ j u x) =
      fun x ↦ ∑ m ∈ torusFreqCube d j, term m x := funext fun x ↦ by
    simp only [torusLPBlock, smul_eq_mul, Finset.mul_sum, term]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, hexp,
    MeasureTheory.integral_finsetSum (torusFreqCube d j) hint]
  simp_rw [term, MeasureTheory.integral_const_mul, integral_mFourier_neg_mul]
  by_cases hk : k ∈ torusFreqCube d j
  · rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [hm.symm]) (fun h ↦ absurd hk h)]; simp
  · rw [Finset.sum_eq_zero fun m hm ↦ by simp [show k ≠ m from fun h ↦ hk (h ▸ hm)]]
    simp [lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP j hk]

/-- Littlewood–Paley partial sum $S_N u = \sum_{n=0}^{N-1} \Delta_{n - 1} u$ on $\mathbb{T}^d$. -/
noncomputable def torusLPPartialSum (N : ℕ) (u : TorusDistribution d)
    (x : UnitAddTorus (Fin d)) : ℂ :=
  ∑ n ∈ Finset.range N, torusLPBlock χ ϱ ((n : ℤ) - 1) u x
/-- Every Littlewood–Paley partial sum $S_N u$ is continuous on $\mathbb{T}^d$. -/
theorem continuous_torusLPPartialSum (N : ℕ) (u : TorusDistribution d) :
    Continuous (torusLPPartialSum χ ϱ N u) :=
  continuous_finsetSum _ fun n _ ↦ continuous_torusLPBlock χ ϱ ((n : ℤ) - 1) u

end LittlewoodPaley

/-! ### Besov–Hölder $\mathcal{C}^\beta(\mathbb{T}^d)$ & little Besov $c^\beta$ -/

section TorusBesovSpaces

variable {d : ℕ} (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Uniform supremum norm $\|\Delta_j u\|_\infty = \sup_{x \in \mathbb{T}^d} \|\Delta_j u(x)\|$. -/
noncomputable def torusLPBlockSupNorm (j : ℤ) (u : TorusDistribution d) : ℝ :=
  sSup (Set.range fun x : UnitAddTorus (Fin d) ↦ ‖torusLPBlock χ ϱ j u x‖)
/-- Nonnegativity of the dyadic block supremum norm $\|\Delta_j u\|_\infty$. -/
theorem torusLPBlockSupNorm_nonneg (j : ℤ) (u : TorusDistribution d) :
    0 ≤ torusLPBlockSupNorm χ ϱ j u := Real.sSup_nonneg fun _ ⟨_, hx⟩ ↦ hx ▸ norm_nonneg _
/-- Pointwise bound $\|\Delta_j u(x)\| \le \|\Delta_j u\|_\infty$. -/
theorem norm_torusLPBlock_le_supNorm (j : ℤ) (u : TorusDistribution d) (x : UnitAddTorus (Fin d)) :
    ‖torusLPBlock χ ϱ j u x‖ ≤ torusLPBlockSupNorm χ ϱ j u :=
  le_csSup (isCompact_range (continuous_torusLPBlock χ ϱ j u).norm).bddAbove ⟨x, rfl⟩
theorem torusLPBlockSupNorm_le_iff (j : ℤ) (u : TorusDistribution d) {M : ℝ} :
    torusLPBlockSupNorm χ ϱ j u ≤ M ↔ ∀ x : UnitAddTorus (Fin d), ‖torusLPBlock χ ϱ j u x‖ ≤ M :=
  ⟨fun h x ↦ (norm_torusLPBlock_le_supNorm χ ϱ j u x).trans h,
    fun h ↦ csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact h x)⟩
@[simp] theorem torusLPBlockSupNorm_neg (j : ℤ) (u : TorusDistribution d) :
    torusLPBlockSupNorm χ ϱ j (-u) = torusLPBlockSupNorm χ ϱ j u := by
  simp only [torusLPBlockSupNorm, torusLPBlock_neg, Pi.neg_apply, norm_neg]
/-- Periodic Besov–Hölder space $\mathcal{C}^\beta(\mathbb{T}^d) = B_{\infty,\infty}^\beta$. -/
def MemTorusBesovHolder (β : ℝ) (u : TorusDistribution d) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℤ, -1 ≤ j → ∀ x : UnitAddTorus (Fin d),
    ‖torusLPBlock χ ϱ j u x‖ ≤ C * (2 : ℝ) ^ (-(j : ℝ) * β)
@[simp, grind =] theorem memTorusBesovHolder_iff (β : ℝ) (u : TorusDistribution d) :
    MemTorusBesovHolder χ ϱ β u ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℤ, -1 ≤ j → ∀ x : UnitAddTorus (Fin d),
        ‖torusLPBlock χ ϱ j u x‖ ≤ C * (2 : ℝ) ^ (-(j : ℝ) * β) := Iff.rfl
private lemma two_rpow_mul_two_rpow_neg_real (a : ℝ) : (2 : ℝ) ^ a * (2 : ℝ) ^ (-a) = 1 := by
  rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
private lemma two_rpow_neg_le_of_le {j : ℤ} (hj : -1 ≤ j) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    (2 : ℝ) ^ (-(j : ℝ) * β₂) ≤ (2 : ℝ) ^ (β₂ - β₁) * (2 : ℝ) ^ (-(j : ℝ) * β₁) := by
  rw [← Real.rpow_add two_pos]
  have hjr : (-1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
/-- Bridge between `MemTorusBesovHolder` and `MemDyadicBesov` from `Paraproduct`. -/
theorem memTorusBesovHolder_iff_memDyadicBesov (β : ℝ) (u : TorusDistribution d) :
    MemTorusBesovHolder χ ϱ β u ↔
      MemDyadicBesov β (fun j : ℕ ↦ torusLPBlockSupNorm χ ϱ (j : ℤ) u) := by
  constructor
  · rintro ⟨C, hC, hb⟩; refine ⟨C, hC, fun j ↦ ?_⟩
    rw [Real.norm_of_nonneg (torusLPBlockSupNorm_nonneg _ _ _ _)]
    exact (torusLPBlockSupNorm_le_iff _ _ _ _).mpr fun x ↦ by simpa using hb (j : ℤ) (by omega) x
  · rintro ⟨M, hM, hb⟩
    refine ⟨max M (torusLPBlockSupNorm χ ϱ (-1) u * (2 : ℝ) ^ (-β)),
      le_max_of_le_left hM, fun j hj x ↦ ?_⟩
    rcases eq_or_lt_of_le hj with rfl | hjgt
    · calc ‖torusLPBlock χ ϱ (-1) u x‖ ≤ torusLPBlockSupNorm χ ϱ (-1) u :=
            norm_torusLPBlock_le_supNorm _ _ _ _ x
        _ = (torusLPBlockSupNorm χ ϱ (-1) u * (2 : ℝ) ^ (-β)) * (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * β) :=
            by simp only [Int.cast_neg, Int.cast_one, neg_neg, one_mul, mul_assoc,
              ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · have hj0 : 0 ≤ j := by omega
      have hjn := hb j.toNat
      rw [Real.norm_of_nonneg (torusLPBlockSupNorm_nonneg _ _ _ _), Int.toNat_of_nonneg hj0,
        show ((j.toNat : ℕ) : ℝ) = (j : ℝ) by exact_mod_cast Int.toNat_of_nonneg hj0] at hjn
      exact (norm_torusLPBlock_le_supNorm _ _ _ _ x).trans
        (hjn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
/-- Periodic Besov–Hölder norm $\|u\|_{\mathcal{C}^\beta(\mathbb{T}^d)}$. -/
noncomputable def torusBesovNorm (β : ℝ) (u : TorusDistribution d) : ℝ :=
  sSup (Set.range fun n : ℕ ↦
    (2 : ℝ) ^ ((((n : ℤ) - 1 : ℤ) : ℝ) * β) * torusLPBlockSupNorm χ ϱ ((n : ℤ) - 1) u)
/-- Nonnegativity of the periodic Besov–Hölder norm $\|u\|_{\mathcal{C}^\beta}$. -/
theorem torusBesovNorm_nonneg (β : ℝ) (u : TorusDistribution d) : 0 ≤ torusBesovNorm χ ϱ β u :=
  Real.sSup_nonneg fun _ ⟨_, hn⟩ ↦
    hn ▸ mul_nonneg (by positivity) (torusLPBlockSupNorm_nonneg _ _ _ _)
private lemma weighted_supNorm_le {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {β C : ℝ}
    {u : TorusDistribution d}
    (hb : ∀ j : ℤ, -1 ≤ j → ∀ x : UnitAddTorus (Fin d),
      ‖torusLPBlock χ ϱ j u x‖ ≤ C * (2 : ℝ) ^ (-(j : ℝ) * β)) (n : ℕ) :
    (2 : ℝ) ^ ((((n : ℤ) - 1 : ℤ) : ℝ) * β) * torusLPBlockSupNorm χ ϱ ((n : ℤ) - 1) u ≤ C := by
  have hsup := (torusLPBlockSupNorm_le_iff χ ϱ ((n : ℤ) - 1) u).mpr (hb ((n : ℤ) - 1) (by omega))
  refine (mul_le_mul_of_nonneg_left hsup (by positivity)).trans_eq ?_
  rw [mul_left_comm, neg_mul, two_rpow_mul_two_rpow_neg_real, mul_one]
/-- Upper bound on `torusBesovNorm` from a uniform weighted dyadic block bound. -/
theorem torusBesovNorm_le_of_bound {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {β C : ℝ}
    {u : TorusDistribution d}
    (hb : ∀ j : ℤ, -1 ≤ j → ∀ x : UnitAddTorus (Fin d),
      ‖torusLPBlock χ ϱ j u x‖ ≤ C * (2 : ℝ) ^ (-(j : ℝ) * β)) :
    torusBesovNorm χ ϱ β u ≤ C :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨n, rfl⟩; exact weighted_supNorm_le hb n)
/-- Pointwise Littlewood–Paley block bound in terms of `torusBesovNorm`. -/
theorem MemTorusBesovHolder.norm_torusLPBlock_le {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    {β : ℝ} {u : TorusDistribution d} (hu : MemTorusBesovHolder χ ϱ β u) {j : ℤ} (hj : -1 ≤ j)
    (x : UnitAddTorus (Fin d)) :
    ‖torusLPBlock χ ϱ j u x‖ ≤ torusBesovNorm χ ϱ β u * (2 : ℝ) ^ (-(j : ℝ) * β) := by
  rcases hu with ⟨C, _, hb⟩
  have hbdd : BddAbove (Set.range fun n : ℕ ↦
      (2 : ℝ) ^ ((((n : ℤ) - 1 : ℤ) : ℝ) * β) * torusLPBlockSupNorm χ ϱ ((n : ℤ) - 1) u) :=
    ⟨C, by rintro _ ⟨n, rfl⟩; exact weighted_supNorm_le hb n⟩
  have hle : (2 : ℝ) ^ ((j : ℝ) * β) * torusLPBlockSupNorm χ ϱ j u ≤ torusBesovNorm χ ϱ β u :=
    le_csSup hbdd ⟨(j + 1).toNat, by dsimp only; rw [show (((j + 1).toNat : ℤ) - 1) = j by omega]⟩
  have h1 := (mul_le_mul_of_nonneg_left (norm_torusLPBlock_le_supNorm χ ϱ j u x)
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) * β))).trans hle
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right h1 (by positivity))
  rw [mul_right_comm, neg_mul, two_rpow_mul_two_rpow_neg_real, one_mul]
@[simp] theorem torusBesovNorm_zero (β : ℝ) : torusBesovNorm χ ϱ β (0 : TorusDistribution d) = 0 :=
  le_antisymm (torusBesovNorm_le_of_bound fun _ _ _ ↦ by simp) (torusBesovNorm_nonneg _ _ _ _)
@[simp] theorem torusBesovNorm_neg (β : ℝ) (u : TorusDistribution d) :
    torusBesovNorm χ ϱ β (-u) = torusBesovNorm χ ϱ β u := by
  simp only [torusBesovNorm, torusLPBlockSupNorm_neg]
/-- The zero distribution belongs to $\mathcal{C}^\beta(\mathbb{T}^d)$ for every $\beta$. -/
theorem MemTorusBesovHolder.zero (β : ℝ) : MemTorusBesovHolder χ ϱ β (0 : TorusDistribution d) :=
  ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩
/-- Addition closure of the Besov–Hölder space $\mathcal{C}^\beta(\mathbb{T}^d)$. -/
theorem MemTorusBesovHolder.add {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    {u v : TorusDistribution d} (hu : MemTorusBesovHolder χ ϱ β u)
    (hv : MemTorusBesovHolder χ ϱ β v) : MemTorusBesovHolder χ ϱ β (u + v) := by
  rcases hu with ⟨C₁, hC₁, hb₁⟩; rcases hv with ⟨C₂, hC₂, hb₂⟩
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun j hj x ↦ ?_⟩
  rw [torusLPBlock_add, Pi.add_apply]
  exact (norm_add_le _ _).trans ((add_le_add (hb₁ j hj x) (hb₂ j hj x)).trans_eq (by ring))
/-- Negation closure of the Besov–Hölder space $\mathcal{C}^\beta(\mathbb{T}^d)$. -/
theorem MemTorusBesovHolder.neg {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    {u : TorusDistribution d} (hu : MemTorusBesovHolder χ ϱ β u) :
    MemTorusBesovHolder χ ϱ β (-u) :=
  let ⟨C, hC, hb⟩ := hu; ⟨C, hC, fun j hj x ↦ by simpa [torusLPBlock_neg] using hb j hj x⟩
/-- Subtraction closure of the Besov–Hölder space $\mathcal{C}^\beta(\mathbb{T}^d)$. -/
theorem MemTorusBesovHolder.sub {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    {u v : TorusDistribution d} (hu : MemTorusBesovHolder χ ϱ β u)
    (hv : MemTorusBesovHolder χ ϱ β v) : MemTorusBesovHolder χ ϱ β (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg
/-- Complex scalar-multiplication closure of $\mathcal{C}^\beta(\mathbb{T}^d)$. -/
theorem MemTorusBesovHolder.smul {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    {u : TorusDistribution d} (c : ℂ) (hu : MemTorusBesovHolder χ ϱ β u) :
    MemTorusBesovHolder χ ϱ β (c • u) :=
  let ⟨C, hC, hb⟩ := hu
  ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun j hj x ↦ by
    rw [torusLPBlock_smul, Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb j hj x) (norm_nonneg c)⟩
/-- Subadditivity of `torusBesovNorm` on $\mathcal{C}^\beta(\mathbb{T}^d)$. -/
theorem torusBesovNorm_add_le {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} (β : ℝ)
    {u v : TorusDistribution d} (hu : MemTorusBesovHolder χ ϱ β u)
    (hv : MemTorusBesovHolder χ ϱ β v) :
    torusBesovNorm χ ϱ β (u + v) ≤ torusBesovNorm χ ϱ β u + torusBesovNorm χ ϱ β v :=
  torusBesovNorm_le_of_bound fun j hj x ↦ by
    rw [torusLPBlock_add, Pi.add_apply]
    exact (norm_add_le _ _).trans
      ((add_le_add (hu.norm_torusLPBlock_le hj x) (hv.norm_torusLPBlock_le hj x)).trans_eq
        (by ring))
/-- Monotone embedding $\mathcal{C}^{\beta_2}(\mathbb{T}^d) \hookrightarrow
\mathcal{C}^{\beta_1}(\mathbb{T}^d)$ for $\beta_1 \le \beta_2$. -/
theorem MemTorusBesovHolder.mono {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂)
    {u : TorusDistribution d} (hu : MemTorusBesovHolder χ ϱ β₂ u) :
    MemTorusBesovHolder χ ϱ β₁ u :=
  let ⟨C, hC, hb⟩ := hu
  ⟨(2 : ℝ) ^ (β₂ - β₁) * C, by positivity, fun j hj x ↦ (hb j hj x).trans <| by
    rw [mul_comm ((2 : ℝ) ^ (β₂ - β₁)) C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (two_rpow_neg_le_of_le hj hβ) hC⟩
/-- Quantitative norm comparison $\|u\|_{\mathcal{C}^{\beta_1}} \le
2^{\beta_2 - \beta_1} \|u\|_{\mathcal{C}^{\beta_2}}$ for $\beta_1 \le \beta_2$. -/
theorem torusBesovNorm_le_of_le {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂)
    {u : TorusDistribution d} (hu : MemTorusBesovHolder χ ϱ β₂ u) :
    torusBesovNorm χ ϱ β₁ u ≤ (2 : ℝ) ^ (β₂ - β₁) * torusBesovNorm χ ϱ β₂ u :=
  torusBesovNorm_le_of_bound fun j hj x ↦ (hu.norm_torusLPBlock_le hj x).trans <| by
    rw [mul_comm ((2 : ℝ) ^ (β₂ - β₁)), mul_assoc]
    exact mul_le_mul_of_nonneg_left (two_rpow_neg_le_of_le hj hβ) (torusBesovNorm_nonneg _ _ _ _)
/-- Every smooth periodic distribution belongs to $\mathcal{C}^\beta(\mathbb{T}^d)$. -/
theorem IsSmoothTorusDist.memTorusBesovHolder {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (β : ℝ) {u : TorusDistribution d}
    (hu : IsSmoothTorusDist u) : MemTorusBesovHolder χ ϱ β u := by
  let b : ℕ := Nat.ceil (max 0 β)
  obtain ⟨Bρ, hBρ⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (8 / 3)
    ).of_isClosed_subset (isClosed_tsupport ϱ) fun ξ hξ ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using (hLP.2.2.2.1 hξ).2
    ).exists_bound_of_continuousOn hLP.2.1.continuous.continuousOn
  have hρ_le : ∀ ξ, |ϱ ξ| ≤ max 0 Bρ := fun ξ ↦ by
    by_cases h : ξ ∈ tsupport ϱ
    · exact (Real.norm_eq_abs _ ▸ hBρ ξ h).trans (le_max_right 0 Bρ)
    · rw [image_eq_zero_of_notMem_tsupport h, abs_zero]; exact le_max_left 0 Bρ
  obtain ⟨C, hC0, hCu⟩ := hu (d + b)
  let K : ℝ := (7 : ℝ) ^ d * max 0 Bρ * C * (2 : ℝ) ^ (d + b)
  refine (memTorusBesovHolder_iff_memDyadicBesov χ ϱ β u).mpr ⟨K, by positivity, fun j ↦ ?_⟩
  rw [Real.norm_of_nonneg (torusLPBlockSupNorm_nonneg _ _ _ _), torusLPBlockSupNorm_le_iff]; intro x
  have hblk : ‖torusLPBlock χ ϱ (j : ℤ) u x‖ ≤ K * ((2 : ℝ) ^ j)⁻¹ ^ b := by
    refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _
      (max 0 Bρ * (C * (2 : ℝ) ^ (d + b) * ((2 : ℝ) ^ j)⁻¹ ^ (d + b))) fun k _ ↦ ?_)).trans ?_
    · rw [norm_mul, norm_mul, norm_mFourier_apply, mul_one, Complex.norm_real,
        Real.norm_eq_abs, lpSymbol_of_nonneg χ ϱ (Nat.cast_nonneg j)]
      by_cases hne : ϱ (((2 : ℝ) ^ (-(j : ℤ))) • torusFreqVec k) = 0
      · rw [hne, abs_zero, zero_mul]; positivity
      · have hlow := (hLP.2.2.2.1 (subset_tsupport ϱ hne)).1
        rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg, zpow_natCast,
          le_inv_mul_iff₀ (by positivity)] at hlow
        have hu_bd : ((2 : ℝ) ^ j / 2) ^ (d + b) * ‖u.val k‖ ≤ C :=
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
            (by linarith [norm_nonneg (torusFreqVec k)]) (d + b)) (norm_nonneg _)).trans (hCu k)
        rw [div_pow, ← le_div_iff₀' (by positivity), div_div_eq_mul_div,
          div_eq_mul_inv, ← inv_pow] at hu_bd
        exact mul_le_mul (hρ_le _) hu_bd (norm_nonneg _) (le_max_left 0 Bρ)
    · rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (by simpa using card_torusFreqCube_le d (j : ℤ))
        (by positivity)).trans ?_
      have hc : ((2 : ℝ) ^ j) ^ d * ((2 : ℝ) ^ j)⁻¹ ^ (d + b) = ((2 : ℝ) ^ j)⁻¹ ^ b := by
        rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, one_mul]
      linarith [congr_arg (fun t ↦ K * t) hc]
  refine hblk.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
    ← Real.rpow_neg two_pos.le]
  have hb : β ≤ (b : ℝ) := (le_max_right 0 β).trans (Nat.le_ceil _)
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
/-- Every real constant distribution belongs to $\mathcal{C}^\beta(\mathbb{T}^d)$. -/
theorem memTorusBesovHolder_ofRealConst {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (β c : ℝ) :
    MemTorusBesovHolder χ ϱ β (TorusDistribution.ofRealConst (d := d) c) :=
  (isSmoothTorusDist_ofRealConst c).memTorusBesovHolder hLP β
/-- Besov–Hölder pseudodistance $d_{\mathcal{C}^\beta}(u, v) = \|u - v\|_{\mathcal{C}^\beta}$. -/
noncomputable def torusBesovDist (β : ℝ) (u v : TorusDistribution d) : ℝ :=
  torusBesovNorm χ ϱ β (u - v)
theorem torusBesovDist_def (β : ℝ) (u v : TorusDistribution d) :
    torusBesovDist χ ϱ β u v = torusBesovNorm χ ϱ β (u - v) := rfl
@[simp] theorem torusBesovDist_self (β : ℝ) (u : TorusDistribution d) :
    torusBesovDist χ ϱ β u u = 0 := by simp [torusBesovDist]
/-- Symmetry of the Besov–Hölder pseudodistance `torusBesovDist`. -/
theorem torusBesovDist_comm (β : ℝ) (u v : TorusDistribution d) :
    torusBesovDist χ ϱ β u v = torusBesovDist χ ϱ β v u := by
  rw [torusBesovDist, torusBesovDist, ← neg_sub, torusBesovNorm_neg]
/-- Triangle inequality for `torusBesovDist` on $\mathcal{C}^\beta(\mathbb{T}^d)$. -/
theorem torusBesovDist_triangle {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} (β : ℝ)
    {u v w : TorusDistribution d} (hu : MemTorusBesovHolder χ ϱ β u)
    (hv : MemTorusBesovHolder χ ϱ β v) (hw : MemTorusBesovHolder χ ϱ β w) :
    torusBesovDist χ ϱ β u w ≤ torusBesovDist χ ϱ β u v + torusBesovDist χ ϱ β v w := by
  rw [torusBesovDist, torusBesovDist, torusBesovDist, show u - w = (u - v) + (v - w) by abel]
  exact torusBesovNorm_add_le β (hu.sub hv) (hv.sub hw)
/-- Little Besov–Hölder space $u \in c^\beta(\mathbb{T}^d)$ with vanishing high-frequency tail. -/
def MemLittleTorusBesovHolder (β : ℝ) (u : TorusDistribution d) : Prop :=
  MemTorusBesovHolder χ ϱ β u ∧
    ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ x : UnitAddTorus (Fin d),
      (2 : ℝ) ^ ((j : ℝ) * β) * ‖torusLPBlock χ ϱ (j : ℤ) u x‖ ≤ ε
@[simp, grind =] theorem memLittleTorusBesovHolder_iff (β : ℝ) (u : TorusDistribution d) :
    MemLittleTorusBesovHolder χ ϱ β u ↔
      MemTorusBesovHolder χ ϱ β u ∧
        ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ x : UnitAddTorus (Fin d),
          (2 : ℝ) ^ ((j : ℝ) * β) * ‖torusLPBlock χ ϱ (j : ℤ) u x‖ ≤ ε := Iff.rfl
/-- Every element of the little Besov space $c^\beta(\mathbb{T}^d)$ belongs to
$\mathcal{C}^\beta(\mathbb{T}^d)$. -/
theorem MemLittleTorusBesovHolder.memTorusBesovHolder {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    {β : ℝ} {u : TorusDistribution d} (h : MemLittleTorusBesovHolder χ ϱ β u) :
    MemTorusBesovHolder χ ϱ β u := h.1
/-- Equivalent `Filter.Tendsto` characterization of `MemLittleTorusBesovHolder`. -/
theorem memLittleTorusBesovHolder_iff_tendsto (β : ℝ) (u : TorusDistribution d) :
    MemLittleTorusBesovHolder χ ϱ β u ↔
      MemTorusBesovHolder χ ϱ β u ∧
        Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ ((j : ℝ) * β) * torusLPBlockSupNorm χ ϱ (j : ℤ) u)
          atTop (𝓝 0) := by
  refine and_congr_right fun _ ↦ ⟨fun h ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_,
    fun h ε hε ↦ ?_⟩
  · obtain ⟨J, hJ⟩ := h (ε / 2) (half_pos hε); refine ⟨J, fun j hj ↦ ?_⟩
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (by positivity) (torusLPBlockSupNorm_nonneg _ _ _ _))]
    have hp : (0 : ℝ) < (2 : ℝ) ^ ((j : ℝ) * β) := by positivity
    have hsup := (torusLPBlockSupNorm_le_iff χ ϱ (j : ℤ) u).mpr fun x ↦
      (le_div_iff₀' hp).mpr (hJ j hj x)
    linarith [(mul_le_mul_of_nonneg_left hsup hp.le).trans_eq (mul_div_cancel₀ _ hp.ne')]
  · obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp h ε hε; refine ⟨J, fun j hj x ↦ ?_⟩
    have hlt := hJ j hj
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (by positivity) (torusLPBlockSupNorm_nonneg _ _ _ _))] at hlt
    exact (mul_le_mul_of_nonneg_left (norm_torusLPBlock_le_supNorm _ _ _ _ x)
      (by positivity)).trans hlt.le
/-- The zero distribution belongs to $c^\beta(\mathbb{T}^d)$ for every $\beta$. -/
theorem MemLittleTorusBesovHolder.zero (β : ℝ) :
    MemLittleTorusBesovHolder χ ϱ β (0 : TorusDistribution d) :=
  ⟨MemTorusBesovHolder.zero χ ϱ β, fun ε hε ↦ ⟨0, fun _ _ _ ↦ by simpa using hε.le⟩⟩
/-- Addition closure of the little Besov space $c^\beta(\mathbb{T}^d)$. -/
theorem MemLittleTorusBesovHolder.add {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    {u v : TorusDistribution d} (hu : MemLittleTorusBesovHolder χ ϱ β u)
    (hv : MemLittleTorusBesovHolder χ ϱ β v) : MemLittleTorusBesovHolder χ ϱ β (u + v) := by
  refine ⟨hu.1.add hv.1, fun ε hε ↦ ?_⟩
  obtain ⟨J₁, hJ₁⟩ := hu.2 (ε / 2) (half_pos hε); obtain ⟨J₂, hJ₂⟩ := hv.2 (ε / 2) (half_pos hε)
  refine ⟨max J₁ J₂, fun j hj x ↦ ?_⟩; rw [torusLPBlock_add, Pi.add_apply]
  have htri := mul_le_mul_of_nonneg_left (norm_add_le (torusLPBlock χ ϱ j u x)
    (torusLPBlock χ ϱ j v x)) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) * β))
  linarith [hJ₁ j ((le_max_left _ _).trans hj) x, hJ₂ j ((le_max_right _ _).trans hj) x]
/-- Complex scalar-multiplication closure of the little Besov space $c^\beta(\mathbb{T}^d)$. -/
theorem MemLittleTorusBesovHolder.smul {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    {u : TorusDistribution d} (c : ℂ) (hu : MemLittleTorusBesovHolder χ ϱ β u) :
    MemLittleTorusBesovHolder χ ϱ β (c • u) := by
  refine ⟨hu.1.smul c, fun ε hε ↦ ?_⟩
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨0, fun _ _ _ ↦ by simpa using hε.le⟩
  · have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc
    obtain ⟨J, hJ⟩ := hu.2 (ε / ‖c‖) (div_pos hε hcp); refine ⟨J, fun j hj x ↦ ?_⟩
    rw [torusLPBlock_smul, Pi.smul_apply, norm_smul, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (hJ j hj x) hcp.le).trans_eq (mul_div_cancel₀ ε hcp.ne')
/-- Strict regularity embedding: $\mathcal{C}^{\beta_2}(\mathbb{T}^d) \hookrightarrow
c^{\beta_1}(\mathbb{T}^d)$ whenever $\beta_1 < \beta_2$. -/
theorem MemTorusBesovHolder.memLittleTorusBesovHolder_of_lt {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    {β₁ β₂ : ℝ} (hβ : β₁ < β₂) {u : TorusDistribution d} (hu : MemTorusBesovHolder χ ϱ β₂ u) :
    MemLittleTorusBesovHolder χ ϱ β₁ u := by
  rw [memLittleTorusBesovHolder_iff_tendsto]
  have hr1 : (2 : ℝ) ^ (β₁ - β₂) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_lt_zero.mpr hβ)
  have ht0 : Tendsto (fun j : ℕ ↦ ((2 : ℝ) ^ (β₁ - β₂)) ^ j * torusBesovNorm χ ϱ β₂ u)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr1).mul_const
      (torusBesovNorm χ ϱ β₂ u)
  refine ⟨hu.mono hβ.le, squeeze_zero
    (fun _ ↦ mul_nonneg (by positivity) (torusLPBlockSupNorm_nonneg _ _ _ _)) (fun j ↦ ?_) ht0⟩
  have hsup := (torusLPBlockSupNorm_le_iff χ ϱ (j : ℤ) u).mpr (hu.norm_torusLPBlock_le (by omega))
  refine (mul_le_mul_of_nonneg_left hsup (by positivity)).trans_eq ?_
  rw [Int.cast_natCast, mul_left_comm, ← Real.rpow_add two_pos, ← Real.rpow_natCast,
    ← Real.rpow_mul two_pos.le, mul_comm]; congr 2; ring
/-- Every smooth periodic distribution belongs to $c^\beta(\mathbb{T}^d)$ for every $\beta$. -/
theorem IsSmoothTorusDist.memLittleTorusBesovHolder {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (β : ℝ) {u : TorusDistribution d}
    (hu : IsSmoothTorusDist u) : MemLittleTorusBesovHolder χ ϱ β u :=
  (hu.memTorusBesovHolder hLP (β + 1)).memLittleTorusBesovHolder_of_lt (lt_add_one β)
/-- Trajectory continuity $u \in C(s; \mathcal{C}^\beta(\mathbb{T}^d))$. -/
def IsContOnTorusBesov (β : ℝ) (s : Set ℝ) (u : ℝ → TorusDistribution d) : Prop :=
  (∀ t ∈ s, MemTorusBesovHolder χ ϱ β (u t)) ∧
    ∀ t₀ ∈ s, Tendsto (fun t : ℝ ↦ torusBesovNorm χ ϱ β (u t - u t₀)) (𝓝[s] t₀) (𝓝 0)
@[simp, grind =] theorem isContOnTorusBesov_iff (β : ℝ) (s : Set ℝ) (u : ℝ → TorusDistribution d) :
    IsContOnTorusBesov χ ϱ β s u ↔
      (∀ t ∈ s, MemTorusBesovHolder χ ϱ β (u t)) ∧
        ∀ t₀ ∈ s, Tendsto (fun t : ℝ ↦ torusBesovNorm χ ϱ β (u t - u t₀)) (𝓝[s] t₀) (𝓝 0) :=
  Iff.rfl
/-- Restricting the time domain preserves Besov trajectory continuity `IsContOnTorusBesov`. -/
theorem IsContOnTorusBesov.mono_set {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    {s₁ s₂ : Set ℝ} (hs : s₁ ⊆ s₂) {u : ℝ → TorusDistribution d}
    (h : IsContOnTorusBesov χ ϱ β s₂ u) : IsContOnTorusBesov χ ϱ β s₁ u :=
  ⟨fun _ ht ↦ h.1 _ (hs ht), fun t₀ ht₀ ↦ (h.2 t₀ (hs ht₀)).mono_left (nhdsWithin_mono t₀ hs)⟩
/-- Lowering the regularity exponent $\beta_1 \le \beta_2$ preserves `IsContOnTorusBesov`. -/
theorem IsContOnTorusBesov.mono_exponent {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {β₁ β₂ : ℝ}
    (hβ : β₁ ≤ β₂) {s : Set ℝ} {u : ℝ → TorusDistribution d}
    (h : IsContOnTorusBesov χ ϱ β₂ s u) : IsContOnTorusBesov χ ϱ β₁ s u :=
  ⟨fun _ ht ↦ (h.1 _ ht).mono hβ, fun t₀ ht₀ ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (h.2 t₀ ht₀).const_mul ((2 : ℝ) ^ (β₂ - β₁)))
      (Filter.Eventually.of_forall fun _ ↦ torusBesovNorm_nonneg _ _ _ _)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ ht ↦
        torusBesovNorm_le_of_le hβ ((h.1 _ ht).sub (h.1 _ ht₀)))⟩
/-- Pointwise Littlewood–Paley series representative $\sum_{j \ge -1} \Delta_j u(x)$. -/
noncomputable def torusContinuousRep (u : TorusDistribution d) (x : UnitAddTorus (Fin d)) : ℂ :=
  ∑' n : ℕ, torusLPBlock χ ϱ ((n : ℤ) - 1) u x
@[simp] theorem torusContinuousRep_zero :
    torusContinuousRep χ ϱ (0 : TorusDistribution d) = 0 := by ext x; simp [torusContinuousRep]
/-- Predicate asserting that $f : \mathbb{T}^d \to \mathbb{C}$ is a continuous representative of
$u \in \mathcal{S}'(\mathbb{T}^d)$. -/
def HasTorusContinuousRep (u : TorusDistribution d) (f : UnitAddTorus (Fin d) → ℂ) : Prop :=
  Continuous f ∧ u = TorusDistribution.ofFun f
@[simp, grind =] theorem hasTorusContinuousRep_iff (u : TorusDistribution d)
    (f : UnitAddTorus (Fin d) → ℂ) :
    HasTorusContinuousRep u f ↔ Continuous f ∧ u = TorusDistribution.ofFun f := Iff.rfl
/-- For $\beta > 0$ and $u \in \mathcal{C}^\beta(\mathbb{T}^d)$, `torusContinuousRep χ ϱ u` is a
continuous representative of $u$. -/
theorem MemTorusBesovHolder.hasTorusContinuousRep {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {β : ℝ} (hβ : 0 < β) {u : TorusDistribution d}
    (hu : MemTorusBesovHolder χ ϱ β u) :
    HasTorusContinuousRep u (torusContinuousRep χ ϱ u) := by
  have hsum : Summable (fun n : ℕ ↦ torusLPBlockSupNorm χ ϱ ((n : ℤ) - 1) u) := by
    have hr : (2 : ℝ) ^ (-β) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hβ)
    rw [← summable_nat_add_iff 1]
    refine ((summable_geometric_of_lt_one (by positivity) hr).mul_left
      (torusBesovNorm χ ϱ β u)).of_nonneg_of_le (fun _ ↦ torusLPBlockSupNorm_nonneg _ _ _ _)
      fun j ↦ ?_
    simpa [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ← Real.rpow_natCast,
      ← Real.rpow_mul two_pos.le, mul_comm] using
      (torusLPBlockSupNorm_le_iff χ ϱ (j : ℤ) u).mpr (hu.norm_torusLPBlock_le (by omega))
  refine ⟨continuous_tsum (fun n ↦ continuous_torusLPBlock χ ϱ ((n : ℤ) - 1) u) hsum
    fun n x ↦ norm_torusLPBlock_le_supNorm χ ϱ ((n : ℤ) - 1) u x, ?_⟩
  ext k; rw [TorusDistribution.ofFun_val, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  let F : ℕ → UnitAddTorus (Fin d) → ℂ := fun n x ↦
    mFourier (-k) x * torusLPBlock χ ϱ ((n : ℤ) - 1) u x
  simp_rw [show ∀ x, mFourier (-k) x • torusContinuousRep χ ϱ u x = ∑' n : ℕ, F n x from
    fun x ↦ by rw [smul_eq_mul, torusContinuousRep, ← tsum_mul_left]]
  have hint : ∀ n : ℕ, Integrable (F n) volume := fun n ↦
    ((mFourier (-k)).continuous.mul (continuous_torusLPBlock χ ϱ ((n : ℤ) - 1) u)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hns : Summable (fun n : ℕ ↦ ∫ x, ‖F n x‖) :=
    hsum.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦
      (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const _) (Filter.Eventually.of_forall fun x ↦ by
          dsimp only [F]; rw [norm_mul, norm_mFourier_apply, one_mul]
          exact norm_torusLPBlock_le_supNorm _ _ _ _ x)).trans_eq (by simp)
  rw [← integral_tsum_of_summable_integral_norm hint hns]
  simp_rw [show ∀ n : ℕ, ∫ x, F n x = (lpSymbol χ ϱ ((n : ℤ) - 1) (torusFreqVec k) : ℂ) * u.val k
    from fun n ↦ by simpa [F, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, smul_eq_mul]
      using mFourierCoeff_torusLPBlock hLP ((n : ℤ) - 1) u k]
  simpa using ((Complex.hasSum_ofReal.mpr (hasSum_lpSymbol_shifted hLP (torusFreqVec k))).mul_right
    (u.val k)).tsum_eq.symm

end TorusBesovSpaces

/-! ### Periodic Bony paraproduct, resonant product, and GIP commutator -/

section TorusBonyOperators

variable {d : ℕ} (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Fourier coefficient at mode $k \in \mathbb{Z}^d$ of $(\Delta_i u)(\Delta_j v)$. -/
noncomputable def torusBlockMulHat (i j : ℤ) (u v : TorusDistribution d) (k : Fin d → ℤ) : ℂ :=
  ∑ k₁ ∈ torusFreqCube d i,
    (lpSymbol χ ϱ i (torusFreqVec k₁) : ℂ) * u.val k₁ *
      (lpSymbol χ ϱ j (torusFreqVec (k - k₁)) : ℂ) * v.val (k - k₁)
theorem torusBlockMulHat_def (i j : ℤ) (u v : TorusDistribution d) (k : Fin d → ℤ) :
    torusBlockMulHat χ ϱ i j u v k = ∑ k₁ ∈ torusFreqCube d i,
      (lpSymbol χ ϱ i (torusFreqVec k₁) : ℂ) * u.val k₁ *
        (lpSymbol χ ϱ j (torusFreqVec (k - k₁)) : ℂ) * v.val (k - k₁) := rfl
@[simp, grind =] theorem torusBlockMulHat_zero_left (i j : ℤ) (v : TorusDistribution d) :
    torusBlockMulHat χ ϱ i j 0 v = 0 := by ext k; simp [torusBlockMulHat]
@[simp, grind =] theorem torusBlockMulHat_zero_right (i j : ℤ) (u : TorusDistribution d) :
    torusBlockMulHat χ ϱ i j u 0 = 0 := by ext k; simp [torusBlockMulHat]
private lemma torusBlockMulHat_eq_zero_of_exists_lt_abs {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (i j : ℤ) (u v : TorusDistribution d) {k : Fin d → ℤ}
    (hk : ∃ m : Fin d, 3 * (2 : ℤ) ^ i.toNat + 3 * (2 : ℤ) ^ j.toNat < |k m|) :
    torusBlockMulHat χ ϱ i j u v k = 0 := by
  rcases hk with ⟨m, habs⟩; refine Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_
  simp only [torusFreqCube, Fintype.mem_piFinset, Finset.mem_Icc] at hk₁
  have hsub : k - k₁ ∉ torusFreqCube d j := fun hmem ↦ by
    simp only [torusFreqCube, Fintype.mem_piFinset, Finset.mem_Icc] at hmem
    have htri : |k m| ≤ |k₁ m| + |(k - k₁) m| := by
      simpa [Pi.sub_apply] using abs_add_le (k₁ m) (k m - k₁ m)
    have h1 := abs_le.mpr (hk₁ m); have h2 := abs_le.mpr (hmem m); omega
  simp [lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP j hsub]
/-- Every block product Fourier sequence `torusBlockMulHat` has finite support and is temperate. -/
theorem isTemperateFourierSeq_torusBlockMulHat {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (i j : ℤ) (u v : TorusDistribution d) :
    IsTemperateFourierSeq (torusBlockMulHat χ ϱ i j u v) := by
  let R : ℤ := 3 * (2 : ℤ) ^ i.toNat + 3 * (2 : ℤ) ^ j.toNat
  let Q : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-R) R)
  refine isTemperateFourierSeq_of_bounded (C := ∑ m ∈ Q, ‖torusBlockMulHat χ ϱ i j u v m‖)
    (Finset.sum_nonneg fun m _ ↦ norm_nonneg _) fun k ↦ ?_
  by_cases hk : k ∈ Q
  · exact Finset.single_le_sum (fun m _ ↦ norm_nonneg _) hk
  · simp only [Q, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hk; rcases hk with ⟨m, hm⟩
    have habs : R < |k m| := (not_and_or.mp hm).elim
      (fun h ↦ (lt_neg.mp (not_le.mp h)).trans_le (neg_le_abs _))
      fun h ↦ (not_le.mp h).trans_le (le_abs_self _)
    rw [torusBlockMulHat_eq_zero_of_exists_lt_abs hLP i j u v ⟨m, habs⟩, norm_zero]
    exact Finset.sum_nonneg fun m _ ↦ norm_nonneg _
/-- Left-subtraction linearity of block-product Fourier coefficients `torusBlockMulHat`. -/
theorem torusBlockMulHat_sub_left (i j : ℤ) (u₁ u₂ v : TorusDistribution d) (k : Fin d → ℤ) :
    torusBlockMulHat χ ϱ i j (u₁ - u₂) v k =
      torusBlockMulHat χ ϱ i j u₁ v k - torusBlockMulHat χ ϱ i j u₂ v k := by
  simp only [torusBlockMulHat_def, Submodule.coe_sub, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Right-subtraction linearity of block-product Fourier coefficients `torusBlockMulHat`. -/
theorem torusBlockMulHat_sub_right (i j : ℤ) (u v₁ v₂ : TorusDistribution d) (k : Fin d → ℤ) :
    torusBlockMulHat χ ϱ i j u (v₁ - v₂) k =
      torusBlockMulHat χ ϱ i j u v₁ k - torusBlockMulHat χ ϱ i j u v₂ k := by
  simp only [torusBlockMulHat_def, Submodule.coe_sub, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- `torusBlockMulHat` is the exact Fourier coefficient of $(\Delta_i u)(\Delta_j v)$. -/
theorem torusBlockMulHat_eq_mFourierCoeff {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (i j : ℤ) (u v : TorusDistribution d) (k : Fin d → ℤ) :
    torusBlockMulHat χ ϱ i j u v k =
      mFourierCoeff (fun x ↦ torusLPBlock χ ϱ i u x * torusLPBlock χ ϱ j v x) k := by
  classical
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hadd : ∀ (k₁ k₂ : Fin d → ℤ) (x : UnitAddTorus (Fin d)),
      mFourier (k₁ + k₂) x = mFourier k₁ x * mFourier k₂ x := fun k₁ k₂ x ↦ by
    simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun m _ ↦ by rw [AddCircle.fourier_add]
  let term : (Fin d → ℤ) → (Fin d → ℤ) → UnitAddTorus (Fin d) → ℂ := fun k₁ k₂ x ↦
    ((lpSymbol χ ϱ i (torusFreqVec k₁) : ℂ) * u.val k₁ *
      (lpSymbol χ ϱ j (torusFreqVec k₂) : ℂ) * v.val k₂) * (mFourier (-k) x * mFourier (k₁ + k₂) x)
  have hint : ∀ k₁ k₂, Integrable (term k₁ k₂) volume := fun k₁ k₂ ↦
    (((mFourier (-k)).continuous.mul (mFourier (k₁ + k₂)).continuous).const_mul _
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexp : (fun x : UnitAddTorus (Fin d) ↦
      mFourier (-k) x • (torusLPBlock χ ϱ i u x * torusLPBlock χ ϱ j v x)) =
      fun x ↦ ∑ k₁ ∈ torusFreqCube d i, ∑ k₂ ∈ torusFreqCube d j, term k₁ k₂ x := funext fun x ↦ by
    rw [torusLPBlock_def, torusLPBlock_def, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k₂ _ ↦ by dsimp only [term]; rw [hadd]; ring
  rw [hexp, integral_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hint k₁ k₂]
  simp_rw [integral_finsetSum _ fun k₂ _ ↦ hint _ k₂, term, integral_const_mul,
    integral_mFourier_neg_mul]
  rw [torusBlockMulHat_def]; refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  by_cases hsub : k - k₁ ∈ torusFreqCube d j
  · rw [Finset.sum_eq_single (k - k₁) (fun k₂ _ hne ↦ by
      simp [show k ≠ k₁ + k₂ from fun h ↦ hne (by rw [h, add_sub_cancel_left])])
      (fun hn ↦ absurd hsub hn)]; simp [add_sub_cancel]
  · rw [Finset.sum_eq_zero fun k₂ hk₂ ↦ by
      simp [show k ≠ k₁ + k₂ from fun h ↦ hsub (by rw [h, add_sub_cancel_left]; exact hk₂)]]
    simp [lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP j hsub]
/-- Uniform Besov bound on block-product Fourier coefficients. -/
theorem norm_torusBlockMulHat_le {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {α β : ℝ} {u v : TorusDistribution d}
    (hu : MemTorusBesovHolder χ ϱ α u) (hv : MemTorusBesovHolder χ ϱ β v)
    {i j : ℤ} (hi : -1 ≤ i) (hj : -1 ≤ j) (k : Fin d → ℤ) :
    ‖torusBlockMulHat χ ϱ i j u v k‖ ≤
      torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v *
        (2 : ℝ) ^ (-(i : ℝ) * α + -(j : ℝ) * β) := by
  rw [torusBlockMulHat_eq_mFourierCoeff hLP, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  set B := torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v * (2 : ℝ) ^ (-(i : ℝ) * α + -(j : ℝ) * β)
  refine (norm_integral_le_integral_norm _).trans <|
    (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrable_const B) (Filter.Eventually.of_forall fun x ↦ ?_)).trans_eq
      (by rw [MeasureTheory.integral_const]; simp)
  dsimp only; rw [smul_eq_mul, norm_mul, norm_mFourier_apply, one_mul, norm_mul]
  refine (mul_le_mul (hu.norm_torusLPBlock_le hi x) (hv.norm_torusLPBlock_le hj x) (norm_nonneg _)
    (mul_nonneg (torusBesovNorm_nonneg _ _ _ _) (by positivity))).trans_eq ?_
  dsimp only [B]; rw [Real.rpow_add two_pos]; ring
/-- Periodic distribution representing the block product $(\Delta_i u)(\Delta_j v)$. -/
noncomputable def torusBlockMulDist (i j : ℤ) (u v : TorusDistribution d) : TorusDistribution d :=
  torusDistOfFourierSeq (torusBlockMulHat χ ϱ i j u v)
/-- Fourier coefficients of `torusBlockMulDist` coincide with `torusBlockMulHat`. -/
theorem torusBlockMulDist_val {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} (hLP : IsDyadicLPPartition d χ ϱ)
    (i j : ℤ) (u v : TorusDistribution d) :
    (torusBlockMulDist χ ϱ i j u v).val = torusBlockMulHat χ ϱ i j u v :=
  torusDistOfFourierSeq_val_of_temperate (isTemperateFourierSeq_torusBlockMulHat hLP i j u v)
@[simp] theorem torusBlockMulDist_zero_left (i j : ℤ) (v : TorusDistribution d) :
    torusBlockMulDist χ ϱ i j 0 v = 0 := by simp [torusBlockMulDist]
@[simp] theorem torusBlockMulDist_zero_right (i j : ℤ) (u : TorusDistribution d) :
    torusBlockMulDist χ ϱ i j u 0 = 0 := by simp [torusBlockMulDist]
/-- Left-subtraction linearity of the block product distribution `torusBlockMulDist`. -/
theorem torusBlockMulDist_sub_left {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (i j : ℤ) (u₁ u₂ v : TorusDistribution d) :
    torusBlockMulDist χ ϱ i j (u₁ - u₂) v =
      torusBlockMulDist χ ϱ i j u₁ v - torusBlockMulDist χ ϱ i j u₂ v := by
  ext k; simp only [Submodule.coe_sub, Pi.sub_apply, torusBlockMulDist_val hLP,
    torusBlockMulHat_sub_left]
/-- Right-subtraction linearity of the block product distribution `torusBlockMulDist`. -/
theorem torusBlockMulDist_sub_right {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (i j : ℤ) (u v₁ v₂ : TorusDistribution d) :
    torusBlockMulDist χ ϱ i j u (v₁ - v₂) =
      torusBlockMulDist χ ϱ i j u v₁ - torusBlockMulDist χ ϱ i j u v₂ := by
  ext k; simp only [Submodule.coe_sub, Pi.sub_apply, torusBlockMulDist_val hLP,
    torusBlockMulHat_sub_right]
/-- Every dyadic block product $(\Delta_i u)(\Delta_j v)$ has finite Fourier support and is
smooth. -/
theorem isSmoothTorusDist_torusBlockMulDist {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (i j : ℤ) (u v : TorusDistribution d) :
    IsSmoothTorusDist (torusBlockMulDist χ ϱ i j u v) := by
  let R : ℤ := 3 * (2 : ℤ) ^ i.toNat + 3 * (2 : ℤ) ^ j.toNat
  have hR0 : (0 : ℝ) ≤ (R : ℝ) := by positivity
  refine isSmoothTorusDist_of_bounded_freq ((d : ℝ) * (R : ℝ)) (by positivity) fun k hk ↦ ?_
  rw [torusBlockMulDist_val hLP]; refine torusBlockMulHat_eq_zero_of_exists_lt_abs hLP i j u v ?_
  by_contra hall; push Not at hall
  have hsq : ‖torusFreqVec k‖ ^ 2 ≤ ((d : ℝ) * (R : ℝ)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum : ∑ m : Fin d, ‖torusFreqVec k m‖ ^ 2 ≤ (d : ℝ) * (R : ℝ) ^ 2 := by
      calc ∑ m : Fin d, ‖torusFreqVec k m‖ ^ 2
          ≤ ∑ _m : Fin d, (R : ℝ) ^ 2 := Finset.sum_le_sum fun m _ ↦ by
            rw [torusFreqVec_apply, Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast hall m) 2
        _ = (d : ℝ) * (R : ℝ) ^ 2 := by simp
    have hdle : (d : ℝ) ≤ (d : ℝ) ^ 2 := by rw [sq]; exact_mod_cast Nat.le_mul_self d
    nlinarith [sq_nonneg (R : ℝ)]
  nlinarith [norm_nonneg (torusFreqVec k), mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hR0]
/-- Distributional Bony low-high paraproduct $u \prec v$ on $\mathcal{S}'(\mathbb{T}^d)$. -/
noncomputable def torusParaproduct (u v : TorusDistribution d) : TorusDistribution d :=
  torusDistOfFourierSeq fun k ↦
    ∑' j : ℕ, ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1),
      torusBlockMulHat χ ϱ i ((j : ℤ) + 1) u v k
theorem torusParaproduct_def (u v : TorusDistribution d) :
    torusParaproduct χ ϱ u v = torusDistOfFourierSeq fun k ↦
      ∑' j : ℕ, ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1),
        torusBlockMulHat χ ϱ i ((j : ℤ) + 1) u v k := rfl
@[simp] theorem torusParaproduct_zero_left (v : TorusDistribution d) :
    torusParaproduct χ ϱ 0 v = 0 := by
  simpa [torusParaproduct, Pi.zero_def] using torusDistOfFourierSeq_zero (d := d)
@[simp] theorem torusParaproduct_zero_right (u : TorusDistribution d) :
    torusParaproduct χ ϱ u 0 = 0 := by
  simpa [torusParaproduct, Pi.zero_def] using torusDistOfFourierSeq_zero (d := d)
/-- Distributional Bony resonant product $u \circ v$ on $\mathcal{S}'(\mathbb{T}^d)$. -/
noncomputable def torusResonant (u v : TorusDistribution d) : TorusDistribution d :=
  torusDistOfFourierSeq fun k ↦
    ∑' j : ℕ, ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
      torusBlockMulHat χ ϱ i ((j : ℤ) - 1) u v k
theorem torusResonant_def (u v : TorusDistribution d) :
    torusResonant χ ϱ u v = torusDistOfFourierSeq fun k ↦
      ∑' j : ℕ, ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
        torusBlockMulHat χ ϱ i ((j : ℤ) - 1) u v k := rfl
/-- Modewise convergence predicate for the Bony resonant series of `(u, v)`. -/
def HasTorusResonantProduct (u v w : TorusDistribution d) : Prop :=
  ∀ k : Fin d → ℤ, HasSum (fun j : ℕ ↦
    ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
      torusBlockMulHat χ ϱ i ((j : ℤ) - 1) u v k) (w.val k)
/-- Uniqueness: any distribution satisfying `HasTorusResonantProduct` equals `torusResonant`. -/
theorem HasTorusResonantProduct.eq_torusResonant {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u v w : TorusDistribution d} (h : HasTorusResonantProduct χ ϱ u v w) :
    w = torusResonant χ ϱ u v := by
  have hseq : (fun k : Fin d → ℤ ↦ ∑' j : ℕ,
      ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
        torusBlockMulHat χ ϱ i ((j : ℤ) - 1) u v k) = w.val := funext fun k ↦ (h k).tsum_eq
  exact Subtype.ext (by rw [torusResonant, hseq, torusDistOfFourierSeq_val_of_temperate w.property])
@[simp] theorem torusResonant_zero_left (v : TorusDistribution d) :
    torusResonant χ ϱ 0 v = 0 := by
  simpa [torusResonant, Pi.zero_def] using torusDistOfFourierSeq_zero (d := d)
@[simp] theorem torusResonant_zero_right (u : TorusDistribution d) :
    torusResonant χ ϱ u 0 = 0 := by
  simpa [torusResonant, Pi.zero_def] using torusDistOfFourierSeq_zero (d := d)
/-- Distributional Bony–Young product $u \prec v + v \prec u + u \circ v$. -/
noncomputable def torusProduct (u v : TorusDistribution d) : TorusDistribution d :=
  torusParaproduct χ ϱ u v + torusParaproduct χ ϱ v u + torusResonant χ ϱ u v
theorem torusProduct_def (u v : TorusDistribution d) :
    torusProduct χ ϱ u v =
      torusParaproduct χ ϱ u v + torusParaproduct χ ϱ v u + torusResonant χ ϱ u v := rfl
@[simp] theorem torusProduct_zero_left (v : TorusDistribution d) :
    torusProduct χ ϱ 0 v = 0 := by simp [torusProduct]
@[simp] theorem torusProduct_zero_right (u : TorusDistribution d) :
    torusProduct χ ϱ u 0 = 0 := by simp [torusProduct]
/-- Dyadic resonant shell $j \in \mathbb{N}$ of the GIP commutator. -/
noncomputable def torusCommutatorShell (j : ℕ) (f g h : TorusDistribution d) :
    TorusDistribution d :=
  ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
    (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) (torusParaproduct χ ϱ f g) h -
      torusProduct χ ϱ f (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) g h))
theorem torusCommutatorShell_def (j : ℕ) (f g h : TorusDistribution d) :
    torusCommutatorShell χ ϱ j f g h =
      ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
        (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) (torusParaproduct χ ϱ f g) h -
          torusProduct χ ϱ f (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) g h)) := rfl
/-- Distributional Gubinelli–Imkeller–Perkowski three-term commutator
$\mathcal{C}_{\chi, \varrho}(f, g, h)$ on $\mathcal{S}'(\mathbb{T}^d)$. -/
noncomputable def torusCommutator (f g h : TorusDistribution d) : TorusDistribution d :=
  torusDistOfFourierSeq fun k ↦ ∑' j : ℕ, (torusCommutatorShell χ ϱ j f g h).val k
/-- Modewise convergence predicate for the GIP commutator shell series. -/
def HasTorusCommutator (f g h w : TorusDistribution d) : Prop :=
  ∀ k : Fin d → ℤ, HasSum (fun j : ℕ ↦ (torusCommutatorShell χ ϱ j f g h).val k) (w.val k)
/-- Uniqueness: any distribution satisfying `HasTorusCommutator` equals `torusCommutator`. -/
theorem HasTorusCommutator.eq_torusCommutator {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f g h w : TorusDistribution d} (hw : HasTorusCommutator χ ϱ f g h w) :
    w = torusCommutator χ ϱ f g h := by
  have hseq : (fun k : Fin d → ℤ ↦ ∑' j : ℕ, (torusCommutatorShell χ ϱ j f g h).val k) = w.val :=
    funext fun k ↦ (hw k).tsum_eq
  exact Subtype.ext (by rw [torusCommutator, hseq,
    torusDistOfFourierSeq_val_of_temperate w.property])
@[simp] theorem torusCommutator_zero_left (g h : TorusDistribution d) :
    torusCommutator χ ϱ 0 g h = 0 := by
  have hs : ∀ j : ℕ, torusCommutatorShell χ ϱ j 0 g h = 0 := fun j ↦ by simp [torusCommutatorShell]
  simpa [torusCommutator, hs, Pi.zero_def] using torusDistOfFourierSeq_zero (d := d)
@[simp] theorem torusCommutator_zero_mid (f h : TorusDistribution d) :
    torusCommutator χ ϱ f 0 h = 0 := by
  have hs : ∀ j : ℕ, torusCommutatorShell χ ϱ j f 0 h = 0 := fun j ↦ by simp [torusCommutatorShell]
  simpa [torusCommutator, hs, Pi.zero_def] using torusDistOfFourierSeq_zero (d := d)
@[simp] theorem torusCommutator_zero_right (f g : TorusDistribution d) :
    torusCommutator χ ϱ f g 0 = 0 := by
  have hs : ∀ j : ℕ, torusCommutatorShell χ ϱ j f g 0 = 0 := fun j ↦ by simp [torusCommutatorShell]
  simpa [torusCommutator, hs, Pi.zero_def] using torusDistOfFourierSeq_zero (d := d)
/-- Evaluation at the zero frequency: $\phi_j(0) = \mathbf{1}_{j = -1}$. -/
theorem lpSymbol_zero {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} (hLP : IsDyadicLPPartition d χ ϱ)
    (j : ℤ) : lpSymbol χ ϱ j 0 = if j = -1 then 1 else 0 := by
  have h0 : ∀ n : ℤ, 0 ≤ n → lpSymbol χ ϱ n 0 = 0 := fun n hn ↦ by
    rw [lpSymbol_of_nonneg χ ϱ hn, smul_zero]; by_contra hne
    have hmem := (hLP.2.2.2.1 (subset_tsupport ϱ hne)).1; rw [norm_zero] at hmem; linarith
  rcases lt_trichotomy j (-1) with hlt | rfl | hgt
  · simp [lpSymbol_of_lt_neg_one χ ϱ hlt, hlt.ne]
  · simp only [↓reduceIte]
    have hs := (hasSum_lpSymbol_shifted hLP 0).tsum_eq
    rw [tsum_eq_single (0 : ℕ) fun n hn ↦ h0 ((n : ℤ) - 1) (by omega)] at hs; simpa using hs
  · simp [h0 j (by omega), hgt.ne']
private lemma torusBlockMulHat_ofRealConst {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (i j : ℤ) (c₁ c₂ : ℝ) (k : Fin d → ℤ) :
    torusBlockMulHat χ ϱ i j (TorusDistribution.ofRealConst c₁) (TorusDistribution.ofRealConst c₂)
      k = if k = 0 ∧ i = -1 ∧ j = -1 then ((c₁ * c₂ : ℝ) : ℂ) else 0 := by
  classical
  have h0mem : (0 : Fin d → ℤ) ∈ torusFreqCube d i := by
    simp only [torusFreqCube, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply]
    intro _; have : (0 : ℤ) ≤ 3 * (2 : ℤ) ^ i.toNat := by positivity
    omega
  rw [torusBlockMulHat,
    Finset.sum_eq_single 0 (fun m _ hm ↦ by simp [hm]) (fun h ↦ absurd h0mem h)]
  by_cases hk : k = 0
  · subst hk
    simp only [torusFreqVec_zero, lpSymbol_zero hLP, TorusDistribution.ofRealConst_val, ↓reduceIte,
      sub_zero, true_and]
    by_cases hi : i = -1 <;> by_cases hj : j = -1 <;> simp [hi, hj]
  · simp [hk]
/-- On constant functions, the low-high Bony paraproduct vanishes identically. -/
theorem torusParaproduct_ofRealConst {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (c₁ c₂ : ℝ) :
    torusParaproduct χ ϱ (TorusDistribution.ofRealConst (d := d) c₁)
      (TorusDistribution.ofRealConst c₂) = 0 := by
  have hz : (fun k : Fin d → ℤ ↦ ∑' j : ℕ, ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1),
      torusBlockMulHat χ ϱ i ((j : ℤ) + 1)
        (TorusDistribution.ofRealConst c₁) (TorusDistribution.ofRealConst c₂) k) = 0 := by
    ext k; simp_rw [torusBlockMulHat_ofRealConst hLP]
    simp [show ∀ j : ℕ, (j : ℤ) + 1 ≠ -1 by intro j; omega]
  rw [torusParaproduct, hz, torusDistOfFourierSeq_zero]
/-- On constant functions, the Bony resonant product recovers the pointwise product. -/
theorem torusResonant_ofRealConst {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (c₁ c₂ : ℝ) :
    torusResonant χ ϱ (TorusDistribution.ofRealConst (d := d) c₁)
      (TorusDistribution.ofRealConst c₂) = TorusDistribution.ofRealConst (c₁ * c₂) := by
  have hseq : (fun k : Fin d → ℤ ↦ ∑' j : ℕ,
      ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
        torusBlockMulHat χ ϱ i ((j : ℤ) - 1)
          (TorusDistribution.ofRealConst c₁) (TorusDistribution.ofRealConst c₂) k) =
      (TorusDistribution.ofRealConst (d := d) (c₁ * c₂)).val := by
    ext k; simp_rw [torusBlockMulHat_ofRealConst hLP]
    rw [tsum_eq_single (0 : ℕ) fun j hj ↦ Finset.sum_eq_zero fun i _ ↦ by
      simp [show (j : ℤ) - 1 ≠ -1 by omega]]
    simp only [Nat.cast_zero, zero_sub, max_eq_left (by omega : (-2 : ℤ) ≤ -1),
      TorusDistribution.ofRealConst_val]
    rw [Finset.sum_eq_single (-1 : ℤ) (fun i _ hi ↦ by simp [hi])
      (fun h ↦ absurd (Finset.mem_Icc.mpr (by omega)) h)]
    by_cases hk : k = 0 <;> simp [hk]
  exact Subtype.ext (by rw [torusResonant, hseq,
    torusDistOfFourierSeq_val_of_temperate (TorusDistribution.ofRealConst (c₁ * c₂)).property])
/-- Smooth constant-mode consistency: `torusProduct χ ϱ (ofRealConst c₁) (ofRealConst c₂) =
ofRealConst (c₁ * c₂)`. -/
theorem torusProduct_ofRealConst {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (c₁ c₂ : ℝ) :
    torusProduct χ ϱ (TorusDistribution.ofRealConst (d := d) c₁)
      (TorusDistribution.ofRealConst c₂) = TorusDistribution.ofRealConst (c₁ * c₂) := by
  rw [torusProduct, torusParaproduct_ofRealConst hLP, torusParaproduct_ofRealConst hLP,
    torusResonant_ofRealConst hLP, zero_add, zero_add]

end TorusBonyOperators

/-! ### Periodic Laplacian, Bessel inverse, heat semigroup, mollifiers, Wick constant -/

section ParabolicOperatorsAndMollifiers

variable {d : ℕ}

/-- Periodic Laplacian $\Delta u$ on $\mathcal{S}'(\mathbb{T}^d)$ with symbol $-4\pi^2 \|k\|^2$. -/
noncomputable def torusLaplacian (u : TorusDistribution d) : TorusDistribution d :=
  ⟨fun k ↦ ((-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 : ℝ) : ℂ) * u.val k,
    isTemperateFourierSeq_mul
      ⟨2, 4 * Real.pi ^ 2, by positivity, fun k ↦ by
        dsimp only
        rw [show (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 : ℝ) =
            -(4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2) by ring,
          Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (torusFreqVec k)])
          (by positivity)⟩ u.property⟩
@[simp, grind =] theorem torusLaplacian_val (u : TorusDistribution d) (k : Fin d → ℤ) :
    (torusLaplacian u).val k = ((-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 : ℝ) : ℂ) * u.val k := rfl
@[simp] theorem torusLaplacian_zero : torusLaplacian (0 : TorusDistribution d) = 0 := by ext k; simp
/-- Periodic Bessel potential inverse $(1 - \Delta)^{-1} u$. -/
noncomputable def torusBesselInv (u : TorusDistribution d) : TorusDistribution d :=
  ⟨fun k ↦ (((1 + 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2)⁻¹ : ℝ) : ℂ) * u.val k,
    isTemperateFourierSeq_mul
      (isTemperateFourierSeq_of_bounded zero_le_one fun k ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))) u.property⟩
@[simp, grind =] theorem torusBesselInv_val (u : TorusDistribution d) (k : Fin d → ℤ) :
    (torusBesselInv u).val k =
      (((1 + 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2)⁻¹ : ℝ) : ℂ) * u.val k := rfl
@[simp] theorem torusBesselInv_zero : torusBesselInv (0 : TorusDistribution d) = 0 := by ext k; simp
/-- Resolvent identity $(1 - \Delta)(1 - \Delta)^{-1} u = u$ on $\mathcal{S}'(\mathbb{T}^d)$. -/
theorem torusBesselInv_sub_torusLaplacian (u : TorusDistribution d) :
    torusBesselInv u - torusLaplacian (torusBesselInv u) = u := by
  ext k
  have hpos : ((1 + 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  simp only [Submodule.coe_sub, Pi.sub_apply, torusBesselInv_val, torusLaplacian_val,
    Complex.ofReal_inv]
  push_cast at hpos ⊢; field_simp [hpos]; ring
/-- Periodic heat semigroup $e^{\max(t, 0)\Delta} u$ on $\mathcal{S}'(\mathbb{T}^d)$. -/
noncomputable def torusHeatSemigroup (t : ℝ) (u : TorusDistribution d) : TorusDistribution d :=
  ⟨fun k ↦ (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * max t 0) : ℂ) * u.val k,
    isTemperateFourierSeq_mul
      (isTemperateFourierSeq_of_bounded zero_le_one fun k ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (by nlinarith [Real.pi_pos, sq_nonneg ‖torusFreqVec k‖]) (le_max_right t 0))) u.property⟩
@[simp, grind =] theorem torusHeatSemigroup_val (t : ℝ) (u : TorusDistribution d) (k : Fin d → ℤ) :
    (torusHeatSemigroup t u).val k =
      (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * max t 0) : ℂ) * u.val k := rfl
@[simp] theorem torusHeatSemigroup_zero (u : TorusDistribution d) :
    torusHeatSemigroup 0 u = u := by ext k; simp
@[simp] theorem torusHeatSemigroup_zero_dist (t : ℝ) :
    torusHeatSemigroup t (0 : TorusDistribution d) = 0 := by ext k; simp
@[simp] theorem torusHeatSemigroup_ofRealConst (t c : ℝ) :
    torusHeatSemigroup t (TorusDistribution.ofRealConst (d := d) c) =
      TorusDistribution.ofRealConst c := by ext k; by_cases hk : k = 0 <;> simp [hk]
/-- Semigroup law $e^{(s+t)\Delta} u = e^{s\Delta}(e^{t\Delta} u)$ for $s, t \ge 0$. -/
theorem torusHeatSemigroup_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (u : TorusDistribution d) :
    torusHeatSemigroup (s + t) u = torusHeatSemigroup s (torusHeatSemigroup t u) := by
  ext k; simp only [torusHeatSemigroup_val, max_eq_left hs, max_eq_left ht,
    max_eq_left (add_nonneg hs ht)]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  exact congr_arg (· * u.val k) (congr_arg Complex.ofReal (congr_arg Real.exp (by ring)))
/-- Radial compactly supported smooth unit-mass mollifier $\varphi \in C_c^\infty(\mathbb{R}^d)$. -/
def IsRadialSmoothMollifier (d : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    (∀ x y : EuclideanSpace ℝ (Fin d), ‖x‖ = ‖y‖ → φ x = φ y) ∧ ∫ x, φ x = 1
@[simp, grind =] theorem isRadialSmoothMollifier_iff (d : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsRadialSmoothMollifier d φ ↔ ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x y : EuclideanSpace ℝ (Fin d), ‖x‖ = ‖y‖ → φ x = φ y) ∧ ∫ x, φ x = 1 := Iff.rfl
/-- Positive witness: every dimension $d$ admits a radial smooth unit-mass mollifier. -/
theorem exists_isRadialSmoothMollifier (d : ℕ) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsRadialSmoothMollifier d φ := by
  have hcd : ContDiff ℝ ∞ (canonicalLPChi d) := (isDyadicLPPartition_canonical d).1
  have hcs : HasCompactSupport (canonicalLPChi d) :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (5 / 4)) fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
        exact hx (canonicalLPChi_eq_zero_of_le_norm (by linarith))
  have hpos : 0 < ∫ x, canonicalLPChi d x :=
    (integral_pos_iff_support_of_nonneg (fun _ ↦ Real.smoothTransition.nonneg _)
      (hcd.continuous.integrable_of_hasCompactSupport hcs)).mpr
      (hcd.continuous.isOpen_support.measure_pos volume ⟨0, by
        rw [Function.mem_support, canonicalLPChi_eq_one_of_norm_le (by rw [norm_zero]; norm_num)]
        exact one_ne_zero⟩)
  set I : ℝ := ∫ x, canonicalLPChi d x
  refine ⟨I⁻¹ • canonicalLPChi d, hcd.const_smul I⁻¹, hcs.smul_left,
    fun x y hxy ↦ by simp only [Pi.smul_apply, canonicalLPChi, hxy], ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]; exact inv_mul_cancel₀ hpos.ne'
/-- Negative witness: the zero function is not a radial smooth unit-mass mollifier. -/
theorem exists_not_isRadialSmoothMollifier (d : ℕ) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ, ¬ IsRadialSmoothMollifier d φ :=
  ⟨0, fun h ↦ by have h1 := h.2.2.2; simp at h1⟩
/-- Rescaled mollifier $\varphi_\varepsilon(x) = \varepsilon^{-d} \varphi(\varepsilon^{-1} x)$. -/
noncomputable def rescaledMollifier (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := ε ^ (-(d : ℤ)) * φ (ε⁻¹ • x)
/-- Euclidean Fourier transform $\widehat{\varphi}(\zeta) = \int_{\mathbb{R}^d}
e^{-2\pi i \langle \zeta, x \rangle} \varphi(x)\,\mathrm{d}x$. -/
noncomputable def mollifierFourierTransform (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ζ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin d),
    Complex.exp (-2 * Real.pi * Complex.I * (@inner ℝ _ _ ζ x : ℂ)) * (φ x : ℂ)
/-- Scaling identity $\widehat{\varphi_\varepsilon}(\zeta) = \widehat{\varphi}(\varepsilon\zeta)$
for $\varepsilon > 0$. -/
theorem mollifierFourierTransform_rescaledMollifier (φ : EuclideanSpace ℝ (Fin d) → ℝ) {ε : ℝ}
    (hε : 0 < ε) (ζ : EuclideanSpace ℝ (Fin d)) :
    mollifierFourierTransform (rescaledMollifier φ ε) ζ =
      mollifierFourierTransform φ (ε • ζ) := by
  simp only [mollifierFourierTransform, rescaledMollifier]
  let F : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦
    Complex.exp (-2 * Real.pi * Complex.I * (@inner ℝ _ _ (ε • ζ) y : ℂ)) * (φ y : ℂ)
  have hg : ∀ x : EuclideanSpace ℝ (Fin d),
      Complex.exp (-2 * Real.pi * Complex.I * (@inner ℝ _ _ ζ x : ℂ)) *
        ((ε ^ (-(d : ℤ)) * φ (ε⁻¹ • x) : ℝ) : ℂ) = ((ε ^ d)⁻¹ : ℝ) • F (ε⁻¹ • x) := fun x ↦ by
    dsimp only [F]; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, zpow_neg,
      zpow_natCast, Complex.real_smul, Complex.ofReal_mul,
      show ε * (ε⁻¹ * @inner ℝ _ _ ζ x) = @inner ℝ _ _ ζ x by
        rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]]; ring
  simp_rw [hg, integral_smul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume F hε.le,
    finrank_euclideanSpace_fin, smul_smul, inv_mul_cancel₀ (pow_ne_zero d hε.ne'), one_smul]
/-- Every radial smooth unit-mass mollifier has zero-frequency Fourier transform $1$. -/
theorem mollifierFourierTransform_zero_eq_one {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsRadialSmoothMollifier d φ) : mollifierFourierTransform φ 0 = 1 := by
  rw [mollifierFourierTransform]
  have hint : Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  have h1 : (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-2 * Real.pi * Complex.I * (@inner ℝ _ _ (0 : EuclideanSpace ℝ (Fin d)) x : ℂ)) *
        (φ x : ℂ)) = fun x ↦ Complex.ofRealCLM (φ x) := by ext x; simp
  rw [h1, Complex.ofRealCLM.integral_comp_comm hint, hφ.2.2.2]; simp
/-- Periodic mollification $\varphi_\varepsilon * u \in \mathcal{S}'(\mathbb{T}^d)$. -/
noncomputable def torusMollify (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (u : TorusDistribution d) : TorusDistribution d :=
  ⟨fun k ↦ mollifierFourierTransform φ (ε • torusFreqVec k) * u.val k,
    isTemperateFourierSeq_mul
      (isTemperateFourierSeq_of_bounded (C := ∫ x : EuclideanSpace ℝ (Fin d), ‖φ x‖)
        (integral_nonneg fun x ↦ norm_nonneg (φ x)) fun k ↦
        (norm_integral_le_integral_norm _).trans_eq (congrArg _ (funext fun x ↦ by
          rw [show -2 * Real.pi * Complex.I * (@inner ℝ _ _ (ε • torusFreqVec k) x : ℂ) =
            ((-2 * Real.pi * @inner ℝ _ _ (ε • torusFreqVec k) x : ℝ) : ℂ) * Complex.I by
              push_cast; ring,
            norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]))) u.property⟩
@[simp, grind =] theorem torusMollify_val (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (u : TorusDistribution d) (k : Fin d → ℤ) :
    (torusMollify φ ε u).val k = mollifierFourierTransform φ (ε • torusFreqVec k) * u.val k := rfl
@[simp] theorem torusMollify_zero (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) :
    torusMollify φ ε (0 : TorusDistribution d) = 0 := by ext k; simp
/-- Logarithmic Wick renormalization constant $c_\varepsilon(\varphi)$ for 2D PAM. -/
noncomputable def pamWickConstant (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (ε : ℝ) : ℝ :=
  ∑' k : Fin 2 → ℤ, ‖mollifierFourierTransform φ (ε • torusFreqVec k)‖ ^ 2 /
    (1 + 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2)
/-- Nonnegativity of the 2D PAM Wick constant $c_\varepsilon(\varphi)$. -/
theorem pamWickConstant_nonneg (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (ε : ℝ) :
    0 ≤ pamWickConstant φ ε := tsum_nonneg fun _ ↦ by positivity
/-- Equivalent form of $c_\varepsilon(\varphi)$ in terms of `rescaledMollifier φ ε`. -/
theorem pamWickConstant_eq_tsum_rescaledMollifier (φ : EuclideanSpace ℝ (Fin 2) → ℝ) {ε : ℝ}
    (hε : 0 < ε) : pamWickConstant φ ε = ∑' k : Fin 2 → ℤ,
      ‖mollifierFourierTransform (rescaledMollifier φ ε) (torusFreqVec k)‖ ^ 2 /
        (1 + 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2) :=
  tsum_congr fun k ↦ by rw [mollifierFourierTransform_rescaledMollifier φ hε]
/-- Zero-mode lower bound $1 \le c_\varepsilon(\varphi)$ whenever the Wick series is summable. -/
theorem one_le_pamWickConstant_of_summable {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : IsRadialSmoothMollifier 2 φ) (ε : ℝ)
    (hsum : Summable fun k : Fin 2 → ℤ ↦ ‖mollifierFourierTransform φ (ε • torusFreqVec k)‖ ^ 2 /
      (1 + 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2)) : 1 ≤ pamWickConstant φ ε := by
  have hle := hsum.le_tsum (0 : Fin 2 → ℤ) fun k _ ↦ by positivity
  rw [torusFreqVec_zero, smul_zero, mollifierFourierTransform_zero_eq_one hφ] at hle
  simpa [pamWickConstant] using hle

end ParabolicOperatorsAndMollifiers

/-! ### Positive and negative `[Nontrivial]` witnesses -/

section Witnesses

/-- Negative witness: the zero pair `(0, 0)` fails `IsDyadicLPPartition d`. -/
theorem exists_not_isDyadicLPPartition (d : ℕ) :
    ∃ χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ, ¬ IsDyadicLPPartition d χ ϱ :=
  ⟨0, 0, fun h ↦ by have h0 := (h.2.2.2.2 0).tsum_eq; simp at h0⟩
/-- Positive `[Nontrivial]` witness: the real cosine mode $\cos(2\pi x_0)$ on $\mathbb{T}^d$
($d \ge 1$) is nonzero, real, smooth, and belongs to $c^\beta(\mathbb{T}^d)$ for all $\beta$. -/
theorem exists_memLittleTorusBesovHolder_nontrivial {d : ℕ} (hd : 1 ≤ d) (β : ℝ) :
    ∃ u : TorusDistribution d, Nontrivial (UnitAddTorus (Fin d)) ∧
      IsRealTorusDistribution u ∧ IsSmoothTorusDist u ∧
      MemLittleTorusBesovHolder (canonicalLPChi d) (canonicalLPRho d) β u ∧ u ≠ 0 := by
  let e₀ : Fin d → ℤ := fun i ↦ if i.val = 0 then 1 else 0
  let u : TorusDistribution d :=
    (1 / 2 : ℂ) • (TorusDistribution.singleMode e₀ + TorusDistribution.singleMode (-e₀))
  have hene : e₀ ≠ -e₀ := fun h ↦ by have h0 := congr_fun h ⟨0, by omega⟩; simp [e₀] at h0
  have hreal : IsRealTorusDistribution u := fun k ↦ by
    by_cases h1 : k = e₀
    · subst h1; simp [u, hene, hene.symm]
    · by_cases h2 : k = -e₀
      · subst h2; simp [u, hene, hene.symm]
      · simp [u, h1, h2, show -k ≠ e₀ from fun h ↦ h2 (by rw [← neg_neg k, h]),
          show -k ≠ -e₀ from fun h ↦ h1 (neg_inj.mp h)]
  have hsmooth : IsSmoothTorusDist u :=
    isSmoothTorusDist_of_bounded_freq ‖torusFreqVec e₀‖ (norm_nonneg _) fun k hk ↦ by
      simp [u, show k ≠ e₀ from fun h ↦ by subst h; exact lt_irrefl _ hk,
        show k ≠ -e₀ from fun h ↦ by
          subst h; rw [torusFreqVec_neg, norm_neg] at hk; exact lt_irrefl _ hk]
  refine ⟨u, nontrivial_unitAddTorus_of_pos hd, hreal, hsmooth,
    hsmooth.memLittleTorusBesovHolder (isDyadicLPPartition_canonical d) β, fun h ↦ ?_⟩
  have hv := congr_arg (fun w : TorusDistribution d ↦ w.val e₀) h; simp [u, hene] at hv
private lemma norm_torusFreqVec_firstAxis {d : ℕ} (hd : 1 ≤ d) (z : ℤ) :
    ‖torusFreqVec (fun i : Fin d ↦ if i.val = 0 then z else 0)‖ = |(z : ℝ)| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single ⟨0, by omega⟩]
  · simp [torusFreqVec, Real.norm_eq_abs, sq_abs]
  · intro i _ hi; simp [torusFreqVec, show i.val ≠ 0 from fun h ↦ hi (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ _) h
/-- Negative `[Nontrivial]` witness: for $d \ge 1$ and $\beta > 0$, the Dirac mass $\delta_0$
fails to belong to $\mathcal{C}^\beta(\mathbb{T}^d)$. -/
theorem not_memTorusBesovHolder_dirac_zero {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ¬ MemTorusBesovHolder (canonicalLPChi d) (canonicalLPRho d) β
        (TorusDistribution.dirac (0 : UnitAddTorus (Fin d))) := by
  rintro ⟨C, hC, hb⟩
  have hlower : ∀ m : ℕ, 1 ≤ ‖torusLPBlock (canonicalLPChi d) (canonicalLPRho d)
      ((m + 1 : ℕ) : ℤ) (TorusDistribution.dirac 0) 0‖ := fun m ↦ by
    let j : ℤ := ((m + 1 : ℕ) : ℤ)
    let km : Fin d → ℤ := fun i ↦ if i.val = 0 then 3 * (2 : ℤ) ^ m else 0
    have hkm_mem : km ∈ torusFreqCube d j := by
      simp only [torusFreqCube, Fintype.mem_piFinset, Finset.mem_Icc, km, j, Int.toNat_natCast]
      intro i; split_ifs
      · have hp : (0 : ℤ) ≤ (2 : ℤ) ^ m := by positivity
        rw [pow_succ]; omega
      · have hp : (0 : ℤ) ≤ 3 * (2 : ℤ) ^ (m + 1) := by positivity
        omega
    have hre : (torusLPBlock (canonicalLPChi d) (canonicalLPRho d) j
        (TorusDistribution.dirac 0) 0).re =
        ∑ k ∈ torusFreqCube d j, canonicalLPRho d (((2 : ℝ) ^ (-j)) • torusFreqVec k) := by
      simp [torusLPBlock, mFourier, lpSymbol_of_nonneg _ _ (by omega : 0 ≤ j)]
    have h1 : canonicalLPRho d (((2 : ℝ) ^ (-j)) • torusFreqVec km) = 1 := by
      have hsc : ‖((2 : ℝ) ^ (-j)) • torusFreqVec km‖ = 3 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_torusFreqVec_firstAxis hd,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (3 * (2 : ℤ) ^ m : ℤ))]
        push_cast; simp only [j, zpow_neg, zpow_natCast, pow_succ]; field_simp
      rw [canonicalLPRho, canonicalLPChi_eq_one_of_norm_le (by rw [norm_smul, hsc]; norm_num),
        canonicalLPChi_eq_zero_of_le_norm (by linarith), sub_zero]
    have hle : 1 ≤ (torusLPBlock (canonicalLPChi d) (canonicalLPRho d) j
        (TorusDistribution.dirac 0) 0).re := by
      rw [hre, ← h1]
      exact Finset.single_le_sum (f := fun k ↦ canonicalLPRho d (((2 : ℝ) ^ (-j)) • torusFreqVec k))
        (fun k _ ↦ canonicalLPRho_nonneg d _) hkm_mem
    exact hle.trans (Complex.re_le_norm _)
  have htend : Tendsto (fun m : ℕ ↦ C * (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℤ) : ℝ) * β)) atTop (𝓝 0) := by
    have hr1 : (2 : ℝ) ^ (-β) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hβ)
    have h0 : Tendsto (fun m : ℕ ↦ C * ((2 : ℝ) ^ (-β)) ^ (m + 1)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr1).comp
          (tendsto_add_atTop_nat 1)).const_mul C
    refine h0.congr fun m ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 2; push_cast; ring
  obtain ⟨m, hm⟩ := (htend.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm
  linarith [hlower m, hb ((m + 1 : ℕ) : ℤ) (by omega) 0]

end Witnesses

end ProbabilityTheory
