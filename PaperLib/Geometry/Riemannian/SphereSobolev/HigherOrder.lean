/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Analysis.Sobolev.SharpFractionalTrace
public import PaperLib.Geometry.Riemannian.SphereLaplacian
public import Mathlib.Analysis.Normed.Lp.lpSpace

import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
import Mathlib.Topology.MetricSpace.PiNat
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak

/-!
# Higher-Order Spherical Sobolev Spaces $H^s(S^n)$ and Spectral GJMS Forms

On the unit round sphere `Sⁿ = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` equipped with
surface measure `σ_n = (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere` (equal to
`TauCeti.riemannianVolume (𝓡 n) Sⁿ`), we construct:
1. the integer-order spectral Hilbert Sobolev space `SphereSobolevH s n` (`H^s(Sⁿ)`) with weight
   `(1 + d (d + n - 1)) ^ s`, isometric equivalence `equivLp2` with `ℓ²(SphereHarmonicIdx n)`,
   continuous embeddings `toLpCLM` and `inclOfLe`, and embeddings `ofConst`, `ofHarmonic`,
   `ofContMDiff`, and `ofSmooth` via iterated Laplace–Beltrami integration by parts;
2. the spectral GJMS multipliers `gjmsSpectralWeight m n d`, Gamma-ratio agreement with
   `TauCeti.Sobolev.gjmsEigenvalue`, boundedness of `gjmsSpectralForm` and `gjmsSpectralEnergy`,
   Gårding coercivity, weak sequential compactness, and weak lower semicontinuity.

For the supercritical continuous and compact Sobolev embedding `H^m(Sⁿ) ↪ C(Sⁿ)` and Hang's
point-vanishing positivity theorem, see
`PaperLib.Geometry.Riemannian.SphereSobolev.HigherOrderEmbedding`.

All declarations live in `namespace ConformalGeometry` and rely strictly on standard Lean axioms.

## References

* Ali Hyder, Quôc Anh Ngô, *On the Hang-Yang conjecture for GJMS equations on $\mathbb S^n$*,
  arXiv:2307.05401 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace

namespace ConformalGeometry

/-! ### Section 1: Spectral Hilbert Sobolev space `H^s(Sⁿ)` -/

/-- Index type `(d, j)` for the pure-degree orthonormal spherical harmonic basis of `L²(Sⁿ)`. -/
abbrev SphereHarmonicIdx (n : ℕ) : Type :=
  Σ d : ℕ,
    Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) d))

/-- Spectral Sobolev weight `(1 + d (d + n - 1)) ^ s` at spherical harmonic degree `d` on `Sⁿ`. -/
def sphereSobolevWeight (s n d : ℕ) : ℝ :=
  (1 + (d : ℝ) * ((d : ℝ) + (n : ℝ) - 1)) ^ s

theorem sphereSobolevWeight_def (s n d : ℕ) :
    sphereSobolevWeight s n d = (1 + (d : ℝ) * ((d : ℝ) + (n : ℝ) - 1)) ^ s := by rfl

@[simp] theorem sphereSobolevWeight_zero_left (n d : ℕ) : sphereSobolevWeight 0 n d = 1 := by
  rw [sphereSobolevWeight_def, pow_zero]

@[simp] theorem sphereSobolevWeight_zero_right (s n : ℕ) : sphereSobolevWeight s n 0 = 1 := by
  rw [sphereSobolevWeight_def]; simp

theorem sphereSobolevWeight_succ_left (s n d : ℕ) :
    sphereSobolevWeight (s + 1) n d =
      sphereSobolevWeight s n d * (1 + (d : ℝ) * ((d : ℝ) + (n : ℝ) - 1)) := by
  rw [sphereSobolevWeight_def, sphereSobolevWeight_def, pow_succ]

private lemma mul_add_sub_one_nonneg (n d : ℕ) : 0 ≤ (d : ℝ) * ((d : ℝ) + (n : ℝ) - 1) := by
  rcases d with _ | d
  · simp
  · have hd : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le d)
    exact mul_nonneg (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- Every spherical Sobolev weight `sphereSobolevWeight s n d` is at least `1`. -/
theorem one_le_sphereSobolevWeight (s n d : ℕ) : 1 ≤ sphereSobolevWeight s n d := by
  rw [sphereSobolevWeight_def]; exact one_le_pow₀ (by linarith [mul_add_sub_one_nonneg n d])

/-- Every spherical Sobolev weight `sphereSobolevWeight s n d` is strictly positive. -/
theorem sphereSobolevWeight_pos (s n d : ℕ) : 0 < sphereSobolevWeight s n d :=
  lt_of_lt_of_le zero_lt_one (one_le_sphereSobolevWeight s n d)

/-- Monotonicity of `sphereSobolevWeight s n d` in the regularity order `s`. -/
theorem sphereSobolevWeight_mono_left {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) (n d : ℕ) :
    sphereSobolevWeight s₁ n d ≤ sphereSobolevWeight s₂ n d := by
  rw [sphereSobolevWeight_def, sphereSobolevWeight_def]
  exact pow_le_pow_right₀ (by linarith [mul_add_sub_one_nonneg n d]) h

/-- For `3 ≤ n`, `((d : ℝ) + 1) ^ (2 * s) ≤ sphereSobolevWeight s n d`. -/
theorem sphereSobolevWeight_ge_pow {n : ℕ} (hn : 3 ≤ n) (s d : ℕ) :
    ((d : ℝ) + 1) ^ (2 * s) ≤ sphereSobolevWeight s n d := by
  rw [pow_mul, sphereSobolevWeight_def]
  refine pow_le_pow_left₀ (by positivity) ?_ s
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

/-- For `1 ≤ n`, `((d : ℝ) + 1) ^ (2 * s) ≤ 2 ^ s * sphereSobolevWeight s n d`. -/
theorem pow_le_two_pow_mul_sphereSobolevWeight {n : ℕ} (hn : 1 ≤ n) (s d : ℕ) :
    ((d : ℝ) + 1) ^ (2 * s) ≤ (2 : ℝ) ^ s * sphereSobolevWeight s n d := by
  rw [pow_mul, sphereSobolevWeight_def, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ s
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith [Nat.cast_nonneg (α := ℝ) d, sq_nonneg ((d : ℝ) - 1)]

/-- Fourier–Laplace expansion coefficient of `f ∈ L²(Sⁿ)` at `idx : SphereHarmonicIdx n`. -/
def sphereHarmonicCoeff (n : ℕ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere)
    (idx : SphereHarmonicIdx n) : ℝ :=
  (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (n + 1))).repr f idx

theorem sphereHarmonicCoeff_def (n : ℕ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere)
    (idx : SphereHarmonicIdx n) :
    sphereHarmonicCoeff n f idx =
      (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (n + 1))).repr f idx := by rfl

theorem sphereHarmonicCoeff_eq_inner (n : ℕ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere)
    (idx : SphereHarmonicIdx n) :
    sphereHarmonicCoeff n f idx =
      ⟪MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (n + 1)) idx, f⟫ :=
  (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (n + 1))).repr_apply_apply f idx

@[simp] theorem sphereHarmonicCoeff_zero (n : ℕ) (idx : SphereHarmonicIdx n) :
    sphereHarmonicCoeff n 0 idx = 0 := by simp [sphereHarmonicCoeff_def]

@[simp] theorem sphereHarmonicCoeff_add (n : ℕ)
    (f g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere)
    (idx : SphereHarmonicIdx n) :
    sphereHarmonicCoeff n (f + g) idx =
      sphereHarmonicCoeff n f idx + sphereHarmonicCoeff n g idx := by
  simp [sphereHarmonicCoeff_def]

@[simp] theorem sphereHarmonicCoeff_sub (n : ℕ)
    (f g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere)
    (idx : SphereHarmonicIdx n) :
    sphereHarmonicCoeff n (f - g) idx =
      sphereHarmonicCoeff n f idx - sphereHarmonicCoeff n g idx := by
  simp [sphereHarmonicCoeff_def]

@[simp] theorem sphereHarmonicCoeff_neg (n : ℕ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere)
    (idx : SphereHarmonicIdx n) :
    sphereHarmonicCoeff n (-f) idx = -sphereHarmonicCoeff n f idx := by
  simp [sphereHarmonicCoeff_def]

@[simp] theorem sphereHarmonicCoeff_smul (n : ℕ) (c : ℝ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere)
    (idx : SphereHarmonicIdx n) :
    sphereHarmonicCoeff n (c • f) idx = c * sphereHarmonicCoeff n f idx := by
  simp [sphereHarmonicCoeff_def]

private lemma lp2_summable_sq {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 2) :
    Summable (fun i : ι ↦ (x i) ^ 2) := by
  have hmem : Memℓp x 2 := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hmem
  exact hmem.congr fun i ↦ by rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]

private lemma lp2_inner_eq_tsum {ι : Type*} (x y : lp (fun _ : ι ↦ ℝ) 2) :
    ⟪x, y⟫ = ∑' i : ι, x i * y i := by
  rw [lp.inner_eq_tsum]
  exact tsum_congr fun i ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma lp2_norm_sq_eq_tsum {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 2) :
    ‖x‖ ^ 2 = ∑' i : ι, (x i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp2_inner_eq_tsum]; exact tsum_congr fun i ↦ (sq (x i)).symm

private lemma lp2_tail_norm_le {ι : Type*} [DecidableEq ι] (z : lp (fun _ : ι ↦ ℝ) 2)
    (F : Finset ι) {δ : ℝ} (hδ : 0 ≤ δ)
    (hF : ∑' i, (z i) ^ 2 - δ ^ 2 ≤ ∑ i ∈ F, (z i) ^ 2) :
    ‖z - (⟨fun i ↦ if i ∈ F then z i else 0,
      memℓp_gen (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ by
        by_cases h : i ∈ F <;> simp [h, ENNReal.toReal_ofNat, sq_nonneg])
        ((memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp z)))⟩ :
      lp (fun _ : ι ↦ ℝ) 2)‖ ≤ δ := by
  let zF : lp (fun _ : ι ↦ ℝ) 2 := ⟨fun i ↦ if i ∈ F then z i else 0,
    memℓp_gen (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ by
      by_cases h : i ∈ F <;> simp [h, ENNReal.toReal_ofNat, sq_nonneg])
      ((memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp z)))⟩
  have htsum_eq := lp2_norm_sq_eq_tsum (z - zF)
  have hz_summ := lp2_summable_sq z
  have hF_eq : ∑ i ∈ F, (z i) ^ 2 = ∑' i, (zF i) ^ 2 :=
    ((tsum_eq_sum (s := F) fun i hi ↦ by simp [zF, hi]).trans
      (Finset.sum_congr rfl fun i hi ↦ by simp [zF, hi])).symm
  have hrem_summ : Summable (fun i ↦ ((z - zF) i) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ by
      change (z i - if i ∈ F then z i else 0) ^ 2 ≤ (z i) ^ 2
      by_cases h : i ∈ F <;> simp [h, sq_nonneg]) hz_summ
  have hzF_summ : Summable (fun i ↦ (zF i) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ by
      change (if i ∈ F then z i else 0) ^ 2 ≤ (z i) ^ 2
      by_cases h : i ∈ F <;> simp [h, sq_nonneg]) hz_summ
  have hsplit : (∑ i ∈ F, (z i) ^ 2) + ∑' i, ((z - zF) i) ^ 2 = ∑' i, (z i) ^ 2 := by
    rw [hF_eq, ← hzF_summ.tsum_add hrem_summ]
    exact tsum_congr fun i ↦ by
      change (if i ∈ F then z i else 0) ^ 2 + (z i - if i ∈ F then z i else 0) ^ 2 = (z i) ^ 2
      by_cases h : i ∈ F <;> simp [h]
  nlinarith [norm_nonneg (z - zF)]

/-- Square-summability of `sphereHarmonicCoeff n f` on `SphereHarmonicIdx n`. -/
theorem summable_sq_sphereHarmonicCoeff (n : ℕ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) :
    Summable (fun idx : SphereHarmonicIdx n ↦ (sphereHarmonicCoeff n f idx) ^ 2) :=
  lp2_summable_sq ((MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (n + 1))).repr f)

/-- Parseval identity for the `L²(Sⁿ)` inner product in terms of `sphereHarmonicCoeff`. -/
theorem inner_eq_tsum_sphereHarmonicCoeff (n : ℕ)
    (f g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) :
    ⟪f, g⟫ = ∑' idx : SphereHarmonicIdx n,
      sphereHarmonicCoeff n f idx * sphereHarmonicCoeff n g idx := by
  rw [← (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (n + 1))).repr.inner_map_map
    f g, lp2_inner_eq_tsum]
  rfl

/-- Parseval identity for the squared `L²(Sⁿ)` norm in terms of `sphereHarmonicCoeff`. -/
theorem tsum_sq_sphereHarmonicCoeff (n : ℕ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) :
    (∑' idx : SphereHarmonicIdx n, (sphereHarmonicCoeff n f idx) ^ 2) = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_tsum_sphereHarmonicCoeff]
  exact tsum_congr fun idx ↦ sq (sphereHarmonicCoeff n f idx)

/-- Two elements of `L²(Sⁿ)` with identical spherical harmonic coefficients are equal. -/
theorem ext_sphereHarmonicCoeff {n : ℕ}
    {f g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere}
    (h : ∀ idx : SphereHarmonicIdx n, sphereHarmonicCoeff n f idx = sphereHarmonicCoeff n g idx) :
    f = g :=
  (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (n + 1))).repr.injective
    (lp.ext (funext h))

/-- Spectral Hilbert Sobolev space `H^s(Sⁿ)` consisting of `f ∈ L²(Sⁿ)` whose spherical harmonic
coefficients are square-summable against `sphereSobolevWeight s n d`. -/
structure SphereSobolevH (s n : ℕ) : Type where
  /-- Underlying `L²(Sⁿ)` equivalence class. -/
  toLp : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
  /-- Summability of the weighted squared spherical harmonic coefficients. -/
  summable_weight :
    Summable (fun idx : SphereHarmonicIdx n ↦
      sphereSobolevWeight s n idx.1 * (sphereHarmonicCoeff n toLp idx) ^ 2)

@[ext] theorem SphereSobolevH.ext {s n : ℕ} {u v : SphereSobolevH s n} (h : u.toLp = v.toLp) :
    u = v := by cases u; cases v; cases h; rfl

/-- Zero element of `SphereSobolevH s n`. -/
instance instZeroSphereSobolevH (s n : ℕ) : Zero (SphereSobolevH s n) := ⟨⟨0, by simp⟩⟩

/-- Addition on `SphereSobolevH s n`. -/
instance instAddSphereSobolevH (s n : ℕ) : Add (SphereSobolevH s n) where
  add u v := ⟨u.toLp + v.toLp, by
    refine Summable.of_nonneg_of_le
      (fun idx ↦ mul_nonneg (sphereSobolevWeight_pos s n idx.1).le (sq_nonneg _))
      (fun idx ↦ ?_) ((u.summable_weight.add v.summable_weight).mul_left 2)
    rw [sphereHarmonicCoeff_add]
    have hw := (sphereSobolevWeight_pos s n idx.1).le
    have hsq := sq_nonneg (sphereHarmonicCoeff n u.toLp idx - sphereHarmonicCoeff n v.toLp idx)
    nlinarith⟩

/-- Negation on `SphereSobolevH s n`. -/
instance instNegSphereSobolevH (s n : ℕ) : Neg (SphereSobolevH s n) :=
  ⟨fun u ↦ ⟨-u.toLp, by simpa using u.summable_weight⟩⟩

/-- Subtraction on `SphereSobolevH s n`. -/
instance instSubSphereSobolevH (s n : ℕ) : Sub (SphereSobolevH s n) :=
  ⟨fun u v ↦ ⟨u.toLp - v.toLp, by rw [sub_eq_add_neg]; exact (u + (-v)).summable_weight⟩⟩

/-- Real scalar multiplication on `SphereSobolevH s n`. -/
instance instSMulRealSphereSobolevH (s n : ℕ) : SMul ℝ (SphereSobolevH s n) :=
  ⟨fun c u ↦ ⟨c • u.toLp,
    (u.summable_weight.mul_left (c ^ 2)).congr fun idx ↦ by rw [sphereHarmonicCoeff_smul]; ring⟩⟩

/-- Natural-number scalar multiplication on `SphereSobolevH s n`. -/
instance instSMulNatSphereSobolevH (s n : ℕ) : SMul ℕ (SphereSobolevH s n) :=
  ⟨fun k u ↦ ⟨k • u.toLp, by
    rw [← Nat.cast_smul_eq_nsmul ℝ k u.toLp]; exact ((k : ℝ) • u).summable_weight⟩⟩

/-- Integer scalar multiplication on `SphereSobolevH s n`. -/
instance instSMulIntSphereSobolevH (s n : ℕ) : SMul ℤ (SphereSobolevH s n) :=
  ⟨fun k u ↦ ⟨k • u.toLp, by
    rw [← Int.cast_smul_eq_zsmul ℝ k u.toLp]; exact ((k : ℝ) • u).summable_weight⟩⟩

@[simp] theorem SphereSobolevH.zero_toLp (s n : ℕ) : (0 : SphereSobolevH s n).toLp = 0 := rfl

@[simp] theorem SphereSobolevH.add_toLp {s n : ℕ} (u v : SphereSobolevH s n) :
    (u + v).toLp = u.toLp + v.toLp := rfl

@[simp] theorem SphereSobolevH.neg_toLp {s n : ℕ} (u : SphereSobolevH s n) :
    (-u).toLp = -u.toLp := rfl

@[simp] theorem SphereSobolevH.sub_toLp {s n : ℕ} (u v : SphereSobolevH s n) :
    (u - v).toLp = u.toLp - v.toLp := rfl

@[simp] theorem SphereSobolevH.smul_toLp {s n : ℕ} (c : ℝ) (u : SphereSobolevH s n) :
    (c • u).toLp = c • u.toLp := rfl

/-- Additive group structure on `SphereSobolevH s n`. -/
instance instAddCommGroupSphereSobolevH (s n : ℕ) : AddCommGroup (SphereSobolevH s n) :=
  Function.Injective.addCommGroup SphereSobolevH.toLp
    (fun _ _ ↦ SphereSobolevH.ext) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `SphereSobolevH s n`. -/
instance instModuleSphereSobolevH (s n : ℕ) : Module ℝ (SphereSobolevH s n) :=
  Function.Injective.module ℝ
    { toFun := SphereSobolevH.toLp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ SphereSobolevH.ext) (fun _ _ ↦ rfl)

private def toLp2Seq (s n : ℕ) (u : SphereSobolevH s n) :
    lp (fun _ : SphereHarmonicIdx n ↦ ℝ) 2 :=
  ⟨fun idx ↦ Real.sqrt (sphereSobolevWeight s n idx.1) * sphereHarmonicCoeff n u.toLp idx, by
    refine memℓp_gen (u.summable_weight.congr fun idx ↦ ?_)
    rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs, mul_pow,
      Real.sq_sqrt (sphereSobolevWeight_pos s n idx.1).le]⟩

private def ofLp2Seq (s n : ℕ) (c : lp (fun _ : SphereHarmonicIdx n ↦ ℝ) 2) :
    SphereSobolevH s n := by
  let b := MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (n + 1))
  let cUnw : lp (fun _ : SphereHarmonicIdx n ↦ ℝ) 2 :=
    ⟨fun idx ↦ (Real.sqrt (sphereSobolevWeight s n idx.1))⁻¹ * c idx, by
      refine memℓp_gen (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun idx ↦ ?_)
        (lp2_summable_sq c))
      rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs, mul_pow, inv_pow,
        Real.sq_sqrt (sphereSobolevWeight_pos s n idx.1).le]
      have hinv := inv_le_one_of_one_le₀ (one_le_sphereSobolevWeight s n idx.1)
      nlinarith [sq_nonneg (c idx)]⟩
  refine ⟨b.repr.symm cUnw, (lp2_summable_sq c).congr fun idx ↦ ?_⟩
  have hcoeff : sphereHarmonicCoeff n (b.repr.symm cUnw) idx =
      (Real.sqrt (sphereSobolevWeight s n idx.1))⁻¹ * c idx := by
    change b.repr (b.repr.symm cUnw) idx = _; rw [b.repr.apply_symm_apply]; rfl
  rw [hcoeff, mul_pow, inv_pow, Real.sq_sqrt (sphereSobolevWeight_pos s n idx.1).le,
    ← mul_assoc, mul_inv_cancel₀ (sphereSobolevWeight_pos s n idx.1).ne', one_mul]

private def equivLp2Linear (s n : ℕ) :
    SphereSobolevH s n ≃ₗ[ℝ] lp (fun _ : SphereHarmonicIdx n ↦ ℝ) 2 where
  toFun := toLp2Seq s n
  map_add' u v := by
    ext idx; change Real.sqrt _ * sphereHarmonicCoeff n (u.toLp + v.toLp) idx = _
    rw [sphereHarmonicCoeff_add, mul_add]; rfl
  map_smul' r u := by
    ext idx
    change Real.sqrt _ * sphereHarmonicCoeff n (r • u.toLp) idx =
      r * (Real.sqrt _ * sphereHarmonicCoeff n u.toLp idx)
    rw [sphereHarmonicCoeff_smul]; ring
  invFun := ofLp2Seq s n
  left_inv u := by
    ext1; refine ext_sphereHarmonicCoeff fun idx ↦ ?_
    have hrep : sphereHarmonicCoeff n (ofLp2Seq s n (toLp2Seq s n u)).toLp idx =
        (Real.sqrt (sphereSobolevWeight s n idx.1))⁻¹ * (toLp2Seq s n u) idx := by
      dsimp [ofLp2Seq, sphereHarmonicCoeff]; rw [LinearIsometryEquiv.apply_symm_apply]; rfl
    rw [hrep]
    exact inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (sphereSobolevWeight_pos s n idx.1)).ne' _
  right_inv c := by
    ext idx
    have hrep : sphereHarmonicCoeff n (ofLp2Seq s n c).toLp idx =
        (Real.sqrt (sphereSobolevWeight s n idx.1))⁻¹ * c idx := by
      dsimp [ofLp2Seq, sphereHarmonicCoeff]; rw [LinearIsometryEquiv.apply_symm_apply]; rfl
    change Real.sqrt _ * sphereHarmonicCoeff n (ofLp2Seq s n c).toLp idx = c idx
    rw [hrep, mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (sphereSobolevWeight_pos s n idx.1)).ne']

/-- Inner-product space core on `SphereSobolevH s n` induced by weighted `ℓ²` coefficients. -/
@[instance_reducible]
def sphereSobolevCore (s n : ℕ) : InnerProductSpace.Core ℝ (SphereSobolevH s n) where
  inner u v := ⟪equivLp2Linear s n u, equivLp2Linear s n v⟫
  conj_inner_symm u v := by
    simp only [conj_trivial]; exact real_inner_comm (equivLp2Linear s n u) (equivLp2Linear s n v)
  re_inner_nonneg u := by simp only [RCLike.re_to_real]; exact real_inner_self_nonneg
  definite u hu :=
    (equivLp2Linear s n).injective <| by rw [map_zero]; exact inner_self_eq_zero.mp hu
  add_left u v w := by rw [map_add, inner_add_left]
  smul_left u v r := by simp only [conj_trivial]; rw [map_smul, inner_smul_left]; rfl

/-- Normed additive group structure on `SphereSobolevH s n`. -/
instance instNormedAddCommGroupSphereSobolevH (s n : ℕ) :
    NormedAddCommGroup (SphereSobolevH s n) :=
  { (sphereSobolevCore s n).toNormedAddCommGroup with
    toAddCommGroup := instAddCommGroupSphereSobolevH s n }

/-- Hilbert inner-product structure on `SphereSobolevH s n`. -/
instance instInnerProductSpaceSphereSobolevH (s n : ℕ) :
    InnerProductSpace ℝ (SphereSobolevH s n) :=
  InnerProductSpace.ofCore (sphereSobolevCore s n).toCore

/-- Canonical linear isometric equivalence `SphereSobolevH s n ≃ₗᵢ[ℝ] ℓ²(SphereHarmonicIdx n)`. -/
def equivLp2 (s n : ℕ) :
    SphereSobolevH s n ≃ₗᵢ[ℝ] lp (fun _ : SphereHarmonicIdx n ↦ ℝ) 2 where
  toLinearEquiv := equivLp2Linear s n
  norm_map' u := by
    have hsq : ‖u‖ ^ 2 = ‖equivLp2Linear s n u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; rfl
    nlinarith [norm_nonneg u, norm_nonneg (equivLp2Linear s n u)]

/-- Completeness of the Hilbert Sobolev space `SphereSobolevH s n`. -/
instance instCompleteSpaceSphereSobolevH (s n : ℕ) : CompleteSpace (SphereSobolevH s n) :=
  (equivLp2 s n).toIsometryEquiv.completeSpace

@[simp] theorem equivLp2_apply (s n : ℕ) (u : SphereSobolevH s n) (idx : SphereHarmonicIdx n) :
    equivLp2 s n u idx =
      Real.sqrt (sphereSobolevWeight s n idx.1) * sphereHarmonicCoeff n u.toLp idx := by rfl

@[simp] theorem sphereHarmonicCoeff_equivLp2_symm (s n : ℕ)
    (c : lp (fun _ : SphereHarmonicIdx n ↦ ℝ) 2) (idx : SphereHarmonicIdx n) :
    sphereHarmonicCoeff n ((equivLp2 s n).symm c).toLp idx =
      (Real.sqrt (sphereSobolevWeight s n idx.1))⁻¹ * c idx := by
  have h := congrArg (fun x : lp (fun _ : SphereHarmonicIdx n ↦ ℝ) 2 ↦ x idx)
    ((equivLp2 s n).apply_symm_apply c)
  rw [equivLp2_apply] at h
  rw [← h, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (sphereSobolevWeight_pos s n idx.1)).ne']

/-- Spectral series expansion for the inner product on `SphereSobolevH s n`. -/
theorem inner_def (s n : ℕ) (u v : SphereSobolevH s n) :
    ⟪u, v⟫ = ∑' idx : SphereHarmonicIdx n,
      sphereSobolevWeight s n idx.1 *
        (sphereHarmonicCoeff n u.toLp idx * sphereHarmonicCoeff n v.toLp idx) := by
  have h0 : ⟪u, v⟫ = ⟪equivLp2 s n u, equivLp2 s n v⟫ := rfl
  rw [h0, lp2_inner_eq_tsum]; refine tsum_congr fun idx ↦ ?_
  rw [equivLp2_apply, equivLp2_apply, ← mul_assoc,
    mul_right_comm (Real.sqrt _) (sphereHarmonicCoeff n u.toLp idx),
    Real.mul_self_sqrt (sphereSobolevWeight_pos s n idx.1).le, mul_assoc]

/-- Spectral series expansion for the squared norm on `SphereSobolevH s n`. -/
theorem norm_sq_eq (s n : ℕ) (u : SphereSobolevH s n) :
    ‖u‖ ^ 2 = ∑' idx : SphereHarmonicIdx n,
      sphereSobolevWeight s n idx.1 * (sphereHarmonicCoeff n u.toLp idx) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def]; exact tsum_congr fun idx ↦ by ring

/-- The `L²(Sⁿ)` norm is bounded by the `H^s(Sⁿ)` norm. -/
theorem norm_toLp_le (s n : ℕ) (u : SphereSobolevH s n) : ‖u.toLp‖ ≤ ‖u‖ := by
  have hsq : ‖u.toLp‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [← tsum_sq_sphereHarmonicCoeff n u.toLp, norm_sq_eq]
    exact (summable_sq_sphereHarmonicCoeff n u.toLp).tsum_le_tsum
      (fun idx ↦ le_mul_of_one_le_left (sq_nonneg _) (one_le_sphereSobolevWeight s n idx.1))
      u.summable_weight
  nlinarith [norm_nonneg u.toLp, norm_nonneg u]

/-- Continuous linear embedding `H^s(Sⁿ) →L[ℝ] L²(Sⁿ)` of operator norm at most `1`. -/
def toLpCLM (s n : ℕ) :
    SphereSobolevH s n →L[ℝ] Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere :=
  LinearMap.mkContinuous
    { toFun := SphereSobolevH.toLp, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun u ↦ by simpa using norm_toLp_le s n u)

@[simp] theorem toLpCLM_apply (s n : ℕ) (u : SphereSobolevH s n) : toLpCLM s n u = u.toLp := by rfl

theorem norm_toLpCLM_le (s n : ℕ) : ‖toLpCLM s n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma summable_weight_of_le {s₁ s₂ n : ℕ} (h : s₁ ≤ s₂) (u : SphereSobolevH s₂ n) :
    Summable (fun idx : SphereHarmonicIdx n ↦
      sphereSobolevWeight s₁ n idx.1 * (sphereHarmonicCoeff n u.toLp idx) ^ 2) :=
  Summable.of_nonneg_of_le
    (fun idx ↦ mul_nonneg (sphereSobolevWeight_pos s₁ n idx.1).le (sq_nonneg _))
    (fun idx ↦ mul_le_mul_of_nonneg_right (sphereSobolevWeight_mono_left h n idx.1) (sq_nonneg _))
    u.summable_weight

/-- Continuous linear inclusion `H^{s₂}(Sⁿ) →L[ℝ] H^{s₁}(Sⁿ)` for `s₁ ≤ s₂`. -/
def inclOfLe {s₁ s₂ n : ℕ} (h : s₁ ≤ s₂) : SphereSobolevH s₂ n →L[ℝ] SphereSobolevH s₁ n :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u.toLp, summable_weight_of_le h u⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun u ↦ by
      have hsq : ‖(⟨u.toLp, summable_weight_of_le h u⟩ : SphereSobolevH s₁ n)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [norm_sq_eq, norm_sq_eq]
        exact (summable_weight_of_le h u).tsum_le_tsum
          (fun idx ↦ mul_le_mul_of_nonneg_right (sphereSobolevWeight_mono_left h n idx.1)
            (sq_nonneg _)) u.summable_weight
      change ‖(⟨u.toLp, summable_weight_of_le h u⟩ : SphereSobolevH s₁ n)‖ ≤ 1 * ‖u‖
      rw [one_mul]
      nlinarith [norm_nonneg (⟨u.toLp, summable_weight_of_le h u⟩ : SphereSobolevH s₁ n),
        norm_nonneg u])

@[simp] theorem toLp_inclOfLe {s₁ s₂ n : ℕ} (h : s₁ ≤ s₂) (u : SphereSobolevH s₂ n) :
    (inclOfLe h u).toLp = u.toLp := by rfl

theorem norm_inclOfLe_le {s₁ s₂ n : ℕ} (h : s₁ ≤ s₂) (u : SphereSobolevH s₂ n) :
    ‖inclOfLe h u‖ ≤ ‖u‖ :=
  ((inclOfLe h).le_opNorm u).trans
    (mul_le_of_le_one_left (norm_nonneg u) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

private lemma sphereHarmonicCoeff_eq_zero_of_mem_of_ne {n d : ℕ}
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere}
    (hf : f ∈ MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) d)
    {idx : SphereHarmonicIdx n} (hne : idx.1 ≠ d) :
    sphereHarmonicCoeff n f idx = 0 := by
  rw [sphereHarmonicCoeff_eq_inner]
  have hb := MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin (n + 1)) idx
  exact MvPolynomial.orthogonalFamily_sphericalHarmonicToSphereLpSubmodule hne ⟨_, hb⟩ ⟨f, hf⟩

/-- Embedding of a pure-degree spherical harmonic `Y ∈ H_d(Sⁿ)` into `SphereSobolevH s n`. -/
def ofHarmonic (s n d : ℕ)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 1)) d) : SphereSobolevH s n where
  toLp := ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ Y.val
  summable_weight := by
    let f := ContinuousMap.toLp 2
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ Y.val
    refine ((summable_sq_sphereHarmonicCoeff n f).mul_left (sphereSobolevWeight s n d)).congr
      fun idx ↦ ?_
    by_cases h : idx.1 = d
    · rw [h]
    · have hc : sphereHarmonicCoeff n f idx = 0 :=
        sphereHarmonicCoeff_eq_zero_of_mem_of_ne ⟨Y.val, Y.property, rfl⟩ h
      change sphereSobolevWeight s n d * (sphereHarmonicCoeff n f idx) ^ 2 =
        sphereSobolevWeight s n idx.1 * (sphereHarmonicCoeff n f idx) ^ 2
      rw [hc]; ring

@[simp] theorem toLp_ofHarmonic (s n d : ℕ)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 1)) d) :
    (ofHarmonic s n d Y).toLp =
      ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n +
          1)))).toSphere ℝ Y.val := by
  rfl

theorem norm_sq_ofHarmonic (s n d : ℕ)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 1)) d) :
    ‖ofHarmonic s n d Y‖ ^ 2 = sphereSobolevWeight s n d * ‖(ofHarmonic s n d Y).toLp‖ ^ 2 := by
  rw [norm_sq_eq, ← tsum_sq_sphereHarmonicCoeff n (ofHarmonic s n d Y).toLp, ← tsum_mul_left]
  refine tsum_congr fun idx ↦ ?_
  by_cases h : idx.1 = d
  · rw [h]
  · have hc : sphereHarmonicCoeff n (ofHarmonic s n d Y).toLp idx = 0 :=
      sphereHarmonicCoeff_eq_zero_of_mem_of_ne ⟨Y.val, Y.property, rfl⟩ h
    rw [hc]; ring

private lemma const_mem_sphericalHarmonicSubmodule_zero (n : ℕ) (c : ℝ) :
    ContinuousMap.const (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) c ∈
      MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 1)) 0 := by
  have hconst : ContinuousMap.const (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) c =
      c • MvPolynomial.sphereEval (1 : MvPolynomial (Fin (n + 1)) ℝ) := by ext x; simp
  rw [hconst]
  exact Submodule.smul_mem _ c MvPolynomial.sphereEval_one_mem_sphericalHarmonicSubmodule_zero

/-- Constant function `c` on `Sⁿ` viewed as an element of `SphereSobolevH s n`. -/
def ofConst (s n : ℕ) (c : ℝ) : SphereSobolevH s n where
  toLp := ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ
    (ContinuousMap.const _ c)
  summable_weight :=
    (ofHarmonic s n 0 ⟨_, const_mem_sphericalHarmonicSubmodule_zero n c⟩).summable_weight

@[simp] theorem toLp_ofConst (s n : ℕ) (c : ℝ) :
    (ofConst s n c).toLp =
      ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ
        (ContinuousMap.const _ c) := by rfl

theorem sphereHarmonicCoeff_ofConst_of_ne_zero (s n : ℕ) (c : ℝ) {idx : SphereHarmonicIdx n}
    (h : idx.1 ≠ 0) : sphereHarmonicCoeff n (ofConst s n c).toLp idx = 0 :=
  sphereHarmonicCoeff_eq_zero_of_mem_of_ne
    ⟨_, const_mem_sphericalHarmonicSubmodule_zero n c, rfl⟩ h

private lemma inner_toLp_toSphere_eq_integral (n : ℕ)
    (f g : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)) :
    ⟪ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ f,
      ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ g⟫ =
      ∫ x, f x * g x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  let σ_n := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp (p := 2) (𝕜 := ℝ) σ_n,
    g.coeFn_toLp (p := 2) (𝕜 := ℝ) σ_n] with x hx₁ hx₂
  change RCLike.re ⟪(ContinuousMap.toLp 2 σ_n ℝ f) x,
    (ContinuousMap.toLp 2 σ_n ℝ g) x⟫ = f x * g x
  rw [hx₁, hx₂]; simp [mul_comm]

theorem norm_toLp_ofConst_sq (s n : ℕ) (c : ℝ) :
    ‖(ofConst s n c).toLp‖ ^ 2 = c ^ 2 * TauCeti.roundSphereVolume n := by
  rw [← real_inner_self_eq_norm_sq, toLp_ofConst, inner_toLp_toSphere_eq_integral]
  simp only [ContinuousMap.const_apply, integral_const, smul_eq_mul,
    TauCeti.Sobolev.toSphere_real_univ_eq_roundSphereVolume]; ring

private def iterNegLaplaceBeltrami (n : ℕ) :
    ℕ → (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) →
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
  | 0, v => v
  | k + 1, v =>
      have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      iterNegLaplaceBeltrami n k (fun x ↦ -TauCeti.Manifold.laplaceBeltrami (𝓡 n) v x)

private lemma contMDiff_iterNegLaplaceBeltrami (k n : ℕ)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) (2 * k : ℕ) v) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 0 (iterNegLaplaceBeltrami n k v) := by
  induction k generalizing v with
  | zero => simpa [iterNegLaplaceBeltrami] using hv
  | succ k ih =>
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have hv' : ContMDiff (𝓡 n) 𝓘(ℝ) ((2 * k : ℕ) + 2) v := by convert hv using 1; norm_cast
    exact ih (TauCeti.Manifold.contMDiff_laplaceBeltrami (m := ω) (k := ω) le_top le_top hv').neg

private lemma sphereHarmonicCoeff_iterNegLaplaceBeltrami (k n : ℕ)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) (2 * k : ℕ) v) (idx : SphereHarmonicIdx n) :
    sphereHarmonicCoeff n
        (ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ
          ⟨iterNegLaplaceBeltrami n k v, (contMDiff_iterNegLaplaceBeltrami k n hv).continuous⟩)
        idx =
      ((idx.1 : ℝ) * ((idx.1 : ℝ) + (n : ℝ) - 1)) ^ k *
        sphereHarmonicCoeff n
          (ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ
            ⟨v, hv.continuous⟩) idx := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rcases MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin (n + 1)) idx with
    ⟨Y, hY, hYeq⟩
  have hcoeff_int (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)) :
      sphereHarmonicCoeff n
          (ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ f)
          idx =
        ∫ x, Y x * f x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
    rw [sphereHarmonicCoeff_eq_inner, ← hYeq]
    exact inner_toLp_toSphere_eq_integral n Y f
  rw [hcoeff_int, hcoeff_int]
  suffices hstep : ∀ (j : ℕ) {w : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ},
      ContMDiff (𝓡 n) 𝓘(ℝ) (2 * j : ℕ) w →
      (∫ x, Y x * iterNegLaplaceBeltrami n j w x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) =
        ((idx.1 : ℝ) * ((idx.1 : ℝ) + (n : ℝ) - 1)) ^ j *
          ∫ x, Y x * w x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere from
    hstep k hv
  intro j; induction j with
  | zero => intro w _; simp [iterNegLaplaceBeltrami]
  | succ j ih =>
    intro w hw
    have hw2 : ContMDiff (𝓡 n) 𝓘(ℝ) ((2 * j : ℕ) + 2) w := by convert hw using 1; norm_cast
    have hw_two : ContMDiff (𝓡 n) 𝓘(ℝ) 2 w :=
      hw2.of_le (by exact_mod_cast Nat.le_add_left 2 (2 * j))
    have hlap := TauCeti.Manifold.contMDiff_laplaceBeltrami (m := ω) (k := ω) le_top le_top hw2
    change ∫ x, Y x * iterNegLaplaceBeltrami n j
        (fun y ↦ -TauCeti.Manifold.laplaceBeltrami (𝓡 n) w y) x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere = _
    rw [ih hlap.neg]
    have hY2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 Y :=
      (MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule hY).of_le (by simp)
    have hibp := TauCeti.Manifold.integral_mul_laplaceBeltrami_right_eq_left
      hY2 (.of_compactSpace _) hw_two
    rw [TauCeti.riemannianVolume_sphere_eq_toSphere] at hibp
    have h1 : (∫ x, Y x * (-TauCeti.Manifold.laplaceBeltrami (𝓡 n) w x)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) =
        -∫ x, Y x * TauCeti.Manifold.laplaceBeltrami (𝓡 n) w x
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
      simp_rw [mul_neg, integral_neg]
    have h2 : (fun x ↦ -(TauCeti.Manifold.laplaceBeltrami (𝓡 n) Y x * w x)) =
        fun x ↦ ((idx.1 : ℝ) * ((idx.1 : ℝ) + (n : ℝ) - 1)) * (Y x * w x) := by
      ext x; rw [MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule hY x]; ring
    rw [h1, hibp, ← integral_neg, h2, integral_const_mul, pow_succ]; ring

/-- Every `C^{2k}` function on `Sⁿ` defines an element of `SphereSobolevH (2 * k) n`. -/
def ofContMDiff (k n : ℕ) {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) (2 * k : ℕ) v) : SphereSobolevH (2 * k) n where
  toLp := ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ
    ⟨v, hv.continuous⟩
  summable_weight := by
    let σ_n := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
    let fv := ContinuousMap.toLp 2 σ_n ℝ ⟨v, hv.continuous⟩
    let fw := ContinuousMap.toLp 2 σ_n ℝ
      ⟨iterNegLaplaceBeltrami n k v, (contMDiff_iterNegLaplaceBeltrami k n hv).continuous⟩
    refine Summable.of_nonneg_of_le
      (fun idx ↦ mul_nonneg (sphereSobolevWeight_pos (2 * k) n idx.1).le (sq_nonneg _))
      (fun idx ↦ ?_)
      (((summable_sq_sphereHarmonicCoeff n fv).add
        (summable_sq_sphereHarmonicCoeff n fw)).mul_left ((4 : ℝ) ^ k))
    set lam : ℝ := (idx.1 : ℝ) * ((idx.1 : ℝ) + (n : ℝ) - 1)
    have hlam : 0 ≤ lam := mul_add_sub_one_nonneg n idx.1
    have hbase : (1 + lam) ^ 2 ≤ 4 * max 1 (lam ^ 2) := by
      rcases le_total lam 1 with hle | hge
      · exact (by nlinarith : (1 + lam) ^ 2 ≤ 4 * 1).trans
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
      · exact (by nlinarith : (1 + lam) ^ 2 ≤ 4 * lam ^ 2).trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    have hmax : (max 1 (lam ^ 2)) ^ k ≤ 1 + (lam ^ k) ^ 2 := by
      rcases max_choice 1 (lam ^ 2) with hm | hm <;> rw [hm]
      · simp [sq_nonneg (lam ^ k)]
      · rw [← pow_mul, mul_comm 2 k, pow_mul]; linarith
    have hpow : (1 + lam) ^ (2 * k) ≤ (4 : ℝ) ^ k * (1 + (lam ^ k) ^ 2) := by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hbase k).trans
        ((mul_pow 4 _ k).le.trans (mul_le_mul_of_nonneg_left hmax (by positivity)))
    have hfw := sphereHarmonicCoeff_iterNegLaplaceBeltrami k n hv idx
    exact (mul_le_mul_of_nonneg_right hpow (sq_nonneg _)).trans_eq (by rw [hfw]; ring)

@[simp] theorem toLp_ofContMDiff (k n : ℕ) {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) (2 * k : ℕ) v) :
    (ofContMDiff k n hv).toLp =
      ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ
        ⟨v, hv.continuous⟩ := by rfl

/-- Every smooth (`C^∞`) function on `Sⁿ` defines an element of `SphereSobolevH s n` for all `s`. -/
def ofSmooth (s n : ℕ) {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) : SphereSobolevH s n :=
  inclOfLe (Nat.le_mul_of_pos_left s zero_lt_two)
    (ofContMDiff s n (hv.of_le (WithTop.coe_le_coe.mpr le_top)))

@[simp] theorem toLp_ofSmooth (s n : ℕ) {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) :
    (ofSmooth s n hv).toLp =
      ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ
        ⟨v, hv.continuous⟩ := by
  rw [ofSmooth, toLp_inclOfLe, toLp_ofContMDiff]

/-! ### Section 2: Spectral GJMS form, Gårding coercivity, and weak sequential compactness -/

/-- Spectral multiplier of the `2m`-th order spherical GJMS operator on degree-`d` harmonics:
`∏_{i = 0}^{m - 1} (d (d + n - 1) - (i + n / 2) (i - n / 2 + 1))`. -/
def gjmsSpectralWeight (m n d : ℕ) : ℝ :=
  ∏ i ∈ Finset.range m,
    ((d : ℝ) * ((d : ℝ) + (n : ℝ) - 1) - ((i : ℝ) + (n : ℝ) / 2) * ((i : ℝ) - (n : ℝ) / 2 + 1))

theorem gjmsSpectralWeight_def (m n d : ℕ) :
    gjmsSpectralWeight m n d =
      ∏ i ∈ Finset.range m,
        ((d : ℝ) * ((d : ℝ) + (n : ℝ) - 1) -
          ((i : ℝ) + (n : ℝ) / 2) * ((i : ℝ) - (n : ℝ) / 2 + 1)) := by rfl

@[simp] theorem gjmsSpectralWeight_zero_left (n d : ℕ) : gjmsSpectralWeight 0 n d = 1 := by
  rw [gjmsSpectralWeight_def]; simp

theorem gjmsSpectralWeight_succ_left (m n d : ℕ) :
    gjmsSpectralWeight (m + 1) n d =
      gjmsSpectralWeight m n d *
        ((d : ℝ) * ((d : ℝ) + (n : ℝ) - 1) -
          ((m : ℝ) + (n : ℝ) / 2) * ((m : ℝ) - (n : ℝ) / 2 + 1)) := by
  rw [gjmsSpectralWeight_def, gjmsSpectralWeight_def, Finset.prod_range_succ]

theorem gjmsSpectralWeight_eq_prod_linear (m n d : ℕ) :
    gjmsSpectralWeight m n d =
      ∏ i ∈ Finset.range m,
        (((d : ℝ) + (n : ℝ) / 2 + (i : ℝ)) * ((d : ℝ) + (n : ℝ) / 2 - 1 - (i : ℝ))) := by
  rw [gjmsSpectralWeight_def]; exact Finset.prod_congr rfl fun i _ ↦ by ring

private lemma half_odd_add_int_ne_zero {n : ℕ} (hodd : Odd n) (z : ℤ) :
    (n : ℝ) / 2 + (z : ℝ) ≠ 0 := by
  rcases hodd with ⟨q, rfl⟩; intro h
  have h2 : (2 * ((q : ℤ) + z) + 1 : ℤ) = (0 : ℤ) := by
    have hreal : ((2 * ((q : ℤ) + z) + 1 : ℤ) : ℝ) = 0 := by
      push_cast
      have hcast : ((2 * q + 1 : ℕ) : ℝ) = 2 * (q : ℝ) + 1 := by push_cast; ring
      rw [hcast] at h; linarith
    exact_mod_cast hreal
  omega

/-- In odd dimensions `n`, `gjmsSpectralWeight m n d` agrees with Branson's Gamma-ratio multiplier
`TauCeti.Sobolev.gjmsEigenvalue n (m : ℝ) d = Γ(d + n/2 + m) / Γ(d + n/2 - m)`. -/
theorem gjmsSpectralWeight_eq_gjmsEigenvalue (m : ℕ) {n : ℕ} (hodd : Odd n) (d : ℕ) :
    gjmsSpectralWeight m n d = TauCeti.Sobolev.gjmsEigenvalue n (m : ℝ) d := by
  rw [TauCeti.Sobolev.gjmsEigenvalue_def]
  induction m with
  | zero =>
    simp only [gjmsSpectralWeight_zero_left, Nat.cast_zero, add_zero, sub_zero]
    have hne : Real.Gamma ((d : ℝ) + (n : ℝ) / 2) ≠ 0 := by
      refine Real.Gamma_ne_zero fun k ↦ ?_
      have h := half_odd_add_int_ne_zero hodd ((d : ℤ) + (k : ℤ))
      intro heq; apply h; push_cast; linarith
    exact (div_self hne).symm
  | succ m ih =>
    rw [gjmsSpectralWeight_succ_left, ih,
      show (d : ℝ) * ((d : ℝ) + (n : ℝ) - 1) -
        ((m : ℝ) + (n : ℝ) / 2) * ((m : ℝ) - (n : ℝ) / 2 + 1) =
        ((d : ℝ) + (n : ℝ) / 2 + (m : ℝ)) * ((d : ℝ) + (n : ℝ) / 2 - 1 - (m : ℝ)) by ring]
    have htop_ne : (d : ℝ) + (n : ℝ) / 2 + (m : ℝ) ≠ 0 := by
      have h := half_odd_add_int_ne_zero hodd ((d : ℤ) + (m : ℤ))
      intro heq; apply h; push_cast; linarith
    have hbot_ne : (d : ℝ) + (n : ℝ) / 2 - 1 - (m : ℝ) ≠ 0 := by
      have h := half_odd_add_int_ne_zero hodd ((d : ℤ) - 1 - (m : ℤ))
      intro heq; apply h; push_cast; linarith
    have hg_top : Real.Gamma ((d : ℝ) + (n : ℝ) / 2 + ((m + 1 : ℕ) : ℝ)) =
        ((d : ℝ) + (n : ℝ) / 2 + (m : ℝ)) * Real.Gamma ((d : ℝ) + (n : ℝ) / 2 + (m : ℝ)) := by
      rw [show (d : ℝ) + (n : ℝ) / 2 + ((m + 1 : ℕ) : ℝ) =
        ((d : ℝ) + (n : ℝ) / 2 + (m : ℝ)) + 1 by push_cast; ring]
      exact Real.Gamma_add_one htop_ne
    have hg_bot : Real.Gamma ((d : ℝ) + (n : ℝ) / 2 - (m : ℝ)) =
        ((d : ℝ) + (n : ℝ) / 2 - 1 - (m : ℝ)) *
          Real.Gamma ((d : ℝ) + (n : ℝ) / 2 - ((m + 1 : ℕ) : ℝ)) := by
      rw [show (d : ℝ) + (n : ℝ) / 2 - (m : ℝ) =
        ((d : ℝ) + (n : ℝ) / 2 - ((m + 1 : ℕ) : ℝ)) + 1 by push_cast; ring]
      have hsub : (d : ℝ) + (n : ℝ) / 2 - ((m + 1 : ℕ) : ℝ) =
          (d : ℝ) + (n : ℝ) / 2 - 1 - (m : ℝ) := by push_cast; ring
      rw [Real.Gamma_add_one (hsub ▸ hbot_ne), hsub]
    rw [hg_top, hg_bot, div_mul_eq_mul_div, ← mul_assoc,
      mul_comm _ (Real.Gamma ((d : ℝ) + (n : ℝ) / 2 - ((m + 1 : ℕ) : ℝ))),
      mul_div_mul_right _ _ hbot_ne, mul_comm]

/-- Polynomial upper bound `|gjmsSpectralWeight m n d| ≤ C * sphereSobolevWeight m n d`. -/
theorem abs_gjmsSpectralWeight_le_mul_weight (m n : ℕ) :
    ∃ C > 0, ∀ d : ℕ, |gjmsSpectralWeight m n d| ≤ C * sphereSobolevWeight m n d := by
  let α : ℕ → ℝ := fun i ↦ |((i : ℝ) + (n : ℝ) / 2) * ((i : ℝ) - (n : ℝ) / 2 + 1)|
  refine ⟨∏ i ∈ Finset.range m, (1 + α i), Finset.prod_pos fun i _ ↦ by positivity, fun d ↦ ?_⟩
  rw [gjmsSpectralWeight_def, sphereSobolevWeight_def, Finset.abs_prod,
    show (1 + (d : ℝ) * ((d : ℝ) + (n : ℝ) - 1)) ^ m =
      ∏ _i ∈ Finset.range m, (1 + (d : ℝ) * ((d : ℝ) + (n : ℝ) - 1)) by simp,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
  set lam : ℝ := (d : ℝ) * ((d : ℝ) + (n : ℝ) - 1)
  have hlam : 0 ≤ lam := mul_add_sub_one_nonneg n d
  have hα : 0 ≤ α i := abs_nonneg _
  have htri : |lam - ((i : ℝ) + (n : ℝ) / 2) * ((i : ℝ) - (n : ℝ) / 2 + 1)| ≤ lam + α i := by
    refine (abs_sub _ _).trans ?_; rw [abs_of_nonneg hlam]
  exact htri.trans (by nlinarith)

/-- Summability of the spectral GJMS bilinear series for `u, v : SphereSobolevH m n`. -/
theorem summable_gjmsSpectralForm (m n : ℕ) (u v : SphereSobolevH m n) :
    Summable (fun idx : SphereHarmonicIdx n ↦
      gjmsSpectralWeight m n idx.1 *
        (sphereHarmonicCoeff n u.toLp idx * sphereHarmonicCoeff n v.toLp idx)) := by
  obtain ⟨C, hC, hbound⟩ := abs_gjmsSpectralWeight_le_mul_weight m n
  refine Summable.of_norm_bounded
    ((u.summable_weight.add v.summable_weight).mul_left (C / 2)) fun idx ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hab : |sphereHarmonicCoeff n u.toLp idx| * |sphereHarmonicCoeff n v.toLp idx| ≤
      ((sphereHarmonicCoeff n u.toLp idx) ^ 2 + (sphereHarmonicCoeff n v.toLp idx) ^ 2) / 2 := by
    nlinarith [sq_abs (sphereHarmonicCoeff n u.toLp idx),
      sq_abs (sphereHarmonicCoeff n v.toLp idx),
      sq_nonneg (|sphereHarmonicCoeff n u.toLp idx| - |sphereHarmonicCoeff n v.toLp idx|)]
  have hwpos := sphereSobolevWeight_pos m n idx.1
  exact (mul_le_mul (hbound idx.1) hab (by positivity) (by positivity)).trans_eq (by ring)

/-- Spectral bilinear form of the `2m`-th order GJMS operator `P_{2m}` on `SphereSobolevH m n`. -/
def gjmsSpectralForm (m n : ℕ) (u v : SphereSobolevH m n) : ℝ :=
  ∑' idx : SphereHarmonicIdx n,
    gjmsSpectralWeight m n idx.1 *
      (sphereHarmonicCoeff n u.toLp idx * sphereHarmonicCoeff n v.toLp idx)

theorem gjmsSpectralForm_def (m n : ℕ) (u v : SphereSobolevH m n) :
    gjmsSpectralForm m n u v =
      ∑' idx : SphereHarmonicIdx n,
        gjmsSpectralWeight m n idx.1 *
          (sphereHarmonicCoeff n u.toLp idx * sphereHarmonicCoeff n v.toLp idx) := by rfl

/-- Spectral quadratic energy `E_{2m}(u) = gjmsSpectralForm m n u u` on `SphereSobolevH m n`. -/
def gjmsSpectralEnergy (m n : ℕ) (u : SphereSobolevH m n) : ℝ := gjmsSpectralForm m n u u

theorem gjmsSpectralEnergy_def (m n : ℕ) (u : SphereSobolevH m n) :
    gjmsSpectralEnergy m n u = gjmsSpectralForm m n u u := by rfl

theorem gjmsSpectralEnergy_eq_tsum (m n : ℕ) (u : SphereSobolevH m n) :
    gjmsSpectralEnergy m n u =
      ∑' idx : SphereHarmonicIdx n,
        gjmsSpectralWeight m n idx.1 * (sphereHarmonicCoeff n u.toLp idx) ^ 2 := by
  rw [gjmsSpectralEnergy_def, gjmsSpectralForm_def]; exact tsum_congr fun idx ↦ by ring

theorem summable_gjmsSpectralEnergy (m n : ℕ) (u : SphereSobolevH m n) :
    Summable (fun idx : SphereHarmonicIdx n ↦
      gjmsSpectralWeight m n idx.1 * (sphereHarmonicCoeff n u.toLp idx) ^ 2) :=
  (summable_gjmsSpectralForm m n u u).congr fun idx ↦ by ring

/-- Symmetry of `gjmsSpectralForm`. -/
theorem gjmsSpectralForm_comm (m n : ℕ) (u v : SphereSobolevH m n) :
    gjmsSpectralForm m n u v = gjmsSpectralForm m n v u := by
  rw [gjmsSpectralForm_def, gjmsSpectralForm_def]; exact tsum_congr fun idx ↦ by ring

@[simp] theorem gjmsSpectralForm_zero_left (m n : ℕ) (v : SphereSobolevH m n) :
    gjmsSpectralForm m n 0 v = 0 := by simp [gjmsSpectralForm_def]

@[simp] theorem gjmsSpectralForm_zero_right (m n : ℕ) (u : SphereSobolevH m n) :
    gjmsSpectralForm m n u 0 = 0 := by simp [gjmsSpectralForm_def]

theorem gjmsSpectralForm_add_left (m n : ℕ) (u₁ u₂ v : SphereSobolevH m n) :
    gjmsSpectralForm m n (u₁ + u₂) v =
      gjmsSpectralForm m n u₁ v + gjmsSpectralForm m n u₂ v := by
  rw [gjmsSpectralForm_def, gjmsSpectralForm_def, gjmsSpectralForm_def,
    ← (summable_gjmsSpectralForm m n u₁ v).tsum_add (summable_gjmsSpectralForm m n u₂ v)]
  exact tsum_congr fun idx ↦ by simp only [SphereSobolevH.add_toLp, sphereHarmonicCoeff_add]; ring

theorem gjmsSpectralForm_add_right (m n : ℕ) (u v₁ v₂ : SphereSobolevH m n) :
    gjmsSpectralForm m n u (v₁ + v₂) =
      gjmsSpectralForm m n u v₁ + gjmsSpectralForm m n u v₂ := by
  rw [gjmsSpectralForm_comm, gjmsSpectralForm_add_left,
    gjmsSpectralForm_comm m n v₁ u, gjmsSpectralForm_comm m n v₂ u]

theorem gjmsSpectralForm_smul_left (m n : ℕ) (c : ℝ) (u v : SphereSobolevH m n) :
    gjmsSpectralForm m n (c • u) v = c * gjmsSpectralForm m n u v := by
  rw [gjmsSpectralForm_def, gjmsSpectralForm_def, ← tsum_mul_left]
  exact tsum_congr fun idx ↦ by simp only [SphereSobolevH.smul_toLp, sphereHarmonicCoeff_smul]; ring

theorem gjmsSpectralForm_smul_right (m n : ℕ) (c : ℝ) (u v : SphereSobolevH m n) :
    gjmsSpectralForm m n u (c • v) = c * gjmsSpectralForm m n u v := by
  rw [gjmsSpectralForm_comm, gjmsSpectralForm_smul_left, gjmsSpectralForm_comm]

@[simp] theorem gjmsSpectralEnergy_zero (m n : ℕ) : gjmsSpectralEnergy m n 0 = 0 := by
  simp [gjmsSpectralEnergy_def]

theorem gjmsSpectralEnergy_smul (m n : ℕ) (c : ℝ) (u : SphereSobolevH m n) :
    gjmsSpectralEnergy m n (c • u) = c ^ 2 * gjmsSpectralEnergy m n u := by
  rw [gjmsSpectralEnergy_def, gjmsSpectralForm_smul_left, gjmsSpectralForm_smul_right,
    gjmsSpectralEnergy_def]; ring

@[simp] theorem gjmsSpectralEnergy_neg (m n : ℕ) (u : SphereSobolevH m n) :
    gjmsSpectralEnergy m n (-u) = gjmsSpectralEnergy m n u := by
  rw [← neg_one_smul ℝ u, gjmsSpectralEnergy_smul]; norm_num

theorem gjmsSpectralEnergy_add (m n : ℕ) (u v : SphereSobolevH m n) :
    gjmsSpectralEnergy m n (u + v) =
      gjmsSpectralEnergy m n u + 2 * gjmsSpectralForm m n u v + gjmsSpectralEnergy m n v := by
  simp only [gjmsSpectralEnergy_def, gjmsSpectralForm_add_left, gjmsSpectralForm_add_right,
    gjmsSpectralForm_comm m n v u]; ring

/-- Spectral GJMS energy of a pure-degree spherical harmonic `Y ∈ H_d(Sⁿ)`. -/
theorem gjmsSpectralEnergy_ofHarmonic (m n d : ℕ)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 1)) d) :
    gjmsSpectralEnergy m n (ofHarmonic m n d Y) =
      gjmsSpectralWeight m n d * ‖(ofHarmonic m n d Y).toLp‖ ^ 2 := by
  rw [gjmsSpectralEnergy_eq_tsum, ← tsum_sq_sphereHarmonicCoeff n (ofHarmonic m n d Y).toLp,
    ← tsum_mul_left]
  refine tsum_congr fun idx ↦ ?_
  by_cases h : idx.1 = d
  · rw [h]
  · have hc : sphereHarmonicCoeff n (ofHarmonic m n d Y).toLp idx = 0 :=
      sphereHarmonicCoeff_eq_zero_of_mem_of_ne ⟨Y.val, Y.property, rfl⟩ h
    rw [hc]; ring

/-- Spectral GJMS energy of a constant function `c` on `Sⁿ`:
`gjmsSpectralEnergy m n (ofConst m n c) = gjmsSpectralWeight m n 0 * c ^ 2 * |Sⁿ|`. -/
theorem gjmsSpectralEnergy_ofConst (m n : ℕ) (c : ℝ) :
    gjmsSpectralEnergy m n (ofConst m n c) =
      gjmsSpectralWeight m n 0 * c ^ 2 * TauCeti.roundSphereVolume n := by
  rw [gjmsSpectralEnergy_eq_tsum, mul_assoc, ← norm_toLp_ofConst_sq m n c,
    ← tsum_sq_sphereHarmonicCoeff n (ofConst m n c).toLp, ← tsum_mul_left]
  refine tsum_congr fun idx ↦ ?_
  by_cases h : idx.1 = 0
  · rw [h]
  · rw [sphereHarmonicCoeff_ofConst_of_ne_zero m n c h]; ring

private lemma exists_high_degree_gjmsSpectralWeight_ge (m n : ℕ) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      (1 / 2 : ℝ) ^ m * sphereSobolevWeight m n d ≤ gjmsSpectralWeight m n d := by
  let β : ℕ → ℝ := fun i ↦ |((i : ℝ) + (n : ℝ) / 2) * ((i : ℝ) - (n : ℝ) / 2 + 1)|
  let B : ℝ := 1 + 2 * ∑ i ∈ Finset.range m, β i
  refine ⟨max 2 (Nat.ceil B), fun d hd ↦ ?_⟩
  have hd2 : 2 ≤ d := (le_max_left _ _).trans hd
  have hdB : B ≤ (d : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast (le_max_right _ _).trans hd)
  rw [sphereSobolevWeight_def, gjmsSpectralWeight_def, ← mul_pow,
    show ((1 / 2 : ℝ) * (1 + (d : ℝ) * ((d : ℝ) + (n : ℝ) - 1))) ^ m =
      ∏ _i ∈ Finset.range m, ((1 / 2 : ℝ) * (1 + (d : ℝ) * ((d : ℝ) + (n : ℝ) - 1))) by simp]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by have := mul_add_sub_one_nonneg n d; positivity)
    fun i hi ↦ ?_
  have hβi := Finset.single_le_sum (f := β) (fun _ _ ↦ abs_nonneg _) hi
  have hd2' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have hlam : (d : ℝ) ≤ (d : ℝ) * ((d : ℝ) + (n : ℝ) - 1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hcur := le_abs_self (((i : ℝ) + (n : ℝ) / 2) * ((i : ℝ) - (n : ℝ) / 2 + 1))
  linarith

/-- **Gårding coercivity** for `gjmsSpectralEnergy`: there exist `c₁ > 0` and `c₂ ≥ 0` such that
`c₁ * ‖u‖ ^ 2 - c₂ * ‖u.toLp‖ ^ 2 ≤ gjmsSpectralEnergy m n u` for every `u ∈ H^m(Sⁿ)`. -/
theorem garding_coercivity (m n : ℕ) :
    ∃ c₁ > 0, ∃ c₂ ≥ 0, ∀ u : SphereSobolevH m n,
      c₁ * ‖u‖ ^ 2 - c₂ * ‖u.toLp‖ ^ 2 ≤ gjmsSpectralEnergy m n u := by
  obtain ⟨d₀, hd₀⟩ := exists_high_degree_gjmsSpectralWeight_ge m n
  let c₁ : ℝ := (1 / 2 : ℝ) ^ m
  let c₂ : ℝ := ∑ d ∈ Finset.range d₀,
    |c₁ * sphereSobolevWeight m n d - gjmsSpectralWeight m n d|
  refine ⟨c₁, by positivity, c₂, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun u ↦ ?_⟩
  have hpt (d : ℕ) : c₁ * sphereSobolevWeight m n d - c₂ ≤ gjmsSpectralWeight m n d := by
    by_cases hd : d₀ ≤ d
    · linarith [hd₀ d hd, (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _ : 0 ≤ c₂)]
    · push Not at hd
      have hle : |c₁ * sphereSobolevWeight m n d - gjmsSpectralWeight m n d| ≤ c₂ :=
        Finset.single_le_sum
          (f := fun k ↦ |c₁ * sphereSobolevWeight m n k - gjmsSpectralWeight m n k|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hd)
      linarith [le_abs_self (c₁ * sphereSobolevWeight m n d - gjmsSpectralWeight m n d)]
  rw [norm_sq_eq, ← tsum_sq_sphereHarmonicCoeff n u.toLp, gjmsSpectralEnergy_eq_tsum,
    ← tsum_mul_left, ← tsum_mul_left,
    ← (u.summable_weight.mul_left c₁).tsum_sub
      ((summable_sq_sphereHarmonicCoeff n u.toLp).mul_left c₂)]
  refine ((u.summable_weight.mul_left c₁).sub
    ((summable_sq_sphereHarmonicCoeff n u.toLp).mul_left c₂)).tsum_le_tsum (fun idx ↦ ?_)
    (summable_gjmsSpectralEnergy m n u)
  exact (mul_le_mul_of_nonneg_right (hpt idx.1) (sq_nonneg _)).trans_eq' (by ring)

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Weak sequential compactness** of norm-bounded sequences in `SphereSobolevH s n`: every
sequence with `∀ k, ‖u k‖ ≤ M` admits a strictly increasing subsequence converging coordinatewise
and weakly in `SphereSobolevH s n` to a limit `u_lim` with `‖u_lim‖ ≤ M`. -/
theorem exists_weak_subseq_of_bounded {s n : ℕ} {M : ℝ} (u : ℕ → SphereSobolevH s n)
    (hu : ∀ k : ℕ, ‖u k‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (u_lim : SphereSobolevH s n),
      StrictMono φ ∧
      (∀ idx : SphereHarmonicIdx n,
        Tendsto (fun k ↦ sphereHarmonicCoeff n (u (φ k)).toLp idx) atTop
          (𝓝 (sphereHarmonicCoeff n u_lim.toLp idx))) ∧
      (∀ w : SphereSobolevH s n,
        Tendsto (fun k ↦ ⟪u (φ k), w⟫) atTop (𝓝 ⟪u_lim, w⟫)) ∧
      ‖u_lim‖ ≤ M := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (u 0)) (hu 0)
  let x : ℕ → lp (fun _ : SphereHarmonicIdx n ↦ ℝ) 2 := fun k ↦ equivLp2 s n (u k)
  have hx_norm (k : ℕ) : ‖x k‖ ≤ M := (equivLp2 s n).norm_map (u k) |>.trans_le (hu k)
  have hx_coord (k : ℕ) (idx : SphereHarmonicIdx n) : |x k idx| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (x k) idx).trans (hx_norm k)
  let y : ℕ → (SphereHarmonicIdx n → Set.Icc (-M) M) := fun k idx ↦
    ⟨x k idx, neg_le_of_abs_le (hx_coord k idx), le_of_abs_le (hx_coord k idx)⟩
  obtain ⟨y_lim, φ, hφ, hy_tend⟩ := SeqCompactSpace.tendsto_subseq y
  have hx_tend (idx : SphereHarmonicIdx n) :
      Tendsto (fun k ↦ x (φ k) idx) atTop (𝓝 (y_lim idx : ℝ)) :=
    continuous_subtypeVal.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hy_tend idx)
  have hfin_bound (F : Finset (SphereHarmonicIdx n)) :
      ∑ idx ∈ F, ‖(y_lim idx : ℝ)‖ ^ (2 : ℝ≥0∞).toReal ≤ M ^ 2 := by
    refine le_of_tendsto (tendsto_finset_sum_real F _ _ fun idx _ ↦
      (hx_tend idx).norm.rpow_const (Or.inr ENNReal.toReal_nonneg))
      (Filter.Eventually.of_forall fun k ↦ ?_)
    have hsum_le : ∑ idx ∈ F, ‖x (φ k) idx‖ ^ (2 : ℝ≥0∞).toReal ≤
        ∑' idx, ‖x (φ k) idx‖ ^ (2 : ℝ≥0∞).toReal :=
      ((memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp (x (φ k)))).sum_le_tsum
        F fun _ _ ↦ by positivity
    have htsum_eq : ∑' idx, ‖x (φ k) idx‖ ^ (2 : ℝ≥0∞).toReal = ‖x (φ k)‖ ^ 2 := by
      have hrpow := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (x (φ k))
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hrpow.symm
    exact hsum_le.trans (htsum_eq.le.trans (pow_le_pow_left₀ (norm_nonneg _) (hx_norm (φ k)) 2))
  let x_lim : lp (fun _ : SphereHarmonicIdx n ↦ ℝ) 2 :=
    ⟨fun idx ↦ (y_lim idx : ℝ), memℓp_gen' hfin_bound⟩
  let u_lim : SphereSobolevH s n := (equivLp2 s n).symm x_lim
  have hx_eq : equivLp2 s n u_lim = x_lim := (equivLp2 s n).apply_symm_apply x_lim
  have hu_lim_norm : ‖u_lim‖ ≤ M := by
    have hsq : ‖x_lim‖ ^ 2 ≤ M ^ 2 := by
      rw [lp2_norm_sq_eq_tsum]
      exact (lp2_summable_sq x_lim).tsum_le_of_sum_le fun F ↦
        (Finset.sum_congr rfl fun idx _ ↦ by
          change ‖(y_lim idx : ℝ)‖ ^ (2 : ℝ≥0∞).toReal = (y_lim idx : ℝ) ^ 2
          simp [ENNReal.toReal_ofNat]).symm.trans_le (hfin_bound F)
    rw [(equivLp2 s n).symm.norm_map x_lim]; nlinarith [norm_nonneg x_lim]
  refine ⟨φ, u_lim, hφ, fun idx ↦ ?_, fun w ↦ ?_, hu_lim_norm⟩
  · have hmul := (hx_tend idx).const_mul (Real.sqrt (sphereSobolevWeight s n idx.1))⁻¹
    have hw := (Real.sqrt_pos.mpr (sphereSobolevWeight_pos s n idx.1)).ne'
    have h1 : (fun k ↦ (Real.sqrt (sphereSobolevWeight s n idx.1))⁻¹ * x (φ k) idx) =
        fun k ↦ sphereHarmonicCoeff n (u (φ k)).toLp idx := by
      ext k; change (Real.sqrt _)⁻¹ * (Real.sqrt _ * _) = _; exact inv_mul_cancel_left₀ hw _
    rw [h1] at hmul; simpa [u_lim, x_lim] using hmul
  · let z := equivLp2 s n w
    have hinner_eq (k : ℕ) : ⟪u (φ k), w⟫ - ⟪u_lim, w⟫ = ⟪x (φ k) - x_lim, z⟫ := by
      rw [← (equivLp2 s n).inner_map_map (u (φ k)) w, ← (equivLp2 s n).inner_map_map u_lim w,
        hx_eq, inner_sub_left]
    rw [Metric.tendsto_atTop]; intro ε hε
    let δ : ℝ := ε / (2 * (2 * M + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp (lp2_summable_sq z).hasSum).1 (∑' idx, (z idx) ^ 2 - δ ^ 2)
        (by linarith [sq_pos_of_pos hδ]))
    let zF : lp (fun _ : SphereHarmonicIdx n ↦ ℝ) 2 :=
      ⟨fun idx ↦ if idx ∈ F then z idx else 0,
        memℓp_gen (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun idx ↦ by
          by_cases h : idx ∈ F <;> simp [h, ENNReal.toReal_ofNat, sq_nonneg])
          ((memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp z)))⟩
    have hz_tail : ‖z - zF‖ ≤ δ := lp2_tail_norm_le z F hδ.le (le_of_lt (hF F Subset.rfl))
    have hhead_tend : Tendsto (fun k ↦ ⟪x (φ k) - x_lim, zF⟫) atTop (𝓝 0) := by
      have hhead_eq (k : ℕ) : ⟪x (φ k) - x_lim, zF⟫ =
          ∑ idx ∈ F, (x (φ k) idx - x_lim idx) * z idx := by
        rw [lp2_inner_eq_tsum]
        exact (tsum_eq_sum (s := F) fun idx hidx ↦ by simp [zF, hidx]).trans
          (Finset.sum_congr rfl fun idx hidx ↦ by simp [zF, hidx])
      simp_rw [hhead_eq]; rw [show (0 : ℝ) = ∑ _ ∈ F, (0 : ℝ) by simp]
      refine tendsto_finset_sum_real F _ _ fun idx _ ↦ ?_
      have hxlim : x_lim idx = (y_lim idx : ℝ) := rfl
      rw [hxlim]; simpa using ((hx_tend idx).sub_const (y_lim idx : ℝ)).mul_const (z idx)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hhead_tend) (ε / 2) (half_pos hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, hinner_eq k,
      show ⟪x (φ k) - x_lim, z⟫ = ⟪x (φ k) - x_lim, zF⟫ + ⟪x (φ k) - x_lim, z - zF⟫ by
        rw [← inner_add_right, add_sub_cancel]]
    have htail_bound : |⟪x (φ k) - x_lim, z - zF⟫| < ε / 2 := by
      have hdiff_norm : ‖x (φ k) - x_lim‖ ≤ 2 * M := by
        have hxl : ‖x_lim‖ ≤ M := by rwa [← (equivLp2 s n).symm.norm_map x_lim]
        exact (norm_sub_le _ _).trans (by linarith [hx_norm (φ k)])
      calc |⟪x (φ k) - x_lim, z - zF⟫|
        _ ≤ ‖x (φ k) - x_lim‖ * ‖z - zF‖ := abs_real_inner_le_norm _ _
        _ ≤ (2 * M) * δ := mul_le_mul hdiff_norm hz_tail (norm_nonneg _) (by positivity)
        _ = (2 * M) / (2 * M + 1) * (ε / 2) := by
          dsimp [δ]; field_simp [show (2 * M + 1 : ℝ) ≠ 0 by positivity]
        _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right
          ((div_lt_one (by positivity)).mpr (by linarith)) (half_pos hε)
        _ = ε / 2 := one_mul _
    have hhead_bound : |⟪x (φ k) - x_lim, zF⟫| < ε / 2 := by simpa [Real.dist_eq] using hN k hk
    exact (abs_add_le _ _).trans_lt (by linarith)

private lemma sum_le_tsum_of_nonneg_outside {ι : Type*} {f : ι → ℝ} (hf : Summable f)
    (A : Finset ι) (hnonneg : ∀ i ∉ A, 0 ≤ f i) : ∑ i ∈ A, f i ≤ ∑' i, f i := by
  classical
  let fA : ι → ℝ := fun i ↦ if i ∈ A then f i else 0
  let fR : ι → ℝ := fun i ↦ if i ∈ A then 0 else f i
  have hfA : Summable fA := summable_of_ne_finset_zero (s := A) fun i hi ↦ by simp [fA, hi]
  have heq : f = fun i ↦ fA i + fR i := by ext i; by_cases h : i ∈ A <;> simp [fA, fR, h]
  have hfR : Summable fR :=
    (hf.sub hfA).congr fun i ↦ by by_cases h : i ∈ A <;> simp [fA, fR, h]
  have htsum_A : ∑' i, fA i = ∑ i ∈ A, f i :=
    (tsum_eq_sum (s := A) fun i hi ↦ by simp [fA, hi]).trans
      (Finset.sum_congr rfl fun i hi ↦ by simp [fA, hi])
  have htsum_R : 0 ≤ ∑' i, fR i :=
    tsum_nonneg fun i ↦ by by_cases h : i ∈ A <;> simp [fR, h, hnonneg]
  conv_rhs => rw [heq]
  rw [hfA.tsum_add hfR, htsum_A]; linarith

/-- **Weak lower semicontinuity** of shifted GJMS spectral energies for `1 ≤ m`: if `u k` converges
coordinatewise to `u_lim` and `gjmsSpectralEnergy m n (u k) + c * ‖(u k).toLp‖ ^ 2 → L`, then
`gjmsSpectralEnergy m n u_lim + c * ‖u_lim.toLp‖ ^ 2 ≤ L`. -/
theorem gjmsSpectralEnergy_le_liminf_of_weak_tendsto {m n : ℕ} (hm : 1 ≤ m)
    {u : ℕ → SphereSobolevH m n} {u_lim : SphereSobolevH m n}
    (hc_tend : ∀ idx : SphereHarmonicIdx n,
      Tendsto (fun k ↦ sphereHarmonicCoeff n (u k).toLp idx) atTop
        (𝓝 (sphereHarmonicCoeff n u_lim.toLp idx)))
    {c L : ℝ}
    (hE_tend : Tendsto (fun k ↦ gjmsSpectralEnergy m n (u k) + c * ‖(u k).toLp‖ ^ 2) atTop (𝓝 L)) :
    gjmsSpectralEnergy m n u_lim + c * ‖u_lim.toLp‖ ^ 2 ≤ L := by
  classical
  obtain ⟨d₁, hd₁⟩ := exists_high_degree_gjmsSpectralWeight_ge m n
  let d₀ : ℕ := max (max 2 d₁) (Nat.ceil ((2 : ℝ) ^ m * |c|))
  have hw_nonneg (d : ℕ) (hd : d₀ ≤ d) : 0 ≤ gjmsSpectralWeight m n d + c := by
    have hd₁_le : d₁ ≤ d := ((le_max_right 2 d₁).trans (le_max_left _ _)).trans hd
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast ((le_max_left 2 d₁).trans (le_max_left _ _)).trans hd
    have hdc : (2 : ℝ) ^ m * |c| ≤ (d : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hd)
    have hpow_ge : (d : ℝ) ≤ sphereSobolevWeight m n d := by
      rw [sphereSobolevWeight_def]
      calc (d : ℝ) ≤ (1 + (d : ℝ) * ((d : ℝ) + (n : ℝ) - 1)) ^ 1 := by
            simpa using (by nlinarith [Nat.cast_nonneg (α := ℝ) n] :
              (d : ℝ) ≤ 1 + (d : ℝ) * ((d : ℝ) + (n : ℝ) - 1))
        _ ≤ (1 + (d : ℝ) * ((d : ℝ) + (n : ℝ) - 1)) ^ m :=
            pow_le_pow_right₀ (by linarith [mul_add_sub_one_nonneg n d]) hm
    have hc_le : |c| ≤ (1 / 2 : ℝ) ^ m * (d : ℝ) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      calc |c| = (1 / 2 : ℝ) ^ m * ((2 : ℝ) ^ m * |c|) := by
            rw [one_div, inv_pow, inv_mul_cancel_left₀ hpos.ne']
        _ ≤ (1 / 2 : ℝ) ^ m * (d : ℝ) := mul_le_mul_of_nonneg_left hdc (by positivity)
    have h2 : |c| ≤ gjmsSpectralWeight m n d :=
      (hc_le.trans (mul_le_mul_of_nonneg_left hpow_ge (by positivity))).trans (hd₁ d hd₁_le)
    linarith [neg_le_of_abs_le h2]
  let w : ℕ → ℝ := fun d ↦ gjmsSpectralWeight m n d + c
  have hcomb_summ (v : SphereSobolevH m n) :
      Summable (fun idx : SphereHarmonicIdx n ↦
        w idx.1 * (sphereHarmonicCoeff n v.toLp idx) ^ 2) :=
    ((summable_gjmsSpectralEnergy m n v).add
      ((summable_sq_sphereHarmonicCoeff n v.toLp).mul_left c)).congr fun idx ↦ by dsimp [w]; ring
  have hcomb_eq (v : SphereSobolevH m n) :
      gjmsSpectralEnergy m n v + c * ‖v.toLp‖ ^ 2 =
        ∑' idx : SphereHarmonicIdx n, w idx.1 * (sphereHarmonicCoeff n v.toLp idx) ^ 2 := by
    rw [gjmsSpectralEnergy_eq_tsum, ← tsum_sq_sphereHarmonicCoeff n v.toLp, ← tsum_mul_left,
      ← (summable_gjmsSpectralEnergy m n v).tsum_add
        ((summable_sq_sphereHarmonicCoeff n v.toLp).mul_left c)]
    exact tsum_congr fun idx ↦ by dsimp [w]; ring
  let F₀ : Finset (SphereHarmonicIdx n) := (Finset.range d₀).sigma fun _ ↦ Finset.univ
  have hS_bound (S : Finset (SphereHarmonicIdx n)) :
      ∑ idx ∈ F₀ ∪ S, w idx.1 * (sphereHarmonicCoeff n u_lim.toLp idx) ^ 2 ≤ L := by
    refine le_of_tendsto_of_tendsto
      (tendsto_finset_sum_real _ _ _ fun idx _ ↦ ((hc_tend idx).pow 2).const_mul (w idx.1))
      hE_tend (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only; rw [hcomb_eq (u k)]
    refine sum_le_tsum_of_nonneg_outside (hcomb_summ (u k)) (F₀ ∪ S) fun idx hidx ↦ ?_
    have hd_ge : d₀ ≤ idx.1 := by
      by_contra hlt; push Not at hlt
      exact hidx (Finset.mem_union_left S
        (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hlt, Finset.mem_univ _⟩))
    exact mul_nonneg (hw_nonneg idx.1 hd_ge) (sq_nonneg _)
  rw [hcomb_eq u_lim]
  refine le_of_tendsto (hcomb_summ u_lim).hasSum ?_
  filter_upwards [Filter.eventually_ge_atTop F₀] with S hS
  simpa [Finset.union_eq_right.mpr hS] using hS_bound S

end ConformalGeometry
