module

public import PaperLib.Analysis.Sobolev.LocalField.ContinuousEmbedding

import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Vladimirov--Taibleson Fractional Operator on Local Field Sobolev Spaces

This module defines the Vladimirov--Taibleson hypersingular integral operator $D^\alpha$ on
$K^n = (\mathrm{Fin}\,n \to K)$ over any nonarchimedean local field $K$ equipped with a rank-zero
additive character $\chi$ and normalized product Haar measure `LocalFieldAnalysis.localVecHaar`.

It establishes the normalizing constant `LocalFieldAnalysis.vladimirovConst` ($c_{n,\alpha}$),
linearity and translation equivariance of `LocalFieldAnalysis.vladimirovSingularOp`, sharp
hypersingular integrability for locally $\beta$-Hölder ($\beta > \alpha$) bounded functions,
$\mathcal{H}_\infty(K^n)$, and $\mathcal{D}(K^n)$, sphere character orthogonality and the exact
Fourier kernel identity
$c_{n,\alpha} \int_{K^n} \|z\|_K^{-(n+\alpha)} (1 - \chi(z \cdot \xi))\,dz = \|\xi\|_K^\alpha$,
continuous Sobolev Fourier multipliers `LocalFieldAnalysis.vladimirovSobolevCLM` and
`LocalFieldAnalysis.vladimirovSmoothOp`, pointwise coincidence on $\mathcal{H}_\infty(K^n)$ and
$\mathcal{D}(K^n)$, invariance of $\mathcal{H}_\infty^{\mathbb{R}}(K^n)$, non-surjectivity for
all $n \ge 1$ and $\alpha > 0$, non-openness / discontinuous inverse via $L^2$-unit shell
sequences, and a concrete witness on $\mathbb{Q}_2^2$. All results use standard Lean axioms.

## References

* Alexandra V. Antoniouk, Anatoly N. Kochubei, *Non-Archimedean Kelvin Transformation*,
  arXiv:2511.02858 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace LocalFieldAnalysis

open Filter MeasureTheory Measure Set TauCeti Topology ValuativeRel
open scoped ComplexInnerProductSpace ENNReal InnerProductSpace NNRat NNReal Pointwise

/-! ### Vladimirov--Taibleson Constant and Hypersingular Operator -/

section VladimirovSingular

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma residueCard_gt_one_real : (1 : ℝ) < Nat.card 𝓀[K] := by
  exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])

private lemma residueCard_pos_real : (0 : ℝ) < Nat.card 𝓀[K] :=
  zero_lt_one.trans residueCard_gt_one_real

private lemma one_sub_residueCard_neg_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < 1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ)) := by
  rw [sub_pos, zpow_neg, zpow_natCast]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ residueCard_gt_one_real (by omega))

private lemma continuous_nnrat_coe : Continuous (fun q : ℚ≥0 ↦ (q : ℝ)) :=
  continuous_iff_continuousAt.mpr fun _ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun hr ↦ by simp [NNRat.dist_eq, Rat.dist_eq, Real.dist_eq]⟩

private lemma measurable_localVecNorm_real (n : ℕ) [MeasurableSpace (Fin n → K)]
    [OpensMeasurableSpace (Fin n → K)] :
    Measurable (fun x : Fin n → K ↦ (localVecNorm K x : ℝ)) :=
  (continuous_nnrat_coe.comp (continuous_localVecNorm K n)).measurable

variable (K) in
/-- The Vladimirov--Taibleson normalizing constant
$c_{n,\alpha} = (q^\alpha - 1) / (1 - q^{-\alpha - n})$. -/
noncomputable def vladimirovConst (n : ℕ) (α : ℝ) : ℝ :=
  ((Nat.card 𝓀[K] : ℝ) ^ α - 1) / (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - n))

/-- Defining formula for `vladimirovConst`. -/
theorem vladimirovConst_def (n : ℕ) (α : ℝ) :
    vladimirovConst K n α =
      ((Nat.card 𝓀[K] : ℝ) ^ α - 1) / (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - n)) := by rfl

/-- Positivity of `vladimirovConst K n α` for $\alpha > 0$. -/
theorem vladimirovConst_pos {n : ℕ} {α : ℝ} (hα : 0 < α) : 0 < vladimirovConst K n α :=
  div_pos (sub_pos.mpr (Real.one_lt_rpow residueCard_gt_one_real hα))
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg residueCard_gt_one_real (by linarith)))

variable (K) in
/-- The Vladimirov--Taibleson hypersingular integral operator
$D^\alpha u(x) = c_{n,\alpha} \int_{K^n} \|x - y\|_K^{-(n+\alpha)} (u(x) - u(y))\,d\mu_{K^n}(y)$.
-/
noncomputable def vladimirovSingularOp (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (α : ℝ) (u : (Fin n → K) → ℂ) (x : Fin n → K) : ℂ :=
  vladimirovConst K n α •
    ∫ y : Fin n → K, ((localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ))) • (u x - u y)
      ∂(localVecHaar K n)

/-- Defining formula for `vladimirovSingularOp`. -/
theorem vladimirovSingularOp_def (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (α : ℝ) (u : (Fin n → K) → ℂ) :
    vladimirovSingularOp K n α u = fun x ↦ vladimirovConst K n α •
      ∫ y : Fin n → K, ((localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ))) • (u x - u y)
        ∂(localVecHaar K n) := by rfl

/-- Pointwise evaluation formula for `vladimirovSingularOp`. -/
@[simp, grind =]
theorem vladimirovSingularOp_apply {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (α : ℝ) (u : (Fin n → K) → ℂ) (x : Fin n → K) :
    vladimirovSingularOp K n α u x = vladimirovConst K n α •
      ∫ y : Fin n → K, ((localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ))) • (u x - u y)
        ∂(localVecHaar K n) := by rfl

/-- Additivity of `vladimirovSingularOp` when both hypersingular integrands are integrable. -/
theorem vladimirovSingularOp_add {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (α : ℝ) {u v : (Fin n → K) → ℂ} {x : Fin n → K}
    (hu : Integrable (fun y ↦ ((localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ))) • (u x - u y))
      (localVecHaar K n))
    (hv : Integrable (fun y ↦ ((localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ))) • (v x - v y))
      (localVecHaar K n)) :
    vladimirovSingularOp K n α (u + v) x =
      vladimirovSingularOp K n α u x + vladimirovSingularOp K n α v x := by
  simp only [vladimirovSingularOp_apply, Pi.add_apply]
  rw [← smul_add, ← integral_add hu hv]; congr 2; ext y
  rw [← smul_add, show u x + v x - (u y + v y) = (u x - u y) + (v x - v y) by ring]

/-- Complex scalar homogeneity of `vladimirovSingularOp`. -/
theorem vladimirovSingularOp_smul {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (α : ℝ) (c : ℂ) (u : (Fin n → K) → ℂ) (x : Fin n → K) :
    vladimirovSingularOp K n α (c • u) x = c • vladimirovSingularOp K n α u x := by
  simp only [vladimirovSingularOp_apply, Pi.smul_apply]
  rw [show (fun y : Fin n → K ↦
      ((localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ))) • (c • u x - c • u y)) =
      fun y ↦ c • (((localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ))) • (u x - u y)) from
      funext fun y ↦ by simp only [Complex.real_smul, smul_eq_mul]; ring,
    integral_smul, smul_comm]

/-- Translation equivariance of `vladimirovSingularOp`. -/
theorem vladimirovSingularOp_translate {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (α : ℝ) (u : (Fin n → K) → ℂ) (h x : Fin n → K) :
    vladimirovSingularOp K n α (fun z ↦ u (z + h)) x = vladimirovSingularOp K n α u (x + h) := by
  simp only [vladimirovSingularOp_apply]; congr 1
  simpa only [add_sub_add_right_eq_sub] using integral_add_right_eq_self
    (fun z ↦ ((localVecNorm K ((x + h) - z) : ℝ) ^ (-(n + α : ℝ))) • (u (x + h) - u z)) h

end VladimirovSingular

/-! ### Sphere-Series Integrals and Hypersingular Kernel Integrability -/

section HypersingularIntegrability

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma exists_mem_localVecSphere_of_ne_zero {n : ℕ} {z : Fin n → K} (hz : z ≠ 0) :
    ∃ r : ℤ, z ∈ localVecSphere K n r := by
  have h : z ∈ ({0} : Set (Fin n → K))ᶜ := hz
  rwa [compl_singleton_zero_eq_iUnion_localVecSphere, Set.mem_iUnion] at h

private lemma localVecNorm_eq_of_mem_localVecSphere {n : ℕ} {k : ℤ} {z : Fin n → K}
    (hz : z ∈ localVecSphere K n k) :
    (localVecNorm K z : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ (-k) := by
  rw [mem_localVecSphere_iff.mp hz, NNRat.cast_zpow, NNRat.cast_natCast]

private lemma localVecNorm_rpow_of_mem_localVecSphere {n : ℕ} {k : ℤ} {z : Fin n → K}
    (hz : z ∈ localVecSphere K n k) (s : ℝ) :
    (localVecNorm K z : ℝ) ^ s = (Nat.card 𝓀[K] : ℝ) ^ (-(k : ℝ) * s) := by
  rw [localVecNorm_eq_of_mem_localVecSphere hz, ← Real.rpow_intCast (Nat.card 𝓀[K] : ℝ),
    ← Real.rpow_mul residueCard_pos_real.le]
  push_cast; rfl

private lemma localVecBracket_eq_one_of_mem_localVecSphere {n : ℕ} {k : ℕ} {ξ : Fin n → K}
    (hξ : ξ ∈ localVecSphere K n (k : ℤ)) : localVecBracket K ξ = 1 := by
  rw [localVecBracket_eq_one_iff_mem_integerBox, mem_integerBox_iff_localVecNorm_le_one,
    mem_localVecSphere_iff.mp hξ, zpow_neg, zpow_natCast]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast Nat.card_pos))

private lemma localLatticeBox_sdiff_zero_eq_iUnion (n : ℕ) (k₀ : ℤ) :
    (localLatticeBox K n k₀ : Set (Fin n → K)) \ {0} =
      ⋃ m : ℕ, localVecSphere K n (k₀ + m) := by
  have hq1 : (1 : ℚ≥0) < Nat.card 𝓀[K] := Nat.one_lt_cast.mpr Finite.one_lt_card
  ext z; simp only [Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, Set.mem_iUnion,
    mem_localLatticeBox_iff_localVecNorm_le]
  refine ⟨fun ⟨hle, hne⟩ ↦ ?_, fun ⟨m, hm⟩ ↦
    ⟨by rw [mem_localVecSphere_iff.mp hm, zpow_le_zpow_iff_right₀ hq1]; omega,
      fun h0 ↦ zero_notMem_localVecSphere n (k₀ + m) (h0 ▸ hm)⟩⟩
  obtain ⟨r, hr⟩ := exists_mem_localVecSphere_of_ne_zero hne
  rw [mem_localVecSphere_iff] at hr; rw [hr, zpow_le_zpow_iff_right₀ hq1] at hle
  refine ⟨(r - k₀).toNat, ?_⟩; rw [mem_localVecSphere_iff, hr]; congr 2; omega

private lemma compl_localLatticeBox_eq_iUnion (n : ℕ) (k₀ : ℤ) :
    (localLatticeBox K n k₀ : Set (Fin n → K))ᶜ =
      ⋃ m : ℕ, localVecSphere K n (k₀ - 1 - m) := by
  have hq1 : (1 : ℚ≥0) < Nat.card 𝓀[K] := Nat.one_lt_cast.mpr Finite.one_lt_card
  ext z; simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_iUnion,
    mem_localLatticeBox_iff_localVecNorm_le, not_le]
  refine ⟨fun hlt ↦ ?_, fun ⟨m, hm⟩ ↦
    by rw [mem_localVecSphere_iff.mp hm, zpow_lt_zpow_iff_right₀ hq1]; omega⟩
  have hne : z ≠ 0 := by
    intro h0; rw [h0, localVecNorm_zero] at hlt; exact not_le_of_gt hlt zero_le
  obtain ⟨r, hr⟩ := exists_mem_localVecSphere_of_ne_zero hne
  rw [mem_localVecSphere_iff] at hr; rw [hr, zpow_lt_zpow_iff_right₀ hq1] at hlt
  refine ⟨(k₀ - 1 - r).toNat, ?_⟩; rw [mem_localVecSphere_iff, hr]; congr 2; omega

private lemma lintegral_localVecSphere_localVecNorm_rpow {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (k : ℤ) (s : ℝ) :
    ∫⁻ z in localVecSphere K n k,
        ENNReal.ofReal ((localVecNorm K z : ℝ) ^ s) ∂(localVecHaar K n) =
      (1 - (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(n : ℤ))) *
        ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ (-((k : ℝ) * (n + s)))) := by
  have hconst : Set.EqOn (fun z : Fin n → K ↦ ENNReal.ofReal ((localVecNorm K z : ℝ) ^ s))
      (fun _ ↦ ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ (-(k : ℝ) * s)))
      (localVecSphere K n k) := fun z hz ↦ by
    dsimp only; rw [localVecNorm_rpow_of_mem_localVecSphere hz s]
  rw [setLIntegral_congr_fun (measurableSet_localVecSphere n k) hconst, setLIntegral_const,
    localVecHaar_localVecSphere]
  have hq_nn : (Nat.card 𝓀[K] : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [show (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-((n : ℤ) * k)) =
      ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ (-((n : ℝ) * (k : ℝ)))) by
      rw [← ENNReal.coe_natCast, ← ENNReal.coe_zpow hq_nn, ← ENNReal.ofReal_coe_nnreal,
        NNReal.coe_zpow, NNReal.coe_natCast, ← Real.rpow_intCast]; push_cast; rfl,
    mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; rw [← Real.rpow_add residueCard_pos_real]; congr 1; ring

private lemma lintegral_iUnion_localVecSphere_localVecNorm_rpow {n : ℕ}
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)] {f : ℕ → ℤ}
    (hf : Function.Injective f) (s : ℝ) :
    ∫⁻ z in ⋃ m : ℕ, localVecSphere K n (f m),
        ENNReal.ofReal ((localVecNorm K z : ℝ) ^ s) ∂(localVecHaar K n) =
      (1 - (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(n : ℤ))) *
        ∑' m : ℕ, ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ (-((f m : ℝ) * (n + s)))) := by
  rw [lintegral_iUnion (fun m ↦ measurableSet_localVecSphere n (f m))
    (fun _ _ h ↦ pairwiseDisjoint_localVecSphere n (hf.ne h))]
  simp_rw [lintegral_localVecSphere_localVecNorm_rpow]; rw [ENNReal.tsum_mul_left]

private lemma lintegral_localLatticeBox_sdiff_zero_localVecNorm_rpow {n : ℕ}
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)] (k₀ : ℤ) (s : ℝ) :
    ∫⁻ z in (localLatticeBox K n k₀ : Set (Fin n → K)) \ {0},
        ENNReal.ofReal ((localVecNorm K z : ℝ) ^ s) ∂(localVecHaar K n) =
      (1 - (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(n : ℤ))) *
        ∑' m : ℕ, ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ (-((k₀ + m : ℝ) * (n + s)))) := by
  rw [localLatticeBox_sdiff_zero_eq_iUnion,
    lintegral_iUnion_localVecSphere_localVecNorm_rpow (fun _ _ h ↦ by omega)]
  simp_rw [Int.cast_add, Int.cast_natCast]

private lemma tsum_ENNReal_ofReal_rpow_geometric (a : ℝ) {b : ℝ} (hb : b < 0) :
    ∑' m : ℕ, ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ (a + (m : ℝ) * b)) =
      ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ a / (1 - (Nat.card 𝓀[K] : ℝ) ^ b)) := by
  have hterm (m : ℕ) : ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ (a + (m : ℝ) * b)) =
      ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ a) *
        (ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ b)) ^ m := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [← Real.rpow_natCast ((Nat.card 𝓀[K] : ℝ) ^ b) m,
      ← Real.rpow_mul residueCard_pos_real.le, ← Real.rpow_add residueCard_pos_real]
    congr 2; ring
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  rw [show (1 - ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ b))⁻¹ =
      ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ) ^ b)⁻¹) by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_inv_of_pos
        (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg residueCard_gt_one_real hb))],
    ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]

private lemma integrableOn_localLatticeBox_localVecNorm_rpow {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)] (k₀ : ℤ) {s : ℝ}
    (hs : -(n : ℝ) < s) :
    IntegrableOn (fun z : Fin n → K ↦ (localVecNorm K z : ℝ) ^ s)
      (localLatticeBox K n k₀ : Set (Fin n → K)) (localVecHaar K n) := by
  refine ⟨((measurable_localVecNorm_real n).pow_const s).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hsdiff : (localLatticeBox K n k₀ : Set (Fin n → K)) \ {0} =ᵐ[localVecHaar K n]
      (localLatticeBox K n k₀ : Set (Fin n → K)) :=
    sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right
      (localVecHaar_singleton_eq_zero hn 0))
  simp_rw [Real.norm_of_nonneg (Real.rpow_nonneg (NNRat.cast_nonneg _) _)]
  rw [← setLIntegral_congr hsdiff, lintegral_localLatticeBox_sdiff_zero_localVecNorm_rpow,
    show (fun m : ℕ ↦ ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ (-((k₀ + m : ℝ) * (n + s))))) =
      fun m : ℕ ↦ ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ (-((k₀ : ℝ) * (n + s)) +
        (m : ℝ) * -(n + s))) from funext fun m ↦ by congr 3; ring,
    tsum_ENNReal_ofReal_rpow_geometric (K := K) _ (by linarith)]
  exact ENNReal.mul_lt_top (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top) ENNReal.ofReal_lt_top

private lemma lintegral_compl_localLatticeBox_localVecNorm_rpow {n : ℕ}
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)] (k₀ : ℤ) {α : ℝ} (hα : 0 < α) :
    ∫⁻ z in (localLatticeBox K n k₀ : Set (Fin n → K))ᶜ,
        ENNReal.ofReal ((localVecNorm K z : ℝ) ^ (-(n + α : ℝ))) ∂(localVecHaar K n) =
      (1 - (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(n : ℤ))) * ENNReal.ofReal
        ((Nat.card 𝓀[K] : ℝ) ^ (((k₀ : ℝ) - 1) * α) / (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α))) := by
  rw [compl_localLatticeBox_eq_iUnion,
    lintegral_iUnion_localVecSphere_localVecNorm_rpow (fun _ _ h ↦ by omega),
    show (fun m : ℕ ↦ ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^
        (-(((k₀ - 1 - m : ℤ) : ℝ) * (n + -(n + α : ℝ)))))) =
      fun m : ℕ ↦ ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ ((((k₀ : ℝ) - 1) * α) +
        (m : ℝ) * (-α))) from funext fun m ↦ by congr 2; push_cast; ring,
    tsum_ENNReal_ofReal_rpow_geometric (K := K) _ (neg_lt_zero.mpr hα)]

private lemma integrableOn_compl_localLatticeBox_localVecNorm_rpow {n : ℕ}
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)] (k₀ : ℤ) {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun z : Fin n → K ↦ (localVecNorm K z : ℝ) ^ (-(n + α : ℝ)))
      (localLatticeBox K n k₀ : Set (Fin n → K))ᶜ (localVecHaar K n) := by
  refine ⟨((measurable_localVecNorm_real n).pow_const _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_of_nonneg (Real.rpow_nonneg (NNRat.cast_nonneg _) _)]
  rw [lintegral_compl_localLatticeBox_localVecNorm_rpow k₀ hα]
  exact ENNReal.mul_lt_top (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top) ENNReal.ofReal_lt_top

private lemma integral_compl_localLatticeBox_localVecNorm_rpow {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)] (k₀ : ℤ) {α : ℝ} (hα : 0 < α) :
    ∫ z in (localLatticeBox K n k₀ : Set (Fin n → K))ᶜ,
        (localVecNorm K z : ℝ) ^ (-(n + α : ℝ)) ∂(localVecHaar K n) =
      ((1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) / ((Nat.card 𝓀[K] : ℝ) ^ α - 1)) *
        (Nat.card 𝓀[K] : ℝ) ^ ((k₀ : ℝ) * α) := by
  have hint := integrableOn_compl_localLatticeBox_localVecNorm_rpow (K := K) (n := n) k₀ hα
  rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun z ↦ Real.rpow_nonneg (NNRat.cast_nonneg _) _) hint.1,
    lintegral_compl_localLatticeBox_localVecNorm_rpow k₀ hα]
  have hq0 := residueCard_pos_real (K := K)
  have hden1 : 0 < 1 - (Nat.card 𝓀[K] : ℝ) ^ (-α) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg residueCard_gt_one_real (neg_lt_zero.mpr hα))
  rw [show 1 - (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(n : ℤ)) =
      ENNReal.ofReal (1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) by
      rw [show (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(n : ℤ)) =
          ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) by
        rw [ENNReal.zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_inv_of_pos (pow_pos hq0 _)],
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)],
    ← ENNReal.ofReal_mul (one_sub_residueCard_neg_pos hn).le,
    ENNReal.toReal_ofReal (mul_nonneg (one_sub_residueCard_neg_pos hn).le
      (div_nonneg (Real.rpow_nonneg hq0.le _) hden1.le)),
    show (Nat.card 𝓀[K] : ℝ) ^ (((k₀ : ℝ) - 1) * α) =
      ((Nat.card 𝓀[K] : ℝ) ^ α)⁻¹ * (Nat.card 𝓀[K] : ℝ) ^ ((k₀ : ℝ) * α) by
      rw [← Real.rpow_neg hq0.le, ← Real.rpow_add hq0]; congr 1; ring,
    Real.rpow_neg hq0.le α]
  have hgt1 : 1 < (Nat.card 𝓀[K] : ℝ) ^ α := Real.one_lt_rpow residueCard_gt_one_real hα
  field_simp [(by linarith : (Nat.card 𝓀[K] : ℝ) ^ α ≠ 0)]

/-- Hypersingular integrability for any measurable bounded function that is locally
$\beta$-Hölder at $x$ ($\beta > \alpha$). -/
theorem integrable_vladimirovKernel_of_holder_bounded {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)] {α β r C M : ℝ}
    (hα : 0 < α) (hβ : α < β) (hr : 0 < r) {u : (Fin n → K) → ℂ} {x : Fin n → K}
    (hu_meas : AEStronglyMeasurable u (localVecHaar K n)) (hu_bdd : ∀ y, ‖u y‖ ≤ M)
    (hu_holder : ∀ y, (localVecNorm K (x - y) : ℝ) < r →
      ‖u x - u y‖ ≤ C * (localVecNorm K (x - y) : ℝ) ^ β) :
    Integrable (fun y ↦
      ((localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ))) • (u x - u y))
      (localVecHaar K n) := by
  let μ := localVecHaar K n
  have hsm_z : AEStronglyMeasurable (fun z : Fin n → K ↦
      ((localVecNorm K z : ℝ) ^ (-(n + α : ℝ))) • (u x - u (x - z))) μ :=
    ((measurable_localVecNorm_real n).pow_const _).aestronglyMeasurable.smul
      (aestronglyMeasurable_const.sub
        (hu_meas.comp_measurePreserving (Measure.measurePreserving_sub_left μ x)))
  obtain ⟨k₀, hk₀⟩ :=
    exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀ (residueCard_gt_one_real (K := K)))
  let B : Set (Fin n → K) := localLatticeBox K n (k₀ : ℤ)
  have hB_lt (z : Fin n → K) (hz : z ∈ B) : (localVecNorm K z : ℝ) < r := by
    have h1 := (NNRat.cast_le (K := ℝ)).mpr (mem_localLatticeBox_iff_localVecNorm_le.mp hz)
    rw [NNRat.cast_zpow, NNRat.cast_natCast, zpow_neg, zpow_natCast, ← inv_pow] at h1
    exact h1.trans_lt hk₀
  have hint_in : IntegrableOn (fun z : Fin n → K ↦
      ((localVecNorm K z : ℝ) ^ (-(n + α : ℝ))) • (u x - u (x - z))) B μ := by
    refine ((integrableOn_localLatticeBox_localVecNorm_rpow (K := K) hn (k₀ : ℤ)
      (s := β - (n + α : ℝ)) (by linarith)).const_mul (max C 0)).mono' hsm_z.restrict
      (ae_restrict_of_forall_mem (isOpen_localLatticeBox n _).measurableSet fun z hz ↦ ?_)
    have hhold := hu_holder (x - z) (by simpa only [sub_sub_cancel] using hB_lt z hz)
    rw [sub_sub_cancel] at hhold
    have hr0 : (0 : ℝ) ≤ (localVecNorm K z : ℝ) := NNRat.cast_nonneg _
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr0 _)]
    calc (localVecNorm K z : ℝ) ^ (-(n + α : ℝ)) * ‖u x - u (x - z)‖
      _ ≤ (localVecNorm K z : ℝ) ^ (-(n + α : ℝ)) * (max C 0 * (localVecNorm K z : ℝ) ^ β) :=
          mul_le_mul_of_nonneg_left (hhold.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
            (Real.rpow_nonneg hr0 _))) (Real.rpow_nonneg hr0 _)
      _ ≤ max C 0 * (localVecNorm K z : ℝ) ^ (β - (n + α : ℝ)) := by
          by_cases hz0 : z = 0
          · subst hz0; rw [localVecNorm_zero, NNRat.cast_zero, Real.zero_rpow (by linarith),
              zero_mul]; exact mul_nonneg (le_max_right C 0) (Real.rpow_nonneg le_rfl _)
          · have hpos : 0 < (localVecNorm K z : ℝ) :=
              NNRat.cast_pos.mpr (localVecNorm_pos_iff.mpr hz0)
            rw [mul_left_comm, ← Real.rpow_add hpos,
              show -(n + α : ℝ) + β = β - (n + α : ℝ) by ring]
  have hint_out : IntegrableOn (fun z : Fin n → K ↦
      ((localVecNorm K z : ℝ) ^ (-(n + α : ℝ))) • (u x - u (x - z))) Bᶜ μ := by
    refine ((integrableOn_compl_localLatticeBox_localVecNorm_rpow (K := K) (k₀ : ℤ)
      hα).const_mul (‖u x‖ + max M 0)).mono' hsm_z.restrict
      (ae_restrict_of_forall_mem (isOpen_localLatticeBox n _).measurableSet.compl fun z _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (NNRat.cast_nonneg _) _), mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
      (add_le_add le_rfl ((hu_bdd (x - z)).trans (le_max_left M 0))))
      (Real.rpow_nonneg (NNRat.cast_nonneg _) _)
  have hint_z : Integrable (fun z : Fin n → K ↦
      ((localVecNorm K z : ℝ) ^ (-(n + α : ℝ))) • (u x - u (x - z))) μ := by
    rw [← integrableOn_univ, ← Set.union_compl_self B]; exact hint_in.union hint_out
  simpa only [Function.comp_def, sub_sub_cancel] using
    ((Measure.measurePreserving_sub_left μ x).integrable_comp hsm_z).mpr hint_z

namespace LocalVecSmoothSobolev

/-- Hypersingular integrability of every smooth Sobolev element $u \in \mathcal{H}_\infty(K^n)$
with respect to its continuous representative `u.toC0`. -/
theorem integrable_vladimirovKernel {n : ℕ} (hn : 1 ≤ n) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} {hχ : IsRankZeroAddChar K χ} {α : ℝ}
    (hα : 0 < α) (u : LocalVecSmoothSobolev K n χ hχ) (x : Fin n → K) :
    Integrable (fun y ↦
      ((localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ))) • (u.toC0 x - u.toC0 y))
      (localVecHaar K n) :=
  integrable_vladimirovKernel_of_holder_bounded hn hα (lt_add_one α) one_pos
    u.toC0.continuous.aestronglyMeasurable
    (M := ∫ ξ, ‖(localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) ξ‖ ∂(localVecHaar K n))
    (fun y ↦ (u.toC0_apply y).symm ▸ norm_localVecFourierInv_le_integral_norm hχ _ y)
    (fun y _ ↦ u.norm_toC0_sub_apply_le (β := α + 1) (by positivity) x y)

end LocalVecSmoothSobolev

/-- Hypersingular integrability of every Schwartz--Bruhat function $\varphi \in \mathcal{D}(K^n)$.
-/
theorem integrable_vladimirovKernel_of_mem_localSchwartz {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)] {α : ℝ} (hα : 0 < α)
    {φ : (Fin n → K) → ℂ} (hφ : φ ∈ localSchwartz (Fin n → K)) (x : Fin n → K) :
    Integrable (fun y ↦
      ((localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ))) • (φ x - φ y))
      (localVecHaar K n) := by
  obtain ⟨M, hM⟩ := hφ.2.isCompact.exists_bound_of_continuousOn hφ.1.continuous.continuousOn
  have hbdd (y : Fin n → K) : ‖φ y‖ ≤ max M 0 := by
    by_cases hy : y ∈ tsupport φ
    · exact (hM y hy).trans (le_max_left M 0)
    · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]; exact le_max_right M 0
  have hpre : {y : Fin n → K | φ y = φ x} ∈ 𝓝 x := hφ.1.eventually_eq x
  have hcont : ContinuousAt (fun z : Fin n → K ↦ x - z) 0 :=
    (continuous_const.sub continuous_id).continuousAt
  obtain ⟨k, hk⟩ := exists_localLatticeBox_subset_of_mem_nhds_zero (F := K)
    (hcont.preimage_mem_nhds (by simpa using hpre))
  refine integrable_vladimirovKernel_of_holder_bounded hn hα (lt_add_one α)
    (zpow_pos (residueCard_pos_real (K := K)) (-k)) hφ.1.continuous.aestronglyMeasurable hbdd
    (C := 0) fun y hy ↦ ?_
  have hmem : x - y ∈ localLatticeBox K n k := by
    rw [mem_localLatticeBox_iff_localVecNorm_le, ← (NNRat.cast_le (K := ℝ)),
      NNRat.cast_zpow, NNRat.cast_natCast]; exact hy.le
  have heq : φ (x - (x - y)) = φ x := hk hmem
  rw [sub_sub_cancel] at heq; rw [heq, sub_self, norm_zero, zero_mul]

end HypersingularIntegrability

/-! ### Character Orthogonality on Spheres and Fourier Kernel Identity -/

section FourierKernel

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma continuous_addChar_dotBilin_left {n : ℕ} {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) (ξ : Fin n → K) :
    Continuous (fun z : Fin n → K ↦ χ (dotBilin K n z ξ)) := by
  refine hχ.continuous.comp ?_; simp_rw [dotBilin_apply]; fun_prop

private lemma dotBilin_mem_integer_of_mem_localLatticeBox_of_mem_sphere {n : ℕ} {m : ℤ}
    {z ξ : Fin n → K} (hz : z ∈ (localLatticeBox K n (-m) : Set (Fin n → K)))
    (hξ : ξ ∈ localVecSphere K n m) :
    dotBilin K n z ξ ∈ 𝒪[K] := by
  have hnorm_z : localVecNorm K z ≤ (Nat.card 𝓀[K] : ℚ≥0) ^ m := by
    simpa using mem_localLatticeBox_iff_localVecNorm_le.mp hz
  refine (mem_integer_iff_normalizedAbsoluteValue_le_one _).mpr
    ((normalizedAbsoluteValue_dotBilin_le z ξ).trans ?_)
  rw [mem_localVecSphere_iff.mp hξ]
  have hq0 : (Nat.card 𝓀[K] : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  exact (mul_le_mul_of_nonneg_right hnorm_z zero_le).trans_eq
    (by rw [← zpow_add₀ hq0, add_neg_cancel, zpow_zero])

private lemma setIntegral_localLatticeBox_addChar_dotBilin {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ) (r : ℤ)
    (ξ : Fin n → K) :
    ∫ z in (localLatticeBox K n r : Set (Fin n → K)), χ (dotBilin K n z ξ) ∂(localVecHaar K n) =
      if localVecNorm K ξ ≤ (Nat.card 𝓀[K] : ℚ≥0) ^ r then
        (Nat.card 𝓀[K] : ℂ) ^ (-((n : ℤ) * r))
      else 0 := by
  have hind : (fun z : Fin n → K ↦ (localLatticeBox K n r : Set (Fin n → K)).indicator
      (fun _ ↦ (1 : ℂ)) z * χ (dotBilin K n z ξ)) =
      (localLatticeBox K n r : Set (Fin n → K)).indicator (fun z ↦ χ (dotBilin K n z ξ)) := by
    ext z; by_cases hz : z ∈ (localLatticeBox K n r : Set (Fin n → K)) <;> simp [hz]
  rw [← integral_indicator (isOpen_localLatticeBox n r).measurableSet, ← hind,
    ← localVecFourier_apply]
  exact localVecFourier_indicator_localLatticeBox hχ r ξ

/-- Character orthogonality on valuation spheres $S_K^n(k)$ for $\xi \in S_K^n(m)$:
$\int_{S_K^n(k)} \chi(z \cdot \xi)\,d\mu_{K^n}(z)$ equals $\mu_{K^n}(S_K^n(k))$ when $k \ge -m$,
$-q^{nm}$ when $k = -m - 1$, and $0$ when $k < -m - 1$. -/
theorem integral_localVecSphere_addChar_dotBilin {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ) {m : ℤ}
    {ξ : Fin n → K} (hξ : ξ ∈ localVecSphere K n m) (k : ℤ) :
    ∫ z in localVecSphere K n k, χ (dotBilin K n z ξ) ∂(localVecHaar K n) =
      if -m ≤ k then ((localVecHaar K n).real (localVecSphere K n k) : ℂ)
      else if k = -m - 1 then -((Nat.card 𝓀[K] : ℂ) ^ ((n : ℤ) * m))
      else 0 := by
  have hcont := continuous_addChar_dotBilin_left hχ ξ
  have hunion := setIntegral_union (μ := localVecHaar K n)
    (by rw [localVecSphere_eq_sdiff]; exact disjoint_sdiff_self_left)
    (isOpen_localLatticeBox n (k + 1)).measurableSet
    (hcont.continuousOn.integrableOn_compact (μ := localVecHaar K n)
      (isCompact_localVecSphere n k))
    (hcont.continuousOn.integrableOn_compact (μ := localVecHaar K n)
      (isCompact_localLatticeBox n (k + 1)))
  rw [show localVecSphere K n k ∪ (localLatticeBox K n (k + 1) : Set _) = localLatticeBox K n k by
    rw [localVecSphere_eq_sdiff,
      Set.sdiff_union_of_subset (localLatticeBox_antitone n (by omega))]]
    at hunion
  rw [eq_sub_of_add_eq hunion.symm, setIntegral_localLatticeBox_addChar_dotBilin hχ k ξ,
    setIntegral_localLatticeBox_addChar_dotBilin hχ (k + 1) ξ]
  have hq1 : (1 : ℚ≥0) < Nat.card 𝓀[K] := Nat.one_lt_cast.mpr Finite.one_lt_card
  have hiff (r : ℤ) : localVecNorm K ξ ≤ (Nat.card 𝓀[K] : ℚ≥0) ^ r ↔ -m ≤ r := by
    rw [mem_localVecSphere_iff.mp hξ, zpow_le_zpow_iff_right₀ hq1]
  simp only [hiff]; split_ifs with h1 h2 h3
  · rw [localVecHaar_real_localVecSphere, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_zpow, Complex.ofReal_zpow, Complex.ofReal_natCast,
      sub_mul, one_mul, ← zpow_add₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]; congr 2; ring
  · omega
  · rw [show k + 1 = -m by omega, mul_neg, neg_neg, zero_sub]
  · omega
  · exfalso; omega
  · simp

/-- Integrability of the Vladimirov character kernel
$z \mapsto \|z\|_K^{-(n+\alpha)}(1 - \chi(z \cdot \xi))$ on $K^n$. -/
theorem integrable_vladimirovCharKernel {n : ℕ} (hn : 1 ≤ n) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ) {α : ℝ}
    (hα : 0 < α) (ξ : Fin n → K) :
    Integrable (fun z : Fin n → K ↦
      ((localVecNorm K z : ℝ) ^ (-(n + α : ℝ))) • (1 - χ (dotBilin K n z ξ)))
      (localVecHaar K n) := by
  let u : (Fin n → K) → ℂ := fun y ↦ χ (dotBilin K n y ξ)
  have hu0 : u 0 = 1 := by simp [u]
  have hint := integrable_vladimirovKernel_of_holder_bounded (K := K) hn hα (lt_add_one α)
    (r := ((localVecNorm K ξ : ℝ) + 1)⁻¹) (by positivity) (u := u) (x := 0)
    (continuous_addChar_dotBilin_left hχ ξ).aestronglyMeasurable (C := 0) (M := 1)
    (fun y ↦ (hχ.norm_apply_eq_one _).le) fun y hy ↦ by
      rw [zero_sub, localVecNorm_neg, ← one_div, lt_div_iff₀ (by positivity)] at hy
      have hy0 : (0 : ℝ) ≤ localVecNorm K y := NNRat.cast_nonneg _
      have h1 := (NNRat.cast_le (K := ℝ)).mpr (normalizedAbsoluteValue_dotBilin_le y ξ)
      rw [NNRat.cast_mul] at h1
      have hdot : normalizedAbsoluteValue K (dotBilin K n y ξ) ≤ 1 := NNRat.cast_le.mp (by
        simpa only [NNRat.cast_one] using h1.trans (by nlinarith :
          (localVecNorm K y : ℝ) * (localVecNorm K ξ : ℝ) ≤ 1))
      rw [hu0]; change ‖1 - χ (dotBilin K n y ξ)‖ ≤ 0 * (localVecNorm K (0 - y) : ℝ) ^ (α + 1)
      rw [hχ.apply_of_mem_integer ((mem_integer_iff_normalizedAbsoluteValue_le_one _).mpr hdot),
        sub_self, norm_zero, zero_mul]
  refine hint.congr (.of_forall fun z ↦ ?_); dsimp only; rw [zero_sub, localVecNorm_neg, hu0]

/-- Exact Vladimirov--Taibleson Fourier kernel evaluation:
$c_{n,\alpha} \int_{K^n} \|z\|_K^{-(n+\alpha)} (1 - \chi(z \cdot \xi))\,d\mu_{K^n}(z) =
\|\xi\|_K^\alpha$. -/
theorem vladimirovCharKernel_integral {n : ℕ} (hn : 1 ≤ n) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ) {α : ℝ}
    (hα : 0 < α) (ξ : Fin n → K) :
    vladimirovConst K n α •
      ∫ z : Fin n → K, ((localVecNorm K z : ℝ) ^ (-(n + α : ℝ))) •
        (1 - χ (dotBilin K n z ξ)) ∂(localVecHaar K n) =
      (((localVecNorm K ξ : ℝ) ^ α : ℝ) : ℂ) := by
  by_cases hξ0 : ξ = 0
  · subst hξ0; simp [Real.zero_rpow hα.ne']
  obtain ⟨m, hm⟩ := exists_mem_localVecSphere_of_ne_zero hξ0
  let μ := localVecHaar K n
  let F : (Fin n → K) → ℂ :=
    fun z ↦ ((localVecNorm K z : ℝ) ^ (-(n + α : ℝ))) • (1 - χ (dotBilin K n z ξ))
  have hF_int : Integrable F μ := integrable_vladimirovCharKernel hn hχ hα ξ
  let B : Set (Fin n → K) := localLatticeBox K n (-m)
  let B' : Set (Fin n → K) := localLatticeBox K n (-m - 1)
  have hF_zero_B : ∫ z in B, F z ∂μ = 0 := setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
    dsimp only [F]; rw [hχ.apply_of_mem_integer
      (dotBilin_mem_integer_of_mem_localLatticeBox_of_mem_sphere hz hm), sub_self, smul_zero]
  have hB'_split : ∫ z in B', F z ∂μ = ∫ z in localVecSphere K n (-m - 1), F z ∂μ := by
    have hunion := setIntegral_union (disjoint_sdiff_self_left : Disjoint (B' \ B) B)
      (isOpen_localLatticeBox n _).measurableSet hF_int.integrableOn hF_int.integrableOn
    rw [Set.sdiff_union_of_subset (localLatticeBox_antitone n (by omega)), hF_zero_B, add_zero,
      show B' \ B = localVecSphere K n (-m - 1) by
        rw [localVecSphere_eq_sdiff, show (-m - 1 : ℤ) + 1 = -m by omega]] at hunion
    exact hunion
  have hq0 := residueCard_pos_real (K := K)
  have hint_sub (k : ℤ) : ∫ z in localVecSphere K n k, (1 - χ (dotBilin K n z ξ)) ∂μ =
      ((μ.real (localVecSphere K n k) : ℝ) : ℂ) -
        ∫ z in localVecSphere K n k, χ (dotBilin K n z ξ) ∂μ := by
    rw [integral_sub (integrableOn_const (isCompact_localVecSphere n _).measure_ne_top)
      ((continuous_addChar_dotBilin_left hχ ξ).continuousOn.integrableOn_compact
        (μ := μ) (isCompact_localVecSphere n _)), setIntegral_const, Complex.real_smul, mul_one]
  have h_mid : ∫ z in localVecSphere K n (-m - 1), F z ∂μ =
      (((Nat.card 𝓀[K] : ℝ) ^ (-((m + 1 : ℝ) * α)) : ℝ) : ℂ) := by
    have hconst : Set.EqOn F (fun z ↦
        (((Nat.card 𝓀[K] : ℝ) ^ (-(n + α : ℝ) * (m + 1 : ℝ)) : ℝ) : ℂ) *
          (1 - χ (dotBilin K n z ξ))) (localVecSphere K n (-m - 1)) := fun z hz ↦ by
      dsimp only [F]; rw [Complex.real_smul, localVecNorm_rpow_of_mem_localVecSphere hz]
      congr 3; push_cast; ring
    rw [setIntegral_congr_fun (measurableSet_localVecSphere n _) hconst, integral_const_mul,
      hint_sub (-m - 1), integral_localVecSphere_addChar_dotBilin hχ hm (-m - 1),
      ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    have hq_ne : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hpow1 : (Nat.card 𝓀[K] : ℂ) ^ (-((n : ℤ) * (-m - 1))) =
        (Nat.card 𝓀[K] : ℂ) ^ ((n : ℤ) * m) * (Nat.card 𝓀[K] : ℂ) ^ (n : ℤ) := by
      rw [← zpow_add₀ hq_ne]; congr 1; ring
    have hpow3 : (((Nat.card 𝓀[K] : ℝ) ^ ((n : ℝ) * (m + 1 : ℝ)) : ℝ) : ℂ) =
        (Nat.card 𝓀[K] : ℂ) ^ ((n : ℤ) * m) * (Nat.card 𝓀[K] : ℂ) ^ (n : ℤ) := by
      symm; rw [← zpow_add₀ hq_ne, ← Complex.ofReal_natCast, ← Complex.ofReal_zpow,
        ← Real.rpow_intCast]; congr 2; push_cast; ring
    rw [show ((μ.real (localVecSphere K n (-m - 1)) : ℝ) : ℂ) -
        (-((Nat.card 𝓀[K] : ℂ) ^ ((n : ℤ) * m))) =
        (((Nat.card 𝓀[K] : ℝ) ^ ((n : ℝ) * (m + 1 : ℝ)) : ℝ) : ℂ) by
      rw [localVecHaar_real_localVecSphere, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_zpow, Complex.ofReal_zpow, Complex.ofReal_natCast,
        hpow3, sub_neg_eq_add, sub_mul, one_mul, hpow1, mul_left_comm,
        ← zpow_add₀ hq_ne (-(n : ℤ)) (n : ℤ), neg_add_cancel, zpow_zero, mul_one]; ring,
      ← Complex.ofReal_mul, ← Real.rpow_add hq0]; congr 2; ring
  have h_tail : ∫ z in B'ᶜ, F z ∂μ =
      ((((1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) / ((Nat.card 𝓀[K] : ℝ) ^ α - 1)) *
        (Nat.card 𝓀[K] : ℝ) ^ (((-m - 1 : ℤ) : ℝ) * α) : ℝ) : ℂ) := by
    let sk (j : ℕ) : ℤ := -m - 1 - 1 - j
    have hcomp_eq : B'ᶜ = ⋃ j : ℕ, localVecSphere K n (sk j) :=
      compl_localLatticeBox_eq_iUnion n (-m - 1)
    have hsph_eq (j : ℕ) : ∫ z in localVecSphere K n (sk j), F z ∂μ =
        ∫ z in localVecSphere K n (sk j),
          (((localVecNorm K z : ℝ) ^ (-(n + α : ℝ)) : ℝ) : ℂ) ∂μ := by
      let c : ℂ := (((Nat.card 𝓀[K] : ℝ) ^ (-(sk j : ℝ) * -(n + α : ℝ)) : ℝ) : ℂ)
      have h1 : Set.EqOn F (fun z ↦ c * (1 - χ (dotBilin K n z ξ)))
          (localVecSphere K n (sk j)) := fun z hz ↦ by
        dsimp only [F, c]; rw [Complex.real_smul, localVecNorm_rpow_of_mem_localVecSphere hz]
      have h2 : Set.EqOn (fun _ ↦ c)
          (fun z : Fin n → K ↦ (((localVecNorm K z : ℝ) ^ (-(n + α : ℝ)) : ℝ) : ℂ))
          (localVecSphere K n (sk j)) := fun z hz ↦ by
        dsimp only [c]; rw [localVecNorm_rpow_of_mem_localVecSphere hz]
      rw [setIntegral_congr_fun (measurableSet_localVecSphere n _) h1,
        ← setIntegral_congr_fun (measurableSet_localVecSphere n _) h2, integral_const_mul,
        hint_sub (sk j), integral_localVecSphere_addChar_dotBilin hχ hm (sk j),
        ite_eq_right_iff.mpr (fun h ↦ by dsimp [sk] at h; omega),
        ite_eq_right_iff.mpr (fun h ↦ by dsimp [sk] at h; omega),
        sub_zero, setIntegral_const, Complex.real_smul, mul_comm]
    have hsph_int : IntegrableOn (fun z : Fin n → K ↦ (localVecNorm K z : ℝ) ^ (-(n + α : ℝ)))
        (⋃ j : ℕ, localVecSphere K n (sk j)) μ := hcomp_eq ▸
      integrableOn_compl_localLatticeBox_localVecNorm_rpow (K := K) (n := n) (-m - 1) hα
    rw [hcomp_eq, integral_iUnion (fun j : ℕ ↦ measurableSet_localVecSphere n (sk j))
      (fun _ _ h ↦ pairwiseDisjoint_localVecSphere n (by dsimp [sk]; omega)) hF_int.integrableOn]
    simp_rw [hsph_eq]
    rw [← integral_iUnion (fun j : ℕ ↦ measurableSet_localVecSphere n (sk j))
        (fun _ _ h ↦ pairwiseDisjoint_localVecSphere n (by dsimp [sk]; omega)) hsph_int.ofReal,
      ← hcomp_eq, integral_complex_ofReal,
      integral_compl_localLatticeBox_localVecNorm_rpow hn (-m - 1) hα]
  rw [vladimirovConst_def, Complex.real_smul,
    (integral_add_compl (isOpen_localLatticeBox n _).measurableSet hF_int).symm,
    hB'_split, h_mid, h_tail, localVecNorm_rpow_of_mem_localVecSphere hm α,
    ← Complex.ofReal_add, ← Complex.ofReal_mul]
  congr 1
  have hq1 := residueCard_gt_one_real (K := K)
  have hq_α_gt1 : 1 < (Nat.card 𝓀[K] : ℝ) ^ α := Real.one_lt_rpow hq1 hα
  have hden_ne : 1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - n) ≠ 0 :=
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith))).ne'
  have hqd_ne : (Nat.card 𝓀[K] : ℝ) ^ α - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ)) ≠ 0 := by
    have hle1 : (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hq1.le (by omega)
    linarith
  rw [show (Nat.card 𝓀[K] : ℝ) ^ (-((m + 1 : ℝ) * α)) =
      (Nat.card 𝓀[K] : ℝ) ^ (-(m : ℝ) * α) * ((Nat.card 𝓀[K] : ℝ) ^ α)⁻¹ by
      rw [← Real.rpow_neg hq0.le, ← Real.rpow_add hq0]; congr 1; ring,
    show (Nat.card 𝓀[K] : ℝ) ^ (((-m - 1 : ℤ) : ℝ) * α) =
      (Nat.card 𝓀[K] : ℝ) ^ (-(m : ℝ) * α) * ((Nat.card 𝓀[K] : ℝ) ^ α)⁻¹ by
      rw [← Real.rpow_neg hq0.le, ← Real.rpow_add hq0]; congr 1; push_cast; ring,
    show (Nat.card 𝓀[K] : ℝ) ^ (-α - n) =
      ((Nat.card 𝓀[K] : ℝ) ^ α)⁻¹ * (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ)) by
      rw [← Real.rpow_neg hq0.le, ← Real.rpow_intCast (Nat.card 𝓀[K] : ℝ), ← Real.rpow_add hq0]
      congr 1; push_cast; ring]
  field_simp [(by linarith : (Nat.card 𝓀[K] : ℝ) ^ α - 1 ≠ 0), hden_ne,
    (by linarith : (Nat.card 𝓀[K] : ℝ) ^ α ≠ 0), hqd_ne]; ring

end FourierKernel

/-! ### Sobolev Multiplier Operators and Pointwise Singular Coincidence -/

section VladimirovMultiplier

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma localVecNorm_rpow_le_localVecBracket_pow {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (ξ : Fin n → K) :
    (localVecNorm K ξ : ℝ) ^ α ≤ localVecBracket K ξ ^ Nat.ceil α :=
  (Real.rpow_le_rpow (NNRat.cast_nonneg _) (localVecNorm_le_localVecBracket ξ) hα).trans
    ((Real.rpow_le_rpow_of_exponent_le (one_le_localVecBracket ξ) (Nat.le_ceil α)).trans_eq
      (Real.rpow_natCast _ _))

private lemma continuous_localVecNorm_rpow {n : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    Continuous (fun ξ : Fin n → K ↦ (localVecNorm K ξ : ℝ) ^ α) :=
  (Real.continuous_rpow_const hα).comp (continuous_nnrat_coe.comp (continuous_localVecNorm K n))

private lemma vladimirovMultiplier_weighted_bound {n : ℕ} (ℓ : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (g : (Fin n → K) → ℂ) (ξ : Fin n → K) :
    (localVecBracket K ξ ^ ℓ) * ‖(((localVecNorm K ξ : ℝ) ^ α : ℝ) : ℂ) * g ξ‖ ^ 2 ≤
      (localVecBracket K ξ ^ (ℓ + 2 * Nat.ceil α)) * ‖g ξ‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (NNRat.cast_nonneg _) _), mul_pow, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (Real.rpow_nonneg (NNRat.cast_nonneg _) _)
    (localVecNorm_rpow_le_localVecBracket_pow hα ξ) 2).trans_eq
    (by rw [← pow_mul, mul_comm])) (pow_nonneg (localVecBracket_pos ξ).le _)

private lemma integrable_weighted_vladimirovMultiplier {n ℓ ℓ' : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ) {α : ℝ}
    (hα : 0 ≤ α) (u : LocalVecSobolevSpace K n χ hχ (ℓ' + 2 * Nat.ceil α)) (hℓ : ℓ ≤ ℓ') :
    Integrable (fun ξ : Fin n → K ↦ (localVecBracket K ξ ^ ℓ) *
      ‖(((localVecNorm K ξ : ℝ) ^ α : ℝ) : ℂ) *
        (localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) ξ‖ ^ 2) (localVecHaar K n) := by
  let g : (Fin n → K) → ℂ := localVecFourierLp K n χ hχ u.toL2
  have hsm : AEStronglyMeasurable
      (fun ξ : Fin n → K ↦ (((localVecNorm K ξ : ℝ) ^ α : ℝ) : ℂ) * g ξ) (localVecHaar K n) :=
    (Complex.continuous_ofReal.comp (continuous_localVecNorm_rpow hα)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _)
  refine ((mem_localVecSobolevSubmodule_iff_integrable hχ).mp
    ((mem_localVecSobolevSubmodule_iff hχ).mpr u.mem_sobolev)).mono'
    (((continuous_localVecBracket K n).pow ℓ).aestronglyMeasurable.mul (hsm.norm.pow 2))
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (localVecBracket_pos ξ).le _) (sq_nonneg _))]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_localVecBracket ξ) hℓ)
    (sq_nonneg _)).trans (vladimirovMultiplier_weighted_bound ℓ' hα g ξ)

private lemma memLp_vladimirovMultiplier_fourierLp {n ℓ : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 0 ≤ α) (u : LocalVecSobolevSpace K n χ hχ (ℓ + 2 * Nat.ceil α)) :
    MemLp (fun ξ : Fin n → K ↦ (((localVecNorm K ξ : ℝ) ^ α : ℝ) : ℂ) *
      (localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) ξ) 2 (localVecHaar K n) := by
  refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
  · exact ((Complex.continuous_ofReal.comp
        (continuous_localVecNorm_rpow hα)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable _)
  · simpa only [pow_zero, one_mul] using
      integrable_weighted_vladimirovMultiplier hχ hα u (Nat.zero_le ℓ)

private noncomputable def vladimirovSobolevMap {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 0 ≤ α) (ℓ : ℕ) (u : LocalVecSobolevSpace K n χ hχ (ℓ + 2 * Nat.ceil α)) :
    LocalVecSobolevSpace K n χ hχ ℓ :=
  let h : (Fin n → K) → ℂ := fun ξ ↦ (((localVecNorm K ξ : ℝ) ^ α : ℝ) : ℂ) *
    (localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) ξ
  let v_L2 : Lp ℂ 2 (localVecHaar K n) :=
    (localVecFourierLp K n χ hχ).symm ((memLp_vladimirovMultiplier_fourierLp hχ hα u).toLp h)
  LocalVecSobolevSpace.ofMem v_L2 (by
    rw [mem_localVecSobolevSubmodule_iff_integrable hχ]
    have hae : (localVecFourierLp K n χ hχ v_L2 : (Fin n → K) → ℂ) =ᵐ[localVecHaar K n] h := by
      dsimp only [v_L2]; rw [(localVecFourierLp K n χ hχ).apply_symm_apply]
      exact (memLp_vladimirovMultiplier_fourierLp hχ hα u).coeFn_toLp
    exact (integrable_weighted_vladimirovMultiplier hχ hα u le_rfl).congr
      (hae.mono fun ξ hξ ↦ by dsimp only; rw [hξ]))

private lemma fourier_vladimirovSobolevMap {n ℓ : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 0 ≤ α) (u : LocalVecSobolevSpace K n χ hχ (ℓ + 2 * Nat.ceil α)) :
    (localVecFourierLp K n χ hχ (vladimirovSobolevMap hχ hα ℓ u).toL2 :
      (Fin n → K) → ℂ) =ᵐ[localVecHaar K n]
      fun ξ ↦ (((localVecNorm K ξ : ℝ) ^ α : ℝ) : ℂ) *
        (localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) ξ := by
  dsimp only [vladimirovSobolevMap]
  rw [LocalVecSobolevSpace.toL2_ofMem, (localVecFourierLp K n χ hχ).apply_symm_apply]
  exact (memLp_vladimirovMultiplier_fourierLp hχ hα u).coeFn_toLp

private lemma norm_vladimirovSobolevMap_le {n ℓ : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 0 ≤ α) (u : LocalVecSobolevSpace K n χ hχ (ℓ + 2 * Nat.ceil α)) :
    ‖vladimirovSobolevMap hχ hα ℓ u‖ ≤ ‖u‖ := by
  have hsq : ‖vladimirovSobolevMap hχ hα ℓ u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [localVecSobolevSpace_norm_sq_eq_integral, localVecSobolevSpace_norm_sq_eq_integral]
    let g : (Fin n → K) → ℂ := localVecFourierLp K n χ hχ u.toL2
    have hae : (fun ξ ↦ (localVecBracket K ξ ^ ℓ) * ‖(localVecFourierLp K n χ hχ
        (vladimirovSobolevMap hχ hα ℓ u).toL2 : (Fin n → K) → ℂ) ξ‖ ^ 2) =ᵐ[localVecHaar K n]
        fun ξ ↦ (localVecBracket K ξ ^ ℓ) * ‖(((localVecNorm K ξ : ℝ) ^ α : ℝ) : ℂ) * g ξ‖ ^ 2 :=
      (fourier_vladimirovSobolevMap hχ hα u).mono fun ξ hξ ↦ by dsimp only; rw [hξ]
    rw [integral_congr_ae hae]
    exact integral_mono (integrable_weighted_vladimirovMultiplier hχ hα u le_rfl)
      ((mem_localVecSobolevSubmodule_iff_integrable hχ).mp
        ((mem_localVecSobolevSubmodule_iff hχ).mpr u.mem_sobolev))
      (vladimirovMultiplier_weighted_bound ℓ hα g)
  nlinarith [norm_nonneg (vladimirovSobolevMap hχ hα ℓ u), norm_nonneg u]

variable (K) in
/-- Continuous linear Vladimirov Fourier multiplier operator
$\mathcal{H}_{\ell + 2\lceil\alpha\rceil}(K^n) \to \mathcal{H}_\ell(K^n)$. -/
noncomputable def vladimirovSobolevCLM (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ)
    (α : ℝ) (hα : 0 ≤ α) (ℓ : ℕ) :
    LocalVecSobolevSpace K n χ hχ (ℓ + 2 * Nat.ceil α) →L[ℂ] LocalVecSobolevSpace K n χ hχ ℓ :=
  LinearMap.mkContinuous
    { toFun := vladimirovSobolevMap hχ hα ℓ
      map_add' := fun u v ↦ by
        apply LocalVecSobolevSpace.ext_toL2; apply (localVecFourierLp K n χ hχ).injective; ext1
        have hae : (localVecFourierLp K n χ hχ (u + v).toL2 : (Fin n → K) → ℂ) =ᵐ[
            localVecHaar K n] fun ξ ↦ (localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) ξ +
              (localVecFourierLp K n χ hχ v.toL2 : (Fin n → K) → ℂ) ξ := by
          rw [LocalVecSobolevSpace.toL2_add, map_add]; exact Lp.coeFn_add _ _
        filter_upwards [fourier_vladimirovSobolevMap hχ hα (u + v),
          fourier_vladimirovSobolevMap hχ hα u, fourier_vladimirovSobolevMap hχ hα v, hae,
          Lp.coeFn_add (localVecFourierLp K n χ hχ (vladimirovSobolevMap hχ hα ℓ u).toL2)
            (localVecFourierLp K n χ hχ (vladimirovSobolevMap hχ hα ℓ v).toL2)]
          with ξ h1 h2 h3 h4 h5
        rw [LocalVecSobolevSpace.toL2_add, map_add, h5, Pi.add_apply, h1, h2, h3, h4]; ring
      map_smul' := fun c u ↦ by
        apply LocalVecSobolevSpace.ext_toL2; apply (localVecFourierLp K n χ hχ).injective; ext1
        have hae : (localVecFourierLp K n χ hχ (c • u).toL2 : (Fin n → K) → ℂ) =ᵐ[
            localVecHaar K n] fun ξ ↦
              c * (localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) ξ := by
          rw [LocalVecSobolevSpace.toL2_smul, map_smul]; exact Lp.coeFn_smul c _
        filter_upwards [fourier_vladimirovSobolevMap hχ hα (c • u),
          fourier_vladimirovSobolevMap hχ hα u, hae,
          Lp.coeFn_smul c (localVecFourierLp K n χ hχ (vladimirovSobolevMap hχ hα ℓ u).toL2)]
          with ξ h1 h2 h3 h4
        rw [RingHom.id_apply, LocalVecSobolevSpace.toL2_smul, map_smul, h4, Pi.smul_apply,
          smul_eq_mul, h1, h2, h3]; ring }
    1 fun u ↦ by simpa only [one_mul, LinearMap.coe_mk, AddHom.coe_mk] using
      norm_vladimirovSobolevMap_le hχ hα u

/-- Fourier multiplier characterization of `vladimirovSobolevCLM`. -/
theorem fourier_vladimirovSobolevCLM {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 0 ≤ α) (ℓ : ℕ) (u : LocalVecSobolevSpace K n χ hχ (ℓ + 2 * Nat.ceil α)) :
    (localVecFourierLp K n χ hχ (vladimirovSobolevCLM K n χ hχ α hα ℓ u).toL2 :
      (Fin n → K) → ℂ) =ᵐ[localVecHaar K n]
      fun ξ ↦ (((localVecNorm K ξ : ℝ) ^ α : ℝ) : ℂ) *
        (localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) ξ :=
  fourier_vladimirovSobolevMap hχ hα u

/-- Contraction bound `‖vladimirovSobolevCLM K n χ hχ α hα ℓ u‖ ≤ ‖u‖`. -/
theorem norm_vladimirovSobolevCLM_le {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 0 ≤ α) (ℓ : ℕ) (u : LocalVecSobolevSpace K n χ hχ (ℓ + 2 * Nat.ceil α)) :
    ‖vladimirovSobolevCLM K n χ hχ α hα ℓ u‖ ≤ ‖u‖ :=
  norm_vladimirovSobolevMap_le hχ hα u

private lemma toL2_vladimirovSobolevCLM_toSobolev {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 0 ≤ α) (ℓ : ℕ) (u : LocalVecSmoothSobolev K n χ hχ) :
    (vladimirovSobolevCLM K n χ hχ α hα ℓ (u.toSobolev (ℓ + 2 * Nat.ceil α))).toL2 =
      (vladimirovSobolevCLM K n χ hχ α hα 0 (u.toSobolev (0 + 2 * Nat.ceil α))).toL2 := by
  apply (localVecFourierLp K n χ hχ).injective; ext1
  filter_upwards [fourier_vladimirovSobolevCLM hχ hα ℓ (u.toSobolev (ℓ + 2 * Nat.ceil α)),
    fourier_vladimirovSobolevCLM hχ hα 0 (u.toSobolev (0 + 2 * Nat.ceil α))] with ξ h1 h2
  rw [h1, h2, LocalVecSmoothSobolev.toL2_toSobolev, LocalVecSmoothSobolev.toL2_toSobolev]

variable (K) in
/-- Continuous linear Vladimirov--Taibleson operator
$D^\alpha : \mathcal{H}_\infty(K^n) \to \mathcal{H}_\infty(K^n)$ for $\alpha \ge 0$. -/
noncomputable def vladimirovSmoothOp (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ)
    (α : ℝ) (hα : 0 ≤ α) :
    LocalVecSmoothSobolev K n χ hχ →L[ℂ] LocalVecSmoothSobolev K n χ hχ :=
  let L : LocalVecSmoothSobolev K n χ hχ →ₗ[ℂ] LocalVecSmoothSobolev K n χ hχ :=
    { toFun := fun u ↦ LocalVecSmoothSobolev.ofMem
        (vladimirovSobolevCLM K n χ hχ α hα 0 (u.toSobolev (0 + 2 * Nat.ceil α))).toL2
        ((mem_localVecSmoothSobolevSubmodule_iff hχ).mpr fun ℓ ↦ by
          rw [← toL2_vladimirovSobolevCLM_toSobolev hχ hα ℓ u,
            mem_localVecSobolevSubmodule_iff hχ]
          exact (vladimirovSobolevCLM K n χ hχ α hα ℓ _).mem_sobolev)
      map_add' := fun u v ↦ LocalVecSmoothSobolev.ext_toL2 (by
        simp only [LocalVecSmoothSobolev.toL2_ofMem, LocalVecSmoothSobolev.toL2_add, map_add,
          LocalVecSobolevSpace.toL2_add])
      map_smul' := fun c u ↦ LocalVecSmoothSobolev.ext_toL2 (by
        simp only [RingHom.id_apply, LocalVecSmoothSobolev.toL2_ofMem,
          LocalVecSmoothSobolev.toL2_smul, map_smul, LocalVecSobolevSpace.toL2_smul]) }
  ContinuousLinearMap.mk L <| continuous_iff_continuousAt.mpr fun u₀ ↦ by
    change Tendsto L (𝓝 u₀) (𝓝 (L u₀))
    rw [LocalVecSmoothSobolev.tendsto_iff_forall_tendsto_toSobolev]; intro ℓ
    have hcomp : (fun u : LocalVecSmoothSobolev K n χ hχ ↦ (L u).toSobolev ℓ) =
        fun u ↦ vladimirovSobolevCLM K n χ hχ α hα ℓ (u.toSobolev (ℓ + 2 * Nat.ceil α)) := by
      funext u; apply LocalVecSobolevSpace.ext_toL2; rw [LocalVecSmoothSobolev.toL2_toSobolev ℓ]
      change (LocalVecSmoothSobolev.ofMem _ _).toL2 = _
      rw [LocalVecSmoothSobolev.toL2_ofMem, toL2_vladimirovSobolevCLM_toSobolev hχ hα ℓ u]
    rw [congrFun hcomp u₀, hcomp]
    exact ((vladimirovSobolevCLM K n χ hχ α hα ℓ).continuous.comp
      (LocalVecSmoothSobolev.continuous_toSobolev (ℓ + 2 * Nat.ceil α))).continuousAt.tendsto

/-- Compatibility of `vladimirovSmoothOp` with the Sobolev projections `toSobolev ℓ`. -/
@[simp, grind =]
theorem toSobolev_vladimirovSmoothOp {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 0 ≤ α) (u : LocalVecSmoothSobolev K n χ hχ) (ℓ : ℕ) :
    (vladimirovSmoothOp K n χ hχ α hα u).toSobolev ℓ =
      vladimirovSobolevCLM K n χ hχ α hα ℓ (u.toSobolev (ℓ + 2 * Nat.ceil α)) := by
  apply LocalVecSobolevSpace.ext_toL2; rw [LocalVecSmoothSobolev.toL2_toSobolev ℓ]
  change (LocalVecSmoothSobolev.ofMem _ _).toL2 = _
  rw [LocalVecSmoothSobolev.toL2_ofMem, toL2_vladimirovSobolevCLM_toSobolev hχ hα ℓ u]

/-- Sobolev norm bound `‖(vladimirovSmoothOp ... u).toSobolev ℓ‖ ≤ ‖u.toSobolev (ℓ + 2⌈α⌉)‖`.
-/
theorem norm_toSobolev_vladimirovSmoothOp_le {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 0 ≤ α) (u : LocalVecSmoothSobolev K n χ hχ) (ℓ : ℕ) :
    ‖(vladimirovSmoothOp K n χ hχ α hα u).toSobolev ℓ‖ ≤
      ‖u.toSobolev (ℓ + 2 * Nat.ceil α)‖ := by
  rw [toSobolev_vladimirovSmoothOp]
  exact norm_vladimirovSobolevCLM_le hχ hα ℓ (u.toSobolev (ℓ + 2 * Nat.ceil α))

/-- A.e. Fourier multiplier formula for `vladimirovSmoothOp`:
$\widehat{D^\alpha u}(\xi) = \|\xi\|_K^\alpha \widehat{u}(\xi)$. -/
theorem fourier_vladimirovSmoothOp {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 0 ≤ α) (u : LocalVecSmoothSobolev K n χ hχ) :
    (localVecFourierLp K n χ hχ (vladimirovSmoothOp K n χ hχ α hα u).toL2 :
      (Fin n → K) → ℂ) =ᵐ[localVecHaar K n]
      fun ξ ↦ (((localVecNorm K ξ : ℝ) ^ α : ℝ) : ℂ) *
        (localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) ξ := by
  rw [← LocalVecSmoothSobolev.toL2_toSobolev 0, toSobolev_vladimirovSmoothOp]
  filter_upwards [fourier_vladimirovSobolevCLM hχ hα 0 (u.toSobolev (0 + 2 * Nat.ceil α))]
    with ξ hξ
  simpa only [LocalVecSmoothSobolev.toL2_toSobolev] using hξ

/-- Injectivity of `vladimirovSmoothOp` on $\mathcal{H}_\infty(K^n)$ for $n \ge 1$ and
$\alpha > 0$. -/
theorem injective_vladimirovSmoothOp {n : ℕ} (hn : 1 ≤ n) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 0 < α) :
    Function.Injective (vladimirovSmoothOp K n χ hχ α hα.le) := by
  rw [injective_iff_map_eq_zero]; intro u hu
  have hzero : (localVecFourierLp K n χ hχ (vladimirovSmoothOp K n χ hχ α hα.le u).toL2 :
      (Fin n → K) → ℂ) =ᵐ[localVecHaar K n] 0 := by
    rw [hu, LocalVecSmoothSobolev.toL2_zero, map_zero]; exact Lp.coeFn_zero ℂ 2 (localVecHaar K n)
  have hne0 : ∀ᵐ ξ : Fin n → K ∂(localVecHaar K n), ξ ≠ 0 := by
    rw [ae_iff]; simpa using localVecHaar_singleton_eq_zero hn (0 : Fin n → K)
  have hu_ae : (localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) =ᵐ[localVecHaar K n] 0 := by
    filter_upwards [fourier_vladimirovSmoothOp hχ hα.le u, hzero, hne0] with ξ h1 h2 hξ0
    rw [h2, Pi.zero_apply] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos (NNRat.cast_pos.mpr (localVecNorm_pos_iff.mpr hξ0)) α).ne')
  exact LocalVecSmoothSobolev.ext_toL2 ((localVecFourierLp K n χ hχ).injective (by
    simpa using Lp.ext (hu_ae.trans (Lp.coeFn_zero ℂ 2 (localVecHaar K n)).symm)))

/-- **Pointwise coincidence on $\mathcal{H}_\infty(K^n)$:** for $n \ge 1$, $\alpha > 0$, and
$u \in \mathcal{H}_\infty(K^n)$, the singular integral $D^\alpha \widetilde{u}(x)$ coincides
everywhere with the continuous representative of the Fourier multiplier operator
`vladimirovSmoothOp`. -/
theorem vladimirovSingularOp_eq_vladimirovSmoothOp {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)] {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {α : ℝ} (hα : 0 < α)
    (u : LocalVecSmoothSobolev K n χ hχ) (x : Fin n → K) :
    vladimirovSingularOp K n α u.toC0 x = (vladimirovSmoothOp K n χ hχ α hα.le u).toC0 x := by
  let μ := localVecHaar K n
  let g : (Fin n → K) → ℂ := localVecFourierLp K n χ hχ u.toL2
  have hi (w : Fin n → K) : Integrable (fun ξ ↦ g ξ * χ (-(dotBilin K n ξ w))) μ :=
    u.integrable_fourierLp.norm.mono ((Lp.aestronglyMeasurable _).mul
      (hχ.continuous.comp (by simp_rw [dotBilin_apply]; fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ by rw [norm_mul, hχ.norm_apply_eq_one, mul_one, norm_norm])
  have hdiff (z : Fin n → K) : u.toC0 x - u.toC0 (x - z) =
      ∫ ξ, χ (-(dotBilin K n ξ x)) * (1 - χ (dotBilin K n z ξ)) * g ξ ∂μ := by
    rw [u.toC0_apply, u.toC0_apply, localVecFourierInv_apply, localVecFourierInv_apply,
      ← integral_sub (hi x) (hi (x - z))]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_); dsimp only
    rw [show χ (-(dotBilin K n ξ (x - z))) = χ (-(dotBilin K n ξ x)) * χ (dotBilin K n z ξ) by
      rw [← AddChar.map_add_eq_mul, dotBilin_comm z ξ]; congr 1; rw [map_sub]; ring]; ring
  let F : (Fin n → K) × (Fin n → K) → ℂ := fun p ↦
    ((localVecNorm K p.2 : ℝ) ^ (-(n + α : ℝ))) •
      (χ (-(dotBilin K n p.1 x)) * (1 - χ (dotBilin K n p.2 p.1)) * g p.1)
  have hF_asm : AEStronglyMeasurable F (μ.prod μ) := by
    have hc : Continuous (fun p : (Fin n → K) × (Fin n → K) ↦
        χ (-(dotBilin K n p.1 x)) * (1 - χ (dotBilin K n p.2 p.1))) :=
      (hχ.continuous.comp (by simp_rw [dotBilin_apply]; fun_prop)).mul
        (continuous_const.sub (hχ.continuous.comp (by simp_rw [dotBilin_apply]; fun_prop)))
    exact ((measurable_localVecNorm_real n).comp
        continuous_snd.measurable).pow_const _ |>.aestronglyMeasurable.smul
      (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _).comp_fst)
  have hF_slice (ξ : Fin n → K) : (fun z ↦ F (ξ, z)) = fun z ↦ (χ (-(dotBilin K n ξ x)) * g ξ) *
      (((localVecNorm K z : ℝ) ^ (-(n + α : ℝ))) • (1 - χ (dotBilin K n z ξ))) := by
    ext z; dsimp only [F]; simp only [Complex.real_smul]; ring
  have hF_int_prod : Integrable F (μ.prod μ) := by
    rw [integrable_prod_iff hF_asm]
    refine ⟨Eventually.of_forall fun ξ ↦ ?_, ?_⟩
    · rw [hF_slice ξ]; exact (integrable_vladimirovCharKernel hn hχ hα ξ).const_mul _
    · let M₀ : ℝ :=
        2 * ((1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) / ((Nat.card 𝓀[K] : ℝ) ^ α - 1))
      have hM₀ : 0 ≤ M₀ := mul_nonneg two_pos.le (div_nonneg (one_sub_residueCard_neg_pos hn).le
        (sub_pos.mpr (Real.one_lt_rpow residueCard_gt_one_real hα)).le)
      refine ((u.integrable_bracket_rpow_mul_fourierLp α).const_mul M₀).mono'
        hF_asm.norm.integral_prod_right' (Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      by_cases hξ0 : ξ = 0
      · subst hξ0; rw [show (fun z ↦ ‖F (0, z)‖) = fun _ ↦ 0 from funext fun z ↦ by simp [F],
          integral_zero]
        exact mul_nonneg hM₀ (mul_nonneg (Real.rpow_nonneg (localVecBracket_pos _).le _)
          (norm_nonneg _))
      obtain ⟨m, hm⟩ := exists_mem_localVecSphere_of_ne_zero hξ0
      have hint_norm : Integrable (fun z ↦ ‖F (ξ, z)‖) μ :=
        (hF_slice ξ ▸ (integrable_vladimirovCharKernel hn hχ hα ξ).const_mul _).norm
      have hB_zero : ∫ z in (localLatticeBox K n (-m) : Set (Fin n → K)), ‖F (ξ, z)‖ ∂μ = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
          dsimp only [F]; rw [hχ.apply_of_mem_integer
            (dotBilin_mem_integer_of_mem_localLatticeBox_of_mem_sphere hz hm),
            sub_self, mul_zero, zero_mul, smul_zero, norm_zero]
      rw [← integral_add_compl (isOpen_localLatticeBox n _).measurableSet hint_norm,
        hB_zero, zero_add]
      have hdom_out : ∫ z in (localLatticeBox K n (-m) : Set (Fin n → K))ᶜ, ‖F (ξ, z)‖ ∂μ ≤
          ∫ z in (localLatticeBox K n (-m) : Set (Fin n → K))ᶜ,
            (2 * ‖g ξ‖) * (localVecNorm K z : ℝ) ^ (-(n + α : ℝ)) ∂μ := by
        refine setIntegral_mono hint_norm.integrableOn
          ((integrableOn_compl_localLatticeBox_localVecNorm_rpow (K := K) (-m) hα).const_mul _)
          fun z ↦ ?_
        have h12 : ‖1 - χ (dotBilin K n z ξ)‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by rw [norm_one, hχ.norm_apply_eq_one]; norm_num)
        dsimp only [F]
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (NNRat.cast_nonneg _) _),
          norm_mul, norm_mul, hχ.norm_apply_eq_one, one_mul, mul_comm (2 * ‖g ξ‖) _]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h12 (norm_nonneg (g ξ)))
          (Real.rpow_nonneg (NNRat.cast_nonneg _) _)
      rw [integral_const_mul,
        integral_compl_localLatticeBox_localVecNorm_rpow hn (-m) hα] at hdom_out
      refine hdom_out.trans ?_
      rw [show ((-m : ℤ) : ℝ) = -(m : ℝ) from Int.cast_neg m,
        ← localVecNorm_rpow_of_mem_localVecSphere hm α,
        show 2 * ‖g ξ‖ * (((1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) /
          ((Nat.card 𝓀[K] : ℝ) ^ α - 1)) * (localVecNorm K ξ : ℝ) ^ α) =
          M₀ * ((localVecNorm K ξ : ℝ) ^ α * ‖g ξ‖) by dsimp only [M₀]; ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (NNRat.cast_nonneg _) (localVecNorm_le_localVecBracket ξ) hα.le)
        (norm_nonneg (g ξ))) hM₀
  have hsing_z : vladimirovSingularOp K n α u.toC0 x =
      vladimirovConst K n α • ∫ z, ∫ ξ, F (ξ, z) ∂μ ∂μ := by
    rw [vladimirovSingularOp_apply]; congr 1
    rw [← integral_sub_left_eq_self (fun y ↦
      ((localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ))) • (u.toC0 x - u.toC0 y)) μ x]
    exact integral_congr_ae (.of_forall fun z ↦ by
      dsimp only; rw [sub_sub_cancel, hdiff z, ← integral_smul])
  rw [hsing_z, ← integral_integral_swap hF_int_prod, ← integral_smul]
  have h_outer : (fun ξ ↦ vladimirovConst K n α • ∫ z, F (ξ, z) ∂μ) =
      fun ξ ↦ ((((localVecNorm K ξ : ℝ) ^ α : ℝ) : ℂ) * g ξ) * χ (-(dotBilin K n ξ x)) := by
    ext ξ; rw [hF_slice ξ, integral_const_mul, Complex.real_smul,
      show ((vladimirovConst K n α : ℝ) : ℂ) * (χ (-(dotBilin K n ξ x)) * g ξ *
          ∫ z, ((localVecNorm K z : ℝ) ^ (-(n + α : ℝ))) • (1 - χ (dotBilin K n z ξ)) ∂μ) =
        (χ (-(dotBilin K n ξ x)) * g ξ) * (vladimirovConst K n α •
          ∫ z, ((localVecNorm K z : ℝ) ^ (-(n + α : ℝ))) • (1 - χ (dotBilin K n z ξ)) ∂μ) by
        rw [Complex.real_smul]; ring,
      vladimirovCharKernel_integral hn hχ hα ξ]; ring
  have h_ae : (fun ξ ↦ ((((localVecNorm K ξ : ℝ) ^ α : ℝ) : ℂ) * g ξ) *
      χ (-(dotBilin K n ξ x))) =ᵐ[μ]
      fun ξ ↦ (localVecFourierLp K n χ hχ
        (vladimirovSmoothOp K n χ hχ α hα.le u).toL2 : (Fin n → K) → ℂ) ξ *
          χ (-(dotBilin K n ξ x)) :=
    (fourier_vladimirovSmoothOp hχ hα.le u).mono fun ξ hξ ↦ by dsimp only; rw [hξ]
  rw [h_outer, integral_congr_ae h_ae, ← localVecFourierInv_apply,
    LocalVecSmoothSobolev.toC0_apply]

private lemma fourierLp_ofLocalSchwartz_eq {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {φ : (Fin n → K) → ℂ} (hφ : φ ∈ localSchwartz (Fin n → K)) :
    (localVecFourierLp K n χ hχ
      (LocalVecSmoothSobolev.ofLocalSchwartz K n χ hχ ⟨φ, hφ⟩).toL2 :
      (Fin n → K) → ℂ) =ᵐ[localVecHaar K n] localVecFourier K n χ φ := by
  rw [LocalVecSmoothSobolev.toL2_ofLocalSchwartz, localSchwartzToLp_apply,
    localVecFourierLp_of_mem_localSchwartz hχ hφ]
  exact (localSchwartz_memLp _ (localVecFourier_mem_localSchwartz hχ hφ)).coeFn_toLp

private lemma toC0_ofLocalSchwartz_eq {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {φ : (Fin n → K) → ℂ} (hφ : φ ∈ localSchwartz (Fin n → K)) :
    ((LocalVecSmoothSobolev.ofLocalSchwartz K n χ hχ ⟨φ, hφ⟩).toC0 : (Fin n → K) → ℂ) = φ := by
  symm; refine (LocalVecSmoothSobolev.ofLocalSchwartz K n χ hχ
    ⟨φ, hφ⟩).eq_toC0_of_continuous_of_ae_eq hφ.1.continuous ?_
  rw [LocalVecSmoothSobolev.toL2_ofLocalSchwartz, localSchwartzToLp_apply]
  exact (localSchwartz_memLp _ hφ).coeFn_toLp.symm

/-- Pointwise coincidence of the singular Vladimirov operator with the Fourier multiplier
$\mathcal{F}_\chi^{-1}(\|\cdot\|_K^\alpha \widehat{\varphi})$ on $\mathcal{D}(K^n)$. -/
theorem vladimirovSingularOp_localSchwartz {n : ℕ} (hn : 1 ≤ n) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ) {α : ℝ}
    (hα : 0 < α) {φ : (Fin n → K) → ℂ} (hφ : φ ∈ localSchwartz (Fin n → K)) (x : Fin n → K) :
    vladimirovSingularOp K n α φ x =
      localVecFourierInv K n χ
        (fun ξ ↦ (((localVecNorm K ξ : ℝ) ^ α : ℝ) : ℂ) * localVecFourier K n χ φ ξ) x := by
  let u := LocalVecSmoothSobolev.ofLocalSchwartz K n χ hχ ⟨φ, hφ⟩
  have h_coinc := vladimirovSingularOp_eq_vladimirovSmoothOp hn hχ hα u x
  rw [toC0_ofLocalSchwartz_eq hχ hφ, LocalVecSmoothSobolev.toC0_apply] at h_coinc
  refine h_coinc.trans ?_
  rw [localVecFourierInv_apply, localVecFourierInv_apply]
  exact integral_congr_ae (by
    filter_upwards [fourier_vladimirovSmoothOp hχ hα.le u,
      fourierLp_ofLocalSchwartz_eq hχ hφ] with ξ h1 h2; rw [h1, h2])

/-- `vladimirovSmoothOp` preserves the real smooth Sobolev subspace
$\mathcal{H}_\infty^{\mathbb{R}}(K^n)$ for $n \ge 1$ and $\alpha > 0$. -/
theorem vladimirovSmoothOp_mem_real {n : ℕ} (hn : 1 ≤ n) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ) {α : ℝ}
    (hα : 0 < α) {u : LocalVecSmoothSobolev K n χ hχ}
    (hu : u ∈ LocalVecSmoothSobolev.localVecSmoothSobolevReal K n χ hχ) :
    vladimirovSmoothOp K n χ hχ α hα.le u ∈
      LocalVecSmoothSobolev.localVecSmoothSobolevReal K n χ hχ := by
  rw [LocalVecSmoothSobolev.mem_localVecSmoothSobolevReal_iff] at hu ⊢; intro x
  rw [← vladimirovSingularOp_eq_vladimirovSmoothOp hn hχ hα u x, vladimirovSingularOp_apply,
    Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have him : (∫ y : Fin n → K, ((localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ))) •
      (u.toC0 x - u.toC0 y) ∂(localVecHaar K n)).im = 0 := by
    change Complex.imCLM (∫ y : Fin n → K, ((localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ))) •
      (u.toC0 x - u.toC0 y) ∂(localVecHaar K n)) = 0
    rw [← Complex.imCLM.integral_comp_comm (u.integrable_vladimirovKernel hn hα x)]
    refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
    change (((localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ))) • (u.toC0 x - u.toC0 y)).im = 0
    rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.sub_im, hu x, hu y, sub_zero, mul_zero]
  rw [him, mul_zero]

end VladimirovMultiplier

/-! ### Non-Surjectivity and Non-Openness on $\mathcal{H}_\infty(K^n)$ -/

section IllPosedness

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma integerBox_eq_localLatticeBox_zero (n : ℕ) :
    (integerBox K (Fin n) : Set (Fin n → K)) = (localLatticeBox K n 0 : Set (Fin n → K)) := by
  ext z; rw [mem_integerBox_iff_localVecNorm_le_one, SetLike.mem_coe,
    mem_localLatticeBox_iff_localVecNorm_le, neg_zero, zpow_zero]

private lemma lintegral_integerBox_sdiff_zero_eq_tsum {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (p : ℝ) :
    ∫⁻ ξ in (integerBox K (Fin n)) \ {0},
        ENNReal.ofReal ((localVecNorm K ξ : ℝ) ^ p) ∂(localVecHaar K n) =
      (1 - (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(n : ℤ))) *
        ∑' k : ℕ, (ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ (-(n : ℝ) - p))) ^ k := by
  rw [integerBox_eq_localLatticeBox_zero,
    lintegral_localLatticeBox_sdiff_zero_localVecNorm_rpow 0 p]
  refine congrArg (_ * ·) (tsum_congr fun k ↦ ?_)
  rw [Int.cast_zero, zero_add, ← ENNReal.ofReal_pow (by positivity),
    ← Real.rpow_natCast ((Nat.card 𝓀[K] : ℝ) ^ (-(n : ℝ) - p)) k,
    ← Real.rpow_mul residueCard_pos_real.le]; congr 3; ring

private lemma false_of_fourier_eq_rpow_on_integerBox {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)] {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {α q : ℝ} (hα : 0 < α) (hq : 2 * (q - α) ≤ -(n : ℝ))
    (u : LocalVecSmoothSobolev K n χ hχ) {f : (Fin n → K) → ℂ}
    (hf_ae : (localVecFourierLp K n χ hχ
      (vladimirovSmoothOp K n χ hχ α hα.le u).toL2 : (Fin n → K) → ℂ) =ᵐ[localVecHaar K n] f)
    (hf_norm : ∀ ξ ∈ integerBox K (Fin n) \ ({0} : Set (Fin n → K)),
      ‖f ξ‖ = (localVecNorm K ξ : ℝ) ^ q) :
    False := by
  let μ := localVecHaar K n
  let h : (Fin n → K) → ℂ := localVecFourierLp K n χ hχ u.toL2
  have hfin := ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
    (Lp.memLp (localVecFourierLp K n χ hχ u.toL2))).hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm] at hfin
  let S : Set (Fin n → K) := integerBox K (Fin n) \ ({0} : Set (Fin n → K))
  have hae_set : ∀ᵐ ξ ∂(μ.restrict S),
      ENNReal.ofReal ((localVecNorm K ξ : ℝ) ^ (2 * (q - α))) = ENNReal.ofReal ‖‖h ξ‖ ^ 2‖ := by
    rw [ae_restrict_iff' (isOpen_integerBox.measurableSet.diff (measurableSet_singleton 0))]
    filter_upwards [(fourier_vladimirovSmoothOp hχ hα.le u).symm.trans hf_ae] with ξ hξ hmem
    have hpos : 0 < (localVecNorm K ξ : ℝ) := NNRat.cast_pos.mpr (localVecNorm_pos_iff.mpr hmem.2)
    have hnorm_eq := (congrArg norm hξ).trans (hf_norm ξ hmem)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
      mul_comm] at hnorm_eq
    have h_h : ‖h ξ‖ = (localVecNorm K ξ : ℝ) ^ (q - α) := by
      rw [(eq_div_iff (Real.rpow_pos_of_pos hpos α).ne').mpr hnorm_eq, ← Real.rpow_sub hpos]
    rw [Real.norm_of_nonneg (sq_nonneg _), h_h,
      ← Real.rpow_natCast ((localVecNorm K ξ : ℝ) ^ (q - α)) 2, ← Real.rpow_mul hpos.le]
    congr 2; push_cast; ring
  have hdiv_ge : ∫⁻ ξ in S, ENNReal.ofReal ((localVecNorm K ξ : ℝ) ^ (2 * (q - α))) ∂μ ≤
      ∫⁻ ξ, ENNReal.ofReal ‖‖h ξ‖ ^ 2‖ ∂μ :=
    (lintegral_congr_ae hae_set).le.trans (setLIntegral_le_lintegral _ _)
  have hdiv : ∫⁻ ξ in S, ENNReal.ofReal ((localVecNorm K ξ : ℝ) ^ (2 * (q - α))) ∂μ = ∞ := by
    rw [lintegral_integerBox_sdiff_zero_eq_tsum (2 * (q - α))]
    have hpref0 : 1 - (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(n : ℤ)) ≠ 0 := by
      rw [ne_eq, tsub_eq_zero_iff_le, not_le, ENNReal.zpow_neg, zpow_natCast, ENNReal.inv_lt_one]
      exact one_lt_pow₀ (Nat.one_lt_cast.mpr Finite.one_lt_card) (by omega)
    have hge1 (k : ℕ) : (1 : ℝ≥0∞) ≤
        (ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ (-(n : ℝ) - 2 * (q - α)))) ^ k :=
      one_le_pow₀ (ENNReal.one_le_ofReal.mpr
        (Real.one_le_rpow residueCard_gt_one_real.le (by linarith)))
    rw [eq_top_iff.mpr ((ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm.trans_le
      (tsum_le_tsum hge1)), ENNReal.mul_top hpref0]
  rw [hdiv] at hdiv_ge; exact hfin.ne (top_unique hdiv_ge)

/-- `vladimirovSmoothOp` is NEVER surjective on $\mathcal{H}_\infty(K^n)$ for any $n \ge 1$ and
$\alpha > 0$. -/
theorem not_surjective_vladimirovSmoothOp {n : ℕ} (hn : 1 ≤ n) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 0 < α) :
    ¬ Function.Surjective (vladimirovSmoothOp K n χ hχ α hα.le) := by
  classical
  intro hsurj
  let μ := localVecHaar K n
  let S : Set (Fin n → K) := integerBox K (Fin n) \ ({0} : Set (Fin n → K))
  have hS_meas : MeasurableSet S :=
    isOpen_integerBox.measurableSet.diff (measurableSet_singleton 0)
  let gFun : (Fin n → K) → ℂ :=
    S.indicator fun ξ ↦ (((localVecNorm K ξ : ℝ) ^ (α - (n : ℝ) / 2) : ℝ) : ℂ)
  have hg_asm : AEStronglyMeasurable gFun μ := (Complex.continuous_ofReal.measurable.comp
    ((measurable_localVecNorm_real n).pow_const _)).aestronglyMeasurable.indicator hS_meas
  have hnorm_sq (ξ : Fin n → K) :
      ‖gFun ξ‖ ^ 2 = S.indicator (fun ξ ↦ (localVecNorm K ξ : ℝ) ^ (2 * α - n)) ξ := by
    by_cases hξ : ξ ∈ S
    · rw [Set.indicator_of_mem hξ, show gFun ξ = _ from Set.indicator_of_mem hξ _,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (NNRat.cast_nonneg _) _),
        ← Real.rpow_natCast ((localVecNorm K ξ : ℝ) ^ (α - (n : ℝ) / 2)) 2,
        ← Real.rpow_mul (NNRat.cast_nonneg _)]; congr 1; push_cast; ring
    · simp [gFun, hξ]
  have hg_memLp : MemLp gFun 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm hg_asm]; refine ⟨hg_asm.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_norm, show (fun ξ ↦ ENNReal.ofReal ‖‖gFun ξ‖ ^ 2‖) =
        S.indicator (fun ξ ↦ ENNReal.ofReal ((localVecNorm K ξ : ℝ) ^ (2 * α - n))) from
        funext fun ξ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), hnorm_sq]
          by_cases hξ : ξ ∈ S <;> simp [hξ],
      lintegral_indicator hS_meas, lintegral_integerBox_sdiff_zero_eq_tsum (2 * α - n)]
    let r : ℝ≥0∞ := ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ (-2 * α))
    have hreq : (fun k : ℕ ↦ (ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ (-(n : ℝ) - (2 * α - n))))
        ^ k) = fun k : ℕ ↦ r ^ k := by ext k; congr 2; ring_nf
    rw [hreq, ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top)
      (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr
        (Real.rpow_lt_one_of_one_lt_of_neg residueCard_gt_one_real (by linarith)))))
  let v_L2 : Lp ℂ 2 μ := (localVecFourierLp K n χ hχ).symm (hg_memLp.toLp gFun)
  have hv_mem : v_L2 ∈ localVecSmoothSobolevSubmodule K n χ hχ := by
    rw [mem_localVecSmoothSobolevSubmodule_iff hχ]; intro ℓ
    rw [mem_localVecSobolevSubmodule_iff_integrable hχ]
    have hae : (localVecFourierLp K n χ hχ v_L2 : (Fin n → K) → ℂ) =ᵐ[μ] gFun := by
      dsimp only [v_L2]; rw [(localVecFourierLp K n χ hχ).apply_symm_apply]
      exact hg_memLp.coeFn_toLp
    have hbr_eq (ξ : Fin n → K) : (localVecBracket K ξ ^ ℓ) * ‖gFun ξ‖ ^ 2 = ‖gFun ξ‖ ^ 2 := by
      by_cases hξ : ξ ∈ S
      · rw [localVecBracket_eq_one_iff_mem_integerBox.mpr hξ.1, one_pow, one_mul]
      · simp [gFun, hξ]
    exact ((memLp_two_iff_integrable_sq_norm hg_asm).mp hg_memLp).congr
      (hae.mono fun ξ hξ ↦ by dsimp only; rw [hξ, hbr_eq])
  obtain ⟨u, hu⟩ := hsurj (LocalVecSmoothSobolev.ofMem v_L2 hv_mem)
  have hf_ae : (localVecFourierLp K n χ hχ
      (vladimirovSmoothOp K n χ hχ α hα.le u).toL2 : (Fin n → K) → ℂ) =ᵐ[μ] gFun := by
    rw [hu, LocalVecSmoothSobolev.toL2_ofMem]; dsimp only [v_L2]
    rw [(localVecFourierLp K n χ hχ).apply_symm_apply]; exact hg_memLp.coeFn_toLp
  refine false_of_fourier_eq_rpow_on_integerBox hn hχ hα (q := α - (n : ℝ) / 2)
    (by ring_nf; exact le_rfl) u hf_ae fun ξ hξ ↦ ?_
  rw [show gFun ξ = (((localVecNorm K ξ : ℝ) ^ (α - (n : ℝ) / 2) : ℝ) : ℂ) from
    Set.indicator_of_mem hξ _, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (NNRat.cast_nonneg _) _)]

/-- When $n \le 2\alpha$, the integer-box indicator $\mathbf{1}_{\mathcal{O}_K^n} \in
\mathcal{D}(K^n) \subseteq \mathcal{H}_\infty(K^n)$ does not belong to the range of
`vladimirovSmoothOp`. -/
theorem indicator_integerBox_notMem_range_vladimirovSmoothOp {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)] {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {α : ℝ} (hα : 0 < α) (hnα : (n : ℝ) ≤ 2 * α) :
    LocalVecSmoothSobolev.ofLocalSchwartz K n χ hχ
      ⟨(integerBox K (Fin n)).indicator 1,
        localSchwartz_indicator_isCompact_isOpen isCompact_integerBox isOpen_integerBox 1⟩ ∉
      Set.range (vladimirovSmoothOp K n χ hχ α hα.le) := by
  rintro ⟨u, hu⟩
  let f₀ : (Fin n → K) → ℂ := (integerBox K (Fin n)).indicator 1
  have hf₀ : f₀ ∈ localSchwartz (Fin n → K) :=
    localSchwartz_indicator_isCompact_isOpen isCompact_integerBox isOpen_integerBox 1
  have hf_ae : (localVecFourierLp K n χ hχ (vladimirovSmoothOp K n χ hχ α hα.le u).toL2 :
      (Fin n → K) → ℂ) =ᵐ[localVecHaar K n] f₀ := by
    rw [congrArg LocalVecSmoothSobolev.toL2 hu]
    exact (fourierLp_ofLocalSchwartz_eq hχ hf₀).trans
      (.of_forall (congrFun (localVecFourier_indicator_integerBox hχ)))
  refine false_of_fourier_eq_rpow_on_integerBox hn hχ hα (q := 0) (by linarith) u hf_ae
    fun ξ hξ ↦ ?_
  rw [show f₀ ξ = 1 from Set.indicator_of_mem hξ.1 _, norm_one, Real.rpow_zero]

/-- Non-openness / discontinuity of the inverse of `vladimirovSmoothOp`: there is a sequence
of $L^2$-unit shell elements $u_k \in \mathcal{D}(K^n) \subseteq \mathcal{H}_\infty(K^n)$ with
$d_\infty(u_k, 0) = 1$ for all $k$ while $D^\alpha u_k \to 0$ in $\mathcal{H}_\infty(K^n)$. -/
theorem not_continuous_inv_vladimirovSmoothOp {n : ℕ} (hn : 1 ≤ n) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 0 < α) :
    ∃ u : ℕ → LocalVecSmoothSobolev K n χ hχ,
      (∀ k : ℕ, dist (u k) 0 = 1) ∧
      Tendsto (fun k ↦ vladimirovSmoothOp K n χ hχ α hα.le (u k)) atTop (𝓝 0) := by
  let μ := localVecHaar K n
  have hq0 := residueCard_pos_real (K := K)
  let vol : ℕ → ℝ := fun k ↦ μ.real (localVecSphere K n (k : ℤ))
  have hvol_pos (k : ℕ) : 0 < vol k := by
    dsimp only [vol]; rw [localVecHaar_real_localVecSphere]
    exact mul_pos (one_sub_residueCard_neg_pos hn) (zpow_pos hq0 _)
  let c : ℕ → ℂ := fun k ↦ (((Real.sqrt (vol k))⁻¹ : ℝ) : ℂ)
  let ψ : ℕ → (Fin n → K) → ℂ := fun k ↦ (localVecSphere K n (k : ℤ)).indicator fun _ ↦ c k
  have hψ (k : ℕ) : ψ k ∈ localSchwartz (Fin n → K) := localSchwartz_indicator_isCompact_isOpen
    (isCompact_localVecSphere n _) (isOpen_localVecSphere n _) (c k)
  let φ : ℕ → (Fin n → K) → ℂ := fun k ↦ localVecFourierInv K n χ (ψ k)
  have hφ (k : ℕ) : φ k ∈ localSchwartz (Fin n → K) :=
    localVecFourierInv_mem_localSchwartz hχ (hψ k)
  let u : ℕ → LocalVecSmoothSobolev K n χ hχ :=
    fun k ↦ LocalVecSmoothSobolev.ofLocalSchwartz K n χ hχ ⟨φ k, hφ k⟩
  have hfour_u (k : ℕ) : (localVecFourierLp K n χ hχ (u k).toL2 : (Fin n → K) → ℂ) =ᵐ[μ] ψ k :=
    (fourierLp_ofLocalSchwartz_eq hχ (hφ k)).trans
      (.of_forall (congrFun (localVecFourier_localVecFourierInv hχ (hψ k))))
  have hc_sq (k : ℕ) : ‖c k‖ ^ 2 * vol k = 1 := by
    dsimp only [c]
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt (hvol_pos k).le, inv_mul_cancel₀ (hvol_pos k).ne']
  have hunorm (k ℓ : ℕ) : ‖(u k).toSobolev ℓ‖ = 1 := by
    have hsq : ‖(u k).toSobolev ℓ‖ ^ 2 = 1 := by
      rw [localVecSobolevSpace_norm_sq_eq_integral]
      have hae : (fun ξ ↦ (localVecBracket K ξ ^ ℓ) * ‖(localVecFourierLp K n χ hχ
          ((u k).toSobolev ℓ).toL2 : (Fin n → K) → ℂ) ξ‖ ^ 2) =ᵐ[μ]
          (localVecSphere K n (k : ℤ)).indicator (fun _ ↦ ‖c k‖ ^ 2) := by
        filter_upwards [hfour_u k] with ξ hξ
        rw [LocalVecSmoothSobolev.toL2_toSobolev, hξ]; dsimp only [ψ]
        by_cases hmem : ξ ∈ localVecSphere K n (k : ℤ)
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
            localVecBracket_eq_one_of_mem_localVecSphere hmem, one_pow, one_mul]
        · simp [hmem]
      rw [integral_congr_ae hae, integral_indicator_const _ (measurableSet_localVecSphere n _),
        smul_eq_mul, mul_comm, hc_sq k]
    nlinarith [norm_nonneg ((u k).toSobolev ℓ)]
  refine ⟨u, fun k ↦ ?_, ?_⟩
  · rw [LocalVecSmoothSobolev.dist_eq_localVecSmoothDist, localVecSmoothDist_def]
    simp_rw [map_zero, sub_zero, hunorm]
    have hsum2 : ∑' ℓ : ℕ, (2 : ℝ)⁻¹ ^ ℓ = 2 := by simpa only [one_div] using tsum_geometric_two
    rw [show (fun ℓ : ℕ ↦ (2 : ℝ)⁻¹ ^ ℓ * (1 / (1 + 1))) = fun ℓ ↦ (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ ℓ by
      ext ℓ; ring, tsum_mul_left, hsum2]; norm_num
  · rw [LocalVecSmoothSobolev.tendsto_iff_forall_tendsto_toSobolev]
    intro ℓ; rw [map_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_T (k : ℕ) :
        ‖(vladimirovSmoothOp K n χ hχ α hα.le (u k)).toSobolev ℓ‖ =
          ((Nat.card 𝓀[K] : ℝ) ^ (-α)) ^ k := by
      have hsq : ‖(vladimirovSmoothOp K n χ hχ α hα.le (u k)).toSobolev ℓ‖ ^ 2 =
          (((Nat.card 𝓀[K] : ℝ) ^ (-α)) ^ k) ^ 2 := by
        rw [localVecSobolevSpace_norm_sq_eq_integral]
        have hae : (fun ξ ↦ (localVecBracket K ξ ^ ℓ) * ‖(localVecFourierLp K n χ hχ
            ((vladimirovSmoothOp K n χ hχ α hα.le (u k)).toSobolev ℓ).toL2 :
              (Fin n → K) → ℂ) ξ‖ ^ 2) =ᵐ[μ]
            (localVecSphere K n (k : ℤ)).indicator
              (fun _ ↦ (((Nat.card 𝓀[K] : ℝ) ^ (-α)) ^ k) ^ 2 * ‖c k‖ ^ 2) := by
          filter_upwards [fourier_vladimirovSmoothOp hχ hα.le (u k), hfour_u k] with ξ h1 h2
          rw [LocalVecSmoothSobolev.toL2_toSobolev, h1, h2]; dsimp only [ψ]
          by_cases hmem : ξ ∈ localVecSphere K n (k : ℤ)
          · have hrhs : (((Nat.card 𝓀[K] : ℝ) ^ (-α)) ^ k) ^ 2 =
                (Nat.card 𝓀[K] : ℝ) ^ (-(k : ℝ) * α * 2) := by
              rw [← Real.rpow_natCast ((Nat.card 𝓀[K] : ℝ) ^ (-α)) k, ← Real.rpow_mul hq0.le,
                ← Real.rpow_natCast _ 2, ← Real.rpow_mul hq0.le]; congr 1; ring
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
              localVecBracket_eq_one_of_mem_localVecSphere hmem, one_pow, one_mul,
              norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_nonneg (NNRat.cast_nonneg _) _), mul_pow,
              localVecNorm_rpow_of_mem_localVecSphere hmem α, ← Real.rpow_natCast _ 2,
              ← Real.rpow_mul hq0.le, hrhs]; congr 3
          · simp [hmem]
        rw [integral_congr_ae hae, integral_indicator_const _ (measurableSet_localVecSphere n _),
          smul_eq_mul, mul_comm (vol k) _, mul_assoc, hc_sq k, mul_one]
      nlinarith [norm_nonneg ((vladimirovSmoothOp K n χ hχ α hα.le (u k)).toSobolev ℓ),
        pow_nonneg (Real.rpow_nonneg hq0.le (-α)) k]
    simp_rw [hnorm_T]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hq0.le _)
      (Real.rpow_lt_one_of_one_lt_of_neg residueCard_gt_one_real (neg_lt_zero.mpr hα))

/-- No left inverse of `vladimirovSmoothOp` on $\mathcal{H}_\infty(K^n)$ can be continuous at $0$.
-/
theorem not_continuousAt_zero_leftInv_vladimirovSmoothOp {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)] {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {α : ℝ} (hα : 0 < α)
    (inv : LocalVecSmoothSobolev K n χ hχ → LocalVecSmoothSobolev K n χ hχ)
    (hinv : ∀ u, inv (vladimirovSmoothOp K n χ hχ α hα.le u) = u) :
    ¬ ContinuousAt inv 0 := by
  intro hcont
  obtain ⟨u, hdist, htend⟩ := not_continuous_inv_vladimirovSmoothOp hn hχ hα
  have hlim_u : Tendsto u atTop (𝓝 0) := by
    have h1 := hcont.tendsto.comp htend; rw [show inv 0 = 0 by simpa using hinv 0] at h1
    simpa only [Function.comp_def, hinv] using h1
  exact one_ne_zero (tendsto_nhds_unique (by simpa only [hdist] using tendsto_const_nhds)
    (tendsto_iff_dist_tendsto_zero.mp hlim_u))

end IllPosedness

/-! ### Concrete Non-Vacuity Witness on $\mathbb{Q}_2^2$ -/

section ConcreteWitnesses

/-- Concrete witness on $\mathbb{Q}_2^2$ at $\alpha = 2$:
$c_{2,2} = 16/5$, $D^{2,2}(\mathbf{1}_{\mathbb{Z}_2^2})(0) = 4/5$, real-subspace preservation,
injectivity, non-surjectivity, and $\mathbf{1}_{\mathbb{Z}_2^2} \notin \mathrm{ran}(D^{2,2})$. -/
theorem vladimirov_padic_two_witness :
    let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
    have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
    let χ := padicStdAddChar 2
    have hχ : IsRankZeroAddChar ℚ_[2] χ := isRankZeroAddChar_padicStdAddChar 2
    let f₀ : (Fin 2 → ℚ_[2]) → ℂ := (integerBox ℚ_[2] (Fin 2)).indicator 1
    have hf₀ : f₀ ∈ localSchwartz (Fin 2 → ℚ_[2]) :=
      localSchwartz_indicator_isCompact_isOpen isCompact_integerBox isOpen_integerBox 1
    let u : LocalVecSmoothSobolev ℚ_[2] 2 χ hχ :=
      LocalVecSmoothSobolev.ofLocalSchwartz ℚ_[2] 2 χ hχ ⟨f₀, hf₀⟩
    vladimirovConst ℚ_[2] 2 2 = 16 / 5 ∧
      vladimirovSingularOp ℚ_[2] 2 2 f₀ 0 = 4 / 5 ∧
      (vladimirovSmoothOp ℚ_[2] 2 χ hχ 2 (by norm_num) u).toC0 0 = 4 / 5 ∧
      vladimirovSmoothOp ℚ_[2] 2 χ hχ 2 (by norm_num) u ∈
        LocalVecSmoothSobolev.localVecSmoothSobolevReal ℚ_[2] 2 χ hχ ∧
      Function.Injective (vladimirovSmoothOp ℚ_[2] 2 χ hχ 2 (by norm_num)) ∧
      ¬ Function.Surjective (vladimirovSmoothOp ℚ_[2] 2 χ hχ 2 (by norm_num)) ∧
      u ∉ Set.range (vladimirovSmoothOp ℚ_[2] 2 χ hχ 2 (by norm_num)) := by
  let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
  have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
  let χ := padicStdAddChar 2
  have hχ : IsRankZeroAddChar ℚ_[2] χ := isRankZeroAddChar_padicStdAddChar 2
  let f₀ : (Fin 2 → ℚ_[2]) → ℂ := (integerBox ℚ_[2] (Fin 2)).indicator 1
  have hf₀ : f₀ ∈ localSchwartz (Fin 2 → ℚ_[2]) :=
    localSchwartz_indicator_isCompact_isOpen isCompact_integerBox isOpen_integerBox 1
  let u : LocalVecSmoothSobolev ℚ_[2] 2 χ hχ :=
    LocalVecSmoothSobolev.ofLocalSchwartz ℚ_[2] 2 χ hχ ⟨f₀, hf₀⟩
  have hconst : vladimirovConst ℚ_[2] 2 2 = 16 / 5 := by
    rw [vladimirovConst_def, Padic.natCard_residueField 2]; norm_num
  have hsing : vladimirovSingularOp ℚ_[2] 2 2 f₀ 0 = 4 / 5 := by
    rw [vladimirovSingularOp_apply, hconst]
    have hbox := integerBox_eq_localLatticeBox_zero (K := ℚ_[2]) 2
    have heq : (fun y : Fin 2 → ℚ_[2] ↦
        ((localVecNorm ℚ_[2] (0 - y) : ℝ) ^ (-((2 : ℕ) + 2 : ℝ))) • (f₀ 0 - f₀ y)) =
        ((localLatticeBox ℚ_[2] 2 0 : Set (Fin 2 → ℚ_[2]))ᶜ).indicator
          (fun y ↦ (((localVecNorm ℚ_[2] y : ℝ) ^ (-((2 : ℕ) + 2 : ℝ)) : ℝ) : ℂ)) := by
      ext y; rw [zero_sub, localVecNorm_neg]
      by_cases hy : y ∈ (localLatticeBox ℚ_[2] 2 0 : Set (Fin 2 → ℚ_[2])) <;>
        simp [f₀, hbox, hy]
    rw [heq, integral_indicator (isOpen_localLatticeBox 2 0).measurableSet.compl,
      integral_complex_ofReal,
      integral_compl_localLatticeBox_localVecNorm_rpow (K := ℚ_[2]) (by omega) 0 (by norm_num),
      Padic.natCard_residueField 2]; norm_num
  have hu_c0 : (u.toC0 : (Fin 2 → ℚ_[2]) → ℂ) = f₀ := toC0_ofLocalSchwartz_eq hχ hf₀
  have hsmooth_0 : (vladimirovSmoothOp ℚ_[2] 2 χ hχ 2 (by norm_num) u).toC0 0 = 4 / 5 := by
    rw [← vladimirovSingularOp_eq_vladimirovSmoothOp (by omega) hχ (by norm_num) u 0,
      hu_c0, hsing]
  have hu_real : u ∈ LocalVecSmoothSobolev.localVecSmoothSobolevReal ℚ_[2] 2 χ hχ := by
    rw [LocalVecSmoothSobolev.mem_localVecSmoothSobolevReal_iff]
    intro x; rw [hu_c0]; by_cases hx : x ∈ integerBox ℚ_[2] (Fin 2) <;> simp [f₀, hx]
  exact ⟨hconst, hsing, hsmooth_0,
    vladimirovSmoothOp_mem_real (by omega) hχ (by norm_num) hu_real,
    injective_vladimirovSmoothOp (by omega) hχ (by norm_num),
    not_surjective_vladimirovSmoothOp (by omega) hχ (by norm_num),
    indicator_integerBox_notMem_range_vladimirovSmoothOp (by omega) hχ (by norm_num)
      (by norm_num)⟩

end ConcreteWitnesses

end LocalFieldAnalysis
