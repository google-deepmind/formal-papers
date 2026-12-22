module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Multi-Index Distributional Weak Derivatives on Three-Dimensional Domains

This module defines the real smooth compactly supported test predicate
`IsSmoothCompactSupportedOn`, proves compact-support integration by parts for classical partial
derivatives, and develops real and complex multi-index distributional weak derivatives
(`HasMultiIndexWeakDeriv` and `HasComplexMultiIndexWeakDeriv`) together with almost-everywhere
uniqueness, subset monotonicity, linearity, consistency with classical $C^{|\alpha|}$ derivatives,
and explicit smooth bump non-degeneracy and separation witnesses.

## Main declarations

* `MeasureTheory.IsSmoothCompactSupportedOn`, `MeasureTheory.HasMultiIndexWeakDeriv`,
  `MeasureTheory.HasComplexMultiIndexWeakDeriv`.
* `MeasureTheory.setIntegral_partialDerivReal_mul_add_mul_partialDerivReal_eq_zero`,
  `MeasureTheory.HasMultiIndexWeakDeriv.ae_eq`, `MeasureTheory.HasMultiIndexWeakDeriv.congr_ae`,
  `MeasureTheory.HasMultiIndexWeakDeriv.mono`, `MeasureTheory.HasMultiIndexWeakDeriv.add`,
  `MeasureTheory.HasMultiIndexWeakDeriv.smul`, `MeasureTheory.HasMultiIndexWeakDeriv.sub`,
  `MeasureTheory.hasMultiIndexWeakDeriv_of_contDiff`,
  `MeasureTheory.hasMultiIndexWeakDeriv_of_contDiffOn`.
* `MeasureTheory.HasComplexMultiIndexWeakDeriv.ae_eq`,
  `MeasureTheory.HasComplexMultiIndexWeakDeriv.congr_ae`,
  `MeasureTheory.HasComplexMultiIndexWeakDeriv.mono`,
  `MeasureTheory.hasComplexMultiIndexWeakDeriv_of_contDiffOn`,
  `MeasureTheory.HasComplexMultiIndexWeakDeriv.add`,
  `MeasureTheory.HasComplexMultiIndexWeakDeriv.sub`,
  `MeasureTheory.HasComplexMultiIndexWeakDeriv.smul`.
* `MeasureTheory.exists_smoothBump_partialDeriv_not_ae_zero`,
  `MeasureTheory.exists_cutoff_pos_integral`,
  `MeasureTheory.exists_not_ae_zero_hasComplexMultiIndexWeakDeriv`,
  `MeasureTheory.not_hasComplexMultiIndexWeakDeriv_zero_one`.
-/

@[expose] public section

namespace MeasureTheory

section MultiIndexWeakDerivatives

open Filter Set TopologicalSpace
open scoped ContDiff ENNReal Topology
variable {Ω : Set Euclid3}
/-- Real smooth compactly supported test predicate $\varphi \in C_c^\infty(\Omega; \mathbb{R})$. -/
def IsSmoothCompactSupportedOn (Ω : Set Euclid3) (φ : Euclid3 → ℝ) : Prop :=
  HasCompactSupport φ ∧ ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ Ω

/-- Unfolding characterization of `IsSmoothCompactSupportedOn`. -/
@[simp, grind =] lemma isSmoothCompactSupportedOn_iff {φ : Euclid3 → ℝ} :
    IsSmoothCompactSupportedOn Ω φ ↔
      HasCompactSupport φ ∧ ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ Ω := Iff.rfl

/-- Closure of `IsSmoothCompactSupportedOn` under `partialDerivReal`. -/
lemma IsSmoothCompactSupportedOn.partialDerivReal {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Ω φ) (j : Fin 3) :
    IsSmoothCompactSupportedOn Ω (MeasureTheory.partialDerivReal j φ) :=
  ⟨hasCompactSupport_partialDerivReal j hφ.1, contDiff_partialDerivReal j hφ.2.1,
    (tsupport_partialDerivReal_subset j φ).trans hφ.2.2⟩

/-- Closure of `IsSmoothCompactSupportedOn` under `multiIndexPartialDeriv`. -/
lemma IsSmoothCompactSupportedOn.multiIndexPartialDeriv {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Ω φ) (α : Fin 3 → ℕ) :
    IsSmoothCompactSupportedOn Ω (MeasureTheory.multiIndexPartialDeriv α φ) :=
  ⟨hasCompactSupport_multiIndexPartialDeriv α hφ.1, contDiff_multiIndexPartialDeriv α hφ.2.1,
    (tsupport_multiIndexPartialDeriv_subset α φ).trans hφ.2.2⟩

/-- Compact-support integration by parts for $f \in C^1$ and $g \in C_c^\infty(\Omega)$. -/
theorem setIntegral_partialDerivReal_mul_add_mul_partialDerivReal_eq_zero (i : Fin 3)
    {f g : Euclid3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : IsSmoothCompactSupportedOn Ω g) :
    (∫ x in Ω, partialDerivReal i f x * g x) + (∫ x in Ω, f x * partialDerivReal i g x) = 0 := by
  have hg1 : ContDiff ℝ 1 g := hg.2.1.of_le (by simp)
  let v : Euclid3 := EuclideanSpace.single i 1
  have h0 := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (μ := volume) (hf.mul hg1) hg.1.mul_left v
  have hderiv : (fun x ↦ fderiv ℝ (fun y ↦ f y * g y) x v) =
      fun x ↦ partialDerivReal i f x * g x + f x * partialDerivReal i g x := by
    ext x; rw [((hf.differentiable one_ne_zero x).hasFDerivAt.fun_mul
      (hg1.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, partialDerivReal_apply, v]; ring
  have hint1 : Integrable (fun x ↦ partialDerivReal i f x * g x) volume :=
    (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hg1.continuous).integrable_of_hasCompactSupport hg.1.mul_left
  have hint2 : Integrable (fun x ↦ f x * partialDerivReal i g x) volume :=
    (hf.continuous.mul ((hg1.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
      ((hg.1.fderiv_apply (𝕜 := ℝ) v).mul_left)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport (f := g) fun hm ↦ hx (hg.2.2 hm)],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [partialDerivReal_apply, fderiv_of_notMem_tsupport ℝ fun hm ↦ hx (hg.2.2 hm)]]
  rw [hderiv, integral_add hint1 hint2] at h0; exact h0

/-- Real $\alpha$-th multi-index weak derivative on $\Omega \subseteq \mathbb{R}^3$. -/
def HasMultiIndexWeakDeriv (Ω : Set Euclid3) (α : Fin 3 → ℕ) (u w : Euclid3 → ℝ) : Prop :=
  LocallyIntegrableOn u Ω volume ∧ LocallyIntegrableOn w Ω volume ∧
  ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Ω φ → ∫ x in Ω, u x * multiIndexPartialDeriv α φ x =
      (-1 : ℝ) ^ multiIndexAbs α * ∫ x in Ω, w x * φ x

/-- Distributional pairing characterization of `HasMultiIndexWeakDeriv`. -/
@[simp, grind =] lemma hasMultiIndexWeakDeriv_iff {α : Fin 3 → ℕ} {u w : Euclid3 → ℝ} :
    HasMultiIndexWeakDeriv Ω α u w ↔
      LocallyIntegrableOn u Ω volume ∧ LocallyIntegrableOn w Ω volume ∧
      ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Ω φ →
        ∫ x in Ω, u x * multiIndexPartialDeriv α φ x =
          (-1 : ℝ) ^ multiIndexAbs α * ∫ x in Ω, w x * φ x := Iff.rfl

/-- Every locally integrable real function is its own $0$-th multi-index weak derivative. -/
lemma hasMultiIndexWeakDeriv_zero_index {u : Euclid3 → ℝ} (hu : LocallyIntegrableOn u Ω volume) :
    HasMultiIndexWeakDeriv Ω 0 u u := ⟨hu, hu, fun _ _ ↦ by simp⟩

private lemma integrable_mul_of_isSmoothCompactSupportedOn {u φ : Euclid3 → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) (hφ : IsSmoothCompactSupportedOn Ω φ) :
    Integrable (fun x ↦ u x * φ x) volume :=
  hu.integrable_smul_right_of_hasCompactSupport hφ.2.1.continuous.continuousOn hφ.1 hφ.2.2

/-- Almost-everywhere uniqueness of real $\alpha$-th weak derivatives on an open set $\Omega$. -/
theorem HasMultiIndexWeakDeriv.ae_eq (hΩ : IsOpen Ω) {α : Fin 3 → ℕ} {u w₁ w₂ : Euclid3 → ℝ}
    (h₁ : HasMultiIndexWeakDeriv Ω α u w₁) (h₂ : HasMultiIndexWeakDeriv Ω α u w₂) :
    w₁ =ᵐ[volume.restrict Ω] w₂ := by
  have hzero : ∀ᵐ x ∂volume, x ∈ Ω → (w₁ - w₂) x = 0 := by
    refine hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (h₁.2.1.sub h₂.2.1)
      fun φ hφ_cd hφ_cs hφ_sub ↦ ?_
    have hφ : IsSmoothCompactSupportedOn Ω φ := ⟨hφ_cs, hφ_cd, hφ_sub⟩
    have hint_eq : (∫ x in Ω, w₁ x * φ x) = ∫ x in Ω, w₂ x * φ x :=
      mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) ((h₁.2.2 φ hφ).symm.trans (h₂.2.2 φ hφ))
    have hi₁ := (integrable_mul_of_isSmoothCompactSupportedOn h₁.2.1 hφ).integrableOn (s := Ω)
    have hi₂ := (integrable_mul_of_isSmoothCompactSupportedOn h₂.2.1 hφ).integrableOn (s := Ω)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport (f := φ) fun hm ↦ hx (hφ_sub hm)]]
    have hcongr : (fun x ↦ φ x • (w₁ - w₂) x) = fun x ↦ w₁ x * φ x - w₂ x * φ x := by
      ext x; simp [mul_sub, mul_comm]
    rw [hcongr, integral_sub hi₁ hi₂, hint_eq, sub_self]
  exact (ae_restrict_iff' hΩ.measurableSet).mpr (hzero.mono fun x hx hxΩ ↦ sub_eq_zero.mp (hx hxΩ))

/-- Invariance of `HasMultiIndexWeakDeriv` under almost-everywhere equality on $\Omega$. -/
theorem HasMultiIndexWeakDeriv.congr_ae {α : Fin 3 → ℕ} {u₁ w₁ u₂ w₂ : Euclid3 → ℝ}
    (h : HasMultiIndexWeakDeriv Ω α u₁ w₁) (hu : u₁ =ᵐ[volume.restrict Ω] u₂)
    (hw : w₁ =ᵐ[volume.restrict Ω] w₂) : HasMultiIndexWeakDeriv Ω α u₂ w₂ :=
  ⟨h.1.congr hu, h.2.1.congr hw, fun φ hφ ↦ (integral_congr_ae (hu.symm.mono fun x hx ↦
      congrArg (· * multiIndexPartialDeriv α φ x) hx)).trans
      ((h.2.2 φ hφ).trans (congrArg _ (integral_congr_ae (hw.mono fun x hx ↦
        congrArg (· * φ x) hx))))⟩

/-- Restriction of `HasMultiIndexWeakDeriv` from $\Omega_2$ to $\Omega_1 \subseteq \Omega_2$. -/
theorem HasMultiIndexWeakDeriv.mono {Ω₁ Ω₂ : Set Euclid3} {α : Fin 3 → ℕ} {u w : Euclid3 → ℝ}
    (h : HasMultiIndexWeakDeriv Ω₂ α u w) (hsub : Ω₁ ⊆ Ω₂) : HasMultiIndexWeakDeriv Ω₁ α u w := by
  refine ⟨h.1.mono_set hsub, h.2.1.mono_set hsub, fun φ hφ ↦ ?_⟩
  have hαφ := hφ.multiIndexPartialDeriv α
  have hset {S : Set Euclid3} {g : Euclid3 → ℝ} (hg : tsupport g ⊆ S) (v : Euclid3 → ℝ) :
      (∫ x in S, v x * g x) = ∫ x, v x * g x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport (f := g) fun hm ↦ hx (hg hm)]
  rw [hset hαφ.2.2 u, ← hset (hαφ.2.2.trans hsub) u, hset hφ.2.2 w, ← hset (hφ.2.2.trans hsub) w]
  exact h.2.2 φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hsub⟩

/-- Closure of `HasMultiIndexWeakDeriv` under pointwise addition. -/
theorem HasMultiIndexWeakDeriv.add {α : Fin 3 → ℕ} {u₁ w₁ u₂ w₂ : Euclid3 → ℝ}
    (h₁ : HasMultiIndexWeakDeriv Ω α u₁ w₁) (h₂ : HasMultiIndexWeakDeriv Ω α u₂ w₂) :
    HasMultiIndexWeakDeriv Ω α (u₁ + u₂) (w₁ + w₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ hφ ↦ ?_⟩
  have hαφ := hφ.multiIndexPartialDeriv α
  have hu₁ := (integrable_mul_of_isSmoothCompactSupportedOn h₁.1 hαφ).integrableOn (s := Ω)
  have hu₂ := (integrable_mul_of_isSmoothCompactSupportedOn h₂.1 hαφ).integrableOn (s := Ω)
  have hw₁ := (integrable_mul_of_isSmoothCompactSupportedOn h₁.2.1 hφ).integrableOn (s := Ω)
  have hw₂ := (integrable_mul_of_isSmoothCompactSupportedOn h₂.2.1 hφ).integrableOn (s := Ω)
  simp only [Pi.add_apply, add_mul]
  rw [integral_add hu₁ hu₂, integral_add hw₁ hw₂, mul_add, h₁.2.2 φ hφ, h₂.2.2 φ hφ]

/-- Closure of `HasMultiIndexWeakDeriv` under real scalar multiplication. -/
theorem HasMultiIndexWeakDeriv.smul {α : Fin 3 → ℕ} (c : ℝ) {u w : Euclid3 → ℝ}
    (h : HasMultiIndexWeakDeriv Ω α u w) : HasMultiIndexWeakDeriv Ω α (c • u) (c • w) := by
  refine ⟨h.1.smul c, h.2.1.smul c, fun φ hφ ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, h.2.2 φ hφ]; ring

/-- Closure of `HasMultiIndexWeakDeriv` under pointwise subtraction. -/
theorem HasMultiIndexWeakDeriv.sub {α : Fin 3 → ℕ} {u₁ w₁ u₂ w₂ : Euclid3 → ℝ}
    (h₁ : HasMultiIndexWeakDeriv Ω α u₁ w₁) (h₂ : HasMultiIndexWeakDeriv Ω α u₂ w₂) :
    HasMultiIndexWeakDeriv Ω α (u₁ - u₂) (w₁ - w₂) :=
  (h₁.add (h₂.smul (-1))).congr_ae (EventuallyEq.of_eq (funext fun x ↦ by simp [sub_eq_add_neg]))
    (EventuallyEq.of_eq (funext fun x ↦ by simp [sub_eq_add_neg]))

private lemma exists_peel_multiIndex {α : Fin 3 → ℕ} {k : ℕ} (h : multiIndexAbs α = k + 1) :
    ∃ (i : Fin 3) (β : Fin 3 → ℕ), multiIndexAbs β = k ∧ α = unitMultiIndex i + β ∧
      ∀ u : Euclid3 → ℝ, multiIndexPartialDeriv α u =
        multiIndexPartialDeriv β (partialDerivReal i u) := by
  have hsum : α 0 + α 1 + α 2 = k + 1 := by
    simpa [multiIndexAbs_apply, Fin.sum_univ_three, add_assoc] using h
  rcases Nat.eq_zero_or_pos (α 2) with h2 | h2
  · rcases Nat.eq_zero_or_pos (α 1) with h1 | h1
    · obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α 0 ≠ 0)
      refine ⟨0, ![c, 0, 0], by simp [multiIndexAbs_apply, Fin.sum_univ_three]; omega,
        funext fun j ↦ by fin_cases j <;> simp [unitMultiIndex_def, hc, h1, h2, Nat.add_comm],
        fun u ↦ ?_⟩
      simp only [multiIndexPartialDeriv_def, h1, h2, Function.iterate_zero_apply, hc,
        Function.iterate_succ_apply]; rfl
    · obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero h1.ne'
      refine ⟨1, ![α 0, c, 0], by simp [multiIndexAbs_apply, Fin.sum_univ_three]; omega,
        funext fun j ↦ by fin_cases j <;> simp [unitMultiIndex_def, hc, h2, Nat.add_comm],
        fun u ↦ ?_⟩
      simp only [multiIndexPartialDeriv_def, h2, Function.iterate_zero_apply, hc,
        Function.iterate_succ_apply]; rfl
  · obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero h2.ne'
    refine ⟨2, ![α 0, α 1, c], by simp [multiIndexAbs_apply, Fin.sum_univ_three]; omega,
      funext fun j ↦ by fin_cases j <;> simp [unitMultiIndex_def, hc, Nat.add_comm], fun u ↦ ?_⟩
    simp only [multiIndexPartialDeriv_def, hc, Function.iterate_succ_apply]; rfl

private lemma iterate_partialDerivReal_eventuallyEq (j : Fin 3) :
    ∀ (n : ℕ) {u v : Euclid3 → ℝ} {x : Euclid3},
      u =ᶠ[𝓝 x] v → (partialDerivReal j)^[n] u =ᶠ[𝓝 x] (partialDerivReal j)^[n] v
  | 0, _, _, _, huv => huv
  | n + 1, _, _, _, huv => by
      simp only [Function.iterate_succ_apply']
      filter_upwards [(iterate_partialDerivReal_eventuallyEq j n huv).eventually_nhds] with y hy
      exact congrArg (fun L : Euclid3 →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1))
        (EventuallyEq.fderiv_eq hy)

private lemma multiIndexPartialDeriv_eventuallyEq (α : Fin 3 → ℕ) {u v : Euclid3 → ℝ}
    {x : Euclid3} (huv : u =ᶠ[𝓝 x] v) :
    multiIndexPartialDeriv α u =ᶠ[𝓝 x] multiIndexPartialDeriv α v :=
  iterate_partialDerivReal_eventuallyEq 0 (α 0) (iterate_partialDerivReal_eventuallyEq 1 (α 1)
      (iterate_partialDerivReal_eventuallyEq 2 (α 2) huv))

private lemma hasMultiIndexWeakDeriv_of_contDiff_order (Ω : Set Euclid3) :
    ∀ (k : ℕ) {α : Fin 3 → ℕ}, multiIndexAbs α = k → ∀ {u : Euclid3 → ℝ}, ContDiff ℝ k u →
      Continuous (multiIndexPartialDeriv α u) ∧
        HasMultiIndexWeakDeriv Ω α u (multiIndexPartialDeriv α u)
  | 0, α, h0, u, hu => by
      have hα : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h0.le)
      subst hα; exact ⟨hu.continuous,
        hasMultiIndexWeakDeriv_zero_index (hu.continuous.locallyIntegrable.locallyIntegrableOn Ω)⟩
  | k + 1, α, hk, u, hu => by
      obtain ⟨i, β, hβ, hα_eq, hpeel⟩ := exists_peel_multiIndex hk
      obtain ⟨hcont_β, hwd_β⟩ := hasMultiIndexWeakDeriv_of_contDiff_order Ω k hβ
        (contDiff_partialDerivReal_of_le i hu (by exact_mod_cast le_rfl))
      rw [hpeel u]
      refine ⟨hcont_β, hu.continuous.locallyIntegrable.locallyIntegrableOn Ω,
        hcont_β.locallyIntegrable.locallyIntegrableOn Ω, fun φ hφ ↦ ?_⟩
      have hcomm : multiIndexPartialDeriv α φ =
          partialDerivReal i (multiIndexPartialDeriv β φ) := by
        rw [hα_eq, multiIndexPartialDeriv_add (unitMultiIndex i) β hφ.2.1,
          multiIndexPartialDeriv_unitMultiIndex]
      have hibp := eq_neg_of_add_eq_zero_right
        (setIntegral_partialDerivReal_mul_add_mul_partialDerivReal_eq_zero i
          (hu.of_le (by exact_mod_cast Nat.succ_pos k)) (hφ.multiIndexPartialDeriv β))
      rw [hcomm, hibp, hwd_β.2.2 φ hφ, hβ, hk, pow_succ, mul_neg_one, neg_mul]

private lemma exists_contDiff_eq_nhds_compact {K : Set Euclid3} (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) {k : ℕ} {u : Euclid3 → ℝ} (hu : ContDiffOn ℝ k u Ω) :
    ∃ u₀ : Euclid3 → ℝ, ContDiff ℝ k u₀ ∧ ∀ x ∈ K, u₀ =ᶠ[𝓝 x] u := by
  obtain ⟨ψ, hψ, -, hψ_one, -, hψ_sub⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hΩ hKΩ
  refine ⟨fun y ↦ ψ y • u y,
    hu.contDiff_smul_of_tsupport_subset hΩ (hψ.of_le (by simp)).contDiffOn hψ_sub, fun x hx ↦ ?_⟩
  filter_upwards [hψ_one x hx] with y hy; simp [hy]

/-- Consistency of `HasMultiIndexWeakDeriv` with classical partial derivatives on $C^\infty$. -/
theorem hasMultiIndexWeakDeriv_of_contDiff (α : Fin 3 → ℕ) {u : Euclid3 → ℝ}
    (hu : ContDiff ℝ ∞ u) : HasMultiIndexWeakDeriv Ω α u (multiIndexPartialDeriv α u) :=
  (hasMultiIndexWeakDeriv_of_contDiff_order Ω (multiIndexAbs α) rfl (hu.of_le (by simp))).2

/-- Consistency of `HasMultiIndexWeakDeriv` with classical derivatives on $C^{|\alpha|}(\Omega)$. -/
theorem hasMultiIndexWeakDeriv_of_contDiffOn (hΩ : IsOpen Ω) (α : Fin 3 → ℕ) {u : Euclid3 → ℝ}
    (hu : ContDiffOn ℝ (multiIndexAbs α) u Ω) :
    HasMultiIndexWeakDeriv Ω α u (multiIndexPartialDeriv α u) := by
  have hcontOn : ContinuousOn (multiIndexPartialDeriv α u) Ω :=
    continuousOn_of_forall_continuousAt fun x hx ↦ by
      obtain ⟨u₀, hu₀, hev⟩ := exists_contDiff_eq_nhds_compact isCompact_singleton hΩ
        (singleton_subset_iff.mpr hx) hu
      exact ((hasMultiIndexWeakDeriv_of_contDiff_order Ω (multiIndexAbs α) rfl hu₀
        ).1.continuousAt).congr (multiIndexPartialDeriv_eventuallyEq α (hev x rfl))
  refine ⟨hu.continuousOn.locallyIntegrableOn hΩ.measurableSet,
    hcontOn.locallyIntegrableOn hΩ.measurableSet, fun φ hφ ↦ ?_⟩
  obtain ⟨u₀, hu₀, hev⟩ := exists_contDiff_eq_nhds_compact hφ.1.isCompact hΩ hφ.2.2 hu
  have hwd₀ := (hasMultiIndexWeakDeriv_of_contDiff_order Ω (multiIndexAbs α) rfl hu₀).2
  have hl : (fun x ↦ u x * multiIndexPartialDeriv α φ x) =
      fun x ↦ u₀ x * multiIndexPartialDeriv α φ x := by
    ext x; by_cases hx : x ∈ tsupport φ
    · rw [(hev x hx).self_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport
        (fun hm ↦ hx (tsupport_multiIndexPartialDeriv_subset α φ hm))]
  have hr : (fun x ↦ multiIndexPartialDeriv α u x * φ x) =
      fun x ↦ multiIndexPartialDeriv α u₀ x * φ x := by
    ext x; by_cases hx : x ∈ tsupport φ
    · rw [(multiIndexPartialDeriv_eventuallyEq α (hev x hx)).self_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [hl, hr]; exact hwd₀.2.2 φ hφ

/-- The identically zero real function has zero $\alpha$-th multi-index weak derivative. -/
lemma hasMultiIndexWeakDeriv_zero_fun (Ω : Set Euclid3) (α : Fin 3 → ℕ) :
    HasMultiIndexWeakDeriv Ω α (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, fun _ _ ↦ by simp⟩

/-- Every constant real function has zero $\alpha$-th weak derivative when $\alpha \ne 0$. -/
lemma hasMultiIndexWeakDeriv_const_zero_of_ne {α : Fin 3 → ℕ} (hα : α ≠ 0) (c : ℝ) :
    HasMultiIndexWeakDeriv Ω α (fun _ ↦ c) (fun _ ↦ 0) := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, 0 < α i := by
    by_contra hall; push Not at hall; exact hα (funext fun k ↦ Nat.le_zero.mp (hall k))
  refine ⟨locallyIntegrableOn_const c, locallyIntegrableOn_const 0, fun φ hφ ↦ ?_⟩
  simp only [zero_mul, integral_zero, mul_zero]
  let β : Fin 3 → ℕ := fun k ↦ if k = i then α k - 1 else α k
  have hα_eq : α = unitMultiIndex i + β := funext fun k ↦ by
    by_cases hk : k = i
    · subst hk; simp [β]; omega
    · simp [β, hk]
  rw [hα_eq, multiIndexPartialDeriv_add (unitMultiIndex i) β hφ.2.1,
    multiIndexPartialDeriv_unitMultiIndex]
  simpa using setIntegral_partialDerivReal_mul_add_mul_partialDerivReal_eq_zero
    i (f := fun _ ↦ c) contDiff_const (hφ.multiIndexPartialDeriv β)

/-- Complex $\alpha$-th multi-index weak derivative on $\Omega \subseteq \mathbb{R}^3$. -/
def HasComplexMultiIndexWeakDeriv (Ω : Set Euclid3) (α : Fin 3 → ℕ) (u w : Euclid3 → ℂ) : Prop :=
  HasMultiIndexWeakDeriv Ω α (fun x ↦ (u x).re) (fun x ↦ (w x).re) ∧
    HasMultiIndexWeakDeriv Ω α (fun x ↦ (u x).im) (fun x ↦ (w x).im)

/-- Real-and-imaginary componentwise characterization of `HasComplexMultiIndexWeakDeriv`. -/
@[simp, grind =] lemma hasComplexMultiIndexWeakDeriv_iff {α : Fin 3 → ℕ} {u w : Euclid3 → ℂ} :
    HasComplexMultiIndexWeakDeriv Ω α u w ↔
      HasMultiIndexWeakDeriv Ω α (fun x ↦ (u x).re) (fun x ↦ (w x).re) ∧
        HasMultiIndexWeakDeriv Ω α (fun x ↦ (u x).im) (fun x ↦ (w x).im) := Iff.rfl

/-- Almost-everywhere uniqueness of complex $\alpha$-th weak derivatives on open $\Omega$. -/
theorem HasComplexMultiIndexWeakDeriv.ae_eq (hΩ : IsOpen Ω) {α : Fin 3 → ℕ} {u w₁ w₂ : Euclid3 → ℂ}
    (h₁ : HasComplexMultiIndexWeakDeriv Ω α u w₁) (h₂ : HasComplexMultiIndexWeakDeriv Ω α u w₂) :
    w₁ =ᵐ[volume.restrict Ω] w₂ := by
  filter_upwards [h₁.1.ae_eq hΩ h₂.1, h₁.2.ae_eq hΩ h₂.2] with x hre him
  exact Complex.ext hre him

/-- Invariance of `HasComplexMultiIndexWeakDeriv` under almost-everywhere modification. -/
theorem HasComplexMultiIndexWeakDeriv.congr_ae {α : Fin 3 → ℕ} {u₁ w₁ u₂ w₂ : Euclid3 → ℂ}
    (h : HasComplexMultiIndexWeakDeriv Ω α u₁ w₁) (hu : u₁ =ᵐ[volume.restrict Ω] u₂)
    (hw : w₁ =ᵐ[volume.restrict Ω] w₂) : HasComplexMultiIndexWeakDeriv Ω α u₂ w₂ :=
  ⟨h.1.congr_ae (hu.mono fun _ hx ↦ congrArg Complex.re hx)
      (hw.mono fun _ hx ↦ congrArg Complex.re hx),
    h.2.congr_ae (hu.mono fun _ hx ↦ congrArg Complex.im hx)
      (hw.mono fun _ hx ↦ congrArg Complex.im hx)⟩

/-- Subset restriction of `HasComplexMultiIndexWeakDeriv` along $\Omega_1 \subseteq \Omega_2$. -/
theorem HasComplexMultiIndexWeakDeriv.mono {Ω₁ Ω₂ : Set Euclid3} {α : Fin 3 → ℕ}
    {u w : Euclid3 → ℂ} (h : HasComplexMultiIndexWeakDeriv Ω₂ α u w) (hsub : Ω₁ ⊆ Ω₂) :
    HasComplexMultiIndexWeakDeriv Ω₁ α u w := ⟨h.1.mono hsub, h.2.mono hsub⟩

/-- Classical consistency of `HasComplexMultiIndexWeakDeriv` on $C^{|\alpha|}(\Omega)$. -/
theorem hasComplexMultiIndexWeakDeriv_of_contDiffOn (hΩ : IsOpen Ω) (α : Fin 3 → ℕ)
    {u : Euclid3 → ℂ} (hu : ContDiffOn ℝ (multiIndexAbs α) u Ω) :
    HasComplexMultiIndexWeakDeriv Ω α u
      (fun x ↦ (multiIndexPartialDeriv α (fun y ↦ (u y).re) x : ℂ) +
        Complex.I * (multiIndexPartialDeriv α (fun y ↦ (u y).im) x : ℂ)) := by
  have hre := hasMultiIndexWeakDeriv_of_contDiffOn hΩ α (u := fun y ↦ (u y).re)
    (Complex.reCLM.contDiff.comp_contDiffOn hu)
  have him := hasMultiIndexWeakDeriv_of_contDiffOn hΩ α (u := fun y ↦ (u y).im)
    (Complex.imCLM.contDiff.comp_contDiffOn hu)
  exact ⟨hre.congr_ae EventuallyEq.rfl (EventuallyEq.of_eq (funext fun x ↦ by simp)),
    him.congr_ae EventuallyEq.rfl (EventuallyEq.of_eq (funext fun x ↦ by simp))⟩

/-- Closure of `HasComplexMultiIndexWeakDeriv` under pointwise addition. -/
theorem HasComplexMultiIndexWeakDeriv.add {α : Fin 3 → ℕ} {u₁ w₁ u₂ w₂ : Euclid3 → ℂ}
    (h₁ : HasComplexMultiIndexWeakDeriv Ω α u₁ w₁) (h₂ : HasComplexMultiIndexWeakDeriv Ω α u₂ w₂) :
    HasComplexMultiIndexWeakDeriv Ω α (u₁ + u₂) (w₁ + w₂) := ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩

/-- Closure of `HasComplexMultiIndexWeakDeriv` under pointwise subtraction. -/
theorem HasComplexMultiIndexWeakDeriv.sub {α : Fin 3 → ℕ} {u₁ w₁ u₂ w₂ : Euclid3 → ℂ}
    (h₁ : HasComplexMultiIndexWeakDeriv Ω α u₁ w₁) (h₂ : HasComplexMultiIndexWeakDeriv Ω α u₂ w₂) :
    HasComplexMultiIndexWeakDeriv Ω α (u₁ - u₂) (w₁ - w₂) := ⟨h₁.1.sub h₂.1, h₁.2.sub h₂.2⟩

/-- Closure of `HasComplexMultiIndexWeakDeriv` under complex scalar multiplication. -/
theorem HasComplexMultiIndexWeakDeriv.smul {α : Fin 3 → ℕ} (c : ℂ) {u w : Euclid3 → ℂ}
    (h : HasComplexMultiIndexWeakDeriv Ω α u w) :
    HasComplexMultiIndexWeakDeriv Ω α (c • u) (c • w) :=
  ⟨((h.1.smul c.re).sub (h.2.smul c.im)).congr_ae
      (EventuallyEq.of_eq (funext fun x ↦ by simp [Complex.mul_re]))
      (EventuallyEq.of_eq (funext fun x ↦ by simp [Complex.mul_re])),
    ((h.2.smul c.re).add (h.1.smul c.im)).congr_ae
      (EventuallyEq.of_eq (funext fun x ↦ by simp [Complex.mul_im]))
      (EventuallyEq.of_eq (funext fun x ↦ by simp [Complex.mul_im]))⟩

/-- Nonempty open $\Omega \subseteq \mathbb{R}^3$ admits $\chi \in C_c^\infty(\Omega; \mathbb{R})$
with $\chi$ and each $\partial_k \chi$ not almost-everywhere zero on $\Omega$. -/
theorem exists_smoothBump_partialDeriv_not_ae_zero (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ χ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Ω χ ∧ ¬ (χ =ᵐ[volume.restrict Ω] 0) ∧
      ∀ k : Fin 3, ¬ (partialDerivReal k χ =ᵐ[volume.restrict Ω] 0) := by
  rcases hne with ⟨x₀, hx₀⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hball_sub : Metric.ball x₀ (δ / 2) ⊆ Ω :=
    (Metric.ball_subset_ball (half_le_self hδ.le)).trans hball
  obtain ⟨χ, hχ_d, -, hχ_one, hχ_s, hχ_sub⟩ :=
    isCompact_singleton.exists_contDiff_cutoff (Metric.isOpen_ball (x := x₀) (ε := δ / 2))
      (singleton_subset_iff.mpr (Metric.mem_ball_self hδ2))
  have hx₀_one : χ x₀ = 1 := interior_subset (hχ_one rfl)
  have hχ_not_ae : ¬ (χ =ᵐ[volume.restrict Ω] 0) := fun hae ↦ one_ne_zero (hx₀_one.symm.trans
      (Measure.eqOn_open_of_ae_eq hae hΩ hχ_d.continuous.continuousOn continuousOn_const hx₀))
  refine ⟨χ, ⟨hχ_s, hχ_d, hχ_sub.trans hball_sub⟩, hχ_not_ae, fun k hae ↦ ?_⟩
  have heq_Ω := Measure.eqOn_open_of_ae_eq hae hΩ
    (contDiff_partialDerivReal k hχ_d).continuous.continuousOn continuousOn_const
  have hall (x : Euclid3) : partialDerivReal k χ x = 0 := by
    by_cases hx : x ∈ Ω
    · exact heq_Ω hx
    · exact image_eq_zero_of_notMem_tsupport fun hm ↦
        hx (hball_sub (hχ_sub (tsupport_partialDerivReal_subset k χ hm)))
  let e_k : Euclid3 := EuclideanSpace.single k 1
  let γ : ℝ → Euclid3 := fun t ↦ x₀ + t • e_k
  have hγ_deriv (t : ℝ) : HasDerivAt (χ ∘ γ) 0 t := by
    have h1 : HasDerivAt γ e_k t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const e_k).const_add x₀
    have hcomp := (hχ_d.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t h1
    have hzero : fderiv ℝ χ (γ t) e_k = 0 := by simpa [e_k] using hall (γ t)
    rwa [hzero] at hcomp
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := χ ∘ γ) (C := 0) (s := Icc 0 (δ / 2))
    (fun t _ ↦ (hγ_deriv t).hasDerivWithinAt) (fun _ _ ↦ by simp)
    (convex_Icc 0 (δ / 2)) (left_mem_Icc.mpr hδ2.le) (right_mem_Icc.mpr hδ2.le)
  have h0 : (χ ∘ γ) 0 = 1 := by simp [γ, hx₀_one]
  have hfar : γ (δ / 2) ∉ Metric.ball x₀ (δ / 2) := by
    simp [Metric.mem_ball, dist_eq_norm, γ, norm_smul, Real.norm_of_nonneg hδ2.le, e_k]
  have h1 : (χ ∘ γ) (δ / 2) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := χ) fun hm ↦ hfar (hχ_sub hm)
  rw [h0, h1] at hmvt; norm_num at hmvt

/-- Nonempty open $\Omega$ admits $\chi \in C_c^\infty(\Omega)$ with positive integral. -/
lemma exists_cutoff_pos_integral (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ χ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Ω χ ∧ 0 < ∫ x in Ω, χ x := by
  rcases hne with ⟨x₀, hx₀⟩
  obtain ⟨χ, hχ_d, hχ_range, hχ_one, hχ_s, hχ_Ω⟩ :=
    isCompact_singleton.exists_contDiff_cutoff hΩ (singleton_subset_iff.mpr hx₀)
  have hχ_nn (x : Euclid3) : 0 ≤ χ x := (hχ_range (mem_range_self x)).1
  have hx₀_one : χ x₀ = 1 := interior_subset (hχ_one rfl)
  have hint : Integrable χ (volume.restrict Ω) :=
    (hχ_d.continuous.integrable_of_hasCompactSupport hχ_s).integrableOn
  refine ⟨χ, ⟨hχ_s, hχ_d, hχ_Ω⟩, ?_⟩
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hχ_nn) hint,
    Measure.restrict_apply hχ_d.continuous.isOpen_support.measurableSet]
  exact (hχ_d.continuous.isOpen_support.inter hΩ).measure_pos volume
    ⟨x₀, by simp [Function.mem_support, hx₀_one], hx₀⟩

/-- Positive witness for `HasComplexMultiIndexWeakDeriv` on nonempty open $\Omega$. -/
theorem exists_not_ae_zero_hasComplexMultiIndexWeakDeriv (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (k : Fin 3) : ∃ u w : Euclid3 → ℂ, ¬ (u =ᵐ[volume.restrict Ω] 0) ∧
      ¬ (w =ᵐ[volume.restrict Ω] 0) ∧ HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex k) u w := by
  obtain ⟨χ, hχ, hχ_ne, hd_ne⟩ := exists_smoothBump_partialDeriv_not_ae_zero hΩ hne
  refine ⟨fun x ↦ (χ x : ℂ), fun x ↦ (partialDerivReal k χ x : ℂ),
    fun hae ↦ hχ_ne (hae.mono fun _ hx ↦ by simpa using congrArg Complex.re hx),
    fun hae ↦ hd_ne k (hae.mono fun _ hx ↦ by simpa using congrArg Complex.re hx),
    ⟨?_, hasMultiIndexWeakDeriv_zero_fun Ω (unitMultiIndex k)⟩⟩
  have hwd := hasMultiIndexWeakDeriv_of_contDiff (Ω := Ω) (unitMultiIndex k) hχ.2.1
  rw [multiIndexPartialDeriv_unitMultiIndex] at hwd
  exact hwd.congr_ae (EventuallyEq.of_eq (funext fun x ↦ (Complex.ofReal_re _).symm))
    (EventuallyEq.of_eq (funext fun x ↦ (Complex.ofReal_re _).symm))

/-- Negative non-tautology witness for `HasComplexMultiIndexWeakDeriv` on nonempty open $\Omega$. -/
theorem not_hasComplexMultiIndexWeakDeriv_zero_one (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (k : Fin 3) : ¬ HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex k) 0 (fun _ ↦ 1) := by
  rintro ⟨hre, -⟩
  have hae := hre.ae_eq hΩ (hasMultiIndexWeakDeriv_zero_fun Ω (unitMultiIndex k))
  rcases hne with ⟨x₀, hx₀⟩
  exact one_ne_zero (Measure.eqOn_open_of_ae_eq hae hΩ continuousOn_const continuousOn_const hx₀)

end MultiIndexWeakDerivatives

end MeasureTheory
