module

public import PaperLib.Probability.Malliavin.QuantumBernoulli.ChaosBasis
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Quantum Bernoulli Annihilation, Creation, and Finite-Difference Operators

This module constructs the bounded annihilation, creation, equal-time number, and Bernoulli shift
operators (`ProbabilityTheory.bernoulliAnnihil`, `ProbabilityTheory.bernoulliCreate`,
`ProbabilityTheory.bernoulliNumber`, `ProbabilityTheory.bernoulliShift`) on
`Lp ℂ 2 (bernoulliNoiseMeasure p hp)` for any parameter sequence `p : ℕ → ℝ` with `0 < p n < 1`.
Using `ProbabilityTheory.bernoulliChaosBasis`, we establish unconditional chaotic series
expansions, mutual Hilbert-space adjointness, chaos-basis actions and uniqueness, unit operator
norms, and the pointwise Malliavin finite-difference gradient formula on cylinder functionals.

## Main declarations

* `ProbabilityTheory.bernoulliAnnihil`, `ProbabilityTheory.bernoulliCreate`,
  `ProbabilityTheory.bernoulliNumber`, `ProbabilityTheory.bernoulliShift`: annihilation, creation,
  number, and spin-flip shift operators on `Lp ℂ 2 (bernoulliNoiseMeasure p hp)`.
* `ProbabilityTheory.hasSum_bernoulliAnnihil`, `ProbabilityTheory.hasSum_bernoulliAnnihil_subtype`,
  `ProbabilityTheory.hasSum_bernoulliCreate`, `ProbabilityTheory.hasSum_bernoulliCreate_subtype`,
  `ProbabilityTheory.continuousLinearMap_eq_iff_bernoulliChaosLp`: chaotic series expansions and
  uniqueness on chaos monomials.
* `ProbabilityTheory.sqrt_mul_bernoulliChaosFun_update_sub`,
  `ProbabilityTheory.coeFn_bernoulliAnnihil_bernoulliChaosLp`,
  `ProbabilityTheory.coeFn_bernoulliAnnihil_toLp_of_mem_span`: Malliavin finite-difference gradient
  representation along the `k`-th spin coordinate.

## References

* Ce Wang, *The uniform measure for quantum walk on hypercube: A quantum Bernoulli noises
  approach*, arXiv:2211.07948 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal symmDiff

namespace ProbabilityTheory

/-! ### `ℓ²` coordinate-shift helper -/

private def bernoulliAnnihilSeq (k : ℕ) (c : lp (fun _ : Finset ℕ ↦ ℂ) 2) (τ : Finset ℕ) : ℂ :=
  if k ∈ τ then 0 else c (τ ∪ {k})

private lemma sum_rpow_bernoulliAnnihilSeq_le (k : ℕ) (c : lp (fun _ : Finset ℕ ↦ ℂ) 2)
    (s : Finset (Finset ℕ)) :
    ∑ τ ∈ s, ‖bernoulliAnnihilSeq k c τ‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖c‖ ^ (2 : ℝ≥0∞).toReal := by
  classical
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  let g : Finset ℕ → ℝ := fun σ ↦ ‖c σ‖ ^ (2 : ℝ≥0∞).toReal
  have hterm : ∀ τ : Finset ℕ,
      ‖bernoulliAnnihilSeq k c τ‖ ^ (2 : ℝ≥0∞).toReal = if k ∉ τ then g (τ ∪ {k}) else 0 :=
    fun τ ↦ by by_cases hk : k ∈ τ <;> simp [bernoulliAnnihilSeq, g, hk]
  simp_rw [hterm, ← Finset.sum_filter]
  have hinj : Set.InjOn (fun τ : Finset ℕ ↦ τ ∪ {k}) ↑(s.filter fun τ ↦ k ∉ τ) := by
    intro τ₁ hτ₁ τ₂ hτ₂ hEq
    have hsdiff := congrArg (· \ {k}) hEq
    rwa [Finset.union_sdiff_cancel_right (Finset.disjoint_singleton_right.mpr
        (Finset.mem_filter.mp hτ₁).2),
      Finset.union_sdiff_cancel_right (Finset.disjoint_singleton_right.mpr
        (Finset.mem_filter.mp hτ₂).2)] at hsdiff
  rw [← Finset.sum_image hinj]
  exact lp.sum_rpow_le_norm_rpow hp2 c _

private lemma memℓp_bernoulliAnnihilSeq (k : ℕ) (c : lp (fun _ : Finset ℕ ↦ ℂ) 2) :
    Memℓp (bernoulliAnnihilSeq k c) 2 :=
  memℓp_gen' (sum_rpow_bernoulliAnnihilSeq_le k c)

private def bernoulliAnnihilLpCLM (k : ℕ) :
    lp (fun _ : Finset ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Finset ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ⟨bernoulliAnnihilSeq k c, memℓp_bernoulliAnnihilSeq k c⟩
      map_add' := fun c₁ c₂ ↦ by
        ext τ
        change bernoulliAnnihilSeq k (c₁ + c₂) τ =
          bernoulliAnnihilSeq k c₁ τ + bernoulliAnnihilSeq k c₂ τ
        by_cases hk : k ∈ τ
        · simp [bernoulliAnnihilSeq, hk]
        · simp only [bernoulliAnnihilSeq, hk, ↓reduceIte]; rfl
      map_smul' := fun a c ↦ by
        ext τ
        change bernoulliAnnihilSeq k (a • c) τ = a • bernoulliAnnihilSeq k c τ
        by_cases hk : k ∈ τ
        · simp [bernoulliAnnihilSeq, hk]
        · simp only [bernoulliAnnihilSeq, hk, ↓reduceIte]; rfl }
    1
    (fun c ↦ by
      rw [one_mul]
      let d : lp (fun _ : Finset ℕ ↦ ℂ) 2 := ⟨_, memℓp_bernoulliAnnihilSeq k c⟩
      change ‖d‖ ≤ ‖c‖
      have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      rw [← Real.rpow_le_rpow_iff (norm_nonneg d) (norm_nonneg c) hp2]
      exact (isLUB_hasSum (fun _ ↦ by positivity) (lp.hasSum_norm hp2 d)).2
        (by rintro _ ⟨s, rfl⟩; exact sum_rpow_bernoulliAnnihilSeq_le k c s))

private lemma union_singleton_subtype_injective (k : ℕ) :
    Function.Injective (fun τ : {τ : Finset ℕ // k ∉ τ} ↦ τ.val ∪ {k}) := by
  rintro ⟨τ₁, hτ₁⟩ ⟨τ₂, hτ₂⟩ hEq
  apply Subtype.ext
  have hsdiff := congrArg (· \ {k}) hEq
  rwa [Finset.union_sdiff_cancel_right (Finset.disjoint_singleton_right.mpr hτ₁),
    Finset.union_sdiff_cancel_right (Finset.disjoint_singleton_right.mpr hτ₂)] at hsdiff

private lemma bernoulliStdVar_update_of_ne (p : ℕ → ℝ) {j k : ℕ} (hjk : j ≠ k)
    (ω : BernoulliSampleSpace) (s : BernoulliSpin) :
    bernoulliStdVar p j (Function.update ω k s) = bernoulliStdVar p j ω := by
  rw [bernoulliStdVar_def, bernoulliStdVar_def, bernoulliStdVarReal_def, bernoulliStdVarReal_def,
    bernoulliCoord_apply, bernoulliCoord_apply, Function.update_of_ne hjk]

private lemma bernoulliChaosFun_update_of_notMem (p : ℕ → ℝ) {k : ℕ} {τ : Finset ℕ} (hk : k ∉ τ)
    (ω : BernoulliSampleSpace) (s : BernoulliSpin) :
    bernoulliChaosFun p τ (Function.update ω k s) = bernoulliChaosFun p τ ω := by
  rw [bernoulliChaosFun_def, bernoulliChaosFun_def]
  exact Finset.prod_congr rfl fun j hj ↦
    bernoulliStdVar_update_of_ne p (fun hEq ↦ hk (by rwa [← hEq])) ω s

/-! ### Quantum Bernoulli annihilation, creation, number, and shift operators -/

section QuantumBernoulliOperators

variable (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1)

/-- The canonical chaos monomial map `bernoulliChaosLp p hp` is injective on `Finset ℕ`. -/
theorem injective_bernoulliChaosLp : Function.Injective (bernoulliChaosLp p hp) := fun σ τ h ↦ by
  have h1 := inner_bernoulliChaosLp p hp σ σ
  have h2 := inner_bernoulliChaosLp p hp σ τ
  rw [h] at h1 h2
  simp only [↓reduceIte] at h1
  rw [h1] at h2
  by_contra hne
  simp [hne] at h2

@[simp, grind =]
theorem bernoulliChaosLp_inj {σ τ : Finset ℕ} :
    bernoulliChaosLp p hp σ = bernoulliChaosLp p hp τ ↔ σ = τ :=
  (injective_bernoulliChaosLp p hp).eq_iff

@[simp]
theorem norm_bernoulliChaosLp (σ : Finset ℕ) : ‖bernoulliChaosLp p hp σ‖ = 1 :=
  (orthonormal_bernoulliChaosLp p hp).1 σ

@[simp]
theorem bernoulliChaosLp_ne_zero (σ : Finset ℕ) : bernoulliChaosLp p hp σ ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)

/-- The quantum Bernoulli annihilation operator `∂_k` at discrete time `k : ℕ` on
`Lp ℂ 2 (bernoulliNoiseMeasure p hp)`. -/
def bernoulliAnnihil (k : ℕ) :
    Lp ℂ 2 (bernoulliNoiseMeasure p hp) →L[ℂ] Lp ℂ 2 (bernoulliNoiseMeasure p hp) :=
  (bernoulliChaosBasis p hp).repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
    bernoulliAnnihilLpCLM k ∘L
      (bernoulliChaosBasis p hp).repr.toLinearIsometry.toContinuousLinearMap

/-- The quantum Bernoulli creation operator `∂_k^*` at discrete time `k : ℕ` on
`Lp ℂ 2 (bernoulliNoiseMeasure p hp)`, defined as the Hilbert-space adjoint of
`bernoulliAnnihil p hp k`. -/
def bernoulliCreate (k : ℕ) :
    Lp ℂ 2 (bernoulliNoiseMeasure p hp) →L[ℂ] Lp ℂ 2 (bernoulliNoiseMeasure p hp) :=
  (bernoulliAnnihil p hp k).adjoint

theorem bernoulliCreate_def (k : ℕ) :
    bernoulliCreate p hp k = (bernoulliAnnihil p hp k).adjoint := by rfl

/-- The equal-time quantum Bernoulli number operator `N_k = ∂_k^* ∂_k` at time `k : ℕ`. -/
def bernoulliNumber (k : ℕ) :
    Lp ℂ 2 (bernoulliNoiseMeasure p hp) →L[ℂ] Lp ℂ 2 (bernoulliNoiseMeasure p hp) :=
  bernoulliCreate p hp k * bernoulliAnnihil p hp k

theorem bernoulliNumber_def (k : ℕ) :
    bernoulliNumber p hp k = bernoulliCreate p hp k * bernoulliAnnihil p hp k := by rfl

/-- The quantum Bernoulli shift (spin-flip exchange) operator `S_k = ∂_k^* + ∂_k` at
time `k : ℕ`. -/
def bernoulliShift (k : ℕ) :
    Lp ℂ 2 (bernoulliNoiseMeasure p hp) →L[ℂ] Lp ℂ 2 (bernoulliNoiseMeasure p hp) :=
  bernoulliCreate p hp k + bernoulliAnnihil p hp k

theorem bernoulliShift_def (k : ℕ) :
    bernoulliShift p hp k = bernoulliCreate p hp k + bernoulliAnnihil p hp k := by rfl

private lemma repr_bernoulliAnnihil_apply (k : ℕ)
    (f : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) (τ : Finset ℕ) :
    (bernoulliChaosBasis p hp).repr (bernoulliAnnihil p hp k f) τ =
      if k ∈ τ then 0 else inner ℂ (bernoulliChaosLp p hp (τ ∪ {k})) f := by
  change (bernoulliChaosBasis p hp).repr ((bernoulliChaosBasis p hp).repr.symm
    (bernoulliAnnihilLpCLM k ((bernoulliChaosBasis p hp).repr f))) τ = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  change bernoulliAnnihilSeq k ((bernoulliChaosBasis p hp).repr f) τ = _
  simp only [bernoulliAnnihilSeq, HilbertBasis.repr_apply_apply, bernoulliChaosBasis_apply]

/-- The Hilbert-space adjoint of `bernoulliAnnihil p hp k` is `bernoulliCreate p hp k`. -/
@[simp] theorem adjoint_bernoulliAnnihil (k : ℕ) :
    (bernoulliAnnihil p hp k).adjoint = bernoulliCreate p hp k := by rfl

@[simp] theorem star_bernoulliAnnihil (k : ℕ) :
    star (bernoulliAnnihil p hp k) = bernoulliCreate p hp k := by rfl

@[simp] theorem adjoint_bernoulliCreate (k : ℕ) :
    (bernoulliCreate p hp k).adjoint = bernoulliAnnihil p hp k :=
  ContinuousLinearMap.adjoint_adjoint _

@[simp] theorem star_bernoulliCreate (k : ℕ) :
    star (bernoulliCreate p hp k) = bernoulliAnnihil p hp k := star_star _

/-- Fundamental adjointness identity `⟪∂_k f, g⟫ = ⟪f, ∂_k^* g⟫` on
`Lp ℂ 2 (bernoulliNoiseMeasure p hp)`. -/
theorem inner_bernoulliAnnihil_left (k : ℕ) (f g : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) :
    inner ℂ (bernoulliAnnihil p hp k f) g = inner ℂ f (bernoulliCreate p hp k g) :=
  (ContinuousLinearMap.adjoint_inner_right (bernoulliAnnihil p hp k) f g).symm

/-- Adjointness identity `⟪∂_k^* f, g⟫ = ⟪f, ∂_k g⟫` on `Lp ℂ 2 (bernoulliNoiseMeasure p hp)`. -/
theorem inner_bernoulliCreate_left (k : ℕ) (f g : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) :
    inner ℂ (bernoulliCreate p hp k f) g = inner ℂ f (bernoulliAnnihil p hp k g) :=
  ContinuousLinearMap.adjoint_inner_left (bernoulliAnnihil p hp k) g f

/-- Every annihilation operator `bernoulliAnnihil p hp k` is a contraction on
`Lp ℂ 2 (bernoulliNoiseMeasure p hp)`. -/
theorem norm_bernoulliAnnihil_apply_le (k : ℕ) (f : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) :
    ‖bernoulliAnnihil p hp k f‖ ≤ ‖f‖ := by
  change ‖(bernoulliChaosBasis p hp).repr.symm
    (bernoulliAnnihilLpCLM k ((bernoulliChaosBasis p hp).repr f))‖ ≤ ‖f‖
  rw [LinearIsometryEquiv.norm_map]
  calc
    ‖bernoulliAnnihilLpCLM k ((bernoulliChaosBasis p hp).repr f)‖
      ≤ ‖bernoulliAnnihilLpCLM k‖ * ‖(bernoulliChaosBasis p hp).repr f‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖(bernoulliChaosBasis p hp).repr f‖ := by
      gcongr; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    _ = ‖f‖ := by rw [one_mul, LinearIsometryEquiv.norm_map]

/-- Every creation operator `bernoulliCreate p hp k` is a contraction on
`Lp ℂ 2 (bernoulliNoiseMeasure p hp)`. -/
theorem norm_bernoulliCreate_apply_le (k : ℕ) (f : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) :
    ‖bernoulliCreate p hp k f‖ ≤ ‖f‖ := by
  calc
    ‖bernoulliCreate p hp k f‖ ≤ ‖bernoulliCreate p hp k‖ * ‖f‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖bernoulliAnnihil p hp k‖ * ‖f‖ := by
      rw [bernoulliCreate_def, LinearIsometryEquiv.norm_map]
    _ ≤ 1 * ‖f‖ := by
      gcongr
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ by
        simpa using norm_bernoulliAnnihil_apply_le p hp k g
    _ = ‖f‖ := one_mul _

/-! ### Basis action, series expansions, uniqueness, and unit operator norms -/

/-- Action of `bernoulliAnnihil p hp k` on the chaos basis vector `bernoulliChaosLp p hp σ`. -/
@[simp, grind =]
theorem bernoulliAnnihil_bernoulliChaosLp (k : ℕ) (σ : Finset ℕ) :
    bernoulliAnnihil p hp k (bernoulliChaosLp p hp σ) =
      (if k ∈ σ then (1 : ℂ) else 0) • bernoulliChaosLp p hp (σ \ {k}) := by
  classical
  apply (bernoulliChaosBasis p hp).repr.injective
  ext τ
  rw [repr_bernoulliAnnihil_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
    HilbertBasis.repr_apply_apply, bernoulliChaosBasis_apply, inner_bernoulliChaosLp,
    inner_bernoulliChaosLp, smul_eq_mul]
  by_cases hkσ : k ∈ σ <;> by_cases hkτ : k ∈ τ
  · have hne : τ ≠ σ \ {k} := fun h ↦ Finset.notMem_sdiff_of_mem_right (by simp) (h ▸ hkτ)
    simp [hkσ, hkτ, hne]
  · have heq : (insert k τ = σ) ↔ τ = σ \ {k} := by
      rw [← Finset.union_singleton]
      exact ⟨fun h ↦ by rw [← h,
        Finset.union_sdiff_cancel_right (Finset.disjoint_singleton_right.mpr hkτ)],
        fun h ↦ by rw [h, Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hkσ)]⟩
    simp [hkσ, hkτ, heq]
  · simp [hkσ, hkτ]
  · have hne : insert k τ ≠ σ := fun h ↦ hkσ (h ▸ Finset.mem_insert_self k τ)
    simp [hkσ, hkτ, hne]

/-- Action of `bernoulliAnnihil p hp k` on `bernoulliChaosLp p hp σ` when `k ∈ σ`. -/
theorem bernoulliAnnihil_bernoulliChaosLp_of_mem {k : ℕ} {σ : Finset ℕ} (hk : k ∈ σ) :
    bernoulliAnnihil p hp k (bernoulliChaosLp p hp σ) = bernoulliChaosLp p hp (σ \ {k}) := by
  simp [hk]

/-- Action of `bernoulliAnnihil p hp k` on `bernoulliChaosLp p hp σ` when `k ∉ σ`. -/
theorem bernoulliAnnihil_bernoulliChaosLp_of_notMem {k : ℕ} {σ : Finset ℕ} (hk : k ∉ σ) :
    bernoulliAnnihil p hp k (bernoulliChaosLp p hp σ) = 0 := by simp [hk]

private lemma repr_bernoulliCreate_apply (k : ℕ)
    (g : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) (ρ : Finset ℕ) :
    (bernoulliChaosBasis p hp).repr (bernoulliCreate p hp k g) ρ =
      if k ∈ ρ then inner ℂ (bernoulliChaosLp p hp (ρ \ {k})) g else 0 := by
  rw [HilbertBasis.repr_apply_apply, bernoulliChaosBasis_apply, ← inner_bernoulliAnnihil_left,
    bernoulliAnnihil_bernoulliChaosLp, inner_smul_left]
  by_cases hk : k ∈ ρ <;> simp [hk]

/-- Action of `bernoulliCreate p hp k` on the chaos basis vector `bernoulliChaosLp p hp σ`. -/
@[simp, grind =]
theorem bernoulliCreate_bernoulliChaosLp (k : ℕ) (σ : Finset ℕ) :
    bernoulliCreate p hp k (bernoulliChaosLp p hp σ) =
      (if k ∈ σ then (0 : ℂ) else 1) • bernoulliChaosLp p hp (σ ∪ {k}) := by
  classical
  apply (bernoulliChaosBasis p hp).repr.injective
  ext ρ
  rw [repr_bernoulliCreate_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
    HilbertBasis.repr_apply_apply, bernoulliChaosBasis_apply, inner_bernoulliChaosLp,
    inner_bernoulliChaosLp, smul_eq_mul]
  by_cases hkσ : k ∈ σ <;> by_cases hkρ : k ∈ ρ
  · have hne : ρ \ {k} ≠ σ := fun h ↦ Finset.notMem_sdiff_of_mem_right (by simp) (h ▸ hkσ)
    simp [hkσ, hkρ, hne]
  · simp [hkσ, hkρ]
  · have heq : (ρ \ {k} = σ) ↔ ρ = insert k σ := by
      rw [← Finset.union_singleton]
      exact ⟨fun h ↦ by rw [← h,
        Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hkρ)],
        fun h ↦ by rw [h,
          Finset.union_sdiff_cancel_right (Finset.disjoint_singleton_right.mpr hkσ)]⟩
    simp [hkσ, hkρ, heq]
  · have hne : ρ ≠ insert k σ := fun h ↦ hkρ (h ▸ Finset.mem_insert_self k σ)
    simp [hkσ, hkρ, hne]

/-- Action of `bernoulliCreate p hp k` on `bernoulliChaosLp p hp σ` when `k ∈ σ`. -/
theorem bernoulliCreate_bernoulliChaosLp_of_mem {k : ℕ} {σ : Finset ℕ} (hk : k ∈ σ) :
    bernoulliCreate p hp k (bernoulliChaosLp p hp σ) = 0 := by simp [hk]

/-- Action of `bernoulliCreate p hp k` on `bernoulliChaosLp p hp σ` when `k ∉ σ`. -/
theorem bernoulliCreate_bernoulliChaosLp_of_notMem {k : ℕ} {σ : Finset ℕ} (hk : k ∉ σ) :
    bernoulliCreate p hp k (bernoulliChaosLp p hp σ) = bernoulliChaosLp p hp (σ ∪ {k}) := by
  simp [hk]

/-- Unconditional series expansion of `bernoulliAnnihil p hp k f` indexed by `{τ // k ∉ τ}`. -/
theorem hasSum_bernoulliAnnihil_subtype (k : ℕ) (f : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) :
    HasSum (fun τ : {τ : Finset ℕ // k ∉ τ} ↦
        inner ℂ (bernoulliChaosLp p hp (τ.val ∪ {k})) f • bernoulliChaosLp p hp τ.val)
      (bernoulliAnnihil p hp k f) := by
  have hrepr := (bernoulliChaosBasis p hp).hasSum_repr (bernoulliAnnihil p hp k f)
  simp_rw [bernoulliChaosBasis_apply, repr_bernoulliAnnihil_apply] at hrepr
  have hcomp : (fun τ : {τ : Finset ℕ // k ∉ τ} ↦
      inner ℂ (bernoulliChaosLp p hp (τ.val ∪ {k})) f • bernoulliChaosLp p hp τ.val) =
    (fun τ : Finset ℕ ↦ (if k ∈ τ then 0 else inner ℂ (bernoulliChaosLp p hp (τ ∪ {k})) f) •
      bernoulliChaosLp p hp τ) ∘ Subtype.val := funext fun ⟨τ, hτ⟩ ↦ by simp [hτ]
  rw [hcomp]
  exact (Subtype.val_injective.hasSum_iff fun τ hτ ↦ by
    have hk : k ∈ τ := by simpa using hτ
    simp [hk]).mpr hrepr

/-- Unconditional series expansion
`∂_k f = ∑' σ, (1_σ(k) * ⟪Z_σ, f⟫) • Z_{σ \ {k}}` over `Finset ℕ`. -/
theorem hasSum_bernoulliAnnihil (k : ℕ) (f : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) :
    HasSum (fun σ : Finset ℕ ↦
        ((if k ∈ σ then (1 : ℂ) else 0) * inner ℂ (bernoulliChaosLp p hp σ) f) •
          bernoulliChaosLp p hp (σ \ {k}))
      (bernoulliAnnihil p hp k f) := by
  classical
  refine ((union_singleton_subtype_injective k).hasSum_iff fun σ hσ ↦ ?_).mp ?_
  · have hk : k ∉ σ := fun hk ↦ hσ ⟨⟨σ \ {k}, Finset.notMem_sdiff_of_mem_right (by simp)⟩,
      Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hk)⟩
    simp [hk]
  · have hEq : ((fun σ : Finset ℕ ↦
        ((if k ∈ σ then (1 : ℂ) else 0) * inner ℂ (bernoulliChaosLp p hp σ) f) •
          bernoulliChaosLp p hp (σ \ {k})) ∘ fun τ : {τ : Finset ℕ // k ∉ τ} ↦ τ.val ∪ {k}) =
      fun τ : {τ : Finset ℕ // k ∉ τ} ↦
        inner ℂ (bernoulliChaosLp p hp (τ.val ∪ {k})) f • bernoulliChaosLp p hp τ.val :=
      funext fun ⟨τ, hτ⟩ ↦ by
        dsimp only [Function.comp_apply]
        rw [Finset.union_sdiff_cancel_right (Finset.disjoint_singleton_right.mpr hτ)]
        simp
    rw [hEq]; exact hasSum_bernoulliAnnihil_subtype p hp k f

theorem bernoulliAnnihil_def (k : ℕ) (f : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) :
    bernoulliAnnihil p hp k f = ∑' σ : Finset ℕ,
      ((if k ∈ σ then (1 : ℂ) else 0) * inner ℂ (bernoulliChaosLp p hp σ) f) •
        bernoulliChaosLp p hp (σ \ {k}) :=
  (hasSum_bernoulliAnnihil p hp k f).tsum_eq.symm

/-- Unconditional series expansion of `bernoulliCreate p hp k g` indexed by `{τ // k ∉ τ}`. -/
theorem hasSum_bernoulliCreate_subtype (k : ℕ) (g : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) :
    HasSum (fun τ : {τ : Finset ℕ // k ∉ τ} ↦
        inner ℂ (bernoulliChaosLp p hp τ.val) g • bernoulliChaosLp p hp (τ.val ∪ {k}))
      (bernoulliCreate p hp k g) := by
  classical
  have hrepr := (bernoulliChaosBasis p hp).hasSum_repr (bernoulliCreate p hp k g)
  simp_rw [bernoulliChaosBasis_apply, repr_bernoulliCreate_apply] at hrepr
  have hcomp : (fun τ : {τ : Finset ℕ // k ∉ τ} ↦
      inner ℂ (bernoulliChaosLp p hp τ.val) g • bernoulliChaosLp p hp (τ.val ∪ {k})) =
    (fun ρ : Finset ℕ ↦ (if k ∈ ρ then inner ℂ (bernoulliChaosLp p hp (ρ \ {k})) g else 0) •
      bernoulliChaosLp p hp ρ) ∘ (fun τ : {τ : Finset ℕ // k ∉ τ} ↦ τ.val ∪ {k}) :=
    funext fun ⟨τ, hτ⟩ ↦ by
      dsimp only [Function.comp_apply]
      rw [Finset.union_sdiff_cancel_right (Finset.disjoint_singleton_right.mpr hτ)]
      simp
  rw [hcomp]
  exact ((union_singleton_subtype_injective k).hasSum_iff fun ρ hρ ↦ by
    have hk : k ∉ ρ := fun hk ↦ hρ ⟨⟨ρ \ {k}, Finset.notMem_sdiff_of_mem_right (by simp)⟩,
      Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hk)⟩
    simp [hk]).mpr hrepr

/-- Unconditional series expansion
`∂_k^* g = ∑' σ, ((1 - 1_σ(k)) * ⟪Z_σ, g⟫) • Z_{σ ∪ {k}}` over `Finset ℕ`. -/
theorem hasSum_bernoulliCreate (k : ℕ) (g : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) :
    HasSum (fun σ : Finset ℕ ↦
        ((if k ∈ σ then (0 : ℂ) else 1) * inner ℂ (bernoulliChaosLp p hp σ) g) •
          bernoulliChaosLp p hp (σ ∪ {k}))
      (bernoulliCreate p hp k g) := by
  refine (Subtype.val_injective (p := fun τ : Finset ℕ ↦ k ∉ τ) |>.hasSum_iff fun σ hσ ↦ ?_).mp ?_
  · have hk : k ∈ σ := by simpa using hσ
    simp [hk]
  · have hEq : ((fun σ : Finset ℕ ↦
        ((if k ∈ σ then (0 : ℂ) else 1) * inner ℂ (bernoulliChaosLp p hp σ) g) •
          bernoulliChaosLp p hp (σ ∪ {k})) ∘ Subtype.val) =
      fun τ : {τ : Finset ℕ // k ∉ τ} ↦
        inner ℂ (bernoulliChaosLp p hp τ.val) g • bernoulliChaosLp p hp (τ.val ∪ {k}) :=
      funext fun ⟨τ, hτ⟩ ↦ by simp [hτ]
    rw [hEq]; exact hasSum_bernoulliCreate_subtype p hp k g

/-- Two bounded `ℂ`-linear maps out of `Lp ℂ 2 (bernoulliNoiseMeasure p hp)` are equal if and only
if they agree on every chaos basis vector `bernoulliChaosLp p hp σ`. -/
theorem continuousLinearMap_eq_iff_bernoulliChaosLp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A B : Lp ℂ 2 (bernoulliNoiseMeasure p hp) →L[ℂ] F} :
    A = B ↔ ∀ σ : Finset ℕ, A (bernoulliChaosLp p hp σ) = B (bernoulliChaosLp p hp σ) := by
  refine ⟨fun h σ ↦ by rw [h], fun h ↦ ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hA := A.hasSum (hasSum_bernoulliChaosBasis p hp f)
  have hB := B.hasSum (hasSum_bernoulliChaosBasis p hp f)
  have hfun :
      (fun σ : Finset ℕ ↦ A (inner ℂ (bernoulliChaosLp p hp σ) f • bernoulliChaosLp p hp σ)) =
        fun σ : Finset ℕ ↦ B (inner ℂ (bernoulliChaosLp p hp σ) f • bernoulliChaosLp p hp σ) :=
    funext fun σ ↦ by rw [map_smul, map_smul, h σ]
  exact hA.unique (hfun ▸ hB)

/-- Unique characterization of `bernoulliAnnihil p hp k` by its action on chaos monomials. -/
theorem eq_bernoulliAnnihil_iff (k : ℕ)
    {T : Lp ℂ 2 (bernoulliNoiseMeasure p hp) →L[ℂ] Lp ℂ 2 (bernoulliNoiseMeasure p hp)} :
    T = bernoulliAnnihil p hp k ↔ ∀ σ : Finset ℕ,
      T (bernoulliChaosLp p hp σ) =
        (if k ∈ σ then (1 : ℂ) else 0) • bernoulliChaosLp p hp (σ \ {k}) := by
  rw [continuousLinearMap_eq_iff_bernoulliChaosLp]; simp

/-- Unique characterization of `bernoulliCreate p hp k` by its action on chaos monomials. -/
theorem eq_bernoulliCreate_iff (k : ℕ)
    {T : Lp ℂ 2 (bernoulliNoiseMeasure p hp) →L[ℂ] Lp ℂ 2 (bernoulliNoiseMeasure p hp)} :
    T = bernoulliCreate p hp k ↔ ∀ σ : Finset ℕ,
      T (bernoulliChaosLp p hp σ) =
        (if k ∈ σ then (0 : ℂ) else 1) • bernoulliChaosLp p hp (σ ∪ {k}) := by
  rw [continuousLinearMap_eq_iff_bernoulliChaosLp]; simp

/-- Each annihilation operator `bernoulliAnnihil p hp k` has unit operator norm. -/
@[simp]
theorem norm_bernoulliAnnihil (k : ℕ) : ‖bernoulliAnnihil p hp k‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
      simpa using norm_bernoulliAnnihil_apply_le p hp k f) ?_
  have hval : bernoulliAnnihil p hp k (bernoulliChaosLp p hp {k}) = bernoulliChaosLp p hp ∅ := by
    simp
  simpa [hval] using
    ContinuousLinearMap.le_opNorm (bernoulliAnnihil p hp k) (bernoulliChaosLp p hp {k})

/-- Each creation operator `bernoulliCreate p hp k` has unit operator norm. -/
@[simp]
theorem norm_bernoulliCreate (k : ℕ) : ‖bernoulliCreate p hp k‖ = 1 := by
  rw [bernoulliCreate_def, LinearIsometryEquiv.norm_map, norm_bernoulliAnnihil]

end QuantumBernoulliOperators

/-! ### Pointwise Malliavin finite-difference representation on cylinder functionals -/

section FiniteDifference

private lemma bernoulliStdVar_update_pos_sub_neg (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1)
    (k : ℕ) (ω : BernoulliSampleSpace) :
    bernoulliStdVar p k (Function.update ω k posBernoulliSpin) -
        bernoulliStdVar p k (Function.update ω k negBernoulliSpin) =
      1 / (Real.sqrt (p k * (1 - p k)) : ℂ) := by
  have hsqrt_ne : (Real.sqrt (p k * (1 - p k)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (hp k).1 (sub_pos.mpr (hp k).2))).ne'
  rw [bernoulliStdVar_def, bernoulliStdVar_def, bernoulliStdVarReal_def, bernoulliStdVarReal_def,
    bernoulliCoord_apply, bernoulliCoord_apply, Function.update_self, Function.update_self,
    coe_posBernoulliSpin, coe_negBernoulliSpin]
  push_cast; field_simp [hsqrt_ne]; ring

/-- Pointwise Malliavin finite-difference identity on Walsh–Bernoulli chaos monomials:
`√(p_k (1 - p_k)) (Z_σ(ω_k^{+1}) - Z_σ(ω_k^{-1})) = 1_σ(k) Z_{σ \ {k}}(ω)`. -/
theorem sqrt_mul_bernoulliChaosFun_update_sub (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1)
    (k : ℕ) (σ : Finset ℕ) (ω : BernoulliSampleSpace) :
    (Real.sqrt (p k * (1 - p k)) : ℂ) *
        (bernoulliChaosFun p σ (Function.update ω k posBernoulliSpin) -
          bernoulliChaosFun p σ (Function.update ω k negBernoulliSpin)) =
      (if k ∈ σ then (1 : ℂ) else 0) * bernoulliChaosFun p (σ \ {k}) ω := by
  classical
  by_cases hk : k ∈ σ
  · have hdecomp : σ = {k} ∪ (σ \ {k}) := by
      ext j; by_cases hjk : j = k <;> simp [hjk, hk]
    have hnot : k ∉ σ \ {k} := Finset.notMem_sdiff_of_mem_right (by simp)
    have hspin : ∀ s : BernoulliSpin, bernoulliChaosFun p σ (Function.update ω k s) =
        bernoulliStdVar p k (Function.update ω k s) * bernoulliChaosFun p (σ \ {k}) ω := fun s ↦ by
      conv_lhs => rw [hdecomp]
      rw [bernoulliChaosFun_union p (Finset.disjoint_singleton_left.mpr hnot), Pi.mul_apply,
        bernoulliChaosFun_singleton, bernoulliChaosFun_update_of_notMem p hnot]
    have hsqrt_ne : (Real.sqrt (p k * (1 - p k)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (hp k).1 (sub_pos.mpr (hp k).2))).ne'
    rw [hspin posBernoulliSpin, hspin negBernoulliSpin, ← sub_mul,
      bernoulliStdVar_update_pos_sub_neg p hp k ω, ← mul_assoc, mul_one_div_cancel hsqrt_ne,
      one_mul]
    simp [hk]
  · rw [bernoulliChaosFun_update_of_notMem p hk ω posBernoulliSpin,
      bernoulliChaosFun_update_of_notMem p hk ω negBernoulliSpin]
    simp [hk]

/-- Almost-everywhere pointwise finite-difference formula for `∂_k Z_σ`. -/
theorem coeFn_bernoulliAnnihil_bernoulliChaosLp (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1)
    (k : ℕ) (σ : Finset ℕ) :
    (bernoulliAnnihil p hp k (bernoulliChaosLp p hp σ) : BernoulliSampleSpace → ℂ) =ᵐ[
        bernoulliNoiseMeasure p hp]
      fun ω ↦ (Real.sqrt (p k * (1 - p k)) : ℂ) *
        (bernoulliChaosFun p σ (Function.update ω k posBernoulliSpin) -
          bernoulliChaosFun p σ (Function.update ω k negBernoulliSpin)) := by
  rw [bernoulliAnnihil_bernoulliChaosLp]
  filter_upwards [Lp.coeFn_smul (if k ∈ σ then (1 : ℂ) else 0) (bernoulliChaosLp p hp (σ \ {k})),
    coeFn_bernoulliChaosLp p hp (σ \ {k})] with ω hsmul hchaos
  rw [hsmul, Pi.smul_apply, hchaos, smul_eq_mul,
    ← sqrt_mul_bernoulliChaosFun_update_sub p hp k σ ω]

/-- For every cylinder functional `f` in the complex linear span of `bernoulliChaosFun p`,
`bernoulliAnnihil p hp k` acts almost everywhere as the discrete Malliavin gradient
`ω ↦ √(p_k (1 - p_k)) (f(ω_k^{+1}) - f(ω_k^{-1}))`. -/
theorem coeFn_bernoulliAnnihil_toLp_of_mem_span (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1)
    (k : ℕ) {f : BernoulliSampleSpace → ℂ}
    (hf : f ∈ Submodule.span ℂ (Set.range (bernoulliChaosFun p)))
    (hf_lp : MemLp f 2 (bernoulliNoiseMeasure p hp)) :
    (bernoulliAnnihil p hp k (hf_lp.toLp f) : BernoulliSampleSpace → ℂ) =ᵐ[
        bernoulliNoiseMeasure p hp]
      fun ω ↦ (Real.sqrt (p k * (1 - p k)) : ℂ) *
        (f (Function.update ω k posBernoulliSpin) -
          f (Function.update ω k negBernoulliSpin)) := by
  have hmemLp : ∀ g ∈ Submodule.span ℂ (Set.range (bernoulliChaosFun p)),
      MemLp g 2 (bernoulliNoiseMeasure p hp) := fun g hg ↦
    Submodule.span_induction (by rintro _ ⟨σ, rfl⟩; exact memLp_bernoulliChaosFun p hp σ)
      MemLp.zero (fun _ _ _ _ ↦ MemLp.add) (fun c _ _ h ↦ h.const_smul c) hg
  revert hf_lp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨σ, rfl⟩ hf_lp
    have heq : hf_lp.toLp (bernoulliChaosFun p σ) = bernoulliChaosLp p hp σ := by
      rw [bernoulliChaosLp_def, MemLp.toLp_eq_toLp_iff]
    rw [heq]; exact coeFn_bernoulliAnnihil_bernoulliChaosLp p hp k σ
  · intro hf_lp
    rw [MemLp.toLp_zero, map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 (bernoulliNoiseMeasure p hp)] with ω h0
    rw [h0]; simp
  · intro u v hu hv ihu ihv h_uv
    have hu_lp := hmemLp u hu; have hv_lp := hmemLp v hv
    have hadd : h_uv.toLp (u + v) = hu_lp.toLp u + hv_lp.toLp v := by
      rw [← MemLp.toLp_add hu_lp hv_lp, MemLp.toLp_eq_toLp_iff]
    rw [hadd, map_add]
    filter_upwards [Lp.coeFn_add (bernoulliAnnihil p hp k (hu_lp.toLp u))
      (bernoulliAnnihil p hp k (hv_lp.toLp v)), ihu hu_lp, ihv hv_lp] with ω hcoe hu_ae hv_ae
    rw [hcoe, Pi.add_apply, hu_ae, hv_ae]; simp only [Pi.add_apply]; ring
  · intro c u hu ihu hcu_lp
    have hu_lp := hmemLp u hu
    have hsmul : hcu_lp.toLp (c • u) = c • hu_lp.toLp u := by
      rw [← MemLp.toLp_const_smul c hu_lp, MemLp.toLp_eq_toLp_iff]
    rw [hsmul, map_smul]
    filter_upwards [Lp.coeFn_smul c (bernoulliAnnihil p hp k (hu_lp.toLp u)), ihu hu_lp] with
      ω hcoe hu_ae
    rw [hcoe, Pi.smul_apply, hu_ae]; simp only [Pi.smul_apply, smul_eq_mul]; ring

end FiniteDifference

end ProbabilityTheory

end
