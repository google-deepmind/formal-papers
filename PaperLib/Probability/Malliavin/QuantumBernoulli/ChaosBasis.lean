module

public import PaperLib.Probability.Malliavin.QuantumBernoulli.SampleSpace
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Positivity

/-!
# Walsh–Bernoulli Chaos Monomials and Canonical Chaotic Hilbert Basis

This module develops the Walsh–Bernoulli chaos monomials `Z_σ = ∏_{j ∈ σ} Z_j`
(`ProbabilityTheory.bernoulliChaosFun` and `ProbabilityTheory.bernoulliChaosLp`) indexed by finite
subsets `σ : Finset ℕ` on the canonical inhomogeneous Bernoulli probability space
`(BernoulliSampleSpace, bernoulliNoiseMeasure p hp)` constructed in
`PaperLib.Probability.Malliavin.QuantumBernoulli.SampleSpace`. We establish their
orthonormality, prove the chaotic representation theorem
(`span_bernoulliChaosLp_topologicalClosure`) via Dynkin's `π`-`λ` induction on finite coordinate
rectangles, construct the canonical `HilbertBasis` (`ProbabilityTheory.bernoulliChaosBasis`) of
`Lp ℂ 2 (bernoulliNoiseMeasure p hp)`,
and deduce separability and infinite-dimensionality of `Lp ℂ 2 (bernoulliNoiseMeasure p hp)`.

## Main declarations

* `ProbabilityTheory.bernoulliChaosFun`, `ProbabilityTheory.bernoulliChaosLp`,
  `ProbabilityTheory.coeFn_bernoulliChaosLp`: pointwise and `L²` Walsh–Bernoulli chaos monomials
  indexed by `Finset ℕ`.
* `ProbabilityTheory.integral_bernoulliChaosFun_of_nonempty`,
  `ProbabilityTheory.inner_bernoulliChaosLp`,
  `ProbabilityTheory.orthonormal_bernoulliChaosLp`: mean-zero property for nonempty subsets and
  orthonormality in `Lp ℂ 2 (bernoulliNoiseMeasure p hp)`.
* `ProbabilityTheory.span_bernoulliChaosLp_topologicalClosure`,
  `ProbabilityTheory.bernoulliChaosBasis`,
  `ProbabilityTheory.hasSum_bernoulliChaosBasis`: norm density of the chaotic span, canonical
  `HilbertBasis` of `Lp ℂ 2 (bernoulliNoiseMeasure p hp)`, and unconditional chaotic expansion.
* `ProbabilityTheory.separableSpace_bernoulliLp`,
  `ProbabilityTheory.not_finiteDimensional_bernoulliLp`: separability and infinite-dimensionality
  of `Lp ℂ 2 (bernoulliNoiseMeasure p hp)`.

## References

* Ce Wang, *The uniform measure for quantum walk on hypercube: A quantum Bernoulli noises
  approach*, arXiv:2211.07948 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal symmDiff

namespace ProbabilityTheory

/-! ### Walsh–Bernoulli chaos monomials and orthonormality -/

/-- Pointwise Walsh–Bernoulli chaos monomial `Z_σ(ω) = ∏_{j ∈ σ} Z_j(ω)` indexed by a finite set
`σ : Finset ℕ`. -/
def bernoulliChaosFun (p : ℕ → ℝ) (σ : Finset ℕ) (ω : BernoulliSampleSpace) : ℂ :=
  ∏ j ∈ σ, bernoulliStdVar p j ω

theorem bernoulliChaosFun_def (p : ℕ → ℝ) (σ : Finset ℕ) (ω : BernoulliSampleSpace) :
    bernoulliChaosFun p σ ω = ∏ j ∈ σ, bernoulliStdVar p j ω := by rfl

@[simp, grind =]
theorem bernoulliChaosFun_empty (p : ℕ → ℝ) : bernoulliChaosFun p ∅ = 1 := by
  ext ω; simp [bernoulliChaosFun_def]

@[simp, grind =]
theorem bernoulliChaosFun_singleton (p : ℕ → ℝ) (k : ℕ) :
    bernoulliChaosFun p {k} = bernoulliStdVar p k := by
  ext ω; simp [bernoulliChaosFun_def]

@[simp, grind =]
theorem bernoulliChaosFun_union (p : ℕ → ℝ) {σ τ : Finset ℕ} (h : Disjoint σ τ) :
    bernoulliChaosFun p (σ ∪ τ) = bernoulliChaosFun p σ * bernoulliChaosFun p τ := by
  classical
  ext ω; simp [bernoulliChaosFun_def, Finset.prod_union h]

@[simp, grind =]
theorem star_bernoulliChaosFun (p : ℕ → ℝ) (σ : Finset ℕ) (ω : BernoulliSampleSpace) :
    star (bernoulliChaosFun p σ ω) = bernoulliChaosFun p σ ω := by
  simp [bernoulliChaosFun_def]

/-- Every chaos monomial `bernoulliChaosFun p σ` is measurable. -/
@[fun_prop]
theorem measurable_bernoulliChaosFun (p : ℕ → ℝ) (σ : Finset ℕ) :
    Measurable (bernoulliChaosFun p σ) :=
  Finset.measurable_prod σ fun j _ ↦ measurable_bernoulliStdVar p j

/-- Every chaos monomial `bernoulliChaosFun p σ` is bounded and hence square-integrable with
respect to `bernoulliNoiseMeasure p hp`. -/
theorem memLp_bernoulliChaosFun
    (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) (σ : Finset ℕ) :
    MemLp (bernoulliChaosFun p σ) 2 (bernoulliNoiseMeasure p hp) := by
  refine MemLp.of_bound (measurable_bernoulliChaosFun p σ).aestronglyMeasurable
    (∏ j ∈ σ, max ‖bernoulliStdVar p j (fun _ ↦ posBernoulliSpin)‖
      ‖bernoulliStdVar p j (fun _ ↦ negBernoulliSpin)‖)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [bernoulliChaosFun_def, Complex.norm_prod]
  gcongr with j
  exact norm_bernoulliStdVar_le_max p j ω

/-- Equivalence class in `Lp ℂ 2 (bernoulliNoiseMeasure p hp)` of the chaos monomial
`bernoulliChaosFun p σ`. -/
def bernoulliChaosLp (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) (σ : Finset ℕ) :
    Lp ℂ 2 (bernoulliNoiseMeasure p hp) :=
  (memLp_bernoulliChaosFun p hp σ).toLp (bernoulliChaosFun p σ)

theorem bernoulliChaosLp_def (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) (σ : Finset ℕ) :
    bernoulliChaosLp p hp σ = (memLp_bernoulliChaosFun p hp σ).toLp (bernoulliChaosFun p σ) := by
  rfl

/-- Almost-everywhere evaluation of `bernoulliChaosLp p hp σ` as `bernoulliChaosFun p σ`. -/
theorem coeFn_bernoulliChaosLp (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) (σ : Finset ℕ) :
    (bernoulliChaosLp p hp σ : BernoulliSampleSpace → ℂ) =ᵐ[bernoulliNoiseMeasure p hp]
      bernoulliChaosFun p σ :=
  (memLp_bernoulliChaosFun p hp σ).coeFn_toLp

/-- Integral of the pointwise product `bernoulliChaosFun p σ * bernoulliChaosFun p τ` under
`bernoulliNoiseMeasure p hp`. -/
private lemma integral_bernoulliChaosFun_mul
    (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) (σ τ : Finset ℕ) :
    ∫ ω, bernoulliChaosFun p σ ω * bernoulliChaosFun p τ ω ∂(bernoulliNoiseMeasure p hp) =
      if σ = τ then 1 else 0 := by
  classical
  let μ := bernoulliNoiseMeasure p hp
  let J : Finset ℕ := σ ∪ τ
  let g : ℕ → ℂ → ℂ := fun j z ↦ (if j ∈ σ then z else 1) * (if j ∈ τ then z else 1)
  have hprod : ∀ ω, bernoulliChaosFun p σ ω * bernoulliChaosFun p τ ω =
      ∏ i : J, g i.val (bernoulliStdVar p i.val ω) := fun ω ↦ by
    rw [Finset.prod_coe_sort J (fun j ↦ g j (bernoulliStdVar p j ω)), Finset.prod_mul_distrib]
    have hσ : (∏ j ∈ J, if j ∈ σ then bernoulliStdVar p j ω else 1) = bernoulliChaosFun p σ ω := by
      rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_left,
        bernoulliChaosFun_def]
    have hτ : (∏ j ∈ J, if j ∈ τ then bernoulliStdVar p j ω else 1) = bernoulliChaosFun p τ ω := by
      rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_right,
        bernoulliChaosFun_def]
    rw [hσ, hτ]
  simp_rw [hprod]
  have hind : iIndepFun (fun i : J ↦ bernoulliStdVar p i.val) μ :=
    (iIndepFun_bernoulliStdVar p hp).precomp Subtype.val_injective
  have hg_meas : ∀ i : J, Measurable (g i.val) := fun i ↦ by dsimp [g]; fun_prop
  rw [hind.integral_fun_prod_comp (fun i ↦ (measurable_bernoulliStdVar p i.val).aemeasurable)
    (fun i ↦ (hg_meas i).aestronglyMeasurable),
    Finset.prod_coe_sort J (fun j ↦ ∫ ω, g j (bernoulliStdVar p j ω) ∂μ)]
  split_ifs with hστ
  · subst hστ
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hjσ : j ∈ σ := by simpa [J] using hj
    have h_eq : ∀ ω, g j (bernoulliStdVar p j ω) = ((‖bernoulliStdVar p j ω‖ ^ 2 : ℝ) : ℂ) :=
      fun ω ↦ by
        simp only [g, hjσ, ↓reduceIte, bernoulliStdVar_def, Complex.norm_real, Real.norm_eq_abs,
          sq_abs]
        push_cast; ring
    simp_rw [h_eq]
    rw [integral_complex_ofReal, integral_norm_sq_bernoulliStdVar p hp j, Complex.ofReal_one]
  · have hdiff : ∃ j₀, (j₀ ∈ σ ∧ j₀ ∉ τ) ∨ (j₀ ∉ σ ∧ j₀ ∈ τ) := by
      by_contra! h_all; apply hστ; ext j
      exact ⟨(h_all j).1, fun hj ↦ by_contra fun hnj ↦ (h_all j).2 hnj hj⟩
    rcases hdiff with ⟨j₀, ⟨hjσ, hjτ⟩ | ⟨hjσ, hjτ⟩⟩
    · exact Finset.prod_eq_zero (Finset.mem_union_left τ hjσ)
        (by simp [g, hjσ, hjτ, μ, integral_bernoulliStdVar p hp j₀])
    · exact Finset.prod_eq_zero (Finset.mem_union_right σ hjτ)
        (by simp [g, hjσ, hjτ, μ, integral_bernoulliStdVar p hp j₀])

/-- Every nonempty chaos monomial `bernoulliChaosFun p σ` has mean zero under
`bernoulliNoiseMeasure p hp`. -/
theorem integral_bernoulliChaosFun_of_nonempty (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1)
    {σ : Finset ℕ} (hσ : σ.Nonempty) :
    ∫ ω, bernoulliChaosFun p σ ω ∂(bernoulliNoiseMeasure p hp) = 0 := by
  simpa [hσ.ne_empty] using integral_bernoulliChaosFun_mul p hp σ ∅

/-- Inner product formula `⟪Z_σ, Z_τ⟫ = δ_{σ, τ}` for Walsh–Bernoulli chaos monomials in
`Lp ℂ 2 (bernoulliNoiseMeasure p hp)`. -/
theorem inner_bernoulliChaosLp
    (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) (σ τ : Finset ℕ) :
    inner ℂ (bernoulliChaosLp p hp σ) (bernoulliChaosLp p hp τ) = if σ = τ then 1 else 0 := by
  rw [L2.inner_def]
  have hae : (fun ω ↦ inner ℂ (bernoulliChaosLp p hp σ ω) (bernoulliChaosLp p hp τ ω)) =ᵐ[
      bernoulliNoiseMeasure p hp]
      fun ω ↦ bernoulliChaosFun p σ ω * bernoulliChaosFun p τ ω := by
    filter_upwards [coeFn_bernoulliChaosLp p hp σ, coeFn_bernoulliChaosLp p hp τ] with ω hσ hτ
    rw [hσ, hτ, RCLike.inner_apply]
    change bernoulliChaosFun p τ ω * star (bernoulliChaosFun p σ ω) = _
    rw [star_bernoulliChaosFun, mul_comm]
  rw [integral_congr_ae hae]
  exact integral_bernoulliChaosFun_mul p hp σ τ

/-- The Walsh–Bernoulli chaos monomials `(bernoulliChaosLp p hp σ)_{σ : Finset ℕ}` form an
orthonormal family in `Lp ℂ 2 (bernoulliNoiseMeasure p hp)`. -/
theorem orthonormal_bernoulliChaosLp (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) :
    Orthonormal ℂ (bernoulliChaosLp p hp) :=
  orthonormal_iff_ite.mpr (inner_bernoulliChaosLp p hp)

/-! ### Chaotic representation theorem and canonical Hilbert basis -/

/-- Every finite product `ω ↦ ∏_{i ∈ I} φ_i(ζ_i(ω))` lies in the complex linear span of the
pointwise chaos monomials `bernoulliChaosFun p`. -/
private lemma prod_comp_bernoulliCoord_mem_span_chaosFun
    (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) (I : Finset ℕ) (φ : ℕ → BernoulliSpin → ℂ) :
    (fun ω : BernoulliSampleSpace ↦ ∏ i ∈ I, φ i (bernoulliCoord i ω)) ∈
      Submodule.span ℂ (bernoulliChaosFun p '' (I.powerset : Set (Finset ℕ))) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      have h_one : (fun _ : BernoulliSampleSpace ↦ (1 : ℂ)) = bernoulliChaosFun p ∅ :=
        (bernoulliChaosFun_empty p).symm
      simp [h_one]
  | @insert k J hkJ ih =>
      obtain ⟨⟨a, b⟩, hab, -⟩ := existsUnique_add_mul_bernoulliStdVar p hp k (φ k)
      have h_split :
          (fun ω : BernoulliSampleSpace ↦ ∏ i ∈ insert k J, φ i (bernoulliCoord i ω)) =
            (fun ω ↦ a + b * bernoulliStdVar p k ω) *
              (fun ω ↦ ∏ i ∈ J, φ i (bernoulliCoord i ω)) := by
        ext ω
        rw [Finset.prod_insert hkJ, Pi.mul_apply, hab ω]
      rw [h_split]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ih
      · rintro _ ⟨σ, hσ, rfl⟩
        have hσJ : σ ⊆ J := Finset.mem_powerset.mp hσ
        have hkσ : k ∉ σ := fun h ↦ hkJ (hσJ h)
        have h_mul :
            (fun ω ↦ a + b * bernoulliStdVar p k ω) * bernoulliChaosFun p σ =
              a • bernoulliChaosFun p σ + b • bernoulliChaosFun p (insert k σ) := by
          ext ω
          have hins : insert k σ = {k} ∪ σ := by ext x; simp
          rw [hins, bernoulliChaosFun_union p (Finset.disjoint_singleton_left.mpr hkσ)]
          simp only [bernoulliChaosFun_singleton, Pi.mul_apply, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          ring
        rw [h_mul]
        have hσ_mem : σ ∈ (insert k J).powerset :=
          Finset.mem_powerset.mpr (hσJ.trans (Finset.subset_insert k J))
        have hins_mem : insert k σ ∈ (insert k J).powerset :=
          Finset.mem_powerset.mpr (Finset.insert_subset_insert k hσJ)
        exact add_mem
          (Submodule.smul_mem _ a (Submodule.subset_span ⟨σ, hσ_mem, rfl⟩))
          (Submodule.smul_mem _ b (Submodule.subset_span ⟨insert k σ, hins_mem, rfl⟩))
      · simp
      · intro u v _ _ hu hv
        rw [mul_add]
        exact add_mem hu hv
      · intro c u _ hu
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ c hu

/-- Every function in the algebraic span of `bernoulliChaosFun p` is in `ℒ²` and projects into
the algebraic span of `bernoulliChaosLp p hp`. -/
private lemma exists_memLp_toLp_mem_span_chaosLp
    (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) {f : BernoulliSampleSpace → ℂ}
    (hf : f ∈ Submodule.span ℂ (Set.range (bernoulliChaosFun p))) :
    ∃ hLP : MemLp f 2 (bernoulliNoiseMeasure p hp),
      hLP.toLp f ∈ Submodule.span ℂ (Set.range (bernoulliChaosLp p hp)) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨σ, rfl⟩
    exact ⟨memLp_bernoulliChaosFun p hp σ,
      Submodule.subset_span ⟨σ, (bernoulliChaosLp_def p hp σ).symm⟩⟩
  · exact ⟨MemLp.zero, by simp⟩
  · exact fun u v _ _ ⟨hu, hu_mem⟩ ⟨hv, hv_mem⟩ ↦
      ⟨hu.add hv, by rw [MemLp.toLp_add hu hv]; exact add_mem hu_mem hv_mem⟩
  · exact fun c u _ ⟨hu, hu_mem⟩ ↦
      ⟨hu.const_smul c, by rw [MemLp.toLp_const_smul c hu]; exact Submodule.smul_mem _ c hu_mem⟩

/-- The indicator in `Lp ℂ 2` of every finite coordinate rectangle `(I : Set ℕ).pi t` belongs to
the algebraic span of `bernoulliChaosLp p hp`. -/
private lemma indicatorConstLp_pi_mem_span_chaosLp
    (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) (I : Finset ℕ) (t : ℕ → Set BernoulliSpin)
    (hs : MeasurableSet ((I : Set ℕ).pi t)) :
    indicatorConstLp 2 hs (measure_ne_top (bernoulliNoiseMeasure p hp) _) (1 : ℂ) ∈
      Submodule.span ℂ (Set.range (bernoulliChaosLp p hp)) := by
  classical
  let φ : ℕ → BernoulliSpin → ℂ := fun i s ↦ (t i).indicator (fun _ ↦ (1 : ℂ)) s
  have h_ind_eq : ((I : Set ℕ).pi t).indicator (fun _ ↦ (1 : ℂ)) =
      fun ω : BernoulliSampleSpace ↦ ∏ i ∈ I, φ i (bernoulliCoord i ω) := by
    ext ω
    simp_rw [bernoulliCoord_apply]
    by_cases hω : ω ∈ (I : Set ℕ).pi t
    · rw [Set.indicator_of_mem hω]
      exact (Finset.prod_eq_one fun i hi ↦ Set.indicator_of_mem (hω i hi) _).symm
    · rw [Set.indicator_of_notMem hω]
      simp only [Set.mem_pi, Finset.mem_coe, not_forall] at hω
      rcases hω with ⟨i₀, hi₀, hnot⟩
      exact (Finset.prod_eq_zero hi₀ (Set.indicator_of_notMem hnot _)).symm
  have h_mem_fun :
      (fun ω : BernoulliSampleSpace ↦ ∏ i ∈ I, φ i (bernoulliCoord i ω)) ∈
        Submodule.span ℂ (Set.range (bernoulliChaosFun p)) :=
    Submodule.span_mono (image_subset_range _ _)
      (prod_comp_bernoulliCoord_mem_span_chaosFun p hp I φ)
  rw [← h_ind_eq] at h_mem_fun
  obtain ⟨hLP, hLP_mem⟩ := exists_memLp_toLp_mem_span_chaosLp p hp h_mem_fun
  have h_eq_lp :
      indicatorConstLp 2 hs (measure_ne_top (bernoulliNoiseMeasure p hp) _) (1 : ℂ) =
        hLP.toLp (((I : Set ℕ).pi t).indicator (fun _ ↦ (1 : ℂ))) := by
    rw [indicatorConstLp, MemLp.toLp_eq_toLp_iff]
  rwa [h_eq_lp]

/-- Closedness of a closed `ℂ`-submodule of `Lp ℂ 2 μ` (for a finite measure `μ`) under countable
pairwise disjoint unions of set indicators. -/
private lemma indicatorConstLp_iUnion_mem_of_isClosed {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {K : Submodule ℂ (Lp ℂ 2 μ)}
    (hK_closed : IsClosed (K : Set (Lp ℂ 2 μ)))
    {f : ℕ → Set Ω} (hdisj : Pairwise (Function.onFun Disjoint f))
    (hf_meas : ∀ n, MeasurableSet (f n))
    (hf_mem : ∀ n (hn : MeasurableSet (f n)),
      indicatorConstLp 2 hn (measure_ne_top μ _) (1 : ℂ) ∈ K)
    (hU : MeasurableSet (⋃ n, f n)) :
    indicatorConstLp 2 hU (measure_ne_top μ (⋃ n, f n)) (1 : ℂ) ∈ K := by
  let U := ⋃ n, f n
  let U_part : ℕ → Set Ω := fun N ↦ ⋃ n ∈ Finset.range N, f n
  have hU_part_meas : ∀ N, MeasurableSet (U_part N) :=
    fun N ↦ Finset.measurableSet_biUnion _ fun n _ ↦ hf_meas n
  have hU_part_mem : ∀ N,
      indicatorConstLp 2 (hU_part_meas N) (measure_ne_top μ (U_part N)) (1 : ℂ) ∈ K := by
    intro N
    induction N with
    | zero =>
        have heq : indicatorConstLp 2 (hU_part_meas 0) (measure_ne_top μ (U_part 0)) (1 : ℂ) =
            indicatorConstLp 2 MeasurableSet.empty (measure_ne_top μ ∅) (1 : ℂ) := by
          rw [indicatorConstLp_inj _ _ _ _ one_ne_zero]
          simp [U_part]
        rw [heq, indicatorConstLp_empty]
        exact K.zero_mem
    | succ N ihN =>
        have hdisjN : Disjoint (U_part N) (f N) := by
          rw [Set.disjoint_left]
          intro ω hω₁ hω₂
          simp only [U_part, mem_iUnion, Finset.mem_range] at hω₁
          obtain ⟨m, hm, hωm⟩ := hω₁
          exact Set.disjoint_left.mp (hdisj hm.ne) hωm hω₂
        have h_succ : U_part (N + 1) = U_part N ∪ f N := by
          ext ω
          simp only [U_part, mem_iUnion, Finset.mem_range, mem_union]
          exact ⟨fun ⟨m, hm, hω⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hm).elim
            (fun hlt ↦ Or.inl ⟨m, hlt, hω⟩) (fun hEq ↦ hEq ▸ Or.inr hω),
            fun h ↦ h.elim (fun ⟨m, hm, hω⟩ ↦ ⟨m, Nat.lt_succ_of_lt hm, hω⟩)
              (fun hω ↦ ⟨N, Nat.lt_succ_self N, hω⟩)⟩
        have h_add :
            indicatorConstLp 2 (hU_part_meas (N + 1)) (measure_ne_top μ _) (1 : ℂ) =
              indicatorConstLp 2 (hU_part_meas N) (measure_ne_top μ _) (1 : ℂ) +
                indicatorConstLp 2 (hf_meas N) (measure_ne_top μ _) (1 : ℂ) := by
          rw [indicatorConstLp, indicatorConstLp, indicatorConstLp, ← MemLp.toLp_add,
            MemLp.toLp_eq_toLp_iff]
          exact Eventually.of_forall fun ω ↦ by
            rw [h_succ, Set.indicator_union_of_disjoint hdisjN, Pi.add_apply]
        rw [h_add]
        exact K.add_mem ihN (hf_mem N (hf_meas N))
  have h_sub : ∀ N, U_part N ⊆ U := fun N ω hω ↦ by
    simp only [U_part, mem_iUnion] at hω
    rcases hω with ⟨n, _, hn⟩
    exact mem_iUnion_of_mem n hn
  have h_anti : Antitone (fun N ↦ U \ U_part N) := fun M N hMN ↦ sdiff_le_sdiff_left fun ω hω ↦ by
    simp only [U_part, mem_iUnion, Finset.mem_range] at hω ⊢
    rcases hω with ⟨n, hn, hωn⟩
    exact ⟨n, lt_of_lt_of_le hn hMN, hωn⟩
  have h_inter : (⋂ N, (U \ U_part N)) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro ω hω
    rw [Set.mem_iInter] at hω
    obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp (hω 0).1
    exact (hω (n₀ + 1)).2 (Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self n₀)) hn₀)
  have h_tendsto_meas : Tendsto (fun N ↦ μ (U_part N ∆ U)) atTop (𝓝 0) := by
    simp_rw [fun N ↦ symmDiff_of_le (h_sub N)]
    have hU_meas : MeasurableSet U := MeasurableSet.iUnion hf_meas
    have h_lim := tendsto_measure_iInter_atTop
      (fun N ↦ (hU_meas.diff (hU_part_meas N)).nullMeasurableSet) h_anti ⟨0, measure_ne_top μ _⟩
    rwa [h_inter, measure_empty] at h_lim
  exact hK_closed.mem_of_tendsto
    (tendsto_indicatorConstLp_set ENNReal.ofNat_ne_top h_tendsto_meas)
    (Eventually.of_forall hU_part_mem)

/-- Chaotic representation property: the complex linear span of the Walsh–Bernoulli chaos
monomials `bernoulliChaosLp p hp` is norm-dense in `Lp ℂ 2 (bernoulliNoiseMeasure p hp)`. -/
theorem span_bernoulliChaosLp_topologicalClosure
    (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) :
    (Submodule.span ℂ (Set.range (bernoulliChaosLp p hp))).topologicalClosure = ⊤ := by
  let μ := bernoulliNoiseMeasure p hp
  let S : Submodule ℂ (Lp ℂ 2 μ) := Submodule.span ℂ (Set.range (bernoulliChaosLp p hp))
  let K : Submodule ℂ (Lp ℂ 2 μ) := S.topologicalClosure
  have hK_closed : IsClosed (K : Set (Lp ℂ 2 μ)) := S.isClosed_topologicalClosure
  have h_univ_mem :
      indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℂ) ∈ K := by
    have h_eq : indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℂ) =
        indicatorConstLp 2 (by simp)
          (measure_ne_top μ (((∅ : Finset ℕ) : Set ℕ).pi fun _ ↦ Set.univ)) (1 : ℂ) := by
      rw [indicatorConstLp_inj _ _ _ _ one_ne_zero]
      simp
    rw [h_eq]
    exact S.le_topologicalClosure (indicatorConstLp_pi_mem_span_chaosLp p hp ∅ _ (by simp))
  have h_ind_all : ∀ (s : Set BernoulliSampleSpace) (hs : MeasurableSet s),
      indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ) ∈ K := fun s hs ↦
    MeasurableSpace.induction_on_inter
      (C := fun t _ ↦ ∀ ht : MeasurableSet t,
        indicatorConstLp 2 ht (measure_ne_top μ t) (1 : ℂ) ∈ K)
      generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) (by simp))
      (fun ht ↦ by rw [indicatorConstLp_empty]; exact K.zero_mem)
      (fun _ ⟨I, t, _, hEq⟩ ht ↦ by
        subst hEq
        exact S.le_topologicalClosure (indicatorConstLp_pi_mem_span_chaosLp p hp I t ht))
      (fun t ht ih ht_compl ↦ by
        have h_compl :
            indicatorConstLp 2 ht_compl (measure_ne_top μ tᶜ) (1 : ℂ) =
              indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℂ) -
                indicatorConstLp 2 ht (measure_ne_top μ t) (1 : ℂ) := by
          rw [indicatorConstLp, indicatorConstLp, indicatorConstLp, ← MemLp.toLp_sub,
            MemLp.toLp_eq_toLp_iff]
          exact Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ t <;> simp [hω]
        rw [h_compl]
        exact K.sub_mem h_univ_mem (ih ht))
      (fun _ hdisj hf_meas ih hU ↦
        indicatorConstLp_iUnion_mem_of_isClosed hK_closed hdisj hf_meas ih hU)
      s hs hs
  rw [eq_top_iff]
  rintro f -
  refine Lp.induction (p := 2) ENNReal.ofNat_ne_top (motive := fun g ↦ g ∈ K) ?_ ?_ hK_closed f
  · intro c s hs hμs
    have h_smul : (Lp.simpleFunc.indicatorConst 2 hs hμs.ne c : Lp ℂ 2 μ) =
        c • indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ) := by
      rw [Lp.simpleFunc.coe_indicatorConst, indicatorConstLp, indicatorConstLp,
        ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
      exact Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ s <;> simp [hω]
    rw [h_smul]
    exact K.smul_mem c (h_ind_all s hs)
  · exact fun _ _ _ _ _ h₁ h₂ ↦ K.add_mem h₁ h₂

/-- The canonical Walsh–Bernoulli chaos `HilbertBasis` of `Lp ℂ 2 (bernoulliNoiseMeasure p hp)`
indexed by `Finset ℕ`. -/
def bernoulliChaosBasis (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) :
    HilbertBasis (Finset ℕ) ℂ (Lp ℂ 2 (bernoulliNoiseMeasure p hp)) :=
  HilbertBasis.mk (orthonormal_bernoulliChaosLp p hp)
    (span_bernoulliChaosLp_topologicalClosure p hp).ge

theorem bernoulliChaosBasis_def (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) :
    bernoulliChaosBasis p hp =
      HilbertBasis.mk (orthonormal_bernoulliChaosLp p hp)
        (span_bernoulliChaosLp_topologicalClosure p hp).ge := by
  rfl

@[simp, grind =]
theorem bernoulliChaosBasis_apply
    (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) (σ : Finset ℕ) :
    bernoulliChaosBasis p hp σ = bernoulliChaosLp p hp σ := by
  rw [bernoulliChaosBasis_def, HilbertBasis.coe_mk]

/-- Unconditional Walsh–Bernoulli chaotic expansion `f = ∑' σ, ⟪Z_σ, f⟫ • Z_σ` in
`Lp ℂ 2 (bernoulliNoiseMeasure p hp)`. -/
theorem hasSum_bernoulliChaosBasis
    (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1)
    (f : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) :
    HasSum
      (fun σ : Finset ℕ ↦ inner ℂ (bernoulliChaosLp p hp σ) f • bernoulliChaosLp p hp σ) f := by
  simpa [bernoulliChaosBasis_apply, HilbertBasis.repr_apply_apply] using
    (bernoulliChaosBasis p hp).hasSum_repr f

/-! ### Separability and infinite-dimensionality of `Lp ℂ 2 (bernoulliNoiseMeasure p hp)` -/

/-- The Bernoulli Hilbert space `Lp ℂ 2 (bernoulliNoiseMeasure p hp)` is separable. -/
theorem separableSpace_bernoulliLp (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) :
    TopologicalSpace.SeparableSpace (Lp ℂ 2 (bernoulliNoiseMeasure p hp)) := by
  have h_range : TopologicalSpace.IsSeparable (Set.range (bernoulliChaosLp p hp)) :=
    (Set.countable_range (bernoulliChaosLp p hp)).isSeparable
  have h_span : TopologicalSpace.IsSeparable
      (Submodule.span ℂ (Set.range (bernoulliChaosLp p hp)) :
        Set (Lp ℂ 2 (bernoulliNoiseMeasure p hp))) :=
    h_range.span
  have h_clos := h_span.closure
  have h_univ :
      closure (Submodule.span ℂ (Set.range (bernoulliChaosLp p hp)) :
        Set (Lp ℂ 2 (bernoulliNoiseMeasure p hp))) = Set.univ := by
    simpa [Submodule.topologicalClosure_coe] using
      congrArg (SetLike.coe) (span_bernoulliChaosLp_topologicalClosure p hp)
  rw [h_univ] at h_clos
  exact TopologicalSpace.isSeparable_univ_iff.mp h_clos

/-- Automatic `SeparableSpace` instance for `Lp ℂ 2 (bernoulliNoiseMeasure p hp)`. -/
instance instSeparableSpaceBernoulliLp (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) :
    TopologicalSpace.SeparableSpace (Lp ℂ 2 (bernoulliNoiseMeasure p hp)) :=
  separableSpace_bernoulliLp p hp

/-- The Bernoulli Hilbert space `Lp ℂ 2 (bernoulliNoiseMeasure p hp)` is infinite-dimensional
over `ℂ`. -/
theorem not_finiteDimensional_bernoulliLp (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) :
    ¬ FiniteDimensional ℂ (Lp ℂ 2 (bernoulliNoiseMeasure p hp)) := by
  intro hfin
  have h_idx_fin : Finite (Finset ℕ) :=
    (orthonormal_bernoulliChaosLp p hp).linearIndependent.finite
  exact not_finite (Finset ℕ)

end ProbabilityTheory

end
