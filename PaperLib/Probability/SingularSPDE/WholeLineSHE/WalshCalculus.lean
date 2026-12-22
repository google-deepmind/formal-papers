module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshIntegral

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Walsh Stochastic Calculus: Predictability, Density, and Multipliers

Core operational calculus for the whole-line adapted Walsh stochastic integral
`ProbabilityTheory.IsLineWalshIntegralFor`:

* Algebraic and $L^2$-limit closure of `IsLinePredictableWalshIntegrand`.
* Density of step-in-time rectangles in $L^2((a, b] \times \mathbb{R})$ and the product formula
  $J(\psi \cdot Y) =^{\mathrm{a.e.}} Y \cdot W(\psi)$ for $\mathcal{F}_a$-measurable bounded $Y$.
* Bounded multiplication operators `walshMulBddL2`, deterministic multipliers, time-interval
  restrictions, and future $\mathcal{F}_s$-measurable bounded multipliers.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

section PredictabilityClosure

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
  {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}

/-- Every predictable Walsh integrand lies in $L^2(\nu \times \mu)$. -/
theorem IsLinePredictableWalshIntegrand.memLp {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    MemLp (Function.uncurry H) 2 (posHalfLineSpaceTimeMeasure.prod μ) :=
  hH.choose

/-- Any integrand a.e. equal to a predictable Walsh integrand is predictable. -/
theorem IsLinePredictableWalshIntegrand.congr_ae {H₁ H₂ : ℝ × ℝ → Ω → ℝ}
    (h₁ : IsLinePredictableWalshIntegrand μ ℱ T H₁)
    (heq : Function.uncurry H₁ =ᵐ[posHalfLineSpaceTimeMeasure.prod μ] Function.uncurry H₂) :
    IsLinePredictableWalshIntegrand μ ℱ T H₂ := by
  rcases h₁ with ⟨h₁_lp, h₁_mem⟩
  have h₂_lp : MemLp (Function.uncurry H₂) 2 (posHalfLineSpaceTimeMeasure.prod μ) :=
    h₁_lp.ae_eq heq
  refine ⟨h₂_lp, ?_⟩
  have hto : h₂_lp.toLp (Function.uncurry H₂) = h₁_lp.toLp (Function.uncurry H₁) := by
    refine Lp.ext ?_
    filter_upwards [h₂_lp.coeFn_toLp, h₁_lp.coeFn_toLp, heq] with p h2 h1 he
    rw [h2, h1, he]
  rw [hto]; exact h₁_mem

/-- Addition of predictable Walsh integrands is predictable. -/
theorem IsLinePredictableWalshIntegrand.add {H₁ H₂ : ℝ × ℝ → Ω → ℝ}
    (h₁ : IsLinePredictableWalshIntegrand μ ℱ T H₁)
    (h₂ : IsLinePredictableWalshIntegrand μ ℱ T H₂) :
    IsLinePredictableWalshIntegrand μ ℱ T (H₁ + H₂) := by
  rcases h₁ with ⟨h₁_lp, h₁_mem⟩
  rcases h₂ with ⟨h₂_lp, h₂_mem⟩
  have hfn : Function.uncurry (H₁ + H₂) = Function.uncurry H₁ + Function.uncurry H₂ := by
    ext ⟨z, om⟩; rfl
  have h_lp : MemLp (Function.uncurry (H₁ + H₂)) 2 (posHalfLineSpaceTimeMeasure.prod μ) := by
    rw [hfn]; exact h₁_lp.add h₂_lp
  refine ⟨h_lp, ?_⟩
  have hto : h_lp.toLp (Function.uncurry (H₁ + H₂)) =
      h₁_lp.toLp (Function.uncurry H₁) + h₂_lp.toLp (Function.uncurry H₂) := by
    refine Lp.ext ?_
    filter_upwards [h_lp.coeFn_toLp, Lp.coeFn_add (h₁_lp.toLp _) (h₂_lp.toLp _),
      h₁_lp.coeFn_toLp, h₂_lp.coeFn_toLp] with p h0 ha h1' h2'
    rw [h0, ha, Pi.add_apply, h1', h2', hfn]; rfl
  rw [hto]; exact (lineWalshPredictableSubspace μ ℱ T).add_mem h₁_mem h₂_mem

/-- Negation of a predictable Walsh integrand is predictable. -/
theorem IsLinePredictableWalshIntegrand.neg {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    IsLinePredictableWalshIntegrand μ ℱ T (-H) := by
  rcases hH with ⟨h_lp, h_mem⟩
  have hfn : Function.uncurry (-H) = -Function.uncurry H := by ext ⟨z, om⟩; rfl
  have hn_lp : MemLp (Function.uncurry (-H)) 2 (posHalfLineSpaceTimeMeasure.prod μ) := by
    rw [hfn]; exact h_lp.neg
  refine ⟨hn_lp, ?_⟩
  have hto : hn_lp.toLp (Function.uncurry (-H)) = -h_lp.toLp (Function.uncurry H) := by
    refine Lp.ext ?_
    filter_upwards [hn_lp.coeFn_toLp, Lp.coeFn_neg (h_lp.toLp _), h_lp.coeFn_toLp]
      with p h0 hn h1'
    rw [h0, hn, Pi.neg_apply, h1', hfn]; rfl
  rw [hto]; exact (lineWalshPredictableSubspace μ ℱ T).neg_mem h_mem

/-- Subtraction of predictable Walsh integrands is predictable. -/
theorem IsLinePredictableWalshIntegrand.sub {H₁ H₂ : ℝ × ℝ → Ω → ℝ}
    (h₁ : IsLinePredictableWalshIntegrand μ ℱ T H₁)
    (h₂ : IsLinePredictableWalshIntegrand μ ℱ T H₂) :
    IsLinePredictableWalshIntegrand μ ℱ T (H₁ - H₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- Scalar multiple of a predictable Walsh integrand is predictable. -/
theorem IsLinePredictableWalshIntegrand.smul (c : ℝ) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    IsLinePredictableWalshIntegrand μ ℱ T (c • H) := by
  rcases hH with ⟨h_lp, h_mem⟩
  have hfn : Function.uncurry (c • H) = c • Function.uncurry H := by ext ⟨z, om⟩; rfl
  have hc_lp : MemLp (Function.uncurry (c • H)) 2 (posHalfLineSpaceTimeMeasure.prod μ) := by
    rw [hfn]; exact h_lp.const_smul c
  refine ⟨hc_lp, ?_⟩
  have hto : hc_lp.toLp (Function.uncurry (c • H)) = c • h_lp.toLp (Function.uncurry H) := by
    refine Lp.ext ?_
    filter_upwards [hc_lp.coeFn_toLp, Lp.coeFn_smul c (h_lp.toLp _), h_lp.coeFn_toLp]
      with p h0 hs h1'
    rw [h0, hs, Pi.smul_apply, h1', hfn]; rfl
  rw [hto]; exact (lineWalshPredictableSubspace μ ℱ T).smul_mem c h_mem

/-- Finite sum of predictable Walsh integrands is predictable. -/
theorem IsLinePredictableWalshIntegrand.finset_sum {ι : Type*} (s : Finset ι)
    {H : ι → ℝ × ℝ → Ω → ℝ} (hH : ∀ i ∈ s, IsLinePredictableWalshIntegrand μ ℱ T (H i)) :
    IsLinePredictableWalshIntegrand μ ℱ T (∑ i ∈ s, H i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLinePredictableWalshIntegrand_zero μ ℱ T
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hH a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))

/-- Deterministic $L^2$ kernels supported on $(0, T] \times \mathbb{R}$ are predictable. -/
theorem isLinePredictableWalshIntegrand_of_det [IsProbabilityMeasure μ]
    {ψ : ℝ × ℝ → ℝ} (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z _ ↦ ψ z) := by
  have h_lp : MemLp (Function.uncurry fun (z : ℝ × ℝ) (_ : Ω) ↦ ψ z) 2
      (posHalfLineSpaceTimeMeasure.prod μ) := hψ.comp_fst μ
  refine ⟨h_lp, ?_⟩
  rw [lineWalshPredictableSubspace_def]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span
    (Or.inl ⟨ψ, hψ, h_lp, hsupp, rfl⟩))

/-- Elementary predictable rectangles $\mathbf{1}_{(a, b]}(s) \varphi(y) Y(\omega)$ are
predictable. -/
theorem isLinePredictableWalshIntegrand_of_rect [IsProbabilityMeasure μ]
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    {φ : ℝ → ℝ} (hφ : MemLp φ 2 (volume : Measure ℝ))
    {Y : Ω → ℝ} (hYm : Measurable[ℱ a] Y) (hYinf : MemLp Y ⊤ μ) :
    IsLinePredictableWalshIntegrand μ ℱ T
      (fun z om ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y om else 0) := by
  have h_lp : MemLp (Function.uncurry
      fun (z : ℝ × ℝ) (om : Ω) ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y om else 0) 2
      (posHalfLineSpaceTimeMeasure.prod μ) := memLp_two_rect_prod hφ hYinf
  refine ⟨h_lp, ?_⟩
  rw [lineWalshPredictableSubspace_def]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span
    (Or.inr ⟨a, b, φ, Y, h_lp, ha, hab, hbT, hφ, hYm, hYinf, rfl⟩))

/-- $L^2(\nu \times \mu)$ limit of predictable Walsh integrands is predictable. -/
theorem isLinePredictableWalshIntegrand_of_tendsto_L2
    {Hseq : ℕ → ℝ × ℝ → Ω → ℝ} {H : ℝ × ℝ → Ω → ℝ}
    (hseq : ∀ n, IsLinePredictableWalshIntegrand μ ℱ T (Hseq n))
    (hH : MemLp (Function.uncurry H) 2 (posHalfLineSpaceTimeMeasure.prod μ))
    (htend : Tendsto (fun n ↦ ∫ p, (Hseq n p.1 p.2 - H p.1 p.2) ^ 2
        ∂(posHalfLineSpaceTimeMeasure.prod μ)) atTop (𝓝 0)) :
    IsLinePredictableWalshIntegrand μ ℱ T H := by
  refine ⟨hH, ?_⟩
  have hclosed := isClosed_lineWalshPredictableSubspace μ ℱ T
  have ht : Tendsto (fun n ↦ (hseq n).memLp.toLp (Function.uncurry (Hseq n)))
      atTop (𝓝 (hH.toLp (Function.uncurry H))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist_sq : dist ((hseq n).memLp.toLp (Function.uncurry (Hseq n)))
        (hH.toLp (Function.uncurry H)) ^ 2 =
        ∫ p, (Hseq n p.1 p.2 - H p.1 p.2) ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
      rw [dist_eq_norm, lp_norm_sq_eq_integral_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hseq n).memLp.toLp _) (hH.toLp _),
        (hseq n).memLp.coeFn_toLp, hH.coeFn_toLp] with p hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2]; rfl
    have hlt : ∫ p, (Hseq n p.1 p.2 - H p.1 p.2) ^ 2
        ∂(posHalfLineSpaceTimeMeasure.prod μ) < ε ^ 2 := by
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
      exact h1
    nlinarith [dist_nonneg (x := (hseq n).memLp.toLp (Function.uncurry (Hseq n)))
      (y := hH.toLp (Function.uncurry H)), hdist_sq, hlt, hε]
  exact hclosed.mem_of_tendsto ht (.of_forall fun n ↦ (hseq n).choose_spec)

/-- Finite-sum linearity of any adapted Walsh integral operator. -/
theorem IsLineWalshIntegralFor.map_finset_sum {ι : Type*}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) (s : Finset ι) {H : ι → ℝ × ℝ → Ω → ℝ}
    (hH : ∀ i ∈ s, IsLinePredictableWalshIntegrand μ ℱ T (H i)) :
    J (∑ i ∈ s, H i) =ᵐ[μ] fun om ↦ ∑ i ∈ s, J (H i) om := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : J 0 =ᵐ[μ] 0 := by
      have hsm := hJ.map_smul (0 : ℝ) 0 (isLinePredictableWalshIntegrand_zero μ ℱ T)
      filter_upwards [hsm] with om hom
      simpa using hom
    filter_upwards [h0] with om hom
    simpa using hom
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hsum_pred := IsLinePredictableWalshIntegrand.finset_sum s
      fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)
    have hadd := hJ.map_add (H a) (∑ i ∈ s, H i) (hH a (Finset.mem_insert_self a s)) hsum_pred
    have ih' := ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)
    filter_upwards [hadd, ih'] with om h1 h2
    rw [Finset.sum_insert ha, ← h2]; exact h1

/-- $L^2(\mu)$-continuity of the Walsh integral along $L^2(\nu \times \mu)$-convergent sequences. -/
theorem IsLineWalshIntegralFor.tendsto_L2 (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Hseq : ℕ → ℝ × ℝ → Ω → ℝ} {H : ℝ × ℝ → Ω → ℝ}
    (hseq : ∀ n, IsLinePredictableWalshIntegrand μ ℱ T (Hseq n))
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H)
    (htend : Tendsto (fun n ↦ ∫ p, (Hseq n p.1 p.2 - H p.1 p.2) ^ 2
        ∂(posHalfLineSpaceTimeMeasure.prod μ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ om, (J (Hseq n) om - J H om) ^ 2 ∂μ) atTop (𝓝 0) := by
  refine htend.congr fun n ↦ ?_
  have hsub := hJ.map_sub (hseq n) hH
  have hisom : ∫ om, (J (Hseq n - H) om) ^ 2 ∂μ =
      ∫ p, (Hseq n p.1 p.2 - H p.1 p.2) ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) :=
    (hJ.isometry (Hseq n - H) ((hseq n).sub hH)).2.2
  rw [← hisom]
  refine integral_congr_ae ?_
  filter_upwards [hsub] with om hom
  have h1 : J (Hseq n - H) om = J (Hseq n) om - J H om := hom
  rw [h1]

end PredictabilityClosure

section StepRectangleDensity

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
  {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}

/-- `posHalfLineSpaceTimeMeasure` is Lebesgue measure on $\mathbb{R}^2$ restricted to
$(0, \infty) \times \mathbb{R}$. -/
lemma posHalfLineSpaceTimeMeasure_eq_restrict :
    posHalfLineSpaceTimeMeasure =
      (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  rw [posHalfLineSpaceTimeMeasure_def, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
    Measure.restrict_univ]

/-- For a function vanishing on $\{z_1 \le 0\}$, membership in $L^2$ of
`posHalfLineSpaceTimeMeasure` implies membership in $L^2$ of Lebesgue measure on $\mathbb{R}^2$. -/
lemma memLp_volume_of_memLp_posHalfLine {ψ : ℝ × ℝ → ℝ}
    (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (h0 : ∀ z : ℝ × ℝ, z.1 ≤ 0 → ψ z = 0) :
    MemLp ψ 2 (volume : Measure (ℝ × ℝ)) := by
  let S : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
  have hS : MeasurableSet S := measurableSet_Ioi.prod MeasurableSet.univ
  have hind : S.indicator ψ = ψ := by
    ext z
    by_cases hz : 0 < z.1
    · have hm : z ∈ S := ⟨hz, mem_univ _⟩
      simp [hm]
    · have hm : z ∉ S := fun h ↦ hz h.1
      simp [hm, h0 z (not_lt.mp hz)]
  rw [posHalfLineSpaceTimeMeasure_eq_restrict] at hψ
  have hm : AEStronglyMeasurable ψ (volume : Measure (ℝ × ℝ)) := by
    rw [← hind, aestronglyMeasurable_indicator_iff hS]
    exact hψ.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  have hsq_ind : S.indicator (fun z ↦ ψ z ^ 2) = fun z ↦ ψ z ^ 2 := by
    ext z
    by_cases hz : 0 < z.1
    · have hm' : z ∈ S := ⟨hz, mem_univ _⟩
      simp [hm']
    · have hm' : z ∉ S := fun h ↦ hz h.1
      simp [hm', h0 z (not_lt.mp hz)]
  rw [← hsq_ind, integrable_indicator_iff hS]
  exact hψ.integrable_sq

/-- Uniform dyadic/equal partition of $(a, b]$: every $s \in (a, b]$ falls into a unique subinterval
$(a + k(b-a)/N, a + (k+1)(b-a)/N]$. -/
private lemma existsUnique_mem_Ioc_partition {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {s : ℝ} (hs : a < s ∧ s ≤ b) :
    ∃! k : Fin N, a + (k.val : ℝ) * (b - a) / N < s ∧
      s ≤ a + ((k.val + 1 : ℕ) : ℝ) * (b - a) / N := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let h : ℝ := (b - a) / N
  have hh : 0 < h := div_pos hba hNpos
  -- Choose k = ⌈(s - a) / h⌉₊ - 1
  let q : ℝ := (s - a) / h
  have hq_pos : 0 < q := div_pos (sub_pos.mpr hs.1) hh
  have hq_le : q ≤ N := by
    dsimp only [q, h]
    rw [div_div_eq_mul_div, div_le_iff₀ hba]
    nlinarith [hs.2]
  let m : ℕ := ⌈q⌉₊
  have hm_pos : 0 < m := Nat.ceil_pos.mpr hq_pos
  have hm_le : m ≤ N := Nat.ceil_le.mpr hq_le
  have hk_lt : m - 1 < N := by omega
  let k₀ : Fin N := ⟨m - 1, hk_lt⟩
  have hk_add : (k₀.val + 1 : ℕ) = m := by change (m - 1) + 1 = m; omega
  have hlt_k₀ : a + (k₀.val : ℝ) * (b - a) / N < s := by
    have h1 : (k₀.val : ℝ) < q := by
      have : ¬ q ≤ (k₀.val : ℝ) := by
        intro hle
        have hceil : m ≤ m - 1 := Nat.ceil_le.mpr hle
        omega
      exact not_le.mp this
    have h2 : (k₀.val : ℝ) * h < s - a := (lt_div_iff₀ hh).mp h1
    have h3 : (k₀.val : ℝ) * h = (k₀.val : ℝ) * (b - a) / N := by dsimp only [h]; ring
    linarith
  have hle_k₀ : s ≤ a + ((k₀.val + 1 : ℕ) : ℝ) * (b - a) / N := by
    have h1 : q ≤ (m : ℝ) := Nat.le_ceil q
    have h2 : s - a ≤ (m : ℝ) * h := (div_le_iff₀ hh).mp h1
    have h3 : (m : ℝ) * h = ((k₀.val + 1 : ℕ) : ℝ) * (b - a) / N := by
      rw [hk_add]; dsimp only [h]; ring
    linarith
  refine ⟨k₀, ⟨hlt_k₀, hle_k₀⟩, fun k ⟨hk1, hk2⟩ ↦ ?_⟩
  ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle_nat : (k.val + 1 : ℕ) ≤ k₀.val := hlt
    have hle_real : ((k.val + 1 : ℕ) : ℝ) ≤ (k₀.val : ℝ) := Nat.cast_le.mpr hle_nat
    have hstep : ((k.val + 1 : ℕ) : ℝ) * (b - a) / N ≤ (k₀.val : ℝ) * (b - a) / N :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle_real hba.le) hNpos.le
    linarith
  · have hle_nat : (k₀.val + 1 : ℕ) ≤ k.val := hgt
    have hle_real : ((k₀.val + 1 : ℕ) : ℝ) ≤ (k.val : ℝ) := Nat.cast_le.mpr hle_nat
    have hstep : ((k₀.val + 1 : ℕ) : ℝ) * (b - a) / N ≤ (k.val : ℝ) * (b - a) / N :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle_real hba.le) hNpos.le
    linarith

/-- Any $L^2(\nu)$ function supported on $(a, b] \times \mathbb{R}$ ($0 \le a \le b$) can be
approximated arbitrarily closely in $L^2(\nu)$ by finite sums of disjoint time-step rectangles
$\mathbf{1}_{(t_k, t_{k+1}]}(s) \varphi_k(y)$ with $a \le t_k \le t_{k+1} \le b$. -/
theorem exists_step_rect_approx_L2 {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {ψ : ℝ × ℝ → ℝ} (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc a b → ψ z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c d : Fin N → ℝ) (φ : Fin N → ℝ → ℝ),
      (∀ k, a ≤ c k ∧ c k ≤ d k ∧ d k ≤ b) ∧
      (∀ k, MemLp (φ k) 2 (volume : Measure ℝ)) ∧
      ∫ z, (ψ z - ∑ k : Fin N, if c k < z.1 ∧ z.1 ≤ d k then φ k z.2 else 0) ^ 2
        ∂posHalfLineSpaceTimeMeasure ≤ ε ^ 2 := by
  by_cases heq_ab : a = b
  · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, ?_⟩
    have hψ0 : ψ = 0 := by
      ext z; exact hsupp z (by simp [heq_ab])
    simp [hψ0, sq_nonneg]
  have hlt_ab : a < b := lt_of_le_of_ne hab heq_ab
  have hψ0 : ∀ z : ℝ × ℝ, z.1 ≤ 0 → ψ z = 0 := fun z hz ↦ hsupp z fun h ↦ by linarith [h.1]
  have hψ_vol : MemLp ψ 2 (volume : Measure (ℝ × ℝ)) := memLp_volume_of_memLp_posHalfLine hψ hψ0
  have hε2_pos : 0 < ε / 2 := by linarith
  obtain ⟨g, hg_supp, hg_dist, hg_cont, hg_mem⟩ :=
    hψ_vol.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top
      (ENNReal.ofReal_pos.mpr hε2_pos).ne'
  -- Bound the support of g in the y-coordinate
  obtain ⟨R₀, hR₀⟩ := hg_supp.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hg_zero_y : ∀ z : ℝ × ℝ, R < |z.2| → g z = 0 := by
    intro z hz
    by_contra hne
    have hmem : z ∈ tsupport g := subset_tsupport g hne
    have hball : dist z (0 : ℝ × ℝ) ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hmem)
    have hy : |z.2| ≤ dist z (0 : ℝ × ℝ) := by
      rw [Prod.dist_eq]
      calc |z.2| = dist z.2 (0 : ℝ × ℝ).2 := by simp
        _ ≤ max (dist z.1 (0 : ℝ × ℝ).1) (dist z.2 (0 : ℝ × ℝ).2) := le_max_right _ _
    linarith [le_max_left R₀ 1]
  -- Uniform continuity of g
  let vol_box : ℝ := (b - a) * (2 * R)
  have hvol_pos : 0 < vol_box := mul_pos (sub_pos.mpr hlt_ab) (by positivity)
  let η : ℝ := ε / (2 * Real.sqrt vol_box)
  have hη_pos : 0 < η := div_pos hε (mul_pos two_pos (Real.sqrt_pos.mpr hvol_pos))
  have hg_uc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hg_uc η hη_pos
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((b - a) / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0, Nat.cast_zero] at hN_gt
    linarith [div_pos (sub_pos.mpr hlt_ab) hδ_pos]
  have hN_cast : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hstep_lt : (b - a) / N < δ := by
    rw [div_lt_iff₀ hN_cast]
    have h1 := (div_lt_iff₀ hδ_pos).mp hN_gt
    linarith
  let c : Fin N → ℝ := fun k ↦ a + (k.val : ℝ) * (b - a) / N
  let d : Fin N → ℝ := fun k ↦ a + ((k.val + 1 : ℕ) : ℝ) * (b - a) / N
  let φ : Fin N → ℝ → ℝ := fun k y ↦ g (c k, y)
  have hcd : ∀ k : Fin N, a ≤ c k ∧ c k ≤ d k ∧ d k ≤ b := fun k ↦ by
    refine ⟨?_, ?_, ?_⟩
    · have : 0 ≤ (k.val : ℝ) * (b - a) / N := by positivity
      dsimp only [c]; linarith
    · have h1 : (k.val : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k.val
      have h2 : (k.val : ℝ) * (b - a) / N ≤ ((k.val + 1 : ℕ) : ℝ) * (b - a) / N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hab)) hN_cast.le
      dsimp only [c, d]; linarith
    · have h1 : ((k.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast k.isLt
      have h2 : ((k.val + 1 : ℕ) : ℝ) * (b - a) / N ≤ (N : ℝ) * (b - a) / N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hab)) hN_cast.le
      rw [mul_div_cancel_left₀ _ hN_cast.ne'] at h2
      dsimp only [d]; linarith
  have hφ_mem : ∀ k : Fin N, MemLp (φ k) 2 (volume : Measure ℝ) := fun k ↦ by
    have hcont_k : Continuous (φ k) := hg_cont.comp (continuous_const.prodMk continuous_id)
    have hsupp_k : HasCompactSupport (φ k) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
      intro y hy
      by_contra hnot
      have hgt : R < |y| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact hy (hg_zero_y (c k, y) hgt)
    exact hcont_k.memLp_of_hasCompactSupport hsupp_k
  let gStep : ℝ × ℝ → ℝ := fun z ↦ ∑ k : Fin N, if c k < z.1 ∧ z.1 ≤ d k then φ k z.2 else 0
  let gTrunc : ℝ × ℝ → ℝ := fun z ↦ if a < z.1 ∧ z.1 ≤ b then g z else 0
  have hgStep_lp : MemLp gStep 2 posHalfLineSpaceTimeMeasure :=
    memLp_finsetSum _ fun k _ ↦ memLp_two_rect_spaceTime (hφ_mem k)
  have hgTrunc_lp : MemLp gTrunc 2 posHalfLineSpaceTimeMeasure := by
    have h1 : MemLp g 2 posHalfLineSpaceTimeMeasure := by
      rw [posHalfLineSpaceTimeMeasure_eq_restrict]; exact hg_mem.restrict _
    have hm : MeasurableSet {z : ℝ × ℝ | a < z.1 ∧ z.1 ≤ b} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const)
    refine (h1.indicator hm.nullMeasurableSet).ae_eq (.of_forall fun z ↦ ?_)
    by_cases hz : a < z.1 ∧ z.1 ≤ b
    · have hmem : z ∈ {z : ℝ × ℝ | a < z.1 ∧ z.1 ≤ b} := hz
      simp [gTrunc, hmem, hz]
    · have hmem : z ∉ {z : ℝ × ℝ | a < z.1 ∧ z.1 ≤ b} := hz
      simp [gTrunc, hmem, hz]
  -- Bound 1: ‖ψ - gTrunc‖₂ ≤ ε / 2
  have h1_sq : ∫ z, (ψ z - gTrunc z) ^ 2 ∂posHalfLineSpaceTimeMeasure ≤ (ε / 2) ^ 2 := by
    have hvol_le : ∫ z, (ψ z - g z) ^ 2 ∂(volume : Measure (ℝ × ℝ)) ≤ (ε / 2) ^ 2 := by
      have hsub_lp := hψ_vol.sub hg_mem
      have hnorm_eq : (eLpNorm (ψ - g) 2 (volume : Measure (ℝ × ℝ))).toReal ^ 2 =
          ∫ z, (ψ z - g z) ^ 2 ∂(volume : Measure (ℝ × ℝ)) := by
        rw [← Lp.norm_toLp (ψ - g) hsub_lp, lp_norm_sq_eq_integral_sq]
        refine integral_congr_ae ?_
        filter_upwards [hsub_lp.coeFn_toLp] with z hz
        rw [hz]; rfl
      rw [← hnorm_eq]
      have htr : (eLpNorm (ψ - g) 2 (volume : Measure (ℝ × ℝ))).toReal ≤ ε / 2 := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_dist
        rwa [ENNReal.toReal_ofReal hε2_pos.le] at this
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg htr 2
    have hpt : ∀ z : ℝ × ℝ, (ψ z - gTrunc z) ^ 2 ≤ (ψ z - g z) ^ 2 := fun z ↦ by
      by_cases hz : a < z.1 ∧ z.1 ≤ b
      · simp [gTrunc, hz]
      · have hψz : ψ z = 0 := hsupp z hz
        simp [gTrunc, hz, hψz, sq_nonneg]
    have hg_nu : MemLp g 2 posHalfLineSpaceTimeMeasure := by
      rw [posHalfLineSpaceTimeMeasure_eq_restrict]; exact hg_mem.restrict _
    have hrestr : ∫ z, (ψ z - gTrunc z) ^ 2 ∂posHalfLineSpaceTimeMeasure ≤
        ∫ z, (ψ z - g z) ^ 2 ∂posHalfLineSpaceTimeMeasure :=
      integral_mono (hψ.sub hgTrunc_lp).integrable_sq (hψ.sub hg_nu).integrable_sq hpt
    have hle_vol : ∫ z, (ψ z - g z) ^ 2 ∂posHalfLineSpaceTimeMeasure ≤
        ∫ z, (ψ z - g z) ^ 2 ∂(volume : Measure (ℝ × ℝ)) := by
      rw [posHalfLineSpaceTimeMeasure_eq_restrict]
      exact setIntegral_le_integral (hψ_vol.sub hg_mem).integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)
    exact hrestr.trans (hle_vol.trans hvol_le)
  -- Bound 2: ‖gTrunc - gStep‖₂ ≤ ε / 2
  have h2_sq : ∫ z, (gTrunc z - gStep z) ^ 2 ∂posHalfLineSpaceTimeMeasure ≤ (ε / 2) ^ 2 := by
    let B : Set (ℝ × ℝ) := Ioc a b ×ˢ Icc (-R) R
    have hB_m : MeasurableSet B := measurableSet_Ioc.prod measurableSet_Icc
    have hpt : ∀ z : ℝ × ℝ, (gTrunc z - gStep z) ^ 2 ≤ B.indicator (fun _ ↦ η ^ 2) z := fun z ↦ by
      by_cases hz : a < z.1 ∧ z.1 ≤ b
      · obtain ⟨k₀, hk₀, huniq⟩ := existsUnique_mem_Ioc_partition hlt_ab hN_pos hz
        have hgStep_eq : gStep z = g (c k₀, z.2) := by
          dsimp only [gStep]
          rw [Finset.sum_eq_single k₀]
          · dsimp only [c, d, φ]; exact ite_eq_left hk₀
          · intro k _ hne
            have hnot : ¬ (c k < z.1 ∧ z.1 ≤ d k) := fun h ↦ hne (huniq k h)
            simp [hnot]
          · intro habs; exact absurd (Finset.mem_univ k₀) habs
        by_cases hy : |z.2| ≤ R
        · have hzB : z ∈ B := ⟨hz, abs_le.mp hy⟩
          rw [indicator_of_mem hzB]
          have hdist : dist z (c k₀, z.2) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
              abs_of_pos (sub_pos.mpr hk₀.1)]
            have hd_sub : d k₀ - c k₀ = (b - a) / N := by
              dsimp only [c, d]; push_cast; ring
            linarith [hk₀.2]
          have hdiff : |g z - g (c k₀, z.2)| < η := by
            simpa [Real.dist_eq] using hδ hdist
          dsimp only [gTrunc]
          rw [ite_eq_left hz, hgStep_eq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hdiff.le 2
        · have hgt : R < |z.2| := not_le.mp hy
          dsimp only [gTrunc]
          rw [ite_eq_left hz, hgStep_eq, hg_zero_y z hgt, hg_zero_y (c k₀, z.2) hgt, sub_self,
            zero_pow two_ne_zero]
          exact indicator_nonneg (fun _ _ ↦ sq_nonneg _) z
      · have hgStep0 : gStep z = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hnot : ¬ (c k < z.1 ∧ z.1 ≤ d k) := fun hk ↦
            hz ⟨lt_of_le_of_lt (hcd k).1 hk.1, hk.2.trans (hcd k).2.2⟩
          simp [hnot]
        dsimp only [gTrunc]
        rw [ite_eq_right hz, hgStep0, sub_self, zero_pow two_ne_zero]
        exact indicator_nonneg (fun _ _ ↦ sq_nonneg _) z
    have hB_vol : posHalfLineSpaceTimeMeasure B = ENNReal.ofReal vol_box := by
      rw [posHalfLineSpaceTimeMeasure_def, Measure.prod_prod,
        Measure.restrict_apply measurableSet_Ioc,
        inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha)),
        Real.volume_Ioc, Real.volume_Icc, ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]
      congr 1; dsimp only [vol_box]; ring
    have hint_B : Integrable (B.indicator fun _ : ℝ × ℝ ↦ η ^ 2) posHalfLineSpaceTimeMeasure :=
      (integrable_indicator_iff hB_m).mpr
        (integrableOn_const (by rw [hB_vol]; exact ENNReal.ofReal_ne_top))
    have hmono := integral_mono (hgTrunc_lp.sub hgStep_lp).integrable_sq hint_B hpt
    rw [integral_indicator hB_m, setIntegral_const, Measure.real_def, hB_vol,
      ENNReal.toReal_ofReal hvol_pos.le, smul_eq_mul] at hmono
    have hη_sq : vol_box * η ^ 2 = (ε / 2) ^ 2 := by
      dsimp only [η]
      rw [div_pow, mul_pow, Real.sq_sqrt hvol_pos.le]
      field_simp
    simp only [Pi.sub_apply] at hmono
    linarith
  -- Combine by Lp triangle inequality
  refine ⟨N, c, d, φ, hcd, hφ_mem, ?_⟩
  let u₁ := hψ.toLp ψ
  let u₂ := hgTrunc_lp.toLp gTrunc
  let u₃ := hgStep_lp.toLp gStep
  have hn12 : ‖u₁ - u₂‖ ≤ ε / 2 := by
    have hsq : ‖u₁ - u₂‖ ^ 2 = ∫ z, (ψ z - gTrunc z) ^ 2 ∂posHalfLineSpaceTimeMeasure := by
      rw [lp_norm_sq_eq_integral_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub u₁ u₂, hψ.coeFn_toLp, hgTrunc_lp.coeFn_toLp] with z hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2]
    nlinarith [norm_nonneg (u₁ - u₂), hsq, h1_sq]
  have hn23 : ‖u₂ - u₃‖ ≤ ε / 2 := by
    have hsq : ‖u₂ - u₃‖ ^ 2 = ∫ z, (gTrunc z - gStep z) ^ 2 ∂posHalfLineSpaceTimeMeasure := by
      rw [lp_norm_sq_eq_integral_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub u₂ u₃, hgTrunc_lp.coeFn_toLp, hgStep_lp.coeFn_toLp]
        with z hs h2 h3
      rw [hs, Pi.sub_apply, h2, h3]
    nlinarith [norm_nonneg (u₂ - u₃), hsq, h2_sq]
  have hn13 : ‖u₁ - u₃‖ ≤ ε := by
    have htri : ‖u₁ - u₃‖ ≤ ‖u₁ - u₂‖ + ‖u₂ - u₃‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (u₁ - u₂) (u₂ - u₃)
    linarith
  have hsq13 : ‖u₁ - u₃‖ ^ 2 = ∫ z, (ψ z - gStep z) ^ 2 ∂posHalfLineSpaceTimeMeasure := by
    rw [lp_norm_sq_eq_integral_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u₁ u₃, hψ.coeFn_toLp, hgStep_lp.coeFn_toLp] with z hs h1 h3
    rw [hs, Pi.sub_apply, h1, h3]
  rw [← hsq13]
  exact pow_le_pow_left₀ (norm_nonneg _) hn13 2

/-- For $0 \le a \le b \le T$, any $L^2(\nu)$ kernel $\psi$ supported on $(a, b] \times \mathbb{R}$
multiplied by any bounded $\mathcal{F}_a$-measurable random variable $Y$ is a predictable Walsh
integrand. -/
theorem isLinePredictableWalshIntegrand_of_L2_mul_bounded [IsProbabilityMeasure μ]
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    {ψ : ℝ × ℝ → ℝ} (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc a b → ψ z = 0)
    {Y : Ω → ℝ} (hYm : Measurable[ℱ a] Y) (hYinf : MemLp Y ⊤ μ) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z om ↦ ψ z * Y om) := by
  have hY2 : MemLp Y 2 μ := hYinf.mono_exponent le_top
  have hHY_lp : MemLp (Function.uncurry fun z om ↦ ψ z * Y om) 2
      (posHalfLineSpaceTimeMeasure.prod μ) := memLp_two_prod_mul hψ hY2
  have hseq_ex : ∀ n : ℕ, ∃ Hn : ℝ × ℝ → Ω → ℝ,
      IsLinePredictableWalshIntegrand μ ℱ T Hn ∧
      ∫ p, (Hn p.1 p.2 - ψ p.1 * Y p.2) ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) ≤
        ((∫ om, Y om ^ 2 ∂μ) + 1) / ((n : ℝ) + 1) ^ 2 := fun n ↦ by
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨N, c, d, φ, hcd, hφ, happrox⟩ := exists_step_rect_approx_L2 ha hab hψ hsupp hε
    let Hn : ℝ × ℝ → Ω → ℝ := fun z om ↦
      ∑ k : Fin N, if c k < z.1 ∧ z.1 ≤ d k then φ k z.2 * Y om else 0
    have hHn_pred : IsLinePredictableWalshIntegrand μ ℱ T Hn := by
      have hsum_eq : Hn = ∑ k : Fin N,
          (fun z om ↦ if c k < z.1 ∧ z.1 ≤ d k then φ k z.2 * Y om else 0) := by
        ext z om; simp [Hn]
      rw [hsum_eq]
      exact IsLinePredictableWalshIntegrand.finset_sum Finset.univ fun k _ ↦
        isLinePredictableWalshIntegrand_of_rect (ha.trans (hcd k).1) (hcd k).2.1
          ((hcd k).2.2.trans hbT) (hφ k) (hYm.mono (ℱ.mono (hcd k).1) le_rfl) hYinf
    refine ⟨Hn, hHn_pred, ?_⟩
    have hfact : (fun p : (ℝ × ℝ) × Ω ↦ (Hn p.1 p.2 - ψ p.1 * Y p.2) ^ 2) =
        fun p ↦ (ψ p.1 - ∑ k : Fin N, if c k < p.1.1 ∧ p.1.1 ≤ d k then φ k p.1.2 else 0) ^ 2 *
          Y p.2 ^ 2 := by
      ext ⟨z, om⟩
      have hpull : Hn z om =
          (∑ k : Fin N, if c k < z.1 ∧ z.1 ≤ d k then φ k z.2 else 0) * Y om := by
        dsimp only [Hn]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> ring
      rw [hpull]; ring
    rw [hfact, integral_prod_mul (f := fun z ↦
      (ψ z - ∑ k : Fin N, if c k < z.1 ∧ z.1 ≤ d k then φ k z.2 else 0) ^ 2)
      (g := fun om ↦ Y om ^ 2)]
    have hYsq_nn : 0 ≤ ∫ om, Y om ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 := mul_le_mul_of_nonneg_right happrox hYsq_nn
    have h2 : (1 / ((n : ℝ) + 1)) ^ 2 * ∫ om, Y om ^ 2 ∂μ ≤
        ((∫ om, Y om ^ 2 ∂μ) + 1) / ((n : ℝ) + 1) ^ 2 := by
      rw [one_div_pow, one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    exact h1.trans h2
  choose Hseq hHseq_pred hHseq_le using hseq_ex
  refine isLinePredictableWalshIntegrand_of_tendsto_L2 hHseq_pred hHY_lp ?_
  refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _) hHseq_le ?_
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact tendsto_const_nhds.div_atTop h1

/-- Exact product formula: for $0 \le a \le b \le T$, $\psi \in L^2(\nu)$ supported on
$(a, b] \times \mathbb{R}$, and bounded $\mathcal{F}_a$-measurable $Y$,
$J(\psi \cdot Y) =^{\mathrm{a.e.}} Y \cdot W(\psi)$. -/
theorem IsLineWalshIntegralFor.mul_bounded_ae_eq (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    {ψ : ℝ × ℝ → ℝ} (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc a b → ψ z = 0)
    {Y : Ω → ℝ} (hYm : Measurable[ℱ a] Y) (hYinf : MemLp Y ⊤ μ) :
    J (fun z om ↦ ψ z * Y om) =ᵐ[μ] fun om ↦ Y om * W ψ om := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hpred := isLinePredictableWalshIntegrand_of_L2_mul_bounded ha hab hbT hψ hsupp hYm hYinf
  -- Show E[(J(ψ*Y) - Y*W(ψ))^2] ≤ ε for every ε > 0
  have hsq_le : ∀ ε > (0 : ℝ), ∫ om, (J (fun z om ↦ ψ z * Y om) om - Y om * W ψ om) ^ 2 ∂μ ≤ ε := by
    intro ε hε
    obtain ⟨C, hC_nn, hY_le⟩ : ∃ C ≥ (0 : ℝ), ∀ᵐ om ∂μ, |Y om| ≤ C := by
      refine ⟨(eLpNormEssSup Y μ).toReal, ENNReal.toReal_nonneg, ?_⟩
      have hfin : eLpNormEssSup Y μ ≠ ∞ := by
        rw [← eLpNorm_exponent_top hYinf.aestronglyMeasurable]; exact hYinf.eLpNorm_ne_top
      filter_upwards [ae_le_eLpNormEssSup (f := Y) (μ := μ)] with om hom
      have h1 := ENNReal.toReal_mono hfin hom
      simpa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using h1
    let δ : ℝ := Real.sqrt (ε / (4 * (C ^ 2 + 1)))
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos hε (by positivity))
    obtain ⟨N, c, d, φ, hcd, hφ, happrox⟩ := exists_step_rect_approx_L2 ha hab hψ hsupp hδ_pos
    let ψ_step : ℝ × ℝ → ℝ := fun z ↦ ∑ k : Fin N, if c k < z.1 ∧ z.1 ≤ d k then φ k z.2 else 0
    let H_step : ℝ × ℝ → Ω → ℝ := fun z om ↦
      ∑ k : Fin N, if c k < z.1 ∧ z.1 ≤ d k then φ k z.2 * Y om else 0
    have hHstep_eq : H_step = ∑ k : Fin N,
        (fun z om ↦ if c k < z.1 ∧ z.1 ≤ d k then φ k z.2 * Y om else 0) := by
      ext z om; simp [H_step]
    have hHstep_pred : IsLinePredictableWalshIntegrand μ ℱ T H_step := by
      rw [hHstep_eq]
      exact IsLinePredictableWalshIntegrand.finset_sum Finset.univ fun k _ ↦
        isLinePredictableWalshIntegrand_of_rect (ha.trans (hcd k).1) (hcd k).2.1
          ((hcd k).2.2.trans hbT) (hφ k) (hYm.mono (ℱ.mono (hcd k).1) le_rfl) hYinf
    have hψstep_lp : MemLp ψ_step 2 posHalfLineSpaceTimeMeasure :=
      memLp_finsetSum _ fun k _ ↦ memLp_two_rect_spaceTime (hφ k)
    -- J(H_step) =ᵐ Y * W(ψ_step)
    have hJstep_eq : J H_step =ᵐ[μ] fun om ↦ Y om * W ψ_step om := by
      have hsum_J : J H_step =ᵐ[μ] fun om ↦ ∑ k : Fin N,
          Y om * W (fun z ↦ if c k < z.1 ∧ z.1 ≤ d k then φ k z.2 else 0) om := by
        have h1 : J H_step =ᵐ[μ] fun om ↦ ∑ k : Fin N,
            J (fun z om' ↦ if c k < z.1 ∧ z.1 ≤ d k then φ k z.2 * Y om' else 0) om := by
          rw [hHstep_eq]
          exact hJ.map_finset_sum Finset.univ fun k _ ↦
            isLinePredictableWalshIntegrand_of_rect (ha.trans (hcd k).1) (hcd k).2.1
              ((hcd k).2.2.trans hbT) (hφ k) (hYm.mono (ℱ.mono (hcd k).1) le_rfl) hYinf
        have h2 : ∀ k : Fin N,
            J (fun z om' ↦ if c k < z.1 ∧ z.1 ≤ d k then φ k z.2 * Y om' else 0) =ᵐ[μ]
            fun om ↦ Y om * W (fun z ↦ if c k < z.1 ∧ z.1 ≤ d k then φ k z.2 else 0) om :=
          fun k ↦ hJ.rect_eq (c k) (d k) (ha.trans (hcd k).1) (hcd k).2.1
            ((hcd k).2.2.trans hbT) (φ k) (hφ k) Y (hYm.mono (ℱ.mono (hcd k).1) le_rfl) hYinf
        filter_upwards [h1, ae_all_iff.mpr h2] with om hom1 hom2
        rw [hom1]; exact Finset.sum_congr rfl fun k _ ↦ hom2 k
      have hWsum : W ψ_step =ᵐ[μ] fun om ↦
          ∑ k : Fin N, W (fun z ↦ if c k < z.1 ∧ z.1 ≤ d k then φ k z.2 else 0) om := by
        have hsum_fn : ψ_step = ∑ k : Fin N,
            (fun z : ℝ × ℝ ↦ if c k < z.1 ∧ z.1 ≤ d k then φ k z.2 else 0) := by
          ext z; simp [ψ_step]
        rw [hsum_fn]
        induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
        | empty =>
          filter_upwards [hJ.whiteNoise.map_zero] with om hom
          simpa using hom
        | insert a s ha_s ih =>
          rw [Finset.sum_insert ha_s]
          have hadd := hJ.whiteNoise.map_add _ _
            (memLp_two_rect_spaceTime (a := c a) (b := d a) (hφ a))
            (memLp_finsetSum' s fun k _ ↦ memLp_two_rect_spaceTime (a := c k) (b := d k) (hφ k))
          filter_upwards [hadd, ih] with om h1 h2
          rw [Finset.sum_insert ha_s, ← h2]; exact h1
      filter_upwards [hsum_J, hWsum] with om h1 h2
      rw [h1, h2, Finset.mul_sum]
    -- Bound E[(J(ψY) - J(H_step))^2] and E[(Y W(ψ_step) - Y W(ψ))^2]
    have hdiff_J : ∫ om, (J (fun z om ↦ ψ z * Y om) om - J H_step om) ^ 2 ∂μ ≤
        C ^ 2 * δ ^ 2 := by
      have hsub := hJ.map_sub hpred hHstep_pred
      have hcongr : ∫ om, (J (fun z om ↦ ψ z * Y om) om - J H_step om) ^ 2 ∂μ =
          ∫ om, (J ((fun z om ↦ ψ z * Y om) - H_step) om) ^ 2 ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hsub] with om hom
        have h1 : J ((fun z om ↦ ψ z * Y om) - H_step) om =
            J (fun z om ↦ ψ z * Y om) om - J H_step om := hom
        rw [h1]
      rw [hcongr, (hJ.isometry _ (hpred.sub hHstep_pred)).2.2]
      have hfact : (fun p : (ℝ × ℝ) × Ω ↦ (((fun z om ↦ ψ z * Y om) - H_step) p.1 p.2) ^ 2) =
          fun p ↦ (ψ p.1 - ψ_step p.1) ^ 2 * Y p.2 ^ 2 := by
        ext ⟨z, om⟩
        have hpull : H_step z om = ψ_step z * Y om := by
          dsimp only [H_step, ψ_step]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> ring
        simp only [Pi.sub_apply, hpull]; ring
      rw [hfact, integral_prod_mul (f := fun z ↦ (ψ z - ψ_step z) ^ 2) (g := fun om ↦ Y om ^ 2)]
      have hYsq_le : ∫ om, Y om ^ 2 ∂μ ≤ C ^ 2 := by
        have h1 : (fun om ↦ Y om ^ 2) ≤ᵐ[μ] fun _ ↦ C ^ 2 := by
          filter_upwards [hY_le] with om hom
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hom 2
        calc ∫ om, Y om ^ 2 ∂μ ≤ ∫ _ : Ω, C ^ 2 ∂μ :=
              integral_mono_ae (hYinf.mono_exponent le_top).integrable_sq (integrable_const _) h1
          _ = C ^ 2 := by simp
      calc (∫ z, (ψ z - ψ_step z) ^ 2 ∂posHalfLineSpaceTimeMeasure) * (∫ om, Y om ^ 2 ∂μ)
          ≤ δ ^ 2 * C ^ 2 := mul_le_mul happrox hYsq_le (integral_nonneg fun _ ↦ sq_nonneg _)
            (sq_nonneg _)
        _ = C ^ 2 * δ ^ 2 := mul_comm _ _
    have hdiff_W : ∫ om, (Y om * W ψ_step om - Y om * W ψ om) ^ 2 ∂μ ≤ C ^ 2 * δ ^ 2 := by
      have hWsub := hJ.whiteNoise.map_sub hψ hψstep_lp
      have h1 : (fun om ↦ (Y om * W ψ_step om - Y om * W ψ om) ^ 2) ≤ᵐ[μ]
          fun om ↦ C ^ 2 * (W (ψ - ψ_step) om) ^ 2 := by
        filter_upwards [hY_le, hWsub] with om hY hom
        have hw : W (ψ - ψ_step) om = W ψ om - W ψ_step om := hom
        have hYsq : Y om ^ 2 ≤ C ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hY 2
        have hfact : (Y om * W ψ_step om - Y om * W ψ om) ^ 2 =
            Y om ^ 2 * (W (ψ - ψ_step) om) ^ 2 := by rw [hw]; ring
        rw [hfact]
        exact mul_le_mul_of_nonneg_right hYsq (sq_nonneg _)
      have hint_l : Integrable (fun om ↦ (Y om * W ψ_step om - Y om * W ψ om) ^ 2) μ :=
        ((hYinf.mul (hJ.whiteNoise.memLp_two ψ_step) : MemLp _ 2 μ).sub
          (hYinf.mul (hJ.whiteNoise.memLp_two ψ) : MemLp _ 2 μ)).integrable_sq
      have hint_r : Integrable (fun om ↦ C ^ 2 * (W (ψ - ψ_step) om) ^ 2) μ :=
        (hJ.whiteNoise.memLp_two _).integrable_sq.const_mul _
      calc ∫ om, (Y om * W ψ_step om - Y om * W ψ om) ^ 2 ∂μ
          ≤ ∫ om, C ^ 2 * (W (ψ - ψ_step) om) ^ 2 ∂μ := integral_mono_ae hint_l hint_r h1
        _ = C ^ 2 * ∫ om, (W (ψ - ψ_step) om) ^ 2 ∂μ := integral_const_mul _ _
        _ = C ^ 2 * ∫ z, (ψ z - ψ_step z) ^ 2 ∂posHalfLineSpaceTimeMeasure := by
            congr 1
            simpa [sq, Pi.sub_apply] using
              hJ.whiteNoise.integral_mul_eq (ψ - ψ_step) (ψ - ψ_step) (hψ.sub hψstep_lp)
                (hψ.sub hψstep_lp)
        _ ≤ C ^ 2 * δ ^ 2 := mul_le_mul_of_nonneg_left happrox (sq_nonneg _)
    -- Combine via (a + b)^2 ≤ 2 a^2 + 2 b^2
    have hcomb : (fun om ↦ (J (fun z om ↦ ψ z * Y om) om - Y om * W ψ om) ^ 2) ≤ᵐ[μ]
        fun om ↦ 2 * (J (fun z om ↦ ψ z * Y om) om - J H_step om) ^ 2 +
          2 * (Y om * W ψ_step om - Y om * W ψ om) ^ 2 := by
      filter_upwards [hJstep_eq] with om hom
      rw [hom]
      nlinarith [sq_nonneg ((J (fun z om ↦ ψ z * Y om) om - Y om * W ψ_step om) -
        (Y om * W ψ_step om - Y om * W ψ om))]
    have hint_lhs : Integrable (fun om ↦ (J (fun z om ↦ ψ z * Y om) om - Y om * W ψ om) ^ 2) μ :=
      ((hJ.isometry _ hpred).1.sub
        (hYinf.mul (hJ.whiteNoise.memLp_two ψ) : MemLp _ 2 μ)).integrable_sq
    have hint_r1 : Integrable (fun om ↦ 2 * (J (fun z om ↦ ψ z * Y om) om - J H_step om) ^ 2) μ :=
      (((hJ.isometry _ hpred).1.sub (hJ.isometry _ hHstep_pred).1).integrable_sq).const_mul 2
    have hint_r2 : Integrable (fun om ↦ 2 * (Y om * W ψ_step om - Y om * W ψ om) ^ 2) μ :=
      (((hYinf.mul (hJ.whiteNoise.memLp_two ψ_step) : MemLp _ 2 μ).sub
        (hYinf.mul (hJ.whiteNoise.memLp_two ψ) : MemLp _ 2 μ)).integrable_sq).const_mul 2
    calc ∫ om, (J (fun z om ↦ ψ z * Y om) om - Y om * W ψ om) ^ 2 ∂μ
        ≤ ∫ om, (2 * (J (fun z om ↦ ψ z * Y om) om - J H_step om) ^ 2 +
            2 * (Y om * W ψ_step om - Y om * W ψ om) ^ 2) ∂μ :=
          integral_mono_ae hint_lhs (hint_r1.add hint_r2) hcomb
      _ = 2 * ∫ om, (J (fun z om ↦ ψ z * Y om) om - J H_step om) ^ 2 ∂μ +
            2 * ∫ om, (Y om * W ψ_step om - Y om * W ψ om) ^ 2 ∂μ := by
          rw [integral_add hint_r1 hint_r2, integral_const_mul, integral_const_mul]
      _ ≤ 2 * (C ^ 2 * δ ^ 2) + 2 * (C ^ 2 * δ ^ 2) := by linarith
      _ = 4 * C ^ 2 * (ε / (4 * (C ^ 2 + 1))) := by
          rw [Real.sq_sqrt (div_nonneg hε.le (by positivity))]; ring
      _ ≤ ε := by
          have hpos : 0 < 4 * (C ^ 2 + 1) := by positivity
          rw [show 4 * C ^ 2 * (ε / (4 * (C ^ 2 + 1))) = (4 * C ^ 2 * ε) / (4 * (C ^ 2 + 1))
            by ring, div_le_iff₀ hpos]
          nlinarith
  have hzero : ∫ om, (J (fun z om ↦ ψ z * Y om) om - Y om * W ψ om) ^ 2 ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
    exact le_of_forall_pos_le_add fun ε hε ↦ by simpa using hsq_le ε hε
  have hint_sq : Integrable (fun om ↦ (J (fun z om ↦ ψ z * Y om) om - Y om * W ψ om) ^ 2) μ :=
    ((hJ.isometry _ hpred).1.sub
      (hYinf.mul (hJ.whiteNoise.memLp_two ψ) : MemLp _ 2 μ)).integrable_sq
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp hzero
  filter_upwards [hae] with om hom
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hom)

end StepRectangleDensity

section Multipliers

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
  {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}

/-- Bounded linear multiplication operator on $L^2(\alpha, \rho)$ induced by an a.e.-bounded
strongly measurable weight $w$. -/
noncomputable def walshMulBddL2 {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    {w : α → ℝ} (hw : MemLp w ⊤ ρ) : Lp ℝ 2 ρ →L[ℝ] Lp ℝ 2 ρ :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦ (hw.mul (Lp.memLp u) : MemLp (w * (u : α → ℝ)) 2 ρ).toLp (w * (u : α → ℝ))
       map_add' := fun u v ↦ by
         refine Lp.ext ?_
         filter_upwards [(hw.mul (Lp.memLp (u + v)) : MemLp _ 2 ρ).coeFn_toLp,
           Lp.coeFn_add ((hw.mul (Lp.memLp u) : MemLp _ 2 ρ).toLp (w * (u : α → ℝ)))
             ((hw.mul (Lp.memLp v) : MemLp _ 2 ρ).toLp (w * (v : α → ℝ))),
           (hw.mul (Lp.memLp u) : MemLp _ 2 ρ).coeFn_toLp,
           (hw.mul (Lp.memLp v) : MemLp _ 2 ρ).coeFn_toLp,
           Lp.coeFn_add u v] with x h0 ha hu hv huv
         rw [h0, ha, Pi.add_apply, hu, hv, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, huv,
           Pi.add_apply]; ring
       map_smul' := fun c u ↦ by
         refine Lp.ext ?_
         filter_upwards [(hw.mul (Lp.memLp (c • u)) : MemLp _ 2 ρ).coeFn_toLp,
           Lp.coeFn_smul c ((hw.mul (Lp.memLp u) : MemLp _ 2 ρ).toLp (w * (u : α → ℝ))),
           (hw.mul (Lp.memLp u) : MemLp _ 2 ρ).coeFn_toLp,
           Lp.coeFn_smul c u] with x h0 hs hu hcu
         simp only [RingHom.id_apply]
         rw [h0, hs, Pi.smul_apply, hu, Pi.mul_apply, Pi.mul_apply, hcu, Pi.smul_apply,
           smul_eq_mul, smul_eq_mul]; ring } : Lp ℝ 2 ρ →ₗ[ℝ] Lp ℝ 2 ρ)
    (eLpNormEssSup w ρ).toReal fun u ↦ by
      let C : ℝ := (eLpNormEssSup w ρ).toReal
      have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg
      have hfin : eLpNormEssSup w ρ ≠ ∞ := by
        rw [← eLpNorm_exponent_top hw.aestronglyMeasurable]; exact hw.eLpNorm_ne_top
      have hw_le : ∀ᵐ x ∂ρ, |w x| ≤ C := by
        filter_upwards [ae_le_eLpNormEssSup (f := w) (μ := ρ)] with x hx
        have h1 := ENNReal.toReal_mono hfin hx
        simpa [C, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using h1
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖(hw.mul (Lp.memLp u) : MemLp (w * (u : α → ℝ)) 2 ρ).toLp (w * (u : α → ℝ))‖ ^ 2 ≤
          (C * ‖u‖) ^ 2 := by
        rw [lp_norm_sq_eq_integral_sq, mul_pow, lp_norm_sq_eq_integral_sq]
        have h1 : ∫ x, (((hw.mul (Lp.memLp u) : MemLp _ 2 ρ).toLp (w * (u : α → ℝ))) x) ^ 2 ∂ρ =
            ∫ x, (w x * u x) ^ 2 ∂ρ := by
          refine integral_congr_ae ?_
          filter_upwards [(hw.mul (Lp.memLp u) : MemLp _ 2 ρ).coeFn_toLp] with x hx
          rw [hx]; rfl
        rw [h1, ← integral_const_mul]
        refine integral_mono_ae (hw.mul (Lp.memLp u) : MemLp _ 2 ρ).integrable_sq
          ((Lp.memLp u).integrable_sq.const_mul _) ?_
        filter_upwards [hw_le] with x hx
        have hwsq : w x ^ 2 ≤ C ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hwsq (sq_nonneg _)
      nlinarith [norm_nonneg ((hw.mul (Lp.memLp u) : MemLp _ 2 ρ).toLp (w * (u : α → ℝ))),
        mul_nonneg hC_nn (norm_nonneg u)]

/-- Pointwise a.e. characterization of `walshMulBddL2`. -/
lemma walshMulBddL2_coeFn_ae {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    {w : α → ℝ} (hw : MemLp w ⊤ ρ) (u : Lp ℝ 2 ρ) :
    ((walshMulBddL2 hw u : Lp ℝ 2 ρ) : α → ℝ) =ᵐ[ρ] fun x ↦ w x * u x :=
  (hw.mul (Lp.memLp u) : MemLp (w * (u : α → ℝ)) 2 ρ).coeFn_toLp

/-- Multiplying by the zero weight yields the zero operator. -/
@[simp] lemma walshMulBddL2_zero_weight {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    (hw : MemLp (0 : α → ℝ) ⊤ ρ) (u : Lp ℝ 2 ρ) : walshMulBddL2 hw u = 0 := by
  refine Lp.ext ?_
  filter_upwards [walshMulBddL2_coeFn_ae hw u, Lp.coeFn_zero ℝ 2 ρ] with x hx hz
  rw [hx, hz]; simp

/-- Multiplying by the constant weight $1$ is the identity operator. -/
@[simp] lemma walshMulBddL2_one_weight {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    (hw : MemLp (fun _ : α ↦ (1 : ℝ)) ⊤ ρ) (u : Lp ℝ 2 ρ) : walshMulBddL2 hw u = u := by
  refine Lp.ext ?_
  filter_upwards [walshMulBddL2_coeFn_ae hw u] with x hx
  simpa using hx

/-- Helper: a continuous linear operator on $L^2(\nu \times \mu)$ mapping every generator of
`lineWalshPredictableSubspace` into `lineWalshPredictableSubspace` maps the whole subspace into
itself. -/
private lemma mapsTo_predictable_of_generators
    (M : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ) →L[ℝ]
      Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ))
    (hdet : ∀ (ψ : ℝ × ℝ → ℝ) (_ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
      (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) 2 (posHalfLineSpaceTimeMeasure.prod μ)),
      (∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0) →
      M (h_lp.toLp _) ∈ lineWalshPredictableSubspace μ ℱ T)
    (hrect : ∀ (a b : ℝ) (φ : ℝ → ℝ) (Y : Ω → ℝ)
      (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0)
        2 (posHalfLineSpaceTimeMeasure.prod μ)),
      0 ≤ a → a ≤ b → b ≤ T → MemLp φ 2 (volume : Measure ℝ) → Measurable[ℱ a] Y →
      MemLp Y ⊤ μ → M (h_lp.toLp _) ∈ lineWalshPredictableSubspace μ ℱ T) :
    ∀ u ∈ lineWalshPredictableSubspace μ ℱ T, M u ∈ lineWalshPredictableSubspace μ ℱ T := by
  let ν := posHalfLineSpaceTimeMeasure
  let P := lineWalshPredictableSubspace μ ℱ T
  let K : Submodule ℝ (Lp ℝ 2 (ν.prod μ)) := P.comap M.toLinearMap
  have hK_closed : IsClosed (K : Set (Lp ℝ 2 (ν.prod μ))) :=
    (isClosed_lineWalshPredictableSubspace μ ℱ T).preimage M.continuous
  let S : Set (Lp ℝ 2 (ν.prod μ)) :=
    {u | (∃ (ψ : ℝ × ℝ → ℝ) (_ : MemLp ψ 2 ν)
        (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) 2 (ν.prod μ)),
        (∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0) ∧ u = h_lp.toLp _) ∨
      ∃ (a b : ℝ) (φ : ℝ → ℝ) (Y : Ω → ℝ)
        (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦
          if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0) 2 (ν.prod μ)),
        0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ MemLp φ 2 (volume : Measure ℝ) ∧ Measurable[ℱ a] Y ∧
          MemLp Y ⊤ μ ∧ u = h_lp.toLp _}
  have hS_le : S ⊆ (K : Set (Lp ℝ 2 (ν.prod μ))) := by
    rintro u (⟨ψ, hψ, h_lp, hsupp, rfl⟩ | ⟨a, b, φ, Y, h_lp, ha, hab, hbT, hφ, hYm, hYinf, rfl⟩)
    · exact hdet ψ hψ h_lp hsupp
    · exact hrect a b φ Y h_lp ha hab hbT hφ hYm hYinf
  have hspan_le : (Submodule.span ℝ S : Set (Lp ℝ 2 (ν.prod μ))) ⊆ (K : Set (Lp ℝ 2 (ν.prod μ))) :=
    Submodule.span_le.mpr hS_le
  have hcl_le : closure (Submodule.span ℝ S : Set (Lp ℝ 2 (ν.prod μ))) ⊆
      (K : Set (Lp ℝ 2 (ν.prod μ))) := closure_minimal hspan_le hK_closed
  intro u hu
  rw [lineWalshPredictableSubspace_def] at hu
  exact hcl_le hu

/-- Multiplying a predictable Walsh integrand by any bounded measurable deterministic space-time
function preserves predictability. -/
theorem isLinePredictableWalshIntegrand_mul_det_bdd [IsProbabilityMeasure μ]
    {f : ℝ × ℝ → ℝ} (hf_m : Measurable f) {C : ℝ} (hf_bdd : ∀ z, |f z| ≤ C)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z om ↦ f z * H z om) := by
  let ν := posHalfLineSpaceTimeMeasure
  have hf_inf_ν : MemLp f ⊤ ν := memLp_top_of_bound hf_m.aestronglyMeasurable C (.of_forall hf_bdd)
  have hf_inf : MemLp (fun p : (ℝ × ℝ) × Ω ↦ f p.1) ⊤ (ν.prod μ) :=
    memLp_top_of_bound (hf_m.comp measurable_fst).aestronglyMeasurable C
      (.of_forall fun p ↦ hf_bdd p.1)
  let M := walshMulBddL2 hf_inf
  have hM_maps : ∀ u ∈ lineWalshPredictableSubspace μ ℱ T,
      M u ∈ lineWalshPredictableSubspace μ ℱ T := by
    refine mapsTo_predictable_of_generators M ?_ ?_
    · intro ψ hψ h_lp hsupp
      have hfψ_lp : MemLp (fun z ↦ f z * ψ z) 2 ν := hf_inf_ν.mul hψ
      have hfψ_supp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → f z * ψ z = 0 := fun z hz ↦ by
        rw [hsupp z hz, mul_zero]
      have hpred := isLinePredictableWalshIntegrand_of_det (μ := μ) (ℱ := ℱ) hfψ_lp hfψ_supp
      have heq : M (h_lp.toLp _) =
          hpred.memLp.toLp (Function.uncurry fun z (_ : Ω) ↦ f z * ψ z) := by
        refine Lp.ext ?_
        filter_upwards [walshMulBddL2_coeFn_ae hf_inf (h_lp.toLp _), h_lp.coeFn_toLp,
          hpred.memLp.coeFn_toLp] with p hM hl hp
        rw [hM, hl, hp]; rfl
      rw [heq]; exact hpred.choose_spec
    · intro a b φ Y h_lp ha hab hbT hφ hYm hYinf
      let ψ : ℝ × ℝ → ℝ := fun z ↦ if a < z.1 ∧ z.1 ≤ b then f z * φ z.2 else 0
      have hψ_lp : MemLp ψ 2 ν :=
        (hf_inf_ν.mul (memLp_two_rect_spaceTime (a := a) (b := b) hφ) : MemLp _ 2 ν).ae_eq
          (.of_forall fun z ↦ by by_cases hz : a < z.1 ∧ z.1 ≤ b <;> simp [ψ, hz])
      have hψ_supp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc a b → ψ z = 0 := fun z hz ↦ by
        dsimp only [ψ]; exact ite_eq_right (mem_Ioc.not.mp hz)
      have hpred := isLinePredictableWalshIntegrand_of_L2_mul_bounded ha hab hbT hψ_lp hψ_supp
        hYm hYinf
      have heq : M (h_lp.toLp _) = hpred.memLp.toLp (Function.uncurry fun z om ↦ ψ z * Y om) := by
        refine Lp.ext ?_
        filter_upwards [walshMulBddL2_coeFn_ae hf_inf (h_lp.toLp _), h_lp.coeFn_toLp,
          hpred.memLp.coeFn_toLp] with p hM hl hp
        rw [hM, hl, hp]
        change f p.1 * (if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0) = ψ p.1 * Y p.2
        by_cases hz : a < p.1.1 ∧ p.1.1 ≤ b <;> simp [ψ, hz, mul_assoc]
      rw [heq]; exact hpred.choose_spec
  rcases hH with ⟨hH_lp, hH_mem⟩
  have hfH_lp : MemLp (Function.uncurry fun z om ↦ f z * H z om) 2 (ν.prod μ) :=
    hf_inf.mul hH_lp
  refine ⟨hfH_lp, ?_⟩
  have heq : hfH_lp.toLp (Function.uncurry fun z om ↦ f z * H z om) =
      M (hH_lp.toLp (Function.uncurry H)) := by
    refine Lp.ext ?_
    filter_upwards [hfH_lp.coeFn_toLp, walshMulBddL2_coeFn_ae hf_inf (hH_lp.toLp _),
      hH_lp.coeFn_toLp] with p h0 hM h1
    rw [h0, hM, h1]; rfl
  rw [heq]; exact hM_maps _ hH_mem

/-- Restricting a predictable Walsh integrand to any time interval $(c, d]$ preserves
predictability. -/
theorem isLinePredictableWalshIntegrand_restrict_Ioc [IsProbabilityMeasure μ]
    (c d : ℝ) {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    IsLinePredictableWalshIntegrand μ ℱ T
      (fun z om ↦ if c < z.1 ∧ z.1 ≤ d then H z om else 0) := by
  let f : ℝ × ℝ → ℝ := fun z ↦ if c < z.1 ∧ z.1 ≤ d then 1 else 0
  have hf_m : Measurable f :=
    measurable_const.ite
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const))
      measurable_const
  have h1 := isLinePredictableWalshIntegrand_mul_det_bdd hf_m (C := 1)
    (fun z ↦ by dsimp only [f]; split_ifs <;> norm_num) hH
  refine h1.congr_ae (.of_forall fun p ↦ ?_)
  change f p.1 * H p.1 p.2 = if c < p.1.1 ∧ p.1.1 ≤ d then H p.1 p.2 else 0
  by_cases hz : c < p.1.1 ∧ p.1.1 ≤ d <;> simp [f, hz]

/-- Restricting a predictable Walsh integrand to $\{s \le t\}$ preserves predictability. -/
theorem isLinePredictableWalshIntegrand_restrict_Iic [IsProbabilityMeasure μ]
    (t : ℝ) {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z om ↦ if z.1 ≤ t then H z om else 0) := by
  let f : ℝ × ℝ → ℝ := fun z ↦ if z.1 ≤ t then 1 else 0
  have hf_m : Measurable f :=
    measurable_const.ite (measurableSet_le measurable_fst measurable_const) measurable_const
  have h1 := isLinePredictableWalshIntegrand_mul_det_bdd hf_m (C := 1)
    (fun z ↦ by dsimp only [f]; split_ifs <;> norm_num) hH
  refine h1.congr_ae (.of_forall fun p ↦ ?_)
  change f p.1 * H p.1 p.2 = if p.1.1 ≤ t then H p.1 p.2 else 0
  by_cases hz : p.1.1 ≤ t <;> simp [f, hz]

/-- Restricting a predictable Walsh integrand to $\{s > t\}$ preserves predictability. -/
theorem isLinePredictableWalshIntegrand_restrict_Ioi [IsProbabilityMeasure μ]
    (t : ℝ) {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z om ↦ if t < z.1 then H z om else 0) := by
  let f : ℝ × ℝ → ℝ := fun z ↦ if t < z.1 then 1 else 0
  have hf_m : Measurable f :=
    measurable_const.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
  have h1 := isLinePredictableWalshIntegrand_mul_det_bdd hf_m (C := 1)
    (fun z ↦ by dsimp only [f]; split_ifs <;> norm_num) hH
  refine h1.congr_ae (.of_forall fun p ↦ ?_)
  change f p.1 * H p.1 p.2 = if t < p.1.1 then H p.1 p.2 else 0
  by_cases hz : t < p.1.1 <;> simp [f, hz]

/-- Pulling back an $L^\infty(\mu)$ random variable along the second projection into
`posHalfLineSpaceTimeMeasure.prod μ` preserves $L^\infty$. -/
lemma memLp_top_comp_snd_spaceTime {Y : Ω → ℝ} (hY : MemLp Y ⊤ μ) :
    MemLp (fun p : (ℝ × ℝ) × Ω ↦ Y p.2) ⊤ (posHalfLineSpaceTimeMeasure.prod μ) := by
  have hfin : eLpNormEssSup Y μ ≠ ∞ := by
    rw [← eLpNorm_exponent_top hY.aestronglyMeasurable]; exact hY.eLpNorm_ne_top
  refine memLp_top_of_bound hY.aestronglyMeasurable.comp_snd (eLpNormEssSup Y μ).toReal ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_le_eLpNormEssSup (f := Y) (μ := μ))]
    with p hp
  have h1 := ENNReal.toReal_mono hfin hp
  simpa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using h1

/-- Multiplying the future part $\{r > s\}$ of any predictable Walsh integrand by a bounded
$\mathcal{F}_s$-measurable random variable $Y$ preserves predictability. -/
theorem isLinePredictableWalshIntegrand_mul_future_bounded [IsProbabilityMeasure μ]
    {s : ℝ} (hs : 0 ≤ s) {Y : Ω → ℝ} (hYm : Measurable[ℱ s] Y) (hYinf : MemLp Y ⊤ μ)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    IsLinePredictableWalshIntegrand μ ℱ T
      (fun z om ↦ if s < z.1 then Y om * H z om else 0) := by
  let ν := posHalfLineSpaceTimeMeasure
  have hY_inf_prod : MemLp (fun p : (ℝ × ℝ) × Ω ↦ if s < p.1.1 then Y p.2 else 0) ⊤ (ν.prod μ) := by
    have h1 : MemLp (fun p : (ℝ × ℝ) × Ω ↦ Y p.2) ⊤ (ν.prod μ) := memLp_top_comp_snd_spaceTime hYinf
    have hm : MeasurableSet {p : (ℝ × ℝ) × Ω | s < p.1.1} :=
      measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)
    refine (h1.indicator hm.nullMeasurableSet).ae_eq (.of_forall fun p ↦ ?_)
    by_cases hp : s < p.1.1
    · have hmem : p ∈ {p : (ℝ × ℝ) × Ω | s < p.1.1} := hp
      simp [hmem, hp]
    · have hmem : p ∉ {p : (ℝ × ℝ) × Ω | s < p.1.1} := hp
      simp [hmem, hp]
  let M := walshMulBddL2 hY_inf_prod
  have hM_maps : ∀ u ∈ lineWalshPredictableSubspace μ ℱ T,
      M u ∈ lineWalshPredictableSubspace μ ℱ T := by
    refine mapsTo_predictable_of_generators M ?_ ?_
    · intro ψ hψ h_lp hsupp
      by_cases hsT : s ≤ T
      · let ψ' : ℝ × ℝ → ℝ := fun z ↦ if s < z.1 then ψ z else 0
        have hm : MeasurableSet {z : ℝ × ℝ | s < z.1} :=
          measurableSet_lt measurable_const measurable_fst
        have hψ'_lp : MemLp ψ' 2 ν :=
          (hψ.indicator hm.nullMeasurableSet).ae_eq (.of_forall fun z ↦ by
            by_cases hz : s < z.1
            · have hmem : z ∈ {z : ℝ × ℝ | s < z.1} := hz; simp [ψ', hmem, hz]
            · have hmem : z ∉ {z : ℝ × ℝ | s < z.1} := hz; simp [ψ', hmem, hz])
        have hψ'_supp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc s T → ψ' z = 0 := fun z hz ↦ by
          by_cases hgt : s < z.1
          · have hnot : z.1 ∉ Ioc 0 T := fun h ↦ hz ⟨hgt, h.2⟩
            simp [ψ', hgt, hsupp z hnot]
          · simp [ψ', hgt]
        have hpred := isLinePredictableWalshIntegrand_of_L2_mul_bounded hs hsT le_rfl hψ'_lp
          hψ'_supp hYm hYinf
        have heq : M (h_lp.toLp _) =
            hpred.memLp.toLp (Function.uncurry fun z om ↦ ψ' z * Y om) := by
          refine Lp.ext ?_
          filter_upwards [walshMulBddL2_coeFn_ae hY_inf_prod (h_lp.toLp _), h_lp.coeFn_toLp,
            hpred.memLp.coeFn_toLp] with p hM hl hp
          rw [hM, hl, hp]
          change (if s < p.1.1 then Y p.2 else 0) * ψ p.1 = ψ' p.1 * Y p.2
          by_cases hz : s < p.1.1 <;> simp [ψ', hz, mul_comm]
        rw [heq]; exact hpred.choose_spec
      · have h0 : M (h_lp.toLp _) = 0 := by
          refine Lp.ext ?_
          filter_upwards [walshMulBddL2_coeFn_ae hY_inf_prod (h_lp.toLp _), h_lp.coeFn_toLp,
            Lp.coeFn_zero ℝ 2 (ν.prod μ)] with p hM hl hz0
          rw [hM, hl, hz0]; simp only [Pi.zero_apply]
          by_cases hz : s < p.1.1
          · have hnot : p.1.1 ∉ Ioc 0 T := fun h ↦ hsT (hz.le.trans h.2)
            simp [hz, hsupp p.1 hnot]
          · simp [hz]
        rw [h0]; exact (lineWalshPredictableSubspace μ ℱ T).zero_mem
    · intro a b φ Z h_lp ha hab hbT hφ hZm hZinf
      by_cases hsb : s < b
      · let a' : ℝ := max a s
        have ha'0 : 0 ≤ a' := le_trans ha (le_max_left a s)
        have ha'b : a' ≤ b := max_le hab hsb.le
        have hYZ_m : Measurable[ℱ a'] (fun om ↦ Y om * Z om) :=
          (hYm.mono (ℱ.mono (le_max_right a s)) le_rfl).mul
            (hZm.mono (ℱ.mono (le_max_left a s)) le_rfl)
        have hYZ_inf : MemLp (fun om ↦ Y om * Z om) ⊤ μ := hYinf.mul hZinf
        have hpred := isLinePredictableWalshIntegrand_of_rect ha'0 ha'b hbT hφ hYZ_m hYZ_inf
        have heq : M (h_lp.toLp _) = hpred.memLp.toLp _ := by
          refine Lp.ext ?_
          filter_upwards [walshMulBddL2_coeFn_ae hY_inf_prod (h_lp.toLp _), h_lp.coeFn_toLp,
            hpred.memLp.coeFn_toLp] with p hM hl hp
          rw [hM, hl, hp]
          change (if s < p.1.1 then Y p.2 else 0) *
              (if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Z p.2 else 0) =
            if a' < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * (Y p.2 * Z p.2) else 0
          have hiff : (s < p.1.1 ∧ a < p.1.1 ∧ p.1.1 ≤ b) ↔ (a' < p.1.1 ∧ p.1.1 ≤ b) := by
            simp only [a', max_lt_iff]; tauto
          by_cases h1 : s < p.1.1
          · by_cases h2 : a < p.1.1 ∧ p.1.1 ≤ b
            · have h3 : a' < p.1.1 ∧ p.1.1 ≤ b := hiff.mp ⟨h1, h2⟩
              rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]; ring
            · have h3 : ¬ (a' < p.1.1 ∧ p.1.1 ≤ b) := fun h ↦ h2 (hiff.mpr h).2
              rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, mul_zero]
          · have h3 : ¬ (a' < p.1.1 ∧ p.1.1 ≤ b) := fun h ↦ h1 (hiff.mpr h).1
            rw [ite_eq_right h1, zero_mul, ite_eq_right h3]
        rw [heq]; exact hpred.choose_spec
      · have h0 : M (h_lp.toLp _) = 0 := by
          refine Lp.ext ?_
          filter_upwards [walshMulBddL2_coeFn_ae hY_inf_prod (h_lp.toLp _), h_lp.coeFn_toLp,
            Lp.coeFn_zero ℝ 2 (ν.prod μ)] with p hM hl hz0
          rw [hM, hl, hz0]; simp only [Pi.zero_apply]
          by_cases h1 : s < p.1.1
          · have h2 : ¬ (a < p.1.1 ∧ p.1.1 ≤ b) := fun h ↦ hsb (h1.trans_le h.2)
            simp [h1, h2]
          · simp [h1]
        rw [h0]; exact (lineWalshPredictableSubspace μ ℱ T).zero_mem
  rcases hH with ⟨hH_lp, hH_mem⟩
  have hYH_lp : MemLp (Function.uncurry fun z om ↦ if s < z.1 then Y om * H z om else 0) 2
      (ν.prod μ) :=
    (hY_inf_prod.mul hH_lp : MemLp _ 2 (ν.prod μ)).ae_eq (.of_forall fun p ↦ by
      by_cases hp : s < p.1.1 <;> simp [Function.uncurry, hp])
  refine ⟨hYH_lp, ?_⟩
  have heq : hYH_lp.toLp (Function.uncurry fun z om ↦ if s < z.1 then Y om * H z om else 0) =
      M (hH_lp.toLp (Function.uncurry H)) := by
    refine Lp.ext ?_
    filter_upwards [hYH_lp.coeFn_toLp, walshMulBddL2_coeFn_ae hY_inf_prod (hH_lp.toLp _),
      hH_lp.coeFn_toLp] with p h0 hM h1
    rw [h0, hM, h1]
    change (if s < p.1.1 then Y p.2 * H p.1 p.2 else 0) =
      (if s < p.1.1 then Y p.2 else 0) * H p.1 p.2
    by_cases hp : s < p.1.1 <;> simp [hp]
  rw [heq]; exact hM_maps _ hH_mem

end Multipliers

end ProbabilityTheory
