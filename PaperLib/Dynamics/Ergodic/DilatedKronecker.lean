module

public import PaperLib.Dynamics.Ergodic.AbelianFolnerSpectral
public import PaperLib.Dynamics.Ergodic.AbelianKroneckerFactor

import PaperLib.Dynamics.Ergodic.FurstenbergCorrespondence
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UrysohnsLemma

/-!
# Dilated Haar Sums, Continuous Kronecker Lifts, and Dilated Wiener Decay

This module develops three foundational ergodic-theoretic ingredients for asymmetric linear
configurations over the Kronecker factor of an ergodic $\mathbb{Z}$-system:

1. **Generator invariance and dilated coset Haar decomposition** on
   `MeasureTheory.AbelianKroneckerGroup`: invariance of a probability measure under rotation by the
   single topological generator `abelianKroneckerHom α 1` forces equality with
   `abelianKroneckerHaar α` (`haar_eq_of_integral_add_abelianKroneckerHom`), and summing the
   pushforwards of `abelianKroneckerHaar α` along `s ↦ z₀ + k • s + t • abelianKroneckerHom α 1`
   over `t ∈ Finset.Icc 1 k` (`k ≥ 1`) recovers `(k : ℝ≥0∞) • abelianKroneckerHaar α`
   (`sum_map_nsmul_add_abelianKroneckerHaar`, `map_nsmul_abelianKroneckerHaar_le`), together with
   $L^1$ continuity of translation (`tendsto_integral_abs_add_sub_abelianKroneckerHaar`).
2. **Continuous everywhere-equivariant Kronecker graph lift** (`exists_continuous_kronecker_lift`):
   re-basing a Følner-generic point `a ∈ X` onto the graph space `X × AbelianKroneckerGroup α`
   produces an ergodic compact metric Borel extension `(Y, μ)` with a continuous factor map
   `p : Y → X` (`p y₀ = a`) and a continuous everywhere-equivariant
   `IsAbelianKroneckerMap μ α π`.
3. **Dilated Koopman eigenfunction splitting and Wiener $L^2$ decay**
   (`tendsto_l2_dilated_folnerSumAvg_zero`): decomposing any $m$-dilated (`m ≥ 1`) Koopman
   eigenfunction into $m$ ordinary $\mathbb{Z}$-eigenfunctions via $m$-th roots of unity shows that
   every bounded observable orthogonal to the Kronecker factor has vanishing weighted $m$-dilated
   Følner averages in $L^2(\mu)$.

## Main declarations

- `MeasureTheory.haar_eq_of_integral_add_abelianKroneckerHom`: rotation invariance under
  `abelianKroneckerHom α 1` uniquely characterizes `abelianKroneckerHaar α`.
- `MeasureTheory.sum_map_nsmul_add_abelianKroneckerHaar`,
  `MeasureTheory.map_nsmul_abelianKroneckerHaar_le`: exact `k`-coset Haar measure decomposition and
  dilation dominance bound for `s ↦ z₀ + k • s`.
- `MeasureTheory.tendsto_integral_abs_add_sub_abelianKroneckerHaar`: $L^1$ translation continuity
  on `AbelianKroneckerGroup α`.
- `MeasureTheory.exists_continuous_kronecker_lift`: continuous everywhere-equivariant Kronecker
  extension with re-based Følner-generic point.
- `MeasureTheory.tendsto_l2_dilated_folnerSumAvg_zero`: weighted $m$-dilated $L^2$ Følner decay for
  observables orthogonal to the Kronecker factor.
- `MeasureTheory.tendsto_folnerSeq_int_card_atTop`,
  `MeasureTheory.exists_subseq_ae_tendsto_zero_real`,
  `MeasureTheory.tendsto_folnerSumAvg_of_dense_prod`: cardinality divergence of integer Følner
  sequences, diagonal $L^2$-to-pointwise subsequence extraction, and Stone--Weierstrass product
  observable extension.

## References

* Shisheng Li, Yong Su, *Solutions to several problems on infinite sumset configurations*,
  arXiv:2610.39637 (2026) (source licensed under CC BY 4.0).
* Related companion mechanization (arXiv:2610.39637): https://github.com/daizisheng/kmrr25.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology Uniformity

namespace MeasureTheory

/-! ### 1. Generator Invariance and Dilated Coset Haar Sum Identity -/

section HaarDilatedSum

private lemma integrable_continuous_abelianKronecker {Γ : Type*} [AddCommGroup Γ]
    {α : Γ →+ CountableTorus} (F : C(AbelianKroneckerGroup α, ℝ))
    (ν : Measure (AbelianKroneckerGroup α)) [IsFiniteMeasure ν] :
    Integrable F ν :=
  F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

private lemma finset_sum_measure_apply {ι X : Type*} [MeasurableSpace X] (S : Finset ι)
    (m : ι → Measure X) (A : Set X) :
    (∑ i ∈ S, m i) A = ∑ i ∈ S, m i A := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Any Borel probability measure on `AbelianKroneckerGroup α` (`α : ℤ →+ CountableTorus`) whose
continuous-observable integrals are invariant under translation by `abelianKroneckerHom α 1`
coincides with normalized Haar measure `abelianKroneckerHaar α`. -/
theorem haar_eq_of_integral_add_abelianKroneckerHom (α : ℤ →+ CountableTorus)
    (ν : Measure (AbelianKroneckerGroup α)) [IsProbabilityMeasure ν]
    (hinv1 : ∀ F : C(AbelianKroneckerGroup α, ℝ),
      ∫ z, F (z + abelianKroneckerHom α 1) ∂ν = ∫ z, F z ∂ν) :
    ν = abelianKroneckerHaar α := by
  have hinv_nat : ∀ (n : ℕ) (F : C(AbelianKroneckerGroup α, ℝ)),
      ∫ z, F (z + abelianKroneckerHom α (n : ℤ)) ∂ν = ∫ z, F z ∂ν := by
    intro n
    induction n with
    | zero => intro F; simp
    | succ n ih =>
      intro F
      let F1 : C(AbelianKroneckerGroup α, ℝ) :=
        ⟨fun z ↦ F (z + abelianKroneckerHom α (n : ℤ)),
          F.continuous.comp (continuous_id.add continuous_const)⟩
      have heq : (fun z ↦ F (z + abelianKroneckerHom α ((n + 1 : ℕ) : ℤ))) =
          fun z ↦ F1 (z + abelianKroneckerHom α 1) := by
        funext z
        change F (z + abelianKroneckerHom α ((n + 1 : ℕ) : ℤ)) =
          F (z + abelianKroneckerHom α 1 + abelianKroneckerHom α (n : ℤ))
        congr 1
        rw [Nat.cast_add, Nat.cast_one, map_add]
        abel
      rw [heq, hinv1 F1]
      exact ih F
  have hinv_int : ∀ (γ : ℤ) (F : C(AbelianKroneckerGroup α, ℝ)),
      ∫ z, F (z + abelianKroneckerHom α γ) ∂ν = ∫ z, F z ∂ν := by
    intro γ F
    rcases Int.eq_nat_or_neg γ with ⟨n, rfl | rfl⟩
    · exact hinv_nat n F
    · let Fn : C(AbelianKroneckerGroup α, ℝ) :=
        ⟨fun z ↦ F (z + abelianKroneckerHom α (-(n : ℤ))),
          F.continuous.comp (continuous_id.add continuous_const)⟩
      have key := hinv_nat n Fn
      have hcancel : (fun z ↦ Fn (z + abelianKroneckerHom α (n : ℤ))) = F := by
        funext z
        change F (z + abelianKroneckerHom α (n : ℤ) + abelianKroneckerHom α (-(n : ℤ))) = F z
        rw [add_assoc, ← map_add, add_neg_cancel, map_zero, add_zero]
      rw [hcancel] at key
      exact key.symm
  have hinv_all : ∀ (w : AbelianKroneckerGroup α) (F : C(AbelianKroneckerGroup α, ℝ)),
      ∫ z, F (z + w) ∂ν = ∫ z, F z ∂ν := by
    intro w F
    obtain ⟨seq, hseq_mem, hseq_lim⟩ :=
      mem_closure_iff_seq_limit.mp (denseRange_abelianKroneckerHom α w)
    choose γ hγ using fun j ↦ Set.mem_range.mp (hseq_mem j)
    have hγ_lim : Tendsto (fun j ↦ abelianKroneckerHom α (γ j)) atTop (𝓝 w) := by
      simpa only [hγ] using hseq_lim
    have hdom : Tendsto (fun j ↦ ∫ z, F (z + abelianKroneckerHom α (γ j)) ∂ν) atTop
        (𝓝 (∫ z, F (z + w) ∂ν)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ ‖F‖)
        (fun _ ↦ (F.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
        (integrable_const ‖F‖)
        (fun _ ↦ Eventually.of_forall fun z ↦ ContinuousMap.norm_coe_le_norm F _)
        (Eventually.of_forall fun z ↦
          (F.continuous.tendsto (z + w)).comp (tendsto_const_nhds.add hγ_lim))
    have hconst : (fun j ↦ ∫ z, F (z + abelianKroneckerHom α (γ j)) ∂ν) =
        fun _ ↦ ∫ z, F z ∂ν := funext fun j ↦ hinv_int (γ j) F
    rw [hconst] at hdom
    exact tendsto_nhds_unique hdom tendsto_const_nhds
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  let F : C(AbelianKroneckerGroup α, ℝ) := f.toContinuousMap
  change ∫ z, F z ∂ν = ∫ z, F z ∂abelianKroneckerHaar α
  have hprod : Integrable (Function.uncurry fun (w z : AbelianKroneckerGroup α) ↦ F (z + w))
      ((abelianKroneckerHaar α).prod ν) := by
    have hcont : Continuous (Function.uncurry fun (w z : AbelianKroneckerGroup α) ↦ F (z + w)) :=
      F.continuous.comp (continuous_snd.add continuous_fst)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ z, F z ∂ν
      = ∫ w, (∫ z, F (z + w) ∂ν) ∂abelianKroneckerHaar α := by
        simp_rw [hinv_all _ F]
        simp
    _ = ∫ z, (∫ w, F (z + w) ∂abelianKroneckerHaar α) ∂ν := integral_integral_swap hprod
    _ = ∫ z, (∫ w, F w ∂abelianKroneckerHaar α) ∂ν := by
        simp_rw [integral_add_left_abelianKroneckerHaar α F]
    _ = ∫ w, F w ∂abelianKroneckerHaar α := by simp

/-- **Dilated coset Haar sum identity**: for any `α : ℤ →+ CountableTorus`, positive integer
`1 ≤ k`, and base element `z₀ : AbelianKroneckerGroup α`, summing the pushforwards of
`abelianKroneckerHaar α` along `s ↦ z₀ + k • s + t • abelianKroneckerHom α 1` over
`t ∈ Finset.Icc 1 k` yields `(k : ℝ≥0∞) • abelianKroneckerHaar α`. -/
theorem sum_map_nsmul_add_abelianKroneckerHaar (α : ℤ →+ CountableTorus) {k : ℕ} (hk : 1 ≤ k)
    (z₀ : AbelianKroneckerGroup α) :
    (∑ t ∈ Finset.Icc 1 k,
      (abelianKroneckerHaar α).map (fun s ↦ z₀ + k • s + t • abelianKroneckerHom α 1)) =
      (k : ℝ≥0∞) • abelianKroneckerHaar α := by
  set α₁ : AbelianKroneckerGroup α := abelianKroneckerHom α 1
  let μSum : Measure (AbelianKroneckerGroup α) :=
    ∑ t ∈ Finset.Icc 1 k, (abelianKroneckerHaar α).map (fun s ↦ z₀ + k • s + t • α₁)
  have hmeas_step : ∀ t : ℕ,
      Measurable (fun s : AbelianKroneckerGroup α ↦ z₀ + k • s + t • α₁) :=
    fun t ↦ (continuous_const.add (continuous_nsmul k)).add continuous_const |>.measurable
  have hprob_each : ∀ t : ℕ,
      IsProbabilityMeasure ((abelianKroneckerHaar α).map (fun s ↦ z₀ + k • s + t • α₁)) :=
    fun t ↦ ⟨by rw [Measure.map_apply (hmeas_step t) .univ, Set.preimage_univ, measure_univ]⟩
  have hμSum_univ : μSum Set.univ = (k : ℝ≥0∞) := by
    dsimp only [μSum]
    rw [finset_sum_measure_apply]
    have h1 : ∀ t : ℕ,
        ((abelianKroneckerHaar α).map (fun s ↦ z₀ + k • s + t • α₁)) Set.univ = 1 :=
      fun t ↦ @measure_univ _ _ _ (hprob_each t)
    simp only [h1, Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul,
      mul_one]
  have hne0 : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnetop : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
  let ν : Measure (AbelianKroneckerGroup α) := ((k : ℝ≥0∞)⁻¹) • μSum
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by simp [ν, hμSum_univ, ENNReal.inv_mul_cancel hne0 hnetop]⟩
  have hint_sum : ∀ F : C(AbelianKroneckerGroup α, ℝ),
      ∫ z, F z ∂μSum =
        ∑ t ∈ Finset.Icc 1 k, ∫ s, F (z₀ + k • s + t • α₁) ∂abelianKroneckerHaar α := by
    intro F
    have hrec : ∀ S : Finset ℕ,
        ∫ z, F z ∂(∑ t ∈ S, (abelianKroneckerHaar α).map (fun s ↦ z₀ + k • s + t • α₁)) =
          ∑ t ∈ S, ∫ s, F (z₀ + k • s + t • α₁) ∂abelianKroneckerHaar α := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a T ha ih =>
        have hfinT : IsFiniteMeasure
            (∑ t ∈ T, (abelianKroneckerHaar α).map (fun s ↦ z₀ + k • s + t • α₁)) := by
          refine ⟨?_⟩
          rw [finset_sum_measure_apply]
          have h1 : ∀ t : ℕ,
              ((abelianKroneckerHaar α).map (fun s ↦ z₀ + k • s + t • α₁)) Set.univ = 1 :=
            fun t ↦ @measure_univ _ _ _ (hprob_each t)
          simp [h1, ENNReal.natCast_lt_top]
        have _ := hprob_each a
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          integral_add_measure (integrable_continuous_abelianKronecker F _)
            (integrable_continuous_abelianKronecker F _),
          ih, integral_map (hmeas_step a).aemeasurable F.continuous.aestronglyMeasurable]
    exact hrec (Finset.Icc 1 k)
  have hν_eq : ν = abelianKroneckerHaar α := by
    refine haar_eq_of_integral_add_abelianKroneckerHom α ν fun F ↦ ?_
    let Fsh : C(AbelianKroneckerGroup α, ℝ) :=
      ⟨fun z ↦ F (z + α₁), F.continuous.comp (continuous_id.add continuous_const)⟩
    change ∫ z, Fsh z ∂ν = ∫ z, F z ∂ν
    simp only [ν, integral_smul_measure, hint_sum]
    congr 1
    have hsplit1 : Finset.Icc 1 k = insert k (Finset.Ico 1 k) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hsplit2 : Finset.Icc 1 k = insert 1 (Finset.Ioc 1 k) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    have hk_not : k ∉ Finset.Ico 1 k := by simp
    have h1_not : 1 ∉ Finset.Ioc 1 k := by simp
    conv_lhs => rw [hsplit1, Finset.sum_insert hk_not]
    conv_rhs => rw [hsplit2, Finset.sum_insert h1_not]
    have hwrap : ∫ s, Fsh (z₀ + k • s + k • α₁) ∂abelianKroneckerHaar α =
        ∫ s, F (z₀ + k • s + 1 • α₁) ∂abelianKroneckerHaar α := by
      have hrw : (fun s ↦ Fsh (z₀ + k • s + k • α₁)) =
          fun s ↦ F (z₀ + k • (s + α₁) + 1 • α₁) := by
        funext s
        change F (z₀ + k • s + k • α₁ + α₁) = F (z₀ + k • (s + α₁) + 1 • α₁)
        congr 1
        rw [nsmul_add, one_nsmul]
        abel
      rw [hrw, integral_add_right_abelianKroneckerHaar α
        (fun u ↦ F (z₀ + k • u + 1 • α₁)) α₁]
    have hrest : (∑ t ∈ Finset.Ico 1 k,
          ∫ s, Fsh (z₀ + k • s + t • α₁) ∂abelianKroneckerHaar α) =
        ∑ u ∈ Finset.Ioc 1 k, ∫ s, F (z₀ + k • s + u • α₁) ∂abelianKroneckerHaar α := by
      refine Finset.sum_bij (fun t _ ↦ t + 1) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_Ico] at ht
        rw [Finset.mem_Ioc]; omega
      · intro t₁ _ t₂ _ h; omega
      · intro u hu
        rw [Finset.mem_Ioc] at hu
        exact ⟨u - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t _
        congr 1; funext s
        change F (z₀ + k • s + t • α₁ + α₁) = F (z₀ + k • s + (t + 1) • α₁)
        congr 1
        rw [succ_nsmul]
        abel
    rw [hwrap, hrest]
  calc μSum
      = (k : ℝ≥0∞) • ν := by
        simp [ν, smul_smul, ENNReal.mul_inv_cancel hne0 hnetop]
    _ = (k : ℝ≥0∞) • abelianKroneckerHaar α := by rw [hν_eq]

/-- **Dilation dominance bound on `AbelianKroneckerGroup`**: for `α : ℤ →+ CountableTorus`,
`1 ≤ k`, and `z₀ : AbelianKroneckerGroup α`, pushing `abelianKroneckerHaar α` forward along
`s ↦ z₀ + k • s` is bounded above by `(k : ℝ≥0∞) • abelianKroneckerHaar α`. -/
theorem map_nsmul_abelianKroneckerHaar_le (α : ℤ →+ CountableTorus) {k : ℕ} (hk : 1 ≤ k)
    (z₀ : AbelianKroneckerGroup α) :
    (abelianKroneckerHaar α).map (fun s ↦ z₀ + k • s) ≤ (k : ℝ≥0∞) • abelianKroneckerHaar α := by
  have hsum := sum_map_nsmul_add_abelianKroneckerHaar α hk z₀
  have hmem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hk, le_rfl⟩
  have hterm : (abelianKroneckerHaar α).map
      (fun s ↦ z₀ + k • s + k • abelianKroneckerHom α 1) =
      (abelianKroneckerHaar α).map (fun s ↦ z₀ + k • s) := by
    have hcomp : (fun s ↦ z₀ + k • s + k • abelianKroneckerHom α 1) =
        (fun u ↦ z₀ + k • u) ∘ (fun x ↦ x + abelianKroneckerHom α 1) := by
      funext s
      simp only [Function.comp_apply, nsmul_add]
      abel
    have hm1 : Measurable (fun u : AbelianKroneckerGroup α ↦ z₀ + k • u) :=
      (continuous_const.add (continuous_nsmul k)).measurable
    have hm2 : Measurable (fun x : AbelianKroneckerGroup α ↦ x + abelianKroneckerHom α 1) :=
      measurable_add_const _
    rw [hcomp, ← Measure.map_map hm1 hm2, map_add_right_abelianKroneckerHaar]
  intro s
  rw [← hterm, ← hsum, finset_sum_measure_apply]
  exact Finset.single_le_sum
    (f := fun i ↦
      ((abelianKroneckerHaar α).map (fun u ↦ z₀ + k • u + i • abelianKroneckerHom α 1)) s)
    (fun _ _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _)) hmem

end HaarDilatedSum

/-! ### 2. $L^1$ Continuity of Translation on `AbelianKroneckerGroup` -/

section L1TranslationContinuity

/-- **$L^1$ continuity of translation on `AbelianKroneckerGroup`**: for any abelian group `Γ`,
homomorphism `α : Γ →+ CountableTorus`, and `g : AbelianKroneckerGroup α → ℝ` integrable with
respect to `abelianKroneckerHaar α`, `∫ z, |g (z + w) - g z| ∂abelianKroneckerHaar α → 0` as
`w → 0`. -/
theorem tendsto_integral_abs_add_sub_abelianKroneckerHaar {Γ : Type*} [AddCommGroup Γ]
    (α : Γ →+ CountableTorus) {g : AbelianKroneckerGroup α → ℝ}
    (hg : Integrable g (abelianKroneckerHaar α)) :
    Tendsto (fun w ↦ ∫ z, |g (z + w) - g z| ∂abelianKroneckerHaar α) (𝓝 0) (𝓝 0) := by
  set mZ := abelianKroneckerHaar α
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hmem1 : MemLp g 1 mZ := memLp_one_iff_integrable.mpr hg
  have hdense := ContinuousMap.toLp_denseRange ℝ mZ ℝ (p := 1) ENNReal.one_ne_top
  obtain ⟨_, ⟨G, rfl⟩, hG_dist⟩ :=
    Metric.mem_closure_iff.mp (hdense (hmem1.toLp g)) (ε / 3) (by positivity)
  rw [dist_eq_norm] at hG_dist
  have hG_l1 : ∫ z, |g z - G z| ∂mZ < ε / 3 := by
    let diffLp : Lp ℝ 1 mZ := hmem1.toLp g - ContinuousMap.toLp 1 mZ ℝ G
    have hnorm := Lp.norm_def diffLp
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable diffLp)] at hnorm
    have hcoe : (diffLp : AbelianKroneckerGroup α → ℝ) =ᵐ[mZ] fun z ↦ g z - G z := by
      filter_upwards [Lp.coeFn_sub (hmem1.toLp g) (ContinuousMap.toLp 1 mZ ℝ G),
        hmem1.coeFn_toLp, ContinuousMap.coeFn_toLp (p := 1) (μ := mZ) (𝕜 := ℝ) G] with z h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hlint : (∫⁻ z, ‖diffLp z‖ₑ ∂mZ).toReal = ∫ z, |g z - G z| ∂mZ := by
      rw [← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable diffLp)]
      refine integral_congr_ae (hcoe.mono fun z hz ↦ ?_)
      dsimp only at hz ⊢
      rw [hz, Real.norm_eq_abs]
    rw [← hlint, ← hnorm]
    exact hG_dist
  have hG_cont : Continuous (fun w : AbelianKroneckerGroup α ↦ ∫ z, |G (z + w) - G z| ∂mZ) := by
    refine continuous_of_dominated
      (fun w ↦ (continuous_abs.comp ((G.continuous.comp
        (continuous_id.add continuous_const)).sub G.continuous)).aestronglyMeasurable)
      (fun w ↦ .of_forall fun z ↦ ?_)
      (integrable_const (2 * ‖G‖))
      (.of_forall fun z ↦ continuous_abs.comp
        ((G.continuous.comp (continuous_const.add continuous_id)).sub continuous_const))
    rw [Real.norm_eq_abs, abs_abs]
    have h1 : |G (z + w)| ≤ ‖G‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm G (z + w)
    have h2 : |G z| ≤ ‖G‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm G z
    linarith [abs_sub (G (z + w)) (G z)]
  have hG_at0 : Tendsto (fun w ↦ ∫ z, |G (z + w) - G z| ∂mZ) (𝓝 0) (𝓝 0) := by
    have h := hG_cont.tendsto 0
    simpa using h
  filter_upwards [hG_at0.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by positivity))] with w hw
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  have hmp_w : MeasurePreserving (· + w) mZ mZ :=
    ⟨measurable_add_const w, map_add_right_abelianKroneckerHaar α w⟩
  have hg_sh : Integrable (fun z ↦ g (z + w)) mZ :=
    memLp_one_iff_integrable.mp (hmem1.comp_measurePreserving hmp_w)
  have hG_int : Integrable G mZ := integrable_continuous_abelianKronecker G mZ
  have hG_sh : Integrable (fun z ↦ G (z + w)) mZ :=
    (G.continuous.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 : Integrable (fun z ↦ |g (z + w) - G (z + w)|) mZ := (hg_sh.sub hG_sh).abs
  have h2 : Integrable (fun z ↦ |G (z + w) - G z|) mZ := (hG_sh.sub hG_int).abs
  have h3 : Integrable (fun z ↦ |G z - g z|) mZ := (hG_int.sub hg).abs
  have htri : ∫ z, |g (z + w) - g z| ∂mZ ≤
      (∫ z, |g (z + w) - G (z + w)| ∂mZ) + (∫ z, |G (z + w) - G z| ∂mZ) +
        ∫ z, |G z - g z| ∂mZ := by
    have h12 : (∫ z, |g (z + w) - G (z + w)| ∂mZ) + ∫ z, |G (z + w) - G z| ∂mZ =
        ∫ z, (|g (z + w) - G (z + w)| + |G (z + w) - G z|) ∂mZ :=
      (integral_add h1 h2).symm
    have h123 : (∫ z, (|g (z + w) - G (z + w)| + |G (z + w) - G z|) ∂mZ) +
        ∫ z, |G z - g z| ∂mZ =
        ∫ z, (|g (z + w) - G (z + w)| + |G (z + w) - G z| + |G z - g z|) ∂mZ :=
      (integral_add (h1.add h2) h3).symm
    rw [h12, h123]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) ((h1.add h2).add h3)
      (.of_forall fun z ↦ ?_)
    dsimp only
    linarith [abs_sub_le (g (z + w)) (G (z + w)) (g z), abs_sub_le (G (z + w)) (G z) (g z)]
  have heq_sh : ∫ z, |g (z + w) - G (z + w)| ∂mZ = ∫ z, |g z - G z| ∂mZ :=
    integral_add_right_abelianKroneckerHaar α (fun z ↦ |g z - G z|) w
  have heq_sym : ∫ z, |G z - g z| ∂mZ = ∫ z, |g z - G z| ∂mZ := by
    congr 1; funext z; exact abs_sub_comm _ _
  linarith

end L1TranslationContinuity

/-! ### 3. Continuous Everywhere-Equivariant Kronecker Graph Lift -/

section ContinuousKroneckerLift

private structure GraphLiftSpace {Γ : Type*} [AddCommGroup Γ] (X : Type*)
    (α : Γ →+ CountableTorus) where
  fst : X
  snd : AbelianKroneckerGroup α

private def graphLiftEquiv {Γ X : Type*} [AddCommGroup Γ] {α : Γ →+ CountableTorus} :
    GraphLiftSpace X α ≃ X × AbelianKroneckerGroup α where
  toFun p := (p.fst, p.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

private instance instTopologicalSpaceGraphLift {Γ X : Type*} [AddCommGroup Γ] [TopologicalSpace X]
    {α : Γ →+ CountableTorus} : TopologicalSpace (GraphLiftSpace X α) :=
  TopologicalSpace.induced graphLiftEquiv inferInstance

private def graphLiftHomeomorph {Γ X : Type*} [AddCommGroup Γ] [TopologicalSpace X]
    {α : Γ →+ CountableTorus} : GraphLiftSpace X α ≃ₜ X × AbelianKroneckerGroup α :=
  graphLiftEquiv.toHomeomorphOfIsInducing ⟨rfl⟩

private noncomputable instance instMetricSpaceGraphLift {Γ X : Type*} [AddCommGroup Γ]
    [MetricSpace X] {α : Γ →+ CountableTorus} : MetricSpace (GraphLiftSpace X α) :=
  let _ : MetricSpace (AbelianKroneckerGroup α) :=
    TopologicalSpace.metrizableSpaceMetric (AbelianKroneckerGroup α)
  MetricSpace.induced graphLiftEquiv graphLiftEquiv.injective inferInstance

private instance instCompactSpaceGraphLift {Γ X : Type*} [AddCommGroup Γ] [TopologicalSpace X]
    [CompactSpace X] {α : Γ →+ CountableTorus} : CompactSpace (GraphLiftSpace X α) :=
  graphLiftHomeomorph.symm.compactSpace

private instance instMeasurableSpaceGraphLift {Γ X : Type*} [AddCommGroup Γ] [TopologicalSpace X]
    {α : Γ →+ CountableTorus} : MeasurableSpace (GraphLiftSpace X α) :=
  borel (GraphLiftSpace X α)

private instance instBorelSpaceGraphLift {Γ X : Type*} [AddCommGroup Γ] [TopologicalSpace X]
    {α : Γ →+ CountableTorus} : BorelSpace (GraphLiftSpace X α) := ⟨rfl⟩

private instance instAddActionGraphLift {Γ X : Type*} [AddCommGroup Γ] [AddAction Γ X]
    {α : Γ →+ CountableTorus} : AddAction Γ (GraphLiftSpace X α) where
  vadd γ p := ⟨γ +ᵥ p.fst, p.snd + abelianKroneckerHom α γ⟩
  zero_vadd p := by
    cases p
    change GraphLiftSpace.mk _ _ = _
    rw [zero_vadd, map_zero, add_zero]
  add_vadd γ₁ γ₂ p := by
    rcases p with ⟨x, z⟩
    change GraphLiftSpace.mk ((γ₁ + γ₂) +ᵥ x) (z + abelianKroneckerHom α (γ₁ + γ₂)) =
      GraphLiftSpace.mk (γ₁ +ᵥ (γ₂ +ᵥ x))
        ((z + abelianKroneckerHom α γ₂) + abelianKroneckerHom α γ₁)
    rw [add_vadd, map_add]
    congr 1
    abel

private lemma vadd_graphLift {Γ X : Type*} [AddCommGroup Γ] [AddAction Γ X]
    {α : Γ →+ CountableTorus} (γ : Γ) (p : GraphLiftSpace X α) :
    γ +ᵥ p = ⟨γ +ᵥ p.fst, p.snd + abelianKroneckerHom α γ⟩ := rfl

private lemma continuous_fst_graphLift {Γ X : Type*} [AddCommGroup Γ] [TopologicalSpace X]
    {α : Γ →+ CountableTorus} : Continuous (GraphLiftSpace.fst : GraphLiftSpace X α → X) :=
  continuous_fst.comp graphLiftHomeomorph.continuous

private lemma continuous_snd_graphLift {Γ X : Type*} [AddCommGroup Γ] [TopologicalSpace X]
    {α : Γ →+ CountableTorus} :
    Continuous (GraphLiftSpace.snd : GraphLiftSpace X α → AbelianKroneckerGroup α) :=
  continuous_snd.comp graphLiftHomeomorph.continuous

private lemma continuous_mk_graphLift {Γ X : Type*} [AddCommGroup Γ] [TopologicalSpace X]
    {α : Γ →+ CountableTorus} {Z : Type*} [TopologicalSpace Z] {f : Z → X}
    {g : Z → AbelianKroneckerGroup α} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z ↦ (⟨f z, g z⟩ : GraphLiftSpace X α)) :=
  graphLiftHomeomorph.symm.continuous.comp (hf.prodMk hg)

private instance instContinuousConstVAddGraphLift {Γ X : Type*} [AddCommGroup Γ]
    [TopologicalSpace X] [AddAction Γ X] [ContinuousConstVAdd Γ X] {α : Γ →+ CountableTorus} :
    ContinuousConstVAdd Γ (GraphLiftSpace X α) :=
  ⟨fun γ ↦ continuous_mk_graphLift ((continuous_const_vadd γ).comp continuous_fst_graphLift)
    (continuous_snd_graphLift.add continuous_const)⟩

private instance instMeasurableConstVAddGraphLift {Γ X : Type*} [AddCommGroup Γ]
    [TopologicalSpace X] [AddAction Γ X] [ContinuousConstVAdd Γ X] {α : Γ →+ CountableTorus} :
    MeasurableConstVAdd Γ (GraphLiftSpace X α) :=
  ⟨fun γ ↦ (continuous_const_vadd γ).measurable⟩

private lemma measurable_mk_graphLift {Γ X : Type*} [AddCommGroup Γ] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {α : Γ →+ CountableTorus}
    {κ : X → AbelianKroneckerGroup α} (hκ : Measurable κ) :
    Measurable (fun x : X ↦ (⟨x, κ x⟩ : GraphLiftSpace X α)) :=
  graphLiftHomeomorph.symm.continuous.measurable.comp (measurable_id.prodMk hκ)

private lemma support_subset_closure_orbit_of_folnerGeneric {Γ X : Type*} [AddCommGroup Γ]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [AddAction Γ X]
    {μ : Measure X} [IsProbabilityMeasure μ] {Ψ : ℕ → Finset Γ} {a : X}
    (ha : IsFolnerGeneric μ Ψ a) :
    μ.support ⊆ closure (Set.range fun γ : Γ ↦ γ +ᵥ a) := by
  intro x hx
  rw [mem_closure_iff]
  intro U hUo hxU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
  let f : C(X, ℝ) := ⟨fun y ↦ max 0 (ε - dist y x),
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))⟩
  have hf_nn : ∀ y : X, 0 ≤ f y := fun y ↦ le_max_left 0 _
  have hf_int : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hpos_int : 0 < ∫ y, f y ∂μ := by
    rw [integral_pos_iff_support_of_nonneg hf_nn hf_int]
    have hpos_ball : 0 < μ (Metric.ball x (ε / 2)) :=
      (Measure.mem_support_iff_forall x).mp hx _ (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (half_pos hε)))
    refine hpos_ball.trans_le (measure_mono fun y hy ↦ ?_)
    rw [Metric.mem_ball] at hy
    rw [Function.mem_support]
    have hgt : 0 < f y := lt_max_of_lt_right (by linarith)
    exact hgt.ne'
  have hlim := ha.tendsto f
  obtain ⟨N, hN⟩ := (hlim.eventually (lt_mem_nhds hpos_int)).exists
  have hex : ∃ γ ∈ Ψ N, 0 < f (γ +ᵥ a) := by
    by_contra! hle
    have hnonpos : folnerSumAvg (Ψ N) (fun γ ↦ f (γ +ᵥ a)) ≤ 0 := by
      rw [folnerSumAvg_def, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonpos hle)
    exact not_lt_of_ge hnonpos hN
  obtain ⟨γ, _, hγf⟩ := hex
  have hlt : dist (γ +ᵥ a) x < ε := by
    by_contra! hge
    have hf0 : f (γ +ᵥ a) = 0 := max_eq_left (by linarith)
    linarith
  exact ⟨γ +ᵥ a, hball hlt, γ, rfl⟩

private lemma folnerSumAvg_image_add_right {Γ E : Type*} [AddGroup Γ] [DecidableEq Γ]
    [AddCommMonoid E] [Module ℝ E] (F : Finset Γ) (f : Γ → E) (c : Γ) :
    folnerSumAvg (F.image (· + c)) f = folnerSumAvg F (fun γ ↦ f (γ + c)) := by
  rw [folnerSumAvg_def, folnerSumAvg_def, Finset.sum_image fun _ _ _ _ h ↦ add_right_cancel h,
    Finset.card_image_of_injective _ (add_left_injective c)]

private lemma measurableSet_mem_iff {α : Type*} [MeasurableSpace α] {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    MeasurableSet {x : α | x ∈ s ↔ x ∈ t} := by
  have heq : {x : α | x ∈ s ↔ x ∈ t} = (s ∩ t) ∪ (sᶜ ∩ tᶜ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;> simp [hxs, hxt]
  rw [heq]
  exact (hs.inter ht).union (hs.compl.inter ht.compl)

/-- **Continuous Everywhere-Equivariant Kronecker Graph Lift**: every ergodic compact metric Borel
`Γ`-system `(X, μ_X)` (`Γ` countable abelian) with `a ∈ gen(μ_X, Ψ₀)` admits an ergodic compact
metric Borel extension `(Y, μ)` with a continuous `Γ`-equivariant factor map `p : Y → X` sending a
re-based `Ψ`-generic point `y₀ ∈ Y` to `a`, together with a continuous everywhere-equivariant
`IsAbelianKroneckerMap μ α π`. -/
theorem exists_continuous_kronecker_lift.{u, v} {Γ : Type u} {X : Type v}
    [AddCommGroup Γ] [Countable Γ]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [AddAction Γ X] [ContinuousConstVAdd Γ X]
    (μ_X : Measure X) [IsProbabilityMeasure μ_X] [ErgodicVAdd Γ X μ_X]
    {Ψ₀ : ℕ → Finset Γ} {a : X} (ha : IsFolnerGeneric μ_X Ψ₀ a) :
    ∃ (Y : Type v) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
      (_ : BorelSpace Y) (_ : AddAction Γ Y) (_ : ContinuousConstVAdd Γ Y)
      (μ : Measure Y) (α : Γ →+ CountableTorus) (π : Y → AbelianKroneckerGroup α)
      (p : Y → X) (Ψ : ℕ → Finset Γ) (y₀ : Y),
      IsProbabilityMeasure μ ∧ ErgodicVAdd Γ Y μ ∧
        Continuous p ∧ (∀ (γ : Γ) (y : Y), p (γ +ᵥ y) = γ +ᵥ p y) ∧ μ.map p = μ_X ∧ p y₀ = a ∧
        Continuous π ∧ (∀ (γ : Γ) (y : Y), π (γ +ᵥ y) = π y + abelianKroneckerHom α γ) ∧
        IsAbelianKroneckerMap μ α π ∧ AddCommGroup.IsFolnerSeq Ψ ∧ IsFolnerGeneric μ Ψ y₀ := by
  classical
  obtain ⟨α, κ, hκ⟩ := exists_isAbelianKroneckerMap (Γ := Γ) μ_X
  let Y := GraphLiftSpace X α
  let emb : X → Y := fun x ↦ ⟨x, κ x⟩
  have hemb : Measurable emb := measurable_mk_graphLift hκ.measurable
  let μ : Measure Y := μ_X.map emb
  have hprob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hemb .univ, Set.preimage_univ, measure_univ]⟩
  have hae_vadd : ∀ γ : Γ, (fun x ↦ emb (γ +ᵥ x)) =ᵐ[μ_X] fun x ↦ γ +ᵥ emb x := fun γ ↦
    (hκ.ae_equivariant γ).mono fun x hx ↦ by
      change (⟨γ +ᵥ x, κ (γ +ᵥ x)⟩ : GraphLiftSpace X α) = ⟨γ +ᵥ x, κ x + abelianKroneckerHom α γ⟩
      rw [hx]
  have hvadd_inv : VAddInvariantMeasure Γ Y μ := ⟨fun γ s hs ↦ by
    rw [Measure.map_apply hemb (hs.preimage (measurable_const_vadd γ)), Measure.map_apply hemb hs]
    have hae_set : emb ⁻¹' ((γ +ᵥ ·) ⁻¹' s) =ᵐ[μ_X] (γ +ᵥ ·) ⁻¹' (emb ⁻¹' s) :=
      (hae_vadd γ).symm.mono fun x hx ↦ by
        change γ +ᵥ emb x = emb (γ +ᵥ x) at hx
        change (γ +ᵥ emb x ∈ s) ↔ (emb (γ +ᵥ x) ∈ s)
        rw [hx]
    rw [measure_congr hae_set]
    exact VAddInvariantMeasure.measure_preimage_vadd (μ := μ_X) γ (hemb hs)⟩
  have herg : ErgodicVAdd Γ Y μ :=
    { toVAddInvariantMeasure := hvadd_inv
      aeconst_of_forall_preimage_vadd_ae_eq := fun {s} hs hinv ↦ by
        have hinv_X : ∀ γ : Γ, (γ +ᵥ ·) ⁻¹' (emb ⁻¹' s) =ᵐ[μ_X] emb ⁻¹' s := fun γ ↦ by
          have hpull : emb ⁻¹' ((γ +ᵥ ·) ⁻¹' s) =ᵐ[μ_X] emb ⁻¹' s := by
            have h1 : ∀ᵐ y ∂μ, y ∈ (γ +ᵥ ·) ⁻¹' s ↔ y ∈ s := hinv γ
            rwa [ae_map_iff hemb.aemeasurable
              (measurableSet_mem_iff (hs.preimage (measurable_const_vadd γ)) hs)] at h1
          have hae_set : (γ +ᵥ ·) ⁻¹' (emb ⁻¹' s) =ᵐ[μ_X] emb ⁻¹' ((γ +ᵥ ·) ⁻¹' s) :=
            (hae_vadd γ).mono fun x hx ↦ by
              change emb (γ +ᵥ x) = γ +ᵥ emb x at hx
              change (emb (γ +ᵥ x) ∈ s) ↔ (γ +ᵥ emb x ∈ s)
              rw [hx]
          exact hae_set.trans hpull
        rw [eventuallyEmptyOrUniv_iff]
        rcases eventuallyEmptyOrUniv_iff.mp
          (ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq (G := Γ) (μ := μ_X)
            (hemb hs) hinv_X) with h1 | h0
        · left
          exact (ae_map_iff hemb.aemeasurable (p := fun y ↦ y ∈ s) hs).mpr h1
        · right
          exact (ae_map_iff hemb.aemeasurable (p := fun y ↦ y ∉ s) hs.compl).mpr h0 }
  have hmap_fst : μ.map GraphLiftSpace.fst = μ_X := by
    rw [Measure.map_map continuous_fst_graphLift.measurable hemb]
    exact Measure.map_id
  have hmap_snd : μ.map GraphLiftSpace.snd = abelianKroneckerHaar α := by
    rw [Measure.map_map continuous_snd_graphLift.measurable hemb]
    exact hκ.map_eq
  have hπ : IsAbelianKroneckerMap μ α GraphLiftSpace.snd :=
    { measurable := continuous_snd_graphLift.measurable
      map_eq := hmap_snd
      ae_equivariant := fun γ ↦ .of_forall fun _ ↦ rfl
      eigen := fun h hh ⟨ψ, heig⟩ ↦ by
        have hh_aem : AEMeasurable h μ := hh.aestronglyMeasurable.aemeasurable
        let h₁ : Y → ℂ := hh_aem.mk h
        have hh₁m : Measurable h₁ := hh_aem.measurable_mk
        have hh₁eq : h =ᵐ[μ] h₁ := hh_aem.ae_eq_mk
        have heig₁ : ∀ γ : Γ, (fun y ↦ h₁ (γ +ᵥ y)) =ᵐ[μ] fun y ↦ ψ γ * h₁ y := fun γ ↦ by
          have hsh : (fun y ↦ h (γ +ᵥ y)) =ᵐ[μ] fun y ↦ h₁ (γ +ᵥ y) :=
            (measurePreserving_vadd γ μ).quasiMeasurePreserving.ae hh₁eq
          filter_upwards [hsh.symm, heig γ, hh₁eq] with y hy1 hy2 hy3
          rw [hy1, hy2, hy3]
        let h₀ : X → ℂ := fun x ↦ h₁ (emb x)
        have hh₀ : MemLp h₀ 2 μ_X := by
          have hh₁_lp : MemLp h₁ 2 μ := hh.ae_eq hh₁eq
          exact (memLp_map_measure_iff hh₁m.aestronglyMeasurable hemb.aemeasurable).mp hh₁_lp
        have heig₀ : ∀ γ : Γ, (fun x ↦ h₀ (γ +ᵥ x)) =ᵐ[μ_X] fun x ↦ ψ γ * h₀ x := fun γ ↦ by
          have hm_eq : MeasurableSet {y : Y | h₁ (γ +ᵥ y) = ψ γ * h₁ y} :=
            measurableSet_eq_fun (hh₁m.comp (measurable_const_vadd γ)) (measurable_const.mul hh₁m)
          have hae_pull : ∀ᵐ x ∂μ_X, h₁ (γ +ᵥ emb x) = ψ γ * h₁ (emb x) := by
            have he1 : ∀ᵐ y ∂μ, h₁ (γ +ᵥ y) = ψ γ * h₁ y := heig₁ γ
            rwa [ae_map_iff hemb.aemeasurable hm_eq] at he1
          filter_upwards [hae_vadd γ, hae_pull] with x hx1 hx2
          change h₁ (emb (γ +ᵥ x)) = ψ γ * h₁ (emb x)
          rw [hx1]
          exact hx2
        obtain ⟨g, hgm, hg_eq⟩ := hκ.eigen h₀ hh₀ ⟨ψ, heig₀⟩
        have hh₁_g : h₁ =ᵐ[μ] g ∘ GraphLiftSpace.snd := by
          have hm_eq : MeasurableSet {y : Y | h₁ y = g y.snd} :=
            measurableSet_eq_fun hh₁m (hgm.comp continuous_snd_graphLift.measurable)
          exact (ae_map_iff hemb.aemeasurable hm_eq).mpr hg_eq
        exact ⟨g, hgm, hh₁eq.trans hh₁_g⟩ }
  obtain ⟨Φ, hΦ⟩ := AddCommGroup.exists_isFolnerSeq (G := Γ)
  obtain ⟨φ, hφ, hgen_ae⟩ := exists_subseq_ae_isFolnerGeneric μ hΦ
  have hsupp_orb : μ_X.support ⊆ closure (Set.range fun γ : Γ ↦ γ +ᵥ a) :=
    support_subset_closure_orbit_of_folnerGeneric ha
  have hC : ∀ᵐ y ∂μ, y.fst ∈ closure (Set.range fun γ : Γ ↦ γ +ᵥ a) := by
    rw [ae_map_iff hemb.aemeasurable
      (isClosed_closure.measurableSet.preimage continuous_fst_graphLift.measurable)]
    exact Filter.mem_of_superset Measure.support_mem_ae hsupp_orb
  obtain ⟨⟨x₁, z₁⟩, hgen₁, hx₁⟩ := (hgen_ae.and hC).exists
  have happrox : ∀ N : ℕ,
      ∃ h : Γ, ∀ γ ∈ Φ (φ N), dist (γ +ᵥ (h +ᵥ a)) (γ +ᵥ x₁) < 1 / ((N : ℝ) + 1) := by
    intro N
    set U := {x : X | ∀ γ ∈ Φ (φ N), dist (γ +ᵥ x) (γ +ᵥ x₁) < 1 / ((N : ℝ) + 1)}
    have hUo : IsOpen U := by
      have heq : U = ⋂ γ ∈ Φ (φ N), {x : X | dist (γ +ᵥ x) (γ +ᵥ x₁) < 1 / ((N : ℝ) + 1)} := by
        ext x; simp [U]
      rw [heq]
      exact isOpen_biInter_finset fun γ _ ↦
        isOpen_lt ((continuous_const_vadd γ).dist continuous_const) continuous_const
    have hx₁U : x₁ ∈ U := fun _ _ ↦ by simp only [dist_self]; positivity
    obtain ⟨_, hy, h, rfl⟩ := mem_closure_iff.mp hx₁ U hUo hx₁U
    exact ⟨h, hy⟩
  choose h hh using happrox
  obtain ⟨u, ψ, hψ, hu⟩ :=
    CompactSpace.tendsto_subseq (fun N : ℕ ↦ abelianKroneckerHom α (h N))
  let Ψ : ℕ → Finset Γ := fun j ↦ (Φ (φ (ψ j))).image (· + h (ψ j))
  have hΨ_fol : AddCommGroup.IsFolnerSeq Ψ :=
    ((hΦ.comp hφ).comp hψ).image_add_right (fun j ↦ h (ψ j))
  let y₀ : Y := ⟨a, z₁ - u⟩
  have hy₀_gen : IsFolnerGeneric μ Ψ y₀ := by
    rw [isFolnerGeneric_iff]
    intro F
    have hb : Tendsto
        (fun j ↦ folnerSumAvg (Φ (φ (ψ j))) (fun γ ↦ F (γ +ᵥ (⟨x₁, z₁⟩ : Y))))
        atTop (𝓝 (∫ y, F y ∂μ)) :=
      (hgen₁.tendsto F).comp hψ.tendsto_atTop
    let _ : UniformSpace (AbelianKroneckerGroup α) :=
      IsTopologicalAddGroup.rightUniformSpace (AbelianKroneckerGroup α)
    have _ : IsUniformAddGroup (AbelianKroneckerGroup α) := isUniformAddGroup_of_addCommGroup
    let Fprod : C(X × AbelianKroneckerGroup α, ℝ) :=
      F.comp ⟨graphLiftHomeomorph.symm, graphLiftHomeomorph.symm.continuous⟩
    have hFu : UniformContinuous Fprod :=
      CompactSpace.uniformContinuous_of_continuous Fprod.continuous
    have hdiff : Tendsto
        (fun j ↦ folnerSumAvg (Ψ j) (fun γ ↦ F (γ +ᵥ y₀)) -
          folnerSumAvg (Φ (φ (ψ j))) (fun γ ↦ F (γ +ᵥ (⟨x₁, z₁⟩ : Y))))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hT := hFu (Metric.dist_mem_uniformity (half_pos hε))
      rw [uniformity_prod_eq_prod] at hT
      obtain ⟨V₁, hV₁, V₂, hV₂, hV⟩ := Filter.mem_prod_iff.mp (Filter.mem_map.mp hT)
      obtain ⟨δ, hδ, hδV₁⟩ := Metric.mem_uniformity_dist.mp hV₁
      rw [uniformity_eq_comap_nhds_zero, mem_comap] at hV₂
      obtain ⟨U, hU0, hUV₂⟩ := hV₂
      have hev1 : ∀ᶠ j in atTop, 1 / ((ψ j : ℝ) + 1) < δ :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop).eventually (gt_mem_nhds hδ)
      have hev2 : ∀ᶠ j in atTop, abelianKroneckerHom α (h (ψ j)) - u ∈ U := by
        have hsub : Tendsto (fun j ↦ abelianKroneckerHom α (h (ψ j)) - u) atTop (𝓝 0) := by
          simpa using hu.sub_const u
        exact hsub.eventually hU0
      obtain ⟨J, hJ⟩ := (hev1.and hev2).exists_forall_of_atTop
      refine ⟨J, fun j hj ↦ ?_⟩
      obtain ⟨h1, h2⟩ := hJ j hj
      dsimp only [Ψ]
      rw [folnerSumAvg_image_add_right, dist_zero_right, ← folnerSumAvg_sub]
      refine (norm_folnerSumAvg_le_of_le (by positivity : 0 ≤ ε / 2) fun γ hγ ↦ ?_).trans_lt
        (half_lt_self hε)
      have hpair :
          (((γ +ᵥ x₁, z₁ + abelianKroneckerHom α γ) : X × AbelianKroneckerGroup α),
           (((γ + h (ψ j)) +ᵥ a, (z₁ - u) + abelianKroneckerHom α (γ + h (ψ j))) :
             X × AbelianKroneckerGroup α)) ∈
          (fun p : (X × AbelianKroneckerGroup α) × (X × AbelianKroneckerGroup α) ↦
            ((p.1.1, p.2.1), (p.1.2, p.2.2))) ⁻¹' (V₁ ×ˢ V₂) := by
        refine ⟨hδV₁ ?_, hUV₂ ?_⟩
        · rw [add_vadd, dist_comm]
          exact (hh (ψ j) γ hγ).trans h1
        · change ((z₁ - u) + abelianKroneckerHom α (γ + h (ψ j))) -
            (z₁ + abelianKroneckerHom α γ) ∈ U
          rw [map_add]
          convert h2 using 1
          abel
      have hFpair : dist (F (γ +ᵥ (⟨x₁, z₁⟩ : Y))) (F ((γ + h (ψ j)) +ᵥ y₀)) < ε / 2 := by
        change dist (F ⟨γ +ᵥ x₁, z₁ + abelianKroneckerHom α γ⟩)
          (F ⟨(γ + h (ψ j)) +ᵥ a, (z₁ - u) + abelianKroneckerHom α (γ + h (ψ j))⟩) < ε / 2
        exact hV hpair
      rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
      exact hFpair.le
    simpa using hb.add hdiff
  exact ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, μ, α, GraphLiftSpace.snd, GraphLiftSpace.fst, Ψ, y₀, hprob, herg,
    continuous_fst_graphLift, fun _ _ ↦ rfl, hmap_fst, rfl, continuous_snd_graphLift,
    fun _ _ ↦ rfl, hπ, hΨ_fol, hy₀_gen⟩

end ContinuousKroneckerLift

/-! ### 4. Dilated Koopman Eigenfunctions and Weighted Wiener $L^2$ Decay -/

section DilatedWiener

private structure DilatedInt (m : ℕ) (Y : Type*) where
  val : Y

private instance instMeasurableSpaceDilatedInt {m : ℕ} {Y : Type*} [MeasurableSpace Y] :
    MeasurableSpace (DilatedInt m Y) :=
  MeasurableSpace.comap DilatedInt.val inferInstance

private def dilatedIntMeasurableEquiv (m : ℕ) (Y : Type*) [MeasurableSpace Y] :
    Y ≃ᵐ DilatedInt m Y where
  toFun y := ⟨y⟩
  invFun p := p.val
  left_inv _ := rfl
  right_inv p := by cases p; rfl
  measurable_toFun := by rintro _ ⟨t, ht, rfl⟩; exact ht
  measurable_invFun := comap_measurable DilatedInt.val

private instance instAddActionDilatedInt {m : ℕ} {Y : Type*} [AddAction ℤ Y] :
    AddAction ℤ (DilatedInt m Y) where
  vadd γ p := ⟨((m : ℤ) * γ) +ᵥ p.val⟩
  zero_vadd p := by
    cases p
    change DilatedInt.mk _ = _
    rw [mul_zero, zero_vadd]
  add_vadd γ₁ γ₂ p := by
    rcases p with ⟨y⟩
    change DilatedInt.mk (((m : ℤ) * (γ₁ + γ₂)) +ᵥ y) =
      DilatedInt.mk (((m : ℤ) * γ₁) +ᵥ (((m : ℤ) * γ₂) +ᵥ y))
    rw [mul_add, add_vadd]

private instance instMeasurableConstVAddDilatedInt {m : ℕ} {Y : Type*} [MeasurableSpace Y]
    [AddAction ℤ Y] [MeasurableConstVAdd ℤ Y] :
    MeasurableConstVAdd ℤ (DilatedInt m Y) :=
  ⟨fun γ ↦ by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, ht.preimage (measurable_const_vadd ((m : ℤ) * γ)), rfl⟩⟩

private lemma integrable_sum_finset {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (S : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ S, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ S, f i x) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a T)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} (S : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ S, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ S, f i x) ∂μ = ∑ i ∈ S, ∫ x, f i x ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a T))
      (integrable_sum_finset T fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma tendsto_double_folnerSumAvg {Γ : Type*} [AddCommGroup Γ] {c : Γ → ℝ}
    (hc0 : ∀ β, 0 ≤ c β)
    (hc : ∀ Θ : ℕ → Finset Γ, AddCommGroup.IsFolnerSeq Θ →
      Tendsto (fun M ↦ folnerSumAvg (Θ M) c) atTop (𝓝 0))
    {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ) :
    Tendsto (fun N ↦ folnerSumAvg (Φ N) (fun γ ↦ folnerSumAvg (Φ N) (fun δ ↦ c (γ - δ))))
      atTop (𝓝 0) := by
  have hmax : ∀ N, ∃ δ ∈ Φ N, ∀ δ' ∈ Φ N,
      folnerSumAvg (Φ N) (fun γ ↦ c (γ - δ')) ≤ folnerSumAvg (Φ N) (fun γ ↦ c (γ - δ)) :=
    fun N ↦ Finset.exists_max_image _ _ (hΦ.nonempty N)
  choose δ _ hδmax using hmax
  refine squeeze_zero
    (fun _ ↦ folnerSumAvg_nonneg fun _ _ ↦ folnerSumAvg_nonneg fun _ _ ↦ hc0 _)
    (fun N ↦ ?_) (hc _ (hΦ.map_addRight fun N ↦ -δ N))
  have hcomm : folnerSumAvg (Φ N) (fun γ ↦ folnerSumAvg (Φ N) (fun δ' ↦ c (γ - δ'))) =
      folnerSumAvg (Φ N) (fun δ' ↦ folnerSumAvg (Φ N) (fun γ ↦ c (γ - δ'))) := by
    simp only [folnerSumAvg_def, ← Finset.smul_sum]
    rw [Finset.sum_comm]
  have hsub : folnerSumAvg (Φ N) (fun γ ↦ c (γ - δ N)) =
      folnerSumAvg ((Φ N).map (Equiv.addRight (-δ N)).toEmbedding) c := by
    simp [folnerSumAvg_def, sub_eq_add_neg]
  rw [hcomm, ← hsub]
  exact (folnerSumAvg_mono fun δ' hδ' ↦ hδmax N δ' hδ').trans_eq
    (folnerSumAvg_const (hΦ.nonempty N) _)

private lemma root_of_unity_sum {m : ℕ} (hm : 1 ≤ m) {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) :
    ∃ ζ : ℕ → ℂ, (∀ r, ‖ζ r‖ = 1) ∧ (∀ r, ζ r ^ m = z₀) ∧
      ∀ j ∈ Finset.range m,
        ((m : ℂ)⁻¹) * (∑ r ∈ Finset.range m, (ζ r)⁻¹ ^ j) = if j = 0 then 1 else 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hmC_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hz₀]; exact one_ne_zero)
  let ζ₀ : ℂ := Complex.exp (Complex.log z₀ / (m : ℂ))
  let ω : ℂ := Complex.exp ((2 * Real.pi / (m : ℝ) : ℝ) * Complex.I)
  let ζ : ℕ → ℂ := fun r ↦ ζ₀ * ω ^ r
  have hζ₀_pow_m : ζ₀ ^ m = z₀ := by
    dsimp only [ζ₀]
    rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ hmC_ne, Complex.exp_log hz₀_ne]
  have hζ₀_norm : ‖ζ₀‖ = 1 := by
    have hpow : ‖ζ₀‖ ^ m = 1 := by rw [← norm_pow, hζ₀_pow_m, hz₀]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega : m ≠ 0)).mp hpow
  have hω_norm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hω_pow_m : ω ^ m = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_natCast_mul]
    have harg : (m : ℂ) * (((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I) =
        2 * Real.pi * Complex.I := by
      push_cast
      field_simp [hmC_ne]
    rw [harg, Complex.exp_two_pi_mul_I]
  refine ⟨ζ, fun r ↦ by simp [ζ, hζ₀_norm, hω_norm], fun r ↦ ?_, fun j hj ↦ ?_⟩
  · dsimp only [ζ]
    rw [mul_pow, ← pow_mul, mul_comm r m, pow_mul, hω_pow_m, one_pow, mul_one, hζ₀_pow_m]
  · rw [Finset.mem_range] at hj
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [hmC_ne]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0]
      have hωj_ne : (ω⁻¹) ^ j ≠ 1 := by
        intro heq1
        have hωj : ω ^ j = 1 := by
          have h1 : (ω ^ j)⁻¹ = 1 := by rwa [inv_pow] at heq1
          exact inv_eq_one.mp h1
        dsimp only [ω] at hωj
        rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff] at hωj
        obtain ⟨n, hn⟩ := hωj
        have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hdiv : ((j : ℂ) / (m : ℂ)) * (2 * Real.pi * Complex.I) =
            (n : ℂ) * (2 * Real.pi * Complex.I) := by
          convert hn using 1
          push_cast
          ring
        have hjm : (j : ℂ) / (m : ℂ) = (n : ℂ) := mul_right_cancel₀ hpi_ne hdiv
        have hmulC : (j : ℂ) = (n : ℂ) * (m : ℂ) := by
          have := congrArg (· * (m : ℂ)) hjm
          rwa [div_mul_cancel₀ _ hmC_ne] at this
        have hint : (j : ℤ) = n * (m : ℤ) := by exact_mod_cast hmulC
        have hjpos : (0 : ℤ) < (j : ℤ) := by omega
        have hn_pos : 1 ≤ n := by nlinarith
        nlinarith
      have hterm : ∀ r : ℕ, (ζ r)⁻¹ ^ j = (ζ₀⁻¹ ^ j) * ((ω⁻¹ ^ j) ^ r) := fun r ↦ by
        simp only [ζ, mul_inv, mul_pow, inv_pow, ← pow_mul, mul_comm r j]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [geom_sum_eq hωj_ne]
      have hnum : (ω⁻¹ ^ j) ^ m - 1 = 0 := by
        rw [← pow_mul, mul_comm j m, pow_mul, inv_pow, hω_pow_m, inv_one, one_pow, sub_self]
      rw [hnum, zero_div, mul_zero, mul_zero]

private lemma memLp_conj {α' : Type*} [MeasurableSpace α'] {ν' : Measure α'} {f : α' → ℂ}
    (hf : MemLp f 2 ν') : MemLp (fun x ↦ conj (f x)) 2 ν' :=
  Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf

/-- **Dilated Wiener $L^2$ correlation decay**: on a Borel `ℤ`-system `(Y, μ)` with continuous
shifts and `IsAbelianKroneckerMap μ α π`, if `1 ≤ m` and `v : Y → ℝ` is bounded measurable and
orthogonal to all square-integrable Kronecker observables `g ∘ π`, then for any Følner sequence `Φ`
in `ℤ` and any weights `c : ℕ → ℤ → ℝ` bounded by `1`, the $m$-dilated Følner averages
`folnerSumAvg (Φ N) (fun γ ↦ c N γ * v (((m : ℤ) * γ) +ᵥ y))` converge to `0` in `L²(μ)`. -/
theorem tendsto_l2_dilated_folnerSumAvg_zero {Y : Type*}
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [AddAction ℤ Y]
    [ContinuousConstVAdd ℤ Y] {μ : Measure Y} [IsProbabilityMeasure μ] [VAddInvariantMeasure ℤ Y μ]
    {α : ℤ →+ CountableTorus} {π : Y → AbelianKroneckerGroup α}
    (hπ : IsAbelianKroneckerMap μ α π) {m : ℕ} (hm : 1 ≤ m)
    {v : Y → ℝ} (hv_meas : Measurable v) (hv_bdd : ∃ C : ℝ, ∀ y : Y, |v y| ≤ C)
    (hortho : ∀ g : AbelianKroneckerGroup α → ℂ, Measurable g → MemLp (g ∘ π) 2 μ →
      ∫ y, (v y : ℂ) * conj (g (π y)) ∂μ = 0)
    {Φ : ℕ → Finset ℤ} (hΦ : AddCommGroup.IsFolnerSeq Φ)
    (c : ℕ → ℤ → ℝ) (hc : ∀ N γ, |c N γ| ≤ 1) :
    Tendsto
      (fun N ↦ ∫ y, (folnerSumAvg (Φ N) (fun γ ↦ c N γ * v (((m : ℤ) * γ) +ᵥ y))) ^ 2 ∂μ)
      atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀⟩ := hv_bdd
  set C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right C₀ 0
  have hvC_bdd : ∀ y : Y, |v y| ≤ C := fun y ↦ (hC₀ y).trans (le_max_left C₀ 0)
  let eD := dilatedIntMeasurableEquiv m Y
  let μD : Measure (DilatedInt m Y) := μ.map eD
  have hmp_to : MeasurePreserving eD μ μD := ⟨eD.measurable, rfl⟩
  have hprobD : IsProbabilityMeasure μD :=
    ⟨by rw [Measure.map_apply eD.measurable .univ, Set.preimage_univ, measure_univ]⟩
  have hvaddD : VAddInvariantMeasure ℤ (DilatedInt m Y) μD := ⟨fun γ s hs ↦ by
    rw [Measure.map_apply eD.measurable (hs.preimage (measurable_const_vadd γ)),
      Measure.map_apply eD.measurable hs]
    change μ ((fun x ↦ ((m : ℤ) * γ) +ᵥ x) ⁻¹' (eD ⁻¹' s)) = μ (eD ⁻¹' s)
    exact VAddInvariantMeasure.measure_preimage_vadd (μ := μ) ((m : ℤ) * γ) (eD.measurable hs)⟩
  let vD : DilatedInt m Y → ℂ := fun p ↦ (v (eD.symm p) : ℂ)
  have hvD_meas : Measurable vD :=
    Complex.continuous_ofReal.measurable.comp (hv_meas.comp eD.symm.measurable)
  have hvD_lp : MemLp vD 2 μD :=
    MemLp.of_bound hvD_meas.aestronglyMeasurable C (.of_forall fun p ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hvC_bdd (eD.symm p))
  have hv_lp : MemLp (fun y : Y ↦ (v y : ℂ)) 2 μ :=
    MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hv_meas).aestronglyMeasurable C
      (.of_forall fun y ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact hvC_bdd y)
  have horthoD : ∀ hD : DilatedInt m Y → ℂ, MemLp hD 2 μD →
      IsGroupEigenfunction (Γ := ℤ) μD hD → ∫ p, vD p * conj (hD p) ∂μD = 0 := by
    intro hD hhD ⟨ψ, hψ⟩
    let h : Y → ℂ := fun y ↦ hD (eD y)
    have hh_lp : MemLp h 2 μ := hhD.comp_measurePreserving hmp_to
    have hint_pull : ∫ p, vD p * conj (hD p) ∂μD = ∫ y, (v y : ℂ) * conj (h y) ∂μ := by
      have hf_int : Integrable (fun p ↦ vD p * conj (hD p)) μD :=
        hvD_lp.integrable_mul (memLp_conj hhD)
      rw [integral_map eD.measurable.aemeasurable hf_int.aestronglyMeasurable]
      rfl
    rw [hint_pull]
    let hLp : Lp ℂ 2 μ := hh_lp.toLp h
    by_cases hh0 : hLp = 0
    · have hae0 : h =ᵐ[μ] 0 := by
        have hc := hh_lp.coeFn_toLp
        change (hLp : Y → ℂ) =ᵐ[μ] h at hc
        filter_upwards [hc.symm, Lp.coeFn_zero ℂ 2 μ] with y hy hz
        rw [hy, hh0, hz]
      refine integral_eq_zero_of_ae (hae0.mono fun y hy ↦ ?_)
      change (v y : ℂ) * conj (h y) = 0
      rw [hy, Pi.zero_apply, map_zero, mul_zero]
    · have heig_m : (fun y ↦ h ((m : ℤ) +ᵥ y)) =ᵐ[μ] fun y ↦ ψ 1 * h y := by
        have hpull := hmp_to.quasiMeasurePreserving.ae (hψ 1)
        refine hpull.mono fun y hy ↦ ?_
        change hD (eD (((m : ℤ) * 1) +ᵥ y)) = ψ 1 * hD (eD y) at hy
        rwa [mul_one] at hy
      have hnorm_ψ1 : ‖ψ 1‖ = 1 := by
        let U_m : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
          Lp.compMeasurePreservingₗᵢ ℂ ((m : ℤ) +ᵥ ·) (measurePreserving_vadd (m : ℤ) μ)
        have hU_eq : U_m hLp = ψ 1 • hLp := by
          rw [Lp.ext_iff]
          filter_upwards [Lp.coeFn_compMeasurePreserving hLp (measurePreserving_vadd (m : ℤ) μ),
            (measurePreserving_vadd (m : ℤ) μ).quasiMeasurePreserving.ae hh_lp.coeFn_toLp,
            heig_m, Lp.coeFn_smul (ψ 1) hLp, hh_lp.coeFn_toLp] with y h1 h2 h3 h4 h5
          have h2' : hLp ((m : ℤ) +ᵥ y) = h ((m : ℤ) +ᵥ y) := h2
          change (Lp.compMeasurePreserving ((m : ℤ) +ᵥ ·)
            (measurePreserving_vadd (m : ℤ) μ) hLp : Y → ℂ) y = _
          rw [h1, Function.comp_apply, h2', h3, h4, Pi.smul_apply, h5, smul_eq_mul]
        have hn := ((U_m.norm_map hLp).symm.trans (congrArg Norm.norm hU_eq)).trans
          (norm_smul (ψ 1) hLp)
        exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hh0) (by linarith)
      obtain ⟨ζ, hζ_norm, hζ_pow, hζ_sum⟩ := root_of_unity_sum hm hnorm_ψ1
      let hr : ℕ → Y → ℂ := fun r y ↦
        ((m : ℂ)⁻¹) * ∑ j ∈ Finset.range m, (ζ r)⁻¹ ^ j * h ((j : ℤ) +ᵥ y)
      have hhr_sum : ∀ y : Y, ∑ r ∈ Finset.range m, hr r y = h y := fun y ↦ by
        simp only [hr, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
        have hterm : ∀ j ∈ Finset.range m,
            ((m : ℂ)⁻¹) * (∑ r ∈ Finset.range m, (ζ r)⁻¹ ^ j) * h ((j : ℤ) +ᵥ y) =
              if j = 0 then h y else 0 := by
          intro j hj
          rw [hζ_sum j hj]
          split_ifs with hj0
          · subst hj0; simp [zero_vadd]
          · simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range m) 0]
        simp [Nat.pos_of_ne_zero (by omega : m ≠ 0)]
      have hhr_lp : ∀ r : ℕ, MemLp (hr r) 2 μ := fun r ↦ by
        have hsum_lp : ∀ S : Finset ℕ,
            MemLp (fun y ↦ ∑ j ∈ S, (ζ r)⁻¹ ^ j * h ((j : ℤ) +ᵥ y)) 2 μ := by
          intro S
          classical
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih =>
            simp only [Finset.sum_insert ha]
            exact ((hh_lp.comp_measurePreserving (measurePreserving_vadd (a : ℤ) μ)).const_mul
              ((ζ r)⁻¹ ^ a)).add ih
        exact (hsum_lp (Finset.range m)).const_mul _
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
      have hhr_eig1 : ∀ r : ℕ, (fun y ↦ hr r ((1 : ℤ) +ᵥ y)) =ᵐ[μ] fun y ↦ ζ r * hr r y := by
        intro r
        have hζ_ne : ζ r ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_norm r]; exact one_ne_zero)
        refine heig_m.mono fun y hy ↦ ?_
        dsimp only [hr]
        have hlhs : ∑ j ∈ Finset.range (k + 1), (ζ r)⁻¹ ^ j * h ((j : ℤ) +ᵥ ((1 : ℤ) +ᵥ y)) =
            (∑ j ∈ Finset.range k, (ζ r)⁻¹ ^ j * h (((j + 1 : ℕ) : ℤ) +ᵥ y)) +
              (ζ r)⁻¹ ^ k * (ψ 1 * h y) := by
          rw [Finset.sum_range_succ]
          congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← add_vadd, Nat.cast_add, Nat.cast_one, add_comm (j : ℤ) 1]
          · dsimp only at hy
            rw [← add_vadd, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, hy]
        have hrhs : ζ r * (∑ j ∈ Finset.range (k + 1), (ζ r)⁻¹ ^ j * h ((j : ℤ) +ᵥ y)) =
            (∑ j ∈ Finset.range k, (ζ r)⁻¹ ^ j * h (((j + 1 : ℕ) : ℤ) +ᵥ y)) +
              ζ r * h y := by
          rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hζ_ne, one_mul]
          · simp [zero_vadd]
        have hpow_eq : (ζ r)⁻¹ ^ k * (ψ 1 * h y) = ζ r * h y := by
          rw [← hζ_pow r, pow_succ, ← mul_assoc, ← mul_assoc, inv_pow,
            inv_mul_cancel₀ (pow_ne_zero k hζ_ne), one_mul]
        rw [hlhs, hpow_eq, ← hrhs]
        ring
      have hhr_eig : ∀ r : ℕ, IsGroupEigenfunction (Γ := ℤ) μ (hr r) := by
        intro r
        have hζ_ne : ζ r ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_norm r]; exact one_ne_zero)
        have hnat : ∀ n : ℕ, (fun y ↦ hr r ((n : ℤ) +ᵥ y)) =ᵐ[μ] fun y ↦ (ζ r ^ n) * hr r y := by
          intro n
          induction n with
          | zero => exact .of_forall fun y ↦ by simp [zero_vadd]
          | succ n ih =>
            have hsh := (measurePreserving_vadd (1 : ℤ) μ).quasiMeasurePreserving.ae ih
            filter_upwards [hsh, hhr_eig1 r] with y hy1 hy2
            have hadd : (((n + 1 : ℕ) : ℤ) +ᵥ y) = (n : ℤ) +ᵥ ((1 : ℤ) +ᵥ y) := by
              rw [← add_vadd, Nat.cast_add, Nat.cast_one]
            change hr r ((n : ℤ) +ᵥ ((1 : ℤ) +ᵥ y)) = ζ r ^ n * hr r ((1 : ℤ) +ᵥ y) at hy1
            change hr r ((1 : ℤ) +ᵥ y) = ζ r * hr r y at hy2
            change hr r (((n + 1 : ℕ) : ℤ) +ᵥ y) = ζ r ^ (n + 1) * hr r y
            rw [hadd, hy1, hy2, pow_succ]
            ring
        refine ⟨fun γ ↦ ζ r ^ γ, fun γ ↦ ?_⟩
        rcases Int.eq_nat_or_neg γ with ⟨n, rfl | rfl⟩
        · simpa [zpow_natCast] using hnat n
        · have hpull := (measurePreserving_vadd (-(n : ℤ)) μ).quasiMeasurePreserving.ae (hnat n)
          refine hpull.mono fun y hy ↦ ?_
          have hcancel : (n : ℤ) +ᵥ (-(n : ℤ) +ᵥ y) = y := by
            rw [← add_vadd, add_neg_cancel, zero_vadd]
          change hr r ((n : ℤ) +ᵥ (-(n : ℤ) +ᵥ y)) = ζ r ^ n * hr r (-(n : ℤ) +ᵥ y) at hy
          change hr r (-(n : ℤ) +ᵥ y) = ζ r ^ (-(n : ℤ)) * hr r y
          rw [hcancel] at hy
          rw [zpow_neg, zpow_natCast, hy]
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hζ_ne), one_mul]
      have hhr_ortho : ∀ r : ℕ, ∫ y, (v y : ℂ) * conj (hr r y) ∂μ = 0 := by
        intro r
        obtain ⟨g, hgm, hg_ae⟩ := hπ.eigen (hr r) (hhr_lp r) (hhr_eig r)
        have hg_lp : MemLp (g ∘ π) 2 μ := (hhr_lp r).ae_eq hg_ae
        have heq_int : ∫ y, (v y : ℂ) * conj (hr r y) ∂μ =
            ∫ y, (v y : ℂ) * conj (g (π y)) ∂μ :=
          integral_congr_ae (hg_ae.mono fun y hy ↦ by simp [Function.comp_apply, hy])
        rw [heq_int]
        exact hortho g hgm hg_lp
      have hsum_eq : (fun y ↦ (v y : ℂ) * conj (h y)) =
          fun y ↦ ∑ r ∈ Finset.range (k + 1), (v y : ℂ) * conj (hr r y) := by
        funext y
        rw [← hhr_sum y, map_sum, Finset.mul_sum]
      rw [hsum_eq, integral_sum_finset (Finset.range (k + 1))
        (f := fun r y ↦ (v y : ℂ) * conj (hr r y))
        fun r _ ↦ hv_lp.integrable_mul (memLp_conj (hhr_lp r))]
      simp [hhr_ortho]
  have hdbl := tendsto_double_folnerSumAvg
    (c := fun β : ℤ ↦ ‖∫ p, vD (β +ᵥ p) * conj (vD p) ∂μD‖)
    (fun _ ↦ norm_nonneg _)
    (fun _ hΘ ↦ tendsto_folnerAvg_norm_inner_eq_zero_of_ortho_eigenfunction μD hvD_lp horthoD hΘ)
    hΦ
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun N ↦ ?_) hdbl
  have hprod_int : ∀ γ δ : ℤ,
      Integrable (fun y : Y ↦ (c N γ * c N δ) *
        (v (((m : ℤ) * γ) +ᵥ y) * v (((m : ℤ) * δ) +ᵥ y))) μ := fun γ δ ↦ by
    refine Integrable.const_mul ?_ _
    exact Integrable.of_bound
      ((hv_meas.comp (measurable_const_vadd _)).mul
        (hv_meas.comp (measurable_const_vadd _))).aestronglyMeasurable (C * C)
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hvC_bdd _) (hvC_bdd _) (abs_nonneg _) hC_nn)
  have hrewrite : ∀ y : Y,
      (folnerSumAvg (Φ N) (fun γ ↦ c N γ * v (((m : ℤ) * γ) +ᵥ y))) ^ 2 =
        (((Φ N).card : ℝ)⁻¹) ^ 2 *
          ∑ γ ∈ Φ N, ∑ δ ∈ Φ N,
            (c N γ * c N δ) * (v (((m : ℤ) * γ) +ᵥ y) * v (((m : ℤ) * δ) +ᵥ y)) := by
    intro y
    rw [folnerSumAvg_def, smul_eq_mul, mul_pow, sq (∑ γ ∈ Φ N, _), Finset.sum_mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hrewrite]
  rw [integral_const_mul, integral_sum_finset (Φ N)
    (f := fun γ y ↦ ∑ δ ∈ Φ N,
      (c N γ * c N δ) * (v (((m : ℤ) * γ) +ᵥ y) * v (((m : ℤ) * δ) +ᵥ y)))
    fun γ _ ↦ integrable_sum_finset (Φ N)
      (f := fun δ y ↦ (c N γ * c N δ) * (v (((m : ℤ) * γ) +ᵥ y) * v (((m : ℤ) * δ) +ᵥ y)))
      fun δ _ ↦ hprod_int γ δ]
  have hterm_le : ∀ γ ∈ Φ N, ∀ δ ∈ Φ N,
      ∫ y, (c N γ * c N δ) * (v (((m : ℤ) * γ) +ᵥ y) * v (((m : ℤ) * δ) +ᵥ y)) ∂μ ≤
        ‖∫ p, vD ((γ - δ) +ᵥ p) * conj (vD p) ∂μD‖ := by
    intro γ _ δ _
    rw [integral_const_mul]
    have hcorr : ∫ p, vD ((γ - δ) +ᵥ p) * conj (vD p) ∂μD =
        ((∫ y, v (((m : ℤ) * γ) +ᵥ y) * v (((m : ℤ) * δ) +ᵥ y) ∂μ : ℝ) : ℂ) := by
      have hf_int : Integrable (fun p ↦ vD ((γ - δ) +ᵥ p) * conj (vD p)) μD :=
        (hvD_lp.comp_measurePreserving (measurePreserving_vadd (γ - δ) μD)).integrable_mul
          (memLp_conj hvD_lp)
      rw [integral_map eD.measurable.aemeasurable hf_int.aestronglyMeasurable]
      have hsh : ∫ y, v (((m : ℤ) * (γ - δ)) +ᵥ (((m : ℤ) * δ) +ᵥ y)) *
          v (((m : ℤ) * δ) +ᵥ y) ∂μ =
          ∫ y, v (((m : ℤ) * (γ - δ)) +ᵥ y) * v y ∂μ :=
        integral_vadd_eq_self (μ := μ)
          (fun y ↦ v (((m : ℤ) * (γ - δ)) +ᵥ y) * v y) (g := (m : ℤ) * δ)
      have hadd : ∀ y : Y, (((m : ℤ) * (γ - δ)) +ᵥ (((m : ℤ) * δ) +ᵥ y)) =
          ((m : ℤ) * γ) +ᵥ y := fun y ↦ by
        rw [← add_vadd]
        congr 1
        ring
      simp_rw [hadd] at hsh
      rw [hsh, ← integral_complex_ofReal]
      congr 1; funext y
      change (v (((m : ℤ) * (γ - δ)) +ᵥ y) : ℂ) * conj (v y : ℂ) =
        ((v (((m : ℤ) * (γ - δ)) +ᵥ y) * v y : ℝ) : ℂ)
      simp [Complex.conj_ofReal]
    rw [hcorr, Complex.norm_real, Real.norm_eq_abs]
    have hc1 : |c N γ * c N δ| ≤ 1 := by
      rw [abs_mul]
      nlinarith [hc N γ, hc N δ, abs_nonneg (c N γ), abs_nonneg (c N δ)]
    calc (c N γ * c N δ) * ∫ y, v (((m : ℤ) * γ) +ᵥ y) * v (((m : ℤ) * δ) +ᵥ y) ∂μ
        ≤ |(c N γ * c N δ) * ∫ y, v (((m : ℤ) * γ) +ᵥ y) * v (((m : ℤ) * δ) +ᵥ y) ∂μ| :=
          le_abs_self _
      _ = |c N γ * c N δ| * |∫ y, v (((m : ℤ) * γ) +ᵥ y) * v (((m : ℤ) * δ) +ᵥ y) ∂μ| :=
          abs_mul _ _
      _ ≤ 1 * |∫ y, v (((m : ℤ) * γ) +ᵥ y) * v (((m : ℤ) * δ) +ᵥ y) ∂μ| :=
          mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
      _ = |∫ y, v (((m : ℤ) * γ) +ᵥ y) * v (((m : ℤ) * δ) +ᵥ y) ∂μ| := one_mul _
  calc (((Φ N).card : ℝ)⁻¹) ^ 2 *
        ∑ γ ∈ Φ N, ∫ y, ∑ δ ∈ Φ N,
          (c N γ * c N δ) * (v (((m : ℤ) * γ) +ᵥ y) * v (((m : ℤ) * δ) +ᵥ y)) ∂μ
      ≤ (((Φ N).card : ℝ)⁻¹) ^ 2 *
          ∑ γ ∈ Φ N, ∑ δ ∈ Φ N, ‖∫ p, vD ((γ - δ) +ᵥ p) * conj (vD p) ∂μD‖ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun γ hγ ↦ ?_) (sq_nonneg _)
        rw [integral_sum_finset (Φ N)
          (f := fun δ y ↦ (c N γ * c N δ) * (v (((m : ℤ) * γ) +ᵥ y) * v (((m : ℤ) * δ) +ᵥ y)))
          fun δ _ ↦ hprod_int γ δ]
        exact Finset.sum_le_sum fun δ hδ ↦ hterm_le γ hγ δ hδ
    _ = folnerSumAvg (Φ N)
          (fun γ ↦ folnerSumAvg (Φ N)
            (fun δ ↦ ‖∫ p, vD ((γ - δ) +ᵥ p) * conj (vD p) ∂μD‖)) := by
        simp only [folnerSumAvg_def, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end DilatedWiener

/-! ### 5. Følner Cardinality, Diagonal Subsequences, and Stone--Weierstrass Product Extension -/

section SubseqAndProductExtension

/-- Every Følner sequence in `ℤ` has cardinality tending to `+∞`. -/
theorem tendsto_folnerSeq_int_card_atTop {Φ : ℕ → Finset ℤ}
    (hΦ : AddCommGroup.IsFolnerSeq Φ) :
    Tendsto (fun k ↦ (Φ k).card) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  have hfol := (AddCommGroup.isFolnerSeq_iff_card_inter_image.mp hΦ).2 1
  have h1 : Tendsto
      (fun k ↦ 1 - (((Φ k ∩ (Φ k).image ((1 : ℤ) + ·)).card : ℝ) / ((Φ k).card : ℝ)))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hfol
  have hev := h1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / ((M : ℝ) + 1)))
  obtain ⟨K, hK⟩ := hev.exists_forall_of_atTop
  refine ⟨K, fun k hk ↦ ?_⟩
  have hlt := hK k hk
  have hne := hΦ.nonempty k
  have hnot_mem : (Φ k).min' hne ∉ (Φ k).image ((1 : ℤ) + ·) := by
    rw [Finset.mem_image]
    rintro ⟨y, hy, heq⟩
    have hmin : (Φ k).min' hne ≤ y := (Φ k).min'_le y hy
    omega
  have hinter_lt : (Φ k ∩ (Φ k).image ((1 : ℤ) + ·)).card < (Φ k).card := by
    refine Finset.card_lt_card ⟨Finset.inter_subset_left, fun hsub ↦ hnot_mem ?_⟩
    exact (Finset.mem_inter.mp (hsub ((Φ k).min'_mem hne))).2
  have hpos : (0 : ℝ) < ((Φ k).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hrec : 1 / ((Φ k).card : ℝ) ≤
      1 - (((Φ k ∩ (Φ k).image ((1 : ℤ) + ·)).card : ℝ) / ((Φ k).card : ℝ)) := by
    have hle1 : ((Φ k ∩ (Φ k).image ((1 : ℤ) + ·)).card : ℝ) + 1 ≤ ((Φ k).card : ℝ) := by
      exact_mod_cast hinter_lt
    rw [one_sub_div hpos.ne']
    exact div_le_div_of_nonneg_right (by linarith) hpos.le
  have hinv_lt : 1 / ((Φ k).card : ℝ) < 1 / ((M : ℝ) + 1) := hrec.trans_lt hlt
  have hM_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hcard_gt : (M : ℝ) + 1 < ((Φ k).card : ℝ) :=
    (one_div_lt_one_div hpos hM_pos).mp hinv_lt
  have hnat : M < (Φ k).card := by
    by_contra! hle
    have hcast : ((Φ k).card : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hle
    linarith
  exact hnat.le

/-- **Diagonal $L^2$-to-almost-everywhere subsequence extraction**: given countably many
real-valued measurable sequences `b k N` converging to `0` in `L²(μ)`, there exists a strictly
increasing subsequence `φ` along which `b k (φ j) y → 0` for `μ`-a.e. `y` and all `k : ℕ`. -/
theorem exists_subseq_ae_tendsto_zero_real {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (b : ℕ → ℕ → Y → ℝ) (hm : ∀ k N, Measurable (b k N))
    (hint : ∀ k N, Integrable (fun y ↦ (b k N y) ^ 2) μ)
    (hb : ∀ k, Tendsto (fun N ↦ ∫ y, (b k N y) ^ 2 ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ y ∂μ, ∀ k, Tendsto (fun j ↦ b k (φ j) y) atTop (𝓝 0) := by
  set c : ℕ → ℕ → ℝ := fun k N ↦ ∫ y, (b k N y) ^ 2 ∂μ with hc
  have hN : ∀ j, ∃ N₀, ∀ N ≥ N₀, ∀ k ∈ Finset.range (j + 1), c k N < (1 / 2 : ℝ) ^ j := by
    intro j
    have hev : ∀ᶠ N in atTop, ∀ k ∈ Finset.range (j + 1), c k N < (1 / 2 : ℝ) ^ j := by
      rw [eventually_all_finset]
      intro k _
      exact (hb k).eventually (gt_mem_nhds (by positivity))
    exact hev.exists_forall_of_atTop
  choose N₀ hN₀ using hN
  set φ : ℕ → ℕ := fun j ↦ Nat.rec (N₀ 0) (fun j acc ↦ max (acc + 1) (N₀ (j + 1))) j
  have hφs : ∀ j, φ (j + 1) = max (φ j + 1) (N₀ (j + 1)) := fun _ ↦ rfl
  have hφmono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦ by
    rw [hφs]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hφN : ∀ j, N₀ j ≤ φ j := by
    intro j
    cases j with
    | zero => exact le_rfl
    | succ j => rw [hφs]; exact le_max_right _ _
  refine ⟨φ, hφmono, ?_⟩
  rw [ae_all_iff]
  intro k
  have hsum : ∑' j, ENNReal.ofReal (c k (φ j)) ≠ ⊤ := by
    have hle : ∀ j, ENNReal.ofReal (c k (φ j)) ≤
        (if j < k then ENNReal.ofReal (c k (φ j)) else 0) + (2⁻¹ : ℝ≥0∞) ^ j := by
      intro j
      split_ifs with hj
      · exact le_self_add
      · rw [zero_add]
        have hlt := hN₀ j (φ j) (hφN j) k (Finset.mem_range.mpr (by omega))
        have heq : ENNReal.ofReal ((1 / 2 : ℝ) ^ j) = (2⁻¹ : ℝ≥0∞) ^ j := by
          rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos]
          simp
        rw [← heq]
        exact ENNReal.ofReal_le_ofReal hlt.le
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [tsum_add, ENNReal.tsum_geometric]
    refine ENNReal.add_ne_top.mpr ⟨?_, by simp⟩
    rw [tsum_eq_sum (s := Finset.range k) fun j hj ↦ by
      simp only [Finset.mem_range] at hj; simp [hj]]
    exact ENNReal.sum_ne_top.mpr fun j _ ↦ by split_ifs <;> simp
  have hlint : ∫⁻ y, ∑' j, ENNReal.ofReal ((b k (φ j) y) ^ 2) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum (f := fun j y ↦ ENNReal.ofReal ((b k (φ j) y) ^ 2)) fun j ↦
      (ENNReal.measurable_ofReal.comp ((hm k (φ j)).pow_const 2)).aemeasurable]
    convert hsum using 1
    refine tsum_congr fun j ↦ ?_
    rw [hc, ofReal_integral_eq_lintegral_ofReal (hint k (φ j))
      (.of_forall fun _ ↦ sq_nonneg _)]
  filter_upwards [ae_lt_top' (Measurable.aemeasurable (Measurable.tsum fun j ↦
    ENNReal.measurable_ofReal.comp ((hm k (φ j)).pow_const 2))) hlint] with y hy
  have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy.ne
  have h2 : Tendsto (fun j ↦ (b k (φ j) y) ^ 2) atTop (𝓝 0) := by
    have hto := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    rw [ENNReal.toReal_zero] at hto
    exact hto.congr fun j ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at hsq
  exact hsq.congr fun j ↦ by
    dsimp only [Function.comp_apply]
    rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

private def tensorCont (Y : Type*) [TopologicalSpace Y] (f g : C(Y, ℝ)) : C(Y × Y, ℝ) :=
  f.comp ⟨Prod.fst, continuous_fst⟩ * g.comp ⟨Prod.snd, continuous_snd⟩

private lemma tensorCont_apply {Y : Type*} [TopologicalSpace Y] (f g : C(Y, ℝ)) (p : Y × Y) :
    tensorCont Y f g p = f p.1 * g p.2 := rfl

/-- **Stone--Weierstrass extension from dense product observables**: on a compact metrizable Borel
space `Y` with a probability measure `ν` on `Y × Y`, if empirical averages along `(Ψ N)` of
`γ ↦ f (orb₁ γ) * g (orb₂ γ)` converge to `∫ p, f p.1 * g p.2 ∂ν` for all `f, g` in a dense subset
`D ⊆ C(Y, ℝ)`, then empirical averages of `γ ↦ F (orb₁ γ, orb₂ γ)` converge to `∫ p, F p ∂ν` for
all `F : C(Y × Y, ℝ)`. -/
theorem tendsto_folnerSumAvg_of_dense_prod {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {ν : Measure (Y × Y)} [IsProbabilityMeasure ν] {Ψ : ℕ → Finset ℤ}
    {orb₁ orb₂ : ℤ → Y} {D : Set C(Y, ℝ)} (hD : Dense D)
    (h : ∀ f ∈ D, ∀ g ∈ D,
      Tendsto (fun N ↦ folnerSumAvg (Ψ N) fun γ ↦ f (orb₁ γ) * g (orb₂ γ))
        atTop (𝓝 (∫ p, f p.1 * g p.2 ∂ν))) :
    ∀ F : C(Y × Y, ℝ),
      Tendsto (fun N ↦ folnerSumAvg (Ψ N) fun γ ↦ F (orb₁ γ, orb₂ γ))
        atTop (𝓝 (∫ p, F p ∂ν)) := by
  have hintF : ∀ F : C(Y × Y, ℝ), Integrable (fun p ↦ F p) ν := fun F ↦
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let S : Submodule ℝ C(Y × Y, ℝ) :=
    { carrier := {F | Tendsto (fun N ↦ folnerSumAvg (Ψ N) fun γ ↦ F (orb₁ γ, orb₂ γ))
        atTop (𝓝 (∫ p, F p ∂ν))}
      add_mem' := fun {F G} hF hG ↦ by
        simp only [Set.mem_ofPred_eq, add_apply] at hF hG ⊢
        rw [integral_add (hintF F) (hintF G)]
        exact (hF.add hG).congr fun _ ↦ (folnerSumAvg_add _ _ _).symm
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, zero_apply, integral_zero]
        exact tendsto_const_nhds.congr fun _ ↦ by simp [folnerSumAvg_def]
      smul_mem' := fun c {F} hF ↦ by
        simp only [Set.mem_ofPred_eq, smul_apply, smul_eq_mul] at hF ⊢
        rw [integral_const_mul]
        exact (hF.const_mul c).congr fun _ ↦ by
          simp [folnerSumAvg_def, Finset.mul_sum, mul_left_comm] }
  have hSmem : ∀ F, F ∈ S ↔
      Tendsto (fun N ↦ folnerSumAvg (Ψ N) fun γ ↦ F (orb₁ γ, orb₂ γ))
        atTop (𝓝 (∫ p, F p ∂ν)) := fun _ ↦ Iff.rfl
  have hSc : IsClosed (S : Set C(Y × Y, ℝ)) := by
    refine isClosed_of_closure_subset fun F hF ↦ ?_
    rw [SetLike.mem_coe, hSmem, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨G, hG, hFG⟩ := Metric.mem_closure_iff.mp hF (ε / 3) (by positivity)
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp ((hSmem G).mp hG) (ε / 3) (by positivity)
    refine ⟨N0, fun N hN ↦ ?_⟩
    have hpt : ∀ p, ‖F p - G p‖ ≤ dist F G := fun p ↦ by
      rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist p
    have e1 : ‖(folnerSumAvg (Ψ N) fun γ ↦ F (orb₁ γ, orb₂ γ)) -
        folnerSumAvg (Ψ N) fun γ ↦ G (orb₁ γ, orb₂ γ)‖ ≤ dist F G := by
      rw [← folnerSumAvg_sub]
      exact norm_folnerSumAvg_le_of_le dist_nonneg fun _ _ ↦ hpt _
    have e2 : ‖(∫ p, F p ∂ν) - ∫ p, G p ∂ν‖ ≤ dist F G := by
      rw [← integral_sub (hintF F) (hintF G)]
      simpa using norm_integral_le_of_norm_le_const (μ := ν) (.of_forall hpt)
    have hGN := hN0 N hN
    rw [Real.dist_eq] at hGN ⊢
    rw [Real.norm_eq_abs] at e1 e2
    have habs1 := abs_sub_le (folnerSumAvg (Ψ N) fun γ ↦ F (orb₁ γ, orb₂ γ))
      (folnerSumAvg (Ψ N) fun γ ↦ G (orb₁ γ, orb₂ γ)) (∫ p, F p ∂ν)
    have habs2 := abs_sub_le (folnerSumAvg (Ψ N) fun γ ↦ G (orb₁ γ, orb₂ γ))
      (∫ p, G p ∂ν) (∫ p, F p ∂ν)
    rw [abs_sub_comm (∫ p, G p ∂ν)] at habs2
    linarith
  have hT : ∀ f g : C(Y, ℝ), tensorCont Y f g ∈ S := by
    intro f g
    change tensorCont Y f g ∈ (S : Set C(Y × Y, ℝ))
    rw [← hSc.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    set δ : ℝ := min 1 (ε / (2 * (‖f‖ + ‖g‖ + 2)))
    have hδ0 : 0 < δ := lt_min one_pos (by positivity)
    obtain ⟨d, hd1, hd2⟩ := Metric.dense_iff.mp hD f δ hδ0
    obtain ⟨e, he1, he2⟩ := Metric.dense_iff.mp hD g δ hδ0
    have hfd : dist f d < δ := by rwa [dist_comm]
    have hge : dist g e < δ := by rwa [dist_comm]
    refine ⟨tensorCont Y d e, ?_, ?_⟩
    · rw [SetLike.mem_coe, hSmem]
      exact (h d hd2 e he2).congr fun _ ↦ rfl
    · have hδε : δ ≤ ε / (2 * (‖f‖ + ‖g‖ + 2)) := min_le_right _ _
      have he_norm : ‖e‖ ≤ ‖g‖ + 1 := by
        have hsub := norm_sub_norm_le e g
        rw [← dist_eq_norm, dist_comm] at hsub
        linarith [min_le_left 1 (ε / (2 * (‖f‖ + ‖g‖ + 2)))]
      have hbound : dist (tensorCont Y f g) (tensorCont Y d e) ≤
          ‖f‖ * δ + δ * (‖g‖ + 1) := by
        refine (ContinuousMap.dist_le (by positivity)).mpr fun p ↦ ?_
        simp only [tensorCont_apply, Real.dist_eq]
        have h1 : |f p.1| ≤ ‖f‖ := by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _
        have h2 : |g p.2 - e p.2| ≤ δ := by
          rw [← Real.dist_eq]; exact (ContinuousMap.dist_apply_le_dist _).trans hge.le
        have h3 : |f p.1 - d p.1| ≤ δ := by
          rw [← Real.dist_eq]; exact (ContinuousMap.dist_apply_le_dist _).trans hfd.le
        have h4 : |e p.2| ≤ ‖g‖ + 1 := by
          rw [← Real.norm_eq_abs]; exact (e.norm_coe_le_norm _).trans he_norm
        calc |f p.1 * g p.2 - d p.1 * e p.2|
            = |f p.1 * (g p.2 - e p.2) + (f p.1 - d p.1) * e p.2| := by congr 1; ring
          _ ≤ |f p.1| * |g p.2 - e p.2| + |f p.1 - d p.1| * |e p.2| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ ‖f‖ * δ + δ * (‖g‖ + 1) := by gcongr
      calc dist (tensorCont Y f g) (tensorCont Y d e)
          ≤ ‖f‖ * δ + δ * (‖g‖ + 1) := hbound
        _ = δ * (‖f‖ + ‖g‖ + 1) := by ring
        _ < ε := by
            calc δ * (‖f‖ + ‖g‖ + 1) ≤ ε / (2 * (‖f‖ + ‖g‖ + 2)) * (‖f‖ + ‖g‖ + 2) :=
                  mul_le_mul hδε (by linarith) (by positivity) (by positivity)
              _ = ε / 2 := by field_simp
              _ < ε := half_lt_self hε
  let A : Subalgebra ℝ C(Y × Y, ℝ) :=
    { carrier := Submodule.span ℝ (Set.range fun fg : C(Y, ℝ) × C(Y, ℝ) ↦ tensorCont Y fg.1 fg.2)
      mul_mem' := fun {a b} ha hb ↦ by
        have hmul := Submodule.mul_mem_mul ha hb
        rw [Submodule.span_mul_span] at hmul
        refine Submodule.span_mono ?_ hmul
        rintro _ ⟨_, ⟨fg, rfl⟩, _, ⟨fg', rfl⟩, rfl⟩
        exact ⟨(fg.1 * fg'.1, fg.2 * fg'.2), by ext p; simp [tensorCont_apply]; ring⟩
      one_mem' := Submodule.subset_span ⟨(1, 1), by ext p; simp [tensorCont_apply]⟩
      add_mem' := Submodule.add_mem _
      zero_mem' := Submodule.zero_mem _
      algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨(1, 1), by ext p; simp [tensorCont_apply]⟩) }
  have hAS : (A : Set C(Y × Y, ℝ)) ⊆ S := by
    intro F hF
    have hsp : Submodule.span ℝ
        (Set.range fun fg : C(Y, ℝ) × C(Y, ℝ) ↦ tensorCont Y fg.1 fg.2) ≤ S :=
      Submodule.span_le.mpr (by rintro _ ⟨fg, rfl⟩; exact hT fg.1 fg.2)
    exact hsp hF
  have hsep : A.SeparatesPoints := by
    intro p q hpq
    have hsep1 : ∀ a b : Y, a ≠ b → ∃ f : C(Y, ℝ), f a ≠ f b := by
      intro a b hab
      obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed
        (isClosed_singleton (x := a)) (isClosed_singleton (x := b))
        (Set.disjoint_singleton.mpr hab)
      refine ⟨f, ?_⟩
      rw [hf0 rfl, hf1 rfl]; norm_num
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
      obtain ⟨g, hg⟩ := hsep1 _ _ h2
      refine ⟨_, ⟨tensorCont Y 1 g, Submodule.subset_span ⟨(1, g), rfl⟩, rfl⟩, ?_⟩
      simpa [tensorCont_apply] using hg
    · obtain ⟨f, hf⟩ := hsep1 _ _ h1
      refine ⟨_, ⟨tensorCont Y f 1, Submodule.subset_span ⟨(f, 1), rfl⟩, rfl⟩, ?_⟩
      simpa [tensorCont_apply] using hf
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  intro F
  have hF : F ∈ A.topologicalClosure := by rw [htop]; trivial
  have hcl : F ∈ closure (S : Set C(Y × Y, ℝ)) := closure_mono hAS hF
  rwa [hSc.closure_eq] at hcl

end SubseqAndProductExtension

end MeasureTheory
