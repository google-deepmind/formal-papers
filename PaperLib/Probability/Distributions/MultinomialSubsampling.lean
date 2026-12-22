module

public import TauCeti.Probability.Distributions.Multinomial.Basic

import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Subadditivity, Monotonicity, and Subsampling Inequalities for Multinomial Laws

For a finite category type `X`, a probability vector `μ : Convexity.StdSimplex ℝ≥0 X`, and sample
sizes `M, N : ℕ`, coupling two independent blocks of categorical draws on `Fin M ⊕ Fin N` realizes a
count vector of law `TauCeti.Probability.multinomialMeasure (M + N) μ` as the pointwise sum `U + V`
of two count vectors with marginals `multinomialMeasure M μ` and `multinomialMeasure N μ`. Equipping
`X` locally with the discrete measurable space inside proofs keeps exported theorem signatures free
of `[MeasurableSpace X]`, `[MeasurableSingletonClass X]`, and `[DecidableEq X]`, establishing:

1. **Two-block subadditivity and sample-size monotonicity**:
   - `ProbabilityTheory.lintegral_multinomialMeasure_add_le`: subadditivity of `∫⁻ W, Φ W` across
     `M + N` for `ℝ≥0∞`-valued subadditive observables `Φ`.
   - `ProbabilityTheory.integral_multinomialMeasure_add_le`: unconditional subadditivity of the
     Bochner expectation `∫ W, Φ W` across `M + N` for arbitrary real-valued subadditive observables
     `Φ : (X → ℕ) → ℝ` (with no nonnegativity assumption).
   - `ProbabilityTheory.integral_multinomialMeasure_mono_size`: sample-size monotonicity of
     `N ↦ ∫ W, Φ W ∂multinomialMeasure N μ` for coordinatewise `Monotone Φ`.
2. **`K`-fold subadditivity and `(1 / K)` subsampling upper bounds**:
   - `ProbabilityTheory.lintegral_multinomialMeasure_mul_le`,
     `ProbabilityTheory.integral_multinomialMeasure_mul_le`, and
     `ProbabilityTheory.one_div_mul_integral_multinomialMeasure_mul_le`: `K`-fold subadditivity and
     the `(1 / K)` subsampling inequality comparing `K * N` trials against `N` trials whenever
     `Φ 0 = 0` (in `ℝ≥0∞`) or `Φ 0 ≤ 0` (in `ℝ`).
3. **Supremum-of-linear-functionals specialization**:
   - `ProbabilityTheory.integral_multinomialMeasure_mul_sSup_sum_le`,
     `ProbabilityTheory.one_div_mul_integral_multinomialMeasure_mul_sSup_sum_le`,
     `ProbabilityTheory.integral_multinomialMeasure_mul_sSup_image_sum_le`, and
     `ProbabilityTheory.one_div_mul_integral_multinomialMeasure_mul_sSup_image_sum_le`: subsampling
     bounds for `W ↦ sSup ((fun lam ↦ ∑ i, (W i : ℝ) * lam i) '' Λ)` over nonempty pointwise bounded
     sets and indexed families of weight vectors.
4. **Concrete `[Nontrivial]` witnesses on `Fin 2`**:
   - Exact evaluations of `∫ W, max (W 0 : ℝ) (W 1 : ℝ)` under the uniform simplex `(1 / 2, 1 / 2)`
     at `N = 1` (value `1`) and `N = 2` (value `3 / 2 < 2`), witnessing both strict `(1 / 2)`
     subsampling improvement and strict sample-size growth.

## Main declarations

- `ProbabilityTheory.lintegral_multinomialMeasure_add_le`
- `ProbabilityTheory.integral_multinomialMeasure_add_le`
- `ProbabilityTheory.integral_multinomialMeasure_mono_size`
- `ProbabilityTheory.lintegral_multinomialMeasure_mul_le`
- `ProbabilityTheory.integral_multinomialMeasure_mul_le`
- `ProbabilityTheory.one_div_mul_integral_multinomialMeasure_mul_le`
- `ProbabilityTheory.integral_multinomialMeasure_mul_sSup_sum_le`
- `ProbabilityTheory.one_div_mul_integral_multinomialMeasure_mul_sSup_sum_le`
- `ProbabilityTheory.integral_multinomialMeasure_mul_sSup_image_sum_le`
- `ProbabilityTheory.one_div_mul_integral_multinomialMeasure_mul_sSup_image_sum_le`
- `ProbabilityTheory.integral_multinomialMeasure_one_fin_two_max`
- `ProbabilityTheory.integral_multinomialMeasure_one_duple_half_max`
- `ProbabilityTheory.integral_multinomialMeasure_two_fin_two_max_of_half`
- `ProbabilityTheory.integral_multinomialMeasure_two_duple_half_max`
- `ProbabilityTheory.one_div_two_mul_integral_multinomialMeasure_two_duple_half_max_lt`
- `ProbabilityTheory.integral_multinomialMeasure_one_lt_two_duple_half_max`

## References

* Jinyoung Park, Huy Tuan Pham, *On a conjecture of Talagrand on selector processes and a
  consequence on positive empirical processes*, arXiv:2204.10309 (2022) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Convexity MeasureTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

section General

variable {X : Type*} [Fintype X]

/-- Two-block product categorical coupling realizing `multinomialMeasure (M + N) μ` as the pointwise
sum of count vectors with laws `multinomialMeasure M μ` and `multinomialMeasure N μ`. -/
private lemma exists_two_block_categorical_coupling [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : StdSimplex ℝ≥0 X) (M N : ℕ) :
    ∃ U V W : ((Fin M ⊕ Fin N) → X) → (X → ℕ),
      HasLaw U (multinomialMeasure M μ) (Measure.pi fun _ : Fin M ⊕ Fin N ↦ categoricalMeasure μ) ∧
      HasLaw V (multinomialMeasure N μ) (Measure.pi fun _ : Fin M ⊕ Fin N ↦ categoricalMeasure μ) ∧
      HasLaw W (multinomialMeasure (M + N) μ)
        (Measure.pi fun _ : Fin M ⊕ Fin N ↦ categoricalMeasure μ) ∧
      ∀ ω, W ω = U ω + V ω := by
  classical
  let P : Measure ((Fin M ⊕ Fin N) → X) := Measure.pi fun _ ↦ categoricalMeasure μ
  have hind : iIndepFun (fun (j : Fin M ⊕ Fin N) (ω : (Fin M ⊕ Fin N) → X) ↦ ω j) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hX : ∀ j : Fin M ⊕ Fin N, HasLaw (fun ω : (Fin M ⊕ Fin N) → X ↦ ω j)
      (categoricalMeasure μ) P :=
    fun j ↦ (measurePreserving_eval (fun _ : Fin M ⊕ Fin N ↦ categoricalMeasure μ) j).hasLaw
  let sM : Finset (Fin M ⊕ Fin N) := Finset.univ.map Function.Embedding.inl
  let sN : Finset (Fin M ⊕ Fin N) := Finset.univ.map Function.Embedding.inr
  have hdisj : Disjoint sM sN := by
    rw [Finset.disjoint_left]
    intro j hjM hjN
    rcases Finset.mem_map.mp hjM with ⟨a, -, rfl⟩
    rcases Finset.mem_map.mp hjN with ⟨b, -, hab⟩
    cases hab
  have hunion : sM ∪ sN = Finset.univ := by
    ext j
    cases j <;> simp [sM, sN]
  refine ⟨fun ω i ↦ (sM.filter fun j ↦ ω j = i).card,
    fun ω i ↦ (sN.filter fun j ↦ ω j = i).card,
    fun ω i ↦ (Finset.univ.filter fun j ↦ ω j = i).card, ?_, ?_, ?_, fun ω ↦ ?_⟩
  · simpa [sM] using hind.hasLaw_card_filter_multinomialMeasure hX sM
  · simpa [sN] using hind.hasLaw_card_filter_multinomialMeasure hX sN
  · simpa using hind.hasLaw_card_filter_multinomialMeasure hX Finset.univ
  · ext i
    simp only [Pi.add_apply, ← hunion, Finset.filter_union]
    exact Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

/-- **Two-block subadditivity of the Lebesgue integral for multinomial laws**: if
`Φ : (X → ℕ) → ℝ≥0∞` satisfies `Φ (u + v) ≤ Φ u + Φ v` for all count vectors `u, v`, then the
`ℝ≥0∞`-expectation of `Φ` under `multinomialMeasure (M + N) μ` is at most the sum of its
expectations under `multinomialMeasure M μ` and `multinomialMeasure N μ`. -/
theorem lintegral_multinomialMeasure_add_le (μ : StdSimplex ℝ≥0 X) (M N : ℕ)
    {Φ : (X → ℕ) → ℝ≥0∞} (hsub : ∀ u v : X → ℕ, Φ (u + v) ≤ Φ u + Φ v) :
    ∫⁻ W, Φ W ∂multinomialMeasure (M + N) μ ≤
      ∫⁻ W, Φ W ∂multinomialMeasure M μ + ∫⁻ W, Φ W ∂multinomialMeasure N μ := by
  let _ : MeasurableSpace X := ⊤
  have : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  obtain ⟨U, V, W, hlawU, hlawV, hlawW, hW_eq⟩ := exists_two_block_categorical_coupling μ M N
  have hmeasΦ : Measurable Φ := measurable_of_countable Φ
  rw [← hlawW.map_eq, ← hlawU.map_eq, ← hlawV.map_eq,
    lintegral_map' hmeasΦ.aemeasurable hlawW.aemeasurable,
    lintegral_map' hmeasΦ.aemeasurable hlawU.aemeasurable,
    lintegral_map' hmeasΦ.aemeasurable hlawV.aemeasurable]
  calc
    ∫⁻ ω, Φ (W ω) ∂_ ≤ ∫⁻ ω, (Φ (U ω) + Φ (V ω)) ∂_ :=
      lintegral_mono fun ω ↦ (hW_eq ω).symm ▸ hsub (U ω) (V ω)
    _ = ∫⁻ ω, Φ (U ω) ∂_ + ∫⁻ ω, Φ (V ω) ∂_ :=
      lintegral_add_left' (hmeasΦ.comp_aemeasurable hlawU.aemeasurable) _

/-- **Two-block subadditivity of the Bochner expectation for multinomial laws**: for any real-valued
observable `Φ : (X → ℕ) → ℝ` satisfying `Φ (u + v) ≤ Φ u + Φ v` for all `u, v : X → ℕ` (with no
sign assumption on `Φ`), the expectation of `Φ` under `multinomialMeasure (M + N) μ` is at most the
sum of its expectations under `multinomialMeasure M μ` and `multinomialMeasure N μ`. -/
theorem integral_multinomialMeasure_add_le (μ : StdSimplex ℝ≥0 X) (M N : ℕ)
    {Φ : (X → ℕ) → ℝ} (hsub : ∀ u v : X → ℕ, Φ (u + v) ≤ Φ u + Φ v) :
    ∫ W, Φ W ∂multinomialMeasure (M + N) μ ≤
      ∫ W, Φ W ∂multinomialMeasure M μ + ∫ W, Φ W ∂multinomialMeasure N μ := by
  let _ : MeasurableSpace X := ⊤
  have : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have : Nonempty X := μ.nonempty
  let P : Measure ((Fin M ⊕ Fin N) → X) := Measure.pi fun _ ↦ categoricalMeasure μ
  obtain ⟨U, V, W, hlawU, hlawV, hlawW, hW_eq⟩ := exists_two_block_categorical_coupling μ M N
  rw [← hlawW.map_eq, ← hlawU.map_eq, ← hlawV.map_eq,
    integral_map hlawW.aemeasurable (measurable_of_countable Φ).aestronglyMeasurable,
    integral_map hlawU.aemeasurable (measurable_of_countable Φ).aestronglyMeasurable,
    integral_map hlawV.aemeasurable (measurable_of_countable Φ).aestronglyMeasurable]
  have hintW : Integrable (fun ω ↦ Φ (W ω)) P := Integrable.of_finite
  have hintU : Integrable (fun ω ↦ Φ (U ω)) P := Integrable.of_finite
  have hintV : Integrable (fun ω ↦ Φ (V ω)) P := Integrable.of_finite
  calc
    ∫ ω, Φ (W ω) ∂P ≤ ∫ ω, (Φ (U ω) + Φ (V ω)) ∂P :=
      integral_mono hintW (hintU.add hintV) fun ω ↦ (hW_eq ω).symm ▸ hsub (U ω) (V ω)
    _ = ∫ ω, Φ (U ω) ∂P + ∫ ω, Φ (V ω) ∂P := integral_add hintU hintV

/-- **Sample-size monotonicity for multinomial expectations**: if `M ≤ N` and `Φ : (X → ℕ) → ℝ` is
coordinatewise `Monotone`, then the expectation of `Φ` under `multinomialMeasure M μ` is at most its
expectation under `multinomialMeasure N μ`. -/
theorem integral_multinomialMeasure_mono_size (μ : StdSimplex ℝ≥0 X) {M N : ℕ} (hMN : M ≤ N)
    {Φ : (X → ℕ) → ℝ} (hmono : Monotone Φ) :
    ∫ W, Φ W ∂multinomialMeasure M μ ≤ ∫ W, Φ W ∂multinomialMeasure N μ := by
  let _ : MeasurableSpace X := ⊤
  have : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have : Nonempty X := μ.nonempty
  obtain ⟨U, V, W, hlawU, -, hlawW, hW_eq⟩ := exists_two_block_categorical_coupling μ M (N - M)
  rw [Nat.add_sub_of_le hMN] at hlawW
  rw [← hlawU.map_eq, ← hlawW.map_eq,
    integral_map hlawU.aemeasurable (measurable_of_countable Φ).aestronglyMeasurable,
    integral_map hlawW.aemeasurable (measurable_of_countable Φ).aestronglyMeasurable]
  refine integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ hmono fun i ↦ ?_
  rw [hW_eq ω, Pi.add_apply]
  exact Nat.le_add_right (U ω i) (V ω i)

/-- **`K`-fold subadditivity of the Lebesgue integral for multinomial laws**: if `Φ 0 = 0` and `Φ`
is subadditive on count vectors, then the `ℝ≥0∞`-expectation under `K * N` trials is at most `K`
times the `ℝ≥0∞`-expectation under `N` trials. -/
theorem lintegral_multinomialMeasure_mul_le (μ : StdSimplex ℝ≥0 X) (K N : ℕ)
    {Φ : (X → ℕ) → ℝ≥0∞} (h0 : Φ 0 = 0) (hsub : ∀ u v : X → ℕ, Φ (u + v) ≤ Φ u + Φ v) :
    ∫⁻ W, Φ W ∂multinomialMeasure (K * N) μ ≤
      (K : ℝ≥0∞) * ∫⁻ W, Φ W ∂multinomialMeasure N μ := by
  induction K with
  | zero => simp [h0]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (lintegral_multinomialMeasure_add_le μ (k * N) N hsub).trans (add_le_add ih le_rfl)

/-- **`K`-fold subadditivity of the Bochner expectation for multinomial laws**: if `Φ 0 ≤ 0` and `Φ`
is subadditive on count vectors, then the expectation under `K * N` trials is at most `K` times the
expectation under `N` trials. -/
theorem integral_multinomialMeasure_mul_le (μ : StdSimplex ℝ≥0 X) (K N : ℕ)
    {Φ : (X → ℕ) → ℝ} (h0 : Φ 0 ≤ 0) (hsub : ∀ u v : X → ℕ, Φ (u + v) ≤ Φ u + Φ v) :
    ∫ W, Φ W ∂multinomialMeasure (K * N) μ ≤
      (K : ℝ) * ∫ W, Φ W ∂multinomialMeasure N μ := by
  induction K with
  | zero =>
    rw [Nat.zero_mul, multinomialMeasure_zero, integral_dirac, Nat.cast_zero, zero_mul]
    exact h0
  | succ k ih =>
    rw [Nat.succ_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (integral_multinomialMeasure_add_le μ (k * N) N hsub).trans (add_le_add ih le_rfl)

/-- **Multinomial `(1 / K)` subsampling upper bound**: for any integer `K > 0` and real-valued
observable `Φ : (X → ℕ) → ℝ` with `Φ 0 ≤ 0` and `Φ (u + v) ≤ Φ u + Φ v`, rescaling the `(K * N)`
multinomial expectation by `1 / K` never exceeds the `N`-trial multinomial expectation. -/
theorem one_div_mul_integral_multinomialMeasure_mul_le (μ : StdSimplex ℝ≥0 X) {K : ℕ}
    (hK : 0 < K) (N : ℕ) {Φ : (X → ℕ) → ℝ} (h0 : Φ 0 ≤ 0)
    (hsub : ∀ u v : X → ℕ, Φ (u + v) ≤ Φ u + Φ v) :
    (1 / (K : ℝ)) * ∫ W, Φ W ∂multinomialMeasure (K * N) μ ≤
      ∫ W, Φ W ∂multinomialMeasure N μ := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [one_div_mul_eq_div, div_le_iff₀ hKpos, mul_comm _ (K : ℝ)]
  exact integral_multinomialMeasure_mul_le μ K N h0 hsub

/-- Pointwise nonpositivity at `0` and subadditivity of
`W ↦ sSup ((fun lam ↦ ∑ i, (W i : ℝ) * lam i) '' Λ)` over a nonempty bounded-above set `Λ`. -/
private lemma sSup_sum_mul_zero_le_and_subadditive {Λ : Set (X → ℝ)} (hΛ : Λ.Nonempty)
    (hbdd : ∀ W : X → ℕ, BddAbove ((fun lam : X → ℝ ↦ ∑ i : X, (W i : ℝ) * lam i) '' Λ)) :
    sSup ((fun lam : X → ℝ ↦ ∑ i : X, ((0 : X → ℕ) i : ℝ) * lam i) '' Λ) ≤ 0 ∧
      ∀ u v : X → ℕ,
        sSup ((fun lam : X → ℝ ↦ ∑ i : X, ((u + v) i : ℝ) * lam i) '' Λ) ≤
          sSup ((fun lam : X → ℝ ↦ ∑ i : X, (u i : ℝ) * lam i) '' Λ) +
            sSup ((fun lam : X → ℝ ↦ ∑ i : X, (v i : ℝ) * lam i) '' Λ) := by
  refine ⟨csSup_le (hΛ.image _) ?_, fun u v ↦ csSup_le (hΛ.image _) ?_⟩
  · rintro _ ⟨lam, -, rfl⟩
    simp
  · rintro _ ⟨lam, hlam, rfl⟩
    dsimp only
    have hsplit : (∑ i : X, ((u + v) i : ℝ) * lam i) =
        (∑ i : X, (u i : ℝ) * lam i) + ∑ i : X, (v i : ℝ) * lam i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Pi.add_apply, add_mul]
    rw [hsplit]
    exact add_le_add (le_csSup (hbdd u) ⟨lam, hlam, rfl⟩) (le_csSup (hbdd v) ⟨lam, hlam, rfl⟩)

/-- **Multinomial `K`-fold subadditivity for suprema of linear functionals**: for any nonempty set
`Λ : Set (X → ℝ)` whose linear evaluations `lam ↦ ∑ i, (W i : ℝ) * lam i` are bounded above for
every count vector `W`, the `(K * N)`-trial expectation of the supremum over `Λ` is at most `K`
times the `N`-trial expectation. -/
theorem integral_multinomialMeasure_mul_sSup_sum_le (μ : StdSimplex ℝ≥0 X) (K N : ℕ)
    {Λ : Set (X → ℝ)} (hΛ : Λ.Nonempty)
    (hbdd : ∀ W : X → ℕ, BddAbove ((fun lam : X → ℝ ↦ ∑ i : X, (W i : ℝ) * lam i) '' Λ)) :
    ∫ W, sSup ((fun lam : X → ℝ ↦ ∑ i : X, (W i : ℝ) * lam i) '' Λ)
        ∂multinomialMeasure (K * N) μ ≤
      (K : ℝ) * ∫ W, sSup ((fun lam : X → ℝ ↦ ∑ i : X, (W i : ℝ) * lam i) '' Λ)
        ∂multinomialMeasure N μ := by
  obtain ⟨h0, hsub⟩ := sSup_sum_mul_zero_le_and_subadditive hΛ hbdd
  exact integral_multinomialMeasure_mul_le μ K N h0 hsub

/-- **Multinomial `(1 / K)` subsampling bound for suprema of linear functionals** over a nonempty
pointwise bounded set `Λ : Set (X → ℝ)`. -/
theorem one_div_mul_integral_multinomialMeasure_mul_sSup_sum_le (μ : StdSimplex ℝ≥0 X) {K : ℕ}
    (hK : 0 < K) (N : ℕ) {Λ : Set (X → ℝ)} (hΛ : Λ.Nonempty)
    (hbdd : ∀ W : X → ℕ, BddAbove ((fun lam : X → ℝ ↦ ∑ i : X, (W i : ℝ) * lam i) '' Λ)) :
    (1 / (K : ℝ)) * ∫ W, sSup ((fun lam : X → ℝ ↦ ∑ i : X, (W i : ℝ) * lam i) '' Λ)
        ∂multinomialMeasure (K * N) μ ≤
      ∫ W, sSup ((fun lam : X → ℝ ↦ ∑ i : X, (W i : ℝ) * lam i) '' Λ)
        ∂multinomialMeasure N μ := by
  obtain ⟨h0, hsub⟩ := sSup_sum_mul_zero_le_and_subadditive hΛ hbdd
  exact one_div_mul_integral_multinomialMeasure_mul_le μ hK N h0 hsub

/-- **Multinomial `K`-fold subadditivity for indexed suprema of linear functionals**: indexed-family
variant over a nonempty index set `s : Set ι` and weight family `w : ι → X → ℝ`. -/
theorem integral_multinomialMeasure_mul_sSup_image_sum_le {ι : Type*} (μ : StdSimplex ℝ≥0 X)
    (K N : ℕ) {s : Set ι} (hs : s.Nonempty) (w : ι → X → ℝ)
    (hbdd : ∀ W : X → ℕ, BddAbove ((fun a : ι ↦ ∑ i : X, (W i : ℝ) * w a i) '' s)) :
    ∫ W, sSup ((fun a : ι ↦ ∑ i : X, (W i : ℝ) * w a i) '' s)
        ∂multinomialMeasure (K * N) μ ≤
      (K : ℝ) * ∫ W, sSup ((fun a : ι ↦ ∑ i : X, (W i : ℝ) * w a i) '' s)
        ∂multinomialMeasure N μ := by
  have himg (W : X → ℕ) : (fun a : ι ↦ ∑ i : X, (W i : ℝ) * w a i) '' s =
      (fun lam : X → ℝ ↦ ∑ i : X, (W i : ℝ) * lam i) '' (w '' s) := by
    rw [← Set.image_comp]; rfl
  simp_rw [himg]
  exact integral_multinomialMeasure_mul_sSup_sum_le μ K N (hs.image w) fun W ↦ himg W ▸ hbdd W

/-- **Multinomial `(1 / K)` subsampling bound for indexed suprema of linear functionals** over a
nonempty index set `s : Set ι` and weight family `w : ι → X → ℝ`. -/
theorem one_div_mul_integral_multinomialMeasure_mul_sSup_image_sum_le {ι : Type*}
    (μ : StdSimplex ℝ≥0 X) {K : ℕ} (hK : 0 < K) (N : ℕ) {s : Set ι} (hs : s.Nonempty)
    (w : ι → X → ℝ)
    (hbdd : ∀ W : X → ℕ, BddAbove ((fun a : ι ↦ ∑ i : X, (W i : ℝ) * w a i) '' s)) :
    (1 / (K : ℝ)) * ∫ W, sSup ((fun a : ι ↦ ∑ i : X, (W i : ℝ) * w a i) '' s)
        ∂multinomialMeasure (K * N) μ ≤
      ∫ W, sSup ((fun a : ι ↦ ∑ i : X, (W i : ℝ) * w a i) '' s)
        ∂multinomialMeasure N μ := by
  have himg (W : X → ℕ) : (fun a : ι ↦ ∑ i : X, (W i : ℝ) * w a i) '' s =
      (fun lam : X → ℝ ↦ ∑ i : X, (W i : ℝ) * lam i) '' (w '' s) := by
    rw [← Set.image_comp]; rfl
  simp_rw [himg]
  exact one_div_mul_integral_multinomialMeasure_mul_sSup_sum_le μ hK N (hs.image w)
    fun W ↦ himg W ▸ hbdd W

end General

/-! ### Concrete `[Nontrivial]` witnesses on `Fin 2` -/

section FinTwoWitnesses

/-- **One-trial binary maximum-count expectation**: for any probability vector `μ` on `Fin 2` with
`N = 1` trial, the expected maximum cell count `∫ W, max (W 0 : ℝ) (W 1 : ℝ)` equals `1`. -/
theorem integral_multinomialMeasure_one_fin_two_max (μ : StdSimplex ℝ≥0 (Fin 2)) :
    ∫ W : Fin 2 → ℕ, max (W 0 : ℝ) (W 1 : ℝ) ∂multinomialMeasure 1 μ = 1 := by
  rw [integral_multinomialMeasure]
  trans ∑ k ∈ Finset.piAntidiag Finset.univ 1, multinomialWeightReal μ.weights k
  · refine Finset.sum_congr (by congr!) fun W hW ↦ ?_
    have hsum : W 0 + W 1 = 1 := by
      simpa [Fin.sum_univ_two] using (Finset.mem_piAntidiag.mp hW).1
    have hmax : max (W 0 : ℝ) (W 1 : ℝ) = 1 := by
      rcases hW0 : W 0 with _ | _ | n
      · have hW1 : W 1 = 1 := by omega
        simp [hW1]
      · have hW1 : W 1 = 0 := by omega
        simp [hW1]
      · omega
    rw [hmax, smul_eq_mul, mul_one]
  · convert sum_multinomialWeightReal_eq_one 1 μ

/-- **One-trial uniform binary witness**: under the uniform simplex `(1 / 2, 1 / 2)` on `Fin 2` with
`N = 1` trial, the expected maximum cell count `∫ W, max (W 0 : ℝ) (W 1 : ℝ)` equals `1`. -/
theorem integral_multinomialMeasure_one_duple_half_max :
    ∫ W : Fin 2 → ℕ, max (W 0 : ℝ) (W 1 : ℝ) ∂multinomialMeasure 1
      (StdSimplex.duple (0 : Fin 2) 1 (s := 1 / 2) (t := 1 / 2) bot_le bot_le
        (by ext; push_cast; norm_num)) = 1 :=
  integral_multinomialMeasure_one_fin_two_max _

/-- **Two-trial uniform binary maximum-count expectation**: for any probability vector `μ` on
`Fin 2` with equal weights `μ.weights 0 = 1 / 2` and `μ.weights 1 = 1 / 2`, the two-trial expected
maximum cell count `∫ W, max (W 0 : ℝ) (W 1 : ℝ)` equals `3 / 2`. -/
theorem integral_multinomialMeasure_two_fin_two_max_of_half {μ : StdSimplex ℝ≥0 (Fin 2)}
    (h0 : μ.weights 0 = 1 / 2) (h1 : μ.weights 1 = 1 / 2) :
    ∫ W : Fin 2 → ℕ, max (W 0 : ℝ) (W 1 : ℝ) ∂multinomialMeasure 2 μ = 3 / 2 := by
  have hμ0 : (μ.weights 0 : ℝ) = 1 / 2 := by rw [h0]; push_cast; norm_num
  have hμ1 : (μ.weights 1 : ℝ) = 1 / 2 := by rw [h1]; push_cast; norm_num
  rw [integral_multinomialMeasure]
  let w11 : Fin 2 → ℕ := ![1, 1]
  have hw11_mem : w11 ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 2 := by
    rw [Finset.mem_piAntidiag]
    exact ⟨by simp [w11, Fin.sum_univ_two], fun _ _ ↦ Finset.mem_univ _⟩
  have hmax_two : ∀ W ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 2,
      W ≠ w11 → max (W 0 : ℝ) (W 1 : ℝ) = 2 := by
    intro W hW hne
    have hsum : W 0 + W 1 = 2 := by
      simpa [Fin.sum_univ_two] using (Finset.mem_piAntidiag.mp hW).1
    rcases hW0 : W 0 with _ | _ | _ | n
    · have hW1 : W 1 = 2 := by omega
      simp [hW1]
    · have hW1 : W 1 = 1 := by omega
      refine (hne ?_).elim
      ext i
      fin_cases i <;> simp [w11, hW0, hW1]
    · have hW1 : W 1 = 0 := by omega
      simp [hW1]
    · omega
  have hweight_w11 : multinomialWeightReal μ.weights w11 = 1 / 2 := by
    rw [multinomialWeightReal_def]
    have hcoeff : Nat.multinomial (Finset.univ : Finset (Fin 2)) w11 = 2 := by
      simpa [w11, Fin.sum_univ_two, Fin.prod_univ_two] using
        Nat.multinomial_spec (Finset.univ : Finset (Fin 2)) w11
    rw [hcoeff, Fin.prod_univ_two]
    simp [w11, hμ0, hμ1]
  trans ∑ k ∈ Finset.piAntidiag Finset.univ 2,
      (2 * multinomialWeightReal μ.weights k -
        if k = w11 then multinomialWeightReal μ.weights k else 0)
  · refine Finset.sum_congr (by congr!) fun W hW ↦ ?_
    split_ifs with hWw
    · subst hWw
      simp only [w11, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, max_self,
        smul_eq_mul]
      ring
    · rw [hmax_two W hW hWw, smul_eq_mul]
      ring
  · rw [Finset.sum_sub_distrib,
      Finset.sum_ite_eq' _ _ (fun k ↦ multinomialWeightReal μ.weights k)]
    simp only [hw11_mem, ↓reduceIte, ← Finset.mul_sum, hweight_w11]
    have hsum1 :
        ∑ k ∈ Finset.piAntidiag Finset.univ 2, multinomialWeightReal μ.weights k = 1 := by
      convert sum_multinomialWeightReal_eq_one 2 μ
    rw [hsum1]
    norm_num

/-- **Two-trial uniform binary witness**: under the uniform simplex `(1 / 2, 1 / 2)` on `Fin 2` with
`N = 2` trials, the expected maximum cell count `∫ W, max (W 0 : ℝ) (W 1 : ℝ)` equals `3 / 2`. -/
theorem integral_multinomialMeasure_two_duple_half_max :
    ∫ W : Fin 2 → ℕ, max (W 0 : ℝ) (W 1 : ℝ) ∂multinomialMeasure 2
      (StdSimplex.duple (0 : Fin 2) 1 (s := 1 / 2) (t := 1 / 2) bot_le bot_le
        (by ext; push_cast; norm_num)) = 3 / 2 :=
  integral_multinomialMeasure_two_fin_two_max_of_half (by simp) (by simp)

/-- **Strict subsampling witness on `Fin 2`**: at `K = 2, N = 1` under the uniform simplex
`(1 / 2, 1 / 2)`, the `(1 / 2)`-rescaled two-trial expectation equals `3 / 4`, which is strictly
smaller than the one-trial expectation `1`. -/
theorem one_div_two_mul_integral_multinomialMeasure_two_duple_half_max_lt :
    (1 / 2 : ℝ) * ∫ W : Fin 2 → ℕ, max (W 0 : ℝ) (W 1 : ℝ) ∂multinomialMeasure 2
      (StdSimplex.duple (0 : Fin 2) 1 (s := 1 / 2) (t := 1 / 2) bot_le bot_le
        (by ext; push_cast; norm_num)) <
    ∫ W : Fin 2 → ℕ, max (W 0 : ℝ) (W 1 : ℝ) ∂multinomialMeasure 1
      (StdSimplex.duple (0 : Fin 2) 1 (s := 1 / 2) (t := 1 / 2) bot_le bot_le
        (by ext; push_cast; norm_num)) := by
  rw [integral_multinomialMeasure_two_duple_half_max,
    integral_multinomialMeasure_one_duple_half_max]
  norm_num

/-- **Strict sample-size monotonicity witness on `Fin 2`**: under the uniform simplex
`(1 / 2, 1 / 2)`, the expected maximum cell count increases strictly from `1` at `N = 1` to
`3 / 2` at `N = 2`. -/
theorem integral_multinomialMeasure_one_lt_two_duple_half_max :
    ∫ W : Fin 2 → ℕ, max (W 0 : ℝ) (W 1 : ℝ) ∂multinomialMeasure 1
      (StdSimplex.duple (0 : Fin 2) 1 (s := 1 / 2) (t := 1 / 2) bot_le bot_le
        (by ext; push_cast; norm_num)) <
    ∫ W : Fin 2 → ℕ, max (W 0 : ℝ) (W 1 : ℝ) ∂multinomialMeasure 2
      (StdSimplex.duple (0 : Fin 2) 1 (s := 1 / 2) (t := 1 / 2) bot_le bot_le
        (by ext; push_cast; norm_num)) := by
  rw [integral_multinomialMeasure_one_duple_half_max,
    integral_multinomialMeasure_two_duple_half_max]
  norm_num

end FinTwoWitnesses

end ProbabilityTheory
