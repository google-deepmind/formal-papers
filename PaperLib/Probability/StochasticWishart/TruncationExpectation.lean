module

public import PaperLib.Probability.StochasticWishart.TruncationEntry

import PaperLib.Probability.StochasticWishart.WalkAction
import PaperLib.Probability.StochasticWishart.WalkMomentBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Probability.Independence.Integration

/-!
# Expectation Stability under Truncation for Stochastic Wishart Matrices

This module proves part (2) of the stochastic Wishart truncation and recentering lemma: under
`HasDysonEntryMoments` and `2p`-th moment integrability, the expected real-part trace statistic
of the untruncated Wishart matrix converges to that of the truncated Wishart matrix.

## Main declarations

- `ProbabilityTheory.abs_integral_wishartTraceStat_sub_truncArray_le`:
  quantitative decay bound on `|𝔼[Re Tr(W^p)] - 𝔼[Re Tr((W^{tr})^p)]|`.
- `ProbabilityTheory.tendsto_abs_integral_wishartTraceStat_sub_truncArray`,
  `ProbabilityTheory.tendsto_abs_integral_wishartTraceStat_sub_truncArray_of_le_two`:
  part (2) expectation stability `|𝔼[Re Tr(W^p)] - 𝔼[Re Tr((W^{tr})^p)]| → 0`.

## References

* Jeffrey Kuan, Zhengye Zhou, *Three-dimensional Gaussian fluctuations of spectra of overlapping
  stochastic Wishart matrices*, arXiv:2112.13728 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma abs_integral_walkProd_sub_truncArray_le {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽]
    [BorelSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽} {ε M M₂ : ℝ} (hZ_ind : IsIndependentDysonArray Z P)
    (hZ : HasDysonEntryMoments Z P ε M) {p : ℕ} (hp : 0 < p)
    (h2p : ∀ a b, Integrable (fun ω ↦ ‖Z a b ω‖ ^ (2 * p)) P ∧ ∫ ω, ‖Z a b ω‖ ^ (2 * p) ∂P ≤ M₂)
    {L : ℝ} (hL : 1 ≤ L) {m n : ℕ} (ρ : Fin m ↪ ℕ) (γ : Fin n ↪ ℕ)
    (w : BipartiteClosedWalk (Fin m) (Fin n) p) :
    let τ := truncTau ε
    let δ₀ := min (min (-(1 / 2 - (3 + ε) * τ)) 1) (min (ε * τ) (-(1 - (2 + ε) * τ)))
    let C₀ := 2 ^ (2 * p) * (max M 1) ^ (2 * p) * (1 + max M₂ 0) ^ (2 * p) +
      2 * (1 + max M₂ 0) ^ (2 * p) + 2 * (2 * p : ℝ) * max M 1 * (1 + max M 1) ^ (2 * p)
    L⁻¹ ^ p * |∫ ω, dysonRe (List.ofFn fun k : Fin (2 * p) ↦
        walkStep (decide (k.val % 2 = 0))
          (Z (ρ (w.edgeAt k).1) (γ (w.edgeAt k).2) ω)).prod ∂P -
      ∫ ω, dysonRe (List.ofFn fun k : Fin (2 * p) ↦
        walkStep (decide (k.val % 2 = 0))
          (truncArray Z L τ (ρ (w.edgeAt k).1) (γ (w.edgeAt k).2) ω)).prod ∂P| ≤
      C₀ * L ^ (-δ₀ - (w.vertexFinset.card : ℝ)) := by
  classical
  intro τ δ₀ C₀
  have hτ_pos : 0 < τ := truncTau_pos hZ.1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hLτ : 1 ≤ L ^ τ := Real.one_le_rpow hL hτ_pos.le
  have hδ1 : 1 / 2 - (3 + ε) * τ ≤ -δ₀ := by
    have : δ₀ ≤ -(1 / 2 - (3 + ε) * τ) := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hδ2 : -1 ≤ -δ₀ := by
    have : δ₀ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hδ3 : -(ε * τ) ≤ -δ₀ := by
    have : δ₀ ≤ ε * τ := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hδ4 : 1 - (2 + ε) * τ ≤ -δ₀ := by
    have : δ₀ ≤ -(1 - (2 + ε) * τ) := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let M₂' := max M₂ 0
  have hM₂'_nn : 0 ≤ M₂' := le_max_right _ _
  have h2p' : ∀ a b, ∫ ω, ‖Z a b ω‖ ^ (2 * p) ∂P ≤ M₂' := fun a b ↦
    (h2p a b).2.trans (le_max_left _ _)
  let Z_tr := truncArray Z L τ
  let Z_til := recenteredTruncArray Z P L τ
  let μ := truncShift Z P L τ
  let e : Fin (2 * p) → ℕ × ℕ := fun k ↦ (ρ (w.edgeAt k).1, γ (w.edgeAt k).2)
  let s : Fin (2 * p) → Bool := fun k ↦ decide (k.val % 2 = 0)
  have he_inj : Function.Injective (fun ed : Fin m × Fin n ↦ (ρ ed.1, γ ed.2)) :=
    fun a b hab ↦ Prod.ext (ρ.injective (congrArg Prod.fst hab))
      (γ.injective (congrArg Prod.snd hab))
  let S₁ : Finset (Fin (2 * p)) := Finset.univ.filter fun k ↦ w.edgeMult (w.edgeAt k) = 1
  have hZ_pow_any : ∀ A : ℕ → ℕ → Ω → 𝔽, (∀ a b ω, ‖A a b ω‖ ≤ ‖Z a b ω‖) →
      (∀ a b, Measurable (A a b)) →
      ∀ ab : ℕ × ℕ, ∀ m_exp ≤ 2 * p,
        Integrable (fun ω ↦ ‖A ab.1 ab.2 ω‖ ^ m_exp) P ∧
        ∫ ω, ‖A ab.1 ab.2 ω‖ ^ m_exp ∂P ≤ 1 + M₂' := by
    intro A hA_le hA_meas ab m_exp hm_exp
    have hdom : ∀ ω, ‖A ab.1 ab.2 ω‖ ^ m_exp ≤ 1 + ‖Z ab.1 ab.2 ω‖ ^ (2 * p) := fun ω ↦ by
      have h1 : ‖A ab.1 ab.2 ω‖ ^ m_exp ≤ ‖Z ab.1 ab.2 ω‖ ^ m_exp :=
        pow_le_pow_left₀ (norm_nonneg _) (hA_le _ _ ω) m_exp
      by_cases hn : ‖Z ab.1 ab.2 ω‖ ≤ 1
      · linarith [pow_le_one₀ (norm_nonneg (Z ab.1 ab.2 ω)) hn (n := m_exp),
          pow_nonneg (norm_nonneg (Z ab.1 ab.2 ω)) (2 * p)]
      · push Not at hn
        linarith [pow_le_pow_right₀ hn.le hm_exp]
    have hm : Measurable fun ω ↦ ‖A ab.1 ab.2 ω‖ ^ m_exp :=
      (continuous_norm.pow m_exp).measurable.comp (hA_meas ab.1 ab.2)
    have hint : Integrable (fun ω ↦ ‖A ab.1 ab.2 ω‖ ^ m_exp) P :=
      ((integrable_const (1 : ℝ)).add (h2p ab.1 ab.2).1).mono' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
          exact hdom ω)
    refine ⟨hint, ?_⟩
    calc
      ∫ ω, ‖A ab.1 ab.2 ω‖ ^ m_exp ∂P
          ≤ ∫ ω, (1 + ‖Z ab.1 ab.2 ω‖ ^ (2 * p)) ∂P :=
            integral_mono hint ((integrable_const (1 : ℝ)).add (h2p ab.1 ab.2).1) hdom
      _ = 1 + ∫ ω, ‖Z ab.1 ab.2 ω‖ ^ (2 * p) ∂P := by
            rw [integral_add (integrable_const (1 : ℝ)) (h2p ab.1 ab.2).1, integral_const,
              smul_eq_mul, probReal_univ, one_mul]
      _ ≤ 1 + M₂' := add_le_add_right (h2p' ab.1 ab.2) 1
  by_cases hS₁ : S₁.Nonempty
  · have hZ_zero : ∫ ω, dysonRe (List.ofFn fun k : Fin (2 * p) ↦
        walkStep (s k) (Z (e k).1 (e k).2 ω)).prod ∂P = 0 := by
      rcases hS₁ with ⟨k₀, hk₀⟩
      have hm1 : w.edgeMult (w.edgeAt k₀) = 1 := (Finset.mem_filter.mp hk₀).2
      have huniq : ∃ i₀ : Fin 1, ∃ k₁ ∈ (Finset.univ : Finset (Fin (2 * p))),
          (∀ i : Fin 1, ∀ k ∈ (Finset.univ : Finset (Fin (2 * p))),
            e k = e k₁ → i = i₀ ∧ k = k₁) ∧
          ∫ ω, Z (e k₁).1 (e k₁).2 ω ∂P = 0 := by
        refine ⟨0, k₀, Finset.mem_univ _, fun i k _ he_eq ↦ ?_, hZ.integral_entry_eq_zero _ _⟩
        refine ⟨Subsingleton.elim i 0, ?_⟩
        have hed : w.edgeAt k = w.edgeAt k₀ := he_eq |> he_inj
        have hmem1 : k ∈ Finset.univ.filter (fun j ↦ w.edgeAt j = w.edgeAt k₀) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hed⟩
        have hmem0 : k₀ ∈ Finset.univ.filter (fun j ↦ w.edgeAt j = w.edgeAt k₀) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        rw [BipartiteClosedWalk.edgeMult_eq_card_filter_edgeAt] at hm1
        rcases Finset.card_eq_one.mp hm1 with ⟨j, hj⟩
        rw [hj, Finset.mem_singleton] at hmem1 hmem0
        exact hmem1.trans hmem0.symm
      have hZ_int : ∀ ab : ℕ × ℕ, Integrable (Z ab.1 ab.2) P := fun ab ↦
        hZ.integrable_entry ab.1 ab.2
      have hZ_pow : ∀ ab : ℕ × ℕ, Integrable (fun ω ↦ ‖Z ab.1 ab.2 ω‖ ^ (1 * (2 * p))) P :=
        fun ab ↦ by simpa using (h2p ab.1 ab.2).1
      simpa using integral_prod_dysonRe_eq_zero_of_unique_edge (X := fun ab ω ↦ Z ab.1 ab.2 ω)
        hZ_ind hZ_int hZ_pow (fun _ k ↦ s k) (fun _ k ↦ e k) (fun _ ↦ Finset.univ)
        (fun _ _ ↦ 0) huniq
    let f : Fin (2 * p) → Ω → 𝔽 := fun k ω ↦
      if k ∈ S₁ then walkStep (s k) (Z_til (e k).1 (e k).2 ω)
      else walkStep (s k) (Z_tr (e k).1 (e k).2 ω)
    let g : Fin (2 * p) → Ω → 𝔽 := fun k _ ↦
      if k ∈ S₁ then walkStep (s k) (μ (e k).1 (e k).2) else 0
    have hsplit : ∀ k ω, walkStep (s k) (Z_tr (e k).1 (e k).2 ω) = f k ω + g k ω := fun k ω ↦ by
      by_cases hk : k ∈ S₁
      · simp only [f, g, hk, ↓reduceIte]
        dsimp only [Z_tr, Z_til, μ]
        rw [← walkStep_add, truncArray_eq_recenteredTruncArray_add]
      · simp [f, g, hk]
    let term : Finset (Fin (2 * p)) → Ω → ℝ := fun T ω ↦
      dysonRe (List.ofFn fun k : Fin (2 * p) ↦ if k ∈ T then g k ω else f k ω).prod
    have hterm_meas : ∀ T, Measurable (term T) := fun T ↦ by
      refine continuous_dysonRe.measurable.comp (measurable_list_ofFn_prod_dyson fun k ↦ ?_)
      by_cases hkT : k ∈ T
      · simp only [hkT, ↓reduceIte]; exact measurable_const
      · by_cases hkS : k ∈ S₁
        · simp only [hkT, ↓reduceIte, f, hkS]
          exact measurable_walkStep (s k) (measurable_recenteredTruncArray hZ.2.2.1 P L τ _ _)
        · simp only [hkT, ↓reduceIte, f, hkS]
          exact measurable_walkStep (s k) (measurable_truncArray hZ.2.2.1 L τ _ _)
    have hterm_bd : ∀ T ω, |term T ω| ≤ (2 * L ^ τ) ^ (2 * p) := fun T ω ↦ by
      refine (abs_dysonRe_list_prod_le _).trans ?_
      simp only [List.map_ofFn, List.prod_ofFn, Function.comp_def]
      calc
        ∏ k : Fin (2 * p), ‖if k ∈ T then g k ω else f k ω‖
            ≤ ∏ _k : Fin (2 * p), (2 * L ^ τ) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
              fun k _ ↦ by
                split_ifs with hkT
                · dsimp [g]; split_ifs
                  · rw [norm_walkStep]
                    exact (hZ.norm_truncShift_le_one L τ _ _).trans (by linarith)
                  · rw [norm_zero]; linarith
                · dsimp [f]; split_ifs
                  · rw [norm_walkStep]; exact hZ.norm_recenteredTruncArray_le hL hτ_pos.le _ _ ω
                  · rw [norm_walkStep]
                    exact (norm_truncArray_le Z (by positivity) _ _ ω).trans (by linarith)
        _ = (2 * L ^ τ) ^ (2 * p) := by simp
    have hint_term : ∀ T, Integrable (term T) P := fun T ↦
      Integrable.of_bound (hterm_meas T).aestronglyMeasurable ((2 * L ^ τ) ^ (2 * p))
        (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hterm_bd T ω)
    have hsum_eq : (∫ ω, dysonRe (List.ofFn fun k : Fin (2 * p) ↦
        walkStep (s k) (Z_tr (e k).1 (e k).2 ω)).prod ∂P) =
        ∑ T : Finset (Fin (2 * p)), ∫ ω, term T ω ∂P := by
      have hpt : ∀ ω, dysonRe (List.ofFn fun k : Fin (2 * p) ↦
          walkStep (s k) (Z_tr (e k).1 (e k).2 ω)).prod =
          ∑ T : Finset (Fin (2 * p)), term T ω := fun ω ↦ by
        simp_rw [hsplit, list_ofFn_prod_add, map_sum]
        rfl
      simp_rw [hpt]
      exact integral_finsetSum _ fun T _ ↦ hint_term T
    have hvanish : ∀ T : Finset (Fin (2 * p)), T ≠ S₁ → ∫ ω, term T ω ∂P = 0 := by
      intro T hne
      by_cases hsub : T ⊆ S₁
      · have hssub : T ⊂ S₁ := ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
        obtain ⟨k₀, hk₀S, hk₀T⟩ := Finset.exists_of_ssubset hssub
        let X : ℕ × ℕ → Ω → 𝔽 := fun ab ω ↦
          if ∃ k ∈ S₁, e k = ab then Z_til ab.1 ab.2 ω else Z_tr ab.1 ab.2 ω
        have hX_meas : ∀ a b, Measurable (X (a, b)) := fun a b ↦ by
          by_cases h : ∃ k ∈ S₁, e k = (a, b)
          · simpa [X, h] using measurable_recenteredTruncArray hZ.2.2.1 P L τ a b
          · simpa [X, h] using measurable_truncArray hZ.2.2.1 L τ a b
        have hX_ind : IsIndependentDysonArray (fun a b ω ↦ X (a, b) ω) P := by
          refine ⟨hZ_ind.1, hX_meas, ?_⟩
          let φ : ℕ × ℕ → 𝔽 → 𝔽 := fun ab x ↦
            if ∃ k ∈ S₁, e k = ab then
              (if ‖x‖ ≤ L ^ τ then x else 0) - truncShift Z P L τ ab.1 ab.2
            else if ‖x‖ ≤ L ^ τ then x else 0
          have hφ : ∀ ab, Measurable (φ ab) := fun ab ↦ by
            have htr : Measurable fun x : 𝔽 ↦ if ‖x‖ ≤ L ^ τ then x else 0 :=
              measurable_id.ite (continuous_norm.measurable measurableSet_Iic) measurable_const
            by_cases h : ∃ k ∈ S₁, e k = ab
            · let _ := secondCountableTopology_dyson 𝔽
              have hsub : Measurable fun x : 𝔽 ↦
                  (if ‖x‖ ≤ L ^ τ then x else 0) - truncShift Z P L τ ab.1 ab.2 :=
                htr.sub measurable_const
              simpa only [φ, h, ↓reduceIte] using hsub
            · simpa [φ, h] using htr
          have hcomp := hZ_ind.2.2.comp φ hφ
          convert hcomp using 2 with ab ω
          dsimp [X, φ, Z_til, Z_tr, recenteredTruncArray_def, truncArray_def]
          split_ifs <;> rfl
        have hX_bd : ∀ ab ω, ‖X ab ω‖ ≤ 2 * L ^ τ := fun ab ω ↦ by
          dsimp [X]; split_ifs
          · exact hZ.norm_recenteredTruncArray_le hL hτ_pos.le _ _ ω
          · exact (norm_truncArray_le Z (by positivity) _ _ ω).trans (by linarith)
        have hX_int : ∀ ab, Integrable (X ab) P := fun ab ↦
          Integrable.of_bound (aestronglyMeasurable_dyson (hX_meas ab.1 ab.2)) (2 * L ^ τ)
            (Filter.Eventually.of_forall fun ω ↦ hX_bd ab ω)
        have hX_pow : ∀ ab, Integrable (fun ω ↦ ‖X ab ω‖ ^ (1 * (2 * p))) P := fun ab ↦
          Integrable.of_bound
            ((continuous_norm.pow _).measurable.comp (hX_meas ab.1 ab.2)).aestronglyMeasurable
            ((2 * L ^ τ) ^ (2 * p)) (Filter.Eventually.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
              simpa only [one_mul] using pow_le_pow_left₀ (norm_nonneg _) (hX_bd ab ω) (2 * p))
        have hterm_eq : ∀ ω, term T ω = ∏ _i : Fin 1, dysonRe (List.ofFn fun k : Fin (2 * p) ↦
            walkStep (s k) (if k ∈ Tᶜ then X (e k) ω else μ (e k).1 (e k).2)).prod := by
          intro ω
          rw [Fin.prod_univ_one]
          dsimp [term]; congr 2; apply List.ofFn_inj.mpr; ext k
          by_cases hkT : k ∈ T
          · have hkS : k ∈ S₁ := hsub hkT
            have hnc : k ∉ Tᶜ := Finset.notMem_compl.mpr hkT
            simp [hkT, hnc, g, hkS]
          · have hmem : k ∈ Tᶜ := Finset.mem_compl.mpr hkT
            simp only [hkT, hmem, ↓reduceIte, f, X]
            by_cases hkS : k ∈ S₁
            · have hex : ∃ k' ∈ S₁, e k' = e k := ⟨k, hkS, rfl⟩
              simp [hkS, hex]
            · have hnex : ¬ ∃ k' ∈ S₁, e k' = e k := by
                rintro ⟨k', hk'S, heq⟩
                have hm1 : w.edgeMult (w.edgeAt k') = 1 := (Finset.mem_filter.mp hk'S).2
                have hed : w.edgeAt k = w.edgeAt k' := he_inj heq.symm
                have hmem1 : k ∈ Finset.univ.filter (fun j ↦ w.edgeAt j = w.edgeAt k') :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hed⟩
                have hmem0 : k' ∈ Finset.univ.filter (fun j ↦ w.edgeAt j = w.edgeAt k') :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
                rw [BipartiteClosedWalk.edgeMult_eq_card_filter_edgeAt] at hm1
                rcases Finset.card_eq_one.mp hm1 with ⟨j, hj⟩
                rw [hj, Finset.mem_singleton] at hmem1 hmem0
                exact hkS (hmem1.trans hmem0.symm ▸ hk'S)
              simp [hkS, hnex]
        simp_rw [hterm_eq]
        refine integral_prod_dysonRe_eq_zero_of_unique_edge hX_ind hX_int hX_pow
          (fun _ k ↦ s k) (fun _ k ↦ e k) (fun _ ↦ Tᶜ) (fun _ k ↦ μ (e k).1 (e k).2) ?_
        refine ⟨0, k₀, Finset.mem_compl.mpr hk₀T, fun i k _ he_eq ↦ ?_, ?_⟩
        · refine ⟨Subsingleton.elim i 0, ?_⟩
          have hm1 : w.edgeMult (w.edgeAt k₀) = 1 := (Finset.mem_filter.mp hk₀S).2
          have hed : w.edgeAt k = w.edgeAt k₀ := he_inj he_eq
          have hmem1 : k ∈ Finset.univ.filter (fun j ↦ w.edgeAt j = w.edgeAt k₀) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hed⟩
          have hmem0 : k₀ ∈ Finset.univ.filter (fun j ↦ w.edgeAt j = w.edgeAt k₀) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          rw [BipartiteClosedWalk.edgeMult_eq_card_filter_edgeAt] at hm1
          rcases Finset.card_eq_one.mp hm1 with ⟨j, hj⟩
          rw [hj, Finset.mem_singleton] at hmem1 hmem0
          exact hmem1.trans hmem0.symm
        · have hex : ∃ k' ∈ S₁, e k' = e k₀ := ⟨k₀, hk₀S, rfl⟩
          simpa [X, hex, Z_til] using integral_recenteredTruncArray_eq_zero hZ.2.2.1 L τ _ _
      · rw [Finset.subset_iff] at hsub
        push Not at hsub
        rcases hsub with ⟨k_bad, hkT, hkS⟩
        have hzero_term : ∀ ω, term T ω = 0 := fun ω ↦ by
          dsimp [term]
          have h0 : (0 : 𝔽) ∈ List.ofFn (fun k : Fin (2 * p) ↦ if k ∈ T then g k ω else f k ω) :=
            List.mem_ofFn.mpr ⟨k_bad, by simp [hkT, g, hkS]⟩
          rw [List.prod_eq_zero h0, map_zero]
        simp [hzero_term]
    rw [hZ_zero, zero_sub, abs_neg, hsum_eq, Finset.sum_eq_single S₁
      (fun T _ hne ↦ hvanish T hne) (fun h ↦ absurd (Finset.mem_univ S₁) h)]
    have hS₁_eq : ∀ ω, term S₁ ω = ∏ _i : Fin 1, dysonRe (List.ofFn fun k : Fin (2 * p) ↦
        walkStep (s k) (if k ∈ S₁ᶜ then Z_tr (e k).1 (e k).2 ω else μ (e k).1 (e k).2)).prod :=
      fun ω ↦ by
        rw [Fin.prod_univ_one]
        dsimp [term]; congr 2; apply List.ofFn_inj.mpr; ext k
        by_cases hk : k ∈ S₁
        · have hnc : k ∉ S₁ᶜ := Finset.notMem_compl.mpr hk
          simp [hk, hnc, g]
        · have hc : k ∈ S₁ᶜ := Finset.mem_compl.mpr hk
          simp [hk, hc, f]
    simp_rw [hS₁_eq]
    have hZ_tr_ind := hZ_ind.truncArray L τ
    have hZ_tr_pow : ∀ ab : ℕ × ℕ, Integrable (fun ω ↦ ‖Z_tr ab.1 ab.2 ω‖ ^ (1 * (2 * p))) P :=
      fun ab ↦ by simpa using (hZ_pow_any Z_tr (norm_truncArray_le_norm Z L τ)
        (measurable_truncArray hZ.2.2.1 L τ) ab (2 * p) le_rfl).1
    have habs := abs_integral_prod_dysonRe_le (X := fun ab ω ↦ Z_tr ab.1 ab.2 ω)
      hZ_tr_ind hZ_tr_pow (fun _ k ↦ s k) (fun _ k ↦ e k) (fun _ ↦ S₁ᶜ)
      (fun _ k ↦ μ (e k).1 (e k).2)
    let idxSet := Finset.univ.sigma (fun _ : Fin 1 ↦ S₁ᶜ)
    let E_all := idxSet.image fun x ↦ e x.2
    let mult : ℕ × ℕ → ℕ := fun ab ↦ (idxSet.filter fun x ↦ e x.2 = ab).card
    have hshift_prod : (∏ i : Fin 1, ∏ k ∈ (S₁ᶜ : Finset (Fin (2 * p)))ᶜ, ‖μ (e k).1 (e k).2‖) ≤
        (max M 1) ^ (2 * p) * L ^ (-((S₁.card : ℝ) * (τ * (3 + ε)))) := by
      rw [Fin.prod_univ_one, compl_compl]
      have h1 : ∏ k ∈ S₁, ‖μ (e k).1 (e k).2‖ ≤
          ∏ _k ∈ S₁, (max M 1 * L ^ (-(τ * (3 + ε)))) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦
          (hZ.norm_truncShift_le hL_pos τ _ _).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hL_pos.le _))
      calc
        ∏ k ∈ S₁, ‖μ (e k).1 (e k).2‖
            ≤ (max M 1 * L ^ (-(τ * (3 + ε)))) ^ S₁.card := h1.trans_eq (Finset.prod_const _)
        _ = (max M 1) ^ S₁.card * L ^ (-((S₁.card : ℝ) * (τ * (3 + ε)))) := by
              rw [mul_pow, ← Real.rpow_natCast (L ^ (-(τ * (3 + ε)))), ← Real.rpow_mul hL_pos.le,
                neg_mul, mul_comm (S₁.card : ℝ)]
        _ ≤ (max M 1) ^ (2 * p) * L ^ (-((S₁.card : ℝ) * (τ * (3 + ε)))) :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (le_max_right _ _)
                  ((Finset.card_le_univ S₁).trans_eq (Fintype.card_fin _)))
                (Real.rpow_nonneg hL_pos.le _)
    have hmom_prod : (∏ ab ∈ E_all, ∫ ω, ‖Z_tr ab.1 ab.2 ω‖ ^ mult ab ∂P) ≤
        (1 + M₂') ^ (2 * p) := by
      have hmult_le : ∀ ab, mult ab ≤ 2 * p := fun ab ↦ by
        refine (Finset.card_filter_le _ _).trans ?_
        calc
          idxSet.card ≤ (Finset.univ : Finset (Σ _ : Fin 1, Fin (2 * p))).card :=
              Finset.card_le_univ _
          _ = 2 * p := by simp
      have hE_card : E_all.card ≤ 2 * p :=
        Finset.card_image_le.trans ((Finset.card_le_univ _).trans_eq (by simp))
      calc
        ∏ ab ∈ E_all, ∫ ω, ‖Z_tr ab.1 ab.2 ω‖ ^ mult ab ∂P
            ≤ ∏ _ab ∈ E_all, (1 + M₂') := Finset.prod_le_prod₀
              (fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)
              fun ab _ ↦ (hZ_pow_any Z_tr (norm_truncArray_le_norm Z L τ)
                (measurable_truncArray hZ.2.2.1 L τ) ab (mult ab) (hmult_le ab)).2
        _ = (1 + M₂') ^ E_all.card := Finset.prod_const _
        _ ≤ (1 + M₂') ^ (2 * p) := pow_le_pow_right₀ (by linarith) hE_card
    have hv_le_E : w.vertexFinset.card ≤ w.edgeFinset.card := by
      have hconn := w.connected_induce_vertexFinset hp
      have hEV : edgeEndpoints w.edgeFinset ⊆ w.vertexFinset := by
        rw [edgeEndpoints_edgeFinset w]
      have hle1 := card_le_card_edgeFinset_add_one_of_connected hEV hconn
      by_contra hlt
      push Not at hlt
      have heq : w.edgeFinset.card + 1 = w.vertexFinset.card := by omega
      have htree := isTree_induce_bipartiteEdgeGraph_of_card_eq hEV hconn heq
      rcases hS₁ with ⟨k₀, hk₀⟩
      have hm1 : w.edgeMult (w.edgeAt k₀) = 1 := (Finset.mem_filter.mp hk₀).2
      have he_mem : w.edgeAt k₀ ∈ w.edgeFinset :=
        w.edgeFinset_eq_image_edgeAt ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k₀)
      have hbr := not_reachable_erase_of_isTree hEV htree he_mem
      have heven := w.even_edgeMult_of_bridge Finset.Subset.rfl hbr
      omega
    have h2E_le : 2 * w.edgeFinset.card ≤ 2 * p + S₁.card := by
      let E₁ := w.edgeFinset.filter fun ed ↦ w.edgeMult ed = 1
      let E₂ := w.edgeFinset.filter fun ed ↦ 2 ≤ w.edgeMult ed
      have hE_part : w.edgeFinset = E₁ ∪ E₂ := by
        ext ed
        simp only [E₁, E₂, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro h
          have hpos : 0 < w.edgeMult ed := by
            by_contra h0
            have h0' : w.edgeMult ed = 0 := by omega
            exact (w.edgeMult_eq_zero_iff_notMem ed).mp h0' h
          by_cases h1 : w.edgeMult ed = 1
          · exact Or.inl ⟨h, h1⟩
          · exact Or.inr ⟨h, by omega⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hE_disj : Disjoint E₁ E₂ := by
        rw [Finset.disjoint_left]
        intro ed h1 h2
        have a1 := (Finset.mem_filter.mp h1).2
        have a2 := (Finset.mem_filter.mp h2).2
        omega
      have hE₁_card : E₁.card = S₁.card := by
        refine (Finset.card_bij (fun k _ ↦ w.edgeAt k) ?_ ?_ ?_).symm
        · intro k hk
          exact Finset.mem_filter.mpr
            ⟨w.edgeFinset_eq_image_edgeAt ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k),
             (Finset.mem_filter.mp hk).2⟩
        · intro k₁ hk₁ k₂ hk₂ heq
          have hm1 := (Finset.mem_filter.mp hk₁).2
          rw [BipartiteClosedWalk.edgeMult_eq_card_filter_edgeAt] at hm1
          rcases Finset.card_eq_one.mp hm1 with ⟨j, hj⟩
          have h1 : k₁ ∈ Finset.univ.filter (fun i ↦ w.edgeAt i = w.edgeAt k₁) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          have h2 : k₂ ∈ Finset.univ.filter (fun i ↦ w.edgeAt i = w.edgeAt k₁) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
          rw [hj, Finset.mem_singleton] at h1 h2
          exact h1.trans h2.symm
        · intro ed hed
          rcases Finset.mem_image.mp
              (w.edgeFinset_eq_image_edgeAt ▸ (Finset.mem_filter.mp hed).1) with ⟨k, _, rfl⟩
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hed).2⟩, rfl⟩
      have hsum : ∑ ed ∈ w.edgeFinset, w.edgeMult ed = 2 * p := w.sum_edgeMult_eq
      rw [hE_part, Finset.sum_union hE_disj] at hsum
      have hsum1 : ∑ ed ∈ E₁, w.edgeMult ed = E₁.card := by
        calc
          ∑ ed ∈ E₁, w.edgeMult ed = ∑ _ed ∈ E₁, 1 :=
              Finset.sum_congr rfl fun ed hed ↦ (Finset.mem_filter.mp hed).2
          _ = E₁.card := by simp
      have hsum2 : 2 * E₂.card ≤ ∑ ed ∈ E₂, w.edgeMult ed := by
        calc
          2 * E₂.card = ∑ _ed ∈ E₂, 2 := by simp [mul_comm]
          _ ≤ ∑ ed ∈ E₂, w.edgeMult ed :=
              Finset.sum_le_sum fun ed hed ↦ (Finset.mem_filter.mp hed).2
      have hcard_union : w.edgeFinset.card = E₁.card + E₂.card := by
        rw [hE_part, Finset.card_union_of_disjoint hE_disj]
      omega
    have hk₁ : 1 ≤ S₁.card := hS₁.card_pos
    have hexp_le : L⁻¹ ^ p * L ^ (-((S₁.card : ℝ) * (τ * (3 + ε)))) ≤
        L ^ (-δ₀ - (w.vertexFinset.card : ℝ)) := by
      rw [inv_pow, ← Real.rpow_natCast L p, ← Real.rpow_neg hL_pos.le, ← Real.rpow_add hL_pos]
      refine Real.rpow_le_rpow_of_exponent_le hL ?_
      have hv_real : 2 * (w.vertexFinset.card : ℝ) ≤ 2 * (p : ℝ) + (S₁.card : ℝ) := by
        exact_mod_cast (show 2 * w.vertexFinset.card ≤ 2 * p + S₁.card by omega)
      have hk_real : 1 ≤ (S₁.card : ℝ) := by exact_mod_cast hk₁
      have hneg : 1 / 2 - (3 + ε) * τ ≤ -δ₀ := hδ1
      have hneg0 : 0 ≤ ((S₁.card : ℝ) - 1) * ((3 + ε) * τ - 1 / 2) :=
        mul_nonneg (by linarith) (by linarith [half_sub_three_add_mul_truncTau_neg hZ.1])
      linarith
    calc
      L⁻¹ ^ p * |∫ ω, ∏ _i : Fin 1, dysonRe (List.ofFn fun k ↦
          walkStep (s k) (if k ∈ S₁ᶜ then Z_tr (e k).1 (e k).2 ω else μ (e k).1 (e k).2)).prod ∂P|
          ≤ L⁻¹ ^ p * ((∏ i : Fin 1, ∏ k ∈ (S₁ᶜ : Finset (Fin (2 * p)))ᶜ, ‖μ (e k).1 (e k).2‖) *
              ∏ ab ∈ E_all, ∫ ω, ‖Z_tr ab.1 ab.2 ω‖ ^ mult ab ∂P) :=
            mul_le_mul_of_nonneg_left habs (pow_nonneg (inv_nonneg.mpr hL_pos.le) _)
      _ ≤ L⁻¹ ^ p * (((max M 1) ^ (2 * p) * L ^ (-((S₁.card : ℝ) * (τ * (3 + ε))))) *
              (1 + M₂') ^ (2 * p)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hshift_prod hmom_prod
              (Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)
              (mul_nonneg (pow_nonneg (by positivity) _) (Real.rpow_nonneg hL_pos.le _)))
              (pow_nonneg (inv_nonneg.mpr hL_pos.le) _)
      _ = ((max M 1) ^ (2 * p) * (1 + M₂') ^ (2 * p)) *
            (L⁻¹ ^ p * L ^ (-((S₁.card : ℝ) * (τ * (3 + ε))))) := by ring
      _ ≤ ((max M 1) ^ (2 * p) * (1 + M₂') ^ (2 * p)) * L ^ (-δ₀ - (w.vertexFinset.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ C₀ * L ^ (-δ₀ - (w.vertexFinset.card : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hL_pos.le _)
            have h1 : 1 ≤ (2 ^ (2 * p) : ℝ) := one_le_pow₀ (by norm_num)
            have h2 : (max M 1) ^ (2 * p) * (1 + M₂') ^ (2 * p) ≤
                2 ^ (2 * p) * (max M 1) ^ (2 * p) * (1 + M₂') ^ (2 * p) := by
              have hmul : 1 * ((max M 1) ^ (2 * p) * (1 + M₂') ^ (2 * p)) ≤
                  2 ^ (2 * p) * ((max M 1) ^ (2 * p) * (1 + M₂') ^ (2 * p)) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
              simpa [one_mul, mul_assoc] using hmul
            dsimp [C₀, M₂']
            linarith [show 0 ≤ 2 * (1 + M₂') ^ (2 * p) +
              2 * (2 * p : ℝ) * max M 1 * (1 + max M 1) ^ (2 * p) by positivity]
  · have hmult_ge2 : ∀ ed ∈ w.edgeFinset, 2 ≤ w.edgeMult ed := by
      intro ed hed
      rcases Finset.mem_image.mp (w.edgeFinset_eq_image_edgeAt ▸ hed) with ⟨k, _, rfl⟩
      have hnk : k ∉ S₁ := fun hk ↦ hS₁ ⟨k, hk⟩
      have hne1 : w.edgeMult (w.edgeAt k) ≠ 1 := by simpa [S₁] using hnk
      have hpos : 0 < w.edgeMult (w.edgeAt k) := by
        by_contra h0
        have h0' : w.edgeMult (w.edgeAt k) = 0 := by omega
        exact (w.edgeMult_eq_zero_iff_notMem _).mp h0' hed
      omega
    have hv_le_add1 : w.vertexFinset.card ≤ w.edgeFinset.card + 1 :=
      card_le_card_edgeFinset_add_one_of_connected
        (by rw [edgeEndpoints_edgeFinset w]) (w.connected_induce_vertexFinset hp)
    have h2E_le : 2 * w.edgeFinset.card ≤ 2 * p := by
      calc
        2 * w.edgeFinset.card = ∑ _ed ∈ w.edgeFinset, 2 := by simp [mul_comm]
        _ ≤ ∑ ed ∈ w.edgeFinset, w.edgeMult ed := Finset.sum_le_sum fun ed hed ↦ hmult_ge2 ed hed
        _ = 2 * p := w.sum_edgeMult_eq
    have hv_le_p1 : w.vertexFinset.card ≤ p + 1 := by omega
    by_cases hv_lt : w.vertexFinset.card ≤ p - 1
    · have hZ_pow : ∀ ab : ℕ × ℕ, Integrable (fun ω ↦ ‖Z ab.1 ab.2 ω‖ ^ (1 * (2 * p))) P :=
        fun ab ↦ by simpa using (h2p ab.1 ab.2).1
      have hZ_tr_pow : ∀ ab : ℕ × ℕ,
          Integrable (fun ω ↦ ‖Z_tr ab.1 ab.2 ω‖ ^ (1 * (2 * p))) P :=
        fun ab ↦ by simpa using (hZ_pow_any Z_tr (norm_truncArray_le_norm Z L τ)
          (measurable_truncArray hZ.2.2.1 L τ) ab (2 * p) le_rfl).1
      have habsZ := abs_integral_prod_dysonRe_le (X := fun ab ω ↦ Z ab.1 ab.2 ω)
        hZ_ind hZ_pow (fun _ k ↦ s k) (fun _ k ↦ e k) (fun _ ↦ Finset.univ) (fun _ _ ↦ 0)
      have habsZtr := abs_integral_prod_dysonRe_le (X := fun ab ω ↦ Z_tr ab.1 ab.2 ω)
        (hZ_ind.truncArray L τ) hZ_tr_pow (fun _ k ↦ s k) (fun _ k ↦ e k) (fun _ ↦ Finset.univ)
        (fun _ _ ↦ 0)
      let idxSet := Finset.univ.sigma (fun _ : Fin 1 ↦ (Finset.univ : Finset (Fin (2 * p))))
      let E_all := idxSet.image fun x ↦ e x.2
      let mult : ℕ × ℕ → ℕ := fun ab ↦ (idxSet.filter fun x ↦ e x.2 = ab).card
      have hmult_le : ∀ ab, mult ab ≤ 2 * p := fun ab ↦
        (Finset.card_filter_le _ _).trans ((Finset.card_le_univ _).trans_eq (by simp))
      have hE_card : E_all.card ≤ 2 * p :=
        Finset.card_image_le.trans ((Finset.card_le_univ _).trans_eq (by simp))
      have hprod_Z : (∏ ab ∈ E_all, ∫ ω, ‖Z ab.1 ab.2 ω‖ ^ mult ab ∂P) ≤ (1 + M₂') ^ (2 * p) := by
        calc
          ∏ ab ∈ E_all, ∫ ω, ‖Z ab.1 ab.2 ω‖ ^ mult ab ∂P
              ≤ ∏ _ab ∈ E_all, (1 + M₂') := Finset.prod_le_prod₀
                (fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)
                fun ab _ ↦ (hZ_pow_any Z (fun _ _ _ ↦ le_rfl) hZ.2.2.1 ab (mult ab)
                  (hmult_le ab)).2
          _ = (1 + M₂') ^ E_all.card := Finset.prod_const _
          _ ≤ (1 + M₂') ^ (2 * p) := pow_le_pow_right₀ (by linarith) hE_card
      have hprod_Ztr : (∏ ab ∈ E_all, ∫ ω, ‖Z_tr ab.1 ab.2 ω‖ ^ mult ab ∂P) ≤
          (1 + M₂') ^ (2 * p) := by
        calc
          ∏ ab ∈ E_all, ∫ ω, ‖Z_tr ab.1 ab.2 ω‖ ^ mult ab ∂P
              ≤ ∏ _ab ∈ E_all, (1 + M₂') := Finset.prod_le_prod₀
                (fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)
                fun ab _ ↦ (hZ_pow_any Z_tr (norm_truncArray_le_norm Z L τ)
                  (measurable_truncArray hZ.2.2.1 L τ) ab (mult ab) (hmult_le ab)).2
          _ = (1 + M₂') ^ E_all.card := Finset.prod_const _
          _ ≤ (1 + M₂') ^ (2 * p) := pow_le_pow_right₀ (by linarith) hE_card
      have hZ_le : |∫ ω, dysonRe (List.ofFn fun k : Fin (2 * p) ↦
          walkStep (s k) (Z (e k).1 (e k).2 ω)).prod ∂P| ≤ (1 + M₂') ^ (2 * p) := by
        have hpre : (∏ _i : Fin 1, ∏ _k ∈ (Finset.univ : Finset (Fin (2 * p)))ᶜ, ‖(0 : 𝔽)‖) *
            ∏ ab ∈ E_all, ∫ ω, ‖Z ab.1 ab.2 ω‖ ^ mult ab ∂P ≤ (1 + M₂') ^ (2 * p) := by
          simpa only [Finset.compl_univ, Finset.prod_empty, Finset.prod_const_one, one_mul]
            using hprod_Z
        have habs' : |∫ ω, ∏ _i : Fin 1, dysonRe (List.ofFn fun k ↦
            walkStep (s k) (if k ∈ (Finset.univ : Finset (Fin (2 * p))) then Z (e k).1 (e k).2 ω
              else 0)).prod ∂P| ≤ (1 + M₂') ^ (2 * p) :=
          habsZ.trans hpre
        simpa only [Fin.prod_univ_one, Finset.mem_univ, ↓reduceIte] using habs'
      have hZtr_le : |∫ ω, dysonRe (List.ofFn fun k : Fin (2 * p) ↦
          walkStep (s k) (Z_tr (e k).1 (e k).2 ω)).prod ∂P| ≤ (1 + M₂') ^ (2 * p) := by
        have hpre : (∏ _i : Fin 1, ∏ _k ∈ (Finset.univ : Finset (Fin (2 * p)))ᶜ, ‖(0 : 𝔽)‖) *
            ∏ ab ∈ E_all, ∫ ω, ‖Z_tr ab.1 ab.2 ω‖ ^ mult ab ∂P ≤ (1 + M₂') ^ (2 * p) := by
          simpa only [Finset.compl_univ, Finset.prod_empty, Finset.prod_const_one, one_mul]
            using hprod_Ztr
        have habs' : |∫ ω, ∏ _i : Fin 1, dysonRe (List.ofFn fun k ↦
            walkStep (s k) (if k ∈ (Finset.univ : Finset (Fin (2 * p))) then
              Z_tr (e k).1 (e k).2 ω else 0)).prod ∂P| ≤ (1 + M₂') ^ (2 * p) :=
          habsZtr.trans hpre
        simpa only [Fin.prod_univ_one, Finset.mem_univ, ↓reduceIte] using habs'
      have hexp_le : L⁻¹ ^ p ≤ L ^ (-δ₀ - (w.vertexFinset.card : ℝ)) := by
        rw [inv_pow, ← Real.rpow_natCast L p, ← Real.rpow_neg hL_pos.le]
        refine Real.rpow_le_rpow_of_exponent_le hL ?_
        have hvp : w.vertexFinset.card + 1 ≤ p := by omega
        have hvp' : (w.vertexFinset.card : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hvp
        linarith
      calc
        L⁻¹ ^ p * |∫ ω, dysonRe (List.ofFn fun k ↦ walkStep (s k) (Z (e k).1 (e k).2 ω)).prod ∂P -
            ∫ ω, dysonRe (List.ofFn fun k ↦
              walkStep (s k) (Z_tr (e k).1 (e k).2 ω)).prod ∂P|
            ≤ L⁻¹ ^ p * (|∫ ω, dysonRe (List.ofFn fun k ↦
                  walkStep (s k) (Z (e k).1 (e k).2 ω)).prod ∂P| +
                |∫ ω, dysonRe (List.ofFn fun k ↦
                  walkStep (s k) (Z_tr (e k).1 (e k).2 ω)).prod ∂P|) :=
              mul_le_mul_of_nonneg_left (abs_sub _ _) (pow_nonneg (inv_nonneg.mpr hL_pos.le) _)
        _ ≤ L⁻¹ ^ p * (2 * (1 + M₂') ^ (2 * p)) :=
              mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (inv_nonneg.mpr hL_pos.le) _)
        _ = (2 * (1 + M₂') ^ (2 * p)) * L⁻¹ ^ p := by ring
        _ ≤ (2 * (1 + M₂') ^ (2 * p)) * L ^ (-δ₀ - (w.vertexFinset.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ ≤ C₀ * L ^ (-δ₀ - (w.vertexFinset.card : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hL_pos.le _)
              dsimp [C₀, M₂']
              linarith [show 0 ≤ 2 ^ (2 * p) * (max M 1) ^ (2 * p) * (1 + M₂') ^ (2 * p) +
                2 * (2 * p : ℝ) * max M 1 * (1 + max M 1) ^ (2 * p) by positivity]
    · push Not at hv_lt
      let E_Z : Finset (ℕ × ℕ) := Finset.univ.image e
      let mult : ℕ × ℕ → ℕ := fun ab ↦ (Finset.univ.filter fun k : Fin (2 * p) ↦ e k = ab).card
      have hmult_ab_le4 : ∀ ab ∈ E_Z, mult ab ≤ 4 := by
        intro ab hab
        rcases Finset.mem_image.mp hab with ⟨k₀, _, rfl⟩
        have hm_eq : mult (e k₀) = w.edgeMult (w.edgeAt k₀) := by
          rw [BipartiteClosedWalk.edgeMult_eq_card_filter_edgeAt]
          refine congrArg Finset.card (Finset.filter_congr fun k _ ↦ ?_)
          simp [e, he_inj.eq_iff]
        have hsum_ex :
            ∑ ed ∈ w.edgeFinset, (w.edgeMult ed - 2) = 2 * p - 2 * w.edgeFinset.card := by
          have hadd : ∑ ed ∈ w.edgeFinset, (w.edgeMult ed - 2) + 2 * w.edgeFinset.card =
              ∑ ed ∈ w.edgeFinset, w.edgeMult ed := by
            calc
              ∑ ed ∈ w.edgeFinset, (w.edgeMult ed - 2) + 2 * w.edgeFinset.card
                  = ∑ ed ∈ w.edgeFinset, ((w.edgeMult ed - 2) + 2) := by
                    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
              _ = ∑ ed ∈ w.edgeFinset, w.edgeMult ed := Finset.sum_congr rfl fun ed hed ↦ by
                    have := hmult_ge2 ed hed; omega
          rw [w.sum_edgeMult_eq] at hadd
          omega
        have hle_sum : w.edgeMult (w.edgeAt k₀) - 2 ≤ ∑ ed ∈ w.edgeFinset, (w.edgeMult ed - 2) :=
          Finset.single_le_sum (f := fun ed ↦ w.edgeMult ed - 2) (fun _ _ ↦ Nat.zero_le _)
            (w.edgeFinset_eq_image_edgeAt ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k₀))
        omega
      have hE_Z_card : E_Z.card ≤ p := by
        have hE_img : E_Z = w.edgeFinset.image (fun ed ↦ (ρ ed.1, γ ed.2)) := by
          rw [w.edgeFinset_eq_image_edgeAt]
          ext ab
          simp [E_Z, e]
        rw [hE_img]
        exact Finset.card_image_le.trans (by omega)
      have hprod_Z_eq : ∀ ω, (∏ k : Fin (2 * p), ‖Z (e k).1 (e k).2 ω‖) =
          ∏ ab ∈ E_Z, ‖Z ab.1 ab.2 ω‖ ^ mult ab := fun ω ↦ by
        rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := E_Z) (g := e)
          (fun k _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ k))]
        refine Finset.prod_congr rfl fun ab _ ↦ ?_
        calc
          ∏ k ∈ Finset.univ.filter (fun k ↦ e k = ab), ‖Z (e k).1 (e k).2 ω‖
              = ∏ _k ∈ Finset.univ.filter (fun k ↦ e k = ab), ‖Z ab.1 ab.2 ω‖ :=
                Finset.prod_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
          _ = ‖Z ab.1 ab.2 ω‖ ^ mult ab := Finset.prod_const _
      have hint_Zprod : Integrable (fun ω ↦ dysonRe (List.ofFn fun k : Fin (2 * p) ↦
          walkStep (s k) (Z (e k).1 (e k).2 ω)).prod) P := by
        have hm : Measurable fun ω ↦ dysonRe (List.ofFn fun k : Fin (2 * p) ↦
            walkStep (s k) (Z (e k).1 (e k).2 ω)).prod :=
          continuous_dysonRe.measurable.comp (measurable_list_ofFn_prod_dyson fun k ↦
            measurable_walkStep (s k) (hZ.2.2.1 _ _))
        have hint_p := integrable_finset_prod_of_pow (M := 2 * p) (by simp)
          (fun k ↦ continuous_norm.measurable.comp (hZ.2.2.1 (e k).1 (e k).2))
          (fun k ↦ by simpa [Real.norm_of_nonneg (norm_nonneg _)] using (h2p (e k).1 (e k).2).1)
          (Finset.univ : Finset (Fin (2 * p)))
        refine hint_p.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs]
        refine (abs_dysonRe_list_prod_le _).trans ?_
        simp [List.map_ofFn, List.prod_ofFn, Function.comp_def, norm_walkStep]
      have hint_Ztrprod : Integrable (fun ω ↦ dysonRe (List.ofFn fun k : Fin (2 * p) ↦
          walkStep (s k) (Z_tr (e k).1 (e k).2 ω)).prod) P :=
        Integrable.of_bound (continuous_dysonRe.measurable.comp (measurable_list_ofFn_prod_dyson
          fun k ↦ measurable_walkStep (s k)
            (measurable_truncArray hZ.2.2.1 L τ _ _))).aestronglyMeasurable
          ((L ^ τ) ^ (2 * p)) (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]
            refine (abs_dysonRe_list_prod_le _).trans ?_
            simp only [List.map_ofFn, List.prod_ofFn, Function.comp_def, norm_walkStep]
            calc
              ∏ k : Fin (2 * p), ‖Z_tr (e k).1 (e k).2 ω‖
                  ≤ ∏ _k : Fin (2 * p), L ^ τ := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
                    fun k _ ↦ norm_truncArray_le Z (by positivity) _ _ ω
              _ = (L ^ τ) ^ (2 * p) := by simp)
      let f_ind : E_Z → E_Z → 𝔽 → ℝ := fun ab₀ ab y ↦
        if ab.val = ab₀.val then (if L ^ τ < ‖y‖ then ‖y‖ ^ mult ab.val else 0)
        else ‖y‖ ^ mult ab.val
      have hpt_diff : ∀ ω, |dysonRe (List.ofFn fun k : Fin (2 * p) ↦
            walkStep (s k) (Z (e k).1 (e k).2 ω)).prod -
          dysonRe (List.ofFn fun k : Fin (2 * p) ↦
            walkStep (s k) (Z_tr (e k).1 (e k).2 ω)).prod| ≤
          ∑ ab₀ : E_Z, 2 * ∏ ab : E_Z, f_ind ab₀ ab (Z ab.val.1 ab.val.2 ω) := by
        intro ω
        by_cases hall : ∀ ab ∈ E_Z, ‖Z ab.1 ab.2 ω‖ ≤ L ^ τ
        · have heq : (fun k : Fin (2 * p) ↦ walkStep (s k) (Z_tr (e k).1 (e k).2 ω)) =
              fun k ↦ walkStep (s k) (Z (e k).1 (e k).2 ω) := by
            ext k
            dsimp only [Z_tr]
            rw [truncArray_of_norm_le
              (hall (e k) (Finset.mem_image_of_mem _ (Finset.mem_univ k)))]
          rw [heq, sub_self, abs_zero]
          refine Finset.sum_nonneg fun ab₀ _ ↦ mul_nonneg (by norm_num) (Finset.prod_nonneg
            fun ab _ ↦ by dsimp [f_ind]; split_ifs <;> positivity)
        · push Not at hall
          rcases hall with ⟨ab₀, hab₀, hgt⟩
          have hle_prod : |dysonRe (List.ofFn fun k : Fin (2 * p) ↦
              walkStep (s k) (Z (e k).1 (e k).2 ω)).prod -
            dysonRe (List.ofFn fun k : Fin (2 * p) ↦
              walkStep (s k) (Z_tr (e k).1 (e k).2 ω)).prod| ≤
              2 * ∏ ab : E_Z, f_ind ⟨ab₀, hab₀⟩ ab (Z ab.val.1 ab.val.2 ω) := by
            have hZ_b := abs_dysonRe_list_prod_le (List.ofFn fun k : Fin (2 * p) ↦
              walkStep (s k) (Z (e k).1 (e k).2 ω))
            have hZtr_b := abs_dysonRe_list_prod_le (List.ofFn fun k : Fin (2 * p) ↦
              walkStep (s k) (Z_tr (e k).1 (e k).2 ω))
            simp only [List.map_ofFn, List.prod_ofFn, Function.comp_def, norm_walkStep]
              at hZ_b hZtr_b
            have hZtr_le : ∏ k : Fin (2 * p), ‖Z_tr (e k).1 (e k).2 ω‖ ≤
                ∏ k : Fin (2 * p), ‖Z (e k).1 (e k).2 ω‖ :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
                fun k _ ↦ norm_truncArray_le_norm Z L τ _ _ ω
            have hprod_ind : (∏ k : Fin (2 * p), ‖Z (e k).1 (e k).2 ω‖) =
                ∏ ab : E_Z, f_ind ⟨ab₀, hab₀⟩ ab (Z ab.val.1 ab.val.2 ω) := by
              rw [hprod_Z_eq, ← Finset.prod_coe_sort E_Z]
              refine Finset.prod_congr rfl fun ab _ ↦ ?_
              dsimp [f_ind]
              split_ifs with heq hgt'
              · rfl
              · exact absurd (heq ▸ hgt) hgt'
              · rfl
            calc
              |dysonRe _ - dysonRe _| ≤ |dysonRe _| + |dysonRe _| := abs_sub _ _
              _ ≤ 2 * ∏ k : Fin (2 * p), ‖Z (e k).1 (e k).2 ω‖ := by linarith
              _ = 2 * ∏ ab : E_Z, f_ind ⟨ab₀, hab₀⟩ ab (Z ab.val.1 ab.val.2 ω) := by rw [hprod_ind]
          exact hle_prod.trans (Finset.single_le_sum (f := fun ab₀ : E_Z ↦
            2 * ∏ ab : E_Z, f_ind ab₀ ab (Z ab.val.1 ab.val.2 ω))
            (fun ab₀ _ ↦ mul_nonneg (by norm_num) (Finset.prod_nonneg
              fun ab _ ↦ by dsimp [f_ind]; split_ifs <;> positivity))
            (Finset.mem_univ (⟨ab₀, hab₀⟩ : E_Z)))
      have hint_ab₀ : ∀ ab₀ : E_Z,
          Integrable (fun ω ↦ 2 * ∏ ab : E_Z, f_ind ab₀ ab (Z ab.val.1 ab.val.2 ω)) P := by
        intro ab₀
        have hle_dom : ∀ ω, 2 * ∏ ab : E_Z, f_ind ab₀ ab (Z ab.val.1 ab.val.2 ω) ≤
            2 * ∏ k : Fin (2 * p), ‖Z (e k).1 (e k).2 ω‖ := fun ω ↦ by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [hprod_Z_eq, ← Finset.prod_coe_sort E_Z]
          refine Finset.prod_le_prod₀
            (fun ab _ ↦ by dsimp [f_ind]; split_ifs <;> positivity)
            fun ab _ ↦ by
              dsimp [f_ind]
              split_ifs
              · exact le_rfl
              · exact pow_nonneg (norm_nonneg _) _
              · exact le_rfl
        have hm : Measurable fun ω ↦ 2 * ∏ ab : E_Z, f_ind ab₀ ab (Z ab.val.1 ab.val.2 ω) := by
          refine measurable_const.mul (Finset.measurable_prod _ fun ab _ ↦ ?_)
          dsimp [f_ind]; split_ifs
          · exact ((continuous_norm.pow _).measurable.comp (hZ.2.2.1 _ _)).ite
              ((continuous_norm.measurable.comp (hZ.2.2.1 _ _)) measurableSet_Ioi) measurable_const
          · exact (continuous_norm.pow _).measurable.comp (hZ.2.2.1 _ _)
        have hint_dom := (integrable_finset_prod_of_pow (M := 2 * p) (by simp)
          (fun k ↦ continuous_norm.measurable.comp (hZ.2.2.1 (e k).1 (e k).2))
          (fun k ↦ by simpa [Real.norm_of_nonneg (norm_nonneg _)] using (h2p (e k).1 (e k).2).1)
          (Finset.univ : Finset (Fin (2 * p)))).const_mul 2
        refine hint_dom.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (Finset.prod_nonneg
          fun ab _ ↦ by dsimp [f_ind]; split_ifs <;> positivity))]
        exact hle_dom ω
      have hind_sub : iIndepFun (fun (ab : E_Z) ω ↦ Z ab.val.1 ab.val.2 ω) P :=
        hZ_ind.2.2.precomp (g := fun (ab : E_Z) ↦ ab.val) (fun _ _ h ↦ Subtype.ext h)
      have hterm_ab₀ : ∀ ab₀ : E_Z,
          (∫ ω, 2 * ∏ ab : E_Z, f_ind ab₀ ab (Z ab.val.1 ab.val.2 ω) ∂P) =
          2 * (∫ ω, (if L ^ τ < ‖Z ab₀.val.1 ab₀.val.2 ω‖ then
              ‖Z ab₀.val.1 ab₀.val.2 ω‖ ^ mult ab₀.val else 0) ∂P) *
            ∏ ab ∈ Finset.univ.erase ab₀, ∫ ω, ‖Z ab.val.1 ab.val.2 ω‖ ^ mult ab.val ∂P := by
        intro ab₀
        have hm_f : ∀ ab : E_Z, Measurable (f_ind ab₀ ab) := fun ab ↦ by
          dsimp [f_ind]; split_ifs
          · exact (continuous_norm.pow _).measurable.ite
              (continuous_norm.measurable measurableSet_Ioi) measurable_const
          · exact continuous_norm.pow _ |>.measurable
        rw [integral_const_mul, hind_sub.integral_fun_prod_comp (f := f_ind ab₀)
          (fun ab ↦ (hZ.2.2.1 ab.val.1 ab.val.2).aemeasurable)
          (fun ab ↦ (hm_f ab).aestronglyMeasurable),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ ab₀)]
        have h0 : (∫ ω, f_ind ab₀ ab₀ (Z ab₀.val.1 ab₀.val.2 ω) ∂P) =
            ∫ ω, (if L ^ τ < ‖Z ab₀.val.1 ab₀.val.2 ω‖ then ‖Z ab₀.val.1 ab₀.val.2 ω‖ ^ mult ab₀.val
              else 0) ∂P := by
          congr 1; ext ω; simp [f_ind]
        have hrest : (∏ ab ∈ Finset.univ.erase ab₀, ∫ ω, f_ind ab₀ ab (Z ab.val.1 ab.val.2 ω) ∂P) =
            ∏ ab ∈ Finset.univ.erase ab₀, ∫ ω, ‖Z ab.val.1 ab.val.2 ω‖ ^ mult ab.val ∂P := by
          refine Finset.prod_congr rfl fun ab hab ↦ ?_
          have hne : ab ≠ ab₀ := (Finset.mem_erase.mp hab).1
          simp [f_ind, hne]
        rw [h0, hrest, mul_assoc]
      by_cases hv_eq : w.vertexFinset.card = p
      · have hsum_le : |∫ ω, dysonRe (List.ofFn fun k : Fin (2 * p) ↦
            walkStep (s k) (Z (e k).1 (e k).2 ω)).prod ∂P -
          ∫ ω, dysonRe (List.ofFn fun k : Fin (2 * p) ↦
            walkStep (s k) (Z_tr (e k).1 (e k).2 ω)).prod ∂P| ≤
            2 * (p : ℝ) * max M 1 * (1 + max M 1) ^ (2 * p) * L ^ (-(ε * τ)) := by
          have habs_int : |∫ ω, dysonRe (List.ofFn fun k ↦
                walkStep (s k) (Z (e k).1 (e k).2 ω)).prod ∂P -
              ∫ ω, dysonRe (List.ofFn fun k ↦
                walkStep (s k) (Z_tr (e k).1 (e k).2 ω)).prod ∂P| ≤
              ∑ ab₀ : E_Z, ∫ ω, 2 * ∏ ab : E_Z, f_ind ab₀ ab (Z ab.val.1 ab.val.2 ω) ∂P := by
            rw [← integral_sub hint_Zprod hint_Ztrprod]
            refine abs_integral_le_integral_abs.trans ?_
            rw [← integral_finsetSum _ fun ab₀ _ ↦ hint_ab₀ ab₀]
            exact integral_mono (hint_Zprod.sub hint_Ztrprod).abs
              (integrable_finsetSum _ fun ab₀ _ ↦ hint_ab₀ ab₀) hpt_diff
          refine habs_int.trans ?_
          have h_each : ∀ ab₀ : E_Z,
              (∫ ω, 2 * ∏ ab : E_Z, f_ind ab₀ ab (Z ab.val.1 ab.val.2 ω) ∂P) ≤
                2 * max M 1 * (1 + max M 1) ^ (2 * p) * L ^ (-(ε * τ)) := by
            intro ab₀
            rw [hterm_ab₀ ab₀]
            have hm4 := hmult_ab_le4 ab₀.val ab₀.property
            have htail : (∫ ω, (if L ^ τ < ‖Z ab₀.val.1 ab₀.val.2 ω‖ then
                ‖Z ab₀.val.1 ab₀.val.2 ω‖ ^ mult ab₀.val else 0) ∂P) ≤
                max M 1 * L ^ (-(ε * τ)) := by
              have h1 := hZ.integral_norm_pow_indicator_gt_le (τ := τ) hL_pos
                ab₀.val.1 ab₀.val.2 hm4
              have hexp : -((4 + ε - (mult ab₀.val : ℝ)) * τ) ≤ -(ε * τ) := by
                have : (mult ab₀.val : ℝ) ≤ 4 := by exact_mod_cast hm4
                nlinarith [hτ_pos]
              exact h1.trans (mul_le_mul (le_max_left _ _)
                (Real.rpow_le_rpow_of_exponent_le hL hexp)
                (Real.rpow_nonneg hL_pos.le _) (by positivity))
            have hprod_rest : (∏ ab ∈ Finset.univ.erase ab₀,
                ∫ ω, ‖Z ab.val.1 ab.val.2 ω‖ ^ mult ab.val ∂P) ≤
                (1 + max M 1) ^ (2 * p) := by
              have hcard_er : (Finset.univ.erase ab₀).card ≤ 2 * p := by
                have := Finset.card_erase_le (a := ab₀) (s := (Finset.univ : Finset E_Z))
                simp only [Finset.card_univ, Fintype.card_coe] at this
                omega
              calc
                ∏ ab ∈ Finset.univ.erase ab₀, ∫ ω, ‖Z ab.val.1 ab.val.2 ω‖ ^ mult ab.val ∂P
                    ≤ ∏ _ab ∈ Finset.univ.erase ab₀, (1 + max M 1) := Finset.prod_le_prod₀
                      (fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)
                      fun ab _ ↦ (hZ.integral_norm_pow_le_of_le_four ab.val.1 ab.val.2
                        (hmult_ab_le4 ab.val ab.property)).trans
                        (add_le_add_right (le_max_left _ _) 1)
                _ = (1 + max M 1) ^ (Finset.univ.erase ab₀).card := Finset.prod_const _
                _ ≤ (1 + max M 1) ^ (2 * p) :=
                    pow_le_pow_right₀ (by linarith [le_max_right M 1]) hcard_er
            calc
              2 * (∫ ω, (if L ^ τ < ‖Z ab₀.val.1 ab₀.val.2 ω‖ then
                    ‖Z ab₀.val.1 ab₀.val.2 ω‖ ^ mult ab₀.val else 0) ∂P) *
                  ∏ ab ∈ Finset.univ.erase ab₀, ∫ ω, ‖Z ab.val.1 ab.val.2 ω‖ ^ mult ab.val ∂P
                  ≤ 2 * (max M 1 * L ^ (-(ε * τ))) * (1 + max M 1) ^ (2 * p) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left htail (by norm_num)) hprod_rest
                      (Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
                        pow_nonneg (norm_nonneg _) _) (by positivity)
              _ = 2 * max M 1 * (1 + max M 1) ^ (2 * p) * L ^ (-(ε * τ)) := by ring
          calc
            ∑ ab₀ : E_Z, ∫ ω, 2 * ∏ ab : E_Z, f_ind ab₀ ab (Z ab.val.1 ab.val.2 ω) ∂P
                ≤ ∑ _ab₀ : E_Z, (2 * max M 1 * (1 + max M 1) ^ (2 * p) * L ^ (-(ε * τ))) :=
                  Finset.sum_le_sum fun ab₀ _ ↦ h_each ab₀
            _ = (E_Z.card : ℝ) * (2 * max M 1 * (1 + max M 1) ^ (2 * p) * L ^ (-(ε * τ))) := by
                  simp [Finset.sum_const]
            _ ≤ (p : ℝ) * (2 * max M 1 * (1 + max M 1) ^ (2 * p) * L ^ (-(ε * τ))) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hE_Z_card) (by positivity)
            _ = 2 * (p : ℝ) * max M 1 * (1 + max M 1) ^ (2 * p) * L ^ (-(ε * τ)) := by ring
        have hexp_le : L⁻¹ ^ p * L ^ (-(ε * τ)) ≤ L ^ (-δ₀ - (w.vertexFinset.card : ℝ)) := by
          rw [inv_pow, ← Real.rpow_natCast L p, ← Real.rpow_neg hL_pos.le, ← Real.rpow_add hL_pos]
          refine Real.rpow_le_rpow_of_exponent_le hL ?_
          rw [hv_eq]; linarith [hδ3]
        calc
          L⁻¹ ^ p * |∫ ω, dysonRe (List.ofFn fun k ↦ walkStep (s k) (Z (e k).1 (e k).2 ω)).prod ∂P -
              ∫ ω, dysonRe (List.ofFn fun k ↦ walkStep (s k) (Z_tr (e k).1 (e k).2 ω)).prod ∂P|
              ≤ L⁻¹ ^ p * (2 * (p : ℝ) * max M 1 * (1 + max M 1) ^ (2 * p) * L ^ (-(ε * τ))) :=
                mul_le_mul_of_nonneg_left hsum_le (pow_nonneg (inv_nonneg.mpr hL_pos.le) _)
          _ = (2 * (p : ℝ) * max M 1 * (1 + max M 1) ^ (2 * p)) * (L⁻¹ ^ p * L ^ (-(ε * τ))) := by
                ring
          _ ≤ (2 * (p : ℝ) * max M 1 * (1 + max M 1) ^ (2 * p)) *
                L ^ (-δ₀ - (w.vertexFinset.card : ℝ)) :=
                mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ ≤ C₀ * L ^ (-δ₀ - (w.vertexFinset.card : ℝ)) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hL_pos.le _)
                dsimp [C₀, M₂']
                have hp_le : (p : ℝ) ≤ (2 * p : ℝ) := by linarith [show (0 : ℝ) ≤ p by positivity]
                have h1 : 2 * (p : ℝ) * max M 1 * (1 + max M 1) ^ (2 * p) ≤
                    2 * (2 * p : ℝ) * max M 1 * (1 + max M 1) ^ (2 * p) := by gcongr
                linarith [show 0 ≤ 2 ^ (2 * p) * (max M 1) ^ (2 * p) * (1 + M₂') ^ (2 * p) +
                  2 * (1 + M₂') ^ (2 * p) by positivity]
      · have hv_eq_p1 : w.vertexFinset.card = p + 1 := by omega
        have hE_eq_p : w.edgeFinset.card = p := by omega
        have hmult_eq2 : ∀ ab ∈ E_Z, mult ab = 2 := by
          intro ab hab
          rcases Finset.mem_image.mp hab with ⟨k₀, _, rfl⟩
          have hm_eq : mult (e k₀) = w.edgeMult (w.edgeAt k₀) := by
            rw [BipartiteClosedWalk.edgeMult_eq_card_filter_edgeAt]
            refine congrArg Finset.card (Finset.filter_congr fun k _ ↦ ?_)
            simp [e, he_inj.eq_iff]
          have hsum_ex : ∑ ed ∈ w.edgeFinset, (w.edgeMult ed - 2) = 0 := by
            have hadd : ∑ ed ∈ w.edgeFinset, (w.edgeMult ed - 2) + 2 * w.edgeFinset.card =
                ∑ ed ∈ w.edgeFinset, w.edgeMult ed := by
              calc
                ∑ ed ∈ w.edgeFinset, (w.edgeMult ed - 2) + 2 * w.edgeFinset.card
                    = ∑ ed ∈ w.edgeFinset, ((w.edgeMult ed - 2) + 2) := by
                      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
                _ = ∑ ed ∈ w.edgeFinset, w.edgeMult ed := Finset.sum_congr rfl fun ed hed ↦ by
                      have := hmult_ge2 ed hed; omega
            rw [w.sum_edgeMult_eq, hE_eq_p] at hadd; omega
          have hle_sum : w.edgeMult (w.edgeAt k₀) - 2 ≤ ∑ ed ∈ w.edgeFinset, (w.edgeMult ed - 2) :=
            Finset.single_le_sum (f := fun ed ↦ w.edgeMult ed - 2) (fun _ _ ↦ Nat.zero_le _)
              (w.edgeFinset_eq_image_edgeAt ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k₀))
          have hge2 := hmult_ge2 _
            (w.edgeFinset_eq_image_edgeAt ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k₀))
          omega
        have hsum_le : |∫ ω, dysonRe (List.ofFn fun k : Fin (2 * p) ↦
            walkStep (s k) (Z (e k).1 (e k).2 ω)).prod ∂P -
          ∫ ω, dysonRe (List.ofFn fun k : Fin (2 * p) ↦
            walkStep (s k) (Z_tr (e k).1 (e k).2 ω)).prod ∂P| ≤
            2 * (p : ℝ) * max M 1 * L ^ (-((2 + ε) * τ)) := by
          have habs_int : |∫ ω, dysonRe (List.ofFn fun k ↦
                walkStep (s k) (Z (e k).1 (e k).2 ω)).prod ∂P -
              ∫ ω, dysonRe (List.ofFn fun k ↦
                walkStep (s k) (Z_tr (e k).1 (e k).2 ω)).prod ∂P| ≤
              ∑ ab₀ : E_Z, ∫ ω, 2 * ∏ ab : E_Z, f_ind ab₀ ab (Z ab.val.1 ab.val.2 ω) ∂P := by
            rw [← integral_sub hint_Zprod hint_Ztrprod]
            refine abs_integral_le_integral_abs.trans ?_
            rw [← integral_finsetSum _ fun ab₀ _ ↦ hint_ab₀ ab₀]
            exact integral_mono (hint_Zprod.sub hint_Ztrprod).abs
              (integrable_finsetSum _ fun ab₀ _ ↦ hint_ab₀ ab₀) hpt_diff
          refine habs_int.trans ?_
          have h_each : ∀ ab₀ : E_Z,
              (∫ ω, 2 * ∏ ab : E_Z, f_ind ab₀ ab (Z ab.val.1 ab.val.2 ω) ∂P) ≤
                2 * max M 1 * L ^ (-((2 + ε) * τ)) := by
            intro ab₀
            rw [hterm_ab₀ ab₀]
            have hm0 := hmult_eq2 ab₀.val ab₀.property
            have htail : (∫ ω, (if L ^ τ < ‖Z ab₀.val.1 ab₀.val.2 ω‖ then
                ‖Z ab₀.val.1 ab₀.val.2 ω‖ ^ mult ab₀.val else 0) ∂P) ≤
                max M 1 * L ^ (-((2 + ε) * τ)) := by
              rw [hm0]
              have h1 := hZ.integral_norm_pow_indicator_gt_le (τ := τ) hL_pos ab₀.val.1 ab₀.val.2
                (k := 2) (by omega)
              rw [show (4 : ℝ) + ε - (2 : ℕ) = 2 + ε by push_cast; ring] at h1
              exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
                (Real.rpow_nonneg hL_pos.le _))
            have hprod_rest : (∏ ab ∈ Finset.univ.erase ab₀,
                ∫ ω, ‖Z ab.val.1 ab.val.2 ω‖ ^ mult ab.val ∂P) = 1 := by
              refine Finset.prod_eq_one fun ab _ ↦ ?_
              rw [hmult_eq2 ab.val ab.property]
              exact hZ.integral_norm_sq_eq_one ab.val.1 ab.val.2
            rw [hprod_rest, mul_one, mul_assoc 2 (max M 1) _]
            exact mul_le_mul_of_nonneg_left htail (by norm_num)
          calc
            ∑ ab₀ : E_Z, ∫ ω, 2 * ∏ ab : E_Z, f_ind ab₀ ab (Z ab.val.1 ab.val.2 ω) ∂P
                ≤ ∑ _ab₀ : E_Z, (2 * max M 1 * L ^ (-((2 + ε) * τ))) :=
                  Finset.sum_le_sum fun ab₀ _ ↦ h_each ab₀
            _ = (E_Z.card : ℝ) * (2 * max M 1 * L ^ (-((2 + ε) * τ))) := by simp [Finset.sum_const]
            _ ≤ (p : ℝ) * (2 * max M 1 * L ^ (-((2 + ε) * τ))) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hE_Z_card) (by positivity)
            _ = 2 * (p : ℝ) * max M 1 * L ^ (-((2 + ε) * τ)) := by ring
        have hexp_le : L⁻¹ ^ p * L ^ (-((2 + ε) * τ)) ≤ L ^ (-δ₀ - (w.vertexFinset.card : ℝ)) := by
          rw [inv_pow, ← Real.rpow_natCast L p, ← Real.rpow_neg hL_pos.le, ← Real.rpow_add hL_pos]
          refine Real.rpow_le_rpow_of_exponent_le hL ?_
          rw [hv_eq_p1]; push_cast; linarith [hδ4]
        calc
          L⁻¹ ^ p * |∫ ω, dysonRe (List.ofFn fun k ↦ walkStep (s k) (Z (e k).1 (e k).2 ω)).prod ∂P -
              ∫ ω, dysonRe (List.ofFn fun k ↦ walkStep (s k) (Z_tr (e k).1 (e k).2 ω)).prod ∂P|
              ≤ L⁻¹ ^ p * (2 * (p : ℝ) * max M 1 * L ^ (-((2 + ε) * τ))) :=
                mul_le_mul_of_nonneg_left hsum_le (pow_nonneg (inv_nonneg.mpr hL_pos.le) _)
          _ = (2 * (p : ℝ) * max M 1) * (L⁻¹ ^ p * L ^ (-((2 + ε) * τ))) := by ring
          _ ≤ (2 * (p : ℝ) * max M 1) * L ^ (-δ₀ - (w.vertexFinset.card : ℝ)) :=
                mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ ≤ C₀ * L ^ (-δ₀ - (w.vertexFinset.card : ℝ)) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hL_pos.le _)
                dsimp [C₀, M₂']
                have h1p : (1 : ℝ) ≤ 1 + max M 1 := by linarith [le_max_right M 1]
                have hpow1 : (1 : ℝ) ≤ (1 + max M 1) ^ (2 * p) := one_le_pow₀ h1p
                have h2 : 2 * (p : ℝ) * max M 1 ≤
                    2 * (2 * p : ℝ) * max M 1 * (1 + max M 1) ^ (2 * p) := by
                  have hle1 : 2 * (p : ℝ) * max M 1 ≤ 2 * (2 * p : ℝ) * max M 1 := by
                    nlinarith [le_max_right M 1]
                  calc
                    2 * (p : ℝ) * max M 1 ≤ 2 * (2 * p : ℝ) * max M 1 := hle1
                    _ = (2 * (2 * p : ℝ) * max M 1) * 1 := (mul_one _).symm
                    _ ≤ (2 * (2 * p : ℝ) * max M 1) * (1 + max M 1) ^ (2 * p) :=
                        mul_le_mul_of_nonneg_left hpow1 (by positivity)
                linarith [show 0 ≤ 2 ^ (2 * p) * (max M 1) ^ (2 * p) * (1 + M₂') ^ (2 * p) +
                  2 * (1 + M₂') ^ (2 * p) by positivity]

theorem abs_integral_wishartTraceStat_sub_truncArray_le {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽]
    [BorelSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽} {ε M M₂ : ℝ} (hZ_ind : IsIndependentDysonArray Z P)
    (hZ : HasDysonEntryMoments Z P ε M) {p : ℕ} (hp : 0 < p)
    (h2p : ∀ a b, Integrable (fun ω ↦ ‖Z a b ω‖ ^ (2 * p)) P ∧ ∫ ω, ‖Z a b ω‖ ^ (2 * p) ∂P ≤ M₂)
    {L : ℝ} (hL : 1 ≤ L) {m n : ℕ} {C : ℝ}
    (hm : (m : ℝ) ≤ C * L) (hn : (n : ℝ) ≤ C * L)
    (ρ : Fin m ↪ ℕ) (γ : Fin n ↪ ℕ) :
    let τ := truncTau ε
    let δ₀ := min (min (-(1 / 2 - (3 + ε) * τ)) 1) (min (ε * τ) (-(1 - (2 + ε) * τ)))
    let C₀ := 2 ^ (2 * p) * (max M 1) ^ (2 * p) * (1 + max M₂ 0) ^ (2 * p) +
      2 * (1 + max M₂ 0) ^ (2 * p) + 2 * (2 * p : ℝ) * max M 1 * (1 + max M 1) ^ (2 * p)
    |∫ ω, wishartTraceStat L (submatrixArray Z ρ γ ω) p ∂P -
      ∫ ω, wishartTraceStat L (submatrixArray (truncArray Z L τ) ρ γ ω) p ∂P| ≤
      ((1 * p + 1 : ℝ) ^ 2 * ((1 * p : ℝ) ^ (2 * 1 * p) * (max C 1) ^ (2 * p) * C₀)) *
        L ^ (-δ₀) := by
  intro τ δ₀ C₀
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let Z_tr := truncArray Z L τ
  let Walk := BipartiteClosedWalk (Fin m) (Fin n) p
  let s : Fin (2 * p) → Bool := fun k ↦ decide (k.val % 2 = 0)
  have hint_Z : ∀ w : Walk, Integrable (fun ω ↦ dysonRe (List.ofFn fun k : Fin (2 * p) ↦
      walkStep (s k) (Z (ρ (w.edgeAt k).1) (γ (w.edgeAt k).2) ω)).prod) P := fun w ↦ by
    have hm_w : Measurable fun ω ↦ dysonRe (List.ofFn fun k : Fin (2 * p) ↦
        walkStep (s k) (Z (ρ (w.edgeAt k).1) (γ (w.edgeAt k).2) ω)).prod :=
      continuous_dysonRe.measurable.comp (measurable_list_ofFn_prod_dyson fun k ↦
        measurable_walkStep (s k) (hZ.2.2.1 _ _))
    have hint_p := integrable_finset_prod_of_pow (M := 2 * p) (by simp)
      (fun k ↦ continuous_norm.measurable.comp (hZ.2.2.1 (ρ (w.edgeAt k).1) (γ (w.edgeAt k).2)))
      (fun k ↦ by simpa [Real.norm_of_nonneg (norm_nonneg _)] using
        (h2p (ρ (w.edgeAt k).1) (γ (w.edgeAt k).2)).1) (Finset.univ : Finset (Fin (2 * p)))
    refine hint_p.mono' hm_w.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_dysonRe_list_prod_le _).trans ?_
    simp [List.map_ofFn, List.prod_ofFn, Function.comp_def, norm_walkStep]
  have hint_Ztr : ∀ w : Walk, Integrable (fun ω ↦ dysonRe (List.ofFn fun k : Fin (2 * p) ↦
      walkStep (s k) (Z_tr (ρ (w.edgeAt k).1) (γ (w.edgeAt k).2) ω)).prod) P := fun w ↦ by
    have hm_w : Measurable fun ω ↦ dysonRe (List.ofFn fun k : Fin (2 * p) ↦
        walkStep (s k) (Z_tr (ρ (w.edgeAt k).1) (γ (w.edgeAt k).2) ω)).prod :=
      continuous_dysonRe.measurable.comp (measurable_list_ofFn_prod_dyson fun k ↦
        measurable_walkStep (s k) (measurable_truncArray hZ.2.2.1 L τ _ _))
    exact Integrable.of_bound hm_w.aestronglyMeasurable ((L ^ τ) ^ (2 * p))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        refine (abs_dysonRe_list_prod_le _).trans ?_
        simp only [List.map_ofFn, List.prod_ofFn, Function.comp_def, norm_walkStep]
        calc
          ∏ k : Fin (2 * p), ‖Z_tr (ρ (w.edgeAt k).1) (γ (w.edgeAt k).2) ω‖
              ≤ ∏ _k : Fin (2 * p), L ^ τ := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
                fun k _ ↦ norm_truncArray_le Z (by positivity) _ _ ω
          _ = (L ^ τ) ^ (2 * p) := by simp)
  have heq_Z : ∫ ω, wishartTraceStat L (submatrixArray Z ρ γ ω) p ∂P =
      L⁻¹ ^ p * ∑ w : Walk, ∫ ω, dysonRe (List.ofFn fun k : Fin (2 * p) ↦
        walkStep (s k) (Z (ρ (w.edgeAt k).1) (γ (w.edgeAt k).2) ω)).prod ∂P := by
    simp_rw [wishartTraceStat_submatrixArray_eq_walk_sum Z ρ γ L hp, integral_const_mul]
    rw [integral_finsetSum _ fun w _ ↦ hint_Z w]
  have heq_Ztr : ∫ ω, wishartTraceStat L (submatrixArray Z_tr ρ γ ω) p ∂P =
      L⁻¹ ^ p * ∑ w : Walk, ∫ ω, dysonRe (List.ofFn fun k : Fin (2 * p) ↦
        walkStep (s k) (Z_tr (ρ (w.edgeAt k).1) (γ (w.edgeAt k).2) ω)).prod ∂P := by
    simp_rw [wishartTraceStat_submatrixArray_eq_walk_sum Z_tr ρ γ L hp, integral_const_mul]
    rw [integral_finsetSum _ fun w _ ↦ hint_Ztr w]
  rw [heq_Z, heq_Ztr, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hL_pos.le) _)]
  have htri : L⁻¹ ^ p * |∑ w : Walk,
      (∫ ω, dysonRe (List.ofFn fun k ↦
          walkStep (s k) (Z (ρ (w.edgeAt k).1) (γ (w.edgeAt k).2) ω)).prod ∂P -
       ∫ ω, dysonRe (List.ofFn fun k ↦
          walkStep (s k) (Z_tr (ρ (w.edgeAt k).1) (γ (w.edgeAt k).2) ω)).prod ∂P)| ≤
      ∑ w : Fin 1 → Walk, L⁻¹ ^ p * |∫ ω, dysonRe (List.ofFn fun k ↦
        walkStep (s k) (Z (ρ ((w 0).edgeAt k).1) (γ ((w 0).edgeAt k).2) ω)).prod ∂P -
       ∫ ω, dysonRe (List.ofFn fun k ↦
        walkStep (s k) (Z_tr (ρ ((w 0).edgeAt k).1) (γ ((w 0).edgeAt k).2) ω)).prod ∂P| := by
    rw [← Finset.mul_sum, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) Walk).symm]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (pow_nonneg (inv_nonneg.mpr hL_pos.le) _)
  let B : ℕ → ℝ := fun v ↦ C₀ * L ^ (-δ₀ - (v : ℝ))
  have hC₀_nn : 0 ≤ C₀ := by
    have hM₂ : 0 ≤ 1 + max M₂ 0 := by linarith [le_max_right M₂ 0]
    positivity
  have hB0 : ∀ v, 0 ≤ B v := fun v ↦ mul_nonneg hC₀_nn (Real.rpow_nonneg hL_pos.le _)
  have hw_bd : ∀ w : Fin 1 → Walk, L⁻¹ ^ p * |∫ ω, dysonRe (List.ofFn fun k ↦
      walkStep (s k) (Z (ρ ((w 0).edgeAt k).1) (γ ((w 0).edgeAt k).2) ω)).prod ∂P -
     ∫ ω, dysonRe (List.ofFn fun k ↦
      walkStep (s k) (Z_tr (ρ ((w 0).edgeAt k).1) (γ ((w 0).edgeAt k).2) ω)).prod ∂P| ≤
      B (Finset.univ.biUnion fun i : Fin 1 ↦ (w i).vertexFinset).card := fun w ↦ by
    have huni : (Finset.univ.biUnion fun i : Fin 1 ↦ (w i).vertexFinset) = (w 0).vertexFinset := by
      simp
    rw [huni]
    exact abs_integral_walkProd_sub_truncArray_le hZ_ind hZ hp h2p hL ρ γ (w 0)
  have hsum_wf : ∑ w : Fin 1 → Walk, L⁻¹ ^ p * |∫ ω, dysonRe (List.ofFn fun k ↦
      walkStep (s k) (Z (ρ ((w 0).edgeAt k).1) (γ ((w 0).edgeAt k).2) ω)).prod ∂P -
     ∫ ω, dysonRe (List.ofFn fun k ↦
      walkStep (s k) (Z_tr (ρ ((w 0).edgeAt k).1) (γ ((w 0).edgeAt k).2) ω)).prod ∂P| ≤
      ∑ rv : Fin (1 * p + 1), ∑ cv : Fin (1 * p + 1),
        ((1 * p : ℝ) ^ (2 * 1 * p) * (m : ℝ) ^ rv.val * (n : ℝ) ^ cv.val) *
          B (rv.val + cv.val) := by
    simpa using sum_walkFamily_le_of_bound _ B hB0 hw_bd
  refine htri.trans (hsum_wf.trans ?_)
  calc
    ∑ rv : Fin (1 * p + 1), ∑ cv : Fin (1 * p + 1),
        ((1 * p : ℝ) ^ (2 * 1 * p) * (m : ℝ) ^ rv.val * (n : ℝ) ^ cv.val) * B (rv.val + cv.val)
        ≤ ∑ _rv : Fin (1 * p + 1), ∑ _cv : Fin (1 * p + 1),
            ((1 * p : ℝ) ^ (2 * 1 * p) * (max C 1) ^ (2 * p) * C₀ * L ^ (-δ₀)) := by
          refine Finset.sum_le_sum fun rv _ ↦ Finset.sum_le_sum fun cv _ ↦ ?_
          have hm_le : (m : ℝ) ^ rv.val ≤ (max C 1) ^ p * L ^ rv.val := by
            have h1 : (m : ℝ) ≤ max C 1 * L :=
              hm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL_pos.le)
            calc
              (m : ℝ) ^ rv.val ≤ (max C 1 * L) ^ rv.val := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _
              _ = (max C 1) ^ rv.val * L ^ rv.val := mul_pow _ _ _
              _ ≤ (max C 1) ^ p * L ^ rv.val := mul_le_mul_of_nonneg_right
                    (pow_le_pow_right₀ (le_max_right _ _) (by have := rv.isLt; omega))
                    (pow_nonneg hL_pos.le _)
          have hn_le : (n : ℝ) ^ cv.val ≤ (max C 1) ^ p * L ^ cv.val := by
            have h1 : (n : ℝ) ≤ max C 1 * L :=
              hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL_pos.le)
            calc
              (n : ℝ) ^ cv.val ≤ (max C 1 * L) ^ cv.val := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _
              _ = (max C 1) ^ cv.val * L ^ cv.val := mul_pow _ _ _
              _ ≤ (max C 1) ^ p * L ^ cv.val := mul_le_mul_of_nonneg_right
                    (pow_le_pow_right₀ (le_max_right _ _) (by have := cv.isLt; omega))
                    (pow_nonneg hL_pos.le _)
          have hL_cancel : L ^ rv.val * L ^ cv.val * L ^ (-δ₀ - ((rv.val + cv.val : ℕ) : ℝ)) =
              L ^ (-δ₀) := by
            rw [← pow_add, ← Real.rpow_natCast L (rv.val + cv.val), ← Real.rpow_add hL_pos]
            congr 1; ring
          dsimp [B]
          calc
            ((1 * p : ℝ) ^ (2 * 1 * p) * (m : ℝ) ^ rv.val * (n : ℝ) ^ cv.val) *
                (C₀ * L ^ (-δ₀ - ((rv.val + cv.val : ℕ) : ℝ)))
                ≤ ((1 * p : ℝ) ^ (2 * 1 * p) * ((max C 1) ^ p * L ^ rv.val) *
                    ((max C 1) ^ p * L ^ cv.val)) *
                    (C₀ * L ^ (-δ₀ - ((rv.val + cv.val : ℕ) : ℝ))) := by
                  gcongr
            _ = (1 * p : ℝ) ^ (2 * 1 * p) * (max C 1) ^ (2 * p) * C₀ *
                  (L ^ rv.val * L ^ cv.val * L ^ (-δ₀ - ((rv.val + cv.val : ℕ) : ℝ))) := by
                  rw [show 2 * p = p + p by ring, pow_add]; ring
            _ = (1 * p : ℝ) ^ (2 * 1 * p) * (max C 1) ^ (2 * p) * C₀ * L ^ (-δ₀) := by
                  rw [hL_cancel]
    _ = ((1 * p + 1 : ℝ) ^ 2 * ((1 * p : ℝ) ^ (2 * 1 * p) * (max C 1) ^ (2 * p) * C₀)) *
          L ^ (-δ₀) := by
        simp [Finset.sum_const, Finset.card_univ, sq]; ring

theorem tendsto_abs_integral_wishartTraceStat_sub_truncArray
    {ι Ω 𝔽 : Type*} {l : Filter ι} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {Z : ℕ → ℕ → Ω → 𝔽} {ε M M₂ : ℝ} (hZ_ind : IsIndependentDysonArray Z P)
    (hZ : HasDysonEntryMoments Z P ε M) {p : ℕ}
    (h2p : ∀ a b, Integrable (fun ω ↦ ‖Z a b ω‖ ^ (2 * p)) P ∧ ∫ ω, ‖Z a b ω‖ ^ (2 * p) ∂P ≤ M₂)
    {L : ι → ℝ} (hL : Tendsto L l atTop)
    {m n : ι → ℕ} (hm : ∃ C, ∀ᶠ i in l, (m i : ℝ) ≤ C * L i)
    (hn : ∃ C, ∀ᶠ i in l, (n i : ℝ) ≤ C * L i)
    (ρ : ∀ i, Fin (m i) ↪ ℕ) (γ : ∀ i, Fin (n i) ↪ ℕ) :
    Tendsto (fun i ↦
      |∫ ω, wishartTraceStat (L i) (submatrixArray Z (ρ i) (γ i) ω) p ∂P -
        ∫ ω, wishartTraceStat (L i)
          (submatrixArray (truncArray Z (L i) (truncTau ε)) (ρ i) (γ i) ω) p ∂P|)
      l (𝓝 0) := by
  by_cases hp : p = 0
  · subst hp
    simpa [wishartTraceStat_zero] using tendsto_const_nhds
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
  rcases hm with ⟨C₁, hC₁⟩
  rcases hn with ⟨C₂, hC₂⟩
  let C := max (max C₁ C₂) 0
  let τ := truncTau ε
  let δ₀ := min (min (-(1 / 2 - (3 + ε) * τ)) 1) (min (ε * τ) (-(1 - (2 + ε) * τ)))
  let C₀ := 2 ^ (2 * p) * (max M 1) ^ (2 * p) * (1 + max M₂ 0) ^ (2 * p) +
    2 * (1 + max M₂ 0) ^ (2 * p) + 2 * (2 * p : ℝ) * max M 1 * (1 + max M 1) ^ (2 * p)
  let Kconst : ℝ := (1 * p + 1 : ℝ) ^ 2 * ((1 * p : ℝ) ^ (2 * 1 * p) * (max C 1) ^ (2 * p) * C₀)
  have hδ₀_pos : 0 < δ₀ := by
    have h1 := half_sub_three_add_mul_truncTau_neg hZ.1
    have h2 : 0 < ε * τ := mul_pos hZ.1 (truncTau_pos hZ.1)
    have h3 := one_sub_two_add_mul_truncTau_neg hZ.1
    exact lt_min (lt_min (neg_pos.mpr h1) zero_lt_one) (lt_min h2 (neg_pos.mpr h3))
  have hpow0 : Tendsto (fun i ↦ Kconst * (L i) ^ (-δ₀)) l (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop hδ₀_pos).comp hL).const_mul Kconst
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hpow0
  filter_upwards [hL.eventually_ge_atTop 1, hC₁, hC₂] with i hiL him hin
  have hLpos : 0 < L i := by linarith
  have hm' : (m i : ℝ) ≤ C * L i :=
    him.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hLpos.le)
  have hn' : (n i : ℝ) ≤ C * L i :=
    hin.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hLpos.le)
  exact abs_integral_wishartTraceStat_sub_truncArray_le hZ_ind hZ hp_pos h2p hiL hm' hn'
    (ρ i) (γ i)

theorem tendsto_abs_integral_wishartTraceStat_sub_truncArray_of_le_two
    {ι Ω 𝔽 : Type*} {l : Filter ι} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {Z : ℕ → ℕ → Ω → 𝔽} {ε M : ℝ} (hZ_ind : IsIndependentDysonArray Z P)
    (hZ : HasDysonEntryMoments Z P ε M) {p : ℕ} (hp : p ≤ 2)
    {L : ι → ℝ} (hL : Tendsto L l atTop)
    {m n : ι → ℕ} (hm : ∃ C, ∀ᶠ i in l, (m i : ℝ) ≤ C * L i)
    (hn : ∃ C, ∀ᶠ i in l, (n i : ℝ) ≤ C * L i)
    (ρ : ∀ i, Fin (m i) ↪ ℕ) (γ : ∀ i, Fin (n i) ↪ ℕ) :
    Tendsto (fun i ↦
      |∫ ω, wishartTraceStat (L i) (submatrixArray Z (ρ i) (γ i) ω) p ∂P -
        ∫ ω, wishartTraceStat (L i)
          (submatrixArray (truncArray Z (L i) (truncTau ε)) (ρ i) (γ i) ω) p ∂P|)
      l (𝓝 0) :=
  tendsto_abs_integral_wishartTraceStat_sub_truncArray hZ_ind hZ (M₂ := 1 + M)
    (fun a b ↦ ⟨hZ.integrable_norm_pow_of_le_four a b (by omega),
      hZ.integral_norm_pow_le_of_le_four a b (by omega)⟩)
    hL hm hn ρ γ


end ProbabilityTheory
