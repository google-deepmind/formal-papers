module

public import PaperLib.Dynamics.Ergodic.SubadditiveOptimization.Minimax

/-!
# Subadditive Ergodic Optimization on Compact Metric Spaces

Top-level module re-exporting the foundational theory
(`PaperLib.Dynamics.Ergodic.SubadditiveOptimization.Basic`) and minimax/face results
(`PaperLib.Dynamics.Ergodic.SubadditiveOptimization.Minimax`), and proving the variational
formulas of **Morris Theorem A.3**:

1. **Extended-real variational formulas** (`Dynamics.maxErgodicAvg_variational_formulas`): all five
   variational expressions coincide with `maxErgodicAvg T f`, the normalized suprema converge as
   `n → ∞`, and all suprema are attained (including orbitwise infimum attainment via the
   finite-cover greedy-partition argument).
2. **Real-valued variational formulas** (`Dynamics.maxErgodicAvgReal_variational_formulas`): under a
   uniform linear lower bound `∀ n ≥ 1, ∀ x, c * n ≤ f n x`, all five identities, limit
   replacements, and attainment hold directly in `ℝ`.

## Main declarations

* `Dynamics.maxErgodicAvg_variational_formulas`,
  `Dynamics.maxErgodicAvgReal_variational_formulas`.

## References

* Wanshan Lin, Xueting Tian, *Uniqueness Of Ergodic Optimization Of Top Lyapunov Exponent For
  Typical Matrix Cocycles*, arXiv:2112.12451 (2021) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Set Topology

namespace Dynamics

/-! ### Variational Formulas (Morris Theorem A.3) -/

section VariationalFormulas

private lemma greedy_cover_linear_bound {X : Type*} [TopologicalSpace X] {T : X → X}
    {f : ℕ → C(X, ℝ)} (hf_sub : IsSubadditiveSeq T (fun n x ↦ (f n x : EReal)))
    {N : ℕ} (hN : 1 ≤ N) {b δ M : ℝ} (hδ : 0 < δ)
    (hcover : ∀ x : X, ∃ n ∈ Finset.Icc 1 N, f n x ≤ b * (n : ℝ) - δ)
    (hM : ∀ k ∈ Finset.Icc 1 N, ∀ x : X, f k x ≤ M) :
    ∀ L : ℕ, 1 ≤ L → ∀ x : X,
      f L x ≤ b * (L : ℝ) - (δ / (N : ℝ)) * (L : ℝ) + (M + |b| * (N : ℝ) + δ) := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro hL x
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    by_cases hLN : L ≤ N
    · have hLmem : L ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hL, hLN⟩
      have h1 : f L x ≤ M := hM L hLmem x
      have h2 : -(|b| * (N : ℝ)) ≤ b * (L : ℝ) := by
        have hLb : -(|b| * (L : ℝ)) ≤ b * (L : ℝ) := by
          calc -(|b| * (L : ℝ)) = (-|b|) * (L : ℝ) := by ring
            _ ≤ b * (L : ℝ) := mul_le_mul_of_nonneg_right (neg_abs_le b) (Nat.cast_nonneg L)
        have hLN' : |b| * (L : ℝ) ≤ |b| * (N : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hLN) (abs_nonneg b)
        linarith
      have h3 : (δ / (N : ℝ)) * (L : ℝ) ≤ δ := by
        calc (δ / (N : ℝ)) * (L : ℝ) = δ * ((L : ℝ) / (N : ℝ)) := by ring
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hN_pos).mpr (Nat.cast_le.mpr hLN))
              hδ.le
          _ = δ := mul_one δ
      linarith
    · push Not at hLN
      obtain ⟨n, hn_mem, hn_le⟩ := hcover x
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_mem).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn_mem).2
      have hLn_ge : 1 ≤ L - n := by omega
      have hLn_lt : L - n < L := Nat.sub_lt hL hn1
      have ih_step := ih (L - n) hLn_lt hLn_ge (T^[n] x)
      have hsub_step : f L x ≤ f (L - n) (T^[n] x) + f n x := by
        have h := hf_sub (L - n) n hLn_ge hn1 x
        rw [Nat.sub_add_cancel (by omega : n ≤ L), ← EReal.coe_add, EReal.coe_le_coe_iff] at h
        exact h
      have hLcast : ((L - n : ℕ) : ℝ) = (L : ℝ) - (n : ℝ) := Nat.cast_sub (by omega)
      rw [hLcast] at ih_step
      have hδn : δ * (n : ℝ) / (N : ℝ) ≤ δ := by
        calc δ * (n : ℝ) / (N : ℝ) = δ * ((n : ℝ) / (N : ℝ)) := by ring
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hN_pos).mpr (Nat.cast_le.mpr hnN))
              hδ.le
          _ = δ := mul_one δ
      calc f L x ≤ f (L - n) (T^[n] x) + f n x := hsub_step
        _ ≤ (b * ((L : ℝ) - (n : ℝ)) - (δ / (N : ℝ)) * ((L : ℝ) - (n : ℝ)) +
            (M + |b| * (N : ℝ) + δ)) + (b * (n : ℝ) - δ) := add_le_add ih_step hn_le
        _ = b * (L : ℝ) - (δ / (N : ℝ)) * (L : ℝ) + (M + |b| * (N : ℝ) + δ) +
            (δ * (n : ℝ) / (N : ℝ) - δ) := by ring
        _ ≤ b * (L : ℝ) - (δ / (N : ℝ)) * (L : ℝ) + (M + |b| * (N : ℝ) + δ) := by linarith

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Morris Theorem A.3 (Extended-Real Variational Formulas)**: for any continuous map `T`
on a nonempty compact metric space `X` and any continuous subadditive sequence `f : ℕ → C(X, ℝ)`,
all five variational expressions coincide with `maxErgodicAvg T (fun n x ↦ (f n x : EReal))`,
the normalized suprema converge as `n → ∞`, and all suprema are attained (including the
orbitwise infimum at some `x : X`). -/
theorem maxErgodicAvg_variational_formulas [Nonempty X] {T : X → X} (hT : Continuous T)
    (f : ℕ → C(X, ℝ)) (hf_sub : IsSubadditiveSeq T (fun n x ↦ (f n x : EReal))) :
    let fE : ℕ → X → EReal := fun n x ↦ (f n x : EReal)
    let α : EReal := maxErgodicAvg T fE
    (α = ⨆ μ ∈ ergodicProbMeasures T, subadditiveLimit μ fE) ∧
      (α = ⨅ n : ℕ+, (((n : ℕ) : ℝ) : EReal)⁻¹ * ⨆ x : X, (f n x : EReal)) ∧
      (α = ⨅ n : ℕ+, (((n : ℕ) : ℝ) : EReal)⁻¹ * ⨆ μ : ProbabilityMeasure X, uscIntegral μ (fE n)) ∧
      (α = ⨆ x : X, ⨅ n : ℕ+, (((n : ℕ) : ℝ) : EReal)⁻¹ * (f n x : EReal)) ∧
      Tendsto (fun n : ℕ ↦ ((n : ℝ) : EReal)⁻¹ * ⨆ x : X, (f n x : EReal)) atTop (𝓝 α) ∧
      Tendsto (fun n : ℕ ↦ ((n : ℝ) : EReal)⁻¹ *
        ⨆ μ : ProbabilityMeasure X, uscIntegral μ (fE n)) atTop (𝓝 α) ∧
      (maximizingMeasures T fE ∩ ergodicProbMeasures T).Nonempty ∧
      ∃ x : X, (⨅ n : ℕ+, (((n : ℕ) : ℝ) : EReal)⁻¹ * (f n x : EReal)) = α := by
  intro fE α
  have hf_usc : ∀ n, 1 ≤ n → UpperSemicontinuous (fE n) ∧ ∀ x, fE n x ≠ ⊤ := fun n _ ↦
    ⟨(continuous_coe_real_ereal.comp (f n).continuous).upperSemicontinuous,
      fun x ↦ EReal.coe_ne_top _⟩
  have hne_erg : (maximizingMeasures T fE ∩ ergodicProbMeasures T).Nonempty :=
    nonempty_ergodicProbMeasures_inter_maximizingMeasures hT hf_sub hf_usc
  have h_erg_eq : α = ⨆ μ ∈ ergodicProbMeasures T, subadditiveLimit μ fE := by
    refine le_antisymm ?_ (iSup₂_le fun μ hμ ↦
      le_iSup₂ (f := fun ν _ ↦ subadditiveLimit ν fE) μ
        (ergodicProbMeasures_subset_invariantProbMeasures T hμ))
    obtain ⟨μ, hμ_max, hμ_erg⟩ := hne_erg
    have hμ_eq : subadditiveLimit μ fE = α := hμ_max.2
    rw [← hμ_eq]
    exact le_iSup₂ (f := fun ν _ ↦ subadditiveLimit ν fE) μ hμ_erg
  have h_sup_eq : ∀ n : ℕ, (⨆ x : X, (f n x : EReal)) =
      ⨆ μ : ProbabilityMeasure X, uscIntegral μ (fE n) := fun n ↦ by
    refine le_antisymm (iSup_le fun x ↦ ?_) (iSup_le fun μ ↦ ?_)
    · let δx : ProbabilityMeasure X := ⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩
      have hdx : uscIntegral δx (fE n) = (f n x : EReal) := by
        rw [uscIntegral_coe_continuousMap]
        exact congrArg Real.toEReal (integral_dirac' (f n) x (f n).continuous.stronglyMeasurable)
      exact hdx ▸ le_iSup (fun μ : ProbabilityMeasure X ↦ uscIntegral μ (fE n)) δx
    · rw [uscIntegral_coe_continuousMap]
      have hM_bdd : BddAbove (Set.range fun y : X ↦ f n y) :=
        isCompact_univ.bddAbove_image (f n).continuous.continuousOn
          |> fun ⟨M, hM⟩ ↦ ⟨M, by rintro _ ⟨y, rfl⟩; exact hM ⟨y, Set.mem_univ y, rfl⟩⟩
      have hbd : ∫ y, f n y ∂(μ : Measure X) ≤ ⨆ y : X, f n y := by
        have hi := integral_mono (μ := (μ : Measure X))
          (MeasureTheory.integrable_continuousMap (f n))
          (integrable_const (⨆ y : X, f n y)) fun y ↦ le_ciSup hM_bdd y
        simpa using hi
      have hsup_real : ((⨆ y : X, f n y : ℝ) : EReal) = ⨆ y : X, (f n y : EReal) := by
        refine le_antisymm ?_ (iSup_le fun y ↦ EReal.coe_le_coe_iff.mpr (le_ciSup hM_bdd y))
        obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
          (f n).continuous.continuousOn
        have hmax : ⨆ y : X, f n y = f n y₀ :=
          le_antisymm (ciSup_le fun y ↦ hy₀ (Set.mem_univ y)) (le_ciSup hM_bdd y₀)
        rw [hmax]
        exact le_iSup (fun y : X ↦ (f n y : EReal)) y₀
      exact (EReal.coe_le_coe_iff.mpr hbd).trans_eq hsup_real
  let u : ℕ → EReal := fun n ↦ ⨆ x : X, (f n x : EReal)
  have hu_eq_sup : ∀ n : ℕ, u n = ⨆ μ : ProbabilityMeasure X, uscIntegral μ (fE n) := h_sup_eq
  have hu_sub : ∀ m n, 1 ≤ m → 1 ≤ n → u (m + n) ≤ u m + u n := fun m n hm hn ↦
    iSup_le fun x ↦ (hf_sub m n hm hn x).trans
      (add_le_add (le_iSup (fun y : X ↦ (f m y : EReal)) (T^[n] x))
        (le_iSup (fun y : X ↦ (f n y : EReal)) x))
  have hu_top : ∀ n, 1 ≤ n → u n ≠ ⊤ := fun n _ ↦ by
    obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image (f n).continuous.continuousOn
    have hle : u n ≤ (M : EReal) :=
      iSup_le fun x ↦ EReal.coe_le_coe_iff.mpr (hM ⟨x, Set.mem_univ x, rfl⟩)
    exact (hle.trans_lt (EReal.coe_lt_top M)).ne
  have ht_u := tendsto_div_posSubadditive_ereal hu_sub hu_top
  have hx_max : ∀ n : ℕ, ∃ x : X, (f n x : EReal) = u n := fun n ↦ by
    obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (f n).continuous.continuousOn
    refine ⟨x₀, le_antisymm (le_iSup (fun y : X ↦ (f n y : EReal)) x₀) ?_⟩
    exact iSup_le fun y ↦ EReal.coe_le_coe_iff.mpr (hx₀ (Set.mem_univ y))
  choose xseq hxseq using hx_max
  let ν : ℕ → ProbabilityMeasure X := fun n ↦
    ⟨Measure.dirac (xseq n), Measure.dirac.isProbabilityMeasure⟩
  let μseq : ℕ → ProbabilityMeasure X := fun n ↦
    cesaroPushforward T hT.measurable (ν n) n
  obtain ⟨μ_lim, -, φ, hφ_mono, hφ_tend⟩ :=
    (isSeqCompact_of_isCompact_probabilityMeasure
      isCompact_probabilityMeasure_univ).subseq_of_frequently_in
      (Filter.Frequently.of_forall fun n ↦ Set.mem_univ (μseq n))
  have hcfh := mem_invariantProbMeasures_and_limsup_le_subadditiveLimit hT ν hf_sub hf_usc
    hφ_mono.tendsto_atTop hφ_tend
  have hν_int : ∀ n : ℕ, uscIntegral (ν n) (fE n) = u n := fun n ↦ by
    rw [uscIntegral_coe_continuousMap]
    exact (congrArg Real.toEReal
      (integral_dirac' (f n) (xseq n) (f n).continuous.stronglyMeasurable)).trans (hxseq n)
  have hlim_u : Tendsto (fun i ↦ ((φ i : ℝ) : EReal)⁻¹ * uscIntegral (ν (φ i)) (fE (φ i)))
      atTop (𝓝 (⨅ n : ℕ+, (((n : ℕ) : ℝ) : EReal)⁻¹ * u n)) := by
    simp_rw [hν_int]
    exact ht_u.comp hφ_mono.tendsto_atTop
  have h_inf_le_α : (⨅ n : ℕ+, (((n : ℕ) : ℝ) : EReal)⁻¹ * u n) ≤ α := by
    rw [hlim_u.limsup_eq] at hcfh
    exact hcfh.2.trans (le_iSup₂ (f := fun μ _ ↦ subadditiveLimit μ fE) μ_lim hcfh.1)
  have h_α_le_inf : α ≤ ⨅ n : ℕ+, (((n : ℕ) : ℝ) : EReal)⁻¹ * u n := by
    refine iSup₂_le fun μ _ ↦ le_iInf fun n ↦ ?_
    refine (iInf_le (fun p : ℕ+ ↦ (((p : ℕ) : ℝ) : EReal)⁻¹ * uscIntegral μ (fE p)) n).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (EReal.coe_nonneg.mpr (by positivity))
    rw [hu_eq_sup (n : ℕ)]
    exact le_iSup (fun ν : ProbabilityMeasure X ↦ uscIntegral ν (fE n)) μ
  have h_u_eq : α = ⨅ n : ℕ+, (((n : ℕ) : ℝ) : EReal)⁻¹ * u n :=
    le_antisymm h_α_le_inf h_inf_le_α
  have h_meas_eq : α = ⨅ n : ℕ+, (((n : ℕ) : ℝ) : EReal)⁻¹ *
      ⨆ μ : ProbabilityMeasure X, uscIntegral μ (fE n) := by
    rw [h_u_eq]
    congr 1; ext n; rw [hu_eq_sup (n : ℕ)]
  have ht_x : Tendsto (fun n : ℕ ↦ ((n : ℝ) : EReal)⁻¹ * u n) atTop (𝓝 α) := by
    simpa only [← h_u_eq] using ht_u
  have ht_μ : Tendsto (fun n : ℕ ↦ ((n : ℝ) : EReal)⁻¹ *
      ⨆ μ : ProbabilityMeasure X, uscIntegral μ (fE n)) atTop (𝓝 α) :=
    ht_x.congr fun n ↦ by rw [hu_eq_sup n]
  have h_orb_le : ∀ x : X, (⨅ n : ℕ+, (((n : ℕ) : ℝ) : EReal)⁻¹ * (f n x : EReal)) ≤ α := by
    intro x
    let νx : ℕ → ProbabilityMeasure X := fun _ ↦
      ⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩
    let μx : ℕ → ProbabilityMeasure X := fun n ↦
      cesaroPushforward T hT.measurable (νx n) n
    obtain ⟨μx_lim, -, ψ, hψ_mono, hψ_tend⟩ :=
      (isSeqCompact_of_isCompact_probabilityMeasure
        isCompact_probabilityMeasure_univ).subseq_of_frequently_in
        (Filter.Frequently.of_forall fun n ↦ Set.mem_univ (μx n))
    have hcfhx := mem_invariantProbMeasures_and_limsup_le_subadditiveLimit hT νx hf_sub hf_usc
      hψ_mono.tendsto_atTop hψ_tend
    have h_const_le : (⨅ n : ℕ+, (((n : ℕ) : ℝ) : EReal)⁻¹ * (f n x : EReal)) ≤
        Filter.limsup (fun i ↦ ((ψ i : ℝ) : EReal)⁻¹ * uscIntegral (νx (ψ i)) (fE (ψ i)))
          atTop := by
      refine le_limsup_of_frequently_le ?_
      refine (hψ_mono.tendsto_atTop.eventually_ge_atTop 1).frequently.mono fun i hi ↦ ?_
      rw [uscIntegral_coe_continuousMap]
      have hdir : ∫ y, f (ψ i) y ∂(νx (ψ i) : Measure X) = f (ψ i) x :=
        integral_dirac' (f (ψ i)) x (f (ψ i)).continuous.stronglyMeasurable
      rw [hdir]
      exact iInf_le (fun n : ℕ+ ↦ (((n : ℕ) : ℝ) : EReal)⁻¹ * (f n x : EReal)) ⟨ψ i, hi⟩
    exact h_const_le.trans (hcfhx.2.trans (le_iSup₂ (f := fun μ _ ↦ subadditiveLimit μ fE)
      μx_lim hcfhx.1))
  have h_att_x : ∃ x : X, (⨅ n : ℕ+, (((n : ℕ) : ℝ) : EReal)⁻¹ * (f n x : EReal)) = α := by
    have hα_top : α ≠ ⊤ := by
      rw [h_u_eq]
      have hle : (⨅ n : ℕ+, (((n : ℕ) : ℝ) : EReal)⁻¹ * u n) ≤ u 1 := by
        simpa using iInf_le (fun n : ℕ+ ↦ (((n : ℕ) : ℝ) : EReal)⁻¹ * u n) 1
      exact (hle.trans_lt (lt_top_iff_ne_top.mpr (hu_top 1 le_rfl))).ne
    rcases eq_or_ne α ⊥ with hα_bot | hα_bot
    · refine ⟨Classical.arbitrary X, le_antisymm (h_orb_le _) (hα_bot ▸ bot_le)⟩
    · set b : ℝ := α.toReal
      have hb_eq : (b : EReal) = α := EReal.coe_toReal hα_top hα_bot
      by_contra hno
      push Not at hno
      have hlt_x : ∀ x : X, ∃ n : ℕ, 1 ≤ n ∧ f n x < b * (n : ℝ) := fun x ↦ by
        have hne_x : ¬ α ≤ ⨅ n : ℕ+, (((n : ℕ) : ℝ) : EReal)⁻¹ * (f n x : EReal) :=
          fun hle ↦ hno x (le_antisymm (h_orb_le x) hle)
        have hex : ∃ n : ℕ+, ¬ α ≤ (((n : ℕ) : ℝ) : EReal)⁻¹ * (f n x : EReal) := by
          by_contra hall
          push Not at hall
          exact hne_x (le_iInf hall)
        obtain ⟨n, hn_not⟩ := hex
        have hn : (((n : ℕ) : ℝ) : EReal)⁻¹ * (f n x : EReal) < α := lt_of_not_ge hn_not
        have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
        rw [← hb_eq, ← EReal.coe_inv, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hn
        refine ⟨n, n.pos, ?_⟩
        calc f n x = (n : ℝ) * (((n : ℕ) : ℝ)⁻¹ * f n x) := by field_simp [hn_pos.ne']
          _ < (n : ℝ) * b := mul_lt_mul_of_pos_left hn hn_pos
          _ = b * (n : ℝ) := mul_comm _ _
      let U : ℕ+ → Set X := fun n ↦ {x : X | f n x < b * ((n : ℕ) : ℝ)}
      have hU_open : ∀ n : ℕ+, IsOpen (U n) := fun n ↦
        isOpen_lt (f n).continuous continuous_const
      have hU_cov : (Set.univ : Set X) ⊆ ⋃ n : ℕ+, U n := fun x _ ↦ by
        obtain ⟨n, hn1, hnx⟩ := hlt_x x
        exact Set.mem_iUnion.mpr ⟨⟨n, hn1⟩, hnx⟩
      obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
      have hs_ne : s.Nonempty := by
        by_contra hse
        rw [Finset.not_nonempty_iff_eq_empty] at hse
        have hx0 := hs (Set.mem_univ (Classical.arbitrary X))
        simp [hse] at hx0
      let N : ℕ := s.sup' hs_ne fun n : ℕ+ ↦ (n : ℕ)
      have hN : 1 ≤ N := by
        obtain ⟨n₀, hn₀⟩ := hs_ne
        exact (Nat.succ_le_of_lt n₀.pos).trans (Finset.le_sup' (fun n : ℕ+ ↦ (n : ℕ)) hn₀)
      let g : C(X, ℝ) :=
        ⟨fun x ↦ s.inf' hs_ne fun n : ℕ+ ↦ ((n : ℕ) : ℝ)⁻¹ * f n x - b,
          Continuous.finset_inf'_apply hs_ne fun n _ ↦
            (continuous_const.mul (f n).continuous).sub continuous_const⟩
      have hg_neg : ∀ x : X, g x < 0 := fun x ↦ by
        have hx := hs (Set.mem_univ x)
        simp only [Set.mem_iUnion] at hx
        obtain ⟨n, hns, hnx⟩ := hx
        have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
        have hle := Finset.inf'_le (f := fun m : ℕ+ ↦ ((m : ℕ) : ℝ)⁻¹ * f m x - b) hns
        have hlt : ((n : ℕ) : ℝ)⁻¹ * f n x - b < 0 := by
          have hnx' : f n x < b * ((n : ℕ) : ℝ) := hnx
          rw [sub_lt_zero, inv_mul_lt_iff₀ hn_pos]
          linarith
        exact hle.trans_lt hlt
      obtain ⟨x₀, -, hx₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        g.continuous.continuousOn
      let δ : ℝ := -g x₀
      have hδ : 0 < δ := neg_pos.mpr (hg_neg x₀)
      have hcover : ∀ x : X, ∃ n ∈ Finset.Icc 1 N, f n x ≤ b * (n : ℝ) - δ := fun x ↦ by
        have hgx0 : g x ≤ g x₀ := hx₀_max (Set.mem_univ x)
        have hgx : g x ≤ -δ := by dsimp only [δ]; linarith
        obtain ⟨n, hns, hng⟩ := Finset.exists_mem_eq_inf' hs_ne
          fun m : ℕ+ ↦ ((m : ℕ) : ℝ)⁻¹ * f m x - b
        have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
        have hnN : (n : ℕ) ≤ N := Finset.le_sup' (fun m : ℕ+ ↦ (m : ℕ)) hns
        refine ⟨n, Finset.mem_Icc.mpr ⟨n.pos, hnN⟩, ?_⟩
        have h1 : ((n : ℕ) : ℝ)⁻¹ * f n x - b ≤ -δ := hng.symm ▸ hgx
        have h2 : f n x ≤ b * (n : ℝ) - δ * (n : ℝ) := by
          have h1' : ((n : ℕ) : ℝ)⁻¹ * f n x ≤ b - δ := by linarith
          calc f n x = (n : ℝ) * (((n : ℕ) : ℝ)⁻¹ * f n x) := by field_simp [hn_pos.ne']
            _ ≤ (n : ℝ) * (b - δ) := mul_le_mul_of_nonneg_left h1' hn_pos.le
            _ = b * (n : ℝ) - δ * (n : ℝ) := by ring
        have h3 : δ ≤ δ * (n : ℝ) :=
          le_mul_of_one_le_right hδ.le (by exact_mod_cast n.pos)
        linarith
      have hM_ex : ∃ M : ℝ, ∀ k ∈ Finset.Icc 1 N, ∀ x : X, f k x ≤ M := by
        have hMk : ∀ k ∈ Finset.Icc 1 N, ∃ M : ℝ, ∀ x : X, f k x ≤ M := fun k _ ↦ by
          obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image (f k).continuous.continuousOn
          exact ⟨M, fun x ↦ hM ⟨x, Set.mem_univ x, rfl⟩⟩
        choose Mf hMf using hMk
        have hne_Icc : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
        refine ⟨(Finset.Icc 1 N).sup' hne_Icc
            (fun k ↦ if hk : k ∈ Finset.Icc 1 N then Mf k hk else 0),
          fun k hk x ↦ (hMf k hk x).trans ?_⟩
        have hle := Finset.le_sup' (fun j ↦ if hj : j ∈ Finset.Icc 1 N then Mf j hj else 0) hk
        split_ifs at hle
        exact hle
      obtain ⟨M, hMbd⟩ := hM_ex
      have hgreedy := greedy_cover_linear_bound hf_sub hN hδ hcover hMbd
      let C : ℝ := M + |b| * (N : ℝ) + δ
      have h_α_lt : α < (b : EReal) := by
        have h_all_μ : α ≤ ((b - δ / (N : ℝ) : ℝ) : EReal) := by
          refine iSup₂_le fun μ hμ ↦ ?_
          have htμ := tendsto_subadditiveLimit hμ hf_sub hf_usc
          have ht_bd : Tendsto (fun L : ℕ ↦ ((b - δ / (N : ℝ) + C / (L : ℝ) : ℝ) : EReal))
              atTop (𝓝 ((b - δ / (N : ℝ) : ℝ) : EReal)) := by
            have hr : Tendsto (fun L : ℕ ↦ b - δ / (N : ℝ) + C / (L : ℝ)) atTop
                (𝓝 (b - δ / (N : ℝ) + 0)) :=
              tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
            rw [add_zero] at hr
            exact continuous_coe_real_ereal.continuousAt.tendsto.comp hr
          refine le_of_tendsto_of_tendsto htμ ht_bd ?_
          refine (eventually_ge_atTop 1).mono fun L hL ↦ ?_
          have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
          dsimp only
          rw [uscIntegral_coe_continuousMap, ← EReal.coe_inv, ← EReal.coe_mul,
            EReal.coe_le_coe_iff]
          have hint : ∫ x, f L x ∂(μ : Measure X) ≤ (b - δ / (N : ℝ)) * (L : ℝ) + C := by
            have hi := integral_mono (μ := (μ : Measure X))
              (MeasureTheory.integrable_continuousMap (f L))
              (integrable_const ((b - δ / (N : ℝ)) * (L : ℝ) + C))
              (fun x ↦ (hgreedy L hL x).trans_eq (by dsimp only [C]; ring))
            simpa using hi
          calc (L : ℝ)⁻¹ * ∫ x, f L x ∂(μ : Measure X)
              ≤ (L : ℝ)⁻¹ * ((b - δ / (N : ℝ)) * (L : ℝ) + C) :=
                mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hL_pos.le)
            _ = b - δ / (N : ℝ) + C / (L : ℝ) := by field_simp [hL_pos.ne']
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hlt : b - δ / (N : ℝ) < b := sub_lt_self b (div_pos hδ hN_pos)
        exact h_all_μ.trans_lt (EReal.coe_lt_coe_iff.mpr hlt)
      exact absurd hb_eq.symm (ne_of_lt h_α_lt)
  have h_orb_eq : α = ⨆ x : X, ⨅ n : ℕ+, (((n : ℕ) : ℝ) : EReal)⁻¹ * (f n x : EReal) := by
    refine le_antisymm ?_ (iSup_le h_orb_le)
    obtain ⟨x, hx⟩ := h_att_x
    exact hx ▸ le_iSup (fun y : X ↦ ⨅ n : ℕ+, (((n : ℕ) : ℝ) : EReal)⁻¹ * (f n y : EReal)) x
  exact ⟨h_erg_eq, h_u_eq, h_meas_eq, h_orb_eq, ht_x, ht_μ, hne_erg, h_att_x⟩

/-- **Morris Theorem A.3 (Real-Valued Variational Formulas)**: under the uniform linear lower
bound `∀ n ≥ 1, ∀ x, c * n ≤ f n x`, all five variational expressions in `ℝ` coincide with
`maxErgodicAvgReal T f`, the normalized suprema converge as `n → ∞`, and all suprema are
attained. -/
theorem maxErgodicAvgReal_variational_formulas [Nonempty X] {T : X → X} (hT : Continuous T)
    (f : ℕ → C(X, ℝ)) (hf_sub : IsSubadditiveSeq T (fun n x ↦ (f n x : EReal))) {c : ℝ}
    (hlb : ∀ n : ℕ, 1 ≤ n → ∀ x : X, c * (n : ℝ) ≤ f n x) :
    let β : ℝ := maxErgodicAvgReal T f
    (β = sSup ((fun μ ↦ subadditiveLimitReal μ f) '' ergodicProbMeasures T)) ∧
      (β = ⨅ n : ℕ+, ((n : ℕ) : ℝ)⁻¹ * sSup (Set.range fun x : X ↦ f n x)) ∧
      (β = ⨅ n : ℕ+, ((n : ℕ) : ℝ)⁻¹ *
        sSup (Set.range fun μ : ProbabilityMeasure X ↦ ∫ x, f n x ∂(μ : Measure X))) ∧
      (β = sSup (Set.range fun x : X ↦ ⨅ n : ℕ+, ((n : ℕ) : ℝ)⁻¹ * f n x)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * sSup (Set.range fun x : X ↦ f n x)) atTop (𝓝 β) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        sSup (Set.range fun μ : ProbabilityMeasure X ↦ ∫ x, f n x ∂(μ : Measure X)))
        atTop (𝓝 β) ∧
      (maximizingMeasuresReal T f ∩ ergodicProbMeasures T).Nonempty ∧
      ∃ x : X, (⨅ n : ℕ+, ((n : ℕ) : ℝ)⁻¹ * f n x) = β := by
  intro β
  let : Nonempty (ProbabilityMeasure X) :=
    ⟨⟨Measure.dirac (Classical.arbitrary X), Measure.dirac.isProbabilityMeasure⟩⟩
  let fE : ℕ → X → EReal := fun n x ↦ (f n x : EReal)
  have hvar := maxErgodicAvg_variational_formulas hT f hf_sub
  obtain ⟨_, h_uE, _, h_orbE, ht_xE, _, hne_ergE, x₀, hx₀E⟩ := hvar
  have hβ_eq : (β : EReal) = maxErgodicAvg T fE :=
    coe_maxErgodicAvgOnReal_eq_maxErgodicAvgOn (nonempty_invariantProbMeasures hT) f hlb
  have hbdd_μ : ∀ μ : ProbabilityMeasure X,
      BddBelow (Set.range fun n : ℕ+ ↦ ((n : ℕ) : ℝ)⁻¹ * ∫ x, f n x ∂(μ : Measure X)) := by
    refine fun μ ↦ ⟨c, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hn : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
    have hi := integral_mono (μ := (μ : Measure X)) (integrable_const (c * ((n : ℕ) : ℝ)))
      (MeasureTheory.integrable_continuousMap (f n)) (hlb (n : ℕ) n.pos)
    simp only [integral_const, probReal_univ, one_smul] at hi
    calc c = ((n : ℕ) : ℝ)⁻¹ * (c * ((n : ℕ) : ℝ)) := by field_simp [hn.ne']
      _ ≤ ((n : ℕ) : ℝ)⁻¹ * ∫ x, f n x ∂(μ : Measure X) :=
        mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hn.le)
  have hbdd_x : ∀ x : X,
      BddBelow (Set.range fun n : ℕ+ ↦ ((n : ℕ) : ℝ)⁻¹ * f n x) := fun x ↦ ⟨c, by
    rintro _ ⟨n, rfl⟩
    have hn : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
    calc c = ((n : ℕ) : ℝ)⁻¹ * (c * ((n : ℕ) : ℝ)) := by field_simp [hn.ne']
      _ ≤ ((n : ℕ) : ℝ)⁻¹ * f n x := mul_le_mul_of_nonneg_left (hlb n n.pos x)
          (inv_nonneg.mpr hn.le)⟩
  have hmax_real_eq : maximizingMeasuresReal T f = maximizingMeasures T fE :=
    maximizingMeasuresOnReal_eq_maximizingMeasuresOn (nonempty_invariantProbMeasures hT) f hlb
  have hne_erg : (maximizingMeasuresReal T f ∩ ergodicProbMeasures T).Nonempty := by
    rw [hmax_real_eq]; exact hne_ergE
  have h_erg_real : β = sSup ((fun μ ↦ subadditiveLimitReal μ f) '' ergodicProbMeasures T) := by
    obtain ⟨μ, hμ_max, hμ_erg⟩ := hne_erg
    have hbdd_erg : BddAbove ((fun μ ↦ subadditiveLimitReal μ f) '' ergodicProbMeasures T) := by
      obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image (f 1).continuous.continuousOn
      refine ⟨M, ?_⟩
      rintro _ ⟨ν, _, rfl⟩
      have h1 : subadditiveLimitReal ν f ≤ ∫ x, f 1 x ∂(ν : Measure X) := by
        simpa [subadditiveLimitReal_def] using ciInf_le (hbdd_μ ν) 1
      have h2 : ∫ x, f 1 x ∂(ν : Measure X) ≤ M := by
        have hi := integral_mono (μ := (ν : Measure X))
          (MeasureTheory.integrable_continuousMap (f 1)) (integrable_const M)
          fun x ↦ hM ⟨x, Set.mem_univ x, rfl⟩
        simpa using hi
      exact h1.trans h2
    refine le_antisymm ?_ (csSup_le ((nonempty_ergodicProbMeasures hT).image _) ?_)
    · have hμ_eq : subadditiveLimitReal μ f = β := hμ_max.2
      rw [← hμ_eq]
      exact le_csSup hbdd_erg ⟨μ, hμ_erg, rfl⟩
    · rintro _ ⟨ν, hν, rfl⟩
      rw [← EReal.coe_le_coe_iff, coe_subadditiveLimitReal_eq_subadditiveLimit ν f (hbdd_μ ν),
        hβ_eq]
      exact le_iSup₂ (f := fun η _ ↦ subadditiveLimit η fE) ν
        (ergodicProbMeasures_subset_invariantProbMeasures T hν)
  have hsup_x_eq : ∀ n : ℕ, ((sSup (Set.range fun x : X ↦ f n x) : ℝ) : EReal) =
      ⨆ x : X, (f n x : EReal) := fun n ↦ by
    obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image (f n).continuous.continuousOn
    have hbdd_n : BddAbove (Set.range fun x : X ↦ f n x) :=
      ⟨M, by rintro _ ⟨x, rfl⟩; exact hM ⟨x, Set.mem_univ x, rfl⟩⟩
    obtain ⟨x₀', -, hx₀'⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (f n).continuous.continuousOn
    have hs : sSup (Set.range fun x : X ↦ f n x) = f n x₀' :=
      le_antisymm
        (csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hx₀' (Set.mem_univ x)))
        (le_csSup hbdd_n ⟨x₀', rfl⟩)
    rw [hs]
    refine le_antisymm (le_iSup (fun x : X ↦ (f n x : EReal)) x₀') ?_
    exact iSup_le fun x ↦ EReal.coe_le_coe_iff.mpr (hx₀' (Set.mem_univ x))
  have hsup_μ_eq : ∀ n : ℕ, sSup (Set.range fun μ : ProbabilityMeasure X ↦
      ∫ x, f n x ∂(μ : Measure X)) = sSup (Set.range fun x : X ↦ f n x) := fun n ↦ by
    obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image (f n).continuous.continuousOn
    have hbdd_n : BddAbove (Set.range fun x : X ↦ f n x) :=
      ⟨M, by rintro _ ⟨x, rfl⟩; exact hM ⟨x, Set.mem_univ x, rfl⟩⟩
    have hbdd_m :
        BddAbove (Set.range fun μ : ProbabilityMeasure X ↦ ∫ x, f n x ∂(μ : Measure X)) :=
      ⟨M, by
        rintro _ ⟨μ, rfl⟩
        have hi := integral_mono (μ := (μ : Measure X))
          (MeasureTheory.integrable_continuousMap (f n)) (integrable_const M)
          fun x ↦ hM ⟨x, Set.mem_univ x, rfl⟩
        simpa using hi⟩
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (csSup_le (Set.range_nonempty _) ?_)
    · rintro _ ⟨μ, rfl⟩
      have hi := integral_mono (μ := (μ : Measure X))
        (MeasureTheory.integrable_continuousMap (f n))
        (integrable_const (sSup (Set.range fun x : X ↦ f n x)))
        fun x ↦ le_csSup hbdd_n ⟨x, rfl⟩
      simpa using hi
    · rintro _ ⟨x, rfl⟩
      let δx : ProbabilityMeasure X := ⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩
      have hdx : ∫ y, f n y ∂(δx : Measure X) = f n x :=
        integral_dirac' (f n) x (f n).continuous.stronglyMeasurable
      change f n x ≤ sSup (Set.range fun μ : ProbabilityMeasure X ↦ ∫ y, f n y ∂(μ : Measure X))
      rw [← hdx]
      exact le_csSup hbdd_m ⟨δx, rfl⟩
  have h_u_real : β = ⨅ n : ℕ+, ((n : ℕ) : ℝ)⁻¹ * sSup (Set.range fun x : X ↦ f n x) := by
    rw [← EReal.coe_eq_coe_iff, hβ_eq, h_uE]
    have hbdd_inf : BddBelow (Set.range fun n : ℕ+ ↦
        ((n : ℕ) : ℝ)⁻¹ * sSup (Set.range fun x : X ↦ f n x)) := by
      refine ⟨c, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hn : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
      have x_any := Classical.arbitrary X
      obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image (f n).continuous.continuousOn
      have hbdd_n : BddAbove (Set.range fun x : X ↦ f n x) :=
        ⟨M, by rintro _ ⟨x, rfl⟩; exact hM ⟨x, Set.mem_univ x, rfl⟩⟩
      calc c = ((n : ℕ) : ℝ)⁻¹ * (c * ((n : ℕ) : ℝ)) := by field_simp [hn.ne']
        _ ≤ ((n : ℕ) : ℝ)⁻¹ * f n x_any :=
          mul_le_mul_of_nonneg_left (hlb n n.pos x_any) (inv_nonneg.mpr hn.le)
        _ ≤ ((n : ℕ) : ℝ)⁻¹ * sSup (Set.range fun x : X ↦ f n x) :=
          mul_le_mul_of_nonneg_left (le_csSup hbdd_n ⟨x_any, rfl⟩) (inv_nonneg.mpr hn.le)
    rw [coe_iInf_ereal hbdd_inf]
    congr 1; ext n
    rw [EReal.coe_mul, EReal.coe_inv, hsup_x_eq (n : ℕ)]
  have h_meas_real : β = ⨅ n : ℕ+, ((n : ℕ) : ℝ)⁻¹ *
      sSup (Set.range fun μ : ProbabilityMeasure X ↦ ∫ x, f n x ∂(μ : Measure X)) := by
    rw [h_u_real]
    congr 1; ext n; rw [hsup_μ_eq (n : ℕ)]
  have h_att_x_real : ∃ x : X, (⨅ n : ℕ+, ((n : ℕ) : ℝ)⁻¹ * f n x) = β := by
    refine ⟨x₀, ?_⟩
    rw [← EReal.coe_eq_coe_iff, hβ_eq, ← hx₀E, coe_iInf_ereal (hbdd_x x₀)]
    simp_rw [EReal.coe_mul, EReal.coe_inv]
  have h_orb_real : β = sSup (Set.range fun x : X ↦ ⨅ n : ℕ+, ((n : ℕ) : ℝ)⁻¹ * f n x) := by
    obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image (f 1).continuous.continuousOn
    have hbdd_orb : BddAbove (Set.range fun x : X ↦ ⨅ n : ℕ+, ((n : ℕ) : ℝ)⁻¹ * f n x) := by
      refine ⟨M, ?_⟩
      rintro _ ⟨x, rfl⟩
      have h1 : (⨅ n : ℕ+, ((n : ℕ) : ℝ)⁻¹ * f n x) ≤ f 1 x := by
        simpa using ciInf_le (hbdd_x x) 1
      exact h1.trans (hM ⟨x, Set.mem_univ x, rfl⟩)
    obtain ⟨x_att, hx_att⟩ := h_att_x_real
    refine le_antisymm ?_ (csSup_le (Set.range_nonempty _) ?_)
    · rw [← hx_att]; exact le_csSup hbdd_orb ⟨x_att, rfl⟩
    · rintro _ ⟨x, rfl⟩
      rw [← EReal.coe_le_coe_iff, hβ_eq]
      have hx_er : ((⨅ n : ℕ+, ((n : ℕ) : ℝ)⁻¹ * f n x : ℝ) : EReal) =
          ⨅ n : ℕ+, (((n : ℕ) : ℝ) : EReal)⁻¹ * (f n x : EReal) := by
        rw [coe_iInf_ereal (hbdd_x x)]
        simp_rw [EReal.coe_mul, EReal.coe_inv]
      rw [hx_er, h_orbE]
      exact le_iSup (fun y : X ↦ ⨅ n : ℕ+, (((n : ℕ) : ℝ) : EReal)⁻¹ * (f n y : EReal)) x
  have ht_x_real : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * sSup (Set.range fun x : X ↦ f n x))
      atTop (𝓝 β) := by
    rw [← EReal.tendsto_coe, hβ_eq]
    refine ht_xE.congr fun n ↦ ?_
    rw [EReal.coe_mul, EReal.coe_inv, hsup_x_eq n]
  have ht_μ_real : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      sSup (Set.range fun μ : ProbabilityMeasure X ↦ ∫ x, f n x ∂(μ : Measure X)))
      atTop (𝓝 β) :=
    ht_x_real.congr fun n ↦ by rw [hsup_μ_eq n]
  exact ⟨h_erg_real, h_u_real, h_meas_real, h_orb_real, ht_x_real, ht_μ_real, hne_erg,
    h_att_x_real⟩

end VariationalFormulas

end Dynamics
