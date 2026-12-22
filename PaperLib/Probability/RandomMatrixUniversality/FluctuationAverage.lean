module

public import PaperLib.Probability.RandomMatrixUniversality.FluctuationExpansion

/-!
# Erdős--Yau--Yin Fluctuation Averaging via High-Moment Resolvent Expansion

Pure-proof under standard Lean axioms of the Erdős--Yau--Yin fluctuation averaging theorem:
if `‖G_{ii}‖ ≥ c_lo`, `‖G_{ij}‖ ≤ Φ` (`i ≠ j`), and `‖H_{ii} - diagFluct_i‖ ≤ Φ` hold with high
probability (`μ.real Eᶜ ≤ δ`), then for every `p ≥ 1`,
`E[‖N⁻¹ ∑_i (H_{ii} - diagFluct_i)‖^(2p)] ≤ C(p, c_lo) * Φ^(4p)`,
yielding the Markov tail `P(‖N⁻¹ ∑_i (H_{ii} - diagFluct_i)‖ > t) ≤ C(p, c_lo) * (Φ² / t)^(2p)`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Section 4: Lone-index product telescope and `fuel` induction -/

section ProductTelescope

variable {N : ℕ}

/-- Indices `a : Fin m` whose value `i a` appears only once in the tuple `i`. -/
def loneIndices {m : ℕ} (i : Fin m → Fin N) : Finset (Fin m) :=
  Finset.univ.filter fun a ↦ ∀ b : Fin m, i b = i a → b = a

@[simp] theorem mem_loneIndices {m : ℕ} {i : Fin m → Fin N} {a : Fin m} :
    a ∈ loneIndices i ↔ ∀ b : Fin m, i b = i a → b = a := by
  simp [loneIndices]

/-- Total excess exponent `∑ a, (F a).excess` of a `2p`-tuple of factors. -/
def tupleExcess {p : ℕ} {i : Fin (2 * p) → Fin N}
    (F : ∀ a : Fin (2 * p), FluctFactor N (i a)) : ℕ :=
  ∑ a : Fin (2 * p), (F a).excess

private lemma exp_le_succ_tupleExcess {p : ℕ} {i : Fin (2 * p) → Fin N}
    (F : ∀ a : Fin (2 * p), FluctFactor N (i a)) (a : Fin (2 * p)) :
    (F a).exp ≤ tupleExcess F + 1 := by
  have h1 : (F a).excess ≤ tupleExcess F :=
    Finset.single_le_sum (f := fun b ↦ (F b).excess) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
  have h2 : 1 ≤ (F a).exp := (F a).one_le_exp
  rw [FluctFactor.excess_def] at h1
  omega

private lemma sum_exp_eq_add_tupleExcess {p : ℕ} {i : Fin (2 * p) → Fin N}
    (F : ∀ a : Fin (2 * p), FluctFactor N (i a)) :
    ∑ a : Fin (2 * p), (F a).exp = 2 * p + tupleExcess F := by
  have h (a : Fin (2 * p)) : (F a).exp = 1 + (F a).excess := by
    have := (F a).one_le_exp; rw [FluctFactor.excess_def]; omega
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, tupleExcess]

private lemma tupleExcess_update {p : ℕ} {i : Fin (2 * p) → Fin N}
    (F : ∀ a : Fin (2 * p), FluctFactor N (i a)) (b : Fin (2 * p)) (M : FluctFactor N (i b)) :
    tupleExcess (Function.update F b M) + (F b).excess = tupleExcess F + M.excess := by
  dsimp only [tupleExcess]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
    ← Finset.add_sum_erase _ (fun a ↦ (F a).excess) (Finset.mem_univ b), Function.update_self]
  have hrest : ∑ a ∈ Finset.univ.erase b, (Function.update F b M a).excess =
      ∑ a ∈ Finset.univ.erase b, (F a).excess :=
    Finset.sum_congr rfl fun a ha ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
  rw [hrest]; omega

private lemma terminal_tuple_bound {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ K : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hN : 1 ≤ N) (hK : 1 ≤ K) {p : ℕ} (hp : 1 ≤ p)
    (hLp : ∀ a b : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω a b)
        ((8 * p * (4 * p + 3) : ℕ) : ℝ≥0∞) P)
    (hmom : ∀ a b : Fin N, ∀ m : ℕ, 1 ≤ m → m ≤ 8 * p * (4 * p + 3) →
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω a b‖ ^ m ∂P ≤ K ^ m)
    {z : ℂ} (hz : z.im ≠ 0) {r c_lo Φ : ℝ} (hr : 1 ≤ r) (hc_lo : 0 < c_lo)
    (hΦ_pos : 0 < Φ) (hΦ_le1 : Φ ≤ 1)
    (hsmall_T : ((2 * p + 2 : ℕ) : ℝ) * (8 * Φ ^ 2 / c_lo) ≤ min (c_lo / 2) Φ)
    (hδ_small :
      let μ := Measure.pi (wignerEntryMeasures H P)
      let M_inv : ℝ := ‖z‖ + K + ((N : ℝ) / |z.im|) * K ^ 2
      let M_raw : ℝ := (max 1 |z.im|⁻¹) ^ (2 * p + 2) * (max 1 M_inv) ^ (4 * p + 3)
      (2 * M_raw) ^ (2 * p) * Real.sqrt (μ.real (fluctGoodSet H P z r c_lo Φ)ᶜ) ≤
        Φ ^ (2 * p * (2 * p + 2)))
    {i : Fin (2 * p) → Fin N} {S : Finset (Fin N)} (hS : S.card ≤ 2 * p + 2)
    (F : ∀ a : Fin (2 * p), FluctFactor N (i a))
    (hex : tupleExcess F ≤ 2 * p + 1) (hsup : ∀ a, (F a).SuperscriptSub S) :
    let μ := Measure.pi (wignerEntryMeasures H P)
    let C_one : ℝ := 4 * (2 * p + 4) * (2 : ℝ) ^ (2 * p + 2) * (max 1 (2 / c_lo)) ^ (4 * p + 3)
    Integrable (fun u ↦ ∏ a : Fin (2 * p), factorEval H P z a (F a) u) μ ∧
      ‖∫ u, (∏ a : Fin (2 * p), factorEval H P z a (F a) u) ∂μ‖ ≤
        C_one ^ (2 * p) * Φ ^ (2 * p + tupleExcess F) := by
  intro μ C_one
  have hC_pos : 0 < C_one := by positivity
  have hfac (a : Fin (2 * p)) := factorEval_L2p_bound hW hN hK hp hLp hmom hz hr hc_lo hΦ_pos
    hΦ_le1 hsmall_T hδ_small a hS (F a) ((exp_le_succ_tupleExcess F a).trans (by omega)) (hsup a)
  have hholder := integral_prod_norm_le_prod_bound (μ := μ) (by omega : 1 ≤ 2 * p)
    (f := fun a u ↦ factorEval H P z a (F a) u)
    (B := fun a ↦ C_one * Φ ^ (F a).exp)
    (fun a ↦ by positivity)
    (fun a ↦ (measurable_factorEval H P z a (F a)).aestronglyMeasurable)
    (fun a ↦ (hfac a).1)
    (fun a ↦ (hfac a).2)
  refine ⟨hholder.1, hholder.2.trans_eq ?_⟩
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum, sum_exp_eq_add_tupleExcess]

private lemma product_telescope_list {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ K : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hN : 1 ≤ N) (hK : 1 ≤ K) {p : ℕ} (hp : 1 ≤ p)
    (hLp : ∀ a b : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω a b)
        ((8 * p * (4 * p + 3) : ℕ) : ℝ≥0∞) P)
    (hmom : ∀ a b : Fin N, ∀ m : ℕ, 1 ≤ m → m ≤ 8 * p * (4 * p + 3) →
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω a b‖ ^ m ∂P ≤ K ^ m)
    {z : ℂ} (hz : z.im ≠ 0) {r c_lo Φ : ℝ} (hr : 1 ≤ r) (hc_lo : 0 < c_lo)
    (hΦ_pos : 0 < Φ) (hΦ_le1 : Φ ≤ 1)
    (hsmall_T : ((2 * p + 2 : ℕ) : ℝ) * (8 * Φ ^ 2 / c_lo) ≤ min (c_lo / 2) Φ)
    (hδ_small :
      let μ := Measure.pi (wignerEntryMeasures H P)
      let M_inv : ℝ := ‖z‖ + K + ((N : ℝ) / |z.im|) * K ^ 2
      let M_raw : ℝ := (max 1 |z.im|⁻¹) ^ (2 * p + 2) * (max 1 M_inv) ^ (4 * p + 3)
      (2 * M_raw) ^ (2 * p) * Real.sqrt (μ.real (fluctGoodSet H P z r c_lo Φ)ᶜ) ≤
        Φ ^ (2 * p * (2 * p + 2)))
    {i : Fin (2 * p) → Fin N} {a₀ : Fin (2 * p)} (ha₀ : a₀ ∈ loneIndices i)
    {used : Finset (Fin N)} (hused_card : used.card ≤ 2 * p) (hj_not : i a₀ ∉ used)
    (l : List (Fin (2 * p))) (hl_nodup : l.Nodup) (ha₀_not : a₀ ∉ l) :
    ∀ (F : ∀ a : Fin (2 * p), FluctFactor N (i a)),
      tupleExcess F ≤ 2 * p - 1 →
      (∀ a, (F a).SuperscriptSub (insert (i a₀) used)) →
      (∀ b ∈ l, (F b).SuperscriptSub used) →
      (∀ a, (F a).LowersSub used) →
      (∀ b, b ≠ a₀ → b ∉ l → (F b).HasSuper (i a₀)) →
      ∃ rems : List (∀ a : Fin (2 * p), FluctFactor N (i a)),
        rems.length ≤ (l.map fun b ↦ 3 * (F b).exp).sum ∧
        (∀ G ∈ rems,
          tupleExcess F + 1 ≤ tupleExcess G ∧
          tupleExcess G ≤ tupleExcess F + 2 ∧
          (∀ a, (G a).SuperscriptSub (insert (i a₀) used) ∧
                (G a).LowersSub (insert (i a₀) used))) ∧
        ∫ u, (∏ a : Fin (2 * p), factorEval H P z a (F a) u) ∂Measure.pi (wignerEntryMeasures H P) =
          (rems.map fun G ↦
            ∫ u, (∏ a : Fin (2 * p), factorEval H P z a (G a) u)
              ∂Measure.pi (wignerEntryMeasures H P)).sum := by
  set μ := Measure.pi (wignerEntryMeasures H P)
  set ν := wignerEntryMeasures H P
  have hins_card : (insert (i a₀) used).card ≤ 2 * p + 2 :=
    (Finset.card_insert_le _ _).trans (by omega)
  induction l with
  | nil =>
    intro F hex hsup _ _ hhas
    refine ⟨[], by simp, by simp, ?_⟩
    simp only [List.map_nil, List.sum_nil]
    let f₀ : (IsoUIdx N → ℂ) → ℂ := fun u ↦ maybeConj p a₀ ((F a₀).rawEval z u)
    let g : (IsoUIdx N → ℂ) → ℂ := fun u ↦
      ∏ b ∈ Finset.univ.erase a₀, factorEval H P z b (F b) u
    have hprod_eq (u : IsoUIdx N → ℂ) :
        ∏ a : Fin (2 * p), factorEval H P z a (F a) u =
          partialFluct ν (upperTouchSet (i a₀)) f₀ u * g u := by
      rw [← Finset.mul_prod_erase Finset.univ (fun a ↦ factorEval H P z a (F a) u)
        (Finset.mem_univ a₀)]
      congr 1
      rw [factorEval_def]
      exact maybeConj_partialFluct ν (upperTouchSet (i a₀)) p a₀ ((F a₀).rawEval z) u
    simp_rw [hprod_eq]
    have hf₀_meas : Measurable f₀ := (measurable_maybeConj p a₀).comp ((F a₀).measurable_rawEval z)
    have hf₀_4p := rawEval_L4p_bound hW hN hK hp hLp hmom hz (F a₀)
      ((exp_le_succ_tupleExcess F a₀).trans (by omega))
    have hf₀_2p : Integrable (fun u ↦ ‖f₀ u‖ ^ (2 * p)) μ := by
      have h4 : Integrable (fun u ↦ ‖f₀ u‖ ^ (4 * p)) μ := by
        convert hf₀_4p.1 using 1; funext u; simp [f₀]
      exact integrable_norm_pow_of_le_pow (by omega) hf₀_meas.aestronglyMeasurable h4
    have hg_ind : IndepOf (upperTouchSet (i a₀)) g :=
      IndepOf.finset_prod fun b hb ↦
        indepOf_factorEval H P z b (hhas b (Finset.ne_of_mem_erase hb) (by simp))
    have hfg_int : Integrable (fun u ↦ f₀ u * g u) μ := by
      let h : Fin (2 * p) → (IsoUIdx N → ℂ) → ℂ := fun a u ↦
        if a = a₀ then f₀ u else factorEval H P z a (F a) u
      have heq (u : IsoUIdx N → ℂ) : f₀ u * g u = ∏ a : Fin (2 * p), h a u := by
        rw [← Finset.mul_prod_erase Finset.univ (fun a ↦ h a u) (Finset.mem_univ a₀)]
        congr 1
        · simp [h]
        · exact Finset.prod_congr rfl fun b hb ↦ by simp [h, Finset.ne_of_mem_erase hb]
      simp_rw [heq]
      have hB_one : ∀ a : Fin (2 * p), ∃ B : ℝ, 0 < B ∧
          Integrable (fun u ↦ ‖h a u‖ ^ (2 * p)) μ ∧ ∫ u, ‖h a u‖ ^ (2 * p) ∂μ ≤ B ^ (2 * p) := by
        intro a
        by_cases ha : a = a₀
        · subst ha
          set I := ∫ u, ‖f₀ u‖ ^ (2 * p) ∂μ
          refine ⟨max 1 (I + 1), by positivity, by simpa [h] using hf₀_2p, ?_⟩
          simp only [h, ↓reduceIte]
          have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _
          have h1 : I ≤ max 1 (I + 1) := le_trans (by linarith) (le_max_right 1 (I + 1))
          exact h1.trans (le_self_pow₀ (le_max_left 1 (I + 1)) (by omega))
        · have hf := factorEval_L2p_bound hW hN hK hp hLp hmom hz hr hc_lo hΦ_pos hΦ_le1
            hsmall_T hδ_small a hins_card (F a)
            ((exp_le_succ_tupleExcess F a).trans (by omega)) (hsup a)
          have hmax : (0 : ℝ) < max 1 (2 / c_lo) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          refine ⟨4 * (2 * p + 4) * (2 : ℝ) ^ (2 * p + 2) * (max 1 (2 / c_lo)) ^ (4 * p + 3) *
              Φ ^ (F a).exp, by positivity, by simpa [h, ha] using hf.1,
            by simpa [h, ha] using hf.2⟩
      choose B hB_pos hB_int hB_bd using hB_one
      exact (integral_prod_norm_le_prod_bound (μ := μ) (by omega : 1 ≤ 2 * p) hB_pos
        (fun a ↦ by
          dsimp only [h]; split_ifs
          · exact hf₀_meas.aestronglyMeasurable
          · exact (measurable_factorEval H P z a (F a)).aestronglyMeasurable)
        hB_int hB_bd).1
    exact integral_partialFluct_mul_eq_zero ν (upperTouchSet (i a₀)) hg_ind hfg_int
  | cons b rest ih =>
    intro F hex hsup hsup_l hlow hhas
    have hb_ne : b ≠ a₀ := fun h ↦ ha₀_not (h ▸ by simp)
    have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hl_nodup).2
    have hb_not_rest : b ∉ rest := (List.nodup_cons.mp hl_nodup).1
    have ha₀_not_rest : a₀ ∉ rest := fun h ↦ ha₀_not (by simp [h])
    have hj_ne_ib : i a₀ ≠ i b := by
      intro heq
      have huniq := (Finset.mem_filter.mp ha₀).2 b heq.symm
      exact hb_ne huniq
    have hj_not_ins : i a₀ ∉ insert (i b) used := by
      intro hm; rcases Finset.mem_insert.mp hm with h | h
      · exact hj_ne_ib h
      · exact hj_not h
    obtain ⟨M', rems_b, hM'_exp, hM'_has, hM'_sup, hM'_low, hrb_len, hrb_prop, hrb_eq⟩ :=
      exists_expandFactor hz hj_not_ins (F b) (hsup_l b (by simp)) (hlow b)
    let F' : ∀ a : Fin (2 * p), FluctFactor N (i a) := Function.update F b M'
    have hF'_ex : tupleExcess F' = tupleExcess F := by
      have h := tupleExcess_update F b M'
      have hM'_ex : M'.excess = (F b).excess := by
        rw [FluctFactor.excess_def, FluctFactor.excess_def, hM'_exp]
      dsimp only [F']
      omega
    obtain ⟨rems_r, hrr_len, hrr_prop, hrr_eq⟩ := ih hrest_nodup ha₀_not_rest F' (by omega)
      (fun a ↦ by
        by_cases ha : a = b
        · subst ha; simpa [F'] using hM'_sup
        · simpa [F', ha] using hsup a)
      (fun c hc ↦ by
        have hcb : c ≠ b := fun h ↦ hb_not_rest (h ▸ hc)
        simpa [F', hcb] using hsup_l c (by simp [hc]))
      (fun a ↦ by
        by_cases ha : a = b
        · subst ha; simpa [F'] using hM'_low
        · simpa [F', ha] using hlow a)
      (fun c hc hc_not ↦ by
        by_cases hcb : c = b
        · subst hcb; simpa [F'] using hM'_has
        · simpa [F', hcb] using hhas c hc (by simp [hcb, hc_not]))
    let rems_here := rems_b.map fun R ↦ Function.update F b R
    have hrems_here_prop : ∀ G ∈ rems_here,
        tupleExcess F + 1 ≤ tupleExcess G ∧ tupleExcess G ≤ tupleExcess F + 2 ∧
        (∀ a, (G a).SuperscriptSub (insert (i a₀) used) ∧
              (G a).LowersSub (insert (i a₀) used)) := by
      intro G hG
      rcases List.mem_map.mp hG with ⟨R, hR, rfl⟩
      obtain ⟨hR1, hR2, hRsup, hRlow⟩ := hrb_prop R hR
      have htu := tupleExcess_update F b R
      have hFb1 := (F b).one_le_exp
      have hR_ex : (F b).excess + 1 ≤ R.excess ∧ R.excess ≤ (F b).excess + 2 := by
        rw [FluctFactor.excess_def, FluctFactor.excess_def]; omega
      refine ⟨by omega, by omega, fun a ↦ ?_⟩
      by_cases ha : a = b
      · subst ha; simpa using ⟨hRsup, hRlow⟩
      · simpa [ha] using ⟨hsup a, (hlow a).mono (Finset.subset_insert (i a₀) used)⟩
    refine ⟨rems_here ++ rems_r, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_map, List.map_cons, List.sum_cons, rems_here]
      have hmap_eq : (rest.map fun c ↦ 3 * (F' c).exp) = rest.map fun c ↦ 3 * (F c).exp :=
        List.map_congr_left fun c hc ↦ by
          have hcb : c ≠ b := fun h ↦ hb_not_rest (h ▸ hc)
          simp [F', hcb]
      rw [hmap_eq] at hrr_len
      omega
    · intro G hG
      rcases List.mem_append.mp hG with hG | hG
      · exact hrems_here_prop G hG
      · rw [← hF'_ex]; exact hrr_prop G hG
    · have hM'_raw_int : Integrable (M'.rawEval z) μ :=
        integrable_of_integrable_norm_pow (by omega : 1 ≤ 4 * p)
          (M'.measurable_rawEval z).aestronglyMeasurable
          (rawEval_L4p_bound hW hN hK hp hLp hmom hz M'
            (by rw [hM'_exp]; exact (exp_le_succ_tupleExcess F b).trans (by omega))).1
      have hR_raw_int (R : FluctFactor N (i b)) (hR : R ∈ rems_b) : Integrable (R.rawEval z) μ :=
        integrable_of_integrable_norm_pow (by omega : 1 ≤ 4 * p)
          (R.measurable_rawEval z).aestronglyMeasurable
          (rawEval_L4p_bound hW hN hK hp hLp hmom hz R
            (by
              have := (hrb_prop R hR).2.1
              have := exp_le_succ_tupleExcess F b
              omega)).1
      have hsum_raw_int : Integrable (fun u ↦ (rems_b.map fun R ↦ R.rawEval z u).sum) μ := by
        have := (integral_list_sum (rems_b.map fun R ↦ R.rawEval z) fun f hf ↦ by
          rcases List.mem_map.mp hf with ⟨R, hR, rfl⟩; exact hR_raw_int R hR).1
        simpa [List.map_map, Function.comp_def] using this
      have hae_b : factorEval H P z b (F b) =ᵐ[μ]
          fun u ↦ factorEval H P z b M' u + (rems_b.map fun R ↦ factorEval H P z b R u).sum := by
        have h1 := partialFluct_add_ae ν (upperTouchSet (i b)) hM'_raw_int hsum_raw_int
        have h2 := partialFluct_list_sum_ae ν (upperTouchSet (i b))
          (rems_b.map fun R ↦ R.rawEval z) fun f hf ↦ by
            rcases List.mem_map.mp hf with ⟨R, hR, rfl⟩; exact hR_raw_int R hR
        filter_upwards [h1, h2] with u hu1 hu2
        rw [factorEval_def, factorEval_def,
          show (F b).rawEval z = fun x ↦ M'.rawEval z x + (rems_b.map fun R ↦ R.rawEval z x).sum
          from funext hrb_eq, hu1]
        simp only [List.map_map, Function.comp_def] at hu2 ⊢
        rw [hu2, maybeConj_add, maybeConj_list_sum, List.map_map]
        congr 1; congr 1
        exact List.map_congr_left fun R _ ↦ (factorEval_def H P z b R u).symm
      have hae_prod : (fun u ↦ ∏ a : Fin (2 * p), factorEval H P z a (F a) u) =ᵐ[μ]
          fun u ↦ (∏ a : Fin (2 * p), factorEval H P z a (F' a) u) +
            (rems_here.map fun G ↦ ∏ a : Fin (2 * p), factorEval H P z a (G a) u).sum := by
        filter_upwards [hae_b] with u hu
        let rest_prod := ∏ a ∈ Finset.univ.erase b, factorEval H P z a (F a) u
        have hF_split : ∏ a : Fin (2 * p), factorEval H P z a (F a) u =
            factorEval H P z b (F b) u * rest_prod :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)).symm
        have hF'_split : ∏ a : Fin (2 * p), factorEval H P z a (F' a) u =
            factorEval H P z b M' u * rest_prod := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
          congr 1
          · simp [F']
          · exact Finset.prod_congr rfl fun a ha ↦ by simp [F', Finset.ne_of_mem_erase ha]
        have hG_split (R : FluctFactor N (i b)) :
            ∏ a : Fin (2 * p), factorEval H P z a (Function.update F b R a) u =
              factorEval H P z b R u * rest_prod := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
          congr 1
          · simp
          · exact Finset.prod_congr rfl fun a ha ↦ by simp [Finset.ne_of_mem_erase ha]
        rw [hF_split, hu, add_mul, ← hF'_split, list_sum_map_mul_right]
        congr 1
        simp only [rems_here, List.map_map, Function.comp_def]
        congr 1; exact List.map_congr_left fun R _ ↦ (hG_split R).symm
      have hF'_int : Integrable (fun u ↦ ∏ a : Fin (2 * p), factorEval H P z a (F' a) u) μ :=
        (terminal_tuple_bound hW hN hK hp hLp hmom hz hr hc_lo hΦ_pos hΦ_le1 hsmall_T hδ_small
          hins_card F' (by omega) (fun a ↦ by
            by_cases ha : a = b
            · subst ha; simpa [F'] using hM'_sup
            · simpa [F', ha] using hsup a)).1
      have hG_int (G : ∀ a : Fin (2 * p), FluctFactor N (i a)) (hG : G ∈ rems_here) :
          Integrable (fun u ↦ ∏ a : Fin (2 * p), factorEval H P z a (G a) u) μ := by
        obtain ⟨_, hG2, hGsup⟩ := hrems_here_prop G hG
        exact (terminal_tuple_bound hW hN hK hp hLp hmom hz hr hc_lo hΦ_pos hΦ_le1 hsmall_T
          hδ_small hins_card G (by omega) (fun a ↦ (hGsup a).1)).1
      obtain ⟨hsumG_int, hsumG_eq⟩ := integral_list_sum
        (rems_here.map fun G ↦ fun u ↦ ∏ a : Fin (2 * p), factorEval H P z a (G a) u)
        (fun f hf ↦ by rcases List.mem_map.mp hf with ⟨G, hG, rfl⟩; exact hG_int G hG)
      simp only [List.map_map, Function.comp_def] at hsumG_int hsumG_eq
      rw [integral_congr_ae hae_prod, integral_add hF'_int hsumG_int, hrr_eq, hsumG_eq,
        List.map_append, List.sum_append, add_comm]

private lemma tuple_integral_le_of_fuel {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ K : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hN : 1 ≤ N) (hK : 1 ≤ K) {p : ℕ} (hp : 1 ≤ p)
    (hLp : ∀ a b : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω a b)
        ((8 * p * (4 * p + 3) : ℕ) : ℝ≥0∞) P)
    (hmom : ∀ a b : Fin N, ∀ m : ℕ, 1 ≤ m → m ≤ 8 * p * (4 * p + 3) →
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω a b‖ ^ m ∂P ≤ K ^ m)
    {z : ℂ} (hz : z.im ≠ 0) {r c_lo Φ : ℝ} (hr : 1 ≤ r) (hc_lo : 0 < c_lo)
    (hΦ_pos : 0 < Φ) (hΦ_le1 : Φ ≤ 1)
    (hsmall_T : ((2 * p + 2 : ℕ) : ℝ) * (8 * Φ ^ 2 / c_lo) ≤ min (c_lo / 2) Φ)
    (hδ_small :
      let μ := Measure.pi (wignerEntryMeasures H P)
      let M_inv : ℝ := ‖z‖ + K + ((N : ℝ) / |z.im|) * K ^ 2
      let M_raw : ℝ := (max 1 |z.im|⁻¹) ^ (2 * p + 2) * (max 1 M_inv) ^ (4 * p + 3)
      (2 * M_raw) ^ (2 * p) * Real.sqrt (μ.real (fluctGoodSet H P z r c_lo Φ)ᶜ) ≤
        Φ ^ (2 * p * (2 * p + 2)))
    (i : Fin (2 * p) → Fin N) :
    ∀ (fuel : ℕ) (used : Finset (Fin N)) (F : ∀ a : Fin (2 * p), FluctFactor N (i a)),
      (loneIndices i).card - tupleExcess F ≤ fuel →
      used.card ≤ tupleExcess F →
      tupleExcess F ≤ (loneIndices i).card + 1 →
      (∀ a, (F a).SuperscriptSub used ∧ (F a).LowersSub used) →
      let μ := Measure.pi (wignerEntryMeasures H P)
      let C_one : ℝ := 4 * (2 * p + 4) * (2 : ℝ) ^ (2 * p + 2) * (max 1 (2 / c_lo)) ^ (4 * p + 3)
      ‖∫ u, (∏ a : Fin (2 * p), factorEval H P z a (F a) u) ∂μ‖ ≤
        ((12 * p : ℝ) ^ fuel) * C_one ^ (2 * p) * Φ ^ (2 * p + (loneIndices i).card) := by
  set μ := Measure.pi (wignerEntryMeasures H P)
  set C_one : ℝ := 4 * (2 * p + 4) * (2 : ℝ) ^ (2 * p + 2) * (max 1 (2 / c_lo)) ^ (4 * p + 3)
  have hr_le : (loneIndices i).card ≤ 2 * p :=
    (Finset.card_le_univ _).trans (by simp)
  intro fuel
  induction fuel with
  | zero =>
    intro used F hfuel hused_le hex_hi hF
    have hr_le_ex : (loneIndices i).card ≤ tupleExcess F := by omega
    have hused_card : used.card ≤ 2 * p + 2 := by omega
    have hterm := (terminal_tuple_bound hW hN hK hp hLp hmom hz hr hc_lo hΦ_pos hΦ_le1 hsmall_T
      hδ_small hused_card F (by omega) (fun a ↦ (hF a).1)).2
    simp only [pow_zero, one_mul]
    exact hterm.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hΦ_pos.le hΦ_le1 (by omega)) (by positivity))
  | succ f ih =>
    intro used F hfuel hused_le hex_hi hF
    by_cases hdone : (loneIndices i).card ≤ tupleExcess F
    · have h0 := ih used F (by omega) hused_le hex_hi hF
      have h12 : (1 : ℝ) ≤ 12 * p := by
        have : (1 : ℝ) ≤ p := by exact_mod_cast hp
        linarith
      refine h0.trans ?_
      rw [pow_succ]
      have hnn : 0 ≤ (12 * p : ℝ) ^ f * C_one ^ (2 * p) * Φ ^ (2 * p + (loneIndices i).card) := by
        positivity
      nlinarith
    · push Not at hdone
      have hinj : Set.InjOn i (loneIndices i : Set (Fin (2 * p))) := by
        intro a ha b hb heq
        exact (Finset.mem_filter.mp hb).2 a heq
      have him_card : ((loneIndices i).image i).card = (loneIndices i).card :=
        Finset.card_image_of_injOn hinj
      have hnot_sub : ¬ (loneIndices i).image i ⊆ used := fun hsub ↦ by
        have := Finset.card_le_card hsub; omega
      obtain ⟨j, hj_im, hj_not⟩ := Finset.not_subset.mp hnot_sub
      obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp hj_im
      let l : List (Fin (2 * p)) := (Finset.univ.erase a₀).toList
      obtain ⟨rems, hlen, hprop, heq⟩ := product_telescope_list hW hN hK hp hLp hmom hz hr hc_lo
        hΦ_pos hΦ_le1 hsmall_T hδ_small ha₀ (by omega) hj_not l (Finset.nodup_toList _)
        (by simp [l]) F (by omega)
        (fun a ↦ (hF a).1.mono (Finset.subset_insert (i a₀) used))
        (fun b _ ↦ (hF b).1) (fun a ↦ (hF a).2)
        (fun b hb hnot ↦ absurd (Finset.mem_toList.mpr (Finset.mem_erase.mpr
          ⟨hb, Finset.mem_univ b⟩)) hnot)
      have hlen12 : rems.length ≤ 12 * p := by
        have hlist_sum : ∀ (t : List (Fin (2 * p))), t.Nodup →
            (t.map fun b ↦ 3 * (F b).exp).sum = ∑ b ∈ t.toFinset, 3 * (F b).exp := by
          intro t ht; induction t with
          | nil => simp
          | cons x xs ihx =>
            obtain ⟨hx, hxs⟩ := List.nodup_cons.mp ht
            have hx' : x ∉ xs.toFinset := by simpa using hx
            simp [List.toFinset_cons, Finset.sum_insert hx', ihx hxs]
        have hsum_l : (l.map fun b ↦ 3 * (F b).exp).sum =
            ∑ b ∈ Finset.univ.erase a₀, 3 * (F b).exp := by
          rw [hlist_sum l (Finset.nodup_toList _), Finset.toList_toFinset]
        have hsum_le : ∑ b ∈ Finset.univ.erase a₀, 3 * (F b).exp ≤
            ∑ b : Fin (2 * p), 3 * (F b).exp :=
          Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
        have hsum_eq : ∑ b : Fin (2 * p), 3 * (F b).exp = 3 * (2 * p + tupleExcess F) := by
          rw [← Finset.mul_sum, sum_exp_eq_add_tupleExcess]
        omega
      dsimp only
      change ∫ u, (∏ a : Fin (2 * p), factorEval H P z a (F a) u) ∂μ =
        (rems.map fun G ↦ ∫ u, (∏ a : Fin (2 * p), factorEval H P z a (G a) u) ∂μ).sum at heq
      rw [heq]
      set B := ((12 * p : ℝ) ^ f) * C_one ^ (2 * p) * Φ ^ (2 * p + (loneIndices i).card)
      have hB_nn : 0 ≤ B := by positivity
      have hterm_le (G : ∀ a : Fin (2 * p), FluctFactor N (i a)) (hG : G ∈ rems) :
          ‖∫ u, (∏ a : Fin (2 * p), factorEval H P z a (G a) u) ∂μ‖ ≤ B := by
        obtain ⟨hG1, hG2, hGsup⟩ := hprop G hG
        exact ih (insert (i a₀) used) G (by omega)
          ((Finset.card_insert_le _ _).trans (by omega)) (by omega) hGsup
      have hsum_norm : ‖(rems.map fun G ↦
          ∫ u, (∏ a : Fin (2 * p), factorEval H P z a (G a) u) ∂μ).sum‖ ≤
          (rems.length : ℝ) * B := by
        clear hlen hlen12 heq
        induction rems with
        | nil => simp
        | cons G gs ihg =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have h1 := norm_add_le
            (∫ u, (∏ a : Fin (2 * p), factorEval H P z a (G a) u) ∂μ)
            ((gs.map fun G ↦ ∫ u, (∏ a : Fin (2 * p), factorEval H P z a (G a) u) ∂μ).sum)
          have h2 := hterm_le G (by simp)
          have h3 := ihg (fun G' hG' ↦ hprop G' (by simp [hG']))
            (fun G' hG' ↦ hterm_le G' (by simp [hG']))
          linarith
      refine hsum_norm.trans ?_
      have hcast : (rems.length : ℝ) ≤ (12 * p : ℝ) := by exact_mod_cast hlen12
      calc (rems.length : ℝ) * B ≤ (12 * p : ℝ) * B := mul_le_mul_of_nonneg_right hcast hB_nn
        _ = ((12 * p : ℝ) ^ (f + 1)) * C_one ^ (2 * p) * Φ ^ (2 * p + (loneIndices i).card) := by
            dsimp only [B]; rw [pow_succ']; ring

end ProductTelescope

/-! ### Section 5: Combinatorial grouping, `2p`-moment bound, and Markov tail -/

section FluctuationAveragingTheorem

variable {N : ℕ}

private lemma two_mul_card_image_le_add_card_loneIndices {m : ℕ} (i : Fin m → Fin N) :
    2 * (Finset.univ.image i).card ≤ m + (loneIndices i).card := by
  let S := Finset.univ.image i
  have hfib : (Finset.univ : Finset (Fin m)).card =
      ∑ v ∈ S, (Finset.univ.filter fun a : Fin m ↦ i a = v).card :=
    Finset.card_eq_sum_card_fiberwise (f := i) (s := Finset.univ) (t := S)
      fun a _ ↦ Finset.mem_image_of_mem i (Finset.mem_univ a)
  rw [Finset.card_univ, Fintype.card_fin] at hfib
  let S1 := S.filter fun v ↦ (Finset.univ.filter fun a : Fin m ↦ i a = v).card = 1
  have hS1_le : S1.card ≤ (loneIndices i).card := by
    have hinj : (loneIndices i).image i = S1 := by
      ext v
      simp only [S1, S, loneIndices, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, rfl⟩
        refine ⟨⟨a, rfl⟩, ?_⟩
        rw [Finset.card_eq_one]
        exact ⟨a, by ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]; exact ⟨fun h ↦ ha b h, fun h ↦ h ▸ rfl⟩⟩
      · rintro ⟨_, hcard1⟩
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
        refine ⟨a, fun b hba ↦ ?_, ?_⟩
        · have hm : a ∈ Finset.univ.filter (fun x : Fin m ↦ i x = v) :=
            ha ▸ Finset.mem_singleton_self a
          have hia : i a = v := (Finset.mem_filter.mp hm).2
          have hbm : b ∈ Finset.univ.filter (fun x : Fin m ↦ i x = v) := by
            simp [hba, hia]
          rw [ha, Finset.mem_singleton] at hbm; exact hbm
        · have hm : a ∈ Finset.univ.filter (fun x : Fin m ↦ i x = v) :=
            ha ▸ Finset.mem_singleton_self a
          exact (Finset.mem_filter.mp hm).2
    rw [← hinj]; exact Finset.card_image_le
  have hpart : ∑ v ∈ S, (Finset.univ.filter fun a : Fin m ↦ i a = v).card =
      (∑ v ∈ S1, (Finset.univ.filter fun a : Fin m ↦ i a = v).card) +
        ∑ v ∈ S.filter (fun v ↦ ¬ (Finset.univ.filter fun a : Fin m ↦ i a = v).card = 1),
          (Finset.univ.filter fun a : Fin m ↦ i a = v).card :=
    (Finset.sum_filter_add_sum_filter_not S _ _).symm
  have hsum1 : ∑ v ∈ S1, (Finset.univ.filter fun a : Fin m ↦ i a = v).card = S1.card := by
    rw [Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2, Finset.sum_const, smul_eq_mul,
      mul_one]
  have hsum2 : 2 * (S.filter fun v ↦
        ¬ (Finset.univ.filter fun a : Fin m ↦ i a = v).card = 1).card ≤
      ∑ v ∈ S.filter (fun v ↦ ¬ (Finset.univ.filter fun a : Fin m ↦ i a = v).card = 1),
        (Finset.univ.filter fun a : Fin m ↦ i a = v).card := by
    calc 2 * (S.filter _).card = ∑ _ ∈ S.filter _, 2 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ S.filter _, (Finset.univ.filter fun a : Fin m ↦ i a = v).card := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          obtain ⟨hvS, hne1⟩ := Finset.mem_filter.mp hv
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hvS
          have hpos : 0 < (Finset.univ.filter fun b : Fin m ↦ i b = i a).card :=
            Finset.card_pos.mpr ⟨a, by simp⟩
          omega
  have hScard : S.card = S1.card + (S.filter fun v ↦
      ¬ (Finset.univ.filter fun a : Fin m ↦ i a = v).card = 1).card := by
    have h := Finset.sum_filter_add_sum_filter_not S
      (fun v ↦ (Finset.univ.filter fun a : Fin m ↦ i a = v).card = 1) (fun _ ↦ (1 : ℕ))
    simpa [S1] using h.symm
  change 2 * S.card ≤ m + (loneIndices i).card
  omega

private lemma card_tuples_with_image_card_le {m : ℕ} (s : ℕ) :
    (Finset.univ.filter fun i : Fin m → Fin N ↦ (Finset.univ.image i).card = s).card ≤
      s ^ m * N ^ s := by
  let T := Finset.univ.filter fun i : Fin m → Fin N ↦ (Finset.univ.image i).card = s
  let φ : {i : Fin m → Fin N // i ∈ T} → (Fin m → Fin s) × (Fin s → Fin N) := fun ⟨i, hi⟩ ↦
    let hs : (Finset.univ.image i).card = s := (Finset.mem_filter.mp hi).2
    let e : Fin s ≃o {x : Fin N // x ∈ Finset.univ.image i} :=
      (Finset.univ.image i).orderIsoOfFin hs
    (fun a ↦ e.symm ⟨i a, Finset.mem_image_of_mem i (Finset.mem_univ a)⟩, fun t ↦ (e t).val)
  have hinj : Function.Injective φ := by
    rintro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
    apply Subtype.ext
    funext a
    have h1 := congr_fun (congr_arg Prod.fst heq) a
    have h2 := congr_fun (congr_arg Prod.snd heq)
    dsimp only [φ] at h1 h2
    have hl : i₁ a = ((Finset.univ.image i₁).orderIsoOfFin (Finset.mem_filter.mp hi₁).2
        (((Finset.univ.image i₁).orderIsoOfFin (Finset.mem_filter.mp hi₁).2).symm
          ⟨i₁ a, Finset.mem_image_of_mem i₁ (Finset.mem_univ a)⟩)).val := by
      simp
    have hr : i₂ a = ((Finset.univ.image i₂).orderIsoOfFin (Finset.mem_filter.mp hi₂).2
        (((Finset.univ.image i₂).orderIsoOfFin (Finset.mem_filter.mp hi₂).2).symm
          ⟨i₂ a, Finset.mem_image_of_mem i₂ (Finset.mem_univ a)⟩)).val := by
      simp
    dsimp only
    rw [hl, h1, h2, ← hr]
  have hle := Fintype.card_le_of_injective φ hinj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hle
  exact hle

/-- Explicit `2p`-moment fluctuation averaging constant `C_FA(p, c_lo)`. -/
def fluctAvgConst (p : ℕ) (c_lo : ℝ) : ℝ :=
  ((2 * p + 1 : ℝ)) *
    ((2 * p : ℝ) * (12 * p : ℝ) *
      (4 * (2 * p + 4) * (2 : ℝ) ^ (2 * p + 2) * (max 1 (2 / c_lo)) ^ (4 * p + 3))) ^ (2 * p)

theorem fluctAvgConst_pos {p : ℕ} (hp : 1 ≤ p) (c_lo : ℝ) : 0 < fluctAvgConst p c_lo := by
  dsimp only [fluctAvgConst]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hmax : (0 : ℝ) < max 1 (2 / c_lo) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  positivity

/-- **Erdős--Yau--Yin High-Moment Fluctuation Averaging**:
under the good event `fluctGoodSet H P z r c_lo Φ` (with `1 ≤ r`, `N⁻¹ ≤ Φ²`, and small
complement `δ`), `E[‖N⁻¹ ∑_i (H_{ii} - diagFluct_i)‖^(2p)] ≤ fluctAvgConst p c_lo * (Φ²)^(2p)`. -/
theorem integral_norm_pow_fluctuation_average_le {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ K : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hN : 1 ≤ N) (hK : 1 ≤ K) {p : ℕ} (hp : 1 ≤ p)
    (hLp : ∀ a b : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω a b)
        ((8 * p * (4 * p + 3) : ℕ) : ℝ≥0∞) P)
    (hmom : ∀ a b : Fin N, ∀ m : ℕ, 1 ≤ m → m ≤ 8 * p * (4 * p + 3) →
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω a b‖ ^ m ∂P ≤ K ^ m)
    {z : ℂ} (hz : z.im ≠ 0) {r c_lo Φ : ℝ} (hr : 1 ≤ r) (hc_lo : 0 < c_lo)
    (hΦ_pos : 0 < Φ) (hΦ_le1 : Φ ≤ 1)
    (hinvN : (N : ℝ)⁻¹ ≤ Φ ^ 2)
    (hsmall_T : ((2 * p + 2 : ℕ) : ℝ) * (8 * Φ ^ 2 / c_lo) ≤ min (c_lo / 2) Φ)
    (hδ_small :
      let μ := Measure.pi (wignerEntryMeasures H P)
      let M_inv : ℝ := ‖z‖ + K + ((N : ℝ) / |z.im|) * K ^ 2
      let M_raw : ℝ := (max 1 |z.im|⁻¹) ^ (2 * p + 2) * (max 1 M_inv) ^ (4 * p + 3)
      (2 * M_raw) ^ (2 * p) * Real.sqrt (μ.real (fluctGoodSet H P z r c_lo Φ)ᶜ) ≤
        Φ ^ (2 * p * (2 * p + 2))) :
    Integrable (fun ω ↦
        ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (H ω i i - diagFluct H P ∅ z i ω)‖ ^ (2 * p)) P ∧
      ∫ ω, ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (H ω i i - diagFluct H P ∅ z i ω)‖ ^ (2 * p) ∂P ≤
        fluctAvgConst p c_lo * (Φ ^ 2) ^ (2 * p) := by
  set μ := Measure.pi (wignerEntryMeasures H P)
  set ν := wignerEntryMeasures H P
  set C_one : ℝ := 4 * (2 * p + 4) * (2 : ℝ) ^ (2 * p + 2) * (max 1 (2 / c_lo)) ^ (4 * p + 3)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let X_u : Fin N → (IsoUIdx N → ℂ) → ℂ := fun j u ↦
    partialFluct ν (upperTouchSet j) (fun x ↦ (minorResolvent (upperMatrix x) ∅ z j j)⁻¹) u
  have hX_meas (j : Fin N) : Measurable (X_u j) :=
    (partialFluct_stronglyMeasurable ν (upperTouchSet j)
      (measurable_minorResolvent_upperMatrix ∅ z j j).inv.stronglyMeasurable).measurable
  have hX_comp (j : Fin N) (ω : Ω) :
      X_u j (wignerUpper H ω) = H ω j j - diagFluct H P ∅ z j ω :=
    partialFluct_inv_minorResolvent_self_comp_wignerUpper hW ∅ hz (Finset.notMem_empty j) ω
  have hterm_prod (i : Fin (2 * p) → Fin N) :
      Integrable (fun u ↦ ∏ a : Fin (2 * p), maybeConj p a (X_u (i a) u)) μ ∧
        ‖∫ u, (∏ a : Fin (2 * p), maybeConj p a (X_u (i a) u)) ∂μ‖ ≤
          ((12 * p : ℝ) ^ (2 * p)) * C_one ^ (2 * p) * Φ ^ (2 * p + (loneIndices i).card) := by
    let F0 : ∀ a : Fin (2 * p), FluctFactor N (i a) := fun _ ↦ .base ∅ (Finset.notMem_empty _)
    have heq_f (a : Fin (2 * p)) (u : IsoUIdx N → ℂ) :
        maybeConj p a (X_u (i a) u) = factorEval H P z a (F0 a) u := by
      rw [factorEval_def]
      congr 1
      dsimp only [X_u, ν]
      congr 1
      funext x
      exact (FluctFactor.rawEval_base z ∅ (Finset.notMem_empty (i a)) x).symm
    simp_rw [heq_f]
    have htu0 : tupleExcess F0 = 0 := by simp [tupleExcess, F0, FluctFactor.excess_def]
    have hcard_r : (loneIndices i).card ≤ 2 * p := (Finset.card_le_univ _).trans (by simp)
    refine ⟨(terminal_tuple_bound hW hN hK hp hLp hmom hz hr hc_lo hΦ_pos hΦ_le1 hsmall_T hδ_small
        (S := ∅) (by simp) F0 (by omega) (fun _ ↦ by simp [F0])).1, ?_⟩
    exact tuple_integral_le_of_fuel hW hN hK hp hLp hmom hz hr hc_lo hΦ_pos hΦ_le1 hsmall_T hδ_small
      i (2 * p) ∅ F0 (by omega) (by simp) (by omega) (fun _ ↦ by simp [F0])
  have hexpand (u : IsoUIdx N → ℂ) :
      ((‖∑ j : Fin N, X_u j u‖ ^ (2 * p) : ℝ) : ℂ) =
        ∑ i : Fin (2 * p) → Fin N, ∏ a : Fin (2 * p), maybeConj p a (X_u (i a) u) := by
    set w : ℂ := ∑ j : Fin N, X_u j u
    have h1 : ((‖w‖ ^ (2 * p) : ℝ) : ℂ) = w ^ p * (conj w) ^ p := by
      rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow,
        ← pow_mul, mul_comm 2 p]
    have h2 : w ^ p * (conj w) ^ p =
        ∏ a : Fin (2 * p), ∑ j : Fin N, maybeConj p a (X_u j u) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : Fin (2 * p) ↦ a.val < p)]
      have hcard_lt : (Finset.univ.filter fun a : Fin (2 * p) ↦ a.val < p).card = p := by
        let f : Fin p → Fin (2 * p) := fun b ↦ ⟨b.val, by omega⟩
        have hf_inj : Function.Injective f := fun b₁ b₂ h ↦
          Fin.ext (by simpa [f] using congr_arg Fin.val h)
        have hbi : (Finset.univ.filter fun a : Fin (2 * p) ↦ a.val < p) =
            Finset.univ.image f := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro h; exact ⟨⟨a.val, h⟩, Fin.ext rfl⟩
          · rintro ⟨b, rfl⟩; exact b.isLt
        rw [hbi, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
      have hcard_ge : (Finset.univ.filter fun a : Fin (2 * p) ↦ ¬ a.val < p).card = p := by
        have htot := Finset.sum_filter_add_sum_filter_not
          (Finset.univ : Finset (Fin (2 * p))) (fun a : Fin (2 * p) ↦ a.val < p) (fun _ ↦ (1 : ℕ))
        simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
          Fintype.card_fin] at htot
        omega
      have hprod_lt : ∏ a ∈ Finset.univ.filter (fun a : Fin (2 * p) ↦ a.val < p),
            ∑ j : Fin N, maybeConj p a (X_u j u) = w ^ p := by
        have hcongr : ∏ a ∈ Finset.univ.filter (fun a : Fin (2 * p) ↦ a.val < p),
            ∑ j : Fin N, maybeConj p a (X_u j u) =
            ∏ _ ∈ Finset.univ.filter (fun a : Fin (2 * p) ↦ a.val < p), w :=
          Finset.prod_congr rfl fun a ha ↦ Finset.sum_congr rfl fun j _ ↦
            maybeConj_of_lt (Finset.mem_filter.mp ha).2 _
        rw [hcongr, Finset.prod_const, hcard_lt]
      have hprod_ge : ∏ a ∈ Finset.univ.filter (fun a : Fin (2 * p) ↦ ¬ a.val < p),
            ∑ j : Fin N, maybeConj p a (X_u j u) = (conj w) ^ p := by
        have hcongr : ∏ a ∈ Finset.univ.filter (fun a : Fin (2 * p) ↦ ¬ a.val < p),
            ∑ j : Fin N, maybeConj p a (X_u j u) =
            ∏ _ ∈ Finset.univ.filter (fun a : Fin (2 * p) ↦ ¬ a.val < p), conj w :=
          Finset.prod_congr rfl fun a ha ↦ by
            have hnot : ¬ a.val < p := (Finset.mem_filter.mp ha).2
            rw [show conj w = ∑ j : Fin N, conj (X_u j u) from map_sum (starRingEnd ℂ) _ _]
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [maybeConj_of_not_lt hnot, Complex.star_def]
        rw [hcongr, Finset.prod_const, hcard_ge]
      rw [hprod_lt, hprod_ge]
    rw [h1, h2, Fintype.prod_sum]
  have hsum_int_C : Integrable (fun u ↦ ((‖∑ j : Fin N, X_u j u‖ ^ (2 * p) : ℝ) : ℂ)) μ := by
    simp_rw [hexpand]
    exact integrable_finsetSum _ fun i _ ↦ (hterm_prod i).1
  have hsum_int_R : Integrable (fun u ↦ ‖∑ j : Fin N, X_u j u‖ ^ (2 * p)) μ := by
    have h := hsum_int_C.norm
    convert h using 1; funext u
    rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  have havg_int_μ : Integrable (fun u ↦ ‖(N : ℂ)⁻¹ * ∑ j : Fin N, X_u j u‖ ^ (2 * p)) μ := by
    have heq : (fun u ↦ ‖(N : ℂ)⁻¹ * ∑ j : Fin N, X_u j u‖ ^ (2 * p)) =
        fun u ↦ (N : ℝ)⁻¹ ^ (2 * p) * ‖∑ j : Fin N, X_u j u‖ ^ (2 * p) := by
      funext u; rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    rw [heq]; exact hsum_int_R.const_mul _
  have hmp := measurePreserving_wignerUpper hW
  have hcomp_eq : ((fun u ↦ ‖(N : ℂ)⁻¹ * ∑ j : Fin N, X_u j u‖ ^ (2 * p)) ∘ wignerUpper H) =
      fun ω ↦ ‖(N : ℂ)⁻¹ * ∑ j : Fin N, (H ω j j - diagFluct H P ∅ z j ω)‖ ^ (2 * p) := by
    funext ω; dsimp only [Function.comp_def]; simp_rw [hX_comp]
  have hP_int : Integrable (fun ω ↦
      ‖(N : ℂ)⁻¹ * ∑ j : Fin N, (H ω j j - diagFluct H P ∅ z j ω)‖ ^ (2 * p)) P := by
    rw [← hcomp_eq]
    exact hmp.integrable_comp_of_integrable havg_int_μ
  refine ⟨hP_int, ?_⟩
  have hmap_eq : ∫ ω, ‖(N : ℂ)⁻¹ * ∑ j : Fin N, (H ω j j - diagFluct H P ∅ z j ω)‖ ^ (2 * p) ∂P =
      ∫ u, ‖(N : ℂ)⁻¹ * ∑ j : Fin N, X_u j u‖ ^ (2 * p) ∂μ := by
    have hmeas_μ : AEStronglyMeasurable
        (fun u ↦ ‖(N : ℂ)⁻¹ * ∑ j : Fin N, X_u j u‖ ^ (2 * p)) (P.map (wignerUpper H)) :=
      ((measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ hX_meas j)).norm.pow_const
        (2 * p)).aestronglyMeasurable
    have h1 := integral_map (μ := P) (φ := wignerUpper H)
      (f := fun u ↦ ‖(N : ℂ)⁻¹ * ∑ j : Fin N, X_u j u‖ ^ (2 * p))
      hmp.measurable.aemeasurable hmeas_μ
    rw [hmp.map_eq] at h1
    rw [h1]; exact congr_arg (fun f ↦ ∫ ω, f ω ∂P) hcomp_eq.symm
  rw [hmap_eq]
  have hscale : ∫ u, ‖(N : ℂ)⁻¹ * ∑ j : Fin N, X_u j u‖ ^ (2 * p) ∂μ =
      (N : ℝ)⁻¹ ^ (2 * p) * ∫ u, ‖∑ j : Fin N, X_u j u‖ ^ (2 * p) ∂μ := by
    have heq : (fun u ↦ ‖(N : ℂ)⁻¹ * ∑ j : Fin N, X_u j u‖ ^ (2 * p)) =
        fun u ↦ (N : ℝ)⁻¹ ^ (2 * p) * ‖∑ j : Fin N, X_u j u‖ ^ (2 * p) := by
      funext u; rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    rw [heq, integral_const_mul]
  rw [hscale]
  have hint_norm : ∫ u, ‖∑ j : Fin N, X_u j u‖ ^ (2 * p) ∂μ ≤
      ∑ i : Fin (2 * p) → Fin N, ‖∫ u, (∏ a : Fin (2 * p), maybeConj p a (X_u (i a) u)) ∂μ‖ := by
    have hre : ∫ u, ‖∑ j : Fin N, X_u j u‖ ^ (2 * p) ∂μ =
        ‖∫ u, ((‖∑ j : Fin N, X_u j u‖ ^ (2 * p) : ℝ) : ℂ) ∂μ‖ := by
      rw [integral_complex_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)]
    rw [hre]
    simp_rw [hexpand]
    rw [integral_finsetSum _ fun i _ ↦ (hterm_prod i).1]
    exact norm_sum_le _ _
  have hgroup : (N : ℝ)⁻¹ ^ (2 * p) *
      ∑ i : Fin (2 * p) → Fin N, ‖∫ u, (∏ a : Fin (2 * p), maybeConj p a (X_u (i a) u)) ∂μ‖ ≤
      fluctAvgConst p c_lo * (Φ ^ 2) ^ (2 * p) := by
    set K0 : ℝ := ((12 * p : ℝ) ^ (2 * p)) * C_one ^ (2 * p)
    have hK0_nn : 0 ≤ K0 := by positivity
    have hfiber : ∑ i : Fin (2 * p) → Fin N,
          ‖∫ u, (∏ a : Fin (2 * p), maybeConj p a (X_u (i a) u)) ∂μ‖ =
        ∑ s ∈ Finset.range (2 * p + 1),
          ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * p) → Fin N ↦ (Finset.univ.image i).card = s),
            ‖∫ u, (∏ a : Fin (2 * p), maybeConj p a (X_u (i a) u)) ∂μ‖ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin (2 * p) → Fin N ↦
          (Finset.univ.image i).card)]
      intro i _
      rw [Finset.mem_range]
      have : (Finset.univ.image i).card ≤ 2 * p :=
        Finset.card_image_le.trans (by simp)
      omega
    rw [hfiber, Finset.mul_sum]
    have heach (s : ℕ) (hs : s ∈ Finset.range (2 * p + 1)) :
        (N : ℝ)⁻¹ ^ (2 * p) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * p) → Fin N ↦ (Finset.univ.image i).card = s),
            ‖∫ u, (∏ a : Fin (2 * p), maybeConj p a (X_u (i a) u)) ∂μ‖ ≤
        ((2 * p : ℝ) ^ (2 * p) * K0) * (Φ ^ 2) ^ (2 * p) := by
      have hs_le : s ≤ 2 * p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hterm_s : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 * p) → Fin N ↦
            (Finset.univ.image i).card = s),
          ‖∫ u, (∏ a : Fin (2 * p), maybeConj p a (X_u (i a) u)) ∂μ‖ ≤ K0 * Φ ^ (2 * s) := by
        intro i hi
        have his : (Finset.univ.image i).card = s := (Finset.mem_filter.mp hi).2
        have hpig := two_mul_card_image_le_add_card_loneIndices i
        rw [his] at hpig
        exact (hterm_prod i).2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hΦ_pos.le hΦ_le1 hpig) hK0_nn)
      have hsum_le : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * p) → Fin N ↦
            (Finset.univ.image i).card = s),
          ‖∫ u, (∏ a : Fin (2 * p), maybeConj p a (X_u (i a) u)) ∂μ‖ ≤
          ((s : ℝ) ^ (2 * p) * (N : ℝ) ^ s) * (K0 * Φ ^ (2 * s)) := by
        refine (Finset.sum_le_sum hterm_s).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_tuples_with_image_card_le (N := N) (m := 2 * p) s
      have hs_pow : (s : ℝ) ^ (2 * p) ≤ (2 * p : ℝ) ^ (2 * p) :=
        pow_le_pow_left₀ (Nat.cast_nonneg s) (by exact_mod_cast hs_le) (2 * p)
      have hNpow : (N : ℝ)⁻¹ ^ (2 * p) * (N : ℝ) ^ s = (N : ℝ)⁻¹ ^ (2 * p - s) := by
        have hsplit : (N : ℝ)⁻¹ ^ (2 * p) = (N : ℝ)⁻¹ ^ (2 * p - s) * (N : ℝ)⁻¹ ^ s := by
          rw [← pow_add, Nat.sub_add_cancel hs_le]
        rw [hsplit, mul_assoc, ← mul_pow, inv_mul_cancel₀ hN_pos.ne', one_pow, mul_one]
      have hΦpow : (N : ℝ)⁻¹ ^ (2 * p - s) * Φ ^ (2 * s) ≤ (Φ ^ 2) ^ (2 * p) := by
        calc (N : ℝ)⁻¹ ^ (2 * p - s) * Φ ^ (2 * s)
            = (N : ℝ)⁻¹ ^ (2 * p - s) * (Φ ^ 2) ^ s := by rw [pow_mul Φ 2 s]
          _ ≤ (Φ ^ 2) ^ (2 * p - s) * (Φ ^ 2) ^ s :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hinvN _) (by positivity)
          _ = (Φ ^ 2) ^ (2 * p) := by rw [← pow_add, Nat.sub_add_cancel hs_le]
      calc (N : ℝ)⁻¹ ^ (2 * p) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * p) → Fin N ↦
              (Finset.univ.image i).card = s),
              ‖∫ u, (∏ a : Fin (2 * p), maybeConj p a (X_u (i a) u)) ∂μ‖
          ≤ (N : ℝ)⁻¹ ^ (2 * p) * (((s : ℝ) ^ (2 * p) * (N : ℝ) ^ s) * (K0 * Φ ^ (2 * s))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (s : ℝ) ^ (2 * p) * K0 * ((N : ℝ)⁻¹ ^ (2 * p) * (N : ℝ) ^ s * Φ ^ (2 * s)) := by ring
        _ = (s : ℝ) ^ (2 * p) * K0 * ((N : ℝ)⁻¹ ^ (2 * p - s) * Φ ^ (2 * s)) := by rw [hNpow]
        _ ≤ (2 * p : ℝ) ^ (2 * p) * K0 * (Φ ^ 2) ^ (2 * p) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_right hs_pow hK0_nn) hΦpow
              (by positivity) (by positivity)
    refine (Finset.sum_le_sum heach).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hconst : ((2 * p + 1 : ℕ) : ℝ) * ((2 * p : ℝ) ^ (2 * p) * K0) =
        fluctAvgConst p c_lo := by
      dsimp only [K0, fluctAvgConst, C_one]
      push_cast
      rw [← mul_pow, ← mul_pow]
      congr 1; congr 1; ring
    rw [← mul_assoc, hconst]
  exact (mul_le_mul_of_nonneg_left hint_norm (by positivity)).trans hgroup

/-- **Markov tail bound for fluctuation averaging**: for any `t > 0`,
`P.real {ω | t < ‖N⁻¹ ∑_i (H_{ii} - diagFluct_i)‖} ≤ fluctAvgConst p c_lo * (Φ² / t)^(2p)`. -/
theorem measureReal_fluctuation_average_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ K : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hN : 1 ≤ N) (hK : 1 ≤ K) {p : ℕ} (hp : 1 ≤ p)
    (hLp : ∀ a b : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω a b)
        ((8 * p * (4 * p + 3) : ℕ) : ℝ≥0∞) P)
    (hmom : ∀ a b : Fin N, ∀ m : ℕ, 1 ≤ m → m ≤ 8 * p * (4 * p + 3) →
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω a b‖ ^ m ∂P ≤ K ^ m)
    {z : ℂ} (hz : z.im ≠ 0) {r c_lo Φ t : ℝ} (hr : 1 ≤ r) (hc_lo : 0 < c_lo)
    (hΦ_pos : 0 < Φ) (hΦ_le1 : Φ ≤ 1)
    (ht_pos : 0 < t) (hinvN : (N : ℝ)⁻¹ ≤ Φ ^ 2)
    (hsmall_T : ((2 * p + 2 : ℕ) : ℝ) * (8 * Φ ^ 2 / c_lo) ≤ min (c_lo / 2) Φ)
    (hδ_small :
      let μ := Measure.pi (wignerEntryMeasures H P)
      let M_inv : ℝ := ‖z‖ + K + ((N : ℝ) / |z.im|) * K ^ 2
      let M_raw : ℝ := (max 1 |z.im|⁻¹) ^ (2 * p + 2) * (max 1 M_inv) ^ (4 * p + 3)
      (2 * M_raw) ^ (2 * p) * Real.sqrt (μ.real (fluctGoodSet H P z r c_lo Φ)ᶜ) ≤
        Φ ^ (2 * p * (2 * p + 2))) :
    P.real {ω | t < ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (H ω i i - diagFluct H P ∅ z i ω)‖} ≤
      fluctAvgConst p c_lo * (Φ ^ 2 / t) ^ (2 * p) := by
  obtain ⟨hint, hmom_bd⟩ := integral_norm_pow_fluctuation_average_le hW hN hK hp hLp hmom hz
    hr hc_lo hΦ_pos hΦ_le1 hinvN hsmall_T hδ_small
  let avg : Ω → ℂ := fun ω ↦ (N : ℂ)⁻¹ * ∑ i : Fin N, (H ω i i - diagFluct H P ∅ z i ω)
  let A : Set Ω := {ω | t < ‖avg ω‖}
  have hmeas_avg : Measurable avg := by
    have hmp := measurePreserving_wignerUpper hW
    have hcomp : avg = (fun u ↦ (N : ℂ)⁻¹ * ∑ i : Fin N,
        partialFluct (wignerEntryMeasures H P) (upperTouchSet i)
          (fun x ↦ (minorResolvent (upperMatrix x) ∅ z i i)⁻¹) u) ∘ wignerUpper H := by
      funext ω; dsimp only [avg, Function.comp_def]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (partialFluct_inv_minorResolvent_self_comp_wignerUpper hW ∅ hz
        (Finset.notMem_empty i) ω).symm
    rw [hcomp]
    exact (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (partialFluct_stronglyMeasurable (wignerEntryMeasures H P) (upperTouchSet i)
        (measurable_minorResolvent_upperMatrix ∅ z i i).inv.stronglyMeasurable).measurable)).comp
      hmp.measurable
  have hA : MeasurableSet A := measurableSet_lt measurable_const hmeas_avg.norm
  have hpt (ω : Ω) : t ^ (2 * p) * A.indicator (1 : Ω → ℝ) ω ≤ ‖avg ω‖ ^ (2 * p) := by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      exact pow_le_pow_left₀ ht_pos.le hω.le (2 * p)
    · rw [Set.indicator_of_notMem hω, mul_zero]
      exact pow_nonneg (norm_nonneg _) _
  have hind_int : Integrable (fun ω ↦ t ^ (2 * p) * A.indicator (1 : Ω → ℝ) ω) P :=
    ((integrable_const (1 : ℝ)).indicator hA).const_mul _
  have hmarkov := (integral_mono hind_int hint hpt).trans hmom_bd
  rw [integral_const_mul, integral_indicator_one hA] at hmarkov
  have htp_pos : 0 < t ^ (2 * p) := pow_pos ht_pos (2 * p)
  rw [div_pow, mul_div_assoc', le_div_iff₀ htp_pos, mul_comm]
  exact hmarkov

end FluctuationAveragingTheorem

end ProbabilityTheory
