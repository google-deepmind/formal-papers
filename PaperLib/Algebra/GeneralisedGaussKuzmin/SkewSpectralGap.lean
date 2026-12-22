module

public import PaperLib.Algebra.GeneralisedGaussKuzmin.SkewProductBV

import Mathlib.Analysis.BoundedVariation

/-!
# Exponential BV Spectral Gap for the Skew-Product Gauss–Kuzmin Operator

This module proves the uniform covering lower bound
(`GenContFract.kestenMarkovCLM_covering_lower_bound`) and the exponential BV spectral gap
(`GenContFract.kestenMarkovCLM_spectral_gap`) for `GenContFract.kestenMarkovCLM v` (`v ≥ 2`) via
Hilbert projective metric contraction on an invariant pointed BV cone.

## Main declarations

- `GenContFract.kestenMarkovCLM_covering_lower_bound`: uniform covering lower bound across all
  admissible residue-pair fibers `G_v` on finite collections of open subintervals of `[0, 1)`.
- `GenContFract.kestenMarkovCLM_spectral_gap`: exponential convergence of
  `(kestenMarkovCLM v ^ p) W` in BV norm to `(kestenJointIntegral v W) • kestenUnitFamily v` for
  all `W` and `p : ℕ`.

## References

* Lorenz Frühwirth, Manuel Hauke, *On the metric upper density of Birkhoff sums for irrational
  rotations*, arXiv:2303.15992 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Topology
open PaperLib.Dynamics PaperLib.Analysis.BoundedVariation
open scoped ENNReal NNReal

namespace GenContFract

section SkewSpectralGap

private abbrev Ico01 := Set.Ico (0 : ℝ) 1

private abbrev BV01 := BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ

private lemma gaussMeasure_compl_Ico : gaussMeasure (Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
  have hsub : (Set.Ico (0 : ℝ) 1)ᶜ ⊆ (Set.Icc (0 : ℝ) 1)ᶜ ∪ {1} := by
    intro x hx; by_cases hx1 : x = 1
    · exact Or.inr hx1
    · exact Or.inl fun hcc ↦ hx ⟨hcc.1, lt_of_le_of_ne hcc.2 hx1⟩
  exact measure_mono_null hsub
    (measure_union_null gaussMeasure_compl_Icc (gaussMeasure_singleton 1))

private lemma isProbabilityMeasure_restrictIco_gauss :
    IsProbabilityMeasure (Dynamics.restrictIcoMeasure gaussMeasure) :=
  Dynamics.isProbabilityMeasure_restrictIcoMeasure gaussMeasure_compl_Ico

private lemma pow_kestenMarkovCLM_nonneg {v : ℕ}
    {W : {p : Fin v × Fin v // p ∈ admissibleModPairs v} → BV01}
    (hW : ∀ g y, 0 ≤ W g y) :
    ∀ k g y, 0 ≤ ((kestenMarkovCLM v ^ k) W) g y
  | 0, g, y => by simpa only [pow_zero, one_apply_eq_self] using hW g y
  | k + 1, g, y => by
    rw [pow_succ', mul_apply_eq_comp]
    exact kestenMarkovCLM_nonneg (pow_kestenMarkovCLM_nonneg hW k) g y

private noncomputable def pullDigitState {v : ℕ} (a : ℕ → ℕ) :
    ℕ → {p : Fin v × Fin v // p ∈ admissibleModPairs v} →
      {p : Fin v × Fin v // p ∈ admissibleModPairs v}
  | 0, g => g
  | n + 1, g => pullDigitState a n ((continuantModStep v (a (n + 1) : ℤ)).symm g)

private lemma pullDigitState_forward {v : ℕ} (a : ℕ → ℕ) :
    ∀ (n : ℕ) (h g : {p : Fin v × Fin v // p ∈ admissibleModPairs v}),
      pullDigitState a n g = h ↔
        g = ((List.range n).foldl (fun s i ↦ continuantModStep v (a (i + 1) : ℤ) s) h)
  | 0, h, g => by simp [pullDigitState, eq_comm]
  | n + 1, h, g => by
    rw [pullDigitState, pullDigitState_forward a n h, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    exact Equiv.symm_apply_eq _

private lemma pow_kestenMarkovCLM_ge_cylinderParamEval {v : ℕ} :
    ∀ (n : ℕ) (a : ℕ → ℕ), (∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) →
      ∀ (W : {p : Fin v × Fin v // p ∈ admissibleModPairs v} → BV01),
      (∀ g y, 0 ≤ W g y) →
      ∀ (g : {p : Fin v × Fin v // p ∈ admissibleModPairs v}) (x : Ico01),
      (n = 0 ∨ 0 < x.val ∨ 2 ≤ a n) →
      ∃ hy : cylinderParamEval a n x.val ∈ Set.Ico (0 : ℝ) 1,
        (∏ j ∈ Finset.range n, 1 / (((a (j + 1) : ℝ) + 1) * ((a (j + 1) : ℝ) + 2))) *
          W (pullDigitState a n g) ⟨cylinderParamEval a n x.val, hy⟩ ≤
            ((kestenMarkovCLM v ^ n) W) g x
  | 0, a, _, W, _, g, x, _ => by
    refine ⟨by simpa only [cylinderParamEval_zero] using x.property, ?_⟩
    simp only [Finset.prod_range_zero, one_mul, pow_zero, one_apply_eq_self,
      pullDigitState, cylinderParamEval_zero]
    exact le_rfl
  | n + 1, a, ha, W, hW, g, x, hx_cond => by
    have ha_n : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j := fun j h1 h2 ↦ ha j h1 (by omega)
    have ha_last : 1 ≤ a (n + 1) := ha (n + 1) (by omega) le_rfl
    have hx' : 0 < x.val ∨ 2 ≤ a (n + 1) := by
      rcases hx_cond with h | h | h
      · omega
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨y1, hy1_mem, hy1_eq, hy1_pos, hstep1⟩ :=
      kestenMarkovCLM_ge_single_branch (a (n + 1)) ha_last (pow_kestenMarkovCLM_nonneg hW n) g hx'
    have ih_cond : n = 0 ∨ 0 < y1 ∨ 2 ≤ a n := Or.inr (Or.inl hy1_pos)
    obtain ⟨hy_mem, hstep_n⟩ :=
      pow_kestenMarkovCLM_ge_cylinderParamEval n a ha_n W hW
        ((continuantModStep v (a (n + 1) : ℤ)).symm g) ⟨y1, hy1_mem⟩ ih_cond
    have hpos_den : 0 < (a (n + 1) : ℝ) + x.val := by
      have : (1 : ℝ) ≤ a (n + 1) := by exact_mod_cast ha_last
      linarith [x.property.1]
    have hparam_eq : cylinderParamEval a (n + 1) x.val = cylinderParamEval a n y1 := by
      rw [cylinderParamEval_succ a n hpos_den, hy1_eq]
    refine ⟨hparam_eq ▸ hy_mem, ?_⟩
    rw [pow_succ', mul_apply_eq_comp, Finset.prod_range_succ,
      mul_comm _ (1 / _), mul_assoc]
    have hcoeff_nn : 0 ≤ 1 / (((a (n + 1) : ℝ) + 1) * ((a (n + 1) : ℝ) + 2)) := by positivity
    have hsub_eq : W (pullDigitState a (n + 1) g)
          ⟨cylinderParamEval a (n + 1) x.val, hparam_eq ▸ hy_mem⟩ =
        W (pullDigitState a n ((continuantModStep v (a (n + 1) : ℤ)).symm g))
          ⟨cylinderParamEval a n y1, hy_mem⟩ := by
      rw [pullDigitState]
      congr 1; exact Subtype.ext hparam_eq
    rw [hsub_eq]
    exact (mul_le_mul_of_nonneg_left hstep_n hcoeff_nn).trans hstep1

private lemma exists_closedCylinder_subset_Ioo_km {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hb1 : b ≤ 1) :
    ∃ (d : ℕ → ℕ) (n₀ : ℕ), 1 ≤ n₀ ∧ (∀ k, 1 ≤ k → 1 ≤ d k) ∧
      closedCylinder d n₀ ⊆ Set.Ioo a b := by
  obtain ⟨z, hirr, haz, hzb⟩ := exists_irrational_btwn hab
  have hz_mem : z ∈ Set.Ico (0 : ℝ) 1 := ⟨ha0.trans haz.le, hzb.trans_le hb1⟩
  have hd : ∀ k, 1 ≤ k → 1 ≤ cfDigit z k :=
    (irrational_iff_forall_one_le_cfDigit hz_mem).mp hirr
  set δ : ℝ := min (z - a) (b - z)
  have hδ : 0 < δ := lt_min (sub_pos.mpr haz) (sub_pos.mpr hzb)
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hδ
  refine ⟨cfDigit z, n₀ + 1, Nat.succ_pos n₀, hd, fun y hy ↦ ?_⟩
  have hdn : ∀ j, 1 ≤ j → j ≤ n₀ + 1 → 1 ≤ cfDigit z j := fun j hj _ ↦ hd j hj
  have hz_cyl : z ∈ closedCylinder (cfDigit z) (n₀ + 1) :=
    (mem_closedCylinder_iff_of_irrational hz_mem hirr hdn).mpr fun _ _ _ ↦ rfl
  have hdist : |y - z| ≤ Metric.diam (closedCylinder (cfDigit z) (n₀ + 1)) := by
    simpa only [Real.dist_eq] using Metric.dist_le_diam_of_mem
      (isCompact_closedCylinder _ _).isBounded hy hz_cyl
  have hq : ((n₀ + 1 : ℕ) : ℝ) ≤ cfDenSeq (cfDigit z) (n₀ + 1) := by
    exact_mod_cast le_cfDenSeq hdn
  have hq1 : (1 : ℝ) ≤ cfDenSeq (cfDigit z) (n₀ + 1) := by
    exact_mod_cast one_le_cfDenSeq hdn
  have hdiam_lt : Metric.diam (closedCylinder (cfDigit z) (n₀ + 1)) < δ := by
    calc Metric.diam (closedCylinder (cfDigit z) (n₀ + 1))
        ≤ 1 / (cfDenSeq (cfDigit z) (n₀ + 1) : ℝ) ^ 2 := diam_closedCylinder_le_one_div_sq hdn
      _ ≤ 1 / ((n₀ : ℝ) + 1) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have hsq : ((n₀ + 1 : ℕ) : ℝ) ≤ (cfDenSeq (cfDigit z) (n₀ + 1) : ℝ) ^ 2 := by nlinarith
          simpa [Nat.cast_add, Nat.cast_one] using hsq
      _ < δ := hn₀
  have habs_lt : |y - z| < δ := hdist.trans_lt hdiam_lt
  have h1 := (abs_lt.mp habs_lt).1
  have h2 := (abs_lt.mp habs_lt).2
  exact ⟨by linarith [min_le_left (z - a) (b - z)], by linarith [min_le_right (z - a) (b - z)]⟩

/-- **Uniform covering lower bound** for `kestenMarkovCLM v` across all fibers `G_v` on finite
collections of open subintervals of `[0, 1)`. -/
theorem kestenMarkovCLM_covering_lower_bound {v : ℕ} (hv : 2 ≤ v)
    (K : ℕ) (hK : 1 ≤ K) (a b : Fin K → ℝ)
    (hab : ∀ j, 0 ≤ a j ∧ a j < b j ∧ b j ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    ∃ N ≥ 1, m ∣ N ∧ ∃ c₀ > 0, ∀ (j : Fin K)
      (h₀ : {p : Fin v × Fin v // p ∈ admissibleModPairs v})
      (W : {p : Fin v × Fin v // p ∈ admissibleModPairs v} →
        BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ),
      (∀ g x, 0 ≤ W g x) →
      (∀ y : Set.Ico (0 : ℝ) 1, y.val ∈ Set.Ioo (a j) (b j) → (1 : ℝ) / 4 ≤ W h₀ y) →
      ∀ g x, c₀ ≤ ((kestenMarkovCLM v ^ N) W) g x := by
  let G := {p : Fin v × Fin v // p ∈ admissibleModPairs v}
  have hex : ∀ j : Fin K, ∃ (d : ℕ → ℕ) (n₀ : ℕ), 1 ≤ n₀ ∧ (∀ k, 1 ≤ k → 1 ≤ d k) ∧
      closedCylinder d n₀ ⊆ Set.Ioo (a j) (b j) := fun j ↦
    exists_closedCylinder_subset_Ioo_km (hab j).1 (hab j).2.1 (hab j).2.2
  choose d n₀ hn₀ hd hsub using hex
  set M0 : ℕ := Finset.univ.sup n₀ + 7
  have hM0_pos : 1 ≤ M0 := by omega
  set N : ℕ := m * M0
  have hN_pos : 1 ≤ N := Nat.mul_pos hm hM0_pos
  have hn₀_add6_lt_N : ∀ j : Fin K, n₀ j + 6 < N := fun j ↦ by
    have hsup : n₀ j ≤ Finset.univ.sup n₀ := Finset.le_sup (Finset.mem_univ j)
    have hle : M0 ≤ N := Nat.le_mul_of_pos_left M0 hm
    omega
  have hn₀_lt_N6 : ∀ j : Fin K, n₀ j < N - 6 := fun j ↦ by
    have := hn₀_add6_lt_N j; omega
  have hN6_ge : 6 < N := by
    have := hn₀_add6_lt_N ⟨0, hK⟩; have := hn₀ ⟨0, hK⟩; omega
  let pref : Fin K → ℕ → ℕ := fun j k ↦ if k ≤ n₀ j then d j k else 2
  have hpref_pos : ∀ j k, 1 ≤ k → 1 ≤ pref j k := fun j k hk ↦ by
    dsimp only [pref]; split_ifs
    · exact hd j k hk
    · omega
  let mid : Fin K → G → G := fun j h₀ ↦
    (List.range (N - 6)).foldl (fun s i ↦ continuantModStep v (pref j (i + 1) : ℤ) s) h₀
  have hfive : ∀ (j : Fin K) (h₀ g : G),
      ∃ e : Fin 5 → ℕ, (∀ i, e i ∈ Finset.Icc 1 v) ∧
        continuantModStep v (e 4 : ℤ) (continuantModStep v (e 3 : ℤ)
          (continuantModStep v (e 2 : ℤ) (continuantModStep v (e 1 : ℤ)
            (continuantModStep v (e 0 : ℤ) (mid j h₀))))) = g := by
    intro j h₀ g
    obtain ⟨d₁, hd₁, d₂, hd₂, d₃, hd₃, d₄, hd₄, d₅, hd₅, hstep⟩ :=
      exists_five_step_continuantModStep hv (mid j h₀) g
    refine ⟨![d₁, d₂, d₃, d₄, d₅], fun i ↦ ?_, hstep⟩
    fin_cases i <;> assumption
  choose e he_mem he_eq using hfive
  let c : Fin K → G → G → ℕ → ℕ := fun j h₀ g k ↦
    if k ≤ N - 6 then pref j k
    else if k ≤ N - 1 then e j h₀ (continuantModStep v (2 : ℤ) |>.symm g)
      (Fin.ofNat 5 (k - (N - 6) - 1))
    else 2
  have hc_pos : ∀ j h₀ g k, 1 ≤ k → 1 ≤ c j h₀ g k := fun j h₀ g k hk ↦ by
    dsimp only [c]; split_ifs
    · exact hpref_pos j k hk
    · exact (Finset.mem_Icc.mp (he_mem j h₀ _ _)).1
    · omega
  have hc_last : ∀ j h₀ g, c j h₀ g N = 2 := fun j h₀ g ↦ by
    dsimp only [c]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  let pmin_tail : ℝ := (1 / (((v : ℝ) + 1) * ((v : ℝ) + 2))) ^ 5 * (1 / 12)
  have hpmin_tail_pos : 0 < pmin_tail := by positivity
  let p_pref : Fin K → ℝ := fun j ↦
    ∏ k ∈ Finset.range (N - 6), 1 / (((pref j (k + 1) : ℝ) + 1) * ((pref j (k + 1) : ℝ) + 2))
  have hp_pref_pos : ∀ j, 0 < p_pref j := fun j ↦ Finset.prod_pos fun k _ ↦ by positivity
  have hfin_ne : (Finset.univ : Finset (Fin K)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
  set pmin_pref : ℝ := Finset.univ.inf' hfin_ne p_pref
  have hpmin_pref_pos : 0 < pmin_pref := (Finset.lt_inf'_iff hfin_ne).mpr fun j _ ↦ hp_pref_pos j
  refine ⟨N, hN_pos, dvd_mul_right m M0, (1 / 4) * (pmin_pref * pmin_tail), by positivity, ?_⟩
  intro j h₀ W hW hge g x
  have hcj : ∀ k, 1 ≤ k → k ≤ N → 1 ≤ c j h₀ g k := fun k hk _ ↦ hc_pos j h₀ g k hk
  obtain ⟨hy_mem, hpow_ge⟩ := pow_kestenMarkovCLM_ge_cylinderParamEval N (c j h₀ g) hcj W hW g x
    (Or.inr (Or.inr (by rw [hc_last])))
  have hpull_eq : pullDigitState (c j h₀ g) N g = h₀ := by
    rw [pullDigitState_forward (c j h₀ g) N h₀ g]
    have hsplit : N = (N - 6) + 5 + 1 := by omega
    conv_rhs => rw [hsplit, List.range_add, List.foldl_append, List.range_add, List.foldl_append]
    have h1 : (List.range (N - 6)).foldl
        (fun s i ↦ continuantModStep v (c j h₀ g (i + 1) : ℤ) s) h₀ = mid j h₀ := by
      have hfoldl_congr : ∀ (f₁ f₂ : G → ℕ → G) (l : List ℕ) (a : G),
          (∀ s, ∀ x ∈ l, f₁ s x = f₂ s x) → l.foldl f₁ a = l.foldl f₂ a := by
        intro f₁ f₂ l a hf; induction l generalizing a with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.foldl_cons]
          rw [hf a x List.mem_cons_self]
          exact ih (f₂ a x) fun s y hy ↦ hf s y (List.mem_cons_of_mem x hy)
      refine hfoldl_congr _ _ _ _ fun s i hi ↦ ?_
      rw [List.mem_range] at hi; dsimp only [c]; rw [ite_eq_left (by omega)]
    have h2 : (List.range 5).foldl
        (fun s k ↦ continuantModStep v (c j h₀ g ((N - 6) + k + 1) : ℤ) s) (mid j h₀) =
        (continuantModStep v (2 : ℤ)).symm g := by
      have hfoldl_congr : ∀ (f₁ f₂ : G → ℕ → G) (l : List ℕ) (a : G),
          (∀ s, ∀ x ∈ l, f₁ s x = f₂ s x) → l.foldl f₁ a = l.foldl f₂ a := by
        intro f₁ f₂ l a hf; induction l generalizing a with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.foldl_cons]
          rw [hf a x List.mem_cons_self]
          exact ih (f₂ a x) fun s y hy ↦ hf s y (List.mem_cons_of_mem x hy)
      have hfold : (List.range 5).foldl
          (fun s k ↦ continuantModStep v (c j h₀ g ((N - 6) + k + 1) : ℤ) s) (mid j h₀) =
          (List.range 5).foldl
            (fun s k ↦ continuantModStep v (e j h₀ ((continuantModStep v (2 : ℤ)).symm g)
              (Fin.ofNat 5 k) : ℤ) s) (mid j h₀) := by
        refine hfoldl_congr _ _ _ _ fun s k hk ↦ ?_
        rw [List.mem_range] at hk
        dsimp only [c]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        congr 4
        apply Fin.ext
        rw [Fin.ofNat_eq_cast, Fin.val_natCast, Fin.ofNat_eq_cast, Fin.val_natCast]
        omega
      rw [hfold]
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.range_zero]
      exact he_eq j h₀ ((continuantModStep v (2 : ℤ)).symm g)
    have h3 : (List.range 1).foldl
        (fun s k ↦ continuantModStep v (c j h₀ g ((N - 6 + 5) + k + 1) : ℤ) s)
        ((continuantModStep v (2 : ℤ)).symm g) = g := by
      rw [List.range_one, List.foldl_cons, List.foldl_nil, add_zero,
        show N - 6 + 5 + 1 = N by omega, hc_last]
      exact (continuantModStep v (2 : ℤ)).apply_symm_apply g
    have hcongr1 : List.foldl (fun s i ↦ (continuantModStep v ↑(c j h₀ g (i + 1))) s)
        (mid j h₀) (List.map (fun x ↦ N - 6 + x) (List.range 5)) =
        (List.range 5).foldl
          (fun s k ↦ continuantModStep v (c j h₀ g ((N - 6) + k + 1) : ℤ) s) (mid j h₀) := by
      rw [List.foldl_map]
    have hcongr2 : List.foldl (fun s i ↦ (continuantModStep v ↑(c j h₀ g (i + 1))) s)
        ((continuantModStep v (2 : ℤ)).symm g) (List.map (fun x ↦ N - 6 + 5 + x) (List.range 1)) =
        (List.range 1).foldl
          (fun s k ↦ continuantModStep v (c j h₀ g ((N - 6 + 5) + k + 1) : ℤ) s)
          ((continuantModStep v (2 : ℤ)).symm g) := by
      rw [List.foldl_map]
    rw [h1, hcongr1, h2, hcongr2, h3]
  have hy_closed : cylinderParamEval (c j h₀ g) N x.val ∈ closedCylinder (c j h₀ g) N := by
    rw [closedCylinder_eq_image hcj]
    exact ⟨x.val, Ico_subset_Icc_self x.property, rfl⟩
  have hclosed_sub : closedCylinder (c j h₀ g) N ⊆ Set.Ioo (a j) (b j) := by
    have hle_nN : n₀ j ≤ N := by
      have := hn₀_add6_lt_N j; omega
    refine (closedCylinder_mono_subset hle_nN hcj).trans ?_
    have hcongr : closedCylinder (c j h₀ g) (n₀ j) = closedCylinder (d j) (n₀ j) :=
      closedCylinder_congr fun k _ hk2 ↦ by
        have hkN : k ≤ N - 6 := hk2.trans (hn₀_lt_N6 j).le
        simp [c, hkN, pref, hk2]
    rw [hcongr]
    exact hsub j
  have hy_Ioo : cylinderParamEval (c j h₀ g) N x.val ∈ Set.Ioo (a j) (b j) := hclosed_sub hy_closed
  have hquarter : (1 : ℝ) / 4 ≤ W h₀ ⟨cylinderParamEval (c j h₀ g) N x.val, hy_mem⟩ := by
    have := hge ⟨cylinderParamEval (c j h₀ g) N x.val, hy_mem⟩ hy_Ioo
    simpa using this
  have hp_prod_ge : pmin_pref * pmin_tail ≤
      ∏ k ∈ Finset.range N,
        1 / (((c j h₀ g (k + 1) : ℝ) + 1) * ((c j h₀ g (k + 1) : ℝ) + 2)) := by
    have hsplit : N = (N - 6) + 5 + 1 := by omega
    conv_rhs => rw [hsplit, Finset.prod_range_add, Finset.prod_range_add]
    have hp1 : p_pref j = ∏ k ∈ Finset.range (N - 6),
        1 / (((c j h₀ g (k + 1) : ℝ) + 1) * ((c j h₀ g (k + 1) : ℝ) + 2)) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      dsimp only [c]; rw [ite_eq_left (by omega)]
    have hp2 : (1 / (((v : ℝ) + 1) * ((v : ℝ) + 2))) ^ 5 ≤ ∏ k ∈ Finset.range 5,
        1 / (((c j h₀ g ((N - 6 + k) + 1) : ℝ) + 1) *
          ((c j h₀ g ((N - 6 + k) + 1) : ℝ) + 2)) := by
      have hcard : (1 / (((v : ℝ) + 1) * ((v : ℝ) + 2))) ^ 5 =
          ∏ _k ∈ Finset.range 5, (1 / (((v : ℝ) + 1) * ((v : ℝ) + 2))) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hcard]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      dsimp only [c]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have hle_v : (e j h₀ ((continuantModStep v (2 : ℤ)).symm g)
          (Fin.ofNat 5 (N - 6 + k + 1 - (N - 6) - 1)) : ℝ) ≤ v := by
        exact_mod_cast (Finset.mem_Icc.mp (he_mem j h₀ _ _)).2
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
    have hp3 : (1 / 12 : ℝ) ≤ ∏ k ∈ Finset.range 1,
        1 / (((c j h₀ g ((N - 6 + 5 + k) + 1) : ℝ) + 1) *
          ((c j h₀ g ((N - 6 + 5 + k) + 1) : ℝ) + 2)) := by
      rw [Finset.prod_range_one, add_zero, show N - 6 + 5 + 1 = N by omega, hc_last]
      norm_num
    have hmul23 : pmin_tail ≤
        (∏ k ∈ Finset.range 5,
          1 / (((c j h₀ g ((N - 6 + k) + 1) : ℝ) + 1) *
            ((c j h₀ g ((N - 6 + k) + 1) : ℝ) + 2))) *
        (∏ k ∈ Finset.range 1,
          1 / (((c j h₀ g ((N - 6 + 5 + k) + 1) : ℝ) + 1) *
            ((c j h₀ g ((N - 6 + 5 + k) + 1) : ℝ) + 2))) :=
      mul_le_mul hp2 hp3 (by positivity) (by positivity)
    rw [← hp1, mul_assoc]
    exact mul_le_mul (Finset.inf'_le _ (Finset.mem_univ j)) hmul23 (by positivity)
      (hp_pref_pos j).le
  have hw_eq : W (pullDigitState (c j h₀ g) N g)
      ⟨cylinderParamEval (c j h₀ g) N x.val, hy_mem⟩ =
      W h₀ ⟨cylinderParamEval (c j h₀ g) N x.val, hy_mem⟩ := by
    rw [hpull_eq]
  rw [hw_eq] at hpow_ge
  calc (1 / 4) * (pmin_pref * pmin_tail)
      ≤ (1 / 4) * (∏ k ∈ Finset.range N,
          1 / (((c j h₀ g (k + 1) : ℝ) + 1) * ((c j h₀ g (k + 1) : ℝ) + 2))) :=
        mul_le_mul_of_nonneg_left hp_prod_ge (by norm_num)
    _ = (∏ k ∈ Finset.range N,
          1 / (((c j h₀ g (k + 1) : ℝ) + 1) * ((c j h₀ g (k + 1) : ℝ) + 2))) * (1 / 4) := by ring
    _ ≤ (∏ k ∈ Finset.range N,
          1 / (((c j h₀ g (k + 1) : ℝ) + 1) * ((c j h₀ g (k + 1) : ℝ) + 2))) *
          W h₀ ⟨cylinderParamEval (c j h₀ g) N x.val, hy_mem⟩ :=
        mul_le_mul_of_nonneg_left hquarter (Finset.prod_nonneg fun _ _ ↦ by positivity)
    _ ≤ ((kestenMarkovCLM v ^ N) W) g x := hpow_ge

private def kestenCone (v : ℕ) (A : ℝ) :
    Set ({p : Fin v × Fin v // p ∈ admissibleModPairs v} → BV01) :=
  {W | (∀ g x, 0 ≤ W g x) ∧ ∑ g, (W g).variation ≤ A * kestenJointIntegral v W}

private lemma isConvexCone_kestenCone {v : ℕ} (A : ℝ) :
    IsConvexCone (kestenCone v A) := by
  refine ⟨fun c hc W hW ↦ ⟨fun g x ↦ mul_nonneg hc (hW.1 g x), ?_⟩,
    fun W₁ hW₁ W₂ hW₂ ↦ ⟨fun g x ↦ add_nonneg (hW₁.1 g x) (hW₂.1 g x), ?_⟩,
    fun W hW hnW ↦ ?_⟩
  · simp_rw [Pi.smul_apply, BoundedVariationFun.variation_smul, Real.norm_of_nonneg hc,
      ← Finset.mul_sum, map_smul, smul_eq_mul]
    nlinarith [hW.2]
  · simp_rw [Pi.add_apply, map_add, mul_add]
    exact (Finset.sum_le_sum fun g _ ↦ (W₁ g).variation_add_le (W₂ g)).trans
      (by rw [Finset.sum_add_distrib]; linarith [hW₁.2, hW₂.2])
  · ext g x
    have h1 := hW.1 g x
    have h2 := hnW.1 g x
    simp only [Pi.neg_apply, BoundedVariationFun.neg_apply] at h2
    simp only [Pi.zero_apply, BoundedVariationFun.zero_apply]
    linarith

private lemma kestenCone_integral_pos {v : ℕ} (hv : 2 ≤ v) {A : ℝ}
    {W : {p : Fin v × Fin v // p ∈ admissibleModPairs v} → BV01}
    (hW : W ∈ kestenCone v A) (hW0 : W ≠ 0) : 0 < kestenJointIntegral v W := by
  let ν := Dynamics.restrictIcoMeasure gaussMeasure
  have : IsProbabilityMeasure ν := isProbabilityMeasure_restrictIco_gauss
  have hk_pos : (0 : ℝ) < admissibleModPairCard v := Nat.cast_pos.mpr (admissibleModPairCard_pos hv)
  have hnn : 0 ≤ kestenJointIntegral v W := by
    rw [kestenJointIntegral_def]
    exact mul_nonneg (inv_nonneg.mpr hk_pos.le)
      (Finset.sum_nonneg fun g _ ↦ integral_nonneg (hW.1 g))
  rcases hnn.eq_or_lt with hzero | hpos
  · exfalso; apply hW0
    have hvar : ∑ g, (W g).variation ≤ 0 := by simpa only [← hzero, mul_zero] using hW.2
    have hvar_zero : ∀ g, (W g).variation = 0 := fun g ↦
      le_antisymm ((Finset.single_le_sum (fun _ _ ↦ BoundedVariationFun.variation_nonneg _)
        (Finset.mem_univ g)).trans hvar) (W g).variation_nonneg
    have hsum_zero : ∑ g, ∫ x, W g x ∂ν = 0 := by
      have h0 : (admissibleModPairCard v : ℝ)⁻¹ * ∑ g, ∫ x, W g x ∂ν = 0 := by
        simpa [kestenJointIntegral_def] using hzero.symm
      rw [mul_eq_zero, or_iff_right (inv_ne_zero hk_pos.ne')] at h0
      exact h0
    have hint_zero : ∀ g, ∫ x, W g x ∂ν = 0 := fun g ↦
      le_antisymm ((Finset.single_le_sum (fun h _ ↦ integral_nonneg (hW.1 h))
        (Finset.mem_univ g)).trans hsum_zero.le) (integral_nonneg (hW.1 g))
    ext g x
    have habs : ∫ y, |W g y| ∂ν = 0 :=
      (integral_congr_ae (ae_of_all _ fun y ↦ abs_of_nonneg (hW.1 g y))).trans (hint_zero g)
    have hsup : (W g).supNorm ≤ 0 := by
      simpa only [hvar_zero g, habs, add_zero] using
        supNorm_le_variation_add_integral_abs (ν := ν) (W g)
    exact norm_le_zero_iff.mp (((W g).norm_apply_le_supNorm x).trans hsup)
  · exact hpos

private lemma kesten_iterated_lasota_yorke {v : ℕ} (hv : 2 ≤ v) :
    ∀ k ≥ 1, ∀ W : {p : Fin v × Fin v // p ∈ admissibleModPairs v} → BV01,
      ∑ g, (((kestenMarkovCLM v ^ k) W) g).variation ≤
        (19 / 24 : ℝ) ^ k * (∑ g, (W g).variation) +
          ((24 / 5 : ℝ) * gaussMarkovLasotaYorkeConst) *
            ∑ g, ∫ x, |W g x| ∂(Dynamics.restrictIcoMeasure gaussMeasure) := by
  let ν := Dynamics.restrictIcoMeasure gaussMeasure
  have : IsProbabilityMeasure ν := isProbabilityMeasure_restrictIco_gauss
  let G := {p : Fin v × Fin v // p ∈ admissibleModPairs v}
  have hL1_pow : ∀ n (W : G → BV01),
      ∑ g : G, ∫ x, |((kestenMarkovCLM v ^ n) W) g x| ∂ν ≤ ∑ g : G, ∫ x, |W g x| ∂ν := by
    intro n W
    have hlip : LipschitzWith 1 (abs : ℝ → ℝ) := LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      exact abs_abs_sub_abs_le_abs_sub x y
    let aW : G → BV01 := fun g ↦
      ⟨fun x ↦ |W g x|, hlip.comp_boundedVariationOn (W g).boundedVariationOn⟩
    have hpt : ∀ g x, |((kestenMarkovCLM v ^ n) W) g x| ≤ ((kestenMarkovCLM v ^ n) aW) g x :=
      fun g x ↦ by
        have hp1 := pow_kestenMarkovCLM_nonneg (v := v) (W := aW - W)
          (fun h y ↦ by change 0 ≤ |W h y| - W h y; linarith [le_abs_self (W h y)]) n g x
        have hp2 := pow_kestenMarkovCLM_nonneg (v := v) (W := aW + W)
          (fun h y ↦ by change 0 ≤ |W h y| + W h y; linarith [neg_le_abs (W h y)]) n g x
        rw [map_sub, Pi.sub_apply, BoundedVariationFun.sub_apply] at hp1
        rw [map_add, Pi.add_apply, BoundedVariationFun.add_apply] at hp2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hle_sum : ∑ g : G, ∫ x, |((kestenMarkovCLM v ^ n) W) g x| ∂ν ≤
        ∑ g : G, ∫ x, ((kestenMarkovCLM v ^ n) aW) g x ∂ν :=
      Finset.sum_le_sum fun g _ ↦
        integral_mono (integrable_boundedVariationFun (((kestenMarkovCLM v ^ n) W) g)).norm
          (integrable_boundedVariationFun (((kestenMarkovCLM v ^ n) aW) g)) (hpt g)
    have hcons : ∀ (m : ℕ) (U : G → BV01),
        kestenJointIntegral v ((kestenMarkovCLM v ^ m) U) = kestenJointIntegral v U := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro U; rw [pow_succ', mul_apply_eq_comp, kestenJointIntegral_kestenMarkovCLM, ih]
    have hjoint := hcons n aW
    have hk_pos : (0 : ℝ) < admissibleModPairCard v :=
      Nat.cast_pos.mpr (admissibleModPairCard_pos hv)
    simp only [kestenJointIntegral_def] at hjoint
    have hsum_eq : ∑ g : G, ∫ x, ((kestenMarkovCLM v ^ n) aW) g x ∂ν =
        ∑ g : G, ∫ x, aW g x ∂ν :=
      mul_left_cancel₀ (inv_ne_zero hk_pos.ne') hjoint
    exact hle_sum.trans_eq hsum_eq
  intro k hk
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction k' with
  | zero =>
    intro W; rw [zero_add, pow_one, pow_one]
    have hB_le : gaussMarkovLasotaYorkeConst ≤ (24 / 5 : ℝ) * gaussMarkovLasotaYorkeConst := by
      linarith [gaussMarkovLasotaYorkeConst_pos]
    have hIabs : 0 ≤ ∑ g : G, ∫ x, |W g x| ∂ν :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
    linarith [sum_variation_kestenMarkovCLM_le v W, mul_le_mul_of_nonneg_right hB_le hIabs]
  | succ k' ih =>
    intro W
    rw [show k' + 1 + 1 = 1 + (k' + 1) by ring, pow_add, pow_one, mul_apply_eq_comp]
    have hstep := sum_variation_kestenMarkovCLM_le v ((kestenMarkovCLM v ^ (k' + 1)) W)
    have hcoeff : (19 / 24 : ℝ) * ((24 / 5 : ℝ) * gaussMarkovLasotaYorkeConst) +
        gaussMarkovLasotaYorkeConst = (24 / 5 : ℝ) * gaussMarkovLasotaYorkeConst := by ring
    calc ∑ g : G, (kestenMarkovCLM v ((kestenMarkovCLM v ^ (k' + 1)) W) g).variation
        ≤ (19 / 24 : ℝ) * ∑ g : G, (((kestenMarkovCLM v ^ (k' + 1)) W) g).variation +
            gaussMarkovLasotaYorkeConst *
              ∑ g : G, ∫ x, |((kestenMarkovCLM v ^ (k' + 1)) W) g x| ∂ν := hstep
      _ ≤ (19 / 24 : ℝ) * ((19 / 24 : ℝ) ^ (k' + 1) * ∑ g : G, (W g).variation +
              ((24 / 5 : ℝ) * gaussMarkovLasotaYorkeConst) * ∑ g : G, ∫ x, |W g x| ∂ν) +
            gaussMarkovLasotaYorkeConst * ∑ g : G, ∫ x, |W g x| ∂ν :=
          add_le_add (mul_le_mul_of_nonneg_left (ih W) (by norm_num))
            (mul_le_mul_of_nonneg_left (hL1_pow (k' + 1) W) gaussMarkovLasotaYorkeConst_pos.le)
      _ = (19 / 24 : ℝ) ^ (1 + (k' + 1)) * ∑ g : G, (W g).variation +
            ((24 / 5 : ℝ) * gaussMarkovLasotaYorkeConst) * ∑ g : G, ∫ x, |W g x| ∂ν := by
          rw [pow_add, pow_one]; linear_combination (∑ g : G, ∫ x, |W g x| ∂ν) * hcoeff

/-- **Skew-Product BV Spectral Gap**: for every `v ≥ 2`, there exist `C > 0` and `θ ∈ (0, 1)` such
that `(kestenMarkovCLM v ^ p) W` converges exponentially in BV norm to
`(kestenJointIntegral v W) • kestenUnitFamily v` for all `W` and `p : ℕ`. -/
private lemma kesten_equipartition {ν : Measure Ico01} [IsProbabilityMeasure ν]
    (hν_atom : ∀ y : Ico01, ν {y} = 0) {K : ℕ} (hK : 1 ≤ K) :
    ∃ t : Fin (K + 1) → ℝ, t 0 = 0 ∧ t (Fin.last K) = 1 ∧
      (∀ j : Fin K, 0 ≤ t j.castSucc ∧ t j.castSucc < t j.succ ∧ t j.succ ≤ 1) ∧
      (∀ j : Fin K, (ν ((Subtype.val : Ico01 → ℝ) ⁻¹'
        Set.Ico (t j.castSucc) (t j.succ))).toReal = 1 / K) := by
  let val : Ico01 → ℝ := Subtype.val
  set F : ℝ → ℝ := fun s ↦ (ν (val ⁻¹' Set.Ico 0 s)).toReal
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = 1 := by simp [F, show val ⁻¹' Set.Ico (0 : ℝ) 1 = univ by ext x; simp [val]]
  have hmono : Monotone F := fun _ _ h ↦ ENNReal.toReal_mono (measure_ne_top ν _)
    (measure_mono (preimage_mono (Ico_subset_Ico_right h)))
  have hcont : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun t ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    have hinv_anti : ∀ {m n : ℕ}, m ≤ n →
        (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      fun h ↦ one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
    have hleft : Tendsto (fun n : ℕ ↦ F (t - 1 / ((n : ℝ) + 1))) atTop (𝓝 (F t)) := by
      have hU : (⋃ n : ℕ, val ⁻¹' Set.Ico (0 : ℝ) (t - 1 / ((n : ℝ) + 1))) =
          val ⁻¹' Set.Ico 0 t := by
        ext x; simp only [mem_iUnion, mem_preimage, mem_Ico]
        refine ⟨fun ⟨n, h1, h2⟩ ↦
          ⟨h1, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩,
          fun ⟨h1, h2⟩ ↦ ?_⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h2); exact ⟨n, h1, by linarith⟩
      have hm : Monotone (fun n : ℕ ↦ val ⁻¹' Set.Ico (0 : ℝ) (t - 1 / ((n : ℝ) + 1))) :=
        fun _ _ h ↦ preimage_mono (Ico_subset_Ico_right (sub_le_sub_left (hinv_anti h) t))
      have ht := tendsto_measure_iUnion_atTop (μ := ν) hm
      rw [hU] at ht; exact (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp ht
    have hright : Tendsto (fun n : ℕ ↦ F (t + 1 / ((n : ℝ) + 1))) atTop (𝓝 (F t)) := by
      have hI : (⋂ n : ℕ, val ⁻¹' Set.Ico (0 : ℝ) (t + 1 / ((n : ℝ) + 1))) =
          val ⁻¹' Set.Icc 0 t := by
        ext x; simp only [mem_iInter, mem_preimage, mem_Ico, mem_Icc]
        refine ⟨fun h ↦ ⟨(h 0).1, le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩,
          fun ⟨h1, h2⟩ n ↦ ⟨h1, lt_of_le_of_lt h2 (lt_add_of_pos_right t (by positivity))⟩⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ; linarith [(h n).2]
      have ha : Antitone (fun n : ℕ ↦ val ⁻¹' Set.Ico (0 : ℝ) (t + 1 / ((n : ℝ) + 1))) :=
        fun _ _ h ↦ preimage_mono (Ico_subset_Ico_right (add_le_add_right (hinv_anti h) t))
      have ht := tendsto_measure_iInter_atTop (μ := ν)
        (fun _ ↦ (measurableSet_Ico.preimage measurable_subtypeVal).nullMeasurableSet) ha
        ⟨0, measure_ne_top ν _⟩
      have hIcc : ν (val ⁻¹' Set.Icc (0 : ℝ) t) = ν (val ⁻¹' Set.Ico (0 : ℝ) t) := by
        refine le_antisymm ?_ (measure_mono (preimage_mono Ico_subset_Icc_self))
        by_cases ht : t ∈ Set.Ico (0 : ℝ) 1
        · have hsub :
              val ⁻¹' Set.Icc (0 : ℝ) t ⊆ (val ⁻¹' Set.Ico (0 : ℝ) t) ∪ {⟨t, ht⟩} :=
            fun x hx ↦ (lt_or_eq_of_le hx.2).elim (fun h ↦ Or.inl ⟨hx.1, h⟩)
              (fun h ↦ Or.inr (Subtype.ext h))
          exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hν_atom, add_zero]))
        · exact measure_mono fun x hx ↦ ⟨hx.1, lt_of_le_of_ne hx.2 fun h ↦ ht (h ▸ x.property)⟩
      rw [hI, hIcc] at ht; exact (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp ht
    obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.mp hleft ε hε
    obtain ⟨n₂, hn₂⟩ := Metric.tendsto_atTop.mp hright ε hε
    refine ⟨min (1 / ((n₁ : ℝ) + 1)) (1 / ((n₂ : ℝ) + 1)), by positivity, fun s hs ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hs ⊢
    have hd1 := abs_lt.mp (by simpa only [Real.dist_eq] using hn₁ n₁ le_rfl)
    have hd2 := abs_lt.mp (by simpa only [Real.dist_eq] using hn₂ n₂ le_rfl)
    exact ⟨by linarith [hmono (show t - 1 / ((n₁ : ℝ) + 1) ≤ s by
        linarith [min_le_left (1 / ((n₁ : ℝ) + 1)) (1 / ((n₂ : ℝ) + 1))])],
      by linarith [hmono (show s ≤ t + 1 / ((n₂ : ℝ) + 1) by
        linarith [min_le_right (1 / ((n₁ : ℝ) + 1)) (1 / ((n₂ : ℝ) + 1))])]⟩
  have hex : ∀ i : Fin (K + 1), ∃ s ∈ Set.Icc (0 : ℝ) 1, F s = (i.val : ℝ) / K ∧
      (i = 0 → s = 0) ∧ (i = Fin.last K → s = 1) := fun i ↦ by
    by_cases hi0 : i = 0
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by subst hi0; simp [hF0], fun _ ↦ rfl,
        fun h ↦ by have := congrArg Fin.val (hi0.symm.trans h); simp at this; omega⟩
    by_cases hiK : i = Fin.last K
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_, fun h ↦ (hi0 h).elim, fun _ ↦ rfl⟩
      subst hiK; simp [hF1, (show (K : ℝ) ≠ 0 by positivity)]
    have hmem : (i.val : ℝ) / K ∈ Set.Icc (F 0) (F 1) := by
      rw [hF0, hF1]; exact ⟨by positivity, (div_le_one (by positivity)).mpr
        (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩
    obtain ⟨s, hs, hFs⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn hmem
    exact ⟨s, hs, hFs, fun h ↦ (hi0 h).elim, fun h ↦ (hiK h).elim⟩
  choose t ht_mem htF ht0 htK using hex
  have hlt : ∀ j : Fin K, t j.castSucc < t j.succ := fun j ↦ by
    by_contra hge; push Not at hge
    have hFle := hmono hge; rw [htF j.succ, htF j.castSucc,
      div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < K)] at hFle
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at hFle; linarith
  refine ⟨t, ht0 0 rfl, htK (Fin.last K) rfl,
    fun j ↦ ⟨(ht_mem j.castSucc).1, hlt j, (ht_mem j.succ).2⟩, fun j ↦ ?_⟩
  have hunion : val ⁻¹' Set.Ico 0 (t j.succ) =
      (val ⁻¹' Set.Ico 0 (t j.castSucc)) ∪ (val ⁻¹' Set.Ico (t j.castSucc) (t j.succ)) := by
    ext x; simp only [mem_preimage, mem_union, mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ ↦ (lt_or_ge (val x) (t j.castSucc)).elim
      (fun h ↦ Or.inl ⟨h1, h⟩) (fun h ↦ Or.inr ⟨h, h2⟩),
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans (hlt j)⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨(ht_mem j.castSucc).1.trans h1, h2⟩)⟩
  have hdisj : Disjoint (val ⁻¹' Set.Ico 0 (t j.castSucc))
      (val ⁻¹' Set.Ico (t j.castSucc) (t j.succ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  have hadd := congrArg ENNReal.toReal (measure_union (μ := ν) hdisj
    (measurableSet_Ico.preimage measurable_subtypeVal))
  rw [← hunion, ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)] at hadd
  have h2 : F (t j.succ) = ((j.val : ℝ) + 1) / K := by
    simpa [Fin.val_succ, Nat.cast_add, Nat.cast_one] using htF j.succ
  dsimp only [F] at h2; rw [show (ν (val ⁻¹' Set.Ico 0 (t j.castSucc))).toReal = (j.val : ℝ) / K
    from htF j.castSucc, h2] at hadd
  linarith [show ((j.val : ℝ) + 1) / K - (j.val : ℝ) / K = 1 / K by rw [← sub_div]; ring]

private lemma kesten_exists_interval_ge_quarter {ν : Measure Ico01} [IsProbabilityMeasure ν]
    {A : ℝ} {K : ℕ} (hK : 1 ≤ K) (hKA : A ≤ (K : ℝ) / 2)
    (t : Fin (K + 1) → ℝ) (ht0 : t 0 = 0) (htK : t (Fin.last K) = 1)
    (ht_mono : ∀ j : Fin K, 0 ≤ t j.castSucc ∧ t j.castSucc < t j.succ ∧ t j.succ ≤ 1)
    (ht_meas : ∀ j : Fin K, (ν ((Subtype.val : Ico01 → ℝ) ⁻¹'
      Set.Ico (t j.castSucc) (t j.succ))).toReal = 1 / K)
    {w₀ : BV01} (hw₀_var : w₀.variation ≤ A) (hw₀_int : ∫ z, w₀ z ∂ν = 1) :
    ∃ j : Fin K, ∀ y : Ico01,
      y.val ∈ Set.Ioo (t j.castSucc) (t j.succ) → (1 : ℝ) / 4 ≤ w₀ y := by
  by_contra hno; push Not at hno; choose y hy_mem hy_lt using hno
  let J : Fin K → Set Ico01 :=
    fun j ↦ (Subtype.val : Ico01 → ℝ) ⁻¹' Set.Ico (t j.castSucc) (t j.succ)
  have ht_strict : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun j ↦ (ht_mono j).2.1
  have hJ_meas : ∀ j, MeasurableSet (J j) :=
    fun _ ↦ measurableSet_Ico.preimage measurable_subtypeVal
  have hJ_disj : Pairwise fun j₁ j₂ ↦ Disjoint (J j₁) (J j₂) := by
    intro j₁ j₂ hne
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact (this hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)).symm
    exact Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge
      ((ht_strict.monotone (show j₁.succ ≤ j₂.castSucc from hlt)).trans h2.1) h1.2
  have hJ_union : (⋃ j : Fin K, J j) = univ := by
    ext z; simp only [mem_iUnion, mem_univ, iff_true]
    have hz0 : t 0 ≤ z.val := by rw [ht0]; exact z.property.1
    have haux : ∀ (n : ℕ) (hn : n ≤ K), z.val < t ⟨n, Nat.lt_succ_of_le hn⟩ →
        ∃ (r : ℕ) (hr : r < n), t ⟨r, Nat.lt_succ_of_lt (hr.trans_le hn)⟩ ≤ z.val ∧
          z.val < t ⟨r + 1, Nat.succ_lt_succ (hr.trans_le hn)⟩ := by
      intro n; induction n with
      | zero => intro _ h; exact absurd h (not_lt_of_ge hz0)
      | succ n ih =>
        intro hn hlt
        by_cases hle : t ⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩ ≤ z.val
        · exact ⟨n, Nat.lt_succ_self n, hle, hlt⟩
        · obtain ⟨r, hr, h1, h2⟩ := ih (Nat.le_of_succ_le hn) (not_le.mp hle)
          exact ⟨r, hr.trans (Nat.lt_succ_self n), h1, h2⟩
    obtain ⟨r, hr, h1, h2⟩ := haux K le_rfl (by rw [← Fin.last, htK]; exact z.property.2)
    exact ⟨⟨r, hr⟩, h1, h2⟩
  have hsum_int' : ∫ z, w₀ z ∂ν = ∑ j : Fin K, ∫ z in J j, w₀ z ∂ν := by
    rw [← setIntegral_univ, ← hJ_union,
      integral_iUnion_fintype hJ_meas hJ_disj fun _ ↦
        (integrable_boundedVariationFun w₀).integrableOn]
  have hbound_j : ∀ j : Fin K, ∫ z in J j, w₀ z ∂ν ≤
      ((1 : ℝ) / 4 + (eVariationOn w₀ (J j)).toReal) * (1 / K) := fun j ↦ by
    have hbvJ : BoundedVariationOn (w₀ : Ico01 → ℝ) (J j) :=
      ne_top_of_le_ne_top w₀.eVariationOn_ne_top (eVariationOn.mono w₀ (subset_univ _))
    calc ∫ z in J j, w₀ z ∂ν
        ≤ ∫ _ in J j, ((1 : ℝ) / 4 + (eVariationOn w₀ (J j)).toReal) ∂ν :=
          setIntegral_mono_on (integrable_boundedVariationFun w₀).integrableOn
            (integrableOn_const (measure_ne_top ν _)) (hJ_meas j) fun z hz ↦ by
              have hd := hbvJ.dist_le hz ⟨(hy_mem j).1.le, (hy_mem j).2⟩
              rw [Real.dist_eq] at hd; linarith [le_abs_self (w₀ z - w₀ (y j)), hy_lt j]
      _ = ((1 : ℝ) / 4 + (eVariationOn w₀ (J j)).toReal) * (1 / K) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, ← ht_meas j]; rfl
  have hsum_var_J : ∑ j : Fin K, (eVariationOn w₀ (J j)).toReal ≤ A := by
    let val : Ico01 → ℝ := Subtype.val
    have hle_enn : ∀ (r : ℕ) (hr : r ≤ K),
        ∑ j : Fin r,
          eVariationOn w₀ (val ⁻¹' Set.Ico (t ⟨j.val, by omega⟩) (t ⟨j.val + 1, by omega⟩)) ≤
        eVariationOn w₀ (val ⁻¹' Set.Ico 0 (t ⟨r, by omega⟩)) := by
      intro r; induction r with
      | zero => intro _; simp [ht0]
      | succ r ih =>
        intro hr; rw [Fin.sum_univ_castSucc]
        have h2 := eVariationOn.add_le_union (f := (w₀ : Ico01 → ℝ))
          (s := val ⁻¹' Set.Ico 0 (t ⟨r, by omega⟩))
          (t := val ⁻¹' Set.Ico (t ⟨r, by omega⟩) (t ⟨r + 1, by omega⟩))
          (fun z₁ hz₁ z₂ hz₂ ↦ Subtype.mk_le_mk.mpr (hz₁.2.le.trans hz₂.1))
        have hsub : (val ⁻¹' Set.Ico 0 (t ⟨r, by omega⟩)) ∪
            (val ⁻¹' Set.Ico (t ⟨r, by omega⟩) (t ⟨r + 1, by omega⟩)) ⊆
            val ⁻¹' Set.Ico 0 (t ⟨r + 1, by omega⟩) := by
          rintro z (hz | hz)
          · exact ⟨hz.1, hz.2.trans ((ht_mono ⟨r, hr⟩).2.1)⟩
          · exact ⟨z.property.1, hz.2⟩
        exact (add_le_add_left (ih (Nat.le_of_succ_le hr)) _).trans
          (h2.trans (eVariationOn.mono w₀ hsub))
    have hvar_sub : ∑ j : Fin K, (eVariationOn w₀ (J j)).toReal ≤ w₀.variation := by
      rw [BoundedVariationFun.variation_def, ← ENNReal.toReal_sum fun _ _ ↦
        ne_top_of_le_ne_top w₀.eVariationOn_ne_top (eVariationOn.mono w₀ (subset_univ _))]
      exact ENNReal.toReal_mono w₀.eVariationOn_ne_top
        ((hle_enn K le_rfl).trans (eVariationOn.mono w₀ (subset_univ _)))
    exact hvar_sub.trans hw₀_var
  have hKpos : (0 : ℝ) < K := by positivity
  have htot : (1 : ℝ) ≤ (1 : ℝ) / 4 + A / K := by
    calc (1 : ℝ) = ∑ j : Fin K, ∫ z in J j, w₀ z ∂ν := hw₀_int.symm.trans hsum_int'
      _ ≤ ∑ j : Fin K, ((1 : ℝ) / 4 + (eVariationOn w₀ (J j)).toReal) * (1 / K) :=
          Finset.sum_le_sum fun j _ ↦ hbound_j j
      _ = (1 : ℝ) / 4 + (∑ j : Fin K, (eVariationOn w₀ (J j)).toReal) / K := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; field_simp [hKpos.ne']
      _ ≤ (1 : ℝ) / 4 + A / K := by gcongr
  linarith [(div_le_iff₀ hKpos).mpr (by linarith : A ≤ (1 : ℝ) / 2 * K)]

private lemma kesten_cone_norm_sub_le {v : ℕ} (hv : 2 ≤ v) {A : ℝ} (hA : 0 ≤ A)
    {U V : {p : Fin v × Fin v // p ∈ admissibleModPairs v} → BV01}
    (hU : U ∈ kestenCone v A) (hIU : kestenJointIntegral v U = 1)
    (hIV : kestenJointIntegral v V = 1)
    (hcomp : AreConeComparable (kestenCone v A) U V) :
    ‖V - U‖ ≤ (admissibleModPairCard v : ℝ) * (4 * A + 1) *
      (Real.exp (coneHilbertDist (kestenCone v A) U V) - 1) := by
  let ν := Dynamics.restrictIcoMeasure gaussMeasure
  have : IsProbabilityMeasure ν := isProbabilityMeasure_restrictIco_gauss
  let G := {p : Fin v × Fin v // p ∈ admissibleModPairs v}
  have hk_pos : (0 : ℝ) < admissibleModPairCard v := Nat.cast_pos.mpr (admissibleModPairCard_pos hv)
  have hC := isConvexCone_kestenCone (v := v) A
  have hU0 : U ≠ 0 := fun h ↦ by rw [h, map_zero] at hIU; norm_num at hIU
  have hstep : ∀ a₁ b₁ : ℝ, 0 < a₁ → a₁ ≤ b₁ →
      V - a₁ • U ∈ kestenCone v A → b₁ • U - V ∈ kestenCone v A →
      ‖V - U‖ ≤ (admissibleModPairCard v : ℝ) * (4 * A + 1) * (b₁ / a₁ - 1) := by
    intro a₁ b₁ ha₁ hab₁ ha₁C hb₁C
    have hI_nonneg : ∀ W ∈ kestenCone v A, 0 ≤ kestenJointIntegral v W := fun W hW ↦ by
      rw [kestenJointIntegral_def]
      exact mul_nonneg (inv_nonneg.mpr hk_pos.le)
        (Finset.sum_nonneg fun g _ ↦ integral_nonneg (hW.1 g))
    obtain ⟨ha₁1, _, hba₁⟩ := cone_bracket_bounds (kestenJointIntegral v).toLinearMap
      hI_nonneg hIU hIV ha₁ hab₁ ha₁C hb₁C
    have hvar_g : ∀ g : G, ((V - U) g).variation ≤ 2 * A * (1 - a₁) := fun g ↦ by
      have hdecomp : (V - U) g = (V - a₁ • U) g + (-(1 - a₁)) • U g := by
        ext y; simp only [Pi.sub_apply, Pi.smul_apply, BoundedVariationFun.sub_apply,
          BoundedVariationFun.add_apply, BoundedVariationFun.smul_apply, smul_eq_mul]; ring
      rw [hdecomp]
      have h1 : ((V - a₁ • U) g).variation ≤ A * (1 - a₁) := by
        have hint : kestenJointIntegral v (V - a₁ • U) = 1 - a₁ := by
          rw [map_sub, map_smul, smul_eq_mul, hIV, hIU, mul_one]
        have hs := (Finset.single_le_sum (fun _ _ ↦ BoundedVariationFun.variation_nonneg _)
          (Finset.mem_univ g)).trans ha₁C.2
        simpa only [hint] using hs
      have h2 : ((-(1 - a₁)) • U g).variation ≤ A * (1 - a₁) := by
        rw [BoundedVariationFun.variation_smul, norm_neg, Real.norm_of_nonneg (by linarith)]
        have hs := (Finset.single_le_sum (fun _ _ ↦ BoundedVariationFun.variation_nonneg _)
          (Finset.mem_univ g)).trans hU.2
        rw [hIU, mul_one] at hs
        nlinarith
      exact (BoundedVariationFun.variation_add_le _ _).trans (by linarith)
    have hL1_g : ∀ g : G, ∫ y, |((V - U) g) y| ∂ν ≤
        (admissibleModPairCard v : ℝ) * (b₁ - a₁) := fun g ↦ by
      have hsum_U : ∫ y, (U g) y ∂ν ≤ (admissibleModPairCard v : ℝ) := by
        have h1 : ∫ y, (U g) y ∂ν ≤ ∑ h : G, ∫ y, (U h) y ∂ν :=
          Finset.single_le_sum (f := fun h : G ↦ ∫ y, (U h) y ∂ν)
            (fun h _ ↦ integral_nonneg (hU.1 h)) (Finset.mem_univ g)
        have h2 : ∑ h : G, ∫ y, (U h) y ∂ν = (admissibleModPairCard v : ℝ) := by
          have hIU' := congrArg ((admissibleModPairCard v : ℝ) * ·) hIU
          rw [kestenJointIntegral_def, ← mul_assoc, mul_inv_cancel₀ hk_pos.ne',
            one_mul, mul_one] at hIU'
          exact hIU'
        exact h1.trans_eq h2
      calc ∫ y, |((V - U) g) y| ∂ν
          ≤ ∫ y, (b₁ - a₁) * (U g) y ∂ν :=
            integral_mono (integrable_boundedVariationFun ((V - U) g)).norm
              ((integrable_boundedVariationFun (U g)).const_mul _) fun y ↦ by
                have hlo := ha₁C.1 g y; have hhi := hb₁C.1 g y
                simp only [Pi.sub_apply, Pi.smul_apply, BoundedVariationFun.sub_apply,
                  BoundedVariationFun.smul_apply, smul_eq_mul] at hlo hhi ⊢
                exact abs_le.mpr ⟨by nlinarith [hU.1 g y], by nlinarith [hU.1 g y]⟩
        _ = (b₁ - a₁) * ∫ y, (U g) y ∂ν := integral_const_mul _ _
        _ ≤ (b₁ - a₁) * (admissibleModPairCard v : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_U (by linarith)
        _ = (admissibleModPairCard v : ℝ) * (b₁ - a₁) := by ring
    rw [pi_norm_le_iff_of_nonneg
      (mul_nonneg (mul_nonneg hk_pos.le (by linarith)) (by linarith [hba₁]))]
    intro g
    have hvar_g' : ((V - U) g).variation ≤ 2 * A * (b₁ - a₁) :=
      (hvar_g g).trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith [hA]))
    have h4A_ge : 4 * A * (b₁ - a₁) ≤ (admissibleModPairCard v : ℝ) * (4 * A) * (b₁ - a₁) := by
      have hk_ge1 : (1 : ℝ) ≤ admissibleModPairCard v := by
        exact_mod_cast admissibleModPairCard_pos hv
      have hba_nn : 0 ≤ b₁ - a₁ := by linarith
      nlinarith [mul_nonneg hA hba_nn]
    calc ‖(V - U) g‖
        ≤ 2 * ((V - U) g).variation + ∫ y, |((V - U) g) y| ∂ν :=
          norm_le_two_mul_variation_add_integral_abs (ν := ν) ((V - U) g)
      _ ≤ 2 * (2 * A * (b₁ - a₁)) + (admissibleModPairCard v : ℝ) * (b₁ - a₁) :=
          add_le_add (mul_le_mul_of_nonneg_left hvar_g' (by norm_num)) (hL1_g g)
      _ = 4 * A * (b₁ - a₁) + (admissibleModPairCard v : ℝ) * (b₁ - a₁) := by ring
      _ ≤ (admissibleModPairCard v : ℝ) * (4 * A) * (b₁ - a₁) +
            (admissibleModPairCard v : ℝ) * (b₁ - a₁) := by linarith
      _ = (admissibleModPairCard v : ℝ) * (4 * A + 1) * (b₁ - a₁) := by ring
      _ ≤ (admissibleModPairCard v : ℝ) * (4 * A + 1) * (b₁ / a₁ - 1) :=
          mul_le_mul_of_nonneg_left hba₁ (by positivity)
  obtain ⟨a₀, b₀, ha₀, ha₀b₀, ha₀C, hb₀C⟩ := hcomp
  obtain ⟨ha₀α, hαβ, _⟩ := coneAlpha_le_coneBeta hC hU hU0 ha₀ ha₀b₀ ha₀C hb₀C
  have hα0 : 0 < coneAlpha (kestenCone v A) U V := ha₀.trans_le ha₀α
  set R := coneBeta (kestenCone v A) U V / coneAlpha (kestenCone v A) U V
  have hRpos : 0 < R := div_pos (hα0.trans_le hαβ) hα0
  have h4A1 : 0 < (admissibleModPairCard v : ℝ) * (4 * A + 1) := by positivity
  rw [coneHilbertDist_def, Real.exp_log hRpos]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ := Real.log (1 + ε / ((admissibleModPairCard v : ℝ) * (4 * A + 1) * R))
  have hδpos : 0 < δ := Real.log_pos (by linarith [div_pos hε (mul_pos h4A1 hRpos)])
  have he1 : 1 < Real.exp (δ / 2) := Real.one_lt_exp_iff.mpr (by linarith)
  have hneA : {a : ℝ | 0 ≤ a ∧ V - a • U ∈ kestenCone v A}.Nonempty := ⟨a₀, ha₀.le, ha₀C⟩
  have hneB : {b : ℝ | 0 ≤ b ∧ b • U - V ∈ kestenCone v A}.Nonempty :=
    ⟨b₀, ha₀.le.trans ha₀b₀, hb₀C⟩
  obtain ⟨a₁, ha₁_mem, ha₁_gt⟩ := exists_lt_of_lt_csSup hneA
    (show coneAlpha (kestenCone v A) U V / Real.exp (δ / 2) <
        sSup {a : ℝ | 0 ≤ a ∧ V - a • U ∈ kestenCone v A} by
      rw [← coneAlpha_def]; exact (div_lt_iff₀ (Real.exp_pos _)).mpr
        (lt_mul_of_one_lt_right hα0 he1))
  obtain ⟨b₁, hb₁_mem, hb₁_lt⟩ := exists_lt_of_csInf_lt hneB
    (show sInf {b : ℝ | 0 ≤ b ∧ b • U - V ∈ kestenCone v A} <
        coneBeta (kestenCone v A) U V * Real.exp (δ / 2) by
      rw [← coneBeta_def]; exact lt_mul_of_one_lt_right (hα0.trans_le hαβ) he1)
  have ha₁_pos : 0 < a₁ := (div_pos hα0 (Real.exp_pos _)).trans ha₁_gt
  have hab₁ : a₁ ≤ b₁ := by
    by_contra hlt; push Not at hlt
    have hba : (b₁ - a₁) • U ∈ kestenCone v A := by
      rw [show (b₁ - a₁) • U = (b₁ • U - V) + (V - a₁ • U) by rw [sub_smul]; abel]
      exact hC.add_mem hb₁_mem.2 ha₁_mem.2
    refine hU0 (hC.eq_zero_of_neg_mem hU ?_)
    rw [show -U = (a₁ - b₁)⁻¹ • ((b₁ - a₁) • U) by
      rw [smul_smul, show (a₁ - b₁)⁻¹ * (b₁ - a₁) = -1 by
        field_simp [(sub_pos.mpr hlt).ne']; ring, neg_one_smul]]
    exact hC.smul_mem (inv_nonneg.mpr (sub_pos.mpr hlt).le) hba
  have hba_lt : b₁ / a₁ < R * Real.exp δ := by
    have he : Real.exp (δ / 2) * Real.exp (δ / 2) = Real.exp δ := by
      rw [← Real.exp_add, add_halves]
    have hβ_pos : 0 < coneBeta (kestenCone v A) U V * Real.exp (δ / 2) :=
      mul_pos (hα0.trans_le hαβ) (Real.exp_pos _)
    exact (div_lt_div_of_pos_right hb₁_lt ha₁_pos).trans
      ((div_lt_div_of_pos_left hβ_pos (div_pos hα0 (Real.exp_pos _)) ha₁_gt).trans_eq
        (by rw [div_div_eq_mul_div, ← he]; dsimp only [R]; ring))
  have hstep1 := hstep a₁ b₁ ha₁_pos hab₁ ha₁_mem.2 hb₁_mem.2
  have hstep2 : (admissibleModPairCard v : ℝ) * (4 * A + 1) * (R * Real.exp δ - 1) =
      (admissibleModPairCard v : ℝ) * (4 * A + 1) * (R - 1) + ε := by
    rw [Real.exp_log (by positivity)]; field_simp [h4A1.ne', hRpos.ne']; ring
  have hstep3 : (admissibleModPairCard v : ℝ) * (4 * A + 1) * (b₁ / a₁ - 1) ≤
      (admissibleModPairCard v : ℝ) * (4 * A + 1) * (R * Real.exp δ - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) h4A1.le
  linarith

private lemma kesten_cone_contraction_from_diam {v : ℕ} (hv : 2 ≤ v)
    {N : ℕ} {A Δ : ℝ} (hA : (admissibleModPairCard v : ℝ) ≤ A) (hΔ : 0 ≤ Δ)
    (hT_maps : ∀ W ∈ kestenCone v A, (kestenMarkovCLM v ^ N) W ∈ kestenCone v A)
    (hdiam : ∀ U ∈ kestenCone v A, U ≠ 0 → ∀ V ∈ kestenCone v A, V ≠ 0 →
      ∃ p q : ℝ, 0 < p ∧ p ≤ q ∧ q / p ≤ Real.exp Δ ∧
        (kestenMarkovCLM v ^ N) V - p • (kestenMarkovCLM v ^ N) U ∈ kestenCone v A ∧
        q • (kestenMarkovCLM v ^ N) U - (kestenMarkovCLM v ^ N) V ∈ kestenCone v A) :
    let T := kestenMarkovCLM v ^ N
    let Λ := Real.tanh (Δ / 4)
    let C₁ := (admissibleModPairCard v : ℝ) * ((4 * A + 1) * Real.exp Δ * Δ)
    (∀ k U, U ∈ kestenCone v A → kestenJointIntegral v U = 1 →
      ∀ V, V ∈ kestenCone v A → kestenJointIntegral v V = 1 →
        ‖(T ^ (k + 1)) V - (T ^ (k + 1)) U‖ ≤ C₁ * Λ ^ k) ∧
    (∀ k W, kestenJointIntegral v W = 0 → ‖(T ^ (k + 1)) W‖ ≤ C₁ * Λ ^ k * ‖W‖) := by
  intro T Λ C₁
  let G := {p : Fin v × Fin v // p ∈ admissibleModPairs v}
  have hk_pos : (0 : ℝ) < admissibleModPairCard v := Nat.cast_pos.mpr (admissibleModPairCard_pos hv)
  have hA0 : 0 ≤ A := hk_pos.le.trans hA
  have hC := isConvexCone_kestenCone (v := v) A
  have hΛ := tanh_div_four_mem_Ico hΔ
  have hpow_cons : ∀ (n : ℕ) (W : G → BV01),
      kestenJointIntegral v ((kestenMarkovCLM v ^ n) W) = kestenJointIntegral v W := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro W; rw [pow_succ', mul_apply_eq_comp, kestenJointIntegral_kestenMarkovCLM, ih]
  have hT_cons : ∀ W : G → BV01, kestenJointIntegral v (T W) = kestenJointIntegral v W :=
    hpow_cons N
  have hT_maps_pow : ∀ (k : ℕ) (W : G → BV01), W ∈ kestenCone v A → (T ^ k) W ∈ kestenCone v A := by
    intro k; induction k with
    | zero => intro _ hW; exact hW
    | succ k ih =>
      intro W hW; rw [pow_succ', mul_apply_eq_comp]; exact hT_maps _ (ih W hW)
  have hT_ne : ∀ (k : ℕ) (W : G → BV01), W ∈ kestenCone v A → W ≠ 0 → (T ^ k) W ≠ 0 := by
    intro k W hW hW0 h0
    have hIW := kestenCone_integral_pos hv hW hW0
    have hci : kestenJointIntegral v ((T ^ k) W) = kestenJointIntegral v W := by
      dsimp only [T]; rw [← pow_mul]; exact hpow_cons (N * k) W
    rw [h0, map_zero] at hci; linarith
  have hdist : ∀ (k : ℕ) (U : G → BV01), U ∈ kestenCone v A → U ≠ 0 →
      ∀ (V : G → BV01), V ∈ kestenCone v A → V ≠ 0 →
      AreConeComparable (kestenCone v A) ((T ^ (k + 1)) U) ((T ^ (k + 1)) V) ∧
        coneHilbertDist (kestenCone v A) ((T ^ (k + 1)) U) ((T ^ (k + 1)) V) ≤
          Λ ^ k * Δ := by
    intro k; induction k with
    | zero =>
      intro U hU hU0 V hV hV0
      obtain ⟨p, q, hp0, hpq, hqp, hpC, hqC⟩ := hdiam U hU hU0 V hV hV0
      refine ⟨⟨p, q, hp0, hpq, by simpa using hpC, by simpa using hqC⟩, ?_⟩
      rw [pow_zero, one_mul, pow_one]
      exact (hilbertProjDist_le_log_div hC (hT_maps U hU) (hT_ne 1 U hU hU0)
        hp0 hpq hpC hqC).trans
        ((Real.log_le_log (div_pos (hp0.trans_le hpq) hp0) hqp).trans_eq (Real.log_exp Δ))
    | succ k ih =>
      intro U hU hU0 V hV hV0
      obtain ⟨hcomp_k, hdist_k⟩ := ih U hU hU0 V hV hV0
      have hUk := hT_maps_pow (k + 1) U hU; have hVk := hT_maps_pow (k + 1) V hV
      have hUk0 := hT_ne (k + 1) U hU hU0; have hVk0 := hT_ne (k + 1) V hV hV0
      obtain ⟨p, q, hp0, hpq, _, hpC, hqC⟩ := hdiam _ hUk hUk0 _ hVk hVk0
      have heq1 : (T ^ (k + 2)) U = T ((T ^ (k + 1)) U) := by
        rw [pow_succ', mul_apply_eq_comp]
      have heq2 : (T ^ (k + 2)) V = T ((T ^ (k + 1)) V) := by
        rw [pow_succ', mul_apply_eq_comp]
      refine ⟨⟨p, q, hp0, hpq, by rw [heq1, heq2]; exact hpC,
        by rw [heq1, heq2]; exact hqC⟩, ?_⟩
      calc coneHilbertDist (kestenCone v A) ((T ^ (k + 2)) U) ((T ^ (k + 2)) V)
          = coneHilbertDist (kestenCone v A) (T ((T ^ (k + 1)) U))
              (T ((T ^ (k + 1)) V)) := by rw [heq1, heq2]
        _ ≤ Λ * coneHilbertDist (kestenCone v A) ((T ^ (k + 1)) U) ((T ^ (k + 1)) V) :=
            hilbertProjDist_map_le hC T.toLinearMap hT_maps hΔ hdiam
              hUk hVk hUk0 hVk0 hcomp_k
        _ ≤ Λ * (Λ ^ k * Δ) := mul_le_mul_of_nonneg_left hdist_k hΛ.1
        _ = Λ ^ (k + 1) * Δ := by rw [pow_succ', mul_assoc]
  have hnorm_cone : ∀ (k : ℕ) (U : G → BV01), U ∈ kestenCone v A → kestenJointIntegral v U = 1 →
      ∀ (V : G → BV01), V ∈ kestenCone v A → kestenJointIntegral v V = 1 →
        ‖(T ^ (k + 1)) V - (T ^ (k + 1)) U‖ ≤ C₁ * Λ ^ k := by
    intro k U hU hIU V hV hIV
    have hU0 : U ≠ 0 := fun h ↦ by rw [h, map_zero] at hIU; norm_num at hIU
    have hV0 : V ≠ 0 := fun h ↦ by rw [h, map_zero] at hIV; norm_num at hIV
    obtain ⟨hcomp, hd_le⟩ := hdist k U hU hU0 V hV hV0
    have hTk_cons : ∀ W : G → BV01, kestenJointIntegral v ((T ^ (k + 1)) W) =
        kestenJointIntegral v W := fun W ↦ by
      dsimp only [T]; rw [← pow_mul]; exact hpow_cons (N * (k + 1)) W
    have hUkC := hT_maps_pow (k + 1) U hU
    have hIUk : kestenJointIntegral v ((T ^ (k + 1)) U) = 1 := by rw [hTk_cons, hIU]
    have hIVk : kestenJointIntegral v ((T ^ (k + 1)) V) = 1 := by rw [hTk_cons, hIV]
    have hnorm := kesten_cone_norm_sub_le hv hA0 hUkC hIUk hIVk hcomp
    set d := coneHilbertDist (kestenCone v A) ((T ^ (k + 1)) U) ((T ^ (k + 1)) V)
    have hd_nn : 0 ≤ d := coneHilbertDist_nonneg hC hUkC (hT_ne (k + 1) U hU hU0) hcomp
    have hd_Δ : d ≤ Δ := hd_le.trans (mul_le_of_le_one_left hΔ (pow_le_one₀ hΛ.1 hΛ.2.le))
    have hexp : Real.exp d - 1 ≤ Real.exp Δ * d := by
      have h2 : Real.exp d - 1 = Real.exp d * (1 - Real.exp (-d)) := by
        rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [h2]; exact (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-d)])
        (Real.exp_pos d).le).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hd_Δ) hd_nn)
    calc ‖(T ^ (k + 1)) V - (T ^ (k + 1)) U‖
        ≤ (admissibleModPairCard v : ℝ) * (4 * A + 1) * (Real.exp d - 1) := hnorm
      _ ≤ (admissibleModPairCard v : ℝ) * (4 * A + 1) * (Real.exp Δ * (Λ ^ k * Δ)) :=
          mul_le_mul_of_nonneg_left
            (hexp.trans (mul_le_mul_of_nonneg_left hd_le (Real.exp_pos Δ).le)) (by positivity)
      _ = C₁ * Λ ^ k := by dsimp only [C₁]; ring
  refine ⟨hnorm_cone, fun k W hW0 ↦ ?_⟩
  by_cases hWn : W = 0
  · rw [hWn, map_zero, norm_zero, mul_zero]
  set S : ℝ := ‖W‖; have hSpos : 0 < S := norm_pos_iff.mpr hWn
  let cS : G → BV01 := fun _ ↦ BoundedVariationFun.const S
  let W₁ : G → BV01 := S⁻¹ • (W + cS)
  let W₂ : G → BV01 := kestenUnitFamily v
  have hadd_int : kestenJointIntegral v (W + cS) = S := by
    have hcS_eq : cS = S • kestenUnitFamily v := by
      ext g x; simp [cS, kestenUnitFamily_apply]
    rw [map_add, hW0, zero_add, hcS_eq, map_smul, smul_eq_mul, kestenJointIntegral_unit hv, mul_one]
  have hW₁C : W₁ ∈ kestenCone v A := hC.smul_mem (inv_nonneg.mpr hSpos.le) ⟨fun g x ↦ by
    rw [Pi.add_apply, BoundedVariationFun.add_apply, BoundedVariationFun.const_apply]
    have := ((W g).norm_apply_le_norm x).trans (norm_le_pi_norm W g)
    rw [Real.norm_eq_abs] at this; linarith [neg_le_abs (W g x)], by
    rw [hadd_int]
    have hvar_sum : ∑ g : G, ((W + cS) g).variation ≤ (admissibleModPairCard v : ℝ) * S := by
      calc ∑ g : G, (W g + BoundedVariationFun.const S).variation
          ≤ ∑ g : G, (W g).variation :=
              Finset.sum_le_sum (f := fun g : G ↦ (W g + BoundedVariationFun.const S).variation)
                (g := fun g : G ↦ (W g).variation) fun g _ ↦
                ((W g).variation_add_le _).trans
                  (by rw [BoundedVariationFun.variation_const, add_zero])
        _ ≤ ∑ _g : G, S :=
              Finset.sum_le_sum (f := fun g : G ↦ (W g).variation)
                (g := fun _ : G ↦ S) fun g _ ↦
                (W g).variation_le_norm.trans (norm_le_pi_norm W g)
        _ = (admissibleModPairCard v : ℝ) * S := by
            rw [Finset.sum_const, Finset.card_univ, fintypeCard_admissibleModPairs, nsmul_eq_mul]
    exact hvar_sum.trans (mul_le_mul_of_nonneg_right hA hSpos.le)⟩
  have hW₂C : W₂ ∈ kestenCone v A := ⟨fun g x ↦ by
    dsimp only [W₂]; rw [kestenUnitFamily_apply]; exact zero_le_one, by
    rw [kestenJointIntegral_unit hv, mul_one]
    have h0 : ∑ g : G, (W₂ g).variation = 0 := by
      refine Finset.sum_eq_zero fun g _ ↦ ?_
      dsimp only [W₂]; rw [kestenUnitFamily_def, BoundedVariationFun.variation_const]
    rw [h0]
    exact hA0⟩
  have hIW₁ : kestenJointIntegral v W₁ = 1 := by
    rw [map_smul, smul_eq_mul, hadd_int, inv_mul_cancel₀ hSpos.ne']
  rw [show W = S • (W₁ - W₂) by
    ext g x; simp only [W₁, W₂, cS, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
      BoundedVariationFun.smul_apply, BoundedVariationFun.sub_apply,
      BoundedVariationFun.add_apply, BoundedVariationFun.const_apply, kestenUnitFamily_apply,
      smul_eq_mul]
    field_simp [hSpos.ne']; ring, map_smul, map_sub, norm_smul, Real.norm_of_nonneg hSpos.le]
  calc S * ‖(T ^ (k + 1)) W₁ - (T ^ (k + 1)) W₂‖
      ≤ S * (C₁ * Λ ^ k) :=
        mul_le_mul_of_nonneg_left
          (hnorm_cone k W₂ hW₂C (kestenJointIntegral_unit hv) W₁ hW₁C hIW₁) hSpos.le
    _ = C₁ * Λ ^ k * S := by ring

private lemma kesten_spectral_gap_from_power_decay {v : ℕ} (hv : 2 ≤ v)
    {N : ℕ} {C₁ Λ : ℝ} (hN : 1 ≤ N) (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ < 1)
    (hmean : ∀ k (W : {p : Fin v × Fin v // p ∈ admissibleModPairs v} → BV01),
      kestenJointIntegral v W = 0 →
      ‖((kestenMarkovCLM v ^ N) ^ (k + 1)) W‖ ≤ C₁ * Λ ^ k * ‖W‖) :
    ∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (W : {p : Fin v × Fin v // p ∈ admissibleModPairs v} → BV01) (p : ℕ),
        ‖(kestenMarkovCLM v ^ p) W - kestenJointIntegral v W • kestenUnitFamily v‖ ≤
          C * θ ^ p * ‖W‖ := by
  let ν := Dynamics.restrictIcoMeasure gaussMeasure
  have : IsProbabilityMeasure ν := isProbabilityMeasure_restrictIco_gauss
  let G := {p : Fin v × Fin v // p ∈ admissibleModPairs v}
  have hk_pos : (0 : ℝ) < admissibleModPairCard v := Nat.cast_pos.mpr (admissibleModPairCard_pos hv)
  have hpow_cons : ∀ (n : ℕ) (W : G → BV01),
      kestenJointIntegral v ((kestenMarkovCLM v ^ n) W) = kestenJointIntegral v W := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro W; rw [pow_succ', mul_apply_eq_comp, kestenJointIntegral_kestenMarkovCLM, ih]
  set Λ' : ℝ := max Λ (1 / 2)
  have hΛ'_pos : 0 < Λ' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hΛ'_lt1 : Λ' < 1 := max_lt hΛ1 (by norm_num)
  set θ : ℝ := Λ' ^ ((1 : ℝ) / N); have hNpos : (0 : ℝ) < N := by positivity
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos hΛ'_pos _
  have hθ_lt1 : θ < 1 := Real.rpow_lt_one hΛ'_pos.le hΛ'_lt1 (by positivity)
  have hθN : θ ^ N = Λ' := by
    dsimp only [θ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hΛ'_pos.le,
      one_div_mul_cancel hNpos.ne', Real.rpow_one]
  set MN : ℝ := (max 1 ‖kestenMarkovCLM v‖) ^ N
  have hpow : ∀ n : ℕ, ‖kestenMarkovCLM v ^ n‖ ≤ ‖kestenMarkovCLM v‖ ^ n := by
    intro n; induction n with
    | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
  have hLr_le : ∀ r < N, ‖kestenMarkovCLM v ^ r‖ ≤ MN := fun r hr ↦
    (hpow r).trans ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖kestenMarkovCLM v‖) r).trans
      (pow_le_pow_right₀ (le_max_left 1 ‖kestenMarkovCLM v‖) hr.le))
  have hunit_norm : ‖kestenUnitFamily v‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro g; rw [kestenUnitFamily_def, BoundedVariationFun.norm_const, Real.norm_eq_abs, abs_one]
  have hjoint_le : ∀ W : G → BV01, |kestenJointIntegral v W| ≤ ‖W‖ := fun W ↦ by
    rw [kestenJointIntegral_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr hk_pos.le)]
    calc (admissibleModPairCard v : ℝ)⁻¹ * |∑ g : G, ∫ x, W g x ∂ν|
        ≤ (admissibleModPairCard v : ℝ)⁻¹ * ∑ g : G, |∫ x, W g x ∂ν| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hk_pos.le)
      _ ≤ (admissibleModPairCard v : ℝ)⁻¹ * ∑ _g : G, ‖W‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ by
            have := ((bvIntegralCLM ν).le_opNorm (W g)).trans
              (mul_le_mul_of_nonneg_right (norm_bvIntegralCLM_le_one ν) (norm_nonneg _))
            rw [bvIntegralCLM_apply, Real.norm_eq_abs, one_mul] at this
            exact this.trans (norm_le_pi_norm W g)) (inv_nonneg.mpr hk_pos.le)
      _ = ‖W‖ := by
          rw [Finset.sum_const, Finset.card_univ, fintypeCard_admissibleModPairs, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul]
  have hpow_fix : ∀ n : ℕ, (kestenMarkovCLM v ^ n) (kestenUnitFamily v) = kestenUnitFamily v := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, kestenMarkovCLM_unit]
  set C₀ : ℝ := (max 1 C₁) * MN * (1 + 1) * (θ ^ (2 * N))⁻¹
  set C : ℝ := max (C₀ + 1) 2
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, θ, ⟨hθ_pos, hθ_lt1⟩, fun W p ↦ ?_⟩
  set W₀ : G → BV01 := W - kestenJointIntegral v W • kestenUnitFamily v
  have hW₀_mean : kestenJointIntegral v W₀ = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, kestenJointIntegral_unit hv, mul_one, sub_self]
  have hW₀_norm : ‖W₀‖ ≤ 2 * ‖W‖ := by
    calc ‖W - kestenJointIntegral v W • kestenUnitFamily v‖
        ≤ ‖W‖ + ‖kestenJointIntegral v W • kestenUnitFamily v‖ := norm_sub_le _ _
      _ = ‖W‖ + |kestenJointIntegral v W| * ‖kestenUnitFamily v‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖W‖ + ‖W‖ * 1 := add_le_add le_rfl (mul_le_mul (hjoint_le W) hunit_norm
          (norm_nonneg _) (norm_nonneg _))
      _ = 2 * ‖W‖ := by ring
  have hsub_eq : (kestenMarkovCLM v ^ p) W - kestenJointIntegral v W • kestenUnitFamily v =
      (kestenMarkovCLM v ^ p) W₀ := by
    dsimp only [W₀]; rw [map_sub, map_smul, hpow_fix]
  rw [hsub_eq]
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · simp only [pow_zero, one_apply_eq_self, mul_one]
    exact hW₀_norm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hLr_W₀ : ∀ r < N, ‖(kestenMarkovCLM v ^ r) W₀‖ ≤ MN * (2 * ‖W‖) := fun r hr ↦
    ((kestenMarkovCLM v ^ r).le_opNorm W₀).trans
      (mul_le_mul (hLr_le r hr) hW₀_norm (norm_nonneg W₀) (by positivity))
  have hC₀_le_C : C₀ ≤ C := le_trans (by linarith) (le_max_left _ _)
  have hC₀le : C₀ * θ ^ p * ‖W‖ ≤ C * θ ^ p * ‖W‖ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₀_le_C (pow_nonneg hθ_pos.le p)) (norm_nonneg W)
  have hθ2N_pos : 0 < θ ^ (2 * N) := pow_pos hθ_pos _
  set k := p / N; set r := p % N
  have hr_lt : r < N := Nat.mod_lt p (by omega)
  have hp_eq : p = N * k + r := (Nat.div_add_mod p N).symm
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos'
  · have hp_lt : p < N := by rw [hp_eq, hk0, mul_zero, zero_add]; exact hr_lt
    have hinv : 1 ≤ (θ ^ (2 * N))⁻¹ * θ ^ p := by
      rw [← div_eq_inv_mul]
      exact (one_le_div hθ2N_pos).mpr (pow_le_pow_of_le_one hθ_pos.le hθ_lt1.le (by omega))
    have hmul := mul_le_mul_of_nonneg_right
      (one_le_mul_of_one_le_of_one_le (le_max_left 1 C₁) hinv)
      (show 0 ≤ MN * (2 * ‖W‖) by positivity)
    exact ((hLr_W₀ p hp_lt).trans (by dsimp only [C₀]; linarith)).trans hC₀le
  · obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' hk_pos'
    have hΛ_pow : Λ ^ k' ≤ (θ ^ (2 * N))⁻¹ * θ ^ p := by
      have h1 : Λ ^ k' ≤ θ ^ (N * k') := by
        rw [pow_mul, hθN]; exact pow_le_pow_left₀ hΛ0 (le_max_left _ _) k'
      have h2 : θ ^ (N * k') * θ ^ (2 * N) ≤ θ ^ p := by
        rw [← pow_add]
        exact pow_le_pow_of_le_one hθ_pos.le hθ_lt1.le (by rw [hp_eq, hk']; nlinarith)
      exact h1.trans ((le_inv_mul_iff₀ hθ2N_pos).mpr (by rw [mul_comm]; exact h2))
    rw [show (kestenMarkovCLM v ^ p) W₀ =
        ((kestenMarkovCLM v ^ N) ^ (k' + 1)) ((kestenMarkovCLM v ^ r) W₀) by
      rw [hp_eq, hk', pow_add, mul_apply_eq_comp, ← pow_mul]]
    have h1 := hmean k' ((kestenMarkovCLM v ^ r) W₀) (by rw [hpow_cons, hW₀_mean])
    have hb' := mul_le_mul
      (mul_le_mul (le_max_right 1 C₁) hΛ_pow (pow_nonneg hΛ0 _) (by positivity))
      (hLr_W₀ r hr_lt) (norm_nonneg _) (by positivity)
    exact (h1.trans (by dsimp only [C₀]; linarith)).trans hC₀le

/-- **Skew-Product BV Spectral Gap**: for every `v ≥ 2`, there exist `C > 0` and `θ ∈ (0, 1)` such
that `(kestenMarkovCLM v ^ p) W` converges exponentially in BV norm to
`(kestenJointIntegral v W) • kestenUnitFamily v` for all `W` and `p : ℕ`. -/
theorem kestenMarkovCLM_spectral_gap {v : ℕ} (hv : 2 ≤ v) :
    ∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (W : {p : Fin v × Fin v // p ∈ admissibleModPairs v} →
        BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) (p : ℕ),
        ‖(kestenMarkovCLM v ^ p) W - kestenJointIntegral v W • kestenUnitFamily v‖ ≤
          C * θ ^ p * ‖W‖ := by
  let ν := Dynamics.restrictIcoMeasure gaussMeasure
  have : IsProbabilityMeasure ν := isProbabilityMeasure_restrictIco_gauss
  have hν_atom : ∀ y : Ico01, ν {y} = 0 := fun y ↦ by
    rw [Dynamics.restrictIcoMeasure_apply _ (measurableSet_singleton y), Set.image_singleton]
    exact gaussMeasure_singleton y.val
  let G := {p : Fin v × Fin v // p ∈ admissibleModPairs v}
  have hk_pos : (0 : ℝ) < admissibleModPairCard v := Nat.cast_pos.mpr (admissibleModPairCard_pos hv)
  set B_tot : ℝ := (24 / 5 : ℝ) * gaussMarkovLasotaYorkeConst * (admissibleModPairCard v : ℝ)
  set A : ℝ := 4 * B_tot + 2 * (admissibleModPairCard v : ℝ)
  have hA_ge2 : 2 * (admissibleModPairCard v : ℝ) ≤ A := by
    dsimp only [A]; linarith [show 0 ≤ B_tot by positivity [gaussMarkovLasotaYorkeConst_pos]]
  have hB_le : B_tot ≤ A / 4 := by dsimp only [A]; linarith
  have hk₀_pow : (19 / 24 : ℝ) ^ 6 ≤ 1 / 4 := by norm_num
  set K : ℕ := Nat.ceil (2 * A) + 1
  have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hKA : A ≤ (K : ℝ) / 2 := by
    have := Nat.le_ceil (2 * A); simp only [K, Nat.cast_add, Nat.cast_one]; linarith
  obtain ⟨t, ht0, htK, ht_mono, ht_meas⟩ := kesten_equipartition hν_atom hK1
  obtain ⟨N, hN1, ⟨qN, hNq⟩, c₀, hc₀_pos, hcovN⟩ :=
    kestenMarkovCLM_covering_lower_bound hv K hK1 (fun j ↦ t j.castSucc) (fun j ↦ t j.succ)
      ht_mono 6 (by omega)
  have hqN_pos : 1 ≤ qN := by
    by_contra h0; push Not at h0; rw [Nat.lt_one_iff.mp h0, mul_zero] at hNq; omega
  set T := kestenMarkovCLM v ^ N
  set C_A := kestenCone v A
  have hC := isConvexCone_kestenCone (v := v) A
  have hcons : ∀ W : G → BV01, kestenJointIntegral v (kestenMarkovCLM v W) =
      kestenJointIntegral v W := kestenJointIntegral_kestenMarkovCLM v
  have hpow_cons : ∀ (n : ℕ) (W : G → BV01),
      kestenJointIntegral v ((kestenMarkovCLM v ^ n) W) = kestenJointIntegral v W := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro W; rw [pow_succ', mul_apply_eq_comp, hcons, ih]
  have hT_cons : ∀ W : G → BV01, kestenJointIntegral v (T W) = kestenJointIntegral v W :=
    hpow_cons N
  have hT_var : ∀ W ∈ C_A, ∑ g : G, (T W g).variation ≤ (A / 2) * kestenJointIntegral v W := by
    intro W hW
    have h6N : 6 ≤ N := by rw [hNq]; exact Nat.le_mul_of_pos_right 6 hqN_pos
    have hρN : (19 / 24 : ℝ) ^ N ≤ 1 / 4 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) h6N).trans hk₀_pow
    have habs : ∀ g : G, ∫ x, |W g x| ∂ν = ∫ x, W g x ∂ν := fun g ↦
      integral_congr_ae (ae_of_all _ fun x ↦ abs_of_nonneg (hW.1 g x))
    have hLY := kesten_iterated_lasota_yorke hv N hN1 W
    have hsum_abs : ∑ g : G, ∫ x, |W g x| ∂ν = ∑ g : G, ∫ x, W g x ∂ν :=
      Finset.sum_congr rfl fun g _ ↦ habs g
    rw [hsum_abs] at hLY
    have hsum_int : ∑ g : G, ∫ x, W g x ∂ν =
        (admissibleModPairCard v : ℝ) * kestenJointIntegral v W := by
      rw [kestenJointIntegral_def, ← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul]
    rw [hsum_int] at hLY
    have h1 := (mul_le_mul_of_nonneg_right hρN
      (Finset.sum_nonneg fun _ _ ↦ BoundedVariationFun.variation_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hW.2 (by norm_num))
    have hIw_nn : 0 ≤ kestenJointIntegral v W := by
      rw [kestenJointIntegral_def]
      exact mul_nonneg (inv_nonneg.mpr hk_pos.le)
        (Finset.sum_nonneg fun g _ ↦ integral_nonneg (hW.1 g))
    have h2 := mul_le_mul_of_nonneg_right hB_le hIw_nn
    have hB_eq : (24 / 5 : ℝ) * gaussMarkovLasotaYorkeConst *
        ((admissibleModPairCard v : ℝ) * kestenJointIntegral v W) =
        B_tot * kestenJointIntegral v W := by dsimp only [B_tot]; ring
    change ∑ g : G, (T W g).variation ≤ (A / 2) * kestenJointIntegral v W
    linarith
  have hT_maps : ∀ W ∈ C_A, T W ∈ C_A := fun W hW ↦
    ⟨pow_kestenMarkovCLM_nonneg (v := v) hW.1 N, by
      rw [hT_cons]; nlinarith [hT_var W hW,
        show 0 ≤ kestenJointIntegral v W by
          rw [kestenJointIntegral_def]
          exact mul_nonneg (inv_nonneg.mpr hk_pos.le)
            (Finset.sum_nonneg fun g _ ↦ integral_nonneg (hW.1 g))]⟩
  have hT_lo : ∀ W ∈ C_A, W ≠ 0 → ∀ g x, c₀ * kestenJointIntegral v W ≤ (T W) g x := by
    intro W hW hW0 g x
    set IW := kestenJointIntegral v W
    have hIW : 0 < IW := kestenCone_integral_pos hv hW hW0
    have hW'_C : IW⁻¹ • W ∈ C_A := hC.smul_mem (inv_nonneg.mpr hIW.le) hW
    have hW'_int : kestenJointIntegral v (IW⁻¹ • W) = 1 := by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hIW.ne']
    have hsum_ge1 : (admissibleModPairCard v : ℝ) ≤ ∑ h : G, ∫ y, (IW⁻¹ • W) h y ∂ν := by
      have hW'_int' := congrArg ((admissibleModPairCard v : ℝ) * ·) hW'_int
      rw [kestenJointIntegral_def, ← mul_assoc, mul_inv_cancel₀ hk_pos.ne',
        one_mul, mul_one] at hW'_int'
      exact hW'_int'.symm.le
    have hfiber : ∃ h₀ : G, 1 ≤ ∫ y, (IW⁻¹ • W) h₀ y ∂ν := by
      by_contra hno; push Not at hno
      have hlt : ∑ h : G, ∫ y, (IW⁻¹ • W) h y ∂ν < ∑ _h : G, (1 : ℝ) :=
        Finset.sum_lt_sum (fun h _ ↦ (hno h).le) ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩,
          Finset.mem_univ _, hno _⟩
      have hcard : (Fintype.card G : ℝ) = (admissibleModPairCard v : ℝ) := by
        exact_mod_cast fintypeCard_admissibleModPairs v
      have hsum_eq : ∑ _h : G, (1 : ℝ) = (admissibleModPairCard v : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
      linarith
    obtain ⟨h₀, hh₀⟩ := hfiber
    set w₀ : BV01 := (∫ y, (IW⁻¹ • W) h₀ y ∂ν)⁻¹ • (IW⁻¹ • W) h₀
    have hw₀_int_pos : 0 < ∫ y, (IW⁻¹ • W) h₀ y ∂ν := by linarith
    have hw₀_int : ∫ y, w₀ y ∂ν = 1 := by
      dsimp only [w₀]
      rw [← bvIntegralCLM_apply, map_smul, smul_eq_mul, bvIntegralCLM_apply,
        inv_mul_cancel₀ hw₀_int_pos.ne']
    have hw₀_var : w₀.variation ≤ A := by
      have hW'_var : ((IW⁻¹ • W) h₀).variation ≤ A := by
        have h1 : ((IW⁻¹ • W) h₀).variation ≤ ∑ h : G, ((IW⁻¹ • W) h).variation :=
          Finset.single_le_sum (fun _ _ ↦ BoundedVariationFun.variation_nonneg _)
            (Finset.mem_univ h₀)
        have h2 := hW'_C.2
        rw [hW'_int, mul_one] at h2
        exact h1.trans h2
      dsimp only [w₀]
      rw [BoundedVariationFun.variation_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw₀_int_pos.le)]
      calc (∫ y, (IW⁻¹ • W) h₀ y ∂ν)⁻¹ * ((IW⁻¹ • W) h₀).variation
          ≤ 1 * A := mul_le_mul ((inv_le_one_iff₀).mpr (Or.inr hh₀)) hW'_var
            (BoundedVariationFun.variation_nonneg _) zero_le_one
        _ = A := one_mul A
    obtain ⟨j, hj⟩ := kesten_exists_interval_ge_quarter hK1 hKA t ht0 htK ht_mono ht_meas
      hw₀_var hw₀_int
    have hge_W' : ∀ y : Ico01, y.val ∈ Set.Ioo (t j.castSucc) (t j.succ) →
        (1 : ℝ) / 4 ≤ (IW⁻¹ • W) h₀ y := fun y hy ↦ by
      have h1 := hj y hy
      dsimp only [w₀] at h1
      rw [BoundedVariationFun.smul_apply, smul_eq_mul] at h1
      calc (1 : ℝ) / 4 ≤ (∫ z, (IW⁻¹ • W) h₀ z ∂ν)⁻¹ * (IW⁻¹ • W) h₀ y := h1
        _ ≤ 1 * (IW⁻¹ • W) h₀ y :=
            mul_le_mul_of_nonneg_right ((inv_le_one_iff₀).mpr (Or.inr hh₀)) (hW'_C.1 h₀ y)
        _ = (IW⁻¹ • W) h₀ y := one_mul _
    have hcov_W' := hcovN j h₀ (IW⁻¹ • W) hW'_C.1 hge_W' g x
    rw [map_smul (f := T), Pi.smul_apply, BoundedVariationFun.smul_apply, smul_eq_mul] at hcov_W'
    have := mul_le_mul_of_nonneg_left hcov_W' hIW.le
    rwa [← mul_assoc, mul_inv_cancel₀ hIW.ne', one_mul, mul_comm] at this
  set M : ℝ := A / 2 + (admissibleModPairCard v : ℝ)
  have hMpos : 0 < M := by
    have hA0 : 0 ≤ A := hk_pos.le.trans (by linarith)
    positivity
  have hT_hi : ∀ W ∈ C_A, ∀ g x, (T W) g x ≤ M * kestenJointIntegral v W := by
    intro W hW g x
    have habs : ∫ y, |(T W g) y| ∂ν = ∫ y, (T W g) y ∂ν :=
      integral_congr_ae (ae_of_all _ fun y ↦ abs_of_nonneg (pow_kestenMarkovCLM_nonneg hW.1 N g y))
    have hsup := supNorm_le_variation_add_integral_abs (ν := ν) (T W g)
    rw [habs] at hsup
    have hpt : (T W g) x ≤ (T W g).supNorm :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (T W g).norm_apply_le_supNorm x)
    have hvar_g : (T W g).variation ≤ (A / 2) * kestenJointIntegral v W :=
      (Finset.single_le_sum (fun _ _ ↦ BoundedVariationFun.variation_nonneg _)
        (Finset.mem_univ g)).trans (hT_var W hW)
    have hint_g : ∫ y, (T W g) y ∂ν ≤ (admissibleModPairCard v : ℝ) * kestenJointIntegral v W := by
      have h1 : ∫ y, (T W g) y ∂ν ≤ ∑ h : G, ∫ y, (T W h) y ∂ν :=
        Finset.single_le_sum (f := fun h : G ↦ ∫ y, (T W h) y ∂ν)
          (fun h _ ↦ integral_nonneg (pow_kestenMarkovCLM_nonneg hW.1 N h)) (Finset.mem_univ g)
      have h2 : ∑ h : G, ∫ y, (T W h) y ∂ν =
          (admissibleModPairCard v : ℝ) * kestenJointIntegral v W := by
        rw [← hT_cons W, kestenJointIntegral_def, ← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul]
      exact h1.trans_eq h2
    dsimp only [M]; linarith
  set ε₀ : ℝ := min (1 / 3) (c₀ / M)
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (div_pos hc₀_pos hMpos)
  have hε₀_13 : ε₀ ≤ 1 / 3 := min_le_left _ _
  have hT_sub : ∀ U ∈ C_A, U ≠ 0 → ∀ V ∈ C_A, V ≠ 0 →
      T V - (ε₀ * (kestenJointIntegral v V / kestenJointIntegral v U)) • T U ∈ C_A := by
    intro U hU hU0 V hV hV0
    set IU := kestenJointIntegral v U; set IV := kestenJointIntegral v V
    have hIU : 0 < IU := kestenCone_integral_pos hv hU hU0
    have hIV : 0 < IV := kestenCone_integral_pos hv hV hV0
    set α₀ := ε₀ * (IV / IU)
    have hα₀_pos : 0 < α₀ := mul_pos hε₀_pos (div_pos hIV hIU)
    refine ⟨fun g x ↦ ?_, ?_⟩
    · simp only [Pi.sub_apply, Pi.smul_apply, BoundedVariationFun.sub_apply,
        BoundedVariationFun.smul_apply, smul_eq_mul, sub_nonneg]
      have h1 := mul_le_mul_of_nonneg_left (hT_hi U hU g x) hα₀_pos.le
      have h2 : α₀ * (M * IU) = (ε₀ * M) * IV := by dsimp only [α₀]; field_simp [hIU.ne']
      exact h1.trans (h2.trans_le
        ((mul_le_mul_of_nonneg_right ((le_div_iff₀ hMpos).mp (min_le_right _ _)) hIV.le).trans
          (hT_lo V hV hV0 g x)))
    · have hint : kestenJointIntegral v (T V - α₀ • T U) = (1 - ε₀) * IV := by
        rw [map_sub, map_smul, smul_eq_mul, hT_cons, hT_cons]
        change IV - α₀ * IU = (1 - ε₀) * IV; dsimp only [α₀]; field_simp [hIU.ne']
      rw [hint]
      have hvar_sub : ∑ g : G, ((T V - α₀ • T U) g).variation ≤
          (∑ g : G, (T V g).variation) + α₀ * ∑ g : G, (T U g).variation := by
        calc ∑ g : G, ((T V - α₀ • T U) g).variation
            ≤ ∑ g : G, ((T V g).variation + α₀ * (T U g).variation) := by
              refine Finset.sum_le_sum fun g _ ↦ ?_
              change (T V g - α₀ • T U g).variation ≤ _
              rw [sub_eq_add_neg]; refine (BoundedVariationFun.variation_add_le _ _).trans ?_
              rw [BoundedVariationFun.variation_neg, BoundedVariationFun.variation_smul,
                Real.norm_of_nonneg hα₀_pos.le]
          _ = (∑ g : G, (T V g).variation) + α₀ * ∑ g : G, (T U g).variation := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h2 := mul_le_mul_of_nonneg_left (hT_var U hU) hα₀_pos.le
      have h3 : α₀ * ((A / 2) * IU) = (A / 2) * ε₀ * IV := by dsimp only [α₀]; field_simp [hIU.ne']
      have h4 := mul_le_mul_of_nonneg_right
        (show (A / 2) * (1 + ε₀) ≤ A * (1 - ε₀) by nlinarith) hIV.le
      have hV_var := hT_var V hV
      linarith
  set Δ : ℝ := 2 * Real.log (1 / ε₀)
  have hΔ_nn : 0 ≤ Δ := by
    have := Real.log_pos ((one_lt_div hε₀_pos).mpr (show ε₀ < 1 by linarith))
    dsimp only [Δ]; linarith
  have hexpΔ : Real.exp Δ = (1 / ε₀) ^ 2 := by
    dsimp only [Δ]
    rw [show 2 * Real.log (1 / ε₀) = Real.log ((1 / ε₀) ^ 2) by rw [Real.log_pow]; ring,
      Real.exp_log (by positivity)]
  have hdiam : ∀ U ∈ C_A, U ≠ 0 → ∀ V ∈ C_A, V ≠ 0 →
      ∃ p q : ℝ, 0 < p ∧ p ≤ q ∧ q / p ≤ Real.exp Δ ∧
        T V - p • T U ∈ C_A ∧ q • T U - T V ∈ C_A := by
    intro U hU hU0 V hV hV0
    set IU := kestenJointIntegral v U; set IV := kestenJointIntegral v V
    have hIU : 0 < IU := kestenCone_integral_pos hv hU hU0
    have hIV : 0 < IV := kestenCone_integral_pos hv hV hV0
    refine ⟨ε₀ * (IV / IU), ε₀⁻¹ * (IV / IU), mul_pos hε₀_pos (div_pos hIV hIU),
      mul_le_mul_of_nonneg_right (by rw [← one_div, le_div_iff₀ hε₀_pos]; nlinarith)
        (div_nonneg hIV.le hIU.le),
      by rw [hexpΔ]; field_simp [hε₀_pos.ne', hIU.ne', hIV.ne']; exact le_rfl,
      hT_sub U hU hU0 V hV hV0, ?_⟩
    have hsmul := hC.smul_mem (mul_nonneg (inv_nonneg.mpr hε₀_pos.le) (div_nonneg hIV.le hIU.le))
      (hT_sub V hV hV0 U hU hU0)
    have heq : (ε₀⁻¹ * (IV / IU)) • (T U - (ε₀ * (IU / IV)) • T V) =
        (ε₀⁻¹ * (IV / IU)) • T U - T V := by
      rw [smul_sub, smul_smul, show ε₀⁻¹ * (IV / IU) * (ε₀ * (IU / IV)) = 1 by
        field_simp [hε₀_pos.ne', hIU.ne', hIV.ne'], one_smul]
    rwa [heq] at hsmul
  obtain ⟨_, hmean_zero⟩ := kesten_cone_contraction_from_diam hv (by linarith) hΔ_nn hT_maps hdiam
  have hΛ := tanh_div_four_mem_Ico hΔ_nn
  exact kesten_spectral_gap_from_power_decay hv hN1 hΛ.1 hΛ.2 hmean_zero


end SkewSpectralGap

end GenContFract
