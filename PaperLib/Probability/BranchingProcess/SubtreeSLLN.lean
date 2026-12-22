module

public import PaperLib.Probability.BranchingProcess.KestenStigum

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Integration

/-!
# Galton–Watson Growth Asymptotics and Subtree-Observable Strong Laws

This module builds on `PaperLib.Probability.BranchingProcess.KestenStigum` to establish
generation/geodesic-ball growth asymptotics, deterministic weighted-Cesàro ratio transfer, and
subtree-observable strong laws of large numbers for supercritical Galton–Watson processes under
standard Lean axioms:

1. **Growth asymptotics and weighted-Cesàro transfer**:
   - `ProbabilityTheory.ae_tendsto_ulamHarrisGenSize_div_pow_of_llogl`:
     $Z_n / m^n \to W_\infty$ almost surely under $m(\mu) > 1$ and $L \log L$.
   - `ProbabilityTheory.ae_tendsto_ulamHarrisBallSize_div_pow_of_llogl`:
     $|B_R| / m^R \to W_\infty \cdot \frac{m}{m - 1}$ a.s. under $m(\mu) > 1$ and $L \log L$.
   - `ProbabilityTheory.tendsto_sum_div_sum_of_tendsto_div_pow`: deterministic weighted-Cesàro
     ratio lemma passing $A_n / Z_n \to L$ to $(\sum_{n \le R} A_n) / (\sum_{n \le R} Z_n) \to L$
     when $Z_n / m^n \to W > 0$ with $m > 1$.
2. **Subtree-observable strong laws of large numbers**:
   - `ProbabilityTheory.ae_tendsto_genShiftSum_div_genSize_of_llogl` and
     `ProbabilityTheory.ae_tendsto_ballShiftSum_div_ballSize_of_llogl`: for any measurable
     integrable observable $g : (\mathrm{List}\;\mathbb{N} \to \mathbb{N}) \to \mathbb{R}$,
     both generation-sphere and geodesic-ball averages of $g(\theta_v \omega)$ converge almost
     surely on $\{W_\infty > 0\}$ to $\int g\,\mathrm{d}\mathrm{GW}(\mu)$.
3. **Nontrivial witness**: `ProbabilityTheory.exists_nontrivial_subtreeSLLN_witness`.

## Main declarations

- `ProbabilityTheory.ae_tendsto_ulamHarrisGenSize_div_pow_of_llogl`
- `ProbabilityTheory.ae_tendsto_ulamHarrisBallSize_div_pow_of_llogl`
- `ProbabilityTheory.tendsto_sum_div_sum_of_tendsto_div_pow`
- `ProbabilityTheory.ae_tendsto_genShiftSum_div_genSize_of_llogl`
- `ProbabilityTheory.ae_tendsto_ballShiftSum_div_ballSize_of_llogl`
- `ProbabilityTheory.exists_nontrivial_subtreeSLLN_witness`

## References

* Rajat Subhra Hazra, Frank den Hollander, Nelly Litvak, Azadeh Parvaneh, *The friendship
  paradox for trees*, arXiv:2505.21774 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Generation/ball growth asymptotics and weighted-Cesàro transfer -/

section GrowthAndCesaro

private lemma tendsto_sum_div_pow_of_tendsto_div_pow {f : ℕ → ℝ} {m c : ℝ} (hm : 1 < m)
    (hf : Tendsto (fun n ↦ f n / m ^ n) atTop (𝓝 c)) :
    Tendsto (fun R ↦ (∑ n ∈ Finset.range (R + 1), f n) / m ^ R) atTop
      (𝓝 (c * (m / (m - 1)))) := by
  have hm_pos : 0 < m := by linarith
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf 1 zero_lt_one
  let B : ℝ := (|c| + 1) + ∑ k ∈ Finset.range N, |f k / m ^ k|
  have hB_nn : 0 ≤ B := by positivity
  have hB : ∀ n : ℕ, |f n / m ^ n| ≤ B := fun n ↦ by
    by_cases hn : N ≤ n
    · have h1 := hN n hn
      rw [Real.dist_eq] at h1
      have h2 : |f n / m ^ n| ≤ |c| + 1 := by linarith [abs_sub_abs_le_abs_sub (f n / m ^ n) c]
      exact h2.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    · have hlt : n < N := not_le.mp hn
      exact (Finset.single_le_sum (f := fun k ↦ |f k / m ^ k|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr hlt)).trans (le_add_of_nonneg_left (by positivity))
  let term : ℕ → ℕ → ℝ := fun R j ↦ if j ≤ R then m⁻¹ ^ j * (f (R - j) / m ^ (R - j)) else 0
  have heq : (fun R ↦ (∑ n ∈ Finset.range (R + 1), f n) / m ^ R) =
      fun R ↦ ∑' j : ℕ, term R j := funext fun R ↦ by
    rw [tsum_eq_sum (s := Finset.range (R + 1)) fun j hj ↦ by
      simp only [Finset.mem_range] at hj
      have hnot : ¬ j ≤ R := by omega
      simp [term, hnot]]
    rw [Finset.sum_div]
    refine Finset.sum_bij (fun n _ ↦ R - n)
      (fun n hn ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hn; omega))
      (fun n₁ hn₁ n₂ hn₂ heq' ↦ by
        have := Finset.mem_range.mp hn₁
        have := Finset.mem_range.mp hn₂
        omega)
      (fun j hj ↦ ⟨R - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), by
        have := Finset.mem_range.mp hj; omega⟩)
      fun n hn ↦ ?_
    have hn_le : n ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hle' : R - n ≤ R := Nat.sub_le R n
    simp only [term, hle', ↓reduceIte]
    rw [Nat.sub_sub_self hn_le, inv_pow,
      show m ^ R = m ^ (R - n) * m ^ n from by rw [← pow_add, Nat.sub_add_cancel hn_le]]
    field_simp [hm_pos.ne']
  have hinv_lt : m⁻¹ < 1 := inv_lt_one_of_one_lt₀ hm
  have hbound : Summable (fun j : ℕ ↦ m⁻¹ ^ j * B) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hm_pos.le) hinv_lt).mul_right B
  have htend_j : ∀ j : ℕ, Tendsto (fun R ↦ term R j) atTop (𝓝 (m⁻¹ ^ j * c)) := fun j ↦ by
    have hsub_atTop : Tendsto (fun R : ℕ ↦ R - j) atTop atTop :=
      tendsto_atTop_atTop.mpr fun K ↦ ⟨K + j, fun R hR ↦ by omega⟩
    refine ((hf.comp hsub_atTop).const_mul (m⁻¹ ^ j)).congr'
      (eventually_atTop.mpr ⟨j, fun R hR ↦ ?_⟩)
    simp [term, hR]
  have hdom : ∀ R j : ℕ, ‖term R j‖ ≤ m⁻¹ ^ j * B := fun R j ↦ by
    rw [Real.norm_eq_abs]; dsimp [term]; split_ifs
    · rw [abs_mul, abs_pow, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
      exact mul_le_mul_of_nonneg_left (hB (R - j)) (pow_nonneg (inv_nonneg.mpr hm_pos.le) j)
    · rw [abs_zero]; positivity
  have hlim := tendsto_tsum_of_dominated_convergence hbound htend_j (Eventually.of_forall hdom)
  have hgeom_val : ∑' j : ℕ, m⁻¹ ^ j * c = c * (m / (m - 1)) := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one (inv_nonneg.mpr hm_pos.le) hinv_lt,
      show (1 - m⁻¹)⁻¹ = m / (m - 1) from by field_simp [hm_pos.ne', hm1_pos.ne']]
    ring
  rw [heq, ← hgeom_val]
  exact hlim

/-- Almost-sure generation-size growth `(Z_n / m^n) → W_∞` under the $L \log L$ condition. -/
theorem ae_tendsto_ulamHarrisGenSize_div_pow_of_llogl (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : 1 < offspringMean μ) (hlog : Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) μ) :
    ∀ᵐ ω ∂gwTreeMeasure μ,
      Tendsto (fun n ↦ (ulamHarrisGenSize ω n : ℝ) / (offspringMean μ) ^ n) atTop
        (𝓝 (gwMartingaleLimit μ ω)) := by
  have hfin : HasFiniteOffspringMean μ := hasFiniteOffspringMean_of_integrable_mul_log μ hlog
  simpa [gwMartingale_def] using
    ae_tendsto_gwMartingaleLimit_of_hasFiniteOffspringMean μ (by linarith)

/-- Almost-sure geodesic-ball growth `|B_R| / m^R → W_∞ * (m / (m - 1))` under the $L \log L$
condition. -/
theorem ae_tendsto_ulamHarrisBallSize_div_pow_of_llogl (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : 1 < offspringMean μ) (hlog : Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) μ) :
    ∀ᵐ ω ∂gwTreeMeasure μ,
      Tendsto (fun R ↦ (ulamHarrisBallSize ω R : ℝ) / (offspringMean μ) ^ R) atTop
        (𝓝 (gwMartingaleLimit μ ω * (offspringMean μ / (offspringMean μ - 1)))) := by
  filter_upwards [ae_tendsto_ulamHarrisGenSize_div_pow_of_llogl μ hm hlog] with ω hω
  simpa only [ulamHarrisBallSize_eq_sum, Nat.cast_sum] using
    tendsto_sum_div_pow_of_tendsto_div_pow hm hω

/-- Deterministic weighted-Cesàro ratio lemma: if `1 < m`, `0 < W`, `Z n / m^n → W`, and
`A n / Z n → L`, then `(∑ n ≤ R, A n) / (∑ n ≤ R, Z n) → L`. -/
theorem tendsto_sum_div_sum_of_tendsto_div_pow {A Z : ℕ → ℝ} {m W L : ℝ} (hm : 1 < m)
    (hW : 0 < W) (hZ : Tendsto (fun n ↦ Z n / m ^ n) atTop (𝓝 W))
    (hA : Tendsto (fun n ↦ A n / Z n) atTop (𝓝 L)) :
    Tendsto (fun R ↦ (∑ n ∈ Finset.range (R + 1), A n) / ∑ n ∈ Finset.range (R + 1), Z n)
      atTop (𝓝 L) := by
  have hm_pos : 0 < m := by linarith
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm
  have hZ_pos_ev : ∀ᶠ n in atTop, Z n ≠ 0 := by
    filter_upwards [hZ (Ioi_mem_nhds (half_lt_self hW))] with n hn
    have hpos : 0 < Z n / m ^ n := (half_pos hW).trans hn
    intro hz
    rw [hz, zero_div] at hpos
    exact lt_irrefl 0 hpos
  have hA_div_pow : Tendsto (fun n ↦ A n / m ^ n) atTop (𝓝 (L * W)) := by
    refine (hA.mul hZ).congr' ?_
    filter_upwards [hZ_pos_ev] with n hn
    have hpow_ne : m ^ n ≠ 0 := pow_ne_zero n hm_pos.ne'
    field_simp [hn, hpow_ne]
  have hnum := tendsto_sum_div_pow_of_tendsto_div_pow hm hA_div_pow
  have hden := tendsto_sum_div_pow_of_tendsto_div_pow hm hZ
  have hden_ne : W * (m / (m - 1)) ≠ 0 := mul_ne_zero hW.ne' (div_pos hm_pos hm1_pos).ne'
  have hquot := hnum.div hden hden_ne
  have hlim_eq : (L * W * (m / (m - 1))) / (W * (m / (m - 1))) = L := by
    field_simp [hW.ne', hm_pos.ne', hm1_pos.ne']
  rw [hlim_eq] at hquot
  refine hquot.congr fun R ↦ ?_
  exact div_div_div_cancel_right₀ (pow_ne_zero R hm_pos.ne') _ _

end GrowthAndCesaro

/-! ### 2. Subtree-observable strong laws of large numbers -/

section SubtreeSLLN

private lemma measurable_ulamHarrisGenFinset :
    ∀ n : ℕ, Measurable (fun ω : List ℕ → ℕ ↦ ulamHarrisGenFinset ω n)
  | 0 => by simp only [ulamHarrisGenFinset_zero]; exact measurable_const
  | n + 1 => by
      classical
      let step : Finset (List ℕ) → (List ℕ → ℕ) → Finset (List ℕ) :=
        fun s ω ↦ s.biUnion fun u ↦ (Finset.range (ω u)).image (fun i ↦ u ++ [i])
      have hstep_meas (s : Finset (List ℕ)) : Measurable (step s) := by
        let g : (s → ℕ) → Finset (List ℕ) := fun f ↦
          s.attach.biUnion fun u ↦ (Finset.range (f u)).image (fun i ↦ u.val ++ [i])
        have hg : Measurable g := measurable_of_countable g
        have hcomp : step s = g ∘ (fun (ω : List ℕ → ℕ) (u : s) ↦ ω u.val) := by
          ext ω w
          simp only [step, g, Function.comp_apply, Finset.mem_biUnion, Finset.mem_attach,
            true_and, Subtype.exists, exists_prop]
        rw [hcomp]
        exact hg.comp (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.val)
      intro B _
      have heq : (fun ω : List ℕ → ℕ ↦ ulamHarrisGenFinset ω (n + 1)) ⁻¹' B =
          ⋃ s : Finset (List ℕ),
            ({ω : List ℕ → ℕ | ulamHarrisGenFinset ω n = s} ∩ (step s) ⁻¹' B) := by
        ext ω
        simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
        constructor
        · intro h
          refine ⟨ulamHarrisGenFinset ω n, rfl, ?_⟩
          simpa [step, ulamHarrisGenFinset_succ] using h
        · rintro ⟨s, rfl, hs⟩
          simpa [step, ulamHarrisGenFinset_succ] using hs
      rw [heq]
      refine MeasurableSet.iUnion fun s ↦ MeasurableSet.inter ?_ ((hstep_meas s) .of_discrete)
      change MeasurableSet ((fun ω : List ℕ → ℕ ↦ ulamHarrisGenFinset ω n) ⁻¹' {s})
      exact (measurable_ulamHarrisGenFinset n) .of_discrete

private lemma iIndepFun_coordGenLT_and_shifts (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    iIndepFun (fun (k : Option {v : List ℕ // v.length = n}) (ω : List ℕ → ℕ) ↦
      match k with
      | none => coordGenLT n ω
      | some v => ulamHarrisShift v.val ω) (gwTreeMeasure μ) := by
  let α : Option {v : List ℕ // v.length = n} → Type := fun
    | none => {u : List ℕ // u.length < n}
    | some _ => List ℕ
  let φ : ∀ k, α k → List ℕ := fun
    | none, u => u.val
    | some v, w => v.val ++ w
  have hφ_inj : ∀ k, Function.Injective (φ k) := by
    intro k
    cases k with
    | none => exact Subtype.val_injective
    | some v => exact fun _ _ h ↦ List.append_cancel_left h
  have hφ_disj : Pairwise fun k₁ k₂ ↦ Disjoint (Set.range (φ k₁)) (Set.range (φ k₂)) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    rintro w ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
    cases k₁ with
    | none =>
      cases k₂ with
      | none => exact hne rfl
      | some v₂ =>
        have hlen1 : a₁.val.length < n := a₁.property
        have hlen2 : (v₂.val ++ a₂).length = n + a₂.length := by
          rw [List.length_append, v₂.property]
        have heq : a₁.val = v₂.val ++ a₂ := ha₁.trans ha₂.symm
        have := congrArg List.length heq
        omega
    | some v₁ =>
      cases k₂ with
      | none =>
        have hlen2 : a₂.val.length < n := a₂.property
        have hlen1 : (v₁.val ++ a₁).length = n + a₁.length := by
          rw [List.length_append, v₁.property]
        have heq : v₁.val ++ a₁ = a₂.val := ha₁.trans ha₂.symm
        have := congrArg List.length heq
        omega
      | some v₂ =>
        have heq : v₁.val ++ a₁ = v₂.val ++ a₂ := ha₁.trans ha₂.symm
        have htake := congrArg (List.take n) heq
        have h1 : (v₁.val ++ a₁).take n = v₁.val := by
          rw [List.take_append_of_le_length v₁.property.ge,
            List.take_of_length_le v₁.property.le]
        have h2 : (v₂.val ++ a₂).take n = v₂.val := by
          rw [List.take_append_of_le_length v₂.property.ge,
            List.take_of_length_le v₂.property.le]
        rw [h1, h2] at htake
        exact hne (congrArg some (Subtype.ext htake))
  have h := iIndepFun_infinitePi_comp_of_pairwiseDisjoint (fun _ : List ℕ ↦ μ) φ hφ_inj hφ_disj
  let enc : ∀ k, (α k → ℕ) → (List ℕ → ℕ) := fun k ↦
    match k with
    | none => fun y u ↦ if hu : u.length < n then y ⟨u, hu⟩ else 0
    | some _ => id
  have henc_meas : ∀ k, Measurable (enc k) := fun k ↦ by
    cases k with
    | none =>
      refine measurable_pi_iff.mpr fun u ↦ ?_
      dsimp [enc]
      split_ifs with hu
      · exact measurable_pi_apply (⟨u, hu⟩ : {w : List ℕ // w.length < n})
      · exact measurable_const
    | some _ => exact measurable_id
  refine (h.comp enc henc_meas).congr fun k ↦ ?_
  cases k with
  | none => exact ae_of_all _ fun ω ↦ by ext u; simp [enc, φ, coordGenLT_def]
  | some v => exact ae_of_all _ fun ω ↦ by ext w; simp [enc, φ, ulamHarrisShift_apply]

private lemma tsum_pow_mul_indicator_gt_le {m : ℝ} (hm : 1 < m) (y : ℝ) :
    ∑' n : ℕ, ENNReal.ofReal (if m ^ n < y then m ^ n else 0) ≤
      ENNReal.ofReal ((m / (m - 1)) * max y 0) := by
  have hm_pos : 0 < m := by linarith
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm
  have hlogm_pos : 0 < Real.log m := Real.log_pos hm
  by_cases hy : y ≤ 1
  · have hzero : ∀ n : ℕ, (if m ^ n < y then m ^ n else 0) = 0 := fun n ↦ by
      rw [ite_eq_right_iff]; intro hlt
      have h1le : (1 : ℝ) ≤ m ^ n := one_le_pow₀ hm.le
      linarith
    simp [hzero]
  · have hy1 : 1 < y := lt_of_not_ge hy
    have hy0 : 0 < y := zero_lt_one.trans hy1
    let K : ℕ := Nat.floor (Real.log y / Real.log m) + 1
    have hlt_K : ∀ n : ℕ, K ≤ n → ¬ m ^ n < y := fun n hn hlt ↦ by
      have hn_lt : (n : ℝ) < Real.log y / Real.log m := by
        have hlog_lt := Real.log_lt_log (pow_pos hm_pos n) hlt
        rw [Real.log_pow] at hlog_lt
        exact (lt_div_iff₀ hlogm_pos).mpr hlog_lt
      have hn_lt_K : n < K := Nat.lt_succ_of_le (Nat.le_floor hn_lt.le)
      omega
    have hfin : ∑' n : ℕ, ENNReal.ofReal (if m ^ n < y then m ^ n else 0) =
        ∑ n ∈ Finset.range K, ENNReal.ofReal (if m ^ n < y then m ^ n else 0) :=
      tsum_eq_sum fun n hn ↦ by
        simp only [Finset.mem_range, not_lt] at hn
        simp [hlt_K n hn]
    rw [hfin, ← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by split_ifs <;> positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    let S := (Finset.range K).filter (fun n ↦ m ^ n < y)
    by_cases hS : S.Nonempty
    · let nmax := S.max' hS
      have hnmax_mem : nmax ∈ S := Finset.max'_mem S hS
      have hnmax_lt : m ^ nmax < y := (Finset.mem_filter.mp hnmax_mem).2
      have hS_sub : S ⊆ Finset.range (nmax + 1) := fun n hn ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S n hn))
      have hsum_S : ∑ n ∈ Finset.range K, (if m ^ n < y then m ^ n else 0) =
          ∑ n ∈ S, m ^ n :=
        (Finset.sum_filter (p := fun n ↦ m ^ n < y) (f := fun n ↦ m ^ n)).symm
      calc ∑ n ∈ Finset.range K, (if m ^ n < y then m ^ n else 0)
          = ∑ n ∈ S, m ^ n := hsum_S
        _ ≤ ∑ n ∈ Finset.range (nmax + 1), m ^ n :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ pow_nonneg hm_pos.le _
        _ = (m ^ (nmax + 1) - 1) / (m - 1) := by
            rw [geom_sum_eq hm.ne', ← neg_div_neg_eq, neg_sub, neg_sub]
        _ ≤ m * m ^ nmax / (m - 1) := by
            rw [pow_succ']
            exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hm1_pos.le
        _ ≤ m * y / (m - 1) := by gcongr
        _ = (m / (m - 1)) * max y 0 := by rw [max_eq_left hy0.le]; ring
    · have hz : ∀ n ∈ Finset.range K, (if m ^ n < y then m ^ n else 0) = 0 := fun n hn ↦ by
        have hnot : ¬ m ^ n < y := fun hlt ↦ hS ⟨n, Finset.mem_filter.mpr ⟨hn, hlt⟩⟩
        simp [hnot]
      rw [Finset.sum_eq_zero hz]; positivity

private lemma tsum_inv_pow_mul_sq_indicator_le {m : ℝ} (hm : 1 < m) (y : ℝ) (hy0 : 0 ≤ y) :
    ∑' n : ℕ, ENNReal.ofReal (if y ≤ m ^ n then m⁻¹ ^ n * y ^ 2 else 0) ≤
      ENNReal.ofReal ((m ^ 2 / (m - 1)) * y) := by
  have hm_pos : 0 < m := by linarith
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm
  have hinv_lt : m⁻¹ < 1 := inv_lt_one_of_one_lt₀ hm
  have hgeom_val : ∑' j : ℕ, m⁻¹ ^ j = m / (m - 1) := by
    rw [tsum_geometric_of_lt_one (inv_nonneg.mpr hm_pos.le) hinv_lt,
      show (1 - m⁻¹)⁻¹ = m / (m - 1) by field_simp [hm_pos.ne', hm1_pos.ne']]
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · simp [zero_pow]
  · by_cases hy1 : y ≤ 1
    · have hle_all : ∀ n : ℕ, y ≤ m ^ n := fun n ↦ hy1.trans (one_le_pow₀ hm.le)
      have hterm_eq : (fun n : ℕ ↦ ENNReal.ofReal (if y ≤ m ^ n then m⁻¹ ^ n * y ^ 2 else 0)) =
          fun n ↦ ENNReal.ofReal (m⁻¹ ^ n * y ^ 2) := funext fun n ↦ by simp [hle_all n]
      have hsumm : Summable (fun n : ℕ ↦ m⁻¹ ^ n * y ^ 2) :=
        (summable_geometric_of_lt_one (inv_nonneg.mpr hm_pos.le) hinv_lt).mul_right (y ^ 2)
      rw [hterm_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsumm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [tsum_mul_right, hgeom_val]
      calc (m / (m - 1)) * y ^ 2 ≤ (m / (m - 1)) * y := by
            gcongr; nlinarith
        _ ≤ (m ^ 2 / (m - 1)) * y := by
            gcongr; nlinarith
    · have hy_gt1 : 1 < y := lt_of_not_ge hy1
      obtain ⟨k₀, hk₀_le⟩ : ∃ k : ℕ, y ≤ m ^ k :=
        pow_unbounded_of_one_lt y hm |> fun ⟨k, hk⟩ ↦ ⟨k, hk.le⟩
      have hex_min : ∃ k : ℕ, y ≤ m ^ k := ⟨k₀, hk₀_le⟩
      classical
      let k₁ := Nat.find hex_min
      have hk₁_le : y ≤ m ^ k₁ := Nat.find_spec hex_min
      have hk₁_pos : 1 ≤ k₁ := by
        by_contra h0
        have hk0 : k₁ = 0 := by omega
        rw [hk0, pow_zero] at hk₁_le
        linarith
      have hinv_k1 : m⁻¹ ^ k₁ * y ≤ m := by
        calc m⁻¹ ^ k₁ * y ≤ m⁻¹ ^ k₁ * m ^ k₁ := by gcongr
          _ = (m⁻¹ * m) ^ k₁ := (mul_pow _ _ _).symm
          _ = 1 := by rw [inv_mul_cancel₀ hm_pos.ne', one_pow]
          _ ≤ m := hm.le
      have hk1_y2 : m⁻¹ ^ k₁ * y ^ 2 ≤ m * y := by
        calc m⁻¹ ^ k₁ * y ^ 2 = (m⁻¹ ^ k₁ * y) * y := by ring
          _ ≤ m * y := by gcongr
      have hsumm : Summable (fun n : ℕ ↦ if y ≤ m ^ n then m⁻¹ ^ n * y ^ 2 else 0) :=
        ((summable_geometric_of_lt_one (inv_nonneg.mpr hm_pos.le) hinv_lt).mul_right
          (y ^ 2)).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun _ ↦ by split_ifs; exacts [le_rfl, by positivity])
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by split_ifs <;> positivity) hsumm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hshift_eq : (fun n : ℕ ↦ if y ≤ m ^ n then m⁻¹ ^ n * y ^ 2 else 0) ≤
          fun n : ℕ ↦ if k₁ ≤ n then m⁻¹ ^ n * y ^ 2 else 0 := fun n ↦ by
        dsimp only
        by_cases h1 : y ≤ m ^ n <;> by_cases h2 : k₁ ≤ n
        · simp [h1, h2]
        · exact absurd (Nat.find_min' hex_min h1) h2
        · simp only [h1, h2, ↓reduceIte]; positivity
        · simp [h1, h2]
      have hsumm2 : Summable (fun n : ℕ ↦ if k₁ ≤ n then m⁻¹ ^ n * y ^ 2 else 0) :=
        ((summable_geometric_of_lt_one (inv_nonneg.mpr hm_pos.le) hinv_lt).mul_right
          (y ^ 2)).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun _ ↦ by split_ifs; exacts [le_rfl, by positivity])
      calc ∑' n : ℕ, (if y ≤ m ^ n then m⁻¹ ^ n * y ^ 2 else 0)
          ≤ ∑' n : ℕ, (if k₁ ≤ n then m⁻¹ ^ n * y ^ 2 else 0) :=
            hsumm.tsum_le_tsum hshift_eq hsumm2
        _ = ∑' j : ℕ, m⁻¹ ^ (j + k₁) * y ^ 2 := by
            rw [← hsumm2.sum_add_tsum_nat_add k₁,
              Finset.sum_eq_zero (fun i hi ↦ by
                have hlt := Finset.mem_range.mp hi
                simp [not_le.mpr hlt]),
              zero_add]
            refine tsum_congr fun j ↦ by simp [Nat.le_add_left k₁ j]
        _ = (∑' j : ℕ, m⁻¹ ^ j) * (m⁻¹ ^ k₁ * y ^ 2) := by
            rw [← tsum_mul_right]
            refine tsum_congr fun j ↦ ?_
            rw [pow_add]; ring
        _ ≤ (m / (m - 1)) * (m * y) := by
            rw [hgeom_val]; gcongr
        _ = (m ^ 2 / (m - 1)) * y := by ring

private lemma measure_badA_le (μ : Measure ℕ) [IsProbabilityMeasure μ] {g : (List ℕ → ℕ) → ℝ}
    (hg_meas : Measurable g) {M : ℝ} (_hM : 0 < M) (m : ℝ) (_hm_pos : 0 < m) (n : ℕ) :
    gwTreeMeasure μ {ω | (ulamHarrisGenSize ω n : ℝ) ≤ M * m ^ n ∧
        ∃ v ∈ ulamHarrisGenFinset ω n, m ^ n < |g (ulamHarrisShift v ω)|} ≤
      ENNReal.ofReal (M * m ^ n) * gwTreeMeasure μ {ω' | m ^ n < |g ω'|} := by
  set P := gwTreeMeasure μ
  let Fset : Finset (List ℕ) → Set (List ℕ → ℕ) := fun S ↦ {ω | ulamHarrisGenFinset ω n = S}
  have hmF : ∀ S, MeasurableSet (Fset S) := fun S ↦ by
    change MeasurableSet ((fun ω : List ℕ → ℕ ↦ ulamHarrisGenFinset ω n) ⁻¹' {S})
    exact (measurable_ulamHarrisGenFinset n) .of_discrete
  have hsum_F : ∑' S : Finset (List ℕ), P (Fset S) = 1 := by
    rw [← measure_iUnion]
    · have hU : ⋃ S : Finset (List ℕ), Fset S = Set.univ := by ext ω; simp [Fset]
      rw [hU, measure_univ]
    · intro S₁ S₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2; exact hne (h1.symm.trans h2)
    · exact hmF
  have hψ := iIndepFun_coordGenLT_and_shifts μ n
  let 𝒮A := {S : Finset (List ℕ) // (∀ v ∈ S, v.length = n) ∧ (S.card : ℝ) ≤ M * m ^ n}
  have hA_sub : {ω | (ulamHarrisGenSize ω n : ℝ) ≤ M * m ^ n ∧
      ∃ v ∈ ulamHarrisGenFinset ω n, m ^ n < |g (ulamHarrisShift v ω)|} ⊆
      ⋃ S : 𝒮A, ⋃ v : S.val,
        (Fset S.val ∩ {ω | m ^ n < |g (ulamHarrisShift v.val ω)|}) := by
    intro ω ⟨hZ, v, hv, hgt⟩
    have hlen : ∀ w ∈ ulamHarrisGenFinset ω n, w.length = n := fun w hw ↦
      (mem_ulamHarrisGenFinset.mp hw).1
    have hcard : ((ulamHarrisGenFinset ω n).card : ℝ) ≤ M * m ^ n := by
      simpa [ulamHarrisGenSize_apply] using hZ
    refine mem_iUnion.mpr ⟨⟨ulamHarrisGenFinset ω n, hlen, hcard⟩,
      mem_iUnion.mpr ⟨⟨v, hv⟩, rfl, hgt⟩⟩
  refine (measure_mono hA_sub).trans ((measure_iUnion_le _).trans ?_)
  have hterm_A : ∀ S : 𝒮A,
      P (⋃ v : S.val, Fset S.val ∩ {ω | m ^ n < |g (ulamHarrisShift v.val ω)|}) ≤
        P (Fset S.val) * (ENNReal.ofReal (M * m ^ n) * P {ω' | m ^ n < |g ω'|}) := by
    intro ⟨S, hlen, hcard⟩
    refine (measure_iUnion_le _).trans ?_
    have h_each : ∀ v : S,
        P (Fset S ∩ {ω | m ^ n < |g (ulamHarrisShift v.val ω)|}) =
          P (Fset S) * P {ω' | m ^ n < |g ω'|} := fun ⟨v, hv⟩ ↦ by
      have hind := hψ.indepFun (show (none : Option {w : List ℕ // w.length = n}) ≠
        some ⟨v, hlen v hv⟩ by simp)
      have hm1 : MeasurableSet {y : List ℕ → ℕ | ulamHarrisGenFinset y n = S} := by
        change MeasurableSet ((fun y : List ℕ → ℕ ↦ ulamHarrisGenFinset y n) ⁻¹' {S})
        exact (measurable_ulamHarrisGenFinset n) .of_discrete
      have hg_abs : Measurable (fun ω' : List ℕ → ℕ ↦ |g ω'|) :=
        continuous_abs.measurable.comp hg_meas
      have hm2 : MeasurableSet {ω' : List ℕ → ℕ | m ^ n < |g ω'|} :=
        measurableSet_lt measurable_const hg_abs
      have hpre1 : Fset S = coordGenLT n ⁻¹' {y : List ℕ → ℕ | ulamHarrisGenFinset y n = S} := by
        ext ω
        simp only [Fset, mem_preimage, mem_ofPred_eq]
        have hcongr : ulamHarrisGenFinset ω n = ulamHarrisGenFinset (coordGenLT n ω) n :=
          ulamHarrisGenFinset_congr_of_length_lt fun u hu ↦ by simp [coordGenLT_def, hu]
        rw [hcongr]
      have hpre2 : {ω | m ^ n < |g (ulamHarrisShift v ω)|} =
          ulamHarrisShift v ⁻¹' {ω' | m ^ n < |g ω'|} := rfl
      rw [hpre1, hpre2, indepFun_iff_measure_inter_preimage_eq_mul.mp hind _ _ hm1 hm2,
        ← hpre1, ← Measure.map_apply (measurable_ulamHarrisShift v) hm2,
        gwTreeMeasure_map_ulamHarrisShift μ v]
    simp_rw [h_each, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul]
    calc (S.card : ℝ≥0∞) * (P (Fset S) * P {ω' | m ^ n < |g ω'|})
        = P (Fset S) * ((S.card : ℝ≥0∞) * P {ω' | m ^ n < |g ω'|}) := by ring
      _ ≤ P (Fset S) * (ENNReal.ofReal (M * m ^ n) * P {ω' | m ^ n < |g ω'|}) := by
        gcongr
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hcard
  have htsum_A : ∑' S : 𝒮A, P (Fset S.val) ≤ 1 := by
    have hinj : Function.Injective (fun S : 𝒮A ↦ S.val) := fun _ _ h ↦ Subtype.ext h
    calc ∑' S : 𝒮A, P (Fset S.val)
        ≤ ∑' S : Finset (List ℕ), P (Fset S) :=
          tsum_comp_le_tsum_of_injective hinj (fun S ↦ P (Fset S))
      _ = 1 := hsum_F
  calc ∑' S : 𝒮A, P (⋃ v : S.val, Fset S.val ∩ {ω | m ^ n < |g (ulamHarrisShift v.val ω)|})
      ≤ ∑' S : 𝒮A, P (Fset S.val) * (ENNReal.ofReal (M * m ^ n) * P {ω' | m ^ n < |g ω'|}) :=
        tsum_le_tsum hterm_A
    _ = (∑' S : 𝒮A, P (Fset S.val)) * (ENNReal.ofReal (M * m ^ n) * P {ω' | m ^ n < |g ω'|}) :=
        ENNReal.tsum_mul_right
    _ ≤ 1 * (ENNReal.ofReal (M * m ^ n) * P {ω' | m ^ n < |g ω'|}) := by gcongr
    _ = ENNReal.ofReal (M * m ^ n) * P {ω' | m ^ n < |g ω'|} := one_mul _

private lemma measure_badB_term_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {g_n : (List ℕ → ℕ) → ℝ} (hg_meas : Measurable g_n) {Bnd δ ε m_n : ℝ}
    (hBnd : ∀ ω, |g_n ω| ≤ Bnd) (hδ : 0 < δ) (hε : 0 < ε) (hm_pos : 0 < m_n) (n : ℕ)
    (S : Finset (List ℕ)) (hlen : ∀ v ∈ S, v.length = n) (hcard : δ * m_n ≤ (S.card : ℝ)) :
    gwTreeMeasure μ ({ω | ulamHarrisGenFinset ω n = S} ∩
        {ω | (ε / 2) * (S.card : ℝ) <
          |∑ v ∈ S, (g_n (ulamHarrisShift v ω) - ∫ ω', g_n ω' ∂gwTreeMeasure μ)|}) ≤
      gwTreeMeasure μ {ω | ulamHarrisGenFinset ω n = S} *
        ENNReal.ofReal ((4 / (ε ^ 2 * δ * m_n)) *
          ∫ ω', (g_n ω') ^ 2 ∂gwTreeMeasure μ) := by
  set P := gwTreeMeasure μ
  set L_n := ∫ ω', g_n ω' ∂P
  have hψ := iIndepFun_coordGenLT_and_shifts μ n
  let S' : Finset {v : List ℕ // v.length = n} := S.subtype (fun v ↦ v.length = n)
  have hS'_card : S'.card = S.card :=
    Finset.card_bij (fun v _ ↦ v.val) (fun _ hv ↦ Finset.mem_subtype.mp hv)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, hlen v hv⟩, Finset.mem_subtype.mpr hv, rfl⟩)
  let X : {v : List ℕ // v.length = n} → (List ℕ → ℕ) → ℝ :=
    fun v ω ↦ g_n (ulamHarrisShift v.val ω) - L_n
  have hsum_X : ∀ ω, ∑ v ∈ S, (g_n (ulamHarrisShift v ω) - L_n) = ∑ v ∈ S', X v ω :=
    fun ω ↦ (Finset.sum_bij (fun v _ ↦ v.val) (fun _ hv ↦ Finset.mem_subtype.mp hv)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, hlen v hv⟩, Finset.mem_subtype.mpr hv, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  let idx₀ : Finset (Option {v : List ℕ // v.length = n}) := {none}
  let idx₁ : Finset (Option {v : List ℕ // v.length = n}) := S'.image some
  have hdisj : Disjoint idx₀ idx₁ := by simp [idx₀, idx₁]
  have hmeas_branch : ∀ k : Option {v : List ℕ // v.length = n},
      Measurable (fun ω : List ℕ → ℕ ↦
        match k with | none => coordGenLT n ω | some v => ulamHarrisShift v.val ω) := fun k ↦ by
    cases k with
    | none => exact measurable_coordGenLT n
    | some v => exact measurable_ulamHarrisShift v.val
  have hind_block := hψ.indepFun_finset idx₀ idx₁ hdisj hmeas_branch
  let ψ₀ : (idx₀ → List ℕ → ℕ) → Finset (List ℕ) :=
    fun y ↦ ulamHarrisGenFinset (y ⟨none, Finset.mem_singleton_self none⟩) n
  let ψ₁ : (idx₁ → List ℕ → ℕ) → ℝ := fun y ↦
    ∑ v ∈ S'.attach, (g_n (y ⟨some v.val, Finset.mem_image_of_mem some v.property⟩) - L_n)
  have hψ₀_meas : Measurable ψ₀ := (measurable_ulamHarrisGenFinset n).comp (measurable_pi_apply _)
  have hψ₁_meas : Measurable ψ₁ := Finset.measurable_sum S'.attach fun v _ ↦
    (hg_meas.comp (measurable_pi_apply _)).sub_const _
  have hind_sum : IndepFun (fun ω ↦ ulamHarrisGenFinset ω n) (fun ω ↦ ∑ v ∈ S', X v ω) P := by
    refine (hind_block.comp hψ₀_meas hψ₁_meas).congr (ae_of_all _ fun ω ↦ ?_)
      (ae_of_all _ fun ω ↦ ?_)
    · exact (ulamHarrisGenFinset_congr_of_length_lt fun u hu ↦ by simp [coordGenLT_def, hu]).symm
    · dsimp [ψ₁, X]
      exact Finset.sum_attach S' fun v ↦ g_n (ulamHarrisShift v.val ω) - L_n
  have hm1 : MeasurableSet ({S} : Set (Finset (List ℕ))) := .of_discrete
  have hm2 : MeasurableSet {r : ℝ | (ε / 2) * (S.card : ℝ) < |r|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hF_pre : {ω | ulamHarrisGenFinset ω n = S} =
      (fun ω ↦ ulamHarrisGenFinset ω n) ⁻¹' {S} := rfl
  have hS_pre : {ω | (ε / 2) * (S.card : ℝ) < |∑ v ∈ S, (g_n (ulamHarrisShift v ω) - L_n)|} =
      (fun ω ↦ ∑ v ∈ S', X v ω) ⁻¹' {r : ℝ | (ε / 2) * (S.card : ℝ) < |r|} := by
    ext ω; simp only [mem_ofPred_eq, mem_preimage, hsum_X ω]
  rw [hF_pre, hS_pre, indepFun_iff_measure_inter_preimage_eq_mul.mp hind_sum _ _ hm1 hm2, ← hF_pre]
  have hS_card_pos : (0 : ℝ) < S.card := (mul_pos hδ hm_pos).trans_le hcard
  have hc_pos : 0 < (ε / 2) * (S.card : ℝ) := mul_pos (half_pos hε) hS_card_pos
  have hBnd_nn : 0 ≤ Bnd := (abs_nonneg _).trans (hBnd fun _ ↦ 0)
  have hX_meas : ∀ v, Measurable (X v) := fun v ↦
    (hg_meas.comp (measurable_ulamHarrisShift v.val)).sub_const _
  have hX_bd : ∀ v ω, |X v ω| ≤ Bnd + |L_n| := fun v ω ↦
    (abs_sub _ _).trans (add_le_add (hBnd _) le_rfl)
  have hX_int : ∀ v, Integrable (X v) P := fun v ↦
    Integrable.of_bound (hX_meas v).aestronglyMeasurable (Bnd + |L_n|)
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hX_bd v ω)
  have hg_int : Integrable g_n P :=
    Integrable.of_bound hg_meas.aestronglyMeasurable Bnd
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hBnd ω)
  have hg_sq : Integrable (fun ω' ↦ (g_n ω') ^ 2) P :=
    Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable (Bnd ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hBnd ω) 2)
  have hX_mean0 : ∀ v, ∫ ω, X v ω ∂P = 0 := fun v ↦ by
    dsimp [X]
    have hg_shift_int : Integrable (fun ω ↦ g_n (ulamHarrisShift v.val ω)) P :=
      (measurePreserving_ulamHarrisShift_gwTreeMeasure μ
        v.val).integrable_comp_of_integrable hg_int
    have hcomp_int : ∫ ω, g_n (ulamHarrisShift v.val ω) ∂P = L_n := by
      rw [← integral_map (measurable_ulamHarrisShift v.val).aemeasurable
          hg_meas.aestronglyMeasurable,
        gwTreeMeasure_map_ulamHarrisShift μ v.val]
    rw [integral_sub hg_shift_int (integrable_const _), integral_const, probReal_univ, one_smul,
      hcomp_int, sub_self]
  have hX_sq_le : ∀ v, ∫ ω, (X v ω) ^ 2 ∂P ≤ ∫ ω', (g_n ω') ^ 2 ∂P := fun v ↦ by
    have hcomp_sq : ∫ ω, (X v ω) ^ 2 ∂P = ∫ ω', (g_n ω' - L_n) ^ 2 ∂P := by
      dsimp [X]
      rw [← integral_map (measurable_ulamHarrisShift v.val).aemeasurable
        ((hg_meas.sub_const L_n).pow_const 2).aestronglyMeasurable,
        gwTreeMeasure_map_ulamHarrisShift μ v.val]
    calc ∫ ω, (X v ω) ^ 2 ∂P
        = ∫ ω', (g_n ω' - L_n) ^ 2 ∂P := hcomp_sq
      _ = (∫ ω', (g_n ω') ^ 2 ∂P) - L_n ^ 2 := by
          have hsub : Integrable (fun ω' ↦ (g_n ω') ^ 2 - 2 * L_n * g_n ω') P :=
            hg_sq.sub (hg_int.const_mul _)
          rw [show (fun ω' ↦ (g_n ω' - L_n) ^ 2) =
              fun ω' ↦ (g_n ω') ^ 2 - 2 * L_n * g_n ω' + L_n ^ 2 from funext fun _ ↦ by ring,
            integral_add hsub (integrable_const _), integral_sub hg_sq (hg_int.const_mul _),
            integral_const_mul, integral_const, probReal_univ, one_smul]
          change (∫ ω', (g_n ω') ^ 2 ∂P) - 2 * L_n * L_n + L_n ^ 2 = _
          ring
      _ ≤ ∫ ω', (g_n ω') ^ 2 ∂P := sub_le_self _ (sq_nonneg _)
  have hsum_sq_int : Integrable (fun ω ↦ (∑ v ∈ S', X v ω) ^ 2) P :=
    Integrable.of_bound
      ((Finset.measurable_sum S' fun v _ ↦ hX_meas v).pow_const 2).aestronglyMeasurable
      (((S'.card : ℝ) * (Bnd + |L_n|)) ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        calc |∑ v ∈ S', X v ω|
            ≤ ∑ v ∈ S', |X v ω| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ S', (Bnd + |L_n|) := Finset.sum_le_sum fun v _ ↦ hX_bd v ω
          _ = (S'.card : ℝ) * (Bnd + |L_n|) := by simp [Finset.sum_const, nsmul_eq_mul]; ring)
  have hvar_sum : ∫ ω, (∑ v ∈ S', X v ω) ^ 2 ∂P ≤ (S.card : ℝ) * ∫ ω', (g_n ω') ^ 2 ∂P := by
    have hprod_int : ∀ u v, Integrable (fun ω ↦ X u ω * X v ω) P := fun u v ↦
      Integrable.of_bound ((hX_meas u).mul (hX_meas v)).aestronglyMeasurable ((Bnd + |L_n|) ^ 2)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, sq]
          exact mul_le_mul (hX_bd u ω) (hX_bd v ω) (abs_nonneg _) (by positivity))
    have hsq_exp : (fun ω ↦ (∑ v ∈ S', X v ω) ^ 2) =
        fun ω ↦ ∑ u ∈ S', ∑ v ∈ S', X u ω * X v ω := funext fun ω ↦ by
      rw [sq, Finset.sum_mul_sum]
    rw [hsq_exp, integral_finsetSum S' fun u _ ↦ integrable_finsetSum S' fun v _ ↦ hprod_int u v]
    simp_rw [integral_finsetSum S' fun v _ ↦ hprod_int _ v]
    have hcross : ∀ u ∈ S', ∀ v ∈ S',
        ∫ ω, X u ω * X v ω ∂P = if u = v then ∫ ω, (X u ω) ^ 2 ∂P else 0 := fun u _ v _ ↦ by
      by_cases huv : u = v
      · subst huv; simp [sq]
      · simp only [huv, ↓reduceIte]
        have hind_uv : X u ⟂ᵢ[P] X v := by
          have h1 := hψ.indepFun (show (some u : Option {w : List ℕ // w.length = n}) ≠
            some v by simp [huv])
          exact h1.comp (hg_meas.sub_const _) (hg_meas.sub_const _)
        change ∫ ω, (X u * X v) ω ∂P = 0
        rw [hind_uv.integral_mul_eq_mul_integral (hX_meas u).aestronglyMeasurable
          (hX_meas v).aestronglyMeasurable, hX_mean0 u, zero_mul]
    calc ∑ u ∈ S', ∑ v ∈ S', ∫ ω, X u ω * X v ω ∂P
        = ∑ u ∈ S', ∑ v ∈ S', if u = v then ∫ ω, (X u ω) ^ 2 ∂P else 0 :=
          Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ hcross u hu v hv
      _ = ∑ u ∈ S', ∫ ω, (X u ω) ^ 2 ∂P :=
          Finset.sum_congr rfl fun u hu ↦ by simp [hu]
      _ ≤ ∑ _ ∈ S', ∫ ω', (g_n ω') ^ 2 ∂P := Finset.sum_le_sum fun u _ ↦ hX_sq_le u
      _ = (S.card : ℝ) * ∫ ω', (g_n ω') ^ 2 ∂P := by simp [Finset.sum_const, nsmul_eq_mul, hS'_card]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
    hsum_sq_int ((ε / 2 * (S.card : ℝ)) ^ 2)
  have hset_sub : {ω | (ε / 2) * (S.card : ℝ) < |∑ v ∈ S', X v ω|} ⊆
      {ω | ((ε / 2) * (S.card : ℝ)) ^ 2 ≤ (∑ v ∈ S', X v ω) ^ 2} := fun ω hω ↦ by
    change ((ε / 2) * (S.card : ℝ)) ^ 2 ≤ (∑ v ∈ S', X v ω) ^ 2
    calc ((ε / 2) * (S.card : ℝ)) ^ 2 ≤ |∑ v ∈ S', X v ω| ^ 2 :=
          pow_le_pow_left₀ hc_pos.le hω.le 2
      _ = (∑ v ∈ S', X v ω) ^ 2 := sq_abs _
  have hreal_le : P.real {ω | (ε / 2) * (S.card : ℝ) < |∑ v ∈ S', X v ω|} ≤
      (4 / (ε ^ 2 * δ * m_n)) * ∫ ω', (g_n ω') ^ 2 ∂P := by
    have h1 : ((ε / 2) * (S.card : ℝ)) ^ 2 *
        P.real {ω | (ε / 2) * (S.card : ℝ) < |∑ v ∈ S', X v ω|} ≤
        (S.card : ℝ) * ∫ ω', (g_n ω') ^ 2 ∂P :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hset_sub) (sq_nonneg _)).trans
        (hmarkov.trans hvar_sum)
    have h2 : P.real {ω | (ε / 2) * (S.card : ℝ) < |∑ v ∈ S', X v ω|} ≤
        ((S.card : ℝ) * ∫ ω', (g_n ω') ^ 2 ∂P) / ((ε / 2) * (S.card : ℝ)) ^ 2 :=
      (le_div_iff₀' (sq_pos_of_pos hc_pos)).mpr h1
    have h3 : ((S.card : ℝ) * ∫ ω', (g_n ω') ^ 2 ∂P) / ((ε / 2) * (S.card : ℝ)) ^ 2 =
        (4 / (ε ^ 2 * (S.card : ℝ))) * ∫ ω', (g_n ω') ^ 2 ∂P := by
      field_simp [hε.ne', hS_card_pos.ne']; ring
    have hden_pos : 0 < ε ^ 2 * δ * m_n := by positivity
    have hden_le : ε ^ 2 * δ * m_n ≤ ε ^ 2 * (S.card : ℝ) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcard (sq_nonneg ε)
    have h4 : (4 / (ε ^ 2 * (S.card : ℝ))) * ∫ ω', (g_n ω') ^ 2 ∂P ≤
        (4 / (ε ^ 2 * δ * m_n)) * ∫ ω', (g_n ω') ^ 2 ∂P :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    exact h2.trans (h3.trans_le h4)
  gcongr
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hreal_le

private lemma measure_badB_le (μ : Measure ℕ) [IsProbabilityMeasure μ] {g_n : (List ℕ → ℕ) → ℝ}
    (hg_meas : Measurable g_n) {Bnd δ ε m_n : ℝ} (hBnd : ∀ ω, |g_n ω| ≤ Bnd)
    (hδ : 0 < δ) (hε : 0 < ε) (hm_pos : 0 < m_n) (n : ℕ) :
    gwTreeMeasure μ {ω | δ * m_n ≤ (ulamHarrisGenSize ω n : ℝ) ∧
        (ε / 2) * (ulamHarrisGenSize ω n : ℝ) <
          |∑ v ∈ ulamHarrisGenFinset ω n,
            (g_n (ulamHarrisShift v ω) - ∫ ω', g_n ω' ∂gwTreeMeasure μ)|} ≤
      ENNReal.ofReal ((4 / (ε ^ 2 * δ * m_n)) * ∫ ω', (g_n ω') ^ 2 ∂gwTreeMeasure μ) := by
  set P := gwTreeMeasure μ
  set L_n := ∫ ω', g_n ω' ∂P
  let Fset : Finset (List ℕ) → Set (List ℕ → ℕ) := fun S ↦ {ω | ulamHarrisGenFinset ω n = S}
  have hmF : ∀ S, MeasurableSet (Fset S) := fun S ↦ by
    change MeasurableSet ((fun ω : List ℕ → ℕ ↦ ulamHarrisGenFinset ω n) ⁻¹' {S})
    exact (measurable_ulamHarrisGenFinset n) .of_discrete
  have hsum_F : ∑' S : Finset (List ℕ), P (Fset S) = 1 := by
    rw [← measure_iUnion]
    · have hU : ⋃ S : Finset (List ℕ), Fset S = Set.univ := by ext ω; simp [Fset]
      rw [hU, measure_univ]
    · intro S₁ S₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2; exact hne (h1.symm.trans h2)
    · exact hmF
  let 𝒮B := {S : Finset (List ℕ) // (∀ v ∈ S, v.length = n) ∧ δ * m_n ≤ (S.card : ℝ)}
  have hB_sub : {ω | δ * m_n ≤ (ulamHarrisGenSize ω n : ℝ) ∧
      (ε / 2) * (ulamHarrisGenSize ω n : ℝ) <
        |∑ v ∈ ulamHarrisGenFinset ω n, (g_n (ulamHarrisShift v ω) - L_n)|} ⊆
      ⋃ S : 𝒮B, (Fset S.val ∩ {ω | (ε / 2) * S.val.card <
        |∑ v ∈ S.val, (g_n (ulamHarrisShift v ω) - L_n)|}) := by
    intro ω ⟨hZ, hsum⟩
    have hlen : ∀ w ∈ ulamHarrisGenFinset ω n, w.length = n := fun w hw ↦
      (mem_ulamHarrisGenFinset.mp hw).1
    have hcard : δ * m_n ≤ ((ulamHarrisGenFinset ω n).card : ℝ) := by
      simpa [ulamHarrisGenSize_apply] using hZ
    refine mem_iUnion.mpr ⟨⟨ulamHarrisGenFinset ω n, hlen, hcard⟩, rfl, ?_⟩
    simpa [ulamHarrisGenSize_apply] using hsum
  refine (measure_mono hB_sub).trans ((measure_iUnion_le _).trans ?_)
  have htsum_B : ∑' S : 𝒮B, P (Fset S.val) ≤ 1 := by
    have hinj : Function.Injective (fun S : 𝒮B ↦ S.val) := fun _ _ h ↦ Subtype.ext h
    calc ∑' S : 𝒮B, P (Fset S.val)
        ≤ ∑' S : Finset (List ℕ), P (Fset S) :=
          tsum_comp_le_tsum_of_injective hinj (fun S ↦ P (Fset S))
      _ = 1 := hsum_F
  calc ∑' S : 𝒮B, P (Fset S.val ∩ {ω | (ε / 2) * S.val.card <
          |∑ v ∈ S.val, (g_n (ulamHarrisShift v ω) - L_n)|})
      ≤ ∑' S : 𝒮B, P (Fset S.val) *
          ENNReal.ofReal ((4 / (ε ^ 2 * δ * m_n)) * ∫ ω', (g_n ω') ^ 2 ∂P) :=
        tsum_le_tsum fun S ↦
          measure_badB_term_le μ hg_meas hBnd hδ hε hm_pos n S.val S.property.1 S.property.2
    _ = (∑' S : 𝒮B, P (Fset S.val)) *
          ENNReal.ofReal ((4 / (ε ^ 2 * δ * m_n)) * ∫ ω', (g_n ω') ^ 2 ∂P) :=
        ENNReal.tsum_mul_right
    _ ≤ 1 * ENNReal.ofReal ((4 / (ε ^ 2 * δ * m_n)) * ∫ ω', (g_n ω') ^ 2 ∂P) := by gcongr
    _ = ENNReal.ofReal ((4 / (ε ^ 2 * δ * m_n)) * ∫ ω', (g_n ω') ^ 2 ∂P) := one_mul _

private lemma measure_limsup_genShiftSum_bad_eq_zero (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : 1 < offspringMean μ) {g : (List ℕ → ℕ) → ℝ} (hg_meas : Measurable g)
    (hg_int : Integrable g (gwTreeMeasure μ)) {δ M ε : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    (hε : 0 < ε) :
    gwTreeMeasure μ (limsup (fun n : ℕ ↦
      {ω : List ℕ → ℕ | δ * (offspringMean μ) ^ n ≤ (ulamHarrisGenSize ω n : ℝ) ∧
        (ulamHarrisGenSize ω n : ℝ) ≤ M * (offspringMean μ) ^ n ∧
        ε < |(∑ v ∈ ulamHarrisGenFinset ω n, g (ulamHarrisShift v ω)) /
          (ulamHarrisGenSize ω n : ℝ) - ∫ ω', g ω' ∂gwTreeMeasure μ|}) atTop) = 0 := by
  set P := gwTreeMeasure μ
  set m := offspringMean μ
  set L := ∫ ω', g ω' ∂P
  have hm_pos : 0 < m := by linarith
  have hg_abs : Measurable (fun ω ↦ |g ω|) := continuous_abs.measurable.comp hg_meas
  let g_n : ℕ → (List ℕ → ℕ) → ℝ := fun n ω ↦ if |g ω| ≤ m ^ n then g ω else 0
  let L_n : ℕ → ℝ := fun n ↦ ∫ ω, g_n n ω ∂P
  have hg_n_meas : ∀ n, Measurable (g_n n) := fun n ↦
    hg_meas.ite (measurableSet_le hg_abs measurable_const) measurable_const
  have hg_n_bd : ∀ n ω, |g_n n ω| ≤ m ^ n := fun n ω ↦ by
    dsimp [g_n]; split_ifs with h
    · exact h
    · simpa using pow_nonneg hm_pos.le n
  have hL_tend : Tendsto L_n atTop (𝓝 L) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ |g ω|)
      (fun n ↦ (hg_n_meas n).aestronglyMeasurable) hg_int.norm
      (fun n ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun ω ↦ ?_)
    · rw [Real.norm_eq_abs]; dsimp [g_n]; split_ifs <;> simp
    · obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt |g ω| hm
      refine tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
      have hle : |g ω| ≤ m ^ n := hN₀.le.trans (pow_le_pow_right₀ hm.le hn)
      simp [g_n, hle]
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hL_tend (ε / 2) (half_pos hε)
  let E : ℕ → Set (List ℕ → ℕ) := fun n ↦
    {ω : List ℕ → ℕ | δ * m ^ n ≤ (ulamHarrisGenSize ω n : ℝ) ∧
      (ulamHarrisGenSize ω n : ℝ) ≤ M * m ^ n ∧
      ε < |(∑ v ∈ ulamHarrisGenFinset ω n, g (ulamHarrisShift v ω)) /
        (ulamHarrisGenSize ω n : ℝ) - L|}
  have h_bound : ∀ n : ℕ, N₁ ≤ n →
      P (E n) ≤ ENNReal.ofReal (M * m ^ n) * P {ω' | m ^ n < |g ω'|} +
        ENNReal.ofReal ((4 / (ε ^ 2 * δ * m ^ n)) * ∫ ω', (g_n n ω') ^ 2 ∂P) := by
    intro n hn
    have hLN : |L_n n - L| < ε / 2 := by simpa [Real.dist_eq] using hN₁ n hn
    let A : Set (List ℕ → ℕ) :=
      {ω | (ulamHarrisGenSize ω n : ℝ) ≤ M * m ^ n ∧
        ∃ v ∈ ulamHarrisGenFinset ω n, m ^ n < |g (ulamHarrisShift v ω)|}
    let B : Set (List ℕ → ℕ) :=
      {ω | δ * m ^ n ≤ (ulamHarrisGenSize ω n : ℝ) ∧
        (ε / 2) * (ulamHarrisGenSize ω n : ℝ) <
          |∑ v ∈ ulamHarrisGenFinset ω n, (g_n n (ulamHarrisShift v ω) - L_n n)|}
    have hE_sub : E n ⊆ A ∪ B := by
      intro ω hω
      by_cases hA : ∃ v ∈ ulamHarrisGenFinset ω n, m ^ n < |g (ulamHarrisShift v ω)|
      · exact Or.inl ⟨hω.2.1, hA⟩
      · refine Or.inr ⟨hω.1, ?_⟩
        push Not at hA
        have hZ_pos : (0 : ℝ) < (ulamHarrisGenSize ω n : ℝ) :=
          (mul_pos hδ (pow_pos hm_pos n)).trans_le hω.1
        have hsum_eq : ∑ v ∈ ulamHarrisGenFinset ω n, g (ulamHarrisShift v ω) =
            ∑ v ∈ ulamHarrisGenFinset ω n, g_n n (ulamHarrisShift v ω) :=
          Finset.sum_congr rfl fun v hv ↦ by simp [g_n, hA v hv]
        have hdiv_eq :
            (∑ v ∈ ulamHarrisGenFinset ω n, g (ulamHarrisShift v ω)) / (ulamHarrisGenSize ω n : ℝ) -
                L =
              (∑ v ∈ ulamHarrisGenFinset ω n, (g_n n (ulamHarrisShift v ω) - L_n n)) /
                (ulamHarrisGenSize ω n : ℝ) + (L_n n - L) := by
          rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            ← ulamHarrisGenSize_apply, sub_div, mul_div_cancel_left₀ _ hZ_pos.ne']
          ring
        have htri : ε <
            |(∑ v ∈ ulamHarrisGenFinset ω n, (g_n n (ulamHarrisShift v ω) - L_n n)) /
              (ulamHarrisGenSize ω n : ℝ)| + |L_n n - L| :=
          hω.2.2.trans_le (by rw [hdiv_eq]; exact abs_add_le _ _)
        have hlt_div : ε / 2 <
            |(∑ v ∈ ulamHarrisGenFinset ω n, (g_n n (ulamHarrisShift v ω) - L_n n)) /
              (ulamHarrisGenSize ω n : ℝ)| := by linarith
        rwa [abs_div, abs_of_pos hZ_pos, lt_div_iff₀ hZ_pos] at hlt_div
    have hPA := measure_badA_le μ hg_meas hM m hm_pos n
    have hPB := measure_badB_le μ (hg_n_meas n) (hg_n_bd n) hδ hε (pow_pos hm_pos n) n
    exact (measure_mono hE_sub).trans ((measure_union_le A B).trans (add_le_add hPA hPB))
  have hsum1_ne_top :
      ∑' n : ℕ, ENNReal.ofReal (M * m ^ n) * P {ω' | m ^ n < |g ω'|} ≠ ⊤ := by
    let term1 : ℕ → (List ℕ → ℕ) → ℝ := fun n ω' ↦ if m ^ n < |g ω'| then m ^ n else 0
    have hterm1_eq : ∀ n : ℕ,
        ENNReal.ofReal (M * m ^ n) * P {ω' | m ^ n < |g ω'|} =
          ENNReal.ofReal M * ∫⁻ ω', ENNReal.ofReal (term1 n ω') ∂P := fun n ↦ by
      have hm_set : MeasurableSet {ω' | m ^ n < |g ω'|} :=
        measurableSet_lt measurable_const hg_abs
      have hind_eq : (fun ω' ↦ ENNReal.ofReal (term1 n ω')) =
          {ω' | m ^ n < |g ω'|}.indicator (fun _ ↦ ENNReal.ofReal (m ^ n)) := by
        ext ω'; dsimp [term1]; by_cases h : m ^ n < |g ω'| <;> simp [h]
      rw [hind_eq, lintegral_indicator hm_set, setLIntegral_const,
        ENNReal.ofReal_mul hM.le, mul_assoc, mul_comm (ENNReal.ofReal (m ^ n))]
    simp_rw [hterm1_eq, ENNReal.tsum_mul_left]
    rw [← lintegral_tsum (f := fun n ω' ↦ ENNReal.ofReal (term1 n ω')) fun n ↦
      (ENNReal.measurable_ofReal.comp (Measurable.ite (measurableSet_lt measurable_const hg_abs)
        measurable_const measurable_const)).aemeasurable]
    have hle : ∫⁻ ω', ∑' n : ℕ, ENNReal.ofReal (term1 n ω') ∂P ≤
        ENNReal.ofReal (∫ ω', (m / (m - 1)) * |g ω'| ∂P) := by
      have hdom_int : Integrable (fun ω' ↦ (m / (m - 1)) * |g ω'|) P := hg_int.abs.const_mul _
      rw [ofReal_integral_eq_lintegral_ofReal hdom_int (ae_of_all _ fun _ ↦ by positivity)]
      refine lintegral_mono fun ω' ↦ ?_
      simpa [term1, max_eq_left (abs_nonneg (g ω'))] using
        tsum_pow_mul_indicator_gt_le hm |g ω'|
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hsum2_ne_top :
      ∑' n : ℕ, ENNReal.ofReal ((4 / (ε ^ 2 * δ * m ^ n)) * ∫ ω', (g_n n ω') ^ 2 ∂P) ≠ ⊤ := by
    let term2 : ℕ → (List ℕ → ℕ) → ℝ :=
      fun n ω' ↦ if |g ω'| ≤ m ^ n then m⁻¹ ^ n * |g ω'| ^ 2 else 0
    have hterm2_eq : ∀ n : ℕ,
        ENNReal.ofReal ((4 / (ε ^ 2 * δ * m ^ n)) * ∫ ω', (g_n n ω') ^ 2 ∂P) =
          ENNReal.ofReal (4 / (ε ^ 2 * δ)) * ∫⁻ ω', ENNReal.ofReal (term2 n ω') ∂P := fun n ↦ by
      have hterm2_mul : term2 n = fun ω' ↦ m⁻¹ ^ n * g_n n ω' ^ 2 := funext fun ω' ↦ by
        dsimp [term2, g_n]; split_ifs <;> simp [sq_abs]
      have hint_gn : Integrable (fun ω' ↦ (g_n n ω') ^ 2) P :=
        Integrable.of_bound ((hg_n_meas n).pow_const 2).aestronglyMeasurable ((m ^ n) ^ 2)
          (Eventually.of_forall fun ω' ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hg_n_bd n ω') 2)
      have hint_t2 : Integrable (term2 n) P := by
        rw [hterm2_mul]; exact hint_gn.const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t2 (ae_of_all _ fun _ ↦ by
            dsimp [term2]; split_ifs <;> positivity),
        hterm2_mul, integral_const_mul, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [inv_pow]; ring
    simp_rw [hterm2_eq, ENNReal.tsum_mul_left]
    rw [← lintegral_tsum (f := fun n ω' ↦ ENNReal.ofReal (term2 n ω')) fun n ↦
      (ENNReal.measurable_ofReal.comp (Measurable.ite (measurableSet_le hg_abs measurable_const)
        (hg_abs.pow_const 2 |>.const_mul _) measurable_const)).aemeasurable]
    have hle : ∫⁻ ω', ∑' n : ℕ, ENNReal.ofReal (term2 n ω') ∂P ≤
        ENNReal.ofReal (∫ ω', (m ^ 2 / (m - 1)) * |g ω'| ∂P) := by
      have hdom_int : Integrable (fun ω' ↦ (m ^ 2 / (m - 1)) * |g ω'|) P := hg_int.abs.const_mul _
      rw [ofReal_integral_eq_lintegral_ofReal hdom_int (ae_of_all _ fun _ ↦ by positivity)]
      refine lintegral_mono fun ω' ↦ ?_
      exact tsum_inv_pow_mul_sq_indicator_le hm |g ω'| (abs_nonneg _)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hsum_tail_ne_top : ∑' n : ℕ, P (E (n + N₁)) ≠ ⊤ := by
    have h1 := tsum_add (f := fun n : ℕ ↦ ENNReal.ofReal (M * m ^ (n + N₁)) *
        P {ω' | m ^ (n + N₁) < |g ω'|})
      (g := fun n : ℕ ↦ ENNReal.ofReal ((4 / (ε ^ 2 * δ * m ^ (n + N₁))) *
        ∫ ω', (g_n (n + N₁) ω') ^ 2 ∂P))
    have hfin1 : ∑' n : ℕ, ENNReal.ofReal (M * m ^ (n + N₁)) *
        P {ω' | m ^ (n + N₁) < |g ω'|} ≠ ⊤ := by
      refine ne_top_of_le_ne_top hsum1_ne_top ?_
      exact tsum_comp_le_tsum_of_injective (fun _ _ h ↦ add_right_cancel h)
        (fun k ↦ ENNReal.ofReal (M * m ^ k) * P {ω' | m ^ k < |g ω'|})
    have hfin2 : ∑' n : ℕ, ENNReal.ofReal ((4 / (ε ^ 2 * δ * m ^ (n + N₁))) *
        ∫ ω', (g_n (n + N₁) ω') ^ 2 ∂P) ≠ ⊤ := by
      refine ne_top_of_le_ne_top hsum2_ne_top ?_
      exact tsum_comp_le_tsum_of_injective (fun _ _ h ↦ add_right_cancel h)
        (fun k ↦ ENNReal.ofReal ((4 / (ε ^ 2 * δ * m ^ k)) * ∫ ω', (g_n k ω') ^ 2 ∂P))
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) ?_
    rw [← h1]
    exact tsum_le_tsum fun n ↦ h_bound (n + N₁) (Nat.le_add_left N₁ n)
  have hlim_shift : P (limsup (fun n : ℕ ↦ E (n + N₁)) atTop) = 0 :=
    measure_limsup_atTop_eq_zero hsum_tail_ne_top
  simpa only [limsup_nat_add] using hlim_shift

/-- **Subtree-observable SLLN (generation spheres)**: under `1 < offspringMean μ` and the
$L \log L$ condition, for any measurable `gwTreeMeasure μ`-integrable observable
`g : (List ℕ → ℕ) → ℝ`, on `{0 < gwMartingaleLimit μ ω}` the generation-$n$ empirical average of
`g (ulamHarrisShift v ω)` converges almost surely to `∫ ω', g ω' ∂gwTreeMeasure μ`. -/
theorem ae_tendsto_genShiftSum_div_genSize_of_llogl (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : 1 < offspringMean μ) (hlog : Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) μ)
    {g : (List ℕ → ℕ) → ℝ} (hg_meas : Measurable g) (hg_int : Integrable g (gwTreeMeasure μ)) :
    ∀ᵐ ω ∂gwTreeMeasure μ, 0 < gwMartingaleLimit μ ω →
      Tendsto (fun n ↦ (∑ v ∈ ulamHarrisGenFinset ω n, g (ulamHarrisShift v ω)) /
        (ulamHarrisGenSize ω n : ℝ)) atTop (𝓝 (∫ ω', g ω' ∂gwTreeMeasure μ)) := by
  set P := gwTreeMeasure μ
  set m := offspringMean μ
  set L := ∫ ω', g ω' ∂P
  have hae_Z := ae_tendsto_ulamHarrisGenSize_div_pow_of_llogl μ hm hlog
  have hae_bad : ∀ k q : ℕ, ∀ᵐ ω ∂P,
      ω ∉ limsup (fun n : ℕ ↦
        {ω' : List ℕ → ℕ | (1 / ((k : ℝ) + 1)) * m ^ n ≤ (ulamHarrisGenSize ω' n : ℝ) ∧
          (ulamHarrisGenSize ω' n : ℝ) ≤ ((k : ℝ) + 1) * m ^ n ∧
          (1 / ((q : ℝ) + 1)) < |(∑ v ∈ ulamHarrisGenFinset ω' n, g (ulamHarrisShift v ω')) /
            (ulamHarrisGenSize ω' n : ℝ) - L|}) atTop := fun k q ↦ by
    have h0 := measure_limsup_genShiftSum_bad_eq_zero μ hm hg_meas hg_int
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) (by positivity : (0 : ℝ) < (k : ℝ) + 1)
      (by positivity : (0 : ℝ) < 1 / ((q : ℝ) + 1))
    simpa [ae_iff] using h0
  filter_upwards [hae_Z, ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hae_bad k)] with ω hω_Z hω_bad hpos
  obtain ⟨k, hk_lo, hk_hi⟩ : ∃ k : ℕ, 1 / ((k : ℝ) + 1) < gwMartingaleLimit μ ω ∧
      gwMartingaleLimit μ ω < (k : ℝ) + 1 := by
    obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt hpos
    obtain ⟨k₂, hk₂⟩ := exists_nat_gt (gwMartingaleLimit μ ω)
    refine ⟨max k₁ k₂, ?_, ?_⟩
    · refine lt_of_le_of_lt ?_ hk₁
      gcongr; exact le_max_left _ _
    · exact hk₂.trans_le (by exact_mod_cast (le_max_right k₁ k₂).trans (Nat.le_succ _))
  have hev_Z : ∀ᶠ n in atTop,
      (1 / ((k : ℝ) + 1)) * m ^ n ≤ (ulamHarrisGenSize ω n : ℝ) ∧
      (ulamHarrisGenSize ω n : ℝ) ≤ ((k : ℝ) + 1) * m ^ n := by
    have hmem : Icc (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1) ∈ 𝓝 (gwMartingaleLimit μ ω) :=
      Icc_mem_nhds hk_lo hk_hi
    filter_upwards [hω_Z hmem] with n ⟨hn1, hn2⟩
    have hm_pow : 0 < m ^ n := pow_pos (by linarith) n
    exact ⟨(le_div_iff₀ hm_pow).mp hn1, (div_le_iff₀ hm_pow).mp hn2⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
  have hnot_lim := hω_bad k q
  rw [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently] at hnot_lim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_Z.and hnot_lim)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hZ_bd, hnot⟩ := hN n hn
  have hnot_lt : ¬ (1 / ((q : ℝ) + 1) <
      |(∑ v ∈ ulamHarrisGenFinset ω n, g (ulamHarrisShift v ω)) /
        (ulamHarrisGenSize ω n : ℝ) - L|) :=
    fun hgt ↦ hnot ⟨hZ_bd.1, hZ_bd.2, hgt⟩
  rw [Real.dist_eq]
  exact (not_lt.mp hnot_lt).trans_lt hq

/-- **Subtree-observable SLLN (geodesic balls)**: under `1 < offspringMean μ` and the
$L \log L$ condition, for any measurable `gwTreeMeasure μ`-integrable observable
`g : (List ℕ → ℕ) → ℝ`, on `{0 < gwMartingaleLimit μ ω}` the radius-$R$ geodesic-ball average
of `g (ulamHarrisShift v ω)` converges almost surely to `∫ ω', g ω' ∂gwTreeMeasure μ`. -/
theorem ae_tendsto_ballShiftSum_div_ballSize_of_llogl (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : 1 < offspringMean μ) (hlog : Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) μ)
    {g : (List ℕ → ℕ) → ℝ} (hg_meas : Measurable g) (hg_int : Integrable g (gwTreeMeasure μ)) :
    ∀ᵐ ω ∂gwTreeMeasure μ, 0 < gwMartingaleLimit μ ω →
      Tendsto (fun R ↦ (∑ v ∈ ulamHarrisBallFinset ω R, g (ulamHarrisShift v ω)) /
        (ulamHarrisBallSize ω R : ℝ)) atTop (𝓝 (∫ ω', g ω' ∂gwTreeMeasure μ)) := by
  filter_upwards [ae_tendsto_ulamHarrisGenSize_div_pow_of_llogl μ hm hlog,
    ae_tendsto_genShiftSum_div_genSize_of_llogl μ hm hlog hg_meas hg_int] with ω hω_Z hω_A hpos
  have hball_sum : ∀ R : ℕ,
      ∑ v ∈ ulamHarrisBallFinset ω R, g (ulamHarrisShift v ω) =
        ∑ n ∈ Finset.range (R + 1), ∑ v ∈ ulamHarrisGenFinset ω n, g (ulamHarrisShift v ω) :=
    fun R ↦ by
      rw [ulamHarrisBallFinset_apply, Finset.sum_biUnion]
      intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun v hvi hvj ↦ hij ?_
      rw [mem_ulamHarrisGenFinset] at hvi hvj
      exact hvi.1.symm.trans hvj.1
  have hball_size : ∀ R : ℕ,
      (ulamHarrisBallSize ω R : ℝ) = ∑ n ∈ Finset.range (R + 1), (ulamHarrisGenSize ω n : ℝ) :=
    fun R ↦ by rw [ulamHarrisBallSize_eq_sum, Nat.cast_sum]
  simp_rw [hball_sum, hball_size]
  exact tendsto_sum_div_sum_of_tendsto_div_pow hm hpos hω_Z (hω_A hpos)

end SubtreeSLLN

/-! ### 3. Nontrivial witness -/

section Witnesses

/-- Non-vacuity witness for the growth asymptotics and subtree-observable SLLN on
`binaryOffspringMeasure 0 (1 / 2) (1 / 2)` (`m = 3 / 2`, `μ {0} = 0`, root offspring average
converging almost surely to `offspringMean μ`). -/
theorem exists_nontrivial_subtreeSLLN_witness :
    ∃ (μ : Measure ℕ), IsProbabilityMeasure μ ∧ 1 < offspringMean μ ∧ μ {0} = 0 ∧
      Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) μ ∧
      (∀ᵐ ω ∂gwTreeMeasure μ,
        Tendsto (fun R ↦ (ulamHarrisBallSize ω R : ℝ) / (offspringMean μ) ^ R) atTop
          (𝓝 (gwMartingaleLimit μ ω * (offspringMean μ / (offspringMean μ - 1))))) ∧
      (∀ᵐ ω ∂gwTreeMeasure μ,
        Tendsto (fun R ↦ (∑ v ∈ ulamHarrisBallFinset ω R, (ulamHarrisShift v ω [] : ℝ)) /
          (ulamHarrisBallSize ω R : ℝ)) atTop (𝓝 (offspringMean μ))) := by
  let μ := binaryOffspringMeasure 0 (1 / 2) (1 / 2)
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_binaryOffspringMeasure le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hm : 1 < offspringMean μ := by
    rw [offspringMean_binaryOffspringMeasure le_rfl (by norm_num) (by norm_num)]; norm_num
  have h0 : μ {0} = 0 := by simp [μ, binaryOffspringMeasure_apply]
  have hIoi : μ (Ioi 2) = 0 := by
    have hi0 : (0 : ℕ) ∉ Ioi 2 := by simp
    have hi1 : (1 : ℕ) ∉ Ioi 2 := by simp
    have hi2 : (2 : ℕ) ∉ Ioi 2 := by simp
    simp [μ, binaryOffspringMeasure_apply, hi0, hi1, hi2]
  have hlog : Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) μ := by
    have hae : ∀ᵐ k : ℕ ∂μ, k ≤ 2 := by
      rw [ae_iff]; rwa [show {k : ℕ | ¬ k ≤ 2} = Ioi 2 from by ext k; simp [mem_Ioi]]
    refine Integrable.of_bound (by fun_prop) (2 * Real.log 2) ?_
    filter_upwards [hae] with k hk
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · simp only [Nat.cast_zero, zero_mul, norm_zero]; positivity
    · simp only [Nat.cast_one, Real.log_one, mul_zero, norm_zero]; positivity
    · rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))]
      simp
  have hfin : HasFiniteOffspringMean μ := hasFiniteOffspringMean_of_integrable_mul_log μ hlog
  let g : (List ℕ → ℕ) → ℝ := fun ω ↦ (ω [] : ℝ)
  have hg_meas : Measurable g := measurable_from_top.comp (measurable_pi_apply [])
  have hg_int : Integrable g (gwTreeMeasure μ) := by
    have := hfin.integrable_natCast
    rw [← gwTreeMeasure_map_eval μ []] at this
    exact (integrable_map_measure measurable_from_top.aestronglyMeasurable
      (measurable_pi_apply []).aemeasurable).mp this
  have hg_mean : ∫ ω', g ω' ∂gwTreeMeasure μ = offspringMean μ := by
    rw [offspringMean_def]
    conv_rhs => rw [← gwTreeMeasure_map_eval μ []]
    rw [integral_map (measurable_pi_apply []).aemeasurable measurable_from_top.aestronglyMeasurable]
  have hslln : ∀ᵐ ω ∂gwTreeMeasure μ,
      Tendsto (fun R ↦ (∑ v ∈ ulamHarrisBallFinset ω R, (ulamHarrisShift v ω [] : ℝ)) /
        (ulamHarrisBallSize ω R : ℝ)) atTop (𝓝 (offspringMean μ)) := by
    filter_upwards [ae_pos_gwMartingaleLimit_of_llogl μ hm hlog h0,
      ae_tendsto_ballShiftSum_div_ballSize_of_llogl μ hm hlog hg_meas hg_int] with ω hpos hlim
    simpa [g, hg_mean] using hlim hpos
  exact ⟨μ, hprob, hm, h0, hlog, ae_tendsto_ulamHarrisBallSize_div_pow_of_llogl μ hm hlog, hslln⟩

end Witnesses

end ProbabilityTheory

end
