module

public import PaperLib.Probability.VariationalSPDE.Solution
public import TauCeti.Probability.Martingale.MaximalInequality.L2

/-!
# Elementary Cylindrical Integrals, Grid Merging, and Doob $L^2$ Bound

Foundation for cylindrical Hilbert–Schmidt Wiener integration on a separable complete Hilbert space
`U` and complete Hilbert target space `H`:

* `ProbabilityTheory.countable_of_hBasis`: any Hilbert basis of a separable Hilbert space has
  a countable index type.
* `ProbabilityTheory.memLp_and_integral_sq_sSup_norm_Iic_le_of_martingale`: continuous-time Banach
  Doob $L^2$ maximal inequality on `[0, T]` via dyadic grids.
* `ProbabilityTheory.hilbertSchmidtNorm_add_le`, `hilbertSchmidtNorm_add_sq_le`,
  `hilbertSchmidtNorm_sub_sq_le`: Hilbert–Schmidt triangle inequalities.
* `ProbabilityTheory.IsCylindricalPreBrownian.integral_norm_sub_sq_cylindricalElemIntegral`:
  difference Itô isometry for elementary cylindrical integrals on arbitrary grids and mode sets.
* `ProbabilityTheory.IsNormalCylindricalBrownian.martingale_cylindricalElemIntegral_min`:
  continuous-time martingale property of stopped elementary cylindrical integrals.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Basis countability and continuous-time Banach Doob $L^2$ maximal inequality -/

section CountableAndDoob

/-- Any Hilbert basis of a separable real Hilbert space has a countable index type. -/
theorem countable_of_hBasis {κ U : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [TopologicalSpace.SeparableSpace U] (e : HilbertBasis κ ℝ U) : Countable κ :=
  Pairwise.countable_of_isOpen_disjoint (s := fun k : κ ↦ Metric.ball (e k) (1 / 2))
    (fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ by
      have hsq : ‖e i - e j‖ ^ 2 = 2 := by
        rw [norm_sub_sq_real, e.orthonormal.1 i, e.orthonormal.1 j, e.orthonormal.2 hij]; ring
      have hlt : ‖e i - e j‖ < 1 := by
        rw [← dist_eq_norm]
        linarith [dist_triangle_left (e i) (e j) x, Metric.mem_ball.mp hxi,
          Metric.mem_ball.mp hxj]
      nlinarith [norm_nonneg (e i - e j)])
    (fun _ ↦ Metric.isOpen_ball) (fun _ ↦ Metric.nonempty_ball.mpr (by norm_num))

private lemma isCompact_Iic_nnreal (T : ℝ≥0) : IsCompact (Iic T) := by
  rw [← Icc_bot]; exact isCompact_Icc

private lemma dyadic_mul_le (T : ℝ≥0) {n k : ℕ} (hk : k ≤ 2 ^ n) :
    ((k : ℝ≥0) / (2 ^ n : ℝ≥0)) * T ≤ T := by
  have hk' : (k : ℝ≥0) ≤ (2 ^ n : ℝ≥0) := by exact_mod_cast hk
  have h1 : (k : ℝ≥0) / (2 ^ n : ℝ≥0) ≤ 1 := div_le_one_of_le₀ hk' zero_le
  calc ((k : ℝ≥0) / (2 ^ n : ℝ≥0)) * T ≤ 1 * T := mul_le_mul_of_nonneg_right h1 zero_le
    _ = T := one_mul T

private lemma sSup_norm_Iic_eq_iSup_dyadic {E : Type*} [NormedAddCommGroup E]
    (T : ℝ≥0) {f : ℝ≥0 → E} (hf : ContinuousOn f (Iic T)) :
    sSup ((fun t : ℝ≥0 ↦ ‖f t‖) '' Iic T) =
      ⨆ n : ℕ, partialSups (fun k : ℕ ↦ ‖f (((k : ℝ≥0) / (2 ^ n : ℝ≥0)) * T)‖) (2 ^ n) := by
  have hne : ((fun t : ℝ≥0 ↦ ‖f t‖) '' Iic T).Nonempty :=
    ⟨‖f 0‖, 0, (zero_le : (0 : ℝ≥0) ≤ T), rfl⟩
  have hbdd : BddAbove ((fun t : ℝ≥0 ↦ ‖f t‖) '' Iic T) :=
    ((isCompact_Iic_nnreal T).image_of_continuousOn hf.norm).bddAbove
  have hpart_le (n : ℕ) :
      partialSups (fun k : ℕ ↦ ‖f (((k : ℝ≥0) / (2 ^ n : ℝ≥0)) * T)‖) (2 ^ n) ≤
        sSup ((fun t : ℝ≥0 ↦ ‖f t‖) '' Iic T) := by
    rw [partialSups_apply]
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    exact le_csSup hbdd ⟨_, dyadic_mul_le T (Finset.mem_Iic.mp hk), rfl⟩
  refine le_antisymm ?_ (ciSup_le hpart_le)
  have hbdd_dy : BddAbove (range fun n : ℕ ↦
      partialSups (fun k : ℕ ↦ ‖f (((k : ℝ≥0) / (2 ^ n : ℝ≥0)) * T)‖) (2 ^ n)) :=
    ⟨sSup ((fun t : ℝ≥0 ↦ ‖f t‖) '' Iic T), fun _ ⟨n, hn⟩ ↦ hn ▸ hpart_le n⟩
  refine csSup_le hne ?_
  rintro _ ⟨t, ht, rfl⟩
  rcases eq_or_ne T 0 with rfl | hT0
  · have ht0 : t = 0 := le_antisymm ht zero_le
    subst ht0
    refine le_ciSup_of_le hbdd_dy 0 ?_
    rw [partialSups_apply]
    exact (Finset.le_sup' (fun k : ℕ ↦ ‖f (((k : ℝ≥0) / (2 ^ 0 : ℝ≥0)) * 0)‖)
      (Finset.mem_Iic.mpr (Nat.zero_le _))).trans_eq' (by simp)
  · have hTpos : (0 : ℝ) < T := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT0)
    have hcont_at : ContinuousWithinAt (fun s : ℝ≥0 ↦ ‖f s‖) (Iic T) t := hf.norm t ht
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont_at ε hε
    obtain ⟨n, hn⟩ :=
      exists_pow_lt_of_lt_one (div_pos hδpos hTpos) (by norm_num : (1 / 2 : ℝ) < 1)
    let k : ℕ := min (2 ^ n) (Nat.floor (((t : ℝ) / (T : ℝ)) * (2 ^ n : ℝ)))
    let s : ℝ≥0 := ((k : ℝ≥0) / (2 ^ n : ℝ≥0)) * T
    have hs_mem : s ∈ Iic T := dyadic_mul_le T (min_le_left _ _)
    have hdist : dist s t < δ := by
      have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      have hq_le : (t : ℝ) / (T : ℝ) ≤ 1 := (div_le_one hTpos).mpr (NNReal.coe_le_coe.mpr ht)
      have hfl_le : Nat.floor (((t : ℝ) / (T : ℝ)) * (2 ^ n : ℝ)) ≤ 2 ^ n :=
        Nat.floor_le_of_le (by
          have : ((t : ℝ) / (T : ℝ)) * (2 ^ n : ℝ) ≤ 1 * (2 ^ n : ℝ) :=
            mul_le_mul_of_nonneg_right hq_le h2pos.le
          simpa using this)
      have hk_eq : k = Nat.floor (((t : ℝ) / (T : ℝ)) * (2 ^ n : ℝ)) := min_eq_right hfl_le
      have hlo : (k : ℝ) ≤ ((t : ℝ) / (T : ℝ)) * (2 ^ n : ℝ) := by
        rw [hk_eq]; exact Nat.floor_le (by positivity)
      have hhi : ((t : ℝ) / (T : ℝ)) * (2 ^ n : ℝ) < (k : ℝ) + 1 := by
        rw [hk_eq]; exact Nat.lt_floor_add_one _
      have hs_coe : (s : ℝ) = ((k : ℝ) / (2 ^ n : ℝ)) * (T : ℝ) := by simp [s]
      rw [NNReal.dist_eq, hs_coe, abs_lt]
      have hdiv_lt : (T : ℝ) / (2 ^ n : ℝ) < δ := by
        have h1 : (1 / 2 : ℝ) ^ n = (2 ^ n : ℝ)⁻¹ := by rw [one_div, inv_pow]
        rw [h1] at hn
        rw [div_eq_mul_inv]
        have := (lt_div_iff₀ hTpos).mp hn
        linarith
      have h1 : (s : ℝ) ≤ (t : ℝ) := by
        rw [hs_coe, div_mul_eq_mul_div, div_le_iff₀ h2pos]
        have hm := mul_le_mul_of_nonneg_right hlo hTpos.le
        have hmul : ((t : ℝ) / (T : ℝ)) * (2 ^ n : ℝ) * (T : ℝ) = (t : ℝ) * (2 ^ n : ℝ) := by
          field_simp
        linarith
      have h2 : (t : ℝ) - (s : ℝ) < (T : ℝ) / (2 ^ n : ℝ) := by
        have hm := mul_lt_mul_of_pos_right hhi hTpos
        have hmul : ((t : ℝ) / (T : ℝ)) * (2 ^ n : ℝ) * (T : ℝ) = (t : ℝ) * (2 ^ n : ℝ) := by
          field_simp
        have hlt2 : (t : ℝ) * (2 ^ n : ℝ) < ((k : ℝ) + 1) * (T : ℝ) := by linarith
        have hlt3 := (div_lt_div_iff_of_pos_right h2pos).mpr hlt2
        rw [mul_div_cancel_right₀ _ h2pos.ne'] at hlt3
        rw [hs_coe]
        have hsplit : ((k : ℝ) + 1) * (T : ℝ) / (2 ^ n : ℝ) =
            (k : ℝ) / (2 ^ n : ℝ) * (T : ℝ) + (T : ℝ) / (2 ^ n : ℝ) := by ring
        linarith
      constructor <;> linarith
    have hnorm_diff : dist ‖f s‖ ‖f t‖ < ε := hδ hs_mem hdist
    have hle_s : ‖f t‖ ≤ ‖f s‖ + ε := by
      rw [Real.dist_eq, abs_lt] at hnorm_diff; linarith
    have hs_le : ‖f s‖ ≤
        partialSups (fun j : ℕ ↦ ‖f (((j : ℝ≥0) / (2 ^ n : ℝ≥0)) * T)‖) (2 ^ n) := by
      rw [partialSups_apply]
      exact Finset.le_sup' (fun j : ℕ ↦ ‖f (((j : ℝ≥0) / (2 ^ n : ℝ≥0)) * T)‖)
        (Finset.mem_Iic.mpr (min_le_left _ _))
    linarith [hs_le.trans (le_ciSup hbdd_dy n)]

private lemma partialSups_dyadic_mono {E : Type*} [NormedAddCommGroup E] (T : ℝ≥0)
    (f : ℝ≥0 → E) :
    Monotone fun n : ℕ ↦
      partialSups (fun k : ℕ ↦ ‖f (((k : ℝ≥0) / (2 ^ n : ℝ≥0)) * T)‖) (2 ^ n) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [partialSups_apply, partialSups_apply]
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    have hk' : 2 * k ≤ 2 ^ (n + 1) := by
      rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Finset.mem_Iic.mp hk)
    have heq : (((2 * k : ℕ) : ℝ≥0) / (2 ^ (n + 1) : ℝ≥0)) * T =
        ((k : ℝ≥0) / (2 ^ n : ℝ≥0)) * T := by
      apply NNReal.eq; push_cast; field_simp; ring
    rw [← heq]
    exact Finset.le_sup' (fun j : ℕ ↦ ‖f (((j : ℝ≥0) / (2 ^ (n + 1) : ℝ≥0)) * T)‖)
      (Finset.mem_Iic.mpr hk')

/-- **Continuous-time Banach Doob $L^2$ maximal inequality**: if `M : ℝ≥0 → Ω → E` is a martingale
with continuous paths on `Iic T` and `MemLp (M T) 2 P`, then the running supremum norm on `Iic T`
belongs to `L^2(P)` with second moment at most `4 * ∫ ω, ‖M T ω‖ ^ 2 ∂P`. -/
theorem memLp_and_integral_sq_sSup_norm_Iic_le_of_martingale
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → E} (T : ℝ≥0)
    (hM : Martingale M ℱ P) (hcont : ∀ ω, ContinuousOn (fun t ↦ M t ω) (Iic T))
    (hMT : MemLp (M T) 2 P) :
    MemLp (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖M t ω‖) '' Iic T)) 2 P ∧
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖M t ω‖) '' Iic T)) ^ 2 ∂P ≤
        4 * ∫ ω, ‖M T ω‖ ^ 2 ∂P := by
  let S : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖M t ω‖) '' Iic T)
  let G : ℕ → Ω → ℝ := fun n ω ↦
    partialSups (fun k : ℕ ↦ ‖M (((k : ℝ≥0) / (2 ^ n : ℝ≥0)) * T) ω‖) (2 ^ n)
  have hG_nonneg (n : ℕ) (ω : Ω) : 0 ≤ G n ω := by
    dsimp only [G]; rw [partialSups_apply]
    exact (norm_nonneg _).trans
      (Finset.le_sup' (fun k : ℕ ↦ ‖M (((k : ℝ≥0) / (2 ^ n : ℝ≥0)) * T) ω‖)
        (Finset.mem_Iic.mpr (Nat.zero_le _)))
  have hG_mono : Monotone G := fun m n hmn ω ↦ partialSups_dyadic_mono T (fun t ↦ M t ω) hmn
  have hS_eq (ω : Ω) : S ω = ⨆ n : ℕ, G n ω := sSup_norm_Iic_eq_iSup_dyadic T (hcont ω)
  have hG_meas (n : ℕ) : Measurable (G n) := by
    have hrec : ∀ m : ℕ, Measurable
        (fun ω ↦ partialSups (fun k : ℕ ↦ ‖M (((k : ℝ≥0) / (2 ^ n : ℝ≥0)) * T) ω‖) m) := by
      intro m
      induction m with
      | zero =>
        simpa only [partialSups_zero] using
          ((hM.stronglyAdapted _).mono (ℱ.le _)).norm.measurable
      | succ m ih =>
        have heq : (fun ω ↦ partialSups
            (fun k : ℕ ↦ ‖M (((k : ℝ≥0) / (2 ^ n : ℝ≥0)) * T) ω‖) (m + 1)) =
          fun ω ↦ partialSups
            (fun k : ℕ ↦ ‖M (((k : ℝ≥0) / (2 ^ n : ℝ≥0)) * T) ω‖) m ⊔
            ‖M ((((m + 1 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0)) * T) ω‖ :=
          funext fun ω ↦ partialSups_succ _ m
        rw [heq]
        exact ih.sup ((hM.stronglyAdapted _).mono (ℱ.le _)).norm.measurable
    exact hrec (2 ^ n)
  have hS_meas : Measurable S := by
    have heq : S = fun ω ↦ ⨆ n : ℕ, G n ω := funext hS_eq
    rw [heq]; exact Measurable.iSup hG_meas
  have hG_bound (n : ℕ) : ∫ ω, (G n ω) ^ 2 ∂P ≤ 4 * ∫ ω, ‖M T ω‖ ^ 2 ∂P := by
    let τ : ℕ → ℝ≥0 := fun k ↦ ((min k (2 ^ n) : ℝ≥0) / (2 ^ n : ℝ≥0)) * T
    have hτ : Monotone τ := fun a b hab ↦ by
      have hmin : (min a (2 ^ n) : ℝ≥0) ≤ (min b (2 ^ n) : ℝ≥0) := by
        exact_mod_cast min_le_min_right (2 ^ n) hab
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmin zero_le) zero_le
    have hτ_top : τ (2 ^ n) = T := by apply NNReal.eq; dsimp only [τ]; simp
    have hMτ : Martingale (fun k ↦ M (τ k)) (sampledFiltration ℱ hτ) P :=
      ⟨fun k ↦ hM.stronglyAdapted (τ k), fun hij ↦ hM.condExp_ae_eq (hτ hij)⟩
    have hdoob := hMτ.integral_sq_partialSups_norm_le (2 ^ n) (hτ_top ▸ hMT)
    have hsup_eq (ω : Ω) : partialSups (fun (k : ℕ) ω ↦ ‖M (τ k) ω‖) (2 ^ n) ω = G n ω := by
      dsimp only [G]
      rw [Pi.partialSups_apply, partialSups_apply, partialSups_apply]
      refine Finset.sup'_congr Finset.nonempty_Iic rfl fun k hk ↦ ?_
      have hkle : (k : ℝ≥0) ≤ (2 ^ n : ℝ≥0) := by exact_mod_cast Finset.mem_Iic.mp hk
      simp [τ, min_eq_left hkle]
    simpa only [hsup_eq, hτ_top] using hdoob
  have hG_lint (n : ℕ) :
      ∫⁻ ω, ENNReal.ofReal ((G n ω) ^ 2) ∂P ≤ ENNReal.ofReal (4 * ∫ ω, ‖M T ω‖ ^ 2 ∂P) := by
    have hG_int : Integrable (fun ω ↦ (G n ω) ^ 2) P := by
      have hG_le (ω : Ω) : G n ω ≤ ∑ k ∈ Finset.Iic (2 ^ n : ℕ),
          ‖M (((k : ℝ≥0) / (2 ^ n : ℝ≥0)) * T) ω‖ := by
        dsimp only [G]; rw [partialSups_apply]
        exact Finset.sup'_le _ _ fun k hk ↦
          Finset.single_le_sum (f := fun j : ℕ ↦ ‖M (((j : ℝ≥0) / (2 ^ n : ℝ≥0)) * T) ω‖)
            (fun _ _ ↦ norm_nonneg _) hk
      have hsum_mem : MemLp (fun ω ↦ ∑ k ∈ Finset.Iic (2 ^ n : ℕ),
          ‖M (((k : ℝ≥0) / (2 ^ n : ℝ≥0)) * T) ω‖) 2 P :=
        memLp_finsetSum _ fun k hk ↦
          ((hMT.condExp (m := ℱ _) one_le_two).ae_eq
            (hM.condExp_ae_eq (dyadic_mul_le T (Finset.mem_Iic.mp hk)))).norm
      exact (hsum_mem.mono' (hG_meas n).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hG_nonneg n ω)]; exact hG_le ω)).integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hG_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hG_bound n)
  have hS_lint : ∫⁻ ω, ENNReal.ofReal ((S ω) ^ 2) ∂P ≤
      ENNReal.ofReal (4 * ∫ ω, ‖M T ω‖ ^ 2 ∂P) := by
    have hpt (ω : Ω) : ENNReal.ofReal ((S ω) ^ 2) = ⨆ n : ℕ, ENNReal.ofReal ((G n ω) ^ 2) := by
      have hbdd : BddAbove (range fun n ↦ G n ω) :=
        ⟨S ω, fun _ ⟨n, hn⟩ ↦ hn ▸ by
          have hbdd' : BddAbove ((fun t : ℝ≥0 ↦ ‖M t ω‖) '' Iic T) :=
            ((isCompact_Iic_nnreal T).image_of_continuousOn (hcont ω).norm).bddAbove
          dsimp only [G]; rw [partialSups_apply]
          exact Finset.sup'_le _ _ fun k hk ↦
            le_csSup hbdd' ⟨_, dyadic_mul_le T (Finset.mem_Iic.mp hk), rfl⟩⟩
      have htend : Tendsto (fun n ↦ G n ω) atTop (𝓝 (S ω)) := by
        rw [hS_eq ω]; exact tendsto_atTop_ciSup (fun a b hab ↦ hG_mono hab ω) hbdd
      have htend2 : Tendsto (fun n ↦ ENNReal.ofReal ((G n ω) ^ 2)) atTop
          (𝓝 (ENNReal.ofReal ((S ω) ^ 2))) :=
        (ENNReal.continuous_ofReal.comp (continuous_pow 2)).tendsto (S ω) |>.comp htend
      have hmono2 : Monotone fun n ↦ ENNReal.ofReal ((G n ω) ^ 2) := fun a b hab ↦
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hG_nonneg a ω) (hG_mono hab ω) 2)
      exact tendsto_nhds_unique htend2 (tendsto_atTop_iSup hmono2)
    simp_rw [hpt]
    have hl := lintegral_iSup (f := fun n ω ↦ ENNReal.ofReal ((G n ω) ^ 2)) (μ := P)
      (fun n ↦ ENNReal.continuous_ofReal.measurable.comp ((hG_meas n).pow_const 2))
      (fun a b hab ω ↦
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hG_nonneg a ω) (hG_mono hab ω) 2))
    rw [hl]
    exact iSup_le hG_lint
  have hS_sq_int : Integrable (fun ω ↦ (S ω) ^ 2) P := by
    refine ⟨(hS_meas.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    exact lt_of_le_of_lt hS_lint ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hS_meas.aestronglyMeasurable).mpr hS_sq_int, ?_⟩
  have h1 : ENNReal.ofReal (∫ ω, (S ω) ^ 2 ∂P) ≤ ENNReal.ofReal (4 * ∫ ω, ‖M T ω‖ ^ 2 ∂P) := by
    rwa [ofReal_integral_eq_lintegral_ofReal hS_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))).mp h1

end CountableAndDoob

/-! ### Hilbert–Schmidt inequalities, grid merging, and elementary martingales -/

section ElemMergeAndMartingale

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Triangle inequality for the Hilbert–Schmidt norm of Hilbert–Schmidt operators. -/
theorem hilbertSchmidtNorm_add_le (e : HilbertBasis κ ℝ U)
    {S T : U →L[ℝ] H} (hS : S.IsHilbertSchmidt) (hT : T.IsHilbertSchmidt) :
    (S + T).hilbertSchmidtNorm ≤ S.hilbertSchmidtNorm + T.hilbertSchmidtNorm := by
  let _ := ‹CompleteSpace H›
  have hsq : (S + T).hilbertSchmidtNorm ^ 2 ≤
      (S.hilbertSchmidtNorm + T.hilbertSchmidtNorm) ^ 2 := by
    rw [← (hS.add hT).tsum_norm_sq_apply e, add_sq,
      ← hS.tsum_norm_sq_apply e, ← hT.tsum_norm_sq_apply e]
    have hpt (k : κ) : ‖(S + T) (e k)‖ ^ 2 ≤
        ‖S (e k)‖ ^ 2 + 2 * (‖S (e k)‖ * ‖T (e k)‖) + ‖T (e k)‖ ^ 2 := by
      simp only [add_apply]
      have := norm_add_le (S (e k)) (T (e k))
      nlinarith [norm_nonneg (S (e k) + T (e k))]
    have hsum_mul : Summable fun k ↦ ‖S (e k)‖ * ‖T (e k)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun k ↦ by nlinarith [sq_nonneg (‖S (e k)‖ - ‖T (e k)‖)])
        ((hS.summable_norm_sq_apply e).add (hT.summable_norm_sq_apply e))
    have hcs : (∑' k, ‖S (e k)‖ * ‖T (e k)‖) ≤ S.hilbertSchmidtNorm * T.hilbertSchmidtNorm := by
      refine hsum_mul.tsum_le_of_sum_le fun F ↦ ?_
      have hfin := Finset.sum_mul_sq_le_sq_mul_sq F (fun k ↦ ‖S (e k)‖) (fun k ↦ ‖T (e k)‖)
      have hleS : ∑ k ∈ F, ‖S (e k)‖ ^ 2 ≤ S.hilbertSchmidtNorm ^ 2 := by
        rw [← hS.tsum_norm_sq_apply e]
        exact (hS.summable_norm_sq_apply e).sum_le_tsum F (fun _ _ ↦ sq_nonneg _)
      have hleT : ∑ k ∈ F, ‖T (e k)‖ ^ 2 ≤ T.hilbertSchmidtNorm ^ 2 := by
        rw [← hT.tsum_norm_sq_apply e]
        exact (hT.summable_norm_sq_apply e).sum_le_tsum F (fun _ _ ↦ sq_nonneg _)
      have hsq_le : (∑ k ∈ F, ‖S (e k)‖ * ‖T (e k)‖) ^ 2 ≤
          (S.hilbertSchmidtNorm * T.hilbertSchmidtNorm) ^ 2 := by
        rw [mul_pow]
        exact hfin.trans (mul_le_mul hleS hleT
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))
      have hnn1 : 0 ≤ ∑ k ∈ F, ‖S (e k)‖ * ‖T (e k)‖ :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hnn2 : 0 ≤ S.hilbertSchmidtNorm * T.hilbertSchmidtNorm :=
        mul_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg S)
          (ContinuousLinearMap.hilbertSchmidtNorm_nonneg T)
      nlinarith
    have hsum_le := Summable.tsum_le_tsum hpt ((hS.add hT).summable_norm_sq_apply e)
      (((hS.summable_norm_sq_apply e).add (hsum_mul.mul_left 2)).add
        (hT.summable_norm_sq_apply e))
    rw [((hS.summable_norm_sq_apply e).add (hsum_mul.mul_left 2)).tsum_add
      (hT.summable_norm_sq_apply e),
      (hS.summable_norm_sq_apply e).tsum_add (hsum_mul.mul_left 2), tsum_mul_left] at hsum_le
    linarith
  nlinarith [ContinuousLinearMap.hilbertSchmidtNorm_nonneg (S + T),
    ContinuousLinearMap.hilbertSchmidtNorm_nonneg S,
    ContinuousLinearMap.hilbertSchmidtNorm_nonneg T]

/-- Quadratic triangle inequality for the Hilbert–Schmidt norm of a sum. -/
theorem hilbertSchmidtNorm_add_sq_le (e : HilbertBasis κ ℝ U)
    {S T : U →L[ℝ] H} (hS : S.IsHilbertSchmidt) (hT : T.IsHilbertSchmidt) :
    (S + T).hilbertSchmidtNorm ^ 2 ≤
      2 * S.hilbertSchmidtNorm ^ 2 + 2 * T.hilbertSchmidtNorm ^ 2 := by
  have htri := hilbertSchmidtNorm_add_le e hS hT
  nlinarith [sq_nonneg (S.hilbertSchmidtNorm - T.hilbertSchmidtNorm),
    ContinuousLinearMap.hilbertSchmidtNorm_nonneg (S + T)]

/-- Quadratic triangle inequality for the Hilbert–Schmidt norm of a difference. -/
theorem hilbertSchmidtNorm_sub_sq_le (e : HilbertBasis κ ℝ U)
    {S T : U →L[ℝ] H} (hS : S.IsHilbertSchmidt) (hT : T.IsHilbertSchmidt) :
    (S - T).hilbertSchmidtNorm ^ 2 ≤
      2 * S.hilbertSchmidtNorm ^ 2 + 2 * T.hilbertSchmidtNorm ^ 2 := by
  have hneg : (-T).hilbertSchmidtNorm = T.hilbertSchmidtNorm := by
    rw [← neg_one_smul ℝ T, ContinuousLinearMap.hilbertSchmidtNorm_smul]; simp
  simpa [sub_eq_add_neg, hneg] using hilbertSchmidtNorm_add_sq_le e hS hT.neg

omit [CompleteSpace U] [CompleteSpace H] in
/-- Evaluation of a finite-rank operator `∑ k ∈ F, ⟪e k, ·⟫ • v k` on `e j` for `j ∈ F`. -/
theorem finiteRank_apply_of_mem {F : Finset κ} (e : HilbertBasis κ ℝ U) (v : κ → H)
    {j : κ} (hj : j ∈ F) :
    (∑ k ∈ F, (innerSL ℝ (e k)).smulRight (v k)) (e j) = v j := by
  classical
  simp only [FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have horth (k : κ) : ⟪e k, e j⟫_ℝ = if k = j then 1 else 0 :=
    orthonormal_iff_ite.mp e.orthonormal k j
  simp_rw [horth]
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (fun h ↦ absurd hj h)]
  simp

omit [CompleteSpace U] [CompleteSpace H] in
/-- Evaluation of a finite-rank operator `∑ k ∈ F, ⟪e k, ·⟫ • v k` on `e j` for `j ∉ F`. -/
theorem finiteRank_apply_of_notMem {F : Finset κ} (e : HilbertBasis κ ℝ U) (v : κ → H)
    {j : κ} (hj : j ∉ F) :
    (∑ k ∈ F, (innerSL ℝ (e k)).smulRight (v k)) (e j) = 0 := by
  classical
  simp only [FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have horth (k : κ) : ⟪e k, e j⟫_ℝ = if k = j then 1 else 0 :=
    orthonormal_iff_ite.mp e.orthonormal k j
  simp_rw [horth]
  exact Finset.sum_eq_zero fun k hk ↦ by simp [show k ≠ j from fun h ↦ hj (h ▸ hk)]

/-- Every finite-rank operator `∑ k ∈ F, ⟪e k, ·⟫ • v k` is Hilbert–Schmidt. -/
theorem finiteRank_isHilbertSchmidt (e : HilbertBasis κ ℝ U) (F : Finset κ) (v : κ → H) :
    (∑ k ∈ F, (innerSL ℝ (e k)).smulRight (v k)).IsHilbertSchmidt := by
  let _ := ‹CompleteSpace H›
  classical
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ e,
    ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have htsum : (∑' j : κ, ‖(∑ k ∈ F, (innerSL ℝ (e k)).smulRight (v k)) (e j)‖ₑ ^ 2) =
      ∑ j ∈ F, ‖v j‖ₑ ^ 2 := by
    rw [tsum_eq_sum (s := F) fun j hj ↦ by simp [finiteRank_apply_of_notMem e v hj]]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [finiteRank_apply_of_mem e v hj]
  rw [htsum]
  exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.pow_ne_top eNorm_ne_top

/-- Every `hsStepApprox` evaluation is a Hilbert–Schmidt operator. -/
theorem hsStepApprox_isHilbertSchmidt (e : HilbertBasis κ ℝ U) (F : Finset κ)
    (τ : ℕ → ℝ≥0) (Ψ : ℕ → Ω → (U →L[ℝ] H)) (n : ℕ) (s : ℝ) (ω : Ω) :
    (hsStepApprox e F τ Ψ n s ω).IsHilbertSchmidt := by
  rw [hsStepApprox_def]
  refine ContinuousLinearMap.IsHilbertSchmidt.finset_sum fun i _ ↦ ?_
  by_cases hs : s ∈ Ioc (τ i : ℝ) (τ (i + 1) : ℝ)
  · rw [Set.indicator_of_mem hs]; exact finiteRank_isHilbertSchmidt e F _
  · rw [Set.indicator_of_notMem hs]; exact ContinuousLinearMap.isHilbertSchmidt_zero

/-- The squared Hilbert–Schmidt norm of a strongly progressive Hilbert–Schmidt integrand on `[0, T]`
is strongly progressive on `[0, T]`. -/
theorem isStronglyProgressiveOn_hilbertSchmidtNorm_sq [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} (e : HilbertBasis κ ℝ U) {T : ℝ≥0}
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} (hΦ_prog : IsStronglyProgressiveOn ℱ T Φ)
    (hΦ_hs : ∀ t ≤ T, ∀ ω, (Φ t ω).IsHilbertSchmidt) :
    IsStronglyProgressiveOn ℱ T (fun t ω ↦ (Φ t ω).hilbertSchmidtNorm ^ 2) := by
  let _ := ‹CompleteSpace H›
  classical
  have _ : Countable κ := countable_of_hBasis e
  intro t ht
  by_cases hne : Nonempty κ
  · obtain ⟨f, hf⟩ := exists_surjective_nat κ
    let G : ℕ → Finset κ := fun m ↦ (Finset.range m).image f
    let m : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
    have hsum (k : ℕ) : StronglyMeasurable[m]
        (fun p : Iic t × Ω ↦ ∑ j ∈ G k, ‖Φ p.1 p.2 (e j)‖ ^ 2) :=
      Finset.stronglyMeasurable_fun_sum (G k) fun j _ ↦
        ((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable
          ((ContinuousLinearMap.apply ℝ H (e j)).continuous.comp_stronglyMeasurable (hΦ_prog t ht))
    refine @stronglyMeasurable_of_tendsto (Iic t × Ω) ℝ ℕ m _ _ atTop _ _
      (fun k p ↦ ∑ j ∈ G k, ‖Φ p.1 p.2 (e j)‖ ^ 2) _ hsum ?_
    rw [tendsto_pi_nhds]
    intro p
    have hhs := hΦ_hs p.1 (p.1.property.trans ht) p.2
    dsimp only; rw [← hhs.tsum_norm_sq_apply e]
    refine (hhs.summable_norm_sq_apply e).hasSum.comp (tendsto_atTop_atTop.mpr fun F' ↦ ?_)
    choose g hg using fun j : κ ↦ hf j
    refine ⟨(F'.image g).sup id + 1, fun n hn j hj ↦
      Finset.mem_image.mpr ⟨g j, Finset.mem_range.mpr (by
        have hle := Finset.le_sup (f := id) (Finset.mem_image_of_mem g hj)
        simp only [id] at hle; omega), hg j⟩⟩
  · have _ : IsEmpty κ := not_nonempty_iff.mp hne
    have h0 : (fun p : Iic t × Ω ↦ (Φ p.1 p.2).hilbertSchmidtNorm ^ 2) = fun _ ↦ 0 := by
      ext p
      rw [← (hΦ_hs p.1 (p.1.property.trans ht) p.2).tsum_norm_sq_apply e, tsum_empty]
    rw [h0]; exact stronglyMeasurable_const

omit [CompleteSpace U] [CompleteSpace H] in
/-- Evaluation of `hsStepApprox` on basis vectors outside the finite mode set `F` vanishes. -/
theorem hsStepApprox_apply_of_notMem (e : HilbertBasis κ ℝ U) (F : Finset κ)
    (τ : ℕ → ℝ≥0) (Ψ : ℕ → Ω → (U →L[ℝ] H)) (n : ℕ) (s : ℝ) (ω : Ω) {j : κ} (hj : j ∉ F) :
    hsStepApprox e F τ Ψ n s ω (e j) = 0 := by
  rw [hsStepApprox_def, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hmem : s ∈ Ioc (τ i : ℝ) (τ (i + 1) : ℝ)
  · rw [Set.indicator_of_mem hmem, finiteRank_apply_of_notMem e _ hj]
  · rw [Set.indicator_of_notMem hmem]; simp

/-- The squared Hilbert–Schmidt norm of `hsStepApprox` is integrable on `[0, t]` for every `ω`. -/
theorem integrableOn_hilbertSchmidtNorm_sq_hsStepApprox (e : HilbertBasis κ ℝ U)
    (F : Finset κ) (τ : ℕ → ℝ≥0) (Ψ : ℕ → Ω → (U →L[ℝ] H)) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    IntegrableOn (fun s : ℝ ↦ (hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2)
      (Icc (0 : ℝ) t) volume := by
  have heq (s : ℝ) : (hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2 =
      ∑ k ∈ F, ‖hsStepApprox e F τ Ψ n s ω (e k)‖ ^ 2 := by
    rw [← (hsStepApprox_isHilbertSchmidt e F τ Ψ n s ω).tsum_norm_sq_apply e,
      tsum_eq_sum (s := F) fun j hj ↦ by simp [hsStepApprox_apply_of_notMem e F τ Ψ n s ω hj]]
  simp_rw [heq]
  refine integrable_finsetSum F fun k hk ↦ ?_
  have hsm : StronglyMeasurable (fun s : ℝ ↦ ‖hsStepApprox e F τ Ψ n s ω (e k)‖ ^ 2) := by
    have h1 : StronglyMeasurable (fun s : ℝ ↦ hsStepApprox e F τ Ψ n s ω) := by
      simp_rw [hsStepApprox_def]
      exact Finset.stronglyMeasurable_fun_sum _ fun _ _ ↦
        stronglyMeasurable_const.indicator measurableSet_Ioc
    exact (((continuous_pow 2).comp continuous_norm).comp
      (ContinuousLinearMap.apply ℝ H (e k)).continuous).comp_stronglyMeasurable h1
  refine (integrableOn_const (C := (∑ i ∈ Finset.range n, ‖Ψ i ω (e k)‖) ^ 2)
    (hs := measure_Icc_lt_top.ne)).mono' hsm.aestronglyMeasurable.restrict
    (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [hsStepApprox_def, FunLike.coe_sum, Finset.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  by_cases hmem : s ∈ Ioc (τ i : ℝ) (τ (i + 1) : ℝ)
  · rw [Set.indicator_of_mem hmem, finiteRank_apply_of_mem e _ hk]
  · rw [Set.indicator_of_notMem hmem]; simp

omit [CompleteSpace U] in
/-- Truncating an elementary cylindrical integral at `t` preserves `MemLp · 2 P` and zero mean. -/
theorem IsCylindricalPreBrownian.memLp_and_integral_cylindricalElemIntegral_min
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsCylindricalPreBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (t : ℝ≥0)
    {n : ℕ} {F : Finset κ} {τ : ℕ → ℝ≥0} (hτ : MonotoneOn τ (Iic n))
    {Ψ : ℕ → Ω → (U →L[ℝ] H)}
    (hΨm : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Ψ i ω (e k)))
    (hΨ₂ : ∀ i < n, ∀ k ∈ F, MemLp (fun ω ↦ Ψ i ω (e k)) 2 P) :
    MemLp (cylindricalElemIntegral e β (fun i ↦ min (τ i) t) Ψ F n) 2 P ∧
      ∫ ω, cylindricalElemIntegral e β (fun i ↦ min (τ i) t) Ψ F n ω ∂P = 0 := by
  let τ' (i : ℕ) : ℝ≥0 := min (τ i) t
  let Ψ' (i : ℕ) (ω : Ω) : U →L[ℝ] H := if τ i ≤ t then Ψ i ω else 0
  have hτ' : MonotoneOn τ' (Iic n) := fun a ha b hb hab ↦ min_le_min_right t (hτ ha hb hab)
  have hΨ'm (i : ℕ) (hi : i < n) (k : κ) (hk : k ∈ F) :
      StronglyMeasurable[ℱ (τ' i)] (fun ω ↦ Ψ' i ω (e k)) := by
    by_cases hle : τ i ≤ t
    · rw [show τ' i = τ i from min_eq_left hle]; simpa [Ψ', hle] using hΨm i hi k hk
    · have h0 : (fun ω ↦ Ψ' i ω (e k)) = 0 := by ext ω; simp [Ψ', hle]
      rw [h0]; exact stronglyMeasurable_zero
  have hΨ'₂ (i : ℕ) (hi : i < n) (k : κ) (hk : k ∈ F) : MemLp (fun ω ↦ Ψ' i ω (e k)) 2 P := by
    by_cases hle : τ i ≤ t
    · simpa [Ψ', hle] using hΨ₂ i hi k hk
    · simp [Ψ', hle]
  have heq : cylindricalElemIntegral e β (fun i ↦ min (τ i) t) Ψ F n =
      cylindricalElemIntegral e β τ' Ψ' F n := by
    ext ω; simp only [cylindricalElemIntegral_apply]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hle : τ i ≤ t
    · simp [Ψ', τ', hle]
    · have hgt : t ≤ τ i := le_of_not_ge hle
      have hi' := Finset.mem_range.mp hi
      have hgt1 : t ≤ τ (i + 1) :=
        hgt.trans (hτ (mem_Iic.mpr hi'.le) (mem_Iic.mpr (Nat.succ_le_of_lt hi')) (Nat.le_succ i))
      simp [τ', min_eq_right hgt, min_eq_right hgt1]
  rw [heq]
  exact ⟨hβ.memLp_cylindricalElemIntegral e hτ' hΨ'm hΨ'₂,
    hβ.integral_cylindricalElemIntegral_eq_zero e hτ' hΨ'm hΨ'₂⟩

omit [CompleteSpace U] [CompleteSpace H] in
/-- Refining an elementary cylindrical integrand onto a finer strictly monotone grid `σ` and
larger finite mode set `F'` preserves both `cylindricalElemIntegral` and `hsStepApprox`. -/
theorem refine_elem_grid {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : κ → ℝ≥0 → Ω → ℝ} (e : HilbertBasis κ ℝ U)
    {n : ℕ} {F F' : Finset κ} (hFF' : F ⊆ F')
    {τ : ℕ → ℝ≥0} (hτ : MonotoneOn τ (Iic n))
    {Ψ : ℕ → Ω → (U →L[ℝ] H)}
    (hΨm : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Ψ i ω (e k)))
    (hΨ₂ : ∀ i < n, ∀ k ∈ F, MemLp (fun ω ↦ Ψ i ω (e k)) 2 P)
    {m : ℕ} {σ : ℕ → ℝ≥0} (hσ : StrictMonoOn σ (Iic m))
    (hsub : ∀ i ≤ n, ∃ j ≤ m, σ j = τ i) :
    ∃ Ψ' : ℕ → Ω → (U →L[ℝ] H),
      (∀ j < m, ∀ k ∈ F', StronglyMeasurable[ℱ (σ j)] (fun ω ↦ Ψ' j ω (e k))) ∧
      (∀ j < m, ∀ k ∈ F', MemLp (fun ω ↦ Ψ' j ω (e k)) 2 P) ∧
      (∀ t ω, cylindricalElemIntegral e β (fun j ↦ min (σ j) t) Ψ' F' m ω =
        cylindricalElemIntegral e β (fun i ↦ min (τ i) t) Ψ F n ω) ∧
      (∀ s ω, hsStepApprox e F' σ Ψ' m s ω = hsStepApprox e F τ Ψ n s ω) := by
  classical
  let proj (T : U →L[ℝ] H) : U →L[ℝ] H := ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (T (e k))
  let Ψ' : ℕ → Ω → (U →L[ℝ] H) := fun j ω ↦
    ∑ i ∈ Finset.range n,
      if τ i ≤ σ j ∧ σ (j + 1) ≤ τ (i + 1) then proj (Ψ i ω) else 0
  have hΨ'_eval (j : ℕ) (ω : Ω) (k : κ) :
      Ψ' j ω (e k) = if k ∈ F then
        ∑ i ∈ Finset.range n, if τ i ≤ σ j ∧ σ (j + 1) ≤ τ (i + 1) then Ψ i ω (e k) else 0
      else 0 := by
    simp only [Ψ', FunLike.coe_sum, Finset.sum_apply]
    by_cases hk : k ∈ F
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp [proj, finiteRank_apply_of_mem e _ hk]
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs <;> simp [proj, finiteRank_apply_of_notMem e _ hk]
  have hidx (i : ℕ) (hi : i < n) :
      ∃ a b, a ≤ b ∧ b ≤ m ∧ σ a = τ i ∧ σ b = τ (i + 1) ∧
        ∀ j < m, (τ i ≤ σ j ∧ σ (j + 1) ≤ τ (i + 1)) ↔ a ≤ j ∧ j < b := by
    obtain ⟨a, ha, hσa⟩ := hsub i hi.le
    obtain ⟨b, hb, hσb⟩ := hsub (i + 1) (Nat.succ_le_of_lt hi)
    have hτle : τ i ≤ τ (i + 1) :=
      hτ (mem_Iic.mpr hi.le) (mem_Iic.mpr (Nat.succ_le_of_lt hi)) (Nat.le_succ i)
    have hab : a ≤ b := by
      by_contra hba
      have := hσ (mem_Iic.mpr hb) (mem_Iic.mpr ha) (Nat.lt_of_not_ge hba)
      rw [hσb, hσa] at this; exact not_lt_of_ge hτle this
    refine ⟨a, b, hab, hb, hσa, hσb,
      fun j hj ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩⟩
    · by_contra hja
      have := hσ (mem_Iic.mpr hj.le) (mem_Iic.mpr ha) (Nat.lt_of_not_ge hja)
      rw [hσa] at this; exact not_lt_of_ge h1 this
    · by_contra hbj
      have := hσ (mem_Iic.mpr hb) (mem_Iic.mpr (Nat.succ_le_of_lt hj))
        (Nat.lt_succ_of_le (Nat.le_of_not_lt hbj))
      rw [hσb] at this; exact not_lt_of_ge h2 this
    · rw [← hσa]; exact hσ.monotoneOn (mem_Iic.mpr ha) (mem_Iic.mpr hj.le) h1
    · rw [← hσb]; exact hσ.monotoneOn (mem_Iic.mpr (Nat.succ_le_of_lt hj)) (mem_Iic.mpr hb)
        (Nat.succ_le_of_lt h2)
  refine ⟨Ψ', ?_, ?_, ?_, ?_⟩
  · intro j _ k _
    have hfun : (fun ω ↦ Ψ' j ω (e k)) = fun ω ↦ if k ∈ F then
        ∑ i ∈ Finset.range n, if τ i ≤ σ j ∧ σ (j + 1) ≤ τ (i + 1) then Ψ i ω (e k) else 0
      else 0 := funext fun ω ↦ hΨ'_eval j ω k
    rw [hfun]
    by_cases hk : k ∈ F
    · simp only [hk, ↓reduceIte]
      refine Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ ?_
      by_cases hcond : τ i ≤ σ j ∧ σ (j + 1) ≤ τ (i + 1)
      · simp only [hcond]
        exact (hΨm i (Finset.mem_range.mp hi) k hk).mono (ℱ.mono hcond.1)
      · simp only [hcond, ↓reduceIte]; exact stronglyMeasurable_zero
    · simp only [hk, ↓reduceIte]; exact stronglyMeasurable_zero
  · intro j _ k _
    have hfun : (fun ω ↦ Ψ' j ω (e k)) = fun ω ↦ if k ∈ F then
        ∑ i ∈ Finset.range n, if τ i ≤ σ j ∧ σ (j + 1) ≤ τ (i + 1) then Ψ i ω (e k) else 0
      else 0 := funext fun ω ↦ hΨ'_eval j ω k
    rw [hfun]
    by_cases hk : k ∈ F
    · simp only [hk, ↓reduceIte]
      refine memLp_finsetSum _ fun i hi ↦ ?_
      split_ifs
      · exact hΨ₂ i (Finset.mem_range.mp hi) k hk
      · exact MemLp.zero
    · simp only [hk, ↓reduceIte]; exact MemLp.zero
  · intro t ω
    simp only [cylindricalElemIntegral_apply]
    have hswap :
        ∑ j ∈ Finset.range m, ∑ k ∈ F',
          (β k (min (σ (j + 1)) t) ω - β k (min (σ j) t) ω) • Ψ' j ω (e k) =
        ∑ j ∈ Finset.range m, ∑ k ∈ F,
          (β k (min (σ (j + 1)) t) ω - β k (min (σ j) t) ω) •
            ∑ i ∈ Finset.range n,
              if τ i ≤ σ j ∧ σ (j + 1) ≤ τ (i + 1) then Ψ i ω (e k) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_subset hFF' fun k _ hk ↦ by simp [hΨ'_eval j ω k, hk]]
      refine Finset.sum_congr rfl fun k hk ↦ by rw [hΨ'_eval j ω k]; simp [hk]
    rw [hswap]
    simp_rw [Finset.smul_sum, Finset.sum_comm (s := Finset.range m) (t := F),
      Finset.sum_comm (s := Finset.range m) (t := Finset.range n),
      Finset.sum_comm (s := F) (t := Finset.range n)]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    obtain ⟨a, b, hab, hbm, hσa, hσb, hiff⟩ := hidx i (Finset.mem_range.mp hi)
    have hterm : ∑ j ∈ Finset.range m,
        (β k (min (σ (j + 1)) t) ω - β k (min (σ j) t) ω) •
          (if τ i ≤ σ j ∧ σ (j + 1) ≤ τ (i + 1) then Ψ i ω (e k) else 0) =
        ∑ j ∈ Finset.Ico a b,
          (β k (min (σ (j + 1)) t) ω - β k (min (σ j) t) ω) • Ψ i ω (e k) := by
      have hsub_ico : Finset.Ico a b ⊆ Finset.range m := fun j hj ↦
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hbm)
      rw [← Finset.sum_subset hsub_ico fun j hj hnot ↦ by
        have hnc : ¬ (τ i ≤ σ j ∧ σ (j + 1) ≤ τ (i + 1)) := fun hc ↦
          hnot (Finset.mem_Ico.mpr ((hiff j (Finset.mem_range.mp hj)).mp hc))
        simp [hnc]]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_Ico.mp hj
      have hcond := (hiff j (lt_of_lt_of_le hj'.2 hbm)).mpr hj'
      simp [hcond]
    rw [hterm, ← Finset.sum_smul, Finset.sum_Ico_sub (fun j ↦ β k (min (σ j) t) ω) hab, hσa, hσb]
  · intro s ω
    simp only [hsStepApprox_def]
    have hproj_eq (j : ℕ) :
        ∑ k ∈ F', (innerSL ℝ (e k)).smulRight (Ψ' j ω (e k)) =
          ∑ i ∈ Finset.range n,
            if τ i ≤ σ j ∧ σ (j + 1) ≤ τ (i + 1) then proj (Ψ i ω) else 0 := by
      ext u
      simp only [FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      rw [← Finset.sum_subset hFF' fun k _ hk ↦ by simp [hΨ'_eval j ω k, hk]]
      have h1 : ∑ k ∈ F, ⟪e k, u⟫_ℝ • Ψ' j ω (e k) =
          ∑ k ∈ F, ⟪e k, u⟫_ℝ • ∑ i ∈ Finset.range n,
            if τ i ≤ σ j ∧ σ (j + 1) ≤ τ (i + 1) then Ψ i ω (e k) else 0 :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hΨ'_eval j ω k]; simp [hk]
      rw [h1]
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp [proj]
    simp_rw [hproj_eq]
    have hswap : ∑ j ∈ Finset.range m,
        (Ioc (σ j : ℝ) (σ (j + 1) : ℝ)).indicator
          (fun _ ↦ ∑ i ∈ Finset.range n,
            if τ i ≤ σ j ∧ σ (j + 1) ≤ τ (i + 1) then proj (Ψ i ω) else 0) s =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
          (Ioc (σ j : ℝ) (σ (j + 1) : ℝ)).indicator
            (fun _ ↦ if τ i ≤ σ j ∧ σ (j + 1) ≤ τ (i + 1) then proj (Ψ i ω) else 0) s := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hs : s ∈ Ioc (σ j : ℝ) (σ (j + 1) : ℝ) <;> simp [hs]
    rw [hswap]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨a, b, hab, hbm, hσa, hσb, hiff⟩ := hidx i (Finset.mem_range.mp hi)
    have hterm : ∑ j ∈ Finset.range m,
        (Ioc (σ j : ℝ) (σ (j + 1) : ℝ)).indicator
          (fun _ ↦ if τ i ≤ σ j ∧ σ (j + 1) ≤ τ (i + 1) then proj (Ψ i ω) else 0) s =
        ∑ j ∈ Finset.Ico a b,
          (Ioc (σ j : ℝ) (σ (j + 1) : ℝ)).indicator (fun _ ↦ proj (Ψ i ω)) s := by
      have hsub_ico : Finset.Ico a b ⊆ Finset.range m := fun j hj ↦
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hbm)
      rw [← Finset.sum_subset hsub_ico fun j hj hnot ↦ by
        have hnc : ¬ (τ i ≤ σ j ∧ σ (j + 1) ≤ τ (i + 1)) := fun hc ↦
          hnot (Finset.mem_Ico.mpr ((hiff j (Finset.mem_range.mp hj)).mp hc))
        simp [hnc]]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_Ico.mp hj
      have hcond := (hiff j (lt_of_lt_of_le hj'.2 hbm)).mpr hj'
      simp [hcond]
    rw [hterm]
    have hpart (b' : ℕ) (hb' : a ≤ b') (hb'm : b' ≤ m) :
        ∑ j ∈ Finset.Ico a b',
            (Ioc (σ j : ℝ) (σ (j + 1) : ℝ)).indicator (fun _ ↦ proj (Ψ i ω)) s =
          (Ioc (σ a : ℝ) (σ b' : ℝ)).indicator (fun _ ↦ proj (Ψ i ω)) s := by
      induction b', hb' using Nat.le_induction with
      | base => simp
      | succ k hak ih =>
        rw [Finset.sum_Ico_succ_top hak, ih (Nat.le_of_succ_le hb'm)]
        have hle1 : (σ a : ℝ) ≤ (σ k : ℝ) :=
          NNReal.coe_le_coe.mpr (hσ.monotoneOn (mem_Iic.mpr (hak.trans (Nat.le_of_succ_le hb'm)))
            (mem_Iic.mpr (Nat.le_of_succ_le hb'm)) hak)
        have hle2 : (σ k : ℝ) ≤ (σ (k + 1) : ℝ) :=
          NNReal.coe_le_coe.mpr (hσ.monotoneOn (mem_Iic.mpr (Nat.le_of_succ_le hb'm))
            (mem_Iic.mpr hb'm) (Nat.le_succ k))
        by_cases h1 : s ∈ Ioc (σ a : ℝ) (σ k : ℝ)
        · have h2 : s ∉ Ioc (σ k : ℝ) (σ (k + 1) : ℝ) := fun hs ↦ not_lt_of_ge h1.2 hs.1
          have h3 : s ∈ Ioc (σ a : ℝ) (σ (k + 1) : ℝ) := ⟨h1.1, h1.2.trans hle2⟩
          simp [h1, h2, h3]
        · by_cases h2 : s ∈ Ioc (σ k : ℝ) (σ (k + 1) : ℝ)
          · have h3 : s ∈ Ioc (σ a : ℝ) (σ (k + 1) : ℝ) := ⟨hle1.trans_lt h2.1, h2.2⟩
            simp [h1, h2, h3]
          · have h3 : s ∉ Ioc (σ a : ℝ) (σ (k + 1) : ℝ) := fun hs ↦ by
              rcases le_or_gt s (σ k : ℝ) with hsk | hsk
              · exact h1 ⟨hs.1, hsk⟩
              · exact h2 ⟨hsk, hs.2⟩
            simp [h1, h2, h3]
    rw [hpart b hab hbm, hσa, hσb]

/-- Any two finite `ℝ≥0`-valued grids admit a common strictly monotone merged refinement. -/
theorem exists_merged_grid {n₁ n₂ : ℕ} (τ₁ τ₂ : ℕ → ℝ≥0) :
    ∃ (m : ℕ) (σ : ℕ → ℝ≥0), StrictMonoOn σ (Iic m) ∧
      (∀ i ≤ n₁, ∃ j ≤ m, σ j = τ₁ i) ∧ (∀ i ≤ n₂, ∃ j ≤ m, σ j = τ₂ i) := by
  classical
  let S : Finset ℝ≥0 := (Finset.Iic n₁).image τ₁ ∪ (Finset.Iic n₂).image τ₂
  have hSne : S.Nonempty := ⟨τ₁ 0, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp))⟩
  have hpos : 0 < S.card := Finset.card_pos.mpr hSne
  let emb : Fin S.card ↪o ℝ≥0 := S.orderEmbOfFin rfl
  let m : ℕ := S.card - 1
  let σ : ℕ → ℝ≥0 := fun j ↦ if hj : j < S.card then emb ⟨j, hj⟩ else 0
  have hj_lt {j : ℕ} (hj : j ≤ m) : j < S.card := by omega
  have hmem (x : ℝ≥0) (hx : x ∈ S) : ∃ j ≤ m, σ j = x := by
    have hr : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨⟨j, hj⟩, hjeq⟩ := hr
    exact ⟨j, by omega, by simp [σ, hj, hjeq]⟩
  refine ⟨m, σ, fun a ha b hb hab ↦ ?_,
    fun i hi ↦ hmem (τ₁ i)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_Iic.mpr hi))),
    fun i hi ↦ hmem (τ₂ i)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Iic.mpr hi)))⟩
  have ha' : a < S.card := hj_lt (mem_Iic.mp ha)
  have hb' : b < S.card := hj_lt (mem_Iic.mp hb)
  simp only [σ, ha', hb', ↓reduceDIte]
  exact emb.strictMono (Fin.mk_lt_mk.mpr hab)

/-- The difference of two `hsStepApprox` integrands can be rewritten as a single `hsStepApprox`
on a common strictly monotone merged grid, so its integrated squared HS norm is `P`-integrable. -/
theorem integrable_hsStepApprox_sub_sq {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (e : HilbertBasis κ ℝ U) (t : ℝ≥0)
    {n₁ n₂ : ℕ} {F₁ F₂ : Finset κ} {τ₁ τ₂ : ℕ → ℝ≥0}
    (hτ₁ : MonotoneOn τ₁ (Iic n₁)) (hτ₂ : MonotoneOn τ₂ (Iic n₂))
    {Ψ₁ Ψ₂ : ℕ → Ω → (U →L[ℝ] H)}
    (hΨ₁m : ∀ i < n₁, ∀ k ∈ F₁, StronglyMeasurable[ℱ (τ₁ i)] (fun ω ↦ Ψ₁ i ω (e k)))
    (hΨ₁₂ : ∀ i < n₁, ∀ k ∈ F₁, MemLp (fun ω ↦ Ψ₁ i ω (e k)) 2 P)
    (hΨ₂m : ∀ i < n₂, ∀ k ∈ F₂, StronglyMeasurable[ℱ (τ₂ i)] (fun ω ↦ Ψ₂ i ω (e k)))
    (hΨ₂₂ : ∀ i < n₂, ∀ k ∈ F₂, MemLp (fun ω ↦ Ψ₂ i ω (e k)) 2 P) :
    Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) t,
      (hsStepApprox e F₁ τ₁ Ψ₁ n₁ s ω -
        hsStepApprox e F₂ τ₂ Ψ₂ n₂ s ω).hilbertSchmidtNorm ^ 2) P := by
  classical
  obtain ⟨m, σ, hσ, hsub₁, hsub₂⟩ := exists_merged_grid τ₁ τ₂
  obtain ⟨Ψ₁', _, hΨ₁'₂, _, hstep₁⟩ :=
    refine_elem_grid (β := fun _ _ _ ↦ (0 : ℝ)) e Finset.subset_union_left
      hτ₁ hΨ₁m hΨ₁₂ hσ hsub₁
  obtain ⟨Ψ₂', _, hΨ₂'₂, _, hstep₂⟩ :=
    refine_elem_grid (β := fun _ _ _ ↦ (0 : ℝ)) e Finset.subset_union_right
      hτ₂ hΨ₂m hΨ₂₂ hσ hsub₂
  have heq (ω : Ω) : (∫ s in Icc (0 : ℝ) t,
      (hsStepApprox e F₁ τ₁ Ψ₁ n₁ s ω - hsStepApprox e F₂ τ₂ Ψ₂ n₂ s ω).hilbertSchmidtNorm ^ 2) =
      ∫ s in Icc (0 : ℝ) t,
        (hsStepApprox e (F₁ ∪ F₂) σ (fun j ω' ↦ Ψ₁' j ω' - Ψ₂' j ω') m s ω).hilbertSchmidtNorm
          ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    congr 2
    rw [← hstep₁ s ω, ← hstep₂ s ω, hsStepApprox_def, hsStepApprox_def, hsStepApprox_def,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hs : s ∈ Ioc (σ j : ℝ) (σ (j + 1) : ℝ)
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, Set.indicator_of_mem hs,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; ext u; simp [smul_sub]
    · simp [hs]
  simp_rw [heq, integral_hilbertSchmidtNorm_sq_hsStepApprox e _ hσ.monotoneOn _ t]
  exact integrable_finsetSum _ fun j hj ↦ (integrable_finsetSum _ fun k hk ↦
    ((hΨ₁'₂ j (Finset.mem_range.mp hj) k hk).sub
      (hΨ₂'₂ j (Finset.mem_range.mp hj) k hk)).norm.integrable_sq).const_mul _

/-- Integrability of the squared Hilbert–Schmidt error `‖Φ - hsStepApprox‖_HS^2` on `[0, t]`
and over `Ω`, for any strongly progressive HS-`L^2` integrand `Φ` and elementary step tuple. -/
theorem integrable_hs_sub_stepApprox [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (e : HilbertBasis κ ℝ U) {T t : ℝ≥0} (ht : t ≤ T)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} (hΦ_prog : IsStronglyProgressiveOn ℱ T Φ)
    (hΦ_hs : ∀ s ≤ T, ∀ ω, (Φ s ω).IsHilbertSchmidt)
    (hΦ_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 T))
    (hΦ_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P)
    {n : ℕ} {F : Finset κ} {τ : ℕ → ℝ≥0} (hτ : MonotoneOn τ (Iic n))
    {Ψ : ℕ → Ω → (U →L[ℝ] H)}
    (hΨm : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Ψ i ω (e k)))
    (hΨ₂ : ∀ i < n, ∀ k ∈ F, MemLp (fun ω ↦ Ψ i ω (e k)) 2 P) :
    (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
      (Φ s.toNNReal ω - hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2) (Icc 0 t) volume) ∧
    Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) t,
      (Φ s.toNNReal ω - hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2) P := by
  classical
  have hΦ_hs_prog := isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hΦ_prog hΦ_hs
  have horth {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (ω : Ω) :
      (Φ s.toNNReal ω - hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2 =
        ((Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 - ∑ k ∈ F, ‖Φ s.toNNReal ω (e k)‖ ^ 2) +
        ∑ k ∈ F, ‖Φ s.toNNReal ω (e k) - hsStepApprox e F τ Ψ n s ω (e k)‖ ^ 2 := by
    have hhsΦ := hΦ_hs s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht) ω
    have hhsS := hsStepApprox_isHilbertSchmidt e F τ Ψ n s ω
    rw [← (hhsΦ.sub hhsS).tsum_norm_sq_apply e, ← hhsΦ.tsum_norm_sq_apply e]
    have h1 := ((hhsΦ.sub hhsS).summable_norm_sq_apply e).sum_add_tsum_compl (s := F)
    have h2 := (hhsΦ.summable_norm_sq_apply e).sum_add_tsum_compl (s := F)
    have hcompl : (∑' j : (↑(F : Set κ)ᶜ : Type _),
          ‖(Φ s.toNNReal ω - hsStepApprox e F τ Ψ n s ω) (e j.val)‖ ^ 2) =
        ∑' j : (↑(F : Set κ)ᶜ : Type _), ‖Φ s.toNNReal ω (e j.val)‖ ^ 2 :=
      tsum_congr fun j ↦ by
        simp [hsStepApprox_apply_of_notMem e F τ Ψ n s ω (show j.val ∉ F from j.property)]
    have hsumF : ∑ k ∈ F, ‖(Φ s.toNNReal ω - hsStepApprox e F τ Ψ n s ω) (e k)‖ ^ 2 =
        ∑ k ∈ F, ‖Φ s.toNNReal ω (e k) - hsStepApprox e F τ Ψ n s ω (e k)‖ ^ 2 := rfl
    linarith
  have hprod_sm : StronglyMeasurable (fun q : ℝ × Ω ↦
      ((Icc (0 : ℝ) T).indicator (fun r ↦ (Φ r.toNNReal q.2).hilbertSchmidtNorm ^ 2 -
          ∑ k ∈ F, ‖Φ r.toNNReal q.2 (e k)‖ ^ 2) q.1) +
      ∑ k ∈ F, ‖(Icc (0 : ℝ) T).indicator (fun r ↦ Φ r.toNNReal q.2 (e k)) q.1 -
          hsStepApprox e F τ Ψ n q.1 q.2 (e k)‖ ^ 2) := by
    have hp1 : IsStronglyProgressiveOn ℱ T (fun r ω ↦
        (Φ r ω).hilbertSchmidtNorm ^ 2 - ∑ k ∈ F, ‖Φ r ω (e k)‖ ^ 2) :=
      hΦ_hs_prog.sub fun r hr ↦ Finset.stronglyMeasurable_fun_sum F fun k _ ↦
        ((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable
          ((ContinuousLinearMap.apply ℝ H (e k)).continuous.comp_stronglyMeasurable (hΦ_prog r hr))
    refine hp1.stronglyMeasurable_indicator_Icc.add
      (Finset.stronglyMeasurable_fun_sum F fun k hk ↦ ?_)
    have hΦk : StronglyMeasurable (fun q : ℝ × Ω ↦
        (Icc (0 : ℝ) T).indicator (fun r ↦ Φ r.toNNReal q.2 (e k)) q.1) :=
      (hΦ_prog.comp_continuous
        (ContinuousLinearMap.apply ℝ H (e k)).continuous).stronglyMeasurable_indicator_Icc
    have hSk : StronglyMeasurable (fun q : ℝ × Ω ↦ hsStepApprox e F τ Ψ n q.1 q.2 (e k)) := by
      have heq : (fun q : ℝ × Ω ↦ hsStepApprox e F τ Ψ n q.1 q.2 (e k)) =
          fun q : ℝ × Ω ↦ ∑ i ∈ Finset.range n,
            ((Ioc (τ i : ℝ) (τ (i + 1) : ℝ)) ×ˢ (univ : Set Ω)).indicator
              (fun p : ℝ × Ω ↦ Ψ i p.2 (e k)) q := by
        ext ⟨s, ω⟩
        rw [hsStepApprox_def, FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hs : s ∈ Ioc (τ i : ℝ) (τ (i + 1) : ℝ)
        · have hmem : (s, ω) ∈ Ioc (τ i : ℝ) (τ (i + 1) : ℝ) ×ˢ (univ : Set Ω) := ⟨hs, trivial⟩
          rw [Set.indicator_of_mem hs, Set.indicator_of_mem hmem,
            finiteRank_apply_of_mem e _ hk]
        · have hnot : (s, ω) ∉ Ioc (τ i : ℝ) (τ (i + 1) : ℝ) ×ˢ (univ : Set Ω) := fun h ↦ hs h.1
          rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hnot]; simp
      rw [heq]
      refine Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ ?_
      exact (((hΨm i (Finset.mem_range.mp hi) k hk).mono (ℱ.le _)).comp_measurable
        measurable_snd).indicator (measurableSet_Ioc.prod MeasurableSet.univ)
    exact ((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable (hΦk.sub hSk)
  have hdom_pt (ω : Ω) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
      (Φ s.toNNReal ω - hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2 ≤
        2 * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 +
        2 * (hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2 :=
    hilbertSchmidtNorm_sub_sq_le e
      (hΦ_hs s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht) ω)
      (hsStepApprox_isHilbertSchmidt e F τ Ψ n s ω)
  have hae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
      (Φ s.toNNReal ω - hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2) (Icc 0 t) volume := by
    filter_upwards [hΦ_ae] with ω hω
    have hsm_s : AEStronglyMeasurable (fun s : ℝ ↦
        (Φ s.toNNReal ω - hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2)
        (volume.restrict (Icc (0 : ℝ) t)) :=
      (hprod_sm.comp_measurable
        (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.restrict.congr
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
          have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans (NNReal.coe_le_coe.mpr ht)⟩
          simp only [Function.comp_apply, id_eq, Set.indicator_of_mem hsT]
          exact (horth hs ω).symm)
    have hdom := ((hω.mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))).const_mul 2).add
      ((integrableOn_hilbertSchmidtNorm_sq_hsStepApprox e F τ Ψ n t ω).const_mul 2)
    exact hdom.mono' hsm_s (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdom_pt ω hs)
  refine ⟨hae, ?_⟩
  have hstep_P : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) t,
      (hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2) P := by
    simp_rw [integral_hilbertSchmidtNorm_sq_hsStepApprox e F hτ Ψ t]
    exact integrable_finsetSum _ fun i hi ↦ (integrable_finsetSum F fun k hk ↦
      (hΨ₂ i (Finset.mem_range.mp hi) k hk).norm.integrable_sq).const_mul _
  have hsm_P : AEStronglyMeasurable (fun ω ↦ ∫ s in Icc (0 : ℝ) t,
      (Φ s.toNNReal ω - hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2) P :=
    (hprod_sm.integral_prod_left' (μ := volume.restrict (Icc (0 : ℝ) t))).aestronglyMeasurable.congr
      (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans (NNReal.coe_le_coe.mpr ht)⟩
        dsimp only
        simp only [Set.indicator_of_mem hsT]
        exact (horth hs ω).symm)
  refine ((hΦ_int.const_mul 2).add (hstep_P.const_mul 2)).mono' hsm_P ?_
  filter_upwards [hΦ_ae, hae] with ω hω hsub
  rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
  have hωt := hω.mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))
  have hsω := integrableOn_hilbertSchmidtNorm_sq_hsStepApprox e F τ Ψ n t ω
  have hdom_int : IntegrableOn (fun s ↦ 2 * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 +
      2 * (hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) t) volume :=
    (hωt.const_mul 2).fun_add (hsω.const_mul 2)
  have hmono : ∫ s in Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤
      ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 :=
    setIntegral_mono_set hω (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)))
  calc ∫ s in Icc (0 : ℝ) t, (Φ s.toNNReal ω - hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2
      ≤ ∫ s in Icc (0 : ℝ) t, (2 * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 +
          2 * (hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2) :=
        setIntegral_mono_on hsub hdom_int measurableSet_Icc fun s hs ↦ hdom_pt ω hs
    _ = 2 * (∫ s in Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) +
          2 * (∫ s in Icc (0 : ℝ) t, (hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2) := by
        rw [integral_add (hωt.const_mul 2) (hsω.const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ 2 * (∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) +
          2 * (∫ s in Icc (0 : ℝ) t, (hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2) := by
        linarith

/-- **Difference Itô isometry for arbitrary elementary cylindrical integrals**: for any two
elementary cylindrical integrals (possibly on different grids and finite mode sets), the $L^2$
distance at time `t` equals the $L^2([0, t] \times \Omega; L_2(U, H))$ distance between their
`hsStepApprox` integrands. -/
theorem IsCylindricalPreBrownian.integral_norm_sub_sq_cylindricalElemIntegral
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsCylindricalPreBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (t : ℝ≥0)
    {n₁ n₂ : ℕ} {F₁ F₂ : Finset κ} {τ₁ τ₂ : ℕ → ℝ≥0}
    (hτ₁ : MonotoneOn τ₁ (Iic n₁)) (hτ₂ : MonotoneOn τ₂ (Iic n₂))
    {Ψ₁ Ψ₂ : ℕ → Ω → (U →L[ℝ] H)}
    (hΨ₁m : ∀ i < n₁, ∀ k ∈ F₁, StronglyMeasurable[ℱ (τ₁ i)] (fun ω ↦ Ψ₁ i ω (e k)))
    (hΨ₁₂ : ∀ i < n₁, ∀ k ∈ F₁, MemLp (fun ω ↦ Ψ₁ i ω (e k)) 2 P)
    (hΨ₂m : ∀ i < n₂, ∀ k ∈ F₂, StronglyMeasurable[ℱ (τ₂ i)] (fun ω ↦ Ψ₂ i ω (e k)))
    (hΨ₂₂ : ∀ i < n₂, ∀ k ∈ F₂, MemLp (fun ω ↦ Ψ₂ i ω (e k)) 2 P) :
    ∫ ω, ‖cylindricalElemIntegral e β (fun i ↦ min (τ₁ i) t) Ψ₁ F₁ n₁ ω -
        cylindricalElemIntegral e β (fun i ↦ min (τ₂ i) t) Ψ₂ F₂ n₂ ω‖ ^ 2 ∂P =
      ∫ ω, (∫ s in Icc (0 : ℝ) t,
        (hsStepApprox e F₁ τ₁ Ψ₁ n₁ s ω -
          hsStepApprox e F₂ τ₂ Ψ₂ n₂ s ω).hilbertSchmidtNorm ^ 2) ∂P := by
  classical
  obtain ⟨m, σ, hσ, hsub₁, hsub₂⟩ := exists_merged_grid τ₁ τ₂
  let F : Finset κ := F₁ ∪ F₂
  obtain ⟨Ψ₁', hΨ₁'m, hΨ₁'₂, helem₁, hstep₁⟩ :=
    refine_elem_grid e Finset.subset_union_left hτ₁ hΨ₁m hΨ₁₂ hσ hsub₁
  obtain ⟨Ψ₂', hΨ₂'m, hΨ₂'₂, helem₂, hstep₂⟩ :=
    refine_elem_grid e Finset.subset_union_right hτ₂ hΨ₂m hΨ₂₂ hσ hsub₂
  let Δ : ℕ → Ω → (U →L[ℝ] H) := fun j ω ↦ Ψ₁' j ω - Ψ₂' j ω
  have hΔm (j : ℕ) (hj : j < m) (k : κ) (hk : k ∈ F) :
      StronglyMeasurable[ℱ (σ j)] (fun ω ↦ Δ j ω (e k)) :=
    (hΨ₁'m j hj k hk).sub (hΨ₂'m j hj k hk)
  have hΔ₂ (j : ℕ) (hj : j < m) (k : κ) (hk : k ∈ F) :
      MemLp (fun ω ↦ Δ j ω (e k)) 2 P :=
    (hΨ₁'₂ j hj k hk).sub (hΨ₂'₂ j hj k hk)
  have hstep_sub (s : ℝ) (ω : Ω) :
      hsStepApprox e F₁ τ₁ Ψ₁ n₁ s ω - hsStepApprox e F₂ τ₂ Ψ₂ n₂ s ω =
        hsStepApprox e F σ Δ m s ω := by
    rw [← hstep₁ s ω, ← hstep₂ s ω, hsStepApprox_def, hsStepApprox_def, hsStepApprox_def,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hs : s ∈ Ioc (σ j : ℝ) (σ (j + 1) : ℝ)
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, Set.indicator_of_mem hs,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; ext u; simp [Δ, smul_sub]
    · simp [hs]
  have helem_sub (ω : Ω) :
      cylindricalElemIntegral e β (fun i ↦ min (τ₁ i) t) Ψ₁ F₁ n₁ ω -
          cylindricalElemIntegral e β (fun i ↦ min (τ₂ i) t) Ψ₂ F₂ n₂ ω =
        cylindricalElemIntegral e β (fun j ↦ min (σ j) t) Δ F m ω := by
    rw [← helem₁ t ω, ← helem₂ t ω]
    exact (congr_fun (cylindricalElemIntegral_sub (e := e) (β := β) (τ := fun j ↦ min (σ j) t)
      Ψ₁' Ψ₂' F m) ω).symm
  simp_rw [helem_sub, hstep_sub,
    integral_hilbertSchmidtNorm_sq_hsStepApprox e F hσ.monotoneOn Δ t]
  let σ' : ℕ → ℝ≥0 := fun j ↦ min (σ j) t
  let Δ' : ℕ → Ω → (U →L[ℝ] H) := fun j ω ↦ if σ j ≤ t then Δ j ω else 0
  have hσ' : MonotoneOn σ' (Iic m) := fun a ha b hb hab ↦
    min_le_min_right t (hσ.monotoneOn ha hb hab)
  have hσ'_gt {j : ℕ} (hj : j < m) (hle : ¬ σ j ≤ t) : σ' j = t ∧ σ' (j + 1) = t := by
    have hgt : t ≤ σ j := le_of_not_ge hle
    exact ⟨min_eq_right hgt, min_eq_right (hgt.trans (hσ.monotoneOn (mem_Iic.mpr hj.le)
      (mem_Iic.mpr (Nat.succ_le_of_lt hj)) (Nat.le_succ j)))⟩
  have hΔ'm (j : ℕ) (hj : j < m) (k : κ) (hk : k ∈ F) :
      StronglyMeasurable[ℱ (σ' j)] (fun ω ↦ Δ' j ω (e k)) := by
    by_cases hle : σ j ≤ t
    · rw [show σ' j = σ j from min_eq_left hle]; simpa [Δ', hle] using hΔm j hj k hk
    · have h0 : (fun ω ↦ Δ' j ω (e k)) = 0 := by ext ω; simp [Δ', hle]
      rw [h0]; exact stronglyMeasurable_zero
  have hΔ'₂ (j : ℕ) (hj : j < m) (k : κ) (hk : k ∈ F) : MemLp (fun ω ↦ Δ' j ω (e k)) 2 P := by
    by_cases hle : σ j ≤ t
    · simpa [Δ', hle] using hΔ₂ j hj k hk
    · simp [Δ', hle]
  have heq_elem (ω : Ω) :
      cylindricalElemIntegral e β σ' Δ F m ω = cylindricalElemIntegral e β σ' Δ' F m ω := by
    simp only [cylindricalElemIntegral_apply]
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hle : σ j ≤ t
    · simp [Δ', hle]
    · obtain ⟨h0, h1⟩ := hσ'_gt (Finset.mem_range.mp hj) hle; simp [h0, h1]
  have hint_sum : ∫ ω, (∑ j ∈ Finset.range m,
      ((σ' (j + 1) : ℝ) - (σ' j : ℝ)) * ∑ k ∈ F, ‖Δ j ω (e k)‖ ^ 2) ∂P =
      ∑ j ∈ Finset.range m,
        ((σ' (j + 1) : ℝ) - (σ' j : ℝ)) * ∫ ω, (∑ k ∈ F, ‖Δ' j ω (e k)‖ ^ 2) ∂P := by
    rw [integral_finsetSum (Finset.range m) fun j hj ↦
      (integrable_finsetSum F fun k hk ↦
        (hΔ₂ j (Finset.mem_range.mp hj) k hk).norm.integrable_sq).const_mul _]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [integral_const_mul]
    by_cases hle : σ j ≤ t
    · simp [Δ', hle]
    · obtain ⟨h0, h1⟩ := hσ'_gt (Finset.mem_range.mp hj) hle; simp [h0, h1]
  have hiso := hβ.integral_norm_sq_cylindricalElemIntegral e hσ' hΔ'm hΔ'₂
  dsimp only [σ'] at hint_sum hiso heq_elem
  simp only [NNReal.coe_min] at hint_sum hiso
  rw [hint_sum, ← hiso]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [heq_elem ω])

omit [CompleteSpace U] in
/-- Any elementary cylindrical stochastic integral stopped at running time `t ∧ T` is a continuous
`ℱ`-martingale on `ℝ≥0` under a normal cylindrical Brownian motion. -/
theorem IsNormalCylindricalBrownian.martingale_cylindricalElemIntegral_min
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {n : ℕ} {F : Finset κ} {τ : ℕ → ℝ≥0} (hτ : MonotoneOn τ (Iic n))
    {Ψ : ℕ → Ω → (U →L[ℝ] H)}
    (hΨm : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Ψ i ω (e k)))
    (hΨ₂ : ∀ i < n, ∀ k ∈ F, MemLp (fun ω ↦ Ψ i ω (e k)) 2 P) :
    Martingale (fun t ω ↦ cylindricalElemIntegral e β (fun i ↦ min (τ i) (min t T)) Ψ F n ω) ℱ P ∧
      (∀ ω, Continuous (fun t : ℝ≥0 ↦
        cylindricalElemIntegral e β (fun i ↦ min (τ i) (min t T)) Ψ F n ω)) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let M : ℝ≥0 → Ω → H := fun t ω ↦
    cylindricalElemIntegral e β (fun i ↦ min (τ i) (min t T)) Ψ F n ω
  have hcont (ω : Ω) : Continuous (fun t : ℝ≥0 ↦ M t ω) := by
    simp only [M, cylindricalElemIntegral_apply]
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦ ?_
    have hc1 : Continuous (fun t : ℝ≥0 ↦ β k (min (τ (i + 1)) (min t T)) ω) :=
      (hβ.continuous_path k ω).comp (continuous_const.min (continuous_id.min continuous_const))
    have hc2 : Continuous (fun t : ℝ≥0 ↦ β k (min (τ i) (min t T)) ω) :=
      (hβ.continuous_path k ω).comp (continuous_const.min (continuous_id.min continuous_const))
    exact (hc1.sub hc2).smul continuous_const
  have hadapt : StronglyAdapted ℱ M := fun t ↦ by
    simp only [M, cylindricalElemIntegral_def]
    refine Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
      Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ ?_
    by_cases hle : τ i ≤ min t T
    · have h1 : min (τ (i + 1)) (min t T) ≤ t := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : min (τ i) (min t T) ≤ t := (min_le_right _ _).trans (min_le_left _ _)
      have hΔ : StronglyMeasurable[ℱ t]
          (fun ω ↦ β k (min (τ (i + 1)) (min t T)) ω - β k (min (τ i) (min t T)) ω) :=
        ((hβ.isCylindricalPreBrownian.stronglyAdapted k).stronglyMeasurable_le h1).sub
          ((hβ.isCylindricalPreBrownian.stronglyAdapted k).stronglyMeasurable_le h2)
      exact hΔ.smul ((hΨm i (Finset.mem_range.mp hi) k hk).mono
        (ℱ.mono (hle.trans (min_le_left _ _))))
    · have hgt : min t T ≤ τ i := le_of_not_ge hle
      have hi' := Finset.mem_range.mp hi
      have hgt1 : min t T ≤ τ (i + 1) :=
        hgt.trans (hτ (mem_Iic.mpr hi'.le) (mem_Iic.mpr (Nat.succ_le_of_lt hi')) (Nat.le_succ i))
      have h0 : (fun ω ↦ (β k (min (τ (i + 1)) (min t T)) ω -
          β k (min (τ i) (min t T)) ω) • Ψ i ω (e k)) = 0 := by
        ext ω; simp [min_eq_right hgt, min_eq_right hgt1]
      rw [h0]; exact stronglyMeasurable_zero
  have hint (t : ℝ≥0) : Integrable (M t) P :=
    (hβ.isCylindricalPreBrownian.memLp_and_integral_cylindricalElemIntegral_min e (min t T)
      hτ hΨm hΨ₂).1.integrable one_le_two
  refine ⟨(hadapt.martingale_iff_setIntegral_eq hint).mpr fun s t hst A hA ↦ ?_, hcont⟩
  have hsub_zero : ∫ ω in A, (M t ω - M s ω) ∂P = 0 := by
    have hdiff (ω : Ω) : M t ω - M s ω =
        ∑ i ∈ Finset.range n, ∑ k ∈ F,
          ((β k (min (τ (i + 1)) (min t T)) ω -
            β k (max (min (τ i) (min t T)) (min (τ (i + 1)) (min s T))) ω) • Ψ i ω (e k)) := by
      simp only [M, cylindricalElemIntegral_apply, ← Finset.sum_sub_distrib, ← sub_smul]
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hi' := Finset.mem_range.mp hi
      have hτstep : τ i ≤ τ (i + 1) :=
        hτ (mem_Iic.mpr hi'.le) (mem_Iic.mpr (Nat.succ_le_of_lt hi')) (Nat.le_succ i)
      have hstT : min s T ≤ min t T := min_le_min_right T hst
      by_cases h1 : τ (i + 1) ≤ min s T
      · have h2 : τ i ≤ min s T := hτstep.trans h1
        have h3 : τ (i + 1) ≤ min t T := h1.trans hstT
        have h4 : τ i ≤ min t T := h2.trans hstT
        simp [min_eq_left h1, min_eq_left h2, min_eq_left h3, min_eq_left h4, max_eq_right hτstep]
      · by_cases h2 : τ i ≤ min s T
        · have h3 : τ i ≤ min t T := h2.trans hstT
          have h4 : min s T ≤ τ (i + 1) := le_of_not_ge h1
          simp [min_eq_right h4, min_eq_left h2, min_eq_left h3, max_eq_right h2]
        · have h3 : min s T ≤ τ i := le_of_not_ge h2
          have h4 : min s T ≤ τ (i + 1) := h3.trans hτstep
          have h5 : min s T ≤ min (τ i) (min t T) := le_min h3 hstT
          simp [min_eq_right h3, min_eq_right h4, max_eq_left h5]
    simp_rw [hdiff]
    have hterm_int (i : ℕ) (hi : i < n) (k : κ) (hk : k ∈ F) :
        IntegrableOn (fun ω ↦
          (β k (min (τ (i + 1)) (min t T)) ω -
            β k (max (min (τ i) (min t T)) (min (τ (i + 1)) (min s T))) ω) • Ψ i ω (e k)) A P ∧
        ∫ ω in A,
          (β k (min (τ (i + 1)) (min t T)) ω -
            β k (max (min (τ i) (min t T)) (min (τ (i + 1)) (min s T))) ω) •
              Ψ i ω (e k) ∂P = 0 := by
      have hτstep : τ i ≤ τ (i + 1) :=
        hτ (mem_Iic.mpr hi.le) (mem_Iic.mpr (Nat.succ_le_of_lt hi)) (Nat.le_succ i)
      have hstT : min s T ≤ min t T := min_le_min_right T hst
      set a := max (min (τ i) (min t T)) (min (τ (i + 1)) (min s T))
      set b := min (τ (i + 1)) (min t T)
      have hab : a ≤ b := max_le (min_le_min_right _ hτstep) (min_le_min_left _ hstT)
      by_cases hle : τ i ≤ min t T
      · have hτia : τ i ≤ a := le_trans (le_of_eq (min_eq_left hle).symm) (le_max_left _ _)
        have hΨa : StronglyMeasurable[ℱ a] (fun ω ↦ Ψ i ω (e k)) :=
          (hΨm i hi k hk).mono (ℱ.mono hτia)
        have hmem : MemLp (fun ω ↦ (β k b ω - β k a ω) • Ψ i ω (e k)) 2 P :=
          hβ.isCylindricalPreBrownian.memLp_smul_sub k hab hΨa (hΨ₂ i hi k hk)
        refine ⟨(hmem.integrable one_le_two).integrableOn, ?_⟩
        by_cases hs_le : s ≤ a
        · exact hβ.isCylindricalPreBrownian.setIntegral_smul_sub_eq_zero k hab hΨa (hΨ₂ i hi k hk)
            (ℱ.mono hs_le A hA)
        · have has : a < s := lt_of_not_ge hs_le
          have hmin_lt : min (τ (i + 1)) (min s T) < s := lt_of_le_of_lt (le_max_right _ _) has
          have hab_eq : a = b := by
            rcases le_total (τ (i + 1)) T with hτT | hTτ
            · have hlt : τ (i + 1) < s := by
                by_contra hge
                have hsle : s ≤ τ (i + 1) := le_of_not_gt hge
                have heq_s : min (τ (i + 1)) (min s T) = s := by
                  rw [min_eq_left (hsle.trans hτT), min_eq_right hsle]
                exact hmin_lt.ne heq_s
              have ha' : min (τ (i + 1)) (min s T) = τ (i + 1) :=
                min_eq_left (le_min hlt.le hτT)
              have hb' : b = τ (i + 1) := min_eq_left (le_min (hlt.le.trans hst) hτT)
              exact le_antisymm hab (hb' ▸ ha' ▸ le_max_right _ _)
            · have hTs : T < s := by
                by_contra hge
                have hsT : s ≤ T := le_of_not_gt hge
                have heq_s : min (τ (i + 1)) (min s T) = s := by
                  rw [min_eq_left hsT, min_eq_right (hsT.trans hTτ)]
                exact hmin_lt.ne heq_s
              have ha' : min (τ (i + 1)) (min s T) = T := by
                rw [min_eq_right hTs.le, min_eq_right hTτ]
              have hb' : b = T := by
                dsimp only [b]
                rw [min_eq_right (hTs.le.trans hst), min_eq_right hTτ]
              exact le_antisymm hab (hb' ▸ ha' ▸ le_max_right _ _)
          simp [hab_eq]
      · have hgt : min t T ≤ τ i := le_of_not_ge hle
        have hgt1 : min t T ≤ τ (i + 1) := hgt.trans hτstep
        have ha' : a = min t T := by
          dsimp only [a]; rw [min_eq_right hgt]; exact max_eq_left ((min_le_right _ _).trans hstT)
        have hb' : b = min t T := min_eq_right hgt1
        simp [ha', hb']
    rw [integral_finsetSum (Finset.range n) fun i hi ↦
      integrable_finsetSum F fun k hk ↦ (hterm_int i (Finset.mem_range.mp hi) k hk).1]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [integral_finsetSum F fun k hk ↦ (hterm_int i (Finset.mem_range.mp hi) k hk).1]
    exact Finset.sum_eq_zero fun k hk ↦ (hterm_int i (Finset.mem_range.mp hi) k hk).2
  have h1 := integral_sub (μ := P.restrict A) ((hint t).integrableOn (s := A))
    ((hint s).integrableOn (s := A))
  exact (sub_eq_zero.mp (h1.symm.trans hsub_zero)).symm

end ElemMergeAndMartingale

end ProbabilityTheory
