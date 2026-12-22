module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.TrotterBox

/-!
# Uniform Word Reduction and Separated-Set Packing Bounds

This module proves three uniform geometric lemmas used in the Breuillard–Green–Tao progressive
basis construction (`ProgressiveBasis.lean`):

* `FiniteGleasonFrame.exists_small_word_p_one`: uniform `M_div ≥ 1` and `C_step > 0` (independent
  of the target sequence `v`) giving `p = 1` norm-halving words in `u`.
* `FiniteGleasonFrame.exists_small_word_uniform_Q`: uniform Dirichlet bound `Q ≥ 1` and `C_q > 0`
  (independent of `v`) giving `1 ≤ p ≤ Q ^ k` ε-small words in `u`.
* `FiniteGleasonFrame.exists_separated_card_bound`: uniform cardinality bound on `c_sep`-separated
  subsets of the `(R_mult * ν(w n))`-Gleason ball via compactness of closed balls in `LieSpace M.D`.
-/

@[expose] public section

open Filter Topology Set Subgroup
open scoped Pointwise BigOperators commutatorElement

namespace Group

section UniformReduction

variable {seq : ApproxSeq} {M : LieQuotient seq} {S : LieSandwich M}

/-- **Uniform `p = 1` Word Reduction**: for a linearly independent infinitesimal basis `u` with
Lie directions `X`, there exist uniform `M_div ≥ 1` and `C_step > 0` (depending only on `F, u, X`)
such that ANY infinitesimal sequence `v` whose Lie direction `Y` lies in `span(X)` and satisfies
`ν(u i n) ≤ (1 / M_div) * ν(v n)` a.e. admits integer exponents `q i n` with
`|(q i n : ℝ)| * ν(u i n) ≤ C_step * ν(v n)` and
`ν(v n * ∏_i u i n ^ (-q i n)) < (1 / 2) * ν(v n)` a.e. -/
theorem FiniteGleasonFrame.exists_small_word_p_one (F : FiniteGleasonFrame S) {k : ℕ}
    {u : Fin k → ∀ n, seq.G n} {X : Fin k → LieSpace M.D}
    (hli : LinearIndependent ℝ X)
    (hu_pos : ∀ i, ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (u i n))
    (hu_lim : ∀ i, Tendsto (fun n ↦ gleasonNorm (S.B n) (u i n))
      (ultraFilter : Filter ℕ) (𝓝 0))
    (hu_X : ∀ i (t : ℝ), ∃ g : M.liftSubgroup,
      UltraGroup.mk (fun n ↦
        u i n ^ ⌊t * ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u i n)⌋₊ : ℕ) : ℝ)⌋) =
        g.val.val ∧
      M.projL g = LieSpace.exp (t • X i)) :
    ∃ (M_div : ℕ) (C_step : ℝ), 1 ≤ M_div ∧ 0 < C_step ∧
      ∀ (v : ∀ n, seq.G n) (Y : LieSpace M.D),
        (∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (v n)) →
        Tendsto (fun n ↦ gleasonNorm (S.B n) (v n)) (ultraFilter : Filter ℕ) (𝓝 0) →
        (∀ t : ℝ, ∃ g : M.liftSubgroup,
          UltraGroup.mk (fun n ↦
            v n ^ ⌊t * ((⌊(F.δ / 2) / gleasonNorm (S.B n) (v n)⌋₊ : ℕ) : ℝ)⌋) =
            g.val.val ∧
          M.projL g = LieSpace.exp (t • Y)) →
        Y ∈ Submodule.span ℝ (Set.range X) →
        (∀ i, ∀ᶠ n in (ultraFilter : Filter ℕ),
          gleasonNorm (S.B n) (u i n) ≤
            (1 / (M_div : ℝ)) * gleasonNorm (S.B n) (v n)) →
        ∃ q : Fin k → ℕ → ℤ,
          (∀ i, ∀ᶠ n in (ultraFilter : Filter ℕ),
            |(q i n : ℝ)| * gleasonNorm (S.B n) (u i n) ≤
              C_step * gleasonNorm (S.B n) (v n)) ∧
          (∀ᶠ n in (ultraFilter : Filter ℕ),
            gleasonNorm (S.B n) (v n * (List.ofFn fun i ↦ u i n ^ (-q i n)).prod) <
              (1 / 2) * gleasonNorm (S.B n) (v n)) := by
  obtain ⟨C_coord, hC_coord_pos, hcoord⟩ := exists_coord_bound_of_linearIndependent hli
  obtain ⟨rIn, hrIn_pos, hgle_exp⟩ := S.exists_gleasonNorm_le_of_projL_eq_exp
  obtain ⟨rB, hrB_pos, hbch_list⟩ := LieSpace.exists_exp_list_prod_close M.D
  let SX : ℝ := (∑ i : Fin k, ‖X i‖) + 1
  have hSX_pos : 0 < SX := by
    have : 0 ≤ ∑ i : Fin k, ‖X i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
    linarith
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((2 * SX / rIn) / ((F.δ * F.δ / 64) * (1 / 2)))
  let M_div : ℕ := M₀ + 1
  have hM_ge : 1 ≤ M_div := Nat.succ_le_succ (Nat.zero_le M₀)
  have hM_pos : (0 : ℝ) < (M_div : ℝ) := by exact_mod_cast hM_ge
  let C_step : ℝ := 2 * (C_coord * (2 / M.D.δ)) + 1
  have hC_step_pos : 0 < C_step := by have := M.D.δ_pos; positivity
  refine ⟨M_div, C_step, hM_ge, hC_step_pos, fun v Y hv_pos hv_lim hv_Y hY_span hord ↦ ?_⟩
  obtain ⟨c, hc_eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hY_span
  have hdep : Y = ∑ i : Fin k, c i • X i := hc_eq.symm
  have hY_norm : ‖Y‖ ≤ 2 / M.D.δ := F.norm_oneParam_le hv_pos hv_Y
  have hc_bd : ∀ i : Fin k, |c i| ≤ C_coord * (2 / M.D.δ) := fun i ↦ by
    have h1 := hcoord c i
    rw [← hdep] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hY_norm (le_of_lt hC_coord_pos))
  let Cord : ℝ := 1 / (M_div : ℝ)
  have hCord_pos : 0 < Cord := one_div_pos.mpr hM_pos
  have hCord_le1 : Cord ≤ 1 := by
    dsimp only [Cord]; rw [div_le_one hM_pos]; exact_mod_cast hM_ge
  let Mu : Fin k → ℕ → ℕ := fun i n ↦ ⌊(F.δ / 2) / gleasonNorm (S.B n) (u i n)⌋₊
  let Mv : ℕ → ℕ := fun n ↦ ⌊(F.δ / 2) / gleasonNorm (S.B n) (v n)⌋₊
  have hMu_top : ∀ i, Tendsto (fun n ↦ (Mu i n : ℝ)) (ultraFilter : Filter ℕ) atTop :=
    fun i ↦ (F.exists_oneParam_of_gleasonNorm_tendsto_zero (hu_pos i) (hu_lim i)).choose_spec.2.1
  have hMv_top : Tendsto (fun n ↦ (Mv n : ℝ)) (ultraFilter : Filter ℕ) atTop :=
    (F.exists_oneParam_of_gleasonNorm_tendsto_zero hv_pos hv_lim).choose_spec.2.1
  have hMu_prod := fun i ↦ rescale_prod_bounds_ultra F (hu_pos i) (hu_lim i)
  have hMv_prod := rescale_prod_bounds_ultra F hv_pos hv_lim
  have hMv_pos : ∀ᶠ n in (ultraFilter : Filter ℕ), (0 : ℝ) < (Mv n : ℝ) :=
    (tendsto_atTop.mp hMv_top 1).mono fun _ h ↦ by linarith
  have hMu_pos : ∀ i, ∀ᶠ n in (ultraFilter : Filter ℕ), (0 : ℝ) < (Mu i n : ℝ) :=
    fun i ↦ (tendsto_atTop.mp (hMu_top i) 1).mono fun _ h ↦ by linarith
  let θ : ℕ → Fin k → ℝ := fun n i ↦ c i * ((Mu i n : ℝ) / (Mv n : ℝ))
  let q : Fin k → ℕ → ℤ := fun i n ↦ ⌊θ n i⌋
  have hq_err : ∀ n (i : Fin k), |(1 : ℝ) * θ n i - (q i n : ℝ)| ≤ 1 := fun n i ↦ by
    rw [one_mul, abs_le]
    constructor <;> linarith [Int.floor_le (θ n i), Int.lt_floor_add_one (θ n i)]
  have hq_size : ∀ i : Fin k, ∀ᶠ n in (ultraFilter : Filter ℕ),
      |(q i n : ℝ)| * gleasonNorm (S.B n) (u i n) ≤
        (2 * ((1 : ℕ) : ℝ) * |c i| + Cord) * gleasonNorm (S.B n) (v n) := fun i ↦ by
    refine ((hMu_prod i).and (hMv_prod.and ((hord i).and hMv_pos))).mono
      fun n ⟨⟨_, hMu_hi⟩, ⟨hMv_lo, _⟩, hordi, hMvp⟩ ↦ ?_
    have h1 : |(q i n : ℝ)| ≤ |θ n i| + 1 := by
      have htri := abs_sub_abs_le_abs_sub ((q i n : ℝ)) (θ n i)
      rw [abs_sub_comm] at htri
      have herr := hq_err n i
      rw [one_mul] at herr
      linarith
    have hθ_mul : |θ n i| * gleasonNorm (S.B n) (u i n) ≤
        2 * |c i| * gleasonNorm (S.B n) (v n) := by
      dsimp only [θ]
      rw [abs_mul, abs_div, abs_of_nonneg (a := (Mu i n : ℝ)) (Nat.cast_nonneg _),
        abs_of_pos hMvp]
      have hnum : (Mu i n : ℝ) * gleasonNorm (S.B n) (u i n) ≤
          2 * ((Mv n : ℝ) * gleasonNorm (S.B n) (v n)) := by linarith
      have hdiv : ((Mu i n : ℝ) / (Mv n : ℝ)) * gleasonNorm (S.B n) (u i n) ≤
          2 * gleasonNorm (S.B n) (v n) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hMvp]; linarith
      have := mul_le_mul_of_nonneg_left hdiv (abs_nonneg (c i))
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (gleasonNorm_nonneg (S.B n) (u i n))
    simp only [Nat.cast_one, mul_one]
    linarith
  let rseq : Fin k → ℕ → ℝ := fun i n ↦
    ((q i n : ℝ) - ((1 : ℕ) : ℝ) * θ n i) * ((Mv n : ℝ) / (Mu i n : ℝ))
  have hr_lim_ex : ∀ i : Fin k,
      ∃ ρ ∈ Set.Icc (-(2 * Cord / ((1 : ℕ) : ℝ))) (2 * Cord / ((1 : ℕ) : ℝ)),
        Tendsto (rseq i) (ultraFilter : Filter ℕ) (𝓝 ρ) := fun i ↦ by
    refine exists_tendsto_ultraFilter_of_isCompact isCompact_Icc ?_
    refine ((hMu_prod i).and (hMv_prod.and ((hord i).and (hv_pos.and (hMu_pos i))))).mono
      fun n ⟨⟨hMu_lo, _⟩, ⟨_, hMv_hi⟩, hordi, hvp, hMup⟩ ↦ ?_
    have hratio : (Mv n : ℝ) / (Mu i n : ℝ) ≤ 2 * Cord := by
      rw [div_le_iff₀ hMup]
      have h1 : 2 * (Mu i n : ℝ) * gleasonNorm (S.B n) (u i n) ≤
          2 * (Mu i n : ℝ) * (Cord * gleasonNorm (S.B n) (v n)) :=
        mul_le_mul_of_nonneg_left hordi (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      have hmul : (Mv n : ℝ) * gleasonNorm (S.B n) (v n) ≤
          2 * Cord * (Mu i n : ℝ) * gleasonNorm (S.B n) (v n) := by linarith
      exact le_of_mul_le_mul_right hmul hvp
    have habs_r : |rseq i n| ≤ 2 * Cord / ((1 : ℕ) : ℝ) := by
      dsimp only [rseq]
      simp only [Nat.cast_one, div_one]
      rw [abs_mul, abs_sub_comm, abs_div,
        abs_of_nonneg (a := (Mv n : ℝ)) (Nat.cast_nonneg _), abs_of_pos hMup]
      have herr := hq_err n i
      exact (mul_le_mul herr hratio (div_nonneg (Nat.cast_nonneg _) (le_of_lt hMup))
        zero_le_one).trans (by linarith)
    exact abs_le.mp habs_r
  let ρ : Fin k → ℝ := fun i ↦ (hr_lim_ex i).choose
  have hρ_abs : ∀ i : Fin k, |ρ i| ≤ 2 * Cord / ((1 : ℕ) : ℝ) :=
    fun i ↦ abs_le.mpr (hr_lim_ex i).choose_spec.1
  have hρ_lim : ∀ i : Fin k, Tendsto (rseq i) (ultraFilter : Filter ℕ) (𝓝 (ρ i)) :=
    fun i ↦ (hr_lim_ex i).choose_spec.2
  have hQ_small :
      (2 * Cord * ((∑ i : Fin k, ‖X i‖) + 1) / ((1 : ℕ) : ℝ)) / rIn <
        (F.δ * F.δ / 64) * (1 / 2) := by
    have hM_gt : (2 * SX / rIn) / ((F.δ * F.δ / 64) * (1 / 2)) < (M_div : ℝ) :=
      lt_of_lt_of_le hM₀ (by exact_mod_cast Nat.le_succ M₀)
    have hden_pos : 0 < (F.δ * F.δ / 64) * (1 / 2) := by have := F.δ_pos; positivity
    have h1 := (div_lt_iff₀ hden_pos).mp hM_gt
    have h2 : 2 * SX < ((F.δ * F.δ / 64) * (1 / 2)) * (M_div : ℝ) * rIn := by
      have hmul := mul_lt_mul_of_pos_right h1 hrIn_pos
      rw [div_mul_cancel₀ _ (ne_of_gt hrIn_pos)] at hmul
      linarith
    simp only [Nat.cast_one, div_one]
    dsimp only [Cord]
    rw [div_lt_iff₀ hrIn_pos]
    have hmul : 2 * (1 / (M_div : ℝ)) * SX = 2 * SX / (M_div : ℝ) := by ring
    change 2 * (1 / (M_div : ℝ)) * SX < _
    rw [hmul, div_lt_iff₀ hM_pos]
    linarith
  have hsmall := F.small_word_trotter_bch hCord_pos (by norm_num : (0 : ℝ) < 1 / 2)
    hrIn_pos hrB_pos Nat.one_pos le_rfl hu_pos hu_X hv_pos hv_Y hMu_top hMv_top hMv_prod
    hdep hgle_exp hbch_list hq_size hρ_abs hρ_lim hQ_small
  refine ⟨q, fun i ↦ (hq_size i).mono fun n hn ↦ hn.trans ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (gleasonNorm_nonneg _ _)
    have hci := hc_bd i
    simp only [Nat.cast_one, mul_one]
    dsimp only [C_step]
    linarith
  · exact hsmall.mono fun n hn ↦ by simpa only [pow_one] using hn

/-- **Uniform-`Q` Dirichlet Word Reduction**: for a linearly independent infinitesimal basis `u`
with Lie directions `X` and parameters `Cord > 0`, `ε > 0`, there exist uniform `Q ≥ 1` and
`C_q > 0` (depending only on `F, u, X, Cord, ε`) such that ANY infinitesimal sequence `v` with
`Y ∈ span(X)` and `ν(u i n) ≤ Cord * ν(v n)` a.e. admits `1 ≤ p ≤ Q ^ k` and `q : Fin k → ℕ → ℤ`
with `|(q i n : ℝ)| * ν(u i n) ≤ C_q * ν(v n)` and
`ν(v n ^ p * ∏_i u i n ^ (-q i n)) < ε * ν(v n)` a.e. -/
theorem FiniteGleasonFrame.exists_small_word_uniform_Q (F : FiniteGleasonFrame S) {k : ℕ}
    {u : Fin k → ∀ n, seq.G n} {X : Fin k → LieSpace M.D}
    (hli : LinearIndependent ℝ X)
    (hu_pos : ∀ i, ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (u i n))
    (hu_lim : ∀ i, Tendsto (fun n ↦ gleasonNorm (S.B n) (u i n))
      (ultraFilter : Filter ℕ) (𝓝 0))
    (hu_X : ∀ i (t : ℝ), ∃ g : M.liftSubgroup,
      UltraGroup.mk (fun n ↦
        u i n ^ ⌊t * ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u i n)⌋₊ : ℕ) : ℝ)⌋) =
        g.val.val ∧
      M.projL g = LieSpace.exp (t • X i))
    {Cord ε : ℝ} (hCord : 0 < Cord) (hε : 0 < ε) :
    ∃ (Q : ℕ) (C_q : ℝ), 1 ≤ Q ∧ 0 < C_q ∧
      ∀ (v : ∀ n, seq.G n) (Y : LieSpace M.D),
        (∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (v n)) →
        Tendsto (fun n ↦ gleasonNorm (S.B n) (v n)) (ultraFilter : Filter ℕ) (𝓝 0) →
        (∀ t : ℝ, ∃ g : M.liftSubgroup,
          UltraGroup.mk (fun n ↦
            v n ^ ⌊t * ((⌊(F.δ / 2) / gleasonNorm (S.B n) (v n)⌋₊ : ℕ) : ℝ)⌋) =
            g.val.val ∧
          M.projL g = LieSpace.exp (t • Y)) →
        Y ∈ Submodule.span ℝ (Set.range X) →
        (∀ i, ∀ᶠ n in (ultraFilter : Filter ℕ),
          gleasonNorm (S.B n) (u i n) ≤ Cord * gleasonNorm (S.B n) (v n)) →
        ∃ (p : ℕ) (q : Fin k → ℕ → ℤ), 1 ≤ p ∧ p ≤ Q ^ k ∧
          (∀ i, ∀ᶠ n in (ultraFilter : Filter ℕ),
            |(q i n : ℝ)| * gleasonNorm (S.B n) (u i n) ≤
              C_q * gleasonNorm (S.B n) (v n)) ∧
          (∀ᶠ n in (ultraFilter : Filter ℕ),
            gleasonNorm (S.B n) (v n ^ p * (List.ofFn fun i ↦ u i n ^ (-q i n)).prod) <
              ε * gleasonNorm (S.B n) (v n)) := by
  obtain ⟨C_coord, hC_coord_pos, hcoord⟩ := exists_coord_bound_of_linearIndependent hli
  obtain ⟨rIn, hrIn_pos, hgle_exp⟩ := S.exists_gleasonNorm_le_of_projL_eq_exp
  obtain ⟨rB, hrB_pos, hbch_list⟩ := LieSpace.exists_exp_list_prod_close M.D
  let SX : ℝ := (∑ i : Fin k, ‖X i‖) + 1
  have hSX_pos : 0 < SX := by
    have : 0 ≤ ∑ i : Fin k, ‖X i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
    linarith
  obtain ⟨Q₀, hQ₀⟩ := exists_nat_gt ((2 * Cord * SX / rIn) / ((F.δ * F.δ / 64) * ε))
  let Q : ℕ := Q₀ + 1
  have hQ_ge : 1 ≤ Q := Nat.succ_le_succ (Nat.zero_le Q₀)
  have hQpos : 0 < Q := Nat.succ_pos Q₀
  have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  have hQ1 : (1 : ℝ) / (Q : ℝ) ≤ 1 := by
    rw [div_le_one hQposR]; exact_mod_cast hQ_ge
  have hQ_small : (2 * Cord * SX / (Q : ℝ)) / rIn < (F.δ * F.δ / 64) * ε := by
    have hQgt : (2 * Cord * SX / rIn) / ((F.δ * F.δ / 64) * ε) < (Q : ℝ) :=
      lt_of_lt_of_le hQ₀ (by exact_mod_cast Nat.le_succ Q₀)
    have hden_pos : 0 < (F.δ * F.δ / 64) * ε := by have := F.δ_pos; positivity
    have h1 := (div_lt_iff₀ hden_pos).mp hQgt
    rw [div_lt_iff₀ hrIn_pos, div_lt_iff₀ hQposR]
    have h2 : 2 * Cord * SX < ((F.δ * F.δ / 64) * ε) * (Q : ℝ) * rIn := by
      have hmul := mul_lt_mul_of_pos_right h1 hrIn_pos
      rw [div_mul_cancel₀ _ (ne_of_gt hrIn_pos)] at hmul
      linarith
    linarith
  let C_q : ℝ := 2 * ((Q ^ k : ℕ) : ℝ) * (C_coord * (2 / M.D.δ)) + Cord
  have hC_q_pos : 0 < C_q := by have := M.D.δ_pos; positivity
  refine ⟨Q, C_q, hQ_ge, hC_q_pos, fun v Y hv_pos hv_lim hv_Y hY_span hord ↦ ?_⟩
  obtain ⟨c, hc_eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hY_span
  have hdep : Y = ∑ i : Fin k, c i • X i := hc_eq.symm
  have hY_norm : ‖Y‖ ≤ 2 / M.D.δ := F.norm_oneParam_le hv_pos hv_Y
  have hc_bd : ∀ i : Fin k, |c i| ≤ C_coord * (2 / M.D.δ) := fun i ↦ by
    have h1 := hcoord c i
    rw [← hdep] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hY_norm (le_of_lt hC_coord_pos))
  let Mu : Fin k → ℕ → ℕ := fun i n ↦ ⌊(F.δ / 2) / gleasonNorm (S.B n) (u i n)⌋₊
  let Mv : ℕ → ℕ := fun n ↦ ⌊(F.δ / 2) / gleasonNorm (S.B n) (v n)⌋₊
  have hMu_top : ∀ i, Tendsto (fun n ↦ (Mu i n : ℝ)) (ultraFilter : Filter ℕ) atTop :=
    fun i ↦ (F.exists_oneParam_of_gleasonNorm_tendsto_zero (hu_pos i) (hu_lim i)).choose_spec.2.1
  have hMv_top : Tendsto (fun n ↦ (Mv n : ℝ)) (ultraFilter : Filter ℕ) atTop :=
    (F.exists_oneParam_of_gleasonNorm_tendsto_zero hv_pos hv_lim).choose_spec.2.1
  have hMu_prod := fun i ↦ rescale_prod_bounds_ultra F (hu_pos i) (hu_lim i)
  have hMv_prod := rescale_prod_bounds_ultra F hv_pos hv_lim
  have hMv_pos : ∀ᶠ n in (ultraFilter : Filter ℕ), (0 : ℝ) < (Mv n : ℝ) :=
    (tendsto_atTop.mp hMv_top 1).mono fun _ h ↦ by linarith
  have hMu_pos : ∀ i, ∀ᶠ n in (ultraFilter : Filter ℕ), (0 : ℝ) < (Mu i n : ℝ) :=
    fun i ↦ (tendsto_atTop.mp (hMu_top i) 1).mono fun _ h ↦ by linarith
  let θ : ℕ → Fin k → ℝ := fun n i ↦ c i * ((Mu i n : ℝ) / (Mv n : ℝ))
  have hdir : ∀ n, ∃ (p : ℕ) (q : Fin k → ℤ), 1 ≤ p ∧ p ≤ Q ^ k ∧
      ∀ i : Fin k, |(p : ℝ) * θ n i - (q i : ℝ)| ≤ (1 : ℝ) / (Q : ℝ) :=
    fun n ↦ exists_dirichlet_approx (θ n) hQpos
  let pn : ℕ → ℕ := fun n ↦ (hdir n).choose
  let q : Fin k → ℕ → ℤ := fun i n ↦ (hdir n).choose_spec.choose i
  have hpn_mem : ∀ n, pn n ∈ Finset.Icc 1 (Q ^ k) := fun n ↦ Finset.mem_Icc.mpr
    ⟨(hdir n).choose_spec.choose_spec.1, (hdir n).choose_spec.choose_spec.2.1⟩
  obtain ⟨p, hpIcc, hp_ev⟩ := exists_mem_finset_eventually_eq_ultra (Finset.Icc 1 (Q ^ k)) pn
    (Filter.Eventually.of_forall hpn_mem)
  have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hpIcc).1
  have hpQ : p ≤ Q ^ k := (Finset.mem_Icc.mp hpIcc).2
  have hq_err : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ i : Fin k, |(p : ℝ) * θ n i - (q i n : ℝ)| ≤ (1 : ℝ) / (Q : ℝ) :=
    hp_ev.mono fun n hpn i ↦ by rw [← hpn]; exact (hdir n).choose_spec.choose_spec.2.2 i
  have hq_size : ∀ i : Fin k, ∀ᶠ n in (ultraFilter : Filter ℕ),
      |(q i n : ℝ)| * gleasonNorm (S.B n) (u i n) ≤
        (2 * (p : ℝ) * |c i| + Cord) * gleasonNorm (S.B n) (v n) := fun i ↦ by
    refine (hq_err.and ((hMu_prod i).and (hMv_prod.and ((hord i).and hMv_pos)))).mono
      fun n ⟨herr, ⟨_, hMu_hi⟩, ⟨hMv_lo, _⟩, hordi, hMvp⟩ ↦ ?_
    have h1 : |(q i n : ℝ)| ≤ (p : ℝ) * |θ n i| + (1 : ℝ) / (Q : ℝ) := by
      have htri := abs_sub_abs_le_abs_sub ((q i n : ℝ)) ((p : ℝ) * θ n i)
      rw [abs_sub_comm, abs_mul, abs_of_nonneg (a := (p : ℝ)) (Nat.cast_nonneg p)] at htri
      linarith [herr i]
    have hθ_mul : |θ n i| * gleasonNorm (S.B n) (u i n) ≤
        2 * |c i| * gleasonNorm (S.B n) (v n) := by
      dsimp only [θ]
      rw [abs_mul, abs_div, abs_of_nonneg (a := (Mu i n : ℝ)) (Nat.cast_nonneg _),
        abs_of_pos hMvp]
      have hnum : (Mu i n : ℝ) * gleasonNorm (S.B n) (u i n) ≤
          2 * ((Mv n : ℝ) * gleasonNorm (S.B n) (v n)) := by linarith
      have hdiv : ((Mu i n : ℝ) / (Mv n : ℝ)) * gleasonNorm (S.B n) (u i n) ≤
          2 * gleasonNorm (S.B n) (v n) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hMvp]; linarith
      have := mul_le_mul_of_nonneg_left hdiv (abs_nonneg (c i))
      linarith
    have hgn_nn : 0 ≤ gleasonNorm (S.B n) (u i n) := gleasonNorm_nonneg _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hgn_nn
    have h3 : (1 : ℝ) / (Q : ℝ) * gleasonNorm (S.B n) (u i n) ≤
        Cord * gleasonNorm (S.B n) (v n) :=
      (mul_le_mul_of_nonneg_right hQ1 hgn_nn).trans (by linarith)
    have h4 : (p : ℝ) * (|θ n i| * gleasonNorm (S.B n) (u i n)) ≤
        (p : ℝ) * (2 * |c i| * gleasonNorm (S.B n) (v n)) :=
      mul_le_mul_of_nonneg_left hθ_mul (Nat.cast_nonneg p)
    linarith
  let rseq : Fin k → ℕ → ℝ := fun i n ↦
    ((q i n : ℝ) - (p : ℝ) * θ n i) * ((Mv n : ℝ) / (Mu i n : ℝ))
  have hr_lim_ex : ∀ i : Fin k,
      ∃ ρ ∈ Set.Icc (-(2 * Cord / (Q : ℝ))) (2 * Cord / (Q : ℝ)),
        Tendsto (rseq i) (ultraFilter : Filter ℕ) (𝓝 ρ) := fun i ↦ by
    refine exists_tendsto_ultraFilter_of_isCompact isCompact_Icc ?_
    refine (hq_err.and ((hMu_prod i).and (hMv_prod.and
        ((hord i).and (hv_pos.and (hMu_pos i)))))).mono
      fun n ⟨herr, ⟨hMu_lo, _⟩, ⟨_, hMv_hi⟩, hordi, hvp, hMup⟩ ↦ ?_
    have hratio : (Mv n : ℝ) / (Mu i n : ℝ) ≤ 2 * Cord := by
      rw [div_le_iff₀ hMup]
      have h1 : 2 * (Mu i n : ℝ) * gleasonNorm (S.B n) (u i n) ≤
          2 * (Mu i n : ℝ) * (Cord * gleasonNorm (S.B n) (v n)) :=
        mul_le_mul_of_nonneg_left hordi (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      have hmul : (Mv n : ℝ) * gleasonNorm (S.B n) (v n) ≤
          2 * Cord * (Mu i n : ℝ) * gleasonNorm (S.B n) (v n) := by linarith
      exact le_of_mul_le_mul_right hmul hvp
    have habs_r : |rseq i n| ≤ 2 * Cord / (Q : ℝ) := by
      dsimp only [rseq]
      rw [abs_mul, abs_sub_comm, abs_div,
        abs_of_nonneg (a := (Mv n : ℝ)) (Nat.cast_nonneg _), abs_of_pos hMup]
      calc |(p : ℝ) * θ n i - (q i n : ℝ)| * ((Mv n : ℝ) / (Mu i n : ℝ))
          ≤ ((1 : ℝ) / (Q : ℝ)) * (2 * Cord) :=
            mul_le_mul (herr i) hratio (div_nonneg (Nat.cast_nonneg _) (le_of_lt hMup))
              (div_nonneg zero_le_one (le_of_lt hQposR))
        _ = 2 * Cord / (Q : ℝ) := by ring
    exact abs_le.mp habs_r
  let ρ : Fin k → ℝ := fun i ↦ (hr_lim_ex i).choose
  have hρ_abs : ∀ i : Fin k, |ρ i| ≤ 2 * Cord / (Q : ℝ) :=
    fun i ↦ abs_le.mpr (hr_lim_ex i).choose_spec.1
  have hρ_lim : ∀ i : Fin k, Tendsto (rseq i) (ultraFilter : Filter ℕ) (𝓝 (ρ i)) :=
    fun i ↦ (hr_lim_ex i).choose_spec.2
  have hsmall := F.small_word_trotter_bch hCord hε hrIn_pos hrB_pos hQpos hp1
    hu_pos hu_X hv_pos hv_Y hMu_top hMv_top hMv_prod hdep hgle_exp hbch_list
    hq_size hρ_abs hρ_lim hQ_small
  refine ⟨p, q, hp1, hpQ, fun i ↦ (hq_size i).mono fun n hn ↦ hn.trans ?_, hsmall⟩
  refine mul_le_mul_of_nonneg_right ?_ (gleasonNorm_nonneg _ _)
  have hpQ' : (p : ℝ) ≤ ((Q ^ k : ℕ) : ℝ) := by exact_mod_cast hpQ
  have hci := hc_bd i
  have hmul : (p : ℝ) * |c i| ≤ ((Q ^ k : ℕ) : ℝ) * (C_coord * (2 / M.D.δ)) :=
    mul_le_mul hpQ' hci (abs_nonneg _) (Nat.cast_nonneg _)
  dsimp only [C_q]
  linarith

/-- **Uniform Separated-Set Cardinality Bound (Lie-Space Packing)**: for any infinitesimal positive
sequence `w` and parameters `R_mult > 0`, `c_sep > 0`, there exists `M_pig ≥ 1` such that a.e.
every finite `c_sep * ν(w n)`-separated subset of `{a | ν(a) ≤ R_mult * ν(w n)}` has cardinality
at most `M_pig`. -/
theorem FiniteGleasonFrame.exists_separated_card_bound (F : FiniteGleasonFrame S)
    {w : ∀ n, seq.G n}
    (hw_pos : ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (w n))
    (hw_lim : Tendsto (fun n ↦ gleasonNorm (S.B n) (w n)) (ultraFilter : Filter ℕ) (𝓝 0))
    {R_mult c_sep : ℝ} (hR : 0 < R_mult) (hc : 0 < c_sep) :
    ∃ M_pig : ℕ, 1 ≤ M_pig ∧ ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ A : Finset (seq.G n),
        (∀ a ∈ A, gleasonNorm (S.B n) a ≤ R_mult * gleasonNorm (S.B n) (w n)) →
        (∀ a ∈ A, ∀ b ∈ A, a ≠ b →
          c_sep * gleasonNorm (S.B n) (w n) ≤ gleasonNorm (S.B n) (a⁻¹ * b)) →
        A.card ≤ M_pig := by
  classical
  obtain ⟨rIn, hrIn_pos, hgle_exp⟩ := S.exists_gleasonNorm_le_of_projL_eq_exp
  obtain ⟨rB, hrB_pos, hbch_list⟩ := LieSpace.exists_exp_list_prod_close M.D
  let R_ball : ℝ := R_mult * (2 / M.D.δ) + 1
  have hR_ball_pos : 0 < R_ball := by have := M.D.δ_pos; positivity
  let ε_sep : ℝ := rIn * (F.δ * F.δ * c_sep / 32)
  have hε_pos : 0 < ε_sep := by have := F.δ_pos; positivity
  have hcomp : IsCompact (Metric.closedBall (0 : LieSpace M.D) R_ball) := by
    let _ : ProperSpace (LieSpace M.D) := FiniteDimensional.proper ℝ (LieSpace M.D)
    exact isCompact_closedBall 0 R_ball
  obtain ⟨s, hs_cov⟩ := hcomp.elim_finite_subcover
    (fun y : LieSpace M.D ↦ Metric.ball y (ε_sep / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self (by linarith)⟩)
  let M_pig : ℕ := max 1 s.card
  refine ⟨M_pig, le_max_left _ _, ?_⟩
  by_contra hnot
  have hbad : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∃ a : Fin (s.card + 1) → seq.G n,
        (∀ i : Fin (s.card + 1),
          gleasonNorm (S.B n) (a i) ≤ R_mult * gleasonNorm (S.B n) (w n)) ∧
        (∀ i j : Fin (s.card + 1), i ≠ j →
          c_sep * gleasonNorm (S.B n) (w n) ≤ gleasonNorm (S.B n) ((a i)⁻¹ * a j)) := by
    refine (Ultrafilter.eventually_not.mpr hnot).mono fun n hn ↦ ?_
    push Not at hn
    obtain ⟨A, hA_rad, hA_sep, hA_card⟩ := hn
    have hle : s.card + 1 ≤ A.card := by
      have : s.card ≤ M_pig := le_max_right 1 s.card; omega
    obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq hle
    let eB : Fin (s.card + 1) ≃ B := (B.equivFinOfCardEq hBcard).symm
    refine ⟨fun i ↦ (eB i).val, fun i ↦ hA_rad _ (hBA (eB i).property), fun i j hij ↦ ?_⟩
    exact hA_sep _ (hBA (eB i).property) _ (hBA (eB j).property)
      (fun hval ↦ hij (eB.injective (Subtype.ext hval)))
  let a : Fin (s.card + 1) → ∀ n, seq.G n := fun i n ↦
    if h : ∃ f : Fin (s.card + 1) → seq.G n,
        (∀ j, gleasonNorm (S.B n) (f j) ≤ R_mult * gleasonNorm (S.B n) (w n)) ∧
        (∀ j l, j ≠ l →
          c_sep * gleasonNorm (S.B n) (w n) ≤ gleasonNorm (S.B n) ((f j)⁻¹ * f l))
    then h.choose i else 1
  have ha_rad : ∀ i : Fin (s.card + 1), ∀ᶠ n in (ultraFilter : Filter ℕ),
      gleasonNorm (S.B n) (a i n) ≤ R_mult * gleasonNorm (S.B n) (w n) := fun i ↦
    hbad.mono fun n hn ↦ by
      simpa only [a, dite_eq_left_of_eq_true (eq_true hn)] using hn.choose_spec.1 i
  have ha_sep : ∀ i j : Fin (s.card + 1), i ≠ j → ∀ᶠ n in (ultraFilter : Filter ℕ),
      c_sep * gleasonNorm (S.B n) (w n) ≤ gleasonNorm (S.B n) ((a i n)⁻¹ * a j n) :=
    fun i j hij ↦ hbad.mono fun n hn ↦ by
      simpa only [a, dite_eq_left_of_eq_true (eq_true hn)] using hn.choose_spec.2 i j hij
  let CB : ℝ := 4 * M.D.cConj ^ 2 * M.D.cComm / M.D.δ
  have hCB_nn : 0 ≤ CB := div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (le_of_lt M.D.cComm_pos))
    (le_of_lt M.D.δ_pos)
  let Ctrot : ℝ := F.cConj ^ 2 * F.cConj * F.cComm * (2 * R_mult * (F.δ / 2)) ^ 2
  have hCtrot_nn : 0 ≤ Ctrot := mul_nonneg
    (mul_nonneg (mul_nonneg (pow_nonneg (le_trans zero_le_one F.cConj_ge_one) _)
      (le_trans zero_le_one F.cConj_ge_one)) (le_of_lt F.cComm_pos)) (sq_nonneg _)
  let Cquad : ℝ := Ctrot + (CB * (2 * R_ball) ^ 2 + 1) / rIn
  have hCquad_pos : 0 < Cquad := by
    have hnum : 0 < CB * (2 * R_ball) ^ 2 + 1 := by nlinarith [sq_nonneg (2 * R_ball)]
    have hdiv : 0 < (CB * (2 * R_ball) ^ 2 + 1) / rIn := div_pos hnum hrIn_pos
    linarith
  let t : ℝ := min (1 / (2 * R_mult))
    (min (rB / (4 * R_ball)) ((F.δ * F.δ * c_sep / 64) / Cquad))
  have ht_pos : 0 < t := lt_min (div_pos one_pos (by positivity))
    (lt_min (div_pos hrB_pos (by positivity))
      (div_pos (by have := F.δ_pos; positivity) hCquad_pos))
  have ht_R : 2 * R_mult * t ≤ 1 := by
    have h1 : t ≤ 1 / (2 * R_mult) := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * R_mult)
    rwa [mul_one_div_cancel (by positivity)] at h2
  have ht_rB : 2 * t * R_ball < rB := by
    have h1 : t ≤ rB / (4 * R_ball) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * R_ball)
    have hsimp : rB / (4 * R_ball) * (2 * R_ball) = rB / 2 := by
      field_simp [ne_of_gt hR_ball_pos]; ring
    linarith
  have ht_quad : Cquad * t < F.δ * F.δ * c_sep / 32 := by
    have h1 : t ≤ (F.δ * F.δ * c_sep / 64) / Cquad :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hCquad_pos)
    rw [mul_div_cancel₀ _ (ne_of_gt hCquad_pos)] at h2
    have hpos : 0 < F.δ * F.δ * c_sep := by have := F.δ_pos; positivity
    linarith
  let Mw : ℕ → ℕ := fun n ↦ ⌊(F.δ / 2) / gleasonNorm (S.B n) (w n)⌋₊
  have hMw_top : Tendsto (fun n ↦ (Mw n : ℝ)) (ultraFilter : Filter ℕ) atTop :=
    (F.exists_oneParam_of_gleasonNorm_tendsto_zero hw_pos hw_lim).choose_spec.2.1
  have hMw_prod := rescale_prod_bounds_ultra F hw_pos hw_lim
  have hMw_prod_lim := tendsto_rescale_prod_ultra F hw_pos hw_lim
  let N : ℕ → ℕ := fun n ↦ ⌊t * (Mw n : ℝ)⌋₊
  obtain ⟨hN_ratio, hN_bounds⟩ := tendsto_natFloor_mul_div_ultra ht_pos hMw_top
  have hvec_ex : ∀ i : Fin (s.card + 1),
      ∃ (g : M.liftSubgroup) (V : LieSpace M.D),
        ‖V‖ ≤ R_ball ∧
        UltraGroup.mk (fun n ↦ a i n ^ N n) = g.val.val ∧
        M.projL g = LieSpace.exp (t • V) := fun i ↦ by
    have hor : ∀ᶠ n in (ultraFilter : Filter ℕ),
        gleasonNorm (S.B n) (a i n) = 0 ∨ 0 < gleasonNorm (S.B n) (a i n) :=
      Filter.Eventually.of_forall fun n ↦ (eq_or_lt_of_le (gleasonNorm_nonneg _ _)).imp Eq.symm id
    rcases Ultrafilter.eventually_or.mp hor with hzero | hpos
    · have hlim0 : Tendsto (fun n ↦ gleasonNorm (S.B n) (a i n ^ N n))
          (ultraFilter : Filter ℕ) (𝓝 0) := by
        refine tendsto_const_nhds.congr' (hzero.mono fun n h0 ↦ ?_)
        have hle := gleasonNorm_pow_le (S.B n) (a i n) (N n)
        rw [h0, mul_zero] at hle
        exact (le_antisymm hle (gleasonNorm_nonneg _ _)).symm
      obtain ⟨g, hgeq, hg1⟩ := F.tendsto_gleasonNorm_zero_iff_projL_eq_one.mp hlim0
      exact ⟨g, 0, by simp [le_of_lt hR_ball_pos], hgeq, by rw [hg1, smul_zero, LieSpace.exp_zero]⟩
    · have halim : Tendsto (fun n ↦ gleasonNorm (S.B n) (a i n))
          (ultraFilter : Filter ℕ) (𝓝 0) := by
        refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
        have hsm := (Metric.tendsto_nhds.mp hw_lim) (ε / R_mult) (div_pos hε hR)
        refine ((ha_rad i).and hsm).mono fun n ⟨hrad, hwn⟩ ↦ ?_
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hwn ⊢
        have h1 := mul_lt_mul_of_pos_left hwn hR
        rw [mul_div_cancel₀ _ (ne_of_gt hR)] at h1
        exact lt_of_le_of_lt hrad h1
      obtain ⟨Xa, -, hMa_top, hXa⟩ := F.exists_oneParam_of_gleasonNorm_tendsto_zero hpos halim
      have hXa_norm : ‖Xa‖ ≤ 2 / M.D.δ := F.norm_oneParam_le hpos hXa
      let Ma : ℕ → ℕ := fun n ↦ ⌊(F.δ / 2) / gleasonNorm (S.B n) (a i n)⌋₊
      have hMa_prod_lim := tendsto_rescale_prod_ultra F hpos halim
      have hMa_pos : ∀ᶠ n in (ultraFilter : Filter ℕ), (0 : ℝ) < (Ma n : ℝ) :=
        (tendsto_atTop.mp hMa_top 1).mono fun _ h ↦ by linarith
      have hMw_pos : ∀ᶠ n in (ultraFilter : Filter ℕ), (0 : ℝ) < (Mw n : ℝ) :=
        (tendsto_atTop.mp hMw_top 1).mono fun _ h ↦ by linarith
      have hlam_mem : ∀ᶠ n in (ultraFilter : Filter ℕ),
          gleasonNorm (S.B n) (a i n) / gleasonNorm (S.B n) (w n) ∈ Set.Icc 0 R_mult := by
        refine ((ha_rad i).and hw_pos).mono fun n ⟨hrad, hwp⟩ ↦
          ⟨div_nonneg (gleasonNorm_nonneg _ _) (le_of_lt hwp), (div_le_iff₀ hwp).mpr hrad⟩
      obtain ⟨lam, hlam_Icc, hlam_lim⟩ :=
        exists_tendsto_ultraFilter_of_isCompact isCompact_Icc hlam_mem
      have hratio : Tendsto (fun n ↦ (((N n : ℕ) : ℤ) : ℝ) / (Ma n : ℝ))
          (ultraFilter : Filter ℕ) (𝓝 (t * lam)) := by
        have h1 := ((hN_ratio.mul hMw_prod_lim).div hMa_prod_lim (by linarith [F.δ_pos])).mul
          hlam_lim
        have hlim_eq : t * (F.δ / 2) / (F.δ / 2) * lam = t * lam := by
          field_simp [ne_of_gt F.δ_pos]
        rw [hlim_eq] at h1
        refine h1.congr' ?_
        refine (hpos.and (hw_pos.and (hMa_pos.and hMw_pos))).mono
          fun n ⟨hap, hwp, hMap, hMwp⟩ ↦ ?_
        dsimp only [N, Mw, Ma, Pi.div_apply]
        set mw : ℝ := (⌊(F.δ / 2) / gleasonNorm (S.B n) (w n)⌋₊ : ℝ)
        set ma : ℝ := (⌊(F.δ / 2) / gleasonNorm (S.B n) (a i n)⌋₊ : ℝ)
        have hmw_ne : mw ≠ 0 := ne_of_gt hMwp
        have hma_ne : ma ≠ 0 := ne_of_gt hMap
        push_cast
        field_simp [ne_of_gt hap, ne_of_gt hwp, hmw_ne, hma_ne]
      obtain ⟨g, hgeq, hgproj⟩ :=
        F.projL_zpow_of_tendsto_ratio hpos hMa_top (hXa (t * lam)) hratio
      refine ⟨g, lam • Xa, ?_, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam_Icc.1]
        have hmul := mul_le_mul hlam_Icc.2 hXa_norm (norm_nonneg Xa) (le_of_lt hR)
        dsimp only [R_ball]; linarith
      · rw [← hgeq]
        refine Quotient.sound (Filter.Eventually.of_forall fun n ↦ ?_)
        dsimp only; rw [zpow_natCast]
      · rw [hgproj, smul_smul]
  let g_a : Fin (s.card + 1) → M.liftSubgroup := fun i ↦ (hvec_ex i).choose
  let V : Fin (s.card + 1) → LieSpace M.D := fun i ↦ (hvec_ex i).choose_spec.choose
  have hV_ball : ∀ i, ‖V i‖ ≤ R_ball := fun i ↦ (hvec_ex i).choose_spec.choose_spec.1
  have hga_eq : ∀ i, UltraGroup.mk (fun n ↦ a i n ^ N n) = (g_a i).val.val :=
    fun i ↦ (hvec_ex i).choose_spec.choose_spec.2.1
  have hga_proj : ∀ i, M.projL (g_a i) = LieSpace.exp (t • V i) :=
    fun i ↦ (hvec_ex i).choose_spec.choose_spec.2.2
  have hV_mem_s : ∀ i : Fin (s.card + 1), ∃ y ∈ s, V i ∈ Metric.ball y (ε_sep / 2) := fun i ↦ by
    have hmem : V i ∈ Metric.closedBall (0 : LieSpace M.D) R_ball := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hV_ball i
    have hcov := hs_cov hmem
    simp only [Set.mem_iUnion] at hcov
    obtain ⟨y, hy, hball⟩ := hcov
    exact ⟨y, hy, hball⟩
  let bucket : Fin (s.card + 1) → s := fun i ↦ ⟨(hV_mem_s i).choose, (hV_mem_s i).choose_spec.1⟩
  have hcard_lt : Fintype.card s < Fintype.card (Fin (s.card + 1)) := by simp
  obtain ⟨i, j, hij, hbuck⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard_lt
  have hV_close : ‖V j - V i‖ < ε_sep := by
    have hi_ball : dist (V i) (bucket i).val < ε_sep / 2 := (hV_mem_s i).choose_spec.2
    have hj_ball : dist (V j) (bucket j).val < ε_sep / 2 := (hV_mem_s j).choose_spec.2
    rw [hbuck] at hi_ball
    rw [← dist_eq_norm]
    have htri := dist_triangle_right (V j) (V i) (bucket j).val
    linarith
  let gz : M.liftSubgroup := (g_a i)⁻¹ * g_a j
  let z : ∀ n, seq.G n := fun n ↦ ((a i n)⁻¹) ^ N n * (a j n) ^ N n
  have hgz_eq : UltraGroup.mk z = gz.val.val := by
    have h1 : gz.val.val = ((g_a i).val.val)⁻¹ * (g_a j).val.val := rfl
    rw [h1, ← hga_eq i, ← hga_eq j]
    refine Quotient.sound (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only [z]; rw [inv_pow]
  let xs : List (LieSpace M.D) := [-(t • V i), t • V j]
  have hgz_proj : M.projL gz = (xs.map LieSpace.exp).prod := by
    dsimp only [gz, xs]
    rw [map_mul, map_inv, hga_proj i, hga_proj j, ← LieSpace.exp_neg]
    simp
  have hxs_norm : (xs.map (‖·‖)).sum ≤ 2 * t * R_ball := by
    dsimp only [xs]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, norm_neg,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    have h1 := mul_le_mul_of_nonneg_left (hV_ball i) (le_of_lt ht_pos)
    have h2 := mul_le_mul_of_nonneg_left (hV_ball j) (le_of_lt ht_pos)
    linarith
  obtain ⟨Z, hZ_exp, hZ_err⟩ := hbch_list xs (lt_of_le_of_lt hxs_norm ht_rB)
  have hxs_sum : xs.sum = t • (V j - V i) := by
    dsimp only [xs]; simp [smul_sub]; abel
  let Rt : ℝ := t * ε_sep + (CB * (2 * R_ball) ^ 2 + 1) * t ^ 2
  have hRt_pos : 0 < Rt := by
    have h1 : 0 < t * ε_sep := mul_pos ht_pos hε_pos
    have h2 : 0 ≤ (CB * (2 * R_ball) ^ 2 + 1) * t ^ 2 :=
      mul_nonneg (by nlinarith [sq_nonneg (2 * R_ball)]) (sq_nonneg t)
    linarith
  have hZ_lt : ‖Z‖ < Rt := by
    have htri : ‖Z‖ ≤ ‖Z - xs.sum‖ + ‖xs.sum‖ := by
      simpa [sub_add_cancel] using norm_add_le (Z - xs.sum) xs.sum
    have hsum_lt : ‖xs.sum‖ < t * ε_sep := by
      rw [hxs_sum, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      exact mul_lt_mul_of_pos_left hV_close ht_pos
    have hsq_le : CB * ((xs.map (‖·‖)).sum) ^ 2 ≤ CB * (2 * R_ball) ^ 2 * t ^ 2 := by
      have hnn : 0 ≤ (xs.map (‖·‖)).sum := List.sum_nonneg fun r hr ↦ by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hr; exact norm_nonneg y
      have h1 := pow_le_pow_left₀ hnn hxs_norm 2
      have h2 := mul_le_mul_of_nonneg_left h1 hCB_nn
      have h3 : CB * (2 * t * R_ball) ^ 2 = CB * (2 * R_ball) ^ 2 * t ^ 2 := by ring
      linarith
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    dsimp only [Rt]
    linarith
  have hz_norm : ∀ᶠ n in (ultraFilter : Filter ℕ), gleasonNorm (S.B n) (z n) ≤ Rt / rIn :=
    hgle_exp gz z hgz_eq Z (hgz_proj.trans hZ_exp) Rt hRt_pos hZ_lt
  have hcontra : ∀ᶠ n in (ultraFilter : Filter ℕ), False := by
    refine (S.B_props.and (F.escape_sum.and (F.conj_le.and (F.comm_le.and
        (hMw_prod.and (hN_bounds.and ((ha_rad i).and ((ha_rad j).and
        ((ha_sep i j hij).and hz_norm))))))))).mono
      fun n ⟨⟨_, h1B, hBinv⟩, hδn, hconjn, hcommn,
        ⟨hMw_lo, hMw_hi⟩, ⟨hN_lo, hN_hi⟩, hri, hrj, hsep, hzn⟩ ↦ ?_
    let L : List (seq.G n) := [(a i n)⁻¹, a j n]
    have hL_prod : L.prod = (a i n)⁻¹ * a j n := by simp [L]
    have hL_map : (L.map (· ^ N n)).prod = z n := by simp [L, z]
    have hL_sum : (L.map (gleasonNorm (S.B n))).sum ≤
        2 * R_mult * gleasonNorm (S.B n) (w n) := by
      simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        gleasonNorm_inv hBinv]
      linarith
    have hL_nn : 0 ≤ (L.map (gleasonNorm (S.B n))).sum := List.sum_nonneg fun r hr ↦ by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr; exact gleasonNorm_nonneg _ x
    have hNL_le : (N n : ℝ) * (L.map (gleasonNorm (S.B n))).sum ≤
        2 * R_mult * t * (F.δ / 2) := by
      calc (N n : ℝ) * (L.map (gleasonNorm (S.B n))).sum
          ≤ (t * (Mw n : ℝ)) * (2 * R_mult * gleasonNorm (S.B n) (w n)) :=
            mul_le_mul hN_hi hL_sum hL_nn (mul_nonneg (le_of_lt ht_pos) (Nat.cast_nonneg _))
        _ = 2 * R_mult * t * ((Mw n : ℝ) * gleasonNorm (S.B n) (w n)) := by ring
        _ ≤ 2 * R_mult * t * (F.δ / 2) :=
            mul_le_mul_of_nonneg_left hMw_hi (by positivity)
    have hNL_lt : (N n : ℝ) * (L.map (gleasonNorm (S.B n))).sum < F.δ := by
      have h1 : 2 * R_mult * t * (F.δ / 2) ≤ 1 * (F.δ / 2) :=
        mul_le_mul_of_nonneg_right ht_R (by linarith [F.δ_pos])
      linarith [F.δ_pos]
    have htr := gleasonNorm_list_prod_pow_mul_inv_le F.cConj_ge_one (le_of_lt F.cComm_pos)
      hδn hconjn hcommn hNL_lt
    rw [hL_prod, hL_map] at htr
    have hlen : L.length = 2 := rfl
    rw [hlen] at htr
    have hsq_le : ((N n : ℝ) * (L.map (gleasonNorm (S.B n))).sum) ^ 2 ≤
        (2 * R_mult * t * (F.δ / 2)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hL_nn) hNL_le 2
    have hfac_nn : 0 ≤ F.cConj ^ 2 * F.cConj * F.cComm :=
      mul_nonneg (mul_nonneg (pow_nonneg (le_trans zero_le_one F.cConj_ge_one) _)
        (le_trans zero_le_one F.cConj_ge_one)) (le_of_lt F.cComm_pos)
    have htr' : gleasonNorm (S.B n) (((a i n)⁻¹ * a j n) ^ N n * (z n)⁻¹) ≤ Ctrot * t ^ 2 := by
      calc gleasonNorm (S.B n) (((a i n)⁻¹ * a j n) ^ N n * (z n)⁻¹)
          ≤ F.cConj ^ 2 * (N n : ℝ) ^ 2 * F.cConj * F.cComm *
              ((L.map (gleasonNorm (S.B n))).sum) ^ 2 := htr
        _ = (F.cConj ^ 2 * F.cConj * F.cComm) *
              ((N n : ℝ) * (L.map (gleasonNorm (S.B n))).sum) ^ 2 := by ring
        _ ≤ (F.cConj ^ 2 * F.cConj * F.cComm) * (2 * R_mult * t * (F.δ / 2)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_le hfac_nn
        _ = Ctrot * t ^ 2 := by dsimp only [Ctrot]; ring
    have hNprod_le : (N n : ℝ) * gleasonNorm (S.B n) ((a i n)⁻¹ * a j n) ≤ F.δ / 2 := by
      have h1 : (N n : ℝ) * gleasonNorm (S.B n) ((a i n)⁻¹ * a j n) ≤
          (N n : ℝ) * (L.map (gleasonNorm (S.B n))).sum :=
        mul_le_mul_of_nonneg_left (hL_prod ▸ gleasonNorm_list_prod_le (S.B n) L)
          (Nat.cast_nonneg _)
      have h2 : 2 * R_mult * t * (F.δ / 2) ≤ 1 * (F.δ / 2) :=
        mul_le_mul_of_nonneg_right ht_R (by linarith [F.δ_pos])
      linarith
    have hpow_ge := gleasonNorm_pow_ge_of_escape_sum h1B hδn hNprod_le
    have hlo : (F.δ * F.δ * c_sep / 16) * t ≤
        gleasonNorm (S.B n) (((a i n)⁻¹ * a j n) ^ N n) := by
      have hNsep : (F.δ / 8) * c_sep * t ≤
          (N n : ℝ) * gleasonNorm (S.B n) ((a i n)⁻¹ * a j n) := by
        have h1 : (t * (Mw n : ℝ) / 2) * (c_sep * gleasonNorm (S.B n) (w n)) ≤
            (N n : ℝ) * gleasonNorm (S.B n) ((a i n)⁻¹ * a j n) :=
          mul_le_mul hN_lo hsep (mul_nonneg (le_of_lt hc) (gleasonNorm_nonneg _ _))
            (Nat.cast_nonneg _)
        have h2 : (t * c_sep / 2) * (F.δ / 4) ≤
            (t * c_sep / 2) * ((Mw n : ℝ) * gleasonNorm (S.B n) (w n)) :=
          mul_le_mul_of_nonneg_left hMw_lo (by positivity)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hNsep (by linarith [F.δ_pos] : 0 ≤ F.δ / 2)
      linarith
    have hhi : gleasonNorm (S.B n) (((a i n)⁻¹ * a j n) ^ N n) ≤
        Ctrot * t ^ 2 + Rt / rIn := by
      have hmul : ((a i n)⁻¹ * a j n) ^ N n =
          (((a i n)⁻¹ * a j n) ^ N n * (z n)⁻¹) * z n := (inv_mul_cancel_right _ _).symm
      have htri : gleasonNorm (S.B n) (((a i n)⁻¹ * a j n) ^ N n) ≤
          gleasonNorm (S.B n) (((a i n)⁻¹ * a j n) ^ N n * (z n)⁻¹) +
            gleasonNorm (S.B n) (z n) := by
        conv_lhs => rw [hmul]
        exact gleasonNorm_mul_le (S.B n) _ _
      linarith
    have hhi_eq : Ctrot * t ^ 2 + Rt / rIn =
        (F.δ * F.δ * c_sep / 32 + Cquad * t) * t := by
      dsimp only [Rt, Cquad, ε_sep]
      field_simp [ne_of_gt hrIn_pos]
      ring
    have hlt : (F.δ * F.δ * c_sep / 32 + Cquad * t) * t <
        (F.δ * F.δ * c_sep / 16) * t := by
      have h1 : F.δ * F.δ * c_sep / 32 + Cquad * t < F.δ * F.δ * c_sep / 16 := by linarith
      exact mul_lt_mul_of_pos_right h1 ht_pos
    linarith
  exact hcontra.exists.choose_spec

end UniformReduction

end Group
