module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs

import PaperLib.Probability.SingularSPDE.WholeLineSHE.DyadicChaining
import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshCalculus
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshIntegral
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshShift

/-!
# Box Gluing and Pathwise Uniqueness for Whole-Line and Narrow-Wedge Mild SHE

Under standard Lean axioms, continuous-modification gluing from `[0, 1]^2` onto `[0, T] × ℝ` and
`(0, T] × ℝ`,
together with pathwise uniqueness for whole-line mild SHE solutions (under `HasExpGrowthBound`)
and narrow-wedge ($\delta_0$) mild SHE solutions via countable rational suprema, Fatou's lemma,
and the Volterra–Gronwall inequalities.
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Box Gluing of 2D Continuous Modifications -/

section BoxGluing

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma rat_exists_seq_tendsto (y : ℝ) :
    ∃ q : ℕ → ℚ, Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 y) := by
  have hex : ∀ n : ℕ, ∃ q : ℚ, y < (q : ℝ) ∧ (q : ℝ) < y + 1 / ((n : ℝ) + 1) := fun n ↦
    exists_rat_btwn (lt_add_of_pos_right y (by positivity))
  choose q hq using hex
  refine ⟨q, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n ↦ (hq n).1.le) (fun n ↦ (hq n).2.le)⟩
  have h0 : Tendsto (fun n : ℕ ↦ y + 1 / ((n : ℝ) + 1)) atTop (𝓝 (y + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [add_zero] using h0

private lemma continuousOn_biUnion_finset_of_isClosed {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {ι : Type*}
    {f : X → Y} {S : ι → Set X} (F : Finset ι)
    (hcl : ∀ i ∈ F, IsClosed (S i)) (hcont : ∀ i ∈ F, ContinuousOn f (S i)) :
    ContinuousOn f (⋃ i ∈ F, S i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [continuousOn_empty]
  | @insert a s ha ih =>
    have hcl_a : IsClosed (S a) := hcl a (Finset.mem_insert_self a s)
    have hcl_s : IsClosed (⋃ i ∈ s, S i) :=
      isClosed_biUnion_finset fun i hi ↦ hcl i (Finset.mem_insert_of_mem hi)
    have hcont_a : ContinuousOn f (S a) := hcont a (Finset.mem_insert_self a s)
    have hcont_s : ContinuousOn f (⋃ i ∈ s, S i) :=
      ih (fun i hi ↦ hcl i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hcont i (Finset.mem_insert_of_mem hi))
    have hunion : (⋃ i ∈ insert a s, S i) = S a ∪ ⋃ i ∈ s, S i := by
      ext x; simp
    rw [hunion]
    exact (continuousOn_union_iff_of_isClosed hcl_a hcl_s).mpr ⟨hcont_a, hcont_s⟩

/-- **Box-gluing continuous modification on $[0, T] \times \mathbb{R}$**: if a measurable process
$X$ on $[0, T] \times \mathbb{R}$ satisfies 2D Kolmogorov moment bounds on each spatial strip
$[0, T] \times [k, k + 1]$ ($k \in \mathbb{Z}$) with exponent $q > 2$ and moment $2m \ge 2$, then
$X$ admits a measurable continuous modification
$Y : \Omega \to C([0, T], C(\mathbb{R}, \mathbb{R}))$. -/
theorem exists_continuous_modification_Icc_real {μ : Measure Ω} {T : ℝ} (hT : 0 < T)
    {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 2 < q) (A : ℤ → ℝ) (hA : ∀ k : ℤ, 0 ≤ A k)
    {X : Icc (0 : ℝ) T → ℝ → Ω → ℝ}
    (hX_meas : ∀ t x, Measurable (X t x))
    (hX_lp : ∀ t x, MemLp (X t x) (2 * m : ℕ) μ)
    (hX_inc : ∀ (k : ℤ) (t₁ t₂ : Icc (0 : ℝ) T) (x₁ x₂ : ℝ),
      x₁ ∈ Icc (k : ℝ) ((k : ℝ) + 1) → x₂ ∈ Icc (k : ℝ) ((k : ℝ) + 1) →
      ∫ om, (X t₁ x₁ om - X t₂ x₂ om) ^ (2 * m) ∂μ ≤
        A k * (|t₁.val - t₂.val| + |x₁ - x₂|) ^ q) :
    ∃ Y : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)),
      Measurable Y ∧ ∀ (t : Icc (0 : ℝ) T) (x : ℝ), (fun om ↦ Y om t x) =ᵐ[μ] X t x := by
  classical
  let L : ℝ := max T 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right T 1)
  have hT_le_L : T ≤ L := le_max_left T 1
  have h1_le_L : (1 : ℝ) ≤ L := le_max_right T 1
  let mapBox : ℤ → (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → Icc (0 : ℝ) T × ℝ := fun k p ↦
    (⟨T * p.1.val, mul_nonneg hT.le p.1.property.1, mul_le_of_le_one_right hT.le p.1.property.2⟩,
      (k : ℝ) + p.2.val)
  have hbox : ∀ k : ℤ, ∃ Yk : Ω → C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, ℝ),
      Measurable Yk ∧ ∀ p, (fun om ↦ Yk om p) =ᵐ[μ] X (mapBox k p).1 (mapBox k p).2 := by
    intro k
    have hAk : 0 ≤ A k * L ^ q := mul_nonneg (hA k) (Real.rpow_nonneg hL_pos.le q)
    obtain ⟨Yk, hYk_m, hYk_mod, -⟩ := exists_continuous_modification_unitSquare (μ := μ) hm hq hAk
      (X := fun p om ↦ X (mapBox k p).1 (mapBox k p).2 om)
      (fun p ↦ hX_meas _ _) (fun p ↦ hX_lp _ _) (fun p₁ p₂ ↦ by
        have hx1 : (mapBox k p₁).2 ∈ Icc (k : ℝ) ((k : ℝ) + 1) :=
          ⟨by dsimp only [mapBox]; linarith [p₁.2.property.1],
            by dsimp only [mapBox]; linarith [p₁.2.property.2]⟩
        have hx2 : (mapBox k p₂).2 ∈ Icc (k : ℝ) ((k : ℝ) + 1) :=
          ⟨by dsimp only [mapBox]; linarith [p₂.2.property.1],
            by dsimp only [mapBox]; linarith [p₂.2.property.2]⟩
        refine (hX_inc k (mapBox k p₁).1 (mapBox k p₂).1 (mapBox k p₁).2 (mapBox k p₂).2
          hx1 hx2).trans ?_
        have hd : |(mapBox k p₁).1.val - (mapBox k p₂).1.val| +
            |(mapBox k p₁).2 - (mapBox k p₂).2| ≤
            L * (|p₁.1.val - p₂.1.val| + |p₁.2.val - p₂.2.val|) := by
          dsimp only [mapBox]
          rw [← mul_sub, abs_mul, abs_of_pos hT, add_sub_add_left_eq_sub]
          nlinarith [abs_nonneg (p₁.1.val - p₂.1.val), abs_nonneg (p₁.2.val - p₂.2.val)]
        calc A k * (|(mapBox k p₁).1.val - (mapBox k p₂).1.val| +
              |(mapBox k p₁).2 - (mapBox k p₂).2|) ^ q
            ≤ A k * (L * (|p₁.1.val - p₂.1.val| + |p₁.2.val - p₂.2.val|)) ^ q :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (add_nonneg (abs_nonneg _) (abs_nonneg _)) hd (by linarith))
                (hA k)
          _ = A k * L ^ q * (|p₁.1.val - p₂.1.val| + |p₁.2.val - p₂.2.val|) ^ q := by
              rw [Real.mul_rpow hL_pos.le (add_nonneg (abs_nonneg _) (abs_nonneg _)), mul_assoc])
    exact ⟨Yk, hYk_m, hYk_mod⟩
  choose Yk hYk_m hYk_mod using hbox
  obtain ⟨Q, hQ_cnt, hQ_dense⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) 1)
  let u0 : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let u1 : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let G : Set Ω := ⋂ k : ℤ, ⋂ u ∈ Q, {om | Yk k om (u, u1) = Yk (k + 1) om (u, u0)}
  have hG_meas : MeasurableSet G :=
    MeasurableSet.iInter fun k ↦ MeasurableSet.biInter hQ_cnt fun u _ ↦
      measurableSet_eq_fun ((continuous_eval_const (u, u1)).measurable.comp (hYk_m k))
        ((continuous_eval_const (u, u0)).measurable.comp (hYk_m (k + 1)))
  have hG_ae : ∀ᵐ om ∂μ, om ∈ G := by
    simp only [G, mem_iInter, mem_ofPred_eq]
    rw [ae_all_iff]; intro k
    rw [ae_ball_iff hQ_cnt]; intro u _
    have hpt : mapBox k (u, u1) = mapBox (k + 1) (u, u0) := by
      ext
      · rfl
      · simp [mapBox, u0, u1]
    have h1 := hYk_mod k (u, u1)
    have h2 := hYk_mod (k + 1) (u, u0)
    rw [hpt] at h1
    exact h1.trans h2.symm
  have hglue : ∀ om ∈ G, ∀ (k : ℤ) (u : Icc (0 : ℝ) 1), Yk k om (u, u1) = Yk (k + 1) om (u, u0) :=
    fun om hom k u ↦ by
      have hcl : IsClosed {v : Icc (0 : ℝ) 1 | Yk k om (v, u1) = Yk (k + 1) om (v, u0)} :=
        isClosed_eq ((Yk k om).continuous.comp (continuous_id.prodMk continuous_const))
          ((Yk (k + 1) om).continuous.comp (continuous_id.prodMk continuous_const))
      have hsub : Q ⊆ {v : Icc (0 : ℝ) 1 | Yk k om (v, u1) = Yk (k + 1) om (v, u0)} :=
        fun v hv ↦ by
          simp only [G, mem_iInter, mem_ofPred_eq] at hom
          exact hom k v hv
      have hu_mem : u ∈ closure Q := by rw [hQ_dense.closure_eq]; trivial
      exact hcl.closure_subset_iff.mpr hsub hu_mem
  let tUnit : Icc (0 : ℝ) T → Icc (0 : ℝ) 1 := fun t ↦
    ⟨t.val / T, div_nonneg t.property.1 hT.le, (div_le_one hT).mpr t.property.2⟩
  let rawFun : Ω → (Icc (0 : ℝ) T × ℝ) → ℝ := fun om p ↦
    Yk ⌊p.2⌋ om (tUnit p.1,
      ⟨p.2 - (⌊p.2⌋ : ℝ), sub_nonneg.mpr (Int.floor_le p.2),
        sub_le_iff_le_add'.mpr (Int.lt_floor_add_one p.2).le⟩)
  have hraw_box : ∀ om ∈ G, ∀ (k : ℤ) (p : Icc (0 : ℝ) T × ℝ)
      (hp : p.2 ∈ Icc (k : ℝ) ((k : ℝ) + 1)),
      rawFun om p = Yk k om (tUnit p.1,
        ⟨p.2 - (k : ℝ), sub_nonneg.mpr hp.1, sub_le_iff_le_add'.mpr hp.2⟩) := by
    intro om hom k p hp
    rcases lt_or_eq_of_le hp.2 with hlt | heq
    · have hfl : ⌊p.2⌋ = k := Int.floor_eq_iff.mpr ⟨hp.1, hlt⟩
      dsimp only [rawFun]
      have harg : (⟨p.2 - (⌊p.2⌋ : ℝ), sub_nonneg.mpr (Int.floor_le p.2),
          sub_le_iff_le_add'.mpr (Int.lt_floor_add_one p.2).le⟩ : Icc (0 : ℝ) 1) =
          ⟨p.2 - (k : ℝ), sub_nonneg.mpr hp.1, sub_le_iff_le_add'.mpr hp.2⟩ := by
        ext; simp [hfl]
      rw [harg, hfl]
    · have hfl : ⌊p.2⌋ = k + 1 := by
        rw [heq]; exact_mod_cast Int.floor_intCast (k + 1)
      dsimp only [rawFun]
      have harg : (⟨p.2 - (⌊p.2⌋ : ℝ), sub_nonneg.mpr (Int.floor_le p.2),
            sub_le_iff_le_add'.mpr (Int.lt_floor_add_one p.2).le⟩ : Icc (0 : ℝ) 1) = u0 := by
        ext; dsimp only [u0]; rw [hfl, heq]; push_cast; ring
      have harg1 : (⟨p.2 - (k : ℝ), sub_nonneg.mpr hp.1,
            sub_le_iff_le_add'.mpr hp.2⟩ : Icc (0 : ℝ) 1) = u1 := by
        ext; dsimp only [u1]; rw [heq]; ring
      rw [harg, harg1, hfl, ← hglue om hom k (tUnit p.1)]
  have hraw_cont : ∀ om ∈ G, Continuous (rawFun om) := fun om hom ↦ by
    let R : ℤ → Set (Icc (0 : ℝ) T × ℝ) := fun k ↦ {p | p.2 ∈ Icc (k : ℝ) ((k : ℝ) + 1)}
    have hR_cl : ∀ k : ℤ, IsClosed (R k) := fun k ↦ isClosed_Icc.preimage continuous_snd
    have hR_cont : ∀ k : ℤ, ContinuousOn (rawFun om) (R k) := fun k ↦ by
      let clampX : ℝ → Icc (0 : ℝ) 1 := fun x ↦
        ⟨max 0 (min 1 (x - (k : ℝ))), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hclamp_cont : Continuous clampX := by fun_prop
      have ht_cont : Continuous tUnit := by fun_prop
      have hg_cont : Continuous (fun p : Icc (0 : ℝ) T × ℝ ↦
          Yk k om (tUnit p.1, clampX p.2)) :=
        (Yk k om).continuous.comp ((ht_cont.comp continuous_fst).prodMk
          (hclamp_cont.comp continuous_snd))
      refine hg_cont.continuousOn.congr fun p hp ↦ ?_
      rw [hraw_box om hom k p hp]
      congr 1; ext
      · rfl
      · dsimp only [clampX]
        rw [min_eq_right (sub_le_iff_le_add'.mpr hp.2), max_eq_right (sub_nonneg.mpr hp.1)]
    rw [continuous_iff_continuousAt]
    intro p₀
    let k₀ : ℤ := ⌊p₀.2⌋
    have hcont_u : ContinuousOn (rawFun om) (R (k₀ - 1) ∪ R k₀) :=
      (continuousOn_union_iff_of_isClosed (hR_cl (k₀ - 1)) (hR_cl k₀)).mpr
        ⟨hR_cont (k₀ - 1), hR_cont k₀⟩
    have hnhds : {p : Icc (0 : ℝ) T × ℝ |
        ((k₀ - 1 : ℤ) : ℝ) < p.2 ∧ p.2 < (k₀ : ℝ) + 1} ∈ 𝓝 p₀ :=
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)).mem_nhds
        ⟨by change ((k₀ - 1 : ℤ) : ℝ) < p₀.2
            rw [Int.cast_sub, Int.cast_one]
            exact (sub_one_lt (k₀ : ℝ)).trans_le (Int.floor_le p₀.2),
          Int.lt_floor_add_one p₀.2⟩
    refine hcont_u.continuousAt (Filter.mem_of_superset hnhds fun p hp ↦ ?_)
    rcases le_or_gt p.2 (k₀ : ℝ) with hle | hgt
    · left; exact ⟨hp.1.le, by push_cast; linarith⟩
    · right; exact ⟨hgt.le, hp.2.le⟩
  let Y : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)) := fun om ↦
    if hom : om ∈ G then ContinuousMap.curry ⟨rawFun om, hraw_cont om hom⟩ else 0
  have hY_meas : Measurable Y := by
    rw [ContinuousMap.measurable_iff_eval]; intro t
    rw [ContinuousMap.measurable_iff_eval]; intro x
    let v_x : Icc (0 : ℝ) 1 := ⟨x - (⌊x⌋ : ℝ), sub_nonneg.mpr (Int.floor_le x),
      sub_le_iff_le_add'.mpr (Int.lt_floor_add_one x).le⟩
    have heq : (fun om ↦ Y om t x) = G.indicator (fun om ↦ Yk ⌊x⌋ om (tUnit t, v_x)) := by
      ext om
      by_cases hom : om ∈ G
      · rw [indicator_of_mem hom]; dsimp only [Y]; rw [dite_eq_left hom]; rfl
      · rw [indicator_of_notMem hom]; dsimp only [Y]; rw [dite_eq_right hom]; rfl
    rw [heq]
    exact ((continuous_eval_const (tUnit t, v_x)).measurable.comp (hYk_m ⌊x⌋)).indicator hG_meas
  refine ⟨Y, hY_meas, fun t x ↦ ?_⟩
  let v_x : Icc (0 : ℝ) 1 := ⟨x - (⌊x⌋ : ℝ), sub_nonneg.mpr (Int.floor_le x),
    sub_le_iff_le_add'.mpr (Int.lt_floor_add_one x).le⟩
  have hmap : mapBox ⌊x⌋ (tUnit t, v_x) = (t, x) := by
    ext
    · dsimp only [mapBox, tUnit]; exact mul_div_cancel₀ t.val hT.ne'
    · dsimp only [mapBox, v_x]; ring
  filter_upwards [hG_ae, hYk_mod ⌊x⌋ (tUnit t, v_x)] with om hom hmod
  dsimp only [Y]; rw [dite_eq_left hom]
  change rawFun om (t, x) = X t x om
  rw [hmap] at hmod
  exact hmod

/-- **Box-gluing continuous modification on $(0, T] \times \mathbb{R}$**: if a measurable process
$X$ on $(0, T] \times \mathbb{R}$ satisfies 2D Kolmogorov moment bounds on every compact rectangle
$[T / (j + 2), T / (j + 1)] \times [k, k + 1]$ ($j \in \mathbb{N}, k \in \mathbb{Z}$) with
exponent $q > 2$ and moment $2m \ge 2$, then $X$ admits a measurable continuous modification
$Y : \Omega \to C((0, T], C(\mathbb{R}, \mathbb{R}))$. -/
theorem exists_continuous_modification_Ioc_real {μ : Measure Ω} {T : ℝ} (hT : 0 < T)
    {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 2 < q) (A : ℕ → ℤ → ℝ) (hA : ∀ j k, 0 ≤ A j k)
    {X : Ioc (0 : ℝ) T → ℝ → Ω → ℝ}
    (hX_meas : ∀ t x, Measurable (X t x))
    (hX_lp : ∀ t x, MemLp (X t x) (2 * m : ℕ) μ)
    (hX_inc : ∀ (j : ℕ) (k : ℤ) (t₁ t₂ : Ioc (0 : ℝ) T) (x₁ x₂ : ℝ),
      t₁.val ∈ Icc (T / (j + 2 : ℝ)) (T / (j + 1 : ℝ)) →
      t₂.val ∈ Icc (T / (j + 2 : ℝ)) (T / (j + 1 : ℝ)) →
      x₁ ∈ Icc (k : ℝ) ((k : ℝ) + 1) → x₂ ∈ Icc (k : ℝ) ((k : ℝ) + 1) →
      ∫ om, (X t₁ x₁ om - X t₂ x₂ om) ^ (2 * m) ∂μ ≤
        A j k * (|t₁.val - t₂.val| + |x₁ - x₂|) ^ q) :
    ∃ Y : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)),
      Measurable Y ∧ ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), (fun om ↦ Y om t x) =ᵐ[μ] X t x := by
  classical
  let aPt : ℕ → ℝ := fun j ↦ T / ((j : ℝ) + 2)
  let bPt : ℕ → ℝ := fun j ↦ T / ((j : ℝ) + 1)
  have ha_pos : ∀ j, 0 < aPt j := fun j ↦ div_pos hT (by positivity)
  have hb_le_T : ∀ j, bPt j ≤ T := fun j ↦
    div_le_self hT.le (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have ha_lt_b : ∀ j, aPt j < bPt j := fun j ↦
    div_lt_div_of_pos_left hT (by positivity) (by linarith)
  have hb_succ : ∀ j, bPt (j + 1) = aPt j := fun j ↦ by
    dsimp only [aPt, bPt]; push_cast; ring
  have hL_pos : ∀ j, 0 < max (bPt j - aPt j) 1 := fun j ↦
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let mapBox : ℕ → ℤ → (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → Ioc (0 : ℝ) T × ℝ := fun j k p ↦
    (⟨aPt j + (bPt j - aPt j) * p.1.val,
      add_pos_of_pos_of_nonneg (ha_pos j)
        (mul_nonneg (sub_nonneg.mpr (ha_lt_b j).le) p.1.property.1),
      by nlinarith [p.1.property.2, ha_lt_b j, hb_le_T j]⟩, (k : ℝ) + p.2.val)
  have hbox : ∀ (j : ℕ) (k : ℤ), ∃ Yjk : Ω → C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, ℝ),
      Measurable Yjk ∧ ∀ p, (fun om ↦ Yjk om p) =ᵐ[μ] X (mapBox j k p).1 (mapBox j k p).2 := by
    intro j k
    let Lj : ℝ := max (bPt j - aPt j) 1
    have hLj : 0 < Lj := hL_pos j
    have hAjk : 0 ≤ A j k * Lj ^ q := mul_nonneg (hA j k) (Real.rpow_nonneg hLj.le q)
    obtain ⟨Yjk, hY_m, hY_mod, -⟩ := exists_continuous_modification_unitSquare (μ := μ) hm hq hAjk
      (X := fun p om ↦ X (mapBox j k p).1 (mapBox j k p).2 om)
      (fun p ↦ hX_meas _ _) (fun p ↦ hX_lp _ _) (fun p₁ p₂ ↦ by
        have hba : 0 < bPt j - aPt j := sub_pos.mpr (ha_lt_b j)
        have ht1 : (mapBox j k p₁).1.val ∈ Icc (aPt j) (bPt j) :=
          ⟨by dsimp only [mapBox]; nlinarith [p₁.1.property.1],
            by dsimp only [mapBox]; nlinarith [p₁.1.property.2]⟩
        have ht2 : (mapBox j k p₂).1.val ∈ Icc (aPt j) (bPt j) :=
          ⟨by dsimp only [mapBox]; nlinarith [p₂.1.property.1],
            by dsimp only [mapBox]; nlinarith [p₂.1.property.2]⟩
        have hx1 : (mapBox j k p₁).2 ∈ Icc (k : ℝ) ((k : ℝ) + 1) :=
          ⟨by dsimp only [mapBox]; linarith [p₁.2.property.1],
            by dsimp only [mapBox]; linarith [p₁.2.property.2]⟩
        have hx2 : (mapBox j k p₂).2 ∈ Icc (k : ℝ) ((k : ℝ) + 1) :=
          ⟨by dsimp only [mapBox]; linarith [p₂.2.property.1],
            by dsimp only [mapBox]; linarith [p₂.2.property.2]⟩
        refine (hX_inc j k (mapBox j k p₁).1 (mapBox j k p₂).1
          (mapBox j k p₁).2 (mapBox j k p₂).2 ht1 ht2 hx1 hx2).trans ?_
        have hd : |(mapBox j k p₁).1.val - (mapBox j k p₂).1.val| +
            |(mapBox j k p₁).2 - (mapBox j k p₂).2| ≤
            Lj * (|p₁.1.val - p₂.1.val| + |p₁.2.val - p₂.2.val|) := by
          dsimp only [mapBox]
          rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
            abs_of_pos hba]
          have h1 : bPt j - aPt j ≤ Lj := le_max_left _ _
          have h2 : (1 : ℝ) ≤ Lj := le_max_right _ _
          nlinarith [abs_nonneg (p₁.1.val - p₂.1.val), abs_nonneg (p₁.2.val - p₂.2.val)]
        calc A j k * (|(mapBox j k p₁).1.val - (mapBox j k p₂).1.val| +
              |(mapBox j k p₁).2 - (mapBox j k p₂).2|) ^ q
            ≤ A j k * (Lj * (|p₁.1.val - p₂.1.val| + |p₁.2.val - p₂.2.val|)) ^ q :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (add_nonneg (abs_nonneg _) (abs_nonneg _)) hd (by linarith))
                (hA j k)
          _ = A j k * Lj ^ q * (|p₁.1.val - p₂.1.val| + |p₁.2.val - p₂.2.val|) ^ q := by
              rw [Real.mul_rpow hLj.le (add_nonneg (abs_nonneg _) (abs_nonneg _)), mul_assoc])
    exact ⟨Yjk, hY_m, hY_mod⟩
  choose Yjk hYjk_m hYjk_mod using hbox
  obtain ⟨Q, hQ_cnt, hQ_dense⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) 1)
  let u0 : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let u1 : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let Gx : Set Ω := ⋂ j : ℕ, ⋂ k : ℤ, ⋂ u ∈ Q,
    {om | Yjk j k om (u, u1) = Yjk j (k + 1) om (u, u0)}
  let Gt : Set Ω := ⋂ j : ℕ, ⋂ k : ℤ, ⋂ v ∈ Q,
    {om | Yjk j k om (u0, v) = Yjk (j + 1) k om (u1, v)}
  let G : Set Ω := Gx ∩ Gt
  have hG_meas : MeasurableSet G :=
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun k ↦
      MeasurableSet.biInter hQ_cnt fun u _ ↦
        measurableSet_eq_fun ((continuous_eval_const (u, u1)).measurable.comp (hYjk_m j k))
          ((continuous_eval_const (u, u0)).measurable.comp (hYjk_m j (k + 1)))).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun k ↦
      MeasurableSet.biInter hQ_cnt fun v _ ↦
        measurableSet_eq_fun ((continuous_eval_const (u0, v)).measurable.comp (hYjk_m j k))
          ((continuous_eval_const (u1, v)).measurable.comp (hYjk_m (j + 1) k)))
  have hG_ae : ∀ᵐ om ∂μ, om ∈ G := by
    have hGx : ∀ᵐ om ∂μ, om ∈ Gx := by
      simp only [Gx, mem_iInter, mem_ofPred_eq]
      rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro k; rw [ae_ball_iff hQ_cnt]; intro u _
      have hpt : mapBox j k (u, u1) = mapBox j (k + 1) (u, u0) := by
        ext
        · rfl
        · simp [mapBox, u0, u1]
      have h1 := hYjk_mod j k (u, u1); rw [hpt] at h1
      exact h1.trans (hYjk_mod j (k + 1) (u, u0)).symm
    have hGt : ∀ᵐ om ∂μ, om ∈ Gt := by
      simp only [Gt, mem_iInter, mem_ofPred_eq]
      rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro k; rw [ae_ball_iff hQ_cnt]; intro v _
      have hpt : mapBox j k (u0, v) = mapBox (j + 1) k (u1, v) := by
        ext
        · simp [mapBox, u0, u1, hb_succ j]
        · rfl
      have h1 := hYjk_mod j k (u0, v); rw [hpt] at h1
      exact h1.trans (hYjk_mod (j + 1) k (u1, v)).symm
    exact hGx.and hGt
  have hglue_x : ∀ om ∈ G, ∀ (j : ℕ) (k : ℤ) (u : Icc (0 : ℝ) 1),
      Yjk j k om (u, u1) = Yjk j (k + 1) om (u, u0) := fun om hom j k u ↦ by
    have hcl : IsClosed {v : Icc (0 : ℝ) 1 | Yjk j k om (v, u1) = Yjk j (k + 1) om (v, u0)} :=
      isClosed_eq ((Yjk j k om).continuous.comp (continuous_id.prodMk continuous_const))
        ((Yjk j (k + 1) om).continuous.comp (continuous_id.prodMk continuous_const))
    have hsub : Q ⊆ {v : Icc (0 : ℝ) 1 | Yjk j k om (v, u1) = Yjk j (k + 1) om (v, u0)} :=
      fun v hv ↦ by
        have hx := hom.1; simp only [Gx, mem_iInter, mem_ofPred_eq] at hx; exact hx j k v hv
    have hu : u ∈ closure Q := by rw [hQ_dense.closure_eq]; trivial
    exact hcl.closure_subset_iff.mpr hsub hu
  have hglue_t : ∀ om ∈ G, ∀ (j : ℕ) (k : ℤ) (v : Icc (0 : ℝ) 1),
      Yjk j k om (u0, v) = Yjk (j + 1) k om (u1, v) := fun om hom j k v ↦ by
    have hcl : IsClosed {u : Icc (0 : ℝ) 1 | Yjk j k om (u0, u) = Yjk (j + 1) k om (u1, u)} :=
      isClosed_eq ((Yjk j k om).continuous.comp (continuous_const.prodMk continuous_id))
        ((Yjk (j + 1) k om).continuous.comp (continuous_const.prodMk continuous_id))
    have hsub : Q ⊆ {u : Icc (0 : ℝ) 1 | Yjk j k om (u0, u) = Yjk (j + 1) k om (u1, u)} :=
      fun u hu ↦ by
        have ht := hom.2; simp only [Gt, mem_iInter, mem_ofPred_eq] at ht; exact ht j k u hu
    have hv : v ∈ closure Q := by rw [hQ_dense.closure_eq]; trivial
    exact hcl.closure_subset_iff.mpr hsub hv
  let jIdx : Ioc (0 : ℝ) T → ℕ := fun t ↦ Nat.floor (T / t.val) - 1
  have hjIdx_mem : ∀ t : Ioc (0 : ℝ) T, aPt (jIdx t) < t.val ∧ t.val ≤ bPt (jIdx t) := fun t ↦ by
    have hge1 : ((1 : ℕ) : ℝ) ≤ T / t.val := by
      simpa using (one_le_div t.property.1).mpr t.property.2
    have hfl1 : 1 ≤ Nat.floor (T / t.val) := Nat.le_floor hge1
    have hadd1 : ((jIdx t : ℝ) + 1) = (Nat.floor (T / t.val) : ℝ) := by
      dsimp only [jIdx]; rw [Nat.cast_sub hfl1]; simp
    have hadd2 : ((jIdx t : ℝ) + 2) = (Nat.floor (T / t.val) : ℝ) + 1 := by linarith
    refine ⟨?_, ?_⟩
    · dsimp only [aPt]; rw [hadd2, div_lt_iff₀ (by positivity)]
      have hlt : T / t.val < (Nat.floor (T / t.val) : ℝ) + 1 := Nat.lt_floor_add_one (T / t.val)
      have hmul := (div_lt_iff₀ t.property.1).mp hlt
      linarith
    · dsimp only [bPt]; rw [hadd1, le_div_iff₀ (by positivity)]
      have hle : (Nat.floor (T / t.val) : ℝ) ≤ T / t.val := Nat.floor_le (by positivity)
      have hmul := (le_div_iff₀ t.property.1).mp hle
      linarith
  have hjIdx_eq : ∀ {j : ℕ} {t : Ioc (0 : ℝ) T}, aPt j < t.val → t.val ≤ bPt j → jIdx t = j := by
    intro j t h1 h2
    have hle : ((j + 1 : ℕ) : ℝ) ≤ T / t.val := by
      rw [le_div_iff₀ t.property.1]; push_cast
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)).mp h2; linarith
    have hlt : T / t.val < ((j + 1 : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ t.property.1]; push_cast
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 2)).mp h1; linarith
    have hfl : Nat.floor (T / t.val) = j + 1 :=
      (Nat.floor_eq_iff (div_nonneg hT.le t.property.1.le)).mpr ⟨hle, hlt⟩
    dsimp only [jIdx]; omega
  let rawFun : Ω → (Ioc (0 : ℝ) T × ℝ) → ℝ := fun om p ↦
    let j := jIdx p.1
    let k := ⌊p.2⌋
    Yjk j k om
      (⟨(p.1.val - aPt j) / (bPt j - aPt j),
          div_nonneg (sub_nonneg.mpr (hjIdx_mem p.1).1.le) (sub_nonneg.mpr (ha_lt_b j).le),
          (div_le_one (sub_pos.mpr (ha_lt_b j))).mpr (sub_le_sub_right (hjIdx_mem p.1).2 _)⟩,
        ⟨p.2 - (k : ℝ), sub_nonneg.mpr (Int.floor_le p.2),
          sub_le_iff_le_add'.mpr (Int.lt_floor_add_one p.2).le⟩)
  have hraw_box : ∀ om ∈ G, ∀ (j : ℕ) (k : ℤ) (p : Ioc (0 : ℝ) T × ℝ)
      (ht : p.1.val ∈ Icc (aPt j) (bPt j)) (hx : p.2 ∈ Icc (k : ℝ) ((k : ℝ) + 1)),
      rawFun om p = Yjk j k om
        (⟨(p.1.val - aPt j) / (bPt j - aPt j),
            div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr (ha_lt_b j).le),
            (div_le_one (sub_pos.mpr (ha_lt_b j))).mpr (sub_le_sub_right ht.2 _)⟩,
          ⟨p.2 - (k : ℝ), sub_nonneg.mpr hx.1, sub_le_iff_le_add'.mpr hx.2⟩) := by
    intro om hom j k p ht hx
    let vt : Icc (0 : ℝ) 1 := ⟨(p.1.val - aPt j) / (bPt j - aPt j),
      div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr (ha_lt_b j).le),
      (div_le_one (sub_pos.mpr (ha_lt_b j))).mpr (sub_le_sub_right ht.2 _)⟩
    let vx : Icc (0 : ℝ) 1 := ⟨p.2 - (k : ℝ), sub_nonneg.mpr hx.1, sub_le_iff_le_add'.mpr hx.2⟩
    have hstep_x : ∀ (j' : ℕ) (ut : Icc (0 : ℝ) 1),
        Yjk j' ⌊p.2⌋ om (ut, ⟨p.2 - (⌊p.2⌋ : ℝ), sub_nonneg.mpr (Int.floor_le p.2),
          sub_le_iff_le_add'.mpr (Int.lt_floor_add_one p.2).le⟩) = Yjk j' k om (ut, vx) := by
      intro j' ut
      rcases lt_or_eq_of_le hx.2 with hlt | heq
      · have hfl : ⌊p.2⌋ = k := Int.floor_eq_iff.mpr ⟨hx.1, hlt⟩
        have harg : (⟨p.2 - (⌊p.2⌋ : ℝ), sub_nonneg.mpr (Int.floor_le p.2),
            sub_le_iff_le_add'.mpr (Int.lt_floor_add_one p.2).le⟩ : Icc (0 : ℝ) 1) = vx := by
          ext; dsimp only [vx]; rw [hfl]
        rw [harg, hfl]
      · have hfl : ⌊p.2⌋ = k + 1 := by rw [heq]; exact_mod_cast Int.floor_intCast (k + 1)
        have harg0 : (⟨p.2 - (⌊p.2⌋ : ℝ), sub_nonneg.mpr (Int.floor_le p.2),
            sub_le_iff_le_add'.mpr (Int.lt_floor_add_one p.2).le⟩ : Icc (0 : ℝ) 1) = u0 := by
          ext; dsimp only [u0]; rw [hfl, heq]; push_cast; ring
        have harg1 : vx = u1 := by ext; dsimp only [vx, u1]; rw [heq]; ring
        rw [harg0, harg1, hfl, ← hglue_x om hom j' k ut]
    dsimp only [rawFun]
    rw [hstep_x (jIdx p.1)]
    change Yjk (jIdx p.1) k om _ = Yjk j k om (vt, vx)
    rcases lt_or_eq_of_le ht.1 with hlt | heq
    · have hj : jIdx p.1 = j := hjIdx_eq hlt ht.2
      have harg : (⟨(p.1.val - aPt (jIdx p.1)) / (bPt (jIdx p.1) - aPt (jIdx p.1)),
          div_nonneg (sub_nonneg.mpr (hjIdx_mem p.1).1.le)
            (sub_nonneg.mpr (ha_lt_b (jIdx p.1)).le),
          (div_le_one (sub_pos.mpr (ha_lt_b (jIdx p.1)))).mpr
            (sub_le_sub_right (hjIdx_mem p.1).2 _)⟩ : Icc (0 : ℝ) 1) = vt := by
        ext; dsimp only [vt]; rw [hj]
      rw [harg, hj]
    · have hj : jIdx p.1 = j + 1 :=
        hjIdx_eq (by rw [← heq, ← hb_succ j]; exact ha_lt_b (j + 1)) (by rw [← heq, hb_succ j])
      have harg1 : (⟨(p.1.val - aPt (jIdx p.1)) / (bPt (jIdx p.1) - aPt (jIdx p.1)),
          div_nonneg (sub_nonneg.mpr (hjIdx_mem p.1).1.le)
            (sub_nonneg.mpr (ha_lt_b (jIdx p.1)).le),
          (div_le_one (sub_pos.mpr (ha_lt_b (jIdx p.1)))).mpr
            (sub_le_sub_right (hjIdx_mem p.1).2 _)⟩ : Icc (0 : ℝ) 1) = u1 := by
        ext; dsimp only [u1]
        rw [hj, ← heq, ← hb_succ j, div_self (sub_pos.mpr (ha_lt_b (j + 1))).ne']
      have harg0 : vt = u0 := by ext; dsimp only [vt, u0]; rw [← heq, sub_self, zero_div]
      rw [harg1, harg0, hj, hglue_t om hom j k vx]
  have hraw_cont : ∀ om ∈ G, Continuous (rawFun om) := fun om hom ↦ by
    let R : ℕ × ℤ → Set (Ioc (0 : ℝ) T × ℝ) := fun c ↦
      {p | p.1.val ∈ Icc (aPt c.1) (bPt c.1) ∧ p.2 ∈ Icc (c.2 : ℝ) ((c.2 : ℝ) + 1)}
    have hR_cl : ∀ c : ℕ × ℤ, IsClosed (R c) := fun c ↦
      (isClosed_Icc.preimage (continuous_subtypeVal.comp continuous_fst)).inter
        (isClosed_Icc.preimage continuous_snd)
    have hR_cont : ∀ c : ℕ × ℤ, ContinuousOn (rawFun om) (R c) := fun c ↦ by
      let clampT : Ioc (0 : ℝ) T → Icc (0 : ℝ) 1 := fun t ↦
        ⟨max 0 (min 1 ((t.val - aPt c.1) / (bPt c.1 - aPt c.1))),
          le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      let clampX : ℝ → Icc (0 : ℝ) 1 := fun x ↦
        ⟨max 0 (min 1 (x - (c.2 : ℝ))), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hg : Continuous (fun p : Ioc (0 : ℝ) T × ℝ ↦ Yjk c.1 c.2 om (clampT p.1, clampX p.2)) :=
        (Yjk c.1 c.2 om).continuous.comp (((by fun_prop : Continuous clampT).comp continuous_fst)
          |>.prodMk ((by fun_prop : Continuous clampX).comp continuous_snd))
      refine hg.continuousOn.congr fun p hp ↦ ?_
      rw [hraw_box om hom c.1 c.2 p hp.1 hp.2]
      congr 1; ext
      · dsimp only [clampT]
        rw [min_eq_right ((div_le_one (sub_pos.mpr (ha_lt_b c.1))).mpr (sub_le_sub_right hp.1.2 _)),
          max_eq_right (div_nonneg (sub_nonneg.mpr hp.1.1) (sub_nonneg.mpr (ha_lt_b c.1).le))]
      · dsimp only [clampX]
        rw [min_eq_right (sub_le_iff_le_add'.mpr hp.2.2), max_eq_right (sub_nonneg.mpr hp.2.1)]
    rw [continuous_iff_continuousAt]
    intro p₀
    let j₀ := jIdx p₀.1
    let k₀ := ⌊p₀.2⌋
    let F : Finset (ℕ × ℤ) := ({j₀ - 1, j₀, j₀ + 1} : Finset ℕ) ×ˢ ({k₀ - 1, k₀} : Finset ℤ)
    have hcont_F : ContinuousOn (rawFun om) (⋃ c ∈ F, R c) :=
      continuousOn_biUnion_finset_of_isClosed F (fun c _ ↦ hR_cl c) (fun c _ ↦ hR_cont c)
    have hmem_x : ∀ x : ℝ, ((k₀ - 1 : ℤ) : ℝ) < x → x < (k₀ : ℝ) + 1 →
        ∃ k ∈ ({k₀ - 1, k₀} : Finset ℤ), x ∈ Icc (k : ℝ) ((k : ℝ) + 1) := fun x h1 h2 ↦ by
      rcases le_or_gt x (k₀ : ℝ) with hle | hgt
      · exact ⟨k₀ - 1, by simp, ⟨h1.le, by push_cast; linarith⟩⟩
      · exact ⟨k₀, by simp, ⟨hgt.le, h2.le⟩⟩
    by_cases hj0 : j₀ = 0
    · have hnhds : {p : Ioc (0 : ℝ) T × ℝ |
          aPt 1 < p.1.val ∧ ((k₀ - 1 : ℤ) : ℝ) < p.2 ∧ p.2 < (k₀ : ℝ) + 1} ∈ 𝓝 p₀ := by
        refine ((isOpen_lt continuous_const (continuous_subtypeVal.comp continuous_fst)).inter
          ((isOpen_lt continuous_const continuous_snd).inter
            (isOpen_lt continuous_snd continuous_const))).mem_nhds ?_
        have ha10 : aPt 1 < aPt 0 := by rw [← hb_succ 0]; exact ha_lt_b 1
        have hp1 : aPt 0 < p₀.1.val := by simpa [j₀, hj0] using (hjIdx_mem p₀.1).1
        refine ⟨ha10.trans hp1, ?_, Int.lt_floor_add_one p₀.2⟩
        change ((k₀ - 1 : ℤ) : ℝ) < p₀.2
        rw [Int.cast_sub, Int.cast_one]
        exact (sub_one_lt (k₀ : ℝ)).trans_le (Int.floor_le p₀.2)
      refine hcont_F.continuousAt (Filter.mem_of_superset hnhds fun p hp ↦ ?_)
      obtain ⟨k, hkF, hxk⟩ := hmem_x p.2 hp.2.1 hp.2.2
      rcases le_or_gt p.1.val (aPt 0) with hle | hgt
      · exact mem_biUnion (x := (1, k))
          (Finset.mem_product.mpr ⟨by dsimp only; rw [hj0]; decide, hkF⟩)
          ⟨⟨hp.1.le, by rwa [hb_succ 0]⟩, hxk⟩
      · exact mem_biUnion (x := (0, k))
          (Finset.mem_product.mpr ⟨by dsimp only; rw [hj0]; decide, hkF⟩)
          ⟨⟨hgt.le, by simpa [bPt] using p.1.property.2⟩, hxk⟩
    · have hnhds : {p : Ioc (0 : ℝ) T × ℝ |
          aPt (j₀ + 1) < p.1.val ∧ p.1.val < bPt (j₀ - 1) ∧
          ((k₀ - 1 : ℤ) : ℝ) < p.2 ∧ p.2 < (k₀ : ℝ) + 1} ∈ 𝓝 p₀ := by
        refine ((isOpen_lt continuous_const (continuous_subtypeVal.comp continuous_fst)).inter
          ((isOpen_lt (continuous_subtypeVal.comp continuous_fst) continuous_const).inter
            ((isOpen_lt continuous_const continuous_snd).inter
              (isOpen_lt continuous_snd continuous_const)))).mem_nhds ?_
        have h1 : aPt (j₀ + 1) < aPt j₀ := by rw [← hb_succ j₀]; exact ha_lt_b (j₀ + 1)
        have h2 : bPt j₀ < bPt (j₀ - 1) := by
          have hj_eq : (j₀ - 1) + 1 = j₀ := by omega
          conv_lhs => rw [← hj_eq, hb_succ (j₀ - 1)]
          exact ha_lt_b (j₀ - 1)
        have hmem0 := hjIdx_mem p₀.1
        refine ⟨h1.trans hmem0.1, lt_of_le_of_lt hmem0.2 h2, ?_, Int.lt_floor_add_one p₀.2⟩
        change ((k₀ - 1 : ℤ) : ℝ) < p₀.2
        rw [Int.cast_sub, Int.cast_one]
        exact (sub_one_lt (k₀ : ℝ)).trans_le (Int.floor_le p₀.2)
      refine hcont_F.continuousAt (Filter.mem_of_superset hnhds fun p hp ↦ ?_)
      obtain ⟨k, hkF, hxk⟩ := hmem_x p.2 hp.2.2.1 hp.2.2.2
      rcases le_or_gt p.1.val (aPt j₀) with hle1 | hgt1
      · exact mem_biUnion (x := (j₀ + 1, k)) (Finset.mem_product.mpr
          ⟨by simp only [Finset.mem_insert, Finset.mem_singleton, or_true], hkF⟩)
          ⟨⟨hp.1.le, by rwa [hb_succ j₀]⟩, hxk⟩
      · rcases le_or_gt p.1.val (bPt j₀) with hle2 | hgt2
        · exact mem_biUnion (x := (j₀, k)) (Finset.mem_product.mpr
            ⟨by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true], hkF⟩)
            ⟨⟨hgt1.le, hle2⟩, hxk⟩
        · have hj_eq : (j₀ - 1) + 1 = j₀ := by omega
          have ha_eq : aPt (j₀ - 1) = bPt j₀ := by rw [← hb_succ (j₀ - 1), hj_eq]
          exact mem_biUnion (x := (j₀ - 1, k)) (Finset.mem_product.mpr
            ⟨by simp only [Finset.mem_insert, Finset.mem_singleton, true_or], hkF⟩)
            ⟨⟨by linarith, hp.2.1.le⟩, hxk⟩
  let Y : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun om ↦
    if hom : om ∈ G then ContinuousMap.curry ⟨rawFun om, hraw_cont om hom⟩ else 0
  have hY_meas : Measurable Y := by
    rw [ContinuousMap.measurable_iff_eval]; intro t
    rw [ContinuousMap.measurable_iff_eval]; intro x
    let j := jIdx t
    let k := ⌊x⌋
    let vt : Icc (0 : ℝ) 1 := ⟨(t.val - aPt j) / (bPt j - aPt j),
      div_nonneg (sub_nonneg.mpr (hjIdx_mem t).1.le) (sub_nonneg.mpr (ha_lt_b j).le),
      (div_le_one (sub_pos.mpr (ha_lt_b j))).mpr (sub_le_sub_right (hjIdx_mem t).2 _)⟩
    let vx : Icc (0 : ℝ) 1 := ⟨x - (k : ℝ), sub_nonneg.mpr (Int.floor_le x),
      sub_le_iff_le_add'.mpr (Int.lt_floor_add_one x).le⟩
    have heq : (fun om ↦ Y om t x) = G.indicator (fun om ↦ Yjk j k om (vt, vx)) := by
      ext om
      by_cases hom : om ∈ G
      · rw [indicator_of_mem hom]; dsimp only [Y]; rw [dite_eq_left hom]; rfl
      · rw [indicator_of_notMem hom]; dsimp only [Y]; rw [dite_eq_right hom]; rfl
    rw [heq]
    exact ((continuous_eval_const (vt, vx)).measurable.comp (hYjk_m j k)).indicator hG_meas
  refine ⟨Y, hY_meas, fun t x ↦ ?_⟩
  let j := jIdx t
  let k := ⌊x⌋
  let vt : Icc (0 : ℝ) 1 := ⟨(t.val - aPt j) / (bPt j - aPt j),
    div_nonneg (sub_nonneg.mpr (hjIdx_mem t).1.le) (sub_nonneg.mpr (ha_lt_b j).le),
    (div_le_one (sub_pos.mpr (ha_lt_b j))).mpr (sub_le_sub_right (hjIdx_mem t).2 _)⟩
  let vx : Icc (0 : ℝ) 1 := ⟨x - (k : ℝ), sub_nonneg.mpr (Int.floor_le x),
    sub_le_iff_le_add'.mpr (Int.lt_floor_add_one x).le⟩
  have hmap : mapBox j k (vt, vx) = (t, x) := by
    ext
    · dsimp only [mapBox, vt]
      rw [mul_div_cancel₀ _ (sub_pos.mpr (ha_lt_b j)).ne']; ring
    · dsimp only [mapBox, vx]; ring
  filter_upwards [hG_ae, hYjk_mod j k (vt, vx)] with om hom hmod
  dsimp only [Y]; rw [dite_eq_left hom]
  change rawFun om (t, x) = X t x om
  rw [hmap] at hmod
  exact hmod

end BoxGluing

/-! ### 2. Pathwise Uniqueness for Whole-Line and Narrow-Wedge Mild SHE -/

section MildPathwiseUniqueness

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma measurable_eval_continuous_path {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {Z : Ω → C(X, C(ℝ, ℝ))} (hZ : Measurable Z) (x : ℝ) :
    Measurable (fun p : X × Ω ↦ Z p.2 p.1 x) :=
  ((continuous_eval_const x).comp continuous_eval).measurable.comp
    ((hZ.comp measurable_snd).prodMk measurable_fst)

private lemma hasExpGrowthBound_sub {μ : Measure Ω} {T : ℝ}
    {Z₁ Z₂ : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (h₁ : HasExpGrowthBound μ T Z₁) (h₂ : HasExpGrowthBound μ T Z₂) :
    HasExpGrowthBound μ T (fun om ↦ Z₁ om - Z₂ om) := by
  rcases h₁ with ⟨C₁, hC₁, a₁, ha₁, hb₁⟩
  rcases h₂ with ⟨C₂, hC₂, a₂, ha₂, hb₂⟩
  refine ⟨2 * (C₁ + C₂), by positivity, max a₁ a₂, le_trans ha₁ (le_max_left _ _), fun t x ↦ ?_⟩
  have h1 := hb₁ t x
  have h2 := hb₂ t x
  refine ⟨h1.1.sub h2.1, ?_⟩
  have hpt : ∀ om, (Z₁ om t x - Z₂ om t x) ^ 2 ≤ 2 * (Z₁ om t x) ^ 2 + 2 * (Z₂ om t x) ^ 2 :=
    fun om ↦ by nlinarith [sq_nonneg (Z₁ om t x + Z₂ om t x)]
  have hint := integral_mono (h1.1.sub h2.1).integrable_sq
    ((h1.1.integrable_sq.const_mul 2).add (h2.1.integrable_sq.const_mul 2)) hpt
  dsimp only [Pi.add_apply, Pi.sub_apply] at hint
  rw [integral_add (h1.1.integrable_sq.const_mul 2) (h2.1.integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul] at hint
  have he1 : Real.exp (a₁ * |x|) ≤ Real.exp (max a₁ a₂ * |x|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have he2 : Real.exp (a₂ * |x|) ≤ Real.exp (max a₁ a₂ * |x|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have hbd1 : ∫ om, (Z₁ om t x) ^ 2 ∂μ ≤ C₁ * Real.exp (max a₁ a₂ * |x|) :=
    h1.2.trans (mul_le_mul_of_nonneg_left he1 hC₁)
  have hbd2 : ∫ om, (Z₂ om t x) ^ 2 ∂μ ≤ C₂ * Real.exp (max a₁ a₂ * |x|) :=
    h2.2.trans (mul_le_mul_of_nonneg_left he2 hC₂)
  change ∫ om, (Z₁ om t x - Z₂ om t x) ^ 2 ∂μ ≤ 2 * (C₁ + C₂) * Real.exp (max a₁ a₂ * |x|)
  linarith

/-- **Zero-forcing theorem for homogeneous whole-line mild SHE differences**: any measurable
continuous process $D : \Omega \to C([0, T], C(\mathbb{R}, \mathbb{R}))$ with `HasExpGrowthBound`
solving $D(t, x) =^{\mathrm{a.e.}} J(\mathrm{lineSheMildIntegrand}\,\alpha\,\lambda\,D\,t\,x)$
for all $t \in (0, T]$ and $x \in \mathbb{R}$ vanishes almost surely. -/
theorem wholeLineMildShe_diff_ae_zero {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    (hα : 0 < α) (hT : 0 < T) {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {D : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hD_meas : Measurable D) (hD_growth : HasExpGrowthBound μ T D)
    (hD_eq : ∀ (t : Icc (0 : ℝ) T), 0 < t.val → ∀ x : ℝ,
      IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam D t x) ∧
        (fun om ↦ D om t x) =ᵐ[μ] J (lineSheMildIntegrand α lam D t x)) :
    D =ᵐ[μ] 0 := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  rcases hD_growth with ⟨C, hC, a, ha, hbd⟩
  let ν := posHalfLineSpaceTimeMeasure
  let w : ℝ → ℝ := fun s ↦
    if hs : s ∈ Ioc (0 : ℝ) T then
      (⨆ q : ℚ, ENNReal.ofReal
        (Real.exp (-a * |(q : ℝ)|) * ∫ om, (D om ⟨s, ⟨hs.1.le, hs.2⟩⟩ (q : ℝ)) ^ 2 ∂μ)).toReal
    else 0
  have hw_nn : ∀ s ∈ Ioc (0 : ℝ) T, 0 ≤ w s := fun s hs ↦ by
    dsimp only [w]; rw [dite_eq_left hs]; exact ENNReal.toReal_nonneg
  have hw_sup_le : ∀ s (hs : s ∈ Ioc (0 : ℝ) T),
      (⨆ q : ℚ, ENNReal.ofReal
        (Real.exp (-a * |(q : ℝ)|) * ∫ om, (D om ⟨s, ⟨hs.1.le, hs.2⟩⟩ (q : ℝ)) ^ 2 ∂μ)) ≤
        ENNReal.ofReal C := fun s hs ↦ iSup_le fun q ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have hq := (hbd ⟨s, ⟨hs.1.le, hs.2⟩⟩ (q : ℝ)).2
    calc Real.exp (-a * |(q : ℝ)|) * ∫ om, (D om ⟨s, ⟨hs.1.le, hs.2⟩⟩ (q : ℝ)) ^ 2 ∂μ
        ≤ Real.exp (-a * |(q : ℝ)|) * (C * Real.exp (a * |(q : ℝ)|)) :=
          mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le
      _ = C * (Real.exp (-a * |(q : ℝ)|) * Real.exp (a * |(q : ℝ)|)) := by ring
      _ = C := by rw [← Real.exp_add, show -a * |(q : ℝ)| + a * |(q : ℝ)| = 0 by ring,
          Real.exp_zero, mul_one]
  have hw_bdd : ∀ s ∈ Ioc (0 : ℝ) T, w s ≤ C := fun s hs ↦ by
    dsimp only [w]; rw [dite_eq_left hs]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hw_sup_le s hs)).trans_eq
      (ENNReal.toReal_ofReal hC)
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Ioc 0 T)) := by
    let clampT : ℝ → Icc (0 : ℝ) T := fun s ↦
      ⟨max 0 (min T s), le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
    have hclamp_m : Measurable clampT := by fun_prop
    let g : ℚ → ℝ → ℝ≥0∞ := fun q s ↦
      ∫⁻ om, ENNReal.ofReal (Real.exp (-a * |(q : ℝ)|) * (D om (clampT s) (q : ℝ)) ^ 2) ∂μ
    have hg_meas : ∀ q : ℚ, Measurable (g q) := fun q ↦ by
      have hjoint : Measurable (fun p : ℝ × Ω ↦
          ENNReal.ofReal (Real.exp (-a * |(q : ℝ)|) * (D p.2 (clampT p.1) (q : ℝ)) ^ 2)) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul
          (((measurable_eval_continuous_path hD_meas (q : ℝ)).comp
            ((hclamp_m.comp measurable_fst).prodMk measurable_snd)).pow_const 2))
      exact hjoint.lintegral_prod_right'
    have hsup_meas : Measurable (fun s ↦ (⨆ q : ℚ, g q s).toReal) :=
      ENNReal.measurable_toReal.comp (Measurable.iSup hg_meas)
    refine hsup_meas.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    dsimp only [w]; rw [dite_eq_left hs]
    congr 1; refine iSup_congr fun q ↦ ?_
    have hcl : clampT s = ⟨s, ⟨hs.1.le, hs.2⟩⟩ := by
      ext; dsimp only [clampT]; rw [min_eq_right hs.2, max_eq_right hs.1.le]
    dsimp only [g]; rw [hcl]
    have hint : Integrable (fun om ↦
        Real.exp (-a * |(q : ℝ)|) * (D om ⟨s, ⟨hs.1.le, hs.2⟩⟩ (q : ℝ)) ^ 2) μ :=
      (hbd ⟨s, ⟨hs.1.le, hs.2⟩⟩ (q : ℝ)).1.integrable_sq.const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
      integral_const_mul]
  -- Fatou bound: for EVERY s ∈ (0, T] and y ∈ ℝ, E[D(s, y)^2] ≤ w(s) * exp(a |y|)
  have hw_fatou : ∀ (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) T) (y : ℝ),
      ∫ om, (D om ⟨s, ⟨hs.1.le, hs.2⟩⟩ y) ^ 2 ∂μ ≤ w s * Real.exp (a * |y|) := by
    intro s hs y
    obtain ⟨q, hq_lim⟩ := rat_exists_seq_tendsto y
    let ts : Icc (0 : ℝ) T := ⟨s, ⟨hs.1.le, hs.2⟩⟩
    have hint_y : Integrable (fun om ↦ Real.exp (-a * |y|) * (D om ts y) ^ 2) μ :=
      (hbd ts y).1.integrable_sq.const_mul _
    have hfatou : ENNReal.ofReal (Real.exp (-a * |y|) * ∫ om, (D om ts y) ^ 2 ∂μ) ≤
        ENNReal.ofReal (w s) := by
      rw [← integral_const_mul,
        ofReal_integral_eq_lintegral_ofReal hint_y
          (.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      have hpt_lim : ∀ om, Tendsto (fun n ↦
          ENNReal.ofReal (Real.exp (-a * |(q n : ℝ)|) * (D om ts (q n : ℝ)) ^ 2))
          atTop (𝓝 (ENNReal.ofReal (Real.exp (-a * |y|) * (D om ts y) ^ 2))) := fun om ↦ by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        exact (Real.continuous_exp.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul (continuous_abs.continuousAt.tendsto.comp hq_lim))).mul
          (((D om ts).continuous.continuousAt.tendsto.comp hq_lim).pow 2)
      have hliminf : (fun om ↦ ENNReal.ofReal (Real.exp (-a * |y|) * (D om ts y) ^ 2)) =
          fun om ↦ liminf (fun n ↦
            ENNReal.ofReal (Real.exp (-a * |(q n : ℝ)|) * (D om ts (q n : ℝ)) ^ 2)) atTop :=
        funext fun om ↦ (hpt_lim om).liminf_eq.symm
      rw [hliminf]
      refine (lintegral_liminf_le (fun n ↦ ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((((continuous_eval_const (q n : ℝ)).comp
          (continuous_eval_const ts)).measurable.comp hD_meas).pow_const 2)))).trans ?_
      have hterm : ∀ n, ∫⁻ om, ENNReal.ofReal (Real.exp (-a * |(q n : ℝ)|) *
          (D om ts (q n : ℝ)) ^ 2) ∂μ ≤ ENNReal.ofReal (w s) := fun n ↦ by
        have hint_n : Integrable (fun om ↦
            Real.exp (-a * |(q n : ℝ)|) * (D om ts (q n : ℝ)) ^ 2) μ :=
          (hbd ts (q n : ℝ)).1.integrable_sq.const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hint_n
            (.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
          integral_const_mul]
        dsimp only [w]; rw [dite_eq_left hs]
        have hlt_top : (⨆ r : ℚ, ENNReal.ofReal
            (Real.exp (-a * |(r : ℝ)|) * ∫ om, (D om ts (r : ℝ)) ^ 2 ∂μ)) ≠ ∞ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hw_sup_le s hs)
        rw [ENNReal.ofReal_toReal hlt_top]
        exact le_iSup (fun r : ℚ ↦ ENNReal.ofReal
          (Real.exp (-a * |(r : ℝ)|) * ∫ om, (D om ts (r : ℝ)) ^ 2 ∂μ)) (q n)
      exact liminf_le_of_frequently_le' (Frequently.of_forall hterm)
    have hreal : Real.exp (-a * |y|) * ∫ om, (D om ts y) ^ 2 ∂μ ≤ w s :=
      (ENNReal.ofReal_le_ofReal_iff (hw_nn s hs)).mp hfatou
    calc ∫ om, (D om ts y) ^ 2 ∂μ
        = Real.exp (a * |y|) * (Real.exp (-a * |y|) * ∫ om, (D om ts y) ^ 2 ∂μ) := by
          rw [← mul_assoc, ← Real.exp_add, show a * |y| + -a * |y| = 0 by ring,
            Real.exp_zero, one_mul]
      _ ≤ Real.exp (a * |y|) * w s := mul_le_mul_of_nonneg_left hreal (Real.exp_pos _).le
      _ = w s * Real.exp (a * |y|) := mul_comm _ _
  -- Volterra integral inequality for w on (0, T]
  let A_coef : ℝ := lam ^ 2 * Real.exp (a ^ 2 * α * T / 4) / √(Real.pi * α)
  have hA_nn : 0 ≤ A_coef := by positivity
  have hw_ineq : ∀ t ∈ Ioc (0 : ℝ) T, w t ≤ 0 + A_coef * ∫ s in Ioo 0 t, w s * (√(t - s))⁻¹ := by
    intro t ht
    let tt : Icc (0 : ℝ) T := ⟨t, ⟨ht.1.le, ht.2⟩⟩
    have hq_bd : ∀ q : ℚ, Real.exp (-a * |(q : ℝ)|) * ∫ om, (D om tt (q : ℝ)) ^ 2 ∂μ ≤
        A_coef * ∫ s in Ioo 0 t, w s * (√(t - s))⁻¹ := by
      intro q
      obtain ⟨hpred, hmild⟩ := hD_eq tt ht.1 (q : ℝ)
      have hisom : ∫ om, (D om tt (q : ℝ)) ^ 2 ∂μ =
          ∫ p, (lineSheMildIntegrand α lam D tt (q : ℝ) p.1 p.2) ^ 2 ∂(ν.prod μ) := by
        rw [integral_congr_ae (hmild.mono fun om hom ↦ congrArg (· ^ 2) hom)]
        exact (hJ.isometry _ hpred).2.2
      have hsq : Integrable (fun p : (ℝ × ℝ) × Ω ↦
          (lineSheMildIntegrand α lam D tt (q : ℝ) p.1 p.2) ^ 2) (ν.prod μ) :=
        hpred.memLp.integrable_sq
      have hint_z : Integrable (fun z : ℝ × ℝ ↦
          ∫ om, (lineSheMildIntegrand α lam D tt (q : ℝ) z om) ^ 2 ∂μ)
          ((volume.restrict (Ioi 0)).prod volume) := hsq.integral_prod_left
      have hlhs_eq : ∫ om, (D om tt (q : ℝ)) ^ 2 ∂μ =
          ∫ s in Ioo (0 : ℝ) t,
            ∫ y : ℝ, ∫ om, (lineSheMildIntegrand α lam D tt (q : ℝ) (s, y) om) ^ 2 ∂μ := by
        rw [hisom, integral_prod _ hsq]
        dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def, integral_prod _ hint_z,
          ← Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
        have h0 : ∀ y om, lineSheMildIntegrand α lam D tt (q : ℝ) (s, y) om = 0 := fun y om ↦ by
          rw [lineSheMildIntegrand_def]
          by_cases hst : 0 < s ∧ s ≤ t
          · have hsub : t - s = 0 := by
              have : s = t := le_antisymm hst.2 (not_lt.mp fun hlt ↦ hs ⟨hst.1, hlt⟩)
              linarith
            dsimp only [tt]; rw [dite_eq_left hst, hsub, lineHeatKernel_of_time_nonpos le_rfl,
              mul_zero, zero_mul]
          · dsimp only [tt]; exact dite_eq_right hst
        simp [h0]
      rw [hlhs_eq]
      have hinner_le : ∀ s ∈ Ioo (0 : ℝ) t,
          (∫ y : ℝ, ∫ om, (lineSheMildIntegrand α lam D tt (q : ℝ) (s, y) om) ^ 2 ∂μ) ≤
            lam ^ 2 * w s * ((Real.exp (a ^ 2 * α * (t - s) / 4) / √(Real.pi * α * (t - s))) *
              Real.exp (a * |(q : ℝ)|)) := fun s hs ↦ by
        have hsIoc : s ∈ Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans ht.2⟩
        have hts : 0 < t - s := sub_pos.mpr hs.2
        let ts : Icc (0 : ℝ) T := ⟨s, ⟨hs.1.le, hs.2.le.trans ht.2⟩⟩
        have hcongr_y : ∀ y : ℝ,
            (∫ om, (lineSheMildIntegrand α lam D tt (q : ℝ) (s, y) om) ^ 2 ∂μ) =
              lam ^ 2 * lineHeatKernel α (t - s) ((q : ℝ) - y) ^ 2 *
                ∫ om, (D om ts y) ^ 2 ∂μ := fun y ↦ by
          have hcongr_om : (fun om ↦ (lineSheMildIntegrand α lam D tt (q : ℝ) (s, y) om) ^ 2) =
              fun om ↦ (lam ^ 2 * lineHeatKernel α (t - s) ((q : ℝ) - y) ^ 2) *
                (D om ts y) ^ 2 := by
            ext om; rw [lineSheMildIntegrand_def]; dsimp only [tt, ts]
            rw [dite_eq_left ⟨hs.1, hs.2.le⟩]; ring
          rw [hcongr_om, integral_const_mul]
        have hdom_int : Integrable (fun y : ℝ ↦
            (lam ^ 2 * w s) * (lineHeatKernel α (t - s) ((q : ℝ) - y) ^ 2 *
              Real.exp (a * |y|))) :=
          (integrable_lineHeatKernel_sq_mul_exp_abs hα hts a (q : ℝ)).const_mul _
        have hpt_y : ∀ y : ℝ,
            (∫ om, (lineSheMildIntegrand α lam D tt (q : ℝ) (s, y) om) ^ 2 ∂μ) ≤
              (lam ^ 2 * w s) * (lineHeatKernel α (t - s) ((q : ℝ) - y) ^ 2 *
                Real.exp (a * |y|)) := fun y ↦ by
          rw [hcongr_y y]
          calc lam ^ 2 * lineHeatKernel α (t - s) ((q : ℝ) - y) ^ 2 * ∫ om, (D om ts y) ^ 2 ∂μ
              ≤ lam ^ 2 * lineHeatKernel α (t - s) ((q : ℝ) - y) ^ 2 *
                  (w s * Real.exp (a * |y|)) :=
                mul_le_mul_of_nonneg_left (hw_fatou s hsIoc y) (by positivity)
            _ = (lam ^ 2 * w s) * (lineHeatKernel α (t - s) ((q : ℝ) - y) ^ 2 *
                  Real.exp (a * |y|)) := by ring
        have hsub_int : Integrable (fun y : ℝ ↦
            ∫ om, (lineSheMildIntegrand α lam D tt (q : ℝ) (s, y) om) ^ 2 ∂μ) := by
          refine hdom_int.mono' ?_ (.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]; exact hpt_y y)
          have hjoint_y : Measurable (fun p : ℝ × Ω ↦ (D p.2 ts p.1) ^ 2) :=
            (continuous_eval.measurable.comp
              (((continuous_eval_const ts).measurable.comp hD_meas).comp measurable_snd
                |>.prodMk measurable_fst)).pow_const 2
          have hsm : StronglyMeasurable (fun y : ℝ ↦
              lam ^ 2 * lineHeatKernel α (t - s) ((q : ℝ) - y) ^ 2 * ∫ om, (D om ts y) ^ 2 ∂μ) :=
            (measurable_const.mul (((measurable_lineHeatKernel α).comp
              (measurable_const.prodMk (measurable_const.sub measurable_id))).pow_const 2)
              |>.stronglyMeasurable).mul hjoint_y.stronglyMeasurable.integral_prod_right
          simpa only [← funext hcongr_y] using hsm.aestronglyMeasurable
        calc (∫ y : ℝ, ∫ om, (lineSheMildIntegrand α lam D tt (q : ℝ) (s, y) om) ^ 2 ∂μ)
            ≤ ∫ y : ℝ, (lam ^ 2 * w s) *
                (lineHeatKernel α (t - s) ((q : ℝ) - y) ^ 2 * Real.exp (a * |y|)) :=
              integral_mono hsub_int hdom_int hpt_y
          _ = (lam ^ 2 * w s) * ∫ y : ℝ, lineHeatKernel α (t - s) ((q : ℝ) - y) ^ 2 *
                Real.exp (a * |y|) := MeasureTheory.integral_const_mul _ _
          _ ≤ (lam ^ 2 * w s) *
                ((Real.exp (a ^ 2 * α * (t - s) / 4) / √(Real.pi * α * (t - s))) *
                  Real.exp (a * |(q : ℝ)|)) :=
              mul_le_mul_of_nonneg_left (integral_lineHeatKernel_sq_mul_exp_abs_le hα hts ha _)
                (mul_nonneg (sq_nonneg _) (hw_nn s hsIoc))
      have hint_rhs : IntegrableOn (fun s : ℝ ↦
          (A_coef * Real.exp (a * |(q : ℝ)|)) * (w s * (√(t - s))⁻¹)) (Ioo 0 t) := by
        refine (((integrableOn_inv_sqrt_sub ht.1.le).const_mul C).const_mul
          (A_coef * Real.exp (a * |(q : ℝ)|))).mono' ?_ ?_
        · exact ((hw_meas.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2))).mul
            ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).measurable.inv
              |>.aestronglyMeasurable)).const_mul _
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hsIoc : s ∈ Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans ht.2⟩
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
            (mul_nonneg (hw_nn s hsIoc) (by positivity)))]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hw_bdd s hsIoc) (by positivity)) (by positivity)
      have hint_lhs : IntegrableOn (fun s : ℝ ↦
          ∫ y : ℝ, ∫ om, (lineSheMildIntegrand α lam D tt (q : ℝ) (s, y) om) ^ 2 ∂μ) (Ioo 0 t) :=
        IntegrableOn.mono_set hint_z.integral_prod_left Ioo_subset_Ioi_self
      have hs_mono : (∫ s in Ioo 0 t,
          ∫ y : ℝ, ∫ om, (lineSheMildIntegrand α lam D tt (q : ℝ) (s, y) om) ^ 2 ∂μ) ≤
          ∫ s in Ioo 0 t, (A_coef * Real.exp (a * |(q : ℝ)|)) * (w s * (√(t - s))⁻¹) := by
        refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun s hs ↦ ?_
        refine (hinner_le s hs).trans ?_
        have hsIoc : s ∈ Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans ht.2⟩
        have hexp : Real.exp (a ^ 2 * α * (t - s) / 4) ≤ Real.exp (a ^ 2 * α * T / 4) :=
          Real.exp_le_exp.mpr (by
            have : 0 ≤ a ^ 2 * α := by positivity
            nlinarith [hs.1, ht.2])
        rw [Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α)]
        have hfact : lam ^ 2 * w s *
            (Real.exp (a ^ 2 * α * (t - s) / 4) / (√(Real.pi * α) * √(t - s)) *
              Real.exp (a * |(q : ℝ)|)) =
            (lam ^ 2 * Real.exp (a ^ 2 * α * (t - s) / 4) / √(Real.pi * α) *
              Real.exp (a * |(q : ℝ)|)) * (w s * (√(t - s))⁻¹) := by
          field_simp
        rw [hfact]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hw_nn s hsIoc) (by positivity))
        dsimp only [A_coef]
        gcongr
      rw [MeasureTheory.integral_const_mul] at hs_mono
      calc Real.exp (-a * |(q : ℝ)|) *
            ∫ s in Ioo 0 t,
              ∫ y : ℝ, ∫ om, (lineSheMildIntegrand α lam D tt (q : ℝ) (s, y) om) ^ 2 ∂μ
          ≤ Real.exp (-a * |(q : ℝ)|) *
              (A_coef * Real.exp (a * |(q : ℝ)|) * ∫ s in Ioo 0 t, w s * (√(t - s))⁻¹) :=
            mul_le_mul_of_nonneg_left hs_mono (Real.exp_pos _).le
        _ = (Real.exp (-a * |(q : ℝ)|) * Real.exp (a * |(q : ℝ)|)) *
              (A_coef * ∫ s in Ioo 0 t, w s * (√(t - s))⁻¹) := by ring
        _ = A_coef * ∫ s in Ioo 0 t, w s * (√(t - s))⁻¹ := by
            rw [← Real.exp_add, show -a * |(q : ℝ)| + a * |(q : ℝ)| = 0 by ring,
              Real.exp_zero, one_mul]
    rw [zero_add]
    dsimp only [w]; rw [dite_eq_left ht]
    have hnn_rhs : 0 ≤ A_coef * ∫ s in Ioo 0 t, w s * (√(t - s))⁻¹ :=
      mul_nonneg hA_nn (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        mul_nonneg (hw_nn s ⟨hs.1, hs.2.le.trans ht.2⟩) (by positivity))
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (iSup_le fun q ↦
      ENNReal.ofReal_le_ofReal (hq_bd q))).trans_eq (ENNReal.toReal_ofReal hnn_rhs)
  have hw_zero := gronwall_volterra_half le_rfl hA_nn hw_meas hw_nn hw_bdd hw_ineq
  -- Deduce D(t, x) = 0 a.e. on a countable dense grid in (0, T] × ℝ, hence D = 0 a.e.
  obtain ⟨Qt, hQt_cnt, hQt_dense⟩ := TopologicalSpace.exists_countable_dense (Ioc (0 : ℝ) T)
  have hgrid : ∀ᵐ om ∂μ, ∀ t ∈ Qt, ∀ q : ℚ,
      D om ⟨t.val, ⟨t.property.1.le, t.property.2⟩⟩ (q : ℝ) = 0 := by
    rw [ae_ball_iff hQt_cnt]; intro t _
    rw [ae_all_iff]; intro q
    have hwt0 : w t.val = 0 :=
      le_antisymm (by simpa using hw_zero t.val t.property) (hw_nn t.val t.property)
    have hsq0 : ∫ om, (D om ⟨t.val, ⟨t.property.1.le, t.property.2⟩⟩ (q : ℝ)) ^ 2 ∂μ = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
      have := hw_fatou t.val t.property (q : ℝ)
      rwa [hwt0, zero_mul] at this
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hbd ⟨t.val, ⟨t.property.1.le, t.property.2⟩⟩ (q : ℝ)).1.integrable_sq).mp hsq0
    exact hae.mono fun om hom ↦ sq_eq_zero_iff.mp hom
  filter_upwards [hgrid] with om hom
  ext t x
  change D om t x = 0
  have hzero_pos : ∀ s : Ioc (0 : ℝ) T, ∀ y : ℝ,
      D om ⟨s.val, ⟨s.property.1.le, s.property.2⟩⟩ y = 0 := by
    intro s y
    have hq_cl : ∀ s' ∈ Qt, D om ⟨s'.val, ⟨s'.property.1.le, s'.property.2⟩⟩ y = 0 :=
      fun s' hs' ↦ by
        have hcl : IsClosed {z : ℝ | D om ⟨s'.val, ⟨s'.property.1.le, s'.property.2⟩⟩ z = 0} :=
          isClosed_eq (D om ⟨s'.val, ⟨s'.property.1.le, s'.property.2⟩⟩).continuous continuous_const
        exact Rat.denseRange_cast.induction_on y hcl (fun q ↦ hom s' hs' q)
    have hcl_t : IsClosed {s' : Ioc (0 : ℝ) T |
        D om ⟨s'.val, ⟨s'.property.1.le, s'.property.2⟩⟩ y = 0} :=
      isClosed_eq (((continuous_eval_const y).comp (D om).continuous).comp (by fun_prop))
        continuous_const
    have hs_mem : s ∈ closure Qt := by rw [hQt_dense.closure_eq]; trivial
    exact hcl_t.closure_subset_iff.mpr hq_cl hs_mem
  rcases eq_or_lt_of_le t.property.1 with ht0 | htpos
  · have hlim : Tendsto (fun n : ℕ ↦ (⟨T / ((n : ℝ) + 1),
        ⟨div_nonneg hT.le (by positivity), div_le_self hT.le (by linarith)⟩⟩ : Icc (0 : ℝ) T))
        atTop (𝓝 t) := by
      rw [tendsto_subtype_rng]
      have h1 : Tendsto (fun n : ℕ ↦ T * (1 / ((n : ℝ) + 1))) atTop (𝓝 (T * 0)) :=
        tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [div_eq_mul_inv, ht0.symm] using h1
    have hval := (((continuous_eval_const x).comp (D om).continuous).continuousAt.tendsto).comp hlim
    have hconst : (fun n : ℕ ↦ D om ⟨T / ((n : ℝ) + 1),
        ⟨div_nonneg hT.le (by positivity), div_le_self hT.le (by linarith)⟩⟩ x) =
        fun _ ↦ (0 : ℝ) := funext fun n ↦
      hzero_pos ⟨T / ((n : ℝ) + 1), ⟨div_pos hT (by positivity), div_le_self hT.le (by linarith)⟩⟩ x
    dsimp only [Function.comp_def] at hval
    rw [hconst] at hval
    exact tendsto_nhds_unique hval tendsto_const_nhds
  · exact hzero_pos ⟨t.val, ⟨htpos, t.property.2⟩⟩ x

/-- **Pathwise uniqueness for whole-line mild SHE solutions** on $[0, T]$. -/
theorem wholeLineMildShe_pathwise_unique {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    (hα : 0 < α) (hT : 0 < T) {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {z₀ : C(ℝ, ℝ)}
    {Z₁ Z₂ : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ₁ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z₁)
    (hZ₂ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z₂) :
    Z₁ =ᵐ[μ] Z₂ := by
  have hzero : (fun om ↦ Z₁ om - Z₂ om) =ᵐ[μ] 0 := by
    refine wholeLineMildShe_diff_ae_zero (lam := lam) hα hT hJ (hZ₁.measurable.sub hZ₂.measurable)
      (hasExpGrowthBound_sub hZ₁.growth hZ₂.growth) fun t ht x ↦ ?_
    obtain ⟨hp1, heq1⟩ := hZ₁.mild_eq t ht x
    obtain ⟨hp2, heq2⟩ := hZ₂.mild_eq t ht x
    have hsub_eq : lineSheMildIntegrand α lam (fun om ↦ Z₁ om - Z₂ om) t x =
        lineSheMildIntegrand α lam Z₁ t x - lineSheMildIntegrand α lam Z₂ t x := by
      ext sz om; simp only [Pi.sub_apply, lineSheMildIntegrand_def]
      by_cases h : 0 < sz.1 ∧ sz.1 ≤ t.val
      · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h]
        simp only [sub_apply]; ring
      · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h, sub_self]
    rw [hsub_eq]
    refine ⟨hp1.sub hp2, ?_⟩
    filter_upwards [heq1, heq2, hJ.map_sub hp1 hp2] with om h1 h2 hs
    simp only [sub_apply]
    rw [hs, Pi.sub_apply, h1, h2]; ring
  exact hzero.mono fun om hom ↦ sub_eq_zero.mp hom

/-- **Pathwise uniqueness for narrow-wedge ($\delta_0$) mild SHE solutions** on $(0, T]$. -/
theorem narrowWedgeMildShe_pathwise_unique {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    (hα : 0 < α) (_hT : 0 < T) {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z₁ Z₂ : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ₁ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z₁)
    (hZ₂ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z₂) :
    Z₁ =ᵐ[μ] Z₂ := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let D : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun om ↦ Z₁ om - Z₂ om
  have hD_meas : Measurable D := hZ₁.measurable.sub hZ₂.measurable
  rcases hZ₁.growth with ⟨M₁, hM₁, hb₁⟩
  rcases hZ₂.growth with ⟨M₂, hM₂, hb₂⟩
  let M : ℝ := 2 * (M₁ + M₂)
  have hM : 0 ≤ M := by positivity
  have hbd : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      MemLp (fun om ↦ D om t x) 2 μ ∧
        ∫ om, (D om t x) ^ 2 ∂μ ≤ M * lineHeatKernel α t.val x ^ 2 := by
    intro t x
    have h1 := hb₁ t x
    have h2 := hb₂ t x
    refine ⟨h1.1.sub h2.1, ?_⟩
    have hpt : ∀ om, (D om t x) ^ 2 ≤ 2 * (Z₁ om t x) ^ 2 + 2 * (Z₂ om t x) ^ 2 := fun om ↦ by
      dsimp only [D]; simp only [sub_apply]
      nlinarith [sq_nonneg (Z₁ om t x + Z₂ om t x)]
    have hint := integral_mono (h1.1.sub h2.1).integrable_sq
      ((h1.1.integrable_sq.const_mul 2).add (h2.1.integrable_sq.const_mul 2)) hpt
    dsimp only [Pi.add_apply, Pi.sub_apply] at hint
    rw [integral_add (h1.1.integrable_sq.const_mul 2) (h2.1.integrable_sq.const_mul 2),
      integral_const_mul, integral_const_mul] at hint
    dsimp only [D, M]; simp only [sub_apply]; linarith [h1.2, h2.2]
  have hD_eq : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam D t x) ∧
        (fun om ↦ D om t x) =ᵐ[μ] J (lineNarrowWedgeMildIntegrand α lam D t x) := fun t x ↦ by
    obtain ⟨hp1, heq1⟩ := hZ₁.mild_eq t x
    obtain ⟨hp2, heq2⟩ := hZ₂.mild_eq t x
    have hsub_eq : lineNarrowWedgeMildIntegrand α lam D t x =
        lineNarrowWedgeMildIntegrand α lam Z₁ t x -
          lineNarrowWedgeMildIntegrand α lam Z₂ t x := by
      ext sz om; simp only [Pi.sub_apply, lineNarrowWedgeMildIntegrand_def]
      by_cases h : 0 < sz.1 ∧ sz.1 < t.val
      · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h]
        dsimp only [D]; simp only [sub_apply]; ring
      · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h, sub_self]
    rw [hsub_eq]
    refine ⟨hp1.sub hp2, ?_⟩
    filter_upwards [heq1, heq2, hJ.map_sub hp1 hp2] with om h1 h2 hs
    dsimp only [D]; simp only [sub_apply]
    rw [hs, Pi.sub_apply, h1, h2]; ring
  let ν := posHalfLineSpaceTimeMeasure
  let w : ℝ → ℝ := fun s ↦
    if hs : s ∈ Ioc (0 : ℝ) T then
      (⨆ q : ℚ, ENNReal.ofReal
        ((lineHeatKernel α s (q : ℝ) ^ 2)⁻¹ * ∫ om, (D om ⟨s, hs⟩ (q : ℝ)) ^ 2 ∂μ)).toReal
    else 0
  have hw_nn : ∀ s ∈ Ioc (0 : ℝ) T, 0 ≤ w s := fun s hs ↦ by
    dsimp only [w]; rw [dite_eq_left hs]; exact ENNReal.toReal_nonneg
  have hw_sup_le : ∀ s (hs : s ∈ Ioc (0 : ℝ) T),
      (⨆ q : ℚ, ENNReal.ofReal
        ((lineHeatKernel α s (q : ℝ) ^ 2)⁻¹ * ∫ om, (D om ⟨s, hs⟩ (q : ℝ)) ^ 2 ∂μ)) ≤
        ENNReal.ofReal M := fun s hs ↦ iSup_le fun q ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have hGne : lineHeatKernel α s (q : ℝ) ≠ 0 := (lineHeatKernel_pos hα hs.1 _).ne'
    calc (lineHeatKernel α s (q : ℝ) ^ 2)⁻¹ * ∫ om, (D om ⟨s, hs⟩ (q : ℝ)) ^ 2 ∂μ
        ≤ (lineHeatKernel α s (q : ℝ) ^ 2)⁻¹ * (M * lineHeatKernel α s (q : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hbd ⟨s, hs⟩ (q : ℝ)).2 (by positivity)
      _ = M := by field_simp [hGne]
  have hw_bdd : ∀ s ∈ Ioc (0 : ℝ) T, w s ≤ M := fun s hs ↦ by
    dsimp only [w]; rw [dite_eq_left hs]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hw_sup_le s hs)).trans_eq
      (ENNReal.toReal_ofReal hM)
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Ioc 0 T)) := by
    let g : ℚ → Ioc (0 : ℝ) T → ℝ≥0∞ := fun q s ↦
      ∫⁻ om, ENNReal.ofReal ((lineHeatKernel α s.val (q : ℝ) ^ 2)⁻¹ * (D om s (q : ℝ)) ^ 2) ∂μ
    have hg_meas : ∀ q : ℚ, Measurable (g q) := fun q ↦ by
      have hG_m : Measurable (fun s : Ioc (0 : ℝ) T ↦
          (lineHeatKernel α s.val (q : ℝ) ^ 2)⁻¹) := by
        have hc : Continuous (fun s : Ioc (0 : ℝ) T ↦
            (((2 * Real.pi * α * s.val) ^ (-(1 / 2 : ℝ)) *
              Real.exp (-((q : ℝ) ^ 2) / (2 * α * s.val))) ^ 2)⁻¹) := by
          refine Continuous.inv₀ (Continuous.pow (Continuous.mul
            (Continuous.rpow_const (by fun_prop) fun s ↦
              Or.inl (by have := s.property.1; positivity))
            (Real.continuous_exp.comp (Continuous.div continuous_const (by fun_prop) fun s ↦
              by have := s.property.1; positivity))) 2) fun s ↦ ?_
          have := s.property.1; positivity
        exact (hc.congr fun s ↦ by rw [lineHeatKernel_of_pos hα s.property.1]).measurable
      have hjoint : Measurable (fun p : Ioc (0 : ℝ) T × Ω ↦
          ENNReal.ofReal
            ((lineHeatKernel α p.1.val (q : ℝ) ^ 2)⁻¹ * (D p.2 p.1 (q : ℝ)) ^ 2)) :=
        ENNReal.measurable_ofReal.comp ((hG_m.comp measurable_fst).mul
          ((measurable_eval_continuous_path hD_meas (q : ℝ)).pow_const 2))
      exact hjoint.lintegral_prod_right'
    let extFun : ℝ → ℝ := fun s ↦
      if hs : s ∈ Ioc (0 : ℝ) T then (⨆ q : ℚ, g q ⟨s, hs⟩).toReal else 0
    have hext_m : Measurable extFun := by
      have hm_sub : Measurable (fun s : Ioc (0 : ℝ) T ↦ (⨆ q : ℚ, g q s).toReal) :=
        ENNReal.measurable_toReal.comp (Measurable.iSup hg_meas)
      have hval : Measurable (fun s : ℝ ↦ if hs : s ∈ Ioc (0 : ℝ) T then
          (⨆ q : ℚ, g q ⟨s, hs⟩).toReal else 0) :=
        Measurable.dite hm_sub measurable_const measurableSet_Ioc
      exact hval
    refine hext_m.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    dsimp only [extFun, w]; rw [dite_eq_left hs, dite_eq_left hs]
    congr 1; refine iSup_congr fun q ↦ ?_
    dsimp only [g]
    have hint : Integrable (fun om ↦
        (lineHeatKernel α s (q : ℝ) ^ 2)⁻¹ * (D om ⟨s, hs⟩ (q : ℝ)) ^ 2) μ :=
      (hbd ⟨s, hs⟩ (q : ℝ)).1.integrable_sq.const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _)),
      integral_const_mul]
  -- Fatou bound: ∀ s ∈ (0, T], ∀ y ∈ ℝ, E[D(s, y)^2] ≤ w(s) * G_α(s, y)^2
  have hw_fatou : ∀ (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) T) (y : ℝ),
      ∫ om, (D om ⟨s, hs⟩ y) ^ 2 ∂μ ≤ w s * lineHeatKernel α s y ^ 2 := by
    intro s hs y
    obtain ⟨q, hq_lim⟩ := rat_exists_seq_tendsto y
    let ts : Ioc (0 : ℝ) T := ⟨s, hs⟩
    have hGy_pos : 0 < lineHeatKernel α s y ^ 2 := sq_pos_of_pos (lineHeatKernel_pos hα hs.1 y)
    have hint_y : Integrable (fun om ↦ (lineHeatKernel α s y ^ 2)⁻¹ * (D om ts y) ^ 2) μ :=
      (hbd ts y).1.integrable_sq.const_mul _
    have hG_cont : Continuous (fun z : ℝ ↦ (lineHeatKernel α s z ^ 2)⁻¹) := by
      have hc : Continuous (fun z : ℝ ↦
          (((2 * Real.pi * α * s) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(z ^ 2) / (2 * α * s))) ^ 2)⁻¹) := by
        refine Continuous.inv₀ (Continuous.pow (continuous_const.mul
          (Real.continuous_exp.comp (by fun_prop))) 2) fun z ↦ ?_
        have := hs.1; positivity
      exact hc.congr fun z ↦ by rw [lineHeatKernel_of_pos hα hs.1]
    have hfatou : ENNReal.ofReal ((lineHeatKernel α s y ^ 2)⁻¹ * ∫ om, (D om ts y) ^ 2 ∂μ) ≤
        ENNReal.ofReal (w s) := by
      rw [← integral_const_mul,
        ofReal_integral_eq_lintegral_ofReal hint_y
          (.of_forall fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _))]
      have hpt_lim : ∀ om, Tendsto (fun n ↦
          ENNReal.ofReal ((lineHeatKernel α s (q n : ℝ) ^ 2)⁻¹ * (D om ts (q n : ℝ)) ^ 2))
          atTop (𝓝 (ENNReal.ofReal ((lineHeatKernel α s y ^ 2)⁻¹ * (D om ts y) ^ 2))) := fun om ↦
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((hG_cont.continuousAt.tendsto.comp hq_lim).mul
            (((D om ts).continuous.continuousAt.tendsto.comp hq_lim).pow 2))
      have hliminf : (fun om ↦ ENNReal.ofReal ((lineHeatKernel α s y ^ 2)⁻¹ * (D om ts y) ^ 2)) =
          fun om ↦ liminf (fun n ↦
            ENNReal.ofReal ((lineHeatKernel α s (q n : ℝ) ^ 2)⁻¹ * (D om ts (q n : ℝ)) ^ 2))
            atTop := funext fun om ↦ (hpt_lim om).liminf_eq.symm
      rw [hliminf]
      refine (lintegral_liminf_le (fun n ↦ ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((((continuous_eval_const (q n : ℝ)).comp
          (continuous_eval_const ts)).measurable.comp hD_meas).pow_const 2)))).trans ?_
      have hterm : ∀ n, ∫⁻ om, ENNReal.ofReal ((lineHeatKernel α s (q n : ℝ) ^ 2)⁻¹ *
          (D om ts (q n : ℝ)) ^ 2) ∂μ ≤ ENNReal.ofReal (w s) := fun n ↦ by
        have hint_n : Integrable (fun om ↦
            (lineHeatKernel α s (q n : ℝ) ^ 2)⁻¹ * (D om ts (q n : ℝ)) ^ 2) μ :=
          (hbd ts (q n : ℝ)).1.integrable_sq.const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hint_n
            (.of_forall fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _)),
          integral_const_mul]
        dsimp only [w]; rw [dite_eq_left hs]
        have hlt_top : (⨆ r : ℚ, ENNReal.ofReal
            ((lineHeatKernel α s (r : ℝ) ^ 2)⁻¹ * ∫ om, (D om ts (r : ℝ)) ^ 2 ∂μ)) ≠ ∞ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hw_sup_le s hs)
        rw [ENNReal.ofReal_toReal hlt_top]
        exact le_iSup (fun r : ℚ ↦ ENNReal.ofReal
          ((lineHeatKernel α s (r : ℝ) ^ 2)⁻¹ * ∫ om, (D om ts (r : ℝ)) ^ 2 ∂μ)) (q n)
      exact liminf_le_of_frequently_le' (Frequently.of_forall hterm)
    have hreal : (lineHeatKernel α s y ^ 2)⁻¹ * ∫ om, (D om ts y) ^ 2 ∂μ ≤ w s :=
      (ENNReal.ofReal_le_ofReal_iff (hw_nn s hs)).mp hfatou
    have hGy_ne : lineHeatKernel α s y ≠ 0 := (lineHeatKernel_pos hα hs.1 y).ne'
    calc ∫ om, (D om ts y) ^ 2 ∂μ
        = lineHeatKernel α s y ^ 2 * ((lineHeatKernel α s y ^ 2)⁻¹ * ∫ om, (D om ts y) ^ 2 ∂μ) := by
          field_simp [hGy_ne]
      _ ≤ lineHeatKernel α s y ^ 2 * w s := mul_le_mul_of_nonneg_left hreal hGy_pos.le
      _ = w s * lineHeatKernel α s y ^ 2 := mul_comm _ _
  -- Narrow-wedge Volterra inequality for w
  let A_nw : ℝ := lam ^ 2 / (2 * √(Real.pi * α))
  have hAnw_nn : 0 ≤ A_nw := by positivity
  have hw_ineq : ∀ t ∈ Ioc (0 : ℝ) T,
      w t ≤ 0 + A_nw * √t * ∫ s in Ioo 0 t, w s * (√((t - s) * s))⁻¹ := by
    intro t ht
    let tt : Ioc (0 : ℝ) T := ⟨t, ht⟩
    have hq_bd : ∀ q : ℚ, (lineHeatKernel α t (q : ℝ) ^ 2)⁻¹ * ∫ om, (D om tt (q : ℝ)) ^ 2 ∂μ ≤
        A_nw * √t * ∫ s in Ioo 0 t, w s * (√((t - s) * s))⁻¹ := by
      intro q
      obtain ⟨hpred, hmild⟩ := hD_eq tt (q : ℝ)
      have hisom : ∫ om, (D om tt (q : ℝ)) ^ 2 ∂μ =
          ∫ p, (lineNarrowWedgeMildIntegrand α lam D tt (q : ℝ) p.1 p.2) ^ 2 ∂(ν.prod μ) := by
        rw [integral_congr_ae (hmild.mono fun om hom ↦ congrArg (· ^ 2) hom)]
        exact (hJ.isometry _ hpred).2.2
      have hsq : Integrable (fun p : (ℝ × ℝ) × Ω ↦
          (lineNarrowWedgeMildIntegrand α lam D tt (q : ℝ) p.1 p.2) ^ 2) (ν.prod μ) :=
        hpred.memLp.integrable_sq
      have hint_z : Integrable (fun z : ℝ × ℝ ↦
          ∫ om, (lineNarrowWedgeMildIntegrand α lam D tt (q : ℝ) z om) ^ 2 ∂μ)
          ((volume.restrict (Ioi 0)).prod volume) := hsq.integral_prod_left
      have hlhs_eq : ∫ om, (D om tt (q : ℝ)) ^ 2 ∂μ =
          ∫ s in Ioo (0 : ℝ) t,
            ∫ y : ℝ, ∫ om,
              (lineNarrowWedgeMildIntegrand α lam D tt (q : ℝ) (s, y) om) ^ 2 ∂μ := by
        rw [hisom, integral_prod _ hsq]
        dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def, integral_prod _ hint_z,
          ← Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
        have h0 : ∀ y om, lineNarrowWedgeMildIntegrand α lam D tt (q : ℝ) (s, y) om = 0 :=
          fun y om ↦ by
            rw [lineNarrowWedgeMildIntegrand_def]; dsimp only [tt]; exact dite_eq_right hs
        simp [h0]
      rw [hlhs_eq]
      have hinner_le : ∀ s ∈ Ioo (0 : ℝ) t,
          (∫ y : ℝ, ∫ om, (lineNarrowWedgeMildIntegrand α lam D tt (q : ℝ) (s, y) om) ^ 2 ∂μ) ≤
            (A_nw * √t * lineHeatKernel α t (q : ℝ) ^ 2) * (w s * (√((t - s) * s))⁻¹) := by
        intro s hs
        have hsIoc : s ∈ Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans ht.2⟩
        let ts : Ioc (0 : ℝ) T := ⟨s, hsIoc⟩
        have hcongr_y : ∀ y : ℝ,
            (∫ om, (lineNarrowWedgeMildIntegrand α lam D tt (q : ℝ) (s, y) om) ^ 2 ∂μ) =
              lam ^ 2 * lineHeatKernel α (t - s) ((q : ℝ) - y) ^ 2 *
                ∫ om, (D om ts y) ^ 2 ∂μ := fun y ↦ by
          have hcongr_om : (fun om ↦
              (lineNarrowWedgeMildIntegrand α lam D tt (q : ℝ) (s, y) om) ^ 2) =
              fun om ↦ (lam ^ 2 * lineHeatKernel α (t - s) ((q : ℝ) - y) ^ 2) *
                (D om ts y) ^ 2 := by
            ext om
            rw [lineNarrowWedgeMildIntegrand_def,
              dite_eq_left (⟨hs.1, hs.2⟩ : 0 < s ∧ s < tt.val)]
            dsimp only [tt, ts]; ring
          rw [hcongr_om, integral_const_mul]
        have hdom_int : Integrable (fun y : ℝ ↦
            (lam ^ 2 * w s) *
              (lineHeatKernel α (t - s) ((q : ℝ) - y) ^ 2 * lineHeatKernel α s y ^ 2)) :=
          (integrable_lineHeatKernel_sq_mul_sq hα hs.1 hs.2 (q : ℝ)).const_mul _
        have hpt_y : ∀ y : ℝ,
            (∫ om, (lineNarrowWedgeMildIntegrand α lam D tt (q : ℝ) (s, y) om) ^ 2 ∂μ) ≤
              (lam ^ 2 * w s) * (lineHeatKernel α (t - s) ((q : ℝ) - y) ^ 2 *
                lineHeatKernel α s y ^ 2) := fun y ↦ by
          rw [hcongr_y y]
          calc lam ^ 2 * lineHeatKernel α (t - s) ((q : ℝ) - y) ^ 2 * ∫ om, (D om ts y) ^ 2 ∂μ
              ≤ lam ^ 2 * lineHeatKernel α (t - s) ((q : ℝ) - y) ^ 2 *
                  (w s * lineHeatKernel α s y ^ 2) :=
                mul_le_mul_of_nonneg_left (hw_fatou s hsIoc y) (by positivity)
            _ = (lam ^ 2 * w s) * (lineHeatKernel α (t - s) ((q : ℝ) - y) ^ 2 *
                  lineHeatKernel α s y ^ 2) := by ring
        have hsub_int : Integrable (fun y : ℝ ↦
            ∫ om, (lineNarrowWedgeMildIntegrand α lam D tt (q : ℝ) (s, y) om) ^ 2 ∂μ) := by
          refine hdom_int.mono' ?_ (.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]; exact hpt_y y)
          have hjoint_y : Measurable (fun p : ℝ × Ω ↦ (D p.2 ts p.1) ^ 2) :=
            (continuous_eval.measurable.comp
              (((continuous_eval_const ts).measurable.comp hD_meas).comp measurable_snd
                |>.prodMk measurable_fst)).pow_const 2
          have hsm : StronglyMeasurable (fun y : ℝ ↦
              lam ^ 2 * lineHeatKernel α (t - s) ((q : ℝ) - y) ^ 2 * ∫ om, (D om ts y) ^ 2 ∂μ) :=
            (measurable_const.mul (((measurable_lineHeatKernel α).comp
              (measurable_const.prodMk (measurable_const.sub measurable_id))).pow_const 2)
              |>.stronglyMeasurable).mul hjoint_y.stronglyMeasurable.integral_prod_right
          simpa only [← funext hcongr_y] using hsm.aestronglyMeasurable
        calc (∫ y : ℝ, ∫ om, (lineNarrowWedgeMildIntegrand α lam D tt (q : ℝ) (s, y) om) ^ 2 ∂μ)
            ≤ ∫ y : ℝ, (lam ^ 2 * w s) *
                (lineHeatKernel α (t - s) ((q : ℝ) - y) ^ 2 * lineHeatKernel α s y ^ 2) :=
              integral_mono hsub_int hdom_int hpt_y
          _ = (lam ^ 2 * w s) * ∫ y : ℝ,
                lineHeatKernel α (t - s) ((q : ℝ) - y) ^ 2 * lineHeatKernel α s y ^ 2 :=
              MeasureTheory.integral_const_mul _ _
          _ = (lam ^ 2 * w s) *
                ((√t / (2 * √(Real.pi * α) * √((t - s) * s))) *
                  lineHeatKernel α t (q : ℝ) ^ 2) := by
              rw [integral_lineHeatKernel_sq_mul_sq hα hs.1 hs.2 (q : ℝ)]
          _ = (A_nw * √t * lineHeatKernel α t (q : ℝ) ^ 2) * (w s * (√((t - s) * s))⁻¹) := by
              dsimp only [A_nw]; ring
      have hbeta_int : IntegrableOn (fun s : ℝ ↦ (√((t - s) * s))⁻¹) (Ioo 0 t) := by
        simpa only [sub_zero] using integrableOn_inv_sqrt_mul_sqrt ht.1
      have hint_rhs : IntegrableOn (fun s : ℝ ↦
          (A_nw * √t * lineHeatKernel α t (q : ℝ) ^ 2) * (w s * (√((t - s) * s))⁻¹)) (Ioo 0 t) := by
        refine ((hbeta_int.const_mul M).const_mul
          (A_nw * √t * lineHeatKernel α t (q : ℝ) ^ 2)).mono' ?_ ?_
        · exact ((hw_meas.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2))).mul
            ((Real.continuous_sqrt.comp (by fun_prop)).measurable.inv
              |>.aestronglyMeasurable)).const_mul _
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hsIoc : s ∈ Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans ht.2⟩
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
            (mul_nonneg (hw_nn s hsIoc) (by positivity)))]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hw_bdd s hsIoc) (by positivity)) (by positivity)
      have hint_lhs : IntegrableOn (fun s : ℝ ↦
          ∫ y : ℝ, ∫ om, (lineNarrowWedgeMildIntegrand α lam D tt (q : ℝ) (s, y) om) ^ 2 ∂μ)
          (Ioo 0 t) := IntegrableOn.mono_set hint_z.integral_prod_left Ioo_subset_Ioi_self
      have hs_mono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo hinner_le
      rw [MeasureTheory.integral_const_mul] at hs_mono
      have hGne : lineHeatKernel α t (q : ℝ) ≠ 0 := (lineHeatKernel_pos hα ht.1 _).ne'
      calc (lineHeatKernel α t (q : ℝ) ^ 2)⁻¹ *
            ∫ s in Ioo 0 t,
              ∫ y : ℝ, ∫ om, (lineNarrowWedgeMildIntegrand α lam D tt (q : ℝ) (s, y) om) ^ 2 ∂μ
          ≤ (lineHeatKernel α t (q : ℝ) ^ 2)⁻¹ *
              (A_nw * √t * lineHeatKernel α t (q : ℝ) ^ 2 *
                ∫ s in Ioo 0 t, w s * (√((t - s) * s))⁻¹) :=
            mul_le_mul_of_nonneg_left hs_mono (by positivity)
        _ = A_nw * √t * ∫ s in Ioo 0 t, w s * (√((t - s) * s))⁻¹ := by
            field_simp [hGne]
    rw [zero_add]
    dsimp only [w]; rw [dite_eq_left ht]
    have hnn_rhs : 0 ≤ A_nw * √t * ∫ s in Ioo 0 t, w s * (√((t - s) * s))⁻¹ :=
      mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        mul_nonneg (hw_nn s ⟨hs.1, hs.2.le.trans ht.2⟩) (by positivity))
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (iSup_le fun q ↦
      ENNReal.ofReal_le_ofReal (hq_bd q))).trans_eq (ENNReal.toReal_ofReal hnn_rhs)
  have hw_zero := gronwall_volterra_narrowWedge le_rfl hAnw_nn hw_meas hw_nn hw_bdd hw_ineq
  obtain ⟨Qt, hQt_cnt, hQt_dense⟩ := TopologicalSpace.exists_countable_dense (Ioc (0 : ℝ) T)
  have hgrid : ∀ᵐ om ∂μ, ∀ t ∈ Qt, ∀ q : ℚ, D om t (q : ℝ) = 0 := by
    rw [ae_ball_iff hQt_cnt]; intro t _
    rw [ae_all_iff]; intro q
    have hwt0 : w t.val = 0 :=
      le_antisymm (by simpa using hw_zero t.val t.property) (hw_nn t.val t.property)
    have hsq0 : ∫ om, (D om t (q : ℝ)) ^ 2 ∂μ = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
      have := hw_fatou t.val t.property (q : ℝ)
      rwa [hwt0, zero_mul] at this
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hbd t (q : ℝ)).1.integrable_sq).mp hsq0
    exact hae.mono fun om hom ↦ sq_eq_zero_iff.mp hom
  filter_upwards [hgrid] with om hom
  have hD0 : D om = 0 := by
    ext t y
    change D om t y = 0
    have hq_cl : ∀ s' ∈ Qt, D om s' y = 0 := fun s' hs' ↦ by
      have hcl : IsClosed {z : ℝ | D om s' z = 0} :=
        isClosed_eq (D om s').continuous continuous_const
      exact Rat.denseRange_cast.induction_on y hcl (fun q ↦ hom s' hs' q)
    have hcl_t : IsClosed {s' : Ioc (0 : ℝ) T | D om s' y = 0} :=
      isClosed_eq ((continuous_eval_const y).comp (D om).continuous) continuous_const
    have ht_mem : t ∈ closure Qt := by rw [hQt_dense.closure_eq]; trivial
    exact hcl_t.closure_subset_iff.mpr hq_cl ht_mem
  exact sub_eq_zero.mp hD0

end MildPathwiseUniqueness

end ProbabilityTheory
