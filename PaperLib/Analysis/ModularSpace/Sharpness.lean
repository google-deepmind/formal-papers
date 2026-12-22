module

public import PaperLib.Analysis.ModularSpace.FixedPoint
public import PaperLib.Analysis.ModularSpace.Instances

/-!
# $\Delta_2$ Convergence Consequences and Fatou Sharpness for Modular Quasi-Contractions

This module establishes the topological consequences of the $\Delta_2$ doubling condition on a
Nakano–Musielak modular space `ρ.space` (finiteness of `ρ` on `ρ.space`, continuity of addition and
arbitrary scalar multiplication under `ρ`-convergence, and the `ρ`-Cauchy property of `ρ`-convergent
sequences) together with Khamsi's dyadic counterexample on `jumpModular` proving that the Fatou
hypothesis in Khamsi's modular quasi-contraction fixed-point theorem cannot be omitted even when
`ρ` is everywhere finite, complete, and satisfies `HasDelta2`.

## Main declarations

* `FunctionModular.HasDelta2.ne_top_of_mem_space`,
  `FunctionModular.HasDelta2.mem_space_iff_ne_top`,
  `FunctionModular.HasDelta2.tendsto_add`, `FunctionModular.HasDelta2.tendsto_smul`,
  `FunctionModular.HasDelta2.isCauchySeq_of_tendsto`: finiteness on `ρ.space`, algebraic stability
  of `ρ`-limits, and the `ρ`-Cauchy property of `ρ`-convergent sequences under `HasDelta2`.
* `FunctionModular.khamsiCounterexampleSet`, `FunctionModular.khamsiCounterexampleMap`:
  the compact dyadic subset `{0} ∪ {(1 / 2) ^ n | n : ℕ} ⊆ ℝ` and fixed-point-free map sending `0`
  to `1` and `x ≠ 0` to `x / 2`.
* `FunctionModular.zero_mem_khamsiCounterexampleSet`,
  `FunctionModular.one_mem_khamsiCounterexampleSet`,
  `FunctionModular.khamsiCounterexampleSet_subset_space`,
  `FunctionModular.mapsTo_khamsiCounterexampleMap`,
  `FunctionModular.iterate_khamsiCounterexampleMap_one`,
  `FunctionModular.khamsiCounterexampleMap_ne_self`: invariance, Picard iterates `T^[n] 1 = 2⁻ⁿ`,
  and absence of fixed points on `khamsiCounterexampleSet`.
* `FunctionModular.isComplete_khamsiCounterexampleSet`,
  `FunctionModular.isQuasiContractionOn_khamsiCounterexampleMap`,
  `FunctionModular.orbitDiam_khamsiCounterexampleMap_one`,
  `FunctionModular.orbitDiam_khamsiCounterexampleMap_one_lt_top`,
  `FunctionModular.tendsto_iterate_khamsiCounterexampleMap_one`: `jumpModular`-completeness, the
  `(1 / 2)`-quasi-contraction bound, exact orbit diameter `1 < ⊤`, and `jumpModular`-convergence of
  `T^[n] 1` to `0`.
* `FunctionModular.khamsiCounterexample_sharpness`,
  `FunctionModular.exists_quasiContraction_not_fixedPt_without_fatou`: combined sharpness theorems
  showing that all non-Fatou hypotheses of `khamsi_quasiContraction_fixedPoint` hold on
  `jumpModular` while the Picard limit `0` is not a fixed point and `T` is fixed-point free on `C`.

## References

* Abderrahman Baza, Mohamed Rossafi, *On the stability of radical functional equation in modular
  space*, arXiv:2408.10225 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace FunctionModular

/-! ### Topological Consequences of the $\Delta_2$-Condition -/

section Delta2Consequences

variable {𝕜 Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]

private lemma map_add_le_of_hasDelta2 {ρ : FunctionModular 𝕜 Y} {τ : ℝ} (hΔ : ρ.HasDelta2 τ)
    {u v : Y} (hu : u ∈ ρ.space) (hv : v ∈ ρ.space) :
    ρ (u + v) ≤ ENNReal.ofReal τ * (ρ u + ρ v) := by
  let w : Y := (RCLike.ofReal (1 / 2) : 𝕜) • u + (RCLike.ofReal (1 / 2) : 𝕜) • v
  have hw : w ∈ ρ.space := ρ.space.add_mem (ρ.space.smul_mem _ hu) (ρ.space.smul_mem _ hv)
  have h2 : (2 : 𝕜) * (RCLike.ofReal (1 / 2) : 𝕜) = 1 := by simp [map_ofNat]
  have h2w : (2 : 𝕜) • w = u + v := by
    dsimp only [w]
    rw [smul_add, smul_smul, smul_smul, h2, one_smul, one_smul]
  rw [← h2w]
  exact (hΔ.two_smul_le hw).trans
    (mul_le_mul_right (ρ.map_smul_add_le (by norm_num) (by norm_num) (by norm_num) u v) _)

/-- Under `HasDelta2 τ`, every element `u ∈ ρ.space` has finite modular value (`ρ u ≠ ⊤`). -/
theorem HasDelta2.ne_top_of_mem_space {ρ : FunctionModular 𝕜 Y} {τ : ℝ} (hΔ : ρ.HasDelta2 τ)
    {u : Y} (hu : u ∈ ρ.space) : ρ u ≠ ⊤ := by
  rcases Metric.mem_nhds_iff.1
      ((ENNReal.tendsto_nhds_zero.1 (ρ.mem_space_iff_real.1 hu)) 1 one_pos) with ⟨δ, hδ, hball⟩
  set t : ℝ := δ / 2
  have ht : 0 < t := half_pos hδ
  let v : Y := (RCLike.ofReal t : 𝕜) • u
  have hv_le : ρ v ≤ 1 := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht]
    exact half_lt_self hδ)
  obtain ⟨n, hn⟩ := exists_lt_of_tendsto_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)) 0 t⁻¹
  have h1le : 1 ≤ (2 : ℝ) ^ n * t := by
    have hmul := mul_le_mul_of_nonneg_right hn.2.le ht.le
    rwa [inv_mul_cancel₀ ht.ne'] at hmul
  have hnorm : ‖(1 : 𝕜)‖ ≤ ‖((2 : 𝕜) ^ n) * (RCLike.ofReal t : 𝕜)‖ := by
    rw [norm_one, norm_mul, norm_pow, RCLike.norm_ofNat, RCLike.norm_ofReal, abs_of_pos ht]
    exact h1le
  have hle : ρ u ≤ (ENNReal.ofReal τ) ^ n * ρ v := by
    calc
      ρ u = ρ ((1 : 𝕜) • u) := (one_smul 𝕜 u).symm ▸ rfl
      _ ≤ ρ ((((2 : 𝕜) ^ n) * (RCLike.ofReal t : 𝕜)) • u) := ρ.mono_smul_of_norm_le hnorm u
      _ = ρ (((2 : 𝕜) ^ n) • v) := by rw [mul_smul]
      _ ≤ (ENNReal.ofReal τ) ^ n * ρ v := hasDelta2_pow_two_smul_le hΔ n (ρ.space.smul_mem _ hu)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ne_top_of_le_ne_top ENNReal.one_ne_top hv_le)) hle

/-- For a convex modular satisfying `HasDelta2 τ`, `ρ.space` coincides with `{u : Y | ρ u ≠ ⊤}`. -/
theorem HasDelta2.mem_space_iff_ne_top {ρ : FunctionModular 𝕜 Y} [ρ.IsConvex] {τ : ℝ}
    (hΔ : ρ.HasDelta2 τ) {u : Y} : u ∈ ρ.space ↔ ρ u ≠ ⊤ :=
  ⟨hΔ.ne_top_of_mem_space, ρ.mem_space_of_ne_top⟩

/-- Under `HasDelta2 τ`, addition preserves `ρ`-convergence in `ρ.space`. -/
theorem HasDelta2.tendsto_add {ρ : FunctionModular 𝕜 Y} {τ : ℝ} (hΔ : ρ.HasDelta2 τ)
    {ι : Type*} {u v : ι → Y} {l : Filter ι} {x y : Y}
    (hu_mem : ∀ i, u i ∈ ρ.space) (hv_mem : ∀ i, v i ∈ ρ.space)
    (hx_mem : x ∈ ρ.space) (hy_mem : y ∈ ρ.space)
    (hu : ρ.Tendsto u l x) (hv : ρ.Tendsto v l y) :
    ρ.Tendsto (fun i ↦ u i + v i) l (x + y) := by
  rw [ρ.tendsto_iff]
  have hsum : Filter.Tendsto
      (fun i ↦ ENNReal.ofReal τ * (ρ (u i - x) + ρ (v i - y))) l (𝓝 0) := by
    have hadd : Filter.Tendsto (fun i ↦ ρ (u i - x) + ρ (v i - y)) l (𝓝 0) := by
      simpa using (ρ.tendsto_iff.1 hu).add (ρ.tendsto_iff.1 hv)
    simpa using ENNReal.Tendsto.const_mul hadd (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le)
    fun i ↦ ?_
  rw [add_sub_add_comm]
  exact map_add_le_of_hasDelta2 hΔ (ρ.space.sub_mem (hu_mem i) hx_mem)
    (ρ.space.sub_mem (hv_mem i) hy_mem)

/-- Under `HasDelta2 τ`, scalar multiplication by any `c : 𝕜` preserves `ρ`-convergence in
`ρ.space`. -/
theorem HasDelta2.tendsto_smul {ρ : FunctionModular 𝕜 Y} {τ : ℝ} (hΔ : ρ.HasDelta2 τ)
    {ι : Type*} {u : ι → Y} {l : Filter ι} {x : Y}
    (hu_mem : ∀ i, u i ∈ ρ.space) (hx_mem : x ∈ ρ.space) (c : 𝕜)
    (hu : ρ.Tendsto u l x) : ρ.Tendsto (fun i ↦ c • u i) l (c • x) := by
  rw [ρ.tendsto_iff]
  obtain ⟨m, hm⟩ := exists_lt_of_tendsto_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)) 0 ‖c‖
  have hnorm : ‖c‖ ≤ ‖((2 : 𝕜) ^ m)‖ := by rw [norm_pow, RCLike.norm_ofNat]; exact hm.2.le
  have hlim : Filter.Tendsto (fun i ↦ (ENNReal.ofReal τ) ^ m * ρ (u i - x)) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ρ.tendsto_iff.1 hu)
      (Or.inr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
    fun i ↦ ?_
  rw [← smul_sub]
  exact (ρ.mono_smul_of_norm_le hnorm (u i - x)).trans
    (hasDelta2_pow_two_smul_le hΔ m (ρ.space.sub_mem (hu_mem i) hx_mem))

/-- Under `HasDelta2 τ`, every `ρ`-convergent sequence in `ρ.space` is `ρ`-Cauchy. -/
theorem HasDelta2.isCauchySeq_of_tendsto {ρ : FunctionModular 𝕜 Y} {τ : ℝ} (hΔ : ρ.HasDelta2 τ)
    {u : ℕ → Y} {x : Y} (hu_mem : ∀ n, u n ∈ ρ.space) (hx_mem : x ∈ ρ.space)
    (hu : ρ.Tendsto u Filter.atTop x) : ρ.IsCauchySeq u := by
  rw [ρ.isCauchySeq_def]
  have hu' := ρ.tendsto_iff.1 hu
  have hfst : Filter.Tendsto Prod.fst (Filter.atTop : Filter (ℕ × ℕ)) Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun N ↦ ⟨(N, 0), fun _ hp ↦ hp.1⟩
  have hsnd : Filter.Tendsto Prod.snd (Filter.atTop : Filter (ℕ × ℕ)) Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun N ↦ ⟨(0, N), fun _ hp ↦ hp.2⟩
  have hsum : Filter.Tendsto
      (fun p : ℕ × ℕ ↦ ENNReal.ofReal τ * (ρ (u p.1 - x) + ρ (u p.2 - x)))
      Filter.atTop (𝓝 0) := by
    have hadd : Filter.Tendsto (fun p : ℕ × ℕ ↦ ρ (u p.1 - x) + ρ (u p.2 - x))
        Filter.atTop (𝓝 0) := by
      simpa using (hu'.comp hfst).add (hu'.comp hsnd)
    simpa using ENNReal.Tendsto.const_mul hadd (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le)
    fun p ↦ ?_
  rw [← sub_add_sub_cancel (u p.1) x (u p.2), ← ρ.map_sub_rev x (u p.2)]
  exact map_add_le_of_hasDelta2 hΔ (ρ.space.sub_mem (hu_mem p.1) hx_mem)
    (ρ.space.sub_mem hx_mem (hu_mem p.2))

end Delta2Consequences

/-! ### Khamsi's Counterexample: Sharpness of the Fatou Hypothesis -/

section KhamsiCounterexample

/-- The compact dyadic subset `{0} ∪ {(1 / 2) ^ n | n : ℕ}` of `ℝ` witnessing sharpness of the
Fatou hypothesis in Khamsi's modular quasi-contraction fixed-point theorem on `jumpModular`. -/
noncomputable def khamsiCounterexampleSet : Set ℝ :=
  {0} ∪ Set.range (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n))

/-- Definitional unfolding of `FunctionModular.khamsiCounterexampleSet`. -/
theorem khamsiCounterexampleSet_def :
    khamsiCounterexampleSet = {0} ∪ Set.range (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n)) := rfl

@[simp, grind =] theorem mem_khamsiCounterexampleSet_iff {x : ℝ} :
    x ∈ khamsiCounterexampleSet ↔ x = 0 ∨ ∃ n : ℕ, (2⁻¹ : ℝ) ^ n = x := by
  simp [khamsiCounterexampleSet]

/-- `0` belongs to `khamsiCounterexampleSet`. -/
theorem zero_mem_khamsiCounterexampleSet : (0 : ℝ) ∈ khamsiCounterexampleSet :=
  Or.inl rfl

/-- `1` belongs to `khamsiCounterexampleSet` (as `(1 / 2) ^ 0`). -/
theorem one_mem_khamsiCounterexampleSet : (1 : ℝ) ∈ khamsiCounterexampleSet :=
  Or.inr ⟨0, pow_zero _⟩

/-- `khamsiCounterexampleSet` is nonempty. -/
theorem khamsiCounterexampleSet_nonempty : khamsiCounterexampleSet.Nonempty :=
  ⟨1, one_mem_khamsiCounterexampleSet⟩

/-- `khamsiCounterexampleSet` is contained in `(jumpModular.space : Set ℝ)`. -/
theorem khamsiCounterexampleSet_subset_space :
    khamsiCounterexampleSet ⊆ (jumpModular.space : Set ℝ) := by
  rw [space_jumpModular, Submodule.top_coe]
  exact Set.subset_univ _

/-- Khamsi's fixed-point-free self-map on `khamsiCounterexampleSet`, sending `0` to `1` and any
nonzero `x : ℝ` to `x / 2`. -/
noncomputable def khamsiCounterexampleMap (x : ℝ) : ℝ :=
  if x = 0 then 1 else x / 2

/-- Definitional unfolding of `FunctionModular.khamsiCounterexampleMap`. -/
theorem khamsiCounterexampleMap_def (x : ℝ) :
    khamsiCounterexampleMap x = if x = 0 then 1 else x / 2 := rfl

@[simp, grind =] theorem khamsiCounterexampleMap_zero : khamsiCounterexampleMap 0 = 1 :=
  ite_eq_left rfl

/-- On nonzero inputs `x ≠ 0`, `khamsiCounterexampleMap x = x / 2`. -/
theorem khamsiCounterexampleMap_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    khamsiCounterexampleMap x = x / 2 :=
  ite_eq_right hx

/-- `khamsiCounterexampleMap` shifts each dyadic power `(1 / 2) ^ n` to `(1 / 2) ^ (n + 1)`. -/
theorem khamsiCounterexampleMap_half_pow (n : ℕ) :
    khamsiCounterexampleMap ((1 / 2 : ℝ) ^ n) = (1 / 2 : ℝ) ^ (n + 1) := by
  rw [khamsiCounterexampleMap_of_ne_zero (pow_ne_zero n (by norm_num)), pow_succ]
  ring

/-- `khamsiCounterexampleMap` maps `khamsiCounterexampleSet` into itself. -/
theorem mapsTo_khamsiCounterexampleMap :
    Set.MapsTo khamsiCounterexampleMap khamsiCounterexampleSet khamsiCounterexampleSet := by
  rintro x (rfl | ⟨n, rfl⟩)
  · rw [khamsiCounterexampleMap_zero]
    exact one_mem_khamsiCounterexampleSet
  · rw [khamsiCounterexampleMap_half_pow]
    exact Or.inr ⟨n + 1, rfl⟩

/-- The `n`-th Picard iterate of `khamsiCounterexampleMap` starting at `1` equals `(1 / 2) ^ n`. -/
theorem iterate_khamsiCounterexampleMap_one (n : ℕ) :
    khamsiCounterexampleMap^[n] 1 = (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, khamsiCounterexampleMap_half_pow]

/-- `khamsiCounterexampleMap` has no fixed point in `khamsiCounterexampleSet`. -/
theorem khamsiCounterexampleMap_ne_self {x : ℝ} (hx : x ∈ khamsiCounterexampleSet) :
    khamsiCounterexampleMap x ≠ x := by
  rcases hx with rfl | ⟨n, rfl⟩
  · simp
  · rw [khamsiCounterexampleMap_half_pow, pow_succ]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := pow_pos (by norm_num) n
    linarith

/-- `khamsiCounterexampleSet` is `jumpModular`-complete. -/
theorem isComplete_khamsiCounterexampleSet : jumpModular.IsComplete khamsiCounterexampleSet := by
  rw [jumpModular.isComplete_iff]
  intro u hu hc
  obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete (isCauchySeq_jumpModular_iff.1 hc)
  refine ⟨x, ?_, tendsto_jumpModular_iff.2 hx_lim⟩
  by_cases hx0 : x = 0
  · exact hx0 ▸ zero_mem_khamsiCounterexampleSet
  · have hpos : 0 < |x| / 2 := half_pos (abs_pos.2 hx0)
    have hpow0 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hpow0.eventually (Iio_mem_nhds hpos))
    let S : Finset ℝ := (Finset.range N).image (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)
    have hS_sub : (S : Set ℝ) ⊆ khamsiCounterexampleSet := by
      intro z hz
      rcases Finset.mem_image.1 hz with ⟨n, -, rfl⟩
      exact Or.inr ⟨n, rfl⟩
    have hev : ∀ᶠ k in Filter.atTop, u k ∈ (S : Set ℝ) := by
      filter_upwards [hx_lim.eventually (Metric.ball_mem_nhds x hpos)] with k hk
      have hdist : |x - u k| < |x| / 2 := by
        simpa only [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hk
      have huk_gt : |x| / 2 < |u k| := by linarith [abs_sub_abs_le_abs_sub x (u k)]
      rcases hu k with hu0 | ⟨m, hm⟩
      · exfalso; rw [hu0, abs_zero] at huk_gt; linarith
      · change (1 / 2 : ℝ) ^ m = u k at hm
        refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨m, Finset.mem_range.2 ?_, hm⟩)
        by_contra hmN
        have hle : (1 / 2 : ℝ) ^ m < |x| / 2 := hN m (not_lt.1 hmN)
        rw [← hm, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m)] at huk_gt
        linarith
    exact hS_sub (S.finite_toSet.isClosed.mem_of_tendsto hx_lim hev)

private lemma abs_half_pow_sub_lt_one (n m : ℕ) :
    |(1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ m| < 1 := by
  have hn0 : (0 : ℝ) < (1 / 2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hm0 : (0 : ℝ) < (1 / 2 : ℝ) ^ m := pow_pos (by norm_num) m
  have hn1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hm1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact abs_lt.2 ⟨by linarith, by linarith⟩

private lemma jumpModular_zero_sub_khamsiMap_zero :
    jumpModular (0 - khamsiCounterexampleMap 0) = ENNReal.ofReal 2 := by
  rw [khamsiCounterexampleMap_zero, jumpModular_apply]
  norm_num

private lemma jumpModular_khamsiMap_zero_sub_half_pow (m : ℕ) :
    jumpModular (khamsiCounterexampleMap 0 - khamsiCounterexampleMap ((1 / 2 : ℝ) ^ m)) ≤ 1 := by
  rw [khamsiCounterexampleMap_zero, khamsiCounterexampleMap_half_pow]
  have hp0 : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := pow_pos (by norm_num) (m + 1)
  have hp1 : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have habs : |1 - (1 / 2 : ℝ) ^ (m + 1)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  rw [jumpModular_apply, ite_eq_left habs, abs_of_nonneg (by linarith)]
  exact ENNReal.ofReal_le_one.2 (by linarith)

/-- `khamsiCounterexampleMap` is a `jumpModular`-quasi-contraction on `khamsiCounterexampleSet` with
constant `K = 1 / 2`. -/
theorem isQuasiContractionOn_khamsiCounterexampleMap :
    jumpModular.IsQuasiContractionOn (1 / 2) khamsiCounterexampleSet khamsiCounterexampleMap := by
  rw [jumpModular.isQuasiContractionOn_iff]
  have h1 : (1 : ℝ≥0∞) =
      ENNReal.ofReal (1 / 2) * jumpModular (0 - khamsiCounterexampleMap 0) := by
    rw [jumpModular_zero_sub_khamsiMap_zero, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rintro x (rfl | ⟨n, rfl⟩) y (rfl | ⟨m, rfl⟩)
  · simp
  · refine (jumpModular_khamsiMap_zero_sub_half_pow m).trans ?_
    rw [h1]
    exact mul_le_mul_right ((le_max_left _ _).trans (le_max_right _ _)) _
  · rw [jumpModular.map_sub_rev]
    refine (jumpModular_khamsiMap_zero_sub_half_pow n).trans ?_
    rw [h1]
    exact mul_le_mul_right (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) _
  · rw [khamsiCounterexampleMap_half_pow, khamsiCounterexampleMap_half_pow]
    have hxy := abs_half_pow_sub_lt_one n m
    have hTxy := abs_half_pow_sub_lt_one (n + 1) (m + 1)
    have hfac : |(1 / 2 : ℝ) ^ (n + 1) - (1 / 2 : ℝ) ^ (m + 1)| =
        (1 / 2 : ℝ) * |(1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ m| := by
      rw [show (1 / 2 : ℝ) ^ (n + 1) - (1 / 2 : ℝ) ^ (m + 1) =
          (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ m) by rw [pow_succ, pow_succ]; ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [jumpModular_apply, ite_eq_left hTxy, jumpModular_apply, ite_eq_left hxy, hfac,
      ENNReal.ofReal_mul (by norm_num)]
    exact mul_le_mul_right (le_max_left _ _) _

/-- The `jumpModular` orbit diameter of `1` under `khamsiCounterexampleMap` equals `1`. -/
theorem orbitDiam_khamsiCounterexampleMap_one :
    jumpModular.orbitDiam khamsiCounterexampleMap 1 = 1 := by
  refine le_antisymm ?_ ?_
  · refine orbitDiam_le_iff.2 fun m n ↦ ?_
    rw [iterate_khamsiCounterexampleMap_one, iterate_khamsiCounterexampleMap_one]
    have hlt := abs_half_pow_sub_lt_one n m
    rw [jumpModular_apply, ite_eq_left hlt]
    exact ENNReal.ofReal_le_one.2 hlt.le
  · have hpow0 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) Filter.atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have hsub : Filter.Tendsto (fun n : ℕ ↦ 1 - (1 / 2 : ℝ) ^ (n + 1)) Filter.atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow0
    have hlim : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ (n + 1)))
        Filter.atTop (𝓝 1) := by
      simpa only [Function.comp_def, ENNReal.ofReal_one] using
        (ENNReal.continuous_ofReal.tendsto 1).comp hsub
    refine le_of_tendsto' hlim fun n ↦ ?_
    have hle := jumpModular.le_orbitDiam khamsiCounterexampleMap 1 (n + 1) 0
    rw [iterate_khamsiCounterexampleMap_one, iterate_khamsiCounterexampleMap_one, pow_zero] at hle
    have hlt := abs_half_pow_sub_lt_one 0 (n + 1)
    rw [pow_zero] at hlt
    have hnonneg : 0 ≤ 1 - (1 / 2 : ℝ) ^ (n + 1) :=
      sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
    rwa [jumpModular_apply, ite_eq_left hlt, abs_of_nonneg hnonneg] at hle

/-- The `jumpModular` orbit diameter of `1` under `khamsiCounterexampleMap` is finite (`< ⊤`). -/
theorem orbitDiam_khamsiCounterexampleMap_one_lt_top :
    jumpModular.orbitDiam khamsiCounterexampleMap 1 < ⊤ := by
  rw [orbitDiam_khamsiCounterexampleMap_one]
  exact ENNReal.one_lt_top

/-- The Picard iterates `khamsiCounterexampleMap^[n] 1` `jumpModular`-converge to `0`. -/
theorem tendsto_iterate_khamsiCounterexampleMap_one :
    jumpModular.Tendsto (fun n ↦ khamsiCounterexampleMap^[n] 1) Filter.atTop 0 := by
  rw [tendsto_jumpModular_iff]
  simpa only [iterate_khamsiCounterexampleMap_one] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)

/-- Explicit Fatou-sharpness theorem on `(jumpModular, khamsiCounterexampleSet,
khamsiCounterexampleMap)`: every non-Fatou hypothesis of Khamsi's modular quasi-contraction
fixed-point theorem holds with `K = 1 / 2`, initial point `1`, and Picard limit `0`, yet
`khamsiCounterexampleMap 0 ≠ 0` and `khamsiCounterexampleMap` has no fixed point in
`khamsiCounterexampleSet`. -/
theorem khamsiCounterexample_sharpness :
    ¬ jumpModular.HasFatouProperty ∧
    khamsiCounterexampleSet.Nonempty ∧
    khamsiCounterexampleSet ⊆ (jumpModular.space : Set ℝ) ∧
    jumpModular.IsComplete khamsiCounterexampleSet ∧
    Set.MapsTo khamsiCounterexampleMap khamsiCounterexampleSet khamsiCounterexampleSet ∧
    ((0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1) ∧
    jumpModular.IsQuasiContractionOn (1 / 2) khamsiCounterexampleSet khamsiCounterexampleMap ∧
    (1 : ℝ) ∈ khamsiCounterexampleSet ∧
    jumpModular.orbitDiam khamsiCounterexampleMap 1 < ⊤ ∧
    (0 : ℝ) ∈ khamsiCounterexampleSet ∧
    jumpModular.Tendsto (fun n ↦ khamsiCounterexampleMap^[n] 1) Filter.atTop 0 ∧
    jumpModular (0 - khamsiCounterexampleMap 0) < ⊤ ∧
    jumpModular (1 - khamsiCounterexampleMap 0) < ⊤ ∧
    khamsiCounterexampleMap 0 ≠ 0 ∧
    (∀ y ∈ khamsiCounterexampleSet, khamsiCounterexampleMap y ≠ y) :=
  ⟨not_hasFatouProperty_jumpModular, khamsiCounterexampleSet_nonempty,
    khamsiCounterexampleSet_subset_space, isComplete_khamsiCounterexampleSet,
    mapsTo_khamsiCounterexampleMap, ⟨by norm_num, by norm_num⟩,
    isQuasiContractionOn_khamsiCounterexampleMap, one_mem_khamsiCounterexampleSet,
    orbitDiam_khamsiCounterexampleMap_one_lt_top, zero_mem_khamsiCounterexampleSet,
    tendsto_iterate_khamsiCounterexampleMap_one, (jumpModular_ne_top _).lt_top,
    (jumpModular_ne_top _).lt_top, by simp, fun _ hy ↦ khamsiCounterexampleMap_ne_self hy⟩

/-- **Sharpness of the Fatou hypothesis in Khamsi's modular quasi-contraction fixed-point theorem**:
on `jumpModular`, there exist a nonempty `jumpModular`-complete subset `C ⊆ jumpModular.space`, a
self-map `T` of `C` that is a `K`-quasi-contraction (`0 ≤ K < 1`), and an initial point `x ∈ C`
with finite orbit diameter whose Picard orbit `jumpModular`-converges to `ω ∈ C` with
`jumpModular (ω - T ω) < ⊤` and `jumpModular (x - T ω) < ⊤`, while `T ω ≠ ω` and `T` has no fixed
point in `C`. -/
theorem exists_quasiContraction_not_fixedPt_without_fatou :
    ∃ (C : Set ℝ) (T : ℝ → ℝ) (K : ℝ) (x ω : ℝ),
      ¬ jumpModular.HasFatouProperty ∧
      C.Nonempty ∧
      C ⊆ (jumpModular.space : Set ℝ) ∧
      jumpModular.IsComplete C ∧
      Set.MapsTo T C C ∧
      0 ≤ K ∧ K < 1 ∧
      jumpModular.IsQuasiContractionOn K C T ∧
      x ∈ C ∧
      jumpModular.orbitDiam T x < ⊤ ∧
      ω ∈ C ∧
      jumpModular.Tendsto (fun n ↦ T^[n] x) Filter.atTop ω ∧
      jumpModular (ω - T ω) < ⊤ ∧
      jumpModular (x - T ω) < ⊤ ∧
      T ω ≠ ω ∧
      ∀ y ∈ C, T y ≠ y :=
  ⟨khamsiCounterexampleSet, khamsiCounterexampleMap, 1 / 2, 1, 0,
    not_hasFatouProperty_jumpModular, khamsiCounterexampleSet_nonempty,
    khamsiCounterexampleSet_subset_space, isComplete_khamsiCounterexampleSet,
    mapsTo_khamsiCounterexampleMap, by norm_num, by norm_num,
    isQuasiContractionOn_khamsiCounterexampleMap, one_mem_khamsiCounterexampleSet,
    orbitDiam_khamsiCounterexampleMap_one_lt_top, zero_mem_khamsiCounterexampleSet,
    tendsto_iterate_khamsiCounterexampleMap_one, (jumpModular_ne_top _).lt_top,
    (jumpModular_ne_top _).lt_top, by simp, fun _ hy ↦ khamsiCounterexampleMap_ne_self hy⟩

end KhamsiCounterexample

end FunctionModular
