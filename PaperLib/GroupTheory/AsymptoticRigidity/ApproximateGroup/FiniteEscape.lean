module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.LieModel

/-!
# Discrete Right-Convolution, Ultralimit Descent, and Uniform Escape-Time Lemma

This module constructs discrete normalized right-convolution (`Group.finRightConv`), proves
ultralimit descent of right-equicontinuous internal functions to `M.L`, establishes uniform
escape-norm smallness and comparability on a symmetric internal sandwich `S : LieSandwich M`, and
proves the **Uniform Variable-Size Escape-Time Lemma** (`Group.LieSandwich.exists_escape_sum_bound`)
using strictly positive perturbed weights `escapeNorm (S.B n) a + ε_n`.
-/
@[expose] public section

open Filter Set TopologicalSpace
open scoped Pointwise Topology BigOperators

namespace Group

/-! ### Discrete Normalized Right-Convolution -/

section DiscreteConv

variable {G : Type*} [Group G]

/-- Discrete normalized right-convolution `(1 / N) * ∑ y ∈ E, f y * h (y⁻¹ * x)`. -/
noncomputable def finRightConv (E : Finset G) (N : ℝ) (f h : G → ℝ) (x : G) : ℝ :=
  (1 / N) * ∑ y ∈ E, f y * h (y⁻¹ * x)

theorem finRightConv_congr_support {E₁ E₂ : Finset G} (hsub : E₁ ⊆ E₂) (N : ℝ) {f : G → ℝ}
    (hf0 : ∀ y, y ∉ (E₁ : Set G) → f y = 0) (h : G → ℝ) (x : G) :
    finRightConv E₁ N f h x = finRightConv E₂ N f h x := by
  unfold finRightConv
  congr 1
  exact Finset.sum_subset hsub fun y _ hy1 ↦ by
    rw [hf0 y (by simpa using hy1), zero_mul]

theorem finRightConv_left_translate_image [DecidableEq G] (E : Finset G) (N : ℝ)
    (f h : G → ℝ) (g x : G) :
    finRightConv E N f h (g⁻¹ * x) =
      finRightConv (E.image (g * ·)) N (fun y ↦ f (g⁻¹ * y)) h x := by
  unfold finRightConv
  congr 1
  rw [Finset.sum_image (fun _ _ _ _ hab ↦ mul_left_cancel hab)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  dsimp only
  rw [inv_mul_cancel_left, mul_inv_rev, mul_assoc]

theorem finRightConv_left_translate {E_supp E_big : Finset G} (N : ℝ) {f : G → ℝ}
    (hf0 : ∀ y, y ∉ (E_supp : Set G) → f y = 0) (h : G → ℝ) {g : G}
    (hsub : E_supp ⊆ E_big) (hgsub : ∀ y ∈ E_supp, g * y ∈ E_big) (x : G) :
    finRightConv E_big N f h (g⁻¹ * x) =
      finRightConv E_big N (fun y ↦ f (g⁻¹ * y)) h x := by
  classical
  rw [← finRightConv_congr_support hsub N hf0 h (g⁻¹ * x),
    finRightConv_left_translate_image E_supp N f h g x]
  refine finRightConv_congr_support ?_ N ?_ h x
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    exact hgsub y hy
  · intro y hy
    refine hf0 (g⁻¹ * y) fun hmem ↦ hy ?_
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨g⁻¹ * y, hmem, mul_inv_cancel_left g y⟩)

theorem finRightConv_sub_left (E : Finset G) (N : ℝ) (f₁ f₂ h : G → ℝ) (x : G) :
    finRightConv E N f₁ h x - finRightConv E N f₂ h x =
      finRightConv E N (fun y ↦ f₁ y - f₂ y) h x := by
  unfold finRightConv
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ by ring

theorem finRightConv_smul_left (E : Finset G) (N c : ℝ) (f h : G → ℝ) (x : G) :
    c * finRightConv E N f h x = finRightConv E N (fun y ↦ c * f y) h x := by
  unfold finRightConv
  rw [← mul_assoc, mul_comm c (1 / N), mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ by ring

theorem finRightConv_eq_zero_of_not_mem (E : Finset G) (N : ℝ) {K L : Set G} {f h : G → ℝ}
    (hf0 : ∀ y, y ∉ K → f y = 0) (hh0 : ∀ z, z ∉ L → h z = 0) {x : G} (hx : x ∉ K * L) :
    finRightConv E N f h x = 0 := by
  unfold finRightConv
  have hsum : (∑ y ∈ E, f y * h (y⁻¹ * x)) = 0 := Finset.sum_eq_zero fun y _ ↦ by
    by_cases hy : y ∈ K
    · have hnotL : y⁻¹ * x ∉ L := fun hm ↦ hx ⟨y, hy, y⁻¹ * x, hm, mul_inv_cancel_left y x⟩
      rw [hh0 _ hnotL, mul_zero]
    · rw [hf0 y hy, zero_mul]
  rw [hsum, mul_zero]

theorem abs_finRightConv_le (E : Finset G) {N : ℝ} (hN : 0 < N) {f h : G → ℝ} {M H : ℝ}
    (hM : 0 ≤ M) (hfM : ∀ y ∈ E, |f y| ≤ M) (hhH : ∀ z, |h z| ≤ H) (x : G) :
    |finRightConv E N f h x| ≤ M * H * ((E.card : ℝ) / N) := by
  unfold finRightConv
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hN)]
  have hsum : |∑ y ∈ E, f y * h (y⁻¹ * x)| ≤ (E.card : ℝ) * (M * H) := by
    calc |∑ y ∈ E, f y * h (y⁻¹ * x)|
        ≤ ∑ y ∈ E, |f y * h (y⁻¹ * x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y ∈ E, (M * H) := Finset.sum_le_sum fun y hy ↦ by
          rw [abs_mul]
          exact mul_le_mul (hfM y hy) (hhH _) (abs_nonneg _) hM
      _ = (E.card : ℝ) * (M * H) := by simp
  calc (1 / N) * |∑ y ∈ E, f y * h (y⁻¹ * x)|
      ≤ (1 / N) * ((E.card : ℝ) * (M * H)) :=
        mul_le_mul_of_nonneg_left hsum (le_of_lt (one_div_pos.mpr hN))
    _ = M * H * ((E.card : ℝ) / N) := by ring

theorem abs_finRightConv_right_sub_le (E : Finset G) {N : ℝ} (hN : 0 < N) {f h : G → ℝ}
    {M ε : ℝ} (hM : 0 ≤ M) (hfM : ∀ y ∈ E, |f y| ≤ M) {w : G}
    (hhw : ∀ z, |h (z * w) - h z| ≤ ε) (x : G) :
    |finRightConv E N f h (x * w) - finRightConv E N f h x| ≤ M * ε * ((E.card : ℝ) / N) := by
  have heq : finRightConv E N f h (x * w) - finRightConv E N f h x =
      (1 / N) * ∑ y ∈ E, f y * (h (y⁻¹ * (x * w)) - h (y⁻¹ * x)) := by
    unfold finRightConv
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  rw [heq, abs_mul, abs_of_pos (one_div_pos.mpr hN)]
  have hsum : |∑ y ∈ E, f y * (h (y⁻¹ * (x * w)) - h (y⁻¹ * x))| ≤ (E.card : ℝ) * (M * ε) := by
    calc |∑ y ∈ E, f y * (h (y⁻¹ * (x * w)) - h (y⁻¹ * x))|
        ≤ ∑ y ∈ E, |f y * (h (y⁻¹ * (x * w)) - h (y⁻¹ * x))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y ∈ E, (M * ε) := Finset.sum_le_sum fun y hy ↦ by
          rw [abs_mul, ← mul_assoc]
          exact mul_le_mul (hfM y hy) (hhw (y⁻¹ * x)) (abs_nonneg _) hM
      _ = (E.card : ℝ) * (M * ε) := by simp
  calc (1 / N) * |∑ y ∈ E, f y * (h (y⁻¹ * (x * w)) - h (y⁻¹ * x))|
      ≤ (1 / N) * ((E.card : ℝ) * (M * ε)) :=
        mul_le_mul_of_nonneg_left hsum (le_of_lt (one_div_pos.mpr hN))
    _ = M * ε * ((E.card : ℝ) / N) := by ring

theorem finRightConv_mono_left (E : Finset G) {N : ℝ} (hN : 0 < N) {f₁ f₂ h : G → ℝ}
    (hf : ∀ y ∈ E, f₁ y ≤ f₂ y) (hh : ∀ z, 0 ≤ h z) (x : G) :
    finRightConv E N f₁ h x ≤ finRightConv E N f₂ h x := by
  unfold finRightConv
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_right (hf y hy) (hh _))
    (le_of_lt (one_div_pos.mpr hN))

theorem finRightConv_mono (E : Finset G) {N : ℝ} (hN : 0 < N) {f₁ f₂ h₁ h₂ : G → ℝ}
    (hf : ∀ y ∈ E, f₁ y ≤ f₂ y) (hh : ∀ z, h₁ z ≤ h₂ z)
    (hh₁nn : ∀ z, 0 ≤ h₁ z) (hf₂nn : ∀ y ∈ E, 0 ≤ f₂ y) (x : G) :
    finRightConv E N f₁ h₁ x ≤ finRightConv E N f₂ h₂ x := by
  unfold finRightConv
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun y hy ↦ mul_le_mul (hf y hy) (hh _) (hh₁nn _) (hf₂nn y hy))
    (le_of_lt (one_div_pos.mpr hN))

theorem finRightConv_pos_at_one {E_sub E : Finset G} (hsub : E_sub ⊆ E) {N : ℝ} (hN : 0 < N)
    {f h : G → ℝ} (hfnn : ∀ y, 0 ≤ f y) (hhnn : ∀ z, 0 ≤ h z) {cf ch : ℝ} (hch : 0 ≤ ch)
    (hfg : ∀ y ∈ E_sub, cf ≤ f y) (hhg : ∀ y ∈ E_sub, ch ≤ h y⁻¹) :
    cf * ch * ((E_sub.card : ℝ) / N) ≤ finRightConv E N f h 1 := by
  unfold finRightConv
  have hsum : (E_sub.card : ℝ) * (cf * ch) ≤ ∑ y ∈ E, f y * h (y⁻¹ * 1) := by
    calc (E_sub.card : ℝ) * (cf * ch)
        = ∑ _y ∈ E_sub, (cf * ch) := by simp
      _ ≤ ∑ y ∈ E_sub, f y * h (y⁻¹ * 1) := Finset.sum_le_sum fun y hy ↦ by
          rw [mul_one]
          exact mul_le_mul (hfg y hy) (hhg y hy) hch (hfnn y)
      _ ≤ ∑ y ∈ E, f y * h (y⁻¹ * 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦ mul_nonneg (hfnn y) (hhnn _)
  calc cf * ch * ((E_sub.card : ℝ) / N)
      = (1 / N) * ((E_sub.card : ℝ) * (cf * ch)) := by ring
    _ ≤ (1 / N) * ∑ y ∈ E, f y * h (y⁻¹ * 1) :=
        mul_le_mul_of_nonneg_left hsum (le_of_lt (one_div_pos.mpr hN))

end DiscreteConv

/-! ### Ultrafilter Diagonalization, Descent, and Escape-Norm Smallness -/

section UltralimitDescent

/-- Diagonalization along the nonprincipal ultrafilter `Group.ultraFilter`. -/
theorem exists_ultraFilter_diag {P : ℕ → ℕ → Prop}
    (hP : ∀ k : ℕ, ∀ᶠ n in (ultraFilter : Filter ℕ), P k n) :
    ∃ d : ℕ → ℕ, (∀ k : ℕ, ∀ᶠ n in (ultraFilter : Filter ℕ), k ≤ d n) ∧
      (∀ᶠ n in (ultraFilter : Filter ℕ), P (d n) n) := by
  classical
  let d : ℕ → ℕ := fun n ↦
    let S := (Finset.range (n + 1)).filter fun k ↦ P k n
    if hne : S.Nonempty then S.max' hne else 0
  have hstep : ∀ k : ℕ, ∀ᶠ n in (ultraFilter : Filter ℕ), k ≤ d n ∧ P (d n) n := fun k ↦ by
    have hge : ∀ᶠ n in (ultraFilter : Filter ℕ), k ≤ n :=
      (Filter.hyperfilter_le_cofinite : (ultraFilter : Filter ℕ) ≤ Filter.cofinite)
        ((Set.finite_lt_nat k).subset fun n hn ↦ Nat.lt_of_not_ge hn)
    refine (hge.and (hP k)).mono fun n ⟨hkn, hPkn⟩ ↦ ?_
    let S := (Finset.range (n + 1)).filter fun j ↦ P j n
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkn), hPkn⟩
    have hne : S.Nonempty := ⟨k, hkS⟩
    have hdeq : d n = S.max' hne := by simp only [d, S, dite_eq_left hne]
    rw [hdeq]
    exact ⟨Finset.le_max' S k hkS, (Finset.mem_filter.mp (Finset.max'_mem S hne)).2⟩
  exact ⟨d, fun k ↦ (hstep k).mono fun _ h ↦ h.1, (hstep 0).mono fun _ h ↦ h.2⟩

variable {seq : ApproxSeq} (M : LieQuotient seq)

/-- **Ultralimit Descent**: uniformly bounded, uniformly right-equicontinuous internal functions
supported in `K_int` (`K_int* ⊆ M.projL ⁻¹' K_L`) descend to a continuous function `F_lim : M.L → ℝ`
vanishing outside `K_L` with pointwise `ultraFilter`-convergence on `M.liftSubgroup`. -/
theorem LieQuotient.exists_limit_of_right_equicont {K_L : Set M.L} {K_int : ∀ n, Set (seq.G n)}
    (hK_out : ∀ g : UltraGroup seq.G, g ∈ ultraSet K_int →
      ∃ (hg_bd : g ∈ seq.boundedSubgroup) (hg_G₀ : seq.proj ⟨g, hg_bd⟩ ∈ M.G₀),
        M.projL ⟨⟨g, hg_bd⟩, hg_G₀⟩ ∈ K_L)
    {M_bd : ℝ} {f : ∀ n, seq.G n → ℝ}
    (hf_bdd : ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : seq.G n, |f n x| ≤ M_bd)
    (hf_supp : ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : seq.G n, x ∉ K_int n → f n x = 0)
    (hf_equi : ∀ ε : ℝ, 0 < ε → ∃ (W : Set M.L) (Z : ∀ n, Set (seq.G n)),
      W ∈ 𝓝 (1 : M.L) ∧
      (∀ g : M.liftSubgroup, M.projL g ∈ W → g.val.val ∈ ultraSet Z) ∧
      (∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : seq.G n, ∀ z ∈ Z n,
        |f n (x * z) - f n x| ≤ ε)) :
    ∃ F_lim : M.L → ℝ,
      Continuous F_lim ∧ (∀ y : M.L, |F_lim y| ≤ M_bd) ∧
      (∀ y : M.L, y ∉ K_L → F_lim y = 0) ∧
      (∀ (g : M.liftSubgroup) (xg : ∀ n, seq.G n), UltraGroup.mk xg = g.val.val →
        Tendsto (fun n ↦ f n (xg n)) (ultraFilter : Filter ℕ) (𝓝 (F_lim (M.projL g)))) := by
  classical
  let g₀ : M.L → M.liftSubgroup := fun y ↦ Classical.choose (M.projL_surjective y)
  have hg₀ : ∀ y : M.L, M.projL (g₀ y) = y := fun y ↦ Classical.choose_spec (M.projL_surjective y)
  let x₀ : M.L → ∀ n, seq.G n := fun y ↦ Classical.choose (UltraGroup.mk_surjective (g₀ y).val.val)
  have hx₀ : ∀ y : M.L, UltraGroup.mk (x₀ y) = (g₀ y).val.val :=
    fun y ↦ Classical.choose_spec (UltraGroup.mk_surjective (g₀ y).val.val)
  have hpt : ∀ y : M.L, ∃ v ∈ Set.Icc (-M_bd) M_bd,
      Tendsto (fun n ↦ f n (x₀ y n)) (ultraFilter : Filter ℕ) (𝓝 v) := fun y ↦
    exists_tendsto_ultraFilter_of_isCompact isCompact_Icc
      (hf_bdd.mono fun n hn ↦ abs_le.mp (hn (x₀ y n)))
  choose F_lim hF_mem hF_lim using hpt
  have hF_conv : ∀ (g : M.liftSubgroup) (xg : ∀ n, seq.G n), UltraGroup.mk xg = g.val.val →
      Tendsto (fun n ↦ f n (xg n)) (ultraFilter : Filter ℕ) (𝓝 (F_lim (M.projL g))) := by
    intro g xg hxg
    rw [Metric.tendsto_nhds]
    intro ε hε
    set y : M.L := M.projL g
    obtain ⟨W, Z, hW, hZin, hZbd⟩ := hf_equi (ε / 2) (by linarith)
    let zn : ∀ n, seq.G n := fun n ↦ (x₀ y n)⁻¹ * xg n
    have hzn_eq : UltraGroup.mk zn = ((g₀ y)⁻¹ * g).val.val := by
      change (UltraGroup.mk (x₀ y))⁻¹ * UltraGroup.mk xg = (g₀ y).val.val⁻¹ * g.val.val
      rw [hx₀ y, hxg]
    have hzn_Z : ∀ᶠ n in (ultraFilter : Filter ℕ), zn n ∈ Z n := by
      have hmem : ((g₀ y)⁻¹ * g).val.val ∈ ultraSet Z := hZin ((g₀ y)⁻¹ * g) (by
        rw [map_mul, map_inv, hg₀ y, inv_mul_cancel]; exact mem_of_mem_nhds hW)
      rwa [← hzn_eq, mem_ultraSet_mk] at hmem
    have hbase := (Metric.tendsto_nhds.mp (hF_lim y)) (ε / 2) (by linarith)
    refine (hbase.and (hZbd.and hzn_Z)).mono fun n ⟨hb, hbd, hzn⟩ ↦ ?_
    rw [Real.dist_eq] at hb ⊢
    have hdiff := hbd (x₀ y n) (zn n) hzn
    have hmul : x₀ y n * zn n = xg n := mul_inv_cancel_left (x₀ y n) (xg n)
    rw [hmul] at hdiff
    linarith [abs_sub_le (f n (xg n)) (f n (x₀ y n)) (F_lim y)]
  have hF_supp : ∀ y : M.L, y ∉ K_L → F_lim y = 0 := fun y hy ↦ by
    have hnot : UltraGroup.mk (x₀ y) ∉ ultraSet K_int := fun hmem ↦ by
      obtain ⟨hbd, hG₀, hmKL⟩ := hK_out (UltraGroup.mk (x₀ y)) hmem
      have heq : (⟨⟨UltraGroup.mk (x₀ y), hbd⟩, hG₀⟩ : M.liftSubgroup) = g₀ y :=
        Subtype.ext (Subtype.ext (hx₀ y))
      rw [heq, hg₀ y] at hmKL
      exact hy hmKL
    have hnot_ev : ∀ᶠ n in (ultraFilter : Filter ℕ), x₀ y n ∉ K_int n :=
      Ultrafilter.eventually_not.mpr hnot
    have h0 : Tendsto (fun n ↦ f n (x₀ y n)) (ultraFilter : Filter ℕ) (𝓝 0) :=
      tendsto_const_nhds.congr' ((hf_supp.and hnot_ev).mono fun n ⟨hs, hn⟩ ↦ (hs _ hn).symm)
    exact tendsto_nhds_unique (hF_lim y) h0
  have hF_cont : Continuous F_lim := by
    rw [continuous_iff_continuousAt]
    intro y₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨W, Z, hW, hZin, hZbd⟩ := hf_equi (ε / 2) (by linarith)
    have hpre : (fun y : M.L ↦ y₀⁻¹ * y) ⁻¹' W ∈ 𝓝 y₀ :=
      (continuous_const_mul y₀⁻¹).continuousAt.preimage_mem_nhds (by simpa using hW)
    refine Filter.mem_of_superset hpre fun y hy ↦ ?_
    change dist (F_lim y) (F_lim y₀) < ε
    rw [Real.dist_eq]
    set w : M.L := y₀⁻¹ * y
    have hzw_Z : ∀ᶠ n in (ultraFilter : Filter ℕ), x₀ w n ∈ Z n := by
      have hmem : (g₀ w).val.val ∈ ultraSet Z := hZin (g₀ w) (by rw [hg₀ w]; exact hy)
      rwa [← hx₀ w, mem_ultraSet_mk] at hmem
    have hlim_prod : Tendsto (fun n ↦ f n (x₀ y₀ n * x₀ w n)) (ultraFilter : Filter ℕ)
        (𝓝 (F_lim y)) := by
      have h := hF_conv (g₀ y₀ * g₀ w) (fun n ↦ x₀ y₀ n * x₀ w n)
        (by change UltraGroup.mk (x₀ y₀) * UltraGroup.mk (x₀ w) = (g₀ y₀).val.val * (g₀ w).val.val
            rw [hx₀ y₀, hx₀ w])
      rwa [map_mul, hg₀ y₀, hg₀ w, mul_inv_cancel_left] at h
    have hle : |F_lim y - F_lim y₀| ≤ ε / 2 :=
      le_of_tendsto ((hlim_prod.sub (hF_lim y₀)).abs)
        ((hZbd.and hzw_Z).mono fun n ⟨hbd, hz⟩ ↦ hbd (x₀ y₀ n) (x₀ w n) hz)
    linarith
  exact ⟨F_lim, hF_cont, fun y ↦ abs_le.mpr (hF_mem y), hF_supp, hF_conv⟩

/-- Uniform convergence to `0` on all of `seq.G n` when the descended limit vanishes everywhere. -/
theorem LieQuotient.eventually_forall_abs_le_of_limit_eq_zero {K_int : ∀ n, Set (seq.G n)}
    (hK_lift : ∀ g : UltraGroup seq.G, g ∈ ultraSet K_int →
      ∃ (hg_bd : g ∈ seq.boundedSubgroup), seq.proj ⟨g, hg_bd⟩ ∈ M.G₀)
    {f : ∀ n, seq.G n → ℝ}
    (hf_supp : ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : seq.G n, x ∉ K_int n → f n x = 0)
    (hf_zero : ∀ (g : M.liftSubgroup) (xg : ∀ n, seq.G n), UltraGroup.mk xg = g.val.val →
      Tendsto (fun n ↦ f n (xg n)) (ultraFilter : Filter ℕ) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : seq.G n, |f n x| ≤ ε := by
  classical
  by_contra hnot
  have hneg : ∀ᶠ n in (ultraFilter : Filter ℕ), ∃ x : seq.G n, ε < |f n x| :=
    (Ultrafilter.eventually_not.mpr hnot).mono fun n hn ↦ by push Not at hn; exact hn
  let xn : ∀ n, seq.G n := fun n ↦ if h : ∃ x : seq.G n, ε < |f n x| then h.choose else 1
  have hgt : ∀ᶠ n in (ultraFilter : Filter ℕ), ε < |f n (xn n)| :=
    hneg.mono fun n h ↦ by simp only [xn, dite_eq_left h]; exact h.choose_spec
  have hxK : UltraGroup.mk xn ∈ ultraSet K_int :=
    (hgt.and hf_supp).mono fun n ⟨hg, hs⟩ ↦ by
      by_contra hnotK
      rw [hs _ hnotK, abs_zero] at hg
      linarith
  obtain ⟨hbd, hG₀⟩ := hK_lift (UltraGroup.mk xn) hxK
  have hlim := (Metric.tendsto_nhds.mp (hf_zero ⟨⟨UltraGroup.mk xn, hbd⟩, hG₀⟩ xn rfl)) ε hε
  obtain ⟨n, hgn, hlt⟩ := (hgt.and hlim).exists
  rw [Real.dist_eq, sub_zero] at hlt
  linarith

/-- Uniform closeness of `u n ((b n ^ j)⁻¹ * xg n)` to `u_lim (M.projL g)` over `j ≤ M_step n`
whenever all intermediate powers `b n ^ (j n)` project to `1` in `M.L`. -/
theorem LieQuotient.eventually_forall_le_abs_sub_le {u : ∀ n, seq.G n → ℝ} {u_lim : M.L → ℝ}
    (hu_conv : ∀ (g : M.liftSubgroup) (xg : ∀ n, seq.G n), UltraGroup.mk xg = g.val.val →
      Tendsto (fun n ↦ u n (xg n)) (ultraFilter : Filter ℕ) (𝓝 (u_lim (M.projL g))))
    {b : ∀ n, seq.G n} {M_step : ℕ → ℕ}
    (hpow_one : ∀ j : ℕ → ℕ, (∀ᶠ n in (ultraFilter : Filter ℕ), j n ≤ M_step n) →
      ∃ h : M.liftSubgroup, UltraGroup.mk (fun n ↦ b n ^ j n) = h.val.val ∧ M.projL h = 1)
    (g : M.liftSubgroup) (xg : ∀ n, seq.G n) (hxg : UltraGroup.mk xg = g.val.val)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ j : ℕ, j ≤ M_step n →
      |u n ((b n ^ j)⁻¹ * xg n) - u_lim (M.projL g)| ≤ ε := by
  classical
  by_contra hnot
  have hneg : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∃ j : ℕ, j ≤ M_step n ∧ ε < |u n ((b n ^ j)⁻¹ * xg n) - u_lim (M.projL g)| :=
    (Ultrafilter.eventually_not.mpr hnot).mono fun n hn ↦ by push Not at hn; exact hn
  let jn : ℕ → ℕ := fun n ↦
    if h : ∃ j : ℕ, j ≤ M_step n ∧ ε < |u n ((b n ^ j)⁻¹ * xg n) - u_lim (M.projL g)|
    then h.choose else 0
  have hjn_le : ∀ᶠ n in (ultraFilter : Filter ℕ), jn n ≤ M_step n :=
    hneg.mono fun n h ↦ by simp only [jn, dite_eq_left h]; exact h.choose_spec.1
  have hjn_gt : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ε < |u n ((b n ^ jn n)⁻¹ * xg n) - u_lim (M.projL g)| :=
    hneg.mono fun n h ↦ by simp only [jn, dite_eq_left h]; exact h.choose_spec.2
  obtain ⟨hc, hceq, hc1⟩ := hpow_one jn hjn_le
  have hconv := hu_conv (hc⁻¹ * g) (fun n ↦ (b n ^ jn n)⁻¹ * xg n) (by
    change (UltraGroup.mk (fun n ↦ b n ^ jn n))⁻¹ * UltraGroup.mk xg = hc.val.val⁻¹ * g.val.val
    rw [hceq, hxg])
  rw [map_mul, map_inv, hc1, inv_one, one_mul] at hconv
  have hlt := (Metric.tendsto_nhds.mp hconv) ε hε
  obtain ⟨n, hg, hl⟩ := (hjn_gt.and hlt).exists
  rw [Real.dist_eq] at hl
  linarith

/-! ### Sandwich Power Helpers and Escape-Norm Smallness -/

section SandwichHelpers

variable {M} (S : LieSandwich M)

/-- Finset realization of `S.B n ^ k` when finite (and `∅` otherwise). -/
noncomputable def LieSandwich.finPow (k n : ℕ) : Finset (seq.G n) := by
  classical
  exact if h : (S.B n ^ k).Finite then h.toFinset else ∅

theorem LieSandwich.finPow_coe {k n : ℕ} (hBfin : (S.B n).Finite) :
    ((S.finPow k n : Finset (seq.G n)) : Set (seq.G n)) = S.B n ^ k := by
  classical
  have hfin : (S.B n ^ k).Finite := by rw [← cayleyBall_def]; exact finite_cayleyBall hBfin k
  simp only [LieSandwich.finPow, dite_eq_left hfin, Set.Finite.coe_toFinset]

theorem LieSandwich.finPow_card {k n : ℕ} (hBfin : (S.B n).Finite) :
    ((S.finPow k n).card : ℝ) = ((S.B n ^ k).ncard : ℝ) := by
  rw [← Set.ncard_coe_finset, S.finPow_coe hBfin]

theorem LieSandwich.finPow_subset {j k n : ℕ} (hBfin : (S.B n).Finite)
    (h1B : (1 : seq.G n) ∈ S.B n) (hjk : j ≤ k) : S.finPow j n ⊆ S.finPow k n := by
  intro x hx
  rw [← Finset.mem_coe, S.finPow_coe hBfin] at hx ⊢
  exact Set.pow_subset_pow_right h1B hjk hx

theorem LieSandwich.finPow_mul_mem {k n : ℕ} (hBfin : (S.B n).Finite) {g y : seq.G n}
    (hg : g ∈ S.B n) (hy : y ∈ S.finPow k n) : g * y ∈ S.finPow (k + 1) n := by
  rw [← Finset.mem_coe, S.finPow_coe hBfin] at hy ⊢
  rw [pow_succ']
  exact ⟨g, hg, y, hy, rfl⟩

theorem LieSandwich.Uout_pow_subset_U₀ {k : ℕ} (hk : k ≤ 8) : S.Uout ^ k ⊆ M.D.U₀ :=
  (Set.pow_subset_pow_right (mem_of_mem_nhds S.Uout_mem_nhds) hk).trans S.Uout_pow_eight_subset

theorem LieSandwich.inv_Uout_pow (k : ℕ) : (S.Uout ^ k)⁻¹ = S.Uout ^ k := by
  rw [← inv_pow, S.inv_Uout]

theorem LieSandwich.mem_Uout_pow_of_mem_ultraSet_B_pow (k : ℕ) :
    ∀ g : UltraGroup seq.G, g ∈ ultraSet (fun n ↦ S.B n ^ k) →
      ∃ (hg_bd : g ∈ seq.boundedSubgroup) (hg_G₀ : seq.proj ⟨g, hg_bd⟩ ∈ M.G₀),
        M.projL ⟨⟨g, hg_bd⟩, hg_G₀⟩ ∈ S.Uout ^ k := by
  induction k with
  | zero =>
    intro g hg
    have h1 : g = 1 := by
      obtain ⟨xg, rfl⟩ := UltraGroup.mk_surjective g
      exact Quotient.sound (hg.mono fun n hn ↦ by simpa [pow_zero] using hn)
    subst h1
    refine ⟨seq.boundedSubgroup.one_mem,
      by change seq.proj 1 ∈ M.G₀; rw [map_one]; exact M.G₀.one_mem, ?_⟩
    change M.projL 1 ∈ (1 : Set M.L)
    rw [map_one]
    exact rfl
  | succ k ih =>
    intro g hg
    have hmul : g ∈ ultraSet (fun n ↦ S.B n ^ k) * ultraSet S.B := by
      rw [← ultraSet_mul]
      simpa [pow_succ] using hg
    rcases Set.mem_mul.mp hmul with ⟨a, ha, b, hb, rfl⟩
    obtain ⟨ha_bd, ha_G₀, ha_mem⟩ := ih a ha
    obtain ⟨hb_bd, hb_G₀, hb_mem⟩ := S.mem_Uout_of_mem_ultraSet_B b hb
    have hab_bd : a * b ∈ seq.boundedSubgroup := seq.boundedSubgroup.mul_mem ha_bd hb_bd
    have hab_G₀ : seq.proj ⟨a * b, hab_bd⟩ ∈ M.G₀ := by
      have heq : (⟨a * b, hab_bd⟩ : seq.boundedSubgroup) = ⟨a, ha_bd⟩ * ⟨b, hb_bd⟩ := rfl
      rw [heq, map_mul]
      exact M.G₀.mul_mem ha_G₀ hb_G₀
    refine ⟨hab_bd, hab_G₀, ?_⟩
    have heq : (⟨⟨a * b, hab_bd⟩, hab_G₀⟩ : M.liftSubgroup) =
        ⟨⟨a, ha_bd⟩, ha_G₀⟩ * ⟨⟨b, hb_bd⟩, hb_G₀⟩ := rfl
    rw [heq, map_mul, pow_succ]
    exact Set.mul_mem_mul ha_mem hb_mem

/-- If `escapeNorm (S.B n) (x n) → 0` along `ultraFilter`, then `x` lifts into `M.liftSubgroup`
and projects to `1` in `M.L`. -/
theorem LieSandwich.projL_eq_one_of_tendsto_escapeNorm {x : ∀ n, seq.G n}
    (hlim : Tendsto (fun n ↦ escapeNorm (S.B n) (x n)) (ultraFilter : Filter ℕ) (𝓝 0)) :
    ∃ g : M.liftSubgroup, UltraGroup.mk x = g.val.val ∧ M.projL g = 1 := by
  have hpow_B : ∀ k : ℕ, ∀ᶠ n in (ultraFilter : Filter ℕ), x n ^ k ∈ S.B n := fun k ↦ by
    have hlt := (Metric.tendsto_nhds.mp hlim) (1 / ((k + 1 : ℕ) : ℝ)) (by positivity)
    refine (S.B_props.and hlt).mono fun n ⟨⟨_, h1B, _⟩, hlt_n⟩ ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (escapeNorm_nonneg _ _)] at hlt_n
    exact pow_mem_of_escapeNorm_lt h1B (Nat.succ_pos k) hlt_n k (Nat.le_succ k)
  have hxB : UltraGroup.mk x ∈ ultraSet S.B :=
    (hpow_B 1).mono fun n hn ↦ by simpa using hn
  obtain ⟨hbd, hG₀, -⟩ := S.mem_Uout_of_mem_ultraSet_B (UltraGroup.mk x) hxB
  let g : M.liftSubgroup := ⟨⟨UltraGroup.mk x, hbd⟩, hG₀⟩
  refine ⟨g, rfl, ?_⟩
  have hpow_Uout : ∀ k : ℕ, (M.projL g) ^ k ∈ S.Uout := fun k ↦ by
    have hmem : (g ^ k).val.val ∈ ultraSet S.B := by
      have heq : UltraGroup.mk (fun n ↦ x n ^ k) = (g ^ k).val.val := by
        induction k with
        | zero => exact Quotient.sound (Filter.Eventually.of_forall fun _ ↦ pow_zero _)
        | succ m ih =>
          have h1 : (g ^ (m + 1)).val.val = (g ^ m).val.val * g.val.val := by simp [pow_succ]
          rw [h1, ← ih]
          exact Quotient.sound (Filter.Eventually.of_forall fun _ ↦ pow_succ _ m)
      exact heq ▸ hpow_B k
    obtain ⟨hbd', hG₀', hU⟩ := S.mem_Uout_of_mem_ultraSet_B (g ^ k).val.val hmem
    have heq : (⟨⟨(g ^ k).val.val, hbd'⟩, hG₀'⟩ : M.liftSubgroup) = g ^ k :=
      Subtype.ext (Subtype.ext rfl)
    rw [heq, map_pow] at hU
    exact hU
  have hsub : (Subgroup.zpowers (M.projL g) : Set M.L) ⊆ M.D.U₀ := by
    rintro _ ⟨m, rfl⟩
    refine S.Uout_pow_subset_U₀ (by decide : 1 ≤ 8) ?_
    rw [pow_one]
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · simpa using hpow_Uout k
    · dsimp only
      rw [zpow_neg, zpow_natCast, ← Set.mem_inv, S.inv_Uout]
      exact hpow_Uout k
  exact Subgroup.mem_bot.mp (M.D.nss1 (Subgroup.zpowers (M.projL g)) hsub ▸ Subgroup.mem_zpowers _)

/-- Uniform escape-norm smallness into any internal neighborhood covering a neighborhood of `1` in
`M.L`. -/
theorem LieSandwich.exists_escapeNorm_lt_imp_mem {W_L : Set M.L} {W_int : ∀ n, Set (seq.G n)}
    (hWL : W_L ∈ 𝓝 (1 : M.L))
    (hWin : ∀ g : M.liftSubgroup, M.projL g ∈ W_L → g.val.val ∈ ultraSet W_int) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ g : seq.G n, escapeNorm (S.B n) g < η → g ∈ W_int n := by
  classical
  by_contra hnot
  have hP : ∀ k : ℕ, ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∃ g : seq.G n, escapeNorm (S.B n) g < 1 / ((k + 1 : ℕ) : ℝ) ∧ g ∉ W_int n := fun k ↦ by
    have h := Ultrafilter.eventually_not.mpr fun hgood ↦
      hnot ⟨1 / ((k + 1 : ℕ) : ℝ), by positivity, hgood⟩
    exact h.mono fun n hn ↦ by push Not at hn; exact hn
  obtain ⟨d, hd_ge, hd_P⟩ := exists_ultraFilter_diag hP
  let xn : ∀ n, seq.G n := fun n ↦
    if h : ∃ g : seq.G n, escapeNorm (S.B n) g < 1 / ((d n + 1 : ℕ) : ℝ) ∧ g ∉ W_int n
    then h.choose else 1
  have hxn_lt : ∀ᶠ n in (ultraFilter : Filter ℕ),
      escapeNorm (S.B n) (xn n) < 1 / ((d n + 1 : ℕ) : ℝ) :=
    hd_P.mono fun n h ↦ by simp only [xn, dite_eq_left h]; exact h.choose_spec.1
  have hxn_not : ∀ᶠ n in (ultraFilter : Filter ℕ), xn n ∉ W_int n :=
    hd_P.mono fun n h ↦ by simp only [xn, dite_eq_left h]; exact h.choose_spec.2
  have hlim : Tendsto (fun n ↦ escapeNorm (S.B n) (xn n)) (ultraFilter : Filter ℕ) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    refine ((hd_ge k).and hxn_lt).mono fun n ⟨hdk, hlt⟩ ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (escapeNorm_nonneg _ _)]
    have hdk_pos : (0 : ℝ) < ((d n + 1 : ℕ) : ℝ) := by positivity
    have hinv : 1 / ((d n + 1 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ hdk_pos]
      have h1 : 1 < ε * (k : ℝ) := by have := (div_lt_iff₀ hε).mp hk; linarith
      have h2 : (k : ℝ) ≤ ((d n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ_of_le hdk
      nlinarith
    exact lt_trans hlt hinv
  obtain ⟨g, hgx, hg1⟩ := S.projL_eq_one_of_tendsto_escapeNorm hlim
  have hmem : UltraGroup.mk xn ∈ ultraSet W_int :=
    hgx.symm ▸ hWin g (hg1 ▸ mem_of_mem_nhds hWL)
  obtain ⟨n, hm, hnm⟩ := (hmem.and hxn_not).exists
  exact hnm hm

/-- Uniform escape-norm comparability against any internal neighborhood of `1`. -/
theorem LieSandwich.exists_escapeNorm_le_mul {W_L : Set M.L} {W_int : ∀ n, Set (seq.G n)}
    (hWL : W_L ∈ 𝓝 (1 : M.L))
    (hWin : ∀ g : M.liftSubgroup, M.projL g ∈ W_L → g.val.val ∈ ultraSet W_int) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ g : seq.G n, escapeNorm (W_int n) g ≤ C * escapeNorm (S.B n) g := by
  obtain ⟨η, hηpos, hη⟩ := S.exists_escapeNorm_lt_imp_mem hWL hWin
  obtain ⟨k, hk⟩ := exists_nat_gt ((1 : ℝ) / η)
  let m : ℕ := k + 1
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hminv : (1 : ℝ) / (m : ℝ) < η := by
    have hlt : (1 : ℝ) / η < (m : ℝ) := by
      have : (k : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_succ_self k
      linarith
    rwa [div_lt_iff₀ hmpos, mul_comm, ← div_lt_iff₀ hηpos]
  have h1W : ∀ᶠ n in (ultraFilter : Filter ℕ), (1 : seq.G n) ∈ W_int n :=
    hWin 1 (by rw [map_one]; exact mem_of_mem_nhds hWL)
  refine ⟨(m : ℝ), hm1, (S.B_props.and (h1W.and hη)).mono fun n ⟨⟨_, h1B, _⟩, h1Wn, hηn⟩ g ↦ ?_⟩
  rcases eq_or_lt_of_le (escapeNorm_nonneg (S.B n) g) with h0 | hpos
  · have hzero : escapeNorm (S.B n) g = 0 := h0.symm
    have hWmem : ∀ j : ℕ, g ^ j ∈ W_int n := fun j ↦
      hηn (g ^ j) (by
        calc escapeNorm (S.B n) (g ^ j) ≤ (j : ℝ) * escapeNorm (S.B n) g :=
              escapeNorm_pow_le h1B g j
          _ = 0 := by rw [hzero, mul_zero]
          _ < η := hηpos)
    rw [(escapeNorm_eq_zero_iff h1Wn g).mpr hWmem, hzero, mul_zero]
  · let r : ℝ := escapeNorm (S.B n) g
    let N : ℕ := Nat.ceil ((1 : ℝ) / ((m : ℝ) * r))
    have hNpos : 0 < N := Nat.ceil_pos.mpr (by positivity)
    have hNge : (1 : ℝ) / ((m : ℝ) * r) ≤ (N : ℝ) := Nat.le_ceil _
    have hmem : ∀ j : ℕ, j < N → g ^ j ∈ W_int n := fun j hj ↦ by
      have hjlt : (j : ℝ) < (1 : ℝ) / ((m : ℝ) * r) := Nat.lt_ceil.mp hj
      have hjm : (j : ℝ) * ((m : ℝ) * r) < 1 := (lt_div_iff₀ (by positivity)).mp hjlt
      have hjr : (j : ℝ) * r < (1 : ℝ) / (m : ℝ) := by rw [lt_div_iff₀ hmpos]; linarith
      exact hηn (g ^ j) (lt_trans (lt_of_le_of_lt (escapeNorm_pow_le h1B g j) hjr) hminv)
    have hle := escapeNorm_le_inv_of_forall_lt hNpos hmem
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hinv_le : (1 : ℝ) / (N : ℝ) ≤ (m : ℝ) * r := by
      rw [div_le_iff₀ hNposR]
      have := (div_le_iff₀ (by positivity)).mp hNge
      linarith
    exact le_trans hle hinv_le

/-- Lower cardinality density bound for any internal neighborhood of `1` relative to `S.B n`. -/
theorem LieSandwich.exists_ncard_ge_of_nhds_one {W_L : Set M.L} {E : ∀ n, Set (seq.G n)}
    (hWL : W_L ∈ 𝓝 (1 : M.L)) (hEfin : ∀ᶠ n in (ultraFilter : Filter ℕ), (E n).Finite)
    (hEin : ∀ g : M.liftSubgroup, M.projL g ∈ W_L → g.val.val ∈ ultraSet E) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in (ultraFilter : Filter ℕ),
      c * ((S.B n).ncard : ℝ) ≤ ((E n).ncard : ℝ) := by
  classical
  obtain ⟨W₀, hW₀W, hW₀o, h1W₀⟩ := mem_nhds_iff.mp hWL
  have hopen : ∀ y : M.L, IsOpen ((y * ·) '' W₀) := fun y ↦
    (Homeomorph.mulLeft y).isOpenMap W₀ hW₀o
  obtain ⟨s, hs⟩ := S.isCompact_Uout.elim_finite_subcover (fun y : M.L ↦ (y * ·) '' W₀) hopen
    fun y _ ↦ Set.mem_iUnion.mpr ⟨y, 1, h1W₀, mul_one y⟩
  let lift : M.L → M.liftSubgroup := fun y ↦ Classical.choose (M.projL_surjective y)
  have hlift : ∀ y : M.L, M.projL (lift y) = y :=
    fun y ↦ Classical.choose_spec (M.projL_surjective y)
  let F : Finset seq.boundedSubgroup := s.image (fun y ↦ (lift y).val)
  have hcov : ultraSet S.B ⊆ ⋃ x ∈ F, x.val • ultraSet E := fun g hg ↦ by
    obtain ⟨hbd, hG₀, hmem⟩ := S.mem_Uout_of_mem_ultraSet_B g hg
    obtain ⟨y, hys, w, hwW₀, hwy⟩ := Set.mem_iUnion₂.mp (hs hmem)
    refine Set.mem_iUnion₂.mpr ⟨(lift y).val, Finset.mem_image_of_mem _ hys, ?_⟩
    let gg : M.liftSubgroup := ⟨⟨g, hbd⟩, hG₀⟩
    have hdiff : ((lift y)⁻¹ * gg).val.val ∈ ultraSet E := by
      refine hEin ((lift y)⁻¹ * gg) ?_
      rw [map_mul, map_inv, hlift y, ← hwy, inv_mul_cancel_left]
      exact hW₀W hwW₀
    exact ⟨((lift y)⁻¹ * gg).val.val, hdiff, mul_inv_cancel_left (lift y).val.val g⟩
  have hcard := LieQuotient.exists_ncard_le_of_finset_cover
    (S.B_props.mono fun _ h ↦ h.1) hEfin hcov
  let C : ℝ := (F.card : ℝ) + 1
  have hCpos : 0 < C := by positivity
  refine ⟨1 / C, by positivity, hcard.mono fun n hn ↦ ?_⟩
  rw [one_div, inv_mul_le_iff₀ hCpos]
  exact hn

/-- Uniform positive lower bound at `1` for discrete self-convolution of a transferred bump. -/
theorem LieSandwich.exists_lower_pos_conv_bump {K_φ : Set M.L} (hKφc : IsCompact K_φ)
    (hKφsub : K_φ ⊆ interior S.Uin) {φ_L : M.L → ℝ} (hφLc : Continuous φ_L)
    (hφL01 : ∀ y, 0 ≤ φ_L y ∧ φ_L y ≤ 1) (hφL1 : φ_L 1 = 1)
    (hφL0 : ∀ y, y ∉ K_φ → φ_L y = 0) :
    ∃ (φ : ∀ n, seq.G n → ℝ) (c₀ : ℝ),
      0 < c₀ ∧
      (∀ n x, 0 ≤ φ n x ∧ φ n x ≤ 1) ∧
      (∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x, x ∉ S.B n → φ n x = 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ (W : Set M.L) (Z : ∀ n, Set (seq.G n)),
        W ∈ 𝓝 (1 : M.L) ∧
        (∀ g : M.liftSubgroup, M.projL g ∈ W → g.val.val ∈ ultraSet Z) ∧
        (∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : seq.G n, ∀ z ∈ Z n,
          |φ n (x * z) - φ n x| ≤ ε)) ∧
      (∀ᶠ n in (ultraFilter : Filter ℕ), ∀ E : Finset (seq.G n),
        S.B n ⊆ (E : Set (seq.G n)) →
        c₀ ≤ finRightConv E ((S.B n).ncard : ℝ) (φ n) (φ n) 1) := by
  classical
  obtain ⟨φ, E_φ, -, -, hEφ_out, hφ01, hφ_supp, hφ_conv, hφ_equi⟩ :=
    M.exists_internal_transfer hKφc isOpen_interior hKφsub hφLc hφL01 hφL0
  have hEφ_sub_B : ∀ᶠ n in (ultraFilter : Filter ℕ), E_φ n ⊆ S.B n := by
    rw [← ultraSet_subset_iff]
    intro g hg
    obtain ⟨hbd, hG₀, hmem⟩ := hEφ_out g hg
    exact S.mem_ultraSet_B_of_mem_Uin ⟨⟨g, hbd⟩, hG₀⟩ (interior_subset hmem)
  have hφ_supp_B : ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x, x ∉ S.B n → φ n x = 0 :=
    (hφ_supp.and hEφ_sub_B).mono fun n ⟨hs, hsub⟩ x hx ↦ hs x fun hm ↦ hx (hsub hm)
  let V₀ : Set M.L :=
    ({y : M.L | (1 / 2 : ℝ) < φ_L y} ∩ {y : M.L | (1 / 2 : ℝ) < φ_L y⁻¹}) ∩ interior S.Uin
  have hV₀o : IsOpen V₀ :=
    ((isOpen_Ioi.preimage hφLc).inter (isOpen_Ioi.preimage (hφLc.comp continuous_inv))).inter
      isOpen_interior
  have h1V₀ : (1 : M.L) ∈ V₀ :=
    ⟨⟨by change (1 / 2 : ℝ) < φ_L 1; rw [hφL1]; norm_num,
      by change (1 / 2 : ℝ) < φ_L 1⁻¹; rw [inv_one, hφL1]; norm_num⟩,
      mem_interior_iff_mem_nhds.mpr S.Uin_mem_nhds⟩
  obtain ⟨C₀, hC₀c, hC₀nhds, -, hC₀sub⟩ := exists_compact_symm_nhds_one_subset (hV₀o.mem_nhds h1V₀)
  obtain ⟨E₀, -, hE₀_in, hE₀_out⟩ := M.exists_internal_nhd_sandwich hC₀c hV₀o hC₀sub
  have hE₀_sub_B : ∀ᶠ n in (ultraFilter : Filter ℕ), E₀ n ⊆ S.B n := by
    rw [← ultraSet_subset_iff]
    intro g hg
    obtain ⟨hbd, hG₀, hmem⟩ := hE₀_out g hg
    exact S.mem_ultraSet_B_of_mem_Uin ⟨⟨g, hbd⟩, hG₀⟩ (interior_subset hmem.2)
  have hE₀_fin : ∀ᶠ n in (ultraFilter : Filter ℕ), (E₀ n).Finite :=
    (S.B_props.and hE₀_sub_B).mono fun n ⟨⟨hBf, _, _⟩, hsub⟩ ↦ hBf.subset hsub
  obtain ⟨c_card, hc_pos, hcard⟩ := S.exists_ncard_ge_of_nhds_one hC₀nhds hE₀_fin hE₀_in
  have hφ_ge : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ y ∈ E₀ n, (1 / 4 : ℝ) ≤ φ n y ∧ (1 / 4 : ℝ) ≤ φ n y⁻¹ := by
    by_contra hnot
    have hneg : ∀ᶠ n in (ultraFilter : Filter ℕ),
        ∃ y ∈ E₀ n, φ n y < 1 / 4 ∨ φ n y⁻¹ < 1 / 4 :=
      (Ultrafilter.eventually_not.mpr hnot).mono fun n hn ↦ by
        push Not at hn
        rcases hn with ⟨y, hy, himp⟩
        refine ⟨y, hy, ?_⟩
        by_cases h1 : φ n y < 1 / 4
        · exact Or.inl h1
        · exact Or.inr (himp (not_lt.mp h1))
    let yn : ∀ n, seq.G n := fun n ↦
      if h : ∃ y ∈ E₀ n, φ n y < 1 / 4 ∨ φ n y⁻¹ < 1 / 4 then h.choose else 1
    have hyn_E : UltraGroup.mk yn ∈ ultraSet E₀ :=
      hneg.mono fun n h ↦ by simp only [yn, dite_eq_left h]; exact h.choose_spec.1
    have hyn_lt : ∀ᶠ n in (ultraFilter : Filter ℕ), φ n (yn n) < 1 / 4 ∨ φ n (yn n)⁻¹ < 1 / 4 :=
      hneg.mono fun n h ↦ by simp only [yn, dite_eq_left h]; exact h.choose_spec.2
    obtain ⟨hbd, hG₀, hmemV⟩ := hE₀_out (UltraGroup.mk yn) hyn_E
    let g : M.liftSubgroup := ⟨⟨UltraGroup.mk yn, hbd⟩, hG₀⟩
    have hlim1 := hφ_conv g yn rfl
    have hlim2 := hφ_conv g⁻¹ (fun n ↦ (yn n)⁻¹) rfl
    rw [map_inv] at hlim2
    rcases Ultrafilter.eventually_or.mp hyn_lt with h1 | h2
    · have hle : φ_L (M.projL g) ≤ 1 / 4 := le_of_tendsto hlim1 (h1.mono fun _ h ↦ le_of_lt h)
      have hgt : (1 / 2 : ℝ) < φ_L (M.projL g) := hmemV.1.1
      linarith
    · have hle : φ_L (M.projL g)⁻¹ ≤ 1 / 4 := le_of_tendsto hlim2 (h2.mono fun _ h ↦ le_of_lt h)
      have hgt : (1 / 2 : ℝ) < φ_L (M.projL g)⁻¹ := hmemV.1.2
      linarith
  refine ⟨φ, (1 / 16 : ℝ) * c_card, by positivity, hφ01, hφ_supp_B,
    fun ε hε ↦ by
      obtain ⟨W, Z, -, hW, -, hZin, hZbd⟩ := hφ_equi ε hε
      exact ⟨W, Z, hW, hZin, hZbd⟩, ?_⟩
  refine (S.B_props.and (hE₀_sub_B.and (hE₀_fin.and (hcard.and hφ_ge)))).mono
    fun n ⟨⟨hBf, h1B, _⟩, hsubB, hEf, hcd, hge⟩ E hBE ↦ ?_
  have hBpos : (0 : ℝ) < ((S.B n).ncard : ℝ) := by
    have : 0 < (S.B n).ncard := (Set.ncard_pos hBf).mpr ⟨1, h1B⟩
    exact_mod_cast this
  let F₀ : Finset (seq.G n) := hEf.toFinset
  have hF₀sub : F₀ ⊆ E := fun y hy ↦
    Finset.mem_coe.mp (hBE (hsubB (hEf.mem_toFinset.mp hy)))
  have hF₀card : (F₀.card : ℝ) = ((E₀ n).ncard : ℝ) := by
    rw [← Set.ncard_coe_finset, hEf.coe_toFinset]
  have hpos := finRightConv_pos_at_one hF₀sub hBpos (fun y ↦ (hφ01 n y).1) (fun z ↦ (hφ01 n z).1)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (fun y hy ↦ (hge y (hEf.mem_toFinset.mp hy)).1)
    (fun y hy ↦ (hge y (hEf.mem_toFinset.mp hy)).2)
  have hratio : c_card ≤ (F₀.card : ℝ) / ((S.B n).ncard : ℝ) := by
    rw [hF₀card, le_div_iff₀ hBpos]
    exact hcd
  calc (1 / 16 : ℝ) * c_card
      = (1 / 4 : ℝ) * (1 / 4 : ℝ) * c_card := by ring
    _ ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) * ((F₀.card : ℝ) / ((S.B n).ncard : ℝ)) :=
        mul_le_mul_of_nonneg_left hratio (by norm_num)
    _ ≤ finRightConv E ((S.B n).ncard : ℝ) (φ n) (φ n) 1 := hpos

end SandwichHelpers

end UltralimitDescent

/-! ### Uniform Variable-Size Escape-Time Lemma -/

section UniformEscape

/-- **Theorem A (Uniform Variable-Size Escape-Time Lemma)**: for every symmetric internal sandwich
`S : LieSandwich M`, there exists `δ > 0` such that for `ultraFilter`-a.e. `n`, every finite list
`L` in `seq.G n` with `∑_{a ∈ L} escapeNorm (S.B n) a < δ` satisfies `L.prod ∈ S.B n`. -/
theorem LieSandwich.exists_escape_sum_bound {seq : ApproxSeq} {M : LieQuotient seq}
    (S : LieSandwich M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ L : List (seq.G n), (L.map (escapeNorm (S.B n))).sum < δ → L.prod ∈ S.B n := by
  classical
  by_contra hnot
  have hP : ∀ k : ℕ, ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∃ L : List (seq.G n),
        (L.map (escapeNorm (S.B n))).sum < (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ∧ L.prod ∉ S.B n :=
    fun k ↦ by
      have h := Ultrafilter.eventually_not.mpr fun hg ↦
        hnot ⟨(1 : ℝ) / ((k + 2 : ℕ) : ℝ), by positivity, hg⟩
      exact h.mono fun n hn ↦ by push Not at hn; exact hn
  obtain ⟨d, hd_ge, hd_P⟩ := exists_ultraFilter_diag hP
  -- Perturbed strictly positive symmetric weights `η n` and minimal escaping lists `w n`.
  have hmin_ex : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∃ (S_fin : Finset (seq.G n)) (η : seq.G n → ℝ) (w : List (seq.G n)),
        (∀ a : seq.G n, 0 < η a ∧ escapeNorm (S.B n) a ≤ η a ∧ η a⁻¹ = η a) ∧
        (∀ a ∈ S_fin, a⁻¹ ∈ S_fin) ∧ (∀ a ∈ w, a ∈ S_fin) ∧ w.prod ∉ S.B n ∧
        (w.map η).sum < (1 : ℝ) / ((d n + 2 : ℕ) : ℝ) ∧
        ∀ v : List (seq.G n), (∀ a ∈ v, a ∈ S_fin) → (v.map η).sum < (w.map η).sum →
          v.prod ∈ S.B n := by
    refine (S.B_props.and hd_P).mono fun n ⟨⟨_, h1B, hBinv⟩, ⟨L₀, hL₀sum, hL₀not⟩⟩ ↦ ?_
    let gap : ℝ := (1 : ℝ) / ((d n + 2 : ℕ) : ℝ) - (L₀.map (escapeNorm (S.B n))).sum
    have hgap : 0 < gap := sub_pos.mpr hL₀sum
    let ε₀ : ℝ := gap / (2 * ((L₀.length : ℝ) + 1))
    have hε₀ : 0 < ε₀ := by positivity
    let η : seq.G n → ℝ := fun a ↦ escapeNorm (S.B n) a + ε₀
    have hη_props : ∀ a : seq.G n, 0 < η a ∧ escapeNorm (S.B n) a ≤ η a ∧ η a⁻¹ = η a :=
      fun a ↦ ⟨by linarith [escapeNorm_nonneg (S.B n) a], by dsimp [η]; linarith,
        by dsimp [η]; rw [escapeNorm_inv hBinv]⟩
    have hL₀_η : (L₀.map η).sum < (1 : ℝ) / ((d n + 2 : ℕ) : ℝ) := by
      have hadd : ∀ L : List (seq.G n),
          (L.map η).sum = (L.map (escapeNorm (S.B n))).sum + (L.length : ℝ) * ε₀ := fun L ↦ by
        induction L with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
            ih, η]
          ring
      rw [hadd L₀]
      have hlen_lt : (L₀.length : ℝ) * ε₀ < gap := by
        dsimp [ε₀]
        have hpos : (0 : ℝ) < 2 * ((L₀.length : ℝ) + 1) := by positivity
        have h1 : (L₀.length : ℝ) < 2 * ((L₀.length : ℝ) + 1) := by linarith
        have h2 : (L₀.length : ℝ) * (gap / (2 * ((L₀.length : ℝ) + 1))) =
            gap * ((L₀.length : ℝ) / (2 * ((L₀.length : ℝ) + 1))) := by ring
        rw [h2]
        have h3 : (L₀.length : ℝ) / (2 * ((L₀.length : ℝ) + 1)) < 1 := (div_lt_one hpos).mpr h1
        nlinarith
      dsimp [gap] at hlen_lt
      linarith
    let S_fin : Finset (seq.G n) := L₀.toFinset ∪ L₀.toFinset.image Inv.inv
    have hSinv : ∀ a ∈ S_fin, a⁻¹ ∈ S_fin := fun a ha ↦ by
      rcases Finset.mem_union.mp ha with hm | hm
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm)
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hm
        rw [inv_inv]
        exact Finset.mem_union_left _ hb
    have hL₀S : ∀ a ∈ L₀, a ∈ S_fin := fun a ha ↦ Finset.mem_union_left _ (List.mem_toFinset.mpr ha)
    obtain ⟨w, hwS, hwnot, hwle, hwmin⟩ :=
      exists_min_escaping_list (fun a _ ↦ (hη_props a).1) hL₀S hL₀not h1B
    exact ⟨S_fin, η, w, hη_props, hSinv, hwS, hwnot, lt_of_le_of_lt hwle hL₀_η, hwmin⟩
  let S_fin : ∀ n, Finset (seq.G n) := fun n ↦
    if h : ∃ (Sf : Finset (seq.G n)) (η : seq.G n → ℝ) (w : List (seq.G n)),
        (∀ a : seq.G n, 0 < η a ∧ escapeNorm (S.B n) a ≤ η a ∧ η a⁻¹ = η a) ∧
        (∀ a ∈ Sf, a⁻¹ ∈ Sf) ∧ (∀ a ∈ w, a ∈ Sf) ∧ w.prod ∉ S.B n ∧
        (w.map η).sum < (1 : ℝ) / ((d n + 2 : ℕ) : ℝ) ∧
        ∀ v : List (seq.G n), (∀ a ∈ v, a ∈ Sf) → (v.map η).sum < (w.map η).sum →
          v.prod ∈ S.B n
    then h.choose else ∅
  let η : ∀ n, seq.G n → ℝ := fun n ↦
    if h : ∃ (Sf : Finset (seq.G n)) (η : seq.G n → ℝ) (w : List (seq.G n)),
        (∀ a : seq.G n, 0 < η a ∧ escapeNorm (S.B n) a ≤ η a ∧ η a⁻¹ = η a) ∧
        (∀ a ∈ Sf, a⁻¹ ∈ Sf) ∧ (∀ a ∈ w, a ∈ Sf) ∧ w.prod ∉ S.B n ∧
        (w.map η).sum < (1 : ℝ) / ((d n + 2 : ℕ) : ℝ) ∧
        ∀ v : List (seq.G n), (∀ a ∈ v, a ∈ Sf) → (v.map η).sum < (w.map η).sum →
          v.prod ∈ S.B n
    then h.choose_spec.choose else fun _ ↦ 1
  let w : ∀ n, List (seq.G n) := fun n ↦
    if h : ∃ (Sf : Finset (seq.G n)) (η : seq.G n → ℝ) (w : List (seq.G n)),
        (∀ a : seq.G n, 0 < η a ∧ escapeNorm (S.B n) a ≤ η a ∧ η a⁻¹ = η a) ∧
        (∀ a ∈ Sf, a⁻¹ ∈ Sf) ∧ (∀ a ∈ w, a ∈ Sf) ∧ w.prod ∉ S.B n ∧
        (w.map η).sum < (1 : ℝ) / ((d n + 2 : ℕ) : ℝ) ∧
        ∀ v : List (seq.G n), (∀ a ∈ v, a ∈ Sf) → (v.map η).sum < (w.map η).sum →
          v.prod ∈ S.B n
    then h.choose_spec.choose_spec.choose else []
  let E : ℕ → ℝ := fun n ↦ ((w n).map (η n)).sum
  have hw_all : ∀ᶠ n in (ultraFilter : Filter ℕ),
      (∀ a : seq.G n, 0 < η n a ∧ escapeNorm (S.B n) a ≤ η n a ∧ η n a⁻¹ = η n a) ∧
      (∀ a ∈ S_fin n, a⁻¹ ∈ S_fin n) ∧ (∀ a ∈ w n, a ∈ S_fin n) ∧ (w n).prod ∉ S.B n ∧
      E n < (1 : ℝ) / ((d n + 2 : ℕ) : ℝ) ∧
      (∀ v : List (seq.G n), (∀ a ∈ v, a ∈ S_fin n) → (v.map (η n)).sum < E n →
        v.prod ∈ S.B n) ∧
      w n ≠ [] ∧ 0 < E n ∧ (w n).prod ∈ S.B n ^ 2 := by
    refine (S.B_props.and hmin_ex).mono fun n ⟨⟨_, h1B, _⟩, h⟩ ↦ ?_
    let S₀ := h.choose
    let η₀ := h.choose_spec.choose
    let w₀ := h.choose_spec.choose_spec.choose
    have hs : (∀ a : seq.G n, 0 < η₀ a ∧ escapeNorm (S.B n) a ≤ η₀ a ∧ η₀ a⁻¹ = η₀ a) ∧
        (∀ a ∈ S₀, a⁻¹ ∈ S₀) ∧ (∀ a ∈ w₀, a ∈ S₀) ∧ w₀.prod ∉ S.B n ∧
        (w₀.map η₀).sum < (1 : ℝ) / ((d n + 2 : ℕ) : ℝ) ∧
        (∀ v : List (seq.G n), (∀ a ∈ v, a ∈ S₀) → (v.map η₀).sum < (w₀.map η₀).sum →
          v.prod ∈ S.B n) := h.choose_spec.choose_spec.choose_spec
    rcases hs with ⟨hηp, hSi, hwS, hwnot, hwsum, hwmin⟩
    have hS_eq : S_fin n = S₀ := by simp only [S_fin, dite_eq_left h, S₀]
    have hη_eq : η n = η₀ := by simp only [η, dite_eq_left h, η₀]
    have hw_eq : w n = w₀ := by simp only [w, dite_eq_left h, w₀]
    dsimp only [E]
    rw [hS_eq, hη_eq, hw_eq]
    have hwne : w₀ ≠ [] := fun hnil ↦ hwnot (by rw [hnil, List.prod_nil]; exact h1B)
    have hEpos : 0 < (w₀.map η₀).sum := by
      cases hw : w₀ with
      | nil => exact (hwne hw).elim
      | cons a t =>
        rw [List.map_cons, List.sum_cons]
        have ha := (hηp a).1
        have ht : 0 ≤ (t.map η₀).sum := List.sum_nonneg fun z hz ↦ by
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp hz
          exact le_of_lt (hηp b).1
        linarith
    have hprod2 : w₀.prod ∈ S.B n ^ 2 := by
      let v : List (seq.G n) := w₀.dropLast
      let a : seq.G n := w₀.getLast hwne
      have hveq : w₀ = v ++ [a] := (List.dropLast_append_getLast hwne).symm
      have hvS : ∀ b ∈ v, b ∈ S₀ := fun b hb ↦ hwS b (by rw [hveq]; simp [hb])
      have hvlt : (v.map η₀).sum < (w₀.map η₀).sum := by
        rw [hveq, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        linarith [(hηp a).1]
      have hvB : v.prod ∈ S.B n := hwmin v hvS hvlt
      have haB : a ∈ S.B n := by
        have hale : η₀ a ≤ (w₀.map η₀).sum := by
          rw [hveq, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          have hvnn : 0 ≤ (v.map η₀).sum := List.sum_nonneg fun z hz ↦ by
            obtain ⟨b, _, rfl⟩ := List.mem_map.mp hz
            exact le_of_lt (hηp b).1
          linarith
        have hlt1 : escapeNorm (S.B n) a < 1 := by
          have h1lt : (1 : ℝ) / ((d n + 2 : ℕ) : ℝ) < 1 :=
            (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 < d n + 2))
          exact lt_trans (lt_of_le_of_lt ((hηp a).2.1.trans hale) hwsum) h1lt
        simpa using pow_mem_of_escapeNorm_lt h1B Nat.zero_lt_one (by simpa using hlt1) 1 le_rfl
      rw [hveq, List.prod_append, List.prod_singleton, sq]
      exact ⟨v.prod, hvB, a, haB, rfl⟩
    exact ⟨hηp, hSi, hwS, hwnot, hwsum, hwmin, hwne, hEpos, hprod2⟩
  -- Lift `(w n).prod` to `gw : M.liftSubgroup` with `M.projL gw ≠ 1`.
  have hw_u2 : UltraGroup.mk (fun n ↦ (w n).prod) ∈ ultraSet (fun n ↦ S.B n ^ 2) :=
    hw_all.mono fun _ h ↦ h.2.2.2.2.2.2.2.2
  obtain ⟨hw_bd, hw_G₀, -⟩ := S.mem_Uout_pow_of_mem_ultraSet_B_pow 2 _ hw_u2
  let gw : M.liftSubgroup := ⟨⟨UltraGroup.mk (fun n ↦ (w n).prod), hw_bd⟩, hw_G₀⟩
  have hgw_ne1 : M.projL gw ≠ 1 := fun h1 ↦ by
    have hmem : gw.val.val ∈ ultraSet S.B :=
      S.mem_ultraSet_B_of_mem_Uin gw (h1 ▸ mem_of_mem_nhds S.Uin_mem_nhds)
    obtain ⟨n, hB, hnotB⟩ := (hmem.and (hw_all.mono fun _ h ↦ h.2.2.2.1)).exists
    exact hnotB hB
  -- Transfer a continuous bump `φ_L` on `M.L` and build discrete convolutions `F n`.
  obtain ⟨Kφ, φ_L, hKφc, hKφsub, hφLc, hφL01, hφL1, hφL0⟩ :=
    exists_continuous_bump_nhds_one (interior_mem_nhds.mpr S.Uin_mem_nhds)
  obtain ⟨φ, c₀, hc₀pos, hφ01, hφ_supp, hφ_equi, hφ_conv_pos⟩ :=
    S.exists_lower_pos_conv_bump hKφc hKφsub hφLc hφL01 hφL1 hφL0
  obtain ⟨C₂, hC₂pos, hC₂⟩ := S.doubling 2
  obtain ⟨C₃, hC₃pos, hC₃⟩ := S.doubling 3
  let f : ∀ n, seq.G n → ℝ := fun n ↦ weightedBump (S_fin n) (η n) (E n) (φ n)
  let F : ∀ n, seq.G n → ℝ := fun n ↦ finRightConv (S.finPow 3 n) ((S.B n).ncard : ℝ) (f n) (φ n)
  have hf_props : ∀ᶠ n in (ultraFilter : Filter ℕ),
      (∀ x, 0 ≤ f n x ∧ f n x ≤ 1) ∧ (∀ x, φ n x ≤ f n x) ∧
      (∀ x, x ∉ S.B n ^ 2 → f n x = 0) ∧
      (∀ a ∈ S_fin n, ∀ y, |f n (a⁻¹ * y) - f n y| ≤ η n a / E n) := by
    refine (hw_all.and hφ_supp).mono fun n ⟨⟨hηp, hSi, _, _, _, hwmin, _, hEpos, _⟩, hφs⟩ ↦ ?_
    have hwnn : ∀ a ∈ S_fin n, 0 ≤ η n a := fun a _ ↦ le_of_lt (hηp a).1
    refine ⟨fun x ↦ ⟨weightedBump_nonneg hwnn hEpos (hφ01 n) x,
        weightedBump_le_one hwnn hEpos (hφ01 n) x⟩,
      fun x ↦ le_weightedBump hwnn hEpos (hφ01 n) x,
      fun x hx ↦ weightedBump_eq_zero_of_not_mem hwnn hEpos (hφ01 n) hwmin hφs (by rwa [← sq]),
      fun a ha y ↦ weightedBump_left_lipschitz hwnn (fun c hc ↦ ⟨hSi c hc, (hηp c).2.2⟩)
        hEpos (hφ01 n) ha y⟩
  have hF_bdd : ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : seq.G n, |F n x| ≤ C₂ := by
    refine (S.B_props.and (hf_props.and hC₂)).mono
      fun n ⟨⟨hBf, h1B, _⟩, ⟨hf01, _, hfs, _⟩, hC2n⟩ x ↦ ?_
    have hBpos : (0 : ℝ) < ((S.B n).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_pos hBf).mpr ⟨1, h1B⟩
    have hF_eq : F n x = finRightConv (S.finPow 2 n) ((S.B n).ncard : ℝ) (f n) (φ n) x :=
      (finRightConv_congr_support (S.finPow_subset hBf h1B (by decide : 2 ≤ 3)) _
        (fun y hy ↦ hfs y (by rwa [S.finPow_coe hBf] at hy)) _ x).symm
    rw [hF_eq]
    have hle := abs_finRightConv_le (S.finPow 2 n) hBpos zero_le_one
      (fun y _ ↦ by rw [abs_of_nonneg (hf01 y).1]; exact (hf01 y).2)
      (fun z ↦ by rw [abs_of_nonneg (hφ01 n z).1]; exact (hφ01 n z).2) x
    rw [one_mul, one_mul, S.finPow_card hBf] at hle
    exact hle.trans ((div_le_iff₀ hBpos).mpr hC2n)
  have hF_supp : ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : seq.G n, x ∉ S.B n ^ 3 → F n x = 0 :=
    (hf_props.and hφ_supp).mono fun n ⟨⟨_, _, hfs, _⟩, hφs⟩ x hx ↦
      finRightConv_eq_zero_of_not_mem _ _ hfs hφs (by rwa [← pow_succ])
  have hF_equi : ∀ ε : ℝ, 0 < ε → ∃ (W : Set M.L) (Z : ∀ n, Set (seq.G n)),
      W ∈ 𝓝 (1 : M.L) ∧ (∀ g : M.liftSubgroup, M.projL g ∈ W → g.val.val ∈ ultraSet Z) ∧
      (∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : seq.G n, ∀ z ∈ Z n,
        |F n (x * z) - F n x| ≤ ε) := fun ε hε ↦ by
    obtain ⟨W, Z, hW, hZin, hZbd⟩ := hφ_equi (ε / C₂) (by positivity)
    refine ⟨W, Z, hW, hZin, (S.B_props.and (hf_props.and (hC₂.and hZbd))).mono
      fun n ⟨⟨hBf, h1B, _⟩, ⟨hf01, _, hfs, _⟩, hC2n, hZn⟩ x z hz ↦ ?_⟩
    have hBpos : (0 : ℝ) < ((S.B n).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_pos hBf).mpr ⟨1, h1B⟩
    have hsub := S.finPow_subset hBf h1B (by decide : 2 ≤ 3)
    have hfs' : ∀ y, y ∉ ((S.finPow 2 n : Finset (seq.G n)) : Set (seq.G n)) → f n y = 0 :=
      fun y hy ↦ hfs y (by rwa [S.finPow_coe hBf] at hy)
    have h1 : F n (x * z) = finRightConv (S.finPow 2 n) ((S.B n).ncard : ℝ) (f n) (φ n) (x * z) :=
      (finRightConv_congr_support hsub _ hfs' _ _).symm
    have h2 : F n x = finRightConv (S.finPow 2 n) ((S.B n).ncard : ℝ) (f n) (φ n) x :=
      (finRightConv_congr_support hsub _ hfs' _ _).symm
    rw [h1, h2]
    have hle := abs_finRightConv_right_sub_le (S.finPow 2 n) hBpos zero_le_one
      (fun y _ ↦ by rw [abs_of_nonneg (hf01 y).1]; exact (hf01 y).2) (fun y ↦ hZn y z hz) x
    rw [one_mul, S.finPow_card hBf] at hle
    calc |finRightConv (S.finPow 2 n) ((S.B n).ncard : ℝ) (f n) (φ n) (x * z) -
            finRightConv (S.finPow 2 n) ((S.B n).ncard : ℝ) (f n) (φ n) x|
        ≤ (ε / C₂) * (((S.B n ^ 2).ncard : ℝ) / ((S.B n).ncard : ℝ)) := hle
      _ ≤ (ε / C₂) * C₂ :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hBpos).mpr hC2n) (by positivity)
      _ = ε := div_mul_cancel₀ ε (ne_of_gt hC₂pos)
  obtain ⟨F_lim, -, -, hFlim_supp, hFlim_conv⟩ :=
    M.exists_limit_of_right_equicont (S.mem_Uout_pow_of_mem_ultraSet_B_pow 3) hF_bdd hF_supp hF_equi
  have hFlim1_pos : 0 < F_lim 1 := by
    have hge : ∀ᶠ n in (ultraFilter : Filter ℕ), c₀ ≤ F n 1 := by
      refine (S.B_props.and (hf_props.and hφ_conv_pos)).mono
        fun n ⟨⟨hBf, h1B, _⟩, ⟨_, hφlef, _, _⟩, hpos⟩ ↦ ?_
      have hBpos : (0 : ℝ) < ((S.B n).ncard : ℝ) := by
        exact_mod_cast (Set.ncard_pos hBf).mpr ⟨1, h1B⟩
      have hBsub3 : S.B n ⊆ ((S.finPow 3 n : Finset (seq.G n)) : Set (seq.G n)) := by
        rw [S.finPow_coe hBf]
        simpa [pow_one] using Set.pow_subset_pow_right h1B (by decide : 1 ≤ 3)
      exact (hpos (S.finPow 3 n) hBsub3).trans
        (finRightConv_mono_left (S.finPow 3 n) hBpos (fun y _ ↦ hφlef y)
          (fun z ↦ (hφ01 n z).1) 1)
    have hlim1 := hFlim_conv 1 (fun _ ↦ 1) rfl
    rw [map_one] at hlim1
    exact lt_of_lt_of_le hc₀pos (ge_of_tendsto hlim1 hge)
  -- Choose `b n ∈ w n` maximizing `leftTransNorm (F n) a / η n a` over `a ∈ w n`.
  have hb_ex : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∃ b ∈ w n, ∀ a ∈ w n,
        leftTransNorm (F n) a / η n a ≤ leftTransNorm (F n) b / η n b := by
    refine hw_all.mono fun n h ↦ ?_
    have hne : (w n).toFinset.Nonempty := by
      cases hw : w n with
      | nil => exact (h.2.2.2.2.2.2.1 hw).elim
      | cons a _ => exact ⟨a, List.mem_toFinset.mpr (by simp)⟩
    obtain ⟨b, hbmem, hbmax⟩ :=
      (w n).toFinset.exists_max_image (fun a ↦ leftTransNorm (F n) a / η n a) hne
    exact ⟨b, List.mem_toFinset.mp hbmem, fun a ha ↦ hbmax a (List.mem_toFinset.mpr ha)⟩
  let b : ∀ n, seq.G n := fun n ↦
    if h : ∃ b ∈ w n, ∀ a ∈ w n,
        leftTransNorm (F n) a / η n a ≤ leftTransNorm (F n) b / η n b
    then h.choose else 1
  have hb_props : ∀ᶠ n in (ultraFilter : Filter ℕ),
      b n ∈ w n ∧ b n ∈ S_fin n ∧ b n ∈ S.B n ∧ 0 < η n (b n) ∧ η n (b n) ≤ E n ∧
      ∀ a ∈ w n, leftTransNorm (F n) a / η n a ≤ leftTransNorm (F n) (b n) / η n (b n) := by
    refine (S.B_props.and (hw_all.and hb_ex)).mono
      fun n ⟨⟨_, h1B, _⟩, ⟨hηp, _, hwS, _, hwsum, _, _, _, _⟩, h⟩ ↦ ?_
    have hbm : b n ∈ w n := by simp only [b, dite_eq_left h]; exact h.choose_spec.1
    have hbmx : ∀ a ∈ w n, leftTransNorm (F n) a / η n a ≤
        leftTransNorm (F n) (b n) / η n (b n) := by
      simp only [b, dite_eq_left h]; exact h.choose_spec.2
    have hbE : η n (b n) ≤ E n :=
      List.single_le_sum (fun z hz ↦ by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz; exact le_of_lt (hηp a).1)
        _ (List.mem_map_of_mem hbm)
    have hbB : b n ∈ S.B n := by
      have h1lt : (1 : ℝ) / ((d n + 2 : ℕ) : ℝ) < 1 :=
        (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 < d n + 2))
      have hlt1 : escapeNorm (S.B n) (b n) < 1 :=
        lt_trans (lt_of_le_of_lt ((hηp (b n)).2.1.trans hbE) hwsum) h1lt
      simpa using pow_mem_of_escapeNorm_lt h1B Nat.zero_lt_one (by simpa using hlt1) 1 le_rfl
    exact ⟨hbm, hwS _ hbm, hbB, (hηp _).1, hbE, hbmx⟩
  -- Rescaled discrete derivatives `v n` and `u n = finRightConv (S.finPow 3 n) |B n| (v n) (φ n)`.
  let v : ∀ n, seq.G n → ℝ := fun n y ↦ (E n / η n (b n)) * (f n ((b n)⁻¹ * y) - f n y)
  let u : ∀ n, seq.G n → ℝ := fun n x ↦ (E n / η n (b n)) * (F n ((b n)⁻¹ * x) - F n x)
  have hu_conv_eq : ∀ᶠ n in (ultraFilter : Filter ℕ),
      (∀ x, u n x = finRightConv (S.finPow 3 n) ((S.B n).ncard : ℝ) (v n) (φ n) x) ∧
      (∀ y, |v n y| ≤ 1) ∧ (∀ y, y ∉ S.B n ^ 3 → v n y = 0) := by
    refine (S.B_props.and (hw_all.and (hf_props.and hb_props))).mono
      fun n ⟨⟨hBf, h1B, _⟩, ⟨_, _, _, _, _, _, _, hEpos, _⟩, ⟨_, _, hfs, hflip⟩,
        ⟨_, hbS, hbB, hbpos, _, _⟩⟩ ↦ ?_
    have hsub := S.finPow_subset hBf h1B (by decide : 2 ≤ 3)
    have hfs' : ∀ y, y ∉ ((S.finPow 2 n : Finset (seq.G n)) : Set (seq.G n)) → f n y = 0 :=
      fun y hy ↦ hfs y (by rwa [S.finPow_coe hBf] at hy)
    refine ⟨fun x ↦ ?_, fun y ↦ ?_, fun y hy ↦ ?_⟩
    · dsimp only [u, F, v]
      rw [finRightConv_left_translate _ hfs' _ hsub (fun y hy ↦ S.finPow_mul_mem hBf hbB hy) x,
        finRightConv_sub_left, finRightConv_smul_left]
    · dsimp only [v]
      rw [abs_mul, abs_of_pos (div_pos hEpos hbpos)]
      calc (E n / η n (b n)) * |f n ((b n)⁻¹ * y) - f n y|
          ≤ (E n / η n (b n)) * (η n (b n) / E n) :=
            mul_le_mul_of_nonneg_left (hflip (b n) hbS y) (le_of_lt (div_pos hEpos hbpos))
        _ = 1 := by field_simp [ne_of_gt hEpos, ne_of_gt hbpos]
    · dsimp only [v]
      have h1 : y ∉ S.B n ^ 2 := fun hm ↦ hy (Set.pow_subset_pow_right h1B (by decide : 2 ≤ 3) hm)
      have h2 : (b n)⁻¹ * y ∉ S.B n ^ 2 := fun hm ↦ hy <| by
        rw [pow_succ']
        exact ⟨b n, hbB, (b n)⁻¹ * y, hm, mul_inv_cancel_left _ _⟩
      rw [hfs _ h2, hfs _ h1, sub_self, mul_zero]
  have hu_bdd : ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : seq.G n, |u n x| ≤ C₃ := by
    refine (S.B_props.and (hu_conv_eq.and hC₃)).mono
      fun n ⟨⟨hBf, h1B, _⟩, ⟨hueq, hv1, _⟩, hC3n⟩ x ↦ ?_
    have hBpos : (0 : ℝ) < ((S.B n).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_pos hBf).mpr ⟨1, h1B⟩
    rw [hueq x]
    have hle := abs_finRightConv_le (S.finPow 3 n) hBpos zero_le_one (fun y _ ↦ hv1 y)
      (fun z ↦ by rw [abs_of_nonneg (hφ01 n z).1]; exact (hφ01 n z).2) x
    rw [one_mul, one_mul, S.finPow_card hBf] at hle
    exact hle.trans ((div_le_iff₀ hBpos).mpr hC3n)
  have hu_supp : ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : seq.G n, x ∉ S.B n ^ 4 → u n x = 0 :=
    (hu_conv_eq.and hφ_supp).mono fun n ⟨⟨hueq, _, hvs⟩, hφs⟩ x hx ↦ by
      rw [hueq x]
      exact finRightConv_eq_zero_of_not_mem _ _ hvs hφs (by rwa [← pow_succ])
  have hu_equi : ∀ ε : ℝ, 0 < ε → ∃ (W : Set M.L) (Z : ∀ n, Set (seq.G n)),
      W ∈ 𝓝 (1 : M.L) ∧ (∀ g : M.liftSubgroup, M.projL g ∈ W → g.val.val ∈ ultraSet Z) ∧
      (∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : seq.G n, ∀ z ∈ Z n,
        |u n (x * z) - u n x| ≤ ε) := fun ε hε ↦ by
    obtain ⟨W, Z, hW, hZin, hZbd⟩ := hφ_equi (ε / C₃) (by positivity)
    refine ⟨W, Z, hW, hZin, (S.B_props.and (hu_conv_eq.and (hC₃.and hZbd))).mono
      fun n ⟨⟨hBf, h1B, _⟩, ⟨hueq, hv1, _⟩, hC3n, hZn⟩ x z hz ↦ ?_⟩
    have hBpos : (0 : ℝ) < ((S.B n).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_pos hBf).mpr ⟨1, h1B⟩
    rw [hueq (x * z), hueq x]
    have hle := abs_finRightConv_right_sub_le (S.finPow 3 n) hBpos zero_le_one
      (fun y _ ↦ hv1 y) (fun y ↦ hZn y z hz) x
    rw [one_mul, S.finPow_card hBf] at hle
    calc _ ≤ (ε / C₃) * (((S.B n ^ 3).ncard : ℝ) / ((S.B n).ncard : ℝ)) := hle
      _ ≤ (ε / C₃) * C₃ :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hBpos).mpr hC3n) (by positivity)
      _ = ε := div_mul_cancel₀ ε (ne_of_gt hC₃pos)
  obtain ⟨u_lim, -, -, -, hulim_conv⟩ :=
    M.exists_limit_of_right_equicont (S.mem_Uout_pow_of_mem_ultraSet_B_pow 4) hu_bdd hu_supp hu_equi
  -- Prove `u_lim y = 0` for all `y : M.L` by telescoping `M_step n = ⌊E n / η n (b n)⌋₊` steps.
  let M_step : ℕ → ℕ := fun n ↦ Nat.floor (E n / η n (b n))
  have hpow_one : ∀ j : ℕ → ℕ, (∀ᶠ n in (ultraFilter : Filter ℕ), j n ≤ M_step n) →
      ∃ h : M.liftSubgroup, UltraGroup.mk (fun n ↦ b n ^ j n) = h.val.val ∧ M.projL h = 1 := by
    intro j hj
    refine S.projL_eq_one_of_tendsto_escapeNorm ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    refine (S.B_props.and (hw_all.and (hb_props.and ((hd_ge k).and hj)))).mono
      fun n ⟨⟨_, h1B, _⟩, ⟨hηp, _, _, _, hwsum, _, _, hEpos, _⟩, ⟨_, _, _, hbpos, _, _⟩,
        hdk, hjn⟩ ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (escapeNorm_nonneg _ _)]
    have hMle : (M_step n : ℝ) * η n (b n) ≤ E n :=
      (le_div_iff₀ hbpos).mp (Nat.floor_le (le_of_lt (div_pos hEpos hbpos)))
    have hinv : (1 : ℝ) / ((d n + 2 : ℕ) : ℝ) < ε := by
      have hpos : (0 : ℝ) < ((d n + 2 : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ hpos]
      have h1 : 1 < ε * (k : ℝ) := by have := (div_lt_iff₀ hε).mp hk; linarith
      have h2 : (k : ℝ) ≤ ((d n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ d n + 2)
      nlinarith
    calc escapeNorm (S.B n) (b n ^ j n)
        ≤ (j n : ℝ) * escapeNorm (S.B n) (b n) := escapeNorm_pow_le h1B (b n) (j n)
      _ ≤ (M_step n : ℝ) * η n (b n) :=
          mul_le_mul (by exact_mod_cast hjn) (hηp (b n)).2.1 (escapeNorm_nonneg _ _)
            (Nat.cast_nonneg _)
      _ ≤ E n := hMle
      _ < (1 : ℝ) / ((d n + 2 : ℕ) : ℝ) := hwsum
      _ < ε := hinv
  have hulim_zero : ∀ y : M.L, u_lim y = 0 := fun y ↦ by
    by_contra hne
    obtain ⟨gy, hgy⟩ := M.projL_surjective y
    obtain ⟨xy, hxy⟩ := UltraGroup.mk_surjective gy.val.val
    let ε : ℝ := |u_lim y| / 4
    have hε : 0 < ε := by positivity
    have hu_unif := M.eventually_forall_le_abs_sub_le hulim_conv hpow_one gy xy hxy hε
    have hF_unif := M.eventually_forall_le_abs_sub_le hFlim_conv hpow_one gy xy hxy
      (ε := ε / 4) (by positivity)
    rw [hgy] at hu_unif hF_unif
    have hev := (hw_all.and (hb_props.and (hu_unif.and hF_unif))).exists
    obtain ⟨n, ⟨_, _, _, _, _, _, _, hEpos, _⟩, ⟨_, _, _, hbpos, hbE, _⟩, hun, hFn⟩ := hev
    have hMge1 : 1 ≤ M_step n :=
      Nat.le_floor (by simpa using (one_le_div hbpos).mpr hbE)
    have hMposR : (0 : ℝ) < (M_step n : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hMge1
    have hM_half : (1 : ℝ) / 2 ≤ (M_step n : ℝ) * (η n (b n) / E n) := by
      have hlt : E n / η n (b n) < (M_step n : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 : (1 : ℝ) ≤ (M_step n : ℝ) := by exact_mod_cast hMge1
      have h2 : E n < 2 * (M_step n : ℝ) * η n (b n) := by
        have := (div_lt_iff₀ hbpos).mp (show E n / η n (b n) < 2 * (M_step n : ℝ) by linarith)
        linarith
      have h3 : (1 : ℝ) / 2 < (M_step n : ℝ) * (η n (b n) / E n) := by
        rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have : E n / E n < (M_step n : ℝ) * η n (b n) * 2 / E n :=
          (div_lt_div_iff_of_pos_right hEpos).mpr (by linarith)
        rw [div_self (ne_of_gt hEpos)] at this
        linarith [show (M_step n : ℝ) * (η n (b n) / E n) * 2 =
          (M_step n : ℝ) * η n (b n) * 2 / E n by ring]
      exact le_of_lt h3
    have hFdiff : |F n ((b n ^ M_step n)⁻¹ * xy n) - F n (xy n)| ≤ ε / 2 := by
      have h1 := hFn (M_step n) le_rfl
      have h2 := hFn 0 (Nat.zero_le _)
      simp only [pow_zero, inv_one, one_mul] at h2
      have htri := abs_sub_le (F n ((b n ^ M_step n)⁻¹ * xy n)) (F_lim y) (F n (xy n))
      rw [abs_sub_comm (F_lim y)] at htri
      linarith
    let avg : ℝ := (1 / (M_step n : ℝ)) * ∑ j ∈ Finset.range (M_step n),
      u n ((b n ^ j)⁻¹ * xy n)
    have havg : |avg - u_lim y| ≤ ε := by
      have hrew : avg - u_lim y = (1 / (M_step n : ℝ)) *
          ∑ j ∈ Finset.range (M_step n), (u n ((b n ^ j)⁻¹ * xy n) - u_lim y) := by
        dsimp [avg]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
        field_simp [ne_of_gt hMposR]
      rw [hrew, abs_mul, abs_of_pos (one_div_pos.mpr hMposR)]
      have hsum_le : |∑ j ∈ Finset.range (M_step n), (u n ((b n ^ j)⁻¹ * xy n) - u_lim y)| ≤
          (M_step n : ℝ) * ε := by
        calc _ ≤ ∑ j ∈ Finset.range (M_step n), |u n ((b n ^ j)⁻¹ * xy n) - u_lim y| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.range (M_step n), ε :=
              Finset.sum_le_sum fun j hj ↦ hun j (le_of_lt (Finset.mem_range.mp hj))
          _ = (M_step n : ℝ) * ε := by simp
      calc (1 / (M_step n : ℝ)) *
              |∑ j ∈ Finset.range (M_step n), (u n ((b n ^ j)⁻¹ * xy n) - u_lim y)|
          ≤ (1 / (M_step n : ℝ)) * ((M_step n : ℝ) * ε) :=
            mul_le_mul_of_nonneg_left hsum_le (le_of_lt (one_div_pos.mpr hMposR))
        _ = ε := by field_simp [ne_of_gt hMposR]
    have htel : F n ((b n ^ M_step n)⁻¹ * xy n) - F n (xy n) =
        ((M_step n : ℝ) * (η n (b n) / E n)) * avg := by
      rw [telescope_left_translate]
      have hterm : ∀ j, F n ((b n)⁻¹ * ((b n ^ j)⁻¹ * xy n)) - F n ((b n ^ j)⁻¹ * xy n) =
          (η n (b n) / E n) * u n ((b n ^ j)⁻¹ * xy n) := fun j ↦ by
        dsimp [u]; field_simp [ne_of_gt hEpos, ne_of_gt hbpos]
      simp_rw [hterm, ← Finset.mul_sum]
      dsimp [avg]; field_simp [ne_of_gt hMposR]
    have havg_ge : |u_lim y| - ε ≤ |avg| := by
      have htri := abs_sub_abs_le_abs_sub (u_lim y) avg
      rw [abs_sub_comm] at htri
      linarith
    have hu_pos : 0 < |u_lim y| := abs_pos.mpr hne
    have hF_ge : (1 / 2) * (|u_lim y| - ε) ≤ |F n ((b n ^ M_step n)⁻¹ * xy n) - F n (xy n)| := by
      rw [htel, abs_mul, abs_of_pos (lt_of_lt_of_le (by norm_num) hM_half)]
      exact mul_le_mul hM_half havg_ge (by dsimp [ε]; linarith) (by linarith)
    dsimp [ε] at hF_ge hFdiff
    linarith
  -- Deduce `M.projL gw ∈ leftStabilizer F_lim = ⊥`, contradicting `hgw_ne1`.
  have hstab : M.projL gw ∈ leftStabilizer F_lim := fun y ↦ by
    obtain ⟨gy, hgy⟩ := M.projL_surjective y
    obtain ⟨xy, hxy⟩ := UltraGroup.mk_surjective gy.val.val
    refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
    have hu_small := M.eventually_forall_abs_le_of_limit_eq_zero
      (fun g hg ↦ by
        obtain ⟨h1, h2, -⟩ := S.mem_Uout_pow_of_mem_ultraSet_B_pow 4 g hg; exact ⟨h1, h2⟩)
      hu_supp (fun g xg hxg ↦ by simpa [hulim_zero] using hulim_conv g xg hxg) hε
    have hF_w : ∀ᶠ n in (ultraFilter : Filter ℕ),
        |F n ((w n).prod⁻¹ * xy n) - F n (xy n)| ≤ ε := by
      refine (hw_all.and (hb_props.and (hF_bdd.and hu_small))).mono
        fun n ⟨⟨hηp, _, _, _, _, _, _, hEpos, _⟩, ⟨_, _, _, hbpos, _, hbmax⟩, hFb, hun⟩ ↦ ?_
      have hnorm_b : leftTransNorm (F n) (b n) / η n (b n) ≤ ε / E n := by
        have hle : leftTransNorm (F n) (b n) ≤ (η n (b n) / E n) * ε := by
          refine leftTransNorm_le fun z ↦ ?_
          have hu := hun z
          dsimp [u] at hu
          rw [abs_mul, abs_of_pos (div_pos hEpos hbpos)] at hu
          have hm := mul_le_mul_of_nonneg_left hu (le_of_lt (div_pos hbpos hEpos))
          have hsimp : (η n (b n) / E n) * ((E n / η n (b n)) * |F n ((b n)⁻¹ * z) - F n z|) =
              |F n ((b n)⁻¹ * z) - F n z| := by
            field_simp [ne_of_gt hEpos, ne_of_gt hbpos]
          linarith
        exact (div_le_iff₀ hbpos).mpr (by
          linarith [show (η n (b n) / E n) * ε = ε / E n * η n (b n) by ring])
      have hprod_le : leftTransNorm (F n) (w n).prod ≤ ε := by
        calc leftTransNorm (F n) (w n).prod
            ≤ ((w n).map (leftTransNorm (F n))).sum := leftTransNorm_list_prod_le hFb (w n)
          _ ≤ ((w n).map (fun a ↦ (ε / E n) * η n a)).sum := by
              have hrel : ∀ L : List (seq.G n), (∀ a ∈ L, a ∈ w n) →
                  (L.map (leftTransNorm (F n))).sum ≤
                    (L.map (fun a ↦ (ε / E n) * η n a)).sum := fun L hL ↦ by
                induction L with
                | nil => simp
                | cons a t ih =>
                  simp only [List.map_cons, List.sum_cons]
                  have ha := (div_le_iff₀ (hηp a).1).mp ((hbmax a (hL a (by simp))).trans hnorm_b)
                  exact add_le_add ha (ih fun c hc ↦ hL c (by simp [hc]))
              exact hrel (w n) fun _ ha ↦ ha
          _ = (ε / E n) * E n := by
              have hsc : ∀ (c : ℝ) (L : List (seq.G n)),
                  (L.map fun a ↦ c * η n a).sum = c * (L.map (η n)).sum := fun c L ↦ by
                induction L with
                | nil => simp
                | cons a t ih => simp [List.map_cons, List.sum_cons, mul_add, ih]
              exact hsc (ε / E n) (w n)
          _ = ε := div_mul_cancel₀ ε (ne_of_gt hEpos)
      exact (abs_left_translate_sub_le hFb (w n).prod (xy n)).trans hprod_le
    have hlim1 := hFlim_conv (gw⁻¹ * gy) (fun n ↦ (w n).prod⁻¹ * xy n) (by
      change (UltraGroup.mk (fun n ↦ (w n).prod))⁻¹ * UltraGroup.mk xy = gw.val.val⁻¹ * gy.val.val
      rw [hxy])
    rw [map_mul, map_inv, hgy] at hlim1
    have hlim2 := hFlim_conv gy xy hxy
    rw [hgy] at hlim2
    exact le_of_tendsto ((hlim1.sub hlim2).abs) hF_w
  have hstab_sub : (leftStabilizer F_lim : Set M.L) ⊆ M.D.U₀ := by
    have hinv := leftStabilizer_subset_inv (ne_of_gt hFlim1_pos) hFlim_supp
    rw [S.inv_Uout_pow 3] at hinv
    exact hinv.trans (S.Uout_pow_subset_U₀ (by decide : 3 ≤ 8))
  exact hgw_ne1 (Subgroup.mem_bot.mp (M.D.nss1 (leftStabilizer F_lim) hstab_sub ▸ hstab))

end UniformEscape

end Group
