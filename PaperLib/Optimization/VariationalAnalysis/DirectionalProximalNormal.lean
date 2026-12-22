module

public import PaperLib.Optimization.VariationalAnalysis.DirectionalNormalCone

/-!
# Directional Neighborhoods and Directional Proximal Normal Cones

Directional neighborhoods and directional proximal prenormal and normal cones in real inner product
spaces:

1. **Directional neighborhoods**: `dirNhd δ ρ w`, ball inclusion, zero-direction and zero-point
   characterizations, monotonicity, positive directional scaling, and an eventual membership
   criterion along convergent secant rays.
2. **Directional proximal prenormal and normal cones**: `dirProximalPrenormalCone` and
   `dirProximalNormalCone`, vanishing outside the set or `posTangentConeAt`, convexity and cone
   closure, zero-direction identification with `innerProximalNormalCone`, halfspace prenormal
   bounds, the inclusion chain
   `N^p_S(z) ∩ {w}ᗮ ⊆ N^p_S(z; w) ⊆ N̂_{T_S(z)}(w)`, and convex exactness.
3. **Nontrivial witnesses**: `EuclideanSpace ℝ (Fin 2)` separation witnesses on `coordAxesSet` and
   `cuspCurveSet` showing that `N^p_S(z) ∩ {w}ᗮ ⊊ N^p_S(z; w) ⊊ N̂_{T_S(z)}(w)` and
   `N^p_S(z; w) ⊊ N~^p_S(z; w)` can all be strict.

## Main declarations

- `VariationalAnalysis.dirNhd`, `VariationalAnalysis.dirProximalPrenormalCone`,
  `VariationalAnalysis.dirProximalNormalCone`.
- `VariationalAnalysis.dirProximalNormalCone_zero`,
  `VariationalAnalysis.lt_inner_zero_subset_dirProximalPrenormalCone`,
  `VariationalAnalysis.dirProximalPrenormalCone_subset_inner_nonpos`,
  `VariationalAnalysis.innerProximalNormalCone_inter_orthogonal_subset_dirProximalNormalCone`,
  `VariationalAnalysis.dirProximalNormalCone_subset_innerFrechetNormalCone_posTangentConeAt`,
  `VariationalAnalysis.dirProximalNormalCone_eq_dirLimitingNormalCone_of_convex`.

## References

* Matúš Benko, Helmut Gfrerer, Jane J. Ye, Jin Zhang, Jinchuan Zhou, *Second-Order Optimality
  Conditions for General Nonconvex Optimization Problems and Variational Analysis of Disjunctive
  Systems*, arXiv:2203.10015 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace

namespace VariationalAnalysis

private lemma inv_nat_pos' (k : ℕ) : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat' : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-! ### Part 1: Directional Neighborhoods and Directional Proximal Normal Cones -/

section DirProximalNormalGeneral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Directional neighborhood `V_{δ, ρ}(w)` of direction `w`. -/
def dirNhd (δ ρ : ℝ) (w : H) : Set H :=
  {w' | ‖w'‖ < δ ∧ ‖‖w‖ • w' - ‖w'‖ • w‖ ≤ ρ * ‖w'‖ * ‖w‖}

/-- Definitional unfolding of `VariationalAnalysis.dirNhd`. -/
theorem dirNhd_def (δ ρ : ℝ) (w : H) :
    dirNhd δ ρ w = {w' | ‖w'‖ < δ ∧ ‖‖w‖ • w' - ‖w'‖ • w‖ ≤ ρ * ‖w'‖ * ‖w‖} := rfl

/-- Membership characterization for `VariationalAnalysis.dirNhd`. -/
@[simp, grind =] theorem mem_dirNhd_iff {δ ρ : ℝ} {w w' : H} :
    w' ∈ dirNhd δ ρ w ↔ ‖w'‖ < δ ∧ ‖‖w‖ • w' - ‖w'‖ • w‖ ≤ ρ * ‖w'‖ * ‖w‖ := Iff.rfl

/-- At `w = 0`, `dirNhd δ ρ 0` equals the open ball `Metric.ball 0 δ`. -/
theorem dirNhd_zero (δ ρ : ℝ) : dirNhd δ ρ (0 : H) = Metric.ball (0 : H) δ := by
  ext w'; simp [Metric.mem_ball, dist_zero_right]

/-- Every directional neighborhood `dirNhd δ ρ w` is contained in `Metric.ball 0 δ`. -/
theorem dirNhd_subset_ball (δ ρ : ℝ) (w : H) : dirNhd δ ρ w ⊆ Metric.ball (0 : H) δ :=
  fun _ h ↦ by simpa [Metric.mem_ball, dist_zero_right] using h.1

/-- `0 ∈ dirNhd δ ρ w ↔ 0 < δ`. -/
@[grind =] theorem zero_mem_dirNhd_iff {δ ρ : ℝ} {w : H} : (0 : H) ∈ dirNhd δ ρ w ↔ 0 < δ := by
  simp

/-- When `0 < δ`, `0 ∈ dirNhd δ ρ w`. -/
theorem zero_mem_dirNhd {δ : ℝ} (hδ : 0 < δ) (ρ : ℝ) (w : H) : (0 : H) ∈ dirNhd δ ρ w :=
  zero_mem_dirNhd_iff.mpr hδ

/-- Monotonicity of `dirNhd δ ρ w` in `δ` and `ρ`. -/
theorem dirNhd_mono {δ₁ δ₂ ρ₁ ρ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hρ : ρ₁ ≤ ρ₂) (w : H) :
    dirNhd δ₁ ρ₁ w ⊆ dirNhd δ₂ ρ₂ w := fun w' ⟨h1, h2⟩ ↦
  ⟨h1.trans_le hδ, h2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hρ (norm_nonneg w')) (norm_nonneg w))⟩

/-- Positive scaling invariance of `dirNhd δ ρ` in the direction `w`. -/
theorem dirNhd_smul_of_pos (δ ρ : ℝ) {c : ℝ} (hc : 0 < c) (w : H) :
    dirNhd δ ρ (c • w) = dirNhd δ ρ w := by
  ext w'; simp only [mem_dirNhd_iff, norm_smul, Real.norm_of_nonneg hc.le]
  refine and_congr_right fun _ ↦ ?_
  have heq : (c * ‖w‖) • w' - ‖w'‖ • (c • w) = c • (‖w‖ • w' - ‖w'‖ • w) := by
    rw [smul_sub, smul_smul, smul_smul, smul_smul, mul_comm ‖w'‖ c]
  rw [heq, norm_smul, Real.norm_of_nonneg hc.le,
    show ρ * ‖w'‖ * (c * ‖w‖) = c * (ρ * ‖w'‖ * ‖w‖) by ring, mul_le_mul_iff_right₀ hc]

/-- Positive scaling characterization for `t • u ∈ dirNhd δ ρ w`. -/
theorem mem_dirNhd_smul_iff_of_pos {δ ρ t : ℝ} {w u : H} (ht : 0 < t) :
    t • u ∈ dirNhd δ ρ w ↔ t * ‖u‖ < δ ∧ ‖‖w‖ • u - ‖u‖ • w‖ ≤ ρ * ‖u‖ * ‖w‖ := by
  simp only [mem_dirNhd_iff, norm_smul, Real.norm_of_nonneg ht.le]
  refine and_congr_right fun _ ↦ ?_
  have heq : ‖w‖ • (t • u) - (t * ‖u‖) • w = t • (‖w‖ • u - ‖u‖ • w) := by
    rw [smul_sub, smul_smul, smul_smul, smul_smul, mul_comm ‖w‖ t]
  rw [heq, norm_smul, Real.norm_of_nonneg ht.le,
    show ρ * (t * ‖u‖) * ‖w‖ = t * (ρ * ‖u‖ * ‖w‖) by ring, mul_le_mul_iff_right₀ ht]

/-- Sufficient positive-scaling criterion for `t • u ∈ dirNhd δ ρ w`. -/
theorem mem_dirNhd_smul_of_pos {δ ρ t : ℝ} {w u : H} (ht : 0 < t) (hnorm : t * ‖u‖ < δ)
    (hcone : ‖‖w‖ • u - ‖u‖ • w‖ ≤ ρ * ‖u‖ * ‖w‖) : t • u ∈ dirNhd δ ρ w :=
  (mem_dirNhd_smul_iff_of_pos ht).mpr ⟨hnorm, hcone⟩

private lemma norm_cone_le_of_norm_sub_lt {ρ : ℝ} (hρ : 0 < ρ) {w u : H}
    (hu : ‖u - w‖ < (min ρ 1 / 4) * ‖w‖) :
    ‖‖w‖ • u - ‖u‖ • w‖ ≤ ρ * ‖u‖ * ‖w‖ := by
  have huk_lo : (3 / 4 : ℝ) * ‖w‖ ≤ ‖u‖ := by
    have h1 : ‖w‖ - ‖u‖ ≤ ‖u - w‖ := by simpa [norm_sub_rev] using norm_sub_norm_le w u
    have h2 : min ρ 1 / 4 ≤ 1 / 4 := by linarith [min_le_right ρ 1]
    nlinarith [norm_nonneg w]
  have h3 : ‖‖w‖ • u - ‖u‖ • w‖ ≤ 2 * ‖w‖ * ‖u - w‖ := by
    have heq : ‖w‖ • u - ‖u‖ • w = ‖w‖ • (u - w) + (‖w‖ - ‖u‖) • w := by
      rw [smul_sub, sub_smul]; abel
    rw [heq]
    calc ‖‖w‖ • (u - w) + (‖w‖ - ‖u‖) • w‖
        ≤ ‖‖w‖ • (u - w)‖ + ‖(‖w‖ - ‖u‖) • w‖ := norm_add_le _ _
      _ = ‖w‖ * ‖u - w‖ + |‖w‖ - ‖u‖| * ‖w‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg w), Real.norm_eq_abs]
      _ ≤ ‖w‖ * ‖u - w‖ + ‖w - u‖ * ‖w‖ := by gcongr; exact abs_norm_sub_norm_le w u
      _ = 2 * ‖w‖ * ‖u - w‖ := by rw [norm_sub_rev]; ring
  have hmin_le : min ρ 1 ≤ ρ := min_le_left ρ 1
  calc ‖‖w‖ • u - ‖u‖ • w‖ ≤ 2 * ‖w‖ * ‖u - w‖ := h3
    _ ≤ 2 * ‖w‖ * ((min ρ 1 / 4) * ‖w‖) := by gcongr
    _ ≤ (ρ / 2) * ‖w‖ * ‖w‖ := by nlinarith [sq_nonneg ‖w‖]
    _ ≤ ρ * ((3 / 4 : ℝ) * ‖w‖) * ‖w‖ := by nlinarith [sq_nonneg ‖w‖]
    _ ≤ ρ * ‖u‖ * ‖w‖ := by gcongr

/-- If `t k ≥ 0`, `t k → 0`, and `u k → w`, then `t k • u k ∈ dirNhd δ ρ w` eventually. -/
theorem eventually_smul_mem_dirNhd {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) {w : H}
    {t : ℕ → ℝ} {u : ℕ → H} (ht_nonneg : ∀ k, 0 ≤ t k) (ht0 : Tendsto t atTop (𝓝 (0 : ℝ)))
    (hu : Tendsto u atTop (𝓝 w)) : ∀ᶠ k in atTop, t k • u k ∈ dirNhd δ ρ w := by
  have hnorm_ev : ∀ᶠ k in atTop, ‖t k • u k‖ < δ := by
    have h0 : Tendsto (fun k ↦ t k • u k) atTop (𝓝 (0 : H)) := by simpa using ht0.smul hu
    simpa [Metric.mem_ball, dist_zero_right] using h0.eventually (Metric.ball_mem_nhds 0 hδ)
  by_cases hw0 : w = 0
  · subst hw0
    filter_upwards [hnorm_ev] with k hk
    rw [dirNhd_zero, Metric.mem_ball, dist_zero_right]; exact hk
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hr : 0 < (min ρ 1 / 4) * ‖w‖ := by positivity
    have hu_ev : ∀ᶠ k in atTop, ‖u k - w‖ < (min ρ 1 / 4) * ‖w‖ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hu.eventually (Metric.ball_mem_nhds w hr)
    filter_upwards [hnorm_ev, hu_ev] with k hnk huk
    refine ⟨hnk, ?_⟩
    have hcone := norm_cone_le_of_norm_sub_lt hρ huk
    have heq : ‖w‖ • (t k • u k) - ‖t k • u k‖ • w = t k • (‖w‖ • u k - ‖u k‖ • w) := by
      rw [norm_smul, Real.norm_of_nonneg (ht_nonneg k), smul_sub, smul_smul, smul_smul, smul_smul,
        mul_comm ‖w‖ (t k)]
    rw [heq, norm_smul, Real.norm_of_nonneg (ht_nonneg k), norm_smul,
      Real.norm_of_nonneg (ht_nonneg k),
      show ρ * (t k * ‖u k‖) * ‖w‖ = t k * (ρ * ‖u k‖ * ‖w‖) by ring]
    exact mul_le_mul_of_nonneg_left hcone (ht_nonneg k)

/-- The directional proximal prenormal cone `N~^p_S(z; w)`. -/
def dirProximalPrenormalCone (S : Set H) (z w : H) : Set H :=
  {zStar | z ∈ S ∧ w ∈ posTangentConeAt S z ∧
    ∃ δ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ γ > (0 : ℝ),
      ∀ z' ∈ S, z' - z ∈ dirNhd δ ρ w → ⟪zStar, z' - z⟫_ℝ ≤ γ * ‖z' - z‖ ^ 2}

/-- Definitional unfolding of `VariationalAnalysis.dirProximalPrenormalCone`. -/
theorem dirProximalPrenormalCone_def (S : Set H) (z w : H) :
    dirProximalPrenormalCone S z w =
      {zStar | z ∈ S ∧ w ∈ posTangentConeAt S z ∧
        ∃ δ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ γ > (0 : ℝ),
          ∀ z' ∈ S, z' - z ∈ dirNhd δ ρ w → ⟪zStar, z' - z⟫_ℝ ≤ γ * ‖z' - z‖ ^ 2} := rfl

/-- Membership characterization for `VariationalAnalysis.dirProximalPrenormalCone`. -/
@[simp, grind =] theorem mem_dirProximalPrenormalCone_iff {S : Set H} {z w zStar : H} :
    zStar ∈ dirProximalPrenormalCone S z w ↔
      z ∈ S ∧ w ∈ posTangentConeAt S z ∧
        ∃ δ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ γ > (0 : ℝ),
          ∀ z' ∈ S, z' - z ∈ dirNhd δ ρ w → ⟪zStar, z' - z⟫_ℝ ≤ γ * ‖z' - z‖ ^ 2 := Iff.rfl

/-- Outside `S`, `dirProximalPrenormalCone S z w` is empty. -/
theorem dirProximalPrenormalCone_of_notMem {S : Set H} {z : H} (hz : z ∉ S) (w : H) :
    dirProximalPrenormalCone S z w = ∅ := eq_empty_of_forall_notMem fun _ h ↦ hz h.1

/-- When `w ∉ posTangentConeAt S z`, `dirProximalPrenormalCone S z w` is empty. -/
theorem dirProximalPrenormalCone_of_notMem_posTangentConeAt {S : Set H} {z w : H}
    (hw : w ∉ posTangentConeAt S z) : dirProximalPrenormalCone S z w = ∅ :=
  eq_empty_of_forall_notMem fun _ h ↦ hw h.2.1

/-- The directional proximal normal cone `N^p_S(z; w) = dirProximalPrenormalCone S z w ∩ {w}ᗮ`.
-/
def dirProximalNormalCone (S : Set H) (z w : H) : Set H :=
  dirProximalPrenormalCone S z w ∩ {zStar | ⟪zStar, w⟫_ℝ = 0}

/-- Definitional unfolding of `VariationalAnalysis.dirProximalNormalCone`. -/
theorem dirProximalNormalCone_def (S : Set H) (z w : H) :
    dirProximalNormalCone S z w = dirProximalPrenormalCone S z w ∩ {zStar | ⟪zStar, w⟫_ℝ = 0} :=
  rfl

/-- Membership characterization for `VariationalAnalysis.dirProximalNormalCone`. -/
@[simp, grind =] theorem mem_dirProximalNormalCone_iff {S : Set H} {z w zStar : H} :
    zStar ∈ dirProximalNormalCone S z w ↔
      zStar ∈ dirProximalPrenormalCone S z w ∧ ⟪zStar, w⟫_ℝ = 0 := Iff.rfl

/-- Outside `S`, `dirProximalNormalCone S z w` is empty. -/
theorem dirProximalNormalCone_of_notMem {S : Set H} {z : H} (hz : z ∉ S) (w : H) :
    dirProximalNormalCone S z w = ∅ := by
  rw [dirProximalNormalCone_def, dirProximalPrenormalCone_of_notMem hz, empty_inter]

/-- When `w ∉ posTangentConeAt S z`, `dirProximalNormalCone S z w` is empty. -/
theorem dirProximalNormalCone_of_notMem_posTangentConeAt {S : Set H} {z w : H}
    (hw : w ∉ posTangentConeAt S z) : dirProximalNormalCone S z w = ∅ := by
  rw [dirProximalNormalCone_def, dirProximalPrenormalCone_of_notMem_posTangentConeAt hw,
    empty_inter]

/-- `0 ∈ dirProximalPrenormalCone S z w ↔ z ∈ S ∧ w ∈ posTangentConeAt S z`. -/
@[grind =] theorem zero_mem_dirProximalPrenormalCone_iff {S : Set H} {z w : H} :
    (0 : H) ∈ dirProximalPrenormalCone S z w ↔ z ∈ S ∧ w ∈ posTangentConeAt S z :=
  ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hz, hw⟩ ↦
    ⟨hz, hw, 1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, fun _ _ _ ↦ by simp⟩⟩

/-- `0 ∈ dirProximalNormalCone S z w ↔ z ∈ S ∧ w ∈ posTangentConeAt S z`. -/
@[grind =] theorem zero_mem_dirProximalNormalCone_iff {S : Set H} {z w : H} :
    (0 : H) ∈ dirProximalNormalCone S z w ↔ z ∈ S ∧ w ∈ posTangentConeAt S z :=
  ⟨fun h ↦ zero_mem_dirProximalPrenormalCone_iff.mp h.1,
    fun h ↦ ⟨zero_mem_dirProximalPrenormalCone_iff.mpr h, inner_zero_left _⟩⟩

/-- `dirProximalPrenormalCone S z w` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_dirProximalPrenormalCone {S : Set H} {z w zStar : H} {c : ℝ} (hc : 0 ≤ c)
    (hzStar : zStar ∈ dirProximalPrenormalCone S z w) :
    c • zStar ∈ dirProximalPrenormalCone S z w := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simpa using zero_mem_dirProximalPrenormalCone_iff.mpr ⟨hzStar.1, hzStar.2.1⟩
  · rcases hzStar with ⟨hz, hw, δ, hδ, ρ, hρ, γ, hγ, hb⟩
    refine ⟨hz, hw, δ, hδ, ρ, hρ, c * γ, mul_pos hc_pos hγ, fun z' hz' hdir ↦ ?_⟩
    rw [real_inner_smul_left, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb z' hz' hdir) hc

/-- `dirProximalPrenormalCone S z w` is closed under addition. -/
theorem add_mem_dirProximalPrenormalCone {S : Set H} {z w u v : H}
    (hu : u ∈ dirProximalPrenormalCone S z w) (hv : v ∈ dirProximalPrenormalCone S z w) :
    u + v ∈ dirProximalPrenormalCone S z w := by
  rcases hu with ⟨hz, hw, δ₁, hδ₁, ρ₁, hρ₁, γ₁, hγ₁, hb₁⟩
  rcases hv with ⟨_, _, δ₂, hδ₂, ρ₂, hρ₂, γ₂, hγ₂, hb₂⟩
  refine ⟨hz, hw, min δ₁ δ₂, lt_min hδ₁ hδ₂, min ρ₁ ρ₂, lt_min hρ₁ hρ₂, γ₁ + γ₂,
    add_pos hγ₁ hγ₂, fun z' hz' hdir ↦ ?_⟩
  rw [inner_add_left, add_mul]
  exact add_le_add (hb₁ z' hz' (dirNhd_mono (min_le_left _ _) (min_le_left _ _) w hdir))
    (hb₂ z' hz' (dirNhd_mono (min_le_right _ _) (min_le_right _ _) w hdir))

/-- `dirProximalPrenormalCone S z w` is convex. -/
theorem convex_dirProximalPrenormalCone (S : Set H) (z w : H) :
    Convex ℝ (dirProximalPrenormalCone S z w) := fun _ hu _ hv _ _ ha hb _ ↦
  add_mem_dirProximalPrenormalCone (smul_mem_dirProximalPrenormalCone ha hu)
    (smul_mem_dirProximalPrenormalCone hb hv)

/-- `dirProximalNormalCone S z w` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_dirProximalNormalCone {S : Set H} {z w zStar : H} {c : ℝ} (hc : 0 ≤ c)
    (hzStar : zStar ∈ dirProximalNormalCone S z w) :
    c • zStar ∈ dirProximalNormalCone S z w :=
  ⟨smul_mem_dirProximalPrenormalCone hc hzStar.1,
    by change ⟪c • zStar, w⟫_ℝ = 0; rw [real_inner_smul_left, hzStar.2, mul_zero]⟩

/-- `dirProximalNormalCone S z w` is closed under addition. -/
theorem add_mem_dirProximalNormalCone {S : Set H} {z w u v : H}
    (hu : u ∈ dirProximalNormalCone S z w) (hv : v ∈ dirProximalNormalCone S z w) :
    u + v ∈ dirProximalNormalCone S z w :=
  ⟨add_mem_dirProximalPrenormalCone hu.1 hv.1,
    by change ⟪u + v, w⟫_ℝ = 0; rw [inner_add_left, hu.2, hv.2, add_zero]⟩

/-- `dirProximalNormalCone S z w` is convex. -/
theorem convex_dirProximalNormalCone (S : Set H) (z w : H) :
    Convex ℝ (dirProximalNormalCone S z w) := fun _ hu _ hv _ _ ha hb _ ↦
  add_mem_dirProximalNormalCone (smul_mem_dirProximalNormalCone ha hu)
    (smul_mem_dirProximalNormalCone hb hv)

/-- At `w = 0`, `dirProximalNormalCone S z 0 = innerProximalNormalCone S z`. -/
theorem dirProximalNormalCone_zero (S : Set H) (z : H) :
    dirProximalNormalCone S z 0 = innerProximalNormalCone S z := by
  ext zStar
  rw [mem_dirProximalNormalCone_iff, mem_dirProximalPrenormalCone_iff,
    mem_innerProximalNormalCone_iff_exists_pos]
  simp only [inner_zero_right, and_true]
  constructor
  · rintro ⟨hz, _, δ, hδ, ρ, _, γ, hγ, hb⟩
    refine ⟨hz, δ, hδ, γ, hγ, fun y hy hnorm ↦ hb y hy ?_⟩
    rwa [dirNhd_zero, Metric.mem_ball, dist_zero_right]
  · rintro ⟨hz, δ, hδ, γ, hγ, hb⟩
    refine ⟨hz, zero_mem_posTangentConeAt_of_mem hz, δ, hδ, 1, zero_lt_one, γ, hγ,
      fun y hy hdir ↦ hb y hy ?_⟩
    rwa [dirNhd_zero, Metric.mem_ball, dist_zero_right] at hdir

/-- Every classical proximal normal vector lies in `dirProximalPrenormalCone S z w` when
`w ∈ posTangentConeAt S z`. -/
theorem innerProximalNormalCone_subset_dirProximalPrenormalCone {S : Set H} {z w : H}
    (hw : w ∈ posTangentConeAt S z) :
    innerProximalNormalCone S z ⊆ dirProximalPrenormalCone S z w := by
  rintro zStar hzStar
  obtain ⟨hz, γ, hγ, hb⟩ := mem_innerProximalNormalCone_iff.mp hzStar
  exact ⟨hz, hw, 1, zero_lt_one, 1, zero_lt_one, γ, hγ, fun z' hz' _ ↦ hb z' hz'⟩

/-- Orthogonal proximal normal inclusion:
`innerProximalNormalCone S z ∩ {zStar | ⟪zStar, w⟫_ℝ = 0} ⊆ dirProximalNormalCone S z w`. -/
theorem innerProximalNormalCone_inter_orthogonal_subset_dirProximalNormalCone {S : Set H} {z w : H}
    (hw : w ∈ posTangentConeAt S z) :
    innerProximalNormalCone S z ∩ {zStar | ⟪zStar, w⟫_ℝ = 0} ⊆ dirProximalNormalCone S z w :=
  fun _ ⟨hp, h0⟩ ↦ ⟨innerProximalNormalCone_subset_dirProximalPrenormalCone hw hp, h0⟩

/-- Strict-inner-product directional prenormal inclusion: for `z ∈ S` and `w ∈ posTangentConeAt S
z`, `{zStar | ⟪zStar, w⟫_ℝ < 0} ⊆ dirProximalPrenormalCone S z w`. -/
theorem lt_inner_zero_subset_dirProximalPrenormalCone {S : Set H} {z w : H} (hz : z ∈ S)
    (hw : w ∈ posTangentConeAt S z) :
    {zStar | ⟪zStar, w⟫_ℝ < 0} ⊆ dirProximalPrenormalCone S z w := by
  intro zStar hzStar
  have hlt : ⟪zStar, w⟫_ℝ < 0 := hzStar
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hlt
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let c : ℝ := -⟪zStar, w⟫_ℝ; have hc : 0 < c := by dsimp [c]; linarith
  let ρ : ℝ := c / ((‖zStar‖ + 1) * ‖w‖); have hρ : 0 < ρ := by dsimp [ρ]; positivity
  refine ⟨hz, hw, 1, zero_lt_one, ρ, hρ, 1, zero_lt_one, fun z' _ hdir ↦ ?_⟩
  let w' : H := z' - z
  have hcone : ‖‖w‖ • w' - ‖w'‖ • w‖ ≤ ρ * ‖w'‖ * ‖w‖ := hdir.2
  have hmul : ‖w‖ * ⟪zStar, w'⟫_ℝ ≤ 0 := by
    have heq : ‖w‖ * ⟪zStar, w'⟫_ℝ = ⟪zStar, ‖w‖ • w' - ‖w'‖ • w⟫_ℝ + ‖w'‖ * ⟪zStar, w⟫_ℝ := by
      simp only [inner_sub_right, real_inner_smul_right]; ring
    rw [heq]
    calc ⟪zStar, ‖w‖ • w' - ‖w'‖ • w⟫_ℝ + ‖w'‖ * ⟪zStar, w⟫_ℝ
        ≤ ‖zStar‖ * ‖‖w‖ • w' - ‖w'‖ • w‖ - c * ‖w'‖ := by
          linarith [real_inner_le_norm zStar (‖w‖ • w' - ‖w'‖ • w)]
      _ ≤ ‖zStar‖ * (ρ * ‖w'‖ * ‖w‖) - c * ‖w'‖ := by gcongr
      _ = (‖zStar‖ * (ρ * ‖w‖) - c) * ‖w'‖ := by ring
      _ ≤ 0 := by
          have hcoef : ‖zStar‖ * (ρ * ‖w‖) ≤ c := by
            dsimp [ρ]; have hne : (‖zStar‖ + 1) * ‖w‖ ≠ 0 := by positivity
            calc ‖zStar‖ * (c / ((‖zStar‖ + 1) * ‖w‖) * ‖w‖)
                = c * (‖zStar‖ / (‖zStar‖ + 1)) := by field_simp [hne, hw_pos.ne']
              _ ≤ c * 1 := by gcongr; exact (div_le_one (by positivity)).mpr (by linarith)
              _ = c := mul_one c
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg w')
  exact (nonpos_of_mul_nonpos_right hmul hw_pos).trans (by positivity)

/-- Nonpositive-inner-product directional prenormal bound: `dirProximalPrenormalCone S z w ⊆
{zStar | ⟪zStar, w⟫_ℝ ≤ 0}`. -/
theorem dirProximalPrenormalCone_subset_inner_nonpos (S : Set H) (z w : H) :
    dirProximalPrenormalCone S z w ⊆ {zStar | ⟪zStar, w⟫_ℝ ≤ 0} := by
  rintro zStar ⟨_, hw, δ, hδ, ρ, hρ, γ, _, hb⟩
  obtain ⟨t, wSeq, ht_pos, ht0, hw_tend, hmem⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp hw
  have hdir_ev := eventually_smul_mem_dirNhd hδ hρ (fun k ↦ (ht_pos k).le) ht0 hw_tend
  have hle_ev : ∀ᶠ k in atTop, ⟪zStar, wSeq k⟫_ℝ ≤ γ * t k * ‖wSeq k‖ ^ 2 := by
    filter_upwards [hdir_ev] with k hk
    have h1 := hb (z + t k • wSeq k) (hmem k) (by simpa [add_sub_cancel_left] using hk)
    rw [add_sub_cancel_left, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (ht_pos k).le, mul_pow] at h1
    have h2 : t k * ⟪zStar, wSeq k⟫_ℝ ≤ t k * (γ * t k * ‖wSeq k‖ ^ 2) := by linarith
    exact (mul_le_mul_iff_right₀ (ht_pos k)).mp h2
  have hlim : Tendsto (fun k ↦ γ * t k * ‖wSeq k‖ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul ht0).mul (hw_tend.norm.pow 2)
  exact le_of_tendsto_of_tendsto ((continuous_const.inner continuous_id).tendsto w |>.comp hw_tend)
    hlim hle_ev

end DirProximalNormalGeneral

/-! ### Part 2: Finite-Dimensional Inclusion Chain and Convex Exactness -/

section DirProximalNormalFiniteDim

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Directional proximal normal to tangent Fréchet normal inclusion: in finite dimension,
`dirProximalNormalCone S z w ⊆ innerFrechetNormalCone (posTangentConeAt S z) w`. -/
theorem dirProximalNormalCone_subset_innerFrechetNormalCone_posTangentConeAt
    (S : Set H) (z w : H) :
    dirProximalNormalCone S z w ⊆ innerFrechetNormalCone (posTangentConeAt S z) w := by
  by_cases hw0 : w = 0
  · subst hw0
    intro zStar hzStar
    rw [dirProximalNormalCone_zero] at hzStar
    rw [innerFrechetNormalCone_posTangentConeAt_zero hzStar.1]
    exact innerProximalNormalCone_subset_innerFrechetNormalCone S z hzStar
  · rintro zStar ⟨⟨hz, hw, δ, hδ, ρ, hρ, γ, hγ, hb⟩, hzw⟩
    rw [innerFrechetNormalCone_eq_polarCone_posTangentConeAt hw, Metric.mem_polarCone_iff]
    intro v hv
    obtain ⟨t, vSeq, ht_pos, ht0, hv_tend, hw_mem⟩ :=
      mem_posTangentConeAt_iff_exists_seq_pos.mp hv
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let η : ℝ := (min ρ 1 / 4) * ‖w‖; have hη_pos : 0 < η := by dsimp [η]; positivity
    have hu_lim : Tendsto (fun k ↦ w + t k • vSeq k) atTop (𝓝 w) := by
      simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (ht0.smul hv_tend)
    obtain ⟨N, hN⟩ :=
      (hu_lim.eventually (Metric.ball_mem_nhds w (half_pos hη_pos))).exists_forall_of_atTop
    have hex : ∀ k : ℕ, ∃ (τ : ℝ) (q : H), 0 < τ ∧ τ < t (k + N) / ((k : ℝ) + 1) ∧
        ‖q - (w + t (k + N) • vSeq (k + N))‖ <
          min (t (k + N) / ((k : ℝ) + 1)) (η / 2) ∧
        τ * ‖q‖ < δ ∧ z + τ • q ∈ S := fun k ↦ by
      obtain ⟨τSeq, qSeq, hτ_pos, hτ0, hq_tend, hq_mem⟩ :=
        mem_posTangentConeAt_iff_exists_seq_pos.mp (hw_mem (k + N))
      let u := w + t (k + N) • vSeq (k + N)
      have h1 : ∀ᶠ j in atTop, τSeq j < t (k + N) / ((k : ℝ) + 1) := by
        have hpos : 0 < t (k + N) / ((k : ℝ) + 1) := div_pos (ht_pos (k + N)) (by positivity)
        simpa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (hτ_pos _)] using
          hτ0.eventually (Metric.ball_mem_nhds 0 hpos)
      have h2 : ∀ᶠ j in atTop, ‖qSeq j - u‖ < min (t (k + N) / ((k : ℝ) + 1)) (η / 2) := by
        have hpos : 0 < min (t (k + N) / ((k : ℝ) + 1)) (η / 2) :=
          lt_min (div_pos (ht_pos (k + N)) (by positivity)) (half_pos hη_pos)
        simpa [Metric.mem_ball, dist_eq_norm] using hq_tend.eventually (Metric.ball_mem_nhds u hpos)
      have h3 : ∀ᶠ j in atTop, τSeq j * ‖qSeq j‖ < δ := by
        have hlim : Tendsto (fun j ↦ τSeq j * ‖qSeq j‖) atTop (𝓝 0) := by
          simpa using hτ0.mul hq_tend.norm
        filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 hδ)] with j hj
        simpa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (hτ_pos j)] using hj
      obtain ⟨j, ⟨hj1, hj2⟩, hj3⟩ := ((h1.and h2).and h3).exists
      exact ⟨τSeq j, qSeq j, hτ_pos j, hj1, hj2, hj3, hq_mem j⟩
    choose τ q hτ_pos hτ_lt hq_lt hτq_lt hq_mem using hex
    have hq_w : ∀ k, ‖q k - w‖ < η := fun k ↦ by
      have h1 : ‖q k - (w + t (k + N) • vSeq (k + N))‖ < η / 2 :=
        (hq_lt k).trans_le (min_le_right _ _)
      have h2 : ‖(w + t (k + N) • vSeq (k + N)) - w‖ < η / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hN (k + N) (Nat.le_add_left N k)
      have htri := norm_add_le (q k - (w + t (k + N) • vSeq (k + N)))
        ((w + t (k + N) • vSeq (k + N)) - w)
      rw [sub_add_sub_cancel] at htri
      linarith
    have hq_cone : ∀ k, τ k • q k ∈ dirNhd δ ρ w := fun k ↦
      mem_dirNhd_smul_of_pos (hτ_pos k) (hτq_lt k) (norm_cone_le_of_norm_sub_lt hρ (hq_w k))
    let r : ℕ → H := fun k ↦ (t (k + N))⁻¹ • (q k - (w + t (k + N) • vSeq (k + N)))
    have hr_lim : Tendsto r atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) tendsto_inv_nat'
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos (k + N)).le)]
      have h1 : ‖q k - (w + t (k + N) • vSeq (k + N))‖ ≤ t (k + N) / ((k : ℝ) + 1) :=
        ((hq_lt k).trans_le (min_le_left _ _)).le
      calc (t (k + N))⁻¹ * ‖q k - (w + t (k + N) • vSeq (k + N))‖
          ≤ (t (k + N))⁻¹ * (t (k + N) / ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (ht_pos (k + N)).le)
        _ = 1 / ((k : ℝ) + 1) := by field_simp [(ht_pos (k + N)).ne']
    have hq_bd : ∀ k, ‖q k‖ ≤ ‖w‖ + η := fun k ↦ by
      have htri := norm_add_le w (q k - w)
      rw [add_sub_cancel] at htri; linarith [hq_w k]
    have hineq : ∀ k, ⟪zStar, vSeq (k + N) + r k⟫_ℝ ≤
        γ * (1 / ((k : ℝ) + 1)) * (‖w‖ + η) ^ 2 := fun k ↦ by
      have h1 := hb (z + τ k • q k) (hq_mem k) (by simpa [add_sub_cancel_left] using hq_cone k)
      rw [add_sub_cancel_left, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (hτ_pos k).le, mul_pow] at h1
      have hq_eq : q k = w + t (k + N) • (vSeq (k + N) + r k) := by
        dsimp [r]; rw [smul_add, smul_smul, mul_inv_cancel₀ (ht_pos (k + N)).ne', one_smul]; abel
      have hzw_eq : ⟪zStar, w⟫_ℝ = 0 := hzw
      have hinner_eq : ⟪zStar, q k⟫_ℝ = t (k + N) * ⟪zStar, vSeq (k + N) + r k⟫_ℝ := by
        rw [hq_eq, inner_add_right, hzw_eq, zero_add, real_inner_smul_right]
      have h2 : τ k * t (k + N) * ⟪zStar, vSeq (k + N) + r k⟫_ℝ ≤
          τ k * t (k + N) * (γ * (τ k / t (k + N)) * ‖q k‖ ^ 2) := calc
        τ k * t (k + N) * ⟪zStar, vSeq (k + N) + r k⟫_ℝ = τ k * ⟪zStar, q k⟫_ℝ := by
          rw [hinner_eq]; ring
        _ ≤ γ * (τ k ^ 2 * ‖q k‖ ^ 2) := h1
        _ = τ k * t (k + N) * (γ * (τ k / t (k + N)) * ‖q k‖ ^ 2) := by
          field_simp [(ht_pos (k + N)).ne']
      have h3 : ⟪zStar, vSeq (k + N) + r k⟫_ℝ ≤ γ * (τ k / t (k + N)) * ‖q k‖ ^ 2 :=
        (mul_le_mul_iff_right₀ (mul_pos (hτ_pos k) (ht_pos (k + N)))).mp h2
      have hratio : τ k / t (k + N) ≤ 1 / ((k : ℝ) + 1) :=
        (div_le_iff₀ (ht_pos (k + N))).mpr (by
          simpa [div_eq_mul_inv, mul_comm] using (hτ_lt k).le)
      have hq_sq : ‖q k‖ ^ 2 ≤ (‖w‖ + η) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (q k), hq_bd k]) (hq_bd k)
      exact h3.trans (mul_le_mul (mul_le_mul_of_nonneg_left hratio hγ.le) hq_sq
        (sq_nonneg _) (by positivity))
    have hlhs : Tendsto (fun k ↦ ⟪zStar, vSeq (k + N) + r k⟫_ℝ) atTop (𝓝 ⟪zStar, v⟫_ℝ) := by
      have hvr : Tendsto (fun k ↦ vSeq (k + N) + r k) atTop (𝓝 v) := by
        simpa using (hv_tend.comp (tendsto_add_atTop_nat N)).add hr_lim
      exact ((continuous_const.inner continuous_id).tendsto v).comp hvr
    have hrhs : Tendsto (fun k : ℕ ↦ γ * (1 / ((k : ℝ) + 1)) * (‖w‖ + η) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_inv_nat'.const_mul γ).mul_const ((‖w‖ + η) ^ 2)
    exact le_of_tendsto_of_tendsto' hlhs hrhs hineq

/-- Convex directional proximal normal equality: for closed convex `S` in finite
dimension, `z ∈ S`, and `w ∈ posTangentConeAt S z`,
`dirProximalNormalCone S z w = dirLimitingNormalCone S z w`. -/
theorem dirProximalNormalCone_eq_dirLimitingNormalCone_of_convex {S : Set H} (hS : IsClosed S)
    (hconv : Convex ℝ S) {z w : H} (hz : z ∈ S) (hw : w ∈ posTangentConeAt S z) :
    dirProximalNormalCone S z w = dirLimitingNormalCone S z w := by
  refine Subset.antisymm ?_ ?_
  · exact (dirProximalNormalCone_subset_innerFrechetNormalCone_posTangentConeAt S z w).trans
      ((innerFrechetNormalCone_subset_innerLimitingNormalCone (posTangentConeAt S z) w).trans
        (innerLimitingNormalCone_posTangentConeAt_subset_dirLimitingNormalCone hS z w))
  · rw [dirLimitingNormalCone_eq_innerLimitingNormalCone_inter_of_convex hS hconv hz hw]
    have heq_lim : innerLimitingNormalCone S z = innerProximalNormalCone S z := by
      ext v
      simp only [mem_innerLimitingNormalCone_iff,
        limitingNormalCone_eq_frechetNormalCone_of_convex hconv hz,
        ← mem_innerFrechetNormalCone_iff]
      rw [innerProximalNormalCone_eq_innerFrechetNormalCone_of_convex hconv z]
    rw [heq_lim]
    exact innerProximalNormalCone_inter_orthogonal_subset_dirProximalNormalCone hw

/-- For closed convex `S` in finite dimension, `z ∈ S`, and `w ∈ posTangentConeAt S z`,
`dirProximalNormalCone S z w = innerLimitingNormalCone S z ∩ {zStar | ⟪zStar, w⟫_ℝ = 0}`. -/
theorem dirProximalNormalCone_eq_innerLimitingNormalCone_inter_of_convex {S : Set H}
    (hS : IsClosed S) (hconv : Convex ℝ S) {z w : H} (hz : z ∈ S)
    (hw : w ∈ posTangentConeAt S z) :
    dirProximalNormalCone S z w = innerLimitingNormalCone S z ∩ {zStar | ⟪zStar, w⟫_ℝ = 0} := by
  rw [dirProximalNormalCone_eq_dirLimitingNormalCone_of_convex hS hconv hz hw,
    dirLimitingNormalCone_eq_innerLimitingNormalCone_inter_of_convex hS hconv hz hw]

/-- For closed convex `S` in finite dimension, `z ∈ S`, and `w ∈ posTangentConeAt S z`,
`dirProximalNormalCone S z w = innerLimitingNormalCone (posTangentConeAt S z) w`. -/
theorem dirProximalNormalCone_eq_innerLimitingNormalCone_posTangentConeAt_of_convex {S : Set H}
    (hS : IsClosed S) (hconv : Convex ℝ S) {z w : H} (hz : z ∈ S)
    (hw : w ∈ posTangentConeAt S z) :
    dirProximalNormalCone S z w = innerLimitingNormalCone (posTangentConeAt S z) w := by
  rw [dirProximalNormalCone_eq_dirLimitingNormalCone_of_convex hS hconv hz hw,
    innerLimitingNormalCone_posTangentConeAt_eq_dirLimitingNormalCone_of_convex hS hconv hz hw]

end DirProximalNormalFiniteDim

/-! ### Part 3: Concrete `[Nontrivial]` Separation Witnesses -/

section Witnesses

/-- Directional proximal and prenormal witnesses on `coordAxesSet` at `0` in direction `e₀`, plus
strict separation from `innerProximalNormalCone coordAxesSet 0`. -/
theorem coordAxesSet_dirProximal_witness :
    EuclideanSpace.single 1 (1 : ℝ) ∈
        dirProximalNormalCone coordAxesSet 0 (EuclideanSpace.single 0 1) ∧
      EuclideanSpace.single 1 (1 : ℝ) ∉ innerProximalNormalCone coordAxesSet 0 ∧
      -EuclideanSpace.single 0 (1 : ℝ) ∈
        dirProximalPrenormalCone coordAxesSet 0 (EuclideanSpace.single 0 1) ∧
      -EuclideanSpace.single 0 (1 : ℝ) ∉
        dirProximalNormalCone coordAxesSet 0 (EuclideanSpace.single 0 1) ∧
      EuclideanSpace.single 0 (1 : ℝ) ∉
        dirProximalPrenormalCone coordAxesSet 0 (EuclideanSpace.single 0 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_tan : e₀ ∈ posTangentConeAt coordAxesSet 0 := by
    rw [mem_posTangentConeAt_iff_exists_seq_pos]
    exact ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun _ ↦ e₀, inv_nat_pos', tendsto_inv_nat',
      tendsto_const_nhds, fun _ ↦ Or.inr (by simp [e₀])⟩
  have he₁_prox : e₁ ∈ dirProximalNormalCone coordAxesSet 0 e₀ := by
    refine ⟨⟨zero_mem_coordAxesSet, he₀_tan, 1, zero_lt_one, 1 / 2, by norm_num, 1,
      zero_lt_one, fun z' hz' hdir ↦ ?_⟩,
      by simp [e₀, e₁, EuclideanSpace.inner_single_left]⟩
    have hz'1 : z' 1 = 0 := by
      rcases mem_coordAxesSet_iff.mp hz' with hz0 | hz1
      · have hcone := hdir.2; rw [sub_zero] at hcone
        have hzero : z' = (z' 1) • e₁ := by ext i; fin_cases i <;> simp [hz0, e₁]
        have he₀_norm : ‖e₀‖ = 1 :=
          (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
        have he₁_norm : ‖e₁‖ = 1 :=
          (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1
        have hz'_norm : ‖z'‖ = |z' 1| := by
          conv_lhs => rw [hzero, norm_smul, Real.norm_eq_abs, he₁_norm, mul_one]
        have hdiff_norm : ‖‖e₀‖ • z' - ‖z'‖ • e₀‖ = Real.sqrt 2 * |z' 1| := by
          have hvec : ‖e₀‖ • z' - ‖z'‖ • e₀ = (-|z' 1|) • e₀ + (z' 1) • e₁ := by
            rw [he₀_norm, one_smul, hz'_norm]; ext i; fin_cases i <;> simp [hz0, e₀, e₁]
          have hsq_eq : ‖(-|z' 1|) • e₀ + (z' 1) • e₁‖ ^ 2 = 2 * |z' 1| ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, e₀, e₁, sq_abs]; ring
          rw [hvec, ← Real.sqrt_sq (norm_nonneg _), hsq_eq, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq_eq_abs, abs_abs]
        rw [hdiff_norm, he₀_norm, mul_one, hz'_norm] at hcone
        have hsq2 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
        exact abs_eq_zero.mp (by nlinarith [abs_nonneg (z' 1)])
      · exact hz1
    have hinner : ⟪e₁, z' - 0⟫_ℝ = 0 := by
      rw [sub_zero, EuclideanSpace.inner_single_left]; simp [hz'1]
    rw [hinner]; positivity
  have he₁_not_cl_prox : e₁ ∉ innerProximalNormalCone coordAxesSet 0 := by
    rintro ⟨_, γ, hγ, hb⟩
    let t : ℝ := 1 / (2 * (γ + 1)); have ht_pos : 0 < t := by positivity
    have h1 := hb (t • e₁) (Or.inl (by simp [e₁]))
    have he₁_norm : ‖e₁‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1
    rw [sub_zero, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
      he₁_norm, mul_one, show ⟪e₁, e₁⟫_ℝ = 1 by simp [e₁], mul_one] at h1
    have h2 : 1 ≤ γ * t := by nlinarith
    have h3 : γ * t < 1 := calc
      γ * t = (1 / 2 : ℝ) * (γ / (γ + 1)) := by dsimp [t]; field_simp
      _ < (1 / 2 : ℝ) * 1 := by
        gcongr; exact (div_lt_one (by positivity : 0 < γ + 1)).mpr (by linarith)
      _ < 1 := by norm_num
    linarith
  have hneg_pre : -e₀ ∈ dirProximalPrenormalCone coordAxesSet 0 e₀ :=
    lt_inner_zero_subset_dirProximalPrenormalCone zero_mem_coordAxesSet he₀_tan (by
      change ⟪-e₀, e₀⟫_ℝ < 0; simp [e₀, inner_neg_left])
  have hneg_not : -e₀ ∉ dirProximalNormalCone coordAxesSet 0 e₀ := fun h ↦ by
    have h0 : ⟪-e₀, e₀⟫_ℝ = 0 := h.2; simp [e₀, inner_neg_left] at h0
  have he₀_not_pre : e₀ ∉ dirProximalPrenormalCone coordAxesSet 0 e₀ := fun h ↦ by
    have hle : ⟪e₀, e₀⟫_ℝ ≤ 0 := dirProximalPrenormalCone_subset_inner_nonpos coordAxesSet 0 e₀ h
    simp [e₀] at hle; linarith
  exact ⟨he₁_prox, he₁_not_cl_prox, hneg_pre, hneg_not, he₀_not_pre⟩

/-- Strict separation witness between `dirProximalNormalCone` and
`innerFrechetNormalCone (posTangentConeAt cuspCurveSet 0) e₀`. -/
theorem neg_single_one_sep_innerFrechet_posTangentConeAt_dirProximal_cuspCurveSet :
    -EuclideanSpace.single 1 (1 : ℝ) ∈
        innerFrechetNormalCone (posTangentConeAt cuspCurveSet 0) (EuclideanSpace.single 0 1) ∧
      -EuclideanSpace.single 1 (1 : ℝ) ∉
        dirProximalNormalCone cuspCurveSet 0 (EuclideanSpace.single 0 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_tan : e₀ ∈ posTangentConeAt cuspCurveSet 0 := by
    rw [mem_posTangentConeAt_iff_exists_seq_pos]
    refine ⟨fun k ↦ 1 / ((k : ℝ) + 1),
      fun k ↦ e₀ + (-Real.sqrt (1 / ((k : ℝ) + 1))) • e₁, inv_nat_pos', tendsto_inv_nat', ?_,
      fun k ↦ ?_⟩
    · have hsqrt : Tendsto (fun k : ℕ ↦ -Real.sqrt (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_inv_nat'.sqrt).neg
      simpa using tendsto_const_nhds.add (hsqrt.smul_const e₁)
    · let t : ℝ := 1 / ((k : ℝ) + 1)
      have h0 : (0 + t • (e₀ + (-Real.sqrt t) • e₁)) 0 = t := by simp [e₀, e₁]
      have h1 : (0 + t • (e₀ + (-Real.sqrt t) • e₁)) 1 = -(t * Real.sqrt t) := by simp [e₀, e₁]
      refine ⟨?_, ?_, ?_⟩
      · rw [h0]; positivity
      · rw [h1, neg_nonpos]; positivity
      · rw [h0, h1, neg_sq, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have htan_y1 : ∀ y ∈ posTangentConeAt cuspCurveSet 0, y 1 = 0 := fun y hy ↦ by
    obtain ⟨t, wSeq, ht_pos, ht0, hw_tend, hmem⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp hy
    have heq : ∀ k, (wSeq k 1) ^ 2 = t k * (wSeq k 0) ^ 3 := fun k ↦ by
      have h3 := (mem_cuspCurveSet_iff.mp (hmem k)).2.2
      simp only [zero_add, PiLp.smul_apply, smul_eq_mul] at h3
      have hmul : (t k) ^ 2 * (wSeq k 1) ^ 2 = (t k) ^ 2 * (t k * (wSeq k 0) ^ 3) := by
        calc (t k) ^ 2 * (wSeq k 1) ^ 2 = (t k * wSeq k 1) ^ 2 := by ring
          _ = (t k * wSeq k 0) ^ 3 := h3
          _ = (t k) ^ 2 * (t k * (wSeq k 0) ^ 3) := by ring
      exact mul_left_cancel₀ (pow_ne_zero 2 (ht_pos k).ne') hmul
    have h0 : Tendsto (fun k ↦ (wSeq k 1) ^ 2) atTop (𝓝 ((y 1) ^ 2)) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousAt.tendsto.comp hw_tend).pow 2
    have h1 : Tendsto (fun k ↦ t k * (wSeq k 0) ^ 3) atTop (𝓝 (0 * (y 0) ^ 3)) :=
      ht0.mul (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto.comp
        hw_tend).pow 3)
    rw [zero_mul] at h1
    exact sq_eq_zero_iff.mp
      (tendsto_nhds_unique h0 (h1.congr' (Eventually.of_forall fun k ↦ (heq k).symm)))
  have hfr : -e₁ ∈ innerFrechetNormalCone (posTangentConeAt cuspCurveSet 0) e₀ := by
    rw [mem_innerFrechetNormalCone_iff_exists_pos]
    refine ⟨he₀_tan, fun ε _ ↦ ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩⟩
    have hy1 := htan_y1 y hy
    have hinner : ⟪-e₁, y - e₀⟫_ℝ = 0 := by
      rw [inner_neg_left, EuclideanSpace.inner_single_left]; simp [e₀, hy1]
    rw [hinner]; positivity
  have hnot_prox : -e₁ ∉ dirProximalNormalCone cuspCurveSet 0 e₀ := by
    rintro ⟨⟨_, _, δ, hδ, ρ, hρ, γ, hγ, hb⟩, _⟩
    let t : ℝ := min (min (1 / 2) (ρ / 2)) (min (δ / 4) (1 / (4 * (γ + 1))))
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have ht_half : t ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have ht_ρ : t ≤ ρ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have ht_δ : t ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have ht_γ : t ≤ 1 / (4 * (γ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have htsq1 : t ^ 2 ≤ 1 := by nlinarith
    let z' : EuclideanSpace ℝ (Fin 2) := (t ^ 2) • e₀ + (-t ^ 3) • e₁
    have hz'0 : z' 0 = t ^ 2 := by simp [z', e₀, e₁]
    have hz'1 : z' 1 = -t ^ 3 := by simp [z', e₀, e₁]
    have hz'_mem : z' ∈ cuspCurveSet :=
      ⟨hz'0 ▸ sq_nonneg t, hz'1 ▸ neg_nonpos.mpr (pow_nonneg ht_pos.le 3),
        by rw [hz'0, hz'1]; ring⟩
    have hz'_sq : ‖z'‖ ^ 2 = t ^ 4 + t ^ 6 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, hz'0, hz'1]; ring
    have hz'_lo : t ^ 2 ≤ ‖z'‖ := le_of_sq_le_sq
      (by rw [hz'_sq]; linarith [pow_nonneg ht_pos.le 6]) (norm_nonneg z')
    have hz'_hi : ‖z'‖ ≤ t ^ 2 + t ^ 4 / 2 := le_of_sq_le_sq
      (by rw [hz'_sq]; nlinarith [pow_nonneg ht_pos.le 8]) (by positivity)
    have hnorm_lt : ‖z'‖ < δ := by
      have h1 : ‖z'‖ ^ 2 ≤ (2 * t) ^ 2 := by
        have h2 : t ^ 4 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
        have h3 : t ^ 6 ≤ t ^ 2 := by nlinarith [pow_nonneg ht_pos.le 4]
        rw [hz'_sq]; nlinarith [sq_nonneg t]
      have h2 : ‖z'‖ ≤ 2 * t := le_of_sq_le_sq h1 (by positivity)
      linarith
    have he₀_norm : ‖e₀‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
    have hcone : ‖‖e₀‖ • z' - ‖z'‖ • e₀‖ ≤ ρ * ‖z'‖ * ‖e₀‖ := by
      have hdiff_sq : ‖‖e₀‖ • z' - ‖z'‖ • e₀‖ ^ 2 = (t ^ 2 - ‖z'‖) ^ 2 + t ^ 6 := by
        rw [he₀_norm, one_smul, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, hz'0, hz'1, e₀]; ring
      have hdiff_le : (t ^ 2 - ‖z'‖) ^ 2 ≤ (t ^ 4 / 2) ^ 2 := by
        have h1 : ‖z'‖ - t ^ 2 ≤ t ^ 4 / 2 := by linarith
        have h2 : -(t ^ 4 / 2) ≤ t ^ 2 - ‖z'‖ := by linarith
        have h3 : t ^ 2 - ‖z'‖ ≤ t ^ 4 / 2 := by linarith [pow_nonneg ht_pos.le 4]
        nlinarith [sq_nonneg (t ^ 2 - ‖z'‖), sq_nonneg (t ^ 4 / 2)]
      have hbound : ‖‖e₀‖ • z' - ‖z'‖ • e₀‖ ^ 2 ≤ (2 * t ^ 3) ^ 2 := by
        rw [hdiff_sq]
        have h4 : (t ^ 4 / 2) ^ 2 ≤ t ^ 6 := by nlinarith [pow_nonneg ht_pos.le 6]
        nlinarith [pow_nonneg ht_pos.le 6]
      have hle2 : ‖‖e₀‖ • z' - ‖z'‖ • e₀‖ ≤ 2 * t ^ 3 := le_of_sq_le_sq hbound (by positivity)
      calc ‖‖e₀‖ • z' - ‖z'‖ • e₀‖ ≤ 2 * t ^ 3 := hle2
        _ = (2 * t) * t ^ 2 := by ring
        _ ≤ ρ * t ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)
        _ ≤ ρ * ‖z'‖ := mul_le_mul_of_nonneg_left hz'_lo hρ.le
        _ = ρ * ‖z'‖ * ‖e₀‖ := by rw [he₀_norm, mul_one]
    have hprox := hb z' hz'_mem (by simpa [sub_zero] using And.intro hnorm_lt hcone)
    have hinner : ⟪-e₁, z' - 0⟫_ℝ = t ^ 3 := by
      rw [sub_zero, inner_neg_left, EuclideanSpace.inner_single_left]; simp [hz'1]
    rw [hinner, sub_zero, hz'_sq] at hprox
    have hdiv : 1 ≤ γ * (t + t ^ 3) := by nlinarith [pow_pos ht_pos 3]
    have hpow : t ^ 3 ≤ t := by nlinarith [sq_nonneg t]
    have hlt : γ * (t + t ^ 3) < 1 := by
      calc γ * (t + t ^ 3) ≤ γ * (2 * t) := mul_le_mul_of_nonneg_left (by linarith) hγ.le
        _ ≤ γ * (2 * (1 / (4 * (γ + 1)))) := by gcongr
        _ = (1 / 2 : ℝ) * (γ / (γ + 1)) := by field_simp; ring
        _ < (1 / 2 : ℝ) * 1 :=
            mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) (by norm_num)
        _ < 1 := by norm_num
    linarith
  exact ⟨hfr, hnot_prox⟩

end Witnesses

end VariationalAnalysis
