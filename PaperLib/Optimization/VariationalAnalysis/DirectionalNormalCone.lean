module

public import PaperLib.Optimization.VariationalAnalysis.DirectionalTangentCone

/-!
# Directional Limiting and Clarke Normal Cones

Directional limiting and Clarke normal cones in real inner product spaces (with directional
neighborhoods and directional proximal normal cones in
`PaperLib.Optimization.VariationalAnalysis.DirectionalProximalNormal`):

1. **Directional limiting and Clarke normal cones**: `dirLimitingNormalCone`, `dirClarkeNormalCone`,
   outer semicontinuity in direction, zero-direction equality, positive scaling, and translation /
   lineality invariance.
2. **Tangent-cone comparison, convex case, and polarity**: tangent-cone limiting normal
   inclusion (`innerLimitingNormalCone (posTangentConeAt S z) w ⊆ dirLimitingNormalCone S z w`),
   closed convex exactness, directional tangent–normal polarity (with the sharp
   `w ∈ posTangentConeAt S z` guard on bipolarity), and orthogonal-span / lineality polarity.
3. **Nontrivial witnesses**: `EuclideanSpace ℝ (Fin 2)` and `ℝ` witnesses on `coordAxesSet` and
   `Set.Iic 0`, including directional bipolar failure outside `posTangentConeAt`.

## Main declarations

- `VariationalAnalysis.dirLimitingNormalCone`, `VariationalAnalysis.dirClarkeNormalCone`,
  `VariationalAnalysis.dirLimitingNormalCone_zero_eq_innerLimitingNormalCone`,
  `VariationalAnalysis.mem_dirLimitingNormalCone_of_tendsto`,
  `VariationalAnalysis.innerLimitingNormalCone_posTangentConeAt_subset_dirLimitingNormalCone`,
  `VariationalAnalysis.dirLimitingNormalCone_eq_innerLimitingNormalCone_inter_of_convex`,
  `VariationalAnalysis.polarCone_dirLimitingNormalCone_eq_dirClarkeTangentCone`,
  `VariationalAnalysis.polarCone_dirClarkeNormalCone_eq_dirClarkeTangentCone`,
  `VariationalAnalysis.polarCone_dirClarkeTangentCone_eq_dirClarkeNormalCone`,
  `VariationalAnalysis.polarCone_span_dirLimitingNormalCone_eq_linealitySpace_dirClarkeTangentCone`,
  `VariationalAnalysis.linealitySpace_dirClarkeTangentCone_le_posTangentConeAt`.

## References

* Matúš Benko, Helmut Gfrerer, Jane J. Ye, Jin Zhang, Jinchuan Zhou, *Second-Order Optimality
  Conditions for General Nonconvex Optimization Problems and Variational Analysis of Disjunctive
  Systems*, arXiv:2203.10015 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace

namespace VariationalAnalysis

private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma exists_seq_pos_tendsto_zero_add_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {z : H} {zSeq : ℕ → H} (hz : Tendsto zSeq atTop (𝓝 z)) :
    ∃ (t : ℕ → ℝ) (wSeq : ℕ → H), (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 (0 : ℝ)) ∧
      Tendsto wSeq atTop (𝓝 (0 : H)) ∧ ∀ k, z + t k • wSeq k = zSeq k := by
  let t : ℕ → ℝ := fun k ↦ max (1 / ((k : ℝ) + 1)) (Real.sqrt ‖zSeq k - z‖)
  let wSeq : ℕ → H := fun k ↦ (t k)⁻¹ • (zSeq k - z)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ lt_max_of_lt_left (inv_nat_pos k)
  have hsqrt : Tendsto (fun k ↦ Real.sqrt ‖zSeq k - z‖) atTop (𝓝 (0 : ℝ)) := by
    simpa using ((hz.sub_const z).norm).sqrt
  refine ⟨t, wSeq, ht_pos, by simpa [t, one_div] using tendsto_inv_nat.max hsqrt, ?_,
    fun k ↦ by simp [wSeq, smul_smul, mul_inv_cancel₀ (ht_pos k).ne']⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsqrt
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le)]
  rcases eq_or_lt_of_le (norm_nonneg (zSeq k - z)) with h0 | hpos
  · rw [← h0, mul_zero]; exact Real.sqrt_nonneg _
  · have hs_pos : 0 < Real.sqrt ‖zSeq k - z‖ := Real.sqrt_pos.mpr hpos
    calc (t k)⁻¹ * ‖zSeq k - z‖
        ≤ (Real.sqrt ‖zSeq k - z‖)⁻¹ * ‖zSeq k - z‖ := mul_le_mul_of_nonneg_right
          ((inv_le_inv₀ (ht_pos k) hs_pos).mpr (le_max_right _ _)) (norm_nonneg _)
      _ = Real.sqrt ‖zSeq k - z‖ := by rw [← div_eq_inv_mul, Real.div_sqrt]

/-! ### Part 1: Directional Limiting and Clarke Normal Cones -/

section DirectionalNormals

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The directional limiting (Mordukhovich) normal cone `N_S(z; w)` to `S` at `z` in direction
`w`, empty outside `S`. -/
def dirLimitingNormalCone (S : Set H) (z w : H) : Set H :=
  {zStar | z ∈ S ∧ ∃ (t : ℕ → ℝ) (wSeq zStarSeq : ℕ → H),
    (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 (0 : ℝ)) ∧ Tendsto wSeq atTop (𝓝 w) ∧
      Tendsto zStarSeq atTop (𝓝 zStar) ∧
      ∀ k, zStarSeq k ∈ innerFrechetNormalCone S (z + t k • wSeq k)}

/-- Definitional unfolding of `VariationalAnalysis.dirLimitingNormalCone`. -/
theorem dirLimitingNormalCone_def (S : Set H) (z w : H) : dirLimitingNormalCone S z w =
    {zStar | z ∈ S ∧ ∃ (t : ℕ → ℝ) (wSeq zStarSeq : ℕ → H),
      (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 (0 : ℝ)) ∧ Tendsto wSeq atTop (𝓝 w) ∧
        Tendsto zStarSeq atTop (𝓝 zStar) ∧
        ∀ k, zStarSeq k ∈ innerFrechetNormalCone S (z + t k • wSeq k)} := rfl

/-- Membership characterization for `VariationalAnalysis.dirLimitingNormalCone`. -/
@[simp, grind =] theorem mem_dirLimitingNormalCone_iff {S : Set H} {z w zStar : H} :
    zStar ∈ dirLimitingNormalCone S z w ↔ z ∈ S ∧ ∃ (t : ℕ → ℝ) (wSeq zStarSeq : ℕ → H),
      (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 (0 : ℝ)) ∧ Tendsto wSeq atTop (𝓝 w) ∧
        Tendsto zStarSeq atTop (𝓝 zStar) ∧
        ∀ k, zStarSeq k ∈ innerFrechetNormalCone S (z + t k • wSeq k) := Iff.rfl

/-- The directional Clarke normal cone `N_S^c(z; w) = cl (co N_S(z; w))`. -/
def dirClarkeNormalCone (S : Set H) (z w : H) : Set H :=
  closure (convexHull ℝ (dirLimitingNormalCone S z w))

/-- Definitional unfolding of `VariationalAnalysis.dirClarkeNormalCone`. -/
theorem dirClarkeNormalCone_def (S : Set H) (z w : H) : dirClarkeNormalCone S z w =
    closure (convexHull ℝ (dirLimitingNormalCone S z w)) := rfl

/-- Membership characterization for `VariationalAnalysis.dirClarkeNormalCone`. -/
@[simp, grind =] theorem mem_dirClarkeNormalCone_iff {S : Set H} {z w zStar : H} :
    zStar ∈ dirClarkeNormalCone S z w ↔
      zStar ∈ closure (convexHull ℝ (dirLimitingNormalCone S z w)) := Iff.rfl

/-- Outside `S`, `dirLimitingNormalCone S z w` is empty. -/
theorem dirLimitingNormalCone_of_notMem {S : Set H} {z : H} (hz : z ∉ S) (w : H) :
    dirLimitingNormalCone S z w = ∅ := eq_empty_of_forall_notMem fun _ h ↦ hz h.1

/-- Outside `S`, `dirClarkeNormalCone S z w` is empty. -/
theorem dirClarkeNormalCone_of_notMem {S : Set H} {z : H} (hz : z ∉ S) (w : H) :
    dirClarkeNormalCone S z w = ∅ := by rw [dirClarkeNormalCone_def,
  dirLimitingNormalCone_of_notMem hz, convexHull_empty, closure_empty]

/-- When `w ∉ posTangentConeAt S z`, `dirLimitingNormalCone S z w` is empty. -/
theorem dirLimitingNormalCone_of_notMem_posTangentConeAt {S : Set H} {z w : H}
    (hw : w ∉ posTangentConeAt S z) : dirLimitingNormalCone S z w = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, t, wSeq, _, ht_pos, ht0, hw_tend, _, hmem⟩ ↦
    hw (mem_posTangentConeAt_iff_exists_seq_pos.mpr
      ⟨t, wSeq, ht_pos, ht0, hw_tend, fun k ↦ (hmem k).1⟩)

/-- When `w ∉ posTangentConeAt S z`, `dirClarkeNormalCone S z w` is empty. -/
theorem dirClarkeNormalCone_of_notMem_posTangentConeAt {S : Set H} {z w : H}
    (hw : w ∉ posTangentConeAt S z) : dirClarkeNormalCone S z w = ∅ := by
  rw [dirClarkeNormalCone_def, dirLimitingNormalCone_of_notMem_posTangentConeAt hw,
    convexHull_empty, closure_empty]

/-- Every directional limiting normal vector belongs to the directional Clarke normal cone. -/
theorem dirLimitingNormalCone_subset_dirClarkeNormalCone (S : Set H) (z w : H) :
    dirLimitingNormalCone S z w ⊆ dirClarkeNormalCone S z w :=
  (subset_convexHull ℝ _).trans subset_closure

/-- Zero belongs to `dirLimitingNormalCone S z w` iff `z ∈ S` and `w ∈ posTangentConeAt S z`. -/
@[grind =] theorem zero_mem_dirLimitingNormalCone_iff {S : Set H} {z w : H} :
    (0 : H) ∈ dirLimitingNormalCone S z w ↔ z ∈ S ∧ w ∈ posTangentConeAt S z := by
  refine ⟨fun ⟨hz, t, wSeq, _, ht_pos, ht0, hw_tend, _, hmem⟩ ↦ ⟨hz,
    mem_posTangentConeAt_iff_exists_seq_pos.mpr
      ⟨t, wSeq, ht_pos, ht0, hw_tend, fun k ↦ (hmem k).1⟩⟩, fun ⟨hz, hw⟩ ↦ ?_⟩
  obtain ⟨t, wSeq, ht_pos, ht0, hw_tend, hmem⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp hw
  exact ⟨hz, t, wSeq, fun _ ↦ 0, ht_pos, ht0, hw_tend, tendsto_const_nhds,
    fun k ↦ zero_mem_innerFrechetNormalCone_iff.mpr (hmem k)⟩

/-- Zero belongs to `dirClarkeNormalCone S z w` iff `z ∈ S` and `w ∈ posTangentConeAt S z`. -/
@[grind =] theorem zero_mem_dirClarkeNormalCone_iff {S : Set H} {z w : H} :
    (0 : H) ∈ dirClarkeNormalCone S z w ↔ z ∈ S ∧ w ∈ posTangentConeAt S z := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ dirLimitingNormalCone_subset_dirClarkeNormalCone S z w
    (zero_mem_dirLimitingNormalCone_iff.mpr h)⟩
  by_contra hnot; rcases not_and_or.mp hnot with hz | hw
  · rw [dirClarkeNormalCone_of_notMem hz] at h0; exact h0
  · rw [dirClarkeNormalCone_of_notMem_posTangentConeAt hw] at h0; exact h0

/-- Every directional limiting normal vector belongs to `innerLimitingNormalCone S z`. -/
theorem dirLimitingNormalCone_subset_innerLimitingNormalCone (S : Set H) (z w : H) :
    dirLimitingNormalCone S z w ⊆ innerLimitingNormalCone S z := by
  rintro zStar ⟨_, t, wSeq, zStarSeq, _, ht0, hw_tend, hz_tend, hmem⟩
  refine ⟨fun k ↦ z + t k • wSeq k, fun k ↦ innerSL ℝ (zStarSeq k), hmem, ?_,
    ((innerSL ℝ).continuous.tendsto zStar).comp hz_tend⟩
  simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (ht0.smul hw_tend)

/-- In a Hilbert space, when `z ∈ S`,
`innerLimitingNormalCone S z ⊆ dirLimitingNormalCone S z 0`. -/
theorem innerLimitingNormalCone_subset_of_dir [CompleteSpace H] {S : Set H} {z : H} (hz : z ∈ S) :
    innerLimitingNormalCone S z ⊆ dirLimitingNormalCone S z 0 := by
  intro zStar hzStar
  obtain ⟨u, zStarSeq, _, hu, hzStar_tend, hmem⟩ :=
    mem_innerLimitingNormalCone_iff_exists_seq.mp hzStar
  obtain ⟨t, wSeq, ht_pos, ht0, hw0, heq⟩ := exists_seq_pos_tendsto_zero_add_smul hu
  exact ⟨hz, t, wSeq, zStarSeq, ht_pos, ht0, hw0, hzStar_tend, fun k ↦ (heq k).symm ▸ hmem k⟩

/-- Outer semicontinuity of `dirLimitingNormalCone S z` with respect to direction and normal vector.
-/
theorem mem_dirLimitingNormalCone_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {S : Set H}
    {z w zStar : H} {wSeq zStarSeq : ι → H} (hw : Tendsto wSeq l (𝓝 w))
    (hzStar : Tendsto zStarSeq l (𝓝 zStar))
    (hmem : ∀ᶠ i in l, zStarSeq i ∈ dirLimitingNormalCone S z (wSeq i)) :
    zStar ∈ dirLimitingNormalCone S z w := by
  have h1 : ∀ k : ℕ, ∃ i, ‖wSeq i - w‖ < 1 / (2 * ((k : ℝ) + 1)) ∧
      ‖zStarSeq i - zStar‖ < 1 / (2 * ((k : ℝ) + 1)) ∧
      zStarSeq i ∈ dirLimitingNormalCone S z (wSeq i) := fun k ↦ by
    have hr : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) := by positivity
    obtain ⟨i, ⟨hiw, hiz⟩, hm⟩ := (((hw.eventually (Metric.ball_mem_nhds w hr)).and
      (hzStar.eventually (Metric.ball_mem_nhds zStar hr))).and hmem).exists
    exact ⟨i, by simpa [Metric.mem_ball, dist_eq_norm] using hiw,
      by simpa [Metric.mem_ball, dist_eq_norm] using hiz, hm⟩
  have hz : z ∈ S := (h1 0).choose_spec.2.2.1
  have h2 : ∀ k : ℕ, ∃ (t : ℝ) (w' z' : H), 0 < t ∧ t < 1 / ((k : ℝ) + 1) ∧
      ‖w' - w‖ < 1 / ((k : ℝ) + 1) ∧ ‖z' - zStar‖ < 1 / ((k : ℝ) + 1) ∧
      z' ∈ innerFrechetNormalCone S (z + t • w') := fun k ↦ by
    obtain ⟨i, hiw, hiz, _, tSeq, w'Seq, z'Seq, ht_pos, ht0, hw', hz', hm⟩ := h1 k
    have hr1 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := inv_nat_pos k
    have hr2 : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) := by positivity
    obtain ⟨j, ⟨hjt, hjw⟩, hjz⟩ := (((ht0.eventually (Metric.ball_mem_nhds (0 : ℝ) hr1)).and
      (hw'.eventually (Metric.ball_mem_nhds (wSeq i) hr2))).and
      (hz'.eventually (Metric.ball_mem_nhds (zStarSeq i) hr2))).exists
    rw [Real.dist_eq, sub_zero, abs_of_pos (ht_pos j)] at hjt
    rw [dist_eq_norm] at hjw hjz
    have hsum : 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
      rw [← add_div]; field_simp; norm_num
    refine ⟨tSeq j, w'Seq j, z'Seq j, ht_pos j, hjt, ?_, ?_, hm j⟩
    · linarith [show ‖w'Seq j - w‖ ≤ ‖w'Seq j - wSeq i‖ + ‖wSeq i - w‖ by
        simpa [sub_add_sub_cancel] using norm_add_le (w'Seq j - wSeq i) (wSeq i - w)]
    · linarith [show ‖z'Seq j - zStar‖ ≤ ‖z'Seq j - zStarSeq i‖ + ‖zStarSeq i - zStar‖ by
        simpa [sub_add_sub_cancel] using norm_add_le (z'Seq j - zStarSeq i) (zStarSeq i - zStar)]
  choose t w' z' ht_pos ht_lt hw_lt hz_lt hmem' using h2
  exact ⟨hz, t, w', z', ht_pos,
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by rw [Real.norm_of_nonneg (ht_pos k).le]; exact (ht_lt k).le) tendsto_inv_nat,
    tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hw_lt k).le) tendsto_inv_nat,
    tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hz_lt k).le) tendsto_inv_nat,
    hmem'⟩

/-- `dirLimitingNormalCone S z w` is always closed. -/
theorem isClosed_dirLimitingNormalCone (S : Set H) (z w : H) :
    IsClosed (dirLimitingNormalCone S z w) :=
  isSeqClosed_iff_isClosed.mp fun _ _ hmem hlim ↦
    mem_dirLimitingNormalCone_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hmem)

/-- `dirClarkeNormalCone S z w` is always closed. -/
theorem isClosed_dirClarkeNormalCone (S : Set H) (z w : H) :
    IsClosed (dirClarkeNormalCone S z w) := isClosed_closure

/-- `dirClarkeNormalCone S z w` is always convex. -/
theorem convex_dirClarkeNormalCone (S : Set H) (z w : H) :
    Convex ℝ (dirClarkeNormalCone S z w) := (convex_convexHull ℝ _).closure

/-- `dirLimitingNormalCone S z w` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_dirLimitingNormalCone {S : Set H} {z w zStar : H} {c : ℝ} (hc : 0 ≤ c)
    (hzStar : zStar ∈ dirLimitingNormalCone S z w) : c • zStar ∈ dirLimitingNormalCone S z w := by
  rcases hzStar with ⟨hz, t, wSeq, zStarSeq, ht_pos, ht0, hw_tend, hz_tend, hmem⟩
  exact ⟨hz, t, wSeq, fun k ↦ c • zStarSeq k, ht_pos, ht0, hw_tend, hz_tend.const_smul c,
    fun k ↦ smul_mem_innerFrechetNormalCone hc (hmem k)⟩

/-- `dirClarkeNormalCone S z w` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_dirClarkeNormalCone {S : Set H} {z w zStar : H} {c : ℝ} (hc : 0 ≤ c)
    (hzStar : zStar ∈ dirClarkeNormalCone S z w) : c • zStar ∈ dirClarkeNormalCone S z w := by
  let L : H →ₗ[ℝ] H := LinearMap.lsmul ℝ H c
  have himg_ch : (c • ·) '' convexHull ℝ (dirLimitingNormalCone S z w) ⊆
      convexHull ℝ (dirLimitingNormalCone S z w) := by
    change L '' convexHull ℝ (dirLimitingNormalCone S z w) ⊆ _
    rw [L.image_convexHull]
    exact convexHull_mono (by rintro _ ⟨v, hv, rfl⟩; exact smul_mem_dirLimitingNormalCone hc hv)
  exact ((image_closure_subset_closure_image (continuous_const_smul c)).trans
    (closure_mono himg_ch)) ⟨zStar, hzStar, rfl⟩

/-- `dirClarkeNormalCone S z w` is closed under addition. -/
theorem add_mem_dirClarkeNormalCone {S : Set H} {z w u v : H}
    (hu : u ∈ dirClarkeNormalCone S z w) (hv : v ∈ dirClarkeNormalCone S z w) :
    u + v ∈ dirClarkeNormalCone S z w := by
  have hmid : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v ∈ dirClarkeNormalCone S z w :=
    convex_dirClarkeNormalCone S z w hu hv (by norm_num) (by norm_num) (by norm_num)
  simpa [smul_add, smul_smul] using smul_mem_dirClarkeNormalCone (by norm_num : (0 : ℝ) ≤ 2) hmid

/-- In a Hilbert space, for closed `S`,
`dirLimitingNormalCone S z 0 = innerLimitingNormalCone S z`. -/
theorem dirLimitingNormalCone_zero_eq_innerLimitingNormalCone [CompleteSpace H] {S : Set H}
    (hS : IsClosed S) (z : H) : dirLimitingNormalCone S z 0 = innerLimitingNormalCone S z := by
  refine Subset.antisymm (dirLimitingNormalCone_subset_innerLimitingNormalCone S z 0)
    fun zStar h ↦ ?_
  exact innerLimitingNormalCone_subset_of_dir
    (mem_of_isClosed_of_nonempty_limitingNormalCone hS ⟨innerSL ℝ zStar, h⟩) h

/-- Positive scaling invariance of `dirLimitingNormalCone` in the direction argument. -/
theorem dirLimitingNormalCone_smul_of_pos (S : Set H) (z w : H) {c : ℝ} (hc : 0 < c) :
    dirLimitingNormalCone S z (c • w) = dirLimitingNormalCone S z w := by
  have aux : ∀ (a : ℝ) (u : H), 0 < a →
      dirLimitingNormalCone S z u ⊆ dirLimitingNormalCone S z (a • u) := by
    rintro a u ha zStar ⟨hz, t, wSeq, zStarSeq, ht_pos, ht0, hw_tend, hz_tend, hmem⟩
    refine ⟨hz, fun k ↦ a⁻¹ * t k, fun k ↦ a • wSeq k, zStarSeq,
      fun k ↦ mul_pos (inv_pos.mpr ha) (ht_pos k), by simpa using tendsto_const_nhds.mul ht0,
      hw_tend.const_smul a, hz_tend, fun k ↦ ?_⟩
    have heq : z + (a⁻¹ * t k) • (a • wSeq k) = z + t k • wSeq k := by
      rw [smul_smul, mul_comm (a⁻¹ * t k) a, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    exact heq ▸ hmem k
  refine Subset.antisymm ?_ (aux c w hc)
  simpa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using aux c⁻¹ (c • w) (inv_pos.mpr hc)

/-- Positive scaling invariance of `dirClarkeNormalCone` in the direction argument. -/
theorem dirClarkeNormalCone_smul_of_pos (S : Set H) (z w : H) {c : ℝ} (hc : 0 < c) :
    dirClarkeNormalCone S z (c • w) = dirClarkeNormalCone S z w := by
  rw [dirClarkeNormalCone_def, dirLimitingNormalCone_smul_of_pos S z w hc, dirClarkeNormalCone_def]

/-- Translation invariance of `dirLimitingNormalCone`. -/
theorem dirLimitingNormalCone_translate (S : Set H) (z a w : H) :
    dirLimitingNormalCone ((· + a) '' S) (z + a) w = dirLimitingNormalCone S z w := by
  ext zStar; simp only [mem_dirLimitingNormalCone_iff, mem_image]
  constructor
  · rintro ⟨⟨x, hx, hxa⟩, t, wSeq, zStarSeq, ht_pos, ht0, hw_tend, hz_tend, hmem⟩
    refine ⟨add_right_cancel hxa ▸ hx, t, wSeq, zStarSeq, ht_pos, ht0, hw_tend, hz_tend,
      fun k ↦ ?_⟩
    have hk := hmem k
    rwa [show z + a + t k • wSeq k = (z + t k • wSeq k) + a by abel,
      innerFrechetNormalCone_translate] at hk
  · rintro ⟨hz, t, wSeq, zStarSeq, ht_pos, ht0, hw_tend, hz_tend, hmem⟩
    refine ⟨⟨z, hz, rfl⟩, t, wSeq, zStarSeq, ht_pos, ht0, hw_tend, hz_tend, fun k ↦ ?_⟩
    rw [show z + a + t k • wSeq k = (z + t k • wSeq k) + a by abel,
      innerFrechetNormalCone_translate]; exact hmem k

/-- Translation invariance of `dirClarkeNormalCone`. -/
theorem dirClarkeNormalCone_translate (S : Set H) (z a w : H) :
    dirClarkeNormalCone ((· + a) '' S) (z + a) w = dirClarkeNormalCone S z w := by
  rw [dirClarkeNormalCone_def, dirLimitingNormalCone_translate, dirClarkeNormalCone_def]

/-- Shifting by `l ∈ Convex.linealitySpace S` preserves `dirLimitingNormalCone S`. -/
theorem dirLimitingNormalCone_add_mem_linealitySpace {S : Set H} {z l w : H}
    (hl : l ∈ Convex.linealitySpace S) :
    dirLimitingNormalCone S (z + l) w = dirLimitingNormalCone S z w := by
  conv_lhs => rw [← translate_eq_self_of_mem_linealitySpace hl]
  exact dirLimitingNormalCone_translate S z l w

/-- Shifting by `l ∈ Convex.linealitySpace S` preserves `dirClarkeNormalCone S`. -/
theorem dirClarkeNormalCone_add_mem_linealitySpace {S : Set H} {z l w : H}
    (hl : l ∈ Convex.linealitySpace S) :
    dirClarkeNormalCone S (z + l) w = dirClarkeNormalCone S z w := by
  conv_lhs => rw [← translate_eq_self_of_mem_linealitySpace hl]
  exact dirClarkeNormalCone_translate S z l w

end DirectionalNormals

/-! ### Part 2: Tangent-Cone Comparison, Convex Case, and Directional Polarity -/

section PolarityAndComparisonGeneral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every directional Clarke tangent vector lies in the polar cone of `dirLimitingNormalCone`. -/
theorem dirClarkeTangentCone_subset_polarCone_dirLimitingNormalCone (S : Set H) (z w : H) :
    dirClarkeTangentCone S z w ⊆ Metric.polarCone (dirLimitingNormalCone S z w) := by
  intro v hv; rw [Metric.mem_polarCone_iff]
  rintro zStar ⟨_, t, wSeq, zStarSeq, ht_pos, ht0, hw_tend, hz_tend, hmem⟩
  obtain ⟨vSeq, hv_tend, hv_mem⟩ := hv.2 t wSeq ht_pos ht0 hw_tend fun k ↦ (hmem k).1
  rw [real_inner_comm]
  have hcont : Continuous (fun p : H × H ↦ ⟪p.1, p.2⟫_ℝ) := continuous_fst.inner continuous_snd
  exact le_of_tendsto ((hcont.tendsto (zStar, v)).comp (hz_tend.prodMk_nhds hv_tend))
    (Eventually.of_forall fun k ↦
      apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt (hmem k) (hv_mem k))

/-- For convex `S` and `z ∈ S`, `posTangentConeAt S z` is convex. -/
theorem convex_posTangentConeAt_of_convex {S : Set H} (hS : Convex ℝ S) {z : H} (hz : z ∈ S) :
    Convex ℝ (posTangentConeAt S z) := by
  rw [posTangentConeAt_eq_closure_cone_of_convex hS hz]
  refine Convex.closure ?_
  rintro _ ⟨t₁, ht₁, y₁, hy₁, rfl⟩ _ ⟨t₂, ht₂, y₂, hy₂, rfl⟩ a b ha hb hab
  rcases eq_or_lt_of_le (add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)) with h0 | ht_pos
  · have h1 : a * t₁ = 0 := le_antisymm (by linarith [mul_nonneg ha ht₁, mul_nonneg hb ht₂])
      (mul_nonneg ha ht₁)
    have h2 : b * t₂ = 0 := le_antisymm (by linarith [mul_nonneg ha ht₁, mul_nonneg hb ht₂])
      (mul_nonneg hb ht₂)
    exact ⟨0, le_rfl, z, hz, by simp [smul_smul, h1, h2]⟩
  · set t : ℝ := a * t₁ + b * t₂
    have hcomb : a * t₁ / t + b * t₂ / t = 1 := by rw [← add_div, div_self ht_pos.ne']
    refine ⟨t, ht_pos.le, (a * t₁ / t) • y₁ + (b * t₂ / t) • y₂,
      hS hy₁ hy₂ (div_nonneg (mul_nonneg ha ht₁) ht_pos.le)
        (div_nonneg (mul_nonneg hb ht₂) ht_pos.le) hcomb, ?_⟩
    have hlhs : a • (t₁ • (y₁ - z)) + b • (t₂ • (y₂ - z)) =
        (a * t₁) • y₁ + (b * t₂) • y₂ - (a * t₁ + b * t₂) • z := by
      simp only [smul_sub, smul_smul, add_smul]; abel
    have hrhs : t • ((a * t₁ / t) • y₁ + (b * t₂ / t) • y₂ - z) =
        (a * t₁) • y₁ + (b * t₂) • y₂ - (a * t₁ + b * t₂) • z := by
      rw [smul_sub, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ ht_pos.ne',
        mul_div_cancel₀ _ ht_pos.ne']
    exact hlhs.trans hrhs.symm

private lemma innerLimiting_eq_innerFrechet_of_convex {S : Set H} (hS : Convex ℝ S) {z : H}
    (hz : z ∈ S) : innerLimitingNormalCone S z = innerFrechetNormalCone S z := by
  ext v; simp only [mem_innerLimitingNormalCone_iff, mem_innerFrechetNormalCone_iff]
  rw [limitingNormalCone_eq_frechetNormalCone_of_convex hS hz]

private lemma innerFrechetNormalCone_eq_polarCone_posTangentConeAt_of_convex {S : Set H}
    (hS : Convex ℝ S) {z : H} (hz : z ∈ S) :
    innerFrechetNormalCone S z = Metric.polarCone (posTangentConeAt S z) := by
  refine Subset.antisymm (innerFrechetNormalCone_subset_polarCone_posTangentConeAt S z) ?_
  intro zStar hzStar; rw [Metric.mem_polarCone_iff] at hzStar
  rw [mem_innerFrechetNormalCone_iff, mem_frechetNormalCone_iff_of_convex hS hz]
  exact fun y hy ↦ hzStar (y - z) (sub_mem_posTangentConeAt_of_convex hS hz hy)

/-- For convex `S`, `z ∈ S`, and `w ∈ posTangentConeAt S z`,
`innerFrechetNormalCone (posTangentConeAt S z) w = innerLimitingNormalCone S z ∩ {w}ᗮ`. -/
theorem innerFrechetNormalCone_posTangentConeAt_eq_of_convex {S : Set H} (hS : Convex ℝ S)
    {z w : H} (hz : z ∈ S) (hw : w ∈ posTangentConeAt S z) :
    innerFrechetNormalCone (posTangentConeAt S z) w =
      innerLimitingNormalCone S z ∩ {zStar | ⟪zStar, w⟫_ℝ = 0} := by
  have hconv_T : Convex ℝ (posTangentConeAt S z) := convex_posTangentConeAt_of_convex hS hz
  rw [innerLimiting_eq_innerFrechet_of_convex hS hz,
    innerFrechetNormalCone_eq_polarCone_posTangentConeAt_of_convex hS hz]
  ext zStar
  simp only [mem_innerFrechetNormalCone_iff, mem_inter_iff, Metric.mem_polarCone_iff, mem_ofPred_eq]
  rw [mem_frechetNormalCone_iff_of_convex hconv_T hw]
  constructor
  · intro h
    have h0 : ⟪zStar, 0 - w⟫_ℝ ≤ 0 := h 0 (zero_mem_posTangentConeAt_of_mem hz)
    have h2 : ⟪zStar, (2 : ℝ) • w - w⟫_ℝ ≤ 0 :=
      h ((2 : ℝ) • w) (smul_mem_posTangentConeAt hw (by norm_num))
    rw [zero_sub, inner_neg_right] at h0
    rw [show (2 : ℝ) • w - w = w by rw [two_smul, add_sub_cancel_right]] at h2
    refine ⟨fun u hu ↦ ?_, le_antisymm h2 (by linarith)⟩
    have hwu : w + u ∈ posTangentConeAt S z := by
      have hmid := hconv_T (smul_mem_posTangentConeAt hw (by norm_num : (0 : ℝ) ≤ 2))
        (smul_mem_posTangentConeAt hu (by norm_num : (0 : ℝ) ≤ 2))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rwa [smul_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, one_smul] at hmid
    simpa [add_sub_cancel_left] using h (w + u) hwu
  · rintro ⟨hpol, hzw⟩ u hu
    change ⟪zStar, u - w⟫_ℝ ≤ 0; rw [inner_sub_right, hzw, sub_zero]; exact hpol u hu

/-- For convex `S`, `z ∈ S`, and `w ∈ posTangentConeAt S z`,
`innerLimitingNormalCone (posTangentConeAt S z) w = innerLimitingNormalCone S z ∩ {w}ᗮ`. -/
theorem innerLimitingNormalCone_posTangentConeAt_eq_of_convex {S : Set H} (hS : Convex ℝ S)
    {z w : H} (hz : z ∈ S) (hw : w ∈ posTangentConeAt S z) :
    innerLimitingNormalCone (posTangentConeAt S z) w =
      innerLimitingNormalCone S z ∩ {zStar | ⟪zStar, w⟫_ℝ = 0} := by
  rw [innerLimiting_eq_innerFrechet_of_convex (convex_posTangentConeAt_of_convex hS hz) hw,
    innerFrechetNormalCone_posTangentConeAt_eq_of_convex hS hz hw]

/-- For convex `S`, `z ∈ S`, and `w ∈ posTangentConeAt S z`,
`dirLimitingNormalCone S z w ⊆ innerLimitingNormalCone S z ∩ {w}ᗮ`. -/
theorem dirLimitingNormalCone_subset_inner_inter_orthogonal_of_convex {S : Set H} (hS : Convex ℝ S)
    {z w : H} (hz : z ∈ S) (hw : w ∈ posTangentConeAt S z) :
    dirLimitingNormalCone S z w ⊆ innerLimitingNormalCone S z ∩ {zStar | ⟪zStar, w⟫_ℝ = 0} := by
  intro zStar hzStar
  refine ⟨dirLimitingNormalCone_subset_innerLimitingNormalCone S z w hzStar, ?_⟩
  have hle : ⟪zStar, w⟫_ℝ ≤ 0 := apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt
    (innerLimiting_eq_innerFrechet_of_convex hS hz ▸
      dirLimitingNormalCone_subset_innerLimitingNormalCone S z w hzStar) hw
  have hge : 0 ≤ ⟪zStar, w⟫_ℝ := by
    rcases hzStar with ⟨_, t, wSeq, zStarSeq, ht_pos, _, hw_tend, hz_tend, hmem⟩
    have hnonneg : ∀ k, 0 ≤ ⟪zStarSeq k, wSeq k⟫_ℝ := fun k ↦ by
      have hk := (mem_frechetNormalCone_iff_of_convex hS (hmem k).1).mp (hmem k) z hz
      rw [show z - (z + t k • wSeq k) = (-t k) • wSeq k by rw [neg_smul]; abel,
        innerSL_apply_apply, real_inner_smul_right] at hk
      exact nonneg_of_mul_nonneg_right (by linarith) (ht_pos k)
    have hcont : Continuous (fun p : H × H ↦ ⟪p.1, p.2⟫_ℝ) := continuous_fst.inner continuous_snd
    exact ge_of_tendsto ((hcont.tendsto (zStar, w)).comp (hz_tend.prodMk_nhds hw_tend))
      (Eventually.of_forall hnonneg)
  exact le_antisymm hle hge

end PolarityAndComparisonGeneral

section PolarityAndComparisonFiniteDim

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma exists_seq_mem_innerProximalNormalCone_of_mem_innerFrechetNormalCone {K : Set H}
    (hK : IsClosed K) {u zStar : H} (hz : zStar ∈ innerFrechetNormalCone K u) :
    ∃ (pSeq vSeq : ℕ → H), Tendsto pSeq atTop (𝓝 u) ∧ Tendsto vSeq atTop (𝓝 zStar) ∧
      ∀ k, vSeq k ∈ innerProximalNormalCone K (pSeq k) := by
  have hu : u ∈ K := hz.1
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  choose p hpK hp_dist using fun k : ℕ ↦ hK.exists_infDist_eq_dist ⟨u, hu⟩ (u + t k • zStar)
  have hmin : ∀ k (y : H), y ∈ K → ‖u + t k • zStar - p k‖ ≤ ‖u + t k • zStar - y‖ :=
    fun k y hy ↦ by
      rw [← dist_eq_norm, ← hp_dist k, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hy
  let v : ℕ → H := fun k ↦ (t k)⁻¹ • (u + t k • zStar - p k)
  have hsq_le : ∀ k, ‖p k - u‖ ^ 2 ≤ 2 * t k * ⟪zStar, p k - u⟫_ℝ := fun k ↦ by
    have hnn : -‖u + t k • zStar - u‖ ≤ ‖u + t k • zStar - p k‖ := by
      linarith [norm_nonneg (u + t k • zStar - p k), norm_nonneg (u + t k • zStar - u)]
    have hsq := sq_le_sq' hnn (hmin k u hu)
    rw [show u + t k • zStar - p k = t k • zStar - (p k - u) by abel,
      add_sub_cancel_left, norm_sub_sq_real, real_inner_smul_left] at hsq
    linarith
  have hp_bd_aux : ∀ k {C : ℝ}, 0 ≤ C → ‖p k - u‖ ^ 2 ≤ C * ‖p k - u‖ → ‖p k - u‖ ≤ C := by
    intro k C hC hsq
    by_cases hp0 : ‖p k - u‖ = 0
    · rw [hp0]; exact hC
    · exact le_of_mul_le_mul_right (by rwa [← sq]) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp0))
  have hp_bd : ∀ k, ‖p k - u‖ ≤ 2 * t k * ‖zStar‖ := fun k ↦
    hp_bd_aux k (by positivity) <| (hsq_le k).trans <| by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left (real_inner_le_norm zStar (p k - u))
        (by positivity : 0 ≤ 2 * t k)
  have hp_lim : Tendsto p atTop (𝓝 u) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) hp_bd
      (by simpa [t, one_div] using (tendsto_inv_nat.const_mul 2).mul_const ‖zStar‖)
  refine ⟨p, v, hp_lim, ?_, fun k ↦ smul_mem_innerProximalNormalCone
    (inv_pos.mpr (inv_nat_pos k)).le
    (sub_mem_innerProximalNormalCone_of_isMinOn_norm (hpK k) (hmin k))⟩
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ :=
    (mem_innerFrechetNormalCone_iff_exists_pos.mp hz).2 (ε / 4) (by positivity)
  obtain ⟨K, hK_ev⟩ := (hp_lim.eventually (Metric.ball_mem_nhds u hδ)).exists_forall_of_atTop
  refine ⟨K, fun k hk ↦ ?_⟩
  have hinner := hball (p k) (hpK k) (by simpa [Metric.mem_ball, dist_eq_norm] using hK_ev k hk)
  have hpv : ‖p k - u‖ ≤ t k * (ε / 2) := hp_bd_aux k (by positivity) <|
    (hsq_le k).trans <| by nlinarith [hinner, inv_nat_pos k]
  have hv_sub : v k - zStar = -((t k)⁻¹ • (p k - u)) := by
    dsimp [v]; rw [show u + t k • zStar - p k = t k • zStar - (p k - u) by abel, smul_sub,
      smul_smul, inv_mul_cancel₀ (inv_nat_pos k).ne', one_smul]; abel
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hv_sub, norm_neg, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (inv_nat_pos k).le)]
  calc (t k)⁻¹ * ‖p k - u‖ ≤ (t k)⁻¹ * (t k * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hpv (inv_nonneg.mpr (inv_nat_pos k).le)
    _ = ε / 2 := by rw [← mul_assoc, inv_mul_cancel₀ (inv_nat_pos k).ne', one_mul]
    _ < ε := half_lt_self hε

private lemma innerProximalNormalCone_posTangentConeAt_subset_dirLimitingNormalCone {S : Set H}
    (hS : IsClosed S) {z p : H} (hz : z ∈ S) :
    innerProximalNormalCone (posTangentConeAt S z) p ⊆ dirLimitingNormalCone S z p := by
  intro v hv
  obtain ⟨hp_tan, γ, hγ, hb⟩ := mem_innerProximalNormalCone_iff.mp hv
  let s : ℝ := 1 / (4 * γ); have hs_pos : 0 < s := by dsimp [s]; positivity
  have hquad : ∀ y ∈ posTangentConeAt S z,
      ‖s • v‖ ^ 2 + (1 / 2 : ℝ) * ‖y - p‖ ^ 2 ≤ ‖(p + s • v) - y‖ ^ 2 := fun y hy ↦ by
    rw [show (p + s • v) - y = s • v - (y - p) by abel, norm_sub_sq_real (s • v) (y - p),
      real_inner_smul_left]
    have h1 := mul_le_mul_of_nonneg_left (hb y hy) (by positivity : 0 ≤ 2 * s)
    have h2 : 2 * s * γ = 1 / 2 := by dsimp [s]; field_simp [hγ.ne']; norm_num
    have h3 : 2 * (s * ⟪v, y - p⟫_ℝ) ≤ 1 / 2 * ‖y - p‖ ^ 2 := by
      rw [← mul_assoc]; exact h1.trans_eq (by rw [← mul_assoc, h2])
    linarith
  obtain ⟨τ, pSeq, hτ_pos, hτ0, hp_tend, hmem_S⟩ :=
    mem_posTangentConeAt_iff_exists_seq_pos.mp hp_tan
  obtain ⟨N, hN⟩ := (hp_tend.eventually (Metric.ball_mem_nhds p zero_lt_one)).exists_forall_of_atTop
  let τ' : ℕ → ℝ := fun k ↦ τ (k + N); let p' : ℕ → H := fun k ↦ pSeq (k + N)
  choose q hqS hq_dist using
    fun k : ℕ ↦ hS.exists_infDist_eq_dist ⟨z, hz⟩ (z + τ' k • (p + s • v))
  let y : ℕ → H := fun k ↦ (τ' k)⁻¹ • (q k - z)
  have hle_p : ∀ k, ‖(p + s • v) - y k‖ ≤ ‖(p + s • v) - p' k‖ := fun k ↦ by
    have hmin : ‖z + τ' k • (p + s • v) - q k‖ ≤
        ‖z + τ' k • (p + s • v) - (z + τ' k • p' k)‖ := by
      rw [← dist_eq_norm, ← hq_dist k, ← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem (hmem_S (k + N))
    have hτk_pos : 0 < τ' k := hτ_pos (k + N)
    have h1 : z + τ' k • (p + s • v) - q k = τ' k • ((p + s • v) - y k) := by
      dsimp [y]; rw [smul_sub, smul_smul, mul_inv_cancel₀ hτk_pos.ne', one_smul]; abel
    have h2 : z + τ' k • (p + s • v) - (z + τ' k • p' k) = τ' k • ((p + s • v) - p' k) := by
      rw [smul_sub]; abel
    rwa [h1, h2, norm_smul, norm_smul, Real.norm_of_nonneg hτk_pos.le,
      mul_le_mul_iff_right₀ hτk_pos] at hmin
  have hy_ball : ∀ k, y k ∈ Metric.closedBall (p + s • v) (‖s • v‖ + 1) := fun k ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    have hp_close : ‖p' k - p‖ < 1 := by
      simpa [p', Metric.mem_ball, dist_eq_norm] using hN (k + N) (Nat.le_add_left N k)
    calc ‖(p + s • v) - y k‖ ≤ ‖(p + s • v) - p' k‖ := hle_p k
      _ = ‖s • v - (p' k - p)‖ := by congr 1; abel
      _ ≤ ‖s • v‖ + ‖p' k - p‖ := norm_sub_le _ _
      _ ≤ ‖s • v‖ + 1 := by linarith
  obtain ⟨y₀, _, φ, hφ, hy_lim⟩ :=
    (isCompact_closedBall (p + s • v) (‖s • v‖ + 1)).tendsto_subseq hy_ball
  have hy₀_tan : y₀ ∈ posTangentConeAt S z := by
    refine mem_posTangentConeAt_iff_exists_seq_pos.mpr ⟨fun k ↦ τ' (φ k), fun k ↦ y (φ k),
      fun k ↦ hτ_pos (φ k + N), (hτ0.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop,
      hy_lim, fun k ↦ ?_⟩
    have heq : z + τ' (φ k) • y (φ k) = q (φ k) := by
      dsimp [y]; rw [smul_smul, mul_inv_cancel₀ (hτ_pos (φ k + N)).ne', one_smul, add_sub_cancel]
    exact heq ▸ hqS (φ k)
  have hy₀_eq : y₀ = p := by
    have hlim_r : Tendsto (fun k ↦ ‖(p + s • v) - p' (φ k)‖) atTop (𝓝 ‖s • v‖) := by
      simpa [add_sub_cancel_left] using ((tendsto_const_nhds (x := p + s • v)).sub
        ((hp_tend.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop)).norm
    have hy₀_le : ‖(p + s • v) - y₀‖ ≤ ‖s • v‖ := le_of_tendsto_of_tendsto'
      (((tendsto_const_nhds (x := p + s • v)).sub hy_lim).norm) hlim_r fun k ↦ hle_p (φ k)
    have hsq1 : ‖(p + s • v) - y₀‖ ^ 2 ≤ ‖s • v‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg ((p + s • v) - y₀), norm_nonneg (s • v)]) hy₀_le
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [hquad y₀ hy₀_tan]) (sq_nonneg _))))
  rw [hy₀_eq] at hy_lim
  refine ⟨hz, fun k ↦ τ' (φ k), fun k ↦ y (φ k), fun k ↦ s⁻¹ • ((p + s • v) - y (φ k)),
    fun k ↦ hτ_pos (φ k + N), (hτ0.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop,
    hy_lim, by simpa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs_pos.ne'] using
      (((tendsto_const_nhds (x := p + s • v)).sub hy_lim).const_smul s⁻¹), fun k ↦ ?_⟩
  have hq_eq : z + τ' (φ k) • y (φ k) = q (φ k) := by
    dsimp [y]; rw [smul_smul, mul_inv_cancel₀ (hτ_pos (φ k + N)).ne', one_smul, add_sub_cancel]
  have hscaled := smul_mem_innerFrechetNormalCone
    (inv_pos.mpr (mul_pos (hτ_pos (φ k + N)) hs_pos)).le
    (innerProximalNormalCone_subset_innerFrechetNormalCone S (q (φ k))
      (sub_mem_innerProximalNormalCone_of_isMinOn_norm (hqS (φ k)) fun r hr ↦ by
        rw [← dist_eq_norm, ← hq_dist (φ k), ← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem hr))
  have heq : (τ' (φ k) * s)⁻¹ • (z + τ' (φ k) • (p + s • v) - q (φ k)) =
      s⁻¹ • ((p + s • v) - y (φ k)) := by
    rw [← hq_eq, show z + τ' (φ k) • (p + s • v) - (z + τ' (φ k) • y (φ k)) =
      τ' (φ k) • ((p + s • v) - y (φ k)) by rw [smul_sub]; abel, smul_smul]
    congr 1; dsimp [τ']
    rw [mul_inv, mul_comm (τ (φ k + N))⁻¹ s⁻¹, mul_assoc,
      inv_mul_cancel₀ (hτ_pos (φ k + N)).ne', mul_one]
  dsimp only; rw [hq_eq, ← heq]; exact hscaled

/-- Tangent-cone normal inclusion: in finite dimension, for closed `S`,
`innerLimitingNormalCone (posTangentConeAt S z) w ⊆ dirLimitingNormalCone S z w`. -/
theorem innerLimitingNormalCone_posTangentConeAt_subset_dirLimitingNormalCone {S : Set H}
    (hS : IsClosed S) (z w : H) :
    innerLimitingNormalCone (posTangentConeAt S z) w ⊆ dirLimitingNormalCone S z w := by
  by_cases hz : z ∈ S
  · have hfr : ∀ u : H,
        innerFrechetNormalCone (posTangentConeAt S z) u ⊆ dirLimitingNormalCone S z u := by
      intro u zStar hzStar
      obtain ⟨pSeq, vSeq, hp, hv, hmem⟩ :=
        exists_seq_mem_innerProximalNormalCone_of_mem_innerFrechetNormalCone
          (isClosed_posTangentConeAt S z) hzStar
      exact mem_dirLimitingNormalCone_of_tendsto hp hv (Eventually.of_forall fun k ↦
        innerProximalNormalCone_posTangentConeAt_subset_dirLimitingNormalCone hS hz (hmem k))
    intro zStar hzStar
    obtain ⟨uSeq, zStarSeq, _, hu, hz_tend, hmem⟩ :=
      mem_innerLimitingNormalCone_iff_exists_seq.mp hzStar
    exact mem_dirLimitingNormalCone_of_tendsto hu hz_tend
      (Eventually.of_forall fun k ↦ hfr (uSeq k) (hmem k))
  · have htan_empty : posTangentConeAt S z = ∅ := eq_empty_of_forall_notMem fun v hv ↦ hz
      (hS.closure_eq ▸ mem_closure_of_nonempty_tangentConeAt ⟨v, hv⟩)
    rw [htan_empty]; rintro zStar hzStar
    obtain ⟨_, _, h, _, _⟩ := mem_innerLimitingNormalCone_iff_exists_seq.mp hzStar
    exact False.elim (h 0)

/-- Convex directional normal cone identity: for closed convex `S`, `z ∈ S`, and
`w ∈ posTangentConeAt S z`,
`dirLimitingNormalCone S z w = innerLimitingNormalCone S z ∩ {zStar | ⟪zStar, w⟫_ℝ = 0}`. -/
theorem dirLimitingNormalCone_eq_innerLimitingNormalCone_inter_of_convex {S : Set H}
    (hS : IsClosed S) (hconv : Convex ℝ S) {z w : H} (hz : z ∈ S)
    (hw : w ∈ posTangentConeAt S z) :
    dirLimitingNormalCone S z w = innerLimitingNormalCone S z ∩ {zStar | ⟪zStar, w⟫_ℝ = 0} :=
  Subset.antisymm (dirLimitingNormalCone_subset_inner_inter_orthogonal_of_convex hconv hz hw)
    (by rw [← innerLimitingNormalCone_posTangentConeAt_eq_of_convex hconv hz hw]
        exact innerLimitingNormalCone_posTangentConeAt_subset_dirLimitingNormalCone hS z w)

/-- For closed convex `S`, `z ∈ S`, and `w ∈ posTangentConeAt S z`, the directional Clarke and
limiting normal cones coincide. -/
theorem dirClarkeNormalCone_eq_dirLimitingNormalCone_of_convex {S : Set H} (hS : IsClosed S)
    (hconv : Convex ℝ S) {z w : H} (hz : z ∈ S) (hw : w ∈ posTangentConeAt S z) :
    dirClarkeNormalCone S z w = dirLimitingNormalCone S z w := by
  have hcv : Convex ℝ (dirLimitingNormalCone S z w) := by
    rw [dirLimitingNormalCone_eq_innerLimitingNormalCone_inter_of_convex hS hconv hz hw]
    have hcv_lim : Convex ℝ (innerLimitingNormalCone S z) := fun x hx y hy a b ha hb hab ↦ by
      simp only [mem_innerLimitingNormalCone_iff,
        limitingNormalCone_eq_frechetNormalCone_of_convex hconv hz] at hx hy ⊢
      rw [map_add, map_smul, map_smul]; exact convex_frechetNormalCone S z hx hy ha hb hab
    exact hcv_lim.inter fun u hu v hv a b _ _ _ ↦ by
      change ⟪a • u + b • v, w⟫_ℝ = 0
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hu, hv]; simp
  rw [dirClarkeNormalCone_def, hcv.convexHull_eq, (isClosed_dirLimitingNormalCone S z w).closure_eq]

/-- For closed convex `S`, `z ∈ S`, and `w ∈ posTangentConeAt S z`,
`innerFrechetNormalCone (posTangentConeAt S z) w = dirLimitingNormalCone S z w`. -/
theorem innerFrechetNormalCone_posTangentConeAt_eq_dirLimitingNormalCone_of_convex {S : Set H}
    (hS : IsClosed S) (hconv : Convex ℝ S) {z w : H} (hz : z ∈ S) (hw : w ∈ posTangentConeAt S z) :
    innerFrechetNormalCone (posTangentConeAt S z) w = dirLimitingNormalCone S z w := by
  rw [innerFrechetNormalCone_posTangentConeAt_eq_of_convex hconv hz hw,
    dirLimitingNormalCone_eq_innerLimitingNormalCone_inter_of_convex hS hconv hz hw]

/-- For closed convex `S`, `z ∈ S`, and `w ∈ posTangentConeAt S z`,
`innerLimitingNormalCone (posTangentConeAt S z) w = dirLimitingNormalCone S z w`. -/
theorem innerLimitingNormalCone_posTangentConeAt_eq_dirLimitingNormalCone_of_convex {S : Set H}
    (hS : IsClosed S) (hconv : Convex ℝ S) {z w : H} (hz : z ∈ S) (hw : w ∈ posTangentConeAt S z) :
    innerLimitingNormalCone (posTangentConeAt S z) w = dirLimitingNormalCone S z w := by
  rw [innerLimitingNormalCone_posTangentConeAt_eq_of_convex hconv hz hw,
    dirLimitingNormalCone_eq_innerLimitingNormalCone_inter_of_convex hS hconv hz hw]

/-- Directional limiting normal polarity: for closed `S` in finite dimension and `z ∈ S`,
`Metric.polarCone (dirLimitingNormalCone S z w) = dirClarkeTangentCone S z w`. -/
theorem polarCone_dirLimitingNormalCone_eq_dirClarkeTangentCone {S : Set H} (hS : IsClosed S)
    {z : H} (hz : z ∈ S) (w : H) :
    Metric.polarCone (dirLimitingNormalCone S z w) = dirClarkeTangentCone S z w := by
  refine Subset.antisymm ?_ (dirClarkeTangentCone_subset_polarCone_dirLimitingNormalCone S z w)
  by_cases hw : w ∈ posTangentConeAt S z
  · intro v hv; rw [Metric.mem_polarCone_iff] at hv
    by_contra hv_not; rw [mem_dirClarkeTangentCone_iff_exists_pos] at hv_not; push Not at hv_not
    obtain ⟨ε, hε, hfail⟩ := hv_not hz
    choose t ht_mem wSeq hw_lt hmem_S hfar using
      fun k : ℕ ↦ hfail (1 / ((k : ℝ) + 1)) (inv_nat_pos k)
    have hinf_step : ∀ k : ℕ, ∃ s ∈ Ioo 0 (t k / ((k : ℝ) + 1)),
        (ε / 2) * s ≤ Metric.infDist (z + t k • wSeq k + s • v) S := fun k ↦ by
      by_contra! hall
      let sSeq : ℕ → ℝ := fun j ↦ (t k / ((k : ℝ) + 2)) / ((j : ℝ) + 1)
      have hs_pos : ∀ j, 0 < sSeq j := fun j ↦ by have ht_k := (ht_mem k).1; positivity
      have hs_lt : ∀ j, sSeq j < t k / ((k : ℝ) + 1) := fun j ↦
        (div_le_self (by have ht_k := (ht_mem k).1; positivity) (by linarith)).trans_lt
          (div_lt_div_of_pos_left (ht_mem k).1 (by positivity) (by linarith))
      choose y hyS hy_close using fun j : ℕ ↦
        (Metric.infDist_lt_iff ⟨z, hz⟩).mp (hall (sSeq j) ⟨hs_pos j, hs_lt j⟩)
      let v' : ℕ → H := fun j ↦ (sSeq j)⁻¹ • (y j - (z + t k • wSeq k))
      have hv'_ball : ∀ j, v' j ∈ Metric.closedBall v (ε / 2) := fun j ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have heq : (sSeq j)⁻¹ • (y j - (z + t k • wSeq k + sSeq j • v)) = v' j - v := by
          dsimp [v']; rw [← sub_sub, smul_sub, smul_smul, inv_mul_cancel₀ (hs_pos j).ne', one_smul]
        rw [← heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hs_pos j).le), norm_sub_rev,
          ← dist_eq_norm]
        calc (sSeq j)⁻¹ * dist (z + t k • wSeq k + sSeq j • v) (y j)
            ≤ (sSeq j)⁻¹ * ((ε / 2) * sSeq j) :=
              mul_le_mul_of_nonneg_left (hy_close j).le (inv_nonneg.mpr (hs_pos j).le)
          _ = ε / 2 := by field_simp [(hs_pos j).ne']
      obtain ⟨v₀, hv₀_ball, ψ, hψ, hv'_lim⟩ :=
        (isCompact_closedBall v (ε / 2)).tendsto_subseq hv'_ball
      have hv₀_tan : v₀ ∈ posTangentConeAt S (z + t k • wSeq k) := by
        refine mem_posTangentConeAt_iff_exists_seq_pos.mpr ⟨fun j ↦ sSeq (ψ j),
          fun j ↦ v' (ψ j), fun j ↦ hs_pos (ψ j), ?_, hv'_lim, fun j ↦ ?_⟩
        · have h0 := (tendsto_inv_nat.const_mul (t k / ((k : ℝ) + 2))).comp hψ.tendsto_atTop
          rw [mul_zero] at h0; exact h0.congr fun j ↦ by dsimp [sSeq]; ring
        · have heq : (z + t k • wSeq k) + sSeq (ψ j) • v' (ψ j) = y (ψ j) := by
            dsimp [v']; rw [smul_smul, mul_inv_cancel₀ (hs_pos (ψ j)).ne', one_smul, add_sub_cancel]
          exact heq ▸ hyS (ψ j)
      have hge := hfar k v₀ hv₀_tan; rw [Metric.mem_closedBall, dist_eq_norm] at hv₀_ball; linarith
    choose s hs_mem hs_inf using hinf_step
    choose p _ η hη hp_dist hη_norm hη_inner using fun k : ℕ ↦
      exists_mem_innerFrechetNormalCone_of_infDist_add_smul_ge hS (hmem_S k) (hs_mem k).1
        (half_pos hε) (hs_inf k)
    let w' : ℕ → H := fun k ↦ wSeq k + (t k)⁻¹ • (p k - (z + t k • wSeq k))
    obtain ⟨η₀, _, φ, hφ, hη_lim⟩ := (isCompact_closedBall (0 : H) 2).tendsto_subseq
      fun k ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hη_norm k
    have hw'_lim : Tendsto (fun k ↦ w' (φ k)) atTop (𝓝 w) := by
      have hw_seq_lim : Tendsto wSeq atTop (𝓝 w) := tendsto_iff_norm_sub_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hw_lt k).le) tendsto_inv_nat
      have hdiff_lim : Tendsto (fun k ↦ (t k)⁻¹ • (p k - (z + t k • wSeq k))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          (by simpa [one_div] using tendsto_inv_nat.const_mul (2 * (‖v‖ + 1)))
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_mem k).1.le)]
        have hdiv : s k / t k ≤ 1 / ((k : ℝ) + 1) := by
          rw [div_le_iff₀ (ht_mem k).1]; simpa [div_eq_mul_inv, mul_comm] using (hs_mem k).2.le
        calc (t k)⁻¹ * ‖p k - (z + t k • wSeq k)‖
            ≤ (t k)⁻¹ * (2 * s k * (‖v‖ + 1)) :=
              mul_le_mul_of_nonneg_left (hp_dist k) (inv_nonneg.mpr (ht_mem k).1.le)
          _ = 2 * (‖v‖ + 1) * (s k / t k) := by ring
          _ ≤ 2 * (‖v‖ + 1) * ((k : ℝ) + 1)⁻¹ := by gcongr; simpa [one_div] using hdiv
      exact (by simpa [w'] using hw_seq_lim.add hdiff_lim : Tendsto w' atTop (𝓝 w)).comp
        hφ.tendsto_atTop
    have hη₀_mem : η₀ ∈ dirLimitingNormalCone S z w := ⟨hz, fun k ↦ t (φ k), fun k ↦ w' (φ k),
      fun k ↦ η (φ k), fun k ↦ (ht_mem (φ k)).1,
      (tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ by rw [Real.norm_of_nonneg (ht_mem k).1.le]; exact (ht_mem k).2.le)
        tendsto_inv_nat).comp hφ.tendsto_atTop, hw'_lim, hη_lim, fun k ↦ by
      have heq : z + t (φ k) • w' (φ k) = p (φ k) := by
        dsimp [w']; rw [smul_add, smul_smul, mul_inv_cancel₀ (ht_mem (φ k)).1.ne', one_smul]; abel
      exact heq ▸ hη (φ k)⟩
    have hlim_inner : ε / 4 ≤ ⟪η₀, v⟫_ℝ := ge_of_tendsto
      ((continuous_id.inner continuous_const).tendsto η₀ |>.comp hη_lim)
      (Eventually.of_forall fun k ↦ by
        change ε / 4 ≤ ⟪η (φ k), v⟫_ℝ; linarith [hη_inner (φ k)])
    have hpol := hv η₀ hη₀_mem; rw [real_inner_comm] at hpol; linarith
  · rw [dirClarkeTangentCone_of_notMem_posTangentConeAt hz hw]; exact subset_univ _

/-- Directional Clarke normal polarity: for closed `S` in finite dimension and `z ∈ S`,
`Metric.polarCone (dirClarkeNormalCone S z w) = dirClarkeTangentCone S z w`. -/
theorem polarCone_dirClarkeNormalCone_eq_dirClarkeTangentCone {S : Set H} (hS : IsClosed S)
    {z : H} (hz : z ∈ S) (w : H) :
    Metric.polarCone (dirClarkeNormalCone S z w) = dirClarkeTangentCone S z w := by
  rw [dirClarkeNormalCone_def, polarCone_closure_convexHull,
    polarCone_dirLimitingNormalCone_eq_dirClarkeTangentCone hS hz w]

/-- Directional Clarke tangent bipolarity: for closed `S` in finite dimension, `z ∈ S`,
and `w ∈ posTangentConeAt S z`,
`Metric.polarCone (dirClarkeTangentCone S z w) = dirClarkeNormalCone S z w`. -/
theorem polarCone_dirClarkeTangentCone_eq_dirClarkeNormalCone {S : Set H} (hS : IsClosed S)
    {z w : H} (hz : z ∈ S) (hw : w ∈ posTangentConeAt S z) :
    Metric.polarCone (dirClarkeTangentCone S z w) = dirClarkeNormalCone S z w := by
  rw [← polarCone_dirClarkeNormalCone_eq_dirClarkeTangentCone hS hz w]
  exact polarCone_polarCone_of_isClosed_convex_cone
    ⟨0, zero_mem_dirClarkeNormalCone_iff.mpr ⟨hz, hw⟩⟩ (isClosed_dirClarkeNormalCone S z w)
    (convex_dirClarkeNormalCone S z w) fun _ hc _ hx ↦ smul_mem_dirClarkeNormalCone hc hx

/-- `Submodule.span ℝ (dirClarkeNormalCone S z w) = Submodule.span ℝ (dirLimitingNormalCone S z w)`
in finite dimension. -/
theorem span_dirClarkeNormalCone_eq_span_dirLimitingNormalCone (S : Set H) (z w : H) :
    Submodule.span ℝ (dirClarkeNormalCone S z w) =
      Submodule.span ℝ (dirLimitingNormalCone S z w) := by
  refine le_antisymm ?_
    (Submodule.span_mono (dirLimitingNormalCone_subset_dirClarkeNormalCone S z w))
  rw [Submodule.span_le]
  exact (Submodule.span ℝ (dirLimitingNormalCone S z w)).isClosed_of_finiteDimensional
    |>.closure_subset_iff.mpr (convexHull_min Submodule.subset_span
      (Submodule.span ℝ (dirLimitingNormalCone S z w)).convex)

/-- Orthogonal-span polarity for directional limiting normals: polar of `span
(dirLimitingNormalCone S z w)` equals `Convex.linealitySpace (dirClarkeTangentCone S z w)`. -/
theorem polarCone_span_dirLimitingNormalCone_eq_linealitySpace_dirClarkeTangentCone {S : Set H}
    (hS : IsClosed S) {z : H} (hz : z ∈ S) (w : H) :
    Metric.polarCone (Submodule.span ℝ (dirLimitingNormalCone S z w) : Set H) =
      (Convex.linealitySpace (dirClarkeTangentCone S z w) : Set H) := by
  rw [Metric.polarCone_submodule, ← linealitySpace_polarCone_eq_orthogonal_span,
    polarCone_dirLimitingNormalCone_eq_dirClarkeTangentCone hS hz w]

/-- Orthogonal-span polarity for directional Clarke normals: polar of `span (dirClarkeNormalCone
S z w)` equals `Convex.linealitySpace (dirClarkeTangentCone S z w)`. -/
theorem polarCone_span_dirClarkeNormalCone_eq_linealitySpace_dirClarkeTangentCone {S : Set H}
    (hS : IsClosed S) {z : H} (hz : z ∈ S) (w : H) :
    Metric.polarCone (Submodule.span ℝ (dirClarkeNormalCone S z w) : Set H) =
      (Convex.linealitySpace (dirClarkeTangentCone S z w) : Set H) := by
  rw [span_dirClarkeNormalCone_eq_span_dirLimitingNormalCone,
    polarCone_span_dirLimitingNormalCone_eq_linealitySpace_dirClarkeTangentCone hS hz w]

/-- Directional Clarke lineality inclusion:
`linealitySpace (dirClarkeTangentCone S z w) ≤ linealitySpace (T_{T_S(z)}(w))`. -/
theorem linealitySpace_dirClarkeTangentCone_le_posTangentConeAt {S : Set H} (hS : IsClosed S)
    {z : H} (hz : z ∈ S) (w : H) : Convex.linealitySpace (dirClarkeTangentCone S z w) ≤
      Convex.linealitySpace (posTangentConeAt (posTangentConeAt S z) w) := by
  rw [← add_subset_iff_le_linealitySpace]
  have hsub : (Convex.linealitySpace (dirClarkeTangentCone S z w) : Set H) ⊆
      dirClarkeTangentCone S z w := fun l hl ↦ by
    simpa using (Convex.mem_linealitySpace_iff_forall.mp hl) 0
      (zero_mem_dirClarkeTangentCone_iff.mpr hz) 1
  exact (Set.add_subset_add_left hsub).trans
    (posTangentConeAt_posTangentConeAt_add_dirClarkeTangentCone hS hz w).subset

/-- Set-coercion form of `linealitySpace_dirClarkeTangentCone_le_posTangentConeAt`. -/
theorem coe_linealitySpace_dirClarkeTangentCone_subset_posTangentConeAt {S : Set H}
    (hS : IsClosed S) {z : H} (hz : z ∈ S) (w : H) :
    (Convex.linealitySpace (dirClarkeTangentCone S z w) : Set H) ⊆
      (Convex.linealitySpace (posTangentConeAt (posTangentConeAt S z) w) : Set H) :=
  linealitySpace_dirClarkeTangentCone_le_posTangentConeAt hS hz w

end PolarityAndComparisonFiniteDim

/-! ### Part 3: Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private lemma eucl2_apply_single_zero_eq_zero {S : Set (EuclideanSpace ℝ (Fin 2))}
    {x v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ innerFrechetNormalCone S x)
    (haxis : ∀ t : ℝ, x + t • EuclideanSpace.single 0 1 ∈ S) : v 0 = 0 := by
  have hle : ∀ s : ℝ, s = 1 ∨ s = -1 → s * v 0 ≤ 0 := fun s hs ↦
    le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨δ, hδ, hball⟩ := (mem_innerFrechetNormalCone_iff_exists_pos.mp hv).2 ε hε
      let t : ℝ := δ / 2; have ht_pos : 0 < t := half_pos hδ
      have h_abs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
      let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      have he_norm : ‖e‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
      have hts_norm : ‖(t * s) • e‖ = t := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ht_pos, h_abs_s, mul_one,
          he_norm, mul_one]
      have hineq := hball (x + (t * s) • e) (haxis (t * s))
        (by rw [add_sub_cancel_left, hts_norm]; exact half_lt_self hδ)
      rw [add_sub_cancel_left, hts_norm, real_inner_smul_right,
        EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul,
        mul_assoc, mul_comm ε t, mul_le_mul_iff_right₀ ht_pos] at hineq
      linarith
  linarith [hle 1 (Or.inl rfl), hle (-1) (Or.inr rfl)]

/-- Exact characterization of `dirLimitingNormalCone coordAxesSet 0 (EuclideanSpace.single 0 1)`.
-/
theorem mem_dirLimitingNormalCone_coordAxesSet_zero_single_zero_iff
    {zStar : EuclideanSpace ℝ (Fin 2)} :
    zStar ∈ dirLimitingNormalCone coordAxesSet 0 (EuclideanSpace.single 0 1) ↔ zStar 0 = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  constructor
  · rintro ⟨_, t, wSeq, zStarSeq, ht_pos, _, hw_tend, hz_tend, hmem⟩
    have hev : ∀ᶠ k in atTop, wSeq k 0 > 1 / 2 :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto.comp hw_tend).eventually
        (Ioi_mem_nhds (by simp; norm_num))
    have hzero_ev : ∀ᶠ k in atTop, zStarSeq k 0 = 0 := by
      filter_upwards [hev] with k hk
      have hx0 : (0 + t k • wSeq k) 0 ≠ 0 := by
        simp only [zero_add, PiLp.smul_apply, smul_eq_mul]
        exact (mul_pos (ht_pos k) (by linarith)).ne'
      have hx1 : (0 + t k • wSeq k) 1 = 0 := (mem_coordAxesSet_iff.mp (hmem k).1).resolve_left hx0
      exact eucl2_apply_single_zero_eq_zero (hmem k) fun s ↦ Or.inr (by
        change (0 + t k • wSeq k + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0
        rw [PiLp.add_apply, hx1]; simp)
    exact tendsto_nhds_unique
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto.comp hz_tend)
      (tendsto_const_nhds.congr' (hzero_ev.mono fun _ h ↦ h.symm))
  · intro hz0
    refine ⟨zero_mem_coordAxesSet, fun k ↦ 1 / ((k : ℝ) + 1), fun _ ↦ e₀, fun _ ↦ zStar,
      inv_nat_pos, tendsto_inv_nat, tendsto_const_nhds, tendsto_const_nhds, fun k ↦ ?_⟩
    rw [mem_innerFrechetNormalCone_iff_exists_pos]
    let t : ℝ := 1 / ((k : ℝ) + 1); have ht_pos : 0 < t := inv_nat_pos k
    refine ⟨Or.inr (by simp [e₀]), fun ε _ ↦ ⟨t, ht_pos, fun y hy hnorm ↦ ?_⟩⟩
    have hy0_ne : y 0 ≠ 0 := fun hy0 ↦ by
      have hle : |y 0 - t| ≤ ‖y - (0 + t • e₀)‖ := by
        have hcomp := PiLp.norm_apply_le (p := 2) (y - (0 + t • e₀)) 0
        simpa [e₀, PiLp.sub_apply, Real.norm_eq_abs] using hcomp
      rw [hy0, zero_sub, abs_neg, abs_of_pos ht_pos] at hle; linarith
    have hy1 : y 1 = 0 := (mem_coordAxesSet_iff.mp hy).resolve_left hy0_ne
    have hinner : ⟪zStar, y - (0 + t • e₀)⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [hz0, hy1, e₀]
    rw [hinner]; positivity

/-- Positive directional limiting and Clarke normal witness on `coordAxesSet`. -/
theorem single_one_mem_dirLimitingNormalCone_coordAxesSet :
    EuclideanSpace.single 1 (1 : ℝ) ∈
        dirLimitingNormalCone coordAxesSet 0 (EuclideanSpace.single 0 1) ∧
      EuclideanSpace.single 1 (1 : ℝ) ∈
        dirClarkeNormalCone coordAxesSet 0 (EuclideanSpace.single 0 1) := by
  have hlim : EuclideanSpace.single 1 (1 : ℝ) ∈
      dirLimitingNormalCone coordAxesSet 0 (EuclideanSpace.single 0 1) :=
    mem_dirLimitingNormalCone_coordAxesSet_zero_single_zero_iff.mpr (by simp)
  exact ⟨hlim, dirLimitingNormalCone_subset_dirClarkeNormalCone _ _ _ hlim⟩

/-- Negative directional limiting and Clarke normal witness on `coordAxesSet`. -/
theorem single_zero_notMem_dirClarkeNormalCone_coordAxesSet :
    EuclideanSpace.single 0 (1 : ℝ) ∉
        dirLimitingNormalCone coordAxesSet 0 (EuclideanSpace.single 0 1) ∧
      EuclideanSpace.single 0 (1 : ℝ) ∉
        dirClarkeNormalCone coordAxesSet 0 (EuclideanSpace.single 0 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hsub : dirClarkeNormalCone coordAxesSet 0 e₀ ⊆ {v | v 0 = 0} := by
    have hcl : IsClosed {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0} :=
      isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0) continuous_const
    have hcv : Convex ℝ {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0} := fun u hu v hv a b _ _ _ ↦ by
      change (a • u + b • v) 0 = 0; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [mem_ofPred_eq] at hu hv; rw [hu, hv]; ring
    exact hcl.closure_subset_iff.mpr (convexHull_min
      (fun v hv ↦ mem_dirLimitingNormalCone_coordAxesSet_zero_single_zero_iff.mp hv) hcv)
  have hnot_c : e₀ ∉ dirClarkeNormalCone coordAxesSet 0 e₀ := fun h ↦ by
    have h0 : e₀ 0 = 0 := hsub h; simp [e₀] at h0
  exact ⟨fun h ↦ hnot_c (dirLimitingNormalCone_subset_dirClarkeNormalCone _ _ _ h), hnot_c⟩

/-- Separation between `dirLimitingNormalCone` and `dirClarkeNormalCone` at `(0, 0)` on
`coordAxesSet`. -/
theorem single_zero_add_single_one_sep_dirClarke_dirLimiting_coordAxesSet :
    EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ) ∈
        dirClarkeNormalCone coordAxesSet 0 0 ∧
      EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ) ∉
        dirLimitingNormalCone coordAxesSet 0 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have h0 : (2 : ℝ) • e₀ ∈ dirLimitingNormalCone coordAxesSet 0 0 := by
    rw [dirLimitingNormalCone_zero_eq_innerLimitingNormalCone isClosed_coordAxesSet 0,
      mem_innerLimitingNormalCone_iff]
    exact mem_limitingNormalCone_coordAxesSet_zero_iff.mpr
      (Or.inr (by simp [e₀, EuclideanSpace.inner_single_left]))
  have h1 : (2 : ℝ) • e₁ ∈ dirLimitingNormalCone coordAxesSet 0 0 := by
    rw [dirLimitingNormalCone_zero_eq_innerLimitingNormalCone isClosed_coordAxesSet 0,
      mem_innerLimitingNormalCone_iff]
    exact mem_limitingNormalCone_coordAxesSet_zero_iff.mpr
      (Or.inl (by simp [e₁, EuclideanSpace.inner_single_left]))
  have hcl : e₀ + e₁ ∈ dirClarkeNormalCone coordAxesSet 0 0 := by
    simpa [smul_smul, one_smul] using convex_dirClarkeNormalCone coordAxesSet 0 0
      (dirLimitingNormalCone_subset_dirClarkeNormalCone _ _ _ h0)
      (dirLimitingNormalCone_subset_dirClarkeNormalCone _ _ _ h1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  refine ⟨hcl, fun hmem ↦ ?_⟩
  rw [dirLimitingNormalCone_zero_eq_innerLimitingNormalCone isClosed_coordAxesSet 0,
    mem_innerLimitingNormalCone_iff, mem_limitingNormalCone_coordAxesSet_zero_iff] at hmem
  simp [EuclideanSpace.inner_single_right] at hmem

private lemma polarCone_univ_eq_singleton_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : Metric.polarCone (Set.univ : Set H) = {0} := by
  ext v; simp only [Metric.mem_polarCone_iff, mem_univ, forall_true_left, mem_singleton_iff]
  exact ⟨fun hv ↦ inner_self_eq_zero.mp (le_antisymm (hv v) (real_inner_self_nonneg)),
    fun hv ↦ by simp [hv]⟩

/-- Boundary bipolar counterexample in `ℝ`: at `z = 0 ∈ Set.Iic (0 : ℝ)` and `w = 1 ∉
posTangentConeAt`, `Metric.polarCone (dirClarkeTangentCone (Set.Iic 0) 0 1) = {0} ≠ ∅`. -/
theorem polarCone_dirClarkeTangentCone_ne_dirClarkeNormalCone_Iic_zero :
    Metric.polarCone (dirClarkeTangentCone (Set.Iic (0 : ℝ)) 0 1) = {0} ∧
      dirClarkeNormalCone (Set.Iic (0 : ℝ)) 0 1 = ∅ ∧
      Metric.polarCone (dirClarkeTangentCone (Set.Iic (0 : ℝ)) 0 1) ≠
        dirClarkeNormalCone (Set.Iic (0 : ℝ)) 0 1 := by
  have hw_not : (1 : ℝ) ∉ posTangentConeAt (Set.Iic (0 : ℝ)) 0 := fun h ↦ by
    obtain ⟨t, wSeq, ht_pos, _, hw_tend, hmem⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp h
    have hnonpos : ∀ k, wSeq k ≤ 0 := fun k ↦ by
      have hk : t k * wSeq k ≤ 0 := by simpa [Set.mem_Iic] using hmem k
      nlinarith [ht_pos k]
    linarith [le_of_tendsto hw_tend (Eventually.of_forall hnonpos)]
  exact ⟨dirClarkeTangentCone_of_notMem_posTangentConeAt (Set.mem_Iic.mpr le_rfl) hw_not ▸
    polarCone_univ_eq_singleton_zero, dirClarkeNormalCone_of_notMem_posTangentConeAt hw_not,
    by rw [dirClarkeTangentCone_of_notMem_posTangentConeAt (Set.mem_Iic.mpr le_rfl) hw_not,
      polarCone_univ_eq_singleton_zero, dirClarkeNormalCone_of_notMem_posTangentConeAt hw_not]
       exact (singleton_nonempty 0).ne_empty⟩

/-- Boundary bipolar counterexample in `EuclideanSpace ℝ (Fin 2)`: at `z = 0 ∈ coordAxesSet` and
`w = e₀ + e₁ ∉ posTangentConeAt coordAxesSet 0`,
`Metric.polarCone (dirClarkeTangentCone coordAxesSet 0 w) = {0} ≠ ∅`. -/
theorem polarCone_dirClarkeTangentCone_ne_dirClarkeNormalCone_coordAxesSet :
    let w : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    Metric.polarCone (dirClarkeTangentCone coordAxesSet 0 w) = {0} ∧
      dirClarkeNormalCone coordAxesSet 0 w = ∅ ∧
      Metric.polarCone (dirClarkeTangentCone coordAxesSet 0 w) ≠
        dirClarkeNormalCone coordAxesSet 0 w := by
  intro w
  have hw_not : w ∉ posTangentConeAt coordAxesSet 0 := fun h ↦ by
    obtain ⟨t, wSeq, ht_pos, _, hw_tend, hmem⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp h
    have h0 : Tendsto (fun k ↦ wSeq k 0) atTop (𝓝 1) := by
      have h' : Tendsto (fun k ↦ wSeq k 0) atTop (𝓝 (w 0)) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto.comp hw_tend
      simpa [w] using h'
    have h1 : Tendsto (fun k ↦ wSeq k 1) atTop (𝓝 1) := by
      have h' : Tendsto (fun k ↦ wSeq k 1) atTop (𝓝 (w 1)) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousAt.tendsto.comp hw_tend
      simpa [w] using h'
    obtain ⟨k, hk0, hk1⟩ := ((h0.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      (h1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))).exists
    rcases mem_coordAxesSet_iff.mp (hmem k) with hax0 | hax1
    · simp only [zero_add, PiLp.smul_apply, smul_eq_mul] at hax0
      linarith [mul_pos (ht_pos k) (by linarith : 0 < wSeq k 0)]
    · simp only [zero_add, PiLp.smul_apply, smul_eq_mul] at hax1
      linarith [mul_pos (ht_pos k) (by linarith : 0 < wSeq k 1)]
  exact ⟨dirClarkeTangentCone_of_notMem_posTangentConeAt zero_mem_coordAxesSet hw_not ▸
    polarCone_univ_eq_singleton_zero, dirClarkeNormalCone_of_notMem_posTangentConeAt hw_not,
    by rw [dirClarkeTangentCone_of_notMem_posTangentConeAt zero_mem_coordAxesSet hw_not,
      polarCone_univ_eq_singleton_zero, dirClarkeNormalCone_of_notMem_posTangentConeAt hw_not]
       exact (singleton_nonempty 0).ne_empty⟩

end Witnesses

end VariationalAnalysis
