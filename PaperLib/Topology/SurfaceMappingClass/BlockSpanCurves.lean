module

public import PaperLib.Topology.SurfaceMappingClass.DiskChordGeometry

/-!
# Handle Cuff Curves and Unified Block-Span Curves on `HyperbolicSurface hg`

This module constructs explicit continuous equivariant curves in `ℍ` for all `3g - 3` standard
pants-decomposition cuffs of the closed oriented hyperbolic surface `HyperbolicSurface hg`
(`g ≥ 2`) and establishes their exact disk footprints and disjointness:

1. **Handle cuffs and conjugate handle cuffs**:
   - `handleCuffCurve hg j` (`handleCuff hg j`-equivariant) with single-chord footprint
     `handleCuffFootprint g j = chord[4j + 1/2, 4j + 5/2]`.
   - `disjoint_smul_handleCuffCurve`: simplicity of `handleCuffCurve hg j` under all non-powers of
     `handleCuff hg j`.
   - `handleCuffConjCurve hg j` (`handleCuffConj hg j`-equivariant) and
     `disjoint_handleCuffCurve_handleCuffConjCurve`.
2. **Unified block-span curves**:
   - `blockNeck hg a b hb`: product `handleNeck (b - 1) * ... * handleNeck a`, specializing to
     `handleNeck hg j` (`b = j + 1`) and `prefixNeck hg m hm` (`a = 0, b = m + 1`), plus
     `handleNeck_last_eq_inv_prefixNeck`.
   - `blockSpanCurve hg a b hab hb ε`: continuous `blockNeck`-equivariant curve constructed from
     the long chord `[4a + ε, 4b - ε]` and interior corner chords `[v - ε, v + ε]`.
   - `blockFootprint_nonVertex`, `blockFootprint_pair_mem`, `disjoint_blockFootprint`,
     `disjoint_handleCuffFootprint_blockFootprint`, and `disjoint_handleCuffFootprint`.
-/

public section

noncomputable section

open Filter Metric MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups Pointwise Real

namespace TauCeti.UpperHalfPlane

/-! ### 1. Path Helpers and Handle Cuff Curves -/

section HandleCuffCurves

/-- Continuous `Path` in `ℍ` along the image of `diskSegment p q` under `diskToH hg`. -/
def diskSegmentPath {g : ℕ} (hg : 2 ≤ g) (p q : closedBall (0 : ℂ) 1) :
    Path (diskToH hg p) (diskToH hg q) where
  toFun u := diskToH hg (diskSegment p q u)
  continuous_toFun := (continuous_diskToH hg).comp (continuous_diskSegment p q)
  source' := congrArg (diskToH hg) (diskSegment_zero p q)
  target' := congrArg (diskToH hg) (diskSegment_one p q)

/-- Continuous `Path` in `ℍ` along the image of `diskChord (4 * g) a b` under `diskToH hg`. -/
def diskChordPath {g : ℕ} (hg : 2 ≤ g) (a b : ℝ) :
    Path (diskToH hg (diskBoundaryPt (4 * g) a)) (diskToH hg (diskBoundaryPt (4 * g) b)) where
  toFun u := diskToH hg (diskChord (4 * g) a b u)
  continuous_toFun := (continuous_diskToH hg).comp (continuous_diskChord (4 * g) a b)
  source' := congrArg (diskToH hg) (diskChord_zero (4 * g) a b)
  target' := congrArg (diskToH hg) (diskChord_one (4 * g) a b)

/-- Range of `diskSegmentPath` equals `diskToH hg '' Set.range (diskSegment p q)`. -/
@[simp]
theorem range_diskSegmentPath {g : ℕ} (hg : 2 ≤ g) (p q : closedBall (0 : ℂ) 1) :
    Set.range (diskSegmentPath hg p q) = diskToH hg '' Set.range (diskSegment p q) := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩; exact ⟨diskSegment p q u, mem_range_self u, rfl⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, rfl⟩

/-- Range of `diskChordPath` equals `diskToH hg '' Set.range (diskChord (4 * g) a b)`. -/
@[simp]
theorem range_diskChordPath {g : ℕ} (hg : 2 ≤ g) (a b : ℝ) :
    Set.range (diskChordPath hg a b) = diskToH hg '' Set.range (diskChord (4 * g) a b) := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩; exact ⟨diskChord (4 * g) a b u, mem_range_self u, rfl⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, rfl⟩

/-- Left-translate a `Path x y` in `ℍ` by `γ : PSL(2, ℝ)`. -/
def smulPath (γ : PSL(2, ℝ)) {x y : ℍ} (α : Path x y) : Path (γ • x) (γ • y) where
  toFun u := γ • α u
  continuous_toFun := (continuous_const_smul γ).comp α.continuous
  source' := by simp
  target' := by simp

/-- Pointwise value of `diskSegmentPath`. -/
@[simp]
theorem diskSegmentPath_apply {g : ℕ} (hg : 2 ≤ g) (p q : closedBall (0 : ℂ) 1)
    (u : Icc (0 : ℝ) 1) :
    diskSegmentPath hg p q u = diskToH hg (diskSegment p q u) := by rfl

/-- Pointwise value of `diskChordPath`. -/
@[simp]
theorem diskChordPath_apply {g : ℕ} (hg : 2 ≤ g) (a b : ℝ) (u : Icc (0 : ℝ) 1) :
    diskChordPath hg a b u = diskToH hg (diskChord (4 * g) a b u) := by rfl

/-- Pointwise value of `smulPath`. -/
@[simp]
theorem smulPath_apply (γ : PSL(2, ℝ)) {x y : ℍ} (α : Path x y) (u : Icc (0 : ℝ) 1) :
    smulPath γ α u = γ • α u := by rfl

/-- Range of `smulPath γ α` is `γ • Set.range α`. -/
@[simp]
theorem range_smulPath (γ : PSL(2, ℝ)) {x y : ℍ} (α : Path x y) :
    Set.range (smulPath γ α) = γ • Set.range α := by
  ext z; simp [smulPath, Set.mem_smul_set]

/-- Range of `Path.cast α hx hy` equals `Set.range α`. -/
@[simp]
theorem range_path_cast {X : Type*} [TopologicalSpace X] {x y x' y' : X}
    (α : Path x y) (hx : x' = x) (hy : y' = y) :
    Set.range (α.cast hx hy) = Set.range α := by
  ext z; simp [Path.cast]

/-- Range of `Path.trans α β` is contained in `Set.range α ∪ Set.range β`. -/
theorem range_path_trans_subset {X : Type*} [TopologicalSpace X] {x y z : X}
    (α : Path x y) (β : Path y z) :
    Set.range (α.trans β) ⊆ Set.range α ∪ Set.range β := by
  rintro w ⟨u, rfl⟩
  rw [Path.trans_apply]
  split_ifs
  · exact Or.inl (mem_range_self _)
  · exact Or.inr (mem_range_self _)

/-- Value of `Path.trans α β` at `1 / 2` equals the junction point `y`. -/
theorem path_trans_half {X : Type*} [TopologicalSpace X] {x y z : X}
    (α : Path x y) (β : Path y z) :
    (α.trans β) ⟨1 / 2, by norm_num, by norm_num⟩ = y := by
  rw [Path.trans_apply]
  have hle : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval).val ≤ 1 / 2 := le_rfl
  rw [dite_eq_left hle]
  convert α.target
  norm_num

/-- Fundamental path of handle cuff `j` (`handleCuff hg j`): single chord from `4j + 1/2` to
`4j + 5/2`. -/
def handleCuffPath {g : ℕ} (hg : 2 ≤ g) (j : Fin g) :
    Path (diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 1 / 2)))
      ((handleCuff hg j : PSL(2, ℝ)) •
        diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 1 / 2))) :=
  (diskChordPath hg (4 * (j.val : ℝ) + 1 / 2) (4 * (j.val : ℝ) + 5 / 2)).cast rfl <| by
    have h := surfaceSideGen_smul_diskToH hg ⟨4 * j.val, by omega⟩ ⟨1 / 2, by norm_num, by norm_num⟩
    have hpair : ((commutatorPair g ⟨4 * j.val, by omega⟩ : Fin (4 * g)) : ℝ) =
        4 * (j.val : ℝ) + 2 := by
      simp only [commutatorPair_def]
      have hq : (4 * j.val) / 4 = j.val := by omega
      have hr : (4 * j.val) % 4 = 0 := by omega
      simp only [hq, hr]; push_cast; ring
    have heq : 4 * (j.val : ℝ) + 1 / 2 =
        ((⟨4 * j.val, by omega⟩ : Fin (4 * g)) : ℝ) + ((⟨1 / 2, by norm_num, by norm_num⟩ :
          Icc (0 : ℝ) 1) : ℝ) := by push_cast; ring
    rw [handleCuff_def, heq, h, hpair]
    congr 2; change 4 * (j.val : ℝ) + 2 + (1 - 1 / 2) = _; ring

/-- Continuous `handleCuff hg j`-equivariant curve in `ℍ`. -/
def handleCuffCurve {g : ℕ} (hg : 2 ≤ g) (j : Fin g) : ℝ → ℍ :=
  extendEquivariantPath (handleCuff hg j : PSL(2, ℝ)) (handleCuffPath hg j)

/-- Continuity of `handleCuffCurve hg j`. -/
theorem continuous_handleCuffCurve {g : ℕ} (hg : 2 ≤ g) (j : Fin g) :
    Continuous (handleCuffCurve hg j) :=
  continuous_extendEquivariantPath (handleCuffPath hg j).continuous <|
    ((handleCuffPath hg j).target).trans (congrArg _ (handleCuffPath hg j).source.symm)

/-- Equivariance of `handleCuffCurve hg j`. -/
theorem handleCuffCurve_add_one {g : ℕ} (hg : 2 ≤ g) (j : Fin g) (t : ℝ) :
    handleCuffCurve hg j (t + 1) = (handleCuff hg j : PSL(2, ℝ)) • handleCuffCurve hg j t :=
  extendEquivariantPath_add_one _ _ t

/-- Value of `handleCuffCurve hg j` at `t = 0`. -/
@[simp]
theorem handleCuffCurve_zero {g : ℕ} (hg : 2 ≤ g) (j : Fin g) :
    handleCuffCurve hg j 0 = diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 1 / 2)) :=
  (extendEquivariantPath_of_mem_Ico _ _ (u := ⟨0, le_rfl, zero_le_one⟩) (by norm_num)).trans
    (handleCuffPath hg j).source

/-- Value of `handleCuffCurve hg j` at `t = 1`. -/
@[simp]
theorem handleCuffCurve_one {g : ℕ} (hg : 2 ≤ g) (j : Fin g) :
    handleCuffCurve hg j 1 = diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 5 / 2)) := by
  have h := handleCuffCurve_add_one hg j 0
  rw [zero_add, handleCuffCurve_zero] at h
  have ht := (handleCuffPath hg j).target
  have h1 : (handleCuffPath hg j) ⟨1, zero_le_one, le_rfl⟩ =
      diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 5 / 2)) := by
    change diskToH hg (diskChord (4 * g) _ _ ⟨1, zero_le_one, le_rfl⟩) = _
    rw [diskChord_one]
  exact h.trans (ht.symm.trans h1)

/-- Disk footprint of `handleCuffCurve hg j`: the chord `[4j + 1/2, 4j + 5/2]`. -/
def handleCuffFootprint (g : ℕ) (j : Fin g) : Set (closedBall (0 : ℂ) 1) :=
  Set.range (diskChord (4 * g) (4 * (j.val : ℝ) + 1 / 2) (4 * (j.val : ℝ) + 5 / 2))

/-- Unfolding lemma for `handleCuffFootprint`. -/
theorem handleCuffFootprint_def (g : ℕ) (j : Fin g) :
    handleCuffFootprint g j =
      Set.range (diskChord (4 * g) (4 * (j.val : ℝ) + 1 / 2) (4 * (j.val : ℝ) + 5 / 2)) := by rfl

/-- Every point of `handleCuffCurve hg j` lies in a `⟨handleCuff hg j⟩`-translate of
`diskToH hg '' handleCuffFootprint g j`. -/
theorem handleCuffCurve_mem_zpow_footprint {g : ℕ} (hg : 2 ≤ g) (j : Fin g) (t : ℝ) :
    ∃ (n : ℤ) (x : closedBall (0 : ℂ) 1), x ∈ handleCuffFootprint g j ∧
      handleCuffCurve hg j t = ((handleCuff hg j ^ n : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) •
        diskToH hg x := by
  have hsub := range_extendEquivariantPath_subset (handleCuff hg j : PSL(2, ℝ))
    (handleCuffPath hg j) (mem_range_self t)
  obtain ⟨n, ⟨w, ⟨u, rfl⟩, hw⟩⟩ := mem_iUnion.1 hsub
  refine ⟨n, diskChord (4 * g) (4 * (j.val : ℝ) + 1 / 2) (4 * (j.val : ℝ) + 5 / 2) u,
    mem_range_self u, ?_⟩
  change extendEquivariantPath (handleCuff hg j : PSL(2, ℝ)) (handleCuffPath hg j) t = _
  rw [← hw, Subgroup.coe_zpow]; rfl

/-- Helper: a non-degenerate boundary point `diskBoundaryPt (4 * g) x` with non-integer
`x ∈ (0, 4g)` is never a polygon vertex. -/
private theorem diskBoundaryPt_ne_vertex {g : ℕ} (hg : 2 ≤ g) {x : ℝ}
    (hx0 : 0 ≤ x) (hxN : x < (4 * g : ℕ)) (hnotint : ∀ n : ℕ, x ≠ (n : ℝ))
    (k : Fin (4 * g)) :
    diskBoundaryPt (4 * g) x ≠ Homeomorph.MappingClassGroup.polygonArc (4 * g) k
      ⟨0, le_rfl, zero_le_one⟩ := by
  intro heq
  rw [← diskBoundaryPt_eq_polygonArc] at heq
  have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
  have hkN : (k.val : ℝ) + (0 : ℝ) < (4 * g : ℕ) := by
    have : (k.val : ℝ) < (4 * g : ℕ) := by exact_mod_cast k.isLt
    linarith
  have hxeq := diskBoundaryPt_injective_on (by omega) hx0 hxN (by linarith) hkN heq
  exact hnotint k.val (by linarith)

/-- Helper: any chord `[a, b]` with `0 < a < b < 4g` and non-integer endpoints avoids all
`4g`-gon vertices. -/
private theorem diskChord_ne_vertex {g : ℕ} (hg : 2 ≤ g) {a b : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hbN : b < (4 * g : ℕ))
    (ha_ni : ∀ n : ℕ, a ≠ (n : ℝ)) (hb_ni : ∀ n : ℕ, b ≠ (n : ℝ))
    (u : Icc (0 : ℝ) 1) (k : Fin (4 * g)) :
    diskChord (4 * g) a b u ≠ Homeomorph.MappingClassGroup.polygonArc (4 * g) k
      ⟨0, le_rfl, zero_le_one⟩ := by
  by_cases hu0 : (u : ℝ) = 0
  · have : u = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hu0
    rw [this, diskChord_zero]
    exact diskBoundaryPt_ne_vertex hg ha0.le (lt_trans hab hbN) ha_ni k
  · by_cases hu1 : (u : ℝ) = 1
    · have : u = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext hu1
      rw [this, diskChord_one]
      exact diskBoundaryPt_ne_vertex hg (le_trans ha0.le hab.le) hbN hb_ni k
    · have hball : (diskChord (4 * g) a b u : ℂ) ∈ ball (0 : ℂ) 1 :=
        diskChord_mem_ball
          (fun h ↦ hab.ne (diskBoundaryPt_injective_on (by omega) ha0.le (lt_trans hab hbN)
            (le_trans ha0.le hab.le) hbN h))
          (lt_of_le_of_ne u.property.1 (Ne.symm hu0)) (lt_of_le_of_ne u.property.2 hu1)
      intro heq
      rw [heq, mem_ball_zero_iff, Homeomorph.MappingClassGroup.polygonArc_val] at hball
      change ‖Complex.exp (2 * ↑Real.pi * Complex.I * (↑↑k + ↑(0 : ℝ)) / ↑(4 * g : ℕ))‖ < 1
        at hball
      rw [show (2 * (Real.pi : ℂ) * Complex.I * (↑↑k + ↑(0 : ℝ)) / ↑(4 * g : ℕ)) =
          (((2 * Real.pi * ((k : ℝ) + 0) / (4 * g : ℕ)) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I] at hball
      linarith

/-- `handleCuffFootprint g j` contains no `4g`-gon vertex. -/
theorem handleCuffFootprint_nonVertex {g : ℕ} (hg : 2 ≤ g) (j : Fin g) :
    ∀ x ∈ handleCuffFootprint g j, ∀ k : Fin (4 * g),
      x ≠ Homeomorph.MappingClassGroup.polygonArc (4 * g) k ⟨0, le_rfl, zero_le_one⟩ := by
  rintro _ ⟨u, rfl⟩ k
  have hjN : 4 * (j.val : ℝ) + 5 / 2 < (4 * g : ℕ) := by
    have : (j.val : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast j.isLt
    push_cast; linarith
  refine diskChord_ne_vertex hg (by positivity) (by linarith) hjN
    (fun n h ↦ ?_) (fun n h ↦ ?_) u k
  · have h2 : (2 : ℝ) * (4 * (j.val : ℝ) + 1 / 2) = 2 * (n : ℝ) := congrArg (2 * ·) h
    have hint : 8 * j.val + 1 = 2 * n := by
      have : ((8 * j.val + 1 : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  · have h2 : (2 : ℝ) * (4 * (j.val : ℝ) + 5 / 2) = 2 * (n : ℝ) := congrArg (2 * ·) h
    have hint : 8 * j.val + 5 = 2 * n := by
      have : ((8 * j.val + 5 : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega

/-- `handleCuffFootprint g j` is invariant under `diskBoundaryPair g`. -/
theorem handleCuffFootprint_pair_mem {g : ℕ} (hg : 2 ≤ g) (j : Fin g) :
    ∀ x ∈ handleCuffFootprint g j, diskBoundaryPair g x ∈ handleCuffFootprint g j := by
  rintro _ ⟨u, rfl⟩
  by_cases hu0 : (u : ℝ) = 0
  · have hu : u = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hu0
    rw [hu, diskChord_zero]
    have ha : diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 1 / 2) =
        Homeomorph.MappingClassGroup.polygonArc (4 * g) ⟨4 * j.val, by omega⟩
          ⟨1 / 2, by norm_num, by norm_num⟩ := by
      rw [← diskBoundaryPt_eq_polygonArc]; congr 1; push_cast; ring
    rw [ha, diskBoundaryPair_polygonArc hg _ (by norm_num) (by norm_num)]
    refine ⟨⟨1, zero_le_one, le_rfl⟩, ?_⟩
    rw [diskChord_one, ← diskBoundaryPt_eq_polygonArc, Homeomorph.MappingClassGroup.flipUnit_val]
    congr 1
    simp only [commutatorPair_def]
    have hq : (4 * j.val) / 4 = j.val := by omega
    have hr : (4 * j.val) % 4 = 0 := by omega
    simp only [hq, hr]; push_cast; ring
  · by_cases hu1 : (u : ℝ) = 1
    · have hu : u = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext hu1
      rw [hu, diskChord_one]
      have hb : diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 5 / 2) =
          Homeomorph.MappingClassGroup.polygonArc (4 * g) ⟨4 * j.val + 2, by omega⟩
            ⟨1 / 2, by norm_num, by norm_num⟩ := by
        rw [← diskBoundaryPt_eq_polygonArc]; congr 1; push_cast; ring
      rw [hb, diskBoundaryPair_polygonArc hg _ (by norm_num) (by norm_num)]
      refine ⟨⟨0, le_rfl, zero_le_one⟩, ?_⟩
      rw [diskChord_zero, ← diskBoundaryPt_eq_polygonArc, Homeomorph.MappingClassGroup.flipUnit_val]
      congr 1
      simp only [commutatorPair_def]
      have hq : (4 * j.val + 2) / 4 = j.val := by omega
      have hr : (4 * j.val + 2) % 4 = 2 := by omega
      simp only [hq, hr]; push_cast; ring
    · have hball : (diskChord (4 * g) (4 * (j.val : ℝ) + 1 / 2) (4 * (j.val : ℝ) + 5 / 2) u : ℂ) ∈
          ball (0 : ℂ) 1 := by
        have hjN : 4 * (j.val : ℝ) + 5 / 2 < (4 * g : ℕ) := by
          have : (j.val : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast j.isLt
          push_cast; linarith
        exact diskChord_mem_ball
          (fun h ↦ by
            have := diskBoundaryPt_injective_on (by omega) (by positivity) (by linarith)
              (by positivity) hjN h
            linarith)
          (lt_of_le_of_ne u.property.1 (Ne.symm hu0)) (lt_of_le_of_ne u.property.2 hu1)
      rw [diskBoundaryPair_of_mem_ball hball]
      exact mem_range_self u

/-- **Simplicity of handle cuff `j`**: every `γ ∈ Γ_g` outside `⟨handleCuff hg j⟩` moves
`handleCuffCurve hg j` completely off itself. -/
theorem disjoint_smul_handleCuffCurve {g : ℕ} (hg : 2 ≤ g) (j : Fin g)
    {γ : hyperbolicSurfaceGroup hg} (hγ : ∀ n : ℤ, γ ≠ handleCuff hg j ^ n) :
    Disjoint ((γ : PSL(2, ℝ)) • Set.range (handleCuffCurve hg j))
      (Set.range (handleCuffCurve hg j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨t₁, rfl⟩, rfl⟩ ⟨t₂, ht₂⟩
  obtain ⟨n₁, x, hx, h1⟩ := handleCuffCurve_mem_zpow_footprint hg j t₁
  obtain ⟨n₂, y, hy, h2⟩ := handleCuffCurve_mem_zpow_footprint hg j t₂
  have heq : ((γ * handleCuff hg j ^ n₁ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) • diskToH hg x =
      ((handleCuff hg j ^ n₂ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) • diskToH hg y := by
    dsimp only at ht₂
    rw [Subgroup.coe_mul, mul_smul, ← h1, ← ht₂, h2]
  rcases eq_or_eq_sideGen_of_smul_eq hg (handleCuffFootprint_nonVertex hg j x hx) heq with
    ⟨-, hge⟩ | ⟨k, t, ht0, ht1, hx_arc, -, hgen⟩
  · have hpow : γ = handleCuff hg j ^ (n₂ - n₁) := by
      have := congrArg (· * (handleCuff hg j ^ n₁)⁻¹) hge
      simpa [mul_assoc, zpow_sub] using this
    exact hγ (n₂ - n₁) hpow
  · obtain ⟨u, rfl⟩ := hx
    have hu_end : (u : ℝ) = 0 ∨ (u : ℝ) = 1 := by
      by_contra hmid
      push Not at hmid
      have hjN : 4 * (j.val : ℝ) + 5 / 2 < (4 * g : ℕ) := by
        have : (j.val : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast j.isLt
        push_cast; linarith
      have hball : (diskChord (4 * g) (4 * (j.val : ℝ) + 1 / 2)
          (4 * (j.val : ℝ) + 5 / 2) u : ℂ) ∈ ball (0 : ℂ) 1 :=
        diskChord_mem_ball
          (fun h ↦ by
            have := diskBoundaryPt_injective_on (by omega) (by positivity) (by linarith)
              (by positivity) hjN h
            linarith)
          (lt_of_le_of_ne u.property.1 (Ne.symm hmid.1)) (lt_of_le_of_ne u.property.2 hmid.2)
      rw [hx_arc, mem_ball_zero_iff, Homeomorph.MappingClassGroup.polygonArc_val] at hball
      rw [show (2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) + (t : ℝ)) / ((4 * g : ℕ) : ℝ)) =
          (((2 * Real.pi * ((k : ℝ) + (t : ℝ)) / (4 * g : ℕ)) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I] at hball
      linarith
    have hk_eq : k.val = 4 * j.val ∨ k.val = 4 * j.val + 2 := by
      have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
      have hkl : (k.val : ℝ) + 1 ≤ ((4 * g : ℕ) : ℝ) := by exact_mod_cast k.isLt
      have hjN : 4 * (j.val : ℝ) + 5 / 2 < (4 * g : ℕ) := by
        have : (j.val : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast j.isLt
        push_cast; linarith
      rcases hu_end with hu0 | hu1
      · have hu : u = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hu0
        rw [hu, diskChord_zero, ← diskBoundaryPt_eq_polygonArc] at hx_arc
        have hkt := diskBoundaryPt_injective_on (by omega) (by positivity) (by linarith)
          (by linarith) (by linarith) hx_arc
        left
        have h1' : 4 * j.val < k.val + 1 := by
          have : (4 * j.val : ℝ) < (k.val : ℝ) + 1 := by linarith
          exact_mod_cast this
        have h2' : k.val < 4 * j.val + 1 := by
          have : (k.val : ℝ) < 4 * (j.val : ℝ) + 1 := by linarith
          exact_mod_cast this
        omega
      · have hu : u = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext hu1
        rw [hu, diskChord_one, ← diskBoundaryPt_eq_polygonArc] at hx_arc
        have hkt := diskBoundaryPt_injective_on (by omega) (by positivity) hjN
          (by linarith) (by linarith) hx_arc
        right
        have h1' : 4 * j.val + 2 < k.val + 1 := by
          have : (4 * j.val + 2 : ℝ) < (k.val : ℝ) + 1 := by linarith
          exact_mod_cast this
        have h2' : k.val < 4 * j.val + 3 := by
          have : (k.val : ℝ) < 4 * (j.val : ℝ) + 3 := by linarith
          exact_mod_cast this
        omega
    rcases hk_eq with hk0 | hk2
    · have hkfin : k = ⟨4 * j.val, by omega⟩ := Fin.ext hk0
      rw [hkfin, ← handleCuff_def] at hgen
      have hpow : γ = handleCuff hg j ^ (n₂ + 1 - n₁) := by
        have h1 := congrArg (handleCuff hg j ^ n₂ * ·) hgen
        have h2 : γ * handleCuff hg j ^ n₁ = handleCuff hg j ^ n₂ * handleCuff hg j := by
          simpa [mul_assoc] using h1
        have h3 := congrArg (· * (handleCuff hg j ^ n₁)⁻¹) h2
        simpa [mul_assoc, zpow_sub, zpow_add_one] using h3
      exact hγ (n₂ + 1 - n₁) hpow
    · have hkfin : k = commutatorPair g ⟨4 * j.val, by omega⟩ := by
        apply Fin.ext; simp only [commutatorPair_def]
        have hq : (4 * j.val) / 4 = j.val := by omega
        have hr : (4 * j.val) % 4 = 0 := by omega
        simp [hq, hr, hk2]
      rw [hkfin, surfaceSideGen_commutatorPair, ← handleCuff_def] at hgen
      have hpow : γ = handleCuff hg j ^ (n₂ - 1 - n₁) := by
        have h1 := congrArg (handleCuff hg j ^ n₂ * ·) hgen
        have h2 : γ * handleCuff hg j ^ n₁ = handleCuff hg j ^ n₂ * (handleCuff hg j)⁻¹ := by
          simpa [mul_assoc] using h1
        have h3 := congrArg (· * (handleCuff hg j ^ n₁)⁻¹) h2
        simpa [mul_assoc, zpow_sub, zpow_sub_one] using h3
      exact hγ (n₂ - 1 - n₁) hpow

/-- Continuous `handleCuffConj hg j`-equivariant curve: `t ↦ s₁(j) • handleCuffCurve hg j (-t)`. -/
def handleCuffConjCurve {g : ℕ} (hg : 2 ≤ g) (j : Fin g) : ℝ → ℍ :=
  fun t ↦ (handleDual hg j : PSL(2, ℝ)) • handleCuffCurve hg j (-t)

/-- Unfolding lemma for `handleCuffConjCurve`. -/
theorem handleCuffConjCurve_def {g : ℕ} (hg : 2 ≤ g) (j : Fin g) (t : ℝ) :
    handleCuffConjCurve hg j t = (handleDual hg j : PSL(2, ℝ)) • handleCuffCurve hg j (-t) := by
  rfl

/-- Value of `handleCuffConjCurve hg j` at `t = 0`. -/
@[simp]
theorem handleCuffConjCurve_zero {g : ℕ} (hg : 2 ≤ g) (j : Fin g) :
    handleCuffConjCurve hg j 0 =
      (handleDual hg j : PSL(2, ℝ)) •
        diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 1 / 2)) := by
  rw [handleCuffConjCurve_def, neg_zero, handleCuffCurve_zero]

/-- Continuity of `handleCuffConjCurve hg j`. -/
theorem continuous_handleCuffConjCurve {g : ℕ} (hg : 2 ≤ g) (j : Fin g) :
    Continuous (handleCuffConjCurve hg j) :=
  (continuous_const_smul _).comp ((continuous_handleCuffCurve hg j).comp continuous_neg)

/-- Equivariance of `handleCuffConjCurve hg j`. -/
theorem handleCuffConjCurve_add_one {g : ℕ} (hg : 2 ≤ g) (j : Fin g) (t : ℝ) :
    handleCuffConjCurve hg j (t + 1) =
      (handleCuffConj hg j : PSL(2, ℝ)) • handleCuffConjCurve hg j t := by
  dsimp only [handleCuffConjCurve]
  have hneg : -(t + 1) + 1 = -t := by ring
  have heq := handleCuffCurve_add_one hg j (-(t + 1))
  rw [hneg] at heq
  have hinv : handleCuffCurve hg j (-(t + 1)) =
      ((handleCuff hg j : PSL(2, ℝ))⁻¹) • handleCuffCurve hg j (-t) := by
    rw [heq, inv_smul_smul]
  rw [hinv, handleCuffConj_def, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
    Subgroup.coe_inv, mul_smul, mul_smul, inv_smul_smul]

/-- `handleCuffCurve hg j` and `handleCuffConjCurve hg j` are disjoint in `ℍ`. -/
theorem disjoint_handleCuffCurve_handleCuffConjCurve {g : ℕ} (hg : 2 ≤ g) (j : Fin g) :
    Disjoint (Set.range (handleCuffCurve hg j)) (Set.range (handleCuffConjCurve hg j)) := by
  have hnotpow : ∀ n : ℤ, handleDual hg j ≠ handleCuff hg j ^ n := by
    intro n heq
    exact not_commute_handleCuff_handleDual hg j (heq ▸ Commute.zpow_right (Commute.refl _) n)
  have hdisj := (disjoint_smul_handleCuffCurve hg j hnotpow).symm
  refine hdisj.mono_right ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨handleCuffCurve hg j (-t), mem_range_self _, rfl⟩

end HandleCuffCurves

/-! ### 2. Unified Block-Span Curves and Footprints -/

section BlockSpanCurves

/-- Product of consecutive handle necks `handleNeck (b - 1) * ... * handleNeck a` for
`a < b ≤ g`. -/
def blockNeck {g : ℕ} (hg : 2 ≤ g) (a : ℕ) : (b : ℕ) → b ≤ g → hyperbolicSurfaceGroup hg
  | 0, _ => 1
  | b + 1, hb =>
      if a < b + 1 then
        handleNeck hg ⟨b, by omega⟩ * blockNeck hg a b (by omega)
      else 1

/-- Unfolding `blockNeck` when `b ≤ a`. -/
theorem blockNeck_eq_one_of_le {g : ℕ} (hg : 2 ≤ g) {a b : ℕ} (hba : b ≤ a) (hb : b ≤ g) :
    blockNeck hg a b hb = 1 := by
  cases b with
  | zero => rfl
  | succ b =>
    change (if a < b + 1 then _ else 1) = 1
    exact ite_eq_right (by omega)

/-- Unfolding `blockNeck` at `b + 1` with `a < b + 1`. -/
theorem blockNeck_succ {g : ℕ} (hg : 2 ≤ g) {a b : ℕ} (hab : a < b + 1) (hb : b + 1 ≤ g) :
    blockNeck hg a (b + 1) hb = handleNeck hg ⟨b, by omega⟩ * blockNeck hg a b (by omega) := by
  change (if a < b + 1 then _ else 1) = _
  exact ite_eq_left hab

/-- Unfolding `blockNeck` for a single handle `[j, j + 1]`. -/
@[simp]
theorem blockNeck_single {g : ℕ} (hg : 2 ≤ g) (j : Fin g) :
    blockNeck hg j.val (j.val + 1) (by omega) = handleNeck hg j := by
  rw [blockNeck_succ hg (by omega), blockNeck_eq_one_of_le hg le_rfl (by omega), mul_one]

/-- Unfolding `blockNeck` for a prefix `[0, m + 1]`. -/
theorem blockNeck_zero_eq_prefixNeck {g : ℕ} (hg : 2 ≤ g) (m : ℕ) (hm : m < g) :
    blockNeck hg 0 (m + 1) (by omega) = prefixNeck hg m hm := by
  induction m with
  | zero =>
    rw [prefixNeck_zero]
    exact blockNeck_single hg ⟨0, hm⟩
  | succ m ih =>
    rw [prefixNeck_succ, blockNeck_succ hg (by omega), ih (by omega)]

/-- The last handle neck equals the inverse of the penultimate prefix neck:
`handleNeck (g - 1) = (prefixNeck (g - 2))⁻¹`. -/
theorem handleNeck_last_eq_inv_prefixNeck {g : ℕ} (hg : 2 ≤ g) :
    handleNeck hg ⟨g - 1, by omega⟩ = (prefixNeck hg (g - 2) (by omega))⁻¹ := by
  have hlast := prefixNeck_last_eq_one hg
  have hstep : prefixNeck hg (g - 1) (by omega) =
      handleNeck hg ⟨g - 1, by omega⟩ * prefixNeck hg (g - 2) (by omega) := by
    have heq : g - 1 = (g - 2) + 1 := by omega
    have h1 := prefixNeck_succ hg (g - 2) (by omega : (g - 2) + 1 < g)
    have hidx : (⟨(g - 2) + 1, by omega⟩ : Fin g) = ⟨g - 1, by omega⟩ := Fin.ext heq.symm
    rw [hidx] at h1
    convert h1 using 1; congr 1
  rw [hstep] at hlast
  exact eq_inv_of_mul_eq_one_left hlast

/-- Disk footprint of a block-span curve on handles `[a, b)` with radius `ε`: the long chord
`[4a + ε, 4b - ε]` together with all interior corner chords `[v - ε, v + ε]` (`4a < v < 4b`). -/
def blockFootprint (g a b : ℕ) (ε : ℝ) : Set (closedBall (0 : ℂ) 1) :=
  Set.range (diskChord (4 * g) (4 * (a : ℝ) + ε) (4 * (b : ℝ) - ε)) ∪
    ⋃ (v : ℕ) (_ : 4 * a < v) (_ : v < 4 * b),
      Set.range (diskChord (4 * g) ((v : ℝ) - ε) ((v : ℝ) + ε))

/-- Single-handle 3-chord corner arc from `diskToH (4j + 4 - ε)` to
`handleNeck j • diskToH (4j + ε)`. -/
def handleCornerPath {g : ℕ} (hg : 2 ≤ g) (j : Fin g) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Path (diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 4 - ε)))
      ((handleNeck hg j : PSL(2, ℝ)) •
        diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + ε))) := by
  let tε : Icc (0 : ℝ) 1 := ⟨ε, hε0.le, by linarith⟩
  let s₀ : PSL(2, ℝ) := (handleCuff hg j : PSL(2, ℝ))
  let s₁ : PSL(2, ℝ) := (handleDual hg j : PSL(2, ℝ))
  have hside1 : s₁ • diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 1 + ε)) =
      diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 4 - ε)) := by
    have h := surfaceSideGen_smul_diskToH hg ⟨4 * j.val + 1, by omega⟩ tε
    have hp : ((commutatorPair g ⟨4 * j.val + 1, by omega⟩ : Fin (4 * g)) : ℝ) =
        4 * (j.val : ℝ) + 3 := by
      simp only [commutatorPair_def]
      have hq : (4 * j.val + 1) / 4 = j.val := by omega
      have hr : (4 * j.val + 1) % 4 = 1 := by omega
      simp only [hq, hr]; push_cast; ring
    have heq : (4 * (j.val : ℝ) + 1) + ε = (↑(4 * j.val + 1 : ℕ) : ℝ) + (tε : ℝ) := by
      push_cast; ring
    rw [show s₁ = (surfaceSideGen hg ⟨4 * j.val + 1, by omega⟩ : PSL(2, ℝ)) by
        rw [← handleDual_def], heq, h, hp]
    congr 2; change 4 * (j.val : ℝ) + 3 + (1 - ε) = _; ring
  have hside2 : s₀⁻¹ • diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 2 + ε)) =
      diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 1 - ε)) := by
    have h := surfaceSideGen_smul_diskToH hg ⟨4 * j.val + 2, by omega⟩ tε
    have hg2 : (surfaceSideGen hg ⟨4 * j.val + 2, by omega⟩ : PSL(2, ℝ)) = s₀⁻¹ := by
      have hk : (⟨4 * j.val + 2, by omega⟩ : Fin (4 * g)) =
          commutatorPair g ⟨4 * j.val, by omega⟩ := by
        apply Fin.ext; simp only [commutatorPair_def]
        have hq : (4 * j.val) / 4 = j.val := by omega
        have hr : (4 * j.val) % 4 = 0 := by omega
        simp [hq, hr]
      rw [hk, surfaceSideGen_commutatorPair, ← handleCuff_def, Subgroup.coe_inv]
    have hp : ((commutatorPair g ⟨4 * j.val + 2, by omega⟩ : Fin (4 * g)) : ℝ) =
        4 * (j.val : ℝ) := by
      simp only [commutatorPair_def]
      have hq : (4 * j.val + 2) / 4 = j.val := by omega
      have hr : (4 * j.val + 2) % 4 = 2 := by omega
      simp only [hq, hr]; push_cast; ring
    have heq : (4 * (j.val : ℝ) + 2) + ε = (↑(4 * j.val + 2 : ℕ) : ℝ) + (tε : ℝ) := by
      push_cast; ring
    rw [← hg2, heq, h, hp]
    congr 2; change 4 * (j.val : ℝ) + (1 - ε) = _; ring
  have hside3 : s₁⁻¹ • diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 3 + ε)) =
      diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 2 - ε)) := by
    have h := surfaceSideGen_smul_diskToH hg ⟨4 * j.val + 3, by omega⟩ tε
    have hg3 : (surfaceSideGen hg ⟨4 * j.val + 3, by omega⟩ : PSL(2, ℝ)) = s₁⁻¹ := by
      have hk : (⟨4 * j.val + 3, by omega⟩ : Fin (4 * g)) =
          commutatorPair g ⟨4 * j.val + 1, by omega⟩ := by
        apply Fin.ext; simp only [commutatorPair_def]
        have hq : (4 * j.val + 1) / 4 = j.val := by omega
        have hr : (4 * j.val + 1) % 4 = 1 := by omega
        simp [hq, hr]
      rw [hk, surfaceSideGen_commutatorPair, ← handleDual_def, Subgroup.coe_inv]
    have hp : ((commutatorPair g ⟨4 * j.val + 3, by omega⟩ : Fin (4 * g)) : ℝ) =
        4 * (j.val : ℝ) + 1 := by
      simp only [commutatorPair_def]
      have hq : (4 * j.val + 3) / 4 = j.val := by omega
      have hr : (4 * j.val + 3) % 4 = 3 := by omega
      simp only [hq, hr]; push_cast; ring
    have heq : (4 * (j.val : ℝ) + 3) + ε = (↑(4 * j.val + 3 : ℕ) : ℝ) + (tε : ℝ) := by
      push_cast; ring
    rw [← hg3, heq, h, hp]
    congr 2; change 4 * (j.val : ℝ) + 1 + (1 - ε) = _; ring
  have hside0 : s₀ • diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + ε)) =
      diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 3 - ε)) := by
    have h := surfaceSideGen_smul_diskToH hg ⟨4 * j.val, by omega⟩ tε
    have hp : ((commutatorPair g ⟨4 * j.val, by omega⟩ : Fin (4 * g)) : ℝ) =
        4 * (j.val : ℝ) + 2 := by
      simp only [commutatorPair_def]
      have hq : (4 * j.val) / 4 = j.val := by omega
      have hr : (4 * j.val) % 4 = 0 := by omega
      simp only [hq, hr]; push_cast; ring
    have heq : 4 * (j.val : ℝ) + ε = (↑(4 * j.val : ℕ) : ℝ) + (tε : ℝ) := by push_cast; ring
    rw [show s₀ = (surfaceSideGen hg ⟨4 * j.val, by omega⟩ : PSL(2, ℝ)) by
        rw [← handleCuff_def], heq, h, hp]
    congr 2; change 4 * (j.val : ℝ) + 2 + (1 - ε) = _; ring
  let p1 : Path (diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 4 - ε)))
      ((s₁ * s₀⁻¹) • diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 2 + ε))) :=
    (smulPath s₁
      (diskChordPath hg (4 * (j.val : ℝ) + 1 + ε) (4 * (j.val : ℝ) + 1 - ε))).cast hside1.symm
      (by rw [mul_smul, hside2])
  let p2 : Path ((s₁ * s₀⁻¹) • diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 2 + ε)))
      ((s₁ * s₀⁻¹ * s₁⁻¹) • diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 3 + ε))) :=
    (smulPath (s₁ * s₀⁻¹)
      (diskChordPath hg (4 * (j.val : ℝ) + 2 + ε) (4 * (j.val : ℝ) + 2 - ε))).cast rfl
      (by rw [mul_smul, hside3])
  let p3 : Path ((s₁ * s₀⁻¹ * s₁⁻¹) •
      diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 3 + ε)))
      ((handleNeck hg j : PSL(2, ℝ)) •
        diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + ε))) :=
    (smulPath (s₁ * s₀⁻¹ * s₁⁻¹)
      (diskChordPath hg (4 * (j.val : ℝ) + 3 + ε) (4 * (j.val : ℝ) + 3 - ε))).cast rfl
      (by
        rw [handleNeck_def, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul,
          Subgroup.coe_inv, Subgroup.coe_inv, mul_smul, hside0])
  exact p1.trans (p2.trans p3)

/-- Range of `handleCornerPath hg j ε` lies inside `Γ_g`-translates of the 3 interior corner chords
of handle `j`. -/
theorem range_handleCornerPath_subset {g : ℕ} (hg : 2 ≤ g) (j : Fin g) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Set.range (handleCornerPath hg j ε hε0 hε1) ⊆
      ⋃ (γ : hyperbolicSurfaceGroup hg), (γ : PSL(2, ℝ)) •
        (diskToH hg '' ⋃ (v : ℕ) (_ : 4 * j.val < v) (_ : v < 4 * (j.val + 1)),
          Set.range (diskChord (4 * g) ((v : ℝ) - ε) ((v : ℝ) + ε))) := by
  have hrev (v : ℕ) (hv1 : 4 * j.val < v) (hv2 : v < 4 * (j.val + 1))
      (γ : hyperbolicSurfaceGroup hg) (w : ℍ) (hw : w ∈ (γ : PSL(2, ℝ)) •
        (diskToH hg '' Set.range (diskChord (4 * g) ((v : ℝ) + ε) ((v : ℝ) - ε)))) :
      w ∈ ⋃ (γ' : hyperbolicSurfaceGroup hg), (γ' : PSL(2, ℝ)) •
        (diskToH hg '' ⋃ (v' : ℕ) (_ : 4 * j.val < v') (_ : v' < 4 * (j.val + 1)),
          Set.range (diskChord (4 * g) ((v' : ℝ) - ε) ((v' : ℝ) + ε))) := by
    obtain ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, rfl⟩ := hw
    refine mem_iUnion.2 ⟨γ, ⟨diskToH hg _, ⟨_, ?_, rfl⟩, rfl⟩⟩
    refine mem_iUnion.2 ⟨v, mem_iUnion.2 ⟨hv1, mem_iUnion.2 ⟨hv2, ?_⟩⟩⟩
    refine ⟨Homeomorph.MappingClassGroup.flipUnit u, ?_⟩
    rw [diskChord_flipUnit]
  intro w hw
  dsimp only [handleCornerPath] at hw
  rcases range_path_trans_subset _ _ hw with h1 | h23
  · rw [range_path_cast, range_smulPath, range_diskChordPath] at h1
    exact hrev (4 * j.val + 1) (by omega) (by omega) (handleDual hg j) w (by push_cast; exact h1)
  · rcases range_path_trans_subset _ _ h23 with h2 | h3
    · rw [range_path_cast, range_smulPath, range_diskChordPath] at h2
      refine hrev (4 * j.val + 2) (by omega) (by omega)
        (handleDual hg j * (handleCuff hg j)⁻¹) w ?_
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        using h2
    · rw [range_path_cast, range_smulPath, range_diskChordPath] at h3
      refine hrev (4 * j.val + 3) (by omega) (by omega)
        (handleDual hg j * (handleCuff hg j)⁻¹ * (handleDual hg j)⁻¹) w ?_
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        using h3

/-- Multi-handle corner arc from `diskToH (4b - ε)` to `blockNeck a b • diskToH (4a + ε)` for
`a < b ≤ g`. -/
def blockCornerPath {g : ℕ} (hg : 2 ≤ g) (a : ℕ) :
    (b : ℕ) → a < b → (hb : b ≤ g) → (ε : ℝ) → 0 < ε → ε < 1 / 2 →
      Path (diskToH hg (diskBoundaryPt (4 * g) (4 * (b : ℝ) - ε)))
        ((blockNeck hg a b hb : PSL(2, ℝ)) •
          diskToH hg (diskBoundaryPt (4 * g) (4 * (a : ℝ) + ε)))
  | 0, hab, _, _, _, _ => absurd hab (Nat.not_lt_zero _)
  | b + 1, hab, hb, ε, hε0, hε1 =>
      if hlt : a < b then
        let pHead := (handleCornerPath hg ⟨b, by omega⟩ ε hε0 hε1).cast
          (by congr 2; push_cast; ring) rfl
        let pBridge := smulPath (handleNeck hg ⟨b, by omega⟩ : PSL(2, ℝ))
          (diskChordPath hg (4 * (b : ℝ) + ε) (4 * (b : ℝ) - ε))
        let pTail := (smulPath (handleNeck hg ⟨b, by omega⟩ : PSL(2, ℝ))
          (blockCornerPath hg a b hlt (by omega) ε hε0 hε1)).cast rfl <| by
            rw [← mul_smul, ← Subgroup.coe_mul, blockNeck_succ hg hab hb]
        pHead.trans (pBridge.trans pTail)
      else
        have hba : b = a := by omega
        (handleCornerPath hg ⟨b, by omega⟩ ε hε0 hε1).cast
          (by congr 2; push_cast; ring) <| by
            subst hba
            have hs := blockNeck_single hg ⟨b, by omega⟩
            dsimp only at hs ⊢
            rw [hs]

/-- Every point of `blockCornerPath hg a b` lies in a `Γ_g`-translate of the interior corner chords
`4 * a < v < 4 * b` of `blockFootprint g a b ε`. -/
theorem range_blockCornerPath_subset {g : ℕ} (hg : 2 ≤ g) (a b : ℕ) (hab : a < b) (hb : b ≤ g)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Set.range (blockCornerPath hg a b hab hb ε hε0 hε1) ⊆
      ⋃ (γ : hyperbolicSurfaceGroup hg), (γ : PSL(2, ℝ)) •
        (diskToH hg '' ⋃ (v : ℕ) (_ : 4 * a < v) (_ : v < 4 * b),
          Set.range (diskChord (4 * g) ((v : ℝ) - ε) ((v : ℝ) + ε))) := by
  induction b with
  | zero => exact absurd hab (Nat.not_lt_zero _)
  | succ b ih =>
    intro w hw
    dsimp only [blockCornerPath] at hw
    split_ifs at hw with hlt
    · rcases range_path_trans_subset _ _ hw with h1 | h23
      · rw [range_path_cast] at h1
        obtain ⟨γ, ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩ :=
          mem_iUnion.1 (range_handleCornerPath_subset hg ⟨b, by omega⟩ hε0 hε1 h1)
        obtain ⟨v, hv⟩ := mem_iUnion.1 hx
        obtain ⟨hv1, hv'⟩ := mem_iUnion.1 hv
        obtain ⟨hv2, hxv⟩ := mem_iUnion.1 hv'
        dsimp only at hv1 hv2
        refine mem_iUnion.2 ⟨γ, ⟨diskToH hg x, ⟨x, ?_, rfl⟩, rfl⟩⟩
        exact mem_iUnion.2 ⟨v, mem_iUnion.2 ⟨by omega, mem_iUnion.2 ⟨by omega, hxv⟩⟩⟩
      · rcases range_path_trans_subset _ _ h23 with h2 | h3
        · rw [range_smulPath, range_diskChordPath] at h2
          obtain ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, rfl⟩ := h2
          refine mem_iUnion.2 ⟨handleNeck hg ⟨b, by omega⟩, ⟨diskToH hg _, ⟨_, ?_, rfl⟩, rfl⟩⟩
          refine mem_iUnion.2 ⟨4 * b, mem_iUnion.2 ⟨by omega, mem_iUnion.2 ⟨by omega, ?_⟩⟩⟩
          refine ⟨Homeomorph.MappingClassGroup.flipUnit u, ?_⟩
          rw [diskChord_flipUnit]; push_cast; rfl
        · rw [range_path_cast, range_smulPath] at h3
          obtain ⟨z, hz, rfl⟩ := h3
          obtain ⟨γ, ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩ := mem_iUnion.1 (ih hlt (by omega) hz)
          obtain ⟨v, hv⟩ := mem_iUnion.1 hx
          obtain ⟨hv1, hv'⟩ := mem_iUnion.1 hv
          obtain ⟨hv2, hxv⟩ := mem_iUnion.1 hv'
          refine mem_iUnion.2 ⟨handleNeck hg ⟨b, by omega⟩ * γ,
            ⟨diskToH hg x, ⟨x, mem_iUnion.2 ⟨v, mem_iUnion.2 ⟨hv1, mem_iUnion.2 ⟨by omega, hxv⟩⟩⟩,
              rfl⟩, by dsimp only; rw [Subgroup.coe_mul, mul_smul]⟩⟩
    · rw [range_path_cast] at hw
      obtain ⟨γ, ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩ :=
        mem_iUnion.1 (range_handleCornerPath_subset hg ⟨b, by omega⟩ hε0 hε1 hw)
      obtain ⟨v, hv⟩ := mem_iUnion.1 hx
      obtain ⟨hv1, hv'⟩ := mem_iUnion.1 hv
      obtain ⟨hv2, hxv⟩ := mem_iUnion.1 hv'
      dsimp only at hv1 hv2
      refine mem_iUnion.2 ⟨γ, ⟨diskToH hg x, ⟨x, ?_, rfl⟩, rfl⟩⟩
      exact mem_iUnion.2 ⟨v, mem_iUnion.2 ⟨by omega, mem_iUnion.2 ⟨by omega, hxv⟩⟩⟩

/-- Fundamental path of `blockNeck hg a b hb` with radius `ε ∈ (0, 1/2)`: long chord
`[4a + ε, 4b - ε]` followed by `blockCornerPath`. -/
def blockSpanPath {g : ℕ} (hg : 2 ≤ g) (a b : ℕ) (hab : a < b) (hb : b ≤ g)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Path (diskToH hg (diskBoundaryPt (4 * g) (4 * (a : ℝ) + ε)))
      ((blockNeck hg a b hb : PSL(2, ℝ)) •
        diskToH hg (diskBoundaryPt (4 * g) (4 * (a : ℝ) + ε))) :=
  (diskChordPath hg (4 * (a : ℝ) + ε) (4 * (b : ℝ) - ε)).trans
    (blockCornerPath hg a b hab hb ε hε0 hε1)

/-- Continuous `blockNeck hg a b hb`-equivariant curve in `ℍ`. -/
def blockSpanCurve {g : ℕ} (hg : 2 ≤ g) (a b : ℕ) (hab : a < b) (hb : b ≤ g)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) : ℝ → ℍ :=
  extendEquivariantPath (blockNeck hg a b hb : PSL(2, ℝ))
    (blockSpanPath hg a b hab hb ε hε0 hε1)

/-- Continuity of `blockSpanCurve`. -/
theorem continuous_blockSpanCurve {g : ℕ} (hg : 2 ≤ g) (a b : ℕ) (hab : a < b) (hb : b ≤ g)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Continuous (blockSpanCurve hg a b hab hb ε hε0 hε1) :=
  continuous_extendEquivariantPath (blockSpanPath hg a b hab hb ε hε0 hε1).continuous <|
    ((blockSpanPath hg a b hab hb ε hε0 hε1).target).trans
      (congrArg _ (blockSpanPath hg a b hab hb ε hε0 hε1).source.symm)

/-- Equivariance of `blockSpanCurve`. -/
theorem blockSpanCurve_add_one {g : ℕ} (hg : 2 ≤ g) (a b : ℕ) (hab : a < b) (hb : b ≤ g)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (t : ℝ) :
    blockSpanCurve hg a b hab hb ε hε0 hε1 (t + 1) =
      (blockNeck hg a b hb : PSL(2, ℝ)) • blockSpanCurve hg a b hab hb ε hε0 hε1 t :=
  extendEquivariantPath_add_one _ _ t

/-- Value of `blockSpanCurve` at `t = 0`: `diskToH (4a + ε)`. -/
@[simp]
theorem blockSpanCurve_zero {g : ℕ} (hg : 2 ≤ g) (a b : ℕ) (hab : a < b) (hb : b ≤ g)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    blockSpanCurve hg a b hab hb ε hε0 hε1 0 =
      diskToH hg (diskBoundaryPt (4 * g) (4 * (a : ℝ) + ε)) := by
  have h := extendEquivariantPath_of_mem_Ico (blockNeck hg a b hb : PSL(2, ℝ))
    (blockSpanPath hg a b hab hb ε hε0 hε1) (u := ⟨0, le_rfl, zero_le_one⟩) (by norm_num)
  exact h.trans (blockSpanPath hg a b hab hb ε hε0 hε1).source

/-- Value of `blockSpanCurve` at `t = 1 / 2`: `diskToH (4b - ε)`. -/
theorem blockSpanCurve_half {g : ℕ} (hg : 2 ≤ g) (a b : ℕ) (hab : a < b) (hb : b ≤ g)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    blockSpanCurve hg a b hab hb ε hε0 hε1 (1 / 2) =
      diskToH hg (diskBoundaryPt (4 * g) (4 * (b : ℝ) - ε)) := by
  have h := extendEquivariantPath_of_mem_Ico (blockNeck hg a b hb : PSL(2, ℝ))
    (blockSpanPath hg a b hab hb ε hε0 hε1)
    (u := ⟨1 / 2, by norm_num, by norm_num⟩) (by norm_num)
  exact h.trans (path_trans_half _ _)

/-- Every point of `blockSpanCurve` lies in a `Γ_g`-translate of `diskToH hg '' blockFootprint`. -/
theorem blockSpanCurve_mem_orbit_footprint {g : ℕ} (hg : 2 ≤ g) (a b : ℕ) (hab : a < b)
    (hb : b ≤ g) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (t : ℝ) :
    ∃ (γ : hyperbolicSurfaceGroup hg) (x : closedBall (0 : ℂ) 1),
      x ∈ blockFootprint g a b ε ∧
      blockSpanCurve hg a b hab hb ε hε0 hε1 t = (γ : PSL(2, ℝ)) • diskToH hg x := by
  have hsub := range_extendEquivariantPath_subset (blockNeck hg a b hb : PSL(2, ℝ))
    (blockSpanPath hg a b hab hb ε hε0 hε1) (mem_range_self t)
  obtain ⟨n, ⟨w, hw, htw⟩⟩ := mem_iUnion.1 hsub
  rcases range_path_trans_subset _ _ hw with hlong | hcorn
  · rw [range_diskChordPath] at hlong
    obtain ⟨x, hx, rfl⟩ := hlong
    refine ⟨blockNeck hg a b hb ^ n, x, Or.inl hx, ?_⟩
    change extendEquivariantPath _ _ t = _
    rw [← htw, Subgroup.coe_zpow]
  · obtain ⟨γ, ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩ :=
      mem_iUnion.1 (range_blockCornerPath_subset hg a b hab hb hε0 hε1 hcorn)
    refine ⟨blockNeck hg a b hb ^ n * γ, x, Or.inr hx, ?_⟩
    change extendEquivariantPath _ _ t = _
    rw [← htw, Subgroup.coe_mul, Subgroup.coe_zpow, mul_smul]

/-- Helper: if `0 < ε < 1/2`, then `k + ε` and `k - ε` are never natural numbers. -/
private theorem add_eps_ne_nat (k : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (n : ℕ) :
    (k : ℝ) + ε ≠ (n : ℝ) := by
  intro h
  have h1 : (k : ℝ) < (n : ℝ) := by linarith
  have h2 : (n : ℝ) < (k : ℝ) + 1 := by linarith
  have h1' : k < n := by exact_mod_cast h1
  have h2' : n < k + 1 := by exact_mod_cast h2
  omega

private theorem sub_eps_ne_nat {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (n : ℕ) : (k : ℝ) - ε ≠ (n : ℝ) := by
  intro h
  have h1 : ((k - 1 : ℕ) : ℝ) < (n : ℝ) := by
    rw [Nat.cast_sub hk]; push_cast; linarith
  have h2 : (n : ℝ) < (k : ℝ) := by linarith
  have h1' : k - 1 < n := by exact_mod_cast h1
  have h2' : n < k := by exact_mod_cast h2
  omega

/-- `blockFootprint g a b ε` contains no polygon vertex. -/
theorem blockFootprint_nonVertex {g : ℕ} (hg : 2 ≤ g) {a b : ℕ} (hab : a < b) (hb : b ≤ g)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∀ x ∈ blockFootprint g a b ε, ∀ k : Fin (4 * g),
      x ≠ Homeomorph.MappingClassGroup.polygonArc (4 * g) k ⟨0, le_rfl, zero_le_one⟩ := by
  intro x hx k
  rcases hx with ⟨u, rfl⟩ | hcorn
  · have ha_lt : 4 * (a : ℝ) + ε < 4 * (b : ℝ) - ε := by
      have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
      linarith
    have hbN : 4 * (b : ℝ) - ε < (4 * g : ℕ) := by
      have : (b : ℝ) ≤ (g : ℝ) := by exact_mod_cast hb
      push_cast; linarith
    refine diskChord_ne_vertex hg (by positivity) ha_lt hbN
      (fun n h ↦ add_eps_ne_nat (4 * a) hε0 hε1 n (by push_cast; exact h))
      (fun n h ↦ sub_eps_ne_nat (by omega : 0 < 4 * b) hε0 hε1 n (by push_cast; exact h)) u k
  · obtain ⟨v, hv⟩ := mem_iUnion.1 hcorn
    obtain ⟨hv1, hv'⟩ := mem_iUnion.1 hv
    obtain ⟨hv2, ⟨u, rfl⟩⟩ := mem_iUnion.1 hv'
    have hv0 : (0 : ℝ) < (v : ℝ) - ε := by
      have : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (show 1 ≤ v by omega)
      linarith
    have hvN : (v : ℝ) + ε < (4 * g : ℕ) := by
      have : (v : ℝ) + 1 ≤ (4 * g : ℕ) := by exact_mod_cast (show v + 1 ≤ 4 * g by omega)
      linarith
    exact diskChord_ne_vertex hg hv0 (by linarith) hvN
      (fun n h ↦ sub_eps_ne_nat (by omega : 0 < v) hε0 hε1 n h)
      (fun n h ↦ add_eps_ne_nat v hε0 hε1 n h) u k

/-- Helper: every boundary point `k + ε` or `k + 1 - ε` (`4a ≤ k < 4b`) lies in
`blockFootprint g a b ε`. -/
private theorem boundary_eps_mem_blockFootprint {g a b : ℕ}
    {ε : ℝ} {k : ℕ} (hk1 : 4 * a ≤ k) (hk2 : k < 4 * b) :
    diskBoundaryPt (4 * g) ((k : ℝ) + ε) ∈ blockFootprint g a b ε ∧
      diskBoundaryPt (4 * g) ((k : ℝ) + (1 - ε)) ∈ blockFootprint g a b ε := by
  constructor
  · by_cases hka : k = 4 * a
    · subst hka
      exact Or.inl ⟨⟨0, le_rfl, zero_le_one⟩, by rw [diskChord_zero]; push_cast; rfl⟩
    · refine Or.inr (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨by omega, mem_iUnion.2 ⟨hk2, ?_⟩⟩⟩)
      exact ⟨⟨1, zero_le_one, le_rfl⟩, diskChord_one _ _ _⟩
  · by_cases hkb : k + 1 = 4 * b
    · refine Or.inl ⟨⟨1, zero_le_one, le_rfl⟩, ?_⟩
      rw [diskChord_one]; congr 1
      have : (k : ℝ) + 1 = 4 * (b : ℝ) := by exact_mod_cast hkb
      linarith
    · refine Or.inr (mem_iUnion.2 ⟨k + 1, mem_iUnion.2 ⟨by omega, mem_iUnion.2 ⟨by omega, ?_⟩⟩⟩)
      refine ⟨⟨0, le_rfl, zero_le_one⟩, ?_⟩
      rw [diskChord_zero]; congr 1; push_cast; ring

/-- `blockFootprint g a b ε` is invariant under `diskBoundaryPair g`. -/
theorem blockFootprint_pair_mem {g : ℕ} (hg : 2 ≤ g) {a b : ℕ} (hab : a < b) (hb : b ≤ g)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∀ x ∈ blockFootprint g a b ε, diskBoundaryPair g x ∈ blockFootprint g a b ε := by
  have hpair_left (k : ℕ) (hk1 : 4 * a ≤ k) (hk2 : k < 4 * b) :
      diskBoundaryPair g (diskBoundaryPt (4 * g) ((k : ℝ) + ε)) ∈ blockFootprint g a b ε := by
    let kf : Fin (4 * g) := ⟨k, by omega⟩
    let tε : Icc (0 : ℝ) 1 := ⟨ε, hε0.le, by linarith⟩
    have hpt : diskBoundaryPt (4 * g) ((k : ℝ) + ε) =
        Homeomorph.MappingClassGroup.polygonArc (4 * g) kf tε :=
      diskBoundaryPt_eq_polygonArc (4 * g) kf tε
    rw [hpt, diskBoundaryPair_polygonArc hg kf hε0 (by linarith), ← diskBoundaryPt_eq_polygonArc,
      Homeomorph.MappingClassGroup.flipUnit_val]
    have hkf : 4 * a ≤ (commutatorPair g kf).val ∧ (commutatorPair g kf).val < 4 * b := by
      simp only [commutatorPair_def, kf]; omega
    exact (boundary_eps_mem_blockFootprint hkf.1 hkf.2).2
  have hpair_right (k : ℕ) (hk1 : 4 * a ≤ k) (hk2 : k < 4 * b) :
      diskBoundaryPair g (diskBoundaryPt (4 * g) ((k : ℝ) + (1 - ε))) ∈ blockFootprint g a b ε := by
    let kf : Fin (4 * g) := ⟨k, by omega⟩
    let t1ε : Icc (0 : ℝ) 1 := ⟨1 - ε, by linarith, by linarith⟩
    have hpt : diskBoundaryPt (4 * g) ((k : ℝ) + (1 - ε)) =
        Homeomorph.MappingClassGroup.polygonArc (4 * g) kf t1ε :=
      diskBoundaryPt_eq_polygonArc (4 * g) kf t1ε
    rw [hpt, diskBoundaryPair_polygonArc hg kf (by linarith) (by linarith),
      ← diskBoundaryPt_eq_polygonArc, Homeomorph.MappingClassGroup.flipUnit_val]
    have h11 : (1 : ℝ) - (1 - ε) = ε := by ring
    change diskBoundaryPt (4 * g) (((commutatorPair g kf).val : ℝ) + (1 - (1 - ε))) ∈ _
    rw [h11]
    have hkf : 4 * a ≤ (commutatorPair g kf).val ∧ (commutatorPair g kf).val < 4 * b := by
      simp only [commutatorPair_def, kf]; omega
    exact (boundary_eps_mem_blockFootprint hkf.1 hkf.2).1
  intro x hx
  rcases hx with ⟨u, rfl⟩ | hcorn
  · by_cases hu0 : (u : ℝ) = 0
    · rw [show u = ⟨0, le_rfl, zero_le_one⟩ from Subtype.ext hu0, diskChord_zero]
      simpa using hpair_left (4 * a) le_rfl (by omega)
    · by_cases hu1 : (u : ℝ) = 1
      · rw [show u = ⟨1, zero_le_one, le_rfl⟩ from Subtype.ext hu1, diskChord_one]
        have hrew : 4 * (b : ℝ) - ε = ((4 * b - 1 : ℕ) : ℝ) + (1 - ε) := by
          rw [Nat.cast_sub (by omega : 1 ≤ 4 * b)]; push_cast; ring
        rw [hrew]
        exact hpair_right (4 * b - 1) (by omega) (by omega)
      · have hlt : 4 * (a : ℝ) + ε < 4 * (b : ℝ) - ε := by
          have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
          linarith
        have hbN : 4 * (b : ℝ) - ε < (4 * g : ℕ) := by
          have : (b : ℝ) ≤ (g : ℝ) := by exact_mod_cast hb
          push_cast; linarith
        have hball := diskChord_mem_ball
          (fun h ↦ hlt.ne (diskBoundaryPt_injective_on (by omega) (by positivity)
            (lt_trans hlt hbN) (by linarith) hbN h))
          (lt_of_le_of_ne u.property.1 (Ne.symm hu0)) (lt_of_le_of_ne u.property.2 hu1)
        rw [diskBoundaryPair_of_mem_ball hball]; exact Or.inl (mem_range_self u)
  · obtain ⟨v, hv⟩ := mem_iUnion.1 hcorn
    obtain ⟨hv1, hv'⟩ := mem_iUnion.1 hv
    obtain ⟨hv2, ⟨u, rfl⟩⟩ := mem_iUnion.1 hv'
    by_cases hu0 : (u : ℝ) = 0
    · rw [show u = ⟨0, le_rfl, zero_le_one⟩ from Subtype.ext hu0, diskChord_zero]
      have hrew : (v : ℝ) - ε = ((v - 1 : ℕ) : ℝ) + (1 - ε) := by
        rw [Nat.cast_sub (by omega : 1 ≤ v)]; push_cast; ring
      rw [hrew]
      exact hpair_right (v - 1) (by omega) (by omega)
    · by_cases hu1 : (u : ℝ) = 1
      · rw [show u = ⟨1, zero_le_one, le_rfl⟩ from Subtype.ext hu1, diskChord_one]
        exact hpair_left v (by omega) hv2
      · have hv0 : (0 : ℝ) < (v : ℝ) - ε := by
          have : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (show 1 ≤ v by omega)
          linarith
        have hvN : (v : ℝ) + ε < (4 * g : ℕ) := by
          have : (v : ℝ) + 1 ≤ (4 * g : ℕ) := by exact_mod_cast (show v + 1 ≤ 4 * g by omega)
          linarith
        have hball := diskChord_mem_ball
          (fun h ↦ (show (v : ℝ) - ε < (v : ℝ) + ε by linarith).ne
            (diskBoundaryPt_injective_on (by omega) hv0.le (by linarith) (by linarith) hvN h))
          (lt_of_le_of_ne u.property.1 (Ne.symm hu0)) (lt_of_le_of_ne u.property.2 hu1)
        rw [diskBoundaryPair_of_mem_ball hball]
        exact Or.inr (mem_iUnion.2 ⟨v, mem_iUnion.2 ⟨hv1, mem_iUnion.2 ⟨hv2, mem_range_self u⟩⟩⟩)

/-- Chord-membership characterization of `blockFootprint`. -/
theorem mem_blockFootprint_iff_chord {g a b : ℕ} {ε : ℝ} {p : closedBall (0 : ℂ) 1} :
    p ∈ blockFootprint g a b ε ↔
      p ∈ Set.range (diskChord (4 * g) (4 * (a : ℝ) + ε) (4 * (b : ℝ) - ε)) ∨
        ∃ v : ℕ, 4 * a < v ∧ v < 4 * b ∧
          p ∈ Set.range (diskChord (4 * g) ((v : ℝ) - ε) ((v : ℝ) + ε)) := by
  simp only [blockFootprint, mem_union, mem_iUnion, exists_prop]

/-- **Unified disjointness of `blockFootprint`**: two block footprints are disjoint whenever either
(a) their handle intervals `[a₁, b₁)` and `[a₂, b₂)` are disjoint (`b₁ ≤ a₂`), OR
(b) `[a₁, b₁) ⊆ [a₂, b₂)` and `ε₂ < ε₁`. -/
theorem disjoint_blockFootprint {g : ℕ} (hg : 2 ≤ g)
    {a₁ b₁ a₂ b₂ : ℕ} (hab₁ : a₁ < b₁) (hb₁ : b₁ ≤ g) (hab₂ : a₂ < b₂) (hb₂ : b₂ ≤ g)
    {ε₁ ε₂ : ℝ} (hε₁0 : 0 < ε₁) (hε₁1 : ε₁ < 1 / 2) (hε₂0 : 0 < ε₂) (hε₂1 : ε₂ < 1 / 2)
    (hcase : b₁ ≤ a₂ ∨ (a₂ ≤ a₁ ∧ b₁ ≤ b₂ ∧ ε₂ < ε₁)) :
    Disjoint (blockFootprint g a₁ b₁ ε₁) (blockFootprint g a₂ b₂ ε₂) := by
  have h4g : 0 < 4 * g := by omega
  have hlong1_lt : 4 * (a₁ : ℝ) + ε₁ < 4 * (b₁ : ℝ) - ε₁ := by
    have : (a₁ : ℝ) + 1 ≤ (b₁ : ℝ) := by exact_mod_cast hab₁
    linarith
  have hlong1_N : 4 * (b₁ : ℝ) - ε₁ < (4 * g : ℕ) := by
    have : (b₁ : ℝ) ≤ (g : ℝ) := by exact_mod_cast hb₁
    push_cast; linarith
  have hlong2_lt : 4 * (a₂ : ℝ) + ε₂ < 4 * (b₂ : ℝ) - ε₂ := by
    have : (a₂ : ℝ) + 1 ≤ (b₂ : ℝ) := by exact_mod_cast hab₂
    linarith
  have hlong2_N : 4 * (b₂ : ℝ) - ε₂ < (4 * g : ℕ) := by
    have : (b₂ : ℝ) ≤ (g : ℝ) := by exact_mod_cast hb₂
    push_cast; linarith
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_blockFootprint_iff_chord] at hp₁ hp₂
  rcases hcase with hdisj | ⟨ha21, hb12, hε⟩
  · have hba : 4 * (b₁ : ℝ) ≤ 4 * (a₂ : ℝ) := by
      have : (b₁ : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast hdisj
      linarith
    rcases hp₁ with h1 | ⟨v₁, hv₁a, hv₁b, h1⟩ <;> rcases hp₂ with h2 | ⟨v₂, hv₂a, hv₂b, h2⟩
    · exact Set.disjoint_left.1 (disjoint_diskChord_of_nonInterleaving h4g (by positivity)
        hlong1_lt hlong1_N (by positivity) hlong2_lt hlong2_N (Or.inl (by linarith))) h1 h2
    · have hv2_l : 4 * (a₂ : ℝ) + 1 ≤ (v₂ : ℝ) := by exact_mod_cast (show 4 * a₂ + 1 ≤ v₂ by omega)
      have hv2_r : (v₂ : ℝ) + 1 ≤ (4 * g : ℕ) := by exact_mod_cast (show v₂ + 1 ≤ 4 * g by omega)
      exact Set.disjoint_left.1 (disjoint_diskChord_of_nonInterleaving h4g (by positivity)
        hlong1_lt hlong1_N (by linarith) (by linarith) (by linarith) (Or.inl (by linarith))) h1 h2
    · have hv1_l : (1 : ℝ) ≤ (v₁ : ℝ) := by exact_mod_cast (show 1 ≤ v₁ by omega)
      have hv1_r : (v₁ : ℝ) + 1 ≤ 4 * (b₁ : ℝ) := by exact_mod_cast (show v₁ + 1 ≤ 4 * b₁ by omega)
      exact Set.disjoint_left.1 (disjoint_diskChord_of_nonInterleaving h4g (by linarith)
        (by linarith) (by linarith) (by positivity) hlong2_lt hlong2_N (Or.inl (by linarith))) h1 h2
    · have hv1_l : (1 : ℝ) ≤ (v₁ : ℝ) := by exact_mod_cast (show 1 ≤ v₁ by omega)
      have hv1_r : (v₁ : ℝ) + 1 ≤ 4 * (b₁ : ℝ) := by exact_mod_cast (show v₁ + 1 ≤ 4 * b₁ by omega)
      have hv2_l : 4 * (a₂ : ℝ) + 1 ≤ (v₂ : ℝ) := by exact_mod_cast (show 4 * a₂ + 1 ≤ v₂ by omega)
      have hv2_r : (v₂ : ℝ) + 1 ≤ (4 * g : ℕ) := by exact_mod_cast (show v₂ + 1 ≤ 4 * g by omega)
      exact Set.disjoint_left.1 (disjoint_diskChord_of_nonInterleaving h4g (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (Or.inl (by linarith))) h1 h2
  · have ha_le : 4 * (a₂ : ℝ) ≤ 4 * (a₁ : ℝ) := by
      have : (a₂ : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast ha21
      linarith
    have hb_le : 4 * (b₁ : ℝ) ≤ 4 * (b₂ : ℝ) := by
      have : (b₁ : ℝ) ≤ (b₂ : ℝ) := by exact_mod_cast hb12
      linarith
    rcases hp₁ with h1 | ⟨v₁, hv₁a, hv₁b, h1⟩ <;> rcases hp₂ with h2 | ⟨v₂, hv₂a, hv₂b, h2⟩
    · exact Set.disjoint_left.1 (disjoint_diskChord_of_nonInterleaving h4g (by positivity)
        hlong1_lt hlong1_N (by positivity) hlong2_lt hlong2_N
        (Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩)))) h1 h2
    · have hv2_l : (1 : ℝ) ≤ (v₂ : ℝ) := by exact_mod_cast (show 1 ≤ v₂ by omega)
      have hv2_r : (v₂ : ℝ) + 1 ≤ (4 * g : ℕ) := by exact_mod_cast (show v₂ + 1 ≤ 4 * g by omega)
      have hni : 4 * (b₁ : ℝ) - ε₁ < (v₂ : ℝ) - ε₂ ∨ (v₂ : ℝ) + ε₂ < 4 * (a₁ : ℝ) + ε₁ ∨
          (4 * (a₁ : ℝ) + ε₁ < (v₂ : ℝ) - ε₂ ∧ (v₂ : ℝ) + ε₂ < 4 * (b₁ : ℝ) - ε₁) ∨
          ((v₂ : ℝ) - ε₂ < 4 * (a₁ : ℝ) + ε₁ ∧ 4 * (b₁ : ℝ) - ε₁ < (v₂ : ℝ) + ε₂) := by
        by_cases hle : v₂ ≤ 4 * a₁
        · have : (v₂ : ℝ) ≤ 4 * (a₁ : ℝ) := by exact_mod_cast hle
          exact Or.inr (Or.inl (by linarith))
        · by_cases hge : 4 * b₁ ≤ v₂
          · have : 4 * (b₁ : ℝ) ≤ (v₂ : ℝ) := by exact_mod_cast hge
            exact Or.inl (by linarith)
          · have h1' : 4 * (a₁ : ℝ) + 1 ≤ (v₂ : ℝ) := by
              exact_mod_cast (show 4 * a₁ + 1 ≤ v₂ by omega)
            have h2' : (v₂ : ℝ) + 1 ≤ 4 * (b₁ : ℝ) := by
              exact_mod_cast (show v₂ + 1 ≤ 4 * b₁ by omega)
            exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
      exact Set.disjoint_left.1 (disjoint_diskChord_of_nonInterleaving h4g (by positivity)
        hlong1_lt hlong1_N (by linarith) (by linarith) (by linarith) hni) h1 h2
    · have hv1_l : 4 * (a₂ : ℝ) + 1 ≤ (v₁ : ℝ) := by
        exact_mod_cast (show 4 * a₂ + 1 ≤ v₁ by omega)
      have hv1_r : (v₁ : ℝ) + 1 ≤ 4 * (b₂ : ℝ) := by
        exact_mod_cast (show v₁ + 1 ≤ 4 * b₂ by omega)
      exact Set.disjoint_left.1 (disjoint_diskChord_of_nonInterleaving h4g (by linarith)
        (by linarith) (by linarith) (by positivity) hlong2_lt hlong2_N
        (Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩)))) h1 h2
    · have hv1_l : (1 : ℝ) ≤ (v₁ : ℝ) := by exact_mod_cast (show 1 ≤ v₁ by omega)
      have hv1_r : (v₁ : ℝ) + 1 ≤ (4 * g : ℕ) := by exact_mod_cast (show v₁ + 1 ≤ 4 * g by omega)
      have hv2_l : (1 : ℝ) ≤ (v₂ : ℝ) := by exact_mod_cast (show 1 ≤ v₂ by omega)
      have hv2_r : (v₂ : ℝ) + 1 ≤ (4 * g : ℕ) := by exact_mod_cast (show v₂ + 1 ≤ 4 * g by omega)
      have hni : (v₁ : ℝ) + ε₁ < (v₂ : ℝ) - ε₂ ∨ (v₂ : ℝ) + ε₂ < (v₁ : ℝ) - ε₁ ∨
          ((v₁ : ℝ) - ε₁ < (v₂ : ℝ) - ε₂ ∧ (v₂ : ℝ) + ε₂ < (v₁ : ℝ) + ε₁) ∨
          ((v₂ : ℝ) - ε₂ < (v₁ : ℝ) - ε₁ ∧ (v₁ : ℝ) + ε₁ < (v₂ : ℝ) + ε₂) := by
        rcases lt_trichotomy v₁ v₂ with hlt | rfl | hgt
        · have : (v₁ : ℝ) + 1 ≤ (v₂ : ℝ) := by exact_mod_cast hlt
          exact Or.inl (by linarith)
        · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
        · have : (v₂ : ℝ) + 1 ≤ (v₁ : ℝ) := by exact_mod_cast hgt
          exact Or.inr (Or.inl (by linarith))
      exact Set.disjoint_left.1 (disjoint_diskChord_of_nonInterleaving h4g (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hni) h1 h2

/-- Every `handleCuffFootprint g j` is disjoint from every `blockFootprint g a b ε`
(`0 < ε < 1 / 2`). -/
theorem disjoint_handleCuffFootprint_blockFootprint {g : ℕ} (hg : 2 ≤ g) (j : Fin g)
    {a b : ℕ} (hab : a < b) (hb : b ≤ g) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Disjoint (handleCuffFootprint g j) (blockFootprint g a b ε) := by
  have h4g : 0 < 4 * g := by omega
  have hjN : 4 * (j.val : ℝ) + 5 / 2 < (4 * g : ℕ) := by
    have : (j.val : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast j.isLt
    push_cast; linarith
  have hlong_lt : 4 * (a : ℝ) + ε < 4 * (b : ℝ) - ε := by
    have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
    linarith
  have hlong_N : 4 * (b : ℝ) - ε < (4 * g : ℕ) := by
    have : (b : ℝ) ≤ (g : ℝ) := by exact_mod_cast hb
    push_cast; linarith
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_blockFootprint_iff_chord] at hp₂
  rcases hp₂ with h2 | ⟨v, hv1, hv2, h2⟩
  · have hni : 4 * (j.val : ℝ) + 5 / 2 < 4 * (a : ℝ) + ε ∨
        4 * (b : ℝ) - ε < 4 * (j.val : ℝ) + 1 / 2 ∨
        (4 * (j.val : ℝ) + 1 / 2 < 4 * (a : ℝ) + ε ∧
          4 * (b : ℝ) - ε < 4 * (j.val : ℝ) + 5 / 2) ∨
        (4 * (a : ℝ) + ε < 4 * (j.val : ℝ) + 1 / 2 ∧
          4 * (j.val : ℝ) + 5 / 2 < 4 * (b : ℝ) - ε) := by
      by_cases hlt : j.val < a
      · have : (j.val : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hlt
        exact Or.inl (by linarith)
      · by_cases hge : b ≤ j.val
        · have : (b : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hge
          exact Or.inr (Or.inl (by linarith))
        · have h1' : (a : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast (show a ≤ j.val by omega)
          have h2' : (j.val : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (show j.val + 1 ≤ b by omega)
          exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))
    exact Set.disjoint_left.1 (disjoint_diskChord_of_nonInterleaving h4g (by positivity)
      (by linarith) hjN (by positivity) hlong_lt hlong_N hni) hp₁ h2
  · have hv_l : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (show 1 ≤ v by omega)
    have hv_r : (v : ℝ) + 1 ≤ (4 * g : ℕ) := by exact_mod_cast (show v + 1 ≤ 4 * g by omega)
    have hni : 4 * (j.val : ℝ) + 5 / 2 < (v : ℝ) - ε ∨
        (v : ℝ) + ε < 4 * (j.val : ℝ) + 1 / 2 ∨
        (4 * (j.val : ℝ) + 1 / 2 < (v : ℝ) - ε ∧ (v : ℝ) + ε < 4 * (j.val : ℝ) + 5 / 2) ∨
        ((v : ℝ) - ε < 4 * (j.val : ℝ) + 1 / 2 ∧ 4 * (j.val : ℝ) + 5 / 2 < (v : ℝ) + ε) := by
      by_cases hle : v ≤ 4 * j.val
      · have : (v : ℝ) ≤ 4 * (j.val : ℝ) := by exact_mod_cast hle
        exact Or.inr (Or.inl (by linarith))
      · by_cases hge : 4 * j.val + 3 ≤ v
        · have : 4 * (j.val : ℝ) + 3 ≤ (v : ℝ) := by exact_mod_cast hge
          exact Or.inl (by linarith)
        · have h1' : 4 * (j.val : ℝ) + 1 ≤ (v : ℝ) := by
            exact_mod_cast (show 4 * j.val + 1 ≤ v by omega)
          have h2' : (v : ℝ) ≤ 4 * (j.val : ℝ) + 2 := by
            exact_mod_cast (show v ≤ 4 * j.val + 2 by omega)
          exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
    exact Set.disjoint_left.1 (disjoint_diskChord_of_nonInterleaving h4g (by positivity)
      (by linarith) hjN (by linarith) (by linarith) (by linarith) hni) hp₁ h2

/-- Disjointness of any two `handleCuffFootprint`s for distinct handles `j₁ ≠ j₂`. -/
theorem disjoint_handleCuffFootprint {g : ℕ} (hg : 2 ≤ g) {j₁ j₂ : Fin g} (hne : j₁ ≠ j₂) :
    Disjoint (handleCuffFootprint g j₁) (handleCuffFootprint g j₂) := by
  have h1N : 4 * (j₁.val : ℝ) + 5 / 2 < (4 * g : ℕ) := by
    have : (j₁.val : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast j₁.isLt
    push_cast; linarith
  have h2N : 4 * (j₂.val : ℝ) + 5 / 2 < (4 * g : ℕ) := by
    have : (j₂.val : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast j₂.isLt
    push_cast; linarith
  refine disjoint_diskChord_of_nonInterleaving (by omega) (by positivity) (by linarith) h1N
    (by positivity) (by linarith) h2N ?_
  rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
  · have : (j₁.val : ℝ) + 1 ≤ (j₂.val : ℝ) := by exact_mod_cast hlt
    exact Or.inl (by linarith)
  · have : (j₂.val : ℝ) + 1 ≤ (j₁.val : ℝ) := by exact_mod_cast hgt
    exact Or.inr (Or.inl (by linarith))

end BlockSpanCurves

end TauCeti.UpperHalfPlane
