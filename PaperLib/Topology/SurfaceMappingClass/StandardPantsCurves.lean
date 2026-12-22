module

public import PaperLib.Topology.SurfaceMappingClass.BlockSpanCurves
public import PaperLib.Topology.SurfaceMappingClass.EquivariantNonLinking

/-!
# Standard Hyperbolic Pants Curves, Pairwise Ultraparallelism, and Non-Separating Triples

This module applies the equivariant curves and monotone disk footprints of `BlockSpanCurves`
together with `EquivariantNonLinking` to establish the complete geometric pants decomposition
inputs for `HyperbolicSurface hg` (`g ≥ 2`):

1. **Standard cuff radii and orbit disjointness**:
   - `prefixRadius m = 1 / (4 * (m + 2))` strictly decreasing in `m` and `< 1 / 4`.
   - `areUltraparallel_smul_handleCuff`: simplicity of every handle cuff axis (every `Γ_g`-conjugate
     outside the cyclic stabilizer is ultraparallel to it).
   - `areUltraparallel_handleCuff_handleCuff`, `areUltraparallel_handleCuff_handleNeck`,
     `areUltraparallel_handleNeck_handleNeck`, `areUltraparallel_handleCuff_prefixNeck`,
     `areUltraparallel_prefixNeck_prefixNeck`: pairwise ultraparallelism of the entire standard
     `3g - 3` cuff system.
2. **All `2g - 2` non-separating pants triples**:
   - `areNonSeparatingTriple_handlePants hg j` for all `g` handle pants (`j : Fin g`),
   - `areNonSeparatingTriple_centralPants hg hm` for all `g - 2` central pants (`m + 2 < g`).
-/

public section

noncomputable section

open Filter Metric MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups Pointwise Real

namespace TauCeti.UpperHalfPlane

/-! ### 1. Standard Prefix Radii and Orbit-Disjointness Helpers -/

section Helpers

/-- Standard radius `1 / (4 * (m + 2))` for the `m`-th prefix neck curve (`0 < r < 1 / 4`). -/
def prefixRadius (m : ℕ) : ℝ := 1 / (4 * ((m : ℝ) + 2))

/-- Unfolding lemma for `prefixRadius`. -/
theorem prefixRadius_def (m : ℕ) : prefixRadius m = 1 / (4 * ((m : ℝ) + 2)) := by rfl

/-- `prefixRadius m` is strictly positive. -/
theorem prefixRadius_pos (m : ℕ) : 0 < prefixRadius m := by
  rw [prefixRadius_def]; positivity

/-- `prefixRadius m` is strictly less than `1 / 4`. -/
theorem prefixRadius_lt_quarter (m : ℕ) : prefixRadius m < 1 / 4 := by
  rw [prefixRadius_def, one_div_lt_one_div (by positivity) (by norm_num)]
  have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

/-- `prefixRadius` is strictly decreasing. -/
theorem prefixRadius_strictAnti {m₁ m₂ : ℕ} (h : m₁ < m₂) : prefixRadius m₂ < prefixRadius m₁ := by
  rw [prefixRadius_def, prefixRadius_def, one_div_lt_one_div (by positivity) (by positivity)]
  have : (m₁ : ℝ) < (m₂ : ℝ) := by exact_mod_cast h
  linarith

/-- Orbit-disjointness of two sets of points in `ℍ` covered by `Γ_g`-translates of disjoint
vertex-free paired disk subsets. -/
private theorem disjoint_range_of_orbit_footprints {g : ℕ} (hg : 2 ≤ g)
    {A B : Set (closedBall (0 : ℂ) 1)} (hAB : Disjoint A B)
    (hnonv : ∀ x ∈ A, ∀ k : Fin (4 * g), x ≠ Homeomorph.MappingClassGroup.polygonArc (4 * g) k
      ⟨0, le_rfl, zero_le_one⟩)
    (hpair : ∀ x ∈ A, diskBoundaryPair g x ∈ A)
    {S T : Set ℍ}
    (hS : ∀ w ∈ S, ∃ (γ : hyperbolicSurfaceGroup hg) (x : closedBall (0 : ℂ) 1),
      x ∈ A ∧ w = (γ : PSL(2, ℝ)) • diskToH hg x)
    (hT : ∀ w ∈ T, ∃ (γ : hyperbolicSurfaceGroup hg) (y : closedBall (0 : ℂ) 1),
      y ∈ B ∧ w = (γ : PSL(2, ℝ)) • diskToH hg y) :
    Disjoint S T := by
  rw [Set.disjoint_left]
  intro w hwS hwT
  obtain ⟨γ₁, x, hx, h1⟩ := hS w hwS
  obtain ⟨γ₂, y, hy, h2⟩ := hT w hwT
  exact disjoint_orbit_of_disjoint_paired_subsets hg hAB hnonv hpair hx hy (h1.symm.trans h2)

/-- Reversing `t ↦ c (-t)` turns a `γ`-equivariant curve into a `γ⁻¹`-equivariant curve. -/
private theorem neg_equivariant_add_one {γ : PSL(2, ℝ)} {c : ℝ → ℍ}
    (hc : ∀ t : ℝ, c (t + 1) = γ • c t) (t : ℝ) :
    c (-(t + 1)) = γ⁻¹ • c (-t) := by
  have h := hc (-(t + 1))
  rw [show -(t + 1) + 1 = -t by ring] at h
  rw [h, inv_smul_smul]

/-- Orbit membership of `handleCuffCurve hg j`. -/
private theorem handleCuffCurve_orb {g : ℕ} (hg : 2 ≤ g) (j : Fin g) :
    ∀ w ∈ Set.range (handleCuffCurve hg j),
      ∃ (γ : hyperbolicSurfaceGroup hg) (x : closedBall (0 : ℂ) 1),
        x ∈ handleCuffFootprint g j ∧ w = (γ : PSL(2, ℝ)) • diskToH hg x := by
  rintro _ ⟨t, rfl⟩
  obtain ⟨n, x, hx, h⟩ := handleCuffCurve_mem_zpow_footprint hg j t
  exact ⟨handleCuff hg j ^ n, x, hx, h⟩

/-- Orbit membership of `blockSpanCurve`. -/
private theorem blockSpanCurve_orb {g : ℕ} (hg : 2 ≤ g) (a b : ℕ) (hab : a < b) (hb : b ≤ g)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∀ w ∈ Set.range (blockSpanCurve hg a b hab hb ε hε0 hε1),
      ∃ (γ : hyperbolicSurfaceGroup hg) (x : closedBall (0 : ℂ) 1),
        x ∈ blockFootprint g a b ε ∧ w = (γ : PSL(2, ℝ)) • diskToH hg x := by
  rintro _ ⟨t, rfl⟩
  exact blockSpanCurve_mem_orbit_footprint hg a b hab hb hε0 hε1 t

/-- Helper: ultraparallelism of any two non-commuting elements of `hyperbolicSurfaceGroup hg`
admitting disjoint continuous equivariant curves. -/
private theorem areUltraparallel_of_surfaceGroup_curves {g : ℕ} (hg : 2 ≤ g)
    {γ₁ γ₂ : hyperbolicSurfaceGroup hg} (hγ₁ : γ₁ ≠ 1) (hγ₂ : γ₂ ≠ 1)
    (hnc : ¬ Commute γ₁ γ₂)
    {c₁ c₂ : ℝ → ℍ}
    (hc₁ : Continuous c₁) (heq₁ : ∀ t : ℝ, c₁ (t + 1) = (γ₁ : PSL(2, ℝ)) • c₁ t)
    (hc₂ : Continuous c₂) (heq₂ : ∀ t : ℝ, c₂ (t + 1) = (γ₂ : PSL(2, ℝ)) • c₂ t)
    (hdisj : Disjoint (Set.range c₁) (Set.range c₂)) :
    AreUltraparallel
      (hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hγ₁))
      (hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hγ₂)) :=
  areUltraparallel_of_disjoint_equivariant_curves
    (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hγ₁)
    (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hγ₂)
    (disjoint_fixedPoints_of_not_commute_surfaceGroup hg hγ₁ hγ₂ hnc)
    hc₁ heq₁ hc₂ heq₂ hdisj

end Helpers

/-! ### 2. Pairwise Ultraparallelism of Standard Cuffs -/

section PairwiseUltraparallel

/-- **Simplicity of handle cuff `j` on `HyperbolicSurface hg`**: for any `γ ∈ Γ_g` not commuting
with `handleCuff hg j`, the translated axis `γ • axis(handleCuff j)` is ultraparallel to
`axis(handleCuff j)`. -/
theorem areUltraparallel_conj_handleCuff {g : ℕ} (hg : 2 ≤ g) (j : Fin g)
    {γ : hyperbolicSurfaceGroup hg}
    (hnc : ¬ Commute (γ * handleCuff hg j * γ⁻¹) (handleCuff hg j)) :
    AreUltraparallel
      (hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg
        (γ := γ * handleCuff hg j * γ⁻¹)
        (by
          intro h
          have h1 : handleCuff hg j = 1 := by
            have := congrArg (fun x ↦ γ⁻¹ * x * γ) h
            simpa [mul_assoc] using this
          exact handleCuff_ne_one hg j h1)))
      (hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg
        (handleCuff_ne_one hg j))) := by
  have hnotpow : ∀ n : ℤ, γ ≠ handleCuff hg j ^ n := by
    intro n heq
    apply hnc
    rw [heq, ← zpow_add_one, ← zpow_neg, ← zpow_add, show n + 1 + -n = 1 by ring, zpow_one]
  let c₁ : ℝ → ℍ := fun t ↦ (γ : PSL(2, ℝ)) • handleCuffCurve hg j t
  have hc₁_eq : ∀ t : ℝ, c₁ (t + 1) =
      ((γ * handleCuff hg j * γ⁻¹ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) • c₁ t := by
    intro t
    dsimp only [c₁]
    rw [handleCuffCurve_add_one, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      mul_smul, mul_smul, inv_smul_smul]
  have hdisj : Disjoint (Set.range c₁) (Set.range (handleCuffCurve hg j)) := by
    have h := disjoint_smul_handleCuffCurve hg j hnotpow
    refine h.mono_left ?_
    rintro _ ⟨t, rfl⟩
    exact ⟨handleCuffCurve hg j t, mem_range_self t, rfl⟩
  have hne : γ * handleCuff hg j * γ⁻¹ ≠ 1 := by
    intro h
    have h1 : handleCuff hg j = 1 := by
      have := congrArg (fun x ↦ γ⁻¹ * x * γ) h
      simpa [mul_assoc] using this
    exact handleCuff_ne_one hg j h1
  exact areUltraparallel_of_surfaceGroup_curves hg hne (handleCuff_ne_one hg j) hnc
    ((continuous_const_smul _).comp (continuous_handleCuffCurve hg j)) hc₁_eq
    (continuous_handleCuffCurve hg j) (handleCuffCurve_add_one hg j) hdisj

/-- Distinct handle cuffs `handleCuff hg j₁` and `handleCuff hg j₂` (`j₁ ≠ j₂`) do not commute. -/
theorem not_commute_handleCuff_handleCuff {g : ℕ} (hg : 2 ≤ g) {j₁ j₂ : Fin g} (hne : j₁ ≠ j₂) :
    ¬ Commute (handleCuff hg j₁) (handleCuff hg j₂) := by
  let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let α : Fin g → Equiv.Perm (Fin 3) := fun _ ↦ 1
  let β : Fin g → Equiv.Perm (Fin 3) := fun k ↦
    if k = Fin.rev j₁ then σ₁ else if k = Fin.rev j₂ then σ₂ else 1
  have hword : TauCeti.SurfaceGroup.orientableWord α β Fin.elim0 = 1 := by
    rw [TauCeti.SurfaceGroup.orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one]
    apply List.prod_eq_one
    intro x hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
    simp [α]
  let φ : hyperbolicSurfaceGroup hg →* Equiv.Perm (Fin 3) :=
    (TauCeti.SurfaceGroup.Orientable.lift α β Fin.elim0 hword).comp
      (surfaceGroupToOrientable hg)
  intro hc
  have h := congrArg φ hc.eq
  have hrev : Fin.rev j₂ ≠ Fin.rev j₁ := fun heq ↦ hne (Fin.rev_injective heq).symm
  simp only [φ, MonoidHom.comp_apply, map_mul, surfaceGroupToOrientable_handleCuff,
    TauCeti.SurfaceGroup.Orientable.lift_b, β, ↓reduceIte, hrev] at h
  have hne_perm : σ₁ * σ₂ ≠ σ₂ * σ₁ := by decide
  exact hne_perm h

/-- Distinct handle cuffs `handleCuff hg j₁` and `handleCuff hg j₂` (`j₁ ≠ j₂`) have
ultraparallel axes. -/
theorem areUltraparallel_handleCuff_handleCuff {g : ℕ} (hg : 2 ≤ g) {j₁ j₂ : Fin g}
    (hne : j₁ ≠ j₂) :
    AreUltraparallel
      (hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg
        (handleCuff_ne_one hg j₁)))
      (hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg
        (handleCuff_ne_one hg j₂))) := by
  have hdisj : Disjoint (Set.range (handleCuffCurve hg j₁)) (Set.range (handleCuffCurve hg j₂)) :=
    disjoint_range_of_orbit_footprints hg (disjoint_handleCuffFootprint hg hne)
      (handleCuffFootprint_nonVertex hg j₁) (handleCuffFootprint_pair_mem hg j₁)
      (handleCuffCurve_orb hg j₁) (handleCuffCurve_orb hg j₂)
  exact areUltraparallel_of_surfaceGroup_curves hg (handleCuff_ne_one hg j₁)
    (handleCuff_ne_one hg j₂) (not_commute_handleCuff_handleCuff hg hne)
    (continuous_handleCuffCurve hg j₁) (handleCuffCurve_add_one hg j₁)
    (continuous_handleCuffCurve hg j₂) (handleCuffCurve_add_one hg j₂) hdisj

/-- Every handle cuff `handleCuff hg j₁` and every handle neck `handleNeck hg j₂` have
ultraparallel axes whenever they do not commute (in particular whenever `j₁ = j₂` or `g ≥ 3`). -/
theorem areUltraparallel_handleCuff_handleNeck {g : ℕ} (hg : 2 ≤ g) (j₁ j₂ : Fin g)
    (hnc : ¬ Commute (handleCuff hg j₁) (handleNeck hg j₂)) :
    AreUltraparallel
      (hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg
        (handleCuff_ne_one hg j₁)))
      (hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg
        (handleNeck_ne_one hg j₂))) := by
  let cNeck := blockSpanCurve hg j₂.val (j₂.val + 1) (by omega) (by omega) (1 / 4)
    (by norm_num) (by norm_num)
  have hneck_eq : ∀ t : ℝ, cNeck (t + 1) = (handleNeck hg j₂ : PSL(2, ℝ)) • cNeck t := fun t ↦ by
    have h := blockSpanCurve_add_one hg j₂.val (j₂.val + 1) (by omega) (by omega) (1 / 4)
      (by norm_num) (by norm_num) t
    rwa [blockNeck_single] at h
  have hdisj : Disjoint (Set.range (handleCuffCurve hg j₁)) (Set.range cNeck) :=
    disjoint_range_of_orbit_footprints hg
      (disjoint_handleCuffFootprint_blockFootprint hg j₁ (by omega) (by omega)
        (by norm_num) (by norm_num))
      (handleCuffFootprint_nonVertex hg j₁) (handleCuffFootprint_pair_mem hg j₁)
      (handleCuffCurve_orb hg j₁)
      (blockSpanCurve_orb hg j₂.val (j₂.val + 1) (by omega) (by omega) (by norm_num) (by norm_num))
  exact areUltraparallel_of_surfaceGroup_curves hg (handleCuff_ne_one hg j₁)
    (handleNeck_ne_one hg j₂) hnc (continuous_handleCuffCurve hg j₁)
    (handleCuffCurve_add_one hg j₁)
    (continuous_blockSpanCurve hg j₂.val (j₂.val + 1) _ _ _ _ _) hneck_eq hdisj

/-- Distinct handle necks `handleNeck hg j₁` and `handleNeck hg j₂` (`j₁ ≠ j₂`) have
ultraparallel axes whenever they do not commute (all pairs for `g ≥ 3`). -/
theorem areUltraparallel_handleNeck_handleNeck {g : ℕ} (hg : 2 ≤ g) {j₁ j₂ : Fin g}
    (hne : j₁ ≠ j₂) (hnc : ¬ Commute (handleNeck hg j₁) (handleNeck hg j₂)) :
    AreUltraparallel
      (hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg
        (handleNeck_ne_one hg j₁)))
      (hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg
        (handleNeck_ne_one hg j₂))) := by
  let c₁ := blockSpanCurve hg j₁.val (j₁.val + 1) (by omega) (by omega) (1 / 4)
    (by norm_num) (by norm_num)
  let c₂ := blockSpanCurve hg j₂.val (j₂.val + 1) (by omega) (by omega) (1 / 4)
    (by norm_num) (by norm_num)
  have heq₁ : ∀ t : ℝ, c₁ (t + 1) = (handleNeck hg j₁ : PSL(2, ℝ)) • c₁ t := fun t ↦ by
    have h := blockSpanCurve_add_one hg j₁.val (j₁.val + 1) (by omega) (by omega) (1 / 4)
      (by norm_num) (by norm_num) t
    rwa [blockNeck_single] at h
  have heq₂ : ∀ t : ℝ, c₂ (t + 1) = (handleNeck hg j₂ : PSL(2, ℝ)) • c₂ t := fun t ↦ by
    have h := blockSpanCurve_add_one hg j₂.val (j₂.val + 1) (by omega) (by omega) (1 / 4)
      (by norm_num) (by norm_num) t
    rwa [blockNeck_single] at h
  have hF : Disjoint (blockFootprint g j₁.val (j₁.val + 1) (1 / 4))
      (blockFootprint g j₂.val (j₂.val + 1) (1 / 4)) := by
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · exact disjoint_blockFootprint hg (by omega) (by omega) (by omega) (by omega)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by omega))
    · exact (disjoint_blockFootprint hg (by omega) (by omega) (by omega) (by omega)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by omega))).symm
  have hdisj : Disjoint (Set.range c₁) (Set.range c₂) :=
    disjoint_range_of_orbit_footprints hg hF
      (blockFootprint_nonVertex hg (by omega) (by omega) (by norm_num) (by norm_num))
      (blockFootprint_pair_mem hg (by omega) (by omega) (by norm_num) (by norm_num))
      (blockSpanCurve_orb hg j₁.val (j₁.val + 1) _ _ _ _)
      (blockSpanCurve_orb hg j₂.val (j₂.val + 1) _ _ _ _)
  exact areUltraparallel_of_surfaceGroup_curves hg (handleNeck_ne_one hg j₁)
    (handleNeck_ne_one hg j₂) hnc
    (continuous_blockSpanCurve hg j₁.val (j₁.val + 1) _ _ _ _ _) heq₁
    (continuous_blockSpanCurve hg j₂.val (j₂.val + 1) _ _ _ _ _) heq₂ hdisj

/-- Distinct prefix necks `prefixNeck hg m₁` and `prefixNeck hg m₂` (`m₁ < m₂`, `m₂ + 1 < g`)
have ultraparallel axes whenever they do not commute. -/
theorem areUltraparallel_prefixNeck_prefixNeck {g : ℕ} (hg : 2 ≤ g) {m₁ m₂ : ℕ}
    (hlt : m₁ < m₂) (hm₂ : m₂ + 1 < g)
    (hnc : ¬ Commute (prefixNeck hg m₁ (by omega)) (prefixNeck hg m₂ (by omega))) :
    AreUltraparallel
      (hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg
        (prefixNeck_ne_one hg (by omega : m₁ + 1 < g))))
      (hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg
        (prefixNeck_ne_one hg hm₂))) := by
  have hr10 := prefixRadius_pos m₁
  have hr11 : prefixRadius m₁ < 1 / 2 := lt_trans (prefixRadius_lt_quarter m₁) (by norm_num)
  have hr20 := prefixRadius_pos m₂
  have hr21 : prefixRadius m₂ < 1 / 2 := lt_trans (prefixRadius_lt_quarter m₂) (by norm_num)
  let c₁ := blockSpanCurve hg 0 (m₁ + 1) (by omega) (by omega) (prefixRadius m₁) hr10 hr11
  let c₂ := blockSpanCurve hg 0 (m₂ + 1) (by omega) (by omega) (prefixRadius m₂) hr20 hr21
  have heq₁ : ∀ t : ℝ, c₁ (t + 1) = (prefixNeck hg m₁ (by omega) : PSL(2, ℝ)) • c₁ t := fun t ↦ by
    have h := blockSpanCurve_add_one hg 0 (m₁ + 1) (by omega) (by omega)
      (prefixRadius m₁) hr10 hr11 t
    rwa [blockNeck_zero_eq_prefixNeck] at h
  have heq₂ : ∀ t : ℝ, c₂ (t + 1) = (prefixNeck hg m₂ (by omega) : PSL(2, ℝ)) • c₂ t := fun t ↦ by
    have h := blockSpanCurve_add_one hg 0 (m₂ + 1) (by omega) (by omega)
      (prefixRadius m₂) hr20 hr21 t
    rwa [blockNeck_zero_eq_prefixNeck] at h
  have hF := disjoint_blockFootprint hg (a₁ := 0) (b₁ := m₁ + 1) (a₂ := 0) (b₂ := m₂ + 1)
    (by omega) (by omega) (by omega) (by omega) hr10 hr11 hr20 hr21
    (Or.inr ⟨le_rfl, by omega, prefixRadius_strictAnti hlt⟩)
  have hdisj : Disjoint (Set.range c₁) (Set.range c₂) :=
    disjoint_range_of_orbit_footprints hg hF
      (blockFootprint_nonVertex hg (by omega) (by omega) hr10 hr11)
      (blockFootprint_pair_mem hg (by omega) (by omega) hr10 hr11)
      (blockSpanCurve_orb hg 0 (m₁ + 1) _ _ _ _)
      (blockSpanCurve_orb hg 0 (m₂ + 1) _ _ _ _)
  exact areUltraparallel_of_surfaceGroup_curves hg (prefixNeck_ne_one hg (by omega))
    (prefixNeck_ne_one hg hm₂) hnc
    (continuous_blockSpanCurve hg 0 (m₁ + 1) _ _ _ _ _) heq₁
    (continuous_blockSpanCurve hg 0 (m₂ + 1) _ _ _ _ _) heq₂ hdisj

end PairwiseUltraparallel

/-! ### 3. All `2g - 2` Non-Separating Standard Pants Triples -/

section StandardPantsTriples

/-- **Handle pants non-separating triple theorem**: for every genus `g ≥ 2` and every handle
`j : Fin g`, the three boundary axes of handle pants `j` — `handleCuff hg j`,
`handleCuffConj hg j`, and `(handleNeck hg j)⁻¹` — form a non-separating pairwise ultraparallel
triple (`AreNonSeparatingTriple`). -/
theorem areNonSeparatingTriple_handlePants {g : ℕ} (hg : 2 ≤ g) (j : Fin g) :
    AreNonSeparatingTriple
      (hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (handleCuff_ne_one hg j)))
      (hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg
        (handleCuffConj_ne_one hg j)))
      (hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg
        (inv_ne_one.2 (handleNeck_ne_one hg j)))) := by
  have hnc := not_commute_triple_of_mul_eq_one (handlePants_mul_eq_one hg j)
    (not_commute_handleCuff_handleCuffConj hg j)
  have hfp01 := disjoint_fixedPoints_of_not_commute_surfaceGroup hg
    (handleCuff_ne_one hg j) (handleCuffConj_ne_one hg j) hnc.1
  have hfp12 := disjoint_fixedPoints_of_not_commute_surfaceGroup hg
    (handleCuffConj_ne_one hg j) (inv_ne_one.2 (handleNeck_ne_one hg j)) hnc.2.1
  have hfp20 := disjoint_fixedPoints_of_not_commute_surfaceGroup hg
    (inv_ne_one.2 (handleNeck_ne_one hg j)) (handleCuff_ne_one hg j) hnc.2.2
  let c₀ : ℝ → ℍ := handleCuffCurve hg j
  let c₁ : ℝ → ℍ := handleCuffConjCurve hg j
  let cNeck : ℝ → ℍ :=
    blockSpanCurve hg j.val (j.val + 1) (by omega) (by omega) (1 / 4) (by norm_num) (by norm_num)
  let c₂ : ℝ → ℍ := fun t ↦ cNeck (-t)
  have hc₂_eq : ∀ t : ℝ, c₂ (t + 1) = (((handleNeck hg j)⁻¹ : hyperbolicSurfaceGroup hg) :
      PSL(2, ℝ)) • c₂ t := fun t ↦ by
    rw [Subgroup.coe_inv]
    refine neg_equivariant_add_one (fun s ↦ ?_) t
    have h := blockSpanCurve_add_one hg j.val (j.val + 1) (by omega) (by omega) (1 / 4)
      (by norm_num) (by norm_num) s
    rwa [blockNeck_single] at h
  have hc₀_orb := handleCuffCurve_orb hg j
  have hc₁_orb : ∀ w ∈ Set.range c₁, ∃ (γ : hyperbolicSurfaceGroup hg) (x : closedBall (0 : ℂ) 1),
      x ∈ handleCuffFootprint g j ∧ w = (γ : PSL(2, ℝ)) • diskToH hg x := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨n, x, hx, h⟩ := handleCuffCurve_mem_zpow_footprint hg j (-t)
    refine ⟨handleDual hg j * handleCuff hg j ^ n, x, hx, ?_⟩
    dsimp only [c₁]
    rw [handleCuffConjCurve_def, h, Subgroup.coe_mul, mul_smul]
  have hc₂_orb : ∀ w ∈ Set.range c₂, ∃ (γ : hyperbolicSurfaceGroup hg) (x : closedBall (0 : ℂ) 1),
      x ∈ blockFootprint g j.val (j.val + 1) (1 / 4) ∧ w = (γ : PSL(2, ℝ)) • diskToH hg x := by
    rintro _ ⟨t, rfl⟩
    exact blockSpanCurve_mem_orbit_footprint hg j.val (j.val + 1) (by omega) (by omega)
      (by norm_num) (by norm_num) (-t)
  have hF_disj := disjoint_handleCuffFootprint_blockFootprint hg j (a := j.val) (b := j.val + 1)
    (by omega) (by omega) (ε := 1 / 4) (by norm_num) (by norm_num)
  have hdisj01 : Disjoint (Set.range c₀) (Set.range c₁) :=
    disjoint_handleCuffCurve_handleCuffConjCurve hg j
  have hdisj12 : Disjoint (Set.range c₁) (Set.range c₂) :=
    disjoint_range_of_orbit_footprints hg hF_disj (handleCuffFootprint_nonVertex hg j)
      (handleCuffFootprint_pair_mem hg j) hc₁_orb hc₂_orb
  have hdisj20 : Disjoint (Set.range c₂) (Set.range c₀) :=
    (disjoint_range_of_orbit_footprints hg hF_disj (handleCuffFootprint_nonVertex hg j)
      (handleCuffFootprint_pair_mem hg j) hc₀_orb hc₂_orb).symm
  -- Basepoint `p = diskToH (4j + 7/2)` and three single-chord witness paths `α₀, α₁, α₂`.
  have hjN : 4 * (j.val : ℝ) + 15 / 4 < (4 * g : ℕ) := by
    have : (j.val : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast j.isLt
    push_cast; linarith
  have hside_mid : (handleDual hg j : PSL(2, ℝ)) •
      diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 3 / 2)) =
      diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 7 / 2)) := by
    have h := surfaceSideGen_smul_diskToH hg ⟨4 * j.val + 1, by omega⟩
      ⟨1 / 2, by norm_num, by norm_num⟩
    have hp : ((commutatorPair g ⟨4 * j.val + 1, by omega⟩ : Fin (4 * g)) : ℝ) =
        4 * (j.val : ℝ) + 3 := by
      simp only [commutatorPair_def]
      have hq : (4 * j.val + 1) / 4 = j.val := by omega
      have hr : (4 * j.val + 1) % 4 = 1 := by omega
      simp only [hq, hr]; push_cast; ring
    have heq : 4 * (j.val : ℝ) + 3 / 2 =
        ((⟨4 * j.val + 1, by omega⟩ : Fin (4 * g)) : ℝ) +
          ((⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1) : ℝ) := by push_cast; ring
    rw [handleDual_def, heq, h, hp]; congr 2; change 4 * (j.val : ℝ) + 3 + (1 - 1 / 2) = _; ring
  have hc0_at1 : c₀ 1 = diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 5 / 2)) :=
    handleCuffCurve_one hg j
  have hc1_at0 : c₁ 0 = (handleDual hg j : PSL(2, ℝ)) •
      diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 1 / 2)) :=
    handleCuffConjCurve_zero hg j
  have hc2_at : c₂ (-(1 / 2 : ℝ)) =
      diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 15 / 4)) := by
    dsimp only [c₂, cNeck]
    rw [neg_neg, blockSpanCurve_half]
    congr 2; push_cast; ring
  let α₀ : Path (diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 7 / 2))) (c₀ 1) :=
    (diskChordPath hg (4 * (j.val : ℝ) + 7 / 2) (4 * (j.val : ℝ) + 5 / 2)).cast rfl hc0_at1
  let α₁ : Path (diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 7 / 2))) (c₁ 0) :=
    (smulPath (handleDual hg j : PSL(2, ℝ))
      (diskChordPath hg (4 * (j.val : ℝ) + 3 / 2) (4 * (j.val : ℝ) + 1 / 2))).cast
        hside_mid.symm hc1_at0
  let α₂ : Path (diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 7 / 2)))
      (c₂ (-(1 / 2 : ℝ))) :=
    (diskChordPath hg (4 * (j.val : ℝ) + 7 / 2) (4 * (j.val : ℝ) + 15 / 4)).cast rfl hc2_at
  -- Helper: any chord `[x, y]` in handle `j` disjoint from `blockFootprint j (j+1) (1/4)`.
  have hdisj_neck_chord (x y : ℝ) (hx : 4 * (j.val : ℝ) + 1 / 4 < x) (hxy : x < y)
      (hy : y < 4 * (j.val : ℝ) + 15 / 4)
      (hcorn : ∀ v : ℕ, 4 * j.val < v → v < 4 * (j.val + 1) →
        y < (v : ℝ) - 1 / 4 ∨ (v : ℝ) + 1 / 4 < x ∨
          (x < (v : ℝ) - 1 / 4 ∧ (v : ℝ) + 1 / 4 < y)) :
      Disjoint (blockFootprint g j.val (j.val + 1) (1 / 4))
        (Set.range (diskChord (4 * g) x y)) := by
    rw [Set.disjoint_left]
    intro q hq1 hq2
    rw [mem_blockFootprint_iff_chord] at hq1
    have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
    rcases hq1 with hlong | ⟨v, hv1, hv2, hcv⟩
    · refine Set.disjoint_left.1 (disjoint_diskChord_of_nonInterleaving (by omega)
        (by linarith) (by push_cast; linarith) (by push_cast at hjN ⊢; linarith) (by linarith) hxy
        (by linarith) (Or.inr (Or.inr (Or.inl ⟨by linarith, by push_cast; linarith⟩)))) hlong hq2
    · have hv_l : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (show 1 ≤ v by omega)
      have hv_r : (v : ℝ) + 1 ≤ (4 * g : ℕ) := by exact_mod_cast (show v + 1 ≤ 4 * g by omega)
      have hni := hcorn v hv1 hv2
      refine Set.disjoint_left.1 (disjoint_diskChord_of_nonInterleaving (by omega) (by linarith)
        (by linarith) (by linarith) (by linarith) hxy (by linarith) ?_) hcv hq2
      rcases hni with h | h | ⟨h1, h2⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
  -- 6 witness disjointness checks:
  have hα01 : Disjoint (Set.range α₀) (Set.range c₁) := by
    rw [Set.disjoint_left]
    rintro w ⟨u, rfl⟩ hw1
    by_cases hu1 : (u : ℝ) = 1
    · have hval : α₀ u = c₀ 1 := by
        have hu : u = 1 := Subtype.ext hu1
        rw [hu]; exact α₀.target
      rw [hval] at hw1
      exact Set.disjoint_left.1 hdisj01 (mem_range_self 1) hw1
    · obtain ⟨γ, z, hz, hzw⟩ := hc₁_orb _ hw1
      have hu_lt : (u : ℝ) < 1 := lt_of_le_of_ne u.property.2 hu1
      have hnot : diskChord (4 * g) (4 * (j.val : ℝ) + 7 / 2) (4 * (j.val : ℝ) + 5 / 2) u ∉
          handleCuffFootprint g j := by
        rw [handleCuffFootprint_def]
        rintro ⟨v, hv⟩
        have h0 := affineChordSep_diskChord_eq_zero (4 * g) (4 * (j.val : ℝ) + 1 / 2)
          (4 * (j.val : ℝ) + 5 / 2) v
        rw [hv, diskChord_val, affineChordSep_convex] at h0
        have hnegx := affineChordSep_diskBoundaryPt_neg (N := 4 * g) (by omega)
          (x₁ := 4 * (j.val : ℝ) + 1 / 2) (y₁ := 4 * (j.val : ℝ) + 5 / 2)
          (x := 4 * (j.val : ℝ) + 7 / 2) (by positivity) (by linarith) (by linarith)
          (by positivity) (by linarith) (Or.inl (by linarith))
        have hzy : affineChordSep (2 * Real.pi * (4 * (j.val : ℝ) + 1 / 2) / (4 * g : ℕ))
            (2 * Real.pi * (4 * (j.val : ℝ) + 5 / 2) / (4 * g : ℕ))
            (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 5 / 2) : ℂ) = 0 := by
          rw [diskBoundaryPt_eq_exp, affineChordSep_exp_right]
        rw [hzy, mul_zero, add_zero] at h0
        have hpos : 0 < 1 - (u : ℝ) := sub_pos.2 hu_lt
        nlinarith
      have hsub : Disjoint (handleCuffFootprint g j)
          {diskChord (4 * g) (4 * (j.val : ℝ) + 7 / 2) (4 * (j.val : ℝ) + 5 / 2) u} :=
        Set.disjoint_singleton_right.2 hnot
      have hαu : α₀ u = diskToH hg
          (diskChord (4 * g) (4 * (j.val : ℝ) + 7 / 2) (4 * (j.val : ℝ) + 5 / 2) u) := by
        dsimp only [α₀]; rw [Path.cast_coe, diskChordPath_apply]
      exact disjoint_orbit_of_disjoint_paired_subsets hg hsub
        (handleCuffFootprint_nonVertex hg j) (handleCuffFootprint_pair_mem hg j)
        (γ₁ := γ) (γ₂ := 1) hz (mem_singleton _) (by
          rw [OneMemClass.coe_one, one_smul, ← hαu]; exact hzw.symm)
  have hα02 : Disjoint (Set.range α₀) (Set.range c₂) := by
    refine (disjoint_range_of_orbit_footprints hg
      (hdisj_neck_chord (4 * (j.val : ℝ) + 5 / 2) (4 * (j.val : ℝ) + 7 / 2)
        (by linarith) (by linarith) (by linarith) fun v hv1 hv2 ↦ by
          have : v = 4 * j.val + 1 ∨ v = 4 * j.val + 2 ∨ v = 4 * j.val + 3 := by omega
          rcases this with rfl | rfl | rfl
          · exact Or.inr (Or.inl (by push_cast; linarith))
          · exact Or.inr (Or.inl (by push_cast; linarith))
          · exact Or.inr (Or.inr ⟨by push_cast; linarith, by push_cast; linarith⟩))
      (blockFootprint_nonVertex hg (by omega) (by omega) (by norm_num) (by norm_num))
      (blockFootprint_pair_mem hg (by omega) (by omega) (by norm_num) (by norm_num))
      hc₂_orb ?_).symm
    rintro _ ⟨u, rfl⟩
    refine ⟨1, diskChord (4 * g) (4 * (j.val : ℝ) + 5 / 2) (4 * (j.val : ℝ) + 7 / 2)
      (Homeomorph.MappingClassGroup.flipUnit u), mem_range_self _, ?_⟩
    rw [OneMemClass.coe_one, one_smul, diskChord_flipUnit]
    dsimp only [α₀]; rw [Path.cast_coe, diskChordPath_apply]
  have hα10 : Disjoint (Set.range α₁) (Set.range c₀) := by
    rw [Set.disjoint_left]
    rintro w ⟨u, rfl⟩ hw0
    by_cases hu1 : (u : ℝ) = 1
    · have hval : α₁ u = c₁ 0 := by
        have hu : u = 1 := Subtype.ext hu1
        rw [hu]; exact α₁.target
      rw [hval] at hw0
      exact Set.disjoint_left.1 hdisj01 hw0 (mem_range_self 0)
    · obtain ⟨γ, z, hz, hzw⟩ := hc₀_orb _ hw0
      have hu_lt : (u : ℝ) < 1 := lt_of_le_of_ne u.property.2 hu1
      have hnot : diskChord (4 * g) (4 * (j.val : ℝ) + 3 / 2) (4 * (j.val : ℝ) + 1 / 2) u ∉
          handleCuffFootprint g j := by
        rw [handleCuffFootprint_def]
        rintro ⟨v, hv⟩
        have h0 := affineChordSep_diskChord_eq_zero (4 * g) (4 * (j.val : ℝ) + 1 / 2)
          (4 * (j.val : ℝ) + 5 / 2) v
        rw [hv, diskChord_val, affineChordSep_convex] at h0
        have hposx := affineChordSep_diskBoundaryPt_pos (N := 4 * g) (by omega)
          (x₁ := 4 * (j.val : ℝ) + 1 / 2) (y₁ := 4 * (j.val : ℝ) + 5 / 2)
          (x := 4 * (j.val : ℝ) + 3 / 2) (by positivity) (by linarith) (by linarith) (by linarith)
        have hzy : affineChordSep (2 * Real.pi * (4 * (j.val : ℝ) + 1 / 2) / (4 * g : ℕ))
            (2 * Real.pi * (4 * (j.val : ℝ) + 5 / 2) / (4 * g : ℕ))
            (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 1 / 2) : ℂ) = 0 := by
          rw [diskBoundaryPt_eq_exp, affineChordSep_exp_left]
        rw [hzy, mul_zero, add_zero] at h0
        have hpos : 0 < 1 - (u : ℝ) := sub_pos.2 hu_lt
        nlinarith
      have hsub : Disjoint (handleCuffFootprint g j)
          {diskChord (4 * g) (4 * (j.val : ℝ) + 3 / 2) (4 * (j.val : ℝ) + 1 / 2) u} :=
        Set.disjoint_singleton_right.2 hnot
      have hαu : α₁ u = (handleDual hg j : PSL(2, ℝ)) • diskToH hg
          (diskChord (4 * g) (4 * (j.val : ℝ) + 3 / 2) (4 * (j.val : ℝ) + 1 / 2) u) := by
        dsimp only [α₁]; rw [Path.cast_coe, smulPath_apply, diskChordPath_apply]
      exact disjoint_orbit_of_disjoint_paired_subsets hg hsub
        (handleCuffFootprint_nonVertex hg j) (handleCuffFootprint_pair_mem hg j)
        (γ₁ := γ) (γ₂ := handleDual hg j) hz (mem_singleton _) (by rw [← hαu]; exact hzw.symm)
  have hα12 : Disjoint (Set.range α₁) (Set.range c₂) := by
    refine (disjoint_range_of_orbit_footprints hg
      (hdisj_neck_chord (4 * (j.val : ℝ) + 1 / 2) (4 * (j.val : ℝ) + 3 / 2)
        (by linarith) (by linarith) (by linarith) fun v hv1 hv2 ↦ by
          have : v = 4 * j.val + 1 ∨ v = 4 * j.val + 2 ∨ v = 4 * j.val + 3 := by omega
          rcases this with rfl | rfl | rfl
          · exact Or.inr (Or.inr ⟨by push_cast; linarith, by push_cast; linarith⟩)
          · exact Or.inl (by push_cast; linarith)
          · exact Or.inl (by push_cast; linarith))
      (blockFootprint_nonVertex hg (by omega) (by omega) (by norm_num) (by norm_num))
      (blockFootprint_pair_mem hg (by omega) (by omega) (by norm_num) (by norm_num))
      hc₂_orb ?_).symm
    rintro _ ⟨u, rfl⟩
    refine ⟨handleDual hg j, diskChord (4 * g) (4 * (j.val : ℝ) + 1 / 2) (4 * (j.val : ℝ) + 3 / 2)
      (Homeomorph.MappingClassGroup.flipUnit u), mem_range_self _, ?_⟩
    rw [diskChord_flipUnit]; dsimp only [α₁]
    rw [Path.cast_coe, smulPath_apply, diskChordPath_apply]
  have hα2_disj_cuff : Disjoint (handleCuffFootprint g j)
      (Set.range (diskChord (4 * g) (4 * (j.val : ℝ) + 7 / 2) (4 * (j.val : ℝ) + 15 / 4))) := by
    rw [handleCuffFootprint_def]
    exact disjoint_diskChord_of_nonInterleaving (by omega) (by positivity) (by linarith)
      (by linarith) (by positivity) (by linarith) hjN (Or.inl (by linarith))
  have hα2_orb : ∀ w ∈ Set.range α₂, ∃ (γ : hyperbolicSurfaceGroup hg) (x : closedBall (0 : ℂ) 1),
      x ∈ Set.range (diskChord (4 * g) (4 * (j.val : ℝ) + 7 / 2) (4 * (j.val : ℝ) + 15 / 4)) ∧
      w = (γ : PSL(2, ℝ)) • diskToH hg x := by
    rintro _ ⟨u, rfl⟩
    refine ⟨1, _, mem_range_self u, ?_⟩
    rw [OneMemClass.coe_one, one_smul]; dsimp only [α₂]; rw [Path.cast_coe, diskChordPath_apply]
  have hα20 : Disjoint (Set.range α₂) (Set.range c₀) :=
    (disjoint_range_of_orbit_footprints hg hα2_disj_cuff (handleCuffFootprint_nonVertex hg j)
      (handleCuffFootprint_pair_mem hg j) hc₀_orb hα2_orb).symm
  have hα21 : Disjoint (Set.range α₂) (Set.range c₁) :=
    (disjoint_range_of_orbit_footprints hg hα2_disj_cuff (handleCuffFootprint_nonVertex hg j)
      (handleCuffFootprint_pair_mem hg j) hc₁_orb hα2_orb).symm
  exact areNonSeparatingTriple_of_connected_witness
    (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (handleCuff_ne_one hg j))
    (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (handleCuffConj_ne_one hg j))
    (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (inv_ne_one.2 (handleNeck_ne_one hg j)))
    hfp01 hfp12 hfp20
    (continuous_handleCuffCurve hg j) (handleCuffCurve_add_one hg j)
    (continuous_handleCuffConjCurve hg j) (handleCuffConjCurve_add_one hg j)
    ((continuous_blockSpanCurve hg j.val (j.val + 1) (by omega) (by omega) (1 / 4)
      (by norm_num) (by norm_num)).comp continuous_neg) hc₂_eq
    hdisj01 hdisj12 hdisj20 α₀ α₁ α₂ hα01 hα02 hα10 hα12 hα20 hα21

/-- **Central pants non-separating triple theorem**: for every genus `g ≥ 3` and every `m` with
`m + 2 < g`, the three boundary axes of central pants `m` — `prefixNeck hg m`,
`handleNeck hg ⟨m + 1, _⟩`, and `(prefixNeck hg (m + 1))⁻¹` — form a non-separating pairwise
ultraparallel triple (`AreNonSeparatingTriple`). -/
theorem areNonSeparatingTriple_centralPants {g : ℕ} (hg : 2 ≤ g) {m : ℕ} (hm : m + 2 < g) :
    AreNonSeparatingTriple
      (hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg
        (prefixNeck_ne_one hg (by omega : m + 1 < g))))
      (hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg
        (handleNeck_ne_one hg ⟨m + 1, by omega⟩)))
      (hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg
        (inv_ne_one.2 (prefixNeck_ne_one hg hm)))) := by
  have hnc := not_commute_triple_of_mul_eq_one (centralPants_mul_eq_one hg m (by omega))
    (not_commute_prefixNeck_handleNeck hg hm)
  have hfp01 := disjoint_fixedPoints_of_not_commute_surfaceGroup hg
    (prefixNeck_ne_one hg (by omega : m + 1 < g)) (handleNeck_ne_one hg ⟨m + 1, by omega⟩) hnc.1
  have hfp12 := disjoint_fixedPoints_of_not_commute_surfaceGroup hg
    (handleNeck_ne_one hg ⟨m + 1, by omega⟩) (inv_ne_one.2 (prefixNeck_ne_one hg hm)) hnc.2.1
  have hfp20 := disjoint_fixedPoints_of_not_commute_surfaceGroup hg
    (inv_ne_one.2 (prefixNeck_ne_one hg hm)) (prefixNeck_ne_one hg (by omega : m + 1 < g)) hnc.2.2
  let r₀ : ℝ := prefixRadius m
  let r₁ : ℝ := 1 / 4
  let r₂ : ℝ := prefixRadius (m + 1)
  have hr₀0 : 0 < r₀ := prefixRadius_pos m
  have hr₀1 : r₀ < 1 / 4 := prefixRadius_lt_quarter m
  have hr₀_half : r₀ < 1 / 2 := lt_trans hr₀1 (by norm_num)
  have hr₂0 : 0 < r₂ := prefixRadius_pos (m + 1)
  have hr₂_lt : r₂ < r₀ := prefixRadius_strictAnti (Nat.lt_succ_self m)
  have hr₂_half : r₂ < 1 / 2 := lt_trans hr₂_lt hr₀_half
  let c₀ : ℝ → ℍ := blockSpanCurve hg 0 (m + 1) (by omega) (by omega) r₀ hr₀0 hr₀_half
  let c₁ : ℝ → ℍ :=
    blockSpanCurve hg (m + 1) (m + 2) (by omega) (by omega) r₁ (by norm_num) (by norm_num)
  let c₂_pos : ℝ → ℍ := blockSpanCurve hg 0 (m + 2) (by omega) (by omega) r₂ hr₂0 hr₂_half
  let c₂ : ℝ → ℍ := fun t ↦ c₂_pos (-t)
  have hc₀_eq : ∀ t : ℝ, c₀ (t + 1) = (prefixNeck hg m (by omega) : PSL(2, ℝ)) • c₀ t := fun t ↦ by
    have h := blockSpanCurve_add_one hg 0 (m + 1) (by omega) (by omega) r₀ hr₀0 hr₀_half t
    rwa [blockNeck_zero_eq_prefixNeck] at h
  have hc₁_eq : ∀ t : ℝ, c₁ (t + 1) =
      (handleNeck hg ⟨m + 1, by omega⟩ : PSL(2, ℝ)) • c₁ t := fun t ↦ by
    have h := blockSpanCurve_add_one hg (m + 1) (m + 2) (by omega) (by omega) r₁
      (by norm_num) (by norm_num) t
    have hs := blockNeck_single hg ⟨m + 1, by omega⟩
    dsimp only at hs
    rwa [hs] at h
  have hc₂_eq : ∀ t : ℝ, c₂ (t + 1) =
      (((prefixNeck hg (m + 1) (by omega))⁻¹ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) • c₂ t := by
    intro t; rw [Subgroup.coe_inv]
    refine neg_equivariant_add_one (fun s ↦ ?_) t
    have h := blockSpanCurve_add_one hg 0 (m + 2) (by omega) (by omega) r₂ hr₂0 hr₂_half s
    rwa [blockNeck_zero_eq_prefixNeck] at h
  have hc₀_orb := blockSpanCurve_orb hg 0 (m + 1) (by omega) (by omega) hr₀0 hr₀_half
  have hc₁_orb := blockSpanCurve_orb hg (m + 1) (m + 2) (by omega) (by omega)
    (ε := r₁) (by norm_num) (by norm_num)
  have hc₂_orb : ∀ w ∈ Set.range c₂, ∃ (γ : hyperbolicSurfaceGroup hg) (x : closedBall (0 : ℂ) 1),
      x ∈ blockFootprint g 0 (m + 2) r₂ ∧ w = (γ : PSL(2, ℝ)) • diskToH hg x := by
    rintro _ ⟨t, rfl⟩
    exact blockSpanCurve_mem_orbit_footprint hg 0 (m + 2) (by omega) (by omega) hr₂0 hr₂_half (-t)
  have hF01 := disjoint_blockFootprint hg (a₁ := 0) (b₁ := m + 1) (a₂ := m + 1) (b₂ := m + 2)
    (by omega) (by omega) (by omega) (by omega) hr₀0 hr₀_half (by norm_num : (0 : ℝ) < r₁)
    (by norm_num : r₁ < 1 / 2) (Or.inl le_rfl)
  have hF12 := disjoint_blockFootprint hg (a₁ := m + 1) (b₁ := m + 2) (a₂ := 0) (b₂ := m + 2)
    (by omega) (by omega) (by omega) (by omega) (by norm_num : (0 : ℝ) < r₁)
    (by norm_num : r₁ < 1 / 2) hr₂0 hr₂_half
    (Or.inr ⟨Nat.zero_le _, le_rfl, by dsimp [r₁]; linarith⟩)
  have hF02 := disjoint_blockFootprint hg (a₁ := 0) (b₁ := m + 1) (a₂ := 0) (b₂ := m + 2)
    (by omega) (by omega) (by omega) (by omega) hr₀0 hr₀_half hr₂0 hr₂_half
    (Or.inr ⟨le_rfl, by omega, hr₂_lt⟩)
  have hdisj01 : Disjoint (Set.range c₀) (Set.range c₁) :=
    disjoint_range_of_orbit_footprints hg hF01
      (blockFootprint_nonVertex hg (by omega) (by omega) hr₀0 hr₀_half)
      (blockFootprint_pair_mem hg (by omega) (by omega) hr₀0 hr₀_half) hc₀_orb hc₁_orb
  have hdisj12 : Disjoint (Set.range c₁) (Set.range c₂) :=
    disjoint_range_of_orbit_footprints hg hF12
      (blockFootprint_nonVertex hg (by omega) (by omega) (by norm_num : (0 : ℝ) < r₁)
        (by norm_num : r₁ < 1 / 2))
      (blockFootprint_pair_mem hg (by omega) (by omega) (by norm_num : (0 : ℝ) < r₁)
        (by norm_num : r₁ < 1 / 2)) hc₁_orb hc₂_orb
  have hdisj20 : Disjoint (Set.range c₂) (Set.range c₀) :=
    (disjoint_range_of_orbit_footprints hg hF02
      (blockFootprint_nonVertex hg (by omega) (by omega) hr₀0 hr₀_half)
      (blockFootprint_pair_mem hg (by omega) (by omega) hr₀0 hr₀_half) hc₀_orb hc₂_orb).symm
  -- Three target points on `c₀, c₁, c₂` and midpoint witness `ptMid = diskSegment ptA ptB (1/2)`:
  let ua : ℝ := 4 * ((m + 1 : ℕ) : ℝ) - r₀
  let ub : ℝ := 4 * ((m + 1 : ℕ) : ℝ) + r₁
  let uc : ℝ := 4 * ((m + 2 : ℕ) : ℝ) - r₂
  let ptA : closedBall (0 : ℂ) 1 := diskBoundaryPt (4 * g) ua
  let ptB : closedBall (0 : ℂ) 1 := diskBoundaryPt (4 * g) ub
  let ptC : closedBall (0 : ℂ) 1 := diskBoundaryPt (4 * g) uc
  let ptMid : closedBall (0 : ℂ) 1 := diskSegment ptA ptB ⟨1 / 2, by norm_num, by norm_num⟩
  have hucN : uc < (4 * g : ℕ) := by
    have : ((m + 2 : ℕ) : ℝ) ≤ (g : ℝ) := by exact_mod_cast (show m + 2 ≤ g by omega)
    dsimp [uc]; push_cast at *; linarith
  have hua0 : 0 < ua := by
    have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
    dsimp [ua]; linarith
  have huc0 : 0 ≤ uc := by
    have : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m + 2 by omega)
    dsimp [uc]; linarith
  have hc0_t : c₀ (1 / 2) = diskToH hg ptA :=
    blockSpanCurve_half hg 0 (m + 1) (by omega) (by omega) r₀ hr₀0 hr₀_half
  have hc1_t : c₁ 0 = diskToH hg ptB :=
    blockSpanCurve_zero hg (m + 1) (m + 2) (by omega) (by omega) r₁ (by norm_num) (by norm_num)
  have hc2_t : c₂ (-(1 / 2 : ℝ)) = diskToH hg ptC := by
    change c₂_pos (-(-(1 / 2 : ℝ))) = _
    rw [neg_neg]
    exact blockSpanCurve_half hg 0 (m + 2) (by omega) (by omega) r₂ hr₂0 hr₂_half
  let α₀ : Path (diskToH hg ptMid) (c₀ (1 / 2)) :=
    (diskSegmentPath hg ptMid ptA).cast rfl hc0_t
  let α₁ : Path (diskToH hg ptMid) (c₁ 0) :=
    (diskSegmentPath hg ptMid ptB).cast rfl hc1_t
  let α₂ : Path (diskToH hg ptMid) (c₂ (-(1 / 2 : ℝ))) :=
    (diskSegmentPath hg ptMid ptC).cast rfl hc2_t
  -- Affine separation inequalities for chords of `F₀` and `F₁`:
  have hsep_neg_of_le_ua (x y : ℝ) (hx0 : 0 ≤ x) (hxy : x < y) (hy : y ≤ ua) :
      affineChordSep (2 * Real.pi * x / (4 * g : ℕ))
        (2 * Real.pi * y / (4 * g : ℕ)) (ptA : ℂ) ≤ 0 ∧
      affineChordSep (2 * Real.pi * x / (4 * g : ℕ))
        (2 * Real.pi * y / (4 * g : ℕ)) (ptB : ℂ) < 0 ∧
      affineChordSep (2 * Real.pi * x / (4 * g : ℕ))
        (2 * Real.pi * y / (4 * g : ℕ)) (ptC : ℂ) < 0 := by
    have hyN : y < (4 * g : ℕ) := by dsimp [ua, uc] at *; push_cast at *; linarith
    refine ⟨?_, affineChordSep_diskBoundaryPt_neg (by omega) hx0 hxy hyN
        (by dsimp [ub, r₁]; linarith) (by dsimp [ub, uc, r₁] at *; push_cast at *; linarith)
        (Or.inl (by dsimp [ua, ub, r₁] at *; linarith)),
      affineChordSep_diskBoundaryPt_neg (by omega) hx0 hxy hyN huc0 hucN
        (Or.inl (by dsimp [ua, uc] at *; push_cast at *; linarith))⟩
    rcases lt_or_eq_of_le hy with hlt | rfl
    · exact (affineChordSep_diskBoundaryPt_neg (by omega) hx0 hxy hyN hua0.le
        (by dsimp [ua, uc] at *; push_cast at *; linarith) (Or.inl hlt)).le
    · rw [show (ptA : ℂ) = (diskBoundaryPt (4 * g) ua : ℂ) from rfl, diskBoundaryPt_eq_exp,
        affineChordSep_exp_right]
  have hsep_neg_of_ub_le (x y : ℝ) (hx : ub ≤ x) (hxy : x < y) (hy : y < uc) :
      affineChordSep (2 * Real.pi * x / (4 * g : ℕ))
        (2 * Real.pi * y / (4 * g : ℕ)) (ptA : ℂ) < 0 ∧
      affineChordSep (2 * Real.pi * x / (4 * g : ℕ))
        (2 * Real.pi * y / (4 * g : ℕ)) (ptB : ℂ) ≤ 0 ∧
      affineChordSep (2 * Real.pi * x / (4 * g : ℕ))
        (2 * Real.pi * y / (4 * g : ℕ)) (ptC : ℂ) < 0 := by
    have hx0 : 0 ≤ x := by dsimp [ub, r₁] at *; linarith
    have hyN : y < (4 * g : ℕ) := lt_trans hy hucN
    refine ⟨affineChordSep_diskBoundaryPt_neg (by omega) hx0 hxy hyN hua0.le
        (by dsimp [ua, uc] at *; push_cast at *; linarith)
        (Or.inr (by dsimp [ua, ub, r₁] at *; linarith)),
      ?_, affineChordSep_diskBoundaryPt_neg (by omega) hx0 hxy hyN huc0 hucN (Or.inl hy)⟩
    rcases lt_or_eq_of_le hx with hlt | rfl
    · exact (affineChordSep_diskBoundaryPt_neg (by omega) hx0 hxy hyN (by dsimp [ub, r₁]; linarith)
        (by dsimp [ub, uc, r₁] at *; push_cast at *; linarith) (Or.inr hlt)).le
    · rw [show (ptB : ℂ) = (diskBoundaryPt (4 * g) ub : ℂ) from rfl, diskBoundaryPt_eq_exp,
        affineChordSep_exp_left]
  have hF0_chord : ∀ q ∈ blockFootprint g 0 (m + 1) r₀,
      ∃ x y : ℝ, 0 ≤ x ∧ x < y ∧ y ≤ ua ∧ q ∈ Set.range (diskChord (4 * g) x y) := by
    intro q hq
    rw [mem_blockFootprint_iff_chord] at hq
    rcases hq with hlong | ⟨v, hv1, hv2, hv⟩
    · refine ⟨4 * ((0 : ℕ) : ℝ) + r₀, 4 * ((m + 1 : ℕ) : ℝ) - r₀, by push_cast; linarith, ?_,
        le_rfl, hlong⟩
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
      push_cast at *; linarith
    · have hv_l : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (show 1 ≤ v by omega)
      have hv_r : (v : ℝ) + 1 ≤ 4 * ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show v + 1 ≤ 4 * (m + 1) by omega)
      exact ⟨(v : ℝ) - r₀, (v : ℝ) + r₀, by linarith, by linarith, by dsimp [ua]; linarith, hv⟩
  have hF1_chord : ∀ q ∈ blockFootprint g (m + 1) (m + 2) r₁,
      ∃ x y : ℝ, ub ≤ x ∧ x < y ∧ y < uc ∧ q ∈ Set.range (diskChord (4 * g) x y) := by
    intro q hq
    rw [mem_blockFootprint_iff_chord] at hq
    rcases hq with hlong | ⟨v, hv1, hv2, hv⟩
    · exact ⟨4 * ((m + 1 : ℕ) : ℝ) + r₁, 4 * ((m + 2 : ℕ) : ℝ) - r₁, le_rfl,
        by dsimp [r₁]; push_cast; linarith, by dsimp [uc, r₁]; linarith, hlong⟩
    · have hv_l : 4 * ((m + 1 : ℕ) : ℝ) + 1 ≤ (v : ℝ) := by
        exact_mod_cast (show 4 * (m + 1) + 1 ≤ v by omega)
      have hv_r : (v : ℝ) + 1 ≤ 4 * ((m + 2 : ℕ) : ℝ) := by
        exact_mod_cast (show v + 1 ≤ 4 * (m + 2) by omega)
      exact ⟨(v : ℝ) - r₁, (v : ℝ) + r₁, by dsimp [ub, r₁]; linarith, by dsimp [r₁]; linarith,
        by dsimp [uc, r₁]; linarith, hv⟩
  have hF2_disj_AB : Disjoint (blockFootprint g 0 (m + 2) r₂)
      (Set.range (diskChord (4 * g) ua ub)) := by
    rw [Set.disjoint_left]
    intro q hq2 hqAB
    rw [mem_blockFootprint_iff_chord] at hq2
    rcases hq2 with hlong | ⟨v, hv1, hv2, hcv⟩
    · have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m + 2 by omega)
      exact Set.disjoint_left.1 (disjoint_diskChord_of_nonInterleaving (by omega)
        (by push_cast; linarith) (by dsimp [uc] at *; push_cast at hm2 ⊢; linarith) hucN
        hua0.le (by dsimp [ua, ub, r₁]; linarith)
        (by dsimp [ub, uc, r₁] at *; push_cast at *; linarith)
        (Or.inr (Or.inr (Or.inl ⟨by dsimp [ua]; push_cast at hm2 ⊢; linarith,
          by dsimp [ub, uc, r₁] at *; push_cast at *; linarith⟩)))) hlong hqAB
    · have hv_l : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (show 1 ≤ v by omega)
      have hv_r : (v : ℝ) + 1 ≤ (4 * g : ℕ) := by exact_mod_cast (show v + 1 ≤ 4 * g by omega)
      have hni : (v : ℝ) + r₂ < ua ∨ ub < (v : ℝ) - r₂ ∨
          ((v : ℝ) - r₂ < ua ∧ ub < (v : ℝ) + r₂) ∨
          (ua < (v : ℝ) - r₂ ∧ (v : ℝ) + r₂ < ub) := by
        rcases lt_trichotomy v (4 * (m + 1)) with hlt | rfl | hgt
        · have : (v : ℝ) + 1 ≤ 4 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
          exact Or.inl (by dsimp [ua]; linarith)
        · exact Or.inr (Or.inr (Or.inr ⟨by dsimp [ua]; push_cast; linarith,
            by dsimp [ub, r₁]; push_cast; linarith⟩))
        · have : 4 * ((m + 1 : ℕ) : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast hgt
          exact Or.inr (Or.inl (by dsimp [ub, r₁]; linarith))
      exact Set.disjoint_left.1 (disjoint_diskChord_of_nonInterleaving (by omega) (by linarith)
        (by linarith) (by linarith) hua0.le (by dsimp [ua, ub, r₁]; linarith)
        (by dsimp [ub, uc, r₁] at *; push_cast at *; linarith) hni) hcv hqAB
  have hsegA_sub : Set.range (diskSegment ptMid ptA) ⊆ Set.range (diskChord (4 * g) ua ub) := by
    rintro _ ⟨u, rfl⟩
    refine ⟨⟨(1 - (u : ℝ)) / 2, by linarith [u.property.2], by linarith [u.property.1]⟩, ?_⟩
    apply Subtype.ext; simp only [diskChord_val, diskSegment_val, ptMid, ptA, ptB]
    push_cast; ring
  have hsegB_sub : Set.range (diskSegment ptMid ptB) ⊆ Set.range (diskChord (4 * g) ua ub) := by
    rintro _ ⟨u, rfl⟩
    refine ⟨⟨(1 + (u : ℝ)) / 2, by linarith [u.property.1], by linarith [u.property.2]⟩, ?_⟩
    apply Subtype.ext; simp only [diskChord_val, diskSegment_val, ptMid, ptA, ptB]
    push_cast; ring
  have hα0_orb : ∀ w ∈ Set.range α₀, ∃ (γ : hyperbolicSurfaceGroup hg) (x : closedBall (0 : ℂ) 1),
      x ∈ Set.range (diskSegment ptMid ptA) ∧ w = (γ : PSL(2, ℝ)) • diskToH hg x := by
    rintro _ ⟨u, rfl⟩
    refine ⟨1, _, mem_range_self u, ?_⟩
    rw [OneMemClass.coe_one, one_smul]; dsimp only [α₀]; rw [Path.cast_coe, diskSegmentPath_apply]
  have hα1_orb : ∀ w ∈ Set.range α₁, ∃ (γ : hyperbolicSurfaceGroup hg) (x : closedBall (0 : ℂ) 1),
      x ∈ Set.range (diskSegment ptMid ptB) ∧ w = (γ : PSL(2, ℝ)) • diskToH hg x := by
    rintro _ ⟨u, rfl⟩
    refine ⟨1, _, mem_range_self u, ?_⟩
    rw [OneMemClass.coe_one, one_smul]; dsimp only [α₁]; rw [Path.cast_coe, diskSegmentPath_apply]
  have hα2_orb : ∀ w ∈ Set.range α₂, ∃ (γ : hyperbolicSurfaceGroup hg) (x : closedBall (0 : ℂ) 1),
      x ∈ Set.range (diskSegment ptMid ptC) ∧ w = (γ : PSL(2, ℝ)) • diskToH hg x := by
    rintro _ ⟨u, rfl⟩
    refine ⟨1, _, mem_range_self u, ?_⟩
    rw [OneMemClass.coe_one, one_smul]; dsimp only [α₂]; rw [Path.cast_coe, diskSegmentPath_apply]
  have hα01 : Disjoint (Set.range α₀) (Set.range c₁) := by
    refine (disjoint_range_of_orbit_footprints hg ?_
      (blockFootprint_nonVertex hg (by omega) (by omega) (by norm_num : (0 : ℝ) < r₁)
        (by norm_num : r₁ < 1 / 2))
      (blockFootprint_pair_mem hg (by omega) (by omega) (by norm_num : (0 : ℝ) < r₁)
        (by norm_num : r₁ < 1 / 2)) hc₁_orb hα0_orb).symm
    rw [Set.disjoint_left]
    rintro _ hq1 ⟨u, rfl⟩
    obtain ⟨x, y, hx, hxy, hy, ⟨v, hv⟩⟩ := hF1_chord _ hq1
    obtain ⟨hA, hB, -⟩ := hsep_neg_of_ub_le x y hx hxy hy
    have h0 := affineChordSep_diskChord_eq_zero (4 * g) x y v
    rw [hv, diskSegment_val, affineChordSep_convex, diskSegment_val, affineChordSep_convex] at h0
    have hu1 : 0 ≤ 1 - (u : ℝ) := sub_nonneg.2 u.property.2
    have hu2 : 0 ≤ (u : ℝ) := u.property.1
    nlinarith
  have hα02 : Disjoint (Set.range α₀) (Set.range c₂) :=
    (disjoint_range_of_orbit_footprints hg (hF2_disj_AB.mono_right hsegA_sub)
      (blockFootprint_nonVertex hg (by omega) (by omega) hr₂0 hr₂_half)
      (blockFootprint_pair_mem hg (by omega) (by omega) hr₂0 hr₂_half) hc₂_orb hα0_orb).symm
  have hα10 : Disjoint (Set.range α₁) (Set.range c₀) := by
    refine (disjoint_range_of_orbit_footprints hg ?_
      (blockFootprint_nonVertex hg (by omega) (by omega) hr₀0 hr₀_half)
      (blockFootprint_pair_mem hg (by omega) (by omega) hr₀0 hr₀_half) hc₀_orb hα1_orb).symm
    rw [Set.disjoint_left]
    rintro _ hq0 ⟨u, rfl⟩
    obtain ⟨x, y, hx0, hxy, hy, ⟨v, hv⟩⟩ := hF0_chord _ hq0
    obtain ⟨hA, hB, -⟩ := hsep_neg_of_le_ua x y hx0 hxy hy
    have h0 := affineChordSep_diskChord_eq_zero (4 * g) x y v
    rw [hv, diskSegment_val, affineChordSep_convex, diskSegment_val, affineChordSep_convex] at h0
    have hu1 : 0 ≤ 1 - (u : ℝ) := sub_nonneg.2 u.property.2
    have hu2 : 0 ≤ (u : ℝ) := u.property.1
    nlinarith
  have hα12 : Disjoint (Set.range α₁) (Set.range c₂) :=
    (disjoint_range_of_orbit_footprints hg (hF2_disj_AB.mono_right hsegB_sub)
      (blockFootprint_nonVertex hg (by omega) (by omega) hr₂0 hr₂_half)
      (blockFootprint_pair_mem hg (by omega) (by omega) hr₂0 hr₂_half) hc₂_orb hα1_orb).symm
  have hα20 : Disjoint (Set.range α₂) (Set.range c₀) := by
    refine (disjoint_range_of_orbit_footprints hg ?_
      (blockFootprint_nonVertex hg (by omega) (by omega) hr₀0 hr₀_half)
      (blockFootprint_pair_mem hg (by omega) (by omega) hr₀0 hr₀_half) hc₀_orb hα2_orb).symm
    rw [Set.disjoint_left]
    rintro _ hq0 ⟨u, rfl⟩
    obtain ⟨x, y, hx0, hxy, hy, ⟨v, hv⟩⟩ := hF0_chord _ hq0
    obtain ⟨hA, hB, hC⟩ := hsep_neg_of_le_ua x y hx0 hxy hy
    have h0 := affineChordSep_diskChord_eq_zero (4 * g) x y v
    rw [hv, diskSegment_val, affineChordSep_convex, diskSegment_val, affineChordSep_convex] at h0
    have hu1 : 0 ≤ 1 - (u : ℝ) := sub_nonneg.2 u.property.2
    have hu2 : 0 ≤ (u : ℝ) := u.property.1
    by_cases hu0 : (u : ℝ) = 0
    · rw [hu0] at h0; linarith
    · have hupos : 0 < (u : ℝ) := lt_of_le_of_ne hu2 (Ne.symm hu0)
      nlinarith
  have hα21 : Disjoint (Set.range α₂) (Set.range c₁) := by
    refine (disjoint_range_of_orbit_footprints hg ?_
      (blockFootprint_nonVertex hg (by omega) (by omega) (by norm_num : (0 : ℝ) < r₁)
        (by norm_num : r₁ < 1 / 2))
      (blockFootprint_pair_mem hg (by omega) (by omega) (by norm_num : (0 : ℝ) < r₁)
        (by norm_num : r₁ < 1 / 2)) hc₁_orb hα2_orb).symm
    rw [Set.disjoint_left]
    rintro _ hq1 ⟨u, rfl⟩
    obtain ⟨x, y, hx, hxy, hy, ⟨v, hv⟩⟩ := hF1_chord _ hq1
    obtain ⟨hA, hB, hC⟩ := hsep_neg_of_ub_le x y hx hxy hy
    have h0 := affineChordSep_diskChord_eq_zero (4 * g) x y v
    rw [hv, diskSegment_val, affineChordSep_convex, diskSegment_val, affineChordSep_convex] at h0
    have hu1 : 0 ≤ 1 - (u : ℝ) := sub_nonneg.2 u.property.2
    have hu2 : 0 ≤ (u : ℝ) := u.property.1
    by_cases hu0 : (u : ℝ) = 0
    · rw [hu0] at h0; linarith
    · have hupos : 0 < (u : ℝ) := lt_of_le_of_ne hu2 (Ne.symm hu0)
      nlinarith
  exact areNonSeparatingTriple_of_connected_witness
    (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (prefixNeck_ne_one hg (by omega)))
    (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (handleNeck_ne_one hg ⟨m + 1, by omega⟩))
    (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (inv_ne_one.2 (prefixNeck_ne_one hg hm)))
    hfp01 hfp12 hfp20
    (continuous_blockSpanCurve hg 0 (m + 1) _ _ _ _ _) hc₀_eq
    (continuous_blockSpanCurve hg (m + 1) (m + 2) _ _ _ _ _) hc₁_eq
    ((continuous_blockSpanCurve hg 0 (m + 2) _ _ _ _ _).comp continuous_neg) hc₂_eq
    hdisj01 hdisj12 hdisj20 α₀ α₁ α₂ hα01 hα02 hα10 hα12 hα20 hα21

end StandardPantsTriples

end TauCeti.UpperHalfPlane
