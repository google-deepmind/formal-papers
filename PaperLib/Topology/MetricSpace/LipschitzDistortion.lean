module

public import PaperLib.Topology.MetricSpace.BiLipschitzDistortion
public import PaperLib.Topology.MetricSpace.LipschitzSeminorm
public import PaperLib.Topology.Algebra.OrbitSpaceCompact.OrbitalMetric

/-!
# Optimal Lower Lipschitz Constants, Extended Distortion, Weyl's Inequality, and Orbit Quotients

This module develops the quantitative distortion theory of Lipschitz mappings between (pseudo)metric
spaces, Weyl's perturbation inequality for optimal lower and upper Lipschitz bounds into seminormed
additive groups, Lipschitz seminorm invariance under descent to isometric group-action orbit
quotients, and preservation of quotient Lipschitz distortion under coordinatewise approximation in
the Lipschitz closure.

## Main declarations

* `Metric.lowerLipschitzConst`, `Metric.lowerLipschitzConst_def`,
  `Metric.lowerLipschitzConst_nonneg`, `Metric.mul_dist_le_dist_of_lowerLipschitzConst`,
  `Metric.le_lowerLipschitzConst_of_forall`, `Metric.lowerLipschitzConst_le_of_dist_le`,
  `Metric.lowerLipschitzConst_le_lipschitzSeminorm`, `Metric.lowerLipschitzConst_eq_sInf_quotient`,
  `Metric.lipschitzSeminorm_eq_sSup_quotient`: optimal lower Lipschitz constant and difference
  quotient characterizations on nontrivial metric spaces.
* `Metric.lipschitzUpperConst`, `Metric.lipschitzDistortion`, `Metric.one_le_lipschitzDistortion`,
  `Metric.lipschitzDistortion_eq_top_of_not_isLipschitz`,
  `Metric.lipschitzDistortion_eq_top_of_lowerLipschitzConst_eq_zero`,
  `Metric.lipschitzDistortion_lt_top_iff`,
  `Metric.lipschitzDistortion_le_ofReal_iff_isBiLipschitzDistortion`: extended-real upper constant,
  extended-real Lipschitz distortion, and equivalence with `Metric.IsBiLipschitzDistortion`.
* `Metric.lipschitzDistortion_isometry`, `Metric.lipschitzDistortion_smul`,
  `Metric.lowerLipschitzConst_comp_isometry`, `Metric.lipschitzSeminorm_comp_isometry`,
  `Metric.lipschitzDistortion_comp_isometry`: isometries, scaling, and post-composition invariance.
* `Metric.abs_lowerLipschitzConst_sub_le`, `Metric.abs_lipschitzSeminorm_sub_le`,
  `Metric.weyl_lipschitz_ineq`: Weyl's inequality for Lipschitz maps into seminormed groups.
* `Metric.orbitDescend`, `Metric.orbitDescend_mk`,
  `Metric.nontrivial_orbitRelQuotient_iff_not_isPretransitive`,
  `Metric.nontrivial_orbitRelQuotient_of_not_isPretransitive`,
  `Metric.isLipschitz_orbitDescend_iff`, `Metric.lipschitzSeminorm_orbitDescend`: orbit-quotient
  descent and lossless preservation of `Metric.lipschitzSeminorm`.
* `Metric.lipschitzClosure`, `Metric.mem_lipschitzClosure_iff`, `Metric.subset_lipschitzClosure`,
  `Metric.lipschitzClosure_mono`, `Metric.smul_eq_of_mem_lipschitzClosure`,
  `Metric.lipschitzSeminorm_euclidean_le_sqrt_mul_max`,
  `Metric.exists_lipschitzDistortion_lt_of_mem_lipschitzClosure`,
  `Metric.exists_lipschitzDistortion_le_of_mem_lipschitzClosure`: Lipschitz closure calculus and
  preservation of quotient distortion under coordinatewise approximation.
* `Metric.planarStretch`, `Metric.lipschitzDistortion_planarStretch`,
  `Metric.lipschitzDistortion_zero_real`, `Metric.lipschitzDistortion_orbitDescend_abs_eq_one`:
  nontrivial Euclidean, constant, and sign-quotient witnesses.

## Source correspondence

* — `Metric.lowerLipschitzConst`, `Metric.lipschitzDistortion`,
  `Metric.weyl_lipschitz_ineq`, `Metric.lipschitzSeminorm_orbitDescend`,
  `Metric.exists_lipschitzDistortion_lt_of_mem_lipschitzClosure`.
* — `Metric.lowerLipschitzConst`, `Metric.lipschitzUpperConst`,
  `Metric.lipschitzDistortion`.
* — `Metric.mul_dist_le_dist_of_lowerLipschitzConst`,
  `Metric.lowerLipschitzConst_eq_sInf_quotient`, `Metric.lipschitzSeminorm_eq_sSup_quotient`,
  `Metric.lipschitzDistortion_le_ofReal_iff_isBiLipschitzDistortion`,
  `Metric.lipschitzDistortion_isometry`, `Metric.lipschitzDistortion_comp_isometry`,
  `Metric.lipschitzDistortion_smul`.
* — `Metric.abs_lowerLipschitzConst_sub_le`,
  `Metric.abs_lipschitzSeminorm_sub_le`, `Metric.weyl_lipschitz_ineq`.
* — `Metric.orbitDescend`,
  `Metric.nontrivial_orbitRelQuotient_iff_not_isPretransitive`,
  `Metric.isLipschitz_orbitDescend_iff`, `Metric.lipschitzSeminorm_orbitDescend`.
* — `Metric.lipschitzClosure`, `Metric.mem_lipschitzClosure_iff`.
* — `Metric.smul_eq_of_mem_lipschitzClosure`,
  `Metric.lipschitzSeminorm_euclidean_le_sqrt_mul_max`,
  `Metric.exists_lipschitzDistortion_lt_of_mem_lipschitzClosure`,
  `Metric.exists_lipschitzDistortion_le_of_mem_lipschitzClosure`.
* — `Metric.planarStretch`,
  `Metric.lipschitzDistortion_planarStretch`, `Metric.lipschitzDistortion_zero_real`,
  `Metric.lipschitzDistortion_orbitDescend_abs_eq_one`.

## References

* Jameson Cahill, Joseph W. Iverson, Dustin G. Mixon, Nathan Willey, *Approximation theorems in
  bilipschitz invariant theory*, arXiv:2603.23643 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Set
open scoped ENNReal NNReal

namespace Metric

section LowerLipschitz

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Optimal lower Lipschitz constant $\alpha(f) \in \mathbb{R}_{\ge 0}$ of `f : X → Y`, defined as
the supremum of all `a ≥ 0` satisfying `a * dist x y ≤ dist (f x) (f y)` for all `x, y : X`. -/
noncomputable def lowerLipschitzConst (f : X → Y) : ℝ :=
  sSup {a : ℝ | 0 ≤ a ∧ ∀ x y : X, a * dist x y ≤ dist (f x) (f y)}

theorem lowerLipschitzConst_def (f : X → Y) :
    lowerLipschitzConst f = sSup {a : ℝ | 0 ≤ a ∧ ∀ x y : X, a * dist x y ≤ dist (f x) (f y)} := rfl

/-- The optimal lower Lipschitz constant is nonnegative. -/
theorem lowerLipschitzConst_nonneg (f : X → Y) : 0 ≤ lowerLipschitzConst f :=
  Real.sSup_nonneg fun _ ha ↦ ha.1

private lemma lowerLipschitzConst_eq_zero_of_dist_eq_zero (hd : ∀ x y : X, dist x y = 0)
    (f : X → Y) : lowerLipschitzConst f = 0 := by
  have hset : {a : ℝ | 0 ≤ a ∧ ∀ x y : X, a * dist x y ≤ dist (f x) (f y)} = Ici 0 := by
    ext a; simp [hd, dist_nonneg]
  rw [lowerLipschitzConst_def, hset, csSup_of_not_bddAbove (not_bddAbove_Ici (a := (0 : ℝ))),
    Real.sSup_empty]

/-- Totalized-value guard: on a subsingleton domain, `Metric.lowerLipschitzConst f = 0`. -/
theorem lowerLipschitzConst_eq_zero_of_subsingleton [Subsingleton X] (f : X → Y) :
    lowerLipschitzConst f = 0 :=
  lowerLipschitzConst_eq_zero_of_dist_eq_zero (fun x y ↦ by simp [Subsingleton.elim x y]) f

@[simp]
theorem lowerLipschitzConst_const (y : Y) : lowerLipschitzConst (fun _ : X ↦ y) = 0 := by
  by_cases hpos : ∃ x₁ x₂ : X, 0 < dist x₁ x₂
  · obtain ⟨x₁, x₂, hx⟩ := hpos
    refine le_antisymm (csSup_le ⟨0, le_rfl, fun _ _ ↦ by simp⟩ fun a ha ↦ ?_)
      (lowerLipschitzConst_nonneg _)
    exact nonpos_of_mul_nonpos_left (by simpa using ha.2 x₁ x₂) hx
  · exact lowerLipschitzConst_eq_zero_of_dist_eq_zero
      (fun x₁ x₂ ↦ le_antisymm (not_lt.mp fun h ↦ hpos ⟨x₁, x₂, h⟩) dist_nonneg) _

@[simp]
theorem lowerLipschitzConst_zero [Zero Y] : lowerLipschitzConst (0 : X → Y) = 0 :=
  lowerLipschitzConst_const 0

/-- Attainment of `Metric.lowerLipschitzConst`:
`lowerLipschitzConst f * dist x y ≤ dist (f x) (f y)` for all `x, y : X`. -/
theorem mul_dist_le_dist_of_lowerLipschitzConst (f : X → Y) (x y : X) :
    lowerLipschitzConst f * dist x y ≤ dist (f x) (f y) := by
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
  · simp [← h0]
  · exact (le_div_iff₀ hpos).mp <|
      csSup_le ⟨0, le_rfl, fun _ _ ↦ by simp⟩ fun a ha ↦ (le_div_iff₀ hpos).mpr (ha.2 x y)

/-- If `0 < dist x y` and `dist (f x) (f y) ≤ M * dist x y`, then `lowerLipschitzConst f ≤ M`. -/
theorem lowerLipschitzConst_le_of_dist_le {f : X → Y} {x y : X} {M : ℝ} (hxy : 0 < dist x y)
    (hM : dist (f x) (f y) ≤ M * dist x y) : lowerLipschitzConst f ≤ M :=
  le_of_mul_le_mul_right ((mul_dist_le_dist_of_lowerLipschitzConst f x y).trans hM) hxy

/-- Every Lipschitz map satisfies `lowerLipschitzConst f ≤ lipschitzSeminorm f`. -/
theorem lowerLipschitzConst_le_lipschitzSeminorm {f : X → Y} (hf : IsLipschitz f) :
    lowerLipschitzConst f ≤ lipschitzSeminorm f := by
  by_cases hpos : ∃ x y : X, 0 < dist x y
  · obtain ⟨x, y, hxy⟩ := hpos
    exact lowerLipschitzConst_le_of_dist_le hxy (dist_le_lipschitzSeminorm_mul_dist hf x y)
  · rw [lowerLipschitzConst_eq_zero_of_dist_eq_zero
      (fun x y ↦ le_antisymm (not_lt.mp fun h ↦ hpos ⟨x, y, h⟩) dist_nonneg)]
    exact lipschitzSeminorm_nonneg f

end LowerLipschitz

section QuotientCharacterizations

variable {M Y : Type*} [MetricSpace M] [Nontrivial M] [PseudoMetricSpace Y]

/-- On a nontrivial metric space, any global lower multiplier bounds `lowerLipschitzConst f` from
below. -/
theorem le_lowerLipschitzConst_of_forall {f : M → Y} {a : ℝ}
    (h : ∀ x y : M, a * dist x y ≤ dist (f x) (f y)) : a ≤ lowerLipschitzConst f := by
  rcases lt_or_ge a 0 with ha | ha
  · exact ha.le.trans (lowerLipschitzConst_nonneg f)
  · obtain ⟨x₀, y₀, hne⟩ := exists_pair_ne M
    exact le_csSup ⟨dist (f x₀) (f y₀) / dist x₀ y₀,
      fun b hb ↦ (le_div_iff₀ (dist_pos.mpr hne)).mpr (hb.2 x₀ y₀)⟩ ⟨ha, h⟩

theorem le_lowerLipschitzConst_iff {f : M → Y} {a : ℝ} :
    a ≤ lowerLipschitzConst f ↔ ∀ x y : M, a * dist x y ≤ dist (f x) (f y) :=
  ⟨fun hle x y ↦ (mul_le_mul_of_nonneg_right hle dist_nonneg).trans
    (mul_dist_le_dist_of_lowerLipschitzConst f x y), le_lowerLipschitzConst_of_forall⟩

/-- Difference-quotient infimum formula for `Metric.lowerLipschitzConst` on a nontrivial metric
space. -/
theorem lowerLipschitzConst_eq_sInf_quotient (f : M → Y) :
    lowerLipschitzConst f = sInf {r : ℝ | ∃ x y : M, x ≠ y ∧ r = dist (f x) (f y) / dist x y} := by
  let Q : Set ℝ := {r : ℝ | ∃ x y : M, x ≠ y ∧ r = dist (f x) (f y) / dist x y}
  obtain ⟨x₀, y₀, hne₀⟩ := exists_pair_ne M
  have hQ_ne : Q.Nonempty := ⟨dist (f x₀) (f y₀) / dist x₀ y₀, x₀, y₀, hne₀, rfl⟩
  have hQ_bdd : BddBelow Q := ⟨0, by rintro _ ⟨_, _, -, rfl⟩; positivity⟩
  refine le_antisymm (le_csInf hQ_ne fun _ ⟨x, y, hxy, hr⟩ ↦ hr ▸ (le_div_iff₀ (dist_pos.mpr
    hxy)).mpr (mul_dist_le_dist_of_lowerLipschitzConst f x y))
    (le_lowerLipschitzConst_of_forall fun x y ↦ ?_)
  by_cases hxy : x = y
  · subst hxy; simp
  · exact (le_div_iff₀ (dist_pos.mpr hxy)).mp (csInf_le hQ_bdd ⟨x, y, hxy, rfl⟩)

/-- Difference-quotient supremum formula for `Metric.lipschitzSeminorm` of a Lipschitz map on a
nontrivial metric space. -/
theorem lipschitzSeminorm_eq_sSup_quotient {f : M → Y} (hf : IsLipschitz f) :
    lipschitzSeminorm f = sSup {r : ℝ | ∃ x y : M, x ≠ y ∧ r = dist (f x) (f y) / dist x y} := by
  let Q : Set ℝ := {r : ℝ | ∃ x y : M, x ≠ y ∧ r = dist (f x) (f y) / dist x y}
  obtain ⟨x₀, y₀, hne₀⟩ := exists_pair_ne M
  have hQ_ne : Q.Nonempty := ⟨dist (f x₀) (f y₀) / dist x₀ y₀, x₀, y₀, hne₀, rfl⟩
  have hQ_bdd : BddAbove Q := ⟨lipschitzSeminorm f, fun _ ⟨x, y, hxy, hr⟩ ↦ hr ▸
    (div_le_iff₀ (dist_pos.mpr hxy)).mpr (dist_le_lipschitzSeminorm_mul_dist hf x y)⟩
  have hQ_nonneg : 0 ≤ sSup Q := by refine Real.sSup_nonneg ?_; rintro _ ⟨_, _, -, rfl⟩; positivity
  refine le_antisymm (lipschitzSeminorm_le_of_forall hQ_nonneg fun x y ↦ ?_)
    (csSup_le hQ_ne fun _ ⟨x, y, hxy, hr⟩ ↦ hr ▸ (div_le_iff₀ (dist_pos.mpr hxy)).mpr
      (dist_le_lipschitzSeminorm_mul_dist hf x y))
  by_cases hxy : x = y
  · subst hxy; simp
  · exact (div_le_iff₀ (dist_pos.mpr hxy)).mp (le_csSup hQ_bdd ⟨x, y, hxy, rfl⟩)

end QuotientCharacterizations

section LipschitzDistortion

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Extended-real optimal upper Lipschitz constant $\beta(f) \in [0, \infty]$, equal to
`ENNReal.ofReal (lipschitzSeminorm f)` when `f` is Lipschitz and `⊤` otherwise. -/
noncomputable def lipschitzUpperConst (f : X → Y) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (IsLipschitz f) (Classical.propDecidable _) (ENNReal.ofReal (lipschitzSeminorm f)) ⊤

theorem lipschitzUpperConst_def (f : X → Y) :
    lipschitzUpperConst f = @ite ℝ≥0∞ (IsLipschitz f) (Classical.propDecidable _)
      (ENNReal.ofReal (lipschitzSeminorm f)) ⊤ := rfl

/-- Evaluation of `Metric.lipschitzUpperConst` on a Lipschitz map. -/
theorem lipschitzUpperConst_of_isLipschitz {f : X → Y} (hf : IsLipschitz f) :
    lipschitzUpperConst f = ENNReal.ofReal (lipschitzSeminorm f) := ite_eq_left hf

/-- For a non-Lipschitz map `f`, `Metric.lipschitzUpperConst f = ⊤`. -/
theorem lipschitzUpperConst_eq_top_of_not_isLipschitz {f : X → Y} (hf : ¬ IsLipschitz f) :
    lipschitzUpperConst f = ⊤ := ite_eq_right hf

@[simp, grind =]
theorem lipschitzUpperConst_lt_top_iff {f : X → Y} :
    lipschitzUpperConst f < ⊤ ↔ IsLipschitz f := by
  by_cases hf : IsLipschitz f
  · exact ⟨fun _ ↦ hf,
      fun _ ↦ (lipschitzUpperConst_of_isLipschitz hf).trans_lt ENNReal.ofReal_lt_top⟩
  · exact ⟨fun h ↦ False.elim (lt_irrefl ⊤ (lipschitzUpperConst_eq_top_of_not_isLipschitz hf ▸ h)),
      fun h ↦ False.elim (hf h)⟩

/-- Extended-real multiplicative *Lipschitz distortion* $\beta(f) / \alpha(f) \in [0, \infty]$,
equal to `ENNReal.ofReal (lipschitzSeminorm f / lowerLipschitzConst f)` when `f` is Lipschitz with
`0 < lowerLipschitzConst f`, and `⊤` otherwise. -/
noncomputable def lipschitzDistortion (f : X → Y) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (IsLipschitz f ∧ 0 < lowerLipschitzConst f) (Classical.propDecidable _)
    (ENNReal.ofReal (lipschitzSeminorm f / lowerLipschitzConst f)) ⊤

theorem lipschitzDistortion_def (f : X → Y) :
    lipschitzDistortion f = @ite ℝ≥0∞ (IsLipschitz f ∧ 0 < lowerLipschitzConst f)
      (Classical.propDecidable _)
      (ENNReal.ofReal (lipschitzSeminorm f / lowerLipschitzConst f)) ⊤ := rfl

/-- Evaluation of `Metric.lipschitzDistortion` when `IsLipschitz f` and
`0 < lowerLipschitzConst f`. -/
theorem lipschitzDistortion_of_pos {f : X → Y} (hf : IsLipschitz f)
    (hα : 0 < lowerLipschitzConst f) :
    lipschitzDistortion f = ENNReal.ofReal (lipschitzSeminorm f / lowerLipschitzConst f) :=
  ite_eq_left ⟨hf, hα⟩

/-- Any non-Lipschitz map has Lipschitz distortion `⊤`. -/
theorem lipschitzDistortion_eq_top_of_not_isLipschitz {f : X → Y} (hf : ¬ IsLipschitz f) :
    lipschitzDistortion f = ⊤ := ite_eq_right fun h ↦ hf h.1

/-- Any map with `lowerLipschitzConst f = 0` has Lipschitz distortion `⊤`. -/
theorem lipschitzDistortion_eq_top_of_lowerLipschitzConst_eq_zero {f : X → Y}
    (hα : lowerLipschitzConst f = 0) : lipschitzDistortion f = ⊤ :=
  ite_eq_right fun h ↦ by linarith [h.2]

@[simp, grind =]
theorem lipschitzDistortion_lt_top_iff {f : X → Y} :
    lipschitzDistortion f < ⊤ ↔ IsLipschitz f ∧ 0 < lowerLipschitzConst f := by
  by_cases h : IsLipschitz f ∧ 0 < lowerLipschitzConst f
  · exact ⟨fun _ ↦ h, fun _ ↦ (lipschitzDistortion_of_pos h.1 h.2).trans_lt ENNReal.ofReal_lt_top⟩
  · have htop : lipschitzDistortion f = ⊤ := ite_eq_right h
    exact ⟨fun hlt ↦ False.elim (lt_irrefl ⊤ (htop ▸ hlt)), fun hc ↦ False.elim (h hc)⟩

theorem lipschitzDistortion_ne_top_iff {f : X → Y} :
    lipschitzDistortion f ≠ ⊤ ↔ IsLipschitz f ∧ 0 < lowerLipschitzConst f :=
  lt_top_iff_ne_top.symm.trans lipschitzDistortion_lt_top_iff

/-- Every map between pseudometric spaces has Lipschitz distortion at least `1`. -/
theorem one_le_lipschitzDistortion (f : X → Y) : 1 ≤ lipschitzDistortion f := by
  by_cases h : IsLipschitz f ∧ 0 < lowerLipschitzConst f
  · rw [lipschitzDistortion_of_pos h.1 h.2, ENNReal.one_le_ofReal]
    exact (one_le_div h.2).mpr (lowerLipschitzConst_le_lipschitzSeminorm h.1)
  · rw [lipschitzDistortion_def, ite_eq_right h]; exact le_top

@[simp]
theorem lipschitzDistortion_const (y : Y) : lipschitzDistortion (fun _ : X ↦ y) = ⊤ :=
  lipschitzDistortion_eq_top_of_lowerLipschitzConst_eq_zero (lowerLipschitzConst_const y)

@[simp]
theorem lipschitzDistortion_zero [Zero Y] : lipschitzDistortion (0 : X → Y) = ⊤ :=
  lipschitzDistortion_const 0

/-- Bridge between extended-real `Metric.lipschitzDistortion` and scale-invariant
`Metric.IsBiLipschitzDistortion` on a nontrivial metric space. -/
theorem lipschitzDistortion_le_ofReal_iff_isBiLipschitzDistortion {M : Type*} [MetricSpace M]
    [Nontrivial M] {D : ℝ} {f : M → Y} :
    lipschitzDistortion f ≤ ENNReal.ofReal D ↔ IsBiLipschitzDistortion D f := by
  refine ⟨fun hle ↦ ?_, fun hf_dist ↦ ?_⟩
  · obtain ⟨hf, hα⟩ := lipschitzDistortion_lt_top_iff.mp (hle.trans_lt ENNReal.ofReal_lt_top)
    have hD0 : 0 ≤ D := zero_le_one.trans
      (ENNReal.one_le_ofReal.mp ((one_le_lipschitzDistortion f).trans hle))
    rw [lipschitzDistortion_of_pos hf hα, ENNReal.ofReal_le_ofReal_iff hD0] at hle
    exact IsBiLipschitzDistortion.of_dist_bounds hα hle fun x y ↦
      ⟨mul_dist_le_dist_of_lowerLipschitzConst f x y, dist_le_lipschitzSeminorm_mul_dist hf x y⟩
  · have hD0 : 0 ≤ D := zero_le_one.trans hf_dist.one_le
    obtain ⟨c, hc, hbounds⟩ := isBiLipschitzDistortion_iff.mp hf_dist
    have hf : IsLipschitz f :=
      isLipschitz_iff_exists_real.mpr ⟨D * c, mul_nonneg hD0 hc.le, fun x y ↦ (hbounds x y).2⟩
    have hc_le : c ≤ lowerLipschitzConst f :=
      le_lowerLipschitzConst_of_forall fun x y ↦ (hbounds x y).1
    have hα : 0 < lowerLipschitzConst f := hc.trans_le hc_le
    rw [lipschitzDistortion_of_pos hf hα]
    exact ENNReal.ofReal_le_ofReal <| (div_le_iff₀ hα).mpr <|
      (lipschitzSeminorm_le_of_forall (mul_nonneg hD0 hc.le) fun x y ↦ (hbounds x y).2).trans
        (mul_le_mul_of_nonneg_left hc_le hD0)

end LipschitzDistortion

section IsometriesAndScaling

/-- Every isometry out of a nontrivial metric space has `lowerLipschitzConst = 1`. -/
theorem lowerLipschitzConst_isometry {M Y : Type*} [MetricSpace M] [Nontrivial M]
    [PseudoMetricSpace Y] {f : M → Y} (hf : Isometry f) : lowerLipschitzConst f = 1 := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  exact le_antisymm (lowerLipschitzConst_le_of_dist_le (dist_pos.mpr hxy) (by simp [hf.dist_eq]))
    (le_lowerLipschitzConst_of_forall fun u v ↦ by simp [hf.dist_eq])

/-- Every isometry out of a nontrivial metric space has `lipschitzSeminorm = 1`. -/
theorem lipschitzSeminorm_isometry {M Y : Type*} [MetricSpace M] [Nontrivial M]
    [PseudoMetricSpace Y] {f : M → Y} (hf : Isometry f) : lipschitzSeminorm f = 1 := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  exact le_antisymm (lipschitzSeminorm_le_coe hf.lipschitzWith)
    (le_lipschitzSeminorm_of_mul_dist_le hf.lipschitzWith.isLipschitz (dist_pos.mpr hxy)
      (by simp [hf.dist_eq]))

/-- Every isometry out of a nontrivial metric space has Lipschitz distortion `1`. -/
theorem lipschitzDistortion_isometry {M Y : Type*} [MetricSpace M] [Nontrivial M]
    [PseudoMetricSpace Y] {f : M → Y} (hf : Isometry f) : lipschitzDistortion f = 1 := by
  have hα : lowerLipschitzConst f = 1 := lowerLipschitzConst_isometry hf
  rw [lipschitzDistortion_of_pos hf.lipschitzWith.isLipschitz (hα ▸ zero_lt_one), hα,
    lipschitzSeminorm_isometry hf, div_one, ENNReal.ofReal_one]

@[simp]
theorem lowerLipschitzConst_id {M : Type*} [MetricSpace M] [Nontrivial M] :
    lowerLipschitzConst (id : M → M) = 1 := lowerLipschitzConst_isometry isometry_id

@[simp]
theorem lipschitzDistortion_id {M : Type*} [MetricSpace M] [Nontrivial M] :
    lipschitzDistortion (id : M → M) = 1 := lipschitzDistortion_isometry isometry_id

section PostCompIsometry

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

theorem isLipschitz_comp_isometry_iff {g : Y → Z} (hg : Isometry g) {f : X → Y} :
    IsLipschitz (g ∘ f) ↔ IsLipschitz f := by
  simp only [isLipschitz_iff_exists_real, Function.comp_apply, hg.dist_eq]

/-- Post-composing with an isometry preserves `Metric.lowerLipschitzConst`. -/
theorem lowerLipschitzConst_comp_isometry {g : Y → Z} (hg : Isometry g) (f : X → Y) :
    lowerLipschitzConst (g ∘ f) = lowerLipschitzConst f := by
  simp only [lowerLipschitzConst_def, Function.comp_apply, hg.dist_eq]

/-- Post-composing with an isometry preserves `Metric.lipschitzSeminorm`. -/
theorem lipschitzSeminorm_comp_isometry {g : Y → Z} (hg : Isometry g) (f : X → Y) :
    lipschitzSeminorm (g ∘ f) = lipschitzSeminorm f := by
  by_cases hf : IsLipschitz f
  · have hgf : IsLipschitz (g ∘ f) := (isLipschitz_comp_isometry_iff hg).mpr hf
    exact le_antisymm
      (lipschitzSeminorm_le_of_forall (lipschitzSeminorm_nonneg f) fun x y ↦ by
        simpa only [Function.comp_apply, hg.dist_eq] using
          dist_le_lipschitzSeminorm_mul_dist hf x y)
      (lipschitzSeminorm_le_of_forall (lipschitzSeminorm_nonneg _) fun x y ↦ by
        simpa only [Function.comp_apply, hg.dist_eq] using
          dist_le_lipschitzSeminorm_mul_dist hgf x y)
  · rw [lipschitzSeminorm_eq_zero_of_not_isLipschitz (mt (isLipschitz_comp_isometry_iff hg).mp hf),
      lipschitzSeminorm_eq_zero_of_not_isLipschitz hf]

/-- Post-composing with an isometry preserves `Metric.lipschitzDistortion`. -/
theorem lipschitzDistortion_comp_isometry {g : Y → Z} (hg : Isometry g) (f : X → Y) :
    lipschitzDistortion (g ∘ f) = lipschitzDistortion f := by
  have hcond : (IsLipschitz (g ∘ f) ∧ 0 < lowerLipschitzConst (g ∘ f)) ↔
      (IsLipschitz f ∧ 0 < lowerLipschitzConst f) := by
    rw [isLipschitz_comp_isometry_iff hg, lowerLipschitzConst_comp_isometry hg]
  by_cases h : IsLipschitz f ∧ 0 < lowerLipschitzConst f
  · rw [lipschitzDistortion_of_pos (hcond.mpr h).1 (hcond.mpr h).2,
      lipschitzDistortion_of_pos h.1 h.2, lipschitzSeminorm_comp_isometry hg,
      lowerLipschitzConst_comp_isometry hg]
  · rw [lipschitzDistortion_def, ite_eq_right (mt hcond.mp h), lipschitzDistortion_def,
      ite_eq_right h]

end PostCompIsometry

section NormedScaling

variable {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]

@[simp]
theorem lowerLipschitzConst_neg (f : X → E) : lowerLipschitzConst (-f) = lowerLipschitzConst f :=
  lowerLipschitzConst_comp_isometry isometry_neg f

@[simp]
theorem lipschitzDistortion_neg (f : X → E) : lipschitzDistortion (-f) = lipschitzDistortion f :=
  lipschitzDistortion_comp_isometry isometry_neg f

variable [NormedSpace ℝ E]

@[simp]
theorem lowerLipschitzConst_smul (c : ℝ) (f : X → E) :
    lowerLipschitzConst (c • f) = |c| * lowerLipschitzConst f := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hpos : ∃ x₀ y₀ : X, 0 < dist x₀ y₀
    · obtain ⟨x₀, y₀, hd₀⟩ := hpos
      have hge : ∀ (a : ℝ) (g : X → E),
          |a| * lowerLipschitzConst g ≤ lowerLipschitzConst (a • g) := fun a g ↦
        le_csSup ⟨dist ((a • g) x₀) ((a • g) y₀) / dist x₀ y₀,
          fun b hb ↦ (le_div_iff₀ hd₀).mpr (hb.2 x₀ y₀)⟩
          ⟨mul_nonneg (abs_nonneg a) (lowerLipschitzConst_nonneg g), fun x y ↦ by
            rw [mul_assoc, Pi.smul_apply, Pi.smul_apply, dist_smul₀ a, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (mul_dist_le_dist_of_lowerLipschitzConst g x y)
              (abs_nonneg a)⟩
      have hcpos : 0 < |c| := abs_pos.mpr hc
      have hback : |c|⁻¹ * lowerLipschitzConst (c • f) ≤ lowerLipschitzConst f := by
        simpa only [inv_smul_smul₀ hc, abs_inv] using hge c⁻¹ (c • f)
      refine le_antisymm ?_ (hge c f)
      exact (show lowerLipschitzConst (c • f) = |c| * (|c|⁻¹ * lowerLipschitzConst (c • f)) by
        field_simp [hcpos.ne']).trans_le (mul_le_mul_of_nonneg_left hback hcpos.le)
    · have hd : ∀ x y : X, dist x y = 0 :=
        fun x y ↦ le_antisymm (not_lt.mp fun h ↦ hpos ⟨x, y, h⟩) dist_nonneg
      rw [lowerLipschitzConst_eq_zero_of_dist_eq_zero hd,
        lowerLipschitzConst_eq_zero_of_dist_eq_zero hd, mul_zero]

/-- Nonzero scalar multiplication preserves `Metric.lipschitzDistortion` into a real normed
space. -/
theorem lipschitzDistortion_smul {c : ℝ} (hc : c ≠ 0) (f : X → E) :
    lipschitzDistortion (c • f) = lipschitzDistortion f := by
  have hcpos : 0 < |c| := abs_pos.mpr hc
  have hcond : (IsLipschitz (c • f) ∧ 0 < lowerLipschitzConst (c • f)) ↔
      (IsLipschitz f ∧ 0 < lowerLipschitzConst f) := by
    rw [isLipschitz_smul_iff hc, lowerLipschitzConst_smul, mul_pos_iff_of_pos_left hcpos]
  by_cases h : IsLipschitz f ∧ 0 < lowerLipschitzConst f
  · rw [lipschitzDistortion_of_pos (hcond.mpr h).1 (hcond.mpr h).2,
      lipschitzDistortion_of_pos h.1 h.2, lipschitzSeminorm_smul, lowerLipschitzConst_smul,
      mul_div_mul_left _ _ hcpos.ne']
  · rw [lipschitzDistortion_def, ite_eq_right (mt hcond.mp h), lipschitzDistortion_def,
      ite_eq_right h]

end NormedScaling

end IsometriesAndScaling

section WeylInequality

/-- Reverse triangle inequality for `Metric.lipschitzSeminorm` into a seminormed group. -/
theorem abs_lipschitzSeminorm_sub_le {X V : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup V] {f g : X → V} (hf : IsLipschitz f) (hg : IsLipschitz g) :
    |lipschitzSeminorm f - lipschitzSeminorm g| ≤ lipschitzSeminorm (f - g) := by
  have hle : ∀ {u v : X → V}, IsLipschitz u → IsLipschitz v →
      lipschitzSeminorm u - lipschitzSeminorm v ≤ lipschitzSeminorm (u - v) := fun hu hv ↦ by
    have hadd := lipschitzSeminorm_add_le hv (hu.sub hv); rw [add_sub_cancel] at hadd; linarith
  exact abs_sub_le_iff.mpr ⟨hle hf hg, by
    simpa only [← neg_sub f g, lipschitzSeminorm_neg] using hle hg hf⟩

/-- Perturbation bound for `Metric.lowerLipschitzConst` on a nontrivial metric space. -/
theorem abs_lowerLipschitzConst_sub_le {X V : Type*} [MetricSpace X] [Nontrivial X]
    [SeminormedAddCommGroup V] {f g : X → V} (hf : IsLipschitz f) (hg : IsLipschitz g) :
    |lowerLipschitzConst f - lowerLipschitzConst g| ≤ lipschitzSeminorm (f - g) := by
  have hle : ∀ {u v : X → V}, IsLipschitz (u - v) →
      lowerLipschitzConst u - lowerLipschitzConst v ≤ lipschitzSeminorm (u - v) := by
    intro u v huv
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
    refine le_lowerLipschitzConst_of_forall fun x y ↦ ?_
    have htri : dist (u x) (u y) ≤ dist (v x) (v y) + dist ((u - v) x) ((u - v) y) := by
      simp only [dist_eq_norm, Pi.sub_apply]
      exact (show u x - u y = (v x - v y) + (u x - v x - (u y - v y)) by abel) ▸ norm_add_le _ _
    linarith [htri, mul_dist_le_dist_of_lowerLipschitzConst u x y,
      dist_le_lipschitzSeminorm_mul_dist huv x y,
      sub_mul (lowerLipschitzConst u) (lipschitzSeminorm (u - v)) (dist x y)]
  exact abs_sub_le_iff.mpr ⟨hle (hf.sub hg), by
    simpa only [← neg_sub f g, lipschitzSeminorm_neg] using hle (hg.sub hf)⟩

/-- **Weyl's inequality for Lipschitz maps**: on a nontrivial metric space `X` into a seminormed
group `V`, both `|lowerLipschitzConst f - lowerLipschitzConst g|` and
`|lipschitzSeminorm f - lipschitzSeminorm g|` are bounded by `lipschitzSeminorm (f - g)`. -/
theorem weyl_lipschitz_ineq {X V : Type*} [MetricSpace X] [Nontrivial X]
    [SeminormedAddCommGroup V] {f g : X → V} (hf : IsLipschitz f) (hg : IsLipschitz g) :
    max |lowerLipschitzConst f - lowerLipschitzConst g|
      |lipschitzSeminorm f - lipschitzSeminorm g| ≤ lipschitzSeminorm (f - g) :=
  max_le (abs_lowerLipschitzConst_sub_le hf hg) (abs_lipschitzSeminorm_sub_le hf hg)

end WeylInequality

section OrbitQuotient

/-- Descend a `G`-invariant function `f : X → Y` to `MulAction.orbitRel.Quotient G X → Y`. -/
def orbitDescend {G X Y : Type*} [Group G] [MulAction G X] (f : X → Y)
    (hf : ∀ g : G, ∀ x : X, f (g • x) = f x) : MulAction.orbitRel.Quotient G X → Y :=
  Quotient.lift (s := MulAction.orbitRel G X) f fun _ _ ⟨g, hg⟩ ↦ hg ▸ hf g _

theorem orbitDescend_def {G X Y : Type*} [Group G] [MulAction G X] (f : X → Y)
    (hf : ∀ g : G, ∀ x : X, f (g • x) = f x) :
    orbitDescend f hf =
      Quotient.lift (s := MulAction.orbitRel G X) f (fun _ _ ⟨g, hg⟩ ↦ hg ▸ hf g _) := rfl

@[simp, grind =]
theorem orbitDescend_mk {G X Y : Type*} [Group G] [MulAction G X] (f : X → Y)
    (hf : ∀ g : G, ∀ x : X, f (g • x) = f x) (x : X) :
    orbitDescend f hf (Quotient.mk (MulAction.orbitRel G X) x) = f x := rfl

/-- Compatibility of `Metric.orbitDescend` with pointwise subtraction. -/
theorem orbitDescend_sub {G X V : Type*} [Group G] [MulAction G X] [Sub V] (f h : X → V)
    (hf : ∀ g : G, ∀ x : X, f (g • x) = f x) (hh : ∀ g : G, ∀ x : X, h (g • x) = h x) :
    orbitDescend f hf - orbitDescend h hh =
      orbitDescend (f - h) (fun g x ↦ by simp [hf g x, hh g x]) := by
  ext q; exact Quotient.inductionOn q fun _ ↦ rfl

/-- `MulAction.orbitRel.Quotient G X` is nontrivial iff `G` does not act pretransitively on `X`. -/
theorem nontrivial_orbitRelQuotient_iff_not_isPretransitive {G X : Type*} [Group G]
    [MulAction G X] :
    Nontrivial (MulAction.orbitRel.Quotient G X) ↔ ¬ MulAction.IsPretransitive G X := by
  refine ⟨fun ⟨q₁, q₂, hne⟩ htrans ↦ Quotient.inductionOn₂ q₁ q₂ (fun x y hne' ↦ hne' ?_) hne,
    fun hnot ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
    exact (Quotient.sound (s := MulAction.orbitRel G X) ⟨g, rfl⟩).symm
  · have ⟨x, y, hxy⟩ : ∃ x y : X, ∀ g : G, g • x ≠ y := by
      by_contra hall; push Not at hall; exact hnot ⟨hall⟩
    exact ⟨Quotient.mk _ x, Quotient.mk _ y, fun heq ↦ let ⟨g, hg⟩ := Quotient.exact heq.symm;
      hxy g hg⟩

/-- Any non-pretransitive group action induces a nontrivial orbit quotient. -/
theorem nontrivial_orbitRelQuotient_of_not_isPretransitive {G X : Type*} [Group G]
    [MulAction G X] (h : ¬ MulAction.IsPretransitive G X) :
    Nontrivial (MulAction.orbitRel.Quotient G X) :=
  nontrivial_orbitRelQuotient_iff_not_isPretransitive.mpr h

/-- Scoped `PseudoMetricSpace` instance on `MulAction.orbitRel.Quotient G X` equipped with
`PaperLib.MulAction.orbitDist G`. -/
noncomputable scoped instance instPseudoMetricSpaceOrbitRelQuotient {G X : Type*} [Group G]
    [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X] :
    PseudoMetricSpace (MulAction.orbitRel.Quotient G X) :=
  PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G X

section IsometricOrbitDescent

variable {G X Y : Type*} [Group G] [PseudoMetricSpace X] [PseudoMetricSpace Y] [MulAction G X]
  [IsIsometricSMul G X]

private lemma orbitDescend_dist_le_mul {f : X → Y} (hf : ∀ g : G, ∀ x : X, f (g • x) = f x)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL : ∀ x y : X, dist (f x) (f y) ≤ L * dist x y)
    (q₁ q₂ : MulAction.orbitRel.Quotient G X) :
    dist (orbitDescend f hf q₁) (orbitDescend f hf q₂) ≤ L * dist q₁ q₂ := by
  refine Quotient.inductionOn₂ q₁ q₂ fun x y ↦ ?_
  change dist (f x) (f y) ≤
    L * PaperLib.MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G X) x)
      (Quotient.mk (MulAction.orbitRel G X) y)
  rcases eq_or_lt_of_le hL₀ with rfl | hLpos
  · simp [le_antisymm (by simpa using hL x y) dist_nonneg]
  · rw [PaperLib.MulAction.orbitDist_mk, mul_comm]
    exact (div_le_iff₀ hLpos).mp <| le_csInf (Set.range_nonempty _) fun _ ⟨g, hr⟩ ↦ by
      rw [← hr, div_le_iff₀ hLpos, mul_comm, ← hf g x]; exact hL (g • x) y

/-- An invariant map descends to a Lipschitz map on the orbit space iff it is Lipschitz. -/
@[grind =]
theorem isLipschitz_orbitDescend_iff {f : X → Y} (hf : ∀ g : G, ∀ x : X, f (g • x) = f x) :
    IsLipschitz (orbitDescend f hf) ↔ IsLipschitz f :=
  ⟨fun hq ↦ let ⟨L, hL₀, hL⟩ := isLipschitz_iff_exists_real.mp hq
    isLipschitz_iff_exists_real.mpr ⟨L, hL₀, fun x y ↦
      (hL (Quotient.mk _ x) (Quotient.mk _ y)).trans
        (mul_le_mul_of_nonneg_left (PaperLib.MulAction.orbitDist_mk_le_dist x y) hL₀)⟩,
   fun hf_lip ↦ let ⟨L, hL₀, hL⟩ := isLipschitz_iff_exists_real.mp hf_lip
    isLipschitz_iff_exists_real.mpr ⟨L, hL₀, orbitDescend_dist_le_mul hf hL₀ hL⟩⟩

/-- Quotient Lipschitz seminorm invariance: `orbitDescend f hf` has the same Lipschitz seminorm as
`f`. -/
@[simp]
theorem lipschitzSeminorm_orbitDescend {f : X → Y} (hf : ∀ g : G, ∀ x : X, f (g • x) = f x) :
    lipschitzSeminorm (orbitDescend f hf) = lipschitzSeminorm f := by
  by_cases hf_lip : IsLipschitz f
  · have hq_lip : IsLipschitz (orbitDescend f hf) := (isLipschitz_orbitDescend_iff hf).mpr hf_lip
    exact le_antisymm
      (lipschitzSeminorm_le_of_forall (lipschitzSeminorm_nonneg f)
        (orbitDescend_dist_le_mul hf (lipschitzSeminorm_nonneg f)
          (dist_le_lipschitzSeminorm_mul_dist hf_lip)))
      (lipschitzSeminorm_le_of_forall (lipschitzSeminorm_nonneg _) fun x y ↦
        (dist_le_lipschitzSeminorm_mul_dist hq_lip (Quotient.mk _ x) (Quotient.mk _ y)).trans
          (mul_le_mul_of_nonneg_left (PaperLib.MulAction.orbitDist_mk_le_dist x y)
            (lipschitzSeminorm_nonneg _)))
  · rw [lipschitzSeminorm_eq_zero_of_not_isLipschitz (mt (isLipschitz_orbitDescend_iff hf).mp
      hf_lip), lipschitzSeminorm_eq_zero_of_not_isLipschitz hf_lip]

end IsometricOrbitDescent

end OrbitQuotient

section LipschitzClosureAndEuclidean

section ClosureBasic

variable {X : Type*} [PseudoMetricSpace X]

/-- The *Lipschitz closure* of `ℱ : Set (X → ℝ)`, consisting of Lipschitz functions `h : X → ℝ`
approximable arbitrarily closely in `Metric.lipschitzSeminorm` by Lipschitz members of `ℱ`. -/
def lipschitzClosure (ℱ : Set (X → ℝ)) : Set (X → ℝ) :=
  {h : X → ℝ | IsLipschitz h ∧ ∀ ε > 0, ∃ f ∈ ℱ, IsLipschitz f ∧ lipschitzSeminorm (f - h) < ε}

theorem lipschitzClosure_def (ℱ : Set (X → ℝ)) :
    lipschitzClosure ℱ = {h : X → ℝ | IsLipschitz h ∧
      ∀ ε > 0, ∃ f ∈ ℱ, IsLipschitz f ∧ lipschitzSeminorm (f - h) < ε} := rfl

@[simp, grind =]
theorem mem_lipschitzClosure_iff {ℱ : Set (X → ℝ)} {h : X → ℝ} :
    h ∈ lipschitzClosure ℱ ↔
      IsLipschitz h ∧ ∀ ε > 0, ∃ f ∈ ℱ, IsLipschitz f ∧ lipschitzSeminorm (f - h) < ε := Iff.rfl

/-- Every family of Lipschitz functions is contained in its `Metric.lipschitzClosure`. -/
theorem subset_lipschitzClosure {ℱ : Set (X → ℝ)} (hℱ : ∀ f ∈ ℱ, IsLipschitz f) :
    ℱ ⊆ lipschitzClosure ℱ :=
  fun f hf ↦ ⟨hℱ f hf, fun ε hε ↦ ⟨f, hf, hℱ f hf, by simpa using hε⟩⟩

/-- Monotonicity of `Metric.lipschitzClosure` with respect to set inclusion. -/
theorem lipschitzClosure_mono {ℱ₁ ℱ₂ : Set (X → ℝ)} (h : ℱ₁ ⊆ ℱ₂) :
    lipschitzClosure ℱ₁ ⊆ lipschitzClosure ℱ₂ :=
  fun _ ⟨hφ, hap⟩ ↦ ⟨hφ, fun ε hε ↦ let ⟨f, hf, hfl, hlt⟩ := hap ε hε; ⟨f, h hf, hfl, hlt⟩⟩

/-- Adding a constant function preserves membership in `Metric.lipschitzClosure ℱ`. -/
theorem add_const_mem_lipschitzClosure {ℱ : Set (X → ℝ)} {h : X → ℝ}
    (hh : h ∈ lipschitzClosure ℱ) (c : ℝ) : (fun x ↦ h x + c) ∈ lipschitzClosure ℱ := by
  obtain ⟨hh_lip, happrox⟩ := mem_lipschitzClosure_iff.mp hh
  refine ⟨hh_lip.add (isLipschitz_const c), fun ε hε ↦ ?_⟩
  obtain ⟨f, hf_mem, hf_lip, hlt⟩ := happrox ε hε
  refine ⟨f, hf_mem, hf_lip, (lipschitzSeminorm_le_of_forall (lipschitzSeminorm_nonneg _)
    fun x y ↦ ?_).trans_lt hlt⟩
  have hd : dist ((f - fun z ↦ h z + c) x) ((f - fun z ↦ h z + c) y) =
      dist ((f - h) x) ((f - h) y) := by
    simp only [Pi.sub_apply, Real.dist_eq]; exact congrArg abs (by ring)
  exact hd.trans_le (dist_le_lipschitzSeminorm_mul_dist (hf_lip.sub hh_lip) x y)

/-- Functions in `Metric.lipschitzClosure ℱ` inherit `G`-invariance from `ℱ`. -/
theorem smul_eq_of_mem_lipschitzClosure {G : Type*} [SMul G X] {ℱ : Set (X → ℝ)}
    (hℱ : ∀ f ∈ ℱ, ∀ g : G, ∀ x : X, f (g • x) = f x) {h : X → ℝ}
    (hh : h ∈ lipschitzClosure ℱ) (g : G) (x : X) : h (g • x) = h x := by
  obtain ⟨hh_lip, happrox⟩ := mem_lipschitzClosure_iff.mp hh
  rcases eq_or_lt_of_le (dist_nonneg (x := g • x) (y := x)) with hd0 | hdpos
  · exact dist_eq_zero.mp <| le_antisymm
      ((dist_le_lipschitzSeminorm_mul_dist hh_lip (g • x) x).trans_eq (by simp [← hd0])) dist_nonneg
  · refine dist_eq_zero.mp <| le_antisymm (le_of_forall_pos_lt_add fun δ hδ ↦ ?_) dist_nonneg
    rw [zero_add]
    obtain ⟨f, hf_mem, hf_lip, hlt⟩ := happrox (δ / dist (g • x) x) (div_pos hδ hdpos)
    have hdiff : dist (h (g • x)) (h x) = dist ((f - h) (g • x)) ((f - h) x) := by
      simp only [Pi.sub_apply, Real.dist_eq, hℱ f hf_mem g x]
      exact (abs_sub_comm _ _).trans (congrArg abs (by ring))
    exact (hdiff.trans_le
      (dist_le_lipschitzSeminorm_mul_dist (hf_lip.sub hh_lip) (g • x) x)).trans_lt
      ((mul_lt_mul_of_pos_right hlt hdpos).trans_eq (div_mul_cancel₀ δ hdpos.ne'))

/-- A map into `EuclideanSpace ℝ (Fin n)` with coordinates in `Metric.lipschitzClosure ℱ` for a
`G`-invariant family `ℱ` is automatically `G`-invariant. -/
theorem euclidean_smul_eq_of_coord_mem_lipschitzClosure {G : Type*} [SMul G X] {n : ℕ}
    {ℱ : Set (X → ℝ)} (hℱ : ∀ f ∈ ℱ, ∀ g : G, ∀ x : X, f (g • x) = f x)
    {h : X → EuclideanSpace ℝ (Fin n)}
    (hh : ∀ i : Fin n, (fun x ↦ h x i) ∈ lipschitzClosure ℱ) (g : G) (x : X) :
    h (g • x) = h x := by ext i; exact smul_eq_of_mem_lipschitzClosure hℱ (hh i) g x

end ClosureBasic

/-- A map into `EuclideanSpace ℝ (Fin n)` with coordinates in a `G`-invariant family `ℱ` is
`G`-invariant. -/
theorem euclidean_smul_eq_of_coord_mem {G X : Type*} [SMul G X] {n : ℕ} {ℱ : Set (X → ℝ)}
    (hℱ : ∀ f ∈ ℱ, ∀ g : G, ∀ x : X, f (g • x) = f x) {f : X → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ i : Fin n, (fun x ↦ f x i) ∈ ℱ) (g : G) (x : X) : f (g • x) = f x := by
  ext i; exact hℱ _ (hf i) g x

section EuclideanCoordinates

variable {X : Type*} [PseudoMetricSpace X]

private lemma euclidean_lip_and_le {n : ℕ} {f : X → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ i : Fin n, IsLipschitz (fun x ↦ f x i)) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ i : Fin n, lipschitzSeminorm (fun x ↦ f x i) ≤ B) :
    IsLipschitz f ∧ lipschitzSeminorm f ≤ Real.sqrt n * B := by
  have hdist : ∀ x y : X, dist (f x) (f y) ≤ (Real.sqrt n * B) * dist x y := fun x y ↦ by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin n, ‖(f x - f y) i‖ ^ 2 ≤ (n : ℝ) * (B * dist x y) ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
        ((dist_eq_norm (f x i) (f y i)).symm.trans_le <|
          (dist_le_lipschitzSeminorm_mul_dist (hf i) x y).trans
            (mul_le_mul_of_nonneg_right (hbound i) dist_nonneg)) 2).trans_eq (by simp)
    exact (Real.sqrt_le_sqrt hsum).trans_eq <| by
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (mul_nonneg hB dist_nonneg), mul_assoc]
  have hM₀ : 0 ≤ Real.sqrt n * B := mul_nonneg (Real.sqrt_nonneg n) hB
  exact ⟨isLipschitz_iff_exists_real.mpr ⟨Real.sqrt n * B, hM₀, hdist⟩,
    lipschitzSeminorm_le_of_forall hM₀ hdist⟩

theorem isLipschitz_euclidean_iff {n : ℕ} {f : X → EuclideanSpace ℝ (Fin n)} :
    IsLipschitz f ↔ ∀ i : Fin n, IsLipschitz (fun x ↦ f x i) := by
  refine ⟨fun hf i ↦ ?_, fun hf ↦ (euclidean_lip_and_le hf
    (Real.iSup_nonneg fun i ↦ lipschitzSeminorm_nonneg (fun x ↦ f x i)) fun i ↦
    le_ciSup (f := fun j : Fin n ↦ lipschitzSeminorm (fun x ↦ f x j))
      (Finite.bddAbove_range _) i).1⟩
  obtain ⟨L, hL₀, hL⟩ := isLipschitz_iff_exists_real.mp hf
  exact isLipschitz_iff_exists_real.mpr ⟨L, hL₀, fun x y ↦
    (dist_eq_norm (f x i) (f y i)).trans_le <| (PiLp.norm_apply_le (f x - f y) i).trans
      ((dist_eq_norm (f x) (f y)).symm.trans_le (hL x y))⟩

/-- Euclidean coordinate seminorm bound:
`lipschitzSeminorm f ≤ Real.sqrt n * ⨆ i, lipschitzSeminorm (fun x ↦ f x i)`. -/
theorem lipschitzSeminorm_euclidean_le_sqrt_mul_max {n : ℕ} {f : X → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ i : Fin n, IsLipschitz (fun x ↦ f x i)) :
    lipschitzSeminorm f ≤ Real.sqrt n * (⨆ i : Fin n, lipschitzSeminorm (fun x ↦ f x i)) :=
  (euclidean_lip_and_le hf
    (Real.iSup_nonneg fun i ↦ lipschitzSeminorm_nonneg (fun x ↦ f x i)) fun i ↦
    le_ciSup (f := fun j : Fin n ↦ lipschitzSeminorm (fun x ↦ f x j))
      (Finite.bddAbove_range _) i).2

end EuclideanCoordinates

section DistortionApproximation

variable {G X : Type*} [PseudoMetricSpace X] [Group G] [MulAction G X] [IsIsometricSMul G X]

/-- **Lipschitz closures preserve finite quotient distortion (`<` form)**: if `G` acts by
isometries on `X` with closed orbits and nontrivial orbit space `X / G`, `ℱ` consists of
`G`-invariant functions `X → ℝ`, `h : X → EuclideanSpace ℝ (Fin n)` has coordinates in
`lipschitzClosure ℱ`, and `lipschitzDistortion (orbitDescend h _) ≠ ⊤`, then for every `ε > 0`
there exists `f : X → EuclideanSpace ℝ (Fin n)` with coordinates in `ℱ` satisfying
`lipschitzDistortion (orbitDescend f _) < lipschitzDistortion (orbitDescend h _) + ofReal ε`. -/
theorem exists_lipschitzDistortion_lt_of_mem_lipschitzClosure
    (hclosed : ∀ x : X, IsClosed (MulAction.orbit G x))
    (hnt : Nontrivial (MulAction.orbitRel.Quotient G X))
    {n : ℕ} {ℱ : Set (X → ℝ)} (hℱ_inv : ∀ φ ∈ ℱ, ∀ g : G, ∀ x : X, φ (g • x) = φ x)
    {h : X → EuclideanSpace ℝ (Fin n)}
    (hh : ∀ i : Fin n, (fun x ↦ h x i) ∈ lipschitzClosure ℱ)
    (hfin : lipschitzDistortion
      (orbitDescend h (euclidean_smul_eq_of_coord_mem_lipschitzClosure hℱ_inv hh)) ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : X → EuclideanSpace ℝ (Fin n)) (hf : ∀ i : Fin n, (fun x ↦ f x i) ∈ ℱ),
      lipschitzDistortion (orbitDescend f (euclidean_smul_eq_of_coord_mem hℱ_inv hf)) <
        lipschitzDistortion
          (orbitDescend h (euclidean_smul_eq_of_coord_mem_lipschitzClosure hℱ_inv hh)) +
          ENNReal.ofReal ε := by
  let mQ : MetricSpace (MulAction.orbitRel.Quotient G X) :=
    PaperLib.MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit G X hclosed
  let hh_inv := euclidean_smul_eq_of_coord_mem_lipschitzClosure hℱ_inv hh
  let hQ := orbitDescend h hh_inv
  obtain ⟨hhQ_lip, hα_pos⟩ := lipschitzDistortion_ne_top_iff.mp hfin
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by
    subst hn0
    have h0 : orbitDescend h hh_inv = fun _ ↦ 0 := by ext q i; exact Fin.elim0 i
    exact hα_pos.ne' (h0 ▸ lowerLipschitzConst_const 0)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let α : ℝ := lowerLipschitzConst hQ
  let β : ℝ := lipschitzSeminorm hQ
  let D : ℝ := β / α
  have hαβ : α ≤ β := lowerLipschitzConst_le_lipschitzSeminorm hhQ_lip
  have hD_nonneg : 0 ≤ D := zero_le_one.trans ((one_le_div hα_pos).mpr hαβ)
  have hden_pos : 0 < 1 + D + ε := by linarith
  let δ : ℝ := min (ε * α / (1 + D + ε)) α
  have hδ_pos : 0 < δ := lt_min (div_pos (mul_pos hε hα_pos) hden_pos) hα_pos
  choose φ hφ_mem hφ_lip hφ_lt using fun i : Fin n ↦
    (mem_lipschitzClosure_iff.mp (hh i)).2 (δ / Real.sqrt n) (div_pos hδ_pos hsqrt_pos)
  let f : X → EuclideanSpace ℝ (Fin n) := fun x ↦ WithLp.toLp 2 (fun i ↦ φ i x)
  have hf_coord : ∀ i : Fin n, (fun x ↦ f x i) ∈ ℱ := hφ_mem
  let hf_inv := euclidean_smul_eq_of_coord_mem hℱ_inv hf_coord
  let fQ := orbitDescend f hf_inv
  have hfQ_lip : IsLipschitz fQ :=
    (isLipschitz_orbitDescend_iff hf_inv).mpr (isLipschitz_euclidean_iff.mpr hφ_lip)
  have hdiff_coord : ∀ i : Fin n, IsLipschitz (fun x ↦ (f - h) x i) :=
    fun i ↦ (hφ_lip i).sub (mem_lipschitzClosure_iff.mp (hh i)).1
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin n ↦
    lipschitzSeminorm (fun x ↦ (f - h) x i))
  let η : ℝ := lipschitzSeminorm (f - h)
  have hη_lt : η < δ := (lipschitzSeminorm_euclidean_le_sqrt_mul_max hdiff_coord).trans_lt <| by
    rw [← hi₀]
    exact (mul_lt_mul_of_pos_left (hφ_lt i₀) hsqrt_pos).trans_eq (mul_div_cancel₀ δ hsqrt_pos.ne')
  have hQ_sub : lipschitzSeminorm (fQ - hQ) = η := by
    rw [orbitDescend_sub f h hf_inv hh_inv, lipschitzSeminorm_orbitDescend]
  have hα_weyl : |lowerLipschitzConst fQ - α| ≤ η := hQ_sub ▸
    @abs_lowerLipschitzConst_sub_le (MulAction.orbitRel.Quotient G X) _ mQ hnt _ fQ hQ hfQ_lip
      hhQ_lip
  have hβ_weyl : |lipschitzSeminorm fQ - β| ≤ η :=
    hQ_sub ▸ abs_lipschitzSeminorm_sub_le hfQ_lip hhQ_lip
  have hη_lt_α : η < α := hη_lt.trans_le (min_le_right _ _)
  have hα_fQ_ge : α - η ≤ lowerLipschitzConst fQ := by linarith [(abs_sub_le_iff.mp hα_weyl).2]
  have hα_fQ_pos : 0 < lowerLipschitzConst fQ := (sub_pos.mpr hη_lt_α).trans_le hα_fQ_ge
  have hβ_fQ_le : lipschitzSeminorm fQ ≤ β + η := by linarith [(abs_sub_le_iff.mp hβ_weyl).1]
  have hquot_lt : lipschitzSeminorm fQ / lowerLipschitzConst fQ < D + ε :=
    ((div_le_div_of_nonneg_right hβ_fQ_le hα_fQ_pos.le).trans
      (div_le_div_of_nonneg_left (add_nonneg (hα_pos.le.trans hαβ) (lipschitzSeminorm_nonneg _))
        (sub_pos.mpr hη_lt_α) hα_fQ_ge)).trans_lt <| by
      rw [div_lt_iff₀ (sub_pos.mpr hη_lt_α)]
      have hmul : (1 + D + ε) * η < ε * α := by
        simpa only [mul_comm] using (lt_div_iff₀ hden_pos).mp (hη_lt.trans_le (min_le_left _ _))
      nlinarith [div_mul_cancel₀ β hα_pos.ne']
  refine ⟨f, hf_coord, ?_⟩
  rw [lipschitzDistortion_of_pos hfQ_lip hα_fQ_pos, lipschitzDistortion_of_pos hhQ_lip hα_pos,
    ← ENNReal.ofReal_add hD_nonneg hε.le]
  exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos hD_nonneg hε)).mpr hquot_lt

/-- **Lipschitz closures preserve quotient distortion (`≤` form, unconditional on finiteness)**. -/
theorem exists_lipschitzDistortion_le_of_mem_lipschitzClosure
    (hclosed : ∀ x : X, IsClosed (MulAction.orbit G x))
    (hnt : Nontrivial (MulAction.orbitRel.Quotient G X))
    {n : ℕ} {ℱ : Set (X → ℝ)} (hℱ_inv : ∀ φ ∈ ℱ, ∀ g : G, ∀ x : X, φ (g • x) = φ x)
    {h : X → EuclideanSpace ℝ (Fin n)}
    (hh : ∀ i : Fin n, (fun x ↦ h x i) ∈ lipschitzClosure ℱ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : X → EuclideanSpace ℝ (Fin n)) (hf : ∀ i : Fin n, (fun x ↦ f x i) ∈ ℱ),
      lipschitzDistortion (orbitDescend f (euclidean_smul_eq_of_coord_mem hℱ_inv hf)) ≤
        lipschitzDistortion
          (orbitDescend h (euclidean_smul_eq_of_coord_mem_lipschitzClosure hℱ_inv hh)) +
          ENNReal.ofReal ε := by
  by_cases hfin : lipschitzDistortion
      (orbitDescend h (euclidean_smul_eq_of_coord_mem_lipschitzClosure hℱ_inv hh)) = ⊤
  · choose φ hφ_mem _ using fun i : Fin n ↦ (mem_lipschitzClosure_iff.mp (hh i)).2 1 zero_lt_one
    exact ⟨fun x ↦ WithLp.toLp 2 (fun i ↦ φ i x), hφ_mem, by rw [hfin, top_add]; exact le_top⟩
  · obtain ⟨f, hf, hlt⟩ :=
      exists_lipschitzDistortion_lt_of_mem_lipschitzClosure hclosed hnt hℱ_inv hh hfin hε
    exact ⟨f, hf, hlt.le⟩

end DistortionApproximation

end LipschitzClosureAndEuclidean

section Witnesses

/-- Anisotropic planar stretch `(x₀, x₁) ↦ (x₀, 2 x₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarStretch (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x 0 else 2 * x 1

theorem planarStretch_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarStretch x = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 else 2 * x 1) := rfl

@[simp, grind =]
theorem planarStretch_zero (x : EuclideanSpace ℝ (Fin 2)) : planarStretch x 0 = x 0 := rfl

@[simp, grind =]
theorem planarStretch_one (x : EuclideanSpace ℝ (Fin 2)) : planarStretch x 1 = 2 * x 1 := rfl

/-- `Metric.planarStretch` is globally Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isLipschitz_planarStretch : IsLipschitz planarStretch := by
  refine isLipschitz_euclidean_iff.mpr fun i ↦ ?_
  fin_cases i
  · exact (isLipschitz_euclidean_iff.mp isLipschitz_id) 0
  · exact (((isLipschitz_euclidean_iff.mp isLipschitz_id) 1).smul (2 : ℝ))

/-- `Metric.planarStretch` has optimal lower Lipschitz constant `1`. -/
theorem lowerLipschitzConst_planarStretch : lowerLipschitzConst planarStretch = 1 := by
  refine le_antisymm ?_ (le_lowerLipschitzConst_of_forall fun x y ↦ ?_)
  · let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hd : dist e₀ 0 = 1 := by
      rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [e₀]
    refine lowerLipschitzConst_le_of_dist_le (hd ▸ zero_lt_one) ?_
    have hpe : dist (planarStretch e₀) (planarStretch 0) = 1 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [e₀]
    linarith
  · rw [one_mul, dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, planarStretch_zero, planarStretch_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x 1 - y 1)]

/-- `Metric.planarStretch` has optimal Lipschitz seminorm `2`. -/
theorem lipschitzSeminorm_planarStretch : lipschitzSeminorm planarStretch = 2 := by
  refine le_antisymm (lipschitzSeminorm_le_of_forall (by norm_num) fun x y ↦ ?_) ?_
  · rw [show (2 : ℝ) * dist x y = Real.sqrt ((2 * dist x y) ^ 2) from
      (Real.sqrt_sq (mul_nonneg (by norm_num) dist_nonneg)).symm,
      dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, planarStretch_zero, planarStretch_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x 0 - y 0)]
  · let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hd : dist e₁ 0 = 1 := by
      rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [e₁]
    refine le_lipschitzSeminorm_of_mul_dist_le isLipschitz_planarStretch (hd ▸ zero_lt_one) ?_
    have hpe : dist (planarStretch e₁) (planarStretch 0) = 2 := by
      rw [dist_eq_norm, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), EuclideanSpace.norm_eq,
        Fin.sum_univ_two]
      congr 1; norm_num [e₁]
    linarith

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: `(x₀, x₁) ↦ (x₀, 2 x₁)` has Lipschitz
distortion `2`. -/
theorem lipschitzDistortion_planarStretch : lipschitzDistortion planarStretch = 2 := by
  rw [lipschitzDistortion_of_pos isLipschitz_planarStretch
    (lowerLipschitzConst_planarStretch ▸ zero_lt_one),
    lipschitzSeminorm_planarStretch, lowerLipschitzConst_planarStretch, div_one]
  norm_num

/-- Negative witness on `ℝ`: `0 : ℝ → ℝ` has `lowerLipschitzConst = 0` and
`lipschitzDistortion = ⊤`. -/
theorem lipschitzDistortion_zero_real :
    lowerLipschitzConst (0 : ℝ → ℝ) = 0 ∧ lipschitzDistortion (0 : ℝ → ℝ) = ⊤ :=
  ⟨lowerLipschitzConst_zero, lipschitzDistortion_zero⟩

open scoped PaperLib.MulAction in
/-- Sign-folding witness: `abs : ℝ → ℝ` has `lowerLipschitzConst = 0` and
`lipschitzDistortion = ⊤` on `ℝ`, whereas its descent to `MulAction.orbitRel.Quotient ℤˣ ℝ` has
Lipschitz distortion `1`. -/
theorem lipschitzDistortion_orbitDescend_abs_eq_one :
    lowerLipschitzConst (abs : ℝ → ℝ) = 0 ∧ lipschitzDistortion (abs : ℝ → ℝ) = ⊤ ∧
      lipschitzDistortion (orbitDescend (G := ℤˣ) (abs : ℝ → ℝ) fun u x ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.neg_smul]) = 1 := by
  have hα0 : lowerLipschitzConst (abs : ℝ → ℝ) = 0 := le_antisymm
    (lowerLipschitzConst_le_of_dist_le (x := 1) (y := -1) (by norm_num [Real.dist_eq])
      (by norm_num [Real.dist_eq])) (lowerLipschitzConst_nonneg _)
  refine ⟨hα0, lipschitzDistortion_eq_top_of_lowerLipschitzConst_eq_zero hα0, ?_⟩
  have hclosed : ∀ x : ℝ, IsClosed (MulAction.orbit ℤˣ x) := fun x ↦ by
    suffices MulAction.orbit ℤˣ x = {x, -x} from this ▸ isClosed_singleton.union isClosed_singleton
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩; rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.neg_smul]
    · rintro _ (rfl | rfl); exacts [⟨1, by simp⟩, ⟨-1, by simp [Units.neg_smul]⟩]
  let mQ : MetricSpace (MulAction.orbitRel.Quotient ℤˣ ℝ) :=
    PaperLib.MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit ℤˣ ℝ hclosed
  exact @lipschitzDistortion_isometry (MulAction.orbitRel.Quotient ℤˣ ℝ) ℝ mQ
    PaperLib.MulAction.nontrivial_orbitRelQuotient_units_int_real _ _ <|
    @Isometry.of_dist_eq (MulAction.orbitRel.Quotient ℤˣ ℝ) ℝ mQ.toPseudoMetricSpace _ _
      fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun x y ↦ by
        rw [orbitDescend_mk, orbitDescend_mk, Real.dist_eq,
          PaperLib.MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit_dist,
          PaperLib.MulAction.orbitDist_units_int_real_mk]

end Witnesses

end Metric
