module

public import PaperLib.Geometry.Convex.StarDualMixed.Basic

import TauCeti.MeasureTheory.Function.Lp.TendstoExponentTop

/-!
# Star-Body Dilation Factors, Inclusion Infimum, Volume-Ratio Bound, and Spherical `Lᵖ → L∞` Limit

This module develops the $s$-scaled star-body dilation factor and its geometric and analytic
properties for star bodies in real normed spaces:

- **$s$-scaled dilation factor (`Convex.starDilationFactor`, `Convex.starDilation`)**:
  for $s \in \mathbb{R}$ and subsets $K, L \subseteq E$,
  $$\delta_s(K, L) = \sup_{u \in \mathbb{S}_E} \|u\|_K^{-s} \|u\|_L^s, \qquad
    \delta(K, L) = \delta_1(K, L),$$
  with nonnegativity, continuity of the spherical integrand for $s \ge 0$, upper-bound and
  attainment results on proper spaces, exact radial-function representation
  $\delta_s(K, L) = \sup_{u \in \mathbb{S}_E} \rho_K^{\mathrm{ext}}(u)^s
  \rho_L^{\mathrm{ext}}(u)^{-s}$, positivity, left/right positive scaling, self-evaluation,
  central-reflection and linear-isometry invariance, and exact evaluation on dilates and balls.
- **Inclusion infimum characterization (`Convex.starDilation_eq_sInf_subset`)**: for bounded star
  bodies $K, L$ in a nontrivial proper real normed space,
  $$\delta(K, L) = \inf \{\lambda > 0 \mid K \subseteq \lambda L\}.$$
- **Volume-ratio isoperimetric bound (`Convex.starDilationFactor_ge_volume_ratio`,
  `Convex.starDilationFactor_eq_volume_ratio_of_dilate`)**: for bounded star bodies $K, L$ in a
  nontrivial finite-dimensional real normed space of dimension $n$ with additive Haar `volume`
  and any $s > 0$,
  $$\mathrm{vol}(K)^{s / n} \mathrm{vol}(L)^{-s / n} \le \delta_s(K, L),$$
  with equality whenever $L$ is a positive dilate of $K$.
- **Spherical $L^p \to L^\infty$ limit (`Convex.tendsto_integral_sphere_rpow_one_div_atTop`)**:
  for every continuous nonnegative function $\varphi : \mathbb{S}_E \to \mathbb{R}$,
  $$\left(\int_{\mathbb{S}_E} \varphi(u)^p \, d\sigma(u)\right)^{1 / p}
    \xrightarrow[p \to \infty]{} \sup_{u \in \mathbb{S}_E} \varphi(u).$$
- **Concrete witnesses on `EuclideanSpace ℝ (Fin 2)`**: exact dilation factors and inclusion
  infimum for centered closed disks.

## Main declarations

- `Convex.starDilationFactor`, `Convex.starDilation`, `Convex.starDilationFactor_def`,
  `Convex.starDilation_def`, `Convex.starDilationFactor_nonneg`,
  `Convex.continuous_erayGauge_rpow_mul`, `Convex.le_starDilationFactor`,
  `Convex.exists_eq_starDilationFactor`, `Convex.starDilationFactor_eq_sup_erayRadial`,
  `Convex.starDilationFactor_pos`, `Convex.starDilationFactor_smul_left`,
  `Convex.starDilationFactor_smul_right`, `Convex.starDilationFactor_self`,
  `Convex.starDilationFactor_neg_neg`, `Convex.starDilationFactor_image_linearIsometryEquiv`,
  `Convex.starDilationFactor_eq_dilate`, `Convex.starDilationFactor_closedBall`.
- `Convex.starDilation_eq_sInf_subset`.
- `Convex.starDilationFactor_ge_volume_ratio`,
  `Convex.starDilationFactor_eq_volume_ratio_of_dilate`.
- `Convex.tendsto_integral_sphere_rpow_one_div_atTop`.
- `Convex.starDilationFactor_closedBall_two_one_finTwo`,
  `Convex.starDilation_closedBall_one_two_finTwo`,
  `Convex.sInf_subset_closedBall_one_two_finTwo`.

## References

* Trí Minh Lê, *Power-law asymptotics of fractional $L^p$ polar projection bodies*,
  arXiv:2601.05153 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Pointwise Topology

namespace Convex

/-! ### Private analytic helpers -/

private lemma ne_zero_of_mem_sphere {E : Type*} [NormedAddCommGroup E]
    {u : E} (hu : u ∈ sphere (0 : E) 1) : u ≠ 0 := by
  intro h0
  exact zero_ne_one (by simpa [h0] using mem_sphere_zero_iff_norm.mp hu : (0 : ℝ) = 1)

private lemma sphere_nonempty_of_nontrivial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : (univ : Set (sphere (0 : E) 1)).Nonempty := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hu : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  exact ⟨⟨‖x‖⁻¹ • x, hu⟩, trivial⟩

private lemma mul_sSup_of_pos {a : ℝ} (ha : 0 < a) (S : Set ℝ) :
    a * sSup S = sSup ((fun x : ℝ ↦ a * x) '' S) := by
  have heq : (fun x : ℝ ↦ a * x) '' S = a • S := by
    ext y; simp [mem_smul_set, smul_eq_mul]
  rw [heq, Real.sSup_smul_of_nonneg ha.le, smul_eq_mul]

private lemma toReal_erayGauge_smul_set_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Set E) {c : ℝ} (hc : 0 < c) (x : E) :
    (erayGauge (c • K) x).toReal = c⁻¹ * (erayGauge K x).toReal := by
  let c' : ℝ≥0 := ⟨c, hc.le⟩
  have hc' : 0 < c' := hc
  change (erayGauge ((c' : ℝ) • K) x).toReal = (c' : ℝ)⁻¹ * (erayGauge K x).toReal
  rw [erayGauge_smul_set_pos K hc' x, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.coe_toReal]

private lemma toReal_erayGauge_smul_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Set E) {c : ℝ} (hc : 0 < c) (x : E) :
    (erayGauge K (c • x)).toReal = c * (erayGauge K x).toReal := by
  let c' : ℝ≥0 := ⟨c, hc.le⟩
  have hc' : 0 < c' := hc
  change (erayGauge K ((c' : ℝ) • x)).toReal = (c' : ℝ) * (erayGauge K x).toReal
  rw [erayGauge_smul_pos K hc' x, ENNReal.toReal_mul, ENNReal.coe_toReal]

/-! ### Section 1: $s$-scaled dilation factor -/

section DilationBasic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The $s$-scaled dilation factor between subsets `K L ⊆ E`:
`sSup { (erayGauge K u).toReal ^ (-s) * (erayGauge L u).toReal ^ s | u ∈ sphere 0 1 }`. -/
def starDilationFactor (s : ℝ) (K L : Set E) : ℝ :=
  sSup ((fun u : sphere (0 : E) 1 ↦
    (erayGauge K u.val).toReal ^ (-s) * (erayGauge L u.val).toReal ^ s) '' univ)

/-- The dilation factor `starDilation K L = starDilationFactor 1 K L`. -/
def starDilation (K L : Set E) : ℝ :=
  starDilationFactor 1 K L

/-- Definitional unfolding of `Convex.starDilationFactor`. -/
theorem starDilationFactor_def (s : ℝ) (K L : Set E) :
    starDilationFactor s K L =
      sSup ((fun u : sphere (0 : E) 1 ↦
        (erayGauge K u.val).toReal ^ (-s) * (erayGauge L u.val).toReal ^ s) '' univ) :=
  rfl

/-- Definitional unfolding of `Convex.starDilation`. -/
theorem starDilation_def (K L : Set E) :
    starDilation K L = starDilationFactor 1 K L :=
  rfl

/-- `Convex.starDilationFactor` is always nonnegative. -/
theorem starDilationFactor_nonneg (s : ℝ) (K L : Set E) :
    0 ≤ starDilationFactor s K L := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨u, -, rfl⟩
  exact mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)

/-- Continuity of the spherical dilation integrand `u ↦ ‖u‖_K ^ (-s) * ‖u‖_L ^ s` when `0 ≤ s`,
`K` is a bounded star body, and `L` is a possibly-unbounded star body. -/
theorem continuous_erayGauge_rpow_mul {s : ℝ} (hs : 0 ≤ s) {K L : Set E}
    (hK : IsBoundedStarBody K) (hL : IsStarSetBody L) :
    Continuous (fun u : sphere (0 : E) 1 ↦
      (erayGauge K u.val).toReal ^ (-s) * (erayGauge L u.val).toReal ^ s) := by
  have h1 : Continuous (fun u : sphere (0 : E) 1 ↦ (erayGauge K u.val).toReal ^ (-s)) :=
    hK.continuous_erayGauge.rpow_const fun u ↦
      Or.inl (hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere u.property)).ne'
  have h2 : Continuous (fun u : sphere (0 : E) 1 ↦ (erayGauge L u.val).toReal ^ s) :=
    hL.continuous_erayGauge.rpow_const fun _ ↦ Or.inr hs
  exact h1.mul h2

/-- Pointwise upper bound on the unit sphere by `Convex.starDilationFactor` when `E` is proper,
`0 ≤ s`, `K` is a bounded star body, and `L` is a possibly-unbounded star body. -/
theorem le_starDilationFactor [ProperSpace E] {s : ℝ} (hs : 0 ≤ s) {K L : Set E}
    (hK : IsBoundedStarBody K) (hL : IsStarSetBody L) (u : sphere (0 : E) 1) :
    (erayGauge K u.val).toReal ^ (-s) * (erayGauge L u.val).toReal ^ s ≤
      starDilationFactor s K L := by
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have hbdd : BddAbove ((fun v : sphere (0 : E) 1 ↦
      (erayGauge K v.val).toReal ^ (-s) * (erayGauge L v.val).toReal ^ s) '' univ) :=
    (isCompact_univ.image (continuous_erayGauge_rpow_mul hs hK hL)).bddAbove
  exact le_csSup hbdd ⟨u, trivial, rfl⟩

/-- Attainment of `Convex.starDilationFactor` on the unit sphere when `E` is nontrivial and proper,
`0 ≤ s`, `K` is a bounded star body, and `L` is a possibly-unbounded star body. -/
theorem exists_eq_starDilationFactor [ProperSpace E] [Nontrivial E] {s : ℝ} (hs : 0 ≤ s)
    {K L : Set E} (hK : IsBoundedStarBody K) (hL : IsStarSetBody L) :
    ∃ u₀ : sphere (0 : E) 1,
      (erayGauge K u₀.val).toReal ^ (-s) * (erayGauge L u₀.val).toReal ^ s =
        starDilationFactor s K L := by
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have hcont := continuous_erayGauge_rpow_mul hs hK hL
  obtain ⟨u₀, -, hu₀⟩ :=
    isCompact_univ.exists_isMaxOn sphere_nonempty_of_nontrivial hcont.continuousOn
  refine ⟨u₀, le_antisymm (le_starDilationFactor hs hK hL u₀) ?_⟩
  refine csSup_le (sphere_nonempty_of_nontrivial.image _) ?_
  rintro _ ⟨v, -, rfl⟩
  exact hu₀ (mem_univ v)

/-- Radial-function representation of `Convex.starDilationFactor`:
`starDilationFactor s K L = sSup { (erayRadial K u).toReal ^ s * (erayRadial L u).toReal ^ (-s) }`.
-/
theorem starDilationFactor_eq_sup_erayRadial (s : ℝ) (K L : Set E) :
    starDilationFactor s K L =
      sSup ((fun u : sphere (0 : E) 1 ↦
        (erayRadial K u.val).toReal ^ s * (erayRadial L u.val).toReal ^ (-s)) '' univ) := by
  rw [starDilationFactor_def]
  congr 1
  refine Set.image_congr fun u _ ↦ ?_
  have hK_eq : (erayRadial K u.val).toReal ^ s = (erayGauge K u.val).toReal ^ (-s) := by
    rw [erayRadial_def, ENNReal.toReal_inv, Real.inv_rpow ENNReal.toReal_nonneg,
      Real.rpow_neg ENNReal.toReal_nonneg]
  have hL_eq : (erayRadial L u.val).toReal ^ (-s) = (erayGauge L u.val).toReal ^ s := by
    rw [erayRadial_def, ENNReal.toReal_inv, Real.inv_rpow ENNReal.toReal_nonneg,
      Real.rpow_neg ENNReal.toReal_nonneg, inv_inv]
  rw [hK_eq, hL_eq]

/-- Strict positivity of `Convex.starDilationFactor` for bounded star bodies `K, L` in a
nontrivial proper normed space. -/
theorem starDilationFactor_pos [ProperSpace E] [Nontrivial E] {s : ℝ} {K L : Set E}
    (hK : IsBoundedStarBody K) (hL : IsBoundedStarBody L) :
    0 < starDilationFactor s K L := by
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have hcont : Continuous (fun u : sphere (0 : E) 1 ↦
      (erayGauge K u.val).toReal ^ (-s) * (erayGauge L u.val).toReal ^ s) :=
    (hK.continuous_erayGauge.rpow_const fun u ↦
      Or.inl (hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere u.property)).ne').mul
      (hL.continuous_erayGauge.rpow_const fun u ↦
        Or.inl (hL.toReal_erayGauge_pos (ne_zero_of_mem_sphere u.property)).ne')
  obtain ⟨u, -⟩ := sphere_nonempty_of_nontrivial (E := E)
  have hpos : 0 < (erayGauge K u.val).toReal ^ (-s) * (erayGauge L u.val).toReal ^ s :=
    mul_pos (Real.rpow_pos_of_pos (hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere u.property)) _)
      (Real.rpow_pos_of_pos (hL.toReal_erayGauge_pos (ne_zero_of_mem_sphere u.property)) _)
  exact hpos.trans_le (le_csSup (isCompact_univ.image hcont).bddAbove ⟨u, trivial, rfl⟩)

/-- Positive scaling in the first argument: `starDilationFactor s (c • K) L = c ^ s * ...`. -/
theorem starDilationFactor_smul_left (s : ℝ) {c : ℝ} (hc : 0 < c) (K L : Set E) :
    starDilationFactor s (c • K) L = c ^ s * starDilationFactor s K L := by
  rw [starDilationFactor_def, starDilationFactor_def, mul_sSup_of_pos (Real.rpow_pos_of_pos hc s),
    ← Set.image_comp]
  congr 1
  refine Set.image_congr fun u _ ↦ ?_
  change (erayGauge (c • K) u.val).toReal ^ (-s) * (erayGauge L u.val).toReal ^ s =
    c ^ s * ((erayGauge K u.val).toReal ^ (-s) * (erayGauge L u.val).toReal ^ s)
  rw [toReal_erayGauge_smul_set_pos K hc u.val,
    Real.mul_rpow (inv_nonneg.mpr hc.le) ENNReal.toReal_nonneg,
    Real.inv_rpow hc.le, Real.rpow_neg hc.le, inv_inv, mul_assoc]

/-- Positive scaling in the second argument: `starDilationFactor s K (c • L) = c ^ (-s) * ...`. -/
theorem starDilationFactor_smul_right (s : ℝ) {c : ℝ} (hc : 0 < c) (K L : Set E) :
    starDilationFactor s K (c • L) = c ^ (-s) * starDilationFactor s K L := by
  rw [starDilationFactor_def, starDilationFactor_def,
    mul_sSup_of_pos (Real.rpow_pos_of_pos hc (-s)), ← Set.image_comp]
  congr 1
  refine Set.image_congr fun u _ ↦ ?_
  change (erayGauge K u.val).toReal ^ (-s) * (erayGauge (c • L) u.val).toReal ^ s =
    c ^ (-s) * ((erayGauge K u.val).toReal ^ (-s) * (erayGauge L u.val).toReal ^ s)
  rw [toReal_erayGauge_smul_set_pos L hc u.val,
    Real.mul_rpow (inv_nonneg.mpr hc.le) ENNReal.toReal_nonneg,
    Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]
  ring

/-- Exact evaluation on a dilate: if `(erayGauge L u).toReal = c * (erayGauge K u).toReal` on the
unit sphere with `0 < c`, then `starDilationFactor s K L = c ^ s`. -/
theorem starDilationFactor_eq_dilate [Nontrivial E] (s : ℝ) {K L : Set E}
    (hK : IsBoundedStarBody K) {c : ℝ} (hc : 0 < c)
    (hL : ∀ u : sphere (0 : E) 1, (erayGauge L u.val).toReal = c * (erayGauge K u.val).toReal) :
    starDilationFactor s K L = c ^ s := by
  rw [starDilationFactor_def]
  have hconst : (fun u : sphere (0 : E) 1 ↦
      (erayGauge K u.val).toReal ^ (-s) * (erayGauge L u.val).toReal ^ s) = fun _ ↦ c ^ s := by
    funext u
    have hpos : 0 < (erayGauge K u.val).toReal :=
      hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere u.property)
    rw [hL u, Real.mul_rpow hc.le hpos.le, mul_left_comm, ← Real.rpow_add hpos, neg_add_cancel,
      Real.rpow_zero, mul_one]
  rw [hconst, sphere_nonempty_of_nontrivial.image_const, csSup_singleton]

/-- Self-evaluation: `starDilationFactor s K K = 1` for a bounded star body `K` in a nontrivial
normed space. -/
theorem starDilationFactor_self [Nontrivial E] (s : ℝ) {K : Set E} (hK : IsBoundedStarBody K) :
    starDilationFactor s K K = 1 := by
  simpa using starDilationFactor_eq_dilate s hK one_pos fun u ↦ by simp

/-- Central-reflection invariance: `starDilationFactor s (-K) (-L) = starDilationFactor s K L`. -/
@[simp]
theorem starDilationFactor_neg_neg (s : ℝ) (K L : Set E) :
    starDilationFactor s (-K) (-L) = starDilationFactor s K L := by
  rw [starDilationFactor_def, starDilationFactor_def]
  congr 1
  ext y
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨⟨-u.val, by simp⟩, ?_⟩
    simp [erayGauge_neg_set]
  · rintro ⟨u, rfl⟩
    refine ⟨⟨-u.val, by simp⟩, ?_⟩
    simp [erayGauge_neg_set]

/-- Linear-isometry invariance: `starDilationFactor s (φ '' K) (φ '' L) = starDilationFactor s K L`.
-/
@[simp]
theorem starDilationFactor_image_linearIsometryEquiv (s : ℝ) (φ : E ≃ₗᵢ[ℝ] F) (K L : Set E) :
    starDilationFactor s (φ '' K) (φ '' L) = starDilationFactor s K L := by
  rw [starDilationFactor_def, starDilationFactor_def]
  congr 1
  ext y
  simp only [mem_image, mem_univ, true_and]
  have himgK : φ '' K = φ.toLinearEquiv '' K := rfl
  have himgL : φ '' L = φ.toLinearEquiv '' L := rfl
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨⟨φ.symm v.val, by simp⟩, ?_⟩
    rw [himgK, himgL, erayGauge_image_linearEquiv, erayGauge_image_linearEquiv]
    rfl
  · rintro ⟨u, rfl⟩
    refine ⟨⟨φ u.val, by simp⟩, ?_⟩
    rw [himgK, himgL, erayGauge_image_linearEquiv, erayGauge_image_linearEquiv]
    change (erayGauge K (φ.symm (φ u.val))).toReal ^ (-s) *
      (erayGauge L (φ.symm (φ u.val))).toReal ^ s = _
    rw [φ.symm_apply_apply]

/-- Exact dilation factor between centered closed balls of positive radii. -/
theorem starDilationFactor_closedBall [Nontrivial E] (s : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) :
    starDilationFactor s (closedBall (0 : E) r₁) (closedBall (0 : E) r₂) = (r₁ / r₂) ^ s := by
  refine starDilationFactor_eq_dilate s (isBoundedStarBody_closedBall hr₁) (div_pos hr₁ hr₂)
    fun u ↦ ?_
  rw [erayGauge_closedBall hr₂ u.val, erayGauge_closedBall hr₁ u.val,
    mem_sphere_zero_iff_norm.mp u.property, ENNReal.toReal_ofReal (div_nonneg zero_le_one hr₂.le),
    ENNReal.toReal_ofReal (div_nonneg zero_le_one hr₁.le)]
  field_simp

end DilationBasic

/-! ### Section 2: Inclusion infimum characterization -/

section InclusionInfimum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Inclusion infimum characterization of `Convex.starDilation`: for bounded star bodies `K, L` in
a nontrivial proper real normed space,
`starDilation K L = sInf {lam : ℝ | 0 < lam ∧ K ⊆ lam • L}`. -/
theorem starDilation_eq_sInf_subset [ProperSpace E] [Nontrivial E] {K L : Set E}
    (hK : IsBoundedStarBody K) (hL : IsBoundedStarBody L) :
    starDilation K L = sInf {lam : ℝ | 0 < lam ∧ K ⊆ lam • L} := by
  set S : Set ℝ := {lam : ℝ | 0 < lam ∧ K ⊆ lam • L}
  have hd_pos : 0 < starDilation K L := starDilationFactor_pos hK hL
  have hmem_of_gt : ∀ lam : ℝ, starDilation K L < lam → lam ∈ S := by
    intro lam hlam
    have hlam_pos : 0 < lam := hd_pos.trans hlam
    refine ⟨hlam_pos, fun x hxK ↦ ?_⟩
    by_cases hx0 : x = 0
    · subst hx0
      exact ⟨0, hL.zero_mem, smul_zero lam⟩
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hu_mem : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hnorm_pos.ne']
      let u : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, hu_mem⟩
      have hx_eq : ‖x‖ • u.val = x := by
        change ‖x‖ • (‖x‖⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      have hbound := le_starDilationFactor zero_le_one hK hL.toIsStarSetBody u
      rw [Real.rpow_neg_one, Real.rpow_one] at hbound
      have hguK_pos : 0 < (erayGauge K u.val).toReal :=
        hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere u.property)
      have hguL_le : (erayGauge L u.val).toReal ≤
          starDilation K L * (erayGauge K u.val).toReal := by
        have h := mul_le_mul_of_nonneg_left hbound hguK_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hguK_pos.ne', one_mul, ← starDilation_def] at h
        linarith
      have hgxK_le : (erayGauge K x).toReal ≤ 1 :=
        (ENNReal.toReal_mono ENNReal.one_ne_top (hK.erayGauge_le_one_of_mem hxK)).trans_eq
          ENNReal.toReal_one
      have hgxL_lt : (erayGauge L x).toReal < lam := by
        have h1 : (erayGauge L x).toReal = ‖x‖ * (erayGauge L u.val).toReal := by
          conv_lhs => rw [← hx_eq]
          exact toReal_erayGauge_smul_pos L hnorm_pos u.val
        have h2 : (erayGauge K x).toReal = ‖x‖ * (erayGauge K u.val).toReal := by
          conv_lhs => rw [← hx_eq]
          exact toReal_erayGauge_smul_pos K hnorm_pos u.val
        calc (erayGauge L x).toReal
            = ‖x‖ * (erayGauge L u.val).toReal := h1
          _ ≤ ‖x‖ * (starDilation K L * (erayGauge K u.val).toReal) :=
            mul_le_mul_of_nonneg_left hguL_le hnorm_pos.le
          _ = starDilation K L * (erayGauge K x).toReal := by rw [h2]; ring
          _ ≤ starDilation K L * 1 := mul_le_mul_of_nonneg_left hgxK_le hd_pos.le
          _ < lam := by linarith
      have hinv_lt : erayGauge L (lam⁻¹ • x) < 1 := by
        rw [← ENNReal.ofReal_toReal (hL.erayGauge_ne_top (lam⁻¹ • x)), ← ENNReal.ofReal_one]
        refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ?_
        rw [toReal_erayGauge_smul_pos L (inv_pos.mpr hlam_pos) x]
        calc lam⁻¹ * (erayGauge L x).toReal
            < lam⁻¹ * lam := mul_lt_mul_of_pos_left hgxL_lt (inv_pos.mpr hlam_pos)
          _ = 1 := inv_mul_cancel₀ hlam_pos.ne'
      exact ⟨lam⁻¹ • x, hL.mem_of_erayGauge_lt_one hinv_lt, smul_inv_smul₀ hlam_pos.ne' x⟩
  have hle_of_mem : ∀ lam ∈ S, starDilation K L ≤ lam := by
    rintro lam ⟨hlam_pos, hsub⟩
    rw [starDilation_def, starDilationFactor_def]
    refine csSup_le (sphere_nonempty_of_nontrivial.image _) ?_
    rintro _ ⟨u, -, rfl⟩
    dsimp only
    rw [Real.rpow_neg_one, Real.rpow_one]
    have hguK_pos : 0 < (erayGauge K u.val).toReal :=
      hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere u.property)
    have hgauge_le : (erayGauge (lam • L) u.val).toReal ≤ (erayGauge K u.val).toReal :=
      ENNReal.toReal_mono (hK.erayGauge_ne_top u.val) (erayGauge_anti hsub u.val)
    rw [toReal_erayGauge_smul_set_pos L hlam_pos u.val] at hgauge_le
    have hmul := mul_le_mul_of_nonneg_left hgauge_le hlam_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul] at hmul
    calc (erayGauge K u.val).toReal⁻¹ * (erayGauge L u.val).toReal
        ≤ (erayGauge K u.val).toReal⁻¹ * (lam * (erayGauge K u.val).toReal) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hguK_pos.le)
      _ = lam := by rw [← mul_assoc, mul_comm _ lam, mul_assoc,
          inv_mul_cancel₀ hguK_pos.ne', mul_one]
  have hglb : IsGLB S (starDilation K L) := by
    refine ⟨hle_of_mem, fun b hb ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    set m : ℝ := (starDilation K L + b) / 2
    have hm_gt : starDilation K L < m := by dsimp [m]; linarith
    have hm_lt : m < b := by dsimp [m]; linarith
    exact hm_lt.not_ge (hb (hmem_of_gt m hm_gt))
  exact hglb.sInf_eq.symm

end InclusionInfimum

/-! ### Section 3: Volume-ratio isoperimetric bound and equality -/

section VolumeRatio

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Volume-ratio isoperimetric lower bound on `Convex.starDilationFactor`: for bounded star bodies
`K, L` in a nontrivial finite-dimensional normed space of dimension `n` and `0 < s`,
`volume.real K ^ (s / n) * volume.real L ^ (-s / n) ≤ starDilationFactor s K L`. -/
theorem starDilationFactor_ge_volume_ratio [Nontrivial E] {s : ℝ} (hs : 0 < s) {K L : Set E}
    (hK : IsBoundedStarBody K) (hL : IsBoundedStarBody L) :
    (volume : Measure E).real K ^ (s / (Module.finrank ℝ E : ℝ)) *
      (volume : Measure E).real L ^ (-s / (Module.finrank ℝ E : ℝ)) ≤
        starDilationFactor s K L := by
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  set M : ℝ := starDilationFactor s K L
  have hM_pos : 0 < M := starDilationFactor_pos hK hL
  have hpt : ∀ u : sphere (0 : E) 1,
      (erayRadial K u.val).toReal ^ n ≤ M ^ ((n : ℝ) / s) * (erayRadial L u.val).toReal ^ n := by
    intro u
    have hu : u.val ≠ 0 := ne_zero_of_mem_sphere u.property
    have hrK_pos : 0 < (erayRadial K u.val).toReal :=
      ENNReal.toReal_pos (hK.erayRadial_pos u.val).ne' (hK.erayRadial_ne_top hu)
    have hrL_pos : 0 < (erayRadial L u.val).toReal :=
      ENNReal.toReal_pos (hL.erayRadial_pos u.val).ne' (hL.erayRadial_ne_top hu)
    have hle : (erayRadial K u.val).toReal ^ s * (erayRadial L u.val).toReal ^ (-s) ≤ M := by
      have h := le_starDilationFactor hs.le hK hL.toIsStarSetBody u
      have hK_eq : (erayRadial K u.val).toReal ^ s = (erayGauge K u.val).toReal ^ (-s) := by
        rw [erayRadial_def, ENNReal.toReal_inv, Real.inv_rpow ENNReal.toReal_nonneg,
          Real.rpow_neg ENNReal.toReal_nonneg]
      have hL_eq : (erayRadial L u.val).toReal ^ (-s) = (erayGauge L u.val).toReal ^ s := by
        rw [erayRadial_def, ENNReal.toReal_inv, Real.inv_rpow ENNReal.toReal_nonneg,
          Real.rpow_neg ENNReal.toReal_nonneg, inv_inv]
      rwa [hK_eq, hL_eq]
    have hle' : (erayRadial K u.val).toReal ^ s ≤ M * (erayRadial L u.val).toReal ^ s := by
      have h := mul_le_mul_of_nonneg_right hle (Real.rpow_pos_of_pos hrL_pos s).le
      rw [mul_assoc, ← Real.rpow_add hrL_pos, neg_add_cancel, Real.rpow_zero, mul_one] at h
      exact h
    have hexp_pos : 0 < (n : ℝ) / s := div_pos hn_pos hs
    have hrpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hrK_pos s).le hle' hexp_pos.le
    rw [← Real.rpow_mul hrK_pos.le, mul_div_cancel₀ _ hs.ne', Real.rpow_natCast,
      Real.mul_rpow hM_pos.le (Real.rpow_pos_of_pos hrL_pos s).le,
      ← Real.rpow_mul hrL_pos.le, mul_div_cancel₀ _ hs.ne', Real.rpow_natCast] at hrpow
    exact hrpow
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have hintK : Integrable (fun u : sphere (0 : E) 1 ↦ (erayRadial K u.val).toReal ^ n)
      (volume : Measure E).toSphere :=
    (hK.continuous_toReal_erayRadial.pow n).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hintL : Integrable
      (fun u : sphere (0 : E) 1 ↦ M ^ ((n : ℝ) / s) * (erayRadial L u.val).toReal ^ n)
      (volume : Measure E).toSphere :=
    (continuous_const.mul (hL.continuous_toReal_erayRadial.pow n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_le := integral_mono hintK hintL hpt
  rw [integral_const_mul] at hint_le
  have hvol_le : (volume : Measure E).real K ≤ M ^ ((n : ℝ) / s) * (volume : Measure E).real L := by
    rw [hK.volume_real_eq, hL.volume_real_eq]
    have h := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hn_pos.le)
    linarith
  have hvolK_pos : 0 < (volume : Measure E).real K :=
    ENNReal.toReal_pos hK.volume_pos.ne' hK.volume_lt_top.ne
  have hvolL_pos : 0 < (volume : Measure E).real L :=
    ENNReal.toReal_pos hL.volume_pos.ne' hL.volume_lt_top.ne
  have hsn_pos : 0 < s / (n : ℝ) := div_pos hs hn_pos
  have hrpow := Real.rpow_le_rpow hvolK_pos.le hvol_le hsn_pos.le
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hM_pos _).le hvolL_pos.le,
    ← Real.rpow_mul hM_pos.le, div_mul_div_cancel₀ hs.ne', div_self hn_pos.ne',
    Real.rpow_one] at hrpow
  have hmul := mul_le_mul_of_nonneg_right hrpow
    (Real.rpow_pos_of_pos hvolL_pos (-s / (n : ℝ))).le
  have hcancel : (volume : Measure E).real L ^ (s / (n : ℝ)) *
      (volume : Measure E).real L ^ (-s / (n : ℝ)) = 1 := by
    rw [← Real.rpow_add hvolL_pos, show s / (n : ℝ) + -s / (n : ℝ) = 0 by ring, Real.rpow_zero]
  rw [mul_assoc, hcancel, mul_one] at hmul
  exact hmul

/-- Equality in `Convex.starDilationFactor_ge_volume_ratio` when `L` is a positive dilate of `K`. -/
theorem starDilationFactor_eq_volume_ratio_of_dilate [Nontrivial E] {s : ℝ} {K L : Set E}
    (hK : IsBoundedStarBody K) (hL : IsBoundedStarBody L)
    (hdil : ∃ c : ℝ, 0 < c ∧
      ∀ u : sphere (0 : E) 1, (erayGauge L u.val).toReal = c * (erayGauge K u.val).toReal) :
    (volume : Measure E).real K ^ (s / (Module.finrank ℝ E : ℝ)) *
      (volume : Measure E).real L ^ (-s / (Module.finrank ℝ E : ℝ)) =
        starDilationFactor s K L := by
  obtain ⟨c, hc_pos, hgauge⟩ := hdil
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hvolK_pos : 0 < (volume : Measure E).real K :=
    ENNReal.toReal_pos hK.volume_pos.ne' hK.volume_lt_top.ne
  have hvolL_eq : (volume : Measure E).real L = (c⁻¹) ^ n * (volume : Measure E).real K := by
    rw [hL.volume_real_eq, hK.volume_real_eq]
    have hfun : (fun u : sphere (0 : E) 1 ↦ (erayRadial L u.val).toReal ^ n) =
        fun u : sphere (0 : E) 1 ↦ (c⁻¹) ^ n * (erayRadial K u.val).toReal ^ n := by
      funext u
      rw [erayRadial_def, ENNReal.toReal_inv, hgauge u, mul_inv, mul_pow, erayRadial_def,
        ENNReal.toReal_inv]
    rw [hfun, integral_const_mul]
    ring
  rw [starDilationFactor_eq_dilate s hK hc_pos hgauge, hvolL_eq,
    Real.mul_rpow (pow_nonneg (inv_nonneg.mpr hc_pos.le) n) hvolK_pos.le,
    mul_left_comm, ← Real.rpow_add hvolK_pos, show s / (n : ℝ) + -s / (n : ℝ) = 0 by ring,
    Real.rpow_zero, mul_one, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hc_pos.le),
    mul_div_cancel₀ _ hn_pos.ne', Real.inv_rpow hc_pos.le, Real.rpow_neg hc_pos.le, inv_inv]

end VolumeRatio

/-! ### Section 4: Spherical $L^p \to L^\infty$ limit -/

section SphericalLpLimit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Spherical $L^p \to L^\infty$ limit: for any continuous nonnegative function `φ` on the unit
sphere of a nontrivial finite-dimensional real normed space,
`(∫ u, φ u ^ p ∂volume.toSphere) ^ (1 / p) → sSup (φ '' univ)` as `p → ∞`. -/
theorem tendsto_integral_sphere_rpow_one_div_atTop [Nontrivial E]
    {φ : sphere (0 : E) 1 → ℝ} (hφ_cont : Continuous φ) (hφ_nonneg : ∀ u, 0 ≤ φ u) :
    Tendsto (fun p : ℝ ↦
      (∫ u : sphere (0 : E) 1, φ u ^ p ∂(volume : Measure E).toSphere) ^ (1 / p))
      atTop (𝓝 (sSup (φ '' univ))) := by
  set σ : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
  set M : ℝ := sSup (φ '' univ)
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have hM_bdd : BddAbove (φ '' univ) := (isCompact_univ.image hφ_cont).bddAbove
  obtain ⟨u₀, -, hu₀_max⟩ :=
    isCompact_univ.exists_isMaxOn sphere_nonempty_of_nontrivial hφ_cont.continuousOn
  have hM_eq : φ u₀ = M := by
    refine le_antisymm (le_csSup hM_bdd ⟨u₀, trivial, rfl⟩) ?_
    refine csSup_le (sphere_nonempty_of_nontrivial.image φ) ?_
    rintro _ ⟨u, -, rfl⟩
    exact hu₀_max (mem_univ u)
  have hM_nonneg : 0 ≤ M := hM_eq ▸ hφ_nonneg u₀
  have hle_M : ∀ u : sphere (0 : E) 1, φ u ≤ M := fun u ↦ le_csSup hM_bdd ⟨u, trivial, rfl⟩
  have htop : eLpNorm φ ∞ σ = ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top hφ_cont.aestronglyMeasurable]
    refine le_antisymm ?_ ?_
    · refine essSup_le_of_ae_le _ (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [Real.eNorm_eq_ofReal (hφ_nonneg u)]
      exact ENNReal.ofReal_le_ofReal (hle_M u)
    · by_contra hlt
      push Not at hlt
      set a : ℝ≥0∞ := eLpNormEssSup φ σ
      have ha_ne_top : a ≠ ⊤ := (hlt.trans ENNReal.ofReal_lt_top).ne
      have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg fun h0 ↦ by
        rw [← h0, ENNReal.ofReal_zero] at hlt
        exact not_lt_zero hlt
      have ha_lt_M : a.toReal < M := by
        rw [← ENNReal.ofReal_toReal ha_ne_top] at hlt
        exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).mp hlt
      set U : Set (sphere (0 : E) 1) := {u | a.toReal < φ u}
      have hU_open : IsOpen U := isOpen_lt continuous_const hφ_cont
      have hU_ne : U.Nonempty := ⟨u₀, by change a.toReal < φ u₀; rwa [hM_eq]⟩
      have hU_pos : σ U ≠ 0 := (hU_open.measure_pos σ hU_ne).ne'
      have hae : ∀ᵐ u ∂σ, ‖φ u‖ₑ ≤ a := ae_le_eLpNormEssSup
      have hsub : U ⊆ {u | ¬ (‖φ u‖ₑ ≤ a)} := fun u hu hle ↦ by
        rw [Real.eNorm_eq_ofReal (hφ_nonneg u), ← ENNReal.ofReal_toReal ha_ne_top] at hle
        have hle_real : φ u ≤ a.toReal :=
          (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
        exact not_lt.mpr hle_real hu
      exact hU_pos (measure_mono_null hsub (ae_iff.mp hae))
  have hlim_enn : Tendsto (fun p : ℝ ↦ eLpNorm φ (Real.toNNReal p) σ) atTop
      (𝓝 (ENNReal.ofReal M)) := by
    rw [← htop]
    have htoNN : Tendsto Real.toNNReal atTop atTop :=
      Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr
        ⟨(b : ℝ), fun x hx ↦ NNReal.coe_le_coe.mp
          (by rw [Real.coe_toNNReal x (b.coe_nonneg.trans hx)]; exact hx)⟩
    exact TauCeti.tendsto_eLpNorm_atTop.comp htoNN
  have hlim_real : Tendsto (fun p : ℝ ↦ (eLpNorm φ (Real.toNNReal p) σ).toReal) atTop (𝓝 M) := by
    have h := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hlim_enn
    simpa [Function.comp_def, ENNReal.toReal_ofReal hM_nonneg] using h
  refine hlim_real.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  set q : ℝ≥0 := Real.toNNReal p
  have hq_coe : (q : ℝ) = p := Real.coe_toNNReal p hp.le
  have hq_ne_zero : (q : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (by exact_mod_cast (hq_coe.symm ▸ hp).ne')
  have hq_toReal : (q : ℝ≥0∞).toReal = p := by rw [ENNReal.coe_toReal, hq_coe]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne_zero ENNReal.coe_ne_top
    hφ_cont.aestronglyMeasurable, hq_toReal]
  have hcongr : (fun u : sphere (0 : E) 1 ↦ ‖φ u‖ₑ ^ p) =
      fun u : sphere (0 : E) 1 ↦ ENNReal.ofReal (φ u ^ p) := by
    funext u
    rw [Real.eNorm_eq_ofReal (hφ_nonneg u), ENNReal.ofReal_rpow_of_nonneg (hφ_nonneg u) hp.le]
  rw [hcongr]
  have hint : Integrable (fun u : sphere (0 : E) 1 ↦ φ u ^ p) σ :=
    (hφ_cont.rpow_const fun _ ↦ Or.inr hp.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnonneg_ae : 0 ≤ᵐ[σ] fun u : sphere (0 : E) 1 ↦ φ u ^ p :=
    ae_of_all _ fun u ↦ Real.rpow_nonneg (hφ_nonneg u) p
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg_ae]
  have hint_nonneg : 0 ≤ ∫ u : sphere (0 : E) 1, φ u ^ p ∂σ :=
    integral_nonneg fun u ↦ Real.rpow_nonneg (hφ_nonneg u) p
  rw [ENNReal.ofReal_rpow_of_nonneg hint_nonneg (one_div_nonneg.mpr hp.le),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nonneg _)]

end SphericalLpLimit

/-! ### Section 5: Concrete witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)`:
`starDilationFactor s (closedBall 0 2) (closedBall 0 1) = 2 ^ s`. -/
theorem starDilationFactor_closedBall_two_one_finTwo (s : ℝ) :
    starDilationFactor s (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = 2 ^ s := by
  simpa using starDilationFactor_closedBall (E := EuclideanSpace ℝ (Fin 2)) s two_pos zero_lt_one

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)`:
`starDilation (closedBall 0 1) (closedBall 0 2) = 1 / 2`. -/
theorem starDilation_closedBall_one_two_finTwo :
    starDilation (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) = 1 / 2 := by
  rw [starDilation_def, starDilationFactor_closedBall (E := EuclideanSpace ℝ (Fin 2)) 1
    zero_lt_one two_pos, Real.rpow_one]

/-- Concrete inclusion-infimum witness on `EuclideanSpace ℝ (Fin 2)`:
`sInf {lam : ℝ | 0 < lam ∧ closedBall 0 1 ⊆ lam • closedBall 0 2} = 1 / 2`. -/
theorem sInf_subset_closedBall_one_two_finTwo :
    sInf {lam : ℝ | 0 < lam ∧
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
        lam • closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2} = 1 / 2 := by
  rw [← starDilation_eq_sInf_subset (isBoundedStarBody_closedBall zero_lt_one)
    (isBoundedStarBody_closedBall two_pos), starDilation_closedBall_one_two_finTwo]

end Witnesses

end Convex
