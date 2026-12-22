module

public import PaperLib.Analysis.HomogeneousGroup.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # Homogeneous Quasi-Norms, Folland–Stein Polar Decomposition, and Quasi-Ball Volumes
This module develops general continuous homogeneous quasi-norms `HomogeneousGroup.IsQuasiNorm` on
a homogeneous group `HomogeneousGroup`, global equivalence of any two homogeneous quasi-norms,
Folland–Stein polar coordinates with respect to an arbitrary homogeneous quasi-norm, exact
quasi-ball volumes, sphere nullity, spherical averages, and metric-space polar decompositions at a
basepoint (`MeasureTheory.HasPolarDecompositionAt`) instantiated on general homogeneous groups,
Euclidean spaces, and the real Heisenberg group `TauCeti.HeisenbergGroup ℝ`.
## Main declarations
- `HomogeneousGroup.IsQuasiNorm`: typeclass for continuous symmetric homogeneous quasi-norms
  $N : G \to [0, \infty)$ ($N(x^{-1}) = N(x)$, $N(\delta_r x) = r N(x)$ for $r > 0$,
  $N(x) = 0 \iff x = 1$), with canonical instances on `HomogeneousGroup.homNorm`, Euclidean norms
  on `Multiplicative (Fin d → ℝ)`, and `TauCeti.HeisenbergGroup.koranyiNorm`.
- `HomogeneousGroup.IsQuasiNorm.equiv_homNorm`, `HomogeneousGroup.IsQuasiNorm.isCompact_closedBall`,
  `HomogeneousGroup.IsQuasiNorm.exists_quasiTriangleConst`: global two-sided equivalence with
  `homNorm`, compactness of closed sublevel sets, and automatic quasi-triangle inequality.
- `HomogeneousGroup.unitSphere`, `HomogeneousGroup.quasiBall`, `HomogeneousGroup.sphericalAvg`,
  `HomogeneousGroup.unitSphereMeasure`: unit quasi-sphere $\mathfrak{S}_N$, open quasi-balls
  $B_N(x, r)$, spherical average, and Folland–Stein surface measure $\sigma_N$.
- `HomogeneousGroup.lintegral_eq_polar`, `HomogeneousGroup.integral_eq_polar`,
  `HomogeneousGroup.haarMeasure_quasiBall`, `HomogeneousGroup.haarMeasure_quasiSphere_eq_zero`:
  Folland–Stein polar integration formulas, exact quasi-ball volume
  $\mu(B_N(x, R)) = R^Q \sigma_N(\mathfrak{S}_N) / Q$, and quasi-sphere nullity.
- `MeasureTheory.HasPolarDecompositionAt`,
  `HomogeneousGroup.hasPolarDecompositionAt_of_isQuasiNorm`,
  `HomogeneousGroup.hasPolarDecompositionAt_euclidean`,
  `HomogeneousGroup.hasPolarDecompositionAt_heisenberg_koranyi`: metric-measure polar decomposition
  at a basepoint and witnesses on homogeneous groups, Euclidean spaces, and the Korányi Heisenberg
  group.

## References

* Michael Ruzhansky, Anjali Shriwastawa, Bankteshwar Tiwari, *Anisotropic weighted
  Levin-Cochran-Lee type inequalities on homogeneous Lie groups*, arXiv:2306.04379 (2023)
  (source licensed under CC BY 4.0). -/

public section

open Filter Function MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal NNReal Topology

section RealIntegralHelpers

private lemma integrableOn_rpow_of_ne_top {p : ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hpos : ∀ r ∈ s, 0 ≤ r)
    (hne : ∫⁻ r in s, ENNReal.ofReal (r ^ p) ≠ ⊤) :
    IntegrableOn (fun r : ℝ ↦ r ^ p) s volume :=
  ⟨(measurable_id.pow_const p).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal
      (ae_restrict_of_forall_mem hs fun r hr ↦ Real.rpow_nonneg (hpos r hr) p)]
    exact lt_top_iff_ne_top.mpr hne⟩
private lemma setLIntegral_Ioo_rpow_of_gt {p R : ℝ} (hp : -1 < p) (hR : 0 < R) :
    ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r ^ p) = ENNReal.ofReal (R ^ (p + 1) / (p + 1)) := by
  have hval : ∫ r in Ioo 0 R, r ^ p = R ^ (p + 1) / (p + 1) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le,
      integral_rpow (Or.inl hp), Real.zero_rpow (by linarith), sub_zero]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_Ioo_rpow_iff hR).mpr hp), hval]
  exact ae_restrict_of_forall_mem measurableSet_Ioo fun _ hr ↦ Real.rpow_nonneg hr.1.le p
private lemma setLIntegral_Ioo_rpow_eq_top_of_le {p R : ℝ} (hp : p ≤ -1) (hR : 0 < R) :
    ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r ^ p) = ⊤ := by
  by_contra hne; exact hp.not_gt ((integrableOn_Ioo_rpow_iff hR).mp
    (integrableOn_rpow_of_ne_top measurableSet_Ioo (fun _ hr ↦ hr.1.le) hne))
private lemma setLIntegral_Ioi_rpow_of_lt {p R : ℝ} (hp : p < -1) (hR : 0 < R) :
    ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ p) = ENNReal.ofReal (R ^ (p + 1) / -(p + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hp hR),
    integral_Ioi_rpow_of_lt hp hR, div_neg, neg_div]
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun _ hr ↦ Real.rpow_nonneg (hR.trans hr).le p
private lemma setLIntegral_Ioi_rpow_eq_top_of_ge {p R : ℝ} (hp : -1 ≤ p) (hR : 0 < R) :
    ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ p) = ⊤ := by
  by_contra hne; exact not_integrableOn_Ioi_rpow_of_neg_one_le hp
    (integrableOn_rpow_of_ne_top measurableSet_Ioi (fun _ hr ↦ (hR.trans hr).le) hne)
end RealIntegralHelpers

/-! ### Metric-Space Polar Decomposition at a Basepoint -/

namespace MeasureTheory

/-- A metric-like distance `d : X → X → ℝ` and Borel measure `μ` on `X` admit a **polar
decomposition at a basepoint** `a : X` with direction space `S`, surface measure `σ`, polar map
`Ψ : ℝ → S → X`, and Jacobian density `lam : ℝ → S → ℝ` if `μ {a} = 0`,
`d (Ψ r ω) a = r` for `r > 0`, `Ψ r ω → a` as `r → 0⁺`, and Lebesgue integration
decomposes as
$\int_X f(x)\,d\mu(x) =
  \int_0^\infty \int_S f(\Psi(r, \omega))\lambda(r, \omega)\,d\sigma(\omega)\,dr$.
-/
@[expose]
def HasPolarDecompositionAt {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (d : X → X → ℝ) (a : X) {S : Type*} [MeasurableSpace S]
    (σ : Measure S) (Ψ : ℝ → S → X) (lam : ℝ → S → ℝ) : Prop :=
  μ {a} = 0 ∧
  (∀ {r : ℝ}, 0 < r → ∀ ω : S, d (Ψ r ω) a = r) ∧
  (∀ ω : S, Tendsto (fun r : ℝ ↦ Ψ r ω) (𝓝[>] 0) (𝓝 a)) ∧
  ∀ {f : X → ℝ≥0∞}, Measurable f →
    ∫⁻ x : X, f x ∂μ =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ ω : S, f (Ψ r ω) * ENNReal.ofReal (lam r ω) ∂σ

end MeasureTheory

/-! ### Homogeneous Quasi-Norms and Equivalence with `homNorm` -/

namespace HomogeneousGroup

section DilationMeasurability

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

/-- Joint continuity of the anisotropic dilation map `(r, x) ↦ dilation r x`. -/
@[fun_prop]
theorem continuous_dilation_prod : Continuous (fun p : ℝ × G ↦ dilation p.1 p.2) := by
  simp only [dilation_def]
  exact coords.symm.continuous.comp (continuous_pi fun i ↦
    (continuous_fst.rpow_const fun _ ↦ Or.inr (weights_pos (G := G) i).le).mul
      ((continuous_apply i).comp (coords.continuous.comp continuous_snd)))

/-- Joint Borel measurability of the anisotropic dilation map `(r, x) ↦ dilation r x`. -/
@[fun_prop]
theorem measurable_dilation_prod : Measurable (fun p : ℝ × G ↦ dilation p.1 p.2) :=
  continuous_dilation_prod.measurable

/-- Borel measurability of `x ↦ dilation r x` for fixed `r : ℝ`. -/
@[fun_prop]
theorem measurable_dilation_right (r : ℝ) : Measurable (dilation r : G → G) :=
  (continuous_dilation r).measurable

/-- Borel measurability of `r ↦ dilation r x` for fixed `x : G`. -/
@[fun_prop]
theorem measurable_dilation_left (x : G) : Measurable (fun r : ℝ ↦ dilation r x) :=
  measurable_dilation_prod.comp (measurable_id.prodMk measurable_const)

/-- On any nontrivial homogeneous group, the identity singleton has Haar measure zero. -/
theorem haarMeasure_singleton_one [Nontrivial G] : haarMeasure G ({1} : Set G) = 0 := by
  have : T2Space G := t2Space G
  rw [haarMeasure_def, Measure.map_apply coords.symm.continuous.measurable
    (measurableSet_singleton 1)]
  have hpre : coords.symm ⁻¹' ({1} : Set G) = ({0} : Set (Fin (dim G) → ℝ)) := by
    ext u; simp [coords.symm_apply_eq, coords_one]
  have : Nonempty (Fin (dim G)) := ⟨⟨0, dim_pos (G := G)⟩⟩
  rw [hpre]; exact measure_singleton (0 : Fin (dim G) → ℝ)

end DilationMeasurability

/-- A **homogeneous quasi-norm** on a homogeneous group `G` is a continuous function
`N : G → [0, ∞)` symmetric under inversion, degree-one homogeneous under positive dilations, and
vanishing only at the group identity `1`. -/
class IsQuasiNorm {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G] (N : G → ℝ) : Prop where
  /-- Continuity of `N`. -/
  continuous_norm : Continuous N
  /-- Nonnegativity of `N`. -/
  nonneg : ∀ x : G, 0 ≤ N x
  /-- Inversion symmetry `N x⁻¹ = N x`. -/
  norm_inv : ∀ x : G, N x⁻¹ = N x
  /-- Degree-one homogeneity under positive dilations. -/
  norm_dilation : ∀ {r : ℝ}, 0 < r → ∀ x : G, N (dilation r x) = r * N x
  /-- Definiteness `N x = 0 ↔ x = 1`. -/
  eq_zero_iff : ∀ {x : G}, N x = 0 ↔ x = 1

section UnitSphereAndBalls

variable {G : Type*}

/-- The unit quasi-sphere $\mathfrak{S}_N = \{x \in G : N(x) = 1\}$. -/
@[expose] def unitSphere (N : G → ℝ) : Set G := {x : G | N x = 1}
theorem unitSphere_def (N : G → ℝ) : unitSphere N = {x : G | N x = 1} := rfl
@[simp, grind =] theorem mem_unitSphere_iff {N : G → ℝ} {x : G} :
    x ∈ unitSphere N ↔ N x = 1 := Iff.rfl

/-- Punctured open unit quasi-ball $\{x \in G : 0 < N(x) < 1\}$. -/
@[expose] def puncturedUnitBall (N : G → ℝ) : Set G := {x : G | 0 < N x ∧ N x < 1}
theorem puncturedUnitBall_def (N : G → ℝ) :
    puncturedUnitBall N = {x : G | 0 < N x ∧ N x < 1} := rfl
@[simp, grind =] theorem mem_puncturedUnitBall_iff {N : G → ℝ} {x : G} :
    x ∈ puncturedUnitBall N ↔ 0 < N x ∧ N x < 1 := Iff.rfl

variable [Group G]

/-- Open **quasi-ball** $B_N(x, r) := \{y \in G : N(x^{-1} y) < r\}$ with respect to `N`. -/
@[expose] def quasiBall (N : G → ℝ) (x : G) (r : ℝ) : Set G := {y : G | N (x⁻¹ * y) < r}
theorem quasiBall_def (N : G → ℝ) (x : G) (r : ℝ) :
    quasiBall N x r = {y : G | N (x⁻¹ * y) < r} := rfl
@[simp, grind =] theorem mem_quasiBall_iff {N : G → ℝ} {x y : G} {r : ℝ} :
    y ∈ quasiBall N x r ↔ N (x⁻¹ * y) < r := Iff.rfl

/-- Closed **quasi-ball** $\overline{B}_N(x, R) := \{y \in G : N(x^{-1} y) \le R\}$. -/
@[expose] def closedBall (N : G → ℝ) (x : G) (R : ℝ) : Set G := {y : G | N (x⁻¹ * y) ≤ R}
theorem closedBall_def (N : G → ℝ) (x : G) (R : ℝ) :
    closedBall N x R = {y : G | N (x⁻¹ * y) ≤ R} := rfl
@[simp, grind =] theorem mem_closedBall_iff {N : G → ℝ} {x y : G} {R : ℝ} :
    y ∈ closedBall N x R ↔ N (x⁻¹ * y) ≤ R := Iff.rfl

end UnitSphereAndBalls

section GeneralQuasiNorm

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

/-- Radial projection onto the unit quasi-sphere: $\pi_N(x) := \delta_{N(x)^{-1}}(x)$. -/
@[expose] noncomputable def radialProj (N : G → ℝ) (x : G) : G := dilation (N x)⁻¹ x
theorem radialProj_def (N : G → ℝ) (x : G) : radialProj N x = dilation (N x)⁻¹ x := rfl

/-- The canonical homogeneous norm `HomogeneousGroup.homNorm` is a homogeneous quasi-norm. -/
instance instIsQuasiNormHomNorm : IsQuasiNorm (homNorm : G → ℝ) where
  continuous_norm := continuous_homNorm
  nonneg := homNorm_nonneg
  norm_inv := homNorm_inv
  norm_dilation hr x := homNorm_dilation hr.le x
  eq_zero_iff := homNorm_eq_zero_iff

namespace IsQuasiNorm

variable {N : G → ℝ} [hN : IsQuasiNorm N]

theorem norm_one : N (1 : G) = 0 := hN.eq_zero_iff.mpr rfl
/-- Measurability of a homogeneous quasi-norm `N`. -/
theorem measurable : Measurable N := hN.continuous_norm.measurable
/-- Nonvanishing away from the identity `1`. -/
theorem ne_zero_iff {x : G} : N x ≠ 0 ↔ x ≠ 1 := hN.eq_zero_iff.not
/-- Positivity `0 < N x ↔ x ≠ 1`. -/
theorem pos_iff {x : G} : 0 < N x ↔ x ≠ 1 := (hN.nonneg x).lt_iff_ne'.trans ne_zero_iff
/-- Degree-one homogeneity of `N` under all nonnegative dilations `r ≥ 0`. -/
theorem norm_dilation_nonneg {r : ℝ} (hr : 0 ≤ r) (x : G) : N (dilation r x) = r * N x := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp [norm_one]
  · exact hN.norm_dilation hpos x
/-- Positivity of `N x` for `x ≠ 1`. -/
theorem pos_of_ne_one {x : G} (hx : x ≠ 1) : 0 < N x := pos_iff.mpr hx

/-- Any homogeneous quasi-norm `N` is globally two-sided equivalent to `homNorm`. -/
theorem equiv_homNorm :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ x : G, c₁ * homNorm x ≤ N x ∧ N x ≤ c₂ * homNorm x := by
  by_cases hnt : Nontrivial G
  · let S : Set G := {x : G | homNorm x = 1}
    have hS_comp : IsCompact S := (isCompact_closedHomBall 1).of_isClosed_subset
      (isClosed_eq continuous_homNorm continuous_const) (fun _ hx ↦ hx.le)
    obtain ⟨x₀, hx₀⟩ := exists_ne (1 : G)
    have hnx₀ : 0 < homNorm x₀ :=
      lt_of_le_of_ne (homNorm_nonneg x₀) (Ne.symm (mt homNorm_eq_zero_iff.mp hx₀))
    have hS_ne : S.Nonempty := ⟨dilation (homNorm x₀)⁻¹ x₀, by
      change homNorm (dilation (homNorm x₀)⁻¹ x₀) = 1
      rw [homNorm_dilation (inv_pos.mpr hnx₀).le, inv_mul_cancel₀ hnx₀.ne']⟩
    obtain ⟨xmin, hxminS, hxmin⟩ := hS_comp.exists_isMinOn hS_ne hN.continuous_norm.continuousOn
    obtain ⟨xmax, hxmaxS, hxmax⟩ := hS_comp.exists_isMaxOn hS_ne hN.continuous_norm.continuousOn
    refine ⟨N xmin, N xmax, pos_of_ne_one fun h ↦ by simp [S, h] at hxminS,
      hxmin hxmaxS, fun x ↦ ?_⟩
    by_cases hx : x = 1
    · simp [hx, hN.norm_one]
    · have hnx : 0 < homNorm x :=
        lt_of_le_of_ne (homNorm_nonneg x) (Ne.symm (mt homNorm_eq_zero_iff.mp hx))
      have huS : dilation (homNorm x)⁻¹ x ∈ S := by
        change homNorm (dilation (homNorm x)⁻¹ x) = 1
        rw [homNorm_dilation (inv_pos.mpr hnx).le, inv_mul_cancel₀ hnx.ne']
      have hNx : N x = homNorm x * N (dilation (homNorm x)⁻¹ x) := by
        conv_lhs => rw [← dilation_dilation_inv hnx x, hN.norm_dilation hnx]
      rw [hNx]; exact ⟨mul_comm (N xmin) _ ▸ mul_le_mul_of_nonneg_left (hxmin huS) hnx.le,
        mul_comm (N xmax) _ ▸ mul_le_mul_of_nonneg_left (hxmax huS) hnx.le⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨1, 1, zero_lt_one, le_rfl, fun x ↦ ?_⟩
    rw [Subsingleton.elim x 1, hN.norm_one, homNorm_one, mul_zero]; exact ⟨le_rfl, le_rfl⟩

/-- Every closed sublevel set `{x : G | N x ≤ R}` of a homogeneous quasi-norm is compact. -/
theorem isCompact_closedBall (R : ℝ) : IsCompact {x : G | N x ≤ R} := by
  obtain ⟨c₁, _, hc₁, _, hequiv⟩ := equiv_homNorm (N := N)
  refine (isCompact_closedHomBall (R / c₁)).of_isClosed_subset
    (isClosed_le hN.continuous_norm continuous_const) fun x hx ↦ ?_
  change homNorm x ≤ R / c₁; rw [le_div_iff₀ hc₁, mul_comm]; exact (hequiv x).1.trans hx

/-- Automatic quasi-triangle inequality for any homogeneous quasi-norm `N`. -/
theorem exists_quasiTriangleConst :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : G, N (x * y) ≤ C * (N x + N y) := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hequiv⟩ := equiv_homNorm (N := N)
  let C : ℝ := max 1 (c₂ / c₁ * quasiTriangleConst G)
  refine ⟨C, le_max_left _ _, fun x y ↦ ?_⟩
  have h3 : homNorm x + homNorm y ≤ (N x + N y) / c₁ := by
    rw [le_div_iff₀ hc₁]; linarith [(hequiv x).1, (hequiv y).1]
  calc N (x * y)
    _ ≤ c₂ * (quasiTriangleConst G * ((N x + N y) / c₁)) :=
        (hequiv (x * y)).2.trans (mul_le_mul_of_nonneg_left ((homNorm_mul_le x y).trans
          (mul_le_mul_of_nonneg_left h3 quasiTriangleConst_pos.le)) (hc₁.trans_le hc₁₂).le)
    _ = (c₂ / c₁ * quasiTriangleConst G) * (N x + N y) := by ring
    _ ≤ C * (N x + N y) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg (hN.nonneg x) (hN.nonneg y))

end IsQuasiNorm

/-! ### Unit Sphere, Quasi-Balls, Spherical Average, and Folland–Stein Surface Measure -/

theorem isCompact_unitSphere (N : G → ℝ) [hN : IsQuasiNorm N] : IsCompact (unitSphere N) :=
  (hN.isCompact_closedBall 1).of_isClosed_subset
    (isClosed_eq hN.continuous_norm continuous_const) (fun _ hx ↦ hx.le)
theorem measurableSet_unitSphere (N : G → ℝ) [hN : IsQuasiNorm N] :
    MeasurableSet (unitSphere N) := by
  have : T2Space G := t2Space G; exact (isCompact_unitSphere N).measurableSet
theorem unitSphere_nonempty [Nontrivial G] (N : G → ℝ) [hN : IsQuasiNorm N] :
    (unitSphere N).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (1 : G); have hnx₀ : 0 < N x₀ := hN.pos_of_ne_one hx₀
  exact ⟨dilation (N x₀)⁻¹ x₀, by
    rw [mem_unitSphere_iff, hN.norm_dilation (inv_pos.mpr hnx₀), inv_mul_cancel₀ hnx₀.ne']⟩
theorem isOpen_quasiBall (N : G → ℝ) [hN : IsQuasiNorm N] (x : G) (r : ℝ) :
    IsOpen (quasiBall N x r) :=
  isOpen_lt (hN.continuous_norm.comp (continuous_const.mul continuous_id)) continuous_const
theorem measurableSet_quasiBall (N : G → ℝ) [hN : IsQuasiNorm N] (x : G) (r : ℝ) :
    MeasurableSet (quasiBall N x r) := (isOpen_quasiBall N x r).measurableSet
theorem quasiBall_eq_left_mul_dilation (N : G → ℝ) [hN : IsQuasiNorm N] (x : G) {r : ℝ}
    (hr : 0 < r) : quasiBall N x r = (fun y ↦ x * dilation r y) '' quasiBall N 1 1 := by
  ext y; constructor
  · intro hy; refine ⟨dilation r⁻¹ (x⁻¹ * y), ?_, by
      dsimp only; rw [dilation_dilation_inv hr, mul_inv_cancel_left]⟩
    rw [mem_quasiBall_iff, inv_one, one_mul, hN.norm_dilation (inv_pos.mpr hr),
      inv_mul_lt_iff₀ hr, mul_one]; exact hy
  · rintro ⟨z, hz, rfl⟩
    rw [mem_quasiBall_iff, inv_mul_cancel_left, hN.norm_dilation hr]
    have hz' : N z < 1 := by simpa using hz
    nlinarith
theorem isClosed_closedBall (N : G → ℝ) [hN : IsQuasiNorm N] (x : G) (R : ℝ) :
    IsClosed (closedBall N x R) :=
  isClosed_le (hN.continuous_norm.comp (continuous_const.mul continuous_id)) continuous_const
@[measurability]
theorem measurableSet_closedBall (N : G → ℝ) [hN : IsQuasiNorm N] (x : G) (R : ℝ) :
    MeasurableSet (closedBall N x R) := (isClosed_closedBall N x R).measurableSet
theorem isClosed_unitSphere (N : G → ℝ) [hN : IsQuasiNorm N] : IsClosed (unitSphere N) :=
  isClosed_eq hN.continuous_norm continuous_const
theorem isCompact_sphere (N : G → ℝ) [hN : IsQuasiNorm N] (r : ℝ) :
    IsCompact {x : G | N x = r} :=
  (hN.isCompact_closedBall r).of_isClosed_subset
    (isClosed_eq hN.continuous_norm continuous_const) fun _ hx ↦ hx.le
@[measurability] theorem measurableSet_puncturedUnitBall (N : G → ℝ) [hN : IsQuasiNorm N] :
    MeasurableSet (puncturedUnitBall N) :=
  (isOpen_lt continuous_const hN.continuous_norm).measurableSet.inter
    (isOpen_lt hN.continuous_norm continuous_const).measurableSet
theorem haarMeasure_closedBall_lt_top (N : G → ℝ) [hN : IsQuasiNorm N] (x : G) (R : ℝ) :
    haarMeasure G (closedBall N x R) < ⊤ := by
  rw [show closedBall N x R = (fun y : G ↦ x * y) '' {y : G | N y ≤ R} by
    ext y; simp [closedBall]]
  exact ((hN.isCompact_closedBall R).image (continuous_const.mul continuous_id)).measure_lt_top
theorem haarMeasure_quasiBall_lt_top (N : G → ℝ) [hN : IsQuasiNorm N] (x : G) (R : ℝ) :
    haarMeasure G (quasiBall N x R) < ⊤ :=
  (measure_mono fun _ h ↦ (mem_quasiBall_iff.mp h).le).trans_lt
    (haarMeasure_closedBall_lt_top N x R)
theorem haarMeasure_puncturedUnitBall_lt_top (N : G → ℝ) [hN : IsQuasiNorm N] :
    haarMeasure G (puncturedUnitBall N) < ⊤ :=
  (measure_mono fun _ (hx : _ ∈ puncturedUnitBall N) ↦
    (mem_puncturedUnitBall_iff.mp hx).2.le).trans_lt (hN.isCompact_closedBall 1).measure_lt_top
theorem haarMeasure_quasiBall_pos (N : G → ℝ) [hN : IsQuasiNorm N] (x : G) {r : ℝ}
    (hr : 0 < r) : 0 < haarMeasure G (quasiBall N x r) :=
  (isOpen_quasiBall N x r).measure_pos (haarMeasure G) ⟨x, by simp [IsQuasiNorm.norm_one, hr]⟩
theorem haarMeasure_puncturedUnitBall_pos [Nontrivial G] (N : G → ℝ) [hN : IsQuasiNorm N] :
    0 < haarMeasure G (puncturedUnitBall N) := by
  have hsub : quasiBall N 1 1 \ {1} ⊆ puncturedUnitBall N :=
    fun _ hx ↦ ⟨hN.pos_of_ne_one hx.2, by simpa using hx.1⟩
  have hopen := haarMeasure_quasiBall_pos N 1 zero_lt_one
  rw [← measure_sdiff_null (haarMeasure_singleton_one (G := G))] at hopen
  exact hopen.trans_le (measure_mono hsub)
@[fun_prop] theorem measurable_radialProj (N : G → ℝ) [hN : IsQuasiNorm N] :
    Measurable (radialProj N) :=
  measurable_dilation_prod.comp (hN.measurable.inv.prodMk measurable_id)
theorem radialProj_mem_unitSphere (N : G → ℝ) [hN : IsQuasiNorm N] {x : G} (hx : x ≠ 1) :
    radialProj N x ∈ unitSphere N := by
  rw [mem_unitSphere_iff, radialProj_def, hN.norm_dilation (inv_pos.mpr (hN.pos_of_ne_one hx)),
    inv_mul_cancel₀ (hN.pos_of_ne_one hx).ne']

/-- Folland–Stein **surface measure** $\sigma_N$ on `G` supported on `unitSphere N`, defined by
$\sigma_N(E) = Q \cdot \mu(\{x \in G : 0 < N(x) \le 1,\, \delta_{N(x)^{-1}}(x) \in E\})$. -/
@[expose] noncomputable def unitSphereMeasure (N : G → ℝ) : Measure G :=
  ENNReal.ofReal (homDim G) •
    Measure.map (radialProj N) ((haarMeasure G).restrict {x : G | 0 < N x ∧ N x ≤ 1})
theorem unitSphereMeasure_def (N : G → ℝ) : unitSphereMeasure N = ENNReal.ofReal (homDim G) •
    Measure.map (fun x : G ↦ dilation (N x)⁻¹ x)
      ((haarMeasure G).restrict {x : G | 0 < N x ∧ N x ≤ 1}) := rfl
private lemma unitSphereMeasure_eq_map_radialProj (N : G → ℝ) :
    unitSphereMeasure N = ENNReal.ofReal (homDim G) •
      Measure.map (radialProj N) ((haarMeasure G).restrict {x : G | 0 < N x ∧ N x ≤ 1}) := rfl
theorem unitSphereMeasure_compl_unitSphere (N : G → ℝ) [hN : IsQuasiNorm N] :
    unitSphereMeasure N (unitSphere N)ᶜ = 0 := by
  rw [unitSphereMeasure_eq_map_radialProj, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_radialProj N) (measurableSet_unitSphere N).compl,
    Measure.restrict_apply (measurable_radialProj N (measurableSet_unitSphere N).compl)]
  have hempty :
      (radialProj N ⁻¹' (unitSphere N)ᶜ) ∩ {x : G | 0 < N x ∧ N x ≤ 1} = ∅ := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_unitSphere_iff,
      radialProj_def, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hne hx0 _; apply hne; rw [hN.norm_dilation (inv_pos.mpr hx0), inv_mul_cancel₀ hx0.ne']
  rw [hempty, measure_empty, mul_zero]
@[simp] theorem unitSphereMeasure_unitSphere (N : G → ℝ) [hN : IsQuasiNorm N] :
    unitSphereMeasure N (unitSphere N) = unitSphereMeasure N Set.univ := by
  rw [← measure_add_measure_compl (measurableSet_unitSphere N),
    unitSphereMeasure_compl_unitSphere N, add_zero]
theorem unitSphereMeasure_ne_top (N : G → ℝ) [hN : IsQuasiNorm N] :
    unitSphereMeasure N Set.univ ≠ ⊤ := by
  rw [unitSphereMeasure_eq_map_radialProj, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_radialProj N) MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((measure_mono fun _ (hx : _ ∈ {x : G | 0 < N x ∧ N x ≤ 1}) ↦ hx.2).trans_lt
      (hN.isCompact_closedBall 1).measure_lt_top).ne
instance instIsFiniteMeasureUnitSphereMeasure (N : G → ℝ) [hN : IsQuasiNorm N] :
    IsFiniteMeasure (unitSphereMeasure N) := ⟨(unitSphereMeasure_ne_top N).lt_top⟩
private lemma regular_of_isFinite (μ : Measure G) [IsFiniteMeasure μ] : μ.Regular := by
  have : TopologicalSpace.PseudoMetrizableSpace G :=
    (coords (G := G)).isInducing.pseudoMetrizableSpace
  have : SigmaCompactSpace G := ⟨by
    rw [← (coords (G := G)).symm.surjective.range_eq, ← image_univ]
    exact isSigmaCompact_univ.image (coords (G := G)).symm.continuous⟩
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (μ := μ)
instance regular_unitSphereMeasure (N : G → ℝ) [hN : IsQuasiNorm N] :
    (unitSphereMeasure N).Regular := regular_of_isFinite (unitSphereMeasure N)
theorem ae_mem_unitSphere (N : G → ℝ) [hN : IsQuasiNorm N] :
    ∀ᵐ y ∂unitSphereMeasure N, y ∈ unitSphere N :=
  mem_ae_iff.mpr (unitSphereMeasure_compl_unitSphere N)
theorem ae_apply_eq_one (N : G → ℝ) [hN : IsQuasiNorm N] :
    ∀ᵐ y ∂unitSphereMeasure N, N y = 1 := ae_mem_unitSphere N
theorem ae_apply_dilation_eq (N : G → ℝ) [hN : IsQuasiNorm N] {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ y ∂unitSphereMeasure N, N (dilation r y) = r := by
  filter_upwards [ae_apply_eq_one N] with y hy; rw [hN.norm_dilation_nonneg hr, hy, mul_one]
theorem unitSphereMeasure_pos [Nontrivial G] (N : G → ℝ) [hN : IsQuasiNorm N] :
    0 < unitSphereMeasure N (unitSphere N) := by
  rw [unitSphereMeasure_unitSphere, unitSphereMeasure_eq_map_radialProj, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_radialProj N) MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (homDim_pos (G := G))).ne'
    ((haarMeasure_puncturedUnitBall_pos N).trans_le (measure_mono fun _ hx ↦
      And.intro (mem_puncturedUnitBall_iff.mp hx).1 (mem_puncturedUnitBall_iff.mp hx).2.le)).ne'
theorem unitSphereMeasure_univ_pos [Nontrivial G] (N : G → ℝ) [hN : IsQuasiNorm N] :
    0 < unitSphereMeasure N Set.univ := by
  rw [← unitSphereMeasure_unitSphere N]; exact unitSphereMeasure_pos N

/-- Total surface area $|\mathfrak{S}_N| := \sigma_N(\mathfrak{S}_N)$ of the unit quasi-sphere.
-/
@[expose] noncomputable def sphereArea (N : G → ℝ) : ℝ :=
  (unitSphereMeasure N Set.univ).toReal
theorem sphereArea_def (N : G → ℝ) : sphereArea N = (unitSphereMeasure N Set.univ).toReal := rfl
theorem sphereArea_nonneg (N : G → ℝ) : 0 ≤ sphereArea N := ENNReal.toReal_nonneg
theorem sphereArea_pos [Nontrivial G] (N : G → ℝ) [hN : IsQuasiNorm N] : 0 < sphereArea N :=
  ENNReal.toReal_pos (unitSphereMeasure_univ_pos N).ne' (unitSphereMeasure_ne_top N)
theorem sphereArea_ne_zero [Nontrivial G] (N : G → ℝ) [hN : IsQuasiNorm N] :
    sphereArea N ≠ 0 := (sphereArea_pos N).ne'
@[simp] theorem ofReal_sphereArea (N : G → ℝ) [hN : IsQuasiNorm N] :
    ENNReal.ofReal (sphereArea N) = unitSphereMeasure N Set.univ :=
  ENNReal.ofReal_toReal (unitSphereMeasure_ne_top N)

/-- **Polar homeomorphism** $(0, \infty) \times \mathfrak{S}_N \xrightarrow{\sim} G \setminus \{1\}$
sending $(r, y) \mapsto \delta_r(y)$ with inverse
$x \mapsto (N(x), \delta_{N(x)^{-1}}(x))$. -/
@[expose] noncomputable def IsQuasiNorm.polarHomeomorph (N : G → ℝ) [hN : IsQuasiNorm N] :
    (Ioi (0 : ℝ) × unitSphere N) ≃ₜ ({(1 : G)}ᶜ : Set G) where
  toFun := fun ⟨⟨r, hr⟩, ⟨y, hy⟩⟩ ↦ ⟨dilation r y, mem_compl_singleton_iff.mpr <| hN.ne_zero_iff.mp
    <| by rw [hN.norm_dilation hr, mem_unitSphere_iff.mp hy, mul_one]; exact hr.out.ne'⟩
  invFun := fun ⟨x, hx⟩ ↦ (⟨N x, hN.pos_iff.mpr (mem_compl_singleton_iff.mp hx)⟩,
    ⟨dilation (N x)⁻¹ x, radialProj_mem_unitSphere N (mem_compl_singleton_iff.mp hx)⟩)
  left_inv := fun ⟨⟨r, hr⟩, ⟨y, hy⟩⟩ ↦ Prod.ext
    (Subtype.ext <| by change N (dilation r y) = r
                       rw [hN.norm_dilation hr, mem_unitSphere_iff.mp hy, mul_one])
    (Subtype.ext <| by
      change dilation (N (dilation r y))⁻¹ (dilation r y) = y
      rw [hN.norm_dilation hr, mem_unitSphere_iff.mp hy, mul_one, dilation_inv_dilation hr])
  right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext
    (dilation_dilation_inv (hN.pos_iff.mpr (mem_compl_singleton_iff.mp hx)) x)
  continuous_toFun := (continuous_dilation_prod.comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
  continuous_invFun := ((hN.continuous_norm.comp continuous_subtypeVal).subtype_mk _).prodMk
    ((continuous_dilation_prod.comp (((hN.continuous_norm.comp continuous_subtypeVal).inv₀
      (fun x ↦ hN.ne_zero_iff.mpr (mem_compl_singleton_iff.mp x.property))).prodMk
      continuous_subtypeVal)).subtype_mk _)

@[simp, grind =]
theorem IsQuasiNorm.polarHomeomorph_apply (N : G → ℝ) [hN : IsQuasiNorm N]
    (p : Ioi (0 : ℝ) × unitSphere N) :
    (IsQuasiNorm.polarHomeomorph N p : G) = dilation p.1.val p.2.val := rfl

@[simp, grind =]
theorem IsQuasiNorm.polarHomeomorph_symm_apply_fst (N : G → ℝ) [hN : IsQuasiNorm N]
    (x : ({(1 : G)}ᶜ : Set G)) :
    ((IsQuasiNorm.polarHomeomorph N |>.symm x).1 : ℝ) = N x.val := rfl

@[simp, grind =]
theorem IsQuasiNorm.polarHomeomorph_symm_apply_snd (N : G → ℝ) [hN : IsQuasiNorm N]
    (x : ({(1 : G)}ᶜ : Set G)) :
    ((IsQuasiNorm.polarHomeomorph N |>.symm x).2 : G) = dilation (N x.val)⁻¹ x.val := rfl

theorem IsQuasiNorm.polarHomeomorph_symm_apply (N : G → ℝ) [hN : IsQuasiNorm N]
    (x : ({(1 : G)}ᶜ : Set G)) :
    (IsQuasiNorm.polarHomeomorph N).symm x =
      (⟨N x.val, hN.pos_iff.mpr (mem_compl_singleton_iff.mp x.property)⟩,
       ⟨dilation (N x.val)⁻¹ x.val, mem_unitSphere_iff.mpr <| by
         rw [hN.norm_dilation (inv_pos.mpr (hN.pos_iff.mpr
             (mem_compl_singleton_iff.mp x.property))),
           inv_mul_cancel₀ (hN.ne_zero_iff.mpr (mem_compl_singleton_iff.mp x.property))]⟩) := rfl

theorem unitSphereMeasure_comap_apply (N : G → ℝ) [hN : IsQuasiNorm N]
    {E : Set (unitSphere N)} (hE : MeasurableSet E) :
    Measure.comap Subtype.val (unitSphereMeasure N) E = ENNReal.ofReal (homDim G) *
      haarMeasure G
        {x : G | 0 < N x ∧ N x ≤ 1 ∧ dilation (N x)⁻¹ x ∈ (Subtype.val '' E)} := by
  have himg : MeasurableSet (Subtype.val '' E) := (measurableSet_unitSphere N).subtype_image hE
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ (measurableSet_unitSphere N).subtype_image hs) _ hE,
    unitSphereMeasure_eq_map_radialProj, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_radialProj N) himg,
    Measure.restrict_apply (measurable_radialProj N himg)]
  congr 2; ext x; simp only [mem_inter_iff, mem_preimage, radialProj_def, mem_ofPred_eq]; tauto

theorem unitSphereMeasure_comap_univ (N : G → ℝ) [hN : IsQuasiNorm N] :
    Measure.comap Subtype.val (unitSphereMeasure N) (Set.univ : Set (unitSphere N)) =
      unitSphereMeasure N Set.univ := by
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ (measurableSet_unitSphere N).subtype_image hs) _ MeasurableSet.univ,
    Set.image_univ, Subtype.range_coe_subtype, ofPred_mem_eq, unitSphereMeasure_unitSphere]

instance instIsFiniteMeasureUnitSphereMeasureComap (N : G → ℝ) [hN : IsQuasiNorm N] :
    IsFiniteMeasure (Measure.comap (Subtype.val : unitSphere N → G) (unitSphereMeasure N)) :=
  ⟨by rw [unitSphereMeasure_comap_univ]; exact (unitSphereMeasure_ne_top N).lt_top⟩

theorem regular_unitSphereMeasure_comap (N : G → ℝ) [hN : IsQuasiNorm N] :
    (Measure.comap (Subtype.val : unitSphere N → G) (unitSphereMeasure N)).Regular := by
  have : T2Space G := t2Space G
  have : SecondCountableTopology G := (coords (G := G)).isEmbedding.secondCountableTopology
  have : CompactSpace (unitSphere N) := isCompact_iff_compactSpace.mp (isCompact_unitSphere N)
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure
    (μ := Measure.comap (Subtype.val : unitSphere N → G) (unitSphereMeasure N))

/-- Spherical average
$u_1(x) := |\mathfrak{S}_N|^{-1} \int_{\mathfrak{S}_N} u(\delta_{N(x)} \sigma)\,d\sigma_N(\sigma)$.
-/
@[expose] noncomputable def sphericalAvg (N : G → ℝ) (u : G → ℝ) (x : G) : ℝ :=
  (unitSphereMeasure N (unitSphere N)).toReal⁻¹ *
    ∫ ω in unitSphere N, u (dilation (N x) ω) ∂unitSphereMeasure N
theorem sphericalAvg_def (N : G → ℝ) (u : G → ℝ) (x : G) :
    sphericalAvg N u x = (unitSphereMeasure N (unitSphere N)).toReal⁻¹ *
      ∫ ω in unitSphere N, u (dilation (N x) ω) ∂unitSphereMeasure N := rfl

/-! ### Folland–Stein Polar Decomposition and Quasi-Ball Volumes -/

private noncomputable def polarCoordsMap (N : G → ℝ) (x : G) : ℝ × G :=
  (N x, dilation (N x)⁻¹ x)
private theorem measurable_polarCoordsMap (N : G → ℝ) [hN : IsQuasiNorm N] :
    Measurable (polarCoordsMap N) := hN.measurable.prodMk (measurable_radialProj N)

section Polar
variable [Nontrivial G] (N : G → ℝ) [hN : IsQuasiNorm N]
private noncomputable def polarRadialMeasure : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun r ↦ ENNReal.ofReal (r ^ (homDim G - 1)))
private theorem polarRadialMeasure_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    polarRadialMeasure (G := G) (Ioc a b) =
      ENNReal.ofReal ((b ^ homDim G - a ^ homDim G) / homDim G) := by
  have hQ : 0 < homDim G := homDim_pos (G := G)
  rw [polarRadialMeasure, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr fun _ (hx : _ ∈ Ioc a b) ↦ ha.trans_lt hx.1,
    ← ofReal_integral_eq_lintegral_ofReal (intervalIntegrable_rpow' (by linarith)).1
      (ae_restrict_of_forall_mem measurableSet_Ioc
        fun _ hr ↦ Real.rpow_nonneg (ha.trans hr.1.le) _),
    ← intervalIntegral.integral_of_le hab, integral_rpow (Or.inl (by linarith)), sub_add_cancel]
private theorem sigmaFinite_polarRadialMeasure : SigmaFinite (polarRadialMeasure (G := G)) :=
  ⟨⟨fun n ↦ Iic ((n : ℝ) + 1), fun _ ↦ mem_univ _, fun n ↦ by
      rw [polarRadialMeasure, withDensity_apply _ measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi,
        ← inter_eq_left.mpr (Ioc_subset_Ioi_self : Ioc 0 ((n : ℝ) + 1) ⊆ Ioi 0),
        ← Measure.restrict_restrict measurableSet_Ioc, ← withDensity_apply _ measurableSet_Ioc,
        ← polarRadialMeasure, polarRadialMeasure_Ioc (G := G) le_rfl (by positivity)]
      exact ENNReal.ofReal_lt_top,
    iUnion_eq_univ_iff.mpr fun r ↦ let ⟨n, hn⟩ := exists_nat_gt r
      ⟨n, mem_Iic.mpr (hn.le.trans (by linarith))⟩⟩⟩
private theorem polarCoordsMap_prod_eq :
    (polarRadialMeasure (G := G)).prod (unitSphereMeasure N) =
      Measure.map (polarCoordsMap N) ((haarMeasure G).restrict ({1} : Set G)ᶜ) := by
  have : T2Space G := t2Space G
  let C : Set (Set ℝ) := {s : Set ℝ | ∃ a b : ℝ, a ≤ b ∧ s = Ioc a b}
  have hC_gen : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace ℝ) := by
    refine le_antisymm
      (MeasurableSpace.generateFrom_le fun _ ⟨_, _, _, h⟩ ↦ h ▸ measurableSet_Ioc) ?_
    rw [(BorelSpace.measurable_eq : (inferInstance : MeasurableSpace ℝ) = borel ℝ),
      borel_eq_generateFrom_Ioc]
    exact MeasurableSpace.generateFrom_le fun _ ⟨a, b, hab, h⟩ ↦
      MeasurableSpace.measurableSet_generateFrom ⟨a, b, hab.le, h.symm⟩
  have hC_pi : IsPiSystem C := by
    rintro _ ⟨a₁, b₁, _, rfl⟩ _ ⟨a₂, b₂, _, rfl⟩ _; rw [Ioc_inter_Ioc]
    exact if h : max a₁ a₂ ≤ min b₁ b₂ then ⟨max a₁ a₂, min b₁ b₂, h, rfl⟩
      else ⟨0, 0, le_rfl, by rw [Ioc_eq_empty (by linarith), Ioc_eq_empty (lt_irrefl 0)]⟩
  have hrad_inter (s : Set ℝ) (hs : MeasurableSet s) :
      polarRadialMeasure (G := G) s = polarRadialMeasure (G := G) (s ∩ Ioi 0) := by
    rw [polarRadialMeasure, withDensity_apply _ hs,
      withDensity_apply _ (hs.inter measurableSet_Ioi), Measure.restrict_restrict hs,
      Measure.restrict_restrict (hs.inter measurableSet_Ioi), inter_assoc, inter_self]
  have hC_span : (polarRadialMeasure (G := G)).FiniteSpanningSetsIn C :=
    { set := fun n ↦ Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1)
      set_mem := fun n ↦ ⟨-((n : ℝ) + 1), (n : ℝ) + 1, by linarith, rfl⟩
      finite := fun n ↦ by
        rw [hrad_inter _ measurableSet_Ioc, Ioc_inter_Ioi, max_eq_right (by linarith),
          polarRadialMeasure_Ioc (G := G) le_rfl (by positivity)]
        exact ENNReal.ofReal_lt_top
      spanning := iUnion_eq_univ_iff.mpr fun r ↦ let ⟨n, hn⟩ := exists_nat_gt |r|
        have := abs_lt.mp hn; ⟨n, by linarith, by linarith⟩ }
  refine Measure.prod_eq_generateFrom hC_gen MeasurableSpace.generateFrom_measurableSet hC_pi
    MeasurableSpace.isPiSystem_measurableSet hC_span (unitSphereMeasure N).toFiniteSpanningSetsIn ?_
  rintro _ ⟨a, b, hab, rfl⟩ E hE
  rw [Measure.map_apply (measurable_polarCoordsMap N) (measurableSet_Ioc.prod hE),
    Measure.restrict_apply ((measurable_polarCoordsMap N) (measurableSet_Ioc.prod hE))]
  have h0b : ∀ r : ℝ, 0 < r →
      haarMeasure G ((polarCoordsMap N ⁻¹' (Ioc 0 r ×ˢ E)) ∩ ({1} : Set G)ᶜ) =
        ENNReal.ofReal (r ^ homDim G / homDim G) * unitSphereMeasure N E := fun r hr ↦ by
    let A₁ : Set G := {z : G | 0 < N z ∧ N z ≤ 1 ∧ radialProj N z ∈ E}
    have himg :
        (polarCoordsMap N ⁻¹' (Ioc 0 r ×ˢ E)) ∩ ({1} : Set G)ᶜ = dilation r '' A₁ := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ioc, mem_compl_iff,
        mem_singleton_iff, polarCoordsMap, radialProj_def, mem_image, A₁, mem_ofPred_eq]
      refine ⟨fun ⟨⟨⟨hx0, hxr⟩, hxE⟩, _⟩ ↦ ⟨dilation r⁻¹ x, ⟨?_, ?_, ?_⟩,
          dilation_dilation_inv hr x⟩,
        fun ⟨z, ⟨hz0, _, hzE⟩, hx⟩ ↦ hx ▸ ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
      · rw [hN.norm_dilation (inv_pos.mpr hr)]; positivity
      · rw [hN.norm_dilation (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one]; exact hxr
      · rwa [hN.norm_dilation (inv_pos.mpr hr), mul_inv_rev, inv_inv,
          dilation_dilation (mul_pos (inv_pos.mpr hx0) hr) (inv_pos.mpr hr),
          mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
      · rw [hN.norm_dilation hr]; exact mul_pos hr hz0
      · rw [hN.norm_dilation hr]; nlinarith
      · rwa [hN.norm_dilation hr, mul_inv_rev, dilation_dilation (mul_pos (inv_pos.mpr hz0)
          (inv_pos.mpr hr)) hr, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
      · intro h1; have h0 : N (dilation r z) = 0 := h1 ▸ IsQuasiNorm.norm_one
        rw [hN.norm_dilation hr] at h0; linarith [mul_pos hr hz0]
    rw [himg, haarMeasure_image_dilation hr, unitSphereMeasure_eq_map_radialProj, smul_apply,
      smul_eq_mul, Measure.map_apply (measurable_radialProj N) hE,
      Measure.restrict_apply (measurable_radialProj N hE),
      show (radialProj N ⁻¹' E) ∩ {z : G | 0 < N z ∧ N z ≤ 1} = A₁ from by
        ext z; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, A₁]; tauto, ← mul_assoc,
      ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hr.le _) (homDim_pos (G := G)).le),
      div_mul_cancel₀ _ (homDim_pos (G := G)).ne']
  by_cases hb0 : b ≤ 0
  · have h1 : polarRadialMeasure (G := G) (Ioc a b) = 0 := by
      rw [hrad_inter _ measurableSet_Ioc, (show Ioc a b ∩ Ioi 0 = ∅ from
        eq_empty_iff_forall_notMem.mpr fun r h ↦ by
          simp only [mem_inter_iff, mem_Ioc, mem_Ioi] at h; linarith), measure_empty]
    have h2 : (polarCoordsMap N ⁻¹' (Ioc a b ×ˢ E)) ∩ ({1} : Set G)ᶜ = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x h ↦ by
        simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ioc, polarCoordsMap] at h
        linarith [hN.pos_of_ne_one h.2]
    rw [h1, zero_mul, h2, measure_empty]
  · push Not at hb0
    by_cases ha0 : a ≤ 0
    · rw [hrad_inter _ measurableSet_Ioc, Ioc_inter_Ioi, max_eq_right ha0,
        polarRadialMeasure_Ioc le_rfl hb0.le, Real.zero_rpow (homDim_pos (G := G)).ne', sub_zero,
        show (polarCoordsMap N ⁻¹' (Ioc a b ×ˢ E)) ∩ ({1} : Set G)ᶜ =
          (polarCoordsMap N ⁻¹' (Ioc 0 b ×ˢ E)) ∩ ({1} : Set G)ᶜ from by
          ext x; simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ioc, polarCoordsMap]
          exact ⟨fun h ↦ ⟨⟨⟨hN.pos_of_ne_one h.2, h.1.1.2⟩, h.1.2⟩, h.2⟩,
            fun h ↦ ⟨⟨⟨ha0.trans_lt h.1.1.1, h.1.1.2⟩, h.1.2⟩, h.2⟩⟩, h0b b hb0]
    · push Not at ha0
      have hdiff : Ioc 0 b \ Ioc 0 a = Ioc a b := by
        ext r; simp only [Set.mem_sdiff, mem_Ioc]
        exact ⟨fun h ↦ ⟨lt_of_not_ge fun hle ↦ h.2 ⟨by linarith, hle⟩, h.1.2⟩,
          fun h ↦ ⟨⟨ha0.trans h.1, h.2⟩, fun h' ↦ not_lt.mpr h'.2 h.1⟩⟩
      have hsub : Ioc 0 a ⊆ Ioc 0 b := Ioc_subset_Ioc_right hab
      have hpre_fin : haarMeasure G
          ((polarCoordsMap N ⁻¹' (Ioc 0 a ×ˢ E)) ∩ ({1} : Set G)ᶜ) ≠ ⊤ := by
        rw [h0b a ha0]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ E)
      rw [← hdiff, measure_sdiff hsub measurableSet_Ioc.nullMeasurableSet
          (by rw [polarRadialMeasure_Ioc le_rfl ha0.le]; exact ENNReal.ofReal_ne_top),
        polarRadialMeasure_Ioc le_rfl hb0.le, polarRadialMeasure_Ioc le_rfl ha0.le,
        Real.zero_rpow (homDim_pos (G := G)).ne', sub_zero, sub_zero,
        show (polarCoordsMap N ⁻¹' ((Ioc 0 b \ Ioc 0 a) ×ˢ E)) ∩ ({1} : Set G)ᶜ =
          ((polarCoordsMap N ⁻¹' (Ioc 0 b ×ˢ E)) ∩ ({1} : Set G)ᶜ) \
            ((polarCoordsMap N ⁻¹' (Ioc 0 a ×ˢ E)) ∩ ({1} : Set G)ᶜ) from by
          ext x; simp only [mem_inter_iff, mem_preimage, mem_prod, Set.mem_sdiff,
            polarCoordsMap]; tauto,
        measure_sdiff (inter_subset_inter_left _ (preimage_mono (prod_mono_left hsub)))
          (((measurable_polarCoordsMap N) (measurableSet_Ioc.prod hE)).inter
            (measurableSet_singleton 1).compl).nullMeasurableSet hpre_fin,
        h0b b hb0, h0b a ha0, ← ENNReal.sub_mul (fun _ _ ↦ measure_ne_top _ E),
        ← ENNReal.ofReal_sub _ (div_nonneg (Real.rpow_nonneg ha0.le _) (homDim_pos (G := G)).le)]

/-- **Folland–Stein polar integration** (`ℝ≥0∞`): for Borel `f : G → ℝ≥0∞`,
$\int_G f(x)\,d\mu(x) =
  \int_0^\infty r^{Q-1}\int_{\mathfrak{S}_N} f(\delta_r\omega)\,d\sigma_N(\omega)\,dr$. -/
theorem lintegral_eq_polar {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : G, f x ∂haarMeasure G =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (homDim G - 1)) *
        ∫⁻ ω in unitSphere N, f (dilation r ω) ∂unitSphereMeasure N := by
  have : T2Space G := t2Space G
  let g : ℝ × G → ℝ≥0∞ := fun p ↦ f (dilation p.1 p.2)
  have hg : Measurable g := hf.comp measurable_dilation_prod
  have h1 : ∫⁻ x : G, f x ∂haarMeasure G =
      ∫⁻ x in ({1} : Set G)ᶜ, g (polarCoordsMap N x) ∂haarMeasure G := by
    rw [← lintegral_add_compl f (measurableSet_singleton (1 : G)),
      setLIntegral_measure_zero _ _ (haarMeasure_singleton_one (G := G)), zero_add]
    exact setLIntegral_congr_fun (measurableSet_singleton 1).compl fun x hx ↦ by
      simp [g, polarCoordsMap, dilation_dilation_inv (hN.pos_of_ne_one hx)]
  have _ : SigmaFinite (polarRadialMeasure (G := G)) := sigmaFinite_polarRadialMeasure (G := G)
  have hm : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ (homDim G - 1))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  rw [h1, ← lintegral_map hg (measurable_polarCoordsMap N), ← polarCoordsMap_prod_eq N,
    lintegral_prod g hg.aemeasurable, polarRadialMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hm hg.lintegral_prod_right']
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  dsimp only [g, Pi.mul_apply]; congr 1
  rw [← lintegral_add_compl (fun ω ↦ f (dilation r ω)) (measurableSet_unitSphere N),
    setLIntegral_measure_zero _ _ (unitSphereMeasure_compl_unitSphere N), add_zero]

/-- **Folland–Stein polar integration** (Bochner integral): for every Bochner integrable
`f : G → E` into a Banach space `E`,
$\int_G f(x)\,d\mu(x) =
  \int_0^\infty r^{Q-1}\int_{\mathfrak{S}_N} f(\delta_r\omega)\,d\sigma_N(\omega)\,dr$. -/
theorem integral_eq_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : G → E} (hf : Integrable f (haarMeasure G)) :
    ∫ x : G, f x ∂haarMeasure G = ∫ r in Ioi (0 : ℝ), r ^ (homDim G - 1) •
      ∫ ω in unitSphere N, f (dilation r ω) ∂unitSphereMeasure N := by
  have : T2Space G := t2Space G
  let g : ℝ × G → E := fun p ↦ f (dilation p.1 p.2)
  have hmap_id : Measure.map (fun p : ℝ × G ↦ dilation p.1 p.2)
      (Measure.map (polarCoordsMap N) ((haarMeasure G).restrict ({1} : Set G)ᶜ)) =
      (haarMeasure G).restrict ({1} : Set G)ᶜ := by
    rw [Measure.map_map measurable_dilation_prod (measurable_polarCoordsMap N)]
    exact (Measure.map_congr (ae_restrict_of_forall_mem (measurableSet_singleton 1).compl
      fun x hx ↦ dilation_dilation_inv (hN.pos_of_ne_one hx) x)).trans Measure.map_id
  have hg_meas : AEStronglyMeasurable g
      (Measure.map (polarCoordsMap N) ((haarMeasure G).restrict ({1} : Set G)ᶜ)) :=
    (hmap_id ▸ hf.restrict.aestronglyMeasurable).comp_aemeasurable
      measurable_dilation_prod.aemeasurable
  have hg_int : Integrable g ((polarRadialMeasure (G := G)).prod (unitSphereMeasure N)) := by
    rw [polarCoordsMap_prod_eq N, integrable_map_measure hg_meas
      (measurable_polarCoordsMap N).aemeasurable]
    exact hf.integrableOn.congr_fun (fun x hx ↦ by
      simp [g, polarCoordsMap, dilation_dilation_inv (hN.pos_of_ne_one hx)])
      (measurableSet_singleton 1).compl
  have h1 : ∫ x : G, f x ∂haarMeasure G =
      ∫ x in ({1} : Set G)ᶜ, g (polarCoordsMap N x) ∂haarMeasure G := by
    rw [← integral_add_compl (measurableSet_singleton (1 : G)) hf,
      setIntegral_measure_zero _ (haarMeasure_singleton_one (G := G)), zero_add]
    exact setIntegral_congr_fun (measurableSet_singleton 1).compl fun x hx ↦ by
      simp [g, polarCoordsMap, dilation_dilation_inv (hN.pos_of_ne_one hx)]
  have _ : SigmaFinite (polarRadialMeasure (G := G)) := sigmaFinite_polarRadialMeasure (G := G)
  have hm : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ (homDim G - 1))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  rw [h1, ← integral_map (measurable_polarCoordsMap N).aemeasurable hg_meas,
    ← polarCoordsMap_prod_eq N, integral_prod g hg_int, polarRadialMeasure,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (mem_Ioi.mp hr).le _),
    Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere N)]

/-- Every nontrivial homogeneous group equipped with a homogeneous quasi-norm `N` admits a
metric-measure polar decomposition at every basepoint `a : G`. -/
theorem hasPolarDecompositionAt_of_isQuasiNorm (a : G) :
    HasPolarDecompositionAt (haarMeasure G) (fun x y ↦ N (x⁻¹ * y)) a
      (Measure.comap Subtype.val (unitSphereMeasure N))
      (fun r (ω : unitSphere N) ↦ a * dilation r ω.val) (fun r _ ↦ r ^ (homDim G - 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show ({a} : Set G) = (fun y : G ↦ a⁻¹ * y) ⁻¹' ({1} : Set G) by
      ext y; simp [eq_comm], measure_preimage_mul, haarMeasure_singleton_one]
  · intro r hr ω; dsimp only
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, hN.norm_inv, hN.norm_dilation hr,
      mem_unitSphere_iff.mp ω.property, mul_one]
  · intro ω
    have hcont : Continuous (fun r : ℝ ↦ a * dilation r ω.val) :=
      continuous_const.mul (continuous_dilation_prod.comp (continuous_id.prodMk continuous_const))
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · intro f hf
    have hmap : Measure.map (fun x : G ↦ a * x) (haarMeasure G) = haarMeasure G :=
      Measure.IsMulLeftInvariant.map_mul_left_eq_self a
    have hpol := lintegral_eq_polar N (hf.comp (continuous_const_mul a).measurable)
    rw [← hmap, lintegral_map hf (continuous_const_mul a).measurable]
    refine hpol.trans (setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [lintegral_subtype_comap (measurableSet_unitSphere N)
        (f := fun x : G ↦ f (a * dilation r x) * ENNReal.ofReal (r ^ (homDim G - 1))),
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]

/-! ### Comap Polar Integration and $L^1$ Criterion -/

omit [Nontrivial G] in
theorem measurable_lintegral_dilation_comap {f : G → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun r : ℝ ↦ ∫⁻ y : unitSphere N, f (dilation r y.val)
      ∂Measure.comap Subtype.val (unitSphereMeasure N)) :=
  (hf.comp (measurable_dilation_prod.comp
    (measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd)))).lintegral_prod_right'

theorem lintegral_eq_polar_comap {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : G, f x ∂haarMeasure G = ∫⁻ r in Ioi (0 : ℝ),
      (∫⁻ y : unitSphere N, f (dilation r y.val)
          ∂Measure.comap Subtype.val (unitSphereMeasure N)) *
        ENNReal.ofReal (r ^ (homDim G - 1)) := by
  rw [lintegral_eq_polar N hf]; refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [mul_comm, lintegral_subtype_comap (measurableSet_unitSphere N)
    (f := fun y : G ↦ f (dilation r y))]
theorem lintegral_eq_polar_comap' {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : G, f x ∂haarMeasure G = ∫⁻ r in Ioi (0 : ℝ),
      ∫⁻ y : unitSphere N, f (dilation r y.val) * ENNReal.ofReal (r ^ (homDim G - 1))
        ∂Measure.comap Subtype.val (unitSphereMeasure N) := by
  rw [lintegral_eq_polar_comap N hf]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ (lintegral_mul_const _
    (hf.comp ((continuous_dilation r).comp continuous_subtypeVal).measurable)).symm
theorem aemeasurable_lintegral_dilation_comap {f : G → ℝ≥0∞}
    (hf : AEMeasurable f (haarMeasure G)) :
    AEMeasurable (fun r : ℝ ↦ ∫⁻ y : unitSphere N, f (dilation r y.val)
        ∂Measure.comap Subtype.val (unitSphereMeasure N)) (volume.restrict (Ioi (0 : ℝ))) := by
  obtain ⟨B, hSB, hBm, hB0⟩ := exists_measurable_superset_of_null (ae_iff.mp hf.ae_eq_mk)
  have hzero : ∫⁻ r in Ioi (0 : ℝ), (∫⁻ y : unitSphere N, B.indicator 1 (dilation r y.val)
        ∂Measure.comap Subtype.val (unitSphereMeasure N)) *
      ENNReal.ofReal (r ^ (homDim G - 1)) = 0 := by
    rw [← lintegral_eq_polar_comap N (measurable_one.indicator hBm),
      lintegral_indicator_one hBm, hB0]
  have hprod_ae := (lintegral_eq_zero_iff
    ((measurable_lintegral_dilation_comap N (measurable_one.indicator hBm)).mul
      ((measurable_id.pow_const _).ennreal_ofReal))).mp hzero
  refine (measurable_lintegral_dilation_comap N hf.measurable_mk).aemeasurable.congr ?_
  filter_upwards [hprod_ae, ae_restrict_mem measurableSet_Ioi] with r hr hr0
  rcases mul_eq_zero.mp hr with hsph | hpow
  · have hy_zero := (lintegral_eq_zero_iff ((measurable_one.indicator hBm).comp
        ((continuous_dilation r).comp continuous_subtypeVal).measurable)).mp hsph
    refine lintegral_congr_ae <| hy_zero.mono fun y hy ↦ ?_
    by_contra hne
    have hB : dilation r y.val ∈ B := hSB (Ne.symm hne)
    change B.indicator (1 : G → ℝ≥0∞) (dilation r y.val) = 0 at hy; simp [hB] at hy
  · exact False.elim ((ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr0 _)).ne' hpow)
private theorem restrict_compl_one_haarMeasure :
    (haarMeasure G).restrict ({(1 : G)}ᶜ) = haarMeasure G := by
  have : T2Space G := t2Space G
  exact Measure.restrict_eq_self_of_ae_mem
    (compl_mem_ae_iff.mpr (haarMeasure_singleton_one (G := G)))
omit [Nontrivial G] in
private theorem comap_polarRadialMeasure :
    (polarRadialMeasure (G := G)).comap Subtype.val =
      (volume.comap Subtype.val : Measure (Ioi (0 : ℝ))).withDensity
        (fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.val ^ (homDim G - 1))) := by
  ext s hs
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ ht ↦ measurableSet_Ioi.subtype_image ht) _ hs,
    polarRadialMeasure, withDensity_apply _ (measurableSet_Ioi.subtype_image hs),
    withDensity_apply _ hs, Measure.restrict_restrict (measurableSet_Ioi.subtype_image hs),
    inter_eq_left.mpr (Subtype.coe_image_subset (Ioi (0 : ℝ)) s),
    (setLIntegral_subtype measurableSet_Ioi
      (f := fun r : ℝ ↦ ENNReal.ofReal (r ^ (homDim G - 1))) s).symm]
private theorem measurePreserving_polarHomeomorph :
    have _ : SigmaFinite (polarRadialMeasure (G := G)) := sigmaFinite_polarRadialMeasure (G := G)
    MeasurePreserving (IsQuasiNorm.polarHomeomorph N)
      (((polarRadialMeasure (G := G)).comap Subtype.val).prod
        (Measure.comap Subtype.val (unitSphereMeasure N)))
      ((haarMeasure G).comap Subtype.val) := by
  have : T2Space G := t2Space G
  have _ : SigmaFinite (polarRadialMeasure (G := G)) := sigmaFinite_polarRadialMeasure (G := G)
  have _ : SigmaFinite ((polarRadialMeasure (G := G)).comap Subtype.val) :=
    ⟨⟨{ set := fun n ↦ Subtype.val ⁻¹' Iic ((n : ℝ) + 1)
        set_mem := fun _ ↦ mem_univ _
        finite := fun n ↦ by
          rw [Measure.comap_apply Subtype.val Subtype.val_injective
              (fun _ hs ↦ measurableSet_Ioi.subtype_image hs) _
              (measurableSet_Iic.preimage measurable_subtypeVal),
            Subtype.image_preimage_coe (Ioi (0 : ℝ)) (Iic ((n : ℝ) + 1)), inter_comm,
            Iic_inter_Ioi, polarRadialMeasure_Ioc (G := G) le_rfl (by positivity)]
          exact ENNReal.ofReal_lt_top
        spanning := iUnion_eq_univ_iff.mpr fun (r : Ioi (0 : ℝ)) ↦
          let ⟨n, hn⟩ := exists_nat_gt (r.val : ℝ)
          ⟨n, mem_Iic.mpr (hn.le.trans (by linarith))⟩ }⟩⟩
  let emb₁ := MeasurableEmbedding.subtypeVal (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
  let emb₂ := MeasurableEmbedding.subtypeVal (measurableSet_unitSphere N)
  let ψ : ({(1 : G)}ᶜ : Set G) → ℝ × G := polarCoordsMap N ∘ Subtype.val
  have emb_ψ : MeasurableEmbedding ψ :=
    (emb₁.prodMap emb₂).comp (IsQuasiNorm.polarHomeomorph N).symm.measurableEmbedding
  have hmap_lhs : Measure.map ψ (Measure.map (IsQuasiNorm.polarHomeomorph N)
      (((polarRadialMeasure (G := G)).comap Subtype.val).prod
        (Measure.comap Subtype.val (unitSphereMeasure N)))) =
      (polarRadialMeasure (G := G)).prod (unitSphereMeasure N) := by
    have hcomp : ψ ∘ IsQuasiNorm.polarHomeomorph N = Prod.map Subtype.val Subtype.val := by
      funext ⟨⟨r, hr⟩, ⟨y, hy⟩⟩
      simp [ψ, polarCoordsMap, hN.norm_dilation hr, mem_unitSphere_iff.mp hy,
        dilation_inv_dilation hr]
    rw [Measure.map_map emb_ψ.measurable (IsQuasiNorm.polarHomeomorph N).continuous.measurable,
      hcomp, ← Measure.map_prod_map _ _ measurable_subtypeVal measurable_subtypeVal,
      emb₁.map_comap, emb₂.map_comap, Subtype.range_coe_subtype, Subtype.range_coe_subtype,
      ofPred_mem_eq, ofPred_mem_eq]
    have hrad : (polarRadialMeasure (G := G)).restrict (Ioi 0) = polarRadialMeasure (G := G) :=
      Measure.restrict_eq_self_of_ae_mem <| by
        rw [ae_iff]; change (polarRadialMeasure (G := G)) (Ioi 0)ᶜ = 0
        rw [polarRadialMeasure, withDensity_apply _ measurableSet_Ioi.compl,
          Measure.restrict_restrict measurableSet_Ioi.compl, compl_inter_self,
          setLIntegral_measure_zero _ _ (by simp)]
    rw [hrad, Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere N)]
  have hmap_rhs : Measure.map ψ ((haarMeasure G).comap Subtype.val) =
      (polarRadialMeasure (G := G)).prod (unitSphereMeasure N) := by
    rw [show ψ = polarCoordsMap N ∘ Subtype.val from rfl,
      ← Measure.map_map (measurable_polarCoordsMap N) measurable_subtypeVal,
      (MeasurableEmbedding.subtypeVal (measurableSet_singleton (1 : G)).compl).map_comap,
      Subtype.range_coe_subtype, ofPred_mem_eq, polarCoordsMap_prod_eq N]
  refine ⟨(IsQuasiNorm.polarHomeomorph N).continuous.measurable, ?_⟩
  ext s hs
  have hpre : Measure.map ψ (Measure.map (IsQuasiNorm.polarHomeomorph N)
      (((polarRadialMeasure (G := G)).comap Subtype.val).prod
        (Measure.comap Subtype.val (unitSphereMeasure N)))) (ψ '' s) =
      Measure.map ψ ((haarMeasure G).comap Subtype.val) (ψ '' s) := by rw [hmap_lhs, hmap_rhs]
  simpa only [Measure.map_apply emb_ψ.measurable (emb_ψ.measurableSet_image.mpr hs),
    emb_ψ.injective.preimage_image] using hpre

theorem integrable_iff_polar_comap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : G → F} :
    Integrable f (haarMeasure G) ↔
      Integrable (fun p : Ioi (0 : ℝ) × unitSphere N ↦
          p.1.val ^ (homDim G - 1) • f (dilation p.1.val p.2.val))
        ((volume.comap Subtype.val).prod (Measure.comap Subtype.val (unitSphereMeasure N))) := by
  have : T2Space G := t2Space G
  have _ : SigmaFinite (polarRadialMeasure (G := G)) := sigmaFinite_polarRadialMeasure (G := G)
  have h1 : Integrable f (haarMeasure G) ↔
      Integrable (f ∘ Subtype.val) ((haarMeasure G).comap Subtype.val) :=
    (by rw [IntegrableOn, restrict_compl_one_haarMeasure] :
        Integrable f (haarMeasure G) ↔ IntegrableOn f ({(1 : G)}ᶜ) (haarMeasure G)).trans
      (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (1 : G)).compl)
  have hw : Measurable (fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.val ^ (homDim G - 1))) :=
    (measurable_subtypeVal.pow_const _).ennreal_ofReal
  rw [h1, ← (measurePreserving_polarHomeomorph N).integrable_comp_emb
      (IsQuasiNorm.polarHomeomorph N).measurableEmbedding,
    comap_polarRadialMeasure (G := G), prod_withDensity_left hw,
    show (fun z : Ioi (0 : ℝ) × unitSphere N ↦ ENNReal.ofReal (z.1.val ^ (homDim G - 1))) =
      (fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.val ^ (homDim G - 1))) ∘ Prod.fst from rfl,
    integrable_withDensity_iff_integrable_smul' (hw.comp measurable_fst)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun p ↦ ?_)
  dsimp only [Function.comp_apply, IsQuasiNorm.polarHomeomorph_apply]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg p.1.property.le _)]

theorem integral_eq_polar_comap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : G → F}
    (hf : Integrable f (haarMeasure G)) :
    ∫ x, f x ∂haarMeasure G = ∫ r in Ioi (0 : ℝ), r ^ (homDim G - 1) •
      ∫ y : unitSphere N, f (dilation r y.val)
        ∂Measure.comap Subtype.val (unitSphereMeasure N) := by
  rw [integral_eq_polar N hf]; refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [(integral_subtype_comap (measurableSet_unitSphere N) (fun y : G ↦ f (dilation r y))).symm]

theorem integrableOn_integral_dilation_comap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : G → F} (hf : Integrable f (haarMeasure G)) :
    IntegrableOn (fun r : ℝ ↦ r ^ (homDim G - 1) •
        ∫ y : unitSphere N, f (dilation r y.val) ∂Measure.comap Subtype.val (unitSphereMeasure N))
      (Ioi (0 : ℝ)) :=
  (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr <|
    ((integrable_iff_polar_comap N).mp hf).integral_prod_left.congr (Eventually.of_forall fun r ↦ by
      dsimp only [Function.comp_apply]; exact MeasureTheory.integral_smul _ _)

/-! ### Uniqueness of the Folland–Stein Surface Measure -/

omit [Nontrivial G] in
private lemma measurableSet_sector {E : Set G} (hE : MeasurableSet E) :
    MeasurableSet {x : G | 0 < N x ∧ N x < 1 ∧ radialProj N x ∈ E} :=
  (isOpen_lt continuous_const hN.continuous_norm).measurableSet.inter
    ((isOpen_lt hN.continuous_norm continuous_const).measurableSet.inter
      (hE.preimage (measurable_radialProj N)))

omit [Nontrivial G] in
private lemma dilation_mem_sector_iff {r : ℝ} (hr : 0 < r) {E : Set G} {y : G}
    (hy : y ∈ unitSphere N) :
    dilation r y ∈ {x : G | 0 < N x ∧ N x < 1 ∧ radialProj N x ∈ E} ↔
      r < 1 ∧ y ∈ E := by
  have hNry : N (dilation r y) = r := by rw [hN.norm_dilation hr, mem_unitSphere_iff.mp hy, mul_one]
  have hd : radialProj N (dilation r y) = y := by
    rw [radialProj_def, hNry, dilation_inv_dilation hr]
  simp only [mem_ofPred_eq, hNry, hd, hr, true_and]

private lemma bochner_sector_eval (σ : Measure G) (hσ_compl : σ (unitSphere N)ᶜ = 0)
    (hσ_pol : ∀ ⦃f : G → ℝ⦄, Measurable f → Integrable f (haarMeasure G) →
      ∫ x : G, f x ∂haarMeasure G =
        ∫ r in Ioi (0 : ℝ), ∫ y : G, f (dilation r y) * r ^ (homDim G - 1) ∂σ)
    {E : Set G} (hE : MeasurableSet E) :
    (haarMeasure G {x : G | 0 < N x ∧ N x < 1 ∧ radialProj N x ∈ E}).toReal =
      (σ E).toReal * (1 / homDim G) := by
  let W : Set G := {x : G | 0 < N x ∧ N x < 1 ∧ radialProj N x ∈ E}
  have hW_meas : MeasurableSet W := measurableSet_sector N hE
  have hW_lt : haarMeasure G W < ⊤ := (measure_mono fun _ (hx : _ ∈ W) ↦
    And.intro hx.1 hx.2.1).trans_lt (haarMeasure_puncturedUnitBall_lt_top N)
  rw [← Measure.real_def, ← (integral_indicator_one hW_meas :
      ∫ x, W.indicator (1 : G → ℝ) x ∂haarMeasure G = _),
    hσ_pol (measurable_one.indicator hW_meas)
      ((integrableOn_const hW_lt.ne).integrable_indicator hW_meas)]
  have hae : ∀ᵐ y ∂σ, y ∈ unitSphere N := mem_ae_iff.mpr hσ_compl
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      (∫ y : G, W.indicator (1 : G → ℝ) (dilation r y) * r ^ (homDim G - 1) ∂σ) =
        (Ioo (0 : ℝ) 1).indicator (fun r ↦ (σ E).toReal * r ^ (homDim G - 1)) r := by
    intro r (hr : 0 < r); rw [MeasureTheory.integral_mul_const]
    by_cases hr1 : r < 1
    · rw [indicator_of_mem (⟨hr, hr1⟩ : r ∈ Ioo 0 1)]; congr 1
      rw [← Measure.real_def, ← integral_indicator_one hE]
      refine MeasureTheory.integral_congr_ae <| hae.mono fun y hy ↦ ?_
      dsimp only; by_cases hyE : y ∈ E
      · rw [indicator_of_mem hyE, indicator_of_mem
          ((dilation_mem_sector_iff N hr hy).mpr ⟨hr1, hyE⟩ : dilation r y ∈ W)]; rfl
      · rw [indicator_of_notMem hyE, indicator_of_notMem fun h : dilation r y ∈ W ↦
          hyE ((dilation_mem_sector_iff N hr hy).mp h).2]
    · rw [indicator_of_notMem fun h : r ∈ Ioo (0 : ℝ) 1 ↦ hr1 h.2]
      have hae0 : ∀ᵐ y ∂σ, W.indicator (1 : G → ℝ) (dilation r y) = 0 :=
        hae.mono fun y hy ↦ indicator_of_notMem
          (fun h : dilation r y ∈ W ↦ hr1 ((dilation_mem_sector_iff N hr hy).mp h).1) _
      rw [MeasureTheory.integral_congr_ae hae0, MeasureTheory.integral_zero, zero_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right Ioo_subset_Ioi_self, MeasureTheory.integral_const_mul]
  congr 1; have hQ : 0 < homDim G := homDim_pos (G := G)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith)), show homDim G - 1 + 1 = homDim G by ring,
    Real.one_rpow, Real.zero_rpow hQ.ne', sub_zero]

private lemma eq_unitSphereMeasure_of_bochner_polar (σ : Measure G) [IsFiniteMeasure σ]
    (hσ_compl : σ (unitSphere N)ᶜ = 0)
    (hσ_pol : ∀ ⦃f : G → ℝ⦄, Measurable f → Integrable f (haarMeasure G) →
      ∫ x : G, f x ∂haarMeasure G =
        ∫ r in Ioi (0 : ℝ), ∫ y : G, f (dilation r y) * r ^ (homDim G - 1) ∂σ) :
    σ = unitSphereMeasure N := by
  have hpol : ∀ ⦃f : G → ℝ⦄, Measurable f → Integrable f (haarMeasure G) →
      ∫ x : G, f x ∂haarMeasure G = ∫ r in Ioi (0 : ℝ),
        ∫ y : G, f (dilation r y) * r ^ (homDim G - 1) ∂unitSphereMeasure N := fun _ _ hf ↦ by
    rw [integral_eq_polar N hf]; refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [smul_eq_mul, MeasureTheory.integral_mul_const, mul_comm,
      Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere N)]
  ext E hE
  have heq : (σ E).toReal * (1 / homDim G) = (unitSphereMeasure N E).toReal * (1 / homDim G) := by
    rw [← bochner_sector_eval N σ hσ_compl hσ_pol hE,
      ← bochner_sector_eval N (unitSphereMeasure N) (unitSphereMeasure_compl_unitSphere N) hpol hE]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top σ E)
    (measure_ne_top (unitSphereMeasure N) E)).mp
    (mul_right_cancel₀ (one_div_ne_zero (homDim_pos (G := G)).ne') heq)

/-- **Existence and Uniqueness of the Radon Polar Surface Measure**: on any nontrivial
homogeneous group $G$ with quasi-norm $N$, there exists a unique Radon (`Measure.Regular`) Borel
measure $\sigma$ supported on `unitSphere N` satisfying the $L^1(G)$ polar decomposition formula. -/
theorem existsUnique_radon_polar :
    ∃! σ : Measure G, σ (unitSphere N)ᶜ = 0 ∧ σ.Regular ∧
      ∀ ⦃f : G → ℝ⦄, Integrable f (haarMeasure G) →
        ∫ x : G, f x ∂haarMeasure G =
          ∫ r in Ioi (0 : ℝ), ∫ y : G, f (dilation r y) * r ^ (homDim G - 1) ∂σ := by
  have hpol : ∀ ⦃f : G → ℝ⦄, Integrable f (haarMeasure G) →
      ∫ x : G, f x ∂haarMeasure G = ∫ r in Ioi (0 : ℝ),
        ∫ y : G, f (dilation r y) * r ^ (homDim G - 1) ∂unitSphereMeasure N := fun _ hf ↦ by
    rw [integral_eq_polar N hf]; refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [smul_eq_mul, MeasureTheory.integral_mul_const, mul_comm,
      Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere N)]
  refine ⟨unitSphereMeasure N,
    ⟨unitSphereMeasure_compl_unitSphere N, regular_unitSphereMeasure N, hpol⟩, ?_⟩
  rintro σ ⟨hσ_compl, hσ_reg, hσ_pol⟩
  have _ : IsFiniteMeasure σ := ⟨by
    rw [← measure_add_measure_compl (measurableSet_unitSphere N), hσ_compl, add_zero]
    exact (isCompact_unitSphere N).measure_lt_top⟩
  exact eq_unitSphereMeasure_of_bochner_polar N σ hσ_compl fun _ _ hf ↦ hσ_pol hf

private lemma sector_eval_lintegral_indicator (μ σ : Measure G)
    (hσ_compl : σ (unitSphere N)ᶜ = 0) {E : Set G} (hE : MeasurableSet E)
    (hpolW : μ {x : G | 0 < N x ∧ N x < 1 ∧ radialProj N x ∈ E} =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (homDim G - 1)) * ∫⁻ y : G,
        ({x : G | 0 < N x ∧ N x < 1 ∧ radialProj N x ∈ E}).indicator 1 (dilation r y) ∂σ) :
    μ {x : G | 0 < N x ∧ N x < 1 ∧ radialProj N x ∈ E} =
      ENNReal.ofReal (1 / homDim G) * σ E := by
  have hQ : 0 < homDim G := homDim_pos (G := G)
  have hrad : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (homDim G - 1)) =
      ENNReal.ofReal (1 / homDim G) := by
    rw [setLIntegral_Ioo_rpow_of_gt (by linarith) zero_lt_one, Real.one_rpow,
      show homDim G - 1 + 1 = homDim G by ring, one_div]
  let W : Set G := {x : G | 0 < N x ∧ N x < 1 ∧ radialProj N x ∈ E}
  rw [hpolW]
  have hae_sphere : ∀ᵐ y ∂σ, y ∈ unitSphere N := mem_ae_iff.mpr hσ_compl
  have hinner : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal (r ^ (homDim G - 1)) *
      ∫⁻ y, W.indicator (1 : G → ENNReal) (dilation r y) ∂σ =
      (Ioo (0 : ℝ) 1).indicator (fun r ↦ ENNReal.ofReal (r ^ (homDim G - 1)) * σ E) r := by
    intro r (hr : 0 < r)
    by_cases hr1 : r < 1
    · rw [indicator_of_mem (⟨hr, hr1⟩ : r ∈ Ioo 0 1)]; congr 1
      rw [← lintegral_indicator_one hE]
      refine lintegral_congr_ae <| hae_sphere.mono fun y hy ↦ ?_
      dsimp only; by_cases hyE : y ∈ E
      · rw [indicator_of_mem hyE, indicator_of_mem
          ((dilation_mem_sector_iff N hr hy).mpr ⟨hr1, hyE⟩ : dilation r y ∈ W)]; rfl
      · rw [indicator_of_notMem hyE, indicator_of_notMem fun h : dilation r y ∈ W ↦
          hyE ((dilation_mem_sector_iff N hr hy).mp h).2]
    · rw [indicator_of_notMem (fun h : r ∈ Ioo (0 : ℝ) 1 ↦ hr1 h.2)]
      have hae0 : ∀ᵐ y ∂σ, W.indicator (1 : G → ENNReal) (dilation r y) = 0 :=
        hae_sphere.mono fun y hy ↦ indicator_of_notMem
          (fun h : dilation r y ∈ W ↦ hr1 ((dilation_mem_sector_iff N hr hy).mp h).1) _
      rw [lintegral_congr_ae hae0, lintegral_zero, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioi_self : Ioo (0 : ℝ) 1 ⊆ Ioi 0),
    lintegral_mul_const _ (by fun_prop), hrad]

/-- **Global uniqueness of polar surface measures** (`lintegral` form): relative to any Borel
measure $\mu$ on $G$, at most one measure $\sigma$ supported on `unitSphere N` satisfies the
lower Lebesgue polar decomposition formula. -/
theorem unitSphereMeasure_unique_of_lintegral_eq_polar (μ σ₁ σ₂ : Measure G)
    (hσ₁_compl : σ₁ (unitSphere N)ᶜ = 0) (hσ₂_compl : σ₂ (unitSphere N)ᶜ = 0)
    (hpol₁ : ∀ ⦃f : G → ENNReal⦄, Measurable f → ∫⁻ x : G, f x ∂μ =
      ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (homDim G - 1)) * ∫⁻ y : G, f (dilation r y) ∂σ₁)
    (hpol₂ : ∀ ⦃f : G → ENNReal⦄, Measurable f → ∫⁻ x : G, f x ∂μ =
      ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (homDim G - 1)) * ∫⁻ y : G, f (dilation r y) ∂σ₂) :
    σ₁ = σ₂ := by
  ext E hE
  have hW := measurableSet_sector N hE
  have h1 := sector_eval_lintegral_indicator N μ σ₁ hσ₁_compl hE <| by
    rw [← lintegral_indicator_one hW]; exact hpol₁ (measurable_one.indicator hW)
  have h2 := sector_eval_lintegral_indicator N μ σ₂ hσ₂_compl hE <| by
    rw [← lintegral_indicator_one hW]; exact hpol₂ (measurable_one.indicator hW)
  exact (ENNReal.mul_right_inj
    (ENNReal.ofReal_pos.mpr (one_div_pos.mpr (homDim_pos (G := G)))).ne'
    ENNReal.ofReal_ne_top).mp (by rw [← h1, ← h2])

theorem eq_unitSphereMeasure_comap_of_lintegral_indicator {ν : Measure (unitSphere N)}
    (hν : ∀ A : Set G, MeasurableSet A → haarMeasure G A < ⊤ →
      ∫⁻ x, A.indicator 1 x ∂haarMeasure G =
        ∫⁻ r in Ioi (0 : ℝ),
          (∫⁻ y : unitSphere N, A.indicator 1 (dilation r y.val) ∂ν) *
            ENNReal.ofReal (r ^ (homDim G - 1))) :
    ν = Measure.comap Subtype.val (unitSphereMeasure N) := by
  let ν' : Measure G := Measure.map Subtype.val ν
  have hν'_compl : ν' (unitSphere N)ᶜ = 0 := by
    rw [Measure.map_apply continuous_subtypeVal.measurable (measurableSet_unitSphere N).compl]
    simp
  ext E hE
  have himg : MeasurableSet (Subtype.val '' E) := (measurableSet_unitSphere N).subtype_image hE
  let W : Set G := {x : G | 0 < N x ∧ N x < 1 ∧ radialProj N x ∈ (Subtype.val '' E)}
  have hW_meas : MeasurableSet W := measurableSet_sector N himg
  have hW_lt : haarMeasure G W < ⊤ := (measure_mono fun _ (hx : _ ∈ W) ↦
    And.intro hx.1 hx.2.1).trans_lt (haarMeasure_puncturedUnitBall_lt_top N)
  have h1 := sector_eval_lintegral_indicator N (haarMeasure G) ν' hν'_compl himg <| by
    rw [← lintegral_indicator_one hW_meas, hν W hW_meas hW_lt]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [mul_comm]; congr 1
    exact (lintegral_map ((measurable_one.indicator hW_meas).comp
      (continuous_dilation r).measurable) continuous_subtypeVal.measurable).symm
  have h2 := sector_eval_lintegral_indicator N (haarMeasure G) (unitSphereMeasure N)
    (unitSphereMeasure_compl_unitSphere N) himg <| by
    rw [← lintegral_indicator_one hW_meas,
      lintegral_eq_polar N (measurable_one.indicator hW_meas)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere N)]
  have heq' : ν' (Subtype.val '' E) = unitSphereMeasure N (Subtype.val '' E) :=
    (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (one_div_pos.mpr (homDim_pos (G := G)))).ne'
      ENNReal.ofReal_ne_top).mp (by rw [← h1, ← h2])
  rw [← (by rw [Measure.map_apply continuous_subtypeVal.measurable himg,
    Subtype.val_injective.preimage_image] : ν' (Subtype.val '' E) = ν E),
    ← (Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ (measurableSet_unitSphere N).subtype_image hs) _ hE).symm, heq']

theorem eq_unitSphereMeasure_comap_of_integral_polar {ν : Measure (unitSphere N)}
    [IsFiniteMeasure ν]
    (hν : ∀ f : G → ℝ, Integrable f (haarMeasure G) → ∫ x, f x ∂haarMeasure G =
      ∫ r in Ioi (0 : ℝ), r ^ (homDim G - 1) * ∫ y : unitSphere N, f (dilation r y.val) ∂ν) :
    ν = Measure.comap Subtype.val (unitSphereMeasure N) := by
  let ν' : Measure G := Measure.map Subtype.val ν
  have hν'_compl : ν' (unitSphere N)ᶜ = 0 := by
    rw [Measure.map_apply continuous_subtypeVal.measurable (measurableSet_unitSphere N).compl]; simp
  have huniq : ν' = unitSphereMeasure N :=
    eq_unitSphereMeasure_of_bochner_polar N ν' hν'_compl fun f hfm hf ↦ by
      rw [hν f hf]; refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      rw [MeasureTheory.integral_mul_const, mul_comm]; congr 1
      exact (integral_map (μ := ν) continuous_subtypeVal.measurable.aemeasurable
        (hfm.stronglyMeasurable.comp_measurable
          (continuous_dilation r).measurable).aestronglyMeasurable).symm
  ext E hE
  have himg : MeasurableSet (Subtype.val '' E) := (measurableSet_unitSphere N).subtype_image hE
  rw [← (by rw [Measure.map_apply continuous_subtypeVal.measurable himg,
    Subtype.val_injective.preimage_image] : ν' (Subtype.val '' E) = ν E), huniq,
    ← (Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ (measurableSet_unitSphere N).subtype_image hs) _ hE).symm]

/-! ### Radial Reduction and Power-Weight Ball and Exterior Integrals -/

omit [Nontrivial G] in
private lemma lintegral_radial_sphere {r : ℝ} (hr : 0 < r) (g : ℝ → ENNReal) :
    ∫⁻ y : G, g (N (dilation r y)) ∂unitSphereMeasure N =
      ENNReal.ofReal (sphereArea N) * g r := by
  calc ∫⁻ y : G, g (N (dilation r y)) ∂unitSphereMeasure N
    _ = ∫⁻ _ : G, g r ∂unitSphereMeasure N :=
        lintegral_congr_ae <| by filter_upwards [ae_apply_dilation_eq N hr.le] with y hy; rw [hy]
    _ = g r * unitSphereMeasure N Set.univ := lintegral_const (g r)
    _ = ENNReal.ofReal (sphereArea N) * g r := by rw [← ofReal_sphereArea N, mul_comm]
private lemma setLIntegral_preimage_N_eq_polar {s : Set ℝ} (hs : MeasurableSet s)
    {f : G → ENNReal} (hf : Measurable f) :
    ∫⁻ x in N ⁻¹' s, f x ∂haarMeasure G =
      ∫⁻ r in s ∩ Ioi (0 : ℝ), ENNReal.ofReal (r ^ (homDim G - 1)) *
        ∫⁻ y in unitSphere N, f (dilation r y) ∂unitSphereMeasure N := by
  have hpre : MeasurableSet (N ⁻¹' s) := hs.preimage hN.measurable
  rw [← lintegral_indicator hpre, lintegral_eq_polar N (hf.indicator hpre),
    ← Measure.restrict_restrict hs, ← lintegral_indicator hs]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere N)]
  by_cases hrs : r ∈ s
  · rw [indicator_of_mem hrs]; congr 1
    exact lintegral_congr_ae <| (ae_apply_dilation_eq N hr.le).mono fun y hy ↦
      indicator_of_mem (by rwa [mem_preimage, hy]) f
  · rw [indicator_of_notMem hrs]
    have h0 : ∫⁻ y : G, (N ⁻¹' s).indicator f (dilation r y) ∂unitSphereMeasure N = 0 := by
      rw [← lintegral_zero (μ := unitSphereMeasure N)]
      exact lintegral_congr_ae <| (ae_apply_dilation_eq N hr.le).mono fun y hy ↦
        indicator_of_notMem (by rwa [mem_preimage, hy]) f
    rw [h0, mul_zero]
private lemma setLIntegral_preimage_N_radial {s : Set ℝ} (hs : MeasurableSet s)
    {g : ℝ → ENNReal} (hg : Measurable g) :
    ∫⁻ x in N ⁻¹' s, g (N x) ∂haarMeasure G =
      ENNReal.ofReal (sphereArea N) *
        ∫⁻ r in s ∩ Ioi (0 : ℝ), ENNReal.ofReal (r ^ (homDim G - 1)) * g r := by
  have hm : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ (homDim G - 1)) * g r) :=
    ((measurable_id.pow_const _).ennreal_ofReal).mul hg
  change ∫⁻ x in N ⁻¹' s, (g ∘ N) x ∂haarMeasure G = _
  rw [setLIntegral_preimage_N_eq_polar N hs (hg.comp hN.measurable), ← lintegral_const_mul _ hm]
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun r hr ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere N),
    lintegral_radial_sphere N hr.2 g]; ring
theorem lintegral_radial {g : ℝ → ENNReal} (hg : Measurable g) :
    ∫⁻ x : G, g (N x) ∂haarMeasure G = ENNReal.ofReal (sphereArea N) *
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (homDim G - 1)) * g r := by
  simpa using setLIntegral_preimage_N_radial N MeasurableSet.univ hg
theorem integral_radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : Integrable (fun x : G ↦ g (N x)) (haarMeasure G)) :
    ∫ x : G, g (N x) ∂haarMeasure G =
      sphereArea N • ∫ r in Ioi (0 : ℝ), r ^ (homDim G - 1) • g r := by
  by_cases hE : CompleteSpace E
  · rw [integral_eq_polar N hg, ← MeasureTheory.integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere N)]
    have h_in : ∫ y : G, g (N (dilation r y)) ∂unitSphereMeasure N = sphereArea N • g r := by
      rw [MeasureTheory.integral_congr_ae <| by
          filter_upwards [ae_apply_dilation_eq N hr.le] with y hy; rw [hy],
        MeasureTheory.integral_const, Measure.real_def, ← sphereArea_def N]
    rw [h_in, smul_comm]
  · simp [MeasureTheory.integral_of_not_completeSpace hE]
theorem setLIntegral_quasiBall_one_eq_polar (R : ℝ) {f : G → ENNReal} (hf : Measurable f) :
    ∫⁻ x in quasiBall N 1 R, f x ∂haarMeasure G =
      ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r ^ (homDim G - 1)) *
        ∫⁻ y in unitSphere N, f (dilation r y) ∂unitSphereMeasure N := by
  rw [show quasiBall N 1 R = N ⁻¹' Iio R from by ext x; simp,
    setLIntegral_preimage_N_eq_polar N measurableSet_Iio hf, inter_comm]; rfl
theorem setLIntegral_compl_quasiBall_one_eq_polar {R : ℝ} (hR : 0 ≤ R)
    {f : G → ENNReal} (hf : Measurable f) :
    ∫⁻ x in (quasiBall N 1 R)ᶜ, f x ∂haarMeasure G =
      ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ (homDim G - 1)) *
        ∫⁻ y in unitSphere N, f (dilation r y) ∂unitSphereMeasure N := by
  rw [show (quasiBall N 1 R)ᶜ = N ⁻¹' Ici R from by ext x; simp,
    setLIntegral_preimage_N_eq_polar N measurableSet_Ici hf]
  rcases hR.eq_or_lt with rfl | hRpos
  · rw [inter_eq_right.mpr Ioi_subset_Ici_self]
  · rw [inter_eq_left.mpr fun _ hr ↦ hRpos.trans_le hr,
      Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
lemma setLIntegral_radial_quasiBall_one (R : ℝ) {g : ℝ → ENNReal} (hg : Measurable g) :
    ∫⁻ x in quasiBall N 1 R, g (N x) ∂haarMeasure G = ENNReal.ofReal (sphereArea N) *
      ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r ^ (homDim G - 1)) * g r := by
  rw [show quasiBall N 1 R = N ⁻¹' Iio R from by ext x; simp,
    setLIntegral_preimage_N_radial N measurableSet_Iio hg, inter_comm]; rfl
lemma setLIntegral_radial_compl_quasiBall_one {R : ℝ} (hR : 0 ≤ R)
    {g : ℝ → ENNReal} (hg : Measurable g) :
    ∫⁻ x in (quasiBall N 1 R)ᶜ, g (N x) ∂haarMeasure G = ENNReal.ofReal (sphereArea N) *
      ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ (homDim G - 1)) * g r := by
  rw [show (quasiBall N 1 R)ᶜ = N ⁻¹' Ici R from by ext x; simp,
    setLIntegral_preimage_N_radial N measurableSet_Ici hg]
  rcases hR.eq_or_lt with rfl | hRpos
  · rw [inter_eq_right.mpr Ioi_subset_Ici_self]
  · rw [inter_eq_left.mpr fun _ hr ↦ hRpos.trans_le hr,
      Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
theorem lintegral_comp_isQuasiNorm {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (N x) ∂haarMeasure G = unitSphereMeasure N Set.univ *
      ∫⁻ r in Ioi (0 : ℝ), g r * ENNReal.ofReal (r ^ (homDim G - 1)) := by
  rw [lintegral_radial N hg, ofReal_sphereArea]
  congr 1; exact setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ mul_comm _ _
theorem setLIntegral_compl_closedBall_one_comp {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ x in (closedBall N 1 R)ᶜ, g (N x) ∂haarMeasure G = unitSphereMeasure N Set.univ *
      ∫⁻ r in Ioi R, g r * ENNReal.ofReal (r ^ (homDim G - 1)) := by
  rw [show (closedBall N 1 R)ᶜ = N ⁻¹' Ioi R from by ext x; simp,
    setLIntegral_preimage_N_radial N measurableSet_Ioi hg,
    Ioi_inter_Ioi, sup_eq_left.mpr hR, ofReal_sphereArea N]
  congr 1; exact setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ mul_comm _ _
theorem setLIntegral_closedBall_one_comp {g : ℝ → ℝ≥0∞} (hg : Measurable g) (R : ℝ) :
    ∫⁻ x in closedBall N 1 R, g (N x) ∂haarMeasure G = unitSphereMeasure N Set.univ *
      ∫⁻ r in Ioc (0 : ℝ) R, g r * ENNReal.ofReal (r ^ (homDim G - 1)) := by
  rw [show closedBall N 1 R = N ⁻¹' Iic R from by ext x; simp,
    setLIntegral_preimage_N_radial N measurableSet_Iic hg, Iic_inter_Ioi, ofReal_sphereArea N]
  congr 1; exact setLIntegral_congr_fun measurableSet_Ioc fun r _ ↦ mul_comm _ _

/-- **Exact quasi-ball volume**: $\mu(B_N(x, R)) = \frac{R^Q \sigma_N(\mathfrak{S}_N)}{Q}$ for
all $x \in G$ and $R > 0$. -/
theorem haarMeasure_quasiBall (x : G) {R : ℝ} (hR : 0 < R) :
    haarMeasure G (quasiBall N x R) =
      ENNReal.ofReal (R ^ homDim G / homDim G) * unitSphereMeasure N (unitSphere N) := by
  have hQ : 0 < homDim G := homDim_pos (G := G)
  have hcomp_img : (fun y : G ↦ x * y) '' (dilation R '' quasiBall N 1 1) =
      (fun y : G ↦ x * dilation R y) '' quasiBall N 1 1 := Set.image_image _ _ _
  have hpre : (fun y : G ↦ x * y) '' (dilation R '' quasiBall N 1 1) =
      (fun y : G ↦ x⁻¹ * y) ⁻¹' (dilation R '' quasiBall N 1 1) := by
    ext y; simp [Set.mem_image, eq_inv_mul_iff_mul_eq]
  rw [quasiBall_eq_left_mul_dilation N x hR, ← hcomp_img, hpre, measure_preimage_mul,
    haarMeasure_image_dilation hR, ← setLIntegral_one,
    show ∫⁻ _ in quasiBall N 1 1, (1 : ℝ≥0∞) ∂haarMeasure G =
      ∫⁻ y in quasiBall N 1 1, (fun _ ↦ (1 : ℝ≥0∞)) (N y) ∂haarMeasure G from rfl,
    setLIntegral_radial_quasiBall_one N 1 measurable_const]
  simp_rw [mul_one]
  rw [setLIntegral_Ioo_rpow_of_gt (by linarith) zero_lt_one, Real.one_rpow, sub_add_cancel,
    one_div, ofReal_sphereArea, unitSphereMeasure_unitSphere, mul_left_comm,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), ← div_eq_mul_inv, mul_comm]

/-- Every quasi-sphere $\{y \in G : N(x^{-1} y) = R\}$ has Haar measure zero. -/
theorem haarMeasure_quasiSphere_eq_zero (x : G) (R : ℝ) :
    haarMeasure G {y : G | N (x⁻¹ * y) = R} = 0 := by
  by_cases hR : R ≤ 0
  · rcases lt_or_eq_of_le hR with hlt | rfl
    · rw [show {y : G | N (x⁻¹ * y) = R} = ∅ from eq_empty_iff_forall_notMem.mpr fun y hy ↦
        not_lt.mpr (hN.nonneg _) ((mem_ofPred_eq.mp hy).symm ▸ hlt), measure_empty]
    · rw [show {y : G | N (x⁻¹ * y) = 0} = (fun y : G ↦ x⁻¹ * y) ⁻¹' ({1} : Set G) from
          by ext y; simp [hN.eq_zero_iff, inv_mul_eq_one, eq_comm],
        measure_preimage_mul, haarMeasure_singleton_one]
  · push Not at hR
    rw [show {y : G | N (x⁻¹ * y) = R} = (fun y ↦ x⁻¹ * y) ⁻¹' (N ⁻¹' {R}) from rfl,
      measure_preimage_mul, ← setLIntegral_one,
      show ∫⁻ _ in N ⁻¹' {R}, (1 : ℝ≥0∞) ∂haarMeasure G =
        ∫⁻ y in N ⁻¹' {R}, (fun _ ↦ (1 : ℝ≥0∞)) (N y) ∂haarMeasure G from rfl,
      setLIntegral_preimage_N_radial N (measurableSet_singleton R) measurable_const,
      setLIntegral_measure_zero _ _ (measure_mono_null inter_subset_left (measure_singleton R)),
      mul_zero]
theorem haarMeasure_quasiBall_eq_closedBall (x : G) {R : ℝ} (_hR : 0 < R) :
    haarMeasure G (quasiBall N x R) = haarMeasure G (closedBall N x R) := by
  have hdiff : closedBall N x R \ quasiBall N x R = {y : G | N (x⁻¹ * y) = R} := by
    ext y; simp [le_antisymm_iff]
  symm; rw [← measure_sdiff_null (hdiff ▸ haarMeasure_quasiSphere_eq_zero N x R),
    sdiff_sdiff_eq_self fun _ h ↦ (mem_quasiBall_iff.mp h).le]
theorem haarMeasure_closedBall (x : G) {R : ℝ} (hR : 0 < R) :
    haarMeasure G (closedBall N x R) =
      ENNReal.ofReal (R ^ homDim G / homDim G) * unitSphereMeasure N (unitSphere N) := by
  rw [← haarMeasure_quasiBall_eq_closedBall N x hR, haarMeasure_quasiBall N x hR]
theorem unitSphereMeasure_univ_eq_quasiBall :
    unitSphereMeasure N Set.univ = ENNReal.ofReal (homDim G) * haarMeasure G (quasiBall N 1 1) := by
  rw [haarMeasure_quasiBall N 1 zero_lt_one, Real.one_rpow, div_eq_mul_inv, one_mul,
    unitSphereMeasure_unitSphere, ← mul_assoc, ← ENNReal.ofReal_mul (homDim_pos (G := G)).le,
    mul_inv_cancel₀ (homDim_pos (G := G)).ne', ENNReal.ofReal_one, one_mul]
private lemma setLIntegral_rpow_quasiBall_one_eq_Ioo (γ R : ℝ) :
    ∫⁻ y in quasiBall N 1 R, ENNReal.ofReal (N y ^ γ) ∂haarMeasure G =
      ENNReal.ofReal (sphereArea N) *
        ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r ^ (γ + homDim G - 1)) := by
  rw [setLIntegral_radial_quasiBall_one N R
    (g := fun r : ℝ ↦ ENNReal.ofReal (r ^ γ)) (by fun_prop)]
  congr 1; refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _), ← Real.rpow_add hr.1,
    sub_add_eq_add_sub, add_comm (homDim G) γ]
private lemma setLIntegral_rpow_compl_quasiBall_one_eq_Ioi {R : ℝ} (hR : 0 < R) (γ : ℝ) :
    ∫⁻ y in (quasiBall N 1 R)ᶜ, ENNReal.ofReal (N y ^ γ) ∂haarMeasure G =
      ENNReal.ofReal (sphereArea N) *
        ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ (γ + homDim G - 1)) := by
  rw [setLIntegral_radial_compl_quasiBall_one N hR.le
    (g := fun r : ℝ ↦ ENNReal.ofReal (r ^ γ)) (by fun_prop)]
  congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hR.trans hr).le _), ← Real.rpow_add (hR.trans hr),
    sub_add_eq_add_sub, add_comm (homDim G) γ]
omit [Nontrivial G] in
private lemma integrableOn_rpow_of_setLIntegral {s : Set G} {γ c : ℝ}
    (h : ∫⁻ y in s, ENNReal.ofReal (N y ^ γ) ∂haarMeasure G = ENNReal.ofReal c) :
    IntegrableOn (fun y : G ↦ N y ^ γ) s (haarMeasure G) :=
  ⟨(hN.measurable.pow_const γ).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦ Real.rpow_nonneg (hN.nonneg y) γ), h]
    exact ENNReal.ofReal_lt_top⟩
omit [Nontrivial G] in
private lemma setIntegral_rpow_of_setLIntegral {s : Set G} {γ c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ y in s, ENNReal.ofReal (N y ^ γ) ∂haarMeasure G = ENNReal.ofReal c) :
    ∫ y in s, N y ^ γ ∂haarMeasure G = c := by
  have hnn : 0 ≤ᵐ[(haarMeasure G).restrict s] fun y : G ↦ N y ^ γ :=
    ae_of_all _ fun y ↦ Real.rpow_nonneg (hN.nonneg y) γ
  have hof := ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_of_setLIntegral N h) hnn
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) hc).mp (h ▸ hof)
theorem setLIntegral_rpow_quasiBall_one {γ R : ℝ} (hγ : 0 < γ + homDim G) (hR : 0 < R) :
    ∫⁻ y in quasiBall N 1 R, ENNReal.ofReal (N y ^ γ) ∂haarMeasure G =
      ENNReal.ofReal (sphereArea N * R ^ (γ + homDim G) / (γ + homDim G)) := by
  rw [setLIntegral_rpow_quasiBall_one_eq_Ioo N, setLIntegral_Ioo_rpow_of_gt (by linarith) hR,
    sub_add_cancel, ← ENNReal.ofReal_mul (sphereArea_nonneg N), mul_div_assoc]
lemma integrableOn_rpow_quasiBall_one {γ R : ℝ} (hγ : 0 < γ + homDim G) (hR : 0 < R) :
    IntegrableOn (fun y : G ↦ N y ^ γ) (quasiBall N 1 R) (haarMeasure G) :=
  integrableOn_rpow_of_setLIntegral N (setLIntegral_rpow_quasiBall_one N hγ hR)
theorem setIntegral_rpow_quasiBall_one {γ R : ℝ} (hγ : 0 < γ + homDim G) (hR : 0 < R) :
    ∫ y in quasiBall N 1 R, N y ^ γ ∂haarMeasure G =
      sphereArea N * R ^ (γ + homDim G) / (γ + homDim G) :=
  setIntegral_rpow_of_setLIntegral N
    (div_nonneg (mul_nonneg (sphereArea_nonneg N) (Real.rpow_nonneg hR.le _)) hγ.le)
    (setLIntegral_rpow_quasiBall_one N hγ hR)
theorem setLIntegral_rpow_quasiBall_one_eq_top {γ R : ℝ}
    (hγ : γ + homDim G ≤ 0) (hR : 0 < R) :
    ∫⁻ y in quasiBall N 1 R, ENNReal.ofReal (N y ^ γ) ∂haarMeasure G = ⊤ := by
  rw [setLIntegral_rpow_quasiBall_one_eq_Ioo N, setLIntegral_Ioo_rpow_eq_top_of_le (by linarith) hR,
    ENNReal.mul_top (by rw [ofReal_sphereArea N]; exact (unitSphereMeasure_univ_pos N).ne')]
theorem setLIntegral_rpow_compl_quasiBall_one {γ R : ℝ}
    (hγ : γ + homDim G < 0) (hR : 0 < R) :
    ∫⁻ y in (quasiBall N 1 R)ᶜ, ENNReal.ofReal (N y ^ γ) ∂haarMeasure G =
      ENNReal.ofReal (sphereArea N * R ^ (γ + homDim G) / -(γ + homDim G)) := by
  rw [setLIntegral_rpow_compl_quasiBall_one_eq_Ioi N hR,
    setLIntegral_Ioi_rpow_of_lt (by linarith) hR, sub_add_cancel,
    ← ENNReal.ofReal_mul (sphereArea_nonneg N), mul_div_assoc]
lemma integrableOn_rpow_compl_quasiBall_one {γ R : ℝ} (hγ : γ + homDim G < 0) (hR : 0 < R) :
    IntegrableOn (fun y : G ↦ N y ^ γ) (quasiBall N 1 R)ᶜ (haarMeasure G) :=
  integrableOn_rpow_of_setLIntegral N (setLIntegral_rpow_compl_quasiBall_one N hγ hR)
theorem setIntegral_rpow_compl_quasiBall_one {γ R : ℝ} (hγ : γ + homDim G < 0) (hR : 0 < R) :
    ∫ y in (quasiBall N 1 R)ᶜ, N y ^ γ ∂haarMeasure G =
      sphereArea N * R ^ (γ + homDim G) / -(γ + homDim G) :=
  setIntegral_rpow_of_setLIntegral N
    (div_nonneg (mul_nonneg (sphereArea_nonneg N) (Real.rpow_nonneg hR.le _))
      (neg_nonneg.mpr hγ.le))
    (setLIntegral_rpow_compl_quasiBall_one N hγ hR)
theorem setLIntegral_rpow_compl_quasiBall_one_eq_top {γ R : ℝ}
    (hγ : 0 ≤ γ + homDim G) (hR : 0 < R) :
    ∫⁻ y in (quasiBall N 1 R)ᶜ, ENNReal.ofReal (N y ^ γ) ∂haarMeasure G = ⊤ := by
  rw [setLIntegral_rpow_compl_quasiBall_one_eq_Ioi N hR,
    setLIntegral_Ioi_rpow_eq_top_of_ge (by linarith) hR,
    ENNReal.mul_top (by rw [ofReal_sphereArea N]; exact (unitSphereMeasure_univ_pos N).ne')]
end Polar
end GeneralQuasiNorm

/-! ### Metric-Measure Polar Decomposition Witnesses: Euclidean and Heisenberg Groups -/

section MetricWitnesses
/-- Euclidean space `Multiplicative (Fin d → ℝ)` carries the standard Euclidean quasi-norm
$x \mapsto \|x\|_2 = \sqrt{\sum_{i=1}^d x_i^2}$. -/
instance instIsQuasiNormEuclidean (d : ℕ) :
    IsQuasiNorm (fun x : Multiplicative (Fin d → ℝ) ↦
      ‖WithLp.toLp 2 (Multiplicative.toAdd x)‖) where
  continuous_norm := continuous_norm.comp ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
    continuous_id)
  nonneg _ := norm_nonneg _
  norm_inv x := by rw [toAdd_inv, WithLp.toLp_neg, norm_neg]
  norm_dilation {r} hr x := by
    have heq : Multiplicative.toAdd (dilation r x) = r • Multiplicative.toAdd x := by
      ext i; change Multiplicative.toAdd
        ((multiplicativePiCoords d).symm fun j ↦ r ^ (1 : ℝ) * multiplicativePiCoords d x j) i =
        r * Multiplicative.toAdd x i
      simp [Real.rpow_one]
    rw [heq, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hr.le]
  eq_zero_iff {x} := by rw [norm_eq_zero, WithLp.toLp_eq_zero]; rfl
/-- The real Heisenberg group `TauCeti.HeisenbergGroup ℝ` carries the Korányi–Cygan homogeneous
quasi-norm `TauCeti.HeisenbergGroup.koranyiNorm`. -/
instance instIsQuasiNormKoranyiNorm :
    IsQuasiNorm (TauCeti.HeisenbergGroup.koranyiNorm : TauCeti.HeisenbergGroup ℝ → ℝ) where
  continuous_norm := by
    have hdef : (TauCeti.HeisenbergGroup.koranyiNorm : TauCeti.HeisenbergGroup ℝ → ℝ) =
        fun p ↦ √(√((p.x ^ 2 + p.y ^ 2) ^ 2 +
          16 * TauCeti.HeisenbergGroup.balancedZ p ^ 2)) :=
      funext TauCeti.HeisenbergGroup.koranyiNorm_def
    have hx := TauCeti.HeisenbergGroup.continuous_x (R := ℝ)
    have hy := TauCeti.HeisenbergGroup.continuous_y (R := ℝ)
    have hz := TauCeti.HeisenbergGroup.continuous_z (R := ℝ)
    have _ : Continuous (TauCeti.HeisenbergGroup.balancedZ : TauCeti.HeisenbergGroup ℝ → ℝ) :=
      hz.sub ((hx.mul hy).div_const 2)
    rw [hdef]; fun_prop
  nonneg := TauCeti.HeisenbergGroup.koranyiNorm_nonneg
  norm_inv := TauCeti.HeisenbergGroup.koranyiNorm_inv
  norm_dilation {r} hr p := by
    rw [heisenberg_dilation_eq_koranyi, TauCeti.HeisenbergGroup.koranyiNorm_dilation, abs_of_pos hr]
  eq_zero_iff := TauCeti.HeisenbergGroup.koranyiNorm_eq_zero_iff
/-- For every $d \ge 1$ and every basepoint $a$, `Multiplicative (Fin d → ℝ)` with Euclidean
distance $d(x, y) = \|y - x\|_2$ admits a metric-measure polar decomposition at $a$ with Jacobian
$r^{d - 1}$. -/
theorem hasPolarDecompositionAt_euclidean {d : ℕ} (hd : 0 < d)
    (a : Multiplicative (Fin d → ℝ)) :
    let N : Multiplicative (Fin d → ℝ) → ℝ :=
      fun x ↦ ‖WithLp.toLp 2 (Multiplicative.toAdd x)‖
    HasPolarDecompositionAt (haarMeasure (Multiplicative (Fin d → ℝ)))
      (fun x y ↦ N (x⁻¹ * y)) a
      (Measure.comap Subtype.val (unitSphereMeasure N))
      (fun r (ω : unitSphere N) ↦ a * dilation r ω.val) (fun r _ ↦ r ^ (d - 1 : ℝ)) := by
  have : Nontrivial (Multiplicative (Fin d → ℝ)) := nontrivial_multiplicative_pi hd
  simpa using hasPolarDecompositionAt_of_isQuasiNorm
    (fun x : Multiplicative (Fin d → ℝ) ↦ ‖WithLp.toLp 2 (Multiplicative.toAdd x)‖) a
/-- On the real Heisenberg group `TauCeti.HeisenbergGroup ℝ` ($Q = 4$), the Korányi–Cygan gauge
admits a metric-measure polar decomposition at every basepoint $a$ with Jacobian $r^3$. -/
theorem hasPolarDecompositionAt_heisenberg_koranyi (a : TauCeti.HeisenbergGroup ℝ) :
    HasPolarDecompositionAt (haarMeasure (TauCeti.HeisenbergGroup ℝ))
      (fun p q ↦ TauCeti.HeisenbergGroup.koranyiNorm (p⁻¹ * q)) a
      (Measure.comap Subtype.val (unitSphereMeasure TauCeti.HeisenbergGroup.koranyiNorm))
      (fun r (ω : unitSphere TauCeti.HeisenbergGroup.koranyiNorm) ↦ a * dilation r ω.val)
      (fun r _ ↦ r ^ (3 : ℝ)) := by
  have : Nontrivial (TauCeti.HeisenbergGroup ℝ) := nontrivial_heisenberg
  have hQ : homDim (TauCeti.HeisenbergGroup ℝ) - 1 = (3 : ℝ) := by
    rw [homDim_heisenberg]; norm_num
  simpa only [hQ] using hasPolarDecompositionAt_of_isQuasiNorm TauCeti.HeisenbergGroup.koranyiNorm a
/-- **Sharpness of nonnegativity**: on any nontrivial homogeneous group, `x ↦ -homNorm x` fails
`IsQuasiNorm` despite satisfying continuity, inversion symmetry, positive 1-homogeneity, and
definiteness. -/
theorem not_isQuasiNorm_neg_homNorm' {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G] [Nontrivial G] :
    ¬ IsQuasiNorm (fun x : G ↦ -homNorm x) := by
  intro h; obtain ⟨x, hx⟩ := exists_ne (1 : G)
  have hpos : 0 < homNorm x :=
    lt_of_le_of_ne (homNorm_nonneg x) (Ne.symm (mt homNorm_eq_zero_iff.mp hx))
  linarith [h.nonneg x]
end MetricWitnesses
end HomogeneousGroup
