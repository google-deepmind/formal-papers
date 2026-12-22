module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-Order Modulus of Continuity on the Unit Interval

Second-order modulus of continuity $\omega_2(f, \delta)$ for continuous real-valued functions on
`unitInterval` (`[0, 1]`), uniform-continuity vanishing as $\delta \to 0$, reflection symmetry,
invariance under affine perturbations, and `[Nontrivial]` witnesses:

- `ContinuousMap.secondModulusOfContinuity`: supremum of $|f(x + 2h) - 2 f(x + h) + f(x)|$ over
  admissible triples $x, x + h, x + 2h \in [0, 1]$ with $0 < h \le \delta$.
- `ContinuousMap.tendsto_secondModulusOfContinuity_zero`:
  $\lim_{\delta \to 0} \omega_2(f, \delta) = 0$.
- `ContinuousMap.reflectUnitInterval`, `ContinuousMap.secondModulusOfContinuity_reflect`,
  `ContinuousMap.secondModulusOfContinuity_sub_affine`: reflection and affine invariance.

## Main declarations

- `ContinuousMap.secondModulusOfContinuity`,
  `ContinuousMap.secondModulusOfContinuity_nonneg`,
  `ContinuousMap.secondModulusOfContinuity_le_four_mul_norm`,
  `ContinuousMap.secondModulusOfContinuity_mono`,
  `ContinuousMap.tendsto_secondModulusOfContinuity_zero`.
- `ContinuousMap.reflectUnitInterval`,
  `ContinuousMap.secondModulusOfContinuity_reflect`,
  `ContinuousMap.secondModulusOfContinuity_sub_affine`,
  `ContinuousMap.exists_nontrivial_secondModulusOfContinuity_zero_and_pos`.
-/

@[expose] public section

namespace ContinuousMap

open Filter Topology

section SecondModulus

/-- Second-order modulus of continuity $\omega_2(f, \delta)$ of $f \in C([0, 1], \mathbb{R})$,
taking the supremum of $|f(x + 2h) - 2 f(x + h) + f(x)|$ over all $0 < h \le \delta$ and
$x \in [0, 1]$ with $x + h, x + 2h \in [0, 1]$ (and $0$ when $\delta \le 0$). -/
noncomputable def secondModulusOfContinuity (f : C(unitInterval, ℝ)) (δ : ℝ) : ℝ :=
  sSup ({0} ∪ {r : ℝ | ∃ (h : ℝ) (x : unitInterval) (hx1 : (x : ℝ) + h ∈ unitInterval)
    (hx2 : (x : ℝ) + 2 * h ∈ unitInterval),
    0 < h ∧ h ≤ δ ∧ r = |f ⟨(x : ℝ) + 2 * h, hx2⟩ - 2 * f ⟨(x : ℝ) + h, hx1⟩ + f x|})

/-- Explicit unfolding of `ContinuousMap.secondModulusOfContinuity`. -/
lemma secondModulusOfContinuity_def (f : C(unitInterval, ℝ)) (δ : ℝ) :
    f.secondModulusOfContinuity δ =
      sSup ({0} ∪ {r : ℝ | ∃ (h : ℝ) (x : unitInterval) (hx1 : (x : ℝ) + h ∈ unitInterval)
        (hx2 : (x : ℝ) + 2 * h ∈ unitInterval),
        0 < h ∧ h ≤ δ ∧ r = |f ⟨(x : ℝ) + 2 * h, hx2⟩ - 2 * f ⟨(x : ℝ) + h, hx1⟩ + f x|}) := rfl

private lemma abs_sub_le_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg] using abs_add_le a (-b)

private lemma mem_secondModulusSet_le_four_mul_norm (f : C(unitInterval, ℝ)) (δ : ℝ)
    {r : ℝ} (hr : r ∈ ({0} : Set ℝ) ∪
      {r : ℝ | ∃ (h : ℝ) (x : unitInterval) (hx1 : (x : ℝ) + h ∈ unitInterval)
        (hx2 : (x : ℝ) + 2 * h ∈ unitInterval),
        0 < h ∧ h ≤ δ ∧ r = |f ⟨(x : ℝ) + 2 * h, hx2⟩ - 2 * f ⟨(x : ℝ) + h, hx1⟩ + f x|}) :
    r ≤ 4 * ‖f‖ := by
  rcases hr with rfl | ⟨h, x, hx1, hx2, _, _, rfl⟩
  · positivity
  · have b0 : |f x| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
    have b1 : |f ⟨(x : ℝ) + h, hx1⟩| ≤ ‖f‖ := by
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm ⟨(x : ℝ) + h, hx1⟩
    have b2 : |f ⟨(x : ℝ) + 2 * h, hx2⟩| ≤ ‖f‖ := by
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm ⟨(x : ℝ) + 2 * h, hx2⟩
    have t1 := abs_add_le (f ⟨(x : ℝ) + 2 * h, hx2⟩ - 2 * f ⟨(x : ℝ) + h, hx1⟩) (f x)
    have t2 := abs_sub_le_add_abs (f ⟨(x : ℝ) + 2 * h, hx2⟩) (2 * f ⟨(x : ℝ) + h, hx1⟩)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at t2
    linarith

private lemma bddAbove_secondModulusSet (f : C(unitInterval, ℝ)) (δ : ℝ) :
    BddAbove ({0} ∪ {r : ℝ | ∃ (h : ℝ) (x : unitInterval) (hx1 : (x : ℝ) + h ∈ unitInterval)
      (hx2 : (x : ℝ) + 2 * h ∈ unitInterval),
      0 < h ∧ h ≤ δ ∧ r = |f ⟨(x : ℝ) + 2 * h, hx2⟩ - 2 * f ⟨(x : ℝ) + h, hx1⟩ + f x|}) :=
  ⟨4 * ‖f‖, fun _ hr ↦ mem_secondModulusSet_le_four_mul_norm f δ hr⟩

/-- Vanishing $\omega_2(f, \delta) = 0$ for $\delta \le 0$. -/
@[simp, grind =]
theorem secondModulusOfContinuity_of_nonpos (f : C(unitInterval, ℝ)) {δ : ℝ} (hδ : δ ≤ 0) :
    f.secondModulusOfContinuity δ = 0 := by
  rw [secondModulusOfContinuity_def]
  have hemp : {r : ℝ | ∃ (h : ℝ) (x : unitInterval) (hx1 : (x : ℝ) + h ∈ unitInterval)
      (hx2 : (x : ℝ) + 2 * h ∈ unitInterval),
      0 < h ∧ h ≤ δ ∧ r = |f ⟨(x : ℝ) + 2 * h, hx2⟩ - 2 * f ⟨(x : ℝ) + h, hx1⟩ + f x|} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro _ ⟨h, _, _, _, hh, hle, _⟩
    linarith
  rw [hemp, Set.union_empty, csSup_singleton]

/-- Nonnegativity $0 \le \omega_2(f, \delta)$ for all $\delta \in \mathbb{R}$. -/
theorem secondModulusOfContinuity_nonneg (f : C(unitInterval, ℝ)) (δ : ℝ) :
    0 ≤ f.secondModulusOfContinuity δ :=
  le_csSup (bddAbove_secondModulusSet f δ) (Set.mem_union_left _ (Set.mem_singleton 0))

/-- Global upper bound $\omega_2(f, \delta) \le 4 \|f\|_{C([0, 1])}$. -/
theorem secondModulusOfContinuity_le_four_mul_norm (f : C(unitInterval, ℝ)) (δ : ℝ) :
    f.secondModulusOfContinuity δ ≤ 4 * ‖f‖ :=
  csSup_le ⟨0, Set.mem_union_left _ rfl⟩ fun _ hr ↦ mem_secondModulusSet_le_four_mul_norm f δ hr

/-- Monotonicity of $\omega_2(f, \cdot)$ on $\mathbb{R}$. -/
theorem secondModulusOfContinuity_mono (f : C(unitInterval, ℝ)) {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    f.secondModulusOfContinuity δ₁ ≤ f.secondModulusOfContinuity δ₂ := by
  refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨h', x, hx1, hx2, hh', hle, rfl⟩)
  · exact f.secondModulusOfContinuity_nonneg δ₂
  · exact le_csSup (bddAbove_secondModulusSet f δ₂)
      (Set.mem_union_right _ ⟨h', x, hx1, hx2, hh', hle.trans h, rfl⟩)

/-- Vanishing at zero $\lim_{\delta \to 0} \omega_2(f, \delta) = 0$ for every
$f \in C([0, 1], \mathbb{R})$. -/
theorem tendsto_secondModulusOfContinuity_zero (f : C(unitInterval, ℝ)) :
    Tendsto f.secondModulusOfContinuity (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  have huc := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.mp huc (ε / 3) (by positivity)
  refine ⟨η, hη_pos, fun δ hδ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hδ ⊢
  rw [abs_of_nonneg (f.secondModulusOfContinuity_nonneg δ)]
  rcases le_or_gt δ 0 with hle | hgt
  · simp [hle, hε]
  · have hδ_lt : δ < η := by rwa [abs_of_pos hgt] at hδ
    have hle_two : f.secondModulusOfContinuity δ ≤ 2 * (ε / 3) := by
      refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
      rintro r (rfl | ⟨h, x, hx1, hx2, hh, hle, rfl⟩)
      · positivity
      · have hd1 : dist (⟨(x : ℝ) + 2 * h, hx2⟩ : unitInterval) ⟨(x : ℝ) + h, hx1⟩ < η := by
          rw [Subtype.dist_eq, Real.dist_eq, show (x : ℝ) + 2 * h - ((x : ℝ) + h) = h by ring,
            abs_of_pos hh]
          exact hle.trans_lt hδ_lt
        have hd2 : dist (⟨(x : ℝ) + h, hx1⟩ : unitInterval) x < η := by
          rw [Subtype.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh]
          exact hle.trans_lt hδ_lt
        have b1 := hη hd1
        have b2 := hη hd2
        rw [Real.dist_eq] at b1 b2
        have htri := abs_add_le
          (f ⟨(x : ℝ) + 2 * h, hx2⟩ - f ⟨(x : ℝ) + h, hx1⟩)
          (f x - f ⟨(x : ℝ) + h, hx1⟩)
        rw [abs_sub_comm (f x)] at htri
        have heq : f ⟨(x : ℝ) + 2 * h, hx2⟩ - 2 * f ⟨(x : ℝ) + h, hx1⟩ + f x =
            (f ⟨(x : ℝ) + 2 * h, hx2⟩ - f ⟨(x : ℝ) + h, hx1⟩) +
              (f x - f ⟨(x : ℝ) + h, hx1⟩) := by ring
        rw [heq]
        linarith
    linarith

/-- Forward second-difference bound: for $0 \le h \le \delta$ and $x, x + h, x + 2h \in [0, 1]$,
$|f(x + 2h) - 2 f(x + h) + f(x)| \le \omega_2(f, \delta)$. -/
theorem abs_secondDiff_le_secondModulusOfContinuity (f : C(unitInterval, ℝ))
    {h δ x : ℝ} (hh0 : 0 ≤ h) (hh : h ≤ δ)
    (hx0 : x ∈ unitInterval) (hx1 : x + h ∈ unitInterval) (hx2 : x + 2 * h ∈ unitInterval) :
    |f ⟨x + 2 * h, hx2⟩ - 2 * f ⟨x + h, hx1⟩ + f ⟨x, hx0⟩| ≤
      f.secondModulusOfContinuity δ := by
  rcases eq_or_lt_of_le hh0 with rfl | hpos
  · have e1 : (⟨x + 2 * (0 : ℝ), hx2⟩ : unitInterval) = ⟨x, hx0⟩ := Subtype.ext (by ring)
    have e2 : (⟨x + (0 : ℝ), hx1⟩ : unitInterval) = ⟨x, hx0⟩ := Subtype.ext (by ring)
    rw [e1, e2, show f ⟨x, hx0⟩ - 2 * f ⟨x, hx0⟩ + f ⟨x, hx0⟩ = 0 by ring, abs_zero]
    exact f.secondModulusOfContinuity_nonneg δ
  · exact le_csSup (bddAbove_secondModulusSet f δ)
      (Set.mem_union_right _ ⟨h, ⟨x, hx0⟩, hx1, hx2, hpos, hh, rfl⟩)

/-- Centered second-difference bound: for $0 \le h \le \delta$ and $x - h, x, x + h \in [0, 1]$,
$|f(x + h) - 2 f(x) + f(x - h)| \le \omega_2(f, \delta)$. -/
theorem abs_centeredSecondDiff_le_secondModulusOfContinuity (f : C(unitInterval, ℝ))
    {h δ x : ℝ} (hh0 : 0 ≤ h) (hh : h ≤ δ)
    (hx_sub : x - h ∈ unitInterval) (hx : x ∈ unitInterval) (hx_add : x + h ∈ unitInterval) :
    |f ⟨x + h, hx_add⟩ - 2 * f ⟨x, hx⟩ + f ⟨x - h, hx_sub⟩| ≤
      f.secondModulusOfContinuity δ := by
  have hx1 : (x - h) + h ∈ unitInterval := by rwa [sub_add_cancel]
  have hx2 : (x - h) + 2 * h ∈ unitInterval := by convert hx_add using 1; ring
  have hb := f.abs_secondDiff_le_secondModulusOfContinuity hh0 hh hx_sub hx1 hx2
  have e1 : (⟨(x - h) + 2 * h, hx2⟩ : unitInterval) = ⟨x + h, hx_add⟩ := Subtype.ext (by ring)
  have e2 : (⟨(x - h) + h, hx1⟩ : unitInterval) = ⟨x, hx⟩ := Subtype.ext (by ring)
  rwa [e1, e2] at hb

/-- Reflection `x ↦ f(1 - x)` on `C(unitInterval, ℝ)`. -/
noncomputable def reflectUnitInterval (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  ⟨fun x ↦ f ⟨1 - (x : ℝ), ⟨sub_nonneg.mpr x.property.2, by linarith [x.property.1]⟩⟩,
    f.continuous.comp (by fun_prop)⟩

/-- Explicit unfolding of `ContinuousMap.reflectUnitInterval`. -/
lemma reflectUnitInterval_def (f : C(unitInterval, ℝ)) :
    reflectUnitInterval f =
      ⟨fun x ↦ f ⟨1 - (x : ℝ), ⟨sub_nonneg.mpr x.property.2, by linarith [x.property.1]⟩⟩,
        f.continuous.comp (by fun_prop)⟩ := rfl

/-- Pointwise evaluation of `ContinuousMap.reflectUnitInterval`. -/
@[simp, grind =]
lemma reflectUnitInterval_apply (f : C(unitInterval, ℝ)) (x : unitInterval) :
    reflectUnitInterval f x =
      f ⟨1 - (x : ℝ), ⟨sub_nonneg.mpr x.property.2, by linarith [x.property.1]⟩⟩ := rfl

private lemma secondModulusOfContinuity_reflect_le (f : C(unitInterval, ℝ)) (δ : ℝ) :
    (reflectUnitInterval f).secondModulusOfContinuity δ ≤ f.secondModulusOfContinuity δ := by
  refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨h, x, hx1, hx2, hh, hle, rfl⟩)
  · exact f.secondModulusOfContinuity_nonneg δ
  · have hy0 : 1 - (x : ℝ) - 2 * h ∈ unitInterval :=
      ⟨by linarith [hx2.2], by linarith [x.property.1, hh]⟩
    have hy1 : (1 - (x : ℝ) - 2 * h) + h ∈ unitInterval :=
      ⟨by linarith [hx1.2, hx2.2], by linarith [x.property.1, hh]⟩
    have hy2 : (1 - (x : ℝ) - 2 * h) + 2 * h ∈ unitInterval :=
      ⟨by linarith [x.property.2], by linarith [x.property.1]⟩
    have hb := f.abs_secondDiff_le_secondModulusOfContinuity hh.le hle hy0 hy1 hy2
    simp only [reflectUnitInterval_apply]
    have e0 : (⟨1 - ((x : ℝ) + 2 * h), ⟨sub_nonneg.mpr hx2.2, by linarith [hx2.1]⟩⟩ :
        unitInterval) = ⟨1 - (x : ℝ) - 2 * h, hy0⟩ := Subtype.ext (by ring)
    have e1 : (⟨1 - ((x : ℝ) + h), ⟨sub_nonneg.mpr hx1.2, by linarith [hx1.1]⟩⟩ :
        unitInterval) = ⟨(1 - (x : ℝ) - 2 * h) + h, hy1⟩ := Subtype.ext (by ring)
    have e2 : (⟨1 - (x : ℝ), ⟨sub_nonneg.mpr x.property.2, by linarith [x.property.1]⟩⟩ :
        unitInterval) = ⟨(1 - (x : ℝ) - 2 * h) + 2 * h, hy2⟩ := Subtype.ext (by ring)
    rw [e0, e1, e2, show f ⟨1 - (x : ℝ) - 2 * h, hy0⟩ -
        2 * f ⟨(1 - (x : ℝ) - 2 * h) + h, hy1⟩ +
        f ⟨(1 - (x : ℝ) - 2 * h) + 2 * h, hy2⟩ =
      f ⟨(1 - (x : ℝ) - 2 * h) + 2 * h, hy2⟩ -
        2 * f ⟨(1 - (x : ℝ) - 2 * h) + h, hy1⟩ +
        f ⟨1 - (x : ℝ) - 2 * h, hy0⟩ by ring]
    exact hb

/-- Reflection invariance $\omega_2(f(1 - \cdot), \delta) = \omega_2(f, \delta)$. -/
@[simp, grind =]
theorem secondModulusOfContinuity_reflect (f : C(unitInterval, ℝ)) (δ : ℝ) :
    (reflectUnitInterval f).secondModulusOfContinuity δ = f.secondModulusOfContinuity δ := by
  refine le_antisymm (secondModulusOfContinuity_reflect_le f δ) ?_
  have hinv : reflectUnitInterval (reflectUnitInterval f) = f := by
    ext x; simp
  simpa [hinv] using secondModulusOfContinuity_reflect_le (reflectUnitInterval f) δ

/-- Affine invariance $\omega_2(f - L, \delta) = \omega_2(f, \delta)$ for any affine function
$L(t) = a + b t$. -/
theorem secondModulusOfContinuity_sub_affine (f : C(unitInterval, ℝ)) (a b δ : ℝ) :
    (f - ⟨fun t : unitInterval ↦ a + b * (t : ℝ), by fun_prop⟩).secondModulusOfContinuity δ =
      f.secondModulusOfContinuity δ := by
  let L : C(unitInterval, ℝ) := ⟨fun t : unitInterval ↦ a + b * (t : ℝ), by fun_prop⟩
  have hL : ∀ (x h : ℝ) (hx0 : x ∈ unitInterval) (hx1 : x + h ∈ unitInterval)
      (hx2 : x + 2 * h ∈ unitInterval),
      (f - L) ⟨x + 2 * h, hx2⟩ - 2 * (f - L) ⟨x + h, hx1⟩ + (f - L) ⟨x, hx0⟩ =
        f ⟨x + 2 * h, hx2⟩ - 2 * f ⟨x + h, hx1⟩ + f ⟨x, hx0⟩ := by
    intro x h hx0 hx1 hx2
    simp only [L, sub_apply, ContinuousMap.coe_mk]; ring
  simp only [secondModulusOfContinuity_def]
  congr 2; ext r
  constructor <;> rintro ⟨h, x, hx1, hx2, hh, hle, rfl⟩
  · exact ⟨h, x, hx1, hx2, hh, hle, by rw [hL]⟩
  · exact ⟨h, x, hx1, hx2, hh, hle, by rw [hL]⟩

/-- `[Nontrivial]` witness on `C(unitInterval, ℝ)` of both vanishing ($\omega_2(f, \delta) = 0$ on
$f(t) = t$) and strict positivity ($\omega_2(g, 1 / 4) > 0$ on $g(t) = t^2$). -/
theorem exists_nontrivial_secondModulusOfContinuity_zero_and_pos :
    ∃ f g : C(unitInterval, ℝ),
      f ≠ g ∧
      (∀ δ : ℝ, f.secondModulusOfContinuity δ = 0) ∧
      0 < g.secondModulusOfContinuity (1 / 4) := by
  let f : C(unitInterval, ℝ) := ContinuousMap.restrict unitInterval (.id ℝ)
  let g : C(unitInterval, ℝ) := ContinuousMap.restrict unitInterval (.id ℝ) ^ 2
  refine ⟨f, g, ?_, ?_, ?_⟩
  · intro hfg
    have hval := DFunLike.congr_fun hfg ⟨1 / 2, by norm_num⟩
    simp [f, g] at hval; norm_num at hval
  · intro δ
    have h := secondModulusOfContinuity_sub_affine f 0 1 δ
    have h0 : f - ⟨fun t : unitInterval ↦ 0 + 1 * (t : ℝ), by fun_prop⟩ = 0 := by
      ext t; simp [f]
    rw [h0] at h
    have hz : (0 : C(unitInterval, ℝ)).secondModulusOfContinuity δ = 0 :=
      le_antisymm
        ((secondModulusOfContinuity_le_four_mul_norm 0 δ).trans (by simp))
        (secondModulusOfContinuity_nonneg 0 δ)
    linarith
  · have hb := g.abs_secondDiff_le_secondModulusOfContinuity (h := 1 / 4) (δ := 1 / 4) (x := 0)
      (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    have hval : |g ⟨0 + 2 * (1 / 4 : ℝ), by norm_num⟩ -
        2 * g ⟨0 + (1 / 4 : ℝ), by norm_num⟩ + g ⟨0, by norm_num⟩| = 1 / 8 := by
      simp [g]; norm_num
    linarith

end SecondModulus


end ContinuousMap
