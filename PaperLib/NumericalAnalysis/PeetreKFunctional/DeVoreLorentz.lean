module

public import PaperLib.Analysis.Approximation.Korovkin
public import PaperLib.NumericalAnalysis.PeetreKFunctional.SecondModulus
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Peetre's $K_2$-Functional and the DeVore–Lorentz Equivalence Bound

Peetre's second-order $K$-functional $K_2(f, \delta)$ on `C(unitInterval, ℝ)`, quadratic Taylor
remainder estimates on $C^2([0, 1])$, and the DeVore–Lorentz equivalence upper bound
$K_2(f, \delta) \le 27\,\omega_2(f, \sqrt{\delta})$ via Hestenes boundary reflection and
twice-iterated Steklov mollification:

- `ContinuousMap.restrictUnitInterval`, `ContinuousMap.peetreK2Functional`: Peetre's functional
  $K_2(f, \delta) = \inf \{\|f - g\|_{C([0, 1])} + \delta \|g''\|_{C([0, 1])} :
  g \in C^2([0, 1])\}$.
- `ContinuousMap.abs_sub_taylor_one_le_secondDeriv_norm`: quadratic Taylor remainder bound on
  $[0, 1]$.
- `ContinuousMap.peetreK2Functional_zero`,
  `ContinuousMap.peetreK2Functional_le_twentySeven_mul_secondModulus`: $K_2(f, 0) = 0$ and
  $K_2(f, \delta) \le 27\,\omega_2(f, \sqrt{\delta})$ for all $\delta \ge 0$.

## Main declarations

- `ContinuousMap.restrictUnitInterval`, `ContinuousMap.peetreK2Functional`,
  `ContinuousMap.peetreK2Functional_nonneg`, `ContinuousMap.peetreK2Functional_mono`,
  `ContinuousMap.peetreK2Functional_zero`.
- `ContinuousMap.abs_sub_taylor_one_le_secondDeriv_norm`.
- `ContinuousMap.peetreK2Functional_le_twentySeven_mul_secondModulus`.
-/

public section

namespace ContinuousMap

open Filter Topology

private lemma abs_sub_le_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg] using abs_add_le a (-b)

section PeetreK2Functional

/-- Restriction of a continuous real function on `unitInterval` to `C(unitInterval, ℝ)`. -/
@[expose]
def restrictUnitInterval (g : ℝ → ℝ) (hg : ContinuousOn g unitInterval) : C(unitInterval, ℝ) :=
  ⟨unitInterval.domRestrict g, hg.domRestrict⟩

/-- Explicit unfolding of `ContinuousMap.restrictUnitInterval`. -/
lemma restrictUnitInterval_def (g : ℝ → ℝ) (hg : ContinuousOn g unitInterval) :
    restrictUnitInterval g hg = ⟨unitInterval.domRestrict g, hg.domRestrict⟩ := rfl

/-- Pointwise evaluation of `ContinuousMap.restrictUnitInterval`. -/
@[simp, grind =]
lemma restrictUnitInterval_apply (g : ℝ → ℝ) (hg : ContinuousOn g unitInterval)
    (x : unitInterval) :
    restrictUnitInterval g hg x = g (x : ℝ) := rfl

/-- Peetre's second-order $K$-functional on `C(unitInterval, ℝ)`:
$$K_2(f, \delta) = \inf \left\{ \|f - g\|_{C([0, 1])} + \delta \|g''\|_{C([0, 1])} :
g \in C^2([0, 1]) \right\}.$$ -/
@[expose]
noncomputable def peetreK2Functional (f : C(unitInterval, ℝ)) (δ : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ (g : ℝ → ℝ) (hg : ContDiffOn ℝ 2 g unitInterval),
    r = ‖f - restrictUnitInterval g hg.continuousOn‖ +
      δ * ‖restrictUnitInterval (iteratedDerivWithin 2 g unitInterval)
        (hg.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one))‖}

/-- Explicit unfolding of `ContinuousMap.peetreK2Functional`. -/
lemma peetreK2Functional_def (f : C(unitInterval, ℝ)) (δ : ℝ) :
    f.peetreK2Functional δ =
      sInf {r : ℝ | ∃ (g : ℝ → ℝ) (hg : ContDiffOn ℝ 2 g unitInterval),
        r = ‖f - restrictUnitInterval g hg.continuousOn‖ +
          δ * ‖restrictUnitInterval (iteratedDerivWithin 2 g unitInterval)
            (hg.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one))‖} := rfl

private lemma nonempty_peetreSet (f : C(unitInterval, ℝ)) (δ : ℝ) :
    {r : ℝ | ∃ (g : ℝ → ℝ) (hg : ContDiffOn ℝ 2 g unitInterval),
      r = ‖f - restrictUnitInterval g hg.continuousOn‖ +
        δ * ‖restrictUnitInterval (iteratedDerivWithin 2 g unitInterval)
          (hg.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one))‖}.Nonempty :=
  ⟨_, 0, contDiffOn_const, rfl⟩

private lemma bddBelow_peetreSet (f : C(unitInterval, ℝ)) {δ : ℝ} (hδ : 0 ≤ δ) :
    BddBelow {r : ℝ | ∃ (g : ℝ → ℝ) (hg : ContDiffOn ℝ 2 g unitInterval),
      r = ‖f - restrictUnitInterval g hg.continuousOn‖ +
        δ * ‖restrictUnitInterval (iteratedDerivWithin 2 g unitInterval)
          (hg.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one))‖} := by
  refine ⟨0, ?_⟩
  rintro r ⟨g, hg, rfl⟩
  positivity

/-- Nonnegativity $0 \le K_2(f, \delta)$ for $\delta \ge 0$. -/
theorem peetreK2Functional_nonneg (f : C(unitInterval, ℝ)) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ f.peetreK2Functional δ :=
  le_csInf (nonempty_peetreSet f δ) fun _ ⟨_, _, hr⟩ ↦ hr ▸ by positivity

/-- Monotonicity of $K_2(f, \cdot)$ on $[0, \infty)$. -/
theorem peetreK2Functional_mono (f : C(unitInterval, ℝ)) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (h : δ₁ ≤ δ₂) :
    f.peetreK2Functional δ₁ ≤ f.peetreK2Functional δ₂ := by
  refine le_csInf (nonempty_peetreSet f δ₂) ?_
  rintro r ⟨g, hg, rfl⟩
  refine (csInf_le (bddBelow_peetreSet f hδ₁) ⟨g, hg, rfl⟩).trans ?_
  gcongr

/-- Upper bound for `peetreK2Functional` from any globally $C^2$ test function $G : \mathbb{R} \to
\mathbb{R}$. -/
theorem peetreK2Functional_le_of_contDiff (f : C(unitInterval, ℝ)) {δ A B : ℝ}
    (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G)
    (hfG : ∀ x : unitInterval, |f x - G (x : ℝ)| ≤ A)
    (hG2 : ∀ x : unitInterval, |deriv (deriv G) (x : ℝ)| ≤ B) :
    f.peetreK2Functional δ ≤ A + δ * B := by
  have hu : UniqueDiffOn ℝ unitInterval := uniqueDiffOn_Icc zero_lt_one
  refine (csInf_le (bddBelow_peetreSet f hδ) ⟨G, hG.contDiffOn, rfl⟩).trans ?_
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hδ)
  · rw [ContinuousMap.norm_le _ hA]
    intro x
    simpa [Real.norm_eq_abs] using hfG x
  · rw [ContinuousMap.norm_le _ hB]
    intro x
    rw [restrictUnitInterval_apply, Real.norm_eq_abs,
      iteratedDerivWithin_eq_iteratedDeriv hu hG.contDiffAt x.property,
      iteratedDeriv_succ, iteratedDeriv_one]
    exact hG2 x

/-- Quadratic Taylor remainder bound on $C^2([0, 1])$: for every $g$ with
`ContDiffOn ℝ 2 g unitInterval` and all $x, t \in [0, 1]$, writing $Dg(x)$ for
`derivWithin g unitInterval x`,
$$|g(t) - g(x) - Dg(x)(t - x)| \le \|g''\|_{C([0, 1])} (t - x)^2.$$ -/
theorem abs_sub_taylor_one_le_secondDeriv_norm {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g unitInterval) (x t : unitInterval) :
    |g (t : ℝ) - g (x : ℝ) - derivWithin g unitInterval (x : ℝ) * ((t : ℝ) - (x : ℝ))| ≤
      ‖restrictUnitInterval (iteratedDerivWithin 2 g unitInterval)
        (hg.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one))‖ *
        ((t : ℝ) - (x : ℝ)) ^ 2 := by
  let hu : UniqueDiffOn ℝ unitInterval := uniqueDiffOn_Icc zero_lt_one
  let g₁ : ℝ → ℝ := derivWithin g unitInterval
  let g₂ : C(unitInterval, ℝ) := restrictUnitInterval (iteratedDerivWithin 2 g unitInterval)
    (hg.continuousOn_iteratedDerivWithin le_rfl hu)
  let I : Set ℝ := Set.uIcc (x : ℝ) (t : ℝ)
  have hI_conv : Convex ℝ I := convex_uIcc (x : ℝ) (t : ℝ)
  have hI_sub : I ⊆ unitInterval := Set.uIcc_subset_Icc x.property t.property
  have hg_diff : DifferentiableOn ℝ g unitInterval := hg.differentiableOn (by norm_num)
  have hg₁_diff : DifferentiableOn ℝ g₁ unitInterval := by
    have hd := hg.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hu
    rwa [iteratedDerivWithin_one] at hd
  have hg₁_lip : ∀ u ∈ I, |g₁ u - g₁ (x : ℝ)| ≤ ‖g₂‖ * |(t : ℝ) - (x : ℝ)| := by
    intro u hu_mem
    have hderiv₁ : ∀ v ∈ I, HasDerivWithinAt g₁ (derivWithin g₁ unitInterval v) I v :=
      fun v hv ↦ (hg₁_diff v (hI_sub hv)).hasDerivWithinAt.mono hI_sub
    have hbound₁ : ∀ v ∈ I, ‖derivWithin g₁ unitInterval v‖ ≤ ‖g₂‖ := by
      intro v hv
      have hid : derivWithin g₁ unitInterval v = iteratedDerivWithin 2 g unitInterval v := by
        dsimp [g₁]
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
      rw [hid]
      exact g₂.norm_coe_le_norm ⟨v, hI_sub hv⟩
    have hmvt₁ := hI_conv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv₁ hbound₁
      Set.left_mem_uIcc hu_mem
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt₁
    have hux : |u - (x : ℝ)| ≤ |(t : ℝ) - (x : ℝ)| := by
      rcases Set.mem_uIcc.mp hu_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    exact hmvt₁.trans (mul_le_mul_of_nonneg_left hux (norm_nonneg g₂))
  let φ : ℝ → ℝ := fun u ↦ g u - g (x : ℝ) - g₁ (x : ℝ) * (u - (x : ℝ))
  have hderiv_φ : ∀ u ∈ I, HasDerivWithinAt φ (g₁ u - g₁ (x : ℝ)) I u := by
    intro u hu_mem
    have hd1 : HasDerivWithinAt g (g₁ u) I u :=
      (hg_diff u (hI_sub hu_mem)).hasDerivWithinAt.mono hI_sub
    have hd2 : HasDerivWithinAt (fun u ↦ g (x : ℝ)) 0 I u := hasDerivWithinAt_const u I _
    have hd3 : HasDerivWithinAt (fun u ↦ g₁ (x : ℝ) * (u - (x : ℝ))) (g₁ (x : ℝ)) I u := by
      simpa using ((hasDerivWithinAt_id u I).sub_const (x : ℝ)).const_mul (g₁ (x : ℝ))
    exact (hd1.sub hd2).sub hd3 |>.congr_deriv (by ring)
  have hmvt_φ := hI_conv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_φ
    (fun u hu_mem ↦ by simpa [Real.norm_eq_abs] using hg₁_lip u hu_mem)
    Set.left_mem_uIcc Set.right_mem_uIcc
  have hφx : φ (x : ℝ) = 0 := by simp [φ]
  rw [hφx, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt_φ
  exact hmvt_φ.trans_eq (by rw [mul_assoc, ← sq, sq_abs])

end PeetreK2Functional

section HestenesAndSteklov

private noncomputable def clampUnit (f : C(unitInterval, ℝ)) (t : ℝ) : ℝ :=
  f (Set.projIcc 0 1 zero_le_one t)

private lemma continuous_clampUnit (f : C(unitInterval, ℝ)) : Continuous (clampUnit f) :=
  f.continuous.comp continuous_projIcc

private lemma clampUnit_of_le_zero (f : C(unitInterval, ℝ)) {t : ℝ} (ht : t ≤ 0) :
    clampUnit f t = f 0 := by
  simp [clampUnit, Set.projIcc_of_le_left zero_le_one ht]

private lemma clampUnit_of_one_le (f : C(unitInterval, ℝ)) {t : ℝ} (ht : 1 ≤ t) :
    clampUnit f t = f 1 := by
  simp [clampUnit, Set.projIcc_of_right_le zero_le_one ht]

private lemma clampUnit_of_mem (f : C(unitInterval, ℝ)) {t : ℝ} (ht : t ∈ unitInterval) :
    clampUnit f t = f ⟨t, ht⟩ := by
  simp [clampUnit, Set.projIcc_of_mem zero_le_one ht]

private noncomputable def hestenesExt (f : C(unitInterval, ℝ)) (t : ℝ) : ℝ :=
  clampUnit f t +
    3 * (clampUnit f (-t) - f 0) - 2 * (clampUnit f (-2 * t) - f 0) +
    3 * (clampUnit f (2 - t) - f 1) - 2 * (clampUnit f (3 - 2 * t) - f 1)

private lemma hestenesExt_def (f : C(unitInterval, ℝ)) (t : ℝ) :
    hestenesExt f t =
      clampUnit f t +
        3 * (clampUnit f (-t) - f 0) - 2 * (clampUnit f (-2 * t) - f 0) +
        3 * (clampUnit f (2 - t) - f 1) - 2 * (clampUnit f (3 - 2 * t) - f 1) := rfl

private lemma continuous_hestenesExt (f : C(unitInterval, ℝ)) : Continuous (hestenesExt f) := by
  unfold hestenesExt
  have hc := continuous_clampUnit f
  fun_prop

private lemma hestenesExt_of_mem (f : C(unitInterval, ℝ)) {t : ℝ} (ht : t ∈ unitInterval) :
    hestenesExt f t = f ⟨t, ht⟩ := by
  dsimp [hestenesExt]
  rw [clampUnit_of_mem f ht,
    clampUnit_of_le_zero f (by linarith [ht.1]),
    clampUnit_of_le_zero f (by linarith [ht.1]),
    clampUnit_of_one_le f (by linarith [ht.2]),
    clampUnit_of_one_le f (by linarith [ht.2])]
  ring

private lemma hestenesExt_of_neg (f : C(unitInterval, ℝ)) {t : ℝ}
    (ht0 : t ≤ 0) (ht_half : -1 / 2 ≤ t) :
    hestenesExt f t =
      3 * f ⟨-t, ⟨by linarith, by linarith⟩⟩ -
        2 * f ⟨-2 * t, ⟨by linarith, by linarith⟩⟩ := by
  dsimp [hestenesExt]
  rw [clampUnit_of_le_zero f ht0,
    clampUnit_of_mem f ⟨by linarith, by linarith⟩,
    clampUnit_of_mem f ⟨by linarith, by linarith⟩,
    clampUnit_of_one_le f (by linarith),
    clampUnit_of_one_le f (by linarith)]
  ring

private lemma clampUnit_reflect (f : C(unitInterval, ℝ)) (t : ℝ) :
    clampUnit (reflectUnitInterval f) t = clampUnit f (1 - t) := by
  rcases le_total t 0 with ht0 | ht0
  · rw [clampUnit_of_le_zero _ ht0, clampUnit_of_one_le f (by linarith), reflectUnitInterval_apply]
    congr 1; ext; simp
  · rcases le_total 1 t with ht1 | ht1
    · rw [clampUnit_of_one_le _ ht1, clampUnit_of_le_zero f (by linarith)]; simp
    · rw [clampUnit_of_mem _ ⟨ht0, ht1⟩, clampUnit_of_mem f ⟨by linarith, by linarith⟩]; rfl

private lemma hestenesExt_reflect (f : C(unitInterval, ℝ)) (t : ℝ) :
    hestenesExt (reflectUnitInterval f) t = hestenesExt f (1 - t) := by
  rw [hestenesExt_def, hestenesExt_def]
  simp only [clampUnit_reflect]
  have r0 : reflectUnitInterval f 0 = f 1 := by
    rw [reflectUnitInterval_apply]; congr 1; ext; simp
  have r1 : reflectUnitInterval f 1 = f 0 := by
    rw [reflectUnitInterval_apply]; congr 1; ext; simp
  rw [r0, r1, show 1 - -t = 2 - (1 - t) by ring,
    show 1 - -2 * t = 3 - 2 * (1 - t) by ring,
    show 1 - (2 - t) = -(1 - t) by ring,
    show 1 - (3 - 2 * t) = -2 * (1 - t) by ring]
  ring

private lemma abs_hestenesExt_secondDiff_left (f : C(unitInterval, ℝ))
    {x s h : ℝ} (hx0 : 0 ≤ x) (hxs : x < s) (hsh : s ≤ h) (hh4 : h ≤ 1 / 4) :
    |hestenesExt f (x + s) - 2 * hestenesExt f x + hestenesExt f (x - s)| ≤
      6 * f.secondModulusOfContinuity h := by
  let u : ℝ := x
  let v : ℝ := s - x
  have hu0 : 0 ≤ u := hx0
  have hv0 : 0 ≤ v := by dsimp [v]; linarith
  have huv : u + v = s := by dsimp [u, v]; ring
  have hs_pos : 0 ≤ s := by linarith
  have hx_mem : x ∈ unitInterval := ⟨hx0, by linarith⟩
  have hxs_mem : x + s ∈ unitInterval := ⟨by linarith, by linarith⟩
  rw [hestenesExt_of_mem f hxs_mem, hestenesExt_of_mem f hx_mem,
    hestenesExt_of_neg f (by linarith) (by linarith)]
  have m0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have mu : u ∈ unitInterval := hx_mem
  have m2u : 2 * u ∈ unitInterval := ⟨by linarith, by linarith⟩
  have mv : v ∈ unitInterval := ⟨hv0, by linarith⟩
  have m2v : 2 * v ∈ unitInterval := ⟨by linarith, by linarith⟩
  have muv : u + v ∈ unitInterval := ⟨by linarith, by linarith⟩
  have m2u2v : 2 * u + 2 * v ∈ unitInterval := ⟨by linarith, by linarith⟩
  have m2uv : 2 * u + v ∈ unitInterval := ⟨by linarith, by linarith⟩
  have d0 := f.abs_secondDiff_le_secondModulusOfContinuity hu0 (by linarith : u ≤ h) m0
    (by simpa using mu) (by simpa using m2u)
  have d1 := f.abs_secondDiff_le_secondModulusOfContinuity hv0 (by linarith : v ≤ h) m0
    (by simpa using mv) (by simpa using m2v)
  have d2 := f.abs_secondDiff_le_secondModulusOfContinuity hs_pos hsh m0
    (by simpa [huv] using muv) (by convert m2u2v using 1; linarith)
  have d3 := f.abs_secondDiff_le_secondModulusOfContinuity hu0 (by linarith : u ≤ h) mv
    (by convert muv using 1; ring) (by convert m2uv using 1; ring)
  have d4 := f.abs_secondDiff_le_secondModulusOfContinuity hv0 (by linarith : v ≤ h) m2u
    m2uv m2u2v
  have eq_x_s : (⟨x + s, hxs_mem⟩ : unitInterval) = ⟨2 * u + v, m2uv⟩ :=
    Subtype.ext (by dsimp [u, v]; ring)
  have eq_neg : (⟨-(x - s), ⟨by linarith, by linarith⟩⟩ : unitInterval) = ⟨v, mv⟩ :=
    Subtype.ext (by dsimp [v]; ring)
  have eq_neg2 : (⟨-2 * (x - s), ⟨by linarith, by linarith⟩⟩ : unitInterval) = ⟨2 * v, m2v⟩ :=
    Subtype.ext (by dsimp [v]; ring)
  rw [eq_x_s, eq_neg, eq_neg2]
  rw [show (⟨0 + u, by simpa using mu⟩ : unitInterval) = ⟨x, hx_mem⟩ from Subtype.ext (by simp [u]),
    show (⟨0 + 2 * u, by simpa using m2u⟩ : unitInterval) = ⟨2 * u, m2u⟩ from Subtype.ext (by ring)]
    at d0
  rw [show (⟨0 + v, by simpa using mv⟩ : unitInterval) = ⟨v, mv⟩ from Subtype.ext (by ring),
    show (⟨0 + 2 * v, by simpa using m2v⟩ : unitInterval) = ⟨2 * v, m2v⟩ from Subtype.ext (by ring)]
    at d1
  rw [show (⟨0 + s, by simpa [huv] using muv⟩ : unitInterval) = ⟨u + v, muv⟩ from
      Subtype.ext (by linarith),
    show (⟨0 + 2 * s, by convert m2u2v using 1; linarith⟩ : unitInterval) = ⟨2 * u + 2 * v, m2u2v⟩
      from Subtype.ext (by linarith)] at d2
  rw [show (⟨v + u, by convert muv using 1; ring⟩ : unitInterval) = ⟨u + v, muv⟩ from
      Subtype.ext (by ring),
    show (⟨v + 2 * u, by convert m2uv using 1; ring⟩ : unitInterval) = ⟨2 * u + v, m2uv⟩ from
      Subtype.ext (by ring)] at d3
  set A0 := f ⟨2 * u, m2u⟩ - 2 * f ⟨x, hx_mem⟩ + f ⟨0, m0⟩
  set A1 := f ⟨2 * v, m2v⟩ - 2 * f ⟨v, mv⟩ + f ⟨0, m0⟩
  set A2 := f ⟨2 * u + 2 * v, m2u2v⟩ - 2 * f ⟨u + v, muv⟩ + f ⟨0, m0⟩
  set A3 := f ⟨2 * u + v, m2uv⟩ - 2 * f ⟨u + v, muv⟩ + f ⟨v, mv⟩
  set A4 := f ⟨2 * u + 2 * v, m2u2v⟩ - 2 * f ⟨2 * u + v, m2uv⟩ + f ⟨2 * u, m2u⟩
  have hid : f ⟨2 * u + v, m2uv⟩ - 2 * f ⟨x, hx_mem⟩ + (3 * f ⟨v, mv⟩ - 2 * f ⟨2 * v, m2v⟩) =
      A0 - 2 * A1 + A2 - A3 - A4 := by simp only [A0, A1, A2, A3, A4]; ring
  rw [hid]
  have t1 := abs_sub_le_add_abs (A0 - 2 * A1 + A2 - A3) A4
  have t2 := abs_sub_le_add_abs (A0 - 2 * A1 + A2) A3
  have t3 := abs_add_le (A0 - 2 * A1) A2
  have t4 := abs_sub_le_add_abs A0 (2 * A1)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at t4
  linarith

private lemma abs_hestenesExt_secondDiff_le (f : C(unitInterval, ℝ))
    {x s h : ℝ} (hx : x ∈ unitInterval) (hs : |s| ≤ h) (hh4 : h ≤ 1 / 4) :
    |hestenesExt f (x + s) - 2 * hestenesExt f x + hestenesExt f (x - s)| ≤
      6 * f.secondModulusOfContinuity h := by
  let σ : ℝ := |s|
  have hσ0 : 0 ≤ σ := abs_nonneg s
  have hsym : hestenesExt f (x + s) - 2 * hestenesExt f x + hestenesExt f (x - s) =
      hestenesExt f (x + σ) - 2 * hestenesExt f x + hestenesExt f (x - σ) := by
    dsimp [σ]
    rcases le_or_gt 0 s with hs0 | hsn
    · rw [abs_of_nonneg hs0]
    · rw [abs_of_neg hsn]; ring_nf
  rw [hsym]
  by_cases hleft : x < σ
  · exact abs_hestenesExt_secondDiff_left f hx.1 hleft hs hh4
  · by_cases hright : 1 < x + σ
    · have href := abs_hestenesExt_secondDiff_left (reflectUnitInterval f)
        (sub_nonneg.mpr hx.2) (by linarith : 1 - x < σ) hs hh4
      rw [secondModulusOfContinuity_reflect] at href
      simp only [hestenesExt_reflect] at href
      rw [show 1 - (1 - x + σ) = x - σ by ring, show 1 - (1 - x) = x by ring,
        show 1 - (1 - x - σ) = x + σ by ring,
        show hestenesExt f (x - σ) - 2 * hestenesExt f x + hestenesExt f (x + σ) =
          hestenesExt f (x + σ) - 2 * hestenesExt f x + hestenesExt f (x - σ) by ring] at href
      exact href
    · have hsub_mem : x - σ ∈ unitInterval := ⟨by linarith, by linarith [hx.2]⟩
      have hadd_mem : x + σ ∈ unitInterval := ⟨by linarith [hx.1], not_lt.mp hright⟩
      rw [hestenesExt_of_mem f hadd_mem, hestenesExt_of_mem f hx, hestenesExt_of_mem f hsub_mem]
      have hb := f.abs_centeredSecondDiff_le_secondModulusOfContinuity hσ0 hs hsub_mem hx hadd_mem
      have hnn := f.secondModulusOfContinuity_nonneg h
      linarith

private lemma abs_hestenesExt_secondDiff_self_le (f : C(unitInterval, ℝ))
    {h : ℝ} (hh : 0 < h) (hh4 : h ≤ 1 / 4) (x : unitInterval) :
    |hestenesExt f ((x : ℝ) + h) - 2 * hestenesExt f (x : ℝ) + hestenesExt f ((x : ℝ) - h)| ≤
      6 * f.secondModulusOfContinuity h :=
  abs_hestenesExt_secondDiff_le f x.property (abs_of_pos hh).le hh4

private noncomputable def steklov1 (φ : ℝ → ℝ) (h x : ℝ) : ℝ :=
  (1 / h) * ∫ u in (x - h / 2)..(x + h / 2), φ u

private lemma hasDerivAt_comp_add_const {g : ℝ → ℝ} {g' x c : ℝ}
    (hg : HasDerivAt g g' (x + c)) :
    HasDerivAt (fun y ↦ g (y + c)) g' x :=
  (hg.scomp x ((hasDerivAt_id' (x := x)).add_const c)).congr_deriv (one_smul ℝ g')

private lemma hasDerivAt_comp_sub_const {g : ℝ → ℝ} {g' x c : ℝ}
    (hg : HasDerivAt g g' (x - c)) :
    HasDerivAt (fun y ↦ g (y - c)) g' x :=
  (hg.scomp x ((hasDerivAt_id' (x := x)).sub_const c)).congr_deriv (one_smul ℝ g')

private lemma hasDerivAt_steklov1 {φ : ℝ → ℝ} (hφ : Continuous φ) (h x : ℝ) :
    HasDerivAt (steklov1 φ h) ((φ (x + h / 2) - φ (x - h / 2)) / h) x := by
  have heq : steklov1 φ h =
      fun y ↦ (1 / h) * ((∫ u in (0 : ℝ)..(y + h / 2), φ u) -
        ∫ u in (0 : ℝ)..(y - h / 2), φ u) := by
    ext y; dsimp [steklov1]; congr 1
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable (μ := MeasureTheory.volume) 0 (y - h / 2))
      (hφ.intervalIntegrable (μ := MeasureTheory.volume) (y - h / 2) (y + h / 2))
    linarith
  rw [heq]
  have hd_add : HasDerivAt (fun y ↦ ∫ u in (0 : ℝ)..(y + h / 2), φ u) (φ (x + h / 2)) x :=
    hasDerivAt_comp_add_const (hφ.integral_hasStrictDerivAt 0 (x + h / 2)).hasDerivAt
  have hd_sub : HasDerivAt (fun y ↦ ∫ u in (0 : ℝ)..(y - h / 2), φ u) (φ (x - h / 2)) x :=
    hasDerivAt_comp_sub_const (hφ.integral_hasStrictDerivAt 0 (x - h / 2)).hasDerivAt
  exact ((hd_add.sub hd_sub).const_mul (1 / h)).congr_deriv (by ring)

private lemma contDiff_one_steklov1 {φ : ℝ → ℝ} (hφ : Continuous φ) (h : ℝ) :
    ContDiff ℝ 1 (steklov1 φ h) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_steklov1 hφ h x).differentiableAt, ?_⟩
  rw [funext fun x ↦ (hasDerivAt_steklov1 hφ h x).deriv]
  fun_prop

private lemma steklov1_eq_centered {φ : ℝ → ℝ} {h : ℝ} (x : ℝ) :
    steklov1 φ h x = (1 / h) * ∫ y in (-h / 2)..(h / 2), φ (x + y) := by
  dsimp [steklov1]; congr 1
  have hshift := intervalIntegral.integral_comp_add_right (fun u ↦ φ u) x
    (a := -h / 2) (b := h / 2)
  rw [show -h / 2 + x = x - h / 2 by ring, show h / 2 + x = x + h / 2 by ring] at hshift
  exact hshift.symm.trans (intervalIntegral.integral_congr fun y _ ↦ by rw [add_comm])

private lemma contDiff_two_steklov2 {φ : ℝ → ℝ} (hφ : Continuous φ) {h : ℝ} (hh : 0 < h) :
    ContDiff ℝ 2 (steklov1 (steklov1 φ h) h) ∧
      ∀ x : ℝ, deriv (deriv (steklov1 (steklov1 φ h) h)) x =
        (φ (x + h) - 2 * φ x + φ (x - h)) / h ^ 2 := by
  let ψ := steklov1 φ h
  have hψ_cont : Continuous ψ := (contDiff_one_steklov1 hφ h).continuous
  have hd1 : deriv (steklov1 ψ h) = fun x ↦ (ψ (x + h / 2) - ψ (x - h / 2)) / h :=
    funext fun x ↦ (hasDerivAt_steklov1 hψ_cont h x).deriv
  have hd2_at : ∀ x : ℝ, HasDerivAt (deriv (steklov1 ψ h))
      ((φ (x + h) - 2 * φ x + φ (x - h)) / h ^ 2) x := by
    intro x; rw [hd1]
    have h_plus : HasDerivAt (fun y ↦ ψ (y + h / 2)) ((φ (x + h) - φ x) / h) x :=
      (hasDerivAt_comp_add_const (hasDerivAt_steklov1 hφ h (x + h / 2))).congr_deriv (by
        rw [show x + h / 2 + h / 2 = x + h by ring, show x + h / 2 - h / 2 = x by ring])
    have h_minus : HasDerivAt (fun y ↦ ψ (y - h / 2)) ((φ x - φ (x - h)) / h) x :=
      (hasDerivAt_comp_sub_const (hasDerivAt_steklov1 hφ h (x - h / 2))).congr_deriv (by
        rw [show x - h / 2 + h / 2 = x by ring, show x - h / 2 - h / 2 = x - h by ring])
    exact ((h_plus.sub h_minus).div_const h).congr_deriv (by field_simp [hh.ne']; ring)
  have hd2_eq : deriv (deriv (steklov1 ψ h)) =
      fun x ↦ (φ (x + h) - 2 * φ x + φ (x - h)) / h ^ 2 :=
    funext fun x ↦ (hd2_at x).deriv
  refine ⟨?_, fun x ↦ congrFun hd2_eq x⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv (n := 1)]
  refine ⟨fun x ↦ (hasDerivAt_steklov1 hψ_cont h x).differentiableAt, by simp, ?_⟩
  rw [contDiff_one_iff_deriv]
  exact ⟨fun x ↦ (hd2_at x).differentiableAt, by rw [hd2_eq]; fun_prop⟩

private lemma abs_steklov2_hestenesExt_sub_le (f : C(unitInterval, ℝ))
    {h : ℝ} (hh : 0 < h) (hh4 : h ≤ 1 / 4) (x : unitInterval) :
    |f x - steklov1 (steklov1 (hestenesExt f) h) h (x : ℝ)| ≤
      3 * f.secondModulusOfContinuity h := by
  let F := hestenesExt f
  have hF : Continuous F := continuous_hestenesExt f
  have hFx : F (x : ℝ) = f x := hestenesExt_of_mem f x.property
  let a : ℝ := h / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hlen : |a - (-a)| = h := by
    rw [sub_neg_eq_add, abs_of_pos (by linarith)]; dsimp [a]; ring
  have hsym_int : ∀ (g : ℝ → ℝ), Continuous g →
      (∫ u in (-a)..a, g u) = (1 / 2) * ∫ u in (-a)..a, (g u + g (-u)) := by
    intro g hg
    have hneg : (∫ u in (-a)..a, g (-u)) = ∫ u in (-a)..a, g u := by
      simp [intervalIntegral.integral_comp_neg]
    have hg_neg : Continuous (fun u ↦ g (-u)) := hg.comp continuous_neg
    have hadd := intervalIntegral.integral_add
      (hg.intervalIntegrable (μ := MeasureTheory.volume) (-a) a)
      (hg_neg.intervalIntegrable (μ := MeasureTheory.volume) (-a) a)
    change (∫ u in (-a)..a, (g u + g (-u))) = _ at hadd
    rw [hadd, hneg]
    ring
  have hna : -h / 2 = -a := by dsimp [a]; ring
  let ψ : ℝ → ℝ := fun y ↦ steklov1 F h ((x : ℝ) + y)
  have hψ_cont : Continuous ψ := (contDiff_one_steklov1 hF h).continuous.comp (by fun_prop)
  have houter : steklov1 (steklov1 F h) h (x : ℝ) =
      (1 / (2 * h)) * ∫ y in (-a)..a, (ψ y + ψ (-y)) := by
    rw [steklov1_eq_centered, hna, show h / 2 = a from rfl, hsym_int ψ hψ_cont]
    ring
  have hconst_int : (∫ _ in (-a)..a, 2 * F (x : ℝ)) = h * (2 * F (x : ℝ)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [a]; ring
  have hdiff_eq : steklov1 (steklov1 F h) h (x : ℝ) - F (x : ℝ) =
      (1 / (2 * h)) * ∫ y in (-a)..a, (ψ y + ψ (-y) - 2 * F (x : ℝ)) := by
    have hψ_sum : Continuous (fun y ↦ ψ y + ψ (-y)) := by fun_prop
    have hsub := intervalIntegral.integral_sub
      (hψ_sum.intervalIntegrable (μ := MeasureTheory.volume) (-a) a)
      ((continuous_const (y := 2 * F (x : ℝ))).intervalIntegrable
        (μ := MeasureTheory.volume) (-a) a)
    change (∫ y in (-a)..a, (ψ y + ψ (-y) - 2 * F (x : ℝ))) = _ at hsub
    rw [hsub, hconst_int, houter]
    field_simp [hh.ne']
  rw [abs_sub_comm, ← hFx, hdiff_eq, abs_mul, abs_of_pos (by positivity)]
  have hinner_le : ∀ y ∈ Set.uIoc (-a) a,
      ‖ψ y + ψ (-y) - 2 * F (x : ℝ)‖ ≤ 6 * f.secondModulusOfContinuity h := by
    intro y hy
    rw [Set.uIoc_of_le (by linarith)] at hy
    have hsum_y : ψ y + ψ (-y) - 2 * F (x : ℝ) =
        (1 / h) * ∫ z in (-a)..a,
          (F ((x : ℝ) + (y + z)) - 2 * F (x : ℝ) + F ((x : ℝ) - (y + z))) := by
      dsimp [ψ]
      rw [steklov1_eq_centered, steklov1_eq_centered, hna, show h / 2 = a from rfl]
      have hneg_z : (∫ z in (-a)..a, F ((x : ℝ) + -y + z)) =
          ∫ z in (-a)..a, F ((x : ℝ) - (y + z)) := by
        have h1 := intervalIntegral.integral_comp_neg (f := fun z ↦ F ((x : ℝ) + -y + z))
          (a := -a) (b := a)
        rw [neg_neg] at h1; rw [← h1]
        exact intervalIntegral.integral_congr fun z _ ↦ by congr 1; ring
      have hc_p : Continuous (fun z ↦ F ((x : ℝ) + (y + z))) := by fun_prop
      have hc_m : Continuous (fun z ↦ F ((x : ℝ) - (y + z))) := by fun_prop
      have h1 := intervalIntegral.integral_sub
        (hc_p.intervalIntegrable (μ := MeasureTheory.volume) (-a) a)
        (continuous_const (y := 2 * F (x : ℝ)).intervalIntegrable
          (μ := MeasureTheory.volume) (-a) a)
      change (∫ z in (-a)..a, (F ((x : ℝ) + (y + z)) - 2 * F (x : ℝ))) = _ at h1
      have hc_pm : Continuous (fun z ↦ F ((x : ℝ) + (y + z)) - 2 * F (x : ℝ)) := by fun_prop
      have h2 := intervalIntegral.integral_add
        (hc_pm.intervalIntegrable (μ := MeasureTheory.volume) (-a) a)
        (hc_m.intervalIntegrable (μ := MeasureTheory.volume) (-a) a)
      change (∫ z in (-a)..a, (F ((x : ℝ) + (y + z)) - 2 * F (x : ℝ) +
        F ((x : ℝ) - (y + z)))) = _ at h2
      have hpos_z : (∫ z in (-a)..a, F ((x : ℝ) + y + z)) =
          ∫ z in (-a)..a, F ((x : ℝ) + (y + z)) :=
        intervalIntegral.integral_congr fun z _ ↦ by rw [add_assoc]
      rw [h2, h1, hpos_z, hneg_z, hconst_int]
      field_simp [hh.ne']
      ring
    rw [hsum_y, norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hz_bound : ∀ z ∈ Set.uIoc (-a) a,
        ‖F ((x : ℝ) + (y + z)) - 2 * F (x : ℝ) + F ((x : ℝ) - (y + z))‖ ≤
          6 * f.secondModulusOfContinuity h := by
      intro z hz
      rw [Set.uIoc_of_le (by linarith)] at hz
      rw [Real.norm_eq_abs]
      have hyz : |y + z| ≤ h := by
        rw [abs_le]; dsimp [a] at hy hz
        exact ⟨by linarith [hy.1, hz.1], by linarith [hy.2, hz.2]⟩
      exact abs_hestenesExt_secondDiff_le f x.property hyz hh4
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hz_bound
    rw [hlen] at hint
    calc
      1 / h * ‖∫ z in (-a)..a,
          (F ((x : ℝ) + (y + z)) - 2 * F (x : ℝ) + F ((x : ℝ) - (y + z)))‖
        ≤ 1 / h * (6 * f.secondModulusOfContinuity h * h) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = 6 * f.secondModulusOfContinuity h := by field_simp [hh.ne']
  have houter_le := intervalIntegral.norm_integral_le_of_norm_le_const hinner_le
  rw [hlen, Real.norm_eq_abs] at houter_le
  calc
    1 / (2 * h) * |∫ y in (-a)..a, (ψ y + ψ (-y) - 2 * F (x : ℝ))|
      ≤ 1 / (2 * h) * (6 * f.secondModulusOfContinuity h * h) :=
        mul_le_mul_of_nonneg_left houter_le (by positivity)
    _ = 3 * f.secondModulusOfContinuity h := by field_simp [hh.ne']; ring

private lemma norm_sub_chord_le_secondModulus (f : C(unitInterval, ℝ)) :
    ∀ x : unitInterval,
      |f x - ((1 - (x : ℝ)) * f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ +
        (x : ℝ) * f ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩)| ≤
        f.secondModulusOfContinuity (1 / 2) := by
  let f₀ : ℝ := f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let f₁ : ℝ := f ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  let L : C(unitInterval, ℝ) := ⟨fun t ↦ f₀ + (f₁ - f₀) * (t : ℝ), by fun_prop⟩
  let g : C(unitInterval, ℝ) := f - L
  have hg0 : g ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 := by simp [g, L, f₀]
  have hg1 : g ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 0 := by simp [g, L, f₀, f₁]
  have hmod : g.secondModulusOfContinuity (1 / 2) = f.secondModulusOfContinuity (1 / 2) :=
    secondModulusOfContinuity_sub_affine f f₀ (f₁ - f₀) (1 / 2)
  obtain ⟨x₀, _, hx₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_norm.comp g.continuous).continuousOn
  have hmax : ‖g x₀‖ = ‖g‖ := by
    refine le_antisymm (g.norm_coe_le_norm x₀) ?_
    rw [ContinuousMap.norm_le _ (norm_nonneg (g x₀))]
    exact fun y ↦ hx₀_max (Set.mem_univ y)
  have hnorm_le : ‖g‖ ≤ f.secondModulusOfContinuity (1 / 2) := by
    rw [← hmax, Real.norm_eq_abs, ← hmod]
    rcases le_or_gt (x₀ : ℝ) (1 / 2) with hle | hgt
    · have hx2 : (0 : ℝ) + 2 * (x₀ : ℝ) ∈ unitInterval := ⟨by linarith [x₀.property.1], by linarith⟩
      have hx1 : (0 : ℝ) + (x₀ : ℝ) ∈ unitInterval := by simp
      have hb := g.abs_secondDiff_le_secondModulusOfContinuity x₀.property.1 hle
        (Set.left_mem_Icc.mpr zero_le_one) hx1 hx2
      rw [show (⟨0 + (x₀ : ℝ), hx1⟩ : unitInterval) = x₀ from Subtype.ext (by ring),
        hg0, add_zero, abs_sub_comm] at hb
      have h2x : |g ⟨0 + 2 * (x₀ : ℝ), hx2⟩| ≤ |g x₀| := by
        simpa [Real.norm_eq_abs] using hx₀_max (Set.mem_univ _)
      have htri := abs_sub_abs_le_abs_sub (2 * g x₀) (g ⟨0 + 2 * (x₀ : ℝ), hx2⟩)
      rw [abs_mul, abs_of_nonneg zero_le_two] at htri
      linarith
    · let u : ℝ := 1 - (x₀ : ℝ)
      have hu0 : 0 ≤ u := sub_nonneg.mpr x₀.property.2
      have hu_le : u ≤ 1 / 2 := by dsimp [u]; linarith
      have hy0 : 1 - 2 * u ∈ unitInterval := ⟨by linarith, by linarith⟩
      have hy1 : (1 - 2 * u) + u ∈ unitInterval := ⟨by linarith, by linarith⟩
      have hy2 : (1 - 2 * u) + 2 * u ∈ unitInterval := ⟨by linarith, by linarith⟩
      have hb0 := g.abs_secondDiff_le_secondModulusOfContinuity hu0 hu_le hy0 hy1 hy2
      rw [show (⟨(1 - 2 * u) + u, hy1⟩ : unitInterval) = x₀ from Subtype.ext (by dsimp [u]; ring),
        show (⟨(1 - 2 * u) + 2 * u, hy2⟩ : unitInterval) =
          ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ from Subtype.ext (by ring), hg1] at hb0
      have hb : |2 * g x₀ - g ⟨1 - 2 * u, hy0⟩| ≤ g.secondModulusOfContinuity (1 / 2) := by
        refine (le_of_eq ?_).trans hb0
        rw [← abs_neg]; congr 1; ring
      have h2u : |g ⟨1 - 2 * u, hy0⟩| ≤ |g x₀| := by
        simpa [Real.norm_eq_abs] using hx₀_max (Set.mem_univ _)
      have htri := abs_sub_abs_le_abs_sub (2 * g x₀) (g ⟨1 - 2 * u, hy0⟩)
      rw [abs_mul, abs_of_nonneg zero_le_two] at htri
      linarith
  intro x
  have hx_le : |g x| ≤ ‖g‖ := by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x
  have hgx : g x = f x - ((1 - (x : ℝ)) * f₀ + (x : ℝ) * f₁) := by
    simp only [g, L, sub_apply, ContinuousMap.coe_mk]; ring
  rw [← hgx]
  exact hx_le.trans hnorm_le

/-- Vanishing $K_2(f, 0) = 0$ (reflecting density of $C^2([0, 1])$ in $C([0, 1], \mathbb{R})$). -/
@[simp, grind =]
theorem peetreK2Functional_zero (f : C(unitInterval, ℝ)) : f.peetreK2Functional 0 = 0 := by
  refine le_antisymm ?_ (f.peetreK2Functional_nonneg le_rfl)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have htend := f.tendsto_secondModulusOfContinuity_zero
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhds_nhds.mp htend (ε / 3) (by positivity)
  let h : ℝ := min (1 / 4) (η / 2)
  have hh_pos : 0 < h := lt_min (by norm_num) (by positivity)
  have hh4 : h ≤ 1 / 4 := min_le_left _ _
  have hh_lt : dist h 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
    exact (min_le_right _ _).trans_lt (by linarith)
  have hmod_lt : f.secondModulusOfContinuity h < ε / 3 := by
    have hb := hη hh_lt
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (f.secondModulusOfContinuity_nonneg h)] at hb
  obtain ⟨hC2, hd2⟩ := contDiff_two_steklov2 (continuous_hestenesExt f) hh_pos
  have hb_k2 := f.peetreK2Functional_le_of_contDiff
    (A := 3 * f.secondModulusOfContinuity h)
    (B := 6 * f.secondModulusOfContinuity h / h ^ 2) le_rfl
    (mul_nonneg (by norm_num) (f.secondModulusOfContinuity_nonneg h))
    (div_nonneg (mul_nonneg (by norm_num) (f.secondModulusOfContinuity_nonneg h)) (sq_nonneg h))
    hC2
    (fun x ↦ abs_steklov2_hestenesExt_sub_le f hh_pos hh4 x)
    (fun x ↦ by
      rw [hd2 (x : ℝ), abs_div, abs_of_pos (sq_pos_of_pos hh_pos)]
      exact div_le_div_of_nonneg_right
        (abs_hestenesExt_secondDiff_self_le f hh_pos hh4 x) (sq_nonneg h))
  linarith

/-- DeVore–Lorentz upper bound relating Peetre's $K_2$-functional to the second-order modulus of
continuity on `C(unitInterval, ℝ)`: for every $f \in C([0, 1], \mathbb{R})$ and $\delta \ge 0$,
$$K_2(f, \delta) \le 27 \, \omega_2(f, \sqrt{\delta}).$$ -/
theorem peetreK2Functional_le_twentySeven_mul_secondModulus
    (f : C(unitInterval, ℝ)) {δ : ℝ} (hδ : 0 ≤ δ) :
    f.peetreK2Functional δ ≤ 27 * f.secondModulusOfContinuity (Real.sqrt δ) := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · simp
  · let r : ℝ := Real.sqrt δ
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hδ_pos
    have hr_sq : r ^ 2 = δ := Real.sq_sqrt hδ
    by_cases hr4 : r ≤ 1 / 4
    · obtain ⟨hC2, hd2⟩ := contDiff_two_steklov2 (continuous_hestenesExt f) hr_pos
      have hb := f.peetreK2Functional_le_of_contDiff
        (A := 3 * f.secondModulusOfContinuity r)
        (B := 6 * f.secondModulusOfContinuity r / r ^ 2) hδ
        (mul_nonneg (by norm_num) (f.secondModulusOfContinuity_nonneg r))
        (div_nonneg (mul_nonneg (by norm_num) (f.secondModulusOfContinuity_nonneg r))
          (sq_nonneg r))
        hC2
        (fun x ↦ abs_steklov2_hestenesExt_sub_le f hr_pos hr4 x)
        (fun x ↦ by
          rw [hd2 (x : ℝ), abs_div, abs_of_pos (sq_pos_of_pos hr_pos)]
          exact div_le_div_of_nonneg_right
            (abs_hestenesExt_secondDiff_self_le f hr_pos hr4 x)
            (sq_nonneg r))
      have hsimp : 3 * f.secondModulusOfContinuity r +
          δ * (6 * f.secondModulusOfContinuity r / r ^ 2) =
          9 * f.secondModulusOfContinuity r := by
        rw [hr_sq]; field_simp [hδ_pos.ne']; ring
      rw [hsimp] at hb
      have hnn := f.secondModulusOfContinuity_nonneg r
      linarith
    · by_cases hr2 : r ≤ 1 / 2
      · have hδ_le : δ ≤ 1 / 4 := by nlinarith [hr_sq, hr_pos]
        have h4_pos : (0 : ℝ) < 1 / 4 := by norm_num
        obtain ⟨hC2, hd2⟩ := contDiff_two_steklov2 (continuous_hestenesExt f) h4_pos
        have hb := f.peetreK2Functional_le_of_contDiff
          (A := 3 * f.secondModulusOfContinuity (1 / 4))
          (B := 6 * f.secondModulusOfContinuity (1 / 4) / (1 / 4) ^ 2) hδ
          (mul_nonneg (by norm_num) (f.secondModulusOfContinuity_nonneg (1 / 4)))
          (div_nonneg (mul_nonneg (by norm_num) (f.secondModulusOfContinuity_nonneg (1 / 4)))
            (by positivity))
          hC2
          (fun x ↦ abs_steklov2_hestenesExt_sub_le f h4_pos le_rfl x)
          (fun x ↦ by
            rw [hd2 (x : ℝ), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < (1 / 4) ^ 2)]
            exact div_le_div_of_nonneg_right
              (abs_hestenesExt_secondDiff_self_le f h4_pos le_rfl x)
              (by norm_num))
        have hmono := f.secondModulusOfContinuity_mono (not_le.mp hr4).le
        have hnn := f.secondModulusOfContinuity_nonneg (1 / 4)
        have hdiv : 6 * f.secondModulusOfContinuity (1 / 4) / (1 / 4) ^ 2 =
            96 * f.secondModulusOfContinuity (1 / 4) := by ring
        rw [hdiv] at hb
        have hstep : 3 * f.secondModulusOfContinuity (1 / 4) +
            δ * (96 * f.secondModulusOfContinuity (1 / 4)) ≤
            27 * f.secondModulusOfContinuity (1 / 4) := by nlinarith
        linarith
      · let f₀ : ℝ := f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
        let f₁ : ℝ := f ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
        let G : ℝ → ℝ := fun t ↦ (1 - t) * f₀ + t * f₁
        have hdG_at : ∀ t : ℝ, HasDerivAt G (f₁ - f₀) t := fun t ↦
          (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const f₀ |>.add
            ((hasDerivAt_id t).mul_const f₁)).congr_deriv (by ring)
        have hdG : deriv G = fun _ ↦ f₁ - f₀ := funext fun t ↦ (hdG_at t).deriv
        have hG : ContDiff ℝ 2 G := by
          rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv (n := 1)]
          refine ⟨fun t ↦ (hdG_at t).differentiableAt, by simp, ?_⟩
          rw [hdG]
          exact contDiff_const
        have hd2G : ∀ x : unitInterval, |deriv (deriv G) (x : ℝ)| ≤ 0 := by
          intro x; rw [hdG, deriv_const, abs_zero]
        have hb := f.peetreK2Functional_le_of_contDiff hδ
          (f.secondModulusOfContinuity_nonneg (1 / 2)) le_rfl hG
          (norm_sub_chord_le_secondModulus f) hd2G
        have hmono := f.secondModulusOfContinuity_mono (not_le.mp hr2).le
        have hnn := f.secondModulusOfContinuity_nonneg r
        linarith

end HestenesAndSteklov

end ContinuousMap
end
