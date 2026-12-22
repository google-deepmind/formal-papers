module

public import PaperLib.Analysis.PDE.NonlocalPropagation.CauchyExistence
public import PaperLib.Analysis.PDE.NonlocalPropagation.HairTrigger

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Rat.Denumerable
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Antitone Traveling-Wave Regularity, Helly Selection, and Limit Passage

Regularity and compactness tools for antitone $(1 \to 0)$ traveling-wave viscosity solutions of
one-dimensional nonlocal monostable reaction-dispersal equations
$\partial_t u - \mathcal{D}_J[u] - \tilde{f}(u) = 0$
associated with an arbitrary symmetric nonnegative Lévy kernel $J \colon \mathbb{R} \to [0, \infty)$
and a reaction $f$ continuous (or Lipschitz) on $[0, 1]$.

## Main declarations

* `NonlocalPropagation.leftLimFun`, `NonlocalPropagation.rightLimFun`: one-sided limit envelopes
  $\varphi^*(z) = \inf_{y < z} \varphi(y)$ and $\varphi_*(z) = \sup_{y > z} \varphi(y)$ of a real
  function $\varphi$, which are respectively upper semicontinuous (left-continuous) and lower
  semicontinuous (right-continuous) whenever $\varphi$ is antitone and $[0, 1]$-valued.
* `NonlocalPropagation.continuous_of_antitone_subsol_travelingWave`: every antitone $[0, 1]$-valued
  profile $\varphi$ whose left-continuous envelope $(t, x) \mapsto \varphi^*(x - c t)$ is a
  viscosity subsolution at strictly positive speed $c > 0$ is automatically continuous on
  $\mathbb{R}$.
* `NonlocalPropagation.exists_antitone_helly_limit`: Helly selection principle for sequences of
  antitone $[0, 1]$-valued functions on $\mathbb{R}$, extracting a subsequence with uniform
  one-sided neighborhood bounds relative to $\varphi^*$ and $\varphi_*$.
* `NonlocalPropagation.isGlobalNonlocalViscositySol_travelingWave_of_halfRelaxed_sandwich`: passes
  a family of viscosity sub- and supersolutions sandwiched between $\varphi_*(x - c t)$ and
  $\varphi^*(x - c t)$ to a continuous global traveling-wave viscosity solution with limits
  $\varphi(-\infty) = 1$ and $\varphi(+\infty) = 0$.

## References

* Emeric Bouin, Jérôme Coville, Xi Zhang, *Acceleration or finite speed propagation in
  integro-differential equations with logarithmic Allee effect*, arXiv:2412.06505 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace NonlocalPropagation

open Filter _root_.MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### One-sided limit envelopes of antitone profiles -/

/-- Left-limit envelope $\varphi^*(z) = \inf\{\varphi(y) \mid y < z\}$ of a profile
$\varphi \colon \mathbb{R} \to \mathbb{R}$. For an antitone $[0, 1]$-valued function, this is the
left-continuous upper semicontinuous envelope of $\varphi$. -/
def leftLimFun (φ : ℝ → ℝ) (z : ℝ) : ℝ :=
  sInf (φ '' Set.Iio z)

theorem leftLimFun_def (φ : ℝ → ℝ) (z : ℝ) :
    leftLimFun φ z = sInf (φ '' Set.Iio z) := by rfl

@[simp, grind =] theorem leftLimFun_apply (φ : ℝ → ℝ) (z : ℝ) :
    leftLimFun φ z = sInf (φ '' Set.Iio z) := by rfl

/-- Right-limit envelope $\varphi_*(z) = \sup\{\varphi(y) \mid y > z\}$ of a profile
$\varphi \colon \mathbb{R} \to \mathbb{R}$. For an antitone $[0, 1]$-valued function, this is the
right-continuous lower semicontinuous envelope of $\varphi$. -/
def rightLimFun (φ : ℝ → ℝ) (z : ℝ) : ℝ :=
  sSup (φ '' Set.Ioi z)

theorem rightLimFun_def (φ : ℝ → ℝ) (z : ℝ) :
    rightLimFun φ z = sSup (φ '' Set.Ioi z) := by rfl

@[simp, grind =] theorem rightLimFun_apply (φ : ℝ → ℝ) (z : ℝ) :
    rightLimFun φ z = sSup (φ '' Set.Ioi z) := by rfl

private lemma leftLimFun_nonempty (φ : ℝ → ℝ) (z : ℝ) : (φ '' Set.Iio z).Nonempty :=
  ⟨φ (z - 1), z - 1, Set.mem_Iio.mpr (by linarith), rfl⟩

private lemma rightLimFun_nonempty (φ : ℝ → ℝ) (z : ℝ) : (φ '' Set.Ioi z).Nonempty :=
  ⟨φ (z + 1), z + 1, Set.mem_Ioi.mpr (by linarith), rfl⟩

private lemma leftLimFun_bddBelow {φ : ℝ → ℝ} (hφ_mem : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) (z : ℝ) :
    BddBelow (φ '' Set.Iio z) :=
  ⟨0, by rintro _ ⟨y, _, rfl⟩; exact (hφ_mem y).1⟩

private lemma rightLimFun_bddAbove {φ : ℝ → ℝ} (hφ_mem : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) (z : ℝ) :
    BddAbove (φ '' Set.Ioi z) :=
  ⟨1, by rintro _ ⟨y, _, rfl⟩; exact (hφ_mem y).2⟩

/-- For a $[0, 1]$-valued function, `leftLimFun φ` takes values in $[0, 1]$. -/
theorem leftLimFun_mem_Icc {φ : ℝ → ℝ} (hφ_mem : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) (z : ℝ) :
    leftLimFun φ z ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨le_csInf (leftLimFun_nonempty φ z) ?_,
    (csInf_le (leftLimFun_bddBelow hφ_mem z)
      ⟨z - 1, Set.mem_Iio.mpr (by linarith), rfl⟩).trans (hφ_mem _).2⟩
  rintro _ ⟨y, _, rfl⟩; exact (hφ_mem y).1

/-- For a $[0, 1]$-valued function, `rightLimFun φ` takes values in $[0, 1]$. -/
theorem rightLimFun_mem_Icc {φ : ℝ → ℝ} (hφ_mem : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) (z : ℝ) :
    rightLimFun φ z ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(hφ_mem (z + 1)).1.trans
      (le_csSup (rightLimFun_bddAbove hφ_mem z) ⟨z + 1, Set.mem_Ioi.mpr (by linarith), rfl⟩),
    csSup_le (rightLimFun_nonempty φ z) ?_⟩
  rintro _ ⟨y, _, rfl⟩; exact (hφ_mem y).2

/-- For an antitone $[0, 1]$-valued function, $\varphi(z) \le \varphi^*(z)$. -/
theorem le_leftLimFun {φ : ℝ → ℝ} (hφ_anti : Antitone φ) (z : ℝ) :
    φ z ≤ leftLimFun φ z :=
  le_csInf (leftLimFun_nonempty φ z)
    (by rintro _ ⟨y, hy, rfl⟩; exact hφ_anti (le_of_lt (Set.mem_Iio.mp hy)))

/-- For an antitone $[0, 1]$-valued function, $\varphi_*(z) \le \varphi(z)$. -/
theorem rightLimFun_le {φ : ℝ → ℝ} (hφ_anti : Antitone φ) (z : ℝ) :
    rightLimFun φ z ≤ φ z :=
  csSup_le (rightLimFun_nonempty φ z)
    (by rintro _ ⟨y, hy, rfl⟩; exact hφ_anti (le_of_lt (Set.mem_Ioi.mp hy)))

/-- For an antitone $[0, 1]$-valued function, $\varphi^*$ is antitone. -/
theorem leftLimFun_antitone {φ : ℝ → ℝ} (hφ_mem : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) :
    Antitone (leftLimFun φ) := fun z₁ z₂ hle ↦
  csInf_le_csInf (leftLimFun_bddBelow hφ_mem z₂) (leftLimFun_nonempty φ z₁)
    (Set.image_mono (Set.Iio_subset_Iio hle))

/-- For an antitone $[0, 1]$-valued function, $\varphi_*$ is antitone. -/
theorem rightLimFun_antitone {φ : ℝ → ℝ} (hφ_mem : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) :
    Antitone (rightLimFun φ) := fun z₁ z₂ hle ↦
  csSup_le_csSup (rightLimFun_bddAbove hφ_mem z₁) (rightLimFun_nonempty φ z₂)
    (Set.image_mono (Set.Ioi_subset_Ioi hle))

/-- Whenever $x_0 < z$, $\varphi^*(z) \le \varphi_*(x_0)$ for any $[0, 1]$-valued profile. -/
theorem leftLimFun_le_rightLimFun_of_lt {φ : ℝ → ℝ}
    (hφ_mem : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) {x₀ z : ℝ} (hxz : x₀ < z) :
    leftLimFun φ z ≤ rightLimFun φ x₀ := by
  let y : ℝ := (x₀ + z) / 2
  have h1 : leftLimFun φ z ≤ φ y :=
    csInf_le (leftLimFun_bddBelow hφ_mem z) ⟨y, Set.mem_Iio.mpr (by dsimp [y]; linarith), rfl⟩
  have h2 : φ y ≤ rightLimFun φ x₀ :=
    le_csSup (rightLimFun_bddAbove hφ_mem x₀) ⟨y, Set.mem_Ioi.mpr (by dsimp [y]; linarith), rfl⟩
  exact h1.trans h2

/-- Left-continuity of `leftLimFun φ` for a $[0, 1]$-valued profile: for every $x_0$ and
$\varepsilon > 0$, there exists $\delta > 0$ such that $\varphi^*(z) \le \varphi^*(x_0) +
\varepsilon$ for all $z \ge x_0 - \delta$. -/
theorem leftLimFun_eventually_le {φ : ℝ → ℝ} (hφ_mem : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (x₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z, x₀ - δ ≤ z → leftLimFun φ z < leftLimFun φ x₀ + ε := by
  obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ :=
    (csInf_lt_iff (leftLimFun_bddBelow hφ_mem x₀) (leftLimFun_nonempty φ x₀)).mp
      (lt_add_of_pos_right (leftLimFun φ x₀) hε)
  have hy' : y < x₀ := Set.mem_Iio.mp hy
  refine ⟨(x₀ - y) / 2, by linarith, fun z hz ↦ ?_⟩
  have hyz : y < z := by linarith
  exact (csInf_le (leftLimFun_bddBelow hφ_mem z) ⟨y, Set.mem_Iio.mpr hyz, rfl⟩).trans_lt hlt

/-- Right-continuity of `rightLimFun φ` for a $[0, 1]$-valued profile: for every $x_0$ and
$\varepsilon > 0$, there exists $\delta > 0$ such that $\varphi_*(x_0) - \varepsilon <
\varphi_*(z)$ for all $z \le x_0 + \delta$. -/
theorem rightLimFun_eventually_ge {φ : ℝ → ℝ} (hφ_mem : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (x₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z, z ≤ x₀ + δ → rightLimFun φ x₀ - ε < rightLimFun φ z := by
  obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ :=
    (lt_csSup_iff (rightLimFun_bddAbove hφ_mem x₀) (rightLimFun_nonempty φ x₀)).mp
      (sub_lt_self (rightLimFun φ x₀) hε)
  have hy' : x₀ < y := Set.mem_Ioi.mp hy
  refine ⟨(y - x₀) / 2, by linarith, fun z hz ↦ ?_⟩
  have hzy : z < y := by linarith
  exact hlt.trans_le (le_csSup (rightLimFun_bddAbove hφ_mem z) ⟨y, Set.mem_Ioi.mpr hzy, rfl⟩)

/-- For a $[0, 1]$-valued profile, `leftLimFun φ` is upper semicontinuous on $\mathbb{R}$. -/
theorem upperSemicontinuous_leftLimFun {φ : ℝ → ℝ} (hφ_mem : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) :
    UpperSemicontinuous (leftLimFun φ) := by
  intro x₀ y hy
  obtain ⟨δ, hδ, hle⟩ := leftLimFun_eventually_le hφ_mem x₀ (sub_pos.mpr hy)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hz
  have := hle z (by linarith)
  linarith

/-- For a $[0, 1]$-valued profile, `rightLimFun φ` is lower semicontinuous on $\mathbb{R}$. -/
theorem lowerSemicontinuous_rightLimFun {φ : ℝ → ℝ} (hφ_mem : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) :
    LowerSemicontinuous (rightLimFun φ) := by
  intro x₀ y hy
  obtain ⟨δ, hδ, hge⟩ := rightLimFun_eventually_ge hφ_mem x₀ (sub_pos.mpr hy)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hz
  have := hge z (by linarith)
  linarith

/-- If $\varphi$ is continuous and antitone on $\mathbb{R}$, then $\varphi^* = \varphi$. -/
theorem leftLimFun_eq_self_of_continuous {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_anti : Antitone φ) (hφ_mem : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) (z : ℝ) :
    leftLimFun φ z = φ z := by
  refine le_antisymm ?_ (le_leftLimFun hφ_anti z)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := z)) ε hε
  have hmem : φ (z - δ / 2) ∈ φ '' Set.Iio z := ⟨z - δ / 2, Set.mem_Iio.mpr (by linarith), rfl⟩
  have hdist : |φ (z - δ / 2) - φ z| < ε := by
    simpa [Real.dist_eq] using hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  exact (csInf_le (leftLimFun_bddBelow hφ_mem z) hmem).trans (by linarith [(abs_lt.mp hdist).2])

/-- If $\varphi$ is continuous and antitone on $\mathbb{R}$, then $\varphi_* = \varphi$. -/
theorem rightLimFun_eq_self_of_continuous {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_anti : Antitone φ) (hφ_mem : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) (z : ℝ) :
    rightLimFun φ z = φ z := by
  refine le_antisymm (rightLimFun_le hφ_anti z) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := z)) ε hε
  have hmem : φ (z + δ / 2) ∈ φ '' Set.Ioi z := ⟨z + δ / 2, Set.mem_Ioi.mpr (by linarith), rfl⟩
  have hle : φ (z + δ / 2) ≤ rightLimFun φ z := le_csSup (rightLimFun_bddAbove hφ_mem z) hmem
  have hdist : |φ (z + δ / 2) - φ z| < ε := by
    simpa [Real.dist_eq] using hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  linarith [(abs_lt.mp hdist).1]

/-- An antitone $[0, 1]$-valued function whose left and right envelopes coincide everywhere is
continuous on $\mathbb{R}$. -/
theorem continuous_of_leftLimFun_eq_rightLimFun {φ : ℝ → ℝ}
    (hφ_anti : Antitone φ) (hφ_mem : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (heq : ∀ x, leftLimFun φ x = rightLimFun φ x) : Continuous φ := by
  have h1 : φ = leftLimFun φ := funext fun x ↦
    le_antisymm (le_leftLimFun hφ_anti x) ((heq x).symm ▸ rightLimFun_le hφ_anti x)
  have h2 : φ = rightLimFun φ := funext fun x ↦
    le_antisymm ((heq x) ▸ le_leftLimFun hφ_anti x) (rightLimFun_le hφ_anti x)
  exact continuous_iff_lower_upperSemicontinuous.mpr
    ⟨h2 ▸ lowerSemicontinuous_rightLimFun hφ_mem, h1 ▸ upperSemicontinuous_leftLimFun hφ_mem⟩

/-! ### Continuity of positive-speed antitone traveling-wave subsolutions -/

private lemma measurableSet_outer_le (r : ℝ) : MeasurableSet {y : ℝ | r ≤ |y|} :=
  measurableSet_le measurable_const continuous_abs.measurable

private lemma outer_split_integral {r R : ℝ} (hR : r < R)
    {g : ℝ → ℝ} (hint : IntegrableOn g {y : ℝ | r ≤ |y|} volume) :
    (∫ y in {y : ℝ | r ≤ |y|}, g y) =
      (∫ y in {y : ℝ | r ≤ |y| ∧ |y| < R}, g y) + ∫ y in {y : ℝ | R ≤ |y|}, g y := by
  have hunion : {y : ℝ | r ≤ |y|} = {y : ℝ | r ≤ |y| ∧ |y| < R} ∪ {y : ℝ | R ≤ |y|} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact ⟨fun h ↦ (lt_or_ge |y| R).imp (fun hlt ↦ ⟨h, hlt⟩) id,
      fun h ↦ h.elim And.left (fun hge ↦ hR.le.trans hge)⟩
  have hdisj : Disjoint {y : ℝ | r ≤ |y| ∧ |y| < R} {y : ℝ | R ≤ |y|} :=
    Set.disjoint_left.mpr fun y h1 h2 ↦ not_lt_of_ge h2 h1.2
  rw [hunion, setIntegral_union hdisj (measurableSet_outer_le R)
    (hint.mono_set fun _ h ↦ h.1) (hint.mono_set fun _ h ↦ hR.le.trans h)]

private lemma annulus_symm_integral {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J)
    {r R : ℝ} (hr : 0 < r) {u : ℝ → ℝ} {z : ℝ}
    (hint : IntegrableOn (fun y ↦ (u (z - y) - u z) * J y) {y : ℝ | r ≤ |y|} volume) :
    (∫ y in {y : ℝ | r ≤ |y| ∧ |y| < R}, (u (z - y) - u z) * J y) =
      ∫ y in Set.Ico r R, (u (z - y) + u (z + y) - 2 * u z) * J y := by
  have hsub_ann : {y : ℝ | r ≤ |y| ∧ |y| < R} ⊆ {y : ℝ | r ≤ |y|} := fun _ h ↦ h.1
  have hunion : {y : ℝ | r ≤ |y| ∧ |y| < R} = Set.Ioc (-R) (-r) ∪ Set.Ico r R := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioc, Set.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_or_gt 0 y with hy | hy
      · rw [abs_of_nonneg hy] at h1 h2; exact Or.inr ⟨h1, h2⟩
      · rw [abs_of_neg hy] at h1 h2; exact Or.inl ⟨by linarith, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩
      · rw [abs_of_nonneg (by linarith)]; exact ⟨h1, h2⟩
  have hdisj : Disjoint (Set.Ioc (-R) (-r)) (Set.Ico r R) :=
    Set.disjoint_left.mpr fun y h1 h2 ↦ by linarith [h1.2, h2.1]
  have hint_ann := hint.mono_set hsub_ann
  have hint_pos : IntegrableOn (fun y ↦ (u (z - y) - u z) * J y) (Set.Ico r R) volume :=
    hint_ann.mono_set (hunion ▸ Set.subset_union_right)
  have hint_neg : IntegrableOn (fun y ↦ (u (z - y) - u z) * J y) (Set.Ioc (-R) (-r)) volume :=
    hint_ann.mono_set (hunion ▸ Set.subset_union_left)
  have hneg_eq : (∫ y in Set.Ioc (-R) (-r), (u (z - y) - u z) * J y) =
      ∫ y in Set.Ico r R, (u (z + y) - u z) * J y := by
    have hpre : Neg.neg ⁻¹' Set.Ico r R = Set.Ioc (-R) (-r) := by
      ext y; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hmp := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun y ↦ (u (z + y) - u z) * J y) (Set.Ico r R)
    rw [hpre] at hmp
    rw [← hmp]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    simp [sub_eq_add_neg, hJ.symm y]
  have hint_plus : IntegrableOn (fun y ↦ (u (z + y) - u z) * J y) (Set.Ico r R) volume := by
    have hpre : Neg.neg ⁻¹' Set.Ico r R = Set.Ioc (-R) (-r) := by
      ext y; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [← ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding), hpre]
    exact hint_neg.congr_fun (fun y _ ↦ by dsimp; simp [sub_eq_add_neg, hJ.symm y])
      measurableSet_Ioc
  rw [hunion, setIntegral_union hdisj measurableSet_Ico hint_neg hint_pos, hneg_eq,
    ← integral_add hint_plus hint_pos]
  exact setIntegral_congr_fun measurableSet_Ico fun y _ ↦ by ring

/-- Continuity of positive-speed antitone traveling-wave viscosity subsolutions: if $J$ is any
symmetric nonnegative Lévy kernel, $f$ is continuous on $[0, 1]$, $c > 0$, $T > 0$, and $\varphi
\colon \mathbb{R} \to [0, 1]$ is antitone such that $(t, x) \mapsto \varphi^*(x - c t)$ is a
viscosity subsolution on $(0, T] \times \mathbb{R}$, then $\varphi$ is continuous on $\mathbb{R}$.
-/
theorem continuous_of_antitone_subsol_travelingWave
    {J f φ : ℝ → ℝ} {c T : ℝ}
    (hJ : IsSymmetricLevyKernel J) (hf : ContinuousOn f (Set.Icc 0 1))
    (hc : 0 < c) (hT : 0 < T)
    (hφ_anti : Antitone φ) (hφ_mem : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hsub : IsNonlocalViscositySubsol J f T (fun t x ↦ leftLimFun φ (x - c * t))) :
    Continuous φ := by
  refine continuous_of_leftLimFun_eq_rightLimFun hφ_anti hφ_mem fun x₀ ↦ ?_
  have hle_env : rightLimFun φ x₀ ≤ leftLimFun φ x₀ :=
    (rightLimFun_le hφ_anti x₀).trans (le_leftLimFun hφ_anti x₀)
  by_contra hne
  have hlt : rightLimFun φ x₀ < leftLimFun φ x₀ := lt_of_le_of_ne hle_env (Ne.symm hne)
  let Δ : ℝ := leftLimFun φ x₀ - rightLimFun φ x₀
  have hΔ_pos : 0 < Δ := sub_pos.mpr hlt
  have hΔ_le_one : Δ ≤ 1 := by
    have h1 := leftLimFun_mem_Icc hφ_mem x₀
    have h2 := rightLimFun_mem_Icc hφ_mem x₀
    dsimp [Δ]; linarith [h1.2, h2.1]
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := leftLimFun_eventually_le hφ_mem x₀ (by linarith : 0 < Δ / 4)
  obtain ⟨Mf_raw, hMf_raw⟩ := exists_bound_reactionExt hf
  let Mf : ℝ := max Mf_raw 0
  have hMf_nn : 0 ≤ Mf := le_max_right _ _
  have hMf : ∀ s, |reactionExt f s| ≤ Mf := fun s ↦ (hMf_raw s).trans (le_max_left _ _)
  let Cout : ℝ := ∫ y in {y : ℝ | δ₁ / 2 ≤ |y|}, J y
  have hCout_nn : 0 ≤ Cout := integral_nonneg fun y ↦ hJ.nonneg y
  let M : ℝ := max (1 / δ₁) ((Cout + Mf + 1) / c) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ max (1 / δ₁) ((Cout + Mf + 1) / c) := le_trans (by positivity) (le_max_left _ _)
    dsimp [M]; linarith
  have hM_δ₁ : 1 < M * δ₁ := by
    have h1 : 1 / δ₁ < M := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    exact (div_lt_iff₀ hδ₁_pos).mp h1
  have hM_c : Cout + Mf + 1 < c * M := by
    have h1 : (Cout + Mf + 1) / c < M := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    have := (div_lt_iff₀ hc).mp h1; linarith
  let δ₂ : ℝ := Δ / (2 * M)
  have hδ₂_pos : 0 < δ₂ := by positivity
  have hMδ₂ : M * δ₂ = Δ / 2 := by dsimp [δ₂]; field_simp [hM_pos.ne']
  -- Maximize z ↦ φ*(z) + M * z on the compact interval [x₀ - δ₁, x₀ + δ₂].
  let K : Set ℝ := Set.Icc (x₀ - δ₁) (x₀ + δ₂)
  have hx₀_K : x₀ ∈ K := ⟨by linarith, by linarith⟩
  have husc_K : UpperSemicontinuousOn (fun z ↦ leftLimFun φ z + M * z) K :=
    ((upperSemicontinuous_leftLimFun hφ_mem).add
      (continuous_const.mul continuous_id).upperSemicontinuous).upperSemicontinuousOn K
  obtain ⟨z₁, hz₁_K, hz₁_max⟩ := husc_K.exists_isMaxOn ⟨x₀, hx₀_K⟩ isCompact_Icc
  have hval_ge : leftLimFun φ x₀ + M * x₀ ≤ leftLimFun φ z₁ + M * z₁ := hz₁_max hx₀_K
  -- Pin z₁ inside (x₀ - δ₁ / 2, x₀].
  have hz₁_gt : x₀ - δ₁ / 2 < z₁ := by
    by_contra hle
    push Not at hle
    have hleft : leftLimFun φ z₁ < leftLimFun φ x₀ + Δ / 4 := hδ₁ z₁ hz₁_K.1
    nlinarith [hM_δ₁, hΔ_le_one]
  have hz₁_le : z₁ ≤ x₀ := by
    by_contra hgt
    push Not at hgt
    have hdrop : leftLimFun φ z₁ ≤ rightLimFun φ x₀ :=
      leftLimFun_le_rightLimFun_of_lt hφ_mem hgt
    have : M * z₁ ≤ M * (x₀ + δ₂) := mul_le_mul_of_nonneg_left hz₁_K.2 hM_pos.le
    dsimp [Δ] at hMδ₂; nlinarith
  -- Construct a smooth global test profile g(z) agreeing with -M * z on (-∞, x₀ + δ₂].
  let η : ℝ := δ₂ / 2
  have hη_pos : 0 < η := half_pos hδ₂_pos
  let g : ℝ → ℝ := fun z ↦
    -M * z + M * (z - (x₀ + δ₂)) * Real.smoothTransition ((z - (x₀ + δ₂)) / η)
  have hg_eq : ∀ z ≤ x₀ + δ₂, g z = -M * z := fun z hz ↦ by
    dsimp [g]
    have h0 : Real.smoothTransition ((z - (x₀ + δ₂)) / η) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη_pos.le)
    rw [h0]; ring
  have hg_c2 : ContDiff ℝ 2 g := by
    have haff : ContDiff ℝ 2 (fun z : ℝ ↦ z - (x₀ + δ₂)) := contDiff_id.sub contDiff_const
    have hst : ContDiff ℝ 2 (fun z : ℝ ↦ Real.smoothTransition ((z - (x₀ + δ₂)) / η)) :=
      (Real.smoothTransition.contDiff (n := 2)).comp (haff.div_const η)
    exact (contDiff_const.mul contDiff_id).add ((contDiff_const.mul haff).mul hst)
  have hglobal_max : ∀ z : ℝ, leftLimFun φ z - g z ≤ leftLimFun φ z₁ - g z₁ := fun z ↦ by
    rw [hg_eq z₁ (hz₁_le.trans (by linarith))]
    have htarget : leftLimFun φ z₁ - -M * z₁ = leftLimFun φ z₁ + M * z₁ := by ring
    rw [htarget]
    rcases le_or_gt z (x₀ - δ₁) with hL | hgtL
    · rw [hg_eq z (by linarith)]
      have h1 := (leftLimFun_mem_Icc hφ_mem z).2
      have h2 := (leftLimFun_mem_Icc hφ_mem x₀).1
      nlinarith [hM_δ₁]
    · rcases le_or_gt z (x₀ + δ₂) with hM_in | hgtR
      · rw [hg_eq z hM_in]
        have hmax_z : leftLimFun φ z + M * z ≤ leftLimFun φ z₁ + M * z₁ := hz₁_max ⟨hgtL.le, hM_in⟩
        linarith
      · have hdrop : leftLimFun φ z ≤ rightLimFun φ x₀ :=
          leftLimFun_le_rightLimFun_of_lt hφ_mem (by linarith)
        rcases le_or_gt z (x₀ + δ₂ + η) with hmid | hfar
        · have hge_g : -M * z ≤ g z := by
            dsimp [g]
            have hnn : 0 ≤ M * (z - (x₀ + δ₂)) * Real.smoothTransition ((z - (x₀ + δ₂)) / η) :=
              mul_nonneg (mul_nonneg hM_pos.le (by linarith)) (Real.smoothTransition.nonneg _)
            linarith
          have hMz : M * z ≤ M * (x₀ + δ₂ + η) := mul_le_mul_of_nonneg_left hmid hM_pos.le
          have hMη : M * η = Δ / 4 := by dsimp [η]; linarith
          dsimp [Δ] at hMδ₂ hMη; linarith
        · have h1_st : Real.smoothTransition ((z - (x₀ + δ₂)) / η) = 1 :=
            Real.smoothTransition.one_of_one_le ((one_le_div hη_pos).mpr (by linarith))
          have hge_g : g z = -M * (x₀ + δ₂) := by dsimp [g]; rw [h1_st]; ring
          rw [hge_g]
          dsimp [Δ] at hMδ₂; linarith
  -- Apply the viscosity subsolution inequality at (t₀, x₁) = (T / 2, z₁ + c * (T / 2)).
  let ψ : ℝ → ℝ → ℝ := fun t x ↦ g (x - c * t)
  have hψ_test : IsViscosityTestFn T ψ :=
    isViscosityTestFn_of_contDiff T
      (hg_c2.comp (contDiff_snd.sub (contDiff_const.mul contDiff_fst)))
  let t₀ : ℝ := T / 2
  let x₁ : ℝ := z₁ + c * t₀
  have ht₀_mem : (t₀, x₁) ∈ Set.Ioc 0 T ×ˢ (Set.univ : Set ℝ) :=
    ⟨⟨half_pos hT, by dsimp [t₀]; linarith⟩, trivial⟩
  have hxz₁ : x₁ - c * t₀ = z₁ := by dsimp [x₁]; ring
  have hmax_par : ∀ t ∈ Set.Icc 0 T, ∀ x,
      leftLimFun φ (x - c * t) - ψ t x ≤ leftLimFun φ (x₁ - c * t₀) - ψ t₀ x₁ :=
    fun t _ x ↦ by rw [hxz₁]; simpa [ψ, hxz₁] using hglobal_max (x - c * t)
  let r : ℝ := min (δ₁ / 2) δ₂ / 2
  have hr_pos : 0 < r := half_pos (lt_min (half_pos hδ₁_pos) hδ₂_pos)
  have hr_lt_half : r < δ₁ / 2 := by
    have : r ≤ (δ₁ / 2) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    linarith
  have hr_lt_δ₂ : r < δ₂ := by
    have : r ≤ δ₂ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    linarith
  obtain ⟨_, _, hmeas, hvisc⟩ := isNonlocalViscositySubsolOn_iff.mp
    (isNonlocalViscositySubsol_iff.mp hsub)
  have hineq := hvisc ψ hψ_test t₀ x₁ ht₀_mem hmax_par r hr_pos
  -- 1. Compute ∂_t ψ(t₀, x₁) = c * M.
  have hdt : deriv (fun s ↦ ψ s x₁) t₀ = c * M := by
    have hloc : (fun s ↦ ψ s x₁) =ᶠ[𝓝 t₀] (fun s ↦ -M * (x₁ - c * s)) := by
      have hopen : IsOpen {s : ℝ | x₁ - c * s < x₀ + δ₂} :=
        isOpen_lt (continuous_const.sub (continuous_const.mul continuous_id)) continuous_const
      refine Filter.eventually_of_mem (hopen.mem_nhds ?_) fun s hs ↦ ?_
      · change x₁ - c * t₀ < x₀ + δ₂; rw [hxz₁]; linarith
      · exact hg_eq (x₁ - c * s) (le_of_lt hs)
    rw [hloc.deriv_eq]
    have hd : HasDerivAt (fun s : ℝ ↦ -M * (x₁ - c * s)) (c * M) t₀ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ x₁ - c * s) (-c) t₀ := by
        simpa using ((hasDerivAt_id t₀).const_mul c).const_sub x₁
      simpa [mul_comm, mul_neg, neg_mul] using h1.const_mul (-M)
    exact hd.deriv
  -- 2. Show nonlocalInnerOp J r (ψ t₀) x₁ = 0 because ψ t₀ is affine on (x₁ - r, x₁ + r).
  have hinner : nonlocalInnerOp J r (ψ t₀) x₁ = 0 := by
    rw [nonlocalInnerOp_def]
    have hzero : ∫ y in Set.Ioo (-r) r,
        (ψ t₀ (x₁ + y) + ψ t₀ (x₁ - y) - 2 * ψ t₀ x₁) * J y = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      have h1 : x₁ + y - c * t₀ ≤ x₀ + δ₂ := by
        rw [show x₁ + y - c * t₀ = z₁ + y by ring]; linarith [hy.2]
      have h2 : x₁ - y - c * t₀ ≤ x₀ + δ₂ := by
        rw [show x₁ - y - c * t₀ = z₁ - y by ring]; linarith [hy.1]
      have h3 : x₁ - c * t₀ ≤ x₀ + δ₂ := by rw [hxz₁]; linarith
      dsimp [ψ]
      rw [hg_eq _ h1, hg_eq _ h2, hg_eq _ h3]; ring
    rw [hzero, mul_zero]
  -- 3. Bound nonlocalOuterOp J r (fun z ↦ leftLimFun φ (z - c * t₀)) x₁ ≤ Cout.
  have houter : nonlocalOuterOp J r (fun z ↦ leftLimFun φ (z - c * t₀)) x₁ ≤ Cout := by
    have htrans : nonlocalOuterOp J r (fun z ↦ leftLimFun φ (z - c * t₀)) x₁ =
        nonlocalOuterOp J r (leftLimFun φ) z₁ := by
      have heq : (fun z ↦ leftLimFun φ (z - c * t₀)) = fun z ↦ leftLimFun φ (z + (-c * t₀)) := by
        ext z; congr 1; ring
      rw [heq, nonlocalOuterOp_translate]; congr 1; dsimp [x₁]; ring
    rw [htrans, nonlocalOuterOp_def]
    have hmeas_star : AEStronglyMeasurable (leftLimFun φ) volume :=
      (leftLimFun_antitone hφ_mem).measurable.aestronglyMeasurable
    have hbdd_star : ∃ B, ∀ y, |leftLimFun φ y| ≤ B :=
      ⟨1, fun y ↦ abs_le.mpr ⟨by linarith [(leftLimFun_mem_Icc hφ_mem y).1],
        (leftLimFun_mem_Icc hφ_mem y).2⟩⟩
    have hint_out := hJ.integrableOn_outer_diff z₁ hr_pos hmeas_star hbdd_star
    rw [outer_split_integral hr_lt_half hint_out,
      annulus_symm_integral hJ hr_pos hint_out]
    have hann_nonpos :
        ∫ y in Set.Ico r (δ₁ / 2),
          (leftLimFun φ (z₁ - y) + leftLimFun φ (z₁ + y) - 2 * leftLimFun φ z₁) * J y ≤ 0 := by
      refine integral_nonpos_of_ae (ae_restrict_of_forall_mem measurableSet_Ico fun y hy ↦ ?_)
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (hJ.nonneg y)
      have hz₁_sub_K : z₁ - y ∈ K := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rcases le_or_gt (z₁ + y) (x₀ + δ₂) with hR_in | hR_out
      · have hz₁_add_K : z₁ + y ∈ K := ⟨by linarith [hy.1], hR_in⟩
        have hm1 : leftLimFun φ (z₁ - y) + M * (z₁ - y) ≤ leftLimFun φ z₁ + M * z₁ :=
          hz₁_max hz₁_sub_K
        have hm2 : leftLimFun φ (z₁ + y) + M * (z₁ + y) ≤ leftLimFun φ z₁ + M * z₁ :=
          hz₁_max hz₁_add_K
        linarith
      · have hle_z₁ : leftLimFun φ x₀ ≤ leftLimFun φ z₁ :=
          leftLimFun_antitone hφ_mem hz₁_le
        have hleft_y : leftLimFun φ (z₁ - y) < leftLimFun φ x₀ + Δ / 4 :=
          hδ₁ (z₁ - y) hz₁_sub_K.1
        have hright_y : leftLimFun φ (z₁ + y) ≤ rightLimFun φ x₀ :=
          leftLimFun_le_rightLimFun_of_lt hφ_mem (by linarith)
        dsimp [Δ] at hleft_y; linarith
    have hfar_le :
        (∫ y in {y : ℝ | δ₁ / 2 ≤ |y|}, (leftLimFun φ (z₁ - y) - leftLimFun φ z₁) * J y) ≤
          Cout := by
      refine setIntegral_mono_on
        (hint_out.mono_set fun _ h ↦ hr_lt_half.le.trans h)
        (hJ.integrableOn_outer_of_pos (half_pos hδ₁_pos))
        (measurableSet_outer_le (δ₁ / 2)) fun y _ ↦ ?_
      have h1 := leftLimFun_mem_Icc hφ_mem (z₁ - y)
      have h2 := leftLimFun_mem_Icc hφ_mem z₁
      nlinarith [hJ.nonneg y, h1.2, h2.1]
    linarith
  have hreac : reactionExt f (leftLimFun φ (x₁ - c * t₀)) ≤ Mf :=
    (le_abs_self _).trans (hMf _)
  linarith

/-! ### Helly selection theorem for antitone $[0, 1]$-valued sequences -/

private lemma exists_subseq_tendsto_on_rat {F : ℕ → ℝ → ℝ}
    (hmem : ∀ k x, F k x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (σ : ℕ → ℕ) (α : ℚ → ℝ),
      StrictMono σ ∧ (∀ q, α q ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ q : ℚ, Tendsto (fun k ↦ F (σ k) (q : ℝ)) atTop (𝓝 (α q)) := by
  let e : ℕ → ℚ := Denumerable.ofNat ℚ
  have he_surj : Function.Surjective e := (Denumerable.eqv ℚ).symm.surjective
  let step : (ℕ → ℕ) → ℕ → ℕ → ℕ := fun s m ↦
    (isCompact_Icc.tendsto_subseq (fun k ↦ hmem (s k) (e m : ℝ))).choose_spec.2.choose
  have hstep_sm : ∀ (s : ℕ → ℕ) (m : ℕ), StrictMono (step s m) := fun s m ↦
    (isCompact_Icc.tendsto_subseq (fun k ↦ hmem (s k) (e m : ℝ))).choose_spec.2.choose_spec.1
  have hstep_lim : ∀ (s : ℕ → ℕ) (m : ℕ), ∃ a ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ F (s (step s m k)) (e m : ℝ)) atTop (𝓝 a) := fun s m ↦
    let h := isCompact_Icc.tendsto_subseq (fun k ↦ hmem (s k) (e m : ℝ))
    ⟨h.choose, h.choose_spec.1, h.choose_spec.2.choose_spec.2⟩
  let seq : ℕ → ℕ → ℕ := Nat.rec id (fun m s ↦ s ∘ step s m)
  have hseq_sm : ∀ m, StrictMono (seq m) := by
    intro m; induction m with
    | zero => exact strictMono_id
    | succ m ih => exact ih.comp (hstep_sm (seq m) m)
  have hseq_sub : ∀ m j, ∃ r : ℕ → ℕ, StrictMono r ∧ seq (m + j) = seq m ∘ r := by
    intro m j; induction j with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ j ih =>
      obtain ⟨r, hr, hreq⟩ := ih
      refine ⟨r ∘ step (seq (m + j)) (m + j), hr.comp (hstep_sm _ _), ?_⟩
      change seq (m + j) ∘ step (seq (m + j)) (m + j) = _
      rw [hreq]; rfl
  let σ : ℕ → ℕ := fun k ↦ seq k k
  have hσ_sm : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦ by
    change seq k k < seq k (step (seq k) k (k + 1))
    exact hseq_sm k (lt_of_lt_of_le (Nat.lt_succ_self k) ((hstep_sm (seq k) k).id_le (k + 1)))
  have hconv_nat : ∀ m : ℕ, ∃ a ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ F (σ k) (e m : ℝ)) atTop (𝓝 a) := fun m ↦ by
    obtain ⟨a, ha, hlim⟩ := hstep_lim (seq m) m
    refine ⟨a, ha, ?_⟩
    rw [← tendsto_add_atTop_iff_nat (m + 1)]
    let idx : ℕ → ℕ := fun j ↦ (hseq_sub (m + 1) j).choose (m + 1 + j)
    have hidx_eq : ∀ j, σ (j + (m + 1)) = seq (m + 1) (idx j) := fun j ↦ by
      have hcomm : j + (m + 1) = m + 1 + j := by omega
      dsimp [σ, idx]
      rw [hcomm]
      exact congrFun (hseq_sub (m + 1) j).choose_spec.2 (m + 1 + j)
    have hidx_top : Tendsto idx atTop atTop :=
      tendsto_atTop_mono (fun j ↦
        (Nat.le_add_left j (m + 1)).trans ((hseq_sub (m + 1) j).choose_spec.1.id_le (m + 1 + j)))
        tendsto_id
    have hlim' : Tendsto (fun j ↦ F (seq (m + 1) j) (e m : ℝ)) atTop (𝓝 a) := hlim
    exact (hlim'.comp hidx_top).congr fun j ↦ by simp only [Function.comp_apply, ← hidx_eq]
  have hconv_rat : ∀ q : ℚ, ∃ a ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ F (σ k) (q : ℝ)) atTop (𝓝 a) := fun q ↦ by
    obtain ⟨m, rfl⟩ := he_surj q
    exact hconv_nat m
  exact ⟨σ, fun q ↦ (hconv_rat q).choose, hσ_sm,
    fun q ↦ (hconv_rat q).choose_spec.1, fun q ↦ (hconv_rat q).choose_spec.2⟩

/-- Helly's selection principle for sequences of antitone $[0, 1]$-valued functions on $\mathbb{R}$:
every such sequence admits a subsequence $F(\sigma(k))$ and an antitone, left-continuous
$[0, 1]$-valued limit profile $\varphi$ satisfying uniform one-sided neighborhood upper and lower
bounds relative to $\varphi^* = \varphi$ and $\varphi_*$. -/
theorem exists_antitone_helly_limit {F : ℕ → ℝ → ℝ}
    (hanti : ∀ k, Antitone (F k)) (hmem : ∀ k x, F k x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (σ : ℕ → ℕ) (φ : ℝ → ℝ),
      StrictMono σ ∧ Antitone φ ∧ (∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, leftLimFun φ x = φ x) ∧
      (∀ z ε, 0 < ε → ∃ δ > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ y, z - δ < y → F (σ k) y < φ z + ε) ∧
      (∀ z ε, 0 < ε → ∃ δ > 0, ∃ N : ℕ,
        ∀ k ≥ N, ∀ y, y < z + δ → rightLimFun φ z - ε < F (σ k) y) := by
  obtain ⟨σ, α, hσ_sm, hα_mem, hα_lim⟩ := exists_subseq_tendsto_on_rat hmem
  let S : ℝ → Set ℝ := fun x ↦ {v : ℝ | ∃ q : ℚ, (q : ℝ) < x ∧ α q = v}
  have hS_ne : ∀ x, (S x).Nonempty := fun x ↦ by
    obtain ⟨q, hq⟩ := exists_rat_lt x; exact ⟨α q, q, hq, rfl⟩
  have hS_bdd : ∀ x, BddBelow (S x) := fun x ↦ ⟨0, by rintro _ ⟨q, _, rfl⟩; exact (hα_mem q).1⟩
  let φ : ℝ → ℝ := fun x ↦ sInf (S x)
  have hφ_mem : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    obtain ⟨q, hq⟩ := exists_rat_lt x
    exact ⟨le_csInf (hS_ne x) (by rintro _ ⟨r, _, rfl⟩; exact (hα_mem r).1),
      (csInf_le (hS_bdd x) ⟨q, hq, rfl⟩).trans (hα_mem q).2⟩
  have hφ_anti : Antitone φ := fun x₁ x₂ hle ↦
    csInf_le_csInf (hS_bdd x₂) (hS_ne x₁)
      (by rintro _ ⟨q, hq, rfl⟩; exact ⟨q, lt_of_lt_of_le hq hle, rfl⟩)
  have hφ_left : ∀ x, leftLimFun φ x = φ x := fun x ↦ by
    refine le_antisymm ?_ (le_leftLimFun hφ_anti x)
    refine le_csInf (hS_ne x) ?_
    rintro _ ⟨q, hq, rfl⟩
    let y : ℝ := ((q : ℝ) + x) / 2
    have h1 : leftLimFun φ x ≤ φ y :=
      csInf_le (leftLimFun_bddBelow hφ_mem x) ⟨y, Set.mem_Iio.mpr (by dsimp [y]; linarith), rfl⟩
    have h2 : φ y ≤ α q := csInf_le (hS_bdd y) ⟨q, by dsimp [y]; linarith, rfl⟩
    exact h1.trans h2
  refine ⟨σ, φ, hσ_sm, hφ_anti, hφ_mem, hφ_left, ?_, ?_⟩
  · intro z ε hε
    obtain ⟨_, ⟨q, hqz, rfl⟩, hlt⟩ :=
      (csInf_lt_iff (hS_bdd z) (hS_ne z)).mp (lt_add_of_pos_right (φ z) (half_pos hε))
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((hα_lim q) (isOpen_Iio.mem_nhds (lt_add_of_pos_right (α q) (half_pos hε))))
    refine ⟨z - (q : ℝ), sub_pos.mpr hqz, N, fun k hk y hy ↦ ?_⟩
    have hqy : (q : ℝ) ≤ y := by linarith
    exact (hanti (σ k) hqy).trans_lt ((Set.mem_Iio.mp (hN k hk)).trans (by linarith))
  · intro z ε hε
    obtain ⟨_, ⟨w, hzw, rfl⟩, hlt⟩ :=
      (lt_csSup_iff (rightLimFun_bddAbove hφ_mem z) (rightLimFun_nonempty φ z)).mp
        (sub_lt_self (rightLimFun φ z) (half_pos hε))
    obtain ⟨q, hzq, hqw⟩ := exists_rat_btwn (Set.mem_Ioi.mp hzw)
    have hφw_le : φ w ≤ α q := csInf_le (hS_bdd w) ⟨q, hqw, rfl⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((hα_lim q) (isOpen_Ioi.mem_nhds (sub_lt_self (α q) (half_pos hε))))
    refine ⟨(q : ℝ) - z, sub_pos.mpr hzq, N, fun k hk y hy ↦ ?_⟩
    have hyq : y ≤ (q : ℝ) := by linarith
    have hlt_q : rightLimFun φ z - ε < F (σ k) (q : ℝ) := by
      have h1 : α q - ε / 2 < F (σ k) (q : ℝ) := Set.mem_Ioi.mp (hN k hk)
      linarith
    exact hlt_q.trans_le (hanti (σ k) hyq)

/-! ### Semicontinuity squeeze, congruence, and limit passage to traveling waves -/

private lemma isNonlocalViscositySubsol_congr {J f : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (heq : ∀ t ∈ Set.Icc 0 T, ∀ x, u t x = v t x)
    (hu : IsNonlocalViscositySubsol J f T u) :
    IsNonlocalViscositySubsol J f T v := by
  rw [isNonlocalViscositySubsol_iff, isNonlocalViscositySubsolOn_iff] at hu ⊢
  obtain ⟨husc, ⟨M, hM⟩, hmeas, hvisc⟩ := hu
  have husc_v : UpperSemicontinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ) := by
    intro ⟨t, x⟩ ⟨ht, _⟩ y hy
    have hev := husc (t, x) ⟨ht, trivial⟩ y (by simpa [Function.uncurry, heq t ht x] using hy)
    rw [nhdsWithin, Filter.eventually_inf_principal] at hev ⊢
    filter_upwards [hev] with ⟨t', x'⟩ h' ⟨ht', _⟩
    simpa [Function.uncurry, heq t' ht' x'] using h' ⟨ht', trivial⟩
  refine ⟨husc_v, ⟨M, fun t ht x ↦ by rw [← heq t ht x]; exact hM t ht x⟩,
    fun t ht ↦ by
      have hslice : v t = u t := funext fun x ↦ (heq t ⟨ht.1.le, ht.2⟩ x).symm
      rw [hslice]; exact hmeas t ht,
    fun ψ hψ t₀ x₀ ht₀ hmax r hr ↦ ?_⟩
  have ht₀_Icc : t₀ ∈ Set.Icc 0 T := ⟨ht₀.1.1.le, ht₀.1.2⟩
  have hmax_u : ∀ t ∈ Set.Icc 0 T, ∀ x, u t x - ψ t x ≤ u t₀ x₀ - ψ t₀ x₀ := fun t ht x ↦ by
    rw [heq t ht x, heq t₀ ht₀_Icc x₀]; exact hmax t ht x
  have hslice : v t₀ = u t₀ := funext fun x ↦ (heq t₀ ht₀_Icc x).symm
  rw [hslice]
  exact hvisc ψ hψ t₀ x₀ ht₀ hmax_u r hr

private lemma isNonlocalViscositySupersol_congr {J f : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (heq : ∀ t ∈ Set.Icc 0 T, ∀ x, u t x = v t x)
    (hu : IsNonlocalViscositySupersol J f T u) :
    IsNonlocalViscositySupersol J f T v := by
  rw [isNonlocalViscositySupersol_iff, isNonlocalViscositySupersolOn_iff_subsol_one_sub] at hu ⊢
  exact isNonlocalViscositySubsol_iff.mp <| isNonlocalViscositySubsol_congr
    (fun t ht x ↦ by rw [heq t ht x]) (isNonlocalViscositySubsol_iff.mpr hu)

private lemma eq_leftLimFun_of_usc_sandwich {φ : ℝ → ℝ} {c T : ℝ} {uBar : ℝ → ℝ → ℝ}
    (hφ_mem : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (husc : UpperSemicontinuousOn (Function.uncurry uBar) (Set.Icc 0 T ×ˢ Set.univ))
    (hsand : ∀ t ∈ Set.Icc 0 T, ∀ x,
      rightLimFun φ (x - c * t) ≤ uBar t x ∧ uBar t x ≤ leftLimFun φ (x - c * t))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    uBar t x = leftLimFun φ (x - c * t) := by
  refine le_antisymm (hsand t ht x).2 ?_
  by_contra hlt
  push Not at hlt
  have hev := husc (t, x) ⟨ht, trivial⟩ (leftLimFun φ (x - c * t)) hlt
  rw [nhdsWithin, Filter.eventually_inf_principal, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  let x' : ℝ := x - δ / 2
  have hdist : dist (t, x') (t, x) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
    have h1 : |x' - x| = δ / 2 := by
      dsimp [x']; rw [show x - δ / 2 - x = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ)]
    rw [h1, max_eq_right (half_pos hδ).le]; linarith
  have hlt_x' : uBar t x' < leftLimFun φ (x - c * t) := hball hdist ⟨ht, trivial⟩
  have hge_x' : leftLimFun φ (x - c * t) ≤ rightLimFun φ (x' - c * t) :=
    leftLimFun_le_rightLimFun_of_lt hφ_mem (by dsimp [x']; linarith)
  linarith [(hsand t ht x').1]

private lemma eq_rightLimFun_of_lsc_sandwich {φ : ℝ → ℝ} {c T : ℝ} {uUnd : ℝ → ℝ → ℝ}
    (hφ_mem : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hlsc : LowerSemicontinuousOn (Function.uncurry uUnd) (Set.Icc 0 T ×ˢ Set.univ))
    (hsand : ∀ t ∈ Set.Icc 0 T, ∀ x,
      rightLimFun φ (x - c * t) ≤ uUnd t x ∧ uUnd t x ≤ leftLimFun φ (x - c * t))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    uUnd t x = rightLimFun φ (x - c * t) := by
  refine le_antisymm ?_ (hsand t ht x).1
  by_contra hgt
  push Not at hgt
  have hev := hlsc (t, x) ⟨ht, trivial⟩ (rightLimFun φ (x - c * t)) hgt
  rw [nhdsWithin, Filter.eventually_inf_principal, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  let x' : ℝ := x + δ / 2
  have hdist : dist (t, x') (t, x) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
    have h1 : |x' - x| = δ / 2 := by
      dsimp [x']; rw [show x + δ / 2 - x = δ / 2 by ring, abs_of_pos (half_pos hδ)]
    rw [h1, max_eq_right (half_pos hδ).le]; linarith
  have hgt_x' : rightLimFun φ (x - c * t) < uUnd t x' := hball hdist ⟨ht, trivial⟩
  have hle_x' : leftLimFun φ (x' - c * t) ≤ rightLimFun φ (x - c * t) :=
    leftLimFun_le_rightLimFun_of_lt hφ_mem (by dsimp [x']; linarith)
  linarith [(hsand t ht x').2]

/-- Limit passage from half-relaxed viscosity envelopes to a continuous $(1 \to 0)$ traveling-wave
global viscosity solution: if $c > 0$, $\varphi \colon \mathbb{R} \to [0, 1]$ is antitone with
$\varphi \ge \tfrac{1}{2}$ on $(-\infty, 0]$ and $\varphi \le \tfrac{1}{2}$ on $(0, \infty)$, and
for every $T > 0$ there exist a viscosity subsolution $u_{\mathrm{bar}}$ and a viscosity
supersolution $u_{\mathrm{und}}$ sandwiched between $\varphi_*(x - c t)$ and $\varphi^*(x - c t)$,
then $\varphi$ is continuous, satisfies $\varphi(-\infty) = 1$ and $\varphi(+\infty) = 0$, and
$(t, x) \mapsto \varphi(x - c t)$ is a global viscosity solution. -/
theorem isGlobalNonlocalViscositySol_travelingWave_of_halfRelaxed_sandwich
    {J f φ : ℝ → ℝ} {Lf : ℝ≥0} {c : ℝ}
    (hJ : IsNontrivialSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hf_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < f s)
    (hc : 0 < c) (hφ_anti : Antitone φ) (hφ_mem : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hleft_half : ∀ x ≤ 0, (1 / 2 : ℝ) ≤ φ x) (hright_half : ∀ x > 0, φ x ≤ 1 / 2)
    (hsand : ∀ T > 0, ∃ uBar uUnd : ℝ → ℝ → ℝ,
      IsNonlocalViscositySubsol J f T uBar ∧
      IsNonlocalViscositySupersol J f T uUnd ∧
      ∀ t ∈ Set.Icc 0 T, ∀ x,
        rightLimFun φ (x - c * t) ≤ uUnd t x ∧
        uUnd t x ≤ uBar t x ∧
        uBar t x ≤ leftLimFun φ (x - c * t)) :
    Continuous φ ∧ Tendsto φ atBot (𝓝 1) ∧ Tendsto φ atTop (𝓝 0) ∧
      IsGlobalNonlocalViscositySol J f φ (fun t x ↦ φ (x - c * t)) := by
  have hsub_star : ∀ T > 0,
      IsNonlocalViscositySubsol J f T (fun t x ↦ leftLimFun φ (x - c * t)) := fun T hT ↦ by
    obtain ⟨uBar, uUnd, hsub, _, hbound⟩ := hsand T hT
    have husc := (isNonlocalViscositySubsolOn_iff.mp (isNonlocalViscositySubsol_iff.mp hsub)).1
    exact isNonlocalViscositySubsol_congr
      (fun t ht x ↦ eq_leftLimFun_of_usc_sandwich hφ_mem husc
        (fun s hs y ↦ ⟨(hbound s hs y).1.trans (hbound s hs y).2.1, (hbound s hs y).2.2⟩) ht x)
      hsub
  have hsup_sub : ∀ T > 0,
      IsNonlocalViscositySupersol J f T (fun t x ↦ rightLimFun φ (x - c * t)) := fun T hT ↦ by
    obtain ⟨uBar, uUnd, _, hsup, hbound⟩ := hsand T hT
    have hlsc := (isNonlocalViscositySupersolOn_iff.mp (isNonlocalViscositySupersol_iff.mp hsup)).1
    exact isNonlocalViscositySupersol_congr
      (fun t ht x ↦ eq_rightLimFun_of_lsc_sandwich hφ_mem hlsc
        (fun s hs y ↦ ⟨(hbound s hs y).1, (hbound s hs y).2.1.trans (hbound s hs y).2.2⟩) ht x)
      hsup
  have hφ_cont : Continuous φ :=
    continuous_of_antitone_subsol_travelingWave hJ.isSymmetricLevyKernel hLf.continuousOn
      hc zero_lt_one hφ_anti hφ_mem (hsub_star 1 zero_lt_one)
  have hsol : IsGlobalNonlocalViscositySol J f φ (fun t x ↦ φ (x - c * t)) := by
    rw [isGlobalNonlocalViscositySol_iff]
    refine ⟨(hφ_cont.comp (continuous_snd.sub (continuous_const.mul continuous_fst))).continuousOn,
      fun T _ ↦ ⟨1, fun t _ x ↦
        abs_le.mpr ⟨by linarith [(hφ_mem (x - c * t)).1], (hφ_mem (x - c * t)).2⟩⟩,
      fun x ↦ by simp, fun T hT ↦ ⟨?_, ?_⟩⟩
    · exact isNonlocalViscositySubsol_congr
        (fun t _ x ↦ leftLimFun_eq_self_of_continuous hφ_cont hφ_anti hφ_mem (x - c * t))
        (hsub_star T hT)
    · exact isNonlocalViscositySupersol_congr
        (fun t _ x ↦ rightLimFun_eq_self_of_continuous hφ_cont hφ_anti hφ_mem (x - c * t))
        (hsup_sub T hT)
  -- Establish φ(-∞) = 1 via half-line invasion.
  have hbot : Tendsto φ atBot (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let lam : ℝ := max (1 - ε / 2) (1 / 2)
    have hlam_mem : lam ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _),
        max_lt (by linarith) (by norm_num)⟩
    obtain ⟨T₀, _, hinv⟩ := halfline_invasion hJ hLf hf0 hf1 hf_pos hsol hφ_mem
      ⟨1 / 2, by norm_num, 0, hleft_half⟩ hlam_mem 0
    rw [eventually_atBot]
    refine ⟨-c * T₀, fun x hx ↦ ?_⟩
    have hgt : lam < φ x := by
      have := hinv T₀ le_rfl (x + c * T₀) (by linarith)
      simpa using this
    rw [Real.dist_eq, abs_lt]
    have h1 : 1 - ε / 2 ≤ lam := le_max_left _ _
    exact ⟨by linarith, by linarith [(hφ_mem x).2]⟩
  -- Establish φ(+∞) = 0 via monostable constant-datum growth.
  have htop : Tendsto φ atTop (𝓝 0) := by
    let L : ℝ := sInf (Set.range φ)
    have hne : (Set.range φ).Nonempty := ⟨φ 0, 0, rfl⟩
    have hbdd : BddBelow (Set.range φ) := ⟨0, by rintro _ ⟨x, rfl⟩; exact (hφ_mem x).1⟩
    have hL_nn : 0 ≤ L := le_csInf hne (by rintro _ ⟨x, rfl⟩; exact (hφ_mem x).1)
    have hL_le : L ≤ 1 / 2 :=
      (csInf_le hbdd ⟨1, rfl⟩).trans (hright_half 1 zero_lt_one)
    have hL_zero : L = 0 := by
      by_contra hne0
      have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hne0)
      obtain ⟨τ, _, L', hL'_gt, hgrow⟩ :=
        IsGlobalNonlocalViscositySol.exists_const_growth_of_monostable
          hJ.isSymmetricLevyKernel hLf hf_pos ⟨hL_pos, by linarith⟩
      have hge_all : ∀ x, L' ≤ φ x := fun x ↦ by
        have := hgrow φ (fun t z ↦ φ (z - c * t)) hsol
          (fun z ↦ csInf_le hbdd ⟨z, rfl⟩) (x + c * τ)
        simpa using this
      have hL'_le : L' ≤ L := le_csInf hne (by rintro _ ⟨x, rfl⟩; exact hge_all x)
      linarith
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlt_inf : sInf (Set.range φ) < ε := by
      change L < ε; rw [hL_zero]; exact hε
    obtain ⟨_, ⟨x₀, rfl⟩, hlt⟩ := (csInf_lt_iff hbdd hne).mp hlt_inf
    refine ⟨x₀, fun x hx ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hφ_mem x).1]
    exact (hφ_anti hx).trans_lt hlt
  exact ⟨hφ_cont, hbot, htop, hsol⟩

end NonlocalPropagation
