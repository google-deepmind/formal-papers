module

public import PaperLib.Probability.EmpiricalProcess.CubeTightness
public import PaperLib.Probability.SkorokhodSpace.Compactness
public import PaperLib.Probability.SkorokhodSpace.Cylindrical
public import PaperLib.Probability.SkorokhodSpace.UnitInterval
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Copula.Measure
import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Polish

/-!
# Davydov–Zitikis Spaces, Polish `SkorokhodD01`, and `TimeChangeLip01`

Axiomatizes Polish Davydov–Zitikis spaces `DavydovZitikisSpace l D` on `Cube01 l := Fin l → I`,
proves `SkorokhodD01` is Polish (`DavydovZitikisSpace 1`), and develops the bi-Lipschitz
time-change group `TimeChangeLip01` with log-slope norm and piecewise-linear node interpolation in
support of the triangular-array multivariate empirical functional CLT (`CubeFunctionalCLT`).

## Main declarations

- `ProbabilityTheory.DavydovZitikisSpace`, `ProbabilityTheory.DavydovZitikisSpace.supNormD`,
  `ProbabilityTheory.DavydovZitikisSpace.lipschitzWith_ofContinuous`,
  `ProbabilityTheory.DavydovZitikisSpace.measurable_supNormD`,
  `ProbabilityTheory.DavydovZitikisSpace.continuousAt_supNormD_ofContinuous`,
  `ProbabilityTheory.cubeEmpiricalCdfD`, `ProbabilityTheory.cubeEmpiricalProcessD`,
  `ProbabilityTheory.measurable_cubeEmpiricalProcessD`.
- `ProbabilityTheory.SkorokhodD01.instPolishSpace`, `ProbabilityTheory.isCadlagOnIcc_cubeCdf_one`,
  `ProbabilityTheory.instDavydovZitikisSpaceSkorokhodD01`.
- `ProbabilityTheory.TimeChangeLip01`, `ProbabilityTheory.TimeChangeLip01.logSlopeNorm`,
  `ProbabilityTheory.TimeChangeLip01.logSlopeNorm_inv`,
  `ProbabilityTheory.TimeChangeLip01.logSlopeNorm_mul_le`,
  `ProbabilityTheory.TimeChangeLip01.abs_sub_le_exp_logSlopeNorm_sub_one`,
  `ProbabilityTheory.TimeChangeLip01.pwLinearFun`,
  `ProbabilityTheory.TimeChangeLip01.pwLinearTimeChangeLip01`,
  `ProbabilityTheory.TimeChangeLip01.pwLinearTimeChangeLip01_apply_node`,
  `ProbabilityTheory.TimeChangeLip01.logSlopeNorm_pwLinearTimeChangeLip01_le`.

## References

* Youri Davydov, Arkady Tempelman, *Randomized limit theorems for stationary ergodic random
  processes and fields*, arXiv:2201.08981 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

private lemma eq_of_forall_pos_abs_sub_lt {a b : ℝ} (h : ∀ ε > 0, |a - b| < ε) : a = b :=
  sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ (h ε hε).le.trans (by linarith)) (abs_nonneg _)))

/-! ### 1. Davydov–Zitikis Spaces and General Calculus -/

section DavydovZitikis

/-- A **Davydov–Zitikis space** on `Cube01 l` is a Polish real vector space with linear point
evaluations `eval`, canonical embeddings of `C(Cube01 l, ℝ)` and finite-measure CDFs `cubeCdf ν`,
cylindrical-Borel measurability equivalence, uniform-norm metric dominance, and uniform convergence
upon metric convergence to any continuous limit. -/
class DavydovZitikisSpace (l : outParam ℕ) (D : Type*) [MetricSpace D] [MeasurableSpace D]
    [BorelSpace D] extends AddCommGroup D, Module ℝ D where
  /-- The underlying metric topology on `D` is Polish. -/
  polishSpace : PolishSpace D
  /-- Canonical embedding of `C(Cube01 l, ℝ)` into `D`. -/
  ofContinuous : C(Cube01 l, ℝ) → D
  /-- Realization of `cubeCdf ν` in `D`. -/
  ofMeasureCdf : (ν : Measure (Cube01 l)) → [IsFiniteMeasure ν] → D
  /-- Point evaluation of `u : D` at `x : Cube01 l`. -/
  eval : D → Cube01 l → ℝ
  /-- Lipschitz constant relating the metric on `D` to the uniform norm. -/
  distBoundConst : ℝ
  /-- Nonnegativity of `distBoundConst`. -/
  distBoundConst_nonneg : 0 ≤ distBoundConst
  /-- Additivity of `eval`. -/
  eval_add : ∀ u v x, eval (u + v) x = eval u x + eval v x
  /-- Scalar homogeneity of `eval`. -/
  eval_smul : ∀ (c : ℝ) u x, eval (c • u) x = c * eval u x
  /-- Injectivity of `eval`. -/
  eval_injective : Function.Injective eval
  /-- Uniform boundedness of `eval u`. -/
  bddAbove_range_abs_eval : ∀ u : D, BddAbove (Set.range fun x : Cube01 l ↦ |eval u x|)
  /-- Fixed countable subset `S ⊆ Cube01 l` determining the supremum norm of every `u : D`. -/
  exists_countable_sup_abs_eval : ∃ S : Set (Cube01 l), S.Countable ∧
    ∀ u : D, sSup (Set.range fun x : Cube01 l ↦ |eval u x|) =
      sSup (Set.range fun x : S ↦ |eval u x.val|)
  /-- Compatibility of `eval` with `ofContinuous`. -/
  eval_ofContinuous : ∀ (f : C(Cube01 l, ℝ)) (x : Cube01 l), eval (ofContinuous f) x = f x
  /-- Compatibility of `eval` with `ofMeasureCdf`. -/
  eval_ofMeasureCdf : ∀ (ν : Measure (Cube01 l)) [IsFiniteMeasure ν] (x : Cube01 l),
    eval (ofMeasureCdf ν) x = cubeCdf ν x
  /-- Borel equals cylindrical $\sigma$-algebra on `D`. -/
  measurableSpace_eq_cylindrical : (inferInstance : MeasurableSpace D) =
    ⨆ x : Cube01 l, MeasurableSpace.comap (fun u : D ↦ eval u x) inferInstance
  /-- Uniform-norm dominance of the metric on `D`. -/
  dist_le_const_mul_sSup : ∀ u v : D,
    dist u v ≤ distBoundConst * sSup (Set.range fun x : Cube01 l ↦ |eval u x - eval v x|)
  /-- Metric convergence to `ofContinuous f` implies uniform convergence of `eval (u n)` to `f`. -/
  tendstoUniformly_of_tendsto_ofContinuous : ∀ {u : ℕ → D} {f : C(Cube01 l, ℝ)},
    Tendsto u atTop (𝓝 (ofContinuous f)) → TendstoUniformly (fun n ↦ eval (u n)) f atTop

attribute [instance] DavydovZitikisSpace.polishSpace

namespace DavydovZitikisSpace

variable {l : ℕ} {D : Type*} [MetricSpace D] [MeasurableSpace D] [BorelSpace D]
  [DavydovZitikisSpace l D]

lemma measurable_iff_eval {Ω : Type*} [MeasurableSpace Ω] (Φ : Ω → D) :
    Measurable Φ ↔ ∀ x : Cube01 l, Measurable fun ω ↦ eval (Φ ω) x := by
  simp only [measurable_iff_comap_le]
  change MeasurableSpace.comap Φ (inferInstance : MeasurableSpace D) ≤ _ ↔ _
  rw [measurableSpace_eq_cylindrical (l := l) (D := D), MeasurableSpace.comap_iSup, iSup_le_iff]
  exact forall_congr' fun x ↦ by rw [MeasurableSpace.comap_comp]; rfl

@[simp] lemma eval_zero (x : Cube01 l) : eval (0 : D) x = 0 := by
  simpa using eval_smul (0 : ℝ) (0 : D) x

@[simp] lemma eval_neg (u : D) (x : Cube01 l) : eval (-u) x = -eval u x := by
  simpa using eval_smul (-1 : ℝ) u x

@[simp] lemma eval_sub (u v : D) (x : Cube01 l) : eval (u - v) x = eval u x - eval v x := by
  rw [sub_eq_add_neg, eval_add, eval_neg, sub_eq_add_neg]

lemma eval_sum {ι : Type*} (s : Finset ι) (u : ι → D) (x : Cube01 l) :
    eval (∑ i ∈ s, u i) x = ∑ i ∈ s, eval (u i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, eval_add, ih, Finset.sum_insert ha]

/-- Every Davydov–Zitikis space is nontrivial (witnessed by `ofContinuous 1 ≠ 0`). -/
instance instNontrivial : Nontrivial D := ⟨⟨ofContinuous 1, 0, fun h ↦ by
  have h0 := congrArg (fun u : D ↦ eval u 0) h; simp [eval_ofContinuous] at h0⟩⟩

/-- The uniform supremum norm `‖u‖_∞ = sup_{x ∈ [0, 1]^l} |eval u x|` on `D`. -/
def supNormD (u : D) : ℝ := sSup (Set.range fun x : Cube01 l ↦ |eval u x|)

lemma supNormD_def (u : D) : supNormD u = sSup (Set.range fun x : Cube01 l ↦ |eval u x|) := rfl

lemma supNormD_nonneg (u : D) : 0 ≤ supNormD u :=
  le_csSup_of_le (bddAbove_range_abs_eval u) ⟨0, rfl⟩ (abs_nonneg _)

lemma abs_eval_le_supNormD (u : D) (x : Cube01 l) : |eval u x| ≤ supNormD u :=
  le_csSup (bddAbove_range_abs_eval u) ⟨x, rfl⟩

lemma supNormD_le {u : D} {B : ℝ} (hB : ∀ x : Cube01 l, |eval u x| ≤ B) : supNormD u ≤ B :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hB x)

@[simp] lemma supNormD_ofContinuous (f : C(Cube01 l, ℝ)) :
    supNormD (ofContinuous f : D) = ‖f‖ := le_antisymm
  (supNormD_le fun x ↦ eval_ofContinuous (D := D) f x ▸ ContinuousMap.norm_coe_le_norm f x)
  ((ContinuousMap.norm_le _ (supNormD_nonneg (ofContinuous f : D))).mpr fun x ↦ by
    simpa [eval_ofContinuous] using abs_eval_le_supNormD (ofContinuous f : D) x)

/-- `ofContinuous : C(Cube01 l, ℝ) → D` is `distBoundConst`-Lipschitz. -/
lemma lipschitzWith_ofContinuous :
    LipschitzWith ⟨distBoundConst (D := D), distBoundConst_nonneg (D := D)⟩
      (ofContinuous : C(Cube01 l, ℝ) → D) :=
  lipschitzWith_iff_dist_le_mul.mpr fun f g ↦ (dist_le_const_mul_sSup _ _).trans <|
    mul_le_mul_of_nonneg_left (csSup_le (Set.range_nonempty _) <| by
      rintro _ ⟨x, rfl⟩; simpa [eval_ofContinuous, Real.dist_eq] using
        ContinuousMap.dist_apply_le_dist (f := f) (g := g) x) (distBoundConst_nonneg (D := D))

@[continuity, fun_prop]
lemma continuous_ofContinuous : Continuous (ofContinuous : C(Cube01 l, ℝ) → D) :=
  lipschitzWith_ofContinuous.continuous

/-- The uniform norm `supNormD` is Borel measurable on any Davydov–Zitikis space. -/
theorem measurable_supNormD : Measurable (supNormD : D → ℝ) := by
  obtain ⟨S, hS_cnt, hS_eq⟩ := exists_countable_sup_abs_eval (l := l) (D := D)
  have : Countable S := hS_cnt.to_subtype
  have heq : (supNormD : D → ℝ) = fun u ↦ (⨆ x : S, ENNReal.ofReal |eval u x.val|).toReal := by
    ext u; obtain ⟨B, hB⟩ := bddAbove_range_abs_eval u
    have h_top : (⨆ x : S, ENNReal.ofReal |eval u x.val|) ≠ ⊤ := ne_top_of_le_ne_top
      ENNReal.ofReal_ne_top <| iSup_le fun y ↦ ENNReal.ofReal_le_ofReal
          (abs_eval_le_supNormD u y.val)
    have h_en : ENNReal.ofReal (supNormD u) = ⨆ x : S, ENNReal.ofReal |eval u x.val| := by
      rw [supNormD_def, hS_eq u]; refine le_antisymm ?_ (iSup_le fun x ↦ ENNReal.ofReal_le_ofReal
        (le_csSup ⟨B, fun _ ⟨y, hy⟩ ↦ hy ▸ hB ⟨y.val, rfl⟩⟩ ⟨x, rfl⟩))
      rcases isEmpty_or_nonempty S with _ | _
      · rw [Set.range_eq_empty, Real.sSup_empty, ENNReal.ofReal_zero]; exact bot_le
      · exact (ENNReal.ofReal_le_iff_le_toReal h_top).mpr <| csSup_le (Set.range_nonempty _)
          fun _ ⟨x, hx⟩ ↦ hx ▸ (ENNReal.ofReal_le_iff_le_toReal h_top).mp
            (le_iSup (fun y : S ↦ ENNReal.ofReal |eval u y.val|) x)
    rw [← h_en, ENNReal.toReal_ofReal (supNormD_nonneg u)]
  rw [heq]; exact ENNReal.measurable_toReal.comp <| Measurable.iSup fun x ↦
    ENNReal.measurable_ofReal.comp <| continuous_abs.measurable.comp
      (((measurable_iff_eval (id : D → D)).mp measurable_id) x.val)

/-- `supNormD` is continuous at `ofContinuous f` for every `f : C(Cube01 l, ℝ)`. -/
theorem continuousAt_supNormD_ofContinuous (f : C(Cube01 l, ℝ)) :
    ContinuousAt (supNormD : D → ℝ) (ofContinuous f) := by
  by_contra hnot; rw [Metric.continuousAt_iff] at hnot; push Not at hnot
  obtain ⟨ε, hε, hstep⟩ := hnot
  choose u hu_dist hu_eps using fun n : ℕ ↦ hstep (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hu_tend : Tendsto u atTop (𝓝 (ofContinuous f)) := Metric.tendsto_atTop.mpr fun δ hδ ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    exact ⟨N, fun n hn ↦ (hu_dist n).trans <| (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN⟩
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_of_tendsto_ofContinuous hu_tend) (ε / 2)
    (half_pos hε)).exists_forall_of_atTop
  have hpt (x : Cube01 l) : |eval (u N) x - f x| < ε / 2 := by
    simpa [Real.dist_eq, dist_comm] using hN N le_rfl x
  have hdiff : |supNormD (u N) - supNormD (ofContinuous f : D)| ≤ ε / 2 := by
    rw [supNormD_ofContinuous (D := D), abs_sub_le_iff]
    refine ⟨sub_le_iff_le_add.mpr (supNormD_le fun x ↦ ?_), sub_le_iff_le_add.mpr
      ((ContinuousMap.norm_le _ (add_nonneg (half_pos hε).le (supNormD_nonneg (u N)))).mpr
        fun x ↦ ?_)⟩
    · linarith [hpt x, abs_sub_abs_le_abs_sub (eval (u N) x) (f x),
        Real.norm_eq_abs (f x) ▸ ContinuousMap.norm_coe_le_norm f x]
    · rw [Real.norm_eq_abs]; linarith [hpt x, abs_sub_abs_le_abs_sub (f x) (eval (u N) x),
        abs_sub_comm (f x) (eval (u N) x), abs_eval_le_supNormD (u N) x]
  have hge := hu_eps N; rw [Real.dist_eq] at hge; linarith

end DavydovZitikisSpace

/-- The empirical cube distribution function realized as an element of `D`. -/
def cubeEmpiricalCdfD {l : ℕ} (D : Type*) [MetricSpace D] [MeasurableSpace D] [BorelSpace D]
    [DavydovZitikisSpace l D] {Ω : Type*} (k : ℕ) (Y : ℕ → Ω → Cube01 l) (ω : Ω) : D :=
  (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, DavydovZitikisSpace.ofMeasureCdf (Measure.dirac (Y i ω))

/-- The centered multivariate empirical process $\mathcal{V}_{k, Y, \nu}(\omega) \in D$. -/
def cubeEmpiricalProcessD {l : ℕ} (D : Type*) [MetricSpace D] [MeasurableSpace D] [BorelSpace D]
    [DavydovZitikisSpace l D] {Ω : Type*} (k : ℕ) (Y : ℕ → Ω → Cube01 l)
    (ν : Measure (Cube01 l)) [IsFiniteMeasure ν] (ω : Ω) : D :=
  √(k : ℝ) • (cubeEmpiricalCdfD D k Y ω - DavydovZitikisSpace.ofMeasureCdf ν)

@[simp] lemma eval_cubeEmpiricalProcessD {l : ℕ} (D : Type*) [MetricSpace D] [MeasurableSpace D]
    [BorelSpace D] [DavydovZitikisSpace l D] {Ω : Type*} (k : ℕ) (Y : ℕ → Ω → Cube01 l)
    (ν : Measure (Cube01 l)) [IsFiniteMeasure ν] (ω : Ω) (x : Cube01 l) :
    DavydovZitikisSpace.eval (cubeEmpiricalProcessD D k Y ν ω) x =
      cubeEmpiricalProcess k Y (cubeCdf ν) ω x := by
  simp only [cubeEmpiricalProcessD, cubeEmpiricalCdfD, DavydovZitikisSpace.eval_smul,
    DavydovZitikisSpace.eval_sub, DavydovZitikisSpace.eval_sum,
    DavydovZitikisSpace.eval_ofMeasureCdf, cubeCdf_dirac, cubeEmpiricalProcess_def,
    cubeEmpiricalCdf_def]

/-- Borel measurability of `cubeEmpiricalProcessD` from measurability of `Y i` (`i < k`). -/
theorem measurable_cubeEmpiricalProcessD {l : ℕ} (D : Type*) [MetricSpace D] [MeasurableSpace D]
    [BorelSpace D] [DavydovZitikisSpace l D] {Ω : Type*} [MeasurableSpace Ω] (k : ℕ)
    {Y : ℕ → Ω → Cube01 l} (hY : ∀ i < k, Measurable (Y i))
    (ν : Measure (Cube01 l)) [IsFiniteMeasure ν] :
    Measurable (cubeEmpiricalProcessD D k Y ν) := by
  refine (DavydovZitikisSpace.measurable_iff_eval (l := l) (D := D) _).mpr fun x ↦ ?_
  simp_rw [eval_cubeEmpiricalProcessD, cubeEmpiricalProcess_def, cubeEmpiricalCdf_def]
  exact measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun i hi ↦
    (measurable_cubeQuadrantIndicator x).comp (hY i (Finset.mem_range.mp hi)))).sub
      measurable_const)

end DavydovZitikis

/-! ### 2. Polishness and Davydov–Zitikis Instance for `SkorokhodD01` -/

section SkorokhodD01Polish

private lemma exists_delta_forall_skorokhodStepModulus_le (g : ℕ → SkorokhodD01)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) : ∃ δ > 0, ∀ k < N, skorokhodStepModulus (g k) δ ≤ ε := by
  induction N with
  | zero => exact ⟨1, one_pos, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
  | succ N ih =>
    obtain ⟨δ₁, hδ₁, h1⟩ := ih
    obtain ⟨k, t, ht0, ht1, hmono, hosc⟩ := SkorokhodD01.exists_osc_partition (g N) hε
    let gap : ℝ := Finset.univ.inf' Finset.univ_nonempty
      fun j : Fin (k + 1) ↦ (t j.succ : ℝ) - (t j.castSucc : ℝ)
    have hgap : 0 < gap :=
      (Finset.lt_inf'_iff _).mpr fun j _ ↦ sub_pos.mpr (hmono j.castSucc_lt_succ)
    have h2 : skorokhodStepModulus (g N) (gap / 2) ≤ ε :=
      skorokhodStepModulus_le_of_partition hε.le ht0 ht1 (fun j ↦ by
        have hj := Finset.inf'_le (fun j : Fin (k + 1) ↦
          (t j.succ : ℝ) - (t j.castSucc : ℝ)) (Finset.mem_univ j)
        change gap ≤ _ at hj; linarith) fun j u v hu1 hu2 hv1 hv2 ↦ (hosc j u v hu1 hu2 hv1 hv2).le
    exact ⟨min δ₁ (gap / 2), lt_min hδ₁ (half_pos hgap), fun k hk ↦
      (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
        (fun hlt ↦ (skorokhodStepModulus_mono _ (min_le_left _ _)).trans (h1 k hlt))
        (fun heq ↦ heq ▸ (skorokhodStepModulus_mono _ (min_le_right _ _)).trans h2)⟩

/-- The univariate Skorokhod space `(SkorokhodD01, d_{J_1})` is a Polish space. -/
instance SkorokhodD01.instPolishSpace : PolishSpace SkorokhodD01 := by
  let ι : SkorokhodD01 → UniformSpace.Completion SkorokhodD01 := (↑)
  have hsep : SeparableSpace (UniformSpace.Completion SkorokhodD01) :=
    UniformSpace.Completion.denseRange_coe.separableSpace
      UniformSpace.Completion.coe_isometry.continuous
  let U : ℕ → Set (UniformSpace.Completion SkorokhodD01) := fun m ↦
    ⋃ (g : SkorokhodD01) (δ : ℝ) (r : ℝ) (_ : 0 < δ ∧ δ < 1 / 2) (_ : 0 < r ∧ r < δ / 4)
      (_ : skorokhodStepModulus g δ + 2 * r < (1 / 2 : ℝ) ^ (m + 1)), Metric.ball (ι g) r
  have hU_open (m : ℕ) : IsOpen (U m) := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
    isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
      Metric.isOpen_ball
  have hrange_eq : Set.range ι = ⋂ m : ℕ, U m := by
    ext z; constructor
    · rintro ⟨f, rfl⟩; refine Set.mem_iInter.mpr fun m ↦ ?_
      obtain ⟨k, t, ht0, ht1, hmono, hosc⟩ :=
        SkorokhodD01.exists_osc_partition f (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 2))
      let gap : ℝ := Finset.univ.inf' Finset.univ_nonempty
        fun j : Fin (k + 1) ↦ (t j.succ : ℝ) - (t j.castSucc : ℝ)
      have hgap : 0 < gap :=
        (Finset.lt_inf'_iff _).mpr fun j _ ↦ sub_pos.mpr (hmono j.castSucc_lt_succ)
      let δ := min (gap / 2) (1 / 4); let r := min (δ / 8) ((1 / 2 : ℝ) ^ (m + 4))
      have hδ : 0 < δ := lt_min (half_pos hgap) (by norm_num)
      have hr : 0 < r := lt_min (by positivity) (by positivity)
      have hmod : skorokhodStepModulus f δ ≤ (1 / 2 : ℝ) ^ (m + 2) :=
        skorokhodStepModulus_le_of_partition (by positivity) ht0 ht1
          (fun j ↦ (min_le_left _ _).trans_lt <| by
            have hj := Finset.inf'_le (fun j : Fin (k + 1) ↦
              (t j.succ : ℝ) - (t j.castSucc : ℝ)) (Finset.mem_univ j)
            change gap ≤ _ at hj; linarith)
          fun j u v hu1 hu2 hv1 hv2 ↦ (hosc j u v hu1 hu2 hv1 hv2).le
      have hsum_lt : skorokhodStepModulus f δ + 2 * r < (1 / 2 : ℝ) ^ (m + 1) := by
        have hr_pow : r ≤ (1 / 2 : ℝ) ^ (m + 4) := min_le_right _ _
        have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
        have hlt : (1 / 2 : ℝ) ^ (m + 2) + 2 * (1 / 2 : ℝ) ^ (m + 4) < (1 / 2 : ℝ) ^ (m + 1) := by
          rw [pow_add, pow_add, pow_add]; nlinarith
        linarith
      simp only [U, Set.mem_iUnion]
      exact ⟨f, δ, r, ⟨hδ, (min_le_right _ _).trans_lt (by norm_num)⟩,
        ⟨hr, (min_le_left _ _).trans_lt (by linarith)⟩, hsum_lt, Metric.mem_ball_self hr⟩
    · intro hz
      have hm_ex : ∀ m : ℕ, ∃ (g : SkorokhodD01) (δ r : ℝ), (0 < δ ∧ δ < 1 / 2) ∧
          (0 < r ∧ r < δ / 4) ∧ skorokhodStepModulus g δ + 2 * r < (1 / 2 : ℝ) ^ (m + 1) ∧
          z ∈ Metric.ball (ι g) r := fun m ↦ by
        have hm := Set.mem_iInter.mp hz m; simp only [U, Set.mem_iUnion, exists_prop] at hm
        obtain ⟨g, δ, r, h1, h2, h3, h4⟩ := hm; exact ⟨g, δ, r, h1, h2, h3, h4⟩
      choose g δ r hδ_bds hr_bds hmod_lt hball using hm_ex
      have hι_tend : Tendsto (fun m ↦ ι (g m)) atTop (𝓝 z) :=
        Metric.tendsto_atTop.mpr fun ε hε ↦ by
          obtain ⟨M, hM⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
            (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 2)).eventually
            (gt_mem_nhds hε) |>.exists_forall_of_atTop
          refine ⟨M, fun m hm ↦ ?_⟩
          have hr_pow : r m < (1 / 2 : ℝ) ^ (m + 2) := by
            have := skorokhodStepModulus_nonneg (g m) (δ m)
            rw [pow_succ (1 / 2 : ℝ) (m + 1)]; linarith [hmod_lt m]
          rw [dist_comm]; exact (Metric.mem_ball.mp (hball m)).trans (hr_pow.trans (hM m hm))
      have hK_bdd : ∃ M : ℝ, ∀ f ∈ closure (Set.range g), supAbsFunctional f ≤ M := by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hι_tend 1 one_pos
        let M₀ := Finset.sup' (Finset.range (N + 1)) (by simp) fun k ↦ supAbsFunctional (g k)
        refine ⟨M₀ + 2, fun f hf ↦ closure_minimal (by
          rintro _ ⟨k, rfl⟩; rcases le_or_gt k N with hle | hlt
          · exact (Finset.le_sup' (fun j ↦ supAbsFunctional (g j))
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).trans (by linarith)
          · have hd : dist (g k) (g N) < 2 := by
              rw [← UniformSpace.Completion.coe_isometry.dist_eq]
              exact (dist_triangle (ι (g k)) z (ι (g N))).trans_lt
                (by rw [dist_comm z]; linarith [hN k hlt.le, hN N le_rfl])
            have hlip := lipschitzWith_supAbsFunctional.dist_le_mul (g k) (g N)
            rw [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
            have hGN := Finset.le_sup' (fun j ↦ supAbsFunctional (g j))
              (Finset.mem_range.mpr (Nat.lt_succ_self N))
            exact (sub_le_iff_le_add.mp (abs_le.mp hlip).2).trans (by linarith [hd.le]))
          (isClosed_Iic.preimage continuous_supAbsFunctional) hf⟩
      obtain ⟨M, hM⟩ := hK_bdd
      have hK_mod : ∀ ε > 0, ∃ δ' > 0,
          ∀ f ∈ closure (Set.range g), skorokhodStepModulus f δ' < ε := fun ε hε ↦ by
        obtain ⟨m, hm_pow⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)).eventually
          (gt_mem_nhds (half_pos hε))).exists
        dsimp only [Function.comp_def] at hm_pow
        obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hι_tend (r m - dist z (ι (g m)))
          (sub_pos.mpr (Metric.mem_ball.mp (hball m)))
        obtain ⟨δ_fin, hδ_fin_pos, hδ_fin_le⟩ :=
          exists_delta_forall_skorokhodStepModulus_le g (half_pos hε) K₀
        let δ₁ := min (δ m / 2) (min δ_fin (1 / 4))
        have hδ₁ : 0 < δ₁ := lt_min (half_pos (hδ_bds m).1) (lt_min hδ_fin_pos (by norm_num))
        refine ⟨δ₁ / 2, half_pos hδ₁, fun f hf ↦ ?_⟩
        have hη : 0 < min (δ₁ / 16) (ε / 8) := lt_min (by positivity) (by positivity)
        obtain ⟨_, ⟨k, rfl⟩, hfk⟩ := Metric.mem_closure_iff.mp hf _ hη
        have hgk : skorokhodStepModulus (g k) δ₁ ≤ ε / 2 := by
          rcases lt_or_ge k K₀ with hlt | hge
          · exact (skorokhodStepModulus_mono _
              ((min_le_right _ _).trans (min_le_left _ _))).trans (hδ_fin_le k hlt)
          · have hd_km : dist (g m) (g k) < r m := by
              rw [← UniformSpace.Completion.coe_isometry.dist_eq]
              have h1 := dist_triangle (ι (g m)) z (ι (g k))
              rw [dist_comm (ι (g m)) z, dist_comm z (ι (g k))] at h1; linarith [hK₀ k hge]
            exact (skorokhodStepModulus_mono _ (min_le_left _ _)).trans
              ((skorokhodStepModulus_le_of_dist_lt (hr_bds m).1 (hr_bds m).2
                ((hδ_bds m).2.trans (by norm_num)) hd_km).trans (by linarith [hmod_lt m, hm_pow]))
        have hlt_r : min (δ₁ / 16) (ε / 8) < δ₁ / 4 := (min_le_left _ _).trans_lt (by linarith)
        have hlt_one : δ₁ < 1 :=
          (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
        linarith [skorokhodStepModulus_le_of_dist_lt hη hlt_r hlt_one
          (dist_comm f (g k) ▸ hfk), min_le_right (δ₁ / 16) (ε / 8)]
      obtain ⟨f, _, φ, hφ_mono, hφ_tend⟩ := (isCompact_of_supAbs_le_and_stepModulus
        isClosed_closure hM hK_mod).isSeqCompact fun m ↦ subset_closure ⟨m, rfl⟩
      exact ⟨f, tendsto_nhds_unique
        ((UniformSpace.Completion.coe_isometry.continuous.continuousAt.tendsto).comp hφ_tend)
        (hι_tend.comp hφ_mono.tendsto_atTop)⟩
  have hpol_range : PolishSpace (Set.range ι) :=
    (hrange_eq ▸ IsGδ.iInter fun m ↦ (hU_open m).isGδ).polishSpace
  exact UniformSpace.Completion.coe_isometry.isEmbedding.toHomeomorph.isClosedEmbedding.polishSpace

lemma isCadlagOnIcc_cubeCdf_one (ν : Measure (Cube01 1)) [IsFiniteMeasure ν] :
    IsCadlagOnIcc (fun t : I ↦ cubeCdf ν (fun _ : Fin 1 ↦ t)) := by
  let f : I → ℝ := fun t ↦ cubeCdf ν (fun _ : Fin 1 ↦ t)
  have hf_mono : Monotone f := fun _ _ hab ↦ monotone_cubeCdf ν fun _ ↦ hab
  refine ⟨fun t ht ↦ Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_, fun t ht ↦ ?_⟩
  · let s : ℕ → I := fun n ↦ ⟨min 1 ((t : ℝ) + 1 / ((n : ℝ) + 1)),
      le_min zero_le_one (by linarith [t.property.1, Nat.one_div_pos_of_nat (α := ℝ) (n := n)]),
      min_le_left _ _⟩
    have hs_tend : Tendsto (fun n ↦ (s n : ℝ)) atTop (𝓝 (t : ℝ)) := by
      simpa [s, min_eq_right t.property.2] using (tendsto_const_nhds (x := (1 : ℝ))).min
        ((tendsto_const_nhds (x := (t : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat)
    have hInter : (⋂ n : ℕ, cubeQuadrant (fun _ : Fin 1 ↦ s n)) =
        cubeQuadrant (fun _ : Fin 1 ↦ t) := by
      ext z; simp only [Set.mem_iInter, mem_cubeQuadrant, Fin.forall_fin_one, ← Subtype.coe_le_coe]
      exact ⟨fun h ↦ le_of_tendsto_of_tendsto' tendsto_const_nhds hs_tend h,
        fun h n ↦ h.trans (le_min unitInterval.le_one' (le_add_of_nonneg_right (by positivity)))⟩
    have ht_enn := tendsto_measure_iInter_atTop
      (fun n ↦ (measurableSet_cubeQuadrant (fun _ : Fin 1 ↦ s n)).nullMeasurableSet)
      (fun _ _ hmn ↦ cubeQuadrant_mono fun _ ↦ Subtype.coe_le_coe.mp <| min_le_min_left 1 <|
        add_le_add_right (one_div_le_one_div_of_le (by positivity) (by gcongr)) _)
      ⟨0, measure_ne_top ν _⟩
    rw [hInter] at ht_enn
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (show Tendsto (fun n ↦ f (s n)) atTop (𝓝 (f t)) by
      simpa only [Function.comp_def, ← measureReal_def, ← cubeCdf_def] using
        (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp ht_enn) ε hε
    refine ⟨min (1 - (t : ℝ)) (1 / ((N : ℝ) + 1)), lt_min (sub_pos.mpr ht) (by positivity),
      fun u htu hud ↦ ?_⟩
    have hu_le : u ≤ s N := Subtype.coe_le_coe.mp <| le_min u.property.2
      (by linarith [(abs_lt.mp hud).2, min_le_right (1 - (t : ℝ)) (1 / ((N : ℝ) + 1))])
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hf_mono htu.le))]
    linarith [(abs_lt.mp (Real.dist_eq (f (s N)) (f t) ▸ hN N le_rfl)).2, hf_mono hu_le]
  · refine ⟨sSup (f '' Set.Iio t), Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, ha_gt⟩ := exists_lt_of_lt_csSup
      (⟨f 0, 0, ht, rfl⟩ : (f '' Set.Iio t).Nonempty) (sub_lt_self _ hε)
    refine ⟨(t : ℝ) - (a : ℝ), sub_pos.mpr ha, fun u hut hud ↦ ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq] at hud
    have hleL : f u ≤ sSup (f '' Set.Iio t) :=
      le_csSup ⟨f 1, by rintro _ ⟨b, _, rfl⟩; exact hf_mono b.property.2⟩ ⟨u, hut, rfl⟩
    have hfa : f a ≤ f u := hf_mono (Subtype.coe_le_coe.mp (by linarith [(abs_lt.mp hud).1]))
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hleL)]
    change sSup (f '' Set.Iio t) - f u < ε; linarith [ha_gt, hfa]

/-- Canonical `DavydovZitikisSpace 1 SkorokhodD01` instance for the univariate Skorokhod space. -/
instance instDavydovZitikisSpaceSkorokhodD01 : DavydovZitikisSpace 1 SkorokhodD01 where
  polishSpace := SkorokhodD01.instPolishSpace
  ofContinuous f := SkorokhodD01.ofContinuous
    ⟨fun t ↦ f (fun _ ↦ t), f.continuous.comp (continuous_pi fun _ ↦ continuous_id)⟩
  ofMeasureCdf ν := ⟨fun t : I ↦ cubeCdf ν (fun _ : Fin 1 ↦ t), isCadlagOnIcc_cubeCdf_one ν⟩
  eval u x := u (x 0)
  distBoundConst := 1
  distBoundConst_nonneg := zero_le_one
  eval_add _ _ _ := rfl
  eval_smul _ _ _ := rfl
  eval_injective _ _ h := by ext t; simpa using congrFun h (fun _ : Fin 1 ↦ t)
  bddAbove_range_abs_eval u := by
    obtain ⟨B, hB⟩ := u.isCadlag.exists_abs_le; exact ⟨B, by rintro _ ⟨x, rfl⟩; exact hB (x 0)⟩
  exists_countable_sup_abs_eval := by
    let S : Set (Cube01 1) := {x | (x 0 : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) ∪ {(1 : ℝ)}}
    refine ⟨S, ((Set.countable_range _).union (Set.countable_singleton _)).preimage
      (Subtype.coe_injective.comp (Equiv.funUnique (Fin 1) I).injective), fun u ↦ ?_⟩
    obtain ⟨B, hB⟩ := u.isCadlag.exists_abs_le
    have hbddS : BddAbove (Set.range fun y : S ↦ |u (y.val 0)|) :=
      ⟨B, by rintro _ ⟨y, rfl⟩; exact hB (y.val 0)⟩
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
      (csSup_le ⟨_, ⟨⟨fun _ ↦ 1, by simp [S]⟩, rfl⟩⟩ <|
        by rintro _ ⟨y, rfl⟩; exact le_csSup ⟨B, by rintro _ ⟨x, rfl⟩; exact hB (x 0)⟩ ⟨y.val, rfl⟩)
    rintro _ ⟨x, rfl⟩; rcases eq_or_lt_of_le (x 0).property.2 with hx1 | hx1
    · change |u (x 0)| ≤ _; rw [show x 0 = 1 from Subtype.ext hx1]
      exact le_csSup hbddS ⟨⟨fun _ ↦ 1, by simp [S]⟩, rfl⟩
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hδ_lt⟩ :=
        Metric.tendsto_nhdsWithin_nhds.mp (u.isCadlag.tendsto_nhdsGT hx1) ε hε
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hx1 (lt_add_of_pos_right (x 0 : ℝ) hδ))
      let y : Cube01 1 := fun _ ↦
        ⟨(q : ℝ), (x 0).property.1.trans hq1.le, (hq2.trans_le (min_le_left _ _)).le⟩
      have hval : |u (y 0) - u (x 0)| < ε := by
        simpa [Real.dist_eq] using hδ_lt (show x 0 < y 0 from hq1) <| by
          change |(q : ℝ) - (x 0 : ℝ)| < δ; rw [abs_of_pos (sub_pos.mpr hq1)]
          exact sub_lt_iff_lt_add'.mpr (hq2.trans_le (min_le_right _ _))
      linarith [le_csSup hbddS ⟨⟨y, Set.mem_union_left _ ⟨q, rfl⟩⟩, rfl⟩,
        abs_sub_abs_le_abs_sub (u (x 0)) (u (y 0)), abs_sub_comm (u (x 0)) (u (y 0))]
  eval_ofContinuous f x := by
    have hx : (fun _ : Fin 1 ↦ x 0) = x := funext fun i ↦ by rw [Fin.eq_zero i]
    simp [SkorokhodD01.ofContinuous_apply, hx]
  eval_ofMeasureCdf := fun ν _ x ↦ by
    have hx : (fun _ : Fin 1 ↦ x 0) = x := funext fun i ↦ by rw [Fin.eq_zero i]
    simp [SkorokhodD01.mk_apply, hx]
  measurableSpace_eq_cylindrical := by
    rw [SkorokhodD01.instMeasurableSpace_eq_cylindricalMeasurableSpace,
      SkorokhodD01.cylindricalMeasurableSpace_def]
    exact le_antisymm (iSup_le fun t ↦ le_iSup_of_le (fun _ : Fin 1 ↦ t) le_rfl)
      (iSup_le fun x ↦ le_iSup_of_le (x 0) le_rfl)
  dist_le_const_mul_sSup u v := by
    obtain ⟨Bu, hBu⟩ := u.isCadlag.exists_abs_le; obtain ⟨Bv, hBv⟩ := v.isCadlag.exists_abs_le
    have hbdd : BddAbove (Set.range fun x : Cube01 1 ↦ |u (x 0) - v (x 0)|) :=
      ⟨Bu + Bv, by rintro _ ⟨x, rfl⟩; exact (abs_sub _ _).trans (add_le_add (hBu _) (hBv _))⟩
    rw [one_mul]
    exact dist_le_sup_abs u v (le_csSup_of_le hbdd ⟨0, rfl⟩ (abs_nonneg _)) fun t ↦
      le_csSup hbdd ⟨fun _ ↦ t, rfl⟩
  tendstoUniformly_of_tendsto_ofContinuous {u f} hu := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous
        (f.continuous.comp (continuous_pi fun _ ↦ continuous_id))) (ε / 2) (half_pos hε)
    filter_upwards [eventually_atTop.mpr
      (Metric.tendsto_atTop.mp hu (min δ (ε / 2)) (lt_min hδ (half_pos hε)))] with n hn x
    rw [SkorokhodD01.dist_eq] at hn
    obtain ⟨lam, hlam⟩ := exists_timeChange01_skorokhodJ1Cost_lt hn
    obtain ⟨t, ht⟩ := lam.surjective (x 0)
    have hlam_dist := (abs_timeChange_sub_le_skorokhodJ1Cost (u n) _ lam t).trans_lt
      (hlam.trans_le (min_le_left _ _))
    have hval_dist := (abs_apply_sub_le_skorokhodJ1Cost (u n) _ lam t).trans_lt
      (hlam.trans_le (min_le_right _ _))
    simp only [SkorokhodD01.ofContinuous_apply, ContinuousMap.coe_mk] at hval_dist
    have hf_dist : |f (fun _ ↦ t) - f (fun _ ↦ lam t)| < ε / 2 := by
      simpa [Real.dist_eq, dist_comm] using hδ_uc hlam_dist
    have hx_eq : (fun _ : Fin 1 ↦ lam t) = x := funext fun i ↦ by rw [Fin.eq_zero i, ht]
    rw [Real.dist_eq, ← ht, ← hx_eq]
    linarith [abs_sub_le (f fun _ ↦ lam t) (f fun _ ↦ t) (u n (lam t)),
      abs_sub_comm (f fun _ ↦ lam t) (f fun _ ↦ t), abs_sub_comm (f fun _ ↦ t) (u n (lam t))]

end SkorokhodD01Polish

/-! ### 3. Polish Multivariate Skorokhod Space `SkorokhodCube l` -/

section MultivariateSkorokhod

/-- Bi-Lipschitz order-preserving homeomorphisms of `[0, 1]`, used for Billingsley's `d₀` metric. -/
structure TimeChangeLip01 extends TimeChange01 where
  /-- Exponential log-slope bi-Lipschitz bound on `[0, 1]`. -/
  logLip : ∃ M : ℝ, 0 ≤ M ∧ ∀ s t : I, s ≤ t →
    Real.exp (-M) * ((t : ℝ) - (s : ℝ)) ≤ (toTimeChange01 t : ℝ) - (toTimeChange01 s : ℝ) ∧
    (toTimeChange01 t : ℝ) - (toTimeChange01 s : ℝ) ≤ Real.exp M * ((t : ℝ) - (s : ℝ))

namespace TimeChangeLip01

instance instFunLike : FunLike TimeChangeLip01 I I where
  coe lam := lam.toTimeChange01
  coe_injective lam mu h := by cases lam; cases mu; congr; exact DFunLike.coe_injective h

@[ext] lemma ext {lam mu : TimeChangeLip01} (h : ∀ t : I, lam t = mu t) : lam = mu :=
  DFunLike.ext lam mu h

lemma strictMono (lam : TimeChangeLip01) : StrictMono lam := lam.toTimeChange01.strictMono

lemma monotone (lam : TimeChangeLip01) : Monotone lam := lam.toTimeChange01.monotone

@[simp] lemma map_zero (lam : TimeChangeLip01) : lam 0 = 0 := lam.toTimeChange01.map_zero

@[simp] lemma map_one (lam : TimeChangeLip01) : lam 1 = 1 := lam.toTimeChange01.map_one

instance instOne : One TimeChangeLip01 :=
  ⟨⟨1, ⟨0, le_rfl, fun _ _ _ ↦ ⟨by simp, by simp⟩⟩⟩⟩

instance instInhabited : Inhabited TimeChangeLip01 := ⟨1⟩

@[simp] lemma one_apply (t : I) : (1 : TimeChangeLip01) t = t := rfl

instance instMul : Mul TimeChangeLip01 where
  mul lam mu := ⟨lam.toTimeChange01 * mu.toTimeChange01, by
    obtain ⟨M₁, hM₁, h1⟩ := lam.logLip; obtain ⟨M₂, hM₂, h2⟩ := mu.logLip
    refine ⟨M₁ + M₂, add_nonneg hM₁ hM₂, fun s t hst ↦ ?_⟩
    have ha := (h2 s t hst).1; have hb := (h2 s t hst).2
    have hc := (h1 (mu s) (mu t) (mu.monotone hst)).1
    have hd := (h1 (mu s) (mu t) (mu.monotone hst)).2
    change Real.exp (-(M₁ + M₂)) * ((t : ℝ) - (s : ℝ)) ≤
        (lam (mu t) : ℝ) - (lam (mu s) : ℝ) ∧
      (lam (mu t) : ℝ) - (lam (mu s) : ℝ) ≤ Real.exp (M₁ + M₂) * ((t : ℝ) - (s : ℝ))
    rw [neg_add, Real.exp_add, Real.exp_add]
    exact ⟨(show Real.exp (-M₁) * Real.exp (-M₂) * ((t : ℝ) - (s : ℝ)) =
        Real.exp (-M₁) * (Real.exp (-M₂) * ((t : ℝ) - (s : ℝ))) by ring) ▸
        (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le).trans hc,
      hd.trans ((mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq (by ring))⟩⟩

@[simp] lemma mul_apply (lam mu : TimeChangeLip01) (t : I) : (lam * mu) t = lam (mu t) := rfl

instance instInv : Inv TimeChangeLip01 where
  inv lam := ⟨lam.toTimeChange01⁻¹, by
    obtain ⟨M, hM, h1⟩ := lam.logLip; refine ⟨M, hM, fun s t hst ↦ ?_⟩
    have h := h1 (lam.toTimeChange01⁻¹ s) (lam.toTimeChange01⁻¹ t)
      (lam.toTimeChange01⁻¹.monotone hst)
    simp only [TimeChange01.apply_inv_apply] at h
    exact ⟨by rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀' (Real.exp_pos M)]; exact h.2,
      by rw [← div_le_iff₀' (Real.exp_pos M), div_eq_inv_mul, ← Real.exp_neg]; exact h.1⟩⟩

@[simp] lemma inv_apply_apply (lam : TimeChangeLip01) (t : I) : lam⁻¹ (lam t) = t :=
  lam.toTimeChange01.inv_apply_apply t

@[simp] lemma apply_inv_apply (lam : TimeChangeLip01) (t : I) : lam (lam⁻¹ t) = t :=
  lam.toTimeChange01.apply_inv_apply t

/-- Billingsley's log-slope norm `‖λ‖° = sup_{s < t} |log ((λ t - λ s)/(t - s))|`. -/
def logSlopeNorm (lam : TimeChangeLip01) : ℝ := ⨆ p : {p : I × I // p.1 < p.2},
  |Real.log (((lam p.val.2 : ℝ) - (lam p.val.1 : ℝ)) / ((p.val.2 : ℝ) - (p.val.1 : ℝ)))|

private instance : Nonempty {p : I × I // p.1 < p.2} := ⟨⟨(0, 1), zero_lt_one⟩⟩

private lemma abs_log_slope_le_of_logLip {lam : TimeChangeLip01} {M : ℝ}
    (h1 : ∀ s t : I, s ≤ t → Real.exp (-M) * ((t : ℝ) - (s : ℝ)) ≤ (lam t : ℝ) - (lam s : ℝ) ∧
      (lam t : ℝ) - (lam s : ℝ) ≤ Real.exp M * ((t : ℝ) - (s : ℝ)))
    {s t : I} (hst : s < t) :
    |Real.log (((lam t : ℝ) - (lam s : ℝ)) / ((t : ℝ) - (s : ℝ)))| ≤ M := by
  have hd : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr hst
  have hn : 0 < (lam t : ℝ) - (lam s : ℝ) := sub_pos.mpr (lam.strictMono hst)
  exact abs_le.mpr
    ⟨(Real.log_exp (-M)).symm.trans_le (Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ hd).mpr
      (h1 s t hst.le).1)),
    (Real.log_le_log (div_pos hn hd) ((div_le_iff₀ hd).mpr (h1 s t hst.le).2)).trans_eq
      (Real.log_exp M)⟩

lemma bddAbove_logSlopeNorm (lam : TimeChangeLip01) :
    BddAbove (Set.range fun p : {p : I × I // p.1 < p.2} ↦
      |Real.log (((lam p.val.2 : ℝ) - (lam p.val.1 : ℝ)) / ((p.val.2 : ℝ) - (p.val.1 : ℝ)))|) := by
  obtain ⟨M, _, h1⟩ :=
      lam.logLip; exact ⟨M, fun _ ⟨p, hp⟩ ↦ hp ▸ abs_log_slope_le_of_logLip h1 p.property⟩

lemma logSlopeNorm_nonneg (lam : TimeChangeLip01) : 0 ≤ logSlopeNorm lam :=
  le_ciSup_of_le (bddAbove_logSlopeNorm lam) ⟨(0, 1), zero_lt_one⟩ (abs_nonneg _)

@[simp] lemma logSlopeNorm_one : logSlopeNorm 1 = 0 := le_antisymm
  (ciSup_le fun ⟨⟨_, _⟩, h⟩ ↦ by simp [div_self (sub_pos.mpr (Subtype.coe_lt_coe.mpr h)).ne'])
  (logSlopeNorm_nonneg 1)

lemma logSlopeNorm_le {lam : TimeChangeLip01} {M : ℝ} (h : ∀ s t : I, s < t →
    |Real.log (((lam t : ℝ) - (lam s : ℝ)) / ((t : ℝ) - (s : ℝ)))| ≤ M) :
    logSlopeNorm lam ≤ M := ciSup_le fun ⟨⟨s, t⟩, hst⟩ ↦ h s t hst

lemma logSlopeNorm_le_of_logLip {lam : TimeChangeLip01} {M : ℝ}
    (h1 : ∀ s t : I, s ≤ t → Real.exp (-M) * ((t : ℝ) - (s : ℝ)) ≤ (lam t : ℝ) - (lam s : ℝ) ∧
      (lam t : ℝ) - (lam s : ℝ) ≤ Real.exp M * ((t : ℝ) - (s : ℝ))) :
    logSlopeNorm lam ≤ M := logSlopeNorm_le fun _ _ hst ↦ abs_log_slope_le_of_logLip h1 hst

lemma abs_log_slope_le {lam : TimeChangeLip01} {s t : I} (hst : s < t) :
    |Real.log (((lam t : ℝ) - (lam s : ℝ)) / ((t : ℝ) - (s : ℝ)))| ≤ logSlopeNorm lam :=
  le_ciSup (bddAbove_logSlopeNorm lam) ⟨(s, t), hst⟩

@[simp] lemma logSlopeNorm_inv (lam : TimeChangeLip01) : logSlopeNorm lam⁻¹ = logSlopeNorm lam :=
  le_antisymm
    (logSlopeNorm_le fun s t hst ↦ by
      rw [show ((lam⁻¹ t : ℝ) - (lam⁻¹ s : ℝ)) / ((t : ℝ) - (s : ℝ)) =
        (((lam (lam⁻¹ t) : ℝ) - (lam (lam⁻¹ s) : ℝ)) / ((lam⁻¹ t : ℝ) - (lam⁻¹ s : ℝ)))⁻¹ by
          simp only [apply_inv_apply, inv_div], Real.log_inv, abs_neg]
      exact abs_log_slope_le (lam⁻¹.strictMono hst))
    (logSlopeNorm_le fun s t hst ↦ by
      rw [show ((lam t : ℝ) - (lam s : ℝ)) / ((t : ℝ) - (s : ℝ)) =
        (((lam⁻¹ (lam t) : ℝ) - (lam⁻¹ (lam s) : ℝ)) / ((lam t : ℝ) - (lam s : ℝ)))⁻¹ by
          simp only [inv_apply_apply, inv_div], Real.log_inv, abs_neg]
      exact abs_log_slope_le (lam.strictMono hst))

lemma logSlopeNorm_mul_le (lam mu : TimeChangeLip01) :
    logSlopeNorm (lam * mu) ≤ logSlopeNorm lam + logSlopeNorm mu := logSlopeNorm_le fun s t hst ↦ by
  have hmu := mu.strictMono hst
  have hd : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr hst
  have hm : 0 < (mu t : ℝ) - (mu s : ℝ) := sub_pos.mpr hmu
  have hn : 0 < (lam (mu t) : ℝ) - (lam (mu s) : ℝ) := sub_pos.mpr (lam.strictMono hmu)
  have hp : ((lam (mu t) : ℝ) - (lam (mu s) : ℝ)) / ((t : ℝ) - (s : ℝ)) =
      (((lam (mu t) : ℝ) - (lam (mu s) : ℝ)) / ((mu t : ℝ) - (mu s : ℝ))) *
        (((mu t : ℝ) - (mu s : ℝ)) / ((t : ℝ) - (s : ℝ))) := by field_simp [hd.ne', hm.ne']
  simp_rw [mul_apply]; rw [hp, Real.log_mul (div_pos hn hm).ne' (div_pos hm hd).ne']
  exact (abs_add_le _ _).trans (add_le_add (abs_log_slope_le hmu) (abs_log_slope_le hst))

lemma slope_le_exp_logSlopeNorm (lam : TimeChangeLip01) {s t : I} (hst : s < t) :
    ((lam t : ℝ) - (lam s : ℝ)) ≤ Real.exp (logSlopeNorm lam) * ((t : ℝ) - (s : ℝ)) := by
  have hd : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr hst
  have hn : 0 < (lam t : ℝ) - (lam s : ℝ) := sub_pos.mpr (lam.strictMono hst)
  have hx := Real.exp_le_exp.mpr (abs_le.mp (abs_log_slope_le (lam := lam) hst)).2
  rwa [Real.exp_log (div_pos hn hd), div_le_iff₀ hd] at hx

lemma abs_sub_le_exp_logSlopeNorm_sub_one (lam : TimeChangeLip01) (t : I) :
    |(lam t : ℝ) - (t : ℝ)| ≤ Real.exp (logSlopeNorm lam) - 1 := by
  let M := Real.exp (logSlopeNorm lam)
  have hM : 1 ≤ M := Real.one_le_exp (logSlopeNorm_nonneg lam)
  rcases eq_or_lt_of_le t.property.1 with ht0 | ht0
  · rw [show t = 0 from Subtype.ext ht0.symm, map_zero]
    simp only [Set.Icc.coe_zero, sub_self, abs_zero]; linarith
  · have hup : (lam t : ℝ) ≤ M * (t : ℝ) := by
      simpa using slope_le_exp_logSlopeNorm lam (show (0 : I) < t from ht0)
    have hlow : (t : ℝ) ≤ M * (lam t : ℝ) := by
      simpa [logSlopeNorm_inv] using
        slope_le_exp_logSlopeNorm lam⁻¹ (lam.strictMono (show (0 : I) < t from ht0))
    have hp : 0 < M := zero_lt_one.trans_le hM
    have hi : 1 - M⁻¹ ≤ M - 1 := by
      rw [← mul_le_mul_iff_right₀ hp, mul_sub, mul_one, mul_inv_cancel₀ hp.ne']
      nlinarith [sq_nonneg (M - 1)]
    have hlg : M⁻¹ * (t : ℝ) ≤ (lam t : ℝ) := by rwa [inv_mul_eq_div, div_le_iff₀' hp]
    exact abs_sub_le_iff.mpr ⟨by nlinarith [t.property.2, sub_nonneg.mpr hM], by
      calc (t : ℝ) - (lam t : ℝ) ≤ (1 - M⁻¹) * (t : ℝ) := by linarith
        _ ≤ (1 - M⁻¹) * 1 :=
          mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr (inv_le_one_of_one_le₀ hM))
        _ ≤ M - 1 := by linarith⟩

/-- Piecewise-linear interpolation mapping partition nodes `t` to `s` on `ℝ`. -/
def pwLinearFun {k : ℕ} (t s : Fin (k + 2) → ℝ) (x : ℝ) : ℝ := ∑ j : Fin (k + 1),
  ((s j.succ - s j.castSucc) / (t j.succ - t j.castSucc)) *
    (min (t j.succ) x - min (t j.castSucc) x)

lemma fin_sum_telescope {k : ℕ} (F : Fin (k + 2) → ℝ) :
    ∑ j : Fin (k + 1), (F j.succ - F j.castSucc) = F (Fin.last (k + 1)) - F 0 := by
  induction k with
  | zero => simp [Fin.last]
  | succ k ih => rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
                 rw [ih (fun i ↦ F i.castSucc)]; simp [Fin.last]

lemma pwLinearFun_sub_bds {k : ℕ} {t s : Fin (k + 2) → ℝ} (ht0 : t 0 = 0)
    (ht1 : t (Fin.last (k + 1)) = 1) (ht : StrictMono t)
    {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hab : a ≤ b) :
    let m : Fin (k + 1) → ℝ := fun j ↦ (s j.succ - s j.castSucc) / (t j.succ - t j.castSucc)
    (Finset.univ.inf' Finset.univ_nonempty m) * (b - a) ≤
        pwLinearFun t s b - pwLinearFun t s a ∧
      pwLinearFun t s b - pwLinearFun t s a ≤
        (Finset.univ.sup' Finset.univ_nonempty m) * (b - a) := by
  intro m
  have hterm (j : Fin (k + 1)) : 0 ≤ min (t j.succ) b - min (t j.castSucc) b -
      (min (t j.succ) a - min (t j.castSucc) a) := by
    have h1 := ht.monotone (Fin.castSucc_le_succ j)
    rcases le_total a (t j.castSucc) with _ | _ <;> rcases le_total b (t j.castSucc) with _ | _ <;>
      rcases le_total a (t j.succ) with _ | _ <;> rcases le_total b (t j.succ) with _ | _ <;>
      simp only [min_eq_left, min_eq_right, *] <;> linarith
  have hid {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
      ∑ j : Fin (k + 1), (min (t j.succ) x - min (t j.castSucc) x) = x := by
    rw [fin_sum_telescope (fun i ↦ min (t i) x), ht0, ht1, min_eq_right hx1, min_eq_left hx0,
      sub_zero]
  have hsum : ∑ j : Fin (k + 1), (min (t j.succ) b - min (t j.castSucc) b -
      (min (t j.succ) a - min (t j.castSucc) a)) = b - a := by
    rw [Finset.sum_sub_distrib, hid (ha0.trans hab) hb1, hid ha0 (hab.trans hb1)]
  have heq : pwLinearFun t s b - pwLinearFun t s a = ∑ j : Fin (k + 1), m j *
      (min (t j.succ) b - min (t j.castSucc) b - (min (t j.succ) a - min (t j.castSucc) a)) := by
    simp only [pwLinearFun, ← Finset.sum_sub_distrib, ← mul_sub]; rfl
  rw [← hsum, heq, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (Finset.inf'_le m (Finset.mem_univ j)) (hterm j),
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (Finset.le_sup' m (Finset.mem_univ j)) (hterm j)⟩

/-- Piecewise-linear `TimeChangeLip01` interpolating two strictly increasing knot vectors. -/
def pwLinearTimeChangeLip01 {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1) (ht : StrictMono t)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) (hs : StrictMono s) : TimeChangeLip01 := by
  let m : Fin (k + 1) → ℝ := fun j ↦ (s j.succ - s j.castSucc) / (t j.succ - t j.castSucc)
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ |Real.log (m j)|
  have hm_pos (j : Fin (k + 1)) : 0 < m j :=
    div_pos (sub_pos.mpr (hs j.castSucc_lt_succ)) (sub_pos.mpr (ht j.castSucc_lt_succ))
  have hM_nn : 0 ≤ M :=
    (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |Real.log (m j)|) (Finset.mem_univ 0))
  have hm_lo : Real.exp (-M) ≤ Finset.univ.inf' Finset.univ_nonempty m :=
    Finset.le_inf' _ _ fun j _ ↦ by
      have h := Real.exp_le_exp.mpr
        (abs_le.mp (Finset.le_sup' (fun i ↦ |Real.log (m i)|) (Finset.mem_univ j))).1
      rwa [Real.exp_log (hm_pos j)] at h
  have hm_hi : Finset.univ.sup' Finset.univ_nonempty m ≤ Real.exp M :=
    Finset.sup'_le _ _ fun j _ ↦ by
      have h := Real.exp_le_exp.mpr
        (abs_le.mp (Finset.le_sup' (fun i ↦ |Real.log (m i)|) (Finset.mem_univ j))).2
      rwa [Real.exp_log (hm_pos j)] at h
  have h0 : pwLinearFun t s 0 = 0 := Finset.sum_eq_zero fun j _ ↦ by
    rw [min_eq_right (ht0 ▸ ht.monotone (Fin.zero_le _)),
      min_eq_right (ht0 ▸ ht.monotone (Fin.zero_le _)), sub_self, mul_zero]
  have h1 : pwLinearFun t s 1 = 1 := by
    have hterm (j : Fin (k + 1)) : m j * (min (t j.succ) 1 - min (t j.castSucc) 1) =
        s j.succ - s j.castSucc := by
      rw [min_eq_left (ht1 ▸ ht.monotone (Fin.le_last _)),
        min_eq_left (ht1 ▸ ht.monotone (Fin.le_last _)),
        div_mul_cancel₀ _ (sub_ne_zero.mpr (ht j.castSucc_lt_succ).ne')]
    rw [pwLinearFun, Finset.sum_congr rfl fun j _ ↦ hterm j, fin_sum_telescope s, hs0, hs1,
      sub_zero]
  have hf_mem {x : I} : pwLinearFun t s x ∈ I :=
    ⟨by linarith [(pwLinearFun_sub_bds (s := s) ht0 ht1 ht le_rfl x.property.2 x.property.1).1, h0,
        mul_nonneg ((Real.exp_pos (-M)).le.trans hm_lo) x.property.1],
      by linarith [(pwLinearFun_sub_bds (s := s) ht0 ht1 ht x.property.1 le_rfl x.property.2).1, h1,
        mul_nonneg ((Real.exp_pos (-M)).le.trans hm_lo) (sub_nonneg.mpr x.property.2)]⟩
  have hf_mono : StrictMono (fun x : I ↦ (⟨pwLinearFun t s x, hf_mem⟩ : I)) := fun a b hab ↦ by
    change pwLinearFun t s a < pwLinearFun t s b
    linarith [(pwLinearFun_sub_bds (s := s) ht0 ht1 ht a.property.1 b.property.2 hab.le).1,
      mul_pos ((Real.exp_pos (-M)).trans_le hm_lo) (sub_pos.mpr hab)]
  let eqv : I ≃ I := Equiv.ofBijective (fun x : I ↦ ⟨pwLinearFun t s x, hf_mem⟩)
    ⟨hf_mono.injective, fun y ↦ by
      have hiv : (y : ℝ) ∈ Set.Icc (pwLinearFun t s ((0 : I) : ℝ))
          (pwLinearFun t s ((1 : I) : ℝ)) := by simp [h0, h1]
      obtain ⟨x, _, hx⟩ := intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1)
        (by unfold pwLinearFun; fun_prop :
          Continuous fun x : I ↦ pwLinearFun t s x).continuousOn hiv
      exact ⟨x, Subtype.ext hx⟩⟩
  refine ⟨⟨Continuous.homeoOfEquivCompactToT2 (f := eqv)
      (Continuous.subtype_mk (by unfold pwLinearFun; fun_prop) _), hf_mono⟩,
    M, hM_nn, fun a b hab ↦ ?_⟩
  have hbd := pwLinearFun_sub_bds (s := s) ht0 ht1 ht a.property.1 b.property.2 hab
  have hd : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr hab
  exact ⟨(mul_le_mul_of_nonneg_right hm_lo hd).trans hbd.1,
    hbd.2.trans (mul_le_mul_of_nonneg_right hm_hi hd)⟩

lemma pwLinearTimeChangeLip01_apply_node {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1) (ht : StrictMono t)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) (hs : StrictMono s) (i : Fin (k + 2)) :
    (pwLinearTimeChangeLip01 ht0 ht1 ht hs0 hs1 hs
      ⟨t i, ht0 ▸ ht.monotone (Fin.zero_le i), ht1 ▸ ht.monotone (Fin.le_last i)⟩ : ℝ) = s i := by
  change pwLinearFun t s (t i) = s i
  let F : Fin (k + 2) → ℝ := fun r ↦ if r ≤ i then s r else s i
  have hterm (j : Fin (k + 1)) : ((s j.succ - s j.castSucc) / (t j.succ - t j.castSucc)) *
      (min (t j.succ) (t i) - min (t j.castSucc) (t i)) = F j.succ - F j.castSucc := by
    dsimp only [F]; split_ifs with hj h1 h2
    · rw [min_eq_left (ht.monotone hj),
        min_eq_left (ht.monotone ((Fin.castSucc_le_succ j).trans hj)),
        div_mul_cancel₀ _ (sub_ne_zero.mpr (ht j.castSucc_lt_succ).ne')]
    · exact absurd ((Fin.castSucc_le_succ j).trans hj) h1
    · have hij := Fin.le_castSucc_iff.mpr (lt_of_not_ge hj)
      rw [min_eq_right (ht.monotone (hij.trans (Fin.castSucc_le_succ j))),
        min_eq_right (ht.monotone hij), sub_self, mul_zero, le_antisymm hij h2, sub_self]
    · have hij := Fin.le_castSucc_iff.mpr (lt_of_not_ge hj)
      rw [min_eq_right (ht.monotone (hij.trans (Fin.castSucc_le_succ j))),
        min_eq_right (ht.monotone hij), sub_self, mul_zero, sub_self]
  rw [pwLinearFun, Finset.sum_congr rfl fun j _ ↦ hterm j, fin_sum_telescope F]
  simp only [F, Fin.zero_le, ↓reduceIte, hs0, sub_zero]; split_ifs with h
  · rw [le_antisymm (Fin.le_last i) h]
  · rfl

lemma logSlopeNorm_pwLinearTimeChangeLip01_le {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1) (ht : StrictMono t)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) (hs : StrictMono s) {M : ℝ}
    (hstep : ∀ j : Fin (k + 1),
      |Real.log ((s j.succ - s j.castSucc) / (t j.succ - t j.castSucc))| ≤ M) :
    logSlopeNorm (pwLinearTimeChangeLip01 ht0 ht1 ht hs0 hs1 hs) ≤ M :=
  logSlopeNorm_le_of_logLip fun a b hab ↦ by
    let m : Fin (k + 1) → ℝ := fun j ↦ (s j.succ - s j.castSucc) / (t j.succ - t j.castSucc)
    have hm (j : Fin (k + 1)) : 0 < m j :=
      div_pos (sub_pos.mpr (hs j.castSucc_lt_succ)) (sub_pos.mpr (ht j.castSucc_lt_succ))
    have hbd := pwLinearFun_sub_bds (s := s) ht0 ht1 ht a.property.1 b.property.2 hab
    have hd : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr hab
    have hmin : Real.exp (-M) ≤ Finset.univ.inf' Finset.univ_nonempty m :=
      Finset.le_inf' _ _ fun j _ ↦ by
        have h := Real.exp_le_exp.mpr (abs_le.mp (hstep j)).1; rwa [Real.exp_log (hm j)] at h
    have hmax : Finset.univ.sup' Finset.univ_nonempty m ≤ Real.exp M :=
      Finset.sup'_le _ _ fun j _ ↦ by
        have h := Real.exp_le_exp.mpr (abs_le.mp (hstep j)).2; rwa [Real.exp_log (hm j)] at h
    exact ⟨(mul_le_mul_of_nonneg_right hmin hd).trans hbd.1,
      hbd.2.trans (mul_le_mul_of_nonneg_right hmax hd)⟩

end TimeChangeLip01

end MultivariateSkorokhod

end ProbabilityTheory
