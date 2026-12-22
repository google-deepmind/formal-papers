module

public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.ParametricSubordinator
public import PaperLib.Probability.LevyProcess.ScaleFunction
public import PaperLib.Probability.LevyProcess.SkorokhodReflection
public import PaperLib.Probability.LevyProcess.SpectrallyOneSided
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

import PaperLib.Probability.LevyProcess.CanonicalScaleFunction
import PaperLib.Probability.LevyProcess.SkorokhodDifferential
import PaperLib.Probability.LevyProcess.SubordinatorFourier
import PaperLib.Probability.LevyProcess.TwoSidedExit
import PaperLib.Probability.LevyProcess.WienerHopf
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Storage Workload Reflection, Kella–Boxma–Mandjes Transform, and Pollaczek–Khintchine

Pathwise Skorokhod storage workload for subordinator input and unit release rate, its Laplace
exponent, the Kella–Boxma–Mandjes (2006) finite-time double Laplace transform and emptiness
identity, past-future increment independence and shift invariance, the stationary storage law
under subcritical mean jump rate, the generalized Pollaczek–Khintchine transform, total-variation
convergence, and explicit gamma and deterministic witnesses.

## Source correspondence

- Standard storage-queue reflection and stationary distribution theory: Prabhu (1998),
  *Stochastic Storage Processes*; Kella, Boxma, and Mandjes (2006), *J. Appl. Probab.* 43,
  1181–1191; Dębicki and Mandjes (2015), *Queues and Lévy Fluctuation Theory*.
- Standard Lean axioms only.

## References

* Dennis Nieman, Michel Mandjes, Liron Ravner, *Input estimation from discrete workload
  observations in a L\'evy-driven storage system*, arXiv:2205.09980 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory
  (gammaLevyDensity gammaLevyDensity_nonneg gammaLevyDensity_of_pos gammaLevyMeasure
    gammaLevyMeasure_def gammaProcess hasZeroDriftSubordinatorLaw_gammaProcess
    integral_Ioi_one_sub_exp_gammaLevyMeasure measurable_gammaLevyDensity)

/-! ### Section 1: Pathwise Storage Workload -/
section PathwiseWorkload
variable {Ω : Type*}

/-- Pathwise Skorokhod storage workload with initial content `x`, cumulative input `J`, and
unit release rate: `V_x(t) = skorokhodReflect x (fun s ↦ J s ω - s) t`. -/
def storageWorkload (x : ℝ) (J : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  skorokhodReflect x (fun s ↦ J s ω - s) t
theorem storageWorkload_def (x : ℝ) (J : ℝ → Ω → ℝ) :
    storageWorkload x J = fun t ω ↦ skorokhodReflect x (fun s ↦ J s ω - s) t := by
  ext t ω; rw [storageWorkload]
@[simp, grind =] theorem storageWorkload_apply (x : ℝ) (J : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    storageWorkload x J t ω = skorokhodReflect x (fun s ↦ J s ω - s) t := by rw [storageWorkload]

/-- At `t = 0`, the storage workload equals `x` when `0 ≤ x` and `J 0 ω = 0`. -/
theorem storageWorkload_zero {x : ℝ} {J : ℝ → Ω → ℝ} {ω : Ω} (hx : 0 ≤ x) (hJ0 : J 0 ω = 0) :
    storageWorkload x J 0 ω = x := by
  rw [storageWorkload_apply]; exact skorokhodReflect_zero hx (by simp [hJ0])

/-- For a càdlàg input path and `0 ≤ t`, the storage workload is nonnegative. -/
theorem storageWorkload_nonneg {x : ℝ} {J : ℝ → Ω → ℝ} {t : ℝ} {ω : Ω}
    (hJ : IsCadlag (fun s : ℝ≥0 ↦ J (s : ℝ) ω)) (ht : 0 ≤ t) :
    0 ≤ storageWorkload x J t ω :=
  skorokhodReflect_nonneg x (hJ.sub NNReal.continuous_coe.isCadlag) ht

/-- Pathwise upper bound `storageWorkload x J t ω ≤ x + J t ω` when `0 ≤ x`, `0 ≤ t`, and `J` is
nonnegative on `[0, t]`. -/
theorem storageWorkload_le_add {x : ℝ} {J : ℝ → Ω → ℝ} {t : ℝ} {ω : Ω}
    (hx : 0 ≤ x) (ht : 0 ≤ t) (hJnn : ∀ s ∈ Icc 0 t, 0 ≤ J s ω) :
    storageWorkload x J t ω ≤ x + J t ω := by
  have hinf : -t ≤ sInf ((fun s ↦ J s ω - s) '' Icc 0 t) :=
    le_csInf ((nonempty_Icc.mpr ht).image _) fun _ ⟨s, hs, h⟩ ↦ by linarith [hJnn s hs, hs.2]
  rw [storageWorkload_apply, skorokhodReflect_apply, skorokhodRegulator_apply]
  linarith [max_le ht (by linarith : -(sInf ((fun s ↦ J s ω - s) '' Icc 0 t) + x) ≤ t)]

/-- Pathwise lower bound `x - t ≤ storageWorkload x J t ω` when `0 ≤ t` and `0 ≤ J t ω`. -/
theorem sub_le_storageWorkload {x : ℝ} {J : ℝ → Ω → ℝ} {t : ℝ} {ω : Ω}
    (_ht : 0 ≤ t) (_hJt : 0 ≤ J t ω) : x - t ≤ storageWorkload x J t ω := by
  rw [storageWorkload_apply, skorokhodReflect_apply]
  linarith [skorokhodRegulator_nonneg x (fun s ↦ J s ω - s) t]

/-- Monotonicity of `storageWorkload` in the initial content `x`. -/
theorem storageWorkload_mono_init {x y : ℝ} (hxy : x ≤ y) (J : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    storageWorkload x J t ω ≤ storageWorkload y J t ω := skorokhodReflect_mono_init hxy _ t

/-- Nonexpansiveness of `storageWorkload` in the initial content `x`. -/
theorem abs_storageWorkload_sub_le (x y : ℝ) (J : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    |storageWorkload x J t ω - storageWorkload y J t ω| ≤ |x - y| := by
  simp_rw [storageWorkload_apply, skorokhodReflect_eq_max_sub_sInf]
  exact (abs_max_sub_max_le_abs _ _ _).trans_eq (by simp)

/-- Pathwise coupling identity: once the net-input path drops to `-max x y` on `[0, t]`, both
initial contents `x` and `y` produce the exact same workload at time `t`. -/
theorem storageWorkload_eq_of_sInf_le {x y : ℝ} {J : ℝ → Ω → ℝ} {t : ℝ} {ω : Ω}
    (hle : sInf ((fun s ↦ J s ω - s) '' Icc 0 t) ≤ -max x y) :
    storageWorkload x J t ω = storageWorkload y J t ω := by
  simp_rw [storageWorkload_apply, skorokhodReflect_eq_max_sub_sInf]
  rw [max_eq_right (by linarith [le_max_left x y]), max_eq_right (by linarith [le_max_right x y])]
private theorem bdd_Icc_cadlag {f : ℝ → ℝ} (hf : IsCadlag (fun r : ℝ≥0 ↦ f (r : ℝ))) {t : ℝ}
    (ht : 0 ≤ t) : BddAbove (f '' Icc 0 t) ∧ BddBelow (f '' Icc 0 t) := by
  have hbd := isBounded_image_of_isCadlag_of_isCompact hf
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := ⟨t, ht⟩))
  rw [show (fun r : ℝ≥0 ↦ f (r : ℝ)) '' Icc 0 ⟨t, ht⟩ = f '' Icc 0 t from ext fun _ ↦
    ⟨fun ⟨r, ⟨_, h⟩, hr⟩ ↦ ⟨r, ⟨r.val_nonneg, h⟩, hr⟩,
     fun ⟨r, ⟨h0, h⟩, hr⟩ ↦ ⟨⟨r, h0⟩, ⟨bot_le, h⟩, hr⟩⟩] at hbd
  exact ⟨hbd.bddAbove, hbd.bddBelow⟩
private theorem neg_sInf_sub_eq_sSup (f : ℝ → ℝ) (t : ℝ) :
    -sInf ((fun s ↦ f s - s) '' Icc 0 t) = sSup ((fun s ↦ s - f s) '' Icc 0 t) := by
  rw [← Real.sSup_neg]; congr 1; ext v; simp only [mem_image, Set.mem_neg]
  exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨s, hs, by linarith⟩, fun ⟨s, hs, h⟩ ↦ ⟨s, hs, by linarith⟩⟩

/-- Semigroup flow identity for `storageWorkload` at `s + t` with `0 ≤ s` and `0 ≤ t`. -/
theorem storageWorkload_add {x : ℝ} {J : ℝ → Ω → ℝ} {s t : ℝ} {ω : Ω}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hJ : IsCadlag (fun r : ℝ≥0 ↦ J (r : ℝ) ω)) :
    storageWorkload x J (s + t) ω =
      skorokhodReflect (storageWorkload x J s ω) (fun u ↦ (J (s + u) ω - J s ω) - u) t := by
  have hy_bdd := (bdd_Icc_cadlag (f := fun r ↦ J r ω - r)
    (hJ.sub NNReal.continuous_coe.isCadlag) (add_nonneg hs ht)).2
  rw [storageWorkload_apply, storageWorkload_apply, skorokhodReflect_add x hs ht hy_bdd]
  exact congrArg (fun g ↦ skorokhodReflect (skorokhodReflect x (fun r ↦ J r ω - r) s) g t)
    (funext fun u ↦ by ring)

/-- For a càdlàg Lévy process `J` and any `t ≥ 0`, `ω ↦ storageWorkload x J t ω` is
measurable. -/
theorem IsLevyProcess.measurable_storageWorkload [MeasurableSpace Ω] {P : Measure Ω}
    {J : ℝ → Ω → ℝ} (h : IsLevyProcess P J) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun ω ↦ storageWorkload x J t ω) := by
  have hs := isLevyProcess_sub_id h
  simp_rw [storageWorkload_apply, skorokhodReflect_eq_max_sub_sInf]
  exact (measurable_const.add (hs.measurable_eval ht)).max
    ((hs.measurable_eval ht).sub (hs.measurable_sInf_Icc ht))

/-- Joint measurability of `(x, ω, t) ↦ storageWorkload (max x 0) J (max t 0) ω` for a
càdlàg Lévy process `J`. -/
theorem IsLevyProcess.measurable_storageWorkload_uncurry [MeasurableSpace Ω] {P : Measure Ω}
    {J : ℝ → Ω → ℝ} (h : IsLevyProcess P J) :
    Measurable (fun p : ℝ × Ω × ℝ ↦ storageWorkload (max p.1 0) J (max p.2.2 0) p.2.1) := by
  have hmY := (isLevyProcess_sub_id h).measurable_uncurry.comp
    ((measurable_snd.fst : Measurable fun p : ℝ × Ω × ℝ ↦ p.2.1).prodMk measurable_snd.snd)
  have hmS : Measurable fun p : ℝ × Ω × ℝ ↦
      sSup ((fun s ↦ s - J s p.2.1) '' Icc 0 (max p.2.2 0)) :=
    (isLevyProcess_id_sub h).measurable_sSup_uncurry.comp measurable_snd
  rw [show (fun p : ℝ × Ω × ℝ ↦ storageWorkload (max p.1 0) J (max p.2.2 0) p.2.1) =
      fun p : ℝ × Ω × ℝ ↦ max (max p.1 0 + (J (max p.2.2 0) p.2.1 - max p.2.2 0))
        ((J (max p.2.2 0) p.2.1 - max p.2.2 0) +
          sSup ((fun s ↦ s - J s p.2.1) '' Icc 0 (max p.2.2 0))) from funext fun ⟨x, ω, t⟩ ↦ by
    rw [storageWorkload_apply, skorokhodReflect_eq_max_sub_sInf,
      sub_eq_add_neg (J (max t 0) ω - max t 0), neg_sInf_sub_eq_sSup]]
  exact ((measurable_fst.max measurable_const).add hmY).max (hmY.add hmS)
private theorem measurable_prod_storageWorkload [MeasurableSpace Ω] {P : Measure Ω}
    {J : ℝ → Ω → ℝ} (h : IsLevyProcess P J) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun p : ℝ × Ω ↦ storageWorkload (max p.1 0) J t p.2) := by
  convert h.measurable_storageWorkload_uncurry.comp
    (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a := t)))) using 1
  ext ⟨v, ω⟩; simp [max_eq_left ht]
private theorem norm_exp_neg_mul_le_one {α y : ℝ} (hα : 0 ≤ α) (hy : 0 ≤ y) :
    ‖Real.exp (-α * y)‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]; nlinarith
private theorem integrable_exp_neg_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {X : α → ℝ} (hX : Measurable X) {c : ℝ} (hc : 0 ≤ c)
    (hXnn : ∀ᵐ ω ∂μ, 0 ≤ X ω) : Integrable (fun ω ↦ Real.exp (-c * X ω)) μ :=
  Integrable.of_bound (Real.continuous_exp.measurable.comp
    (measurable_const.mul hX)).aestronglyMeasurable 1
    (hXnn.mono fun _ hy ↦ norm_exp_neg_mul_le_one hc hy)
private theorem integral_exp_neg_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {X : α → ℝ} {c : ℝ} (hc : 0 ≤ c) (hXnn : ∀ᵐ ω ∂μ, 0 ≤ X ω) :
    ∫ ω, Real.exp (-c * X ω) ∂μ ≤ 1 :=
  (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.exp_nonneg _) (integrable_const 1)
    (hXnn.mono fun _ hy ↦ Real.exp_le_one_iff.mpr (by nlinarith))).trans_eq (by simp)
private theorem tendsto_integral_exp_neg_atTop_measureReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {X : α → ℝ} (hX : Measurable X)
    (hXnn : ∀ᵐ ω ∂μ, 0 ≤ X ω) :
    Tendsto (fun c : ℝ ↦ ∫ ω, Real.exp (-c * X ω) ∂μ) atTop (𝓝 (μ.real {ω | X ω = 0})) := by
  have hlim : Tendsto (fun c : ℝ ↦ ∫ ω, Real.exp (-c * X ω) ∂μ) atTop
      (𝓝 (∫ ω, (X ⁻¹' {0}).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (μ := μ)
      (F := fun c ω ↦ Real.exp (-c * X ω)) (fun _ ↦ (1 : ℝ)) (.of_forall fun _ ↦
        (Real.continuous_exp.measurable.comp (measurable_const.mul hX)).aestronglyMeasurable)
      (eventually_atTop.mpr ⟨0, fun _ hc ↦ hXnn.mono fun _ hy ↦ norm_exp_neg_mul_le_one hc hy⟩)
      (integrable_const _) (hXnn.mono fun ω hω ↦ by
        by_cases h0 : X ω = 0
        · simp [h0]
        · rw [Set.indicator_of_notMem (by simpa using h0)]
          exact Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
            (tendsto_id.atTop_mul_const (lt_of_le_of_ne hω (Ne.symm h0)))).congr fun _ ↦ by
            dsimp; ring))
  rwa [integral_indicator (hX (measurableSet_singleton 0)), setIntegral_const, smul_eq_mul,
    mul_one] at hlim
end PathwiseWorkload

/-! ### Section 2: Storage Laplace Exponent and First Moment -/
section StorageExponent
private theorem integrableOn_one_sub_exp_neg_mul {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) {α : ℝ} (hα : 0 ≤ α) :
    IntegrableOn (fun x : ℝ ↦ 1 - Real.exp (-α * x)) (Ioi (0 : ℝ)) Q := by
  refine ((hQ.integrableOn_min_one).const_mul (max 1 α)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.le])))]
  rcases le_total 1 x with hx1 | hx1
  · rw [min_eq_left hx1, mul_one]; linarith [Real.exp_pos (-α * x), le_max_left (1 : ℝ) α]
  · rw [min_eq_right hx1]; exact (by linarith [Real.add_one_le_exp (-α * x)] :
      1 - Real.exp (-α * x) ≤ α * x).trans (mul_le_mul_of_nonneg_right (le_max_right 1 α) hx.le)

/-- Storage Laplace exponent `ψ(α) = α - ∫_{x > 0} (1 - exp (-α * x)) dQ` of the net-input
spectrally negative Lévy process `t - J t` associated with a driftless subordinator having Lévy
measure `Q`. -/
def subordinatorStorageExponent (Q : Measure ℝ) (α : ℝ) : ℝ :=
  α - ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-α * x)) ∂Q
theorem subordinatorStorageExponent_def (Q : Measure ℝ) (α : ℝ) :
    subordinatorStorageExponent Q α = α - ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-α * x)) ∂Q := by
  rw [subordinatorStorageExponent]
@[simp, grind =] theorem subordinatorStorageExponent_zero (Q : Measure ℝ) :
    subordinatorStorageExponent Q 0 = 0 := by simp [subordinatorStorageExponent]

/-- Quantitative drift-adjusted lower bound on increments of `subordinatorStorageExponent` when
the Lévy mean `∫_{x > 0} x dQ` is finite. -/
theorem subordinatorStorageExponent_sub_ge {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (1 - ∫ x in Ioi (0 : ℝ), x ∂Q) * (b - a) ≤
      subordinatorStorageExponent Q b - subordinatorStorageExponent Q a := by
  have ha' := integrableOn_one_sub_exp_neg_mul hQ ha
  have hb' := integrableOn_one_sub_exp_neg_mul hQ (ha.trans hab)
  have hle : ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-b * x)) ∂Q -
      ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-a * x)) ∂Q ≤ (b - a) * ∫ x in Ioi (0 : ℝ), x ∂Q := by
    rw [← integral_sub hb' ha', ← integral_const_mul]
    refine integral_mono_ae (hb'.sub ha') (hmean.const_mul (b - a)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [show (1 - Real.exp (-b * x)) - (1 - Real.exp (-a * x)) =
        Real.exp (-a * x) * (1 - Real.exp (-(b - a) * x)) by
      rw [mul_sub, mul_one, ← Real.exp_add, show -a * x + -(b - a) * x = -b * x by ring]; ring]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (by nlinarith [sub_nonneg.mpr hab, hx.le]))) (Real.exp_le_one_iff.mpr
      (by nlinarith [hx.le]))).trans (by linarith [Real.add_one_le_exp (-(b - a) * x)])
  rw [subordinatorStorageExponent_def, subordinatorStorageExponent_def]; linarith

/-- Positivity of `subordinatorStorageExponent Q α` for `α > 0` under subcritical mean jump
rate `∫_{x > 0} x dQ < 1`. -/
theorem subordinatorStorageExponent_pos_of_mean_lt_one {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q)
    (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1) {α : ℝ} (hα : 0 < α) :
    0 < subordinatorStorageExponent Q α := by
  have hge := subordinatorStorageExponent_sub_ge hQ hmean le_rfl hα.le
  rw [subordinatorStorageExponent_zero, sub_zero, sub_zero] at hge
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hlt) hα) hge

/-- Strict monotonicity of `subordinatorStorageExponent Q` on `[0, ∞)` under subcritical mean
jump rate `∫_{x > 0} x dQ < 1`. -/
theorem strictMonoOn_subordinatorStorageExponent_of_mean_lt_one {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q)
    (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1) :
    StrictMonoOn (subordinatorStorageExponent Q) (Ici 0) := fun _ ha _ _ hab ↦ by
  linarith [subordinatorStorageExponent_sub_ge hQ hmean ha hab.le,
    mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hab)]

/-- For any subordinator Lévy measure `Q`, `subordinatorStorageExponent Q α → ∞` as `α → ∞`. -/
theorem tendsto_subordinatorStorageExponent_atTop {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) : Tendsto (subordinatorStorageExponent Q) atTop atTop :=
  (Filter.Tendsto.pos_mul_atTop zero_lt_one (by simpa [subordinatorStorageExponent_def] using
    tendsto_subordinator_laplaceExponent_div_atTop hQ) tendsto_id).congr'
    (eventually_atTop.mpr ⟨1, fun _ hw ↦ div_mul_cancel₀ _ (by simp only [id_eq]; linarith)⟩)

/-- Under subcritical mean jump rate `∫_{x > 0} x dQ < 1`,
`subordinatorStorageExponent Q α → ∞` as `α → ∞`. -/
theorem tendsto_subordinatorStorageExponent_atTop_of_mean_lt_one {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) (_hmean : IntegrableOn id (Ioi (0 : ℝ)) Q)
    (_hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1) : Tendsto (subordinatorStorageExponent Q) atTop atTop :=
  tendsto_subordinatorStorageExponent_atTop hQ

/-- Right-hand derivative of `subordinatorStorageExponent Q` at `0` equals
`1 - ∫_{x > 0} x dQ` whenever `Q` has finite first moment on `(0, ∞)`. -/
theorem hasDerivWithinAt_subordinatorStorageExponent_zero {Q : Measure ℝ}
    (_hQ : IsSubordinatorLevyMeasure Q) (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) :
    HasDerivWithinAt (subordinatorStorageExponent Q) (1 - ∫ x in Ioi (0 : ℝ), x ∂Q) (Ici 0) 0 := by
  have h_int : HasDerivWithinAt (fun α : ℝ ↦ ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-α * x)) ∂Q)
      (∫ x in Ioi (0 : ℝ), x ∂Q) (Ici 0) 0 := by
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope]
    refine ((tendsto_integral_filter_of_dominated_convergence (fun x ↦ x)
      (eventually_mem_nhdsWithin.mono fun α _ ↦ (by fun_prop :
        Measurable fun x ↦ (1 - Real.exp (-α * x)) / α).aestronglyMeasurable)
      (eventually_mem_nhdsWithin.mono fun α (hα : 0 < α) ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (by nlinarith [hx.le]))) hα.le), div_le_iff₀ hα]
        linarith [Real.add_one_le_exp (-α * x)]) hmean (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
        have hd : HasDerivAt (fun a : ℝ ↦ 1 - Real.exp (-a * x)) x 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).neg).mul_const x).exp.const_sub (1 : ℝ)
        exact (hd.tendsto_slope.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)).congr'
          (eventually_mem_nhdsWithin.mono fun α _ ↦ by simp [slope_def_field]))).mono_left
      (nhdsWithin_mono 0 sdiff_subset)).congr'
      (eventually_mem_nhdsWithin.mono fun α _ ↦ by simp [slope_def_field, integral_div])
  exact ((hasDerivWithinAt_id (0 : ℝ) (Ici 0)).sub h_int).congr
    (fun α _ ↦ by simp [subordinatorStorageExponent_def]) (by simp)

/-- Right-hand limit of `subordinatorStorageExponent Q α / α` as `α → 0+` equals
`1 - ∫_{x > 0} x dQ`. -/
theorem tendsto_subordinatorStorageExponent_div_nhdsGT {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) :
    Tendsto (fun α : ℝ ↦ subordinatorStorageExponent Q α / α) (𝓝[>] 0)
      (𝓝 (1 - ∫ x in Ioi (0 : ℝ), x ∂Q)) := by
  refine ((hasDerivWithinAt_iff_tendsto_slope.mp (hasDerivWithinAt_Ioi_iff_Ici.mpr
    (hasDerivWithinAt_subordinatorStorageExponent_zero hQ hmean))).mono_left
    (by rw [sdiff_singleton_eq_self (by simp : (0 : ℝ) ∉ Ioi 0)])).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (_ : 0 < α)
  simp [slope_def_field, subordinatorStorageExponent_zero, div_eq_inv_mul]

/-- The reflected net-input process `t - J t` of a driftless subordinator with Lévy measure `Q`
is a spectrally negative Lévy process with Laplace exponent `subordinatorStorageExponent Q`. -/
theorem HasZeroDriftSubordinatorLaw.hasLaplaceExponent_id_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {J : ℝ → Ω → ℝ} {Q : Measure ℝ} (h : HasZeroDriftSubordinatorLaw P J Q) :
    HasLaplaceExponent P (fun t ω ↦ t - J t ω) (subordinatorStorageExponent Q) := by
  simpa [subordinatorStorageExponent_def] using
    hasLaplaceExponent_id_sub_of_hasZeroDriftSubordinatorLaw h

private theorem one_sub_exp_neg_div_antitone {a b y : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (1 - Real.exp (-b * y)) / b ≤ (1 - Real.exp (-a * y)) / a := by
  have hb : 0 < b := ha.trans_le hab; set θ := a / b
  have hc := convexOn_exp.2 (mem_univ (-b * y)) (mem_univ (0 : ℝ))
    (div_nonneg ha.le hb.le) (sub_nonneg.mpr (div_le_one_of_le₀ hab hb.le)) (add_sub_cancel θ 1)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hc
  rw [show θ * (-b * y) = -a * y by simp only [θ]; field_simp [hb.ne']] at hc
  rw [show (1 - Real.exp (-b * y)) / b = (θ * (1 - Real.exp (-b * y))) / a by
    simp only [θ]; field_simp [ha.ne', hb.ne']]
  exact div_le_div_of_nonneg_right (by linarith) ha.le
private theorem tendsto_inv_nat_add_one : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    (.of_forall fun (n : ℕ) ↦ mem_Ioi.mpr (by positivity : 0 < ((n : ℝ) + 1)⁻¹))
private theorem tendsto_one_sub_exp_neg_div_nat (y : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 - Real.exp (-((n : ℝ) + 1)⁻¹ * y)) / ((n : ℝ) + 1)⁻¹) atTop (𝓝 y) :=
  have hd : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u * y)) y 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).neg).mul_const y).exp.const_sub (1 : ℝ)
  (hd.tendsto_slope.comp (tendsto_inv_nat_add_one.mono_right
    (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h))).congr fun n ↦ by simp [slope_def_field]
private theorem integrable_eval_and_integral_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : ℝ → Ω → ℝ} {Q : Measure ℝ} (h : HasZeroDriftSubordinatorLaw P J Q) {t : ℝ} (ht : 0 ≤ t)
    (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) :
    Integrable (J t) P ∧ ∫ ω, J t ω ∂P = t * ∫ x in Ioi (0 : ℝ), x ∂Q := by
  have := h.1.1.isProbabilityMeasure
  let a (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹; have ha (n : ℕ) : 0 < a n := by positivity
  let f (n : ℕ) (ω : Ω) : ℝ := (1 - Real.exp (-a n * J t ω)) / a n
  let g (n : ℕ) : ℝ := t * ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-a n * x)) ∂Q
  have hint_f (n : ℕ) : Integrable (f n) P := ((integrable_const 1).sub
    (integrable_exp_neg_of_nonneg (μ := P) (h.1.1.measurable_eval ht) (ha n).le
      (ae_of_all _ fun ω ↦ h.1.nonneg ω ht))).div_const (a n)
  have hnn_f (n : ℕ) (ω : Ω) : 0 ≤ f n ω := div_nonneg (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (by nlinarith [ha n, h.1.nonneg ω ht]))) (ha n).le
  have hle_y (c y : ℝ) (hc : 0 < c) : (1 - Real.exp (-c * y)) / c ≤ y :=
    (div_le_iff₀ hc).mpr (by linarith [Real.add_one_le_exp (-c * y)])
  have hint_eq (n : ℕ) : ∫ ω, f n ω ∂P = (1 - Real.exp (-g n)) / a n := by
    rw [integral_div, integral_sub (integrable_const 1) (integrable_exp_neg_of_nonneg (μ := P)
      (h.1.1.measurable_eval ht) (ha n).le (ae_of_all _ fun ω ↦ h.1.nonneg ω ht)), integral_const,
      probReal_univ, smul_eq_mul, mul_one, h.2.2 ht (ha n).le, neg_mul]
  have hint : Integrable (J t) P := by
    have hlint := lintegral_tendsto_of_tendsto_of_monotone (μ := P)
      (f := fun n ω ↦ ENNReal.ofReal (f n ω)) (F := fun ω ↦ ENNReal.ofReal (J t ω))
      (fun n ↦ (hint_f n).aemeasurable.ennreal_ofReal)
      (ae_of_all _ fun ω _ _ hmn ↦ ENNReal.ofReal_le_ofReal (one_sub_exp_neg_div_antitone (ha _)
        (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1))))
      (ae_of_all _ fun ω ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_sub_exp_neg_div_nat (J t ω)))
    refine ⟨(h.1.1.measurable_eval ht).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (h.1.nonneg ω ht)]
    refine (le_of_tendsto (b := ENNReal.ofReal (t * ∫ x in Ioi (0 : ℝ), x ∂Q)) hlint
      (.of_forall fun n ↦ ?_)).trans_lt ENNReal.ofReal_lt_top
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_f n) (ae_of_all _ (hnn_f n)), hint_eq n]
    refine ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right
      (show 1 - Real.exp (-g n) ≤ g n by linarith [Real.add_one_le_exp (-g n)])
      (ha n).le).trans ?_)
    rw [show g n / a n = t * ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-a n * x)) / a n ∂Q by
      simp [g, mul_div_assoc, ← integral_div]]
    exact mul_le_mul_of_nonneg_left (integral_mono_ae ((integrableOn_one_sub_exp_neg_mul h.2.1
      (ha n).le).div_const _) hmean (.of_forall fun x ↦ hle_y (a n) x (ha n))) ht
  have hgdiv : Tendsto (fun n ↦ g n / a n) atTop (𝓝 (t * ∫ x in Ioi (0 : ℝ), x ∂Q)) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_subordinatorStorageExponent_div_nhdsGT h.2.1 hmean)).comp
      tendsto_inv_nat_add_one).const_mul t
    rw [sub_sub_cancel] at h1; exact h1.congr' (.of_forall fun n ↦ by
      change t * (1 - subordinatorStorageExponent Q (a n) / a n) = g n / a n
      rw [subordinatorStorageExponent_def, sub_div, div_self (ha n).ne', sub_sub_cancel,
        ← mul_div_assoc])
  have hg0 : Tendsto g atTop (𝓝 0) := (by simpa using hgdiv.mul (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))) :
    Tendsto (fun n ↦ (g n / a n) * a n) atTop (𝓝 0)).congr' (.of_forall fun n ↦
      div_mul_cancel₀ _ (ha n).ne')
  refine ⟨hint, tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (J t)
    (fun n ↦ (hint_f n).aestronglyMeasurable) hint (fun n ↦ ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hnn_f n ω)]; exact hle_y (a n) _ (ha n))
    (ae_of_all _ fun ω ↦ tendsto_one_sub_exp_neg_div_nat (J t ω)))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using (hgdiv.mul
      (((tendsto_const_nhds (x := (1 : ℝ))).add hg0).inv₀ (by norm_num))).congr' (.of_forall
      fun _ ↦ (div_eq_mul_inv _ _).symm)) hgdiv (fun n ↦ ?_) fun n ↦
      (hint_eq n).symm ▸ div_le_div_of_nonneg_right
        (by linarith [Real.add_one_le_exp (-g n)]) (ha n).le)⟩
  have hgn : 0 ≤ g n := mul_nonneg ht (setIntegral_nonneg measurableSet_Ioi fun x hx ↦
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [ha n, hx.le])))
  rw [hint_eq n, div_right_comm]
  refine div_le_div_of_nonneg_right ?_ (ha n).le
  have hinv : Real.exp (-g n) ≤ (1 + g n)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (g n)])
  calc g n / (1 + g n) = 1 - (1 + g n)⁻¹ := by field_simp [(by linarith : 1 + g n ≠ 0)]; ring
    _ ≤ 1 - Real.exp (-g n) := sub_le_sub_left hinv 1

/-- If `J` is a driftless subordinator whose Lévy measure `Q` has finite first moment on
`(0, ∞)`, then `J t` is `P`-integrable for every `t ≥ 0`. -/
theorem HasZeroDriftSubordinatorLaw.integrable_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {J : ℝ → Ω → ℝ} {Q : Measure ℝ} (h : HasZeroDriftSubordinatorLaw P J Q)
    {t : ℝ} (ht : 0 ≤ t) (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) : Integrable (J t) P :=
  (integrable_eval_and_integral_eq h ht hmean).1

/-- First moment of a driftless subordinator: `𝔼[J t] = t * ∫_{x > 0} x dQ` whenever `t ≥ 0`
and `Q` has finite first moment on `(0, ∞)`. -/
theorem HasZeroDriftSubordinatorLaw.integral_eval_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {J : ℝ → Ω → ℝ} {Q : Measure ℝ} (h : HasZeroDriftSubordinatorLaw P J Q)
    {t : ℝ} (ht : 0 ≤ t) (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) :
    ∫ ω, J t ω ∂P = t * ∫ x in Ioi (0 : ℝ), x ∂Q :=
  (integrable_eval_and_integral_eq h ht hmean).2
end StorageExponent

/-! ### Section 3: Kella–Boxma–Mandjes Laplace Transform and Emptiness Identity -/
section KellaBoxmaMandjes
private theorem integrableOn_exp_neg_mul_Ioi {ξ : ℝ} (hξ : 0 < ξ) :
    IntegrableOn (fun t : ℝ ↦ ξ * Real.exp (-ξ * t)) (Ioi (0 : ℝ)) :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hξ) 0).const_mul ξ
private theorem integral_exp_dist_one {ξ : ℝ} (hξ : 0 < ξ) :
    ∫ t in Ioi (0 : ℝ), ξ * Real.exp (-ξ * t) = 1 := by
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hξ) 0]; simp; field_simp [hξ.ne']
private theorem exp_neg_mul_max_sub_eq_integral {α x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) :
    Real.exp (-α * max (x - m) 0) = Real.exp (-α * x) +
      ∫ a in Ioo (0 : ℝ) x, Set.indicator (Iio m) (fun a ↦ α * Real.exp (-α * (x - a))) a := by
  rcases hx.eq_or_lt with rfl | hxp; · simp [hm]
  have hmin0 : 0 ≤ min x m := le_min hxp.le hm
  rw [setIntegral_indicator measurableSet_Iio, show Ioo (0 : ℝ) x ∩ Iio m = Ioo (0 : ℝ) (min x m)
      from ext fun _ ↦ by simp only [mem_inter_iff, mem_Ioo, mem_Iio, lt_min_iff, and_assoc],
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hmin0,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ ↦
      (((hasDerivAt_const a x).sub (hasDerivAt_id a)).const_mul (-α)).exp.congr_deriv
        (by dsimp only [Pi.sub_apply, id_eq]; ring))
      ((by fun_prop : ContinuousOn (fun a : ℝ ↦ α * Real.exp (-α * (x - a)))
        _).intervalIntegrable_of_Icc hmin0)]
  simp only [Pi.sub_apply, id_eq, sub_zero,
    show x - min x m = max (x - m) 0 by rcases le_total x m with h | h <;> simp [h]]; ring
private theorem setIntegral_Ioo_exp_sub_mul_exp {α θ x : ℝ} (hx : 0 ≤ x) (hne : α ≠ θ) :
    ∫ a in Ioo (0 : ℝ) x, (α * Real.exp (-α * (x - a))) * Real.exp (-θ * a) =
      (α / (α - θ)) * (Real.exp (-θ * x) - Real.exp (-α * x)) := by
  rcases hx.eq_or_lt with rfl | hxp; · simp
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hxp.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦
      (α / (α - θ)) * Real.exp (-α * x) * Real.exp ((α - θ) * u)) (fun a _ ↦
      ((((hasDerivAt_id a).const_mul (α - θ)).exp).const_mul
        ((α / (α - θ)) * Real.exp (-α * x))).congr_deriv (by
        have h1 : α / (α - θ) * Real.exp (-α * x) * (Real.exp ((α - θ) * (id a)) * ((α - θ) * 1))
            = α * (Real.exp (-α * x) * Real.exp ((α - θ) * a)) := by
          simp only [id_eq, mul_one]; field_simp [sub_ne_zero.mpr hne]
        rw [h1, ← Real.exp_add, show -α * x + (α - θ) * a = -α * (x - a) + -θ * a by ring,
          Real.exp_add]; ring))
    ((by fun_prop : ContinuousOn (fun a : ℝ ↦ (α * Real.exp (-α * (x - a))) *
      Real.exp (-θ * a)) _).intervalIntegrable_of_Icc hxp.le)]
  simp only [mul_zero, Real.exp_zero, mul_one]; rw [mul_sub]
  simp only [mul_assoc, ← Real.exp_add, show -α * x + (α - θ) * x = -θ * x by ring]
private theorem measurable_probReal_sSup_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SFinite P] {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) :
    Measurable (fun p : ℝ × ℝ ↦ P.real {ω | p.2 < sSup ((L · ω) '' Icc 0 (max p.1 0))}) := by
  have hS : MeasurableSet {p : (ℝ × ℝ) × Ω | p.1.2 < sSup ((L · p.2) '' Icc 0 (max p.1.1 0))} :=
    measurableSet_lt measurable_fst.snd
      (hL.measurable_sSup_uncurry.comp (measurable_snd.prodMk measurable_fst.fst))
  convert (((measurable_const (a := (1 : ℝ≥0∞))).indicator hS).lintegral_prod_right'
    (ν := P)).ennreal_toReal using 1
  ext ⟨t, a⟩; change P.real {ω | a < sSup ((L · ω) '' Icc 0 (max t 0))} =
    (∫⁻ ω, {ω' | a < sSup ((L · ω') '' Icc 0 (max t 0))}.indicator (fun _ ↦ 1) ω ∂P).toReal
  rw [lintegral_indicator (measurableSet_lt measurable_const
    (hL.measurable_sSup_Icc (le_max_right t 0))), setLIntegral_one, measureReal_def]
private theorem laplace_exp_neg_max_sub_sSup_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (hL : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {ξ α x : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hx : 0 ≤ x)
    (hne : α ≠ laplaceRightInverse ψ ξ) :
    (∫ t in Ioi (0 : ℝ), ξ * Real.exp (-ξ * t) *
        ∫ ω, Real.exp (-α * max (x - sSup ((L · ω) '' Icc 0 t)) 0) ∂P) =
      (laplaceRightInverse ψ ξ * Real.exp (-α * x) -
          α * Real.exp (-laplaceRightInverse ψ ξ * x)) / (laplaceRightInverse ψ ξ - α) := by
  have := hL.isLevyProcess.isProbabilityMeasure; set θ := laplaceRightInverse ψ ξ
  have hLp := hL.isLevyProcess
  have hθ_pos := laplaceRightInverse_pos_of_pos hL.continuousOn_psi hL.psi_zero htop hξ
  have hψθ := psi_laplaceRightInverse_eq hL.continuousOn_psi hL.psi_zero htop hξ.le
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) x)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have hinner_t (t : ℝ) (ht : 0 < t) :
      ∫ ω, Real.exp (-α * max (x - sSup ((L · ω) '' Icc 0 t)) 0) ∂P = Real.exp (-α * x) +
        ∫ a in Ioo (0 : ℝ) x, α * Real.exp (-α * (x - a)) *
          P.real {ω | a < sSup ((L · ω) '' Icc 0 t)} := by
    have hM := hLp.measurable_sSup_Icc ht.le
    let K : Ω × ℝ → ℝ := {p : Ω × ℝ | p.2 < sSup ((L · p.1) '' Icc 0 t)}.indicator
      fun p ↦ α * Real.exp (-α * (x - p.2))
    have hK_int : Integrable K (P.prod (volume.restrict (Ioo (0 : ℝ) x))) := by
      refine (integrable_const α).mono' ((Measurable.indicator (by fun_prop)
        (measurableSet_lt measurable_snd (hM.comp measurable_fst))).aestronglyMeasurable) ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem measurableSet_Ioo)] with ⟨_, a⟩ (ha : a ∈ Ioo 0 x)
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)]
      exact (Set.indicator_le_self' (fun _ _ ↦ by positivity) _).trans
        (mul_le_of_le_one_right hα.le (Real.exp_le_one_iff.mpr (by nlinarith [ha.2])))
    simp_rw [show ∀ ω, Real.exp (-α * max (x - sSup ((L · ω) '' Icc 0 t)) 0) =
        Real.exp (-α * x) + ∫ a in Ioo (0 : ℝ) x, K (ω, a) from fun ω ↦
      exp_neg_mul_max_sub_eq_integral hx ((hLp.zero_apply ω).symm.trans_le
        (le_csSup (bdd_Icc_cadlag (f := fun r ↦ L r ω) (hLp.isCadlag ω) ht.le).1
          ⟨0, ⟨le_rfl, ht.le⟩, rfl⟩))]
    rw [integral_add (integrable_const _) hK_int.integral_prod_left, integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_integral_swap (f := fun ω a ↦ K (ω, a)) hK_int]
    refine congrArg _ (setIntegral_congr_fun measurableSet_Ioo fun a _ ↦ ?_)
    rw [show (fun ω ↦ K (ω, a)) = {ω | a < sSup ((L · ω) '' Icc 0 t)}.indicator
        (fun _ ↦ α * Real.exp (-α * (x - a))) from rfl,
      integral_indicator (measurableSet_lt measurable_const hM), setIntegral_const, smul_eq_mul,
      mul_comm]
  let G (p : ℝ × ℝ) : ℝ := ξ * Real.exp (-ξ * p.1) *
    (α * Real.exp (-α * (x - p.2)) * P.real {ω | p.2 < sSup ((L · ω) '' Icc 0 (max p.1 0))})
  have hG_int : Integrable G
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) x))) := by
    refine ((integrableOn_exp_neg_mul_Ioi hξ).mul_prod (integrable_const α)).mono'
      (((by fun_prop : Measurable fun p : ℝ × ℝ ↦ ξ * Real.exp (-ξ * p.1)).mul
        ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ α * Real.exp (-α * (x - p.2))).mul
          (measurable_probReal_sSup_gt hLp))).aestronglyMeasurable) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem measurableSet_Ioo)] with ⟨t, a⟩ (ha : a ∈ Ioo 0 x)
    rw [Real.norm_of_nonneg (by positivity)]
    have hpr1 : P.real {ω | a < sSup ((L · ω) '' Icc 0 (max t 0))} ≤ 1 := by
      rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp [prob_le_one])
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hα.le
      (Real.exp_le_one_iff.mpr (by nlinarith [ha.2]))) measureReal_nonneg).trans
      (mul_le_of_le_one_right hα.le hpr1)) (by positivity)
  have hrew : (∫ t in Ioi (0 : ℝ), ξ * Real.exp (-ξ * t) *
        ∫ ω, Real.exp (-α * max (x - sSup ((L · ω) '' Icc 0 t)) 0) ∂P) =
      ∫ t in Ioi (0 : ℝ),
        (ξ * Real.exp (-ξ * t) * Real.exp (-α * x) + ∫ a in Ioo (0 : ℝ) x, G (t, a)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      rw [hinner_t t ht, mul_add, ← integral_const_mul]
      exact congrArg _ (setIntegral_congr_fun measurableSet_Ioo fun a _ ↦ by
        simp only [G, max_eq_left ht.le, mul_assoc])
  rw [hrew, integral_add ((integrableOn_exp_neg_mul_Ioi hξ).mul_const _)
      hG_int.integral_prod_left, integral_mul_const, integral_exp_dist_one hξ, one_mul,
    integral_integral_swap hG_int, setIntegral_congr_fun measurableSet_Ioo fun a
      (ha : a ∈ Ioo 0 x) ↦ by
      rw [show ∫ t in Ioi (0 : ℝ), G (t, a) = (α * Real.exp (-α * (x - a))) *
          ∫ t in Ioi (0 : ℝ), ξ * Real.exp (-ξ * t) *
            P.real {ω | a < sSup ((L · ω) '' Icc 0 t)} from by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
            dsimp only [G]; rw [max_eq_left ht.le]; ring,
        hL.integral_exp_neg_prob_sSup_gt_eq hξ hθ_pos hψθ ha.1],
    setIntegral_Ioo_exp_sub_mul_exp hx hne]
  dsimp only [θ] at hne ⊢; field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr (Ne.symm hne)]; ring

/-- **Kella–Boxma–Mandjes (2006) finite-time double Laplace transform** in polynomial-cleared
form: for any driftless subordinator `J` with Lévy measure `Q` and storage exponent `ψ`,
for all `ξ > 0`, `α ≥ 0`, and `x ≥ 0`,
`(∫_{0}^{∞} ξ e^{-ξ t} 𝔼[e^{-α V_x(t)}] dt) * (ξ - ψ(α)) =
ξ (e^{-α x} - (α / Φ(ξ)) e^{-Φ(ξ) x})`. -/
theorem HasZeroDriftSubordinatorLaw.integral_exp_neg_storageWorkload_mul_sub_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {J : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : HasZeroDriftSubordinatorLaw P J Q)
    {ξ α x : ℝ} (hξ : 0 < ξ) (hα : 0 ≤ α) (hx : 0 ≤ x) :
    (∫ t in Ioi (0 : ℝ), ξ * Real.exp (-ξ * t) *
        ∫ ω, Real.exp (-α * storageWorkload x J t ω) ∂P) *
      (ξ - subordinatorStorageExponent Q α) =
      ξ * (Real.exp (-α * x) -
        (α / laplaceRightInverse (subordinatorStorageExponent Q) ξ) *
          Real.exp (-laplaceRightInverse (subordinatorStorageExponent Q) ξ * x)) := by
  have := h.1.1.isProbabilityMeasure
  set ψ := subordinatorStorageExponent Q; set θ := laplaceRightInverse ψ ξ
  set L : ℝ → Ω → ℝ := fun t ω ↦ t - J t ω
  have hL : HasLaplaceExponent P L ψ := h.hasLaplaceExponent_id_sub; have hLp := hL.isLevyProcess
  have htop := tendsto_subordinatorStorageExponent_atTop h.2.1
  have hθ_pos := laplaceRightInverse_pos_of_pos hL.continuousOn_psi hL.psi_zero htop hξ
  have hψθ := psi_laplaceRightInverse_eq hL.continuousOn_psi hL.psi_zero htop hξ.le
  rcases hα.eq_or_lt with rfl | hα_pos
  · simp only [neg_zero, zero_mul, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul,
      mul_one, hL.psi_zero, sub_zero, zero_div]; rw [integral_exp_dist_one hξ, one_mul]
  by_cases hαθ : α = θ
  · subst hαθ; change _ * (ξ - ψ θ) = _; rw [hψθ, sub_self, mul_zero]; simp [θ, ψ, hθ_pos.ne']
  let f (m : ℝ) : ℝ := Real.exp (-α * max (x - m) 0); let g (y : ℝ) : ℝ := Real.exp (α * min y 0)
  have hwh := hLp.wienerHopf_bounded_factorization (f := f) (g := g) hξ (by fun_prop) (by fun_prop)
    ⟨1, fun m ↦ by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith [le_max_right (x - m) 0]⟩
    ⟨1, fun y ↦ by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith [min_le_right y 0]⟩
  have hlhs : (∫ t in Ioi (0 : ℝ), ξ * Real.exp (-ξ * t) *
        ∫ ω, f (sSup ((L · ω) '' Icc 0 t)) * g (L t ω - sSup ((L · ω) '' Icc 0 t)) ∂P) =
      ∫ t in Ioi (0 : ℝ), ξ * Real.exp (-ξ * t) *
        ∫ ω, Real.exp (-α * storageWorkload x J t ω) ∂P :=
    setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ congrArg _
      (integral_congr_ae (.of_forall fun ω ↦ by
        have hbdd := (bdd_Icc_cadlag (f := fun r ↦ L r ω) (hLp.isCadlag ω) ht.le).1
        have hmin := min_eq_left (sub_nonpos.mpr (le_csSup hbdd ⟨t, ⟨ht.le, le_rfl⟩, rfl⟩))
        have hV : max (x - sSup ((L · ω) '' Icc 0 t)) 0 +
            (sSup ((L · ω) '' Icc 0 t) - L t ω) = storageWorkload x J t ω := by
          rw [show sSup ((L · ω) '' Icc 0 t) = -sInf ((fun s ↦ J s ω - s) '' Icc 0 t) from by
              simpa [L] using (neg_sInf_sub_eq_sSup (J · ω) t).symm,
            storageWorkload_apply, skorokhodReflect_eq_max_sub_sInf, sub_neg_eq_add]
          set m := sInf ((fun s ↦ J s ω - s) '' Icc 0 t)
          calc max (x + m) 0 + (-m - L t ω)
              = max ((x + m) + (-m - L t ω)) (0 + (-m - L t ω)) := (max_add_add_right _ _ _).symm
            _ = max (x + (J t ω - t)) ((J t ω - t) - m) := by simp only [L]; congr 1 <;> ring
        simp only [f, g, hmin, ← Real.exp_add]; congr 1; rw [← hV]; ring))
  rw [← hlhs, hwh, mul_assoc, laplace_exp_neg_max_sub_sSup_eq hL htop hξ hα_pos hx hαθ,
    show (∫ t in Ioi (0 : ℝ), ξ * Real.exp (-ξ * t) *
        ∫ ω, g (sInf ((L · ω) '' Icc 0 t)) ∂P) * (ξ - ψ α) = (ξ / θ) * (θ - α) by
      rw [setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ congrArg _
        (integral_congr_ae (.of_forall fun ω ↦ by
          have hbdd := (bdd_Icc_cadlag (f := fun r ↦ L r ω) (hLp.isCadlag ω) ht.le).2
          have hmin : min (sInf ((L · ω) '' Icc 0 t)) 0 = sInf ((L · ω) '' Icc 0 t) :=
            min_eq_left ((csInf_le hbdd ⟨0, ⟨le_rfl, ht.le⟩, rfl⟩).trans_eq (hLp.zero_apply ω))
          change g (sInf ((L · ω) '' Icc 0 t)) = Real.exp (α * sInf ((L · ω) '' Icc 0 t))
          simp only [g, hmin]))]
      have hsm := hL.laplace_sInf_exp_mul_psi_sub_eq htop hξ hα_pos
      dsimp only [ψ, θ] at hsm ⊢; linarith]
  have huα : θ - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hαθ)
  dsimp only [θ] at hθ_pos huα ⊢; simp only [neg_mul]; field_simp [hθ_pos.ne', huα]

/-- Explicit **Kella–Boxma–Mandjes (2006) double Laplace transform** when `ξ ≠ ψ(α)`. -/
theorem HasZeroDriftSubordinatorLaw.integral_exp_neg_storageWorkload_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {J : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : HasZeroDriftSubordinatorLaw P J Q)
    {ξ α x : ℝ} (hξ : 0 < ξ) (hα : 0 ≤ α) (hx : 0 ≤ x)
    (hne : ξ ≠ subordinatorStorageExponent Q α) :
    ∫ t in Ioi (0 : ℝ), ξ * Real.exp (-ξ * t) *
        ∫ ω, Real.exp (-α * storageWorkload x J t ω) ∂P =
      (ξ / (ξ - subordinatorStorageExponent Q α)) *
        (Real.exp (-α * x) -
          (α / laplaceRightInverse (subordinatorStorageExponent Q) ξ) *
            Real.exp (-laplaceRightInverse (subordinatorStorageExponent Q) ξ * x)) := by
  have hm := h.integral_exp_neg_storageWorkload_mul_sub_eq hξ hα hx
  rw [← eq_div_iff (sub_ne_zero.mpr hne)] at hm; rw [hm]; ring
private theorem measurable_integral_exp_neg_storageWorkload {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {J : ℝ → Ω → ℝ} (h : IsLevyProcess P J) {x α : ℝ} (hx : 0 ≤ x) :
    Measurable (fun t : ℝ ↦ ∫ ω, Real.exp (-α * storageWorkload x J (max t 0) ω) ∂P) := by
  have := h.isProbabilityMeasure
  have hS : Measurable (fun q : ℝ × Ω ↦ storageWorkload x J (max q.1 0) q.2) := by
    convert h.measurable_storageWorkload_uncurry.comp
      ((measurable_const (a := x)).prodMk (measurable_snd.prodMk measurable_fst)) using 1
    ext ⟨t, ω⟩; simp [max_eq_left hx]
  exact (Real.continuous_exp.measurable.comp
    ((measurable_const (a := -α)).mul hS)).stronglyMeasurable.integral_prod_right'.measurable

/-- **Kella–Boxma–Mandjes emptiness probability Laplace transform**:
`∫_{0}^{∞} ξ e^{-ξ t} P(V_x(t) = 0) dt = (ξ / Φ(ξ)) e^{-Φ(ξ) x}`. -/
theorem HasZeroDriftSubordinatorLaw.integral_exp_neg_probReal_storageWorkload_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {J : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : HasZeroDriftSubordinatorLaw P J Q)
    {ξ x : ℝ} (hξ : 0 < ξ) (hx : 0 ≤ x) :
    ∫ t in Ioi (0 : ℝ), ξ * Real.exp (-ξ * t) * P.real {ω | storageWorkload x J t ω = 0} =
      (ξ / laplaceRightInverse (subordinatorStorageExponent Q) ξ) *
        Real.exp (-laplaceRightInverse (subordinatorStorageExponent Q) ξ * x) := by
  have := h.1.1.isProbabilityMeasure
  set ψ := subordinatorStorageExponent Q; set θ := laplaceRightInverse ψ ξ
  have hL := h.hasLaplaceExponent_id_sub
  have htop := tendsto_subordinatorStorageExponent_atTop h.2.1
  have hθ_pos := laplaceRightInverse_pos_of_pos hL.continuousOn_psi hL.psi_zero htop hξ
  have hlhs : Tendsto (fun α : ℝ ↦ ∫ t in Ioi (0 : ℝ),
        ξ * Real.exp (-ξ * t) * ∫ ω, Real.exp (-α * storageWorkload x J t ω) ∂P) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ),
        ξ * Real.exp (-ξ * t) * P.real {ω | storageWorkload x J t ω = 0})) :=
    tendsto_integral_filter_of_dominated_convergence (fun t ↦ ξ * Real.exp (-ξ * t))
      (.of_forall fun α ↦ (((by fun_prop : Continuous fun t : ℝ ↦
          ξ * Real.exp (-ξ * t)).measurable.mul
        (measurable_integral_exp_neg_storageWorkload h.1.1 (α := α) hx)).aestronglyMeasurable
        ).congr (by filter_upwards [ae_restrict_mem measurableSet_Ioi]
                      with t (ht : 0 < t); simp only [Pi.mul_apply, max_eq_left ht.le]))
      (eventually_atTop.mpr ⟨0, fun α hα ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (integral_exp_neg_le_one hα
          (ae_of_all _ fun ω ↦ storageWorkload_nonneg (h.1.1.isCadlag ω) ht.le))⟩)
      (integrableOn_exp_neg_mul_Ioi hξ) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        exact Tendsto.const_mul _ (tendsto_integral_exp_neg_atTop_measureReal
          (h.1.1.measurable_storageWorkload x ht.le)
          (ae_of_all _ fun ω ↦ storageWorkload_nonneg (h.1.1.isCadlag ω) ht.le)))
  have hfac1 : Tendsto (fun α : ℝ ↦ ξ / (ξ / α - ψ α / α)) atTop (𝓝 (-ξ)) := by
    have hdiv : Tendsto (fun α : ℝ ↦ ψ α / α) atTop (𝓝 1) := by
      simpa [ψ, subordinatorStorageExponent_def] using
        tendsto_subordinator_laplaceExponent_div_atTop h.2.1
    simpa [mul_neg, mul_one] using ((tendsto_const_nhds (x := ξ)).mul
      (((tendsto_const_nhds.div_atTop tendsto_id).sub hdiv).inv₀ (by norm_num))).congr'
        (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
  have hexp_div : Tendsto (fun α : ℝ ↦ Real.exp (-α * x) / α) atTop (𝓝 0) :=
    squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun α hα ↦ by
      rw [Real.norm_of_nonneg (by positivity), ← one_div]
      exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith)) (by linarith)⟩)
      tendsto_inv_atTop_zero
  obtain ⟨A, hA⟩ := eventually_atTop.mp (htop.eventually_ge_atTop (ξ + 1))
  refine tendsto_nhds_unique hlhs (by
    rw [show (ξ / θ) * Real.exp (-θ * x) = (-ξ) * (0 - (1 / θ) * Real.exp (-θ * x)) by ring]
    refine (hfac1.mul (hexp_div.sub
      (tendsto_const_nhds (x := (1 / θ) * Real.exp (-θ * x))))).congr' ?_
    filter_upwards [eventually_ge_atTop (max A 1)] with α hα
    have hne : ξ ≠ ψ α := ne_of_lt (by linarith [hA α ((le_max_left _ _).trans hα)])
    rw [h.integral_exp_neg_storageWorkload_eq hξ (by linarith [(le_max_right _ _).trans hα])
      hx hne]
    change (ξ / (ξ / α - ψ α / α)) * (Real.exp (-α * x) / α - (1 / θ) * Real.exp (-θ * x)) =
      (ξ / (ξ - ψ α)) * (Real.exp (-α * x) - (α / θ) * Real.exp (-θ * x))
    field_simp [(by linarith [(le_max_right _ _).trans hα] : α ≠ 0),
      sub_ne_zero.mpr hne, hθ_pos.ne'])
end KellaBoxmaMandjes

/-! ### Section 4: Past–Future Independence, Stationary Storage Law, and Pollaczek–Khintchine -/
section StationaryLaw
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {J : ℝ → Ω → ℝ} {Q : Measure ℝ}

/-- Independence of post-`s` increments `(J (s + t) - J s)_{t ≥ 0}` and pre-`s` path coordinates
`(J u)_{0 ≤ u ≤ s}` for any càdlàg Lévy process `J`. -/
theorem IsLevyProcess.indepFun_past_future_increments (h : IsLevyProcess P J) {s : ℝ}
    (hs : 0 ≤ s) :
    IndepFun (fun ω (t : ℝ≥0) ↦ J (s + t) ω - J s ω)
      (fun ω (u : Set.Iic (⟨s, hs⟩ : ℝ≥0)) ↦ J u.val ω) P :=
  (h.indepFun_past_future hs).symm.comp measurable_id
    (Measurable.of_eval (f := fun (g : Icc (0 : ℝ) s → ℝ) (u : Set.Iic (⟨s, hs⟩ : ℝ≥0)) ↦
        g ⟨((u.val : ℝ≥0) : ℝ), u.val.val_nonneg, u.property⟩)
      fun u ↦ measurable_pi_apply (⟨((u.val : ℝ≥0) : ℝ), u.val.val_nonneg, u.property⟩ : Icc 0 s))
private theorem tendsto_const_add_nhdsWithin {α : Type*} [TopologicalSpace α] [Add α]
    [ContinuousAdd α] (b a : α) (S T : Set α) (hST : ∀ r ∈ S, b + r ∈ T) :
    Tendsto (fun r ↦ b + r) (𝓝[S] a) (𝓝[T] (b + a)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((continuous_const.add
    continuous_id).tendsto a |>.mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono
    fun _ hr ↦ hST _ hr)

/-- Shifting a càdlàg Lévy process `J` at time `s ≥ 0` yields a càdlàg Lévy process
`t ↦ J (s + t) - J s`. -/
theorem IsLevyProcess.isLevyProcess_shift (h : IsLevyProcess P J) {s : ℝ} (hs : 0 ≤ s) :
    IsLevyProcess P (fun t ω ↦ J (s + t) ω - J s ω) := by
  let s₀ : ℝ≥0 := ⟨s, hs⟩; have hs₀ (r : ℝ≥0) : ((s₀ + r : ℝ≥0) : ℝ) = s + r := rfl
  refine ⟨⟨h.isProbabilityMeasure, fun t ht ↦ (h.measurable_eval (add_nonneg hs ht)).sub
      (h.measurable_eval hs), ae_of_all _ fun _ ↦ by simp, fun n t ht ↦ ?_, fun a b ha hab ↦ ?_,
      fun t ht ε hε ↦ ?_⟩, fun ω ↦ ⟨fun a ↦ ?_, fun a ↦ ?_⟩, fun _ ↦ by simp⟩
  · exact (h.hasIndepIncrements n (fun k ↦ s₀ + t k)
      fun _ _ hij ↦ add_le_add_right (ht hij) s₀).congr fun _ ↦ ae_of_all _ fun _ ↦ by
        simp only [hs₀]; ring
  · rw [show (fun ω ↦ (J (s + b) ω - J s ω) - (J (s + a) ω - J s ω)) =
        fun ω ↦ J (s + b) ω - J (s + a) ω from funext fun _ ↦ by ring,
      show Measure.map (fun ω ↦ J (s + b) ω - J (s + a) ω) P = Measure.map (J (b - a)) P from by
        simpa [add_sub_add_left_eq_sub] using
          h.map_sub_eq (add_nonneg hs ha) (add_le_add_right hab s),
      show Measure.map (fun ω ↦ J (s + (b - a)) ω - J s ω) P = Measure.map (J (b - a)) P from by
        simpa [add_sub_cancel_left] using
          h.map_sub_eq hs (le_add_of_nonneg_right (sub_nonneg.mpr hab))]
  · refine ((h.tendsto_measure_norm_sub_gt (add_nonneg hs ht) hε).comp
      (tendsto_const_add_nhdsWithin s t (Ici 0) (Ici 0) (fun _ hr ↦ add_nonneg hs hr))).congr
        fun r ↦ congrArg P (ext fun _ ↦ by simp only [mem_ofPred_eq, sub_sub_sub_cancel_right])
  · simpa only [ContinuousWithinAt, Function.comp_apply, hs₀] using
      (((h.isCadlag ω).isRightContinuous (s₀ + a)).tendsto.comp (tendsto_const_add_nhdsWithin
        s₀ a (Ioi a) (Ioi (s₀ + a)) (fun _ hr ↦ add_lt_add_right hr s₀))).sub tendsto_const_nhds
  · rcases eq_or_lt_of_le a.val_nonneg with ha0 | _
    · have ha : a = 0 := NNReal.eq ha0.symm; subst ha; exact ⟨0, by simp [nhdsWithin]⟩
    · obtain ⟨l, hl⟩ := (h.isCadlag ω).tendsto_nhdsLT (s₀ + a)
      exact ⟨l - J s ω, by simpa only [Function.comp_apply, hs₀] using (hl.comp
        (tendsto_const_add_nhdsWithin s₀ a (Iio a) (Iio (s₀ + a))
          (fun _ hr ↦ add_lt_add_right hr s₀))).sub tendsto_const_nhds⟩

/-- Finite-dimensional stationarity of post-`s` increments of a càdlàg Lévy process. -/
theorem IsLevyProcess.identDistrib_shift_fin (h : IsLevyProcess P J) {s : ℝ} (hs : 0 ≤ s)
    (F : Finset ℝ≥0) :
    IdentDistrib (fun ω (j : F) ↦ J (s + j.val) ω - J s ω) (fun ω (j : F) ↦ J j.val ω) P P :=
  h.identDistrib_future_fin hs F

/-- One-dimensional marginal stationarity of post-`s` increments of a càdlàg Lévy process. -/
theorem IsLevyProcess.identDistrib_shift (h : IsLevyProcess P J) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : IdentDistrib (fun ω ↦ J (s + t) ω - J s ω) (J t) P P := by
  simpa using h.identDistrib_sub hs (le_add_of_nonneg_right ht)

/-- Shifting a subordinator at time `s ≥ 0` yields a subordinator. -/
theorem IsSubordinator.isSubordinator_shift (h : IsSubordinator P J) {s : ℝ} (hs : 0 ≤ s) :
    IsSubordinator P (fun t ω ↦ J (s + t) ω - J s ω) :=
  ⟨h.1.isLevyProcess_shift hs, fun ω _ ha _ hb hab ↦ sub_le_sub_right
    (h.monotoneOn ω (add_nonneg hs ha) (add_nonneg hs hb) (add_le_add_right hab s)) (J s ω)⟩

/-- Shifting a driftless subordinator with Lévy measure `Q` at time `s ≥ 0` preserves
`HasZeroDriftSubordinatorLaw`. -/
theorem HasZeroDriftSubordinatorLaw.hasZeroDriftSubordinatorLaw_shift
    (h : HasZeroDriftSubordinatorLaw P J Q) {s : ℝ} (hs : 0 ≤ s) :
    HasZeroDriftSubordinatorLaw P (fun t ω ↦ J (s + t) ω - J s ω) Q := by
  refine ⟨h.1.isSubordinator_shift hs, h.2.1, fun t ht lam hlam ↦ ?_⟩
  have hid := ((h.1.1.identDistrib_shift hs ht).comp
    (u := fun x : ℝ ↦ Real.exp (-lam * x)) (by fun_prop)).integral_eq
  dsimp only [Function.comp_apply] at hid; rw [hid, h.2.2 ht hlam]

/-- Strong law decay of net input: under subcritical mean jump rate `∫_{x > 0} x dQ < 1`,
`J t ω - t → -∞` as `t → ∞` almost surely. -/
theorem HasZeroDriftSubordinatorLaw.ae_tendsto_id_sub_atBot
    (h : HasZeroDriftSubordinatorLaw P J Q) (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q)
    (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ J t ω - t) atTop atBot := by
  let μ := ∫ x in Ioi (0 : ℝ), x ∂Q; let Y (i : ℕ) (ω : Ω) : ℝ := J ((i + 1 : ℕ) : ℝ) ω - J i ω
  have heq0 : Y 0 = J 1 := by ext ω; simp [Y, h.1.1.zero_apply ω]
  have hslln := strong_law_ae_real Y (heq0 ▸ h.integrable_eval zero_le_one hmean) (fun i j hij ↦ by
    simpa [Y] using (h.1.1.hasIndepIncrements (max i j + 1) (fun k ↦ (k : ℝ≥0))
      fun _ _ hab ↦ Nat.cast_le.mpr hab).indepFun (show (⟨i, by omega⟩ : Fin (max i j + 1)) ≠
        ⟨j, by omega⟩ from fun heq ↦ hij (Fin.ext_iff.mp heq)))
    fun i ↦ by
      have hid := h.1.1.identDistrib_sub (Nat.cast_nonneg i) (Nat.cast_le.mpr (Nat.le_succ i))
      simpa [Y, heq0, h.1.1.zero_apply, (by push_cast; ring : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1),
        (by push_cast; ring : ((i + 1 : ℕ) : ℝ) - (i : ℝ) = 1)] using hid
  rw [heq0, h.integral_eval_eq zero_le_one hmean, one_mul] at hslln
  filter_upwards [hslln] with ω hω
  have htel (n : ℕ) : ∑ i ∈ Finset.range n, Y i ω = J (n : ℝ) ω := by
    simpa [Y, h.1.1.zero_apply ω] using Finset.sum_range_sub (fun k : ℕ ↦ J (k : ℝ) ω) n
  set c := (1 - μ) / 2; have hc_pos : 0 < c := half_pos (sub_pos.mpr hlt)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((by simpa [htel] using hω :
    Tendsto (fun n : ℕ ↦ J (n : ℝ) ω / (n : ℝ)) atTop (𝓝 μ)).eventually
      (gt_mem_nhds (show μ < μ + c by linarith)))
  refine tendsto_atBot.mpr fun B ↦
    eventually_atTop.mpr ⟨max (max (N : ℝ) 1) ((1 - B) / c), fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have htN : (N : ℝ) ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have htB : 1 - B ≤ t * c := (div_le_iff₀ hc_pos).mp ((le_max_right _ _).trans ht)
  set n := ⌈t⌉₊; have hn_ge : t ≤ (n : ℝ) := Nat.le_ceil t
  have hJn := (div_lt_iff₀ (by linarith)).mp (hN n (by exact_mod_cast htN.trans hn_ge))
  have hJ_mono := h.1.monotoneOn ω (zero_le_one.trans ht1) (Nat.cast_nonneg n) hn_ge
  have hlin : (μ + c - 1) * (n : ℝ) + 1 ≤ B := by
    rw [show μ + c - 1 = -c by simp [c]; ring]
    linarith [mul_le_mul_of_nonneg_left hn_ge hc_pos.le]
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ t)]

/-- Stationary storage law `π` defined as the law of the all-time running supremum
`sup_{s ≥ 0} (J s - s)` via monotone `ℕ`-truncation in `ℝ≥0∞`. -/
def stationaryStorageLaw (P : Measure Ω) (J : ℝ → Ω → ℝ) : Measure ℝ :=
  P.map (fun ω ↦ (⨆ n : ℕ, ENNReal.ofReal (sSup ((fun s ↦ J s ω - s) '' Icc 0 (n : ℝ)))).toReal)
theorem stationaryStorageLaw_def (P : Measure Ω) (J : ℝ → Ω → ℝ) :
    stationaryStorageLaw P J = P.map (fun ω ↦
      (⨆ n : ℕ, ENNReal.ofReal (sSup ((fun s ↦ J s ω - s) '' Icc 0 (n : ℝ)))).toReal) := by
  rw [stationaryStorageLaw]
private theorem measurable_allTimeSup (h : IsLevyProcess P J) :
    Measurable (fun ω ↦
      (⨆ n : ℕ, ENNReal.ofReal (sSup ((fun s ↦ J s ω - s) '' Icc 0 (n : ℝ)))).toReal) :=
  (Measurable.iSup fun n : ℕ ↦ ENNReal.measurable_ofReal.comp
    ((isLevyProcess_sub_id h).measurable_sSup_Icc (Nat.cast_nonneg n))).ennreal_toReal

/-- For a càdlàg Lévy process `J`, `stationaryStorageLaw P J` is a probability measure. -/
theorem IsLevyProcess.isProbabilityMeasure_stationaryStorageLaw (h : IsLevyProcess P J) :
    IsProbabilityMeasure (stationaryStorageLaw P J) := by
  have hP := h.isProbabilityMeasure; rw [stationaryStorageLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_allTimeSup h).aemeasurable).mpr hP

/-- For a càdlàg Lévy process `J`, `stationaryStorageLaw P J` assigns zero mass to `(-∞, 0)`. -/
theorem stationaryStorageLaw_Iio_zero_eq_zero (h : IsLevyProcess P J) :
    stationaryStorageLaw P J (Iio 0) = 0 := by
  rw [stationaryStorageLaw_def, Measure.map_apply (measurable_allTimeSup h) measurableSet_Iio,
    show (fun ω ↦ (⨆ n : ℕ, ENNReal.ofReal
      (sSup ((fun s ↦ J s ω - s) '' Icc 0 (n : ℝ)))).toReal) ⁻¹' Iio 0 = ∅ from by
      ext ω; simp [ENNReal.toReal_nonneg], measure_empty]
private theorem ae_stationaryStorageLaw_nonneg (h : IsLevyProcess P J) :
    ∀ᵐ v ∂stationaryStorageLaw P J, 0 ≤ v := ae_iff.mpr
  (measure_mono_null (fun _ hv ↦ not_le.mp hv) (stationaryStorageLaw_Iio_zero_eq_zero h))
private theorem ae_eventually_sSup_eq_allTimeSup (h : HasZeroDriftSubordinatorLaw P J Q)
    (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1) :
    ∀ᵐ ω ∂P, ∀ᶠ t : ℝ in atTop, sSup ((fun s ↦ J s ω - s) '' Icc 0 t) =
      (⨆ n : ℕ, ENNReal.ofReal (sSup ((fun s ↦ J s ω - s) '' Icc 0 (n : ℝ)))).toReal := by
  have hsub := isLevyProcess_sub_id h.1.1
  filter_upwards [h.ae_tendsto_id_sub_atBot hmean hlt] with ω hω
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hω.eventually (Filter.eventually_le_atBot (-1 : ℝ)))
  set N : ℕ := ⌈max T 0⌉₊; have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNT : T ≤ (N : ℝ) := (le_max_left T 0).trans (Nat.le_ceil _)
  have hbdN := (bdd_Icc_cadlag (f := fun r ↦ J r ω - r) (hsub.isCadlag ω) hN0).1
  have h0 (t : ℝ) (ht : 0 ≤ t) : (0 : ℝ) ∈ (fun s ↦ J s ω - s) '' Icc 0 t :=
    ⟨0, ⟨le_rfl, ht⟩, by simp [h.1.1.zero_apply ω]⟩
  have hS0 (t : ℝ) (ht : 0 ≤ t) : 0 ≤ sSup ((fun s ↦ J s ω - s) '' Icc 0 t) :=
    le_csSup (bdd_Icc_cadlag (f := fun r ↦ J r ω - r) (hsub.isCadlag ω) ht).1 (h0 t ht)
  have hSc (t : ℝ) (ht : (N : ℝ) ≤ t) :
      sSup ((fun s ↦ J s ω - s) '' Icc 0 t) = sSup ((fun s ↦ J s ω - s) '' Icc 0 (N : ℝ)) :=
    le_antisymm (csSup_le ⟨0, h0 t (hN0.trans ht)⟩ fun _ ⟨s, ⟨hs0, _⟩, hs⟩ ↦
        hs ▸ (le_total s (N : ℝ)).elim (fun hsN ↦ le_csSup hbdN ⟨s, ⟨hs0, hsN⟩, rfl⟩)
          (fun hNs ↦ le_trans (le_trans (hT s (hNT.trans hNs)) (by norm_num)) (hS0 _ hN0)))
      (csSup_le_csSup (bdd_Icc_cadlag (f := fun r ↦ J r ω - r) (hsub.isCadlag ω)
        (hN0.trans ht)).1 ⟨0, h0 _ hN0⟩ (image_mono (Icc_subset_Icc_right ht)))
  have hle : (⨆ n : ℕ, ENNReal.ofReal (sSup ((fun s ↦ J s ω - s) '' Icc 0 (n : ℝ)))) =
      ENNReal.ofReal (sSup ((fun s ↦ J s ω - s) '' Icc 0 (N : ℝ))) :=
    le_antisymm (iSup_le fun n ↦ (le_total n N).elim
      (fun hnN ↦ ENNReal.ofReal_le_ofReal (csSup_le_csSup hbdN ⟨0, h0 _ (Nat.cast_nonneg n)⟩
        (image_mono (Icc_subset_Icc_right (Nat.cast_le.mpr hnN)))))
      (fun hNn ↦ by rw [hSc (n : ℝ) (Nat.cast_le.mpr hNn)]))
      (le_iSup (fun n : ℕ ↦ ENNReal.ofReal (sSup ((fun s ↦ J s ω - s) '' Icc 0 (n : ℝ)))) N)
  exact eventually_atTop.mpr ⟨(N : ℝ), fun t ht ↦ by
    rw [hSc t ht, hle, ENNReal.toReal_ofReal (hS0 _ hN0)]⟩
private theorem tendsto_integral_comp_storageWorkload_zero_init
    (h : HasZeroDriftSubordinatorLaw P J Q) (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q)
    (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) (hΦ_bd : ∀ x, |Φ x| ≤ 1) :
    Tendsto (fun t : ℝ ↦ ∫ ω, Φ (storageWorkload 0 J t ω) ∂P)
      atTop (𝓝 (∫ v, Φ v ∂stationaryStorageLaw P J)) := by
  have := h.1.1.isProbabilityMeasure; have hsub := isLevyProcess_sub_id h.1.1
  let Ys (s : ℝ) (ω : Ω) : ℝ := sSup ((fun r ↦ J r ω - r) '' Icc 0 (max s 0))
  have hid (t : ℝ) (ht : 0 ≤ t) : ∫ ω, Φ (storageWorkload 0 J t ω) ∂P = ∫ ω, Φ (Ys t ω) ∂P := by
    simp_rw [fun ω ↦ show storageWorkload 0 J t ω =
        sSup ((fun r ↦ (J t ω - t) - (J r ω - r)) '' Icc 0 t) from by
      rw [storageWorkload_apply]; exact skorokhodReflect_zero_init_eq_sSup (hsub.isCadlag ω)
        (by simp [h.1.1.zero_apply ω]) ht]
    simpa only [Function.comp_apply, Ys, max_eq_left ht] using
      ((hsub.identDistrib_sSup_sub_eq_sSup ht).comp hΦ).integral_eq
  rw [stationaryStorageLaw_def, integral_map (measurable_allTimeSup h.1.1).aemeasurable
    hΦ.aestronglyMeasurable]
  exact (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ((hΦ.comp (hsub.measurable_sSup_Icc
      ht)).aestronglyMeasurable.congr (.of_forall fun ω ↦ by
        simp only [Function.comp_apply, Ys, max_eq_left ht])))
    (.of_forall fun _ ↦ ae_of_all _ fun ω ↦ by simpa using hΦ_bd (Ys _ ω)) (integrable_const _)
    (by filter_upwards [ae_eventually_sSup_eq_allTimeSup h hmean hlt] with ω hω
        exact tendsto_const_nhds.congr' ((hω.and (eventually_ge_atTop (0 : ℝ))).mono
          fun t ⟨ht', ht0⟩ ↦ by simp only [Ys, max_eq_left ht0, ht']))).congr'
    (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hid t ht).symm)
private theorem tendsto_integral_exp_neg_zero_init (h : HasZeroDriftSubordinatorLaw P J Q)
    (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1)
    {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun t : ℝ ↦ ∫ ω, Real.exp (-α * storageWorkload 0 J t ω) ∂P)
      atTop (𝓝 (∫ v, Real.exp (-α * v) ∂stationaryStorageLaw P J)) := by
  have := h.1.1.isProbabilityMeasure_stationaryStorageLaw
  have h0 := tendsto_integral_comp_storageWorkload_zero_init h hmean hlt
    (Φ := fun v ↦ Real.exp (-α * max v 0)) (by fun_prop) (fun v ↦ by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith [le_max_right v 0])
  rw [integral_congr_ae ((ae_stationaryStorageLaw_nonneg h.1.1).mono fun v hv ↦ by
    rw [max_eq_left hv])] at h0
  exact h0.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ integral_congr_ae
    (ae_of_all _ fun ω ↦ by rw [max_eq_left (storageWorkload_nonneg (h.1.1.isCadlag ω) ht)]))

/-- **Generalized Pollaczek–Khintchine formula** for the stationary storage law (`α > 0`):
under subcritical mean jump rate `∫_{x > 0} x dQ < 1`,
`𝔼_π[e^{-α V}] = α * (1 - ∫_{x > 0} x dQ) / ψ(α)`. -/
theorem HasZeroDriftSubordinatorLaw.integral_exp_neg_stationaryStorageLaw_of_pos
    (h : HasZeroDriftSubordinatorLaw P J Q) (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q)
    (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1) {α : ℝ} (hα : 0 < α) :
    ∫ v, Real.exp (-α * v) ∂stationaryStorageLaw P J =
      α * (1 - ∫ x in Ioi (0 : ℝ), x ∂Q) / subordinatorStorageExponent Q α := by
  have := h.1.1.isProbabilityMeasure
  set ψ := subordinatorStorageExponent Q; set Φ := laplaceRightInverse ψ
  have hL : HasLaplaceExponent P (fun t ω ↦ t - J t ω) ψ := h.hasLaplaceExponent_id_sub
  have htop := tendsto_subordinatorStorageExponent_atTop h.2.1
  let g (t : ℝ) : ℝ := ∫ ω, Real.exp (-α * storageWorkload 0 J t ω) ∂P
  have habel : Tendsto (fun ξ : ℝ ↦ ∫ t in Ioi (0 : ℝ), ξ * Real.exp (-ξ * t) * g t)
      (𝓝[>] 0) (𝓝 (∫ v, Real.exp (-α * v) ∂stationaryStorageLaw P J)) := by
    have hlim_u := tendsto_integral_filter_of_dominated_convergence
      (F := fun ξ u ↦ Real.exp (-u) * g (u / ξ)) (fun u : ℝ ↦ Real.exp (-u))
      (eventually_mem_nhdsWithin.mono fun ξ (hξ : 0 < ξ) ↦ ((Real.continuous_exp.measurable.comp
        measurable_neg).mul ((measurable_integral_exp_neg_storageWorkload h.1.1
          (α := α) le_rfl).comp (measurable_id.div_const ξ))).aestronglyMeasurable.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
        simp [g, max_eq_left (div_nonneg hu.le hξ.le)]))
      (eventually_mem_nhdsWithin.mono fun ξ (hξ : 0 < ξ) ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _)
          (integral_nonneg fun _ ↦ Real.exp_nonneg _))]
        exact mul_le_of_le_one_right (Real.exp_nonneg _) (integral_exp_neg_le_one hα.le
          (ae_of_all _ fun ω ↦ storageWorkload_nonneg (h.1.1.isCadlag ω)
            (div_nonneg hu.le hξ.le))))
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr one_pos) 0).congr_fun
        (fun _ _ ↦ by simp) measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
          exact Tendsto.const_mul _ ((tendsto_integral_exp_neg_zero_init h hmean hlt hα.le).comp
            (Tendsto.const_mul_atTop hu tendsto_inv_nhdsGT_zero)))
    rw [integral_mul_const, show ∫ u in Ioi (0 : ℝ), Real.exp (-u) = 1 from by
      simpa using integral_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0, one_mul] at hlim_u
    refine hlim_u.congr' (eventually_mem_nhdsWithin.mono fun ξ (hξ : 0 < ξ) ↦ ?_)
    have h1 := integral_comp_mul_left_Ioi' (fun u : ℝ ↦ Real.exp (-u) * g (u / ξ)) 0 hξ
    rw [mul_zero] at h1; rw [← h1, smul_eq_mul, ← integral_const_mul]
    exact (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [mul_div_cancel_left₀ t hξ.ne', neg_mul, mul_assoc]).symm
  have hΦ0 : Φ 0 = 0 := by
    have hset : {w : ℝ | 0 ≤ w ∧ ψ w ≤ 0} = {0} := ext fun w ↦
      ⟨fun ⟨hw0, hwψ⟩ ↦ le_antisymm (by_contra fun hlt0 ↦ not_lt_of_ge hwψ
        (subordinatorStorageExponent_pos_of_mean_lt_one h.2.1 hmean hlt (not_le.mp hlt0))) hw0,
       by rintro rfl; exact ⟨le_rfl, hL.psi_zero.le⟩⟩
    dsimp only [Φ]; rw [laplaceRightInverse_def, hset, csSup_singleton]
  have hrat : Tendsto (fun ξ : ℝ ↦ ξ / Φ ξ) (𝓝[>] 0) (𝓝 (1 - ∫ x in Ioi (0 : ℝ), x ∂Q)) :=
    ((tendsto_subordinatorStorageExponent_div_nhdsGT h.2.1 hmean).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
        simpa [Φ, hΦ0] using (continuousOn_laplaceRightInverse hL.convexOn_psi hL.continuousOn_psi
          hL.psi_zero htop 0 (mem_Ici.mpr le_rfl)).tendsto.mono_left
          (nhdsWithin_mono 0 Ioi_subset_Ici_self))
        (eventually_mem_nhdsWithin.mono fun ξ (hξ : 0 < ξ) ↦
          laplaceRightInverse_pos_of_pos hL.continuousOn_psi hL.psi_zero htop hξ))).congr'
      (eventually_mem_nhdsWithin.mono fun ξ (hξ : 0 < ξ) ↦ by
        change ψ (laplaceRightInverse ψ ξ) / laplaceRightInverse ψ ξ = ξ / laplaceRightInverse ψ ξ
        rw [psi_laplaceRightInverse_eq hL.continuousOn_psi hL.psi_zero htop hξ.le])
  have hag : Tendsto (fun ξ : ℝ ↦ (∫ t in Ioi (0 : ℝ), ξ * Real.exp (-ξ * t) * g t) * (ξ - ψ α))
      (𝓝[>] 0) (𝓝 (0 - α * (1 - ∫ x in Ioi (0 : ℝ), x ∂Q))) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).sub (tendsto_const_nhds.mul hrat)).congr'
      (eventually_mem_nhdsWithin.mono fun ξ (hξ : 0 < ξ) ↦ by
        have hk := h.integral_exp_neg_storageWorkload_mul_sub_eq hξ hα.le le_rfl
        simp only [mul_zero, Real.exp_zero, mul_one] at hk
        change ξ - α * (ξ / Φ ξ) = (∫ t in Ioi (0 : ℝ), ξ * Real.exp (-ξ * t) * g t) * (ξ - ψ α)
        rw [hk]; ring)
  exact (eq_div_iff (subordinatorStorageExponent_pos_of_mean_lt_one h.2.1 hmean hlt hα).ne').mpr
    (by linarith [tendsto_nhds_unique (habel.mul ((tendsto_id.mono_left nhdsWithin_le_nhds).sub
      (tendsto_const_nhds (x := ψ α)))) hag])

/-- Polynomial-cleared **Generalized Pollaczek–Khintchine formula** for all `α ≥ 0`. -/
theorem HasZeroDriftSubordinatorLaw.integral_exp_neg_stationaryStorageLaw_mul_eq
    (h : HasZeroDriftSubordinatorLaw P J Q) (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q)
    (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1) {α : ℝ} (hα : 0 ≤ α) :
    (∫ v, Real.exp (-α * v) ∂stationaryStorageLaw P J) * subordinatorStorageExponent Q α =
      α * (1 - ∫ x in Ioi (0 : ℝ), x ∂Q) := by
  rcases hα.eq_or_lt with rfl | hα_pos; · simp
  · rw [h.integral_exp_neg_stationaryStorageLaw_of_pos hmean hlt hα_pos, div_mul_cancel₀ _
      (subordinatorStorageExponent_pos_of_mean_lt_one h.2.1 hmean hlt hα_pos).ne']

/-- **Stationary emptiness probability**:
`(stationaryStorageLaw P J).real {0} = 1 - ∫_{x > 0} x dQ` under subcritical mean jump rate
`∫_{x > 0} x dQ < 1`. -/
theorem HasZeroDriftSubordinatorLaw.measureReal_stationaryStorageLaw_singleton_zero
    (h : HasZeroDriftSubordinatorLaw P J Q) (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q)
    (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1) :
    (stationaryStorageLaw P J).real {0} = 1 - ∫ x in Ioi (0 : ℝ), x ∂Q := by
  have := h.1.1.isProbabilityMeasure_stationaryStorageLaw; let ν := stationaryStorageLaw P J
  have hdiv : Tendsto (fun α : ℝ ↦ subordinatorStorageExponent Q α / α) atTop (𝓝 1) := by
    simpa [subordinatorStorageExponent_def] using
      tendsto_subordinator_laplaceExponent_div_atTop h.2.1
  refine tendsto_nhds_unique (tendsto_integral_exp_neg_atTop_measureReal (μ := ν) measurable_id
    (ae_stationaryStorageLaw_nonneg h.1.1))
    (((div_one (1 - ∫ x in Ioi (0 : ℝ), x ∂Q)) ▸
      (tendsto_const_nhds.div hdiv one_ne_zero)).congr' (eventually_atTop.mpr ⟨1, fun α hα ↦ by
        have hψ :=
          (subordinatorStorageExponent_pos_of_mean_lt_one h.2.1 hmean hlt (by linarith)).ne'
        change (1 - ∫ x in Ioi (0 : ℝ), x ∂Q) / (subordinatorStorageExponent Q α / α) =
          ∫ v, Real.exp (-α * v) ∂stationaryStorageLaw P J
        rw [h.integral_exp_neg_stationaryStorageLaw_of_pos hmean hlt (by linarith)]
        field_simp [(by linarith : α ≠ 0), hψ]⟩))
private theorem ext_of_nonneg_laplace_eq {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0)
    (hlap : ∀ α : ℝ, 0 ≤ α → ∫ x, Real.exp (-α * x) ∂μ = ∫ x, Real.exp (-α * x) ∂ν) :
    μ = ν := by
  have hae (ρ : Measure ℝ) (hρ : ρ (Iio 0) = 0) : ∀ᵐ v ∂ρ, 0 ≤ v :=
    ae_iff.mpr (measure_mono_null (fun _ hv ↦ not_le.mp hv) hρ)
  have hi (ρ : Measure ℝ) (hρ : ρ (Iio 0) = 0) (α : ℝ) :
      ∫ a, Real.exp (-α * (a.toNNReal : ℝ)) ∂ρ = ∫ a, Real.exp (-α * a) ∂ρ :=
    integral_congr_ae ((hae ρ hρ).mono fun v hv ↦ by simp [Real.coe_toNNReal v hv])
  have hnn : μ.map Real.toNNReal = ν.map Real.toNNReal := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun α hα ↦ ?_
    have hc : Continuous fun v : ℝ≥0 ↦ Real.exp (-α * (v : ℝ)) := by fun_prop
    rw [integral_map continuous_real_toNNReal.measurable.aemeasurable hc.aestronglyMeasurable,
      integral_map continuous_real_toNNReal.measurable.aemeasurable hc.aestronglyMeasurable,
      hi μ hμ α, hlap α hα, hi ν hν α]
  have hback (ρ : Measure ℝ) (hρ : ρ (Iio 0) = 0) :
      (ρ.map Real.toNNReal).map ((↑) : ℝ≥0 → ℝ) = ρ :=
    (Measure.map_map NNReal.continuous_coe.measurable continuous_real_toNNReal.measurable).trans
      ((Measure.map_congr ((hae ρ hρ).mono fun v hv ↦ by simp [Real.coe_toNNReal v hv])).trans
        Measure.map_id)
  rw [← hback μ hμ, hnn, hback ν hν]
private theorem abs_exp_neg_sub_le_one {α y₁ y₂ : ℝ} (hα : 0 ≤ α) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    |Real.exp (-α * y₁) - Real.exp (-α * y₂)| ≤ 1 := by
  have h1 : Real.exp (-α * y₁) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 : Real.exp (-α * y₂) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  exact abs_le.mpr
    ⟨by linarith [Real.exp_nonneg (-α * y₁)], by linarith [Real.exp_nonneg (-α * y₂)]⟩
private theorem cadlag_sSup_Icc_eq_iSup_dense {u : ℝ} (hu : 0 ≤ u) :
    ∃ d : ℕ → ℝ, (∀ n : ℕ, d n ∈ Icc 0 u) ∧ ∀ {f : ℝ → ℝ},
      IsCadlag (fun r : ℝ≥0 ↦ f (r : ℝ)) → 0 ≤ sSup (f '' Icc 0 u) →
      sSup (f '' Icc 0 u) = sSup (range fun n ↦ max 0 (f (d n))) := by
  let D : Set ℝ := (range ((↑) : ℚ → ℝ) ∩ Icc 0 u) ∪ {u}
  have hDsub : D ⊆ Icc 0 u :=
    union_subset inter_subset_right (singleton_subset_iff.mpr ⟨hu, le_rfl⟩)
  obtain ⟨d, hd⟩ := (((countable_range ((↑) : ℚ → ℝ)).mono inter_subset_left).union
    (countable_singleton u)).exists_eq_range ⟨u, Or.inr rfl⟩
  have hd_eq : D = range d := hd; have hd_mem (n : ℕ) : d n ∈ Icc 0 u := hDsub (hd_eq ▸ ⟨n, rfl⟩)
  refine ⟨d, hd_mem, fun {f} hf hf0 ↦ ?_⟩; have hbdd := (bdd_Icc_cadlag hf hu).1
  have hIm : sSup (f '' Icc 0 u) = sSup (range fun n ↦ f (d n)) := by
    rw [show (range fun n ↦ f (d n)) = f '' D from by rw [hd_eq, ← Set.range_comp]; rfl]
    refine le_antisymm (csSup_le ⟨f u, ⟨u, ⟨hu, le_rfl⟩, rfl⟩⟩ ?_)
      (csSup_le_csSup hbdd ⟨f u, u, Or.inr rfl, rfl⟩ (image_mono hDsub))
    rintro _ ⟨r, ⟨hr0, hru⟩, rfl⟩; rcases eq_or_lt_of_le hru with rfl | hlt
    · exact le_csSup (hbdd.mono (image_mono hDsub)) ⟨r, Or.inr rfl, rfl⟩
    · by_contra! hgt
      have hrc : ContinuousWithinAt f (Ici r) r := by
        have hrc0 : ContinuousWithinAt (fun s : ℝ≥0 ↦ f s) (Ici r.toNNReal) r.toNNReal :=
          Ioi_union_left (a := r.toNNReal) ▸ continuousWithinAt_union.mpr
            ⟨hf.isRightContinuous r.toNNReal, continuousWithinAt_singleton⟩
        simpa [ContinuousWithinAt, Real.coe_toNNReal r hr0] using (hrc0.tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨(continuous_real_toNNReal.tendsto r).mono_left
            nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun _ (hs : r ≤ _) ↦
              Real.toNNReal_le_toNNReal hs⟩)).congr' (eventually_nhdsWithin_of_forall
          fun s (hs : r ≤ s) ↦ by
            change f (s.toNNReal : ℝ) = f s; rw [Real.coe_toNNReal s (hr0.trans hs)])
      obtain ⟨δ, _, hball⟩ := Metric.mem_nhdsWithin_iff.mp
        ((hrc.mono Ioi_subset_Ici_self).tendsto (Ioi_mem_nhds hgt))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hlt (show r < r + δ by linarith))
      exact not_lt_of_ge (le_csSup (hbdd.mono (image_mono hDsub)) ⟨(q : ℝ),
        Or.inl ⟨mem_range_self q, ⟨hr0.trans hq1.le, hq2.le.trans (min_le_left _ _)⟩⟩, rfl⟩)
        (hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq1)]
                   linarith [lt_of_lt_of_le hq2 (min_le_right _ _)], hq1⟩)
  have hbdR : BddAbove (range fun n ↦ max 0 (f (d n))) := ⟨sSup (f '' Icc 0 u), by
    rintro _ ⟨n, rfl⟩; exact max_le hf0 (le_csSup hbdd ⟨d n, hd_mem n, rfl⟩)⟩
  refine le_antisymm ?_ (csSup_le ⟨max 0 (f (d 0)), 0, rfl⟩ fun _ ⟨n, hn⟩ ↦
    hn ▸ max_le hf0 (le_csSup hbdd ⟨d n, hd_mem n, rfl⟩))
  rw [hIm]; exact csSup_le ⟨f (d 0), 0, rfl⟩ fun _ ⟨n, hn⟩ ↦
    hn ▸ (le_max_right 0 _).trans (le_csSup hbdR ⟨n, rfl⟩)
private theorem measurable_past_workload_eval (h : IsLevyProcess P J) {s : ℝ} (hs : 0 ≤ s) :
    ∃ (fX : (Set.Iic (⟨s, hs⟩ : ℝ≥0) → ℝ) → ℝ), Measurable fX ∧
      ∀ ω, fX (fun u ↦ J u.val ω) = storageWorkload 0 J s ω := by
  let s₀ : ℝ≥0 := ⟨s, hs⟩; obtain ⟨ds, hds_mem, hds⟩ := cadlag_sSup_Icc_eq_iSup_dense hs
  refine ⟨fun G ↦ max (G ⟨s₀, le_rfl⟩ - s) ((G ⟨s₀, le_rfl⟩ - s) +
    (⨆ n : ℕ, ENNReal.ofReal (max 0 (ds n - G ⟨⟨ds n, (hds_mem n).1⟩, (hds_mem n).2⟩))).toReal),
    ((measurable_pi_apply (⟨s₀, le_rfl⟩ : Set.Iic s₀)).sub measurable_const).max
      (((measurable_pi_apply (⟨s₀, le_rfl⟩ : Set.Iic s₀)).sub measurable_const).add
        (Measurable.iSup fun n : ℕ ↦ ENNReal.measurable_ofReal.comp
          (measurable_const.max (measurable_const.sub (measurable_pi_apply
            (⟨⟨ds n, (hds_mem n).1⟩, (hds_mem n).2⟩ : Set.Iic s₀))))).ennreal_toReal), fun ω ↦ ?_⟩
  have hcad := NNReal.continuous_coe.isCadlag.sub (h.isCadlag ω)
  have hS0 : 0 ≤ sSup ((fun r ↦ r - J r ω) '' Icc 0 s) :=
    le_csSup (bdd_Icc_cadlag hcad hs).1 ⟨0, ⟨le_rfl, hs⟩, by simp [h.zero_apply ω]⟩
  have hbd : BddAbove (range fun n ↦ max 0 (ds n - J (ds n) ω)) := ⟨sSup ((fun r ↦ r - J r ω) ''
    Icc 0 s), by rintro _ ⟨n, rfl⟩; exact max_le hS0 (le_csSup (bdd_Icc_cadlag hcad hs).1
      ⟨ds n, hds_mem n, rfl⟩)⟩
  have hnt : (⨆ n : ℕ, ENNReal.ofReal (max 0 (ds n - J (ds n) ω))) ≠ ⊤ := ne_top_of_le_ne_top
    ENNReal.ofReal_ne_top (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (le_csSup hbd ⟨n, rfl⟩))
  have heq : (⨆ n : ℕ, ENNReal.ofReal (max 0 (ds n - J (ds n) ω))).toReal =
      sSup (range fun n ↦ max 0 (ds n - J (ds n) ω)) := le_antisymm
    (ENNReal.toReal_le_of_le_ofReal (le_csSup_of_le hbd ⟨0, rfl⟩ (le_max_left _ _))
      (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (le_csSup hbd ⟨n, rfl⟩)))
    (csSup_le ⟨max 0 (ds 0 - J (ds 0) ω), 0, rfl⟩ fun _ ⟨n, hn⟩ ↦ hn ▸
      (ENNReal.ofReal_le_iff_le_toReal hnt).mp
        (le_iSup (fun m : ℕ ↦ ENNReal.ofReal (max 0 (ds m - J (ds m) ω))) n))
  change max (J s ω - s) ((J s ω - s) +
    (⨆ n : ℕ, ENNReal.ofReal (max 0 (ds n - J (ds n) ω))).toReal) = storageWorkload 0 J s ω
  rw [heq, ← hds hcad hS0, storageWorkload_apply, skorokhodReflect_eq_max_sub_sInf, zero_add,
    sub_eq_add_neg (J s ω - s), neg_sInf_sub_eq_sSup]
private theorem tendsto_integral_exp_neg_bounded {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {V : ℕ → α → ℝ} {Vlim : α → ℝ}
    (hVm : ∀ N, Measurable (V N)) (hc : ℝ) (hc0 : 0 ≤ hc)
    (hVnn : ∀ N ω, 0 ≤ V N ω) (hlim : ∀ ω, Tendsto (fun N ↦ V N ω) atTop (𝓝 (Vlim ω))) :
    Tendsto (fun N ↦ ∫ ω, Real.exp (-hc * V N ω) ∂μ) atTop
      (𝓝 (∫ ω, Real.exp (-hc * Vlim ω) ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun N ↦
    (Real.continuous_exp.measurable.comp
      ((measurable_const (a := -hc)).mul (hVm N))).aestronglyMeasurable) (integrable_const _)
    (fun N ↦ ae_of_all _ fun ω ↦ norm_exp_neg_mul_le_one hc0 (hVnn N ω))
    (ae_of_all _ fun ω ↦ (Real.continuous_exp.continuousAt.comp
      ((continuous_const.mul continuous_id).continuousAt)).tendsto.comp (hlim ω))
private theorem stationaryStorageLaw_shift_step (h : IsLevyProcess P J)
    {s t α : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hα : 0 ≤ α) :
    ∫ ω, Real.exp (-α * storageWorkload 0 J (s + t) ω) ∂P = ∫ ω, (∫ ω',
      Real.exp (-α * storageWorkload (max (storageWorkload 0 J s ω) 0) J t ω') ∂P) ∂P := by
  have := h.isProbabilityMeasure; obtain ⟨dt, hdt_mem, hdt⟩ := cadlag_sSup_Icc_eq_iSup_dense ht
  let Z (ω : Ω) (u : ℝ≥0) : ℝ := J (s + u) ω - J s ω; let W (ω : Ω) := storageWorkload 0 J s ω
  let S (N : ℕ) : Finset ℝ≥0 :=
    insert ⟨t, ht⟩ ((Finset.range (N + 1)).image fun n ↦ ⟨dt n, (hdt_mem n).1⟩)
  let htS (N : ℕ) : S N := ⟨⟨t, ht⟩, Finset.mem_insert_self _ _⟩
  let dtS (N : ℕ) (n : Fin (N + 1)) : S N := ⟨⟨dt n, (hdt_mem n).1⟩,
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr n.isLt))⟩
  let evalMax (N : ℕ) (x : ℝ) (H : S N → ℝ) : ℝ := max 0 (max (max x 0 + (H (htS N) - t))
    ((H (htS N) - t) + Finset.univ.sup' Finset.univ_nonempty fun n : Fin (N + 1) ↦
      max 0 (dt n - H (dtS N n))))
  have heval_meas (N : ℕ) : Measurable (fun q : ℝ × (S N → ℝ) ↦ evalMax N q.1 q.2) := by
    have hm1 : Measurable fun q : ℝ × (S N → ℝ) ↦ q.2 (htS N) - t :=
      ((measurable_pi_apply (htS N)).comp measurable_snd).sub measurable_const
    let g : Fin (N + 1) → ℝ × (S N → ℝ) → ℝ := fun n q ↦ max 0 (dt n - q.2 (dtS N n))
    have hm2 : Measurable fun q : ℝ × (S N → ℝ) ↦ Finset.univ.sup' Finset.univ_nonempty
        fun n ↦ g n q := by
      simp_rw [← Finset.sup'_apply Finset.univ_nonempty g]
      exact Finset.measurable_sup' Finset.univ_nonempty fun n _ ↦ measurable_const.max
        (measurable_const.sub ((measurable_pi_apply (dtS N n)).comp measurable_snd))
    exact measurable_const.max (((measurable_fst.max measurable_const).add hm1).max (hm1.add hm2))
  have hV_lim (x : ℝ) {K : ℝ → Ω → ℝ} (hK : IsLevyProcess P K) (ω : Ω) :
      Tendsto (fun N : ℕ ↦ evalMax N x (fun j : S N ↦ K j.val ω))
        atTop (𝓝 (storageWorkload (max x 0) K t ω)) := by
    have hcad := NNReal.continuous_coe.isCadlag.sub (hK.isCadlag ω)
    have hS0 : 0 ≤ sSup ((fun r ↦ r - K r ω) '' Icc 0 t) :=
      le_csSup (bdd_Icc_cadlag hcad ht).1 ⟨0, ⟨le_rfl, ht⟩, by simp [hK.zero_apply ω]⟩
    have hbdR : BddAbove (range fun n ↦ max 0 (dt n - K (dt n) ω)) := ⟨sSup ((fun r ↦ r - K r ω) ''
      Icc 0 t), by rintro _ ⟨n, rfl⟩; exact max_le hS0 (le_csSup (bdd_Icc_cadlag hcad ht).1
        ⟨dt n, hdt_mem n, rfl⟩)⟩
    have ht_sup : Tendsto (fun N : ℕ ↦ Finset.univ.sup' Finset.univ_nonempty
        fun n : Fin (N + 1) ↦ max 0 (dt n - K (dt n) ω)) atTop
        (𝓝 (sSup ((fun r ↦ r - K r ω) '' Icc 0 t))) := by
      rw [hdt hcad hS0]
      refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ eventually_atTop.mpr ⟨0, fun N _ ↦
        (Finset.sup'_le _ _ fun n _ ↦ le_csSup hbdR ⟨n.val, rfl⟩).trans_lt hc⟩⟩
      obtain ⟨_, ⟨n, rfl⟩, hnc⟩ := exists_lt_of_lt_csSup
        (⟨max 0 (dt 0 - K (dt 0) ω), 0, rfl⟩ : (range fun m ↦ max 0 (dt m - K (dt m) ω)).Nonempty)
        hc
      exact eventually_atTop.mpr ⟨n, fun N hNn ↦ hnc.trans_le (Finset.le_sup' (fun k : Fin (N + 1) ↦
        max 0 (dt k - K (dt k) ω)) (Finset.mem_univ (⟨n, by omega⟩ : Fin (N + 1))))⟩
    rw [← show max 0 (max (max x 0 + (K t ω - t)) ((K t ω - t) +
          sSup ((fun r ↦ r - K r ω) '' Icc 0 t))) = storageWorkload (max x 0) K t ω from by
      rw [eq_comm, ← max_eq_right (storageWorkload_nonneg (x := max x 0) (hK.isCadlag ω) ht),
        storageWorkload_apply, skorokhodReflect_eq_max_sub_sInf, sub_eq_add_neg (K t ω - t),
        neg_sInf_sub_eq_sSup]]
    exact tendsto_const_nhds.max (tendsto_const_nhds.max (tendsto_const_nhds.add ht_sup))
  obtain ⟨fX, hfX_meas, hfX_eq⟩ := measurable_past_workload_eval h hs
  have hmW : Measurable W := h.measurable_storageWorkload 0 hs
  have hmZ (N : ℕ) : Measurable (fun ω (j : S N) ↦ Z ω j.val) := Measurable.of_eval fun j ↦
    (h.measurable_eval (add_nonneg hs j.val.val_nonneg)).sub (h.measurable_eval hs)
  have hmJ (N : ℕ) : Measurable (fun ω (j : S N) ↦ J j.val ω) :=
    Measurable.of_eval fun j ↦ h.measurable_eval j.val.val_nonneg
  have hV_int (N : ℕ) : ∫ ω, Real.exp (-α * evalMax N (W ω) (fun j : S N ↦ Z ω j.val)) ∂P =
      ∫ ω, ∫ ω', Real.exp (-α * evalMax N (W ω) (fun j : S N ↦ J j.val ω')) ∂P ∂P := by
    have hmap := ((show IndepFun W (fun ω (j : S N) ↦ Z ω j.val) P from by
        rw [show W = fX ∘ (fun ω u ↦ J u.val ω) from funext fun ω ↦ (hfX_eq ω).symm]
        exact (h.indepFun_past_future_increments hs).symm.comp hfX_meas
          (Measurable.of_eval fun j : S N ↦ measurable_pi_apply j.val)).map_prod_eq_prod_map_map
      hmW.aemeasurable (hmZ N).aemeasurable)
    rw [(h.identDistrib_shift_fin hs (S N)).map_eq, Measure.map_prod_map P P hmW (hmJ N)] at hmap
    have he : Measurable fun q : ℝ × (S N → ℝ) ↦ Real.exp (-α * evalMax N q.1 q.2) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul (heval_meas N))
    refine (integral_map (hmW.prodMk (hmZ N)).aemeasurable he.aestronglyMeasurable).symm.trans ?_
    rw [hmap, integral_map (hmW.prodMap (hmJ N)).aemeasurable he.aestronglyMeasurable]
    exact integral_prod _ (Integrable.of_bound (he.comp (hmW.prodMap (hmJ N))).aestronglyMeasurable
      1 (ae_of_all _ fun _ ↦ norm_exp_neg_mul_le_one hα (le_max_left _ _)))
  have hlhs : Tendsto (fun N : ℕ ↦ ∫ ω, Real.exp (-α * evalMax N (W ω) (fun j : S N ↦ Z ω j.val))
      ∂P) atTop (𝓝 (∫ ω, Real.exp (-α * storageWorkload 0 J (s + t) ω) ∂P)) := by
    have h1 := tendsto_integral_exp_neg_bounded (μ := P) (fun N ↦ (heval_meas N).comp
      (hmW.prodMk (hmZ N))) α hα (fun _ _ ↦ le_max_left _ _)
      (fun ω ↦ hV_lim (W ω) (h.isLevyProcess_shift hs) ω)
    rwa [integral_congr_ae (ae_of_all _ fun ω ↦ by
      rw [max_eq_left (storageWorkload_nonneg (h.isCadlag ω) hs), storageWorkload_apply,
        ← storageWorkload_add hs ht (h.isCadlag ω)])] at h1
  exact tendsto_nhds_unique hlhs ((tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun N ↦
    ((Real.continuous_exp.measurable.comp ((measurable_const (a := -α)).mul
      ((heval_meas N).comp (hmW.prodMap (hmJ N))))).stronglyMeasurable.integral_prod_right'
      ).measurable.aestronglyMeasurable) (integrable_const _) (fun N ↦ ae_of_all _ fun ω ↦ by
      change ‖∫ ω', Real.exp (-α * evalMax N (W ω) (fun j : S N ↦ J j.val ω')) ∂P‖ ≤ 1
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _)]
      exact integral_exp_neg_le_one hα (ae_of_all _ fun _ ↦ le_max_left _ _))
    (ae_of_all _ fun ω ↦ tendsto_integral_exp_neg_bounded (μ := P)
      (fun N ↦ (heval_meas N).comp (measurable_const.prodMk (hmJ N))) α hα
      (fun _ _ ↦ le_max_left _ _) (fun ω' ↦ hV_lim (W ω) h ω'))).congr fun N ↦
    (hV_int N).symm)

/-- **Stationary invariance** of `stationaryStorageLaw P J` under the storage workload transition
semigroup: for any `t ≥ 0`, feeding an independent `stationaryStorageLaw`-distributed initial
state into `[0, t]` produces the exact same law `stationaryStorageLaw P J`. -/
theorem HasZeroDriftSubordinatorLaw.map_storageWorkload_stationaryStorageLaw_eq
    (h : HasZeroDriftSubordinatorLaw P J Q) (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q)
    (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1) {t : ℝ} (ht : 0 ≤ t) :
    ((stationaryStorageLaw P J).prod P).map (fun p ↦ storageWorkload (max p.1 0) J t p.2) =
      stationaryStorageLaw P J := by
  have := h.1.1.isProbabilityMeasure; have := h.1.1.isProbabilityMeasure_stationaryStorageLaw
  let ν := stationaryStorageLaw P J; have hswm := measurable_prod_storageWorkload h.1.1 ht
  have hmap0 : ((ν.prod P).map (fun p ↦ storageWorkload (max p.1 0) J t p.2)) (Iio 0) = 0 := by
    rw [Measure.map_apply hswm measurableSet_Iio,
      show (fun p : ℝ × Ω ↦ storageWorkload (max p.1 0) J t p.2) ⁻¹' Iio 0 = ∅ from
        eq_empty_of_forall_notMem fun ⟨_, ω⟩ hlt0 ↦
          not_le_of_gt hlt0 (storageWorkload_nonneg (h.1.1.isCadlag ω) ht), measure_empty]
  refine ext_of_nonneg_laplace_eq hmap0 (stationaryStorageLaw_Iio_zero_eq_zero h.1.1) fun α hα ↦ ?_
  rw [integral_map hswm.aemeasurable
    (by fun_prop : Continuous fun v : ℝ ↦ Real.exp (-α * v)).aestronglyMeasurable]
  rcases hα.eq_or_lt with rfl | hα_pos; · simp
  let Φ (x : ℝ) : ℝ := ∫ ω, Real.exp (-α * storageWorkload (max x 0) J t ω) ∂P
  have hΦ_meas : Measurable Φ := ((Real.continuous_exp.measurable.comp
    ((measurable_const (a := -α)).mul hswm)).stronglyMeasurable.integral_prod_right
    (f := fun x ω ↦ Real.exp (-α * storageWorkload (max x 0) J t ω)) (ν := P)).measurable
  have hlim := tendsto_integral_comp_storageWorkload_zero_init h hmean hlt hΦ_meas fun x ↦ by
    rw [abs_of_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _)]
    exact integral_exp_neg_le_one hα
      (ae_of_all _ fun ω ↦ storageWorkload_nonneg (h.1.1.isCadlag ω) ht)
  rw [integral_prod _ (integrable_exp_neg_of_nonneg (μ := ν.prod P) hswm hα
    (ae_of_all _ fun ⟨_, ω⟩ ↦ storageWorkload_nonneg (h.1.1.isCadlag ω) ht))]
  exact tendsto_nhds_unique ((hlim.congr' (eventually_ge_atTop 0 |>.mono fun s hs ↦
    (stationaryStorageLaw_shift_step h.1.1 hs ht hα).symm)) :
      Tendsto (fun s : ℝ ↦ ∫ ω, Real.exp (-α * storageWorkload 0 J (s + t) ω) ∂P) atTop (𝓝 _))
    ((tendsto_integral_exp_neg_zero_init h hmean hlt hα).comp
      (tendsto_id.atTop_add tendsto_const_nhds))
private def couplingBadSet (x : ℝ) (J : ℝ → Ω → ℝ) (t : ℝ) : Set (ℝ × Ω) :=
  {p : ℝ × Ω | -max x (max p.1 0) < sInf ((fun s ↦ J s p.2 - s) '' Icc 0 t)}
private theorem measurableSet_couplingBadSet (h : IsLevyProcess P J) (x : ℝ)
    {t : ℝ} (ht : 0 ≤ t) : MeasurableSet (couplingBadSet x J t) :=
  measurableSet_lt ((measurable_const.max (measurable_fst.max measurable_const)).neg)
    (((isLevyProcess_sub_id h).measurable_sInf_Icc ht).comp measurable_snd)
private theorem tendsto_coupling_null_probReal (h : HasZeroDriftSubordinatorLaw P J Q)
    (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ ((stationaryStorageLaw P J).prod P).real (couplingBadSet x J t))
      atTop (𝓝 0) := by
  have := h.1.1.isProbabilityMeasure; have := h.1.1.isProbabilityMeasure_stationaryStorageLaw
  let ν := stationaryStorageLaw P J; have hsub := isLevyProcess_sub_id h.1.1
  have hlim : Tendsto (fun t : ℝ ↦
      ∫ p, (couplingBadSet x J t).indicator (fun _ ↦ (1 : ℝ)) p ∂(ν.prod P)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : ℝ × Ω, (0 : ℝ) ∂(ν.prod P) from (integral_zero _ _).symm]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (measurable_const.indicator
        (measurableSet_couplingBadSet h.1.1 x ht)).aestronglyMeasurable)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t _ ↦ ae_of_all _ fun p ↦ by
        by_cases hp : p ∈ couplingBadSet x J t <;> simp [hp]) (integrable_const _) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (h.ae_tendsto_id_sub_atBot hmean hlt)] with ⟨v, ω⟩ hω
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      (hω.eventually (Filter.eventually_le_atBot (-max x (max v 0))))
    refine tendsto_const_nhds.congr' (eventually_ge_atTop (max T 0) |>.mono fun t ht ↦ ?_)
    have h0 : 0 ≤ t := (le_max_right T 0).trans ht
    have hinf : sInf ((fun s ↦ J s ω - s) '' Icc 0 t) ≤ -max x (max v 0) :=
      (csInf_le (bdd_Icc_cadlag (f := fun r ↦ J r ω - r) (hsub.isCadlag ω) h0).2
        ⟨t, ⟨h0, le_rfl⟩, rfl⟩).trans (hT t ((le_max_left T 0).trans ht))
    simp [Set.indicator_of_notMem (by simp [couplingBadSet, not_lt.mpr hinf] :
      (v, ω) ∉ couplingBadSet x J t)]
  exact hlim.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ by
    rw [integral_indicator (measurableSet_couplingBadSet h.1.1 x ht),
      setIntegral_const, smul_eq_mul, mul_one])

/-- **Total-variation convergence to the stationary storage law**: under subcritical mean jump
rate `∫_{x > 0} x dQ < 1`, for every initial level `x ≥ 0`,
`tvDist (P.map (fun ω ↦ storageWorkload x J t ω)) (stationaryStorageLaw P J) → 0` as `t → ∞`. -/
theorem HasZeroDriftSubordinatorLaw.tendsto_tvDist_map_storageWorkload
    (h : HasZeroDriftSubordinatorLaw P J Q) (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q)
    (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1) {x : ℝ} (_hx : 0 ≤ x) :
    Tendsto (fun t : ℝ ↦ tvDist (P.map (fun ω ↦ storageWorkload x J t ω))
      (stationaryStorageLaw P J)) atTop (𝓝 0) := by
  have := h.1.1.isProbabilityMeasure; have := h.1.1.isProbabilityMeasure_stationaryStorageLaw
  let ν := stationaryStorageLaw P J
  refine squeeze_zero' (.of_forall fun _ ↦ tvDist_nonneg) (eventually_ge_atTop (0 : ℝ) |>.mono
    fun t ht ↦ ?_) (by simpa using (tendsto_coupling_null_probReal h hmean hlt x).const_mul 2)
  have hmX : Measurable (fun p : ℝ × Ω ↦ storageWorkload x J t p.2) :=
    (h.1.1.measurable_storageWorkload x ht).comp measurable_snd
  have hμt : P.map (fun ω ↦ storageWorkload x J t ω) =
      (ν.prod P).map (fun p ↦ storageWorkload x J t p.2) := by
    conv_lhs => rw [← (by simp : (ν.prod P).map Prod.snd = P)]
    rw [Measure.map_map (h.1.1.measurable_storageWorkload x ht) measurable_snd]; rfl
  have hetv : etvDist (P.map (fun ω ↦ storageWorkload x J t ω)) ν ≤
      2 * (ν.prod P) (couplingBadSet x J t) := by
    refine (etvDist_le_two_mul_iff (by simp)).mpr fun A hA ↦ ?_
    rw [hμt, Measure.map_apply hmX hA]
    calc (ν.prod P) ((fun p ↦ storageWorkload x J t p.2) ⁻¹' A)
        ≤ (ν.prod P) ((fun p ↦ storageWorkload (max p.1 0) J t p.2) ⁻¹' A ∪
            couplingBadSet x J t) :=
          measure_mono fun p hp ↦ (em (p ∈ couplingBadSet x J t)).elim Or.inr fun hpB ↦
            Or.inl (by simp only [mem_preimage] at hp ⊢
                       rwa [← storageWorkload_eq_of_sInf_le (not_lt.mp hpB)])
      _ ≤ (ν.prod P) ((fun p ↦ storageWorkload (max p.1 0) J t p.2) ⁻¹' A) +
            (ν.prod P) (couplingBadSet x J t) := measure_union_le _ _
      _ = ν A + (ν.prod P) (couplingBadSet x J t) := by
          rw [← Measure.map_apply (measurable_prod_storageWorkload h.1.1 ht) hA,
            h.map_storageWorkload_stationaryStorageLaw_eq hmean hlt ht]
  rw [tvDist, measureReal_def, ← ENNReal.toReal_ofNat 2, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (by finiteness) hetv

/-- Convergence of the storage workload Laplace transform as `t → ∞` for any initial content
`x ≥ 0` and any `α ≥ 0` under subcritical mean jump rate `∫_{x > 0} x dQ < 1`. -/
theorem HasZeroDriftSubordinatorLaw.tendsto_integral_exp_neg_storageWorkload
    (h : HasZeroDriftSubordinatorLaw P J Q) (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q)
    (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1) {x α : ℝ} (_hx : 0 ≤ x) (hα : 0 ≤ α) :
    Tendsto (fun t : ℝ ↦ ∫ ω, Real.exp (-α * storageWorkload x J t ω) ∂P)
      atTop (𝓝 (∫ v, Real.exp (-α * v) ∂stationaryStorageLaw P J)) := by
  have := h.1.1.isProbabilityMeasure; have := h.1.1.isProbabilityMeasure_stationaryStorageLaw
  let ν := stationaryStorageLaw P J
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
    (tendsto_coupling_null_probReal h hmean hlt x))
  have hB := measurableSet_couplingBadSet h.1.1 x ht
  have hmX : Measurable (fun p : ℝ × Ω ↦ storageWorkload x J t p.2) :=
    (h.1.1.measurable_storageWorkload x ht).comp measurable_snd
  have hmY := measurable_prod_storageWorkload h.1.1 ht
  have hIX := integrable_exp_neg_of_nonneg (μ := ν.prod P) hmX hα
    (ae_of_all _ fun ⟨_, ω⟩ ↦ storageWorkload_nonneg (h.1.1.isCadlag ω) ht)
  have hIY := integrable_exp_neg_of_nonneg (μ := ν.prod P) hmY hα
    (ae_of_all _ fun ⟨_, ω⟩ ↦ storageWorkload_nonneg (h.1.1.isCadlag ω) ht)
  rw [show ∫ ω, Real.exp (-α * storageWorkload x J t ω) ∂P =
        ∫ p, Real.exp (-α * storageWorkload x J t p.2) ∂(ν.prod P) from by
      rw [integral_prod _ hIX]; simp,
    show ∫ v, Real.exp (-α * v) ∂ν =
        ∫ p, Real.exp (-α * storageWorkload (max p.1 0) J t p.2) ∂(ν.prod P) from by
      conv_lhs => rw [show ν = (ν.prod P).map (fun p ↦ storageWorkload (max p.1 0) J t p.2) from
        (h.map_storageWorkload_stationaryStorageLaw_eq hmean hlt ht).symm]
      exact integral_map hmY.aemeasurable
        (by fun_prop : Continuous fun v : ℝ ↦ Real.exp (-α * v)).aestronglyMeasurable,
    ← integral_sub hIX hIY]
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ abs_nonneg _) ((integrable_const _).indicator hB)
    (ae_of_all _ fun p ↦ ?_)).trans_eq (by
      rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]))
  by_cases hpB : p ∈ couplingBadSet x J t
  · rw [Set.indicator_of_mem hpB]
    exact abs_exp_neg_sub_le_one hα (storageWorkload_nonneg (x := x) (h.1.1.isCadlag p.2) ht)
      (storageWorkload_nonneg (x := max p.1 0) (h.1.1.isCadlag p.2) ht)
  · dsimp only; rw [Set.indicator_of_notMem hpB, storageWorkload_eq_of_sInf_le (not_lt.mp hpB),
      sub_self, abs_zero]
end StationaryLaw

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/
section Witnesses
private theorem gammaLevyDensity_mul_id_eq {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    x * (ENNReal.ofReal (gammaLevyDensity a b x)).toReal = a * Real.exp (-b⁻¹ * x) := by
  rw [ENNReal.toReal_ofReal (gammaLevyDensity_nonneg a b x), gammaLevyDensity_of_pos ha hb hx,
    show -(x / b) = -b⁻¹ * x by ring]; field_simp [hx.ne']

/-- Integrability of `id` on `(0, ∞)` under the gamma Lévy measure `gammaLevyMeasure a b`. -/
theorem integrableOn_id_gammaLevyMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn id (Ioi (0 : ℝ)) (gammaLevyMeasure a b) := by
  have hint : IntegrableOn (fun x : ℝ ↦ a * Real.exp (-b⁻¹ * x)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hb)) 0).const_mul a
  rw [IntegrableOn, gammaLevyMeasure_def, restrict_withDensity measurableSet_Ioi]
  exact (integrable_withDensity_iff (measurable_gammaLevyDensity a b).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mpr (IntegrableOn.congr_fun hint
      (fun x (hx : 0 < x) ↦ by
        simpa [mul_comm x] using (gammaLevyDensity_mul_id_eq ha hb hx).symm) measurableSet_Ioi)

/-- First moment of the gamma Lévy measure: `∫_{x > 0} x d(gammaLevyMeasure a b) = a * b`. -/
theorem integral_Ioi_id_gammaLevyMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), x ∂gammaLevyMeasure a b = a * b := by
  rw [gammaLevyMeasure_def, restrict_withDensity measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul (measurable_gammaLevyDensity a b).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      simpa [smul_eq_mul, mul_comm x] using gammaLevyDensity_mul_id_eq ha hb hx,
    integral_const_mul, show (∫ x in Ioi (0 : ℝ), Real.exp (-(b⁻¹ * x))) = 1 / b⁻¹ from by
      simpa using integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hb)) 0]; field_simp [hb.ne']

/-- **Non-vacuity witness** (`gammaProcess 1 (1 / 2)` with subcritical mean `1 / 2 < 1`):
satisfies the stationary emptiness identity `π {0} = 1 / 2`, explicit generalized
Pollaczek–Khintchine transform, nontriviality `π ≠ Measure.dirac 0`, and total-variation
convergence from any initial workload `x ≥ 0`. -/
theorem gammaStorage_stationaryStorageLaw_witness :
    let Q := gammaLevyMeasure 1 (1 / 2); let J := gammaProcess 1 (1 / 2)
    let P := ((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw
    HasZeroDriftSubordinatorLaw P J Q ∧ (∫ x in Ioi (0 : ℝ), x ∂Q = 1 / 2) ∧
      (stationaryStorageLaw P J).real {0} = 1 / 2 ∧
      (∀ ⦃α : ℝ⦄, 0 < α →
        ∫ v, Real.exp (-α * v) ∂stationaryStorageLaw P J = α / (2 * (α - Real.log (1 + α / 2)))) ∧
      stationaryStorageLaw P J ≠ Measure.dirac 0 ∧ ∀ ⦃x : ℝ⦄, 0 ≤ x → Tendsto
        (fun t : ℝ ↦ tvDist (P.map (fun ω ↦ storageWorkload x J t ω)) (stationaryStorageLaw P J))
        atTop (𝓝 0) := by
  intro Q J P; have ha : (0 : ℝ) < 1 := one_pos; have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have hlaw := hasZeroDriftSubordinatorLaw_gammaProcess ha hb
  have hmean := integrableOn_id_gammaLevyMeasure ha hb
  have hmv : ∫ x in Ioi (0 : ℝ), x ∂Q = 1 / 2 := by
    simpa [Q] using integral_Ioi_id_gammaLevyMeasure ha hb
  have hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1 := by linarith
  have hpk : ∀ ⦃α : ℝ⦄, 0 < α → ∫ v, Real.exp (-α * v) ∂stationaryStorageLaw P J =
      α / (2 * (α - Real.log (1 + α / 2))) := fun α hα ↦ by
    rw [hlaw.integral_exp_neg_stationaryStorageLaw_of_pos hmean hlt hα, hmv,
      subordinatorStorageExponent_def, integral_Ioi_one_sub_exp_gammaLevyMeasure ha hb hα.le,
      one_mul]; field_simp; ring
  have hne : stationaryStorageLaw P J ≠ Measure.dirac 0 := fun heq ↦ by
    have h2 := hpk (show (0 : ℝ) < 2 by norm_num)
    rw [heq, integral_dirac (fun v : ℝ ↦ Real.exp (-2 * v)) 0] at h2
    simp only [mul_zero, Real.exp_zero] at h2
    have hlog : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr
      (by linarith [Real.add_one_lt_exp one_ne_zero])
    rw [show (1 : ℝ) + 2 / 2 = 2 by norm_num, show (2 : ℝ) / (2 * (2 - Real.log 2)) =
      1 / (2 - Real.log 2) by field_simp, eq_div_iff (by linarith : 2 - Real.log 2 ≠ 0)] at h2
    linarith
  refine ⟨hlaw, hmv, ?_, hpk, hne,
    fun x hx ↦ hlaw.tendsto_tvDist_map_storageWorkload hmean hlt hx⟩
  rw [hlaw.measureReal_stationaryStorageLaw_singleton_zero hmean hlt, hmv]; norm_num

/-- **Deterministic zero-jump witness** (`Q = 0`, `J ≡ 0` on `Measure.dirac true`): satisfies
`stationaryStorageLaw = Measure.dirac 0` and `(stationaryStorageLaw).real {0} = 1`. -/
theorem zeroJumpStorage_stationaryStorageLaw_witness :
    let P : Measure Bool := Measure.dirac true; let J : ℝ → Bool → ℝ := fun _ _ ↦ 0
    HasZeroDriftSubordinatorLaw P J 0 ∧
      stationaryStorageLaw P J = Measure.dirac 0 ∧ (stationaryStorageLaw P J).real {0} = 1 := by
  intro P J
  have hlaw : HasZeroDriftSubordinatorLaw P J 0 :=
    ⟨⟨by simpa [J] using isLevyProcess_mul_const (P := P) (0 : ℝ), fun _ _ _ _ _ _ ↦ le_rfl⟩,
      isSubordinatorLevyMeasure_zero, fun t _ lam _ ↦ by
        simp only [J, mul_zero, Real.exp_zero, integral_const, smul_eq_mul, mul_one,
          Measure.restrict_zero, integral_zero_measure, mul_zero]; exact probReal_univ⟩
  have hsup (n : ℕ) : sSup ((fun s : ℝ ↦ -s) '' Icc 0 (n : ℝ)) = 0 := le_antisymm
    (csSup_le ⟨0, ⟨0, ⟨le_rfl, Nat.cast_nonneg n⟩, neg_zero⟩⟩
      fun _ ⟨_, hs, h⟩ ↦ h ▸ neg_nonpos.mpr hs.1)
    (le_csSup ⟨0, fun _ ⟨_, hs, h⟩ ↦ h ▸ neg_nonpos.mpr hs.1⟩
      ⟨0, ⟨le_rfl, Nat.cast_nonneg n⟩, neg_zero⟩)
  have hstat : stationaryStorageLaw P J = Measure.dirac 0 := by
    rw [stationaryStorageLaw_def, show (fun ω : Bool ↦ (⨆ n : ℕ, ENNReal.ofReal
        (sSup ((fun s ↦ J s ω - s) '' Icc 0 (n : ℝ)))).toReal) = fun _ ↦ 0 from by
      ext _; simp_rw [J, zero_sub, hsup, ENNReal.ofReal_zero, iSup_const, ENNReal.toReal_zero],
      Measure.map_const, measure_univ, one_smul]
  exact ⟨hlaw, hstat, by simp [hstat, measureReal_def]⟩

/-- **Sharpness witness** for the subcritical mean-rate hypothesis: for the supercritical gamma
Lévy measure `gammaLevyMeasure 1 2` (mean `2 > 1`), `subordinatorStorageExponent` fails to stay
positive on `(0, ∞)` (`subordinatorStorageExponent (gammaLevyMeasure 1 2) 1 = 1 - log 3 < 0`). -/
theorem gammaLevyMeasure_one_two_exponent_neg_witness :
    ∫ x in Ioi (0 : ℝ), x ∂gammaLevyMeasure 1 2 = 2 ∧
      subordinatorStorageExponent (gammaLevyMeasure 1 2) 1 = 1 - Real.log 3 ∧
      subordinatorStorageExponent (gammaLevyMeasure 1 2) 1 < 0 := by
  have ha : (0 : ℝ) < 1 := one_pos; have hb : (0 : ℝ) < 2 := by norm_num
  have hexp : subordinatorStorageExponent (gammaLevyMeasure 1 2) 1 = 1 - Real.log 3 := by
    rw [subordinatorStorageExponent_def,
      integral_Ioi_one_sub_exp_gammaLevyMeasure ha hb zero_le_one]; norm_num
  have hlog : 1 < Real.log 3 :=
    (Real.lt_log_iff_exp_lt (y := 3) (by norm_num)).mpr (Real.exp_one_lt_d9.trans (by norm_num))
  exact ⟨by simpa using integral_Ioi_id_gammaLevyMeasure ha hb, hexp, by linarith⟩
end Witnesses
end ProbabilityTheory
