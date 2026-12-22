module

public import PaperLib.Analysis.ReproducingKernel.TaylorSobolev.Bivariate
public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# $L^2$ Fractional Integral Operators and Zero-Initial-Velocity Taylor--Sobolev Subspaces

We construct bounded $L^2$ fractional integral infrastructure and bivariate coordinate/subspace
operators supporting differential, Caputo, and parabolic operators on mixed Taylor--Sobolev
reproducing kernel Hilbert spaces $\mathcal{W}_2^{(r_1, r_2)}([0, 1]^2)$:

1. Elementary $L^2((0, 1))$ building blocks (`constLpCLM`, `idLp`, `rpowNegLp`) and bounded
   elementary tensor-product operators (`lpProdLeftCLM`, `lpProdRightCLM`) on $L^2((0, 1)^2)$
   with norm multiplicativity `norm_lpProd` and rectangle factorization `integral_lpProd_rect`.
2. Bounded 1D and fiberwise 2D Riemann--Liouville fractional integral operators `rlL2CLM`,
   `rlTime2DCLM`, `rlSpace2DCLM` (and their $\beta = 1$ Volterra specializations `volterraIntCLM`,
   `volterraTime2DCLM`, `volterraSpace2DCLM`) with explicit Schur $L^2$ norm bound
   $\|I_{0^+}^\beta\| \le 1 / \Gamma(\beta + 1)$ and Peano/semigroup integration identities.
3. Bounded coordinate projections `cornerJetCoordCLM`, `bottomEdgeCoordCLM`, `leftEdgeCoordCLM`,
   `mixedDerivCLM`, component assembly `mkQuad11CLM`, bottom trace `bottomSliceCLM`, and the
   closed zero-initial-velocity subspaces `bivZeroVelSubmodule32` and
   `bivDirichletZeroVelSubmodule32` of $\mathcal{W}_2^{(3, 2)}([0, 1]^2)$ with completeness and
   non-vacuity witnesses.

## Main declarations

* `TaylorSobolev.constLpCLM`, `TaylorSobolev.integral_constLpCLM`, `TaylorSobolev.memLp_id_Ioo`,
  `TaylorSobolev.idLp`, `TaylorSobolev.integral_idLp`, `TaylorSobolev.rpowNegLp`
* `TaylorSobolev.rlL2CLM`, `TaylorSobolev.norm_rlL2CLM_le`, `TaylorSobolev.integral_rlL2CLM_eq`,
  `TaylorSobolev.volterraIntCLM`, `TaylorSobolev.riemannLiouvilleIntegral_volterra_eq`
* `TaylorSobolev.norm_lpProd`, `TaylorSobolev.integral_lpProd_rect`,
  `TaylorSobolev.lpProdLeftCLM`, `TaylorSobolev.lpProdRightCLM`
* `TaylorSobolev.rlTime2DCLM`, `TaylorSobolev.rlSpace2DCLM`,
  `TaylorSobolev.volterraTime2DCLM`, `TaylorSobolev.volterraSpace2DCLM`
* `TaylorSobolev.cornerJetCoordCLM`, `TaylorSobolev.bottomEdgeCoordCLM`,
  `TaylorSobolev.leftEdgeCoordCLM`, `TaylorSobolev.mixedDerivCLM`, `TaylorSobolev.mkQuad11CLM`
* `TaylorSobolev.bottomSliceCLM`, `TaylorSobolev.bivZeroVelSubmodule32`,
  `TaylorSobolev.bivDirichletZeroVelSubmodule32`
-/

public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Nat

namespace TaylorSobolev

/-! ### 1D and 2D $L^2$ Integral and Riemann--Liouville Operators -/

section L2Operators

private abbrev μ₁ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

private abbrev μ₂ : Measure (ℝ × ℝ) := volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)

private instance instIsFiniteMeasureμ₁ : IsFiniteMeasure μ₁ :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma μ₂_eq_prod : μ₂ = μ₁.prod μ₁ := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

private instance instIsFiniteMeasureμ₂ : IsFiniteMeasure μ₂ := by rw [μ₂_eq_prod]; infer_instance

private lemma gamma_two : Real.Gamma (2 : ℝ) = 1 := by
  rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num

private lemma gamma_three : Real.Gamma (3 : ℝ) = 2 := by
  rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num

private lemma Ioo_sub_unit (x : Icc (0 : ℝ) 1) : Ioo (0 : ℝ) (x : ℝ) ⊆ Ioo (0 : ℝ) 1 :=
  fun _ hs ↦ ⟨hs.1, lt_of_lt_of_le hs.2 x.property.2⟩

private lemma Ioo_inter_Iio {a b t : ℝ} (ht : t ∈ Ioo a b) : Ioo a b ∩ Iio t = Ioo a t :=
  Set.ext fun _ ↦ ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans ht.2⟩, h2⟩⟩

private lemma Ioo_inter_Ioi {a b s : ℝ} (hs : s ∈ Ioo a b) : Ioo a b ∩ Ioi s = Ioo s b :=
  Set.ext fun _ ↦ ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hs.1.trans h1, h2⟩, h1⟩⟩

private lemma rpow_le_one_of_mem {x β : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hβ : 0 < β) :
    x ^ β ≤ 1 := by simpa using Real.rpow_le_rpow hx0 hx1 hβ.le

private lemma integrableOn_sub_rpow_Ioo {β a b : ℝ} (hβ : 0 < β) (hab : a ≤ b) :
    IntegrableOn (fun s : ℝ ↦ (b - s) ^ (β - 1)) (Ioo a b) volume :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp <| by
    simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - a)
      (r := β - 1) (by linarith)).comp_sub_left b).symm

private lemma integral_sub_rpow_Ioo {β a b : ℝ} (hβ : 0 < β) (hab : a ≤ b) :
    ∫ s in Ioo a b, (b - s) ^ (β - 1) = (b - a) ^ β / β := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (β - 1)) b, sub_self,
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith)]
  ring_nf

private lemma integrableOn_rpow_sub_Ioo {β a b : ℝ} (hβ : 0 < β) (hab : a ≤ b) :
    IntegrableOn (fun t : ℝ ↦ (t - a) ^ (β - 1)) (Ioo a b) volume :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp <| by
    simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - a)
      (r := β - 1) (by linarith)).comp_sub_right a

private lemma integral_rpow_sub_Ioo {β a b : ℝ} (hβ : 0 < β) (hab : a ≤ b) :
    ∫ t in Ioo a b, (t - a) ^ (β - 1) = (b - a) ^ β / β := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ (β - 1)) a, sub_self,
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith)]
  ring_nf

private lemma norm_sq_Lp_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  have h := L2.inner_def (𝕜 := ℝ) (E := ℝ) f f
  rw [real_inner_self_eq_norm_sq (F := Lp ℝ 2 μ)] at h
  exact h.trans (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    simp [sq]))

private lemma integral_sq_congr_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (h : f =ᵐ[μ] g) : ∫ x, (f x) ^ 2 ∂μ = ∫ x, (g x) ^ 2 ∂μ :=
  integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

private lemma sq_integral_mul_le {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ s, f s * g s ∂μ) ^ 2 ≤ (∫ s, f s ^ 2 ∂μ) * ∫ s, g s ^ 2 ∂μ := by
  have h2 := mul_self_le_mul_self (abs_nonneg _) (abs_real_inner_le_norm (hf.toLp f) (hg.toLp g))
  have h3 : (∫ s, f s * g s ∂μ) ^ 2 = (inner ℝ (hf.toLp f) (hg.toLp g)) ^ 2 := by
    rw [L2.inner_def]; congr 1
    exact integral_congr_ae ((hf.coeFn_toLp.and hg.coeFn_toLp).mono fun _ ⟨h1, h2⟩ ↦ by
      simp [RCLike.inner_apply, h1, h2, mul_comm])
  rw [h3, ← sq_abs]
  calc |inner ℝ (hf.toLp f) (hg.toLp g)| ^ 2
      ≤ (‖hf.toLp f‖ * ‖hg.toLp g‖) ^ 2 := by simpa [sq] using h2
    _ = ‖hf.toLp f‖ ^ 2 * ‖hg.toLp g‖ ^ 2 := mul_pow _ _ 2
    _ = (∫ s, f s ^ 2 ∂μ) * ∫ s, g s ^ 2 ∂μ := by
        rw [norm_sq_Lp_eq_integral, norm_sq_Lp_eq_integral,
          integral_sq_congr_ae hf.coeFn_toLp, integral_sq_congr_ae hg.coeFn_toLp]

private lemma rpow_half_sq {x β : ℝ} (hx : 0 ≤ x) : (x ^ ((β - 1) / 2)) ^ 2 = x ^ (β - 1) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma integral_lt_indicator_Ioo {a b t : ℝ} {F : ℝ × ℝ → ℝ} (ht : t ∈ Ioo a b) :
    ∫ s in Ioo a b, ({q : ℝ × ℝ | q.2 < q.1}.indicator F) (t, s) = ∫ s in Ioo a t, F (t, s) := by
  have heq : (fun s : ℝ ↦ ({q : ℝ × ℝ | q.2 < q.1}.indicator F) (t, s)) =
      (Iio t).indicator (fun s ↦ F (t, s)) := by
    ext s; by_cases hs : s < t <;> simp [Set.indicator, hs]
  rw [heq, setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio ht]

private lemma integral_gt_indicator_Ioo {a b s : ℝ} {F : ℝ × ℝ → ℝ} (hs : s ∈ Ioo a b) :
    ∫ t in Ioo a b, ({q : ℝ × ℝ | q.2 < q.1}.indicator F) (t, s) = ∫ t in Ioo s b, F (t, s) := by
  have heq : (fun t : ℝ ↦ ({q : ℝ × ℝ | q.2 < q.1}.indicator F) (t, s)) =
      (Ioi s).indicator (fun t ↦ F (t, s)) := by
    ext t; by_cases ht : s < t <;> simp [Set.indicator, ht]
  rw [heq, setIntegral_indicator measurableSet_Ioi, Ioo_inter_Ioi hs]

private lemma norm_le_of_sq_le {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {x : E} {y : F} (h : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2) : ‖x‖ ≤ ‖y‖ := by
  nlinarith [norm_nonneg x, norm_nonneg y]

private lemma integrableOn_Ioo_of_lt_indicator {a b t : ℝ} {F : ℝ × ℝ → ℝ} (ht : t ∈ Ioo a b)
    (h : Integrable (fun s ↦ ({q : ℝ × ℝ | q.2 < q.1}.indicator F) (t, s))
      (volume.restrict (Ioo a b))) :
    IntegrableOn (fun s ↦ F (t, s)) (Ioo a t) volume := by
  have hind : IntegrableOn ((Iio t).indicator fun s ↦ F (t, s)) (Ioo a b) volume :=
    IntegrableOn.congr_fun h
      (fun s _ ↦ by by_cases hst : s < t <;> simp [Set.indicator, hst]) measurableSet_Ioo
  rw [integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet, Set.inter_comm,
    Ioo_inter_Iio ht] at hind
  exact hind

/-- Isometric constant-function embedding `ℝ →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 1))`. -/
def constLpCLM : ℝ →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ (memLp_const c).toLp (fun _ ↦ c)
      map_add' := fun a b ↦ Lp.ext <| by
        filter_upwards [(memLp_const (a + b)).coeFn_toLp,
          Lp.coeFn_add ((memLp_const a).toLp (fun _ ↦ a)) ((memLp_const b).toLp (fun _ ↦ b)),
          (memLp_const a).coeFn_toLp, (memLp_const b).coeFn_toLp] with x h1 h2 h3 h4
        dsimp only [Pi.add_apply] at h1 h2 h3 h4 ⊢; rw [h1, h2, h3, h4]
      map_smul' := fun r a ↦ Lp.ext <| by
        filter_upwards [(memLp_const (r • a)).coeFn_toLp,
          Lp.coeFn_smul r ((memLp_const a).toLp (fun _ ↦ a)),
          (memLp_const a).coeFn_toLp] with x h1 h2 h3
        dsimp only [Pi.smul_apply, RingHom.id_apply] at h1 h2 h3 ⊢; rw [h1, h2, h3] }
    1 (fun c ↦ by
      rw [one_mul]
      have hsq : ‖(memLp_const (p := (2 : ℝ≥0∞)) (μ := μ₁) c).toLp (fun _ : ℝ ↦ c)‖ ^ 2 =
          ‖c‖ ^ 2 := by
        rw [norm_sq_Lp_eq_integral,
          integral_sq_congr_ae (memLp_const (p := (2 : ℝ≥0∞)) (μ := μ₁) c).coeFn_toLp,
          setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal zero_le_one, one_smul, Real.norm_eq_abs, sq_abs]
      exact norm_le_of_sq_le hsq.le)

/-- Explicit formula for `constLpCLM`. -/
theorem constLpCLM_def (c : ℝ) :
    constLpCLM c = (memLp_const c).toLp (fun _ : ℝ ↦ c) := by rfl

/-- Almost-everywhere evaluation of `constLpCLM`. -/
theorem constLpCLM_coeFn_ae (c : ℝ) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), (constLpCLM c : ℝ → ℝ) t = c :=
  (memLp_const c).coeFn_toLp

/-- `constLpCLM` is an isometry: `‖constLpCLM c‖ = |c|`. -/
@[simp, grind =] theorem norm_constLpCLM (c : ℝ) : ‖constLpCLM c‖ = |c| := by
  have hsq : ‖constLpCLM c‖ ^ 2 = |c| ^ 2 := by
    rw [norm_sq_Lp_eq_integral, integral_sq_congr_ae (constLpCLM_coeFn_ae c), setIntegral_const,
      Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_smul, sq_abs]
  nlinarith [norm_nonneg (constLpCLM c), abs_nonneg c]

/-- Integral of `constLpCLM c` on $(0, x)$ equals $c x$. -/
theorem integral_constLpCLM (c : ℝ) (x : Icc (0 : ℝ) 1) :
    ∫ s in Ioo (0 : ℝ) (x : ℝ), (constLpCLM c : ℝ → ℝ) s = c * (x : ℝ) := by
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_sub_unit x)
    (constLpCLM_coeFn_ae c)), setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal x.property.1, smul_eq_mul, mul_comm]

/-- The identity function $t \mapsto t$ lies in $L^2((0, 1))$. -/
theorem memLp_id_Ioo : MemLp (id : ℝ → ℝ) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mpr <|
    (continuousOn_id.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- The identity function $t \mapsto t$ as an element of $L^2((0, 1))$. -/
def idLp : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := memLp_id_Ioo.toLp id

/-- Explicit definition of `idLp`. -/
theorem idLp_def : idLp = memLp_id_Ioo.toLp id := by rfl

/-- Almost-everywhere evaluation of `idLp`. -/
theorem idLp_coeFn_ae :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), (idLp : ℝ → ℝ) t = t :=
  memLp_id_Ioo.coeFn_toLp

/-- Integral of `idLp` on $(0, x)$ equals $x^2 / 2$. -/
theorem integral_idLp (x : Icc (0 : ℝ) 1) :
    ∫ s in Ioo (0 : ℝ) (x : ℝ), (idLp : ℝ → ℝ) s = (x : ℝ) ^ 2 / 2 := by
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_sub_unit x) idLp_coeFn_ae),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le x.property.1]
  simp [integral_id]

/-- The singular power $t \mapsto t^{-\alpha} / \Gamma(1 - \alpha)$ lies in $L^2((0, 1))$
whenever $\alpha < 1/2$. -/
theorem memLp_rpowNeg {α : ℝ} (hαhalf : α < 1 / 2) :
    MemLp (fun t : ℝ ↦ t ^ (-α) / Real.Gamma (1 - α)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-α) / Real.Gamma (1 - α)) μ₁ :=
    ((continuous_id.measurable.pow_const (-α)).div_const _).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr ?_
  have hi : IntegrableOn (fun t : ℝ ↦ t ^ (-2 * α)) (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (r := -2 * α) (by linarith))
  refine IntegrableOn.congr_fun (hi.div_const (Real.Gamma (1 - α) ^ 2)) (fun t ht ↦ ?_)
    measurableSet_Ioo
  rw [div_pow, ← Real.rpow_natCast (t ^ (-α)) 2, ← Real.rpow_mul ht.1.le]; congr 2; ring

/-- The singular power $t \mapsto t^{-\alpha} / \Gamma(1 - \alpha)$ as an element of
$L^2((0, 1))$ for $\alpha < 1/2$. -/
def rpowNegLp (α : ℝ) (hαhalf : α < 1 / 2) : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (memLp_rpowNeg hαhalf).toLp (fun t : ℝ ↦ t ^ (-α) / Real.Gamma (1 - α))

/-- Explicit definition of `rpowNegLp`. -/
theorem rpowNegLp_def (α : ℝ) (hαhalf : α < 1 / 2) :
    rpowNegLp α hαhalf =
      (memLp_rpowNeg hαhalf).toLp (fun t ↦ t ^ (-α) / Real.Gamma (1 - α)) := by rfl

/-- Almost-everywhere evaluation of `rpowNegLp`. -/
theorem rpowNegLp_coeFn_ae (α : ℝ) (hαhalf : α < 1 / 2) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      (rpowNegLp α hαhalf : ℝ → ℝ) t = t ^ (-α) / Real.Gamma (1 - α) :=
  (memLp_rpowNeg hαhalf).coeFn_toLp

/-- Integral of `rpowNegLp α` on $(0, x)$ equals $x^{1 - \alpha} / \Gamma(2 - \alpha)$. -/
theorem integral_rpowNegLp {α : ℝ} (hαhalf : α < 1 / 2) (x : Icc (0 : ℝ) 1) :
    ∫ t in Ioo (0 : ℝ) (x : ℝ), (rpowNegLp α hαhalf : ℝ → ℝ) t =
      (x : ℝ) ^ (1 - α) / Real.Gamma (2 - α) := by
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_sub_unit x)
    (rpowNegLp_coeFn_ae α hαhalf)), integral_div, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le x.property.1, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith), sub_zero, div_div,
    show 2 - α = (1 - α) + 1 by ring, Real.Gamma_add_one (by linarith)]
  ring_nf

private lemma integrable_rl_prod_kernel {β : ℝ} (hβ : 0 < β) {h : ℝ → ℝ}
    (hh_sm : StronglyMeasurable h) (hh_nonneg : ∀ s, 0 ≤ h s) (hh_int : Integrable h μ₁) :
    Integrable ({q : ℝ × ℝ | q.2 < q.1}.indicator (fun q ↦ (q.1 - q.2) ^ (β - 1) * h q.2))
      (μ₁.prod μ₁) := by
  set S : Set (ℝ × ℝ) := {q | q.2 < q.1}
  have hS : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
  have hm_sm : StronglyMeasurable (S.indicator fun q ↦ (q.1 - q.2) ^ (β - 1) * h q.2) :=
    ((((measurable_fst.sub measurable_snd).pow_const (β - 1)).mul
      (hh_sm.measurable.comp measurable_snd)).indicator hS).stronglyMeasurable
  refine (integrable_prod_iff' hm_sm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hind : IntegrableOn ((Ioi s).indicator fun t : ℝ ↦ (t - s) ^ (β - 1) * h s)
        (Ioo (0 : ℝ) 1) volume := by
      rw [integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet, Set.inter_comm,
        Ioo_inter_Ioi hs]
      exact (integrableOn_rpow_sub_Ioo hβ hs.2.le).mul_const (h s)
    exact hind.congr_fun (fun t _ ↦ by by_cases hst : s < t <;> simp [S, Set.indicator, hst])
      measurableSet_Ioo
  · refine Integrable.mono' (hh_int.const_mul β⁻¹)
      hm_sm.norm.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have heq : (∫ t, ‖S.indicator (fun q ↦ (q.1 - q.2) ^ (β - 1) * h q.2) (t, s)‖ ∂μ₁) =
        ∫ t in Ioo s 1, (t - s) ^ (β - 1) * h s := by
      rw [← integral_gt_indicator_Ioo hs (F := fun q ↦ (q.1 - q.2) ^ (β - 1) * h q.2)]
      refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun t _ ↦ ?_)
      by_cases hst : s < t
      · simp [S, Set.indicator, hst, Real.norm_of_nonneg
          (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hst.le) _) (hh_nonneg s))]
      · simp [S, Set.indicator, hst]
    rw [heq, integral_mul_const, integral_rpow_sub_Ioo hβ hs.2.le, div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hh_nonneg s)
      (rpow_le_one_of_mem (by linarith [hs.2]) (by linarith [hs.1]) hβ)) (inv_nonneg.mpr hβ.le)

private lemma ae_riemannLiouvilleIntegrable_of_Lp {β : ℝ} (hβ : 0 < β) (g : Lp ℝ 2 μ₁) :
    ∀ᵐ t ∂μ₁, RiemannLiouvilleIntegrable β 0 (g : ℝ → ℝ) t := by
  set g₀ := (Lp.aestronglyMeasurable g).mk (g : ℝ → ℝ)
  have hg₀_ae : (g : ℝ → ℝ) =ᵐ[μ₁] g₀ := (Lp.aestronglyMeasurable g).ae_eq_mk
  have hint := integrable_rl_prod_kernel hβ (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.norm
    (fun _ ↦ norm_nonneg _)
    (((Lp.memLp g).integrable one_le_two).norm.congr (hg₀_ae.mono fun _ h ↦ by dsimp only; rw [h]))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hint.prod_right_ae] with t ht ht_int
  have h1 := integrableOn_Ioo_of_lt_indicator ht ht_int
  have h2 : IntegrableOn (fun s ↦ (t - s) ^ (β - 1) * g₀ s) (Ioo 0 t) volume :=
    h1.mono' ((((measurable_const.sub measurable_id).pow_const (β - 1)).mul
      (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
        rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _)])
  refine (h2.div_const (Real.Gamma β)).congr ?_
  exact (ae_restrict_of_ae_restrict_of_subset (Ioo_sub_unit ⟨t, ht.1.le, ht.2.le⟩)
    hg₀_ae.symm).mono fun s hs ↦ by dsimp only; rw [hs, smul_eq_mul, mul_div_right_comm]

private lemma memLp_and_norm_rlL2 {β : ℝ} (hβ : 0 < β) (g : Lp ℝ 2 μ₁) :
    ∃ hmem : MemLp (fun t : ℝ ↦ riemannLiouvilleIntegral β 0 (g : ℝ → ℝ) t) 2 μ₁,
      ‖hmem.toLp _‖ ≤ (Real.Gamma (β + 1))⁻¹ * ‖g‖ := by
  set g₀ := (Lp.aestronglyMeasurable g).mk (g : ℝ → ℝ)
  have hg₀_sm : StronglyMeasurable g₀ := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
  have hg₀_ae : (g : ℝ → ℝ) =ᵐ[μ₁] g₀ := (Lp.aestronglyMeasurable g).ae_eq_mk
  have hg₀_sq : Integrable (fun s ↦ g₀ s ^ 2) μ₁ :=
    ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)).congr
      (hg₀_ae.mono fun _ h ↦ by dsimp only; rw [h])
  set S : Set (ℝ × ℝ) := {q | q.2 < q.1}
  have hS : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
  have hmeas_int : AEStronglyMeasurable
      (fun t : ℝ ↦ ∫ s, S.indicator (fun q ↦ (q.1 - q.2) ^ (β - 1) / Real.Gamma β * g₀ q.2) (t, s)
        ∂μ₁) μ₁ :=
    ((((((measurable_fst.sub measurable_snd).pow_const (β - 1)).div_const _).mul
      (hg₀_sm.measurable.comp measurable_snd)).indicator
        hS).aestronglyMeasurable).integral_prod_right'
  have hmeas : AEStronglyMeasurable (fun t ↦ riemannLiouvilleIntegral β 0 (g : ℝ → ℝ) t) μ₁ := by
    refine hmeas_int.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [riemannLiouvilleIntegral_def, integral_lt_indicator_Ioo ht]
    exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset
      (Ioo_sub_unit ⟨t, ht.1.le, ht.2.le⟩) hg₀_ae.symm).mono fun s hs ↦ by
        dsimp only; rw [hs, smul_eq_mul])
  have hsq_int : Integrable (S.indicator fun q ↦ (q.1 - q.2) ^ (β - 1) * g₀ q.2 ^ 2) (μ₁.prod μ₁) :=
    integrable_rl_prod_kernel hβ (hg₀_sm.pow 2) (fun _ ↦ sq_nonneg _) hg₀_sq
  set F : ℝ → ℝ := fun t ↦ (β * Real.Gamma β ^ 2)⁻¹ *
    ∫ s, S.indicator (fun q ↦ (q.1 - q.2) ^ (β - 1) * g₀ q.2 ^ 2) (t, s) ∂μ₁
  have hF_int : Integrable F μ₁ := hsq_int.integral_prod_left.const_mul _
  have hdom : ∀ᵐ t ∂μ₁, ‖riemannLiouvilleIntegral β 0 (g : ℝ → ℝ) t ^ 2‖ ≤ F t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hsq_int.prod_right_ae] with t ht ht_sq
    rw [Real.norm_of_nonneg (sq_nonneg _), riemannLiouvilleIntegral_def]
    have hu_mem : MemLp (fun s ↦ (t - s) ^ ((β - 1) / 2)) 2 (volume.restrict (Ioo 0 t)) :=
      (memLp_two_iff_integrable_sq
        ((measurable_const.sub measurable_id).pow_const _).aestronglyMeasurable).mpr <|
        (integrableOn_sub_rpow_Ioo hβ ht.1.le).congr_fun
          (fun s hs ↦ (rpow_half_sq (sub_nonneg.mpr hs.2.le)).symm) measurableSet_Ioo
    have hv_mem : MemLp (fun s ↦ (t - s) ^ ((β - 1) / 2) * g₀ s) 2 (volume.restrict (Ioo 0 t)) :=
      (memLp_two_iff_integrable_sq (((measurable_const.sub measurable_id).pow_const _).mul
        hg₀_sm.measurable).aestronglyMeasurable).mpr <|
        (integrableOn_Ioo_of_lt_indicator ht ht_sq).congr_fun (fun s hs ↦ by
          change (t - s) ^ (β - 1) * g₀ s ^ 2 = ((t - s) ^ ((β - 1) / 2) * g₀ s) ^ 2
          rw [mul_pow, rpow_half_sq (sub_nonneg.mpr hs.2.le)]) measurableSet_Ioo
    have hrw : (∫ s in Ioo 0 t, ((t - s) ^ (β - 1) / Real.Gamma β) • (g : ℝ → ℝ) s) =
        (Real.Gamma β)⁻¹ * ∫ s in Ioo 0 t,
          (t - s) ^ ((β - 1) / 2) * ((t - s) ^ ((β - 1) / 2) * g₀ s) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset
        (Ioo_sub_unit ⟨t, ht.1.le, ht.2.le⟩) hg₀_ae).and (ae_restrict_mem measurableSet_Ioo) |>.mono
          fun s ⟨hgs, hs⟩ ↦ ?_)
      dsimp only; rw [hgs, smul_eq_mul, div_eq_inv_mul, ← rpow_half_sq (sub_nonneg.mpr hs.2.le)]
      ring
    rw [hrw, mul_pow]
    have hcs := sq_integral_mul_le hu_mem hv_mem
    have h1 : ∫ s in Ioo 0 t, ((t - s) ^ ((β - 1) / 2)) ^ 2 = t ^ β / β := by
      simpa [sub_zero] using (integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo
        fun s hs ↦ rpow_half_sq (sub_nonneg.mpr hs.2.le))).trans (integral_sub_rpow_Ioo hβ ht.1.le)
    have h2 : ∫ s in Ioo 0 t, ((t - s) ^ ((β - 1) / 2) * g₀ s) ^ 2 =
        ∫ s, S.indicator (fun q ↦ (q.1 - q.2) ^ (β - 1) * g₀ q.2 ^ 2) (t, s) ∂μ₁ := by
      rw [integral_lt_indicator_Ioo ht (F := fun q ↦ (q.1 - q.2) ^ (β - 1) * g₀ q.2 ^ 2)]
      exact integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
        dsimp only; rw [mul_pow, rpow_half_sq (sub_nonneg.mpr hs.2.le)])
    rw [h1, h2] at hcs
    have htb : t ^ β / β ≤ β⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hβ.le) (rpow_le_one_of_mem ht.1.le ht.2.le hβ)
    have hI_nn : 0 ≤ ∫ s, S.indicator (fun q ↦ (q.1 - q.2) ^ (β - 1) * g₀ q.2 ^ 2) (t, s) ∂μ₁ :=
      integral_nonneg fun s ↦ by
        by_cases hst : s < t
        · simp [S, Set.indicator, hst, mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hst.le) _)
            (sq_nonneg _)]
        · simp [S, Set.indicator, hst]
    have := mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right htb hI_nn))
      (sq_nonneg (Real.Gamma β)⁻¹)
    simpa [F, mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
  have hmem : MemLp (fun t ↦ riemannLiouvilleIntegral β 0 (g : ℝ → ℝ) t) 2 μ₁ :=
    (memLp_two_iff_integrable_sq hmeas).mpr (hF_int.mono' (hmeas.pow 2) hdom)
  refine ⟨hmem, ?_⟩
  have hnorm_sq : ‖hmem.toLp _‖ ^ 2 ≤ ((Real.Gamma (β + 1))⁻¹ * ‖g‖) ^ 2 := by
    rw [norm_sq_Lp_eq_integral, integral_sq_congr_ae hmem.coeFn_toLp]
    have hle1 : ∫ t, riemannLiouvilleIntegral β 0 (g : ℝ → ℝ) t ^ 2 ∂μ₁ ≤ ∫ t, F t ∂μ₁ :=
      integral_mono_ae ((memLp_two_iff_integrable_sq hmeas).mp hmem) hF_int
        (hdom.mono fun t ht ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)] at ht)
    have hF_eval : ∫ t, F t ∂μ₁ ≤ (β * Real.Gamma β ^ 2)⁻¹ * (β⁻¹ * ∫ s, g₀ s ^ 2 ∂μ₁) := by
      simp only [F, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
      rw [← integral_prod _ hsq_int, integral_prod_symm _ hsq_int, ← integral_const_mul]
      refine integral_mono_ae hsq_int.integral_prod_right (hg₀_sq.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [integral_gt_indicator_Ioo hs (F := fun q ↦ (q.1 - q.2) ^ (β - 1) * g₀ q.2 ^ 2)]
      dsimp only
      rw [integral_mul_const, integral_rpow_sub_Ioo hβ hs.2.le, div_eq_inv_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _)
        (rpow_le_one_of_mem (by linarith [hs.2]) (by linarith [hs.1]) hβ)) (inv_nonneg.mpr hβ.le)
    have hG : (β * Real.Gamma β ^ 2)⁻¹ * β⁻¹ = ((Real.Gamma (β + 1))⁻¹) ^ 2 := by
      rw [Real.Gamma_add_one hβ.ne']; field_simp
    calc ∫ t, riemannLiouvilleIntegral β 0 (g : ℝ → ℝ) t ^ 2 ∂μ₁
        ≤ (β * Real.Gamma β ^ 2)⁻¹ * (β⁻¹ * ∫ s, g₀ s ^ 2 ∂μ₁) := hle1.trans hF_eval
      _ = ((Real.Gamma (β + 1))⁻¹ * ‖g‖) ^ 2 := by
          rw [← mul_assoc, hG, mul_pow, norm_sq_Lp_eq_integral, integral_sq_congr_ae hg₀_ae]
  have hGpos : 0 ≤ (Real.Gamma (β + 1))⁻¹ * ‖g‖ :=
    mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le) (norm_nonneg g)
  nlinarith [norm_nonneg (hmem.toLp _)]

/-- Bounded Riemann--Liouville fractional integral operator $I_{0^+}^\beta$ on $L^2((0, 1))$
for $\beta > 0$, with Schur norm bound $\|I_{0^+}^\beta\| \le 1 / \Gamma(\beta + 1)$. -/
def rlL2CLM (β : ℝ) (hβ : 0 < β) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_and_norm_rlL2 hβ g).1.toLp _
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(memLp_and_norm_rlL2 hβ (f + g)).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_and_norm_rlL2 hβ f).1.toLp _) ((memLp_and_norm_rlL2 hβ g).1.toLp _),
          (memLp_and_norm_rlL2 hβ f).1.coeFn_toLp, (memLp_and_norm_rlL2 hβ g).1.coeFn_toLp,
          ae_riemannLiouvilleIntegrable_of_Lp hβ f, ae_riemannLiouvilleIntegrable_of_Lp hβ g,
          ae_restrict_mem measurableSet_Ioo] with t hfg hadd hf hg hif hig ht
        rw [hfg, hadd, Pi.add_apply, hf, hg, ← riemannLiouvilleIntegral_add hif hig,
          riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
        exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset
          (Ioo_sub_unit ⟨t, ht.1.le, ht.2.le⟩) (Lp.coeFn_add f g)).mono fun s hs ↦ by
            dsimp only; rw [hs, Pi.add_apply])
      map_smul' := fun c g ↦ Lp.ext <| by
        filter_upwards [(memLp_and_norm_rlL2 hβ (c • g)).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_and_norm_rlL2 hβ g).1.toLp _),
          (memLp_and_norm_rlL2 hβ g).1.coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with t hcg hsmul hg ht
        dsimp only [RingHom.id_apply] at hcg hsmul ⊢
        rw [hcg, hsmul, Pi.smul_apply, hg, ← riemannLiouvilleIntegral_const_smul,
          riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
        exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset
          (Ioo_sub_unit ⟨t, ht.1.le, ht.2.le⟩) (Lp.coeFn_smul c g)).mono fun s hs ↦ by
            dsimp only; rw [hs, Pi.smul_apply]) }
    (Real.Gamma (β + 1))⁻¹ (fun g ↦ (memLp_and_norm_rlL2 hβ g).2)

/-- Almost-everywhere evaluation of `rlL2CLM`: agrees with `riemannLiouvilleIntegral β 0 g`. -/
theorem rlL2CLM_coeFn_ae {β : ℝ} (hβ : 0 < β) (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      (rlL2CLM β hβ g : ℝ → ℝ) t = riemannLiouvilleIntegral β 0 (g : ℝ → ℝ) t :=
  (memLp_and_norm_rlL2 hβ g).1.coeFn_toLp

/-- Schur $L^2$ norm bound for `rlL2CLM`:
$\|I_{0^+}^\beta g\|_2 \le \|g\|_2 / \Gamma(\beta + 1)$. -/
theorem norm_rlL2CLM_le {β : ℝ} (hβ : 0 < β) (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ‖rlL2CLM β hβ g‖ ≤ (Real.Gamma (β + 1))⁻¹ * ‖g‖ :=
  (memLp_and_norm_rlL2 hβ g).2

/-- Integrating `rlL2CLM β hβ g` on $(0, x)$ raises the Riemann--Liouville order by $1$:
$\int_0^x (I_{0^+}^\beta g)(t)\,dt = I_{0^+}^{\beta + 1} g(x)$. -/
theorem integral_rlL2CLM_eq {β : ℝ} (hβ : 0 < β) (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (x : Icc (0 : ℝ) 1) :
    ∫ t in Ioo (0 : ℝ) (x : ℝ), (rlL2CLM β hβ g : ℝ → ℝ) t =
      riemannLiouvilleIntegral (β + 1) 0 (g : ℝ → ℝ) (x : ℝ) := by
  set g₀ := (Lp.aestronglyMeasurable g).mk (g : ℝ → ℝ)
  have hg₀_ae : (g : ℝ → ℝ) =ᵐ[μ₁] g₀ := (Lp.aestronglyMeasurable g).ae_eq_mk
  set S : Set (ℝ × ℝ) := {q | q.2 < q.1}
  set μx : Measure ℝ := volume.restrict (Ioo (0 : ℝ) (x : ℝ))
  have hint_x :
      Integrable (S.indicator fun q ↦ (q.1 - q.2) ^ (β - 1) * g₀ q.2) (μx.prod μx) := by
    have hnorm := integrable_rl_prod_kernel hβ
      (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.norm (fun _ ↦ norm_nonneg _)
      (((Lp.memLp g).integrable one_le_two).norm.congr (hg₀_ae.mono fun _ h ↦ by
        dsimp only; rw [h]))
    have hfull : Integrable (S.indicator fun q ↦ (q.1 - q.2) ^ (β - 1) * g₀ q.2) (μ₁.prod μ₁) :=
      hnorm.mono' (((((measurable_fst.sub measurable_snd).pow_const (β - 1)).mul
        ((Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable.comp
          measurable_snd)).indicator
        (measurableSet_lt measurable_snd measurable_fst)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun q ↦ by
          by_cases hq : q.2 < q.1
          · simp [S, g₀, Set.indicator, hq, norm_mul,
              Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hq.le) _)]
          · simp [S, Set.indicator, hq])
    exact hfull.mono_measure (Measure.prod_mono (Measure.restrict_mono (Ioo_sub_unit x) le_rfl)
      (Measure.restrict_mono (Ioo_sub_unit x) le_rfl))
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_sub_unit x)
    (rlL2CLM_coeFn_ae hβ g))]
  have hL : ∫ t in Ioo (0 : ℝ) (x : ℝ), riemannLiouvilleIntegral β 0 (g : ℝ → ℝ) t =
      (Real.Gamma β)⁻¹ * ∫ t, ∫ s, S.indicator (fun q ↦ (q.1 - q.2) ^ (β - 1) * g₀ q.2) (t, s)
        ∂μx ∂μx := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
    dsimp only
    rw [riemannLiouvilleIntegral_def,
      integral_lt_indicator_Ioo ht (F := fun q ↦ (q.1 - q.2) ^ (β - 1) * g₀ q.2),
      ← integral_const_mul]
    refine integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset
      (Ioo_sub_unit ⟨t, ht.1.le, ht.2.le.trans x.property.2⟩) hg₀_ae).mono fun s hs ↦ ?_)
    dsimp only; rw [hs, smul_eq_mul]; ring
  rw [hL, ← integral_prod _ hint_x, integral_prod_symm _ hint_x, riemannLiouvilleIntegral_def,
    ← integral_const_mul]
  refine integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset (Ioo_sub_unit x) hg₀_ae).and
    (ae_restrict_mem measurableSet_Ioo) |>.mono fun s ⟨hs_eq, hs⟩ ↦ ?_)
  dsimp only
  rw [integral_gt_indicator_Ioo hs (F := fun q ↦ (q.1 - q.2) ^ (β - 1) * g₀ q.2)]
  dsimp only
  rw [integral_mul_const, integral_rpow_sub_Ioo hβ hs.2.le, hs_eq,
    smul_eq_mul, add_sub_cancel_right, Real.Gamma_add_one hβ.ne']
  field_simp [(Real.Gamma_pos_of_pos hβ).ne', hβ.ne']

/-- Bounded Volterra integration operator $g \mapsto (t \mapsto \int_0^t g(s)\,ds)$ on
$L^2((0, 1))$, realized as the $\beta = 1$ specialization of `rlL2CLM`. -/
def volterraIntCLM :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  rlL2CLM 1 one_pos

/-- Explicit definition of `volterraIntCLM` as `rlL2CLM 1 one_pos`. -/
theorem volterraIntCLM_def : volterraIntCLM = rlL2CLM 1 one_pos := by rfl

/-- Almost-everywhere evaluation of `volterraIntCLM`. -/
theorem volterraIntCLM_coeFn_ae (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      (volterraIntCLM g : ℝ → ℝ) t = ∫ s in Ioo (0 : ℝ) t, (g : ℝ → ℝ) s :=
  (rlL2CLM_coeFn_ae one_pos g).mono fun _ ht ↦ by
    simpa [volterraIntCLM, riemannLiouvilleIntegral_def, Real.Gamma_one] using ht

/-- Contraction bound for `volterraIntCLM`: `‖volterraIntCLM g‖ ≤ ‖g‖`. -/
theorem norm_volterraIntCLM_le (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ‖volterraIntCLM g‖ ≤ ‖g‖ := by
  simpa [volterraIntCLM, show (1 : ℝ) + 1 = 2 by norm_num, gamma_two] using
    norm_rlL2CLM_le one_pos g

/-- Peano integration formula for `volterraIntCLM`:
$\int_0^x (\mathrm{volterraIntCLM}\, g)(t)\,dt = \int_0^x (x - s) g(s)\,ds$. -/
theorem integral_volterraIntCLM_eq (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (x : Icc (0 : ℝ) 1) :
    ∫ t in Ioo (0 : ℝ) (x : ℝ), (volterraIntCLM g : ℝ → ℝ) t =
      ∫ s in Ioo (0 : ℝ) (x : ℝ), ((x : ℝ) - s) * (g : ℝ → ℝ) s := by
  have h := integral_rlL2CLM_eq one_pos g x
  rw [riemannLiouvilleIntegral_def, add_sub_cancel_right, show (1 : ℝ) + 1 = 2 by norm_num,
    gamma_two] at h
  simpa [volterraIntCLM, Real.rpow_one] using h

/-- Semigroup identity: applying `volterraIntCLM` twice equals `rlL2CLM 2 two_pos`. -/
theorem volterraIntCLM_comp_volterraIntCLM :
    volterraIntCLM.comp volterraIntCLM = rlL2CLM 2 two_pos := by
  ext1 g; refine Lp.ext ?_
  filter_upwards [volterraIntCLM_coeFn_ae (volterraIntCLM g), rlL2CLM_coeFn_ae two_pos g,
    ae_restrict_mem measurableSet_Ioo] with t h1 h2 ht
  rw [ContinuousLinearMap.comp_apply, h1, h2, riemannLiouvilleIntegral_def, gamma_two]
  simpa [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
    integral_volterraIntCLM_eq g ⟨t, ht.1.le, ht.2.le⟩

/-- Semigroup identity for any $L^1((0, 1))$ function: applying $I_{0^+}^\beta$ to the Volterra
antiderivative $t \mapsto \int_0^t f(s)\,ds$ yields $I_{0^+}^{\beta + 1} f(x)$. -/
theorem riemannLiouvilleIntegral_volterra_eq {β : ℝ} (hβ : 0 < β) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (0 : ℝ) 1) volume) (x : Icc (0 : ℝ) 1) :
    riemannLiouvilleIntegral β 0 (fun t ↦ ∫ s in Ioo (0 : ℝ) t, f s) (x : ℝ) =
      riemannLiouvilleIntegral (β + 1) 0 f (x : ℝ) := by
  set g₀ := hf.aestronglyMeasurable.mk f
  have hg₀_ae : f =ᵐ[μ₁] g₀ := hf.aestronglyMeasurable.ae_eq_mk
  set μx : Measure ℝ := volume.restrict (Ioo (0 : ℝ) (x : ℝ))
  set S : Set (ℝ × ℝ) := {q | q.2 < q.1}
  set K : ℝ × ℝ → ℝ := S.indicator fun q ↦ ((x : ℝ) - q.1) ^ (β - 1) * g₀ q.2
  have hK_sm : StronglyMeasurable K :=
    (((((measurable_const.sub measurable_fst).pow_const (β - 1)).mul
      (hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_snd)).indicator
        (measurableSet_lt measurable_snd measurable_fst))).stronglyMeasurable
  have hg₀_abs : Integrable (fun s ↦ ‖g₀ s‖) μx :=
    (hf.mono_set (Ioo_sub_unit x)).norm.congr
      ((ae_restrict_of_ae_restrict_of_subset (Ioo_sub_unit x) hg₀_ae).mono fun _ h ↦ by
        dsimp only; rw [h])
  have hK_int : Integrable K (μx.prod μx) := by
    refine (integrable_prod_iff' hK_sm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hind : IntegrableOn ((Ioi s).indicator fun t ↦ ((x : ℝ) - t) ^ (β - 1) * g₀ s)
          (Ioo (0 : ℝ) (x : ℝ)) volume := by
        rw [integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet, Set.inter_comm,
          Ioo_inter_Ioi hs]
        exact (integrableOn_sub_rpow_Ioo hβ hs.2.le).mul_const (g₀ s)
      exact hind.congr_fun (fun t _ ↦ by by_cases hst : s < t <;> simp [K, S, Set.indicator, hst])
        measurableSet_Ioo
    · refine Integrable.mono' (hg₀_abs.const_mul β⁻¹)
        hK_sm.norm.integral_prod_left'.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hnn : ∀ t ∈ Ioo (0 : ℝ) (x : ℝ),
          ‖K (t, s)‖ = S.indicator (fun q ↦ ((x : ℝ) - q.1) ^ (β - 1) * ‖g₀ q.2‖) (t, s) := by
        intro t ht; by_cases hst : s < t
        · simp [K, S, Set.indicator, hst, norm_mul,
            Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)]
        · simp [K, S, Set.indicator, hst]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo hnn),
        integral_gt_indicator_Ioo hs (F := fun q ↦ ((x : ℝ) - q.1) ^ (β - 1) * ‖g₀ q.2‖)]
      dsimp only
      rw [integral_mul_const, integral_sub_rpow_Ioo hβ hs.2.le, div_eq_inv_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
        (rpow_le_one_of_mem (by linarith [hs.2]) (by linarith [hs.1, x.property.2]) hβ))
        (inv_nonneg.mpr hβ.le)
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
  have hL : ∫ τ in Ioo (0 : ℝ) (x : ℝ),
        (((x : ℝ) - τ) ^ (β - 1) / Real.Gamma β) • ∫ s in Ioo (0 : ℝ) τ, f s =
      (Real.Gamma β)⁻¹ * ∫ τ, ∫ s, K (τ, s) ∂μx ∂μx := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ ?_)
    dsimp only
    have hKτ : (∫ s, K (τ, s) ∂μx) = ((x : ℝ) - τ) ^ (β - 1) * ∫ s in Ioo 0 τ, g₀ s := by
      rw [← integral_const_mul,
        ← integral_lt_indicator_Ioo hτ (F := fun q ↦ ((x : ℝ) - q.1) ^ (β - 1) * g₀ q.2)]
    rw [hKτ, smul_eq_mul, div_eq_inv_mul, mul_assoc, integral_congr_ae
      (ae_restrict_of_ae_restrict_of_subset
        (Ioo_sub_unit ⟨τ, hτ.1.le, hτ.2.le.trans x.property.2⟩) hg₀_ae)]
  rw [hL, ← integral_prod _ hK_int, integral_prod_symm _ hK_int, ← integral_const_mul]
  refine integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset (Ioo_sub_unit x) hg₀_ae).and
    (ae_restrict_mem measurableSet_Ioo) |>.mono fun s ⟨hs_eq, hs⟩ ↦ ?_)
  dsimp only
  rw [integral_gt_indicator_Ioo hs (F := fun q ↦ ((x : ℝ) - q.1) ^ (β - 1) * g₀ q.2)]
  dsimp only
  rw [integral_mul_const, integral_sub_rpow_Ioo hβ hs.2.le, hs_eq,
    smul_eq_mul, add_sub_cancel_right, Real.Gamma_add_one hβ.ne']
  field_simp [(Real.Gamma_pos_of_pos hβ).ne', hβ.ne']

private lemma μ₂_restrict_rect (ζ t : Icc (0 : ℝ) 1) :
    volume.restrict (Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ)) =
      (volume.restrict (Ioo (0 : ℝ) (ζ : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) (t : ℝ))) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

private lemma ae_of_prod_μ₂ {p : ℝ × ℝ → Prop} (h : ∀ᵐ q ∂(μ₁.prod μ₁), p q) : ∀ᵐ q ∂μ₂, p q := by
  rwa [μ₂_eq_prod]

private lemma ae_to_prod_μ₂ {p : ℝ × ℝ → Prop} (h : ∀ᵐ q ∂μ₂, p q) : ∀ᵐ q ∂(μ₁.prod μ₁), p q := by
  rwa [← μ₂_eq_prod]

private lemma aesm_of_prod_μ₂ {f : ℝ × ℝ → ℝ} (h : AEStronglyMeasurable f (μ₁.prod μ₁)) :
    AEStronglyMeasurable f μ₂ := by rwa [μ₂_eq_prod]

private lemma aesm_to_prod_μ₂ {f : ℝ × ℝ → ℝ} (h : AEStronglyMeasurable f μ₂) :
    AEStronglyMeasurable f (μ₁.prod μ₁) := by rwa [← μ₂_eq_prod]

private lemma int_of_prod_μ₂ {f : ℝ × ℝ → ℝ} (h : Integrable f (μ₁.prod μ₁)) :
    Integrable f μ₂ := by rwa [μ₂_eq_prod]

private lemma int_to_prod_μ₂ {f : ℝ × ℝ → ℝ} (h : Integrable f μ₂) :
    Integrable f (μ₁.prod μ₁) := by rwa [← μ₂_eq_prod]

private lemma ae_fst_μ₂ {p : ℝ → Prop} (hp : ∀ᵐ x ∂μ₁, p x) : ∀ᵐ q : ℝ × ℝ ∂μ₂, p q.1 :=
  ae_of_prod_μ₂ (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hp)

private lemma ae_snd_μ₂ {p : ℝ → Prop} (hp : ∀ᵐ y ∂μ₁, p y) : ∀ᵐ q : ℝ × ℝ ∂μ₂, p q.2 :=
  ae_of_prod_μ₂ (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hp)

/-- Multiplicativity of the $L^2$ norm on elementary tensor products `lpProd`. -/
@[simp, grind =] theorem norm_lpProd (f g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ‖lpProd f g‖ = ‖f‖ * ‖g‖ := by
  have hsq : ‖lpProd f g‖ ^ 2 = (‖f‖ * ‖g‖) ^ 2 := by
    rw [norm_sq_Lp_eq_integral, integral_sq_congr_ae (lpProd_coeFn_ae f g)]
    change ∫ q, ((f : ℝ → ℝ) q.1 * (g : ℝ → ℝ) q.2) ^ 2 ∂μ₂ = _
    rw [μ₂_eq_prod]; simp_rw [mul_pow]
    rw [integral_prod_mul (f := fun x ↦ (f : ℝ → ℝ) x ^ 2) (g := fun y ↦ (g : ℝ → ℝ) y ^ 2),
      ← norm_sq_Lp_eq_integral, ← norm_sq_Lp_eq_integral]
  nlinarith [norm_nonneg (lpProd f g), mul_nonneg (norm_nonneg f) (norm_nonneg g)]

/-- Rectangle integral of an elementary tensor product `lpProd f g` factors into the product of
its 1D integrals. -/
theorem integral_lpProd_rect (f g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (ζ t : Icc (0 : ℝ) 1) :
    ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ), (lpProd f g : ℝ × ℝ → ℝ) q =
      (∫ s in Ioo (0 : ℝ) (ζ : ℝ), (f : ℝ → ℝ) s) * ∫ τ in Ioo (0 : ℝ) (t : ℝ), (g : ℝ → ℝ) τ := by
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (Set.prod_mono (Ioo_sub_unit ζ) (Ioo_sub_unit t)) (lpProd_coeFn_ae f g)),
    μ₂_restrict_rect, integral_prod_mul (f := (f : ℝ → ℝ)) (g := (g : ℝ → ℝ))]

/-- Continuous linear map $g \mapsto f \otimes g$ from $L^2((0, 1))$ to $L^2((0, 1)^2)$ for fixed
left factor $f \in L^2((0, 1))$. -/
def lpProdLeftCLM (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := lpProd f
      map_add' := fun g₁ g₂ ↦ Lp.ext <| by
        filter_upwards [lpProd_coeFn_ae f (g₁ + g₂), Lp.coeFn_add (lpProd f g₁) (lpProd f g₂),
          lpProd_coeFn_ae f g₁, lpProd_coeFn_ae f g₂, ae_snd_μ₂ (Lp.coeFn_add g₁ g₂)]
          with q h1 h2 h3 h4 h5
        dsimp only [Pi.add_apply] at h1 h2 h3 h4 h5 ⊢; rw [h1, h2, h3, h4, h5, mul_add]
      map_smul' := fun c g ↦ Lp.ext <| by
        filter_upwards [lpProd_coeFn_ae f (c • g), Lp.coeFn_smul c (lpProd f g),
          lpProd_coeFn_ae f g, ae_snd_μ₂ (Lp.coeFn_smul c g)] with q h1 h2 h3 h4
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h1 h2 h3 h4 ⊢
        rw [h1, h2, h3, h4]; ring }
    ‖f‖ (fun g ↦ le_of_eq (norm_lpProd f g))

/-- Pointwise evaluation of `lpProdLeftCLM`. -/
@[simp, grind =] theorem lpProdLeftCLM_apply
    (f g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    lpProdLeftCLM f g = lpProd f g := by rfl

/-- Continuous linear map $f \mapsto f \otimes g$ from $L^2((0, 1))$ to $L^2((0, 1)^2)$ for fixed
right factor $g \in L^2((0, 1))$. -/
def lpProdRightCLM (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ lpProd f g
      map_add' := fun f₁ f₂ ↦ Lp.ext <| by
        filter_upwards [lpProd_coeFn_ae (f₁ + f₂) g, Lp.coeFn_add (lpProd f₁ g) (lpProd f₂ g),
          lpProd_coeFn_ae f₁ g, lpProd_coeFn_ae f₂ g, ae_fst_μ₂ (Lp.coeFn_add f₁ f₂)]
          with q h1 h2 h3 h4 h5
        dsimp only [Pi.add_apply] at h1 h2 h3 h4 h5 ⊢; rw [h1, h2, h3, h4, h5, add_mul]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [lpProd_coeFn_ae (c • f) g, Lp.coeFn_smul c (lpProd f g),
          lpProd_coeFn_ae f g, ae_fst_μ₂ (Lp.coeFn_smul c f)] with q h1 h2 h3 h4
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h1 h2 h3 h4 ⊢
        rw [h1, h2, h3, h4]; ring }
    ‖g‖ (fun f ↦ by change ‖lpProd f g‖ ≤ _; rw [norm_lpProd, mul_comm])

/-- Pointwise evaluation of `lpProdRightCLM`. -/
@[simp, grind =] theorem lpProdRightCLM_apply
    (g f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    lpProdRightCLM g f = lpProd f g := by rfl

private lemma measurePreserving_swap_μ₂ : MeasurePreserving Prod.swap μ₂ μ₂ := by
  rw [μ₂_eq_prod]; exact Measure.measurePreserving_swap

private def swapLpCLM : Lp ℝ 2 μ₂ →L[ℝ] Lp ℝ 2 μ₂ :=
  (Lp.compMeasurePreservingₗᵢ ℝ Prod.swap measurePreserving_swap_μ₂).toContinuousLinearMap

private lemma norm_swapLpCLM (m : Lp ℝ 2 μ₂) : ‖swapLpCLM m‖ = ‖m‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ Prod.swap measurePreserving_swap_μ₂).norm_map m

private lemma swapLpCLM_coeFn_ae (m : Lp ℝ 2 μ₂) :
    ∀ᵐ q ∂μ₂, (swapLpCLM m : ℝ × ℝ → ℝ) q = (m : ℝ × ℝ → ℝ) q.swap :=
  Lp.coeFn_compMeasurePreserving m measurePreserving_swap_μ₂

private lemma ae_fiber_Lp (m : Lp ℝ 2 μ₂) :
    ∀ᵐ ζ ∂μ₁, MemLp (fun s ↦ (m : ℝ × ℝ → ℝ) (ζ, s)) 2 μ₁ ∧
      (fun s ↦ (m : ℝ × ℝ → ℝ) (ζ, s)) =ᵐ[μ₁]
        fun s ↦ (Lp.aestronglyMeasurable m).mk m (ζ, s) := by
  have hae := ae_to_prod_μ₂ (Lp.aestronglyMeasurable m).ae_eq_mk
  have hsq : Integrable (fun q ↦ (Lp.aestronglyMeasurable m).mk m q ^ 2) (μ₁.prod μ₁) :=
    int_to_prod_μ₂ ((Lp.memLp m).integrable_sq.congr
      ((Lp.aestronglyMeasurable m).ae_eq_mk.mono fun _ h ↦ by
        change (m : ℝ × ℝ → ℝ) _ ^ 2 = _; rw [h]))
  filter_upwards [Measure.ae_ae_of_ae_prod hae, hsq.prod_right_ae] with ζ hζ hsqζ
  have hζ' : (fun s ↦ (m : ℝ × ℝ → ℝ) (ζ, s)) =ᵐ[μ₁]
      fun s ↦ (Lp.aestronglyMeasurable m).mk m (ζ, s) := hζ
  have hsm := (Lp.aestronglyMeasurable m).stronglyMeasurable_mk.comp_measurable
    ((measurable_const (a := ζ)).prodMk measurable_id)
  refine ⟨(memLp_two_iff_integrable_sq (hsm.aestronglyMeasurable.congr hζ'.symm)).mpr
    (hsqζ.congr (hζ'.symm.mono fun _ h ↦ by dsimp only at h ⊢; rw [h])), hζ'⟩

private lemma memLp_and_norm_rlTime2D {β : ℝ} (hβ : 0 < β) (m : Lp ℝ 2 μ₂) :
    ∃ hmem : MemLp (fun q : ℝ × ℝ ↦ riemannLiouvilleIntegral β 0
        (fun s ↦ (m : ℝ × ℝ → ℝ) (q.1, s)) q.2) 2 μ₂,
      ‖hmem.toLp _‖ ≤ (Real.Gamma (β + 1))⁻¹ * ‖m‖ := by
  set m₀ := (Lp.aestronglyMeasurable m).mk (m : ℝ × ℝ → ℝ)
  have hm₀_sm : StronglyMeasurable m₀ := (Lp.aestronglyMeasurable m).stronglyMeasurable_mk
  have hm₀_sq : Integrable (fun q ↦ m₀ q ^ 2) (μ₁.prod μ₁) :=
    int_to_prod_μ₂ ((Lp.memLp m).integrable_sq.congr
      ((Lp.aestronglyMeasurable m).ae_eq_mk.mono fun _ h ↦ by
        change (m : ℝ × ℝ → ℝ) _ ^ 2 = _; rw [h]))
  set S : Set ((ℝ × ℝ) × ℝ) := {p | p.2 < p.1.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_snd (measurable_snd.comp measurable_fst)
  have hmeas_int : AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦ ∫ s, S.indicator (fun p : (ℝ × ℝ) × ℝ ↦
        (p.1.2 - p.2) ^ (β - 1) / Real.Gamma β * m₀ (p.1.1, p.2)) (q, s) ∂μ₁) (μ₁.prod μ₁) :=
    (((((((measurable_snd.comp measurable_fst).sub measurable_snd).pow_const (β - 1)).div_const
      _).mul (hm₀_sm.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
        measurable_snd))).indicator hS).aestronglyMeasurable).integral_prod_right'
  have hmeas_prod : AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦ riemannLiouvilleIntegral β 0 (fun s ↦ (m : ℝ × ℝ → ℝ) (q.1, s)) q.2)
      (μ₁.prod μ₁) := by
    refine hmeas_int.congr ?_
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        ((ae_fiber_Lp m).mono fun _ h ↦ h.2),
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Ioo)] with q hq_ae ht
    rw [riemannLiouvilleIntegral_def]
    have heq : (fun s : ℝ ↦ S.indicator (fun p : (ℝ × ℝ) × ℝ ↦
        (p.1.2 - p.2) ^ (β - 1) / Real.Gamma β * m₀ (p.1.1, p.2)) (q, s)) =
        (Iio q.2).indicator (fun s ↦ (q.2 - s) ^ (β - 1) / Real.Gamma β * m₀ (q.1, s)) := by
      ext s; by_cases hs : s < q.2 <;> simp [S, Set.indicator, hs]
    rw [heq, setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio ht]
    exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset
      (Ioo_sub_unit ⟨q.2, ht.1.le, ht.2.le⟩) hq_ae.symm).mono fun s hs ↦ by
        dsimp only at hs ⊢
        rw [show m₀ (q.1, s) = (m : ℝ × ℝ → ℝ) (q.1, s) from hs, smul_eq_mul])
  have hsq_slice : ∀ᵐ ζ ∂μ₁,
      Integrable (fun t ↦ riemannLiouvilleIntegral β 0 (fun s ↦ (m : ℝ × ℝ → ℝ) (ζ, s)) t ^ 2) μ₁ ∧
      (∫ t, riemannLiouvilleIntegral β 0 (fun s ↦ (m : ℝ × ℝ → ℝ) (ζ, s)) t ^ 2 ∂μ₁) ≤
        ((Real.Gamma (β + 1))⁻¹) ^ 2 * ∫ s, m₀ (ζ, s) ^ 2 ∂μ₁ := by
    filter_upwards [ae_fiber_Lp m] with ζ ⟨hζm, hζae⟩
    obtain ⟨hm1, hnorm1⟩ := memLp_and_norm_rlL2 hβ (hζm.toLp _)
    have hcongr : (fun t ↦ riemannLiouvilleIntegral β 0 (fun s ↦ (m : ℝ × ℝ → ℝ) (ζ, s)) t) =ᵐ[μ₁]
        (fun t ↦ riemannLiouvilleIntegral β 0 (hζm.toLp _ : ℝ → ℝ) t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset
        (Ioo_sub_unit ⟨t, ht.1.le, ht.2.le⟩) hζm.coeFn_toLp.symm).mono fun s hs ↦ by
          dsimp only at hs ⊢; rw [hs])
    refine ⟨((memLp_two_iff_integrable_sq hm1.aestronglyMeasurable).mp hm1).congr
      (hcongr.symm.mono fun _ h ↦ by dsimp only at h ⊢; rw [h]), ?_⟩
    rw [integral_sq_congr_ae hcongr, ← integral_sq_congr_ae hm1.coeFn_toLp,
      ← norm_sq_Lp_eq_integral]
    have hsq1 : ‖hm1.toLp _‖ ^ 2 ≤ ((Real.Gamma (β + 1))⁻¹ * ‖hζm.toLp _‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm1 2
    rw [mul_pow, norm_sq_Lp_eq_integral (hζm.toLp _), integral_sq_congr_ae hζm.coeFn_toLp,
      integral_sq_congr_ae hζae] at hsq1
    exact hsq1
  have hsq_int : Integrable
      (fun q : ℝ × ℝ ↦ riemannLiouvilleIntegral β 0 (fun s ↦ (m : ℝ × ℝ → ℝ) (q.1, s)) q.2 ^ 2)
      (μ₁.prod μ₁) := by
    refine (integrable_prod_iff (hmeas_prod.pow 2)).mpr ⟨hsq_slice.mono fun _ h ↦ h.1, ?_⟩
    refine Integrable.mono' (hm₀_sq.integral_prod_left.const_mul (((Real.Gamma (β + 1))⁻¹) ^ 2))
      ((hmeas_prod.pow 2).norm.integral_prod_right') (hsq_slice.mono fun ζ ⟨_, hle⟩ ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hle
  have hmem : MemLp (fun q : ℝ × ℝ ↦
      riemannLiouvilleIntegral β 0 (fun s ↦ (m : ℝ × ℝ → ℝ) (q.1, s)) q.2) 2 μ₂ :=
    (memLp_two_iff_integrable_sq (aesm_of_prod_μ₂ hmeas_prod)).mpr (int_of_prod_μ₂ hsq_int)
  refine ⟨hmem, ?_⟩
  have hnorm_sq : ‖hmem.toLp _‖ ^ 2 ≤ ((Real.Gamma (β + 1))⁻¹ * ‖m‖) ^ 2 := by
    rw [norm_sq_Lp_eq_integral, integral_sq_congr_ae hmem.coeFn_toLp]
    have hint_eq :
        ∫ q, riemannLiouvilleIntegral β 0 (fun s ↦ (m : ℝ × ℝ → ℝ) (q.1, s)) q.2 ^ 2 ∂μ₂ =
        ∫ q, riemannLiouvilleIntegral β 0 (fun s ↦ (m : ℝ × ℝ → ℝ) (q.1, s)) q.2 ^ 2
          ∂(μ₁.prod μ₁) := by congr 1; exact μ₂_eq_prod
    rw [hint_eq, integral_prod _ hsq_int]
    calc ∫ ζ, ∫ t, riemannLiouvilleIntegral β 0 (fun s ↦ (m : ℝ × ℝ → ℝ) (ζ, s)) t ^ 2 ∂μ₁ ∂μ₁
        ≤ ∫ ζ, ((Real.Gamma (β + 1))⁻¹) ^ 2 * ∫ s, m₀ (ζ, s) ^ 2 ∂μ₁ ∂μ₁ :=
          integral_mono_ae hsq_int.integral_prod_left
            (hm₀_sq.integral_prod_left.const_mul _) (hsq_slice.mono fun _ h ↦ h.2)
      _ = ((Real.Gamma (β + 1))⁻¹) ^ 2 * ∫ q, m₀ q ^ 2 ∂(μ₁.prod μ₁) := by
          rw [integral_const_mul, integral_prod _ hm₀_sq]
      _ = ((Real.Gamma (β + 1))⁻¹ * ‖m‖) ^ 2 := by
          rw [show (∫ q, m₀ q ^ 2 ∂(μ₁.prod μ₁)) = ∫ q, m₀ q ^ 2 ∂μ₂ from by
              congr 1; exact μ₂_eq_prod.symm,
            mul_pow, norm_sq_Lp_eq_integral,
            integral_sq_congr_ae (Lp.aestronglyMeasurable m).ae_eq_mk]
  have hGpos : 0 ≤ (Real.Gamma (β + 1))⁻¹ * ‖m‖ :=
    mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le) (norm_nonneg m)
  nlinarith [norm_nonneg (hmem.toLp _)]

/-- Fiberwise Riemann--Liouville fractional integral operator $I_{0^+, t}^\beta$ acting in the
second coordinate on $L^2((0, 1)^2)$ for $\beta > 0$, with Schur norm bound
$\|I_{0^+, t}^\beta\| \le 1 / \Gamma(\beta + 1)$. -/
def rlTime2DCLM (β : ℝ) (hβ : 0 < β) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun m ↦ (memLp_and_norm_rlTime2D hβ m).1.toLp _
      map_add' := fun m₁ m₂ ↦ Lp.ext <| by
        have hadd_ae := Measure.ae_ae_of_ae_prod (ae_to_prod_μ₂ (Lp.coeFn_add m₁ m₂))
        have h1 : ∀ᵐ ζ ∂μ₁, ∀ᵐ t ∂μ₁,
            riemannLiouvilleIntegral β 0
              (fun s ↦ ((m₁ + m₂ : Lp ℝ 2 μ₂) : ℝ × ℝ → ℝ) (ζ, s)) t =
            riemannLiouvilleIntegral β 0 (fun s ↦ (m₁ : ℝ × ℝ → ℝ) (ζ, s)) t +
            riemannLiouvilleIntegral β 0 (fun s ↦ (m₂ : ℝ × ℝ → ℝ) (ζ, s)) t := by
          filter_upwards [ae_fiber_Lp m₁, ae_fiber_Lp m₂, hadd_ae] with ζ ⟨hm1, _⟩ ⟨hm2, _⟩ hadd
          filter_upwards [ae_riemannLiouvilleIntegrable_of_Lp hβ (hm1.toLp _),
            ae_riemannLiouvilleIntegrable_of_Lp hβ (hm2.toLp _),
            ae_restrict_mem measurableSet_Ioo] with t hi1 hi2 ht
          have hsub := Ioo_sub_unit ⟨t, ht.1.le, ht.2.le⟩
          have hi1' : RiemannLiouvilleIntegrable β 0 (fun s ↦ (m₁ : ℝ × ℝ → ℝ) (ζ, s)) t :=
            hi1.congr ((ae_restrict_of_ae_restrict_of_subset hsub hm1.coeFn_toLp).mono
              fun _ h ↦ by dsimp only at h ⊢; rw [h])
          have hi2' : RiemannLiouvilleIntegrable β 0 (fun s ↦ (m₂ : ℝ × ℝ → ℝ) (ζ, s)) t :=
            hi2.congr ((ae_restrict_of_ae_restrict_of_subset hsub hm2.coeFn_toLp).mono
              fun _ h ↦ by dsimp only at h ⊢; rw [h])
          rw [← riemannLiouvilleIntegral_add hi1' hi2', riemannLiouvilleIntegral_def,
            riemannLiouvilleIntegral_def]
          exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hsub hadd).mono
            fun _ h ↦ by dsimp only [Pi.add_apply] at h ⊢; rw [h])
        have hmeasL := aesm_to_prod_μ₂ (memLp_and_norm_rlTime2D hβ (m₁ + m₂)).1.aestronglyMeasurable
        have hmeasR := aesm_to_prod_μ₂ ((memLp_and_norm_rlTime2D hβ m₁).1.add
          (memLp_and_norm_rlTime2D hβ m₂).1).aestronglyMeasurable
        have hpt_mk : hmeasL.mk _ =ᵐ[μ₁.prod μ₁] hmeasR.mk _ :=
          (Measure.ae_prod_iff_ae_ae
            (measurableSet_eq_fun hmeasL.stronglyMeasurable_mk.measurable
              hmeasR.stronglyMeasurable_mk.measurable)).mpr <| by
            filter_upwards [h1, Measure.ae_ae_of_ae_prod hmeasL.ae_eq_mk,
              Measure.ae_ae_of_ae_prod hmeasR.ae_eq_mk] with ζ hζ hL hR
            filter_upwards [hζ, hL, hR] with t ht htL htR
            dsimp only [Pi.add_apply] at htR
            rw [← htL, ht, htR]
        have hpt_μ₂ := ae_of_prod_μ₂ ((hmeasL.ae_eq_mk.trans hpt_mk).trans hmeasR.ae_eq_mk.symm)
        filter_upwards [(memLp_and_norm_rlTime2D hβ (m₁ + m₂)).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_and_norm_rlTime2D hβ m₁).1.toLp _)
            ((memLp_and_norm_rlTime2D hβ m₂).1.toLp _),
          (memLp_and_norm_rlTime2D hβ m₁).1.coeFn_toLp,
          (memLp_and_norm_rlTime2D hβ m₂).1.coeFn_toLp, hpt_μ₂] with q h1 h2 h3 h4 h5
        dsimp only [Pi.add_apply] at h1 h2 h3 h4 h5 ⊢; rw [h1, h2, h3, h4, h5]
      map_smul' := fun c m ↦ Lp.ext <| by
        have hsm := Measure.ae_ae_of_ae_prod (ae_to_prod_μ₂ (Lp.coeFn_smul c m))
        filter_upwards [(memLp_and_norm_rlTime2D hβ (c • m)).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_and_norm_rlTime2D hβ m).1.toLp _),
          (memLp_and_norm_rlTime2D hβ m).1.coeFn_toLp,
          ae_fst_μ₂ hsm, ae_snd_μ₂ (ae_restrict_mem measurableSet_Ioo)] with q h1 h2 h3 h4 ht
        dsimp only [Pi.smul_apply, RingHom.id_apply] at h1 h2 h3 h4 ⊢
        rw [h1, h2, h3, ← riemannLiouvilleIntegral_const_smul, riemannLiouvilleIntegral_def,
          riemannLiouvilleIntegral_def]
        exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset
          (Ioo_sub_unit ⟨q.2, ht.1.le, ht.2.le⟩) h4).mono fun _ hs ↦ by
            dsimp only [Pi.smul_apply] at hs ⊢; rw [hs]) }
    (Real.Gamma (β + 1))⁻¹ (fun m ↦ (memLp_and_norm_rlTime2D hβ m).2)

/-- Almost-everywhere evaluation of `rlTime2DCLM`. -/
theorem rlTime2DCLM_coeFn_ae {β : ℝ} (hβ : 0 < β)
    (m : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))) :
    ∀ᵐ q ∂(volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)),
      (rlTime2DCLM β hβ m : ℝ × ℝ → ℝ) q =
        riemannLiouvilleIntegral β 0 (fun s ↦ (m : ℝ × ℝ → ℝ) (q.1, s)) q.2 :=
  (memLp_and_norm_rlTime2D hβ m).1.coeFn_toLp

/-- Schur $L^2$ norm bound for `rlTime2DCLM`:
$\|I_{0^+, t}^\beta m\|_{L^2((0,1)^2)} \le \|m\|_{L^2((0,1)^2)} / \Gamma(\beta + 1)$. -/
theorem norm_rlTime2DCLM_le {β : ℝ} (hβ : 0 < β)
    (m : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))) :
    ‖rlTime2DCLM β hβ m‖ ≤ (Real.Gamma (β + 1))⁻¹ * ‖m‖ :=
  (memLp_and_norm_rlTime2D hβ m).2

/-- Integrating a spatially weighted `rlTime2DCLM β hβ m` over $(0, \zeta) \times (0, t)$
contracts the time kernel to $(t - \tau)^\beta / \Gamma(\beta + 1)$. -/
theorem integral_mul_rlTime2DCLM_eq {β : ℝ} (hβ : 0 < β)
    (m : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)))
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc (0 : ℝ) 1)) (ζ t : Icc (0 : ℝ) 1) :
    ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ),
        w q.1 * (rlTime2DCLM β hβ m : ℝ × ℝ → ℝ) q =
      ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ),
        w q.1 * (((t : ℝ) - q.2) ^ β / Real.Gamma (β + 1)) * (m : ℝ × ℝ → ℝ) q := by
  set μζ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) (ζ : ℝ))
  set μt : Measure ℝ := volume.restrict (Ioo (0 : ℝ) (t : ℝ))
  have hsub := Set.prod_mono (Ioo_sub_unit ζ) (Ioo_sub_unit t)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  have hw_m : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ w q.1) (μζ.prod μt) :=
    ((hw.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono ((Ioo_sub_unit ζ).trans Ioo_subset_Icc_self) le_rfl)).comp_fst
  have hL_int : Integrable (fun q : ℝ × ℝ ↦ w q.1 * (rlTime2DCLM β hβ m : ℝ × ℝ → ℝ) q)
      (μζ.prod μt) := by
    have h1 := μ₂_restrict_rect ζ t ▸
      ((Lp.memLp (rlTime2DCLM β hβ m)).integrable one_le_two).mono_measure
        (Measure.restrict_mono hsub le_rfl)
    refine (h1.norm.const_mul (max C 0)).mono' (hw_m.mul h1.aestronglyMeasurable) ?_
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem measurableSet_Ioo)] with q hq
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((hC q.1 (Ioo_subset_Icc_self (Ioo_sub_unit ζ hq))).trans (le_max_left _ _)) (norm_nonneg _)
  have hR_int : Integrable (fun q : ℝ × ℝ ↦
      w q.1 * (((t : ℝ) - q.2) ^ β / Real.Gamma (β + 1)) * (m : ℝ × ℝ → ℝ) q) (μζ.prod μt) := by
    have h1 := μ₂_restrict_rect ζ t ▸
      ((Lp.memLp m).integrable one_le_two).mono_measure (Measure.restrict_mono hsub le_rfl)
    have hG := Real.Gamma_pos_of_pos (show 0 < β + 1 by linarith)
    refine (h1.norm.const_mul (max C 0 / Real.Gamma (β + 1))).mono'
      ((hw_m.mul ((((measurable_const.sub measurable_snd).pow_const β).div_const
        _).aestronglyMeasurable)).mul h1.aestronglyMeasurable) ?_
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem measurableSet_Ioo),
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Ioo)] with q hq1 hq2
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (div_nonneg
      (Real.rpow_nonneg (by linarith [hq2.2]) _) hG.le)]
    have hpow : ((t : ℝ) - q.2) ^ β ≤ 1 :=
      rpow_le_one_of_mem (by linarith [hq2.2]) (by linarith [hq2.1, t.property.2]) hβ
    calc ‖w q.1‖ * (((t : ℝ) - q.2) ^ β / Real.Gamma (β + 1)) * ‖(m : ℝ × ℝ → ℝ) q‖
        ≤ max C 0 * (1 / Real.Gamma (β + 1)) * ‖(m : ℝ × ℝ → ℝ) q‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul
            ((hC q.1 (Ioo_subset_Icc_self (Ioo_sub_unit ζ hq1))).trans (le_max_left _ _))
            (div_le_div_of_nonneg_right hpow hG.le)
            (div_nonneg (Real.rpow_nonneg (by linarith [hq2.2]) _) hG.le) (le_max_right _ _))
            (norm_nonneg _)
      _ = max C 0 / Real.Gamma (β + 1) * ‖(m : ℝ × ℝ → ℝ) q‖ := by ring
  rw [μ₂_restrict_rect, integral_prod _ hL_int, integral_prod _ hR_int]
  have hrl_prod := ae_to_prod_μ₂ (rlTime2DCLM_coeFn_ae hβ m)
  refine integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset (Ioo_sub_unit ζ)
    ((ae_fiber_Lp m).and (Measure.ae_ae_of_ae_prod hrl_prod))).mono
    fun s ⟨⟨hm_fib, _⟩, hrl_fib⟩ ↦ ?_)
  dsimp only; simp_rw [mul_assoc, integral_const_mul]; congr 1
  have hL1 : ∫ τ in Ioo (0 : ℝ) (t : ℝ), (rlTime2DCLM β hβ m : ℝ × ℝ → ℝ) (s, τ) =
      ∫ τ in Ioo (0 : ℝ) (t : ℝ), (rlL2CLM β hβ (hm_fib.toLp _) : ℝ → ℝ) τ := by
    refine integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset (Ioo_sub_unit t)
      (hrl_fib.and (rlL2CLM_coeFn_ae hβ (hm_fib.toLp _)))).and (ae_restrict_mem measurableSet_Ioo)
        |>.mono fun τ ⟨⟨h1, h2⟩, hτ⟩ ↦ ?_)
    dsimp only at h1 h2 ⊢
    rw [h1, h2, riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
    exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset
      (Ioo_sub_unit ⟨τ, hτ.1.le, hτ.2.le.trans t.property.2⟩) hm_fib.coeFn_toLp.symm).mono
        fun _ h ↦ by dsimp only at h ⊢; rw [h])
  rw [hL1, integral_rlL2CLM_eq hβ (hm_fib.toLp _) t, riemannLiouvilleIntegral_def,
    add_sub_cancel_right]
  exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset (Ioo_sub_unit t)
    hm_fib.coeFn_toLp).mono fun τ hτ ↦ by dsimp only at hτ ⊢; rw [hτ, smul_eq_mul])

/-- Fiberwise Riemann--Liouville fractional integral operator $I_{0^+, \zeta}^\beta$ acting in
the first coordinate on $L^2((0, 1)^2)$ for $\beta > 0$. -/
def rlSpace2DCLM (β : ℝ) (hβ : 0 < β) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) :=
  swapLpCLM.comp ((rlTime2DCLM β hβ).comp swapLpCLM)

/-- Schur $L^2$ norm bound for `rlSpace2DCLM`. -/
theorem norm_rlSpace2DCLM_le {β : ℝ} (hβ : 0 < β)
    (m : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))) :
    ‖rlSpace2DCLM β hβ m‖ ≤ (Real.Gamma (β + 1))⁻¹ * ‖m‖ := by
  change ‖swapLpCLM (rlTime2DCLM β hβ (swapLpCLM m))‖ ≤ _
  rw [norm_swapLpCLM]
  exact (norm_rlTime2DCLM_le hβ (swapLpCLM m)).trans_eq (by rw [norm_swapLpCLM])

/-- Integrating a time-weighted `rlSpace2DCLM β hβ m` over $(0, \zeta) \times (0, t)$ contracts
the spatial kernel to $(\zeta - s)^\beta / \Gamma(\beta + 1)$. -/
theorem integral_mul_rlSpace2DCLM_eq {β : ℝ} (hβ : 0 < β)
    (m : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)))
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc (0 : ℝ) 1)) (ζ t : Icc (0 : ℝ) 1) :
    ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ),
        w q.2 * (rlSpace2DCLM β hβ m : ℝ × ℝ → ℝ) q =
      ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ),
        w q.2 * (((ζ : ℝ) - q.1) ^ β / Real.Gamma (β + 1)) * (m : ℝ × ℝ → ℝ) q := by
  have hmp : MeasurePreserving Prod.swap
      (volume.restrict (Ioo (0 : ℝ) (t : ℝ) ×ˢ Ioo (0 : ℝ) (ζ : ℝ)))
      (volume.restrict (Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ))) := by
    rw [μ₂_restrict_rect, μ₂_restrict_rect]; exact Measure.measurePreserving_swap
  have h1 : ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ),
        w q.2 * (rlSpace2DCLM β hβ m : ℝ × ℝ → ℝ) q =
      ∫ q in Ioo (0 : ℝ) (t : ℝ) ×ˢ Ioo (0 : ℝ) (ζ : ℝ),
        w q.1 * (rlTime2DCLM β hβ (swapLpCLM m) : ℝ × ℝ → ℝ) q := by
    have hcoe := swapLpCLM_coeFn_ae (rlTime2DCLM β hβ (swapLpCLM m))
    have hsub := Set.prod_mono (Ioo_sub_unit ζ) (Ioo_sub_unit t)
    calc ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ),
            w q.2 * (rlSpace2DCLM β hβ m : ℝ × ℝ → ℝ) q
        = ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ),
            w q.2 * (rlTime2DCLM β hβ (swapLpCLM m) : ℝ × ℝ → ℝ) q.swap :=
          integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hsub hcoe).mono fun _ h ↦ by
            change w _ * (swapLpCLM (rlTime2DCLM β hβ (swapLpCLM m)) : ℝ × ℝ → ℝ) _ = _; rw [h])
      _ = ∫ q in Ioo (0 : ℝ) (t : ℝ) ×ˢ Ioo (0 : ℝ) (ζ : ℝ),
            w q.1 * (rlTime2DCLM β hβ (swapLpCLM m) : ℝ × ℝ → ℝ) q := by
          simpa [Prod.swap] using (hmp.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
            (fun q : ℝ × ℝ ↦ w q.2 * (rlTime2DCLM β hβ (swapLpCLM m) : ℝ × ℝ → ℝ) q.swap)).symm
  rw [h1, integral_mul_rlTime2DCLM_eq hβ (swapLpCLM m) hw t ζ]
  have hsub' := Set.prod_mono (Ioo_sub_unit t) (Ioo_sub_unit ζ)
  have h2 : ∫ q in Ioo (0 : ℝ) (t : ℝ) ×ˢ Ioo (0 : ℝ) (ζ : ℝ),
        w q.1 * (((ζ : ℝ) - q.2) ^ β / Real.Gamma (β + 1)) * (swapLpCLM m : ℝ × ℝ → ℝ) q =
      ∫ q in Ioo (0 : ℝ) (t : ℝ) ×ˢ Ioo (0 : ℝ) (ζ : ℝ),
        w q.swap.2 * (((ζ : ℝ) - q.swap.1) ^ β / Real.Gamma (β + 1)) * (m : ℝ × ℝ → ℝ) q.swap :=
    integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hsub' (swapLpCLM_coeFn_ae m)).mono
      fun _ h ↦ by dsimp only; rw [h]; rfl)
  rw [h2]
  exact hmp.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
    (fun q : ℝ × ℝ ↦ w q.2 * (((ζ : ℝ) - q.1) ^ β / Real.Gamma (β + 1)) * (m : ℝ × ℝ → ℝ) q)

/-- Fiberwise Volterra integration in the second coordinate $t$ on $L^2((0, 1)^2)$. -/
def volterraTime2DCLM :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) :=
  rlTime2DCLM 1 one_pos

/-- Explicit definition of `volterraTime2DCLM`. -/
theorem volterraTime2DCLM_def : volterraTime2DCLM = rlTime2DCLM 1 one_pos := by rfl

/-- Contraction bound for `volterraTime2DCLM`. -/
theorem norm_volterraTime2DCLM_le
    (m : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))) :
    ‖volterraTime2DCLM m‖ ≤ ‖m‖ := by
  simpa [volterraTime2DCLM, show (1 : ℝ) + 1 = 2 by norm_num, gamma_two] using
    norm_rlTime2DCLM_le one_pos m

/-- Fiberwise Volterra integration in the first coordinate $\zeta$ on $L^2((0, 1)^2)$. -/
def volterraSpace2DCLM :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) :=
  rlSpace2DCLM 1 one_pos

/-- Explicit definition of `volterraSpace2DCLM`. -/
theorem volterraSpace2DCLM_def : volterraSpace2DCLM = rlSpace2DCLM 1 one_pos := by rfl

/-- Contraction bound for `volterraSpace2DCLM`. -/
theorem norm_volterraSpace2DCLM_le
    (m : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))) :
    ‖volterraSpace2DCLM m‖ ≤ ‖m‖ := by
  simpa [volterraSpace2DCLM, show (1 : ℝ) + 1 = 2 by norm_num, gamma_two] using
    norm_rlSpace2DCLM_le one_pos m

end L2Operators

/-! ### Bivariate Coordinate Projections and Zero-Initial-Velocity Subspaces -/

section ZeroVelSubmodule

/-- Continuous linear functional extracting the $(i, j)$-th corner jet coordinate
$u \mapsto \partial_\zeta^i \partial_t^j u(0, 0)$ from $\mathcal{W}_2^{(r_1, r_2)}([0, 1]^2)$. -/
def cornerJetCoordCLM (r₁ r₂ : ℕ) (i : Fin r₁) (j : Fin r₂) :
    BivariateTaylorSobolevSpace r₁ r₂ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.cornerJet.ofLp (i, j)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
    1 (fun u ↦ by
      rw [one_mul]; change ‖u.cornerJet.ofLp (i, j)‖ ≤ ‖u‖; refine norm_le_of_sq_le ?_
      rw [Real.norm_eq_abs, sq_abs, bivNorm_sq_eq]
      have h1 := (Finset.single_le_sum (f := fun j' ↦ u.cornerJet.ofLp (i, j') ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' ↦ ∑ j', u.cornerJet.ofLp (i', j') ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
      have hb : 0 ≤ ∑ j' : Fin r₂, ‖u.bottomEdge.ofLp j'‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hl : 0 ≤ ∑ i' : Fin r₁, ‖u.leftEdge.ofLp i'‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith [sq_nonneg ‖u.mixedDeriv‖])

/-- Pointwise evaluation of `cornerJetCoordCLM`. -/
@[simp, grind =] theorem cornerJetCoordCLM_apply (r₁ r₂ : ℕ) (i : Fin r₁) (j : Fin r₂)
    (u : BivariateTaylorSobolevSpace r₁ r₂) :
    cornerJetCoordCLM r₁ r₂ i j u = u.cornerJet.ofLp (i, j) := by rfl

/-- Continuous linear operator extracting the $j$-th bottom-edge $L^2$ component from
$\mathcal{W}_2^{(r_1, r_2)}([0, 1]^2)$. -/
def bottomEdgeCoordCLM (r₁ r₂ : ℕ) (j : Fin r₂) :
    BivariateTaylorSobolevSpace r₁ r₂ →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.bottomEdge.ofLp j
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
    1 (fun u ↦ by
      rw [one_mul]; change ‖u.bottomEdge.ofLp j‖ ≤ ‖u‖; refine norm_le_of_sq_le ?_
      rw [bivNorm_sq_eq]
      have h1 := Finset.single_le_sum (f := fun j' ↦ ‖u.bottomEdge.ofLp j'‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      have hc : 0 ≤ ∑ i' : Fin r₁, ∑ j' : Fin r₂, u.cornerJet.ofLp (i', j') ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hl : 0 ≤ ∑ i' : Fin r₁, ‖u.leftEdge.ofLp i'‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith [sq_nonneg ‖u.mixedDeriv‖])

/-- Pointwise evaluation of `bottomEdgeCoordCLM`. -/
@[simp, grind =] theorem bottomEdgeCoordCLM_apply (r₁ r₂ : ℕ) (j : Fin r₂)
    (u : BivariateTaylorSobolevSpace r₁ r₂) :
    bottomEdgeCoordCLM r₁ r₂ j u = u.bottomEdge.ofLp j := by rfl

/-- Continuous linear operator extracting the $i$-th left-edge $L^2$ component from
$\mathcal{W}_2^{(r_1, r_2)}([0, 1]^2)$. -/
def leftEdgeCoordCLM (r₁ r₂ : ℕ) (i : Fin r₁) :
    BivariateTaylorSobolevSpace r₁ r₂ →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.leftEdge.ofLp i
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
    1 (fun u ↦ by
      rw [one_mul]; change ‖u.leftEdge.ofLp i‖ ≤ ‖u‖; refine norm_le_of_sq_le ?_
      rw [bivNorm_sq_eq]
      have h1 := Finset.single_le_sum (f := fun i' ↦ ‖u.leftEdge.ofLp i'‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hc : 0 ≤ ∑ i' : Fin r₁, ∑ j' : Fin r₂, u.cornerJet.ofLp (i', j') ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hb : 0 ≤ ∑ j' : Fin r₂, ‖u.bottomEdge.ofLp j'‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith [sq_nonneg ‖u.mixedDeriv‖])

/-- Pointwise evaluation of `leftEdgeCoordCLM`. -/
@[simp, grind =] theorem leftEdgeCoordCLM_apply (r₁ r₂ : ℕ) (i : Fin r₁)
    (u : BivariateTaylorSobolevSpace r₁ r₂) :
    leftEdgeCoordCLM r₁ r₂ i u = u.leftEdge.ofLp i := by rfl

/-- Continuous linear operator extracting the mixed top derivative in $L^2((0, 1)^2)$ from
$\mathcal{W}_2^{(r_1, r_2)}([0, 1]^2)$. -/
def mixedDerivCLM (r₁ r₂ : ℕ) :
    BivariateTaylorSobolevSpace r₁ r₂ →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.mixedDeriv
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
    1 (fun u ↦ by
      rw [one_mul]; change ‖u.mixedDeriv‖ ≤ ‖u‖; refine norm_le_of_sq_le ?_; rw [bivNorm_sq_eq]
      have hc : 0 ≤ ∑ i' : Fin r₁, ∑ j' : Fin r₂, u.cornerJet.ofLp (i', j') ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hb : 0 ≤ ∑ j' : Fin r₂, ‖u.bottomEdge.ofLp j'‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hl : 0 ≤ ∑ i' : Fin r₁, ‖u.leftEdge.ofLp i'‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith)

/-- Pointwise evaluation of `mixedDerivCLM`. -/
@[simp, grind =] theorem mixedDerivCLM_apply (r₁ r₂ : ℕ)
    (u : BivariateTaylorSobolevSpace r₁ r₂) :
    mixedDerivCLM r₁ r₂ u = u.mixedDeriv := by rfl

/-- Continuous linear assembly of four bounded component operators into
$\mathcal{W}_2^{(1, 1)}([0, 1]^2)$. -/
def mkQuad11CLM {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (C : E →L[ℝ] ℝ)
    (B L : E →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (M : E →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))) :
    E →L[ℝ] BivariateTaylorSobolevSpace 1 1 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ mkQuad (WithLp.toLp 2 fun _ ↦ C x) (WithLp.toLp 2 fun _ ↦ B x)
        (WithLp.toLp 2 fun _ ↦ L x) (M x)
      map_add' := fun _ _ ↦ ext_biv_components (by ext _; simp) (by ext _; simp)
        (by ext _; simp) (by simp)
      map_smul' := fun _ _ ↦ ext_biv_components (by ext _; simp) (by ext _; simp)
        (by ext _; simp) (by simp) }
    (‖C‖ + ‖B‖ + ‖L‖ + ‖M‖) (fun x ↦ by
      change ‖mkQuad _ _ _ _‖ ≤ _
      have hsq : ‖mkQuad (WithLp.toLp 2 fun _ : Fin 1 × Fin 1 ↦ C x)
          (WithLp.toLp 2 fun _ : Fin 1 ↦ B x) (WithLp.toLp 2 fun _ : Fin 1 ↦ L x) (M x)‖ ^ 2 ≤
          ((‖C‖ + ‖B‖ + ‖L‖ + ‖M‖) * ‖x‖) ^ 2 := by
        rw [bivNorm_sq_eq]
        simp only [cornerJet_mkQuad, bottomEdge_mkQuad, leftEdge_mkQuad, mixedDeriv_mkQuad,
          Fin.sum_univ_one]
        have h1 : (C x) ^ 2 ≤ (‖C‖ * ‖x‖) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (C.le_opNorm x) 2
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm x) 2
        have h3 := pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm x) 2
        have h4 := pow_le_pow_left₀ (norm_nonneg _) (M.le_opNorm x) 2
        nlinarith [mul_nonneg (norm_nonneg C) (norm_nonneg x),
          mul_nonneg (norm_nonneg B) (norm_nonneg x),
          mul_nonneg (norm_nonneg L) (norm_nonneg x),
          mul_nonneg (norm_nonneg M) (norm_nonneg x)]
      have hnn : 0 ≤ (‖C‖ + ‖B‖ + ‖L‖ + ‖M‖) * ‖x‖ := by positivity
      nlinarith [norm_nonneg (mkQuad (WithLp.toLp 2 fun _ : Fin 1 × Fin 1 ↦ C x)
        (WithLp.toLp 2 fun _ : Fin 1 ↦ B x) (WithLp.toLp 2 fun _ : Fin 1 ↦ L x) (M x))])

/-- Pointwise evaluation of `mkQuad11CLM`. -/
@[simp, grind =] theorem mkQuad11CLM_apply
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (C : E →L[ℝ] ℝ)
    (B L : E →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (M : E →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))) (x : E) :
    mkQuad11CLM C B L M x =
      mkQuad (WithLp.toLp 2 fun _ ↦ C x) (WithLp.toLp 2 fun _ ↦ B x)
        (WithLp.toLp 2 fun _ ↦ L x) (M x) := by rfl

/-- Continuous linear slice operator extracting the $j$-th bottom trace
$u \mapsto \partial_t^j u(\cdot, 0) \in \mathcal{W}_2^{r_1}[0, 1]$ from
$\mathcal{W}_2^{(r_1, r_2)}([0, 1]^2)$. -/
def bottomSliceCLM (r₁ r₂ : ℕ) (j : Fin r₂) :
    BivariateTaylorSobolevSpace r₁ r₂ →L[ℝ] TaylorSobolevSpace r₁ 0 1 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ bottomSlice u j
      map_add' := fun _ _ ↦ ext_components (by ext _; simp) (by simp)
      map_smul' := fun _ _ ↦ ext_components (by ext _; simp) (by simp) }
    1 (fun u ↦ by
      rw [one_mul]; change ‖bottomSlice u j‖ ≤ ‖u‖; refine norm_le_of_sq_le ?_
      rw [norm_sq_eq, bivNorm_sq_eq]
      simp only [initJet_bottomSlice, topDeriv_bottomSlice]
      have hc : ∑ i : Fin r₁, u.cornerJet.ofLp (i, j) ^ 2 ≤
          ∑ i : Fin r₁, ∑ y : Fin r₂, u.cornerJet.ofLp (i, y) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          Finset.single_le_sum (f := fun y : Fin r₂ ↦ u.cornerJet.ofLp (i, y) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      have hb := Finset.single_le_sum (f := fun y : Fin r₂ ↦ ‖u.bottomEdge.ofLp y‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      have hl : 0 ≤ ∑ i : Fin r₁, ‖u.leftEdge.ofLp i‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith [sq_nonneg ‖u.mixedDeriv‖])

/-- Pointwise evaluation of `bottomSliceCLM`. -/
@[simp, grind =] theorem bottomSliceCLM_apply (r₁ r₂ : ℕ) (j : Fin r₂)
    (u : BivariateTaylorSobolevSpace r₁ r₂) : bottomSliceCLM r₁ r₂ j u = bottomSlice u j := by rfl

/-- Closed zero-initial-velocity subspace
$\mathcal{W}_{2, \dot{0}}^{(3, 2)}([0, 1]^2) = \{u \in \mathcal{W}_2^{(3, 2)}([0, 1]^2) :
\partial_t u(\cdot, 0) = 0\}$. -/
def bivZeroVelSubmodule32 : Submodule ℝ (BivariateTaylorSobolevSpace 3 2) :=
  LinearMap.ker (bottomSliceCLM 3 2 1).toLinearMap

/-- Explicit characterization of `bivZeroVelSubmodule32` as the kernel of `bottomSliceCLM 3 2 1`. -/
theorem bivZeroVelSubmodule32_def :
    bivZeroVelSubmodule32 = LinearMap.ker (bottomSliceCLM 3 2 1).toLinearMap := by rfl

/-- Membership criterion for `bivZeroVelSubmodule32`. -/
@[simp, grind =] theorem mem_bivZeroVelSubmodule32_iff {u : BivariateTaylorSobolevSpace 3 2} :
    u ∈ bivZeroVelSubmodule32 ↔ bottomSlice u 1 = 0 := by
  simp [bivZeroVelSubmodule32]

/-- Componentwise membership criterion for `bivZeroVelSubmodule32`. -/
theorem mem_bivZeroVelSubmodule32_iff_components {u : BivariateTaylorSobolevSpace 3 2} :
    u ∈ bivZeroVelSubmodule32 ↔
      (∀ i : Fin 3, u.cornerJet.ofLp (i, 1) = 0) ∧ u.bottomEdge.ofLp 1 = 0 := by
  rw [mem_bivZeroVelSubmodule32_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨hc, hb⟩ ↦ ext_components (by ext i; simpa using hc i)
    (by simpa using hb)⟩
  · simpa using congrArg (fun v : TaylorSobolevSpace 3 0 1 ↦ v.initJet.ofLp i) h
  · simpa using congrArg TaylorSobolevSpace.topDeriv h

/-- `bivZeroVelSubmodule32` is closed in $\mathcal{W}_2^{(3, 2)}([0, 1]^2)$. -/
theorem isClosed_bivZeroVelSubmodule32 :
    IsClosed (bivZeroVelSubmodule32 : Set (BivariateTaylorSobolevSpace 3 2)) :=
  isClosed_singleton.preimage (bottomSliceCLM 3 2 1).continuous

/-- Completeness of `bivZeroVelSubmodule32`. -/
instance instCompleteSpaceBivZeroVelSubmodule32 : CompleteSpace bivZeroVelSubmodule32 :=
  isClosed_bivZeroVelSubmodule32.completeSpace_coe

/-- Closed homogeneous Dirichlet and zero-initial-velocity subspace
$\mathcal{W}_{2, \mathrm{Dir}, \dot{0}}^{(3, 2)}([0, 1]^2) =
\mathcal{W}_{2, \mathrm{Dir}}^{(3, 2)} \cap \mathcal{W}_{2, \dot{0}}^{(3, 2)}$. -/
def bivDirichletZeroVelSubmodule32 : Submodule ℝ (BivariateTaylorSobolevSpace 3 2) :=
  bivDirichletSubmodule32 ⊓ bivZeroVelSubmodule32

/-- Explicit definition of `bivDirichletZeroVelSubmodule32`. -/
theorem bivDirichletZeroVelSubmodule32_def :
    bivDirichletZeroVelSubmodule32 = bivDirichletSubmodule32 ⊓ bivZeroVelSubmodule32 := by rfl

/-- Membership criterion for `bivDirichletZeroVelSubmodule32`. -/
@[simp, grind =] theorem mem_bivDirichletZeroVelSubmodule32_iff
    {u : BivariateTaylorSobolevSpace 3 2} :
    u ∈ bivDirichletZeroVelSubmodule32 ↔ u ∈ bivDirichletSubmodule32 ∧ bottomSlice u 1 = 0 := by
  simp [bivDirichletZeroVelSubmodule32]

/-- `bivDirichletZeroVelSubmodule32` is closed in $\mathcal{W}_2^{(3, 2)}([0, 1]^2)$. -/
theorem isClosed_bivDirichletZeroVelSubmodule32 :
    IsClosed (bivDirichletZeroVelSubmodule32 : Set (BivariateTaylorSobolevSpace 3 2)) :=
  isClosed_bivDirichletSubmodule32.inter isClosed_bivZeroVelSubmodule32

/-- Completeness of `bivDirichletZeroVelSubmodule32`. -/
instance instCompleteSpaceBivDirichletZeroVelSubmodule32 :
    CompleteSpace bivDirichletZeroVelSubmodule32 :=
  isClosed_bivDirichletZeroVelSubmodule32.completeSpace_coe

/-- Non-vacuity witness for `bivDirichletZeroVelSubmodule32`: $(\zeta, t) \mapsto \zeta(1-\zeta)t^2$
is nonzero and satisfies both homogeneous Dirichlet conditions and zero initial velocity. -/
instance instNontrivialBivDirichletZeroVelSubmodule32 :
    Nontrivial bivDirichletZeroVelSubmodule32 := by
  have hf : ContDiffOn ℝ 3 (fun ζ : ℝ ↦ ζ * (1 - ζ)) (Icc 0 1) :=
    (contDiff_id.mul (contDiff_const.sub contDiff_id)).contDiffOn
  have hg : ContDiffOn ℝ 2 (fun t : ℝ ↦ t ^ 2) (Icc 0 1) := (contDiff_id.pow 2).contDiffOn
  let f : TaylorSobolevSpace 3 0 1 := ofContDiffOn 3 0 1 (fun ζ ↦ ζ * (1 - ζ)) hf
  let g : TaylorSobolevSpace 2 0 1 := ofContDiffOn 2 0 1 (fun t ↦ t ^ 2) hg
  have hg_vel : g.initJet.ofLp 1 = 0 := by
    rw [initJet_ofContDiffOn]
    change iteratedDerivWithin 1 (fun t : ℝ ↦ t ^ 2) (Icc 0 1) 0 = 0
    rw [iteratedDerivWithin_one,
      (show HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (0 : ℝ)) 0 by
        simpa using hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc zero_lt_one _ (left_mem_Icc.mpr zero_le_one))]
    norm_num
  have hmem : tensorProd f g ∈ bivDirichletZeroVelSubmodule32 := by
    rw [mem_bivDirichletZeroVelSubmodule32_iff]
    refine ⟨tensorProd_mem_bivDirichletSubmodule32 ?_ ?_, ?_⟩
    · rw [mem_dirichletSubmodule3_iff, ofContDiffOn_apply, ofContDiffOn_apply]; norm_num
    · rw [mem_zeroLeftSubmodule2_iff, ofContDiffOn_apply]; norm_num
    · rw [← mem_bivZeroVelSubmodule32_iff, mem_bivZeroVelSubmodule32_iff_components]
      exact ⟨fun i ↦ by simp [hg_vel], by simp [hg_vel]⟩
  refine ⟨⟨tensorProd f g, hmem⟩, 0, fun heq ↦ ?_⟩
  have hval := congrArg (fun v : bivDirichletZeroVelSubmodule32 ↦
    v.val (⟨1 / 2, by norm_num⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩)) heq
  change (tensorProd f g) (⟨1 / 2, by norm_num⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩) =
    (0 : BivariateTaylorSobolevSpace 3 2) _ at hval
  rw [tensorProd_apply, ofContDiffOn_apply, ofContDiffOn_apply] at hval
  have hz : (0 : BivariateTaylorSobolevSpace 3 2)
      (⟨1 / 2, by norm_num⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = 0 := by
    rw [coe_biv_eq_evalBivCLM, map_zero]
  rw [hz] at hval; norm_num at hval

/-- Non-vacuity of `bivZeroVelSubmodule32`. -/
instance instNontrivialBivZeroVelSubmodule32 : Nontrivial bivZeroVelSubmodule32 :=
  let ⟨u, v, huv⟩ := exists_pair_ne bivDirichletZeroVelSubmodule32
  ⟨⟨u.val, u.property.2⟩, ⟨v.val, v.property.2⟩, fun h ↦
    huv (Subtype.ext (congrArg (Subtype.val : bivZeroVelSubmodule32 → _) h))⟩

end ZeroVelSubmodule

end TaylorSobolev
