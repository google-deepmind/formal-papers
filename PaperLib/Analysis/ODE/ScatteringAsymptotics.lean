module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Oscillatory Continuum and Zero-Energy Threshold Asymptotics for 1D Schrödinger Equations

Asymptotic behavior as `x → +∞` for 1D Schrödinger equations on `ℝ` with continuous short-range
potentials `q : ℝ → ℝ`: oscillatory amplitude-and-phase asymptotics (`y(x) - N cos(k x + δ) → 0`
and `y'(x) + k N sin(k x + δ) → 0`) for `k > 0` under `q ∈ L¹([0, ∞))`, and zero-energy threshold
asymptotics (`y'(x) → c₂`, boundedness equivalence `c₂ = 0`, and second-moment affine behavior
`y(x) - c₂ x → c₁`) for `y'' + q y = 0`.

## Main declarations

* `ODE.exists_oscillatory_asymptotics`.
* `ODE.existsUnique_zero_energy_slope`, `ODE.tendsto_div_of_tendsto_deriv_zero_energy`,
  `ODE.bddAbove_abs_iff_tendsto_deriv_zero_energy`,
  `ODE.existsUnique_zero_energy_limit_of_bddAbove`, `ODE.existsUnique_zero_energy_affine`.

## Source correspondence

- Textbooks: E. A. Coddington and N. Levinson, *Theory of Ordinary Differential Equations*,
  McGraw-Hill (1955), Ch. 3, §8; K. Chadan and P. C. Sabatier, *Inverse Problems in Quantum
  Scattering Theory*, 2nd ed., Springer (1989), Ch. I; M. Reed and B. Simon, *Methods of Modern
  Mathematical Physics, Vol. III: Scattering Theory*, Academic Press (1979), §XI.8.

## References

* Mulyanto, Afif Jalu Pradipta, Ardian Nata Atmaja, Bobby Eka Gunara, *Heun Spectrum, Threshold
  Hierarchy, and One-Loop Quantum Mass of the Christ--Lee Kink*, arXiv:2609.27178 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open Real (exp cos sin sqrt)
open scoped ContDiff NNReal Topology intervalIntegral

namespace ODE

private abbrev BCF (X : ℝ) := BoundedContinuousFunction (Ici X) ℝ

/-! ### Internal Propagator, Tail-Integral, and Volterra Helpers -/

private lemma c2Props {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y) :
    Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧ Continuous (deriv y) ∧
      ∀ x, HasDerivAt y (deriv y x) x ∧ HasDerivAt (deriv y) (deriv (deriv y) x) x := by
  have h2 : ContDiff ℝ ((1 : ℕ) + 1) y := hy
  obtain ⟨hd, _, hc1⟩ := contDiff_succ_iff_deriv.mp h2
  obtain ⟨hd', _⟩ := contDiff_one_iff_deriv.mp hc1
  exact ⟨hd, hd', hc1.continuous, fun x ↦ ⟨(hd x).hasDerivAt, (hd' x).hasDerivAt⟩⟩

private def companionCLM (Q : ℝ → ℝ) (x : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) +
    Q x • (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)

private lemma companionCLM_apply (Q : ℝ → ℝ) (x : ℝ) (p : ℝ × ℝ) :
    companionCLM Q x p = (p.2, Q x * p.1) := by ext <;> simp [companionCLM]

private lemma contCLM {Q : ℝ → ℝ} (hQ : Continuous Q) : Continuous (companionCLM Q) :=
  continuous_const.add (hQ.smul continuous_const)

private def ext2 (Q : ℝ → ℝ) (x₀ u₀ v₀ x : ℝ) : ℝ :=
  (TauCeti.linearPropagator (companionCLM Q) x x₀ (u₀, v₀)).1

private def ext2' (Q : ℝ → ℝ) (x₀ u₀ v₀ x : ℝ) : ℝ :=
  (TauCeti.linearPropagator (companionCLM Q) x x₀ (u₀, v₀)).2

private lemma hasDerivAt_ext2 {Q : ℝ → ℝ} (hQ : Continuous Q) (x₀ u₀ v₀ x : ℝ) :
    HasDerivAt (ext2 Q x₀ u₀ v₀) (ext2' Q x₀ u₀ v₀ x) x ∧
      HasDerivAt (ext2' Q x₀ u₀ v₀) (Q x * ext2 Q x₀ u₀ v₀ x) x := by
  have hW := TauCeti.hasDerivAt_linearPropagator_apply (contCLM hQ) x₀ (u₀, v₀) x
  rw [companionCLM_apply] at hW
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hW,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hW⟩

private lemma deriv_ext2 {Q : ℝ → ℝ} (hQ : Continuous Q) (x₀ u₀ v₀ : ℝ) :
    deriv (ext2 Q x₀ u₀ v₀) = ext2' Q x₀ u₀ v₀ :=
  funext fun x ↦ (hasDerivAt_ext2 hQ x₀ u₀ v₀ x).1.deriv

private lemma deriv_deriv_ext2 {Q : ℝ → ℝ} (hQ : Continuous Q) (x₀ u₀ v₀ x : ℝ) :
    deriv (deriv (ext2 Q x₀ u₀ v₀)) x = Q x * ext2 Q x₀ u₀ v₀ x := by
  rw [deriv_ext2 hQ]; exact (hasDerivAt_ext2 hQ x₀ u₀ v₀ x).2.deriv

private lemma contDiff_ext2 {Q : ℝ → ℝ} (hQ : Continuous Q) (x₀ u₀ v₀ : ℝ) :
    ContDiff ℝ 2 (ext2 Q x₀ u₀ v₀) := by
  have hy : Differentiable ℝ (ext2 Q x₀ u₀ v₀) :=
    fun x ↦ (hasDerivAt_ext2 hQ x₀ u₀ v₀ x).1.differentiableAt
  have hy' : Differentiable ℝ (ext2' Q x₀ u₀ v₀) :=
    fun x ↦ (hasDerivAt_ext2 hQ x₀ u₀ v₀ x).2.differentiableAt
  have hc1 : ContDiff ℝ 1 (ext2' Q x₀ u₀ v₀) := contDiff_one_iff_deriv.mpr ⟨hy', by
    rw [show deriv (ext2' Q x₀ u₀ v₀) = fun x ↦ Q x * ext2 Q x₀ u₀ v₀ x from
      funext fun x ↦ (hasDerivAt_ext2 hQ x₀ u₀ v₀ x).2.deriv]; exact hQ.mul hy.continuous⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hy, by simp, by rwa [deriv_ext2 hQ]⟩

private lemma eq_ext2_of_global {Q y : ℝ → ℝ} (hQ : Continuous Q) (hy : ContDiff ℝ 2 y)
    (hode : ∀ x, deriv (deriv y) x = Q x * y x) (x₀ x : ℝ) :
    y x = ext2 Q x₀ (y x₀) (deriv y x₀) x ∧ deriv y x = ext2' Q x₀ (y x₀) (deriv y x₀) x := by
  obtain ⟨_, _, _, hd⟩ := c2Props hy
  have hpair : ∀ t, HasDerivAt (fun s ↦ (y s, deriv y s))
      (companionCLM Q t (y t, deriv y t)) t := fun t ↦ by
    rw [companionCLM_apply, ← hode t]; exact (hd t).1.prodMk (hd t).2
  have heq := TauCeti.eq_linearPropagator_apply (contCLM hQ) hpair x x₀
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

private lemma eqOn_Ici_ext2 {Q u u' : ℝ → ℝ} {x₀ : ℝ} (hQ : Continuous Q)
    (hu : ∀ x ∈ Ici x₀, HasDerivWithinAt u (u' x) (Ici x₀) x)
    (hu' : ∀ x ∈ Ici x₀, HasDerivWithinAt u' (Q x * u x) (Ici x₀) x) :
    ∀ x ≥ x₀, u x = ext2 Q x₀ (u x₀) (u' x₀) x ∧ u' x = deriv (ext2 Q x₀ (u x₀) (u' x₀)) x := by
  intro x hx
  let y := ext2 Q x₀ (u x₀) (u' x₀); let y' := ext2' Q x₀ (u x₀) (u' x₀)
  let Z : ℝ → ℝ × ℝ := fun t ↦ (u t - y t, u' t - y' t)
  obtain ⟨K, hK⟩ :=
    (isCompact_Icc (a := x₀) (b := x)).exists_bound_of_continuousOn (contCLM hQ).continuousOn
  have hZderiv : ∀ t ∈ Icc x₀ x, HasDerivWithinAt Z (companionCLM Q t (Z t)) (Icc x₀ x) t :=
    fun t ht ↦ by
      obtain ⟨hy1, hy2⟩ := hasDerivAt_ext2 hQ x₀ (u x₀) (u' x₀) t
      exact (((hu t ht.1).mono Icc_subset_Ici_self).sub (hy1.hasDerivWithinAt (s := Icc x₀ x))
        |>.prodMk (((hu' t ht.1).mono Icc_subset_Ici_self).sub
        (hy2.hasDerivWithinAt (s := Icc x₀ x)))).congr_deriv
        (by simp [Z, y, y', companionCLM_apply]; ring)
  have hZ0 : Z x₀ = 0 := by
    simp [Z, y, y', ext2, ext2', TauCeti.linearPropagator_self (contCLM hQ) x₀]
  have hzero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hZderiv
    (fun t ht ↦ (companionCLM Q t).le_opNorm (Z t) |>.trans
      (mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg _)))
    (left_mem_Icc.mpr hx) hZ0 x (right_mem_Icc.mpr hx)
  rw [deriv_ext2 hQ]
  exact ⟨sub_eq_zero.mp (congrArg Prod.fst hzero), sub_eq_zero.mp (congrArg Prod.snd hzero)⟩

private lemma setInt_mono {f : ℝ → ℝ} {s t : Set ℝ} (ht : MeasurableSet t) (hst : s ⊆ t)
    (hf : IntegrableOn f t) (h0 : ∀ x ∈ t, 0 ≤ f x) : ∫ x in s, f x ≤ ∫ x in t, f x :=
  setIntegral_mono_set hf (by filter_upwards [ae_restrict_mem ht] with x hx; exact h0 x hx)
    (Eventually.of_forall hst)

private lemma intOn_Ici {f g : ℝ → ℝ} {X : ℝ} (hf : Continuous f) (hg : IntegrableOn g (Ici X))
    (hle : ∀ t ≥ X, |f t| ≤ g t) : IntegrableOn f (Ici X) := by
  refine hg.mono' (hf.aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  simpa only [Real.norm_eq_abs] using hle t ht

private lemma abs_setInt_Ici_mul_le {f g : ℝ → ℝ} {x C : ℝ} (_ : 0 ≤ C) (hf : Continuous f)
    (hg : IntegrableOn g (Ici x)) (hle : ∀ t ≥ x, |f t| ≤ C * g t) :
    |∫ t in Ici x, f t| ≤ C * ∫ t in Ici x, g t := by
  have h := abs_integral_le_integral_abs.trans
    (integral_mono_ae (intOn_Ici hf (hg.const_mul C) hle).abs (hg.const_mul C) (by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht; exact hle t ht))
  rwa [integral_const_mul] at h

private lemma setInt_Ici_eq_sub {f : ℝ → ℝ} {X x : ℝ} (hf : IntegrableOn f (Ici X))
    (hx : X ≤ x) : ∫ t in Ici x, f t = (∫ t in Ici X, f t) - ∫ t in X..x, f t := by
  have h1 : (∫ t in Ico X x, f t) + ∫ t in Ici x, f t = ∫ t in Ici X, f t := by
    rw [← setIntegral_union (disjoint_left.mpr fun _ (h1 : _ ∈ Ico X x) h2 ↦ not_lt_of_ge h2 h1.2)
      measurableSet_Ici (hf.mono_set Ico_subset_Ici_self)
      (hf.mono_set (Ici_subset_Ici.mpr hx)), Ico_union_Ici_eq_Ici hx]
  rw [intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo,
    ← integral_Ico_eq_integral_Ioo]; linarith

private lemma hdw_setInt_Ici {f : ℝ → ℝ} {X : ℝ} (hf_cont : Continuous f)
    (hf_int : IntegrableOn f (Ici X)) {x : ℝ} (hx : x ∈ Ici X) :
    HasDerivWithinAt (fun s ↦ ∫ t in Ici s, f t) (-f x) (Ici X) x :=
  (show HasDerivAt (fun s ↦ (∫ t in Ici X, f t) - ∫ t in X..s, f t) (-f x) x from by
    simpa using (hf_cont.integral_hasStrictDerivAt X x).hasDerivAt.const_sub _
  ).hasDerivWithinAt.congr (fun s hs ↦ setInt_Ici_eq_sub hf_int hs) (setInt_Ici_eq_sub hf_int hx)

private lemma intInt_tendsto_Ici {f : ℝ → ℝ} (a : ℝ) (hfi : IntegrableOn f (Ici a)) :
    Tendsto (fun x ↦ ∫ t in a..x, f t) atTop (𝓝 (∫ t in Ici a, f t)) := by
  rw [integral_Ici_eq_integral_Ioi]
  exact intervalIntegral_tendsto_integral_Ioi a (hfi.mono_set Ioi_subset_Ici_self) tendsto_id

private lemma exists_nat_tail_le {w : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∫ t in Ici (N : ℝ), w t ≤ ε := by
  obtain ⟨N, hN⟩ := (((tendsto_order.mp
    (tendsto_integral_Ici_zero (f := w) tendsto_natCast_atTop_atTop)).2 ε hε)).exists
  exact ⟨N, hN.le⟩

private def extZ {X : ℝ} (z : BCF X) (t : ℝ) : ℝ := z ⟨max t X, le_max_right t X⟩

private lemma continuous_extZ {X : ℝ} (z : BCF X) : Continuous (extZ z) :=
  z.continuous.comp ((continuous_id.max continuous_const).subtype_mk _)

private lemma abs_extZ_le {X : ℝ} (z : BCF X) (t : ℝ) : |extZ z t| ≤ ‖z‖ := z.norm_coe_le_norm _

private lemma abs_extZ_sub_le {X : ℝ} (z₁ z₂ : BCF X) (t : ℝ) :
    |extZ z₁ t - extZ z₂ t| ≤ dist z₁ z₂ := by
  simpa only [Real.dist_eq, extZ] using
    BoundedContinuousFunction.dist_coe_le_dist (f := z₁) (g := z₂) ⟨max t X, le_max_right t X⟩

private lemma extZ_of_ge {X : ℝ} (z : BCF X) {t : ℝ} (ht : X ≤ t) : extZ z t = z ⟨t, ht⟩ := by
  simp [extZ, max_eq_left ht]

private lemma intOn_mul_extZ {X : ℝ} {b : ℝ → ℝ} (hb : Continuous b)
    (hb_int : IntegrableOn b (Ici X)) (z : BCF X) :
    IntegrableOn (fun t ↦ b t * extZ z t) (Ici X) :=
  intOn_Ici (hb.mul (continuous_extZ z)) (hb_int.abs.const_mul ‖z‖) fun t _ ↦ by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (abs_extZ_le z t) (abs_nonneg _)

private def sepVOp {X : ℝ} {a₁ a₂ b₁ b₂ w : ℝ → ℝ} (ha₁ : Continuous a₁) (ha₂ : Continuous a₂)
    (hb₁ : Continuous b₁) (hb₂ : Continuous b₂) (hb₁_int : IntegrableOn b₁ (Ici X))
    (hb₂_int : IntegrableOn b₂ (Ici X)) (hw_int : IntegrableOn w (Ici X))
    (hw_nn : ∀ t ≥ X, 0 ≤ w t) (hK : ∀ x ≥ X, ∀ t ≥ x, |a₁ x * b₁ t + a₂ x * b₂ t| ≤ w t)
    (z : BCF X) : BCF X :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : Ici X ↦ 1 - ∫ t in Ici x.val, (a₁ x.val * b₁ t + a₂ x.val * b₂ t) * extZ z t)
    (by
      have hi1 := intOn_mul_extZ hb₁ hb₁_int z; have hi2 := intOn_mul_extZ hb₂ hb₂_int z
      rw [show (fun x : Ici X ↦
            1 - ∫ t in Ici x.val, (a₁ x.val * b₁ t + a₂ x.val * b₂ t) * extZ z t) =
          fun x : Ici X ↦ 1 - a₁ x.val * ((∫ t in Ici X, b₁ t * extZ z t) -
            ∫ t in X..x.val, b₁ t * extZ z t) - a₂ x.val * ((∫ t in Ici X, b₂ t * extZ z t) -
            ∫ t in X..x.val, b₂ t * extZ z t) by
        ext x; have hsub : Ici x.val ⊆ Ici X := Ici_subset_Ici.mpr x.property
        rw [show (fun t ↦ (a₁ x.val * b₁ t + a₂ x.val * b₂ t) * extZ z t) = fun t ↦
            a₁ x.val * (b₁ t * extZ z t) + a₂ x.val * (b₂ t * extZ z t) by ext; ring,
          integral_add ((hi1.mono_set hsub).const_mul _) ((hi2.mono_set hsub).const_mul _),
          integral_const_mul, integral_const_mul, setInt_Ici_eq_sub hi1 x.property,
          setInt_Ici_eq_sub hi2 x.property]; ring]
      have hc1 := intervalIntegral.continuous_primitive (μ := volume)
        (fun p q ↦ (hb₁.mul (continuous_extZ z)).intervalIntegrable p q) X
      have hc2 := intervalIntegral.continuous_primitive (μ := volume)
        (fun p q ↦ (hb₂.mul (continuous_extZ z)).intervalIntegrable p q) X
      fun_prop)
    (1 + ‖z‖ * ∫ t in Ici X, w t)
    (fun x ↦ by
      have hsub : Ici x.val ⊆ Ici X := Ici_subset_Ici.mpr x.property; rw [Real.norm_eq_abs]
      have hbd := abs_setInt_Ici_mul_le (norm_nonneg z)
        (f := fun t ↦ (a₁ x.val * b₁ t + a₂ x.val * b₂ t) * extZ z t)
        (((hb₁.const_mul _).add (hb₂.const_mul _)).mul (continuous_extZ z))
        (hw_int.mono_set hsub) fun t ht ↦ by
          rw [abs_mul, mul_comm]
          exact mul_le_mul (abs_extZ_le z t) (hK x.val x.property t ht) (abs_nonneg _)
              (norm_nonneg z)
      have hmono := mul_le_mul_of_nonneg_left
        (setInt_mono measurableSet_Ici hsub hw_int hw_nn) (norm_nonneg z)
      linarith [abs_sub (1 : ℝ) (∫ t in Ici x.val, (a₁ x.val * b₁ t + a₂ x.val * b₂ t) * extZ z t),
        abs_one (α := ℝ)])

private lemma sepVOp_apply {X : ℝ} {a₁ a₂ b₁ b₂ w : ℝ → ℝ} (ha₁ : Continuous a₁)
    (ha₂ : Continuous a₂) (hb₁ : Continuous b₁) (hb₂ : Continuous b₂)
    (hb₁_int : IntegrableOn b₁ (Ici X)) (hb₂_int : IntegrableOn b₂ (Ici X))
    (hw_int : IntegrableOn w (Ici X)) (hw_nn : ∀ t ≥ X, 0 ≤ w t)
    (hK : ∀ x ≥ X, ∀ t ≥ x, |a₁ x * b₁ t + a₂ x * b₂ t| ≤ w t) (z : BCF X) (x : Ici X) :
    sepVOp ha₁ ha₂ hb₁ hb₂ hb₁_int hb₂_int hw_int hw_nn hK z x =
      1 - ∫ t in Ici x.val, (a₁ x.val * b₁ t + a₂ x.val * b₂ t) * extZ z t := rfl

private lemma cw_sepVOp {X : ℝ} {a₁ a₂ b₁ b₂ w : ℝ → ℝ} (ha₁ : Continuous a₁)
    (ha₂ : Continuous a₂) (hb₁ : Continuous b₁) (hb₂ : Continuous b₂)
    (hb₁_int : IntegrableOn b₁ (Ici X)) (hb₂_int : IntegrableOn b₂ (Ici X))
    (hw_int : IntegrableOn w (Ici X)) (hw_nn : ∀ t ≥ X, 0 ≤ w t)
    (hK : ∀ x ≥ X, ∀ t ≥ x, |a₁ x * b₁ t + a₂ x * b₂ t| ≤ w t)
    (htail : ∫ t in Ici X, w t ≤ 1 / 2) :
    ContractingWith (1 / 2 : ℝ≥0) (sepVOp ha₁ ha₂ hb₁ hb₂ hb₁_int hb₂_int hw_int hw_nn hK) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun x ↦ ?_
  have hsub : Ici x.val ⊆ Ici X := Ici_subset_Ici.mpr x.property
  have hi : ∀ z : BCF X,
      IntegrableOn (fun t ↦ (a₁ x.val * b₁ t + a₂ x.val * b₂ t) * extZ z t) (Ici x.val) := fun z ↦
    intOn_Ici (((hb₁.const_mul _).add (hb₂.const_mul _)).mul (continuous_extZ z))
      ((hw_int.mono_set hsub).const_mul ‖z‖) fun t ht ↦ by
        rw [abs_mul, mul_comm]
        exact mul_le_mul (abs_extZ_le z t) (hK x.val x.property t ht) (abs_nonneg _) (norm_nonneg z)
  rw [sepVOp_apply, sepVOp_apply, Real.dist_eq,
    show (1 - ∫ t in Ici x.val, (a₁ x.val * b₁ t + a₂ x.val * b₂ t) * extZ z₁ t) -
        (1 - ∫ t in Ici x.val, (a₁ x.val * b₁ t + a₂ x.val * b₂ t) * extZ z₂ t) =
        -(∫ t in Ici x.val, (a₁ x.val * b₁ t + a₂ x.val * b₂ t) * (extZ z₁ t - extZ z₂ t)) by
      rw [show (1 - ∫ t in Ici x.val, (a₁ x.val * b₁ t + a₂ x.val * b₂ t) * extZ z₁ t) -
          (1 - ∫ t in Ici x.val, (a₁ x.val * b₁ t + a₂ x.val * b₂ t) * extZ z₂ t) =
          -((∫ t in Ici x.val, (a₁ x.val * b₁ t + a₂ x.val * b₂ t) * extZ z₁ t) -
            ∫ t in Ici x.val, (a₁ x.val * b₁ t + a₂ x.val * b₂ t) * extZ z₂ t) by ring,
        ← integral_sub (hi z₁) (hi z₂)]
      congr 1; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring), abs_neg]
  have hbd := abs_setInt_Ici_mul_le dist_nonneg
    (f := fun t ↦ (a₁ x.val * b₁ t + a₂ x.val * b₂ t) * (extZ z₁ t - extZ z₂ t))
    (((hb₁.const_mul _).add (hb₂.const_mul _)).mul
      ((continuous_extZ z₁).sub (continuous_extZ z₂)))
    (hw_int.mono_set hsub) fun t ht ↦ by
      rw [abs_mul, mul_comm]
      exact mul_le_mul (abs_extZ_sub_le z₁ z₂ t) (hK x.val x.property t ht)
          (abs_nonneg _) dist_nonneg
  nlinarith [(setInt_mono measurableSet_Ici hsub hw_int hw_nn).trans htail,
    dist_nonneg (x := z₁) (y := z₂)]

private def bcfTendsto {X : ℝ} {f : ℝ → ℝ} {L : ℝ} (hf : Continuous f)
    (hlim : Tendsto f atTop (𝓝 L)) : BCF X := by
  have hbd : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ≥ X, |f x| ≤ B := by
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
      (((tendsto_order.mp hlim).2 (|L| + 1) (by linarith [le_abs_self L])).and
        ((tendsto_order.mp hlim).1 (-(|L| + 1)) (by linarith [neg_abs_le L])))
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := X) (b := max R₀ X)).exists_bound_of_continuousOn
      hf.continuousOn
    refine ⟨max (max M₀ (|L| + 1)) 0, le_max_right _ 0, fun t ht ↦ ?_⟩
    by_cases htR : t ≤ max R₀ X
    · exact (by simpa [Real.norm_eq_abs] using hM₀ t ⟨ht, htR⟩ : |f t| ≤ M₀).trans
        ((le_max_left _ _).trans (le_max_left _ 0))
    · push Not at htR
      obtain ⟨h1, h2⟩ := hR₀ t ((le_max_left R₀ X).trans htR.le)
      exact (abs_le.mpr ⟨h2.le, h1.le⟩).trans ((le_max_right _ _).trans (le_max_left _ 0))
  exact BoundedContinuousFunction.ofNormedAddCommGroup (fun x : Ici X ↦ f x.val)
    (hf.comp continuous_subtypeVal) (Classical.choose hbd) fun x ↦ by
      rw [Real.norm_eq_abs]; exact (Classical.choose_spec hbd).2 x.val x.property

/-! ### 1. Oscillatory Continuum Asymptotics (`k > 0`) -/

/-- Oscillatory scattering asymptotics for nontrivial solutions of `y'' + (k^2 + q) y = 0` with
`k > 0` and `q ∈ C(ℝ) ∩ L¹([0, ∞))`: there exist amplitude `N > 0` and phase shift `δ ∈ ℝ` such
that `y(x) - N cos(k x + δ) → 0` and `y'(x) + k N sin(k x + δ) → 0` as `x → +∞`. -/
theorem exists_oscillatory_asymptotics {k : ℝ} {q y : ℝ → ℝ} (hk : 0 < k)
    (hq_cont : Continuous q) (hq_int : IntegrableOn q (Ici 0)) (hy : ContDiff ℝ 2 y)
    (hode : ∀ x, deriv (deriv y) x + (k ^ 2 + q x) * y x = 0)
    (hne : ∃ x₀, y x₀ ≠ 0 ∨ deriv y x₀ ≠ 0) :
    ∃ N > 0, ∃ δ : ℝ, Tendsto (fun x ↦ y x - N * cos (k * x + δ)) atTop (𝓝 0) ∧
      Tendsto (fun x ↦ deriv y x + k * N * sin (k * x + δ)) atTop (𝓝 0) := by
  obtain ⟨_, _, _, hdy⟩ := c2Props hy
  have hode_eq : ∀ x, deriv (deriv y) x = (-(k ^ 2 + q x)) * y x := fun x ↦ by linarith [hode x]
  let E := fun x ↦ y x ^ 2 + (deriv y x / k) ^ 2
  have hE0_pos : 0 < E 0 := by
    by_contra hle; push Not at hle
    have hy0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (deriv y 0 / k)]
    have hy'0 : deriv y 0 = 0 := (div_eq_zero_iff.mp
      (by nlinarith [sq_nonneg (y 0), sq_nonneg (deriv y 0 / k)])).resolve_right hk.ne'
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨h1, h2⟩ := eq_ext2_of_global (continuous_const.add hq_cont).neg hy hode_eq 0 x₀
    rw [hy0, hy'0, ext2, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero] at h1
    rw [hy0, hy'0, ext2', show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero] at h2
    exact hx₀.elim (fun h ↦ h h1) (fun h ↦ h h2)
  let E' := fun x ↦ -(2 * q x / k) * y x * (deriv y x / k)
  have hE_deriv : ∀ x, HasDerivAt E (E' x) x := fun x ↦ by
    refine (((hdy x).1.pow 2).add (((hdy x).2.div_const k).pow 2)).congr_deriv ?_
    rw [hode_eq x]; dsimp [E']; field_simp [hk.ne']; ring
  let w := fun t ↦ |q t| / k; have hw_cont : Continuous w := hq_cont.abs.div_const k
  have hw_int : IntegrableOn w (Ici 0) := hq_int.abs.div_const k
  have hE'_abs : ∀ t, |E' t| ≤ w t * E t := fun t ↦ by
    have h2ab : 2 * (|y t| * |deriv y t / k|) ≤ E t := by
      simpa only [mul_assoc, sq_abs] using two_mul_le_add_sq |y t| |deriv y t / k|
    calc |E' t| = w t * (2 * (|y t| * |deriv y t / k|)) := by
          dsimp [E', w]; rw [abs_mul, abs_mul, abs_neg, abs_div, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hk]; ring
      _ ≤ w t * E t := mul_le_mul_of_nonneg_left h2ab (by dsimp [w]; positivity)
  have hE_cont : Continuous E := by have := hy.continuous; fun_prop
  let Q_tot := ∫ t in Ici (0 : ℝ), w t
  have hE_bounds : ∀ x ≥ 0, E 0 * exp (-Q_tot) ≤ E x ∧ E x ≤ E 0 * exp Q_tot := fun x hx ↦ by
    have hint_le : ∫ t in (0 : ℝ)..x, w t ≤ Q_tot := by
      rw [intervalIntegral.integral_of_le hx]
      exact setInt_mono measurableSet_Ici (fun _ ht ↦ ht.1.le) hw_int fun _ _ ↦ by
        dsimp [w]; positivity
    have hup := TauCeti.le_mul_exp_integral_of_deriv_le_mul hx hE_cont.continuousOn
      hw_cont.continuousOn (hw_cont.intervalIntegrable 0 x) (fun t _ ↦ hE_deriv t)
      fun t _ ↦ (le_abs_self _).trans (hE'_abs t)
    have hlow := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg hx hE_cont.continuousOn
      hw_cont.continuousOn (hw_cont.intervalIntegrable 0 x) (fun t _ ↦ hE_deriv t)
      fun t _ ↦ by linarith [neg_abs_le (E' t), hE'_abs t]
    exact ⟨(mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hint_le)) hE0_pos.le
      ).trans hlow,
      hup.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le) hE0_pos.le)⟩
  let M_y := sqrt (E 0 * exp Q_tot)
  have hy_bd : ∀ t ≥ 0, |y t| ≤ M_y := fun t ht ↦ by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [(hE_bounds t ht).2, sq_nonneg (deriv y t / k)])
  let c₁ := fun x ↦ y x * cos (k * x) - (deriv y x / k) * sin (k * x)
  let c₂ := fun x ↦ y x * sin (k * x) + (deriv y x / k) * cos (k * x)
  let c₁' := fun x ↦ (q x / k) * y x * sin (k * x)
  let c₂' := fun x ↦ -(q x / k) * y x * cos (k * x)
  have hsin_d : ∀ x, HasDerivAt (fun s ↦ sin (k * s)) (k * cos (k * x)) x := fun x ↦
    (((hasDerivAt_id' x).const_mul k).sin).congr_deriv (by ring)
  have hcos_d : ∀ x, HasDerivAt (fun s ↦ cos (k * s)) (-k * sin (k * x)) x := fun x ↦
    (((hasDerivAt_id' x).const_mul k).cos).congr_deriv (by ring)
  have hc₁_d : ∀ x, HasDerivAt c₁ (c₁' x) x := fun x ↦ by
    refine (((hdy x).1.mul (hcos_d x)).sub (((hdy x).2.div_const k).mul (hsin_d x))).congr_deriv
      ?_
    rw [hode_eq x]; dsimp [c₁']; field_simp [hk.ne']; ring
  have hc₂_d : ∀ x, HasDerivAt c₂ (c₂' x) x := fun x ↦ by
    refine (((hdy x).1.mul (hsin_d x)).add (((hdy x).2.div_const k).mul (hcos_d x))).congr_deriv
      ?_
    rw [hode_eq x]; dsimp [c₂']; field_simp [hk.ne']; ring
  have hc₁'_cont : Continuous c₁' := by have := hy.continuous; fun_prop
  have hc₂'_cont : Continuous c₂' := by have := hy.continuous; fun_prop
  have hc₁'_int : IntegrableOn c₁' (Ici 0) :=
    intOn_Ici hc₁'_cont (hw_int.const_mul M_y) fun t ht ↦ by
      dsimp [c₁', w]; rw [abs_mul, abs_mul, abs_div, abs_of_pos hk]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hy_bd t ht) (by positivity))
        (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hc₂'_int : IntegrableOn c₂' (Ici 0) :=
    intOn_Ici hc₂'_cont (hw_int.const_mul M_y) fun t ht ↦ by
      dsimp [c₂', w]; rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos hk]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hy_bd t ht) (by positivity))
        (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  let A₁ := c₁ 0 + ∫ t in Ici 0, c₁' t; let A₂ := c₂ 0 + ∫ t in Ici 0, c₂' t
  have hc₁_lim : Tendsto c₁ atTop (𝓝 A₁) := by
    rw [show c₁ = fun x ↦ c₁ 0 + ∫ t in (0 : ℝ)..x, c₁' t from funext fun x ↦ by
      linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hc₁_d t)
        (hc₁'_cont.intervalIntegrable 0 x)]]
    exact (intInt_tendsto_Ici 0 hc₁'_int).const_add (c₁ 0)
  have hc₂_lim : Tendsto c₂ atTop (𝓝 A₂) := by
    rw [show c₂ = fun x ↦ c₂ 0 + ∫ t in (0 : ℝ)..x, c₂' t from funext fun x ↦ by
      linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hc₂_d t)
        (hc₂'_cont.intervalIntegrable 0 x)]]
    exact (intInt_tendsto_Ici 0 hc₂'_int).const_add (c₂ 0)
  have hA_sq_pos : 0 < A₁ ^ 2 + A₂ ^ 2 := by
    have hE_eq : ∀ x, c₁ x ^ 2 + c₂ x ^ 2 = E x := fun x ↦ by
      dsimp [c₁, c₂, E]
      linear_combination (y x ^ 2 + (deriv y x / k) ^ 2) * Real.cos_sq_add_sin_sq (k * x)
    have hlim_sq : Tendsto E atTop (𝓝 (A₁ ^ 2 + A₂ ^ 2)) := by
      rw [← funext hE_eq]; exact (hc₁_lim.pow 2).add (hc₂_lim.pow 2)
    have hge : E 0 * exp (-Q_tot) ≤ A₁ ^ 2 + A₂ ^ 2 :=
      ge_of_tendsto hlim_sq (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; exact
        (hE_bounds x hx).1)
    exact lt_of_lt_of_le (by positivity) hge
  let z : ℂ := ⟨A₁, -A₂⟩
  have hz_ne : z ≠ 0 := fun hz ↦ by
    have h1 : A₁ = 0 := congrArg Complex.re hz
    have h2 : -A₂ = 0 := congrArg Complex.im hz; nlinarith
  let N := ‖z‖; have hN_pos : 0 < N := norm_pos_iff.mpr hz_ne; let δ := Complex.arg z
  have hcos_δ : N * cos δ = A₁ := by rw [Complex.cos_arg hz_ne, mul_div_cancel₀ _ hN_pos.ne']
  have hsin_δ : N * sin δ = -A₂ := by rw [Complex.sin_arg z, mul_div_cancel₀ _ hN_pos.ne']
  have htrig_zero : ∀ {u : ℝ → ℝ} (_ : Tendsto u atTop (𝓝 0)) {g : ℝ → ℝ}
      (_ : ∀ x, |g x| ≤ 1), Tendsto (fun x ↦ u x * g x) atTop (𝓝 0) := fun {u} hu {g} hg ↦ by
    refine squeeze_zero_norm' (Eventually.of_forall fun x ↦ ?_) (by simpa using hu.abs)
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hg x)
  have hd₁ : Tendsto (fun x ↦ c₁ x - A₁) atTop (𝓝 0) := tendsto_sub_nhds_zero_iff.mpr hc₁_lim
  have hd₂ : Tendsto (fun x ↦ c₂ x - A₂) atTop (𝓝 0) := tendsto_sub_nhds_zero_iff.mpr hc₂_lim
  refine ⟨N, hN_pos, δ, ?_, ?_⟩
  · have hsum : Tendsto (fun x ↦ (c₁ x - A₁) * cos (k * x) +
        (c₂ x - A₂) * sin (k * x)) atTop (𝓝 0) := by
      simpa using (htrig_zero hd₁ fun x ↦ Real.abs_cos_le_one _).add
        (htrig_zero hd₂ fun x ↦ Real.abs_sin_le_one _)
    refine hsum.congr' (Eventually.of_forall fun x ↦ ?_); dsimp only [c₁, c₂]; rw [Real.cos_add]
    linear_combination y x * Real.cos_sq_add_sin_sq (k * x) +
      cos (k * x) * hcos_δ - sin (k * x) * hsin_δ
  · have hsum : Tendsto (fun x ↦ k * (-((c₁ x - A₁) * sin (k * x)) +
        (c₂ x - A₂) * cos (k * x))) atTop (𝓝 0) := by
      simpa using ((htrig_zero hd₁ fun x ↦ Real.abs_sin_le_one _).neg.add
        (htrig_zero hd₂ fun x ↦ Real.abs_cos_le_one _)).const_mul k
    refine hsum.congr' (Eventually.of_forall fun x ↦ ?_); dsimp only [c₁, c₂]; rw [Real.sin_add]
    have hk_div : k * (deriv y x / k) = deriv y x := mul_div_cancel₀ _ hk.ne'
    linear_combination deriv y x * Real.cos_sq_add_sin_sq (k * x) +
      (sin (k * x) ^ 2 + cos (k * x) ^ 2) * hk_div -
      k * sin (k * x) * hcos_δ - k * cos (k * x) * hsin_δ

/-! ### 2. Zero-Energy Threshold Asymptotics (`y'' + q y = 0`) -/

private lemma zeroE_growth {q y : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_mom : IntegrableOn (fun x ↦ (1 + x) * |q x|) (Ici 0)) (hy : ContDiff ℝ 2 y)
    (hode : ∀ x, deriv (deriv y) x + q x * y x = 0) :
    ∃ M ≥ 0, (∀ x ≥ 0, |y x| ≤ M * (1 + x)) ∧ IntegrableOn (fun t ↦ q t * y t) (Ici 0) ∧
      ∀ x ≥ 0, deriv y x - (deriv y 0 - ∫ t in Ici 0, q t * y t) = ∫ t in Ici x, q t * y t := by
  obtain ⟨_, _, hy'_cont, hdy⟩ := c2Props hy
  have hode_eq : ∀ t, deriv (deriv y) t = -q t * y t := fun t ↦ by linarith [hode t]
  have hqy_abs_cont : Continuous fun r ↦ |q r * y r| := (hq_cont.mul hy.continuous).abs
  let U := fun x ↦ |y 0| + |deriv y 0| + ∫ r in (0 : ℝ)..x, |q r * y r|
  have hU_d : ∀ x, HasDerivAt U |q x * y x| x := fun x ↦
    (hqy_abs_cont.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add _
  have hU_cont : Continuous U := continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b ↦ hqy_abs_cont.intervalIntegrable a b) 0)
  have hy_le_U : ∀ x ≥ 0, |y x| ≤ (1 + x) * U x := fun x hx ↦ by
    have hU_nn : 0 ≤ ∫ r in (0 : ℝ)..x, |q r * y r| :=
      intervalIntegral.integral_nonneg hx fun _ _ ↦ abs_nonneg _
    have hy'_le : ∀ s ∈ Icc (0 : ℝ) x, |deriv y s| ≤ U x := fun s hs ↦ by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := deriv y)
        (f' := fun r ↦ -q r * y r) (fun r _ ↦ by rw [← hode_eq r]; exact (hdy r).2)
        ((hq_cont.neg.mul hy.continuous).intervalIntegrable 0 s)
      have hint_s : |∫ r in (0 : ℝ)..s, (-q r * y r)| ≤ ∫ r in (0 : ℝ)..x, |q r * y r| := by
        refine (intervalIntegral.norm_integral_le_integral_norm
          (f := fun r ↦ -q r * y r) hs.1).trans ?_
        rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hx]
        simpa only [Real.norm_eq_abs, neg_mul, abs_neg] using setInt_mono
          measurableSet_Ioc (Ioc_subset_Ioc_right hs.2) hqy_abs_cont.integrableOn_Ioc
          fun _ _ ↦ abs_nonneg _
      rw [show deriv y s = deriv y 0 + ∫ r in (0 : ℝ)..s, (-q r * y r) by linarith]
      linarith [abs_add_le (deriv y 0) (∫ r in (0 : ℝ)..s, (-q r * y r)), abs_nonneg (y 0)]
    have hy_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (hdy s).1)
      (hy'_cont.intervalIntegrable 0 x)
    have hint_y' : |∫ s in (0 : ℝ)..x, deriv y s| ≤ x * U x := by
      simpa [intervalIntegral.integral_const, smul_eq_mul] using
        (intervalIntegral.norm_integral_le_integral_norm hx).trans
          (intervalIntegral.integral_mono_on hx (hy'_cont.norm.intervalIntegrable 0 x)
            (intervalIntegrable_const (μ := volume)) fun s hs ↦ by
              simpa only [Real.norm_eq_abs] using hy'_le s hs)
    rw [show y x = y 0 + ∫ s in (0 : ℝ)..x, deriv y s by linarith]
    nlinarith [abs_add_le (y 0) (∫ s in (0 : ℝ)..x, deriv y s), abs_nonneg (deriv y 0)]
  let w := fun t ↦ (1 + t) * |q t|
  have hw_cont : Continuous w := (continuous_const.add continuous_id).mul hq_cont.abs
  let M := (|y 0| + |deriv y 0|) * exp (∫ t in Ici (0 : ℝ), w t)
  have hy_bd : ∀ x ≥ 0, |y x| ≤ M * (1 + x) := fun x hx ↦ by
    have hU_cmp := TauCeti.le_mul_exp_integral_of_deriv_le_mul hx hU_cont.continuousOn
      hw_cont.continuousOn (hw_cont.intervalIntegrable 0 x) (fun t _ ↦ hU_d t) fun t ht ↦ by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hy_le_U t ht.1.le)
          (abs_nonneg _)).trans_eq (by dsimp [w]; ring)
    have hint_le : ∫ t in (0 : ℝ)..x, w t ≤ ∫ t in Ici (0 : ℝ), w t := by
      rw [intervalIntegral.integral_of_le hx]
      exact setInt_mono measurableSet_Ici (fun _ ht ↦ ht.1.le) hq_mom fun t ht ↦ by
        dsimp [w]; exact mul_nonneg (by linarith [show 0 ≤ t from ht]) (abs_nonneg _)
    rw [show U 0 = |y 0| + |deriv y 0| by simp [U]] at hU_cmp
    have hUx_le : U x ≤ M :=
      hU_cmp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le) (by positivity))
    nlinarith [hy_le_U x hx]
  have hqy_int : IntegrableOn (fun t ↦ q t * y t) (Ici 0) :=
    intOn_Ici (hq_cont.mul hy.continuous) (hq_mom.const_mul M) fun t ht ↦ by
      rw [abs_mul]; nlinarith [hy_bd t ht, abs_nonneg (q t)]
  refine ⟨M, by positivity, hy_bd, hqy_int, fun x hx ↦ ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := deriv y)
    (f' := fun r ↦ -(q r * y r))
    (fun r _ ↦ by rw [show -(q r * y r) = -q r * y r by ring, ← hode_eq r]; exact (hdy r).2)
    ((hq_cont.mul hy.continuous).neg.intervalIntegrable 0 x)
  rw [intervalIntegral.integral_neg] at hftc; rw [setInt_Ici_eq_sub hqy_int hx]; linarith

/-- First-moment zero-energy slope existence and uniqueness: if `(1 + x) |q(x)| ∈ L¹([0, ∞))`,
every `C^2` solution of `y'' + q y = 0` has a unique asymptotic slope `y'(x) → c₂` as `x → +∞`. -/
theorem existsUnique_zero_energy_slope {q y : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_mom : IntegrableOn (fun x ↦ (1 + x) * |q x|) (Ici 0)) (hy : ContDiff ℝ 2 y)
    (hode : ∀ x, deriv (deriv y) x + q x * y x = 0) :
    ∃! c₂ : ℝ, Tendsto (deriv y) atTop (𝓝 c₂) := by
  obtain ⟨_, _, _, _, htail⟩ := zeroE_growth hq_cont hq_mom hy hode
  let c₂ := deriv y 0 - ∫ t in Ici 0, q t * y t
  have hlim : Tendsto (deriv y) atTop (𝓝 c₂) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine (tendsto_integral_Ici_zero (μ := volume) (f := fun t ↦ q t * y t) tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; exact (htail x hx).symm
  exact ⟨c₂, hlim, fun d hd ↦ tendsto_nhds_unique hd hlim⟩

/-- Asymptotic Cesàro ratio `y(x) / x → c₂` as `x → +∞` whenever `y'(x) → c₂`. -/
theorem tendsto_div_of_tendsto_deriv_zero_energy {y : ℝ → ℝ} {c₂ : ℝ} (hy : ContDiff ℝ 2 y)
    (hlim : Tendsto (deriv y) atTop (𝓝 c₂)) : Tendsto (fun x ↦ y x / x) atTop (𝓝 c₂) := by
  obtain ⟨_, _, hy'_cont, hdy⟩ := c2Props hy
  let r := fun t ↦ deriv y t - c₂; have hr_cont : Continuous r := hy'_cont.sub continuous_const
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp (tendsto_sub_nhds_zero_iff.mpr hlim) (ε / 2)
    (by positivity)
  let T := max T₀ 0; let C₁ := |y 0| + |∫ t in (0 : ℝ)..T, r t|
  refine ⟨max (T + 1) (2 * C₁ / ε + 1), fun x hx ↦ ?_⟩
  have hTx : T ≤ x := ((by linarith : T ≤ T + 1).trans (le_max_left _ _)).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le
    (lt_of_lt_of_le (by linarith [le_max_right T₀ 0] : 0 < T + 1) (le_max_left _ _)) hx
  have hy_eq : y x = y 0 + c₂ * x + ∫ t in (0 : ℝ)..x, r t := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hdy t).1)
      (hy'_cont.intervalIntegrable 0 x)
    have hsp : ∫ t in (0 : ℝ)..x, deriv y t =
        (∫ _ in (0 : ℝ)..x, c₂) + ∫ t in (0 : ℝ)..x, r t := by
      rw [← intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 x)
        (hr_cont.intervalIntegrable 0 x)]
      exact intervalIntegral.integral_congr fun t _ ↦ by dsimp [r]; ring
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hsp; linarith
  have hadj := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hr_cont.intervalIntegrable 0 T) (hr_cont.intervalIntegrable T x)).symm
  have hdiv_eq : y x / x - c₂ = (y 0 + ∫ t in (0 : ℝ)..T, r t) / x + (∫ t in T..x, r t) / x := by
    rw [hy_eq, hadj]; field_simp [hx_pos.ne']; ring
  have h2_int : |∫ t in T..x, r t| ≤ (x - T) * (ε / 2) := by
    simpa only [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul] using
      (intervalIntegral.norm_integral_le_integral_norm (f := r) hTx).trans
        (intervalIntegral.integral_mono_on hTx (hr_cont.norm.intervalIntegrable T x)
          (intervalIntegrable_const (μ := volume)) fun t ht ↦ by
            have hd := hT₀ t ((le_max_left T₀ 0).trans ht.1)
            rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs] at hd; exact hd.le)
  have h1_lt : |(y 0 + ∫ t in (0 : ℝ)..T, r t) / x| < ε / 2 := by
    rw [abs_div, abs_of_pos hx_pos, div_lt_iff₀ hx_pos]
    have h2C : 2 * C₁ / ε < x := lt_of_lt_of_le (by linarith)
      ((le_max_right (T + 1) (2 * C₁ / ε + 1)).trans hx)
    have hmul : C₁ < ε / 2 * x := by linarith [(div_lt_iff₀ hε).mp h2C]
    exact (abs_add_le (y 0) (∫ t in (0 : ℝ)..T, r t)).trans_lt hmul
  have h2_le : |(∫ t in T..x, r t) / x| ≤ ε / 2 := by
    rw [abs_div, abs_of_pos hx_pos, div_le_iff₀ hx_pos]
    have hT0 : 0 ≤ T := le_max_right T₀ 0
    have hxT : x - T ≤ x := by linarith
    exact (h2_int.trans (mul_le_mul_of_nonneg_right hxT
      (by positivity : 0 ≤ ε / 2))).trans_eq (mul_comm x (ε / 2))
  rw [Real.dist_eq, hdiv_eq]
  exact (abs_add_le _ _).trans_lt ((add_lt_add_of_lt_of_le h1_lt h2_le).trans_eq (add_halves ε))

private lemma zeroE_unit {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_mom : IntegrableOn (fun x ↦ (1 + x) * |q x|) (Ici 0)) :
    ∃ y₀ : ℝ → ℝ, ContDiff ℝ 2 y₀ ∧ (∀ x, deriv (deriv y₀) x = -q x * y₀ x) ∧
      Tendsto y₀ atTop (𝓝 1) ∧
      ∃ C ≥ 0, ∀ᶠ x in atTop, |deriv y₀ x| ≤ C * ∫ t in Ici x, |q t| := by
  let w := fun t ↦ (1 + t) * |q t|
  obtain ⟨N₀, hN₀⟩ := exists_nat_tail_le (w := w) (by norm_num : (0 : ℝ) < 1 / 2)
  let X₀ : ℝ := (N₀ : ℝ)
  have hX₀ : 0 ≤ X₀ := Nat.cast_nonneg N₀
  have htail : ∫ t in Ici X₀, w t ≤ 1 / 2 := hN₀
  have hwX : IntegrableOn w (Ici X₀) := hq_mom.mono_set (Ici_subset_Ici.mpr hX₀)
  have hq_int0 : IntegrableOn q (Ici 0) :=
    intOn_Ici hq_cont hq_mom fun t ht ↦ by nlinarith [abs_nonneg (q t)]
  have hb₁_cont : Continuous fun t ↦ t * q t := by fun_prop
  have hb₁_int : IntegrableOn (fun t ↦ t * q t) (Ici X₀) :=
    intOn_Ici hb₁_cont hwX fun t ht ↦ by
      rw [abs_mul, abs_of_nonneg (hX₀.trans ht)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hb₂_int : IntegrableOn q (Ici X₀) := hq_int0.mono_set (Ici_subset_Ici.mpr hX₀)
  have hK : ∀ x ≥ X₀, ∀ t ≥ x, |(1 : ℝ) * (t * q t) + -x * q t| ≤ w t := fun x hx t hxt ↦ by
    rw [show (1 : ℝ) * (t * q t) + -x * q t = (t - x) * q t by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hxt)]
    exact mul_le_mul_of_nonneg_right (by linarith [hX₀.trans hx]) (abs_nonneg _)
  let T_op := sepVOp continuous_const (by fun_prop : Continuous fun x : ℝ ↦ -x)
    hb₁_cont hq_cont hb₁_int hb₂_int hwX
    (fun t ht ↦ mul_nonneg (by linarith [hX₀.trans ht]) (abs_nonneg _)) hK
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) T_op := cw_sepVOp _ _ _ _ _ _ _ _ _ htail
  let z := hcontr.efixedPoint _ 0 (edist_ne_top _ _)
  have hz_fp : Function.IsFixedPt T_op z := hcontr.efixedPoint_isFixedPt (edist_ne_top _ _)
  have hi1 := intOn_mul_extZ hb₁_cont hb₁_int z; have hi2 := intOn_mul_extZ hq_cont hb₂_int z
  let R := fun s ↦ 1 - (∫ t in Ici s, t * q t * extZ z t) + s * ∫ t in Ici s, q t * extZ z t
  let R' := fun s ↦ ∫ t in Ici s, q t * extZ z t
  have hz_eq_R : ∀ s ≥ X₀, extZ z s = R s := fun s hs ↦ by
    have h := congrArg (fun f : BCF X₀ ↦ f ⟨s, hs⟩) hz_fp
    rw [sepVOp_apply] at h; dsimp only at h; have hsub : Ici s ⊆ Ici X₀ := Ici_subset_Ici.mpr hs
    have hsp : (fun t ↦ ((1 : ℝ) * (t * q t) + -s * q t) * extZ z t) =
        fun t ↦ t * q t * extZ z t + -s * (q t * extZ z t) := by ext; ring
    rw [hsp, integral_add (hi1.mono_set hsub) ((hi2.mono_set hsub).const_mul _),
      integral_const_mul] at h
    rw [extZ_of_ge z hs, ← h]; dsimp [R]; ring
  have hR_d : ∀ s ∈ Ici X₀, HasDerivWithinAt R (R' s) (Ici X₀) s := fun s hs ↦ by
    have hd1 := hdw_setInt_Ici (by have := continuous_extZ z; fun_prop) hi1 hs
    have hd2 := hdw_setInt_Ici (by have := continuous_extZ z; fun_prop) hi2 hs
    exact ((((hasDerivWithinAt_const s (Ici X₀) (1 : ℝ)).sub hd1).add
      ((hasDerivWithinAt_id s (Ici X₀)).mul hd2)).congr (fun _ _ ↦ rfl) rfl).congr_deriv
      (by dsimp [R']; ring)
  have hz_d : ∀ s ∈ Ici X₀, HasDerivWithinAt (extZ z) (R' s) (Ici X₀) s := fun s hs ↦
    (hR_d s hs).congr (fun r hr ↦ hz_eq_R r hr) (hz_eq_R s hs)
  have hR'_d : ∀ s ∈ Ici X₀, HasDerivWithinAt R' (-q s * extZ z s) (Ici X₀) s := fun s hs ↦
    (hdw_setInt_Ici (by have := continuous_extZ z; fun_prop) hi2 hs).congr_deriv (by ring)
  let y₀ := ext2 (-q) X₀ (extZ z X₀) (R' X₀)
  have hy₀_tail := eqOn_Ici_ext2 hq_cont.neg hz_d hR'_d
  refine ⟨y₀, contDiff_ext2 hq_cont.neg _ _ _, deriv_deriv_ext2 hq_cont.neg _ _ _, ?_,
    ‖z‖, norm_nonneg z, ?_⟩
  · rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_integral_Ici_zero (μ := volume) (f := w) tendsto_id).const_mul ‖z‖)
    filter_upwards [eventually_ge_atTop X₀] with x hx
    dsimp only [y₀]; rw [Real.norm_eq_abs, ← (hy₀_tail x hx).1, extZ_of_ge z hx]
    nth_rw 1 [← hz_fp]; rw [sepVOp_apply]; dsimp only
    have hbd := abs_setInt_Ici_mul_le (norm_nonneg z)
      (f := fun t ↦ ((1 : ℝ) * (t * q t) + -x * q t) * extZ z t)
      (by have := continuous_extZ z; fun_prop)
      (hwX.mono_set (Ici_subset_Ici.mpr hx)) fun t ht ↦ by
        rw [abs_mul, mul_comm]
        exact mul_le_mul (abs_extZ_le z t) (hK x hx t ht) (abs_nonneg _) (norm_nonneg z)
    simpa only [sub_sub_cancel_left, abs_neg] using hbd
  · filter_upwards [eventually_ge_atTop X₀] with x hx
    dsimp only [y₀]; rw [← (hy₀_tail x hx).2]
    exact abs_setInt_Ici_mul_le (norm_nonneg z) (f := fun t ↦ q t * extZ z t)
      (by have := continuous_extZ z; fun_prop)
      (hb₂_int.mono_set (Ici_subset_Ici.mpr hx)).abs fun t _ ↦ by
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (abs_extZ_le z t) (abs_nonneg _)

private lemma exists_tendsto_zeroE {q y : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_mom : IntegrableOn (fun x ↦ (1 + x) * |q x|) (Ici 0)) (hy : ContDiff ℝ 2 y)
    (hode : ∀ x, deriv (deriv y) x + q x * y x = 0) (hlim' : Tendsto (deriv y) atTop (𝓝 0)) :
    ∃ c₁ : ℝ, Tendsto y atTop (𝓝 c₁) := by
  obtain ⟨M, hM0, hy_bd, _, _⟩ := zeroE_growth hq_cont hq_mom hy hode
  obtain ⟨y₀, hy₀_c2, hy₀_ode, hy₀_lim, C, hC0, hy₀'_bd⟩ := zeroE_unit hq_cont hq_mom
  obtain ⟨x₁, hx₁⟩ := (((tendsto_order.mp hy₀_lim).1 (1 / 2) (by norm_num))).exists
  have hy₀_ne : y₀ x₁ ≠ 0 := by linarith
  obtain ⟨_, _, _, hdy⟩ := c2Props hy; obtain ⟨_, _, _, hdy₀⟩ := c2Props hy₀_c2
  have hode_eq : ∀ t, deriv (deriv y) t = -q t * y t := fun t ↦ by linarith [hode t]
  have hW_const : ∀ x, TauCeti.scalarWronskian y₀ (deriv y₀) y (deriv y) x =
      TauCeti.scalarWronskian y₀ (deriv y₀) y (deriv y) x₁ := fun x ↦
    TauCeti.scalarWronskian_eq_of_hasDerivAt (q := -q)
      (fun t ↦ (hdy t).1) (fun t ↦ by rw [Pi.neg_apply, ← hode_eq t]; exact (hdy t).2)
      (fun t ↦ (hdy₀ t).1) (fun t ↦ by rw [Pi.neg_apply, ← hy₀_ode t]; exact (hdy₀ t).2) x x₁
  have hprod2_zero : Tendsto (fun x ↦ deriv y₀ x * y x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (tendsto_integral_Ici_zero (μ := volume)
      (f := fun t ↦ (1 + t) * |q t|) tendsto_id).const_mul (C * M))
    filter_upwards [hy₀'_bd, eventually_ge_atTop (0 : ℝ)] with x hx₀ hx
    have hq_intx : IntegrableOn (fun t ↦ |q t|) (Ici x) :=
      ((intOn_Ici hq_cont hq_mom fun t ht ↦ by nlinarith [abs_nonneg (q t)]
        ).mono_set (Ici_subset_Ici.mpr hx)).abs
    have hmom_le : (1 + x) * (∫ t in Ici x, |q t|) ≤ ∫ t in Ici x, (1 + t) * |q t| := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hq_intx.const_mul _) (hq_mom.mono_set (Ici_subset_Ici.mpr hx)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      exact mul_le_mul_of_nonneg_right (by linarith [show x ≤ t from ht]) (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [mul_le_mul hx₀ (hy_bd x hx) (abs_nonneg _)
      (mul_nonneg hC0 (integral_nonneg fun _ ↦ abs_nonneg _)), mul_nonneg hC0 hM0]
  have hW0 : y₀ x₁ * deriv y x₁ - deriv y₀ x₁ * y x₁ = 0 := by
    have hc : Tendsto (TauCeti.scalarWronskian y₀ (deriv y₀) y (deriv y)) atTop
        (𝓝 (TauCeti.scalarWronskian y₀ (deriv y₀) y (deriv y) x₁)) := by
      rw [funext hW_const]; exact tendsto_const_nhds
    simpa [TauCeti.scalarWronskian_apply] using tendsto_nhds_unique hc
      (by simpa [TauCeti.scalarWronskian_def] using (hy₀_lim.mul hlim').sub hprod2_zero)
  let c₁ := y x₁ / y₀ x₁
  have hz_c2 : ContDiff ℝ 2 (fun t ↦ c₁ * y₀ t) := contDiff_const.mul hy₀_c2
  have hz_deriv : deriv (fun t ↦ c₁ * y₀ t) = fun t ↦ c₁ * deriv y₀ t :=
    funext fun t ↦ ((hdy₀ t).1.const_mul c₁).deriv
  have hz_ode : ∀ t, deriv (deriv (fun s ↦ c₁ * y₀ s)) t = (-q t) * (c₁ * y₀ t) := fun t ↦ by
    rw [hz_deriv, ((hdy₀ t).2.const_mul c₁).deriv, hy₀_ode t]; ring
  have hz_x₁ : c₁ * y₀ x₁ = y x₁ := div_mul_cancel₀ _ hy₀_ne
  have hz'_x₁ : deriv (fun t ↦ c₁ * y₀ t) x₁ = deriv y x₁ := by
    rw [hz_deriv]; dsimp [c₁]; field_simp [hy₀_ne]; linarith
  have hy_eq : y = fun t ↦ c₁ * y₀ t := funext fun t ↦ by
    rw [(eq_ext2_of_global hq_cont.neg hy hode_eq x₁ t).1, ← hz_x₁, ← hz'_x₁,
      ← (eq_ext2_of_global hq_cont.neg hz_c2 hz_ode x₁ t).1]
  refine ⟨c₁, ?_⟩; rw [hy_eq]; simpa using hy₀_lim.const_mul c₁

/-- Boundedness characterization at zero energy: under `(1 + x) |q(x)| ∈ L¹([0, ∞))`, `|y|` is
bounded above on `[0, ∞)` if and only if `y'(x) → 0` as `x → +∞`. -/
theorem bddAbove_abs_iff_tendsto_deriv_zero_energy {q y : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_mom : IntegrableOn (fun x ↦ (1 + x) * |q x|) (Ici 0)) (hy : ContDiff ℝ 2 y)
    (hode : ∀ x, deriv (deriv y) x + q x * y x = 0) :
    BddAbove (range fun x : Ici (0 : ℝ) ↦ |y x.val|) ↔ Tendsto (deriv y) atTop (𝓝 0) := by
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, fun hlim' ↦ ?_⟩
  · obtain ⟨c₂, hc₂, _⟩ := existsUnique_zero_energy_slope hq_cont hq_mom hy hode
    have hdiv0 : Tendsto (fun x ↦ y x / x) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun x : ℝ ↦ max B 0 / x) atTop (𝓝 0))
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hx]
      exact div_le_div_of_nonneg_right ((hB ⟨⟨x, hx.le⟩, rfl⟩).trans (le_max_left B 0)) hx.le
    rwa [tendsto_nhds_unique (tendsto_div_of_tendsto_deriv_zero_energy hy hc₂) hdiv0] at hc₂
  · obtain ⟨c₁, hc₁⟩ := exists_tendsto_zeroE hq_cont hq_mom hy hode hlim'
    let z0 := bcfTendsto (X := 0) hy.continuous hc₁
    exact ⟨‖z0‖, by rintro _ ⟨x, rfl⟩; exact z0.norm_coe_le_norm x⟩

/-- Existence and uniqueness of the asymptotic limit `y(x) → c₁` for bounded zero-energy solutions
under `(1 + x) |q(x)| ∈ L¹([0, ∞))`. -/
theorem existsUnique_zero_energy_limit_of_bddAbove {q y : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_mom : IntegrableOn (fun x ↦ (1 + x) * |q x|) (Ici 0)) (hy : ContDiff ℝ 2 y)
    (hode : ∀ x, deriv (deriv y) x + q x * y x = 0)
    (hbdd : BddAbove (range fun x : Ici (0 : ℝ) ↦ |y x.val|)) :
    ∃! c₁ : ℝ, Tendsto y atTop (𝓝 c₁) := by
  have hlim' := (bddAbove_abs_iff_tendsto_deriv_zero_energy hq_cont hq_mom hy hode).mp hbdd
  obtain ⟨c₁, hc₁⟩ := exists_tendsto_zeroE hq_cont hq_mom hy hode hlim'
  exact ⟨c₁, hc₁, fun d hd ↦ tendsto_nhds_unique hd hc₁⟩

/-- Second-moment affine zero-energy asymptotics: under `(1 + x)^2 |q(x)| ∈ L¹([0, ∞))`, every
`C^2` solution of `y'' + q y = 0` admits a unique pair `(c₁, c₂)` with `y'(x) → c₂` and
`y(x) - c₂ x → c₁` as `x → +∞`. -/
theorem existsUnique_zero_energy_affine {q y : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_mom2 : IntegrableOn (fun x ↦ (1 + x) ^ 2 * |q x|) (Ici 0)) (hy : ContDiff ℝ 2 y)
    (hode : ∀ x, deriv (deriv y) x + q x * y x = 0) :
    ∃! p : ℝ × ℝ, Tendsto (deriv y) atTop (𝓝 p.2) ∧
      Tendsto (fun x ↦ y x - p.2 * x) atTop (𝓝 p.1) := by
  have hq_mom : IntegrableOn (fun x ↦ (1 + x) * |q x|) (Ici 0) :=
    intOn_Ici ((continuous_const.add continuous_id).mul hq_cont.abs) hq_mom2 fun t ht ↦ by
      rw [abs_of_nonneg (mul_nonneg (by linarith [show 0 ≤ t from ht]) (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_right (by nlinarith [show 0 ≤ t from ht]) (abs_nonneg _)
  obtain ⟨M, hM0, hy_bd, _, htail⟩ := zeroE_growth hq_cont hq_mom hy hode
  obtain ⟨_, _, _, hdy⟩ := c2Props hy
  let c₂ := deriv y 0 - ∫ t in Ici 0, q t * y t
  have hc₂ : Tendsto (deriv y) atTop (𝓝 c₂) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine (tendsto_integral_Ici_zero (μ := volume) (f := fun t ↦ q t * y t) tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; exact (htail x hx).symm
  let a₁ := fun x ↦ y x - x * deriv y x; let a₁' := fun x ↦ x * q x * y x
  have ha₁_d : ∀ x, HasDerivAt a₁ (a₁' x) x := fun x ↦ by
    refine ((hdy x).1.sub ((hasDerivAt_id' x).mul (hdy x).2)).congr_deriv ?_
    dsimp [a₁']; linear_combination -x * hode x
  have ha₁'_cont : Continuous a₁' := by have := hy.continuous; fun_prop
  have ha₁'_int : IntegrableOn a₁' (Ici 0) :=
    intOn_Ici ha₁'_cont (hq_mom2.const_mul M) fun t ht ↦ by
      have ht0 : 0 ≤ t := ht; dsimp [a₁']; rw [abs_mul, abs_mul, abs_of_nonneg ht0]
      calc t * |q t| * |y t| ≤ t * |q t| * (M * (1 + t)) :=
            mul_le_mul_of_nonneg_left (hy_bd t ht) (mul_nonneg ht0 (abs_nonneg _))
        _ = M * |q t| * (t * (1 + t)) := by ring
        _ ≤ M * |q t| * (1 + t) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = M * ((1 + t) ^ 2 * |q t|) := by ring
  let c₁ := a₁ 0 + ∫ t in Ici 0, a₁' t
  have ha₁_lim : Tendsto a₁ atTop (𝓝 c₁) := by
    rw [show a₁ = fun x ↦ a₁ 0 + ∫ t in (0 : ℝ)..x, a₁' t from funext fun x ↦ by
      linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ ha₁_d t)
        (ha₁'_cont.intervalIntegrable 0 x)]]
    exact (intInt_tendsto_Ici 0 ha₁'_int).const_add (a₁ 0)
  have hrem_lim : Tendsto (fun x ↦ x * (deriv y x - c₂)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (tendsto_integral_Ici_zero (μ := volume)
      (f := fun t ↦ (1 + t) ^ 2 * |q t|) tendsto_id).const_mul M)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.norm_eq_abs, htail x hx, ← integral_const_mul]
    exact abs_setInt_Ici_mul_le hM0 (f := fun t ↦ x * (q t * y t))
      (continuous_const.mul (hq_cont.mul hy.continuous))
      (hq_mom2.mono_set (Ici_subset_Ici.mpr hx)) fun t ht ↦ by
        rw [abs_mul, abs_mul, abs_of_nonneg hx]
        calc x * (|q t| * |y t|) ≤ x * (|q t| * (M * (1 + t))) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hy_bd t (hx.trans ht)) (abs_nonneg _)) hx
          _ = M * |q t| * (x * (1 + t)) := by ring
          _ ≤ M * |q t| * (1 + t) ^ 2 :=
              mul_le_mul_of_nonneg_left (by nlinarith [show x ≤ t from ht, hx]) (by positivity)
          _ = M * ((1 + t) ^ 2 * |q t|) := by ring
  have haff_lim : Tendsto (fun x ↦ y x - c₂ * x) atTop (𝓝 c₁) := by
    have h := ha₁_lim.add hrem_lim; rw [add_zero] at h
    exact h.congr' (Eventually.of_forall fun x ↦ by dsimp [a₁]; ring)
  refine ⟨(c₁, c₂), ⟨hc₂, haff_lim⟩, fun p hp ↦ ?_⟩
  have hp2 : p.2 = c₂ := tendsto_nhds_unique hp.1 hc₂
  have hp1 : p.1 = c₁ := by
    dsimp only at hp; rw [hp2] at hp; exact tendsto_nhds_unique hp.2 haff_lim
  exact Prod.ext hp1 hp2

end ODE
