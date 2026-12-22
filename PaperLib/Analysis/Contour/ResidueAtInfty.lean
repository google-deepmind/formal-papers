module

public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Sphere

import PaperLib.Analysis.Contour.HigherOrderPole
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Residue.Theorem
import TauCeti.MeasureTheory.Integral.Circle.Integral
import TauCeti.Order.WithBot

/-!
# Residue at Infinity, Global Residue Sum on the Riemann Sphere, and Partial Fractions

On $\widehat{\mathbb{C}} = \mathbb{C} \cup \{\infty\}$, the coordinate $w = z^{-1}$ pulls
$f(z)\,dz$ back to $-w^{-2} f(w^{-1})\,dw$ near $w = 0$. This module develops meromorphicity and
residues at infinity for maps $f : \mathbb{C} \to E$ into a complex normed space $E$ (complete
when Cauchy integration or Laurent extraction is invoked), proves chart agreement with the
Riemann-sphere $1$-form residue on `OnePoint ℂ`, evaluates exterior circle integrals around
$\infty$, proves the Banach-valued global zero-sum of residues on $\widehat{\mathbb{C}}$, and
derives the Liouville–Laurent partial-fraction decomposition under polynomial growth.

## Main declarations

* `TauCeti.Contour.MeromorphicAtInfty`, `TauCeti.Contour.residueAtInfty`: meromorphicity and
  analytic residue of $f : \mathbb{C} \to E$ at infinity.
* `ContinuousLinearMap.map_residueAtInfty`: commutation of continuous complex-linear maps between
  Banach spaces with `residueAtInfty`.
* `TauCeti.Contour.residueAtInfty_zpow_smul`, `TauCeti.Contour.residueAtInfty_polynomial_eval`,
  `TauCeti.Contour.meromorphicAtInfty_and_residueAtInfty_eq_zero_of_norm_sq_mul_le`: monomial,
  polynomial, and $O(\|z\|^{-2})$ vanishing laws at infinity.
* `TauCeti.Contour.meromorphicAtInfty_and_residueAtInfty_eq_neg_of_tendsto_smul`,
  `TauCeti.Contour.meromorphicAtInfty_and_residueAtInfty_eq_neg_of_tendsto_mul`: asymptotic
  $\lim_{\|z\| \to \infty} z \cdot f(z) = L$ limit rule giving $\mathrm{Res}_\infty(f) = -L$.
* `TauCeti.Contour.affineOneForm`, `TauCeti.Contour.residue_affineOneForm_coe`,
  `TauCeti.Contour.residue_affineOneForm_infty`: pushforward $1$-form $f(z)\,dz$ on `OnePoint ℂ`
  and agreement of its residue with `residue` on $\mathbb{C}$ and `residueAtInfty` at $\infty$.
* `TauCeti.Contour.circleIntegral_eq_neg_two_pi_I_smul_residueAtInfty`,
  `TauCeti.Contour.sum_residue_add_residueAtInfty_eq_zero`,
  `TauCeti.Contour.existsUnique_polynomial_add_meromorphicPolarPartTotal`: exterior circle
  integral, global zero-sum of residues, and Liouville–Laurent partial fractions.

## References

* Yuji Nakatsukasa, Lloyd N. Trefethen, *Applications of AAA rational approximation*,
  arXiv:2510.16237 (2025) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Bornology Complex Filter Metric OnePoint Polynomial Set Topology
open scoped Manifold Real

namespace TauCeti.Contour

/-! ### 1. Definition and Basic API for `MeromorphicAtInfty` and `residueAtInfty` -/

section Defs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A map `f : ℂ → E` is **meromorphic at infinity** if the inverted map `w ↦ f w⁻¹` is meromorphic
at `0 : ℂ`. -/
def MeromorphicAtInfty (f : ℂ → E) : Prop :=
  MeromorphicAt (fun w : ℂ ↦ f w⁻¹) 0

/-- Definitional characterization of `MeromorphicAtInfty`. -/
@[grind =] theorem meromorphicAtInfty_iff {f : ℂ → E} :
    MeromorphicAtInfty f ↔ MeromorphicAt (fun w : ℂ ↦ f w⁻¹) 0 := by
  rfl

/-- The **analytic residue at infinity** of `f : ℂ → E`: the negative of the residue at `0` of the
pulled-back differential coefficient `w ↦ (w ^ (-2 : ℤ)) • f w⁻¹`. When `f` is not differentiable
eventually along `cobounded ℂ` or `E` is incomplete, this takes the value `0`. -/
def residueAtInfty (f : ℂ → E) : E :=
  -residue (fun w : ℂ ↦ (w ^ (-2 : ℤ)) • f w⁻¹) 0

/-- Definitional formula for `residueAtInfty`. -/
@[grind =] theorem residueAtInfty_def (f : ℂ → E) :
    residueAtInfty f = -residue (fun w : ℂ ↦ (w ^ (-2 : ℤ)) • f w⁻¹) 0 := by
  rfl

/-- For a scalar map `f : ℂ → ℂ`, the residue at infinity equals
`-residue (fun w ↦ f w⁻¹ / w ^ 2) 0`. -/
theorem residueAtInfty_eq_neg_residue_div_sq (f : ℂ → ℂ) :
    residueAtInfty f = -residue (fun w : ℂ ↦ f w⁻¹ / w ^ 2) 0 := by
  rw [residueAtInfty_def]; congr 1
  exact residue_congr_nhdsNE (.of_forall fun _ ↦ by simp [smul_eq_mul, zpow_neg, div_eq_inv_mul])

/-- If `E` is not complete, `residueAtInfty f` vanishes unconditionally. -/
@[simp] theorem residueAtInfty_of_not_completeSpace (hE : ¬ CompleteSpace E) (f : ℂ → E) :
    residueAtInfty f = 0 := by rw [residueAtInfty_def, residue_of_not_completeSpace hE, neg_zero]

private lemma meromorphicAt_inv_sq_smul_iff {f : ℂ → E} :
    MeromorphicAt (fun w : ℂ ↦ (w ^ (-2 : ℤ)) • f w⁻¹) 0 ↔ MeromorphicAtInfty f := by
  constructor
  · intro h
    have hmul : MeromorphicAt (fun w : ℂ ↦ (w ^ (2 : ℤ)) • ((w ^ (-2 : ℤ)) • f w⁻¹)) 0 :=
      ((MeromorphicAt.id 0).zpow 2).smul h
    refine hmul.congr ?_; filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
    rw [smul_smul, ← zpow_add₀ hw]; simp
  · exact fun hf ↦ ((MeromorphicAt.id 0).zpow (-2)).smul hf

private lemma eventually_differentiableAt_inv_sq_smul_iff {f : ℂ → E} :
    (∀ᶠ w in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (fun u ↦ (u ^ (-2 : ℤ)) • f u⁻¹) w) ↔
      (∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ f z) := by
  constructor
  · intro hq
    have hinv : Tendsto Inv.inv (cobounded ℂ) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv₀_cobounded,
        (tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).mono fun z hz ↦
          inv_ne_zero (norm_pos_iff.mp hz)⟩
    filter_upwards [hinv.eventually hq, tendsto_norm_cobounded_atTop.eventually_gt_atTop 0]
      with z hz hz0
    have hzne : z ≠ 0 := norm_pos_iff.mp hz0
    have hdiff : DifferentiableAt ℂ
        (fun u : ℂ ↦ (u ^ (2 : ℕ))⁻¹ • ((u⁻¹ ^ (-2 : ℤ)) • f (u⁻¹)⁻¹)) z :=
      ((differentiableAt_id.pow 2).inv (pow_ne_zero 2 hzne)).smul
        (hz.comp z (differentiableAt_inv hzne))
    refine hdiff.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hzne] with u (hu : u ≠ 0)
    simp [zpow_neg, inv_pow, inv_inv, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hu)]
  · intro hf
    filter_upwards [tendsto_inv₀_nhdsNE_zero.eventually hf, self_mem_nhdsWithin]
      with w hw (hw_ne : w ≠ 0)
    exact (((differentiableAt_id.pow 2).inv (pow_ne_zero 2 hw_ne)).smul
      (hw.comp w (differentiableAt_inv hw_ne))).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp [zpow_neg])

/-- If `f` is not differentiable eventually along `cobounded ℂ`, its residue at infinity is `0`. -/
@[simp] theorem residueAtInfty_of_not_eventually_differentiableAt {f : ℂ → E}
    (hf : ¬ ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ f z) :
    residueAtInfty f = 0 := by
  rw [residueAtInfty_def,
    residue_of_not_eventually_differentiableAt
      (eventually_differentiableAt_inv_sq_smul_iff.not.mpr hf),
    neg_zero]

end Defs

/-! ### 2. Linearity, Cobounded Germ Invariance, and Closure Rules -/

section Algebra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Every constant map `fun _ : ℂ ↦ v` into a complex normed space `E` is meromorphic at
infinity. -/
@[simp] theorem meromorphicAtInfty_const (v : E) : MeromorphicAtInfty (fun _ : ℂ ↦ v) :=
  MeromorphicAt.const v 0

/-- The zero map `0 : ℂ → E` into a complex normed space `E` is meromorphic at infinity. -/
@[simp] theorem meromorphicAtInfty_zero : MeromorphicAtInfty (0 : ℂ → E) :=
  MeromorphicAt.const 0 0

/-- The residue at infinity of the zero map `0 : ℂ → E` is `0`. -/
@[simp] theorem residueAtInfty_zero : residueAtInfty (0 : ℂ → E) = 0 := by
  have hzero : (fun w : ℂ ↦ (w ^ (-2 : ℤ)) • (0 : ℂ → E) w⁻¹) = fun _ ↦ 0 := funext fun _ ↦ by simp
  rw [residueAtInfty_def, hzero, residue_eq_zero_of_analyticAt analyticAt_const, neg_zero]

/-- `residueAtInfty` is unconditionally homogeneous under scalar multiplication. -/
@[simp] theorem residueAtInfty_const_smul (c : ℂ) (f : ℂ → E) :
    residueAtInfty (c • f) = c • residueAtInfty f := by
  have heq : (fun w : ℂ ↦ (w ^ (-2 : ℤ)) • (c • f) w⁻¹) =
      c • fun w : ℂ ↦ (w ^ (-2 : ℤ)) • f w⁻¹ :=
    funext fun _ ↦ by rw [Pi.smul_apply, Pi.smul_apply, smul_comm]
  rw [residueAtInfty_def, residueAtInfty_def, smul_neg, heq, residue_const_smul]

/-- Pointwise form of `residueAtInfty_const_smul`. -/
theorem residueAtInfty_const_smul_fun (c : ℂ) (f : ℂ → E) :
    residueAtInfty (fun z ↦ c • f z) = c • residueAtInfty f := residueAtInfty_const_smul c f

/-- Unconditional negation rule for `residueAtInfty`. -/
@[simp] theorem residueAtInfty_neg (f : ℂ → E) : residueAtInfty (-f) = -residueAtInfty f := by
  rw [← neg_one_smul ℂ f, residueAtInfty_const_smul, neg_one_smul]

/-- Scalar multiplication homogeneity of `residueAtInfty` on `ℂ → ℂ`. -/
@[simp] theorem residueAtInfty_const_mul (c : ℂ) (f : ℂ → ℂ) :
    residueAtInfty (fun z ↦ c * f z) = c * residueAtInfty f := residueAtInfty_const_smul c f

/-- Pointwise negation rule for `residueAtInfty`. -/
theorem residueAtInfty_neg_fun (f : ℂ → E) :
    residueAtInfty (fun z ↦ -f z) = -residueAtInfty f := residueAtInfty_neg f

/-- Meromorphicity at infinity depends only on the cobounded germ of `f` as `‖z‖ → ∞`. -/
theorem meromorphicAtInfty_congr_cobounded {f g : ℂ → E} (h : f =ᶠ[cobounded ℂ] g) :
    MeromorphicAtInfty f ↔ MeromorphicAtInfty g :=
  MeromorphicAt.meromorphicAt_congr (h.comp_tendsto tendsto_inv₀_nhdsNE_zero)

/-- If `f` is meromorphic at infinity and agrees with `g` eventually along `cobounded ℂ`, then `g`
is also meromorphic at infinity. -/
theorem MeromorphicAtInfty.congr_cobounded {f g : ℂ → E} (hf : MeromorphicAtInfty f)
    (h : f =ᶠ[cobounded ℂ] g) : MeromorphicAtInfty g :=
  (meromorphicAtInfty_congr_cobounded h).mp hf

/-- The residue at infinity depends only on the cobounded germ of `f` as `‖z‖ → ∞`. -/
theorem residueAtInfty_congr_cobounded {f g : ℂ → E} (h : f =ᶠ[cobounded ℂ] g) :
    residueAtInfty f = residueAtInfty g := by
  rw [residueAtInfty_def, residueAtInfty_def]; congr 1
  exact residue_congr_nhdsNE
    ((tendsto_inv₀_nhdsNE_zero.eventually h).mono fun w hw ↦ congrArg (w ^ (-2 : ℤ) • ·) hw)

/-- The pointwise sum of two maps `f, g : ℂ → E` meromorphic at infinity is meromorphic at
infinity. -/
@[to_fun] theorem MeromorphicAtInfty.add {f g : ℂ → E} (hf : MeromorphicAtInfty f)
    (hg : MeromorphicAtInfty g) : MeromorphicAtInfty (f + g) := MeromorphicAt.add hf hg

/-- The pointwise negation of a map `f : ℂ → E` meromorphic at infinity is meromorphic at
infinity. -/
@[to_fun] theorem MeromorphicAtInfty.neg {f : ℂ → E} (hf : MeromorphicAtInfty f) :
    MeromorphicAtInfty (-f) := MeromorphicAt.neg hf

/-- The pointwise difference of two maps `f, g : ℂ → E` meromorphic at infinity is meromorphic at
infinity. -/
@[to_fun] theorem MeromorphicAtInfty.sub {f g : ℂ → E} (hf : MeromorphicAtInfty f)
    (hg : MeromorphicAtInfty g) : MeromorphicAtInfty (f - g) := MeromorphicAt.sub hf hg

/-- Scaling a map `f : ℂ → E` meromorphic at infinity by a constant `c : ℂ` preserves
meromorphicity at infinity. -/
theorem MeromorphicAtInfty.const_smul {f : ℂ → E} (hf : MeromorphicAtInfty f) (c : ℂ) :
    MeromorphicAtInfty (c • f) := MeromorphicAt.const_smul hf c

/-- The pointwise scalar product `φ • f` of a scalar map `φ : ℂ → ℂ` and a vector map `f : ℂ → E`
that are meromorphic at infinity is meromorphic at infinity. -/
theorem MeromorphicAtInfty.smul {φ : ℂ → ℂ} {f : ℂ → E} (hφ : MeromorphicAtInfty φ)
    (hf : MeromorphicAtInfty f) : MeromorphicAtInfty (φ • f) := MeromorphicAt.smul hφ hf

/-- The pointwise product of two scalar maps `f, g : ℂ → ℂ` meromorphic at infinity is meromorphic
at infinity. -/
@[to_fun] theorem MeromorphicAtInfty.mul {f g : ℂ → ℂ} (hf : MeromorphicAtInfty f)
    (hg : MeromorphicAtInfty g) : MeromorphicAtInfty (f * g) := MeromorphicAt.mul hf hg

/-- The pointwise inverse `f⁻¹` of a scalar map `f : ℂ → ℂ` meromorphic at infinity is meromorphic
at infinity. -/
theorem MeromorphicAtInfty.inv {f : ℂ → ℂ} (hf : MeromorphicAtInfty f) :
    MeromorphicAtInfty f⁻¹ := MeromorphicAt.inv hf

/-- Any natural power `f ^ n` of a scalar map `f : ℂ → ℂ` meromorphic at infinity is meromorphic at
infinity. -/
theorem MeromorphicAtInfty.pow {f : ℂ → ℂ} (hf : MeromorphicAtInfty f) (n : ℕ) :
    MeromorphicAtInfty (f ^ n) := MeromorphicAt.pow hf n

/-- Any integer power `f ^ k` of a scalar map `f : ℂ → ℂ` meromorphic at infinity is meromorphic at
infinity. -/
theorem MeromorphicAtInfty.zpow {f : ℂ → ℂ} (hf : MeromorphicAtInfty f) (k : ℤ) :
    MeromorphicAtInfty (f ^ k) := MeromorphicAt.zpow hf k

/-- The identity map `id : ℂ → ℂ` is meromorphic at infinity. -/
theorem meromorphicAtInfty_id : MeromorphicAtInfty (id : ℂ → ℂ) := (MeromorphicAt.id 0).inv

/-- For every integer `k : ℤ`, the scalar Laurent monomial `z ↦ z ^ k` is meromorphic at
infinity. -/
theorem meromorphicAtInfty_zpow (k : ℤ) : MeromorphicAtInfty (fun z : ℂ ↦ z ^ k) :=
  meromorphicAtInfty_id.zpow k

/-- For every integer `k : ℤ` and vector `v : E`, the vector Laurent monomial `z ↦ z ^ k • v` is
meromorphic at infinity. -/
theorem meromorphicAtInfty_zpow_smul (k : ℤ) (v : E) :
    MeromorphicAtInfty (fun z : ℂ ↦ z ^ k • v) :=
  (meromorphicAtInfty_zpow k).smul (meromorphicAtInfty_const v)

/-- Any finite sum `∑ i ∈ s, f i` of maps `f i : ℂ → E` meromorphic at infinity is meromorphic at
infinity. -/
theorem MeromorphicAtInfty.sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → E}
    (hf : ∀ i ∈ s, MeromorphicAtInfty (f i)) : MeromorphicAtInfty (∑ i ∈ s, f i) := by
  have heq : (fun w : ℂ ↦ (∑ i ∈ s, f i) w⁻¹) = ∑ i ∈ s, fun w : ℂ ↦ f i w⁻¹ := funext fun _ ↦ by
    simp
  rw [meromorphicAtInfty_iff, heq]
  exact MeromorphicAt.sum fun i hi ↦ hf i hi

/-- Every complex polynomial is meromorphic at infinity. -/
theorem meromorphicAtInfty_polynomial_eval (P : ℂ[X]) :
    MeromorphicAtInfty (fun z : ℂ ↦ P.eval z) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa [Polynomial.eval_add] using hp.fun_add hq
  | monomial n a =>
    have heq : (fun z : ℂ ↦ (Polynomial.monomial n a).eval z) = fun z : ℂ ↦ z ^ (n : ℤ) • a :=
      funext fun _ ↦ by simp [Polynomial.eval_monomial, smul_eq_mul, mul_comm]
    exact heq ▸ meromorphicAtInfty_zpow_smul (n : ℤ) a

/-- Additivity of `residueAtInfty` for maps meromorphic at infinity. -/
@[simp] theorem residueAtInfty_add {f g : ℂ → E} (hf : MeromorphicAtInfty f)
    (hg : MeromorphicAtInfty g) :
    residueAtInfty (f + g) = residueAtInfty f + residueAtInfty g := by
  by_cases hE : CompleteSpace E
  · have hadd : (fun w : ℂ ↦ (w ^ (-2 : ℤ)) • (f + g) w⁻¹) =
        (fun w : ℂ ↦ (w ^ (-2 : ℤ)) • f w⁻¹) + fun w : ℂ ↦ (w ^ (-2 : ℤ)) • g w⁻¹ :=
      funext fun _ ↦ by simp [smul_add]
    rw [residueAtInfty_def, residueAtInfty_def, residueAtInfty_def, hadd,
      residue_add
        ((meromorphicAt_inv_sq_smul_iff.mpr hf).eventually_analyticAt.mono fun _ h ↦
          h.differentiableAt)
        ((meromorphicAt_inv_sq_smul_iff.mpr hg).eventually_analyticAt.mono fun _ h ↦
          h.differentiableAt)]
    abel
  · simp [residueAtInfty_of_not_completeSpace hE]

/-- Subtractivity of `residueAtInfty` for maps meromorphic at infinity. -/
@[simp] theorem residueAtInfty_sub {f g : ℂ → E} (hf : MeromorphicAtInfty f)
    (hg : MeromorphicAtInfty g) :
    residueAtInfty (f - g) = residueAtInfty f - residueAtInfty g := by
  rw [sub_eq_add_neg, residueAtInfty_add hf hg.neg, residueAtInfty_neg, sub_eq_add_neg]

/-- Finite-sum additivity of `residueAtInfty` for families meromorphic at infinity. -/
@[simp] theorem residueAtInfty_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → E}
    (hf : ∀ i ∈ s, MeromorphicAtInfty (f i)) :
    residueAtInfty (∑ i ∈ s, f i) = ∑ i ∈ s, residueAtInfty (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, residueAtInfty_add (hf a (by simp))
      (MeromorphicAtInfty.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end Algebra

/-! ### 3. Continuous Linear Map Commutation -/

section ContinuousLinearMap
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Postcomposition with a continuous `ℂ`-linear map preserves meromorphicity at `z₀`. -/
theorem _root_.MeromorphicAt.comp_continuousLinearMap (L : E →L[ℂ] F) {g : ℂ → E} {z₀ : ℂ}
    (hg : MeromorphicAt g z₀) : MeromorphicAt (L ∘ g) z₀ := by
  obtain ⟨m, _, hm⟩ := WithTop.exists_le_and_coe_le (meromorphicOrderAt g z₀) (-1)
  obtain ⟨φ, hφ_an, hφ_eq⟩ := exists_analyticAt_eventuallyEq_zpow_smul hg hm
  refine MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr ⟨m, L ∘ φ,
    (L.analyticAt (φ z₀)).comp hφ_an, ?_⟩
  filter_upwards [hφ_eq] with z hz
  simp [Function.comp_apply, hz]

/-- Postcomposition with a continuous `ℂ`-linear map preserves meromorphicity at infinity. -/
theorem MeromorphicAtInfty.comp_continuousLinearMap (L : E →L[ℂ] F) {f : ℂ → E}
    (hf : MeromorphicAtInfty f) : MeromorphicAtInfty (L ∘ f) :=
  MeromorphicAt.comp_continuousLinearMap L hf

/-- Applying a continuous `ℂ`-linear map `L : E →L[ℂ] F` between complex Banach spaces commutes
with `residueAtInfty` for maps meromorphic at infinity. -/
theorem _root_.ContinuousLinearMap.map_residueAtInfty [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℂ] F) {f : ℂ → E} (hf : MeromorphicAtInfty f) :
    L (residueAtInfty f) = residueAtInfty (L ∘ f) := by
  rw [residueAtInfty_def, residueAtInfty_def, map_neg,
    L.map_residue (meromorphicAt_inv_sq_smul_iff.mpr hf)]
  congr 2; exact funext fun _ ↦ by simp [Function.comp_apply]

end ContinuousLinearMap

/-! ### 4. Monomials, Polynomials, Rapid Decay, and Asymptotic Limit Rule -/

section CalculusAtInfty
section Banach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Residue at infinity of a Laurent monomial `z ^ k • v`.** Only `k = -1` carries a nonzero
residue (`-v`); all other integer powers vanish. -/
@[simp]
theorem residueAtInfty_zpow_smul (k : ℤ) (v : E) :
    residueAtInfty (fun z : ℂ ↦ z ^ k • v) = if k = -1 then -v else 0 := by
  have hev : (fun w : ℂ ↦ (w ^ (-2 : ℤ)) • (w⁻¹ ^ k • v)) =ᶠ[𝓝[≠] 0]
      fun w : ℂ ↦ (w - 0) ^ (-k - 2) • v := by
    filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
    rw [sub_zero, inv_zpow, ← zpow_neg, smul_smul, ← zpow_add₀ hw, sub_eq_add_neg (-k) 2,
      add_comm (-2 : ℤ) (-k)]
  rw [residueAtInfty_def, residue_congr_nhdsNE hev]
  rcases lt_or_ge (-k - 2) 0 with hlt | hge
  · rw [residue_eq_of_eventuallyEq_zpow_smul (by omega : -k - 2 ≤ -1) analyticAt_const
      EventuallyEq.rfl, iteratedDeriv_const]
    rcases eq_or_ne k (-1) with rfl | hk
    · simp
    · have hne : (-1 - (-k - 2)).toNat ≠ 0 := by omega
      simp [hk, hne]
  · set m : ℕ := (-k - 2).toNat
    have hm : (m : ℤ) = -k - 2 := Int.toNat_of_nonneg hge
    have h_an : AnalyticAt ℂ (fun w : ℂ ↦ w ^ m • v) 0 :=
      (analyticAt_id.pow m).smul analyticAt_const
    have hev2 : (fun w : ℂ ↦ (w - 0) ^ (-k - 2) • v) =ᶠ[𝓝[≠] 0] fun w : ℂ ↦ w ^ m • v :=
      Eventually.of_forall fun w ↦ by dsimp only; rw [sub_zero, ← hm, zpow_natCast]
    rw [residue_congr_nhdsNE hev2, residue_eq_zero_of_analyticAt h_an, neg_zero,
      ite_eq_right (by omega : k ≠ -1)]

/-- Every constant map `fun _ : ℂ ↦ v` into a complex Banach space `E` has residue `0` at
infinity. -/
@[simp] theorem residueAtInfty_const (v : E) : residueAtInfty (fun _ : ℂ ↦ v) = 0 := by
  simpa using residueAtInfty_zpow_smul 0 v

/-- For every natural number `n : ℕ` and vector `v : E` in a complex Banach space `E`, the monomial
`z ↦ z ^ n • v` has residue `0` at infinity. -/
@[simp] theorem residueAtInfty_pow_smul (n : ℕ) (v : E) :
    residueAtInfty (fun z : ℂ ↦ z ^ n • v) = 0 := by
  simpa [show (n : ℤ) ≠ -1 by omega] using residueAtInfty_zpow_smul (n : ℤ) v

/-- For every vector `v : E` in a complex Banach space `E`, the inverse-linear map `z ↦ z⁻¹ • v`
has residue `-v` at infinity. -/
@[simp] theorem residueAtInfty_inv_smul (v : E) :
    residueAtInfty (fun z : ℂ ↦ z⁻¹ • v) = -v := by
  simpa using residueAtInfty_zpow_smul (-1) v

end Banach

/-- Scalar monomial residue at infinity: `Res_∞(z ^ k) = -1` if `k = -1`, and `0` otherwise. -/
@[simp] theorem residueAtInfty_zpow (k : ℤ) :
    residueAtInfty (fun z : ℂ ↦ z ^ k) = if k = -1 then -1 else 0 := by
  simpa using residueAtInfty_zpow_smul k (1 : ℂ)

/-- The scalar map `z ↦ z⁻¹` has residue `-1` at infinity. -/
@[simp] theorem residueAtInfty_inv : residueAtInfty (fun z : ℂ ↦ z⁻¹) = -1 := by
  simpa using residueAtInfty_zpow (-1)

/-- For every natural number `n : ℕ`, the scalar monomial `z ↦ z ^ n` has residue `0` at
infinity. -/
@[simp] theorem residueAtInfty_pow (n : ℕ) : residueAtInfty (fun z : ℂ ↦ z ^ n) = 0 := by
  simpa using residueAtInfty_pow_smul n (1 : ℂ)

/-- Every complex polynomial has residue `0` at infinity. -/
@[simp] theorem residueAtInfty_polynomial_eval (P : ℂ[X]) :
    residueAtInfty (fun z : ℂ ↦ P.eval z) = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun z : ℂ ↦ (p + q).eval z) = (fun z ↦ p.eval z) + fun z ↦ q.eval z :=
      funext fun _ ↦ by simp
    rw [heq, residueAtInfty_add (meromorphicAtInfty_polynomial_eval p)
      (meromorphicAtInfty_polynomial_eval q), hp, hq, add_zero]
  | monomial n a =>
    have heq : (fun z : ℂ ↦ (Polynomial.monomial n a).eval z) = fun z : ℂ ↦ a * z ^ n :=
      funext fun _ ↦ by simp [Polynomial.eval_monomial]
    rw [heq, residueAtInfty_const_mul, residueAtInfty_pow, mul_zero]

/-- If `w ↦ (w ^ (-2 : ℤ)) • f w⁻¹` agrees on a punctured neighborhood of `0` with an analytic map
at `0`, then `residueAtInfty f = 0`. -/
theorem residueAtInfty_eq_zero_of_analyticAt_inv_sq_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E}
    (h : ∃ G : ℂ → E, AnalyticAt ℂ G 0 ∧ (fun w : ℂ ↦ (w ^ (-2 : ℤ)) • f w⁻¹) =ᶠ[𝓝[≠] 0] G) :
    residueAtInfty f = 0 := by
  obtain ⟨G, hG_an, hG_eq⟩ := h
  rw [residueAtInfty_def, residue_congr_nhdsNE hG_eq, residue_eq_zero_of_analyticAt hG_an, neg_zero]

private lemma eventually_differentiableAt_inv_sq_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {R : ℝ} (hR : 0 ≤ R)
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | R < ‖z‖}) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (fun u ↦ (u ^ (-2 : ℤ)) • f u⁻¹) w := by
  have hmem : Metric.ball (0 : ℂ) (R + 1)⁻¹ \ {0} ∈ 𝓝[≠] (0 : ℂ) :=
    sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 (inv_pos.mpr (by linarith))) _
  filter_upwards [hmem] with w ⟨hw_ball, hw_ne⟩
  have hw_ne' : w ≠ 0 := hw_ne
  have hw_norm : ‖w‖ < (R + 1)⁻¹ := by simpa using hw_ball
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne'
  have hwinv : R < ‖w⁻¹‖ := by
    rw [norm_inv]
    have hlt : R + 1 < ‖w‖⁻¹ := (lt_inv_comm₀ hw_pos (by linarith)).mp hw_norm
    linarith
  have hf_at : DifferentiableAt ℂ f w⁻¹ :=
    hf_diff.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hwinv)
  exact (((differentiableAt_id.pow 2).inv (pow_ne_zero 2 hw_ne')).smul
    (hf_at.comp w (differentiableAt_inv hw_ne'))).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ by simp [zpow_neg])

/-- **Rapid decay criterion at infinity (Banach-valued).** If `f : ℂ → E` into a complex Banach
space is holomorphic on `{z : ℂ | R < ‖z‖}` (`R ≥ 0`) and `‖(z ^ 2) • f z‖` stays bounded along
`cobounded ℂ`, then `f` is meromorphic at infinity and `residueAtInfty f = 0`. -/
theorem meromorphicAtInfty_and_residueAtInfty_eq_zero_of_norm_sq_smul_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {R : ℝ} (hR : 0 ≤ R)
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | R < ‖z‖})
    (hbdd : ∃ M : ℝ, ∀ᶠ z in cobounded ℂ, ‖(z ^ 2) • f z‖ ≤ M) :
    MeromorphicAtInfty f ∧ residueAtInfty f = 0 := by
  classical
  set q : ℂ → E := fun w ↦ (w ^ (-2 : ℤ)) • f w⁻¹
  have hq_diff := eventually_differentiableAt_inv_sq_smul hR hf_diff
  obtain ⟨M, hM⟩ := hbdd
  have hq_bdd : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℂ)) fun w ↦ ‖q w - q 0‖ := by
    refine ⟨M + ‖q 0‖, eventually_map.mpr ?_⟩
    filter_upwards [tendsto_inv₀_nhdsNE_zero.eventually hM] with w hw
    have hqw : q w = ((w⁻¹) ^ 2) • f w⁻¹ := by simp [q, zpow_neg, inv_pow]
    calc ‖q w - q 0‖ ≤ ‖q w‖ + ‖q 0‖ := norm_sub_le _ _
      _ = ‖((w⁻¹) ^ 2) • f w⁻¹‖ + ‖q 0‖ := by rw [hqw]
      _ ≤ M + ‖q 0‖ := add_le_add_left hw _
  have hlim := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
    hq_diff hq_bdd
  set G : ℂ → E := Function.update q 0 (limUnder (𝓝[≠] 0) q) with hG_def
  have hG_an : AnalyticAt ℂ G 0 := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (continuousAt_update_same.mpr hlim)
    filter_upwards [hq_diff, self_mem_nhdsWithin] with w hw hw_ne
    refine hw.congr_of_eventuallyEq ?_; filter_upwards [isOpen_ne.mem_nhds hw_ne] with u hu
    rw [hG_def, Function.update_of_ne hu]
  have hqG : q =ᶠ[𝓝[≠] 0] G := by
    filter_upwards [self_mem_nhdsWithin] with w hw_ne; rw [hG_def, Function.update_of_ne hw_ne]
  refine ⟨?_, residueAtInfty_eq_zero_of_analyticAt_inv_sq_smul ⟨G, hG_an, hqG⟩⟩
  have hfinv : (fun w : ℂ ↦ f w⁻¹) =ᶠ[𝓝[≠] 0] fun w ↦ (w ^ 2) • G w := by
    filter_upwards [hqG, self_mem_nhdsWithin] with w hw (hw_ne : w ≠ 0)
    rw [← hw]; dsimp only [q]; rw [smul_smul, ← zpow_natCast w 2, ← zpow_add₀ hw_ne]
    simp
  exact (((analyticAt_id.pow 2).smul hG_an).meromorphicAt).congr hfinv.symm

/-- **Rapid decay criterion at infinity (scalar).** If `f : ℂ → ℂ` is holomorphic on
`{z : ℂ | R < ‖z‖}` (`R ≥ 0`) and `‖z ^ 2 * f z‖` stays bounded along `cobounded ℂ`, then `f` is
meromorphic at infinity and `residueAtInfty f = 0`. -/
theorem meromorphicAtInfty_and_residueAtInfty_eq_zero_of_norm_sq_mul_le {f : ℂ → ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hf_diff : DifferentiableOn ℂ f {z : ℂ | R < ‖z‖})
    (hbdd : ∃ M : ℝ, ∀ᶠ z in cobounded ℂ, ‖z ^ 2 * f z‖ ≤ M) :
    MeromorphicAtInfty f ∧ residueAtInfty f = 0 :=
  meromorphicAtInfty_and_residueAtInfty_eq_zero_of_norm_sq_smul_le hR hf_diff (by simpa using hbdd)

/-- **Asymptotic `z • f z` limit rule at infinity (Banach-valued).** If `f : ℂ → E` into a complex
Banach space is holomorphic on `{z : ℂ | R < ‖z‖}` (`R ≥ 0`) and `z • f z → L` along `cobounded ℂ`,
then `f` is meromorphic at infinity and `residueAtInfty f = -L`. -/
theorem meromorphicAtInfty_and_residueAtInfty_eq_neg_of_tendsto_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {R : ℝ} {L : E}
    (hR : 0 ≤ R) (hf_diff : DifferentiableOn ℂ f {z : ℂ | R < ‖z‖})
    (hlim : Tendsto (fun z : ℂ ↦ z • f z) (cobounded ℂ) (𝓝 L)) :
    MeromorphicAtInfty f ∧ residueAtInfty f = -L := by
  classical
  set p : ℂ → E := fun w ↦ w⁻¹ • f w⁻¹
  have hp_lim : Tendsto p (𝓝[≠] 0) (𝓝 L) := hlim.comp tendsto_inv₀_nhdsNE_zero
  have hp_diff : ∀ᶠ w in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ p w := by
    filter_upwards [eventually_differentiableAt_inv_sq_smul hR hf_diff, self_mem_nhdsWithin]
      with w hw hw_ne
    have hw_ne' : w ≠ 0 := hw_ne
    refine (differentiableAt_id.fun_smul hw).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hw_ne'] with u hu
    change u⁻¹ • f u⁻¹ = u • ((u ^ (-2 : ℤ)) • f u⁻¹)
    have hu_eq : u * u ^ (-2 : ℤ) = u⁻¹ := by
      rw [mul_comm, ← zpow_add_one₀ hu]
      norm_num
    rw [smul_smul, hu_eq]
  set G : ℂ → E := Function.update p 0 L with hG_def
  have hG_an : AnalyticAt ℂ G 0 := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (continuousAt_update_same.mpr hp_lim)
    filter_upwards [hp_diff, self_mem_nhdsWithin] with w hw hw_ne
    refine hw.congr_of_eventuallyEq ?_; filter_upwards [isOpen_ne.mem_nhds hw_ne] with u hu
    rw [hG_def, Function.update_of_ne hu]
  have hqG : (fun w : ℂ ↦ (w ^ (-2 : ℤ)) • f w⁻¹) =ᶠ[𝓝[≠] 0] fun w ↦ (w - 0) ^ (-1 : ℤ) • G w := by
    filter_upwards [self_mem_nhdsWithin] with w (hw_ne : w ≠ 0)
    rw [hG_def, Function.update_of_ne hw_ne, sub_zero]
    dsimp only [p]; rw [← zpow_neg_one w, smul_smul, ← zpow_add₀ hw_ne]; norm_num
  refine ⟨?_, ?_⟩
  · have hfinv : (fun w : ℂ ↦ f w⁻¹) =ᶠ[𝓝[≠] 0] fun w ↦ w • G w := by
      filter_upwards [self_mem_nhdsWithin] with w (hw_ne : w ≠ 0)
      rw [hG_def, Function.update_of_ne hw_ne]
      simp [p, smul_smul, mul_inv_cancel₀ hw_ne]
    exact ((analyticAt_id.smul hG_an).meromorphicAt).congr hfinv.symm
  · rw [residueAtInfty_def, residue_eq_of_eventuallyEq_zpow_smul le_rfl hG_an hqG]
    simp [hG_def]

/-- **Asymptotic `z * f z` limit rule at infinity (scalar).** If `f : ℂ → ℂ` is holomorphic on
`{z : ℂ | R < ‖z‖}` (`R ≥ 0`) and `z * f z → L` along `cobounded ℂ`, then `f` is meromorphic at
infinity and `residueAtInfty f = -L`. -/
theorem meromorphicAtInfty_and_residueAtInfty_eq_neg_of_tendsto_mul {f : ℂ → ℂ} {R : ℝ} {L : ℂ}
    (hR : 0 ≤ R) (hf_diff : DifferentiableOn ℂ f {z : ℂ | R < ‖z‖})
    (hlim : Tendsto (fun z : ℂ ↦ z * f z) (cobounded ℂ) (𝓝 L)) :
    MeromorphicAtInfty f ∧ residueAtInfty f = -L :=
  meromorphicAtInfty_and_residueAtInfty_eq_neg_of_tendsto_smul hR hf_diff (by simpa using hlim)

end CalculusAtInfty

/-! ### 5. Agreement with the Riemann-Sphere `1`-Form Residue -/

section RiemannSphere
open TauCeti.RiemannSurface

/-- The `1`-form `f(z) dz` on the Riemann sphere `OnePoint ℂ` associated to `f : ℂ → ℂ`, defined as
`(fun x ↦ x.elim 0 f) • sphereCoordinateDifferential`. Its value at `∞` does not affect its
meromorphic germ or manifold residue. -/
def affineOneForm (f : ℂ → ℂ) : OneForm (OnePoint ℂ) :=
  (fun x : OnePoint ℂ ↦ x.elim 0 f) • sphereCoordinateDifferential

/-- Definitional formula for `affineOneForm`. -/
theorem affineOneForm_def (f : ℂ → ℂ) :
    affineOneForm f = (fun x : OnePoint ℂ ↦ x.elim 0 f) • sphereCoordinateDifferential := by
  rfl

/-- Pointwise evaluation of `affineOneForm f` at `x : OnePoint ℂ`. -/
@[simp, grind =] theorem affineOneForm_apply (f : ℂ → ℂ) (x : OnePoint ℂ) :
    affineOneForm f x = x.elim 0 f • sphereCoordinateDifferential x := by
  rw [affineOneForm_def]; rfl

/-- At any finite point `z : ℂ` on `OnePoint ℂ`, `affineOneForm f` is meromorphic if and only if
`f` is meromorphic at `z`. -/
@[simp] theorem meromorphicAt_affineOneForm_coe_iff {f : ℂ → ℂ} {z : ℂ} :
    (affineOneForm f).MeromorphicAt (z : OnePoint ℂ) ↔ _root_.MeromorphicAt f z := by
  rw [OneForm.meromorphicAt_def, chartAt_coe, affineChart_coe, affineOneForm_def,
    OneForm.coeff_smul, coeff_sphereCoordinateDifferential_affineChart]
  exact MeromorphicAt.meromorphicAt_congr (Eventually.of_forall fun w ↦ by simp)

private lemma coeff_affineOneForm_invChart_eventuallyEq (f : ℂ → ℂ) :
    (affineOneForm f).coeff invChart =ᶠ[𝓝[≠] (0 : ℂ)]
      -(fun w : ℂ ↦ (w ^ (-2 : ℤ)) • f w⁻¹) := by
  have hatlas : invChart ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ) := by
    simpa only [chartAt_infty] using
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (∞ : OnePoint ℂ))
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw_ne : invChart.symm w ∈ (affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
    rw [affineChart_source, mem_compl_singleton_iff, invChart_symm_of_ne_zero hw]
    exact coe_ne_infty _
  have hwt : w ∈ (invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).target := by simp
  have h1 := OneForm.coeff_eq_coeff_mul_deriv sphereCoordinateDifferential
    (by simpa only [chartAt_coe] using
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) ((0 : ℂ) : OnePoint ℂ)))
    hatlas hw_ne (invChart.map_target hwt)
  rw [invChart.right_inv hwt, coeff_sphereCoordinateDifferential_affineChart,
    one_mul, affineChart_comp_invChart_symm, deriv_inv] at h1
  rw [affineOneForm_def, OneForm.coeff_smul, Pi.mul_apply, Function.comp_apply,
    invChart_symm_of_ne_zero hw, h1, Pi.neg_apply, smul_eq_mul, zpow_neg]
  simp only [OnePoint.elim_some, zpow_two]
  ring

/-- At `∞ : OnePoint ℂ`, `affineOneForm f` is meromorphic if and only if `f` is meromorphic at
infinity. -/
@[simp] theorem meromorphicAt_affineOneForm_infty_iff {f : ℂ → ℂ} :
    (affineOneForm f).MeromorphicAt (∞ : OnePoint ℂ) ↔ MeromorphicAtInfty f := by
  rw [OneForm.meromorphicAt_def, chartAt_infty, invChart_infty,
    MeromorphicAt.meromorphicAt_congr (coeff_affineOneForm_invChart_eventuallyEq f),
    ← meromorphicAt_inv_sq_smul_iff]
  exact ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

/-- **Chart agreement at finite points:** the manifold `1`-form residue of `affineOneForm f` at
`(z : OnePoint ℂ)` equals `residue f z`. -/
@[simp] theorem residue_affineOneForm_coe (f : ℂ → ℂ) (z : ℂ) :
    (affineOneForm f).residue (z : OnePoint ℂ) = residue f z := by
  rw [OneForm.residue_def, chartAt_coe, affineChart_coe, affineOneForm_def, OneForm.coeff_smul,
    coeff_sphereCoordinateDifferential_affineChart]
  exact residue_congr_nhdsNE (Eventually.of_forall fun w ↦ by simp [Function.comp_apply])

/-- **Chart agreement at infinity:** the manifold `1`-form residue of `affineOneForm f` at
`(∞ : OnePoint ℂ)` equals `residueAtInfty f`. -/
@[simp] theorem residue_affineOneForm_infty (f : ℂ → ℂ) :
    (affineOneForm f).residue (∞ : OnePoint ℂ) = residueAtInfty f := by
  rw [OneForm.residue_def, chartAt_infty, invChart_infty,
    residue_congr_nhdsNE (coeff_affineOneForm_invChart_eventuallyEq f),
    ← neg_one_smul ℂ (fun w : ℂ ↦ (w ^ (-2 : ℤ)) • f w⁻¹),
    residue_const_smul, neg_one_smul, residueAtInfty_def]

end RiemannSphere

/-! ### 6. Exterior Circle Integral, Global Residue Sum on `ℂ ∪ {∞}`, and Partial Fractions -/

section GlobalResidueAndPartialFractions

/-- Orientation-reversing inversion identity for circle integrals centered at `0`: for `R > 0`,
`∮_{|z| = R} f(z) dz = ∮_{|w| = R⁻¹} w⁻² • f(w⁻¹) dw`. -/
theorem circleIntegral_eq_circleIntegral_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) {R : ℝ} (hR : 0 < R) :
    (∮ z in C(0, R), f z) = ∮ w in C(0, R⁻¹), (w ^ (-2 : ℤ)) • f w⁻¹ := by
  rw [circleIntegral, circleIntegral]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ deriv (circleMap 0 R) θ • f (circleMap 0 R θ)) (2 * Real.pi)
      (a := 0) (b := 2 * Real.pi)
  simp only [sub_self, sub_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hexp : Complex.exp ((↑(2 * Real.pi - θ)) * I) = (Complex.exp (↑θ * I))⁻¹ := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    simp [Complex.exp_two_pi_mul_I]
  have hcm_inv : circleMap 0 R⁻¹ θ = (circleMap 0 R (2 * Real.pi - θ))⁻¹ := by
    simp only [circleMap, zero_add, Complex.ofReal_inv, hexp, mul_inv_rev, inv_inv]; ring
  have hcm_ne : circleMap 0 R (2 * Real.pi - θ) ≠ 0 := circleMap_ne_center hR.ne'
  rw [deriv_circleMap, deriv_circleMap, hcm_inv, inv_inv, smul_smul]; congr 1
  rw [zpow_neg, zpow_two]; field_simp [hcm_ne]

/-- **Exterior circle integral around infinity (scalar).** If `f : ℂ → ℂ` is holomorphic on
`{z : ℂ | r < ‖z‖}` (`0 ≤ r < R`) and meromorphic at infinity, then
`∮ z in C(0, R), f z = -(2 * π * I) * residueAtInfty f`. -/
theorem circleIntegral_eq_neg_two_pi_I_mul_residueAtInfty {f : ℂ → ℂ} {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hf_diff : DifferentiableOn ℂ f {z : ℂ | r < ‖z‖})
    (hf_infty : MeromorphicAtInfty f) :
    (∮ z in C(0, R), f z) = -(2 * (Real.pi : ℂ) * I) * residueAtInfty f := by
  have hR : 0 < R := hr.trans_lt hrR
  have hRinv : 0 < R⁻¹ := inv_pos.mpr hR
  set q : ℂ → ℂ := fun w ↦ (w ^ (-2 : ℤ)) • f w⁻¹
  have hq_an_off : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ R⁻¹ → AnalyticAt ℂ q w := by
    intro w hw_ne hw_le
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hwinv_ge : R ≤ ‖w⁻¹‖ := by
      rw [norm_inv]
      exact (le_inv_comm₀ hw_pos hR).mp hw_le
    have hwinv_gt : r < ‖w⁻¹‖ := hrR.trans_le hwinv_ge
    have h_ev : ∀ᶠ u in 𝓝 w, u ≠ 0 ∧ r < ‖u⁻¹‖ :=
      Filter.inter_mem (isOpen_ne.mem_nhds hw_ne)
        ((continuous_norm.continuousAt.comp (continuousAt_inv₀ hw_ne)).eventually
          ((isOpen_lt continuous_const continuous_id).mem_nhds hwinv_gt))
    refine Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_
    filter_upwards [h_ev] with u ⟨hu_ne, hu_gt⟩
    have hf_at : DifferentiableAt ℂ f u⁻¹ :=
      hf_diff.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hu_gt)
    exact (((differentiableAt_id.pow 2).inv (pow_ne_zero 2 hu_ne)).smul
      (hf_at.comp u (differentiableAt_inv hu_ne))).congr_of_eventuallyEq
      (Eventually.of_forall fun v ↦ by simp [q, zpow_neg])
  have hq_mero : MeromorphicOn q (closedBall 0 R⁻¹) := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw_ne
    · exact ((MeromorphicAt.id 0).zpow (-2)).smul hf_infty
    · exact (hq_an_off w hw_ne (by simpa using hw)).meromorphicAt
  have h0_mem : (({(0 : ℂ)} : Finset ℂ) : Set ℂ) ⊆ ball 0 R⁻¹ := fun w hw ↦ by
    have hw0 : w = 0 := by simpa using hw
    exact hw0 ▸ mem_ball_self (x := (0 : ℂ)) hRinv
  have hsupp : ∀ w ∈ closedBall 0 R⁻¹, meromorphicOrderAt q w < 0 → w ∈ ({(0 : ℂ)} : Finset ℂ) :=
    fun w hw hneg ↦ Finset.mem_singleton.mpr (by_contra fun hw_ne ↦
      absurd hneg (hq_an_off w hw_ne (by simpa using hw)).meromorphicOrderAt_nonneg.not_gt)
  have hres :=
    classicalResidueTheorem_circle_of_meromorphicOrderAt_neg hRinv {(0 : ℂ)} hq_mero h0_mem hsupp
  rw [circleIntegral_eq_circleIntegral_inv f hR]
  change circleIntegral q 0 R⁻¹ = -(2 * (Real.pi : ℂ) * I) * residueAtInfty f
  rw [hres, Finset.sum_singleton, residueAtInfty_def]
  ring

/-- **Exterior circle integral around infinity (Banach-valued).** If `E` is a complex Banach space
and `f : ℂ → E` is holomorphic on `{z : ℂ | r < ‖z‖}` (`0 ≤ r < R`) and meromorphic at infinity,
then `∮ z in C(0, R), f z = -(2 * π * I) • residueAtInfty f`. -/
theorem circleIntegral_eq_neg_two_pi_I_smul_residueAtInfty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hf_diff : DifferentiableOn ℂ f {z : ℂ | r < ‖z‖})
    (hf_infty : MeromorphicAtInfty f) :
    (∮ z in C(0, R), f z) = -(2 * (Real.pi : ℂ) * I) • residueAtInfty f := by
  have hR : 0 < R := hr.trans_lt hrR
  have hf_int : CircleIntegrable f 0 R :=
    ContinuousOn.circleIntegrable hR.le <| hf_diff.continuousOn.mono fun z hz ↦ by
      have hz' : ‖z‖ = R := by simpa using hz
      change r < ‖z‖; linarith
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun ℓ ↦ ?_
  rw [← ℓ.circleIntegral_comp_comm hf_int, map_smul, ℓ.map_residueAtInfty hf_infty, smul_eq_mul]
  exact circleIntegral_eq_neg_two_pi_I_mul_residueAtInfty hr hrR
    (ℓ.differentiable.comp_differentiableOn hf_diff) (hf_infty.comp_continuousLinearMap ℓ)

/-- **Global zero-sum of residues on the Riemann sphere `ℂ ∪ {∞}` (Banach-valued).** If `E` is a
complex Banach space and `f : ℂ → E` is holomorphic outside a finite set `S : Finset ℂ`,
meromorphic at each `s ∈ S`, and meromorphic at infinity, then the sum of its finite residues plus
its residue at infinity vanishes: `(∑ s ∈ S, residue f s) + residueAtInfty f = 0`. -/
theorem sum_residue_add_residueAtInfty_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {S : Finset ℂ}
    (hf : DifferentiableOn ℂ f (↑S : Set ℂ)ᶜ)
    (hmero : ∀ s ∈ S, MeromorphicAt f s)
    (hinfty : MeromorphicAtInfty f) :
    (∑ s ∈ S, residue f s) + residueAtInfty f = 0 := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun ℓ ↦ ?_
  rw [map_zero, map_add, map_sum, ℓ.map_residueAtInfty hinfty]
  have hres_eq : ∀ s ∈ S, ℓ (residue f s) = residue (ℓ ∘ f) s :=
    fun s hs ↦ ℓ.map_residue (hmero s hs)
  rw [Finset.sum_congr rfl hres_eq]
  set g : ℂ → ℂ := ℓ ∘ f
  have hg_diff : DifferentiableOn ℂ g (↑S : Set ℂ)ᶜ := ℓ.differentiable.comp_differentiableOn hf
  have hg_mero : ∀ s ∈ S, MeromorphicAt g s :=
    fun s hs ↦ (hmero s hs).comp_continuousLinearMap ℓ
  have hg_infty : MeromorphicAtInfty g := hinfty.comp_continuousLinearMap ℓ
  obtain ⟨r, hr0, hrS⟩ : ∃ r : ℝ, 0 ≤ r ∧ ∀ s ∈ S, ‖s‖ ≤ r := by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp S.finite_toSet.isBounded
    exact ⟨max M 0, le_max_right _ _, fun s hs ↦ (hM s hs).trans (le_max_left _ _)⟩
  set R : ℝ := r + 1
  have hrR : r < R := by linarith
  have hR : 0 < R := hr0.trans_lt hrR
  have hg_ext : DifferentiableOn ℂ g {z : ℂ | r < ‖z‖} := hg_diff.mono fun z (hz : r < ‖z‖) hzS ↦
    not_le_of_gt hz (hrS z hzS)
  have hg_an_off : ∀ z : ℂ, z ∉ S → AnalyticAt ℂ g z := fun z hz ↦
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((eventually_mem_nhds_iff.mpr (S.finite_toSet.isClosed.isOpen_compl.mem_nhds hz)).mono
        fun _ hu ↦ hg_diff.differentiableAt hu)
  have hg_mero_cb : MeromorphicOn g (closedBall 0 R) := fun z _ ↦
    if hzS : z ∈ S then hg_mero z hzS else (hg_an_off z hzS).meromorphicAt
  have hS_ball : (S : Set ℂ) ⊆ ball 0 R := fun s hs ↦ by
    simpa only [mem_ball, dist_zero_right] using (hrS s hs).trans_lt hrR
  have hsupp : ∀ z ∈ closedBall 0 R, meromorphicOrderAt g z < 0 → z ∈ S := fun z _ hneg ↦
    by_contra fun hzS ↦ absurd hneg (hg_an_off z hzS).meromorphicOrderAt_nonneg.not_gt
  have hint1 :=
    classicalResidueTheorem_circle_of_meromorphicOrderAt_neg hR S hg_mero_cb hS_ball hsupp
  have hint2 := circleIntegral_eq_neg_two_pi_I_mul_residueAtInfty hr0 hrR hg_ext hg_infty
  change circleIntegral g 0 R = -(2 * (Real.pi : ℂ) * I) * residueAtInfty g at hint2
  have h2pi_ne : 2 * (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have heq : 2 * (Real.pi : ℂ) * I * ((∑ s ∈ S, residue g s) + residueAtInfty g) = 0 := by
    linear_combination hint1.symm.trans hint2
  exact (mul_eq_zero.mp heq).resolve_left h2pi_ne

/-- Equivalent form of the global residue theorem: the sum of finite residues equals
`-residueAtInfty f`. -/
theorem sum_residue_eq_neg_residueAtInfty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {S : Finset ℂ}
    (hf : DifferentiableOn ℂ f (↑S : Set ℂ)ᶜ)
    (hmero : ∀ s ∈ S, MeromorphicAt f s)
    (hinfty : MeromorphicAtInfty f) :
    (∑ s ∈ S, residue f s) = -residueAtInfty f :=
  eq_neg_of_add_eq_zero_left (sum_residue_add_residueAtInfty_eq_zero hf hmero hinfty)

/-- **Liouville–Laurent general partial-fraction decomposition.** If `f : ℂ → ℂ` is holomorphic
outside a finite set `S : Finset ℂ`, meromorphic at every `s ∈ S`, and satisfies a polynomial growth
bound `‖f z‖ ≤ C * ‖z‖ ^ d` eventually along `cobounded ℂ` (`d : ℕ`), then there exists a unique
polynomial `P : ℂ[X]` (with `P.degree ≤ d`) such that
`f z = P.eval z + meromorphicPolarPartTotal hmero z` for all `z ∉ S`. -/
theorem existsUnique_polynomial_add_meromorphicPolarPartTotal {f : ℂ → ℂ} {S : Finset ℂ} {d : ℕ}
    (hf : DifferentiableOn ℂ f (↑S : Set ℂ)ᶜ) (hmero : ∀ s ∈ S, MeromorphicAt f s)
    (hgrowth : ∃ C : ℝ, ∀ᶠ z in cobounded ℂ, ‖f z‖ ≤ C * ‖z‖ ^ d) :
    ∃! P : ℂ[X], P.degree ≤ (d : WithBot ℕ) ∧
      ∀ z ∉ S, f z = P.eval z + meromorphicPolarPartTotal hmero z := by
  have hf_univ : DifferentiableOn ℂ f (Set.univ \ (↑S : Set ℂ)) := by
    rwa [← Set.compl_eq_univ_sdiff]
  let decomp := PolarPartDecomposition.ofMeromorphic hf_univ hmero
  have hg_diff : Differentiable ℂ decomp.analyticRemainder :=
    differentiableOn_univ.mp decomp.analyticRemainder_differentiableOn
  have hpolar_tendsto : Tendsto (meromorphicPolarPartTotal hmero) (cobounded ℂ) (𝓝 0) := by
    have hterm : ∀ s : S,
      Tendsto (meromorphicPolarPartAt (hmero s.val s.property)) (cobounded ℂ) (𝓝 0) := by
      intro s
      have heq : meromorphicPolarPartAt (hmero s.val s.property) = fun z ↦
          ∑ k : Fin (meromorphicPolarOrderAt f s.val),
            meromorphicPolarCoeffAt (hmero s.val s.property) k / (z - s.val) ^ (k.val + 1) :=
        funext (meromorphicPolarPartAt_eq_sum (hmero s.val s.property))
      rw [heq]
      have hs0 := tendsto_finsetSum (Finset.univ : Finset (Fin (meromorphicPolarOrderAt f s.val)))
        (f := fun k z ↦ meromorphicPolarCoeffAt (hmero s.val s.property) k / (z - s.val) ^ (k.val +
          1))
        fun k _ ↦ by
          have h1 : Tendsto (fun z : ℂ ↦ (z - s.val)⁻¹) (cobounded ℂ) (𝓝 0) :=
            tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded s.val)
          have h2 : Tendsto (fun z : ℂ ↦ ((z - s.val)⁻¹) ^ (k.val + 1)) (cobounded ℂ) (𝓝 0) := by
            simpa [zero_pow (Nat.succ_ne_zero _)] using h1.pow (k.val + 1)
          have h3 := h2.const_mul (meromorphicPolarCoeffAt (hmero s.val s.property) k)
          rw [mul_zero] at h3
          exact h3.congr fun z ↦ by rw [inv_pow, div_eq_mul_inv]
      rwa [Finset.sum_const_zero] at hs0
    have hsum := tendsto_finsetSum S.attach fun s _ ↦ hterm s
    rw [Finset.sum_const_zero] at hsum
    exact hsum.congr fun z ↦ (meromorphicPolarPartTotal_eq_sum hmero z).symm
  obtain ⟨C, hC⟩ := hgrowth
  have hg_bigO : decomp.analyticRemainder =O[cobounded ℂ] (fun z : ℂ ↦ z ^ d) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨max C 0 + 1, ?_⟩
    have hp1 : ∀ᶠ z in cobounded ℂ, ‖meromorphicPolarPartTotal hmero z‖ ≤ 1 := by
      have h0 := (tendsto_norm_zero.comp hpolar_tendsto).eventually (gt_mem_nhds zero_lt_one)
      exact h0.mono fun z hz ↦ hz.le
    filter_upwards [hC, hp1, isBounded_def.mp S.finite_toSet.isBounded,
      tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with z hzC hzp hzS hz1
    have hrem : decomp.analyticRemainder z = f z - meromorphicPolarPartTotal hmero z :=
      PolarPartDecomposition.ofMeromorphic_analyticRemainder hzS
    have hpow1 : (1 : ℝ) ≤ ‖z‖ ^ d := one_le_pow₀ hz1
    rw [hrem, norm_pow]
    calc ‖f z - meromorphicPolarPartTotal hmero z‖
        ≤ ‖f z‖ + ‖meromorphicPolarPartTotal hmero z‖ := norm_sub_le _ _
      _ ≤ C * ‖z‖ ^ d + 1 := add_le_add hzC hzp
      _ ≤ max C 0 * ‖z‖ ^ d + 1 * ‖z‖ ^ d :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
            (by simpa using hpow1)
      _ = (max C 0 + 1) * ‖z‖ ^ d := by ring
  obtain ⟨P, hPd, hPeq⟩ := hg_diff.exists_eq_polynomial_eval_of_isBigO_pow hg_bigO
  have hfP : ∀ z ∉ S, f z = P.eval z + meromorphicPolarPartTotal hmero z := fun z hz ↦ by
    have hPz : decomp.analyticRemainder z = P.eval z := congrFun hPeq z
    rw [PolarPartDecomposition.ofMeromorphic_analyticRemainder (by simpa using hz)] at hPz
    linear_combination hPz
  refine ⟨P, ⟨natDegree_le_iff_degree_le.mp hPd, hfP⟩, fun Q ⟨_, hQ⟩ ↦ ?_⟩
  apply Polynomial.eq_of_infinite_eval_eq Q P
  refine S.finite_toSet.infinite_compl.mono fun z hz ↦ ?_
  have hzS : z ∉ S := by simpa using hz
  change Q.eval z = P.eval z
  linear_combination (hQ z hzS).symm.trans (hfP z hzS)

end GlobalResidueAndPartialFractions

/-! ### 7. Concrete Separation and Non-Vacuity Witnesses -/
section Witnesses

/-- The simple-pole rational map `z ↦ (z - c)⁻¹` vanishes as `‖z‖ → ∞`. -/
theorem tendsto_sub_inv_cobounded (c : ℂ) :
    Tendsto (fun z : ℂ ↦ (z - c)⁻¹) (cobounded ℂ) (𝓝 0) :=
  tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded c)

private lemma differentiableOn_sub_inv_exterior (c : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (z - c)⁻¹) {z : ℂ | ‖c‖ < ‖z‖} := fun _ hz ↦
  ((differentiableAt_id.sub_const c).inv fun h0 ↦
    lt_irrefl ‖c‖ (sub_eq_zero.mp h0 ▸ hz)).differentiableWithinAt

private lemma tendsto_mul_sub_inv_cobounded (c : ℂ) :
    Tendsto (fun z : ℂ ↦ z * (z - c)⁻¹) (cobounded ℂ) (𝓝 1) := by
  have hlim : Tendsto (fun z : ℂ ↦ (1 - c * z⁻¹)⁻¹) (cobounded ℂ) (𝓝 ((1 - c * 0)⁻¹)) :=
    (((tendsto_inv₀_cobounded (α := ℂ)).const_mul c).const_sub 1).inv₀ (by simp)
  simp only [mul_zero, sub_zero, inv_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop ‖c‖] with z hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg c).trans_lt hz)
  have hzc : z - c ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hz
  field_simp

/-- The simple-pole rational map `z ↦ (z - c)⁻¹` is meromorphic at infinity. -/
theorem meromorphicAtInfty_sub_inv (c : ℂ) :
    MeromorphicAtInfty (fun z : ℂ ↦ (z - c)⁻¹) :=
  (meromorphicAtInfty_and_residueAtInfty_eq_neg_of_tendsto_mul (norm_nonneg c)
    (differentiableOn_sub_inv_exterior c) (tendsto_mul_sub_inv_cobounded c)).1

/-- Separation witness: `z ↦ (z - c)⁻¹` tends to `0` at infinity yet has nonzero residue `-1` at
infinity. -/
@[simp] theorem residueAtInfty_sub_inv (c : ℂ) :
    residueAtInfty (fun z : ℂ ↦ (z - c)⁻¹) = -1 :=
  (meromorphicAtInfty_and_residueAtInfty_eq_neg_of_tendsto_mul (norm_nonneg c)
    (differentiableOn_sub_inv_exterior c) (tendsto_mul_sub_inv_cobounded c)).2

/-- Global residue balance for `f₁(z) = (z - c)⁻¹`: `Res_c(f₁) + Res_∞(f₁) = 1 + (-1) = 0`. -/
theorem residue_add_residueAtInfty_sub_inv (c : ℂ) :
    residue (fun z : ℂ ↦ (z - c)⁻¹) c + residueAtInfty (fun z : ℂ ↦ (z - c)⁻¹) = 0 := by
  rw [residue_sub_inv, residueAtInfty_sub_inv, add_neg_cancel]

/-- Negative witness for `MeromorphicAtInfty`: `Complex.exp` has an essential singularity at
infinity (`w ↦ exp(w⁻¹)` is not meromorphic at `0`). -/
theorem not_meromorphicAtInfty_exp : ¬ MeromorphicAtInfty Complex.exp := by
  intro h
  obtain ⟨m, _, hm⟩ :=
    WithTop.exists_le_and_coe_le (meromorphicOrderAt (fun w : ℂ ↦ Complex.exp w⁻¹) 0) (-1)
  obtain ⟨φ, hφ_an, hφ_eq⟩ := exists_analyticAt_eventuallyEq_zpow_smul h hm
  have h_ofReal0 : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.continuousAt (x := (0 : ℝ)).tendsto
  have hcont : Tendsto (fun x : ℝ ↦ ‖φ (x : ℂ)‖) (𝓝[>] 0) (𝓝 ‖φ 0‖) :=
    ((continuous_norm.continuousAt.tendsto.comp hφ_an.continuousAt.tendsto).comp
      h_ofReal0).mono_left nhdsWithin_le_nhds
  have h_ofReal : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h_ofReal0.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact Complex.ofReal_ne_zero.mpr hx.ne'
  set n0 : ℕ := (-m).toNat
  have hn0 : (n0 : ℤ) = -m := Int.toNat_of_nonneg (by omega)
  have hlim_top : Tendsto (fun y : ℝ ↦ Real.exp y / y ^ (n0 + 1)) atTop atTop := by
    simpa [div_eq_mul_inv, Real.rpow_neg] using Real.tendsto_exp_div_pow_atTop (n0 + 1)
  have hev_gt : ∀ᶠ x : ℝ in 𝓝[>] 0, ‖φ 0‖ + 1 < ‖φ (x : ℂ)‖ := by
    filter_upwards [h_ofReal.eventually hφ_eq, self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((isOpen_lt continuous_id continuous_const).mem_nhds zero_lt_one),
      (hlim_top.comp tendsto_inv_nhdsGT_zero).eventually_gt_atTop (‖φ 0‖ + 1)]
      with x hx_eq (hx0 : 0 < x) (hx1 : x < 1) hx_big
    have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    have h1 : Complex.exp ((x : ℂ)⁻¹) = ((x : ℂ) - 0) ^ m • φ (x : ℂ) := hx_eq
    have hφx : φ (x : ℂ) = ((x : ℂ) ^ (-m)) • Complex.exp ((x : ℂ)⁻¹) := by
      rw [sub_zero] at h1
      rw [h1, smul_smul, ← zpow_add₀ hx_c, neg_add_cancel, zpow_zero, one_smul]
    have hnorm : ‖φ (x : ℂ)‖ = x ^ n0 * Real.exp (x⁻¹) := by
      rw [hφx, norm_smul, ← hn0, zpow_natCast, norm_pow,
        Complex.norm_of_nonneg hx0.le, ← Complex.ofReal_inv, Complex.norm_exp_ofReal]
    have hpow_le : x ^ (n0 + 1) ≤ x ^ n0 := pow_le_pow_of_le_one hx0.le hx1.le (Nat.le_succ n0)
    rw [Function.comp_apply, inv_pow, div_inv_eq_mul, mul_comm] at hx_big
    have hle_norm : x ^ (n0 + 1) * Real.exp (x⁻¹) ≤ ‖φ (x : ℂ)‖ :=
      hnorm ▸ mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    linarith
  have hev_lt : ∀ᶠ x : ℝ in 𝓝[>] 0, ‖φ (x : ℂ)‖ < ‖φ 0‖ + 1 :=
    hcont.eventually ((isOpen_lt continuous_id continuous_const).mem_nhds (lt_add_one _))
  obtain ⟨x, hx1, hx2⟩ := (hev_gt.and hev_lt).exists
  linarith

/-- The two-pole rational map `f₂(z) = ((z - c₁) * (z - c₂))⁻¹` vanishes at infinity. -/
theorem tendsto_inv_mul_sub_sub_cobounded (c₁ c₂ : ℂ) :
    Tendsto (fun z : ℂ ↦ ((z - c₁) * (z - c₂))⁻¹) (cobounded ℂ) (𝓝 0) := by
  have h := (tendsto_sub_inv_cobounded c₁).mul (tendsto_sub_inv_cobounded c₂)
  rw [mul_zero] at h
  exact h.congr fun z ↦ (mul_inv (z - c₁) (z - c₂)).symm

private lemma differentiableOn_inv_mul_sub_sub_exterior (c₁ c₂ : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ((z - c₁) * (z - c₂))⁻¹)
      {z : ℂ | max ‖c₁‖ ‖c₂‖ < ‖z‖} := fun z (hz : max ‖c₁‖ ‖c₂‖ < ‖z‖) ↦
  have h1 : z - c₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ not_lt_of_ge (le_max_left ‖c₁‖ ‖c₂‖) (h ▸ hz)
  have h2 : z - c₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ not_lt_of_ge (le_max_right ‖c₁‖ ‖c₂‖) (h ▸ hz)
  (((differentiableAt_id.sub_const c₁).mul (differentiableAt_id.sub_const c₂)).inv
    (mul_ne_zero h1 h2)).differentiableWithinAt

private lemma tendsto_mul_inv_mul_sub_sub_cobounded (c₁ c₂ : ℂ) :
    Tendsto (fun z : ℂ ↦ z * ((z - c₁) * (z - c₂))⁻¹) (cobounded ℂ) (𝓝 0) := by
  have h := (tendsto_mul_sub_inv_cobounded c₁).mul (tendsto_sub_inv_cobounded c₂)
  rw [mul_zero] at h
  exact h.congr fun z ↦ by rw [mul_inv]; ring

/-- The two-pole rational map `z ↦ ((z - c₁) * (z - c₂))⁻¹` is meromorphic at infinity. -/
theorem meromorphicAtInfty_inv_mul_sub_sub (c₁ c₂ : ℂ) :
    MeromorphicAtInfty (fun z : ℂ ↦ ((z - c₁) * (z - c₂))⁻¹) :=
  (meromorphicAtInfty_and_residueAtInfty_eq_neg_of_tendsto_mul
    (le_trans (norm_nonneg c₁) (le_max_left _ _))
    (differentiableOn_inv_mul_sub_sub_exterior c₁ c₂)
    (tendsto_mul_inv_mul_sub_sub_cobounded c₁ c₂)).1

/-- Separation witness: `f₂(z) = ((z - c₁) * (z - c₂))⁻¹` decays as `O(|z|⁻²)` so its residue at
infinity vanishes (`Res_∞(f₂) = 0`). -/
theorem residueAtInfty_inv_mul_sub_sub (c₁ c₂ : ℂ) :
    residueAtInfty (fun z : ℂ ↦ ((z - c₁) * (z - c₂))⁻¹) = 0 := by
  simpa using (meromorphicAtInfty_and_residueAtInfty_eq_neg_of_tendsto_mul
    (le_trans (norm_nonneg c₁) (le_max_left _ _))
    (differentiableOn_inv_mul_sub_sub_exterior c₁ c₂)
    (tendsto_mul_inv_mul_sub_sub_cobounded c₁ c₂)).2

/-- Finite simple-pole residue of `((z - c₁) * (z - c₂))⁻¹` at `c₁` when `c₁ ≠ c₂`. -/
theorem residue_inv_mul_sub_sub_left {c₁ c₂ : ℂ} (h : c₁ ≠ c₂) :
    residue (fun z : ℂ ↦ ((z - c₁) * (z - c₂))⁻¹) c₁ = (c₁ - c₂)⁻¹ := by
  have hda : HasDerivAt (fun z : ℂ ↦ (z - c₁) * (z - c₂)) (c₁ - c₂) c₁ := by
    have hprod := ((hasDerivAt_id' c₁).sub_const c₁).fun_mul ((hasDerivAt_id' c₁).sub_const c₂)
    simpa using hprod
  have hd0 : deriv (fun z : ℂ ↦ (z - c₁) * (z - c₂)) c₁ ≠ 0 := by
    rw [hda.deriv]
    exact sub_ne_zero.mpr h
  rw [residue_inv_of_zero_deriv_ne_zero (by fun_prop) (by simp) hd0, hda.deriv]

/-- Finite simple-pole residue of `((z - c₁) * (z - c₂))⁻¹` at `c₂` when `c₁ ≠ c₂`. -/
theorem residue_inv_mul_sub_sub_right {c₁ c₂ : ℂ} (h : c₁ ≠ c₂) :
    residue (fun z : ℂ ↦ ((z - c₁) * (z - c₂))⁻¹) c₂ = (c₂ - c₁)⁻¹ := by
  have heq : (fun z : ℂ ↦ ((z - c₁) * (z - c₂))⁻¹) = fun z ↦ ((z - c₂) * (z - c₁))⁻¹ :=
    funext fun _ ↦ by ring
  rw [heq, residue_inv_mul_sub_sub_left h.symm]

/-- Direct cancellation of the two finite residues of `f₂(z) = ((z - c₁) * (z - c₂))⁻¹` for
`c₁ ≠ c₂`, matching `Res_∞(f₂) = 0`. -/
theorem residue_add_residue_inv_mul_sub_sub {c₁ c₂ : ℂ} (h : c₁ ≠ c₂) :
    residue (fun z : ℂ ↦ ((z - c₁) * (z - c₂))⁻¹) c₁ +
      residue (fun z : ℂ ↦ ((z - c₁) * (z - c₂))⁻¹) c₂ = 0 := by
  rw [residue_inv_mul_sub_sub_left h, residue_inv_mul_sub_sub_right h]
  have hsub : c₂ - c₁ = -(c₁ - c₂) := by ring
  rw [hsub, inv_neg, add_neg_cancel]

end Witnesses

end TauCeti.Contour
end
