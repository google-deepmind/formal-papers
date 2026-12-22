module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# The Bloch Space $\mathscr{B}(\mathbb{D})$ and Analytic Core of Bloch–Bergman Duality
Constructs `Complex.DiskBlochSpace` ($\mathscr{B}(\mathbb{D})$) of holomorphic functions on
`Metric.ball (0 : ℂ) 1` with norm $\|f\|_{\mathscr{B}} = |f(0)| + \sup_{z \in \mathbb{D}}
(1 - |z|^2)|f'(z)|$ (normalized to `0` outside $\mathbb{D}$) and establishes the pre-Bergman
analytic core for $(A^1(\mathbb{D}))^* \simeq_{\mathrm{anti}} \mathscr{B}(\mathbb{D})$.

## Main declarations
* `Complex.SatisfiesBlochBound`, `Complex.DiskBlochSpace`,
  `Complex.DiskBlochSpace.mkOfDifferentiableOn`, `Complex.DiskBlochSpace.seminorm`,
  `Complex.DiskBlochSpace.one_sub_sq_mul_norm_deriv_le`, `Complex.DiskBlochSpace.norm_le_iff`,
  `Complex.DiskBlochSpace.norm_apply_le_log_mul_norm`.
* `Complex.DiskBlochSpace.ofHInfty`, `Complex.DiskBlochSpace.monomial`,
  `Complex.DiskBlochSpace.evalCLM`, `Complex.DiskBlochSpace.derivEvalCLM`,
  `Complex.DiskBlochSpace.taylorCoeffCLM`, `Complex.DiskBlochSpace.ext_of_taylorCoeffCLM_eq`,
  `Complex.DiskBlochSpace.hasSum_taylorCoeffCLM_mul_pow`, `Complex.DiskBlochSpace.conjInvolution`,
  `Complex.DiskBlochSpace.negLogOneSub`.
* `Complex.diskArea`, `Complex.blochBergmanWeight`, `Complex.norm_blochBergmanWeight_le`,
  `Complex.integral_star_blochBergmanWeight_mul_pow`, `Complex.integral_ball_star_mul_eq_tsum`,
  `Complex.integral_ball_star_mul_eq_blochBergmanWeight`,
  `Complex.integral_norm_one_sub_star_mul_rpow_neg_three_le`, `Complex.bergmanKernelEval`,
  `Complex.differentiableOn_and_satisfiesBlochBound_bergmanKernelEval`.

## References

* M. G. Cabrera-Padilla, A. Jiménez-Vargas, D. Ruiz-Casternado, *p-Summing Bloch mappings on the
  complex unit disc*, arXiv:2308.03491 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section
namespace Complex
open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

/-! ### Bloch boundedness predicate and carrier -/
section BasicDefs

/-- `f : ℂ → ℂ` satisfies a Bloch bound on `Metric.ball (0 : ℂ) 1` if
`(1 - ‖z‖ ^ 2) * ‖deriv f z‖` is uniformly bounded on `Metric.ball (0 : ℂ) 1`. -/
def SatisfiesBlochBound (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ C
@[simp, grind =] lemma satisfiesBlochBound_iff {f : ℂ → ℂ} :
    SatisfiesBlochBound f ↔ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ C :=
  Iff.rfl
/-- Bounded-weight characterization of `SatisfiesBlochBound`. -/
lemma satisfiesBlochBound_iff_bddAbove {f : ℂ → ℂ} :
    SatisfiesBlochBound f ↔
      BddAbove (Set.range fun z : ball (0 : ℂ) 1 ↦ (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv f z‖) :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨C, by rintro _ ⟨z, rfl⟩; exact hC z.val z.property⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, fun z hz ↦ hC ⟨⟨z, hz⟩, rfl⟩⟩⟩
/-- Congruence of `SatisfiesBlochBound` on `ball 0 1`. -/
lemma SatisfiesBlochBound.congr {f g : ℂ → ℂ} (hf : SatisfiesBlochBound f)
    (heq : EqOn f g (ball (0 : ℂ) 1)) : SatisfiesBlochBound g := by
  rcases hf with ⟨C, hC⟩; refine ⟨C, fun z hz ↦ ?_⟩
  rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, fun _ hw ↦ (heq hw).symm⟩)]; exact hC z hz

/-- The canonical Bloch Banach space $\mathscr{B}(\mathbb{D})$ of holomorphic functions on
`Metric.ball (0 : ℂ) 1` with finite Bloch seminorm, normalized to vanish outside the disc. -/
structure DiskBlochSpace where
  /-- The underlying function `ℂ → ℂ`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Complex differentiability on `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (ball (0 : ℂ) 1)
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ z, z ∉ ball (0 : ℂ) 1 → toFun z = 0
  /-- Existence of a finite Bloch bound on `Metric.ball (0 : ℂ) 1`. -/
  satisfiesBlochBound' : SatisfiesBlochBound toFun

namespace DiskBlochSpace

/-- Function-like coercion evaluating `f : DiskBlochSpace` on `ℂ`. -/
instance instFunLike : FunLike DiskBlochSpace ℂ ℂ where
  coe := toFun; coe_injective f g h := by cases f; cases g; cases h; rfl
@[simp, grind =] lemma toFun_eq_coe (f : DiskBlochSpace) : f.toFun = (f : ℂ → ℂ) := rfl
@[ext] theorem ext {f g : DiskBlochSpace} (h : ∀ z : ℂ, f z = g z) : f = g := DFunLike.ext f g h
@[simp, grind =] lemma apply_eq_zero_of_notMem (f : DiskBlochSpace) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : f z = 0 := f.eq_zero_of_notMem' z hz
/-- Extensionality for `DiskBlochSpace` on `ball 0 1`. -/
theorem ext_on_ball {f g : DiskBlochSpace} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  ext z; by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.apply_eq_zero_of_notMem hz, g.apply_eq_zero_of_notMem hz]
/-- Holomorphicity of `f : DiskBlochSpace` on `ball 0 1`. -/
lemma differentiableOn (f : DiskBlochSpace) : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn'
/-- Analyticity of `f : DiskBlochSpace` on `ball 0 1`. -/
lemma analyticOnNhd (f : DiskBlochSpace) : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn.analyticOnNhd isOpen_ball
/-- Every `f : DiskBlochSpace` satisfies `SatisfiesBlochBound`. -/
lemma satisfiesBlochBound (f : DiskBlochSpace) : SatisfiesBlochBound f := f.satisfiesBlochBound'
/-- Upper boundedness of the weighted derivative `(1 - ‖z‖^2) * ‖f' z‖` on `ball 0 1`. -/
lemma bddAbove_weight (f : DiskBlochSpace) :
    BddAbove (Set.range fun z : ball (0 : ℂ) 1 ↦ (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv f z‖) :=
  satisfiesBlochBound_iff_bddAbove.mp f.satisfiesBlochBound

/-- Construct an element of `DiskBlochSpace` from a holomorphic function on `Metric.ball (0 : ℂ) 1`
satisfying `SatisfiesBlochBound`, normalizing it to `0` outside the disc. -/
noncomputable def mkOfDifferentiableOn (g : ℂ → ℂ) (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_bloch : SatisfiesBlochBound g) : DiskBlochSpace where
  toFun z := by classical exact if z ∈ ball (0 : ℂ) 1 then g z else 0
  differentiableOn' := by refine hg_diff.congr fun _ hz ↦ ?_; classical simp [hz]
  eq_zero_of_notMem' _ hz := by classical simp [hz]
  satisfiesBlochBound' := by refine hg_bloch.congr fun _ hz ↦ ?_; classical simp [hz]
/-- Definitional unfolding of `mkOfDifferentiableOn`. -/
lemma mkOfDifferentiableOn_def (g : ℂ → ℂ) (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_bloch : SatisfiesBlochBound g) (z : ℂ) : mkOfDifferentiableOn g hg_diff hg_bloch z =
      by classical exact if z ∈ ball (0 : ℂ) 1 then g z else 0 := rfl
@[simp, grind =] lemma mkOfDifferentiableOn_of_mem (g : ℂ → ℂ)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hg_bloch : SatisfiesBlochBound g) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : mkOfDifferentiableOn g hg_diff hg_bloch z = g z := by
  classical simp [mkOfDifferentiableOn_def, hz]
@[simp] lemma deriv_mkOfDifferentiableOn_of_mem (g : ℂ → ℂ)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hg_bloch : SatisfiesBlochBound g) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : deriv (mkOfDifferentiableOn g hg_diff hg_bloch) z = deriv g z :=
  Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz,
      fun _ hw ↦ mkOfDifferentiableOn_of_mem g hg_diff hg_bloch hw⟩)

/-! ### Bloch seminorm and Banach space instances -/
/-- The Bloch seminorm $\beta(f) = \sup_{z \in \mathbb{D}} (1 - |z|^2) |f'(z)|$. -/
noncomputable def seminorm (f : DiskBlochSpace) : ℝ :=
  ⨆ z : ball (0 : ℂ) 1, (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv f z‖
/-- Definitional unfolding of `DiskBlochSpace.seminorm`. -/
lemma seminorm_def (f : DiskBlochSpace) :
    f.seminorm = ⨆ z : ball (0 : ℂ) 1, (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv f z‖ := rfl
/-- Nonnegativity of the Bloch seminorm. -/
lemma seminorm_nonneg (f : DiskBlochSpace) : 0 ≤ f.seminorm :=
  (by simp : 0 ≤ (1 - ‖(0 : ℂ)‖ ^ 2) * ‖deriv f 0‖).trans
    (le_ciSup f.bddAbove_weight ⟨0, mem_ball_self one_pos⟩)
/-- Pointwise weighted derivative bound by `f.seminorm`. -/
lemma one_sub_sq_mul_norm_deriv_le_seminorm (f : DiskBlochSpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ f.seminorm :=
  le_ciSup f.bddAbove_weight ⟨z, hz⟩
/-- Equivalence between `f.seminorm ≤ C` and the uniform weighted derivative bound by `C`. -/
lemma seminorm_le_iff (f : DiskBlochSpace) {C : ℝ} :
    f.seminorm ≤ C ↔ ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ C :=
  ⟨fun h z hz ↦ (f.one_sub_sq_mul_norm_deriv_le_seminorm hz).trans h, fun h ↦ by
    have : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
    exact ciSup_le fun z ↦ h z.val z.property⟩
private lemma one_sub_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
private lemma linear_comb_weight_bound (a b : ℂ) (f g : DiskBlochSpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : (1 - ‖z‖ ^ 2) * ‖deriv (fun w ↦ a * f w + b * g w) z‖ ≤
      ‖a‖ * f.seminorm + ‖b‖ * g.seminorm := by
  have hdf := f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
  have hdg := g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
  rw [deriv_fun_add (hdf.const_mul a) (hdg.const_mul b),
    deriv_const_mul a hdf, deriv_const_mul b hdg]
  have htri : ‖a * deriv f z + b * deriv g z‖ ≤ ‖a‖ * ‖deriv f z‖ + ‖b‖ * ‖deriv g z‖ := by
    simpa [norm_mul] using norm_add_le (a * deriv f z) (b * deriv g z)
  nlinarith [mul_le_mul_of_nonneg_left htri (one_sub_sq_pos hz).le,
    mul_le_mul_of_nonneg_left (f.one_sub_sq_mul_norm_deriv_le_seminorm hz) (norm_nonneg a),
    mul_le_mul_of_nonneg_left (g.one_sub_sq_mul_norm_deriv_le_seminorm hz) (norm_nonneg b)]

/-- Zero element of `DiskBlochSpace`. -/
noncomputable instance instZero : Zero DiskBlochSpace where
  zero := ⟨0, differentiableOn_const 0, fun _ _ ↦ rfl, ⟨0, fun _ _ ↦ by simp⟩⟩
/-- Pointwise addition on `DiskBlochSpace`. -/
noncomputable instance instAdd : Add DiskBlochSpace where
  add f g := ⟨fun z ↦ f z + g z, f.differentiableOn.add g.differentiableOn,
    fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz, g.apply_eq_zero_of_notMem hz],
    ⟨f.seminorm + g.seminorm, fun _ hz ↦ by simpa using linear_comb_weight_bound 1 1 f g hz⟩⟩
/-- Pointwise negation on `DiskBlochSpace`. -/
noncomputable instance instNeg : Neg DiskBlochSpace where
  neg f := ⟨fun z ↦ -f z, f.differentiableOn.neg, fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz],
    ⟨f.seminorm, fun _ hz ↦ by
      rw [deriv.fun_neg, norm_neg]; exact f.one_sub_sq_mul_norm_deriv_le_seminorm hz⟩⟩
/-- Pointwise subtraction on `DiskBlochSpace`. -/
noncomputable instance instSub : Sub DiskBlochSpace where
  sub f g := ⟨fun z ↦ f z - g z, f.differentiableOn.sub g.differentiableOn,
    fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz, g.apply_eq_zero_of_notMem hz],
    ⟨f.seminorm + g.seminorm, fun _ hz ↦ by
      simpa [sub_eq_add_neg] using linear_comb_weight_bound 1 (-1) f g hz⟩⟩
/-- Pointwise `ℂ`-scalar multiplication on `DiskBlochSpace`. -/
noncomputable instance instSMulComplex : SMul ℂ DiskBlochSpace where
  smul c f := ⟨fun z ↦ c * f z, (differentiableOn_const c).mul f.differentiableOn,
    fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz],
    ⟨‖c‖ * f.seminorm, fun _ hz ↦ by simpa using linear_comb_weight_bound c 0 f f hz⟩⟩
/-- Pointwise `ℝ`-scalar multiplication on `DiskBlochSpace`. -/
noncomputable instance instSMulReal : SMul ℝ DiskBlochSpace where smul r f := (r : ℂ) • f
@[simp, grind =] lemma zero_apply (z : ℂ) : (0 : DiskBlochSpace) z = 0 := rfl
@[simp, grind =] lemma add_apply (f g : DiskBlochSpace) (z : ℂ) : (f + g) z = f z + g z := rfl
@[simp, grind =] lemma neg_apply (f : DiskBlochSpace) (z : ℂ) : (-f) z = -f z := rfl
@[simp, grind =] lemma sub_apply (f g : DiskBlochSpace) (z : ℂ) : (f - g) z = f z - g z := rfl
@[simp, grind =] lemma smul_apply (c : ℂ) (f : DiskBlochSpace) (z : ℂ) : (c • f) z = c * f z := rfl
@[simp, grind =] lemma real_smul_apply (r : ℝ) (f : DiskBlochSpace) (z : ℂ) :
    (r • f) z = (r : ℂ) * f z := rfl
/-- Additive commutative group structure on `DiskBlochSpace`. -/
noncomputable instance instAddCommGroup : AddCommGroup DiskBlochSpace where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext; exact add_comm _ _
private lemma seminorm_zero : (0 : DiskBlochSpace).seminorm = 0 :=
  le_antisymm ((seminorm_le_iff _).mpr fun _ _ ↦ by
    change (1 - _ ^ 2) * ‖deriv (fun _ : ℂ ↦ (0 : ℂ)) _‖ ≤ 0; simp) (seminorm_nonneg _)
private lemma seminorm_neg (f : DiskBlochSpace) : (-f).seminorm = f.seminorm := by
  simp only [seminorm_def]; congr 1; ext z
  change (1 - _ ^ 2) * ‖deriv (fun w ↦ -f w) z‖ = _; rw [deriv.fun_neg, norm_neg]
private lemma seminorm_add_le (f g : DiskBlochSpace) : (f + g).seminorm ≤ f.seminorm + g.seminorm :=
  (seminorm_le_iff _).mpr fun z hz ↦ by
    have hbd := linear_comb_weight_bound 1 1 f g hz
    rw [show (fun w ↦ (1 : ℂ) * f w + (1 : ℂ) * g w) = (f + g : ℂ → ℂ) from funext fun _ ↦ by simp,
      norm_one, one_mul, one_mul] at hbd; exact hbd

/-- Normed additive commutative group structure on `Complex.DiskBlochSpace`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup DiskBlochSpace where
  toAddCommGroup := instAddCommGroup
  norm f := ‖f 0‖ + f.seminorm; dist f g := ‖(-f + g) 0‖ + (-f + g).seminorm
  dist_self f := by simp [seminorm_zero]
  dist_comm f g := by rw [show -f + g = -(-g + f) by abel, neg_apply, norm_neg, seminorm_neg]
  dist_triangle f g h := by
    rw [show -f + h = (-f + g) + (-g + h) by abel, add_apply]
    linarith [norm_add_le ((-f + g) 0) ((-g + h) 0), seminorm_add_le (-f + g) (-g + h)]
  eq_of_dist_eq_zero {f g} h := by
    have h0 : (-f + g) 0 = 0 :=
      norm_eq_zero.mp (by linarith [norm_nonneg ((-f + g) 0), (-f + g).seminorm_nonneg])
    have hsem : (-f + g).seminorm = 0 :=
      by linarith [norm_nonneg ((-f + g) 0), (-f + g).seminorm_nonneg]
    exact neg_add_eq_zero.mp <| ext_on_ball fun z hz ↦
      (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
        (-f + g).differentiableOn (fun w hw ↦ norm_eq_zero.mp (le_antisymm
          (nonpos_of_mul_nonpos_right (((-f + g).one_sub_sq_mul_norm_deriv_le_seminorm hw).trans_eq
            hsem) (one_sub_sq_pos hw)) (norm_nonneg _))) hz (mem_ball_self one_pos)).trans h0
  dist_eq _ _ := rfl
/-- Homogeneity `(c • f).seminorm = ‖c‖ * f.seminorm`. -/
lemma seminorm_smul (c : ℂ) (f : DiskBlochSpace) : (c • f).seminorm = ‖c‖ * f.seminorm := by
  refine le_antisymm ((seminorm_le_iff _).mpr fun z hz ↦ by
    have hbd := linear_comb_weight_bound c 0 f f hz
    rw [show (fun w ↦ c * f w + 0 * f w) = (c • f : ℂ → ℂ) from funext fun _ ↦ by simp,
      norm_zero, zero_mul, add_zero] at hbd; exact hbd) ?_
  by_cases hc : c = 0; · simp [hc, seminorm_nonneg]
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rw [← le_div_iff₀' hcpos, seminorm_le_iff]; intro z hz; rw [le_div_iff₀' hcpos]
  have hd := deriv_const_mul c (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))
  exact (show ‖c‖ * ((1 - ‖z‖ ^ 2) * ‖deriv f z‖) = (1 - ‖z‖ ^ 2) * ‖deriv (c • f) z‖ by
    rw [show deriv (c • f) z = _ from hd, norm_mul]; ring).trans_le
    ((c • f).one_sub_sq_mul_norm_deriv_le_seminorm hz)

/-- Complex normed vector space structure on `Complex.DiskBlochSpace`. -/
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ DiskBlochSpace where
  one_smul _ := by ext; exact one_mul _
  mul_smul _ _ _ := by ext; exact mul_assoc _ _ _
  smul_zero _ := by ext; exact mul_zero _
  smul_add _ _ _ := by ext; exact mul_add _ _ _
  add_smul _ _ _ := by ext; exact add_mul _ _ _
  zero_smul _ := by ext; exact zero_mul _
  norm_smul_le c f := by
    change ‖(c • f) 0‖ + (c • f).seminorm ≤ ‖c‖ * (‖f 0‖ + f.seminorm)
    rw [smul_apply, norm_mul, seminorm_smul, mul_add]

/-- Real normed vector space structure on `Complex.DiskBlochSpace`. -/
noncomputable instance instNormedSpaceReal : NormedSpace ℝ DiskBlochSpace where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_assoc]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp
  add_smul _ _ _ := by ext; simp [add_mul]
  zero_smul _ := by ext; simp
  norm_smul_le r f := by
    change ‖(r : ℂ) • f‖ ≤ ‖r‖ * ‖f‖; simpa only [Complex.norm_real] using norm_smul_le (r : ℂ) f
/-- Compatibility of real and complex scalar multiplication on `DiskBlochSpace`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ DiskBlochSpace where
  smul_assoc _ _ _ := by ext; simp [Complex.real_smul, mul_assoc]
/-- Definitional unfolding of `‖f‖` on `DiskBlochSpace`. -/
lemma norm_def (f : DiskBlochSpace) :
    ‖f‖ = ‖f 0‖ + ⨆ z : ball (0 : ℂ) 1, (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv f z‖ := rfl
/-- Decomposition `‖f‖ = ‖f 0‖ + f.seminorm` on `DiskBlochSpace`. -/
lemma norm_eq_norm_zero_add_seminorm (f : DiskBlochSpace) : ‖f‖ = ‖f 0‖ + f.seminorm := rfl
/-- Pointwise weighted derivative bound `(1 - ‖z‖^2) * ‖deriv f z‖ ≤ ‖f‖ - ‖f 0‖`. -/
theorem one_sub_sq_mul_norm_deriv_le_sub (f : DiskBlochSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ ‖f‖ - ‖f 0‖ := by
  rw [norm_eq_norm_zero_add_seminorm, add_sub_cancel_left]
  exact f.one_sub_sq_mul_norm_deriv_le_seminorm hz
/-- Pointwise weighted derivative bound `(1 - ‖z‖^2) * ‖deriv f z‖ ≤ ‖f‖`. -/
theorem one_sub_sq_mul_norm_deriv_le (f : DiskBlochSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ ‖f‖ :=
  (f.one_sub_sq_mul_norm_deriv_le_sub hz).trans (sub_le_self _ (norm_nonneg _))
/-- Evaluation at `0` is bounded by `‖f‖`. -/
lemma norm_apply_zero_le (f : DiskBlochSpace) : ‖f 0‖ ≤ ‖f‖ := by
  rw [norm_eq_norm_zero_add_seminorm]; linarith [f.seminorm_nonneg]
/-- Characterization of `‖f‖ ≤ C` via weighted derivatives on `ball 0 1`. -/
theorem norm_le_iff (f : DiskBlochSpace) {C : ℝ} :
    ‖f‖ ≤ C ↔ ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ C - ‖f 0‖ := by
  rw [norm_eq_norm_zero_add_seminorm, ← le_sub_iff_add_le', f.seminorm_le_iff]

/-! ### Logarithmic growth bound and completeness -/
private lemma integral_one_div_one_sub_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ t in (0 : ℝ)..r, (1 - t ^ 2)⁻¹ = (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) r,
      HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x))) (1 - t ^ 2)⁻¹ t := by
    intro t ht; rw [uIcc_of_le hr0] at ht
    have h1p : 1 + t ≠ 0 := by linarith [ht.1]
    have h1m : 1 - t ≠ 0 := by linarith [ht.2.trans_lt hr1]
    have hrat : HasDerivAt (fun x : ℝ ↦ (1 + x) / (1 - x))
        ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t :=
      ((hasDerivAt_id t).const_add 1).div ((hasDerivAt_id t).const_sub 1) h1m
    convert (hrat.log (div_ne_zero h1p h1m)).const_mul (1 / 2 : ℝ) using 1
    field_simp [h1p, h1m, show 1 - t ^ 2 ≠ 0 by nlinarith [ht.1, ht.2.trans_lt hr1]]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le hr0]; exact ContinuousOn.inv₀ (continuous_const.sub (continuous_pow 2)
      |>.continuousOn) fun t ht ↦ by nlinarith [ht.1, ht.2.trans_lt hr1]))]; simp
private lemma logFactor_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < 1 + (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) := by
  linarith [Real.log_nonneg (show 1 ≤ (1 + r) / (1 - r) by rw [one_le_div (by linarith)]; linarith)]

/-- Sharp logarithmic interior growth bound on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_sub_zero_le_log_mul_seminorm (f : DiskBlochSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z - f 0‖ ≤ (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) * f.seminorm := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  by_cases hz0 : z = 0; · simp [hz0]
  have hzr : 0 < ‖z‖ := norm_pos_iff.mpr hz0; set u : ℂ := z / (‖z‖ : ℂ)
  have hu : ‖u‖ = 1 := by rw [norm_div, Complex.norm_of_nonneg hzr.le, div_self hzr.ne']
  have hpath : ∀ t ∈ uIcc (0 : ℝ) ‖z‖, (t : ℂ) * u ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [uIcc_of_le hzr.le] at ht; rw [mem_ball_zero_iff, norm_mul, hu, mul_one,
      Complex.norm_of_nonneg ht.1]; exact ht.2.trans_lt hz1
  let γ' : ℝ → ℂ := fun t ↦ deriv f ((t : ℂ) * u) * u
  have hγ'_cont : ContinuousOn γ' (uIcc (0 : ℝ) ‖z‖) := (f.analyticOnNhd.deriv.continuousOn.comp
    (Complex.continuous_ofReal.mul continuous_const).continuousOn hpath).mul continuousOn_const
  have hftc : ∫ t in (0 : ℝ)..‖z‖, γ' t = f z - f 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦
      (show HasDerivAt (fun s : ℂ ↦ f (s * u)) (γ' t) (t : ℂ) by
        simpa [Function.comp_def, γ'] using
          (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hpath t ht))).hasDerivAt.comp
            (t : ℂ) ((hasDerivAt_id (t : ℂ)).mul_const u)).comp_ofReal) hγ'_cont.intervalIntegrable]
    simp [mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hzr.ne'), u]
  calc ‖f z - f 0‖ = ‖∫ t in (0 : ℝ)..‖z‖, γ' t‖ := by rw [hftc]
    _ ≤ ∫ t in (0 : ℝ)..‖z‖, ‖γ' t‖ := intervalIntegral.norm_integral_le_integral_norm hzr.le
    _ ≤ ∫ t in (0 : ℝ)..‖z‖, f.seminorm * (1 - t ^ 2)⁻¹ :=
        intervalIntegral.integral_mono_on hzr.le hγ'_cont.norm.intervalIntegrable
          (ContinuousOn.intervalIntegrable (by
            rw [uIcc_of_le hzr.le]; exact continuousOn_const.mul (ContinuousOn.inv₀
              (continuous_const.sub (continuous_pow 2)).continuousOn fun t ht ↦ by
                nlinarith [ht.1, ht.2.trans_lt hz1]))) fun t ht ↦ by
            have hle := f.one_sub_sq_mul_norm_deriv_le_seminorm
              (hpath t (by rw [uIcc_of_le hzr.le]; exact ht))
            rw [norm_mul, hu, mul_one, Complex.norm_of_nonneg ht.1] at hle
            rw [show ‖γ' t‖ = ‖deriv f ((t : ℂ) * u)‖ by simp [γ', hu], ← div_eq_mul_inv,
              le_div_iff₀' (by nlinarith [ht.1, ht.2, hz1])]; exact hle
    _ = (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) * f.seminorm := by
        rw [intervalIntegral.integral_const_mul, integral_one_div_one_sub_sq hzr.le hz1, mul_comm]
/-- Interior logarithmic growth bound on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_apply_le_log_mul_norm (f : DiskBlochSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (1 + (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖))) * ‖f‖ := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hlog : 0 ≤ (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := mul_nonneg (by positivity)
    (Real.log_nonneg (by rw [one_le_div (by linarith)]; linarith [norm_nonneg z]))
  have htri : ‖f z‖ ≤ ‖f 0‖ + ‖f z - f 0‖ := by simpa using norm_add_le (f 0) (f z - f 0)
  nlinarith [f.norm_sub_zero_le_log_mul_seminorm hz, f.norm_apply_zero_le,
    mul_le_mul_of_nonneg_left (show f.seminorm ≤ ‖f‖ by
      rw [norm_eq_norm_zero_add_seminorm]; linarith [norm_nonneg (f 0)]) hlog]
/-- Uniform bound on compact discs `Metric.closedBall (0 : ℂ) R` (`R < 1`). -/
lemma norm_apply_le_of_mem_closedBall (f : DiskBlochSpace) {R : ℝ} (hR1 : R < 1)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    ‖f z‖ ≤ (1 + (1 / 2 : ℝ) * Real.log ((1 + R) / (1 - R))) * ‖f‖ := by
  have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
  have hrat : (1 + ‖z‖) / (1 - ‖z‖) ≤ (1 + R) / (1 - R) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith [norm_nonneg z]
  exact (f.norm_apply_le_log_mul_norm (mem_ball_zero_iff.mpr (hzR.trans_lt hR1))).trans
    (mul_le_mul_of_nonneg_right
      (by linarith [Real.log_le_log (div_pos (by linarith [norm_nonneg z]) (by linarith)) hrat])
      (norm_nonneg f))
/-- `Complex.DiskBlochSpace` is a complete metric space (hence a complex Banach space). -/
instance instCompleteSpace : CompleteSpace DiskBlochSpace := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt : ∀ z : ℂ, CauchySeq (fun n ↦ u n z) := fun z ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε; by_cases hz : z ∈ ball (0 : ℂ) 1
    · set C : ℝ := 1 + (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖))
      have hC : 0 < C := logFactor_pos (norm_nonneg z) (mem_ball_zero_iff.mp hz)
      obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hu) (ε / C) (div_pos hε hC)
      refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm, ← sub_apply]
      exact ((u m - u n).norm_apply_le_log_mul_norm hz).trans_lt <|
        (mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hN m hm n hn) hC).trans_eq
          (mul_div_cancel₀ ε hC.ne')
    · exact ⟨0, fun m _ n _ ↦ by
        simp [(u m).apply_eq_zero_of_notMem hz, (u n).apply_eq_zero_of_notMem hz, hε]⟩
  choose g hg using fun z ↦ cauchySeq_tendsto_of_complete (hpt z)
  have hg_zero : ∀ z, z ∉ ball (0 : ℂ) 1 → g z = 0 := fun z hz ↦ by
    have hlim := hg z; rw [show (fun n ↦ u n z) = fun _ ↦ (0 : ℂ) from
      funext fun n ↦ (u n).apply_eq_zero_of_notMem hz] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hloc : TendstoLocallyUniformlyOn (fun n z ↦ u n z) g atTop (ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]; intro K hKsub hKcomp
    rcases K.eq_empty_or_nonempty with rfl | hKne; · simp [TendstoUniformlyOn]
    obtain ⟨z₀, hz₀, hmax⟩ := hKcomp.exists_isMaxOn hKne continuous_norm.continuousOn
    have hR1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (hKsub hz₀)
    set C : ℝ := 1 + (1 / 2 : ℝ) * Real.log ((1 + ‖z₀‖) / (1 - ‖z₀‖))
    have hC : 0 < C := logFactor_pos (norm_nonneg z₀) hR1
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hu) (ε / (2 * C)) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn z hz
    have hle : ∀ m ≥ N, dist (u m z) (u n z) ≤ C * (ε / (2 * C)) := fun m hm ↦ by
      rw [dist_eq_norm, ← sub_apply]; exact ((u m - u n).norm_apply_le_of_mem_closedBall hR1
        (mem_closedBall_zero_iff.mpr (hmax hz))).trans
        (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using (hN m hm n hn).le) hC.le)
    exact ((le_of_tendsto ((hg z).dist tendsto_const_nhds) (Filter.eventually_atTop.mpr ⟨N, hle⟩))
      |>.trans_eq (by field_simp [hC.ne'])).trans_lt (half_lt_self hε)
  have hu_diff : ∀ᶠ n in atTop, DifferentiableOn ℂ (u n) (ball (0 : ℂ) 1) :=
    Eventually.of_forall fun n ↦ (u n).differentiableOn
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := hloc.differentiableOn hu_diff isOpen_ball
  have htail : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N,
      ‖g 0 - u m 0‖ +
        (⨆ z : ball (0 : ℂ) 1, (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv g z - deriv (u m) z‖) ≤ ε ∧
      ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv g z - deriv (u m) z‖ ≤ ε - ‖g 0 - u m 0‖ := by
    intro ε hε; obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hu) (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm ↦ ?_⟩; have hpt_b : ∀ z ∈ ball (0 : ℂ) 1,
        ‖g 0 - u m 0‖ + (1 - ‖z‖ ^ 2) * ‖deriv g z - deriv (u m) z‖ ≤ ε / 2 := fun z hz ↦ by
      refine le_of_tendsto ((((hg 0).sub tendsto_const_nhds).norm).add (tendsto_const_nhds.mul
        ((((hloc.deriv hu_diff isOpen_ball).tendsto_at hz).sub tendsto_const_nhds).norm)))
        (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have h1 := (u n - u m).one_sub_sq_mul_norm_deriv_le_sub hz
      rw [show ⇑(u n - u m) = fun y ↦ u n y - u m y from funext fun _ ↦ sub_apply _ _ _,
        deriv_fun_sub ((u n).differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))
          ((u m).differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))] at h1
      dsimp only [Function.comp_apply] at h1 ⊢
      linarith [show ‖u n - u m‖ < ε / 2 by simpa [dist_eq_norm] using hN n hn m hm]
    have : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
    have hsup := ciSup_le fun z : ball (0 : ℂ) 1 ↦ show
      (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv g z - deriv (u m) z‖ ≤ ε / 2 - ‖g 0 - u m 0‖ by
        linarith [hpt_b z.val z.property]
    exact ⟨by linarith, fun z hz ↦ by linarith [hpt_b z hz]⟩
  obtain ⟨N₀, hN₀⟩ := htail 1 one_pos
  let f : DiskBlochSpace := ⟨g, hg_diff, hg_zero, ⟨1 + (u N₀).seminorm, fun z hz ↦ by
    have htri : ‖deriv g z‖ ≤ ‖deriv g z - deriv (u N₀) z‖ + ‖deriv (u N₀) z‖ := by
      simpa using norm_add_le (deriv g z - deriv (u N₀) z) (deriv (u N₀) z)
    nlinarith [mul_le_mul_of_nonneg_left htri (one_sub_sq_pos hz).le, norm_nonneg (g 0 - u N₀ 0),
      (hN₀ N₀ le_rfl).2 z hz, (u N₀).one_sub_sq_mul_norm_deriv_le_seminorm hz]⟩⟩
  refine ⟨f, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε); refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_comm, dist_eq_norm, norm_eq_norm_zero_add_seminorm, sub_apply,
    show (f - u n).seminorm =
        ⨆ z : ball (0 : ℂ) 1, (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv g z - deriv (u n) z‖ by
      simp only [seminorm_def]; congr 1; ext z
      rw [show ⇑(f - u n) = fun y ↦ g y - u n y from funext fun _ ↦ sub_apply _ _ _,
        deriv_fun_sub (hg_diff.differentiableAt (isOpen_ball.mem_nhds z.property))
          ((u n).differentiableOn.differentiableAt (isOpen_ball.mem_nhds z.property))]]
  exact (hN n hn).1.trans_lt (half_lt_self hε)
/-! ### Bounded-analytic embedding, monomials, functionals, conjugation, and witnesses -/
private lemma hinfty_bloch_bound (f : HInftyBanachAlg (ball (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : (1 - ‖z‖ ^ 2) * ‖deriv (bcfZeroExtend f.val) z‖ ≤ ‖f‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hpos : 0 < ‖f‖ + ε := by linarith [norm_nonneg f]
  let gε : ℂ → ℂ := fun w ↦ bcfZeroExtend f.val w / ((‖f‖ + ε : ℝ) : ℂ)
  have hgε_maps : MapsTo gε (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w _ ↦ by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_of_nonneg hpos.le, div_lt_one hpos]
    linarith [norm_bcfZeroExtend_le_norm f w]
  have h1 : (1 - ‖z‖ ^ 2) * ‖deriv gε z‖ ≤ 1 := by
    have := (div_le_div_iff₀ (one_sub_sq_pos (hgε_maps hz)) (one_sub_sq_pos hz)).mp
      (TauCeti.norm_deriv_div_one_sub_norm_sq_le (f.property.div_const ((‖f‖ +
          ε : ℝ) : ℂ)) hgε_maps hz)
    nlinarith [norm_nonneg (gε z)]
  rw [show deriv gε z = deriv (bcfZeroExtend f.val) z / ((‖f‖ + ε : ℝ) : ℂ) by
    simp [gε, div_eq_mul_inv], norm_div, Complex.norm_of_nonneg hpos.le, mul_div_assoc',
    div_le_one hpos] at h1; exact h1
/-- Bounded-analytic embedding $H^\infty_b(\mathbb{D}) \hookrightarrow \mathscr{B}(\mathbb{D})$. -/
noncomputable def ofHInfty (f : HInftyBanachAlg (ball (0 : ℂ) 1)) : DiskBlochSpace :=
  mkOfDifferentiableOn (bcfZeroExtend f.val) (by exact f.property)
    (by exact ⟨‖f‖, fun _ hz ↦ hinfty_bloch_bound f hz⟩)
@[simp, grind =] lemma ofHInfty_apply_of_mem (f : HInftyBanachAlg (ball (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ofHInfty f z = f.val ⟨z, hz⟩ := by
  dsimp [ofHInfty]; rw [mkOfDifferentiableOn_of_mem _ _ _ hz, bcfZeroExtend_of_mem _ hz]
/-- Operator-norm bound `‖ofHInfty f‖ ≤ 2 * ‖f‖`. -/
theorem norm_ofHInfty_le (f : HInftyBanachAlg (ball (0 : ℂ) 1)) : ‖ofHInfty f‖ ≤ 2 * ‖f‖ := by
  have h0 : ‖ofHInfty f 0‖ ≤ ‖f‖ := by
    rw [ofHInfty_apply_of_mem f (mem_ball_self one_pos)]
    exact BoundedContinuousFunction.norm_coe_le_norm f.val ⟨0, mem_ball_self one_pos⟩
  have hsem : (ofHInfty f).seminorm ≤ ‖f‖ := (seminorm_le_iff _).mpr fun z hz ↦ by
    rw [ofHInfty, deriv_mkOfDifferentiableOn_of_mem _ _ _ hz]; exact hinfty_bloch_bound f hz
  rw [norm_eq_norm_zero_add_seminorm]; linarith
/-- Continuous linear embedding $H^\infty_b(\mathbb{D}) \hookrightarrow \mathscr{B}(\mathbb{D})$. -/
noncomputable def ofHInftyCLM : HInftyBanachAlg (ball (0 : ℂ) 1) →L[ℂ] DiskBlochSpace :=
  LinearMap.mkContinuous
    { toFun := ofHInfty, map_add' := fun _ _ ↦ ext_on_ball fun _ hz ↦ by simp [hz]
      map_smul' := fun _ _ ↦ ext_on_ball fun _ hz ↦ by simp [hz] } 2 norm_ofHInfty_le
@[simp, grind =] lemma ofHInftyCLM_apply (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ofHInftyCLM f = ofHInfty f := rfl
/-- The monomial $z \mapsto z^n$ in `Complex.DiskBlochSpace`. -/
noncomputable def monomial (n : ℕ) : DiskBlochSpace :=
  mkOfDifferentiableOn (fun z : ℂ ↦ z ^ n) ((differentiable_pow n).differentiableOn) <| by
    refine ⟨n, fun z hz ↦ ?_⟩
    rw [show deriv (fun w : ℂ ↦ w ^ n) z = (n : ℂ) * z ^ (n - 1) by simp,
      norm_mul, Complex.norm_natCast, norm_pow]
    exact (mul_le_mul (by nlinarith [norm_nonneg z])
      (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le)
        (Nat.cast_nonneg n)) (by positivity) zero_le_one).trans_eq (by ring)
/-- Definitional unfolding of `DiskBlochSpace.monomial`. -/
lemma monomial_def (n : ℕ) (z : ℂ) :
    monomial n z = by classical exact if z ∈ ball (0 : ℂ) 1 then z ^ n else 0 := rfl
@[simp, grind =] lemma monomial_apply_of_mem (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    monomial n z = z ^ n := mkOfDifferentiableOn_of_mem _ _ _ hz
/-- Nontriviality instance for `DiskBlochSpace`. -/
instance instNontrivial : Nontrivial DiskBlochSpace where
  exists_pair_ne := ⟨monomial 0, 0, fun h ↦ by
    have h0 := DFunLike.congr_fun h 0; simp [monomial_apply_of_mem 0 (mem_ball_self one_pos)] at h0⟩
@[simp] lemma norm_monomial_zero : ‖monomial 0‖ = 1 := by
  have hsem : (monomial 0).seminorm = 0 := le_antisymm ((seminorm_le_iff _).mpr fun _ hz ↦ by
    rw [monomial, deriv_mkOfDifferentiableOn_of_mem _ _ _ hz]; simp) (seminorm_nonneg _)
  rw [norm_eq_norm_zero_add_seminorm, monomial_apply_of_mem 0 (mem_ball_self one_pos),
    pow_zero, norm_one, hsem, add_zero]
@[simp] lemma norm_monomial_one : ‖monomial 1‖ = 1 := by
  have hsem : (monomial 1).seminorm = 1 := le_antisymm ((seminorm_le_iff _).mpr fun z hz ↦ by
      rw [monomial, deriv_mkOfDifferentiableOn_of_mem _ _ _ hz]
      simp only [pow_one, deriv_id'', norm_one, mul_one]; nlinarith [norm_nonneg z])
    (by have h0 := (monomial 1).one_sub_sq_mul_norm_deriv_le_seminorm (mem_ball_self one_pos)
        rw [show deriv (monomial 1) 0 = 1 by
          rw [monomial, deriv_mkOfDifferentiableOn_of_mem _ _ _ (mem_ball_self one_pos)]; simp]
          at h0; simpa using h0)
  rw [norm_eq_norm_zero_add_seminorm, monomial_apply_of_mem 1 (mem_ball_self one_pos),
    pow_one, norm_zero, hsem, zero_add]
/-- Continuous point evaluation functional $f \mapsto f(z)$ on `DiskBlochSpace`. -/
noncomputable def evalCLM {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : DiskBlochSpace →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f z, map_add' := fun f g ↦ add_apply f g z,
      map_smul' := fun c f ↦ smul_apply c f z }
    (1 + (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖))) (fun f ↦ f.norm_apply_le_log_mul_norm hz)
/-- Definitional unfolding of `DiskBlochSpace.evalCLM`. -/
lemma evalCLM_def {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (f : DiskBlochSpace) : evalCLM hz f = f z := rfl
@[simp, grind =] lemma evalCLM_apply {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (f : DiskBlochSpace) :
    evalCLM hz f = f z := rfl
/-- Continuous derivative evaluation functional $f \mapsto f'(z)$ on `DiskBlochSpace`. -/
noncomputable def derivEvalCLM {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : DiskBlochSpace →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f : DiskBlochSpace ↦ deriv f z,
      map_add' := fun f g ↦ deriv_fun_add
        (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))
        (g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)),
      map_smul' := fun c f ↦ deriv_const_mul c
        (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)) }
    (1 - ‖z‖ ^ 2)⁻¹ fun f ↦ by
      rw [inv_mul_eq_div, le_div_iff₀' (one_sub_sq_pos hz)]; exact f.one_sub_sq_mul_norm_deriv_le hz
/-- Definitional unfolding of `DiskBlochSpace.derivEvalCLM`. -/
lemma derivEvalCLM_def {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (f : DiskBlochSpace) :
    derivEvalCLM hz f = deriv f z := rfl
@[simp, grind =] lemma derivEvalCLM_apply {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (f : DiskBlochSpace) :
    derivEvalCLM hz f = deriv f z := rfl
private lemma norm_taylorCoeff_le (n : ℕ) (f : DiskBlochSpace) :
    ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0‖ ≤
      ((1 + (1 / 2 : ℝ) * Real.log 3) * 2 ^ n) * ‖f‖ := by
  have hR : (0 : ℝ) < 1 / 2 := by norm_num
  have hdiff : DiffContOnCl ℂ f (ball (0 : ℂ) (1 / 2)) :=
    (f.differentiableOn.mono (closedBall_subset_ball (by norm_num))).diffContOnCl_ball subset_rfl
  have hci : ∮ z in C(0, (1 / 2 : ℝ)), (z ^ (n + 1))⁻¹ * f z =
      (2 * π * I : ℂ) * ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) := by
    rw [show ∮ z in C(0, (1 / 2 : ℝ)), (z ^ (n + 1))⁻¹ * f z =
        (2 * π * I / n.factorial) * iteratedDeriv n f 0 by
      simpa only [sub_zero, one_div, smul_eq_mul] using
        hdiff.circleIntegral_one_div_sub_pow_smul n (mem_ball_self hR)]; ring
  have hbound : ∀ z ∈ sphere (0 : ℂ) (1 / 2),
      ‖(z ^ (n + 1))⁻¹ * f z‖ ≤ ((1 + (1 / 2 : ℝ) * Real.log 3) * 2 ^ (n + 1)) * ‖f‖ :=
    fun z hz ↦ by
      have hfz := f.norm_apply_le_of_mem_closedBall (by norm_num : (1 / 2 : ℝ) < 1)
        (sphere_subset_closedBall hz)
      rw [show (1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) = 3 by norm_num] at hfz
      have hz_norm : ‖z‖ = 1 / 2 := by simpa [mem_sphere_zero_iff_norm] using hz
      rw [norm_mul, norm_inv, norm_pow, hz_norm,
        show ((1 / 2 : ℝ) ^ (n + 1))⁻¹ = 2 ^ (n + 1) by rw [one_div, inv_pow, inv_inv]]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (n + 1)]
  rw [show (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 =
      (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, (1 / 2 : ℝ)), (z ^ (n + 1))⁻¹ * f z by
        rw [hci, inv_mul_cancel_left₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])],
    norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  exact (mul_le_mul_of_nonneg_left (circleIntegral.norm_integral_le_of_norm_le_const hR.le hbound)
    (by positivity)).trans_eq (by rw [pow_succ]; field_simp [Real.pi_pos.ne'])
/-- Continuous `n`-th Taylor coefficient functional $f \mapsto f^{(n)}(0) / n!$. -/
noncomputable def taylorCoeffCLM (n : ℕ) : DiskBlochSpace →L[ℂ] ℂ := LinearMap.mkContinuous
  { toFun := fun f : DiskBlochSpace ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
    map_add' := fun f g ↦ by
      change (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun w ↦ f w + g w) 0 = _
      rw [iteratedDeriv_fun_add ((f.differentiableOn.contDiffOn isOpen_ball).contDiffAt
          (isOpen_ball.mem_nhds (mem_ball_self one_pos)))
        ((g.differentiableOn.contDiffOn isOpen_ball).contDiffAt
          (isOpen_ball.mem_nhds (mem_ball_self one_pos))), mul_add]
    map_smul' := fun c f ↦ by
      have h : iteratedDeriv n (c • f) 0 = c * iteratedDeriv n f 0 := by
        change iteratedDeriv n (fun w ↦ c * f w) 0 = _; simp
      simp only [RingHom.id_apply, smul_eq_mul, h]; ring }
  ((1 + (1 / 2 : ℝ) * Real.log 3) * 2 ^ n) (by exact norm_taylorCoeff_le n)
/-- Definitional unfolding of `DiskBlochSpace.taylorCoeffCLM`. -/
lemma taylorCoeffCLM_def (n : ℕ) (f : DiskBlochSpace) :
    taylorCoeffCLM n f = (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 := rfl
/-- Pointwise evaluation formula for `DiskBlochSpace.taylorCoeffCLM`. -/
@[grind =] lemma taylorCoeffCLM_apply (n : ℕ) (f : DiskBlochSpace) :
    taylorCoeffCLM n f = (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 := rfl
@[simp] lemma taylorCoeffCLM_zero (f : DiskBlochSpace) : taylorCoeffCLM 0 f = f 0 := by
  simp [taylorCoeffCLM_apply]
@[simp] lemma taylorCoeffCLM_one (f : DiskBlochSpace) : taylorCoeffCLM 1 f = deriv f 0 := by
  simp [taylorCoeffCLM_apply]
/-- Power-series expansion of `f : DiskBlochSpace` on `ball 0 1`. -/
theorem hasSum_taylorCoeffCLM_mul_pow (f : DiskBlochSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffCLM n f * z ^ n) (f z) :=
  (Complex.hasSum_taylorSeries_on_ball f.differentiableOn hz).congr_fun fun _ ↦ by
    simp only [taylorCoeffCLM_apply, sub_zero, smul_eq_mul]; ring
/-- Equality of Taylor coefficients implies equality in `DiskBlochSpace`. -/
theorem ext_of_taylorCoeffCLM_eq {f g : DiskBlochSpace}
    (h : ∀ n : ℕ, taylorCoeffCLM n f = taylorCoeffCLM n g) : f = g :=
  ext_on_ball fun z hz ↦ ((f.hasSum_taylorCoeffCLM_mul_pow hz).congr_fun fun n ↦ by rw [h n]).unique
    (g.hasSum_taylorCoeffCLM_mul_pow hz)
@[simp] lemma taylorCoeffCLM_monomial (n k : ℕ) :
    taylorCoeffCLM n (monomial k) = if n = k then 1 else 0 := by
  rw [taylorCoeffCLM_apply, (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds (mem_ball_self one_pos),
        fun _ hz ↦ monomial_apply_of_mem k hz⟩).iteratedDeriv_eq n, iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst h; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  · simp
private lemma hasDerivAt_schwarzConj {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g (star z)) :
    HasDerivAt (fun w ↦ star (g (star w))) (star (deriv g (star z))) z := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have htend : Tendsto (fun t : ℂ ↦ star t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by have h0 : Tendsto (fun t : ℂ ↦ star t) (𝓝 (0 : ℂ)) (𝓝 (star (0 : ℂ))) :=
            (continuous_star (R := ℂ)).continuousAt.tendsto
          simpa using h0.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with t ht; simpa using ht)
  refine ((continuous_star (R := ℂ)).continuousAt.tendsto.comp
    ((hasDerivAt_iff_tendsto_slope_zero.mp hg.hasDerivAt).comp htend)).congr fun _ ↦ ?_
  simp only [Function.comp_apply, smul_eq_mul, star_def, map_mul, map_inv₀, map_sub,
    map_add, RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- Schwarz conjugation involution $f \mapsto (z \mapsto \overline{f(\overline{z})})$. -/
noncomputable def conjInvolutionFun (f : DiskBlochSpace) : DiskBlochSpace where
  toFun z := star (f (star z))
  differentiableOn' _ hz := by
    exact (hasDerivAt_schwarzConj (f.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (by simpa [mem_ball_zero_iff] using hz)))).differentiableAt
      |>.differentiableWithinAt
  eq_zero_of_notMem' _ hz := by
    rw [f.apply_eq_zero_of_notMem (by simpa [mem_ball_zero_iff] using hz), star_zero]
  satisfiesBlochBound' := by
    refine ⟨f.seminorm, fun z hz ↦ ?_⟩
    have hsz : star z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
    rw [(hasDerivAt_schwarzConj
      (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hsz))).deriv, norm_star]
    simpa [norm_star] using f.one_sub_sq_mul_norm_deriv_le_seminorm hsz
@[simp, grind =] lemma conjInvolutionFun_apply (f : DiskBlochSpace) (z : ℂ) :
    conjInvolutionFun f z = star (f (star z)) := rfl
/-- The Schwarz conjugation involution preserves the Bloch norm. -/
theorem norm_conjInvolutionFun (f : DiskBlochSpace) : ‖conjInvolutionFun f‖ = ‖f‖ := by
  have hle_dir : ∀ g : DiskBlochSpace, (conjInvolutionFun g).seminorm ≤ g.seminorm := fun g ↦
    (seminorm_le_iff _).mpr fun z hz ↦ by
      have hsz : star z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
      rw [show (conjInvolutionFun g : ℂ → ℂ) = fun w ↦ star (g (star w)) from rfl,
        (hasDerivAt_schwarzConj (g.differentiableOn.differentiableAt
          (isOpen_ball.mem_nhds hsz))).deriv, norm_star]
      simpa [norm_star] using g.one_sub_sq_mul_norm_deriv_le_seminorm hsz
  have hsem : (conjInvolutionFun f).seminorm = f.seminorm := le_antisymm (hle_dir f)
    (by simpa [show conjInvolutionFun (conjInvolutionFun f) = f by ext; simp] using
      hle_dir (conjInvolutionFun f))
  rw [norm_eq_norm_zero_add_seminorm, norm_eq_norm_zero_add_seminorm, hsem]; simp
/-- Bundled isometric conjugate-linear involution `f ↦ (z ↦ star (f (star z)))`. -/
noncomputable def conjInvolution : DiskBlochSpace ≃ₗᵢ[ℝ] DiskBlochSpace where
  toFun := conjInvolutionFun
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun := conjInvolutionFun
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  norm_map' := norm_conjInvolutionFun
@[simp, grind =] lemma conjInvolution_apply (f : DiskBlochSpace) (z : ℂ) :
    conjInvolution f z = star (f (star z)) := rfl
/-- Conjugate-linearity of `conjInvolution`. -/
lemma conjInvolution_smul (c : ℂ) (f : DiskBlochSpace) :
    conjInvolution (c • f) = star c • conjInvolution f := by ext; simp
@[simp] lemma conjInvolution_symm : conjInvolution.symm = conjInvolution := rfl
/-- Explicit unbounded witness in `DiskBlochSpace`: `z ↦ -Complex.log (1 - z)`. -/
noncomputable def negLogOneSub : DiskBlochSpace :=
  mkOfDifferentiableOn (fun z : ℂ ↦ -Complex.log (1 - z))
    (by intro z hz
        have hslit : 1 - z ∈ slitPlane := Or.inl (by
          simp only [sub_re, one_re]; linarith [mem_ball_zero_iff.mp hz, Complex.re_le_norm z])
        exact ((Complex.hasDerivAt_log hslit).comp z
          ((hasDerivAt_id z).const_sub 1)).fun_neg.differentiableAt.differentiableWithinAt)
    (by refine ⟨2, fun z hz ↦ ?_⟩
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        have hslit : 1 - z ∈ slitPlane := Or.inl (by
          simp only [sub_re, one_re]; linarith [Complex.re_le_norm z])
        rw [show deriv (fun w : ℂ ↦ -Complex.log (1 - w)) z = (1 - z)⁻¹ by
          simpa [Function.comp_def] using
            ((Complex.hasDerivAt_log hslit).comp z ((hasDerivAt_id z).const_sub 1)).fun_neg.deriv,
          norm_inv, ← div_eq_mul_inv]
        have hden : 1 - ‖z‖ ≤ ‖1 - z‖ := by simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) z
        rw [div_le_iff₀ (lt_of_lt_of_le (sub_pos.mpr hz1) hden),
          show 1 - ‖z‖ ^ 2 = (1 + ‖z‖) * (1 - ‖z‖) by ring]; nlinarith [norm_nonneg z])
@[simp, grind =] lemma negLogOneSub_apply_of_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    negLogOneSub z = -Complex.log (1 - z) := mkOfDifferentiableOn_of_mem _ _ _ hz
/-- `negLogOneSub` is genuinely unbounded on `Metric.ball (0 : ℂ) 1`. -/
theorem not_bddAbove_norm_negLogOneSub :
    ¬ BddAbove ((fun z ↦ ‖negLogOneSub z‖) '' ball (0 : ℂ) 1) := by
  rintro ⟨M, hM⟩; let r : ℝ := 1 - Real.exp (-(max M 0 + 1))
  have hexp_pos : 0 < Real.exp (-(max M 0 + 1)) := Real.exp_pos _
  have hexp_lt : Real.exp (-(max M 0 + 1)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [le_max_right M 0])
  have hr_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by dsimp only [r]; linarith)]
    dsimp only [r]; linarith
  have hle : ‖negLogOneSub (r : ℂ)‖ ≤ M := hM ⟨(r : ℂ), hr_mem, rfl⟩
  rw [negLogOneSub_apply_of_mem hr_mem, norm_neg,
    show (1 : ℂ) - (r : ℂ) = ((Real.exp (-(max M 0 + 1)) : ℝ) : ℂ) by simp [r],
    ← Complex.ofReal_log hexp_pos.le, Real.log_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_neg, abs_of_pos (by linarith [le_max_right M 0])] at hle; linarith [le_max_left M 0]
/-- Non-example witness: `z ↦ (1 - z)⁻¹` fails `SatisfiesBlochBound`. -/
theorem not_satisfiesBlochBound_inv_one_sub : ¬ SatisfiesBlochBound (fun z : ℂ ↦ (1 - z)⁻¹) := by
  rintro ⟨C, hC⟩; let K : ℝ := max C 0 + 2
  have hK : 2 ≤ K := by dsimp only [K]; linarith [le_max_right C 0]
  let r : ℝ := 1 - K⁻¹
  have hr0 : 0 ≤ r := by
    have : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith); dsimp only [r]; linarith
  have h1mr : (1 : ℂ) - (r : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    dsimp only [r]; linarith [inv_pos.mpr (by linarith : (0 : ℝ) < K)]
  have hle := hC (r : ℂ) (by rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0]
                             exact sub_lt_self 1 (inv_pos.mpr (by linarith)))
  rw [show deriv (fun w : ℂ ↦ (1 - w)⁻¹) (r : ℂ) = ((1 - (r : ℂ)) ^ 2)⁻¹ by
      simpa [neg_div, neg_neg, one_div] using
        (((hasDerivAt_id (r : ℂ)).const_sub 1).fun_inv h1mr).deriv,
    norm_inv, norm_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_of_nonneg (by dsimp only [r]; linarith [inv_pos.mpr (by linarith : (0 : ℝ) < K)] :
      (0 : ℝ) ≤ 1 - r), Complex.norm_of_nonneg hr0,
    show (1 - r ^ 2) * ((1 - r) ^ 2)⁻¹ = (1 + r) / (1 - r) by
      field_simp [show 1 - r ≠ 0 by dsimp only [r]; linarith [inv_pos.mpr (by linarith : 0 < K)]]
      ring,
    show 1 - r = K⁻¹ by dsimp only [r]; ring, div_inv_eq_mul] at hle; nlinarith [le_max_left C 0]
end DiskBlochSpace
end BasicDefs

/-! ### Pre-Bergman analytic core of Bloch–Bergman duality -/
section BlochBergmanCore
/-- Normalized Lebesgue area measure $dA(z) = \frac{1}{\pi}\,dx\,dy$ on `Metric.ball (0 : ℂ) 1`. -/
noncomputable def diskArea : Measure ℂ :=
  ENNReal.ofReal Real.pi⁻¹ • volume.restrict (ball (0 : ℂ) 1)
/-- Definitional unfolding of `diskArea`. -/
lemma diskArea_def : diskArea = ENNReal.ofReal Real.pi⁻¹ • volume.restrict (ball (0 : ℂ) 1) := rfl
/-- `diskArea` is a probability measure on `ℂ`. -/
instance isProbabilityMeasure_diskArea : IsProbabilityMeasure diskArea where
  measure_univ := by
    rw [diskArea_def, FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply_univ,
      Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul, smul_eq_mul,
      ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
      inv_mul_cancel₀ Real.pi_pos.ne', ENNReal.ofReal_one]
private lemma diskArea_ae_mem_ball : ∀ᵐ z ∂diskArea, z ∈ ball (0 : ℂ) 1 := by
  rw [ae_iff, diskArea_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_ball,
    show {a : ℂ | a ∉ ball (0 : ℂ) 1} ∩ ball (0 : ℂ) 1 = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.1 h.2, measure_empty, mul_zero]
private lemma diskArea_restrict_real_le_one (s : Set ℂ) : (diskArea.restrict s).real univ ≤ 1 := by
  rw [Measure.real_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using (Measure.restrict_apply_le s univ).trans_eq (measure_univ (μ := diskArea)))
private lemma diskArea_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℂ → E) : ∫ z, F z ∂diskArea = Real.pi⁻¹ • ∫ z in ball (0 : ℂ) 1, F z := by
  rw [diskArea_def, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le)]
private lemma diskArea_setIntegral_ball_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR1 : R ≤ 1) (F : ℂ → E) :
    ∫ z in ball (0 : ℂ) R, F z ∂diskArea = Real.pi⁻¹ • ∫ z in ball (0 : ℂ) R, F z := by
  rw [diskArea_def, Measure.restrict_smul, Measure.restrict_restrict_of_subset
    (ball_subset_ball hR1), integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le)]
private lemma integrable_diskArea_of_bdd {F : ℂ → ℂ}
    (hmeas : AEStronglyMeasurable F (volume.restrict (ball (0 : ℂ) 1))) {C : ℝ}
    (hbdd : ∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ ≤ C) : Integrable F diskArea :=
  (Integrable.mono' (integrableOn_const (hs := measure_ball_lt_top.ne) (C := C)) hmeas (by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz using hbdd z hz)).smul_measure
    ENNReal.ofReal_ne_top
private lemma integrableOn_ball_diskArea_of_continuousOn {R : ℝ} (hR1 : R ≤ 1) {F : ℂ → ℂ}
    (hF : ContinuousOn F (closedBall (0 : ℂ) R)) : IntegrableOn F (ball (0 : ℂ) R) diskArea := by
  rw [IntegrableOn, diskArea_def, Measure.restrict_smul,
    Measure.restrict_restrict_of_subset (ball_subset_ball hR1)]
  exact ((hF.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall).smul_measure ENNReal.ofReal_ne_top
private lemma integral_tsum_of_ae_bound {μ : Measure ℂ} [IsFiniteMeasure μ] (hμ : μ.real univ ≤ 1)
    {F : ℕ → ℂ → ℂ} {M : ℕ → ℝ} (hF_int : ∀ k, Integrable (F k) μ)
    (hM_nn : ∀ k, 0 ≤ M k) (hF_bd : ∀ k, ∀ᵐ z ∂μ, ‖F k z‖ ≤ M k) (hM_sum : Summable M) :
    ∫ z, ∑' k, F k z ∂μ = ∑' k, ∫ z, F k z ∂μ :=
  (integral_tsum_of_summable_integral_norm hF_int <|
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦
      ((integral_mono_ae (hF_int k).norm (integrable_const _) (hF_bd k)).trans_eq
        (by rw [integral_const, smul_eq_mul])).trans <|
        (mul_le_mul_of_nonneg_right hμ (hM_nn k)).trans_eq (one_mul _)) hM_sum).symm
private lemma norm_one_sub_star_mul_ge {w z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - ‖w‖ ≤ ‖1 - star w * z‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (star w * z); rw [norm_one, norm_mul, norm_star] at h
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg w, norm_nonneg z]
private lemma tendsto_rseq_one : Tendsto (fun k : ℕ ↦ 1 - (k + 2 : ℝ)⁻¹) atTop (𝓝 (1 : ℝ)) := by
  have h1 : Tendsto (fun k : ℕ ↦ (k + 2 : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using tendsto_const_nhds.sub h1
private lemma rseq_pos (k : ℕ) : (0 : ℝ) < 1 - (k + 2 : ℝ)⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
private lemma rseq_lt_one (k : ℕ) : 1 - (k + 2 : ℝ)⁻¹ < 1 := sub_lt_self 1 (by positivity)
private lemma tendsto_setIntegral_ball_diskArea {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℂ → E} {C : ℝ} (hF : ContinuousOn F (ball (0 : ℂ) 1))
    (hbdd : ∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ ≤ C) :
    Tendsto (fun k : ℕ ↦ ∫ z in ball (0 : ℂ) (1 - (k + 2 : ℝ)⁻¹), F z ∂diskArea)
      atTop (𝓝 (∫ z, F z ∂diskArea)) := by
  have hC : 0 ≤ C := (norm_nonneg (F 0)).trans (hbdd 0 (mem_ball_self one_pos))
  simp_rw [← integral_indicator measurableSet_ball]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun _ ↦ ((hF.aestronglyMeasurable measurableSet_ball).smul_measure _).indicator
      measurableSet_ball) (integrable_const _) (fun k ↦ by
      filter_upwards [diskArea_ae_mem_ball] with z hz
      by_cases hzr : z ∈ ball (0 : ℂ) (1 - (k + 2 : ℝ)⁻¹)
      · rw [Set.indicator_of_mem hzr]; exact hbdd z hz
      · rw [Set.indicator_of_notMem hzr, norm_zero]; exact hC) (by
      filter_upwards [diskArea_ae_mem_ball] with z hz; refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_rseq_one.eventually (Ioi_mem_nhds (mem_ball_zero_iff.mp hz))] with k h
      exact (Set.indicator_of_mem (mem_ball_zero_iff.mpr h) _).symm)
private lemma integral_ball_polar_of_continuousOn {R : ℝ} (hR : 0 ≤ R) (F : ℂ → ℂ)
    (hF : ContinuousOn F (closedBall (0 : ℂ) R)) : ∫ z in ball (0 : ℂ) R, F z =
      ∫ r in (0 : ℝ)..R, (r : ℂ) * ∫ θ in (-π)..π, F ((r : ℂ) * exp ((θ : ℂ) * I)) := by
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm]
  have hind : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      p.1 • (ball (0 : ℂ) R).indicator F (Complex.polarCoord.symm p) =
      (Ioo (0 : ℝ) R ×ˢ Ioo (-π) π).indicator
        (fun q : ℝ × ℝ ↦ (q.1 : ℂ) * F ((q.1 : ℂ) * exp ((q.2 : ℂ) * I))) p := by
    rintro ⟨r, θ⟩ ⟨hr0, hθ⟩
    have hpol : Complex.polarCoord.symm (r, θ) = (r : ℂ) * exp ((θ : ℂ) * I) := by
      rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
    by_cases hrR : r < R
    · have h2 : (r, θ) ∈ Ioo (0 : ℝ) R ×ˢ Ioo (-π) π := ⟨⟨hr0, hrR⟩, hθ⟩
      rw [Set.indicator_of_mem (by rwa [mem_ball_zero_iff, hnorm]),
        Set.indicator_of_mem h2, hpol, Complex.real_smul]
    · have h2 : (r, θ) ∉ Ioo (0 : ℝ) R ×ˢ Ioo (-π) π := fun h ↦ hrR h.1.2
      rw [Set.indicator_of_notMem (by rwa [mem_ball_zero_iff, hnorm]),
        Set.indicator_of_notMem h2, smul_zero]
  change ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      p.1 • (ball (0 : ℂ) R).indicator F (Complex.polarCoord.symm p) = _
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hind,
    setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    show (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) ∩ (Ioo (0 : ℝ) R ×ˢ Ioo (-π) π) =
      Ioo (0 : ℝ) R ×ˢ Ioo (-π) π from inter_eq_right.mpr (prod_mono (fun _ h ↦ h.1) subset_rfl)]
  have hint_prod : IntegrableOn (fun q : ℝ × ℝ ↦ (q.1 : ℂ) * F ((q.1 : ℂ) * exp ((q.2 : ℂ) * I)))
      (Ioo (0 : ℝ) R ×ˢ Ioo (-π) π) volume :=
    (((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
      (hF.comp ((Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
          continuous_const))).continuousOn fun q hq ↦ by
        simp only [mem_closedBall_zero_iff, Pi.mul_apply, Function.comp_apply, norm_mul,
          Complex.norm_of_nonneg hq.1.1, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hq.1.2)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    MeasureTheory.setIntegral_prod _ hint_prod]
  simp_rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
    intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo, integral_const_mul]
private lemma integral_star_exp_mul_exp (m n : ℕ) :
    ∫ θ in (-π)..π, (star (exp ((θ : ℂ) * I))) ^ m * (exp ((θ : ℂ) * I)) ^ n =
      if m = n then (2 * π : ℂ) else 0 := by
  have heq : ∀ θ : ℝ, (star (exp ((θ : ℂ) * I))) ^ m * (exp ((θ : ℂ) * I)) ^ n =
      exp ((((n : ℤ) - m : ℤ) * I) * (θ : ℂ)) := fun θ ↦ by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, ← exp_natCast_mul, ← exp_natCast_mul, ← Complex.exp_add]; congr 1
    push_cast; ring
  simp_rw [heq]; split_ifs with hmn
  · subst hmn; simp; ring
  · rw [integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (by omega)))
      Complex.I_ne_zero), show (((n : ℤ) - m : ℤ) * I) * (π : ℂ) = (((n : ℤ) - m : ℤ) * I) *
        ((-π : ℝ) : ℂ) + ((n : ℤ) - m : ℤ) * (2 * π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]
private lemma integral_ball_star_pow_mul_pow {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (m n : ℕ) :
    ∫ z in ball (0 : ℂ) R, star (z ^ m) * z ^ n ∂diskArea =
      if m = n then (R : ℂ) ^ (2 * n + 2) / (n + 1 : ℂ) else 0 := by
  rw [diskArea_setIntegral_ball_eq hR1, integral_ball_polar_of_continuousOn hR0 _ (by fun_prop)]
  have hinner : ∀ r : ℝ, ∫ θ in (-π)..π,
      star (((r : ℂ) * exp ((θ : ℂ) * I)) ^ m) * ((r : ℂ) * exp ((θ : ℂ) * I)) ^ n = (r : ℂ) ^
        (m + n) * ∫ θ in (-π)..π, (star (exp ((θ : ℂ) * I))) ^ m * (exp ((θ : ℂ) * I)) ^ n :=
    fun r ↦ by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ
      rw [mul_pow, mul_pow, star_mul', star_pow, star_pow, Complex.star_def, Complex.conj_ofReal,
        pow_add]; ring
  simp_rw [hinner, integral_star_exp_mul_exp]; split_ifs with hmn
  · subst hmn
    simp_rw [show ∀ r : ℝ, (r : ℂ) * ((r : ℂ) ^ (m + m) * (2 * π : ℂ)) =
        (2 * π : ℂ) * ((r ^ (2 * m + 1) : ℝ) : ℂ) from fun r ↦ by
          rw [Complex.ofReal_pow, show 2 * m + 1 = m + m + 1 by omega, pow_succ]; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_pow]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne',
      show (m : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero m,
      show (2 * (m : ℂ) + 1 + 1) ≠ 0 by exact_mod_cast (by omega : 2 * m + 2 ≠ 0)]; ring
  · simp

/-- The bounded Bloch–Bergman duality weight
`(1 - ‖z‖ ^ 2) * (2 * f z + z * deriv f z)` for `z ∈ Metric.ball (0 : ℂ) 1` (and `0` outside). -/
noncomputable def blochBergmanWeight (f : DiskBlochSpace) (z : ℂ) : ℂ :=
  by classical exact if z ∈ ball (0 : ℂ) 1 then
    ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (2 * f z + z * deriv f z) else 0
/-- Definitional unfolding of `blochBergmanWeight`. -/
lemma blochBergmanWeight_def (f : DiskBlochSpace) (z : ℂ) : blochBergmanWeight f z =
    by classical exact if z ∈ ball (0 : ℂ) 1 then
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (2 * f z + z * deriv f z) else 0 := rfl
@[simp, grind =] lemma blochBergmanWeight_of_mem (f : DiskBlochSpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    blochBergmanWeight f z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (2 * f z + z * deriv f z) := by
  classical simp [blochBergmanWeight_def, hz]
@[simp, grind =] lemma blochBergmanWeight_of_notMem (f : DiskBlochSpace) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : blochBergmanWeight f z = 0 := by
  classical simp [blochBergmanWeight_def, hz]
/-- Global uniform bound `‖blochBergmanWeight f z‖ ≤ 7 * ‖f‖` for all `z : ℂ`. -/
theorem norm_blochBergmanWeight_le (f : DiskBlochSpace) (z : ℂ) :
    ‖blochBergmanWeight f z‖ ≤ 7 * ‖f‖ := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [blochBergmanWeight_of_mem f hz]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz; have h1m : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
    have h1msq : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hwt_log : (1 - ‖z‖ ^ 2) * (1 + (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖))) ≤ 3 := by
      have hlog : Real.log ((1 + ‖z‖) / (1 - ‖z‖)) ≤ 2 * ‖z‖ / (1 - ‖z‖) :=
        (Real.log_le_sub_one_of_pos (div_pos (by linarith [norm_nonneg z]) h1m)).trans_eq
          (by field_simp [h1m.ne']; ring)
      have h1 : (1 - ‖z‖ ^ 2) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) ≤ 2 * ‖z‖ * (1 + ‖z‖) :=
        (mul_le_mul_of_nonneg_left hlog h1msq).trans_eq (by field_simp [h1m.ne']; ring)
      nlinarith [norm_nonneg z]
    have hf_wt : (1 - ‖z‖ ^ 2) * ‖f z‖ ≤ 3 * ‖f‖ :=
      (mul_le_mul_of_nonneg_left (f.norm_apply_le_log_mul_norm hz) h1msq).trans <| by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hwt_log (norm_nonneg f)
    have hd_wt : (1 - ‖z‖ ^ 2) * ‖z * deriv f z‖ ≤ ‖f‖ := by
      rw [norm_mul, show (1 - ‖z‖ ^ 2) * (‖z‖ * ‖deriv f z‖) = ‖z‖ * ((1 - ‖z‖ ^ 2) * ‖deriv f z‖)
        by ring]; exact (mul_le_mul hz1.le (f.one_sub_sq_mul_norm_deriv_le hz)
        (mul_nonneg h1msq (norm_nonneg _)) zero_le_one).trans_eq (one_mul _)
    rw [norm_mul, Complex.norm_of_nonneg h1msq]
    have htri : ‖2 * f z + z * deriv f z‖ ≤ 2 * ‖f z‖ + ‖z * deriv f z‖ := by
      simpa [norm_mul, Complex.norm_ofNat] using norm_add_le (2 * f z) (z * deriv f z)
    nlinarith [mul_le_mul_of_nonneg_left htri h1msq]
  · rw [blochBergmanWeight_of_notMem f hz, norm_zero]; positivity
/-- Continuity of `blochBergmanWeight f` on `ball 0 1`. -/
lemma continuousOn_blochBergmanWeight (f : DiskBlochSpace) :
    ContinuousOn (blochBergmanWeight f) (ball (0 : ℂ) 1) :=
  ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_norm.pow 2))).continuousOn.mul
    ((continuousOn_const.mul f.differentiableOn.continuousOn).add
      (continuousOn_id.mul f.analyticOnNhd.deriv.continuousOn))).congr
    fun _ hz ↦ blochBergmanWeight_of_mem f hz
/-- Integral bound for the Bloch–Bergman duality pairing. -/
theorem norm_integral_star_blochBergmanWeight_mul_le (f : DiskBlochSpace) {g : ℂ → ℂ}
    (hg : Integrable g diskArea) :
    ‖∫ z, star (blochBergmanWeight f z) * g z ∂diskArea‖ ≤ 7 * ‖f‖ * ∫ z, ‖g z‖ ∂diskArea :=
  (norm_integral_le_integral_norm _).trans <|
    (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) (hg.norm.const_mul _)
      (Eventually.of_forall fun z ↦ by
        dsimp only; rw [norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_right (norm_blochBergmanWeight_le f z) (norm_nonneg _))).trans_eq
      (integral_const_mul _ _)
private lemma summable_norm_mul_pow_of_hasSum {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hhas : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ n) (f z))
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) : Summable fun n : ℕ ↦ ‖c n‖ * R ^ n := by
  have hρ0 : 0 < (R + 1) / 2 := by linarith
  have hlim := (hhas (((R + 1) / 2 : ℝ) : ℂ) (by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hρ0.le]; linarith)).summable.tendsto_atTop_zero
    |>.norm
  rw [norm_zero] at hlim; obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 one_pos
  let C : ℝ := max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    fun n ↦ ‖c n * (((R + 1) / 2 : ℝ) : ℂ) ^ n‖)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (div_nonneg hR0 hρ0.le)
      ((div_lt_one hρ0).mpr (by linarith))).mul_left C)
  have hcn : ‖c n‖ * ((R + 1) / 2) ^ n ≤ C := by
    rw [← Complex.norm_of_nonneg hρ0.le, ← norm_pow, ← norm_mul]; by_cases h : n < N + 1
    · exact (Finset.le_sup' (fun k ↦ ‖c k * (((R + 1) / 2 : ℝ) : ℂ) ^ k‖)
        (Finset.mem_range.mpr h)).trans (le_max_right _ _)
    · have hlt := hN n (by omega); rw [Real.dist_eq, sub_zero] at hlt
      exact ((le_abs_self _).trans hlt.le).trans (le_max_left _ _)
  rw [show R ^ n = ((R + 1) / 2) ^ n * (R / ((R + 1) / 2)) ^ n by
    rw [← mul_pow, mul_div_cancel₀ R hρ0.ne'], ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcn (by positivity)
private lemma hasSum_taylorCoeff_on_ball {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0) * z ^ n) (g z) :=
  (Complex.hasSum_taylorSeries_on_ball hg hz).congr_fun fun _ ↦ by
    simp only [sub_zero, smul_eq_mul]; ring
private lemma hasSum_eulerOp_taylor (f : DiskBlochSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ ((k + 2 : ℕ) : ℂ) * DiskBlochSpace.taylorCoeffCLM k f * z ^ k)
      (2 * f z + z * deriv f z) := by
  have hderiv_fps : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) *
      DiskBlochSpace.taylorCoeffCLM (k + 1) f * z ^ k) (deriv f z) :=
    (Complex.hasSum_taylorSeries_on_ball f.analyticOnNhd.deriv.differentiableOn hz).congr_fun
      fun k ↦ by
        rw [DiskBlochSpace.taylorCoeffCLM_apply, iteratedDeriv_succ', Nat.factorial_succ,
          Nat.cast_mul, sub_zero, smul_eq_mul, smul_eq_mul]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
          Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)]
  have hz_deriv : HasSum (fun k : ℕ ↦ (k : ℂ) * DiskBlochSpace.taylorCoeffCLM k f * z ^ k)
      (z * deriv f z) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    exact (hderiv_fps.mul_left z).congr_fun fun _ ↦ by rw [pow_succ]; ring
  exact (((f.hasSum_taylorCoeffCLM_mul_pow hz).mul_left (2 : ℂ)).add hz_deriv).congr_fun fun _ ↦ by
    push_cast; ring
private lemma integral_ball_star_hasSum_mul_pow {f : ℂ → ℂ} {a : ℕ → ℂ} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hfa : ∀ z ∈ ball (0 : ℂ) r, HasSum (fun m : ℕ ↦ a m * z ^ m) (f z))
    (ha_sum : Summable fun m : ℕ ↦ ‖a m‖ * r ^ m) (n : ℕ) :
    ∫ z in ball (0 : ℂ) r, star (f z) * z ^ n ∂diskArea =
      star (a n) * ((r : ℂ) ^ (2 * n + 2) / (n + 1 : ℂ)) := by
  let μ := diskArea.restrict (ball (0 : ℂ) r)
  let F : ℕ → ℂ → ℂ := fun m z ↦ star (a m) * (star (z ^ m) * z ^ n)
  have hF_int : ∀ m : ℕ, Integrable (F m) μ := fun m ↦
    (integrable_diskArea_of_bdd (by fun_prop) (C := ‖star (a m)‖) fun z hz ↦ by
      simp only [F, norm_mul, norm_star, norm_pow]
      have h1 : ‖z‖ ^ m * ‖z‖ ^ n ≤ 1 := by
        nlinarith [pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le (n := m),
          pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le (n := n),
          pow_nonneg (norm_nonneg z) m]
      nlinarith [norm_nonneg (a m)]).integrableOn
  have hsf : ∀ z ∈ ball (0 : ℂ) r, star (f z) * z ^ n = ∑' m : ℕ, F m z := fun z hz ↦ by
    rw [Complex.star_def,
      ← (((hfa z hz).map (starRingEnd ℂ) continuous_conj).mul_right (z ^ n)).tsum_eq]
    congr 1; ext m; simp [F, mul_assoc]
  rw [setIntegral_congr_fun measurableSet_ball hsf]; change ∫ z, ∑' m : ℕ, F m z ∂μ = _
  rw [integral_tsum_of_ae_bound (diskArea_restrict_real_le_one _) hF_int
    (M := fun m ↦ ‖a m‖ * r ^ m) (fun _ ↦ by positivity) (fun m ↦ by
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      simp only [F, norm_mul, norm_star, norm_pow]; exact mul_le_mul_of_nonneg_left
        ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le m)
          (pow_le_one₀ (norm_nonneg z) ((mem_ball_zero_iff.mp hz).trans hr1).le)
          (by positivity) (by positivity)).trans_eq (mul_one _)) (norm_nonneg _)) ha_sum]
  have hterm : ∀ m : ℕ, ∫ z, F m z ∂μ = if m = n then
      star (a n) * ((r : ℂ) ^ (2 * n + 2) / (n + 1 : ℂ)) else 0 := fun m ↦ by
    simp only [F, integral_const_mul]; rw [integral_ball_star_pow_mul_pow hr0.le hr1.le m n]
    split_ifs with hmn; · subst hmn; rfl
    · exact mul_zero _
  rw [show (fun m : ℕ ↦ ∫ z, F m z ∂μ) = fun m : ℕ ↦
      if m = n then star (a n) * ((r : ℂ) ^ (2 * n + 2) / (n + 1 : ℂ)) else 0 from funext hterm]
  exact tsum_ite_eq n _
/-- Monomial pairing identity for `blochBergmanWeight`:
`∫ z, star (blochBergmanWeight f z) * z ^ n ∂diskArea = star (f.taylorCoeffCLM n) / (n + 1)`. -/
theorem integral_star_blochBergmanWeight_mul_pow (f : DiskBlochSpace) (n : ℕ) :
    ∫ z, star (blochBergmanWeight f z) * z ^ n ∂diskArea =
      star (DiskBlochSpace.taylorCoeffCLM n f) / (n + 1 : ℂ) := by
  let E : ℂ → ℂ := fun z ↦ 2 * f z + z * deriv f z
  let c : ℕ → ℂ := fun k ↦ ((k + 2 : ℕ) : ℂ) * DiskBlochSpace.taylorCoeffCLM k f
  let c' : ℕ → ℂ := fun k ↦ match k with | 0 => 0 | k + 1 => c k
  have hE_cont : ContinuousOn E (ball (0 : ℂ) 1) :=
    (continuousOn_const.mul f.differentiableOn.continuousOn).add
      (continuousOn_id.mul f.analyticOnNhd.deriv.continuousOn)
  have hE_has : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k ↦ c k * z ^ k) (E z) :=
    fun _ hz ↦ hasSum_eulerOp_taylor f hz
  have hzE_has : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k ↦ c' k * z ^ k) (z * E z) := fun z hz ↦ by
    rw [← hasSum_nat_add_iff' 1]; simp only [Finset.sum_range_one, c', zero_mul, sub_zero]
    exact ((hE_has z hz).mul_left z).congr_fun fun _ ↦ by rw [pow_succ]; ring
  have hball : ∀ {R : ℝ}, 0 < R → R < 1 →
      ∫ z in ball (0 : ℂ) R, star (blochBergmanWeight f z) * z ^ n ∂diskArea =
        star (DiskBlochSpace.taylorCoeffCLM n f) * ((n + 2 : ℂ) *
          ((R : ℂ) ^ (2 * n + 2) / (n + 1 : ℂ) - (R : ℂ) ^ (2 * n + 4) / (n + 2 : ℂ))) :=
    fun {R} hR0 hR1 ↦ by
      have hsplit : ∀ z ∈ ball (0 : ℂ) R, star (blochBergmanWeight f z) * z ^ n =
          star (E z) * z ^ n - star (z * E z) * z ^ (n + 1) := fun z hz ↦ by
        rw [blochBergmanWeight_of_mem f (ball_subset_ball hR1.le hz), star_mul', Complex.star_def,
          Complex.conj_ofReal, show ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = 1 - star z * z by
            rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.star_def, Complex.conj_mul',
              Complex.ofReal_pow]]; simp only [E, Complex.star_def, map_mul, pow_succ]; ring
      have hEc := hE_cont.mono (closedBall_subset_ball hR1)
      have hi1 : IntegrableOn (fun z : ℂ ↦ star (E z) * z ^ n) (ball (0 : ℂ) R) diskArea :=
        integrableOn_ball_diskArea_of_continuousOn hR1.le
          (hEc.star.mul (continuous_pow n).continuousOn)
      have hi2 : IntegrableOn (fun z : ℂ ↦ star (z * E z) * z ^ (n + 1)) (ball (0 : ℂ) R)
          diskArea := integrableOn_ball_diskArea_of_continuousOn hR1.le
        ((continuousOn_id.mul hEc).star.mul (continuous_pow (n + 1)).continuousOn)
      rw [setIntegral_congr_fun measurableSet_ball hsplit, integral_sub hi1 hi2,
        integral_ball_star_hasSum_mul_pow hR0 hR1 (fun _ hz ↦ hE_has _ (ball_subset_ball hR1.le hz))
          (summable_norm_mul_pow_of_hasSum hE_has hR0.le hR1) n,
        integral_ball_star_hasSum_mul_pow hR0 hR1
          (fun _ hz ↦ hzE_has _ (ball_subset_ball hR1.le hz))
          (summable_norm_mul_pow_of_hasSum hzE_has hR0.le hR1) (n + 1)]
      change star (c n) * _ - star (c n) * _ = _
      rw [show star (c n) = (n + 2 : ℂ) * star (DiskBlochSpace.taylorCoeffCLM n f) by
        dsimp only [c]; rw [star_mul', Complex.star_def, map_natCast, Nat.cast_add, Nat.cast_ofNat,
          mul_comm], show 2 * (n + 1) + 2 = 2 * n + 4 by omega]; push_cast; ring
  have hdom := tendsto_setIntegral_ball_diskArea
    (F := fun z ↦ star (blochBergmanWeight f z) * z ^ n)
    ((continuousOn_blochBergmanWeight f).star.mul (continuous_pow n).continuousOn)
    (C := 7 * ‖f‖) fun z hz ↦ by
      rw [norm_mul, norm_star, norm_pow]; exact (mul_le_mul (norm_blochBergmanWeight_le f z)
        (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le) (by positivity)
        (by positivity)).trans_eq (mul_one _)
  have hc : Tendsto (fun k : ℕ ↦ ((1 - (k + 2 : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_rseq_one
  have hrhs_tend := ((((hc.pow (2 * n + 2)).div_const (n + 1 : ℂ)).sub
    ((hc.pow (2 * n + 4)).div_const (n + 2 : ℂ))).const_mul (n + 2 : ℂ)).const_mul
    (star (DiskBlochSpace.taylorCoeffCLM n f))
  rw [show star (DiskBlochSpace.taylorCoeffCLM n f) * ((n + 2 : ℂ) *
      ((1 : ℂ) ^ (2 * n + 2) / (n + 1 : ℂ) - (1 : ℂ) ^ (2 * n + 4) / (n + 2 : ℂ))) =
      star (DiskBlochSpace.taylorCoeffCLM n f) / (n + 1 : ℂ) by
    field_simp [show (n + 1 : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero n,
      show (n + 2 : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero (n + 1)]; ring] at hrhs_tend
  rw [show (fun k : ℕ ↦ ∫ z in ball (0 : ℂ) (1 - (k + 2 : ℝ)⁻¹),
      star (blochBergmanWeight f z) * z ^ n ∂diskArea) = _ from
    funext fun k ↦ hball (rseq_pos k) (rseq_lt_one k)] at hdom
  exact tendsto_nhds_unique hdom hrhs_tend
private lemma integral_ball_star_mul_eq_tsum_of_hasSum {f g : ℂ → ℂ} {a b : ℕ → ℂ} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hf_cont : ContinuousOn f (closedBall (0 : ℂ) r))
    (hfa : ∀ z ∈ ball (0 : ℂ) r, HasSum (fun m : ℕ ↦ a m * z ^ m) (f z))
    (hgb : ∀ z ∈ ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ b n * z ^ n) (g z))
    (ha_sum : Summable fun m : ℕ ↦ ‖a m‖ * r ^ m) (hb_sum : Summable fun n : ℕ ↦ ‖b n‖ * r ^ n) :
    ∫ z in ball (0 : ℂ) r, star (f z) * g z ∂diskArea =
      ∑' n : ℕ, (star (a n) * b n / (n + 1 : ℂ)) * (r : ℂ) ^ (2 * n + 2) := by
  let μ := diskArea.restrict (ball (0 : ℂ) r)
  obtain ⟨Cf0, hCf0⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hf_cont
  let Cf : ℝ := max Cf0 0
  have hG_int : ∀ n : ℕ, Integrable (fun z ↦ b n * (star (f z) * z ^ n)) μ := fun n ↦
    integrableOn_ball_diskArea_of_continuousOn hr1.le
      (continuousOn_const.mul (hf_cont.star.mul (continuous_pow n).continuousOn))
  have hsum_g : ∀ z ∈ ball (0 : ℂ) r, star (f z) * g z =
      ∑' n : ℕ, b n * (star (f z) * z ^ n) := fun z hz ↦ by
    rw [← ((hgb z hz).mul_left (star (f z))).tsum_eq]; congr 1; ext n; ring
  rw [setIntegral_congr_fun measurableSet_ball hsum_g]
  change ∫ z, ∑' n : ℕ, b n * (star (f z) * z ^ n) ∂μ = _
  rw [integral_tsum_of_ae_bound (diskArea_restrict_real_le_one _) hG_int
    (M := fun n ↦ Cf * (‖b n‖ * r ^ n)) (fun _ ↦ by positivity) (fun n ↦ by
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      rw [norm_mul, norm_mul, norm_star, norm_pow]; nlinarith [norm_nonneg (b n), mul_le_mul
        ((hCf0 z (ball_subset_closedBall hz)).trans (le_max_left _ _))
        (pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le n)
        (by positivity) (le_max_right _ _)]) (hb_sum.mul_left Cf)]
  congr 1; ext n; rw [integral_const_mul]
  change b n * ∫ z in ball (0 : ℂ) r, star (f z) * z ^ n ∂diskArea = _
  rw [integral_ball_star_hasSum_mul_pow hr0 hr1 hfa ha_sum n]; ring
/-- Radial disc pairing series identity for `f : DiskBlochSpace`, holomorphic `g` on
`Metric.ball (0 : ℂ) 1`, and `0 < r < 1`. -/
theorem integral_ball_star_mul_eq_tsum (f : DiskBlochSpace) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ z in ball (0 : ℂ) r, star (f z) * g z ∂diskArea =
      ∑' n : ℕ, (star (DiskBlochSpace.taylorCoeffCLM n f) *
        ((n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0) / (n + 1 : ℂ)) * (r : ℂ) ^ (2 * n + 2) :=
  integral_ball_star_mul_eq_tsum_of_hasSum hr0 hr1
    (f.differentiableOn.continuousOn.mono (closedBall_subset_ball hr1))
    (fun _ hz ↦ f.hasSum_taylorCoeffCLM_mul_pow (ball_subset_ball hr1.le hz))
    (fun _ hz ↦ hasSum_taylorCoeff_on_ball hg (ball_subset_ball hr1.le hz))
    (summable_norm_mul_pow_of_hasSum (fun _ hz ↦ f.hasSum_taylorCoeffCLM_mul_pow hz) hr0.le hr1)
    (summable_norm_mul_pow_of_hasSum (fun _ hz ↦ hasSum_taylorCoeff_on_ball hg hz) hr0.le hr1)
/-- Duality weight representation of the radial disc pairing for `f : DiskBlochSpace`,
holomorphic `g` on `Metric.ball (0 : ℂ) 1`, and `0 < r < 1`. -/
theorem integral_ball_star_mul_eq_blochBergmanWeight (f : DiskBlochSpace) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ z in ball (0 : ℂ) r, star (f z) * g z ∂diskArea =
      (r : ℂ) ^ 2 * ∫ z, star (blochBergmanWeight f z) * g (((r ^ 2 : ℝ) : ℂ) * z) ∂diskArea := by
  rw [integral_ball_star_mul_eq_tsum f hg hr0 hr1]
  let b : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0
  let F : ℕ → ℂ → ℂ := fun n z ↦
    (b n * (r : ℂ) ^ (2 * n)) * (star (blochBergmanWeight f z) * z ^ n)
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hsum_z : ∀ᵐ z ∂diskArea,
      star (blochBergmanWeight f z) * g (((r ^ 2 : ℝ) : ℂ) * z) = ∑' n : ℕ, F n z := by
    filter_upwards [diskArea_ae_mem_ball] with z hz
    have hmem : ((r ^ 2 : ℝ) : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr2_pos.le]
      nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    rw [← ((hasSum_taylorCoeff_on_ball hg hmem).mul_left (star (blochBergmanWeight f z))).tsum_eq]
    congr 1; ext n; simp only [F, b, mul_pow, Complex.ofReal_pow, ← pow_mul]; ring
  have hwt_pow : ∀ (n : ℕ) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      ‖blochBergmanWeight f z‖ * ‖z‖ ^ n ≤ 7 * ‖f‖ := fun n z hz ↦
    (mul_le_mul (norm_blochBergmanWeight_le f z)
      (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le) (by positivity)
      (by positivity)).trans_eq (mul_one _)
  have hF_int : ∀ n : ℕ, Integrable (F n) diskArea := fun n ↦ integrable_diskArea_of_bdd
    (continuousOn_const.mul ((continuousOn_blochBergmanWeight f).star.mul
      (continuous_pow n).continuousOn) |>.aestronglyMeasurable measurableSet_ball)
    (C := ‖b n * (r : ℂ) ^ (2 * n)‖ * (7 * ‖f‖)) fun z hz ↦ by
      dsimp only [F]; rw [norm_mul, norm_mul (star _), norm_star, norm_pow]
      exact mul_le_mul_of_nonneg_left (hwt_pow n hz) (norm_nonneg _)
  symm; rw [integral_congr_ae hsum_z, integral_tsum_of_ae_bound (by simp : diskArea.real univ ≤ 1)
    hF_int (M := fun n ↦ (7 * ‖f‖) * (‖b n‖ * (r ^ 2) ^ n)) (fun _ ↦ by positivity) (fun n ↦ by
      filter_upwards [diskArea_ae_mem_ball] with z hz
      simp only [F, norm_mul, norm_star, norm_pow, Complex.norm_of_nonneg hr0.le, pow_mul]
      rw [mul_comm (7 * ‖f‖)]; exact mul_le_mul_of_nonneg_left (hwt_pow n hz) (by positivity))
    ((summable_norm_mul_pow_of_hasSum (fun _ hz ↦ hasSum_taylorCoeff_on_ball hg hz)
      hr2_pos.le (by nlinarith)).mul_left (7 * ‖f‖)), ← tsum_mul_left]
  congr 1; ext n
  simp only [F, integral_const_mul, integral_star_blochBergmanWeight_mul_pow, pow_add]; ring
private lemma real_half_choose_sq_le (n : ℕ) :
    (Ring.choose ((1 / 2 : ℝ) + n - 1) n) ^ 2 ≤ ((n + 1 : ℝ))⁻¹ := by
  induction n with | zero => simp | succ k ih =>
    have hrec : Ring.choose ((1 / 2 : ℝ) + (k + 1 : ℕ) - 1) (k + 1) =
        ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * Ring.choose ((1 / 2 : ℝ) + k - 1) k := by
      rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul,
        descPochhammer_succ_left, Polynomial.smeval_mul, Polynomial.smeval_X,
        Polynomial.smeval_comp, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_one,
        Nat.factorial_succ, Nat.cast_mul]; simp only [pow_one, pow_zero, one_smul]
      rw [show (1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) - 1 - 1 = (1 / 2 : ℝ) + k - 1 by push_cast; ring]
      push_cast; field_simp [show (k + 1 : ℝ) ≠ 0 by positivity,
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]; ring
    rw [hrec, mul_pow]; refine (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans ?_
    rw [Nat.cast_add, Nat.cast_one, div_pow, ← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity),
      inv_mul_eq_div, le_div_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
private lemma summable_inv_sq_succ : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹ := by
  simpa only [Nat.cast_add, Nat.cast_one, one_div] using
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
private lemma tsum_inv_sq_le_two : ∑' n : ℕ, ((n + 1 : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have hsum_succ : ∀ k : ℕ, ∑ n ∈ Finset.range (k + 1), ((n + 1 : ℝ) ^ 2)⁻¹ ≤
      2 - (k + 1 : ℝ)⁻¹ := fun k ↦ by
    induction k with | zero => norm_num | succ m ihm =>
      rw [Finset.sum_range_succ]
      have htele : ((m + 2 : ℝ) ^ 2)⁻¹ ≤ (m + 1 : ℝ)⁻¹ - (m + 2 : ℝ)⁻¹ :=
        (inv_anti₀ (by positivity) (by nlinarith : (m + 1 : ℝ) * (m + 2) ≤ (m + 2) ^ 2)).trans_eq
          (by field_simp [show (m + 1 : ℝ) ≠ 0 by positivity, show (m + 2 : ℝ) ≠ 0 by positivity]
              ring)
      push_cast at ihm ⊢; rw [show (m : ℝ) + 1 + 1 = m + 2 by ring]; linarith
  exact summable_inv_sq_succ.tsum_le_of_sum_range_le fun N ↦ by
    cases N with | zero => simp | succ k => linarith [hsum_succ k, inv_nonneg.mpr (by positivity :
      (0 : ℝ) ≤ k + 1)]
private lemma integral_norm_one_sub_star_mul_inv_le {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∫ u, ‖1 - star w * u‖⁻¹ ∂diskArea ≤ 2 := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  let h : ℂ → ℂ := fun u ↦ 1 / (1 - star w * u) ^ ((1 / 2 : ℝ) : ℂ)
  let c : ℕ → ℂ := fun n ↦ ((Ring.choose ((1 / 2 : ℝ) + n - 1) n : ℝ) : ℂ) * (star w) ^ n
  have hhom : ∀ n : ℕ, Ring.choose (((1 / 2 : ℝ) : ℂ) + n - 1) n =
      ((Ring.choose ((1 / 2 : ℝ) + n - 1) n : ℝ) : ℂ) := fun n ↦ by
    simpa [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_natCast] using
      (Ring.map_choose Complex.ofRealHom ((1 / 2 : ℝ) + n - 1) n).symm
  have hhas : ∀ u ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * u ^ n) (h u) := fun u hu ↦ by
    have hwu : ‖star w * u‖ < 1 := by
      rw [norm_mul, norm_star]; nlinarith [mem_ball_zero_iff.mp hu, norm_nonneg w, norm_nonneg u]
    have hs := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero
      ((1 / 2 : ℝ) : ℂ)).hasSum (y := star w * u) (by
        rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]; exact_mod_cast hwu)
    rw [zero_add] at hs; exact hs.congr_fun fun n ↦ by
      simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, hhom, c, mul_pow]; ring
  have hball_le : ∀ {R : ℝ}, 0 < R → R < 1 →
      ∫ u in ball (0 : ℂ) R, ‖1 - star w * u‖⁻¹ ∂diskArea ≤ 2 := fun {R} hR0 hR1 ↦ by
    have hcont : ContinuousOn h (closedBall (0 : ℂ) R) := fun u hu ↦ by
      have h1 : 1 - star w * u ∈ slitPlane := Or.inl (by
        simp only [sub_re, one_re]; linarith [Complex.re_le_norm (star w * u), show
          ‖star w * u‖ < 1 by rw [norm_mul, norm_star]; nlinarith [
            (mem_closedBall_zero_iff.mp hu).trans_lt hR1, norm_nonneg w, norm_nonneg u]])
      exact (continuousAt_const.div ((continuousAt_const.sub (continuousAt_const.mul
        continuousAt_id)).cpow continuousAt_const h1) (by
          rw [Ne, Complex.cpow_eq_zero_iff]; rintro ⟨h0, _⟩
          exact Complex.slitPlane_ne_zero h1 h0)).continuousWithinAt
    have hc_sum := summable_norm_mul_pow_of_hasSum hhas hR0.le hR1
    have hpair := integral_ball_star_mul_eq_tsum_of_hasSum hR0 hR1 hcont
      (fun u hu ↦ hhas u (ball_subset_ball hR1.le hu))
      (fun u hu ↦ hhas u (ball_subset_ball hR1.le hu)) hc_sum hc_sum
    rw [show ∫ u in ball (0 : ℂ) R, star (h u) * h u ∂diskArea =
        ((∫ u in ball (0 : ℂ) R, ‖1 - star w * u‖⁻¹ ∂diskArea : ℝ) : ℂ) by
      rw [← integral_complex_ofReal]; exact setIntegral_congr_fun measurableSet_ball fun u _ ↦ by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]; congr 1; dsimp [h]
        rw [one_div, norm_inv, Complex.norm_cpow_real, inv_pow, ← Real.rpow_natCast,
          ← Real.rpow_mul (norm_nonneg _)]; norm_num] at hpair
    have hre := congrArg Complex.re hpair; simp only [Complex.ofReal_re] at hre; rw [hre]
    have hterm : ∀ n : ℕ, (star (c n) * c n / (n + 1 : ℂ)) * (R : ℂ) ^ (2 * n + 2) =
        ((((Ring.choose ((1 / 2 : ℝ) + n - 1) n) ^ 2 * ‖w‖ ^ (2 * n) / (n + 1 : ℝ)) *
          R ^ (2 * n + 2) : ℝ) : ℂ) := fun n ↦ by
      have hw_mul : w ^ n * (star w) ^ n = ((‖w‖ ^ (2 * n) : ℝ) : ℂ) := by
        rw [← mul_pow, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
          ← Complex.ofReal_pow, ← pow_mul]
      set q : ℂ := ((Ring.choose ((1 / 2 : ℝ) + n - 1) n : ℝ) : ℂ)
      rw [show star (c n) = q * w ^ n by dsimp only [c, q]; rw [star_mul', star_pow, star_star,
        Complex.star_def, Complex.conj_ofReal]]
      dsimp only [c]; rw [show (q * w ^ n * (q * (star w) ^ n) / (n + 1 : ℂ)) *
          (R : ℂ) ^ (2 * n + 2) = ((q ^ 2 * (w ^ n * (star w) ^ n)) / (n + 1 : ℂ)) *
          (R : ℂ) ^ (2 * n + 2) by ring, hw_mul]; simp only [q]; push_cast; ring
    simp_rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]
    have hle_term : ∀ n : ℕ, ((Ring.choose ((1 / 2 : ℝ) + n - 1) n) ^ 2 * ‖w‖ ^ (2 * n) /
        (n + 1 : ℝ)) * R ^ (2 * n + 2) ≤ ((n + 1 : ℝ) ^ 2)⁻¹ := fun n ↦
      (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul (real_half_choose_sq_le n)
        (pow_le_one₀ (norm_nonneg w) hw1.le) (by positivity) (by positivity)) (by positivity))
        (pow_le_one₀ hR0.le hR1.le) (by positivity) (by positivity)).trans_eq
        (by rw [mul_one, mul_one, sq, div_eq_mul_inv, mul_inv])
    exact ((Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle_term
      summable_inv_sq_succ).tsum_le_tsum hle_term summable_inv_sq_succ).trans tsum_inv_sq_le_two
  exact le_of_tendsto (tendsto_setIntegral_ball_diskArea (F := fun u ↦ ‖1 - star w * u‖⁻¹)
    ((continuous_const.sub (continuous_const.mul continuous_id)).norm.continuousOn.inv₀
      fun _ hu ↦ ne_of_gt (lt_of_lt_of_le (sub_pos.mpr hw1) (norm_one_sub_star_mul_ge hu)))
    (C := (1 - ‖w‖)⁻¹) fun _ hu ↦ by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact inv_anti₀ (sub_pos.mpr hw1) (norm_one_sub_star_mul_ge hu))
    (Eventually.of_forall fun k ↦ hball_le (rseq_pos k) (rseq_lt_one k))
private lemma rpow_neg_three_eq {x : ℝ} (hx : 0 ≤ x) : x ^ (-3 : ℝ) = (x ^ 3)⁻¹ := by
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx, Real.rpow_natCast]
/-- Forelli–Rudin kernel estimate: for every `w ∈ Metric.ball (0 : ℂ) 1`,
`∫ z, ‖1 - star w * z‖ ^ (-3 : ℝ) ∂diskArea ≤ 2 / (1 - ‖w‖ ^ 2)`. -/
theorem integral_norm_one_sub_star_mul_rpow_neg_three_le {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∫ z, ‖1 - star w * z‖ ^ (-3 : ℝ) ∂diskArea ≤ 2 / (1 - ‖w‖ ^ 2) := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hww : (starRingEnd ℂ) w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', Complex.ofReal_pow]
  let φ : ℂ → ℂ := fun u ↦ (w - u) / (1 - (starRingEnd ℂ) w * u)
  have hφ_den : ∀ u ∈ ball (0 : ℂ) 1, 1 - (starRingEnd ℂ) w * u ≠ 0 := fun _ hu ↦
    norm_pos_iff.mp (lt_of_lt_of_le (sub_pos.mpr hw1) (norm_one_sub_star_mul_ge hu))
  have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun u hu ↦ by
    rw [mem_ball_zero_iff, show φ u = -((u - w) / (1 - (starRingEnd ℂ) w * u)) by dsimp [φ]; ring,
      norm_neg]
    exact mem_ball_zero_iff.mp (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hw1 hu)
  have hφ_one_sub : ∀ u ∈ ball (0 : ℂ) 1,
      1 - (starRingEnd ℂ) w * φ u = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / (1 - (starRingEnd ℂ) w * u) :=
    fun u hu ↦ by
      dsimp [φ]; field_simp [hφ_den u hu]
      rw [Complex.ofReal_sub, Complex.ofReal_one, ← hww]; ring
  have hφ_inv : ∀ u ∈ ball (0 : ℂ) 1, φ (φ u) = u := fun u hu ↦ by
    have h1 := hφ_one_sub u hu; set D : ℂ := 1 - (starRingEnd ℂ) w * u; dsimp only [φ] at h1 ⊢
    rw [h1, div_div_eq_mul_div, div_eq_iff (Complex.ofReal_ne_zero.mpr h1w.ne'), sub_mul,
      div_mul_cancel₀ _ (hφ_den u hu), Complex.ofReal_sub, Complex.ofReal_one, ← hww]
    simp only [D]; ring
  have hφ_deriv : ∀ u ∈ ball (0 : ℂ) 1,
      HasDerivAt φ (-((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / (1 - (starRingEnd ℂ) w * u) ^ 2) u := fun u hu ↦ by
    have h1 := (TauCeti.hasDerivAt_unitDiscMoebiusFormula w u (hφ_den u hu)).fun_neg
    rw [show (fun z ↦ -((z - w) / (1 - (starRingEnd ℂ) w * z))) = φ from
      funext fun _ ↦ by dsimp [φ]; ring] at h1
    convert h1 using 1; rw [Complex.ofReal_sub, Complex.ofReal_one, ← hww]; ring
  have hcov : ∫ z in ball (0 : ℂ) 1, ‖1 - star w * z‖ ^ (-3 : ℝ) =
      (1 - ‖w‖ ^ 2)⁻¹ * ∫ u in ball (0 : ℂ) 1, ‖1 - star w * u‖⁻¹ := by
    conv_lhs => rw [← (Subset.antisymm hφ_maps.image_subset fun z hz ↦
      ⟨φ z, hφ_maps hz, hφ_inv z hz⟩ : φ '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1)]
    rw [TauCeti.integral_image_eq_integral_norm_deriv_sq_smul
      (fun u hu ↦ (hφ_deriv u hu).differentiableAt) measurableSet_ball
      (fun u hu v hv huv ↦ by rw [← hφ_inv u hu, ← hφ_inv v hv, huv]), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun u hu ↦ ?_
    have hden_pos : 0 < ‖1 - (starRingEnd ℂ) w * u‖ := norm_pos_iff.mpr (hφ_den u hu)
    rw [(hφ_deriv u hu).deriv, smul_eq_mul, Complex.star_def, hφ_one_sub u hu, norm_div, norm_neg,
      Complex.norm_of_nonneg h1w.le, norm_pow, norm_div, Complex.norm_of_nonneg h1w.le,
      Real.div_rpow h1w.le hden_pos.le, rpow_neg_three_eq h1w.le, rpow_neg_three_eq hden_pos.le]
    field_simp [h1w.ne', hden_pos.ne']
  rw [diskArea_integral_eq, hcov, smul_eq_mul, ← mul_assoc, mul_comm Real.pi⁻¹, mul_assoc,
    ← smul_eq_mul (a := Real.pi⁻¹), ← diskArea_integral_eq, div_eq_mul_inv, mul_comm 2]
  exact mul_le_mul_of_nonneg_left (integral_norm_one_sub_star_mul_inv_le hw) (inv_nonneg.mpr h1w.le)
/-- Bergman-kernel evaluation $w \mapsto \overline{\Lambda(z \mapsto (1 - \bar w z)^{-2})}$. -/
noncomputable def bergmanKernelEval (Λ : (ℂ → ℂ) → ℂ) (w : ℂ) : ℂ :=
  star (Λ fun z ↦ ((1 - star w * z) ^ 2)⁻¹)
/-- Definitional unfolding of `bergmanKernelEval`. -/
lemma bergmanKernelEval_def (Λ : (ℂ → ℂ) → ℂ) (w : ℂ) :
    bergmanKernelEval Λ w = star (Λ fun z ↦ ((1 - star w * z) ^ 2)⁻¹) := rfl
private lemma integrable_bergmanKernel_aux {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (k : ℕ) (g : ℂ → ℂ)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_bdd : ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ C) :
    DifferentiableOn ℂ (fun z ↦ g z / (1 - star w * z) ^ k) (ball (0 : ℂ) 1) ∧
      Integrable (fun z ↦ g z / (1 - star w * z) ^ k) diskArea := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hdiff : DifferentiableOn ℂ (fun z ↦ g z / (1 - star w * z) ^ k) (ball (0 : ℂ) 1) :=
    hg_diff.div (((differentiableOn_const 1).sub ((differentiableOn_const _).mul
      differentiableOn_id)).pow k) fun _ hz ↦ pow_ne_zero k (norm_pos_iff.mp
        (lt_of_lt_of_le (sub_pos.mpr hw1) (norm_one_sub_star_mul_ge hz)))
  obtain ⟨C, hC⟩ := hg_bdd; refine ⟨hdiff, integrable_diskArea_of_bdd
    (hdiff.continuousOn.aestronglyMeasurable measurableSet_ball)
    (C := max C 0 / (1 - ‖w‖) ^ k) fun z hz ↦ ?_⟩
  rw [norm_div, norm_pow]; exact div_le_div₀ (le_max_right _ _) ((hC z hz).trans (le_max_left _ _))
    (pow_pos (sub_pos.mpr hw1) k) (pow_le_pow_left₀ (sub_pos.mpr hw1).le
      (norm_one_sub_star_mul_ge hz) k)
private lemma bergmanKernel_inv_sq_mem {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (fun z ↦ ((1 - star w * z) ^ 2)⁻¹) (ball (0 : ℂ) 1) ∧
      Integrable (fun z ↦ ((1 - star w * z) ^ 2)⁻¹) diskArea := by
  simpa [one_div] using integrable_bergmanKernel_aux hw 2 (fun _ ↦ 1)
    (differentiableOn_const 1) ⟨1, fun _ _ ↦ by simp⟩
/-- Bergman-kernel evaluation regularity for bounded linear functionals on holomorphic
$L^1(\mathbb{D}, dA)$: `bergmanKernelEval Λ` is holomorphic on `Metric.ball (0 : ℂ) 1`,
satisfies `SatisfiesBlochBound` with weight bound `≤ 4 * M`, and satisfies
`‖bergmanKernelEval Λ 0‖ ≤ M`. -/
theorem differentiableOn_and_satisfiesBlochBound_bergmanKernelEval
    {Λ : (ℂ → ℂ) → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hadd : ∀ g₁ g₂, DifferentiableOn ℂ g₁ (ball (0 : ℂ) 1) → Integrable g₁ diskArea →
      DifferentiableOn ℂ g₂ (ball (0 : ℂ) 1) → Integrable g₂ diskArea →
      Λ (fun z ↦ g₁ z + g₂ z) = Λ g₁ + Λ g₂)
    (hsmul : ∀ (c : ℂ) g, DifferentiableOn ℂ g (ball (0 : ℂ) 1) → Integrable g diskArea →
      Λ (fun z ↦ c * g z) = c * Λ g)
    (hbdd : ∀ g, DifferentiableOn ℂ g (ball (0 : ℂ) 1) → Integrable g diskArea →
      ‖Λ g‖ ≤ M * ∫ z, ‖g z‖ ∂diskArea) :
    DifferentiableOn ℂ (bergmanKernelEval Λ) (ball (0 : ℂ) 1) ∧
      SatisfiesBlochBound (bergmanKernelEval Λ) ∧
      (∀ w ∈ ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) * ‖deriv (bergmanKernelEval Λ) w‖ ≤ 4 * M) ∧
      ‖bergmanKernelEval Λ 0‖ ≤ M := by
  have hsub : ∀ g₁ g₂, DifferentiableOn ℂ g₁ (ball (0 : ℂ) 1) → Integrable g₁ diskArea →
      DifferentiableOn ℂ g₂ (ball (0 : ℂ) 1) → Integrable g₂ diskArea →
      Λ (fun z ↦ g₁ z - g₂ z) = Λ g₁ - Λ g₂ := fun g₁ g₂ hd1 hi1 hd2 hi2 ↦ by
    have hd2' : DifferentiableOn ℂ (fun z ↦ (-1 : ℂ) * g₂ z) (ball (0 : ℂ) 1) :=
      (differentiableOn_const (-1 : ℂ)).mul hd2
    rw [show (fun z ↦ g₁ z - g₂ z) = fun z ↦ g₁ z + (-1 : ℂ) * g₂ z from funext fun _ ↦ by ring,
      hadd g₁ _ hd1 hi1 hd2' (hi2.const_mul _), hsmul (-1 : ℂ) g₂ hd2 hi2]; ring
  have hd_mem : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 →
      DifferentiableOn ℂ (fun z ↦ (2 * z) / (1 - star w * z) ^ 3) (ball (0 : ℂ) 1) ∧
        Integrable (fun z ↦ (2 * z) / (1 - star w * z) ^ 3) diskArea := fun hw ↦
    integrable_bergmanKernel_aux hw 3 (fun z ↦ 2 * z) ((differentiableOn_const 2).mul
      differentiableOn_id) ⟨2, fun z hz ↦ by rw [norm_mul, Complex.norm_ofNat]
                                             linarith [mem_ball_zero_iff.mp hz]⟩
  have hderiv : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt (bergmanKernelEval Λ)
      (star (Λ fun z ↦ (2 * z) / (1 - star w * z) ^ 3)) w := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    let δ : ℝ := (1 - ‖w‖) / 2; have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hk_w := bergmanKernel_inv_sq_mem hw; have hd_w := hd_mem hw
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]; intro ε hε
    let K : ℝ := M * (10 / δ ^ 5) + 1; have hK : 0 < K := by positivity
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨min δ (ε / K), lt_min hδ (div_pos hε hK), fun h hh hne ↦ ?_⟩
    have hh_lt : ‖h‖ < min δ (ε / K) := by simpa [dist_eq_norm] using hh
    have hh_δ : ‖h‖ < δ := lt_of_lt_of_le hh_lt (min_le_left _ _)
    have hh_ε : ‖h‖ < ε / K := lt_of_lt_of_le hh_lt (min_le_right _ _)
    have hk_wh := bergmanKernel_inv_sq_mem (show w + h ∈ ball (0 : ℂ) 1 by
      rw [mem_ball_zero_iff]; dsimp only [δ] at hh_δ; linarith [norm_add_le w h])
    let R : ℂ → ℂ := fun z ↦ ((star h)⁻¹ * (((1 - star (w + h) * z) ^ 2)⁻¹ -
      ((1 - star w * z) ^ 2)⁻¹)) - (2 * z) / (1 - star w * z) ^ 3
    have hd_sub : DifferentiableOn ℂ (fun z ↦
        ((1 - star (w + h) * z) ^ 2)⁻¹ - ((1 - star w * z) ^ 2)⁻¹) (ball (0 : ℂ) 1) :=
      hk_wh.1.sub hk_w.1
    have hd_mul : DifferentiableOn ℂ (fun z ↦ (star h)⁻¹ * (((1 - star (w + h) * z) ^ 2)⁻¹ -
        ((1 - star w * z) ^ 2)⁻¹)) (ball (0 : ℂ) 1) := (differentiableOn_const _).mul hd_sub
    have hR_int : Integrable R diskArea := ((hk_wh.2.sub hk_w.2).const_mul _).sub hd_w.2
    have hR_pt : ∀ z ∈ ball (0 : ℂ) 1, ‖R z‖ ≤ ‖h‖ * (10 / δ ^ 5) := fun z hz ↦ by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      set A : ℂ := 1 - star w * z; set B : ℂ := 1 - star (w + h) * z
      have hA_lb : δ ≤ ‖A‖ := by dsimp only [δ]; linarith [norm_one_sub_star_mul_ge (w := w) hz]
      have hB_lb : δ ≤ ‖B‖ := by
        dsimp only [δ] at hh_δ ⊢
        linarith [norm_one_sub_star_mul_ge (w := w + h) hz, norm_add_le w h]
      have hR_eq : R z = star h * (z ^ 2 * (3 * A - 2 * star h * z)) / (A ^ 3 * B ^ 2) := by
        have hA : A ≠ 0 := norm_pos_iff.mp (hδ.trans_le hA_lb)
        have hB : B ≠ 0 := norm_pos_iff.mp (hδ.trans_le hB_lb)
        have hsh : star h ≠ 0 := by simpa using hne
        change (star h)⁻¹ * ((B ^ 2)⁻¹ - (A ^ 2)⁻¹) - 2 * z / A ^ 3 = _
        rw [eq_div_iff (mul_ne_zero (pow_ne_zero 3 hA) (pow_ne_zero 2 hB)),
          show ((star h)⁻¹ * ((B ^ 2)⁻¹ - (A ^ 2)⁻¹) - 2 * z / A ^ 3) * (A ^ 3 * B ^ 2) =
            (star h)⁻¹ * (A ^ 3 - A * B ^ 2) - 2 * z * B ^ 2 by field_simp [hA, hB, hsh],
          show B = A - star h * z by simp only [A, B, star_add]; ring,
          show A ^ 3 - A * (A - star h * z) ^ 2 = star h * (z * A * (2 * A - star h * z)) by ring,
          inv_mul_cancel_left₀ hsh]; ring
      rw [hR_eq, norm_div, norm_mul, norm_mul, norm_star, norm_pow, norm_mul, norm_pow, norm_pow]
      have hnum : ‖3 * A - 2 * star h * z‖ ≤ 10 := by
        have hA_ub : ‖A‖ ≤ 2 := by
          have := norm_sub_le (1 : ℂ) (star w * z); rw [norm_one, norm_mul, norm_star] at this
          nlinarith [norm_nonneg w, norm_nonneg z]
        have hhz : ‖2 * star h * z‖ ≤ 2 := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_star]; dsimp only [δ] at hh_δ
          nlinarith [norm_nonneg w, norm_nonneg h, norm_nonneg z]
        have htri := norm_sub_le (3 * A) (2 * star h * z)
        rw [norm_mul, Complex.norm_ofNat] at htri; linarith
      exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_one₀ (norm_nonneg z) hz1.le) hnum (norm_nonneg _) zero_le_one)
        (norm_nonneg h)) (pow_pos hδ 5) ((show δ ^ 5 = δ ^ 3 * δ ^ 2 by ring).trans_le
          (mul_le_mul (pow_le_pow_left₀ hδ.le hA_lb 3) (pow_le_pow_left₀ hδ.le hB_lb 2)
            (by positivity) (by positivity)))).trans_eq (by ring)
    rw [dist_eq_norm, show h⁻¹ • (bergmanKernelEval Λ (w + h) - bergmanKernelEval Λ w) -
        star (Λ fun z ↦ (2 * z) / (1 - star w * z) ^ 3) = star (Λ R) by
      rw [show Λ R = (star h)⁻¹ * (Λ (fun z ↦ ((1 - star (w + h) * z) ^ 2)⁻¹) -
            Λ (fun z ↦ ((1 - star w * z) ^ 2)⁻¹)) - Λ (fun z ↦ (2 * z) / (1 - star w * z) ^ 3) by
          dsimp only [R]; rw [hsub _ _ hd_mul ((hk_wh.2.sub hk_w.2).const_mul _) hd_w.1 hd_w.2,
            hsmul _ _ hd_sub (hk_wh.2.sub hk_w.2), hsub _ _ hk_wh.1 hk_wh.2 hk_w.1 hk_w.2],
        bergmanKernelEval_def, bergmanKernelEval_def, smul_eq_mul]
      simp [star_sub, star_mul', star_inv₀], norm_star]
    calc ‖Λ R‖ ≤ M * ∫ z, ‖R z‖ ∂diskArea := hbdd R (hd_mul.sub hd_w.1) hR_int
      _ ≤ M * (‖h‖ * (10 / δ ^ 5)) := mul_le_mul_of_nonneg_left
          ((integral_mono_ae hR_int.norm (integrable_const _) (by
            filter_upwards [diskArea_ae_mem_ball] with z hz using hR_pt z hz)).trans_eq (by simp))
          hM
      _ ≤ ‖h‖ * K := by dsimp only [K]; nlinarith [norm_nonneg h]
      _ < ε := (mul_lt_mul_of_pos_right hh_ε hK).trans_eq (div_mul_cancel₀ ε hK.ne')
  have hwt : ∀ w ∈ ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) * ‖deriv (bergmanKernelEval Λ) w‖ ≤ 4 * M :=
    fun w hw ↦ by
      have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
      have hd_w := hd_mem hw; rw [(hderiv w hw).deriv, norm_star]
      have hint_le : ∫ z, ‖(2 * z) / (1 - star w * z) ^ 3‖ ∂diskArea ≤
          2 * ∫ z, ‖1 - star w * z‖ ^ (-3 : ℝ) ∂diskArea := by
        rw [← integral_const_mul]; refine integral_mono_ae hd_w.2.norm
          ((integrable_bergmanKernel_aux hw 3 (fun _ ↦ 2) (differentiableOn_const 2)
            ⟨2, fun _ _ ↦ by simp⟩).2.norm.congr (by
              filter_upwards [diskArea_ae_mem_ball] with z _; rw [norm_div, Complex.norm_ofNat,
                norm_pow, div_eq_mul_inv, rpow_neg_three_eq (norm_nonneg _)]))
          (by filter_upwards [diskArea_ae_mem_ball] with z hz
              rw [norm_div, norm_mul, Complex.norm_ofNat, norm_pow, div_eq_mul_inv,
                rpow_neg_three_eq (norm_nonneg _)]
              nlinarith [(mem_ball_zero_iff.mp hz).le, norm_nonneg z,
                show (0 : ℝ) ≤ (‖1 - star w * z‖ ^ 3)⁻¹ by positivity])
      exact (mul_le_mul_of_nonneg_left ((hbdd _ hd_w.1 hd_w.2).trans <|
        (mul_le_mul_of_nonneg_left (hint_le.trans (mul_le_mul_of_nonneg_left
          (integral_norm_one_sub_star_mul_rpow_neg_three_le hw) (by norm_num))) hM).trans_eq
          (by ring)) h1w.le).trans_eq (mul_div_cancel₀ _ h1w.ne')
  have h0 : ‖bergmanKernelEval Λ 0‖ ≤ M := by
    rw [bergmanKernelEval_def, norm_star, show (fun z : ℂ ↦ ((1 - star (0 : ℂ) * z) ^ 2)⁻¹) =
      fun _ ↦ (1 : ℂ) from funext fun _ ↦ by simp]
    exact (hbdd _ (differentiableOn_const 1) (integrable_const (1 : ℂ))).trans_eq (by simp)
  exact ⟨fun w hw ↦ (hderiv w hw).differentiableAt.differentiableWithinAt, ⟨4 * M, hwt⟩, hwt, h0⟩
end BlochBergmanCore
end Complex
