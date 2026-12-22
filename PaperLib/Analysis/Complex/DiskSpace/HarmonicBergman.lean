/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Bergman
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

/-!
# Harmonic Bergman Spaces $b^p(\mathbb{D})$ on the Open Unit Disc

Constructs the harmonic Bergman spaces `Complex.DiskHarmonicBergmanSpace p` ($1 \le p < \infty$) on
the open unit disc `Metric.ball (0 : ℂ) 1` with normalized area probability measure
`Complex.diskAreaMeasure`, proves completeness and the interior point-evaluation bound
$|u(z)| \le (1 - |z|)^{-2/p} \|u\|_{b^p}$, defines pointwise conjugation `conjMap` and the
holomorphic/anti-holomorphic inclusions `ofBergman` and `conjBergman` from `DiskBergmanSpace p`,
and establishes the holomorphic plus anti-holomorphic decomposition for harmonic functions on the
open unit disc.

## Main declarations

* `Complex.DiskHarmonicBergmanSpace`, `Complex.DiskHarmonicBergmanSpace.mkOfHarmonicOnNhd`,
  `Complex.DiskHarmonicBergmanSpace.toLpLinearMap`, `Complex.DiskHarmonicBergmanSpace.toLp`,
  `Complex.DiskHarmonicBergmanSpace.monomial`, `Complex.DiskHarmonicBergmanSpace.conjMonomial`:
  harmonic Bergman space $b^p(\mathbb{D})$, Banach space structure, `Lp` isometry, and monomials.
* `Complex.DiskHarmonicBergmanSpace.conjMap`, `Complex.DiskHarmonicBergmanSpace.ofBergman`,
  `Complex.DiskHarmonicBergmanSpace.conjBergman`:
  pointwise complex conjugation involution and holomorphic/anti-holomorphic inclusions from
  $A^p(\mathbb{D})$.
* `Complex.DiskHarmonicBergmanSpace.norm_eval_le`,
  `Complex.DiskHarmonicBergmanSpace.exists_norm_eval_le_on_compact`,
  `Complex.DiskHarmonicBergmanSpace.evalCLM`,
  `Complex.DiskHarmonicBergmanSpace.instCompleteSpace`:
  interior point-evaluation estimate, bounded point evaluation, and completeness of
  $b^p(\mathbb{D})$.
* `Complex.exists_holomorphic_add_conj_of_harmonicOnNhd`,
  `Complex.circleAverage_norm_sq_add_conj_eq`,
  `Complex.eq_zero_of_holomorphic_add_conj_eq_zero`:
  holomorphic plus anti-holomorphic splitting on $\mathbb{D}$ and circle-average Pythagorean
  uniqueness.

## References

* Xianchi Tian, Jiawei Wang, Xianfeng Zhao, *Commuting analytic and co-analytic Toeplitz
  operators on the harmonic Bergman space*, arXiv:2609.14635 (2026) (source licensed under CC0
  1.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Complex

section HarmonicHelpers

private lemma ofReal_pi_inv_ne_zero' : ENNReal.ofReal Real.pi⁻¹ ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'

private lemma harmonicOnNhd_of_differentiableOn {f : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hf : DifferentiableOn ℂ f s) : InnerProductSpace.HarmonicOnNhd f s :=
  fun z hz ↦ (hf.analyticOnNhd hs z hz).harmonicAt

private lemma harmonicOnNhd_star_iff {u : ℂ → ℂ} {s : Set ℂ} :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ star (u z)) s ↔
      InnerProductSpace.HarmonicOnNhd u s := by
  change InnerProductSpace.HarmonicOnNhd (Complex.conjCLE ∘ u) s ↔ _
  exact InnerProductSpace.harmonicOnNhd_comp_CLE_iff Complex.conjCLE

private lemma harmonicOnNhd_of_re_im {u : ℂ → ℂ} {s : Set ℂ}
    (hre : InnerProductSpace.HarmonicOnNhd (Complex.reCLM ∘ u) s)
    (him : InnerProductSpace.HarmonicOnNhd (Complex.imCLM ∘ u) s) :
    InnerProductSpace.HarmonicOnNhd u s := by
  have heq : u = (Complex.ofRealCLM ∘ (Complex.reCLM ∘ u)) +
      (((Complex.I • Complex.ofRealCLM) : ℝ →L[ℝ] ℂ) ∘ (Complex.imCLM ∘ u)) := by
    ext z
    simp [Complex.ext_iff]
  rw [heq]
  exact (hre.comp_CLM Complex.ofRealCLM).add (him.comp_CLM (Complex.I • Complex.ofRealCLM))

end HarmonicHelpers

/-! ### The Harmonic Bergman Space `DiskHarmonicBergmanSpace p` -/

/-- The harmonic Bergman space $b^p(\mathbb{D})$ of harmonic functions on `Metric.ball (0 : ℂ) 1`
(normalized to `0` outside `Metric.ball (0 : ℂ) 1`) belonging to $L^p(\mathbb{D}, \mathrm{d}A)$. -/
structure DiskHarmonicBergmanSpace (p : ℝ) where
  /-- The underlying function `ℂ → ℂ`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Harmonicity on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
  harmonicOnNhd' : InnerProductSpace.HarmonicOnNhd toFun (ball (0 : ℂ) 1)
  /-- `L^p` integrability with respect to `Complex.diskAreaMeasure`. -/
  memLp' : MemLp toFun (ENNReal.ofReal p) diskAreaMeasure
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → toFun z = 0

namespace DiskHarmonicBergmanSpace

section BasicAPI

variable {p : ℝ}

/-- `FunLike` instance viewing an element of `DiskHarmonicBergmanSpace p` as a function
`ℂ → ℂ`. -/
instance instFunLike : FunLike (DiskHarmonicBergmanSpace p) ℂ ℂ where
  coe u := u.toFun
  coe_injective u v h := by cases u; cases v; cases h; rfl

@[simp, grind =]
theorem coe_mk (u : ℂ → ℂ) (hu : InnerProductSpace.HarmonicOnNhd u (ball (0 : ℂ) 1))
    (hm : MemLp u (ENNReal.ofReal p) diskAreaMeasure)
    (h0 : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → u z = 0) (z : ℂ) :
    (⟨u, hu, hm, h0⟩ : DiskHarmonicBergmanSpace p) z = u z :=
  rfl

/-- Every element of `DiskHarmonicBergmanSpace p` is harmonic on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicOnNhd (u : DiskHarmonicBergmanSpace p) :
    InnerProductSpace.HarmonicOnNhd u (ball (0 : ℂ) 1) :=
  u.harmonicOnNhd'

/-- Every element of `DiskHarmonicBergmanSpace p` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (u : DiskHarmonicBergmanSpace p) : ContinuousOn u (ball (0 : ℂ) 1) :=
  u.harmonicOnNhd.continuousOn

/-- Every element of `DiskHarmonicBergmanSpace p` is $C^2$ on `Metric.ball (0 : ℂ) 1`. -/
theorem contDiffOn (u : DiskHarmonicBergmanSpace p) : ContDiffOn ℝ 2 u (ball (0 : ℂ) 1) :=
  u.harmonicOnNhd.contDiffOn

/-- Every element of `DiskHarmonicBergmanSpace p` is real-analytic on
`Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd (u : DiskHarmonicBergmanSpace p) :
    AnalyticOnNhd ℝ u (ball (0 : ℂ) 1) :=
  u.harmonicOnNhd.analyticOnNhd

/-- Every element of `DiskHarmonicBergmanSpace p` belongs to
`MemLp _ (ENNReal.ofReal p) diskAreaMeasure`. -/
theorem memLp (u : DiskHarmonicBergmanSpace p) : MemLp u (ENNReal.ofReal p) diskAreaMeasure :=
  u.memLp'

/-- Every element of `DiskHarmonicBergmanSpace p` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem eq_zero_of_notMem (u : DiskHarmonicBergmanSpace p) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    u z = 0 :=
  u.eq_zero_of_notMem' hz

/-- Two elements of `DiskHarmonicBergmanSpace p` are equal iff they agree on
`Metric.ball (0 : ℂ) 1`. -/
@[ext]
theorem ext {u v : DiskHarmonicBergmanSpace p} (h : ∀ z ∈ ball (0 : ℂ) 1, u z = v z) : u = v := by
  refine DFunLike.ext u v fun z ↦ ?_
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [u.eq_zero_of_notMem hz, v.eq_zero_of_notMem hz]

/-- Construct an element of `DiskHarmonicBergmanSpace p` from any harmonic `L^p` function on the
open unit disc by extending it by `0` outside `Metric.ball (0 : ℂ) 1`. -/
def mkOfHarmonicOnNhd (p : ℝ) (u : ℂ → ℂ)
    (hu : InnerProductSpace.HarmonicOnNhd u (ball (0 : ℂ) 1))
    (hm : MemLp u (ENNReal.ofReal p) diskAreaMeasure) : DiskHarmonicBergmanSpace p where
  toFun := (ball (0 : ℂ) 1).indicator u
  harmonicOnNhd' z hz := by
    have heq : (ball (0 : ℂ) 1).indicator u =ᶠ[𝓝 z] u :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, fun _ hw ↦ indicator_of_mem hw u⟩
    exact (InnerProductSpace.harmonicAt_congr_nhds heq).mpr (hu z hz)
  memLp' := hm.ae_eq <| ae_mem_ball_diskAreaMeasure.mono fun _ hz ↦ (indicator_of_mem hz u).symm
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz u

/-- Definitional expansion of `DiskHarmonicBergmanSpace.mkOfHarmonicOnNhd`. -/
theorem mkOfHarmonicOnNhd_def (p : ℝ) (u : ℂ → ℂ)
    (hu : InnerProductSpace.HarmonicOnNhd u (ball (0 : ℂ) 1))
    (hm : MemLp u (ENNReal.ofReal p) diskAreaMeasure) (z : ℂ) :
    mkOfHarmonicOnNhd p u hu hm z = (ball (0 : ℂ) 1).indicator u z :=
  rfl

@[simp, grind =]
theorem mkOfHarmonicOnNhd_apply_of_mem (p : ℝ) (u : ℂ → ℂ)
    (hu : InnerProductSpace.HarmonicOnNhd u (ball (0 : ℂ) 1))
    (hm : MemLp u (ENNReal.ofReal p) diskAreaMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfHarmonicOnNhd p u hu hm z = u z :=
  indicator_of_mem hz u

/-- Outside `ball 0 1`, `mkOfHarmonicOnNhd` vanishes. -/
@[grind =]
theorem mkOfHarmonicOnNhd_apply_of_notMem (p : ℝ) (u : ℂ → ℂ)
    (hu : InnerProductSpace.HarmonicOnNhd u (ball (0 : ℂ) 1))
    (hm : MemLp u (ENNReal.ofReal p) diskAreaMeasure) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    mkOfHarmonicOnNhd p u hu hm z = 0 :=
  indicator_of_notMem hz u

/-- Zero element of `DiskHarmonicBergmanSpace p`. -/
instance instZero : Zero (DiskHarmonicBergmanSpace p) where
  zero := ⟨0, InnerProductSpace.harmonicOnNhd_const 0, MemLp.zero, fun _ _ ↦ rfl⟩

/-- Addition on `DiskHarmonicBergmanSpace p`. -/
instance instAdd : Add (DiskHarmonicBergmanSpace p) where
  add u v := ⟨u + v, u.harmonicOnNhd.add v.harmonicOnNhd, u.memLp.add v.memLp,
    fun _ hz ↦ by simp [u.eq_zero_of_notMem hz, v.eq_zero_of_notMem hz]⟩

/-- Negation on `DiskHarmonicBergmanSpace p`. -/
instance instNeg : Neg (DiskHarmonicBergmanSpace p) where
  neg u := ⟨-u, u.harmonicOnNhd.neg, u.memLp.neg, fun _ hz ↦ by simp [u.eq_zero_of_notMem hz]⟩

/-- Subtraction on `DiskHarmonicBergmanSpace p`. -/
instance instSub : Sub (DiskHarmonicBergmanSpace p) where
  sub u v := ⟨u - v, u.harmonicOnNhd.sub v.harmonicOnNhd, u.memLp.sub v.memLp,
    fun _ hz ↦ by simp [u.eq_zero_of_notMem hz, v.eq_zero_of_notMem hz]⟩

/-- Complex scalar multiplication on `DiskHarmonicBergmanSpace p`. -/
instance instSMulComplex : SMul ℂ (DiskHarmonicBergmanSpace p) where
  smul c u :=
    ⟨c • (u : ℂ → ℂ),
      by
        rw [show c • (u : ℂ → ℂ) = ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) ∘ u
          from funext fun x ↦ by simp]
        exact u.harmonicOnNhd.comp_CLM ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ),
      u.memLp.const_smul c, fun _ hz ↦ by simp [u.eq_zero_of_notMem hz]⟩

/-- Real scalar multiplication on `DiskHarmonicBergmanSpace p`. -/
instance instSMulReal : SMul ℝ (DiskHarmonicBergmanSpace p) where
  smul c u := ⟨c • (u : ℂ → ℂ), u.harmonicOnNhd.const_smul, u.memLp.const_smul c,
    fun _ hz ↦ by simp [u.eq_zero_of_notMem hz]⟩

@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : DiskHarmonicBergmanSpace p) z = 0 := rfl

@[simp, grind =] theorem add_apply (u v : DiskHarmonicBergmanSpace p) (z : ℂ) :
    (u + v) z = u z + v z := rfl

@[simp, grind =] theorem neg_apply (u : DiskHarmonicBergmanSpace p) (z : ℂ) : (-u) z = -u z := rfl

@[simp, grind =] theorem sub_apply (u v : DiskHarmonicBergmanSpace p) (z : ℂ) :
    (u - v) z = u z - v z := rfl

@[simp, grind =] theorem smul_apply (c : ℂ) (u : DiskHarmonicBergmanSpace p) (z : ℂ) :
    (c • u) z = c * u z := rfl

@[simp, grind =] theorem real_smul_apply (c : ℝ) (u : DiskHarmonicBergmanSpace p) (z : ℂ) :
    (c • u) z = (c : ℂ) * u z := by change c • u z = _; rw [Complex.real_smul]

/-- `AddCommGroup` structure on `DiskHarmonicBergmanSpace p`. -/
instance instAddCommGroup : AddCommGroup (DiskHarmonicBergmanSpace p) where
  add_assoc _ _ _ := by ext z _; simp [add_assoc]
  zero_add _ := by ext z _; simp
  add_zero _ := by ext z _; simp
  add_comm _ _ := by ext z _; simp [add_comm]
  neg_add_cancel _ := by ext z _; simp
  sub_eq_add_neg _ _ := by ext z _; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Complex `Module` structure on `DiskHarmonicBergmanSpace p`. -/
instance instModuleComplex : Module ℂ (DiskHarmonicBergmanSpace p) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp [mul_add]
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

/-- Real `Module` structure on `DiskHarmonicBergmanSpace p`. -/
instance instModuleReal : Module ℝ (DiskHarmonicBergmanSpace p) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

/-- Scalar tower `ℝ → ℂ → DiskHarmonicBergmanSpace p`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (DiskHarmonicBergmanSpace p) where
  smul_assoc r c u := by ext z _; simp [mul_assoc]

/-- The canonical `ℂ`-linear map embedding `DiskHarmonicBergmanSpace p` into
`Lp ℂ (ENNReal.ofReal p) diskAreaMeasure`. -/
def toLpLinearMap (p : ℝ) :
    DiskHarmonicBergmanSpace p →ₗ[ℂ] Lp ℂ (ENNReal.ofReal p) diskAreaMeasure where
  toFun u := u.memLp.toLp u
  map_add' u v := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (u + v).memLp,
      Lp.coeFn_add (u.memLp.toLp u) (v.memLp.toLp v),
      MemLp.coeFn_toLp u.memLp, MemLp.coeFn_toLp v.memLp] with z huv hadd hu hv
    rw [huv, hadd, Pi.add_apply, hu, hv]; rfl
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (c • u).memLp,
      Lp.coeFn_smul c (u.memLp.toLp u), MemLp.coeFn_toLp u.memLp] with z hcu hsmul hu
    rw [hcu, RingHom.id_apply, hsmul, Pi.smul_apply, hu]; rfl

/-- The canonical embedding `toLpLinearMap p` is injective. -/
theorem toLpLinearMap_injective (p : ℝ) : Function.Injective (toLpLinearMap p) := by
  intro u v huv
  have hcoe : ((u.memLp.toLp u : Lp ℂ (ENNReal.ofReal p) diskAreaMeasure) : ℂ → ℂ) =
      ((v.memLp.toLp v : Lp ℂ (ENNReal.ofReal p) diskAreaMeasure) : ℂ → ℂ) := by
    change ((toLpLinearMap p u : Lp ℂ (ENNReal.ofReal p) diskAreaMeasure) : ℂ → ℂ) =
      ((toLpLinearMap p v : Lp ℂ (ENNReal.ofReal p) diskAreaMeasure) : ℂ → ℂ)
    rw [huv]
  have hae : (u : ℂ → ℂ) =ᵐ[diskAreaMeasure] (v : ℂ → ℂ) := by
    filter_upwards [MemLp.coeFn_toLp u.memLp, MemLp.coeFn_toLp v.memLp] with z hu hv
    rw [← hu, ← hv, hcoe]
  rw [diskAreaMeasure_def] at hae
  exact ext (Measure.eqOn_open_of_ae_eq
    (Measure.absolutelyContinuous_smul ofReal_pi_inv_ne_zero' hae)
    isOpen_ball u.continuousOn v.continuousOn)

/-- The holomorphic monomial $z \mapsto z^n$ in `DiskHarmonicBergmanSpace p`. -/
def monomial (p : ℝ) (n : ℕ) : DiskHarmonicBergmanSpace p :=
  mkOfHarmonicOnNhd p (fun z ↦ z ^ n)
    (by exact harmonicOnNhd_of_differentiableOn isOpen_ball (differentiableOn_pow n)) <|
    MemLp.of_bound (continuous_pow n).aestronglyMeasurable 1 <|
      ae_norm_lt_one_diskAreaMeasure.mono fun z hz ↦ by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz.le

/-- Definitional expansion of `DiskHarmonicBergmanSpace.monomial`. -/
theorem monomial_def (p : ℝ) (n : ℕ) (z : ℂ) :
    monomial p n z = (ball (0 : ℂ) 1).indicator (fun w ↦ w ^ n) z :=
  rfl

@[simp, grind =]
theorem monomial_apply_of_mem (p : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    monomial p n z = z ^ n :=
  mkOfHarmonicOnNhd_apply_of_mem _ _ _ _ hz

/-- Outside `ball 0 1`, `monomial p n` vanishes. -/
@[grind =]
theorem monomial_apply_of_notMem (p : ℝ) (n : ℕ) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    monomial p n z = 0 :=
  mkOfHarmonicOnNhd_apply_of_notMem _ _ _ _ hz

/-- The anti-holomorphic monomial $z \mapsto \bar{z}^n$ in `DiskHarmonicBergmanSpace p`. -/
def conjMonomial (p : ℝ) (n : ℕ) : DiskHarmonicBergmanSpace p :=
  mkOfHarmonicOnNhd p (fun z ↦ star z ^ n)
    (by
      have h : InnerProductSpace.HarmonicOnNhd (fun z : ℂ ↦ z ^ n) (ball (0 : ℂ) 1) :=
        harmonicOnNhd_of_differentiableOn isOpen_ball (differentiableOn_pow n)
      simpa only [star_pow] using harmonicOnNhd_star_iff.mpr h) <|
    MemLp.of_bound (continuous_star.pow n).aestronglyMeasurable 1 <|
      ae_norm_lt_one_diskAreaMeasure.mono fun z hz ↦ by
        rw [norm_pow, norm_star]; exact pow_le_one₀ (norm_nonneg z) hz.le

/-- Definitional expansion of `DiskHarmonicBergmanSpace.conjMonomial`. -/
theorem conjMonomial_def (p : ℝ) (n : ℕ) (z : ℂ) :
    conjMonomial p n z = (ball (0 : ℂ) 1).indicator (fun w ↦ star w ^ n) z :=
  rfl

@[simp, grind =]
theorem conjMonomial_apply_of_mem (p : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    conjMonomial p n z = star z ^ n :=
  mkOfHarmonicOnNhd_apply_of_mem _ _ _ _ hz

/-- Outside `ball 0 1`, `conjMonomial p n` vanishes. -/
@[grind =]
theorem conjMonomial_apply_of_notMem (p : ℝ) (n : ℕ) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    conjMonomial p n z = 0 :=
  mkOfHarmonicOnNhd_apply_of_notMem _ _ _ _ hz

/-- `DiskHarmonicBergmanSpace p` is nontrivial (witnessed by `monomial p 0 ≠ 0`). -/
instance instNontrivial : Nontrivial (DiskHarmonicBergmanSpace p) :=
  ⟨⟨monomial p 0, 0, fun h ↦ by
    have h0 := congrArg (fun u : DiskHarmonicBergmanSpace p ↦ u 0) h
    simp [mem_ball_self zero_lt_one] at h0⟩⟩

end BasicAPI

section NormedStructure

variable {p : ℝ} [Fact (1 ≤ p)]

private lemma p_pos : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)

private lemma ofReal_p_ne_zero : ENNReal.ofReal p ≠ 0 :=
  (ENNReal.ofReal_pos.mpr p_pos).ne'

/-- `NormedAddCommGroup` structure on `DiskHarmonicBergmanSpace p` induced by its embedding into
`Lp ℂ (ENNReal.ofReal p) diskAreaMeasure`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (DiskHarmonicBergmanSpace p) :=
  NormedAddCommGroup.induced (DiskHarmonicBergmanSpace p)
    (Lp ℂ (ENNReal.ofReal p) diskAreaMeasure)
    (toLpLinearMap p).toAddMonoidHom (toLpLinearMap_injective p)

/-- Complex `NormedSpace` structure on `DiskHarmonicBergmanSpace p`. -/
instance instNormedSpace : NormedSpace ℂ (DiskHarmonicBergmanSpace p) :=
  NormedSpace.induced ℂ (DiskHarmonicBergmanSpace p)
    (Lp ℂ (ENNReal.ofReal p) diskAreaMeasure) (toLpLinearMap p)

/-- Real `NormedSpace` structure on `DiskHarmonicBergmanSpace p`. -/
instance instNormedSpaceReal : NormedSpace ℝ (DiskHarmonicBergmanSpace p) :=
  NormedSpace.restrictScalars ℝ ℂ (DiskHarmonicBergmanSpace p)

end NormedStructure

section ToLp

variable (p : ℝ) [Fact (1 ≤ p)]

/-- The canonical linear isometry
`DiskHarmonicBergmanSpace p →ₗᵢ[ℂ] Lp ℂ (ENNReal.ofReal p) diskAreaMeasure`. -/
def toLp :
    DiskHarmonicBergmanSpace p →ₗᵢ[ℂ] Lp ℂ (ENNReal.ofReal p) diskAreaMeasure where
  toLinearMap := toLpLinearMap p
  norm_map' _ := rfl

end ToLp

section NormedLemmas

variable {p : ℝ} [Fact (1 ≤ p)]

/-- Definitional expansion of `DiskHarmonicBergmanSpace.toLp`. -/
theorem toLp_def (u : DiskHarmonicBergmanSpace p) : toLp p u = u.memLp.toLp u :=
  rfl

/-- `toLp p u` agrees almost everywhere with `u` under `Complex.diskAreaMeasure`. -/
theorem toLp_coeFn_ae (u : DiskHarmonicBergmanSpace p) :
    (toLp p u : ℂ → ℂ) =ᵐ[diskAreaMeasure] u :=
  u.memLp.coeFn_toLp

/-- The norm of `u : DiskHarmonicBergmanSpace p` equals the `eLpNorm` of `u`. -/
theorem norm_eq_eLpNorm (u : DiskHarmonicBergmanSpace p) :
    ‖u‖ = (eLpNorm (u : ℂ → ℂ) (ENNReal.ofReal p) diskAreaMeasure).toReal := by
  change ‖u.memLp.toLp u‖ = _
  exact Lp.norm_toLp u u.memLp

/-- For `u : DiskHarmonicBergmanSpace p`, `z ↦ ‖u z‖ ^ p` is integrable against
`Complex.diskAreaMeasure`. -/
theorem integrable_norm_rpow (u : DiskHarmonicBergmanSpace p) :
    Integrable (fun z ↦ ‖u z‖ ^ p) diskAreaMeasure := by
  simpa [ENNReal.toReal_ofReal (p_pos (p := p)).le] using
    u.memLp.integrable_norm_rpow ofReal_p_ne_zero ENNReal.ofReal_ne_top

/-- The `p`-th power of the harmonic Bergman norm equals the area integral of `‖u z‖ ^ p`. -/
theorem norm_rpow_eq_integral (u : DiskHarmonicBergmanSpace p) :
    ‖u‖ ^ p = ∫ z, ‖u z‖ ^ p ∂diskAreaMeasure := by
  rw [norm_eq_eLpNorm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal ofReal_p_ne_zero ENNReal.ofReal_ne_top
      u.memLp.aestronglyMeasurable,
    ENNReal.toReal_ofReal (p_pos (p := p)).le, ← ENNReal.toReal_rpow,
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel (p_pos (p := p)).ne', Real.rpow_one,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) u.integrable_norm_rpow.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun z ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (p_pos (p := p)).le]

/-- If `‖u z‖ ≤ C` on `Metric.ball (0 : ℂ) 1` (`0 ≤ C`), then `‖u‖ ≤ C`. -/
theorem norm_le_of_forall_mem_ball_norm_le {u : DiskHarmonicBergmanSpace p} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z ∈ ball (0 : ℂ) 1, ‖u z‖ ≤ C) : ‖u‖ ≤ C := by
  have hpow : ‖u‖ ^ p ≤ C ^ p := by
    rw [norm_rpow_eq_integral]
    calc
      ∫ z, ‖u z‖ ^ p ∂diskAreaMeasure ≤ ∫ _z, C ^ p ∂diskAreaMeasure := by
        refine integral_mono_ae u.integrable_norm_rpow (integrable_const _) ?_
        filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
        exact Real.rpow_le_rpow (norm_nonneg _) (h z hz) (p_pos (p := p)).le
      _ = C ^ p := by simp
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) hC p_pos).mp hpow

end NormedLemmas

/-! ### Conjugation and Bergman Space Inclusions -/

section ConjugationAndInclusions

private lemma norm_eq_of_eq_star_on_ball {p : ℝ} [Fact (1 ≤ p)]
    (u v : DiskHarmonicBergmanSpace p) (h : ∀ z ∈ ball (0 : ℂ) 1, u z = star (v z)) :
    ‖u‖ = ‖v‖ := by
  have hpow : ‖u‖ ^ p = ‖v‖ ^ p := by
    rw [norm_rpow_eq_integral, norm_rpow_eq_integral]
    refine integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
    dsimp only
    rw [h z hz, norm_star]
  exact Real.rpow_left_injOn (p_pos (p := p)).ne' (norm_nonneg u) (norm_nonneg v) hpow

/-- Pointwise complex conjugation involution `u ↦ (z ↦ star (u z))` on
`DiskHarmonicBergmanSpace p`. -/
def conjMap (p : ℝ) [Fact (1 ≤ p)] :
    DiskHarmonicBergmanSpace p ≃ₗᵢ⋆[ℂ] DiskHarmonicBergmanSpace p where
  toFun u := mkOfHarmonicOnNhd p (fun z ↦ star (u z))
    (by exact harmonicOnNhd_star_iff.mpr u.harmonicOnNhd)
    (u.memLp.of_le_mul (c := 1)
      (continuous_star.comp_aestronglyMeasurable u.memLp.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by simp))
  invFun u := mkOfHarmonicOnNhd p (fun z ↦ star (u z))
    (by exact harmonicOnNhd_star_iff.mpr u.harmonicOnNhd)
    (u.memLp.of_le_mul (c := 1)
      (continuous_star.comp_aestronglyMeasurable u.memLp.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by simp))
  map_add' u v := by ext z hz; simp [hz]
  map_smul' c u := by ext z hz; simp [hz]
  left_inv u := by ext z hz; simp [hz]
  right_inv u := by ext z hz; simp [hz]
  norm_map' u := by exact norm_eq_of_eq_star_on_ball _ u fun z hz ↦ by simp [hz]

/-- Canonical isometric inclusion `DiskBergmanSpace p →ₗᵢ[ℂ] DiskHarmonicBergmanSpace p`. -/
def ofBergman (p : ℝ) [Fact (1 ≤ p)] :
    DiskBergmanSpace p →ₗᵢ[ℂ] DiskHarmonicBergmanSpace p where
  toFun f :=
    { toFun := f
      harmonicOnNhd' := by exact harmonicOnNhd_of_differentiableOn isOpen_ball f.differentiableOn
      memLp' := f.memLp
      eq_zero_of_notMem' := fun _ hz ↦ f.apply_of_notMem hz }
  map_add' f g := by ext z hz; simp
  map_smul' c f := by ext z hz; simp
  norm_map' f := by
    change ‖(⟨(f : ℂ → ℂ), _, f.memLp, _⟩ : DiskHarmonicBergmanSpace p)‖ = ‖f‖
    rw [norm_eq_eLpNorm, DiskBergmanSpace.norm_eq_eLpNorm]; rfl

/-- Canonical anti-linear isometric inclusion
`DiskBergmanSpace p →ₗᵢ⋆[ℂ] DiskHarmonicBergmanSpace p` given by `f ↦ (z ↦ star (f z))`. -/
def conjBergman (p : ℝ) [Fact (1 ≤ p)] :
    DiskBergmanSpace p →ₗᵢ⋆[ℂ] DiskHarmonicBergmanSpace p where
  toFun f :=
    { toFun := fun z ↦ star (f z)
      harmonicOnNhd' := by
        exact (harmonicOnNhd_star_iff (u := f)).mpr
          (harmonicOnNhd_of_differentiableOn isOpen_ball f.differentiableOn)
      memLp' := f.memLp.of_le_mul (c := 1)
        (continuous_star.comp_aestronglyMeasurable f.memLp.aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ by simp)
      eq_zero_of_notMem' := fun _ hz ↦ by simp [f.apply_of_notMem hz] }
  map_add' f g := by ext z hz; simp
  map_smul' c f := by ext z hz; simp
  norm_map' f := by
    change ‖({
      toFun := fun z ↦ star (f z)
      harmonicOnNhd' := _
      memLp' := _
      eq_zero_of_notMem' := _ } : DiskHarmonicBergmanSpace p)‖ = ‖f‖
    refine (norm_eq_of_eq_star_on_ball _ (ofBergman p f) fun z _ ↦ rfl).trans ?_
    exact (ofBergman p).norm_map f

section InclusionLemmas

variable {p : ℝ} [Fact (1 ≤ p)]

/-- Definitional expansion of `DiskHarmonicBergmanSpace.conjMap`. -/
theorem conjMap_def (u : DiskHarmonicBergmanSpace p) (z : ℂ) :
    conjMap p u z = (ball (0 : ℂ) 1).indicator (fun w ↦ star (u w)) z :=
  rfl

@[simp, grind =]
theorem conjMap_apply_of_mem (u : DiskHarmonicBergmanSpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    conjMap p u z = star (u z) := by
  rw [conjMap_def, indicator_of_mem hz]

/-- Outside `ball 0 1`, `conjMap p u` vanishes. -/
@[grind =]
theorem conjMap_apply_of_notMem (u : DiskHarmonicBergmanSpace p) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) :
    conjMap p u z = 0 := by
  rw [conjMap_def, indicator_of_notMem hz]

@[simp]
theorem conjMap_symm : (conjMap p).symm = conjMap p := rfl

@[simp]
theorem conjMap_monomial (n : ℕ) : conjMap p (monomial p n) = conjMonomial p n := by
  ext z hz; simp [hz]

@[simp]
theorem conjMap_conjMonomial (n : ℕ) : conjMap p (conjMonomial p n) = monomial p n := by
  ext z hz; simp [hz]

/-- Definitional expansion of `DiskHarmonicBergmanSpace.ofBergman`. -/
theorem ofBergman_def (f : DiskBergmanSpace p) (z : ℂ) : ofBergman p f z = f z :=
  rfl

@[simp, grind =]
theorem ofBergman_apply (f : DiskBergmanSpace p) (z : ℂ) : ofBergman p f z = f z :=
  rfl

@[simp]
theorem ofBergman_monomial (n : ℕ) :
    ofBergman p (DiskBergmanSpace.monomial p n) = monomial p n := by
  ext z hz; simp [hz]

/-- Definitional expansion of `DiskHarmonicBergmanSpace.conjBergman`. -/
theorem conjBergman_def (f : DiskBergmanSpace p) (z : ℂ) : conjBergman p f z = star (f z) :=
  rfl

@[simp, grind =]
theorem conjBergman_apply (f : DiskBergmanSpace p) (z : ℂ) : conjBergman p f z = star (f z) :=
  rfl

/-- `conjBergman p f` equals `conjMap p (ofBergman p f)`. -/
theorem conjBergman_eq_conjMap_ofBergman (f : DiskBergmanSpace p) :
    conjBergman p f = conjMap p (ofBergman p f) := by
  ext z hz; simp [hz]

@[simp]
theorem conjBergman_monomial (n : ℕ) :
    conjBergman p (DiskBergmanSpace.monomial p n) = conjMonomial p n := by
  ext z hz; simp [hz]

end InclusionLemmas

end ConjugationAndInclusions

/-! ### Point Evaluation and Completeness -/

section PointEvaluationAndCompleteness

variable {p : ℝ} [Fact (1 ≤ p)]

/-- **Interior point-evaluation bound for $b^p(\mathbb{D})$**:
for every `u : DiskHarmonicBergmanSpace p` and `z ∈ Metric.ball (0 : ℂ) 1`,
`‖u z‖ ≤ (1 - ‖z‖) ^ (-(2 / p)) * ‖u‖`. -/
theorem norm_eval_le (u : DiskHarmonicBergmanSpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖u z‖ ≤ (1 - ‖z‖) ^ (-(2 / p)) * ‖u‖ := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  have h_le : ∀ ρ ∈ Ioo (0 : ℝ) (1 - ‖z‖),
      ‖u z‖ ^ p ≤ (ρ ^ 2)⁻¹ * ‖u‖ ^ p := by
    intro ρ ⟨hρ0, hρ_lt⟩
    have hsub : closedBall z ρ ⊆ ball (0 : ℂ) 1 := fun w hw ↦ by
      rw [mem_ball_zero_iff]
      have hdist := mem_closedBall.mp hw
      rw [dist_eq_norm] at hdist
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ ρ + ‖z‖ := by linarith
        _ < 1 := by linarith
    have hvol_real : volume.real (ball z ρ) = Real.pi * ρ ^ 2 := by
      rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hρ0.le, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]
    let μr : Measure ℂ := (volume (ball z ρ))⁻¹ • volume.restrict (ball z ρ)
    have hμr_prob : IsProbabilityMeasure μr := ⟨by
      change ((volume (ball z ρ))⁻¹ • volume.restrict (ball z ρ)) univ = 1
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel (measure_ball_pos (volume : Measure ℂ) z hρ0).ne'
        measure_ball_lt_top.ne⟩
    have hinv_ne : (volume (ball z ρ))⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (measure_ball_pos (volume : Measure ℂ) z hρ0).ne'
    have hu_cont := u.continuousOn.mono hsub
    have hu_int : Integrable (fun w ↦ ‖u w‖) μr :=
      ((hu_cont.norm.integrableOn_compact (isCompact_closedBall z ρ)).mono_set
        ball_subset_closedBall).smul_measure hinv_ne
    have hup_int : Integrable (fun w ↦ ‖u w‖ ^ p) μr :=
      (((hu_cont.norm.rpow_const fun _ _ ↦ Or.inr (p_pos (p := p)).le).integrableOn_compact
        (isCompact_closedBall z ρ)).mono_set ball_subset_closedBall).smul_measure hinv_ne
    have hball_mvp := (u.harmonicOnNhd.mono hsub).setIntegral_ball_eq (μ := (volume : Measure ℂ))
    have hmvp : u z = ∫ w, u w ∂μr := by
      rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real, hball_mvp, hvol_real,
        smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    calc
      ‖u z‖ ^ p ≤ (∫ w, ‖u w‖ ∂μr) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) (hmvp ▸ norm_integral_le_integral_norm _)
          (p_pos (p := p)).le
      _ ≤ ∫ w, ‖u w‖ ^ p ∂μr :=
        DiskBergmanSpace.rpow_integral_norm_le_integral_norm_rpow (p := p) hu_int hup_int
      _ = (ρ ^ 2)⁻¹ * (Real.pi⁻¹ * ∫ w in ball z ρ, ‖u w‖ ^ p) := by
        rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real, hvol_real, smul_eq_mul]
        ring
      _ ≤ (ρ ^ 2)⁻¹ * ∫ w, ‖u w‖ ^ p ∂diskAreaMeasure := by
        rw [integral_diskAreaMeasure_eq, smul_eq_mul]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
          (inv_nonneg.mpr Real.pi_pos.le)) (by positivity)
        exact setIntegral_mono_set (integrable_diskAreaMeasure_iff.mp u.integrable_norm_rpow)
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (Eventually.of_forall (ball_subset_closedBall.trans hsub))
      _ = (ρ ^ 2)⁻¹ * ‖u‖ ^ p := by rw [norm_rpow_eq_integral]
  have htend : Tendsto (fun ρ : ℝ ↦ (ρ ^ 2)⁻¹ * ‖u‖ ^ p)
      (𝓝[<] (1 - ‖z‖)) (𝓝 (((1 - ‖z‖) ^ 2)⁻¹ * ‖u‖ ^ p)) := by
    have hcont : ContinuousAt (fun ρ : ℝ ↦ (ρ ^ 2)⁻¹) (1 - ‖z‖) :=
      (continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 h1z_pos.ne')
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).mul_const (‖u‖ ^ p)
  have hpow_le : ‖u z‖ ^ p ≤ ((1 - ‖z‖) ^ 2)⁻¹ * ‖u‖ ^ p :=
    ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT h1z_pos) h_le)
  have hrhs_eq : ((1 - ‖z‖) ^ 2)⁻¹ * ‖u‖ ^ p = ((1 - ‖z‖) ^ (-(2 / p)) * ‖u‖) ^ p := by
    rw [Real.mul_rpow (Real.rpow_nonneg h1z_pos.le _) (norm_nonneg u),
      ← Real.rpow_mul h1z_pos.le, neg_mul, div_mul_cancel₀ 2 (p_pos (p := p)).ne',
      Real.rpow_neg h1z_pos.le]
    norm_cast
  rw [hrhs_eq] at hpow_le
  exact (Real.rpow_le_rpow_iff (norm_nonneg _)
    (mul_nonneg (Real.rpow_nonneg h1z_pos.le _) (norm_nonneg _)) p_pos).mp hpow_le

/-- Uniform pointwise bound on any compact subset of `Metric.ball (0 : ℂ) 1`. -/
theorem exists_norm_eval_le_on_compact {K : Set ℂ} (hK : IsCompact K)
    (hKsub : K ⊆ ball (0 : ℂ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : DiskHarmonicBergmanSpace p, ∀ z ∈ K, ‖u z‖ ≤ C * ‖u‖ := by
  by_cases hne : K.Nonempty
  · obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    have hpos : 0 < 1 - ‖z₀‖ := sub_pos.mpr (mem_ball_zero_iff.mp (hKsub hz₀))
    refine ⟨(1 - ‖z₀‖) ^ (-(2 / p)), Real.rpow_nonneg hpos.le _, fun u z hz ↦ ?_⟩
    have hz_le : ‖z‖ ≤ ‖z₀‖ := hmax hz
    have hpow := Real.rpow_le_rpow_of_nonpos hpos (show 1 - ‖z₀‖ ≤ 1 - ‖z‖ by linarith)
      (neg_nonpos.mpr (div_nonneg zero_le_two (p_pos (p := p)).le))
    exact (u.norm_eval_le (hKsub hz)).trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg u))
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨0, le_rfl, fun _ _ hz ↦ (hne ▸ hz).elim⟩

section EvalCLM

variable (p)

/-- Bounded point-evaluation functional `u ↦ u z` on `DiskHarmonicBergmanSpace p`
for `z ∈ Metric.ball (0 : ℂ) 1`. -/
def evalCLM (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    DiskHarmonicBergmanSpace p →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u z
      map_add' := fun u v ↦ add_apply u v z
      map_smul' := fun c u ↦ smul_apply c u z }
    ((1 - ‖z‖) ^ (-(2 / p))) (fun u ↦ u.norm_eval_le hz)

end EvalCLM

@[simp, grind =]
theorem evalCLM_apply (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (u : DiskHarmonicBergmanSpace p) :
    evalCLM p z hz u = u z :=
  rfl

/-- Operator norm bound `‖evalCLM p z hz‖ ≤ (1 - ‖z‖) ^ (-(2 / p))`. -/
theorem norm_evalCLM_le (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖evalCLM p z hz‖ ≤ (1 - ‖z‖) ^ (-(2 / p)) := by
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  exact LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg h1z_pos.le _) _

/-- `DiskHarmonicBergmanSpace p` ($1 \le p < \infty$) is a complete normed space (Banach space). -/
instance instCompleteSpace : CompleteSpace (DiskHarmonicBergmanSpace p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    ((toLp p).isometry.uniformContinuous.comp_cauchySeq hu)
  have hunif : ∀ K : Set ℂ, K ⊆ ball (0 : ℂ) 1 → IsCompact K →
      UniformCauchySeqOn (fun n z ↦ u n z) atTop K := fun K hKsub hK ↦ by
    obtain ⟨C, _, hC⟩ := exists_norm_eval_le_on_compact (p := p) hK hKsub
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / (C + 1)) (div_pos hε (by linarith))
    refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
    have hbound := hC (u m - u n) z hz
    rw [sub_apply, ← dist_eq_norm] at hbound
    calc
      dist (u m z) (u n z) ≤ C * ‖u m - u n‖ := hbound
      _ ≤ (C + 1) * dist (u m) (u n) := by
        rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  let g : ℂ → ℂ := fun z ↦ limUnder atTop (fun n ↦ u n z)
  have hpoint : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ u n z) atTop (𝓝 (g z)) := fun z hz ↦
    ((hunif {z} (singleton_subset_iff.mpr hz) isCompact_singleton).cauchySeq
      (mem_singleton z)).tendsto_limUnder
  have hloc : TendstoLocallyUniformlyOn (fun n z ↦ u n z) g atTop (ball (0 : ℂ) 1) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr fun K hKsub hK ↦
      (hunif K hKsub hK).tendstoUniformlyOn_of_tendsto fun z hz ↦ hpoint z (hKsub hz)
  have hloc_clm : ∀ L : ℂ →L[ℝ] ℝ,
      TendstoLocallyUniformlyOn (fun n ↦ L ∘ u n) (L ∘ g) atTop (ball (0 : ℂ) 1) := fun L ↦
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr fun K hKsub hK ↦
      L.uniformContinuous.comp_tendstoUniformlyOn
        ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hloc K hKsub hK)
  have hg_re : InnerProductSpace.HarmonicOnNhd (Complex.reCLM ∘ g) (ball (0 : ℂ) 1) :=
    TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn isOpen_ball
      (Eventually.of_forall fun n ↦ (u n).harmonicOnNhd.comp_CLM Complex.reCLM)
      (hloc_clm Complex.reCLM)
  have hg_im : InnerProductSpace.HarmonicOnNhd (Complex.imCLM ∘ g) (ball (0 : ℂ) 1) :=
    TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn isOpen_ball
      (Eventually.of_forall fun n ↦ (u n).harmonicOnNhd.comp_CLM Complex.imCLM)
      (hloc_clm Complex.imCLM)
  have hg_harm : InnerProductSpace.HarmonicOnNhd g (ball (0 : ℂ) 1) :=
    harmonicOnNhd_of_re_im hg_re hg_im
  obtain ⟨ns, hns, hns_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hv_ae : (v : ℂ → ℂ) =ᵐ[diskAreaMeasure] g := by
    filter_upwards [hns_lim, ae_all_iff.mpr fun n ↦ (u n).toLp_coeFn_ae,
      ae_mem_ball_diskAreaMeasure] with z hz hzu hzB
    exact tendsto_nhds_unique hz
      (((hpoint z hzB).comp hns.tendsto_atTop).congr fun n ↦ (hzu (ns n)).symm)
  let U : DiskHarmonicBergmanSpace p := mkOfHarmonicOnNhd p g hg_harm ((Lp.memLp v).ae_eq hv_ae)
  have hU_toLp : toLp p U = v := by
    apply Lp.ext
    filter_upwards [U.toLp_coeFn_ae, hv_ae, ae_mem_ball_diskAreaMeasure] with z h1 h2 hzB
    rw [h1, mkOfHarmonicOnNhd_apply_of_mem _ _ _ _ hzB, ← h2]
  refine ⟨U, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hv ε hε] with n hn
  rw [← (toLp p).isometry.dist_eq, hU_toLp]
  exact hn

end PointEvaluationAndCompleteness

end DiskHarmonicBergmanSpace

/-! ### Holomorphic and Anti-Holomorphic Decomposition -/

section HolomorphicDecomposition

/-- Any function `u : ℂ → ℂ` harmonic on `Metric.ball (0 : ℂ) 1` splits as
`u z = f z + star (g z)` with `f, g` holomorphic on `Metric.ball (0 : ℂ) 1` and `f 0 = 0`. -/
theorem exists_holomorphic_add_conj_of_harmonicOnNhd {u : ℂ → ℂ}
    (hu : InnerProductSpace.HarmonicOnNhd u (ball (0 : ℂ) 1)) :
    ∃ f g : ℂ → ℂ, DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ f 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, u z = f z + star (g z) := by
  obtain ⟨F₁, hF₁_an, hF₁_re⟩ :=
    InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (hu.comp_CLM Complex.reCLM)
  obtain ⟨F₂, hF₂_an, hF₂_re⟩ :=
    InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (hu.comp_CLM Complex.imCLM)
  let f₀ : ℂ → ℂ := fun z ↦ (F₁ z + Complex.I * F₂ z) / 2
  let g₀ : ℂ → ℂ := fun z ↦ (F₁ z - Complex.I * F₂ z) / 2
  let f : ℂ → ℂ := fun z ↦ f₀ z - f₀ 0
  let g : ℂ → ℂ := fun z ↦ g₀ z + star (f₀ 0)
  have hf₀_diff : DifferentiableOn ℂ f₀ (ball (0 : ℂ) 1) :=
    ((hF₁_an.differentiableOn.add
      ((differentiableOn_const _).mul hF₂_an.differentiableOn)).div_const 2)
  have hg₀_diff : DifferentiableOn ℂ g₀ (ball (0 : ℂ) 1) :=
    ((hF₁_an.differentiableOn.sub
      ((differentiableOn_const _).mul hF₂_an.differentiableOn)).div_const 2)
  refine ⟨f, g, hf₀_diff.sub (differentiableOn_const _), hg₀_diff.add (differentiableOn_const _),
    sub_self _, fun z hz ↦ ?_⟩
  have h1 : ((u z).re : ℂ) = (F₁ z + star (F₁ z)) / 2 := by
    have hre := hF₁_re hz
    simp only [Function.comp_apply, Complex.reCLM_apply] at hre
    rw [← hre, Complex.star_def, Complex.add_conj]
    simp
  have h2 : ((u z).im : ℂ) = (F₂ z + star (F₂ z)) / 2 := by
    have him := hF₂_re hz
    simp only [Function.comp_apply, Complex.imCLM_apply] at him
    rw [← him, Complex.star_def, Complex.add_conj]
    simp
  have hu_eq : u z = ((u z).re : ℂ) + Complex.I * ((u z).im : ℂ) := by
    rw [mul_comm]; exact (Complex.re_add_im (u z)).symm
  rw [hu_eq, h1, h2]
  simp only [f, g, f₀, g₀, star_add, star_div₀, star_sub, star_mul', star_star, star_ofNat]
  simp only [Complex.star_def, conj_I]
  ring_nf

/-- Circle-average Pythagorean identity for `f + star ∘ g` when `f 0 = 0`:
for `f, g` holomorphic on `Metric.ball (0 : ℂ) 1` with `f 0 = 0` and `0 ≤ ρ < 1`,
`Real.circleAverage (fun z ↦ ‖f z + star (g z)‖ ^ 2) 0 ρ =`
`Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 ρ + Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) 0 ρ`. -/
theorem circleAverage_norm_sq_add_conj_eq {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Real.circleAverage (fun z ↦ ‖f z + star (g z)‖ ^ 2) 0 ρ =
      Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 ρ +
        Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) 0 ρ := by
  have hsub : sphere (0 : ℂ) |ρ| ⊆ ball (0 : ℂ) 1 := by
    rw [abs_of_nonneg hρ0]; exact sphere_subset_closedBall.trans (closedBall_subset_ball hρ1)
  have hci_f : CircleIntegrable (fun z ↦ ‖f z‖ ^ 2) 0 ρ :=
    ((hf.continuousOn.mono hsub).norm.pow 2).circleIntegrable'
  have hci_g : CircleIntegrable (fun z ↦ ‖g z‖ ^ 2) 0 ρ :=
    ((hg.continuousOn.mono hsub).norm.pow 2).circleIntegrable'
  have hci_fg : CircleIntegrable (fun z ↦ f z * g z) 0 ρ :=
    ((hf.continuousOn.mono hsub).mul (hg.continuousOn.mono hsub)).circleIntegrable'
  have hci_cross : CircleIntegrable (fun z ↦ 2 * (f z * g z).re) 0 ρ :=
    (continuousOn_const.mul
      (Complex.continuous_re.comp_continuousOn
        ((hf.continuousOn.mono hsub).mul (hg.continuousOn.mono hsub)))).circleIntegrable'
  have hcross_zero : Real.circleAverage (fun z ↦ 2 * (f z * g z).re) 0 ρ = 0 := by
    have hcomm := ((2 : ℝ) • Complex.reCLM).circleAverage_comp_comm hci_fg
    change Real.circleAverage (fun z ↦ 2 * (f z * g z).re) 0 ρ =
      2 * (Real.circleAverage (fun z ↦ f z * g z) 0 ρ).re at hcomm
    have hdiff : DiffContOnCl ℂ (fun z ↦ f z * g z) (ball (0 : ℂ) |ρ|) := by
      rw [abs_of_nonneg hρ0]
      exact ⟨(hf.mul hg).mono (ball_subset_ball hρ1.le),
        (hf.continuousOn.mul hg.continuousOn).mono
          (closure_ball_subset_closedBall.trans (closedBall_subset_ball hρ1))⟩
    rw [hcomm, hdiff.circleAverage, hf0, zero_mul, Complex.zero_re, mul_zero]
  have hpt : ∀ z : ℂ, ‖f z + star (g z)‖ ^ 2 =
      (‖f z‖ ^ 2 + ‖g z‖ ^ 2) + 2 * (f z * g z).re := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.star_def,
      Complex.normSq_conj, Complex.conj_conj, mul_re]
  simp_rw [hpt]
  change Real.circleAverage (((fun z ↦ ‖f z‖ ^ 2) + fun z ↦ ‖g z‖ ^ 2) +
    fun z ↦ 2 * (f z * g z).re) 0 ρ = _
  rw [Real.circleAverage_add (hci_f.add hci_g) hci_cross, hcross_zero, add_zero,
    Real.circleAverage_add hci_f hci_g]

/-- Uniqueness for the holomorphic plus anti-holomorphic decomposition on
`Metric.ball (0 : ℂ) 1`: if `f, g` are holomorphic on `Metric.ball (0 : ℂ) 1` with `f 0 = 0` and
`f z + star (g z) = 0` on `Metric.ball (0 : ℂ) 1`, then `f = 0` and `g = 0` on
`Metric.ball (0 : ℂ) 1`. -/
theorem eq_zero_of_holomorphic_add_conj_eq_zero {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z + star (g z) = 0) :
    (∀ z ∈ ball (0 : ℂ) 1, f z = 0) ∧ (∀ z ∈ ball (0 : ℂ) 1, g z = 0) := by
  have hcircle_zero : ∀ {h : ℂ → ℂ}, ContinuousOn h (ball (0 : ℂ) 1) →
      (∀ ρ ∈ Ioo (0 : ℝ) 1, Real.circleAverage (fun z ↦ ‖h z‖ ^ 2) 0 ρ = 0) →
      ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → h z = 0 := by
    intro h hh havg z hz hz0
    have hρ0 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hρ1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h0 := havg ‖z‖ ⟨hρ0, hρ1⟩
    rw [Real.circleAverage_def, smul_eq_mul, mul_eq_zero] at h0
    have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖h (circleMap 0 ‖z‖ θ)‖ ^ 2 = 0 :=
      h0.resolve_left (inv_ne_zero Real.two_pi_pos.ne')
    have hcont_circ : Continuous (fun θ : ℝ ↦ ‖h (circleMap 0 ‖z‖ θ)‖ ^ 2) := by
      have hmaps : ∀ θ : ℝ, circleMap 0 ‖z‖ θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ0]; exact hρ1
      exact (hh.comp_continuous (continuous_circleMap 0 ‖z‖) hmaps).norm.pow 2
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      MeasureTheory.integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hcont_circ.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)] at hint0
    have hae : (fun θ : ℝ ↦ ‖h (circleMap 0 ‖z‖ θ)‖ ^ 2) =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))]
        0 := hint0.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl))
    have hIoo : EqOn (fun θ : ℝ ↦ ‖h (circleMap 0 ‖z‖ θ)‖ ^ 2) 0 (Ioo 0 (2 * Real.pi)) :=
      Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hcont_circ.continuousOn continuousOn_const
    have hIcc : EqOn (fun θ : ℝ ↦ ‖h (circleMap 0 ‖z‖ θ)‖ ^ 2) 0 (Icc 0 (2 * Real.pi)) :=
      hIoo.of_subset_closure hcont_circ.continuousOn continuousOn_const Ioo_subset_Icc_self
        (closure_Ioo Real.two_pi_pos.ne).symm.subset
    let θ : ℝ := if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
    have hθ_mem : θ ∈ Icc 0 (2 * Real.pi) := by
      dsimp only [θ]
      split_ifs with harg
      · exact ⟨harg, (Complex.arg_le_pi z).trans (by linarith [Real.pi_pos])⟩
      · have hgt := Complex.neg_pi_lt_arg z
        constructor <;> linarith [Real.pi_pos]
    have hθ_map : circleMap 0 ‖z‖ θ = z := by
      dsimp only [θ]
      split_ifs
      · simp only [circleMap, zero_add, Complex.norm_mul_exp_arg_mul_I]
      · rw [periodic_circleMap 0 ‖z‖ (Complex.arg z)]
        simp only [circleMap, zero_add, Complex.norm_mul_exp_arg_mul_I]
    have hsq := hIcc hθ_mem
    simp only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] at hsq
    rwa [← hθ_map]
  have hsum_zero : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 ρ = 0 ∧
        Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) 0 ρ = 0 := fun ρ ⟨hρ0, hρ1⟩ ↦ by
    have hsub : sphere (0 : ℂ) |ρ| ⊆ ball (0 : ℂ) 1 := by
      rw [abs_of_pos hρ0]; exact sphere_subset_closedBall.trans (closedBall_subset_ball hρ1)
    have hzero : Real.circleAverage (fun z ↦ ‖f z + star (g z)‖ ^ 2) 0 ρ = 0 := by
      have hcongr : Real.circleAverage (fun z ↦ ‖f z + star (g z)‖ ^ 2) 0 ρ =
          Real.circleAverage (fun _ ↦ (0 : ℝ)) 0 ρ :=
        Real.circleAverage_congr_sphere fun w hw ↦ by
          rw [hfg w (hsub hw), norm_zero, zero_pow two_ne_zero]
      rw [hcongr, Real.circleAverage_const]
    have heq := circleAverage_norm_sq_add_conj_eq hf hg hf0 hρ0.le hρ1
    rw [hzero] at heq
    have hf_nn : 0 ≤ Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 ρ :=
      Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ sq_nonneg _
    have hg_nn : 0 ≤ Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) 0 ρ :=
      Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ sq_nonneg _
    exact ⟨by linarith, by linarith⟩
  have hg0 : g 0 = 0 := by
    have h0 := hfg 0 (mem_ball_self zero_lt_one)
    rw [hf0, zero_add, star_eq_zero] at h0
    exact h0
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hz0 : z = 0
    · exact hz0 ▸ hf0
    · exact hcircle_zero hf.continuousOn (fun ρ hρ ↦ (hsum_zero ρ hρ).1) z hz hz0
  · by_cases hz0 : z = 0
    · exact hz0 ▸ hg0
    · exact hcircle_zero hg.continuousOn (fun ρ hρ ↦ (hsum_zero ρ hρ).2) z hz hz0

end HolomorphicDecomposition

end Complex

end
