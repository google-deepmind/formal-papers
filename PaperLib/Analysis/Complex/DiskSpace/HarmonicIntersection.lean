/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.HarmonicConjugate
public import PaperLib.Topology.Baire.CountableFMetric

/-!
# Harmonic Intersection Hardy F-Spaces $\bigcap_{p < a} h^p(\mathbb{D})$ ($0 < a \le \infty$)

This module constructs the canonical cofinal exponent tower `Complex.cofinalHardyExp` and the
harmonic intersection Hardy F-space `Complex.HarmonicHardySpaceBelow a` modeling
$\bigcap_{p < a} h^p(\mathbb{D})$ for `0 < a ≤ ∞` on top of `Complex.HarmonicHardySpace` and
`Metric.countableSumMetricSpace`:

1. **Canonical cofinal exponent sequence**: `Complex.cofinalHardyExp a n` (`n + 1` for `a = ⊤`,
   `a.toReal * (1 - 1 / (n + 2))` for `0 < a < ⊤`), with positivity, upper bound below `a`,
   strict monotonicity, and cofinality (`exists_le_cofinalHardyExp`).
2. **Carrier & algebraic structure**: `Complex.HarmonicHardySpaceBelow a` (`FunLike`, `@[ext]`,
   `mkOfHarmonicOnNhd`, `AddCommGroup`, `Module ℝ`, and injective embeddings `toHarmonicHardy`).
3. **Levelwise distance, cofinal F-metric, completeness & TVS structure**: `levelDist` and
   `levelDist_mono`, `instMetricSpace` via `Metric.countableSumMetricSpace`,
   `tendsto_iff_forall_tendsto_toHarmonicHardy`, `uniformSpace_eq_of_strictMono`,
   `topologicalSpace_eq_of_strictMono`, completeness `instCompleteSpace`, `baireSpace`, and
   Hausdorff real TVS instances (`instContinuousAdd`, `instIsTopologicalAddGroup`,
   `instContinuousSMul`, `instT2Space`).
4. **Embeddings, nontriviality, locally uniform convergence & conjugation**: `toHarmonicHardyCLM`,
   `ofHarmonicHardy`, `constFun`, `nontrivial`, `tendstoLocallyUniformlyOn_of_tendsto`, and
   normalized harmonic conjugate `conj` with Borel--Carathéodory and $h^2$-Parseval continuity.

## Main declarations

- `Complex.cofinalHardyExp`, `Complex.cofinalHardyExp_def`, `Complex.cofinalHardyExp_pos`,
  `Complex.ofReal_cofinalHardyExp_lt`, `Complex.strictMono_cofinalHardyExp`,
  `Complex.exists_le_cofinalHardyExp`
- `Complex.HarmonicHardySpaceBelow`, `Complex.HarmonicHardySpaceBelow.ext`,
  `Complex.HarmonicHardySpaceBelow.eq_zero_of_notMem`,
  `Complex.HarmonicHardySpaceBelow.harmonicOnNhd`, `Complex.HarmonicHardySpaceBelow.harmonicAt`,
  `Complex.HarmonicHardySpaceBelow.continuousOn`, `Complex.HarmonicHardySpaceBelow.hardyBound`,
  `Complex.HarmonicHardySpaceBelow.mkOfHarmonicOnNhd`,
  `Complex.HarmonicHardySpaceBelow.toHarmonicHardy`,
  `Complex.HarmonicHardySpaceBelow.toHarmonicHardy_injective`
- `Complex.HarmonicHardySpaceBelow.levelDist`, `Complex.HarmonicHardySpaceBelow.levelDist_def`,
  `Complex.HarmonicHardySpaceBelow.levelDist_eq`,
  `Complex.HarmonicHardySpaceBelow.levelDist_nonneg`,
  `Complex.HarmonicHardySpaceBelow.levelDist_self`,
  `Complex.HarmonicHardySpaceBelow.levelDist_comm`,
  `Complex.HarmonicHardySpaceBelow.levelDist_triangle`,
  `Complex.HarmonicHardySpaceBelow.levelDist_add_right`,
  `Complex.HarmonicHardySpaceBelow.levelDist_eq_zero_iff`,
  `Complex.HarmonicHardySpaceBelow.levelDist_mono`
- `Complex.HarmonicHardySpaceBelow.instMetricSpace`, `Complex.HarmonicHardySpaceBelow.dist_def`,
  `Complex.HarmonicHardySpaceBelow.tendsto_iff_forall_tendsto_toHarmonicHardy`,
  `Complex.HarmonicHardySpaceBelow.uniformSpace_eq_of_strictMono`,
  `Complex.HarmonicHardySpaceBelow.topologicalSpace_eq_of_strictMono`,
  `Complex.HarmonicHardySpaceBelow.instCompleteSpace`,
  `Complex.HarmonicHardySpaceBelow.baireSpace`,
  `Complex.HarmonicHardySpaceBelow.instContinuousAdd`,
  `Complex.HarmonicHardySpaceBelow.instIsTopologicalAddGroup`,
  `Complex.HarmonicHardySpaceBelow.instContinuousSMul`,
  `Complex.HarmonicHardySpaceBelow.instT2Space`
- `Complex.HarmonicHardySpaceBelow.toHarmonicHardyCLM`,
  `Complex.HarmonicHardySpaceBelow.ofHarmonicHardy`, `Complex.HarmonicHardySpaceBelow.constFun`,
  `Complex.HarmonicHardySpaceBelow.nontrivial`,
  `Complex.HarmonicHardySpaceBelow.tendstoLocallyUniformlyOn_of_tendsto`,
  `Complex.HarmonicHardySpaceBelow.conj`, `Complex.HarmonicHardySpaceBelow.conj_def`,
  `Complex.HarmonicHardySpaceBelow.harmonicOnNhd_conj`,
  `Complex.HarmonicHardySpaceBelow.tendstoLocallyUniformlyOn_conj`,
  `Complex.HarmonicHardySpaceBelow.tendstoLocallyUniformlyOn_conj_via_h2`

## References

* C. Pandis, *Some results of topological genericity*, arXiv:2309.15042 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### Section 1: Canonical Cofinal Exponent Tower -/

/-- Canonical strictly increasing sequence of positive exponents converging upward to `a : ℝ≥0∞`
(defined as `n + 1` when `a = ⊤`, and `a.toReal * (1 - 1 / (n + 2))` when `a ≠ ⊤`). -/
noncomputable def cofinalHardyExp (a : ℝ≥0∞) (n : ℕ) : ℝ :=
  if a = ⊤ then (n : ℝ) + 1 else a.toReal * (1 - 1 / ((n : ℝ) + 2))

/-- Definitional expansion of `Complex.cofinalHardyExp`. -/
theorem cofinalHardyExp_def (a : ℝ≥0∞) (n : ℕ) :
    cofinalHardyExp a n = if a = ⊤ then (n : ℝ) + 1 else a.toReal * (1 - 1 / ((n : ℝ) + 2)) :=
  rfl

/-- Every term of `Complex.cofinalHardyExp a` is strictly positive whenever `0 < a`. -/
theorem cofinalHardyExp_pos {a : ℝ≥0∞} [Fact (0 < a)] (n : ℕ) : 0 < cofinalHardyExp a n := by
  rw [cofinalHardyExp_def]
  split_ifs with ha
  · positivity
  · have ha0 : (0 : ℝ≥0∞) < a := Fact.out
    have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha0.ne' ha
    have hfac : 0 < 1 - 1 / ((n : ℝ) + 2) := by
      have hgt : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : 1 / ((n : ℝ) + 2) < 1 := div_lt_one (by positivity) |>.mpr hgt
      linarith
    exact mul_pos ha_pos hfac

/-- Every term of `Complex.cofinalHardyExp a` lies strictly below `a` in `ℝ≥0∞`. -/
theorem ofReal_cofinalHardyExp_lt {a : ℝ≥0∞} [Fact (0 < a)] (n : ℕ) :
    ENNReal.ofReal (cofinalHardyExp a n) < a := by
  rw [cofinalHardyExp_def]
  split_ifs with ha
  · subst ha; exact ENNReal.ofReal_lt_top
  · have ha0 : (0 : ℝ≥0∞) < a := Fact.out
    have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha0.ne' ha
    have hinv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hlt_one : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith
    have hlt_real : a.toReal * (1 - 1 / ((n : ℝ) + 2)) < a.toReal := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hlt_one ha_pos
    calc
      ENNReal.ofReal (a.toReal * (1 - 1 / ((n : ℝ) + 2)))
          < ENNReal.ofReal a.toReal := (ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr hlt_real
      _ = a := ENNReal.ofReal_toReal ha

/-- `Complex.cofinalHardyExp a` is strictly increasing whenever `0 < a`. -/
theorem strictMono_cofinalHardyExp {a : ℝ≥0∞} [Fact (0 < a)] :
    StrictMono (cofinalHardyExp a) := by
  intro m n hmn
  have hmn_real : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
  rw [cofinalHardyExp_def, cofinalHardyExp_def]
  split_ifs with ha
  · linarith
  · have ha0 : (0 : ℝ≥0∞) < a := Fact.out
    have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha0.ne' ha
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hinv : 1 / ((n : ℝ) + 2) < 1 / ((m : ℝ) + 2) :=
      one_div_lt_one_div_of_lt hm_pos (by linarith)
    exact mul_lt_mul_of_pos_left (by linarith) ha_pos

/-- `Complex.cofinalHardyExp a` is cofinal in `{p : ℝ | ENNReal.ofReal p < a}` whenever
`0 < a`. -/
theorem exists_le_cofinalHardyExp {a : ℝ≥0∞} [Fact (0 < a)] {p : ℝ}
    (hp : ENNReal.ofReal p < a) : ∃ n : ℕ, p ≤ cofinalHardyExp a n := by
  by_cases ha : a = ⊤
  · obtain ⟨n, hn⟩ := exists_nat_ge p
    refine ⟨n, ?_⟩
    rw [cofinalHardyExp_def, ite_eq_left ha]; linarith
  · have ha0 : (0 : ℝ≥0∞) < a := Fact.out
    have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha0.ne' ha
    have hp_lt : p < a.toReal := by
      have hp' : ENNReal.ofReal p < ENNReal.ofReal a.toReal := by
        simpa only [ENNReal.ofReal_toReal ha] using hp
      exact (ENNReal.ofReal_lt_ofReal_iff ha_pos).mp hp'
    have hdiff : 0 < a.toReal - p := sub_pos.mpr hp_lt
    obtain ⟨n, hn⟩ := exists_nat_ge (a.toReal / (a.toReal - p))
    refine ⟨n, ?_⟩
    rw [cofinalHardyExp_def, ite_eq_right ha]
    have hn2 : a.toReal / (a.toReal - p) ≤ (n : ℝ) + 2 := hn.trans (by linarith)
    have hmul_le : a.toReal ≤ ((n : ℝ) + 2) * (a.toReal - p) := (div_le_iff₀ hdiff).mp hn2
    have hdiv : 1 / ((n : ℝ) + 2) ≤ (a.toReal - p) / a.toReal := by
      rw [div_le_div_iff₀ (by positivity) ha_pos]; linarith
    have hmul : a.toReal * (1 - (a.toReal - p) / a.toReal) ≤
        a.toReal * (1 - 1 / ((n : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) ha_pos.le
    have hid : a.toReal * (1 - (a.toReal - p) / a.toReal) = p := by
      field_simp [ha_pos.ne']; ring
    exact hid ▸ hmul

/-! ### Section 2: Carrier `HarmonicHardySpaceBelow` and Algebraic Structure -/

/-- The harmonic intersection Hardy space $\bigcap_{p < a} h^p(\mathbb{D})$ (`0 < a ≤ ∞`) of
real-valued harmonic functions on `Metric.ball (0 : ℂ) 1` (extended by `0` outside the disc)
satisfying `HarmonicHardySpace.SatisfiesBound p` for every `0 < p` with `ENNReal.ofReal p < a`. -/
structure HarmonicHardySpaceBelow (a : ℝ≥0∞) where
  /-- The underlying real-valued function on `ℂ`. -/
  toFun : ℂ → ℝ
  /-- Canonical normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ z, z ∉ Metric.ball (0 : ℂ) 1 → toFun z = 0
  /-- Harmonicity on `Metric.ball (0 : ℂ) 1`. -/
  harmonicOnNhd' : InnerProductSpace.HarmonicOnNhd toFun (Metric.ball (0 : ℂ) 1)
  /-- Uniform boundedness of radial $L^p$ means for every `0 < p` below `a`. -/
  hardyBound' : ∀ p : ℝ, 0 < p → ENNReal.ofReal p < a → HarmonicHardySpace.SatisfiesBound p toFun

namespace HarmonicHardySpaceBelow

section Core

variable {a : ℝ≥0∞}

private lemma radialPoint_mem_ball {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (θ : AddCircle (1 : ℝ)) :
    (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
    PolydiscHardyCore.norm_circleChar, mul_one]
  exact hr.2

/-- Function-like coercion evaluating `u : HarmonicHardySpaceBelow a` on `ℂ`. -/
instance instFunLike : FunLike (HarmonicHardySpaceBelow a) ℂ ℝ where
  coe := HarmonicHardySpaceBelow.toFun
  coe_injective u v h := by cases u; cases v; congr

/-- Every element of `HarmonicHardySpaceBelow a` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
theorem eq_zero_of_notMem (u : HarmonicHardySpaceBelow a) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) : u z = 0 :=
  u.eq_zero_of_notMem' z hz

/-- Two elements of `HarmonicHardySpaceBelow a` coincide iff they agree on
`Metric.ball (0 : ℂ) 1`. -/
@[ext]
theorem ext {u v : HarmonicHardySpaceBelow a}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, u z = v z) : u = v :=
  DFunLike.ext u v fun z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · exact h z hz
    · rw [u.eq_zero_of_notMem hz, v.eq_zero_of_notMem hz]

/-- Every element of `HarmonicHardySpaceBelow a` is harmonic on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicOnNhd (u : HarmonicHardySpaceBelow a) :
    InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1) :=
  u.harmonicOnNhd'

/-- Every element of `HarmonicHardySpaceBelow a` is harmonic at every point of
`Metric.ball (0 : ℂ) 1`. -/
theorem harmonicAt (u : HarmonicHardySpaceBelow a) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    InnerProductSpace.HarmonicAt u z :=
  u.harmonicOnNhd' z hz

/-- Every element of `HarmonicHardySpaceBelow a` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (u : HarmonicHardySpaceBelow a) :
    ContinuousOn u (Metric.ball (0 : ℂ) 1) :=
  u.harmonicOnNhd.continuousOn

/-- Every element of `HarmonicHardySpaceBelow a` satisfies `HarmonicHardySpace.SatisfiesBound p`
for every `0 < p` with `ENNReal.ofReal p < a`. -/
theorem hardyBound (u : HarmonicHardySpaceBelow a) {p : ℝ} (hp : 0 < p)
    (hpa : ENNReal.ofReal p < a) : HarmonicHardySpace.SatisfiesBound p u :=
  u.hardyBound' p hp hpa

/-- Construct an element of `HarmonicHardySpaceBelow a` from a harmonic function on
`Metric.ball (0 : ℂ) 1` satisfying `HarmonicHardySpace.SatisfiesBound p` for all `0 < p` below
`a`, cutting off to `0` outside the disc. -/
noncomputable def mkOfHarmonicOnNhd (u : ℂ → ℝ)
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hb : ∀ p : ℝ, 0 < p → ENNReal.ofReal p < a → HarmonicHardySpace.SatisfiesBound p u) :
    HarmonicHardySpaceBelow a where
  toFun := fun z ↦ by classical exact if z ∈ Metric.ball (0 : ℂ) 1 then u z else 0
  eq_zero_of_notMem' z hz := by classical simp [hz]
  harmonicOnNhd' := by
    classical
    intro z hz
    have hev : (fun w ↦ if w ∈ Metric.ball (0 : ℂ) 1 then u w else 0) =ᶠ[𝓝 z] u := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      simp [hw]
    exact (InnerProductSpace.harmonicAt_congr_nhds hev).mpr (hu z hz)
  hardyBound' := by
    classical
    intro p hp hpa
    rcases hb p hp hpa with ⟨M, hM⟩
    refine ⟨M, fun r hr ↦ ?_⟩
    have hcongr :
        harmonicRadialMean p (fun z ↦ if z ∈ Metric.ball (0 : ℂ) 1 then u z else 0) r =
          harmonicRadialMean p u r :=
      MeasureTheory.integral_congr_ae <| Eventually.of_forall fun θ ↦ by
        simp [radialPoint_mem_ball hr θ]
    rw [hcongr]
    exact hM r hr

@[simp]
theorem mkOfHarmonicOnNhd_apply_of_mem {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hb : ∀ p : ℝ, 0 < p → ENNReal.ofReal p < a → HarmonicHardySpace.SatisfiesBound p u)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (mkOfHarmonicOnNhd u hu hb : HarmonicHardySpaceBelow a) z = u z := by
  classical
  change (if z ∈ Metric.ball (0 : ℂ) 1 then u z else 0) = u z
  simp [hz]

@[simp]
theorem mkOfHarmonicOnNhd_apply_of_notMem {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hb : ∀ p : ℝ, 0 < p → ENNReal.ofReal p < a → HarmonicHardySpace.SatisfiesBound p u)
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    (mkOfHarmonicOnNhd u hu hb : HarmonicHardySpaceBelow a) z = 0 := by
  classical
  change (if z ∈ Metric.ball (0 : ℂ) 1 then u z else 0) = 0
  simp [hz]

/-- Zero element of `HarmonicHardySpaceBelow a`. -/
instance instZero : Zero (HarmonicHardySpaceBelow a) where
  zero :=
    { toFun := 0
      eq_zero_of_notMem' := fun _ _ ↦ rfl
      harmonicOnNhd' := InnerProductSpace.harmonicOnNhd_const 0
      hardyBound' := fun _ hp _ ↦ ⟨0, fun r _ ↦ (harmonicRadialMean_zero hp r).le⟩ }

@[simp] theorem zero_apply (z : ℂ) : (0 : HarmonicHardySpaceBelow a) z = 0 := rfl

/-- Pointwise negation on `HarmonicHardySpaceBelow a`. -/
instance instNeg : Neg (HarmonicHardySpaceBelow a) where
  neg u :=
    { toFun := fun z ↦ -u z
      eq_zero_of_notMem' := fun z hz ↦ by simp [u.eq_zero_of_notMem hz]
      harmonicOnNhd' := u.harmonicOnNhd.neg
      hardyBound' := fun p hp hpa ↦ by
        rcases u.hardyBound hp hpa with ⟨M, hM⟩
        exact ⟨M, fun r hr ↦ (harmonicRadialMean_neg p u r).trans_le (hM r hr)⟩ }

@[simp] theorem neg_apply (u : HarmonicHardySpaceBelow a) (z : ℂ) : (-u) z = -u z := rfl

/-- Pointwise addition on `HarmonicHardySpaceBelow a`. -/
instance instAdd : Add (HarmonicHardySpaceBelow a) where
  add u v :=
    { toFun := fun z ↦ u z + v z
      eq_zero_of_notMem' := fun z hz ↦ by simp [u.eq_zero_of_notMem hz, v.eq_zero_of_notMem hz]
      harmonicOnNhd' := u.harmonicOnNhd.add v.harmonicOnNhd
      hardyBound' := fun p hp hpa ↦ by
        rcases u.hardyBound hp hpa with ⟨Mu, hMu⟩
        rcases v.hardyBound hp hpa with ⟨Mv, hMv⟩
        refine ⟨max 1 ((2 : ℝ) ^ (p - 1)) * (Mu + Mv), fun r hr ↦ ?_⟩
        exact (harmonicRadialMean_add_le_general hp u.continuousOn v.continuousOn hr).trans
          (mul_le_mul_of_nonneg_left (add_le_add (hMu r hr) (hMv r hr)) (by positivity)) }

@[simp] theorem add_apply (u v : HarmonicHardySpaceBelow a) (z : ℂ) :
    (u + v) z = u z + v z := rfl

/-- Pointwise subtraction on `HarmonicHardySpaceBelow a`. -/
instance instSub : Sub (HarmonicHardySpaceBelow a) where
  sub u v := u + -v

@[simp] theorem sub_apply (u v : HarmonicHardySpaceBelow a) (z : ℂ) :
    (u - v) z = u z - v z := (sub_eq_add_neg (u z) (v z)).symm

/-- Pointwise real scalar multiplication on `HarmonicHardySpaceBelow a`. -/
instance instSMul : SMul ℝ (HarmonicHardySpaceBelow a) where
  smul c u :=
    { toFun := fun z ↦ c * u z
      eq_zero_of_notMem' := fun z hz ↦ by simp [u.eq_zero_of_notMem hz]
      harmonicOnNhd' := u.harmonicOnNhd.const_smul
      hardyBound' := fun p hp hpa ↦ by
        rcases u.hardyBound hp hpa with ⟨M, hM⟩
        refine ⟨|c| ^ p * M, fun r hr ↦ ?_⟩
        rw [harmonicRadialMean_smul]
        exact mul_le_mul_of_nonneg_left (hM r hr) (Real.rpow_nonneg (abs_nonneg c) p) }

@[simp] theorem smul_apply (c : ℝ) (u : HarmonicHardySpaceBelow a) (z : ℂ) :
    (c • u) z = c * u z := rfl

/-- Additive commutative group structure on `HarmonicHardySpaceBelow a`. -/
instance instAddCommGroup : AddCommGroup (HarmonicHardySpaceBelow a) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc u v w := ext fun z _ ↦ add_assoc (u z) (v z) (w z)
  zero_add u := ext fun z _ ↦ zero_add (u z)
  add_zero u := ext fun z _ ↦ add_zero (u z)
  neg_add_cancel u := ext fun z _ ↦ neg_add_cancel (u z)
  add_comm u v := ext fun z _ ↦ add_comm (u z) (v z)
  sub_eq_add_neg _ _ := rfl

/-- Real vector space structure on `HarmonicHardySpaceBelow a`. -/
instance instModule : Module ℝ (HarmonicHardySpaceBelow a) where
  one_smul u := ext fun z _ ↦ one_mul (u z)
  mul_smul a b u := ext fun z _ ↦ mul_assoc a b (u z)
  smul_zero a := ext fun _ _ ↦ mul_zero a
  smul_add a u v := ext fun z _ ↦ mul_add a (u z) (v z)
  add_smul a b u := ext fun z _ ↦ add_mul a b (u z)
  zero_smul u := ext fun z _ ↦ zero_mul (u z)

/-- Canonical inclusion of `u : HarmonicHardySpaceBelow a` into `HarmonicHardySpace p` for any
`0 < p` with `ENNReal.ofReal p < a`. -/
def toHarmonicHardy (u : HarmonicHardySpaceBelow a) (p : ℝ) [Fact (0 < p)]
    (hpa : ENNReal.ofReal p < a) : HarmonicHardySpace p where
  toFun := u
  eq_zero_of_notMem' := u.eq_zero_of_notMem'
  harmonicOnNhd' := u.harmonicOnNhd'
  hardyBound' := u.hardyBound' p Fact.out hpa

@[simp] theorem toHarmonicHardy_apply (u : HarmonicHardySpaceBelow a) (p : ℝ) [Fact (0 < p)]
    (hpa : ENNReal.ofReal p < a) (z : ℂ) : u.toHarmonicHardy p hpa z = u z := rfl

@[simp] theorem toHarmonicHardy_zero (p : ℝ) [Fact (0 < p)] (hpa : ENNReal.ofReal p < a) :
    (0 : HarmonicHardySpaceBelow a).toHarmonicHardy p hpa = 0 :=
  HarmonicHardySpace.ext fun _ _ ↦ rfl

/-- Additivity of `toHarmonicHardy`. -/
theorem toHarmonicHardy_add (u v : HarmonicHardySpaceBelow a) (p : ℝ) [Fact (0 < p)]
    (hpa : ENNReal.ofReal p < a) :
    (u + v).toHarmonicHardy p hpa = u.toHarmonicHardy p hpa + v.toHarmonicHardy p hpa :=
  HarmonicHardySpace.ext fun _ _ ↦ rfl

/-- Negation preservation of `toHarmonicHardy`. -/
theorem toHarmonicHardy_neg (u : HarmonicHardySpaceBelow a) (p : ℝ) [Fact (0 < p)]
    (hpa : ENNReal.ofReal p < a) :
    (-u).toHarmonicHardy p hpa = -(u.toHarmonicHardy p hpa) :=
  HarmonicHardySpace.ext fun _ _ ↦ rfl

/-- Subtraction preservation of `toHarmonicHardy`. -/
theorem toHarmonicHardy_sub (u v : HarmonicHardySpaceBelow a) (p : ℝ) [Fact (0 < p)]
    (hpa : ENNReal.ofReal p < a) :
    (u - v).toHarmonicHardy p hpa = u.toHarmonicHardy p hpa - v.toHarmonicHardy p hpa :=
  HarmonicHardySpace.ext fun _ _ ↦ rfl

/-- Scalar homogeneity of `toHarmonicHardy`. -/
theorem toHarmonicHardy_smul (c : ℝ) (u : HarmonicHardySpaceBelow a) (p : ℝ) [Fact (0 < p)]
    (hpa : ENNReal.ofReal p < a) :
    (c • u).toHarmonicHardy p hpa = c • u.toHarmonicHardy p hpa :=
  HarmonicHardySpace.ext fun _ _ ↦ rfl

/-- Injectivity of `toHarmonicHardy` into `HarmonicHardySpace p`. -/
theorem toHarmonicHardy_injective (p : ℝ) [Fact (0 < p)] (hpa : ENNReal.ofReal p < a) :
    Function.Injective (fun u : HarmonicHardySpaceBelow a ↦ u.toHarmonicHardy p hpa) :=
  fun _ _ h ↦ ext fun z _ ↦ by simpa only [toHarmonicHardy_apply] using DFunLike.congr_fun h z

/-- Constant harmonic function equal to `c` on `Metric.ball (0 : ℂ) 1` and `0` outside, bundled
in `HarmonicHardySpaceBelow a`. -/
noncomputable def constFun (c : ℝ) : HarmonicHardySpaceBelow a :=
  mkOfHarmonicOnNhd (fun _ ↦ c) (InnerProductSpace.harmonicOnNhd_const c) fun p _ _ ↦
    ⟨|c| ^ p, fun r _ ↦ by simp [harmonicRadialMean_def, MeasureTheory.probReal_univ]⟩

@[simp] theorem constFun_apply_of_mem (c : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (constFun c : HarmonicHardySpaceBelow a) z = c :=
  mkOfHarmonicOnNhd_apply_of_mem _ _ hz

@[simp] theorem constFun_apply_of_notMem (c : ℝ) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    (constFun c : HarmonicHardySpaceBelow a) z = 0 :=
  mkOfHarmonicOnNhd_apply_of_notMem _ _ hz

/-- `HarmonicHardySpaceBelow a` is nontrivial for every `a : ℝ≥0∞` (witnessed by
`constFun 1 ≠ 0`). -/
instance nontrivial (a : ℝ≥0∞) : Nontrivial (HarmonicHardySpaceBelow a) :=
  ⟨⟨constFun 1, 0, fun h ↦ by
    have h0 := congrArg (fun u : HarmonicHardySpaceBelow a ↦ u 0) h
    simp [mem_ball_self zero_lt_one] at h0⟩⟩

/-- The normalized harmonic conjugate `u.conj : ℂ → ℝ` (`u.conj 0 = 0`, `0` outside
`Metric.ball (0 : ℂ) 1`) of an element `u : HarmonicHardySpaceBelow a`. -/
noncomputable def conj (u : HarmonicHardySpaceBelow a) : ℂ → ℝ := harmonicConjugate u

/-- Definitional expansion of `HarmonicHardySpaceBelow.conj`. -/
theorem conj_def (u : HarmonicHardySpaceBelow a) : u.conj = harmonicConjugate u := rfl

@[simp] theorem conj_zero_at_zero (u : HarmonicHardySpaceBelow a) : u.conj 0 = 0 :=
  harmonicConjugate_zero_at_zero u

@[simp] theorem conj_eq_zero_of_notMem (u : HarmonicHardySpaceBelow a) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) : u.conj z = 0 :=
  harmonicConjugate_eq_zero_of_notMem u hz

/-- For every `u : HarmonicHardySpaceBelow a`, `u.conj` is harmonic on
`Metric.ball (0 : ℂ) 1`. -/
theorem harmonicOnNhd_conj (u : HarmonicHardySpaceBelow a) :
    InnerProductSpace.HarmonicOnNhd u.conj (Metric.ball (0 : ℂ) 1) :=
  harmonicOnNhd_harmonicConjugate u.harmonicOnNhd

@[simp] theorem conj_zero (z : ℂ) : (0 : HarmonicHardySpaceBelow a).conj z = 0 := by
  have h0 : ((0 : HarmonicHardySpaceBelow a) : ℂ → ℝ) = 0 := rfl
  rw [conj_def, h0]
  simpa only [zero_smul, zero_mul] using harmonicConjugate_smul 0 (0 : ℂ → ℝ) z

@[simp] theorem conj_add (u v : HarmonicHardySpaceBelow a) (z : ℂ) :
    (u + v).conj z = u.conj z + v.conj z :=
  harmonicConjugate_add u.harmonicOnNhd v.harmonicOnNhd z

@[simp] theorem conj_neg (u : HarmonicHardySpaceBelow a) (z : ℂ) : (-u).conj z = -u.conj z :=
  harmonicConjugate_neg u z

@[simp] theorem conj_sub (u v : HarmonicHardySpaceBelow a) (z : ℂ) :
    (u - v).conj z = u.conj z - v.conj z :=
  harmonicConjugate_sub u.harmonicOnNhd v.harmonicOnNhd z

@[simp] theorem conj_smul (c : ℝ) (u : HarmonicHardySpaceBelow a) (z : ℂ) :
    (c • u).conj z = c * u.conj z :=
  harmonicConjugate_smul c u z

end Core

/-! ### Section 3: Levelwise Distance, Cofinal F-Metric, Completeness, and TVS Structure -/

section LevelDist

/-- Levelwise F-metric distance between `u, v : HarmonicHardySpaceBelow a` in `HarmonicHardySpace p`
when `0 < p` and `ENNReal.ofReal p < a` (and `0` otherwise). -/
noncomputable def levelDist (a : ℝ≥0∞) (p : ℝ)
    (u v : HarmonicHardySpaceBelow a) : ℝ := by
  classical
  exact if hp : 0 < p ∧ ENNReal.ofReal p < a then
    let _ : Fact (0 < p) := ⟨hp.1⟩
    dist (u.toHarmonicHardy p hp.2) (v.toHarmonicHardy p hp.2)
  else 0

/-- Definitional expansion of `HarmonicHardySpaceBelow.levelDist`. -/
theorem levelDist_def (a : ℝ≥0∞) (p : ℝ) (u v : HarmonicHardySpaceBelow a) :
    levelDist a p u v = by
      classical
      exact if hp : 0 < p ∧ ENNReal.ofReal p < a then
        let _ : Fact (0 < p) := ⟨hp.1⟩
        dist (u.toHarmonicHardy p hp.2) (v.toHarmonicHardy p hp.2)
      else 0 := rfl

variable {a : ℝ≥0∞}

/-- Identification of `levelDist a p u v` with `dist` in `HarmonicHardySpace p` for
`0 < p` and `ENNReal.ofReal p < a`. -/
theorem levelDist_eq {p : ℝ} [Fact (0 < p)] (hpa : ENNReal.ofReal p < a)
    (u v : HarmonicHardySpaceBelow a) :
    levelDist a p u v = dist (u.toHarmonicHardy p hpa) (v.toHarmonicHardy p hpa) := by
  classical
  rw [levelDist_def, dite_eq_left ⟨Fact.out, hpa⟩]

/-- Nonnegativity of `levelDist`. -/
theorem levelDist_nonneg (p : ℝ) (u v : HarmonicHardySpaceBelow a) :
    0 ≤ levelDist a p u v := by
  classical
  rw [levelDist_def]; split_ifs with hp
  · let _ : Fact (0 < p) := ⟨hp.1⟩; exact dist_nonneg
  · exact le_rfl

/-- Reflexivity of `levelDist`. -/
@[simp] theorem levelDist_self (p : ℝ) (u : HarmonicHardySpaceBelow a) :
    levelDist a p u u = 0 := by
  classical
  rw [levelDist_def]; split_ifs with hp
  · let _ : Fact (0 < p) := ⟨hp.1⟩; exact dist_self _
  · rfl

/-- Symmetry of `levelDist`. -/
theorem levelDist_comm (p : ℝ) (u v : HarmonicHardySpaceBelow a) :
    levelDist a p u v = levelDist a p v u := by
  classical
  rw [levelDist_def, levelDist_def]; split_ifs with hp
  · let _ : Fact (0 < p) := ⟨hp.1⟩; exact dist_comm _ _
  · rfl

/-- Triangle inequality for `levelDist`. -/
theorem levelDist_triangle (p : ℝ) (u v w : HarmonicHardySpaceBelow a) :
    levelDist a p u w ≤ levelDist a p u v + levelDist a p v w := by
  classical
  rw [levelDist_def, levelDist_def, levelDist_def]; split_ifs with hp
  · let _ : Fact (0 < p) := ⟨hp.1⟩; exact dist_triangle _ _ _
  · linarith

/-- Translation invariance of `levelDist`. -/
theorem levelDist_add_right (p : ℝ) (u v w : HarmonicHardySpaceBelow a) :
    levelDist a p (u + w) (v + w) = levelDist a p u v := by
  classical
  rw [levelDist_def, levelDist_def]; split_ifs with hp
  · let _ : Fact (0 < p) := ⟨hp.1⟩
    simp only [toHarmonicHardy_add]
    have hsub : (u.toHarmonicHardy p hp.2 + w.toHarmonicHardy p hp.2) -
        (v.toHarmonicHardy p hp.2 + w.toHarmonicHardy p hp.2) =
        u.toHarmonicHardy p hp.2 - v.toHarmonicHardy p hp.2 := by abel
    simp only [HarmonicHardySpace.dist_def, hsub]
  · rfl

/-- Point separation at any single exponent `0 < p` with `ENNReal.ofReal p < a`. -/
theorem levelDist_eq_zero_iff {p : ℝ} (hp : 0 < p) (hpa : ENNReal.ofReal p < a)
    {u v : HarmonicHardySpaceBelow a} :
    levelDist a p u v = 0 ↔ u = v := by
  let _ : Fact (0 < p) := ⟨hp⟩
  rw [levelDist_eq hpa u v, dist_eq_zero]
  exact ⟨fun h ↦ toHarmonicHardy_injective p hpa h, fun h ↦ by rw [h]⟩

/-- Uniform monotonicity across levels: for `0 < p ≤ q` with `ENNReal.ofReal q < a` and `ε > 0`,
there exists `δ > 0` such that `levelDist a q u v < δ` implies `levelDist a p u v < ε`. -/
theorem levelDist_mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hqa : ENNReal.ofReal q < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u v : HarmonicHardySpaceBelow a,
      levelDist a q u v < δ → levelDist a p u v < ε := by
  have hq : 0 < q := hp.trans_le hpq
  have hpa : ENNReal.ofReal p < a := (ENNReal.ofReal_le_ofReal hpq).trans_lt hqa
  let _ : Fact (0 < p) := ⟨hp⟩
  let _ : Fact (0 < q) := ⟨hq⟩
  have hnorm : ∀ u v : HarmonicHardySpaceBelow a,
      ‖u.toHarmonicHardy p hpa - v.toHarmonicHardy p hpa‖ ≤
        ‖u.toHarmonicHardy q hqa - v.toHarmonicHardy q hqa‖ := fun u v ↦ by
    have heq : u.toHarmonicHardy p hpa - v.toHarmonicHardy p hpa =
        HarmonicHardySpace.toSmaller hpq (u.toHarmonicHardy q hqa - v.toHarmonicHardy q hqa) :=
      HarmonicHardySpace.ext fun z hz ↦ by
        simp [HarmonicHardySpace.toSmaller_apply_of_mem hpq _ hz]
    rw [heq]
    exact HarmonicHardySpace.norm_toSmaller_le hpq _
  rcases lt_or_ge q 1 with hq1 | hq1
  · have hp1 : p < 1 := hpq.trans_lt hq1
    refine ⟨ε ^ (q / p), Real.rpow_pos_of_pos hε (q / p), fun u v huv ↦ ?_⟩
    rw [levelDist_eq hqa, HarmonicHardySpace.dist_eq_rpow hq1] at huv
    rw [levelDist_eq hpa, HarmonicHardySpace.dist_eq_rpow hp1]
    have h1 : ‖u.toHarmonicHardy p hpa - v.toHarmonicHardy p hpa‖ ^ p ≤
        ‖u.toHarmonicHardy q hqa - v.toHarmonicHardy q hqa‖ ^ p :=
      Real.rpow_le_rpow (HarmonicHardySpace.norm_nonneg _) (hnorm u v) hp.le
    have h2 : ‖u.toHarmonicHardy q hqa - v.toHarmonicHardy q hqa‖ ^ p < ε := by
      have hpow := Real.rpow_lt_rpow
        (Real.rpow_nonneg
          (HarmonicHardySpace.norm_nonneg (u.toHarmonicHardy q hqa - v.toHarmonicHardy q hqa)) q)
        huv (div_pos hp hq)
      have hexp : (q / p) * (p / q) = 1 := by field_simp [hp.ne', hq.ne']
      rwa [← Real.rpow_mul (HarmonicHardySpace.norm_nonneg _), ← Real.rpow_mul hε.le,
        mul_div_cancel₀ p hq.ne', hexp, Real.rpow_one] at hpow
    exact h1.trans_lt h2
  · rcases lt_or_ge p 1 with hp1 | hp1
    · refine ⟨ε ^ (1 / p), Real.rpow_pos_of_pos hε (1 / p), fun u v huv ↦ ?_⟩
      rw [levelDist_eq hqa, HarmonicHardySpace.dist_eq_norm hq1] at huv
      rw [levelDist_eq hpa, HarmonicHardySpace.dist_eq_rpow hp1]
      have h1 : ‖u.toHarmonicHardy p hpa - v.toHarmonicHardy p hpa‖ ^ p ≤
          ‖u.toHarmonicHardy q hqa - v.toHarmonicHardy q hqa‖ ^ p :=
        Real.rpow_le_rpow (HarmonicHardySpace.norm_nonneg _) (hnorm u v) hp.le
      have h2 : ‖u.toHarmonicHardy q hqa - v.toHarmonicHardy q hqa‖ ^ p < ε := by
        have hpow := Real.rpow_lt_rpow (HarmonicHardySpace.norm_nonneg _) huv hp
        rwa [← Real.rpow_mul hε.le, one_div_mul_cancel hp.ne', Real.rpow_one] at hpow
      exact h1.trans_lt h2
    · refine ⟨ε, hε, fun u v huv ↦ ?_⟩
      rw [levelDist_eq hqa, HarmonicHardySpace.dist_eq_norm hq1] at huv
      rw [levelDist_eq hpa, HarmonicHardySpace.dist_eq_norm hp1]
      exact (hnorm u v).trans_lt huv

end LevelDist

section MetricAndTVS

variable {a : ℝ≥0∞} [Fact (0 < a)]

/-- Canonical translation-invariant Fréchet--Urysohn metric on `HarmonicHardySpaceBelow a`
built via `Metric.countableSumMetricSpace` along `Complex.cofinalHardyExp a`. -/
noncomputable instance instMetricSpace : MetricSpace (HarmonicHardySpaceBelow a) :=
  Metric.countableSumMetricSpace (fun n ↦ levelDist a (cofinalHardyExp a n))
    (fun _ ↦ levelDist_nonneg _) (fun _ ↦ levelDist_self _)
    (fun _ ↦ levelDist_comm _) (fun _ ↦ levelDist_triangle _)
    (fun _ _ h ↦ (levelDist_eq_zero_iff (cofinalHardyExp_pos 0)
      (ofReal_cofinalHardyExp_lt 0)).mp (h 0))

/-- Definitional expansion of `dist` on `HarmonicHardySpaceBelow a`. -/
theorem dist_def (u v : HarmonicHardySpaceBelow a) :
    dist u v = Metric.countableSumDist (fun n ↦ levelDist a (cofinalHardyExp a n)) u v := rfl

/-- Filter convergence in `HarmonicHardySpaceBelow a` is equivalent to convergence in
`HarmonicHardySpace p` for every `0 < p` with `ENNReal.ofReal p < a`. -/
theorem tendsto_iff_forall_tendsto_toHarmonicHardy {ι : Type*} {l : Filter ι}
    {U : ι → HarmonicHardySpaceBelow a} {u : HarmonicHardySpaceBelow a} :
    Tendsto U l (𝓝 u) ↔
      ∀ (p : ℝ) [Fact (0 < p)] (hpa : ENNReal.ofReal p < a),
        Tendsto (fun i ↦ (U i).toHarmonicHardy p hpa) l (𝓝 (u.toHarmonicHardy p hpa)) := by
  have hcof : Tendsto U l (𝓝 u) ↔
      ∀ n : ℕ, Tendsto (fun i ↦ levelDist a (cofinalHardyExp a n) (U i) u) l (𝓝 0) :=
    Metric.tendsto_countableSumMetric_iff (fun n ↦ levelDist a (cofinalHardyExp a n))
      (fun _ ↦ levelDist_nonneg _) (fun _ ↦ levelDist_self _)
      (fun _ ↦ levelDist_comm _) (fun _ ↦ levelDist_triangle _)
      (fun _ _ h ↦ (levelDist_eq_zero_iff (cofinalHardyExp_pos 0)
        (ofReal_cofinalHardyExp_lt 0)).mp (h 0))
  rw [hcof]
  constructor
  · intro h p _ hpa
    obtain ⟨n, hpn⟩ := exists_le_cofinalHardyExp hpa
    rw [tendsto_iff_dist_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hstep⟩ := levelDist_mono (Fact.out : 0 < p) hpn
      (ofReal_cofinalHardyExp_lt n) hε
    filter_upwards [(Metric.tendsto_nhds.mp (h n)) δ hδ] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (levelDist_nonneg _ _ _)] at hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, ← levelDist_eq hpa]
    exact hstep (U i) u hi
  · intro h n
    let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
    have ht := tendsto_iff_dist_tendsto_zero.mp
      (h (cofinalHardyExp a n) (ofReal_cofinalHardyExp_lt n))
    refine ht.congr fun i ↦ ?_
    exact (levelDist_eq (ofReal_cofinalHardyExp_lt n) (U i) u).symm

/-- Any strictly increasing cofinal sequence `q : ℕ → ℝ` in `(0, a)` induces the exact same
`UniformSpace` structure on `HarmonicHardySpaceBelow a` via `Metric.countableSumMetricSpace`. -/
theorem uniformSpace_eq_of_strictMono {q : ℕ → ℝ} (hq_mono : StrictMono q) (hq0 : 0 < q 0)
    (hq_lt : ∀ n : ℕ, ENNReal.ofReal (q n) < a)
    (hq_cof : ∀ p : ℝ, ENNReal.ofReal p < a → ∃ n : ℕ, p ≤ q n) :
    (Metric.countableSumMetricSpace (fun n ↦ levelDist a (q n))
      (fun _ ↦ levelDist_nonneg _) (fun _ ↦ levelDist_self _)
      (fun _ ↦ levelDist_comm _) (fun _ ↦ levelDist_triangle _)
      (fun _ _ h ↦ (levelDist_eq_zero_iff hq0 (hq_lt 0)).mp (h 0))).toUniformSpace =
    instMetricSpace.toUniformSpace := by
  exact Metric.countableSumMetricSpace_uniformSpace_eq_of_cofinal
    (fun (r : {p : ℝ // 0 < p ∧ ENNReal.ofReal p < a}) ↦ levelDist a r.val)
    (fun r ↦ levelDist_nonneg r.val) (fun r ↦ levelDist_self r.val)
    (fun r ↦ levelDist_comm r.val) (fun r ↦ levelDist_triangle r.val)
    (fun {r s} hrs ε hε ↦ levelDist_mono r.property.1 hrs s.property.2 hε)
    (p := fun n ↦ ⟨q n, hq0.trans_le (hq_mono.monotone (Nat.zero_le n)), hq_lt n⟩)
    (q := fun n ↦ ⟨cofinalHardyExp a n, cofinalHardyExp_pos n, ofReal_cofinalHardyExp_lt n⟩)
    (fun r ↦ hq_cof r.val r.property.2) (fun r ↦ exists_le_cofinalHardyExp r.property.2)
    (fun _ _ h ↦ (levelDist_eq_zero_iff hq0 (hq_lt 0)).mp (h 0))
    (fun _ _ h ↦ (levelDist_eq_zero_iff (cofinalHardyExp_pos 0)
      (ofReal_cofinalHardyExp_lt 0)).mp (h 0))

/-- Any strictly increasing cofinal sequence `q : ℕ → ℝ` in `(0, a)` induces the exact same
`TopologicalSpace` structure on `HarmonicHardySpaceBelow a` via `Metric.countableSumMetricSpace`. -/
theorem topologicalSpace_eq_of_strictMono {q : ℕ → ℝ} (hq_mono : StrictMono q) (hq0 : 0 < q 0)
    (hq_lt : ∀ n : ℕ, ENNReal.ofReal (q n) < a)
    (hq_cof : ∀ p : ℝ, ENNReal.ofReal p < a → ∃ n : ℕ, p ≤ q n) :
    (Metric.countableSumMetricSpace (fun n ↦ levelDist a (q n))
      (fun _ ↦ levelDist_nonneg _) (fun _ ↦ levelDist_self _)
      (fun _ ↦ levelDist_comm _) (fun _ ↦ levelDist_triangle _)
      (fun _ _ h ↦ (levelDist_eq_zero_iff hq0
        (hq_lt 0)).mp (h 0))).toUniformSpace.toTopologicalSpace =
    instMetricSpace.toUniformSpace.toTopologicalSpace :=
  congrArg (fun u : UniformSpace (HarmonicHardySpaceBelow a) ↦ u.toTopologicalSpace)
    (uniformSpace_eq_of_strictMono hq_mono hq0 hq_lt hq_cof)

/-- `HarmonicHardySpaceBelow a` is a complete metric space for every `0 < a ≤ ∞`. -/
instance instCompleteSpace : CompleteSpace (HarmonicHardySpaceBelow a) := by
  refine Metric.completeSpace_countableSumMetric (fun n ↦ levelDist a (cofinalHardyExp a n))
    (fun _ ↦ levelDist_nonneg _) (fun _ ↦ levelDist_self _)
    (fun _ ↦ levelDist_comm _) (fun _ ↦ levelDist_triangle _)
    (fun _ _ h ↦ (levelDist_eq_zero_iff (cofinalHardyExp_pos 0)
      (ofReal_cofinalHardyExp_lt 0)).mp (h 0))
    fun u hu ↦ ?_
  have hlim : ∀ n : ℕ, ∃ v : HarmonicHardySpace (cofinalHardyExp a n),
      let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
      Tendsto (fun i ↦ (u i).toHarmonicHardy (cofinalHardyExp a n)
        (ofReal_cofinalHardyExp_lt n)) atTop (𝓝 v) := fun n ↦ by
    let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := hu n ε hε
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    rw [← levelDist_eq (ofReal_cofinalHardyExp_lt n) (u i) (u j)]
    exact hN i hi j hj
  choose v hv using hlim
  have hv_eq_on : ∀ n : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1, v n z = v 0 z := fun n z hz ↦ by
    let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
    let _ : Fact (0 < cofinalHardyExp a 0) := ⟨cofinalHardyExp_pos 0⟩
    have hloc_n := (HarmonicHardySpace.tendstoLocallyUniformlyOn_of_tendsto (hv n)).tendsto_at hz
    have hloc_0 := (HarmonicHardySpace.tendstoLocallyUniformlyOn_of_tendsto (hv 0)).tendsto_at hz
    exact tendsto_nhds_unique hloc_n hloc_0
  have hv_eq : ∀ n : ℕ, ∀ z : ℂ, v n z = v 0 z := fun n z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · exact hv_eq_on n z hz
    · rw [(v n).eq_zero_of_notMem hz, (v 0).eq_zero_of_notMem hz]
  let v_lim : HarmonicHardySpaceBelow a :=
    { toFun := v 0
      eq_zero_of_notMem' := (v 0).eq_zero_of_notMem'
      harmonicOnNhd' := (v 0).harmonicOnNhd'
      hardyBound' := fun p hp hpa ↦ by
        obtain ⟨n, hpn⟩ := exists_le_cofinalHardyExp hpa
        let _ : Fact (0 < p) := ⟨hp⟩
        let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
        let w : HarmonicHardySpace p := HarmonicHardySpace.toSmaller hpn (v n)
        have hfun : (v 0 : ℂ → ℝ) = w := funext fun z ↦ by
          rw [HarmonicHardySpace.toSmaller_apply, hv_eq n z]
        rw [hfun]
        exact w.hardyBound }
  refine ⟨v_lim, fun n ↦ ?_⟩
  let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
  have hvn_eq : v_lim.toHarmonicHardy (cofinalHardyExp a n) (ofReal_cofinalHardyExp_lt n) = v n :=
    HarmonicHardySpace.ext fun z hz ↦ (hv_eq_on n z hz).symm
  have hdist := tendsto_iff_dist_tendsto_zero.mp (hv n)
  refine hdist.congr fun i ↦ ?_
  rw [levelDist_eq (ofReal_cofinalHardyExp_lt n) (u i) v_lim, hvn_eq]

/-- Addition on `HarmonicHardySpaceBelow a` is jointly continuous. -/
instance instContinuousAdd : ContinuousAdd (HarmonicHardySpaceBelow a) :=
  Metric.continuousAdd_countableSumMetric (fun n ↦ levelDist a (cofinalHardyExp a n))
    (fun _ ↦ levelDist_nonneg _) (fun _ ↦ levelDist_self _)
    (fun _ ↦ levelDist_comm _) (fun _ ↦ levelDist_triangle _)
    (fun _ _ h ↦ (levelDist_eq_zero_iff (cofinalHardyExp_pos 0)
      (ofReal_cofinalHardyExp_lt 0)).mp (h 0))
    (fun _ ↦ levelDist_add_right _)

/-- `HarmonicHardySpaceBelow a` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (HarmonicHardySpaceBelow a) :=
  Metric.isTopologicalAddGroup_countableSumMetric (fun n ↦ levelDist a (cofinalHardyExp a n))
    (fun _ ↦ levelDist_nonneg _) (fun _ ↦ levelDist_self _)
    (fun _ ↦ levelDist_comm _) (fun _ ↦ levelDist_triangle _)
    (fun _ _ h ↦ (levelDist_eq_zero_iff (cofinalHardyExp_pos 0)
      (ofReal_cofinalHardyExp_lt 0)).mp (h 0))
    (fun _ ↦ levelDist_add_right _)

private lemma levelDist_smul_zero_nhds (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∃ k : ℕ, ∃ δ > 0,
      ∀ (c : ℝ) (x : HarmonicHardySpaceBelow a),
        ‖c‖ < r → levelDist a (cofinalHardyExp a k) x 0 < δ →
          levelDist a (cofinalHardyExp a n) (c • x) 0 < ε := by
  let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
  have hcont : ContinuousAt
      (fun q : ℝ × HarmonicHardySpace (cofinalHardyExp a n) ↦ q.1 • q.2) (0, 0) :=
    continuous_smul.continuousAt
  rw [ContinuousAt, Metric.tendsto_nhds] at hcont
  have hmem := hcont ε hε
  rw [nhds_prod_eq] at hmem
  obtain ⟨s, hs, t, ht, hstep⟩ := Filter.eventually_prod_iff.mp hmem
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (hs : {c : ℝ | s c} ∈ 𝓝 (0 : ℝ))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
    (ht : {y : HarmonicHardySpace (cofinalHardyExp a n) | t y} ∈
      𝓝 (0 : HarmonicHardySpace (cofinalHardyExp a n)))
  refine ⟨r, hr, n, δ, hδ, fun c x hc hx ↦ ?_⟩
  rw [levelDist_eq (ofReal_cofinalHardyExp_lt n), toHarmonicHardy_smul, toHarmonicHardy_zero]
  have hc_mem : s c := hrsub (by simpa only [Metric.mem_ball, dist_zero_right] using hc)
  have hx_mem : t (x.toHarmonicHardy (cofinalHardyExp a n) (ofReal_cofinalHardyExp_lt n)) :=
    hδsub (by
      rw [Metric.mem_ball]
      simpa only [levelDist_eq (ofReal_cofinalHardyExp_lt n), toHarmonicHardy_zero] using hx)
  simpa only [zero_smul] using hstep hc_mem hx_mem

private lemma levelDist_smul_left (n : ℕ) (x : HarmonicHardySpaceBelow a) :
    Tendsto (fun c : ℝ ↦ levelDist a (cofinalHardyExp a n) (c • x) 0) (𝓝 0) (𝓝 0) := by
  let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
  have hcont : Continuous
      (fun c : ℝ ↦ c • x.toHarmonicHardy (cofinalHardyExp a n) (ofReal_cofinalHardyExp_lt n)) :=
    continuous_smul.comp (continuous_id.prodMk continuous_const)
  have ht : Tendsto
      (fun c : ℝ ↦ c • x.toHarmonicHardy (cofinalHardyExp a n) (ofReal_cofinalHardyExp_lt n))
      (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using hcont.tendsto (0 : ℝ)
  refine (tendsto_iff_dist_tendsto_zero.mp ht).congr fun c ↦ ?_
  rw [levelDist_eq (ofReal_cofinalHardyExp_lt n), toHarmonicHardy_smul, toHarmonicHardy_zero]

private lemma levelDist_smul_right (c : ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∃ δ > 0, ∀ x : HarmonicHardySpaceBelow a,
      levelDist a (cofinalHardyExp a k) x 0 < δ →
        levelDist a (cofinalHardyExp a n) (c • x) 0 < ε := by
  let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
  have hcont : ContinuousAt
      (fun y : HarmonicHardySpace (cofinalHardyExp a n) ↦ c • y) 0 :=
    (continuous_smul.comp (continuous_const.prodMk continuous_id)).continuousAt
  rw [ContinuousAt, Metric.tendsto_nhds_nhds] at hcont
  obtain ⟨δ, hδ, hstep⟩ := hcont ε hε
  refine ⟨n, δ, hδ, fun x hx ↦ ?_⟩
  rw [levelDist_eq (ofReal_cofinalHardyExp_lt n), toHarmonicHardy_smul, toHarmonicHardy_zero]
  have hx' :
      dist (x.toHarmonicHardy (cofinalHardyExp a n) (ofReal_cofinalHardyExp_lt n)) 0 < δ := by
    simpa only [levelDist_eq (ofReal_cofinalHardyExp_lt n), toHarmonicHardy_zero] using hx
  simpa only [smul_zero] using hstep hx'

/-- Real scalar multiplication on `HarmonicHardySpaceBelow a` is jointly continuous. -/
instance instContinuousSMul : ContinuousSMul ℝ (HarmonicHardySpaceBelow a) :=
  Metric.continuousSMul_countableSumMetric
    (fun n ↦ levelDist a (cofinalHardyExp a n))
    (fun _ ↦ levelDist_nonneg _) (fun _ ↦ levelDist_self _)
    (fun _ ↦ levelDist_comm _) (fun _ ↦ levelDist_triangle _)
    (fun _ _ h ↦ (levelDist_eq_zero_iff (cofinalHardyExp_pos 0)
      (ofReal_cofinalHardyExp_lt 0)).mp (h 0))
    (fun _ ↦ levelDist_add_right _)
    (fun n _ hε ↦ levelDist_smul_zero_nhds n hε)
    (fun n x ↦ levelDist_smul_left n x)
    (fun c n _ hε ↦ levelDist_smul_right c n hε)

/-- `HarmonicHardySpaceBelow a` is a Hausdorff topological space. -/
instance instT2Space : T2Space (HarmonicHardySpaceBelow a) := inferInstance

end MetricAndTVS

/-- `HarmonicHardySpaceBelow a` is a Baire space for every `0 < a ≤ ∞`. -/
theorem baireSpace (a : ℝ≥0∞) [Fact (0 < a)] : BaireSpace (HarmonicHardySpaceBelow a) :=
  inferInstance

/-! ### Section 4: Embeddings, Locally Uniform Convergence, and Harmonic Conjugation -/

section EmbeddingsAndConjugate

private lemma of_le_ofReal_lt {a : ℝ≥0∞} {p q : ℝ} (hp : 0 < p) (hap : a ≤ ENNReal.ofReal p)
    (hqa : ENNReal.ofReal q < a) : q ≤ p :=
  ((ENNReal.ofReal_lt_ofReal_iff hp).mp (lt_of_lt_of_le hqa hap)).le

variable {a : ℝ≥0∞} [Fact (0 < a)]

/-- Continuous `ℝ`-linear inclusion `HarmonicHardySpaceBelow a →L[ℝ] HarmonicHardySpace p` for
every `0 < p` with `ENNReal.ofReal p < a`. -/
noncomputable def toHarmonicHardyCLM (p : ℝ) [Fact (0 < p)] (hpa : ENNReal.ofReal p < a) :
    HarmonicHardySpaceBelow a →L[ℝ] HarmonicHardySpace p :=
  ContinuousLinearMap.mk
    { toFun := fun u ↦ u.toHarmonicHardy p hpa
      map_add' := fun u v ↦ toHarmonicHardy_add u v p hpa
      map_smul' := fun c u ↦ toHarmonicHardy_smul c u p hpa }
    (continuous_iff_continuousAt.mpr fun _ ↦
      (tendsto_iff_forall_tendsto_toHarmonicHardy.mp tendsto_id) p hpa)

@[simp]
theorem toHarmonicHardyCLM_apply (p : ℝ) [Fact (0 < p)] (hpa : ENNReal.ofReal p < a)
    (u : HarmonicHardySpaceBelow a) :
    toHarmonicHardyCLM p hpa u = u.toHarmonicHardy p hpa := rfl

/-- Continuous `ℝ`-linear inclusion `HarmonicHardySpace p →L[ℝ] HarmonicHardySpaceBelow a` whenever
`0 < p` and `a ≤ ENNReal.ofReal p`. -/
noncomputable def ofHarmonicHardy {p : ℝ} [Fact (0 < p)] (hap : a ≤ ENNReal.ofReal p) :
    HarmonicHardySpace p →L[ℝ] HarmonicHardySpaceBelow a :=
  ContinuousLinearMap.mk
    { toFun := fun u ↦ mkOfHarmonicOnNhd u u.harmonicOnNhd fun q hq hqa ↦ by
        have hqp : q ≤ p := of_le_ofReal_lt Fact.out hap hqa
        let _ : Fact (0 < q) := ⟨hq⟩
        let w : HarmonicHardySpace q := HarmonicHardySpace.toSmaller hqp u
        have hfun : (u : ℂ → ℝ) = w := funext fun z ↦
          (HarmonicHardySpace.toSmaller_apply hqp u z).symm
        rw [hfun]
        exact w.hardyBound
      map_add' := fun u v ↦ ext fun z hz ↦ by
        simp only [add_apply, mkOfHarmonicOnNhd_apply_of_mem _ _ hz,
          HarmonicHardySpace.add_apply]
      map_smul' := fun c u ↦ ext fun z hz ↦ by
        simp only [RingHom.id_apply, smul_apply, mkOfHarmonicOnNhd_apply_of_mem _ _ hz,
          HarmonicHardySpace.smul_apply] }
    (by
      refine continuous_iff_continuousAt.mpr fun u₀ ↦
        tendsto_iff_forall_tendsto_toHarmonicHardy.mpr fun q _ hqa ↦ ?_
      have hqp : q ≤ p := of_le_ofReal_lt Fact.out hap hqa
      have hsub : ∀ u : HarmonicHardySpace p,
          (mkOfHarmonicOnNhd (a := a) u u.harmonicOnNhd fun q' hq' hqa' ↦ by
            have hq'p : q' ≤ p := of_le_ofReal_lt Fact.out hap hqa'
            let _ : Fact (0 < q') := ⟨hq'⟩
            let w : HarmonicHardySpace q' := HarmonicHardySpace.toSmaller hq'p u
            have hfun : (u : ℂ → ℝ) = w := funext fun z ↦
              (HarmonicHardySpace.toSmaller_apply hq'p u z).symm
            rw [hfun]
            exact w.hardyBound).toHarmonicHardy q hqa =
            HarmonicHardySpace.toSmaller hqp u := fun u ↦
        HarmonicHardySpace.ext fun z hz ↦ by
          simp only [toHarmonicHardy_apply, mkOfHarmonicOnNhd_apply_of_mem _ _ hz,
            HarmonicHardySpace.toSmaller_apply_of_mem hqp _ hz]
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, hsub] using
        (HarmonicHardySpace.toSmaller hqp).continuous.tendsto u₀)

/-- Pointwise evaluation of `ofHarmonicHardy hap u` inside `Metric.ball (0 : ℂ) 1`. -/
theorem ofHarmonicHardy_apply_of_mem {p : ℝ} [Fact (0 < p)] (hap : a ≤ ENNReal.ofReal p)
    (u : HarmonicHardySpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ofHarmonicHardy hap u z = u z := by
  dsimp only [ofHarmonicHardy, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  exact mkOfHarmonicOnNhd_apply_of_mem _ _ hz

/-- Vanishing of `ofHarmonicHardy hap u` outside `Metric.ball (0 : ℂ) 1`. -/
theorem ofHarmonicHardy_apply_of_notMem {p : ℝ} [Fact (0 < p)] (hap : a ≤ ENNReal.ofReal p)
    (u : HarmonicHardySpace p) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    ofHarmonicHardy hap u z = 0 := by
  dsimp only [ofHarmonicHardy, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  exact mkOfHarmonicOnNhd_apply_of_notMem _ _ hz

@[simp] theorem ofHarmonicHardy_apply {p : ℝ} [Fact (0 < p)] (hap : a ≤ ENNReal.ofReal p)
    (u : HarmonicHardySpace p) (z : ℂ) : ofHarmonicHardy hap u z = u z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · exact ofHarmonicHardy_apply_of_mem hap u hz
  · rw [ofHarmonicHardy_apply_of_notMem hap u hz, u.eq_zero_of_notMem hz]

/-- Convergence in `HarmonicHardySpaceBelow a` implies locally uniform convergence on
`Metric.ball (0 : ℂ) 1`. -/
theorem tendstoLocallyUniformlyOn_of_tendsto {ι : Type*} {l : Filter ι}
    {U : ι → HarmonicHardySpaceBelow a} {u : HarmonicHardySpaceBelow a}
    (hU : Tendsto U l (𝓝 u)) :
    TendstoLocallyUniformlyOn (fun i z ↦ U i z) u l (Metric.ball (0 : ℂ) 1) := by
  let _ : Fact (0 < cofinalHardyExp a 0) := ⟨cofinalHardyExp_pos 0⟩
  exact HarmonicHardySpace.tendstoLocallyUniformlyOn_of_tendsto
    ((tendsto_iff_forall_tendsto_toHarmonicHardy.mp hU)
      (cofinalHardyExp a 0) (ofReal_cofinalHardyExp_lt 0))

/-- **Locally uniform continuity of `HarmonicHardySpaceBelow.conj` (Route 1, Borel--Carathéodory)**:
convergence `U i → u` in `HarmonicHardySpaceBelow a` implies locally uniform convergence
`(U i).conj → u.conj` on `Metric.ball (0 : ℂ) 1`. -/
theorem tendstoLocallyUniformlyOn_conj {ι : Type*} {l : Filter ι}
    {U : ι → HarmonicHardySpaceBelow a} {u : HarmonicHardySpaceBelow a}
    (hU : Tendsto U l (𝓝 u)) :
    TendstoLocallyUniformlyOn (fun i z ↦ (U i).conj z) u.conj l (Metric.ball (0 : ℂ) 1) :=
  tendstoLocallyUniformlyOn_harmonicConjugate (Eventually.of_forall fun i ↦ (U i).harmonicOnNhd)
    u.harmonicOnNhd (tendstoLocallyUniformlyOn_of_tendsto hU)

/-- **Locally uniform continuity of `HarmonicHardySpaceBelow.conj` (Route 2, concentric $h^2$
Parseval isometry)**: convergence `U i → u` in `HarmonicHardySpaceBelow a` implies locally uniform
convergence `(U i).conj → u.conj` on `Metric.ball (0 : ℂ) 1`. -/
theorem tendstoLocallyUniformlyOn_conj_via_h2 {ι : Type*} {l : Filter ι}
    {U : ι → HarmonicHardySpaceBelow a} {u : HarmonicHardySpaceBelow a}
    (hU : Tendsto U l (𝓝 u)) :
    TendstoLocallyUniformlyOn (fun i z ↦ (U i).conj z) u.conj l (Metric.ball (0 : ℂ) 1) :=
  tendstoLocallyUniformlyOn_harmonicConjugate_via_h2
    (Eventually.of_forall fun i ↦ (U i).harmonicOnNhd)
    u.harmonicOnNhd (tendstoLocallyUniformlyOn_of_tendsto hU)

end EmbeddingsAndConjugate

end HarmonicHardySpaceBelow

end Complex

