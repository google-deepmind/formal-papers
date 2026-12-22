/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Baire.CompleteMetrizable

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Weighted Banach Spaces of Entire Functions

Constructs the canonical Banach spaces $H^\infty_v(\mathbb{C})$ and $H^0_v(\mathbb{C})$ of
weighted entire functions on $\mathbb{C}$ for a continuous, non-increasing, rapidly decreasing
strictly positive radial weight $v : [0, \infty) \to (0, \infty)$, together with logarithmic
transforms, weight order, point evaluations, monomials, continuous inclusions, and polynomial
norm-density and separability of $H^0_v(\mathbb{C})$.

## Main declarations

* `Complex.WeightedAnalytic.IsEntireWeight`, `IsNormalizedEntireWeight`, `omegaOfWeight`,
  `phiOfWeight`, `IsLogConvexEntireWeight`, `WeightPreceq`, `WeightEquiv`.
* `Complex.WeightedAnalytic.WeightedEntireInfty`, `evalCLM`, `monomial`, `norm_monomial`,
  `inclusionInfty`, `WeightedEntireInfty.tendsto_apply_of_tendsto`.
* `Complex.WeightedAnalytic.WeightedEntireZero`, `toInftyCLM`, `monomialZero`,
  `dense_span_monomialZero`, `instSeparableSpaceWeightedEntireZero`.
* Witnesses: `isLogConvexEntireWeight_exp_neg`, `not_isEntireWeight_const_one`,
  `nontrivial_weightedEntireZero`.

## References

* Gerhard Schindl, *The differentiation and integration operator on weighted spaces of analytic
  functions in the weight sequence setting*, arXiv:2610.11902 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace Complex.WeightedAnalytic

/-! ### Section 1: Entire Radial Weights and Logarithmic Transforms -/

section Weights

/-- A radial weight `v : ℝ → ℝ` for entire functions on `ℂ`: strictly positive, continuous,
non-increasing on `[0, ∞)`, and decaying faster than every polynomial as `t → ∞`. -/
def IsEntireWeight (v : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → 0 < v t) ∧ ContinuousOn v (Set.Ici 0) ∧ AntitoneOn v (Set.Ici 0) ∧
    ∀ k : ℕ, Tendsto (fun t : ℝ ↦ t ^ k * v t) atTop (𝓝 0)

@[simp, grind =] lemma isEntireWeight_iff (v : ℝ → ℝ) :
    IsEntireWeight v ↔ (∀ t, 0 ≤ t → 0 < v t) ∧ ContinuousOn v (Set.Ici 0) ∧
      AntitoneOn v (Set.Ici 0) ∧ ∀ k : ℕ, Tendsto (fun t : ℝ ↦ t ^ k * v t) atTop (𝓝 0) := Iff.rfl

variable {v v₁ v₂ v₃ : ℝ → ℝ}

lemma IsEntireWeight.pos (hv : IsEntireWeight v) {t : ℝ} (ht : 0 ≤ t) : 0 < v t := hv.1 t ht

lemma IsEntireWeight.nonneg (hv : IsEntireWeight v) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ v t := (hv.pos ht).le

lemma IsEntireWeight.ne_zero (hv : IsEntireWeight v) {t : ℝ} (ht : 0 ≤ t) : v t ≠ 0 :=
  (hv.pos ht).ne'

lemma IsEntireWeight.continuousOn (hv : IsEntireWeight v) : ContinuousOn v (Set.Ici 0) := hv.2.1

lemma IsEntireWeight.antitoneOn (hv : IsEntireWeight v) : AntitoneOn v (Set.Ici 0) := hv.2.2.1

lemma IsEntireWeight.rapidlyDecreasing (hv : IsEntireWeight v) (k : ℕ) :
    Tendsto (fun t : ℝ ↦ t ^ k * v t) atTop (𝓝 0) := hv.2.2.2 k

lemma IsEntireWeight.tendsto_zero (hv : IsEntireWeight v) : Tendsto v atTop (𝓝 0) := by
  simpa using hv.rapidlyDecreasing 0

lemma IsEntireWeight.le_zero (hv : IsEntireWeight v) {t : ℝ} (ht : 0 ≤ t) : v t ≤ v 0 :=
  hv.antitoneOn (le_refl 0) ht ht

/-- A normalized entire weight satisfies `v(t) = 1` on `[0, 1]`. -/
def IsNormalizedEntireWeight (v : ℝ → ℝ) : Prop :=
  IsEntireWeight v ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, v t = 1

lemma isNormalizedEntireWeight_iff (v : ℝ → ℝ) :
    IsNormalizedEntireWeight v ↔ IsEntireWeight v ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, v t = 1 := Iff.rfl

lemma IsNormalizedEntireWeight.isEntireWeight (hv : IsNormalizedEntireWeight v) :
    IsEntireWeight v := hv.1

lemma IsNormalizedEntireWeight.eq_one (hv : IsNormalizedEntireWeight v) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : v t = 1 := hv.2 t ht

/-- The logarithmic weight transform `ω_v(t) = -log(v(t))`. -/
noncomputable def omegaOfWeight (v : ℝ → ℝ) (t : ℝ) : ℝ := -Real.log (v t)

@[simp, grind =] lemma omegaOfWeight_apply (v : ℝ → ℝ) (t : ℝ) :
    omegaOfWeight v t = -Real.log (v t) := rfl

/-- The exponential-logarithmic transform `φ_v(t) = -log(v(exp t))`. -/
noncomputable def phiOfWeight (v : ℝ → ℝ) (t : ℝ) : ℝ := -Real.log (v (Real.exp t))

@[simp, grind =] lemma phiOfWeight_apply (v : ℝ → ℝ) (t : ℝ) :
    phiOfWeight v t = -Real.log (v (Real.exp t)) := rfl

/-- An entire weight `v` is log-convex if `t ↦ -log(v(exp t))` is convex on `ℝ`. -/
def IsLogConvexEntireWeight (v : ℝ → ℝ) : Prop :=
  IsEntireWeight v ∧ ConvexOn ℝ Set.univ (phiOfWeight v)

lemma isLogConvexEntireWeight_iff (v : ℝ → ℝ) :
    IsLogConvexEntireWeight v ↔ IsEntireWeight v ∧ ConvexOn ℝ Set.univ (phiOfWeight v) := Iff.rfl

lemma IsLogConvexEntireWeight.isEntireWeight (hv : IsLogConvexEntireWeight v) :
    IsEntireWeight v := hv.1

lemma IsLogConvexEntireWeight.convexOn_phi (hv : IsLogConvexEntireWeight v) :
    ConvexOn ℝ Set.univ (phiOfWeight v) := hv.2

theorem tendsto_omegaOfWeight_atTop (hv : IsEntireWeight v) :
    Tendsto (omegaOfWeight v) atTop atTop :=
  tendsto_neg_atTop_iff.mpr <| Real.tendsto_log_nhdsGT_zero.comp <|
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within v hv.tendsto_zero <|
      (eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ hv.pos ht

theorem monotoneOn_omegaOfWeight (hv : IsEntireWeight v) :
    MonotoneOn (omegaOfWeight v) (Set.Ici 0) := fun _ hs _ ht hst ↦
  neg_le_neg (Real.log_le_log (hv.pos ht) (hv.antitoneOn hs ht hst))

theorem monotone_phiOfWeight (hv : IsEntireWeight v) : Monotone (phiOfWeight v) := fun s t hst ↦
  monotoneOn_omegaOfWeight hv (Real.exp_nonneg s) (Real.exp_nonneg t) (Real.exp_le_exp.mpr hst)

/-- Weight domination `v₁ ⪯ v₂`: there exists `C ≥ 1` with `v₂(t) ≤ C * v₁(t)` for all `t ≥ 0`. -/
def WeightPreceq (v₁ v₂ : ℝ → ℝ) : Prop := ∃ C, 1 ≤ C ∧ ∀ t, 0 ≤ t → v₂ t ≤ C * v₁ t

lemma weightPreceq_iff (v₁ v₂ : ℝ → ℝ) :
    WeightPreceq v₁ v₂ ↔ ∃ C, 1 ≤ C ∧ ∀ t, 0 ≤ t → v₂ t ≤ C * v₁ t := Iff.rfl

lemma WeightPreceq.refl (v : ℝ → ℝ) : WeightPreceq v v := ⟨1, le_rfl, fun _ _ ↦ by rw [one_mul]⟩

lemma WeightPreceq.trans (h₁₂ : WeightPreceq v₁ v₂) (h₂₃ : WeightPreceq v₂ v₃) :
    WeightPreceq v₁ v₃ := by
  obtain ⟨C₁, _, hv₁₂⟩ := h₁₂; obtain ⟨C₂, hC₂, hv₂₃⟩ := h₂₃
  exact ⟨C₂ * C₁, one_le_mul_of_one_le_of_one_le hC₂ ‹_›, fun t ht ↦
    (hv₂₃ t ht).trans <| (mul_le_mul_of_nonneg_left (hv₁₂ t ht) (by linarith)).trans_eq
      (mul_assoc _ _ _).symm⟩

/-- Equivalence of weights: mutual domination `v₁ ⪯ v₂` and `v₂ ⪯ v₁`. -/
def WeightEquiv (v₁ v₂ : ℝ → ℝ) : Prop := WeightPreceq v₁ v₂ ∧ WeightPreceq v₂ v₁

lemma weightEquiv_iff (v₁ v₂ : ℝ → ℝ) :
    WeightEquiv v₁ v₂ ↔ WeightPreceq v₁ v₂ ∧ WeightPreceq v₂ v₁ := Iff.rfl

lemma WeightEquiv.refl (v : ℝ → ℝ) : WeightEquiv v v := ⟨WeightPreceq.refl v, WeightPreceq.refl v⟩

lemma WeightEquiv.symm (h : WeightEquiv v₁ v₂) : WeightEquiv v₂ v₁ := ⟨h.2, h.1⟩

lemma WeightEquiv.trans (h₁₂ : WeightEquiv v₁ v₂) (h₂₃ : WeightEquiv v₂ v₃) :
    WeightEquiv v₁ v₃ := ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

end Weights

private lemma bddAbove_pow_mul_weight {v : ℝ → ℝ} (hv : IsEntireWeight v) (p : ℕ) :
    BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦ (t : ℝ) ^ p * v t) := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    ((hv.rapidlyDecreasing p).eventually (Iio_mem_nhds zero_lt_one))
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
    ((continuousOn_pow p).mul (hv.continuousOn.mono Set.Icc_subset_Ici_self))).bddAbove
  refine ⟨max M 1, ?_⟩; rintro _ ⟨⟨t, ht⟩, rfl⟩
  by_cases htR : t ≤ max R₀ 0
  · exact (hM ⟨t, ⟨ht, htR⟩, rfl⟩).trans (le_max_left M 1)
  · exact (hR₀ t ((le_max_left R₀ 0).trans (le_of_not_ge htR))).le.trans (le_max_right M 1)

/-! ### Section 2: The Banach Space $H^\infty_v(\mathbb{C})$ -/

section WeightedEntireInfty

/-- The weighted Banach space $H^\infty_v(\mathbb{C})$ of entire functions `f : ℂ → ℂ` for which
`z ↦ ‖f z‖ * v ‖z‖` is bounded on `ℂ`. -/
structure WeightedEntireInfty (v : ℝ → ℝ) (hv : IsEntireWeight v) where
  /-- The underlying entire function `ℂ → ℂ`. -/
  toFun : ℂ → ℂ
  /-- Entire holomorphicity of `toFun`. -/
  differentiable' : Differentiable ℂ toFun
  /-- Boundedness of the weighted modulus `z ↦ ‖toFun z‖ * v ‖z‖`. -/
  bddAbove' : BddAbove (Set.range fun z : ℂ ↦ ‖toFun z‖ * v ‖z‖)

namespace WeightedEntireInfty

variable {v : ℝ → ℝ} {hv : IsEntireWeight v}

instance instFunLike : FunLike (WeightedEntireInfty v hv) ℂ ℂ where
  coe := WeightedEntireInfty.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] lemma ext {f g : WeightedEntireInfty v hv} (h : ∀ z : ℂ, f z = g z) : f = g :=
  DFunLike.ext f g h

@[simp] lemma mk_apply (f : ℂ → ℂ) (hd : Differentiable ℂ f)
    (hb : BddAbove (Set.range fun z : ℂ ↦ ‖f z‖ * v ‖z‖)) (z : ℂ) :
    WeightedEntireInfty.mk (v := v) (hv := hv) f hd hb z = f z := rfl

lemma differentiable (f : WeightedEntireInfty v hv) : Differentiable ℂ f := f.differentiable'

lemma continuous (f : WeightedEntireInfty v hv) : Continuous f := f.differentiable.continuous

lemma bddAbove (f : WeightedEntireInfty v hv) :
    BddAbove (Set.range fun z : ℂ ↦ ‖f z‖ * v ‖z‖) := f.bddAbove'

private lemma bddAbove_add_or_sub {f g : WeightedEntireInfty v hv} {op : ℂ → ℂ → ℂ}
    (hop : ∀ x y, ‖op x y‖ ≤ ‖x‖ + ‖y‖) :
    BddAbove (Set.range fun z : ℂ ↦ ‖op (f z) (g z)‖ * v ‖z‖) := by
  obtain ⟨Mf, hMf⟩ := f.bddAbove; obtain ⟨Mg, hMg⟩ := g.bddAbove
  refine ⟨Mf + Mg, ?_⟩; rintro _ ⟨z, rfl⟩
  calc ‖op (f z) (g z)‖ * v ‖z‖ ≤ (‖f z‖ + ‖g z‖) * v ‖z‖ :=
        mul_le_mul_of_nonneg_right (hop _ _) (hv.nonneg (norm_nonneg z))
    _ = ‖f z‖ * v ‖z‖ + ‖g z‖ * v ‖z‖ := add_mul _ _ _
    _ ≤ Mf + Mg := add_le_add (hMf ⟨z, rfl⟩) (hMg ⟨z, rfl⟩)

instance instZero : Zero (WeightedEntireInfty v hv) where
  zero := ⟨0, differentiable_const 0, ⟨0, by rintro _ ⟨z, rfl⟩; simp⟩⟩

instance instAdd : Add (WeightedEntireInfty v hv) where
  add f g := ⟨fun z ↦ f z + g z, f.differentiable.add g.differentiable,
    by exact bddAbove_add_or_sub norm_add_le⟩

instance instNeg : Neg (WeightedEntireInfty v hv) where
  neg f := ⟨fun z ↦ -f z, f.differentiable.neg, by simpa only [norm_neg] using f.bddAbove⟩

instance instSub : Sub (WeightedEntireInfty v hv) where
  sub f g := ⟨fun z ↦ f z - g z, f.differentiable.sub g.differentiable,
    by exact bddAbove_add_or_sub norm_sub_le⟩

instance instSMulComplex : SMul ℂ (WeightedEntireInfty v hv) where
  smul c f := ⟨fun z ↦ c * f z, f.differentiable.const_smul c, by
    obtain ⟨Mf, hMf⟩ := f.bddAbove; refine ⟨‖c‖ * Mf, ?_⟩; rintro _ ⟨z, rfl⟩
    dsimp only; rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hMf ⟨z, rfl⟩) (norm_nonneg c)⟩

@[simp] lemma zero_apply (z : ℂ) : (0 : WeightedEntireInfty v hv) z = 0 := rfl

@[simp] lemma add_apply (f g : WeightedEntireInfty v hv) (z : ℂ) : (f + g) z = f z + g z := rfl

@[simp] lemma neg_apply (f : WeightedEntireInfty v hv) (z : ℂ) : (-f) z = -f z := rfl

@[simp] lemma sub_apply (f g : WeightedEntireInfty v hv) (z : ℂ) : (f - g) z = f z - g z := rfl

@[simp] lemma smul_apply (c : ℂ) (f : WeightedEntireInfty v hv) (z : ℂ) :
    (c • f) z = c * f z := rfl

instance instAddCommGroup : AddCommGroup (WeightedEntireInfty v hv) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _; zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _; neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _; sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _

instance instModuleComplex : Module ℂ (WeightedEntireInfty v hv) where
  one_smul _ := ext fun _ ↦ one_mul _; mul_smul _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ ↦ mul_zero _; smul_add _ _ _ := ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_mul _ _ _; zero_smul _ := ext fun _ ↦ zero_mul _

noncomputable instance instNorm : Norm (WeightedEntireInfty v hv) where
  norm f := ⨆ z : ℂ, ‖f z‖ * v ‖z‖

lemma norm_eq_iSup (f : WeightedEntireInfty v hv) : ‖f‖ = ⨆ z : ℂ, ‖f z‖ * v ‖z‖ := rfl

lemma norm_apply_mul_le (f : WeightedEntireInfty v hv) (z : ℂ) : ‖f z‖ * v ‖z‖ ≤ ‖f‖ :=
  le_ciSup f.bddAbove z

lemma norm_apply_le (f : WeightedEntireInfty v hv) (z : ℂ) : ‖f z‖ ≤ ‖f‖ / v ‖z‖ :=
  (le_div_iff₀ (hv.pos (norm_nonneg z))).mpr (f.norm_apply_mul_le z)

lemma norm_le_of_forall_mul_le (f : WeightedEntireInfty v hv) {C : ℝ}
    (h : ∀ z : ℂ, ‖f z‖ * v ‖z‖ ≤ C) : ‖f‖ ≤ C := ciSup_le h

theorem normedCore : NormedSpace.Core ℂ (WeightedEntireInfty v hv) where
  norm_nonneg f :=
    (mul_nonneg (norm_nonneg (f 0)) (hv.nonneg (norm_nonneg 0))).trans (f.norm_apply_mul_le 0)
  norm_eq_zero_iff f := ⟨fun hf ↦ ext fun z ↦ norm_eq_zero.mp <|
    (mul_eq_zero.mp (le_antisymm (hf ▸ f.norm_apply_mul_le z)
      (mul_nonneg (norm_nonneg _) (hv.nonneg (norm_nonneg z))))).resolve_right
      (hv.ne_zero (norm_nonneg z)),
    by rintro rfl; simp [norm_eq_iSup]⟩
  norm_smul c f := by
    by_cases hc : c = 0
    · subst hc; simp [norm_eq_iSup]
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      refine le_antisymm (norm_le_of_forall_mul_le (c • f) fun z ↦ by
        rw [smul_apply, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (f.norm_apply_mul_le z) hcpos.le)
        ((le_div_iff₀' hcpos).mp <| norm_le_of_forall_mul_le f fun z ↦ by
          rw [le_div_iff₀' hcpos, ← mul_assoc, ← norm_mul]; exact (c • f).norm_apply_mul_le z)
  norm_triangle f g := norm_le_of_forall_mul_le (f + g) fun z ↦
    calc ‖(f + g) z‖ * v ‖z‖ ≤ (‖f z‖ + ‖g z‖) * v ‖z‖ :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) (hv.nonneg (norm_nonneg z))
      _ = ‖f z‖ * v ‖z‖ + ‖g z‖ * v ‖z‖ := add_mul _ _ _
      _ ≤ ‖f‖ + ‖g‖ := add_le_add (f.norm_apply_mul_le z) (g.norm_apply_mul_le z)

noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (WeightedEntireInfty v hv) := NormedAddCommGroup.ofCore normedCore

noncomputable instance instNormedSpace : NormedSpace ℂ (WeightedEntireInfty v hv) :=
  NormedSpace.ofCore normedCore

/-- Norm convergence in `WeightedEntireInfty v hv` implies pointwise convergence on `ℂ`. -/
theorem tendsto_apply_of_tendsto {u : ℕ → WeightedEntireInfty v hv} {x : WeightedEntireInfty v hv}
    (hu : Tendsto u atTop (𝓝 x)) (z : ℂ) : Tendsto (fun n ↦ u n z) atTop (𝓝 (x z)) := by
  rw [Metric.tendsto_atTop] at hu ⊢; intro ε hε
  have hvpos : 0 < v ‖z‖ := hv.pos (norm_nonneg z)
  obtain ⟨N, hN⟩ := hu (ε * v ‖z‖) (mul_pos hε hvpos)
  refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm]
  exact ((u n - x).norm_apply_le z).trans_lt
    ((div_lt_iff₀ hvpos).mpr (by simpa [dist_eq_norm] using hN n hn))

/-- Completeness of the Banach space `WeightedEntireInfty v hv`. -/
instance instCompleteSpace : CompleteSpace (WeightedEntireInfty v hv) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt : ∀ z : ℂ, CauchySeq (fun n ↦ u n z) := fun z ↦ Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε * v ‖z‖) (mul_pos hε (hv.pos (norm_nonneg z)))
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
    exact ((u m - u n).norm_apply_le z).trans_lt
      ((div_lt_iff₀ (hv.pos (norm_nonneg z))).mpr (by simpa [dist_eq_norm] using hN m hm n hn))
  choose f hf using fun z ↦ cauchySeq_tendsto_of_complete (hpt z)
  have hbound : ∀ {ε : ℝ} {N : ℕ}, (∀ m ≥ N, ∀ n ≥ N, ‖u m - u n‖ ≤ ε) →
      ∀ n ≥ N, ∀ z : ℂ, ‖u n z - f z‖ * v ‖z‖ ≤ ε := fun hN n hn z ↦
    le_of_tendsto (((tendsto_const_nhds.sub (hf z)).norm).mul_const (v ‖z‖))
      ((eventually_ge_atTop _).mono fun m hm ↦
        ((u n - u m).norm_apply_mul_le z).trans (hN n hn m hm))
  have hloc : TendstoLocallyUniformlyOn (fun n z ↦ u n z) f atTop Set.univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK; obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    set R : ℝ := max R₀ 0; have hR : 0 ≤ R := le_max_right R₀ 0
    refine (Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_).mono
      (hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 0)))
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2 * v R) (mul_pos (half_pos hε) (hv.pos hR))
    refine (eventually_ge_atTop N).mono fun n hn z hz ↦ ?_
    have hvn : v R ≤ v ‖z‖ := hv.antitoneOn (norm_nonneg z) hR (mem_closedBall_zero_iff.mp hz)
    have hstep := hbound (fun m hm k hk ↦ by rw [← dist_eq_norm]; exact (hN m hm k hk).le) n hn z
    rw [dist_eq_norm, ← mul_lt_mul_iff_left₀ (hv.pos hR), norm_sub_rev]
    exact ((mul_le_mul_of_nonneg_left hvn (norm_nonneg _)).trans hstep).trans_lt
      (by nlinarith [hv.pos hR])
  have hdiff : Differentiable ℂ f := differentiableOn_univ.mp <|
    hloc.differentiableOn (Eventually.of_forall fun n ↦ (u n).differentiable.differentiableOn)
      isOpen_univ
  have hbdd : BddAbove (Set.range fun z : ℂ ↦ ‖f z‖ * v ‖z‖) := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one; refine ⟨1 + ‖u N‖, ?_⟩
    rintro _ ⟨z, rfl⟩
    have h1 := hbound (fun m hm k hk ↦ by rw [← dist_eq_norm]; exact (hN m hm k hk).le) N le_rfl z
    have htri := mul_le_mul_of_nonneg_right
      (by simpa [sub_add_cancel] using norm_add_le (f z - u N z) (u N z))
      (hv.nonneg (norm_nonneg z))
    rw [add_mul, norm_sub_rev] at htri; exact htri.trans (add_le_add h1 ((u N).norm_apply_mul_le z))
  refine ⟨⟨f, hdiff, hbdd⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm]
  exact (norm_le_of_forall_mul_le (u n - ⟨f, hdiff, hbdd⟩) fun z ↦
    hbound (fun m hm k hk ↦ by rw [← dist_eq_norm]; exact (hN m hm k hk).le) n hn z).trans_lt
    (half_lt_self hε)

end WeightedEntireInfty

/-- Continuous point evaluation at `z : ℂ` on `WeightedEntireInfty v hv`. -/
noncomputable def evalCLM (v : ℝ → ℝ) (hv : IsEntireWeight v) (z : ℂ) :
    WeightedEntireInfty v hv →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f z, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (v ‖z‖)⁻¹ fun f ↦ by simpa [div_eq_inv_mul] using f.norm_apply_le z

@[simp] lemma evalCLM_apply (v : ℝ → ℝ) (hv : IsEntireWeight v) (z : ℂ)
    (f : WeightedEntireInfty v hv) : evalCLM v hv z f = f z := rfl

theorem norm_evalCLM_le (v : ℝ → ℝ) (hv : IsEntireWeight v) (z : ℂ) :
    ‖evalCLM v hv z‖ ≤ (v ‖z‖)⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr (hv.nonneg (norm_nonneg z))) _

/-- The monomial `z ↦ z ^ p` as an element of `WeightedEntireInfty v hv`. -/
def monomial (v : ℝ → ℝ) (hv : IsEntireWeight v) (p : ℕ) : WeightedEntireInfty v hv where
  toFun z := z ^ p; differentiable' := differentiable_pow p
  bddAbove' := by
    obtain ⟨M, hM⟩ := bddAbove_pow_mul_weight hv p
    exact ⟨M, by rintro _ ⟨z, rfl⟩; simpa only [norm_pow] using hM ⟨⟨‖z‖, norm_nonneg z⟩, rfl⟩⟩

@[simp] lemma monomial_apply (v : ℝ → ℝ) (hv : IsEntireWeight v) (p : ℕ) (z : ℂ) :
    monomial v hv p z = z ^ p := rfl

theorem norm_monomial (v : ℝ → ℝ) (hv : IsEntireWeight v) (p : ℕ) :
    ‖monomial v hv p‖ = ⨆ t : Set.Ici (0 : ℝ), (t : ℝ) ^ p * v t :=
  le_antisymm
    ((monomial v hv p).norm_le_of_forall_mul_le fun z ↦ by
      simpa only [monomial_apply, norm_pow] using
        le_ciSup (bddAbove_pow_mul_weight hv p) ⟨‖z‖, norm_nonneg z⟩)
    (ciSup_le fun t ↦ by
      simpa only [monomial_apply, norm_pow, Complex.norm_real, Real.norm_of_nonneg t.property] using
        (monomial v hv p).norm_apply_mul_le (t.val : ℂ))

private lemma norm_inclusion_bound {v₁ v₂ : ℝ → ℝ} {hv₁ : IsEntireWeight v₁} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ t, 0 ≤ t → v₂ t ≤ C * v₁ t) (f : WeightedEntireInfty v₁ hv₁) (z : ℂ) :
    ‖f z‖ * v₂ ‖z‖ ≤ C * ‖f‖ :=
  (mul_le_mul_of_nonneg_left (hle ‖z‖ (norm_nonneg z)) (norm_nonneg _)).trans <|
    (mul_left_comm ‖f z‖ C (v₁ ‖z‖)).le.trans (mul_le_mul_of_nonneg_left (f.norm_apply_mul_le z) hC)

/-- Continuous inclusion `WeightedEntireInfty v₁ hv₁ →L[ℂ] WeightedEntireInfty v₂ hv₂` induced by
`WeightPreceq v₁ v₂`. -/
noncomputable def inclusionInfty {v₁ v₂ : ℝ → ℝ} (hv₁ : IsEntireWeight v₁)
    (hv₂ : IsEntireWeight v₂) (h : WeightPreceq v₁ v₂) :
    WeightedEntireInfty v₁ hv₁ →L[ℂ] WeightedEntireInfty v₂ hv₂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨f.toFun, f.differentiable, ⟨h.choose * ‖f‖, by
          rintro _ ⟨z, rfl⟩
          exact norm_inclusion_bound (zero_le_one.trans h.choose_spec.1) h.choose_spec.2 f z⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    h.choose fun f ↦ by exact WeightedEntireInfty.norm_le_of_forall_mul_le _ fun z ↦
      norm_inclusion_bound (zero_le_one.trans h.choose_spec.1) h.choose_spec.2 f z

@[simp] lemma inclusionInfty_apply {v₁ v₂ : ℝ → ℝ} (hv₁ : IsEntireWeight v₁)
    (hv₂ : IsEntireWeight v₂) (h : WeightPreceq v₁ v₂) (f : WeightedEntireInfty v₁ hv₁) (z : ℂ) :
    inclusionInfty hv₁ hv₂ h f z = f z := rfl

theorem norm_inclusionInfty_apply_le {v₁ v₂ : ℝ → ℝ} (hv₁ : IsEntireWeight v₁)
    (hv₂ : IsEntireWeight v₂) (h : WeightPreceq v₁ v₂) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ t, 0 ≤ t → v₂ t ≤ C * v₁ t) (f : WeightedEntireInfty v₁ hv₁) :
    ‖inclusionInfty hv₁ hv₂ h f‖ ≤ C * ‖f‖ :=
  WeightedEntireInfty.norm_le_of_forall_mul_le _ fun z ↦ norm_inclusion_bound hC hle f z

end WeightedEntireInfty

/-! ### Section 3: The Little Weighted Space $H^0_v(\mathbb{C})$ and Polynomial Density -/

section WeightedEntireZero

/-- The closed subspace $H^0_v(\mathbb{C}) \subset H^\infty_v(\mathbb{C})$ of entire functions
whose weighted modulus `z ↦ ‖f z‖ * v ‖z‖` vanishes at infinity. -/
structure WeightedEntireZero (v : ℝ → ℝ) (hv : IsEntireWeight v) where
  /-- The underlying element of `WeightedEntireInfty v hv`. -/
  toInfty : WeightedEntireInfty v hv
  /-- Vanishing of the weighted modulus along `cocompact ℂ`. -/
  tendsto_zero' : Tendsto (fun z : ℂ ↦ ‖toInfty z‖ * v ‖z‖) (cocompact ℂ) (𝓝 0)

namespace WeightedEntireZero
variable {v : ℝ → ℝ} {hv : IsEntireWeight v}

theorem toInfty_injective : Function.Injective (toInfty (v := v) (hv := hv)) := by
  intro f g h; cases f; cases g; cases h; rfl

instance instFunLike : FunLike (WeightedEntireZero v hv) ℂ ℂ where
  coe f := f.toInfty.toFun
  coe_injective _ _ h := toInfty_injective (DFunLike.coe_injective h)

@[ext] lemma ext {f g : WeightedEntireZero v hv} (h : ∀ z : ℂ, f z = g z) : f = g :=
  toInfty_injective (WeightedEntireInfty.ext h)

@[simp] lemma toInfty_apply (f : WeightedEntireZero v hv) (z : ℂ) : f.toInfty z = f z := rfl

lemma differentiable (f : WeightedEntireZero v hv) : Differentiable ℂ f := f.toInfty.differentiable

lemma continuous (f : WeightedEntireZero v hv) : Continuous f := f.toInfty.continuous

lemma tendsto_zero (f : WeightedEntireZero v hv) :
    Tendsto (fun z : ℂ ↦ ‖f z‖ * v ‖z‖) (cocompact ℂ) (𝓝 0) := f.tendsto_zero'

private lemma tendsto_zero_add_or_sub {f g : WeightedEntireZero v hv} {op : ℂ → ℂ → ℂ}
    (hop : ∀ x y, ‖op x y‖ ≤ ‖x‖ + ‖y‖) :
    Tendsto (fun z : ℂ ↦ ‖op (f z) (g z)‖ * v ‖z‖) (cocompact ℂ) (𝓝 0) :=
  squeeze_zero (fun z ↦ mul_nonneg (norm_nonneg _) (hv.nonneg (norm_nonneg z)))
    (fun z ↦ (mul_le_mul_of_nonneg_right (hop _ _) (hv.nonneg (norm_nonneg z))).trans_eq
      (add_mul _ _ _))
    (by simpa using f.tendsto_zero.add g.tendsto_zero)

instance instZero : Zero (WeightedEntireZero v hv) where zero := ⟨0, by simp⟩

instance instAdd : Add (WeightedEntireZero v hv) where
  add f g := ⟨f.toInfty + g.toInfty, by exact tendsto_zero_add_or_sub norm_add_le⟩

instance instNeg : Neg (WeightedEntireZero v hv) where
  neg f := ⟨-f.toInfty, by
    simpa only [WeightedEntireInfty.neg_apply, norm_neg] using f.tendsto_zero'⟩

instance instSub : Sub (WeightedEntireZero v hv) where
  sub f g := ⟨f.toInfty - g.toInfty, by exact tendsto_zero_add_or_sub norm_sub_le⟩

instance instSMulComplex : SMul ℂ (WeightedEntireZero v hv) where
  smul c f := ⟨c • f.toInfty, by
    simpa only [WeightedEntireInfty.smul_apply, norm_mul, mul_assoc, mul_zero] using
      f.tendsto_zero'.const_mul ‖c‖⟩

@[simp] lemma zero_apply (z : ℂ) : (0 : WeightedEntireZero v hv) z = 0 := rfl

@[simp] lemma add_apply (f g : WeightedEntireZero v hv) (z : ℂ) : (f + g) z = f z + g z := rfl

@[simp] lemma neg_apply (f : WeightedEntireZero v hv) (z : ℂ) : (-f) z = -f z := rfl

@[simp] lemma sub_apply (f g : WeightedEntireZero v hv) (z : ℂ) : (f - g) z = f z - g z := rfl

@[simp] lemma smul_apply (c : ℂ) (f : WeightedEntireZero v hv) (z : ℂ) :
    (c • f) z = c * f z := rfl

@[simp] lemma toInfty_sub (f g : WeightedEntireZero v hv) :
    (f - g).toInfty = f.toInfty - g.toInfty := rfl

instance instAddCommGroup : AddCommGroup (WeightedEntireZero v hv) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _; zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _; neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _; sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _

instance instModuleComplex : Module ℂ (WeightedEntireZero v hv) where
  one_smul _ := ext fun _ ↦ one_mul _; mul_smul _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ ↦ mul_zero _; smul_add _ _ _ := ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_mul _ _ _; zero_smul _ := ext fun _ ↦ zero_mul _

/-- Underlying linear inclusion `WeightedEntireZero v hv →ₗ[ℂ] WeightedEntireInfty v hv`. -/
def toInftyLinMap : WeightedEntireZero v hv →ₗ[ℂ] WeightedEntireInfty v hv where
  toFun := toInfty; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] lemma toInftyLinMap_apply (f : WeightedEntireZero v hv) : toInftyLinMap f = f.toInfty := rfl

noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (WeightedEntireZero v hv) :=
  NormedAddCommGroup.induced (WeightedEntireZero v hv) (WeightedEntireInfty v hv)
    toInftyLinMap.toAddMonoidHom toInfty_injective

noncomputable instance instNormedSpace : NormedSpace ℂ (WeightedEntireZero v hv) :=
  NormedSpace.induced ℂ (WeightedEntireZero v hv) (WeightedEntireInfty v hv) toInftyLinMap

lemma norm_eq_toInfty (f : WeightedEntireZero v hv) : ‖f‖ = ‖f.toInfty‖ := rfl

lemma norm_apply_mul_le (f : WeightedEntireZero v hv) (z : ℂ) : ‖f z‖ * v ‖z‖ ≤ ‖f‖ :=
  f.toInfty.norm_apply_mul_le z

lemma norm_apply_le (f : WeightedEntireZero v hv) (z : ℂ) : ‖f z‖ ≤ ‖f‖ / v ‖z‖ :=
  f.toInfty.norm_apply_le z

lemma norm_le_of_forall_mul_le (f : WeightedEntireZero v hv) {C : ℝ}
    (h : ∀ z : ℂ, ‖f z‖ * v ‖z‖ ≤ C) : ‖f‖ ≤ C := f.toInfty.norm_le_of_forall_mul_le h

theorem isometry_toInfty : Isometry (WeightedEntireZero.toInfty (v := v) (hv := hv)) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- The image of `WeightedEntireZero v hv` in `WeightedEntireInfty v hv` is closed. -/
theorem isClosed_range_toInfty :
    IsClosed (Set.range (WeightedEntireZero.toInfty (v := v) (hv := hv))) := by
  rw [← closure_subset_iff_isClosed]; intro F hF; refine ⟨⟨F, ?_⟩, rfl⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨_, ⟨g, rfl⟩, hFg⟩ := Metric.mem_closure_iff.mp hF (ε / 2) (half_pos hε)
  refine (Metric.tendsto_nhds.mp g.tendsto_zero (ε / 2) (half_pos hε)).mono fun z hz ↦ ?_
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (hv.nonneg (norm_nonneg z)))] at hz ⊢
  have h1 := mul_le_mul_of_nonneg_right
    (by simpa [sub_add_cancel] using norm_add_le (F z - g z) (g z)) (hv.nonneg (norm_nonneg z))
  rw [add_mul] at h1
  exact h1.trans_lt ((add_lt_add (((F - g.toInfty).norm_apply_mul_le z).trans_lt
    (by rwa [← dist_eq_norm])) hz).trans_eq (add_halves ε))

/-- Completeness of the Banach space `WeightedEntireZero v hv`. -/
instance instCompleteSpace : CompleteSpace (WeightedEntireZero v hv) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete
    (isometry_toInfty.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨g, rfl⟩ := isClosed_range_toInfty.mem_of_tendsto hF
    (Eventually.of_forall fun n ↦ ⟨u n, rfl⟩)
  exact ⟨g, (isometry_toInfty.isUniformInducing.isInducing.tendsto_nhds_iff).mpr hF⟩

end WeightedEntireZero

/-- The canonical isometric linear embedding `H^0_v(ℂ) →L[ℂ] H^∞_v(ℂ)`. -/
noncomputable def toInftyCLM (v : ℝ → ℝ) (hv : IsEntireWeight v) :
    WeightedEntireZero v hv →L[ℂ] WeightedEntireInfty v hv :=
  WeightedEntireZero.toInftyLinMap.mkContinuous 1 fun f ↦ by
    rw [one_mul, WeightedEntireZero.toInftyLinMap_apply, WeightedEntireZero.norm_eq_toInfty]

@[simp] lemma toInftyCLM_apply (v : ℝ → ℝ) (hv : IsEntireWeight v) (f : WeightedEntireZero v hv) :
    toInftyCLM v hv f = f.toInfty := rfl

lemma norm_toInftyCLM_apply (v : ℝ → ℝ) (hv : IsEntireWeight v) (f : WeightedEntireZero v hv) :
    ‖toInftyCLM v hv f‖ = ‖f‖ := rfl

theorem isometry_toInftyCLM (v : ℝ → ℝ) (hv : IsEntireWeight v) :
    Isometry (toInftyCLM v hv) := WeightedEntireZero.isometry_toInfty

/-- The monomial `z ↦ z ^ p` as an element of `WeightedEntireZero v hv`. -/
def monomialZero (v : ℝ → ℝ) (hv : IsEntireWeight v) (p : ℕ) : WeightedEntireZero v hv where
  toInfty := monomial v hv p
  tendsto_zero' := by
    simpa only [Function.comp_def, monomial_apply, norm_pow] using
      (hv.rapidlyDecreasing p).comp (tendsto_norm_cocompact_atTop (E := ℂ))

@[simp] lemma monomialZero_apply (v : ℝ → ℝ) (hv : IsEntireWeight v) (p : ℕ) (z : ℂ) :
    monomialZero v hv p z = z ^ p := rfl

lemma norm_monomialZero (v : ℝ → ℝ) (hv : IsEntireWeight v) (p : ℕ) :
    ‖monomialZero v hv p‖ = ‖monomial v hv p‖ := rfl

private lemma norm_taylorCoeff_mul_pow_mul_weight_le {v : ℝ → ℝ} {hv : IsEntireWeight v}
    (f : WeightedEntireInfty v hv) (k : ℕ) (z : ℂ) :
    ‖((k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0) * z ^ k‖ * v ‖z‖ ≤ ‖f‖ := by
  by_cases hz : z = 0
  · subst hz
    cases k with | zero => simpa using f.norm_apply_mul_le 0 | succ _ => simp [norm_nonneg f]
  · have hR : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := (0 : ℂ)) k hR
      f.differentiable.diffContOnCl fun w hw ↦ by
        have hwn : ‖w‖ = ‖z‖ := by simpa [mem_sphere_zero_iff_norm] using hw
        simpa [hwn] using f.norm_apply_le w
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
    calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k f 0‖ * ‖z‖ ^ k * v ‖z‖
        ≤ (k.factorial : ℝ)⁻¹ * ((k.factorial : ℝ) * (‖f‖ / v ‖z‖) / ‖z‖ ^ k) *
            ‖z‖ ^ k * v ‖z‖ := by gcongr; exact hv.nonneg (norm_nonneg z)
      _ = ‖f‖ := by
          field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos k)).ne', (pow_pos hR k).ne',
            (hv.pos (norm_nonneg z)).ne']

private lemma exists_radial_dilation_approx {v : ℝ → ℝ} {hv : IsEntireWeight v}
    (f : WeightedEntireZero v hv) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z : ℂ, ‖f z - f ((r : ℂ) * z)‖ * v ‖z‖ ≤ ε := by
  have hfar : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, ‖f z‖ * v ‖z‖ < ε / 2 := by
    rw [Metric.cobounded_eq_cocompact]
    refine (Metric.tendsto_nhds.mp f.tendsto_zero (ε / 2) (by positivity)).mono fun z hz ↦ ?_
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (hv.nonneg (norm_nonneg z)))] at hz
  obtain ⟨R₀, _, hR₀⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).eventually_iff.mp hfar
  set R : ℝ := max R₀ 1; have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_right R₀ 1)
  have hR_bound : ∀ w : ℂ, R ≤ ‖w‖ → ‖f w‖ * v ‖w‖ ≤ ε / 2 :=
    fun w hw ↦ (hR₀ (le_trans (le_max_left R₀ 1) hw)).le
  have hv0 : 0 < v 0 := hv.pos le_rfl
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) (2 * R)).uniformContinuousOn_of_continuous
      f.continuous.continuousOn) (ε / v 0) (by positivity)
  set η : ℝ := min (1 / 4) (δ / (4 * R))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  set r : ℝ := 1 - η; have hr_pos : 0 < r := by linarith [min_le_left (1 / 4) (δ / (4 * R))]
  refine ⟨r, hr_pos, by linarith, fun z ↦ ?_⟩
  have hrz_norm : ‖(r : ℂ) * z‖ = r * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  by_cases hz : 2 * R ≤ ‖z‖
  · have hvr : v ‖z‖ ≤ v ‖(r : ℂ) * z‖ :=
      hv.antitoneOn (norm_nonneg _) (norm_nonneg _) (by rw [hrz_norm]; nlinarith [norm_nonneg z])
    have htri := mul_le_mul_of_nonneg_right
      (norm_sub_le (f z) (f ((r : ℂ) * z))) (hv.nonneg (norm_nonneg z))
    rw [add_mul] at htri
    exact (htri.trans (add_le_add (hR_bound z (by linarith)) <|
      (mul_le_mul_of_nonneg_left hvr (norm_nonneg _)).trans
        (hR_bound _ (by rw [hrz_norm]; nlinarith [min_le_left (1 / 4) (δ / (4 * R))])))).trans_eq
      (add_halves ε)
  · have hdist : dist z ((r : ℂ) * z) < δ := by
      rw [dist_eq_norm, show z - (r : ℂ) * z = (η : ℂ) * z by
        simp only [r, Complex.ofReal_sub, Complex.ofReal_one]; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hη_pos.le]
      have h1 : η * ‖z‖ ≤ δ / (4 * R) * (2 * R) :=
        mul_le_mul (min_le_right _ _) (by linarith) (norm_nonneg z) (by positivity)
      have h2 : δ / (4 * R) * (2 * R) = δ / 2 := by field_simp [hR_pos.ne']; ring
      linarith
    have hdiff_lt : ‖f z - f ((r : ℂ) * z)‖ < ε / v 0 := by
      simpa [dist_eq_norm] using hδ_unif z (by rw [mem_closedBall_zero_iff]; linarith)
        ((r : ℂ) * z) (by rw [mem_closedBall_zero_iff, hrz_norm]; nlinarith [norm_nonneg z]) hdist
    exact (mul_le_mul_of_nonneg_left (hv.le_zero (norm_nonneg z)) (norm_nonneg _)).trans <|
      ((mul_le_mul_of_nonneg_right hdiff_lt.le hv0.le).trans_eq (div_mul_cancel₀ _ hv0.ne'))

/-- Polynomials (finite linear combinations of monomials) are norm-dense in
`WeightedEntireZero v hv`. -/
theorem dense_span_monomialZero {v : ℝ → ℝ} {hv : IsEntireWeight v} :
    Dense (Submodule.span ℂ (Set.range (monomialZero v hv)) : Set (WeightedEntireZero v hv)) := by
  rw [Metric.dense_iff]; intro f ε hε
  obtain ⟨r, hr_pos, hr_lt_one, hdil⟩ :=
    exists_radial_dilation_approx f (show 0 < ε / 4 by positivity)
  let c : ℕ → ℂ := fun k ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0
  have hgeom_lim : Tendsto (fun N : ℕ ↦ r ^ N * (1 - r)⁻¹ * ‖f‖) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt_one).mul_const
      (1 - r)⁻¹).mul_const ‖f‖
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hgeom_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 4 by positivity)))
  let S : WeightedEntireZero v hv :=
    ∑ k ∈ Finset.range N, (c k * (r : ℂ) ^ k) • monomialZero v hv k
  have hS_apply : ∀ z : ℂ, S z = ∑ k ∈ Finset.range N, (c k * (r : ℂ) ^ k) * z ^ k := fun z ↦ by
    let ev : WeightedEntireZero v hv →ₗ[ℂ] ℂ :=
      (evalCLM v hv z).toLinearMap.comp WeightedEntireZero.toInftyLinMap
    change ev S = _; rw [map_sum]; simp [ev]
  have htail : ∀ z : ℂ, ‖f ((r : ℂ) * z) - S z‖ * v ‖z‖ ≤ ε / 4 := fun z ↦ by
    let term : ℕ → ℂ := fun k ↦ (c k * (r : ℂ) ^ k) * z ^ k
    have hshift : HasSum (fun m : ℕ ↦ term (m + N)) (f ((r : ℂ) * z) - S z) := by
      rw [hS_apply z]
      exact (hasSum_nat_add_iff' N).mpr <|
        (Complex.hasSum_taylorSeries_of_entire f.differentiable 0 ((r : ℂ) * z)).congr_fun
          fun k ↦ by simp only [term, c, sub_zero, smul_eq_mul, mul_pow]; ring
    have hterm : ∀ k : ℕ, ‖term k‖ * v ‖z‖ ≤ r ^ k * ‖f‖ := fun k ↦ by
      rw [show term k = (r : ℂ) ^ k * (c k * z ^ k) by dsimp only [term]; ring,
        norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (norm_taylorCoeff_mul_pow_mul_weight_le f.toInfty k z) (pow_nonneg hr_pos.le k)
    have hsum_rhs : Summable (fun m : ℕ ↦ r ^ (m + N) * ‖f‖) :=
      ((summable_geometric_of_lt_one hr_pos.le hr_lt_one).comp_injective
        (add_left_injective N)).mul_right ‖f‖
    have hsum_norm : Summable (fun m : ℕ ↦ ‖term (m + N)‖) := by
      have h1 := Summable.of_nonneg_of_le
        (fun _ ↦ mul_nonneg (norm_nonneg _) (hv.nonneg (norm_nonneg z)))
        (fun m ↦ hterm (m + N)) hsum_rhs
      simpa [mul_inv_cancel_right₀ (hv.ne_zero (norm_nonneg z))] using h1.mul_right (v ‖z‖)⁻¹
    calc ‖f ((r : ℂ) * z) - S z‖ * v ‖z‖
        = ‖∑' m : ℕ, term (m + N)‖ * v ‖z‖ := by rw [hshift.tsum_eq]
      _ ≤ (∑' m : ℕ, ‖term (m + N)‖) * v ‖z‖ :=
          mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hsum_norm) (hv.nonneg (norm_nonneg z))
      _ = ∑' m : ℕ, ‖term (m + N)‖ * v ‖z‖ := tsum_mul_right.symm
      _ ≤ ∑' m : ℕ, r ^ (m + N) * ‖f‖ :=
          (hsum_norm.mul_right (v ‖z‖)).tsum_le_tsum (fun m ↦ hterm (m + N)) hsum_rhs
      _ = r ^ N * (1 - r)⁻¹ * ‖f‖ := by
          rw [show (fun m : ℕ ↦ r ^ (m + N) * ‖f‖) = fun m : ℕ ↦ (r ^ N * ‖f‖) * r ^ m from
            funext fun m ↦ by rw [pow_add]; ring,
            tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt_one]; ring
      _ ≤ ε / 4 := (hN N le_rfl).le
  refine ⟨S, ?_, Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)⟩
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  have hle : ‖f - S‖ ≤ ε / 2 := (f - S).norm_le_of_forall_mul_le fun z ↦ by
    have htri := mul_le_mul_of_nonneg_right
      (norm_add_le (f z - f ((r : ℂ) * z)) (f ((r : ℂ) * z) - S z)) (hv.nonneg (norm_nonneg z))
    rw [sub_add_sub_cancel, add_mul] at htri
    exact htri.trans ((add_le_add (hdil z) (htail z)).trans_eq (by ring))
  linarith

instance instSeparableSpaceWeightedEntireZero {v : ℝ → ℝ} {hv : IsEntireWeight v} :
    TopologicalSpace.SeparableSpace (WeightedEntireZero v hv) := by
  rw [← TopologicalSpace.isSeparable_univ_iff,
    ← (dense_span_monomialZero (v := v) (hv := hv)).closure_eq]
  exact (Set.countable_range (monomialZero v hv)).isSeparable.span.closure

end WeightedEntireZero

/-! ### Section 4: Concrete Witnesses and Nontriviality -/

section Witnesses

theorem isLogConvexEntireWeight_exp_neg :
    IsLogConvexEntireWeight (fun t : ℝ ↦ Real.exp (-t)) := by
  refine ⟨⟨fun t _ ↦ Real.exp_pos (-t), (Real.continuous_exp.comp continuous_neg).continuousOn,
    fun _ _ _ _ hst ↦ Real.exp_le_exp.mpr (neg_le_neg hst),
    fun k ↦ Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k⟩, ?_⟩
  rw [show phiOfWeight (fun t : ℝ ↦ Real.exp (-t)) = Real.exp from
    funext fun t ↦ by simp [phiOfWeight_apply, Real.log_exp]]
  exact convexOn_exp

theorem not_isEntireWeight_const_one : ¬ IsEntireWeight (fun _ : ℝ ↦ (1 : ℝ)) := fun hv ↦
  one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hv.tendsto_zero)

theorem nontrivial_weightedEntireZero (v : ℝ → ℝ) (hv : IsEntireWeight v) :
    Nontrivial (WeightedEntireZero v hv) := by
  refine ⟨⟨monomialZero v hv 0, 0, fun h ↦ ?_⟩⟩
  have h0 := congr_arg (fun f : WeightedEntireZero v hv ↦ f 0) h
  simp only [monomialZero_apply, pow_zero, WeightedEntireZero.zero_apply] at h0
  exact one_ne_zero h0

end Witnesses

end Complex.WeightedAnalytic
