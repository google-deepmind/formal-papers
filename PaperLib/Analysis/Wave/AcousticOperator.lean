/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import TauCeti.Analysis.Distribution.LineDeriv
public import TauCeti.Analysis.Distribution.SmulLeft
public import TauCeti.Analysis.Distribution.TensorProduct
public import TauCeti.Analysis.Distribution.WaveFrontSet.TensorProduct
public import TauCeti.Analysis.Normed.Lp.ProdLp

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.WaveFrontSet.LineDeriv
import TauCeti.Analysis.Distribution.WaveFrontSet.Localization
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Distributional Acoustic Wave Operator and Point-Source Impulse

For any spatial dimension `n : ℕ`, this module defines the distributional second-order acoustic
wave operator
`ℒ_{A,b,c} U = ∂_t^2 U - ∑_{i,j} a_{ij}(x) ∂_i ∂_j U - ∑_i b_i(x) ∂_i U - c(x) U`
on Euclidean spacetime `PaperLib.Spacetime n := WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)`,
proves its linearity, support locality, wavefront microlocality, and agreement with the classical
operator `PaperLib.acousticWaveOpClassical` on smooth open regions, and establishes the support
and exact wavefront set `PaperLib.sourceAxisWaveFront p` of the Heaviside distribution
`PaperLib.heavisideDist` and canonical point-source impulse `H(t) δ(x - p)`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Spacetime`, `PaperLib.spacetimeBasisSpatial`, `PaperLib.spacetimeBasisTime`:
  Euclidean spacetime `(1 + n)`-dimensional carrier and standard basis directions.
* `PaperLib.acousticWaveOpDist`, `PaperLib.acousticWaveOpClassical`:
  distributional and classical second-order variable-coefficient acoustic wave operators.
* `PaperLib.heavisideDist`, `PaperLib.pointSourceImpulse`, `PaperLib.sourceAxisWaveFront`:
  one-dimensional Heaviside step distribution, canonical spacetime point-source impulse
  `H(t) δ(x - p)`, and its source-axis wavefront set.

## Main results

* `PaperLib.acousticWaveOpDist_apply`, `PaperLib.acousticWaveOpClassical_apply`: pointwise
  evaluations of the distributional and classical acoustic wave operators.
* `PaperLib.acousticWaveOpDist_zero`, `PaperLib.acousticWaveOpDist_add`,
  `PaperLib.acousticWaveOpDist_smul`, `PaperLib.acousticWaveOpDist_neg`,
  `PaperLib.acousticWaveOpDist_sub`: `ℝ`-linearity of `acousticWaveOpDist`.
* `PaperLib.dsupport_acousticWaveOpDist_subset`,
  `PaperLib.waveFrontSet_acousticWaveOpDist_subset`: support locality and microlocality.
* `PaperLib.acousticWaveOpDist_apply_of_eq_integral_contDiffOn`,
  `PaperLib.isVanishingOn_acousticWaveOpDist_iff_of_eq_integral_contDiffOn`:
  classical agreement on smooth open regions.
* `PaperLib.lineDerivOp_heavisideDist`, `PaperLib.dsupport_heavisideDist`,
  `PaperLib.waveFrontSet_heavisideDist`: derivative, support, and wavefront set of `heavisideDist`.
* `PaperLib.pointSourceImpulse_apply`, `PaperLib.dsupport_pointSourceImpulse`,
  `PaperLib.waveFrontSet_pointSourceImpulse`, `PaperLib.pointSourceImpulse_ne_zero`,
  `PaperLib.notMem_dsupport_pointSourceImpulse_of_lt_zero`: pairing, support, exact wavefront set,
  and causal non-vacuity of `pointSourceImpulse`.

## References

* Lars Hörmander, *The Analysis of Linear Partial Differential Operators I*, 2nd ed., Springer
  (2003), Sections 3.1, 5.1, and 8.1–8.2, DOI: 10.1007/978-3-642-61497-2.
* Lawrence C. Evans, *Partial Differential Equations*, 2nd ed., AMS (2010), Section 2.4,
  DOI: 10.1090/gsm/019.
* Michael E. Taylor, *Partial Differential Equations I: Basic Theory*, 2nd ed., Springer (2010),
  Chapter 3, DOI: 10.1007/978-1-4419-7055-8.
* R. Courant and D. Hilbert, *Methods of Mathematical Physics, Vol. II*, Wiley (1954), Chapter VI,
  DOI: 10.1002/9783527617234.
-/

public section

noncomputable section

open Complex Distribution Filter Function LineDeriv MeasureTheory Metric Set TopologicalSpace
  Topology WithLp
open scoped ContDiff Distributions ENNReal RealInnerProductSpace

namespace PaperLib

/-! ### Spacetime carrier and acoustic wave operators -/

section AcousticOperators

/-- Euclidean `(n + 1)`-dimensional spacetime `WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)` carrying
the canonical product inner product `⟪(x, t), (y, s)⟫ = ⟪x, y⟫ + t * s`. -/
abbrev Spacetime (n : ℕ) : Type := WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)

/-- The `i`-th spatial coordinate unit vector `(e_i, 0)` in `Spacetime n`. -/
@[expose]
def spacetimeBasisSpatial {n : ℕ} (i : Fin n) : Spacetime n :=
  toLp 2 (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))

/-- The temporal unit vector `(0, 1)` in `Spacetime n`. -/
@[expose]
def spacetimeBasisTime {n : ℕ} : Spacetime n :=
  toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))

/-- The spatial component of the `i`-th spatial basis vector is `e_i`. -/
@[simp, grind =]
theorem spacetimeBasisSpatial_fst {n : ℕ} (i : Fin n) :
    (spacetimeBasisSpatial i).fst = EuclideanSpace.single i (1 : ℝ) := rfl

/-- The temporal component of any spatial basis vector is `0`. -/
@[simp, grind =]
theorem spacetimeBasisSpatial_snd {n : ℕ} (i : Fin n) :
    (spacetimeBasisSpatial i).snd = 0 := rfl

/-- The spatial component of the temporal basis vector is `0`. -/
@[simp, grind =]
theorem spacetimeBasisTime_fst {n : ℕ} :
    (spacetimeBasisTime (n := n)).fst = 0 := rfl

/-- The temporal component of the temporal basis vector is `1`. -/
@[simp, grind =]
theorem spacetimeBasisTime_snd (n : ℕ) :
    (spacetimeBasisTime (n := n)).snd = 1 := rfl

/-- Inner product with the `i`-th spatial basis vector extracts the `i`-th spatial coordinate. -/
@[grind =]
theorem inner_spacetimeBasisSpatial {n : ℕ} (i : Fin n) (q : Spacetime n) :
    ⟪spacetimeBasisSpatial i, q⟫ = q.fst i := by
  rw [WithLp.prod_inner_apply]
  simp [spacetimeBasisSpatial, EuclideanSpace.inner_single_left]

/-- Inner product with the temporal basis vector extracts the time coordinate. -/
@[grind =]
theorem inner_spacetimeBasisTime {n : ℕ} (q : Spacetime n) :
    ⟪spacetimeBasisTime, q⟫ = q.snd := by
  rw [WithLp.prod_inner_apply]
  simp [spacetimeBasisTime]

/-- Distributional second-order acoustic wave operator
`ℒ_{A,b,c} U = ∂_t^2 U - ∑_{i,j} a_{ij}(x) ∂_i ∂_j U - ∑_i b_i(x) ∂_i U - c(x) U`
on `𝓓'((⊤ : Opens (Spacetime n)), ℂ)`. -/
@[expose]
def acousticWaveOpDist {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ}
    (_hA : ∀ i j : Fin n, ContDiff ℝ ∞ (fun x ↦ A x i j))
    (_hb : ∀ i : Fin n, ContDiff ℝ ∞ (fun x ↦ b x i))
    (_hc : ContDiff ℝ ∞ c)
    (U : 𝓓'((⊤ : Opens (Spacetime n)), ℂ)) : 𝓓'((⊤ : Opens (Spacetime n)), ℂ) :=
  ∂_{(spacetimeBasisTime (n := n))} (∂_{(spacetimeBasisTime (n := n))} U) -
    ∑ i : Fin n, ∑ j : Fin n,
      Distribution.smulLeftCLM (⊤ : Opens (Spacetime n)) ℂ ⊤
        ((fun x ↦ A x i j) ∘ WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
        (∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial j} U)) -
    ∑ i : Fin n,
      Distribution.smulLeftCLM (⊤ : Opens (Spacetime n)) ℂ ⊤
        ((fun x ↦ b x i) ∘ WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
        (∂_{spacetimeBasisSpatial i} U) -
    Distribution.smulLeftCLM (⊤ : Opens (Spacetime n)) ℂ ⊤
      (c ∘ WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
      U

/-- Pointwise evaluation of `PaperLib.acousticWaveOpDist` on a real test function. -/
theorem acousticWaveOpDist_apply {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ∀ i j : Fin n, ContDiff ℝ ∞ (fun x ↦ A x i j))
    (hb : ∀ i : Fin n, ContDiff ℝ ∞ (fun x ↦ b x i))
    (hc : ContDiff ℝ ∞ c)
    (U : 𝓓'((⊤ : Opens (Spacetime n)), ℂ)) (φ : 𝓓((⊤ : Opens (Spacetime n)), ℝ)) :
    acousticWaveOpDist hA hb hc U φ =
      (∂_{(spacetimeBasisTime (n := n))} (∂_{(spacetimeBasisTime (n := n))} U)) φ -
        ∑ i : Fin n, ∑ j : Fin n,
          (Distribution.smulLeftCLM (⊤ : Opens (Spacetime n)) ℂ ⊤
            ((fun x ↦ A x i j) ∘ WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
            (∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial j} U))) φ -
        ∑ i : Fin n,
          (Distribution.smulLeftCLM (⊤ : Opens (Spacetime n)) ℂ ⊤
            ((fun x ↦ b x i) ∘ WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
            (∂_{spacetimeBasisSpatial i} U)) φ -
        (Distribution.smulLeftCLM (⊤ : Opens (Spacetime n)) ℂ ⊤
          (c ∘ WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ) U) φ := by
  rw [acousticWaveOpDist]
  simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply]

/-- The distributional acoustic wave operator maps `0` to `0`. -/
@[simp]
theorem acousticWaveOpDist_zero {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ∀ i j : Fin n, ContDiff ℝ ∞ (fun x ↦ A x i j))
    (hb : ∀ i : Fin n, ContDiff ℝ ∞ (fun x ↦ b x i))
    (hc : ContDiff ℝ ∞ c) :
    acousticWaveOpDist hA hb hc 0 = 0 := by
  simp [acousticWaveOpDist]

/-- Additivity of the distributional acoustic wave operator. -/
@[simp]
theorem acousticWaveOpDist_add {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ∀ i j : Fin n, ContDiff ℝ ∞ (fun x ↦ A x i j))
    (hb : ∀ i : Fin n, ContDiff ℝ ∞ (fun x ↦ b x i))
    (hc : ContDiff ℝ ∞ c)
    (U V : 𝓓'((⊤ : Opens (Spacetime n)), ℂ)) :
    acousticWaveOpDist hA hb hc (U + V) =
      acousticWaveOpDist hA hb hc U + acousticWaveOpDist hA hb hc V := by
  ext φ
  simp only [acousticWaveOpDist, lineDerivOp_add, map_add, add_apply, sub_apply,
    FunLike.coe_sum, Finset.sum_apply, Finset.sum_add_distrib]
  abel

/-- Real scalar homogeneity of the distributional acoustic wave operator. -/
@[simp]
theorem acousticWaveOpDist_smul {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ∀ i j : Fin n, ContDiff ℝ ∞ (fun x ↦ A x i j))
    (hb : ∀ i : Fin n, ContDiff ℝ ∞ (fun x ↦ b x i))
    (hc : ContDiff ℝ ∞ c)
    (r : ℝ) (U : 𝓓'((⊤ : Opens (Spacetime n)), ℂ)) :
    acousticWaveOpDist hA hb hc (r • U) = r • acousticWaveOpDist hA hb hc U := by
  ext φ
  simp only [acousticWaveOpDist, lineDerivOp_smul, map_smul, sub_apply, smul_apply,
    FunLike.coe_sum, Finset.sum_apply, Complex.real_smul, mul_sub, Finset.mul_sum]

/-- Negation compatibility of the distributional acoustic wave operator. -/
@[simp]
theorem acousticWaveOpDist_neg {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ∀ i j : Fin n, ContDiff ℝ ∞ (fun x ↦ A x i j))
    (hb : ∀ i : Fin n, ContDiff ℝ ∞ (fun x ↦ b x i))
    (hc : ContDiff ℝ ∞ c)
    (U : 𝓓'((⊤ : Opens (Spacetime n)), ℂ)) :
    acousticWaveOpDist hA hb hc (-U) = -acousticWaveOpDist hA hb hc U := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← acousticWaveOpDist_add, neg_add_cancel, acousticWaveOpDist_zero]

/-- Subtraction compatibility of the distributional acoustic wave operator. -/
@[simp]
theorem acousticWaveOpDist_sub {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ∀ i j : Fin n, ContDiff ℝ ∞ (fun x ↦ A x i j))
    (hb : ∀ i : Fin n, ContDiff ℝ ∞ (fun x ↦ b x i))
    (hc : ContDiff ℝ ∞ c)
    (U V : 𝓓'((⊤ : Opens (Spacetime n)), ℂ)) :
    acousticWaveOpDist hA hb hc (U - V) =
      acousticWaveOpDist hA hb hc U - acousticWaveOpDist hA hb hc V := by
  rw [sub_eq_add_neg, acousticWaveOpDist_add, acousticWaveOpDist_neg, sub_eq_add_neg]

/-- Classical pointwise second-order acoustic wave operator
`(ℒ_{A,b,c} u)(x, t) = ∂_t^2 u(x, t) - ℰ_{A,b,c}(u(·, t))(x)` on `Spacetime n`. -/
@[expose]
def acousticWaveOpClassical {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : Spacetime n → ℝ) (q : Spacetime n) : ℝ :=
  deriv (fun s ↦ deriv (fun r ↦ u (toLp 2 (q.fst, r))) s) q.snd -
    TauCeti.PDE.nonDivergenceOp A b c (fun y ↦ u (toLp 2 (y, q.snd))) q.fst

/-- Pointwise evaluation of `PaperLib.acousticWaveOpClassical`. -/
theorem acousticWaveOpClassical_apply {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : Spacetime n → ℝ) (q : Spacetime n) :
    acousticWaveOpClassical A b c u q =
      deriv (fun s ↦ deriv (fun r ↦ u (toLp 2 (q.fst, r))) s) q.snd -
        TauCeti.PDE.nonDivergenceOp A b c (fun y ↦ u (toLp 2 (y, q.snd))) q.fst := rfl

private lemma dsupport_sub_subset' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens E} (T₁ T₂ : 𝓓'(Ω, ℂ)) :
    dsupport (⇑(T₁ - T₂ : 𝓓'(Ω, ℂ))) ⊆ dsupport T₁ ∪ dsupport T₂ := by
  rw [← compl_subset_compl]
  intro x hx
  rw [mem_compl_iff, Set.mem_union, not_or, notMem_dsupport_iff, notMem_dsupport_iff] at hx
  obtain ⟨⟨s₁, h1, ho1, hx1⟩, ⟨s₂, h2, ho2, hx2⟩⟩ := hx
  rw [mem_compl_iff, notMem_dsupport_iff]
  refine ⟨s₁ ∩ s₂, fun φ hφ ↦ ?_, ho1.inter ho2, hx1, hx2⟩
  simp [h1 φ (hφ.trans inter_subset_left), h2 φ (hφ.trans inter_subset_right)]

private lemma dsupport_sum_subset' {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens E} (s : Finset ι) (T : ι → 𝓓'(Ω, ℂ))
    {S : Set E} (hS : ∀ i ∈ s, dsupport (T i) ⊆ S) :
    dsupport (⇑(∑ i ∈ s, T i : 𝓓'(Ω, ℂ))) ⊆ S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have h0 : dsupport ⇑(0 : 𝓓'(Ω, ℂ)) = ∅ := (Distribution.dsupport_eq_empty_iff _).mpr rfl
    rw [h0]
    exact Set.empty_subset S
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Distribution.dsupport_add_subset _ _).trans <| Set.union_subset
      (hS a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi))

/-- Support locality of the distributional acoustic wave operator:
`supp (ℒ_{A,b,c} U) ⊆ supp U`. -/
theorem dsupport_acousticWaveOpDist_subset {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ∀ i j : Fin n, ContDiff ℝ ∞ (fun x ↦ A x i j))
    (hb : ∀ i : Fin n, ContDiff ℝ ∞ (fun x ↦ b x i))
    (hc : ContDiff ℝ ∞ c)
    (U : 𝓓'((⊤ : Opens (Spacetime n)), ℂ)) :
    dsupport (acousticWaveOpDist hA hb hc U) ⊆ dsupport U := by
  rw [acousticWaveOpDist]
  have h1 : dsupport ⇑(∂_{(spacetimeBasisTime (n := n))} (∂_{(spacetimeBasisTime (n := n))} U) :
      𝓓'((⊤ : Opens (Spacetime n)), ℂ)) ⊆ dsupport U :=
    (Distribution.dsupport_lineDerivOp_subset _).trans (Distribution.dsupport_lineDerivOp_subset _)
  have h2 : dsupport ⇑(∑ i : Fin n, ∑ j : Fin n,
      Distribution.smulLeftCLM (⊤ : Opens (Spacetime n)) ℂ ⊤
        ((fun x ↦ A x i j) ∘ WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
        (∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial j} U))) ⊆ dsupport U :=
    dsupport_sum_subset' Finset.univ _ fun i _ ↦
      dsupport_sum_subset' Finset.univ _ fun j _ ↦
        (Distribution.dsupport_smulLeftCLM_subset_inter _ _).trans <|
          Set.inter_subset_right.trans <|
            (Distribution.dsupport_lineDerivOp_subset _).trans
              (Distribution.dsupport_lineDerivOp_subset _)
  have h3 : dsupport ⇑(∑ i : Fin n,
      Distribution.smulLeftCLM (⊤ : Opens (Spacetime n)) ℂ ⊤
        ((fun x ↦ b x i) ∘ WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
        (∂_{spacetimeBasisSpatial i} U)) ⊆ dsupport U :=
    dsupport_sum_subset' Finset.univ _ fun i _ ↦
      (Distribution.dsupport_smulLeftCLM_subset_inter _ _).trans <|
        Set.inter_subset_right.trans (Distribution.dsupport_lineDerivOp_subset _)
  have h4 : dsupport ⇑(Distribution.smulLeftCLM (⊤ : Opens (Spacetime n)) ℂ ⊤
      (c ∘ WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ) U) ⊆ dsupport U :=
    (Distribution.dsupport_smulLeftCLM_subset_inter _ _).trans Set.inter_subset_right
  refine (dsupport_sub_subset' _ _).trans (Set.union_subset ?_ h4)
  refine (dsupport_sub_subset' _ _).trans (Set.union_subset ?_ h3)
  exact (dsupport_sub_subset' _ _).trans (Set.union_subset h1 h2)

private lemma waveFrontSet_sum_subset_set {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Opens E} (s : Finset ι)
    (T : ι → 𝓓'(Ω, ℂ)) {S : Set (E × E)} (hS : ∀ i ∈ s, (T i).waveFrontSet ⊆ S) :
    (∑ i ∈ s, T i).waveFrontSet ⊆ S :=
  (Distribution.waveFrontSet_sum_subset s T).trans (Set.iUnion₂_subset hS)

/-- Wavefront microlocality of the distributional acoustic wave operator:
`WF(ℒ_{A,b,c} U) ⊆ WF(U)`. -/
theorem waveFrontSet_acousticWaveOpDist_subset {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ∀ i j : Fin n, ContDiff ℝ ∞ (fun x ↦ A x i j))
    (hb : ∀ i : Fin n, ContDiff ℝ ∞ (fun x ↦ b x i))
    (hc : ContDiff ℝ ∞ c)
    (U : 𝓓'((⊤ : Opens (Spacetime n)), ℂ)) :
    (acousticWaveOpDist hA hb hc U).waveFrontSet ⊆ U.waveFrontSet := by
  rw [acousticWaveOpDist]
  have h1 : (∂_{(spacetimeBasisTime (n := n))}
      (∂_{(spacetimeBasisTime (n := n))} U)).waveFrontSet ⊆ U.waveFrontSet :=
    (Distribution.waveFrontSet_lineDerivOp_subset _ _).trans
      (Distribution.waveFrontSet_lineDerivOp_subset _ _)
  have h2 : (∑ i : Fin n, ∑ j : Fin n,
      Distribution.smulLeftCLM (⊤ : Opens (Spacetime n)) ℂ ⊤
        ((fun x ↦ A x i j) ∘ WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
        (∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial j} U))).waveFrontSet ⊆
      U.waveFrontSet :=
    waveFrontSet_sum_subset_set Finset.univ _ fun i _ ↦
      waveFrontSet_sum_subset_set Finset.univ _ fun j _ ↦
        (Distribution.waveFrontSet_smulLeftCLM_subset _
          ((hA i j).comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).contDiff)).trans <|
          Set.inter_subset_left.trans <|
            (Distribution.waveFrontSet_lineDerivOp_subset _ _).trans
              (Distribution.waveFrontSet_lineDerivOp_subset _ _)
  have h3 : (∑ i : Fin n,
      Distribution.smulLeftCLM (⊤ : Opens (Spacetime n)) ℂ ⊤
        ((fun x ↦ b x i) ∘ WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
        (∂_{spacetimeBasisSpatial i} U)).waveFrontSet ⊆ U.waveFrontSet :=
    waveFrontSet_sum_subset_set Finset.univ _ fun i _ ↦
      (Distribution.waveFrontSet_smulLeftCLM_subset _
        ((hb i).comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).contDiff)).trans <|
        Set.inter_subset_left.trans (Distribution.waveFrontSet_lineDerivOp_subset _ _)
  have h4 : (Distribution.smulLeftCLM (⊤ : Opens (Spacetime n)) ℂ ⊤
      (c ∘ WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ) U).waveFrontSet ⊆
      U.waveFrontSet :=
    (Distribution.waveFrontSet_smulLeftCLM_subset _
      (hc.comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).contDiff)).trans
      Set.inter_subset_left
  refine (Distribution.waveFrontSet_sub_subset _ _).trans (Set.union_subset ?_ h4)
  refine (Distribution.waveFrontSet_sub_subset _ _).trans (Set.union_subset ?_ h3)
  exact (Distribution.waveFrontSet_sub_subset _ _).trans (Set.union_subset h1 h2)

end AcousticOperators

/-! ### Classical agreement on smooth open regions -/

section ClassicalAgreement

private abbrev En (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Mn (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private lemma spacetime_eta {n : ℕ} (q : Spacetime n) : toLp 2 (q.fst, q.snd) = q :=
  (WithLp.equiv 2 (En n × ℝ)).injective rfl

private lemma lineDeriv_spacetimeBasisTime_eq_deriv {n : ℕ} {u : Spacetime n → ℝ}
    {q : Spacetime n} (hu : DifferentiableAt ℝ u q) :
    lineDeriv ℝ u q spacetimeBasisTime = deriv (fun r ↦ u (toLp 2 (q.fst, r))) q.snd := by
  rw [hu.lineDeriv_eq_fderiv]
  have hγ : HasDerivAt (fun r : ℝ ↦ toLp 2 (q.fst, r)) spacetimeBasisTime q.snd := by
    have h1 : HasDerivAt (fun r : ℝ ↦ (q.fst, r)) ((0 : En n), (1 : ℝ)) q.snd :=
      (hasDerivAt_const q.snd q.fst).prodMk (hasDerivAt_id q.snd)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ (En n) ℝ).symm.hasFDerivAt.comp_hasDerivAt
      q.snd h1
  simpa [Function.comp_def] using (hu.hasFDerivAt.comp_hasDerivAt q.snd hγ).deriv.symm

private lemma lineDeriv_spacetimeBasisSpatial_eq_fderiv {n : ℕ} {u : Spacetime n → ℝ}
    {q : Spacetime n} (i : Fin n) (hu : DifferentiableAt ℝ u q) :
    lineDeriv ℝ u q (spacetimeBasisSpatial i) =
      fderiv ℝ (fun y ↦ u (toLp 2 (y, q.snd))) q.fst (EuclideanSpace.single i 1) := by
  rw [hu.lineDeriv_eq_fderiv]
  let ι : En n →L[ℝ] Spacetime n :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (En n) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (En n) ℝ)
  have hγ : HasFDerivAt (fun y : En n ↦ toLp 2 (y, q.snd)) ι q.fst := by
    have h1 : HasFDerivAt (fun y : En n ↦ (y, q.snd)) (ContinuousLinearMap.inl ℝ (En n) ℝ) q.fst :=
      (hasFDerivAt_id q.fst).prodMk (hasFDerivAt_const q.snd q.fst)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ (En n) ℝ).symm.hasFDerivAt.comp q.fst h1
  have hcomp : fderiv ℝ (fun y : En n ↦ u (toLp 2 (y, q.snd))) q.fst = (fderiv ℝ u q).comp ι :=
    (hu.hasFDerivAt.comp q.fst hγ).fderiv
  rw [hcomp, ContinuousLinearMap.comp_apply]
  rfl

private lemma contDiffOn_lineDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsOpen W) {u : E → ℝ} (hu : ContDiffOn ℝ ∞ u W) (v : E) :
    ContDiffOn ℝ ∞ (fun z ↦ lineDeriv ℝ u z v) W := by
  intro z hz
  have huat : ContDiffAt ℝ ∞ u z := hu.contDiffAt (hW.mem_nhds hz)
  have hev : (fun y ↦ lineDeriv ℝ u y v) =ᶠ[𝓝 z] fun y ↦ fderiv ℝ u y v := by
    filter_upwards [hW.mem_nhds hz] with y hy
    exact ((hu.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)).lineDeriv_eq_fderiv
  have h1 : ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ u y v) z :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp z (huat.fderiv_right (by simp))
  exact (h1.congr_of_eventuallyEq hev).contDiffWithinAt

private lemma acousticWaveOpClassical_eq_lineDeriv {n : ℕ}
    {A : En n → Mn n} {b : En n → En n} {c : En n → ℝ}
    {u : Spacetime n → ℝ} {W : Set (Spacetime n)}
    (hW : IsOpen W) (hu : ContDiffOn ℝ ∞ u W) {q : Spacetime n} (hq : q ∈ W) :
    acousticWaveOpClassical A b c u q =
      lineDeriv ℝ (fun z ↦ lineDeriv ℝ u z spacetimeBasisTime) q spacetimeBasisTime -
      ∑ i : Fin n, ∑ j : Fin n,
        A q.fst i j *
          lineDeriv ℝ (fun z ↦ lineDeriv ℝ u z (spacetimeBasisSpatial j)) q
            (spacetimeBasisSpatial i) -
      ∑ i : Fin n,
        b q.fst i * lineDeriv ℝ u q (spacetimeBasisSpatial i) -
      c q.fst * u q := by
  have huat : ContDiffAt ℝ ∞ u q := hu.contDiffAt (hW.mem_nhds hq)
  have hdiff_ev : ∀ᶠ z in 𝓝 q, DifferentiableAt ℝ u z := by
    filter_upwards [hW.mem_nhds hq] with z hz
    exact (hu.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)
  have hline_diff : ∀ v : Spacetime n, DifferentiableAt ℝ (fun z ↦ lineDeriv ℝ u z v) q :=
    fun v ↦
      ((contDiffOn_lineDeriv hW hu v).contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)
  have ht2 : deriv (fun s ↦ deriv (fun r ↦ u (toLp 2 (q.fst, r))) s) q.snd =
      lineDeriv ℝ (fun z ↦ lineDeriv ℝ u z spacetimeBasisTime) q spacetimeBasisTime := by
    rw [lineDeriv_spacetimeBasisTime_eq_deriv (hline_diff spacetimeBasisTime)]
    have hev_s : (fun s ↦ deriv (fun r ↦ u (toLp 2 (q.fst, r))) s) =ᶠ[𝓝 q.snd]
        fun s ↦ lineDeriv ℝ u (toLp 2 (q.fst, s)) spacetimeBasisTime := by
      have hcont : ContinuousAt (fun s : ℝ ↦ toLp 2 (q.fst, s)) q.snd := by fun_prop
      filter_upwards [hcont.eventually hdiff_ev] with s hs
      exact (lineDeriv_spacetimeBasisTime_eq_deriv hs).symm
    exact hev_s.deriv_eq
  have hnd : TauCeti.PDE.nonDivergenceOp A b c (fun y ↦ u (toLp 2 (y, q.snd))) q.fst =
      (∑ i : Fin n, ∑ j : Fin n,
        A q.fst i j *
          lineDeriv ℝ (fun z ↦ lineDeriv ℝ u z (spacetimeBasisSpatial j)) q
            (spacetimeBasisSpatial i)) +
      (∑ i : Fin n, b q.fst i * lineDeriv ℝ u q (spacetimeBasisSpatial i)) +
      c q.fst * u q := by
    rw [TauCeti.PDE.nonDivergenceOp_apply, spacetime_eta q]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      have hslice_c2 : ContDiffAt ℝ 2 (fun y ↦ u (toLp 2 (y, q.snd))) q.fst := by
        have hmap : ContDiffAt ℝ ∞ (fun y : En n ↦ toLp 2 (y, q.snd)) q.fst :=
          ((WithLp.prodContinuousLinearEquiv 2 ℝ (En n) ℝ).symm.contDiff.comp
            (contDiff_id.prodMk contDiff_const)).contDiffAt
        exact (huat.comp q.fst hmap).of_le (by simp)
      have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ u (toLp 2 (w, q.snd)))) q.fst :=
        (hslice_c2.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
      let ejCLM : (En n →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
      have happ : fderiv ℝ (fun y : En n ↦ fderiv ℝ (fun w ↦ u (toLp 2 (w, q.snd))) y
            (EuclideanSpace.single j 1)) q.fst =
          ejCLM.comp (fderiv ℝ (fderiv ℝ (fun w ↦ u (toLp 2 (w, q.snd)))) q.fst) :=
        (ejCLM.hasFDerivAt.comp q.fst hdiff_fd.hasFDerivAt).fderiv
      have hLHS : fderiv ℝ (fderiv ℝ (fun y ↦ u (toLp 2 (y, q.snd)))) q.fst
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          fderiv ℝ (fun y : En n ↦ fderiv ℝ (fun w ↦ u (toLp 2 (w, q.snd))) y
            (EuclideanSpace.single j 1)) q.fst (EuclideanSpace.single i 1) := by
        rw [happ, ContinuousLinearMap.comp_apply]
        rfl
      rw [hLHS]
      have hev_y : (fun y : En n ↦ fderiv ℝ (fun w ↦ u (toLp 2 (w, q.snd))) y
            (EuclideanSpace.single j 1)) =ᶠ[𝓝 q.fst]
          fun y : En n ↦ lineDeriv ℝ u (toLp 2 (y, q.snd)) (spacetimeBasisSpatial j) := by
        have hcont : ContinuousAt (fun y : En n ↦ toLp 2 (y, q.snd)) q.fst := by fun_prop
        filter_upwards [hcont.eventually hdiff_ev] with y hy
        exact (lineDeriv_spacetimeBasisSpatial_eq_fderiv j hy).symm
      rw [hev_y.fderiv_eq,
        ← lineDeriv_spacetimeBasisSpatial_eq_fderiv i (hline_diff (spacetimeBasisSpatial j))]
    · have hbasis : b q.fst = ∑ i : Fin n, (b q.fst i) • EuclideanSpace.single i (1 : ℝ) := by
        ext k
        simp [Pi.single_apply]
      conv_lhs => rw [hbasis]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul,
        lineDeriv_spacetimeBasisSpatial_eq_fderiv i (huat.differentiableAt (by simp))]
  change deriv (fun s ↦ deriv (fun r ↦ u (toLp 2 (q.fst, r))) s) q.snd -
    TauCeti.PDE.nonDivergenceOp A b c (fun y ↦ u (toLp 2 (y, q.snd))) q.fst = _
  rw [ht2, hnd]
  ring

private lemma integral_smul_lineDeriv_eq_neg_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {W : Set E} (hW : IsOpen W) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f W)
    (v : E) {φ : 𝓓((⊤ : Opens E), ℝ)} (hφ : tsupport φ ⊆ W) :
    ∫ z, (∂_{v} φ z) * f z ∂μ = -(∫ z, φ z * lineDeriv ℝ f z v ∂μ) := by
  obtain ⟨f₀, hf₀, -, -, -, hf₀_eq⟩ :=
    hf.exists_contDiff_eventuallyEq_on_isCompact φ.hasCompactSupport.isCompact hW hφ
  have h1 : ∀ z, (∂_{v} φ z) * f z = fderiv ℝ (φ : E → ℝ) z v * f₀ z := fun z ↦ by
    rw [TestFunction.lineDerivOp_apply_eq_fderiv]
    by_cases hz : z ∈ tsupport φ
    · rw [(hf₀_eq z hz).self_of_nhds]
    · simp [fderiv_of_notMem_tsupport ℝ hz]
  have h2 : ∀ z, φ z * lineDeriv ℝ f z v = φ z * fderiv ℝ f₀ z v := fun z ↦ by
    by_cases hz : z ∈ tsupport φ
    · have hev := hf₀_eq z hz
      have hfd : fderiv ℝ f₀ z = fderiv ℝ f z := hev.fderiv_eq
      have hd0 : DifferentiableAt ℝ f₀ z := (hf₀.differentiable (by simp)) z
      have hd : DifferentiableAt ℝ f z := hd0.congr_of_eventuallyEq hev.symm
      rw [hd.lineDeriv_eq_fderiv, hfd]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  simp_rw [h1, h2]
  have hφ_c1 : ContDiff ℝ (1 : ℕ∞) (φ : E → ℝ) := φ.contDiff.of_le (by simp)
  have hf₀_c1 : ContDiff ℝ (1 : ℕ∞) f₀ := hf₀.of_le (by simp)
  have h_int1 : Integrable (fun z ↦ fderiv ℝ (φ : E → ℝ) z v * f₀ z) μ :=
    (((hφ_c1.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hf₀.continuous).integrable_of_hasCompactSupport
        ((φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v).mul_right)
  have h_int2 : Integrable (fun z ↦ φ z * fderiv ℝ f₀ z v) μ :=
    (φ.contDiff.continuous.mul
      ((hf₀_c1.continuous_fderiv (by simp)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
  have h_int3 : Integrable (fun z ↦ φ z * f₀ z) μ :=
    (φ.contDiff.continuous.mul hf₀.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_right
  exact neg_eq_iff_eq_neg.mp (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ)
    (v := v) (f := fun z ↦ φ z) (g := f₀) h_int1 h_int2 h_int3
    (fun z _ ↦ (φ.contDiff.differentiable (by simp) z))
    (fun z _ ↦ (hf₀.differentiable (by simp) z))).symm

private lemma integrable_mul_of_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {W : Set E} (hW : IsOpen W) {f : E → ℝ} (hf : ContinuousOn f W)
    {φ : 𝓓((⊤ : Opens E), ℝ)} (hφ : tsupport φ ⊆ W) :
    Integrable (fun z ↦ φ z * f z) μ := by
  have hcont : Continuous (fun z ↦ φ z * f z) := by
    refine continuous_iff_continuousAt.mpr fun z ↦ ?_
    by_cases hz : z ∈ W
    · exact φ.contDiff.continuous.continuousAt.mul (hf.continuousAt (hW.mem_nhds hz))
    · refine ContinuousAt.congr (f := fun _ : E ↦ (0 : ℝ)) continuousAt_const ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hz (hφ h)] with y hy
      simp [hy]
  exact hcont.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right

/-- On an open set `W ⊆ Spacetime n` where `U` agrees with a smooth real-valued function `u`, the
distributional acoustic wave operator pairs with every test function supported in `W` via the
classical operator `acousticWaveOpClassical A b c u`. -/
theorem acousticWaveOpDist_apply_of_eq_integral_contDiffOn {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ∀ i j : Fin n, ContDiff ℝ ∞ (fun x ↦ A x i j))
    (hb : ∀ i : Fin n, ContDiff ℝ ∞ (fun x ↦ b x i))
    (hc : ContDiff ℝ ∞ c)
    {U : 𝓓'((⊤ : Opens (Spacetime n)), ℂ)} {W : Set (Spacetime n)} (hW : IsOpen W)
    {u : Spacetime n → ℝ} (hu : ContDiffOn ℝ ∞ u W)
    (hU : ∀ φ : 𝓓((⊤ : Opens (Spacetime n)), ℝ), tsupport φ ⊆ W →
      U φ = ∫ z, (φ z : ℂ) * (u z : ℂ))
    {φ : 𝓓((⊤ : Opens (Spacetime n)), ℝ)} (hφ : tsupport φ ⊆ W) :
    acousticWaveOpDist hA hb hc U φ =
      ∫ z, (φ z : ℂ) * (acousticWaveOpClassical A b c u z : ℂ) := by
  have hU_real : ∀ ψ : 𝓓((⊤ : Opens (Spacetime n)), ℝ), tsupport ψ ⊆ W →
      U ψ = ((∫ z : Spacetime n, ψ z * u z : ℝ) : ℂ) := fun ψ hψ ↦ by
    rw [hU ψ hψ]
    have hcast : (∫ z : Spacetime n, ((ψ z * u z : ℝ) : ℂ)) =
        ((∫ z : Spacetime n, ψ z * u z : ℝ) : ℂ) := integral_ofReal
    simpa [Complex.ofReal_mul] using hcast
  have hline_cinf : ∀ v : Spacetime n, ContDiffOn ℝ ∞ (fun z ↦ lineDeriv ℝ u z v) W :=
    contDiffOn_lineDeriv hW hu
  have hline1 : ∀ (v : Spacetime n) (ψ : 𝓓((⊤ : Opens (Spacetime n)), ℝ)), tsupport ψ ⊆ W →
      (∂_{v} U) ψ = ((∫ z : Spacetime n, ψ z * lineDeriv ℝ u z v : ℝ) : ℂ) := fun v ψ hψ ↦ by
    rw [lineDerivOp_apply_apply, map_neg,
      hU_real (∂_{v} ψ) ((TestFunction.tsupport_lineDerivOp_subset ψ v).trans hψ),
      integral_smul_lineDeriv_eq_neg_of_contDiffOn volume hW hu v hψ, Complex.ofReal_neg, neg_neg]
  have hline2 : ∀ (v w : Spacetime n) (ψ : 𝓓((⊤ : Opens (Spacetime n)), ℝ)), tsupport ψ ⊆ W →
      (∂_{v} (∂_{w} U)) ψ =
        ((∫ z : Spacetime n, ψ z * lineDeriv ℝ (fun y ↦ lineDeriv ℝ u y w) z v : ℝ) : ℂ) :=
    fun v w ψ hψ ↦ by
      rw [lineDerivOp_apply_apply, map_neg,
        hline1 w (∂_{v} ψ) ((TestFunction.tsupport_lineDerivOp_subset ψ v).trans hψ),
        integral_smul_lineDeriv_eq_neg_of_contDiffOn volume hW (hline_cinf w) v hψ,
        Complex.ofReal_neg, neg_neg]
  have hsmul_supp : ∀ {g : Spacetime n → ℝ} (_ : ContDiff ℝ ∞ g),
      tsupport (TestFunction.smulLeftCLM (⊤ : Opens (Spacetime n)) ℝ (⊤ : ℕ∞) g φ) ⊆ W :=
    fun {g} hg ↦ by
    have heq : (⇑(TestFunction.smulLeftCLM (⊤ : Opens (Spacetime n)) ℝ (⊤ : ℕ∞) g φ) :
        Spacetime n → ℝ) = fun z ↦ g z * φ z :=
      funext fun z ↦ by simp [TestFunction.smulLeftCLM_apply_apply hg]
    rw [heq]
    exact tsupport_mul_subset_right.trans hφ
  have ht_term : (∂_{(spacetimeBasisTime (n := n))}
      (∂_{(spacetimeBasisTime (n := n))} U)) φ =
      ((∫ z : Spacetime n, φ z * lineDeriv ℝ (fun y ↦ lineDeriv ℝ u y spacetimeBasisTime) z
        spacetimeBasisTime : ℝ) : ℂ) :=
    hline2 spacetimeBasisTime spacetimeBasisTime φ hφ
  have hA_term : ∀ i j : Fin n,
      Distribution.smulLeftCLM (⊤ : Opens (Spacetime n)) ℂ ⊤
        ((fun x ↦ A x i j) ∘ WithLp.fstL 2 ℝ (En n) ℝ)
        (∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial j} U)) φ =
      ((∫ z : Spacetime n, φ z * (A z.fst i j *
        lineDeriv ℝ (fun y ↦ lineDeriv ℝ u y (spacetimeBasisSpatial j)) z
          (spacetimeBasisSpatial i)) : ℝ) : ℂ) := fun i j ↦ by
    have hg := (hA i j).comp (WithLp.fstL 2 ℝ (En n) ℝ).contDiff
    rw [Distribution.smulLeftCLM_apply_apply,
      hline2 (spacetimeBasisSpatial i) (spacetimeBasisSpatial j) _ (hsmul_supp hg)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [TestFunction.smulLeftCLM_apply_apply hg]
    change (A z.fst i j • φ z) * _ = _
    rw [smul_eq_mul]
    ring
  have hb_term : ∀ i : Fin n,
      Distribution.smulLeftCLM (⊤ : Opens (Spacetime n)) ℂ ⊤
        ((fun x ↦ b x i) ∘ WithLp.fstL 2 ℝ (En n) ℝ)
        (∂_{spacetimeBasisSpatial i} U) φ =
      ((∫ z : Spacetime n, φ z * (b z.fst i * lineDeriv ℝ u z (spacetimeBasisSpatial i)) : ℝ) :
        ℂ) := fun i ↦ by
    have hg := (hb i).comp (WithLp.fstL 2 ℝ (En n) ℝ).contDiff
    rw [Distribution.smulLeftCLM_apply_apply, hline1 (spacetimeBasisSpatial i) _ (hsmul_supp hg)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [TestFunction.smulLeftCLM_apply_apply hg]
    change (b z.fst i • φ z) * _ = _
    rw [smul_eq_mul]
    ring
  have hc_term :
      Distribution.smulLeftCLM (⊤ : Opens (Spacetime n)) ℂ ⊤
        (c ∘ WithLp.fstL 2 ℝ (En n) ℝ) U φ =
      ((∫ z : Spacetime n, φ z * (c z.fst * u z) : ℝ) : ℂ) := by
    have hg := hc.comp (WithLp.fstL 2 ℝ (En n) ℝ).contDiff
    rw [Distribution.smulLeftCLM_apply_apply, hU_real _ (hsmul_supp hg)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [TestFunction.smulLeftCLM_apply_apply hg]
    change (c z.fst • φ z) * u z = _
    rw [smul_eq_mul]
    ring
  have hint_t : Integrable (fun z ↦
      φ z * lineDeriv ℝ (fun y ↦ lineDeriv ℝ u y spacetimeBasisTime) z spacetimeBasisTime) volume :=
    integrable_mul_of_continuousOn volume hW
      (contDiffOn_lineDeriv hW (hline_cinf spacetimeBasisTime) spacetimeBasisTime).continuousOn hφ
  have hint_A : ∀ i j : Fin n, Integrable (fun z ↦ φ z * (A z.fst i j *
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ u y (spacetimeBasisSpatial j)) z
        (spacetimeBasisSpatial i))) volume := fun i j ↦
    integrable_mul_of_continuousOn volume hW
      (((hA i j).comp (WithLp.fstL 2 ℝ (En n) ℝ).contDiff).continuous.continuousOn.mul
        (contDiffOn_lineDeriv hW (hline_cinf (spacetimeBasisSpatial j))
          (spacetimeBasisSpatial i)).continuousOn) hφ
  have hint_b : ∀ i : Fin n, Integrable (fun z ↦
      φ z * (b z.fst i * lineDeriv ℝ u z (spacetimeBasisSpatial i))) volume := fun i ↦
    integrable_mul_of_continuousOn volume hW
      (((hb i).comp (WithLp.fstL 2 ℝ (En n) ℝ).contDiff).continuous.continuousOn.mul
        (hline_cinf (spacetimeBasisSpatial i)).continuousOn) hφ
  have hint_c : Integrable (fun z ↦ φ z * (c z.fst * u z)) volume :=
    integrable_mul_of_continuousOn volume hW
      ((hc.comp (WithLp.fstL 2 ℝ (En n) ℝ).contDiff).continuous.continuousOn.mul
        hu.continuousOn) hφ
  rw [acousticWaveOpDist]
  simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, ht_term, hA_term, hb_term, hc_term]
  have hreal_rhs : (∫ z : Spacetime n, (φ z : ℂ) * (acousticWaveOpClassical A b c u z : ℂ)) =
      ((∫ z : Spacetime n, φ z * acousticWaveOpClassical A b c u z : ℝ) : ℂ) := by
    have hcast : (∫ z : Spacetime n, ((φ z * acousticWaveOpClassical A b c u z : ℝ) : ℂ)) =
        ((∫ z : Spacetime n, φ z * acousticWaveOpClassical A b c u z : ℝ) : ℂ) := integral_ofReal
    simpa [Complex.ofReal_mul] using hcast
  rw [hreal_rhs, ← Complex.ofReal_sum]
  have hsumA_cast : (∑ i : Fin n, ∑ j : Fin n,
      ((∫ z : Spacetime n, φ z * (A z.fst i j *
        lineDeriv ℝ (fun y ↦ lineDeriv ℝ u y (spacetimeBasisSpatial j)) z
          (spacetimeBasisSpatial i)) : ℝ) : ℂ)) =
      ((∑ i : Fin n, ∑ j : Fin n, ∫ z : Spacetime n, φ z * (A z.fst i j *
        lineDeriv ℝ (fun y ↦ lineDeriv ℝ u y (spacetimeBasisSpatial j)) z
          (spacetimeBasisSpatial i)) : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_sum]
  rw [hsumA_cast, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub]
  congr 1
  have hsumA : (∑ i : Fin n, ∑ j : Fin n, ∫ z, φ z * (A z.fst i j *
        lineDeriv ℝ (fun y ↦ lineDeriv ℝ u y (spacetimeBasisSpatial j)) z
          (spacetimeBasisSpatial i))) =
      ∫ z, ∑ i : Fin n, ∑ j : Fin n, φ z * (A z.fst i j *
        lineDeriv ℝ (fun y ↦ lineDeriv ℝ u y (spacetimeBasisSpatial j)) z
          (spacetimeBasisSpatial i)) := by
    have h1 : ∀ i : Fin n, (∑ j : Fin n, ∫ z, φ z * (A z.fst i j *
          lineDeriv ℝ (fun y ↦ lineDeriv ℝ u y (spacetimeBasisSpatial j)) z
            (spacetimeBasisSpatial i))) =
        ∫ z, ∑ j : Fin n, φ z * (A z.fst i j *
          lineDeriv ℝ (fun y ↦ lineDeriv ℝ u y (spacetimeBasisSpatial j)) z
            (spacetimeBasisSpatial i)) := fun i ↦
      (integral_finsetSum Finset.univ fun j _ ↦ hint_A i j).symm
    simp_rw [h1]
    exact (integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_A i j).symm
  have hsumb : (∑ i : Fin n, ∫ z, φ z * (b z.fst i * lineDeriv ℝ u z (spacetimeBasisSpatial i))) =
      ∫ z, ∑ i : Fin n, φ z * (b z.fst i * lineDeriv ℝ u z (spacetimeBasisSpatial i)) :=
    (integral_finsetSum Finset.univ fun i _ ↦ hint_b i).symm
  have hint_A_sum : Integrable (fun z ↦ ∑ i : Fin n, ∑ j : Fin n, φ z * (A z.fst i j *
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ u y (spacetimeBasisSpatial j)) z
        (spacetimeBasisSpatial i))) volume :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_A i j
  have hint_tA : Integrable (fun z ↦
      φ z * lineDeriv ℝ (fun y ↦ lineDeriv ℝ u y spacetimeBasisTime) z spacetimeBasisTime -
      ∑ i : Fin n, ∑ j : Fin n, φ z * (A z.fst i j *
        lineDeriv ℝ (fun y ↦ lineDeriv ℝ u y (spacetimeBasisSpatial j)) z
          (spacetimeBasisSpatial i))) volume :=
    hint_t.sub hint_A_sum
  have hint_b_sum : Integrable (fun z ↦
      ∑ i : Fin n, φ z * (b z.fst i * lineDeriv ℝ u z (spacetimeBasisSpatial i))) volume :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_b i
  have hint_tAb : Integrable (fun z ↦
      (φ z * lineDeriv ℝ (fun y ↦ lineDeriv ℝ u y spacetimeBasisTime) z spacetimeBasisTime -
        ∑ i : Fin n, ∑ j : Fin n, φ z * (A z.fst i j *
          lineDeriv ℝ (fun y ↦ lineDeriv ℝ u y (spacetimeBasisSpatial j)) z
            (spacetimeBasisSpatial i))) -
      ∑ i : Fin n, φ z * (b z.fst i * lineDeriv ℝ u z (spacetimeBasisSpatial i))) volume :=
    hint_tA.sub hint_b_sum
  rw [hsumA, hsumb, ← integral_sub hint_t hint_A_sum, ← integral_sub hint_tA hint_b_sum,
    ← integral_sub hint_tAb hint_c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  by_cases hz : z ∈ W
  · rw [acousticWaveOpClassical_eq_lineDeriv hW hu hz, mul_sub, mul_sub, mul_sub, Finset.mul_sum,
      Finset.mul_sum]
    congr 1; congr 1; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  · have hφ0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (hφ h)
    simp [hφ0]

/-- On an open set `W ⊆ Spacetime n` where `U` agrees with a smooth real-valued function `u`, the
distributional wave equation `ℒ_{A,b,c} U = 0` on `W` is equivalent to the pointwise classical wave
equation `acousticWaveOpClassical A b c u z = 0` for all `z ∈ W`. -/
theorem isVanishingOn_acousticWaveOpDist_iff_of_eq_integral_contDiffOn {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ∀ i j : Fin n, ContDiff ℝ ∞ (fun x ↦ A x i j))
    (hb : ∀ i : Fin n, ContDiff ℝ ∞ (fun x ↦ b x i))
    (hc : ContDiff ℝ ∞ c)
    {U : 𝓓'((⊤ : Opens (Spacetime n)), ℂ)} {W : Set (Spacetime n)} (hW : IsOpen W)
    {u : Spacetime n → ℝ} (hu : ContDiffOn ℝ ∞ u W)
    (hU : ∀ φ : 𝓓((⊤ : Opens (Spacetime n)), ℝ), tsupport φ ⊆ W →
      U φ = ∫ z, (φ z : ℂ) * (u z : ℂ)) :
    IsVanishingOn (acousticWaveOpDist hA hb hc U) W ↔
      ∀ z ∈ W, acousticWaveOpClassical A b c u z = 0 := by
  constructor
  · intro hvan
    have hcont : ContinuousOn (acousticWaveOpClassical A b c u) W := by
      have h1 : ∀ v : Spacetime n, ContinuousOn (fun y ↦ lineDeriv ℝ u y v) W := fun v ↦
        (contDiffOn_lineDeriv hW hu v).continuousOn
      have h2 : ∀ v w : Spacetime n,
          ContinuousOn (fun y ↦ lineDeriv ℝ (fun q ↦ lineDeriv ℝ u q w) y v) W := fun v w ↦
        (contDiffOn_lineDeriv hW (contDiffOn_lineDeriv hW hu w) v).continuousOn
      have hform : ContinuousOn (fun y ↦
          lineDeriv ℝ (fun q ↦ lineDeriv ℝ u q spacetimeBasisTime) y spacetimeBasisTime -
          ∑ i : Fin n, ∑ j : Fin n,
            A y.fst i j *
              lineDeriv ℝ (fun q ↦ lineDeriv ℝ u q (spacetimeBasisSpatial j)) y
                (spacetimeBasisSpatial i) -
          ∑ i : Fin n, b y.fst i * lineDeriv ℝ u y (spacetimeBasisSpatial i) -
          c y.fst * u y) W :=
        (((h2 _ _).sub (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
          (((hA i j).comp (WithLp.fstL 2 ℝ (En n) ℝ).contDiff).continuous.continuousOn.mul
            (h2 _ _)))).sub (continuousOn_finsetSum _ fun i _ ↦
          (((hb i).comp (WithLp.fstL 2 ℝ (En n) ℝ).contDiff).continuous.continuousOn.mul
            (h1 _)))).sub
          (((hc.comp (WithLp.fstL 2 ℝ (En n) ℝ).contDiff).continuous.continuousOn).mul
            hu.continuousOn)
      exact hform.congr fun y hy ↦ acousticWaveOpClassical_eq_lineDeriv hW hu hy
    have hae := hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hcont.locallyIntegrableOn hW.measurableSet) fun ψ hψc hψk hψs ↦ by
        let φ : 𝓓((⊤ : Opens (Spacetime n)), ℝ) := ⟨ψ, hψc, hψk, subset_univ _⟩
        have h0 := hvan φ hψs
        rw [acousticWaveOpDist_apply_of_eq_integral_contDiffOn hA hb hc hW hu hU hψs] at h0
        have hcast : (∫ z : Spacetime n, ((ψ z * acousticWaveOpClassical A b c u z : ℝ) : ℂ)) =
            ((∫ z : Spacetime n, ψ z * acousticWaveOpClassical A b c u z : ℝ) : ℂ) :=
          integral_ofReal
        have h0' :
            ((∫ z : Spacetime n, ψ z * acousticWaveOpClassical A b c u z : ℝ) : ℂ) = 0 := by
          rw [← hcast]
          simpa [φ, Complex.ofReal_mul] using h0
        simpa [smul_eq_mul] using Complex.ofReal_eq_zero.mp h0'
    rw [← ae_restrict_iff' hW.measurableSet] at hae
    exact fun z hz ↦ Measure.eqOn_open_of_ae_eq hae hW hcont continuousOn_const hz
  · intro hcl φ hφ
    rw [acousticWaveOpDist_apply_of_eq_integral_contDiffOn hA hb hc hW hu hU hφ]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ W
    · simp [hcl z hz]
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hφ h)]

end ClassicalAgreement

/-! ### Heaviside step distribution and point-source impulse -/

section PointSourceImpulse

/-- The one-dimensional Heaviside step distribution `H : 𝓓'((⊤ : Opens ℝ), ℂ)` defined by
`H(ψ) = ∫_{0}^∞ ψ(t) dt`. -/
@[expose]
def heavisideDist : 𝓓'((⊤ : Opens ℝ), ℂ) :=
  Distribution.ofFun (⊤ : Opens ℝ) (Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℂ)))
    volume ⊤

private lemma locallyIntegrableOn_indicator_Ici :
    LocallyIntegrableOn (Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℂ)))
      ((⊤ : Opens ℝ) : Set ℝ) volume :=
  ((locallyIntegrable_const (1 : ℂ)).indicator measurableSet_Ici).locallyIntegrableOn _

/-- Evaluation of `heavisideDist` on a real test function `ψ`: `H(ψ) = ∫_{t ≥ 0} ψ(t) dt`. -/
@[simp, grind =]
theorem heavisideDist_apply (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    heavisideDist ψ = ∫ t in Set.Ici (0 : ℝ), (ψ t : ℂ) := by
  change Distribution.ofFun (⊤ : Opens ℝ)
    (Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℂ))) volume ⊤ ψ = _
  rw [Distribution.ofFun_apply locallyIntegrableOn_indicator_Ici]
  have hfn : (fun t : ℝ ↦ ψ t • Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℂ)) t) =
      Set.indicator (Set.Ici (0 : ℝ)) (fun t ↦ (ψ t : ℂ)) := by
    ext t; by_cases ht : 0 ≤ t <;> simp [Set.indicator, ht, Complex.real_smul]
  rw [hfn, integral_indicator measurableSet_Ici]

private lemma tendsto_atTop_zero_of_hasCompactSupport {g : ℝ → ℝ} (hg : HasCompactSupport g) :
    Tendsto g atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hg.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [eventually_gt_atTop R] with x hx
  by_contra hne
  have hmem : x ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport g hne)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
  linarith [le_abs_self x]

/-- The distributional derivative of the Heaviside step distribution is the complex Dirac point
mass at `0`. -/
theorem lineDerivOp_heavisideDist :
    ∂_{(1 : ℝ)} heavisideDist =
      Distribution.mapCLM Complex.ofRealCLM (Distribution.delta (0 : ℝ)) := by
  ext ψ
  rw [lineDerivOp_apply_apply, map_neg, heavisideDist_apply,
    Distribution.mapCLM_apply, Distribution.delta_apply, Complex.ofRealCLM_apply]
  have h1 : (∫ t in Set.Ici (0 : ℝ), ((∂_{(1 : ℝ)} ψ t : ℝ) : ℂ)) =
      ((∫ t in Set.Ici (0 : ℝ), deriv ψ t : ℝ) : ℂ) := by
    simp_rw [TestFunction.lineDerivOp_one_apply_eq_deriv]
    exact integral_ofReal
  rw [h1, ← Complex.ofReal_neg]
  congr 1
  have hsupp : HasCompactSupport (ψ : ℝ → ℝ) := ψ.hasCompactSupport
  have h0 : Tendsto (ψ : ℝ → ℝ) atTop (𝓝 0) := tendsto_atTop_zero_of_hasCompactSupport hsupp
  have hint : IntegrableOn (deriv (ψ : ℝ → ℝ)) (Set.Ioi 0) volume :=
    (ψ.contDiff.continuous_deriv (by simp)).integrable_of_hasCompactSupport
      hsupp.deriv |>.integrableOn
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi,
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ ↦ (ψ.contDiff.differentiable (by simp) t).hasDerivAt) hint h0,
    zero_sub, neg_neg]

/-- The support of the Heaviside step distribution is `[0, ∞)`. -/
theorem dsupport_heavisideDist : dsupport heavisideDist = Set.Ici (0 : ℝ) := by
  ext t
  constructor
  · intro ht
    by_contra hlt
    rw [Set.mem_Ici, not_le] at hlt
    have hvan : IsVanishingOn heavisideDist (Set.Iio (0 : ℝ)) := fun ψ hψ ↦ by
      rw [heavisideDist_apply]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      have h0 : ψ s = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
        (Set.mem_Iio.mp (hψ h)).not_ge hs
      simp [h0]
    have hdisj :=
      (Distribution.isVanishingOn_iff_disjoint_dsupport heavisideDist isOpen_Iio).mp hvan
    exact Set.disjoint_left.mp hdisj hlt ht
  · intro ht
    rw [mem_dsupport_iff_not_isVanishingOn]
    intro s hts hs_open hvan
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs_open t hts
    have hpos_mem : t + ε / 2 ∈ s := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      linarith)
    have hopen_inter : IsOpen (s ∩ Set.Ioi (0 : ℝ)) := hs_open.inter isOpen_Ioi
    have hmem_inter : t + ε / 2 ∈ s ∩ Set.Ioi (0 : ℝ) := ⟨hpos_mem, by
      rw [Set.mem_Ioi]; have ht0 : 0 ≤ t := ht; linarith⟩
    obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp hopen_inter _ hmem_inter
    let f : ContDiffBump (t + ε / 2) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
    let ψ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨f, f.contDiff, f.hasCompactSupport, subset_univ _⟩
    have hball_sub : Metric.closedBall (t + ε / 2) f.rOut ⊆ s ∩ Set.Ioi (0 : ℝ) :=
      (Metric.closedBall_subset_ball (show f.rOut < δ by change δ / 2 < δ; linarith)).trans hδsub
    have htsupp : tsupport (ψ : ℝ → ℝ) ⊆ s ∩ Set.Ioi (0 : ℝ) := by
      change tsupport (f : ℝ → ℝ) ⊆ _
      rw [f.tsupport_eq]
      exact hball_sub
    have hψs : tsupport ψ ⊆ s := htsupp.trans inter_subset_left
    have h0 := hvan ψ hψs
    rw [heavisideDist_apply] at h0
    have hint_eq : (∫ r in Set.Ici (0 : ℝ), (ψ r : ℂ)) = ((∫ r : ℝ, f r : ℝ) : ℂ) := by
      have hcast : (∫ r in Set.Ici (0 : ℝ), (ψ r : ℂ)) =
          ((∫ r in Set.Ici (0 : ℝ), ψ r : ℝ) : ℂ) := integral_ofReal
      rw [hcast]
      congr 1
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ hr (le_of_lt (htsupp h).2)
    rw [hint_eq, Complex.ofReal_eq_zero] at h0
    exact (f.integral_pos (μ := volume)).ne' h0

/-- The wave front set of the one-dimensional Heaviside step distribution is `{0} × (ℝ \ {0})`. -/
theorem waveFrontSet_heavisideDist :
    heavisideDist.waveFrontSet = {(0 : ℝ)} ×ˢ ({0}ᶜ : Set ℝ) := by
  refine Subset.antisymm ?_ ?_
  · rintro ⟨t, τ⟩ hwf
    obtain ⟨_, hτ, hnms⟩ := mem_waveFrontSet_iff.mp hwf
    have ht0 : t = 0 := by
      by_contra ht_ne
      rcases lt_or_gt_of_ne ht_ne with ht_lt | ht_gt
      · have hnot : t ∉ dsupport heavisideDist := by
          rw [dsupport_heavisideDist, Set.mem_Ici, not_le]; exact ht_lt
        exact hnot (waveFrontSet_subset_dsupport heavisideDist hwf).1
      · have hsm : heavisideDist.IsMicrolocallySmoothAt t τ := by
          refine Distribution.isMicrolocallySmoothAt_of_apply_eq_integral
            isOpen_Ioi (contDiffOn_const (c := (1 : ℂ))) (fun φ hφ ↦ ?_) ht_gt trivial τ
          rw [heavisideDist_apply]
          have h1 : ∫ r in Set.Ici (0 : ℝ), (φ r : ℂ) = ∫ r : ℝ, φ r • (1 : ℂ) := by
            simp only [Complex.real_smul, mul_one]
            exact setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ by
              have h0 : φ r = 0 :=
                image_eq_zero_of_notMem_tsupport fun h ↦ hr (le_of_lt (hφ h))
              simp [h0]
          exact h1
        exact hnms hsm
    exact ⟨ht0, hτ⟩
  · have hsub := Distribution.waveFrontSet_lineDerivOp_subset heavisideDist (1 : ℝ)
    rw [lineDerivOp_heavisideDist,
      Distribution.waveFrontSet_delta (show (0 : ℝ) ∈ (⊤ : Opens ℝ) by trivial)] at hsub
    exact hsub

private lemma top_prod_top_eq {E D : Type*} [TopologicalSpace E] [TopologicalSpace D] :
    ((⊤ : Opens (E × D)) : Set (E × D)) = ((⊤ : Opens E) : Set E) ×ˢ ((⊤ : Opens D) : Set D) := by
  ext ⟨_, _⟩; simp

private lemma mapsTo_top_aux {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (f : α → β) : MapsTo f (⊤ : Opens α) (⊤ : Opens β) :=
  fun _ _ ↦ trivial

/-- The canonical spacetime point-source impulse `H(t) δ(x - p) ∈ 𝓓'((⊤ : Opens (Spacetime n)), ℂ)`,
constructed as the `WithLp 2` transport of `δ_p ⊗ H`. -/
@[expose]
def pointSourceImpulse {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    𝓓'((⊤ : Opens (Spacetime n)), ℂ) :=
  Distribution.transportCLM
    (Ω' := (⊤ : Opens (Spacetime n)))
    (V := (⊤ : Opens (EuclideanSpace ℝ (Fin n) × ℝ)))
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
    (by intro _ _; trivial)
    ((Distribution.mapCLM Complex.ofRealCLM
      (Distribution.delta p : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ))).tensorProduct
      heavisideDist (by intro _ _; exact ⟨trivial, trivial⟩))

/-- Evaluation of `pointSourceImpulse p` on a test function `φ` on `Spacetime n`:
`pointSourceImpulse p φ = ∫_{t ≥ 0} φ(p, t) dt`. -/
theorem pointSourceImpulse_apply {n : ℕ} (p : EuclideanSpace ℝ (Fin n))
    (φ : 𝓓((⊤ : Opens (Spacetime n)), ℝ)) :
    pointSourceImpulse p φ = ∫ t in Set.Ici (0 : ℝ), (φ (toLp 2 (p, t)) : ℂ) := by
  rw [pointSourceImpulse, Distribution.transportCLM_apply, Distribution.tensorProduct_apply,
    Distribution.complexPairing_mapCLM_ofRealCLM_delta]
  simp only [Distribution.partialPairing_apply, heavisideDist_apply,
    TestFunction.sliceRight_apply, ContinuousLinearEquiv.transportTestFunction_apply,
    WithLp.prodContinuousLinearEquiv_symm_apply]

/-- The source-axis wave front set
`𝒵_p = {((p, 0), (ξ, τ)) : (ξ, τ) ≠ 0} ∪ {((p, t), (ξ, 0)) : t > 0, ξ ≠ 0}`
of the point-source impulse `H(t) δ(x - p)`. -/
@[expose]
def sourceAxisWaveFront {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    Set (Spacetime n × Spacetime n) :=
  {q | (q.1 = toLp 2 (p, 0) ∧ q.2 ≠ 0) ∨
    (q.1.fst = p ∧ 0 < q.1.snd ∧ q.2.fst ≠ 0 ∧ q.2.snd = 0)}

/-- Membership characterization for `PaperLib.sourceAxisWaveFront`. -/
@[simp, grind =]
theorem mem_sourceAxisWaveFront_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin n)}
    {z ζ : Spacetime n} :
    (z, ζ) ∈ sourceAxisWaveFront p ↔
      (z = toLp 2 (p, 0) ∧ ζ ≠ 0) ∨
        (z.fst = p ∧ 0 < z.snd ∧ ζ.fst ≠ 0 ∧ ζ.snd = 0) := by
  simp [sourceAxisWaveFront]

private lemma norm_toLp_zero_fst {n : ℕ} (r : ℝ) :
    ‖(toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), r) : Spacetime n)‖ = |r| := by
  have hle := WithLp.prod_norm_le_norm_fst_add_norm_snd
    (toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), r))
  have hge := @WithLp.norm_snd_le (2 : ℝ≥0∞) (EuclideanSpace ℝ (Fin n)) ℝ _ _ _
    (toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), r))
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, zero_add, Real.norm_eq_abs] at hle hge
  exact le_antisymm hle hge

private lemma contDiffBump_prod_support_subset {n : ℕ} {x₀ : En n} {t₀ δ : ℝ}
    {z : Spacetime n} (hz1 : z.fst = x₀) (hz2 : z.snd = t₀)
    (fE : ContDiffBump x₀) (fR : ContDiffBump t₀)
    (hfE : fE.rOut = δ / 4) (hfR : fR.rOut = δ / 4) :
    Function.support (fun q : Spacetime n ↦ fE q.fst * fR q.snd) ⊆ Metric.ball z (δ / 2) := by
  intro q hq
  rw [Function.mem_support] at hq
  have h1 : q.fst ∈ Function.support fE := Function.mem_support.mpr fun h0 ↦ hq (by simp [h0])
  have h2 : q.snd ∈ Function.support fR := Function.mem_support.mpr fun h0 ↦ hq (by simp [h0])
  rw [fE.support_eq, hfE, Metric.mem_ball, dist_eq_norm, ← hz1] at h1
  rw [fR.support_eq, hfR, Metric.mem_ball, dist_eq_norm, ← hz2] at h2
  rw [Metric.mem_ball, dist_eq_norm]
  have hle : ‖q - z‖ ≤ ‖q.fst - z.fst‖ + ‖q.snd - z.snd‖ :=
    WithLp.prod_norm_le_norm_fst_add_norm_snd (q - z)
  linarith

/-- The support of the point-source impulse `H(t) δ(x - p)` is the future half-line
`{(p, t) : t ≥ 0}`. -/
theorem dsupport_pointSourceImpulse {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    dsupport (pointSourceImpulse p) = {z : Spacetime n | z.fst = p ∧ 0 ≤ z.snd} := by
  ext z
  constructor
  · intro hz
    by_contra hnot
    let U : Set (Spacetime n) := {w : Spacetime n | w.fst ≠ p ∨ w.snd < 0}
    have hU_open : IsOpen U :=
      (isClosed_singleton.preimage
        (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).continuous).isOpen_compl.union
        (isOpen_lt (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).continuous continuous_const)
    have hzU : z ∈ U := by
      rw [Set.mem_ofPred_eq, not_and_or, not_le] at hnot
      exact hnot
    have hvan : IsVanishingOn (pointSourceImpulse p) U := fun φ hφ ↦ by
      rw [pointSourceImpulse_apply]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      have h0 : φ (toLp 2 (p, t)) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ by
        rcases hφ hmem with h1 | h2
        · exact h1 rfl
        · exact h2.not_ge ht
      simp [h0]
    have hdisj :=
      (Distribution.isVanishingOn_iff_disjoint_dsupport _ hU_open).mp hvan
    exact Set.disjoint_left.mp hdisj hzU hz
  · rintro ⟨hz1, hz2⟩
    rw [mem_dsupport_iff_not_isVanishingOn]
    intro s hzs hs_open hvan
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs_open z hzs
    let w : Spacetime n := toLp 2 (p, z.snd + ε / 2)
    have hw_mem : w ∈ s := hball <| by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : w - z = toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), ε / 2) := by
        refine (WithLp.equiv 2 (EuclideanSpace ℝ (Fin n) × ℝ)).injective ?_
        ext <;> simp [w, hz1]
      rw [hdiff, norm_toLp_zero_fst, abs_of_pos (half_pos hε)]
      linarith
    have hopen_inter : IsOpen (s ∩ {q : Spacetime n | 0 < q.snd}) :=
      hs_open.inter (isOpen_lt continuous_const
        (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).continuous)
    have hw_inter : w ∈ s ∩ {q : Spacetime n | 0 < q.snd} :=
      ⟨hw_mem, by change 0 < z.snd + ε / 2; linarith⟩
    obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp hopen_inter w hw_inter
    let fE : ContDiffBump p := ⟨δ / 8, δ / 4, by positivity, by linarith⟩
    let fR : ContDiffBump (z.snd + ε / 2) := ⟨δ / 8, δ / 4, by positivity, by linarith⟩
    let g : Spacetime n → ℝ := fun q ↦ fE q.fst * fR q.snd
    have hg_smooth : ContDiff ℝ ∞ g :=
      (fE.contDiff.comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).contDiff).mul
        (fR.contDiff.comp (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).contDiff)
    have hsupp_sub : Function.support g ⊆ Metric.ball w (δ / 2) :=
      contDiffBump_prod_support_subset (x₀ := p) (t₀ := z.snd + ε / 2) (z := w)
        rfl rfl fE fR rfl rfl
    have htsupp_sub : tsupport g ⊆ Metric.closedBall w (δ / 2) :=
      closure_minimal (hsupp_sub.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
    have hcb_sub : Metric.closedBall w (δ / 2) ⊆ s ∩ {q : Spacetime n | 0 < q.snd} :=
      (Metric.closedBall_subset_ball (by linarith : δ / 2 < δ)).trans hδsub
    let φ : 𝓓((⊤ : Opens (Spacetime n)), ℝ) :=
      ⟨g, hg_smooth, HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall w (δ / 2)) (hsupp_sub.trans Metric.ball_subset_closedBall),
        subset_univ _⟩
    have hφs : tsupport φ ⊆ s := (htsupp_sub.trans hcb_sub).trans inter_subset_left
    have h0 := hvan φ hφs
    rw [pointSourceImpulse_apply] at h0
    have hfE_p : fE p = 1 := fE.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    have hint : (∫ t in Set.Ici (0 : ℝ), (φ (toLp 2 (p, t)) : ℂ)) =
        ((∫ t : ℝ, fR t : ℝ) : ℂ) := by
      have hcast : (∫ t in Set.Ici (0 : ℝ), (φ (toLp 2 (p, t)) : ℂ)) =
          ((∫ t in Set.Ici (0 : ℝ), φ (toLp 2 (p, t)) : ℝ) : ℂ) := integral_ofReal
      rw [hcast]
      congr 1
      have hval : ∀ t : ℝ, φ (toLp 2 (p, t)) = fR t := fun t ↦ by
        change fE p * fR t = fR t; rw [hfE_p, one_mul]
      simp_rw [hval]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
      by_contra hne
      have ht_mem : t ∈ Metric.ball (z.snd + ε / 2) (δ / 4) := by
        have := Function.mem_support.mpr hne
        rwa [fR.support_eq] at this
      have hqw : toLp 2 (p, t) ∈ Metric.closedBall w (δ / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hdiff : toLp 2 (p, t) - w =
            toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), t - (z.snd + ε / 2)) := by
          refine (WithLp.equiv 2 (EuclideanSpace ℝ (Fin n) × ℝ)).injective ?_
          ext <;> simp [w]
        rw [hdiff, norm_toLp_zero_fst]
        rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] at ht_mem
        linarith
      exact ht (le_of_lt (hcb_sub hqw).2)
    rw [hint, Complex.ofReal_eq_zero] at h0
    exact (fR.integral_pos (μ := volume)).ne' h0

private lemma dsupport_delta {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    dsupport (Distribution.mapCLM Complex.ofRealCLM
      (Distribution.delta p : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ))) = {p} := by
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · by_contra hne
    have hvan : IsVanishingOn
        (Distribution.mapCLM Complex.ofRealCLM
          (Distribution.delta p : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)))
        ({p}ᶜ) := fun φ hφ ↦ by
      simp only [Distribution.mapCLM_apply, Distribution.delta_apply, Complex.ofRealCLM_apply]
      have h0 : φ p = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hφ h rfl
      simp [h0]
    have hdisj :=
      (Distribution.isVanishingOn_iff_disjoint_dsupport _ isOpen_compl_singleton).mp hvan
    exact Set.disjoint_left.mp hdisj hne hx
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [mem_dsupport_iff_not_isVanishingOn]
    intro s hxs hs_open hvan
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hs_open x hxs
    let f : ContDiffBump x := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
    let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
      ⟨f, f.contDiff, f.hasCompactSupport, subset_univ _⟩
    have htsupp : tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ s := by
      change tsupport (f : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ s
      rw [f.tsupport_eq]
      exact (Metric.closedBall_subset_ball (by change δ / 2 < δ; linarith)).trans hball
    have h0 := hvan φ htsupp
    simp only [Distribution.mapCLM_apply, Distribution.delta_apply,
      Complex.ofRealCLM_apply] at h0
    have hf_one : f x = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    change ((f x : ℝ) : ℂ) = 0 at h0
    rw [hf_one, Complex.ofReal_one] at h0
    exact one_ne_zero h0

private lemma lineDerivOp_pointSourceImpulse_time {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    ∂_{(spacetimeBasisTime (n := n))} (pointSourceImpulse p) =
      Distribution.mapCLM Complex.ofRealCLM (Distribution.delta (toLp 2 (p, (0 : ℝ)))) := by
  ext φ
  rw [lineDerivOp_apply_apply, map_neg, pointSourceImpulse_apply,
    Distribution.mapCLM_apply, Distribution.delta_apply, Complex.ofRealCLM_apply]
  have hderiv : ∀ t : ℝ, ∂_{(spacetimeBasisTime (n := n))} φ (toLp 2 (p, t)) =
      deriv (fun s : ℝ ↦ φ (toLp 2 (p, s))) t := fun t ↦ by
    rw [TestFunction.lineDerivOp_apply]
    exact lineDeriv_spacetimeBasisTime_eq_deriv (φ.contDiff.differentiable (by simp) _)
  let g : ℝ → ℝ := fun s ↦ φ (toLp 2 (p, s))
  have hg_smooth : ContDiff ℝ ∞ g :=
    φ.contDiff.comp <|
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).symm.contDiff.comp
        (contDiff_const.prodMk contDiff_id)
  have hg_supp : HasCompactSupport g := by
    obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Spacetime n)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R)
      fun s hs ↦ ?_
    have hmem : toLp 2 (p, s) ∈ Metric.closedBall (0 : Spacetime n) R :=
      hR (subset_tsupport φ (Function.mem_support.mp hs))
    rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
    have hs_le : |s| ≤ ‖toLp 2 (p, s)‖ := by
      have h := @WithLp.norm_snd_le (2 : ℝ≥0∞) (EuclideanSpace ℝ (Fin n)) ℝ _ _ _
        (toLp 2 (p, s))
      simpa [Real.norm_eq_abs] using h
    exact hs_le.trans hmem
  have h0 : Tendsto g atTop (𝓝 0) := tendsto_atTop_zero_of_hasCompactSupport hg_supp
  have hint : IntegrableOn (deriv g) (Set.Ioi 0) volume :=
    (hg_smooth.continuous_deriv (by simp)).integrable_of_hasCompactSupport hg_supp.deriv
      |>.integrableOn
  have hcast : (∫ t in Set.Ici (0 : ℝ),
        ((∂_{(spacetimeBasisTime (n := n))} φ (toLp 2 (p, t)) : ℝ) : ℂ)) =
      ((∫ t in Set.Ici (0 : ℝ), deriv g t : ℝ) : ℂ) := by
    simp_rw [hderiv]
    exact integral_ofReal
  rw [hcast, MeasureTheory.integral_Ici_eq_integral_Ioi,
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ ↦ (hg_smooth.differentiable (by simp) t).hasDerivAt) hint h0,
    zero_sub, Complex.ofReal_neg, neg_neg]

private lemma spacetime_ext {n : ℕ} {z w : Spacetime n}
    (h1 : z.fst = w.fst) (h2 : z.snd = w.snd) : z = w :=
  (WithLp.equiv 2 (EuclideanSpace ℝ (Fin n) × ℝ)).injective (Prod.ext h1 h2)

private lemma waveFrontSet_pointSourceImpulse_subset {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    (pointSourceImpulse p).waveFrontSet ⊆ sourceAxisWaveFront p := by
  rintro ⟨z, ζ⟩ hwf
  have hsub := Distribution.waveFrontSet_transportCLM_tensorProduct_subset
    (Distribution.mapCLM Complex.ofRealCLM
      (Distribution.delta p : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)))
    heavisideDist top_prod_top_eq (mapsTo_top_aux _) hwf
  rw [Distribution.waveFrontSet_delta (show p ∈ (⊤ : Opens _) by trivial),
    waveFrontSet_heavisideDist, dsupport_delta, dsupport_heavisideDist] at hsub
  have hζ : ζ ≠ 0 := (mem_waveFrontSet_iff.mp hwf).2.1
  obtain ⟨hA, hB⟩ := hsub
  rcases hA with ⟨hz1, hζ1⟩ | ⟨hz1, hζ1⟩
  · rcases hB with ⟨hz2, hζ2⟩ | ⟨hz2, hζ2⟩
    · exact Or.inl
        ⟨spacetime_ext (Set.mem_singleton_iff.mp hz1) (Set.mem_singleton_iff.mp hz2), hζ⟩
    · simp only [Set.mem_Ici, Set.mem_singleton_iff] at hz2 hζ2
      rcases hz2.eq_or_lt with ht0 | htpos
      · exact Or.inl ⟨spacetime_ext (Set.mem_singleton_iff.mp hz1) ht0.symm, hζ⟩
      · exact Or.inr ⟨Set.mem_singleton_iff.mp hz1, htpos, hζ1, hζ2⟩
  · rcases hB with ⟨hz2, hζ2⟩ | ⟨hz2, hζ2⟩
    · exact Or.inl
        ⟨spacetime_ext (Set.mem_singleton_iff.mp hz1) (Set.mem_singleton_iff.mp hz2), hζ⟩
    · exact False.elim (hζ (spacetime_ext
        (Set.mem_singleton_iff.mp hζ1) (Set.mem_singleton_iff.mp hζ2)))

private lemma sourceAxisWaveFront_subset_waveFrontSet {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    sourceAxisWaveFront p ⊆ (pointSourceImpulse p).waveFrontSet := by
  rintro ⟨z, ζ⟩ hmem
  rcases mem_sourceAxisWaveFront_iff.mp hmem with ⟨hz_eq, hζ⟩ | ⟨hz1, hz2, hζ1, hζ2⟩
  · subst hz_eq
    have hsub := Distribution.waveFrontSet_lineDerivOp_subset (pointSourceImpulse p)
      spacetimeBasisTime
    rw [lineDerivOp_pointSourceImpulse_time,
      Distribution.waveFrontSet_delta (show toLp 2 (p, (0 : ℝ)) ∈ (⊤ : Opens (Spacetime n))
        by trivial)] at hsub
    exact hsub ⟨Set.mem_singleton _, hζ⟩
  · have hζ : ζ ≠ 0 := fun h0 ↦ hζ1 (by rw [h0]; rfl)
    rw [mem_waveFrontSet_iff]
    refine ⟨trivial, hζ, fun hs ↦ ?_⟩
    obtain ⟨U, hU, Γ, _, hζΓ, hcone, hdecay⟩ := hs.exists_nhds_cone
    have hU_nhd : U ∩ {q : Spacetime n | 0 < q.snd} ∈ 𝓝 z :=
      inter_mem hU ((isOpen_lt continuous_const
        (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).continuous).mem_nhds hz2)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_interior z
      (mem_interior_iff_mem_nhds.mpr hU_nhd)
    let fE : ContDiffBump p := ⟨δ / 8, δ / 4, by positivity, by linarith⟩
    let fR : ContDiffBump z.snd := ⟨δ / 8, δ / 4, by positivity, by linarith⟩
    let φE : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℂ) :=
      ⟨fun x ↦ (fE x : ℂ), Complex.ofRealCLM.contDiff.comp fE.contDiff,
        fE.hasCompactSupport.comp_left Complex.ofReal_zero, subset_univ _⟩
    let ψR : 𝓓((⊤ : Opens ℝ), ℂ) :=
      ⟨fun t ↦ (fR t : ℂ), Complex.ofRealCLM.contDiff.comp fR.contDiff,
        fR.hasCompactSupport.comp_left Complex.ofReal_zero, subset_univ _⟩
    let χg : Spacetime n → ℂ := fun q ↦ φE q.fst * ψR q.snd
    have hχ_supp : Function.support χg ⊆ Metric.ball z (δ / 2) := by
      refine Subset.trans (fun q hq ↦ ?_) (contDiffBump_prod_support_subset hz1 rfl fE fR rfl rfl)
      rw [Function.mem_support] at hq ⊢
      intro h0; apply hq
      change ((fE q.fst : ℝ) : ℂ) * ((fR q.snd : ℝ) : ℂ) = 0
      rw [← Complex.ofReal_mul, h0, Complex.ofReal_zero]
    have hχ_tsupp : tsupport χg ⊆ U := by
      refine (closure_minimal (hχ_supp.trans Metric.ball_subset_closedBall)
        Metric.isClosed_closedBall).trans ?_
      exact ((Metric.closedBall_subset_ball (by linarith : δ / 2 < δ)).trans
        (hδ_sub.trans interior_subset)).trans inter_subset_left
    let χ : 𝓓((⊤ : Opens (Spacetime n)), ℂ) :=
      ⟨χg, (φE.contDiff.comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).contDiff).mul
          (ψR.contDiff.comp (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).contDiff),
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z (δ / 2))
          (hχ_supp.trans Metric.ball_subset_closedBall),
        subset_univ _⟩
    have htsupp_Ioi : tsupport (fR : ℝ → ℝ) ⊆ Set.Ioi 0 := by
      rw [fR.tsupport_eq]
      intro s hs
      have hs_b : toLp 2 (p, s) ∈ Metric.closedBall z (δ / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hdiff : toLp 2 (p, s) - z =
            toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), s - z.snd) := by
          refine (WithLp.equiv 2 (EuclideanSpace ℝ (Fin n) × ℝ)).injective ?_
          ext <;> simp [hz1]
        rw [hdiff, norm_toLp_zero_fst]
        rw [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] at hs
        exact hs.trans (by change δ / 4 ≤ δ / 2; linarith)
      exact ((hδ_sub.trans interior_subset)
        (Metric.closedBall_subset_ball (by linarith : δ / 2 < δ) hs_b)).2
    have hlf_eq : ∀ r : ℝ, (pointSourceImpulse p).localFourier χ (r • ζ) =
        (φE p * (Real.fourierChar (-⟪p, (r • ζ).fst⟫) : ℂ)) *
          heavisideDist.localFourier ψR 0 := fun r ↦ by
      rw [pointSourceImpulse,
        Distribution.localFourier_transportCLM_tensorProduct _ _ top_prod_top_eq
          (mapsTo_top_aux _) (fun _ ↦ rfl) (r • ζ),
        Distribution.localFourier_delta, WithLp.smul_snd, hζ2, smul_zero]
    have hheav_lf : heavisideDist.localFourier ψR 0 = ((∫ t : ℝ, fR t : ℝ) : ℂ) := by
      let fR_test : 𝓓((⊤ : Opens ℝ), ℝ) :=
        ⟨fR, fR.contDiff, fR.hasCompactSupport, subset_univ _⟩
      have hψR_eq : ψR = TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM fR_test := by
        ext t; rfl
      rw [Distribution.localFourier_eq heavisideDist ψR (ψ := ψR) (fun t ↦ by simp),
        hψR_eq, Distribution.complexPairing_postcompCLM_ofRealCLM, heavisideDist_apply]
      change (∫ t in Set.Ici (0 : ℝ), ((fR t : ℝ) : ℂ)) = ((∫ t : ℝ, fR t : ℝ) : ℂ)
      have hcast : (∫ t in Set.Ici (0 : ℝ), ((fR t : ℝ) : ℂ)) =
          ((∫ t in Set.Ici (0 : ℝ), fR t : ℝ) : ℂ) := integral_ofReal
      rw [hcast]
      congr 1
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ ht (le_of_lt (htsupp_Ioi h))
    have hc0 : 0 < ∫ t : ℝ, fR t := fR.integral_pos (μ := volume)
    obtain ⟨C, hC⟩ := hdecay χ hχ_tsupp 1
    have hnorm_eq : ∀ r : ℝ,
        ‖(pointSourceImpulse p).localFourier χ (r • ζ)‖ = ∫ t : ℝ, fR t := fun r ↦ by
      rw [hlf_eq r, hheav_lf]
      have hφEp : φE p = 1 := by
        change ((fE p : ℝ) : ℂ) = 1
        rw [fE.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)),
          Complex.ofReal_one]
      rw [hφEp, one_mul, norm_mul, Circle.norm_coe, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (fR.integral_pos (μ := volume)).le]
    have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
    set I : ℝ := ∫ r : ℝ, fR r
    have hI : 0 < I := hc0
    set t : ℝ := |C| / (I * ‖ζ‖) + 1
    have ht : 0 < t := by positivity
    have hbound := hC (t • ζ) (hcone t ht ζ hζΓ)
    rw [hnorm_eq t, pow_one, norm_smul, Real.norm_of_nonneg ht.le] at hbound
    have htζ : (1 + t * ‖ζ‖) * I = I + (|C| + ‖ζ‖ * I) := by
      dsimp [t]
      field_simp [hI.ne', hζ_pos.ne']
    rw [htζ] at hbound
    nlinarith [le_abs_self C, mul_pos hζ_pos hI]

/-- The wave front set of the point-source impulse `H(t) δ(x - p)` is exactly
`𝒵_p = sourceAxisWaveFront p`. -/
theorem waveFrontSet_pointSourceImpulse {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    (pointSourceImpulse p).waveFrontSet = sourceAxisWaveFront p :=
  Subset.antisymm (waveFrontSet_pointSourceImpulse_subset p)
    (sourceAxisWaveFront_subset_waveFrontSet p)

/-- The point-source impulse `pointSourceImpulse p` is nonzero. -/
theorem pointSourceImpulse_ne_zero {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    pointSourceImpulse p ≠ 0 := by
  intro h0
  have hmem : toLp 2 (p, (0 : ℝ)) ∈ dsupport (pointSourceImpulse p) := by
    rw [dsupport_pointSourceImpulse]; exact ⟨rfl, le_rfl⟩
  rw [h0, (Distribution.dsupport_eq_empty_iff (0 : 𝓓'((⊤ : Opens (Spacetime n)), ℂ))).mpr rfl]
    at hmem
  exact hmem

/-- Negative non-vacuity witness: `pointSourceImpulse p` vanishes on `{t < 0}`. -/
theorem notMem_dsupport_pointSourceImpulse_of_lt_zero {n : ℕ} (p : EuclideanSpace ℝ (Fin n))
    {z : Spacetime n} (hz : z.snd < 0) :
    z ∉ dsupport (pointSourceImpulse p) := by
  rw [dsupport_pointSourceImpulse]
  rintro ⟨_, hle⟩
  exact hz.not_ge hle

end PointSourceImpulse

end PaperLib
