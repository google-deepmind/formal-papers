/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachIdeal.Basic
public import Mathlib.Analysis.Normed.Lp.lpHolder

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# $p$-Nuclear Linear Operators ($1 \le p < \infty$)

For $1 \le p < \infty$, a bounded linear operator $T : E \to F$ between complex Banach spaces is
*$p$-nuclear* ($T \in \mathcal{N}_p(E, F)$) if it factors as $T = A \circ M_\lambda \circ B$
where $B \in \mathcal{L}(E, \ell_\infty)$, $A \in \mathcal{L}(\ell_p, F)$, and
$M_\lambda \in \mathcal{L}(\ell_\infty, \ell_p)$ is diagonal multiplication by
$\lambda \in \ell_p$, normed by $\nu_p(T) = \inf \{ \|A\| \|M_\lambda\| \|B\| \}$.

## Main declarations

* `lp.diagInftyToLp`, `lp.norm_diagInftyToLp_eq`, `lp.isCompactOperator_diagInftyToLp`:
  diagonal multiplication $M_\lambda : \ell_\infty(\iota, \mathbb{C}) \to
  \ell_p(\iota, \mathbb{C})$ with $\|M_\lambda\| = \|\lambda\|_{\ell_p}$ and compactness for
  $\iota = \mathbb{N}$, $p < \infty$.
* `ContinuousLinearMap.IsPNuclearOperator`, `ContinuousLinearMap.pNuclearNorm`:
  $p$-nuclear operators and the $p$-nuclear norm $\nu_p$.
* `ContinuousLinearMap.IsPNuclearOperator.tsum`, `ContinuousLinearMap.pNuclearNorm_tsum_le`:
  weight-balanced countable $\ell_p$ gluing, yielding the triangle inequality and Banach
  completeness.
* `ContinuousLinearMap.IsPNuclearOperator.isCompactOperator`,
  `ContinuousLinearMap.IsPNuclearOperator.mono_exponent`,
  `ContinuousLinearMap.pNuclearNorm_mono_exponent`:
  compactness ($\mathcal{N}_p \subseteq \mathcal{K}$) and exponent monotonicity
  ($\mathcal{N}_p \subseteq \mathcal{N}_q$ with $\nu_q \le \nu_p$ for $1 \le p \le q < \infty$).
* `ContinuousLinearMap.pNuclearIdeal`, `ContinuousLinearMap.pNuclearNormedIdeal`,
  `ContinuousLinearMap.pNuclearBanachIdeal`: the Banach operator ideal
  $(\mathcal{N}_p, \nu_p)$, plus positive (`ℂ`) and negative (`ℓ²(ℕ, ℂ)`) witnesses.

## References

* J. Diestel, H. Jarchow, and A. Tonge, *Absolutely Summing Operators*, Cambridge Univ. Press,
  1995, §5.23–5.24.
* M. G. Cabrera-Padilla, A. Jiménez-Vargas, D. Ruiz-Casternado, *On composition ideals and dual
  ideals of bounded holomorphic mappings*, arXiv:2209.02956 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped ENNReal NNReal Topology

universe u

namespace lp

section DiagInftyToLp

variable {ι : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Diagonal multiplication operator $M_\lambda : \ell_\infty(\iota, \mathbb{C}) \to
\ell_p(\iota, \mathbb{C})$ induced by $\lambda \in \ell_p(\iota, \mathbb{C})$. -/
def diagInftyToLp (lam : lp (fun _ : ι ↦ ℂ) p) :
    lp (fun _ : ι ↦ ℂ) ∞ →L[ℂ] lp (fun _ : ι ↦ ℂ) p :=
  have : p.HolderTriple ∞ p := ⟨by simp⟩
  lp.holderL (E := fun _ : ι ↦ ℂ) (F := fun _ : ι ↦ ℂ) (G := fun _ : ι ↦ ℂ) p
    (fun _ ↦ ContinuousLinearMap.mul ℂ ℂ) (K := (1 : ℝ≥0))
    (fun _ ↦ by simpa only [NNReal.coe_one] using ContinuousLinearMap.opNorm_mul_le ℂ ℂ) lam

variable {p}

@[simp]
theorem diagInftyToLp_apply (lam : lp (fun _ : ι ↦ ℂ) p) (x : lp (fun _ : ι ↦ ℂ) ∞) (i : ι) :
    diagInftyToLp p lam x i = lam i * x i := by
  simp only [diagInftyToLp, lp.holderL, LinearMap.mkContinuous₂_apply,
    lp.coe_holderₗ_apply_apply, ContinuousLinearMap.mul_apply']

/-- The diagonal map `diagInftyToLp` is bounded in operator norm by `‖lam‖`. -/
theorem norm_diagInftyToLp_le (lam : lp (fun _ : ι ↦ ℂ) p) :
    ‖diagInftyToLp p lam‖ ≤ ‖lam‖ := by
  have : p.HolderTriple ∞ p := ⟨by simp⟩
  let hmul : lp (fun _ : ι ↦ ℂ) p →L[ℂ] lp (fun _ : ι ↦ ℂ) ∞ →L[ℂ] lp (fun _ : ι ↦ ℂ) p :=
    lp.holderL p (fun _ ↦ ContinuousLinearMap.mul ℂ ℂ) (K := (1 : ℝ≥0))
      (fun _ ↦ by simpa only [NNReal.coe_one] using ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
  have hle : ‖hmul‖ ≤ ((1 : ℝ≥0) : ℝ) := lp.norm_holderL_le p _ _
  exact (hmul.le_opNorm lam).trans
    (by simpa using mul_le_of_le_one_left (norm_nonneg lam) hle)

/-- The operator norm of $M_\lambda : \ell_\infty(\iota, \mathbb{C}) \to
\ell_p(\iota, \mathbb{C})$ equals $\|\lambda\|_{\ell_p}$. -/
@[simp]
theorem norm_diagInftyToLp_eq (lam : lp (fun _ : ι ↦ ℂ) p) :
    ‖diagInftyToLp p lam‖ = ‖lam‖ := by
  refine le_antisymm (norm_diagInftyToLp_le lam) ?_
  let ones : lp (fun _ : ι ↦ ℂ) ∞ :=
    ⟨fun _ ↦ 1, memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩
  have hones : ‖ones‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun _ ↦ by simp [ones]
  have hval : diagInftyToLp p lam ones = lam := by ext i; simp [ones]
  calc ‖lam‖ = ‖diagInftyToLp p lam ones‖ := by rw [hval]
    _ ≤ ‖diagInftyToLp p lam‖ * ‖ones‖ := (diagInftyToLp p lam).le_opNorm ones
    _ ≤ ‖diagInftyToLp p lam‖ * 1 := mul_le_mul_of_nonneg_left hones (norm_nonneg _)
    _ = ‖diagInftyToLp p lam‖ := mul_one _

@[simp]
theorem diagInftyToLp_zero : diagInftyToLp p (0 : lp (fun _ : ι ↦ ℂ) p) = 0 := by
  ext x i; simp

@[simp]
theorem diagInftyToLp_add (lam mu : lp (fun _ : ι ↦ ℂ) p) :
    diagInftyToLp p (lam + mu) = diagInftyToLp p lam + diagInftyToLp p mu := by
  ext x i; simp [add_mul]

@[simp]
theorem diagInftyToLp_sub (lam mu : lp (fun _ : ι ↦ ℂ) p) :
    diagInftyToLp p (lam - mu) = diagInftyToLp p lam - diagInftyToLp p mu := by
  ext x i; simp [sub_mul]

@[simp]
theorem diagInftyToLp_smul (c : ℂ) (lam : lp (fun _ : ι ↦ ℂ) p) :
    diagInftyToLp p (c • lam) = c • diagInftyToLp p lam := by
  ext x i; simp [mul_assoc]

/-- For $1 \le p < \infty$, $M_\lambda : \ell_\infty(\mathbb{N}, \mathbb{C}) \to
\ell_p(\mathbb{N}, \mathbb{C})$ is a compact operator. -/
theorem isCompactOperator_diagInftyToLp (hp : p ≠ ∞) (lam : lp (fun _ : ℕ ↦ ℂ) p) :
    IsCompactOperator (diagInftyToLp p lam) := by
  classical
  let trunc (N : ℕ) : lp (fun _ : ℕ ↦ ℂ) p := ∑ i ∈ Finset.range N, lp.single p i (lam i)
  have hcomp_trunc (N : ℕ) : IsCompactOperator (diagInftyToLp p (trunc N)) := by
    let R : lp (fun _ : ℕ ↦ ℂ) ∞ →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p :=
      ∑ i ∈ Finset.range N,
        (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) ∞ i).smulRight (lp.single p i (lam i))
    have hEq : diagInftyToLp p (trunc N) = R := by
      ext x j
      simp only [diagInftyToLp_apply, trunc, lp.coeFn_single, R, sum_apply,
        ContinuousLinearMap.smulRight_apply, lp.evalCLM_apply, Pi.single_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : j = i
      · subst hij; simp [mul_comm]
      · simp [hij]
    rw [hEq]
    exact (compactOperator (RingHom.id ℂ) _ _).sum_mem fun i _ ↦
      ContinuousLinearMap.mem_compactIdeal_iff.1
        (ContinuousLinearMap.compactIdeal.smulRight_mem _ _)
  have hlim : Tendsto (fun N ↦ diagInftyToLp p (trunc N)) atTop (𝓝 (diagInftyToLp p lam)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlam : Tendsto trunc atTop (𝓝 lam) := (lp.hasSum_single hp lam).tendsto_sum_nat
    rw [tendsto_iff_norm_sub_tendsto_zero] at hlam
    simpa only [← diagInftyToLp_sub, norm_diagInftyToLp_eq] using hlam
  exact isClosed_setOfPred_isCompactOperator.mem_of_tendsto hlim
    (Eventually.of_forall hcomp_trunc)

end DiagInftyToLp

end lp

namespace ContinuousLinearMap

section PNuclearDef

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A continuous linear map `T : E →L[ℂ] F` is **$p$-nuclear** if it admits a factorization
`T = A ∘ M_λ ∘ B` with `B : E →L[ℂ] ℓ_∞`, `λ ∈ ℓ_p`, and `A : ℓ_p →L[ℂ] F`. -/
def IsPNuclearOperator (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[ℂ] F) : Prop :=
  ∃ (lam : lp (fun _ : ℕ ↦ ℂ) p) (A : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] F)
    (B : E →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞),
    T = A.comp ((lp.diagInftyToLp p lam).comp B)

/-- Unfolding characterization of `ContinuousLinearMap.IsPNuclearOperator`. -/
theorem isPNuclearOperator_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[ℂ] F) :
    T.IsPNuclearOperator p ↔
      ∃ (lam : lp (fun _ : ℕ ↦ ℂ) p) (A : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] F)
        (B : E →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞),
        T = A.comp ((lp.diagInftyToLp p lam).comp B) :=
  Iff.rfl

/-- The **$p$-nuclear norm** $\nu_p(T) = \inf \{ \|A\| \|M_\lambda\| \|B\| \}$ over all $p$-nuclear
factorizations $T = A \circ M_\lambda \circ B$ (returning `0` when `T` is not $p$-nuclear). -/
def pNuclearNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[ℂ] F) : ℝ :=
  sInf {r : ℝ | ∃ (lam : lp (fun _ : ℕ ↦ ℂ) p) (A : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] F)
    (B : E →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞),
    T = A.comp ((lp.diagInftyToLp p lam).comp B) ∧ r = ‖A‖ * ‖lp.diagInftyToLp p lam‖ * ‖B‖}

/-- Unfolding characterization of `ContinuousLinearMap.pNuclearNorm`. -/
theorem pNuclearNorm_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[ℂ] F) :
    T.pNuclearNorm p =
      sInf {r : ℝ | ∃ (lam : lp (fun _ : ℕ ↦ ℂ) p) (A : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] F)
        (B : E →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞),
        T = A.comp ((lp.diagInftyToLp p lam).comp B) ∧ r = ‖A‖ * ‖lp.diagInftyToLp p lam‖ * ‖B‖} :=
  rfl

private lemma bddBelow_pNuclearSet (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[ℂ] F) :
    BddBelow {r : ℝ | ∃ (lam : lp (fun _ : ℕ ↦ ℂ) p) (A : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] F)
      (B : E →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞),
      T = A.comp ((lp.diagInftyToLp p lam).comp B) ∧
        r = ‖A‖ * ‖lp.diagInftyToLp p lam‖ * ‖B‖} :=
  ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; positivity⟩

/-- Every $p$-nuclear norm is nonnegative. -/
theorem pNuclearNorm_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[ℂ] F) :
    0 ≤ T.pNuclearNorm p := by
  by_cases hT : T.IsPNuclearOperator p
  · exact le_csInf (let ⟨l, A, B, h⟩ := hT; ⟨_, l, A, B, h, rfl⟩)
      (by rintro _ ⟨_, _, _, _, rfl⟩; positivity)
  · have hemp : {r : ℝ | ∃ (lam : lp (fun _ : ℕ ↦ ℂ) p) (A : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] F)
        (B : E →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞),
        T = A.comp ((lp.diagInftyToLp p lam).comp B) ∧
          r = ‖A‖ * ‖lp.diagInftyToLp p lam‖ * ‖B‖} = ∅ := by
      ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨l, A, B, h, -⟩; exact hT ⟨l, A, B, h⟩
    rw [pNuclearNorm_def, hemp, Real.sInf_empty]

/-- Any $p$-nuclear factorization gives an upper bound on `pNuclearNorm`. -/
theorem pNuclearNorm_le_of_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : E →L[ℂ] F}
    (lam : lp (fun _ : ℕ ↦ ℂ) p) (A : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] F)
    (B : E →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞)
    (h : T = A.comp ((lp.diagInftyToLp p lam).comp B)) :
    T.pNuclearNorm p ≤ ‖A‖ * ‖lam‖ * ‖B‖ := by
  rw [pNuclearNorm_def]
  exact csInf_le (bddBelow_pNuclearSet p T) ⟨lam, A, B, h, by rw [lp.norm_diagInftyToLp_eq]⟩

/-- The operator norm is dominated by the $p$-nuclear norm for any $p$-nuclear operator. -/
theorem norm_le_pNuclearNorm {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : E →L[ℂ] F}
    (hT : T.IsPNuclearOperator p) : ‖T‖ ≤ T.pNuclearNorm p := by
  obtain ⟨l₀, A₀, B₀, h₀⟩ := hT
  refine le_csInf ⟨_, l₀, A₀, B₀, h₀, rfl⟩ ?_
  rintro _ ⟨lam, A, B, rfl, rfl⟩
  calc ‖A.comp ((lp.diagInftyToLp p lam).comp B)‖
      ≤ ‖A‖ * ‖(lp.diagInftyToLp p lam).comp B‖ := opNorm_comp_le _ _
    _ ≤ ‖A‖ * (‖lp.diagInftyToLp p lam‖ * ‖B‖) :=
        mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
    _ = ‖A‖ * ‖lp.diagInftyToLp p lam‖ * ‖B‖ := by ring

/-- The zero operator is $p$-nuclear. -/
@[simp]
theorem isPNuclearOperator_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (0 : E →L[ℂ] F).IsPNuclearOperator p :=
  ⟨0, 0, 0, by simp⟩

/-- The zero operator has $p$-nuclear norm zero. -/
@[simp]
theorem pNuclearNorm_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (0 : E →L[ℂ] F).pNuclearNorm p = 0 :=
  le_antisymm (by simpa using pNuclearNorm_le_of_eq (0 : lp (fun _ : ℕ ↦ ℂ) p) 0 0 (by simp))
    (pNuclearNorm_nonneg p 0)

/-- Scalar multiples of $p$-nuclear operators are $p$-nuclear. -/
theorem IsPNuclearOperator.smul {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℂ) {T : E →L[ℂ] F}
    (hT : T.IsPNuclearOperator p) : (c • T).IsPNuclearOperator p := by
  obtain ⟨lam, A, B, rfl⟩ := hT
  exact ⟨lam, c • A, B, by ext x; simp⟩

/-- Absolute homogeneity of the $p$-nuclear norm. -/
theorem pNuclearNorm_smul {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℂ) {T : E →L[ℂ] F}
    (hT : T.IsPNuclearOperator p) : (c • T).pNuclearNorm p = ‖c‖ * T.pNuclearNorm p := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' (norm_pos_iff.2 hc)]
    obtain ⟨l₀, A₀, B₀, h₀⟩ := hT
    refine le_csInf ⟨_, l₀, A₀, B₀, h₀, rfl⟩ ?_
    rintro _ ⟨lam, A, B, rfl, rfl⟩
    rw [div_le_iff₀' (norm_pos_iff.2 hc)]
    calc (c • A.comp ((lp.diagInftyToLp p lam).comp B)).pNuclearNorm p
        ≤ ‖c • A‖ * ‖lam‖ * ‖B‖ := pNuclearNorm_le_of_eq lam (c • A) B (by ext x; simp)
      _ = ‖c‖ * (‖A‖ * ‖lp.diagInftyToLp p lam‖ * ‖B‖) := by
          rw [norm_smul, lp.norm_diagInftyToLp_eq]; ring
  · have hcinv : c⁻¹ • (c • T) = T := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    obtain ⟨l₀, A₀, B₀, h₀⟩ := hT.smul c
    calc ‖c‖ * T.pNuclearNorm p = ‖c‖ * (c⁻¹ • (c • T)).pNuclearNorm p := by rw [hcinv]
      _ ≤ ‖c‖ * (‖c⁻¹‖ * (c • T).pNuclearNorm p) := by
          gcongr
          rw [← div_le_iff₀' (norm_pos_iff.2 (inv_ne_zero hc))]
          refine le_csInf ⟨_, l₀, A₀, B₀, h₀, rfl⟩ ?_
          rintro _ ⟨lam, A, B, hfac, rfl⟩
          rw [div_le_iff₀' (norm_pos_iff.2 (inv_ne_zero hc))]
          calc (c⁻¹ • (c • T)).pNuclearNorm p
              ≤ ‖c⁻¹ • A‖ * ‖lam‖ * ‖B‖ :=
                pNuclearNorm_le_of_eq lam (c⁻¹ • A) B (by rw [hfac]; ext x; simp)
            _ = ‖c⁻¹‖ * (‖A‖ * ‖lp.diagInftyToLp p lam‖ * ‖B‖) := by
                rw [norm_smul, lp.norm_diagInftyToLp_eq]; ring
      _ = (c • T).pNuclearNorm p := by
          rw [← mul_assoc, norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.2 hc), one_mul]

/-- Precomposing a $p$-nuclear operator with a bounded operator preserves $p$-nuclearity. -/
theorem IsPNuclearOperator.comp_clm {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : E →L[ℂ] F} (hT : T.IsPNuclearOperator p)
    (R : D →L[ℂ] E) : (T.comp R).IsPNuclearOperator p := by
  obtain ⟨lam, A, B, rfl⟩ := hT
  exact ⟨lam, A, B.comp R, by ext x; simp⟩

/-- Postcomposing a $p$-nuclear operator with a bounded operator preserves $p$-nuclearity. -/
theorem IsPNuclearOperator.clm_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : E →L[ℂ] F} (hT : T.IsPNuclearOperator p)
    (S : F →L[ℂ] G) : (S.comp T).IsPNuclearOperator p := by
  obtain ⟨lam, A, B, rfl⟩ := hT
  exact ⟨lam, S.comp A, B, by ext x; simp⟩

/-- Ideal norm bound for two-sided composition of a $p$-nuclear operator. -/
theorem pNuclearNorm_comp_le {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (S : F →L[ℂ] G) {T : E →L[ℂ] F} (hT : T.IsPNuclearOperator p) (R : D →L[ℂ] E) :
    (S.comp (T.comp R)).pNuclearNorm p ≤ ‖S‖ * T.pNuclearNorm p * ‖R‖ := by
  rcases eq_or_ne ‖S‖ 0 with hS | hS
  · have hS0 : S = 0 := norm_eq_zero.1 hS; simp [hS0]
  rcases eq_or_ne ‖R‖ 0 with hR | hR
  · have hR0 : R = 0 := norm_eq_zero.1 hR; simp [hR0]
  have hSpos : 0 < ‖S‖ := lt_of_le_of_ne (norm_nonneg S) (Ne.symm hS)
  have hRpos : 0 < ‖R‖ := lt_of_le_of_ne (norm_nonneg R) (Ne.symm hR)
  rw [mul_assoc, ← div_le_iff₀' hSpos, ← div_le_iff₀ hRpos]
  obtain ⟨l₀, A₀, B₀, h₀⟩ := hT
  refine le_csInf ⟨_, l₀, A₀, B₀, h₀, rfl⟩ ?_
  rintro _ ⟨lam, A, B, rfl, rfl⟩
  rw [div_le_iff₀ hRpos, div_le_iff₀' hSpos]
  calc (S.comp ((A.comp ((lp.diagInftyToLp p lam).comp B)).comp R)).pNuclearNorm p
      ≤ ‖S.comp A‖ * ‖lam‖ * ‖B.comp R‖ :=
        pNuclearNorm_le_of_eq lam (S.comp A) (B.comp R) (by ext x; simp)
    _ ≤ (‖S‖ * ‖A‖) * ‖lam‖ * (‖B‖ * ‖R‖) := by
        gcongr
        · exact opNorm_comp_le _ _
        · exact opNorm_comp_le _ _
    _ = ‖S‖ * ((‖A‖ * ‖lp.diagInftyToLp p lam‖ * ‖B‖) * ‖R‖) := by
        rw [lp.norm_diagInftyToLp_eq]; ring

/-- Every rank-one operator is $p$-nuclear. -/
theorem isPNuclearOperator_smulRight (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : StrongDual ℂ E) (y : F) :
    (f.smulRight y).IsPNuclearOperator p := by
  let B : E →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞ :=
    (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) ∞ 0).comp f
  let A : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] F :=
    (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) p 0).smulRight y
  let lam : lp (fun _ : ℕ ↦ ℂ) p := lp.single p 0 1
  refine ⟨lam, A, B, ?_⟩
  ext x
  simp [A, B, lam, lp.single_apply]

/-- The $p$-nuclear norm of a rank-one operator equals the product of the norms. -/
@[simp]
theorem pNuclearNorm_smulRight (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : StrongDual ℂ E) (y : F) :
    (f.smulRight y).pNuclearNorm p = ‖f‖ * ‖y‖ := by
  refine le_antisymm ?_ ?_
  · let B : E →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞ :=
      (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) ∞ 0).comp f
    let A : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] F :=
      (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) p 0).smulRight y
    let lam : lp (fun _ : ℕ ↦ ℂ) p := lp.single p 0 1
    have hfac : f.smulRight y = A.comp ((lp.diagInftyToLp p lam).comp B) := by
      ext x; simp [A, B, lam, lp.single_apply]
    have hA : ‖A‖ ≤ ‖y‖ := by
      refine opNorm_le_bound _ (norm_nonneg y) fun z ↦ ?_
      have hz0 : ‖z 0‖ ≤ ‖z‖ := lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' z 0
      simpa [A, norm_smul, mul_comm] using mul_le_mul_of_nonneg_right hz0 (norm_nonneg y)
    have hB : ‖B‖ ≤ ‖f‖ := by
      refine opNorm_le_bound _ (norm_nonneg f) fun x ↦ ?_
      simpa [B, lp.norm_single (p := ∞) (by simp)] using f.le_opNorm x
    have hlam : ‖lam‖ = 1 := by
      simp [lam, lp.norm_single (zero_lt_one.trans_le Fact.out)]
    calc (f.smulRight y).pNuclearNorm p ≤ ‖A‖ * ‖lam‖ * ‖B‖ := pNuclearNorm_le_of_eq lam A B hfac
      _ ≤ ‖y‖ * 1 * ‖f‖ := by gcongr; rw [hlam]
      _ = ‖f‖ * ‖y‖ := by ring
  · simpa [norm_smulRight_apply] using norm_le_pNuclearNorm (isPNuclearOperator_smulRight p f y)

end PNuclearDef

section CountableGluingAndBanach

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private lemma exists_balanced_pNuclearFactorization {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {T : E →L[ℂ] F} (hT : T.IsPNuclearOperator p) {b : ℝ} (hb : T.pNuclearNorm p < b) :
    ∃ (lam : lp (fun _ : ℕ ↦ ℂ) p) (A : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] F)
      (B : E →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞),
      T = A.comp ((lp.diagInftyToLp p lam).comp B) ∧
        ‖B‖ ≤ 1 ∧ ‖lam‖ ≤ b ^ (1 / p.toReal) ∧ ‖A‖ ≤ b ^ (1 - 1 / p.toReal) := by
  have hb0 : 0 < b := (pNuclearNorm_nonneg p T).trans_lt hb
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  obtain ⟨_, ⟨lam, A, B, rfl, rfl⟩, hlt⟩ := (csInf_lt_iff (bddBelow_pNuclearSet p _)
    (let ⟨l, A, B, h⟩ := hT; ⟨_, l, A, B, h, rfl⟩)).1 hb
  rw [lp.norm_diagInftyToLp_eq] at hlt
  by_cases hzero : ‖A‖ = 0 ∨ ‖lam‖ = 0 ∨ ‖B‖ = 0
  · have hT0 : A.comp ((lp.diagInftyToLp p lam).comp B) = 0 := by
      rcases hzero with hA | hlam | hB
      · rw [norm_eq_zero.1 hA]; simp
      · rw [norm_eq_zero.1 hlam]; simp
      · rw [norm_eq_zero.1 hB]; simp
    refine ⟨0, 0, 0, by simp [hT0], by simp,
      by simp [Real.rpow_nonneg hb0.le], by simp [Real.rpow_nonneg hb0.le]⟩
  · push Not at hzero
    obtain ⟨hA0, hlam0, hB0⟩ := hzero
    have hApos : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hA0)
    have hlampos : 0 < ‖lam‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hlam0)
    have hBpos : 0 < ‖B‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hB0)
    let θ : ℝ := 1 / p.toReal
    let s : ℝ := b ^ θ
    have hs : 0 < s := Real.rpow_pos_of_pos hb0 θ
    let B' : E →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞ := ((‖B‖⁻¹ : ℝ) : ℂ) • B
    let lam' : lp (fun _ : ℕ ↦ ℂ) p := ((s / ‖lam‖ : ℝ) : ℂ) • lam
    let A' : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] F := ((‖B‖ * ‖lam‖ / s : ℝ) : ℂ) • A
    refine ⟨lam', A', B', ?_, ?_, ?_, ?_⟩
    · ext x
      simp only [A', B', lam', comp_apply, smul_apply]
      have hdiag : lp.diagInftyToLp p (((s / ‖lam‖ : ℝ) : ℂ) • lam)
          (((‖B‖⁻¹ : ℝ) : ℂ) • B x) =
          ((s / ‖lam‖ * ‖B‖⁻¹ : ℝ) : ℂ) • lp.diagInftyToLp p lam (B x) := by
        ext i; simp only [lp.diagInftyToLp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          Complex.ofReal_mul]; ring
      rw [hdiag, A.map_smul, smul_smul]
      have hscale : ((‖B‖ * ‖lam‖ / s : ℝ) : ℂ) * ((s / ‖lam‖ * ‖B‖⁻¹ : ℝ) : ℂ) = 1 := by
        norm_cast; field_simp
      rw [hscale, one_smul]
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hBpos.le),
        inv_mul_cancel₀ hBpos.ne']
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hs.le hlampos.le),
        div_mul_cancel₀ _ hlampos.ne']
    · rw [norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (mul_nonneg hBpos.le hlampos.le) hs.le)]
      calc (‖B‖ * ‖lam‖ / s) * ‖A‖ = (‖A‖ * ‖lam‖ * ‖B‖) / s := by ring
        _ ≤ b / b ^ θ := by gcongr
        _ = b ^ (1 - θ) := by
            calc b / b ^ θ = b ^ (1 : ℝ) / b ^ θ := by rw [Real.rpow_one]
              _ = b ^ (1 - θ) := (Real.rpow_sub hb0 1 θ).symm

private lemma pNuclearNorm_tsum_le_of_bound [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {T : ℕ → E →L[ℂ] F} (hT : ∀ k, (T k).IsPNuclearOperator p)
    {b : ℕ → ℝ} (hb_sum : Summable b) (hTb : ∀ k, (T k).pNuclearNorm p < b k) :
    Summable T ∧ (∑' k, T k).IsPNuclearOperator p ∧ (∑' k, T k).pNuclearNorm p ≤ ∑' k, b k := by
  classical
  have hb_pos (k : ℕ) : 0 < b k := (pNuclearNorm_nonneg p (T k)).trans_lt (hTb k)
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  choose lam A B hfac hB hlam hA using
    fun k ↦ exists_balanced_pNuclearFactorization hp (hT k) (hTb k)
  have hT_norm (k : ℕ) : ‖T k‖ ≤ b k := (norm_le_pNuclearNorm (hT k)).trans (hTb k).le
  have hT_summable : Summable T := Summable.of_norm_bounded hb_sum hT_norm
  let e : ℕ × ℕ ≃ ℕ := Nat.pairEquiv
  let B_glued : E →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞ :=
    LinearMap.mkContinuous
      { toFun x := ⟨fun m ↦ B (e.symm m).1 x (e.symm m).2, memℓp_infty ⟨‖x‖, by
          rintro _ ⟨m, rfl⟩
          calc ‖B (e.symm m).1 x (e.symm m).2‖
              ≤ ‖B (e.symm m).1 x‖ := lp.norm_apply_le_norm (by simp) _ _
            _ ≤ ‖B (e.symm m).1‖ * ‖x‖ := (B _).le_opNorm x
            _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
            _ = ‖x‖ := one_mul _⟩⟩
        map_add' _ _ := by
          ext m; simp only [lp.coe_mk, map_add, FunLike.coe_add, Pi.add_apply]
        map_smul' _ _ := by
          ext m
          simp only [lp.coe_mk, map_smul, FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply] }
      1 fun x ↦ by
        rw [one_mul]
        refine lp.norm_le_of_forall_le (norm_nonneg x) fun m ↦ ?_
        calc ‖B (e.symm m).1 x (e.symm m).2‖
            ≤ ‖B (e.symm m).1 x‖ := lp.norm_apply_le_norm (by simp) _ _
          _ ≤ ‖B (e.symm m).1‖ * ‖x‖ := (B _).le_opNorm x
          _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
          _ = ‖x‖ := one_mul _
  have hB_glued_norm : ‖B_glued‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  let lam_val (m : ℕ) : ℂ := lam (e.symm m).1 (e.symm m).2
  have hlam_sum_le (s : Finset ℕ) : ∑ m ∈ s, ‖lam_val m‖ ^ p.toReal ≤ ∑' k, b k := by
    let K : Finset ℕ := s.image (fun m ↦ (e.symm m).1)
    let N : Finset ℕ := s.image (fun m ↦ (e.symm m).2)
    calc ∑ m ∈ s, ‖lam_val m‖ ^ p.toReal
        ≤ ∑ m ∈ (K ×ˢ N).image e, ‖lam_val m‖ ^ p.toReal := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun _ _ _ ↦ by positivity)
          exact Finset.mem_image.2 ⟨e.symm m, Finset.mem_product.2
            ⟨Finset.mem_image_of_mem _ hm, Finset.mem_image_of_mem _ hm⟩, e.apply_symm_apply m⟩
      _ = ∑ k ∈ K, ∑ n ∈ N, ‖lam k n‖ ^ p.toReal := by
          rw [Finset.sum_image (fun x _ y _ h ↦ e.injective h), Finset.sum_product]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
          simp [lam_val]
      _ ≤ ∑ k ∈ K, b k := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          calc ∑ n ∈ N, ‖lam k n‖ ^ p.toReal
              ≤ ‖lam k‖ ^ p.toReal := lp.sum_rpow_le_norm_rpow hp0 (lam k) N
            _ ≤ (b k ^ (1 / p.toReal)) ^ p.toReal :=
                Real.rpow_le_rpow (norm_nonneg _) (hlam k) hp0.le
            _ = b k := by
                rw [← Real.rpow_mul (hb_pos k).le, one_div_mul_cancel hp0.ne', Real.rpow_one]
      _ ≤ ∑' k, b k := hb_sum.sum_le_tsum K fun k _ ↦ (hb_pos k).le
  let lam_glued : lp (fun _ : ℕ ↦ ℂ) p := ⟨lam_val, memℓp_gen' hlam_sum_le⟩
  have hS_nonneg : 0 ≤ ∑' k, b k := tsum_nonneg fun k ↦ (hb_pos k).le
  have hlam_glued_norm : ‖lam_glued‖ ≤ (∑' k, b k) ^ (1 / p.toReal) := by
    refine lp.norm_le_of_forall_sum_le hp0 (Real.rpow_nonneg hS_nonneg _) fun s ↦ ?_
    calc ∑ m ∈ s, ‖lam_glued m‖ ^ p.toReal
        ≤ ∑' k, b k := hlam_sum_le s
      _ = ((∑' k, b k) ^ (1 / p.toReal)) ^ p.toReal := by
          rw [← Real.rpow_mul hS_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hproj_sub (k : ℕ) (y : lp (fun _ : ℕ ↦ ℂ) p) (N : Finset ℕ) :
      ∑ n ∈ N, ‖y (e (k, n))‖ ^ p.toReal ≤ ‖y‖ ^ p.toReal := by
    have hinj : Function.Injective fun n ↦ e (k, n) :=
      fun _ _ h ↦ (Prod.ext_iff.1 (e.injective h)).2
    have himg : ∑ n ∈ N, ‖y (e (k, n))‖ ^ p.toReal =
        ∑ m ∈ N.image (fun n ↦ e (k, n)), ‖y m‖ ^ p.toReal :=
      (Finset.sum_image (f := fun m ↦ ‖y m‖ ^ p.toReal) fun _ _ _ _ h ↦ hinj h).symm
    rw [himg]
    exact lp.sum_rpow_le_norm_rpow hp0 y _
  let proj (k : ℕ) : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p :=
    LinearMap.mkContinuous
      { toFun y := ⟨fun n ↦ y (e (k, n)), memℓp_gen' (hproj_sub k y)⟩
        map_add' _ _ := by ext; simp only [lp.coe_mk, FunLike.coe_add, Pi.add_apply]
        map_smul' _ _ := by
          ext; simp only [lp.coe_mk, FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply] }
      1 fun y ↦ by
        rw [one_mul]
        exact lp.norm_le_of_forall_sum_le hp0 (norm_nonneg y) (hproj_sub k y)
  have hproj_rpow_sum (K : Finset ℕ) (y : lp (fun _ : ℕ ↦ ℂ) p) :
      ∑ k ∈ K, ‖proj k y‖ ^ p.toReal ≤ ‖y‖ ^ p.toReal := by
    have hfin (N : Finset ℕ) :
        ∑ k ∈ K, ∑ n ∈ N, ‖proj k y n‖ ^ p.toReal ≤ ‖y‖ ^ p.toReal := by
      have heq : ∑ k ∈ K, ∑ n ∈ N, ‖proj k y n‖ ^ p.toReal =
          ∑ m ∈ (K ×ˢ N).image e, ‖y m‖ ^ p.toReal := by
        rw [Finset.sum_image (fun x _ y _ h ↦ e.injective h), Finset.sum_product]
        rfl
      rw [heq]; exact lp.sum_rpow_le_norm_rpow hp0 y _
    have hsum_k (k : ℕ) : Summable fun n ↦ ‖proj k y n‖ ^ p.toReal :=
      (lp.memℓp (proj k y)).summable hp0
    have hnorm_k (k : ℕ) : ‖proj k y‖ ^ p.toReal = ∑' n, ‖proj k y n‖ ^ p.toReal :=
      lp.norm_rpow_eq_tsum hp0 (proj k y)
    simp_rw [hnorm_k]
    rw [← Summable.tsum_finsetSum fun k _ ↦ hsum_k k]
    refine Real.tsum_le_of_sum_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun N ↦ ?_
    rw [Finset.sum_comm]
    exact hfin N
  have hA_term_sum (y : lp (fun _ : ℕ ↦ ℂ) p) (K : Finset ℕ) :
      ∑ k ∈ K, ‖A k (proj k y)‖ ≤ (∑' k, b k) ^ (1 - 1 / p.toReal) * ‖y‖ := by
    calc ∑ k ∈ K, ‖A k (proj k y)‖
        ≤ ∑ k ∈ K, b k ^ (1 - 1 / p.toReal) * ‖proj k y‖ := by
          gcongr with k
          exact ((A k).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA k) (norm_nonneg _))
      _ ≤ (∑' k, b k) ^ (1 - 1 / p.toReal) * ‖y‖ := by
          rcases eq_or_lt_of_le hp1 with hp1_eq | hp1_lt
          · have htheta : 1 - 1 / p.toReal = 0 := by rw [← hp1_eq]; norm_num
            simp only [htheta, Real.rpow_zero, one_mul]
            have hrpow := hproj_rpow_sum K y
            simpa [← hp1_eq] using hrpow
          · let q : ℝ := (1 - 1 / p.toReal)⁻¹
            have h1p : 0 < 1 - 1 / p.toReal := sub_pos.2 ((div_lt_one hp0).2 hp1_lt)
            have hconj : Real.HolderConjugate q p.toReal := by
              rw [Real.holderConjugate_iff]
              refine ⟨?_, ?_⟩
              · rw [one_lt_inv₀ h1p, sub_lt_self_iff]
                exact div_pos one_pos hp0
              · dsimp only [q]; rw [inv_inv, one_div, sub_add_cancel]
            calc ∑ k ∈ K, b k ^ (1 - 1 / p.toReal) * ‖proj k y‖
                ≤ (∑ k ∈ K, (b k ^ (1 - 1 / p.toReal)) ^ q) ^ (1 / q) *
                    (∑ k ∈ K, ‖proj k y‖ ^ p.toReal) ^ (1 / p.toReal) :=
                  Real.inner_le_Lp_mul_Lq_of_nonneg K hconj
                    (fun k _ ↦ Real.rpow_nonneg (hb_pos k).le _) (fun k _ ↦ norm_nonneg _)
              _ = (∑ k ∈ K, b k) ^ (1 - 1 / p.toReal) *
                    (∑ k ∈ K, ‖proj k y‖ ^ p.toReal) ^ (1 / p.toReal) := by
                  have hmul : (1 - 1 / p.toReal) * q = 1 := mul_inv_cancel₀ h1p.ne'
                  have hsum_eq : ∑ k ∈ K, (b k ^ (1 - 1 / p.toReal)) ^ q = ∑ k ∈ K, b k := by
                    refine Finset.sum_congr rfl fun k _ ↦ ?_
                    rw [← Real.rpow_mul (hb_pos k).le, hmul, Real.rpow_one]
                  have hqinv : 1 / q = 1 - 1 / p.toReal := by dsimp only [q]; simp [one_div]
                  rw [hsum_eq, hqinv]
              _ ≤ (∑' k, b k) ^ (1 - 1 / p.toReal) * ‖y‖ := by
                  refine mul_le_mul
                    (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ (hb_pos _).le)
                      (hb_sum.sum_le_tsum K fun k _ ↦ (hb_pos k).le) h1p.le)
                    ?_ (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
                    (Real.rpow_nonneg hS_nonneg _)
                  calc (∑ k ∈ K, ‖proj k y‖ ^ p.toReal) ^ (1 / p.toReal)
                      ≤ (‖y‖ ^ p.toReal) ^ (1 / p.toReal) :=
                        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
                          (hproj_rpow_sum K y) (by positivity)
                    _ = ‖y‖ := by
                        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne',
                          Real.rpow_one]
  have hA_summable (y : lp (fun _ : ℕ ↦ ℂ) p) : Summable fun k ↦ A k (proj k y) :=
    Summable.of_norm_bounded (summable_of_sum_le (fun _ ↦ norm_nonneg _) (hA_term_sum y))
      fun _ ↦ le_rfl
  let A_glued : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] F :=
    LinearMap.mkContinuous
      { toFun y := ∑' k, A k (proj k y)
        map_add' y₁ y₂ := by
          simp only [map_add]
          exact (hA_summable y₁).tsum_add (hA_summable y₂)
        map_smul' c y := by
          simp only [map_smul, RingHom.id_apply]
          exact (hA_summable y).tsum_const_smul c }
      ((∑' k, b k) ^ (1 - 1 / p.toReal)) fun y ↦
        (norm_tsum_le_tsum_norm (summable_of_sum_le (fun _ ↦ norm_nonneg _)
          (hA_term_sum y))).trans (Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _)
            (fun K ↦ hA_term_sum y K))
  have hA_glued_norm : ‖A_glued‖ ≤ (∑' k, b k) ^ (1 - 1 / p.toReal) :=
    LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg hS_nonneg _) _
  have hfac_glued : ∑' k, T k = A_glued.comp ((lp.diagInftyToLp p lam_glued).comp B_glued) := by
    ext x
    rw [(hasSum_apply hT_summable.hasSum x).tsum_eq.symm, comp_apply, comp_apply]
    change ∑' k, T k x = ∑' k, A k (proj k (lp.diagInftyToLp p lam_glued (B_glued x)))
    refine tsum_congr fun k ↦ ?_
    have hproj_diag : proj k (lp.diagInftyToLp p lam_glued (B_glued x)) =
        lp.diagInftyToLp p (lam k) (B k x) := by
      ext n
      simp only [proj, LinearMap.mkContinuous_apply, lp.diagInftyToLp_apply]
      change lam_val (e (k, n)) * (B (e.symm (e (k, n))).1 x (e.symm (e (k, n))).2) =
        lam k n * B k x n
      simp only [lam_val, e.symm_apply_apply]
    rw [hproj_diag, hfac k, comp_apply, comp_apply]
  refine ⟨hT_summable, ⟨lam_glued, A_glued, B_glued, hfac_glued⟩, ?_⟩
  calc (∑' k, T k).pNuclearNorm p
      ≤ ‖A_glued‖ * ‖lam_glued‖ * ‖B_glued‖ :=
        pNuclearNorm_le_of_eq lam_glued A_glued B_glued hfac_glued
    _ ≤ (∑' k, b k) ^ (1 - 1 / p.toReal) * (∑' k, b k) ^ (1 / p.toReal) * 1 := by
        gcongr
    _ = ∑' k, b k := by
        rw [mul_one, ← Real.rpow_add' hS_nonneg (by ring_nf; norm_num), sub_add_cancel,
          Real.rpow_one]

/-- Countable subadditivity and summability of $p$-nuclear operators in $\mathcal{N}_p(E, F)$. -/
theorem IsPNuclearOperator.tsum [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {T : ℕ → E →L[ℂ] F} (hT : ∀ k, (T k).IsPNuclearOperator p)
    (hs : Summable fun k ↦ (T k).pNuclearNorm p) :
    Summable T ∧ (∑' k, T k).IsPNuclearOperator p := by
  have h := pNuclearNorm_tsum_le_of_bound hp hT
    (hs.add (summable_geometric_two.mul_left (1 / 2 : ℝ))) fun k ↦ by
      have hk : (0 : ℝ) < (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by positivity
      linarith
  exact ⟨h.1, h.2.1⟩

/-- Countable triangle inequality for the $p$-nuclear norm. -/
theorem pNuclearNorm_tsum_le [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {T : ℕ → E →L[ℂ] F} (hT : ∀ k, (T k).IsPNuclearOperator p)
    (hs : Summable fun k ↦ (T k).pNuclearNorm p) :
    (∑' k, T k).pNuclearNorm p ≤ ∑' k, (T k).pNuclearNorm p := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ (k : ℕ) : ℝ := ε * (1 / 2 : ℝ) ^ (k + 1)
  have hδ : Summable δ := (summable_geometric_two.comp_injective Nat.succ_injective).mul_left ε
  have hδ_sum : ∑' k, δ k = ε := by
    simp only [δ, pow_succ', tsum_mul_left]
    rw [tsum_geometric_two]; ring
  have h := pNuclearNorm_tsum_le_of_bound hp hT (hs.add hδ) fun k ↦ by
    have hk : 0 < δ k := by positivity
    linarith
  calc (∑' k, T k).pNuclearNorm p ≤ ∑' k, ((T k).pNuclearNorm p + δ k) := h.2.2
    _ = (∑' k, (T k).pNuclearNorm p) + ∑' k, δ k := hs.tsum_add hδ
    _ = (∑' k, (T k).pNuclearNorm p) + ε := by rw [hδ_sum]

/-- The sum of two $p$-nuclear operators into a Banach space is $p$-nuclear. -/
theorem IsPNuclearOperator.add [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {S T : E →L[ℂ] F} (hS : S.IsPNuclearOperator p) (hT : T.IsPNuclearOperator p) :
    (S + T).IsPNuclearOperator p := by
  let U : ℕ → E →L[ℂ] F | 0 => S | 1 => T | _ + 2 => 0
  have hU (k : ℕ) : (U k).IsPNuclearOperator p := by rcases k with _ | _ | _ <;> simp [U, hS, hT]
  have hs : Summable fun k ↦ (U k).pNuclearNorm p :=
    summable_of_ne_finset_zero (s := {0, 1}) fun k hk ↦ by
      rcases k with _ | _ | k
      · simp at hk
      · simp at hk
      · simp [U]
  have htsum : ∑' k, U k = S + T := by
    rw [tsum_eq_sum (s := {0, 1}) (fun k hk ↦ by rcases k with _ | _ | k <;> simp_all [U])]
    simp [U]
  rw [← htsum]
  exact (IsPNuclearOperator.tsum hp hU hs).2

/-- Triangle inequality for the $p$-nuclear norm. -/
theorem pNuclearNorm_add_le [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {S T : E →L[ℂ] F} (hS : S.IsPNuclearOperator p) (hT : T.IsPNuclearOperator p) :
    (S + T).pNuclearNorm p ≤ S.pNuclearNorm p + T.pNuclearNorm p := by
  let U : ℕ → E →L[ℂ] F | 0 => S | 1 => T | _ + 2 => 0
  have hU (k : ℕ) : (U k).IsPNuclearOperator p := by rcases k with _ | _ | _ <;> simp [U, hS, hT]
  have hs : Summable fun k ↦ (U k).pNuclearNorm p :=
    summable_of_ne_finset_zero (s := {0, 1}) fun k hk ↦ by
      rcases k with _ | _ | k <;> simp_all [U]
  have htsum : ∑' k, U k = S + T := by
    rw [tsum_eq_sum (s := {0, 1}) (fun k hk ↦ by rcases k with _ | _ | k <;> simp_all [U])]
    simp [U]
  have hsum_norm : ∑' k, (U k).pNuclearNorm p = S.pNuclearNorm p + T.pNuclearNorm p := by
    rw [tsum_eq_sum (s := {0, 1}) (fun k hk ↦ by rcases k with _ | _ | k <;> simp_all [U])]
    simp [U]
  rw [← htsum, ← hsum_norm]
  exact pNuclearNorm_tsum_le hp hU hs

/-- Negating a $p$-nuclear operator preserves $p$-nuclearity. -/
theorem IsPNuclearOperator.neg {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : E →L[ℂ] F}
    (hT : T.IsPNuclearOperator p) : (-T).IsPNuclearOperator p := by
  simpa using hT.smul (-1)

/-- Negating a $p$-nuclear operator preserves its $p$-nuclear norm. -/
theorem pNuclearNorm_neg {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : E →L[ℂ] F}
    (hT : T.IsPNuclearOperator p) : (-T).pNuclearNorm p = T.pNuclearNorm p := by
  simpa using pNuclearNorm_smul (-1) hT

/-- The difference of two $p$-nuclear operators into a Banach space is $p$-nuclear. -/
theorem IsPNuclearOperator.sub [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {S T : E →L[ℂ] F} (hS : S.IsPNuclearOperator p) (hT : T.IsPNuclearOperator p) :
    (S - T).IsPNuclearOperator p := by
  simpa only [sub_eq_add_neg] using hS.add hp hT.neg

end CountableGluingAndBanach

section CompactAndMonotonicity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Every $p$-nuclear operator ($1 \le p < \infty$) is compact (`[DisJarTon-95, Cor. 5.24 (a)]`).
-/
theorem IsPNuclearOperator.isCompactOperator {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {T : E →L[ℂ] F} (hT : T.IsPNuclearOperator p) : IsCompactOperator T := by
  obtain ⟨lam, A, B, rfl⟩ := hT
  exact ((lp.isCompactOperator_diagInftyToLp hp lam).comp_clm B).clm_comp A

/-- Monotonicity of $p$-nuclear operators in the exponent $1 \le p \le q < \infty$
(`[DisJarTon-95, Cor. 5.24 (b)]`). -/
theorem IsPNuclearOperator.mono_exponent {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (hq : q ≠ ∞) {T : E →L[ℂ] F} (hT : T.IsPNuclearOperator p) :
    T.IsPNuclearOperator q := by
  rcases eq_or_lt_of_le hpq with rfl | hpq_lt
  · exact hT
  have hp : p ≠ ∞ := (hpq_lt.trans_le le_top).ne
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq
  have hpq_r : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq hpq_lt
  let r_real : ℝ := (p.toReal⁻¹ - q.toReal⁻¹)⁻¹
  have hr_diff : 0 < p.toReal⁻¹ - q.toReal⁻¹ :=
    sub_pos.2 ((inv_lt_inv₀ hq0 hp0).2 hpq_r)
  have hr1 : 1 < r_real := by
    rw [one_lt_inv₀ hr_diff]
    have hp1 : p.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀
      (by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p))
    linarith [inv_pos.2 hq0]
  let r : ℝ≥0∞ := ENNReal.ofReal r_real
  have : Fact (1 ≤ r) := ⟨ENNReal.one_le_ofReal.2 hr1.le⟩
  have htriple : q.HolderTriple r p := by
    refine ⟨?_⟩
    have hq_eq : q = ENNReal.ofReal q.toReal := (ENNReal.ofReal_toReal hq).symm
    have hp_eq : p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hp).symm
    rw [hq_eq, hp_eq, ← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hq0,
      ← ENNReal.ofReal_inv_of_pos (inv_pos.2 hr_diff),
      ← ENNReal.ofReal_add (inv_nonneg.2 hq0.le) (inv_nonneg.2 (inv_pos.2 hr_diff).le)]
    congr 1; rw [inv_inv]; ring
  obtain ⟨lam, A, B, rfl⟩ := hT
  let α : ℝ := p.toReal / q.toReal
  have hα0 : 0 < α := div_pos hp0 hq0
  let μ_val (n : ℕ) : ℂ := if lam n = 0 then 0 else lam n * ((‖lam n‖ ^ (α - 1) : ℝ) : ℂ)
  let η_val (n : ℕ) : ℂ := ((‖lam n‖ ^ (1 - α) : ℝ) : ℂ)
  have hμ_norm (n : ℕ) : ‖μ_val n‖ = ‖lam n‖ ^ α := by
    by_cases hn : lam n = 0
    · simp [μ_val, hn, Real.zero_rpow hα0.ne']
    · have hnp : 0 < ‖lam n‖ := norm_pos_iff.2 hn
      simp only [μ_val, hn, ↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hnp.le _)]
      calc ‖lam n‖ * ‖lam n‖ ^ (α - 1)
          = ‖lam n‖ ^ (1 : ℝ) * ‖lam n‖ ^ (α - 1) := by rw [Real.rpow_one]
        _ = ‖lam n‖ ^ α := by rw [← Real.rpow_add hnp, add_sub_cancel]
  have hμ_mem : Memℓp μ_val q := by
    refine (memℓp_gen_iff hq0).2 ?_
    have heq : (fun n ↦ ‖μ_val n‖ ^ q.toReal) = fun n ↦ ‖lam n‖ ^ p.toReal := funext fun n ↦ by
      rw [hμ_norm n, ← Real.rpow_mul (norm_nonneg _), show α * q.toReal = p.toReal by
        dsimp only [α]; exact div_mul_cancel₀ _ hq0.ne']
    rw [heq]; exact (lp.memℓp lam).summable hp0
  have hη_norm (n : ℕ) : ‖η_val n‖ = ‖lam n‖ ^ (1 - α) := by
    simp [η_val, Real.rpow_nonneg (norm_nonneg _)]
  have hη_mem : Memℓp η_val r := by
    have hr0 : 0 < r.toReal := by
      simpa only [r, ENNReal.toReal_ofReal (zero_le_one.trans hr1.le)] using zero_lt_one.trans hr1
    refine (memℓp_gen_iff hr0).2 ?_
    have hr_val : r.toReal = r_real := ENNReal.toReal_ofReal (zero_le_one.trans hr1.le)
    have hexp : (1 - α) * r.toReal = p.toReal := by
      rw [hr_val]; dsimp only [α, r_real]
      have hne1 : p.toReal ≠ 0 := hp0.ne'
      have hne2 : q.toReal ≠ 0 := hq0.ne'
      have hne3 : p.toReal⁻¹ - q.toReal⁻¹ ≠ 0 := hr_diff.ne'
      field_simp
    have heq : (fun n ↦ ‖η_val n‖ ^ r.toReal) = fun n ↦ ‖lam n‖ ^ p.toReal := funext fun n ↦ by
      rw [hη_norm n, ← Real.rpow_mul (norm_nonneg _), hexp]
    rw [heq]; exact (lp.memℓp lam).summable hp0
  let μ : lp (fun _ : ℕ ↦ ℂ) q := ⟨μ_val, hμ_mem⟩
  let η : lp (fun _ : ℕ ↦ ℂ) r := ⟨η_val, hη_mem⟩
  let Mη : lp (fun _ : ℕ ↦ ℂ) q →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p :=
    lp.holderL (p := r) (q := q) p (fun _ ↦ ContinuousLinearMap.mul ℂ ℂ) (K := (1 : ℝ≥0))
      (fun _ ↦ by simpa only [NNReal.coe_one] using ContinuousLinearMap.opNorm_mul_le ℂ ℂ) η
  refine ⟨μ, A.comp Mη, B, ?_⟩
  ext x
  simp only [comp_apply]
  congr 1
  ext n
  have hMη_app : (Mη ((lp.diagInftyToLp q μ) (B x))) n =
      η_val n * (μ_val n * B x n) := by
    simp only [Mη, lp.holderL, LinearMap.mkContinuous₂_apply, lp.coe_holderₗ_apply_apply,
      ContinuousLinearMap.mul_apply', lp.diagInftyToLp_apply]
    rfl
  rw [lp.diagInftyToLp_apply, hMη_app]
  by_cases hn : lam n = 0
  · simp [hn, μ_val, η_val]
  · have hnp : 0 < ‖lam n‖ := norm_pos_iff.2 hn
    simp only [μ_val, η_val, hn, ↓reduceIte]
    have hpow1 : ((‖lam n‖ ^ (1 - α) : ℝ) : ℂ) * ((‖lam n‖ ^ (α - 1) : ℝ) : ℂ) = 1 := by
      norm_cast; rw [← Real.rpow_add hnp]; ring_nf; simp
    calc lam n * B x n = (lam n * 1) * B x n := by ring
      _ = (lam n * (((‖lam n‖ ^ (1 - α) : ℝ) : ℂ) * ((‖lam n‖ ^ (α - 1) : ℝ) : ℂ))) * B x n := by
          rw [hpow1]
      _ = _ := by ring

/-- Norm monotonicity of the $p$-nuclear norm: $\nu_q(T) \le \nu_p(T)$ for $1 \le p \le q < \infty$
(`[DisJarTon-95, Cor. 5.24 (b)]`). -/
theorem pNuclearNorm_mono_exponent {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (hq : q ≠ ∞) {T : E →L[ℂ] F} (hT : T.IsPNuclearOperator p) :
    T.pNuclearNorm q ≤ T.pNuclearNorm p := by
  rcases eq_or_lt_of_le hpq with rfl | hpq_lt
  · exact le_rfl
  have hp : p ≠ ∞ := (hpq_lt.trans_le le_top).ne
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq
  have hpq_r : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq hpq_lt
  let r_real : ℝ := (p.toReal⁻¹ - q.toReal⁻¹)⁻¹
  have hr_diff : 0 < p.toReal⁻¹ - q.toReal⁻¹ :=
    sub_pos.2 ((inv_lt_inv₀ hq0 hp0).2 hpq_r)
  have hr1 : 1 < r_real := by
    rw [one_lt_inv₀ hr_diff]
    have hp1 : p.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀
      (by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p))
    linarith [inv_pos.2 hq0]
  let r : ℝ≥0∞ := ENNReal.ofReal r_real
  have : Fact (1 ≤ r) := ⟨ENNReal.one_le_ofReal.2 hr1.le⟩
  have htriple : q.HolderTriple r p := by
    refine ⟨?_⟩
    have hq_eq : q = ENNReal.ofReal q.toReal := (ENNReal.ofReal_toReal hq).symm
    have hp_eq : p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hp).symm
    rw [hq_eq, hp_eq, ← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hq0,
      ← ENNReal.ofReal_inv_of_pos (inv_pos.2 hr_diff),
      ← ENNReal.ofReal_add (inv_nonneg.2 hq0.le) (inv_nonneg.2 (inv_pos.2 hr_diff).le)]
    congr 1; rw [inv_inv]; ring
  obtain ⟨l₀, A₀, B₀, h₀⟩ := hT
  refine le_csInf ⟨_, l₀, A₀, B₀, h₀, rfl⟩ ?_
  rintro _ ⟨lam, A, B, rfl, rfl⟩
  let α : ℝ := p.toReal / q.toReal
  have hα0 : 0 < α := div_pos hp0 hq0
  let μ_val (n : ℕ) : ℂ := if lam n = 0 then 0 else lam n * ((‖lam n‖ ^ (α - 1) : ℝ) : ℂ)
  let η_val (n : ℕ) : ℂ := ((‖lam n‖ ^ (1 - α) : ℝ) : ℂ)
  have hμ_norm (n : ℕ) : ‖μ_val n‖ = ‖lam n‖ ^ α := by
    by_cases hn : lam n = 0
    · simp [μ_val, hn, Real.zero_rpow hα0.ne']
    · have hnp : 0 < ‖lam n‖ := norm_pos_iff.2 hn
      simp only [μ_val, hn, ↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hnp.le _)]
      calc ‖lam n‖ * ‖lam n‖ ^ (α - 1)
          = ‖lam n‖ ^ (1 : ℝ) * ‖lam n‖ ^ (α - 1) := by rw [Real.rpow_one]
        _ = ‖lam n‖ ^ α := by rw [← Real.rpow_add hnp, add_sub_cancel]
  have hμ_mem : Memℓp μ_val q := by
    refine (memℓp_gen_iff hq0).2 ?_
    have heq : (fun n ↦ ‖μ_val n‖ ^ q.toReal) = fun n ↦ ‖lam n‖ ^ p.toReal := funext fun n ↦ by
      rw [hμ_norm n, ← Real.rpow_mul (norm_nonneg _), show α * q.toReal = p.toReal by
        dsimp only [α]; exact div_mul_cancel₀ _ hq0.ne']
    rw [heq]; exact (lp.memℓp lam).summable hp0
  have hη_norm (n : ℕ) : ‖η_val n‖ = ‖lam n‖ ^ (1 - α) := by
    simp [η_val, Real.rpow_nonneg (norm_nonneg _)]
  have hr0 : 0 < r.toReal := by
    simpa only [r, ENNReal.toReal_ofReal (zero_le_one.trans hr1.le)] using zero_lt_one.trans hr1
  have hr_val : r.toReal = r_real := ENNReal.toReal_ofReal (zero_le_one.trans hr1.le)
  have hexp : (1 - α) * r.toReal = p.toReal := by
    rw [hr_val]; dsimp only [α, r_real]
    have hne1 : p.toReal ≠ 0 := hp0.ne'
    have hne2 : q.toReal ≠ 0 := hq0.ne'
    have hne3 : p.toReal⁻¹ - q.toReal⁻¹ ≠ 0 := hr_diff.ne'
    field_simp
  have hη_mem : Memℓp η_val r := by
    refine (memℓp_gen_iff hr0).2 ?_
    have heq : (fun n ↦ ‖η_val n‖ ^ r.toReal) = fun n ↦ ‖lam n‖ ^ p.toReal := funext fun n ↦ by
      rw [hη_norm n, ← Real.rpow_mul (norm_nonneg _), hexp]
    rw [heq]; exact (lp.memℓp lam).summable hp0
  let μ : lp (fun _ : ℕ ↦ ℂ) q := ⟨μ_val, hμ_mem⟩
  let η : lp (fun _ : ℕ ↦ ℂ) r := ⟨η_val, hη_mem⟩
  let Mη_bil : lp (fun _ : ℕ ↦ ℂ) r →L[ℂ] lp (fun _ : ℕ ↦ ℂ) q →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p :=
    lp.holderL (p := r) (q := q) p (fun _ ↦ ContinuousLinearMap.mul ℂ ℂ) (K := (1 : ℝ≥0))
      (fun _ ↦ by simpa only [NNReal.coe_one] using ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
  let Mη : lp (fun _ : ℕ ↦ ℂ) q →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p := Mη_bil η
  have hfac : A.comp ((lp.diagInftyToLp p lam).comp B) =
      (A.comp Mη).comp ((lp.diagInftyToLp q μ).comp B) := by
    ext x; simp only [comp_apply]; congr 1; ext n
    have hMη_app : (Mη ((lp.diagInftyToLp q μ) (B x))) n =
        η_val n * (μ_val n * B x n) := by
      simp only [Mη, Mη_bil, lp.holderL, LinearMap.mkContinuous₂_apply,
        lp.coe_holderₗ_apply_apply, ContinuousLinearMap.mul_apply', lp.diagInftyToLp_apply]
      rfl
    rw [lp.diagInftyToLp_apply, hMη_app]
    by_cases hn : lam n = 0
    · simp [hn, μ_val, η_val]
    · have hnp : 0 < ‖lam n‖ := norm_pos_iff.2 hn
      simp only [μ_val, η_val, hn, ↓reduceIte]
      have hpow1 : ((‖lam n‖ ^ (1 - α) : ℝ) : ℂ) * ((‖lam n‖ ^ (α - 1) : ℝ) : ℂ) = 1 := by
        norm_cast; rw [← Real.rpow_add hnp]; ring_nf; simp
      calc lam n * B x n = (lam n * 1) * B x n := by ring
        _ = (lam n * (((‖lam n‖ ^ (1 - α) : ℝ) : ℂ) * ((‖lam n‖ ^ (α - 1) : ℝ) : ℂ))) * B x n := by
            rw [hpow1]
        _ = _ := by ring
  have hμ_le : ‖μ‖ ≤ ‖lam‖ ^ α := by
    refine lp.norm_le_of_forall_sum_le hq0 (Real.rpow_nonneg (norm_nonneg _) _) fun s ↦ ?_
    calc ∑ n ∈ s, ‖μ n‖ ^ q.toReal
        = ∑ n ∈ s, ‖lam n‖ ^ p.toReal := Finset.sum_congr rfl fun n _ ↦ by
          rw [show μ n = μ_val n from rfl, hμ_norm n, ← Real.rpow_mul (norm_nonneg _),
            show α * q.toReal = p.toReal by dsimp only [α]; exact div_mul_cancel₀ _ hq0.ne']
      _ ≤ ‖lam‖ ^ p.toReal := lp.sum_rpow_le_norm_rpow hp0 lam s
      _ = (‖lam‖ ^ α) ^ q.toReal := by
          rw [← Real.rpow_mul (norm_nonneg _),
            show α * q.toReal = p.toReal by dsimp only [α]; exact div_mul_cancel₀ _ hq0.ne']
  have hη_le : ‖η‖ ≤ ‖lam‖ ^ (1 - α) := by
    refine lp.norm_le_of_forall_sum_le hr0 (Real.rpow_nonneg (norm_nonneg _) _) fun s ↦ ?_
    calc ∑ n ∈ s, ‖η n‖ ^ r.toReal
        = ∑ n ∈ s, ‖lam n‖ ^ p.toReal := Finset.sum_congr rfl fun n _ ↦ by
          rw [show η n = η_val n from rfl, hη_norm n, ← Real.rpow_mul (norm_nonneg _), hexp]
      _ ≤ ‖lam‖ ^ p.toReal := lp.sum_rpow_le_norm_rpow hp0 lam s
      _ = (‖lam‖ ^ (1 - α)) ^ r.toReal := by rw [← Real.rpow_mul (norm_nonneg _), hexp]
  have hMη_le : ‖Mη‖ ≤ ‖lam‖ ^ (1 - α) := by
    have hhl : ‖Mη_bil‖ ≤ ((1 : ℝ≥0) : ℝ) := lp.norm_holderL_le p _ _
    exact (Mη_bil.le_opNorm η).trans
      ((mul_le_of_le_one_left (norm_nonneg η) (by simpa using hhl)).trans hη_le)
  calc (A.comp ((lp.diagInftyToLp p lam).comp B)).pNuclearNorm q
      ≤ ‖A.comp Mη‖ * ‖μ‖ * ‖B‖ := pNuclearNorm_le_of_eq μ (A.comp Mη) B hfac
    _ ≤ (‖A‖ * ‖Mη‖) * ‖lam‖ ^ α * ‖B‖ := by gcongr; exact opNorm_comp_le _ _
    _ ≤ (‖A‖ * ‖lam‖ ^ (1 - α)) * ‖lam‖ ^ α * ‖B‖ := by gcongr
    _ = ‖A‖ * ‖lp.diagInftyToLp p lam‖ * ‖B‖ := by
        rw [lp.norm_diagInftyToLp_eq, mul_assoc ‖A‖, ← Real.rpow_add' (norm_nonneg _)
          (by linarith : (1 - α) + α ≠ 0), sub_add_cancel, Real.rpow_one]

end CompactAndMonotonicity

section Ideal

/-- The operator ideal $\mathcal{N}_p$ of $p$-nuclear operators ($1 \le p < \infty$). -/
def pNuclearIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) : OperatorIdeal.{u} where
  component E F :=
    { carrier := {T : E →L[ℂ] F | T.IsPNuclearOperator p}
      zero_mem' := isPNuclearOperator_zero p
      add_mem' := fun hS hT ↦ hS.add hp hT
      smul_mem' := fun c _ hT ↦ hT.smul c }
  smulRight_mem f y := isPNuclearOperator_smulRight p f y
  comp_mem S _ R hT := (hT.comp_clm R).clm_comp S

@[simp, grind =]
theorem mem_pNuclearIdeal_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {T : E →L[ℂ] F} :
    T ∈ (pNuclearIdeal.{u} p hp).component E F ↔ T.IsPNuclearOperator p :=
  Iff.rfl

/-- Every $p$-nuclear operator is compact: $\mathcal{N}_p \subseteq \mathcal{K}$. -/
theorem pNuclearIdeal_le_compactIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    pNuclearIdeal.{u} p hp ≤ compactIdeal.{u} :=
  fun {_ _} _ _ _ _ _ _ _ hT ↦ hT.isCompactOperator hp

/-- Inclusion of $p$-nuclear ideals for $1 \le p \le q < \infty$. -/
theorem pNuclearIdeal_mono {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (hp : p ≠ ∞) (hq : q ≠ ∞) :
    pNuclearIdeal.{u} p hp ≤ pNuclearIdeal.{u} q hq :=
  fun {_ _} _ _ _ _ _ _ _ hT ↦ hT.mono_exponent hpq hq

/-- The normed operator ideal $(\mathcal{N}_p, \nu_p)$ ($1 \le p < \infty$). -/
def pNuclearNormedIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) : NormedOperatorIdeal.{u} where
  toOperatorIdeal := pNuclearIdeal.{u} p hp
  opNorm T := T.val.pNuclearNorm p
  opNorm_add_le S T := pNuclearNorm_add_le hp S.property T.property
  opNorm_smul c T := pNuclearNorm_smul c T.property
  norm_le_opNorm T := norm_le_pNuclearNorm T.property
  opNorm_smulRight f y := pNuclearNorm_smulRight p f y
  opNorm_comp_le S T R := pNuclearNorm_comp_le S T.property R

@[simp]
theorem pNuclearNormedIdeal_toOperatorIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (pNuclearNormedIdeal.{u} p hp).toOperatorIdeal = pNuclearIdeal.{u} p hp := rfl

@[simp]
theorem pNuclearNormedIdeal_opNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : (pNuclearIdeal.{u} p hp).component E F) :
    (pNuclearNormedIdeal.{u} p hp).opNorm T = T.val.pNuclearNorm p := rfl

/-- The Banach operator ideal $(\mathcal{N}_p, \nu_p)$ ($1 \le p < \infty$). -/
def pNuclearBanachIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) : BanachOperatorIdeal.{u} where
  toNormedOperatorIdeal := pNuclearNormedIdeal.{u} p hp
  completeSpace E F := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    have hsub_ex : ∀ k : ℕ, ∃ n : ℕ, ∀ m ≥ n, ∀ r ≥ n, dist (u m) (u r) < (1 / 2 : ℝ) ^ k :=
      fun k ↦ Metric.cauchySeq_iff.1 hu ((1 / 2 : ℝ) ^ k) (by positivity)
    choose m₀ hm₀ using hsub_ex
    let φ : ℕ → ℕ := Nat.rec (m₀ 0) fun k prev ↦ max (prev + 1) (m₀ (k + 1))
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
      change φ k < max (φ k + 1) (m₀ (k + 1))
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hφ_ge (k : ℕ) : m₀ k ≤ φ k := by
      cases k with
      | zero => exact le_rfl
      | succ k => exact le_max_right _ _
    let d (k : ℕ) : E →L[ℂ] F :=
      (u (φ (k + 1))).toContinuousLinearMap - (u (φ k)).toContinuousLinearMap
    have hd_mem (k : ℕ) : d k ∈ (pNuclearIdeal.{u} p hp).component E F :=
      (pNuclearIdeal.{u} p hp).sub_mem (u (φ (k + 1))).mem_component (u (φ k)).mem_component
    have hd_norm (k : ℕ) : (d k).pNuclearNorm p < (1 / 2 : ℝ) ^ k := by
      have hdist := hm₀ k (φ (k + 1)) ((hφ_ge k).trans (hφ_strict.monotone (Nat.le_succ k)))
        (φ k) (hφ_ge k)
      rw [dist_eq_norm] at hdist
      change (d k).pNuclearNorm p < (1 / 2 : ℝ) ^ k at hdist
      exact hdist
    have hd_sum : Summable fun k ↦ (d k).pNuclearNorm p :=
      Summable.of_nonneg_of_le (fun _ ↦ pNuclearNorm_nonneg p _) (fun k ↦ (hd_norm k).le)
        summable_geometric_two
    obtain ⟨hd_op_sum, hd_tsum_mem⟩ := IsPNuclearOperator.tsum hp hd_mem hd_sum
    let Tlim : E →L[ℂ] F := (u (φ 0)).toContinuousLinearMap + ∑' k, d k
    have hTlim_mem : Tlim ∈ (pNuclearIdeal.{u} p hp).component E F :=
      (pNuclearIdeal.{u} p hp).add_mem (u (φ 0)).mem_component hd_tsum_mem
    refine ⟨⟨Tlim, hTlim_mem⟩, tendsto_nhds_of_cauchySeq_of_subseq hu hφ_strict.tendsto_atTop ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htail_lim : Tendsto (fun j ↦ ∑' k, (d (k + j)).pNuclearNorm p) atTop (𝓝 0) := by
      have htsum_eq (j : ℕ) :
          ∑' k, (d (k + j)).pNuclearNorm p =
            (∑' k, (d k).pNuclearNorm p) - ∑ k ∈ Finset.range j, (d k).pNuclearNorm p :=
        eq_sub_of_add_eq' (hd_sum.sum_add_tsum_nat_add j)
      simp_rw [htsum_eq]
      simpa [sub_self] using
        (tendsto_const_nhds (x := ∑' k, (d k).pNuclearNorm p)).sub
          hd_sum.hasSum.tendsto_sum_nat
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 htail_lim ε hε
    refine ⟨J, fun j hj ↦ ?_⟩
    have hdiff_eq : (u (φ j)).toContinuousLinearMap - Tlim = -∑' k, d (k + j) := by
      have hsplit : ∑' k, d k = (∑ k ∈ Finset.range j, d k) + ∑' k, d (k + j) :=
        (hd_op_sum.sum_add_tsum_nat_add j).symm
      have htele : ∑ k ∈ Finset.range j, d k =
          (u (φ j)).toContinuousLinearMap - (u (φ 0)).toContinuousLinearMap :=
        Finset.sum_range_sub (fun k ↦ (u (φ k)).toContinuousLinearMap) j
      rw [show Tlim = (u (φ 0)).toContinuousLinearMap + ∑' k, d k from rfl, hsplit, htele]
      abel
    have htail_mem (k : ℕ) : d (k + j) ∈ (pNuclearIdeal.{u} p hp).component E F := hd_mem (k + j)
    have htail_sum : Summable fun k ↦ (d (k + j)).pNuclearNorm p :=
      (summable_nat_add_iff j).2 hd_sum
    have hnorm_le : ‖u (φ j) - ⟨Tlim, hTlim_mem⟩‖ ≤ ∑' k, (d (k + j)).pNuclearNorm p := by
      change ((u (φ j)).toContinuousLinearMap - Tlim).pNuclearNorm p ≤
        ∑' k, (d (k + j)).pNuclearNorm p
      rw [hdiff_eq, pNuclearNorm_neg (IsPNuclearOperator.tsum hp htail_mem htail_sum).2]
      exact pNuclearNorm_tsum_le hp htail_mem htail_sum
    have hJt := hJ j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k ↦ pNuclearNorm_nonneg p _)] at hJt
    rw [dist_eq_norm]
    exact hnorm_le.trans_lt hJt

@[simp]
theorem pNuclearBanachIdeal_toOperatorIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (pNuclearBanachIdeal.{u} p hp).toOperatorIdeal = pNuclearIdeal.{u} p hp := rfl

@[simp]
theorem pNuclearBanachIdeal_opNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : (pNuclearIdeal.{u} p hp).component E F) :
    (pNuclearBanachIdeal.{u} p hp).opNorm T = T.val.pNuclearNorm p := rfl

end Ideal

section Witnesses

/-- Positive witness: the identity operator on `ℂ` is $p$-nuclear with
$\nu_p(\mathrm{id}_{\mathbb{C}}) = 1$. -/
theorem id_complex_isPNuclearOperator (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (ContinuousLinearMap.id ℂ ℂ).IsPNuclearOperator p := by
  have hid : ContinuousLinearMap.id ℂ ℂ = (ContinuousLinearMap.id ℂ ℂ).smulRight (1 : ℂ) :=
    ContinuousLinearMap.ext fun z ↦ by simp
  rw [hid]
  exact isPNuclearOperator_smulRight p (ContinuousLinearMap.id ℂ ℂ) 1

/-- Exact $p$-nuclear norm of the identity on `ℂ`. -/
theorem pNuclearNorm_id_complex (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (ContinuousLinearMap.id ℂ ℂ).pNuclearNorm p = 1 := by
  have hid : ContinuousLinearMap.id ℂ ℂ = (ContinuousLinearMap.id ℂ ℂ).smulRight (1 : ℂ) :=
    ContinuousLinearMap.ext fun z ↦ by simp
  rw [hid, pNuclearNorm_smulRight, ContinuousLinearMap.norm_id, norm_one, mul_one]

/-- Negative witness: the identity operator on `ℓ²(ℕ, ℂ)` is not $p$-nuclear for
$1 \le p < \infty$. -/
theorem not_isPNuclearOperator_id_lp_two {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ¬ (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).IsPNuclearOperator p := fun h ↦
  id_notMem_compactIdeal_lp_two (pNuclearIdeal_le_compactIdeal.{0} p hp h)

end Witnesses

end ContinuousLinearMap

end
