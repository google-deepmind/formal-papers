/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.EllipticBoundarySystems.SobolevAlgebra
import PaperLib.Analysis.EllipticBoundarySystems.SobolevEmbeddingTools
import PaperLib.Analysis.Sobolev.WkpReflexive
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Holder.Inclusion
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Density
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Morrey
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.RellichKondrachov
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Supercritical Sobolev Continuous Embedding, Product Estimates, and $C^r$ Composition

Supercritical ($n < 2r$) analysis for the integer Hilbert--Sobolev space
$H^r(\Omega) = W^{r,2}(\Omega)$ on bounded Lipschitz domains $\Omega \subseteq \mathbb{R}^n$
(`MeasureTheory.IsBoundedLipschitzDomain`):

1. **Compact Morrey embedding into $C(\overline{\Omega})$ and $L^2(\Omega)$**:
   constructs the canonical bounded compact linear operator
   `TauCeti.Wkp.continuousRepresentativeL : Wkp volume Ω 2 r →L[ℝ] (closure Ω →ᵇ ℝ)`
   assigning to each $u \in H^r(\Omega)$ its unique continuous representative on
   $\overline{\Omega}$, proves Rellich--Kondrachov compactness of `Wkp.valueL r` for $r > 0$,
   and extracts simultaneous weakly-$H^r$, uniformly-$C(\overline{\Omega})$, and
   strongly-$L^2(\Omega)$ convergent subsequences from norm-bounded sequences.
2. **Multilinear iterated-derivative product estimates and Banach algebra structure**:
   proves the supercritical $L^2(\Omega)$ product bound for arbitrary finite products of
   iterated Fréchet derivatives of total order $\sum_{j=1}^s m_j \le r$ and packages the
   canonical supercritical Banach algebra product `TauCeti.Wkp.mul`.
3. **Sharp $C^r$ nonlinear composition (Nemytskii operator) without $F(0) = 0$**:
   for any $F \in C^r(\mathbb{R}, \mathbb{R})$ (only $C^r$, not $C^{r+1}$, and without
   $F(0) = 0$), proves that $u \mapsto F \circ u$ maps $H^r(\Omega)$ uniquely into
   $H^r(\Omega)$ (`TauCeti.Wkp.comp`) with the explicit Faà di Bruno polynomial estimate
   $\|F \circ u\|_{H^r} \le C_{\Omega,n,r} M_{F,r}(C_{\mathrm{emb}}\|u\|_{H^r}) (1+\|u\|_{H^r})^r$
   and nondecreasing uniform ball bounds, proved via smooth density, reflexivity, and weak
   lower semicontinuity of the $H^r(\Omega)$ norm.
4. **Uniform positivity and two-sided bounds on $H^r(\Omega)$ balls**:
   for every continuous strictly positive $F : \mathbb{R} \to (0, \infty)$ and $B \ge 0$,
   establishes explicit uniform bounds $0 < \underline{\lambda}(B) \le F(u(x)) \le
   \overline{\lambda}(B)$ across the closed $H^r(\Omega)$-ball of radius $B$.

## Main declarations

* `TauCeti.contDiffBallSup`, `TauCeti.contDiffBallSup_def`, `TauCeti.contDiffBallSup_nonneg`,
  `TauCeti.abs_iteratedDeriv_le_contDiffBallSup`, `TauCeti.contDiffBallSup_mono`,
  `TauCeti.continuousOn_contDiffBallSup`.
* `TauCeti.Wkp.exists_isCompactOperator_toBoundedContinuousFunction`,
  `TauCeti.Wkp.continuousRepresentativeL`, `TauCeti.Wkp.continuousRepresentativeL_ae`,
  `TauCeti.Wkp.value_ae_eq_continuousRepresentativeL`,
  `TauCeti.Wkp.continuousRepresentativeL_eq_of_ae_eq`,
  `TauCeti.Wkp.isCompactOperator_continuousRepresentativeL`,
  `TauCeti.Wkp.isCompactOperator_valueL_of_pos`,
  `TauCeti.Wkp.exists_subseq_tendsto_weak_and_continuousRepresentativeL`.
* `TauCeti.Wkp.exists_lpNorm_prod_iteratedFDeriv_le`,
  `TauCeti.Wkp.exists_lpNorm_prod_iteratedFDeriv_self_le`,
  `TauCeti.Wkp.mul`, `TauCeti.Wkp.value_mul_ae`, `TauCeti.Wkp.continuousRepresentativeL_mul`,
  `TauCeti.Wkp.exists_norm_mul_le`.
* `TauCeti.Wkp.exists_cr_comp_bound`, `TauCeti.Wkp.comp`, `TauCeti.Wkp.value_comp_ae`,
  `TauCeti.Wkp.continuousRepresentativeL_comp`, `TauCeti.Wkp.exists_norm_comp_le`,
  `TauCeti.Wkp.exists_comp_ball_bound`, `TauCeti.Wkp.pos_bounds_comp_on_ball`,
  `TauCeti.Wkp.exists_pos_bounds_comp_on_ball`, `TauCeti.Wkp.supercritical_comp_witness_ball2`.
-/

public section

noncomputable section

namespace TauCeti

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal InnerProductSpace
  NNReal Topology

/-! ### Section 1: Compact-Ball $C^r$ Derivative Supremum -/

section ContDiffBallSup

/-- The compact-ball $C^r$ derivative supremum
$M_{F,r}(R) = \max_{0 \le k \le r} \sup_{|t| \le R} |F^{(k)}(t)|$. -/
def contDiffBallSup (F : ℝ → ℝ) (r : ℕ) (R : ℝ) : ℝ :=
  Finset.sup' (Finset.range (r + 1)) Finset.nonempty_range_add_one
    fun k ↦ sSup ((fun t ↦ |iteratedDeriv k F t|) '' Icc (-R) R)

/-- Definitional unfolding of `contDiffBallSup`. -/
theorem contDiffBallSup_def (F : ℝ → ℝ) (r : ℕ) (R : ℝ) :
    contDiffBallSup F r R =
      Finset.sup' (Finset.range (r + 1)) Finset.nonempty_range_add_one
        fun k ↦ sSup ((fun t ↦ |iteratedDeriv k F t|) '' Icc (-R) R) := by
  rfl

private lemma bddAbove_image_abs_iteratedDeriv {F : ℝ → ℝ} {r k : ℕ} (hF : ContDiff ℝ r F)
    (hk : k ≤ r) (R : ℝ) : BddAbove ((fun t ↦ |iteratedDeriv k F t|) '' Icc (-R) R) :=
  (isCompact_Icc.image (hF.continuous_iteratedDeriv k (by exact_mod_cast hk)).abs).bddAbove

private lemma zero_mem_Icc_neg_self {R : ℝ} (hR : 0 ≤ R) : (0 : ℝ) ∈ Icc (-R) R :=
  ⟨by linarith, hR⟩

/-- For `F ∈ C^r(ℝ)`, `k ≤ r`, and `|t| ≤ R`, `|iteratedDeriv k F t| ≤ contDiffBallSup F r R`. -/
theorem abs_iteratedDeriv_le_contDiffBallSup {F : ℝ → ℝ} {r : ℕ} (hF : ContDiff ℝ r F)
    {R : ℝ} {k : ℕ} (hk : k ≤ r) {t : ℝ} (ht : |t| ≤ R) :
    |iteratedDeriv k F t| ≤ contDiffBallSup F r R := by
  rw [contDiffBallSup_def]
  refine le_trans (le_csSup (bddAbove_image_abs_iteratedDeriv hF hk R) ⟨t, abs_le.mp ht, rfl⟩)
    (Finset.le_sup' (f := fun j ↦ sSup ((fun s ↦ |iteratedDeriv j F s|) '' Icc (-R) R))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

/-- `contDiffBallSup F r R` is nonnegative whenever `F ∈ C^r(ℝ)` and `0 ≤ R`. -/
theorem contDiffBallSup_nonneg {F : ℝ → ℝ} {r : ℕ} (hF : ContDiff ℝ r F)
    {R : ℝ} (hR : 0 ≤ R) : 0 ≤ contDiffBallSup F r R :=
  (abs_nonneg _).trans
    (abs_iteratedDeriv_le_contDiffBallSup hF (Nat.zero_le r) (t := 0) (by simpa using hR))

/-- `contDiffBallSup F r` is monotone on `[0, ∞)` when `F ∈ C^r(ℝ)`. -/
theorem contDiffBallSup_mono {F : ℝ → ℝ} {r : ℕ} (hF : ContDiff ℝ r F)
    {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) :
    contDiffBallSup F r R₁ ≤ contDiffBallSup F r R₂ := by
  rw [contDiffBallSup_def, Finset.sup'_le_iff]
  intro k hk
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hne : ((fun t ↦ |iteratedDeriv k F t|) '' Icc (-R₁) R₁).Nonempty :=
    ⟨|iteratedDeriv k F 0|, 0, zero_mem_Icc_neg_self hR₁, rfl⟩
  exact (csSup_le_csSup (bddAbove_image_abs_iteratedDeriv hF hkr R₂) hne
    (image_mono (Icc_subset_Icc (neg_le_neg hR) hR))).trans
    (Finset.le_sup' (f := fun j ↦ sSup ((fun s ↦ |iteratedDeriv j F s|) '' Icc (-R₂) R₂)) hk)

private lemma continuousOn_sSup_image_Icc {g : ℝ → ℝ} (hg : Continuous g) :
    ContinuousOn (fun R : ℝ ↦ sSup (g '' Icc (-R) R)) (Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro R hR ε hε
  have huc : UniformContinuousOn g (Icc (-(R + 1)) (R + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun R' hR' hdist ↦ ?_⟩
  have hlt1 : |R' - R| < 1 := by
    simpa only [Real.dist_eq] using lt_of_lt_of_le hdist (min_le_left _ _)
  have hltδ : |R' - R| < δ := by
    simpa only [Real.dist_eq] using lt_of_lt_of_le hdist (min_le_right _ _)
  have hle_side : ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B → A ≤ R + 1 → B ≤ R + 1 → |A - B| < δ →
      sSup (g '' Icc (-A) A) ≤ sSup (g '' Icc (-B) B) + ε / 2 := by
    intro A B hA0 hB0 hAR hBR hAB
    refine csSup_le ⟨g 0, 0, zero_mem_Icc_neg_self hA0, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have hBB : -B ≤ B := by linarith
    let s : ℝ := (projIcc (-B) B hBB t : ℝ)
    have hs_mem : s ∈ Icc (-B) B := (projIcc (-B) B hBB t).property
    have hts : |t - s| ≤ |A - B| := by
      by_cases h1 : t < -B
      · have hs_eq : s = -B := by simp [s, projIcc_of_le_left hBB h1.le]
        rw [hs_eq, abs_le]
        constructor <;> linarith [ht.1, ht.2, le_abs_self (A - B), neg_le_abs (A - B)]
      · by_cases h2 : B < t
        · have hs_eq : s = B := by simp [s, projIcc_of_right_le hBB h2.le]
          rw [hs_eq, abs_le]
          constructor <;> linarith [ht.1, ht.2, le_abs_self (A - B), neg_le_abs (A - B)]
        · have hs_eq : s = t := by
            simp [s, projIcc_of_mem hBB ⟨not_lt.mp h1, not_lt.mp h2⟩]
          rw [hs_eq, sub_self, abs_zero]; exact abs_nonneg _
    have hgt : |g t - g s| < ε / 2 := by
      simpa only [Real.dist_eq] using hδ_uc t ⟨by linarith [ht.1], by linarith [ht.2]⟩
        s ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
        (by rw [Real.dist_eq]; exact hts.trans_lt hAB)
    have hgs : g s ≤ sSup (g '' Icc (-B) B) :=
      le_csSup (isCompact_Icc.image hg).bddAbove ⟨s, hs_mem, rfl⟩
    linarith [(abs_lt.mp hgt).2]
  have hR'_le : R' ≤ R + 1 := by linarith [(abs_lt.mp hlt1).2]
  have h1 := hle_side hR' hR hR'_le (by linarith) hltδ
  have h2 := hle_side hR hR' (by linarith) hR'_le (by rwa [abs_sub_comm])
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- For `F ∈ C^r(ℝ)`, the map `R ↦ contDiffBallSup F r R` is continuous on `[0, ∞)`. -/
theorem continuousOn_contDiffBallSup {F : ℝ → ℝ} {r : ℕ} (hF : ContDiff ℝ r F) :
    ContinuousOn (contDiffBallSup F r) (Ici 0) := by
  have hcont : ∀ k ∈ Finset.range (r + 1),
      ContinuousOn (fun R : ℝ ↦ sSup ((fun t ↦ |iteratedDeriv k F t|) '' Icc (-R) R)) (Ici 0) :=
    fun k hk ↦ continuousOn_sSup_image_Icc
      (hF.continuous_iteratedDeriv k
        (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).abs
  have haux : ∀ (s : Finset ℕ) (hs : s.Nonempty),
      (∀ k ∈ s, ContinuousOn
        (fun R : ℝ ↦ sSup ((fun t ↦ |iteratedDeriv k F t|) '' Icc (-R) R)) (Ici 0)) →
      ContinuousOn (fun R : ℝ ↦ Finset.sup' s hs
        (fun k ↦ sSup ((fun t ↦ |iteratedDeriv k F t|) '' Icc (-R) R))) (Ici 0) := by
    intro s
    refine Finset.induction_on s (fun hs _ ↦ (Finset.not_nonempty_empty hs).elim) ?_
    intro a t _ ih _ hmem
    by_cases ht : t.Nonempty
    · exact ((hmem a (Finset.mem_insert_self a t)).sup
        (ih ht fun k hk ↦ hmem k (Finset.mem_insert_of_mem hk))).congr
          fun R _ ↦ by simp [Finset.sup'_insert ht]
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
      exact (hmem a (Finset.mem_singleton_self a)).congr fun R _ ↦ by simp
  exact haux (Finset.range (r + 1)) Finset.nonempty_range_add_one hcont

end ContDiffBallSup

/-! ### Section 2: Private Functional-Analytic and Geometric Helpers -/

section PrivateHelpers

private lemma dim_pos_of_isBoundedLipschitzDomain {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedLipschitzDomain Ω) : 0 < n := by
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨_, _, _, hL⟩
  exact (hasLipschitzBoundary_iff.mp hL).1

private lemma norm_le_of_tendsto_toWeakSpace_of_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : ℕ → X} {x : X} {M : ℕ → ℝ} {L : ℝ}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ X (u k)) atTop (𝓝 (toWeakSpace ℝ X x)))
    (hM_lim : Tendsto M atTop (𝓝 L)) (hbound : ∀ k, ‖u k‖ ≤ M k) :
    ‖x‖ ≤ L := by
  obtain ⟨g, hg_norm, hgx⟩ := exists_dual_vector'' ℝ x
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hgx
  have hlim : Tendsto (fun k ↦ g (u k)) atTop (𝓝 (g x)) :=
    ((LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ X) g).tendsto
      (toWeakSpace ℝ X x)).comp hweak
  rw [← hgx]
  refine le_of_tendsto_of_tendsto hlim hM_lim (.of_forall fun k ↦ ?_)
  calc g (u k) ≤ |g (u k)| := le_abs_self _
    _ = ‖g (u k)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖g‖ * ‖u k‖ := g.le_opNorm (u k)
    _ ≤ 1 * ‖u k‖ := mul_le_mul_of_nonneg_right hg_norm (norm_nonneg _)
    _ = ‖u k‖ := one_mul _
    _ ≤ M k := hbound k

private lemma eq_of_tendsto_toWeakSpace_of_tendsto_map {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) {u : ℕ → X} {x : X} {y : Y}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ X (u k)) atTop (𝓝 (toWeakSpace ℝ X x)))
    (hstrong : Tendsto (fun k ↦ T (u k)) atTop (𝓝 y)) :
    T x = y := by
  obtain ⟨g, _, hgnorm⟩ := exists_dual_vector'' ℝ (T x - y)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hgnorm
  have h1 : Tendsto (fun k ↦ g (T (u k))) atTop (𝓝 (g (T x))) :=
    ((LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ X) (g.comp T)).tendsto
      (toWeakSpace ℝ X x)).comp hweak
  have h2 : Tendsto (fun k ↦ g (T (u k))) atTop (𝓝 (g y)) :=
    (g.continuous.tendsto y).comp hstrong
  have heq : g (T x) = g y := tendsto_nhds_unique h1 h2
  have h0 : ‖T x - y‖ = 0 := by rw [← hgnorm, map_sub, heq, sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

private lemma wkp_value_ae_eq_of_contDiff_value_ae {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} (r : ℕ)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (Wkp.value r (Wkp.restrictL (le_top : Ω ≤ ⊤) r
      (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) r φ)) : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      (φ : E → ℝ) := by
  have h1 := Wkp.value_restrictL_ae (le_top : Ω ≤ ⊤) r
    (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) r φ)
  have htop := ae_restrict_of_ae_restrict_of_subset (le_top : Ω ≤ ⊤)
    (testFunctionLp_apply_ae (mu := volume) (Omega := (⊤ : Opens E)) 2 φ)
  filter_upwards [h1, htop] with x hx1 hx2
  rw [hx1, Wkp.value_ofTestFunctionₗ]
  exact hx2

private lemma exists_smooth_seq_wkp {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (r : ℕ) (u : Wkp volume Ω 2 r) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ),
      Tendsto (fun k ↦ Wkp.restrictL (le_top : Ω ≤ ⊤) r
        (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) r (φ k))) atTop (𝓝 u) := by
  have hdense := Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomainWith
    (mu := volume) (p := 2) (by simp) hΩ hb r
  have hmem : ∀ k : ℕ, ∃ φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ),
      dist (Wkp.restrictL (le_top : Ω ≤ ⊤) r
        (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) r φ)) u < (1 : ℝ) / ((k : ℝ) + 1) :=
    fun k ↦ hdense.exists_mem_open Metric.isOpen_ball ⟨u, Metric.mem_ball_self (by positivity)⟩
  choose φ hφ using hmem
  refine ⟨φ, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun k hk ↦ (hφ k).trans (lt_of_le_of_lt ?_ hN)⟩
  gcongr

private lemma split_domain_setup {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (hn : 0 < n) (Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) (L : ℝ≥0),
      (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))).IsLipschitzDomainWith L ∧
      IsBounded (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) ∧
      (Ω : Set (EuclideanSpace ℝ (Fin n))) = (PDE.euclideanSplitEquiv hn) ⁻¹' (Ω' : Set _) ∧
      (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) =
        (PDE.euclideanSplitEquiv hn) '' (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) = n := by
  have hn : 0 < n := dim_pos_of_isBoundedLipschitzDomain hΩ
  let e := PDE.euclideanSplitEquiv hn
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) :=
    ⟨e '' (Ω : Set (EuclideanSpace ℝ (Fin n))), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  obtain ⟨L, hΩ', hb'⟩ := PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hn
  refine ⟨hn, Ω', L, hΩ', hb', (preimage_image_eq _ e.injective).symm, rfl, ?_⟩
  rw [← e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]

private lemma volume_restrict_rpow_ne_top {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {s : Set X} (hb : IsBounded s) {α : ℝ} (hα : 0 ≤ α) :
    (volume.restrict s Set.univ) ^ α ≠ ⊤ := by
  have hfin : volume.restrict s Set.univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top.ne
  exact (ENNReal.rpow_lt_top_of_nonneg hα hfin).ne

end PrivateHelpers

/-! ### Section 3: Supercritical Continuous Representative and Compact Embeddings -/

section ContinuousRepresentative

variable {n r : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- **Supercritical compact Morrey embedding on bounded Lipschitz domains in $\mathbb{R}^n$**:
when `n < 2 * r` and `Ω ⊆ ℝ^n` is a bounded Lipschitz domain, there exists a compact bounded
linear operator `T : W^{r,2}(Ω) →L[ℝ] (closure Ω →ᵇ ℝ)` sending each `u ∈ W^{r,2}(Ω)` to its
continuous representative on `closure Ω`. -/
theorem Wkp.exists_isCompactOperator_toBoundedContinuousFunction
    (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ T : Wkp volume Ω 2 r →L[ℝ] (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) →ᵇ ℝ),
      IsCompactOperator T ∧
        ∀ u : Wkp volume Ω 2 r, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
          T u ⟨x, subset_closure hx⟩ = Wkp.value r u x := by
  obtain ⟨hn, Ω', _, hΩ', hb', hΩΩ', hΩ'im, hrank⟩ := split_domain_setup hΩ
  let e := PDE.euclideanSplitEquiv hn
  have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  have hkp : (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0) <
      (r : ℝ≥0) * (2 : ℝ≥0) := by
    rw [hrank]; exact_mod_cast (by omega : n < r * 2)
  have hpos_exp : (0 : ℝ≥0) <
      1 - (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0) /
        ((r : ℝ≥0) * (2 : ℝ≥0)) := by
    rw [tsub_pos_iff_lt, div_lt_one (zero_le.trans_lt hkp)]; exact hkp
  obtain ⟨K, hK_cpt, hK_ae⟩ :=
    Wkp.exists_isCompactOperator_holder_of_isLipschitzDomain
      (mu := volume) (Ω := Ω') (p := (2 : ℝ≥0)) hkp hΩ'.isLipschitzDomain hb' (β := 0) hpos_exp
  have he_cl : ∀ x : closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
      e x.val ∈ closure (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) := fun x ↦ by
    have hcl : e '' closure (Ω : Set (EuclideanSpace ℝ (Fin n))) = closure (Ω' : Set _) := by
      rw [hΩ'im]; exact e.toHomeomorph.image_closure (Ω : Set (EuclideanSpace ℝ (Fin n)))
    rw [← hcl]; exact mem_image_of_mem e x.property
  let eCl : C(closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
      closure (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))))) :=
    ⟨fun x ↦ ⟨e x.val, he_cl x⟩, (e.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  let pull : (closure (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) →ᵇ ℝ) →L[ℝ]
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) →ᵇ ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ f.compContinuous eCl
        map_add' := fun f g ↦ by ext x; rfl
        map_smul' := fun c f ↦ by ext x; rfl }
      1 fun f ↦ by rw [one_mul]; exact BoundedContinuousFunction.norm_compContinuous_le f eCl
  let Φ : Wkp volume Ω' 2 r ≃ₗᵢ[ℝ] Wkp volume Ω 2 r := PDE.wkpCompLIE e hΩΩ' r
  let Φinv : Wkp volume Ω 2 r →L[ℝ] Wkp volume Ω' 2 r :=
    Φ.symm.toLinearIsometry.toContinuousLinearMap
  let toBCF : HolderSpace 0
      (closure (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))))) ℝ →L[ℝ]
      (closure (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) →ᵇ ℝ) :=
    HolderSpace.toBoundedContinuousFunctionCLM
  let T : Wkp volume Ω 2 r →L[ℝ] (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) →ᵇ ℝ) :=
    (pull.comp toBCF).comp (K.comp Φinv)
  refine ⟨T, ?_, fun u ↦ ?_⟩
  · exact (hK_cpt.comp_clm Φinv).clm_comp (pull.comp toBCF)
  · have h1 : ∀ᵐ x ∂volume, ∀ hx : e x ∈ Ω',
        K (Φ.symm u) ⟨e x, subset_closure hx⟩ = Wkp.value r (Φ.symm u) (e x) :=
      e.measurePreserving.quasiMeasurePreserving.ae (hK_ae (Φ.symm u))
    have h2 : ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
        Wkp.value r (Φ.symm u) (e x) = Wkp.value r u x := by
      have hv := (ae_restrict_iff' Ω.isOpen.measurableSet).mp
        (PDE.value_wkpCompLIE_ae e hΩΩ' r (Φ.symm u))
      filter_upwards [hv] with x hx hxΩ
      have heq := hx hxΩ
      rw [show Φ (Φ.symm u) = u from Φ.apply_symm_apply u] at heq
      exact heq.symm
    filter_upwards [h1, h2] with x hx1 hx2 hxΩ
    have hexΩ' : e x ∈ Ω' := by
      change e x ∈ (Ω' : Set _); rw [hΩ'im]; exact mem_image_of_mem e hxΩ
    have hTapp : T u ⟨x, subset_closure hxΩ⟩ =
        K (Φ.symm u) ⟨e x, subset_closure hexΩ'⟩ := by
      simp only [T, Φinv, toBCF, pull, ContinuousLinearMap.comp_apply,
        LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        BoundedContinuousFunction.compContinuous_apply, eCl, ContinuousMap.coe_mk,
        HolderSpace.toBoundedContinuousFunctionCLM_apply,
        HolderSpace.toBoundedContinuousFunction_apply]
      rfl
    rw [hTapp, hx1 hexΩ', hx2 hxΩ]

/-- The canonical continuous representative map $H^r(\Omega) \to C_b(\overline{\Omega})$ for
supercritical Sobolev spaces ($n < 2r$) on bounded Lipschitz domains $\Omega \subseteq \mathbb{R}^n$
uniquely characterized by agreeing almost everywhere on $\Omega$ with `Wkp.value r u`. -/
def Wkp.continuousRepresentativeL (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    Wkp volume Ω 2 r →L[ℝ] (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) →ᵇ ℝ) :=
  (Wkp.exists_isCompactOperator_toBoundedContinuousFunction hnr hΩ).choose

/-- Definitional unfolding of `Wkp.continuousRepresentativeL`. -/
theorem Wkp.continuousRepresentativeL_def (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    Wkp.continuousRepresentativeL hnr hΩ =
      (Wkp.exists_isCompactOperator_toBoundedContinuousFunction hnr hΩ).choose := by
  rfl

/-- `Wkp.continuousRepresentativeL` is a compact linear operator
$H^r(\Omega) \to C(\overline{\Omega})$. -/
theorem Wkp.isCompactOperator_continuousRepresentativeL (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IsCompactOperator (Wkp.continuousRepresentativeL hnr hΩ) :=
  (Wkp.exists_isCompactOperator_toBoundedContinuousFunction hnr hΩ).choose_spec.1

/-- For every `u ∈ W^{r,2}(Ω)`, `Wkp.continuousRepresentativeL hnr hΩ u` agrees almost everywhere
on `Ω` with `Wkp.value r u`. -/
theorem Wkp.continuousRepresentativeL_ae (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : Wkp volume Ω 2 r) :
    ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      Wkp.continuousRepresentativeL hnr hΩ u ⟨x, subset_closure hx⟩ = Wkp.value r u x :=
  (Wkp.exists_isCompactOperator_toBoundedContinuousFunction hnr hΩ).choose_spec.2 u

/-- Restricted-measure formulation of `Wkp.continuousRepresentativeL_ae`. -/
theorem Wkp.value_ae_eq_continuousRepresentativeL (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : Wkp volume Ω 2 r) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∃ hx : x ∈ Ω,
        Wkp.value r u x = Wkp.continuousRepresentativeL hnr hΩ u ⟨x, subset_closure hx⟩ := by
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
    ae_restrict_of_ae (Wkp.continuousRepresentativeL_ae hnr hΩ u)] with x hxΩ hx
  exact ⟨hxΩ, (hx hxΩ).symm⟩

/-- **Uniqueness of the continuous representative on $\overline{\Omega}$**: any continuous function
`f : closure Ω → ℝ` agreeing almost everywhere on `Ω` with `Wkp.value r u` coincides everywhere on
`closure Ω` with `Wkp.continuousRepresentativeL hnr hΩ u`. -/
theorem Wkp.continuousRepresentativeL_eq_of_ae_eq (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : Wkp volume Ω 2 r) {f : closure (Ω : Set (EuclideanSpace ℝ (Fin n))) → ℝ}
    (hf : Continuous f)
    (hae : ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, f ⟨x, subset_closure hx⟩ = Wkp.value r u x) :
    ∀ y : closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
      Wkp.continuousRepresentativeL hnr hΩ u y = f y := by
  have heq : (Wkp.continuousRepresentativeL hnr hΩ u :
      closure (Ω : Set (EuclideanSpace ℝ (Fin n))) → ℝ) = f := by
    refine IsOpen.ext_closure_of_ae_eq (μ := volume) Ω.isOpen
      (Wkp.continuousRepresentativeL hnr hΩ u).continuous hf ?_
    filter_upwards [Wkp.continuousRepresentativeL_ae hnr hΩ u, hae] with x h1 h2 hxΩ
    exact (h1 hxΩ).trans (h2 hxΩ).symm
  exact congrFun heq

/-- Pointwise uniform bound on $\overline{\Omega}$ for `Wkp.continuousRepresentativeL`. -/
theorem Wkp.abs_continuousRepresentativeL_le (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : Wkp volume Ω 2 r) (y : closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    |Wkp.continuousRepresentativeL hnr hΩ u y| ≤
      ‖Wkp.continuousRepresentativeL hnr hΩ‖ * ‖u‖ := by
  rw [← Real.norm_eq_abs]
  exact ((Wkp.continuousRepresentativeL hnr hΩ u).norm_coe_le_norm y).trans
    ((Wkp.continuousRepresentativeL hnr hΩ).le_opNorm u)

/-- Almost-everywhere $L^\infty(\Omega)$ bound on `Wkp.value r u` in the supercritical regime. -/
theorem Wkp.ae_abs_value_le (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : Wkp volume Ω 2 r) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |Wkp.value r u x| ≤ ‖Wkp.continuousRepresentativeL hnr hΩ‖ * ‖u‖ := by
  filter_upwards [Wkp.value_ae_eq_continuousRepresentativeL hnr hΩ u] with x ⟨hxΩ, hxeq⟩
  rw [hxeq]
  exact Wkp.abs_continuousRepresentativeL_le hnr hΩ u ⟨x, subset_closure hxΩ⟩

/-- **Rellich--Kondrachov compactness of $H^r(\Omega) \hookrightarrow L^2(\Omega)$** for every
positive order $r > 0$ on bounded Lipschitz domains $\Omega \subseteq \mathbb{R}^n$. -/
theorem Wkp.isCompactOperator_valueL_of_pos (hr : 0 < r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IsCompactOperator (Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) r) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨hn, Ω', _, hΩ', hb', hΩΩ', -, -⟩ := split_domain_setup hΩ
  let e := PDE.euclideanSplitEquiv hn
  let Φ : Wkp volume Ω' 2 (k + 1) ≃ₗᵢ[ℝ] Wkp volume Ω 2 (k + 1) := PDE.wkpCompLIE e hΩΩ' (k + 1)
  let Φinv : Wkp volume Ω 2 (k + 1) →L[ℝ] Wkp volume Ω' 2 (k + 1) :=
    Φ.symm.toLinearIsometry.toContinuousLinearMap
  have hmp : MeasurePreserving e
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))))) :=
    PDE.measurePreserving_restrict_of_lie e hΩΩ'
  let Ψ : Lp ℝ 2 (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.compMeasurePreservingₗᵢ ℝ e hmp).toContinuousLinearMap
  have hval' : IsCompactOperator (Wkp.valueL (mu := volume) (Omega := Ω') (p := 2) (k + 1)) :=
    Wkp.isCompactOperator_valueL_of_isLipschitzDomain hΩ'.isLipschitzDomain hb' k
  have hfac : Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) (k + 1) =
      Ψ.comp ((Wkp.valueL (mu := volume) (Omega := Ω') (p := 2) (k + 1)).comp Φinv) := by
    ext u : 1
    apply Lp.ext
    rw [Wkp.valueL_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Wkp.valueL_apply]
    have h1 := Lp.coeFn_compMeasurePreserving (Wkp.value (k + 1) (Φ.symm u)) hmp
    have h2 := PDE.value_wkpCompLIE_ae e hΩΩ' (k + 1) (Φ.symm u)
    rw [show Φ (Φ.symm u) = u from Φ.apply_symm_apply u] at h2
    exact h2.trans h1.symm
  rw [hfac]
  exact (hval'.comp_clm Φinv).clm_comp Ψ

/-- **Simultaneous weak-$H^r$, uniform-$C(\overline{\Omega})$, and strong-$L^2(\Omega)$
subsequence extraction**: every sequence `(u k)` in the closed $H^r(\Omega)$-ball of radius `B`
($n < 2r$, bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^n$) admits a subsequence
converging simultaneously weakly in $H^r(\Omega)$ to some `w` with `‖w‖ ≤ B`, uniformly in
`closure Ω →ᵇ ℝ` to `Wkp.continuousRepresentativeL hnr hΩ w`, and strongly in $L^2(\Omega)$ to
`Wkp.value r w`. -/
theorem Wkp.exists_subseq_tendsto_weak_and_continuousRepresentativeL
    (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {u : ℕ → Wkp volume Ω 2 r} {B : ℝ} (hu : ∀ k, ‖u k‖ ≤ B) :
    ∃ w : Wkp volume Ω 2 r, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ‖w‖ ≤ B ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Wkp volume Ω 2 r) (u (σ k)))
        atTop (𝓝 (toWeakSpace ℝ (Wkp volume Ω 2 r) w)) ∧
      Tendsto (fun k ↦ Wkp.continuousRepresentativeL hnr hΩ (u (σ k)))
        atTop (𝓝 (Wkp.continuousRepresentativeL hnr hΩ w)) ∧
      Tendsto (fun k ↦ Wkp.value r (u (σ k)))
        atTop (𝓝 (Wkp.value r w)) := by
  have hr_pos : 0 < r := by have := dim_pos_of_isBoundedLipschitzDomain hΩ; omega
  have hbdd : IsBounded (range u) :=
    isBounded_iff_forall_norm_le.mpr ⟨B, by rintro _ ⟨k, rfl⟩; exact hu k⟩
  obtain ⟨w, σ₁, hσ₁, hweak₁⟩ :=
    Wkp.exists_subseq_tendsto_toWeakSpace (mu := volume) (Omega := Ω) (p := 2)
      (by norm_num) (by simp) r hbdd
  obtain ⟨f, σ₂, hσ₂, hcont⟩ :=
    (Wkp.isCompactOperator_continuousRepresentativeL hnr hΩ).exists_subseq_tendsto
      (u := fun k ↦ u (σ₁ k)) (fun k ↦ hu (σ₁ k))
  obtain ⟨g, σ₃, hσ₃, hval⟩ :=
    (Wkp.isCompactOperator_valueL_of_pos hr_pos hΩ).exists_subseq_tendsto
      (u := fun k ↦ u (σ₁ (σ₂ k))) (fun k ↦ hu (σ₁ (σ₂ k)))
  let σ : ℕ → ℕ := σ₁ ∘ σ₂ ∘ σ₃
  have hσ : StrictMono σ := hσ₁.comp (hσ₂.comp hσ₃)
  have hweak : Tendsto (fun k ↦ toWeakSpace ℝ (Wkp volume Ω 2 r) (u (σ k)))
      atTop (𝓝 (toWeakSpace ℝ (Wkp volume Ω 2 r) w)) :=
    hweak₁.comp (hσ₂.comp hσ₃).tendsto_atTop
  have hcont' : Tendsto (fun k ↦ Wkp.continuousRepresentativeL hnr hΩ (u (σ k)))
      atTop (𝓝 f) := hcont.comp hσ₃.tendsto_atTop
  have hf_eq : Wkp.continuousRepresentativeL hnr hΩ w = f :=
    eq_of_tendsto_toWeakSpace_of_tendsto_map (Wkp.continuousRepresentativeL hnr hΩ) hweak hcont'
  have hg_eq : Wkp.value r w = g := by
    simpa only [Wkp.valueL_apply] using
      eq_of_tendsto_toWeakSpace_of_tendsto_map
        (Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) r) hweak hval
  have hval' : Tendsto (fun k ↦ Wkp.value r (u (σ k))) atTop (𝓝 g) :=
    hval.congr fun k ↦ Wkp.valueL_apply r (u (σ k))
  have hw_norm : ‖w‖ ≤ B :=
    norm_le_of_tendsto_toWeakSpace_of_le hweak tendsto_const_nhds fun k ↦ hu (σ k)
  exact ⟨w, σ, hσ, hw_norm, hweak, hf_eq ▸ hcont', hg_eq ▸ hval'⟩

end ContinuousRepresentative

/-! ### Section 4: Supercritical Iterated-Derivative Products and Banach Algebra -/

section ProductAndAlgebra

variable {n r : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- Auxiliary `OrderedFinpartition` whose part sizes are an arbitrary tuple of positive natural
numbers `a : Fin k → ℕ` summing to `M`. -/
private def orderedFinpartitionOfPos {k M : ℕ} (a : Fin k → ℕ) (ha : ∀ j, 0 < a j)
    (hsum : ∑ j : Fin k, a j = M) : OrderedFinpartition M := by
  let pref : Fin (k + 1) → ℕ :=
      fun i ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < i.val), a j
  have hpref0 : pref 0 = 0 := by simp [pref]
  have hpref_step : ∀ j : Fin k, pref j.succ = pref j.castSucc + a j := fun j ↦ by
    simp only [pref, Fin.val_succ, Fin.val_castSucc]
    have hfilt : (Finset.univ.filter fun i : Fin k ↦ i.val < j.val + 1) =
        insert j (Finset.univ.filter fun i : Fin k ↦ i.val < j.val) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.ext_iff]; tauto
    rw [hfilt, Finset.sum_insert (by simp)]; ring
  have hpref_mono : Monotone pref :=
    Fin.monotone_iff_le_succ.mpr fun j ↦ by rw [hpref_step]; exact Nat.le_add_right _ _
  have hpref_last : pref (Fin.last k) = M := by
    have hfilt : (Finset.univ.filter fun i : Fin k ↦ i.val < (Fin.last k).val) = Finset.univ := by
      ext i; simp
    simpa [pref, hfilt] using hsum
  have hemb_lt : ∀ (j : Fin k) (t : Fin (a j)), pref j.castSucc + t.val < M := fun j t ↦
    calc pref j.castSucc + t.val < pref j.castSucc + a j := Nat.add_lt_add_left t.isLt _
      _ = pref j.succ := (hpref_step j).symm
      _ ≤ pref (Fin.last k) := hpref_mono (Fin.le_last _)
      _ = M := hpref_last
  let emb : ∀ j : Fin k, Fin (a j) → Fin M := fun j t ↦ ⟨pref j.castSucc + t.val, hemb_lt j t⟩
  have hrange : ∀ (j : Fin k) (x : Fin M),
      x ∈ Set.range (emb j) ↔ pref j.castSucc ≤ x.val ∧ x.val < pref j.succ := fun j x ↦ by
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨Nat.le_add_right _ _, by rw [hpref_step]; exact Nat.add_lt_add_left t.isLt _⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨x.val - pref j.castSucc, ?_⟩, Fin.ext (Nat.add_sub_of_le h1)⟩
      rw [hpref_step] at h2; omega
  refine
    { length := k, partSize := a, partSize_pos := ha, emb := emb
      emb_strictMono := fun j t₁ t₂ h ↦ by
        change pref j.castSucc + t₁.val < pref j.castSucc + t₂.val; exact Nat.add_lt_add_left h _
      parts_strictMono := fun j₁ j₂ h ↦ by
        change pref j₁.castSucc + (a j₁ - 1) < pref j₂.castSucc + (a j₂ - 1)
        have h1 : pref j₁.castSucc + (a j₁ - 1) + 1 = pref j₁.succ := by
          rw [hpref_step]; have := ha j₁; omega
        have h2 : pref j₁.succ ≤ pref j₂.castSucc :=
          hpref_mono (show j₁.succ ≤ j₂.castSucc from h)
        have h3 : 0 < a j₂ := ha j₂
        omega
      disjoint := fun j₁ _ j₂ _ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        rw [hrange] at hx₁ hx₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hpref_mono (show j₁.succ ≤ j₂.castSucc from hlt); omega
        · have := hpref_mono (show j₂.succ ≤ j₁.castSucc from hgt); omega
      cover := fun x ↦ by
        classical
        let S : Finset (Fin (k + 1)) := Finset.univ.filter fun i : Fin (k + 1) ↦ x.val < pref i
        have hSne : S.Nonempty := ⟨Fin.last k, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [hpref_last]; exact x.isLt⟩⟩
        let i₀ := S.min' hSne
        have hi₀_lt : x.val < pref i₀ := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
        have hi₀_pos : 0 < i₀.val := by
          by_contra h0
          have hi₀0 : i₀ = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
          rw [hi₀0, hpref0] at hi₀_lt; omega
        let j : Fin k := ⟨i₀.val - 1, by omega⟩
        have hj_succ : j.succ = i₀ := Fin.ext (by simp [j]; omega)
        have hj_lt : j.castSucc < i₀ := hj_succ ▸ Fin.castSucc_lt_succ
        have hj_le : pref j.castSucc ≤ x.val := by
          by_contra hgt; push Not at hgt
          have hle := Finset.min'_le S j.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
          exact (not_le_of_gt hj_lt) hle
        exact ⟨j, (hrange j x).mpr ⟨hj_le, hj_succ ▸ hi₀_lt⟩⟩ }

private lemma exists_eLpNorm_prod_iteratedFDeriv_le_lipschitz {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω' : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ' : (Ω' : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb' : IsBounded (Ω' : Set (WithLp 2 (ℝ × E))))
    (hr : finrank ℝ (WithLp 2 (ℝ × E)) < 2 * r)
    {s : ℕ} (m : Fin s → ℕ) (hm : ∑ j : Fin s, m j ≤ r) :
    ∃ C : ℝ≥0, ∀ (u : Fin s → Wkp volume Ω' 2 r) (f : Fin s → WithLp 2 (ℝ × E) → ℝ),
      (∀ j, ContDiff ℝ (r : ℕ) (f j)) →
      (∀ j, (Wkp.value r (u j) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω' : Set _)] f j) →
      eLpNorm (fun x ↦ ∏ j : Fin s, ‖iteratedFDeriv ℝ (m j) (f j) x‖) 2
        (volume.restrict (Ω' : Set _)) ≤ C * ∏ j : Fin s, ‖u j‖ₑ := by
  classical
  set X := WithLp 2 (ℝ × E)
  set d := finrank ℝ X
  have hd_pos : 0 < d := by
    have : Nontrivial X :=
      ⟨⟨WithLp.toLp 2 (0, 0), WithLp.toLp 2 (1, 0), fun h ↦ by
        have := congrArg (fun z : X ↦ z.fst) h; simp at this⟩⟩
    exact Module.finrank_pos
  have hmj_le : ∀ j : Fin s, m j ≤ r := fun j ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hm
  obtain ⟨C_emb, hC_emb, -, hmorrey_pt⟩ := PDE.exists_morrey_bounds hΩ' hb' hr
  have hzero_bound : ∀ (u : Wkp volume Ω' 2 r) (f : X → ℝ), Continuous f →
      (Wkp.value r u : X → ℝ) =ᵐ[volume.restrict (Ω' : Set X)] f →
      eLpNorm (fun x ↦ ‖iteratedFDeriv ℝ 0 f x‖) ⊤ (volume.restrict (Ω' : Set X)) ≤
        ENNReal.ofReal C_emb * ‖u‖ₑ := fun u f hf huf ↦ by
    have hae : ∀ᵐ x ∂volume.restrict (Ω' : Set X),
        ‖‖iteratedFDeriv ℝ 0 f x‖‖ ≤ C_emb * ‖u‖ := by
      filter_upwards [ae_restrict_mem Ω'.isOpen.measurableSet] with x hxΩ'
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact hmorrey_pt u f hf huf x hxΩ'
    have hmeas0 : AEStronglyMeasurable (fun x ↦ ‖iteratedFDeriv ℝ 0 f x‖)
        (volume.restrict (Ω' : Set X)) :=
      hf.norm.aestronglyMeasurable.congr
        (.of_forall fun x ↦ by dsimp only; rw [norm_iteratedFDeriv_zero])
    calc eLpNorm (fun x ↦ ‖iteratedFDeriv ℝ 0 f x‖) ⊤ (volume.restrict (Ω' : Set X))
        ≤ (volume.restrict (Ω' : Set X) Set.univ) ^ (⊤ : ℝ≥0∞).toReal⁻¹ *
            ENNReal.ofReal (C_emb * ‖u‖) := eLpNorm_le_of_ae_bound hmeas0 hae
      _ = ENNReal.ofReal C_emb * ‖u‖ₑ := by simp [ENNReal.ofReal_mul hC_emb.le, ofReal_norm]
  let P : Finset (Fin s) := Finset.univ.filter fun j ↦ 0 < m j
  let Z : Finset (Fin s) := Finset.univ.filter fun j ↦ m j = 0
  have hPZ_disj : Disjoint P Z := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hPZ_union : P ∪ Z = Finset.univ := by
    ext j
    simp only [P, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (Nat.eq_zero_or_pos (m j)).symm
  set M := ∑ j ∈ P, m j
  have hM_le : M ≤ r :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P)
      fun _ _ _ ↦ Nat.zero_le _).trans hm
  by_cases hM0 : M = 0
  · have hP_empty : P = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
      have := (Finset.mem_filter.mp hj).2
      have : m j ≤ M := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
      omega
    have hm_zero : ∀ j : Fin s, m j = 0 := fun j ↦ by
      by_contra hne
      have hjP : j ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
      rw [hP_empty] at hjP; exact Finset.notMem_empty j hjP
    have hpow_fin :=
      volume_restrict_rpow_ne_top hb' (inv_nonneg.mpr (ENNReal.toReal_nonneg (a := 2)))
    let K : ℝ≥0∞ := (volume.restrict (Ω' : Set X) Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ *
      (ENNReal.ofReal C_emb) ^ s
    have hK_fin : K ≠ ⊤ :=
      ENNReal.mul_ne_top hpow_fin (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    refine ⟨K.toNNReal, fun u f hf huf ↦ ?_⟩
    rw [ENNReal.coe_toNNReal hK_fin]
    have hmeas_prod : AEStronglyMeasurable (fun x ↦ ∏ j : Fin s, ‖iteratedFDeriv ℝ (m j) (f j) x‖)
        (volume.restrict (Ω' : Set X)) :=
      Finset.aestronglyMeasurable_fun_prod Finset.univ fun j _ ↦
        ((hf j).continuous_iteratedFDeriv (by exact_mod_cast hmj_le j)).norm.aestronglyMeasurable
    have hae_prod : ∀ᵐ x ∂volume.restrict (Ω' : Set X),
        ‖∏ j : Fin s, ‖iteratedFDeriv ℝ (m j) (f j) x‖‖ ≤ C_emb ^ s * ∏ j : Fin s, ‖u j‖ := by
      filter_upwards [ae_restrict_mem Ω'.isOpen.measurableSet] with x hxΩ'
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)]
      have hpow : C_emb ^ s * ∏ j : Fin s, ‖u j‖ = ∏ j : Fin s, (C_emb * ‖u j‖) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hpow]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
      rw [hm_zero j, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact hmorrey_pt (u j) (f j) (hf j).continuous (huf j) x hxΩ'
    calc eLpNorm (fun x ↦ ∏ j : Fin s, ‖iteratedFDeriv ℝ (m j) (f j) x‖) 2
          (volume.restrict (Ω' : Set X))
        ≤ (volume.restrict (Ω' : Set X) Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ *
            ENNReal.ofReal (C_emb ^ s * ∏ j : Fin s, ‖u j‖) :=
          eLpNorm_le_of_ae_bound hmeas_prod hae_prod
      _ = K * ∏ j : Fin s, ‖u j‖ₑ := by
          rw [ENNReal.ofReal_mul (pow_nonneg hC_emb.le _),
            ENNReal.ofReal_pow hC_emb.le, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ norm_nonneg _)]
          simp only [K, ofReal_norm, mul_assoc]
  · have hM_pos : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
    let eP : Fin P.card ≃ P := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
    let a : Fin P.card → ℕ := fun i ↦ m (eP i).val
    have ha_pos : ∀ i : Fin P.card, 0 < a i := fun i ↦ (Finset.mem_filter.mp (eP i).property).2
    have ha_sum : ∑ i : Fin P.card, a i = M := by
      calc ∑ i : Fin P.card, m (eP i).val = ∑ j : P, m j.val :=
          Equiv.sum_comp eP fun j : P ↦ m j.val
        _ = ∑ j ∈ P, m j := Finset.sum_coe_sort P m
    let c : OrderedFinpartition M := orderedFinpartitionOfPos a ha_pos ha_sum
    obtain ⟨qP, hqP2, hqP_sum, hqP_adm⟩ :=
      PDE.exists_holder_exponents_partition hd_pos hr hM_pos hM_le c
    choose CP hCP using fun i : Fin P.card ↦
      PDE.exists_eLpNorm_iteratedFDeriv_le_of_admissible hΩ' hb' (hmj_le (eP i).val)
        (one_le_two.trans (hqP2 i)) (hqP_adm i)
    let q : Fin s → ℝ≥0∞ := fun j ↦
      if hj : j ∈ P then qP (eP.symm ⟨j, hj⟩) else ⊤
    have hq_sum : ∑ j : Fin s, (q j)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [← hPZ_union, Finset.sum_union hPZ_disj]
      have hZ_sum : ∑ j ∈ Z, (q j)⁻¹ = 0 := Finset.sum_eq_zero fun j hj ↦ by
        have hnotP : j ∉ P := Finset.disjoint_right.mp hPZ_disj hj
        simp [q, hnotP]
      rw [hZ_sum, add_zero]
      calc ∑ j ∈ P, (q j)⁻¹
          = ∑ j : P, (qP (eP.symm j))⁻¹ := by
              rw [← Finset.sum_coe_sort P]
              exact Finset.sum_congr rfl fun j _ ↦ by simp [q, j.property]
        _ = ∑ i : Fin P.card, (qP i)⁻¹ := Equiv.sum_comp eP.symm fun i ↦ (qP i)⁻¹
        _ = (2 : ℝ≥0∞)⁻¹ := hqP_sum
    let Cj : Fin s → ℝ≥0∞ := fun j ↦
      if hj : j ∈ P then (CP (eP.symm ⟨j, hj⟩) : ℝ≥0∞) else ENNReal.ofReal C_emb
    let K : ℝ≥0∞ := ∏ j : Fin s, Cj j
    have hK_fin : K ≠ ⊤ := ENNReal.prod_ne_top fun j _ ↦ by
      dsimp only [Cj]; split_ifs
      · exact ENNReal.coe_ne_top
      · exact ENNReal.ofReal_ne_top
    refine ⟨K.toNNReal, fun u f hf huf ↦ ?_⟩
    rw [ENNReal.coe_toNNReal hK_fin]
    have hmeas : ∀ j : Fin s,
        AEStronglyMeasurable (iteratedFDeriv ℝ (m j) (f j)) (volume.restrict (Ω' : Set X)) :=
      fun j ↦ ((hf j).continuous_iteratedFDeriv (by exact_mod_cast hmj_le j)).aestronglyMeasurable
    have hhold := PDE.eLpNorm_finsetProd_le (μ := volume.restrict (Ω' : Set X)) Finset.univ
      (fun j x ↦ ‖iteratedFDeriv ℝ (m j) (f j) x‖) q two_pos hq_sum
      (fun j _ ↦ ((hf j).continuous_iteratedFDeriv
        (by exact_mod_cast hmj_le j)).norm.aestronglyMeasurable)
    have hprod_le : ∏ j : Fin s,
        eLpNorm (fun x ↦ ‖iteratedFDeriv ℝ (m j) (f j) x‖) (q j) (volume.restrict (Ω' : Set X)) ≤
        ∏ j : Fin s, (Cj j * ‖u j‖ₑ) := by
      refine Finset.prod_le_prod fun j _ ↦ ?_
      by_cases hj : j ∈ P
      · simp only [q, Cj, hj, ↓reduceDIte]
        rw [eLpNorm_norm _ (hmeas j)]
        have hstep := hCP (eP.symm ⟨j, hj⟩) (u j) (f j) (hf j) (huf j)
        rwa [eP.apply_symm_apply] at hstep
      · have hm0 : m j = 0 := (Finset.mem_filter.mp
          ((Finset.mem_union.mp (hPZ_union ▸ Finset.mem_univ j)).resolve_left hj)).2
        simp only [q, Cj, hj, ↓reduceDIte]
        have hcongr : (fun x ↦ ‖iteratedFDeriv ℝ (m j) (f j) x‖) =
            fun x ↦ ‖iteratedFDeriv ℝ 0 (f j) x‖ := by rw [hm0]
        rw [hcongr]
        exact hzero_bound (u j) (f j) (hf j).continuous (huf j)
    calc eLpNorm (fun x ↦ ∏ j : Fin s, ‖iteratedFDeriv ℝ (m j) (f j) x‖) 2
          (volume.restrict (Ω' : Set X))
        ≤ ∏ j : Fin s, (Cj j * ‖u j‖ₑ) := hhold.trans hprod_le
      _ = K * ∏ j : Fin s, ‖u j‖ₑ := by rw [Finset.prod_mul_distrib]

/-- **Multilinear supercritical iterated-derivative product estimate**: on a bounded Lipschitz
domain `Ω ⊆ ℝ^n` with `n < 2 * r`, for any `s : ℕ` and orders `m : Fin s → ℕ` satisfying
`∑ j, m j ≤ r`, there exists `C > 0` such that for all `u : Fin s → W^{r,2}(Ω)` represented by
`C^r` functions `f : Fin s → ℝ^n → ℝ`,
`‖∏_j ‖D^{m_j} (f j)‖‖_{L^2(Ω)} ≤ C * ∏_j ‖u j‖_{H^r(Ω)}`. -/
theorem Wkp.exists_lpNorm_prod_iteratedFDeriv_le (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {s : ℕ} (m : Fin s → ℕ) (hm : ∑ j : Fin s, m j ≤ r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : Fin s → Wkp volume Ω 2 r) (f : Fin s → EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ j, ContDiff ℝ (r : ℕ) (f j)) →
        (∀ j, (Wkp.value r (u j) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
          f j) →
        lpNorm (fun x ↦ ∏ j : Fin s, ‖iteratedFDeriv ℝ (m j) (f j) x‖) 2
          (volume.restrict (Ω : Set _)) ≤ C * ∏ j : Fin s, ‖u j‖ := by
  obtain ⟨hn, Ω', L, hΩ', hb', hΩΩ', -, hrank⟩ := split_domain_setup hΩ
  let e := PDE.euclideanSplitEquiv hn
  have hΩ'Ω : (Ω' : Set _) = e.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    ext y
    rw [Set.mem_preimage, hΩΩ', Set.mem_preimage]
    exact iff_of_eq (congrArg (· ∈ (Ω' : Set _)) (e.apply_symm_apply y).symm)
  have hmp := PDE.measurePreserving_restrict_of_lie e hΩΩ'
  have hmp_symm := PDE.measurePreserving_restrict_of_lie e.symm hΩ'Ω
  obtain ⟨C₀, hC₀⟩ :=
    exists_eLpNorm_prod_iteratedFDeriv_le_lipschitz hΩ' hb' (by rw [hrank]; exact hnr) m hm
  let Φ : Wkp volume Ω' 2 r ≃ₗᵢ[ℝ] Wkp volume Ω 2 r := PDE.wkpCompLIE e hΩΩ' r
  refine ⟨max 1 (C₀ : ℝ), by positivity, fun u f hf huf ↦ ?_⟩
  let u' : Fin s → Wkp volume Ω' 2 r := fun j ↦ Φ.symm (u j)
  let f' : Fin s → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) → ℝ := fun j ↦ f j ∘ e.symm
  have hf' : ∀ j, ContDiff ℝ (r : ℕ) (f' j) := fun j ↦ (hf j).comp e.symm.contDiff
  have huf' : ∀ j, (Wkp.value r (u' j) : _ → ℝ) =ᵐ[volume.restrict (Ω' : Set _)] f' j := fun j ↦ by
    filter_upwards [PDE.value_wkpCompLIE_symm_ae e hΩΩ' r (u j),
      hmp_symm.quasiMeasurePreserving.ae_eq_comp (huf j)] with y h1 h2
    exact h1.trans h2
  have hmeas' : AEStronglyMeasurable (fun y ↦ ∏ j : Fin s, ‖iteratedFDeriv ℝ (m j) (f' j) y‖)
      (volume.restrict (Ω' : Set _)) :=
    Finset.aestronglyMeasurable_fun_prod Finset.univ fun j _ ↦
      ((hf' j).continuous_iteratedFDeriv
        (by exact_mod_cast (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)).trans hm)).norm.aestronglyMeasurable
  have hcomp_eq : (fun x ↦ ∏ j : Fin s, ‖iteratedFDeriv ℝ (m j) (f j) x‖) =
      (fun y ↦ ∏ j : Fin s, ‖iteratedFDeriv ℝ (m j) (f' j) y‖) ∘ e := by
    funext x
    simp only [Function.comp_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [e.symm.norm_iteratedFDeriv_comp_right (f j) (e x) (m j), e.symm_apply_apply]
  have hle_e := hC₀ u' f' hf' huf'
  rw [← eLpNorm_comp_measurePreserving hmeas' hmp, ← hcomp_eq] at hle_e
  have hfin_rhs : (C₀ : ℝ≥0∞) * ∏ j : Fin s, ‖u' j‖ₑ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.prod_ne_top fun _ _ ↦ eNorm_ne_top)
  have htr := ENNReal.toReal_mono hfin_rhs hle_e
  have hprod_toReal : (∏ j : Fin s, ‖u' j‖ₑ).toReal = ∏ j : Fin s, ‖u j‖ := by
    rw [ENNReal.toReal_prod]; exact Finset.prod_congr rfl fun j _ ↦ by simp [u']
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, hprod_toReal] at htr
  exact htr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))

/-- **Single-function supercritical iterated-derivative product estimate**: for `n < 2 * r` on a
bounded Lipschitz domain `Ω ⊆ ℝ^n` and derivative orders `m : Fin s → ℕ` with `∑ j, m j ≤ r`,
there exists `C > 0` such that for every `u ∈ W^{r,2}(Ω)` represented by a `C^r` function `f`,
`‖∏_j ‖D^{m_j} f‖‖_{L^2(Ω)} ≤ C * ‖u‖^s`. -/
theorem Wkp.exists_lpNorm_prod_iteratedFDeriv_self_le (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {s : ℕ} (m : Fin s → ℕ) (hm : ∑ j : Fin s, m j ≤ r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : Wkp volume Ω 2 r) (f : EuclideanSpace ℝ (Fin n) → ℝ),
        ContDiff ℝ (r : ℕ) f →
        (Wkp.value r u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f →
        lpNorm (fun x ↦ ∏ j : Fin s, ‖iteratedFDeriv ℝ (m j) f x‖) 2
          (volume.restrict (Ω : Set _)) ≤ C * ‖u‖ ^ s := by
  obtain ⟨C, hC, hbound⟩ := Wkp.exists_lpNorm_prod_iteratedFDeriv_le hnr hΩ m hm
  refine ⟨C, hC, fun u f hf huf ↦ ?_⟩
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    hbound (fun _ ↦ u) (fun _ ↦ f) (fun _ ↦ hf) (fun _ ↦ huf)

/-- The canonical supercritical Banach-algebra product on `W^{r,2}(Ω)` (`n < 2 * r`, bounded
Lipschitz domain `Ω ⊆ ℝ^n`), uniquely realizing the pointwise product `x ↦ u(x) * v(x)` almost
everywhere on `Ω`. -/
def Wkp.mul (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u v : Wkp volume Ω 2 r) : Wkp volume Ω 2 r :=
  ((PDE.sobolev_banach_algebra_mul (dim_pos_of_isBoundedLipschitzDomain hΩ) hnr hΩ).choose_spec.2
    u v).choose

/-- `Wkp.mul hnr hΩ u v` agrees almost everywhere on `Ω` with the pointwise product of
`Wkp.value r u` and `Wkp.value r v`. -/
theorem Wkp.value_mul_ae (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u v : Wkp volume Ω 2 r) :
    (Wkp.value r (Wkp.mul hnr hΩ u v) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (Ω : Set _)]
      fun x ↦ Wkp.value r u x * Wkp.value r v x :=
  ((PDE.sobolev_banach_algebra_mul (dim_pos_of_isBoundedLipschitzDomain hΩ) hnr hΩ).choose_spec.2
    u v).choose_spec.1.1

/-- Uniqueness characterization of `Wkp.mul`: any element of `W^{r,2}(Ω)` whose value agrees
almost everywhere on `Ω` with `u * v` equals `Wkp.mul hnr hΩ u v`. -/
theorem Wkp.mul_eq_of_value_ae_eq (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {u v w : Wkp volume Ω 2 r}
    (hw : (Wkp.value r w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ Wkp.value r u x * Wkp.value r v x) :
    Wkp.mul hnr hΩ u v = w :=
  Wkp.ext r (Lp.ext ((Wkp.value_mul_ae hnr hΩ u v).trans hw.symm))

/-- `Wkp.continuousRepresentativeL` is multiplicative on `Wkp.mul` everywhere on `closure Ω`. -/
@[simp, grind =]
theorem Wkp.continuousRepresentativeL_mul (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u v : Wkp volume Ω 2 r) (y : closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    Wkp.continuousRepresentativeL hnr hΩ (Wkp.mul hnr hΩ u v) y =
      Wkp.continuousRepresentativeL hnr hΩ u y * Wkp.continuousRepresentativeL hnr hΩ v y := by
  refine Wkp.continuousRepresentativeL_eq_of_ae_eq hnr hΩ (Wkp.mul hnr hΩ u v)
    ((Wkp.continuousRepresentativeL hnr hΩ u).continuous.mul
      (Wkp.continuousRepresentativeL hnr hΩ v).continuous) ?_ y
  filter_upwards [Wkp.continuousRepresentativeL_ae hnr hΩ u,
    Wkp.continuousRepresentativeL_ae hnr hΩ v,
    (ae_restrict_iff' Ω.isOpen.measurableSet).mp (Wkp.value_mul_ae hnr hΩ u v)]
    with x hu hv hmul hxΩ
  change Wkp.continuousRepresentativeL hnr hΩ u ⟨x, subset_closure hxΩ⟩ *
    Wkp.continuousRepresentativeL hnr hΩ v ⟨x, subset_closure hxΩ⟩ =
    Wkp.value r (Wkp.mul hnr hΩ u v) x
  rw [hmul hxΩ, hu hxΩ, hv hxΩ]

/-- **Supercritical $H^r(\Omega)$ Banach algebra norm bound**: there exists `C_alg > 0` depending
only on `Ω, n, r` such that `‖Wkp.mul hnr hΩ u v‖ ≤ C_alg * ‖u‖ * ‖v‖`. -/
theorem Wkp.exists_norm_mul_le (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C_alg : ℝ, 0 < C_alg ∧
      ∀ u v : Wkp volume Ω 2 r, ‖Wkp.mul hnr hΩ u v‖ ≤ C_alg * ‖u‖ * ‖v‖ := by
  have h := PDE.sobolev_banach_algebra_mul (dim_pos_of_isBoundedLipschitzDomain hΩ) hnr hΩ
  exact ⟨h.choose, h.choose_spec.1, fun u v ↦ (h.choose_spec.2 u v).choose_spec.1.2⟩

end ProductAndAlgebra

/-! ### Section 5: Sharp $C^r$ Composition and Uniform Positivity Bounds -/

section SmoothComposition

variable {n r : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

private lemma smooth_cr_comp_bound_lipschitz {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω' : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ' : (Ω' : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb' : IsBounded (Ω' : Set (WithLp 2 (ℝ × E))))
    (hr : finrank ℝ (WithLp 2 (ℝ × E)) < 2 * r) :
    ∃ C_comp C_emb : ℝ, 0 < C_comp ∧ 0 < C_emb ∧
      (∀ (u : Wkp volume Ω' 2 r),
        ∀ᵐ x ∂volume.restrict (Ω' : Set (WithLp 2 (ℝ × E))),
          ‖Wkp.value r u x‖ ≤ C_emb * ‖u‖) ∧
      (∀ (u : Wkp volume Ω' 2 r) (f : WithLp 2 (ℝ × E) → ℝ), Continuous f →
        (Wkp.value r u : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω' : Set _)] f →
        ∀ x ∈ (Ω' : Set (WithLp 2 (ℝ × E))), |f x| ≤ C_emb * ‖u‖) ∧
      ∀ (F : ℝ → ℝ), ContDiff ℝ r F →
        ∀ (u : Wkp volume Ω' 2 r) (f : WithLp 2 (ℝ × E) → ℝ), ContDiff ℝ (r : ℕ) f →
          (Wkp.value r u : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω' : Set _)] f →
          ∃ w : Wkp volume Ω' 2 r,
            (Wkp.value r w : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω' : Set _)] (F ∘ f) ∧
            ‖w‖ ≤ C_comp * contDiffBallSup F r (C_emb * ‖u‖) * (1 + ‖u‖) ^ r := by
  set X := WithLp 2 (ℝ × E)
  obtain ⟨C_emb, hC_emb, hmorrey_ae, hmorrey_pt⟩ := PDE.exists_morrey_bounds hΩ' hb' hr
  have hpow_fin := volume_restrict_rpow_ne_top hb' (inv_nonneg.mpr (ENNReal.toReal_nonneg (a := 2)))
  let C_vol : ℝ := ((volume.restrict (Ω' : Set X) Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹).toReal
  have hpart_C : ∀ (i : Fin (r + 1)) (c : OrderedFinpartition i.val), ∃ C_c : ℝ≥0,
      ∀ (u : Wkp volume Ω' 2 r) (f : X → ℝ), ContDiff ℝ (r : ℕ) f →
        (Wkp.value r u : X → ℝ) =ᵐ[volume.restrict (Ω' : Set X)] f →
        eLpNorm (fun x ↦ ∏ a : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize a) f x‖) 2
          (volume.restrict (Ω' : Set X)) ≤ C_c * ‖u‖ₑ ^ c.length := fun i c ↦ by
    have hsum_c : ∑ a : Fin c.length, c.partSize a ≤ r := by
      have h1 : ∑ a : Fin c.length, c.partSize a = i.val := by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          using c.sum_sigma_eq_sum (fun _ : Fin i.val ↦ (1 : ℕ))
      exact h1.le.trans (Nat.lt_succ_iff.mp i.isLt)
    obtain ⟨Cc, hCc⟩ := exists_eLpNorm_prod_iteratedFDeriv_le_lipschitz hΩ' hb' hr c.partSize hsum_c
    exact ⟨Cc, fun u f hf huf ↦ by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        hCc (fun _ ↦ u) (fun _ ↦ f) (fun _ ↦ hf) (fun _ ↦ huf)⟩
  choose Cc hCc using hpart_C
  let C_comp : ℝ := max 1 (C_vol + ∑ i : Fin (r + 1), ∑ c : OrderedFinpartition i.val, (Cc i c : ℝ))
  refine ⟨C_comp, C_emb, by positivity, hC_emb, hmorrey_ae, hmorrey_pt, fun F hF u f hf huf ↦ ?_⟩
  have hFf_cd : ContDiff ℝ (r : ℕ) (F ∘ f) := hF.comp hf
  obtain ⟨w, hw_ae⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := Ω') (p := 2) r isOpen_univ hFf_cd.contDiffOn hb'.isCompact_closure
    subset_closure (subset_univ _)
  refine ⟨w, hw_ae, ?_⟩
  have hM_nonneg : 0 ≤ contDiffBallSup F r (C_emb * ‖u‖) :=
    contDiffBallSup_nonneg hF (mul_nonneg hC_emb.le (norm_nonneg u))
  have h1u_ge1 : 1 ≤ 1 + ‖u‖ := by linarith [norm_nonneg u]
  have hnorm_sum := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn r w hFf_cd.contDiffOn hw_ae
  rw [← Fin.sum_univ_eq_sum_range] at hnorm_sum
  have hterm : ∀ i : Fin (r + 1),
      lpNorm (iteratedFDeriv ℝ i.val (F ∘ f)) 2 (volume.restrict (Ω' : Set X)) ≤
        (if i.val = 0 then C_vol else ∑ c : OrderedFinpartition i.val, (Cc i c : ℝ)) *
          contDiffBallSup F r (C_emb * ‖u‖) * (1 + ‖u‖) ^ r := by
    rintro ⟨i, hi⟩
    have hir : i ≤ r := Nat.lt_succ_iff.mp hi
    have hmeas_i : AEStronglyMeasurable (iteratedFDeriv ℝ i (F ∘ f))
        (volume.restrict (Ω' : Set X)) :=
      (hFf_cd.continuous_iteratedFDeriv (by exact_mod_cast hir)).aestronglyMeasurable
    by_cases hi0 : i = 0
    · subst hi0; simp only [↓reduceIte]
      have hae0 : ∀ᵐ x ∂volume.restrict (Ω' : Set X),
          ‖iteratedFDeriv ℝ 0 (F ∘ f) x‖ ≤ contDiffBallSup F r (C_emb * ‖u‖) := by
        filter_upwards [ae_restrict_mem Ω'.isOpen.measurableSet] with x hxΩ'
        rw [norm_iteratedFDeriv_zero, Function.comp_apply, Real.norm_eq_abs,
          ← iteratedDeriv_zero (f := F)]
        exact abs_iteratedDeriv_le_contDiffBallSup hF (Nat.zero_le r)
          (hmorrey_pt u f hf.continuous huf x hxΩ')
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top hpow_fin ENNReal.ofReal_ne_top)
        (eLpNorm_le_of_ae_bound hmeas_i hae0)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_nonneg] at htr
      calc lpNorm (iteratedFDeriv ℝ 0 (F ∘ f)) 2 (volume.restrict (Ω' : Set X))
          ≤ C_vol * contDiffBallSup F r (C_emb * ‖u‖) * 1 := by
            simpa only [lpNorm, C_vol, mul_one] using htr
        _ ≤ C_vol * contDiffBallSup F r (C_emb * ‖u‖) * (1 + ‖u‖) ^ r :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ h1u_ge1)
              (mul_nonneg ENNReal.toReal_nonneg hM_nonneg)
    · simp only [hi0, ↓reduceIte]
      have hpt_ae : ∀ᵐ x ∂volume.restrict (Ω' : Set X),
          ‖iteratedFDeriv ℝ i (F ∘ f) x‖ ≤
          ∑ c : OrderedFinpartition i,
            contDiffBallSup F r (C_emb * ‖u‖) *
              ∏ a : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize a) f x‖ := by
        filter_upwards [ae_restrict_mem Ω'.isOpen.measurableSet] with x hxΩ'
        rw [iteratedFDeriv_comp (hF.of_le (by exact_mod_cast hir)).contDiffAt
          (hf.of_le (by exact_mod_cast hir)).contDiffAt le_rfl]
        simp only [FormalMultilinearSeries.taylorComp,
          FormalMultilinearSeries.compAlongOrderedFinpartition, ftaylorSeries]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦
          (c.norm_compAlongOrderedFinpartition_le _ _).trans
            (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)))
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
        exact abs_iteratedDeriv_le_contDiffBallSup hF (c.length_le.trans hir)
          (hmorrey_pt u f hf.continuous huf x hxΩ')
      have he_le : eLpNorm (iteratedFDeriv ℝ i (F ∘ f)) 2 (volume.restrict (Ω' : Set X)) ≤
          ∑ c : OrderedFinpartition i,
            ENNReal.ofReal (contDiffBallSup F r (C_emb * ‖u‖)) *
              ((Cc ⟨i, hi⟩ c : ℝ≥0∞) * ‖u‖ₑ ^ c.length) := by
        calc eLpNorm (iteratedFDeriv ℝ i (F ∘ f)) 2 (volume.restrict (Ω' : Set X))
            ≤ eLpNorm (fun x ↦ ∑ c : OrderedFinpartition i,
                contDiffBallSup F r (C_emb * ‖u‖) *
                  ∏ a : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize a) f x‖)
                2 (volume.restrict (Ω' : Set X)) := eLpNorm_mono_ae_real hmeas_i hpt_ae
          _ ≤ ∑ c : OrderedFinpartition i,
                eLpNorm (fun x ↦ contDiffBallSup F r (C_emb * ‖u‖) *
                  ∏ a : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize a) f x‖)
                  2 (volume.restrict (Ω' : Set X)) := by
              have heq : (fun x ↦ ∑ c : OrderedFinpartition i,
                  contDiffBallSup F r (C_emb * ‖u‖) *
                    ∏ a : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize a) f x‖) =
                  ∑ c : OrderedFinpartition i, fun x ↦
                    contDiffBallSup F r (C_emb * ‖u‖) *
                      ∏ a : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize a) f x‖ := by
                funext x; simp
              rw [heq]; exact eLpNorm_sum_le one_le_two
          _ ≤ ∑ c : OrderedFinpartition i,
                ENNReal.ofReal (contDiffBallSup F r (C_emb * ‖u‖)) *
                  ((Cc ⟨i, hi⟩ c : ℝ≥0∞) * ‖u‖ₑ ^ c.length) := by
              refine Finset.sum_le_sum fun c _ ↦ ?_
              change eLpNorm ((contDiffBallSup F r (C_emb * ‖u‖)) •
                  fun x ↦ ∏ a : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize a) f x‖)
                2 (volume.restrict (Ω' : Set X)) ≤ _
              rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hM_nonneg]
              gcongr; exact hCc ⟨i, hi⟩ c u f hf huf
      have hterm_fin : ∀ c : OrderedFinpartition i,
          ENNReal.ofReal (contDiffBallSup F r (C_emb * ‖u‖)) *
            ((Cc ⟨i, hi⟩ c : ℝ≥0∞) * ‖u‖ₑ ^ c.length) ≠ ⊤ := fun c ↦
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top eNorm_ne_top))
      have htr := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun c _ ↦ hterm_fin c) he_le
      rw [ENNReal.toReal_sum (fun c _ ↦ hterm_fin c)] at htr
      calc lpNorm (iteratedFDeriv ℝ i (F ∘ f)) 2 (volume.restrict (Ω' : Set X))
          ≤ ∑ c : OrderedFinpartition i,
              (Cc ⟨i, hi⟩ c : ℝ) * contDiffBallSup F r (C_emb * ‖u‖) * ‖u‖ ^ c.length := by
            refine htr.trans_eq (Finset.sum_congr rfl fun c _ ↦ ?_)
            rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_nonneg,
              ENNReal.coe_toReal, ENNReal.toReal_pow, toReal_eNorm]
            ring
        _ ≤ ∑ c : OrderedFinpartition i,
              (Cc ⟨i, hi⟩ c : ℝ) * contDiffBallSup F r (C_emb * ‖u‖) * (1 + ‖u‖) ^ r := by
            refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
              ((pow_le_pow_left₀ (norm_nonneg u) (by linarith) c.length).trans
                (pow_le_pow_right₀ h1u_ge1 (c.length_le.trans hir)))
              (mul_nonneg (NNReal.coe_nonneg _) hM_nonneg)
        _ = (∑ c : OrderedFinpartition i, (Cc ⟨i, hi⟩ c : ℝ)) *
              contDiffBallSup F r (C_emb * ‖u‖) * (1 + ‖u‖) ^ r := by
            simp only [← Finset.sum_mul]
  have hsum_coeff : (∑ i : Fin (r + 1),
      if i.val = 0 then C_vol else ∑ c : OrderedFinpartition i.val, (Cc i c : ℝ)) ≤ C_comp := by
    refine (?_ : _ ≤ C_vol + ∑ i : Fin (r + 1), ∑ c : OrderedFinpartition i.val, (Cc i c : ℝ)).trans
      (le_max_right _ _)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)))]
    simp only [↓reduceIte]; gcongr
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset _ _) fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _)
    simp [show i.val ≠ 0 from fun h ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h)]
  calc ‖w‖ ≤ ∑ i : Fin (r + 1),
          (if i.val = 0 then C_vol else ∑ c : OrderedFinpartition i.val, (Cc i c : ℝ)) *
            contDiffBallSup F r (C_emb * ‖u‖) * (1 + ‖u‖) ^ r :=
        hnorm_sum.trans (Finset.sum_le_sum fun i _ ↦ hterm i)
    _ = (∑ i : Fin (r + 1),
          if i.val = 0 then C_vol else ∑ c : OrderedFinpartition i.val, (Cc i c : ℝ)) *
          contDiffBallSup F r (C_emb * ‖u‖) * (1 + ‖u‖) ^ r := by simp only [← Finset.sum_mul]
    _ ≤ C_comp * contDiffBallSup F r (C_emb * ‖u‖) * (1 + ‖u‖) ^ r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_coeff hM_nonneg) (by positivity)

private lemma cr_comp_lipschitz {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω' : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ' : (Ω' : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb' : IsBounded (Ω' : Set (WithLp 2 (ℝ × E))))
    (hr : finrank ℝ (WithLp 2 (ℝ × E)) < 2 * r) :
    ∃ C_comp C_emb : ℝ, 0 < C_comp ∧ 0 < C_emb ∧
      ∀ (F : ℝ → ℝ), ContDiff ℝ r F →
        ∀ u : Wkp volume Ω' 2 r,
          ∃ w : Wkp volume Ω' 2 r,
            (Wkp.value r w : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω' : Set _)]
              (fun x ↦ F (Wkp.value r u x)) ∧
            ‖w‖ ≤ C_comp * contDiffBallSup F r (C_emb * ‖u‖) * (1 + ‖u‖) ^ r := by
  set X := WithLp 2 (ℝ × E)
  obtain ⟨C_comp, C_emb, hC_comp, hC_emb, hmorrey_ae, hmorrey_pt, hsmooth⟩ :=
    smooth_cr_comp_bound_lipschitz hΩ' hb' hr
  have hpow_fin := volume_restrict_rpow_ne_top hb' (inv_nonneg.mpr (ENNReal.toReal_nonneg (a := 2)))
  refine ⟨C_comp, C_emb, hC_comp, hC_emb, fun F hF u ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := exists_smooth_seq_wkp hΩ' hb' r u
  let u_seq : ℕ → Wkp volume Ω' 2 r := fun k ↦
    Wkp.restrictL (le_top : Ω' ≤ ⊤) r (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) r (φ k))
  have hu_ae : ∀ k, (Wkp.value r (u_seq k) : X → ℝ) =ᵐ[volume.restrict (Ω' : Set X)]
      (φ k : X → ℝ) := fun k ↦ wkp_value_ae_eq_of_contDiff_value_ae r (φ k)
  choose w_seq hw_ae hw_norm using fun k ↦
    hsmooth F hF (u_seq k) (φ k) ((φ k).contDiff.of_le (by simp)) (hu_ae k)
  let M_seq : ℕ → ℝ := fun k ↦
    C_comp * contDiffBallSup F r (C_emb * ‖u_seq k‖) * (1 + ‖u_seq k‖) ^ r
  have hM_lim : Tendsto M_seq atTop
      (𝓝 (C_comp * contDiffBallSup F r (C_emb * ‖u‖) * (1 + ‖u‖) ^ r)) := by
    have hsup_lim : Tendsto (fun k ↦ contDiffBallSup F r (C_emb * ‖u_seq k‖))
        atTop (𝓝 (contDiffBallSup F r (C_emb * ‖u‖))) :=
      ((continuousOn_contDiffBallSup hF (C_emb * ‖u‖)
          (mul_nonneg hC_emb.le (norm_nonneg u))).tendsto).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_const_nhds.mul hφ.norm)
          (.of_forall fun k ↦ mul_nonneg hC_emb.le (norm_nonneg _)))
    exact (tendsto_const_nhds.mul hsup_lim).mul ((tendsto_const_nhds.add hφ.norm).pow r)
  have hw_bdd : IsBounded (range w_seq) := by
    obtain ⟨B_M, hB_M⟩ := isBounded_iff_forall_norm_le.mp hM_lim.cauchySeq.isBounded_range
    refine isBounded_iff_forall_norm_le.mpr ⟨B_M, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (hw_norm k).trans ((le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using hB_M (M_seq k) (mem_range_self k)))
  obtain ⟨w, σ, hσ, hweak⟩ :=
    Wkp.exists_subseq_tendsto_toWeakSpace (mu := volume) (Omega := Ω') (p := 2)
      (by norm_num) (by simp) r hw_bdd
  have hw_norm_le : ‖w‖ ≤ C_comp * contDiffBallSup F r (C_emb * ‖u‖) * (1 + ‖u‖) ^ r :=
    norm_le_of_tendsto_toWeakSpace_of_le hweak (hM_lim.comp hσ.tendsto_atTop) fun k ↦ hw_norm (σ k)
  let target : X → ℝ := fun x ↦ F (Wkp.value r u x)
  have htarget_meas : AEStronglyMeasurable target (volume.restrict (Ω' : Set X)) :=
    hF.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have htarget_mem : MemLp target 2 (volume.restrict (Ω' : Set X)) := by
    have hae : ∀ᵐ x ∂volume.restrict (Ω' : Set X),
        ‖target x‖ ≤ contDiffBallSup F r (C_emb * ‖u‖) := by
      filter_upwards [hmorrey_ae u] with x hx
      have hx' : |Wkp.value r u x| ≤ C_emb * ‖u‖ := by rwa [← Real.norm_eq_abs]
      rw [Real.norm_eq_abs]
      simpa only [iteratedDeriv_zero] using
        abs_iteratedDeriv_le_contDiffBallSup hF (Nat.zero_le r) hx'
    exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr <|
      lt_of_le_of_lt (eLpNorm_le_of_ae_bound htarget_meas hae)
        (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hpow_fin) ENNReal.ofReal_lt_top)
  let targetLp : Lp ℝ 2 (volume.restrict (Ω' : Set X)) := htarget_mem.toLp target
  have hL2_lim : Tendsto (fun k ↦ Wkp.value r (w_seq k)) atTop (𝓝 targetLp) := by
    obtain ⟨B_u, hB_u⟩ := isBounded_iff_forall_norm_le.mp hφ.cauchySeq.isBounded_range
    let R0 : ℝ := C_emb * max ‖u‖ B_u
    have huc : UniformContinuousOn F (Icc (-R0) R0) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hF.continuous.continuousOn
    rw [Metric.tendsto_atTop]
    intro ε hε
    let C_vol : ℝ := ((volume.restrict (Ω' : Set X) Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹).toReal
    have hC_vol_nonneg : 0 ≤ C_vol := ENNReal.toReal_nonneg
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc
      (ε / (C_vol + 1)) (div_pos hε (by linarith))
    have hdiff_lim : Tendsto (fun k ↦ C_emb * ‖u_seq k - u‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero, mul_zero] using
        tendsto_const_nhds.mul (hφ.sub (tendsto_const_nhds (x := u))).norm
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hdiff_lim.eventually (gt_mem_nhds hδ))
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_eq_norm, Lp.norm_def]
    have hsub_ae : ((Wkp.value r (w_seq k) - targetLp : Lp ℝ 2 (volume.restrict (Ω' : Set X))) :
        X → ℝ) =ᵐ[volume.restrict (Ω' : Set X)] fun x ↦ F (φ k x) - F (Wkp.value r u x) := by
      filter_upwards [Lp.coeFn_sub (Wkp.value r (w_seq k)) targetLp, hw_ae k,
        htarget_mem.coeFn_toLp] with x hsub hwk htlp
      rw [hsub, Pi.sub_apply, hwk, htlp]; rfl
    have hpt_diff : ∀ᵐ x ∂volume.restrict (Ω' : Set X),
        ‖((Wkp.value r (w_seq k) - targetLp : Lp ℝ 2 (volume.restrict (Ω' : Set X))) :
          X → ℝ) x‖ ≤ ε / (C_vol + 1) := by
      filter_upwards [hsub_ae, ae_restrict_mem Ω'.isOpen.measurableSet, hmorrey_ae u,
        hu_ae k, hmorrey_ae (u_seq k - u),
        Lp.coeFn_sub (Wkp.value r (u_seq k)) (Wkp.value r u)]
        with x hsub hxΩ' hmu huk hmdiff hsubu
      rw [hsub]
      have hφ_in : φ k x ∈ Icc (-R0) R0 := mem_Icc.mpr (abs_le.mp <|
        (hmorrey_pt (u_seq k) (φ k) (φ k).contDiff.continuous (hu_ae k) x hxΩ').trans
          (mul_le_mul_of_nonneg_left
            ((hB_u (u_seq k) (mem_range_self k)).trans (le_max_right _ _)) hC_emb.le))
      have hu_in : Wkp.value r u x ∈ Icc (-R0) R0 := mem_Icc.mpr (abs_le.mp <| by
        rw [Real.norm_eq_abs] at hmu
        exact hmu.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hC_emb.le))
      have hdist_x : dist (φ k x) (Wkp.value r u x) < δ := by
        rw [Real.dist_eq, ← Real.norm_eq_abs]
        have hval : Wkp.value r (u_seq k - u) = Wkp.value r (u_seq k) - Wkp.value r u := by
          simpa only [Wkp.valueL_apply] using
            map_sub (Wkp.valueL (mu := volume) (Omega := Ω') (p := 2) r) (u_seq k) u
        have heq_sub : φ k x - Wkp.value r u x = Wkp.value r (u_seq k - u) x := by
          rw [hval, hsubu, Pi.sub_apply, huk]
        rw [heq_sub]; exact hmdiff.trans_lt (hN k hk)
      have hFdist := hδ_uc (φ k x) hφ_in (Wkp.value r u x) hu_in hdist_x
      rw [Real.dist_eq, ← Real.norm_eq_abs] at hFdist
      exact hFdist.le
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top hpow_fin ENNReal.ofReal_ne_top)
      (eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable _) hpt_diff)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
    calc (eLpNorm (Wkp.value r (w_seq k) - targetLp) 2 (volume.restrict (Ω' : Set X))).toReal
        ≤ C_vol * (ε / (C_vol + 1)) := htr
      _ < (C_vol + 1) * (ε / (C_vol + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hval_eq : Wkp.value r w = targetLp := by
    have hL2_sub : Tendsto (fun k ↦ (Wkp.valueL (mu := volume) (Omega := Ω') (p := 2) r)
        (w_seq (σ k))) atTop (𝓝 targetLp) := by
      have hcomp : Tendsto (fun k ↦ Wkp.value r (w_seq (σ k))) atTop (𝓝 targetLp) :=
        hL2_lim.comp hσ.tendsto_atTop
      simpa only [Wkp.valueL_apply] using hcomp
    simpa only [Wkp.valueL_apply] using
      eq_of_tendsto_toWeakSpace_of_tendsto_map
        (Wkp.valueL (mu := volume) (Omega := Ω') (p := 2) r) hweak hL2_sub
  exact ⟨w, hval_eq ▸ htarget_mem.coeFn_toLp, hw_norm_le⟩

/-- **Sharp supercritical $C^r$ Nemytskii composition on bounded Lipschitz domains in
$\mathbb{R}^n$**: on any bounded Lipschitz domain `Ω ⊆ ℝ^n` with `n < 2 * r`, there exist
universal constants `C_comp > 0` and `C_emb > 0` (depending only on `Ω, n, r`) such that for
every `F : ℝ → ℝ` of class `C^r` (without requiring `C^{r+1}` or `F 0 = 0`) and every
`u ∈ W^{r,2}(Ω)`, there exists a unique `w ∈ W^{r,2}(Ω)` agreeing almost everywhere with
`F ∘ u` and satisfying
`‖w‖ ≤ C_comp * contDiffBallSup F r (C_emb * ‖u‖) * (1 + ‖u‖) ^ r`. -/
theorem Wkp.exists_cr_comp_bound (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C_comp C_emb : ℝ, 0 < C_comp ∧ 0 < C_emb ∧
      ∀ (F : ℝ → ℝ), ContDiff ℝ r F →
        ∀ u : Wkp volume Ω 2 r,
          ∃! w : Wkp volume Ω 2 r,
            (Wkp.value r w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
              (fun x ↦ F (Wkp.value r u x)) ∧
            ‖w‖ ≤ C_comp * contDiffBallSup F r (C_emb * ‖u‖) * (1 + ‖u‖) ^ r := by
  obtain ⟨hn, Ω', L, hΩ', hb', hΩΩ', -, hrank⟩ := split_domain_setup hΩ
  let e := PDE.euclideanSplitEquiv hn
  have hmp := PDE.measurePreserving_restrict_of_lie e hΩΩ'
  obtain ⟨C_comp, C_emb, hC_comp, hC_emb, hcomp⟩ :=
    cr_comp_lipschitz hΩ' hb' (by rw [hrank]; exact hnr)
  let Φ : Wkp volume Ω' 2 r ≃ₗᵢ[ℝ] Wkp volume Ω 2 r := PDE.wkpCompLIE e hΩΩ' r
  refine ⟨C_comp, C_emb, hC_comp, hC_emb, fun F hF u ↦ ?_⟩
  obtain ⟨w', hw'_ae, hw'_norm⟩ := hcomp F hF (Φ.symm u)
  have hw_ae : (Wkp.value r (Φ w') : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (Ω : Set _)] fun x ↦ F (Wkp.value r u x) := by
    filter_upwards [PDE.value_wkpCompLIE_ae e hΩΩ' r w',
      hmp.quasiMeasurePreserving.ae_eq_comp hw'_ae,
      hmp.quasiMeasurePreserving.ae_eq_comp (PDE.value_wkpCompLIE_symm_ae e hΩΩ' r u)]
      with x h1 h2 h3
    simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] at h2 h3
    rw [h1, h2, h3]
  have hw_norm : ‖Φ w'‖ ≤ C_comp * contDiffBallSup F r (C_emb * ‖u‖) * (1 + ‖u‖) ^ r := by
    simpa only [LinearIsometryEquiv.norm_map] using hw'_norm
  exact ⟨Φ w', ⟨hw_ae, hw_norm⟩, fun w₂ ⟨hw₂_ae, _⟩ ↦ Wkp.ext r (Lp.ext (hw₂_ae.trans hw_ae.symm))⟩

/-- The canonical supercritical $C^r$ Nemytskii composition operator $u \mapsto F \circ u$ on
`W^{r,2}(Ω)` ($n < 2r$, bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^n$,
$F \in C^r(\mathbb{R}, \mathbb{R})$). -/
def Wkp.comp (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {F : ℝ → ℝ} (hF : ContDiff ℝ r F) (u : Wkp volume Ω 2 r) : Wkp volume Ω 2 r :=
  ((Wkp.exists_cr_comp_bound hnr hΩ).choose_spec.choose_spec.2.2 F hF u).choose

/-- Definitional unfolding of `Wkp.comp`. -/
theorem Wkp.comp_def (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {F : ℝ → ℝ} (hF : ContDiff ℝ r F) (u : Wkp volume Ω 2 r) :
    Wkp.comp hnr hΩ hF u =
      ((Wkp.exists_cr_comp_bound hnr hΩ).choose_spec.choose_spec.2.2 F hF u).choose := by
  rfl

/-- `Wkp.comp hnr hΩ hF u` realizes `x ↦ F (Wkp.value r u x)` almost everywhere on `Ω`. -/
theorem Wkp.value_comp_ae (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {F : ℝ → ℝ} (hF : ContDiff ℝ r F) (u : Wkp volume Ω 2 r) :
    (Wkp.value r (Wkp.comp hnr hΩ hF u) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (Ω : Set _)]
      fun x ↦ F (Wkp.value r u x) :=
  ((Wkp.exists_cr_comp_bound hnr hΩ).choose_spec.choose_spec.2.2 F hF u).choose_spec.1.1

/-- Uniqueness characterization of `Wkp.comp`: any `w ∈ W^{r,2}(Ω)` agreeing almost everywhere
on `Ω` with `F ∘ u` equals `Wkp.comp hnr hΩ hF u`. -/
theorem Wkp.comp_eq_of_value_ae_eq (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {F : ℝ → ℝ} (hF : ContDiff ℝ r F) {u w : Wkp volume Ω 2 r}
    (hw : (Wkp.value r w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ F (Wkp.value r u x)) :
    Wkp.comp hnr hΩ hF u = w :=
  Wkp.ext r (Lp.ext ((Wkp.value_comp_ae hnr hΩ hF u).trans hw.symm))

/-- `Wkp.continuousRepresentativeL` commutes with `Wkp.comp` everywhere on `closure Ω`. -/
@[simp, grind =]
theorem Wkp.continuousRepresentativeL_comp (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {F : ℝ → ℝ} (hF : ContDiff ℝ r F) (u : Wkp volume Ω 2 r)
    (y : closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    Wkp.continuousRepresentativeL hnr hΩ (Wkp.comp hnr hΩ hF u) y =
      F (Wkp.continuousRepresentativeL hnr hΩ u y) := by
  refine Wkp.continuousRepresentativeL_eq_of_ae_eq hnr hΩ (Wkp.comp hnr hΩ hF u)
    (hF.continuous.comp (Wkp.continuousRepresentativeL hnr hΩ u).continuous) ?_ y
  filter_upwards [Wkp.continuousRepresentativeL_ae hnr hΩ u,
    (ae_restrict_iff' Ω.isOpen.measurableSet).mp (Wkp.value_comp_ae hnr hΩ hF u)]
    with x hu hcomp hxΩ
  change F (Wkp.continuousRepresentativeL hnr hΩ u ⟨x, subset_closure hxΩ⟩) =
    Wkp.value r (Wkp.comp hnr hΩ hF u) x
  rw [hcomp hxΩ, hu hxΩ]

/-- **Quantitative Faà di Bruno polynomial norm estimate for `Wkp.comp`**: there exist
`C_comp > 0` and `C_emb > 0` depending only on `Ω, n, r` such that for every `F ∈ C^r(ℝ)` and
`u ∈ W^{r,2}(Ω)`,
`‖Wkp.comp hnr hΩ hF u‖ ≤ C_comp * contDiffBallSup F r (C_emb * ‖u‖) * (1 + ‖u‖) ^ r`. -/
theorem Wkp.exists_norm_comp_le (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C_comp C_emb : ℝ, 0 < C_comp ∧ 0 < C_emb ∧
      ∀ (F : ℝ → ℝ) (hF : ContDiff ℝ r F) (u : Wkp volume Ω 2 r),
        ‖Wkp.comp hnr hΩ hF u‖ ≤
          C_comp * contDiffBallSup F r (C_emb * ‖u‖) * (1 + ‖u‖) ^ r := by
  have h := Wkp.exists_cr_comp_bound hnr hΩ
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.2.1,
    fun F hF u ↦ (h.choose_spec.choose_spec.2.2 F hF u).choose_spec.1.2⟩

/-- **Nondecreasing uniform ball bound for $C^r$ composition**: for `F ∈ C^r(ℝ)`, there exists a
nonnegative function `R_F : ℝ → ℝ`, monotone on `[0, ∞)`, such that `‖Wkp.comp hnr hΩ hF u‖ ≤ R_F B`
for every `B ≥ 0` and every `u ∈ W^{r,2}(Ω)` with `‖u‖ ≤ B`. -/
theorem Wkp.exists_comp_ball_bound (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {F : ℝ → ℝ} (hF : ContDiff ℝ r F) :
    ∃ R_F : ℝ → ℝ, (∀ B ≥ 0, 0 ≤ R_F B) ∧ MonotoneOn R_F (Ici 0) ∧
      ∀ B ≥ 0, ∀ u : Wkp volume Ω 2 r, ‖u‖ ≤ B → ‖Wkp.comp hnr hΩ hF u‖ ≤ R_F B := by
  obtain ⟨C_comp, C_emb, hC_comp, hC_emb, hbound⟩ := Wkp.exists_norm_comp_le hnr hΩ
  let R_F : ℝ → ℝ := fun B ↦ C_comp * contDiffBallSup F r (C_emb * B) * (1 + B) ^ r
  have hmono : ∀ {A B : ℝ}, 0 ≤ A → A ≤ B → R_F A ≤ R_F B := fun {A B} hA hAB ↦ by
    have hM1 := contDiffBallSup_nonneg hF (mul_nonneg hC_emb.le hA)
    have hM_le := contDiffBallSup_mono hF (mul_nonneg hC_emb.le hA)
      (mul_le_mul_of_nonneg_left hAB hC_emb.le)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hM_le hC_comp.le)
      (pow_le_pow_left₀ (by linarith) (by linarith) r) (pow_nonneg (by linarith) r)
      (mul_nonneg hC_comp.le (hM1.trans hM_le))
  refine ⟨R_F, fun B hB ↦ mul_nonneg (mul_nonneg hC_comp.le
    (contDiffBallSup_nonneg hF (mul_nonneg hC_emb.le hB))) (by positivity),
    fun _ hB₁ _ _ hle ↦ hmono hB₁ hle,
    fun _ _ u hu ↦ (hbound F hF u).trans (hmono (norm_nonneg u) hu)⟩

/-- **Explicit uniform two-sided positivity bounds on $H^r(\Omega)$ balls**: for any continuous
strictly positive `F : ℝ → (0, ∞)` and `B ≥ 0`, setting
`R := ‖Wkp.continuousRepresentativeL hnr hΩ‖ * B`, the compact-interval extrema
`c_min = sInf (F '' [-R, R])` and `c_max = sSup (F '' [-R, R])` satisfy `0 < c_min ≤ c_max` and
bracket `F (continuousRepresentativeL hnr hΩ u y)` everywhere on `closure Ω` (and
`F (Wkp.value r u x)` almost everywhere on `Ω`) for every `u ∈ W^{r,2}(Ω)` with `‖u‖ ≤ B`. -/
theorem Wkp.pos_bounds_comp_on_ball (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {F : ℝ → ℝ} (hF_cont : Continuous F) (hF_pos : ∀ t, 0 < F t)
    {B : ℝ} (hB : 0 ≤ B) :
    let R := ‖Wkp.continuousRepresentativeL hnr hΩ‖ * B
    let c_min := sInf (F '' Icc (-R) R)
    let c_max := sSup (F '' Icc (-R) R)
    0 < c_min ∧ c_min ≤ c_max ∧
      (∀ u : Wkp volume Ω 2 r, ‖u‖ ≤ B →
        ∀ y : closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
          c_min ≤ F (Wkp.continuousRepresentativeL hnr hΩ u y) ∧
          F (Wkp.continuousRepresentativeL hnr hΩ u y) ≤ c_max) ∧
      (∀ u : Wkp volume Ω 2 r, ‖u‖ ≤ B →
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
          c_min ≤ F (Wkp.value r u x) ∧ F (Wkp.value r u x) ≤ c_max) := by
  dsimp only
  set R := ‖Wkp.continuousRepresentativeL hnr hΩ‖ * B
  have hR : 0 ≤ R := mul_nonneg (norm_nonneg _) hB
  have hne : (Icc (-R) R).Nonempty := ⟨0, zero_mem_Icc_neg_self hR⟩
  obtain ⟨t_min, ht_min_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn hne hF_cont.continuousOn
  obtain ⟨t_max, ht_max_mem, ht_max⟩ := isCompact_Icc.exists_isMaxOn hne hF_cont.continuousOn
  have hbdd_below : BddBelow (F '' Icc (-R) R) := (isCompact_Icc.image hF_cont).bddBelow
  have hbdd_above : BddAbove (F '' Icc (-R) R) := (isCompact_Icc.image hF_cont).bddAbove
  have hmin_eq : sInf (F '' Icc (-R) R) = F t_min :=
    le_antisymm (csInf_le hbdd_below ⟨t_min, ht_min_mem, rfl⟩)
      (le_csInf ⟨_, ⟨0, zero_mem_Icc_neg_self hR, rfl⟩⟩ fun _ ⟨t, ht, h⟩ ↦ h ▸ ht_min ht)
  have hmax_eq : sSup (F '' Icc (-R) R) = F t_max :=
    le_antisymm
      (csSup_le ⟨_, ⟨0, zero_mem_Icc_neg_self hR, rfl⟩⟩ fun _ ⟨t, ht, h⟩ ↦ h ▸ ht_max ht)
      (le_csSup hbdd_above ⟨t_max, ht_max_mem, rfl⟩)
  have hpt : ∀ u : Wkp volume Ω 2 r, ‖u‖ ≤ B →
      ∀ y : closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
        sInf (F '' Icc (-R) R) ≤ F (Wkp.continuousRepresentativeL hnr hΩ u y) ∧
        F (Wkp.continuousRepresentativeL hnr hΩ u y) ≤ sSup (F '' Icc (-R) R) := fun u hu y ↦ by
    have hy_in : Wkp.continuousRepresentativeL hnr hΩ u y ∈ Icc (-R) R := mem_Icc.mpr (abs_le.mp <|
      (Wkp.abs_continuousRepresentativeL_le hnr hΩ u y).trans
        (mul_le_mul_of_nonneg_left hu (norm_nonneg _)))
    exact ⟨csInf_le hbdd_below ⟨_, hy_in, rfl⟩, le_csSup hbdd_above ⟨_, hy_in, rfl⟩⟩
  refine ⟨hmin_eq ▸ hF_pos t_min, hmin_eq ▸ hmax_eq ▸ ht_min ht_max_mem, hpt, fun u hu ↦ ?_⟩
  filter_upwards [Wkp.value_ae_eq_continuousRepresentativeL hnr hΩ u] with x ⟨hxΩ, hxeq⟩
  rw [hxeq]
  exact hpt u hu ⟨x, subset_closure hxΩ⟩

/-- **Existential uniform positivity bounds on $H^r(\Omega)$ balls**: for any continuous strictly
positive `F : ℝ → (0, ∞)` and `B ≥ 0`, there exist `0 < c_min ≤ c_max` uniformly bracketing
`F (u(x))` on `closure Ω` (and almost everywhere on `Ω`) across the closed `B`-ball in
`W^{r,2}(Ω)`. -/
theorem Wkp.exists_pos_bounds_comp_on_ball (hnr : n < 2 * r)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {F : ℝ → ℝ} (hF_cont : Continuous F) (hF_pos : ∀ t, 0 < F t)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ c_min c_max : ℝ, 0 < c_min ∧ c_min ≤ c_max ∧
      (∀ u : Wkp volume Ω 2 r, ‖u‖ ≤ B →
        ∀ y : closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
          c_min ≤ F (Wkp.continuousRepresentativeL hnr hΩ u y) ∧
          F (Wkp.continuousRepresentativeL hnr hΩ u y) ≤ c_max) ∧
      (∀ u : Wkp volume Ω 2 r, ‖u‖ ≤ B →
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
          c_min ≤ F (Wkp.value r u x) ∧ F (Wkp.value r u x) ≤ c_max) := by
  have h := Wkp.pos_bounds_comp_on_ball hnr hΩ hF_cont hF_pos hB
  exact ⟨_, _, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

end SmoothComposition

/-! ### Section 6: Nontrivial Witness -/

section Witnesses

/-- Non-vacuity witness on the unit ball $B(0, 1) \subset \mathbb{R}^2$ at supercritical order
$r = 2$ ($2 < 2 \cdot 2$): `IsBoundedLipschitzDomain (ball 0 1)` holds, and `Wkp.comp` acts
non-vacuously on the strictly positive quadratic link $F(t) = t^2 + 1$. -/
theorem Wkp.supercritical_comp_witness_ball2 :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∃ hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ∀ y : closure (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          Wkp.continuousRepresentativeL (by omega : 2 < 2 * 2) hΩ
            (Wkp.comp (by omega : 2 < 2 * 2) hΩ
              (F := fun t : ℝ ↦ t ^ 2 + 1)
              ((contDiff_id.pow 2).add contDiff_const) 0) y = 1 := by
  have hΩ : IsBoundedLipschitzDomain (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (PDE.isBoundedCkHolderDomain_ball (d := 2) (k := 1) (γ := 0) le_rfl le_rfl le_rfl
      zero_le_one zero_lt_one 0).isBoundedLipschitzDomain
  refine ⟨hΩ, hΩ, fun y ↦ ?_⟩
  rw [Wkp.continuousRepresentativeL_comp]; simp

end Witnesses

end TauCeti
end
