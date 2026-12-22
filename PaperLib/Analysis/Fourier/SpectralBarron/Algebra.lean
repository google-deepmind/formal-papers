module

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiCone
public import PaperLib.Analysis.Fourier.SpectralBarron.Regularity
public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Spectral Barron Spaces $\mathcal{B}^s([0, 1]^d)$: Algebra, Cone, Compactness, and Resolvent

This module develops the functional-analytic and algebraic structure of the spectral Barron spaces
`SpectralBarron d s` ($d \in \mathbb{N}$, $s \ge 0$):

* **Monotonicity & Compact Embeddings**: for $0 \le s \le t$, the continuous injective dense
  inclusion `SpectralBarron.embed : SpectralBarron d t →L[ℝ] SpectralBarron d s`, and for
  $0 \le s < t$, compactness `SpectralBarron.isCompactOperator_embed` proved via operator-norm
  convergence of finite-rank frequency truncations `SpectralBarron.truncation`.
* **Banach Algebra (Pointwise Multiplication)**: for $s \ge 0$, pointwise multiplication
  `SpectralBarron.mul` (`u * v`) realized on cosine coefficients via the product-to-sum
  convolution kernel, with exact pointwise evaluation `(u * v).eval x = u.eval x * v.eval x`,
  submultiplicative norm bound `‖u * v‖ ≤ max 1 (2 ^ (s - 1)) * ‖u‖ * ‖v‖`, and the bounded
  multiplication operator `SpectralBarron.mulLeft`.
* **Solid Positive Cone**:
  `SpectralBarron.nonnegCone d s = {u | ∀ x ∈ unitClosedCube d, 0 ≤ u.eval x}` is a proper closed
  convex cone (`IsProperConvexCone`, reusing `PaperLib.Analysis.FixedPoint.KrasnoselskiiCone`)
  with nonempty interior containing `1` and every element strictly positive on $[0, 1]^d$,
  together with `[Nontrivial]` witnesses.
* **Constant-Shift Helmholtz Resolvent**: for $\Lambda > 0$ and $s \ge 0$, the bounded linear
  resolvent `SpectralBarron.helmholtzInv d hs Λ hΛ :
  SpectralBarron d s →L[ℝ] SpectralBarron d (s + 2)` acting diagonally by
  $(-\Delta + \Lambda)^{-1} \Phi_k = (\pi^2 \sum_i k_i^2 + \Lambda)^{-1} \Phi_k$, serving as the
  exact two-sided inverse to `negLaplacian d hs + Λ • embed d hs (by linarith)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace SpectralBarron

/-! ### Continuous inclusion and compact embedding -/

section Embeddings

variable {d : ℕ}

/-- Summability of `k ↦ barronWeight s k * |u.coeff k|` for `u : SpectralBarron d t`
($0 \le s \le t$). -/
private lemma summable_embed_coeff {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (u : SpectralBarron d t) :
    Summable fun k : Fin d → ℕ ↦ barronWeight s k * |u.coeff k| := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (barronWeight_pos s k).le (abs_nonneg _))
    (fun k ↦ ?_) ((summable_barronWeight_mul_abs_coeff u).mul_left 2)
  calc barronWeight s k * |u.coeff k|
      ≤ (2 * barronWeight t k) * |u.coeff k| :=
        mul_le_mul_of_nonneg_right (barronWeight_le_of_le hs hst k) (abs_nonneg _)
    _ = 2 * (barronWeight t k * |u.coeff k|) := by ring

/-- Continuous inclusion $\mathcal{B}^t([0, 1]^d) \hookrightarrow \mathcal{B}^s([0, 1]^d)$ for
$0 \le s \le t$, preserving Fourier-cosine coefficients and pointwise evaluation. -/
def embed (d : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    SpectralBarron d t →L[ℝ] SpectralBarron d s :=
  LinearMap.mkContinuous
    { toFun := fun (u : SpectralBarron d t) ↦ ofCoeff u.coeff (summable_embed_coeff hs hst u)
      map_add' := fun u v ↦ ext_coeff fun k ↦ by simp
      map_smul' := fun c u ↦ ext_coeff fun k ↦ by simp }
    2 fun u ↦ by
      rw [norm_eq_tsum, norm_eq_tsum, ← tsum_mul_left]
      refine (summable_barronWeight_mul_abs_coeff _).tsum_le_tsum (fun k ↦ ?_)
        ((summable_barronWeight_mul_abs_coeff u).mul_left 2)
      change barronWeight s k *
          |(ofCoeff u.coeff (summable_embed_coeff hs hst u)).coeff k| ≤ _
      rw [coeff_ofCoeff]
      calc barronWeight s k * |u.coeff k|
          ≤ (2 * barronWeight t k) * |u.coeff k| :=
            mul_le_mul_of_nonneg_right (barronWeight_le_of_le hs hst k) (abs_nonneg _)
        _ = 2 * (barronWeight t k * |u.coeff k|) := by ring

/-- `embed` preserves every Fourier-cosine coefficient. -/
@[simp, grind =]
lemma coeff_embed {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (u : SpectralBarron d t)
    (k : Fin d → ℕ) : (embed d hs hst u).coeff k = u.coeff k :=
  coeff_ofCoeff _ (summable_embed_coeff hs hst u) k

/-- `embed` preserves pointwise evaluation everywhere on $\mathbb{R}^d$. -/
@[simp, grind =]
lemma eval_embed {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (u : SpectralBarron d t)
    (x : EuclideanSpace ℝ (Fin d)) : (embed d hs hst u).eval x = u.eval x := by
  simp only [eval_def, coeff_embed]

/-- `embed` is injective. -/
lemma embed_injective {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Function.Injective (embed d hs hst) := fun u v h ↦
  ext_coeff fun k ↦ by simpa only [coeff_embed] using congrArg (fun w ↦ w.coeff k) h

/-- When $0 < s \le t$, `embed` is a contraction: `‖embed d hs.le hst u‖ ≤ ‖u‖`. -/
lemma norm_embed_le_of_pos {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (u : SpectralBarron d t) :
    ‖embed d hs.le hst u‖ ≤ ‖u‖ := by
  rw [norm_eq_tsum, norm_eq_tsum]
  refine (summable_barronWeight_mul_abs_coeff _).tsum_le_tsum (fun k ↦ ?_)
    (summable_barronWeight_mul_abs_coeff u)
  rw [coeff_embed]
  exact mul_le_mul_of_nonneg_right (barronWeight_le_barronWeight_of_pos hs hst k) (abs_nonneg _)

/-- Frequency cutoff set $\{k : \mathrm{Fin}\,d \to \mathbb{N} \mid \forall i,\, k_i \le N\}$
as a `Finset`. -/
def freqBox (d N : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.range (N + 1)

/-- Membership characterization of `freqBox d N`. -/
@[simp, grind =]
lemma mem_freqBox_iff {N : ℕ} {k : Fin d → ℕ} : k ∈ freqBox d N ↔ ∀ i, k i ≤ N := by
  simp [freqBox]

/-- Coefficient formula for a finite linear combination of single cosine modes. -/
private lemma coeff_finset_sum_single {s : ℝ} (S : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℝ)
    (j : Fin d → ℕ) :
    (∑ k ∈ S, c k • single (s := s) k 1).coeff j = if j ∈ S then c j else 0 := by
  have hsum : ∀ (T : Finset (Fin d → ℕ)),
      (∑ k ∈ T, c k • single (s := s) k 1).coeff j =
        ∑ k ∈ T, (c k • single (s := s) k 1).coeff j := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]
  rw [hsum]
  by_cases hj : j ∈ S
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro h; exact (h hj).elim
  · rw [ite_eq_right hj, Finset.sum_eq_zero]
    intro k hk
    have hjk : j ≠ k := fun h ↦ hj (h ▸ hk)
    simp [hjk]

/-- Finite-rank frequency truncation operator
$P_N : \mathcal{B}^t([0, 1]^d) \to \mathcal{B}^s([0, 1]^d)$ keeping only frequencies in
`freqBox d N`. -/
def truncation (d : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (N : ℕ) :
    SpectralBarron d t →L[ℝ] SpectralBarron d s :=
  LinearMap.mkContinuous
    { toFun := fun (u : SpectralBarron d t) ↦ ∑ k ∈ freqBox d N, u.coeff k • single k 1
      map_add' := fun u v ↦ by
        simp only [coeff_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp only [coeff_smul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
    2 fun u ↦ by
      rw [norm_eq_tsum, norm_eq_tsum, ← tsum_mul_left]
      refine (summable_barronWeight_mul_abs_coeff _).tsum_le_tsum (fun k ↦ ?_)
        ((summable_barronWeight_mul_abs_coeff u).mul_left 2)
      change barronWeight s k * |(∑ j ∈ freqBox d N, u.coeff j • single (s := s) j 1).coeff k| ≤ _
      rw [coeff_finset_sum_single]
      split_ifs
      · calc barronWeight s k * |u.coeff k|
            ≤ (2 * barronWeight t k) * |u.coeff k| :=
              mul_le_mul_of_nonneg_right (barronWeight_le_of_le hs hst k) (abs_nonneg _)
          _ = 2 * (barronWeight t k * |u.coeff k|) := by ring
      · rw [abs_zero, mul_zero]
        exact mul_nonneg zero_le_two (mul_nonneg (barronWeight_pos t k).le (abs_nonneg _))

/-- Coefficient formula for `truncation`. -/
@[simp, grind =]
lemma coeff_truncation {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (N : ℕ) (u : SpectralBarron d t)
    (k : Fin d → ℕ) :
    (truncation d hs hst N u).coeff k = if k ∈ freqBox d N then u.coeff k else 0 :=
  coeff_finset_sum_single (freqBox d N) u.coeff k

/-- `truncation d hs hst N` has finite range. -/
lemma hasFiniteRange_truncation (d : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (N : ℕ) :
    ((truncation d hs hst N : SpectralBarron d t →L[ℝ] SpectralBarron d s) :
      SpectralBarron d t →ₗ[ℝ] SpectralBarron d s).HasFiniteRange := by
  let S : Set (SpectralBarron d s) :=
    (fun k ↦ single (s := s) k 1) '' (freqBox d N : Set (Fin d → ℕ))
  have hle : LinearMap.range
      ((truncation d hs hst N : SpectralBarron d t →L[ℝ] SpectralBarron d s) :
        SpectralBarron d t →ₗ[ℝ] SpectralBarron d s) ≤ Submodule.span ℝ S := by
    rintro _ ⟨u, rfl⟩
    change ∑ k ∈ freqBox d N, u.coeff k • single (s := s) k 1 ∈ _
    refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨k, Finset.mem_coe.mpr hk, rfl⟩
  have hfin : FiniteDimensional ℝ (Submodule.span ℝ S) :=
    FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet _).image _)
  have : FiniteDimensional ℝ (LinearMap.range
      ((truncation d hs hst N : SpectralBarron d t →L[ℝ] SpectralBarron d s) :
        SpectralBarron d t →ₗ[ℝ] SpectralBarron d s)) :=
    Submodule.finiteDimensional_of_le hle
  rw [LinearMap.hasFiniteRange_iff_range, ← Module.Finite.iff_fg]
  infer_instance

/-- Density of `Set.range (embed d hs hst)` in `SpectralBarron d s`. -/
theorem dense_range_embed (d : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Dense (Set.range (embed d hs hst)) := by
  rw [Metric.dense_iff]
  intro u r hr
  have hhasSum : HasSum (fun k : Fin d → ℕ ↦ barronWeight s k * |u.coeff k|) ‖u‖ := by
    rw [norm_eq_tsum]; exact (summable_barronWeight_mul_abs_coeff u).hasSum
  obtain ⟨F, hF⟩ := (Metric.tendsto_atTop.mp hhasSum) (r / 2) (half_pos hr)
  let N : ℕ := F.sup fun k ↦ Finset.univ.sup k
  have hFsub : F ⊆ freqBox d N := fun k hk ↦ by
    rw [mem_freqBox_iff]
    intro i
    exact (Finset.le_sup (f := k) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun k ↦ Finset.univ.sup k) hk)
  let v : SpectralBarron d t := ∑ k ∈ freqBox d N, u.coeff k • single k 1
  refine ⟨embed d hs hst v, ?_, ⟨v, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  have hdiff : ∀ k : Fin d → ℕ, (u - embed d hs hst v).coeff k =
      if k ∈ freqBox d N then 0 else u.coeff k := fun k ↦ by
    rw [coeff_sub, coeff_embed, coeff_finset_sum_single]
    split_ifs <;> ring
  have hsum_split : ∑ k ∈ freqBox d N, barronWeight s k * |u.coeff k| + ‖u - embed d hs hst v‖ =
      ‖u‖ := by
    rw [norm_eq_tsum (u - embed d hs hst v), norm_eq_tsum u]
    have hsplit := (summable_barronWeight_mul_abs_coeff u).sum_add_tsum_compl (s := freqBox d N)
    rw [← hsplit]
    congr 1
    rw [← tsum_subtype_eq_of_support_subset (s := (freqBox d N : Set (Fin d → ℕ))ᶜ)]
    · refine tsum_congr fun k ↦ ?_
      have hk : k.val ∉ freqBox d N := k.property
      rw [hdiff k.val, ite_eq_right hk]
    · intro k hk
      simp only [Function.mem_support, ne_eq, hdiff] at hk
      by_contra hmem
      simp only [Set.mem_compl_iff, Finset.mem_coe, not_not] at hmem
      exact hk (by simp [hmem])
  have hdist := hF (freqBox d N) hFsub
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [norm_nonneg (u - embed d hs hst v)])]
    at hdist
  linarith

/-- Operator-norm error bound between `embed` and `truncation` for $0 \le s < t$ and $N \ge 1$:
`‖embed d hs hst.le - truncation d hs hst.le N‖ ≤ 2 * (π * (N + 1)) ^ (s - t)`. -/
lemma norm_embed_sub_truncation_le {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (N : ℕ) :
    ‖embed d hs hst.le - truncation d hs hst.le N‖ ≤ 2 * (π * ((N : ℝ) + 1)) ^ (s - t) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  rw [sub_apply, norm_eq_tsum, norm_eq_tsum, ← tsum_mul_left]
  refine (summable_barronWeight_mul_abs_coeff _).tsum_le_tsum (fun k ↦ ?_)
    ((summable_barronWeight_mul_abs_coeff u).mul_left _)
  rw [coeff_sub, coeff_embed, coeff_truncation]
  by_cases hk : k ∈ freqBox d N
  · simp only [ite_eq_left hk, sub_self, abs_zero, mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (barronWeight_pos t k).le (abs_nonneg _))
  · simp only [ite_eq_right hk, sub_zero]
    have hsum_ge : ((N : ℝ) + 1) ≤ ∑ i : Fin d, (k i : ℝ) := by
      rw [mem_freqBox_iff] at hk
      push Not at hk
      obtain ⟨i, hi⟩ := hk
      have h1 : ((N : ℝ) + 1) ≤ (k i : ℝ) := by exact_mod_cast hi
      exact h1.trans (Finset.single_le_sum (f := fun j : Fin d ↦ (k j : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i))
    have hratio := barronWeight_div_barronWeight_le hs hst
      (by linarith [Nat.cast_nonneg (α := ℝ) N] : (1 : ℝ) ≤ (N : ℝ) + 1) hsum_ge
    have hwt : barronWeight s k ≤ 2 * (π * ((N : ℝ) + 1)) ^ (s - t) * barronWeight t k :=
      (div_le_iff₀ (barronWeight_pos t k)).mp hratio
    calc barronWeight s k * |u.coeff k|
        ≤ (2 * (π * ((N : ℝ) + 1)) ^ (s - t) * barronWeight t k) * |u.coeff k| :=
          mul_le_mul_of_nonneg_right hwt (abs_nonneg _)
      _ = 2 * (π * ((N : ℝ) + 1)) ^ (s - t) * (barronWeight t k * |u.coeff k|) := by ring

/-- **Compact embedding theorem**: for $0 \le s < t$, the inclusion
`embed d hs hst.le : SpectralBarron d t →L[ℝ] SpectralBarron d s` is a compact operator. -/
theorem isCompactOperator_embed (d : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    IsCompactOperator (embed d hs hst.le) := by
  have htend : Tendsto (fun N : ℕ ↦ truncation d hs hst.le N) atTop (𝓝 (embed d hs hst.le)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun N : ℕ ↦ 2 * (π * ((N : ℝ) + 1)) ^ (s - t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ π * ((N : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop Real.pi_pos
      have h2 : Tendsto (fun N : ℕ ↦ (π * ((N : ℝ) + 1)) ^ (s - t)) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop (sub_pos.mpr hst)).comp h1).congr fun N ↦ by
          dsimp only [Function.comp_apply]; rw [neg_sub]
      simpa only [mul_zero] using h2.const_mul 2
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hlim
    rw [norm_sub_rev]
    exact norm_embed_sub_truncation_le hs hst N
  exact isCompactOperator_of_tendsto htend
    (Eventually.of_forall fun N ↦ (hasFiniteRange_truncation d hs hst.le N).isCompactOperator)

end Embeddings

/-! ### Banach algebra structure (pointwise multiplication) -/

section BanachAlgebra

variable {d : ℕ}

/-- Summability of the dominating triple product over `((j, k), σ)`. -/
private lemma summable_mul_dom {s : ℝ} (u v : SpectralBarron d s) :
    Summable fun p : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → Bool) ↦
      (2 : ℝ)⁻¹ ^ d * max 1 ((2 : ℝ) ^ (s - 1)) *
        ((barronWeight s p.1 * |u.coeff p.1|) * (barronWeight s p.2.1 * |v.coeff p.2.1|)) := by
  set C : ℝ := max 1 ((2 : ℝ) ^ (s - 1))
  have hprod : Summable fun q : (Fin d → ℕ) × (Fin d → ℕ) ↦
      (barronWeight s q.1 * |u.coeff q.1|) * (barronWeight s q.2 * |v.coeff q.2|) :=
    (summable_barronWeight_mul_abs_coeff u).mul_of_nonneg
      (summable_barronWeight_mul_abs_coeff v)
      (fun k ↦ mul_nonneg (barronWeight_pos s k).le (abs_nonneg _))
      (fun k ↦ mul_nonneg (barronWeight_pos s k).le (abs_nonneg _))
  have h1 : Summable fun p : ((Fin d → ℕ) × (Fin d → ℕ)) × (Fin d → Bool) ↦
      ((2 : ℝ)⁻¹ ^ d * C *
        ((barronWeight s p.1.1 * |u.coeff p.1.1|) * (barronWeight s p.1.2 * |v.coeff p.1.2|))) *
        (1 : ℝ) :=
    (hprod.mul_left ((2 : ℝ)⁻¹ ^ d * C)).mul_of_nonneg
      (hasSum_fintype (fun _ : Fin d → Bool ↦ (1 : ℝ))).summable
      (fun q ↦ mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (barronWeight_pos s q.1).le (abs_nonneg _))
          (mul_nonneg (barronWeight_pos s q.2).le (abs_nonneg _))))
      (fun _ ↦ zero_le_one)
  let e : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → Bool) ≃
      ((Fin d → ℕ) × (Fin d → ℕ)) × (Fin d → Bool) := (Equiv.prodAssoc _ _ _).symm
  exact (h1.comp_injective e.injective).congr fun p ↦ by simp [e]

/-- Summability of the weighted product-to-sum triple over `(j, k, σ)`. -/
private lemma summable_mul_triple {s : ℝ} (hs : 0 ≤ s) (u v : SpectralBarron d s) :
    Summable fun p : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → Bool) ↦
      barronWeight s (cosineModeCombine p.1 p.2.1 p.2.2) *
        ((2 : ℝ)⁻¹ ^ d * |u.coeff p.1| * |v.coeff p.2.1|) := by
  set C : ℝ := max 1 ((2 : ℝ) ^ (s - 1))
  refine Summable.of_nonneg_of_le
    (fun p ↦ mul_nonneg (barronWeight_pos s _).le (by positivity))
    (fun p ↦ ?_) (summable_mul_dom u v)
  have hwt := barronWeight_combine_le hs p.1 p.2.1 p.2.2
  calc barronWeight s (cosineModeCombine p.1 p.2.1 p.2.2) *
          ((2 : ℝ)⁻¹ ^ d * |u.coeff p.1| * |v.coeff p.2.1|)
      ≤ (C * barronWeight s p.1 * barronWeight s p.2.1) *
          ((2 : ℝ)⁻¹ ^ d * |u.coeff p.1| * |v.coeff p.2.1|) :=
        mul_le_mul_of_nonneg_right hwt (by positivity)
    _ = (2 : ℝ)⁻¹ ^ d * C *
          ((barronWeight s p.1 * |u.coeff p.1|) * (barronWeight s p.2.1 * |v.coeff p.2.1|)) := by
        ring

/-- Raw Fourier-cosine convolution coefficient at frequency `m` for the product `u * v`. -/
def mulCoeff {s : ℝ} (u v : SpectralBarron d s) (m : Fin d → ℕ) : ℝ :=
  ∑' p : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → Bool),
    if cosineModeCombine p.1 p.2.1 p.2.2 = m then
      (2 : ℝ)⁻¹ ^ d * u.coeff p.1 * v.coeff p.2.1
    else 0

/-- Summability of the weighted convolution coefficients `m ↦ barronWeight s m * |mulCoeff u v m|`
for $s \ge 0$, together with the Banach-algebra submultiplicative bound. -/
lemma summable_mulCoeff_and_bound {s : ℝ} (hs : 0 ≤ s) (u v : SpectralBarron d s) :
    Summable (fun m : Fin d → ℕ ↦ barronWeight s m * |mulCoeff u v m|) ∧
      (∑' m : Fin d → ℕ, barronWeight s m * |mulCoeff u v m|) ≤
        max 1 ((2 : ℝ) ^ (s - 1)) * ‖u‖ * ‖v‖ := by
  classical
  set C : ℝ := max 1 ((2 : ℝ) ^ (s - 1))
  let πc : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → Bool) → Fin d → ℕ :=
    fun p ↦ cosineModeCombine p.1 p.2.1 p.2.2
  let F : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → Bool) → ℝ := fun p ↦
    barronWeight s (πc p) * ((2 : ℝ)⁻¹ ^ d * |u.coeff p.1| * |v.coeff p.2.1|)
  have hF_sum : Summable F := summable_mul_triple hs u v
  have hF_nn : ∀ p, 0 ≤ F p := fun p ↦ mul_nonneg (barronWeight_pos s _).le (by positivity)
  let G : (Fin d → ℕ) → ℝ := fun m ↦ ∑' p : πc ⁻¹' {m}, F p.val
  have hG_hasSum : HasSum G (∑' p, F p) := hF_sum.hasSum.tsum_fiberwise πc
  have hG_sum : Summable G := hG_hasSum.summable
  have hG_tsum : ∑' m : Fin d → ℕ, G m = ∑' p, F p := hG_hasSum.tsum_eq
  have hle_G : ∀ m : Fin d → ℕ, barronWeight s m * |mulCoeff u v m| ≤ G m := fun m ↦ by
    have hterm_sum : Summable fun p : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → Bool) ↦
        if πc p = m then (2 : ℝ)⁻¹ ^ d * u.coeff p.1 * v.coeff p.2.1 else 0 := by
      refine Summable.of_norm_bounded hF_sum fun p ↦ ?_
      split_ifs with hpm
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
        exact le_mul_of_one_le_left (by positivity) (one_le_barronWeight s (πc p))
      · simp [hF_nn p]
    have habs_le : |mulCoeff u v m| ≤
        ∑' p, ‖if πc p = m then (2 : ℝ)⁻¹ ^ d * u.coeff p.1 * v.coeff p.2.1 else 0‖ := by
      rw [mulCoeff, ← Real.norm_eq_abs]
      exact norm_tsum_le_tsum_norm hterm_sum.norm
    calc barronWeight s m * |mulCoeff u v m|
        ≤ barronWeight s m *
            ∑' p, ‖if πc p = m then (2 : ℝ)⁻¹ ^ d * u.coeff p.1 * v.coeff p.2.1 else 0‖ :=
          mul_le_mul_of_nonneg_left habs_le (barronWeight_pos s m).le
      _ = ∑' p, barronWeight s m *
            ‖if πc p = m then (2 : ℝ)⁻¹ ^ d * u.coeff p.1 * v.coeff p.2.1 else 0‖ :=
          tsum_mul_left.symm
      _ = G m := by
          rw [← tsum_subtype_eq_of_support_subset (s := πc ⁻¹' {m})]
          · refine tsum_congr fun p ↦ ?_
            have hpm : πc p.val = m := p.property
            rw [ite_eq_left hpm, Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ d)]
            dsimp only [F]
            rw [hpm]
          · intro p hp
            simp only [Function.mem_support, ne_eq] at hp
            change πc p = m
            by_contra hne
            exact hp (by rw [ite_eq_right hne, norm_zero, mul_zero])
  have hsum_m : Summable fun m : Fin d → ℕ ↦ barronWeight s m * |mulCoeff u v m| :=
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (barronWeight_pos s m).le (abs_nonneg _))
      hle_G hG_sum
  refine ⟨hsum_m, ?_⟩
  have hF_le : ∑' p, F p ≤ C * ‖u‖ * ‖v‖ := by
    let H : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → Bool) → ℝ := fun p ↦
      (2 : ℝ)⁻¹ ^ d * C *
        ((barronWeight s p.1 * |u.coeff p.1|) * (barronWeight s p.2.1 * |v.coeff p.2.1|))
    have hH_sum : Summable H := summable_mul_dom u v
    have hFH : ∀ p, F p ≤ H p := fun p ↦ by
      have hwt := barronWeight_combine_le hs p.1 p.2.1 p.2.2
      calc F p ≤ (C * barronWeight s p.1 * barronWeight s p.2.1) *
              ((2 : ℝ)⁻¹ ^ d * |u.coeff p.1| * |v.coeff p.2.1|) :=
            mul_le_mul_of_nonneg_right hwt (by positivity)
        _ = H p := by ring
    have hH_val : ∑' p, H p = C * ‖u‖ * ‖v‖ := by
      let e : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → Bool) ≃
          ((Fin d → ℕ) × (Fin d → ℕ)) × (Fin d → Bool) := (Equiv.prodAssoc _ _ _).symm
      rw [← Equiv.tsum_eq e.symm]
      have hprod_sum : Summable fun q : (Fin d → ℕ) × (Fin d → ℕ) ↦
          (barronWeight s q.1 * |u.coeff q.1|) * (barronWeight s q.2 * |v.coeff q.2|) :=
        (summable_barronWeight_mul_abs_coeff u).mul_of_nonneg
          (summable_barronWeight_mul_abs_coeff v)
          (fun k ↦ mul_nonneg (barronWeight_pos s k).le (abs_nonneg _))
          (fun k ↦ mul_nonneg (barronWeight_pos s k).le (abs_nonneg _))
      have hfactor : ∀ p : ((Fin d → ℕ) × (Fin d → ℕ)) × (Fin d → Bool),
          H (e.symm p) = ((2 : ℝ)⁻¹ ^ d * C *
            ((barronWeight s p.1.1 * |u.coeff p.1.1|) *
              (barronWeight s p.1.2 * |v.coeff p.1.2|))) * (1 : ℝ) := fun p ↦ by
        simp [H, e]
      simp_rw [hfactor]
      have hfin_sum : Summable (fun _ : Fin d → Bool ↦ (1 : ℝ)) :=
        (hasSum_fintype _).summable
      rw [← tsum_mul_tsum_of_summable_norm (hprod_sum.mul_left _).norm hfin_sum.norm,
        tsum_fintype (f := fun _ : Fin d → Bool ↦ (1 : ℝ)), Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, _root_.mul_one,
        tsum_mul_left,
        ← tsum_mul_tsum_of_summable_norm (summable_barronWeight_mul_abs_coeff u).norm
          (summable_barronWeight_mul_abs_coeff v).norm,
        ← norm_eq_tsum u, ← norm_eq_tsum v]
      have h2pow : ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ d := by push_cast; rfl
      rw [h2pow]
      have hcancel : (2 : ℝ)⁻¹ ^ d * (2 : ℝ) ^ d = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
      calc (2 : ℝ)⁻¹ ^ d * C * (‖u‖ * ‖v‖) * (2 : ℝ) ^ d
          = ((2 : ℝ)⁻¹ ^ d * (2 : ℝ) ^ d) * (C * ‖u‖ * ‖v‖) := by ring
        _ = C * ‖u‖ * ‖v‖ := by rw [hcancel, _root_.one_mul]
    exact (hF_sum.tsum_le_tsum hFH hH_sum).trans_eq hH_val
  calc ∑' m : Fin d → ℕ, barronWeight s m * |mulCoeff u v m|
      ≤ ∑' m : Fin d → ℕ, G m := hsum_m.tsum_le_tsum hle_G hG_sum
    _ = ∑' p, F p := hG_tsum
    _ ≤ C * ‖u‖ * ‖v‖ := hF_le

/-- Pointwise multiplication on `SpectralBarron d s` for $s \ge 0$. -/
def mul {s : ℝ} (hs : 0 ≤ s) (u v : SpectralBarron d s) : SpectralBarron d s :=
  ofCoeff (mulCoeff u v) (summable_mulCoeff_and_bound hs u v).1

/-- Coefficient formula for `SpectralBarron.mul`. -/
@[simp, grind =]
lemma coeff_mul {s : ℝ} (hs : 0 ≤ s) (u v : SpectralBarron d s) (m : Fin d → ℕ) :
    (mul hs u v).coeff m = mulCoeff u v m :=
  coeff_ofCoeff _ _ m

/-- Submultiplicative Banach-algebra norm bound:
`‖mul hs u v‖ ≤ max 1 (2 ^ (s - 1)) * ‖u‖ * ‖v‖`. -/
theorem norm_mul_le {s : ℝ} (hs : 0 ≤ s) (u v : SpectralBarron d s) :
    ‖mul hs u v‖ ≤ max 1 ((2 : ℝ) ^ (s - 1)) * ‖u‖ * ‖v‖ := by
  rw [norm_eq_tsum]
  simpa only [coeff_mul] using (summable_mulCoeff_and_bound hs u v).2

/-- Pointwise evaluation of `mul hs u v` is the pointwise product `u.eval x * v.eval x`. -/
theorem eval_mul {s : ℝ} (hs : 0 ≤ s) (u v : SpectralBarron d s)
    (x : EuclideanSpace ℝ (Fin d)) :
    (mul hs u v).eval x = u.eval x * v.eval x := by
  classical
  let πc : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → Bool) → Fin d → ℕ :=
    fun p ↦ cosineModeCombine p.1 p.2.1 p.2.2
  let T : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → Bool) → ℝ := fun p ↦
    (2 : ℝ)⁻¹ ^ d * u.coeff p.1 * v.coeff p.2.1 * cosineMode (πc p) x
  have hT_sum : Summable T := by
    refine Summable.of_norm_bounded (summable_mul_triple hs u v) fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    calc (2 : ℝ)⁻¹ ^ d * |u.coeff p.1| * |v.coeff p.2.1| * |cosineMode (πc p) x|
        ≤ (2 : ℝ)⁻¹ ^ d * |u.coeff p.1| * |v.coeff p.2.1| * 1 := by
          gcongr; exact abs_cosineMode_le_one _ x
      _ = (2 : ℝ)⁻¹ ^ d * |u.coeff p.1| * |v.coeff p.2.1| := _root_.mul_one _
      _ ≤ barronWeight s (πc p) * ((2 : ℝ)⁻¹ ^ d * |u.coeff p.1| * |v.coeff p.2.1|) :=
          le_mul_of_one_le_left (by positivity) (one_le_barronWeight s _)
  have hlhs : (mul hs u v).eval x = ∑' p, T p := by
    rw [eval_def, ← (hT_sum.hasSum.tsum_fiberwise πc).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    rw [coeff_mul, mulCoeff, ← tsum_mul_right]
    rw [← tsum_subtype_eq_of_support_subset (s := πc ⁻¹' {m})]
    · refine tsum_congr fun p ↦ ?_
      have hpm : cosineModeCombine p.val.1 p.val.2.1 p.val.2.2 = m := p.property
      rw [ite_eq_left hpm]
      dsimp only [T, πc]
      rw [hpm]
    · intro p hp
      simp only [Function.mem_support, ne_eq] at hp
      change cosineModeCombine p.1 p.2.1 p.2.2 = m
      by_contra hne
      exact hp (by rw [ite_eq_right hne, zero_mul])
  have hrhs : u.eval x * v.eval x = ∑' p, T p := by
    rw [eval_def, eval_def,
      tsum_mul_tsum_of_summable_norm (summable_eval_term u x).norm (summable_eval_term v x).norm]
    let e : ((Fin d → ℕ) × (Fin d → ℕ)) × (Fin d → Bool) ≃
        (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → Bool) := Equiv.prodAssoc _ _ _
    rw [← Equiv.tsum_eq e]
    have hT_e : Summable (fun c ↦ T (e c)) := hT_sum.comp_injective e.injective
    rw [Summable.tsum_prod' hT_e (fun q ↦ (hasSum_fintype _).summable)]
    refine tsum_congr fun q ↦ ?_
    rw [tsum_fintype]
    have hprod : (u.coeff q.1 * cosineMode q.1 x) * (v.coeff q.2 * cosineMode q.2 x) =
        u.coeff q.1 * v.coeff q.2 * (cosineMode q.1 x * cosineMode q.2 x) := by ring
    rw [hprod, cosineMode_mul_cosineMode, ← _root_.mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [e, Equiv.prodAssoc_apply, T, πc]; ring
  rw [hlhs, hrhs]

/-- Commutativity of `SpectralBarron.mul`. -/
lemma mul_comm {s : ℝ} (hs : 0 ≤ s) (u v : SpectralBarron d s) :
    mul hs u v = mul hs v u :=
  eq_iff_eqOn_unitClosedCube.mp fun x _ ↦ by rw [eval_mul, eval_mul, _root_.mul_comm]

/-- Associativity of `SpectralBarron.mul`. -/
lemma mul_assoc {s : ℝ} (hs : 0 ≤ s) (u v w : SpectralBarron d s) :
    mul hs (mul hs u v) w = mul hs u (mul hs v w) :=
  eq_iff_eqOn_unitClosedCube.mp fun x _ ↦ by
    rw [eval_mul, eval_mul, eval_mul, eval_mul, _root_.mul_assoc]

/-- Left identity `mul hs 1 u = u`. -/
@[simp]
lemma one_mul {s : ℝ} (hs : 0 ≤ s) (u : SpectralBarron d s) :
    mul hs 1 u = u :=
  eq_iff_eqOn_unitClosedCube.mp fun x _ ↦ by rw [eval_mul, eval_one, _root_.one_mul]

/-- Right identity `mul hs u 1 = u`. -/
@[simp]
lemma mul_one {s : ℝ} (hs : 0 ≤ s) (u : SpectralBarron d s) :
    mul hs u 1 = u :=
  eq_iff_eqOn_unitClosedCube.mp fun x _ ↦ by rw [eval_mul, eval_one, _root_.mul_one]

/-- Left distributivity of `SpectralBarron.mul`. -/
lemma mul_add {s : ℝ} (hs : 0 ≤ s) (u v w : SpectralBarron d s) :
    mul hs u (v + w) = mul hs u v + mul hs u w :=
  eq_iff_eqOn_unitClosedCube.mp fun x _ ↦ by
    rw [eval_mul, eval_add, eval_add, eval_mul, eval_mul, _root_.mul_add]

/-- Right distributivity of `SpectralBarron.mul`. -/
lemma add_mul {s : ℝ} (hs : 0 ≤ s) (u v w : SpectralBarron d s) :
    mul hs (u + v) w = mul hs u w + mul hs v w :=
  eq_iff_eqOn_unitClosedCube.mp fun x _ ↦ by
    rw [eval_mul, eval_add, eval_add, eval_mul, eval_mul, _root_.add_mul]

/-- Scalar compatibility `mul hs u (c • v) = c • mul hs u v`. -/
lemma mul_smul {s : ℝ} (hs : 0 ≤ s) (c : ℝ) (u v : SpectralBarron d s) :
    mul hs u (c • v) = c • mul hs u v :=
  eq_iff_eqOn_unitClosedCube.mp fun x _ ↦ by
    rw [eval_mul, eval_smul, eval_smul, eval_mul]; ring

/-- Bounded linear left-multiplication operator $v \mapsto u \cdot v$ on `SpectralBarron d s`
for $s \ge 0$. -/
def mulLeft {s : ℝ} (hs : 0 ≤ s) (u : SpectralBarron d s) :
    SpectralBarron d s →L[ℝ] SpectralBarron d s :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ mul hs u v
      map_add' := fun v w ↦ mul_add hs u v w
      map_smul' := fun c v ↦ mul_smul hs c u v }
    (max 1 ((2 : ℝ) ^ (s - 1)) * ‖u‖) fun v ↦ norm_mul_le hs u v

/-- Evaluation of `mulLeft`. -/
@[simp, grind =]
lemma mulLeft_apply {s : ℝ} (hs : 0 ≤ s) (u v : SpectralBarron d s) :
    mulLeft hs u v = mul hs u v := (rfl)

/-- Operator-norm bound on `mulLeft`. -/
lemma norm_mulLeft_le {s : ℝ} (hs : 0 ≤ s) (u : SpectralBarron d s) :
    ‖mulLeft hs u‖ ≤ max 1 ((2 : ℝ) ^ (s - 1)) * ‖u‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ norm_mul_le hs u v

/-- Left zero absorption `mul hs 0 u = 0`. -/
@[simp]
lemma mul_zero_left {s : ℝ} (hs : 0 ≤ s) (u : SpectralBarron d s) :
    mul hs 0 u = 0 :=
  eq_iff_eqOn_unitClosedCube.mp fun x _ ↦ by rw [eval_mul, eval_zero, zero_mul]

/-- Right zero absorption `mul hs u 0 = 0`. -/
@[simp]
lemma mul_zero_right {s : ℝ} (hs : 0 ≤ s) (u : SpectralBarron d s) :
    mul hs u 0 = 0 :=
  eq_iff_eqOn_unitClosedCube.mp fun x _ ↦ by rw [eval_mul, eval_zero, mul_zero]

/-- Pointwise multiplication instance `u * v` on `SpectralBarron d s` when `[Fact (0 ≤ s)]`. -/
instance instMul {s : ℝ} [hs : Fact (0 ≤ s)] : Mul (SpectralBarron d s) where
  mul := mul hs.out

/-- Commutative ring structure on `SpectralBarron d s` via pointwise multiplication when
`[Fact (0 ≤ s)]` (sharing the `AddCommGroup` carrier of `instNormedAddCommGroup`). -/
instance instCommRing {s : ℝ} [hs : Fact (0 ≤ s)] : CommRing (SpectralBarron d s) :=
  { (inferInstance : AddCommGroup (SpectralBarron d s)),
    (inferInstance : Mul (SpectralBarron d s)) with
    left_distrib := mul_add hs.out
    right_distrib := add_mul hs.out
    zero_mul := mul_zero_left hs.out
    mul_zero := mul_zero_right hs.out
    mul_assoc := mul_assoc hs.out
    one := 1
    one_mul := one_mul hs.out
    mul_one := mul_one hs.out
    mul_comm := mul_comm hs.out }

/-- Under `[Fact (0 ≤ s)]`, `(u * v).eval x = u.eval x * v.eval x`. -/
@[simp, grind =]
lemma eval_hmul {s : ℝ} [hs : Fact (0 ≤ s)] (u v : SpectralBarron d s)
    (x : EuclideanSpace ℝ (Fin d)) :
    (u * v).eval x = u.eval x * v.eval x :=
  eval_mul hs.out u v x

/-- Under `[Fact (0 ≤ s)]`, `‖u * v‖ ≤ max 1 (2 ^ (s - 1)) * ‖u‖ * ‖v‖`. -/
lemma norm_hmul_le {s : ℝ} [hs : Fact (0 ≤ s)] (u v : SpectralBarron d s) :
    ‖u * v‖ ≤ max 1 ((2 : ℝ) ^ (s - 1)) * ‖u‖ * ‖v‖ :=
  norm_mul_le hs.out u v

end BanachAlgebra

/-! ### Solid positive cone and nontrivial witnesses -/

section PositiveCone

variable {d : ℕ} {s : ℝ}

/-- The positive cone $K_s = \{u \in \mathcal{B}^s([0, 1]^d) \mid \forall x \in [0, 1]^d,\,
u(x) \ge 0\}$. -/
def nonnegCone (d : ℕ) (s : ℝ) : Set (SpectralBarron d s) :=
  {u | ∀ x ∈ unitClosedCube d, 0 ≤ u.eval x}

/-- Definitional expansion of `nonnegCone`. -/
lemma nonnegCone_def (d : ℕ) (s : ℝ) :
    nonnegCone d s = {u : SpectralBarron d s | ∀ x ∈ unitClosedCube d, 0 ≤ u.eval x} := (rfl)

/-- Membership characterization of `nonnegCone`. -/
@[simp, grind =]
lemma mem_nonnegCone_iff {u : SpectralBarron d s} :
    u ∈ nonnegCone d s ↔ ∀ x ∈ unitClosedCube d, 0 ≤ u.eval x := Iff.rfl

/-- `nonnegCone d s` is closed in `SpectralBarron d s`. -/
lemma isClosed_nonnegCone (d : ℕ) (s : ℝ) : IsClosed (nonnegCone d s) := by
  have heq : nonnegCone d s =
      ⋂ x : unitClosedCube d, {u : SpectralBarron d s | (0 : ℝ) ≤ u.eval x.val} := by
    ext u; simp [mem_nonnegCone_iff]
  rw [heq]
  refine isClosed_iInter fun x ↦ isClosed_le continuous_const ?_
  have heval_cont : Continuous (fun u : SpectralBarron d s ↦ u.eval x.val) :=
    (ContinuousMap.evalCLM ℝ x).continuous.comp (toContinuousMap d s).continuous
  exact heval_cont

/-- `nonnegCone d s` is a proper closed convex cone (`IsProperConvexCone`). -/
theorem isProperConvexCone_nonnegCone (d : ℕ) (s : ℝ) :
    IsProperConvexCone (nonnegCone d s) := by
  refine ⟨isClosed_nonnegCone d s, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv a b ha hb _ x hx
    rw [eval_add, eval_smul, eval_smul]
    exact add_nonneg (mul_nonneg ha (hu x hx)) (mul_nonneg hb (hv x hx))
  · intro x _; rw [eval_zero]
  · intro c hc u hu x hx
    rw [eval_smul]
    exact mul_nonneg hc (hu x hx)
  · intro u hu hnu
    refine eq_iff_eqOn_unitClosedCube.mp fun x hx ↦ ?_
    rw [eval_zero]
    have h1 := hu x hx
    have h2 := hnu x hx
    rw [eval_neg] at h2
    linarith

/-- Strict positivity interior criterion: if $u(x) > 0$ for all $x \in [0, 1]^d$, then
$u \in \mathrm{int}(K_s)$. -/
theorem mem_interior_nonnegCone_of_pos {u : SpectralBarron d s}
    (hpos : ∀ x ∈ unitClosedCube d, 0 < u.eval x) :
    u ∈ interior (nonnegCone d s) := by
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_unitClosedCube d).exists_isMinOn
    (nonempty_unitClosedCube d) u.continuous_eval.continuousOn
  set δ : ℝ := u.eval x₀
  have hδ : 0 < δ := hpos x₀ hx₀
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨δ, hδ, fun v hv x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hv
  have hdiff : |v.eval x - u.eval x| ≤ ‖v - u‖ := by
    rw [← eval_sub]; exact abs_eval_le_norm (v - u) x
  have hle : δ ≤ u.eval x := hmin hx
  have h1 : u.eval x - v.eval x ≤ ‖v - u‖ := by
    have := (abs_le.mp hdiff).1; linarith
  linarith

/-- The constant function `1` lies in the interior of `nonnegCone d s`. -/
theorem one_mem_interior_nonnegCone (d : ℕ) (s : ℝ) :
    (1 : SpectralBarron d s) ∈ interior (nonnegCone d s) :=
  mem_interior_nonnegCone_of_pos fun x _ ↦ by rw [eval_one]; exact zero_lt_one

/-- `nonnegCone d s` is a solid cone (its interior is nonempty). -/
theorem interior_nonnegCone_nonempty (d : ℕ) (s : ℝ) :
    (interior (nonnegCone d s)).Nonempty :=
  ⟨1, one_mem_interior_nonnegCone d s⟩

/-- Non-vacuity witness: `1 ∈ nonnegCone d s`. -/
lemma one_mem_nonnegCone (d : ℕ) (s : ℝ) : (1 : SpectralBarron d s) ∈ nonnegCone d s :=
  interior_subset (one_mem_interior_nonnegCone d s)

/-- Negative witness for $d \ge 1$: the single mode `single (fun _ ↦ 1) 1` does not belong to
`nonnegCone d s` (since it evaluates to $-1$ at $e_0 = (1, 0, \dots, 0) \in [0, 1]^d$). -/
theorem single_ones_not_mem_nonnegCone {d : ℕ} (hd : 0 < d) (s : ℝ) :
    single (s := s) (fun _ : Fin d ↦ 1) 1 ∉ nonnegCone d s := by
  intro hmem
  let i₀ : Fin d := ⟨0, hd⟩
  let x₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  have hx₀ : x₀ ∈ unitClosedCube d := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp [x₀, EuclideanSpace.single]
    · simp [x₀, EuclideanSpace.single, hi]
  have hge := hmem x₀ hx₀
  rw [eval_single, _root_.one_mul, cosineMode_apply] at hge
  have hval : ∏ i : Fin d, Real.cos (π * ((1 : ℕ) : ℝ) * x₀ i) = -1 := by
    rw [Finset.prod_eq_single i₀]
    · simp [x₀, EuclideanSpace.single]
    · intro j _ hji; simp [x₀, EuclideanSpace.single, hji]
    · intro hi; exact (hi (Finset.mem_univ i₀)).elim
  rw [hval] at hge
  linarith

/-- Exact Barron norm of the witness mode `single (fun _ ↦ 1) 1`. -/
lemma norm_single_ones (d : ℕ) (s : ℝ) :
    ‖single (s := s) (fun _ : Fin d ↦ 1) 1‖ = 1 + π ^ s * (d : ℝ) ^ s := by
  rw [norm_single, abs_one, _root_.mul_one, barronWeight_def]
  simp

end PositiveCone

/-! ### Constant-shift Helmholtz resolvent $(-\Delta + \Lambda)^{-1}$ -/

section HelmholtzResolvent

variable {d : ℕ}

/-- Key weight ratio bound for the Helmholtz resolvent $(-\Delta + \Lambda)^{-1}$ with $\Lambda > 0$
and $s \ge 0$:
`barronWeight (s + 2) k ≤ (Λ⁻¹ + (d : ℝ)) * (π ^ 2 * ∑ i, k_i ^ 2 + Λ) * barronWeight s k`. -/
lemma barronWeight_add_two_le_mul_helmholtz {s Λ : ℝ} (hs : 0 ≤ s) (hΛ : 0 < Λ) (k : Fin d → ℕ) :
    barronWeight (s + 2) k ≤
      (Λ⁻¹ + (d : ℝ)) * (π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2 + Λ) * barronWeight s k := by
  set S : ℝ := ∑ i : Fin d, (k i : ℝ)
  set Q : ℝ := ∑ i : Fin d, (k i : ℝ) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hCS : S ^ 2 ≤ (d : ℝ) * Q := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
      (f := fun i : Fin d ↦ (k i : ℝ))
    simpa only [Finset.card_univ, Fintype.card_fin] using h
  rw [barronWeight_def, barronWeight_def]
  have h1 : (1 : ℝ) ≤ Λ⁻¹ * (π ^ 2 * Q + Λ) := by
    have hΛne : Λ ≠ 0 := hΛ.ne'
    have hnn : 0 ≤ Λ⁻¹ * (π ^ 2 * Q) := by positivity
    calc (1 : ℝ) = Λ⁻¹ * Λ := (inv_mul_cancel₀ hΛne).symm
      _ ≤ Λ⁻¹ * (π ^ 2 * Q + Λ) := by linarith
  have h1_w : (1 : ℝ) ≤ Λ⁻¹ * (π ^ 2 * Q + Λ) * (1 + π ^ s * S ^ s) := by
    have hge1 : 1 ≤ 1 + π ^ s * S ^ s := by
      have : 0 ≤ π ^ s * S ^ s := by positivity
      linarith
    exact h1.trans (le_mul_of_one_le_right (by positivity) hge1)
  have h2 : π ^ (s + 2) * S ^ (s + 2) ≤ (d : ℝ) * (π ^ 2 * Q + Λ) * (1 + π ^ s * S ^ s) := by
    by_cases hS0 : S = 0
    · rw [hS0, Real.zero_rpow (by linarith : s + 2 ≠ 0), mul_zero]
      positivity
    · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
      rw [Real.rpow_add Real.pi_pos, Real.rpow_add hSpos, Real.rpow_two, Real.rpow_two]
      have hterm : π ^ s * π ^ 2 * (S ^ s * S ^ 2) = (π ^ 2 * S ^ 2) * (π ^ s * S ^ s) := by ring
      rw [hterm]
      have hle1 : π ^ 2 * S ^ 2 ≤ (d : ℝ) * (π ^ 2 * Q + Λ) := by
        calc π ^ 2 * S ^ 2 ≤ π ^ 2 * ((d : ℝ) * Q) := mul_le_mul_of_nonneg_left hCS (sq_nonneg π)
          _ = (d : ℝ) * (π ^ 2 * Q) := by ring
          _ ≤ (d : ℝ) * (π ^ 2 * Q + Λ) := by gcongr; linarith
      have hle2 : π ^ s * S ^ s ≤ 1 + π ^ s * S ^ s := by linarith
      exact mul_le_mul hle1 hle2 (by positivity) (by positivity)
  calc 1 + π ^ (s + 2) * S ^ (s + 2)
      ≤ Λ⁻¹ * (π ^ 2 * Q + Λ) * (1 + π ^ s * S ^ s) +
          (d : ℝ) * (π ^ 2 * Q + Λ) * (1 + π ^ s * S ^ s) := add_le_add h1_w h2
    _ = (Λ⁻¹ + (d : ℝ)) * (π ^ 2 * Q + Λ) * (1 + π ^ s * S ^ s) := by ring

/-- Termwise weighted bound for the Helmholtz resolvent coefficients. -/
private lemma barronWeight_helmholtz_term_le {s Λ : ℝ} (hs : 0 ≤ s) (hΛ : 0 < Λ)
    (f : SpectralBarron d s) (k : Fin d → ℕ) :
    barronWeight (s + 2) k * |f.coeff k / (π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2 + Λ)| ≤
      (Λ⁻¹ + (d : ℝ)) * (barronWeight s k * |f.coeff k|) := by
  have hden_pos : 0 < π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2 + Λ := by
    have : 0 ≤ π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2 := by positivity
    linarith
  rw [abs_div, abs_of_pos hden_pos]
  have hrat : barronWeight (s + 2) k / (π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2 + Λ) ≤
      (Λ⁻¹ + (d : ℝ)) * barronWeight s k := by
    rw [div_le_iff₀ hden_pos]
    calc barronWeight (s + 2) k
        ≤ (Λ⁻¹ + (d : ℝ)) * (π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2 + Λ) *
            barronWeight s k := barronWeight_add_two_le_mul_helmholtz hs hΛ k
      _ = (Λ⁻¹ + (d : ℝ)) * barronWeight s k *
            (π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2 + Λ) := by ring
  calc barronWeight (s + 2) k * (|f.coeff k| / (π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2 + Λ))
      = (barronWeight (s + 2) k / (π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2 + Λ)) * |f.coeff k| := by
        ring
    _ ≤ ((Λ⁻¹ + (d : ℝ)) * barronWeight s k) * |f.coeff k| :=
        mul_le_mul_of_nonneg_right hrat (abs_nonneg _)
    _ = (Λ⁻¹ + (d : ℝ)) * (barronWeight s k * |f.coeff k|) := by ring

/-- Summability of the weighted Helmholtz resolvent coefficients. -/
private lemma summable_helmholtzInv_coeff {s Λ : ℝ} (hs : 0 ≤ s) (hΛ : 0 < Λ)
    (f : SpectralBarron d s) :
    Summable fun k : Fin d → ℕ ↦
      barronWeight (s + 2) k * |f.coeff k / (π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2 + Λ)| :=
  Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (barronWeight_pos (s + 2) k).le (abs_nonneg _))
    (barronWeight_helmholtz_term_le hs hΛ f)
    ((summable_barronWeight_mul_abs_coeff f).mul_left (Λ⁻¹ + (d : ℝ)))

/-- Constant-shift Helmholtz resolvent $(-\Delta + \Lambda)^{-1} : \mathcal{B}^s([0, 1]^d) \to
\mathcal{B}^{s + 2}([0, 1]^d)$ for $\Lambda > 0$ and $s \ge 0$, acting diagonally by
$c_k \mapsto c_k / (\pi^2 \sum_i k_i^2 + \Lambda)$. -/
def helmholtzInv (d : ℕ) {s : ℝ} (hs : 0 ≤ s) (Λ : ℝ) (hΛ : 0 < Λ) :
    SpectralBarron d s →L[ℝ] SpectralBarron d (s + 2) :=
  LinearMap.mkContinuous
    { toFun := fun (f : SpectralBarron d s) ↦
        ofCoeff (fun k ↦ f.coeff k / (π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2 + Λ))
          (summable_helmholtzInv_coeff hs hΛ f)
      map_add' := fun f g ↦ ext_coeff fun k ↦ by simp [add_div]
      map_smul' := fun c f ↦ ext_coeff fun k ↦ by simp [mul_div_assoc] }
    (Λ⁻¹ + (d : ℝ)) fun f ↦ by
      rw [norm_eq_tsum, norm_eq_tsum, ← tsum_mul_left]
      refine (summable_barronWeight_mul_abs_coeff _).tsum_le_tsum (fun k ↦ ?_)
        ((summable_barronWeight_mul_abs_coeff f).mul_left (Λ⁻¹ + (d : ℝ)))
      change barronWeight (s + 2) k *
          |(ofCoeff (fun k ↦ f.coeff k / (π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2 + Λ))
            (summable_helmholtzInv_coeff hs hΛ f)).coeff k| ≤ _
      rw [coeff_ofCoeff]
      exact barronWeight_helmholtz_term_le hs hΛ f k

/-- Fourier-cosine coefficient formula for `helmholtzInv`. -/
@[simp, grind =]
lemma coeff_helmholtzInv {s : ℝ} (hs : 0 ≤ s) (Λ : ℝ) (hΛ : 0 < Λ) (f : SpectralBarron d s)
    (k : Fin d → ℕ) :
    (helmholtzInv d hs Λ hΛ f).coeff k = f.coeff k / (π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2 + Λ) :=
  coeff_ofCoeff _ (summable_helmholtzInv_coeff hs hΛ f) k

/-- Right-inverse identity: $(-\Delta + \Lambda) (-\Delta + \Lambda)^{-1} f = f$ in
$\mathcal{B}^s([0, 1]^d)$. -/
theorem negLaplacian_add_smul_helmholtzInv {s : ℝ} (hs : 0 ≤ s) (Λ : ℝ) (hΛ : 0 < Λ)
    (f : SpectralBarron d s) :
    (negLaplacian d hs + Λ • embed d hs (by linarith : s ≤ s + 2))
      (helmholtzInv d hs Λ hΛ f) = f := by
  apply ext_coeff
  intro k
  simp only [add_apply, smul_apply, coeff_add, coeff_smul,
    coeff_negLaplacian, coeff_embed, coeff_helmholtzInv]
  have hden_pos : 0 < π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2 + Λ := by
    have : 0 ≤ π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2 := by positivity
    linarith
  field_simp [hden_pos.ne']

/-- Left-inverse identity: $(-\Delta + \Lambda)^{-1} (-\Delta + \Lambda) u = u$ in
$\mathcal{B}^{s + 2}([0, 1]^d)$. -/
theorem helmholtzInv_negLaplacian_add_smul {s : ℝ} (hs : 0 ≤ s) (Λ : ℝ) (hΛ : 0 < Λ)
    (u : SpectralBarron d (s + 2)) :
    helmholtzInv d hs Λ hΛ
      ((negLaplacian d hs + Λ • embed d hs (by linarith : s ≤ s + 2)) u) = u := by
  apply ext_coeff
  intro k
  simp only [coeff_helmholtzInv, add_apply, smul_apply,
    coeff_add, coeff_smul, coeff_negLaplacian, coeff_embed]
  have hden_pos : 0 < π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2 + Λ := by
    have : 0 ≤ π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2 := by positivity
    linarith
  field_simp [hden_pos.ne']

/-- Operator-level composition identity `(negLaplacian + Λ • embed).comp (helmholtzInv Λ) = id`. -/
lemma negLaplacian_add_smul_comp_helmholtzInv {s : ℝ} (hs : 0 ≤ s) (Λ : ℝ) (hΛ : 0 < Λ) :
    (negLaplacian d hs + Λ • embed d hs (by linarith : s ≤ s + 2)).comp
      (helmholtzInv d hs Λ hΛ) = ContinuousLinearMap.id ℝ (SpectralBarron d s) :=
  ContinuousLinearMap.ext (negLaplacian_add_smul_helmholtzInv hs Λ hΛ)

/-- Operator-level composition identity `(helmholtzInv Λ).comp (negLaplacian + Λ • embed) = id`. -/
lemma helmholtzInv_comp_negLaplacian_add_smul {s : ℝ} (hs : 0 ≤ s) (Λ : ℝ) (hΛ : 0 < Λ) :
    (helmholtzInv d hs Λ hΛ).comp
      (negLaplacian d hs + Λ • embed d hs (by linarith : s ≤ s + 2)) =
      ContinuousLinearMap.id ℝ (SpectralBarron d (s + 2)) :=
  ContinuousLinearMap.ext (helmholtzInv_negLaplacian_add_smul hs Λ hΛ)

/-- Pointwise PDE identity: for $u = (-\Delta + \Lambda)^{-1} f \in \mathcal{B}^{s + 2}([0, 1]^d)$,
$-\Delta u(x) + \Lambda u(x) = f(x)$ for every $x \in \mathbb{R}^d$. -/
theorem neg_laplacian_eval_add_smul_helmholtzInv {s : ℝ} (hs : 0 ≤ s) (Λ : ℝ) (hΛ : 0 < Λ)
    (f : SpectralBarron d s) (x : EuclideanSpace ℝ (Fin d)) :
    -Laplacian.laplacian (helmholtzInv d hs Λ hΛ f).eval x +
        Λ * (helmholtzInv d hs Λ hΛ f).eval x = f.eval x := by
  have h := congrArg (fun g : SpectralBarron d s ↦ g.eval x)
    (negLaplacian_add_smul_helmholtzInv hs Λ hΛ f)
  simpa only [add_apply, smul_apply, eval_add, eval_smul,
    eval_embed, negLaplacian_eval_eq_neg_laplacian] using h

end HelmholtzResolvent

end SpectralBarron
