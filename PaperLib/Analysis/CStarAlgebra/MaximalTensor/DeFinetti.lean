module

public import PaperLib.Analysis.CStarAlgebra.MaximalTensor.Infinite
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.Regular
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Størmer's Extreme-Point Theorem and the Maximal-Tensor Quantum de Finetti Theorem
This module establishes Størmer's extreme-point characterization of permutation-symmetric states on
the infinite maximal $C^*$-tensor power $D^{\otimes_{\max} \infty}$ (`CStarAlgebra.MaxTensorInf D`)
of a unital complex $C^*$-algebra $D$, derives Krein–Milman positivity and uniform norm bounds on
symmetric states, and proves the maximal-tensor quantum de Finetti theorem representing every
symmetric state on $D^{\otimes_{\max} \infty}$ as a barycentric Bochner integral against a unique
regular Borel probability measure on the weak-$*$ compact state space $K(D)$ (with unconditional
uniqueness among all Borel probability measures whenever $D$ is norm-separable).

## Main declarations
* `CStarAlgebra.symmetricStateSpace`, `CStarAlgebra.mem_symmetricStateSpace_iff`,
  `CStarAlgebra.isClosed_symmetricStateSpace`, `CStarAlgebra.isCompact_symmetricStateSpace`,
  `CStarAlgebra.convex_symmetricStateSpace`,
  `CStarAlgebra.closure_convexHull_extremePoints_symmetricStateSpace`,
  `CStarAlgebra.productState_mem_symmetricStateSpace`, `CStarAlgebra.symmetricStateSpace_nonempty`:
  weak-$*$ compact convex geometry of $K_{\mathrm{sym}}(D^{\otimes_{\max} \infty})$.
* `CStarAlgebra.eq_productState_of_mem_extremePoints_symmetricStateSpace`,
  `CStarAlgebra.extremePoints_symmetricStateSpace_subset`,
  `CStarAlgebra.nonneg_of_isSymmetricState_of_forall_productState`,
  `CStarAlgebra.map_nonneg_of_isSymmetricState_of_forall_productState`,
  `CStarAlgebra.norm_apply_le_norm_productStateEvalContinuousMap`: Størmer's tail-compression
  factorization of extreme symmetric states and Krein–Milman positivity and norm inequalities.
* `CStarAlgebra.deFinettiMeasure`, `CStarAlgebra.instRegularDeFinettiMeasure`,
  `CStarAlgebra.instIsProbabilityMeasureDeFinettiMeasure`, `CStarAlgebra.integral_deFinettiMeasure`,
  `CStarAlgebra.eq_deFinettiMeasure_of_regular`,
  `CStarAlgebra.exists_unique_regular_deFinetti_measure`: general maximal-tensor quantum de Finetti
  theorem via Riesz–Markov–Kakutani representation on $K(D)$.
* `CStarAlgebra.metrizableSpace_stateSpace`, `CStarAlgebra.secondCountableTopology_stateSpace`,
  `CStarAlgebra.regular_of_isFiniteMeasure_stateSpace`, `CStarAlgebra.eq_deFinettiMeasure`,
  `CStarAlgebra.exists_unique_deFinetti_measure`, `CStarAlgebra.deFinetti_includeFinitePow`,
  `CStarAlgebra.ae_productState_eq_zero_of_deFinetti`: metrizability and second countability of
  $K(D)$ for separable $D$, unconditional uniqueness, finite-level restrictions, and a.e. vanishing.
* `CStarAlgebra.deFinettiMeasure_productState`, `CStarAlgebra.deFinetti_productState`,
  `CStarAlgebra.productState_mem_extremePoints_symmetricStateSpace`,
  `CStarAlgebra.extremePoints_symmetricStateSpace_eq`,
  `CStarAlgebra.isSymmetricState_of_forall_eq_integral_productState`,
  `CStarAlgebra.exists_state_not_in_deFinetti`,
  `CStarAlgebra.exists_state_not_mem_symmetricStateSpace_finTwo`: Dirac characterization of product
  states, exact equality $\mathrm{ext}\, K_{\mathrm{sym}}(D^{\otimes_{\max} \infty}) =
  \{\Pi_\sigma^\infty : \sigma \in K(D)\}$, and non-symmetric sharpness witnesses.

## References

* Laurens T. Ligthart, David Gross, *The inflation hierarchy and the polarization hierarchy are
  complete for the quantum bilocal scenario*, arXiv:2212.11299 (2022) (source licensed under CC
  BY 4.0).
-/

public section
noncomputable section
open Set Filter WeakDual TopologicalSpace MeasureTheory
open scoped ComplexOrder Topology CompactlySupported NNReal ENNReal

universe u

namespace CStarAlgebra

/-- Weak-$*$ compactness of `TauCeti.stateSpace D` as a scoped `CompactSpace` instance. -/
scoped instance instCompactSpaceStateSpace (D : Type u) [CStarAlgebra D]
    [PartialOrder D] [StarOrderedRing D] : CompactSpace (TauCeti.stateSpace D) :=
  isCompact_iff_compactSpace.mp TauCeti.isCompact_stateSpace

/-! ### 1. Geometry of the Symmetric State Space -/

section SymmetricStateSpace
/-- The weak-$*$ compact convex set $K_{\mathrm{sym}}(D^{\otimes_{\max} \infty})$ of
permutation-symmetric states on `MaxTensorInf D`. -/
def symmetricStateSpace (D : Type u) [CStarAlgebra D] : Set (WeakDual ℂ (MaxTensorInf D)) :=
  TauCeti.stateSpace (MaxTensorInf D) ∩ {ρ | IsSymmetricState ρ}

/-- Definitional formula for `symmetricStateSpace`. -/
theorem symmetricStateSpace_def (D : Type u) [CStarAlgebra D] :
    symmetricStateSpace D = TauCeti.stateSpace (MaxTensorInf D) ∩ {ρ | IsSymmetricState ρ} := by rfl

@[simp, grind =] theorem mem_symmetricStateSpace_iff {D : Type u} [CStarAlgebra D]
    {ρ : WeakDual ℂ (MaxTensorInf D)} :
    ρ ∈ symmetricStateSpace D ↔ ρ ∈ TauCeti.stateSpace (MaxTensorInf D) ∧ IsSymmetricState ρ := by
  rfl

/-- `symmetricStateSpace D` is weak-$*$ closed in `WeakDual ℂ (MaxTensorInf D)`. -/
theorem isClosed_symmetricStateSpace {D : Type u} [CStarAlgebra D] :
    IsClosed (symmetricStateSpace D) :=
  TauCeti.isClosed_stateSpace.inter isClosed_setOf_isSymmetricState

/-- `symmetricStateSpace D` is weak-$*$ compact in `WeakDual ℂ (MaxTensorInf D)`. -/
theorem isCompact_symmetricStateSpace {D : Type u} [CStarAlgebra D] :
    IsCompact (symmetricStateSpace D) := isCompact_stateSpace_inter_isSymmetricState

/-- `symmetricStateSpace D` is convex over `ℝ`. -/
theorem convex_symmetricStateSpace {D : Type u} [CStarAlgebra D] :
    Convex ℝ (symmetricStateSpace D) := convex_stateSpace_inter_isSymmetricState

/-- Krein–Milman theorem for `symmetricStateSpace D`: it equals the weak-$*$ closed convex hull of
its extreme points. -/
theorem closure_convexHull_extremePoints_symmetricStateSpace {D : Type u} [CStarAlgebra D] :
    closure (convexHull ℝ (extremePoints ℝ (symmetricStateSpace D))) = symmetricStateSpace D :=
  closure_convexHull_extremePoints isCompact_symmetricStateSpace convex_symmetricStateSpace

/-- Every infinite symmetric product state $\Pi_\sigma^\infty$ belongs to
`symmetricStateSpace D`. -/
theorem productState_mem_symmetricStateSpace {D : Type u} [CStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] (σ : WeakDual ℂ D) (hσ : σ ∈ TauCeti.stateSpace D) :
    productState ℕ σ hσ ∈ symmetricStateSpace D :=
  ⟨productState_mem_stateSpace σ hσ, isSymmetricState_productState σ hσ⟩

/-- For any nontrivial unital $C^*$-algebra `D`, `symmetricStateSpace D` is nonempty. -/
theorem symmetricStateSpace_nonempty (D : Type u) [CStarAlgebra D] [Nontrivial D] :
    (symmetricStateSpace D).Nonempty := by
  let _ : PartialOrder D := CStarAlgebra.spectralOrder D
  let _ : StarOrderedRing D := CStarAlgebra.spectralOrderedRing D
  obtain ⟨σ, hσ⟩ := TauCeti.stateSpace_nonempty (A := D)
  exact ⟨productState ℕ σ hσ, productState_mem_symmetricStateSpace σ hσ⟩
end SymmetricStateSpace

/-! ### 2. Størmer's Tail-Compression Factorization and Krein–Milman Bounds -/

section StormerAndKreinMilman
variable {D : Type u} [CStarAlgebra D]
private lemma commute_includeCopy_prodIncludeCopy {m : ℕ} {t : Finset ℕ} (hmt : m ∉ t) (u : D)
    (q : ℕ → D) : Commute (includeCopy m u) (prodIncludeCopy t q) := by
  rw [prodIncludeCopy_def]
  exact Finset.noncommProd_commute t (fun j ↦ includeCopy j (q j)) _ _ fun j hj ↦
    commute_includeCopy (by rintro rfl; exact hmt hj) u (q j)

private lemma reindexEquiv_swap_prodIncludeCopy_eq {m₁ m₂ : ℕ} {t : Finset ℕ} (hm₁ : m₁ ∉ t)
    (hm₂ : m₂ ∉ t) (q : ℕ → D) :
    reindexEquiv (Equiv.swap m₁ m₂) (prodIncludeCopy t q) = prodIncludeCopy t q := by
  classical
  let π := Equiv.swap m₁ m₂
  have hq : q = (q ∘ π.symm) ∘ π.toEmbedding := by ext k; simp
  conv_lhs => rw [hq, reindexEquiv_apply, reindexHom_prodIncludeCopy]
  refine prodIncludeCopy_congr ?_ fun j hj ↦ ?_
  · ext j; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨fun ⟨i, hi, heq⟩ ↦ ?_, fun hj ↦ ⟨j, hj, Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ hm₁ (h ▸ hj)) (fun h ↦ hm₂ (h ▸ hj))⟩⟩
    have hi_eq : π i = i :=
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ hm₁ (h ▸ hi)) (fun h ↦ hm₂ (h ▸ hi))
    rwa [← heq, hi_eq]
  · simp only [Function.comp_apply, π, Equiv.symm_swap]
    exact congrArg q (Equiv.swap_apply_of_ne_of_ne (x := j) (a := m₁) (b := m₂)
      (fun h ↦ hm₁ (h ▸ hj)) (fun h ↦ hm₂ (h ▸ hj)))

private lemma exists_clm_tendsto_of_eventuallyConst (F : ℕ → MaxTensorInf D →L[ℂ] ℂ)
    (hnorm : ∀ k w, ‖F k w‖ ≤ ‖w‖)
    (hconst : ∀ (t : Finset ℕ) (q : ℕ → D), ∃ K, ∀ k ≥ K,
      F k (prodIncludeCopy t q) = F K (prodIncludeCopy t q)) :
    ∃ L : MaxTensorInf D →L[ℂ] ℂ, ∀ w : MaxTensorInf D,
      Tendsto (fun k ↦ F k w) atTop (𝓝 (L w)) := by
  let S := Submodule.span ℂ
    {w : MaxTensorInf D | ∃ (t : Finset ℕ) (q : ℕ → D), w = prodIncludeCopy t q}
  have hcauchy_S : ∀ w ∈ S, CauchySeq (fun k ↦ F k w) := fun w hw ↦ by
    refine Submodule.span_induction ?_ (by simpa using cauchySeq_const (0 : ℂ))
      (fun x y _ _ hx hy ↦ ((hx.tendsto_limUnder.add hy.tendsto_limUnder).congr
        fun k ↦ ((F k).map_add x y).symm).cauchySeq)
      (fun c x _ hx ↦ ((hx.tendsto_limUnder.const_smul c).congr
        fun k ↦ ((F k).map_smul c x).symm).cauchySeq) hw
    rintro _ ⟨t, q, rfl⟩; obtain ⟨K, hK⟩ := hconst t q
    exact (tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨K, hK⟩)).cauchySeq
  have hcauchy (w : MaxTensorInf D) : CauchySeq (fun k ↦ F k w) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨w₀, hw₀S, hw₀⟩ := Metric.mem_closure_iff.mp
      (dense_span_prodIncludeCopy w) (ε / 3) (by positivity)
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp (hcauchy_S w₀ hw₀S) (ε / 3) (by positivity)
    refine ⟨K, fun m hm n hn ↦ ?_⟩
    have hm' : dist (F m w) (F m w₀) < ε / 3 := by
      rw [dist_eq_norm, ← map_sub]
      exact (hnorm m (w - w₀)).trans_lt (by simpa [dist_eq_norm] using hw₀)
    have hn' : dist (F n w₀) (F n w) < ε / 3 := by
      rw [dist_comm, dist_eq_norm, ← map_sub]
      exact (hnorm n (w - w₀)).trans_lt (by simpa [dist_eq_norm] using hw₀)
    linarith [dist_triangle4 (F m w) (F m w₀) (F n w₀) (F n w), hK m hm n hn]
  have htend (w : MaxTensorInf D) := (hcauchy w).tendsto_limUnder
  let L_lin : MaxTensorInf D →ₗ[ℂ] ℂ :=
    { toFun w := limUnder atTop (fun k ↦ F k w)
      map_add' x y := tendsto_nhds_unique (by simpa using htend (x + y)) ((htend x).add (htend y))
      map_smul' c x := tendsto_nhds_unique (by simpa using htend (c • x)) ((htend x).const_smul c) }
  refine ⟨L_lin.mkContinuous 1 fun w ↦ ?_, htend⟩
  rw [one_mul]; exact le_of_tendsto (htend w).norm (Eventually.of_forall fun k ↦ hnorm k w)

private def tailConjCLM (ω : WeakDual ℂ (MaxTensorInf D)) (N : ℕ) (u : D) (k : ℕ) :
    MaxTensorInf D →L[ℂ] ℂ :=
  (toStrongDual ω).comp
    (((ContinuousLinearMap.mul ℂ (MaxTensorInf D)).flip (includeCopy (N + k) u)).comp
      (ContinuousLinearMap.mul ℂ (MaxTensorInf D) (includeCopy (N + k) u)))

private lemma tailConjCLM_apply (ω : WeakDual ℂ (MaxTensorInf D)) (N : ℕ) (u : D) (k : ℕ)
    (w : MaxTensorInf D) :
    tailConjCLM ω N u k w = ω (includeCopy (N + k) u * w * includeCopy (N + k) u) := by rfl

variable [PartialOrder D] [StarOrderedRing D]
private lemma norm_sqrt_le_one_of_le_one {b : D} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ‖CFC.sqrt b‖ ≤ 1 := by
  have hb_sa : IsSelfAdjoint b := IsSelfAdjoint.of_nonneg hb0
  have h1_norm : ‖(1 : D)‖ ≤ 1 := by
    by_cases h : Nontrivial D
    · simp
    · rw [not_nontrivial_iff_subsingleton] at h; simp [Subsingleton.elim (1 : D) 0]
  have hnorm_b : ‖b‖ ≤ 1 :=
    (IsSelfAdjoint.norm_le_max_of_le_of_le hb0 hb1 hb_sa).trans (by simpa using h1_norm)
  have hsq_sa : IsSelfAdjoint (CFC.sqrt b) := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg b)
  have hmul : ‖CFC.sqrt b‖ * ‖CFC.sqrt b‖ ≤ 1 := by
    calc ‖CFC.sqrt b‖ * ‖CFC.sqrt b‖
        = ‖star (CFC.sqrt b) * CFC.sqrt b‖ := (CStarRing.norm_star_mul_self (x := CFC.sqrt b)).symm
      _ = ‖b‖ := by rw [hsq_sa.star_eq, CFC.sqrt_mul_sqrt_self b hb0]
      _ ≤ 1 := hnorm_b
  nlinarith [norm_nonneg (CFC.sqrt b)]

private lemma exists_tailCompression {ω : WeakDual ℂ (MaxTensorInf D)}
    (hω_st : ω ∈ TauCeti.stateSpace (MaxTensorInf D)) (hω_sym : IsSymmetricState ω)
    (N : ℕ) {b : D} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∃ L : MaxTensorInf D →L[ℂ] ℂ,
      (∀ w, Tendsto (fun k ↦ tailConjCLM ω N (CFC.sqrt b) k w) atTop (𝓝 (L w))) ∧
      (∀ w, 0 ≤ w → 0 ≤ L w) ∧ IsSymmetricState (StrongDual.toWeakDual L) ∧
      L 1 = ω (includeCopy 0 b) := by
  let u := CFC.sqrt b
  have hu_sa : star u = u := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg b)).star_eq
  have hu_sq : u * u = b := CFC.sqrt_mul_sqrt_self b hb0
  have hu_norm : ‖u‖ ≤ 1 := norm_sqrt_le_one_of_le_one hb0 hb1
  let Φ := tailConjCLM ω N u
  have hΦ_norm (k : ℕ) (w : MaxTensorInf D) : ‖Φ k w‖ ≤ ‖w‖ := by
    have hc : ‖includeCopy (D := D) (N + k) u‖ ≤ 1 := (norm_includeCopy_le _ u).trans hu_norm
    rw [show Φ k w = tailConjCLM ω N u k w from rfl, tailConjCLM_apply]
    refine (TauCeti.norm_apply_le_of_mem_stateSpace hω_st _).trans ?_
    calc ‖includeCopy (N + k) u * w * includeCopy (N + k) u‖
        ≤ ‖includeCopy (N + k) u‖ * ‖w‖ * ‖includeCopy (N + k) u‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖w‖ * 1 := by gcongr
      _ = ‖w‖ := by ring
  have hcomm (t : Finset ℕ) (q : ℕ → D) {k : ℕ} (hk : t.sup id < N + k) :
      Φ k (prodIncludeCopy t q) = ω (prodIncludeCopy t q * includeCopy (N + k) b) := by
    have hnot : N + k ∉ t := fun hm ↦ (Finset.le_sup (f := id) hm).not_gt hk
    rw [show Φ k _ = tailConjCLM ω N u k _ from rfl, tailConjCLM_apply,
      (commute_includeCopy_prodIncludeCopy hnot u q).eq, mul_assoc, ← map_mul, hu_sq]
  obtain ⟨L, hL⟩ := exists_clm_tendsto_of_eventuallyConst Φ hΦ_norm fun t q ↦
    ⟨t.sup id + 1, fun k hk ↦ by
      have hk' : t.sup id < N + k := by omega
      have hK' : t.sup id < N + (t.sup id + 1) := by omega
      rw [hcomm t q hk', hcomm t q hK']
      have hnot₁ : N + k ∉ t := fun hm ↦ (Finset.le_sup (f := id) hm).not_gt hk'
      have hnot₂ : N + (t.sup id + 1) ∉ t := fun hm ↦ (Finset.le_sup (f := id) hm).not_gt hK'
      let π := Equiv.swap (N + k) (N + (t.sup id + 1))
      have hre : reindexEquiv π (prodIncludeCopy t q * includeCopy (N + k) b) =
          prodIncludeCopy t q * includeCopy (N + (t.sup id + 1)) b := by
        rw [map_mul, reindexEquiv_swap_prodIncludeCopy_eq hnot₁ hnot₂, reindexEquiv_includeCopy,
          Equiv.swap_apply_left]
      rw [← hre, isSymmetricState_iff.mp hω_sym π]⟩
  have hclosed_pos : IsClosed {z : ℂ | 0 ≤ z} := by
    rw [show {z : ℂ | 0 ≤ z} = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | 0 = z.im} by
      ext z; exact Complex.nonneg_iff]
    exact (isClosed_Ici.preimage Complex.continuous_re).inter
      (isClosed_eq continuous_const Complex.continuous_im)
  refine ⟨L, hL, fun w hw ↦ ?_, isSymmetricState_iff_forall_permAut.mpr fun M π x ↦ ?_, ?_⟩
  · refine hclosed_pos.mem_of_tendsto (hL w) (Eventually.of_forall fun k ↦ ?_)
    have hc_star : star (includeCopy (D := D) (N + k) u) = includeCopy (N + k) u := by
      rw [← map_star, hu_sa]
    have hpos := star_left_conjugate_nonneg hw (includeCopy (D := D) (N + k) u)
    rw [hc_star] at hpos
    rw [show Φ k w = tailConjCLM ω N u k w from rfl, tailConjCLM_apply]
    exact TauCeti.map_nonneg_of_mem_stateSpace hω_st hpos
  · have hev : ∀ k ≥ M, Φ k (includeFinitePow M (permAut π x)) = Φ k (includeFinitePow M x) := by
      intro k hk
      have hfix : finPermExtend M π (N + k) = N + k := finPermExtend_of_le M π (by omega)
      have hc_fix : reindexEquiv (finPermExtend M π) (includeCopy (D := D) (N + k) u) =
          includeCopy (N + k) u := by rw [reindexEquiv_includeCopy, hfix]
      rw [show Φ k _ = tailConjCLM ω N u k _ from rfl, tailConjCLM_apply,
        show Φ k _ = tailConjCLM ω N u k _ from rfl, tailConjCLM_apply]
      conv_lhs =>
        rw [← reindexEquiv_finPermExtend_includeFinitePow, ← hc_fix, ← map_mul, ← map_mul]
      exact isSymmetricState_iff.mp hω_sym (finPermExtend M π) _
    exact tendsto_nhds_unique (hL _)
      ((hL _).congr' (eventually_atTop.mpr ⟨M, fun k hk ↦ (hev k hk).symm⟩))
  · have hc1 (k : ℕ) : Φ k 1 = ω (includeCopy 0 b) := by
      rw [show Φ k 1 = tailConjCLM ω N u k 1 from rfl, tailConjCLM_apply, mul_one, ← map_mul, hu_sq]
      have hsw : reindexEquiv (Equiv.swap 0 (N + k)) (includeCopy (D := D) 0 b) =
          includeCopy (N + k) b := by simp [reindexEquiv_includeCopy]
      rw [← hsw, isSymmetricState_iff.mp hω_sym (Equiv.swap 0 (N + k))]
    exact tendsto_nhds_unique (hL 1) (by simp [hc1])

private lemma stormer_factor_bounded_pos {ω : WeakDual ℂ (MaxTensorInf D)}
    (hω : ω ∈ extremePoints ℝ (symmetricStateSpace D))
    {i₀ : ℕ} {s' : Finset ℕ} (hi₀ : i₀ ∉ s') (a : ℕ → D) {b : D}
    (hb_lo : (1 / 4 : ℝ) • (1 : D) ≤ b) (hb_hi : b ≤ (3 / 4 : ℝ) • (1 : D)) :
    ω (includeCopy i₀ b * prodIncludeCopy s' a) =
      ω (includeCopy 0 b) * ω (prodIncludeCopy s' a) := by
  rcases mem_symmetricStateSpace_iff.mp (extremePoints_subset hω) with ⟨hω_st, hω_sym⟩
  have h1_lo : (0 : D) ≤ (1 / 4 : ℝ) • (1 : D) := smul_nonneg (by positivity) zero_le_one
  have h1_hi : (3 / 4 : ℝ) • (1 : D) ≤ 1 := by
    have heq : (1 : D) - (3 / 4 : ℝ) • (1 : D) = (1 / 4 : ℝ) • (1 : D) := by
      conv_lhs => enter [1]; rw [← one_smul ℝ (1 : D)]
      rw [← sub_smul]; norm_num
    exact sub_nonneg.mp (heq ▸ h1_lo)
  have hb0 : 0 ≤ b := h1_lo.trans hb_lo
  have hb1 : b ≤ 1 := hb_hi.trans h1_hi
  let N : ℕ := max i₀ (s'.sup id) + 1
  have hs'N : ∀ j ∈ s', j < N := fun j hj ↦
    Nat.lt_succ_of_le ((Finset.le_sup (f := id) hj).trans (le_max_right _ _))
  obtain ⟨L₁, hL₁, hL₁_pos, hL₁_sym, hL₁_one⟩ := exists_tailCompression hω_st hω_sym N hb0 hb1
  obtain ⟨L₂, hL₂, hL₂_pos, hL₂_sym, _⟩ :=
    exists_tailCompression hω_st hω_sym N (sub_nonneg.mpr hb1) (sub_le_self 1 hb0)
  let φ₁ : WeakDual ℂ (MaxTensorInf D) := StrongDual.toWeakDual L₁
  let φ₂ : WeakDual ℂ (MaxTensorInf D) := StrongDual.toWeakDual L₂
  have hsum : φ₁ + φ₂ = ω := by
    have hclm : L₁ + L₂ = toStrongDual ω := by
      refine ContinuousLinearMap.ext fun w ↦ ?_
      have hcl : IsClosed {y : MaxTensorInf D | (L₁ + L₂) y = toStrongDual ω y} :=
        isClosed_eq (L₁ + L₂).continuous (toStrongDual ω).continuous
      let E := LinearMap.eqLocus (L₁ + L₂).toLinearMap (toStrongDual ω).toLinearMap
      refine closure_minimal (Submodule.span_le (p := E).mpr ?_) hcl (dense_span_prodIncludeCopy w)
      rintro _ ⟨t, q, rfl⟩; let K := t.sup id + 1
      have hev : ∀ k ≥ K, tailConjCLM ω N (CFC.sqrt b) k (prodIncludeCopy t q) +
          tailConjCLM ω N (CFC.sqrt (1 - b)) k (prodIncludeCopy t q) =
          ω (prodIncludeCopy t q) := fun k hk ↦ by
        have hlt : t.sup id < N + k := by omega
        have hnot : N + k ∉ t := fun hm ↦ (Finset.le_sup (f := id) hm).not_gt hlt
        rw [tailConjCLM_apply, tailConjCLM_apply,
          (commute_includeCopy_prodIncludeCopy hnot (CFC.sqrt b) q).eq, mul_assoc, ← map_mul,
          CFC.sqrt_mul_sqrt_self b hb0,
          (commute_includeCopy_prodIncludeCopy hnot (CFC.sqrt (1 - b)) q).eq, mul_assoc, ← map_mul,
          CFC.sqrt_mul_sqrt_self (1 - b) (sub_nonneg.mpr hb1),
          show ω (prodIncludeCopy t q * includeCopy (N + k) b) +
            ω (prodIncludeCopy t q * includeCopy (N + k) (1 - b)) =
            ω (prodIncludeCopy t q * includeCopy (N + k) b +
              prodIncludeCopy t q * includeCopy (N + k) (1 - b)) from
            ((toStrongDual ω).map_add _ _).symm,
          ← mul_add, ← map_add (includeCopy (N + k)), add_sub_cancel, map_one, mul_one]
      exact tendsto_nhds_unique ((hL₁ _).add (hL₂ _))
        (tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨K, hev⟩))
    exact DFunLike.ext _ _ fun w ↦ DFunLike.congr_fun hclm w
  let σ : WeakDual ℂ D := TauCeti.pullbackFunctional D (includeCopy (0 : ℕ)) ω
  have hσ : σ ∈ TauCeti.stateSpace D :=
    TauCeti.mapsTo_pullbackFunctional_stateSpace (includeCopy (0 : ℕ)) hω_st
  have hσ_rsmul (c : ℝ) : σ (c • (1 : D)) = (c : ℂ) := by
    rw [show σ (c • (1 : D)) = c • σ 1 from ((toStrongDual σ).restrictScalars ℝ).map_smul c 1,
      TauCeti.map_one_of_mem_stateSpace hσ, Complex.real_smul, mul_one]
  have hσ_lo : 0 ≤ σ b - (1 / 4 : ℂ) := by
    have h := TauCeti.map_nonneg_of_mem_stateSpace hσ (sub_nonneg.mpr hb_lo)
    rw [show σ (b - (1 / 4 : ℝ) • 1) = σ b - σ ((1 / 4 : ℝ) • 1) from
      (toStrongDual σ).map_sub _ _, hσ_rsmul] at h
    push_cast at h; exact h
  have hσ_hi : 0 ≤ (3 / 4 : ℂ) - σ b := by
    have h := TauCeti.map_nonneg_of_mem_stateSpace hσ (sub_nonneg.mpr hb_hi)
    rw [show σ ((3 / 4 : ℝ) • 1 - b) = σ ((3 / 4 : ℝ) • 1) - σ b from
      (toStrongDual σ).map_sub _ _, hσ_rsmul] at h
    push_cast at h; exact h
  have hσ_pos : 0 ≤ σ b := TauCeti.map_nonneg_of_mem_stateSpace hσ hb0
  let t : ℝ := (σ b).re
  have hσb_eq : σ b = (t : ℂ) := by apply Complex.ext <;> simp [t, (Complex.nonneg_iff.mp hσ_pos).2]
  have ht_lo : 1 / 4 ≤ t := by have h := (Complex.nonneg_iff.mp hσ_lo).1; norm_num at h; linarith
  have ht_hi : t ≤ 3 / 4 := by have h := (Complex.nonneg_iff.mp hσ_hi).1; norm_num at h; linarith
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < 1 - t := by linarith
  have hφ₁_one : φ₁ 1 = (t : ℂ) := by
    change L₁ 1 = (t : ℂ)
    rw [hL₁_one, ← TauCeti.pullbackFunctional_apply (includeCopy (0 : ℕ)) ω b, hσb_eq]
  have hφ₂_one : φ₂ 1 = ((1 - t : ℝ) : ℂ) := by
    have h1 : φ₁ 1 + φ₂ 1 = ω 1 := congrArg (· 1) hsum
    rw [TauCeti.map_one_of_mem_stateSpace hω_st, hφ₁_one] at h1
    push_cast; exact eq_sub_of_add_eq' h1
  have hmem_scale {φ : WeakDual ℂ (MaxTensorInf D)} {s : ℝ} (hs : 0 < s)
      (hpos : ∀ w, 0 ≤ w → 0 ≤ φ w) (hsym : IsSymmetricState φ) (hone : φ 1 = (s : ℂ)) :
      s⁻¹ • φ ∈ symmetricStateSpace D := by
    refine ⟨TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun w hw ↦ ?_, ?_⟩,
      isSymmetricState_iff.mpr fun π w ↦ ?_⟩
    · change 0 ≤ (s⁻¹ : ℝ) • φ w; rw [Complex.real_smul]
      exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr hs.le)) (hpos w hw)
    · change (s⁻¹ : ℝ) • φ 1 = 1; rw [hone, Complex.real_smul]; norm_cast
      exact inv_mul_cancel₀ hs.ne'
    · change (s⁻¹ : ℝ) • φ (reindexEquiv π w) = (s⁻¹ : ℝ) • φ w; rw [isSymmetricState_iff.mp hsym]
  have hω₁_eq : t⁻¹ • φ₁ = ω := hω.2 (hmem_scale (φ := φ₁) ht0 hL₁_pos hL₁_sym hφ₁_one)
    (hmem_scale (φ := φ₂) ht1 hL₂_pos hL₂_sym hφ₂_one) ⟨t, 1 - t, ht0, ht1, by ring, by
      simp only [smul_smul, mul_inv_cancel₀ ht0.ne', mul_inv_cancel₀ ht1.ne', one_smul, hsum]⟩
  have hφ₁_rhs : φ₁ (prodIncludeCopy s' a) = ω (includeCopy 0 b) * ω (prodIncludeCopy s' a) := by
    have hval : t⁻¹ • φ₁ (prodIncludeCopy s' a) = ω (prodIncludeCopy s' a) :=
      congrArg (· (prodIncludeCopy s' a)) hω₁_eq
    calc φ₁ (prodIncludeCopy s' a)
        = t • (t⁻¹ • φ₁ (prodIncludeCopy s' a)) := by
          rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
      _ = σ b * ω (prodIncludeCopy s' a) := by rw [hval, Complex.real_smul, hσb_eq]
      _ = ω (includeCopy 0 b) * ω (prodIncludeCopy s' a) := by rw [TauCeti.pullbackFunctional_apply]
  have hΦ_z (k : ℕ) : tailConjCLM ω N (CFC.sqrt b) k (prodIncludeCopy s' a) =
      ω (includeCopy i₀ b * prodIncludeCopy s' a) := by
    have hnot_Nk : N + k ∉ s' := fun hm ↦ (hs'N _ hm).not_ge (Nat.le_add_right N k)
    rw [tailConjCLM_apply, (commute_includeCopy_prodIncludeCopy hnot_Nk (CFC.sqrt b) a).eq,
      mul_assoc, ← map_mul, CFC.sqrt_mul_sqrt_self b hb0,
      ← (commute_includeCopy_prodIncludeCopy hnot_Nk b a).eq]
    have hre : reindexEquiv (Equiv.swap i₀ (N + k)) (includeCopy i₀ b * prodIncludeCopy s' a) =
        includeCopy (N + k) b * prodIncludeCopy s' a := by
      rw [map_mul, reindexEquiv_includeCopy, Equiv.swap_apply_left,
        reindexEquiv_swap_prodIncludeCopy_eq hi₀ hnot_Nk]
    rw [← hre, isSymmetricState_iff.mp hω_sym]
  exact (tendsto_nhds_unique (hL₁ (prodIncludeCopy s' a)) (by simp [hΦ_z])).symm.trans hφ₁_rhs

/-- **Størmer's Extreme-Point Factorization**: every extreme point `ω` of `symmetricStateSpace D`
equals the infinite symmetric product state `productState ℕ σ hσ` of its single-site restriction
`σ = TauCeti.pullbackFunctional D (includeCopy 0) ω`. -/
theorem eq_productState_of_mem_extremePoints_symmetricStateSpace {ω : WeakDual ℂ (MaxTensorInf D)}
    (hω : ω ∈ extremePoints ℝ (symmetricStateSpace D)) :
    ∃ hσ : TauCeti.pullbackFunctional D (includeCopy (0 : ℕ)) ω ∈ TauCeti.stateSpace D,
      ω = productState ℕ (TauCeti.pullbackFunctional D (includeCopy (0 : ℕ)) ω) hσ := by
  rcases mem_symmetricStateSpace_iff.mp (extremePoints_subset hω) with ⟨hω_st, _⟩
  let σ : WeakDual ℂ D := TauCeti.pullbackFunctional D (includeCopy (0 : ℕ)) ω
  have hσ : σ ∈ TauCeti.stateSpace D :=
    TauCeti.mapsTo_pullbackFunctional_stateSpace (includeCopy (0 : ℕ)) hω_st
  refine ⟨hσ, eq_productState_of_forall_prodIncludeCopy σ hσ fun s a ↦ ?_⟩
  induction s using Finset.cons_induction with
  | empty =>
    rw [prodIncludeCopy_empty, Finset.prod_empty]; exact TauCeti.map_one_of_mem_stateSpace hω_st
  | cons i₀ s' hi₀ ih =>
    rw [prodIncludeCopy_cons, Finset.prod_cons, ← ih]
    let z := prodIncludeCopy s' a
    let F : D →ₗ[ℂ] ℂ :=
      ((toStrongDual ω).toLinearMap.comp
        ((LinearMap.mulRight ℂ z).comp (includeCopy (D := D) i₀).toLinearMap)) -
        (LinearMap.mulRight ℂ (ω z)).comp (toStrongDual σ).toLinearMap
    have hF_zero_iff (d : D) : F d = 0 ↔ ω (includeCopy i₀ d * z) = σ d * ω z := sub_eq_zero
    have hF_one : F 1 = 0 := (hF_zero_iff 1).mpr (by
      rw [map_one, one_mul, TauCeti.map_one_of_mem_stateSpace hσ, one_mul])
    have hF_sa {d : D} (hd : IsSelfAdjoint d) : F d = 0 := by
      let r : ℝ := 1 / (4 * (‖d‖ + 1))
      have hr_pos : 0 < r := by positivity
      have hr_bound : r * ‖d‖ ≤ 1 / 4 := by
        dsimp [r]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [norm_nonneg d]
      let b : D := (1 / 2 : ℝ) • (1 : D) + r • d
      have hdiff : (r * ‖d‖) • (1 : D) ≤ (1 / 4 : ℝ) • (1 : D) := by
        have h := smul_nonneg (sub_nonneg.mpr hr_bound) (zero_le_one' D)
        rwa [sub_smul, sub_nonneg] at h
      have hb_lo : (1 / 4 : ℝ) • (1 : D) ≤ b := by
        have h1 : -(‖d‖ • (1 : D)) ≤ d := by
          simpa [Algebra.algebraMap_eq_smul_one] using IsSelfAdjoint.neg_algebraMap_norm_le_self d
        have h2 : -((r * ‖d‖) • (1 : D)) ≤ r • d := by
          simpa [smul_neg, mul_smul] using smul_le_smul_of_nonneg_left h1 hr_pos.le
        have h3 := add_le_add_right ((neg_le_neg hdiff).trans h2) ((1 / 2 : ℝ) • (1 : D))
        have heq : (1 / 2 : ℝ) • (1 : D) + -((1 / 4 : ℝ) • (1 : D)) = (1 / 4 : ℝ) • (1 : D) := by
          rw [← sub_eq_add_neg, ← sub_smul]; norm_num
        exact heq ▸ h3
      have hb_hi : b ≤ (3 / 4 : ℝ) • (1 : D) := by
        have h1 : d ≤ ‖d‖ • (1 : D) := by
          simpa [Algebra.algebraMap_eq_smul_one] using IsSelfAdjoint.le_algebraMap_norm_self d
        have h2 : r • d ≤ (r * ‖d‖) • (1 : D) := by
          simpa [mul_smul] using smul_le_smul_of_nonneg_left h1 hr_pos.le
        have h3 := add_le_add_right (h2.trans hdiff) ((1 / 2 : ℝ) • (1 : D))
        have heq : (1 / 2 : ℝ) • (1 : D) + (1 / 4 : ℝ) • (1 : D) = (3 / 4 : ℝ) • (1 : D) := by
          rw [← add_smul]; norm_num
        exact heq ▸ h3
      have hFb : F b = 0 := (hF_zero_iff b).mpr (by
        rw [TauCeti.pullbackFunctional_apply]
        exact stormer_factor_bounded_pos hω hi₀ a hb_lo hb_hi)
      have hFb_lin : (F.restrictScalars ℝ) b = (1 / 2 : ℝ) • F 1 + r • F d := by simp [b]
      change F b = _ at hFb_lin
      rw [hFb, hF_one, smul_zero, zero_add, Complex.real_smul] at hFb_lin
      exact (mul_eq_zero.mp hFb_lin.symm).resolve_left (Complex.ofReal_ne_zero.mpr hr_pos.ne')
    refine (hF_zero_iff (a i₀)).mp ?_
    let d := a i₀; let d₁ : D := d + star d; let d₂ : D := Complex.I • (d - star d)
    have hd₁ : IsSelfAdjoint d₁ := by simp [IsSelfAdjoint, d₁, add_comm]
    have hd₂ : IsSelfAdjoint d₂ := by
      rw [IsSelfAdjoint, star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I,
        neg_smul, ← smul_neg, neg_sub]
    have h2d : (2 : ℂ) • d = d₁ + (-Complex.I) • d₂ := by
      simp only [d₁, d₂, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; abel
    have hF2 : F ((2 : ℂ) • d) = 0 := by
      rw [h2d, map_add, map_smul, hF_sa hd₁, hF_sa hd₂, smul_zero, add_zero]
    rw [map_smul, smul_eq_mul] at hF2; exact (mul_eq_zero.mp hF2).resolve_left two_ne_zero

/-- Inclusion of `extremePoints ℝ (symmetricStateSpace D)` into the family of infinite symmetric
product states `{productState ℕ σ hσ | σ ∈ TauCeti.stateSpace D}`. -/
theorem extremePoints_symmetricStateSpace_subset :
    extremePoints ℝ (symmetricStateSpace D) ⊆
      {productState ℕ σ hσ | (σ : WeakDual ℂ D) (hσ : σ ∈ TauCeti.stateSpace D)} := fun _ hω ↦
  let ⟨hσ, hω_eq⟩ := eq_productState_of_mem_extremePoints_symmetricStateSpace hω
  ⟨_, hσ, hω_eq.symm⟩

/-- **Krein–Milman Positivity Principle for Symmetric States (Real Part)**: if an element
`x : MaxTensorInf D` has nonnegative real part under every infinite symmetric product state
$\Pi_\sigma^\infty$, then `0 ≤ (ρ x).re` for every symmetric state `ρ ∈ symmetricStateSpace D`. -/
theorem nonneg_of_isSymmetricState_of_forall_productState {ρ : WeakDual ℂ (MaxTensorInf D)}
    (hρ : ρ ∈ symmetricStateSpace D) {x : MaxTensorInf D}
    (hx : ∀ (σ : WeakDual ℂ D) (hσ : σ ∈ TauCeti.stateSpace D), 0 ≤ (productState ℕ σ hσ x).re) :
    0 ≤ (ρ x).re := by
  let S : Set (WeakDual ℂ (MaxTensorInf D)) := {φ | 0 ≤ (φ x).re}
  have hS_closed : IsClosed S :=
    isClosed_Ici.preimage (Complex.continuous_re.comp (continuous_eval continuous_id x))
  have hS_conv : Convex ℝ S := fun φ₁ h₁ φ₂ h₂ a b ha hb _ ↦ by
    change 0 ≤ (a • φ₁ x + b • φ₂ x).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact add_nonneg (mul_nonneg ha h₁) (mul_nonneg hb h₂)
  have hext : extremePoints ℝ (symmetricStateSpace D) ⊆ S := by
    rintro _ hω; rcases extremePoints_symmetricStateSpace_subset hω with ⟨σ, hσ, rfl⟩; exact hx σ hσ
  have hhull : symmetricStateSpace D ⊆ S := by
    rw [← closure_convexHull_extremePoints_symmetricStateSpace]
    exact closure_minimal (convexHull_min hext hS_conv) hS_closed
  exact hhull hρ

/-- **Krein–Milman Positivity Principle for Symmetric States (`ComplexOrder`)**: if
`0 ≤ productState ℕ σ hσ x` for every `σ ∈ TauCeti.stateSpace D`, then `0 ≤ ρ x` for every
`ρ ∈ symmetricStateSpace D`. -/
theorem map_nonneg_of_isSymmetricState_of_forall_productState {ρ : WeakDual ℂ (MaxTensorInf D)}
    (hρ : ρ ∈ symmetricStateSpace D) {x : MaxTensorInf D}
    (hx : ∀ (σ : WeakDual ℂ D) (hσ : σ ∈ TauCeti.stateSpace D), 0 ≤ productState ℕ σ hσ x) :
    0 ≤ ρ x := by
  rw [Complex.nonneg_iff]
  refine ⟨nonneg_of_isSymmetricState_of_forall_productState hρ fun σ hσ ↦
    (Complex.nonneg_iff.mp (hx σ hσ)).1, ?_⟩
  have h1 := nonneg_of_isSymmetricState_of_forall_productState hρ (x := Complex.I • x) fun σ hσ ↦ by
    rw [show productState ℕ σ hσ (Complex.I • x) = Complex.I * productState ℕ σ hσ x from
      (toStrongDual (productState ℕ σ hσ)).map_smul Complex.I x]
    simp [(Complex.nonneg_iff.mp (hx σ hσ)).2.symm]
  have h2 := nonneg_of_isSymmetricState_of_forall_productState hρ (x := (-Complex.I) • x)
    fun σ hσ ↦ by
      rw [show productState ℕ σ hσ ((-Complex.I) • x) = (-Complex.I) * productState ℕ σ hσ x from
        (toStrongDual (productState ℕ σ hσ)).map_smul (-Complex.I) x]
      simp [(Complex.nonneg_iff.mp (hx σ hσ)).2.symm]
  rw [show ρ (Complex.I • x) = Complex.I * ρ x from (toStrongDual ρ).map_smul Complex.I x] at h1
  rw [show ρ ((-Complex.I) • x) = (-Complex.I) * ρ x from
    (toStrongDual ρ).map_smul (-Complex.I) x] at h2
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im] at h1 h2
  linarith

/-- **Krein–Milman Supremum Norm Bound**: for every symmetric state `ρ ∈ symmetricStateSpace D` and
every `x : MaxTensorInf D`, `‖ρ x‖` is bounded above by the uniform supremum norm
`‖productStateEvalContinuousMap x‖ = sup_{σ ∈ K(D)} ‖Π_σ^∞(x)‖`. -/
theorem norm_apply_le_norm_productStateEvalContinuousMap {ρ : WeakDual ℂ (MaxTensorInf D)}
    (hρ : ρ ∈ symmetricStateSpace D) (x : MaxTensorInf D) :
    ‖ρ x‖ ≤ ‖productStateEvalContinuousMap (ι := ℕ) (D := D) x‖ := by
  let c : ℝ := ‖productStateEvalContinuousMap (ι := ℕ) (D := D) x‖
  by_cases h0 : ρ x = 0
  · rw [h0, norm_zero]; exact norm_nonneg _
  · have hn0 : ‖ρ x‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    let u : ℂ := star (ρ x) / (‖ρ x‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by simp [u, div_self hn0]
    have hu_mul : u * ρ x = (‖ρ x‖ : ℂ) := by
      dsimp [u]; rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hn0)]
    let w : MaxTensorInf D := (c : ℂ) • (1 : MaxTensorInf D) - u • x
    have hw_pos : 0 ≤ (ρ w).re := by
      refine nonneg_of_isSymmetricState_of_forall_productState hρ fun σ hσ ↦ ?_
      have hval : productState ℕ σ hσ w = (c : ℂ) - u * productState ℕ σ hσ x := by
        change toStrongDual (productState ℕ σ hσ) ((c : ℂ) • 1 - u • x) = _
        rw [map_sub, map_smul, map_smul, show toStrongDual (productState ℕ σ hσ) 1 = 1 from
          TauCeti.map_one_of_mem_stateSpace (productState_mem_stateSpace σ hσ),
          smul_eq_mul, mul_one, smul_eq_mul]; rfl
      rw [hval, Complex.sub_re, Complex.ofReal_re, sub_nonneg]
      let s : TauCeti.stateSpace D := ⟨σ, hσ⟩
      calc (u * productState ℕ σ hσ x).re ≤ ‖u * productState ℕ σ hσ x‖ := Complex.re_le_norm _
        _ = ‖productStateEvalContinuousMap (ι := ℕ) (D := D) x s‖ := by
          rw [norm_mul, hu_norm, one_mul]; rfl
        _ ≤ c := ContinuousMap.norm_coe_le_norm _ s
    have hρw : ρ w = (c : ℂ) - (‖ρ x‖ : ℂ) := by
      change toStrongDual ρ ((c : ℂ) • 1 - u • x) = _
      rw [map_sub, map_smul, map_smul, show toStrongDual ρ 1 = 1 from
        TauCeti.map_one_of_mem_stateSpace hρ.1, smul_eq_mul, mul_one, smul_eq_mul,
        show toStrongDual ρ x = ρ x from rfl, hu_mul]
    rw [hρw, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re, sub_nonneg] at hw_pos
    exact hw_pos
end StormerAndKreinMilman

/-! ### 3. Maximal-Tensor Quantum de Finetti Theorem -/

section QuantumDeFinetti
section ExtensionAux
variable {D : Type u} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
private lemma exists_seq_tendsto_eval (f : C(TauCeti.stateSpace D, ℂ)) :
    ∃ y : ℕ → MaxTensorInf D,
      Tendsto (fun n ↦ productStateEvalContinuousMap (ι := ℕ) (D := D) (y n)) atTop (𝓝 f) := by
  have hex (n : ℕ) : ∃ x : MaxTensorInf D,
      dist f (productStateEvalContinuousMap (ι := ℕ) (D := D) x) < 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨x, rfl⟩, hg⟩ := Metric.mem_closure_iff.mp
      (denseRange_productStateEvalContinuousMap_nat f) (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨x, hg⟩
  choose y hy using hex
  refine ⟨y, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_comm]; refine (hy n).trans ?_; rw [one_div_lt (by positivity) hε]
  exact hN.trans_le (by exact_mod_cast Nat.le_add_right_of_le hn)

private lemma cauchySeq_apply_of_tendsto_eval {ρ : WeakDual ℂ (MaxTensorInf D)}
    (hρ : ρ ∈ symmetricStateSpace D) {f : C(TauCeti.stateSpace D, ℂ)} {y : ℕ → MaxTensorInf D}
    (hy : Tendsto (fun n ↦ productStateEvalContinuousMap (ι := ℕ) (D := D) (y n)) atTop (𝓝 f)) :
    CauchySeq (fun n ↦ ρ (y n)) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq ε hε
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hsub : productStateEvalContinuousMap (ι := ℕ) (D := D) (y m - y n) =
      productStateEvalContinuousMap (y m) - productStateEvalContinuousMap (y n) := by
    ext σ; exact (toStrongDual (productState ℕ σ.val σ.property)).map_sub (y m) (y n)
  rw [dist_eq_norm, show ρ (y m) - ρ (y n) = ρ (y m - y n) from
    ((toStrongDual ρ).map_sub (y m) (y n)).symm]
  refine (norm_apply_le_norm_productStateEvalContinuousMap hρ _).trans_lt ?_
  rw [hsub, ← dist_eq_norm]; exact hN m hm n hn

private def extLimVal (ρ : WeakDual ℂ (MaxTensorInf D)) (f : C(TauCeti.stateSpace D, ℂ)) : ℂ :=
  limUnder atTop (fun n ↦ ρ ((exists_seq_tendsto_eval f).choose n))

private lemma tendsto_apply_extLimVal {ρ : WeakDual ℂ (MaxTensorInf D)}
    (hρ : ρ ∈ symmetricStateSpace D) {f : C(TauCeti.stateSpace D, ℂ)} {z : ℕ → MaxTensorInf D}
    (hz : Tendsto (fun n ↦ productStateEvalContinuousMap (ι := ℕ) (D := D) (z n)) atTop (𝓝 f)) :
    Tendsto (fun n ↦ ρ (z n)) atTop (𝓝 (extLimVal ρ f)) := by
  have hy := (exists_seq_tendsto_eval f).choose_spec
  have hy_t := (cauchySeq_apply_of_tendsto_eval hρ hy).tendsto_limUnder
  have hdiff : Tendsto (fun n ↦ ρ (z n) - ρ ((exists_seq_tendsto_eval f).choose n))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) ((hz.sub hy).norm.trans_eq (by simp))
    have hsub : productStateEvalContinuousMap (ι := ℕ) (D := D)
        (z n - (exists_seq_tendsto_eval f).choose n) =
        productStateEvalContinuousMap (z n) -
          productStateEvalContinuousMap ((exists_seq_tendsto_eval f).choose n) := by
      ext σ; exact (toStrongDual (productState ℕ σ.val σ.property)).map_sub _ _
    rw [show ρ (z n) - ρ ((exists_seq_tendsto_eval f).choose n) =
      ρ (z n - (exists_seq_tendsto_eval f).choose n) from ((toStrongDual ρ).map_sub _ _).symm,
      ← hsub]
    exact norm_apply_le_norm_productStateEvalContinuousMap hρ _
  simpa only [extLimVal, zero_add, sub_add_cancel] using hdiff.add hy_t

private def symmetricStateExtensionCLM (ρ : WeakDual ℂ (MaxTensorInf D))
    (hρ : ρ ∈ symmetricStateSpace D) : C(TauCeti.stateSpace D, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := extLimVal ρ
      map_add' f g := by
        have hyf := (exists_seq_tendsto_eval f).choose_spec
        have hyg := (exists_seq_tendsto_eval g).choose_spec
        have hfg : Tendsto (fun n ↦ productStateEvalContinuousMap (ι := ℕ) (D := D)
            ((exists_seq_tendsto_eval f).choose n + (exists_seq_tendsto_eval g).choose n))
            atTop (𝓝 (f + g)) := (hyf.add hyg).congr fun n ↦ by
          ext σ; exact ((toStrongDual (productState ℕ σ.val σ.property)).map_add _ _).symm
        exact tendsto_nhds_unique
          ((tendsto_apply_extLimVal hρ hfg).congr fun n ↦ (toStrongDual ρ).map_add _ _)
          ((tendsto_apply_extLimVal hρ hyf).add (tendsto_apply_extLimVal hρ hyg))
      map_smul' c f := by
        have hyf := (exists_seq_tendsto_eval f).choose_spec
        have hcf : Tendsto (fun n ↦ productStateEvalContinuousMap (ι := ℕ) (D := D)
            (c • (exists_seq_tendsto_eval f).choose n)) atTop (𝓝 (c • f)) :=
          (hyf.const_smul c).congr fun n ↦ by
            ext σ; exact ((toStrongDual (productState ℕ σ.val σ.property)).map_smul _ _).symm
        exact tendsto_nhds_unique
          ((tendsto_apply_extLimVal hρ hcf).congr fun n ↦ (toStrongDual ρ).map_smul _ _)
          ((tendsto_apply_extLimVal hρ hyf).const_smul c) }
    1 fun f ↦ by
      have hyf := (exists_seq_tendsto_eval f).choose_spec; rw [one_mul]
      exact le_of_tendsto_of_tendsto (tendsto_apply_extLimVal hρ hyf).norm hyf.norm
        (Eventually.of_forall fun n ↦ norm_apply_le_norm_productStateEvalContinuousMap hρ _)

private lemma symmetricStateExtensionCLM_eval (ρ : WeakDual ℂ (MaxTensorInf D))
    (hρ : ρ ∈ symmetricStateSpace D) (x : MaxTensorInf D) :
    symmetricStateExtensionCLM ρ hρ (productStateEvalContinuousMap (ι := ℕ) (D := D) x) = ρ x := by
  rw [symmetricStateExtensionCLM, LinearMap.mkContinuous_apply]
  exact tendsto_nhds_unique (tendsto_apply_extLimVal hρ (z := fun _ ↦ x) tendsto_const_nhds)
    tendsto_const_nhds

private lemma symmetricStateExtensionCLM_one (ρ : WeakDual ℂ (MaxTensorInf D))
    (hρ : ρ ∈ symmetricStateSpace D) : symmetricStateExtensionCLM ρ hρ 1 = 1 := by
  have h1 : productStateEvalContinuousMap (ι := ℕ) (D := D) 1 = 1 := by
    ext σ; exact TauCeti.map_one_of_mem_stateSpace (productState_mem_stateSpace σ.val σ.property)
  rw [← h1, symmetricStateExtensionCLM_eval ρ hρ 1]; exact TauCeti.map_one_of_mem_stateSpace hρ.1

private lemma symmetricStateExtensionCLM_nonneg (ρ : WeakDual ℂ (MaxTensorInf D))
    (hρ : ρ ∈ symmetricStateSpace D) {f : C(TauCeti.stateSpace D, ℂ)} (hf : 0 ≤ f) :
    0 ≤ symmetricStateExtensionCLM ρ hρ f := by
  have hD_nontriv : Nontrivial D := by
    by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
    exact Set.notMem_empty ρ (stateSpace_maxTensorInf_eq_empty_of_subsingleton D ▸ hρ.1)
  have _ : Nonempty (TauCeti.stateSpace D) := (TauCeti.stateSpace_nonempty (A := D)).to_subtype
  let Λ := symmetricStateExtensionCLM ρ hρ
  have hΛ_le : ∀ g : C(TauCeti.stateSpace D, ℂ), ‖Λ g‖ ≤ ‖g‖ := fun g ↦ by
    refine closure_minimal ?_ (isClosed_le (continuous_norm.comp Λ.continuous) continuous_norm)
      (denseRange_productStateEvalContinuousMap_nat g)
    rintro _ ⟨x, rfl⟩
    change ‖symmetricStateExtensionCLM ρ hρ (productStateEvalContinuousMap x)‖ ≤ _
    rw [symmetricStateExtensionCLM_eval ρ hρ x]
    exact norm_apply_le_norm_productStateEvalContinuousMap hρ x
  have hnorm1 : ‖Λ‖ = 1 := le_antisymm
    (ContinuousLinearMap.opNorm_le_bound Λ zero_le_one fun g ↦ by simpa using hΛ_le g)
    (by
      have hle := Λ.le_opNorm (1 : C(TauCeti.stateSpace D, ℂ))
      rwa [symmetricStateExtensionCLM_one ρ hρ, norm_one, norm_one, mul_one] at hle)
  have hst : StrongDual.toWeakDual Λ ∈ TauCeti.stateSpace C(TauCeti.stateSpace D, ℂ) :=
    TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one.mpr
      ⟨hnorm1, symmetricStateExtensionCLM_one ρ hρ⟩
  exact TauCeti.map_nonneg_of_mem_stateSpace hst hf

private def symmetricStateRealPLM (ρ : WeakDual ℂ (MaxTensorInf D))
    (hρ : ρ ∈ symmetricStateSpace D) : C_c(TauCeti.stateSpace D, ℝ) →ₚ[ℝ] ℝ :=
  let Λ := symmetricStateExtensionCLM ρ hρ
  PositiveLinearMap.mk₀
    { toFun f := (Λ (f.toContinuousMap.realToRCLike ℂ)).re
      map_add' f g := by
        have hfg : (f + g).toContinuousMap.realToRCLike ℂ =
            f.toContinuousMap.realToRCLike ℂ + g.toContinuousMap.realToRCLike ℂ := by ext; simp
        rw [hfg, map_add, Complex.add_re]
      map_smul' c f := by
        have hcf : (c • f).toContinuousMap.realToRCLike ℂ =
            (c : ℂ) • f.toContinuousMap.realToRCLike ℂ := by ext; simp [Complex.real_smul]
        rw [hcf, map_smul]; simp }
    fun f hf ↦ (Complex.nonneg_iff.mp (symmetricStateExtensionCLM_nonneg ρ hρ
      (ContinuousMap.le_def.mpr fun σ ↦ by simpa using Complex.zero_le_real.mpr (hf σ)))).1
end ExtensionAux

section DeFinettiGeneral
variable {D : Type u} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
  [MeasurableSpace (TauCeti.stateSpace D)] [BorelSpace (TauCeti.stateSpace D)]
/-- The canonical regular Borel probability measure on `TauCeti.stateSpace D` representing a
symmetric state `ρ ∈ symmetricStateSpace D` via the Riesz–Markov–Kakutani theorem. -/
def deFinettiMeasure (ρ : WeakDual ℂ (MaxTensorInf D)) (hρ : ρ ∈ symmetricStateSpace D) :
    Measure (TauCeti.stateSpace D) :=
  RealRMK.rieszMeasure (symmetricStateRealPLM ρ hρ)

/-- `deFinettiMeasure ρ hρ` is a regular Borel measure on `TauCeti.stateSpace D`. -/
instance instRegularDeFinettiMeasure (ρ : WeakDual ℂ (MaxTensorInf D))
    (hρ : ρ ∈ symmetricStateSpace D) : (deFinettiMeasure ρ hρ).Regular := by
  change (RealRMK.rieszMeasure (symmetricStateRealPLM ρ hρ)).Regular; infer_instance

private lemma integral_continuousMap_deFinettiMeasure (ρ : WeakDual ℂ (MaxTensorInf D))
    (hρ : ρ ∈ symmetricStateSpace D) (f : C(TauCeti.stateSpace D, ℂ)) :
    ∫ σ : TauCeti.stateSpace D, f σ ∂deFinettiMeasure ρ hρ =
      symmetricStateExtensionCLM ρ hρ f := by
  let μ := deFinettiMeasure ρ hρ
  have _ : IsFiniteMeasure μ := by
    change IsFiniteMeasure (RealRMK.rieszMeasure (symmetricStateRealPLM ρ hρ)); infer_instance
  let Λ := symmetricStateExtensionCLM ρ hρ; symm
  refine LinearMap.apply_eq_integral_of_forall_realToRCLike Λ.toLinearMap (μ := μ) (fun g ↦ ?_) f
  let gc : C_c(TauCeti.stateSpace D, ℝ) := ⟨g, HasCompactSupport.of_compactSpace g⟩
  have hre : ∫ σ, g σ ∂μ = (Λ (g.realToRCLike ℂ)).re :=
    RealRMK.integral_rieszMeasure (symmetricStateRealPLM ρ hρ) gc
  have him : (Λ (g.realToRCLike ℂ)).im = 0 := by
    let g_pos : C(TauCeti.stateSpace D, ℝ) := g + ‖g‖ • 1
    let g_cst : C(TauCeti.stateSpace D, ℝ) := ‖g‖ • 1
    have hg_eq : g.realToRCLike ℂ = g_pos.realToRCLike ℂ - g_cst.realToRCLike ℂ := by
      ext σ; simp [g_pos, g_cst]
    have hpos1 : (0 : C(TauCeti.stateSpace D, ℂ)) ≤ g_pos.realToRCLike ℂ :=
      ContinuousMap.le_def.mpr fun σ ↦ by
        have hle : -‖g‖ ≤ g σ := neg_le_of_abs_le (g.norm_coe_le_norm σ)
        have h0 : (0 : ℝ) ≤ g_pos σ := by change 0 ≤ g σ + ‖g‖ * 1; linarith
        simpa using Complex.zero_le_real.mpr h0
    have hpos2 : (0 : C(TauCeti.stateSpace D, ℂ)) ≤ g_cst.realToRCLike ℂ :=
      ContinuousMap.le_def.mpr fun σ ↦ by
        have h0 : (0 : ℝ) ≤ g_cst σ := by simp [g_cst, norm_nonneg]
        simpa using Complex.zero_le_real.mpr h0
    have him1 := (Complex.nonneg_iff.mp (symmetricStateExtensionCLM_nonneg ρ hρ hpos1)).2.symm
    have him2 := (Complex.nonneg_iff.mp (symmetricStateExtensionCLM_nonneg ρ hρ hpos2)).2.symm
    dsimp [Λ]; rw [hg_eq, map_sub, Complex.sub_im, him1, him2, sub_zero]
  apply Complex.ext <;> [simpa using hre.symm; simpa using him]

/-- `deFinettiMeasure ρ hρ` is a probability measure on `TauCeti.stateSpace D`. -/
instance instIsProbabilityMeasureDeFinettiMeasure (ρ : WeakDual ℂ (MaxTensorInf D))
    (hρ : ρ ∈ symmetricStateSpace D) : IsProbabilityMeasure (deFinettiMeasure ρ hρ) := by
  let μ := deFinettiMeasure ρ hρ
  have _ : IsFiniteMeasure μ := by
    change IsFiniteMeasure (RealRMK.rieszMeasure (symmetricStateRealPLM ρ hρ)); infer_instance
  refine ⟨?_⟩
  have h1 := (integral_continuousMap_deFinettiMeasure ρ hρ 1).trans
    (symmetricStateExtensionCLM_one ρ hρ)
  have hint1 : ∫ _ : TauCeti.stateSpace D, (1 : ℂ) ∂μ = (μ.real univ : ℂ) := by
    simp [integral_const, Complex.real_smul]
  have hreal : μ.real univ = 1 := Complex.ofReal_injective (hint1.symm.trans h1)
  rw [measureReal_def] at hreal; exact (ENNReal.toReal_eq_one_iff (μ univ)).mp hreal

/-- **Barycentric integral formula for `deFinettiMeasure`**: integrating the symmetric product
states $\Pi_\sigma^\infty(x)$ against `deFinettiMeasure ρ hρ` recovers `ρ x` for all
`x : MaxTensorInf D`. -/
@[simp] theorem integral_deFinettiMeasure (ρ : WeakDual ℂ (MaxTensorInf D))
    (hρ : ρ ∈ symmetricStateSpace D) (x : MaxTensorInf D) :
    ∫ σ : TauCeti.stateSpace D, productState ℕ σ.val σ.property x ∂deFinettiMeasure ρ hρ = ρ x :=
  (integral_continuousMap_deFinettiMeasure ρ hρ
    (productStateEvalContinuousMap (ι := ℕ) (D := D) x)).trans
    (symmetricStateExtensionCLM_eval ρ hρ x)

private lemma eq_of_regular_of_forall_integral_productState_eq
    {μ₁ μ₂ : Measure (TauCeti.stateSpace D)} [μ₁.Regular] [μ₂.Regular]
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : ∀ x : MaxTensorInf D,
      ∫ σ : TauCeti.stateSpace D, productState ℕ σ.val σ.property x ∂μ₁ =
        ∫ σ : TauCeti.stateSpace D, productState ℕ σ.val σ.property x ∂μ₂) : μ₁ = μ₂ := by
  have hcont_eq : ∀ f : C(TauCeti.stateSpace D, ℂ), ∫ σ, f σ ∂μ₁ = ∫ σ, f σ ∂μ₂ := fun f ↦ by
    refine closure_minimal (by rintro _ ⟨x, rfl⟩; exact h x)
      (isClosed_eq (TauCeti.continuous_integral_continuousMap (μ := μ₁))
        (TauCeti.continuous_integral_continuousMap (μ := μ₂)))
      (denseRange_productStateEvalContinuousMap_nat f)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  have hc := hcont_eq (f.toContinuousMap.realToRCLike ℂ)
  have h1 : ∫ σ, (f.toContinuousMap.realToRCLike ℂ) σ ∂μ₁ = ((∫ σ, f σ ∂μ₁ : ℝ) : ℂ) :=
    integral_complex_ofReal
  have h2 : ∫ σ, (f.toContinuousMap.realToRCLike ℂ) σ ∂μ₂ = ((∫ σ, f σ ∂μ₂ : ℝ) : ℂ) :=
    integral_complex_ofReal
  exact Complex.ofReal_injective (h1.symm.trans (hc.trans h2))

/-- **Uniqueness of the regular de Finetti measure**: any regular Borel probability measure on
`TauCeti.stateSpace D` representing `ρ ∈ symmetricStateSpace D` equals `deFinettiMeasure ρ hρ`. -/
theorem eq_deFinettiMeasure_of_regular {ρ : WeakDual ℂ (MaxTensorInf D)}
    (hρ : ρ ∈ symmetricStateSpace D) {μ : Measure (TauCeti.stateSpace D)} [μ.Regular]
    [IsProbabilityMeasure μ]
    (hμ : ∀ x : MaxTensorInf D,
      ρ x = ∫ σ : TauCeti.stateSpace D, productState ℕ σ.val σ.property x ∂μ) :
    μ = deFinettiMeasure ρ hρ :=
  eq_of_regular_of_forall_integral_productState_eq fun x ↦
    (hμ x).symm.trans (integral_deFinettiMeasure ρ hρ x).symm

/-- **Maximal-Tensor Quantum de Finetti Theorem (General Unital $C^*$-Algebras)**: for any unital
complex $C^*$-algebra `D` and any permutation-symmetric state `ρ ∈ symmetricStateSpace D`, there
exists a unique regular Borel probability measure `μ` on `TauCeti.stateSpace D` such that
`ρ x = ∫ σ, productState ℕ σ.val σ.property x ∂μ` for all `x : MaxTensorInf D`. -/
theorem exists_unique_regular_deFinetti_measure {ρ : WeakDual ℂ (MaxTensorInf D)}
    (hρ : ρ ∈ symmetricStateSpace D) :
    ∃! μ : Measure (TauCeti.stateSpace D), μ.Regular ∧ IsProbabilityMeasure μ ∧
      ∀ x : MaxTensorInf D,
        ρ x = ∫ σ : TauCeti.stateSpace D, productState ℕ σ.val σ.property x ∂μ :=
  ⟨deFinettiMeasure ρ hρ,
    ⟨inferInstance, inferInstance, fun x ↦ (integral_deFinettiMeasure ρ hρ x).symm⟩,
    fun _ ⟨_, _, hμ⟩ ↦ eq_deFinettiMeasure_of_regular hρ hμ⟩
end DeFinettiGeneral

section SeparableAndCorollaries
private lemma exists_closedEmbedding_stateSpace_nat_pi (D : Type u) [CStarAlgebra D]
    [PartialOrder D] [StarOrderedRing D] [SeparableSpace D] :
    ∃ f : TauCeti.stateSpace D → (ℕ → ℂ), Topology.IsClosedEmbedding f := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq D
  let f : TauCeti.stateSpace D → (ℕ → ℂ) := fun σ k ↦ σ.val (d k)
  have hf_cont : Continuous f :=
    continuous_pi fun k ↦ continuous_eval continuous_subtypeVal (d k)
  have hf_inj : Function.Injective f := fun σ₁ σ₂ h12 ↦ Subtype.ext <| DFunLike.ext _ _ fun a ↦ by
    have hcl : IsClosed {y : D | toStrongDual σ₁.val y = toStrongDual σ₂.val y} :=
      isClosed_eq (toStrongDual σ₁.val).continuous (toStrongDual σ₂.val).continuous
    exact closure_minimal (by rintro _ ⟨k, rfl⟩; exact congrFun h12 k) hcl (hd a)
  exact ⟨f, hf_cont.isClosedEmbedding hf_inj⟩

/-- When `D` is norm-separable, its weak-$*$ state space `TauCeti.stateSpace D` is metrizable. -/
theorem metrizableSpace_stateSpace (D : Type u) [CStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] [SeparableSpace D] : MetrizableSpace (TauCeti.stateSpace D) :=
  (exists_closedEmbedding_stateSpace_nat_pi D).choose_spec.isEmbedding.metrizableSpace

/-- When `D` is norm-separable, its weak-$*$ state space `TauCeti.stateSpace D` is
second-countable. -/
theorem secondCountableTopology_stateSpace (D : Type u) [CStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] [SeparableSpace D] : SecondCountableTopology (TauCeti.stateSpace D) :=
  (exists_closedEmbedding_stateSpace_nat_pi D).choose_spec.isEmbedding.secondCountableTopology

/-- When `D` is norm-separable, every finite Borel measure on `TauCeti.stateSpace D` is
automatically regular. -/
theorem regular_of_isFiniteMeasure_stateSpace {D : Type u} [CStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] [SeparableSpace D] [MeasurableSpace (TauCeti.stateSpace D)]
    [BorelSpace (TauCeti.stateSpace D)] (μ : Measure (TauCeti.stateSpace D))
    [IsFiniteMeasure μ] : μ.Regular := by
  let _ : MetrizableSpace (TauCeti.stateSpace D) := metrizableSpace_stateSpace D; infer_instance

/-- When `D` is norm-separable, any Borel probability measure on `TauCeti.stateSpace D`
representing `ρ ∈ symmetricStateSpace D` equals `deFinettiMeasure ρ hρ`. -/
theorem eq_deFinettiMeasure {D : Type u} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    [SeparableSpace D] [MeasurableSpace (TauCeti.stateSpace D)]
    [BorelSpace (TauCeti.stateSpace D)] {ρ : WeakDual ℂ (MaxTensorInf D)}
    (hρ : ρ ∈ symmetricStateSpace D) {μ : Measure (TauCeti.stateSpace D)}
    [IsProbabilityMeasure μ]
    (hμ : ∀ x : MaxTensorInf D,
      ρ x = ∫ σ : TauCeti.stateSpace D, productState ℕ σ.val σ.property x ∂μ) :
    μ = deFinettiMeasure ρ hρ := by
  have _ : μ.Regular := regular_of_isFiniteMeasure_stateSpace μ
  exact eq_deFinettiMeasure_of_regular hρ hμ

/-- **Maximal-Tensor Quantum de Finetti Theorem (Separable Unital $C^*$-Algebras)**: when `D` is
norm-separable, for every symmetric state `ρ ∈ symmetricStateSpace D` there exists an
unconditionally unique Borel probability measure `μ` on `TauCeti.stateSpace D` such that
`ρ x = ∫ σ, productState ℕ σ.val σ.property x ∂μ` for all `x : MaxTensorInf D`. -/
theorem exists_unique_deFinetti_measure {D : Type u} [CStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] [SeparableSpace D] [MeasurableSpace (TauCeti.stateSpace D)]
    [BorelSpace (TauCeti.stateSpace D)] {ρ : WeakDual ℂ (MaxTensorInf D)}
    (hρ : ρ ∈ symmetricStateSpace D) :
    ∃! μ : Measure (TauCeti.stateSpace D), IsProbabilityMeasure μ ∧
      ∀ x : MaxTensorInf D,
        ρ x = ∫ σ : TauCeti.stateSpace D, productState ℕ σ.val σ.property x ∂μ :=
  ⟨deFinettiMeasure ρ hρ, ⟨inferInstance, fun x ↦ (integral_deFinettiMeasure ρ hρ x).symm⟩,
    fun _ ⟨_, hμ⟩ ↦ eq_deFinettiMeasure hρ hμ⟩

/-- **Finite-level de Finetti specialization**: restricting a de Finetti integral representation
along `includeFinitePow n` represents `ρ ∘ includeFinitePow n` as the integral of the $n$-fold
product states `productStatePow n σ.val σ.property`. -/
theorem deFinetti_includeFinitePow {D : Type u} [CStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] [MeasurableSpace (TauCeti.stateSpace D)]
    {ρ : WeakDual ℂ (MaxTensorInf D)} {μ : Measure (TauCeti.stateSpace D)}
    (hμ : ∀ x : MaxTensorInf D,
      ρ x = ∫ σ : TauCeti.stateSpace D, productState ℕ σ.val σ.property x ∂μ)
    (n : ℕ) (x : MaxTensorPow D n) :
    ρ (includeFinitePow n x) =
      ∫ σ : TauCeti.stateSpace D, productStatePow n σ.val σ.property x ∂μ := by
  rw [hμ (includeFinitePow n x)]
  exact integral_congr_ae (Eventually.of_forall fun σ ↦
    productState_includeFinitePow σ.val σ.property n x)

/-- **Almost-everywhere vanishing for de Finetti representations**: if `ρ x = 0` under a finite
Borel measure representation `ρ = ∫ Π_σ^∞ dμ(σ)` and `productState ℕ σ.val σ.property x` is real and
nonnegative for every `σ ∈ TauCeti.stateSpace D`, then `productState ℕ σ.val σ.property x = 0` for
`μ`-almost every `σ`. -/
theorem ae_productState_eq_zero_of_deFinetti {D : Type u} [CStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] [MeasurableSpace (TauCeti.stateSpace D)]
    [OpensMeasurableSpace (TauCeti.stateSpace D)] {ρ : WeakDual ℂ (MaxTensorInf D)}
    {μ : Measure (TauCeti.stateSpace D)} [IsFiniteMeasure μ]
    (hμ : ∀ y : MaxTensorInf D,
      ρ y = ∫ σ : TauCeti.stateSpace D, productState ℕ σ.val σ.property y ∂μ)
    {x : MaxTensorInf D} (hρx : ρ x = 0)
    (hx : ∀ σ : TauCeti.stateSpace D,
      0 ≤ (productState ℕ σ.val σ.property x).re ∧ (productState ℕ σ.val σ.property x).im = 0) :
    ∀ᵐ σ ∂μ, productState ℕ σ.val σ.property x = 0 := by
  let f : TauCeti.stateSpace D → ℝ := fun σ ↦ (productState ℕ σ.val σ.property x).re
  have hf_int : Integrable f μ :=
    (Complex.continuous_re.comp (continuous_productState_eval x)).integrable_of_compactSpace
  have hf_eq_c : (fun σ : TauCeti.stateSpace D ↦ productState ℕ σ.val σ.property x) =
      fun σ ↦ (f σ : ℂ) := by ext σ; apply Complex.ext <;> simp [f, (hx σ).2]
  have hint_zero : ∫ σ, f σ ∂μ = 0 := Complex.ofReal_eq_zero.mp
    (by rw [← integral_complex_ofReal, ← hf_eq_c, ← hμ x, hρx])
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun σ ↦ (hx σ).1) hf_int).mp hint_zero] with σ hσ0
  exact Complex.ext hσ0 (hx σ).2
end SeparableAndCorollaries
end QuantumDeFinetti

/-! ### 4. Dirac Base Case, Full Extreme-Point Equality, and Non-Symmetric Sharpness -/

section BaseCaseAndSharpness
/-- **Dirac base case (`deFinettiMeasure`)**: the regular de Finetti measure of an infinite
symmetric product state `productState ℕ σ₀ hσ₀` (whether `σ₀` is pure or mixed) is the Dirac point
mass `Measure.dirac ⟨σ₀, hσ₀⟩`. -/
@[simp] theorem deFinettiMeasure_productState {D : Type u} [CStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] [MeasurableSpace (TauCeti.stateSpace D)]
    [BorelSpace (TauCeti.stateSpace D)] (σ₀ : WeakDual ℂ D) (hσ₀ : σ₀ ∈ TauCeti.stateSpace D) :
    deFinettiMeasure (productState ℕ σ₀ hσ₀) (productState_mem_symmetricStateSpace σ₀ hσ₀) =
      Measure.dirac ⟨σ₀, hσ₀⟩ := by
  let s₀ : TauCeti.stateSpace D := ⟨σ₀, hσ₀⟩
  have _ : (Measure.dirac s₀).Regular := Measure.dirac.regular s₀
  exact (eq_deFinettiMeasure_of_regular (productState_mem_symmetricStateSpace σ₀ hσ₀) fun x ↦ by
    rw [integral_dirac]).symm

/-- Characterization of regular Borel probability measures representing `productState ℕ σ₀ hσ₀`:
`μ` represents `productState ℕ σ₀ hσ₀` if and only if `μ = Measure.dirac ⟨σ₀, hσ₀⟩`. -/
theorem deFinetti_productState {D : Type u} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    [MeasurableSpace (TauCeti.stateSpace D)] [BorelSpace (TauCeti.stateSpace D)]
    (σ₀ : WeakDual ℂ D) (hσ₀ : σ₀ ∈ TauCeti.stateSpace D)
    {μ : Measure (TauCeti.stateSpace D)} [μ.Regular] [IsProbabilityMeasure μ] :
    (∀ x : MaxTensorInf D,
      productState ℕ σ₀ hσ₀ x =
        ∫ σ : TauCeti.stateSpace D, productState ℕ σ.val σ.property x ∂μ) ↔
      μ = Measure.dirac ⟨σ₀, hσ₀⟩ :=
  ⟨fun hμ ↦ (eq_deFinettiMeasure_of_regular
    (productState_mem_symmetricStateSpace σ₀ hσ₀) hμ).trans (deFinettiMeasure_productState σ₀ hσ₀),
    by rintro rfl x; rw [integral_dirac]⟩

/-- **Converse of Størmer's Theorem**: every infinite symmetric product state
`productState ℕ σ₀ hσ₀` (`σ₀ ∈ TauCeti.stateSpace D`, pure or mixed) is an extreme point of
`symmetricStateSpace D`. -/
theorem productState_mem_extremePoints_symmetricStateSpace {D : Type u} [CStarAlgebra D]
    [PartialOrder D] [StarOrderedRing D] (σ₀ : WeakDual ℂ D) (hσ₀ : σ₀ ∈ TauCeti.stateSpace D) :
    productState ℕ σ₀ hσ₀ ∈ extremePoints ℝ (symmetricStateSpace D) := by
  let _ : MeasurableSpace (TauCeti.stateSpace D) := borel (TauCeti.stateSpace D)
  have _ : BorelSpace (TauCeti.stateSpace D) := ⟨rfl⟩
  refine ⟨productState_mem_symmetricStateSpace σ₀ hσ₀, ?_⟩
  rintro ω₁ hω₁ ω₂ hω₂ ⟨a, b, ha, hb, hab, hcomb⟩
  let s₀ : TauCeti.stateSpace D := ⟨σ₀, hσ₀⟩
  let μ₁ := deFinettiMeasure ω₁ hω₁; let μ₂ := deFinettiMeasure ω₂ hω₂
  let a' : ℝ≥0 := ⟨a, ha.le⟩; let b' : ℝ≥0 := ⟨b, hb.le⟩
  let ν : Measure (TauCeti.stateSpace D) := a' • μ₁ + b' • μ₂
  have _ : IsProbabilityMeasure ν := ⟨by
    change (a' : ℝ≥0∞) * μ₁ univ + (b' : ℝ≥0∞) * μ₂ univ = 1
    rw [measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.coe_add]
    exact congrArg ENNReal.ofNNReal (NNReal.eq hab)⟩
  have hν_eq : ν = Measure.dirac s₀ := by
    refine (deFinetti_productState σ₀ hσ₀ (μ := ν)).mp fun x ↦ ?_
    have hf₁ : Integrable
        (fun σ : TauCeti.stateSpace D ↦ productState ℕ σ.val σ.property x) (a' • μ₁) :=
      (continuous_productState_eval x).integrable_of_compactSpace
    have hf₂ : Integrable
        (fun σ : TauCeti.stateSpace D ↦ productState ℕ σ.val σ.property x) (b' • μ₂) :=
      (continuous_productState_eval x).integrable_of_compactSpace
    rw [show productState ℕ σ₀ hσ₀ x = (a • ω₁ + b • ω₂) x from congrArg (· x) hcomb.symm]
    change a • ω₁ x + b • ω₂ x = ∫ σ, productState ℕ σ.val σ.property x ∂(a' • μ₁ + b' • μ₂)
    rw [integral_add_measure hf₁ hf₂, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      integral_deFinettiMeasure, integral_deFinettiMeasure]; rfl
  have hcompl_zero : μ₁ ({s₀}ᶜ) = 0 := by
    have hν_compl : (a' : ℝ≥0∞) * μ₁ ({s₀}ᶜ) + (b' : ℝ≥0∞) * μ₂ ({s₀}ᶜ) = 0 := by
      change ν ({s₀}ᶜ) = 0; rw [hν_eq]; simp
    have ha'_ne : (a' : ℝ≥0∞) ≠ 0 :=
      ENNReal.coe_ne_zero.mpr fun h0 ↦ ha.ne' (congrArg NNReal.toReal h0)
    exact (mul_eq_zero.mp (add_eq_zero.mp hν_compl).1).resolve_left ha'_ne
  have hμ₁_dirac : μ₁ = Measure.dirac s₀ := by
    ext E hE
    have hsplit : μ₁ E = μ₁ (E ∩ {s₀}) + μ₁ (E \ {s₀}) :=
      (measure_inter_add_sdiff E isClosed_singleton.measurableSet).symm
    rw [hsplit, measure_mono_null (Set.sdiff_subset_compl E {s₀}) hcompl_zero, add_zero,
      Measure.dirac_apply' s₀ hE]
    by_cases hs₀ : s₀ ∈ E
    · have hinter : E ∩ {s₀} = {s₀} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hs₀)
      have huniv : μ₁ {s₀} = 1 := by
        have hu := measure_add_measure_compl (μ := μ₁) (s := {s₀}) isClosed_singleton.measurableSet
        rw [hcompl_zero, add_zero, measure_univ] at hu; exact hu
      rw [hinter, huniv]; simp [hs₀]
    · have hinter : E ∩ {s₀} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hy, hyeq⟩ ↦ hs₀ (hyeq ▸ hy)
      rw [hinter]; simp [hs₀]
  exact DFunLike.ext _ _ fun x ↦ by
    rw [← integral_deFinettiMeasure ω₁ hω₁ x]
    change ∫ σ, productState ℕ σ.val σ.property x ∂μ₁ = _; rw [hμ₁_dirac, integral_dirac]

/-- **Størmer's Theorem (Full Extreme-Point Characterization)**: the extreme points of the
symmetric state space `symmetricStateSpace D` are precisely the infinite symmetric product states
`{productState ℕ σ hσ | σ ∈ TauCeti.stateSpace D}`. -/
theorem extremePoints_symmetricStateSpace_eq {D : Type u} [CStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] :
    extremePoints ℝ (symmetricStateSpace D) =
      {productState ℕ σ hσ | (σ : WeakDual ℂ D) (hσ : σ ∈ TauCeti.stateSpace D)} :=
  Subset.antisymm extremePoints_symmetricStateSpace_subset
    (by rintro _ ⟨σ, hσ, rfl⟩; exact productState_mem_extremePoints_symmetricStateSpace σ hσ)

/-- Any functional admitting a symmetric product-state integral representation against a measure on
`TauCeti.stateSpace D` is automatically permutation-symmetric. -/
theorem isSymmetricState_of_forall_eq_integral_productState {D : Type u} [CStarAlgebra D]
    [PartialOrder D] [StarOrderedRing D] [MeasurableSpace (TauCeti.stateSpace D)]
    {ρ : WeakDual ℂ (MaxTensorInf D)} {μ : Measure (TauCeti.stateSpace D)}
    (hμ : ∀ x : MaxTensorInf D,
      ρ x = ∫ σ : TauCeti.stateSpace D, productState ℕ σ.val σ.property x ∂μ) :
    IsSymmetricState ρ :=
  isSymmetricState_iff.mpr fun π x ↦ by
    rw [hμ (reindexEquiv π x), hμ x]; congr 1; ext σ
    exact productState_reindexEquiv σ.val σ.property π x

/-- **Sharpness of permutation symmetry (`IsSymmetricState`)**: for any nontrivial finite index type
`α` (for instance `α = Fin 2`, giving $D = \mathbb{C}^2$), there exists a genuine state
`ω ∈ TauCeti.stateSpace (MaxTensorInf (α → ℂ))` that is not permutation-symmetric and admits no
integral representation against any measure on `TauCeti.stateSpace (α → ℂ)`. -/
theorem exists_state_not_in_deFinetti {α : Type u} [Fintype α] [Nontrivial α]
    [MeasurableSpace (TauCeti.stateSpace (α → ℂ))] :
    ∃ ω ∈ TauCeti.stateSpace (MaxTensorInf (α → ℂ)),
      ¬ IsSymmetricState ω ∧ ∀ μ : Measure (TauCeti.stateSpace (α → ℂ)),
        ¬ ∀ x : MaxTensorInf (α → ℂ),
          ω x = ∫ σ : TauCeti.stateSpace (α → ℂ), productState ℕ σ.val σ.property x ∂μ := by
  classical
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne α
  let g : ℕ → ((α → ℂ) →⋆ₐ[ℂ] ℂ) := fun k ↦ match k with
    | 0 => Pi.evalStarAlgHom ℂ (fun _ : α ↦ ℂ) i₀
    | _ + 1 => Pi.evalStarAlgHom ℂ (fun _ : α ↦ ℂ) i₁
  let χ : MaxTensorInf (α → ℂ) →⋆ₐ[ℂ] ℂ := liftMaxTensor g fun _ _ _ _ _ ↦ Commute.all _ _
  let idSt : WeakDual ℂ ℂ := StrongDual.toWeakDual (ContinuousLinearMap.id ℂ ℂ)
  have hidSt : idSt ∈ TauCeti.stateSpace ℂ := by rw [TauCeti.stateSpace_complex]; rfl
  let ω : WeakDual ℂ (MaxTensorInf (α → ℂ)) :=
    TauCeti.pullbackFunctional (MaxTensorInf (α → ℂ)) χ idSt
  have hω_st : ω ∈ TauCeti.stateSpace (MaxTensorInf (α → ℂ)) :=
    TauCeti.mapsTo_pullbackFunctional_stateSpace χ hidSt
  let a : α → ℂ := fun i ↦ if i = i₀ then 1 else 0
  have hω0 : ω (includeCopy 0 a) = 1 := by
    rw [TauCeti.pullbackFunctional_apply]; change χ (includeCopy 0 a) = 1
    dsimp only [χ]; rw [liftMaxTensor_includeCopy]; simp [g, a]
  have hω1 : ω (includeCopy 1 a) = 0 := by
    rw [TauCeti.pullbackFunctional_apply]; change χ (includeCopy 1 a) = 0
    dsimp only [χ]; rw [liftMaxTensor_includeCopy]; simp [g, a, hne.symm]
  have hnot_sym : ¬ IsSymmetricState ω := fun hsym ↦ by
    have hsw : reindexEquiv (Equiv.swap 0 1) (includeCopy (D := α → ℂ) 0 a) = includeCopy 1 a := by
      simp [reindexEquiv_includeCopy]
    have heq := isSymmetricState_iff.mp hsym (Equiv.swap 0 1) (includeCopy 0 a)
    rw [hsw, hω1, hω0] at heq; exact zero_ne_one heq
  exact ⟨ω, hω_st, hnot_sym, fun μ hrep ↦
    hnot_sym (isSymmetricState_of_forall_eq_integral_productState hrep)⟩

/-- Concrete two-point sharpness witness on $D = \mathbb{C}^2$ (`Fin 2 → ℂ`): there exists a state
on `MaxTensorInf (Fin 2 → ℂ)` outside `symmetricStateSpace (Fin 2 → ℂ)`. -/
theorem exists_state_not_mem_symmetricStateSpace_finTwo :
    ∃ ω ∈ TauCeti.stateSpace (MaxTensorInf (Fin 2 → ℂ)),
      ω ∉ symmetricStateSpace (Fin 2 → ℂ) := by
  let _ : MeasurableSpace (TauCeti.stateSpace (Fin 2 → ℂ)) :=
    borel (TauCeti.stateSpace (Fin 2 → ℂ))
  obtain ⟨ω, hω_st, hnot_sym, _⟩ := exists_state_not_in_deFinetti (α := Fin 2)
  exact ⟨ω, hω_st, fun hmem ↦ hnot_sym hmem.2⟩
end BaseCaseAndSharpness

end CStarAlgebra
