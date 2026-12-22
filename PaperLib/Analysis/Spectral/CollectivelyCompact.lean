module

public import PaperLib.Analysis.Spectral.CompactPerturbation
public import PaperLib.Analysis.Spectral.RieszProjection.SimplePole
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import TauCeti.Analysis.Normed.Module.Complexification

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Ascoli
import TauCeti.Analysis.Normed.Algebra.GelfandRadius
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence

/-!
# Collectively Compact Operators and Anselone Spectral Convergence

Anselone's theory of collectively compact operator sets and strong operator convergence on Banach
spaces: pooled unit-ball precompactness, uniform boundedness, closure/ideal stability, product norm
convergence, uniform resolvent stability on compact subsets of `resolventSet ℂ A₀` (covering both
`0 ∈ resolventSet ℂ A₀` and `0 ∉ K`), upper semicontinuity of spectra, conservation of Riesz
projection ranks and algebraic multiplicities away from `0`, continuity of `gelfandRadius` (over
`ℂ` and `ℝ`), and concrete `ℓ²(ℕ, ℂ)` positive and sharpness witnesses.

## Main declarations

* `IsCollectivelyCompact`, `isCollectivelyCompact_iff`, `isCollectivelyCompact_singleton_iff`,
  `IsCollectivelyCompact.uniformBounded`, `.isCompactOperator`, `.closure`, `.comp_left`,
  `.comp_bounded_right`, `.isCompactOperator_limit`, `.complexify`.
* `tendsto_norm_sub_comp_of_isCompactOperator`, `tendsto_norm_sub_comp_self`,
  `tendsto_norm_sub_comp`, `tendsto_norm_sub_sq`.
* `eventually_subset_resolventSet_of_isCollectivelyCompact`,
  `eventually_norm_resolvent_le_of_isCollectivelyCompact`,
  `eventually_norm_resolvent_sub_apply_lt_of_isCollectivelyCompact`,
  `eventually_spectrum_subset_of_isOpen`, `eventually_isSpectralCycle_of_isCollectivelyCompact`.
* `tendsto_rieszProjection_apply_of_isCollectivelyCompact`,
  `eventually_finrank_range_rieszProjection_eq`, `range_rieszProjection_eq_generalizedEigenspace`,
  `finrank_range_pointRieszProjection_eq_algebraicMultiplicity`,
  `finrank_range_rieszProjection_eq_sum_algebraicMultiplicity`,
  `eventually_sum_algebraicMultiplicity_ball_eq`, `eventually_exists_mem_spectrum_ball`,
  `tendsto_gelfandRadius_of_isCollectivelyCompact`,
  `tendsto_gelfandRadius_real_of_isCollectivelyCompact`.
* `anselonePosSeq`, `anselonePosLim`, `anseloneNegSeq`,
  `anselone_positive_l2_witness`, `anselone_negative_l2_witness`.

## References

* Jean-François Delmas, Dylan Dronnier, Pierre-André Zitt, *The effective reproduction number:
  convexity, concavity and invariance*, arXiv:2211.11862 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Complex Filter Metric Set Topology TauCeti TauCeti.Contour
open scoped BigOperators ENNReal Interval NNReal Real

namespace ContinuousLinearMap

/-! ## 1. Collectively Compact Operator Sets -/

section Basic

variable {𝕜 E F : Type*} [Semiring 𝕜]
  [SeminormedAddCommGroup E] [Module 𝕜 E] [SeminormedAddCommGroup F] [Module 𝕜 F]

/-- A set `ℱ` of continuous linear maps `E →L[𝕜] F` is **collectively compact** if the pooled
image `⋃ T ∈ ℱ, T '' Metric.closedBall 0 1` of the closed unit ball is totally bounded in `F`. -/
def IsCollectivelyCompact (ℱ : Set (E →L[𝕜] F)) : Prop :=
  TotallyBounded (⋃ T ∈ ℱ, (T : E → F) '' Metric.closedBall 0 1)

@[grind =]
theorem isCollectivelyCompact_iff (ℱ : Set (E →L[𝕜] F)) :
    IsCollectivelyCompact ℱ ↔ TotallyBounded (⋃ T ∈ ℱ, (T : E → F) '' Metric.closedBall 0 1) :=
  Iff.rfl

@[simp]
theorem isCollectivelyCompact_empty : IsCollectivelyCompact (∅ : Set (E →L[𝕜] F)) := by
  simp [IsCollectivelyCompact]

/-- Any subset of a collectively compact operator set is collectively compact. -/
theorem IsCollectivelyCompact.mono {ℱ 𝒢 : Set (E →L[𝕜] F)}
    (hℱ : IsCollectivelyCompact ℱ) (hsub : 𝒢 ⊆ ℱ) : IsCollectivelyCompact 𝒢 :=
  hℱ.subset (iUnion₂_mono' fun T hT ↦ ⟨T, hsub hT, Subset.rfl⟩)

/-- The union of two collectively compact operator sets is collectively compact. -/
theorem IsCollectivelyCompact.union {ℱ 𝒢 : Set (E →L[𝕜] F)}
    (hℱ : IsCollectivelyCompact ℱ) (h𝒢 : IsCollectivelyCompact 𝒢) :
    IsCollectivelyCompact (ℱ ∪ 𝒢) := by
  rw [isCollectivelyCompact_iff] at hℱ h𝒢 ⊢
  rw [show (⋃ T ∈ ℱ ∪ 𝒢, (T : E → F) '' Metric.closedBall 0 1) =
      (⋃ T ∈ ℱ, (T : E → F) '' Metric.closedBall 0 1) ∪
        (⋃ T ∈ 𝒢, (T : E → F) '' Metric.closedBall 0 1) from
    (by ext y; simp [or_and_right, exists_or])]
  exact hℱ.union h𝒢

@[simp]
theorem isCollectivelyCompact_union_iff (ℱ 𝒢 : Set (E →L[𝕜] F)) :
    IsCollectivelyCompact (ℱ ∪ 𝒢) ↔ IsCollectivelyCompact ℱ ∧ IsCollectivelyCompact 𝒢 :=
  ⟨fun h ↦ ⟨h.mono subset_union_left, h.mono subset_union_right⟩, fun ⟨h1, h2⟩ ↦ h1.union h2⟩

/-- Any finite union of collectively compact operator sets is collectively compact. -/
theorem isCollectivelyCompact_biUnion {ι : Type*} {s : Set ι} (hs : s.Finite)
    {ℱ : ι → Set (E →L[𝕜] F)} (hℱ : ∀ i ∈ s, IsCollectivelyCompact (ℱ i)) :
    IsCollectivelyCompact (⋃ i ∈ s, ℱ i) := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert a s _ _ ih =>
    rw [biUnion_insert, isCollectivelyCompact_union_iff]
    exact ⟨hℱ a (mem_insert a s), ih fun i hi ↦ hℱ i (mem_insert_of_mem a hi)⟩

/-- Any indexed union over a finite type of collectively compact sets is collectively compact. -/
theorem isCollectivelyCompact_iUnion {ι : Type*} [Finite ι] {ℱ : ι → Set (E →L[𝕜] F)}
    (hℱ : ∀ i, IsCollectivelyCompact (ℱ i)) : IsCollectivelyCompact (⋃ i, ℱ i) := by
  simpa using isCollectivelyCompact_biUnion finite_univ fun i _ ↦ hℱ i

/-- The pooled closed-unit-ball image of a collectively compact operator set is bounded. -/
theorem IsCollectivelyCompact.isBounded_image_closedBall {ℱ : Set (E →L[𝕜] F)}
    (hℱ : IsCollectivelyCompact ℱ) :
    Bornology.IsBounded (⋃ T ∈ ℱ, (T : E → F) '' Metric.closedBall 0 1) := hℱ.isBounded

end Basic

section NormedBasic

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma totallyBounded_prod_set {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {s : Set α} {t : Set β} (hs : TotallyBounded s) (ht : TotallyBounded t) :
    TotallyBounded (s ×ˢ t) := by
  rw [Metric.totallyBounded_iff] at hs ht ⊢; intro ε hε
  obtain ⟨u, huf, hu⟩ := hs ε hε; obtain ⟨v, hvf, hv⟩ := ht ε hε
  refine ⟨u ×ˢ v, huf.prod hvf, fun ⟨a, b⟩ ⟨ha, hb⟩ ↦ ?_⟩
  obtain ⟨a₀, ha₀, hda⟩ := mem_iUnion₂.mp (hu ha); obtain ⟨b₀, hb₀, hdb⟩ := mem_iUnion₂.mp (hv hb)
  exact mem_iUnion₂.mpr ⟨(a₀, b₀), ⟨ha₀, hb₀⟩,
    by simpa [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using ⟨hda, hdb⟩⟩

/-- A collectively compact operator set maps every closed ball `Metric.closedBall 0 r` into a
totally bounded set. -/
theorem IsCollectivelyCompact.totallyBounded_image_closedBall {ℱ : Set (E →L[𝕜] F)}
    (hℱ : IsCollectivelyCompact ℱ) (r : ℝ) :
    TotallyBounded (⋃ T ∈ ℱ, (T : E → F) '' Metric.closedBall 0 r) := by
  rcases le_or_gt r 0 with hr | hr
  · refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ⟨{0}, finite_singleton 0, fun y hy ↦ ?_⟩
    obtain ⟨T, _, x, hx, rfl⟩ := mem_iUnion₂.mp hy
    simpa [dist_zero_right] using ((T.le_opNorm x).trans (mul_nonpos_of_nonneg_of_nonpos
      (norm_nonneg T) ((mem_closedBall_zero_iff.mp hx).trans hr))).trans_lt hε
  · obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt r hc
    have hcn : (0 : ℝ) < ‖c ^ n‖ := by rw [norm_pow]; exact pow_pos (zero_lt_one.trans hc) n
    refine (hℱ.image (uniformContinuous_const_smul (c ^ n))).subset fun y hy ↦ ?_
    obtain ⟨T, hT, x, hx, rfl⟩ := mem_iUnion₂.mp hy
    refine ⟨T ((c ^ n)⁻¹ • x), mem_biUnion hT ⟨(c ^ n)⁻¹ • x, ?_, rfl⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv]
      exact (mul_le_mul_of_nonneg_left ((mem_closedBall_zero_iff.mp hx).trans hn.le)
        (by positivity)).trans_eq (by rw [← norm_pow]; exact inv_mul_cancel₀ hcn.ne')
    · dsimp only; rw [← map_smul, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mp hcn), one_smul]

/-- Every collectively compact set of continuous linear maps is uniformly norm-bounded. -/
theorem IsCollectivelyCompact.uniformBounded {ℱ : Set (E →L[𝕜] F)}
    (hℱ : IsCollectivelyCompact ℱ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ ℱ, ‖T‖ ≤ C := by
  obtain ⟨R, hR⟩ := hℱ.isBounded_image_closedBall.subset_closedBall (0 : F)
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜; have hc₀ : 0 < ‖c‖ := zero_lt_one.trans hc
  refine ⟨max R 0 * ‖c‖, by positivity, fun T hT ↦
    opNorm_le_of_shell one_pos (by positivity) hc fun x _ hx ↦ ?_⟩
  have hxmem := mem_closedBall_zero_iff.mp
    (hR (mem_biUnion hT ⟨x, mem_closedBall_zero_iff.mpr hx.le, rfl⟩))
  exact (hxmem.trans (le_max_left R 0)).trans <|
    (show max R 0 = max R 0 * ‖c‖ * (1 / ‖c‖) by field_simp [hc₀.ne']).trans_le (by gcongr)

/-- **Banach–Steinhaus uniform boundedness** for a strongly convergent sequence of continuous
linear maps on a Banach space. -/
theorem uniformBounded_of_tendsto_atTop [CompleteSpace E] {A : ℕ → E →L[𝕜] F} {A₀ : E →L[𝕜] F}
    (hlim : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (A₀ x))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖A n‖ ≤ C := by
  have hpt : ∀ x, ∃ C, ∀ n, ‖A n x‖ ≤ C := fun x ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlim x) 1 one_pos
    let s : Finset ℝ := insert (‖A₀ x‖ + 1) ((Finset.range N).image fun n ↦ ‖A n x‖)
    refine ⟨s.max' (Finset.insert_nonempty _ _), fun n ↦ ?_⟩
    by_cases hn : n < N
    · exact Finset.le_max' s _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)))
    · have : ‖A n x - A₀ x‖ < 1 := by simpa [dist_eq_norm] using hN n (not_lt.mp hn)
      exact (((congrArg norm (by abel : A n x = (A n x - A₀ x) + A₀ x)).trans_le
        (norm_add_le _ _)).trans (by linarith)).trans
        (Finset.le_max' s _ (Finset.mem_insert_self _ _))
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  exact ⟨max C 0, le_max_right C 0, fun n ↦ (hC n).trans (le_max_left C 0)⟩

/-- Every member of a collectively compact operator set into a complete space is a compact
operator. -/
theorem IsCollectivelyCompact.isCompactOperator [CompleteSpace F] {ℱ : Set (E →L[𝕜] F)}
    (hℱ : IsCollectivelyCompact ℱ) {T : E →L[𝕜] F} (hT : T ∈ ℱ) : IsCompactOperator T :=
  (isCompactOperator_iff_totallyBounded_image_closedBall (T : E →ₗ[𝕜] F) one_pos).mpr
    (hℱ.subset fun _ hy ↦ mem_biUnion hT hy)

@[simp]
theorem isCollectivelyCompact_singleton_iff [CompleteSpace F] (T : E →L[𝕜] F) :
    IsCollectivelyCompact ({T} : Set (E →L[𝕜] F)) ↔ IsCompactOperator T := by
  rw [isCollectivelyCompact_iff, biUnion_singleton]
  exact (isCompactOperator_iff_totallyBounded_image_closedBall (T : E →ₗ[𝕜] F) one_pos).symm

@[simp]
theorem isCollectivelyCompact_insert_iff [CompleteSpace F] (T : E →L[𝕜] F) (ℱ : Set (E →L[𝕜] F)) :
    IsCollectivelyCompact (insert T ℱ) ↔ IsCompactOperator T ∧ IsCollectivelyCompact ℱ := by
  rw [insert_eq, isCollectivelyCompact_union_iff, isCollectivelyCompact_singleton_iff]

/-- The operator-norm closure of a collectively compact set is collectively compact. -/
theorem IsCollectivelyCompact.closure {ℱ : Set (E →L[𝕜] F)} (hℱ : IsCollectivelyCompact ℱ) :
    IsCollectivelyCompact (_root_.closure ℱ) := by
  rw [isCollectivelyCompact_iff, Metric.totallyBounded_iff]; intro ε hε
  obtain ⟨t, htfin, ht⟩ := Metric.totallyBounded_iff.mp hℱ (ε / 2) (half_pos hε)
  refine ⟨t, htfin, fun y hy ↦ ?_⟩; obtain ⟨S, hScl, x, hx, rfl⟩ := mem_iUnion₂.mp hy
  obtain ⟨T, hT, hST⟩ := Metric.mem_closure_iff.mp hScl (ε / 2) (half_pos hε)
  obtain ⟨z, hz, hTz⟩ := mem_iUnion₂.mp (ht (mem_biUnion hT ⟨x, hx, rfl⟩))
  refine mem_iUnion₂.mpr ⟨z, hz, ?_⟩; rw [Metric.mem_ball, dist_eq_norm] at hTz ⊢
  have hdiff : ‖S x - T x‖ < ε / 2 := ((S - T).le_opNorm x).trans_lt <|
    (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hx)).trans_lt
      (by rwa [← dist_eq_norm])
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (add_lt_add hdiff hTz)).trans_eq
    (add_halves ε)

/-- Postcomposing a collectively compact set by a fixed bounded operator preserves collective
compactness. -/
theorem IsCollectivelyCompact.comp_left {G : Type*} [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    {ℱ : Set (E →L[𝕜] F)} (hℱ : IsCollectivelyCompact ℱ) (S : F →L[𝕜] G) :
    IsCollectivelyCompact ((fun T : E →L[𝕜] F ↦ S.comp T) '' ℱ) := by
  refine (hℱ.image S.uniformContinuous).subset fun y hy ↦ ?_
  obtain ⟨_, ⟨T, hT, rfl⟩, x, hx, rfl⟩ := mem_iUnion₂.mp hy
  exact ⟨T x, mem_biUnion hT ⟨x, hx, rfl⟩, rfl⟩

/-- Precomposing a collectively compact set on the right by any norm-bounded set of operators
yields a collectively compact set. -/
theorem IsCollectivelyCompact.comp_bounded_right {D : Type*} [SeminormedAddCommGroup D]
    [NormedSpace 𝕜 D] {ℱ : Set (E →L[𝕜] F)} {𝒢 : Set (D →L[𝕜] E)}
    (hℱ : IsCollectivelyCompact ℱ) (h𝒢 : ∃ C : ℝ, ∀ S ∈ 𝒢, ‖S‖ ≤ C) :
    IsCollectivelyCompact {R : D →L[𝕜] F | ∃ T ∈ ℱ, ∃ S ∈ 𝒢, R = T.comp S} := by
  obtain ⟨C, hC⟩ := h𝒢
  refine (hℱ.totallyBounded_image_closedBall (max C 0)).subset fun y hy ↦ ?_
  obtain ⟨R, ⟨T, hT, S, hS, rfl⟩, x, hx, rfl⟩ := mem_iUnion₂.mp hy
  exact mem_biUnion hT ⟨S x, mem_closedBall_zero_iff.mpr <| (S.le_opNorm x).trans <|
    (mul_le_mul ((hC S hS).trans (le_max_left C 0)) (mem_closedBall_zero_iff.mp hx)
      (norm_nonneg _) (le_max_right C 0)).trans_eq (mul_one _), rfl⟩

/-- Pointwise sum of two collectively compact operator sets is collectively compact. -/
theorem IsCollectivelyCompact.add {ℱ 𝒢 : Set (E →L[𝕜] F)}
    (hℱ : IsCollectivelyCompact ℱ) (h𝒢 : IsCollectivelyCompact 𝒢) :
    IsCollectivelyCompact {R : E →L[𝕜] F | ∃ T ∈ ℱ, ∃ S ∈ 𝒢, R = T + S} := by
  refine ((totallyBounded_prod_set hℱ h𝒢).image uniformContinuous_add).subset fun y hy ↦ ?_
  obtain ⟨R, ⟨T, hT, S, hS, rfl⟩, x, hx, rfl⟩ := mem_iUnion₂.mp hy
  exact ⟨(T x, S x), ⟨mem_biUnion hT ⟨x, hx, rfl⟩, mem_biUnion hS ⟨x, hx, rfl⟩⟩, rfl⟩

/-- If a net/filter of operators is collectively compact on `s ∈ l` (`l.NeBot`) and converges
strongly to `A₀` into a complete space, then `A₀` is compact and `insert A₀ (A '' s)` is
collectively compact. -/
theorem IsCollectivelyCompact.isCompactOperator_limit [CompleteSpace F] {ι : Type*}
    {l : Filter ι} [l.NeBot] {A : ι → E →L[𝕜] F} {A₀ : E →L[𝕜] F} {s : Set ι}
    (hs : s ∈ l) (hA : IsCollectivelyCompact (A '' s))
    (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x))) :
    IsCompactOperator A₀ ∧ IsCollectivelyCompact (insert A₀ (A '' s)) := by
  have hsub : (A₀ : E → F) '' Metric.closedBall 0 1 ⊆
      _root_.closure (⋃ T ∈ A '' s, (T : E → F) '' Metric.closedBall 0 1) := by
    rintro _ ⟨x, hx, rfl⟩; refine mem_closure_of_tendsto (hlim x) ?_
    filter_upwards [hs] with i hi; exact mem_biUnion (mem_image_of_mem A hi) ⟨x, hx, rfl⟩
  have hA₀ : IsCompactOperator A₀ :=
    (isCompactOperator_iff_totallyBounded_image_closedBall (A₀ : E →ₗ[𝕜] F) one_pos).mpr
      ((TotallyBounded.closure hA).subset hsub)
  exact ⟨hA₀, (isCollectivelyCompact_insert_iff A₀ (A '' s)).mpr ⟨hA₀, hA⟩⟩

end NormedBasic

section ComplexificationLift
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
/-- Complexification preserves collective compactness of real operator sets. -/
theorem IsCollectivelyCompact.complexify {ℱ : Set (X →L[ℝ] Y)} (hℱ : IsCollectivelyCompact ℱ) :
    IsCollectivelyCompact (ContinuousLinearMap.complexify '' ℱ) := by
  refine ((totallyBounded_prod_set hℱ hℱ).image
    (Complexification.equivProd Y).symm.toContinuousLinearMap.uniformContinuous).subset ?_
  intro w hw; obtain ⟨_, ⟨T, hT, rfl⟩, z, hz, rfl⟩ := mem_iUnion₂.mp hw
  rw [mem_closedBall_zero_iff] at hz
  exact ⟨(T z.re, T z.im),
    ⟨mem_biUnion hT ⟨z.re, mem_closedBall_zero_iff.mpr ((Complexification.norm_re_le z).trans hz),
      rfl⟩,
     mem_biUnion hT ⟨z.im, mem_closedBall_zero_iff.mpr ((Complexification.norm_im_le z).trans hz),
      rfl⟩⟩,
    Complexification.ext (by simp) (by simp)⟩
end ComplexificationLift

/-! ## 2. Core Anselone Product Convergence -/

section ProductConvergence
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private theorem tendstoUniformly_on_compact_of_eventually_norm_le {ι : Type*} {l : Filter ι}
    {B : ι → E →L[𝕜] F} {s : Set ι} (hs : s ∈ l) {C : ℝ} (hB : ∀ i ∈ s, ‖B i‖ ≤ C)
    (hlim : ∀ x, Tendsto (fun i ↦ B i x) l (𝓝 0)) {K : Set E} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, i ∈ s ∧ ∀ y ∈ K, ‖B i y‖ < ε := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let B' : ι → E →L[𝕜] F := fun i ↦ if i ∈ s then B i else 0
  have hB' : ∀ i, ‖B' i‖ ≤ max C 0 := fun i ↦
    if hi : i ∈ s then by simpa [B', hi] using (hB i hi).trans (le_max_left C 0)
    else by simp [B', hi]
  have hequi : Equicontinuous (fun i (y : K) ↦ B' i y) :=
    (LipschitzWith.uniformEquicontinuous (fun i (y : K) ↦ B' i y) (max C 0).toNNReal fun i ↦
      LipschitzWith.of_dist_le_mul fun x y ↦ ((B' i).lipschitzWith.dist_le_mul (x : E) y).trans
        (mul_le_mul_of_nonneg_right ((hB' i).trans (Real.le_coe_toNNReal (max C 0)))
          dist_nonneg)).equicontinuous
  have hunif : TendstoUniformly (fun i (y : K) ↦ B' i y) (fun _ ↦ (0 : F)) l :=
    UniformFun.tendsto_iff_tendstoUniformly.mp
      ((Equicontinuous.tendsto_uniformFun_iff_pi hequi l (fun _ ↦ (0 : F))).mpr
        (tendsto_pi_nhds.mpr fun y ↦
          (hlim y).congr' (by filter_upwards [hs] with i hi; simp [B', hi])))
  filter_upwards [hs, Metric.tendstoUniformly_iff.mp hunif ε hε] with i hi hiu
  refine ⟨hi, fun y hy ↦ ?_⟩; have hlt := hiu ⟨y, hy⟩
  rw [dist_eq_norm, zero_sub, norm_neg] at hlt; simpa [B', hi] using hlt

private theorem tendsto_norm_comp_zero_of_eventually_norm_le {ι D : Type*}
    [NormedAddCommGroup D] [NormedSpace 𝕜 D] {l : Filter ι}
    {B : ι → E →L[𝕜] F} {s : Set ι} (hs : s ∈ l) {C : ℝ} (hB : ∀ i ∈ s, ‖B i‖ ≤ C)
    (hlim : ∀ x, Tendsto (fun i ↦ B i x) l (𝓝 0))
    {K : D →L[𝕜] E} (hK : IsCompactOperator K) : Tendsto (fun i ↦ ‖B i ∘L K‖) l (𝓝 0) := by
  classical
  let B' : ι → E →L[𝕜] F := fun i ↦ if i ∈ s then B i else 0
  have hB' : ∀ i, ‖B' i‖ ≤ max C 0 := fun i ↦
    if hi : i ∈ s then by simpa [B', hi] using (hB i hi).trans (le_max_left C 0)
    else by simp [B', hi]
  have hcomp := (tendsto_comp_zero_of_isCompactOperator hB'
    (fun x ↦ (hlim x).congr' (by filter_upwards [hs] with i hi; simp [B', hi])) K hK).norm
  rw [norm_zero] at hcomp; exact hcomp.congr' (by filter_upwards [hs] with i hi; simp [B', hi])

/-- **Anselone fixed-compact-right product convergence (on `s ∈ l`):** `‖(A i - A₀) * B‖ → 0`. -/
theorem tendsto_norm_sub_comp_of_isCompactOperator_of_mem {ι : Type*} {l : Filter ι}
    {A : ι → E →L[𝕜] E} {A₀ : E →L[𝕜] E} {s : Set ι} (hs : s ∈ l)
    (hA : IsCollectivelyCompact (A '' s)) (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x)))
    {B : E →L[𝕜] E} (hB : IsCompactOperator B) :
    Tendsto (fun i ↦ ‖(A i - A₀) * B‖) l (𝓝 0) :=
  let ⟨_, _, hC⟩ := hA.uniformBounded
  tendsto_norm_comp_zero_of_eventually_norm_le hs
    (fun i hi ↦ (norm_sub_le (A i) A₀).trans (add_le_add (hC (A i) (mem_image_of_mem A hi)) le_rfl))
    (fun x ↦ by simpa using (hlim x).sub_const (A₀ x)) hB

/-- **Anselone fixed-compact-right product convergence:** `‖(A i - A₀) * B‖ → 0` for compact `B`. -/
theorem tendsto_norm_sub_comp_of_isCompactOperator {ι : Type*} {l : Filter ι}
    {A : ι → E →L[𝕜] E} {A₀ : E →L[𝕜] E}
    (hA : IsCollectivelyCompact (Set.range A)) (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x)))
    {B : E →L[𝕜] E} (hB : IsCompactOperator B) : Tendsto (fun i ↦ ‖(A i - A₀) * B‖) l (𝓝 0) :=
  tendsto_norm_sub_comp_of_isCompactOperator_of_mem univ_mem (by simpa using hA) hlim hB

/-- **Anselone self-product convergence (eventually-on-`s` form):** `‖(A i - A₀) * A₀‖ → 0`. -/
theorem tendsto_norm_sub_comp_self_of_mem {ι : Type*} {l : Filter ι}
    {A : ι → E →L[𝕜] E} {A₀ : E →L[𝕜] E} {s : Set ι} (hs : s ∈ l)
    (hA : IsCollectivelyCompact (A '' s)) (hA₀ : IsCompactOperator A₀)
    (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x))) :
    Tendsto (fun i ↦ ‖(A i - A₀) * A₀‖) l (𝓝 0) :=
  tendsto_norm_sub_comp_of_isCompactOperator_of_mem hs hA hlim hA₀

/-- **Anselone self-product convergence:** `‖(A i - A₀) * A₀‖ → 0`. -/
theorem tendsto_norm_sub_comp_self {ι : Type*} {l : Filter ι}
    {A : ι → E →L[𝕜] E} {A₀ : E →L[𝕜] E}
    (hA : IsCollectivelyCompact (Set.range A)) (hA₀ : IsCompactOperator A₀)
    (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x))) :
    Tendsto (fun i ↦ ‖(A i - A₀) * A₀‖) l (𝓝 0) :=
  tendsto_norm_sub_comp_of_isCompactOperator hA hlim hA₀

section CompleteProduct
variable [CompleteSpace E]
/-- **Anselone moving-product convergence (eventually-on-`s` form):** `‖(A i - A₀) * A i‖ → 0`. -/
theorem tendsto_norm_sub_comp_of_mem {ι : Type*} {l : Filter ι}
    {A : ι → E →L[𝕜] E} {A₀ : E →L[𝕜] E} {s : Set ι} (hs : s ∈ l)
    (hA : IsCollectivelyCompact (A '' s)) (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x))) :
    Tendsto (fun i ↦ ‖(A i - A₀) * A i‖) l (𝓝 0) := by
  let K : Set E := _root_.closure (⋃ T ∈ A '' s, (T : E → E) '' Metric.closedBall 0 1)
  have hK : IsCompact K := (TotallyBounded.closure hA).isCompact_of_isClosed isClosed_closure
  obtain ⟨C₀, -, hCA⟩ := hA.uniformBounded; rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜; have hc₀ : 0 < ‖c‖ := zero_lt_one.trans hc
  have hunif := tendstoUniformly_on_compact_of_eventually_norm_le hs (B := fun i ↦ A i - A₀)
    (C := C₀ + ‖A₀‖)
    (fun i hi ↦ (norm_sub_le (A i) A₀).trans
      (add_le_add (hCA (A i) (mem_image_of_mem A hi)) le_rfl))
    (fun x ↦ by simpa using (hlim x).sub_const (A₀ x)) hK (div_pos (half_pos hε) hc₀)
  filter_upwards [hunif] with i ⟨hi, hiu⟩; rw [dist_zero_right, norm_norm]
  refine lt_of_le_of_lt (opNorm_le_of_shell one_pos (half_pos hε).le hc fun x _ hx ↦ ?_)
    (half_lt_self hε)
  have hAx : A i x ∈ K :=
    subset_closure (mem_biUnion (mem_image_of_mem A hi) ⟨x, mem_closedBall_zero_iff.mpr hx.le, rfl⟩)
  exact ((hiu (A i x) hAx).le.trans_eq (div_eq_mul_one_div (ε / 2) ‖c‖)).trans (by gcongr)

/-- **Anselone moving-product convergence:** `‖(A i - A₀) * A i‖ → 0`. -/
theorem tendsto_norm_sub_comp {ι : Type*} {l : Filter ι}
    {A : ι → E →L[𝕜] E} {A₀ : E →L[𝕜] E}
    (hA : IsCollectivelyCompact (Set.range A))
    (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x))) :
    Tendsto (fun i ↦ ‖(A i - A₀) * A i‖) l (𝓝 0) :=
  tendsto_norm_sub_comp_of_mem univ_mem (by simpa using hA) hlim

/-- **Anselone squared-difference norm convergence (on `s ∈ l`):** `‖(A i - A₀) ^ 2‖ → 0`. -/
theorem tendsto_norm_sub_sq_of_mem {ι : Type*} {l : Filter ι}
    {A : ι → E →L[𝕜] E} {A₀ : E →L[𝕜] E} {s : Set ι} (hs : s ∈ l)
    (hA : IsCollectivelyCompact (A '' s)) (hA₀ : IsCompactOperator A₀)
    (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x))) :
    Tendsto (fun i ↦ ‖(A i - A₀) ^ 2‖) l (𝓝 0) :=
  squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun i ↦ by rw [sq, mul_sub]; exact norm_sub_le ((A i - A₀) * A i) ((A i - A₀) * A₀))
    ((add_zero (0 : ℝ)) ▸ (tendsto_norm_sub_comp_of_mem hs hA hlim).add
      (tendsto_norm_sub_comp_self_of_mem hs hA hA₀ hlim))

/-- **Anselone squared-difference norm convergence:** `‖(A i - A₀) ^ 2‖ → 0`. -/
theorem tendsto_norm_sub_sq {ι : Type*} {l : Filter ι}
    {A : ι → E →L[𝕜] E} {A₀ : E →L[𝕜] E}
    (hA : IsCollectivelyCompact (Set.range A)) (hA₀ : IsCompactOperator A₀)
    (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x))) :
    Tendsto (fun i ↦ ‖(A i - A₀) ^ 2‖) l (𝓝 0) :=
  tendsto_norm_sub_sq_of_mem univ_mem (by simpa using hA) hA₀ hlim
end CompleteProduct
end ProductConvergence

/-! ## 3. Resolvent Stability and Spectral Upper Semicontinuity -/

section ResolventStability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma resolvent_sub_resolvent_eq' {A B : E →L[ℂ] E} {z : ℂ}
    (hzA : z ∈ resolventSet ℂ A) (hzB : z ∈ resolventSet ℂ B) :
    resolvent A z - resolvent B z = resolvent A z * (A - B) * resolvent B z := by
  have h1 : resolvent A z * (algebraMap ℂ (E →L[ℂ] E) z - A) = 1 :=
    (spectrum.resolvent_eq hzA).symm ▸ hzA.val_inv_mul
  have h2 : (algebraMap ℂ (E →L[ℂ] E) z - B) * resolvent B z = 1 :=
    (spectrum.resolvent_eq hzB).symm ▸ hzB.mul_val_inv
  symm; rw [show A - B = (algebraMap ℂ (E →L[ℂ] E) z - B) -
    (algebraMap ℂ (E →L[ℂ] E) z - A) by abel, mul_sub, sub_mul, mul_assoc (resolvent A z),
    h2, mul_one, h1, one_mul]

private lemma continuousOn_resolvent_of_subset' {A : E →L[ℂ] E} {S : Set ℂ}
    (hS : S ⊆ resolventSet ℂ A) : ContinuousOn (resolvent A) S :=
  ((A.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono
    fun z hz ↦ (mem_continuousResolventSet_toPMap_top_iff A z).mpr (hS hz)).congr
    fun _ hz ↦ (resolvent_toPMap_top A (hS hz)).symm

omit [CompleteSpace E] in
private lemma finiteDimensional_of_isCompactOperator_of_zero_mem_resolventSet
    {A₀ : E →L[ℂ] E} (hA₀ : IsCompactOperator A₀) (h0 : (0 : ℂ) ∈ resolventSet ℂ A₀) :
    FiniteDimensional ℂ E := by
  have hunit : IsUnit A₀ := by
    change IsUnit (algebraMap ℂ (E →L[ℂ] E) 0 - A₀) at h0
    rwa [map_zero, zero_sub, IsUnit.neg_iff] at h0
  exact FiniteDimensional.of_isCompactOperator_id
    (show IsCompactOperator ((1 : E →L[ℂ] E) : E → E) from hunit.mul_val_inv.symm ▸ hA₀.mul_right _)

omit [CompleteSpace E] in
private lemma tendsto_of_strong_of_finiteDimensional {ι : Type*} {l : Filter ι}
    [FiniteDimensional ℂ E] {A : ι → E →L[ℂ] E} {A₀ : E →L[ℂ] E}
    (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x))) : Tendsto A l (𝓝 A₀) := by
  let b := Module.finBasis ℂ E; let coordL : Fin (Module.finrank ℂ E) → E →L[ℂ] ℂ :=
    fun j ↦ { toLinearMap := b.coord j, cont := LinearMap.continuous_of_finiteDimensional _ }
  have hsum : Tendsto (fun i ↦ ∑ j, ‖coordL j‖ * ‖A i (b j) - A₀ (b j)‖) l (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun j _ ↦
      Tendsto.const_mul ‖coordL j‖ (tendsto_iff_norm_sub_tendsto_zero.mp (hlim (b j)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ opNorm_le_bound _
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun x ↦ ?_) hsum
  calc ‖(A i - A₀) x‖
      = ‖∑ j, coordL j x • (A i (b j) - A₀ (b j))‖ := by
        conv_lhs => rw [show x = ∑ j, coordL j x • b j by simp [coordL], map_sum]
        exact congrArg norm (Finset.sum_congr rfl fun j _ ↦ by simp)
    _ ≤ ∑ j, ‖coordL j x‖ * ‖A i (b j) - A₀ (b j)‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_smul _ _)
    _ ≤ (∑ j, ‖coordL j‖ * ‖A i (b j) - A₀ (b j)‖) * ‖x‖ := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦
          ((mul_le_mul_of_nonneg_right ((coordL j).le_opNorm x) (norm_nonneg _)).trans_eq (by ring))

private lemma norm_inv_one_sub_le_two {B : E →L[ℂ] E} (hB : ‖B‖ ≤ 1 / 2) :
    IsUnit (1 - B) ∧ ‖(↑((isUnit_one_sub_of_norm_lt_one
        (hB.trans_lt (by norm_num))).unit⁻¹) : E →L[ℂ] E)‖ ≤ 2 := by
  have hu := isUnit_one_sub_of_norm_lt_one (hB.trans_lt (by norm_num))
  set U : E →L[ℂ] E := ↑(hu.unit⁻¹)
  have hmul : (1 - B) * U = 1 := hu.mul_val_inv; rw [sub_mul, one_mul] at hmul
  have hU_norm : ‖U‖ ≤ ‖(1 : E →L[ℂ] E)‖ + (1 / 2) * ‖U‖ :=
    (congrArg norm (eq_add_of_sub_eq hmul)).trans_le <| (norm_add_le _ _).trans <|
      add_le_add le_rfl ((norm_mul_le B U).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg U)))
  have hone : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := norm_id_le
  exact ⟨hu, by linarith⟩

private lemma isUnit_sub_of_sq_norm_le {V : E →L[ℂ] E} (hV : ‖V ^ 2‖ ≤ 1 / 2) :
    IsUnit (1 - V) ∧ ∀ hu : IsUnit (1 - V), ‖(↑(hu.unit⁻¹) : E →L[ℂ] E)‖ ≤ 2 * (1 + ‖V‖) := by
  obtain ⟨hu2, hnorm2⟩ := norm_inv_one_sub_le_two (B := V ^ 2) hV
  set W : E →L[ℂ] E := ↑(hu2.unit⁻¹)
  have hW_right : (1 - V) * ((1 + V) * W) = 1 := by
    rw [← mul_assoc, show (1 - V) * (1 + V) = 1 - V ^ 2 by
      rw [sub_mul, one_mul, mul_add, mul_one, ← sq]; abel]; exact hu2.mul_val_inv
  have hW_left : (W * (1 + V)) * (1 - V) = 1 := by
    rw [mul_assoc, show (1 + V) * (1 - V) = 1 - V ^ 2 by
      rw [add_mul, one_mul, mul_sub, mul_one, ← sq]; abel]; exact hu2.val_inv_mul
  refine ⟨⟨⟨1 - V, (1 + V) * W, hW_right,
      (left_inv_eq_right_inv hW_left hW_right).symm ▸ hW_left⟩, rfl⟩, fun hu' ↦ ?_⟩
  rw [left_inv_eq_right_inv hu'.val_inv_mul hW_right]
  have hone : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := norm_id_le
  exact ((norm_mul_le _ _).trans <|
    mul_le_mul (norm_add_le _ _) hnorm2 (norm_nonneg _) (by positivity)).trans (by linarith)

omit [CompleteSpace E] in
private lemma resolvent_eq_of_isUnit_sub_mul {A A₀ : E →L[ℂ] E} {z : ℂ}
    (hz₀ : z ∈ resolventSet ℂ A₀) (hu : IsUnit (1 - (A - A₀) * resolvent A₀ z)) :
    z ∈ resolventSet ℂ A ∧ resolvent A z = resolvent A₀ z * (↑(hu.unit⁻¹) : E →L[ℂ] E) := by
  have hinv : resolvent A₀ z * (algebraMap ℂ (E →L[ℂ] E) z - A₀) = 1 :=
    (spectrum.resolvent_eq hz₀).symm ▸ hz₀.val_inv_mul
  have hinv2 : (algebraMap ℂ (E →L[ℂ] E) z - A₀) * resolvent A₀ z = 1 :=
    (spectrum.resolvent_eq hz₀).symm ▸ hz₀.mul_val_inv
  have hfac : (1 - (A - A₀) * resolvent A₀ z) * (algebraMap ℂ (E →L[ℂ] E) z - A₀) =
      algebraMap ℂ (E →L[ℂ] E) z - A := by rw [sub_mul, one_mul, mul_assoc, hinv, mul_one]; abel
  have hres : z ∈ resolventSet ℂ A := by
    change IsUnit (algebraMap ℂ (E →L[ℂ] E) z - A); rw [← hfac]; exact hu.mul hz₀
  refine ⟨hres, ?_⟩
  rw [spectrum.resolvent_eq hres]; refine left_inv_eq_right_inv hres.val_inv_mul ?_
  rw [← hfac, mul_assoc, ← mul_assoc (algebraMap ℂ (E →L[ℂ] E) z - A₀), hinv2, one_mul]
  exact hu.mul_val_inv

/-- **Uniform resolvent stability and boundedness (on `s ∈ l`):** on compact
`K ⊆ resolventSet ℂ A₀`, eventually `K ⊆ resolventSet ℂ (A i)` and `‖resolvent (A i) z‖ ≤ M`. -/
theorem eventually_subset_resolventSet_and_norm_resolvent_le_of_mem {ι : Type*} {l : Filter ι}
    {A : ι → E →L[ℂ] E} {A₀ : E →L[ℂ] E} {s : Set ι} (hs : s ∈ l)
    (hA : IsCollectivelyCompact (A '' s)) (hA₀ : IsCompactOperator A₀)
    (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x)))
    {K : Set ℂ} (hK : IsCompact K) (hKR : K ⊆ resolventSet ℂ A₀) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in l, K ⊆ resolventSet ℂ (A i) ∧ ∀ z ∈ K, ‖resolvent (A i) z‖ ≤ M := by
  obtain ⟨M₀_raw, hM₀_raw⟩ :=
    hK.exists_bound_of_continuousOn (continuousOn_resolvent_of_subset' hKR)
  set M₀ : ℝ := max M₀_raw 1; have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM₀ : ∀ z ∈ K, ‖resolvent A₀ z‖ ≤ M₀ := fun z hz ↦ (hM₀_raw z hz).trans (le_max_left _ _)
  by_cases h0 : (0 : ℂ) ∈ resolventSet ℂ A₀
  · have := finiteDimensional_of_isCompactOperator_of_zero_mem_resolventSet hA₀ h0
    refine ⟨2 * M₀, by positivity, ?_⟩
    filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_of_strong_of_finiteDimensional hlim)).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < (2 * M₀)⁻¹))] with i hi
    have hsub : ∀ z ∈ K, ‖(A i - A₀) * resolvent A₀ z‖ ≤ 1 / 2 := fun z hz ↦
      (norm_mul_le _ _).trans <| (mul_le_mul hi.le (hM₀ z hz) (norm_nonneg _)
        (by positivity)).trans_eq (by field_simp [hM₀_pos.ne'])
    refine ⟨fun z hz ↦ (resolvent_eq_of_isUnit_sub_mul (hKR hz)
        (norm_inv_one_sub_le_two (hsub z hz)).1).1, fun z hz ↦ ?_⟩
    obtain ⟨hu, h2⟩ := norm_inv_one_sub_le_two (hsub z hz)
    rw [(resolvent_eq_of_isUnit_sub_mul (hKR hz) hu).2]; exact (norm_mul_le _ _).trans
      ((mul_le_mul (hM₀ z hz) h2 (norm_nonneg _) hM₀_pos.le).trans_eq (mul_comm _ _))
  · have h0notK : (0 : ℂ) ∉ K := fun hmem ↦ h0 (hKR hmem)
    obtain ⟨C_inv_raw, hC_inv_raw⟩ := hK.exists_bound_of_continuousOn
      (continuousOn_inv₀.mono fun z hz hzeq ↦ h0notK (hzeq ▸ hz))
    set C_inv : ℝ := max C_inv_raw 1
    have hC_inv_pos : 0 < C_inv := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hC_inv : ∀ z ∈ K, ‖z⁻¹‖ ≤ C_inv := fun z hz ↦ (hC_inv_raw z hz).trans (le_max_left _ _)
    obtain ⟨C₀, hC₀, hCA⟩ := hA.uniformBounded
    set C_Δ : ℝ := C₀ + ‖A₀‖; have hC_Δ : 0 ≤ C_Δ := add_nonneg hC₀ (norm_nonneg A₀)
    set δ : ℝ := (2 * C_inv * (M₀ + 1) * (1 + M₀ * C_Δ + 1))⁻¹; have hδ_pos : 0 < δ := by positivity
    refine ⟨M₀ * (2 * (1 + C_Δ * M₀)), by positivity, ?_⟩
    filter_upwards [hs,
      (tendsto_norm_sub_sq_of_mem hs hA hA₀ hlim).eventually (Iio_mem_nhds hδ_pos),
      (tendsto_norm_sub_comp_self_of_mem hs hA hA₀ hlim).eventually (Iio_mem_nhds hδ_pos)] with
      i hi hsq_i hself_i
    set Δ : E →L[ℂ] E := A i - A₀; have hΔ_norm : ‖Δ‖ ≤ C_Δ :=
      (norm_sub_le (A i) A₀).trans (add_le_add (hCA (A i) (mem_image_of_mem A hi)) le_rfl)
    have hVsq : ∀ z ∈ K, ‖(Δ * resolvent A₀ z) ^ 2‖ ≤ 1 / 2 := fun z hz ↦ by
      have hR₀_eq : resolvent A₀ z = z⁻¹ • (1 + A₀ * resolvent A₀ z) := by
        have h1 : (algebraMap ℂ (E →L[ℂ] E) z - A₀) * resolvent A₀ z = 1 :=
          (spectrum.resolvent_eq (hKR hz)).symm ▸ (hKR hz).mul_val_inv
        rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h1
        rw [← eq_add_of_sub_eq h1, smul_smul, inv_mul_cancel₀ fun h ↦ h0notK (h ▸ hz), one_smul]
      have hmid : Δ * resolvent A₀ z * Δ = z⁻¹ • (Δ ^ 2 + (Δ * A₀) * resolvent A₀ z * Δ) := by
        conv_lhs => rw [hR₀_eq, mul_smul_comm, smul_mul_assoc]
        congr 1; simp only [mul_add, add_mul, mul_one, sq, mul_assoc]
      have hmid_norm : ‖Δ * resolvent A₀ z * Δ‖ ≤ C_inv * (‖Δ ^ 2‖ + ‖Δ * A₀‖ * M₀ * C_Δ) := by
        rw [hmid, norm_smul]
        refine mul_le_mul (hC_inv z hz) ((norm_add_le _ _).trans ?_) (norm_nonneg _) hC_inv_pos.le
        gcongr; exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
          (norm_nonneg _))).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hM₀ z hz)
            (norm_nonneg _)) hΔ_norm (norm_nonneg _) (by positivity))
      have hcomb : ‖Δ ^ 2‖ + ‖Δ * A₀‖ * M₀ * C_Δ < δ * (1 + M₀ * C_Δ + 1) := by
        have h2 : ‖Δ * A₀‖ * (M₀ * C_Δ) ≤ δ * (M₀ * C_Δ) :=
          mul_le_mul_of_nonneg_right hself_i.le (by positivity)
        nlinarith
      calc ‖(Δ * resolvent A₀ z) ^ 2‖ = ‖(Δ * resolvent A₀ z * Δ) * resolvent A₀ z‖ := by
            simp only [sq, mul_assoc]
        _ ≤ C_inv * (δ * (1 + M₀ * C_Δ + 1)) * (M₀ + 1) :=
            ((norm_mul_le _ _).trans (mul_le_mul hmid_norm (hM₀ z hz) (norm_nonneg _)
              (by positivity))).trans (mul_le_mul (mul_le_mul_of_nonneg_left hcomb.le
                hC_inv_pos.le) (by linarith) hM₀_pos.le (by positivity))
        _ = 1 / 2 := by dsimp only [δ]; field_simp
    refine ⟨fun z hz ↦ (resolvent_eq_of_isUnit_sub_mul (hKR hz)
        (isUnit_sub_of_sq_norm_le (hVsq z hz)).1).1, fun z hz ↦ ?_⟩
    obtain ⟨hu, hu_bound⟩ := isUnit_sub_of_sq_norm_le (hVsq z hz)
    rw [(resolvent_eq_of_isUnit_sub_mul (hKR hz) hu).2]
    refine (norm_mul_le _ _).trans ((mul_le_mul (hM₀ z hz) (hu_bound hu) (norm_nonneg _)
      hM₀_pos.le).trans ?_)
    gcongr; exact (norm_mul_le _ _).trans (mul_le_mul hΔ_norm (hM₀ z hz) (norm_nonneg _) hC_Δ)

/-- **Uniform resolvent set stability under collective compactness.** -/
theorem eventually_subset_resolventSet_of_isCollectivelyCompact {ι : Type*} {l : Filter ι}
    {A : ι → E →L[ℂ] E} {A₀ : E →L[ℂ] E}
    (hA : IsCollectivelyCompact (Set.range A)) (hA₀ : IsCompactOperator A₀)
    (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x)))
    {K : Set ℂ} (hK : IsCompact K) (hKR : K ⊆ resolventSet ℂ A₀) :
    ∀ᶠ i in l, K ⊆ resolventSet ℂ (A i) :=
  (eventually_subset_resolventSet_and_norm_resolvent_le_of_mem univ_mem
    (by simpa using hA) hA₀ hlim hK hKR).choose_spec.2.mono fun _ h' ↦ h'.1

/-- **Uniform resolvent norm bound on compact subsets of the limit resolvent set.** -/
theorem eventually_norm_resolvent_le_of_isCollectivelyCompact {ι : Type*} {l : Filter ι}
    {A : ι → E →L[ℂ] E} {A₀ : E →L[ℂ] E}
    (hA : IsCollectivelyCompact (Set.range A)) (hA₀ : IsCompactOperator A₀)
    (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x)))
    {K : Set ℂ} (hK : IsCompact K) (hKR : K ⊆ resolventSet ℂ A₀) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in l, ∀ z ∈ K, ‖resolvent (A i) z‖ ≤ M :=
  let ⟨M, hM, h⟩ := eventually_subset_resolventSet_and_norm_resolvent_le_of_mem univ_mem
    (by simpa using hA) hA₀ hlim hK hKR
  ⟨M, hM, h.mono fun _ h' ↦ h'.2⟩

/-- **Uniform-on-compact strong resolvent convergence:** for every `x : E` and `ε > 0`,
`resolvent (A i) z x → resolvent A₀ z x` uniformly for `z ∈ K`. -/
theorem eventually_norm_resolvent_sub_apply_lt_of_isCollectivelyCompact {ι : Type*} {l : Filter ι}
    {A : ι → E →L[ℂ] E} {A₀ : E →L[ℂ] E}
    (hA : IsCollectivelyCompact (Set.range A)) (hA₀ : IsCompactOperator A₀)
    (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x)))
    {K : Set ℂ} (hK : IsCompact K) (hKR : K ⊆ resolventSet ℂ A₀) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ z ∈ K, ‖resolvent (A i) z x - resolvent A₀ z x‖ < ε := by
  obtain ⟨M, hM, hres⟩ := eventually_subset_resolventSet_and_norm_resolvent_le_of_mem univ_mem
    (by simpa using hA) hA₀ hlim hK hKR
  obtain ⟨C₀, -, hCA⟩ := hA.uniformBounded
  have hS : IsCompact ((fun z ↦ resolvent A₀ z x) '' K) := hK.image_of_continuousOn <|
    ((apply ℂ E x).continuous.comp_continuousOn (continuousOn_resolvent_of_subset' hKR)).congr
      fun _ _ ↦ rfl
  have hunif := tendstoUniformly_on_compact_of_eventually_norm_le univ_mem (B := fun i ↦ A i - A₀)
    (C := C₀ + ‖A₀‖)
    (fun i _ ↦ (norm_sub_le (A i) A₀).trans (add_le_add (hCA (A i) (mem_range_self i)) le_rfl))
    (fun y ↦ by simpa using (hlim y).sub_const (A₀ y)) hS (div_pos hε (by positivity : 0 < M + 1))
  filter_upwards [hres, hunif] with i ⟨hKi, hMi⟩ ⟨_, hiu⟩ z hz
  rw [show resolvent (A i) z x - resolvent A₀ z x =
      resolvent (A i) z ((A i - A₀) (resolvent A₀ z x)) from by
    simpa [mul_apply_eq_comp] using
      DFunLike.congr_fun (resolvent_sub_resolvent_eq' (hKi hz) (hKR hz)) x]
  exact (((resolvent (A i) z).le_opNorm _).trans (mul_le_mul (hMi z hz)
    (hiu _ (mem_image_of_mem _ hz)).le (norm_nonneg _) hM.le)).trans_lt
      ((mul_lt_mul_of_pos_right (lt_add_one M) (div_pos hε (by positivity))).trans_eq
        (mul_div_cancel₀ ε (by positivity)))

/-- **Upper semicontinuity of the spectrum under collective compactness:** if `U ⊆ ℂ` is open
with `spectrum ℂ A₀ ⊆ U`, then eventually `spectrum ℂ (A i) ⊆ U`. -/
theorem eventually_spectrum_subset_of_isOpen {ι : Type*} {l : Filter ι}
    {A : ι → E →L[ℂ] E} {A₀ : E →L[ℂ] E}
    (hA : IsCollectivelyCompact (Set.range A)) (hA₀ : IsCompactOperator A₀)
    (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x)))
    {U : Set ℂ} (hU : IsOpen U) (hspec : spectrum ℂ A₀ ⊆ U) :
    ∀ᶠ i in l, spectrum ℂ (A i) ⊆ U := by
  obtain ⟨C, _, hCA⟩ := hA.uniformBounded
  have hKR : Metric.closedBall (0 : ℂ) C \ U ⊆ resolventSet ℂ A₀ := fun z hz ↦
    spectrum.mem_resolventSet_iff.mpr
      (by_contra fun hnot ↦ hz.2 (hspec (spectrum.mem_iff.mpr hnot)))
  filter_upwards [eventually_subset_resolventSet_of_isCollectivelyCompact hA hA₀ hlim
    ((isCompact_closedBall (0 : ℂ) C).diff hU) hKR] with i hi z hz
  by_contra hzU; have hz_ball : z ∈ Metric.closedBall (0 : ℂ) C := mem_closedBall_zero_iff.mpr <|
    (spectrum.norm_le_norm_of_mem hz).trans (hCA (A i) (mem_range_self i))
  exact hz (hi ⟨hz_ball, hzU⟩)

/-- **Persistence of spectral cycles under collective compactness:** if `C` is a spectral cycle for
`A₀` isolating `W`, then eventually `C` is a spectral cycle for `A i` isolating
`spectrum ℂ (A i) ∩ {z | z ∉ Cycle.trace C ∧ Cycle.windingNumber z C = 1}`. -/
theorem eventually_isSpectralCycle_of_isCollectivelyCompact {ι : Type*} {l : Filter ι}
    {A : ι → E →L[ℂ] E} {A₀ : E →L[ℂ] E}
    (hA : IsCollectivelyCompact (Set.range A)) (hA₀ : IsCompactOperator A₀)
    (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x)))
    {W : Set ℂ} {C : Cycle} (hC : (A₀.toLinearMap.toPMap ⊤).IsSpectralCycle W C) :
    ∀ᶠ i in l,
      ((A i).toLinearMap.toPMap ⊤).IsSpectralCycle
        (spectrum ℂ (A i) ∩ {z : ℂ | z ∉ Cycle.trace C ∧ Cycle.windingNumber z C = 1}) C := by
  let U : ℂ → Set ℂ := fun n ↦
    Subtype.val '' {z : {z : ℂ // z ∉ Cycle.trace C} | Cycle.windingNumber z C = n}
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦
    (Cycle.isCompact_trace C).isClosed.isOpen_compl.isOpenMap_subtypeVal _
      ((Cycle.isLocallyConstant_windingNumber C).isOpen_fiber n)
  have hU_mem : ∀ n z, z ∈ U n ↔ z ∉ Cycle.trace C ∧ Cycle.windingNumber z C = n := fun n z ↦ by
    simp [U, and_comm]
  have hspec₀_sub : spectrum ℂ A₀ ⊆ U 1 ∪ U 0 := fun s hs ↦ by
    have htr : s ∉ Cycle.trace C := fun h ↦
      hs ((mem_continuousResolventSet_toPMap_top_iff A₀ s).mp
        (Cycle.isIn_iff.mp hC.isIn_resolventSet h))
    exact (em (s ∈ W)).elim
      (fun hsW ↦ Or.inl ((hU_mem 1 s).mpr ⟨htr, hC.windingNumber_eq_one s hsW⟩))
      fun hsW ↦ Or.inr ((hU_mem 0 s).mpr ⟨htr,
        hC.windingNumber_eq_zero s (by rw [spectrum_toPMap_top]; exact ⟨hs, hsW⟩)⟩)
  filter_upwards [eventually_spectrum_subset_of_isOpen hA hA₀ hlim ((hU_open 1).union (hU_open 0))
    hspec₀_sub] with i hi
  refine
    { isIn_resolventSet := Cycle.isIn_iff.mpr fun z hz ↦
        (mem_continuousResolventSet_toPMap_top_iff _ _).mpr <| by_contra fun hnot ↦
          (hi hnot).elim (fun h1 ↦ ((hU_mem 1 z).mp h1).1 hz) (fun h0 ↦ ((hU_mem 0 z).mp h0).1 hz)
      subset_spectrum := by rw [spectrum_toPMap_top]; exact inter_subset_left
      isCompact := (show spectrum ℂ (A i) ∩
          {z : ℂ | z ∉ Cycle.trace C ∧ Cycle.windingNumber z C = 1} = spectrum ℂ (A i) ∩ (U 0)ᶜ by
        ext z; simp only [mem_inter_iff, mem_compl_iff, hU_mem, mem_ofPred_eq]
        exact ⟨fun ⟨hz, _, h1⟩ ↦ ⟨hz, fun ⟨_, h0⟩ ↦ one_ne_zero (h1.symm.trans h0)⟩,
          fun ⟨hz, hnot0⟩ ↦ (hi hz).elim (fun h1 ↦ ⟨hz, (hU_mem 1 z).mp h1⟩)
            (fun h0 ↦ (hnot0 ((hU_mem 0 z).mp h0)).elim)⟩) ▸
        (spectrum.isCompact ℂ (A i)).inter_right (hU_open 0).isClosed_compl
      isClosed_sdiff := by
        rw [spectrum_toPMap_top, show spectrum ℂ (A i) \ (spectrum ℂ (A i) ∩
            {z : ℂ | z ∉ Cycle.trace C ∧ Cycle.windingNumber z C = 1}) =
            spectrum ℂ (A i) ∩ (U 1)ᶜ by
          ext z; simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff, hU_mem, mem_ofPred_eq]
          tauto]
        exact (spectrum.isClosed ℂ (A i)).inter (hU_open 1).isClosed_compl
      windingNumber_eq_one := fun _ hs ↦ hs.2.2
      windingNumber_eq_zero := fun s hs ↦ by
        rw [spectrum_toPMap_top] at hs
        exact (hi hs.1).elim (fun h1 ↦ (hs.2 ⟨hs.1, (hU_mem 1 s).mp h1⟩).elim)
          (fun h0 ↦ ((hU_mem 0 s).mp h0).2) }

/-! ## 4. Riesz Projections, Multiplicity Conservation, and Spectral Radius Continuity -/

private def cycleLength' (C : Cycle) : ℝ :=
  ∑ γ ∈ FreeAddCommGroup.support C,
    |(FreeAddCommGroup.coeff γ C : ℝ)| * ∫ t in Ι γ.a γ.b, ‖deriv γ t‖

private lemma cycleLength'_nonneg (C : Cycle) : 0 ≤ cycleLength' C := Finset.sum_nonneg fun _ _ ↦
  mul_nonneg (abs_nonneg _) (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)

private lemma norm_two_pi_I_inv' : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
  rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]

/-- **Strong convergence of Riesz projections:** `(A i).rieszProjection C x →
A₀.rieszProjection C x` for every `x : E` when `C` lies in `resolventSet ℂ A₀`. -/
theorem tendsto_rieszProjection_apply_of_isCollectivelyCompact {ι : Type*} {l : Filter ι}
    {A : ι → E →L[ℂ] E} {A₀ : E →L[ℂ] E}
    (hA : IsCollectivelyCompact (Set.range A)) (hA₀ : IsCompactOperator A₀)
    (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x)))
    {C : Cycle} (hC : C.IsIn (resolventSet ℂ A₀)) (x : E) :
    Tendsto (fun i ↦ ((A i).toLinearMap.toPMap ⊤).rieszProjection C x) l
      (𝓝 (((A₀.toLinearMap.toPMap ⊤).rieszProjection C) x)) := by
  rw [Metric.tendsto_nhds]; intro ε hε; have hL0 : 0 ≤ cycleLength' C := cycleLength'_nonneg C
  set B : ℝ := max (2 * Real.pi)⁻¹ 1 * (cycleLength' C + 1); have hBpos : 0 < B := by positivity
  have hP_eq : ∀ {T : E →L[ℂ] E}, C.IsIn (resolventSet ℂ T) →
      ((T.toLinearMap.toPMap ⊤).rieszProjection C) x =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral (fun s ↦ resolvent T s x) C :=
    fun {T} hCT ↦ by
      have hCP : C.IsIn (T.toLinearMap.toPMap ⊤).continuousResolventSet :=
        Cycle.isIn_iff.mpr fun z hz ↦
          (mem_continuousResolventSet_toPMap_top_iff T z).mpr (Cycle.isIn_iff.mp hCT hz)
      rw [LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_apply hCP continuousOn_const x]
      exact congrArg _ (Cycle.integral_congr fun z hz ↦ by
        rw [one_smul, resolvent_toPMap_top T (Cycle.isIn_iff.mp hCT hz)])
  have hcont : ∀ {T : E →L[ℂ] E}, C.IsIn (resolventSet ℂ T) →
      ContinuousOn (fun s ↦ resolvent T s x) (Cycle.trace C) := fun {T} hCT ↦
    ((apply ℂ E x).continuous.comp_continuousOn
      (continuousOn_resolvent_of_subset' (Cycle.isIn_iff.mp hCT))).congr fun _ _ ↦ rfl
  filter_upwards [eventually_subset_resolventSet_of_isCollectivelyCompact hA hA₀ hlim
      (Cycle.isCompact_trace C) (Cycle.isIn_iff.mp hC),
    eventually_norm_resolvent_sub_apply_lt_of_isCollectivelyCompact hA hA₀ hlim
      (Cycle.isCompact_trace C) (Cycle.isIn_iff.mp hC) x (div_pos hε hBpos)] with i hi_res hi_diff
  have hi_C : C.IsIn (resolventSet ℂ (A i)) := Cycle.isIn_iff.mpr hi_res
  rw [dist_eq_norm, hP_eq hi_C, hP_eq hC, ← smul_sub,
    ← Cycle.integral_sub (hcont hi_C) (hcont hC), norm_smul, norm_two_pi_I_inv']
  refine (mul_le_mul_of_nonneg_left (Cycle.norm_integral_le_of_norm_le_const fun z hz ↦
    (hi_diff z hz).le) (by positivity)).trans_lt ?_
  calc (2 * Real.pi)⁻¹ * (cycleLength' C * (ε / B))
      < max (2 * Real.pi)⁻¹ 1 * ((cycleLength' C + 1) * (ε / B)) :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans_lt
          (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hBpos))
            (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
    _ = ε := by dsimp only [B]; field_simp [hBpos.ne']

/-- **Factorization of Riesz projections avoiding zero:** `P = T * T.rieszIntegral (·⁻¹) C`. -/
theorem rieszProjection_eq_mul_rieszIntegral_inv {T : E →L[ℂ] E} {C : Cycle}
    (hCT : C.IsIn (resolventSet ℂ T)) (h0tr : (0 : ℂ) ∉ Cycle.trace C)
    (h0w : Cycle.windingNumber 0 C = 0) :
    (T.toLinearMap.toPMap ⊤).rieszProjection C =
      T * (T.toLinearMap.toPMap ⊤).rieszIntegral (fun z ↦ z⁻¹) C := by
  have htr := Cycle.isIn_iff.mp hCT
  have hCP : C.IsIn (T.toLinearMap.toPMap ⊤).continuousResolventSet :=
    Cycle.isIn_iff.mpr fun z hz ↦
      (mem_continuousResolventSet_toPMap_top_iff T z).mpr (htr hz)
  have hinv_cont : ContinuousOn (fun z : ℂ ↦ z⁻¹) (Cycle.trace C) :=
    continuousOn_inv₀.mono fun z hz hzeq ↦ h0tr (hzeq ▸ hz)
  have hint_zero : Cycle.integral (fun z : ℂ ↦ z⁻¹) C = 0 := by
    have hwn := Cycle.windingNumber_eq_integral_of_not_mem_trace C h0tr; rw [h0w] at hwn
    simpa only [sub_zero] using (mul_eq_zero.mp hwn.symm).resolve_left
      (inv_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero]))
  ext x
  have hRx : ContinuousOn (fun z ↦ z⁻¹ • resolvent T z x) (Cycle.trace C) :=
    hinv_cont.smul (((apply ℂ E x).continuous.comp_continuousOn
      (continuousOn_resolvent_of_subset' htr)).congr fun _ _ ↦ rfl)
  have hres_id : ∀ z ∈ Cycle.trace C,
      resolvent T z x = z⁻¹ • x + T (z⁻¹ • resolvent T z x) := fun z hz ↦ by
    have hx := DFunLike.congr_fun ((spectrum.resolvent_eq (htr hz)).symm ▸ (htr hz).mul_val_inv :
      (algebraMap ℂ (E →L[ℂ] E) z - T) * resolvent T z = 1) x
    rw [mul_apply_eq_comp, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply] at hx
    have h2 : z • resolvent T z x = x + T (resolvent T z x) := eq_add_of_sub_eq hx
    rw [T.map_smul, ← smul_add, ← h2, smul_smul, inv_mul_cancel₀ (fun h ↦ h0tr (h ▸ hz)), one_smul]
  rw [mul_apply_eq_comp, LinearPMap.rieszProjection_def,
    LinearPMap.rieszIntegral_apply hCP continuousOn_const x,
    LinearPMap.rieszIntegral_apply hCP hinv_cont x, map_smul]; congr 1
  have hf : ContinuousOn (fun z ↦ z⁻¹ • x) (Cycle.trace C) := hinv_cont.smul continuousOn_const
  have hg : ContinuousOn (fun z ↦ T (z⁻¹ • resolvent T z x)) (Cycle.trace C) :=
    T.continuous.comp_continuousOn hRx
  have heq1 : Cycle.integral (fun z ↦ (1 : ℂ) • (T.toLinearMap.toPMap ⊤).resolvent z x) C =
      Cycle.integral (fun z ↦ z⁻¹ • x + T (z⁻¹ • resolvent T z x)) C :=
    Cycle.integral_congr fun z hz ↦ by
      conv_lhs => rw [one_smul, resolvent_toPMap_top T (htr hz), hres_id z hz]
  have heq2 : Cycle.integral (fun z ↦ z⁻¹ • (T.toLinearMap.toPMap ⊤).resolvent z x) C =
      Cycle.integral (fun z ↦ z⁻¹ • resolvent T z x) C :=
    Cycle.integral_congr fun z hz ↦ by rw [resolvent_toPMap_top T (htr hz)]
  rw [heq1, Cycle.integral_add hf hg, Cycle.integral_smul_const _ x C, hint_zero, zero_smul,
    zero_add, heq2,
    Cycle.integral_comp_comm (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hRx hγ) T]

private lemma isCompactOperator_rieszProjection_of_isCompactOperator {T : E →L[ℂ] E}
    (hT : IsCompactOperator T) {C : Cycle} (hCT : C.IsIn (resolventSet ℂ T))
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0) :
    IsCompactOperator ((T.toLinearMap.toPMap ⊤).rieszProjection C) := by
  rw [rieszProjection_eq_mul_rieszIntegral_inv hCT h0tr h0w]; exact hT.mul_right _

omit [CompleteSpace E] in
private lemma finiteDimensional_range_of_isCompactOperator_of_isIdempotentElem {P : E →L[ℂ] E}
    (hPc : IsCompactOperator P) (hPi : IsIdempotentElem P) :
    FiniteDimensional ℂ (LinearMap.range P.toLinearMap) := by
  let M := LinearMap.range P.toLinearMap; let P_M : E →L[ℂ] M := P.codRestrict M fun x ↦ ⟨x, rfl⟩
  have hcomp : ((P_M.comp M.subtypeL : M →L[ℂ] M) : M → M) = id := by
    ext y; obtain ⟨u, hu⟩ :=
        y.property; exact (hu ▸ DFunLike.congr_fun hPi.eq u : P (y : E) = (y : E))
  have hPM : IsCompactOperator (P_M : E → M) := by
    obtain ⟨K, hK, hPK⟩ := hPc.image_closedBall_subset_compact 1
    refine (isCompactOperator_iff_image_closedBall_subset_compact (P_M : E →ₗ[ℂ] M) one_pos).mpr
      ⟨Subtype.val ⁻¹' K, ?_, fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ hPK ⟨x, hx, rfl⟩⟩
    have heq : (M : Set E) = {x : E | P x = x} :=
      Set.ext fun x ↦ ⟨fun ⟨u, hu⟩ ↦ hu ▸ DFunLike.congr_fun hPi.eq u, fun hx ↦ ⟨x, hx⟩⟩
    exact ((heq ▸ isClosed_eq P.continuous continuous_id).isClosedEmbedding_subtypeVal
      ).isCompact_preimage hK
  exact FiniteDimensional.of_isCompactOperator_id (hcomp ▸ hPM.comp_clm M.subtypeL)

omit [CompleteSpace E] in
private lemma finrank_le_finrank_of_norm_sub_mul_lt_one {P Q : E →L[ℂ] E}
    (hQ : IsIdempotentElem Q) [FiniteDimensional ℂ (LinearMap.range P.toLinearMap)]
    (hnorm : ‖(P - Q) * Q‖ < 1) :
    Module.finrank ℂ (LinearMap.range Q.toLinearMap) ≤
      Module.finrank ℂ (LinearMap.range P.toLinearMap) := by
  let f : LinearMap.range Q.toLinearMap →ₗ[ℂ] LinearMap.range P.toLinearMap :=
    { toFun := fun x ↦ ⟨P x, ⟨x, rfl⟩⟩, map_add' := fun x y ↦ Subtype.ext (P.map_add x y)
      map_smul' := fun c x ↦ Subtype.ext (P.map_smul c x) }
  refine LinearMap.finrank_le_finrank_of_injective (f := f) (LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr fun x hx ↦ Subtype.ext (norm_eq_zero.mp ?_)))
  have hPx0 : P (x : E) = 0 := congrArg Subtype.val hx
  obtain ⟨u, hu⟩ := x.property; have hQx : Q (x : E) = (x : E) := hu ▸ DFunLike.congr_fun hQ.eq u
  have hx_eq : (x : E) = -(((P - Q) * Q) (x : E)) := by
    simp only [mul_apply_eq_comp, sub_apply, hPx0, hQx, zero_sub, neg_neg]
  have hle : ‖(x : E)‖ ≤ ‖(P - Q) * Q‖ * ‖(x : E)‖ :=
    ((congrArg norm hx_eq).trans (norm_neg _)).trans_le (((P - Q) * Q).le_opNorm (x : E))
  by_contra hne; have := lt_of_le_of_ne (norm_nonneg (x : E)) (Ne.symm hne); nlinarith

/-- **Eventual conservation of Riesz projection range dimension** along a spectral cycle `C`
avoiding `0` with zero winding around `0`. -/
theorem eventually_finrank_range_rieszProjection_eq {ι : Type*} {l : Filter ι}
    {A : ι → E →L[ℂ] E} {A₀ : E →L[ℂ] E}
    (hA : IsCollectivelyCompact (Set.range A)) (hA₀ : IsCompactOperator A₀)
    (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x)))
    {W : Set ℂ} {C : Cycle} (hC : (A₀.toLinearMap.toPMap ⊤).IsSpectralCycle W C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0) :
    ∀ᶠ i in l, Module.finrank ℂ
        (LinearMap.range (((A i).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) =
      Module.finrank ℂ
        (LinearMap.range ((A₀.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) := by
  let P : ι → E →L[ℂ] E := fun i ↦ ((A i).toLinearMap.toPMap ⊤).rieszProjection C
  let P₀ : E →L[ℂ] E := (A₀.toLinearMap.toPMap ⊤).rieszProjection C
  have hC_res : C.IsIn (resolventSet ℂ A₀) := Cycle.isIn_iff.mpr fun z hz ↦
    (mem_continuousResolventSet_toPMap_top_iff A₀ z).mp
      (Cycle.isIn_iff.mp hC.isIn_resolventSet hz)
  have hP₀_comp := isCompactOperator_rieszProjection_of_isCompactOperator hA₀ hC_res h0tr h0w
  have hP₀_idem : IsIdempotentElem P₀ := LinearPMap.rieszProjection_mul_self hC
  have := finiteDimensional_range_of_isCompactOperator_of_isIdempotentElem hP₀_comp hP₀_idem
  obtain ⟨M, hM, hres⟩ := eventually_subset_resolventSet_and_norm_resolvent_le_of_mem univ_mem
    (by simpa using hA) hA₀ hlim (Cycle.isCompact_trace C) (Cycle.isIn_iff.mp hC_res)
  obtain ⟨C_inv_raw, hC_inv_raw⟩ := (Cycle.isCompact_trace C).exists_bound_of_continuousOn
    (continuousOn_inv₀.mono fun z hz hzeq ↦ h0tr (hzeq ▸ hz))
  let s : Set ι :=
    {i | Cycle.trace C ⊆ resolventSet ℂ (A i) ∧ ∀ z ∈ Cycle.trace C, ‖resolvent (A i) z‖ ≤ M}
  let Q : ι → E →L[ℂ] E := fun i ↦ ((A i).toLinearMap.toPMap ⊤).rieszIntegral (fun z ↦ z⁻¹) C
  have hQ_bound : ∀ R ∈ Q '' s,
      ‖R‖ ≤ (2 * Real.pi)⁻¹ * (cycleLength' C * (max C_inv_raw 0 * M)) := by
    rintro _ ⟨i, hi, rfl⟩; dsimp only [Q]
    rw [LinearPMap.rieszIntegral_def, norm_smul, norm_two_pi_I_inv']
    refine mul_le_mul_of_nonneg_left (Cycle.norm_integral_le_of_norm_le_const fun z hz ↦ ?_)
      (by positivity)
    rw [resolvent_toPMap_top (A i) (hi.1 hz), norm_smul]
    exact mul_le_mul ((hC_inv_raw z hz).trans (le_max_left _ _)) (hi.2 z hz) (norm_nonneg _)
      (le_max_right _ _)
  have hP_coll : IsCollectivelyCompact (P '' s) :=
    (hA.comp_bounded_right ⟨_, hQ_bound⟩).mono (by
      rintro _ ⟨i, hi, rfl⟩; exact ⟨A i, mem_range_self i, Q i, mem_image_of_mem Q hi,
        rieszProjection_eq_mul_rieszIntegral_inv (Cycle.isIn_iff.mpr hi.1) h0tr h0w⟩)
  have hP_lim : ∀ x, Tendsto (fun i ↦ P i x) l (𝓝 (P₀ x)) := fun x ↦
    tendsto_rieszProjection_apply_of_isCollectivelyCompact hA hA₀ hlim hC_res x
  filter_upwards [hres, eventually_isSpectralCycle_of_isCollectivelyCompact hA hA₀ hlim hC,
    (tendsto_norm_sub_comp_self_of_mem hres hP_coll hP₀_comp hP_lim).eventually
      (Iio_mem_nhds one_pos),
    (tendsto_norm_sub_comp_of_mem hres hP_coll hP_lim).eventually
      (Iio_mem_nhds one_pos)] with i hi hCi hnorm1 hnorm2
  have hPi_comp := isCompactOperator_rieszProjection_of_isCompactOperator
    (hA.isCompactOperator (mem_range_self i)) (Cycle.isIn_iff.mpr hi.1) h0tr h0w
  have hPi_idem : IsIdempotentElem (P i) := LinearPMap.rieszProjection_mul_self hCi
  have := finiteDimensional_range_of_isCompactOperator_of_isIdempotentElem hPi_comp hPi_idem
  have hnorm2' : ‖(P₀ - P i) * P i‖ < 1 := by
    simpa only [← neg_sub (P i) P₀, neg_mul, norm_neg] using hnorm2
  exact le_antisymm (finrank_le_finrank_of_norm_sub_mul_lt_one hPi_idem hnorm2')
    (finrank_le_finrank_of_norm_sub_mul_lt_one hP₀_idem hnorm1)

private lemma isIsolatedSpectralPoint_of_isCompactOperator {T : E →L[ℂ] E}
    (hT : IsCompactOperator T) {μ : ℂ} (hμ0 : μ ≠ 0) (hμ : μ ∈ spectrum ℂ T) :
    (T.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint μ := by
  have hnot : ¬ AccPt μ (𝓟 (spectrum ℂ T)) := fun hacc ↦ hμ0 (hT.eq_zero_of_accPt_spectrum hacc)
  rw [accPt_iff_frequently_nhdsNE, not_frequently] at hnot
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hnot)
  refine LinearPMap.isIsolatedSpectralPoint_iff.mpr ⟨r, hr, ?_⟩
  rw [spectrum_toPMap_top]; ext z; simp only [mem_inter_iff, Metric.mem_ball, mem_singleton_iff]
  exact ⟨fun ⟨hzb, hzs⟩ ↦ by_contra fun hne ↦ hball (mem_ball.mpr hzb) hne hzs,
    fun h ↦ by subst h; exact ⟨Metric.mem_ball_self hr, hμ⟩⟩

private lemma finiteDimensional_range_circleCycle_of_isCompactOperator {T : E →L[ℂ] E}
    (hT : IsCompactOperator T) {r ρ : ℝ} {s : ℂ}
    (hball : Metric.ball s r ∩ (T.toLinearMap.toPMap ⊤).spectrum = {s})
    (hρ0 : 0 < ρ) (hρr : ρ < r) (hρnorm : ρ ≤ ‖s‖ / 2) :
    FiniteDimensional ℂ (LinearMap.range
      ((T.toLinearMap.toPMap ⊤).rieszProjection (circleCycle s ρ)).toLinearMap) := by
  have hC' := LinearPMap.isSpectralCycle_circleCycle hball hρ0 hρr
  exact finiteDimensional_range_of_isCompactOperator_of_isIdempotentElem
    (isCompactOperator_rieszProjection_of_isCompactOperator hT (Cycle.isIn_iff.mpr fun z hz ↦
      (mem_continuousResolventSet_toPMap_top_iff T z).mp
        (Cycle.isIn_iff.mp hC'.isIn_resolventSet hz))
      (by rw [Cycle.trace_circleCycle, abs_of_pos hρ0, Metric.mem_sphere, dist_zero_left]; linarith)
      (Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hρ0.le
        (by rw [dist_comm, dist_zero_right]; linarith)))
    (LinearPMap.rieszProjection_mul_self hC')

/-- **Analytic–algebraic Riesz subspace equality:** for compact `T : E →L[ℂ] E`, `μ ≠ 0` with
Riesz ascent `α`, and spectral cycle `C` isolating `spectrum ℂ T ∩ {μ}`, the Riesz range equals
`generalizedEigenspace T μ α`. -/
theorem range_rieszProjection_eq_generalizedEigenspace {T : E →L[ℂ] E}
    (hT : IsCompactOperator T) {μ : ℂ} (hμ0 : μ ≠ 0) {α : ℕ} (hα : HasAscent T μ α)
    {W : Set ℂ} (hW : W = spectrum ℂ T ∩ {μ}) {C : Cycle}
    (hC : (T.toLinearMap.toPMap ⊤).IsSpectralCycle W C) :
    LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap =
      generalizedEigenspace T μ α := by
  let P := (T.toLinearMap.toPMap ⊤).rieszProjection C; let M := LinearMap.range P.toLinearMap
  by_cases hμs : μ ∈ spectrum ℂ T
  · have hC1 : (T.toLinearMap.toPMap ⊤).IsSpectralCycle {μ} C :=
      (show W = {μ} by rw [hW]; ext z; simp [hμs]) ▸ hC
    have hsp := LinearPMap.spectrum_spectralPartOnRange hC1
    have hM_fd : FiniteDimensional ℂ M := by
      obtain ⟨r, hr, hball⟩ := LinearPMap.isIsolatedSpectralPoint_iff.mp
        (isIsolatedSpectralPoint_of_isCompactOperator hT hμ0 hμs)
      let ρ := min (r / 2) (‖μ‖ / 2)
      have hρ0 : 0 < ρ := lt_min (half_pos hr) (half_pos (norm_pos_iff.mpr hμ0))
      have hρr : ρ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
      rw [show M = LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection
          (circleCycle μ ρ)).toLinearMap from congrArg (fun R : E →L[ℂ] E ↦ LinearMap.range
          R.toLinearMap) (LinearPMap.rieszProjection_eq_of_isSpectralCycle hC1
          (LinearPMap.isSpectralCycle_circleCycle hball hρ0 hρr))]
      exact finiteDimensional_range_circleCycle_of_isCompactOperator hT hball hρ0 hρr
        (min_le_right _ _)
    have hM_le : M ≤ generalizedEigenspace T μ α := fun x hx ↦ by
      let A_M : M →L[ℂ] M := LinearPMap.spectralPartOnRange hC1; let B_M : M →L[ℂ] M := μ • 1 - A_M
      have hB_spec : spectrum ℂ B_M ⊆ {0} := fun z hz ↦ by
        rw [spectrum.mem_iff, show algebraMap ℂ (M →L[ℂ] M) z - B_M =
            -(algebraMap ℂ (M →L[ℂ] M) (μ - z) - A_M) by
          simp only [B_M, Algebra.algebraMap_eq_smul_one, sub_smul]; abel] at hz
        have hnot : μ - z ∈ spectrum ℂ A_M := mt IsUnit.neg hz
        rw [hsp, mem_singleton_iff] at hnot
        exact mem_singleton_iff.mpr (by linear_combination -hnot)
      have hsplit : Polynomial.Splits B_M.toLinearMap.charpoly := IsAlgClosed.splits _
      have hroots_zero : B_M.toLinearMap.charpoly.roots =
          Multiset.replicate (Module.finrank ℂ M) 0 := by
        rw [Multiset.eq_replicate]
        refine ⟨(LinearMap.charpoly_natDegree (f := B_M.toLinearMap)).symm.trans
            hsplit.natDegree_eq_card_roots |>.symm, fun a ha ↦ mem_singleton_iff.mp <| hB_spec ?_⟩
        rw [ContinuousLinearMap.spectrum_eq, Module.End.mem_spectrum_iff_isRoot_charpoly]
        exact Polynomial.isRoot_of_mem_roots ha
      have hnil : B_M ^ Module.finrank ℂ M = 0 := ContinuousLinearMap.coe_injective <| by
        have hchar : B_M.toLinearMap.charpoly = Polynomial.X ^ Module.finrank ℂ M := by
          simpa [hroots_zero] using hsplit.eq_prod_roots_of_monic B_M.toLinearMap.charpoly_monic
        simpa [hchar] using LinearMap.aeval_self_charpoly B_M.toLinearMap
      have hpow_M : ∀ k : ℕ, ∀ y : M, ((shiftedCLM T μ ^ k) (y : E)) = ((B_M ^ k) y : E) := by
        intro k; induction k with
        | zero => intro y; simp
        | succ k ih =>
          intro y; rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ih y]
          change μ • ((B_M ^ k) y : E) - T ((B_M ^ k) y : E) = ((μ • _ - A_M _ : M) : E)
          rw [Submodule.coe_sub, SetLike.val_smul, LinearPMap.coe_spectralPartOnRange_apply]; rfl
      refine (generalizedEigenspace_def T μ α ▸
        hα.iteratedKernel_eq_of_le (le_max_right (Module.finrank ℂ M) α) ▸
        iteratedKernel_mono T μ (le_max_left (Module.finrank ℂ M) α) ?_)
      rw [mem_iteratedKernel_iff, hpow_M (Module.finrank ℂ M) ⟨x, hx⟩, hnil]; simp
    refine le_antisymm hM_le fun y hy ↦ ?_; let N := LinearMap.ker P.toLinearMap
    have hP_comm : Commute P T := ContinuousLinearMap.ext fun v ↦
      LinearPMap.rieszProjection_apply_comm hC1.isIn_resolventSet ⟨v, Submodule.mem_top⟩
    have hw_ker : y - P y ∈ N := by
      change P (y - P y) = 0; rw [P.map_sub, LinearPMap.rieszProjection_apply_idem hC1, sub_self]
    have hw_pow : (shiftedCLM T μ ^ α) (y - P y) = 0 := by
      have hPc : Commute P (shiftedCLM T μ ^ α) :=
        (((Commute.one_right P).smul_right μ).sub_right hP_comm).pow_right α
      rw [map_sub, ← mul_apply_eq_comp, ← hPc.eq, mul_apply_eq_comp,
        mem_generalizedEigenspace_iff.mp hy, map_zero, sub_zero]
    have hinj_N : ∀ v ∈ N, shiftedCLM T μ v = 0 → v = 0 := fun v hv hTv ↦ by
      have hμN :
          μ ∈ (LinearPMap.spectralPartOnKer hC1.isIn_resolventSet).continuousResolventSet := by
        by_contra hnot
        rw [← LinearPMap.mem_spectrum_iff, LinearPMap.spectrum_spectralPartOnKer hC1,
          spectrum_toPMap_top] at hnot; exact hnot.2 (mem_singleton μ)
      let v' : (LinearPMap.spectralPartOnKer hC1.isIn_resolventSet).domain :=
        ⟨⟨v, hv⟩, (LinearPMap.mem_spectralPartOnKer_domain hC1.isIn_resolventSet).2 trivial⟩
      exact congrArg (fun z : N ↦ (z : E)) <| congrArg Subtype.val <|
        LinearPMap.eq_zero_of_apply_eq_smul hμN v' <| Subtype.ext <| by
          rw [LinearPMap.coe_spectralPartOnKer_apply]; exact (sub_eq_zero.mp hTv).symm
    have hN_pow : ∀ k : ℕ, ∀ v ∈ N, (shiftedCLM T μ ^ k) v = 0 → v = 0 := fun k ↦ by
      induction k with
      | zero => intro v _ hv; simpa using hv
      | succ k ih =>
        intro v hv hvk
        have hmem_k : (shiftedCLM T μ) v ∈ N := by
          change P (shiftedCLM T μ v) = 0
          have hc : Commute P (shiftedCLM T μ) :=
            ((Commute.one_right P).smul_right μ).sub_right hP_comm
          rw [← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp]
          change shiftedCLM T μ (P v) = 0; rw [show P v = 0 from hv, map_zero]
        exact hinj_N v hv (ih _ hmem_k (by rwa [pow_succ, mul_apply_eq_comp] at hvk))
    exact ⟨y, (sub_eq_zero.mp (hN_pow α (y - P y) hw_ker hw_pow)).symm⟩
  · have hW0 : W = ∅ := by
      rw [hW]; ext z; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hz, rfl⟩; exact hμs hz
    have hP0 : P = 0 := by
      rw [show P = (T.toLinearMap.toPMap ⊤).rieszProjection C from rfl,
        LinearPMap.rieszProjection_eq_of_isSpectralCycle (hW0 ▸ hC)
          (LinearPMap.isSpectralCycle_empty_zero _), LinearPMap.rieszProjection_zero]
    have hres0 : IsUnit (algebraMap ℂ (E →L[ℂ] E) μ - T) :=
      by_contra fun hnot ↦ hμs (spectrum.mem_iff.mpr hnot)
    have hkerα : iteratedKernel T μ α = ⊥ := by
      ext x; simp only [mem_iteratedKernel_iff, Submodule.mem_bot]
      refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
      have heq := DFunLike.congr_fun (hres0.pow α).val_inv_mul x
      change ((↑((hres0.pow α).unit⁻¹) : E →L[ℂ] E) * shiftedCLM T μ ^ α) x = x at heq
      rw [mul_apply_eq_comp, hx, map_zero] at heq; exact heq.symm
    change LinearMap.range P.toLinearMap = _
    rw [hP0, toLinearMap_zero, LinearMap.range_zero, generalizedEigenspace_def, hkerα]

/-- **Point Riesz projection rank equals algebraic multiplicity** for `μ ∈ spectrum ℂ T \ {0}`. -/
theorem finrank_range_pointRieszProjection_eq_algebraicMultiplicity {T : E →L[ℂ] E}
    (hT : IsCompactOperator T) {μ : ℂ} (hμ0 : μ ≠ 0) (hμ : μ ∈ spectrum ℂ T)
    {α : ℕ} (hα : HasAscent T μ α) :
    Module.finrank ℂ
        (LinearMap.range ((T.toLinearMap.toPMap ⊤).pointRieszProjection μ).toLinearMap) =
      algebraicMultiplicity T μ α := by
  have hiso := isIsolatedSpectralPoint_of_isCompactOperator hT hμ0 hμ
  obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
  rw [LinearPMap.pointRieszProjection_eq_rieszProjection hiso hC,
    range_rieszProjection_eq_generalizedEigenspace hT hμ0 hα (by ext z; simp [hμ]) hC,
    algebraicMultiplicity_def, generalizedEigenspace_def]

/-- **Additivity of Riesz projection rank** over finite `W ⊆ spectrum ℂ T \ {0}` for compact `T`. -/
theorem finrank_range_rieszProjection_eq_sum_algebraicMultiplicity {T : E →L[ℂ] E}
    (hT : IsCompactOperator T) {W : Finset ℂ} (h0W : (0 : ℂ) ∉ W)
    {C : Cycle} (hC : (T.toLinearMap.toPMap ⊤).IsSpectralCycle (W : Set ℂ) C)
    {α : ℂ → ℕ} (hα : ∀ ν ∈ W, HasAscent T ν (α ν)) :
    Module.finrank ℂ (LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) =
      ∑ ν ∈ W, algebraicMultiplicity T ν (α ν) := by
  classical
  let P_pt : ℂ → E →L[ℂ] E := fun ν ↦ (T.toLinearMap.toPMap ⊤).pointRieszProjection ν
  have hspec_W : ∀ ν ∈ W, ν ∈ spectrum ℂ T := fun ν hν ↦
    (spectrum_toPMap_top T).symm ▸ hC.subset_spectrum hν
  have hiso_W : ∀ ν ∈ W, (T.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint ν := fun ν hν ↦
    isIsolatedSpectralPoint_of_isCompactOperator hT (fun h ↦ h0W (h ▸ hν)) (hspec_W ν hν)
  have hsum_P : ∀ S : Finset ℂ, S ⊆ W →
      ∃ C_S : Cycle, (T.toLinearMap.toPMap ⊤).IsSpectralCycle (S : Set ℂ) C_S ∧
        (T.toLinearMap.toPMap ⊤).rieszProjection C_S = ∑ ν ∈ S, P_pt ν := fun S hSW ↦ by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simpa using LinearPMap.isSpectralCycle_empty_zero _, by simp⟩
    | @insert ν S hνS ih =>
      obtain ⟨C_S, hC_S, hP_S⟩ := ih (Finset.Subset.trans (Finset.subset_insert ν S) hSW)
      have hνW := hSW (Finset.mem_insert_self ν S)
      obtain ⟨C_ν, hC_ν⟩ := (hiso_W ν hνW).exists_isSpectralCycle
      refine ⟨C_ν + C_S, by simpa using hC_ν.add hC_S (Set.disjoint_singleton_left.mpr hνS), ?_⟩
      dsimp only [P_pt] at hP_S ⊢
      rw [LinearPMap.rieszProjection_add_cycle, hP_S, Finset.sum_insert hνS,
        LinearPMap.pointRieszProjection_eq_rieszProjection (hiso_W ν hνW) hC_ν]
  obtain ⟨C_W, hC_W, hP_W⟩ := hsum_P W Finset.Subset.rfl
  rw [LinearPMap.rieszProjection_eq_of_isSpectralCycle hC hC_W, hP_W]
  have hidem : ∀ ν ∈ W, IsIdempotentElem (P_pt ν) := fun ν hν ↦
    LinearPMap.pointRieszProjection_mul_self (hiso_W ν hν)
  have horth : ∀ ν ∈ W, ∀ μ ∈ W, ν ≠ μ → P_pt ν * P_pt μ = 0 := fun ν hν μ hμ hne ↦ by
    obtain ⟨C_ν, hC_ν⟩ := (hiso_W ν hν).exists_isSpectralCycle
    obtain ⟨C_μ, hC_μ⟩ := (hiso_W μ hμ).exists_isSpectralCycle; dsimp only [P_pt]
    rw [LinearPMap.pointRieszProjection_eq_rieszProjection (hiso_W ν hν) hC_ν,
      LinearPMap.pointRieszProjection_eq_rieszProjection (hiso_W μ hμ) hC_μ]
    exact LinearPMap.rieszProjection_mul_eq_zero hC_ν hC_μ (Set.disjoint_singleton.mpr hne)
  have hfin_pt : ∀ ν ∈ W, FiniteDimensional ℂ (LinearMap.range (P_pt ν).toLinearMap) :=
    fun ν hν ↦ by
      obtain ⟨r, hr, hball⟩ := LinearPMap.isIsolatedSpectralPoint_iff.mp (hiso_W ν hν)
      let ρ := min (r / 2) (‖ν‖ / 2)
      have hρ0 : 0 < ρ := lt_min (half_pos hr) (half_pos (norm_pos_iff.mpr fun h ↦ h0W (h ▸ hν)))
      have hρr : ρ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
      rw [show P_pt ν = (T.toLinearMap.toPMap ⊤).rieszProjection (circleCycle ν ρ) from
        LinearPMap.pointRieszProjection_eq_rieszProjection (hiso_W ν hν)
          (LinearPMap.isSpectralCycle_circleCycle hball hρ0 hρr)]
      exact finiteDimensional_range_circleCycle_of_isCompactOperator hT hball hρ0 hρr
        (min_le_right _ _)
  suffices ∀ S : Finset ℂ, S ⊆ W → IsIdempotentElem (∑ ν ∈ S, P_pt ν) ∧
      FiniteDimensional ℂ (LinearMap.range (∑ ν ∈ S, P_pt ν).toLinearMap) ∧
      Module.finrank ℂ (LinearMap.range (∑ ν ∈ S, P_pt ν).toLinearMap) =
        ∑ ν ∈ S, Module.finrank ℂ (LinearMap.range (P_pt ν).toLinearMap) by
    rw [(this W Finset.Subset.rfl).2.2]; exact Finset.sum_congr rfl fun ν hν ↦
      finrank_range_pointRieszProjection_eq_algebraicMultiplicity
        hT (fun h ↦ h0W (h ▸ hν)) (hspec_W ν hν) (hα ν hν)
  intro S hSW; induction S using Finset.induction_on with
  | empty =>
    have hbot : LinearMap.range (∑ ν ∈ (∅ : Finset ℂ), P_pt ν).toLinearMap = ⊥ := by simp
    exact ⟨by simp [IsIdempotentElem], hbot ▸ inferInstance, by rw [hbot]; simp⟩
  | @insert ν S hνS ih =>
    obtain ⟨hS_idem, hS_fd, hS_fin⟩ := ih (Finset.Subset.trans (Finset.subset_insert ν S) hSW)
    have hνW := hSW (Finset.mem_insert_self ν S)
    set Q₁ : E →L[ℂ] E := P_pt ν; set Q₂ : E →L[ℂ] E := ∑ μ ∈ S, P_pt μ
    have h12 : Q₁ * Q₂ = 0 := by
      simp only [Q₁, Q₂, Finset.mul_sum]
      exact Finset.sum_eq_zero fun μ hμ ↦
        horth ν hνW μ (hSW (Finset.mem_insert_of_mem hμ)) (fun h ↦ hνS (h ▸ hμ))
    have h21 : Q₂ * Q₁ = 0 := by
      simp only [Q₁, Q₂, Finset.sum_mul]
      exact Finset.sum_eq_zero fun μ hμ ↦
        horth μ (hSW (Finset.mem_insert_of_mem hμ)) ν hνW (fun h ↦ hνS (h.symm ▸ hμ))
    have h11 : Q₁ * Q₁ = Q₁ := (hidem ν hνW).eq
    have hsum_idem : IsIdempotentElem (Q₁ + Q₂) := by
      rw [IsIdempotentElem, add_mul, mul_add, mul_add, h11, h12, h21, hS_idem.eq]; simp
    have hrange_eq : LinearMap.range (Q₁ + Q₂).toLinearMap =
        LinearMap.range Q₁.toLinearMap ⊔ LinearMap.range Q₂.toLinearMap := by
      refine le_antisymm (by rintro _ ⟨x, rfl⟩; exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩)
        (sup_le ?_ ?_)
      · rintro _ ⟨x, rfl⟩; refine ⟨Q₁ x, ?_⟩
        change Q₁ (Q₁ x) + Q₂ (Q₁ x) = Q₁ x
        rw [← mul_apply_eq_comp, h11, ← mul_apply_eq_comp, h21, zero_apply, add_zero]
      · rintro _ ⟨x, rfl⟩; refine ⟨Q₂ x, ?_⟩
        change Q₁ (Q₂ x) + Q₂ (Q₂ x) = Q₂ x
        rw [← mul_apply_eq_comp, h12, zero_apply, ← mul_apply_eq_comp, hS_idem.eq, zero_add]
    have hdisj : Disjoint (LinearMap.range Q₁.toLinearMap) (LinearMap.range Q₂.toLinearMap) := by
      rw [Submodule.disjoint_def]; rintro y ⟨u, rfl⟩ ⟨v, hv⟩
      have h0 : Q₁ (Q₂ v) = 0 := DFunLike.congr_fun h12 v
      have hv' : Q₂ v = Q₁ u := hv
      change Q₁ u = 0; rw [← DFunLike.congr_fun h11 u, mul_apply_eq_comp, ← hv', h0]
    have := hfin_pt ν hνW; have := hS_fd
    rw [Finset.sum_insert hνS, Finset.sum_insert hνS]; refine ⟨hsum_idem, ?_, ?_⟩
    · change FiniteDimensional ℂ (LinearMap.range (Q₁ + Q₂).toLinearMap)
      rw [hrange_eq]; exact Submodule.finiteDimensional_sup _ _
    · change Module.finrank ℂ (LinearMap.range (Q₁ + Q₂).toLinearMap) = _
      rw [hrange_eq]; have hdim := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range Q₁.toLinearMap) (LinearMap.range Q₂.toLinearMap)
      rw [hdisj.eq_bot, finrank_bot, add_zero] at hdim; rw [hdim, hS_fin]

/-- **Conservation of algebraic multiplicity** at an isolated nonzero spectral value `μ` of `A₀`:
if `closedBall μ r ∩ spectrum ℂ A₀ = {μ}`, then eventually `spectrum ℂ (A i) ∩ ball μ r` is
finite, nonempty, and its algebraic multiplicities sum to `algebraicMultiplicity A₀ μ α₀`. -/
theorem eventually_sum_algebraicMultiplicity_ball_eq {ι : Type*} {l : Filter ι}
    {A : ι → E →L[ℂ] E} {A₀ : E →L[ℂ] E}
    (hA : IsCollectivelyCompact (Set.range A)) (hA₀ : IsCompactOperator A₀)
    (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x)))
    {μ : ℂ} (hμ0 : μ ≠ 0) (hμ : μ ∈ spectrum ℂ A₀) {r : ℝ} (hr : 0 < r)
    (hiso : Metric.closedBall μ r ∩ spectrum ℂ A₀ = {μ})
    {α₀ : ℕ} (hα₀ : HasAscent A₀ μ α₀) :
    ∀ᶠ i in l, ∃ W : Finset ℂ, (W : Set ℂ) = spectrum ℂ (A i) ∩ Metric.ball μ r ∧ W.Nonempty ∧
      ∀ α : ℂ → ℕ, (∀ ν ∈ W, HasAscent (A i) ν (α ν)) →
        ∑ ν ∈ W, algebraicMultiplicity (A i) ν (α ν) = algebraicMultiplicity A₀ μ α₀ := by
  let ρ := min (r / 2) (‖μ‖ / 2)
  have hρ0 : 0 < ρ := lt_min (half_pos hr) (half_pos (norm_pos_iff.mpr hμ0))
  have hρr : ρ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hball_open : Metric.ball μ r ∩ (A₀.toLinearMap.toPMap ⊤).spectrum = {μ} := by
    rw [spectrum_toPMap_top]; ext z
    exact ⟨fun ⟨hzb, hzs⟩ ↦ hiso ▸ ⟨ball_subset_closedBall hzb, hzs⟩,
      fun hz ↦ by subst hz; exact ⟨Metric.mem_ball_self hr, hμ⟩⟩
  let C := circleCycle μ ρ; have hC₀ := LinearPMap.isSpectralCycle_circleCycle hball_open hρ0 hρr
  have h0tr : (0 : ℂ) ∉ Cycle.trace C := by
    rw [Cycle.trace_circleCycle, abs_of_pos hρ0, Metric.mem_sphere, dist_zero_left]
    linarith [min_le_right (r / 2) (‖μ‖ / 2), norm_pos_iff.mpr hμ0]
  have h0w : Cycle.windingNumber 0 C = 0 :=
    Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hρ0.le (by
      rw [dist_comm, dist_zero_right]; linarith [min_le_right (r / 2) (‖μ‖ / 2),
        norm_pos_iff.mpr hμ0])
  have hU_sub : spectrum ℂ A₀ ⊆ Metric.ball μ (ρ / 2) ∪ (Metric.closedBall μ r)ᶜ := fun z hz ↦ by
    by_cases hzc : z ∈ Metric.closedBall μ r
    · have hzm : z = μ := mem_singleton_iff.mp (hiso ▸ ⟨hzc, hz⟩)
      exact Or.inl (hzm ▸ Metric.mem_ball_self (half_pos hρ0))
    · exact Or.inr hzc
  have := finiteDimensional_range_circleCycle_of_isCompactOperator hA₀ hball_open hρ0 hρr
    (min_le_right _ _)
  have hfin_pos : 0 < Module.finrank ℂ
      (LinearMap.range ((A₀.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) := by
    by_contra h0; have hbot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
    refine LinearPMap.pointRieszProjection_ne_zero
      (isIsolatedSpectralPoint_of_isCompactOperator hA₀ hμ0 hμ) ?_
    ext x; rw [LinearPMap.pointRieszProjection_eq_circleCycle hball_open hρ0 hρr]
    have hx : ((A₀.toLinearMap.toPMap ⊤).rieszProjection (circleCycle μ ρ)) x ∈
        LinearMap.range ((A₀.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap := ⟨x, rfl⟩
    rw [hbot, Submodule.mem_bot] at hx; exact hx
  filter_upwards [eventually_spectrum_subset_of_isOpen hA hA₀ hlim
      (Metric.isOpen_ball.union Metric.isClosed_closedBall.isOpen_compl) hU_sub,
    eventually_isSpectralCycle_of_isCollectivelyCompact hA hA₀ hlim hC₀,
    eventually_finrank_range_rieszProjection_eq hA hA₀ hlim hC₀ h0tr h0w] with
    i hi_spec hi_cyc hi_rank
  have hWi_eq : spectrum ℂ (A i) ∩ Metric.ball μ r =
      spectrum ℂ (A i) ∩ {z : ℂ | z ∉ Cycle.trace C ∧ Cycle.windingNumber z C = 1} := by
    ext z; refine ⟨fun ⟨hzs, hzb⟩ ↦ ?_, fun ⟨hzs, _, h1⟩ ↦ ⟨hzs, ?_⟩⟩
    · rcases hi_spec hzs with hzm | hzc
      · refine ⟨hzs, ?_, Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
          ((Metric.mem_ball.mp hzm).trans (half_lt_self hρ0))⟩
        rw [Cycle.trace_circleCycle, abs_of_pos hρ0, Metric.mem_sphere]
        linarith [Metric.mem_ball.mp hzm, half_lt_self hρ0]
      · exact False.elim (hzc (ball_subset_closedBall hzb))
    · by_contra hnb
      have hzc := (hi_spec hzs).resolve_left fun h ↦
        hnb (Metric.mem_ball.mpr ((Metric.mem_ball.mp h).trans ((half_lt_self hρ0).trans hρr)))
      exact zero_ne_one ((Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hρ0.le
        (by_contra fun hle ↦ hzc (Metric.mem_closedBall.mpr ((not_lt.mp hle).trans hρr.le)))) ▸ h1)
  have hWi_fin : (spectrum ℂ (A i) ∩ Metric.ball μ r).Finite := by
    refine ((hA.isCompactOperator (mem_range_self i)).finite_spectrum_norm_ge
      (half_pos (norm_pos_iff.mpr hμ0))).subset fun z ⟨hzs, hzb⟩ ↦ ⟨hzs, ?_⟩
    have hzm := (hi_spec hzs).resolve_right fun hzc ↦ hzc (ball_subset_closedBall hzb)
    have hdz := (Metric.mem_ball.mp hzm).trans ((half_lt_self hρ0).trans_le (min_le_right _ _))
    rw [dist_eq_norm, norm_sub_rev] at hdz
    linarith [(congrArg norm (by abel : μ = (μ - z) + z)).trans_le (norm_add_le _ _)]
  refine ⟨hWi_fin.toFinset, hWi_fin.coe_toFinset, ?_, fun α hα ↦ ?_⟩
  · by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hP_zero : ((A i).toLinearMap.toPMap ⊤).rieszProjection C = 0 := by
      rw [LinearPMap.rieszProjection_eq_of_isSpectralCycle (by rwa [← hWi_eq,
            ← hWi_fin.coe_toFinset, hne, Finset.coe_empty] at hi_cyc)
          (LinearPMap.isSpectralCycle_empty_zero _), LinearPMap.rieszProjection_zero]
    exact absurd hi_rank (by
      rw [hP_zero, toLinearMap_zero, LinearMap.range_zero, finrank_bot]; exact hfin_pos.ne)
  · have h0W : (0 : ℂ) ∉ hWi_fin.toFinset := fun h0mem ↦ by
      rw [hWi_fin.mem_toFinset] at h0mem
      have h0m := (hi_spec h0mem.1).resolve_right fun hzc ↦ hzc (ball_subset_closedBall h0mem.2)
      rw [Metric.mem_ball, dist_zero_left] at h0m
      linarith [half_lt_self hρ0, min_le_right (r / 2) (‖μ‖ / 2)]
    rw [← finrank_range_rieszProjection_eq_sum_algebraicMultiplicity
        (hA.isCompactOperator (mem_range_self i)) h0W
        (by rwa [hWi_fin.coe_toFinset, hWi_eq]) hα,
      hi_rank, ← LinearPMap.pointRieszProjection_eq_circleCycle hball_open hρ0 hρr,
      finrank_range_pointRieszProjection_eq_algebraicMultiplicity hA₀ hμ0 hμ hα₀]

/-- **Spectral point persistence** at `μ ∈ spectrum ℂ A₀ \ {0}` in `Metric.ball μ r`. -/
theorem eventually_exists_mem_spectrum_ball {ι : Type*} {l : Filter ι}
    {A : ι → E →L[ℂ] E} {A₀ : E →L[ℂ] E}
    (hA : IsCollectivelyCompact (Set.range A)) (hA₀ : IsCompactOperator A₀)
    (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x)))
    {μ : ℂ} (hμ0 : μ ≠ 0) (hμ : μ ∈ spectrum ℂ A₀) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in l, ∃ ν ∈ spectrum ℂ (A i), ν ∈ Metric.ball μ r := by
  obtain ⟨r₀, hr₀, hball⟩ := LinearPMap.isIsolatedSpectralPoint_iff.mp
    (isIsolatedSpectralPoint_of_isCompactOperator hA₀ hμ0 hμ)
  rw [spectrum_toPMap_top] at hball
  set r₁ := min (r₀ / 2) r; have hr₁ : 0 < r₁ := lt_min (half_pos hr₀) hr
  have hiso : Metric.closedBall μ r₁ ∩ spectrum ℂ A₀ = {μ} := by
    ext z; exact ⟨fun ⟨hzc, hzs⟩ ↦ hball ▸ ⟨Metric.mem_ball.mpr
        ((Metric.mem_closedBall.mp hzc).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₀))),
      hzs⟩, fun hz ↦ by subst hz; exact ⟨Metric.mem_closedBall_self hr₁.le, hμ⟩⟩
  obtain ⟨α₀, hα₀⟩ := exists_hasAscent_of_isCompactOperator hA₀ hμ0
  filter_upwards [eventually_sum_algebraicMultiplicity_ball_eq hA hA₀ hlim hμ0 hμ hr₁ hiso hα₀]
    with i ⟨W, hW, ⟨ν, hν⟩, _⟩
  have hν' : ν ∈ spectrum ℂ (A i) ∩ Metric.ball μ r₁ := hW ▸ hν
  exact ⟨ν, hν'.1, Metric.ball_subset_ball (min_le_right _ _) hν'.2⟩

/-- **Continuity of the Gelfand spectral radius under collective compactness (complex case).** -/
theorem tendsto_gelfandRadius_of_isCollectivelyCompact {ι : Type*} {l : Filter ι}
    {A : ι → E →L[ℂ] E} {A₀ : E →L[ℂ] E}
    (hA : IsCollectivelyCompact (Set.range A)) (hA₀ : IsCompactOperator A₀)
    (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x))) :
    Tendsto (fun i ↦ gelfandRadius (A i)) l (𝓝 (gelfandRadius A₀)) := by
  rcases subsingleton_or_nontrivial E with hsub | _
  · simp only [fun T : E →L[ℂ] E ↦
      (Subsingleton.elim T 0 ▸ gelfandRadius_zero : gelfandRadius T = 0)]
    exact tendsto_const_nhds
  rw [Metric.tendsto_nhds]; intro ε hε
  set ρ₀ := gelfandRadius A₀; have hρ₀ : 0 ≤ ρ₀ := gelfandRadius_nonneg A₀
  have hU_sub : spectrum ℂ A₀ ⊆ Metric.ball (0 : ℂ) (ρ₀ + ε / 2) := fun z hz ↦ by
    have hle : (‖z‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal ρ₀ := by
      rw [← spectrum.spectralRadius_eq_gelfandRadius, spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun k _ ↦ (‖k‖₊ : ℝ≥0∞)) z hz
    rw [ENNReal.coe_nnreal_eq, ENNReal.ofReal_le_ofReal_iff hρ₀, coe_nnNorm] at hle
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hupper : ∀ᶠ i in l, gelfandRadius (A i) < ρ₀ + ε := by
    let r : ℝ≥0 := ⟨ρ₀ + ε / 2, by positivity⟩
    filter_upwards [eventually_spectrum_subset_of_isOpen hA hA₀ hlim Metric.isOpen_ball hU_sub]
      with i hi
    have hlt := spectrum.spectralRadius_lt_of_forall_lt (A i) (r := r) fun z hz ↦
      eNorm_lt_coe.mpr <| NNReal.coe_lt_coe.mp (show (‖z‖₊ : ℝ) < ρ₀ + ε / 2 from
        by simpa [Metric.mem_ball, dist_zero_right] using hi hz)
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hlt
    have hlt_real : gelfandRadius (A i) ≤ ρ₀ + ε / 2 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
        (hlt.le.trans_eq ENNReal.ofReal_coe_nnreal.symm)
    linarith
  have hlower : ∀ᶠ i in l, ρ₀ - ε < gelfandRadius (A i) := by
    by_cases hρε : ρ₀ < ε
    · exact Eventually.of_forall fun i ↦ (sub_neg.mpr hρε).trans_le (gelfandRadius_nonneg (A i))
    · have hρ_pos : 0 < ρ₀ := lt_of_lt_of_le (half_pos hε) (by linarith)
      obtain ⟨μ, hμ, hμ_sr⟩ := spectrum.exists_eNorm_eq_spectralRadius A₀
      have hμ_norm : ‖μ‖ = ρ₀ := by
        rw [spectrum.spectralRadius_eq_gelfandRadius, ← ofReal_norm] at hμ_sr
        exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg μ) hρ₀).mp hμ_sr
      filter_upwards [eventually_exists_mem_spectrum_ball hA hA₀ hlim
          (norm_pos_iff.mp (hμ_norm ▸ hρ_pos)) hμ hε] with i ⟨ν, hν, hνb⟩
      have hdist : ‖μ - ν‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hνb
      have hν_le : ‖ν‖ ≤ gelfandRadius (A i) := by
        have hsr : (‖ν‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (A i) := by
          rw [spectralRadius_eq_of_unital]; exact le_iSup₂ (f := fun k _ ↦ (‖k‖₊ : ℝ≥0∞)) ν hν
        rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.coe_nnreal_eq,
          ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg (A i)), coe_nnNorm] at hsr
        exact hsr
      have htri := norm_sub_norm_le μ ν; linarith
  filter_upwards [hupper, hlower] with i h1 h2
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma gelfandRadius_complexify_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] X) : gelfandRadius T.complexify = gelfandRadius T :=
  tendsto_nhds_unique (tendsto_gelfandRadius T.complexify) <|
    (tendsto_gelfandRadius T).congr fun k ↦ by rw [← complexify_pow, norm_complexify]

/-- **Continuity of the Gelfand spectral radius (real Banach spaces)** via `Complexification`. -/
theorem tendsto_gelfandRadius_real_of_isCollectivelyCompact {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {ι : Type*} {l : Filter ι}
    {A : ι → X →L[ℝ] X} {A₀ : X →L[ℝ] X}
    (hA : IsCollectivelyCompact (Set.range A)) (hA₀ : IsCompactOperator A₀)
    (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x))) :
    Tendsto (fun i ↦ gelfandRadius (A i)) l (𝓝 (gelfandRadius A₀)) := by
  have hA_c : IsCollectivelyCompact (Set.range fun i ↦ (A i).complexify) :=
    (show (Set.range fun i ↦ (A i).complexify) = ContinuousLinearMap.complexify '' Set.range A by
      ext; simp) ▸ hA.complexify
  have hA₀_c : IsCompactOperator A₀.complexify := (isCollectivelyCompact_singleton_iff _).mp
    (by simpa using ((isCollectivelyCompact_singleton_iff A₀).mpr hA₀).complexify)
  have hlim_c : ∀ z : Complexification X,
      Tendsto (fun i ↦ (A i).complexify z) l (𝓝 (A₀.complexify z)) := fun z ↦ by
    rw [show (fun i ↦ (A i).complexify z) = fun i ↦ (Complexification.equivProd X).symm
        (A i z.re, A i z.im) from funext fun i ↦ Complexification.ext (by simp) (by simp),
      show A₀.complexify z = (Complexification.equivProd X).symm (A₀ z.re, A₀ z.im) from
        Complexification.ext (by simp) (by simp)]
    exact ((Complexification.equivProd X).symm.continuous.tendsto _).comp
      ((hlim z.re).prodMk_nhds (hlim z.im))
  simpa only [gelfandRadius_complexify_aux] using
    tendsto_gelfandRadius_of_isCollectivelyCompact hA_c hA₀_c hlim_c

end ResolventStability

/-! ## 5. Concrete `ℓ²(ℕ, ℂ)` Positive and Sharpness Witnesses -/

section Witnesses

private def l2BasisVec (k : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 k (1 : ℂ)

private lemma l2BasisVec_norm (k : ℕ) : ‖l2BasisVec k‖ = 1 := by simp [l2BasisVec, lp.norm_single]

private lemma inner_l2BasisVec (k : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    inner ℂ (l2BasisVec k) x = x k := by simp [l2BasisVec, lp.inner_single_left]

private lemma norm_apply_l2_le (x : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) : ‖x k‖ ≤ ‖x‖ :=
  (norm_inner_le_norm (l2BasisVec k) x).trans_eq' (by rw [inner_l2BasisVec]) |>.trans_eq
    (by rw [l2BasisVec_norm, one_mul])

private lemma tendsto_l2_coord_zero (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Tendsto (fun n ↦ x n) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n ↦ ‖x n‖ ^ (2 : ℝ)) atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using ((lp.memℓp x).summable (by norm_num)).tendsto_cofinite_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq : Tendsto (fun n ↦ (‖x n‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) atTop (𝓝 ((0 : ℝ) ^ (1 / 2 : ℝ))) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp h0
  rw [Real.zero_rpow (by norm_num)] at hsq; exact hsq.congr fun n ↦ by
    rw [← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]

private lemma isCompactOperator_rankOne_l2 (u v : lp (fun _ : ℕ ↦ ℂ) 2) :
    IsCompactOperator ((innerSL ℂ u).smulRight v) :=
  (show (((innerSL ℂ u).smulRight v : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
      lp (fun _ : ℕ ↦ ℂ) 2 → lp (fun _ : ℕ ↦ ℂ) 2) =
      (ContinuousLinearMap.toSpanSingleton ℂ v).comp (innerSL ℂ u) by ext x; simp) ▸
    ((isCompactOperator_id (E := ℂ)).comp_clm (innerSL ℂ u)).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ v)

/-- Rank-one operator sequence `A_n x = (x 0 + x (n + 1)) • e₀` on `ℓ²(ℕ, ℂ)`. -/
def anselonePosSeq (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (innerSL ℂ (l2BasisVec 0 + l2BasisVec (n + 1))).smulRight (l2BasisVec 0)

/-- Limit rank-one operator `A₀ x = (x 0) • e₀` on `ℓ²(ℕ, ℂ)`. -/
def anselonePosLim : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (innerSL ℂ (l2BasisVec 0)).smulRight (l2BasisVec 0)

/-- **Positive infinite-dimensional witness on `ℓ²(ℕ, ℂ)`:** `anselonePosSeq n` is collectively
compact, converges strongly to `anselonePosLim` with `‖anselonePosSeq n - anselonePosLim‖ = 1`,
yet satisfies squared-norm convergence and spectral radius continuity. -/
theorem anselone_positive_l2_witness :
    IsCollectivelyCompact (Set.range anselonePosSeq) ∧ IsCompactOperator anselonePosLim ∧
      (∀ x, Tendsto (fun n ↦ anselonePosSeq n x) atTop (𝓝 (anselonePosLim x))) ∧
      (∀ n, ‖anselonePosSeq n - anselonePosLim‖ = 1) ∧
      Tendsto (fun n ↦ ‖(anselonePosSeq n - anselonePosLim) ^ 2‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ gelfandRadius (anselonePosSeq n)) atTop
        (𝓝 (gelfandRadius anselonePosLim)) := by
  have happly_seq : ∀ n (x : lp (fun _ : ℕ ↦ ℂ) 2),
      anselonePosSeq n x = (x 0 + x (n + 1)) • l2BasisVec 0 := fun n x ↦ by
    simp [anselonePosSeq, inner_l2BasisVec]
  have happly_sub : ∀ n (x : lp (fun _ : ℕ ↦ ℂ) 2),
      (anselonePosSeq n - anselonePosLim) x = x (n + 1) • l2BasisVec 0 := fun n x ↦ by
    rw [sub_apply, happly_seq]; simp [anselonePosLim, inner_l2BasisVec, add_smul]
  have hcoll : IsCollectivelyCompact (Set.range anselonePosSeq) := by
    refine ((isCompact_closedBall (0 : ℂ) 2).image (continuous_id.smul continuous_const :
        Continuous fun c : ℂ ↦ c • l2BasisVec 0)).totallyBounded.subset fun y hy ↦ ?_
    obtain ⟨_, ⟨n, rfl⟩, x, hx, rfl⟩ := mem_iUnion₂.mp hy
    exact ⟨x 0 + x (n + 1), mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans
      ((add_le_add (norm_apply_l2_le x 0) (norm_apply_l2_le x (n + 1))).trans
        (by linarith [mem_closedBall_zero_iff.mp hx]))),
      (happly_seq n x).symm⟩
  have hlim_comp := isCompactOperator_rankOne_l2 (l2BasisVec 0) (l2BasisVec 0)
  have hstrong :
      ∀ x, Tendsto (fun n ↦ anselonePosSeq n x) atTop (𝓝 (anselonePosLim x)) := fun x ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero,
      show (fun n ↦ ‖anselonePosSeq n x - anselonePosLim x‖) = fun n ↦ ‖x (n + 1)‖ from
        funext fun n ↦ (by rw [← sub_apply, happly_sub, norm_smul, l2BasisVec_norm, mul_one])]
    exact tendsto_zero_iff_norm_tendsto_zero.mp
      ((tendsto_l2_coord_zero x).comp (tendsto_add_atTop_nat 1))
  have hnorm_eq : ∀ n, ‖anselonePosSeq n - anselonePosLim‖ = 1 := fun n ↦ by
    refine le_antisymm (opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
    · rw [happly_sub, norm_smul, l2BasisVec_norm, mul_one, one_mul]
      exact norm_apply_l2_le x (n + 1)
    · have hsub : (anselonePosSeq n - anselonePosLim) (l2BasisVec (n + 1)) = l2BasisVec 0 := by
        rw [happly_sub]; simp [l2BasisVec, lp.single_apply]
      have hle := (anselonePosSeq n - anselonePosLim).le_opNorm (l2BasisVec (n + 1))
      rw [hsub, l2BasisVec_norm, l2BasisVec_norm, mul_one] at hle; exact hle
  exact ⟨hcoll, hlim_comp, hstrong, hnorm_eq, tendsto_norm_sub_sq hcoll hlim_comp hstrong,
    tendsto_gelfandRadius_of_isCollectivelyCompact hcoll hlim_comp hstrong⟩

/-- Rank-one orthogonal projection `P_n x = (x n) • e_n` on `ℓ²(ℕ, ℂ)`. -/
def anseloneNegSeq (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (innerSL ℂ (l2BasisVec n)).smulRight (l2BasisVec n)

/-- **Sharpness counterexample on `ℓ²(ℕ, ℂ)`:** `anseloneNegSeq n` converges strongly to `0`,
yet is not collectively compact and has constant Gelfand spectral radius `1`. -/
theorem anselone_negative_l2_witness :
    (∀ n, IsCompactOperator (anseloneNegSeq n)) ∧
      (∀ x, Tendsto (fun n ↦ anseloneNegSeq n x) atTop (𝓝 (0 : lp (fun _ : ℕ ↦ ℂ) 2))) ∧
      ¬ IsCollectivelyCompact (Set.range anseloneNegSeq) ∧
      (∀ n, gelfandRadius (anseloneNegSeq n) = 1) ∧
      ¬ Tendsto (fun n ↦ gelfandRadius (anseloneNegSeq n)) atTop
        (𝓝 (gelfandRadius (0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))) := by
  have happly : ∀ n (x : lp (fun _ : ℕ ↦ ℂ) 2), anseloneNegSeq n x = x n • l2BasisVec n :=
    fun n x ↦ by simp [anseloneNegSeq, inner_l2BasisVec]
  have hstrong : ∀ x, Tendsto (fun n ↦ anseloneNegSeq n x) atTop (𝓝 0) := fun x ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero, show (fun n ↦ ‖anseloneNegSeq n x‖) =
        fun n ↦ ‖x n‖ from funext fun n ↦ (by rw [happly, norm_smul, l2BasisVec_norm, mul_one])]
    exact tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_l2_coord_zero x)
  have hnot_coll : ¬ IsCollectivelyCompact (Set.range anseloneNegSeq) := fun hcoll ↦ by
    obtain ⟨t, htfin, ht⟩ := Metric.totallyBounded_iff.mp hcoll (1 / 2) (by norm_num)
    have hmem : ∀ n : ℕ, l2BasisVec n ∈ ⋃ y ∈ t, Metric.ball y (1 / 2) := fun n ↦
      ht (mem_biUnion (mem_range_self n) ⟨l2BasisVec n,
        mem_closedBall_zero_iff.mpr (l2BasisVec_norm n).le,
        by rw [happly]; simp [l2BasisVec, lp.single_apply]⟩)
    choose c hc_mem hc_ball using fun n ↦ mem_iUnion₂.mp (hmem n)
    obtain ⟨m, n, hmn, hcmn⟩ := htfin.exists_ne_map_eq_of_infinite fun n : ℕ ↦ (⟨c n, hc_mem n⟩ : t)
    have hdist_le : dist (l2BasisVec m) (l2BasisVec n) < 1 := by
      have hceq : c m = c n := congrArg Subtype.val hcmn
      have h2 := mem_ball_comm.mp (hc_ball n); rw [← hceq] at h2
      exact (dist_triangle _ (c m) _).trans_lt
        ((add_lt_add (mem_ball.mp (hc_ball m)) h2).trans_eq (add_halves 1))
    have hdist_ge : (1 : ℝ) ≤ dist (l2BasisVec m) (l2BasisVec n) := by
      rw [dist_eq_norm]; exact (show (1 : ℝ) = ‖(l2BasisVec m - l2BasisVec n) m‖ by
        simp [l2BasisVec, lp.single_apply, hmn]).trans_le (norm_apply_l2_le _ m)
    linarith
  have hrad : ∀ n, gelfandRadius (anseloneNegSeq n) = 1 := fun n ↦
    IsIdempotentElem.gelfandRadius_eq_one
      (by ext x; rw [mul_apply_eq_comp, happly, happly]; simp [l2BasisVec, lp.single_apply])
      fun h0 ↦ by
        have h := congrArg (fun T ↦ ‖T (l2BasisVec n)‖) h0
        rw [happly, zero_apply, norm_zero] at h; simp [l2BasisVec, lp.single_apply] at h
  refine ⟨fun n ↦ isCompactOperator_rankOne_l2 _ _, hstrong, hnot_coll, hrad, fun ht ↦ ?_⟩
  rw [gelfandRadius_zero] at ht; have heq : (1 : ℝ) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) (ht.congr fun n ↦ hrad n)
  norm_num at heq

end Witnesses

end ContinuousLinearMap

end
