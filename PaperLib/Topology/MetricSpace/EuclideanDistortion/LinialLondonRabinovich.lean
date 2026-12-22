module

public import PaperLib.Topology.MetricSpace.EuclideanDistortion.SemimetricNegativeType
public import PaperLib.Topology.MetricSpace.EuclideanDistortion.CenteredMatrix

import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Finite Determination and Conic Duality for Euclidean Bi-Lipschitz Distortion

This module establishes the two foundational structural theorems governing bi-Lipschitz
embeddings of semimetric spaces $(X, d)$ into Euclidean and Hilbert spaces:

1. **Wells–Williams finite determination**
   (`Metric.IsSemimetric.exists_hilbert_hasSemimetricDistortion_iff_forall_finset` and finite-space
   corollaries): a semimetric space $(X, d)$ admits a bi-Lipschitz embedding of distortion at most
   $C \ge 1$ into some real Hilbert space $H$ (in the same universe as $X$) if and only if every
   finite subset $s \subseteq X$ embeds into $\mathbb{R}^{|s|}$ with distortion at most $C$. In
   particular, for every finite semimetric space, the $\ell^2(\mathbb{N})$-distortion $c_2(X, d)$
   equals the finite-dimensional Euclidean distortion $c_{\mathbb{R}^{|X|}}(X, d)$.
2. **Linial–London–Rabinovich conic / SDP duality and max-ratio formula**
   (`Matrix.llrRatio`,
   `Metric.IsSemimetric.exists_euclidean_hasSemimetricDistortion_iff_forall_centeredPosSemidef`,
   `Metric.IsSemimetric.infEuclideanDistortion_ne_top_of_finite`,
   `Metric.IsSemimetric.toReal_infEuclideanDistortion_sq_eq_max_one_sSup`, and
   `Metric.IsSemimetric.toReal_infEuclideanDistortion_sq_eq_sSup_of_not_strictTwoNeg`):
   a finite semimetric space $(\iota, d)$ embeds into $\mathbb{R}^{|\iota|}$
   (or $\ell^2(\mathbb{N})$, or any real Hilbert space) with distortion at most $C \ge 1$ if and
   only if $\mathrm{distortedQuad}(d^2, C, Q) \le 0$ for every centered positive semidefinite
   matrix $Q \in \mathcal{O}_\iota(\mathbb{R})$. Consequently, every finite semimetric space has
   finite Euclidean distortion satisfying
   $$c_2(\iota, d)^2 = \max\!\left\{1,\, \sup_{Q \in \mathcal{O}_\iota^1(\mathbb{R})}
     \frac{\sum_{Q_{ij} > 0} d(i, j)^2 Q_{ij}}{-\sum_{Q_{ij} < 0} d(i, j)^2 Q_{ij}}\right\},$$
   and the $\max\{1, \cdot\}$ simplifies to the supremum alone whenever $(\iota, d)$ fails strict
   semimetric $2$-negative type.

## Main declarations

* `Metric.IsSemimetric.exists_hilbert_hasSemimetricDistortion_iff_exists_euclidean`,
  `Metric.IsSemimetric.exists_lp2_hasSemimetricDistortion_iff_exists_euclidean`:
  isometric dimension reduction to $\mathbb{R}^{|\iota|}$ on finite semimetrics.
* `Metric.IsSemimetric.exists_hilbert_hasSemimetricDistortion_iff_forall_finset`,
  `Metric.IsSemimetric.exists_hilbert_hasSemimetricDistortion_iff_forall_finset_lp2`,
  `Metric.IsSemimetric.infEuclideanDistortion_le_ofReal_iff_forall_finset`,
  `Metric.IsSemimetric.infEuclideanDistortion_eq_infFiniteEuclideanDistortion`:
  Wells–Williams compactness theorem for Hilbertian bi-Lipschitz embeddings.
* `Matrix.llrRatio`, `Matrix.llrRatio_def`, `Matrix.llrRatio_zero`, `Matrix.llrRatio_nonneg`,
  `Matrix.llrRatio_smul`, `Matrix.llrRatio_le_sq_iff`, `Matrix.sq_lt_llrRatio_iff`,
  `Matrix.one_le_llrRatio_iff`, `Matrix.continuousOn_llrRatio`:
  the Linial–London–Rabinovich positive-to-negative quadratic ratio on centered positive
  semidefinite matrices.
* `Metric.IsSemimetric.exists_euclidean_hasSemimetricDistortion_iff_forall_centeredPosSemidef`,
  `Metric.IsSemimetric.exists_lp2_hasSemimetricDistortion_iff_forall_centeredPosSemidef`,
  `Metric.IsSemimetric.exists_hilbert_hasSemimetricDistortion_iff_forall_centeredPosSemidef`:
  Hahn–Banach conic separation characterization of Euclidean bi-Lipschitz embeddability.
* `Metric.IsSemimetric.infEuclideanDistortion_ne_top_of_finite`,
  `Metric.IsSemimetric.toReal_infEuclideanDistortion_sq_eq_max_one_sSup`,
  `Metric.IsSemimetric.toReal_infEuclideanDistortion_sq_eq_sSup_of_not_strictTwoNeg`:
  finiteness of Euclidean distortion and exact max-ratio characterization.

## References

* Gavin Robertson, *Negative type and bi-lipschitz embeddings into Hilbert space*,
  arXiv:2309.16070 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

universe u

/-! ### Finite-Dimensional Spectral Factorization and Isometric Dimension Reduction -/

namespace Metric

section EuclideanHelpers

private noncomputable def euclideanToLp2 (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun k ↦ if hk : k < n then x.ofLp ⟨k, hk⟩ else 0, memℓp_gen <| by
    refine summable_of_ne_finset_zero (s := Finset.range n) fun k hk ↦ ?_
    have hkn : ¬ k < n := by simpa [Finset.mem_range] using hk
    simp [hkn]⟩

private lemma dist_euclideanToLp2 {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    dist (euclideanToLp2 n x) (euclideanToLp2 n y) = dist x y := by
  have h2pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h2eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  have hnorm : ‖euclideanToLp2 n x - euclideanToLp2 n y‖ ^ 2 =
      ∑' k : ℕ, ‖euclideanToLp2 n x k - euclideanToLp2 n y k‖ ^ 2 := by
    simpa only [h2eq, Real.rpow_two, FunLike.coe_sub, Pi.sub_apply] using
      lp.norm_rpow_eq_tsum h2pos (euclideanToLp2 n x - euclideanToLp2 n y)
  rw [hnorm, tsum_eq_sum (s := Finset.range n) fun k hk ↦ by
    have hkn : ¬ k < n := by simpa [Finset.mem_range] using hk
    simp [euclideanToLp2, hkn]]
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ‖euclideanToLp2 n x k - euclideanToLp2 n y k‖ ^ 2) n]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [euclideanToLp2, i.isLt, Real.norm_eq_abs, sq_abs]

private lemma exists_euclidean_inner_eq_of_posSemidef {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    ∃ Φ : ι → EuclideanSpace ℝ (Fin (Fintype.card ι)),
      ∀ i j : ι, ⟪Φ i, Φ j⟫_ℝ = A i j := by
  classical
  let hH : A.IsHermitian := hA.isHermitian
  let μ : ι → ℝ := hH.eigenvalues
  let v : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι) := hH.eigenvectorBasis
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let Φ : ι → EuclideanSpace ℝ (Fin (Fintype.card ι)) := fun i ↦
    WithLp.toLp 2 fun r : Fin (Fintype.card ι) ↦ Real.sqrt (μ (e r)) * (v (e r)).ofLp i
  refine ⟨Φ, fun i j ↦ ?_⟩
  have hspec : A i j = ∑ k : ι, μ k * ((v k).ofLp i * (v k).ofLp j) := by
    conv_lhs => rw [hH.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, Matrix.star_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply, star_trivial, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (v k).ofLp i * μ k * (v k).ofLp j = μ k * ((v k).ofLp i * (v k).ofLp j)
    ring
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hspec,
    ← e.sum_comp (fun k : ι ↦ μ k * ((v k).ofLp i * (v k).ofLp j))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Φ, star_trivial]
  have hsq : Real.sqrt (μ (e r)) * Real.sqrt (μ (e r)) = μ (e r) :=
    Real.mul_self_sqrt (hA.eigenvalues_nonneg (e r))
  calc (Real.sqrt (μ (e r)) * (v (e r)).ofLp j) * (Real.sqrt (μ (e r)) * (v (e r)).ofLp i)
      = (Real.sqrt (μ (e r)) * Real.sqrt (μ (e r))) * ((v (e r)).ofLp i * (v (e r)).ofLp j) := by
        ring
    _ = μ (e r) * ((v (e r)).ofLp i * (v (e r)).ofLp j) := by rw [hsq]

private lemma posSemidef_gram {ι : Type*} [Finite ι] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (φ : ι → H) :
    (Matrix.of fun i j : ι ↦ ⟪φ i, φ j⟫_ℝ).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, real_inner_comm]
  · have hsum : (star c ⬝ᵥ ((Matrix.of fun i j : ι ↦ ⟪φ i, φ j⟫_ℝ) *ᵥ c)) =
        ‖∑ i : ι, c i • φ i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, inner_sum,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    exact sq_nonneg _

private lemma exists_euclidean_dist_eq_of_inner {ι : Type*} [Fintype ι] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (φ : ι → H) :
    ∃ ψ : ι → EuclideanSpace ℝ (Fin (Fintype.card ι)),
      ∀ i j : ι, dist (ψ i) (ψ j) = dist (φ i) (φ j) := by
  obtain ⟨ψ, hψ⟩ := exists_euclidean_inner_eq_of_posSemidef (posSemidef_gram φ)
  refine ⟨ψ, fun i j ↦ ?_⟩
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_eq_norm, dist_eq_norm, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    real_inner_sub_sub_self, real_inner_sub_sub_self]
  simp only [hψ, Matrix.of_apply]

/-- For a finite semimetric space $(\iota, d)$, bi-Lipschitz embeddability into some real Hilbert
space is equivalent to bi-Lipschitz embeddability into $\mathbb{R}^{|\iota|}$. -/
theorem IsSemimetric.exists_hilbert_hasSemimetricDistortion_iff_exists_euclidean
    {ι : Type u} [Fintype ι] {d : ι → ι → ℝ} (_ : IsSemimetric d) {C : ℝ} (_ : 1 ≤ C) :
    (∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (Φ : ι → H), HasSemimetricDistortion d dist C Φ) ↔
      ∃ Φ : ι → EuclideanSpace ℝ (Fin (Fintype.card ι)),
        HasSemimetricDistortion d dist C Φ := by
  refine ⟨fun ⟨H, _, _, _, Φ, hΦ⟩ ↦ ?_, fun ⟨Φ, hΦ⟩ ↦ ?_⟩
  · obtain ⟨s, hs, h⟩ := hasSemimetricDistortion_iff.mp hΦ
    obtain ⟨ψ, hψ⟩ := exists_euclidean_dist_eq_of_inner Φ
    exact ⟨ψ, hasSemimetricDistortion_iff.mpr ⟨s, hs, fun i j ↦ by simpa only [hψ i j] using h i j⟩⟩
  · obtain ⟨s, hs, h⟩ := hasSemimetricDistortion_iff.mp hΦ
    let e : ULift.{u} (Fin (Fintype.card ι)) ≃ Fin (Fintype.card ι) := Equiv.ulift
    let Φ' : ι → EuclideanSpace ℝ (ULift.{u} (Fin (Fintype.card ι))) := fun i ↦
      WithLp.toLp 2 fun k ↦ (Φ i).ofLp (e k)
    refine ⟨EuclideanSpace ℝ (ULift.{u} (Fin (Fintype.card ι))),
      inferInstance, inferInstance, inferInstance, Φ',
      hasSemimetricDistortion_iff.mpr ⟨s, hs, fun i j ↦ ?_⟩⟩
    have hdist : dist (Φ' i) (Φ' j) = dist (Φ i) (Φ j) := by
      refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
      rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, ← e.sum_comp]
      rfl
    rw [hdist]
    exact h i j

/-- For a finite semimetric space $(\iota, d)$, bi-Lipschitz embeddability into $\ell^2(\mathbb{N})$
is equivalent to bi-Lipschitz embeddability into $\mathbb{R}^{|\iota|}$. -/
theorem IsSemimetric.exists_lp2_hasSemimetricDistortion_iff_exists_euclidean
    {ι : Type*} [Fintype ι] {d : ι → ι → ℝ} (_ : IsSemimetric d) {C : ℝ} (_ : 1 ≤ C) :
    (∃ Φ : ι → lp (fun _ : ℕ ↦ ℝ) 2, HasSemimetricDistortion d dist C Φ) ↔
      ∃ Φ : ι → EuclideanSpace ℝ (Fin (Fintype.card ι)),
        HasSemimetricDistortion d dist C Φ := by
  refine ⟨fun ⟨Φ, hΦ⟩ ↦ ?_, fun ⟨Φ, hΦ⟩ ↦ ?_⟩
  · obtain ⟨s, hs, h⟩ := hasSemimetricDistortion_iff.mp hΦ
    obtain ⟨ψ, hψ⟩ := exists_euclidean_dist_eq_of_inner Φ
    exact ⟨ψ, hasSemimetricDistortion_iff.mpr ⟨s, hs, fun i j ↦ by simpa only [hψ i j] using h i j⟩⟩
  · obtain ⟨s, hs, h⟩ := hasSemimetricDistortion_iff.mp hΦ
    exact ⟨fun i ↦ euclideanToLp2 (Fintype.card ι) (Φ i),
      hasSemimetricDistortion_iff.mpr ⟨s, hs,
        fun i j ↦ by simpa only [dist_euclideanToLp2] using h i j⟩⟩

end EuclideanHelpers

/-! ### Wells–Williams Finite Determination of Hilbertian Bi-Lipschitz Distortion -/

section WellsWilliams

private lemma tendsto_finsetSum {α β ι : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma exists_hilbert_of_forall_finset_nonempty {X : Type u} {d : X → X → ℝ}
    (hd : IsSemimetric d) {C : ℝ} (hC : 1 ≤ C) (x₀ : X)
    (hfin : ∀ s : Finset X, ∃ φ : s → EuclideanSpace ℝ (Fin s.card),
      HasSemimetricDistortion (fun a b : s ↦ d a.val b.val) dist C φ) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (Φ : X → H), HasSemimetricDistortion d dist C Φ := by
  classical
  have hC_nonneg : 0 ≤ C := zero_le_one.trans hC
  have hnorm_emb : ∀ s : Finset X,
      ∃ ψ : ↥(insert x₀ s) → EuclideanSpace ℝ (Fin (insert x₀ s).card),
        ψ ⟨x₀, Finset.mem_insert_self x₀ s⟩ = 0 ∧
        ∀ a b : ↥(insert x₀ s),
          d a.val b.val ≤ dist (ψ a) (ψ b) ∧ dist (ψ a) (ψ b) ≤ C * d a.val b.val := by
    intro s
    let t : Finset X := insert x₀ s
    obtain ⟨φ, hφ_dist⟩ := hfin t
    obtain ⟨r, hr_pos, hφ⟩ := hasSemimetricDistortion_iff.mp hφ_dist
    let a₀ : t := ⟨x₀, Finset.mem_insert_self x₀ s⟩
    let ψ : t → EuclideanSpace ℝ (Fin t.card) := fun a ↦ r⁻¹ • (φ a - φ a₀)
    refine ⟨ψ, show r⁻¹ • (φ a₀ - φ a₀) = 0 by simp, fun a b ↦ ?_⟩
    have hdist : dist (ψ a) (ψ b) = r⁻¹ * dist (φ a) (φ b) := by
      simp only [ψ, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
    rw [hdist]
    refine ⟨?_, ?_⟩
    · calc d a.val b.val = r⁻¹ * (r * d a.val b.val) := by field_simp [hr_pos.ne']
        _ ≤ r⁻¹ * dist (φ a) (φ b) :=
            mul_le_mul_of_nonneg_left (hφ a b).1 (inv_nonneg.mpr hr_pos.le)
    · calc r⁻¹ * dist (φ a) (φ b) ≤ r⁻¹ * (r * C * d a.val b.val) :=
            mul_le_mul_of_nonneg_left (hφ a b).2 (inv_nonneg.mpr hr_pos.le)
        _ = C * d a.val b.val := by field_simp [hr_pos.ne']
  choose ψ hψ_zero hψ_dist using hnorm_emb
  let Kseq : Finset X → X × X → ℝ := fun s p ↦
    if h : p.1 ∈ insert x₀ s ∧ p.2 ∈ insert x₀ s then
      ⟪ψ s ⟨p.1, h.1⟩, ψ s ⟨p.2, h.2⟩⟫_ℝ
    else 0
  let B : X × X → ℝ := fun p ↦ C ^ 2 * d p.1 x₀ * d p.2 x₀
  let S : Set (X × X → ℝ) := {F : X × X → ℝ | ∀ p : X × X, F p ∈ Set.Icc (-B p) (B p)}
  have hB_nonneg (p : X × X) : 0 ≤ B p :=
    mul_nonneg (mul_nonneg (sq_nonneg C) (hd.nonneg p.1 x₀)) (hd.nonneg p.2 x₀)
  have hKseq_mem (s : Finset X) : Kseq s ∈ S := by
    intro p
    rw [Set.mem_Icc, ← abs_le]
    dsimp only [Kseq]
    split_ifs with h
    · have h1 : ‖ψ s ⟨p.1, h.1⟩‖ ≤ C * d p.1 x₀ := by
        have h' := (hψ_dist s ⟨p.1, h.1⟩ ⟨x₀, Finset.mem_insert_self x₀ s⟩).2
        simpa only [hψ_zero s, dist_zero_right] using h'
      have h2 : ‖ψ s ⟨p.2, h.2⟩‖ ≤ C * d p.2 x₀ := by
        have h' := (hψ_dist s ⟨p.2, h.2⟩ ⟨x₀, Finset.mem_insert_self x₀ s⟩).2
        simpa only [hψ_zero s, dist_zero_right] using h'
      calc |⟪ψ s ⟨p.1, h.1⟩, ψ s ⟨p.2, h.2⟩⟫_ℝ|
          ≤ ‖ψ s ⟨p.1, h.1⟩‖ * ‖ψ s ⟨p.2, h.2⟩‖ := abs_real_inner_le_norm _ _
        _ ≤ (C * d p.1 x₀) * (C * d p.2 x₀) :=
            mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hC_nonneg (hd.nonneg p.1 x₀))
        _ = B p := by dsimp only [B]; ring
    · rw [abs_zero]
      exact hB_nonneg p
  have hS_compact : IsCompact S := isCompact_pi_infinite fun _ ↦ isCompact_Icc
  obtain ⟨Kprod, -, hcluster⟩ := hS_compact.exists_clusterPt (f := Filter.map Kseq Filter.atTop)
    (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hKseq_mem)))
  let ℱ : Filter (X × X → ℝ) := 𝓝 Kprod ⊓ Filter.map Kseq Filter.atTop
  have hℱ_neBot : ℱ.NeBot := hcluster
  have htendsto (p : X × X) : Tendsto (fun F : X × X → ℝ ↦ F p) ℱ (𝓝 (Kprod p)) :=
    (continuous_apply p).continuousAt.tendsto.mono_left inf_le_left
  let K : X → X → ℝ := fun x y ↦ Kprod (x, y)
  have hK_symm (x y : X) : K x y = K y x := by
    have hev : (fun F : X × X → ℝ ↦ F (x, y)) =ᶠ[ℱ] (fun F : X × X → ℝ ↦ F (y, x)) := by
      refine Filter.mem_inf_of_right ?_
      rw [Filter.mem_map]
      refine Filter.Eventually.of_forall fun s ↦ ?_
      change Kseq s (x, y) = Kseq s (y, x)
      dsimp only [Kseq]
      by_cases h1 : x ∈ insert x₀ s ∧ y ∈ insert x₀ s
      · simp only [h1, and_self, ↓reduceDIte, real_inner_comm]
      · have h2 : ¬ (y ∈ insert x₀ s ∧ x ∈ insert x₀ s) := fun h ↦ h1 ⟨h.2, h.1⟩
        simp only [h1, h2, ↓reduceDIte]
    exact tendsto_nhds_unique_of_eventuallyEq (htendsto (x, y)) (htendsto (y, x)) hev
  have hK_psd : Matrix.PosSemidef K := by
    rw [TauCeti.posSemidef_iff_finite_sum.{0, u, 0}]
    refine ⟨fun x y ↦ by simp only [star_trivial, hK_symm x y], fun {ι : Type} _ v c ↦ ?_⟩
    let s₀ : Finset X := Finset.univ.image v
    have hev : ∀ᶠ F : X × X → ℝ in ℱ,
        0 ≤ ∑ i : ι, ∑ j : ι, star (c i) * F (v i, v j) * c j := by
      refine Filter.mem_inf_of_right ?_
      rw [Filter.mem_map]
      refine Filter.eventually_atTop.mpr ⟨s₀, fun s hs ↦ ?_⟩
      have hv_mem (i : ι) : v i ∈ insert x₀ s :=
        Finset.mem_insert_of_mem (hs (Finset.mem_image_of_mem v (Finset.mem_univ i)))
      have hquad : (∑ i : ι, ∑ j : ι, star (c i) * Kseq s (v i, v j) * c j) =
          ‖∑ i : ι, c i • ψ s ⟨v i, hv_mem i⟩‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        simp only [Kseq, hv_mem, and_self, ↓reduceDIte, star_trivial, inner_sum,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      change 0 ≤ ∑ i : ι, ∑ j : ι, star (c i) * Kseq s (v i, v j) * c j
      rw [hquad]
      exact sq_nonneg _
    have ht : Tendsto (fun F : X × X → ℝ ↦ ∑ i : ι, ∑ j : ι, star (c i) * F (v i, v j) * c j)
        ℱ (𝓝 (∑ i : ι, ∑ j : ι, star (c i) * K (v i) (v j) * c j)) :=
      tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
        (tendsto_const_nhds.mul (htendsto (v i, v j))).mul tendsto_const_nhds
    exact ge_of_tendsto ht hev
  have hK_dist (x y : X) :
      d x y ^ 2 ≤ K x x - 2 * K x y + K y y ∧
        K x x - 2 * K x y + K y y ≤ (C * d x y) ^ 2 := by
    let s₀ : Finset X := {x, y}
    have hev : ∀ᶠ F : X × X → ℝ in ℱ,
        d x y ^ 2 ≤ F (x, x) - 2 * F (x, y) + F (y, y) ∧
          F (x, x) - 2 * F (x, y) + F (y, y) ≤ (C * d x y) ^ 2 := by
      refine Filter.mem_inf_of_right ?_
      rw [Filter.mem_map]
      refine Filter.eventually_atTop.mpr ⟨s₀, fun s hs ↦ ?_⟩
      have hx : x ∈ insert x₀ s := Finset.mem_insert_of_mem (hs (by simp [s₀]))
      have hy : y ∈ insert x₀ s := Finset.mem_insert_of_mem (hs (by simp [s₀]))
      have hgram : Kseq s (x, x) - 2 * Kseq s (x, y) + Kseq s (y, y) =
          dist (ψ s ⟨x, hx⟩) (ψ s ⟨y, hy⟩) ^ 2 := by
        simp only [Kseq, hx, hy, and_self, ↓reduceDIte, dist_eq_norm,
          ← real_inner_self_eq_norm_sq, real_inner_sub_sub_self]
      change d x y ^ 2 ≤ Kseq s (x, x) - 2 * Kseq s (x, y) + Kseq s (y, y) ∧
        Kseq s (x, x) - 2 * Kseq s (x, y) + Kseq s (y, y) ≤ (C * d x y) ^ 2
      rw [hgram]
      obtain ⟨hlb, hub⟩ := hψ_dist s ⟨x, hx⟩ ⟨y, hy⟩
      exact ⟨(sq_le_sq₀ (hd.nonneg x y) dist_nonneg).mpr hlb,
        (sq_le_sq₀ dist_nonneg (mul_nonneg hC_nonneg (hd.nonneg x y))).mpr hub⟩
    have ht : Tendsto (fun F : X × X → ℝ ↦ F (x, x) - 2 * F (x, y) + F (y, y))
        ℱ (𝓝 (K x x - 2 * K x y + K y y)) :=
      ((htendsto (x, x)).sub (tendsto_const_nhds.mul (htendsto (x, y)))).add (htendsto (y, y))
    exact ⟨ge_of_tendsto ht (hev.mono fun _ h ↦ h.1), le_of_tendsto ht (hev.mono fun _ h ↦ h.2)⟩
  refine ⟨hK_psd.KolmogorovSpace, inferInstance, inferInstance, inferInstance,
    hK_psd.kolmogorovFeature, hasSemimetricDistortion_iff.mpr ⟨1, zero_lt_one, fun x y ↦ ?_⟩⟩
  have hnorm_sq : dist (hK_psd.kolmogorovFeature x) (hK_psd.kolmogorovFeature y) ^ 2 =
      K x x - 2 * K x y + K y y := by
    rw [dist_eq_norm, hK_psd.norm_kolmogorovFeature_sub_sq x y]
    simp only [RCLike.re_to_real]
  obtain ⟨hlb, hub⟩ := hK_dist x y
  rw [← hnorm_sq] at hlb hub
  rw [one_mul, one_mul]
  exact ⟨(sq_le_sq₀ (hd.nonneg x y) dist_nonneg).mp hlb,
    (sq_le_sq₀ dist_nonneg (mul_nonneg hC_nonneg (hd.nonneg x y))).mp hub⟩

/-- **Wells–Williams finite determination theorem.** A semimetric space $(X, d)$ embeds with
bi-Lipschitz distortion at most $C \ge 1$ into some real Hilbert space $H$ (in the same universe
as $X$) if and only if every finite subset $s \subseteq X$ embeds into $\mathbb{R}^{|s|}$ with
distortion at most $C$. -/
theorem IsSemimetric.exists_hilbert_hasSemimetricDistortion_iff_forall_finset
    {X : Type u} {d : X → X → ℝ} (hd : IsSemimetric d) {C : ℝ} (hC : 1 ≤ C) :
    (∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (Φ : X → H), HasSemimetricDistortion d dist C Φ) ↔
      ∀ s : Finset X, ∃ φ : s → EuclideanSpace ℝ (Fin s.card),
        HasSemimetricDistortion (fun a b : s ↦ d a.val b.val) dist C φ := by
  refine ⟨fun ⟨H, _, _, _, Φ, hΦ⟩ s ↦ ?_, fun hfin ↦ ?_⟩
  · obtain ⟨r, hr, hres⟩ := hasSemimetricDistortion_iff.mp (hΦ.restrict (s : Set X))
    obtain ⟨φ, hφ⟩ := exists_euclidean_dist_eq_of_inner (fun a : s ↦ Φ a.val)
    let ec : Fin s.card ≃ Fin (Fintype.card s) := finCongr (Fintype.card_coe s).symm
    let φ' : s → EuclideanSpace ℝ (Fin s.card) := fun a ↦
      WithLp.toLp 2 fun k ↦ (φ a).ofLp (ec k)
    refine ⟨φ', hasSemimetricDistortion_iff.mpr ⟨r, hr, fun a b ↦ ?_⟩⟩
    have hdist : dist (φ' a) (φ' b) = dist (φ a) (φ b) := by
      refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
      rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, ← ec.sum_comp]
      rfl
    rw [hdist, hφ a b]
    exact hres a b
  · by_cases hne : Nonempty X
    · obtain ⟨x₀⟩ := hne
      exact exists_hilbert_of_forall_finset_nonempty hd hC x₀ hfin
    · have : IsEmpty X := not_nonempty_iff.mp hne
      exact ⟨PUnit.{u + 1}, inferInstance, inferInstance, inferInstance,
        fun x ↦ isEmptyElim x,
        hasSemimetricDistortion_iff.mpr ⟨1, zero_lt_one, fun x ↦ isEmptyElim x⟩⟩

/-- **Wells–Williams finite determination into $\ell^2(\mathbb{N})$.** On a finite semimetric
space $(X, d)$, bi-Lipschitz embeddability into $\ell^2(\mathbb{N})$ with distortion at most
$C \ge 1$ is equivalent to bi-Lipschitz embeddability of every finite subset $s \subseteq X$ into
$\mathbb{R}^{|s|}$ with distortion at most $C$. -/
theorem IsSemimetric.exists_hilbert_hasSemimetricDistortion_iff_forall_finset_lp2
    {X : Type*} [Finite X] {d : X → X → ℝ} (_ : IsSemimetric d) {C : ℝ} (_ : 1 ≤ C) :
    (∃ Φ : X → lp (fun _ : ℕ ↦ ℝ) 2, HasSemimetricDistortion d dist C Φ) ↔
      ∀ s : Finset X, ∃ φ : s → EuclideanSpace ℝ (Fin s.card),
        HasSemimetricDistortion (fun a b : s ↦ d a.val b.val) dist C φ := by
  have := Fintype.ofFinite X
  refine ⟨fun ⟨Φ, hΦ⟩ s ↦ ?_, fun hfin ↦ ?_⟩
  · obtain ⟨r, hr, hres⟩ := hasSemimetricDistortion_iff.mp (hΦ.restrict (s : Set X))
    obtain ⟨φ, hφ⟩ := exists_euclidean_dist_eq_of_inner (fun a : s ↦ Φ a.val)
    let ec : Fin s.card ≃ Fin (Fintype.card s) := finCongr (Fintype.card_coe s).symm
    let φ' : s → EuclideanSpace ℝ (Fin s.card) := fun a ↦
      WithLp.toLp 2 fun k ↦ (φ a).ofLp (ec k)
    refine ⟨φ', hasSemimetricDistortion_iff.mpr ⟨r, hr, fun a b ↦ ?_⟩⟩
    have hdist : dist (φ' a) (φ' b) = dist (φ a) (φ b) := by
      refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
      rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, ← ec.sum_comp]
      rfl
    rw [hdist, hφ a b]
    exact hres a b
  · obtain ⟨φ, hφ_dist⟩ := hfin Finset.univ
    obtain ⟨r, hr, hφ⟩ := hasSemimetricDistortion_iff.mp hφ_dist
    let e : X ≃ (Finset.univ : Finset X) :=
      ⟨fun x ↦ ⟨x, Finset.mem_univ x⟩, fun x ↦ x.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    let ec : Fin (Finset.univ : Finset X).card ≃ Fin (Fintype.card X) :=
      finCongr (Finset.card_univ)
    let Φ : X → EuclideanSpace ℝ (Fin (Fintype.card X)) := fun x ↦
      WithLp.toLp 2 fun k ↦ (φ (e x)).ofLp (ec.symm k)
    refine ⟨fun x ↦ euclideanToLp2 (Fintype.card X) (Φ x),
      hasSemimetricDistortion_iff.mpr ⟨r, hr, fun x y ↦ ?_⟩⟩
    rw [dist_euclideanToLp2]
    have hdist : dist (Φ x) (Φ y) = dist (φ (e x)) (φ (e y)) := by
      refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
      rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, ← ec.symm.sum_comp]
      rfl
    rw [hdist]
    exact hφ (e x) (e y)

private lemma exists_euclidean_of_forall_add_inv {X : Type*} [Fintype X] {d : X → X → ℝ}
    (hd : IsSemimetric d) {C : ℝ} (hC : 1 ≤ C)
    (hall : ∀ n : ℕ, ∃ φ : X → EuclideanSpace ℝ (Fin (Fintype.card X)),
      HasSemimetricDistortion d dist (C + 1 / ((n : ℝ) + 1)) φ) :
    ∃ φ : X → EuclideanSpace ℝ (Fin (Fintype.card X)),
      HasSemimetricDistortion d dist C φ := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    have hnorm : ∀ n : ℕ, ∃ ψ : X → EuclideanSpace ℝ (Fin (Fintype.card X)),
        ψ x₀ = 0 ∧ ∀ x y : X,
          d x y ≤ dist (ψ x) (ψ y) ∧
            dist (ψ x) (ψ y) ≤ (C + 1 / ((n : ℝ) + 1)) * d x y := by
      intro n
      obtain ⟨φ, hφ_dist⟩ := hall n
      obtain ⟨r, hr_pos, hφ⟩ := hasSemimetricDistortion_iff.mp hφ_dist
      let ψ : X → EuclideanSpace ℝ (Fin (Fintype.card X)) := fun x ↦ r⁻¹ • (φ x - φ x₀)
      refine ⟨ψ, by simp [ψ], fun x y ↦ ?_⟩
      have hdist : dist (ψ x) (ψ y) = r⁻¹ * dist (φ x) (φ y) := by
        simp only [ψ, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
          Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
      rw [hdist]
      refine ⟨?_, ?_⟩
      · calc d x y = r⁻¹ * (r * d x y) := by field_simp [hr_pos.ne']
          _ ≤ r⁻¹ * dist (φ x) (φ y) :=
              mul_le_mul_of_nonneg_left (hφ x y).1 (inv_nonneg.mpr hr_pos.le)
      · calc r⁻¹ * dist (φ x) (φ y)
            ≤ r⁻¹ * (r * (C + 1 / ((n : ℝ) + 1)) * d x y) :=
              mul_le_mul_of_nonneg_left (hφ x y).2 (inv_nonneg.mpr hr_pos.le)
          _ = (C + 1 / ((n : ℝ) + 1)) * d x y := by field_simp [hr_pos.ne']
    choose ψ hψ_zero hψ_dist using hnorm
    let S : Set (X → EuclideanSpace ℝ (Fin (Fintype.card X))) :=
      Set.pi Set.univ fun x : X ↦
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Fintype.card X))) ((C + 1) * d x x₀)
    have hψ_mem (n : ℕ) : ψ n ∈ S := by
      intro x _
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : dist (ψ n x) (ψ n x₀) ≤ (C + 1 / ((n : ℝ) + 1)) * d x x₀ :=
        (hψ_dist n x x₀).2
      rw [hψ_zero n, dist_zero_right] at h1
      have hinv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (hd.nonneg x x₀))
    have hS_compact : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
    obtain ⟨ψ₀, -, hcluster⟩ := hS_compact.exists_clusterPt (f := Filter.map ψ Filter.atTop)
      (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hψ_mem)))
    let ℱ : Filter (X → EuclideanSpace ℝ (Fin (Fintype.card X))) :=
      𝓝 ψ₀ ⊓ Filter.map ψ Filter.atTop
    have hℱ_neBot : ℱ.NeBot := hcluster
    have htendsto (x : X) :
        Tendsto (fun f : X → EuclideanSpace ℝ (Fin (Fintype.card X)) ↦ f x) ℱ (𝓝 (ψ₀ x)) :=
      (continuous_apply x).continuousAt.tendsto.mono_left inf_le_left
    refine ⟨ψ₀, hasSemimetricDistortion_iff.mpr ⟨1, zero_lt_one, fun x y ↦ ?_⟩⟩
    rw [one_mul, one_mul]
    have hdist_tendsto :
        Tendsto (fun f : X → EuclideanSpace ℝ (Fin (Fintype.card X)) ↦ dist (f x) (f y))
          ℱ (𝓝 (dist (ψ₀ x) (ψ₀ y))) :=
      (htendsto x).dist (htendsto y)
    refine ⟨?_, ?_⟩
    · have hev : ∀ᶠ f : X → EuclideanSpace ℝ (Fin (Fintype.card X)) in ℱ,
          d x y ≤ dist (f x) (f y) := by
        refine Filter.mem_inf_of_right ?_
        rw [Filter.mem_map]
        exact Filter.Eventually.of_forall fun n ↦ (hψ_dist n x y).1
      exact ge_of_tendsto hdist_tendsto hev
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rcases (hd.nonneg x y).eq_or_lt with hd0 | hd_pos
      · have h0 : dist (ψ₀ x) (ψ₀ y) ≤ 0 := by
          have hev : ∀ᶠ f : X → EuclideanSpace ℝ (Fin (Fintype.card X)) in ℱ,
              dist (f x) (f y) ≤ 0 := by
            refine Filter.mem_inf_of_right ?_
            rw [Filter.mem_map]
            exact Filter.Eventually.of_forall fun n ↦ by
              simpa [← hd0] using (hψ_dist n x y).2
          exact le_of_tendsto hdist_tendsto hev
        rw [← hd0, mul_zero, zero_add]
        exact h0.trans hε.le
      · obtain ⟨N, hN⟩ := exists_nat_gt (d x y / ε)
        have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hinv_lt : 1 / ((N : ℝ) + 1) < ε / d x y := by
          rw [div_lt_div_iff₀ hN_pos hd_pos, one_mul]
          have h1 : d x y < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
          linarith
        have hev : ∀ᶠ f : X → EuclideanSpace ℝ (Fin (Fintype.card X)) in ℱ,
            dist (f x) (f y) ≤ (C + 1 / ((N : ℝ) + 1)) * d x y := by
          refine Filter.mem_inf_of_right ?_
          rw [Filter.mem_map]
          refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
          have hmono : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
            one_div_le_one_div_of_le hN_pos (by exact_mod_cast Nat.add_le_add_right hn 1)
          exact (hψ_dist n x y).2.trans
            (mul_le_mul_of_nonneg_right (by linarith) hd_pos.le)
        have hle : dist (ψ₀ x) (ψ₀ y) ≤ (C + 1 / ((N : ℝ) + 1)) * d x y :=
          le_of_tendsto hdist_tendsto hev
        have hmul : (1 / ((N : ℝ) + 1)) * d x y < ε := (lt_div_iff₀ hd_pos).mp hinv_lt
        linarith
  · have : IsEmpty X := not_nonempty_iff.mp hne
    exact ⟨fun x ↦ isEmptyElim x,
      hasSemimetricDistortion_iff.mpr ⟨1, zero_lt_one, fun x ↦ isEmptyElim x⟩⟩

/-- On a finite semimetric space $(X, d)$, `infEuclideanDistortion d ≤ ENNReal.ofReal C` holds for
$1 \le C$ if and only if every subset $s \subseteq X$ embeds into $\mathbb{R}^{|s|}$ with
distortion at most $C$. -/
theorem IsSemimetric.infEuclideanDistortion_le_ofReal_iff_forall_finset
    {X : Type*} [Finite X] {d : X → X → ℝ} (hd : IsSemimetric d) {C : ℝ} (hC : 1 ≤ C) :
    infEuclideanDistortion d ≤ ENNReal.ofReal C ↔
      ∀ s : Finset X, ∃ φ : s → EuclideanSpace ℝ (Fin s.card),
        HasSemimetricDistortion (fun a b : s ↦ d a.val b.val) dist C φ := by
  have := Fintype.ofFinite X
  rw [← hd.exists_hilbert_hasSemimetricDistortion_iff_forall_finset_lp2 hC]
  refine ⟨fun hle ↦ ?_, fun ⟨Φ, hΦ⟩ ↦ ?_⟩
  · rw [hd.exists_lp2_hasSemimetricDistortion_iff_exists_euclidean hC]
    refine exists_euclidean_of_forall_add_inv hd hC fun n ↦ ?_
    have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have hlt : infEuclideanDistortion d < ENNReal.ofReal (C + 1 / ((n : ℝ) + 1)) :=
      hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (lt_add_of_pos_right C hpos))
    rw [infEuclideanDistortion_def, infSemimetricDistortion_def, iInf_lt_iff] at hlt
    obtain ⟨Φ, hΦ_lt⟩ := hlt
    have hΦ_le : semimetricDistortion d dist Φ ≤ ENNReal.ofReal (C + 1 / ((n : ℝ) + 1)) := hΦ_lt.le
    have hΦ_dist : HasSemimetricDistortion d dist (C + 1 / ((n : ℝ) + 1)) Φ :=
      hasSemimetricDistortion_of_semimetricDistortion_le hd.nonneg (fun _ _ ↦ dist_nonneg)
        (by linarith) hΦ_le
    exact (hd.exists_lp2_hasSemimetricDistortion_iff_exists_euclidean (by linarith)).mp ⟨Φ, hΦ_dist⟩
  · rw [infEuclideanDistortion_def]
    exact infSemimetricDistortion_le_of_hasSemimetricDistortion hC hΦ

/-- **Wells–Williams dimension equality on finite spaces.** For every finite semimetric space
$(X, d)$, the $\ell^2(\mathbb{N})$-distortion $c_2(X, d)$ equals the finite-dimensional
Euclidean distortion $c_{\mathbb{R}^{|X|}}(X, d)$. -/
theorem IsSemimetric.infEuclideanDistortion_eq_infFiniteEuclideanDistortion
    {X : Type*} [Fintype X] {d : X → X → ℝ} (hd : IsSemimetric d) :
    infEuclideanDistortion d = infFiniteEuclideanDistortion d (Fintype.card X) := by
  refine le_antisymm (infEuclideanDistortion_le_infFiniteEuclideanDistortion d (Fintype.card X)) ?_
  by_cases htop : infEuclideanDistortion d = ⊤
  · simp [htop]
  · set c : ℝ := (infEuclideanDistortion d).toReal
    have hc1 : 1 ≤ c := by
      have h1 : (1 : ℝ≥0∞) ≤ infEuclideanDistortion d := by
        rw [infEuclideanDistortion_def]
        exact one_le_infSemimetricDistortion d _
      simpa only [c, ENNReal.toReal_one] using ENNReal.toReal_mono htop h1
    have hofReal : infEuclideanDistortion d = ENNReal.ofReal c := (ENNReal.ofReal_toReal htop).symm
    have hex : ∃ Φ : X → EuclideanSpace ℝ (Fin (Fintype.card X)),
        HasSemimetricDistortion d dist c Φ := by
      rw [← hd.exists_lp2_hasSemimetricDistortion_iff_exists_euclidean hc1,
        hd.exists_hilbert_hasSemimetricDistortion_iff_forall_finset_lp2 hc1,
        ← hd.infEuclideanDistortion_le_ofReal_iff_forall_finset hc1, hofReal]
    obtain ⟨Φ, hΦ⟩ := hex
    rw [hofReal, infFiniteEuclideanDistortion_def]
    exact infSemimetricDistortion_le_of_hasSemimetricDistortion hc1 hΦ

end WellsWilliams

end Metric

/-! ### Linial–London–Rabinovich Distortion Ratio on Centered PSD Matrices -/

namespace Matrix

section LLRRatio

/-- The Linial–London–Rabinovich distortion ratio associated with a kernel
$d \colon \iota \times \iota \to \mathbb{R}$ and a matrix $Q \in M_\iota(\mathbb{R})$:
$$\frac{\sum_{Q_{ij} > 0} d(i, j)^2 Q_{ij}}{-\sum_{Q_{ij} < 0} d(i, j)^2 Q_{ij}}.$$ -/
noncomputable def llrRatio {ι : Type*} [Fintype ι] (d : ι → ι → ℝ) (Q : Matrix ι ι ℝ) : ℝ :=
  (∑ i : ι, ∑ j : ι, if 0 < Q i j then d i j ^ 2 * Q i j else 0) /
    (-∑ i : ι, ∑ j : ι, if Q i j < 0 then d i j ^ 2 * Q i j else 0)

/-- Definitional unfolding of `Matrix.llrRatio`. -/
theorem llrRatio_def {ι : Type*} [Fintype ι] (d : ι → ι → ℝ) (Q : Matrix ι ι ℝ) :
    llrRatio d Q =
      (∑ i : ι, ∑ j : ι, if 0 < Q i j then d i j ^ 2 * Q i j else 0) /
        (-∑ i : ι, ∑ j : ι, if Q i j < 0 then d i j ^ 2 * Q i j else 0) := by rfl

section Props
variable {ι : Type*} [Fintype ι]

/-- `Matrix.llrRatio` vanishes at $Q = 0$. -/
@[simp, grind =]
theorem llrRatio_zero (d : ι → ι → ℝ) : llrRatio d (0 : Matrix ι ι ℝ) = 0 := by
  rw [llrRatio_def]
  simp

/-- Nonnegativity of `Matrix.llrRatio`. -/
theorem llrRatio_nonneg (d : ι → ι → ℝ) (Q : Matrix ι ι ℝ) : 0 ≤ llrRatio d Q := by
  rw [llrRatio_def]
  refine div_nonneg ?_ (neg_nonneg.mpr ?_)
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
      split_ifs with h
      · exact mul_nonneg (sq_nonneg _) h.le
      · exact le_rfl
  · exact Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ by
      split_ifs with h
      · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h.le
      · exact le_rfl

/-- Positive scale invariance of `Matrix.llrRatio`. -/
theorem llrRatio_smul (d : ι → ι → ℝ) {c : ℝ} (hc : 0 < c) (Q : Matrix ι ι ℝ) :
    llrRatio d (c • Q) = llrRatio d Q := by
  have hnum : (∑ i : ι, ∑ j : ι, if 0 < (c • Q) i j then d i j ^ 2 * (c • Q) i j else 0) =
      c * ∑ i : ι, ∑ j : ι, if 0 < Q i j then d i j ^ 2 * Q i j else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (if 0 < c * Q i j then d i j ^ 2 * (c * Q i j) else 0) =
      c * if 0 < Q i j then d i j ^ 2 * Q i j else 0
    by_cases h : 0 < Q i j
    · have h' : 0 < c * Q i j := mul_pos hc h
      simp only [h, h', ↓reduceIte]
      ring
    · have h' : ¬ 0 < c * Q i j := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.mp h))
      simp only [h, h', ↓reduceIte, mul_zero]
  have hden : (∑ i : ι, ∑ j : ι, if (c • Q) i j < 0 then d i j ^ 2 * (c • Q) i j else 0) =
      c * ∑ i : ι, ∑ j : ι, if Q i j < 0 then d i j ^ 2 * Q i j else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (if c * Q i j < 0 then d i j ^ 2 * (c * Q i j) else 0) =
      c * if Q i j < 0 then d i j ^ 2 * Q i j else 0
    by_cases h : Q i j < 0
    · have h' : c * Q i j < 0 := mul_neg_of_pos_of_neg hc h
      simp only [h, h', ↓reduceIte]
      ring
    · have h' : ¬ c * Q i j < 0 := not_lt.mpr (mul_nonneg hc.le (not_lt.mp h))
      simp only [h, h', ↓reduceIte, mul_zero]
  rw [llrRatio_def, llrRatio_def, hnum, hden, ← mul_neg, mul_div_mul_left _ _ hc.ne']

private lemma distortedQuad_sq_eq_sub (d : ι → ι → ℝ) (C : ℝ) (Q : Matrix ι ι ℝ) :
    Metric.distortedQuad (fun i j ↦ d i j ^ 2) C Q =
      (∑ i : ι, ∑ j : ι, if 0 < Q i j then d i j ^ 2 * Q i j else 0) -
        C ^ 2 * (-∑ i : ι, ∑ j : ι, if Q i j < 0 then d i j ^ 2 * Q i j else 0) := by
  rw [Metric.distortedQuad_def]
  ring

private lemma llr_den_pos_of_ne_zero {d : ι → ι → ℝ} (hd : Metric.IsSemimetric d)
    {Q : Matrix ι ι ℝ} (hQ : Q.IsCenteredPosSemidef) (hne : Q ≠ 0) :
    0 < -∑ i : ι, ∑ j : ι, if Q i j < 0 then d i j ^ 2 * Q i j else 0 := by
  obtain ⟨i₀, j₀, hij₀, hQij₀⟩ := hQ.exists_offDiag_neg_of_ne_zero hne
  have hterm_le (i j : ι) : (if Q i j < 0 then d i j ^ 2 * Q i j else 0) ≤ 0 := by
    split_ifs with h
    · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h.le
    · exact le_rfl
  have hd_pos : 0 < d i₀ j₀ ^ 2 := sq_pos_of_pos (hd.pos_of_ne hij₀)
  have hi₀ : (∑ j : ι, if Q i₀ j < 0 then d i₀ j ^ 2 * Q i₀ j else 0) < 0 := by
    simpa using Finset.sum_lt_sum (g := fun _ : ι ↦ (0 : ℝ)) (fun j _ ↦ hterm_le i₀ j)
      ⟨j₀, Finset.mem_univ j₀, by simp [hQij₀, mul_neg_of_pos_of_neg hd_pos hQij₀]⟩
  have hsum_neg : (∑ i : ι, ∑ j : ι, if Q i j < 0 then d i j ^ 2 * Q i j else 0) < 0 := by
    simpa using Finset.sum_lt_sum (g := fun _ : ι ↦ (0 : ℝ))
      (fun i _ ↦ Finset.sum_nonpos fun j _ ↦ hterm_le i j) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  exact neg_pos.mpr hsum_neg

/-- On a nonzero centered positive semidefinite matrix $Q$, `llrRatio d Q ≤ C ^ 2` holds if and
only if `Metric.distortedQuad (fun i j ↦ d i j ^ 2) C Q ≤ 0`. -/
theorem llrRatio_le_sq_iff {d : ι → ι → ℝ} (hd : Metric.IsSemimetric d)
    {Q : Matrix ι ι ℝ} (hQ : Q.IsCenteredPosSemidef) (hne : Q ≠ 0) (C : ℝ) :
    llrRatio d Q ≤ C ^ 2 ↔ Metric.distortedQuad (fun i j ↦ d i j ^ 2) C Q ≤ 0 := by
  have hden : 0 < -∑ i : ι, ∑ j : ι, if Q i j < 0 then d i j ^ 2 * Q i j else 0 :=
    llr_den_pos_of_ne_zero hd hQ hne
  rw [llrRatio_def, div_le_iff₀ hden, distortedQuad_sq_eq_sub, sub_nonpos]

/-- On a nonzero centered positive semidefinite matrix $Q$, `C ^ 2 < llrRatio d Q` holds if and
only if `0 < Metric.distortedQuad (fun i j ↦ d i j ^ 2) C Q`. -/
theorem sq_lt_llrRatio_iff {d : ι → ι → ℝ} (hd : Metric.IsSemimetric d)
    {Q : Matrix ι ι ℝ} (hQ : Q.IsCenteredPosSemidef) (hne : Q ≠ 0) (C : ℝ) :
    C ^ 2 < llrRatio d Q ↔ 0 < Metric.distortedQuad (fun i j ↦ d i j ^ 2) C Q := by
  have hden : 0 < -∑ i : ι, ∑ j : ι, if Q i j < 0 then d i j ^ 2 * Q i j else 0 :=
    llr_den_pos_of_ne_zero hd hQ hne
  rw [llrRatio_def, lt_div_iff₀ hden, distortedQuad_sq_eq_sub, sub_pos]

/-- On a nonzero centered positive semidefinite matrix $Q$, `1 ≤ llrRatio d Q` holds if and
only if `0 ≤ Metric.distortedQuad (fun i j ↦ d i j ^ 2) 1 Q`. -/
theorem one_le_llrRatio_iff {d : ι → ι → ℝ} (hd : Metric.IsSemimetric d)
    {Q : Matrix ι ι ℝ} (hQ : Q.IsCenteredPosSemidef) (hne : Q ≠ 0) :
    1 ≤ llrRatio d Q ↔ 0 ≤ Metric.distortedQuad (fun i j ↦ d i j ^ 2) 1 Q := by
  have hden : 0 < -∑ i : ι, ∑ j : ι, if Q i j < 0 then d i j ^ 2 * Q i j else 0 :=
    llr_den_pos_of_ne_zero hd hQ hne
  rw [llrRatio_def, one_le_div hden, distortedQuad_sq_eq_sub, one_pow, one_mul, sub_nonneg]

/-- Continuity of `Matrix.llrRatio d` on the compact unit slice `Matrix.centeredPosSemidefUnit ι`
for every semimetric $d$. -/
theorem continuousOn_llrRatio {d : ι → ι → ℝ} (hd : Metric.IsSemimetric d) :
    ContinuousOn (llrRatio d) (centeredPosSemidefUnit ι) := by
  have hnum : Continuous fun Q : Matrix ι ι ℝ ↦
      ∑ i : ι, ∑ j : ι, if 0 < Q i j then d i j ^ 2 * Q i j else 0 := by
    have heq : (fun Q : Matrix ι ι ℝ ↦
        ∑ i : ι, ∑ j : ι, if 0 < Q i j then d i j ^ 2 * Q i j else 0) =
        fun Q ↦ ∑ i : ι, ∑ j : ι, d i j ^ 2 * max (Q i j) 0 := by
      ext Q
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h
      · rw [max_eq_left h.le]
      · rw [max_eq_right (not_lt.mp h), mul_zero]
    rw [heq]
    fun_prop
  have hden : Continuous fun Q : Matrix ι ι ℝ ↦
      -∑ i : ι, ∑ j : ι, if Q i j < 0 then d i j ^ 2 * Q i j else 0 := by
    have heq : (fun Q : Matrix ι ι ℝ ↦
        -∑ i : ι, ∑ j : ι, if Q i j < 0 then d i j ^ 2 * Q i j else 0) =
        fun Q ↦ ∑ i : ι, ∑ j : ι, d i j ^ 2 * max (-Q i j) 0 := by
      ext Q
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h
      · have hneg : 0 ≤ -Q i j := neg_nonneg.mpr h.le
        rw [max_eq_left hneg]
        ring
      · have hnonpos : -Q i j ≤ 0 := neg_nonpos.mpr (not_lt.mp h)
        rw [max_eq_right hnonpos, mul_zero, neg_zero]
    rw [heq]
    fun_prop
  refine hnum.continuousOn.div hden.continuousOn fun Q hQ ↦ ?_
  rw [mem_centeredPosSemidefUnit_iff] at hQ
  have hne : Q ≠ 0 := by
    intro h0
    simp [h0] at hQ
  exact (llr_den_pos_of_ne_zero hd hQ.1 hne).ne'

end Props

end LLRRatio

end Matrix

/-! ### Linial–London–Rabinovich Conic Duality and Max-Ratio Distortion -/

namespace Metric

section LinialLondonRabinovichDuality

private def differenceCone {ι : Type*} (i₀ : ι) :
    Set (EuclideanSpace ℝ (ι × ι)) :=
  {B | ∃ A : Matrix ι ι ℝ, A.PosSemidef ∧ A i₀ i₀ = 0 ∧
    ∀ i j : ι, B.ofLp (i, j) = A i i - 2 * A i j + A j j}

private def distortionBox {ι : Type*} (d : ι → ι → ℝ) (C : ℝ) :
    Set (EuclideanSpace ℝ (ι × ι)) :=
  {B | ∀ i j : ι, d i j ^ 2 ≤ B.ofLp (i, j) ∧ B.ofLp (i, j) ≤ C ^ 2 * d i j ^ 2}

private lemma convex_differenceCone {ι : Type*} [Finite ι] (i₀ : ι) :
    Convex ℝ (differenceCone i₀) := by
  have := Fintype.ofFinite ι
  rintro B₁ ⟨A₁, hA₁, h0₁, hB₁⟩ B₂ ⟨A₂, hA₂, h0₂, hB₂⟩ a b ha hb _
  refine ⟨a • A₁ + b • A₂, (hA₁.smul ha).add (hA₂.smul hb), ?_, fun i j ↦ ?_⟩
  · simp [h0₁, h0₂]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hB₁ i j, hB₂ i j,
      Matrix.add_apply, Matrix.smul_apply]
    ring

private lemma posSemidef_entry_eq_zero_of_diag_eq_zero {ι : Type*} [Finite ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {i₀ : ι} (h0 : A i₀ i₀ = 0) (i : ι) :
    A i i₀ = 0 := by
  classical
  have := Fintype.ofFinite ι
  by_contra hne
  have hsymm : A i i₀ = A i₀ i := (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).apply i₀ i
  let t : ℝ := -(A i i + 1) / (2 * A i i₀)
  let x : ι → ℝ := fun j ↦ (if j = i then 1 else 0) + t * (if j = i₀ then 1 else 0)
  have hnonneg : 0 ≤ star x ⬝ᵥ (A *ᵥ x) := hA.dotProduct_mulVec_nonneg x
  have hsum_pair' (g : ι → ℝ) :
      (∑ a : ι, g a * ((if a = i then (1 : ℝ) else 0) + t * (if a = i₀ then 1 else 0))) =
        g i + t * g i₀ := by
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hquad : star x ⬝ᵥ (A *ᵥ x) = A i i + 2 * t * A i i₀ := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, x]
    simp_rw [mul_comm ((if _ = i then (1 : ℝ) else 0) + t * (if _ = i₀ then 1 else 0)),
      hsum_pair']
    rw [h0, ← hsymm]
    ring
  have hval : A i i + 2 * t * A i i₀ = -1 := by
    dsimp only [t]
    field_simp [hne]
    ring
  linarith

private lemma isClosed_differenceCone {ι : Type*} [Finite ι] (i₀ : ι) :
    IsClosed (differenceCone i₀) := by
  have := Fintype.ofFinite ι
  let recover : EuclideanSpace ℝ (ι × ι) → Matrix ι ι ℝ := fun B ↦
    Matrix.of fun i j ↦ (B.ofLp (i, i₀) + B.ofLp (j, i₀) - B.ofLp (i, j)) / 2
  have hrec_cont : Continuous recover := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hc (p : ι × ι) : Continuous fun B : EuclideanSpace ℝ (ι × ι) ↦ B.ofLp p :=
      PiLp.continuous_apply 2 (fun _ : ι × ι ↦ ℝ) p
    exact (((hc (i, i₀)).add (hc (j, i₀))).sub (hc (i, j))).div_const 2
  have heq : differenceCone i₀ =
      (recover ⁻¹' {A : Matrix ι ι ℝ | A.PosSemidef}) ∩
        (recover ⁻¹' {A : Matrix ι ι ℝ | A i₀ i₀ = 0}) ∩
        ⋂ i : ι, ⋂ j : ι, {B : EuclideanSpace ℝ (ι × ι) |
          B.ofLp (i, j) = recover B i i - 2 * recover B i j + recover B j j} := by
    ext B
    simp only [differenceCone, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_iInter]
    refine ⟨?_, fun ⟨⟨hpsd, h0⟩, hrel⟩ ↦ ⟨recover B, hpsd, h0, hrel⟩⟩
    rintro ⟨A, hA, h0, hB⟩
    have hrec_eq : recover B = A := by
      ext i j
      have hi0 : A i i₀ = 0 := posSemidef_entry_eq_zero_of_diag_eq_zero hA h0 i
      have hj0 : A j i₀ = 0 := posSemidef_entry_eq_zero_of_diag_eq_zero hA h0 j
      simp only [recover, Matrix.of_apply, hB i i₀, hB j i₀, hB i j, hi0, hj0, h0]
      ring
    rw [hrec_eq]
    exact ⟨⟨hA, h0⟩, hB⟩
  rw [heq]
  refine ((isClosed_setOfPred_posSemidef.preimage hrec_cont).inter
    ((isClosed_singleton (x := (0 : ℝ))).preimage
      (((continuous_apply i₀).comp (continuous_apply i₀)).comp hrec_cont))).inter ?_
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq ?_ ?_
  · exact PiLp.continuous_apply 2 (fun _ : ι × ι ↦ ℝ) (i, j)
  · have hentry (a b : ι) : Continuous fun B : EuclideanSpace ℝ (ι × ι) ↦ recover B a b :=
      (continuous_apply b).comp ((continuous_apply a).comp hrec_cont)
    exact ((hentry i i).sub (continuous_const.mul (hentry i j))).add (hentry j j)

private lemma convex_distortionBox {ι : Type*} [Finite ι] (d : ι → ι → ℝ) (C : ℝ) :
    Convex ℝ (distortionBox d C) := by
  have := Fintype.ofFinite ι
  intro B₁ hB₁ B₂ hB₂ a b ha hb hab i j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · calc d i j ^ 2 = (a + b) * d i j ^ 2 := by rw [hab, one_mul]
      _ = a * d i j ^ 2 + b * d i j ^ 2 := add_mul a b _
      _ ≤ a * B₁.ofLp (i, j) + b * B₂.ofLp (i, j) :=
          add_le_add (mul_le_mul_of_nonneg_left (hB₁ i j).1 ha)
            (mul_le_mul_of_nonneg_left (hB₂ i j).1 hb)
  · calc a * B₁.ofLp (i, j) + b * B₂.ofLp (i, j)
        ≤ a * (C ^ 2 * d i j ^ 2) + b * (C ^ 2 * d i j ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (hB₁ i j).2 ha)
            (mul_le_mul_of_nonneg_left (hB₂ i j).2 hb)
      _ = (a + b) * (C ^ 2 * d i j ^ 2) := (add_mul a b _).symm
      _ = C ^ 2 * d i j ^ 2 := by rw [hab, one_mul]

private lemma isCompact_distortionBox {ι : Type*} [Finite ι] (d : ι → ι → ℝ) (C : ℝ) :
    IsCompact (distortionBox d C) := by
  have := Fintype.ofFinite ι
  let h : (ι × ι → ℝ) ≃ₜ EuclideanSpace ℝ (ι × ι) :=
    { toEquiv := (WithLp.equiv 2 (ι × ι → ℝ)).symm
      continuous_toFun := PiLp.continuous_toLp 2 (fun _ : ι × ι ↦ ℝ)
      continuous_invFun := PiLp.continuous_ofLp 2 (fun _ : ι × ι ↦ ℝ) }
  let P : Set (ι × ι → ℝ) :=
    Set.pi Set.univ fun p : ι × ι ↦ Set.Icc (d p.1 p.2 ^ 2) (C ^ 2 * d p.1 p.2 ^ 2)
  have hP : IsCompact P := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have himg : h '' P = distortionBox d C := by
    ext B
    simp only [Set.mem_image, P, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc,
      distortionBox, Set.mem_ofPred_eq, h]
    refine ⟨?_, fun hB ↦ ⟨B.ofLp, fun p ↦ hB p.1 p.2, rfl⟩⟩
    rintro ⟨g, hg, rfl⟩ i j
    exact hg (i, j)
  rw [← himg]
  exact hP.image h.continuous

private lemma exists_euclidean_of_mem_box_inter_cone {ι : Type*} [Fintype ι]
    {d : ι → ι → ℝ} (hd : IsSemimetric d) {C : ℝ} (hC : 1 ≤ C) {i₀ : ι}
    {B : EuclideanSpace ℝ (ι × ι)} (hBox : B ∈ distortionBox d C)
    (hCone : B ∈ differenceCone i₀) :
    ∃ Φ : ι → EuclideanSpace ℝ (Fin (Fintype.card ι)),
      HasSemimetricDistortion d dist C Φ := by
  obtain ⟨A, hA, -, hB⟩ := hCone
  obtain ⟨Φ, hΦ⟩ := exists_euclidean_inner_eq_of_posSemidef hA
  have hC_nonneg : 0 ≤ C := zero_le_one.trans hC
  refine ⟨Φ, hasSemimetricDistortion_iff.mpr ⟨1, zero_lt_one, fun i j ↦ ?_⟩⟩
  rw [one_mul, one_mul]
  have hdist_sq : dist (Φ i) (Φ j) ^ 2 = B.ofLp (i, j) := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, real_inner_sub_sub_self, hΦ i i, hΦ i j,
      hΦ j j, hB i j]
  obtain ⟨hlb, hub⟩ := hBox i j
  rw [← hdist_sq] at hlb hub
  rw [← mul_pow] at hub
  exact ⟨(sq_le_sq₀ (hd.nonneg i j) dist_nonneg).mp hlb,
    (sq_le_sq₀ dist_nonneg (mul_nonneg hC_nonneg (hd.nonneg i j))).mp hub⟩

private noncomputable def sepMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i = j then ∑ k ∈ Finset.univ.erase i, (w i k + w k i) / 2
    else -(w i j + w j i) / 2

private lemma sepMatrix_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ι → ℝ) (i j : ι) :
    sepMatrix w j i = sepMatrix w i j := by
  simp only [sepMatrix, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    ring

private lemma sepMatrix_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ι → ℝ) (i : ι) :
    ∑ j : ι, sepMatrix w i j = 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [sepMatrix, Matrix.of_apply, ↓reduceIte]
  have hrest : (∑ j ∈ Finset.univ.erase i,
      if i = j then (∑ k ∈ Finset.univ.erase i, (w i k + w k i) / 2)
      else -(w i j + w j i) / 2) =
      -∑ j ∈ Finset.univ.erase i, (w i j + w j i) / 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp only [hij, ↓reduceIte]
    ring
  rw [hrest, add_neg_cancel]

private lemma sepMatrix_pairing_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ι → ℝ) {A : Matrix ι ι ℝ} (hAsymm : ∀ i j : ι, A j i = A i j) :
    (∑ i : ι, ∑ j : ι, sepMatrix w i j * A i j) =
      (1 / 2) * ∑ i : ι, ∑ j : ι, w i j * (A i i - 2 * A i j + A j j) := by
  have hdiag (i : ι) : (∑ j : ι, sepMatrix w i j * A i j) =
      ∑ j : ι, ((w i j + w j i) / 2) * (A i i - A i j) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ ((w i j + w j i) / 2) * (A i i - A i j))
        (Finset.mem_univ i)]
    simp only [sepMatrix, Matrix.of_apply, ↓reduceIte, sub_self, mul_zero, zero_add]
    rw [Finset.sum_mul (a := A i i), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp only [hij, ↓reduceIte]
    ring
  simp_rw [hdiag]
  have hsplit : (∑ i : ι, ∑ j : ι, ((w i j + w j i) / 2) * (A i i - A i j)) =
      (1 / 2) * ((∑ i : ι, ∑ j : ι, w i j * (A i i - A i j)) +
        (∑ i : ι, ∑ j : ι, w j i * (A i i - A i j))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit]
  congr 1
  have hswap : (∑ i : ι, ∑ j : ι, w j i * (A i i - A i j)) =
      ∑ i : ι, ∑ j : ι, w i j * (A j j - A i j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hAsymm j i]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma distortedQuad_sepMatrix_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ι → ℝ} (hd : IsSemimetric d) {C : ℝ} (hC : 1 ≤ C) (w : ι → ι → ℝ) :
    -(∑ i : ι, ∑ j : ι, w i j * (if 0 ≤ w i j then C ^ 2 * d i j ^ 2 else d i j ^ 2)) ≤
      distortedQuad (fun i j ↦ d i j ^ 2) C (sepMatrix w) := by
  let b : ι → ι → ℝ := fun i j ↦ if 0 ≤ w i j then C ^ 2 * d i j ^ 2 else d i j ^ 2
  have hsq : (1 : ℝ) ≤ C ^ 2 := by nlinarith
  have hb_ge_one (i j : ι) : w i j * d i j ^ 2 ≤ w i j * b i j := by
    dsimp only [b]
    split_ifs with hw
    · exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hsq) hw
    · exact le_rfl
  have hb_ge_C (i j : ι) : w i j * (C ^ 2 * d i j ^ 2) ≤ w i j * b i j := by
    dsimp only [b]
    split_ifs with hw
    · exact le_rfl
    · exact mul_le_mul_of_nonpos_left (le_mul_of_one_le_left (sq_nonneg _) hsq) (le_of_not_ge hw)
  have hterm (i j : ι) :
      -(w i j * b i j + w j i * b j i) ≤
        (2 * if 0 < sepMatrix w i j then d i j ^ 2 * sepMatrix w i j else 0) +
          2 * (C ^ 2 * if sepMatrix w i j < 0 then d i j ^ 2 * sepMatrix w i j else 0) := by
    by_cases hij : i = j
    · subst hij
      simp [b, hd.self i]
    · have hQij : sepMatrix w i j = -(w i j + w j i) / 2 := by simp [sepMatrix, hij]
      have hdcomm : d j i ^ 2 = d i j ^ 2 := by rw [hd.comm j i]
      have h1_one := hb_ge_one i j
      have h2_one : w j i * d i j ^ 2 ≤ w j i * b j i := by simpa only [hdcomm] using hb_ge_one j i
      have h1_C := hb_ge_C i j
      have h2_C : w j i * (C ^ 2 * d i j ^ 2) ≤ w j i * b j i := by
        simpa only [hdcomm] using hb_ge_C j i
      by_cases hpos : 0 < sepMatrix w i j
      · have hnotneg : ¬ sepMatrix w i j < 0 := not_lt.mpr hpos.le
        simp only [hpos, hnotneg, ↓reduceIte, mul_zero, add_zero]
        rw [hQij] at hpos ⊢
        linarith
      · by_cases hneg : sepMatrix w i j < 0
        · simp only [hpos, hneg, ↓reduceIte, mul_zero, zero_add]
          rw [hQij] at hneg ⊢
          linarith
        · simp only [hpos, hneg, ↓reduceIte, mul_zero, add_zero]
          have hzero : sepMatrix w i j = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
          have hwsum : w i j + w j i = 0 := by rw [hQij] at hzero; linarith
          have hlin : w i j * d i j ^ 2 + w j i * d i j ^ 2 = 0 := by
            linear_combination d i j ^ 2 * hwsum
          linarith
  have h2sum : 2 * (∑ i : ι, ∑ j : ι, w i j * b i j) =
      ∑ i : ι, ∑ j : ι, (w i j * b i j + w j i * b j i) := by
    calc 2 * (∑ i : ι, ∑ j : ι, w i j * b i j)
        = (∑ i : ι, ∑ j : ι, w i j * b i j) + (∑ i : ι, ∑ j : ι, w j i * b j i) := by
          rw [Finset.sum_comm (f := fun i j ↦ w j i * b j i)]; ring
      _ = ∑ i : ι, ∑ j : ι, (w i j * b i j + w j i * b j i) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm
  have hle_sum : -(2 * ∑ i : ι, ∑ j : ι, w i j * b i j) ≤
      2 * distortedQuad (fun i j ↦ d i j ^ 2) C (sepMatrix w) := by
    rw [h2sum, ← Finset.sum_neg_distrib, distortedQuad_def, mul_add]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ hterm i j
  linarith

/-- **Linial–London–Rabinovich conic / SDP duality theorem.** For a finite semimetric space
$(\iota, d)$ and $C \ge 1$, there exists a bi-Lipschitz embedding into $\mathbb{R}^{|\iota|}$
with distortion at most $C$ if and only if $\mathrm{distortedQuad}(d^2, C, Q) \le 0$ for every
centered positive semidefinite matrix $Q \in \mathcal{O}_\iota(\mathbb{R})$. -/
theorem IsSemimetric.exists_euclidean_hasSemimetricDistortion_iff_forall_centeredPosSemidef
    {ι : Type*} [Fintype ι] {d : ι → ι → ℝ} (hd : IsSemimetric d) {C : ℝ} (hC : 1 ≤ C) :
    (∃ Φ : ι → EuclideanSpace ℝ (Fin (Fintype.card ι)),
        HasSemimetricDistortion d dist C Φ) ↔
      ∀ Q : Matrix ι ι ℝ, Q.IsCenteredPosSemidef →
        Metric.distortedQuad (fun i j ↦ d i j ^ 2) C Q ≤ 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Φ, hΦ_dist⟩ Q hQ
    obtain ⟨s, hs, hΦ⟩ := hasSemimetricDistortion_iff.mp hΦ_dist
    have hC_nonneg : 0 ≤ C := zero_le_one.trans hC
    have hs_sq_pos : 0 < s ^ 2 := sq_pos_of_pos hs
    have hS_nonpos : (∑ i : ι, ∑ j : ι, dist (Φ i) (Φ j) ^ 2 * Q i j) ≤ 0 := by
      have hexp : (∑ i : ι, ∑ j : ι, dist (Φ i) (Φ j) ^ 2 * Q i j) =
          -2 * ∑ r : Fin (Fintype.card ι),
            (∑ i : ι, ∑ j : ι, (Φ i).ofLp r * Q i j * (Φ j).ofLp r) := by
        have hterm (i j : ι) : dist (Φ i) (Φ j) ^ 2 * Q i j =
            ‖Φ i‖ ^ 2 * Q i j + Q i j * ‖Φ j‖ ^ 2 -
              2 * ∑ r : Fin (Fintype.card ι), (Φ i).ofLp r * Q i j * (Φ j).ofLp r := by
          have hdist_inner : dist (Φ i) (Φ j) ^ 2 =
              ‖Φ i‖ ^ 2 - 2 * ∑ r : Fin (Fintype.card ι), (Φ i).ofLp r * (Φ j).ofLp r +
                ‖Φ j‖ ^ 2 := by
            rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, real_inner_sub_sub_self,
              real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
              EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            congr 1; congr 1; congr 1
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [star_trivial]; ring
          rw [hdist_inner, add_mul, sub_mul, mul_assoc, Finset.mul_sum]
          have hsub : (∑ r : Fin (Fintype.card ι), (Φ i).ofLp r * (Φ j).ofLp r) * Q i j =
              ∑ r : Fin (Fintype.card ι), (Φ i).ofLp r * Q i j * (Φ j).ofLp r := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun r _ ↦ by ring
          rw [hsub, ← Finset.mul_sum]
          ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have h1 : (∑ i : ι, ∑ j : ι, ‖Φ i‖ ^ 2 * Q i j) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.mul_sum, hQ.row_sum i, mul_zero]
        have h2 : (∑ i : ι, ∑ j : ι, Q i j * ‖Φ j‖ ^ 2) = 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.sum_mul, hQ.col_sum j, zero_mul]
        rw [h1, h2, zero_add, zero_sub]
        have h3 : (∑ i : ι, ∑ j : ι,
            2 * ∑ r : Fin (Fintype.card ι), (Φ i).ofLp r * Q i j * (Φ j).ofLp r) =
            2 * ∑ r : Fin (Fintype.card ι),
              ∑ i : ι, ∑ j : ι, (Φ i).ofLp r * Q i j * (Φ j).ofLp r := by
          have h3a : (∑ i : ι, ∑ j : ι,
              2 * ∑ r : Fin (Fintype.card ι), (Φ i).ofLp r * Q i j * (Φ j).ofLp r) =
              2 * ∑ i : ι, ∑ j : ι,
                ∑ r : Fin (Fintype.card ι), (Φ i).ofLp r * Q i j * (Φ j).ofLp r := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
          rw [h3a]
          congr 1
          have hswap1 : (∑ i : ι, ∑ j : ι,
              ∑ r : Fin (Fintype.card ι), (Φ i).ofLp r * Q i j * (Φ j).ofLp r) =
              ∑ i : ι, ∑ r : Fin (Fintype.card ι),
                ∑ j : ι, (Φ i).ofLp r * Q i j * (Φ j).ofLp r :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          rw [hswap1, Finset.sum_comm]
        rw [h3]
        ring
      rw [hexp]
      have hcoord (r : Fin (Fintype.card ι)) :
          0 ≤ ∑ i : ι, ∑ j : ι, (Φ i).ofLp r * Q i j * (Φ j).ofLp r := by
        let x : ι → ℝ := fun i ↦ (Φ i).ofLp r
        have hpsd := hQ.posSemidef.dotProduct_mulVec_nonneg x
        have hdot : star x ⬝ᵥ (Q *ᵥ x) =
            ∑ i : ι, ∑ j : ι, (Φ i).ofLp r * Q i j * (Φ j).ofLp r := by
          simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, x]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rwa [← hdot]
      nlinarith [Finset.sum_nonneg (s := Finset.univ) fun r _ ↦ hcoord r]
    have hcomp : s ^ 2 * Metric.distortedQuad (fun i j ↦ d i j ^ 2) C Q ≤
        ∑ i : ι, ∑ j : ι, dist (Φ i) (Φ j) ^ 2 * Q i j := by
      rw [Metric.distortedQuad_def, mul_add]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      obtain ⟨hlb, hub⟩ := hΦ i j
      have hlb_sq : s ^ 2 * d i j ^ 2 ≤ dist (Φ i) (Φ j) ^ 2 := by
        have h' := (sq_le_sq₀ (mul_nonneg hs.le (hd.nonneg i j)) dist_nonneg).mpr hlb
        linarith [show (s * d i j) ^ 2 = s ^ 2 * d i j ^ 2 by ring]
      have hub_sq : dist (Φ i) (Φ j) ^ 2 ≤ s ^ 2 * C ^ 2 * d i j ^ 2 := by
        have h' := (sq_le_sq₀ dist_nonneg
          (mul_nonneg (mul_nonneg hs.le hC_nonneg) (hd.nonneg i j))).mpr hub
        linarith [show (s * C * d i j) ^ 2 = s ^ 2 * C ^ 2 * d i j ^ 2 by ring]
      rcases lt_trichotomy (Q i j) 0 with hneg | hzero | hpos
      · have hnotpos : ¬ 0 < Q i j := not_lt.mpr hneg.le
        simp only [hneg, hnotpos, ↓reduceIte, mul_zero]
        have hmul : dist (Φ i) (Φ j) ^ 2 * Q i j ≥ (s ^ 2 * C ^ 2 * d i j ^ 2) * Q i j :=
          mul_le_mul_of_nonpos_right hub_sq hneg.le
        linarith
      · simp [hzero]
      · have hnotneg : ¬ Q i j < 0 := not_lt.mpr hpos.le
        simp only [hpos, hnotneg, ↓reduceIte, mul_zero, add_zero]
        have hmul : (s ^ 2 * d i j ^ 2) * Q i j ≤ dist (Φ i) (Φ j) ^ 2 * Q i j :=
          mul_le_mul_of_nonneg_right hlb_sq hpos.le
        linarith
    exact nonpos_of_mul_nonpos_right (hcomp.trans hS_nonpos) hs_sq_pos
  · intro hquad
    classical
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      by_cases hdisj : Disjoint (distortionBox d C) (differenceCone i₀)
      · obtain ⟨f, u, v, hbox_lt, huv, hcone_gt⟩ :=
          geometric_hahn_banach_compact_closed (convex_distortionBox d C)
            (isCompact_distortionBox d C) (convex_differenceCone i₀)
            (isClosed_differenceCone i₀) hdisj
        have h0_cone : (0 : EuclideanSpace ℝ (ι × ι)) ∈ differenceCone i₀ :=
          ⟨0, Matrix.PosSemidef.zero, rfl, fun _ _ ↦ by simp⟩
        have hv_neg : v < 0 := by simpa using hcone_gt 0 h0_cone
        have hu_neg : u < 0 := huv.trans hv_neg
        have hcone_nonneg : ∀ B ∈ differenceCone i₀, 0 ≤ f B := by
          intro B hB
          by_contra hneg
          push Not at hneg
          let c : ℝ := (v - 1) / f B
          have hc_pos : 0 < c := div_pos_of_neg_of_neg (by linarith) hneg
          have hcB : c • B ∈ differenceCone i₀ := by
            obtain ⟨A, hA, h0, hrel⟩ := hB
            exact ⟨c • A, hA.smul hc_pos.le, by simp [h0], fun i j ↦ by
              simp only [PiLp.smul_apply, smul_eq_mul, hrel i j, Matrix.smul_apply]; ring⟩
          have hf_lt : f (c • B) < v := by
            rw [map_smul, smul_eq_mul]
            dsimp only [c]
            rw [div_mul_cancel₀ _ hneg.ne]
            linarith
          exact (hcone_gt (c • B) hcB).not_gt hf_lt
        let basisVec : ι × ι → EuclideanSpace ℝ (ι × ι) := fun p ↦
          WithLp.toLp 2 fun q ↦ if q = p then (1 : ℝ) else 0
        let w : ι → ι → ℝ := fun i j ↦ f (basisVec (i, j))
        have hf_expand (B : EuclideanSpace ℝ (ι × ι)) :
            f B = ∑ i : ι, ∑ j : ι, w i j * B.ofLp (i, j) := by
          have hB_sum : B = ∑ p : ι × ι, B.ofLp p • basisVec p := by
            ext q
            change B.ofLp q = (∑ p : ι × ι, B.ofLp p • basisVec p).ofLp q
            have hsum_ofLp : ∀ s : Finset (ι × ι),
                (∑ p ∈ s, B.ofLp p • basisVec p).ofLp q =
                  ∑ p ∈ s, B.ofLp p * (if q = p then (1 : ℝ) else 0) := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply,
                  smul_eq_mul, ih]
            rw [hsum_ofLp]
            simp
          conv_lhs => rw [hB_sum]
          rw [map_sum, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, smul_eq_mul, mul_comm]
        let Q : Matrix ι ι ℝ := sepMatrix w
        have hQ_psd : Q.PosSemidef := by
          refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
          · ext i j
            simp [Q, Matrix.conjTranspose_apply, sepMatrix_symm]
          · let A : Matrix ι ι ℝ := Matrix.of fun i j ↦ (x i - x i₀) * (x j - x i₀)
            have hA_psd : A.PosSemidef := by
              refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y ↦ ?_
              · ext i j
                simp [A, Matrix.conjTranspose_apply, mul_comm]
              · have hsq : (star y ⬝ᵥ (A *ᵥ y)) = (∑ i : ι, y i * (x i - x i₀)) ^ 2 := by
                  simp only [dotProduct, Matrix.mulVec, A, Matrix.of_apply, star_trivial,
                    sq, Finset.sum_mul, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
                rw [hsq]
                exact sq_nonneg _
            let BA : EuclideanSpace ℝ (ι × ι) :=
              WithLp.toLp 2 fun p : ι × ι ↦ A p.1 p.1 - 2 * A p.1 p.2 + A p.2 p.2
            have hBA_cone : BA ∈ differenceCone i₀ := ⟨A, hA_psd, by simp [A], fun _ _ ↦ rfl⟩
            have hBA_nonneg : 0 ≤ f BA := hcone_nonneg BA hBA_cone
            have hpair : (∑ i : ι, ∑ j : ι, Q i j * A i j) = (1 / 2) * f BA := by
              rw [hf_expand BA]
              exact sepMatrix_pairing_eq w fun i j ↦ by simp [A, mul_comm]
            have hdot_eq : star x ⬝ᵥ (Q *ᵥ x) = ∑ i : ι, ∑ j : ι, Q i j * A i j := by
              have hA_exp (i j : ι) : Q i j * A i j =
                  x i * Q i j * x j - (x i * x i₀) * Q i j -
                    Q i j * (x i₀ * x j) + x i₀ ^ 2 * Q i j := by
                simp only [A, Matrix.of_apply]; ring
              simp_rw [hA_exp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
              have h1 : (∑ i : ι, ∑ j : ι, (x i * x i₀) * Q i j) = 0 :=
                Finset.sum_eq_zero fun i _ ↦ by
                  rw [← Finset.mul_sum, sepMatrix_row_sum w i, mul_zero]
              have h2 : (∑ i : ι, ∑ j : ι, Q i j * (x i₀ * x j)) = 0 := by
                rw [Finset.sum_comm]
                exact Finset.sum_eq_zero fun j _ ↦ by
                  rw [← Finset.sum_mul, ← Finset.sum_congr rfl fun i _ ↦ sepMatrix_symm w i j,
                    sepMatrix_row_sum w j, zero_mul]
              have h3 : (∑ i : ι, ∑ j : ι, x i₀ ^ 2 * Q i j) = 0 :=
                Finset.sum_eq_zero fun i _ ↦ by
                  rw [← Finset.mul_sum, sepMatrix_row_sum w i, mul_zero]
              rw [h1, h2, h3, sub_zero, sub_zero, add_zero]
              simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hdot_eq, hpair]
            linarith
        have hQ_cent : Q.IsCenteredPosSemidef :=
          Matrix.isCenteredPosSemidef_iff.mpr ⟨hQ_psd, sepMatrix_row_sum w⟩
        let Bstar : EuclideanSpace ℝ (ι × ι) :=
          WithLp.toLp 2 fun p : ι × ι ↦
            if 0 ≤ w p.1 p.2 then C ^ 2 * d p.1 p.2 ^ 2 else d p.1 p.2 ^ 2
        have hBstar_box : Bstar ∈ distortionBox d C := by
          intro i j
          have hsq : (1 : ℝ) ≤ C ^ 2 := by nlinarith
          dsimp only [Bstar]
          split_ifs
          · exact ⟨le_mul_of_one_le_left (sq_nonneg _) hsq, le_rfl⟩
          · exact ⟨le_rfl, le_mul_of_one_le_left (sq_nonneg _) hsq⟩
        have hf_Bstar : f Bstar < u := hbox_lt Bstar hBstar_box
        have hquad_pos : 0 < Metric.distortedQuad (fun i j ↦ d i j ^ 2) C Q := by
          have hge := distortedQuad_sepMatrix_ge hd hC w
          rw [hf_expand Bstar] at hf_Bstar
          dsimp only [Bstar] at hf_Bstar
          linarith
        exact absurd (hquad Q hQ_cent) hquad_pos.not_ge
      · rw [Set.not_disjoint_iff] at hdisj
        obtain ⟨B, hBox, hCone⟩ := hdisj
        exact exists_euclidean_of_mem_box_inter_cone hd hC hBox hCone
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      exact ⟨fun i ↦ isEmptyElim i,
        hasSemimetricDistortion_iff.mpr ⟨1, zero_lt_one, fun i ↦ isEmptyElim i⟩⟩

/-- **Linial–London–Rabinovich conic / SDP duality into $\ell^2(\mathbb{N})$.** For a finite
semimetric space $(\iota, d)$ and $C \ge 1$, there exists a bi-Lipschitz embedding into
$\ell^2(\mathbb{N})$ with distortion at most $C$ if and only if
$\mathrm{distortedQuad}(d^2, C, Q) \le 0$ for every centered positive semidefinite matrix
$Q \in \mathcal{O}_\iota(\mathbb{R})$. -/
theorem IsSemimetric.exists_lp2_hasSemimetricDistortion_iff_forall_centeredPosSemidef
    {ι : Type*} [Fintype ι] {d : ι → ι → ℝ} (hd : IsSemimetric d) {C : ℝ} (hC : 1 ≤ C) :
    (∃ Φ : ι → lp (fun _ : ℕ ↦ ℝ) 2, HasSemimetricDistortion d dist C Φ) ↔
      ∀ Q : Matrix ι ι ℝ, Q.IsCenteredPosSemidef →
        Metric.distortedQuad (fun i j ↦ d i j ^ 2) C Q ≤ 0 :=
  (hd.exists_lp2_hasSemimetricDistortion_iff_exists_euclidean hC).trans
    (hd.exists_euclidean_hasSemimetricDistortion_iff_forall_centeredPosSemidef hC)

/-- **Linial–London–Rabinovich conic / SDP duality into an arbitrary real Hilbert space.** For a
finite semimetric space $(\iota, d)$ and $C \ge 1$, there exists a bi-Lipschitz embedding into
some real Hilbert space $H$ (in the same universe as $\iota$) with distortion at most $C$ if and
only if $\mathrm{distortedQuad}(d^2, C, Q) \le 0$ for every centered positive semidefinite matrix
$Q \in \mathcal{O}_\iota(\mathbb{R})$. -/
theorem IsSemimetric.exists_hilbert_hasSemimetricDistortion_iff_forall_centeredPosSemidef
    {ι : Type u} [Fintype ι] {d : ι → ι → ℝ} (hd : IsSemimetric d) {C : ℝ} (hC : 1 ≤ C) :
    (∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (Φ : ι → H), HasSemimetricDistortion d dist C Φ) ↔
      ∀ Q : Matrix ι ι ℝ, Q.IsCenteredPosSemidef →
        Metric.distortedQuad (fun i j ↦ d i j ^ 2) C Q ≤ 0 :=
  (hd.exists_hilbert_hasSemimetricDistortion_iff_exists_euclidean hC).trans
    (hd.exists_euclidean_hasSemimetricDistortion_iff_forall_centeredPosSemidef hC)

/-- Every finite semimetric space $(\iota, d)$ has finite Euclidean distortion
$c_2(\iota, d) \neq \infty$. -/
theorem IsSemimetric.infEuclideanDistortion_ne_top_of_finite
    {ι : Type*} [Finite ι] {d : ι → ι → ℝ} (hd : IsSemimetric d) :
    infEuclideanDistortion d ≠ ⊤ := by
  classical
  have := Fintype.ofFinite ι
  by_cases hsub : Subsingleton ι
  · have hdist : HasSemimetricDistortion d dist 1
        (fun _ : ι ↦ (0 : lp (fun _ : ℕ ↦ ℝ) 2)) :=
      HasSemimetricDistortion.of_subsingleton hd.self (fun _ ↦ dist_self _) 1 _
    have hle : infEuclideanDistortion d ≤ ENNReal.ofReal 1 := by
      rw [infEuclideanDistortion_def]
      exact infSemimetricDistortion_le_of_hasSemimetricDistortion le_rfl hdist
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  · have hnt : Nontrivial ι := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨a₀, b₀, hab₀⟩ := exists_pair_ne ι
    let offPairs : Finset (ι × ι) := Finset.univ.filter fun p : ι × ι ↦ p.1 ≠ p.2
    have hoff_ne : offPairs.Nonempty := ⟨(a₀, b₀), by simp [offPairs, hab₀]⟩
    let m : ℝ := offPairs.inf' hoff_ne fun p ↦ d p.1 p.2
    let M : ℝ := offPairs.sup' hoff_ne fun p ↦ d p.1 p.2
    have hm_pos : 0 < m := by
      rw [Finset.lt_inf'_iff]
      intro p hp
      simp only [offPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hd.pos_of_ne hp
    have hm_le_M : m ≤ M :=
      (Finset.inf'_le (fun p : ι × ι ↦ d p.1 p.2) hoff_ne.choose_spec).trans
        (Finset.le_sup' (fun p : ι × ι ↦ d p.1 p.2) hoff_ne.choose_spec)
    have hM_pos : 0 < M := hm_pos.trans_le hm_le_M
    have h1_le_C : 1 ≤ M / m := (one_le_div hm_pos).mpr hm_le_M
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let φ : ι → EuclideanSpace ℝ (Fin (Fintype.card ι)) := fun i ↦
      WithLp.toLp 2 fun k ↦ if k = e i then (1 : ℝ) else 0
    have hφ_dist {i j : ι} (hij : i ≠ j) : dist (φ i) (φ j) = Real.sqrt 2 := by
      refine (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg 2)).mp ?_
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt zero_le_two]
      have heij : e i ≠ e j := e.injective.ne hij
      have hsum : (∑ k : Fin (Fintype.card ι), ((φ i - φ j).ofLp k) ^ 2) =
          ((φ i - φ j).ofLp (e i)) ^ 2 + ((φ i - φ j).ofLp (e j)) ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (e i)),
          ← Finset.add_sum_erase (Finset.univ.erase (e i)) _
            (Finset.mem_erase.mpr ⟨heij.symm, Finset.mem_univ (e j)⟩)]
        have hzero : (∑ k ∈ (Finset.univ.erase (e i)).erase (e j),
            ((φ i - φ j).ofLp k) ^ 2) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hki : k ≠ e i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
            have hkj : k ≠ e j := (Finset.mem_erase.mp hk).1
            change ((if k = e i then (1 : ℝ) else 0) - (if k = e j then (1 : ℝ) else 0)) ^ 2 = 0
            simp [hki, hkj]
        rw [hzero, add_zero]
      rw [hsum]
      change ((if e i = e i then (1 : ℝ) else 0) - (if e i = e j then (1 : ℝ) else 0)) ^ 2 +
        ((if e j = e i then (1 : ℝ) else 0) - (if e j = e j then (1 : ℝ) else 0)) ^ 2 = 2
      simp only [↓reduceIte, heij, Ne.symm heij]
      norm_num
    let s : ℝ := Real.sqrt 2 / M
    have hs_pos : 0 < s := div_pos (Real.sqrt_pos.mpr zero_lt_two) hM_pos
    have hφ_emb : HasSemimetricDistortion d dist (M / m) φ := by
      refine hasSemimetricDistortion_iff.mpr ⟨s, hs_pos, fun i j ↦ ?_⟩
      rcases eq_or_ne i j with rfl | hij
      · simp [hd.self i]
      · have hp : (i, j) ∈ offPairs := by simp [offPairs, hij]
        have hd_ge_m : m ≤ d i j := Finset.inf'_le (fun p : ι × ι ↦ d p.1 p.2) hp
        have hd_le_M : d i j ≤ M := Finset.le_sup' (fun p : ι × ι ↦ d p.1 p.2) hp
        rw [hφ_dist hij]
        refine ⟨?_, ?_⟩
        · calc s * d i j ≤ s * M := mul_le_mul_of_nonneg_left hd_le_M hs_pos.le
            _ = Real.sqrt 2 := by
                change (Real.sqrt 2 / M) * M = Real.sqrt 2
                field_simp [hM_pos.ne']
        · calc Real.sqrt 2 = s * (M / m) * m := by
                change Real.sqrt 2 = (Real.sqrt 2 / M) * (M / m) * m
                field_simp [hM_pos.ne', hm_pos.ne']
            _ ≤ s * (M / m) * d i j :=
              mul_le_mul_of_nonneg_left hd_ge_m (mul_nonneg hs_pos.le (zero_le_one.trans h1_le_C))
    have hlp2 : HasSemimetricDistortion d dist (M / m)
        (fun i ↦ euclideanToLp2 (Fintype.card ι) (φ i)) := by
      obtain ⟨r, hr, h⟩ := hasSemimetricDistortion_iff.mp hφ_emb
      exact hasSemimetricDistortion_iff.mpr
        ⟨r, hr, fun i j ↦ by simpa only [dist_euclideanToLp2] using h i j⟩
    rw [infEuclideanDistortion_def]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (infSemimetricDistortion_le_of_hasSemimetricDistortion h1_le_C hlp2)

/-- **Linial–London–Rabinovich max-ratio theorem.** For every finite semimetric space $(\iota, d)$
with $|\iota| \ge 2$, the squared Euclidean distortion satisfies
$$c_2(\iota, d)^2 = \max\!\left\{1,\, \sup_{Q \in \mathcal{O}_\iota^1(\mathbb{R})}
  \frac{\sum_{Q_{ij} > 0} d(i, j)^2 Q_{ij}}{-\sum_{Q_{ij} < 0} d(i, j)^2 Q_{ij}}\right\}.$$ -/
theorem IsSemimetric.toReal_infEuclideanDistortion_sq_eq_max_one_sSup
    {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {d : ι → ι → ℝ} (hd : IsSemimetric d) :
    (infEuclideanDistortion d).toReal ^ 2 =
      max 1 (sSup (Matrix.llrRatio d '' Matrix.centeredPosSemidefUnit ι)) := by
  let K : Set (Matrix ι ι ℝ) := Matrix.centeredPosSemidefUnit ι
  let S : Set ℝ := Matrix.llrRatio d '' K
  have hK_ne : K.Nonempty := Matrix.nonempty_centeredPosSemidefUnit_of_two_le_card hcard
  have hK_comp : IsCompact K := Matrix.isCompact_centeredPosSemidefUnit ι
  have hS_ne : S.Nonempty := hK_ne.image _
  have hS_comp : IsCompact S := hK_comp.image_of_continuousOn (Matrix.continuousOn_llrRatio hd)
  have hS_bdd : BddAbove S := hS_comp.bddAbove
  have hne_top : infEuclideanDistortion d ≠ ⊤ := hd.infEuclideanDistortion_ne_top_of_finite
  set c : ℝ := (infEuclideanDistortion d).toReal
  have hc1 : 1 ≤ c := by
    have h1 : (1 : ℝ≥0∞) ≤ infEuclideanDistortion d := by
      rw [infEuclideanDistortion_def]
      exact one_le_infSemimetricDistortion d _
    simpa only [c, ENNReal.toReal_one] using ENNReal.toReal_mono hne_top h1
  have hofReal : infEuclideanDistortion d = ENNReal.ofReal c := (ENNReal.ofReal_toReal hne_top).symm
  have hchar : ∀ C : ℝ, 1 ≤ C → (c ≤ C ↔ sSup S ≤ C ^ 2) := by
    intro C hC
    have h1 : c ≤ C ↔ infEuclideanDistortion d ≤ ENNReal.ofReal C := by
      rw [hofReal, ENNReal.ofReal_le_ofReal_iff (zero_le_one.trans hC)]
    rw [h1, hd.infEuclideanDistortion_le_ofReal_iff_forall_finset hC,
      ← hd.exists_hilbert_hasSemimetricDistortion_iff_forall_finset_lp2 hC,
      hd.exists_lp2_hasSemimetricDistortion_iff_forall_centeredPosSemidef hC]
    refine ⟨fun hQ ↦ ?_, fun hsup Q hQ ↦ ?_⟩
    · refine csSup_le hS_ne ?_
      rintro _ ⟨Q, hQK, rfl⟩
      rw [Matrix.mem_centeredPosSemidefUnit_iff] at hQK
      have hne : Q ≠ 0 := by
        intro h0
        simp [h0] at hQK
      exact (Matrix.llrRatio_le_sq_iff hd hQK.1 hne C).mpr (hQ Q hQK.1)
    · by_cases h0 : Q = 0
      · subst h0; simp
      · have hpos : 0 < Matrix.posEntrySum Q := hQ.posEntrySum_pos_of_ne_zero h0
        let Q' : Matrix ι ι ℝ := (Matrix.posEntrySum Q)⁻¹ • Q
        have hQ'K : Q' ∈ K := by
          rw [Matrix.mem_centeredPosSemidefUnit_iff]
          exact ⟨hQ.smul (inv_nonneg.mpr hpos.le), by
            rw [Matrix.posEntrySum_smul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']⟩
        have hrat_le : Matrix.llrRatio d Q ≤ C ^ 2 := by
          have hmem : Matrix.llrRatio d Q' ∈ S := ⟨Q', hQ'K, rfl⟩
          have heq : Matrix.llrRatio d Q' = Matrix.llrRatio d Q :=
            Matrix.llrRatio_smul d (inv_pos.mpr hpos) Q
          rw [← heq]
          exact (le_csSup hS_bdd hmem).trans hsup
        exact (Matrix.llrRatio_le_sq_iff hd hQ h0 C).mp hrat_le
  set M : ℝ := max 1 (sSup S)
  have hM1 : 1 ≤ M := le_max_left 1 (sSup S)
  have hsqrt1 : 1 ≤ Real.sqrt M := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hM1
  have hsqrt_sq : Real.sqrt M ^ 2 = M := Real.sq_sqrt (zero_le_one.trans hM1)
  have h_le : c ^ 2 ≤ M := by
    have hc_le : c ≤ Real.sqrt M :=
      (hchar (Real.sqrt M) hsqrt1).mpr (by rw [hsqrt_sq]; exact le_max_right 1 (sSup S))
    exact ((sq_le_sq₀ (zero_le_one.trans hc1) (Real.sqrt_nonneg M)).mpr hc_le).trans_eq hsqrt_sq
  exact le_antisymm h_le (max_le (by nlinarith) ((hchar c hc1).mp le_rfl))

/-- When a finite semimetric space $(\iota, d)$ with $|\iota| \ge 2$ fails strict semimetric
$2$-negative type, the Linial–London–Rabinovich supremum is at least $1$ and equals
$c_2(\iota, d)^2$ directly without $\max\{1, \cdot\}$. -/
theorem IsSemimetric.toReal_infEuclideanDistortion_sq_eq_sSup_of_not_strictTwoNeg
    {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {d : ι → ι → ℝ} (hd : IsSemimetric d)
    (hnot : ¬ IsSemimetricStrictPNegativeType d 2) :
    1 ≤ sSup (Matrix.llrRatio d '' Matrix.centeredPosSemidefUnit ι) ∧
      (infEuclideanDistortion d).toReal ^ 2 =
        sSup (Matrix.llrRatio d '' Matrix.centeredPosSemidefUnit ι) := by
  rw [isSemimetricStrictPNegativeType_fintype_iff] at hnot
  push Not at hnot
  obtain ⟨ξ, hξ_zero, hξ_ne, hquad_nonneg⟩ := hnot
  let Q₀ : Matrix ι ι ℝ := Matrix.of fun i j ↦ ξ.ofLp i * ξ.ofLp j
  have hQ₀ : Q₀.IsCenteredPosSemidef :=
    Matrix.IsCenteredPosSemidef.of_vecMulVec (EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ_zero)
  have hQ₀_ne : Q₀ ≠ 0 := fun h0 ↦ hξ_ne (by
    ext i
    have hii := congr_fun (congr_fun h0 i) i
    simp only [Q₀, Matrix.of_apply, Matrix.zero_apply, mul_self_eq_zero] at hii
    exact hii)
  have hpos : 0 < Matrix.posEntrySum Q₀ := hQ₀.posEntrySum_pos_of_ne_zero hQ₀_ne
  let Q : Matrix ι ι ℝ := (Matrix.posEntrySum Q₀)⁻¹ • Q₀
  have hQ_mem : Q ∈ Matrix.centeredPosSemidefUnit ι := by
    rw [Matrix.mem_centeredPosSemidefUnit_iff]
    exact ⟨hQ₀.smul (inv_nonneg.mpr hpos.le), by
      rw [Matrix.posEntrySum_smul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']⟩
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by simp [h0] at hQ_mem
  have hdistQuad_Q₀ : 0 ≤ Metric.distortedQuad (fun i j ↦ d i j ^ 2) 1 Q₀ := by
    rw [Metric.distortedQuad_one_vecMulVec]
    have heq : (∑ i : ι, ∑ j : ι, d i j ^ 2 * ξ.ofLp i * ξ.ofLp j) =
        ⟪semimetricPDistLin d 2 ξ, ξ⟫_ℝ := by
      rw [inner_semimetricPDistLin_self]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [semimetricDistPow_of_pos two_pos, Real.rpow_two]
    rwa [heq]
  have h1_le_rat : 1 ≤ Matrix.llrRatio d Q :=
    (Matrix.one_le_llrRatio_iff hd (Matrix.mem_centeredPosSemidefUnit_iff.mp hQ_mem).1 hQ_ne).mpr
      (by rw [Metric.distortedQuad_smul _ _ (inv_nonneg.mpr hpos.le)]
          exact mul_nonneg (inv_nonneg.mpr hpos.le) hdistQuad_Q₀)
  have h1_le_sup : 1 ≤ sSup (Matrix.llrRatio d '' Matrix.centeredPosSemidefUnit ι) :=
    h1_le_rat.trans (le_csSup ((Matrix.isCompact_centeredPosSemidefUnit ι).image_of_continuousOn
      (Matrix.continuousOn_llrRatio hd)).bddAbove ⟨Q, hQ_mem, rfl⟩)
  exact ⟨h1_le_sup, by
    rw [hd.toReal_infEuclideanDistortion_sq_eq_max_one_sSup hcard, max_eq_right h1_le_sup]⟩
end LinialLondonRabinovichDuality
end Metric
