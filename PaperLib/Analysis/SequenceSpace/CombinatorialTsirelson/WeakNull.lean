module

public import PaperLib.Analysis.SequenceSpace.CombinatorialTsirelson.RegularFamily
public import PaperLib.Analysis.SequenceSpace.CombinatorialTsirelson.SchreierFamily
public import PaperLib.Analysis.SequenceSpace.CombinatorialTsirelson.Space
public import Mathlib.Analysis.RCLike.Basic

import PaperLib.Analysis.SequenceSpace.CombinatorialTsirelson.SchreierAverages
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.PNat.Interval

/-!
# Weak Nullity of the Basis in Combinatorial Tsirelson Spaces

This module proves that for any nested fundamental-sequence system `sys` below $\omega_1$, any
countable ordinal $\alpha < \omega_1$, and any contraction parameter $\theta \in (0, 1)$, the
canonical unit vector basis $(e_n)_{n=1}^\infty$ of the combinatorial Tsirelson Banach space
$T[\theta, \mathcal{S}_\alpha]$ (`PaperLib.CombinatorialTsirelson.Space`) is weakly null.

Consequently, for every continuous linear operator $U$ on $T[\theta, \mathcal{S}_\alpha]$ with
$1 \le \alpha < \omega_1$ and $0 < \theta < 1$, the sequence $(U e_n)_{n=1}^\infty$ is weakly null,
and by a gliding-hump argument one can extract arbitrarily far basis vectors whose images under $U$
are arbitrarily close in norm to finite block vectors supported strictly above any prescribed bound
$L \in \mathbb{N}_+$.

## Main declarations

* `PaperLib.CombinatorialTsirelson.exists_finitely_supported_approx`,
  `PaperLib.CombinatorialTsirelson.exists_finitely_supported_tail_approx`:
  finite initial-segment and tail block approximations in `Space 𝕜 θ ℱ` when `0 < θ ≤ 1` and
  `schreierOne ⊆ ℱ`.
* `PaperLib.CombinatorialTsirelson.tendsto_dual_basisVec_zero`:
  weak nullity of the canonical unit basis $(e_n)_{n=1}^\infty$ in
  `Space 𝕜 θ (schreierFamily sys α)` for $0 < \theta < 1$ and $\alpha < \omega_1$.
* `PaperLib.CombinatorialTsirelson.tendsto_dual_map_basisVec_zero`:
  weak nullity of $(U e_n)_{n=1}^\infty$ for any bounded linear operator
  $U \in \mathcal{B}(T[\theta, \mathcal{S}_\alpha])$.
* `PaperLib.CombinatorialTsirelson.exists_finitely_supported_image_basisVec_approx`:
  gliding-hump approximation of $U e_j$ ($j > L$) by finite block vectors supported on
  `Finset.Ioc L M` when $1 \le \alpha < \omega_1$ and $0 < \theta < 1$.

## References

- S. A. Argyros and A. Tolias, *Methods in the theory of hereditarily indecomposable Banach
  spaces*, Memoirs of the American Mathematical Society, vol. 170, no. 806, 2004.
  DOI: `10.1090/memo/0806`.
- S. A. Argyros and R. G. Haydon, *A hereditarily indecomposable $\mathscr{L}_\infty$-space that
  solves the scalar-plus-compact problem*, Acta Mathematica, vol. 206, no. 1, pp. 1–54, 2011.
  DOI: `10.1007/s11511-011-0058-y`.
- P. G. Casazza and T. J. Shura, *Tsirelson's Space*, Lecture Notes in Mathematics, Springer,
  1989. DOI: `10.1007/bfb0085267`.
- J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces II*, Springer, 1979.
  DOI: `10.1007/978-3-662-35347-9`.
* Natalia Maślany, *Isometries of combinatorial Tsirelson spaces*, arXiv:2209.00113 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function NormedSpace Set Topology
open scoped BigOperators ENNReal NNReal Ordinal

namespace PaperLib.CombinatorialTsirelson

/-! ### Finite-support norm approximations in `Space 𝕜 θ ℱ` -/

section FiniteApprox

variable {𝕜 : Type*} [RCLike 𝕜] {θ : ℝ} {ℱ : Set (Finset ℕ+)}

private theorem unconditionalBasis_proj_eq_restrictOp [Fact (0 < θ)] [Fact (θ ≤ 1)]
    (hS1 : schreierOne ⊆ ℱ) (s : Finset ℕ+) (x : Space 𝕜 θ ℱ) :
    (Space.unconditionalBasis 𝕜 θ ℱ hS1).proj s x = Space.restrictOp 𝕜 θ ℱ s x := by
  ext n
  rw [Space.unconditionalBasis_proj_apply, Space.restrictOp_apply]

/-- For `0 < θ ≤ 1` and `schreierOne ⊆ ℱ`, every vector `x : Space 𝕜 θ ℱ` can be arbitrarily
closely approximated in norm by `Space.restrictOp 𝕜 θ ℱ (Finset.Iic M) x` for some `M > L`. -/
theorem exists_finitely_supported_approx [Fact (0 < θ)] [Fact (θ ≤ 1)]
    (hS1 : schreierOne ⊆ ℱ) (x : Space 𝕜 θ ℱ) (L : ℕ+) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ+, L < M ∧ ‖x - Space.restrictOp 𝕜 θ ℱ (Finset.Iic M) x‖ < ε := by
  have hexp := (Space.unconditionalBasis 𝕜 θ ℱ hS1).expansion x
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hexp
  obtain ⟨s₀, hs₀⟩ := hexp ε hε
  let M : ℕ+ := Finset.sup (insert (L + 1) s₀) id
  have hLM : L < M := by
    have hle : L + 1 ≤ M := Finset.le_sup (f := id) (Finset.mem_insert_self (L + 1) s₀)
    exact lt_of_lt_of_le (PNat.lt_succ_self L) hle
  have hs₀_sub : s₀ ⊆ Finset.Iic M := by
    intro n hn
    rw [Finset.mem_Iic]
    exact Finset.le_sup (f := id) (Finset.mem_insert_of_mem hn)
  refine ⟨M, hLM, ?_⟩
  have hdist := hs₀ (Finset.Iic M) hs₀_sub
  rw [dist_comm, dist_eq_norm] at hdist
  have hproj :
      (∑ b ∈ Finset.Iic M,
        (Space.unconditionalBasis 𝕜 θ ℱ hS1).coord b x •
          (Space.unconditionalBasis 𝕜 θ ℱ hS1) b) =
        Space.restrictOp 𝕜 θ ℱ (Finset.Iic M) x := by
    rw [← unconditionalBasis_proj_eq_restrictOp hS1, GeneralSchauderBasis.proj_apply]
  rwa [hproj] at hdist

/-- Tail block approximation in `Space 𝕜 θ ℱ`: if `x` vanishes on `Finset.Iic L`, then `x` can be
approximated within `ε > 0` by `Space.restrictOp 𝕜 θ ℱ (Finset.Ioc L M) x` for some `M > L`. -/
theorem exists_finitely_supported_tail_approx [Fact (0 < θ)] [Fact (θ ≤ 1)]
    (hS1 : schreierOne ⊆ ℱ) {x : Space 𝕜 θ ℱ} {L : ℕ+} (hx : ∀ n ≤ L, x n = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ+, L < M ∧ ‖x - Space.restrictOp 𝕜 θ ℱ (Finset.Ioc L M) x‖ < ε := by
  obtain ⟨M, hLM, happrox⟩ := exists_finitely_supported_approx hS1 x L hε
  refine ⟨M, hLM, ?_⟩
  have heq : Space.restrictOp 𝕜 θ ℱ (Finset.Iic M) x =
      Space.restrictOp 𝕜 θ ℱ (Finset.Ioc L M) x := by
    ext n
    simp only [Space.restrictOp_apply, restrict_apply, Finset.mem_Iic, Finset.mem_Ioc]
    by_cases hnL : n ≤ L
    · have hnot : ¬ L < n := not_lt.mpr hnL
      simp [hnot, hx n hnL]
    · have hgt : L < n := not_le.mp hnL
      simp [hgt]
  rwa [← heq]

end FiniteApprox

/-! ### Weak nullity and gliding-hump block approximation -/

section WeakNullAndGlidingHump

private noncomputable def linCombOfWeights {𝕜 : Type*} [RCLike 𝕜] {θ : ℝ}
    {ℱ : Set (Finset ℕ+)} [Fact (θ ≤ 1)] (φ : ℕ → ℕ+) (u : ℕ → 𝕜)
    (S : Finset ℕ) (w : ℕ → ℝ) : Space 𝕜 θ ℱ :=
  ∑ k ∈ S, ((w k : 𝕜) * u k) • Space.basisVec 𝕜 θ ℱ (φ k)

private theorem linCombOfWeights_apply {𝕜 : Type*} [RCLike 𝕜] {θ : ℝ}
    {ℱ : Set (Finset ℕ+)} [Fact (θ ≤ 1)] {φ : ℕ → ℕ+} (hφ : StrictMono φ) (u : ℕ → 𝕜)
    (S : Finset ℕ) (w : ℕ → ℝ) (n : ℕ+) :
    linCombOfWeights (θ := θ) (ℱ := ℱ) φ u S w n =
      if h : ∃ k ∈ S, φ k = n then
        (w (Classical.choose h) : 𝕜) * u (Classical.choose h)
      else 0 := by
  classical
  simp only [linCombOfWeights, Space.finset_sum_apply, Space.smul_apply,
    Space.basisVec_apply, Pi.single_apply]
  by_cases hex : ∃ k ∈ S, φ k = n
  · rw [dite_eq_left hex]
    let k₀ := Classical.choose hex
    rcases Classical.choose_spec hex with ⟨hk₀S, hk₀eq⟩
    rw [Finset.sum_eq_single k₀]
    · rw [hk₀eq]; simp; rfl
    · intro k _ hkne
      have hne_phi : n ≠ φ k := fun h ↦ hkne (hφ.injective (h.symm.trans hk₀eq.symm))
      simp [hne_phi]
    · intro hk₀not
      exact absurd hk₀S hk₀not
  · rw [dite_eq_right hex]
    refine Finset.sum_eq_zero fun k hkS ↦ ?_
    have hne_phi : n ≠ φ k := fun h ↦ hex ⟨k, hkS, h.symm⟩
    simp [hne_phi]

private theorem norm_linCombOfWeights_coord_le {𝕜 : Type*} [RCLike 𝕜] {θ : ℝ}
    {ℱ : Set (Finset ℕ+)} [Fact (θ ≤ 1)] {φ : ℕ → ℕ+} (hφ : StrictMono φ)
    {u : ℕ → 𝕜} (hu : ∀ k, ‖u k‖ = 1) (S : Finset ℕ) {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (n : ℕ+) :
    ‖linCombOfWeights (θ := θ) (ℱ := ℱ) φ u S w n‖ ≤
      if h : ∃ k ∈ S, φ k = n then w (Classical.choose h) else 0 := by
  rw [linCombOfWeights_apply hφ]
  by_cases hex : ∃ k ∈ S, φ k = n
  · rw [dite_eq_left hex, dite_eq_left hex, norm_mul, RCLike.norm_ofReal,
      abs_of_nonneg (hw _), hu, mul_one]
  · rw [dite_eq_right hex, dite_eq_right hex, norm_zero]

private theorem re_apply_linCombOfWeights_ge {𝕜 : Type*} [RCLike 𝕜] {θ : ℝ}
    {ℱ : Set (Finset ℕ+)} [Fact (θ ≤ 1)] (f : StrongDual 𝕜 (Space 𝕜 θ ℱ))
    {φ : ℕ → ℕ+} {u : ℕ → 𝕜} {δ : ℝ}
    (hu_re : ∀ k, δ ≤ RCLike.re (f (u k • Space.basisVec 𝕜 θ ℱ (φ k))))
    (S : Finset ℕ) {w : ℕ → ℝ} (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k ∈ S, w k = 1) :
    δ ≤ RCLike.re (f (linCombOfWeights φ u S w)) := by
  unfold linCombOfWeights
  rw [map_sum, map_sum]
  have hterm : ∀ k ∈ S,
      δ * w k ≤ RCLike.re (f (((w k : 𝕜) * u k) • Space.basisVec 𝕜 θ ℱ (φ k))) := by
    intro k _
    rw [mul_smul, map_smul, smul_eq_mul, RCLike.re_ofReal_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hu_re k) (hw_nonneg k)
  calc
    δ = δ * ∑ k ∈ S, w k := by rw [hw_sum, mul_one]
    _ = ∑ k ∈ S, δ * w k := Finset.mul_sum S w δ
    _ ≤ ∑ k ∈ S, RCLike.re (f (((w k : 𝕜) * u k) • Space.basisVec 𝕜 θ ℱ (φ k))) :=
      Finset.sum_le_sum hterm

private lemma ciSup_admissible_le {d : ℕ} {ℱ : Set (Finset ℕ+)}
    {g : (Fin d → Finset ℕ+) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hg : ∀ E, IsBlockAdmissible ℱ E → g E ≤ C) :
    (⨆ (E : Fin d → Finset ℕ+) (_ : IsBlockAdmissible ℱ E), g E) ≤ C := by
  by_cases hne : ∃ E : Fin d → Finset ℕ+, IsBlockAdmissible ℱ E
  · obtain ⟨E₀, _⟩ := hne
    have : Nonempty (Fin d → Finset ℕ+) := ⟨E₀⟩
    refine ciSup_le fun E ↦ ?_
    by_cases hE : IsBlockAdmissible ℱ E
    · simp only [ciSup_pos hE]; exact hg E hE
    · simp only [ciSup_neg hE, Real.sSup_empty]; exact hC
  · push Not at hne
    have hE0 : ∀ E : Fin d → Finset ℕ+, (⨆ (_ : IsBlockAdmissible ℱ E), g E) = 0 := by
      intro E; simp [hne E]
    simp only [hE0, ciSup_const]
    exact hC

private lemma disjoint_of_lt {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    {T : ι → Finset α} (h : ∀ {i j}, i < j → ∀ a ∈ T i, ∀ b ∈ T j, a < b)
    {i j : ι} (hij : i ≠ j) : Disjoint (T i) (T j) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact lt_irrefl a (h hlt a ha a hb)
  · exact lt_irrefl a (h hgt a hb a ha)

private lemma biUnion_convex_props {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (T : ι → Finset α) (c : ι → ℝ) (v : ι → α → ℝ)
    (hT_disj : ∀ {i j}, i ≠ j → Disjoint (T i) (T j))
    (hv_not : ∀ i ∈ I, ∀ x ∉ T i, v i x = 0)
    (hv_sum : ∀ i ∈ I, ∑ x ∈ T i, v i x = 1)
    (hc_sum : ∑ i ∈ I, c i = 1) :
    (∀ x ∉ I.biUnion T, (∑ i ∈ I, c i * v i x) = 0) ∧
    (∑ x ∈ I.biUnion T, ∑ i ∈ I, c i * v i x) = 1 := by
  classical
  refine ⟨fun x hx ↦ Finset.sum_eq_zero fun i hi ↦ ?_, ?_⟩
  · rw [hv_not i hi x fun hxT ↦ hx (Finset.mem_biUnion.mpr ⟨i, hi, hxT⟩), mul_zero]
  · rw [Finset.sum_biUnion (fun _ _ _ _ hne ↦ hT_disj hne)]
    have hinner : ∀ i ∈ I, ∑ x ∈ T i, ∑ j ∈ I, c j * v j x = c i := by
      intro i hi
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · rw [← Finset.mul_sum, hv_sum i hi, mul_one]
      · intro j hj hji
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [hv_not j hj x (Finset.disjoint_left.mp (hT_disj hji.symm) hx), mul_zero]
      · intro hnot; exact absurd hi hnot
    rw [Finset.sum_congr rfl hinner, hc_sum]

private lemma restrictOp_linCombOfWeights_eq_zero {𝕜 : Type*} [RCLike 𝕜] {θ : ℝ}
    {ℱ : Set (Finset ℕ+)} [Fact (θ ≤ 1)] {φ : ℕ → ℕ+} (hφ : StrictMono φ) (u : ℕ → 𝕜)
    (T : Finset ℕ) (hT : T.Nonempty) (v : ℕ → ℝ) (E : Finset ℕ+)
    (hdisj : Disjoint E (Finset.Icc (φ (T.min' hT)) (φ (T.max' hT)))) :
    Space.restrictOp 𝕜 θ ℱ E (linCombOfWeights (θ := θ) (ℱ := ℱ) φ u T v) = 0 := by
  refine Space.ext fun x ↦ ?_
  rw [Space.restrictOp_apply, restrict_apply, Space.zero_apply]
  by_cases hxE : x ∈ E
  · rw [ite_eq_left hxE, linCombOfWeights_apply hφ]
    exact dite_eq_right fun ⟨k, hkT, hkx⟩ ↦ Finset.disjoint_left.mp hdisj hxE <|
      Finset.mem_Icc.mpr ⟨hkx ▸ hφ.monotone (Finset.min'_le _ k hkT),
        hkx ▸ hφ.monotone (Finset.le_max' _ k hkT)⟩
  · exact ite_eq_right hxE

private lemma linCombOfWeights_biUnion {𝕜 : Type*} [RCLike 𝕜] {θ : ℝ}
    {ℱ : Set (Finset ℕ+)} [Fact (θ ≤ 1)] (φ : ℕ → ℕ+) (u : ℕ → 𝕜)
    {ι : Type*} (I : Finset ι) (T : ι → Finset ℕ) (c : ι → ℝ) (v : ι → ℕ → ℝ)
    (hT_disj : ∀ {i j}, i ≠ j → Disjoint (T i) (T j))
    (hv_not : ∀ i ∈ I, ∀ k ∉ T i, v i k = 0) :
    linCombOfWeights (θ := θ) (ℱ := ℱ) φ u (I.biUnion T) (fun k ↦ ∑ i ∈ I, c i * v i k) =
      ∑ i ∈ I, ((c i : ℝ) : 𝕜) • linCombOfWeights (θ := θ) (ℱ := ℱ) φ u (T i) (v i) := by
  dsimp only [linCombOfWeights]
  rw [Finset.sum_biUnion (fun _ _ _ _ hne ↦ hT_disj hne)]
  have hterm : ∀ j ∈ I,
      ∑ k ∈ T j, (((∑ i ∈ I, c i * v i k : ℝ) : 𝕜) * u k) • Space.basisVec 𝕜 θ ℱ (φ k) =
        ∑ i ∈ I, ((c i : ℝ) : 𝕜) •
          ∑ k ∈ T j, (((v i k : ℝ) : 𝕜) * u k) • Space.basisVec 𝕜 θ ℱ (φ k) := by
    intro j _
    simp_rw [RCLike.ofReal_sum, Finset.sum_mul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [RCLike.ofReal_mul, mul_assoc, mul_smul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_eq_single i]
  · intro j _hj hji
    have hzero :
        ∑ k ∈ T j, (((v i k : ℝ) : 𝕜) * u k) • Space.basisVec 𝕜 θ ℱ (φ k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [hv_not i hi k (Finset.disjoint_left.mp (hT_disj hji) hk),
          RCLike.ofReal_zero, zero_mul, zero_smul]
    rw [hzero, smul_zero]
  · intro hnot; exact absurd hi hnot

private lemma biUnion_weighted_restrict_eq {ι : Type*} (I : Finset ι) (T : ι → Finset ℕ)
    (c : ι → ℝ) (v : ι → ℕ → ℝ)
    (hT_disj : ∀ {i j}, i ≠ j → Disjoint (T i) (T j))
    (hv_not : ∀ i ∈ I, ∀ k ∉ T i, v i k = 0)
    (hv_sum : ∀ i ∈ I, ∑ k ∈ T i, v i k = 1) (i₀ : ι) (hi₀ : i₀ ∈ I) :
    ∑ k ∈ T i₀, (∑ i ∈ I, c i * v i k) = c i₀ := by
  rw [Finset.sum_comm, Finset.sum_eq_single i₀]
  · rw [← Finset.mul_sum, hv_sum i₀ hi₀, mul_one]
  · intro i hi hii₀
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [hv_not i hi k (Finset.disjoint_left.mp (hT_disj hii₀.symm) hk), mul_zero]
  · intro hnot; exact absurd hi₀ hnot

private structure BlockSplitData (𝕜 : Type*) [RCLike 𝕜] (θ : ℝ) (ℱ : Set (Finset ℕ+))
    [Fact (θ ≤ 1)] (φ : ℕ → ℕ+) (u : ℕ → 𝕜) (B_prev : ℕ+) (Sg : Finset ℕ)
    (wg : ℕ → ℝ) (boundVal ε₁ : ℝ) where
  d_g : ℕ
  Tq : Fin d_g → Finset ℕ
  vq : Fin d_g → ℕ → ℝ
  tq : Fin d_g → ℕ+
  hd_g : 1 ≤ d_g
  hTq_ne : ∀ r, (Tq r).Nonempty
  hTq_lt : ∀ {r₁ r₂ : Fin d_g}, r₁ < r₂ → ∀ k₁ ∈ Tq r₁, ∀ k₂ ∈ Tq r₂, k₁ < k₂
  hTq_not : ∀ r, ∀ k ∉ Tq r, vq r k = 0
  hTq_nn : ∀ r k, 0 ≤ vq r k
  hTq_sum : ∀ r, ∑ k ∈ Tq r, vq r k = 1
  hTq_norm : ∀ r, ‖linCombOfWeights (θ := θ) (ℱ := ℱ) φ u (Tq r) (vq r)‖ ≤ boundVal
  hTq_ge_B : ∀ r, ∀ k ∈ Tq r, (B_prev : ℕ) ≤ k
  hTq_max_eq : ∀ r (hne : (Tq r).Nonempty), φ ((Tq r).max' hne) = tq r
  htq_mono : StrictMono tq
  hSg_eq : Sg = Finset.univ.biUnion Tq
  hwgp_fac : ∀ r, ∀ k ∈ Tq r, wg k = (∑ k' ∈ Tq r, wg k') * vq r k
  hR_bnd : ∀ (b₀ : ℕ+) (R : Finset (Fin d_g)),
    b₀ ≤ B_prev → insert b₀ (R.image tq) ∈ ℱ → ∑ r ∈ R, ∑ k ∈ Tq r, wg k ≤ ε₁

private structure BlockGroup (𝕜 : Type*) [RCLike 𝕜] (θ : ℝ) (ℱ : Set (Finset ℕ+))
    [Fact (θ ≤ 1)] (φ : ℕ → ℕ+) (u : ℕ → 𝕜) (M : ℕ) (boundVal ε₁ : ℝ) (p : ℕ) where
  k_lo : ℕ
  k_end : ℕ
  B_prev : ℕ+
  b_hi : ℕ+
  Sg : Finset ℕ
  wg : ℕ → ℝ
  hSg_ne : Sg.Nonempty
  hSg_bnds : ∀ k ∈ Sg, M ≤ k ∧ k_lo ≤ k ∧ k ≤ k_end
  hwg_notMem : ∀ k ∉ Sg, wg k = 0
  hwg_nn : ∀ k, 0 ≤ wg k
  hwg_sum : ∑ k ∈ Sg, wg k = 1
  hwg_bhi : ∀ k ∈ Sg, φ k ≤ b_hi
  hnorm : ‖linCombOfWeights (θ := θ) (ℱ := ℱ) φ u Sg wg‖ ≤ boundVal
  split : 0 < p → BlockSplitData 𝕜 θ ℱ φ u B_prev Sg wg boundVal ε₁

private noncomputable def nextBlockGroup {𝕜 : Type*} [RCLike 𝕜]
    {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}} (hsys : IsNestedFundamentalSeqSystem sys)
    {α : Ordinal.{0}} (hα : α < ω₁) {θ : ℝ} [Fact (θ ≤ 1)]
    {φ : ℕ → ℕ+} (hφ : StrictMono φ) {u : ℕ → 𝕜} {M : ℕ} {boundVal ε₁ : ℝ}
    (hε₁_pos : 0 < ε₁)
    (ih : ∀ M₀ : ℕ, ∃ (S : Finset ℕ) (w : ℕ → ℝ),
      S.Nonempty ∧ (∀ k ∈ S, M₀ ≤ k) ∧ (∀ k ∉ S, w k = 0) ∧
      (∀ k, 0 ≤ w k) ∧ ∑ k ∈ S, w k = 1 ∧
      ‖linCombOfWeights (θ := θ) (ℱ := schreierFamily sys α) φ u S w‖ ≤ boundVal)
    (p : ℕ) (prev : BlockGroup 𝕜 θ (schreierFamily sys α) φ u M boundVal ε₁ p) :
    BlockGroup 𝕜 θ (schreierFamily sys α) φ u M boundVal ε₁ (p + 1) := by
  classical
  let ℱ := schreierFamily sys α
  let k_prev := prev.k_end
  let B_prev := prev.b_hi
  have hM_le_kprev : M ≤ k_prev := by
    obtain ⟨k₀, hk₀⟩ := prev.hSg_ne
    have hb := prev.hSg_bnds k₀ hk₀; exact le_trans hb.1 hb.2.2
  let BlkT := Σ' (S : Finset ℕ) (w : ℕ → ℝ),
    S.Nonempty ∧ (∀ k ∈ S, k_prev + 1 ≤ k ∧ (B_prev : ℕ) ≤ k) ∧
    (∀ k ∉ S, w k = 0) ∧ (∀ k, 0 ≤ w k) ∧ ∑ k ∈ S, w k = 1 ∧
    ‖linCombOfWeights (θ := θ) (ℱ := ℱ) φ u S w‖ ≤ boundVal
  let mkBlk : ℕ → BlkT := fun L_lo ↦ by
    have hb := ih (max (max (k_prev + 1) (B_prev : ℕ)) L_lo)
    let S_b := Classical.choose hb; have hSb := Classical.choose_spec hb
    let w_b := Classical.choose hSb; have hwb := Classical.choose_spec hSb
    exact ⟨S_b, w_b, hwb.1,
      fun k hk ↦ ⟨le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hwb.2.1 k hk),
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hwb.2.1 k hk)⟩,
      hwb.2.2.1, hwb.2.2.2.1, hwb.2.2.2.2.1, hwb.2.2.2.2.2⟩
  let blkSeq : ℕ → BlkT := Nat.rec (mkBlk 0) fun _ prevB ↦
    mkBlk (prevB.1.max' prevB.2.2.1 + 1)
  have hblk_lt_succ : ∀ r : ℕ, ∀ k₁ ∈ (blkSeq r).1, ∀ k₂ ∈ (blkSeq (r + 1)).1, k₁ < k₂ := by
    intro r k₁ hk₁ k₂ hk₂
    let L_prev := (blkSeq r).1.max' (blkSeq r).2.2.1 + 1
    have h2 := (Classical.choose_spec (Classical.choose_spec
      (ih (max (max (k_prev + 1) (B_prev : ℕ)) L_prev)))).2.1 k₂ hk₂
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_max' _ k₁ hk₁))
      (le_trans (le_max_right _ _) h2)
  let blkMax : ℕ → ℕ := fun r ↦ (blkSeq r).1.max' (blkSeq r).2.2.1
  have hblkMax_mono : StrictMono blkMax := strictMono_nat_of_lt_succ fun r ↦
    hblk_lt_succ r _ (Finset.max'_mem _ _) _ (Finset.max'_mem _ _)
  have hblk_lt : ∀ {r₁ r₂ : ℕ}, r₁ < r₂ →
      ∀ k₁ ∈ (blkSeq r₁).1, ∀ k₂ ∈ (blkSeq r₂).1, k₁ < k₂ := by
    intro r₁ r₂ hlt k₁ hk₁ k₂ hk₂
    have h1 : k₁ ≤ blkMax r₁ := Finset.le_max' _ k₁ hk₁
    cases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with
    | inl heq => subst heq; exact hblk_lt_succ r₁ k₁ hk₁ k₂ hk₂
    | inr hlt2 =>
      have hr2 : r₂ - 1 + 1 = r₂ := by omega
      have h4 : blkMax (r₂ - 1) < k₂ :=
        hblk_lt_succ (r₂ - 1) _ (Finset.max'_mem _ (blkSeq (r₂ - 1)).2.2.1) k₂ (by rwa [hr2])
      have h5 : blkMax (r₁ + 1) ≤ blkMax (r₂ - 1) :=
        hblkMax_mono.monotone (show r₁ + 1 ≤ r₂ - 1 by omega)
      have h6 : blkMax r₁ < blkMax (r₁ + 1) := hblkMax_mono (Nat.lt_succ_self r₁)
      omega
  let tq_seq : ℕ+ → ℕ+ := fun s ↦ φ (blkMax ((s : ℕ) - 1))
  have htq_seq_mono : StrictMono tq_seq := fun s₁ s₂ hs ↦
    hφ (hblkMax_mono (by have := s₁.pos; have : (s₁ : ℕ) < (s₂ : ℕ) := hs; omega))
  have happrox := exists_schreier_weighted_approx_on_seq hsys tq_seq htq_seq_mono hα
    B_prev hε₁_pos
  let T_w := Classical.choose happrox; have hTw := Classical.choose_spec happrox
  let v_w := Classical.choose hTw; have hvw := Classical.choose_spec hTw
  let d_g : ℕ := T_w.card
  have hd_g : 1 ≤ d_g := Finset.card_pos.mpr hvw.1
  let tq : Fin d_g ↪o ℕ+ := T_w.orderEmbOfFin rfl
  let idx : Fin d_g → ℕ+ := fun r ↦
    Classical.choose (hvw.2.1 (tq r) (Finset.orderEmbOfFin_mem T_w rfl r))
  have hidx_spec : ∀ r : Fin d_g, tq_seq (idx r) = tq r := fun r ↦
    Classical.choose_spec (hvw.2.1 (tq r) (Finset.orderEmbOfFin_mem T_w rfl r))
  have hidx_mono : StrictMono idx := fun r₁ r₂ hr ↦
    htq_seq_mono.lt_iff_lt.mp (by rw [hidx_spec, hidx_spec]; exact tq.strictMono hr)
  let Tq : Fin d_g → Finset ℕ := fun r ↦ (blkSeq ((idx r : ℕ) - 1)).1
  let vq : Fin d_g → (ℕ → ℝ) := fun r ↦ (blkSeq ((idx r : ℕ) - 1)).2.1
  have hTq_ne : ∀ r : Fin d_g, (Tq r).Nonempty := fun r ↦ (blkSeq ((idx r : ℕ) - 1)).2.2.1
  have hTq_lt : ∀ {r₁ r₂ : Fin d_g}, r₁ < r₂ → ∀ k₁ ∈ Tq r₁, ∀ k₂ ∈ Tq r₂, k₁ < k₂ :=
    fun {r₁ r₂} hlt ↦ hblk_lt <| by
      have h1 := (idx r₁).pos; have h2 : (idx r₁ : ℕ) < (idx r₂ : ℕ) := hidx_mono hlt; omega
  have hTq_disj : ∀ {r₁ r₂ : Fin d_g}, r₁ ≠ r₂ → Disjoint (Tq r₁) (Tq r₂) :=
    disjoint_of_lt hTq_lt
  let Sg : Finset ℕ := Finset.univ.biUnion Tq
  let wg : ℕ → ℝ := fun k ↦ ∑ r : Fin d_g, v_w (tq r) * vq r k
  have hSg_ne : Sg.Nonempty := by
    obtain ⟨k₀_sg, hk₀_sg⟩ := hTq_ne ⟨0, hd_g⟩
    exact ⟨k₀_sg, Finset.mem_biUnion.mpr ⟨⟨0, hd_g⟩, Finset.mem_univ _, hk₀_sg⟩⟩
  let k_end : ℕ := Sg.max' hSg_ne
  have hvw_fin_sum : ∑ r : Fin d_g, v_w (tq r) = 1 := by
    have himg : Finset.univ.image tq = T_w := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ Finset.orderEmbOfFin_mem T_w rfl r,
        fun hx ↦ by
          have hx' : x ∈ Set.range tq := by rw [Finset.range_orderEmbOfFin]; exact hx
          exact hx'⟩
    rw [← Finset.sum_image (fun _ _ _ _ h ↦ tq.injective h), himg]; exact hvw.2.2.2.2.2.1
  obtain ⟨hwg_notMem, hwg_sum⟩ := biUnion_convex_props Finset.univ Tq
    (fun r ↦ v_w (tq r)) vq hTq_disj
    (fun r _ ↦ (blkSeq ((idx r : ℕ) - 1)).2.2.2.2.1)
    (fun r _ ↦ (blkSeq ((idx r : ℕ) - 1)).2.2.2.2.2.2.1) hvw_fin_sum
  have hwg_nonneg : ∀ k, 0 ≤ wg k := fun k ↦
    Finset.sum_nonneg fun r _ ↦
      mul_nonneg (hvw.2.2.2.2.1 _) ((blkSeq ((idx r : ℕ) - 1)).2.2.2.2.2.1 k)
  have hwg_norm : ‖linCombOfWeights (θ := θ) (ℱ := ℱ) φ u Sg wg‖ ≤ boundVal := by
    rw [linCombOfWeights_biUnion φ u Finset.univ Tq (fun r ↦ v_w (tq r)) vq hTq_disj
      (fun r _ ↦ (blkSeq ((idx r : ℕ) - 1)).2.2.2.2.1)]
    calc
      ‖∑ r : Fin d_g, ((v_w (tq r) : ℝ) : 𝕜) •
          linCombOfWeights (θ := θ) (ℱ := ℱ) φ u (Tq r) (vq r)‖
        ≤ ∑ r : Fin d_g, ‖((v_w (tq r) : ℝ) : 𝕜) •
            linCombOfWeights (θ := θ) (ℱ := ℱ) φ u (Tq r) (vq r)‖ := norm_sum_le _ _
      _ ≤ ∑ r : Fin d_g, v_w (tq r) * boundVal := Finset.sum_le_sum fun r _ ↦ by
          rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hvw.2.2.2.2.1 _)]
          exact mul_le_mul_of_nonneg_left ((blkSeq ((idx r : ℕ) - 1)).2.2.2.2.2.2.2)
            (hvw.2.2.2.2.1 _)
      _ = boundVal := by rw [← Finset.sum_mul, hvw_fin_sum, one_mul]
  have hR_sum : ∀ r : Fin d_g, ∑ k ∈ Tq r, wg k = v_w (tq r) := fun r ↦
    biUnion_weighted_restrict_eq Finset.univ Tq (fun r' ↦ v_w (tq r')) vq hTq_disj
      (fun r' _ ↦ (blkSeq ((idx r' : ℕ) - 1)).2.2.2.2.1)
      (fun r' _ ↦ (blkSeq ((idx r' : ℕ) - 1)).2.2.2.2.2.2.1) r (Finset.mem_univ r)
  exact
    { k_lo := k_prev + 1
      k_end := k_end
      B_prev := B_prev
      b_hi := φ k_end
      Sg := Sg
      wg := wg
      hSg_ne := hSg_ne
      hSg_bnds := fun k hk ↦ by
        rcases Finset.mem_biUnion.mp hk with ⟨r, _, hkr⟩
        have h1 : k_prev + 1 ≤ k := ((blkSeq ((idx r : ℕ) - 1)).2.2.2.1 k hkr).1
        exact ⟨by omega, h1, Finset.le_max' Sg k hk⟩
      hwg_notMem := hwg_notMem
      hwg_nn := hwg_nonneg
      hwg_sum := hwg_sum
      hwg_bhi := fun k hk ↦ hφ.monotone (Finset.le_max' Sg k hk)
      hnorm := hwg_norm
      split := fun _ ↦
        { d_g := d_g
          Tq := Tq
          vq := vq
          tq := tq
          hd_g := hd_g
          hTq_ne := hTq_ne
          hTq_lt := hTq_lt
          hTq_not := fun r k hk ↦ (blkSeq ((idx r : ℕ) - 1)).2.2.2.2.1 k hk
          hTq_nn := fun r k ↦ (blkSeq ((idx r : ℕ) - 1)).2.2.2.2.2.1 k
          hTq_sum := fun r ↦ (blkSeq ((idx r : ℕ) - 1)).2.2.2.2.2.2.1
          hTq_norm := fun r ↦ (blkSeq ((idx r : ℕ) - 1)).2.2.2.2.2.2.2
          hTq_ge_B := fun r k hk ↦ ((blkSeq ((idx r : ℕ) - 1)).2.2.2.1 k hk).2
          hTq_max_eq := fun r _ ↦ hidx_spec r
          htq_mono := tq.strictMono
          hSg_eq := rfl
          hwgp_fac := fun r k hk ↦ by
            rw [hR_sum r]; dsimp only [wg]; rw [Finset.sum_eq_single r]
            · intro r' _ hr'r
              have hkTq : k ∉ Tq r' := Finset.disjoint_left.mp (hTq_disj hr'r.symm) hk
              dsimp only [vq]
              rw [(blkSeq ((idx r' : ℕ) - 1)).2.2.2.2.1 k hkTq, mul_zero]
            · intro hrnot; exact absurd (Finset.mem_univ r) hrnot
          hR_bnd := fun b₀ R hb₀ hR ↦ by
            rw [Finset.sum_congr rfl (fun r _ ↦ hR_sum r)]
            rw [(Finset.sum_image (fun _ _ _ _ h ↦ tq.injective h)).symm]
            exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert b₀ _)
              fun x _ _ ↦ hvw.2.2.2.2.1 x)
              (hvw.2.2.2.2.2.2 (insert b₀ (R.image tq)) hR
                ⟨b₀, Finset.mem_insert_self b₀ _, hb₀⟩) } }

private lemma group_admissible_bound_gt {𝕜 : Type*} [RCLike 𝕜]
    {ℱ : Set (Finset ℕ+)} (hreg : IsRegular ℱ) {θ : ℝ} [Fact (0 < θ)] [Fact (θ ≤ 1)]
    {φ : ℕ → ℕ+} (hφ : StrictMono φ) (u : ℕ → 𝕜) {M : ℕ} {boundVal ε₁ : ℝ}
    (hbound_nn : 0 ≤ boundVal) (hε₁_pos : 0 < ε₁)
    {d : ℕ} {E : Fin d → Finset ℕ+} (hE : IsBlockAdmissible ℱ E)
    (hE_ne : ∀ i : Fin d, (E i).Nonempty)
    (hE_lt : ∀ {i₁ i₂ : Fin d}, i₁ < i₂ → FinsetLt (E i₁) (E i₂))
    (hbm_mem : blockMinima E hE_ne ∈ ℱ)
    {p : ℕ} (hp : 0 < p) (gp : BlockGroup 𝕜 θ ℱ φ u M boundVal ε₁ p)
    {i₀ : Fin d} {x₀ : ℕ+} (hx₀_Ei₀ : x₀ ∈ E i₀) (hx₀_le_Bprev : x₀ ≤ gp.B_prev) :
    θ * ∑ i : Fin d, ‖Space.restrictOp 𝕜 θ ℱ (E i)
      (linCombOfWeights (θ := θ) (ℱ := ℱ) φ u gp.Sg gp.wg)‖ ≤
      (θ + ε₁) * boundVal := by
  have hθ0 : 0 < θ := Fact.out
  let sp := gp.split hp
  have hTq_disj : ∀ {r₁ r₂ : Fin sp.d_g}, r₁ ≠ r₂ → Disjoint (sp.Tq r₁) (sp.Tq r₂) :=
    disjoint_of_lt sp.hTq_lt
  let yg := linCombOfWeights (θ := θ) (ℱ := ℱ) φ u gp.Sg gp.wg
  let vw : Fin sp.d_g → ℝ := fun r ↦ ∑ k ∈ sp.Tq r, gp.wg k
  let zq : Fin sp.d_g → Space 𝕜 θ ℱ := fun r ↦
    linCombOfWeights (θ := θ) (ℱ := ℱ) φ u (sp.Tq r) (sp.vq r)
  have hvw_nn : ∀ r : Fin sp.d_g, 0 ≤ vw r := fun r ↦
    Finset.sum_nonneg fun k _ ↦ gp.hwg_nn k
  have hvw_sum : ∑ r : Fin sp.d_g, vw r = 1 := by
    dsimp only [vw]
    rw [← Finset.sum_biUnion (fun _ _ _ _ hne ↦ hTq_disj hne), ← sp.hSg_eq]
    exact gp.hwg_sum
  have hygp_decomp : yg = ∑ r : Fin sp.d_g, ((vw r : ℝ) : 𝕜) • zq r := by
    dsimp only [yg, zq, linCombOfWeights]
    conv_lhs => rw [sp.hSg_eq]
    rw [Finset.sum_biUnion (fun _ _ _ _ hne ↦ hTq_disj hne)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [sp.hwgp_fac r k hk, RCLike.ofReal_mul, mul_assoc, mul_smul]
  let Iq : Fin sp.d_g → Finset ℕ+ := fun r ↦
    Finset.Icc (φ ((sp.Tq r).min' (sp.hTq_ne r))) (φ ((sp.Tq r).max' (sp.hTq_ne r)))
  have hzq_zero_outside : ∀ r (i : Fin d),
      Disjoint (E i) (Iq r) → Space.restrictOp 𝕜 θ ℱ (E i) (zq r) = 0 := fun r i hdisj ↦
    restrictOp_linCombOfWeights_eq_zero hφ u (sp.Tq r) (sp.hTq_ne r) (sp.vq r) (E i) hdisj
  let Q_split : Finset (Fin sp.d_g) := Finset.univ.filter fun r ↦
    ∃ i₁ i₂ : Fin d, i₁ < i₂ ∧ (E i₁ ∩ Iq r).Nonempty ∧ (E i₂ ∩ Iq r).Nonempty
  have hQ_sum_le : ∑ r ∈ Q_split, vw r ≤ ε₁ := by
    by_cases hQ_empty : Q_split = ∅
    · rw [hQ_empty, Finset.sum_empty]; exact le_of_lt hε₁_pos
    · have hwitness : ∀ r ∈ Q_split, ∃ i₂ : Fin d, (E i₂).min' (hE_ne i₂) ∈ Iq r := by
        intro r hr
        rcases (Finset.mem_filter.mp hr).2 with ⟨i₁, i₂, hi₁₂, ⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
        rcases Finset.mem_inter.mp hy₁ with ⟨hy₁E, hy₁I⟩
        rcases Finset.mem_inter.mp hy₂ with ⟨hy₂E, hy₂I⟩
        let g_r := (E i₂).min' (hE_ne i₂)
        have hy₁_lt_g : y₁ < g_r :=
          (finsetLt_iff.mp (hE_lt hi₁₂)) y₁ hy₁E g_r (Finset.min'_mem _ _)
        refine ⟨i₂, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
        · exact le_trans (Finset.mem_Icc.mp hy₁I).1 (le_of_lt hy₁_lt_g)
        · exact le_trans (Finset.min'_le _ y₂ hy₂E) (Finset.mem_Icc.mp hy₂I).2
      let g_fun : Fin sp.d_g → ℕ+ := fun r ↦
        if hr : r ∈ Q_split then (E (Classical.choose (hwitness r hr))).min' (hE_ne _) else 1
      have hg_in_Iq : ∀ r ∈ Q_split, g_fun r ∈ Iq r := fun r hr ↦ by
        dsimp only [g_fun]; rw [dite_eq_left hr]; exact Classical.choose_spec (hwitness r hr)
      have hg_le_tq : ∀ r ∈ Q_split, g_fun r ≤ sp.tq r := fun r hr ↦ by
        rw [← sp.hTq_max_eq r (sp.hTq_ne r)]
        exact (Finset.mem_Icc.mp (hg_in_Iq r hr)).2
      let b₀ : ℕ+ := (E i₀).min' (hE_ne i₀)
      have hb₀_le_Bprev : b₀ ≤ gp.B_prev :=
        le_trans (Finset.min'_le _ x₀ hx₀_Ei₀) hx₀_le_Bprev
      have hg_gt_b₀ : ∀ r ∈ Q_split, b₀ < g_fun r := fun r hr ↦ by
        have hφ_ge : ∀ m : ℕ, m + 1 ≤ (φ m : ℕ) := fun m ↦ by
          induction m with
          | zero => exact (φ 0).pos
          | succ m ihm =>
            have hlt : (φ m : ℕ) < (φ (m + 1) : ℕ) := hφ (Nat.lt_succ_self m)
            omega
        have h1 : (gp.B_prev : ℕ) ≤ (sp.Tq r).min' (sp.hTq_ne r) :=
          sp.hTq_ge_B r _ (Finset.min'_mem _ (sp.hTq_ne r))
        have h2 : (gp.B_prev : ℕ) < (φ ((sp.Tq r).min' (sp.hTq_ne r)) : ℕ) :=
          lt_of_le_of_lt h1 (lt_of_lt_of_le (Nat.lt_succ_self _) (hφ_ge _))
        exact lt_of_le_of_lt hb₀_le_Bprev
          (lt_of_lt_of_le (Subtype.mk_lt_mk.mpr h2) (Finset.mem_Icc.mp (hg_in_Iq r hr)).1)
      have hg_mono : StrictMonoOn g_fun (Q_split : Set (Fin sp.d_g)) := by
        intro r₁ hr₁ r₂ hr₂ hr₁₂
        have hlt_idx := sp.hTq_lt hr₁₂ _ (Finset.max'_mem _ (sp.hTq_ne r₁)) _
          (Finset.min'_mem _ (sp.hTq_ne r₂))
        exact lt_of_le_of_lt (Finset.mem_Icc.mp (hg_in_Iq r₁ hr₁)).2
          (lt_of_lt_of_le (hφ hlt_idx) (Finset.mem_Icc.mp (hg_in_Iq r₂ hr₂)).1)
      have hF_lo_mem : insert b₀ (Q_split.image g_fun) ∈ ℱ := by
        refine isHereditary_iff.mp hreg.hereditary hbm_mem fun y hy ↦ ?_
        rcases Finset.mem_insert.mp hy with rfl | hyimg
        · exact mem_blockMinima_iff.mpr ⟨i₀, rfl⟩
        · rcases Finset.mem_image.mp hyimg with ⟨r, hr, rfl⟩
          dsimp only [g_fun]; rw [dite_eq_left hr]
          exact mem_blockMinima_iff.mpr ⟨_, rfl⟩
      let eQ : Fin Q_split.card ↪o Fin sp.d_g := Q_split.orderEmbOfFin rfl
      let f_lo : Fin (Q_split.card + 1) → ℕ+ := Fin.cases b₀ fun i ↦ g_fun (eQ i)
      let f_hi : Fin (Q_split.card + 1) → ℕ+ := Fin.cases b₀ fun i ↦ sp.tq (eQ i)
      have hf_lo_mono : StrictMono f_lo := fun a b hab ↦ by
        revert hab
        refine Fin.cases ?_ (fun i ↦ ?_) a
        · refine Fin.cases (fun h ↦ (lt_irrefl _ h).elim) (fun j _ ↦ ?_) b
          exact hg_gt_b₀ _ (Finset.orderEmbOfFin_mem Q_split rfl j)
        · refine Fin.cases (fun h ↦ (Nat.not_lt_zero _ h).elim) (fun j hij ↦ ?_) b
          exact hg_mono (Finset.orderEmbOfFin_mem Q_split rfl i)
            (Finset.orderEmbOfFin_mem Q_split rfl j)
            (eQ.strictMono (Fin.succ_lt_succ_iff.mp hij))
      have hf_hi_mono : StrictMono f_hi := fun a b hab ↦ by
        revert hab
        refine Fin.cases ?_ (fun i ↦ ?_) a
        · refine Fin.cases (fun h ↦ (lt_irrefl _ h).elim) (fun j _ ↦ ?_) b
          have hj := Finset.orderEmbOfFin_mem Q_split rfl j
          exact lt_of_lt_of_le (hg_gt_b₀ _ hj) (hg_le_tq _ hj)
        · refine Fin.cases (fun h ↦ (Nat.not_lt_zero _ h).elim) (fun j hij ↦ ?_) b
          exact sp.htq_mono (eQ.strictMono (Fin.succ_lt_succ_iff.mp hij))
      have hf_le : ∀ j, f_lo j ≤ f_hi j := fun j ↦ Fin.cases le_rfl
        (fun i ↦ hg_le_tq _ (Finset.orderEmbOfFin_mem Q_split rfl i)) j
      have himg_lo : Finset.univ.image f_lo = insert b₀ (Q_split.image g_fun) := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨j, rfl⟩
          exact Fin.cases (Or.inl rfl)
            (fun i ↦ Or.inr ⟨eQ i, Finset.orderEmbOfFin_mem Q_split rfl i, rfl⟩) j
        · rintro (rfl | ⟨r, hr, rfl⟩)
          · exact ⟨0, rfl⟩
          · have hr_range : r ∈ Set.range eQ := by rw [Finset.range_orderEmbOfFin]; exact hr
            rcases hr_range with ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩
      have himg_hi : Finset.univ.image f_hi = insert b₀ (Q_split.image sp.tq) := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨j, rfl⟩
          exact Fin.cases (Or.inl rfl)
            (fun i ↦ Or.inr ⟨eQ i, Finset.orderEmbOfFin_mem Q_split rfl i, rfl⟩) j
        · rintro (rfl | ⟨r, hr, rfl⟩)
          · exact ⟨0, rfl⟩
          · have hr_range : r ∈ Set.range eQ := by rw [Finset.range_orderEmbOfFin]; exact hr
            rcases hr_range with ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩
      have hF_tq_mem : insert b₀ (Q_split.image sp.tq) ∈ ℱ := by
        rw [← himg_hi]
        exact hreg.spreading.image_of_strictMono hf_lo_mono hf_hi_mono hf_le (himg_lo ▸ hF_lo_mem)
      exact sp.hR_bnd b₀ Q_split hb₀_le_Bprev hF_tq_mem
  have hzq_split_le : ∀ r ∈ Q_split,
      θ * ∑ i : Fin d, ‖Space.restrictOp 𝕜 θ ℱ (E i) (zq r)‖ ≤ boundVal := fun r _ ↦
    le_trans (Space.norm_ge_theta_sum_restrict 𝕜 θ ℱ hE (zq r)) (sp.hTq_norm r)
  have hzq_nosplit_le : ∀ r ∈ Finset.univ \ Q_split,
      θ * ∑ i : Fin d, ‖Space.restrictOp 𝕜 θ ℱ (E i) (zq r)‖ ≤ θ * boundVal := by
    intro r hr
    have hnotQ : r ∉ Q_split := (Finset.mem_sdiff.mp hr).2
    by_cases hex_i : ∃ i : Fin d, (E i ∩ Iq r).Nonempty
    · obtain ⟨i₁, hi₁⟩ := hex_i
      have hsum_single : ∑ i : Fin d, ‖Space.restrictOp 𝕜 θ ℱ (E i) (zq r)‖ =
          ‖Space.restrictOp 𝕜 θ ℱ (E i₁) (zq r)‖ := by
        rw [Finset.sum_eq_single i₁]
        · intro i _ hne_i
          rw [hzq_zero_outside r i <| by
            rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
            intro hi
            rcases lt_or_gt_of_ne hne_i with hlt | hgt
            · exact hnotQ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, i, i₁, hlt, hi, hi₁⟩)
            · exact hnotQ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, i₁, i, hgt, hi₁, hi⟩),
            norm_zero]
        · intro hi₁not; exact absurd (Finset.mem_univ i₁) hi₁not
      rw [hsum_single]
      exact mul_le_mul_of_nonneg_left
        (le_trans (Space.norm_restrictOp_le 𝕜 θ ℱ (E i₁) (zq r)) (sp.hTq_norm r)) (le_of_lt hθ0)
    · push Not at hex_i
      have h0 : ∀ i : Fin d, Space.restrictOp 𝕜 θ ℱ (E i) (zq r) = 0 := fun i ↦
        hzq_zero_outside r i (Finset.disjoint_iff_inter_eq_empty.mpr (hex_i i))
      simp only [h0, norm_zero, Finset.sum_const_zero, mul_zero]
      positivity
  have hygp_split_sum :
      θ * ∑ i : Fin d, ‖Space.restrictOp 𝕜 θ ℱ (E i) yg‖ ≤
        ∑ r : Fin sp.d_g, vw r * (θ * ∑ i : Fin d, ‖Space.restrictOp 𝕜 θ ℱ (E i) (zq r)‖) := by
    calc
      θ * ∑ i : Fin d, ‖Space.restrictOp 𝕜 θ ℱ (E i) yg‖
        = θ * ∑ i : Fin d, ‖∑ r : Fin sp.d_g,
            ((vw r : ℝ) : 𝕜) • Space.restrictOp 𝕜 θ ℱ (E i) (zq r)‖ := by
            simp_rw [hygp_decomp, map_sum, map_smul]
      _ ≤ θ * ∑ i : Fin d, ∑ r : Fin sp.d_g,
            vw r * ‖Space.restrictOp 𝕜 θ ℱ (E i) (zq r)‖ := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (le_of_lt hθ0)
            exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun r _ ↦ by
              rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hvw_nn r)])
      _ = ∑ r : Fin sp.d_g, vw r * (θ * ∑ i : Fin d, ‖Space.restrictOp 𝕜 θ ℱ (E i) (zq r)‖) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hrest_le1 : ∑ r ∈ Finset.univ \ Q_split, vw r ≤ 1 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun r _ _ ↦ hvw_nn r)
      (le_of_eq hvw_sum)
  calc
    θ * ∑ i : Fin d, ‖Space.restrictOp 𝕜 θ ℱ (E i) yg‖
      ≤ ∑ r : Fin sp.d_g, vw r * (θ * ∑ i : Fin d, ‖Space.restrictOp 𝕜 θ ℱ (E i) (zq r)‖) :=
        hygp_split_sum
    _ = ∑ r ∈ Q_split, vw r * (θ * ∑ i : Fin d, ‖Space.restrictOp 𝕜 θ ℱ (E i) (zq r)‖) +
          ∑ r ∈ Finset.univ \ Q_split,
            vw r * (θ * ∑ i : Fin d, ‖Space.restrictOp 𝕜 θ ℱ (E i) (zq r)‖) :=
        (Finset.sum_sdiff (Finset.subset_univ Q_split)).symm.trans (add_comm _ _)
    _ ≤ (∑ r ∈ Q_split, vw r) * boundVal +
          (∑ r ∈ Finset.univ \ Q_split, vw r) * (θ * boundVal) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact add_le_add
          (Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (hzq_split_le r hr) (hvw_nn r))
          (Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (hzq_nosplit_le r hr) (hvw_nn r))
    _ ≤ ε₁ * boundVal + 1 * (θ * boundVal) :=
        add_le_add (mul_le_mul_of_nonneg_right hQ_sum_le hbound_nn)
          (mul_le_mul_of_nonneg_right hrest_le1 (mul_nonneg (le_of_lt hθ0) hbound_nn))
    _ = (θ + ε₁) * boundVal := by ring

private lemma exists_convex_comb_norm_le {𝕜 : Type*} [RCLike 𝕜]
    {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}} (hsys : IsNestedFundamentalSeqSystem sys)
    {α : Ordinal.{0}} (hα : α < ω₁) {θ : ℝ} [Fact (0 < θ)] [Fact (θ ≤ 1)] (hθ1 : θ < 1)
    {φ : ℕ → ℕ+} (hφ : StrictMono φ) {u : ℕ → 𝕜} (hu : ∀ k, ‖u k‖ = 1) :
    ∀ (m M : ℕ), ∃ (S : Finset ℕ) (w : ℕ → ℝ),
      S.Nonempty ∧ (∀ k ∈ S, M ≤ k) ∧ (∀ k ∉ S, w k = 0) ∧
      (∀ k, 0 ≤ w k) ∧ ∑ k ∈ S, w k = 1 ∧
      ‖linCombOfWeights (θ := θ) (ℱ := schreierFamily sys α) φ u S w‖ ≤
        ((1 + θ) / 2) ^ m := by
  have hθ0 : 0 < θ := Fact.out
  have hfs := hsys.isFundamentalSeqSystem
  let ℱ := schreierFamily sys α
  have hreg := isRegular_schreierFamily hfs hα
  set ε₁ : ℝ := (1 - θ) / 6
  set ρ : ℝ := (1 + θ) / 2
  have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; linarith
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hε₁_le_ρ : ε₁ ≤ ρ := by dsimp [ε₁, ρ]; linarith
  have hθ_eps_le_ρ : θ + 2 * ε₁ ≤ ρ := by dsimp [ε₁, ρ]; linarith
  intro m
  induction m with
  | zero =>
    intro M; classical
    refine ⟨{M}, Pi.single M 1, Finset.singleton_nonempty M,
      fun k hk ↦ by rw [Finset.mem_singleton.mp hk],
      fun k hk ↦ Pi.single_eq_of_ne (Finset.mem_singleton.not.mp hk) _,
      fun k ↦ by by_cases hkm : k = M <;> simp [hkm, Pi.single_eq_of_ne], by simp, ?_⟩
    simp only [pow_zero, linCombOfWeights, Finset.sum_singleton, Pi.single_eq_same,
      algebraMap.coe_one, one_mul, norm_smul, hu, Space.norm_basisVec, mul_one, le_rfl]
  | succ m ih =>
    intro M
    classical
    let N : ℕ := max 1 (Nat.ceil (1 / ε₁))
    have hN1 : 1 ≤ N := le_max_left 1 _
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hinvN : 1 / (N : ℝ) ≤ ε₁ := by
      have hceil : 1 / ε₁ ≤ (N : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _))
      rw [div_le_iff₀ hN_pos]; rw [div_le_iff₀ hε₁_pos] at hceil; linarith
    have h0 := ih M
    let S₀ := Classical.choose h0; have hS₀ := Classical.choose_spec h0
    let w₀ := Classical.choose hS₀; have hw₀ := Classical.choose_spec hS₀
    let k_end₀ := S₀.max' hw₀.1
    let grp0 : BlockGroup 𝕜 θ ℱ φ u M (ρ ^ m) ε₁ 0 :=
      { k_lo := M
        k_end := k_end₀
        B_prev := 1
        b_hi := φ k_end₀
        Sg := S₀
        wg := w₀
        hSg_ne := hw₀.1
        hSg_bnds := fun k hk ↦ ⟨hw₀.2.1 k hk, hw₀.2.1 k hk, Finset.le_max' S₀ k hk⟩
        hwg_notMem := hw₀.2.2.1
        hwg_nn := hw₀.2.2.2.1
        hwg_sum := hw₀.2.2.2.2.1
        hwg_bhi := fun k hk ↦ hφ.monotone (Finset.le_max' S₀ k hk)
        hnorm := hw₀.2.2.2.2.2
        split := fun hp ↦ (Nat.not_lt_zero 0 hp).elim }
    let grp : ∀ p : ℕ, BlockGroup 𝕜 θ ℱ φ u M (ρ ^ m) ε₁ p :=
      Nat.rec grp0 fun p prev ↦ nextBlockGroup hsys hα hφ hε₁_pos ih p prev
    have hSgp_lt_succ : ∀ p, ∀ k₁ ∈ (grp p).Sg, ∀ k₂ ∈ (grp (p + 1)).Sg, k₁ < k₂ :=
      fun p k₁ hk₁ k₂ hk₂ ↦ by
        have h1 : k₁ ≤ (grp p).k_end := ((grp p).hSg_bnds k₁ hk₁).2.2
        have h2 : (grp (p + 1)).k_lo ≤ k₂ := ((grp (p + 1)).hSg_bnds k₂ hk₂).2.1
        have h3 : (grp (p + 1)).k_lo = (grp p).k_end + 1 := rfl
        omega
    let SgpMax : ℕ → ℕ := fun p ↦ (grp p).Sg.max' (grp p).hSg_ne
    have hSgpMax_mono : StrictMono SgpMax := strictMono_nat_of_lt_succ fun p ↦
      hSgp_lt_succ p _ (Finset.max'_mem _ _) _ (Finset.max'_mem _ _)
    have hSgp_lt : ∀ {p₁ p₂ : ℕ}, p₁ < p₂ →
        ∀ k₁ ∈ (grp p₁).Sg, ∀ k₂ ∈ (grp p₂).Sg, k₁ < k₂ := by
      intro p₁ p₂ hlt k₁ hk₁ k₂ hk₂
      have h1 : k₁ ≤ SgpMax p₁ := Finset.le_max' _ k₁ hk₁
      cases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with
      | inl heq => subst heq; exact hSgp_lt_succ p₁ k₁ hk₁ k₂ hk₂
      | inr hlt2 =>
        have hk₂' : k₂ ∈ (grp (p₂ - 1 + 1)).Sg := by
          have hp2 : p₂ - 1 + 1 = p₂ := by omega
          rwa [hp2]
        have h3 : SgpMax (p₂ - 1) < k₂ :=
          hSgp_lt_succ (p₂ - 1) _ (Finset.max'_mem _ (grp (p₂ - 1)).hSg_ne) k₂ hk₂'
        have h2 : SgpMax p₁ ≤ SgpMax (p₂ - 1) :=
          hSgpMax_mono.monotone (show p₁ ≤ p₂ - 1 by omega)
        omega
    have hSgp_disj : ∀ {p₁ p₂ : ℕ}, p₁ ≠ p₂ → Disjoint (grp p₁).Sg (grp p₂).Sg :=
      disjoint_of_lt hSgp_lt
    have hbhi_mono : Monotone (fun p ↦ (grp p).b_hi) := monotone_nat_of_le_succ fun p ↦ by
      have hbhi_eq : ∀ q : ℕ, (grp q).b_hi = φ (SgpMax q) := fun q ↦ by cases q <;> rfl
      rw [hbhi_eq p, hbhi_eq (p + 1)]
      exact hφ.monotone (le_of_lt (hSgpMax_mono (Nat.lt_succ_self p)))
    let S : Finset ℕ := (Finset.range N).biUnion fun p ↦ (grp p).Sg
    let w : ℕ → ℝ := fun k ↦ ∑ p ∈ Finset.range N, (1 / (N : ℝ)) * (grp p).wg k
    have hcN_sum : ∑ _p ∈ Finset.range N, (1 / (N : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [ne_of_gt hN_pos]
    obtain ⟨hw_notMem, hw_sum⟩ := biUnion_convex_props (Finset.range N) (fun p ↦ (grp p).Sg)
      (fun _ ↦ 1 / (N : ℝ)) (fun p ↦ (grp p).wg) hSgp_disj (fun p _ ↦ (grp p).hwg_notMem)
      (fun p _ ↦ (grp p).hwg_sum) hcN_sum
    obtain ⟨k₀_init, hk₀_init⟩ := (grp 0).hSg_ne
    have hw_nonneg : ∀ k, 0 ≤ w k := fun k ↦
      Finset.sum_nonneg fun p _ ↦ mul_nonneg (by positivity) ((grp p).hwg_nn k)
    refine ⟨S, w, ⟨k₀_init, Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega), hk₀_init⟩⟩,
      fun k hk ↦ by
        rcases Finset.mem_biUnion.mp hk with ⟨p, _, hkp⟩; exact ((grp p).hSg_bnds k hkp).1,
      hw_notMem, hw_nonneg, hw_sum, ?_⟩
    · let y : Space 𝕜 θ ℱ := linCombOfWeights (θ := θ) (ℱ := ℱ) φ u S w
      let yg : ℕ → Space 𝕜 θ ℱ := fun p ↦
        linCombOfWeights (θ := θ) (ℱ := ℱ) φ u (grp p).Sg (grp p).wg
      have hy_decomp : y = ((1 / (N : ℝ) : ℝ) : 𝕜) • ∑ p ∈ Finset.range N, yg p := by
        rw [Finset.smul_sum]
        exact linCombOfWeights_biUnion φ u (Finset.range N) (fun p ↦ (grp p).Sg)
          (fun _ ↦ 1 / (N : ℝ)) (fun p ↦ (grp p).wg) hSgp_disj (fun p _ ↦ (grp p).hwg_notMem)
      have hcoord_le : ∀ n : ℕ+, ‖y n‖ ≤ ρ ^ (m + 1) := by
        intro n
        refine le_trans (norm_linCombOfWeights_coord_le hφ hu S hw_nonneg n) ?_
        by_cases hex : ∃ k ∈ S, φ k = n
        · rw [dite_eq_left hex]
          let k₀ := Classical.choose hex
          rcases Classical.choose_spec hex with ⟨hk₀S, _⟩
          rcases Finset.mem_biUnion.mp hk₀S with ⟨p₀, hp₀N, hk₀Sp₀⟩
          have hwgp_le : (grp p₀).wg k₀ ≤ ρ ^ m := by
            have hc := Space.coord_norm_le_norm (yg p₀) (φ k₀)
            have happly : yg p₀ (φ k₀) = ((grp p₀).wg k₀ : 𝕜) * u k₀ := by
              rw [linCombOfWeights_apply hφ]
              have hex' : ∃ k ∈ (grp p₀).Sg, φ k = φ k₀ := ⟨k₀, hk₀Sp₀, rfl⟩
              rw [dite_eq_left hex', hφ.injective (Classical.choose_spec hex').2]
            rw [happly, norm_mul, RCLike.norm_ofReal, abs_of_nonneg ((grp p₀).hwg_nn k₀),
              hu k₀, mul_one] at hc
            exact le_trans hc (grp p₀).hnorm
          have hsum_wgp : ∑ p ∈ Finset.range N, (grp p).wg k₀ = (grp p₀).wg k₀ := by
            rw [Finset.sum_eq_single p₀]
            · intro p' _ hp'p₀
              exact (grp p').hwg_notMem k₀ fun h ↦
                Finset.disjoint_left.mp (hSgp_disj hp'p₀) h hk₀Sp₀
            · intro hp₀not; exact absurd hp₀N hp₀not
          calc
            w k₀ = (1 / (N : ℝ)) * (grp p₀).wg k₀ := by
              dsimp only [w]; rw [← Finset.mul_sum, hsum_wgp]
            _ ≤ ε₁ * ρ ^ m := mul_le_mul hinvN hwgp_le ((grp p₀).hwg_nn k₀) (by positivity)
            _ ≤ ρ ^ (m + 1) := by
              rw [pow_succ' ρ m]; exact mul_le_mul_of_nonneg_right hε₁_le_ρ (by positivity)
        · rw [dite_eq_right hex]; positivity
      rw [Space.norm_eq_max_sup]
      refine max_le (by have : Nonempty ℕ+ := ⟨1⟩; exact ciSup_le hcoord_le) ?_
      refine ciSup_le fun d ↦ ciSup_admissible_le (by positivity) fun E hE ↦ ?_
      by_cases hd0 : d = 0
      · subst hd0
        simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
        positivity
      · have hE_ne : ∀ i : Fin d, (E i).Nonempty := (isBlockAdmissible_iff.mp hE).2.1
        have hE_lt : ∀ {i₁ i₂ : Fin d}, i₁ < i₂ → FinsetLt (E i₁) (E i₂) :=
          fun h ↦ (isBlockAdmissible_iff.mp hE).2.2.1 h
        have hbm_mem : blockMinima E hE_ne ∈ ℱ := (isBlockAdmissible_iff.mp hE).2.2.2.2
        let Ip : ℕ → Finset ℕ+ := fun p ↦
          Finset.Icc (φ ((grp p).Sg.min' (grp p).hSg_ne)) (φ ((grp p).Sg.max' (grp p).hSg_ne))
        have hyg_zero_outside_Ip : ∀ p (i : Fin d),
            Disjoint (E i) (Ip p) → Space.restrictOp 𝕜 θ ℱ (E i) (yg p) = 0 :=
          fun p i hdisj ↦ restrictOp_linCombOfWeights_eq_zero hφ u (grp p).Sg (grp p).hSg_ne
            (grp p).wg (E i) hdisj
        let Ps : Finset ℕ := (Finset.range N).filter fun p ↦ ∃ i : Fin d, (E i ∩ Ip p).Nonempty
        have hsum_N_bound :
            θ * ∑ i : Fin d, ‖Space.restrictOp 𝕜 θ ℱ (E i) (∑ p ∈ Finset.range N, yg p)‖ ≤
              (1 + (N : ℝ) * (θ + ε₁)) * ρ ^ m := by
          by_cases hPs_empty : Ps = ∅
          · have h0 : ∀ i : Fin d,
                Space.restrictOp 𝕜 θ ℱ (E i) (∑ p ∈ Finset.range N, yg p) = 0 := fun i ↦ by
              rw [map_sum]
              refine Finset.sum_eq_zero fun p hp ↦ hyg_zero_outside_Ip p i ?_
              rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
              intro hne_int
              have hpPs : p ∈ Ps := Finset.mem_filter.mpr ⟨hp, i, hne_int⟩
              rw [hPs_empty] at hpPs; exact Finset.notMem_empty p hpPs
            simp only [h0, norm_zero, Finset.sum_const_zero, mul_zero]
            positivity
          · have hPs_ne : Ps.Nonempty := Finset.ne_empty_iff_nonempty.mp hPs_empty
            let p₀ : ℕ := Ps.min' hPs_ne
            rcases Finset.mem_filter.mp (Finset.min'_mem Ps hPs_ne) with ⟨_, i₀, x₀, hx₀⟩
            rcases Finset.mem_inter.mp hx₀ with ⟨hx₀_Ei₀, hx₀_Ip₀⟩
            have hx₀_le_bhi : x₀ ≤ (grp p₀).b_hi := le_trans (Finset.mem_Icc.mp hx₀_Ip₀).2
              ((grp p₀).hwg_bhi _ (Finset.max'_mem (grp p₀).Sg (grp p₀).hSg_ne))
            have hp_bound : ∀ p ∈ Finset.range N,
                θ * ∑ i : Fin d, ‖Space.restrictOp 𝕜 θ ℱ (E i) (yg p)‖ ≤
                  (if p = p₀ then 1 else θ + ε₁) * ρ ^ m := by
              intro p hpN
              rcases lt_trichotomy p p₀ with hlt_p | rfl | hgt_p
              · rw [ite_eq_right (ne_of_lt hlt_p)]
                have h0 : ∀ i : Fin d, Space.restrictOp 𝕜 θ ℱ (E i) (yg p) = 0 := fun i ↦ by
                  refine hyg_zero_outside_Ip p i ?_
                  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
                  intro hne_int
                  exact not_lt_of_ge
                    (Finset.min'_le Ps p (Finset.mem_filter.mpr ⟨hpN, i, hne_int⟩)) hlt_p
                simp only [h0, norm_zero, Finset.sum_const_zero, mul_zero]
                positivity
              · rw [ite_eq_left rfl, one_mul]
                exact le_trans (Space.norm_ge_theta_sum_restrict 𝕜 θ ℱ hE (yg p₀)) (grp p₀).hnorm
              · rw [ite_eq_right (ne_of_gt hgt_p)]
                have hx₀_le_Bprev : x₀ ≤ (grp p).B_prev := by
                  have h1 : x₀ ≤ (grp (p - 1)).b_hi := le_trans hx₀_le_bhi (hbhi_mono (by omega))
                  obtain ⟨p', rfl⟩ : ∃ p' : ℕ, p = p' + 1 := ⟨p - 1, by omega⟩; exact h1
                exact group_admissible_bound_gt hreg hφ u (by positivity) hε₁_pos hE
                  hE_ne hE_lt hbm_mem (by omega) (grp p) hx₀_Ei₀ hx₀_le_Bprev
            calc
              θ * ∑ i : Fin d, ‖Space.restrictOp 𝕜 θ ℱ (E i) (∑ p ∈ Finset.range N, yg p)‖
                = θ * ∑ i : Fin d, ‖∑ p ∈ Finset.range N, Space.restrictOp 𝕜 θ ℱ (E i) (yg p)‖ := by
                    simp_rw [map_sum]
              _ ≤ θ * ∑ i : Fin d, ∑ p ∈ Finset.range N, ‖Space.restrictOp 𝕜 θ ℱ (E i) (yg p)‖ :=
                    mul_le_mul_of_nonneg_left
                      (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _) (le_of_lt hθ0)
              _ = ∑ p ∈ Finset.range N,
                    (θ * ∑ i : Fin d, ‖Space.restrictOp 𝕜 θ ℱ (E i) (yg p)‖) := by
                    rw [Finset.sum_comm, Finset.mul_sum]
              _ ≤ ∑ p ∈ Finset.range N, ((if p = p₀ then 1 else 0) + (θ + ε₁)) * ρ ^ m :=
                    Finset.sum_le_sum fun p hp ↦ le_trans (hp_bound p hp)
                      (mul_le_mul_of_nonneg_right (by split_ifs <;> linarith) (by positivity))
              _ = ((∑ p ∈ Finset.range N, if p = p₀ then 1 else 0) +
                    ∑ _p ∈ Finset.range N, (θ + ε₁)) * ρ ^ m := by
                    rw [← Finset.sum_mul, Finset.sum_add_distrib]
              _ ≤ (1 + (N : ℝ) * (θ + ε₁)) * ρ ^ m := by
                    have hite_le : (∑ p ∈ Finset.range N, if p = p₀ then (1 : ℝ) else 0) ≤ 1 := by
                      simp [Finset.sum_ite_eq' (Finset.range N) p₀]; split_ifs <;> norm_num
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; linarith
        calc
          θ * ∑ i : Fin d, ‖Space.restrictOp 𝕜 θ ℱ (E i) y‖
            = (1 / (N : ℝ)) *
                (θ * ∑ i : Fin d, ‖Space.restrictOp 𝕜 θ ℱ (E i) (∑ p ∈ Finset.range N, yg p)‖) := by
                simp_rw [hy_decomp, map_smul, norm_smul, RCLike.norm_ofReal,
                  abs_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ)), ← Finset.mul_sum]; ring
          _ ≤ (1 / (N : ℝ) + (θ + ε₁)) * ρ ^ m := by
                have h1 := mul_le_mul_of_nonneg_left hsum_N_bound (by positivity : 0 ≤ 1 / (N : ℝ))
                have h2 : (1 / (N : ℝ)) * ((1 + (N : ℝ) * (θ + ε₁)) * ρ ^ m) =
                    (1 / (N : ℝ) + (θ + ε₁)) * ρ ^ m := by field_simp [ne_of_gt hN_pos]
                linarith
          _ ≤ ρ ^ (m + 1) := by
                rw [pow_succ' ρ m]
                exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- For every countable ordinal `α < ω₁` and every `θ ∈ (0, 1)`, the canonical unit
coordinate basis `(basisVec 𝕜 θ (schreierFamily sys α) n)_{n ≥ 1}` is weakly null in
`Space 𝕜 θ (schreierFamily sys α)`: for every continuous linear functional
`f : StrongDual 𝕜 (Space 𝕜 θ (schreierFamily sys α))`,
`f (basisVec 𝕜 θ (schreierFamily sys α) n) → 0` as `n → ∞`. -/
theorem tendsto_dual_basisVec_zero {𝕜 : Type*} [RCLike 𝕜]
    {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}} (hsys : IsNestedFundamentalSeqSystem sys)
    {α : Ordinal.{0}} (hα : α < ω₁)
    {θ : ℝ} [Fact (0 < θ)] [Fact (θ ≤ 1)] (hθ1 : θ < 1)
    (f : StrongDual 𝕜 (Space 𝕜 θ (schreierFamily sys α))) :
    Tendsto (fun n : ℕ+ ↦ f (Space.basisVec 𝕜 θ (schreierFamily sys α) n)) atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨δ, hδ_pos, hfreq⟩ := hnot
  have hstep : ∀ N : ℕ+, ∃ n : ℕ+, N < n ∧
      δ ≤ ‖f (Space.basisVec 𝕜 θ (schreierFamily sys α) n)‖ := fun N ↦ by
    obtain ⟨n, hn_ge, hn_dist⟩ := hfreq (N + 1)
    rw [dist_zero_right] at hn_dist
    exact ⟨n, lt_of_lt_of_le (PNat.lt_succ_self N) hn_ge, hn_dist⟩
  let φ : ℕ → ℕ+ := Nat.rec (Classical.choose (hstep 1)) fun _ prev ↦ Classical.choose (hstep prev)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    (Classical.choose_spec (hstep (φ k))).1
  have hφ_ge : ∀ k : ℕ, δ ≤ ‖f (Space.basisVec 𝕜 θ (schreierFamily sys α) (φ k))‖ := fun k ↦ by
    cases k with
    | zero => exact (Classical.choose_spec (hstep 1)).2
    | succ k => exact (Classical.choose_spec (hstep (φ k))).2
  let u : ℕ → 𝕜 := fun k ↦
    let z := f (Space.basisVec 𝕜 θ (schreierFamily sys α) (φ k)); (‖z‖ : 𝕜) / z
  have hu_norm : ∀ k : ℕ, ‖u k‖ = 1 := fun k ↦ by
    have hz_pos : 0 < ‖f (Space.basisVec 𝕜 θ (schreierFamily sys α) (φ k))‖ :=
      lt_of_lt_of_le hδ_pos (hφ_ge k)
    dsimp only [u]
    rw [norm_div, RCLike.norm_ofReal, abs_of_pos hz_pos, div_self (ne_of_gt hz_pos)]
  have hu_re : ∀ k : ℕ,
      δ ≤ RCLike.re (f (u k • Space.basisVec 𝕜 θ (schreierFamily sys α) (φ k))) := fun k ↦ by
    let z := f (Space.basisVec 𝕜 θ (schreierFamily sys α) (φ k))
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hδ_pos (hφ_ge k))
    rw [map_smul, smul_eq_mul]
    change δ ≤ RCLike.re (((‖z‖ : 𝕜) / z) * z)
    rw [div_mul_cancel₀ _ hz_ne, RCLike.ofReal_re]
    exact hφ_ge k
  set ρ : ℝ := (1 + θ) / 2
  have hρ_nonneg : 0 ≤ ρ := by have hθ0 : 0 < θ := Fact.out; dsimp [ρ]; linarith
  have hρ_lt_one : ρ < 1 := by dsimp [ρ]; linarith
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp <| by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt_one).const_mul ‖f‖)
    (δ / 2) (half_pos hδ_pos)
  have hm_lt : ‖f‖ * ρ ^ m < δ / 2 := by
    have h1 := hm m le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (norm_nonneg f) (pow_nonneg hρ_nonneg m))] at h1
    exact h1
  obtain ⟨S, w, _, _, _, hw_nn, hw_sum, hy_norm⟩ :=
    exists_convex_comb_norm_le hsys hα hθ1 hφ_mono hu_norm m 0
  let y := linCombOfWeights (θ := θ) (ℱ := schreierFamily sys α) φ u S w
  have hre_ge : δ ≤ RCLike.re (f y) := re_apply_linCombOfWeights_ge f hu_re S hw_nn hw_sum
  have hre_le : RCLike.re (f y) ≤ ‖f‖ * ρ ^ m :=
    le_trans (RCLike.re_le_norm (f y))
      (le_trans (f.le_opNorm y) (mul_le_mul_of_nonneg_left hy_norm (norm_nonneg f)))
  linarith

/-- For every continuous linear operator `U` on `Space 𝕜 θ (schreierFamily sys α)`
(`α < ω₁`, `0 < θ < 1`) and every continuous linear functional
`f : StrongDual 𝕜 (Space 𝕜 θ (schreierFamily sys α))`,
`f (U (basisVec 𝕜 θ (schreierFamily sys α) n)) → 0` as `n → ∞`. -/
theorem tendsto_dual_map_basisVec_zero {𝕜 : Type*} [RCLike 𝕜]
    {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}} (hsys : IsNestedFundamentalSeqSystem sys)
    {α : Ordinal.{0}} (hα : α < ω₁)
    {θ : ℝ} [Fact (0 < θ)] [Fact (θ ≤ 1)] (hθ1 : θ < 1)
    (U : Space 𝕜 θ (schreierFamily sys α) →L[𝕜] Space 𝕜 θ (schreierFamily sys α))
    (f : StrongDual 𝕜 (Space 𝕜 θ (schreierFamily sys α))) :
    Tendsto (fun n : ℕ+ ↦ f (U (Space.basisVec 𝕜 θ (schreierFamily sys α) n))) atTop (𝓝 0) :=
  tendsto_dual_basisVec_zero hsys hα hθ1 (f.comp U)

/-- Gliding-hump block approximation for continuous linear operators on
`Space 𝕜 θ (schreierFamily sys α)` (`1 ≤ α < ω₁`, `0 < θ < 1`): given `L : ℕ+` and `ε > 0`,
there exist `j > L` and `M > L` such that `U (basisVec j)` is within `ε` of its restriction to
`(L, M]`. -/
theorem exists_finitely_supported_image_basisVec_approx {𝕜 : Type*} [RCLike 𝕜]
    {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}} (hsys : IsNestedFundamentalSeqSystem sys)
    {α : Ordinal.{0}} (hα1 : 1 ≤ α) (hα : α < ω₁)
    {θ : ℝ} [Fact (0 < θ)] [Fact (θ ≤ 1)] (hθ1 : θ < 1)
    (U : Space 𝕜 θ (schreierFamily sys α) →L[𝕜] Space 𝕜 θ (schreierFamily sys α))
    (L : ℕ+) {ε : ℝ} (hε : 0 < ε) :
    ∃ (j M : ℕ+), L < j ∧ L < M ∧
      ‖U (Space.basisVec 𝕜 θ (schreierFamily sys α) j) -
        Space.restrictOp 𝕜 θ (schreierFamily sys α) (Finset.Ioc L M)
          (U (Space.basisVec 𝕜 θ (schreierFamily sys α) j))‖ < ε := by
  have hS1 : schreierOne ⊆ schreierFamily sys α :=
    schreierOne_subset_schreierFamily hsys.isFundamentalSeqSystem hα1 hα
  have hL_pos : (0 : ℝ) < ((L : ℕ) : ℝ) := Nat.cast_pos.mpr L.pos
  set ε₁ : ℝ := ε / (2 * ((L : ℕ) : ℝ))
  have hε₁_pos : 0 < ε₁ := div_pos hε (by positivity)
  have hcoord_small : ∀ r ∈ Finset.Iic L,
      ∃ N_r : ℕ+, ∀ j : ℕ+, N_r ≤ j →
        ‖U (Space.basisVec 𝕜 θ (schreierFamily sys α) j) r‖ < ε₁ := fun r _ ↦ by
    obtain ⟨N_r, hN_r⟩ := (Metric.tendsto_atTop.mp (tendsto_dual_map_basisVec_zero hsys hα hθ1 U
      (Space.coordCLM 𝕜 θ (schreierFamily sys α) r))) ε₁ hε₁_pos
    exact ⟨N_r, fun j hj ↦ by
      have h1 := hN_r j hj; rwa [dist_zero_right, Space.coordCLM_apply] at h1⟩
  choose N_fun hN_fun using hcoord_small
  set sup_N : ℕ+ := (Finset.Iic L).attach.sup (fun r ↦ N_fun r.val r.property)
  let j : ℕ+ := sup_N + (L + 1)
  have hL_lt_j : L < j := by
    have h1 : (L : ℕ) < ((L + 1 : ℕ+) : ℕ) := PNat.lt_succ_self L
    have h2 : ((L + 1 : ℕ+) : ℕ) ≤ (j : ℕ) := by
      change ((L + 1 : ℕ+) : ℕ) ≤ (sup_N : ℕ) + ((L + 1 : ℕ+) : ℕ); omega
    exact Subtype.mk_lt_mk.mpr (lt_of_lt_of_le h1 h2)
  let y := U (Space.basisVec 𝕜 θ (schreierFamily sys α) j)
  obtain ⟨M, hL_lt_M, htail⟩ := exists_finitely_supported_approx hS1 y L (half_pos hε)
  refine ⟨j, M, hL_lt_j, hL_lt_M, ?_⟩
  let y_head := Space.restrictOp 𝕜 θ (schreierFamily sys α) (Finset.Iic L) y
  have hdecomp : y_head =
      ∑ r ∈ Finset.Iic L, y r • Space.basisVec 𝕜 θ (schreierFamily sys α) r := by
    ext n
    rw [Space.restrictOp_apply, restrict_apply, Space.finset_sum_apply]
    by_cases hnL : n ∈ Finset.Iic L
    · rw [ite_eq_left hnL, Finset.sum_eq_single n]
      · simp [Space.smul_apply, Space.basisVec_apply]
      · intro r _ hrn; simp [Space.smul_apply, Space.basisVec_apply, hrn.symm]
      · intro hnnot; exact absurd hnL hnnot
    · rw [ite_eq_right hnL]
      exact (Finset.sum_eq_zero fun r hr ↦ by
        have hrn : n ≠ r := fun h ↦ hnL (h ▸ hr)
        simp [Space.smul_apply, Space.basisVec_apply, hrn]).symm
  have hcard_Iic : (Finset.Iic L).card = (L : ℕ) := by
    have hbij : (Finset.Iic L).card = (Finset.Icc 1 (L : ℕ)).card :=
      Finset.card_bij (fun (n : ℕ+) _ ↦ (n : ℕ))
        (fun n hn ↦ by rw [Finset.mem_Iic] at hn; exact Finset.mem_Icc.mpr ⟨n.pos, hn⟩)
        (fun _ _ _ _ hab ↦ Subtype.ext hab)
        (fun m hm ↦ ⟨(⟨m, (Finset.mem_Icc.mp hm).1⟩ : ℕ+),
          Finset.mem_Iic.mpr (Finset.mem_Icc.mp hm).2, rfl⟩)
    rw [hbij, Nat.card_Icc]; omega
  have hy_head_norm : ‖y_head‖ ≤ ε / 2 := by
    calc
      ‖y_head‖ = ‖∑ r ∈ Finset.Iic L, y r • Space.basisVec 𝕜 θ (schreierFamily sys α) r‖ :=
        congrArg norm hdecomp
      _ ≤ ∑ r ∈ Finset.Iic L, ‖y r‖ :=
        le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun r _ ↦ by
          rw [norm_smul, Space.norm_basisVec 𝕜 θ (schreierFamily sys α) r, mul_one])
      _ ≤ ∑ _r ∈ Finset.Iic L, ε₁ := Finset.sum_le_sum fun r hr ↦ le_of_lt (hN_fun r hr j <|
        le_trans
          (Finset.le_sup (f := fun s : {x // x ∈ Finset.Iic L} ↦ N_fun s.val s.property)
            (Finset.mem_attach _ ⟨r, hr⟩)) (le_of_lt (PNat.lt_add_right _ _)))
      _ = ε / 2 := by
        rw [Finset.sum_const, hcard_Iic, nsmul_eq_mul]; dsimp only [ε₁]
        field_simp [ne_of_gt hL_pos]
  have hsplit : Space.restrictOp 𝕜 θ (schreierFamily sys α) (Finset.Iic M) y -
      Space.restrictOp 𝕜 θ (schreierFamily sys α) (Finset.Ioc L M) y = y_head := by
    ext n
    rw [Space.sub_apply, Space.restrictOp_apply, Space.restrictOp_apply,
      Space.restrictOp_apply, restrict_apply, restrict_apply, restrict_apply]
    simp only [Finset.mem_Iic, Finset.mem_Ioc]
    by_cases hnL : n ≤ L
    · have hnM : n ≤ M := le_trans hnL (le_of_lt hL_lt_M)
      simp [hnM, hnL, not_lt_of_ge hnL]
    · have hgtL : L < n := lt_of_not_ge hnL
      by_cases hnM : n ≤ M <;> simp [hnM, hnL, hgtL]
  calc
    ‖y - Space.restrictOp 𝕜 θ (schreierFamily sys α) (Finset.Ioc L M) y‖
      = ‖(y - Space.restrictOp 𝕜 θ (schreierFamily sys α) (Finset.Iic M) y) + y_head‖ := by
        rw [← hsplit]; congr 1; abel
    _ ≤ ‖y - Space.restrictOp 𝕜 θ (schreierFamily sys α) (Finset.Iic M) y‖ + ‖y_head‖ :=
        norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le htail hy_head_norm
    _ = ε := add_halves ε

end WeakNullAndGlidingHump

end PaperLib.CombinatorialTsirelson
