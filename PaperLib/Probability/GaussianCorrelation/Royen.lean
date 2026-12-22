module

public import PaperLib.Probability.GaussianCorrelation.Anderson
public import PaperLib.Probability.GaussianCorrelation.Rectangles
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Bases
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Royen's Gaussian Correlation Inequality

Royen's Gaussian correlation inequality (2014), with the streamlined proof of Latała--Matlak
(2017), states that any two measurable, convex, origin-symmetric sets $K, L$ in a
finite-dimensional real inner product space $E$ are positively correlated under every centered
Gaussian measure $\mu$:
$$
  \mu(K)\,\mu(L) \le \mu(K \cap L).
$$
By finite induction, the same holds for every finite family of measurable, convex,
origin-symmetric sets $K_1, \dots, K_m$:
$$
  \prod_{i=1}^m \mu(K_i) \le \mu\!\left(\bigcap_{i=1}^m K_i\right).
$$

Building on the coordinate-rectangle inequality established in
`PaperLib.Probability.GaussianCorrelation.Rectangles`, this module completes the geometric
extension to general measurable convex origin-symmetric sets:

1. **Finite intersections of symmetric slabs** under `stdGaussian E`: pull back the coordinate
   rectangle inequality along the linear map $x \mapsto (\ell_i(x), m_j(x))$ whose pushforward is
   a centered (possibly degenerate) multivariate Gaussian.
2. **Closed convex origin-symmetric sets** under `stdGaussian E`: represent every nonempty closed
   convex origin-symmetric set as a countable intersection of closed symmetric slabs via
   Hahn--Banach separation (`geometric_hahn_banach_point_closed`) and second countability
   (`TopologicalSpace.isOpen_iUnion_countable`), and pass to the limit by continuity of measure
   from above.
3. **Arbitrary measurable convex origin-symmetric sets** under `stdGaussian E`: note that the
   topological frontier of a convex set has Lebesgue measure zero (`Convex.addHaar_frontier`),
   hence `stdGaussian E`-measure zero, so passing to closures leaves all three measures unchanged.
4. **General centered `IsGaussian` measures and `HasGaussianLaw` random vectors**: pull back along
   a continuous linear representation $\mu = T_*(\mathrm{stdGaussian})$ from
   `IsGaussian.exists_stdGaussian_map`.

## Main declarations

- `ProbabilityTheory.stdGaussian_mul_le_inter_of_convex_symmetric`: Royen's inequality for
  `stdGaussian E`.
- `ProbabilityTheory.IsGaussian.measure_mul_le_measure_inter_of_convex_symmetric`: Royen's
  inequality for any centered `IsGaussian` measure (including degenerate covariances).
- `ProbabilityTheory.multivariateGaussian_mul_le_inter_of_convex_symmetric`: Royen's inequality
  for `multivariateGaussian 0 S`.
- `ProbabilityTheory.IsGaussian.measure_finset_prod_le_iInter_of_convex_symmetric`: finite-family
  product form of Royen's inequality.
- `ProbabilityTheory.HasGaussianLaw.measure_mul_le_measure_inter_of_convex_symmetric` and
  `ProbabilityTheory.HasGaussianLaw.measure_finset_prod_le_iInter_of_convex_symmetric`:
  random-vector forms.
- `ProbabilityTheory.royen_gaussianReal_witness` and
  `ProbabilityTheory.royen_not_centered_witness`: `[Nontrivial]` positive and sharpness witnesses
  (showing that centering is essential in dimension $\ge 2$).

## References

* Volker Betz, Steffen Polzer, *A functional central limit theorem for Polaron path measures*,
  arXiv:2106.06447 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Finite Symmetric Slabs and Closed Convex Symmetric Sets -/

section SlabExtension

private lemma stdGaussian_slab_mul_le_inter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m₁ m₂ : ℕ} (f : Fin m₁ → E →L[ℝ] ℝ) (g : Fin m₂ → E →L[ℝ] ℝ)
    (a : Fin m₁ → ℝ) (b : Fin m₂ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    stdGaussian E {x | ∀ i, |f i x| ≤ a i} * stdGaussian E {x | ∀ j, |g j x| ≤ b j} ≤
      stdGaussian E ({x | ∀ i, |f i x| ≤ a i} ∩ {x | ∀ j, |g j x| ≤ b j}) := by
  let d := Module.finrank ℝ E
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
  let M : Matrix (Fin m₁ ⊕ Fin m₂) (Fin d) ℝ :=
    Matrix.of fun r k ↦ match r with
      | Sum.inl i => f i (e.symm (EuclideanSpace.single k 1))
      | Sum.inr j => g j (e.symm (EuclideanSpace.single k 1))
  have hM_inl : ∀ (i : Fin m₁) (x : E), (M.toEuclideanLin (e x)) (Sum.inl i) = f i x := by
    intro i x
    have hexp : e x = ∑ k : Fin d, (e x k) • EuclideanSpace.single k (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      (M.toEuclideanLin (e x)) (Sum.inl i)
          = ∑ k : Fin d, f i (e.symm (EuclideanSpace.single k 1)) * e x k := by
            simp [M, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      _ = ∑ k : Fin d, (e x k) • f i (e.symm (EuclideanSpace.single k 1)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [smul_eq_mul, mul_comm]
      _ = f i (e.symm (∑ k : Fin d, (e x k) • EuclideanSpace.single k (1 : ℝ))) := by
            rw [map_sum, map_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, map_smul]
      _ = f i x := by rw [← hexp, e.symm_apply_apply]
  have hM_inr : ∀ (j : Fin m₂) (x : E), (M.toEuclideanLin (e x)) (Sum.inr j) = g j x := by
    intro j x
    have hexp : e x = ∑ k : Fin d, (e x k) • EuclideanSpace.single k (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      (M.toEuclideanLin (e x)) (Sum.inr j)
          = ∑ k : Fin d, g j (e.symm (EuclideanSpace.single k 1)) * e x k := by
            simp [M, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      _ = ∑ k : Fin d, (e x k) • g j (e.symm (EuclideanSpace.single k 1)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [smul_eq_mul, mul_comm]
      _ = g j (e.symm (∑ k : Fin d, (e x k) • EuclideanSpace.single k (1 : ℝ))) := by
            rw [map_sum, map_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, map_smul]
      _ = g j x := by rw [← hexp, e.symm_apply_apply]
  let T : E → EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) := fun x ↦ M.toEuclideanLin (e x)
  have hT_meas : Measurable T := by
    have h1 : Measurable (M.toEuclideanLin :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :=
      M.toEuclideanLin.continuous_of_finiteDimensional.measurable
    exact h1.comp e.continuous.measurable
  have hmap : (stdGaussian E).map T = multivariateGaussian 0 (M * M.transpose) := by
    have hcomp : T = (fun y ↦ M.toEuclideanLin y + 0) ∘ e := by
      funext x
      simp [T]
    rw [hcomp, ← Measure.map_map
      (by fun_prop : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ M.toEuclideanLin y + 0))
      e.continuous.measurable, stdGaussian_map e, ← multivariateGaussian_zero_one,
      TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one M 0]
    simp
  have hS : (M * M.transpose).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosSemidef.one.mul_mul_conjTranspose_same M
  let R₁ : Set (EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) := {y | ∀ i, |y (Sum.inl i)| ≤ a i}
  let R₂ : Set (EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) := {y | ∀ j, |y (Sum.inr j)| ≤ b j}
  have hR₁_meas : MeasurableSet R₁ := by
    have heq : R₁ = ⋂ i : Fin m₁, {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) |
        |y (Sum.inl i)| ≤ a i} := by ext y; simp [R₁]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hR₂_meas : MeasurableSet R₂ := by
    have heq : R₂ = ⋂ j : Fin m₂, {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) |
        |y (Sum.inr j)| ≤ b j} := by ext y; simp [R₂]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hpre₁ : T ⁻¹' R₁ = {x | ∀ i, |f i x| ≤ a i} := by
    ext x
    simp [T, R₁, hM_inl]
  have hpre₂ : T ⁻¹' R₂ = {x | ∀ j, |g j x| ≤ b j} := by
    ext x
    simp [T, R₂, hM_inr]
  have hrect : (multivariateGaussian 0 (M * M.transpose)) R₁ *
      (multivariateGaussian 0 (M * M.transpose)) R₂ ≤
      (multivariateGaussian 0 (M * M.transpose)) (R₁ ∩ R₂) :=
    multivariateGaussian_rect_mul_le_inter hS ha hb
  rw [← hmap, Measure.map_apply hT_meas hR₁_meas, Measure.map_apply hT_meas hR₂_meas,
    Measure.map_apply hT_meas (hR₁_meas.inter hR₂_meas), Set.preimage_inter, hpre₁, hpre₂] at hrect
  exact hrect

private lemma exists_countable_slabs_of_isClosed_convex_symmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K) :
    ∃ (φ : ℕ → E →L[ℝ] ℝ) (c : ℕ → ℝ), (∀ n, 0 ≤ c n) ∧ K = ⋂ n, {x | |φ n x| ≤ c n} := by
  have h0K : (0 : E) ∈ K := by
    obtain ⟨x₀, hx₀⟩ := hK_ne
    have hcomb := hK_conv hx₀ (hK_sym x₀ hx₀) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [← smul_add] using hcomb
  have hsep : ∀ y : (Kᶜ : Set E), ∃ (φ : E →L[ℝ] ℝ) (u : ℝ),
      0 ≤ u ∧ (∀ x ∈ K, |φ x| ≤ u) ∧ u < |φ y| := by
    rintro ⟨y, hy⟩
    obtain ⟨φ, u, hy_lt, hK_gt⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hy
    have hu_nonpos : u ≤ 0 := by
      have h0 := hK_gt 0 h0K
      simp only [map_zero] at h0
      exact h0.le
    refine ⟨-φ, -u, neg_nonneg.mpr hu_nonpos, fun x hx ↦ abs_le.mpr ⟨?_, ?_⟩, ?_⟩
    · have hneg := hK_gt (-x) (hK_sym x hx)
      simp only [map_neg] at hneg
      simp only [neg_apply]
      linarith
    · have hpos := hK_gt x hx
      simp only [neg_apply]
      linarith
    · refine lt_of_lt_of_le ?_ (le_abs_self _)
      simp only [neg_apply]
      linarith
  choose φ₀ c₀ hc₀ hK_le hgt using hsep
  let U : (Kᶜ : Set E) → Set E := fun y ↦ {z | c₀ y < |φ₀ y z|}
  have hU_open : ∀ y : (Kᶜ : Set E), IsOpen (U y) := fun y ↦
    isOpen_lt continuous_const (continuous_abs.comp (φ₀ y).continuous)
  have hKc_eq : Kᶜ = ⋃ y : (Kᶜ : Set E), U y := by
    ext z
    simp only [mem_compl_iff, mem_iUnion, U, mem_ofPred_eq]
    constructor
    · intro hz
      exact ⟨⟨z, hz⟩, hgt ⟨z, hz⟩⟩
    · rintro ⟨y, hy⟩ hz
      exact not_lt_of_ge (hK_le y z hz) hy
  obtain ⟨T, hT_count, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable U hU_open
  by_cases hT_ne : T.Nonempty
  · obtain ⟨seq, hseq⟩ := hT_count.exists_eq_range hT_ne
    refine ⟨fun n ↦ φ₀ (seq n), fun n ↦ c₀ (seq n), fun n ↦ hc₀ (seq n), ?_⟩
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro hx n
      exact hK_le (seq n) x hx
    · intro hx
      by_contra hnot
      have hxKc : x ∈ ⋃ y ∈ T, U y := by rwa [hT_eq, ← hKc_eq]
      rw [hseq, biUnion_range] at hxKc
      obtain ⟨n, hn⟩ := mem_iUnion.mp hxKc
      exact not_lt_of_ge (hx n) hn
  · rw [Set.not_nonempty_iff_eq_empty] at hT_ne
    have hKc_empty : Kᶜ = ∅ := by
      rw [hKc_eq, ← hT_eq, hT_ne, biUnion_empty]
    have hK_univ : K = Set.univ := compl_empty_iff.mp hKc_empty
    refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ by norm_num, ?_⟩
    rw [hK_univ]
    ext x
    simp

private lemma stdGaussian_mul_le_inter_of_isClosed_convex_symmetric {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {K L : Set E}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hL_closed : IsClosed L) (hL_conv : Convex ℝ L) (hL_sym : ∀ x ∈ L, -x ∈ L) :
    stdGaussian E K * stdGaussian E L ≤ stdGaussian E (K ∩ L) := by
  by_cases hK_ne : K.Nonempty
  · by_cases hL_ne : L.Nonempty
    · obtain ⟨φ, a, ha, hK_eq⟩ :=
        exists_countable_slabs_of_isClosed_convex_symmetric hK_ne hK_closed hK_conv hK_sym
      obtain ⟨ψ, b, hb, hL_eq⟩ :=
        exists_countable_slabs_of_isClosed_convex_symmetric hL_ne hL_closed hL_conv hL_sym
      let Kn : ℕ → Set E := fun n ↦ {x | ∀ i : Fin n, |φ i x| ≤ a i}
      let Ln : ℕ → Set E := fun n ↦ {x | ∀ j : Fin n, |ψ j x| ≤ b j}
      have hKn_closed : ∀ n, IsClosed (Kn n) := fun n ↦ by
        have heq : Kn n = ⋂ i : Fin n, {x | |φ i x| ≤ a i} := by ext x; simp [Kn]
        rw [heq]
        exact isClosed_iInter fun i ↦ isClosed_le (continuous_abs.comp (φ i).continuous)
          continuous_const
      have hLn_closed : ∀ n, IsClosed (Ln n) := fun n ↦ by
        have heq : Ln n = ⋂ j : Fin n, {x | |ψ j x| ≤ b j} := by ext x; simp [Ln]
        rw [heq]
        exact isClosed_iInter fun j ↦ isClosed_le (continuous_abs.comp (ψ j).continuous)
          continuous_const
      have hKn_anti : Antitone Kn := fun m n hmn x hx i ↦ hx ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
      have hLn_anti : Antitone Ln := fun m n hmn x hx j ↦ hx ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩
      have hKn_inter : ⋂ n, Kn n = K := by
        rw [hK_eq]
        ext x
        simp only [mem_iInter, Kn, mem_ofPred_eq]
        exact ⟨fun h n ↦ h (n + 1) ⟨n, Nat.lt_succ_self n⟩, fun h n i ↦ h i.val⟩
      have hLn_inter : ⋂ n, Ln n = L := by
        rw [hL_eq]
        ext x
        simp only [mem_iInter, Ln, mem_ofPred_eq]
        exact ⟨fun h n ↦ h (n + 1) ⟨n, Nat.lt_succ_self n⟩, fun h n j ↦ h j.val⟩
      have hKL_inter : ⋂ n, (Kn n ∩ Ln n) = K ∩ L := by
        rw [Set.iInter_inter_distrib, hKn_inter, hLn_inter]
      have htK : Tendsto (fun n ↦ stdGaussian E (Kn n)) atTop (𝓝 (stdGaussian E K)) := by
        rw [← hKn_inter]
        exact tendsto_measure_iInter_atTop (fun n ↦ (hKn_closed n).measurableSet.nullMeasurableSet)
          hKn_anti ⟨0, measure_ne_top _ _⟩
      have htL : Tendsto (fun n ↦ stdGaussian E (Ln n)) atTop (𝓝 (stdGaussian E L)) := by
        rw [← hLn_inter]
        exact tendsto_measure_iInter_atTop (fun n ↦ (hLn_closed n).measurableSet.nullMeasurableSet)
          hLn_anti ⟨0, measure_ne_top _ _⟩
      have htKL : Tendsto (fun n ↦ stdGaussian E (Kn n ∩ Ln n)) atTop
          (𝓝 (stdGaussian E (K ∩ L))) := by
        rw [← hKL_inter]
        exact tendsto_measure_iInter_atTop
          (fun n ↦ ((hKn_closed n).inter (hLn_closed n)).measurableSet.nullMeasurableSet)
          (fun m n hmn ↦ Set.inter_subset_inter (hKn_anti hmn) (hLn_anti hmn))
          ⟨0, measure_ne_top _ _⟩
      have htMul : Tendsto (fun n ↦ stdGaussian E (Kn n) * stdGaussian E (Ln n)) atTop
          (𝓝 (stdGaussian E K * stdGaussian E L)) :=
        ENNReal.Tendsto.mul htK (Or.inr (measure_ne_top _ _)) htL (Or.inr (measure_ne_top _ _))
      exact le_of_tendsto_of_tendsto htMul htKL (Eventually.of_forall fun n ↦
        stdGaussian_slab_mul_le_inter (fun i : Fin n ↦ φ i) (fun j : Fin n ↦ ψ j)
          (fun i : Fin n ↦ a i) (fun j : Fin n ↦ b j) (fun i ↦ ha i) (fun j ↦ hb j))
    · rw [Set.not_nonempty_iff_eq_empty] at hL_ne
      simp [hL_ne]
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    simp [hK_ne]

private lemma stdGaussian_frontier_eq_zero_of_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) :
    stdGaussian E (frontier K) = 0 := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
    withDensity_apply _ isClosed_frontier.measurableSet]
  exact setLIntegral_measure_zero (frontier K) _
    (hK_conv.addHaar_frontier (μ := (volume : Measure E)))

private lemma stdGaussian_closure_eq_of_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) :
    stdGaussian E (closure K) = stdGaussian E K := by
  apply le_antisymm _ (measure_mono subset_closure)
  have hsub : closure K ⊆ K ∪ frontier K := by
    intro x hx
    by_cases hxK : x ∈ K
    · exact Or.inl hxK
    · exact Or.inr ⟨hx, fun hxin ↦ hxK (interior_subset hxin)⟩
  calc
    stdGaussian E (closure K)
        ≤ stdGaussian E (K ∪ frontier K) := measure_mono hsub
    _ ≤ stdGaussian E K + stdGaussian E (frontier K) := measure_union_le _ _
    _ = stdGaussian E K := by rw [stdGaussian_frontier_eq_zero_of_convex hK_conv, add_zero]

private lemma closure_sym_of_sym {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {K : Set E} (hK_sym : ∀ x ∈ K, -x ∈ K) :
    ∀ x ∈ closure K, -x ∈ closure K := by
  intro x hx
  have hmap : (- · : E → E) '' K ⊆ K := by
    rintro _ ⟨y, hy, rfl⟩
    exact hK_sym y hy
  have hmem : -x ∈ (- · : E → E) '' closure K := ⟨x, hx, rfl⟩
  exact closure_mono hmap (image_closure_subset_closure_image continuous_neg hmem)

end SlabExtension

/-! ### Royen's Gaussian Correlation Inequality -/

section RoyenMain

/-- **Royen's Gaussian correlation inequality for `stdGaussian E`**: any two convex,
origin-symmetric sets `K` and `L` in a finite-dimensional real inner product space `E` satisfy
`stdGaussian E K * stdGaussian E L ≤ stdGaussian E (K ∩ L)`. -/
theorem stdGaussian_mul_le_inter_of_convex_symmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K L : Set E} (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hL_conv : Convex ℝ L) (hL_sym : ∀ x ∈ L, -x ∈ L) :
    stdGaussian E K * stdGaussian E L ≤ stdGaussian E (K ∩ L) := by
  have hcl_inter : stdGaussian E (closure K ∩ closure L) = stdGaussian E (K ∩ L) := by
    apply le_antisymm _ (measure_mono (Set.inter_subset_inter subset_closure subset_closure))
    have hsub : closure K ∩ closure L ⊆ (K ∩ L) ∪ (frontier K ∪ frontier L) := by
      rintro x ⟨hxK, hxL⟩
      by_cases h1 : x ∈ K
      · by_cases h2 : x ∈ L
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inr ⟨hxL, fun hxin ↦ h2 (interior_subset hxin)⟩)
      · exact Or.inr (Or.inl ⟨hxK, fun hxin ↦ h1 (interior_subset hxin)⟩)
    calc
      stdGaussian E (closure K ∩ closure L)
          ≤ stdGaussian E ((K ∩ L) ∪ (frontier K ∪ frontier L)) := measure_mono hsub
      _ ≤ stdGaussian E (K ∩ L) + stdGaussian E (frontier K ∪ frontier L) := measure_union_le _ _
      _ ≤ stdGaussian E (K ∩ L) + (stdGaussian E (frontier K) + stdGaussian E (frontier L)) :=
          add_le_add_right (measure_union_le _ _) _
      _ = stdGaussian E (K ∩ L) := by
          rw [stdGaussian_frontier_eq_zero_of_convex hK_conv,
            stdGaussian_frontier_eq_zero_of_convex hL_conv, add_zero, add_zero]
  rw [← stdGaussian_closure_eq_of_convex hK_conv,
    ← stdGaussian_closure_eq_of_convex hL_conv, ← hcl_inter]
  exact stdGaussian_mul_le_inter_of_isClosed_convex_symmetric
    isClosed_closure hK_conv.closure (closure_sym_of_sym hK_sym)
    isClosed_closure hL_conv.closure (closure_sym_of_sym hL_sym)

/-- **Royen's Gaussian correlation inequality** for arbitrary centered Gaussian measures (including
degenerate and singular covariances): for a centered `IsGaussian` measure `μ` on a
finite-dimensional real inner product space `E` and any measurable, convex, origin-symmetric
sets `K, L : Set E`,
`μ K * μ L ≤ μ (K ∩ L)`. -/
theorem IsGaussian.measure_mul_le_measure_inter_of_convex_symmetric {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    {K L : Set E} (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hL_meas : MeasurableSet L) (hL_conv : Convex ℝ L) (hL_sym : ∀ x ∈ L, -x ∈ L) :
    μ K * μ L ≤ μ (K ∩ L) := by
  obtain ⟨T, rfl⟩ := IsGaussian.exists_stdGaussian_map μ hμ
  rw [Measure.map_apply T.continuous.measurable hK_meas,
    Measure.map_apply T.continuous.measurable hL_meas,
    Measure.map_apply T.continuous.measurable (hK_meas.inter hL_meas),
    Set.preimage_inter]
  exact stdGaussian_mul_le_inter_of_convex_symmetric
    (hK_conv.linear_preimage T.toLinearMap)
    (fun x hx ↦ by simpa [map_neg] using hK_sym (T x) hx)
    (hL_conv.linear_preimage T.toLinearMap)
    (fun x hx ↦ by simpa [map_neg] using hL_sym (T x) hx)

/-- **Royen's Gaussian correlation inequality for `multivariateGaussian 0 S`**: holds for every
matrix `S` (including singular and non-positive-semidefinite matrices, since
`multivariateGaussian 0 S` is always centered Gaussian). -/
theorem multivariateGaussian_mul_le_inter_of_convex_symmetric {ι : Type*} [Fintype ι]
    [DecidableEq ι] (S : Matrix ι ι ℝ) {K L : Set (EuclideanSpace ℝ ι)}
    (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hL_meas : MeasurableSet L) (hL_conv : Convex ℝ L) (hL_sym : ∀ x ∈ L, -x ∈ L) :
    multivariateGaussian 0 S K * multivariateGaussian 0 S L ≤
      multivariateGaussian 0 S (K ∩ L) :=
  IsGaussian.measure_mul_le_measure_inter_of_convex_symmetric (multivariateGaussian 0 S)
    (by simp [integral_id_multivariateGaussian]) hK_meas hK_conv hK_sym hL_meas hL_conv hL_sym

/-- **Finite-family Royen's Gaussian correlation inequality**: for a centered `IsGaussian` measure
`μ` and any finite family `K : ι → Set E` of measurable, convex, origin-symmetric sets,
`∏ i ∈ s, μ (K i) ≤ μ (⋂ i ∈ s, K i)`. -/
theorem IsGaussian.measure_finset_prod_le_iInter_of_convex_symmetric {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    (s : Finset ι) {K : ι → Set E} (hK_meas : ∀ i ∈ s, MeasurableSet (K i))
    (hK_conv : ∀ i ∈ s, Convex ℝ (K i)) (hK_sym : ∀ i ∈ s, ∀ x ∈ K i, -x ∈ K i) :
    ∏ i ∈ s, μ (K i) ≤ μ (⋂ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.set_biInter_insert]
    have hK_meas' : ∀ i ∈ s, MeasurableSet (K i) := fun i hi ↦
      hK_meas i (Finset.mem_insert_of_mem hi)
    have hK_conv' : ∀ i ∈ s, Convex ℝ (K i) := fun i hi ↦
      hK_conv i (Finset.mem_insert_of_mem hi)
    have hK_sym' : ∀ i ∈ s, ∀ x ∈ K i, -x ∈ K i := fun i hi ↦
      hK_sym i (Finset.mem_insert_of_mem hi)
    have hI_meas : MeasurableSet (⋂ i ∈ s, K i) :=
      Finset.measurableSet_biInter s hK_meas'
    have hI_conv : Convex ℝ (⋂ i ∈ s, K i) :=
      convex_iInter fun i ↦ convex_iInter fun hi ↦ hK_conv' i hi
    have hI_sym : ∀ x ∈ (⋂ i ∈ s, K i), -x ∈ (⋂ i ∈ s, K i) := fun x hx ↦ by
      simp only [mem_iInter] at hx ⊢
      exact fun i hi ↦ hK_sym' i hi x (hx i hi)
    calc
      μ (K a) * ∏ i ∈ s, μ (K i)
          ≤ μ (K a) * μ (⋂ i ∈ s, K i) :=
            mul_le_mul_right (ih hK_meas' hK_conv' hK_sym') _
      _ ≤ μ (K a ∩ ⋂ i ∈ s, K i) :=
            IsGaussian.measure_mul_le_measure_inter_of_convex_symmetric μ hμ
              (hK_meas a (Finset.mem_insert_self a s)) (hK_conv a (Finset.mem_insert_self a s))
              (hK_sym a (Finset.mem_insert_self a s)) hI_meas hI_conv hI_sym

/-- **Random-vector Royen's Gaussian correlation inequality**: if `X : Ω → E` has a centered
Gaussian law (`∫ ω, X ω ∂P = 0`), then `P (X ⁻¹' K) * P (X ⁻¹' L) ≤ P (X ⁻¹' (K ∩ L))` for all
measurable, convex, origin-symmetric sets `K, L : Set E`. -/
theorem HasGaussianLaw.measure_mul_le_measure_inter_of_convex_symmetric {Ω E : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {X : Ω → E}
    (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0) {K L : Set E}
    (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hL_meas : MeasurableSet L) (hL_conv : Convex ℝ L) (hL_sym : ∀ x ∈ L, -x ∈ L) :
    P (X ⁻¹' K) * P (X ⁻¹' L) ≤ P (X ⁻¹' (K ∩ L)) := by
  have : IsGaussian (P.map X) := hX.isGaussian_map
  have hmap_mean : ∫ x, x ∂(P.map X) = 0 := by
    rw [integral_map hX.aemeasurable (by fun_prop)]
    simpa using hmean
  rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable hK_meas,
    ← Measure.map_apply_of_aemeasurable hX.aemeasurable hL_meas,
    ← Measure.map_apply_of_aemeasurable hX.aemeasurable (hK_meas.inter hL_meas)]
  exact IsGaussian.measure_mul_le_measure_inter_of_convex_symmetric (P.map X) hmap_mean
    hK_meas hK_conv hK_sym hL_meas hL_conv hL_sym

/-- **Random-vector finite-family Royen's Gaussian correlation inequality**: if `X : Ω → E` has a
centered Gaussian law (`∫ ω, X ω ∂P = 0`), then
`∏ i ∈ s, P (X ⁻¹' K i) ≤ P (X ⁻¹' (⋂ i ∈ s, K i))` for every finite family of measurable, convex,
origin-symmetric sets `K i`. -/
theorem HasGaussianLaw.measure_finset_prod_le_iInter_of_convex_symmetric {Ω E ι : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {X : Ω → E}
    (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0) (s : Finset ι) {K : ι → Set E}
    (hK_meas : ∀ i ∈ s, MeasurableSet (K i)) (hK_conv : ∀ i ∈ s, Convex ℝ (K i))
    (hK_sym : ∀ i ∈ s, ∀ x ∈ K i, -x ∈ K i) :
    ∏ i ∈ s, P (X ⁻¹' K i) ≤ P (X ⁻¹' (⋂ i ∈ s, K i)) := by
  have : IsGaussian (P.map X) := hX.isGaussian_map
  have hmap_mean : ∫ x, x ∂(P.map X) = 0 := by
    rw [integral_map hX.aemeasurable (by fun_prop)]
    simpa using hmean
  have hI_meas : MeasurableSet (⋂ i ∈ s, K i) := Finset.measurableSet_biInter s hK_meas
  rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable hI_meas]
  calc
    ∏ i ∈ s, P (X ⁻¹' K i)
        = ∏ i ∈ s, (P.map X) (K i) :=
          Finset.prod_congr rfl fun i hi ↦
            (Measure.map_apply_of_aemeasurable hX.aemeasurable (hK_meas i hi)).symm
    _ ≤ (P.map X) (⋂ i ∈ s, K i) :=
          IsGaussian.measure_finset_prod_le_iInter_of_convex_symmetric (P.map X) hmap_mean s
            hK_meas hK_conv hK_sym

end RoyenMain

/-! ### Positive and Sharpness Witnesses -/

section Witnesses

private lemma gaussianReal_Icc_pos {a b : ℝ} (hab : a < b) :
    0 < gaussianReal 0 1 (Icc a b) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Icc]
  set M : ℝ := max |a| |b|
  have hmin : gaussianPDF 0 1 M * volume (Icc a b) ≤ ∫⁻ x in Icc a b, gaussianPDF 0 1 x := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
    simp only [gaussianPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (by positivity))
    have hax : |x| ≤ M := by
      rw [abs_le]
      exact ⟨by linarith [neg_le_abs a, le_max_left |a| |b|, hx.1],
        by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩
    have hsq : x ^ 2 ≤ M ^ 2 := by
      nlinarith [sq_abs x, abs_nonneg x, hax]
    linarith
  have hpdf : 0 < gaussianPDF 0 1 M :=
    ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos 0 1 M one_ne_zero)
  have hvol : (0 : ℝ≥0∞) < volume (Icc a b) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact lt_of_lt_of_le (ENNReal.mul_pos hpdf.ne' hvol.ne') hmin

/-- `[Nontrivial]` positive witness for Royen's Gaussian correlation inequality on `ℝ`:
`[-1, 1]` and `[-2, 2]` are positively correlated with strictly positive mass under
`gaussianReal 0 1`. -/
theorem royen_gaussianReal_witness :
    0 < gaussianReal 0 1 (Icc (-1) 1) * gaussianReal 0 1 (Icc (-2) 2) ∧
      gaussianReal 0 1 (Icc (-1) 1) * gaussianReal 0 1 (Icc (-2) 2) ≤
        gaussianReal 0 1 (Icc (-1) 1 ∩ Icc (-2) 2) := by
  refine ⟨ENNReal.mul_pos (gaussianReal_Icc_pos (by norm_num)).ne'
      (gaussianReal_Icc_pos (by norm_num)).ne', ?_⟩
  exact IsGaussian.measure_mul_le_measure_inter_of_convex_symmetric (gaussianReal 0 1)
    (by simp [integral_id_gaussianReal])
    measurableSet_Icc (convex_Icc (-1) 1) (fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    measurableSet_Icc (convex_Icc (-2) 2) (fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩)

/-- Sharpness witness for Royen's Gaussian correlation inequality: the centering assumption
`∫ x, x ∂μ = 0` is essential. For the non-centered rank-one Gaussian distribution
`(2 + Z, 2 - Z)` (`Z ~ N(0, 1)`) on `EuclideanSpace ℝ (Fin 2)` and the origin-symmetric convex
slabs `K = {x | |x 0| ≤ 1}` and `L = {x | |x 1| ≤ 1}`, `μ (K ∩ L) = 0 < μ K * μ L`. -/
theorem royen_not_centered_witness :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsGaussian μ)
      (K L : Set (EuclideanSpace ℝ (Fin 2))),
      MeasurableSet K ∧ Convex ℝ K ∧ (∀ x ∈ K, -x ∈ K) ∧
      MeasurableSet L ∧ Convex ℝ L ∧ (∀ x ∈ L, -x ∈ L) ∧
      μ (K ∩ L) < μ K * μ L := by
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let A : ℝ → EuclideanSpace ℝ (Fin 2) := fun z ↦ m + z • v
  let Llin : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := (gaussianReal 0 1).map A
  have hA_eq : A = (fun x ↦ m + x) ∘ Llin := by
    funext z
    simp [A, Llin]
  have hμ_gauss : IsGaussian μ := by
    have h2 : μ = ((gaussianReal 0 1).map Llin).map (fun x ↦ m + x) := by
      rw [Measure.map_map (measurable_const_add m) Llin.continuous.measurable, ← hA_eq]
    rw [h2]
    infer_instance
  let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 1}
  let L : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 1| ≤ 1}
  have hK_meas : MeasurableSet K :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hL_meas : MeasurableSet L :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hK_conv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    change |a * x 0 + b * y 0| ≤ 1
    calc
      |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
      _ = 1 := by linarith
  have hL_conv : Convex ℝ L := by
    intro x hx y hy a b ha hb hab
    change |a * x 1 + b * y 1| ≤ 1
    calc
      |a * x 1 + b * y 1| ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
      _ = a * |x 1| + b * |y 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
      _ = 1 := by linarith
  have hK_sym : ∀ x ∈ K, -x ∈ K := fun x hx ↦ by simpa [K] using hx
  have hL_sym : ∀ x ∈ L, -x ∈ L := fun x hx ↦ by simpa [L] using hx
  have hA_meas : Measurable A := by fun_prop
  have hpreK : A ⁻¹' K = Icc (-3) (-1) := by
    ext z
    simp only [mem_preimage, K, mem_ofPred_eq, A, m, v, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, mul_one, abs_le, mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hpreL : A ⁻¹' L = Icc 1 3 := by
    ext z
    simp only [mem_preimage, L, mem_ofPred_eq, A, m, v, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, mul_neg, mul_one,
      abs_le, mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hpreKL : A ⁻¹' (K ∩ L) = ∅ := by
    rw [Set.preimage_inter, hpreK, hpreL]
    ext z
    simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2 h3
    linarith [h1.2]
  refine ⟨μ, hμ_gauss, K, L, hK_meas, hK_conv, hK_sym, hL_meas, hL_conv, hL_sym, ?_⟩
  rw [Measure.map_apply hA_meas (hK_meas.inter hL_meas), hpreKL, measure_empty,
    Measure.map_apply hA_meas hK_meas, hpreK, Measure.map_apply hA_meas hL_meas, hpreL]
  exact ENNReal.mul_pos (gaussianReal_Icc_pos (by norm_num)).ne'
    (gaussianReal_Icc_pos (by norm_num)).ne'

end Witnesses

end ProbabilityTheory
