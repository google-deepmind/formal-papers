module

public import PaperLib.Probability.StochasticWishart.DysonAlgebra
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration

/-!
# Stochastic Wishart Ensembles and Dyson Entry Moment Conditions

This module defines finite overlapping submatrix Wishart ensembles extracted from infinite random
arrays over a `DysonDivisionAlgebra 𝔽` (`ℝ`, `ℂ`, `ℍ`), their real-part trace statistics and
centered statistics, Borel measurability and integrability foundations (including the Borel
`σ`-algebra on `ℍ`), and the entrywise/coordinate-wise independence, moment, and cross-covariance
predicates used in the stochastic Wishart CLT.

## Main declarations

- `ProbabilityTheory.instMeasurableSpaceQuaternion`,
  `ProbabilityTheory.instBorelSpaceQuaternion`: Borel measurable space structure on `ℍ`.
- `ProbabilityTheory.submatrixArray`, `ProbabilityTheory.wishartTraceStat`,
  `ProbabilityTheory.centeredWishartTraceStat`: submatrix extraction, `p`-th Wishart trace
  statistic, and centered trace statistic, with measurability, `MemLp`, and `Integrable` theorems.
- `ProbabilityTheory.IsIndependentDysonArray`, `ProbabilityTheory.IsCoordIndependentDysonArray`,
  `ProbabilityTheory.HasDysonEntryMoments`, `ProbabilityTheory.HasDysonFourthMoments`,
  `ProbabilityTheory.IsBoundedDysonArray`, `ProbabilityTheory.IsJointDysonEntryArray`,
  `ProbabilityTheory.IsJointCoordIndepDysonArray`, `ProbabilityTheory.HasDysonCrossCovariances`:
  entrywise and coordinate-wise independence, moment matching, uniform boundedness, and temporal
  cross-covariance predicates.

## References

* Jeffrey Kuan, Zhengye Zhou, *Three-dimensional Gaussian fluctuations of spectra of overlapping
  stochastic Wishart matrices*, arXiv:2112.13728 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Quaternion RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Quaternion Borel measurable space and Dyson algebra measurability helpers -/

section DysonMeasurability

/-- Borel measurable space on Hamilton's quaternions `ℍ := Quaternion ℝ`. -/
noncomputable scoped instance instMeasurableSpaceQuaternion : MeasurableSpace ℍ := borel ℍ

/-- Borel-space compatibility on `ℍ`. -/
scoped instance instBorelSpaceQuaternion : BorelSpace ℍ := ⟨rfl⟩

/-- Every Dyson division algebra has second-countable topology via `dysonBasis.repr`. -/
theorem secondCountableTopology_dyson (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] :
    SecondCountableTopology 𝔽 :=
  dysonBasis.repr.toHomeomorph.secondCountableTopology

/-- Every Dyson division algebra is complete via `dysonBasis.repr`. -/
theorem completeSpace_dyson (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] : CompleteSpace 𝔽 :=
  have hemb : IsUniformEmbedding dysonBasis.repr.toLinearEquiv.toEquiv.symm :=
    dysonBasis.repr.toContinuousLinearEquiv.symm.isUniformEmbedding
  (completeSpace_congr hemb).1 inferInstance

/-- Involution `star` is continuous on every Dyson division algebra. -/
theorem continuous_star_dyson (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] :
    Continuous (star : 𝔽 → 𝔽) := by
  refine Isometry.continuous fun x y ↦ ?_
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← star_sub, norm_star_eq]

/-- Star of a measurable `𝔽`-valued map is measurable wrt any domain `σ`-algebra. -/
theorem measurable_star_dyson {Ω 𝔽 : Type*} {mΩ : MeasurableSpace Ω}
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {f : Ω → 𝔽} (hf : Measurable f) : Measurable (fun ω ↦ star (f ω)) :=
  (continuous_star_dyson 𝔽).measurable.comp hf

/-- Product of two measurable `𝔽`-valued maps is measurable wrt any domain `σ`-algebra. -/
theorem measurable_mul_dyson {Ω 𝔽 : Type*} {mΩ : MeasurableSpace Ω}
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {f g : Ω → 𝔽} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω ↦ f ω * g ω) := by
  let _ := secondCountableTopology_dyson 𝔽
  exact hf.mul hg

/-- Scalar multiple of a constant by a measurable real map is measurable wrt any `σ`-algebra. -/
theorem measurable_smul_const_dyson {Ω 𝔽 : Type*} {mΩ : MeasurableSpace Ω}
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {f : Ω → ℝ} (hf : Measurable f) (c : 𝔽) : Measurable (fun ω ↦ f ω • c) := by
  let _ := secondCountableTopology_dyson 𝔽
  exact @Measurable.smul_const _ _ _ _ _ mΩ _ _ _ hf c

/-- Finite sum of measurable `𝔽`-valued maps is measurable wrt any domain `σ`-algebra. -/
theorem measurable_sum_dyson {Ω ι 𝔽 : Type*} {mΩ : MeasurableSpace Ω}
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    (s : Finset ι) {f : ι → Ω → 𝔽} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ ∑ i ∈ s, f i ω) := by
  let _ := secondCountableTopology_dyson 𝔽
  exact Finset.measurable_sum s hf

/-- Pointwise-to-Pi measurability wrt any domain `σ`-algebra `mΩ`. -/
theorem measurable_pi_dyson {Ω ι β : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace β]
    {f : Ω → ι → β} (hf : ∀ i, Measurable (fun ω ↦ f ω i)) : Measurable f :=
  measurable_pi_iff.mpr hf

/-- Ordered product `(List.ofFn fun k ↦ f k ω).prod` of measurable `𝔽`-valued maps is measurable. -/
theorem measurable_list_ofFn_prod_dyson {Ω 𝔽 : Type*} {mΩ : MeasurableSpace Ω}
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {n : ℕ} {f : Fin n → Ω → 𝔽} (hf : ∀ k, Measurable (f k)) :
    Measurable (fun ω ↦ (List.ofFn fun k ↦ f k ω).prod) := by
  induction n with
  | zero => simp [measurable_const]
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    exact measurable_mul_dyson (hf 0) (ih fun k ↦ hf k.succ)

/-- Measurable `𝔽`-valued maps are `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_dyson {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {f : Ω → 𝔽} (hf : Measurable f) : AEStronglyMeasurable f P := by
  let _ := secondCountableTopology_dyson 𝔽
  exact hf.aestronglyMeasurable

/-- If all `dysonBasis` coordinates of `f` are integrable with zero mean, then `∫ ω, f ω ∂P = 0`.
-/
theorem integral_eq_zero_of_integral_dysonBasis_repr {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [DysonDivisionAlgebra 𝔽] {f : Ω → 𝔽}
    (hrepr : ∀ u, Integrable (fun ω ↦ dysonBasis.repr (f ω) u) P ∧
      ∫ ω, dysonBasis.repr (f ω) u ∂P = 0) :
    ∫ ω, f ω ∂P = 0 := by
  let _ := completeSpace_dyson 𝔽
  have hf_eq : f = fun ω ↦ ∑ u : Fin (dysonDim 𝔽), dysonBasis.repr (f ω) u • dysonBasis u := by
    ext1 ω; exact eq_sum_repr_smul_dysonBasis (f ω)
  rw [hf_eq, integral_finsetSum _ fun u _ ↦ (hrepr u).1.smul_const (dysonBasis u)]
  exact Finset.sum_eq_zero fun u _ ↦ by rw [integral_smul_const, (hrepr u).2, zero_smul]

/-- Blockwise functions of a product-indexed independent family `g : α × β → Ω → γ` remain
mutually independent across `a : α`. -/
theorem iIndepFun_block_of_iIndepFun_prod {α β γ δ Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [MeasurableSpace γ] [MeasurableSpace δ]
    {g : α × β → Ω → γ} (hg_ind : iIndepFun g P) (hg_meas : ∀ p, Measurable (g p))
    {F : α → Ω → δ}
    (hF_block : ∀ a, Measurable[TauCeti.Probability.blockSigma g ({a} ×ˢ Set.univ)] (F a)) :
    iIndepFun F P := by
  have hP := hg_ind.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a S ha ih =>
    have hinter : (⋂ i ∈ Finset.cons a S ha, F i ⁻¹' sets i) =
        (F a ⁻¹' sets a) ∩ (⋂ i ∈ S, F i ⁻¹' sets i) := by
      ext ω; simp [Finset.mem_cons]
    rw [hinter, Finset.prod_cons, ← ih fun i hi ↦ hsets i (Finset.mem_cons_of_mem hi)]
    have hdisj : Disjoint ({a} ×ˢ (Set.univ : Set β)) ((S : Set α) ×ˢ Set.univ) := by
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ ⟨hx1, _⟩ ⟨hx2, _⟩
      exact ha (by simpa using hx1 ▸ hx2)
    have hind := TauCeti.Probability.indep_blockSigma_of_disjoint hg_ind hg_meas hdisj
    have hm1 : MeasurableSet[TauCeti.Probability.blockSigma g ({a} ×ˢ Set.univ)]
        (F a ⁻¹' sets a) := hF_block a (hsets a (Finset.mem_cons_self a S))
    have hm2 : MeasurableSet[TauCeti.Probability.blockSigma g ((S : Set α) ×ˢ Set.univ)]
        (⋂ i ∈ S, F i ⁻¹' sets i) := by
      refine MeasurableSet.biInter S.countable_toSet fun i hi ↦ ?_
      have hle : TauCeti.Probability.blockSigma g ({i} ×ˢ Set.univ) ≤
          TauCeti.Probability.blockSigma g ((S : Set α) ×ˢ Set.univ) :=
        TauCeti.Probability.blockSigma_mono (Set.prod_mono (Set.singleton_subset_iff.mpr hi)
          Subset.rfl)
      exact hle _ (hF_block i (hsets i (Finset.mem_cons_of_mem hi)))
    exact (Indep_iff _ _ _).1 hind _ _ hm1 hm2

end DysonMeasurability

/-! ### Overlapping submatrix Wishart models, trace statistics, and integrability -/

section SubmatrixWishart

/-- Extract the `m × n` submatrix `(B ω)_{a, b} = Z (ρ a) (γ b) ω` from an infinite random array
`Z : ℕ → ℕ → Ω → 𝔽` along injective row and column index embeddings `ρ` and `γ`. -/
def submatrixArray {m n : ℕ} {Ω 𝔽 : Type*} (Z : ℕ → ℕ → Ω → 𝔽)
    (ρ : Fin m ↪ ℕ) (γ : Fin n ↪ ℕ) (ω : Ω) : Matrix (Fin m) (Fin n) 𝔽 :=
  Matrix.of fun a b ↦ Z (ρ a) (γ b) ω

theorem submatrixArray_def {m n : ℕ} {Ω 𝔽 : Type*} (Z : ℕ → ℕ → Ω → 𝔽)
    (ρ : Fin m ↪ ℕ) (γ : Fin n ↪ ℕ) (ω : Ω) :
    submatrixArray Z ρ γ ω = Matrix.of fun a b ↦ Z (ρ a) (γ b) ω := rfl

@[simp, grind =]
theorem submatrixArray_apply {m n : ℕ} {Ω 𝔽 : Type*} (Z : ℕ → ℕ → Ω → 𝔽)
    (ρ : Fin m ↪ ℕ) (γ : Fin n ↪ ℕ) (ω : Ω) (a : Fin m) (b : Fin n) :
    submatrixArray Z ρ γ ω a b = Z (ρ a) (γ b) ω := rfl

/-- Real-part `p`-th power trace statistic `dysonRe ((wishartMatrix L B ^ p).trace)`. -/
noncomputable def wishartTraceStat {m n 𝔽 : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [DysonDivisionAlgebra 𝔽] (L : ℝ) (B : Matrix m n 𝔽) (p : ℕ) : ℝ :=
  dysonRe (wishartMatrix L B ^ p).trace

theorem wishartTraceStat_def {m n 𝔽 : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [DysonDivisionAlgebra 𝔽] (L : ℝ) (B : Matrix m n 𝔽) (p : ℕ) :
    wishartTraceStat L B p = dysonRe (wishartMatrix L B ^ p).trace := rfl

@[simp]
theorem wishartTraceStat_zero {m n 𝔽 : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [DysonDivisionAlgebra 𝔽] (L : ℝ) (B : Matrix m n 𝔽) :
    wishartTraceStat L B 0 = (Fintype.card n : ℝ) := by
  rw [wishartTraceStat_def, pow_zero, Matrix.trace_one, ← map_natCast (algebraMap ℝ 𝔽),
    dysonRe_algebraMap]

/-- Centered `p`-th Wishart trace statistic `X - 𝔼[X]` under measure `P`. -/
noncomputable def centeredWishartTraceStat {m n Ω 𝔽 : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [DysonDivisionAlgebra 𝔽] [MeasurableSpace Ω] (P : Measure Ω) (L : ℝ)
    (B : Ω → Matrix m n 𝔽) (p : ℕ) (ω : Ω) : ℝ :=
  wishartTraceStat L (B ω) p - ∫ ω', wishartTraceStat L (B ω') p ∂P

theorem centeredWishartTraceStat_def {m n Ω 𝔽 : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [DysonDivisionAlgebra 𝔽] [MeasurableSpace Ω] (P : Measure Ω) (L : ℝ)
    (B : Ω → Matrix m n 𝔽) (p : ℕ) (ω : Ω) :
    centeredWishartTraceStat P L B p ω =
      wishartTraceStat L (B ω) p - ∫ ω', wishartTraceStat L (B ω') p ∂P := rfl

@[simp]
theorem centeredWishartTraceStat_zero {m n Ω 𝔽 : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L : ℝ) (B : Ω → Matrix m n 𝔽) (ω : Ω) :
    centeredWishartTraceStat P L B 0 ω = 0 := by
  simp [centeredWishartTraceStat_def]

private lemma abs_dysonRe_walk_term_le_sum_pow {m n : ℕ} {𝔽 : Type*} [DysonDivisionAlgebra 𝔽]
    {p : ℕ} (hp : 0 < p) (B : Matrix (Fin m) (Fin n) 𝔽) (a : Fin p → Fin m) (b : Fin p → Fin n) :
    |dysonRe (List.ofFn fun k : Fin (2 * p) ↦
      if k.val % 2 = 0 then star (B (a ⟨k.val / 2, by omega⟩) (b ⟨k.val / 2, by omega⟩))
      else B (a ⟨k.val / 2, by omega⟩) (b ⟨(k.val / 2 + 1) % p, Nat.mod_lt _ hp⟩)).prod| ≤
    ∑ k : Fin (2 * p),
      ‖if k.val % 2 = 0 then B (a ⟨k.val / 2, by omega⟩) (b ⟨k.val / 2, by omega⟩)
       else B (a ⟨k.val / 2, by omega⟩) (b ⟨(k.val / 2 + 1) % p, Nat.mod_lt _ hp⟩)‖ ^ (2 * p) := by
  refine (abs_dysonRe_list_prod_le _).trans ?_
  simp only [List.map_ofFn, List.prod_ofFn, Function.comp_def]
  let g : Fin (2 * p) → ℝ := fun k ↦
    ‖if k.val % 2 = 0 then B (a ⟨k.val / 2, by omega⟩) (b ⟨k.val / 2, by omega⟩)
     else B (a ⟨k.val / 2, by omega⟩) (b ⟨(k.val / 2 + 1) % p, Nat.mod_lt _ hp⟩)‖
  have hnorm :
      (∏ k : Fin (2 * p), ‖if k.val % 2 = 0 then
          star (B (a ⟨k.val / 2, by omega⟩) (b ⟨k.val / 2, by omega⟩))
        else B (a ⟨k.val / 2, by omega⟩) (b ⟨(k.val / 2 + 1) % p, Nat.mod_lt _ hp⟩)‖) =
      ∏ k : Fin (2 * p), g k := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    by_cases hk : k.val % 2 = 0 <;> simp [g, hk, norm_star_eq]
  rw [hnorm]
  have hne : (Finset.univ : Finset (Fin (2 * p))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ g hne
  calc
    ∏ k : Fin (2 * p), g k ≤ ∏ _k : Fin (2 * p), g k₀ := by
        gcongr with k; exact hk₀ k (Finset.mem_univ k)
    _ = g k₀ ^ (2 * p) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∑ k : Fin (2 * p), g k ^ (2 * p) :=
        Finset.single_le_sum (f := fun k ↦ g k ^ (2 * p))
          (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) (Finset.mem_univ k₀)

/-- Measurability of `ω ↦ wishartTraceStat L (submatrixArray Z ρ γ ω) p`. -/
theorem measurable_wishartTraceStat_submatrixArray {m n : ℕ} {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {Z : ℕ → ℕ → Ω → 𝔽} (hZ : ∀ a b, Measurable (Z a b))
    (ρ : Fin m ↪ ℕ) (γ : Fin n ↪ ℕ) (L : ℝ) (p : ℕ) :
    Measurable (fun ω ↦ wishartTraceStat L (submatrixArray Z ρ γ ω) p) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [wishartTraceStat_zero, measurable_const]
  · simp_rw [wishartTraceStat_def, dysonRe_wishartMatrix_pow_trace,
      dysonRe_trace_conjTranspose_mul_self_pow_walk _ hp]
    refine (Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦ ?_).const_mul _
    refine continuous_dysonRe.measurable.comp (measurable_list_ofFn_prod_dyson fun k ↦ ?_)
    split_ifs
    · exact measurable_star_dyson (hZ _ _)
    · exact hZ _ _

/-- Measurability of `centeredWishartTraceStat P L (submatrixArray Z ρ γ) p`. -/
theorem measurable_centeredWishartTraceStat_submatrixArray {m n : ℕ} {Ω 𝔽 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {Z : ℕ → ℕ → Ω → 𝔽} (hZ : ∀ a b, Measurable (Z a b))
    (ρ : Fin m ↪ ℕ) (γ : Fin n ↪ ℕ) (L : ℝ) (p : ℕ) :
    Measurable (centeredWishartTraceStat P L (submatrixArray Z ρ γ) p) :=
  (measurable_wishartTraceStat_submatrixArray hZ ρ γ L p).sub measurable_const

/-- `wishartTraceStat` of a `submatrixArray` is integrable under `L^{2p}` entry moments. -/
theorem integrable_wishartTraceStat_submatrixArray_of_integrable_pow {m n : ℕ} {Ω 𝔽 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽} (hZ : ∀ a b, Measurable (Z a b))
    (p : ℕ) (hint : ∀ a b, Integrable (fun ω ↦ ‖Z a b ω‖ ^ (2 * p)) P)
    (ρ : Fin m ↪ ℕ) (γ : Fin n ↪ ℕ) (L : ℝ) :
    Integrable (fun ω ↦ wishartTraceStat L (submatrixArray Z ρ γ ω) p) P := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [wishartTraceStat_zero]
  · simp_rw [wishartTraceStat_def, dysonRe_wishartMatrix_pow_trace,
      dysonRe_trace_conjTranspose_mul_self_pow_walk _ hp]
    refine (integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ ?_).const_mul _
    have hmeas_term : Measurable (fun ω ↦ dysonRe (List.ofFn fun k : Fin (2 * p) ↦
        if k.val % 2 = 0 then star (submatrixArray Z ρ γ ω (a ⟨k.val / 2, by omega⟩)
            (b ⟨k.val / 2, by omega⟩))
        else submatrixArray Z ρ γ ω (a ⟨k.val / 2, by omega⟩)
          (b ⟨(k.val / 2 + 1) % p, Nat.mod_lt _ hp⟩)).prod) := by
      refine continuous_dysonRe.measurable.comp (measurable_list_ofFn_prod_dyson fun k ↦ ?_)
      split_ifs
      · exact measurable_star_dyson (hZ _ _)
      · exact hZ _ _
    refine Integrable.mono' (integrable_finsetSum Finset.univ fun k _ ↦ ?_)
      hmeas_term.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦
        abs_dysonRe_walk_term_le_sum_pow hp (submatrixArray Z ρ γ ω) a b)
    by_cases hk : k.val % 2 = 0
    · simpa [hk] using hint _ _
    · simpa [hk] using hint _ _

/-- Bounded entries yield `MemLp` of every order `q` for `wishartTraceStat` of a `submatrixArray`.
-/
theorem memLp_wishartTraceStat_submatrixArray_of_bound {m n : ℕ} {Ω 𝔽 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽} (hZ : ∀ a b, Measurable (Z a b))
    {M : ℝ} (hbd : ∀ a b ω, ‖Z a b ω‖ ≤ M) (q : ℝ≥0∞)
    (ρ : Fin m ↪ ℕ) (γ : Fin n ↪ ℕ) (L : ℝ) (p : ℕ) :
    MemLp (fun ω ↦ wishartTraceStat L (submatrixArray Z ρ γ ω) p) q P := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [wishartTraceStat_zero, memLp_const]
  · refine MemLp.of_bound
      (measurable_wishartTraceStat_submatrixArray hZ ρ γ L p).aestronglyMeasurable
      (|L⁻¹ ^ p| * ((m : ℝ) ^ p * (n : ℝ) ^ p * M ^ (2 * p)))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, wishartTraceStat_def, dysonRe_wishartMatrix_pow_trace,
      dysonRe_trace_conjTranspose_mul_self_pow_walk _ hp, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm (a : Fin p → Fin m) :
        |∑ b : Fin p → Fin n, dysonRe (List.ofFn fun k : Fin (2 * p) ↦
          if k.val % 2 = 0 then star (submatrixArray Z ρ γ ω (a ⟨k.val / 2, by omega⟩)
              (b ⟨k.val / 2, by omega⟩))
          else submatrixArray Z ρ γ ω (a ⟨k.val / 2, by omega⟩)
            (b ⟨(k.val / 2 + 1) % p, Nat.mod_lt _ hp⟩)).prod| ≤
          (n : ℝ) ^ p * M ^ (2 * p) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ b : Fin p → Fin n, |dysonRe (List.ofFn fun k : Fin (2 * p) ↦
            if k.val % 2 = 0 then star (submatrixArray Z ρ γ ω (a ⟨k.val / 2, by omega⟩)
                (b ⟨k.val / 2, by omega⟩))
            else submatrixArray Z ρ γ ω (a ⟨k.val / 2, by omega⟩)
              (b ⟨(k.val / 2 + 1) % p, Nat.mod_lt _ hp⟩)).prod|
            ≤ ∑ _b : Fin p → Fin n, M ^ (2 * p) := by
              refine Finset.sum_le_sum fun b _ ↦ (abs_dysonRe_list_prod_le _).trans ?_
              simp only [List.map_ofFn, List.prod_ofFn, Function.comp_def]
              calc
                ∏ k : Fin (2 * p), ‖if k.val % 2 = 0 then
                      star (submatrixArray Z ρ γ ω (a ⟨k.val / 2, by omega⟩)
                        (b ⟨k.val / 2, by omega⟩))
                    else submatrixArray Z ρ γ ω (a ⟨k.val / 2, by omega⟩)
                      (b ⟨(k.val / 2 + 1) % p, Nat.mod_lt _ hp⟩)‖
                    ≤ ∏ _k : Fin (2 * p), M := by
                      gcongr with k; split_ifs
                      · rw [norm_star_eq]; exact hbd _ _ ω
                      · exact hbd _ _ ω
                _ = M ^ (2 * p) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = (n : ℝ) ^ p * M ^ (2 * p) := by simp [Finset.sum_const, Fintype.card_fin]
    calc
      ∑ a : Fin p → Fin m, |∑ b : Fin p → Fin n, dysonRe (List.ofFn fun k : Fin (2 * p) ↦
          if k.val % 2 = 0 then star (submatrixArray Z ρ γ ω (a ⟨k.val / 2, by omega⟩)
              (b ⟨k.val / 2, by omega⟩))
          else submatrixArray Z ρ γ ω (a ⟨k.val / 2, by omega⟩)
            (b ⟨(k.val / 2 + 1) % p, Nat.mod_lt _ hp⟩)).prod|
          ≤ ∑ _a : Fin p → Fin m, (n : ℝ) ^ p * M ^ (2 * p) :=
            Finset.sum_le_sum fun a _ ↦ hterm a
      _ = (m : ℝ) ^ p * ((n : ℝ) ^ p * M ^ (2 * p)) := by simp [Finset.sum_const, Fintype.card_fin]
      _ = (m : ℝ) ^ p * (n : ℝ) ^ p * M ^ (2 * p) := by ring

/-- Bounded entries yield `MemLp` of every order `q` for `centeredWishartTraceStat`. -/
theorem memLp_centeredWishartTraceStat_submatrixArray_of_bound {m n : ℕ} {Ω 𝔽 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽} (hZ : ∀ a b, Measurable (Z a b))
    {M : ℝ} (hbd : ∀ a b ω, ‖Z a b ω‖ ≤ M) (q : ℝ≥0∞)
    (ρ : Fin m ↪ ℕ) (γ : Fin n ↪ ℕ) (L : ℝ) (p : ℕ) :
    MemLp (centeredWishartTraceStat P L (submatrixArray Z ρ γ) p) q P :=
  (memLp_wishartTraceStat_submatrixArray_of_bound hZ hbd q ρ γ L p).sub (memLp_const _)

end SubmatrixWishart

/-! ### Dyson entry moment conditions, independence, and cross-covariance predicates -/

section DysonPredicates

/-- Entrywise mutual independence across `(a, b) ∈ ℕ × ℕ` for a Dyson array `Z`. -/
def IsIndependentDysonArray {Ω 𝔽 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝔽]
    (Z : ℕ → ℕ → Ω → 𝔽) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧ (∀ a b, Measurable (Z a b)) ∧
    iIndepFun (fun (e : ℕ × ℕ) ω ↦ Z e.1 e.2 ω) P

theorem isIndependentDysonArray_iff {Ω 𝔽 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝔽]
    (Z : ℕ → ℕ → Ω → 𝔽) (P : Measure Ω) :
    IsIndependentDysonArray Z P ↔
      IsProbabilityMeasure P ∧ (∀ a b, Measurable (Z a b)) ∧
        iIndepFun (fun (e : ℕ × ℕ) ω ↦ Z e.1 e.2 ω) P := Iff.rfl

/-- Coordinatewise mutual independence across `((a, b), u) ∈ (ℕ × ℕ) × Fin (dysonDim 𝔽)`. -/
def IsCoordIndependentDysonArray {Ω 𝔽 : Type*} [MeasurableSpace Ω] [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] (Z : ℕ → ℕ → Ω → 𝔽) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧ (∀ a b, Measurable (Z a b)) ∧
    iIndepFun (fun (p : (ℕ × ℕ) × Fin (dysonDim 𝔽)) ω ↦
      dysonBasis.repr (Z p.1.1 p.1.2 ω) p.2) P

theorem isCoordIndependentDysonArray_iff {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] (Z : ℕ → ℕ → Ω → 𝔽) (P : Measure Ω) :
    IsCoordIndependentDysonArray Z P ↔
      IsProbabilityMeasure P ∧ (∀ a b, Measurable (Z a b)) ∧
        iIndepFun (fun (p : (ℕ × ℕ) × Fin (dysonDim 𝔽)) ω ↦
          dysonBasis.repr (Z p.1.1 p.1.2 ω) p.2) P := Iff.rfl

/-- Coordinatewise independence implies entrywise independence across `(a, b) ∈ ℕ × ℕ`. -/
theorem IsCoordIndependentDysonArray.isIndependentDysonArray {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {Z : ℕ → ℕ → Ω → 𝔽} {P : Measure Ω} (hZ : IsCoordIndependentDysonArray Z P) :
    IsIndependentDysonArray Z P := by
  rcases hZ with ⟨hP, hm, hind⟩
  refine ⟨hP, hm, ?_⟩
  let g : (ℕ × ℕ) × Fin (dysonDim 𝔽) → Ω → ℝ :=
    fun p ω ↦ dysonBasis.repr (Z p.1.1 p.1.2 ω) p.2
  have hg_meas : ∀ p, Measurable (g p) := fun p ↦
    ((PiLp.continuous_apply 2 _ p.2).comp dysonBasis.repr.continuous).measurable.comp (hm _ _)
  refine iIndepFun_block_of_iIndepFun_prod hind hg_meas fun e ↦ ?_
  have heq : (fun ω ↦ Z e.1 e.2 ω) =
      fun ω ↦ ∑ u : Fin (dysonDim 𝔽), g (e, u) ω • dysonBasis u := by
    ext1 ω; exact eq_sum_repr_smul_dysonBasis (Z e.1 e.2 ω)
  rw [heq]
  exact measurable_sum_dyson Finset.univ fun u _ ↦
    measurable_smul_const_dyson
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := g) (i := (e, u))
        (S := {e} ×ˢ Set.univ) (by simp))
      (dysonBasis u)

/-- Standardized Dyson entry moment conditions (`𝔼 Z^{(u)} = 0`, `𝔼 (Z^{(u)})^2 = 1/β`,
and uniform `L^{4+ε}` moment bound `M`). -/
def HasDysonEntryMoments {Ω 𝔽 : Type*} [MeasurableSpace Ω] [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] (Z : ℕ → ℕ → Ω → 𝔽) (P : Measure Ω) (ε M : ℝ) : Prop :=
  0 < ε ∧ 0 ≤ M ∧ (∀ a b, Measurable (Z a b)) ∧
  (∀ a b u, Integrable (fun ω ↦ dysonBasis.repr (Z a b ω) u) P ∧
    ∫ ω, dysonBasis.repr (Z a b ω) u ∂P = 0) ∧
  (∀ a b u, Integrable (fun ω ↦ (dysonBasis.repr (Z a b ω) u) ^ 2) P ∧
    ∫ ω, (dysonBasis.repr (Z a b ω) u) ^ 2 ∂P = 1 / (dysonDim 𝔽 : ℝ)) ∧
  (∀ a b, Integrable (fun ω ↦ ‖Z a b ω‖ ^ (4 + ε)) P ∧
    ∫ ω, ‖Z a b ω‖ ^ (4 + ε) ∂P ≤ M)

theorem hasDysonEntryMoments_iff {Ω 𝔽 : Type*} [MeasurableSpace Ω] [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] (Z : ℕ → ℕ → Ω → 𝔽) (P : Measure Ω) (ε M : ℝ) :
    HasDysonEntryMoments Z P ε M ↔
      0 < ε ∧ 0 ≤ M ∧ (∀ a b, Measurable (Z a b)) ∧
      (∀ a b u, Integrable (fun ω ↦ dysonBasis.repr (Z a b ω) u) P ∧
        ∫ ω, dysonBasis.repr (Z a b ω) u ∂P = 0) ∧
      (∀ a b u, Integrable (fun ω ↦ (dysonBasis.repr (Z a b ω) u) ^ 2) P ∧
        ∫ ω, (dysonBasis.repr (Z a b ω) u) ^ 2 ∂P = 1 / (dysonDim 𝔽 : ℝ)) ∧
      (∀ a b, Integrable (fun ω ↦ ‖Z a b ω‖ ^ (4 + ε)) P ∧
        ∫ ω, ‖Z a b ω‖ ^ (4 + ε) ∂P ≤ M) := Iff.rfl

theorem HasDysonEntryMoments.integral_entry_eq_zero {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽} {P : Measure Ω}
    {ε M : ℝ} (hZ : HasDysonEntryMoments Z P ε M) (a b : ℕ) : ∫ ω, Z a b ω ∂P = 0 :=
  integral_eq_zero_of_integral_dysonBasis_repr (hZ.2.2.2.1 a b)

theorem HasDysonEntryMoments.integrable_norm_sq {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽} {P : Measure Ω}
    {ε M : ℝ} (hZ : HasDysonEntryMoments Z P ε M) (a b : ℕ) :
    Integrable (fun ω ↦ ‖Z a b ω‖ ^ 2) P := by
  simp_rw [norm_sq_eq_sum_sq_repr]
  exact integrable_finsetSum _ fun u _ ↦ (hZ.2.2.2.2.1 a b u).1

theorem HasDysonEntryMoments.integral_norm_sq_eq_one {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽} {P : Measure Ω}
    {ε M : ℝ} (hZ : HasDysonEntryMoments Z P ε M) (a b : ℕ) :
    ∫ ω, ‖Z a b ω‖ ^ 2 ∂P = 1 := by
  simp_rw [norm_sq_eq_sum_sq_repr]
  rw [integral_finsetSum _ fun u _ ↦ (hZ.2.2.2.2.1 a b u).1]
  simp_rw [fun u ↦ (hZ.2.2.2.2.1 a b u).2]
  have hdim : (dysonDim 𝔽 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (dysonDim_pos 𝔽).ne'
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim]

theorem HasDysonEntryMoments.integrable_norm_pow_four {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {Z : ℕ → ℕ → Ω → 𝔽} {P : Measure Ω} [IsFiniteMeasure P] {ε M : ℝ}
    (hZ : HasDysonEntryMoments Z P ε M) (a b : ℕ) :
    Integrable (fun ω ↦ ‖Z a b ω‖ ^ 4) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖Z a b ω‖ ^ 4) P :=
    ((continuous_norm.pow 4).measurable.comp (hZ.2.2.1 a b)).aestronglyMeasurable
  refine ((integrable_const (1 : ℝ)).add (hZ.2.2.2.2.2 a b).1).mono' hmeas
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
  dsimp only [Pi.add_apply]
  by_cases h1 : ‖Z a b ω‖ ≤ 1
  · linarith [pow_le_one₀ (norm_nonneg (Z a b ω)) h1 (n := 4),
      Real.rpow_nonneg (norm_nonneg (Z a b ω)) (4 + ε)]
  · push Not at h1
    have h4 : ‖Z a b ω‖ ^ 4 ≤ ‖Z a b ω‖ ^ (4 + ε) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num; linarith [hZ.1])
    linarith

/-- Fourth-moment Gaussian matching on a Dyson array: `𝔼 (Z^{(u)})^4 = 3 / β²` and
`𝔼 |Z|^4 = 1 + 2 / β`. -/
def HasDysonFourthMoments {Ω 𝔽 : Type*} [MeasurableSpace Ω] [DysonDivisionAlgebra 𝔽]
    (Z : ℕ → ℕ → Ω → 𝔽) (P : Measure Ω) : Prop :=
  (∀ a b u, Integrable (fun ω ↦ (dysonBasis.repr (Z a b ω) u) ^ 4) P ∧
    ∫ ω, (dysonBasis.repr (Z a b ω) u) ^ 4 ∂P = 3 / (dysonDim 𝔽 : ℝ) ^ 2) ∧
  (∀ a b, Integrable (fun ω ↦ ‖Z a b ω‖ ^ 4) P ∧
    ∫ ω, ‖Z a b ω‖ ^ 4 ∂P = 1 + 2 / (dysonDim 𝔽 : ℝ))

theorem hasDysonFourthMoments_iff {Ω 𝔽 : Type*} [MeasurableSpace Ω] [DysonDivisionAlgebra 𝔽]
    (Z : ℕ → ℕ → Ω → 𝔽) (P : Measure Ω) :
    HasDysonFourthMoments Z P ↔
      (∀ a b u, Integrable (fun ω ↦ (dysonBasis.repr (Z a b ω) u) ^ 4) P ∧
        ∫ ω, (dysonBasis.repr (Z a b ω) u) ^ 4 ∂P = 3 / (dysonDim 𝔽 : ℝ) ^ 2) ∧
      (∀ a b, Integrable (fun ω ↦ ‖Z a b ω‖ ^ 4) P ∧
        ∫ ω, ‖Z a b ω‖ ^ 4 ∂P = 1 + 2 / (dysonDim 𝔽 : ℝ)) := Iff.rfl

/-- Coordinatewise independence with `Var = 1/β` and `𝔼[(Z^{(u)})^4] = 3/β²` yields
`𝔼[‖Z‖^4] = 1 + 2/β`. -/
theorem IsCoordIndependentDysonArray.hasDysonFourthMoments_of_coord {Ω 𝔽 : Type*}
    [MeasurableSpace Ω] [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {Z : ℕ → ℕ → Ω → 𝔽} {P : Measure Ω} (hInd : IsCoordIndependentDysonArray Z P)
    (hvar : ∀ a b u, Integrable (fun ω ↦ (dysonBasis.repr (Z a b ω) u) ^ 2) P ∧
      ∫ ω, (dysonBasis.repr (Z a b ω) u) ^ 2 ∂P = 1 / (dysonDim 𝔽 : ℝ))
    (h4 : ∀ a b u, Integrable (fun ω ↦ (dysonBasis.repr (Z a b ω) u) ^ 4) P ∧
      ∫ ω, (dysonBasis.repr (Z a b ω) u) ^ 4 ∂P = 3 / (dysonDim 𝔽 : ℝ) ^ 2) :
    HasDysonFourthMoments Z P := by
  refine ⟨h4, fun a b ↦ ?_⟩
  have hm : ∀ u, Measurable (fun ω ↦ dysonBasis.repr (Z a b ω) u) := fun u ↦
    ((PiLp.continuous_apply 2 _ u).comp dysonBasis.repr.continuous).measurable.comp
      (hInd.2.1 a b)
  have hprod_int (u v : Fin (dysonDim 𝔽)) :
      Integrable (fun ω ↦ (dysonBasis.repr (Z a b ω) u) ^ 2 *
        (dysonBasis.repr (Z a b ω) v) ^ 2) P := by
    by_cases huv : u = v
    · subst huv
      simpa only [show ∀ x : ℝ, x ^ 2 * x ^ 2 = x ^ 4 from fun x ↦ by ring] using (h4 a b u).1
    · have hind : IndepFun (fun ω ↦ (dysonBasis.repr (Z a b ω) u) ^ 2)
          (fun ω ↦ (dysonBasis.repr (Z a b ω) v) ^ 2) P :=
        (hInd.2.2.indepFun (i := ((a, b), u)) (j := ((a, b), v)) (by simp [huv])).comp
          (continuous_pow 2).measurable (continuous_pow 2).measurable
      exact hind.integrable_mul (hvar a b u).1 (hvar a b v).1
  have hpow4_eq : (fun ω ↦ ‖Z a b ω‖ ^ 4) = fun ω ↦
      ∑ u : Fin (dysonDim 𝔽), ∑ v : Fin (dysonDim 𝔽),
        (dysonBasis.repr (Z a b ω) u) ^ 2 * (dysonBasis.repr (Z a b ω) v) ^ 2 := by
    ext1 ω
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, norm_sq_eq_sum_sq_repr, sq, Finset.sum_mul_sum]
  have hint4 : Integrable (fun ω ↦ ‖Z a b ω‖ ^ 4) P := by
    rw [hpow4_eq]
    exact integrable_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun v _ ↦ hprod_int u v
  refine ⟨hint4, ?_⟩
  rw [hpow4_eq, integral_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun v _ ↦ hprod_int u v]
  have hterm (u v : Fin (dysonDim 𝔽)) :
      ∫ ω, (dysonBasis.repr (Z a b ω) u) ^ 2 * (dysonBasis.repr (Z a b ω) v) ^ 2 ∂P =
        if u = v then 3 / (dysonDim 𝔽 : ℝ) ^ 2 else 1 / (dysonDim 𝔽 : ℝ) ^ 2 := by
    by_cases huv : u = v
    · subst huv
      simp only [ite_true, show ∀ x : ℝ, x ^ 2 * x ^ 2 = x ^ 4 from fun x ↦ by ring]
      exact (h4 a b u).2
    · simp only [huv, ite_false]
      have hind : IndepFun (fun ω ↦ (dysonBasis.repr (Z a b ω) u) ^ 2)
          (fun ω ↦ (dysonBasis.repr (Z a b ω) v) ^ 2) P :=
        (hInd.2.2.indepFun (i := ((a, b), u)) (j := ((a, b), v)) (by simp [huv])).comp
          (continuous_pow 2).measurable (continuous_pow 2).measurable
      rw [hind.integral_fun_mul_eq_mul_integral ((hm u).pow_const 2).aestronglyMeasurable
        ((hm v).pow_const 2).aestronglyMeasurable, (hvar a b u).2, (hvar a b v).2]
      ring
  trans ∑ u : Fin (dysonDim 𝔽), ∑ v : Fin (dysonDim 𝔽),
      ∫ ω, (dysonBasis.repr (Z a b ω) u) ^ 2 * (dysonBasis.repr (Z a b ω) v) ^ 2 ∂P
  · exact Finset.sum_congr rfl fun u _ ↦ integral_finsetSum _ fun v _ ↦ hprod_int u v
  simp_rw [hterm]
  have hdim_ne : (dysonDim 𝔽 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (dysonDim_pos 𝔽).ne'
  have hrow (u : Fin (dysonDim 𝔽)) :
      ∑ v : Fin (dysonDim 𝔽),
        (if u = v then 3 / (dysonDim 𝔽 : ℝ) ^ 2 else 1 / (dysonDim 𝔽 : ℝ) ^ 2) =
      ((dysonDim 𝔽 : ℝ) + 2) / (dysonDim 𝔽 : ℝ) ^ 2 := by
    have hsplit (v : Fin (dysonDim 𝔽)) :
        (if u = v then 3 / (dysonDim 𝔽 : ℝ) ^ 2 else 1 / (dysonDim 𝔽 : ℝ) ^ 2) =
        1 / (dysonDim 𝔽 : ℝ) ^ 2 +
          if v = u then 2 / (dysonDim 𝔽 : ℝ) ^ 2 else 0 := by
      by_cases hvu : v = u
      · subst hvu; simp; ring
      · simp [hvu, Ne.symm hvu]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp [hdim_ne]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hdim_ne]

/-- Uniformly bounded Dyson array (`∀ a b ω, ‖Z a b ω‖ ≤ B`). -/
def IsBoundedDysonArray {Ω 𝔽 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝔽] [Norm 𝔽]
    (Z : ℕ → ℕ → Ω → 𝔽) (B : ℝ) : Prop :=
  0 ≤ B ∧ (∀ a b, Measurable (Z a b)) ∧ (∀ a b ω, ‖Z a b ω‖ ≤ B)

theorem isBoundedDysonArray_iff {Ω 𝔽 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝔽] [Norm 𝔽]
    (Z : ℕ → ℕ → Ω → 𝔽) (B : ℝ) :
    IsBoundedDysonArray Z B ↔ 0 ≤ B ∧ (∀ a b, Measurable (Z a b)) ∧ (∀ a b ω, ‖Z a b ω‖ ≤ B) :=
  Iff.rfl

/-- Joint entrywise independence across `(a, b) ∈ ℕ × ℕ` for an indexed family of Dyson arrays. -/
def IsJointDysonEntryArray {ι Ω 𝔽 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝔽]
    (Z : ι → ℕ → ℕ → Ω → 𝔽) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧ (∀ i a b, Measurable (Z i a b)) ∧
    iIndepFun (fun (e : ℕ × ℕ) ω i ↦ Z i e.1 e.2 ω) P

theorem isJointDysonEntryArray_iff {ι Ω 𝔽 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝔽]
    (Z : ι → ℕ → ℕ → Ω → 𝔽) (P : Measure Ω) :
    IsJointDysonEntryArray Z P ↔
      IsProbabilityMeasure P ∧ (∀ i a b, Measurable (Z i a b)) ∧
        iIndepFun (fun (e : ℕ × ℕ) ω i ↦ Z i e.1 e.2 ω) P := Iff.rfl

theorem IsJointDysonEntryArray.isIndependentDysonArray {ι Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝔽] {Z : ι → ℕ → ℕ → Ω → 𝔽} {P : Measure Ω}
    (hZ : IsJointDysonEntryArray Z P) (i : ι) : IsIndependentDysonArray (Z i) P :=
  ⟨hZ.1, hZ.2.1 i, hZ.2.2.comp (fun _ f ↦ f i) fun _ ↦ measurable_pi_apply i⟩

/-- Joint coordinatewise process independence across `((a, b), u)` for an indexed family `Z`. -/
def IsJointCoordIndepDysonArray {ι Ω 𝔽 : Type*} [MeasurableSpace Ω] [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] (Z : ι → ℕ → ℕ → Ω → 𝔽) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧ (∀ i a b, Measurable (Z i a b)) ∧
    iIndepFun (fun (p : (ℕ × ℕ) × Fin (dysonDim 𝔽)) ω i ↦
      dysonBasis.repr (Z i p.1.1 p.1.2 ω) p.2) P

theorem isJointCoordIndepDysonArray_iff {ι Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] (Z : ι → ℕ → ℕ → Ω → 𝔽) (P : Measure Ω) :
    IsJointCoordIndepDysonArray Z P ↔
      IsProbabilityMeasure P ∧ (∀ i a b, Measurable (Z i a b)) ∧
        iIndepFun (fun (p : (ℕ × ℕ) × Fin (dysonDim 𝔽)) ω i ↦
          dysonBasis.repr (Z i p.1.1 p.1.2 ω) p.2) P := Iff.rfl

theorem IsJointCoordIndepDysonArray.isJointDysonEntryArray {ι Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {Z : ι → ℕ → ℕ → Ω → 𝔽} {P : Measure Ω} (hZ : IsJointCoordIndepDysonArray Z P) :
    IsJointDysonEntryArray Z P := by
  rcases hZ with ⟨hP, hm, hind⟩
  refine ⟨hP, hm, ?_⟩
  let g : (ℕ × ℕ) × Fin (dysonDim 𝔽) → Ω → (ι → ℝ) :=
    fun p ω i ↦ dysonBasis.repr (Z i p.1.1 p.1.2 ω) p.2
  have hg_meas : ∀ p, Measurable (g p) := fun p ↦ measurable_pi_iff.mpr fun i ↦
    ((PiLp.continuous_apply 2 _ p.2).comp dysonBasis.repr.continuous).measurable.comp (hm i _ _)
  refine iIndepFun_block_of_iIndepFun_prod hind hg_meas fun e ↦ ?_
  refine measurable_pi_dyson fun i ↦ ?_
  have heq : (fun ω ↦ Z i e.1 e.2 ω) =
      fun ω ↦ ∑ u : Fin (dysonDim 𝔽), g (e, u) ω i • dysonBasis u := by
    ext1 ω; exact eq_sum_repr_smul_dysonBasis (Z i e.1 e.2 ω)
  rw [heq]
  exact measurable_sum_dyson Finset.univ fun u _ ↦
    measurable_smul_const_dyson
      ((measurable_pi_apply i).comp
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := g)
          (i := (e, u)) (S := {e} ×ˢ Set.univ) (by simp)))
      (dysonBasis u)

/-- Cross-covariance hypothesis across times/submatrices `i, j : ι`:
`𝔼[‖Z_i‖² ‖Z_j‖²] = c₂ i j` and `𝔼[Z_i^{(u)} Z_j^{(v)}] = δ_{uv} ρ i j u / β`. -/
def HasDysonCrossCovariances {ι Ω 𝔽 : Type*} [MeasurableSpace Ω] [DysonDivisionAlgebra 𝔽]
    (Z : ι → ℕ → ℕ → Ω → 𝔽) (P : Measure Ω) (c₂ : ι → ι → ℝ)
    (ρ : ι → ι → Fin (dysonDim 𝔽) → ℝ) : Prop :=
  (∀ i j a b, Integrable (fun ω ↦ ‖Z i a b ω‖ ^ 2 * ‖Z j a b ω‖ ^ 2) P ∧
    ∫ ω, ‖Z i a b ω‖ ^ 2 * ‖Z j a b ω‖ ^ 2 ∂P = c₂ i j) ∧
  (∀ i j a b u v,
    Integrable (fun ω ↦ dysonBasis.repr (Z i a b ω) u * dysonBasis.repr (Z j a b ω) v) P ∧
    ∫ ω, dysonBasis.repr (Z i a b ω) u * dysonBasis.repr (Z j a b ω) v ∂P =
      if u = v then ρ i j u / (dysonDim 𝔽 : ℝ) else 0)

theorem hasDysonCrossCovariances_iff {ι Ω 𝔽 : Type*} [MeasurableSpace Ω] [DysonDivisionAlgebra 𝔽]
    (Z : ι → ℕ → ℕ → Ω → 𝔽) (P : Measure Ω) (c₂ : ι → ι → ℝ)
    (ρ : ι → ι → Fin (dysonDim 𝔽) → ℝ) :
    HasDysonCrossCovariances Z P c₂ ρ ↔
      (∀ i j a b, Integrable (fun ω ↦ ‖Z i a b ω‖ ^ 2 * ‖Z j a b ω‖ ^ 2) P ∧
        ∫ ω, ‖Z i a b ω‖ ^ 2 * ‖Z j a b ω‖ ^ 2 ∂P = c₂ i j) ∧
      (∀ i j a b u v,
        Integrable (fun ω ↦ dysonBasis.repr (Z i a b ω) u * dysonBasis.repr (Z j a b ω) v) P ∧
        ∫ ω, dysonBasis.repr (Z i a b ω) u * dysonBasis.repr (Z j a b ω) v ∂P =
          if u = v then ρ i j u / (dysonDim 𝔽 : ℝ) else 0) := Iff.rfl

end DysonPredicates

end ProbabilityTheory
