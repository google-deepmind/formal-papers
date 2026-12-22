module

public import PaperLib.Analysis.Subadditive.PositiveFekete
public import PaperLib.InformationTheory.Entropy.GraphEntropy.OrProduct
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Probabilistic Graphs, Mixture Laws, and Chromatic Entropy

Finite probabilistic graphs $(G, P)$ on Mathlib's `SimpleGraph` and `PMF`, probability-preserving
graph isomorphisms (`SimpleGraph.IsProbIso`), mixture and fiber-conditional `PMF`s on sigma types
(`PMF.sigmaMix`, `PMF.sigmaCond`), base-$2$ chromatic entropy
(`InformationTheory.chromaticEntropy`), concavity of Shannon entropy over finite mixtures,
OR-product subadditivity with Fekete convergence, and the chromatic entropy of disjoint unions of
probabilistically isomorphic components.

## Main declarations

- `PMF.sigmaMix`, `PMF.sigmaMix_def`, `PMF.sigmaMix_apply`, `PMF.map_fst_sigmaMix`,
  `PMF.map_snd_sigmaMix_const`, `PMF.sigmaCond`, `PMF.sigmaCond_def`, `PMF.sigmaCond_apply`,
  `PMF.sigmaMix_sigmaCond`.
- `SimpleGraph.IsProbIso`, `SimpleGraph.isProbIso_def`, `SimpleGraph.isProbIso_iff`,
  `SimpleGraph.IsProbIso.refl`, `SimpleGraph.IsProbIso.symm`, `SimpleGraph.IsProbIso.trans`,
  `SimpleGraph.Iso.isProbIso_map`.
- `InformationTheory.pmfEntropyBase_two_eq`, `InformationTheory.pmfEntropyBase_le_logb_card`,
  `InformationTheory.pmfEntropyBase_map_le`, `InformationTheory.pmfEntropyBase_map_eq_iff`,
  `InformationTheory.pmfEntropyBase_map_of_injective`, `InformationTheory.pmfEntropyBase_prod`,
  `InformationTheory.sum_mul_pmfEntropyBase_le_mix`.
- `InformationTheory.chromaticEntropy`, `InformationTheory.chromaticEntropy_def`,
  `InformationTheory.exists_coloring_eq_chromaticEntropy`, `InformationTheory.chromaticEntropy_le`,
  `InformationTheory.chromaticEntropy_le_of_finset`,
  `InformationTheory.chromaticEntropy_nonneg`,
  `InformationTheory.chromaticEntropy_le_pmfEntropyBase`,
  `InformationTheory.chromaticEntropy_le_logb_card`, `InformationTheory.chromaticEntropy_bot`,
  `InformationTheory.chromaticEntropy_top`, `InformationTheory.chromaticEntropy_pure`,
  `InformationTheory.chromaticEntropy_comap_top`,
  `InformationTheory.chromaticEntropy_eq_of_isProbIso`,
  `InformationTheory.chromaticEntropy_map_iso`,
  `InformationTheory.chromaticEntropy_orProd_le`, `InformationTheory.chromaticEntropy_piOrProd_le`,
  `InformationTheory.subadditive_chromaticEntropy_orPow`,
  `InformationTheory.posSubadditive_chromaticEntropy_orPow`,
  `InformationTheory.tendsto_chromaticEntropy_orPow_div`,
  `InformationTheory.chromaticEntropy_disjointUnion_of_isProbIso`,
  `InformationTheory.chromaticEntropy_disjointUnion_of_isProbIso_all`.

## References

* Nicolas Charpenay, Maël le Treust, Aline Roumy, *Optimal Zero-Error Coding for Computing under
  Pairwise Shared Side Information*, arXiv:2211.03649 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset Function Set

namespace PMF

section SigmaMixtures

variable {ι α : Type*}

private lemma tsum_sigma_eq {W : ι → Type*} (f : (Σ i, W i) → ℝ≥0∞) :
    (∑' p : Σ i, W i, f p) = ∑' i : ι, ∑' w : W i, f ⟨i, w⟩ :=
  tsum_sigma' f

/-- Mixture probability mass function `q ⋉ p` on `Σ i, W i` assigning mass `q i * p i w` to
`⟨i, w⟩`. -/
def sigmaMix {W : ι → Type*} (q : PMF ι) (p : ∀ i, PMF (W i)) : PMF (Σ i, W i) :=
  q.bind fun i ↦ (p i).map (Sigma.mk i)

/-- Definitional unfolding of `PMF.sigmaMix`. -/
lemma sigmaMix_def {W : ι → Type*} (q : PMF ι) (p : ∀ i, PMF (W i)) :
    sigmaMix q p = q.bind fun i ↦ (p i).map (Sigma.mk i) := rfl

/-- Pointwise evaluation of `PMF.sigmaMix q p` at `⟨i, w⟩`. -/
@[simp, grind =] lemma sigmaMix_apply {W : ι → Type*} (q : PMF ι) (p : ∀ i, PMF (W i))
    (z : Σ i, W i) : sigmaMix q p z = q z.1 * p z.1 z.2 := by
  classical
  rcases z with ⟨i, w⟩
  rw [sigmaMix_def, PMF.bind_apply, tsum_eq_single i]
  · rw [PMF.map_apply, tsum_eq_single w]
    · simp
    · intro w' hw'; simp [hw'.symm]
  · intro j hj
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun w' ↦ by simp [hj.symm], mul_zero]

/-- The first-coordinate marginal of `PMF.sigmaMix q p` is `q`. -/
@[simp] lemma map_fst_sigmaMix {W : ι → Type*} (q : PMF ι) (p : ∀ i, PMF (W i)) :
    (sigmaMix q p).map Sigma.fst = q := by
  classical
  ext i
  rw [PMF.map_apply, tsum_sigma_eq, tsum_eq_single i]
  · simp [ENNReal.tsum_mul_left, (p i).tsum_coe]
  · intro j hj
    exact tsum_eq_zero_iff.mpr fun w ↦ by simp [Ne.symm hj]

/-- Mapping a homogeneous mixture `PMF.sigmaMix q (fun _ ↦ p)` along `Sigma.snd` yields `p`. -/
@[simp] lemma map_snd_sigmaMix_const (q : PMF ι) (p : PMF α) :
    (sigmaMix q (fun _ : ι ↦ p)).map Sigma.snd = p := by
  classical
  ext a
  rw [PMF.map_apply, tsum_sigma_eq]
  have hrow : ∀ i : ι, (∑' w : α, if a = w then sigmaMix q (fun _ ↦ p) ⟨i, w⟩ else 0) =
      q i * p a := fun i ↦ by
    rw [tsum_eq_single a]
    · simp
    · intro w hw; simp [Ne.symm hw]
  simp_rw [hrow, ENNReal.tsum_mul_right, q.tsum_coe, one_mul]

/-- The marginal mass of `p : PMF (Σ i, W i)` on fiber `i` equals `∑' w, p ⟨i, w⟩`. -/
lemma map_fst_apply_eq_tsum {W : ι → Type*} (p : PMF (Σ i, W i)) (i : ι) :
    p.map Sigma.fst i = ∑' w : W i, p ⟨i, w⟩ := by
  classical
  rw [PMF.map_apply, tsum_sigma_eq, tsum_eq_single i]
  · exact tsum_congr fun w ↦ by simp
  · intro j hj; exact tsum_eq_zero_iff.mpr fun w ↦ by simp [Ne.symm hj]

/-- Fiber conditional `PMF` on `W i` of a joint distribution `p : PMF (Σ j, W j)` when
`p.map Sigma.fst i ≠ 0`. -/
def sigmaCond {W : ι → Type*} (p : PMF (Σ j, W j)) (i : ι) (hi : p.map Sigma.fst i ≠ 0) :
    PMF (W i) :=
  ⟨fun w ↦ p ⟨i, w⟩ * (p.map Sigma.fst i)⁻¹, CompleteLattice.summable.hasSum_iff.2 <| by
    rw [ENNReal.tsum_mul_right, ← map_fst_apply_eq_tsum p i,
      ENNReal.mul_inv_cancel hi ((p.map Sigma.fst).apply_ne_top i)]⟩

/-- Definitional unfolding of `PMF.sigmaCond`. -/
lemma sigmaCond_def {W : ι → Type*} (p : PMF (Σ j, W j)) (i : ι) (hi : p.map Sigma.fst i ≠ 0) :
    (p.sigmaCond i hi : W i → ℝ≥0∞) = fun w ↦ p ⟨i, w⟩ * (p.map Sigma.fst i)⁻¹ := rfl

/-- Pointwise evaluation of `PMF.sigmaCond`. -/
@[simp, grind =] lemma sigmaCond_apply {W : ι → Type*} (p : PMF (Σ j, W j)) (i : ι)
    (hi : p.map Sigma.fst i ≠ 0) (w : W i) :
    p.sigmaCond i hi w = p ⟨i, w⟩ * (p.map Sigma.fst i)⁻¹ := rfl

/-- Disintegrating `p : PMF (Σ i, W i)` into its marginal `p.map Sigma.fst` and fiber conditionals
recovers `p`. -/
theorem sigmaMix_sigmaCond {W : ι → Type*} (p : PMF (Σ i, W i)) (p₀ : ∀ i, PMF (W i)) :
    sigmaMix (p.map Sigma.fst)
        (fun i ↦ by classical exact if hi : p.map Sigma.fst i ≠ 0 then p.sigmaCond i hi else p₀ i) =
      p := by
  classical
  ext ⟨i, w⟩
  rw [sigmaMix_apply]
  by_cases hi : p.map Sigma.fst i = 0
  · have hp0 : p ⟨i, w⟩ = 0 := by
      have hle : p ⟨i, w⟩ ≤ ∑' w' : W i, p ⟨i, w'⟩ := le_tsum (fun w' ↦ p ⟨i, w'⟩) w
      rw [← map_fst_apply_eq_tsum p i, hi] at hle
      exact le_antisymm hle zero_le
    simp [hi, hp0]
  · simp only [dite_eq_left hi, sigmaCond_apply]
    rw [mul_left_comm, ENNReal.mul_inv_cancel hi ((p.map Sigma.fst).apply_ne_top i), mul_one]

end SigmaMixtures

end PMF

namespace SimpleGraph

section ProbIso

variable {V V₁ V₂ V₃ : Type*}

/-- Probabilistic graph isomorphism between `(G₁, p₁)` and `(G₂, p₂)`: there exists a graph
isomorphism `e : G₁ ≃g G₂` preserving vertex probabilities `p₂ (e v) = p₁ v`. -/
def IsProbIso (G₁ : SimpleGraph V₁) (p₁ : PMF V₁) (G₂ : SimpleGraph V₂) (p₂ : PMF V₂) : Prop :=
  ∃ e : G₁ ≃g G₂, ∀ v : V₁, p₂ (e v) = p₁ v

/-- Definitional unfolding of `SimpleGraph.IsProbIso`. -/
lemma isProbIso_def (G₁ : SimpleGraph V₁) (p₁ : PMF V₁) (G₂ : SimpleGraph V₂) (p₂ : PMF V₂) :
    IsProbIso G₁ p₁ G₂ p₂ = (∃ e : G₁ ≃g G₂, ∀ v : V₁, p₂ (e v) = p₁ v) := rfl

/-- Equivalence characterization of `SimpleGraph.IsProbIso` in terms of `PMF.map`. -/
theorem isProbIso_iff (G₁ : SimpleGraph V₁) (p₁ : PMF V₁) (G₂ : SimpleGraph V₂) (p₂ : PMF V₂) :
    IsProbIso G₁ p₁ G₂ p₂ ↔ ∃ e : G₁ ≃g G₂, p₁.map e = p₂ := by
  classical
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, ?_⟩
    ext w
    rw [PMF.map_apply, tsum_eq_single (e.symm w)]
    · simp only [e.apply_symm_apply, ↓reduceIte]
      exact (he (e.symm w)).symm.trans (by simp)
    · intro v hv
      have hne : w ≠ e v := fun h ↦ hv (e.eq_symm_apply.mpr h.symm)
      simp [hne]
  · rintro ⟨e, he⟩
    refine ⟨e, fun v ↦ ?_⟩
    rw [← he, PMF.map_apply, tsum_eq_single v]
    · simp
    · intro u hu
      exact ite_eq_right_iff.mpr fun h ↦ absurd (e.injective h.symm) hu

/-- Reflexivity of `SimpleGraph.IsProbIso`. -/
theorem IsProbIso.refl (G : SimpleGraph V) (p : PMF V) : IsProbIso G p G p :=
  ⟨Iso.refl, fun _ ↦ rfl⟩

/-- Symmetry of `SimpleGraph.IsProbIso`. -/
theorem IsProbIso.symm {G₁ : SimpleGraph V₁} {p₁ : PMF V₁} {G₂ : SimpleGraph V₂} {p₂ : PMF V₂}
    (h : IsProbIso G₁ p₁ G₂ p₂) : IsProbIso G₂ p₂ G₁ p₁ := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun w ↦ by rw [← he (e.symm w), e.apply_symm_apply]⟩

/-- Transitivity of `SimpleGraph.IsProbIso`. -/
theorem IsProbIso.trans {G₁ : SimpleGraph V₁} {p₁ : PMF V₁} {G₂ : SimpleGraph V₂} {p₂ : PMF V₂}
    {G₃ : SimpleGraph V₃} {p₃ : PMF V₃} (h₁ : IsProbIso G₁ p₁ G₂ p₂)
    (h₂ : IsProbIso G₂ p₂ G₃ p₃) : IsProbIso G₁ p₁ G₃ p₃ := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  exact ⟨e₁.trans e₂, fun v ↦ by simpa [he₂] using he₁ v⟩

/-- Pushforward of `p₁` along a graph isomorphism `e : G₁ ≃g G₂` yields a probabilistically
isomorphic graph `(G₂, p₁.map e)`. -/
theorem Iso.isProbIso_map {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    (p₁ : PMF V₁) : IsProbIso G₁ p₁ G₂ (p₁.map e) :=
  (isProbIso_iff G₁ p₁ G₂ (p₁.map e)).mpr ⟨e, rfl⟩

end ProbIso

end SimpleGraph

namespace InformationTheory

/-! ### 1. Base-2 Shannon Entropy APIs and Mixture Concavity -/

section BaseTwoEntropy

variable {X Y ι : Type*}

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- Relates `pmfEntropyBase 2 p` to `pmfShannonEntropyReal p`. -/
theorem pmfEntropyBase_two_eq [Fintype X] (p : PMF X) :
    pmfEntropyBase 2 p = pmfShannonEntropyReal p / Real.log 2 := by
  rw [pmfEntropyBase_def, pmfShannonEntropyReal_def, Nat.cast_ofNat]

/-- Cardinality upper bound `pmfEntropyBase 2 p ≤ Real.logb 2 (Fintype.card X)`. -/
theorem pmfEntropyBase_le_logb_card [Fintype X] (p : PMF X) :
    pmfEntropyBase 2 p ≤ Real.logb 2 (Fintype.card X) := by
  rw [pmfEntropyBase_two_eq, Real.logb]
  exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_le_log_card p) log_two_pos.le

/-- Deterministic pushforward contraction for base-$D$ Shannon entropy. -/
theorem pmfEntropyBase_map_le [Fintype X] [Fintype Y] (D : ℕ) (p : PMF X) (f : X → Y) :
    pmfEntropyBase D (p.map f) ≤ pmfEntropyBase D p := by
  rw [pmfEntropyBase_def, pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
    ← pmfShannonEntropyReal_def]
  rcases eq_or_ne D 0 with rfl | _
  · simp
  · exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_map_le p f) (Real.log_natCast_nonneg D)

/-- Equality in deterministic pushforward contraction for base $D \ge 2$. -/
theorem pmfEntropyBase_map_eq_iff [Fintype X] [Fintype Y] {D : ℕ} (hD : 2 ≤ D) (p : PMF X)
    (f : X → Y) : pmfEntropyBase D (p.map f) = pmfEntropyBase D p ↔ Set.InjOn f p.support := by
  have hlogD : 0 < Real.log D := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  rw [pmfEntropyBase_def, pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
    ← pmfShannonEntropyReal_def, div_eq_div_iff hlogD.ne' hlogD.ne', mul_left_inj' hlogD.ne',
    pmfShannonEntropyReal_map_eq_iff]

/-- Injective maps preserve `pmfEntropyBase D`. -/
theorem pmfEntropyBase_map_of_injective [Fintype X] [Fintype Y] (D : ℕ) (p : PMF X) {f : X → Y}
    (hf : Function.Injective f) : pmfEntropyBase D (p.map f) = pmfEntropyBase D p := by
  rw [pmfEntropyBase_def, pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
    ← pmfShannonEntropyReal_def, pmfShannonEntropyReal_map_of_injective p hf]

/-- Additivity of base-$D$ Shannon entropy on binary independent products `p.prod q`. -/
theorem pmfEntropyBase_prod [Fintype X] [Fintype Y] (D : ℕ) (p : PMF X) (q : PMF Y) :
    pmfEntropyBase D (p.prod q) = pmfEntropyBase D p + pmfEntropyBase D q := by
  rw [pmfEntropyBase_def, pmfEntropyBase_def, pmfEntropyBase_def, ← add_div]
  congr 1
  rw [Fintype.sum_prod_type]
  simp_rw [PMF.prod_apply, ENNReal.toReal_mul, Real.negMulLog_mul, Finset.sum_add_distrib]
  have h1 : (∑ x : X, ∑ y : Y, (q y).toReal * Real.negMulLog (p x).toReal) =
      ∑ x : X, Real.negMulLog (p x).toReal := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_mul, q.sum_toReal_eq_one, one_mul]
  have h2 : (∑ x : X, ∑ y : Y, (p x).toReal * Real.negMulLog (q y).toReal) =
      ∑ y : Y, Real.negMulLog (q y).toReal := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
  rw [h1, h2]

/-- **Concavity of Shannon entropy over arbitrary finite mixtures**:
$\sum_i q(i) H_D(p_i) \le H_D(q \bind p)$. -/
theorem sum_mul_pmfEntropyBase_le_mix [Fintype ι] [Fintype X] (D : ℕ) (q : PMF ι)
    (p : ι → PMF X) :
    ∑ i : ι, (q i).toReal * pmfEntropyBase D (p i) ≤ pmfEntropyBase D (q.bind p) := by
  rcases eq_or_lt_of_le (Nat.zero_le D) with rfl | _
  · simp [pmfEntropyBase_def]
  rcases eq_or_ne D 1 with rfl | _
  · simp [pmfEntropyBase_def]
  have hlogD : 0 ≤ Real.log D := Real.log_natCast_nonneg D
  have hmix_toReal : ∀ x : X, (q.bind p x).toReal = ∑ i : ι, (q i).toReal * (p i x).toReal :=
    fun x ↦ by
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top (q.apply_ne_top i) ((p i).apply_ne_top x)]
      exact Finset.sum_congr rfl fun i _ ↦ ENNReal.toReal_mul
  have hkl_nonneg : ∀ i : ι, q i ≠ 0 →
      0 ≤ discreteKLDiv (fun x ↦ (p i x).toReal) (fun x ↦ (q.bind p x).toReal) := fun i hi ↦ by
    refine discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      (p i).sum_toReal_eq_one (q.bind p).sum_toReal_eq_one fun x hx ↦ ?_
    have hqi_pos : 0 < (q i).toReal := ENNReal.toReal_pos hi (q.apply_ne_top i)
    have hle : (q i).toReal * (p i x).toReal ≤ 0 := by
      rw [← hx, hmix_toReal x]
      exact Finset.single_le_sum
        (f := fun j : ι ↦ (q j).toReal * (p j x).toReal)
        (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ i)
    have hpi_le : (p i x).toReal ≤ 0 := le_of_not_gt fun hgt ↦ by
      have : 0 < (q i).toReal * (p i x).toReal := mul_pos hqi_pos hgt
      linarith
    exact le_antisymm hpi_le ENNReal.toReal_nonneg
  have hgap : ∑ i : ι, (q i).toReal *
      discreteKLDiv (fun x ↦ (p i x).toReal) (fun x ↦ (q.bind p x).toReal) =
      pmfShannonEntropyReal (q.bind p) -
        ∑ i : ι, (q i).toReal * pmfShannonEntropyReal (p i) := by
    have hrow : ∀ i : ι,
        (q i).toReal * discreteKLDiv (fun x ↦ (p i x).toReal) (fun x ↦ (q.bind p x).toReal) =
          ∑ x : X, ((q i).toReal * (p i x).toReal * (-Real.log (q.bind p x).toReal) -
            (q i).toReal * Real.negMulLog (p i x).toReal) := fun i ↦ by
      rw [discreteKLDiv_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := q i)) with hq0 | hq_pos
      · simp [← hq0]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p i x)) with hp0 | hp_pos
      · simp [← hp0]
      have hm_pos : 0 < (q.bind p x).toReal := by
        rw [hmix_toReal x]
        exact lt_of_lt_of_le (mul_pos hq_pos hp_pos)
          (Finset.single_le_sum
            (f := fun j : ι ↦ (q j).toReal * (p j x).toReal)
            (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ i))
      rw [Real.log_div hp_pos.ne' hm_pos.ne', Real.negMulLog_def]
      ring
    simp_rw [hrow, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm, pmfShannonEntropyReal_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_mul, ← hmix_toReal x, Real.negMulLog_def]
      ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum, ← pmfShannonEntropyReal_def]
  have hsum_nn : 0 ≤ ∑ i : ι, (q i).toReal *
      discreteKLDiv (fun x ↦ (p i x).toReal) (fun x ↦ (q.bind p x).toReal) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    by_cases hqi : q i = 0
    · simp [hqi]
    · exact mul_nonneg ENNReal.toReal_nonneg (hkl_nonneg i hqi)
  have hshannon : ∑ i : ι, (q i).toReal * pmfShannonEntropyReal (p i) ≤
      pmfShannonEntropyReal (q.bind p) := by linarith
  simp_rw [pmfEntropyBase_def, ← pmfShannonEntropyReal_def, ← mul_div_assoc, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right hshannon hlogD

end BaseTwoEntropy

/-! ### 2. Chromatic Entropy and Disjoint-Union Formula -/

section ChromaticEntropy

variable {V W α β : Type*}

/-- **Chromatic entropy** $H_\chi(G, p)$ of a finite probabilistic graph $(G, p)$ (in bits): the
minimum base-$2$ Shannon entropy `pmfEntropyBase 2 (p.map c)` over proper colorings of `G`. -/
def chromaticEntropy [Fintype V] (G : SimpleGraph V) (p : PMF V) : ℝ :=
  sInf (Set.range fun c : G.Coloring V ↦ pmfEntropyBase 2 (p.map c))

/-- Definitional unfolding of `chromaticEntropy`. -/
lemma chromaticEntropy_def [Fintype V] (G : SimpleGraph V) (p : PMF V) :
    chromaticEntropy G p = sInf (Set.range fun c : G.Coloring V ↦ pmfEntropyBase 2 (p.map c)) :=
  rfl

private noncomputable def compressColoring [Fintype V] {G : SimpleGraph V} {α : Type*}
    (v₀ : V) (c : G.Coloring α) : G.Coloring V :=
  SimpleGraph.Coloring.mk
    (fun v ↦ by classical exact if h : ∃ u : V, c u = c v then h.choose else v₀)
    fun {u v} huv ↦ by
      classical
      have hu : ∃ x : V, c x = c u := ⟨u, rfl⟩
      have hv : ∃ x : V, c x = c v := ⟨v, rfl⟩
      simp only [dite_eq_left hu, dite_eq_left hv]
      intro heq
      have hcu : c hu.choose = c u := hu.choose_spec
      have hcv : c hv.choose = c v := hv.choose_spec
      rw [heq, hcv] at hcu
      exact c.valid huv hcu.symm

private lemma compressColoring_eq_comp [Fintype V] {G : SimpleGraph V} {α : Type*}
    (v₀ : V) (c : G.Coloring α) :
    (compressColoring v₀ c : V → V) =
      (fun a : α ↦ by classical exact if h : ∃ u : V, c u = a then h.choose else v₀) ∘ c :=
  rfl

/-- An optimal vertex-alphabet coloring attaining `chromaticEntropy G p` always exists. -/
theorem exists_coloring_eq_chromaticEntropy [Fintype V] (G : SimpleGraph V) (p : PMF V) :
    ∃ c : G.Coloring V, pmfEntropyBase 2 (p.map c) = chromaticEntropy G p := by
  classical
  let s : Finset ℝ := Finset.univ.image fun c : G.Coloring V ↦ pmfEntropyBase 2 (p.map c)
  have hs_ne : s.Nonempty := ⟨pmfEntropyBase 2 (p.map G.selfColoring),
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hs_coe : (s : Set ℝ) = Set.range fun c : G.Coloring V ↦ pmfEntropyBase 2 (p.map c) := by
    ext r; simp [s]
  have hmin_mem : s.min' hs_ne ∈ s := Finset.min'_mem s hs_ne
  obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hmin_mem
  have hleast : IsLeast (Set.range fun c : G.Coloring V ↦ pmfEntropyBase 2 (p.map c))
      (s.min' hs_ne) := by
    rw [← hs_coe]
    exact ⟨hmin_mem, fun r hr ↦ Finset.min'_le s r hr⟩
  refine ⟨c, hc.trans hleast.csInf_eq.symm⟩

/-- Every coloring `c : G.Coloring α` into a finite color type satisfies
`chromaticEntropy G p ≤ pmfEntropyBase 2 (p.map c)`. -/
theorem chromaticEntropy_le [Fintype V] [Fintype α] {G : SimpleGraph V} (p : PMF V)
    (c : G.Coloring α) : chromaticEntropy G p ≤ pmfEntropyBase 2 (p.map c) := by
  classical
  obtain ⟨v₀, _⟩ := p.support_nonempty
  let rep : α → V := fun a ↦ if h : ∃ u : V, c u = a then h.choose else v₀
  let c' : G.Coloring V := compressColoring v₀ c
  have hmap : p.map c' = (p.map c).map rep := by
    rw [compressColoring_eq_comp v₀ c, ← PMF.map_comp]
  have hinj : Set.InjOn rep (p.map c).support := by
    intro a₁ ha₁ a₂ ha₂ hrep
    rw [PMF.mem_support_map_iff] at ha₁ ha₂
    obtain ⟨v₁, _, rfl⟩ := ha₁
    obtain ⟨v₂, _, rfl⟩ := ha₂
    have h1 : ∃ u : V, c u = c v₁ := ⟨v₁, rfl⟩
    have h2 : ∃ u : V, c u = c v₂ := ⟨v₂, rfl⟩
    have hrep1 : rep (c v₁) = h1.choose := dite_eq_left h1
    have hrep2 : rep (c v₂) = h2.choose := dite_eq_left h2
    rw [← h1.choose_spec, ← h2.choose_spec, ← hrep1, ← hrep2, hrep]
  have hent_eq : pmfEntropyBase 2 (p.map c') = pmfEntropyBase 2 (p.map c) := by
    rw [hmap]
    exact (pmfEntropyBase_map_eq_iff (by norm_num) (p.map c) rep).mpr hinj
  rw [← hent_eq, chromaticEntropy_def]
  exact csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact pmfEntropyBase_nonneg 2 _⟩ ⟨c', rfl⟩

/-- Every coloring `c : G.Coloring α` (without `[Fintype α]`) compresses onto the finite
`Finset.univ.image c` without exceeding its chromatic-entropy bound. -/
theorem chromaticEntropy_le_of_finset [Fintype V] {G : SimpleGraph V} (p : PMF V)
    (c : G.Coloring α) :
    let S : Finset α := by classical exact Finset.univ.image c
    let cFin : G.Coloring S := by
      classical
      exact SimpleGraph.Coloring.mk
        (fun v ↦ ⟨c v, Finset.mem_image_of_mem c (Finset.mem_univ v)⟩)
        fun huv heq ↦ c.valid huv (congrArg Subtype.val heq)
    chromaticEntropy G p ≤ pmfEntropyBase 2 (p.map cFin) := by
  classical
  intro S cFin
  exact chromaticEntropy_le p cFin

/-- Chromatic entropy is always nonnegative. -/
theorem chromaticEntropy_nonneg [Fintype V] (G : SimpleGraph V) (p : PMF V) :
    0 ≤ chromaticEntropy G p := by
  obtain ⟨c, hc⟩ := exists_coloring_eq_chromaticEntropy G p
  rw [← hc]
  exact pmfEntropyBase_nonneg 2 _

/-- Chromatic entropy never exceeds `pmfEntropyBase 2 p`. -/
theorem chromaticEntropy_le_pmfEntropyBase [Fintype V] (G : SimpleGraph V) (p : PMF V) :
    chromaticEntropy G p ≤ pmfEntropyBase 2 p := by
  have hmap : p.map G.selfColoring = p := by
    change p.map id = p
    exact PMF.map_id p
  simpa [hmap] using chromaticEntropy_le p G.selfColoring

/-- Chromatic entropy never exceeds `Real.logb 2 (Fintype.card V)`. -/
theorem chromaticEntropy_le_logb_card [Fintype V] (G : SimpleGraph V) (p : PMF V) :
    chromaticEntropy G p ≤ Real.logb 2 (Fintype.card V) :=
  (chromaticEntropy_le_pmfEntropyBase G p).trans (pmfEntropyBase_le_logb_card p)

/-- Chromatic entropy of an edgeless graph `⊥` vanishes. -/
@[simp] theorem chromaticEntropy_bot [Fintype V] (p : PMF V) :
    chromaticEntropy (⊥ : SimpleGraph V) p = 0 := by
  refine le_antisymm ?_ (chromaticEntropy_nonneg ⊥ p)
  let c : (⊥ : SimpleGraph V).Coloring Unit :=
    SimpleGraph.Coloring.mk (fun _ ↦ ()) fun h ↦ absurd h (by simp)
  have hmap : p.map c = PMF.pure () := PMF.map_const p ()
  have hle := chromaticEntropy_le p c
  rwa [hmap, pmfEntropyBase_pure] at hle

/-- Chromatic entropy of a complete graph `⊤` equals `pmfEntropyBase 2 p`. -/
@[simp] theorem chromaticEntropy_top [Fintype V] (p : PMF V) :
    chromaticEntropy (⊤ : SimpleGraph V) p = pmfEntropyBase 2 p := by
  refine le_antisymm (chromaticEntropy_le_pmfEntropyBase ⊤ p) ?_
  obtain ⟨c, hc⟩ := exists_coloring_eq_chromaticEntropy (⊤ : SimpleGraph V) p
  rw [← hc]
  have hinj : Function.Injective c := fun u v heq ↦ by
    by_contra hne
    exact c.valid ((SimpleGraph.top_adj u v).mpr hne) heq
  rw [pmfEntropyBase_map_of_injective 2 p hinj]

/-- Chromatic entropy of any graph under a point mass `PMF.pure v` vanishes. -/
@[simp] theorem chromaticEntropy_pure [Fintype V] (G : SimpleGraph V) (v : V) :
    chromaticEntropy G (PMF.pure v) = 0 := by
  refine le_antisymm ?_ (chromaticEntropy_nonneg G (PMF.pure v))
  exact (chromaticEntropy_le_pmfEntropyBase G (PMF.pure v)).trans_eq (pmfEntropyBase_pure 2 v)

/-- Chromatic entropy of a complete multipartite pullback `SimpleGraph.comap φ ⊤` equals
`pmfEntropyBase 2 (p.map φ)`. -/
@[simp] theorem chromaticEntropy_comap_top [Fintype V] [Fintype α] (φ : V → α) (p : PMF V) :
    chromaticEntropy (SimpleGraph.comap φ ⊤) p = pmfEntropyBase 2 (p.map φ) := by
  refine le_antisymm ?_ ?_
  · let cφ : (SimpleGraph.comap φ ⊤).Coloring α :=
      SimpleGraph.Coloring.mk φ fun {u v} h ↦ by simpa using h
    exact chromaticEntropy_le p cφ
  · obtain ⟨c, hc⟩ := exists_coloring_eq_chromaticEntropy (SimpleGraph.comap φ ⊤) p
    rw [← hc]
    obtain ⟨v₀, _⟩ := p.support_nonempty
    let g : V → α := fun k ↦ by classical exact if h : ∃ u : V, c u = k then φ h.choose else φ v₀
    have hcomp : φ = g ∘ c := by
      funext v
      classical
      have hv : ∃ u : V, c u = c v := ⟨v, rfl⟩
      simp only [g, Function.comp_apply, dite_eq_left hv]
      by_contra hne
      have hadj : (SimpleGraph.comap φ ⊤).Adj hv.choose v := by simpa using Ne.symm hne
      exact c.valid hadj hv.choose_spec
    have hmap : p.map φ = (p.map c).map g := by
      rw [PMF.map_comp, ← hcomp]
    rw [hmap]
    exact pmfEntropyBase_map_le 2 (p.map c) g

/-- Probabilistic graph isomorphisms preserve `chromaticEntropy`. -/
theorem chromaticEntropy_eq_of_isProbIso [Fintype V] [Fintype W] {G₁ : SimpleGraph V} {p₁ : PMF V}
    {G₂ : SimpleGraph W} {p₂ : PMF W} (h : G₁.IsProbIso p₁ G₂ p₂) :
    chromaticEntropy G₁ p₁ = chromaticEntropy G₂ p₂ := by
  obtain ⟨e, he⟩ := (SimpleGraph.isProbIso_iff G₁ p₁ G₂ p₂).mp h
  refine le_antisymm ?_ ?_
  · obtain ⟨c₂, hc₂⟩ := exists_coloring_eq_chromaticEntropy G₂ p₂
    let c₁ : G₁.Coloring W := c₂.comp e.toHom
    have hmap : p₁.map c₁ = p₂.map c₂ := by
      rw [← he, PMF.map_comp]; rfl
    calc chromaticEntropy G₁ p₁
        ≤ pmfEntropyBase 2 (p₁.map c₁) := chromaticEntropy_le p₁ c₁
      _ = chromaticEntropy G₂ p₂ := by rw [hmap, hc₂]
  · obtain ⟨c₁, hc₁⟩ := exists_coloring_eq_chromaticEntropy G₁ p₁
    let c₂ : G₂.Coloring V := c₁.comp e.symm.toHom
    have hmap : p₂.map c₂ = p₁.map c₁ := by
      rw [← he, PMF.map_comp]
      congr 1; ext v; simp [c₂]
    calc chromaticEntropy G₂ p₂
        ≤ pmfEntropyBase 2 (p₂.map c₂) := chromaticEntropy_le p₂ c₂
      _ = chromaticEntropy G₁ p₁ := by rw [hmap, hc₁]

/-- Pushing `p` forward along a graph isomorphism preserves `chromaticEntropy`. -/
theorem chromaticEntropy_map_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (p : PMF V) : chromaticEntropy H (p.map e) = chromaticEntropy G p :=
  (chromaticEntropy_eq_of_isProbIso (SimpleGraph.Iso.isProbIso_map e p)).symm

private lemma prod_map_prodMap [Finite V] [Finite W] [Finite α] [Finite β]
    (p : PMF V) (q : PMF W) (f : V → α) (g : W → β) :
    (p.prod q).map (fun z : V × W ↦ (f z.1, g z.2)) = (p.map f).prod (q.map g) := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  ext ⟨a, b⟩
  rw [PMF.map_apply, PMF.prod_apply, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype,
    tsum_fintype, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hv : a = f v <;> by_cases hw : b = g w <;> simp [hv, hw, PMF.prod_apply]

/-- Binary OR-product subadditivity of chromatic entropy:
$H_\chi(G \vee H, p \times q) \le H_\chi(G, p) + H_\chi(H, q)$. -/
theorem chromaticEntropy_orProd_le [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (p : PMF V) (q : PMF W) :
    chromaticEntropy (G.orProd H) (p.prod q) ≤ chromaticEntropy G p + chromaticEntropy H q := by
  obtain ⟨c₁, hc₁⟩ := exists_coloring_eq_chromaticEntropy G p
  obtain ⟨c₂, hc₂⟩ := exists_coloring_eq_chromaticEntropy H q
  have hle := chromaticEntropy_le (p.prod q) (SimpleGraph.Coloring.orProd c₁ c₂)
  have hmap : (p.prod q).map (SimpleGraph.Coloring.orProd c₁ c₂) =
      (p.map c₁).prod (q.map c₂) :=
    prod_map_prodMap p q c₁ c₂
  rw [hmap, pmfEntropyBase_prod, hc₁, hc₂] at hle
  exact hle

/-- Indexed OR-product subadditivity of chromatic entropy:
$H_\chi(\bigvee_i G_i, \prod_i p_i) \le \sum_i H_\chi(G_i, p_i)$. -/
theorem chromaticEntropy_piOrProd_le {ι : Type*} [DecidableEq ι] [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) (p : ∀ i, PMF (W i)) :
    chromaticEntropy (SimpleGraph.piOrProd G) (PMF.pi p) ≤
      ∑ i : ι, chromaticEntropy (G i) (p i) := by
  classical
  choose c hc using fun i : ι ↦ exists_coloring_eq_chromaticEntropy (G i) (p i)
  have hle := chromaticEntropy_le (PMF.pi p) (SimpleGraph.Coloring.piOrProd c)
  have hmap : (PMF.pi p).map (SimpleGraph.Coloring.piOrProd c) =
      PMF.pi (fun i ↦ (p i).map (c i)) := by
    ext y
    rw [PMF.map_apply, tsum_fintype, PMF.pi_apply]
    have hprod : (∏ i : ι, ((p i).map (c i)) (y i)) =
        ∑ x : ∀ i, W i, ∏ i : ι, (if y i = c i (x i) then p i (x i) else 0) := by
      rw [← Fintype.prod_sum fun (i : ι) (w : W i) ↦ if y i = c i w then p i w else 0]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [PMF.map_apply, tsum_fintype]
    rw [hprod]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hy : y = SimpleGraph.Coloring.piOrProd c x
    · have hyi : ∀ i : ι, y i = c i (x i) := congrFun hy
      simp [hy, PMF.pi_apply]
    · have hne : ∃ i : ι, y i ≠ c i (x i) := by
        by_contra hall; push Not at hall; exact hy (funext hall)
      obtain ⟨i₀, hi₀⟩ := hne
      simp only [hy, ↓reduceIte]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [hi₀]
  rw [hmap, pmfEntropyBase_pi] at hle
  simpa [hc] using hle

private lemma map_orPowAdd_pi (G : SimpleGraph V) (p : PMF V) (m n : ℕ) :
    (PMF.pi fun _ : Fin (m + n) ↦ p).map (SimpleGraph.Iso.orPowAdd G m n) =
      (PMF.pi fun _ : Fin m ↦ p).prod (PMF.pi fun _ : Fin n ↦ p) := by
  classical
  ext ⟨x, y⟩
  rw [PMF.map_apply, PMF.prod_apply, tsum_eq_single (Fin.addCases x y)]
  · have hfix : (x, y) = SimpleGraph.Iso.orPowAdd G m n (Fin.addCases x y) := by
      ext i <;> simp
    simp only [hfix, ↓reduceIte, PMF.pi_apply, Fin.prod_univ_add]
    congr 1 <;> refine Finset.prod_congr rfl fun k _ ↦ by simp
  · intro u hu
    split_ifs with h
    · exfalso; apply hu
      have hx : x = fun i ↦ u (Fin.castAdd n i) := by
        have := congrArg Prod.fst h; simpa using this
      have hy : y = fun j ↦ u (Fin.natAdd m j) := by
        have := congrArg Prod.snd h; simpa using this
      ext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp [hx]
      · simp [hy]
    · rfl

/-- Subadditivity of $n \mapsto H_\chi(G^{\vee n}, p^{\otimes n})$ across all $m, n \in \mathbb{N}$.
-/
theorem subadditive_chromaticEntropy_orPow [Fintype V] (G : SimpleGraph V) (p : PMF V) :
    Subadditive (fun n : ℕ ↦ chromaticEntropy (G.orPow n) (PMF.pi fun _ : Fin n ↦ p)) := by
  intro m n
  dsimp only
  let e := SimpleGraph.Iso.orPowAdd G m n
  have heq : chromaticEntropy (G.orPow (m + n)) (PMF.pi fun _ : Fin (m + n) ↦ p) =
      chromaticEntropy ((G.orPow m).orProd (G.orPow n))
        ((PMF.pi fun _ : Fin m ↦ p).prod (PMF.pi fun _ : Fin n ↦ p)) := by
    rw [← chromaticEntropy_map_iso e, map_orPowAdd_pi]
  rw [heq]
  exact chromaticEntropy_orProd_le (G.orPow m) (G.orPow n)
    (PMF.pi fun _ : Fin m ↦ p) (PMF.pi fun _ : Fin n ↦ p)

/-- Positive-index subadditivity of $n \mapsto H_\chi(G^{\vee n}, p^{\otimes n})$. -/
theorem posSubadditive_chromaticEntropy_orPow [Fintype V] (G : SimpleGraph V) (p : PMF V) :
    Subadditive.PosSubadditive
      (fun n : ℕ ↦ chromaticEntropy (G.orPow n) (PMF.pi fun _ : Fin n ↦ p)) :=
  Subadditive.posSubadditive (subadditive_chromaticEntropy_orPow G p)

/-- Fekete convergence: $\lim_{n \to \infty} \frac{1}{n} H_\chi(G^{\vee n}, p^{\otimes n})$
exists in $[0, H_2(p)]$. -/
theorem tendsto_chromaticEntropy_orPow_div [Fintype V] (G : SimpleGraph V) (p : PMF V) :
    ∃ L ∈ Set.Icc (0 : ℝ) (pmfEntropyBase 2 p),
      Tendsto (fun n : ℕ ↦
        chromaticEntropy (G.orPow n) (PMF.pi fun _ : Fin n ↦ p) / (n : ℝ)) atTop (𝓝 L) := by
  refine Subadditive.tendsto_div_of_nonneg_of_le (subadditive_chromaticEntropy_orPow G p) ?_
  intro n _
  refine ⟨chromaticEntropy_nonneg _ _, ?_⟩
  have hle := chromaticEntropy_le_pmfEntropyBase (G.orPow n) (PMF.pi fun _ : Fin n ↦ p)
  rwa [pmfEntropyBase_pi_const, mul_comm] at hle

/-- **Chromatic entropy of a disjoint union of probabilistically isomorphic components**:
for $G = \bigsqcup_i G_i$ with mixture distribution $q \ltimes \{p_i\}$ such that every
positive-weight component $(G_i, p_i)$ ($q(i) > 0$) is probabilistically isomorphic to $(G_0, p_0)$,
$H_\chi(G, q \ltimes \{p_i\}) = H_\chi(G_0, p_0)$. -/
theorem chromaticEntropy_disjointUnion_of_isProbIso {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) (q : PMF ι) (p : ∀ i, PMF (W i))
    {V₀ : Type*} [Fintype V₀] (G₀ : SimpleGraph V₀) (p₀ : PMF V₀)
    (hiso : ∀ i : ι, q i ≠ 0 → (G i).IsProbIso (p i) G₀ p₀) :
    chromaticEntropy (SimpleGraph.disjointUnion G) (PMF.sigmaMix q p) =
      chromaticEntropy G₀ p₀ := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨c₀, hc₀⟩ := exists_coloring_eq_chromaticEntropy G₀ p₀
    choose e he using fun i (hi : q i ≠ 0) ↦
      (SimpleGraph.isProbIso_iff (G i) (p i) G₀ p₀).mp (hiso i hi)
    let c : (SimpleGraph.disjointUnion G).Coloring (V₀ ⊕ Σ i, W i) :=
      SimpleGraph.Coloring.mk
        (fun z ↦ if hi : q z.1 ≠ 0 then Sum.inl (c₀ (e z.1 hi z.2)) else Sum.inr z)
        fun {x y} hxy ↦ by
          rcases x with ⟨i, u⟩
          rcases y with ⟨j, v⟩
          obtain ⟨h, hadj⟩ := (SimpleGraph.disjointUnion_adj G ⟨i, u⟩ ⟨j, v⟩).mp hxy
          dsimp only at h hadj
          subst h
          by_cases hi : q i ≠ 0
          · simp only [dite_eq_left hi, ne_eq, Sum.inl.injEq]
            exact c₀.valid ((e i hi).map_rel_iff.mpr hadj)
          · simp only [dite_eq_right hi, ne_eq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
            exact (G i).ne_of_adj hadj
    have hmap : (PMF.sigmaMix q p).map c = (p₀.map c₀).map Sum.inl := by
      ext y
      rcases y with v₀ | z
      · rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Fintype.sum_sigma]
        have hq1 : ∑ i : ι, q i = 1 := (tsum_fintype q).symm.trans q.tsum_coe
        trans (p₀.map c₀) v₀
        · trans ∑ i : ι, q i * (p₀.map c₀) v₀
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : q i = 0
            · rw [hi, zero_mul]
              refine Finset.sum_eq_zero fun u _ ↦ ?_
              split_ifs <;> simp [hi]
            · have hc_val : ∀ u : W i, c ⟨i, u⟩ = Sum.inl (c₀ (e i hi u)) :=
                fun u ↦ dite_eq_left hi
              have hmap_e : (p₀.map c₀) v₀ =
                  ∑ u : W i, if v₀ = c₀ (e i hi u) then p i u else 0 := by
                rw [← he i hi, PMF.map_comp]
                exact (PMF.map_apply _ _ _).trans (tsum_fintype _)
              rw [hmap_e, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [hc_val u, PMF.sigmaMix_apply]
              split_ifs with h1 h2 <;> simp_all
          · rw [← Finset.sum_mul, hq1, one_mul]
        · symm
          rw [Finset.sum_eq_single v₀]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro h; exact absurd (Finset.mem_univ v₀) h
      · rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Fintype.sum_sigma]
        have hlhs : ∑ i : ι, ∑ u : W i,
            (if Sum.inr z = c ⟨i, u⟩ then PMF.sigmaMix q p ⟨i, u⟩ else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
          by_cases hi : q i = 0
          · simp [hi]
          · have hc_val : c ⟨i, u⟩ = Sum.inl (c₀ (e i hi u)) := dite_eq_left hi
            simp [hc_val]
        have hrhs : ∑ x : V₀, (if Sum.inr z = (Sum.inl x : V₀ ⊕ Σ i, W i) then
            (p₀.map c₀) x else 0) = 0 := by simp
        convert hlhs.trans hrhs.symm
    calc chromaticEntropy (SimpleGraph.disjointUnion G) (PMF.sigmaMix q p)
        ≤ pmfEntropyBase 2 ((PMF.sigmaMix q p).map c) := chromaticEntropy_le _ c
      _ = pmfEntropyBase 2 ((p₀.map c₀).map Sum.inl) := by rw [hmap]
      _ = pmfEntropyBase 2 (p₀.map c₀) :=
          pmfEntropyBase_map_of_injective 2 (p₀.map c₀) Sum.inl_injective
      _ = chromaticEntropy G₀ p₀ := hc₀
  · obtain ⟨c, hc⟩ := exists_coloring_eq_chromaticEntropy (SimpleGraph.disjointUnion G)
      (PMF.sigmaMix q p)
    let c_i (i : ι) : (G i).Coloring (Σ j, W j) :=
      SimpleGraph.Coloring.mk (fun u ↦ c ⟨i, u⟩) fun {u v} huv ↦
        c.valid ((SimpleGraph.disjointUnion_adj_mk_mk G i u v).mpr huv)
    have hmap : (PMF.sigmaMix q p).map c = q.bind (fun i ↦ (p i).map (c_i i)) := by
      ext y
      rw [PMF.map_apply, PMF.bind_apply, tsum_fintype, tsum_fintype, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hc_eq : c_i i u = c ⟨i, u⟩ := rfl
      rw [hc_eq]
      by_cases hy : y = c ⟨i, u⟩ <;> simp [hy]
    have hconc := sum_mul_pmfEntropyBase_le_mix 2 q (fun i ↦ (p i).map (c_i i))
    have hcomp : chromaticEntropy G₀ p₀ =
        ∑ i : ι, (q i).toReal * chromaticEntropy G₀ p₀ := by
      rw [← Finset.sum_mul, q.sum_toReal_eq_one, one_mul]
    have hle_sum : ∑ i : ι, (q i).toReal * chromaticEntropy G₀ p₀ ≤
        ∑ i : ι, (q i).toReal * pmfEntropyBase 2 ((p i).map (c_i i)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : q i = 0
      · simp [hi]
      · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [← chromaticEntropy_eq_of_isProbIso (hiso i hi)]
        exact chromaticEntropy_le (p i) (c_i i)
    calc chromaticEntropy G₀ p₀
        = ∑ i : ι, (q i).toReal * chromaticEntropy G₀ p₀ := hcomp
      _ ≤ ∑ i : ι, (q i).toReal * pmfEntropyBase 2 ((p i).map (c_i i)) := hle_sum
      _ ≤ pmfEntropyBase 2 (q.bind (fun i ↦ (p i).map (c_i i))) := hconc
      _ = pmfEntropyBase 2 ((PMF.sigmaMix q p).map c) := by rw [hmap]
      _ = chromaticEntropy (SimpleGraph.disjointUnion G) (PMF.sigmaMix q p) := hc

/-- Convenience version of `chromaticEntropy_disjointUnion_of_isProbIso` when every component is
probabilistically isomorphic to `(G₀, p₀)`. -/
theorem chromaticEntropy_disjointUnion_of_isProbIso_all {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) (q : PMF ι) (p : ∀ i, PMF (W i))
    {V₀ : Type*} [Fintype V₀] (G₀ : SimpleGraph V₀) (p₀ : PMF V₀)
    (hiso : ∀ i : ι, (G i).IsProbIso (p i) G₀ p₀) :
    chromaticEntropy (SimpleGraph.disjointUnion G) (PMF.sigmaMix q p) =
      chromaticEntropy G₀ p₀ :=
  chromaticEntropy_disjointUnion_of_isProbIso G q p G₀ p₀ fun i _ ↦ hiso i

end ChromaticEntropy

end InformationTheory

end
