module

public import PaperLib.Dynamics.Homogeneous.StandardSiegelSet
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Dynamics.Homogeneous.SLInvariantMeasure
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Siegel Moments, Shifted Lattice Counting, and Asymptotic Volume Limits

Shifted unimodular lattice-point counting bounds, $L^p$ integrability of the Gram–Schmidt Siegel
envelope on `Dynamics.standardSiegelSet d` for $1 \le p < d$, and the asymptotic box-counting
volume law for fixed shifted unimodular lattices under standard Lean axioms.

## Main declarations

- `Dynamics.shiftedLatticeCount`, `Dynamics.shiftedLatticeCount_def`,
  `Dynamics.shiftedLatticeCount_mono_set`, `Dynamics.measurable_shiftedLatticeCount`,
  `Dynamics.shiftedLatticeCount_eq_encard`: shifted lattice count and basic API.
- `Dynamics.siegelEnvelope`, `Dynamics.siegelEnvelope_def`, `Dynamics.siegelEnvelope_pos`,
  `Dynamics.continuous_siegelEnvelope`, `Dynamics.measurable_siegelEnvelope`: Gram–Schmidt Siegel
  envelope on $\mathrm{SL}(d, \mathbb{R})$.
- `Dynamics.shiftedLatticeCount_ball_le_prod_gso`,
  `Dynamics.shiftedLatticeCount_ball_le_siegelEnvelope`: uniform triangular ball-counting bounds.
- `Dynamics.measure_standardSiegelSet_lt_top`, `Dynamics.lintegral_siegelEnvelope_pow_lt_top`:
  Haar finiteness and $L^p$ ($1 \le p < d$) moments via dyadic shells, cone Haar measure, and Abel
  summation.
- `Dynamics.tendsto_shiftedLatticeCount_ball_div_volume`: asymptotic box-counting limit.

## References

* Mahbub Alam, Anish Ghosh, Shucheng Yu, *Quantitative Diophantine approximation with congruence
  conditions*, arXiv:2011.06360 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Matrix MatrixGroups Pointwise RealInnerProductSpace

namespace Dynamics

/-! ### 1. Shifted Lattice Counting and Uniform Triangular Upper Bound -/

/-- Number of points of the shifted unimodular lattice $g(\mathbb{Z}^d + u)$ lying in
$A \subseteq \mathbb{R}^d$, valued in $\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def shiftedLatticeCount {d : ℕ} (u : Fin d → ℝ) (A : Set (Fin d → ℝ))
    (g : SL(d, ℝ)) : ℝ≥0∞ :=
  ∑' z : Fin d → ℤ,
    A.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) (g.val.mulVec fun i ↦ (z i : ℝ) + u i)

/-- Definitional equation for `Dynamics.shiftedLatticeCount`. -/
theorem shiftedLatticeCount_def {d : ℕ} (u : Fin d → ℝ) (A : Set (Fin d → ℝ)) (g : SL(d, ℝ)) :
    shiftedLatticeCount u A g =
      ∑' z : Fin d → ℤ,
        A.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) (g.val.mulVec fun i ↦ (z i : ℝ) + u i) := by rfl

/-- `Dynamics.shiftedLatticeCount` is monotone in the target set $A$. -/
theorem shiftedLatticeCount_mono_set {d : ℕ} (u : Fin d → ℝ) {A B : Set (Fin d → ℝ)}
    (hAB : A ⊆ B) (g : SL(d, ℝ)) :
    shiftedLatticeCount u A g ≤ shiftedLatticeCount u B g := by
  rw [shiftedLatticeCount_def, shiftedLatticeCount_def]
  exact tsum_le_tsum fun z ↦ Set.indicator_le_indicator_of_subset hAB (fun _ ↦ bot_le) _

private lemma continuous_sum_real {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_real {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For every Borel set $A \subseteq \mathbb{R}^d$ and shift $u \in \mathbb{R}^d$, the shifted
lattice-point count $g \mapsto \mathrm{shiftedLatticeCount}\ u\ A\ g$ is measurable on
$\mathrm{SL}(d, \mathbb{R})$. -/
theorem measurable_shiftedLatticeCount {d : ℕ} (u : Fin d → ℝ) {A : Set (Fin d → ℝ)}
    (hA : MeasurableSet A) : Measurable (shiftedLatticeCount u A) := by
  refine Measurable.tsum fun z ↦ (measurable_const.indicator hA).comp (continuous_pi fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_sum_real Finset.univ fun j _ ↦ ((continuous_apply_apply i j).comp
      Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous).mul continuous_const).measurable

private lemma shiftedLatticeMap_injective {d : ℕ} (g : SL(d, ℝ)) (u : Fin d → ℝ) :
    Injective (fun z : Fin d → ℤ ↦ g.val.mulVec fun i ↦ (z i : ℝ) + u i) := by
  intro z₁ z₂ h; dsimp only at h
  have hdiff : g.val.mulVec ((fun i ↦ (z₁ i : ℝ) + u i) - (fun i ↦ (z₂ i : ℝ) + u i)) = 0 := by
    rw [Matrix.mulVec_sub, h, sub_self]
  have hz := Matrix.eq_zero_of_mulVec_eq_zero (by simp [g.property]) hdiff
  ext i; have hi : ((z₁ i : ℝ) + u i) - ((z₂ i : ℝ) + u i) = 0 := congrFun hz i
  exact Int.cast_injective (by linarith : (z₁ i : ℝ) = (z₂ i : ℝ))

private lemma tsum_indicator_one_eq_encard {α : Type*} (S : Set α) :
    (∑' a : α, S.indicator (1 : α → ℝ≥0∞) a) = (S.encard : ℝ≥0∞) := by
  by_cases hfin : S.Finite
  · let F := hfin.toFinset
    have hsum : ∑ a ∈ F, S.indicator (1 : α → ℝ≥0∞) a = (F.card : ℝ≥0∞) :=
      (Finset.sum_congr rfl fun a ha ↦ Set.indicator_of_mem (hfin.mem_toFinset.mp ha) _).trans
        (by simp [F])
    rw [tsum_eq_sum (s := F) fun a ha ↦ Set.indicator_of_notMem (fun h ↦ ha
        (hfin.mem_toFinset.mpr h)) _, hsum,
      show S = (F : Set α) from by ext a; exact hfin.mem_toFinset.symm,
      Set.encard_coe_eq_coe_finsetCard]; simp
  · have hinf : S.Infinite := hfin
    rw [hinf.encard_eq, ENat.toENNReal_top]; by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_gt (∑' a : α, S.indicator (1 : α → ℝ≥0∞) a).toReal
    obtain ⟨F, hFS, hFcard⟩ := hinf.exists_subset_card_eq n
    have hle : (n : ℝ≥0∞) ≤ ∑' a : α, S.indicator (1 : α → ℝ≥0∞) a :=
      ((by simp [hFcard] : (n : ℝ≥0∞) = ∑ _a ∈ F, (1 : ℝ≥0∞)).trans
        (Finset.sum_congr rfl fun a ha ↦
          (Set.indicator_of_mem (hFS ha) (1 : α → ℝ≥0∞)).symm)).trans_le (sum_le_tsum F)
    have : (n : ℝ) ≤ (∑' a : α, S.indicator (1 : α → ℝ≥0∞) a).toReal := by
      simpa using ENNReal.toReal_mono hne hle
    linarith

/-- `Dynamics.shiftedLatticeCount u A g` equals the extended cardinality of
$g(\mathbb{Z}^d + u) \cap A$ coerced from $\mathbb{N}_\infty$ to $\mathbb{R}_{\ge 0}^\infty$. -/
theorem shiftedLatticeCount_eq_encard {d : ℕ} (u : Fin d → ℝ) (A : Set (Fin d → ℝ))
    (g : SL(d, ℝ)) :
    shiftedLatticeCount u A g =
      (((fun z : Fin d → ℤ ↦ g.val.mulVec fun i ↦ (z i : ℝ) + u i) '' Set.univ ∩ A).encard :
        ℝ≥0∞) := by
  let f : (Fin d → ℤ) → (Fin d → ℝ) := fun z ↦ g.val.mulVec fun i ↦ (z i : ℝ) + u i
  let S : Set (Fin d → ℤ) := f ⁻¹' A
  have himg : f '' S = f '' Set.univ ∩ A := by
    rw [Set.image_preimage_eq_inter_range, Set.inter_comm, Set.image_univ]
  rw [shiftedLatticeCount_def, ← himg, (shiftedLatticeMap_injective g u).encard_image S]
  simp_rw [show ∀ z, A.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) (g.val.mulVec fun i ↦ (z i : ℝ) + u i) =
      S.indicator (1 : (Fin d → ℤ) → ℝ≥0∞) z from fun z ↦ by
    by_cases hz : f z ∈ A
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show z ∈ S from hz)]; rfl
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (show z ∉ S from hz)]]
  exact tsum_indicator_one_eq_encard S

/-- The Gram–Schmidt Siegel envelope $\prod_{k=0}^{d-1} (2 \sqrt{d} / \|w_k(g)\| + 1)$ on
$\mathrm{SL}(d, \mathbb{R})$. -/
noncomputable def siegelEnvelope {d : ℕ} (g : SL(d, ℝ)) : ℝ :=
  ∏ k : Fin d, (2 * Real.sqrt d / ‖gramSchmidt ℝ (matrixCols g.val) k‖ + 1)

/-- Definitional equation for `Dynamics.siegelEnvelope`. -/
theorem siegelEnvelope_def {d : ℕ} (g : SL(d, ℝ)) :
    siegelEnvelope g =
      ∏ k : Fin d, (2 * Real.sqrt d / ‖gramSchmidt ℝ (matrixCols g.val) k‖ + 1) := by rfl

/-- `Dynamics.siegelEnvelope g` is strictly positive for every $g \in \mathrm{SL}(d, \mathbb{R})$.
-/
theorem siegelEnvelope_pos {d : ℕ} (g : SL(d, ℝ)) : 0 < siegelEnvelope g := by
  rw [siegelEnvelope_def]; exact Finset.prod_pos fun _ _ ↦ by positivity

private lemma linearIndependent_matrixCols_sl {d : ℕ} (g : SL(d, ℝ)) :
    LinearIndependent ℝ (matrixCols g.val) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hmul : g.val.mulVec c = 0 := by
    ext i; have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hc
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero, Finset.sum_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul, matrixCols_apply_ofLp] at hi
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
  exact fun i ↦ congr_fun (Matrix.eq_zero_of_mulVec_eq_zero (by simp [g.property]) hmul) i

private lemma continuous_gramSchmidt_matrixCols_sl (d : ℕ) (k : Fin d) :
    Continuous (fun g : SL(d, ℝ) ↦ gramSchmidt ℝ (matrixCols g.val) k) := by
  have hcol : ∀ j : Fin d, Continuous (fun g : SL(d, ℝ) ↦ matrixCols g.val j) := fun j ↦ by
    simp_rw [matrixCols_def]
    exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d ↦ ℝ)).comp
      (continuous_pi fun i ↦ (continuous_apply_apply i j).comp
        Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous)
  exact continuous_iff_continuousAt.mpr fun g ↦
    (ContinuousWithinAt.gramSchmidt (s := Set.univ) k (fun i _ ↦ (hcol i).continuousWithinAt)
      ((linearIndependent_matrixCols_sl g).linearIndepOn _)).continuousAt Filter.univ_mem

/-- `Dynamics.siegelEnvelope` is continuous on $\mathrm{SL}(d, \mathbb{R})$. -/
theorem continuous_siegelEnvelope (d : ℕ) : Continuous (siegelEnvelope (d := d)) := by
  change Continuous fun g : SL(d, ℝ) ↦ siegelEnvelope g
  simp_rw [siegelEnvelope_def]
  exact continuous_prod_real Finset.univ fun k _ ↦
    (continuous_const.div (continuous_gramSchmidt_matrixCols_sl d k).norm fun g ↦
      norm_ne_zero_iff.mpr (gramSchmidt_ne_zero k (linearIndependent_matrixCols_sl g))).add
      continuous_const

/-- `Dynamics.siegelEnvelope` is Borel measurable on $\mathrm{SL}(d, \mathbb{R})$. -/
theorem measurable_siegelEnvelope (d : ℕ) : Measurable (siegelEnvelope (d := d)) :=
  (continuous_siegelEnvelope d).measurable

private lemma inner_gramSchmidt_matrixCols_of_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {j k : Fin d} (hjk : j ≤ k) :
    ⟪gramSchmidt ℝ (matrixCols A) k, matrixCols A j⟫_ℝ =
      if j = k then ‖gramSchmidt ℝ (matrixCols A) k‖ ^ 2 else 0 := by
  have hcol : matrixCols A j = gramSchmidt ℝ (matrixCols A) j +
      ∑ i ∈ Finset.Iio j, Submodule.starProjection
        (Submodule.span ℝ {gramSchmidt ℝ (matrixCols A) i}) (matrixCols A j) :=
    eq_add_of_sub_eq (gramSchmidt_def ℝ (matrixCols A) j).symm
  rw [hcol, inner_add_right, inner_sum,
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Submodule.starProjection_singleton, inner_smul_right,
        gramSchmidt_orthogonal ℝ (matrixCols A)
          (ne_of_gt (lt_of_lt_of_le (Finset.mem_Iio.mp hi) hjk)), mul_zero], add_zero]
  split_ifs with h
  · subst h; exact real_inner_self_eq_norm_sq _
  · exact gramSchmidt_orthogonal ℝ (matrixCols A) (Ne.symm h)

private lemma card_int_Icc_le {a L : ℝ} (hL : 0 ≤ L) :
    ((Finset.Icc ⌈a - L⌉ ⌊a + L⌋).card : ℝ) ≤ 2 * L + 1 := by
  by_cases h : ⌈a - L⌉ ≤ ⌊a + L⌋
  · have hreal : ((Finset.Icc ⌈a - L⌉ ⌊a + L⌋).card : ℝ) = (⌊a + L⌋ : ℝ) + 1 - (⌈a - L⌉ : ℝ) := by
      exact_mod_cast (show ((Finset.Icc ⌈a - L⌉ ⌊a + L⌋).card : ℤ) = ⌊a + L⌋ + 1 - ⌈a - L⌉ by
        rw [Int.card_Icc]; omega)
    linarith [Int.floor_le (a + L), Int.le_ceil (a - L)]
  · rw [Finset.Icc_eq_empty h, Finset.card_empty, Nat.cast_zero]; linarith

private lemma exists_finset_triangular_cover {d : ℕ} (L : Fin d → ℝ) (hL : ∀ k, 0 ≤ L k)
    (center : Fin d → (Fin d → ℤ) → ℝ)
    (hdep : ∀ k z₁ z₂, (∀ j : Fin d, k < j → z₁ j = z₂ j) → center k z₁ = center k z₂) :
    ∃ F : Finset (Fin d → ℤ),
      (∀ z : Fin d → ℤ, (∀ k : Fin d, |(z k : ℝ) - center k z| ≤ L k) → z ∈ F) ∧
      (F.card : ℝ) ≤ ∏ k : Fin d, (2 * L k + 1) := by
  suffices hstep : ∀ m : ℕ, m ≤ d → ∃ F : Finset (Fin d → ℤ),
      (∀ z : Fin d → ℤ, (∀ k : Fin d, |(z k : ℝ) - center k z| ≤ L k) →
        (fun j : Fin d ↦ if d - m ≤ j.val then z j else 0) ∈ F) ∧
      (F.card : ℝ) ≤ ∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ d - m ≤ j.val), (2 * L j + 1) by
    obtain ⟨F, hcov, hcard⟩ := hstep d le_rfl
    exact ⟨F, fun z hz ↦ by simpa using hcov z hz, by simpa using hcard⟩
  intro m hm; induction m with
  | zero =>
    refine ⟨{0}, fun z _ ↦ ?_, ?_⟩
    · rw [show (fun j : Fin d ↦ if d - 0 ≤ j.val then z j else 0) = 0 from by
        ext j; simp [show ¬ d ≤ j.val by omega]]; exact Finset.mem_singleton_self 0
    · rw [show Finset.univ.filter (fun j : Fin d ↦ d - 0 ≤ j.val) = ∅ from
        by ext j; simp [show ¬ d ≤ j.val by omega]]; simp
  | succ m ih =>
    obtain ⟨F₀, hcov₀, hcard₀⟩ := ih (by omega)
    let k : Fin d := ⟨d - 1 - m, by omega⟩
    let F : Finset (Fin d → ℤ) := F₀.biUnion fun z ↦
      (Finset.Icc ⌈center k z - L k⌉ ⌊center k z + L k⌋).image (Function.update z k)
    refine ⟨F, fun z hz ↦ ?_, ?_⟩
    · let z₀ : Fin d → ℤ := fun j ↦ if d - m ≤ j.val then z j else 0
      have hce : center k z₀ = center k z := hdep k z₀ z fun j hkj ↦ by
        have hj : d - m ≤ j.val := by change d - 1 - m < j.val at hkj; omega
        dsimp only [z₀]; exact ite_eq_left_iff.mpr fun h ↦ absurd hj h
      have hzk_mem : z k ∈ Finset.Icc ⌈center k z₀ - L k⌉ ⌊center k z₀ + L k⌋ := by
        rw [Finset.mem_Icc, hce]; have habs := abs_le.mp (hz k)
        exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
      have hupd : Function.update z₀ k (z k) =
          fun j : Fin d ↦ if d - (m + 1) ≤ j.val then z j else 0 := by
        ext j; by_cases hjk : j = k
        · subst hjk; simp [k, show d - (m + 1) ≤ d - 1 - m by omega]
        · have hne : j.val ≠ d - 1 - m := fun h ↦ hjk (Fin.ext h)
          rw [Function.update_of_ne hjk]; dsimp only [z₀]; split_ifs <;> first | rfl | omega
      rw [← hupd]
      exact Finset.mem_biUnion.mpr ⟨z₀, hcov₀ z hz, Finset.mem_image_of_mem _ hzk_mem⟩
    · have hfilt : Finset.univ.filter (fun j : Fin d ↦ d - (m + 1) ≤ j.val) =
          insert k (Finset.univ.filter (fun j : Fin d ↦ d - m ≤ j.val)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, k]; omega
      have hk_not : k ∉ Finset.univ.filter (fun j : Fin d ↦ d - m ≤ j.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, k]; omega
      have hF_le : (F.card : ℝ) ≤ (F₀.card : ℝ) * (2 * L k + 1) := by
        calc (F.card : ℝ)
            ≤ ∑ z ∈ F₀, (((Finset.Icc ⌈center k z - L k⌉ ⌊center k z + L k⌋).image
                (Function.update z k)).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ z ∈ F₀, ((Finset.Icc ⌈center k z - L k⌉ ⌊center k z + L k⌋).card : ℝ) :=
              Finset.sum_le_sum fun _ _ ↦ by exact_mod_cast Finset.card_image_le
          _ ≤ ∑ _z ∈ F₀, (2 * L k + 1) := Finset.sum_le_sum fun _ _ ↦ card_int_Icc_le (hL k)
          _ = (F₀.card : ℝ) * (2 * L k + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hfilt, Finset.prod_insert hk_not, mul_comm (2 * L k + 1)]
      exact hF_le.trans (mul_le_mul_of_nonneg_right hcard₀ (by linarith [hL k]))

/-- **Uniform triangular lattice-point bound**: for every $g \in \mathrm{SL}(d, \mathbb{R})$,
$u \in \mathbb{R}^d$, and $R \ge 0$, the number of shifted lattice points $g(\mathbb{Z}^d + u)$ in
the open $\ell^\infty$-ball `Metric.ball 0 R` is bounded above by the Gram–Schmidt product
$\prod_{k=0}^{d-1} (2 \sqrt{d}\, R / \|w_k(g)\| + 1)$. -/
theorem shiftedLatticeCount_ball_le_prod_gso {d : ℕ} (g : SL(d, ℝ)) (u : Fin d → ℝ)
    {R : ℝ} (hR : 0 ≤ R) :
    shiftedLatticeCount u (Metric.ball (0 : Fin d → ℝ) R) g ≤
      ENNReal.ofReal
        (∏ k : Fin d, (2 * Real.sqrt d * R / ‖gramSchmidt ℝ (matrixCols g.val) k‖ + 1)) := by
  let c := matrixCols g.val; let w := gramSchmidt ℝ c
  have hw_pos : ∀ k : Fin d, 0 < ‖w k‖ := fun k ↦
    norm_pos_iff.mpr (gramSchmidt_ne_zero k (linearIndependent_matrixCols_sl g))
  let L : Fin d → ℝ := fun k ↦ Real.sqrt d * R / ‖w k‖
  let center : Fin d → (Fin d → ℤ) → ℝ := fun k z ↦
    -u k - (∑ j ∈ Finset.Ioi k, ((z j : ℝ) + u j) * ⟪w k, c j⟫_ℝ) / ‖w k‖ ^ 2
  obtain ⟨F, hcov, hcard⟩ := exists_finset_triangular_cover L
    (fun k ↦ div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hR) (hw_pos k).le) center
    (fun k z₁ z₂ h ↦ by
      dsimp only [center]; congr 2
      exact Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_Ioi.mp hj)])
  have hmem : ∀ z : Fin d → ℤ,
      g.val.mulVec (fun i ↦ (z i : ℝ) + u i) ∈ Metric.ball (0 : Fin d → ℝ) R → z ∈ F := by
    intro z hz
    let x : Fin d → ℝ := g.val.mulVec fun i ↦ (z i : ℝ) + u i
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    have hx_norm : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hv_norm : ‖v‖ ≤ Real.sqrt d * R := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hR)
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      exact (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
        ((norm_le_pi_norm x i).trans hx_norm.le) 2).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
    have hv_sum : v = ∑ j : Fin d, ((z j : ℝ) + u j) • c j := by
      ext i; simp only [v, x, c, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, matrixCols_apply_ofLp, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    refine hcov z fun k ↦ ?_
    have hinner : ⟪w k, v⟫_ℝ = ((z k : ℝ) + u k) * ‖w k‖ ^ 2 +
        ∑ j ∈ Finset.Ioi k, ((z j : ℝ) + u j) * ⟪w k, c j⟫_ℝ := by
      rw [hv_sum, inner_sum]; simp_rw [inner_smul_right]
      have hsplit : (Finset.univ : Finset (Fin d)) = insert k (Finset.Iio k ∪ Finset.Ioi k) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Iio,
          Finset.mem_Ioi, true_iff]
        exact (lt_trichotomy j k).elim (fun h ↦ Or.inr (Or.inl h))
          (fun h ↦ h.elim Or.inl (fun h ↦ Or.inr (Or.inr h)))
      rw [hsplit, Finset.sum_insert (by simp),
        Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦
          lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)),
        Finset.sum_eq_zero fun j hj ↦ by
          have hlt := Finset.mem_Iio.mp hj
          dsimp only [w, c]; simp [inner_gramSchmidt_matrixCols_of_le g.val hlt.le, hlt.ne],
        zero_add]
      congr 1; dsimp only [w, c]; simp [inner_gramSchmidt_matrixCols_of_le g.val le_rfl]
    have hdiff : (z k : ℝ) - center k z = ⟪w k, v⟫_ℝ / ‖w k‖ ^ 2 := by
      have hne : ‖w k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (hw_pos k).ne'
      rw [eq_div_iff hne]; dsimp only [center]
      rw [hinner, sub_mul, sub_mul, div_mul_cancel₀ _ hne]; ring
    rw [hdiff, abs_div, abs_of_pos (pow_pos (hw_pos k) 2)]
    exact ((div_le_div_of_nonneg_right (abs_real_inner_le_norm (w k) v)
      (pow_nonneg (hw_pos k).le 2)).trans_eq (by field_simp [(hw_pos k).ne'])).trans
      (div_le_div_of_nonneg_right hv_norm (hw_pos k).le)
  rw [shiftedLatticeCount_def, tsum_eq_sum (s := F) fun z hz ↦
    Set.indicator_of_notMem (fun h ↦ hz (hmem z h)) _]
  refine ((Finset.sum_le_sum fun z _ ↦ Set.indicator_le_self (Metric.ball (0 : Fin d → ℝ) R)
      (1 : (Fin d → ℝ) → ℝ≥0∞) (g.val.mulVec fun i ↦ (z i : ℝ) + u i)).trans_eq
    (by simp : ∑ _z ∈ F, (1 : ℝ≥0∞) = ENNReal.ofReal (F.card : ℝ))).trans ?_
  refine (ENNReal.ofReal_le_ofReal hcard).trans_eq ?_
  congr 1; exact Finset.prod_congr rfl fun k _ ↦ by dsimp only [L]; ring

/-- **Uniform Siegel-envelope upper bound**: for every $g \in \mathrm{SL}(d, \mathbb{R})$,
$u \in \mathbb{R}^d$, and $R \ge 1$, the shifted lattice count in `Metric.ball 0 R` is at most
$R^d \cdot \mathrm{siegelEnvelope}(g)$. -/
theorem shiftedLatticeCount_ball_le_siegelEnvelope {d : ℕ} (g : SL(d, ℝ)) (u : Fin d → ℝ)
    {R : ℝ} (hR : 1 ≤ R) :
    shiftedLatticeCount u (Metric.ball (0 : Fin d → ℝ) R) g ≤
      ENNReal.ofReal (R ^ d * siegelEnvelope g) := by
  refine (shiftedLatticeCount_ball_le_prod_gso g u (by linarith)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [siegelEnvelope_def, show R ^ d = ∏ _k : Fin d, R from by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ ?_
  have : 2 * Real.sqrt d * R / ‖gramSchmidt ℝ (matrixCols g.val) k‖ =
      R * (2 * Real.sqrt d / ‖gramSchmidt ℝ (matrixCols g.val) k‖) := by ring
  linarith

/-! ### 2. $L^p$ ($1 \le p < d$) Integrability on `standardSiegelSet d` -/

section ConeHaarAndDyadicVolume

private lemma two_zpow_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (2 : ℝ) ^ (∑ i ∈ s, f i) = ∏ i ∈ s, (2 : ℝ) ^ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ two_ne_zero, ih]

private lemma locallyCompactSpace_slReal (d : ℕ) : LocallyCompactSpace SL(d, ℝ) := by
  have : LocallyCompactSpace (Matrix (Fin d) (Fin d) ℝ) := Pi.locallyCompactSpace_of_finite
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

private lemma volume_preserving_transpose (d : ℕ) :
    MeasurePreserving (fun A : Fin d → Fin d → ℝ ↦ fun j i ↦ A i j) volume volume := by
  let tr : (Fin d → Fin d → ℝ) ≃ₗ[ℝ] (Fin d → Fin d → ℝ) :=
    { toFun := fun A j i ↦ A i j, invFun := fun A i j ↦ A j i
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have htr_det : |LinearMap.det tr.toLinearMap| = 1 := by
    have hsq : LinearMap.det tr.toLinearMap ^ 2 = 1 := by
      rw [sq, ← LinearMap.det_comp,
        show tr.toLinearMap.comp tr.toLinearMap = LinearMap.id from LinearMap.ext fun _ ↦ rfl,
        LinearMap.det_id]
    nlinarith [sq_abs (LinearMap.det tr.toLinearMap), abs_nonneg (LinearMap.det tr.toLinearMap)]
  have hne : LinearMap.det tr.toLinearMap ≠ 0 := fun h0 ↦ by simp [h0] at htr_det
  refine ⟨(LinearMap.continuous_of_finiteDimensional tr.toLinearMap).measurable, ?_⟩
  change Measure.map tr.toLinearMap volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hne, abs_inv, htr_det, inv_one,
    ENNReal.ofReal_one, one_smul]

private lemma exists_haar_le_cone_volume {d : ℕ} (hd : 1 ≤ d)
    (μ : Measure SL(d, ℝ)) [μ.IsHaarMeasure] :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ E : Set SL(d, ℝ), MeasurableSet E →
      μ E ≤ C * volume {A : Fin d → Fin d → ℝ |
        ∃ t ∈ Set.Ioc (0 : ℝ) 1, ∃ g ∈ E, Matrix.of A = t • g.val} := by
  have : LocallyCompactSpace SL(d, ℝ) := locallyCompactSpace_slReal d
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let posDet : Set (Fin d → Fin d → ℝ) := {A | 0 < (Matrix.of A).det}
  let coneSet : Set (Fin d → Fin d → ℝ) := {A | 0 < (Matrix.of A).det ∧ (Matrix.of A).det ≤ 1}
  have hcont_det : Continuous (fun A : Fin d → Fin d → ℝ ↦ (Matrix.of A).det) :=
    Continuous.matrix_det (continuous_matrix fun i j ↦ continuous_apply_apply i j)
  have hopen_pos : IsOpen posDet := isOpen_lt continuous_const hcont_det
  have hcone_meas : MeasurableSet coneSet :=
    hopen_pos.measurableSet.inter (isClosed_le hcont_det continuous_const).measurableSet
  classical
  let rawProj : (Fin d → Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ :=
    fun A ↦ ((Matrix.of A).det ^ (d : ℝ)⁻¹)⁻¹ • Matrix.of A
  let proj : (Fin d → Fin d → ℝ) → SL(d, ℝ) := fun A ↦
    if h : 0 < (Matrix.of A).det then
      ⟨rawProj A, by
        have ht : ((Matrix.of A).det ^ (d : ℝ)⁻¹) ^ d = (Matrix.of A).det := by
          rw [← Real.rpow_natCast _ d, ← Real.rpow_mul h.le, inv_mul_cancel₀ hd_pos.ne',
            Real.rpow_one]
        rw [Matrix.det_smul, Fintype.card_fin, inv_pow, ht, inv_mul_cancel₀ h.ne']⟩
    else 1
  have hraw_contOn : ContinuousOn rawProj posDet :=
    ((hcont_det.continuousOn.rpow_const fun A hA ↦ Or.inl (ne_of_gt hA)).inv₀
      fun A hA ↦ (Real.rpow_pos_of_pos hA _).ne').smul
      (continuous_matrix fun i j ↦ continuous_apply_apply i j).continuousOn
  have hopen_pre : ∀ U : Set SL(d, ℝ), IsOpen U → IsOpen (posDet ∩ proj ⁻¹' U) := fun U hU ↦ by
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hU
    rw [show posDet ∩ proj ⁻¹' (Subtype.val ⁻¹' W) = posDet ∩ rawProj ⁻¹' W from by
      ext A; refine and_congr_right fun hA ↦ ?_
      change (proj A).val ∈ W ↔ rawProj A ∈ W; simp only [proj, show 0 < (Matrix.of A).det from hA,
        ↓reduceDIte]]
    exact hraw_contOn.isOpen_inter_preimage hopen_pos hW
  have hproj_meas : Measurable proj := measurable_of_isOpen fun U hU ↦ by
    rw [show proj ⁻¹' U = (posDet ∩ proj ⁻¹' U) ∪ (posDetᶜ ∩ proj ⁻¹' U) from
      by ext A; by_cases h : A ∈ posDet <;> simp [h]]
    refine (hopen_pre U hU).measurableSet.union ?_
    by_cases h1 : (1 : SL(d, ℝ)) ∈ U
    · rw [Set.inter_eq_left.mpr fun A hA ↦ by
        change proj A ∈ U; simp only [proj, show ¬ 0 < (Matrix.of A).det from hA, ↓reduceDIte]
        exact h1]
      exact hopen_pos.measurableSet.compl
    · have hempty : posDetᶜ ∩ proj ⁻¹' U = ∅ := Set.eq_empty_of_forall_notMem fun A ⟨hA, hAU⟩ ↦ by
        change proj A ∈ U at hAU
        simp only [proj, show ¬ 0 < (Matrix.of A).det from hA, ↓reduceDIte] at hAU; exact h1 hAU
      rw [hempty]; exact MeasurableSet.empty
  let ν : Measure SL(d, ℝ) := Measure.map proj (volume.restrict coneSet)
  have hν_apply : ∀ {E : Set SL(d, ℝ)}, MeasurableSet E → ν E = volume (coneSet ∩ proj ⁻¹' E) :=
    fun hE ↦ by
      rw [Measure.map_apply hproj_meas hE, Measure.restrict_apply (hproj_meas hE), Set.inter_comm]
  have hcone_eq : ∀ E : Set SL(d, ℝ), coneSet ∩ proj ⁻¹' E =
      {A : Fin d → Fin d → ℝ | ∃ t ∈ Set.Ioc (0 : ℝ) 1, ∃ g ∈ E, Matrix.of A = t • g.val} := by
    intro E; ext A; constructor
    · rintro ⟨⟨hpos, hle⟩, hE⟩
      have ht_pos : 0 < (Matrix.of A).det ^ (d : ℝ)⁻¹ := Real.rpow_pos_of_pos hpos _
      refine ⟨(Matrix.of A).det ^ (d : ℝ)⁻¹,
        ⟨ht_pos, Real.rpow_le_one hpos.le hle (by positivity)⟩, proj A, hE, ?_⟩
      simp only [proj, hpos, ↓reduceDIte, rawProj, smul_smul,
        mul_inv_cancel₀ ht_pos.ne', one_smul]
    · rintro ⟨t, ⟨ht0, ht1⟩, g, hg, hA⟩
      have hdet : (Matrix.of A).det = t ^ d := by
        rw [hA, Matrix.det_smul, Fintype.card_fin, g.property, mul_one]
      have hpos : 0 < (Matrix.of A).det := hdet ▸ pow_pos ht0 d
      have hproj_eq : proj A = g := by
        apply Subtype.ext; simp only [proj, hpos, ↓reduceDIte, rawProj]
        rw [show (Matrix.of A).det ^ (d : ℝ)⁻¹ = t from by
          rw [hdet, ← Real.rpow_natCast t d, ← Real.rpow_mul ht0.le,
            mul_inv_cancel₀ hd_pos.ne', Real.rpow_one],
          hA, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
      exact ⟨⟨hpos, hdet ▸ pow_le_one₀ ht0.le ht1⟩, by simpa [hproj_eq] using hg⟩
  have hν_inv : ν.IsMulLeftInvariant := ⟨fun h ↦ by
    ext E hE
    rw [Measure.map_apply (continuous_const_mul h).measurable hE,
      hν_apply ((continuous_const_mul h).measurable hE), hν_apply hE]
    let L : (Fin d → Fin d → ℝ) → (Fin d → Fin d → ℝ) := fun A i j ↦ (h.val * Matrix.of A) i j
    have hL_mp : MeasurePreserving L volume volume := by
      have hmul_mp : MeasurePreserving (fun x : Fin d → ℝ ↦ h.val.mulVec x) volume volume :=
        ⟨(continuous_pi fun i ↦ by
          simp only [Matrix.mulVec, dotProduct]
          exact continuous_sum_real Finset.univ fun j _ ↦
            continuous_const.mul (continuous_apply j)).measurable, map_mulVec_volume h⟩
      rw [show L = (fun B j i ↦ B i j) ∘ (fun B j ↦ h.val.mulVec (B j)) ∘ (fun A j i ↦ A i j) from
        by funext A i j; simp [L, Matrix.mul_apply, Matrix.mulVec, dotProduct]]
      exact (volume_preserving_transpose d).comp
        ((volume_preserving_pi fun _ : Fin d ↦ hmul_mp).comp (volume_preserving_transpose d))
    have hpre : coneSet ∩ proj ⁻¹' ((h * ·) ⁻¹' E) = L ⁻¹' (coneSet ∩ proj ⁻¹' E) := by
      ext A
      have hdet_eq : (Matrix.of (L A)).det = (Matrix.of A).det := by
        change (h.val * Matrix.of A).det = _; rw [Matrix.det_mul, h.property, one_mul]
      simp only [Set.mem_inter_iff, Set.mem_preimage, coneSet, Set.mem_ofPred, hdet_eq]
      refine and_congr_right fun ⟨hpos, _⟩ ↦ ?_
      rw [show proj (L A) = h * proj A from Subtype.ext <| by
        simp only [proj, hpos, ↓reduceDIte, rawProj, hdet_eq]
        change _ • (h.val * Matrix.of A) = h.val * (_ • Matrix.of A); rw [Matrix.mul_smul]]
    rw [hpre, hL_mp.measure_preimage (hcone_meas.inter (hproj_meas hE)).nullMeasurableSet]⟩
  have hν_fin : IsFiniteMeasureOnCompacts ν := ⟨fun K hK ↦ by
    rw [hν_apply hK.measurableSet, hcone_eq]
    let toFn : SL(d, ℝ) → (Fin d → Fin d → ℝ) := fun g i j ↦ g.val i j
    have htoFn_cont : Continuous toFn := continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply_apply i j).comp Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous
    obtain ⟨R, hR⟩ := (hK.image htoFn_cont).isBounded.subset_closedBall (0 : Fin d → Fin d → ℝ)
    let M : ℝ := max R 0
    have hsub : {A : Fin d → Fin d → ℝ |
        ∃ t ∈ Set.Ioc (0 : ℝ) 1, ∃ g ∈ K, Matrix.of A = t • g.val} ⊆
        Set.univ.pi fun _ : Fin d ↦ Set.univ.pi fun _ : Fin d ↦ Set.Icc (-M) M := by
      rintro A ⟨t, ⟨ht0, ht1⟩, g, hg, hA⟩ i _ j _
      have hgR : ‖toFn g‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨g, hg, rfl⟩
      have hij : |g.val i j| ≤ M :=
        ((by simpa [Real.norm_eq_abs] using norm_le_pi_norm (toFn g i) j : |g.val i j| ≤ _).trans
          ((norm_le_pi_norm (toFn g) i).trans hgR)).trans (le_max_left _ _)
      have hAij : A i j = t * g.val i j :=
        congrArg (fun B : Matrix (Fin d) (Fin d) ℝ ↦ B i j) hA
      rw [Set.mem_Icc, ← abs_le, hAij, abs_mul, abs_of_pos ht0]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht1).trans hij
    exact lt_of_le_of_lt (measure_mono hsub)
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top⟩
  have hν_open : Measure.IsOpenPosMeasure ν := ⟨fun U hU ⟨g₀, hg₀⟩ ↦ by
    rw [hν_apply hU.measurableSet]
    let V : Set (Fin d → Fin d → ℝ) := {A | (Matrix.of A).det < 1} ∩ (posDet ∩ proj ⁻¹' U)
    have hV_ne : V.Nonempty := by
      let A₀ : Fin d → Fin d → ℝ := fun i j ↦ (1 / 2 : ℝ) * g₀.val i j
      have hdet₀ : (Matrix.of A₀).det = (1 / 2 : ℝ) ^ d := by
        rw [show Matrix.of A₀ = (1 / 2 : ℝ) • g₀.val from by ext i j; rfl,
          Matrix.det_smul, Fintype.card_fin, g₀.property, mul_one]
      have hpos₀ : 0 < (Matrix.of A₀).det := hdet₀ ▸ by positivity
      have hproj₀ : proj A₀ = g₀ := Subtype.ext <| by
        simp only [proj, hpos₀, ↓reduceDIte, rawProj]
        rw [show (Matrix.of A₀).det ^ (d : ℝ)⁻¹ = (1 / 2 : ℝ) from by
          rw [hdet₀, ← Real.rpow_natCast (1 / 2 : ℝ) d, ← Real.rpow_mul (by norm_num),
            mul_inv_cancel₀ hd_pos.ne', Real.rpow_one]]
        ext i j; simp [A₀]
      exact ⟨A₀, show (Matrix.of A₀).det < 1 from hdet₀ ▸ pow_lt_one₀ (by norm_num) (by norm_num)
        (by omega), hpos₀, by simpa [hproj₀] using hg₀⟩
    exact ne_of_gt (lt_of_lt_of_le
      (((isOpen_lt hcont_det continuous_const).inter (hopen_pre U hU)).measure_pos volume hV_ne)
      (measure_mono fun A ⟨h1, h2, h3⟩ ↦ ⟨⟨h2, h1.le⟩, h3⟩))⟩
  have : ν.IsHaarMeasure := ⟨⟩
  have hμ_eq : μ = Measure.haarScalarFactor μ ν • ν := Measure.isMulLeftInvariant_eq_smul μ ν
  refine ⟨(Measure.haarScalarFactor μ ν : ℝ≥0∞), ENNReal.coe_lt_top, fun E hE ↦ ?_⟩
  rw [congrArg (fun m : Measure SL(d, ℝ) ↦ m E) hμ_eq, smul_apply, ENNReal.smul_def, smul_eq_mul,
    hν_apply hE, hcone_eq]

private lemma volume_fiber_rad_le {d k : ℕ} (hk : k < d)
    (x : Fin k → EuclideanSpace ℝ (Fin d)) (hx_ne : ∀ j : Fin k, gramSchmidt ℝ x j ≠ 0)
    {R : ℝ} (hR : 0 < R) :
    volume {y : EuclideanSpace ℝ (Fin d) |
      (∀ j : Fin k, |⟪gramSchmidt ℝ x j, y⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2| < 1) ∧
      ‖y - ∑ j : Fin k, (⟪gramSchmidt ℝ x j, y⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2) •
          gramSchmidt ℝ x j‖ < R} ≤
      ENNReal.ofReal ((2 : ℝ) ^ d * (∏ j : Fin k, ‖gramSchmidt ℝ x j‖) * R ^ (d - k)) := by
  let w : Fin k → EuclideanSpace ℝ (Fin d) := fun j ↦ gramSchmidt ℝ x j
  have hw_pos : ∀ j : Fin k, 0 < ‖w j‖ := fun j ↦ norm_pos_iff.mpr (hx_ne j)
  let v : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦
    if h : i.val < k then ‖w ⟨i.val, h⟩‖⁻¹ • w ⟨i.val, h⟩ else 0
  have hv_orth : Orthonormal ℝ ({i : Fin d | i.val < k}.domRestrict v) := by
    rw [orthonormal_iff_ite]; intro a b
    have ha : a.val.val < k := a.property; have hb : b.val.val < k := b.property
    simp only [Set.domRestrict_apply, v, ha, hb, ↓reduceDIte, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    by_cases hab : a = b
    · subst hab; rw [real_inner_self_eq_norm_sq, ← mul_assoc, ← sq, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero 2 (hw_pos _).ne')]; simp
    · have hne : (⟨a.val.val, ha⟩ : Fin k) ≠ ⟨b.val.val, hb⟩ := fun h ↦
        hab (Subtype.ext (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)))
      dsimp only [w]; simp [gramSchmidt_orthogonal ℝ x hne, hab]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (E := EuclideanSpace ℝ (Fin d)) (by simp) hv_orth
  have hb_lt : ∀ j : Fin k, b ⟨j.val, lt_trans j.isLt hk⟩ = ‖w j‖⁻¹ • w j := fun j ↦ by
    simpa [v, j.isLt] using hb ⟨j.val, lt_trans j.isLt hk⟩ j.isLt
  let rad : Fin d → ℝ := fun i ↦ if h : i.val < k then ‖w ⟨i.val, h⟩‖ else R
  let box : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ Set.Ioo (-rad i) (rad i)
  let e : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) := fun y ↦ (b.repr y).ofLp
  have he_mp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_ofLp (Fin d)).comp b.measurePreserving_repr
  have hsub : {y : EuclideanSpace ℝ (Fin d) |
      (∀ j : Fin k, |⟪w j, y⟫_ℝ / ‖w j‖ ^ 2| < 1) ∧
      ‖y - ∑ j : Fin k, (⟪w j, y⟫_ℝ / ‖w j‖ ^ 2) • w j‖ < R} ⊆ e ⁻¹' box := by
    intro y ⟨hy_shear, hy_norm⟩ i _
    have hcoord : e y i = ⟪b i, y⟫_ℝ := OrthonormalBasis.repr_apply_apply b y i
    by_cases hik : i.val < k
    · let j : Fin k := ⟨i.val, hik⟩
      have hlt := hy_shear j
      rw [abs_div, abs_of_pos (pow_pos (hw_pos j) 2), div_lt_one (pow_pos (hw_pos j) 2)] at hlt
      have habs : |e y i| < ‖w j‖ := by
        rw [hcoord, show i = ⟨j.val, lt_trans j.isLt hk⟩ from Fin.ext rfl, hb_lt j,
          inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_pos (inv_pos.mpr (hw_pos j)),
          inv_mul_lt_iff₀ (hw_pos j)]
        simpa [sq] using hlt
      simpa [rad, hik, j] using abs_lt.mp habs
    · let yperp := y - ∑ j : Fin k, (⟪w j, y⟫_ℝ / ‖w j‖ ^ 2) • w j
      have hbi_orth : ∀ j : Fin k, ⟪b i, w j⟫_ℝ = 0 := fun j ↦ by
        have h0 := b.orthonormal.2 (show i ≠ ⟨j.val, lt_trans j.isLt hk⟩ from
          fun h ↦ hik (by rw [h]; exact j.isLt))
        dsimp only at h0; rw [hb_lt j, inner_smul_right] at h0
        exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (hw_pos j).ne')
      have hinner_perp : ⟪b i, yperp⟫_ℝ = e y i := by
        rw [hcoord]; simp only [yperp, inner_sub_right, inner_sum, inner_smul_right]
        rw [Finset.sum_eq_zero fun j _ ↦ by rw [hbi_orth j, mul_zero], sub_zero]
      have hle_perp : |e y i| ≤ ‖yperp‖ := by
        rw [← hinner_perp]
        simpa [b.orthonormal.1 i, one_mul] using abs_real_inner_le_norm (b i) yperp
      simpa [rad, hik] using abs_lt.mp (lt_of_le_of_lt hle_perp hy_norm)
  calc volume {y : EuclideanSpace ℝ (Fin d) |
        (∀ j : Fin k, |⟪w j, y⟫_ℝ / ‖w j‖ ^ 2| < 1) ∧
        ‖y - ∑ j : Fin k, (⟪w j, y⟫_ℝ / ‖w j‖ ^ 2) • w j‖ < R}
      ≤ volume (e ⁻¹' box) := measure_mono hsub
    _ = volume box :=
        he_mp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet
    _ = ∏ i : Fin d, ENNReal.ofReal (rad i - -rad i) := Real.volume_pi_Ioo
    _ = ENNReal.ofReal (∏ i : Fin d, (2 * rad i)) := by
        simp_rw [sub_neg_eq_add, ← two_mul]
        rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by
          dsimp only [rad]; split_ifs
          · linarith [hw_pos ⟨i.val, by assumption⟩]
          · linarith]
    _ = ENNReal.ofReal ((2 : ℝ) ^ d * (∏ j : Fin k, ‖w j‖) * R ^ (d - k)) := by
        congr 1; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_assoc]
        congr 1
        let sFin : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ i.val < k
        have hsFin : sFin = Finset.univ.image (Fin.castLE hk.le) := by
          ext i; simp only [sFin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hhi ↦ ⟨⟨i.val, hhi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin d ↦ i.val < k)]
        have hleft : ∏ i ∈ sFin, rad i = ∏ j : Fin k, ‖w j‖ := by
          rw [hsFin, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castLE_injective hk.le h)]
          exact Finset.prod_congr rfl fun j _ ↦ by simp [rad, j.isLt]
        have hcard_ge : (Finset.univ.filter fun i : Fin d ↦ ¬ i.val < k).card = d - k := by
          have hadd := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin d))) (p := fun i : Fin d ↦ i.val < k)
          have hlt : sFin.card = k := by
            rw [hsFin, Finset.card_image_of_injective _ (Fin.castLE_injective hk.le),
              Finset.card_fin]
          rw [Finset.card_fin] at hadd; change sFin.card + _ = d at hadd; omega
        have hright : ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ i.val < k), rad i =
            R ^ (d - k) := by
          rw [Finset.prod_congr rfl (g := fun _ ↦ R) fun i hhi ↦ by
              simp [rad, (Finset.mem_filter.mp hhi).2], Finset.prod_const, hcard_ge]
        rw [hleft, hright]

private lemma gramSchmidt_castSucc_snoc {k d : ℕ}
    (x : Fin k → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) (j : Fin k) :
    gramSchmidt ℝ (Fin.snoc x y) j.castSucc = gramSchmidt ℝ x j := by
  have hIio : ∀ a : Fin k, Finset.Iio a.castSucc = (Finset.Iio a).image Fin.castSucc := fun a ↦ by
    ext i; simp only [Finset.mem_Iio, Finset.mem_image]
    exact ⟨fun hi ↦ ⟨⟨i.val, lt_trans hi a.isLt⟩, hi, Fin.ext rfl⟩,
      fun ⟨b, hb, hba⟩ ↦ hba ▸ Fin.castSucc_lt_castSucc_iff.mpr hb⟩
  induction j using WellFoundedLT.induction with | ind j ih =>
  rw [gramSchmidt_def, gramSchmidt_def, Fin.snoc_castSucc, hIio j,
    Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)]
  congr 1; exact Finset.sum_congr rfl fun i hi ↦ by rw [ih i (Finset.mem_Iio.mp hi)]

private lemma measurable_gramSchmidt_tuple {k d : ℕ} (j : Fin k) :
    Measurable (fun x : Fin k → EuclideanSpace ℝ (Fin d) ↦ gramSchmidt ℝ x j) := by
  induction j using WellFoundedLT.induction with | ind j ih =>
  have heq : (fun x : Fin k → EuclideanSpace ℝ (Fin d) ↦ gramSchmidt ℝ x j) =
      fun x ↦ x j - ∑ i ∈ Finset.Iio j,
        (⟪gramSchmidt ℝ x i, x j⟫_ℝ / ‖gramSchmidt ℝ x i‖ ^ 2) • gramSchmidt ℝ x i := by
    funext x; rw [gramSchmidt_def]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Submodule.starProjection_singleton]; rfl
  rw [heq]; refine (measurable_pi_apply j).sub (Finset.measurable_sum _ fun i hi ↦ ?_)
  have hmi := ih i (Finset.mem_Iio.mp hi)
  exact ((continuous_inner.measurable.comp (hmi.prodMk (measurable_pi_apply j))).div
    (hmi.norm.pow_const 2)).smul hmi

private def dyadicTupleSet {d : ℕ} (m : Fin d → ℤ) (k : ℕ) :
    Set (Fin k → EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ j : Fin k, gramSchmidt ℝ x j ≠ 0) ∧
    (∀ i j : Fin k, i < j → |⟪gramSchmidt ℝ x i, x j⟫_ℝ / ‖gramSchmidt ℝ x i‖ ^ 2| < 1) ∧
    (∀ (j : Fin k) (hj : j.val < d), ‖gramSchmidt ℝ x j‖ < (2 : ℝ) ^ (m ⟨j.val, hj⟩ + 1))}

private lemma measurableSet_dyadicTupleSet {d : ℕ} (m : Fin d → ℤ) (k : ℕ) :
    MeasurableSet (dyadicTupleSet m k) := by
  have h1 : MeasurableSet {x : Fin k → EuclideanSpace ℝ (Fin d) |
      ∀ j : Fin k, gramSchmidt ℝ x j ≠ 0} := by
    rw [ofPred_forall]; exact MeasurableSet.iInter fun j ↦
      ((measurableSet_singleton 0).preimage (measurable_gramSchmidt_tuple j)).compl
  have h2 : MeasurableSet {x : Fin k → EuclideanSpace ℝ (Fin d) |
      ∀ i j : Fin k, i < j → |⟪gramSchmidt ℝ x i, x j⟫_ℝ / ‖gramSchmidt ℝ x i‖ ^ 2| < 1} := by
    simp_rw [ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (continuous_abs.measurable.comp ((continuous_inner.measurable.comp
        ((measurable_gramSchmidt_tuple i).prodMk (measurable_pi_apply j))).div
          ((measurable_gramSchmidt_tuple i).norm.pow_const 2))) measurable_const
  have h3 : MeasurableSet {x : Fin k → EuclideanSpace ℝ (Fin d) |
      ∀ (j : Fin k) (hj : j.val < d), ‖gramSchmidt ℝ x j‖ < (2 : ℝ) ^ (m ⟨j.val, hj⟩ + 1)} := by
    simp_rw [ofPred_forall]; exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_gramSchmidt_tuple j).norm measurable_const
  exact h1.inter (h2.inter h3)

private lemma volume_dyadicTupleSet_le {d : ℕ} (m : Fin d → ℤ) :
    volume (dyadicTupleSet m d) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((d : ℤ) * d +
        ∑ j : Fin d, ((2 * (d : ℤ) - 1 - 2 * (j.val : ℤ)) * (m j + 1)))) := by
  let stepExp : ∀ i : ℕ, i < d → ℤ := fun i hi ↦
    (d : ℤ) + (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < i), (m j + 1)) +
      ((d - i : ℕ) : ℤ) * (m ⟨i, hi⟩ + 1)
  have hstep : ∀ k : ℕ, (hk : k ≤ d) →
      volume (dyadicTupleSet m k) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (∑ i : Fin k, stepExp i.val (lt_of_lt_of_le i.isLt hk))) := by
    intro k hk; induction k with
    | zero =>
      have h : (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin d))) Set.univ = 1 := by
        rw [show (Set.univ : Set (Fin 0 → EuclideanSpace ℝ (Fin d))) =
          Set.univ.pi fun _ ↦ Set.univ from by ext; simp, MeasureTheory.volume_pi_pi]; simp
      simpa using (measure_mono (Set.subset_univ _)).trans h.le
    | succ k ih =>
      have hk_lt : k < d := by omega
      let e := MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin d)) (Fin.last k)
      have he_mp := volume_preserving_piFinSuccAbove
        (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin d)) (Fin.last k)
      have he_symm_eq : ∀ y x, e.symm (y, x) = Fin.snoc x y := fun y x ↦ by
        funext i; rw [show e.symm (y, x) i = Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin d))
          (Fin.last k) y x i from rfl, Fin.insertNth_last]; rfl
      have hslice : ∀ (x : Fin k → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)),
          Fin.snoc x y ∈ dyadicTupleSet m (k + 1) → x ∈ dyadicTupleSet m k ∧
          (∀ j : Fin k, |⟪gramSchmidt ℝ x j, y⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2| < 1) ∧
          ‖y - ∑ j : Fin k, (⟪gramSchmidt ℝ x j, y⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2) •
              gramSchmidt ℝ x j‖ < (2 : ℝ) ^ (m ⟨k, hk_lt⟩ + 1) := by
        intro x y ⟨hne, hshear, hnorm⟩
        refine ⟨⟨fun j ↦ by simpa [gramSchmidt_castSucc_snoc] using hne j.castSucc,
          fun i j hij ↦ by
            simpa [gramSchmidt_castSucc_snoc, Fin.snoc_castSucc] using
              hshear i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij),
          fun j hj ↦ by simpa [gramSchmidt_castSucc_snoc] using hnorm j.castSucc hj⟩,
          fun j ↦ by
            simpa [gramSchmidt_castSucc_snoc, Fin.snoc_last] using
              hshear j.castSucc (Fin.last k) (Fin.castSucc_lt_last j), ?_⟩
        have hIio_last : Finset.Iio (Fin.last k) = Finset.univ.image Fin.castSucc := by
          ext i; simp only [Finset.mem_Iio, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ Fin.castSucc_lt_last j⟩
        have hgs_last : gramSchmidt ℝ (Fin.snoc x y) (Fin.last k) = y - ∑ j : Fin k,
            (⟪gramSchmidt ℝ x j, y⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2) • gramSchmidt ℝ x j := by
          rw [gramSchmidt_def, Fin.snoc_last, hIio_last,
            Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
            rw [gramSchmidt_castSucc_snoc, Submodule.starProjection_singleton]; rfl
        simpa [hgs_last] using hnorm (Fin.last k) hk_lt
      let stepConst : ℝ := (2 : ℝ) ^ (stepExp k hk_lt)
      have hfiber : ∀ x ∈ dyadicTupleSet m k,
          volume {y : EuclideanSpace ℝ (Fin d) | Fin.snoc x y ∈ dyadicTupleSet m (k + 1)} ≤
            ENNReal.ofReal stepConst := fun x hx ↦ by
        let R : ℝ := (2 : ℝ) ^ (m ⟨k, hk_lt⟩ + 1)
        have hprod_le : (∏ j : Fin k, ‖gramSchmidt ℝ x j‖) ≤
            (2 : ℝ) ^ (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < k), (m j + 1)) := by
          have hfilt : Finset.univ.filter (fun j : Fin d ↦ j.val < k) =
              Finset.univ.image (Fin.castLE hk_lt.le) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.isLt⟩
          rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hk_lt.le h),
            two_zpow_sum]
          exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦
            (hx.2.2 j (lt_trans j.isLt hk_lt)).le
        have hreal : (2 : ℝ) ^ d * (∏ j : Fin k, ‖gramSchmidt ℝ x j‖) * R ^ (d - k) ≤
            stepConst := by
          rw [show stepConst = (2 : ℝ) ^ (d : ℤ) *
              (2 : ℝ) ^ (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < k), (m j + 1)) *
              (2 : ℝ) ^ (((d - k : ℕ) : ℤ) * (m ⟨k, hk_lt⟩ + 1)) from by
            dsimp only [stepConst, stepExp]; rw [zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero],
            show R ^ (d - k) = (2 : ℝ) ^ (((d - k : ℕ) : ℤ) * (m ⟨k, hk_lt⟩ + 1)) from by
              dsimp only [R]; rw [← zpow_natCast, ← zpow_mul, mul_comm], zpow_natCast]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprod_le (by positivity)) (by positivity)
        refine (measure_mono ?_).trans ((volume_fiber_rad_le hk_lt x hx.1
          (zpow_pos two_pos _)).trans (ENNReal.ofReal_le_ofReal hreal))
        intro y hy; exact ⟨(hslice x y hy).2.1, (hslice x y hy).2.2⟩
      let T := e.symm ⁻¹' dyadicTupleSet m (k + 1)
      have hvol : volume (dyadicTupleSet m (k + 1)) ≤
          ENNReal.ofReal stepConst * volume (dyadicTupleSet m k) := by
        rw [(he_mp.symm.measure_preimage
          (measurableSet_dyadicTupleSet m (k + 1)).nullMeasurableSet).symm]
        change (volume.prod volume) T ≤ _
        rw [Measure.prod_apply_symm ((measurableSet_dyadicTupleSet m (k + 1)).preimage
          e.symm.measurable)]
        calc ∫⁻ x, volume ((fun y ↦ (y, x)) ⁻¹' T) ∂volume
            ≤ ∫⁻ x, (dyadicTupleSet m k).indicator
                (fun _ ↦ ENNReal.ofReal stepConst) x ∂volume := lintegral_mono fun x ↦ by
              by_cases hx : x ∈ dyadicTupleSet m k
              · rw [Set.indicator_of_mem hx,
                  show (fun y ↦ (y, x)) ⁻¹' T = {y | Fin.snoc x y ∈ dyadicTupleSet m (k + 1)} from
                    by ext y; simp [T, he_symm_eq]]
                exact hfiber x hx
              · have hempty : (fun y ↦ (y, x)) ⁻¹' T = ∅ :=
                  Set.eq_empty_of_forall_notMem fun y hy ↦
                    hx (hslice x y (by simpa [T, he_symm_eq] using hy)).1
                rw [Set.indicator_of_notMem hx, hempty, measure_empty]
          _ = ENNReal.ofReal stepConst * volume (dyadicTupleSet m k) := by
              rw [lintegral_indicator (measurableSet_dyadicTupleSet m k), setLIntegral_const]
      refine (hvol.trans (mul_le_mul_right (ih (by omega)) _)).trans_eq ?_
      rw [← ENNReal.ofReal_mul (zpow_nonneg zero_le_two _)]; congr 1
      rw [← zpow_add₀ two_ne_zero, Fin.sum_univ_castSucc, add_comm]; rfl
  refine (hstep d le_rfl).trans (le_of_eq (congrArg ENNReal.ofReal (congrArg ((2 : ℝ) ^ ·) ?_)))
  have hsum_swap :
      (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < i.val), (m j + 1)) =
        ∑ j : Fin d, ((d - 1 - j.val : ℕ) : ℤ) * (m j + 1) := by
    calc ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < i.val), (m j + 1)
        = ∑ j : Fin d, ∑ _i ∈ Finset.univ.filter (fun i : Fin d ↦ j.val < i.val), (m j + 1) := by
          simp_rw [Finset.sum_filter]; exact Finset.sum_comm
      _ = ∑ j : Fin d, ((d - 1 - j.val : ℕ) : ℤ) * (m j + 1) := Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.sum_const, nsmul_eq_mul,
            show Finset.univ.filter (fun i : Fin d ↦ j.val < i.val) = Finset.Ioi j from
              by ext i; simp [Finset.mem_Ioi], Fin.card_Ioi]
  dsimp only [stepExp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, hsum_swap, add_assoc, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj1 : ((d - 1 - j.val : ℕ) : ℤ) = (d : ℤ) - 1 - (j.val : ℤ) := by omega
  have hj2 : ((d - j.val : ℕ) : ℤ) = (d : ℤ) - (j.val : ℤ) := by omega
  rw [hj1, hj2]; ring

private def dyadicShell {d : ℕ} (m : Fin d → ℤ) : Set SL(d, ℝ) :=
  {g ∈ standardSiegelSet d |
    ∀ k : Fin d, (2 : ℝ) ^ (m k) ≤ ‖gramSchmidt ℝ (matrixCols g.val) k‖ ∧
      ‖gramSchmidt ℝ (matrixCols g.val) k‖ < (2 : ℝ) ^ (m k + 1)}

private def validShellSet (d : ℕ) : Set (Fin d → ℤ) :=
  {m : Fin d → ℤ | -(d : ℤ) ≤ ∑ k : Fin d, m k ∧ ∑ k : Fin d, m k ≤ 0 ∧
    ∀ (k : Fin d) (hk : k.val + 1 < d), m k ≤ m ⟨k.val + 1, hk⟩ + 1}

private lemma measurableSet_dyadicShell {d : ℕ} (m : Fin d → ℤ) :
    MeasurableSet (dyadicShell m) := by
  rw [show dyadicShell m = standardSiegelSet d ∩ ⋂ k : Fin d,
    (fun g : SL(d, ℝ) ↦ ‖gramSchmidt ℝ (matrixCols g.val) k‖) ⁻¹'
      Set.Ico ((2 : ℝ) ^ (m k)) ((2 : ℝ) ^ (m k + 1)) from
    by ext g; simp [dyadicShell, Set.mem_Ico]]
  exact (measurableSet_standardSiegelSet d).inter (MeasurableSet.iInter fun k ↦
    measurableSet_Ico.preimage (continuous_gramSchmidt_matrixCols_sl d k).norm.measurable)

private lemma standardSiegelSet_subset_iUnion_dyadicShell (d : ℕ) :
    standardSiegelSet d ⊆ ⋃ m : validShellSet d, dyadicShell m.val := by
  intro g hg
  let w := gramSchmidt ℝ (matrixCols g.val)
  have hw_pos : ∀ k : Fin d, 0 < ‖w k‖ := fun k ↦
    norm_pos_iff.mpr (gramSchmidt_ne_zero k (linearIndependent_matrixCols_sl g))
  let m : Fin d → ℤ := fun k ↦ ⌊Real.logb 2 ‖w k‖⌋
  have hm_bd : ∀ k : Fin d, (2 : ℝ) ^ (m k) ≤ ‖w k‖ ∧ ‖w k‖ < (2 : ℝ) ^ (m k + 1) := fun k ↦ by
    have hlog := Real.rpow_logb two_pos (by norm_num) (hw_pos k)
    refine ⟨?_, ?_⟩
    · rw [← Real.rpow_intCast (2 : ℝ) (m k), ← hlog]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (Int.floor_le _)
    · rw [← Real.rpow_intCast (2 : ℝ) (m k + 1), ← hlog]
      refine Real.rpow_lt_rpow_of_exponent_lt one_lt_two ?_
      push_cast; exact Int.lt_floor_add_one _
  have hm_valid : m ∈ validShellSet d := by
    have hprod1 : ∏ k : Fin d, ‖w k‖ = 1 := prod_norm_gramSchmidt_matrixCols_eq_one g
    have hsum_le : ∑ k : Fin d, m k ≤ 0 := (zpow_le_zpow_iff_right₀ one_lt_two).mp <| by
      rw [two_zpow_sum, zpow_zero, ← hprod1]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ zpow_nonneg zero_le_two _) fun k _ ↦ (hm_bd k).1
    have hsum_ge : -(d : ℤ) ≤ ∑ k : Fin d, m k := by
      have hle := (zpow_le_zpow_iff_right₀ one_lt_two).mp (show (2 : ℝ) ^ (0 : ℤ) ≤
          (2 : ℝ) ^ (∑ k : Fin d, (m k + 1)) by
        rw [two_zpow_sum, zpow_zero, ← hprod1]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ (hm_bd k).2.le)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hle
      omega
    have hstep : ∀ (k : Fin d) (hk : k.val + 1 < d), m k ≤ m ⟨k.val + 1, hk⟩ + 1 := fun k hk ↦ by
      let k' : Fin d := ⟨k.val + 1, hk⟩
      have h1 : (2 : ℝ) ^ (2 * m k) ≤ ‖w k‖ ^ 2 := by
        rw [mul_comm, zpow_mul, zpow_two]
        simpa [sq] using pow_le_pow_left₀ (zpow_nonneg zero_le_two _) (hm_bd k).1 2
      have h2 : 2 * ‖w k'‖ ^ 2 < (2 : ℝ) ^ (2 * m k' + 3) := by
        have hlt := pow_lt_pow_left₀ (hm_bd k').2 (norm_nonneg _) two_ne_zero
        have heq : 2 * ((2 : ℝ) ^ (m k' + 1)) ^ 2 = (2 : ℝ) ^ (2 * m k' + 3) := by
          rw [← zpow_natCast _ 2, ← zpow_mul, ← zpow_one_add₀ two_ne_zero]; congr 1; ring
        linarith
      have hlt := (zpow_lt_zpow_iff_right₀ one_lt_two).mp
        (lt_of_le_of_lt (h1.trans ((mem_standardSiegelSet_iff.mp hg).2 k hk)) h2)
      dsimp only [k'] at hlt; omega
    exact ⟨hsum_ge, hsum_le, hstep⟩
  exact Set.mem_iUnion.mpr ⟨⟨m, hm_valid⟩, hg, hm_bd⟩

private lemma card_filter_val_le {d : ℕ} (k : Fin (d - 1)) :
    (Finset.univ.filter (fun j : Fin d ↦ j.val ≤ k.val)).card = k.val + 1 := by
  have hk : k.val + 1 ≤ d := by have := k.isLt; omega
  rw [show Finset.univ.filter (fun j : Fin d ↦ j.val ≤ k.val) =
      Finset.univ.image (Fin.castLE hk) from by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hj ↦ ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩,
      fun ⟨i, hi⟩ ↦ by rw [← hi]; exact Nat.lt_succ_iff.mp i.isLt⟩,
    Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin]

private lemma abel_sum_zero_weight {d : ℕ} (hd : 1 ≤ d) (w f : Fin d → ℝ)
    (hw : ∑ j : Fin d, w j = 0) :
    ∑ j : Fin d, w j * f j =
      -∑ k : Fin (d - 1),
        (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val ≤ k.val), w j) *
          (f ⟨k.val + 1, by omega⟩ - f ⟨k.val, by omega⟩) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let P : Fin (m + 1) → ℝ := fun k ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val ≤ k.val), w j
  have hP_last : P (Fin.last m) = 0 := by
    have hu : Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val ≤ (Fin.last m).val) = Finset.univ :=
      by ext j; simp [Nat.lt_succ_iff.mp j.isLt]
    exact (Finset.sum_congr hu fun _ _ ↦ rfl).trans hw
  have hP_zero : P 0 = w 0 := by
    have h0 : Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val ≤ (0 : Fin (m + 1)).val) = {0} := by
      refine Finset.ext fun j ↦ ?_; rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ Fin.ext (Nat.le_zero.mp h), fun h ↦ ⟨Finset.mem_univ _, by simp [h]⟩⟩
    exact (Finset.sum_congr h0 fun _ _ ↦ rfl).trans (Finset.sum_singleton _ _)
  have hP_step : ∀ k : Fin m, P k.succ = P k.castSucc + w k.succ := fun k ↦ by
    have hfilt : Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val ≤ k.val + 1) =
        insert k.succ (Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val ≤ k.val)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.val_succ]; omega
    simp only [P, Fin.val_succ, Fin.val_castSucc, hfilt]
    rw [Finset.sum_insert (by simp [Fin.val_succ]), add_comm]
  have htel : ∑ k : Fin m, P k.succ * f k.succ - ∑ k : Fin m, P k.castSucc * f k.castSucc =
      -(w 0 * f 0) := by
    have h1 := Fin.sum_univ_succ (fun j : Fin (m + 1) ↦ P j * f j)
    have h2 := Fin.sum_univ_castSucc (fun j : Fin (m + 1) ↦ P j * f j)
    rw [hP_zero] at h1; rw [hP_last, zero_mul, add_zero] at h2; linarith
  have hdiff : ∑ k : Fin m, P k.castSucc * (f k.succ - f k.castSucc) =
      -(∑ j : Fin (m + 1), w j * f j) := by
    have hsplit : ∑ k : Fin m, P k.castSucc * (f k.succ - f k.castSucc) =
        (∑ k : Fin m, P k.succ * f k.succ - ∑ k : Fin m, P k.castSucc * f k.castSucc) -
          ∑ k : Fin m, w k.succ * f k.succ := by
      simp_rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hP_step k]; ring
    rw [hsplit, htel, Fin.sum_univ_succ]; ring
  rw [show ∑ k : Fin (m + 1 - 1),
      (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val ≤ k.val), w j) *
        (f ⟨k.val + 1, by omega⟩ - f ⟨k.val, by omega⟩) =
      ∑ k : Fin m, P k.castSucc * (f k.succ - f k.castSucc) from rfl, hdiff, neg_neg]

private lemma sum_lin_weights_le {d : ℕ} (k : ℕ) (hk : k < d) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val ≤ k), ((d : ℝ) - 1 - 2 * (j.val : ℝ)) =
      ((k + 1 : ℕ) : ℝ) * ((d - 1 - k : ℕ) : ℝ) := by
  induction k with
  | zero =>
    rw [show Finset.univ.filter (fun j : Fin d ↦ j.val ≤ 0) = {⟨0, hk⟩} from by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega, Finset.sum_singleton]
    simp [Nat.cast_sub (by omega : 1 ≤ d)]
  | succ k ih =>
    let k1 : Fin d := ⟨k + 1, hk⟩
    rw [show Finset.univ.filter (fun j : Fin d ↦ j.val ≤ k + 1) =
        insert k1 (Finset.univ.filter (fun j : Fin d ↦ j.val ≤ k)) from by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, k1]; omega, Finset.sum_insert (by simp [k1]), ih (by omega),
      show ((d - 1 - k : ℕ) : ℝ) = (d : ℝ) - 1 - (k : ℝ) from by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp,
      show ((d - 1 - (k + 1) : ℕ) : ℝ) = (d : ℝ) - 1 - ((k : ℝ) + 1) from by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring]
    dsimp only [k1]; push_cast; ring

private lemma subset_card_gap_le {d : ℕ} (S : Finset (Fin d)) (k : Fin (d - 1)) :
    ((S.filter (fun j : Fin d ↦ j.val ≤ k.val)).card : ℝ) -
        (S.card : ℝ) * ((k.val + 1 : ℕ) : ℝ) / (d : ℝ) ≤
      ((k.val + 1 : ℕ) : ℝ) * ((d - 1 - k.val : ℕ) : ℝ) / (d : ℝ) := by
  have hk_lt : k.val < d - 1 := k.isLt
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let s := (S.filter (fun j : Fin d ↦ j.val ≤ k.val)).card
  let r := S.card; let a := k.val + 1; let b := d - 1 - k.val
  have hab : (a : ℝ) + (b : ℝ) = (d : ℝ) := by exact_mod_cast (show a + b = d by omega)
  have hs_r : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast Finset.card_filter_le S _
  have hs_a : (s : ℝ) ≤ (a : ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset_filter
      (fun j : Fin d ↦ j.val ≤ k.val) (Finset.subset_univ S))).trans_eq (card_filter_val_le k)
  have hmain : (d : ℝ) * (s : ℝ) - (r : ℝ) * (a : ℝ) ≤ (a : ℝ) * (b : ℝ) := by
    by_cases hra : (r : ℝ) ≤ (a : ℝ) <;>
      nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hd_pos]; linarith

private def shellEncode (d : ℕ) (m : validShellSet d) :
    Set.Icc (-(d : ℤ)) 0 × (Fin (d - 1) → ℕ) :=
  (⟨∑ j : Fin d, m.val j, m.property.1, m.property.2.1⟩,
    fun k : Fin (d - 1) ↦ (m.val ⟨k.val + 1, by omega⟩ - m.val ⟨k.val, by omega⟩ + 1).toNat)

private lemma shellEncode_diff_nonneg {d : ℕ} (m : validShellSet d) (k : Fin (d - 1)) :
    0 ≤ m.val ⟨k.val + 1, by omega⟩ - m.val ⟨k.val, by omega⟩ + 1 := by
  have hk : k.val < d - 1 := k.isLt; have hk1 : k.val + 1 < d := by omega
  have hle : m.val ⟨k.val, by omega⟩ ≤ m.val ⟨k.val + 1, hk1⟩ + 1 :=
      m.property.2.2 ⟨k.val, by omega⟩ hk1
  omega

private lemma shellEncode_injective {d : ℕ} (hd : 1 ≤ d) : Injective (shellEncode d) := by
  intro m₁ m₂ h
  have hsum : ∑ j : Fin d, m₁.val j = ∑ j : Fin d, m₂.val j := congrArg (fun p ↦ p.1.val) h
  have hdiff : ∀ k : Fin (d - 1), m₁.val ⟨k.val + 1, by omega⟩ - m₁.val ⟨k.val, by omega⟩ =
      m₂.val ⟨k.val + 1, by omega⟩ - m₂.val ⟨k.val, by omega⟩ := fun k ↦ by
    have hk := congrArg (Nat.cast (R := ℤ)) (congrFun (congrArg Prod.snd h) k)
    dsimp only [shellEncode] at hk
    rw [Int.toNat_of_nonneg (shellEncode_diff_nonneg m₁ k),
      Int.toNat_of_nonneg (shellEncode_diff_nonneg m₂ k)] at hk; omega
  have hconst : ∀ i : ℕ, (hi : i < d) →
      m₁.val ⟨i, hi⟩ - m₂.val ⟨i, hi⟩ = m₁.val ⟨0, hd⟩ - m₂.val ⟨0, hd⟩ := by
    intro i hi; induction i with
    | zero => rfl
    | succ i ih =>
      have hk := hdiff ⟨i, by omega⟩; dsimp only at hk; have hi' := ih (by omega); omega
  have hd_mul : (d : ℤ) * (m₁.val ⟨0, hd⟩ - m₂.val ⟨0, hd⟩) = 0 := by
    calc (d : ℤ) * (m₁.val ⟨0, hd⟩ - m₂.val ⟨0, hd⟩) = ∑ j : Fin d, (m₁.val j - m₂.val j) := by
          rw [Finset.sum_congr rfl fun j _ ↦ hconst j.val j.isLt, Finset.sum_const,
            Finset.card_fin, nsmul_eq_mul]
      _ = 0 := by rw [Finset.sum_sub_distrib, sub_eq_zero.mpr hsum]
  have h0 : m₁.val ⟨0, hd⟩ = m₂.val ⟨0, hd⟩ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hd_mul).resolve_left (Int.natCast_ne_zero.mpr (by omega)))
  exact Subtype.ext (funext fun j ↦ sub_eq_zero.mp (by rw [hconst j.val j.isLt, h0, sub_self]))

private lemma tsum_geom_pi_lt_top (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' f : Fin n → ℕ, ENNReal.ofReal (∏ k : Fin n, r ^ (f k))) < ⊤ := by
  induction n with
  | zero => rw [tsum_fintype, Finset.univ_unique]; simp
  | succ n ih =>
    let e : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) := Fin.consEquiv fun _ : Fin (n + 1) ↦ ℕ
    rw [← e.tsum_eq]
    simp_rw [show ∀ p : ℕ × (Fin n → ℕ), ENNReal.ofReal (∏ k : Fin (n + 1), r ^ (e p k)) =
        ENNReal.ofReal (r ^ p.1) * ENNReal.ofReal (∏ k : Fin n, r ^ (p.2 k)) from fun ⟨a, f⟩ ↦ by
      rw [← ENNReal.ofReal_mul (pow_nonneg hr0 a)]; congr 1; rw [Fin.prod_univ_succ]; simp [e]]
    rw [tsum_prod (f := fun (a : ℕ) (f : Fin n → ℕ) ↦
      ENNReal.ofReal (r ^ a) * ENNReal.ofReal (∏ k : Fin n, r ^ (f k)))]
    simp_rw [ENNReal.tsum_mul_left]; rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_lt_top ?_ ih
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun a ↦ pow_nonneg hr0 a)
      (summable_geometric_of_lt_one hr0 hr1)]; exact ENNReal.ofReal_lt_top

private lemma lintegral_prod_inv_norm_pow_lt_top {d p : ℕ} (hpd : p < d)
    (S : Finset (Fin d)) (μ : Measure SL(d, ℝ)) [μ.IsHaarMeasure] :
    ∫⁻ g in standardSiegelSet d,
      ENNReal.ofReal (∏ k ∈ S, ‖gramSchmidt ℝ (matrixCols g.val) k‖⁻¹ ^ p) ∂μ < ⊤ := by
  have hd : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  obtain ⟨C_haar, hC_haar_top, hhaar⟩ := exists_haar_le_cone_volume hd μ
  let colsEquiv : (Fin d → Fin d → ℝ) → (Fin d → EuclideanSpace ℝ (Fin d)) :=
    fun A j ↦ WithLp.toLp 2 (fun i ↦ A i j)
  have hcols_mp : MeasurePreserving colsEquiv volume volume :=
    (volume_preserving_pi fun _ : Fin d ↦ PiLp.volume_preserving_toLp (Fin d)).comp
      (volume_preserving_transpose d)
  let cBox : ℤ := (d : ℤ) * d + ∑ j : Fin d, (2 * (d : ℤ) - 1 - 2 * (j.val : ℤ))
  have hshell_vol : ∀ m : validShellSet d,
      μ (dyadicShell m.val) ≤ C_haar * ENNReal.ofReal
        ((2 : ℝ) ^ (cBox + ∑ j : Fin d, ((d : ℤ) - 1 - 2 * (j.val : ℤ)) * m.val j)) := fun m ↦ by
    have hann_sub : {A : Fin d → Fin d → ℝ |
        ∃ t ∈ Set.Ioc (0 : ℝ) 1, ∃ g ∈ dyadicShell m.val, Matrix.of A = t • g.val} ⊆
        colsEquiv ⁻¹' dyadicTupleSet m.val d := by
      rintro A ⟨t, ht, g, ⟨hgS, hgm⟩, hA⟩
      have hcols_eq : colsEquiv A = fun j ↦ t • matrixCols g.val j := by
        funext j; ext i
        simpa [colsEquiv, matrixCols_apply_ofLp] using
          congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) hA
      have hgs_eq : ∀ k : Fin d, gramSchmidt ℝ (colsEquiv A) k =
          t • gramSchmidt ℝ (matrixCols g.val) k := fun k ↦ by
        rw [hcols_eq]; induction k using WellFoundedLT.induction with | ind k ih =>
        rw [gramSchmidt_def, gramSchmidt_def, smul_sub, Finset.smul_sum]; congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [ih j (Finset.mem_Iio.mp hj), Submodule.starProjection_singleton,
          Submodule.starProjection_singleton]
        simp only [inner_smul_left, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs, RCLike.conj_to_real, RCLike.ofReal_real_eq_id, id_eq, smul_smul]
        congr 1; rw [← mul_assoc, ← sq, mul_div_mul_left _ _ (pow_ne_zero 2 ht.1.ne'), mul_comm]
      refine ⟨fun k ↦ hgs_eq k ▸ smul_ne_zero ht.1.ne'
          (gramSchmidt_ne_zero k (linearIndependent_matrixCols_sl g)), fun i j hij ↦ ?_,
        fun k _ ↦ by
          rw [hgs_eq k, norm_smul, Real.norm_of_nonneg ht.1.le]
          exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (hgm k).2⟩
      rw [hgs_eq i, hcols_eq, inner_smul_left, inner_smul_right, norm_smul,
        Real.norm_of_nonneg ht.1.le, mul_pow, RCLike.conj_to_real, ← mul_assoc, ← sq,
        mul_div_mul_left _ _ (pow_ne_zero 2 ht.1.ne')]
      exact lt_of_le_of_lt ((mem_standardSiegelSet_iff.mp hgS).1 i j hij) (by norm_num)
    have hexp_le : (d : ℤ) * d +
          ∑ j : Fin d, ((2 * (d : ℤ) - 1 - 2 * (j.val : ℤ)) * (m.val j + 1)) ≤
        cBox + ∑ j : Fin d, ((d : ℤ) - 1 - 2 * (j.val : ℤ)) * m.val j := by
      have h1 : ∑ j : Fin d, ((2 * (d : ℤ) - 1 - 2 * (j.val : ℤ)) * (m.val j + 1)) =
          (∑ j : Fin d, (2 * (d : ℤ) - 1 - 2 * (j.val : ℤ))) + (d : ℤ) * (∑ j : Fin d, m.val j) +
            ∑ j : Fin d, ((d : ℤ) - 1 - 2 * (j.val : ℤ)) * m.val j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hnp := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℤ) d) m.property.2.1
      dsimp only [cBox]; linarith
    calc μ (dyadicShell m.val)
        ≤ C_haar * volume (colsEquiv ⁻¹' dyadicTupleSet m.val d) :=
          (hhaar _ (measurableSet_dyadicShell m.val)).trans
            (mul_le_mul_right (measure_mono hann_sub) _)
      _ = C_haar * volume (dyadicTupleSet m.val d) := by
          rw [hcols_mp.measure_preimage (measurableSet_dyadicTupleSet m.val d).nullMeasurableSet]
      _ ≤ C_haar * ENNReal.ofReal
            ((2 : ℝ) ^ (cBox + ∑ j : Fin d, ((d : ℤ) - 1 - 2 * (j.val : ℤ)) * m.val j)) :=
          mul_le_mul_right ((volume_dyadicTupleSet_le m.val).trans
            (ENNReal.ofReal_le_ofReal ((zpow_le_zpow_iff_right₀ one_lt_two).mpr hexp_le))) _
  let cGap : ℝ := 1 - (p : ℝ) / (d : ℝ)
  have hcGap_pos : 0 < cGap := by
    dsimp only [cGap]; rw [sub_pos, div_lt_one hd_pos]; exact_mod_cast hpd
  let wTot : Fin d → ℝ := fun j ↦ ((d : ℝ) - 1 - 2 * (j.val : ℝ)) -
    (p : ℝ) * ((if j ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (d : ℝ))
  let cCoeff : Fin (d - 1) → ℝ := fun k ↦
    -(∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val ≤ k.val), wTot j)
  have hwTot_sum : ∑ j : Fin d, wTot j = 0 := by
    have hwA : ∑ j : Fin d, ((d : ℝ) - 1 - 2 * (j.val : ℝ)) = 0 := by
      have h := sum_lin_weights_le (d := d) (d - 1) (by omega)
      rwa [show Finset.univ.filter (fun j : Fin d ↦ j.val ≤ d - 1) = Finset.univ from
        by ext j; simp; omega, Nat.sub_self, Nat.cast_zero, mul_zero] at h
    have hwB : ∑ j : Fin d, ((if j ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (d : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const,
        Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul, mul_one, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hd_pos.ne', sub_self]
    dsimp only [wTot]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hwA, hwB]; ring
  have hcCoeff_le : ∀ k : Fin (d - 1), cCoeff k ≤ -cGap := fun k ↦ by
    have hpart : cCoeff k = -((k.val + 1 : ℕ) : ℝ) * ((d - 1 - k.val : ℕ) : ℝ) +
        (p : ℝ) * (((S.filter (fun j : Fin d ↦ j.val ≤ k.val)).card : ℝ) -
          (S.card : ℝ) * ((k.val + 1 : ℕ) : ℝ) / (d : ℝ)) := by
      dsimp only [cCoeff, wTot]
      rw [Finset.sum_sub_distrib, sum_lin_weights_le k.val (by omega), ← Finset.mul_sum,
        Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.sum_const, nsmul_eq_mul, card_filter_val_le k,
        show (Finset.univ.filter (fun j : Fin d ↦ j.val ≤ k.val)).filter (· ∈ S) =
          S.filter (fun j : Fin d ↦ j.val ≤ k.val) from by ext j; simp [and_comm]]; ring
    have hab1 : (1 : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) * ((d - 1 - k.val : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k.val
      have h2 : (1 : ℝ) ≤ ((d - 1 - k.val : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ d - 1 - k.val by omega)
      nlinarith
    have hpmul := mul_le_mul_of_nonneg_left (subset_card_gap_le S k) (Nat.cast_nonneg p)
    have h1 : cCoeff k ≤ -cGap * (((k.val + 1 : ℕ) : ℝ) * ((d - 1 - k.val : ℕ) : ℝ)) := by
      rw [hpart]; dsimp only [cGap]
      linarith [show (p : ℝ) * (((k.val + 1 : ℕ) : ℝ) * ((d - 1 - k.val : ℕ) : ℝ) / (d : ℝ)) =
        (p : ℝ) / (d : ℝ) * (((k.val + 1 : ℕ) : ℝ) * ((d - 1 - k.val : ℕ) : ℝ)) by ring]
    nlinarith
  let cExp : ℝ := (cBox : ℝ) + (p : ℝ) * (d : ℝ) - ∑ k : Fin (d - 1), cCoeff k
  have hexp_bound : ∀ m : validShellSet d,
      ((cBox + ∑ j : Fin d, ((d : ℤ) - 1 - 2 * (j.val : ℤ)) * m.val j +
          (-(p : ℤ) * ∑ j ∈ S, m.val j) : ℤ) : ℝ) ≤
        cExp - cGap * ∑ k : Fin (d - 1), (((shellEncode d m).2 k : ℕ) : ℝ) := fun m ↦ by
    let f : Fin d → ℝ := fun j ↦ (m.val j : ℝ)
    let δ : Fin (d - 1) → ℝ := fun k ↦ f ⟨k.val + 1, by omega⟩ - f ⟨k.val, by omega⟩
    have hw_lhs : ∑ j : Fin d, wTot j * f j =
        (∑ j : Fin d, ((d : ℝ) - 1 - 2 * (j.val : ℝ)) * f j) - (p : ℝ) * (∑ j ∈ S, f j) +
          ((p : ℝ) * (S.card : ℝ) / (d : ℝ)) * (∑ j : Fin d, f j) := by
      have hite : ∑ j : Fin d, (if j ∈ S then (1 : ℝ) else 0) * f j = ∑ j ∈ S, f j := by
        simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
      simp_rw [show ∀ j : Fin d, wTot j * f j = ((d : ℝ) - 1 - 2 * (j.val : ℝ)) * f j -
          (p : ℝ) * ((if j ∈ S then (1 : ℝ) else 0) * f j) +
          ((p : ℝ) * (S.card : ℝ) / (d : ℝ)) * f j from fun j ↦ by dsimp only [wTot]; ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hite]
    have habel : ∑ j : Fin d, wTot j * f j = ∑ k : Fin (d - 1), cCoeff k * δ k := by
      rw [abel_sum_zero_weight hd wTot f hwTot_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [cCoeff, δ]; ring
    have hsum_term : -((p : ℝ) * (S.card : ℝ) / (d : ℝ)) * (∑ j : Fin d, f j) ≤
        (p : ℝ) * (d : ℝ) := by
      have hge : -(d : ℝ) ≤ ∑ j : Fin d, f j := by
        have h1 : (-(d : ℤ) : ℝ) ≤ ((∑ j : Fin d, m.val j : ℤ) : ℝ) := by
            exact_mod_cast m.property.1
        simpa [f] using h1
      have hcard : (S.card : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin d)
      have h1 : -((p : ℝ) * (S.card : ℝ) / (d : ℝ)) * (∑ j : Fin d, f j) ≤
          ((p : ℝ) * (S.card : ℝ) / (d : ℝ)) * (d : ℝ) := by
        nlinarith [show 0 ≤ (p : ℝ) * (S.card : ℝ) / (d : ℝ) by positivity]
      rw [div_mul_cancel₀ _ hd_pos.ne'] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg p))
    have hδ_sum : ∑ k : Fin (d - 1), cCoeff k * δ k ≤ -(∑ k : Fin (d - 1), cCoeff k) -
        cGap * ∑ k : Fin (d - 1), (((shellEncode d m).2 k : ℕ) : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hδ : (((shellEncode d m).2 k : ℕ) : ℝ) = δ k + 1 := by
        dsimp only [shellEncode, δ, f]
        exact_mod_cast Int.toNat_of_nonneg (shellEncode_diff_nonneg m k)
      have h2 := mul_le_mul_of_nonneg_right (hcCoeff_le k)
        (Nat.cast_nonneg (α := ℝ) ((shellEncode d m).2 k))
      linarith [show cCoeff k * δ k = cCoeff k * (((shellEncode d m).2 k : ℕ) : ℝ) - cCoeff k by
        rw [hδ]; ring]
    rw [show ((cBox + ∑ j : Fin d, ((d : ℤ) - 1 - 2 * (j.val : ℤ)) * m.val j +
          (-(p : ℤ) * ∑ j ∈ S, m.val j) : ℤ) : ℝ) = (cBox : ℝ) +
          (∑ j : Fin d, ((d : ℝ) - 1 - 2 * (j.val : ℝ)) * f j) - (p : ℝ) * (∑ j ∈ S, f j) from by
        dsimp only [f]; push_cast; ring]
    dsimp only [cExp]; linarith
  let r : ℝ := (2 : ℝ) ^ (-cGap)
  have hr0 : 0 ≤ r := Real.rpow_nonneg zero_le_two _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hcGap_pos)
  have hterm : ∀ m : validShellSet d,
      ∫⁻ g in dyadicShell m.val,
        ENNReal.ofReal (∏ k ∈ S, ‖gramSchmidt ℝ (matrixCols g.val) k‖⁻¹ ^ p) ∂μ ≤
        (C_haar * ENNReal.ofReal ((2 : ℝ) ^ cExp)) *
          ENNReal.ofReal (∏ k : Fin (d - 1), r ^ ((shellEncode d m).2 k)) := fun m ↦ by
    have hpt : ∀ g ∈ dyadicShell m.val,
        ENNReal.ofReal (∏ k ∈ S, ‖gramSchmidt ℝ (matrixCols g.val) k‖⁻¹ ^ p) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-(p : ℤ) * ∑ k ∈ S, m.val k)) := fun g hg ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Finset.mul_sum, two_zpow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ ?_
      have hinv : ‖gramSchmidt ℝ (matrixCols g.val) k‖⁻¹ ≤ (2 : ℝ) ^ (-m.val k) := by
        rw [zpow_neg]; exact inv_anti₀ (zpow_pos two_pos _) (hg.2 k).1
      exact (pow_le_pow_left₀ (by positivity) hinv p).trans_eq (by
        rw [← zpow_natCast, ← zpow_mul]; congr 1; ring)
    have hpow_le : (2 : ℝ) ^ (-(p : ℤ) * ∑ k ∈ S, m.val k) *
          (2 : ℝ) ^ (cBox + ∑ j : Fin d, ((d : ℤ) - 1 - 2 * (j.val : ℤ)) * m.val j) ≤
        (2 : ℝ) ^ cExp * (∏ k : Fin (d - 1), r ^ ((shellEncode d m).2 k)) := by
      rw [show ∏ k : Fin (d - 1), r ^ ((shellEncode d m).2 k) =
            (2 : ℝ) ^ (-cGap * ∑ k : Fin (d - 1), (((shellEncode d m).2 k : ℕ) : ℝ)) from by
          rw [Finset.mul_sum, Real.rpow_sum_of_pos two_pos]
          exact Finset.prod_congr rfl fun k _ ↦ by
            dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two],
        ← zpow_add₀ two_ne_zero, ← Real.rpow_intCast, ← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      rw [show (-(p : ℤ) * ∑ k ∈ S, m.val k) +
            (cBox + ∑ j : Fin d, ((d : ℤ) - 1 - 2 * (j.val : ℤ)) * m.val j) =
          cBox + ∑ j : Fin d, ((d : ℤ) - 1 - 2 * (j.val : ℤ)) * m.val j +
            (-(p : ℤ) * ∑ j ∈ S, m.val j) from by ring]
      linarith [hexp_bound m]
    calc ∫⁻ g in dyadicShell m.val,
          ENNReal.ofReal (∏ k ∈ S, ‖gramSchmidt ℝ (matrixCols g.val) k‖⁻¹ ^ p) ∂μ
        ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(p : ℤ) * ∑ k ∈ S, m.val k)) * μ (dyadicShell m.val) := by
          rw [← setLIntegral_const]
          exact setLIntegral_mono_ae measurable_const.aemeasurable
            (Filter.Eventually.of_forall hpt)
      _ ≤ C_haar * ENNReal.ofReal ((2 : ℝ) ^ (-(p : ℤ) * ∑ k ∈ S, m.val k) *
            (2 : ℝ) ^ (cBox + ∑ j : Fin d, ((d : ℤ) - 1 - 2 * (j.val : ℤ)) * m.val j)) := by
          rw [ENNReal.ofReal_mul (zpow_nonneg zero_le_two _), mul_left_comm]
          exact mul_le_mul_right (hshell_vol m) _
      _ ≤ (C_haar * ENNReal.ofReal ((2 : ℝ) ^ cExp)) *
            ENNReal.ofReal (∏ k : Fin (d - 1), r ^ ((shellEncode d m).2 k)) := by
          rw [mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hpow_le) _
  have htsum_lt : (∑' m : validShellSet d,
      ENNReal.ofReal (∏ k : Fin (d - 1), r ^ ((shellEncode d m).2 k))) < ⊤ := by
    refine lt_of_le_of_lt (tsum_comp_le_tsum_of_injective (shellEncode_injective hd)
      (fun x : Set.Icc (-(d : ℤ)) 0 × (Fin (d - 1) → ℕ) ↦
        ENNReal.ofReal (∏ k : Fin (d - 1), r ^ (x.2 k)))) ?_
    rw [tsum_prod (f := fun (_ : Set.Icc (-(d : ℤ)) 0) (f : Fin (d - 1) → ℕ) ↦
      ENNReal.ofReal (∏ k : Fin (d - 1), r ^ (f k)))]
    have : Finite (Set.Icc (-(d : ℤ)) 0) := Set.finite_Icc _ _
    have := Fintype.ofFinite (Set.Icc (-(d : ℤ)) 0)
    rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (tsum_geom_pi_lt_top (d - 1) hr0 hr1)
  calc ∫⁻ g in standardSiegelSet d,
        ENNReal.ofReal (∏ k ∈ S, ‖gramSchmidt ℝ (matrixCols g.val) k‖⁻¹ ^ p) ∂μ
      ≤ ∑' m : validShellSet d, ∫⁻ g in dyadicShell m.val,
          ENNReal.ofReal (∏ k ∈ S, ‖gramSchmidt ℝ (matrixCols g.val) k‖⁻¹ ^ p) ∂μ :=
        (lintegral_mono_set (standardSiegelSet_subset_iUnion_dyadicShell d)).trans
          (lintegral_iUnion_le _ _)
    _ ≤ (C_haar * ENNReal.ofReal ((2 : ℝ) ^ cExp)) * ∑' m : validShellSet d,
          ENNReal.ofReal (∏ k : Fin (d - 1), r ^ ((shellEncode d m).2 k)) := by
        rw [← ENNReal.tsum_mul_left]; exact tsum_le_tsum hterm
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hC_haar_top ENNReal.ofReal_lt_top) htsum_lt

end ConeHaarAndDyadicVolume

/-- Every left Haar measure on $\mathrm{SL}(d, \mathbb{R})$ assigns finite measure to the standard
Siegel set `Dynamics.standardSiegelSet d`. -/
theorem measure_standardSiegelSet_lt_top (d : ℕ) (μ : Measure SL(d, ℝ)) [μ.IsHaarMeasure] :
    μ (standardSiegelSet d) < ⊤ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : CompactSpace SL(0, ℝ) := by
      have : Finite SL(0, ℝ) := Finite.of_injective Subtype.val Subtype.val_injective
      exact Finite.compactSpace
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) isCompact_univ.measure_lt_top
  · simpa [setLIntegral_const] using lintegral_prod_inv_norm_pow_lt_top (d := d) (p := 0) hd ∅ μ

/-- **$L^p$ integrability of the Siegel envelope**: for every $1 \le p < d$ and every left Haar
measure $\mu$ on $\mathrm{SL}(d, \mathbb{R})$, the $p$-th power of `Dynamics.siegelEnvelope` is
Lebesgue-integrable over `Dynamics.standardSiegelSet d`. -/
theorem lintegral_siegelEnvelope_pow_lt_top {d p : ℕ} (hp : 1 ≤ p) (hpd : p < d)
    (μ : Measure SL(d, ℝ)) [μ.IsHaarMeasure] :
    ∫⁻ g in standardSiegelSet d, ENNReal.ofReal ((siegelEnvelope g) ^ p) ∂μ < ⊤ := by
  let C : ℝ := 2 * Real.sqrt d
  let a : Finset (Fin d) → SL(d, ℝ) → ℝ := fun S g ↦
    C ^ S.card * ∏ k ∈ S, ‖gramSchmidt ℝ (matrixCols g.val) k‖⁻¹
  have hexpand : ∀ g : SL(d, ℝ), siegelEnvelope g = ∑ S : Finset (Fin d), a S g := fun g ↦ by
    rw [siegelEnvelope_def]; simp_rw [div_eq_mul_inv]
    rw [Finset.prod_add (fun k : Fin d ↦ C * ‖gramSchmidt ℝ (matrixCols g.val) k‖⁻¹)
      (fun _ : Fin d ↦ (1 : ℝ)) Finset.univ,
      show (Finset.univ : Finset (Fin d)).powerset = Finset.univ from by ext S; simp]
    exact Finset.sum_congr rfl fun S _ ↦ by
      rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]
  let N : ℝ := (Fintype.card (Finset (Fin d)) : ℝ)
  let fS : Finset (Fin d) → SL(d, ℝ) → ℝ≥0∞ := fun S g ↦
    ENNReal.ofReal ((C ^ S.card) ^ p) *
      ENNReal.ofReal (∏ k ∈ S, ‖gramSchmidt ℝ (matrixCols g.val) k‖⁻¹ ^ p)
  have hpow_le : ∀ g : SL(d, ℝ),
      ENNReal.ofReal ((siegelEnvelope g) ^ p) ≤
        ENNReal.ofReal (N ^ (p - 1)) * ∑ S : Finset (Fin d), fS S g := fun g ↦ by
    have hcheb := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Finset (Fin d))))
      (f := fun S ↦ a S g) (fun S _ ↦ by dsimp only [a]; positivity) (p - 1)
    rw [Nat.sub_add_cancel hp] at hcheb
    have hrhs : (siegelEnvelope g) ^ p ≤ N ^ (p - 1) * ∑ S : Finset (Fin d),
        (C ^ S.card) ^ p * ∏ k ∈ S, ‖gramSchmidt ℝ (matrixCols g.val) k‖⁻¹ ^ p := by
      rw [hexpand g]; refine hcheb.trans_eq ?_; congr 1
      exact Finset.sum_congr rfl fun S _ ↦ by dsimp only [a]; rw [mul_pow, Finset.prod_pow]
    refine (ENNReal.ofReal_le_ofReal hrhs).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun S _ ↦ by positivity]
    congr 1; exact Finset.sum_congr rfl fun S _ ↦ ENNReal.ofReal_mul (by positivity)
  have hmeas_prod : ∀ S : Finset (Fin d), Measurable fun g : SL(d, ℝ) ↦
      ENNReal.ofReal (∏ k ∈ S, ‖gramSchmidt ℝ (matrixCols g.val) k‖⁻¹ ^ p) := fun S ↦
    Measurable.ennreal_ofReal (Finset.measurable_prod _ fun k _ ↦
      ((continuous_gramSchmidt_matrixCols_sl d k).norm.measurable.inv).pow_const p)
  have hmeas_fS : ∀ S : Finset (Fin d), Measurable (fS S) :=
    fun S ↦ measurable_const.mul (hmeas_prod S)
  have hsum_int : ∀ s : Finset (Finset (Fin d)),
      ∫⁻ g in standardSiegelSet d, ∑ S ∈ s, fS S g ∂μ =
        ∑ S ∈ s, ENNReal.ofReal ((C ^ S.card) ^ p) * ∫⁻ g in standardSiegelSet d,
          ENNReal.ofReal (∏ k ∈ S, ‖gramSchmidt ℝ (matrixCols g.val) k‖⁻¹ ^ p) ∂μ := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert S s hS ih =>
      simp_rw [Finset.sum_insert hS]
      rw [lintegral_add_left (hmeas_fS S), ih, lintegral_const_mul _ (hmeas_prod S)]
  calc ∫⁻ g in standardSiegelSet d, ENNReal.ofReal ((siegelEnvelope g) ^ p) ∂μ
      ≤ ∫⁻ g in standardSiegelSet d,
          ENNReal.ofReal (N ^ (p - 1)) * ∑ S : Finset (Fin d), fS S g ∂μ := lintegral_mono hpow_le
    _ = ENNReal.ofReal (N ^ (p - 1)) *
          ∑ S : Finset (Fin d), ENNReal.ofReal ((C ^ S.card) ^ p) *
            ∫⁻ g in standardSiegelSet d,
              ENNReal.ofReal (∏ k ∈ S, ‖gramSchmidt ℝ (matrixCols g.val) k‖⁻¹ ^ p) ∂μ := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun S _ ↦ hmeas_fS S), hsum_int]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.sum_lt_top.mpr fun S _ ↦
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_prod_inv_norm_pow_lt_top hpd S μ))

/-! ### 3. Asymptotic Box-Counting Limit for Fixed Unimodular Affine Lattice -/

private lemma volume_ball_pi_real {d : ℕ} {R : ℝ} (hR : 0 < R) :
    volume (Metric.ball (0 : Fin d → ℝ) R) = ENNReal.ofReal ((2 * R) ^ d) := by
  have hball : Metric.ball (0 : Fin d → ℝ) R = Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (-R) R) := by
    ext x; simp only [Metric.mem_ball, dist_zero_right, Set.mem_univ_pi, Set.mem_Ioo,
      pi_norm_lt_iff hR, Real.norm_eq_abs, abs_lt]
  rw [hball, Real.volume_pi_Ioo]
  simp only [sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_fin]
  exact (ENNReal.ofReal_pow (by positivity) d).symm

/-- **Asymptotic box-counting limit**: for every $d \ge 1$, $g \in \mathrm{SL}(d, \mathbb{R})$,
and $u \in \mathbb{R}^d$, the number of nonzero points of the shifted unimodular lattice
$g(\mathbb{Z}^d + u)$ in `Metric.ball 0 R` divided by the Lebesgue volume of `Metric.ball 0 R`
converges to $1$ as $R \to \infty$. -/
theorem tendsto_shiftedLatticeCount_ball_div_volume {d : ℕ} (hd : 1 ≤ d)
    (g : SL(d, ℝ)) (u : Fin d → ℝ) :
    Tendsto (fun R : ℝ ↦
        (shiftedLatticeCount u (Metric.ball (0 : Fin d → ℝ) R \ {0}) g).toReal /
          (volume (Metric.ball (0 : Fin d → ℝ) R)).toReal)
      atTop (𝓝 1) := by
  let Q : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  let invMap : (Fin d → ℝ) → (Fin d → ℝ) := fun x ↦ g⁻¹.val.mulVec x
  have hinv_cont : Continuous invMap := continuous_pi fun i ↦ by
    simp only [invMap, Matrix.mulVec, dotProduct]
    exact continuous_sum_real Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)
  have hcancel1 : ∀ x : Fin d → ℝ, g.val.mulVec (g⁻¹.val.mulVec x) = x := fun x ↦ by
    rw [Matrix.mulVec_mulVec]; change (g * g⁻¹).val.mulVec x = x; simp
  have hcancel2 : ∀ x : Fin d → ℝ, g⁻¹.val.mulVec (g.val.mulVec x) = x := fun x ↦ by
    rw [Matrix.mulVec_mulVec]; change (g⁻¹ * g).val.mulVec x = x; simp
  let D : Set (Fin d → ℝ) := invMap ⁻¹' Q
  have hD_meas : MeasurableSet D := hQ_meas.preimage hinv_cont.measurable
  have hD_vol : volume D = 1 := by
    have hmap := congrArg (fun ν : Measure (Fin d → ℝ) ↦ ν Q) (map_mulVec_volume g⁻¹)
    rw [Measure.map_apply hinv_cont.measurable hQ_meas] at hmap
    exact hmap.trans (by rw [Real.volume_pi_Ico]; simp)
  let M : ℝ := 1 + ∑ i : Fin d, ∑ j : Fin d, |g.val i j|
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hD_bd : ∀ w ∈ D, ‖w‖ < M := fun w hw ↦ by
    rw [pi_norm_lt_iff hM_pos]; intro i
    rw [(hcancel1 w).symm, Real.norm_eq_abs, Matrix.mulVec, dotProduct]
    have h1 : |∑ j : Fin d, g.val i j * invMap w j| ≤ ∑ j : Fin d, |g.val i j| :=
      (by simpa only [abs_mul] using
          Finset.abs_sum_le_sum_abs (fun j : Fin d ↦ g.val i j * invMap w j) Finset.univ :
          _ ≤ ∑ j : Fin d, |g.val i j| * |invMap w j|).trans
        (Finset.sum_le_sum fun j _ ↦ by
          have hj := hw j (Set.mem_univ j)
          exact mul_le_of_le_one_right (abs_nonneg _)
            (by rw [abs_of_nonneg hj.1]; exact hj.2.le))
    have h2 := Finset.single_le_sum (f := fun i' : Fin d ↦ ∑ j : Fin d, |g.val i' j|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith
  let p : (Fin d → ℤ) → (Fin d → ℝ) := fun z ↦ g.val.mulVec fun i ↦ (z i : ℝ) + u i
  let cell : (Fin d → ℤ) → Set (Fin d → ℝ) := fun z ↦ (fun x ↦ x - p z) ⁻¹' D
  have hcell_iff : ∀ (z : Fin d → ℤ) (x : Fin d → ℝ),
      x ∈ cell z ↔ z = fun i ↦ ⌊invMap x i - u i⌋ := fun z x ↦ by
    have hinv_sub : invMap (x - p z) = fun i ↦ (invMap x i - u i) - (z i : ℝ) := by
      dsimp only [invMap, p]; rw [Matrix.mulVec_sub, hcancel2]; ext i; simp; ring
    change invMap (x - p z) ∈ Q ↔ _; rw [hinv_sub]
    simp only [Q, Set.mem_univ_pi, Set.mem_Ico, funext_iff, eq_comm (a := z _), Int.floor_eq_iff]
    exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hcount_eq_vol : ∀ R : ℝ, shiftedLatticeCount u (Metric.ball (0 : Fin d → ℝ) R) g =
      volume (⋃ z : {z : Fin d → ℤ // p z ∈ Metric.ball (0 : Fin d → ℝ) R}, cell z.val) := by
    intro R
    have hdisj : Pairwise (Disjoint on fun z :
        {z : Fin d → ℤ // p z ∈ Metric.ball (0 : Fin d → ℝ) R} ↦ cell z.val) := fun z₁ z₂ hne ↦
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hne (Subtype.ext (((hcell_iff z₁.val x).mp hx₁).trans ((hcell_iff z₂.val x).mp hx₂).symm))
    rw [measure_iUnion hdisj (fun _ ↦ hD_meas.preimage (measurable_id.sub measurable_const))]
    simp_rw [show ∀ z, volume (cell z) = 1 from fun z ↦ by
      rw [show cell z = (fun x ↦ (-p z) + x) ⁻¹' D from by
        ext x; simp [cell, sub_eq_add_neg, add_comm], measure_preimage_add, hD_vol]]
    rw [shiftedLatticeCount_def]
    let S : Set (Fin d → ℤ) := {z | p z ∈ Metric.ball (0 : Fin d → ℝ) R}
    simp_rw [show ∀ z : Fin d → ℤ, (Metric.ball (0 : Fin d → ℝ) R).indicator
        (1 : (Fin d → ℝ) → ℝ≥0∞) (g.val.mulVec fun i ↦ (z i : ℝ) + u i) =
        S.indicator (fun _ ↦ (1 : ℝ≥0∞)) z from fun z ↦ by
      by_cases hz : p z ∈ Metric.ball (0 : Fin d → ℝ) R
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show z ∈ S from hz)]; rfl
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (show z ∉ S from hz)]]
    exact (tsum_subtype S (fun _ ↦ (1 : ℝ≥0∞))).symm
  have hbounds : ∀ᶠ R : ℝ in atTop,
      ((R - M) / R) ^ d - 1 / (2 * R) ^ d ≤
        (shiftedLatticeCount u (Metric.ball (0 : Fin d → ℝ) R \ {0}) g).toReal /
          (volume (Metric.ball (0 : Fin d → ℝ) R)).toReal ∧
      (shiftedLatticeCount u (Metric.ball (0 : Fin d → ℝ) R \ {0}) g).toReal /
          (volume (Metric.ball (0 : Fin d → ℝ) R)).toReal ≤ ((R + M) / R) ^ d := by
    filter_upwards [eventually_gt_atTop M] with R hRM
    have hR : 0 < R := lt_trans hM_pos hRM
    have hupper : shiftedLatticeCount u (Metric.ball (0 : Fin d → ℝ) R) g ≤
        ENNReal.ofReal ((2 * (R + M)) ^ d) := by
      rw [hcount_eq_vol R, ← volume_ball_pi_real (add_pos hR hM_pos)]
      refine measure_mono (Set.iUnion_subset fun z x hx ↦ ?_)
      have hpx : ‖p z.val‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using z.property
      simpa [Metric.mem_ball, dist_zero_right] using
        ((add_sub_cancel (p z.val) x ▸ norm_add_le (p z.val) (x - p z.val)).trans_lt
          (add_lt_add hpx (hD_bd (x - p z.val) hx)))
    have hlower : ENNReal.ofReal ((2 * (R - M)) ^ d) ≤
        shiftedLatticeCount u (Metric.ball (0 : Fin d → ℝ) R) g := by
      rw [hcount_eq_vol R, ← volume_ball_pi_real (sub_pos.mpr hRM)]
      refine measure_mono fun x hx ↦ ?_
      have hnx : ‖x‖ < R - M := by simpa [Metric.mem_ball, dist_zero_right] using hx
      let z : Fin d → ℤ := fun i ↦ ⌊invMap x i - u i⌋
      have hxz : x ∈ cell z := (hcell_iff z x).mpr rfl
      have hpz : ‖p z‖ < R :=
        ((sub_sub_cancel x (p z) ▸ norm_sub_le x (x - p z)).trans_lt
          (add_lt_add hnx (hD_bd (x - p z) hxz))).trans_eq (sub_add_cancel R M)
      exact Set.mem_iUnion.mpr ⟨⟨z, by simpa [Metric.mem_ball, dist_zero_right] using hpz⟩, hxz⟩
    have hne_top := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper
    have hpunct_le := shiftedLatticeCount_mono_set u (Set.sdiff_subset (s := Metric.ball 0 R)
      (t := {0})) g
    have hpunct_ne_top := ne_top_of_le_ne_top hne_top hpunct_le
    have hdiff_le : shiftedLatticeCount u (Metric.ball (0 : Fin d → ℝ) R) g ≤
        shiftedLatticeCount u (Metric.ball (0 : Fin d → ℝ) R \ {0}) g + 1 := by
      rw [shiftedLatticeCount_eq_encard, shiftedLatticeCount_eq_encard]
      have hsub : p '' Set.univ ∩ Metric.ball (0 : Fin d → ℝ) R ⊆
          (p '' Set.univ ∩ (Metric.ball (0 : Fin d → ℝ) R \ {0})) ∪ {0} := fun x ⟨hp, hb⟩ ↦
        (em (x = 0)).elim (fun h0 ↦ Or.inr h0) fun h0 ↦ Or.inl ⟨hp, hb, h0⟩
      exact (ENat.toENNReal_le.mpr ((Set.encard_le_encard hsub).trans
        (Set.encard_union_le _ _))).trans_eq (by simp [p])
    have hcount_upper : (shiftedLatticeCount u (Metric.ball (0 : Fin d → ℝ) R \ {0}) g).toReal ≤
        (2 * (R + M)) ^ d := by
      simpa [ENNReal.toReal_ofReal (show 0 ≤ (2 * (R + M)) ^ d by positivity)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hpunct_le.trans hupper)
    have hcount_lower : (2 * (R - M)) ^ d - 1 ≤
        (shiftedLatticeCount u (Metric.ball (0 : Fin d → ℝ) R \ {0}) g).toReal := by
      have h1 : (2 * (R - M)) ^ d ≤ (shiftedLatticeCount u (Metric.ball 0 R) g).toReal := by
        simpa [ENNReal.toReal_ofReal (show 0 ≤ (2 * (R - M)) ^ d by positivity)] using
          ENNReal.toReal_mono hne_top hlower
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hpunct_ne_top, ENNReal.one_ne_top⟩)
        hdiff_le
      rw [ENNReal.toReal_add hpunct_ne_top ENNReal.one_ne_top, ENNReal.toReal_one] at h2; linarith
    have h2R_pos : 0 < (2 * R) ^ d := by positivity
    rw [volume_ball_pi_real hR, ENNReal.toReal_ofReal (by positivity)]
    constructor
    · rw [← show ((2 * (R - M)) ^ d - 1) / (2 * R) ^ d = ((R - M) / R) ^ d - 1 / (2 * R) ^ d by
        rw [sub_div, ← div_pow, mul_div_mul_left _ _ two_ne_zero]]
      exact div_le_div_of_nonneg_right hcount_lower h2R_pos.le
    · exact (div_le_div_of_nonneg_right hcount_upper h2R_pos.le).trans_eq
        (by rw [← div_pow, mul_div_mul_left _ _ two_ne_zero])
  have hshift_lim : ∀ c : ℝ, Tendsto (fun R : ℝ ↦ ((R + c) / R) ^ d) atTop (𝓝 1) := fun c ↦ by
    have h1 : Tendsto (fun R : ℝ ↦ 1 + c / R) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id (a := c))
    simpa using (show Tendsto (fun R : ℝ ↦ (R + c) / R) atTop (𝓝 1) from h1.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [add_div, div_self hR.ne'])).pow d
  have hinv_lim : Tendsto (fun R : ℝ ↦ 1 / (2 * R) ^ d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by omega : d ≠ 0)).comp (Tendsto.const_mul_atTop two_pos tendsto_id))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa [sub_eq_add_neg] using (hshift_lim (-M)).sub hinv_lim) (hshift_lim M)
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

end Dynamics
