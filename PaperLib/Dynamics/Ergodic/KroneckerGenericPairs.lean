module

public import PaperLib.Dynamics.Ergodic.FurstenbergCorrespondence
public import PaperLib.Dynamics.Ergodic.KroneckerDisintegration

import Mathlib.Data.Finsupp.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Generic Pairs for Kronecker Relative Products and Continuous Graph Extensions

This module establishes the Generic-Pairs Theorem for relative product joinings over the abelian
Kronecker factor `MeasureTheory.AbelianKroneckerGroup α`, together with the continuous Kronecker
graph extension and generic-point re-basing theorem on compact metrizable spaces:

1. **Generic pairs for relative products**
   (`MeasureTheory.exists_subseq_ae_isFolnerGeneric_kroneckerRelProd`):
   combining complex Stone--Weierstrass density of torus characters on `AbelianKroneckerGroup α`,
   generic-orbit factorization of character-weighted averages, weighted weak-mixing $L^2$ decay
   (`MeasureTheory.tendsto_l2_folnerSumAvg_of_ortho_eigen`), countable diagonal subsequence
   extraction, and real Stone--Weierstrass extension on `C(Y × Y, ℝ)` to obtain a strictly
   increasing subsequence `φ` along which `(y₀, y)` is generic for
   `kroneckerRelProd μ π (π y - π y₀)` for `μ`-almost every `y`.
2. **Continuous Kronecker graph extension with generic-point re-basing**
   (`MeasureTheory.exists_continuous_kronecker_extension`):
   lifting any ergodic compact metrizable Borel `Γ`-action `(X, μ₀)` with a generic point `a ∈ X`
   to its compact metrizable graph extension `(Y, μ)` carrying a continuous, everywhere-equivariant
   abelian Kronecker factor map `π : Y → AbelianKroneckerGroup α` and a generic lift `y₀` over `a`.

## Main declarations

- `MeasureTheory.exists_subseq_ae_isFolnerGeneric_kroneckerRelProd`
- `MeasureTheory.exists_continuous_kronecker_extension`

## References

* Shisheng Li, Yong Su, *Solutions to several problems on infinite sumset configurations*,
  arXiv:2610.39637 (2026) (source licensed under CC BY 4.0).
* Related companion mechanization (arXiv:2610.39637): https://github.com/daizisheng/kmrr25.
-/

public section

universe u

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal Topology

namespace MeasureTheory

/-! ### 1. Private bounded-measurability and character approximation helpers -/

section PrivateHelpers

private def IsBddMeas {α : Type*} [MeasurableSpace α] (f : α → ℂ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

private lemma IsBddMeas.meas {α : Type*} [MeasurableSpace α] {f : α → ℂ} (hf : IsBddMeas f) :
    Measurable f := hf.1

private lemma IsBddMeas.exists_nonneg_bound {α : Type*} [MeasurableSpace α] {f : α → ℂ}
    (hf : IsBddMeas f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩

private lemma IsBddMeas.const {α : Type*} [MeasurableSpace α] (c : ℂ) :
    IsBddMeas (fun _ : α ↦ c) :=
  ⟨measurable_const, ‖c‖, fun _ ↦ le_rfl⟩

private lemma IsBddMeas.of_continuous {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (f : C(Y, ℂ)) : IsBddMeas (fun y ↦ f y) :=
  ⟨f.continuous.measurable, ‖f‖, fun y ↦ f.norm_coe_le_norm y⟩

private lemma IsBddMeas.add {α : Type*} [MeasurableSpace α] {f g : α → ℂ} (hf : IsBddMeas f)
    (hg : IsBddMeas g) : IsBddMeas (fun x ↦ f x + g x) := by
  obtain ⟨C₁, _, hC₁⟩ := hf.exists_nonneg_bound
  obtain ⟨C₂, _, hC₂⟩ := hg.exists_nonneg_bound
  exact ⟨hf.meas.add hg.meas, C₁ + C₂,
    fun x ↦ (norm_add_le _ _).trans (add_le_add (hC₁ x) (hC₂ x))⟩

private lemma IsBddMeas.sub {α : Type*} [MeasurableSpace α] {f g : α → ℂ} (hf : IsBddMeas f)
    (hg : IsBddMeas g) : IsBddMeas (fun x ↦ f x - g x) := by
  obtain ⟨C₁, _, hC₁⟩ := hf.exists_nonneg_bound
  obtain ⟨C₂, _, hC₂⟩ := hg.exists_nonneg_bound
  exact ⟨hf.meas.sub hg.meas, C₁ + C₂,
    fun x ↦ (norm_sub_le _ _).trans (add_le_add (hC₁ x) (hC₂ x))⟩

private lemma IsBddMeas.mul {α : Type*} [MeasurableSpace α] {f g : α → ℂ} (hf : IsBddMeas f)
    (hg : IsBddMeas g) : IsBddMeas (fun x ↦ f x * g x) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := hf.exists_nonneg_bound
  obtain ⟨C₂, _, hC₂⟩ := hg.exists_nonneg_bound
  refine ⟨hf.meas.mul hg.meas, C₁ * C₂, fun x ↦ ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC₁ x) (hC₂ x) (norm_nonneg _) hC₁0

private lemma IsBddMeas.comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f : β → ℂ}
    (hf : IsBddMeas f) {p : α → β} (hp : Measurable p) : IsBddMeas (fun x ↦ f (p x)) := by
  obtain ⟨C, _, hC⟩ := hf.exists_nonneg_bound
  exact ⟨hf.meas.comp hp, C, fun x ↦ hC (p x)⟩

private lemma IsBddMeas.finsetSum {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    {f : ι → α → ℂ} (hf : ∀ i ∈ s, IsBddMeas (f i)) : IsBddMeas (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsBddMeas.const (α := α) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma IsBddMeas.folnerSumAvg {ι α : Type*} [MeasurableSpace α] (F : Finset ι)
    {f : ι → α → ℂ} (hf : ∀ i ∈ F, IsBddMeas (f i)) :
    IsBddMeas (fun x ↦ MeasureTheory.folnerSumAvg F (fun i ↦ f i x)) := by
  have hsum := IsBddMeas.finsetSum F hf
  have heq : (fun x ↦ MeasureTheory.folnerSumAvg F (fun i ↦ f i x)) =
      fun x ↦ (((F.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i ∈ F, f i x := by
    funext x; simp [folnerSumAvg_def, Complex.real_smul]
  rw [heq]
  exact (IsBddMeas.const _).mul hsum

private lemma IsBddMeas.integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℂ} (hf : IsBddMeas f) : Integrable f μ := by
  obtain ⟨C, _, hC⟩ := hf.exists_nonneg_bound
  exact Integrable.of_bound hf.meas.aestronglyMeasurable C (.of_forall hC)

private lemma IsBddMeas.memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℂ} (hf : IsBddMeas f) (p : ℝ≥0∞) : MemLp f p μ := by
  obtain ⟨C, _, hC⟩ := hf.exists_nonneg_bound
  exact MemLp.of_bound hf.meas.aestronglyMeasurable C (.of_forall hC)

private lemma IsBddMeas.kroneckerCondExp {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [StandardBorelSpace Y] {α : Γ →+ CountableTorus} {μ : Measure Y} [IsProbabilityMeasure μ]
    {κ : Y → AbelianKroneckerGroup α} {F : Y → ℂ} (hF : IsBddMeas F) :
    IsBddMeas (MeasureTheory.kroneckerCondExp μ κ F) := by
  obtain ⟨C, _, hC⟩ := hF.exists_nonneg_bound
  refine ⟨?_, C, fun z ↦ ?_⟩
  · rw [show MeasureTheory.kroneckerCondExp μ κ F =
        fun x ↦ ∫ y, F y ∂(kroneckerDisintegration μ κ x) from
        funext (kroneckerCondExp_apply μ κ F)]
    exact (hF.meas.stronglyMeasurable.integral_kernel
      (κ := kroneckerDisintegration μ κ)).measurable
  · rw [kroneckerCondExp_def]
    simpa [probReal_univ] using norm_integral_le_of_norm_le_const
      (μ := kroneckerDisintegration μ κ z) (.of_forall hC)

private lemma integral_norm_add_sq_le_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, ‖f x + g x‖ ^ 2 ∂μ ≤ 2 * ∫ x, ‖f x‖ ^ 2 ∂μ + 2 * ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have hf2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg2 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hf2.const_mul _)
    (hg2.const_mul _)]
  refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
    ((hf2.const_mul _).add (hg2.const_mul _)) (.of_forall fun x ↦ ?_)
  nlinarith [norm_add_le (f x) (g x), sq_nonneg (‖f x‖ - ‖g x‖), norm_nonneg (f x + g x)]

private lemma norm_folnerSumAvg_sq_le_avg {ι E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (F : Finset ι) (x : ι → E) :
    ‖folnerSumAvg F x‖ ^ 2 ≤ folnerSumAvg F (fun i ↦ ‖x i‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_folnerSumAvg_le F x) 2).trans
    (sq_folnerSumAvg_le F fun i ↦ ‖x i‖)

private lemma polishSpace_of_compact_metrizable (Y : Type*) [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace Y] : PolishSpace Y := by
  let _ := TopologicalSpace.metrizableSpaceMetric Y
  have : CompleteSpace Y := complete_of_compact
  infer_instance

private lemma standardBorelSpace_of_compact_metrizable (Y : Type*) [TopologicalSpace Y]
    [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y] :
    StandardBorelSpace Y := by
  have : PolishSpace Y := polishSpace_of_compact_metrizable Y
  infer_instance

end PrivateHelpers

/-! ### 2. Generic pairs for Kronecker relative products -/

section GenericPairs

private noncomputable def torusChar (n : ℕ →₀ ℤ) (z : CountableTorus) : ℂ :=
  (AddCircle.toCircle (n.sum fun j k ↦ k • z j) : ℂ)

private lemma continuous_torusChar (n : ℕ →₀ ℤ) : Continuous (torusChar n) := by
  refine continuous_subtypeVal.comp (AddCircle.continuous_toCircle.comp ?_)
  simp only [Finsupp.sum]
  exact continuous_finsetSum _ fun j _ ↦ (continuous_zsmul _).comp (continuous_apply j)

private lemma torusChar_add (n : ℕ →₀ ℤ) (z w : CountableTorus) :
    torusChar n (z + w) = torusChar n z * torusChar n w := by
  simp only [torusChar, Pi.add_apply, smul_add, Finsupp.sum_add, AddCircle.toCircle_add,
    Circle.coe_mul]

private lemma torusChar_add_index (n n' : ℕ →₀ ℤ) (z : CountableTorus) :
    torusChar (n + n') z = torusChar n z * torusChar n' z := by
  have hsum : ((n + n').sum fun j k ↦ k • z j) =
      (n.sum fun j k ↦ k • z j) + n'.sum fun j k ↦ k • z j :=
    Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)
  simp only [torusChar, hsum, AddCircle.toCircle_add, Circle.coe_mul]

private lemma torusChar_neg_index (n : ℕ →₀ ℤ) (z : CountableTorus) :
    torusChar (-n) z = conj (torusChar n z) := by
  have hneg : ((-n).sum fun j k ↦ k • z j) = -(n.sum fun j k ↦ k • z j) := by
    rw [Finsupp.sum_neg_index (h := fun j k ↦ k • z j) (fun _ ↦ zero_smul _ _)]
    simp only [neg_smul, Finsupp.sum_neg]
  simp only [torusChar, hneg, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

private noncomputable def kroneckerCharMap {Γ : Type*} [AddCommGroup Γ]
    (α : Γ →+ CountableTorus) (n : ℕ →₀ ℤ) : C(AbelianKroneckerGroup α, ℂ) :=
  ⟨fun z ↦ torusChar n z.val, (continuous_torusChar n).comp continuous_subtypeVal⟩

private noncomputable def trigStarSubalg {Γ : Type*} [AddCommGroup Γ]
    (α : Γ →+ CountableTorus) : StarSubalgebra ℂ C(AbelianKroneckerGroup α, ℂ) where
  carrier := Submodule.span ℂ (Set.range (kroneckerCharMap α))
  mul_mem' {a b} ha hb := by
    have hmul := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at hmul
    refine Submodule.span_mono ?_ hmul
    rintro _ ⟨_, ⟨n, rfl⟩, _, ⟨n', rfl⟩, rfl⟩
    exact ⟨n + n', by ext z; exact torusChar_add_index n n' z.val⟩
  one_mem' := Submodule.subset_span ⟨0, by ext z; simp [kroneckerCharMap, torusChar]⟩
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨0, by ext z; simp [kroneckerCharMap, torusChar]⟩)
  star_mem' {a} ha := by
    induction ha using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨n, rfl⟩
      exact Submodule.subset_span ⟨-n, by ext z; exact torusChar_neg_index n z.val⟩
    | zero => simp
    | add _ _ _ _ hx hy => rw [star_add]; exact Submodule.add_mem _ hx hy
    | smul c _ _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx

private lemma exists_trigPoly_l2_approx {Γ : Type*} [AddCommGroup Γ] (α : Γ →+ CountableTorus)
    {G : AbelianKroneckerGroup α → ℂ} (hG : IsBddMeas G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : Finset C(AbelianKroneckerGroup α, ℂ)) (c : C(AbelianKroneckerGroup α, ℂ) → ℂ),
      (↑s ⊆ Set.range (kroneckerCharMap α)) ∧
      ∫ z, ‖G z - ∑ χ ∈ s, c χ * χ z‖ ^ 2 ∂abelianKroneckerHaar α < δ := by
  classical
  let m := abelianKroneckerHaar α
  have hsep : (trigStarSubalg α).SeparatesPoints := by
    intro z w hzw
    have hne : (z : CountableTorus) ≠ w := fun h ↦ hzw (Subtype.ext h)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    refine ⟨_, ⟨kroneckerCharMap α (Finsupp.single j 1),
      Submodule.subset_span ⟨_, rfl⟩, rfl⟩, ?_⟩
    have hsingle : ∀ v : CountableTorus,
        torusChar (Finsupp.single j 1) v = (AddCircle.toCircle (v j) : ℂ) := fun v ↦ by
      simp [torusChar]
    change torusChar (Finsupp.single j 1) z.val ≠ torusChar (Finsupp.single j 1) w.val
    rw [hsingle z.val, hsingle w.val]
    intro heq
    exact hj (AddCircle.injective_toCircle one_ne_zero (Subtype.ext heq))
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (trigStarSubalg α) hsep
  have hG' : MemLp G (ENNReal.ofReal 2) m := by simpa using hG.memLp 2
  obtain ⟨g₀, hg₀, -⟩ :=
    hG'.exists_boundedContinuous_integral_rpow_sub_le two_pos (ε := δ / 5) (by positivity)
  simp only [Real.rpow_two] at hg₀
  let G₀ : C(AbelianKroneckerGroup α, ℂ) := g₀.toContinuousMap
  set η : ℝ := Real.sqrt (δ / 5)
  have hη : 0 < η := by positivity
  have hGG₀_int : ∫ z, ‖G z - G₀ z‖ ^ 2 ∂m ≤ δ / 5 := hg₀
  have hG₀_cl : G₀ ∈ (trigStarSubalg α).topologicalClosure := by rw [htop]; trivial
  obtain ⟨P, hP, hdistP⟩ := Metric.mem_closure_iff.mp hG₀_cl η hη
  obtain ⟨c, s, hs, -, rfl⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hP
  refine ⟨s, c, hs, ?_⟩
  let Pfun : AbelianKroneckerGroup α → ℂ := fun z ↦ ∑ χ ∈ s, c χ * χ z
  have hPb : IsBddMeas Pfun := IsBddMeas.finsetSum s fun χ _ ↦
    (IsBddMeas.const (c χ)).mul (IsBddMeas.of_continuous χ)
  have hG₀b : IsBddMeas (⇑G₀) := IsBddMeas.of_continuous G₀
  have hG₀P_int : ∫ z, ‖G₀ z - Pfun z‖ ^ 2 ∂m ≤ η ^ 2 := by
    have hpt : ∀ z, ‖G₀ z - Pfun z‖ ^ 2 ≤ η ^ 2 := fun z ↦ by
      have h1 : ‖G₀ z - Pfun z‖ ≤ dist G₀ (∑ a ∈ s, c a • a) := by
        have heq : Pfun z = (∑ a ∈ s, c a • a) z := by
          simp [Pfun]
        rw [heq, ← dist_eq_norm]
        exact ContinuousMap.dist_apply_le_dist z
      exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans hdistP.le) 2
    calc ∫ z, ‖G₀ z - Pfun z‖ ^ 2 ∂m ≤ ∫ _z, η ^ 2 ∂m :=
          integral_mono ((memLp_two_iff_integrable_sq_norm
            (hG₀b.sub hPb).meas.aestronglyMeasurable).mp ((hG₀b.sub hPb).memLp 2))
            (integrable_const _) hpt
      _ = η ^ 2 := by simp [m, probReal_univ]
  have hadd := integral_norm_add_sq_le_two (μ := m) ((hG.sub hG₀b).memLp 2)
    ((hG₀b.sub hPb).memLp 2)
  have hsum_eq : ∀ z, ‖(G z - G₀ z) + (G₀ z - Pfun z)‖ ^ 2 = ‖G z - Pfun z‖ ^ 2 := fun z ↦ by
    congr 2; ring
  simp_rw [hsum_eq] at hadd
  have hη_sq : η ^ 2 = δ / 5 := Real.sq_sqrt (by positivity)
  linarith

private lemma isFolnerGeneric_complex {Γ Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [CompactSpace Y] [OpensMeasurableSpace Y] [VAdd Γ Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {Φ : ℕ → Finset Γ} {y₀ : Y} (hy₀ : IsFolnerGeneric μ Φ y₀) (F : C(Y, ℂ)) :
    Tendsto (fun N ↦ folnerSumAvg (Φ N) (fun γ ↦ F (γ +ᵥ y₀))) atTop (𝓝 (∫ y, F y ∂μ)) := by
  let Fre : C(Y, ℝ) := ⟨fun y ↦ (F y).re, Complex.continuous_re.comp F.continuous⟩
  let Fim : C(Y, ℝ) := ⟨fun y ↦ (F y).im, Complex.continuous_im.comp F.continuous⟩
  have hF_int : Integrable (fun y ↦ F y) μ := (IsBddMeas.of_continuous F).integrable
  have hint_eq : ∫ y, F y ∂μ =
      ((∫ y, Fre y ∂μ : ℝ) : ℂ) + ((∫ y, Fim y ∂μ : ℝ) : ℂ) * Complex.I := by
    rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
      ← integral_add hF_int.re.ofReal (hF_int.im.ofReal.mul_const _)]
    exact integral_congr_ae (.of_forall fun y ↦ (Complex.re_add_im (F y)).symm)
  rw [hint_eq]
  refine (((Complex.continuous_ofReal.tendsto _).comp (hy₀ Fre)).add
    (((Complex.continuous_ofReal.tendsto _).comp (hy₀ Fim)).mul_const Complex.I)).congr fun N ↦ ?_
  simp only [Function.comp_apply, folnerSumAvg_def, Fre, Fim, ContinuousMap.coe_mk,
    Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum,
    Complex.ofReal_natCast]
  rw [mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun γ _ ↦ Complex.re_add_im (F (γ +ᵥ y₀)))

private lemma integral_norm_weighted_avg_sq_le_haar {Γ : Type*} [AddCommGroup Γ]
    {α : Γ →+ CountableTorus} {H : AbelianKroneckerGroup α → ℂ} (hH : IsBddMeas H)
    (F : Finset Γ) (w : Γ → ℂ) {B : ℝ} (hB : ∀ γ, ‖w γ‖ ≤ B) :
    ∫ z, ‖folnerSumAvg F (fun γ ↦ w γ * H (z + abelianKroneckerHom α γ))‖ ^ 2
        ∂abelianKroneckerHaar α ≤
      B ^ 2 * ∫ z, ‖H z‖ ^ 2 ∂abelianKroneckerHaar α := by
  have hH2 : Integrable (fun z ↦ ‖H z‖ ^ 2) (abelianKroneckerHaar α) :=
    (memLp_two_iff_integrable_sq_norm hH.meas.aestronglyMeasurable).mp (hH.memLp 2)
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp only [folnerSumAvg_empty, norm_zero]
    norm_num
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hH2γ : ∀ γ : Γ,
      Integrable (fun z ↦ ‖H (z + abelianKroneckerHom α γ)‖ ^ 2) (abelianKroneckerHaar α) :=
    fun γ ↦ by
      have hbγ := hH.comp (measurable_add_const (abelianKroneckerHom α γ))
      exact (memLp_two_iff_integrable_sq_norm hbγ.meas.aestronglyMeasurable).mp (hbγ.memLp 2)
  have hint : Integrable
      (fun z ↦ folnerSumAvg F fun γ ↦ B ^ 2 * ‖H (z + abelianKroneckerHom α γ)‖ ^ 2)
      (abelianKroneckerHaar α) := by
    simp only [folnerSumAvg_def, smul_eq_mul]
    exact (integrable_finsetSum _ fun γ _ ↦ (hH2γ γ).const_mul _).const_mul _
  calc ∫ z, ‖folnerSumAvg F (fun γ ↦ w γ * H (z + abelianKroneckerHom α γ))‖ ^ 2
          ∂abelianKroneckerHaar α
      ≤ ∫ z, (folnerSumAvg F fun γ ↦ B ^ 2 * ‖H (z + abelianKroneckerHom α γ)‖ ^ 2)
          ∂abelianKroneckerHaar α := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) hint
          (.of_forall fun z ↦ ?_)
        refine (norm_folnerSumAvg_sq_le_avg F _).trans (folnerSumAvg_mono fun γ _ ↦ ?_)
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB γ) 2)
          (by positivity)
    _ = B ^ 2 * ∫ z, ‖H z‖ ^ 2 ∂abelianKroneckerHaar α := by
        simp only [folnerSumAvg_def, smul_eq_mul]
        rw [integral_const_mul, integral_finsetSum _ fun γ _ ↦ (hH2γ γ).const_mul _]
        simp_rw [integral_const_mul,
          integral_add_right_abelianKroneckerHaar α (fun z ↦ ‖H z‖ ^ 2)]
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (by exact_mod_cast hF.card_pos.ne'), one_mul]

private lemma tendsto_weighted_kronecker_l2 {Γ Y : Type*} [AddCommGroup Γ]
    {α : Γ →+ CountableTorus} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] [AddAction Γ Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    {π : Y → AbelianKroneckerGroup α} (hπc : Continuous π)
    (hπe : ∀ (γ : Γ) (y : Y), π (γ +ᵥ y) = π y + abelianKroneckerHom α γ)
    (hπ : IsAbelianKroneckerMap μ α π) {Φ : ℕ → Finset Γ}
    {y₀ : Y} (hy₀ : IsFolnerGeneric μ Φ y₀) (f : C(Y, ℂ))
    {G : AbelianKroneckerGroup α → ℂ} (hG : IsBddMeas G) :
    Tendsto
      (fun N ↦ ∫ z, ‖folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * G (z + abelianKroneckerHom α γ)) -
        ∫ v, kroneckerCondExp μ π f v * G (v + (z - π y₀))
          ∂abelianKroneckerHaar α‖ ^ 2 ∂abelianKroneckerHaar α)
      atTop (𝓝 0) := by
  let m := abelianKroneckerHaar α
  have hfb : IsBddMeas f := IsBddMeas.of_continuous f
  rw [Metric.tendsto_atTop]
  intro ε hε
  set B : ℝ := ‖f‖ + 1
  have hB0 : 0 < B := by positivity
  have hfB : ∀ γ : Γ, ‖f (γ +ᵥ y₀)‖ ≤ B := fun γ ↦ (f.norm_coe_le_norm _).trans (by linarith)
  have hftB : ∀ v : AbelianKroneckerGroup α, ‖kroneckerCondExp μ π f v‖ ≤ B := fun v ↦ by
    rw [kroneckerCondExp_def]
    exact (norm_integral_le_of_norm_le_const
      (.of_forall fun y ↦ f.norm_coe_le_norm y)).trans (by simp [B, probReal_univ])
  set δ : ℝ := ε / (16 * B ^ 2)
  have hδ : 0 < δ := by positivity
  obtain ⟨t, c, ht, hGQ⟩ := exists_trigPoly_l2_approx α hG hδ
  let Q : AbelianKroneckerGroup α → ℂ := fun z ↦ ∑ χ ∈ t, c χ * χ z
  have hQb : IsBddMeas Q := IsBddMeas.finsetSum t fun χ _ ↦
    (IsBddMeas.const (c χ)).mul (IsBddMeas.of_continuous χ)
  let H : AbelianKroneckerGroup α → ℂ := fun z ↦ G z - Q z
  have hHb : IsBddMeas H := hG.sub hQb
  have hχ_add : ∀ χ ∈ t, ∀ a b : AbelianKroneckerGroup α, χ (a + b) = χ a * χ b :=
    fun χ hχ a b ↦ by rcases ht hχ with ⟨n, rfl⟩; exact torusChar_add n a.val b.val
  have hχ_norm : ∀ χ ∈ t, ∀ a : AbelianKroneckerGroup α, ‖χ a‖ = 1 :=
    fun χ hχ a ↦ by rcases ht hχ with ⟨n, rfl⟩; exact Circle.norm_coe _
  have hQ_lim : Tendsto
      (fun N ↦ ∫ z, ‖folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * Q (z + abelianKroneckerHom α γ)) -
        ∫ v, kroneckerCondExp μ π f v * Q (v + (z - π y₀)) ∂m‖ ^ 2 ∂m)
      atTop (𝓝 0) := by
    have hchar_lim : ∀ χ : C(AbelianKroneckerGroup α, ℂ), Tendsto (fun N ↦
        ‖folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * χ (π (γ +ᵥ y₀))) -
          ∫ v, kroneckerCondExp μ π f v * χ v ∂m‖) atTop (𝓝 0) := fun χ ↦ by
      let F_χ : C(Y, ℂ) := ⟨fun y ↦ f y * χ (π y), f.continuous.mul (χ.continuous.comp hπc)⟩
      have hgen_χ := isFolnerGeneric_complex hy₀ F_χ
      have hint_eq : ∫ y, F_χ y ∂μ = ∫ v, kroneckerCondExp μ π f v * χ v ∂m := by
        have h1 := hπ.integral_mul_kroneckerCondExp (G := χ)
          χ.continuous.measurable (IsBddMeas.of_continuous χ).integrable
          f.continuous.measurable (fun y ↦ f.norm_coe_le_norm y)
        dsimp only [F_χ, ContinuousMap.coe_mk]
        rw [show (fun y ↦ f y * χ (π y)) = fun y ↦ χ (π y) * f y from
            funext fun _ ↦ mul_comm _ _, h1]
        congr 1; funext v; exact mul_comm _ _
      rw [hint_eq] at hgen_χ
      exact tendsto_iff_norm_sub_tendsto_zero.mp hgen_χ
    let supBound : ℕ → ℝ := fun N ↦ ∑ χ ∈ t, ‖c χ‖ *
      ‖folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * χ (π (γ +ᵥ y₀))) -
        ∫ v, kroneckerCondExp μ π f v * χ v ∂m‖
    have hsup_lim : Tendsto (fun N ↦ supBound N ^ 2) atTop (𝓝 0) := by
      have hsum0 : Tendsto supBound atTop (𝓝 0) := by
        have h := tendsto_finsetSum t fun χ _ ↦ (hchar_lim χ).const_mul ‖c χ‖
        simpa only [Finset.sum_const_zero, mul_zero] using h
      simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hsum0.pow 2
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun N ↦ ?_) hsup_lim
    have hterm2_all : ∀ z : AbelianKroneckerGroup α,
        ∫ v, kroneckerCondExp μ π f v * Q (v + (z - π y₀)) ∂m =
          ∑ χ ∈ t, c χ * χ (z - π y₀) * ∫ v, kroneckerCondExp μ π f v * χ v ∂m := fun z ↦ by
      simp only [Q, Finset.mul_sum]
      rw [integral_finsetSum t fun χ _ ↦ (hfb.kroneckerCondExp.mul
        ((IsBddMeas.const (c χ)).mul
          ((IsBddMeas.of_continuous χ).comp (measurable_add_const _)))).integrable]
      refine Finset.sum_congr rfl fun χ hχ ↦ ?_
      have hfun : (fun v ↦ kroneckerCondExp μ π f v * (c χ * χ (v + (z - π y₀)))) =
          fun v ↦ (c χ * χ (z - π y₀)) * (kroneckerCondExp μ π f v * χ v) := by
        funext v; rw [hχ_add χ hχ v (z - π y₀)]; ring
      rw [hfun, integral_const_mul]
    have hpt : ∀ z : AbelianKroneckerGroup α,
        ‖folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * Q (z + abelianKroneckerHom α γ)) -
          ∫ v, kroneckerCondExp μ π f v * Q (v + (z - π y₀)) ∂m‖ ≤ supBound N := fun z ↦ by
      have hterm1 : folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * Q (z + abelianKroneckerHom α γ)) =
          ∑ χ ∈ t, c χ * χ (z - π y₀) *
            folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * χ (π (γ +ᵥ y₀))) := by
        simp only [Q, folnerSumAvg_def, Complex.real_smul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ hχ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
        have hadd_z : z + abelianKroneckerHom α γ = (z - π y₀) + π (γ +ᵥ y₀) := by
          rw [hπe γ y₀]; abel
        rw [hadd_z, hχ_add χ hχ (z - π y₀) (π (γ +ᵥ y₀))]; ring
      rw [hterm1, hterm2_all z, ← Finset.sum_sub_distrib]
      refine (norm_sum_le t _).trans (Finset.sum_le_sum fun χ hχ ↦ ?_)
      rw [← mul_sub, norm_mul, norm_mul, hχ_norm χ hχ (z - π y₀), mul_one]
    have hmeas_lhs : IsBddMeas (fun z ↦
        folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * Q (z + abelianKroneckerHom α γ)) -
          ∫ v, kroneckerCondExp μ π f v * Q (v + (z - π y₀)) ∂m) := by
      have hm1 : IsBddMeas (fun z ↦
          folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * Q (z + abelianKroneckerHom α γ))) :=
        IsBddMeas.folnerSumAvg (Φ N) fun _ _ ↦
          (IsBddMeas.const _).mul (hQb.comp (measurable_add_const _))
      have hm2 : Continuous (fun z ↦ ∫ v, kroneckerCondExp μ π f v * Q (v + (z - π y₀)) ∂m) := by
        rw [show (fun z ↦ ∫ v, kroneckerCondExp μ π f v * Q (v + (z - π y₀)) ∂m) =
            fun z ↦ ∑ χ ∈ t, c χ * χ (z - π y₀) *
              ∫ v, kroneckerCondExp μ π f v * χ v ∂m from funext hterm2_all]
        exact continuous_finsetSum t fun χ _ ↦
          (continuous_const.mul (χ.continuous.comp
            (continuous_id.sub continuous_const))).mul continuous_const
      exact hm1.sub (IsBddMeas.of_continuous ⟨_, hm2⟩)
    have hint_lhs : Integrable (fun z ↦
        ‖folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * Q (z + abelianKroneckerHom α γ)) -
          ∫ v, kroneckerCondExp μ π f v * Q (v + (z - π y₀)) ∂m‖ ^ 2) m :=
      (memLp_two_iff_integrable_sq_norm hmeas_lhs.meas.aestronglyMeasurable).mp
        (hmeas_lhs.memLp 2)
    calc ∫ z, ‖folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * Q (z + abelianKroneckerHom α γ)) -
            ∫ v, kroneckerCondExp μ π f v * Q (v + (z - π y₀)) ∂m‖ ^ 2 ∂m
        ≤ ∫ _z, supBound N ^ 2 ∂m :=
          integral_mono hint_lhs (integrable_const _) fun z ↦
            pow_le_pow_left₀ (norm_nonneg _) (hpt z) 2
      _ = supBound N ^ 2 := by simp [m, probReal_univ]
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hQ_lim (ε / 4) (by positivity)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hQN := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hQN
  have hH_emp : ∫ z, ‖folnerSumAvg (Φ N)
      (fun γ ↦ f (γ +ᵥ y₀) * H (z + abelianKroneckerHom α γ))‖ ^ 2 ∂m ≤ B ^ 2 * δ :=
    (integral_norm_weighted_avg_sq_le_haar hHb (Φ N) (fun γ ↦ f (γ +ᵥ y₀)) hfB).trans
      (mul_le_mul_of_nonneg_left hGQ.le (sq_nonneg B))
  have hH_int_pt : ∀ z : AbelianKroneckerGroup α,
      ‖∫ v, kroneckerCondExp μ π f v * H (v + (z - π y₀)) ∂m‖ ^ 2 ≤ B ^ 2 * δ := fun z ↦ by
    have h1 : ‖∫ v, kroneckerCondExp μ π f v * H (v + (z - π y₀)) ∂m‖ ≤
        B * ∫ v, ‖H (v + (z - π y₀))‖ ∂m := by
      have hintH : Integrable (fun v ↦ B * ‖H (v + (z - π y₀))‖) m :=
        ((hHb.comp (measurable_add_const _)).integrable.norm).const_mul B
      calc ‖∫ v, kroneckerCondExp μ π f v * H (v + (z - π y₀)) ∂m‖
          ≤ ∫ v, ‖kroneckerCondExp μ π f v * H (v + (z - π y₀))‖ ∂m :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ v, B * ‖H (v + (z - π y₀))‖ ∂m := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hintH
              (.of_forall fun v ↦ ?_)
            dsimp only
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hftB v) (norm_nonneg _)
        _ = B * ∫ v, ‖H (v + (z - π y₀))‖ ∂m := integral_const_mul _ _
    have hshift : ∫ v, ‖H (v + (z - π y₀))‖ ∂m = ∫ v, ‖H v‖ ∂m :=
      integral_add_right_abelianKroneckerHaar α (fun v ↦ ‖H v‖) (z - π y₀)
    rw [hshift] at h1
    have hcs : (∫ v, ‖H v‖ ∂m) ^ 2 ≤ ∫ v, ‖H v‖ ^ 2 ∂m := by
      have hH2 : Integrable (fun v ↦ ‖H v‖ ^ 2) m :=
        (memLp_two_iff_integrable_sq_norm hHb.meas.aestronglyMeasurable).mp (hHb.memLp 2)
      have hH1 : Integrable (fun v ↦ ‖H v‖) m := hHb.integrable.norm
      set M1 : ℝ := ∫ u, ‖H u‖ ∂m
      have hH12 : Integrable (fun v ↦ ‖H v‖ ^ 2 + -(2 * M1) * ‖H v‖) m :=
        hH2.add (hH1.const_mul _)
      have hexp : (fun v ↦ (‖H v‖ - M1) ^ 2) =
          fun v ↦ (‖H v‖ ^ 2 + -(2 * M1) * ‖H v‖) + M1 ^ 2 := by funext v; ring
      have hint_exp : 0 ≤ ∫ v, (‖H v‖ - M1) ^ 2 ∂m := integral_nonneg fun _ ↦ sq_nonneg _
      rw [hexp, integral_add hH12 (integrable_const _),
        integral_add hH2 (hH1.const_mul _), integral_const_mul] at hint_exp
      simp only [m, integral_const, probReal_univ, one_smul] at hint_exp
      nlinarith
    calc ‖∫ v, kroneckerCondExp μ π f v * H (v + (z - π y₀)) ∂m‖ ^ 2
        ≤ (B * ∫ v, ‖H v‖ ∂m) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = B ^ 2 * (∫ v, ‖H v‖ ∂m) ^ 2 := by ring
      _ ≤ B ^ 2 * ∫ v, ‖H v‖ ^ 2 ∂m := mul_le_mul_of_nonneg_left hcs (sq_nonneg B)
      _ ≤ B ^ 2 * δ := mul_le_mul_of_nonneg_left hGQ.le (sq_nonneg B)
  have hm_intG : Measurable (fun z ↦
      ∫ v, kroneckerCondExp μ π f v * G (v + (z - π y₀)) ∂m) :=
    (((hfb.kroneckerCondExp.meas.comp measurable_snd).mul
      (hG.meas.comp (measurable_snd.add
        (measurable_fst.sub_const _)))).stronglyMeasurable).integral_prod_right'.measurable
  have hm_intQ : Measurable (fun z ↦
      ∫ v, kroneckerCondExp μ π f v * Q (v + (z - π y₀)) ∂m) :=
    (((hfb.kroneckerCondExp.meas.comp measurable_snd).mul
      (hQb.meas.comp (measurable_snd.add
        (measurable_fst.sub_const _)))).stronglyMeasurable).integral_prod_right'.measurable
  have hGHQ_eq : (fun z ↦ ∫ v, kroneckerCondExp μ π f v * H (v + (z - π y₀)) ∂m) =
      fun z ↦ (∫ v, kroneckerCondExp μ π f v * G (v + (z - π y₀)) ∂m) -
        ∫ v, kroneckerCondExp μ π f v * Q (v + (z - π y₀)) ∂m := by
    funext z
    rw [← integral_sub
      (hfb.kroneckerCondExp.mul (hG.comp (measurable_add_const _))).integrable
      (hfb.kroneckerCondExp.mul (hQb.comp (measurable_add_const _))).integrable]
    congr 1; funext v; simp only [H]; ring
  have hm_intH : IsBddMeas (fun z ↦
      ∫ v, kroneckerCondExp μ π f v * H (v + (z - π y₀)) ∂m) := by
    refine ⟨hGHQ_eq ▸ hm_intG.sub hm_intQ, B ^ 2 * δ + 1, fun z ↦ ?_⟩
    have hsq := hH_int_pt z
    nlinarith [norm_nonneg (∫ v, kroneckerCondExp μ π f v * H (v + (z - π y₀)) ∂m),
      sq_nonneg (‖∫ v, kroneckerCondExp μ π f v * H (v + (z - π y₀)) ∂m‖ - 1)]
  have hH_int : ∫ z, ‖∫ v, kroneckerCondExp μ π f v * H (v + (z - π y₀)) ∂m‖ ^ 2 ∂m ≤
      B ^ 2 * δ := by
    calc ∫ z, ‖∫ v, kroneckerCondExp μ π f v * H (v + (z - π y₀)) ∂m‖ ^ 2 ∂m
        ≤ ∫ _z, B ^ 2 * δ ∂m :=
          integral_mono ((memLp_two_iff_integrable_sq_norm
            hm_intH.meas.aestronglyMeasurable).mp (hm_intH.memLp 2))
            (integrable_const _) hH_int_pt
      _ = B ^ 2 * δ := by simp [m, probReal_univ]
  have hsplit : ∀ z : AbelianKroneckerGroup α,
      folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * G (z + abelianKroneckerHom α γ)) -
        ∫ v, kroneckerCondExp μ π f v * G (v + (z - π y₀)) ∂m =
      (folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * Q (z + abelianKroneckerHom α γ)) -
        ∫ v, kroneckerCondExp μ π f v * Q (v + (z - π y₀)) ∂m) +
      (folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * H (z + abelianKroneckerHom α γ)) -
        ∫ v, kroneckerCondExp μ π f v * H (v + (z - π y₀)) ∂m) := fun z ↦ by
    have h1 : (fun γ ↦ f (γ +ᵥ y₀) * G (z + abelianKroneckerHom α γ)) =
        fun γ ↦ f (γ +ᵥ y₀) * Q (z + abelianKroneckerHom α γ) +
          f (γ +ᵥ y₀) * H (z + abelianKroneckerHom α γ) := by
      funext γ; simp only [H]; ring
    have h2 : ∫ v, kroneckerCondExp μ π f v * G (v + (z - π y₀)) ∂m =
        ∫ v, kroneckerCondExp μ π f v * Q (v + (z - π y₀)) ∂m +
          ∫ v, kroneckerCondExp μ π f v * H (v + (z - π y₀)) ∂m := by
      rw [← integral_add
        (hfb.kroneckerCondExp.mul (hQb.comp (measurable_add_const _))).integrable
        (hfb.kroneckerCondExp.mul (hHb.comp (measurable_add_const _))).integrable]
      congr 1; funext v; simp only [H]; ring
    rw [h1, folnerSumAvg_add, h2]
    ring
  have hm_partQ : IsBddMeas (fun z ↦
      folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * Q (z + abelianKroneckerHom α γ)) -
        ∫ v, kroneckerCondExp μ π f v * Q (v + (z - π y₀)) ∂m) := by
    obtain ⟨CQ, _, hCQ⟩ := hQb.exists_nonneg_bound
    exact (IsBddMeas.folnerSumAvg (Φ N) fun _ _ ↦
      (IsBddMeas.const _).mul (hQb.comp (measurable_add_const _))).sub
      ⟨hm_intQ, B * CQ, fun z ↦ (norm_integral_le_of_norm_le_const (.of_forall fun v ↦ by
        rw [norm_mul]
        exact mul_le_mul (hftB v) (hCQ _) (norm_nonneg _) hB0.le)).trans
          (by simp [m, probReal_univ])⟩
  have hm_H_emp : IsBddMeas (fun z ↦
      folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * H (z + abelianKroneckerHom α γ))) :=
    IsBddMeas.folnerSumAvg (Φ N) fun _ _ ↦
      (IsBddMeas.const _).mul (hHb.comp (measurable_add_const _))
  have hm_partH : IsBddMeas (fun z ↦
      folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * H (z + abelianKroneckerHom α γ)) -
        ∫ v, kroneckerCondExp μ π f v * H (v + (z - π y₀)) ∂m) :=
    hm_H_emp.sub hm_intH
  have hadd1 := integral_norm_add_sq_le_two (μ := m) (hm_partQ.memLp 2) (hm_partH.memLp 2)
  have hadd2 := integral_norm_add_sq_le_two (μ := m) (hm_H_emp.memLp 2) ((hm_intH.memLp 2).neg)
  simp only [← sub_eq_add_neg, Pi.neg_apply, norm_neg] at hadd2
  simp_rw [← hsplit] at hadd1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have h8 : 8 * (B ^ 2 * δ) = ε / 2 := by
    simp only [δ]
    field_simp
    ring
  linarith

private lemma tendsto_pair_folnerSumAvg_l2 {Γ Y : Type*} [AddCommGroup Γ]
    {α : Γ →+ CountableTorus} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] [AddAction Γ Y] [ContinuousConstVAdd Γ Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] [VAddInvariantMeasure Γ Y μ] {π : Y → AbelianKroneckerGroup α}
    (hπc : Continuous π)
    (hπe : ∀ (γ : Γ) (y : Y), π (γ +ᵥ y) = π y + abelianKroneckerHom α γ)
    (hπ : IsAbelianKroneckerMap μ α π) {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ)
    {y₀ : Y} (hy₀ : IsFolnerGeneric μ Φ y₀) (f g : C(Y, ℂ)) :
    Tendsto
      (fun N ↦ ∫ y, ‖folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * g (γ +ᵥ y)) -
        ∫ p, f p.1 * g p.2 ∂kroneckerRelProd μ π (π y - π y₀)‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  have _ : MeasurableConstVAdd Γ Y := ⟨fun γ ↦ (continuous_const_vadd γ).measurable⟩
  have hfb : IsBddMeas f := IsBddMeas.of_continuous f
  have hgb : IsBddMeas g := IsBddMeas.of_continuous g
  let G := kroneckerCondExp μ π g
  have hGb : IsBddMeas G := hgb.kroneckerCondExp
  let g₁ : Y → ℂ := fun y ↦ g y - G (π y)
  have hg₁b : IsBddMeas g₁ := hgb.sub (hGb.comp hπ.measurable)
  have hortho : ∀ h : Y → ℂ, MemLp h 2 μ → IsGroupEigenfunction (Γ := Γ) μ h →
      ∫ y, g₁ y * conj (h y) ∂μ = 0 :=
    fun h hh he ↦ hπ.ortho_eigenfunction_sub_kroneckerCondExp g.continuous.measurable
      (fun y ↦ g.norm_coe_le_norm y) hh he
  have hwm := tendsto_l2_folnerSumAvg_of_ortho_eigen μ (hg₁b.memLp 2) hortho hΦ
    (fun _ γ ↦ f (γ +ᵥ y₀)) (norm_nonneg f) (fun _ γ ↦ f.norm_coe_le_norm _)
  have hK := tendsto_weighted_kronecker_l2 hπc hπe hπ hy₀ f hGb
  have hK_pull : Tendsto
      (fun N ↦ ∫ y, ‖folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * G (π y + abelianKroneckerHom α γ)) -
        ∫ p, f p.1 * g p.2 ∂kroneckerRelProd μ π (π y - π y₀)‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
    refine hK.congr fun N ↦ ?_
    let ψ : AbelianKroneckerGroup α → ℝ := fun z ↦
      ‖folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * G (z + abelianKroneckerHom α γ)) -
        ∫ v, kroneckerCondExp μ π f v * G (v + (z - π y₀)) ∂abelianKroneckerHaar α‖ ^ 2
    have hψm : Measurable ψ := by
      have hm1 : Measurable (fun z ↦
          folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * G (z + abelianKroneckerHom α γ))) :=
        (IsBddMeas.folnerSumAvg (Φ N) fun _ _ ↦
          (IsBddMeas.const _).mul (hGb.comp (measurable_add_const _))).meas
      have hm2 : Measurable (fun z ↦
          ∫ v, kroneckerCondExp μ π f v * G (v + (z - π y₀)) ∂abelianKroneckerHaar α) :=
        (((hfb.kroneckerCondExp.meas.comp measurable_snd).mul
          (hGb.meas.comp (measurable_snd.add
            (measurable_fst.sub_const _)))).stronglyMeasurable).integral_prod_right'.measurable
      exact (hm1.sub hm2).norm.pow_const 2
    change ∫ z, ψ z ∂abelianKroneckerHaar α = _
    rw [← hπ.map_eq, integral_map hπ.measurable.aemeasurable hψm.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [ψ]
    rw [integral_kroneckerRelProd_mul f.continuous.measurable (fun y' ↦ f.norm_coe_le_norm y')
      g.continuous.measurable (fun y' ↦ g.norm_coe_le_norm y') (π y - π y₀)]
  have hsum_zero : Tendsto
      (fun N ↦ 2 * (∫ y, ‖folnerSumAvg (Φ N)
          (fun γ ↦ f (γ +ᵥ y₀) * G (π y + abelianKroneckerHom α γ)) -
            ∫ p, f p.1 * g p.2 ∂kroneckerRelProd μ π (π y - π y₀)‖ ^ 2 ∂μ) +
        2 * ∫ y, ‖folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * g₁ (γ +ᵥ y))‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
    simpa using (hK_pull.const_mul 2).add (hwm.const_mul 2)
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun N ↦ ?_) hsum_zero
  have hdec : ∀ y : Y,
      folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * g (γ +ᵥ y)) -
        ∫ p, f p.1 * g p.2 ∂kroneckerRelProd μ π (π y - π y₀) =
      (folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * G (π y + abelianKroneckerHom α γ)) -
        ∫ p, f p.1 * g p.2 ∂kroneckerRelProd μ π (π y - π y₀)) +
        folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * g₁ (γ +ᵥ y)) := fun y ↦ by
    have hpt : (fun γ ↦ f (γ +ᵥ y₀) * g (γ +ᵥ y)) =
        fun γ ↦ f (γ +ᵥ y₀) * G (π y + abelianKroneckerHom α γ) +
          f (γ +ᵥ y₀) * g₁ (γ +ᵥ y) := by
      funext γ; simp only [g₁]; rw [hπe γ y]; ring
    rw [hpt, folnerSumAvg_add]; ring
  have hJ_eq : (fun y : Y ↦ ∫ p, f p.1 * g p.2 ∂kroneckerRelProd μ π (π y - π y₀)) =
      fun y ↦ ∫ v, kroneckerCondExp μ π f v * G (v + (π y - π y₀)) ∂abelianKroneckerHaar α :=
    funext fun y ↦ integral_kroneckerRelProd_mul f.continuous.measurable
      (fun y' ↦ f.norm_coe_le_norm y') g.continuous.measurable
      (fun y' ↦ g.norm_coe_le_norm y') (π y - π y₀)
  have hm_intJ : IsBddMeas (fun y : Y ↦
      ∫ p, f p.1 * g p.2 ∂kroneckerRelProd μ π (π y - π y₀)) := by
    have hm_z : Measurable (fun z : AbelianKroneckerGroup α ↦
        ∫ v, kroneckerCondExp μ π f v * G (v + (z - π y₀)) ∂abelianKroneckerHaar α) :=
      (((hfb.kroneckerCondExp.meas.comp measurable_snd).mul
        (hGb.meas.comp (measurable_snd.add
          (measurable_fst.sub_const _)))).stronglyMeasurable).integral_prod_right'.measurable
    refine ⟨hJ_eq ▸ hm_z.comp hπ.measurable, ‖f‖ * ‖g‖, fun y ↦ ?_⟩
    refine (norm_integral_le_of_norm_le_const (C := ‖f‖ * ‖g‖) (.of_forall fun p ↦ ?_)).trans
      (by simp [probReal_univ])
    rw [norm_mul]
    exact mul_le_mul (f.norm_coe_le_norm p.1) (g.norm_coe_le_norm p.2) (norm_nonneg _)
      (norm_nonneg f)
  have hb1 : IsBddMeas (fun y : Y ↦
      folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * G (π y + abelianKroneckerHom α γ)) -
        ∫ p, f p.1 * g p.2 ∂kroneckerRelProd μ π (π y - π y₀)) :=
    (IsBddMeas.folnerSumAvg (Φ N) fun _ _ ↦
      (IsBddMeas.const _).mul (hGb.comp (hπ.measurable.add_const _))).sub hm_intJ
  have hb2 : IsBddMeas (fun y : Y ↦
      folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y₀) * g₁ (γ +ᵥ y))) :=
    IsBddMeas.folnerSumAvg (Φ N) fun γ _ ↦
      (IsBddMeas.const _).mul (hg₁b.comp (measurable_const_vadd γ))
  have hadd := integral_norm_add_sq_le_two (μ := μ) (hb1.memLp 2) (hb2.memLp 2)
  simpa only [← hdec] using hadd

private lemma exists_subseq_ae_tendsto_zero_local {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (b : ℕ → ℕ → Y → ℂ) (hm : ∀ k N, Measurable (b k N))
    (hint : ∀ k N, Integrable (fun y ↦ ‖b k N y‖ ^ 2) μ)
    (hb : ∀ k, Tendsto (fun N ↦ ∫ y, ‖b k N y‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ y ∂μ, ∀ k, Tendsto (fun j ↦ b k (φ j) y) atTop (𝓝 0) := by
  let c : ℕ → ℕ → ℝ := fun k N ↦ ∫ y, ‖b k N y‖ ^ 2 ∂μ
  have hN : ∀ j, ∃ N₀, ∀ N ≥ N₀, ∀ k ∈ Finset.range (j + 1), c k N < (1 / 2) ^ j := fun j ↦ by
    have hev : ∀ᶠ N in atTop, ∀ k ∈ Finset.range (j + 1), c k N < (1 / 2) ^ j := by
      rw [Filter.eventually_all_finset]
      exact fun k _ ↦ (hb k).eventually (gt_mem_nhds (by positivity))
    exact hev.exists_forall_of_atTop
  choose N₀ hN₀ using hN
  let φ : ℕ → ℕ := fun j ↦ Nat.rec (N₀ 0) (fun j acc ↦ max (acc + 1) (N₀ (j + 1))) j
  have hφs : ∀ j, φ (j + 1) = max (φ j + 1) (N₀ (j + 1)) := fun _ ↦ rfl
  have hφmono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦ by
    rw [hφs]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hφN : ∀ j, N₀ j ≤ φ j := fun j ↦ by
    cases j with
    | zero => exact le_rfl
    | succ j => rw [hφs]; exact le_max_right _ _
  refine ⟨φ, hφmono, ae_all_iff.mpr fun k ↦ ?_⟩
  have hsum : ∑' j, ENNReal.ofReal (c k (φ j)) ≠ ⊤ := by
    have hle : ∀ j, ENNReal.ofReal (c k (φ j)) ≤
        (if j < k then ENNReal.ofReal (c k (φ j)) else 0) + (2⁻¹ : ℝ≥0∞) ^ j := fun j ↦ by
      split_ifs with hj
      · exact le_self_add
      · rw [zero_add]
        have hlt := hN₀ j (φ j) (hφN j) k (Finset.mem_range.mpr (by omega))
        have heq : ENNReal.ofReal ((1 / 2 : ℝ) ^ j) = (2⁻¹ : ℝ≥0∞) ^ j := by
          rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
        rw [← heq]
        exact ENNReal.ofReal_le_ofReal hlt.le
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [tsum_add, ENNReal.tsum_geometric]
    refine ENNReal.add_ne_top.mpr ⟨?_, by simp⟩
    rw [tsum_eq_sum (s := Finset.range k) fun j hj ↦ by
      simp only [Finset.mem_range] at hj; simp [hj]]
    exact ENNReal.sum_ne_top.mpr fun j _ ↦ by split_ifs <;> simp
  have hlint : ∫⁻ y, ∑' j, ENNReal.ofReal (‖b k (φ j) y‖ ^ 2) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum (f := fun j y ↦ ENNReal.ofReal (‖b k (φ j) y‖ ^ 2)) fun j ↦
      (ENNReal.measurable_ofReal.comp ((hm k (φ j)).norm.pow_const 2)).aemeasurable]
    convert hsum using 1
    refine tsum_congr fun j ↦ ?_
    exact (ofReal_integral_eq_lintegral_ofReal (hint k (φ j))
      (.of_forall fun _ ↦ by positivity)).symm
  filter_upwards [ae_lt_top' (Measurable.aemeasurable (Measurable.tsum fun j ↦
    ENNReal.measurable_ofReal.comp ((hm k (φ j)).norm.pow_const 2))) hlint] with y hy
  have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy.ne
  have h2 : Tendsto (fun j ↦ ‖b k (φ j) y‖ ^ 2) atTop (𝓝 0) := by
    have hto := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    rw [ENNReal.toReal_zero] at hto
    exact hto.congr fun j ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at hsq
  exact hsq.congr fun j ↦ Real.sqrt_sq (norm_nonneg _)

private def tensorContMap (Y : Type*) [TopologicalSpace Y] (f g : C(Y, ℝ)) : C(Y × Y, ℝ) :=
  f.comp ⟨Prod.fst, continuous_fst⟩ * g.comp ⟨Prod.snd, continuous_snd⟩

private lemma isFolnerGeneric_of_dense_prod_local {Γ Y : Type*} [AddCommGroup Γ]
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [AddAction Γ Y] {ν : Measure (Y × Y)}
    [IsProbabilityMeasure ν] {Ψ : ℕ → Finset Γ} {x : Y × Y} {D : Set C(Y, ℝ)} (hD : Dense D)
    (h : ∀ f ∈ D, ∀ g ∈ D,
      Tendsto (fun N ↦ folnerSumAvg (Ψ N) fun γ ↦ f (γ +ᵥ x.1) * g (γ +ᵥ x.2))
        atTop (𝓝 (∫ p, f p.1 * g p.2 ∂ν))) :
    IsFolnerGeneric ν Ψ x := by
  have hintF : ∀ F : C(Y × Y, ℝ), Integrable (fun p ↦ F p) ν := fun F ↦
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let S : Submodule ℝ C(Y × Y, ℝ) :=
    { carrier := {F | Tendsto (fun N ↦ folnerSumAvg (Ψ N) fun γ ↦ F (γ +ᵥ x))
        atTop (𝓝 (∫ p, F p ∂ν))}
      add_mem' := fun {F G} hF hG ↦ by
        simp only [Set.mem_ofPred_eq, add_apply] at hF hG ⊢
        rw [integral_add (hintF F) (hintF G)]
        exact (hF.add hG).congr fun _ ↦ (folnerSumAvg_add _ _ _).symm
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, zero_apply, integral_zero]
        exact tendsto_const_nhds.congr fun _ ↦ by simp [folnerSumAvg_def]
      smul_mem' := fun c {F} hF ↦ by
        simp only [Set.mem_ofPred_eq, smul_apply, smul_eq_mul] at hF ⊢
        rw [integral_const_mul]
        exact (hF.const_mul c).congr fun _ ↦ by
          simp [folnerSumAvg_def, Finset.mul_sum, mul_left_comm] }
  have hSmem : ∀ F, F ∈ S ↔
      Tendsto (fun N ↦ folnerSumAvg (Ψ N) fun γ ↦ F (γ +ᵥ x)) atTop (𝓝 (∫ p, F p ∂ν)) :=
    fun _ ↦ Iff.rfl
  have hSc : IsClosed (S : Set C(Y × Y, ℝ)) := by
    refine isClosed_of_closure_subset fun F hF ↦ ?_
    rw [SetLike.mem_coe, hSmem, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨G, hG, hFG⟩ := Metric.mem_closure_iff.mp hF (ε / 3) (by positivity)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ((hSmem G).mp hG) (ε / 3) (by positivity)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hpt : ∀ p, ‖F p - G p‖ ≤ dist F G := fun p ↦ by
      rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist p
    have e1 : ‖(folnerSumAvg (Ψ N) fun γ ↦ F (γ +ᵥ x)) -
        folnerSumAvg (Ψ N) fun γ ↦ G (γ +ᵥ x)‖ ≤ dist F G := by
      rw [← folnerSumAvg_sub]
      exact norm_folnerSumAvg_le_of_le dist_nonneg fun _ _ ↦ hpt _
    have e2 : ‖(∫ p, F p ∂ν) - ∫ p, G p ∂ν‖ ≤ dist F G := by
      rw [← integral_sub (hintF F) (hintF G)]
      simpa using norm_integral_le_of_norm_le_const (μ := ν) (.of_forall hpt)
    have hGN := hN₀ N hN
    rw [Real.dist_eq] at hGN ⊢
    rw [Real.norm_eq_abs] at e1 e2
    have h3 : dist F G < ε / 3 := hFG
    have habs1 := abs_sub_le (folnerSumAvg (Ψ N) fun γ ↦ F (γ +ᵥ x))
      (folnerSumAvg (Ψ N) fun γ ↦ G (γ +ᵥ x)) (∫ p, F p ∂ν)
    have habs2 := abs_sub_le (folnerSumAvg (Ψ N) fun γ ↦ G (γ +ᵥ x))
      (∫ p, G p ∂ν) (∫ p, F p ∂ν)
    rw [abs_sub_comm (∫ p, G p ∂ν)] at habs2
    linarith
  have hT : ∀ f g : C(Y, ℝ), tensorContMap Y f g ∈ S := fun f g ↦ by
    change tensorContMap Y f g ∈ (S : Set C(Y × Y, ℝ))
    rw [← hSc.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    set δ : ℝ := min 1 (ε / (2 * (‖f‖ + ‖g‖ + 2)))
    have hδ0 : 0 < δ := lt_min one_pos (by positivity)
    obtain ⟨d, hd1, hd2⟩ := Metric.dense_iff.mp hD f δ hδ0
    obtain ⟨e, he1, he2⟩ := Metric.dense_iff.mp hD g δ hδ0
    have hfd : dist f d < δ := by rwa [dist_comm]
    have hge : dist g e < δ := by rwa [dist_comm]
    refine ⟨tensorContMap Y d e, (h d hd2 e he2).congr fun _ ↦ rfl, ?_⟩
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδε : δ ≤ ε / (2 * (‖f‖ + ‖g‖ + 2)) := min_le_right _ _
    have he_norm : ‖e‖ ≤ ‖g‖ + 1 := by
      have hsub := norm_sub_norm_le e g
      rw [← dist_eq_norm, dist_comm] at hsub
      linarith
    have hbound : dist (tensorContMap Y f g) (tensorContMap Y d e) ≤
        ‖f‖ * δ + δ * (‖g‖ + 1) := by
      refine (ContinuousMap.dist_le (by positivity)).mpr fun p ↦ ?_
      change dist (f p.1 * g p.2) (d p.1 * e p.2) ≤ _
      rw [Real.dist_eq]
      have h1 : |f p.1| ≤ ‖f‖ := by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _
      have h2 : |g p.2 - e p.2| ≤ δ := by
        rw [← Real.dist_eq]; exact (ContinuousMap.dist_apply_le_dist _).trans hge.le
      have h3 : |f p.1 - d p.1| ≤ δ := by
        rw [← Real.dist_eq]; exact (ContinuousMap.dist_apply_le_dist _).trans hfd.le
      have h4 : |e p.2| ≤ ‖g‖ + 1 := by
        rw [← Real.norm_eq_abs]; exact (e.norm_coe_le_norm _).trans he_norm
      calc |f p.1 * g p.2 - d p.1 * e p.2|
          = |f p.1 * (g p.2 - e p.2) + (f p.1 - d p.1) * e p.2| := by congr 1; ring
        _ ≤ |f p.1| * |g p.2 - e p.2| + |f p.1 - d p.1| * |e p.2| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ ‖f‖ * δ + δ * (‖g‖ + 1) := by gcongr
    calc dist (tensorContMap Y f g) (tensorContMap Y d e)
        ≤ ‖f‖ * δ + δ * (‖g‖ + 1) := hbound
      _ = δ * (‖f‖ + ‖g‖ + 1) := by ring
      _ ≤ ε / (2 * (‖f‖ + ‖g‖ + 2)) * (‖f‖ + ‖g‖ + 2) :=
          mul_le_mul hδε (by linarith) (by positivity) (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  let A : Subalgebra ℝ C(Y × Y, ℝ) :=
    { carrier := Submodule.span ℝ
        (Set.range fun fg : C(Y, ℝ) × C(Y, ℝ) ↦ tensorContMap Y fg.1 fg.2)
      mul_mem' := fun {a b} ha hb ↦ by
        have hmul := Submodule.mul_mem_mul ha hb
        rw [Submodule.span_mul_span] at hmul
        refine Submodule.span_mono ?_ hmul
        rintro _ ⟨_, ⟨fg, rfl⟩, _, ⟨fg', rfl⟩, rfl⟩
        exact ⟨(fg.1 * fg'.1, fg.2 * fg'.2), by ext p; simp [tensorContMap]; ring⟩
      one_mem' := Submodule.subset_span ⟨(1, 1), by ext p; simp [tensorContMap]⟩
      add_mem' := Submodule.add_mem _
      zero_mem' := Submodule.zero_mem _
      algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨(1, 1), by ext p; simp [tensorContMap]⟩) }
  have hAS : (A : Set C(Y × Y, ℝ)) ⊆ S :=
    Submodule.span_le.mpr (by rintro _ ⟨fg, rfl⟩; exact hT fg.1 fg.2)
  have hsep : A.SeparatesPoints := by
    intro p q hpq
    have hsep1 : ∀ a b : Y, a ≠ b → ∃ f : C(Y, ℝ), f a ≠ f b := fun a b hab ↦ by
      obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed
        (isClosed_singleton (x := a)) (isClosed_singleton (x := b))
        (Set.disjoint_singleton.mpr hab)
      exact ⟨f, by rw [hf0 rfl, hf1 rfl]; norm_num⟩
    by_cases h1 : p.1 = q.1
    · obtain ⟨g, hg⟩ := hsep1 _ _ fun h2 ↦ hpq (Prod.ext h1 h2)
      exact ⟨_, ⟨tensorContMap Y 1 g, Submodule.subset_span ⟨(1, g), rfl⟩, rfl⟩,
        by simpa [tensorContMap] using hg⟩
    · obtain ⟨f, hf⟩ := hsep1 _ _ h1
      exact ⟨_, ⟨tensorContMap Y f 1, Submodule.subset_span ⟨(f, 1), rfl⟩, rfl⟩,
        by simpa [tensorContMap] using hf⟩
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  intro F
  have hF : F ∈ A.topologicalClosure := by rw [htop]; trivial
  have hcl : F ∈ closure (S : Set C(Y × Y, ℝ)) := closure_mono hAS hF
  rwa [hSc.closure_eq] at hcl

/-- **Generic-Pairs Theorem for Kronecker Relative Products**: if `π : Y → AbelianKroneckerGroup α`
is a continuous everywhere-equivariant abelian Kronecker factor map on a compact metrizable Borel
`Γ`-space `(Y, μ)` and `y₀ ∈ Y` is generic for `μ` along a Følner sequence `Φ`, then there exists a
strictly increasing subsequence `φ : ℕ → ℕ` such that for `μ`-almost every `y ∈ Y`, the pair
`(y₀, y)` is generic for `kroneckerRelProd μ π (π y - π y₀)` along `Φ ∘ φ`. -/
theorem exists_subseq_ae_isFolnerGeneric_kroneckerRelProd {Γ Y : Type*} [AddCommGroup Γ]
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y] [AddAction Γ Y]
    [ContinuousConstVAdd Γ Y] {α : Γ →+ CountableTorus} {μ : Measure Y} [IsProbabilityMeasure μ]
    [VAddInvariantMeasure Γ Y μ] {π : Y → AbelianKroneckerGroup α} (hπc : Continuous π)
    (hπe : ∀ (γ : Γ) (y : Y), π (γ +ᵥ y) = π y + abelianKroneckerHom α γ)
    (hπ : IsAbelianKroneckerMap μ α π) {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ)
    {y₀ : Y} (hy₀ : IsFolnerGeneric μ Φ y₀) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ y ∂μ, IsFolnerGeneric (kroneckerRelProd μ π (π y - π y₀)) (Φ ∘ φ) (y₀, y) := by
  have _ : SecondCountableTopology Y := by
    have := polishSpace_of_compact_metrizable Y; infer_instance
  have _ : MeasurableConstVAdd Γ Y := ⟨fun γ ↦ (continuous_const_vadd γ).measurable⟩
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense C(Y, ℝ)
  have hDne : (D ×ˢ D).Nonempty := by
    obtain ⟨d, hd⟩ := hDd.nonempty; exact ⟨(d, d), hd, hd⟩
  obtain ⟨e, he⟩ := (hDc.prod hDc).exists_eq_range hDne
  let toC : C(Y, ℝ) → C(Y, ℂ) := fun f ↦
    ⟨fun y ↦ (f y : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  let err : ℕ → ℕ → Y → ℂ := fun k N y ↦
    folnerSumAvg (Φ N) (fun γ ↦ toC (e k).1 (γ +ᵥ y₀) * toC (e k).2 (γ +ᵥ y)) -
      ∫ p, toC (e k).1 p.1 * toC (e k).2 p.2 ∂kroneckerRelProd μ π (π y - π y₀)
  have herr_bdd : ∀ k N, IsBddMeas (err k N) := fun k N ↦ by
    have hf1 := IsBddMeas.of_continuous (toC (e k).1)
    have hf2 := IsBddMeas.of_continuous (toC (e k).2)
    have hm1 : IsBddMeas (fun y ↦
        folnerSumAvg (Φ N) (fun γ ↦ toC (e k).1 (γ +ᵥ y₀) * toC (e k).2 (γ +ᵥ y))) :=
      IsBddMeas.folnerSumAvg (Φ N) fun γ _ ↦
        (IsBddMeas.const _).mul (hf2.comp (measurable_const_vadd γ))
    have hm_z : Measurable (fun z : AbelianKroneckerGroup α ↦
        ∫ v, kroneckerCondExp μ π (toC (e k).1) v *
          kroneckerCondExp μ π (toC (e k).2) (v + (z - π y₀)) ∂abelianKroneckerHaar α) :=
      (((hf1.kroneckerCondExp.meas.comp measurable_snd).mul
        (hf2.kroneckerCondExp.meas.comp (measurable_snd.add
          (measurable_fst.sub_const _)))).stronglyMeasurable).integral_prod_right'.measurable
    have hJ_eq : (fun y : Y ↦ ∫ p, toC (e k).1 p.1 * toC (e k).2 p.2
          ∂kroneckerRelProd μ π (π y - π y₀)) =
        fun y ↦ ∫ v, kroneckerCondExp μ π (toC (e k).1) v *
          kroneckerCondExp μ π (toC (e k).2) (v + (π y - π y₀)) ∂abelianKroneckerHaar α :=
      funext fun y ↦ integral_kroneckerRelProd_mul (toC (e k).1).continuous.measurable
        (fun y' ↦ (toC (e k).1).norm_coe_le_norm y') (toC (e k).2).continuous.measurable
        (fun y' ↦ (toC (e k).2).norm_coe_le_norm y') (π y - π y₀)
    have hm2 : IsBddMeas (fun y : Y ↦
        ∫ p, toC (e k).1 p.1 * toC (e k).2 p.2 ∂kroneckerRelProd μ π (π y - π y₀)) := by
      refine ⟨hJ_eq ▸ hm_z.comp hπ.measurable, ‖toC (e k).1‖ * ‖toC (e k).2‖, fun y ↦ ?_⟩
      refine (norm_integral_le_of_norm_le_const (C := ‖toC (e k).1‖ * ‖toC (e k).2‖)
        (.of_forall fun p ↦ ?_)).trans (by simp [probReal_univ])
      rw [norm_mul]
      exact mul_le_mul ((toC (e k).1).norm_coe_le_norm p.1)
        ((toC (e k).2).norm_coe_le_norm p.2) (norm_nonneg _) (norm_nonneg _)
    exact hm1.sub hm2
  obtain ⟨φ, hφ, hae⟩ := exists_subseq_ae_tendsto_zero_local err
    (fun k N ↦ (herr_bdd k N).meas)
    (fun k N ↦ (memLp_two_iff_integrable_sq_norm (herr_bdd k N).meas.aestronglyMeasurable).mp
      ((herr_bdd k N).memLp 2))
    (fun k ↦ tendsto_pair_folnerSumAvg_l2 hπc hπe hπ hΦ hy₀ (toC (e k).1) (toC (e k).2))
  refine ⟨φ, hφ, hae.mono fun y hy ↦ ?_⟩
  refine isFolnerGeneric_of_dense_prod_local hDd fun f hf g hg ↦ ?_
  have hmem : (f, g) ∈ Set.range e := he ▸ ⟨hf, hg⟩
  obtain ⟨k, hk⟩ := hmem
  have hk1 : (e k).1 = f := congrArg Prod.fst hk
  have hk2 : (e k).2 = g := congrArg Prod.snd hk
  have hk_re := (Complex.continuous_re.tendsto 0).comp (hy k)
  simp only [Complex.zero_re] at hk_re
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_zero_iff_norm_tendsto_zero.mp (hk_re.congr fun j ↦ ?_))
  dsimp only [Function.comp_apply, err, toC, ContinuousMap.coe_mk]
  rw [hk1, hk2]
  have h1 : (folnerSumAvg (Φ (φ j)) (fun γ ↦ (f (γ +ᵥ y₀) : ℂ) * (g (γ +ᵥ y) : ℂ))).re =
      folnerSumAvg (Φ (φ j)) (fun γ ↦ f (γ +ᵥ y₀) * g (γ +ᵥ y)) := by
    simp [folnerSumAvg_def, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  have h2 : (∫ p, (f p.1 : ℂ) * (g p.2 : ℂ) ∂kroneckerRelProd μ π (π y - π y₀)).re =
      ∫ p, f p.1 * g p.2 ∂kroneckerRelProd μ π (π y - π y₀) := by
    have heq : (fun p : Y × Y ↦ (f p.1 : ℂ) * (g p.2 : ℂ)) =
        fun p ↦ ((f p.1 * g p.2 : ℝ) : ℂ) := by funext p; push_cast; rfl
    rw [heq, integral_complex_ofReal, Complex.ofReal_re]
  rw [Complex.sub_re, h1, h2]

end GenericPairs

/-! ### 3. Continuous Kronecker graph extension with generic-point re-basing -/

section GraphExtension

private lemma support_subset_closure_orbit_of_isFolnerGeneric {Γ X : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] [VAdd Γ X] {μ : Measure X} [IsFiniteMeasure μ]
    {Ψ : ℕ → Finset Γ} {a : X} (hΨ : ∀ N, (Ψ N).Nonempty) (ha : IsFolnerGeneric μ Ψ a) :
    μ.support ⊆ closure (Set.range fun γ : Γ ↦ γ +ᵥ a) := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  intro x hx
  by_contra hnot
  obtain ⟨f, hfC, hfx, hf01⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
    (isClosed_singleton (x := x)) (Set.disjoint_singleton_right.mpr hnot)
  have havg0 : ∀ N, folnerSumAvg (Ψ N) (fun γ ↦ f (γ +ᵥ a)) = 0 := fun N ↦ by
    have h0 : ∀ γ ∈ Ψ N, f (γ +ᵥ a) = 0 := fun γ _ ↦ hfC (subset_closure ⟨γ, rfl⟩)
    rw [folnerSumAvg_congr h0]
    exact folnerSumAvg_const (hΨ N) 0
  have hint0 : ∫ y, f y ∂μ = 0 :=
    tendsto_nhds_unique (ha f) (by simpa only [havg0] using tendsto_const_nhds)
  let U : Set X := {y : X | 1 / 2 < f y}
  have hUo : IsOpen U := isOpen_lt continuous_const f.continuous
  have hxU : x ∈ U := by change 1 / 2 < f x; rw [hfx rfl]; norm_num
  have hμU_pos : 0 < μ U := (Measure.mem_support_iff_forall _).mp hx U (hUo.mem_nhds hxU)
  have hpos_real : 0 < μ.real U := ENNReal.toReal_pos hμU_pos.ne' (measure_ne_top μ U)
  have hintF : Integrable (fun y ↦ f y) μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlow : (1 / 2 : ℝ) * μ.real U ≤ ∫ y, f y ∂μ := by
    have h1 : (1 / 2 : ℝ) * μ.real U = ∫ y, U.indicator (fun _ ↦ (1 / 2 : ℝ)) y ∂μ := by
      rw [integral_indicator_const _ hUo.measurableSet, smul_eq_mul, mul_comm]
    rw [h1]
    refine integral_mono ((integrable_const _).indicator hUo.measurableSet) hintF fun y ↦ ?_
    by_cases hy : y ∈ U
    · simp only [Set.indicator_of_mem hy]
      exact le_of_lt hy
    · simp only [Set.indicator_of_notMem hy]
      exact (hf01 y).1
  linarith

private lemma ergodicVAdd_map_ae_local {Γ A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [VAdd Γ A] [VAdd Γ B] [MeasurableConstVAdd Γ B]
    {μ : Measure A} [ErgodicVAdd Γ A μ] {f : A → B} (hf : Measurable f)
    (heqv : ∀ γ : Γ, ∀ᵐ x ∂μ, f (γ +ᵥ x) = γ +ᵥ f x) :
    ErgodicVAdd Γ B (μ.map f) where
  measure_preimage_vadd γ s hs := by
    rw [Measure.map_apply hf (hs.preimage (measurable_const_vadd γ)), Measure.map_apply hf hs]
    have hae : f ⁻¹' ((γ +ᵥ ·) ⁻¹' s) =ᵐ[μ] (γ +ᵥ ·) ⁻¹' (f ⁻¹' s) :=
      (heqv γ).mono fun x hx ↦ by change (γ +ᵥ f x ∈ s) ↔ (f (γ +ᵥ x) ∈ s); rw [hx]
    rw [measure_congr hae]
    exact VAddInvariantMeasure.measure_preimage_vadd (μ := μ) γ (hf hs)
  aeconst_of_forall_preimage_vadd_ae_eq {s} hs hinv := by
    have h := ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq (G := Γ) (μ := μ) (hf hs)
      fun γ ↦ by
        obtain ⟨hd1, hd2⟩ := ae_eq_set.mp (hinv γ)
        rw [Measure.map_apply hf ((hs.preimage (measurable_const_vadd γ)).diff hs),
          Set.preimage_sdiff] at hd1
        rw [Measure.map_apply hf (hs.diff (hs.preimage (measurable_const_vadd γ))),
          Set.preimage_sdiff] at hd2
        have h0 : ((γ +ᵥ ·) ⁻¹' (f ⁻¹' s) : Set A) =ᵐ[μ] f ⁻¹' ((γ +ᵥ ·) ⁻¹' s) :=
          (heqv γ).mono fun x hx ↦ by change (f (γ +ᵥ x) ∈ s) ↔ (γ +ᵥ f x ∈ s); rw [hx]
        exact h0.trans (ae_eq_set.mpr ⟨hd1, hd2⟩)
    rw [eventuallyEmptyOrUniv_iff] at h ⊢
    exact h.imp (ae_map_iff hf.aemeasurable hs).mpr (ae_map_iff hf.aemeasurable hs.compl).mpr

/-- **Continuous Kronecker Graph Extension with Generic-Point Re-basing**: given any continuous
ergodic Borel probability action of an abelian group `Γ` on a compact metrizable space
`X : Type u` and a point `a ∈ X` generic for `μ₀` along a Følner sequence `Ψ₀`, there exist a
compact metrizable standard Borel `Γ`-space `Y : Type u`, an ergodic `Γ`-invariant Borel
probability measure `μ` on `Y`, a continuous `Γ`-equivariant factor map `p₁ : C(Y, X)` with
`μ.map p₁ = μ₀`, a rotation homomorphism `α : Γ →+ CountableTorus`, a continuous
everywhere-equivariant abelian Kronecker factor map `π : Y → AbelianKroneckerGroup α`, a Følner
sequence `Ψ` in `Γ`, and a point `y₀ ∈ Y` with `p₁ y₀ = a` that is generic for `μ` along `Ψ`. -/
theorem exists_continuous_kronecker_extension {Γ : Type*} [AddCommGroup Γ]
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] [AddAction Γ X] [ContinuousConstVAdd Γ X]
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀] [ErgodicVAdd Γ X μ₀]
    {Ψ₀ : ℕ → Finset Γ} (hΨ₀ : AddCommGroup.IsFolnerSeq Ψ₀) {a : X}
    (ha : IsFolnerGeneric μ₀ Ψ₀ a) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CompactSpace Y)
      (_ : TopologicalSpace.MetrizableSpace Y) (_ : MeasurableSpace Y) (_ : BorelSpace Y)
      (_ : StandardBorelSpace Y) (_ : AddAction Γ Y) (_ : ContinuousConstVAdd Γ Y)
      (μ : Measure Y) (_ : IsProbabilityMeasure μ) (_ : ErgodicVAdd Γ Y μ)
      (p₁ : C(Y, X)) (α : Γ →+ CountableTorus) (π : Y → AbelianKroneckerGroup α)
      (Ψ : ℕ → Finset Γ) (y₀ : Y),
      (∀ (γ : Γ) (y : Y), p₁ (γ +ᵥ y) = γ +ᵥ p₁ y) ∧ μ.map p₁ = μ₀ ∧
      Continuous π ∧ (∀ (γ : Γ) (y : Y), π (γ +ᵥ y) = π y + abelianKroneckerHom α γ) ∧
      IsAbelianKroneckerMap μ α π ∧ AddCommGroup.IsFolnerSeq Ψ ∧
      IsFolnerGeneric μ Ψ y₀ ∧ p₁ y₀ = a := by
  have _ : MeasurableConstVAdd Γ X := ⟨fun γ ↦ (continuous_const_vadd γ).measurable⟩
  obtain ⟨α, κ₀, hκ₀⟩ := exists_isAbelianKroneckerMap (Γ := Γ) μ₀
  let K := AbelianKroneckerGroup α
  let Y : Type u := X × K
  let _ : VAdd Γ Y := ⟨fun γ y ↦ (γ +ᵥ y.1, abelianKroneckerHom α γ + y.2)⟩
  let actY : AddAction Γ Y :=
    { zero_vadd := fun y ↦ Prod.ext (zero_vadd Γ y.1)
        (by change abelianKroneckerHom α 0 + y.2 = y.2; rw [map_zero, zero_add])
      add_vadd := fun γ₁ γ₂ y ↦ Prod.ext (add_vadd γ₁ γ₂ y.1)
        (by change abelianKroneckerHom α (γ₁ + γ₂) + y.2 =
              abelianKroneckerHom α γ₁ + (abelianKroneckerHom α γ₂ + y.2)
            rw [map_add, add_assoc]) }
  let _ : AddAction Γ Y := actY
  have hcontY : ContinuousConstVAdd Γ Y :=
    ⟨fun γ ↦ ((continuous_const_vadd γ).comp continuous_fst).prodMk
      (continuous_const.add continuous_snd)⟩
  have _ : ContinuousConstVAdd Γ Y := hcontY
  have _ : MeasurableConstVAdd Γ Y := ⟨fun γ ↦ (continuous_const_vadd γ).measurable⟩
  have hstdY : StandardBorelSpace Y := standardBorelSpace_of_compact_metrizable Y
  let emb : X → Y := fun x ↦ (x, κ₀ x)
  have hemb : Measurable emb := measurable_id'.prodMk hκ₀.measurable
  let μ : Measure Y := μ₀.map emb
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hemb MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hergY : ErgodicVAdd Γ Y μ :=
    ergodicVAdd_map_ae_local hemb fun γ ↦
      (hκ₀.ae_equivariant γ).mono fun x hx ↦ by
        change (γ +ᵥ x, κ₀ (γ +ᵥ x)) = (γ +ᵥ x, abelianKroneckerHom α γ + κ₀ x)
        rw [hx, add_comm]
  have _ : VAddInvariantMeasure Γ Y μ := hergY.toVAddInvariantMeasure
  let p₁ : C(Y, X) := ⟨Prod.fst, continuous_fst⟩
  let π : Y → K := Prod.snd
  have hp₁_map : μ.map p₁ = μ₀ := by
    change μ.map Prod.fst = μ₀
    rw [Measure.map_map continuous_fst.measurable hemb]
    exact Measure.map_id
  have hπ_map : μ.map π = abelianKroneckerHaar α := by
    rw [Measure.map_map continuous_snd.measurable hemb]
    exact hκ₀.map_eq
  have hπ_eqv : ∀ (γ : Γ) (y : Y), π (γ +ᵥ y) = π y + abelianKroneckerHom α γ :=
    fun γ y ↦ add_comm (abelianKroneckerHom α γ) y.2
  have hπ_kron : IsAbelianKroneckerMap μ α π := by
    refine ⟨continuous_snd.measurable, hπ_map, fun γ ↦ .of_forall (hπ_eqv γ),
      fun h hh2 ⟨ψ, hψ⟩ ↦ ?_⟩
    have hh_aem : AEMeasurable h μ := hh2.aestronglyMeasurable.aemeasurable
    let h₁ : Y → ℂ := hh_aem.mk h
    have hh₁m : Measurable h₁ := hh_aem.measurable_mk
    have hh₁eq : h =ᵐ[μ] h₁ := hh_aem.ae_eq_mk
    have heig₁ : ∀ γ : Γ, (fun p ↦ h₁ (γ +ᵥ p)) =ᵐ[μ] fun p ↦ ψ γ * h₁ p := fun γ ↦ by
      have hsh : (fun p ↦ h (γ +ᵥ p)) =ᵐ[μ] fun p ↦ h₁ (γ +ᵥ p) :=
        (measurePreserving_vadd γ μ).quasiMeasurePreserving.ae hh₁eq
      filter_upwards [hsh.symm, hψ γ, hh₁eq] with p hp1 hp2 hp3
      rw [hp1, hp2, hp3]
    let h₀ : X → ℂ := fun x ↦ h₁ (x, κ₀ x)
    have hh₀_lp : MemLp h₀ 2 μ₀ := by
      have hh₁_lp : MemLp h₁ 2 μ := hh2.ae_eq hh₁eq
      exact (memLp_map_measure_iff hh₁m.aestronglyMeasurable hemb.aemeasurable).mp hh₁_lp
    have heig₀ : ∀ γ : Γ, (fun x ↦ h₀ (γ +ᵥ x)) =ᵐ[μ₀] fun x ↦ ψ γ * h₀ x := fun γ ↦ by
      have hm_eq : MeasurableSet {p : Y | h₁ (γ +ᵥ p) = ψ γ * h₁ p} :=
        measurableSet_eq_fun (hh₁m.comp (measurable_const_vadd γ)) (measurable_const.mul hh₁m)
      have hae_pull : ∀ᵐ x ∂μ₀, h₁ (γ +ᵥ (x, κ₀ x)) = ψ γ * h₁ (x, κ₀ x) := by
        have he1 : ∀ᵐ p ∂μ, h₁ (γ +ᵥ p) = ψ γ * h₁ p := heig₁ γ
        rwa [ae_map_iff hemb.aemeasurable hm_eq] at he1
      filter_upwards [hκ₀.ae_equivariant γ, hae_pull] with x hx1 hx2
      change h₁ (γ +ᵥ x, κ₀ (γ +ᵥ x)) = ψ γ * h₁ (x, κ₀ x)
      rw [hx1, add_comm]
      exact hx2
    obtain ⟨g, hgm, hg_eq⟩ := hκ₀.eigen h₀ hh₀_lp ⟨ψ, heig₀⟩
    have hh₁_g : h₁ =ᵐ[μ] g ∘ π := by
      have hm_eq : MeasurableSet {p : Y | h₁ p = g (π p)} :=
        measurableSet_eq_fun hh₁m (hgm.comp continuous_snd.measurable)
      exact (ae_map_iff hemb.aemeasurable hm_eq).mpr hg_eq
    exact ⟨g, hgm, hh₁eq.trans hh₁_g⟩
  obtain ⟨φ, hφ_mono, hae_gen⟩ := exists_subseq_ae_isFolnerGeneric μ hΨ₀
  have hsupp : μ₀.support ⊆ closure (Set.range fun γ : Γ ↦ γ +ᵥ a) :=
    support_subset_closure_orbit_of_isFolnerGeneric hΨ₀.1 ha
  have hae_cl : ∀ᵐ y ∂μ, y.1 ∈ closure (Set.range fun γ : Γ ↦ γ +ᵥ a) := by
    rw [ae_map_iff hemb.aemeasurable (isClosed_closure.measurableSet.preimage measurable_fst)]
    exact Filter.mem_of_superset Measure.support_mem_ae hsupp
  obtain ⟨⟨x₁, z₁⟩, hgen₁, hx₁_cl⟩ := (hae_gen.and hae_cl).exists
  obtain ⟨w_seq, hw_mem, hw_lim⟩ := mem_closure_iff_seq_limit.mp hx₁_cl
  choose τ hτ using fun n ↦ Set.mem_range.mp (hw_mem n)
  have hτ_lim : Tendsto (fun n ↦ τ n +ᵥ a) atTop (𝓝 x₁) := by simpa only [hτ] using hw_lim
  obtain ⟨u, ψ, hψ_mono, hu_lim⟩ :=
    CompactSpace.tendsto_subseq (fun n ↦ abelianKroneckerHom α (τ n))
  let y₀ : Y := (a, z₁ - u)
  have hy₀_cl : (x₁, z₁) ∈ closure (Set.range fun γ : Γ ↦ γ +ᵥ y₀) := by
    refine mem_closure_iff_seq_limit.mpr ⟨fun j ↦ τ (ψ j) +ᵥ y₀,
      fun j ↦ ⟨τ (ψ j), rfl⟩, ?_⟩
    have h2 : Tendsto (fun j ↦ abelianKroneckerHom α (τ (ψ j)) + (z₁ - u)) atTop
        (𝓝 (u + (z₁ - u))) := hu_lim.add tendsto_const_nhds
    exact (hτ_lim.comp hψ_mono.tendsto_atTop).prodMk_nhds (by simpa only [add_sub_cancel] using h2)
  obtain ⟨Ψ, hΨ_fol, hy₀_gen⟩ := exists_isFolnerSeq_isFolnerGeneric_of_mem_closure_orbit
    (hΨ₀.comp hφ_mono) hgen₁ hy₀_cl
  exact ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hstdY,
    actY, hcontY, μ, hμ_prob, hergY, p₁, α, π, Ψ, y₀, fun _ _ ↦ rfl, hp₁_map, continuous_snd,
    hπ_eqv, hπ_kron, hΨ_fol, hy₀_gen, rfl⟩

end GraphExtension

end MeasureTheory
