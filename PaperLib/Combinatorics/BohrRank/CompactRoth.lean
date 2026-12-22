module

public import PaperLib.Combinatorics.BohrRank.TrilinearUniformity

import PaperLib.Topology.Algebra.Group.DenseGroupRotation

/-!
# Compact Roth-Type Triple Correlation and Triple Sumset Bohr Theorems

This module builds on `PaperLib.Combinatorics.BohrRank.BohrRegularity`,
`PaperLib.Combinatorics.BohrRank.TrilinearUniformity`,
`PaperLib.Combinatorics.BohrRank.CompactSumsets`, and
`PaperLib.Topology.Algebra.Group.DenseGroupRotation` to prove under standard Lean axioms:
1. **Compact Bohr-in-triple-correlation theorem** (Le–Lê): for every density `δ > 0` and positive
   range-index bounds `m₁, m₂, m₃`, there exist universal `(k, η)` such that for every compact
   Hausdorff Borel additive abelian group `K`, continuous endomorphisms `φ₁, φ₂, φ₃ : K →ₜ+ K`
   with `φ₁ + φ₂ + φ₃ = 0` and range indices `≤ m₁, m₂, m₃`, and every `AEStronglyMeasurable`
   `[0, 1]`-valued function `f : K → ℝ` with `∫ f ≥ δ`, the positivity set
   `{w : K | 0 < haarRealTrilinearAvg φ₁ φ₂ f f f w}` contains a Bohr-`(k, η)` set (both in
   standard and shifted-variable form).
2. **Compact triple-sumset Bohr theorem**: under the additional commutativity hypothesis
   `φ₂ ∘ φ₃ = φ₃ ∘ φ₂` (which together with `φ₁ + φ₂ + φ₃ = 0` implies pairwise commutativity),
   for every measurable `A ⊆ K` with `(addHaarProb K).real A ≥ δ`, the triple sumset
   `φ₁ '' A + φ₂ '' A + φ₃ '' A` contains a Bohr-`(k', η')` set with `(k', η')` depending only
   on `δ, m₁, m₂, m₃`.
3. **Concrete `[Nontrivial]` witnesses on `ZMod 2`** verifying both the positive conclusion and
   sharpness of the zero-sum condition `φ₁ + φ₂ + φ₃ = 0`.

## Main declarations

- `TopologicalAddGroup.exists_containsBohrSetOfRank_roth_integral`,
  `TopologicalAddGroup.exists_containsBohrSetOfRank_roth_integral_shifted`:
  compact Bohr-in-triple-correlation theorem in standard and shifted-variable forms.
- `TopologicalAddGroup.exists_containsBohrSetOfRank_add3_image_of_comm`:
  compact triple-sumset Bohr theorem for commuting finite-index endomorphisms summing to `0`.
- `TopologicalAddGroup.exists_containsBohrSetOfRank_add3_image_zmodTwo`,
  `TopologicalAddGroup.not_containsBohrSet_add3_image_without_sum_zero_zmodTwo`:
  positive and sharpness witnesses on `ZMod 2`.

## References

* John T. Griesmer, Anh N. Le, Thái Hoàng Lê, *Bohr sets in sumsets II: countable abelian
  groups*, arXiv:2207.04150 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter Function
open scoped ComplexConjugate ENNReal Pointwise Topology

namespace TopologicalAddGroup

/-! ### 1. Compact Correlation and Triple-Sumset Bohr Theorems -/

section MainTheorems

private lemma measurable_sub_of_measurableAdd₂ {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [MeasurableSpace K] [BorelSpace K] [MeasurableAdd₂ K] :
    Measurable (fun p : K × K ↦ p.1 - p.2) := by
  rw [show (fun p : K × K ↦ p.1 - p.2) = fun p : K × K ↦ p.1 + (-p.2) from
    funext fun p ↦ sub_eq_add_neg p.1 p.2]
  exact measurable_add.comp (measurable_fst.prodMk (continuous_neg.measurable.comp measurable_snd))

private lemma cube_integral_ge_integral_cube {K : Type*} [MeasurableSpace K] (μ : Measure K)
    [IsProbabilityMeasure μ] {h : K → ℝ} (hh_meas : Measurable h)
    (hh_mem : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x, h x ∂μ) ^ 3 ≤ ∫ x, h x ^ 3 ∂μ := by
  set m := ∫ x, h x ∂μ
  have hm_nn : 0 ≤ m := integral_nonneg fun x ↦ (hh_mem x).1
  have hint : ∀ k : ℕ, Integrable (fun x ↦ h x ^ k) μ := fun k ↦
    (MemLp.of_bound (hh_meas.pow_const k).aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hh_mem x).1 k)]
      exact pow_le_one₀ (hh_mem x).1 (hh_mem x).2)).integrable one_le_two
  have h0 : 0 ≤ ∫ x, (h x - m) ^ 2 * (h x + 2 * m) ∂μ :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _)
      (add_nonneg (hh_mem x).1 (mul_nonneg two_pos.le hm_nn))
  have hexp : (fun x ↦ (h x - m) ^ 2 * (h x + 2 * m)) =
      fun x ↦ (h x ^ 3 - 3 * m ^ 2 * h x) + 2 * m ^ 3 := funext fun x ↦ by ring
  have hmul : Integrable (fun x ↦ 3 * m ^ 2 * h x) μ := by
    simpa only [pow_one] using (hint 1).const_mul (3 * m ^ 2)
  have hsub : Integrable (fun x ↦ h x ^ 3 - 3 * m ^ 2 * h x) μ := (hint 3).sub hmul
  have hid : (∫ x, ((h x ^ 3 - 3 * m ^ 2 * h x) + 2 * m ^ 3) ∂μ) =
      (∫ x, h x ^ 3 ∂μ) - 3 * m ^ 2 * m + 2 * m ^ 3 := by
    rw [integral_add hsub (integrable_const _), integral_sub (hint 3) hmul,
      show (∫ x, 3 * m ^ 2 * h x ∂μ) = 3 * m ^ 2 * ∫ x, h x ∂μ from integral_const_mul _ _]
    simp [Measure.real, m]
  rw [hexp] at h0
  linarith [hid]

/-- Structured Bohr lower bound at `0` for `haarRealTrilinearAvg` under `[MeasurableAdd₂ K]`. -/
lemma trilinear_bohr_lower_bound {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [MeasurableAdd₂ K] (φ₁ φ₂ : K →ₜ+ K) {f : K → ℝ}
    (hf_meas : Measurable f) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {Λ_str Λ_fin : Finset (PontryaginDual (Multiplicative K))} {M_str M_fin : ℕ}
    (hM_str : 0 < M_str) (hM_fin : 0 < M_fin)
    {δ ε : ℝ} (hδ : 0 < δ) (hf_mean : δ ≤ ∫ x, f x ∂(addHaarProb K))
    (hsml_sq : (∫ x, (charCellAvg Λ_fin M_fin hM_fin f x -
      charCellAvg Λ_str M_str hM_str f x) ^ 2 ∂(addHaarProb K)) ≤ ε ^ 2)
    (hε_nn : 0 ≤ ε) {η : ℝ}
    (hB_rad : 4 * (Λ_str.card : ℝ) * (M_str : ℝ) * η + 3 * ε ≤ δ ^ 3 / 2) :
    let _ := Classical.decEq (PontryaginDual (Multiplicative K))
    let B : Set K := bohrSet
      (Λ_str.image (compChar φ₁.toAddMonoidHom φ₁.continuous) ∪
        Λ_str.image (compChar φ₂.toAddMonoidHom φ₂.continuous)) η
    let g := charCellAvg Λ_fin M_fin hM_fin f
    (δ ^ 3 / 2) * (addHaarProb K).real B ≤ haarRealTrilinearAvg φ₁ φ₂ g g g 0 := by
  classical
  let μ := addHaarProb K
  let f_str := charCellAvg Λ_str M_str hM_str f
  let g := charCellAvg Λ_fin M_fin hM_fin f
  let f_sml : K → ℝ := fun x ↦ g x - f_str x
  let Λ₁ := Λ_str.image (compChar φ₁.toAddMonoidHom φ₁.continuous)
  let Λ₂ := Λ_str.image (compChar φ₂.toAddMonoidHom φ₂.continuous)
  let B : Set K := bohrSet (Λ₁ ∪ Λ₂) η
  have hB_meas : MeasurableSet B := (isOpen_bohrSet _ _).measurableSet
  have hf_str_meas : Measurable f_str := measurable_charCellAvg Λ_str M_str hM_str f
  have hg_meas : Measurable g := measurable_charCellAvg Λ_fin M_fin hM_fin f
  have hf_sml_meas : Measurable f_sml := hg_meas.sub hf_str_meas
  have hf_str_mem := charCellAvg_mem_Icc hf_meas hf_mem Λ_str M_str hM_str
  have hg_mem := charCellAvg_mem_Icc hf_meas hf_mem Λ_fin M_fin hM_fin
  have hg_bd : ∀ x, |g x| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (hg_mem x).1]; exact (hg_mem x).2
  have hf_str_bd : ∀ x, |f_str x| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (hf_str_mem x).1]; exact (hf_str_mem x).2
  have hmul_abs1 : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := fun {a b} ha hb ↦ by
    rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
  have hf_int : Integrable f μ :=
    (MemLp.of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_mem x).1]; exact (hf_mem x).2)).integrable one_le_two
  have hf_str_mean : δ ≤ ∫ x, f_str x ∂μ := by
    rw [integral_charCellAvg hf_int]; exact hf_mean
  have hcube : δ ^ 3 ≤ ∫ z, f_str z ^ 3 ∂μ :=
    (pow_le_pow_left₀ hδ.le hf_str_mean 3).trans
      (cube_integral_ge_integral_cube μ hf_str_meas hf_str_mem)
  have hsml_L1 : (∫ x, |f_sml x| ∂μ) ≤ ε := by
    have hf_sml_abs : ∀ x, |f_sml x| ≤ 1 := fun x ↦ abs_le.mpr
      ⟨by linarith [(hg_mem x).1, (hf_str_mem x).2], by linarith [(hg_mem x).2, (hf_str_mem x).1]⟩
    have hint1 : Integrable (fun x ↦ |f_sml x|) μ :=
      (MemLp.of_bound (continuous_abs.measurable.comp hf_sml_meas).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by
          dsimp only [Function.comp_apply]
          rw [Real.norm_eq_abs, abs_abs]; exact hf_sml_abs x)).integrable one_le_two
    have hint2 : Integrable (fun x ↦ f_sml x ^ 2) μ :=
      (MemLp.of_bound (hf_sml_meas.pow_const 2).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf_sml_abs x) 2)).integrable
          one_le_two
    set c := ∫ x, |f_sml x| ∂μ
    have h0 : 0 ≤ ∫ x, (|f_sml x| - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (|f_sml x| - c) ^ 2) =
        fun x ↦ (f_sml x ^ 2 - 2 * c * |f_sml x|) + c ^ 2 := funext fun x ↦ by
      have hsq : |f_sml x| ^ 2 = f_sml x ^ 2 := sq_abs _
      nlinarith
    have hmul : Integrable (fun x ↦ 2 * c * |f_sml x|) μ := by
      simpa only [mul_assoc] using hint1.const_mul (2 * c)
    have h12 : Integrable (fun x ↦ f_sml x ^ 2 - 2 * c * |f_sml x|) μ := hint2.sub hmul
    have hid : (∫ x, ((f_sml x ^ 2 - 2 * c * |f_sml x|) + c ^ 2) ∂μ) =
        (∫ x, f_sml x ^ 2 ∂μ) - 2 * c * c + c ^ 2 := by
      rw [integral_add h12 (integrable_const _), integral_sub hint2 hmul,
        show (∫ x, 2 * c * |f_sml x| ∂μ) = 2 * c * ∫ x, |f_sml x| ∂μ from integral_const_mul _ _]
      simp [Measure.real, c]
    rw [hexp] at h0
    have hsq_le : c ^ 2 ≤ ε ^ 2 := by linarith [hid, hsml_sq]
    have hc_nn : 0 ≤ c := integral_nonneg fun _ ↦ abs_nonneg _
    nlinarith
  let inner : K → ℝ := fun t ↦ ∫ z, g (z + φ₂ t) * g (z - φ₁ t) * g (z + 0) ∂μ
  have hinner_nn : ∀ t, 0 ≤ inner t := fun t ↦
    integral_nonneg fun z ↦ mul_nonneg (mul_nonneg (hg_mem _).1 (hg_mem _).1) (hg_mem _).1
  have hint_fn : ∀ {u₁ u₂ u₃ : K → ℝ}, Measurable u₁ → Measurable u₂ → Measurable u₃ →
      (∀ x, |u₁ x| ≤ 1) → (∀ x, |u₂ x| ≤ 1) → (∀ x, |u₃ x| ≤ 1) →
      Integrable (fun z ↦ u₁ z * u₂ z * u₃ z) μ := fun hu₁ hu₂ hu₃ hb₁ hb₂ hb₃ ↦
    (MemLp.of_bound ((hu₁.mul hu₂).mul hu₃).aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ by
      dsimp only [Pi.mul_apply]
      rw [Real.norm_eq_abs]; exact hmul_abs1 (hmul_abs1 (hb₁ z) (hb₂ z)) (hb₃ z))).integrable
      one_le_two
  have hinner_ge : ∀ t ∈ B, δ ^ 3 / 2 ≤ inner t := fun t ht ↦ by
    have ht1 : -φ₁ t ∈ bohrSet Λ_str η := by
      rw [neg_mem_bohrSet, mem_bohrSet]
      intro γ hγ
      exact (mem_bohrSet.mp ht) _ (Finset.mem_union_left Λ₂ (Finset.mem_image_of_mem _ hγ))
    have ht2 : φ₂ t ∈ bohrSet Λ_str η := by
      rw [mem_bohrSet]
      intro γ hγ
      exact (mem_bohrSet.mp ht) _ (Finset.mem_union_right Λ₁ (Finset.mem_image_of_mem _ hγ))
    have hshift2 := integral_abs_charCellAvg_translate_sub_le hf_meas hf_mem Λ_str hM_str ht2
    have hshift1 : (∫ z, |f_str (z - φ₁ t) - f_str z| ∂μ) ≤
        2 * (Λ_str.card : ℝ) * (M_str : ℝ) * η := by
      simpa only [sub_eq_add_neg] using
        integral_abs_charCellAvg_translate_sub_le hf_meas hf_mem Λ_str hM_str ht1
    let u₁ : K → ℝ := fun z ↦ g (z + φ₂ t); let u₂ : K → ℝ := fun z ↦ g (z - φ₁ t)
    let u₃ : K → ℝ := g
    let v₁ : K → ℝ := fun z ↦ f_str (z + φ₂ t); let v₂ : K → ℝ := fun z ↦ f_str (z - φ₁ t)
    let v₃ : K → ℝ := f_str
    have hu1m : Measurable u₁ :=
      hg_meas.comp (continuous_id.add (continuous_const (y := φ₂ t))).measurable
    have hu2m : Measurable u₂ :=
      hg_meas.comp (continuous_id.sub (continuous_const (y := φ₁ t))).measurable
    have hpt_err : ∀ z, |u₁ z * u₂ z * u₃ z - v₃ z ^ 3| ≤
        |f_sml (z + φ₂ t)| + |f_sml (z - φ₁ t)| + |f_sml z| +
          |f_str (z + φ₂ t) - f_str z| + |f_str (z - φ₁ t) - f_str z| := fun z ↦ by
      have htri1 : |u₁ z * u₂ z * u₃ z - v₁ z * v₂ z * v₃ z| ≤
          |u₁ z - v₁ z| + |u₂ z - v₂ z| + |u₃ z - v₃ z| := by
        have hid : u₁ z * u₂ z * u₃ z - v₁ z * v₂ z * v₃ z =
            (u₁ z - v₁ z) * (u₂ z * u₃ z) + v₁ z * (u₂ z - v₂ z) * u₃ z +
              v₁ z * v₂ z * (u₃ z - v₃ z) := by ring
        rw [hid]
        have h1 : |(u₁ z - v₁ z) * (u₂ z * u₃ z)| ≤ |u₁ z - v₁ z| := by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hmul_abs1 (hg_bd _) (hg_bd _))
        have h2 : |v₁ z * (u₂ z - v₂ z) * u₃ z| ≤ |u₂ z - v₂ z| := by
          rw [show v₁ z * (u₂ z - v₂ z) * u₃ z = (u₂ z - v₂ z) * (v₁ z * u₃ z) by ring, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hmul_abs1 (hf_str_bd _) (hg_bd _))
        have h3 : |v₁ z * v₂ z * (u₃ z - v₃ z)| ≤ |u₃ z - v₃ z| := by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _)
            (hmul_abs1 (hf_str_bd _) (hf_str_bd _))
        linarith [abs_add_le ((u₁ z - v₁ z) * (u₂ z * u₃ z) + v₁ z * (u₂ z - v₂ z) * u₃ z)
          (v₁ z * v₂ z * (u₃ z - v₃ z)),
          abs_add_le ((u₁ z - v₁ z) * (u₂ z * u₃ z)) (v₁ z * (u₂ z - v₂ z) * u₃ z)]
      have htri2 : |v₁ z * v₂ z * v₃ z - v₃ z ^ 3| ≤ |v₁ z - v₃ z| + |v₂ z - v₃ z| := by
        have hid : v₁ z * v₂ z * v₃ z - v₃ z ^ 3 =
            (v₁ z - v₃ z) * (v₂ z * v₃ z) + v₃ z ^ 2 * (v₂ z - v₃ z) := by ring
        rw [hid]
        have h1 : |(v₁ z - v₃ z) * (v₂ z * v₃ z)| ≤ |v₁ z - v₃ z| := by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hmul_abs1 (hf_str_bd _) (hf_str_bd _))
        have h2 : |v₃ z ^ 2 * (v₂ z - v₃ z)| ≤ |v₂ z - v₃ z| := by
          rw [abs_mul, abs_pow]
          exact mul_le_of_le_one_left (abs_nonneg _) (by
            simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf_str_bd z) 2)
        linarith [abs_add_le ((v₁ z - v₃ z) * (v₂ z * v₃ z)) (v₃ z ^ 2 * (v₂ z - v₃ z))]
      have hd1 : u₁ z - v₁ z = f_sml (z + φ₂ t) := by simp [u₁, v₁, f_sml]
      have hd2 : u₂ z - v₂ z = f_sml (z - φ₁ t) := by simp [u₂, v₂, f_sml]
      have hd3 : u₃ z - v₃ z = f_sml z := by simp [u₃, v₃, f_sml]
      linarith [abs_sub_le (u₁ z * u₂ z * u₃ z) (v₁ z * v₂ z * v₃ z) (v₃ z ^ 3)]
    have hcube_int : Integrable (fun z ↦ v₃ z ^ 3) μ :=
      (hint_fn hf_str_meas hf_str_meas hf_str_meas hf_str_bd hf_str_bd hf_str_bd).congr
        (Eventually.of_forall fun z ↦ by dsimp only [v₃]; ring)
    have hdiff_int : Integrable (fun z ↦ u₁ z * u₂ z * u₃ z - v₃ z ^ 3) μ :=
      (hint_fn hu1m hu2m hg_meas (fun _ ↦ hg_bd _) (fun _ ↦ hg_bd _) hg_bd).sub hcube_int
    have hint_err : ∀ {w : K → ℝ}, Measurable w → (∀ z, |w z| ≤ 2) →
        Integrable (fun z ↦ |w z|) μ := fun hw hwb ↦
      (MemLp.of_bound (continuous_abs.measurable.comp hw).aestronglyMeasurable 2
        (Eventually.of_forall fun z ↦ by
          dsimp only [Function.comp_apply]
          rw [Real.norm_eq_abs, abs_abs]; exact hwb z)).integrable one_le_two
    have hf_sml_bd2 : ∀ z, |f_sml z| ≤ 2 := fun z ↦ by
      dsimp only [f_sml]
      rw [sub_eq_add_neg]
      linarith [abs_add_le (g z) (-f_str z), hg_bd z, hf_str_bd z, abs_neg (f_str z)]
    have hf_str_bd2 : ∀ x y : K, |f_str x - f_str y| ≤ 2 := fun x y ↦ by
      rw [sub_eq_add_neg]
      linarith [abs_add_le (f_str x) (-f_str y), hf_str_bd x, hf_str_bd y, abs_neg (f_str y)]
    have hrhs1 : Integrable (fun z ↦ |f_sml (z + φ₂ t)|) μ :=
      hint_err (hf_sml_meas.comp (continuous_id.add (continuous_const (y := φ₂ t))).measurable)
        (fun z ↦ hf_sml_bd2 _)
    have hrhs2 : Integrable (fun z ↦ |f_sml (z - φ₁ t)|) μ :=
      hint_err (hf_sml_meas.comp (continuous_id.sub (continuous_const (y := φ₁ t))).measurable)
        (fun z ↦ hf_sml_bd2 _)
    have hrhs3 : Integrable (fun z ↦ |f_sml z|) μ := hint_err hf_sml_meas hf_sml_bd2
    have hrhs4 : Integrable (fun z ↦ |f_str (z + φ₂ t) - f_str z|) μ :=
      hint_err
        ((hf_str_meas.comp (continuous_id.add (continuous_const (y := φ₂ t))).measurable).sub
          hf_str_meas)
        (fun z ↦ hf_str_bd2 _ _)
    have hrhs5 : Integrable (fun z ↦ |f_str (z - φ₁ t) - f_str z|) μ :=
      hint_err
        ((hf_str_meas.comp (continuous_id.sub (continuous_const (y := φ₁ t))).measurable).sub
          hf_str_meas)
        (fun z ↦ hf_str_bd2 _ _)
    have hdiff_le : |inner t - ∫ z, f_str z ^ 3 ∂μ| ≤
        (∫ z, |f_sml (z + φ₂ t)| ∂μ) + (∫ z, |f_sml (z - φ₁ t)| ∂μ) + (∫ z, |f_sml z| ∂μ) +
          (∫ z, |f_str (z + φ₂ t) - f_str z| ∂μ) + (∫ z, |f_str (z - φ₁ t) - f_str z| ∂μ) := by
      have hid_inner : inner t - ∫ z, f_str z ^ 3 ∂μ =
          ∫ z, (u₁ z * u₂ z * u₃ z - v₃ z ^ 3) ∂μ := by
        have hinner_eq : inner t = ∫ z, u₁ z * u₂ z * u₃ z ∂μ := by
          simp [inner, u₁, u₂, u₃]
        rw [hinner_eq, ← integral_sub
          (hint_fn hu1m hu2m hg_meas (fun _ ↦ hg_bd _) (fun _ ↦ hg_bd _) hg_bd) hcube_int]
      rw [hid_inner]
      refine (abs_integral_le_integral_abs).trans ?_
      have h12 : Integrable (fun z ↦ |f_sml (z + φ₂ t)| + |f_sml (z - φ₁ t)|) μ :=
        hrhs1.add hrhs2
      have h123 : Integrable (fun z ↦ |f_sml (z + φ₂ t)| + |f_sml (z - φ₁ t)| + |f_sml z|) μ :=
        h12.add hrhs3
      have h1234 : Integrable (fun z ↦ |f_sml (z + φ₂ t)| + |f_sml (z - φ₁ t)| + |f_sml z| +
          |f_str (z + φ₂ t) - f_str z|) μ := h123.add hrhs4
      have h12345 : Integrable (fun z ↦ |f_sml (z + φ₂ t)| + |f_sml (z - φ₁ t)| + |f_sml z| +
          |f_str (z + φ₂ t) - f_str z| + |f_str (z - φ₁ t) - f_str z|) μ := h1234.add hrhs5
      have hmono := integral_mono hdiff_int.abs h12345 hpt_err
      rw [integral_add h1234 hrhs5, integral_add h123 hrhs4, integral_add h12 hrhs3,
        integral_add hrhs1 hrhs2] at hmono
      exact hmono
    rw [integral_addHaarProb_add_right (φ₂ t) (fun z ↦ |f_sml z|),
      integral_addHaarProb_sub_right (φ₁ t) (fun z ↦ |f_sml z|)] at hdiff_le
    linarith [(abs_le.mp hdiff_le).1, hcube, hsml_L1, hshift1, hshift2, hB_rad]
  have hinner_meas : Measurable inner := by
    have hpair : Measurable (fun p : K × K ↦ g (p.2 + φ₂ p.1) * g (p.2 - φ₁ p.1) * g (p.2 + 0)) :=
      ((hg_meas.comp (measurable_snd.add (φ₂.continuous.measurable.comp measurable_fst))).mul
        (hg_meas.comp (measurable_sub_of_measurableAdd₂.comp
          (measurable_snd.prodMk (φ₁.continuous.measurable.comp measurable_fst))))).mul
        (hg_meas.comp ((continuous_id.add (continuous_const (y := (0 : K)))).measurable.comp
          measurable_snd))
    exact hpair.stronglyMeasurable.integral_prod_right.measurable
  have hinner_int : Integrable inner μ :=
    (MemLp.of_bound hinner_meas.aestronglyMeasurable 1 (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hinner_nn t)]
      have ht_int := hint_fn
        (hg_meas.comp (continuous_id.add (continuous_const (y := φ₂ t))).measurable)
        (hg_meas.comp (continuous_id.sub (continuous_const (y := φ₁ t))).measurable)
        (hg_meas.comp (continuous_id.add (continuous_const (y := (0 : K)))).measurable)
        (fun _ ↦ hg_bd _) (fun _ ↦ hg_bd _) (fun _ ↦ hg_bd _)
      exact (integral_mono ht_int (integrable_const (1 : ℝ)) fun z ↦
        (le_abs_self _).trans (hmul_abs1 (hmul_abs1 (hg_bd _) (hg_bd _)) (hg_bd _))).trans_eq
        (by simp [Measure.real]))).integrable one_le_two
  calc (δ ^ 3 / 2) * μ.real B
      = ∫ _t in B, (δ ^ 3 / 2) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ t in B, inner t ∂μ :=
        setIntegral_mono_on integrableOn_const hinner_int.integrableOn hB_meas hinner_ge
    _ ≤ ∫ t, inner t ∂μ := setIntegral_le_integral hinner_int (Eventually.of_forall hinner_nn)
    _ = haarRealTrilinearAvg φ₁ φ₂ g g g 0 := (haarRealTrilinearAvg_def φ₁ φ₂ g g g 0).symm

private lemma roth_integral_zero_pos_of_measurableAdd₂ {δ : ℝ} (hδ : 0 < δ)
    {m₁ m₂ m₃ : ℕ} (hm₁_pos : 0 < m₁) (hm₂_pos : 0 < m₂) (hm₃_pos : 0 < m₃) :
    ∃ (c : ℝ), 0 < c ∧
      ∀ {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
        [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [MeasurableAdd₂ K]
        (φ₁ φ₂ φ₃ : K →ₜ+ K) [φ₁.toAddMonoidHom.range.FiniteIndex]
        [φ₂.toAddMonoidHom.range.FiniteIndex] [φ₃.toAddMonoidHom.range.FiniteIndex],
        φ₁.toAddMonoidHom.range.index ≤ m₁ →
        φ₂.toAddMonoidHom.range.index ≤ m₂ →
        φ₃.toAddMonoidHom.range.index ≤ m₃ →
        (∀ x : K, φ₁ x + φ₂ x + φ₃ x = 0) →
        ∀ {f : K → ℝ}, Measurable f → (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
          δ ≤ (∫ x, f x ∂(addHaarProb K)) →
          c ≤ haarRealTrilinearAvg φ₁ φ₂ f f f 0 := by
  let ε : ℝ := δ ^ 3 / 12
  have hε_pos : 0 < ε := by positivity
  let η_tiny : ℕ → ℕ → ℝ := fun k M ↦
    min (1 / 4) (δ ^ 3 / (100 * ((k : ℝ) + 1) * ((M : ℝ) + 1)))
  have hη_pos : ∀ k M, 0 < η_tiny k M := fun k M ↦ lt_min (by norm_num) (by positivity)
  have hη_anti : ∀ k₁ k₂ M₁ M₂, k₁ ≤ k₂ → M₁ ≤ M₂ → η_tiny k₂ M₂ ≤ η_tiny k₁ M₁ :=
    fun k₁ k₂ M₁ M₂ hk hM ↦ min_le_min le_rfl
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))
  let α : ℕ → ℕ → ℝ := fun k M ↦ 1 / (bohrCoverBound (2 * k) (η_tiny k M) : ℝ)
  have hcov_pos : ∀ k M, 0 < bohrCoverBound (2 * k) (η_tiny k M) := fun k M ↦
    Nat.pow_pos (Nat.succ_pos _)
  have hα_pos : ∀ k M, 0 < α k M := fun k M ↦ one_div_pos.mpr (Nat.cast_pos.mpr (hcov_pos k M))
  have hα_anti : ∀ k₁ k₂ M₁ M₂, k₁ ≤ k₂ → M₁ ≤ M₂ → α k₂ M₂ ≤ α k₁ M₁ := fun k₁ k₂ M₁ M₂ hk hM ↦ by
    refine one_div_le_one_div_of_le (Nat.cast_pos.mpr (hcov_pos k₁ M₁)) ?_
    have hcov_mono : bohrCoverBound (2 * k₁) (η_tiny k₁ M₁) ≤
        bohrCoverBound (2 * k₂) (η_tiny k₂ M₂) := by
      change (2 * ⌊2 / η_tiny k₁ M₁⌋₊ + 3) ^ (2 * (2 * k₁)) ≤
        (2 * ⌊2 / η_tiny k₂ M₂⌋₊ + 3) ^ (2 * (2 * k₂))
      have hfloor := Nat.floor_mono
        (div_le_div_of_nonneg_left zero_le_two (hη_pos k₂ M₂) (hη_anti _ _ _ _ hk hM))
      exact (Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    exact_mod_cast hcov_mono
  let M_prod : ℝ := (m₁ : ℝ) * (m₂ : ℝ) * (m₃ : ℝ)
  have hM_prod_pos : 0 < M_prod := by positivity
  let F : ℕ → ℕ → ℝ := fun k M ↦ (δ ^ 3 / 16) * α k M / M_prod
  have hF_pos : ∀ k M, 0 < F k M := fun k M ↦
    div_pos (mul_pos (by positivity) (hα_pos k M)) hM_prod_pos
  have hF_anti : ∀ k₁ k₂ M₁ M₂, k₁ ≤ k₂ → M₁ ≤ M₂ → F k₂ M₂ ≤ F k₁ M₁ := fun k₁ k₂ M₁ M₂ hk hM ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hα_anti _ _ _ _ hk hM) (by positivity))
      hM_prod_pos.le
  obtain ⟨K_max, M_max, hM_max_pos, hreg⟩ := exists_bohr_regularity_decomp hε_pos F hF_pos hF_anti
  refine ⟨(δ ^ 3 / 4) * α K_max M_max, mul_pos (by positivity) (hα_pos _ _), ?_⟩
  intro K _ _ _ _ _ _ _ φ₁ φ₂ φ₃ _ _ _ hm₁ hm₂ hm₃ hsum f hf_meas hf_mem hf_mean
  classical
  obtain ⟨Λ_str, Λ_fin, M_str, M_fin, hM_str, hM_fin, hsub, hdvd, hK_le, hM_le, hsml_sq, hunf⟩ :=
    hreg hf_meas hf_mem
  let μ := addHaarProb K
  let g := charCellAvg Λ_fin M_fin hM_fin f
  let f_unf : K → ℝ := fun x ↦ f x - g x
  have hg_meas := measurable_charCellAvg Λ_fin M_fin hM_fin f
  have hf_unf_meas := hf_meas.sub hg_meas
  have hg_mem := charCellAvg_mem_Icc hf_meas hf_mem Λ_fin M_fin hM_fin
  have hf_bd : ∀ x, ‖(f x : ℂ)‖ ≤ 1 := fun x ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf_mem x).1]; exact (hf_mem x).2
  have hg_bd : ∀ x, ‖(g x : ℂ)‖ ≤ 1 := fun x ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg_mem x).1]; exact (hg_mem x).2
  have hunf_bd : ∀ x, ‖(f_unf x : ℂ)‖ ≤ 1 := fun x ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr
      ⟨by linarith [(hf_mem x).1, (hg_mem x).2], by linarith [(hf_mem x).2, (hg_mem x).1]⟩
  have hL2_le_one : ∀ {u : K → ℝ}, Measurable u → (∀ x, ‖(u x : ℂ)‖ ≤ 1) →
      Real.sqrt (∫ x, ‖(u x : ℂ)‖ ^ 2 ∂μ) ≤ 1 := fun {u} hu_m hu_bd ↦ by
    rw [← Real.sqrt_one]
    have hnm : Measurable (fun x : K ↦ ‖(u x : ℂ)‖ ^ 2) :=
      ((continuous_norm.measurable.comp (Complex.continuous_ofReal.measurable.comp hu_m)).pow_const
        2)
    have hint_sq : Integrable (fun x ↦ ‖(u x : ℂ)‖ ^ 2) μ :=
      (MemLp.of_bound hnm.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        simpa using pow_le_pow_left₀ (norm_nonneg _) (hu_bd x) 2)).integrable one_le_two
    exact Real.sqrt_le_sqrt <| (integral_mono_ae hint_sq (integrable_const (1 : ℝ))
      (Eventually.of_forall fun x ↦ by
        simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hu_bd x) 2)).trans_eq
      (by simp [Measure.real])
  have hsqrt_le : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → (a : ℝ) * b ≤ M_prod →
      Real.sqrt ((a : ℝ) * b) ≤ M_prod := fun {a b} ha hb hab ↦ by
    have h1 : (1 : ℝ) ≤ (a : ℝ) * b := by
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have : (1 : ℝ) ≤ b := by exact_mod_cast hb
      nlinarith
    exact ((Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩).trans hab
  have hm12 : (m₁ : ℝ) * m₂ ≤ M_prod := by
    have : (1 : ℝ) ≤ m₃ := by exact_mod_cast hm₃_pos
    nlinarith [show (0 : ℝ) ≤ (m₁ : ℝ) * m₂ by positivity]
  have hm23 : (m₂ : ℝ) * m₃ ≤ M_prod := by
    have : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁_pos
    nlinarith [show (0 : ℝ) ≤ (m₂ : ℝ) * m₃ by positivity]
  have hm13 : (m₁ : ℝ) * m₃ ≤ M_prod := by
    have : (1 : ℝ) ≤ m₂ := by exact_mod_cast hm₂_pos
    nlinarith [show (0 : ℝ) ≤ (m₁ : ℝ) * m₃ by positivity]
  have hfC_meas : Measurable (fun x ↦ (f x : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hf_meas
  have hgC_meas : Measurable (fun x ↦ (g x : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hg_meas
  have hunfC_meas : Measurable (fun x ↦ (f_unf x : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hf_unf_meas
  have htri1 : |haarRealTrilinearAvg φ₁ φ₂ f f f_unf 0| ≤ (δ ^ 3 / 16) * α Λ_str.card M_str := by
    have hbd := norm_haarTrilinearAvg_le_third φ₁ φ₂ hm₁ hm₂ hfC_meas hfC_meas hunfC_meas
      ⟨1, hf_bd⟩ ⟨1, hf_bd⟩ ⟨1, hunf_bd⟩ (hF_pos _ _).le hunf 0
    rw [← ofReal_haarRealTrilinearAvg, Complex.norm_real, Real.norm_eq_abs] at hbd
    have hL2f := hL2_le_one hf_meas hf_bd
    have hs12 := hsqrt_le hm₁_pos hm₂_pos hm12
    have hFp := (hF_pos Λ_str.card M_str).le
    calc |haarRealTrilinearAvg φ₁ φ₂ f f f_unf 0|
        ≤ Real.sqrt ((m₁ : ℝ) * m₂) * F Λ_str.card M_str *
            Real.sqrt (∫ x, ‖(f x : ℂ)‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖(f x : ℂ)‖ ^ 2 ∂μ) := hbd
      _ ≤ M_prod * F Λ_str.card M_str * 1 * 1 := by gcongr
      _ = (δ ^ 3 / 16) * α Λ_str.card M_str := by simp only [F]; field_simp [hM_prod_pos.ne']
  have htri2 : |haarRealTrilinearAvg φ₁ φ₂ f f_unf g 0| ≤ (δ ^ 3 / 16) * α Λ_str.card M_str := by
    have hbd := norm_haarTrilinearAvg_le_second hsum hm₁ hm₃ hfC_meas hunfC_meas hgC_meas
      ⟨1, hf_bd⟩ ⟨1, hunf_bd⟩ ⟨1, hg_bd⟩ (hF_pos _ _).le hunf 0
    rw [← ofReal_haarRealTrilinearAvg, Complex.norm_real, Real.norm_eq_abs] at hbd
    have hL2f := hL2_le_one hf_meas hf_bd; have hL2g := hL2_le_one hg_meas hg_bd
    have hs13 := hsqrt_le hm₁_pos hm₃_pos hm13
    have hFp := (hF_pos Λ_str.card M_str).le
    calc |haarRealTrilinearAvg φ₁ φ₂ f f_unf g 0|
        ≤ Real.sqrt ((m₁ : ℝ) * m₃) * F Λ_str.card M_str *
            Real.sqrt (∫ x, ‖(f x : ℂ)‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖(g x : ℂ)‖ ^ 2 ∂μ) := hbd
      _ ≤ M_prod * F Λ_str.card M_str * 1 * 1 := by gcongr
      _ = (δ ^ 3 / 16) * α Λ_str.card M_str := by simp only [F]; field_simp [hM_prod_pos.ne']
  have htri3 : |haarRealTrilinearAvg φ₁ φ₂ f_unf g g 0| ≤ (δ ^ 3 / 16) * α Λ_str.card M_str := by
    have hbd := norm_haarTrilinearAvg_le_first hsum hm₂ hm₃ hunfC_meas hgC_meas hgC_meas
      ⟨1, hunf_bd⟩ ⟨1, hg_bd⟩ ⟨1, hg_bd⟩ (hF_pos _ _).le hunf 0
    rw [← ofReal_haarRealTrilinearAvg, Complex.norm_real, Real.norm_eq_abs] at hbd
    have hL2g := hL2_le_one hg_meas hg_bd
    have hs23 := hsqrt_le hm₂_pos hm₃_pos hm23
    have hFp := (hF_pos Λ_str.card M_str).le
    calc |haarRealTrilinearAvg φ₁ φ₂ f_unf g g 0|
        ≤ Real.sqrt ((m₂ : ℝ) * m₃) * F Λ_str.card M_str *
            Real.sqrt (∫ x, ‖(g x : ℂ)‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖(g x : ℂ)‖ ^ 2 ∂μ) := hbd
      _ ≤ M_prod * F Λ_str.card M_str * 1 * 1 := by gcongr
      _ = (δ ^ 3 / 16) * α Λ_str.card M_str := by simp only [F]; field_simp [hM_prod_pos.ne']
  have htelesc : haarRealTrilinearAvg φ₁ φ₂ f f f 0 - haarRealTrilinearAvg φ₁ φ₂ g g g 0 =
      haarRealTrilinearAvg φ₁ φ₂ f f f_unf 0 + haarRealTrilinearAvg φ₁ φ₂ f f_unf g 0 +
        haarRealTrilinearAvg φ₁ φ₂ f_unf g g 0 := by
    have hmul_abs1 : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := fun {a b} ha hb ↦ by
      rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
    have hprod_int : ∀ {u₁ u₂ u₃ : K → ℝ}, Measurable u₁ → Measurable u₂ → Measurable u₃ →
        (∀ x, |u₁ x| ≤ 1) → (∀ x, |u₂ x| ≤ 1) → (∀ x, |u₃ x| ≤ 1) →
        Integrable (fun p : K × K ↦ u₁ (p.2 + φ₂ p.1) * u₂ (p.2 - φ₁ p.1) * u₃ (p.2 + 0))
          (μ.prod μ) := fun hu₁ hu₂ hu₃ hb₁ hb₂ hb₃ ↦
      (MemLp.of_bound (((hu₁.comp (measurable_snd.add (φ₂.continuous.measurable.comp
        measurable_fst))).mul (hu₂.comp (measurable_sub_of_measurableAdd₂.comp
          (measurable_snd.prodMk (φ₁.continuous.measurable.comp measurable_fst))))).mul
          (hu₃.comp ((continuous_id.add (continuous_const (y := (0 : K)))).measurable.comp
            measurable_snd))).aestronglyMeasurable 1
        (Eventually.of_forall fun p ↦ by
          dsimp only [Pi.mul_apply, Function.comp_apply, id_eq]
          rw [Real.norm_eq_abs]
          exact hmul_abs1 (hmul_abs1 (hb₁ _) (hb₂ _)) (hb₃ _))).integrable one_le_two
    have hslice_int : ∀ {u₁ u₂ u₃ : K → ℝ}, Measurable u₁ → Measurable u₂ → Measurable u₃ →
        (∀ x, |u₁ x| ≤ 1) → (∀ x, |u₂ x| ≤ 1) → (∀ x, |u₃ x| ≤ 1) →
        ∀ t : K, Integrable (fun z ↦ u₁ (z + φ₂ t) * u₂ (z - φ₁ t) * u₃ (z + 0)) μ :=
      fun hu₁ hu₂ hu₃ hb₁ hb₂ hb₃ t ↦
        (MemLp.of_bound
          (((hu₁.comp (continuous_id.add (continuous_const (y := φ₂ t))).measurable).mul
            (hu₂.comp (continuous_id.sub (continuous_const (y := φ₁ t))).measurable)).mul
            (hu₃.comp (continuous_id.add
              (continuous_const (y := (0 : K)))).measurable)).aestronglyMeasurable 1
          (Eventually.of_forall fun z ↦ by
            dsimp only [Pi.mul_apply, Function.comp_apply, id_eq]
            rw [Real.norm_eq_abs]
            exact hmul_abs1 (hmul_abs1 (hb₁ _) (hb₂ _)) (hb₃ _))).integrable one_le_two
    have hf_abs : ∀ x, |f x| ≤ 1 := fun x ↦ by rw [abs_of_nonneg (hf_mem x).1]; exact (hf_mem x).2
    have hg_abs : ∀ x, |g x| ≤ 1 := fun x ↦ by rw [abs_of_nonneg (hg_mem x).1]; exact (hg_mem x).2
    have hsub3 : haarRealTrilinearAvg φ₁ φ₂ f f f 0 - haarRealTrilinearAvg φ₁ φ₂ f f g 0 =
        haarRealTrilinearAvg φ₁ φ₂ f f f_unf 0 := by
      rw [haarRealTrilinearAvg_def, haarRealTrilinearAvg_def, haarRealTrilinearAvg_def,
        ← integral_sub (hprod_int hf_meas hf_meas hf_meas hf_abs hf_abs hf_abs).integral_prod_left
          (hprod_int hf_meas hf_meas hg_meas hf_abs hf_abs hg_abs).integral_prod_left]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
      rw [← integral_sub (hslice_int hf_meas hf_meas hf_meas hf_abs hf_abs hf_abs t)
        (hslice_int hf_meas hf_meas hg_meas hf_abs hf_abs hg_abs t)]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only [f_unf]; ring
    have hsub2 : haarRealTrilinearAvg φ₁ φ₂ f f g 0 - haarRealTrilinearAvg φ₁ φ₂ f g g 0 =
        haarRealTrilinearAvg φ₁ φ₂ f f_unf g 0 := by
      rw [haarRealTrilinearAvg_def, haarRealTrilinearAvg_def, haarRealTrilinearAvg_def,
        ← integral_sub (hprod_int hf_meas hf_meas hg_meas hf_abs hf_abs hg_abs).integral_prod_left
          (hprod_int hf_meas hg_meas hg_meas hf_abs hg_abs hg_abs).integral_prod_left]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
      rw [← integral_sub (hslice_int hf_meas hf_meas hg_meas hf_abs hf_abs hg_abs t)
        (hslice_int hf_meas hg_meas hg_meas hf_abs hg_abs hg_abs t)]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only [f_unf]; ring
    have hsub1 : haarRealTrilinearAvg φ₁ φ₂ f g g 0 - haarRealTrilinearAvg φ₁ φ₂ g g g 0 =
        haarRealTrilinearAvg φ₁ φ₂ f_unf g g 0 := by
      rw [haarRealTrilinearAvg_def, haarRealTrilinearAvg_def, haarRealTrilinearAvg_def,
        ← integral_sub (hprod_int hf_meas hg_meas hg_meas hf_abs hg_abs hg_abs).integral_prod_left
          (hprod_int hg_meas hg_meas hg_meas hg_abs hg_abs hg_abs).integral_prod_left]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
      rw [← integral_sub (hslice_int hf_meas hg_meas hg_meas hf_abs hg_abs hg_abs t)
        (hslice_int hg_meas hg_meas hg_meas hg_abs hg_abs hg_abs t)]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only [f_unf]; ring
    linarith
  have hB_rad :
      4 * (Λ_str.card : ℝ) * (M_str : ℝ) * η_tiny Λ_str.card M_str + 3 * ε ≤ δ ^ 3 / 2 := by
    have h1 : η_tiny Λ_str.card M_str ≤
        δ ^ 3 / (100 * ((Λ_str.card : ℝ) + 1) * ((M_str : ℝ) + 1)) := min_le_right _ _
    have hden_pos : 0 < ((Λ_str.card : ℝ) + 1) * ((M_str : ℝ) + 1) := by positivity
    have h2 : 4 * (Λ_str.card : ℝ) * (M_str : ℝ) * η_tiny Λ_str.card M_str ≤ 4 * δ ^ 3 / 100 := by
      calc 4 * (Λ_str.card : ℝ) * (M_str : ℝ) * η_tiny Λ_str.card M_str
          ≤ 4 * ((Λ_str.card : ℝ) + 1) * ((M_str : ℝ) + 1) *
              (δ ^ 3 / (100 * ((Λ_str.card : ℝ) + 1) * ((M_str : ℝ) + 1))) := by
            gcongr <;> linarith
        _ = 4 * δ ^ 3 / 100 := by field_simp [hden_pos.ne']
    have h3 : 3 * ε = δ ^ 3 / 4 := by simp only [ε]; ring
    linarith [show (0 : ℝ) ≤ δ ^ 3 from by positivity]
  have hlow_g := trilinear_bohr_lower_bound φ₁ φ₂ hf_meas hf_mem hM_str hM_fin hδ hf_mean hsml_sq
    hε_pos.le hB_rad
  dsimp only at hlow_g
  let Λ_pull := Λ_str.image (compChar φ₁.toAddMonoidHom φ₁.continuous) ∪
    Λ_str.image (compChar φ₂.toAddMonoidHom φ₂.continuous)
  have hΛ_pull_card : Λ_pull.card ≤ 2 * Λ_str.card :=
    (Finset.card_union_le _ _).trans (by
      have h1 : (Λ_str.image (compChar φ₁.toAddMonoidHom φ₁.continuous)).card ≤ Λ_str.card :=
        Finset.card_image_le
      have h2 : (Λ_str.image (compChar φ₂.toAddMonoidHom φ₂.continuous)).card ≤ Λ_str.card :=
        Finset.card_image_le
      omega)
  obtain ⟨Fcov, hFcov_card, hFcov_union⟩ :=
    exists_finset_translates_cover_bohrSet Λ_pull hΛ_pull_card (hη_pos Λ_str.card M_str)
  have hB_cov : (1 : ℝ) ≤ (Fcov.card : ℝ) * μ.real (bohrSet Λ_pull (η_tiny Λ_str.card M_str)) := by
    have hle : μ Set.univ ≤ (Fcov.card : ℝ≥0∞) * μ (bohrSet Λ_pull (η_tiny Λ_str.card M_str)) := by
      calc μ Set.univ
          = μ (⋃ t ∈ Fcov, (fun x : K ↦ t + x) '' bohrSet Λ_pull (η_tiny Λ_str.card M_str)) := by
            rw [hFcov_union]
        _ ≤ ∑ t ∈ Fcov, μ ((fun x : K ↦ t + x) '' bohrSet Λ_pull (η_tiny Λ_str.card M_str)) :=
            measure_biUnion_finset_le Fcov _
        _ = (Fcov.card : ℝ≥0∞) * μ (bohrSet Λ_pull (η_tiny Λ_str.card M_str)) := by
            rw [Finset.sum_congr rfl fun t _ ↦ by
              rw [show ((fun x : K ↦ t + x) '' bohrSet Λ_pull (η_tiny Λ_str.card M_str)) =
                  ((-t) + ·) ⁻¹' bohrSet Λ_pull (η_tiny Λ_str.card M_str) by
                ext y; simp only [Set.mem_image, Set.mem_preimage]; constructor
                · rintro ⟨x, hx, rfl⟩; simpa using hx
                · intro hy; exact ⟨-t + y, hy, by abel⟩,
                measure_preimage_add], Finset.sum_const, nsmul_eq_mul]
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (measure_ne_top μ _)) hle
    simpa [Measure.real] using hto
  have hFcov_pos : 0 < (Fcov.card : ℝ) := by
    by_contra hle; push Not at hle
    have : (Fcov.card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [this, zero_mul] at hB_cov; linarith
  have hB_meas_ge : α Λ_str.card M_str ≤ μ.real (bohrSet Λ_pull (η_tiny Λ_str.card M_str)) := by
    have h1 : 1 / (Fcov.card : ℝ) ≤ μ.real (bohrSet Λ_pull (η_tiny Λ_str.card M_str)) :=
      (div_le_iff₀' hFcov_pos).mpr hB_cov
    have h2 : α Λ_str.card M_str ≤ 1 / (Fcov.card : ℝ) := by
      refine one_div_le_one_div_of_le hFcov_pos ?_
      exact_mod_cast hFcov_card
    exact h2.trans h1
  have hg_ge : (δ ^ 3 / 2) * α Λ_str.card M_str ≤ haarRealTrilinearAvg φ₁ φ₂ g g g 0 :=
    (mul_le_mul_of_nonneg_left hB_meas_ge (by positivity)).trans hlow_g
  have hα_mono : α K_max M_max ≤ α Λ_str.card M_str := hα_anti _ _ _ _ hK_le hM_le
  have hf_ge : (δ ^ 3 / 4) * α Λ_str.card M_str ≤ haarRealTrilinearAvg φ₁ φ₂ f f f 0 := by
    have hprod_nonneg : 0 ≤ (δ ^ 3 / 16) * α Λ_str.card M_str := by positivity
    linarith [(abs_le.mp htri1).1, (abs_le.mp htri2).1, (abs_le.mp htri3).1]
  exact (mul_le_mul_of_nonneg_left hα_mono (by positivity)).trans hf_ge

/-- **Compact Bohr-in-triple-correlation theorem (Le–Lê)**: for every `δ > 0` and positive bounds
`m₁, m₂, m₃ : ℕ`, there exist `k : ℕ` and `η > 0` (depending only on `δ, m₁, m₂, m₃`) such that
for every compact Hausdorff Borel additive abelian group `K`, every triple of continuous
endomorphisms `φ₁, φ₂, φ₃ : K →ₜ+ K` with `φ₁ + φ₂ + φ₃ = 0` and range indices `≤ m₁, m₂, m₃`,
and every `AEStronglyMeasurable` `[0, 1]`-valued `f : K → ℝ` with `δ ≤ ∫ f`, the positivity set
`{w : K | 0 < haarRealTrilinearAvg φ₁ φ₂ f f f w}` contains a Bohr-`(k, η)` set. -/
theorem exists_containsBohrSetOfRank_roth_integral {δ : ℝ} (hδ : 0 < δ)
    {m₁ m₂ m₃ : ℕ} (hm₁_pos : 0 < m₁) (hm₂_pos : 0 < m₂) (hm₃_pos : 0 < m₃) :
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
        [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
        (φ₁ φ₂ φ₃ : K →ₜ+ K) [φ₁.toAddMonoidHom.range.FiniteIndex]
        [φ₂.toAddMonoidHom.range.FiniteIndex] [φ₃.toAddMonoidHom.range.FiniteIndex],
        φ₁.toAddMonoidHom.range.index ≤ m₁ →
        φ₂.toAddMonoidHom.range.index ≤ m₂ →
        φ₃.toAddMonoidHom.range.index ≤ m₃ →
        (∀ x : K, φ₁ x + φ₂ x + φ₃ x = 0) →
        ∀ {f : K → ℝ}, AEStronglyMeasurable f (addHaarProb K) →
          (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
          δ ≤ (∫ x, f x ∂(addHaarProb K)) →
          ContainsBohrSetOfRank k η {w : K | 0 < haarRealTrilinearAvg φ₁ φ₂ f f f w} := by
  obtain ⟨c, hc_pos, hc_bound⟩ :=
    roth_integral_zero_pos_of_measurableAdd₂ hδ hm₁_pos hm₂_pos hm₃_pos
  let R : ℝ := Real.sqrt ((m₁ : ℝ) * m₂)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hm₁_pos)
    (Nat.cast_pos.mpr hm₂_pos))
  refine ⟨⌊1 / (c / (4 * R)) ^ 2⌋₊, c / (2 * R), div_pos hc_pos (mul_pos two_pos hR_pos), ?_⟩
  intro K _ _ _ _ _ _ _ φ₁ φ₂ φ₃ _ _ _ hm₁ hm₂ hm₃ hsum f hf_meas hf_mem hf_mean
  let φvec : Fin 3 → (K →ₜ+ K) := ![φ₁, φ₂, φ₃]
  let fvec : Fin 1 → K → ℝ := ![f]
  obtain ⟨Λ₀, π, φbar, fbar, _, _, hmeasAdd, hπ_surj, hcomp, hfinIdx, _, hrel, hfbar_meas,
      hfbar_mem, hfbar_ae⟩ :=
    exists_secondCountable_quotient_of_memLp φvec fvec
      (fun i ↦ by fin_cases i; exact hf_meas)
      (fun i ↦ by fin_cases i; exact Eventually.of_forall hf_mem)
  let K₀ := DiscreteDual Λ₀
  let φbar₁ := φbar 0; let φbar₂ := φbar 1; let φbar₃ := φbar 2; let f₀ := fbar 0
  have h1_idx := hfinIdx 0 (by simpa [φvec] using ‹φ₁.toAddMonoidHom.range.FiniteIndex›)
  have h2_idx := hfinIdx 1 (by simpa [φvec] using ‹φ₂.toAddMonoidHom.range.FiniteIndex›)
  have h3_idx := hfinIdx 2 (by simpa [φvec] using ‹φ₃.toAddMonoidHom.range.FiniteIndex›)
  have _ := h1_idx.1; have _ := h2_idx.1; have _ := h3_idx.1
  have hsum₀ : ∀ y : K₀, φbar₁ y + φbar₂ y + φbar₃ y = 0 := fun y ↦ by
    have h := hrel ![1, 1, 1] (fun x ↦ by simp [φvec, Fin.sum_univ_three, hsum x]) y
    simpa [Fin.sum_univ_three, φbar₁, φbar₂, φbar₃] using h
  have hmp : MeasurePreserving π (addHaarProb K) (addHaarProb K₀) :=
    ⟨π.continuous.measurable, map_addHaarProb_eq π hπ_surj⟩
  have hf₀_mean : δ ≤ ∫ y, f₀ y ∂(addHaarProb K₀) := by
    have h1 : (∫ x, f₀ (π x) ∂(addHaarProb K)) = ∫ x, f x ∂(addHaarProb K) :=
      integral_congr_ae (hfbar_ae 0)
    have h2 : (∫ y, f₀ y ∂(addHaarProb K₀)) = ∫ x, f₀ (π x) ∂(addHaarProb K) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact (hfbar_meas 0).aestronglyMeasurable)]
    rw [h2, h1]; exact hf_mean
  have hc0 := hc_bound φbar₁ φbar₂ φbar₃ (h1_idx.2.trans hm₁) (h2_idx.2.trans hm₂)
    (h3_idx.2.trans hm₃) hsum₀ (hfbar_meas 0) (hfbar_mem 0) hf₀_mean
  have hbohr₀ := containsBohrSetOfRank_roth_integral_of_zero_pos φbar₁ φbar₂
    (h1_idx.2.trans hm₁) (h2_idx.2.trans hm₂) (hfbar_meas 0) (hfbar_mem 0) hc_pos hc0
  have hpre := hbohr₀.preimage π.toAddMonoidHom π.continuous
  refine hpre.mono le_rfl (div_pos hc_pos (mul_pos two_pos hR_pos)) le_rfl fun w hw ↦ ?_
  rw [Set.mem_preimage, Set.mem_ofPred] at hw
  rw [Set.mem_ofPred]
  have htransport : haarRealTrilinearAvg φ₁ φ₂ f f f w =
      haarRealTrilinearAvg φbar₁ φbar₂ f₀ f₀ f₀ (π w) := by
    have hcomp1 : ∀ x : K, φbar₁ (π x) = π (φ₁ x) := fun x ↦ DFunLike.congr_fun (hcomp 0) x
    have hcomp2 : ∀ x : K, φbar₂ (π x) = π (φ₂ x) := fun x ↦ DFunLike.congr_fun (hcomp 1) x
    have hfa : (fun x ↦ f₀ (π x)) =ᵐ[addHaarProb K] f := hfbar_ae 0
    have hf₀_meas : Measurable f₀ := hfbar_meas 0
    have hinner_eq : ∀ t : K,
        (∫ z, f (z + φ₂ t) * f (z - φ₁ t) * f (z + w) ∂(addHaarProb K)) =
        ∫ z₀, f₀ (z₀ + φbar₂ (π t)) * f₀ (z₀ - φbar₁ (π t)) * f₀ (z₀ + π w)
          ∂(addHaarProb K₀) := fun t ↦ by
      have hae1 : (fun z ↦ f (z + φ₂ t)) =ᵐ[addHaarProb K] fun z ↦ f₀ (π z + φbar₂ (π t)) := by
        have h :=
          (measurePreserving_add_right (addHaarProb K) (φ₂ t)).quasiMeasurePreserving.ae_eq_comp
            hfa.symm
        filter_upwards [h] with z hz
        simpa [map_add, hcomp2] using hz
      have hae2 : (fun z ↦ f (z - φ₁ t)) =ᵐ[addHaarProb K] fun z ↦ f₀ (π z - φbar₁ (π t)) := by
        have h :=
          (measurePreserving_sub_right (addHaarProb K) (φ₁ t)).quasiMeasurePreserving.ae_eq_comp
            hfa.symm
        filter_upwards [h] with z hz
        simpa [map_sub, hcomp1] using hz
      have hae3 : (fun z ↦ f (z + w)) =ᵐ[addHaarProb K] fun z ↦ f₀ (π z + π w) := by
        have h := (measurePreserving_add_right (addHaarProb K) w).quasiMeasurePreserving.ae_eq_comp
          hfa.symm
        filter_upwards [h] with z hz
        simpa [map_add] using hz
      have hae_prod : (fun z ↦ f (z + φ₂ t) * f (z - φ₁ t) * f (z + w)) =ᵐ[addHaarProb K]
          fun z ↦ f₀ (π z + φbar₂ (π t)) * f₀ (π z - φbar₁ (π t)) * f₀ (π z + π w) := by
        filter_upwards [hae1, hae2, hae3] with z h1 h2 h3
        rw [h1, h2, h3]
      let G : K₀ → ℝ := fun z₀ ↦
        f₀ (z₀ + φbar₂ (π t)) * f₀ (z₀ - φbar₁ (π t)) * f₀ (z₀ + π w)
      have hG_meas : Measurable G :=
        ((hf₀_meas.comp (continuous_id.add (continuous_const (y := φbar₂ (π t)))).measurable).mul
          (hf₀_meas.comp (continuous_id.sub (continuous_const (y := φbar₁ (π t)))).measurable)).mul
          (hf₀_meas.comp (continuous_id.add (continuous_const (y := π w))).measurable)
      calc ∫ z, f (z + φ₂ t) * f (z - φ₁ t) * f (z + w) ∂(addHaarProb K)
          = ∫ z, G (π z) ∂(addHaarProb K) := integral_congr_ae hae_prod
        _ = ∫ z₀, G z₀ ∂(Measure.map π (addHaarProb K)) :=
            (integral_map hmp.measurable.aemeasurable
              (by rw [hmp.map_eq]; exact hG_meas.aestronglyMeasurable)).symm
        _ = ∫ z₀, G z₀ ∂(addHaarProb K₀) := by rw [hmp.map_eq]
    rw [haarRealTrilinearAvg_def, haarRealTrilinearAvg_def]
    let G_out : K₀ → ℝ := fun t₀ ↦
      ∫ z₀, f₀ (z₀ + φbar₂ t₀) * f₀ (z₀ - φbar₁ t₀) * f₀ (z₀ + π w) ∂(addHaarProb K₀)
    have hpair : Measurable (fun p : K₀ × K₀ ↦
        f₀ (p.2 + φbar₂ p.1) * f₀ (p.2 - φbar₁ p.1) * f₀ (p.2 + π w)) :=
      ((hf₀_meas.comp (measurable_snd.add
          (φbar₂.continuous.measurable.comp measurable_fst))).mul
        (hf₀_meas.comp (measurable_sub_of_measurableAdd₂.comp
          (measurable_snd.prodMk (φbar₁.continuous.measurable.comp measurable_fst))))).mul
        (hf₀_meas.comp ((continuous_id.add (continuous_const (y := π w))).measurable.comp
          measurable_snd))
    calc ∫ t, ∫ z, f (z + φ₂ t) * f (z - φ₁ t) * f (z + w) ∂(addHaarProb K) ∂(addHaarProb K)
        = ∫ t, G_out (π t) ∂(addHaarProb K) :=
          integral_congr_ae (Eventually.of_forall hinner_eq)
      _ = ∫ t₀, G_out t₀ ∂(Measure.map π (addHaarProb K)) :=
          (integral_map hmp.measurable.aemeasurable
            (by
              rw [hmp.map_eq]
              exact hpair.stronglyMeasurable.integral_prod_right.aestronglyMeasurable)).symm
      _ = ∫ t₀, G_out t₀ ∂(addHaarProb K₀) := by rw [hmp.map_eq]
  rw [htransport]
  exact hw

/-- Shifted-variable form of the compact Bohr-in-triple-correlation theorem: under the same
hypotheses as `exists_containsBohrSetOfRank_roth_integral`,
`{w : K | 0 < ∫ t, ∫ z, f z * f (z + φ₃ t) * f (z + w - φ₂ t)}` contains a Bohr-`(k, η)` set. -/
theorem exists_containsBohrSetOfRank_roth_integral_shifted {δ : ℝ} (hδ : 0 < δ)
    {m₁ m₂ m₃ : ℕ} (hm₁_pos : 0 < m₁) (hm₂_pos : 0 < m₂) (hm₃_pos : 0 < m₃) :
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
        [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
        (φ₁ φ₂ φ₃ : K →ₜ+ K) [φ₁.toAddMonoidHom.range.FiniteIndex]
        [φ₂.toAddMonoidHom.range.FiniteIndex] [φ₃.toAddMonoidHom.range.FiniteIndex],
        φ₁.toAddMonoidHom.range.index ≤ m₁ →
        φ₂.toAddMonoidHom.range.index ≤ m₂ →
        φ₃.toAddMonoidHom.range.index ≤ m₃ →
        (∀ x : K, φ₁ x + φ₂ x + φ₃ x = 0) →
        ∀ {f : K → ℝ}, AEStronglyMeasurable f (addHaarProb K) →
          (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
          δ ≤ (∫ x, f x ∂(addHaarProb K)) →
          ContainsBohrSetOfRank k η
            {w : K | 0 < ∫ t, ∫ z, f z * f (z + φ₃ t) * f (z + w - φ₂ t)
              ∂(addHaarProb K) ∂(addHaarProb K)} := by
  obtain ⟨k, η, hη, hmain⟩ := exists_containsBohrSetOfRank_roth_integral hδ hm₁_pos hm₂_pos hm₃_pos
  refine ⟨k, η, hη, fun {K} _ _ _ _ _ _ _ φ₁ φ₂ φ₃ _ _ _ hm₁ hm₂ hm₃ hsum f hf_meas hf_mem
      hf_mean ↦ ?_⟩
  have hbohr := hmain φ₁ φ₂ φ₃ hm₁ hm₂ hm₃ hsum hf_meas hf_mem hf_mean
  refine hbohr.mono le_rfl hη le_rfl fun w hw ↦ ?_
  rw [Set.mem_ofPred] at hw ⊢
  rwa [haarRealTrilinearAvg_shifted hsum f f f w] at hw

/-- **Compact triple-sumset Bohr theorem for commuting finite-index endomorphisms**: for every
`δ > 0` and positive bounds `m₁, m₂, m₃ : ℕ`, there exist `k' : ℕ` and `η' > 0` (depending only on
`δ, m₁, m₂, m₃`) such that for every compact Hausdorff Borel additive abelian group `K`, every
triple of continuous endomorphisms `φ₁, φ₂, φ₃ : K →ₜ+ K` with `φ₁ + φ₂ + φ₃ = 0`,
`φ₂ ∘ φ₃ = φ₃ ∘ φ₂` (hence pairwise commuting), and range indices `≤ m₁, m₂, m₃`, and every
measurable set `A ⊆ K` with `δ ≤ (addHaarProb K).real A`, the triple sumset
`φ₁ '' A + φ₂ '' A + φ₃ '' A` contains a Bohr-`(k', η')` set. -/
theorem exists_containsBohrSetOfRank_add3_image_of_comm {δ : ℝ} (hδ : 0 < δ)
    {m₁ m₂ m₃ : ℕ} (hm₁_pos : 0 < m₁) (hm₂_pos : 0 < m₂) (hm₃_pos : 0 < m₃) :
    ∃ (k' : ℕ) (η' : ℝ), 0 < η' ∧
      ∀ {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
        [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
        (φ₁ φ₂ φ₃ : K →ₜ+ K) [φ₁.toAddMonoidHom.range.FiniteIndex]
        [φ₂.toAddMonoidHom.range.FiniteIndex] [φ₃.toAddMonoidHom.range.FiniteIndex],
        φ₁.toAddMonoidHom.range.index ≤ m₁ →
        φ₂.toAddMonoidHom.range.index ≤ m₂ →
        φ₃.toAddMonoidHom.range.index ≤ m₃ →
        (∀ x : K, φ₁ x + φ₂ x + φ₃ x = 0) →
        φ₂.comp φ₃ = φ₃.comp φ₂ →
        ∀ {A : Set K}, MeasurableSet A → δ ≤ (addHaarProb K).real A →
          ContainsBohrSetOfRank k' η' (φ₁ '' A + φ₂ '' A + φ₃ '' A) := by
  obtain ⟨k, η, hη, hroth⟩ :=
    exists_containsBohrSetOfRank_roth_integral_shifted hδ hm₁_pos hm₂_pos hm₃_pos
  refine ⟨bohrImageRankBound k η m₃, Real.sqrt 2, Real.sqrt_pos.mpr two_pos, ?_⟩
  intro K _ _ _ _ _ _ _ φ₁ φ₂ φ₃ _ _ _ hm₁ hm₂ hm₃ hsum hcomm23 A hA hA_meas
  let f : K → ℝ := A.indicator (1 : K → ℝ)
  have hf_meas : AEStronglyMeasurable f (addHaarProb K) := aestronglyMeasurable_const.indicator hA
  have hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    by_cases hx : x ∈ A <;> simp [f, hx]
  have hf_mean : δ ≤ ∫ x, f x ∂(addHaarProb K) := by
    rw [show ∫ x, f x ∂(addHaarProb K) = (addHaarProb K).real A from integral_indicator_one hA]
    exact hA_meas
  have hsupp := hroth φ₁ φ₂ φ₃ hm₁ hm₂ hm₃ hsum hf_meas hf_mem hf_mean
  refine (hsupp.image_of_finiteIndex φ₃ hm₃).mono le_rfl (Real.sqrt_pos.mpr two_pos) le_rfl ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [Set.mem_ofPred] at hw
  have hex_t : ∃ t : K, 0 < ∫ z, f z * f (z + φ₃ t) * f (z + w - φ₂ t) ∂(addHaarProb K) := by
    by_contra hnot; push Not at hnot
    have hle0 : (∫ t, ∫ z, f z * f (z + φ₃ t) * f (z + w - φ₂ t) ∂(addHaarProb K)
        ∂(addHaarProb K)) ≤ 0 := integral_nonpos hnot
    linarith
  rcases hex_t with ⟨t, ht⟩
  have hex_z : ∃ z : K, 0 < f z * f (z + φ₃ t) * f (z + w - φ₂ t) := by
    by_contra hnot; push Not at hnot
    have hle0 : (∫ z, f z * f (z + φ₃ t) * f (z + w - φ₂ t) ∂(addHaarProb K)) ≤ 0 :=
      integral_nonpos hnot
    linarith
  rcases hex_z with ⟨z, hz⟩
  have hzA : z ∈ A := by by_contra h; simp [f, Set.indicator_of_notMem h] at hz
  have hz3A : z + φ₃ t ∈ A := by by_contra h; simp [f, Set.indicator_of_notMem h] at hz
  have hzw2A : z + w - φ₂ t ∈ A := by by_contra h; simp [f, Set.indicator_of_notMem h] at hz
  refine ⟨φ₁ z + φ₂ (z + φ₃ t), ⟨φ₁ z, ⟨z, hzA, rfl⟩, φ₂ (z + φ₃ t), ⟨z + φ₃ t, hz3A, rfl⟩, rfl⟩,
    φ₃ (z + w - φ₂ t), ⟨z + w - φ₂ t, hzw2A, rfl⟩, ?_⟩
  have h23 : φ₃ (φ₂ t) = φ₂ (φ₃ t) := (DFunLike.congr_fun hcomm23 t).symm
  have h0_sum : φ₁ z + φ₂ z + φ₃ z = 0 := hsum z
  have hcomm_sum : φ₂ (φ₃ t) - φ₃ (φ₂ t) = 0 := by rw [h23, sub_self]
  calc φ₁ z + φ₂ (z + φ₃ t) + φ₃ (z + w - φ₂ t)
      = (φ₁ z + φ₂ z + φ₃ z) + (φ₂ (φ₃ t) - φ₃ (φ₂ t)) + φ₃ w := by
        simp only [map_add, map_sub]; abel
    _ = φ₃ w := by rw [h0_sum, hcomm_sum, zero_add, zero_add]

end MainTheorems

/-! ### 2. Concrete `[Nontrivial]` Witnesses on `ZMod 2` -/

section Witnesses

/-- Positive `[Nontrivial]` witness for `exists_containsBohrSetOfRank_roth_integral` and
`exists_containsBohrSetOfRank_add3_image_of_comm` on `ZMod 2`: taking `φ₁ = φ₂ = id, φ₃ = 0` with
`A = {1} ⊆ ZMod 2` (`(addHaarProb (ZMod 2)).real A = 1 / 2`), `φ₁ '' A + φ₂ '' A + φ₃ '' A`
contains a Bohr-`(k', η')` set with universal `(k', η')`. -/
theorem exists_containsBohrSetOfRank_add3_image_zmodTwo :
    ∃ (k' : ℕ) (η' : ℝ), 0 < η' ∧
      ContainsBohrSetOfRank k' η'
        ((ContinuousAddMonoidHom.id (ZMod 2)) '' ({(1 : ZMod 2)} : Set (ZMod 2)) +
         (ContinuousAddMonoidHom.id (ZMod 2)) '' ({(1 : ZMod 2)} : Set (ZMod 2)) +
         (0 : ZMod 2 →ₜ+ ZMod 2) '' ({(1 : ZMod 2)} : Set (ZMod 2))) := by
  obtain ⟨k', η', hη', hmain⟩ :=
    exists_containsBohrSetOfRank_add3_image_of_comm (δ := 1 / 2) (by norm_num)
      (m₁ := 1) (m₂ := 1) (m₃ := 2) (by norm_num) (by norm_num) (by norm_num)
  let idH : ZMod 2 →ₜ+ ZMod 2 := ContinuousAddMonoidHom.id (ZMod 2)
  let zH : ZMod 2 →ₜ+ ZMod 2 := 0
  have htop : idH.toAddMonoidHom.range = ⊤ := by
    ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩
  have hbot : zH.toAddMonoidHom.range = ⊥ := by ext x; simp [zH]
  have _ : idH.toAddMonoidHom.range.FiniteIndex :=
    ⟨by rw [htop, AddSubgroup.index_top]; norm_num⟩
  have _ : zH.toAddMonoidHom.range.FiniteIndex :=
    ⟨by rw [hbot, AddSubgroup.index_bot, Nat.card_zmod]; norm_num⟩
  have hm1 : idH.toAddMonoidHom.range.index ≤ 1 := by rw [htop, AddSubgroup.index_top]
  have hm3 : zH.toAddMonoidHom.range.index ≤ 2 := by
    rw [hbot, AddSubgroup.index_bot, Nat.card_zmod]
  have hsum : ∀ x : ZMod 2, idH x + idH x + zH x = 0 := fun x ↦ by
    rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x with rfl | rfl <;> decide
  have hmean : (1 / 2 : ℝ) ≤ (addHaarProb (ZMod 2)).real ({(1 : ZMod 2)} : Set (ZMod 2)) := by
    simp [Measure.real, addHaarProb_singleton_zmodTwo]
  exact ⟨k', η', hη', hmain idH idH zH hm1 hm1 hm3 hsum rfl (MeasurableSet.singleton _) hmean⟩

/-- Negative `[Nontrivial]` witness: without `φ₁ + φ₂ + φ₃ = 0`, `φ₁ '' A + φ₂ '' A + φ₃ '' A`
need not contain any Bohr set (`φ₁ = φ₂ = 0`, `φ₃ = id`, `A = {1} ⊆ ZMod 2` gives `{1}`). -/
theorem not_containsBohrSet_add3_image_without_sum_zero_zmodTwo :
    ¬ ContainsBohrSet
      ((0 : ZMod 2 →ₜ+ ZMod 2) '' ({(1 : ZMod 2)} : Set (ZMod 2)) +
       (0 : ZMod 2 →ₜ+ ZMod 2) '' ({(1 : ZMod 2)} : Set (ZMod 2)) +
       (ContinuousAddMonoidHom.id (ZMod 2)) '' ({(1 : ZMod 2)} : Set (ZMod 2))) := by
  have heq :
      ((0 : ZMod 2 →ₜ+ ZMod 2) '' ({(1 : ZMod 2)} : Set (ZMod 2)) +
       (0 : ZMod 2 →ₜ+ ZMod 2) '' ({(1 : ZMod 2)} : Set (ZMod 2)) +
       (ContinuousAddMonoidHom.id (ZMod 2)) '' ({(1 : ZMod 2)} : Set (ZMod 2))) =
        ({(1 : ZMod 2)} : Set (ZMod 2)) := by
    ext x
    simp only [Set.image_singleton, FunLike.coe_zero, Pi.zero_apply,
      ContinuousAddMonoidHom.coe_id, id_eq, Set.singleton_add_singleton, zero_add]
  rw [heq]
  rintro ⟨k, η, h⟩
  exact not_containsBohrSetOfRank_singleton_one_zmodTwo k η h

end Witnesses

end TopologicalAddGroup

end
