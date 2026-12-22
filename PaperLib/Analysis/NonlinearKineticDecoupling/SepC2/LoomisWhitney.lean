module

public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceGeometry

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Loomis–Whitney and Constant-Direction Affine Loomis–Whitney Inequalities

Pure-proofs under standard Lean axioms of the $n$-dimensional Loomis–Whitney inequality and
constant-direction affine
Loomis–Whitney for infinite Euclidean cylinders on `EuclideanSpace ℝ (Fin (d + 2))`.

## Main declarations

* `MeasureTheory.loomisProj`, `MeasureTheory.loomisInsert`, `MeasureTheory.loomisInsertLIE`:
  coordinate-dropping projection `ℝ^{d + 2} → ℝ^{d + 1}`, coordinate insertion, and the
  associated measure-preserving linear equivalence.
* `MeasureTheory.loomisWhitney_lintegral`: $n$-dimensional Loomis–Whitney inequality
  `∫⁻ x, ∏ j, f j (loomisProj j x) ^ (1 / (d + 1 : ℝ))` bounded by
  `∏ j, (∫⁻ y, f j y) ^ (1 / (d + 1 : ℝ))`.
* `MeasureTheory.infTube`: infinite closed Euclidean cylinder of radius `r` around the line
  `a + ℝ • v`, with non-vacuity witnesses `self_mem_infTube` and `exists_not_mem_infTube`.
* `MeasureTheory.affineLoomisWhitney_infTube`: exact constant-direction multilinear Kakeya bound
  for infinite cylinders parallel to transverse unit vectors `e : Fin (d + 2) → ℝ^{d+2}`.
-/

@[expose] public section

namespace MeasureTheory

open scoped ENNReal RealInnerProductSpace

/-! ### Loomis–Whitney Inequality -/

section LoomisWhitney

/-- Coordinate-dropping projection `ℝ^{d + 2} → ℝ^{d + 1}` omitting the `j`-th coordinate. -/
noncomputable def loomisProj {d : ℕ} (j : Fin (d + 2))
    (x : EuclideanSpace ℝ (Fin (d + 2))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun i : Fin (d + 1) ↦ x (j.succAbove i)

/-- Definitional unfolding of `loomisProj j x`. -/
lemma loomisProj_def {d : ℕ} (j : Fin (d + 2)) (x : EuclideanSpace ℝ (Fin (d + 2))) :
    loomisProj j x = WithLp.toLp 2 fun i : Fin (d + 1) ↦ x (j.succAbove i) := rfl

/-- The `i`-th coordinate of `loomisProj j x` is `x (j.succAbove i)`. -/
@[simp, grind =]
lemma loomisProj_apply {d : ℕ} (j : Fin (d + 2)) (x : EuclideanSpace ℝ (Fin (d + 2)))
    (i : Fin (d + 1)) : loomisProj j x i = x (j.succAbove i) := rfl

/-- The coordinate-dropping projection `loomisProj j` is continuous. -/
lemma continuous_loomisProj {d : ℕ} (j : Fin (d + 2)) :
    Continuous (loomisProj (d := d) j) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  exact PiLp.continuous_apply 2 _ (j.succAbove i)

/-- The coordinate-dropping projection `loomisProj j` is measurable. -/
lemma measurable_loomisProj {d : ℕ} (j : Fin (d + 2)) :
    Measurable (loomisProj (d := d) j) :=
  (continuous_loomisProj j).measurable

/-- Inserting a scalar coordinate `t` at index `j : Fin (d + 2)` into `y : ℝ^{d + 1}`. -/
noncomputable def loomisInsert {d : ℕ} (j : Fin (d + 2))
    (p : EuclideanSpace ℝ (Fin (d + 1)) × ℝ) : EuclideanSpace ℝ (Fin (d + 2)) :=
  WithLp.toLp 2 fun k : Fin (d + 2) ↦ j.insertNth (α := fun _ ↦ ℝ) p.2 (fun i ↦ p.1 i) k

/-- Definitional unfolding of `loomisInsert j p`. -/
lemma loomisInsert_def {d : ℕ} (j : Fin (d + 2))
    (p : EuclideanSpace ℝ (Fin (d + 1)) × ℝ) :
    loomisInsert j p =
      WithLp.toLp 2 fun k : Fin (d + 2) ↦ j.insertNth (α := fun _ ↦ ℝ) p.2 (fun i ↦ p.1 i) k := rfl

/-- Dropping the `j`-th coordinate after inserting at `j` recovers the base vector `p.1`. -/
@[simp, grind =]
lemma loomisProj_loomisInsert {d : ℕ} (j : Fin (d + 2))
    (p : EuclideanSpace ℝ (Fin (d + 1)) × ℝ) :
    loomisProj j (loomisInsert j p) = p.1 := by
  ext i; simp [loomisProj, loomisInsert]

/-- The `j`-th coordinate of `loomisInsert j p` is the inserted scalar `p.2`. -/
@[simp, grind =]
lemma loomisInsert_apply_self {d : ℕ} (j : Fin (d + 2))
    (p : EuclideanSpace ℝ (Fin (d + 1)) × ℝ) :
    loomisInsert j p j = p.2 := by
  simp [loomisInsert]

/-- Reinserting `x j` at index `j` into `loomisProj j x` recovers `x`. -/
@[simp, grind =]
lemma loomisInsert_loomisProj {d : ℕ} (j : Fin (d + 2))
    (x : EuclideanSpace ℝ (Fin (d + 2))) :
    loomisInsert j (loomisProj j x, x j) = x := by
  ext k
  refine Fin.succAboveCases j ?_ ?_ k
  · simp [loomisInsert]
  · intro i; simp [loomisInsert, loomisProj]

/-- Linear equivalence `ℝ^{d + 1} × ℝ ≃ₗ[ℝ] ℝ^{d + 2}` inserting at index `j`. -/
noncomputable def loomisInsertLIE {d : ℕ} (j : Fin (d + 2)) :
    (EuclideanSpace ℝ (Fin (d + 1)) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 2)) where
  toFun := loomisInsert j
  invFun x := (loomisProj j x, x j)
  left_inv p := by ext <;> simp
  right_inv x := loomisInsert_loomisProj j x
  map_add' p q := by
    ext k
    refine Fin.succAboveCases j ?_ ?_ k
    · simp [loomisInsert]
    · intro i; simp [loomisInsert]
  map_smul' c p := by
    ext k
    refine Fin.succAboveCases j ?_ ?_ k
    · simp [loomisInsert]
    · intro i; simp [loomisInsert]

/-- Evaluation of `loomisInsertLIE j` agrees with `loomisInsert j`. -/
@[simp, grind =]
lemma loomisInsertLIE_apply {d : ℕ} (j : Fin (d + 2))
    (p : EuclideanSpace ℝ (Fin (d + 1)) × ℝ) :
    loomisInsertLIE j p = loomisInsert j p := rfl

/-- Evaluation of `(loomisInsertLIE j).symm` splits a vector into `(loomisProj j x, x j)`. -/
@[simp, grind =]
lemma loomisInsertLIE_symm_apply {d : ℕ} (j : Fin (d + 2))
    (x : EuclideanSpace ℝ (Fin (d + 2))) :
    (loomisInsertLIE j).symm x = (loomisProj j x, x j) := rfl

/-- `loomisInsert j` preserves Lebesgue measure from `volume.prod volume` to `volume`. -/
theorem measurePreserving_loomisInsert {d : ℕ} (j : Fin (d + 2)) :
    MeasurePreserving (loomisInsert (d := d) j) (volume.prod volume) volume := by
  let e₁ : (EuclideanSpace ℝ (Fin (d + 1)) × ℝ) ≃ᵐ ((Fin (d + 1) → ℝ) × ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm.prodCongr (MeasurableEquiv.refl ℝ)
  have he₁ : MeasurePreserving e₁ (volume.prod volume) (volume.prod volume) :=
    (PiLp.volume_preserving_ofLp (Fin (d + 1))).prod (MeasurePreserving.id volume)
  have he_swap : MeasurePreserving (Prod.swap : (Fin (d + 1) → ℝ) × ℝ → ℝ × (Fin (d + 1) → ℝ))
      (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  have he_pi : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 2) ↦ ℝ) j).symm
      (volume.prod volume) volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 2) ↦ ℝ) j).symm
  have he₃ : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (d + 2) → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin (d + 2))
  have hcomp := ((he₃.comp he_pi).comp he_swap).comp he₁
  convert hcomp using 1
  ext ⟨y, t⟩ k
  rfl

/-- Distributivity of nonnegative real powers over finite products in `ℝ≥0∞`. -/
lemma ennreal_prod_rpow {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) :
    (∏ i ∈ s, a i) ^ r = ∏ i ∈ s, a i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.one_rpow]
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, ENNReal.mul_rpow_of_nonneg _ _ hr, ih]

/-- Generalized `Finset` Hölder inequality for `lintegral` with a common exponent `p ≥ 1`. -/
theorem lintegral_finset_prod_rpow_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {p : ℝ} (hp : 1 ≤ p) (hs : (s.card : ℝ) ≤ p)
    {g : ι → α → ℝ≥0∞} (hg : ∀ i ∈ s, Measurable (g i)) :
    ∫⁻ x, ∏ i ∈ s, g i x ^ (1 / p) ∂μ ≤
      (μ Set.univ) ^ (1 - (s.card : ℝ) / p) *
        ∏ i ∈ s, (∫⁻ x, g i x ∂μ) ^ (1 / p) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty =>
    simp [ENNReal.rpow_one]
  | @insert a t ha ih =>
    have hcard : ((insert a t).card : ℝ) = (t.card : ℝ) + 1 := by
      rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
    rcases t.eq_empty_or_nonempty with rfl | ht_ne
    · rcases eq_or_lt_of_le hp with rfl | hp_gt1
      · simp
      · let q : ℝ := p / (p - 1)
        have hpm1_pos : 0 < p - 1 := by linarith
        have hq_pos : 0 < q := div_pos hp_pos hpm1_pos
        have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr
          ⟨hp_gt1, by dsimp [q]; field_simp [hp_pos.ne', hpm1_pos.ne']; ring⟩
        have hg_a : AEMeasurable (fun x ↦ g a x ^ (1 / p)) μ :=
          ((hg a (Finset.mem_insert_self a ∅)).pow_const _).aemeasurable
        have hga_pow : ∀ x, (g a x ^ (1 / p)) ^ p = g a x := fun x ↦ by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
        simp only [Finset.insert_empty, Finset.card_singleton, Nat.cast_one, Finset.prod_singleton]
        calc ∫⁻ x, g a x ^ (1 / p) ∂μ
            = ∫⁻ x, g a x ^ (1 / p) * 1 ∂μ := lintegral_congr fun _ ↦ (mul_one _).symm
          _ ≤ (∫⁻ x, (g a x ^ (1 / p)) ^ p ∂μ) ^ (1 / p) *
                (∫⁻ _ : α, (1 : ℝ≥0∞) ^ q ∂μ) ^ (1 / q) :=
              ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hg_a aemeasurable_const
          _ = (μ Set.univ) ^ (1 - 1 / p) * (∫⁻ x, g a x ∂μ) ^ (1 / p) := by
              simp_rw [hga_pow]
              rw [ENNReal.one_rpow, lintegral_const, one_mul, mul_comm]
              congr 2; dsimp [q]; field_simp [hp_pos.ne', hpm1_pos.ne']
    · have ht_ge1 : (1 : ℝ) ≤ (t.card : ℝ) := by exact_mod_cast ht_ne.card_pos
      have hp_gt1 : 1 < p := by linarith
      have hpm1_ge1 : 1 ≤ p - 1 := by linarith
      have hpm1_pos : 0 < p - 1 := by linarith
      let q : ℝ := p / (p - 1)
      have hq_pos : 0 < q := div_pos hp_pos hpm1_pos
      have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr
        ⟨hp_gt1, by dsimp [q]; field_simp [hp_pos.ne', hpm1_pos.ne']; ring⟩
      have hg_a : AEMeasurable (fun x ↦ g a x ^ (1 / p)) μ :=
        ((hg a (Finset.mem_insert_self a t)).pow_const _).aemeasurable
      have hg_t : AEMeasurable (fun x ↦ ∏ i ∈ t, g i x ^ (1 / p)) μ :=
        (Finset.measurable_prod t fun i hi ↦
          (hg i (Finset.mem_insert_of_mem hi)).pow_const _).aemeasurable
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hg_a hg_t
      have hga_pow : ∀ x, (g a x ^ (1 / p)) ^ p = g a x := fun x ↦ by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
      have hgt_pow : ∀ x, (∏ i ∈ t, g i x ^ (1 / p)) ^ q =
          ∏ i ∈ t, g i x ^ (1 / (p - 1)) := fun x ↦ by
        rw [ennreal_prod_rpow _ _ hq_pos.le]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← ENNReal.rpow_mul]
        congr 1; dsimp [q]; field_simp [hp_pos.ne', hpm1_pos.ne']
      have hih_t := ih hpm1_ge1 (by linarith) (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
      rw [Finset.prod_insert ha]
      calc ∫⁻ x, ∏ i ∈ insert a t, g i x ^ (1 / p) ∂μ
          = ∫⁻ x, g a x ^ (1 / p) * ∏ i ∈ t, g i x ^ (1 / p) ∂μ :=
            lintegral_congr fun x ↦ Finset.prod_insert ha
        _ ≤ (∫⁻ x, (g a x ^ (1 / p)) ^ p ∂μ) ^ (1 / p) *
              (∫⁻ x, (∏ i ∈ t, g i x ^ (1 / p)) ^ q ∂μ) ^ (1 / q) := hhold
        _ = (∫⁻ x, g a x ∂μ) ^ (1 / p) *
              (∫⁻ x, ∏ i ∈ t, g i x ^ (1 / (p - 1)) ∂μ) ^ (1 / q) := by
            simp_rw [hga_pow, hgt_pow]
        _ ≤ (∫⁻ x, g a x ∂μ) ^ (1 / p) *
              ((μ Set.univ) ^ (1 - (t.card : ℝ) / (p - 1)) *
                ∏ i ∈ t, (∫⁻ x, g i x ∂μ) ^ (1 / (p - 1))) ^ (1 / q) := by
            gcongr
        _ = (μ Set.univ) ^ (1 - ((insert a t).card : ℝ) / p) *
              ((∫⁻ x, g a x ∂μ) ^ (1 / p) * ∏ i ∈ t, (∫⁻ x, g i x ∂μ) ^ (1 / p)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              ennreal_prod_rpow _ _ (by positivity)]
            have hexp1 : (1 - (t.card : ℝ) / (p - 1)) * (1 / q) =
                1 - ((insert a t).card : ℝ) / p := by
              rw [hcard]; dsimp [q]; field_simp [hp_pos.ne', hpm1_pos.ne']; ring
            have hprod : ∏ i ∈ t, ((∫⁻ x, g i x ∂μ) ^ (1 / (p - 1))) ^ (1 / q) =
                ∏ i ∈ t, (∫⁻ x, g i x ∂μ) ^ (1 / p) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [← ENNReal.rpow_mul]; congr 1
              dsimp [q]; field_simp [hp_pos.ne', hpm1_pos.ne']
            rw [hexp1, hprod]; ring

/-- Saturated equal-exponent `Finset` Hölder inequality for `lintegral`: when `s.card = n ≥ 1`,
`∫⁻ x, ∏ i ∈ s, g i x ^ (1 / n) ≤ ∏ i ∈ s, (∫⁻ x, g i x) ^ (1 / n)`. -/
theorem lintegral_finset_prod_rpow_card_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (hs : s.Nonempty) {g : ι → α → ℝ≥0∞} (hg : ∀ i ∈ s, Measurable (g i)) :
    ∫⁻ x, ∏ i ∈ s, g i x ^ (1 / (s.card : ℝ)) ∂μ ≤
      ∏ i ∈ s, (∫⁻ x, g i x ∂μ) ^ (1 / (s.card : ℝ)) := by
  have hcard : 1 ≤ (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have h := lintegral_finset_prod_rpow_le μ s hcard le_rfl hg
  simpa [div_self (lt_of_lt_of_le zero_lt_one hcard).ne'] using h

/-- **$n$-dimensional Loomis–Whitney inequality** ($n = d + 2 \ge 2$):
`∫⁻ x, ∏ j, f j (loomisProj j x) ^ (1 / (d + 1 : ℝ)) ≤ ∏ j, (∫⁻ y, f j y) ^ (1 / (d + 1 : ℝ))`. -/
theorem loomisWhitney_lintegral : ∀ (d : ℕ)
    (f : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ≥0∞),
    (∀ j, Measurable (f j)) →
    ∫⁻ x : EuclideanSpace ℝ (Fin (d + 2)),
      ∏ j : Fin (d + 2), f j (loomisProj j x) ^ (1 / (d + 1 : ℝ)) ≤
    ∏ j : Fin (d + 2), (∫⁻ y : EuclideanSpace ℝ (Fin (d + 1)), f j y) ^ (1 / (d + 1 : ℝ))
  | 0, f, hf => by
    have hmp := measurePreserving_loomisInsert (d := 0) (Fin.last 1)
    have hmeas_g : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
        ∏ j : Fin 2, f j (loomisProj j x) ^ (1 / ((0 : ℕ) + 1 : ℝ)) :=
      Finset.measurable_prod _ fun j _ ↦ ((hf j).comp (measurable_loomisProj j)).pow_const _
    rw [← hmp.lintegral_comp hmeas_g]
    have hproj1 : ∀ p : EuclideanSpace ℝ (Fin 1) × ℝ,
        loomisProj (Fin.last 1) (loomisInsert (Fin.last 1) p) = p.1 := fun p ↦
      loomisProj_loomisInsert (Fin.last 1) p
    have hproj0 : ∀ p : EuclideanSpace ℝ (Fin 1) × ℝ,
        loomisProj (0 : Fin 2) (loomisInsert (Fin.last 1) p) =
          WithLp.toLp 2 (fun _ : Fin 1 ↦ p.2) :=
      fun p ↦ by
        ext i; fin_cases i
        simp [loomisProj, loomisInsert]
    have hmeas_prod : Measurable fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        f 0 (WithLp.toLp 2 fun _ : Fin 1 ↦ p.2) * f 1 p.1 :=
      ((hf 0).comp ((PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.mpr fun _ ↦ measurable_snd))).mul ((hf 1).comp measurable_fst)
    have hlhs : ∫⁻ p : EuclideanSpace ℝ (Fin 1) × ℝ,
          ∏ j : Fin 2, f j (loomisProj j (loomisInsert (Fin.last 1) p)) ^ (1 / ((0 : ℕ) + 1 : ℝ))
          ∂(volume.prod volume) =
        (∫⁻ y : EuclideanSpace ℝ (Fin 1), f 1 y) *
          ∫⁻ t : ℝ, f 0 (WithLp.toLp 2 fun _ : Fin 1 ↦ t) := by
      calc ∫⁻ p : EuclideanSpace ℝ (Fin 1) × ℝ,
              ∏ j : Fin 2, f j (loomisProj j (loomisInsert (Fin.last 1) p)) ^
                (1 / ((0 : ℕ) + 1 : ℝ)) ∂(volume.prod volume)
          = ∫⁻ p : EuclideanSpace ℝ (Fin 1) × ℝ,
              f 0 (WithLp.toLp 2 fun _ : Fin 1 ↦ p.2) * f 1 p.1 ∂(volume.prod volume) := by
            refine lintegral_congr fun p ↦ ?_
            rw [Fin.prod_univ_two]
            simp only [Nat.cast_zero, zero_add, div_one, ENNReal.rpow_one]
            rw [hproj0 p]
            have h1 : (1 : Fin 2) = Fin.last 1 := rfl
            rw [h1, hproj1 p]
        _ = ∫⁻ y : EuclideanSpace ℝ (Fin 1),
              ∫⁻ t : ℝ, f 0 (WithLp.toLp 2 fun _ : Fin 1 ↦ t) * f 1 y :=
            lintegral_prod _ hmeas_prod.aemeasurable
        _ = (∫⁻ y : EuclideanSpace ℝ (Fin 1), f 1 y) *
              ∫⁻ t : ℝ, f 0 (WithLp.toLp 2 fun _ : Fin 1 ↦ t) := by
            have hmeas0 : Measurable fun t : ℝ ↦ f 0 (WithLp.toLp 2 fun _ : Fin 1 ↦ t) :=
              (hf 0).comp ((PiLp.continuous_toLp 2 _).measurable.comp
                (measurable_pi_iff.mpr fun _ ↦ measurable_id))
            simp_rw [lintegral_mul_const _ hmeas0]
            rw [lintegral_const_mul _ (hf 1), mul_comm]
    have h1d : ∫⁻ t : ℝ, f 0 (WithLp.toLp 2 fun _ : Fin 1 ↦ t) =
        ∫⁻ y : EuclideanSpace ℝ (Fin 1), f 0 y := by
      have hmp1 : MeasurePreserving (fun t : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ t) volume volume :=
        (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm
      exact hmp1.lintegral_comp (hf 0)
    rw [hlhs, h1d, Fin.prod_univ_two]
    simp [mul_comm]
  | d + 1, f, hf => by
    have hmp := measurePreserving_loomisInsert (d := d + 1) (Fin.last (d + 2))
    have hmeas_g : Measurable fun x : EuclideanSpace ℝ (Fin (d + 3)) ↦
        ∏ j : Fin (d + 3), f j (loomisProj j x) ^ (1 / (((d + 1 : ℕ) : ℝ) + 1)) :=
      Finset.measurable_prod _ fun j _ ↦ ((hf j).comp (measurable_loomisProj j)).pow_const _
    rw [← hmp.lintegral_comp hmeas_g]
    have hproj_last : ∀ p : EuclideanSpace ℝ (Fin (d + 2)) × ℝ,
        loomisProj (Fin.last (d + 2)) (loomisInsert (Fin.last (d + 2)) p) = p.1 := fun p ↦
      loomisProj_loomisInsert (Fin.last (d + 2)) p
    have hproj_cast : ∀ (i : Fin (d + 2)) (p : EuclideanSpace ℝ (Fin (d + 2)) × ℝ),
        loomisProj i.castSucc (loomisInsert (Fin.last (d + 2)) p) =
          loomisInsert (Fin.last (d + 1)) (loomisProj i p.1, p.2) := fun i p ↦ by
      ext k
      refine Fin.lastCases ?_ ?_ k
      · have hlast : i.castSucc.succAbove (Fin.last (d + 1)) = Fin.last (d + 2) := by
          apply Fin.ext
          simp only [Fin.succAbove, Fin.val_last]
          split_ifs with h
          · exfalso
            have hi := i.isLt
            simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_last] at h
            omega
          · simp
        simp only [loomisProj_apply, loomisInsert, hlast, Fin.insertNth_apply_same]
      · intro l
        simp only [loomisProj_apply, loomisInsert]
        have hl : l.castSucc = (Fin.last (d + 1)).succAbove l := by
          simp [Fin.succAbove_last]
        have h1 :
            i.castSucc.succAbove l.castSucc = (Fin.last (d + 2)).succAbove (i.succAbove l) := by
          rw [Fin.succAbove_last]
          apply Fin.ext
          simp only [Fin.succAbove, Fin.val_castSucc]
          split_ifs <;> simp_all [Fin.lt_def]
          omega
        rw [h1, Fin.insertNth_apply_succAbove, hl, Fin.insertNth_apply_succAbove]
    let e : ℝ := (d + 2 : ℝ)
    have he_pos : 0 < e := by dsimp [e]; positivity
    have he_gt1 : 1 < e := by dsimp [e]; linarith
    have he_eq : ((d + 1 : ℕ) + 1 : ℝ) = e := by dsimp [e]; push_cast; ring
    -- Define the integrated slice functions `G i : ℝ^{d + 1} → ℝ≥0∞`
    let G : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ≥0∞ :=
      fun i u ↦ ∫⁻ t : ℝ, f i.castSucc (loomisInsert (Fin.last (d + 1)) (u, t))
    have hG_meas : ∀ i : Fin (d + 2), Measurable (G i) := fun i ↦ by
      refine Measurable.lintegral_prod_right ?_
      exact (hf i.castSucc).comp
        (measurePreserving_loomisInsert (d := d) (Fin.last (d + 1))).measurable
    have hG_int : ∀ i : Fin (d + 2),
        ∫⁻ u : EuclideanSpace ℝ (Fin (d + 1)), G i u =
          ∫⁻ y : EuclideanSpace ℝ (Fin (d + 2)), f i.castSucc y := fun i ↦ by
      have hmp' := measurePreserving_loomisInsert (d := d) (Fin.last (d + 1))
      rw [← hmp'.lintegral_comp (hf i.castSucc)]
      exact (lintegral_prod (fun a ↦ f i.castSucc (loomisInsert (Fin.last (d + 1)) a))
        ((hf i.castSucc).comp hmp'.measurable).aemeasurable).symm
    -- Apply Tonelli and inner `t`-Hölder
    have hstep1 : ∫⁻ p : EuclideanSpace ℝ (Fin (d + 2)) × ℝ,
          ∏ j : Fin (d + 3), f j (loomisProj j (loomisInsert (Fin.last (d + 2)) p)) ^
            (1 / e) ∂(volume.prod volume) ≤
        ∫⁻ x' : EuclideanSpace ℝ (Fin (d + 2)),
          f (Fin.last (d + 2)) x' ^ (1 / e) *
            ∏ i : Fin (d + 2), G i (loomisProj i x') ^ (1 / e) := by
      have hmeas_prod_e : Measurable fun p : EuclideanSpace ℝ (Fin (d + 2)) × ℝ ↦
          ∏ j : Fin (d + 3), f j (loomisProj j (loomisInsert (Fin.last (d + 2)) p)) ^ (1 / e) :=
        Finset.measurable_prod _ fun j _ ↦
          ((hf j).comp ((measurable_loomisProj j).comp hmp.measurable)).pow_const _
      rw [lintegral_prod _ hmeas_prod_e.aemeasurable]
      refine lintegral_mono fun x' ↦ ?_
      have hrewrite : ∀ t : ℝ,
          ∏ j : Fin (d + 3), f j (loomisProj j (loomisInsert (Fin.last (d + 2)) (x', t))) ^
            (1 / e) =
          f (Fin.last (d + 2)) x' ^ (1 / e) *
            ∏ i : Fin (d + 2),
              f i.castSucc (loomisInsert (Fin.last (d + 1)) (loomisProj i x', t)) ^ (1 / e) := by
        intro t
        rw [Fin.prod_univ_castSucc, hproj_last, mul_comm]
        congr 1
        exact Finset.prod_congr rfl fun i _ ↦ by rw [hproj_cast i (x', t)]
      simp_rw [hrewrite]
      have hmeas_inner : Measurable fun t : ℝ ↦
          ∏ i : Fin (d + 2),
            f i.castSucc (loomisInsert (Fin.last (d + 1)) (loomisProj i x', t)) ^ (1 / e) :=
        Finset.measurable_prod Finset.univ fun i _ ↦
          ((hf i.castSucc).comp ((measurePreserving_loomisInsert (d := d)
            (Fin.last (d + 1))).measurable.comp (measurable_const.prodMk measurable_id))).pow_const
            (1 / e)
      rw [lintegral_const_mul _ hmeas_inner]
      gcongr
      have hcard_eq : ((Finset.univ : Finset (Fin (d + 2))).card : ℝ) = e := by
        simp [e]
      have hhold_t := lintegral_finset_prod_rpow_card_le (volume : Measure ℝ)
        (Finset.univ : Finset (Fin (d + 2))) Finset.univ_nonempty
        (g := fun i t ↦ f i.castSucc (loomisInsert (Fin.last (d + 1)) (loomisProj i x', t)))
        (fun i _ ↦ (hf i.castSucc).comp ((measurePreserving_loomisInsert (d := d)
          (Fin.last (d + 1))).measurable.comp (measurable_const.prodMk measurable_id)))
      simpa only [hcard_eq] using hhold_t
    -- Outer Hölder with conjugates `(e, e / (e - 1))` and induction hypothesis on `G`
    let q : ℝ := e / (e - 1)
    have hem1 : e - 1 = (d + 1 : ℝ) := by dsimp [e]; ring
    have hem1_pos : 0 < e - 1 := by rw [hem1]; positivity
    have hq_pos : 0 < q := div_pos he_pos hem1_pos
    have hpq : e.HolderConjugate q := Real.holderConjugate_iff.mpr
      ⟨he_gt1, by dsimp [q]; field_simp [he_pos.ne', hem1_pos.ne']; ring⟩
    have hmeas_f_last :
        Measurable fun x' : EuclideanSpace ℝ (Fin (d + 2)) ↦
          f (Fin.last (d + 2)) x' ^ (1 / e) :=
      (hf (Fin.last (d + 2))).pow_const (1 / e)
    have hmeas_G_prod :
        Measurable fun x' : EuclideanSpace ℝ (Fin (d + 2)) ↦
          ∏ i : Fin (d + 2), G i (loomisProj i x') ^ (1 / e) :=
      Finset.measurable_prod Finset.univ fun i _ ↦
        ((hG_meas i).comp (measurable_loomisProj i)).pow_const (1 / e)
    have houter := ENNReal.lintegral_mul_le_Lp_mul_Lq
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 2)))) hpq
      hmeas_f_last.aemeasurable hmeas_G_prod.aemeasurable
    have hih := loomisWhitney_lintegral d G hG_meas
    have hlhs_pow : ∀ x', (f (Fin.last (d + 2)) x' ^ (1 / e)) ^ e = f (Fin.last (d + 2)) x' :=
      fun x' ↦ by rw [← ENNReal.rpow_mul, one_div_mul_cancel he_pos.ne', ENNReal.rpow_one]
    have hrhs_pow : ∀ x', (∏ i : Fin (d + 2), G i (loomisProj i x') ^ (1 / e)) ^ q =
        ∏ i : Fin (d + 2), G i (loomisProj i x') ^ (1 / (d + 1 : ℝ)) := fun x' ↦ by
      rw [ennreal_prod_rpow _ _ hq_pos.le]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← ENNReal.rpow_mul]; congr 1
      dsimp [q]; rw [hem1]; field_simp [he_pos.ne', (show (d + 1 : ℝ) ≠ 0 by positivity)]
    have hstep2 : ∫⁻ x' : EuclideanSpace ℝ (Fin (d + 2)),
          f (Fin.last (d + 2)) x' ^ (1 / e) *
            ∏ i : Fin (d + 2), G i (loomisProj i x') ^ (1 / e) ≤
        ∏ j : Fin (d + 3), (∫⁻ y : EuclideanSpace ℝ (Fin (d + 2)), f j y) ^ (1 / e) := by
      rw [Fin.prod_univ_castSucc, mul_comm]
      calc ∫⁻ x', f (Fin.last (d + 2)) x' ^ (1 / e) *
              ∏ i : Fin (d + 2), G i (loomisProj i x') ^ (1 / e)
          ≤ (∫⁻ x', (f (Fin.last (d + 2)) x' ^ (1 / e)) ^ e) ^ (1 / e) *
              (∫⁻ x', (∏ i : Fin (d + 2), G i (loomisProj i x') ^ (1 / e)) ^ q) ^ (1 / q) := houter
        _ = (∫⁻ x', f (Fin.last (d + 2)) x') ^ (1 / e) *
              (∫⁻ x', ∏ i : Fin (d + 2), G i (loomisProj i x') ^ (1 / (d + 1 : ℝ))) ^ (1 / q) := by
            simp_rw [hlhs_pow, hrhs_pow]
        _ ≤ (∫⁻ x', f (Fin.last (d + 2)) x') ^ (1 / e) *
              (∏ i : Fin (d + 2), (∫⁻ u, G i u) ^ (1 / (d + 1 : ℝ))) ^ (1 / q) := by
            gcongr
        _ = (∫⁻ x', f (Fin.last (d + 2)) x') ^ (1 / e) *
              ∏ i : Fin (d + 2), (∫⁻ y, f i.castSucc y) ^ (1 / e) := by
            congr 1
            rw [ennreal_prod_rpow _ _ (by positivity)]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [hG_int i, ← ENNReal.rpow_mul]; congr 1
            dsimp [q]; rw [hem1]; field_simp [he_pos.ne', (show (d + 1 : ℝ) ≠ 0 by positivity)]
    simp only [he_eq]
    exact hstep1.trans hstep2

end LoomisWhitney

/-! ### Infinite Cylinders and Constant-Direction Affine Loomis–Whitney -/

section AffineLoomisWhitney

/-- Infinite closed Euclidean cylinder of radius `r` around the line `a + ℝ • v`. -/
def infTube {n : ℕ} (a v : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) | ∃ t : ℝ, ‖x - (a + t • v)‖ ≤ r}

/-- Definitional unfolding of `infTube a v r`. -/
lemma infTube_def {n : ℕ} (a v : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    infTube a v r = {x : EuclideanSpace ℝ (Fin n) | ∃ t : ℝ, ‖x - (a + t • v)‖ ≤ r} := rfl

/-- Membership characterization for `infTube a v r` as distance at most `r` to `a + ℝ • v`. -/
@[grind =]
lemma mem_infTube_iff {n : ℕ} {a v x : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    x ∈ infTube a v r ↔ ∃ t : ℝ, ‖x - (a + t • v)‖ ≤ r := Iff.rfl

/-- Orthogonal-projection characterization of `infTube a v r` for a unit vector `v`. -/
lemma mem_infTube_iff_of_norm_eq_one {n : ℕ} {a v x : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hv : ‖v‖ = 1) :
    x ∈ infTube a v r ↔ ‖(x - a) - ⟪x - a, v⟫ • v‖ ≤ r := by
  constructor
  · rintro ⟨t, ht⟩
    have hpyth : ‖x - (a + t • v)‖ ^ 2 =
        ‖(x - a) - ⟪x - a, v⟫ • v‖ ^ 2 + (⟪x - a, v⟫ - t) ^ 2 := by
      have hdecomp : x - (a + t • v) =
          ((x - a) - ⟪x - a, v⟫ • v) + (⟪x - a, v⟫ - t) • v := by
        rw [sub_smul]; abel
      have horth : ⟪(x - a) - ⟪x - a, v⟫ • v, (⟪x - a, v⟫ - t) • v⟫ = 0 := by
        rw [inner_smul_right]
        have h0 : ⟪(x - a) - ⟪x - a, v⟫ • v, v⟫ = 0 := by
          rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hv]
          simp
        rw [h0, mul_zero]
      rw [hdecomp, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, hv, mul_one,
        Real.norm_eq_abs, sq_abs]
    have hle : ‖(x - a) - ⟪x - a, v⟫ • v‖ ^ 2 ≤ r ^ 2 := by
      nlinarith [sq_nonneg (⟪x - a, v⟫ - t),
        pow_le_pow_left₀ (norm_nonneg _) ht 2]
    exact nonneg_le_nonneg_of_sq_le_sq ((norm_nonneg _).trans ht) (by linarith)
  · intro h
    refine ⟨⟪x - a, v⟫, ?_⟩
    simpa [sub_sub] using h

/-- Positive non-vacuity witness: the basepoint `a` lies in `infTube a v r` whenever `0 ≤ r`. -/
lemma self_mem_infTube {n : ℕ} (a v : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    a ∈ infTube a v r :=
  mem_infTube_iff.mpr ⟨0, by simpa using hr⟩

/-- Negative non-vacuity witness: in dimension `d + 2 ≥ 2`, every infinite cylinder `infTube a v r`
around a unit direction `v` misses at least one point of `ℝ^{d + 2}`. -/
lemma exists_not_mem_infTube {d : ℕ} (a v : EuclideanSpace ℝ (Fin (d + 2))) (hv : ‖v‖ = 1) (r : ℝ) :
    ∃ x : EuclideanSpace ℝ (Fin (d + 2)), x ∉ infTube a v r := by
  have hv_ne : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv; norm_num at hv
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 2))) := ℝ ∙ v
  have hfin_orth : 0 < Module.finrank ℝ Sᗮ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    have hS : Module.finrank ℝ S = 1 := finrank_span_singleton hv_ne
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 2 := by
      simp [finrank_euclideanSpace]
    omega
  have hne : Sᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hfin_orth
    exact lt_irrefl 0 hfin_orth
  obtain ⟨u, huS, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have huv : ⟪u, v⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp huS v (Submodule.mem_span_singleton_self v)
  let c : ℝ := (max r 0 + 1) / ‖u‖
  have hc_pos : 0 < c := div_pos (by positivity) (norm_pos_iff.mpr hu_ne)
  refine ⟨a + c • u, ?_⟩
  rw [mem_infTube_iff_of_norm_eq_one hv, add_sub_cancel_left, real_inner_smul_left, huv, mul_zero,
    zero_smul, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
  dsimp [c]
  rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu_ne)]
  linarith [le_max_left r 0]

/-- Every infinite cylinder `infTube a v r` around a unit direction `v` is closed. -/
lemma isClosed_infTube {n : ℕ} {a v : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hv : ‖v‖ = 1) :
    IsClosed (infTube a v r) := by
  have heq : infTube a v r =
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖(x - a) - ⟪x - a, v⟫ • v‖) ⁻¹' Set.Iic r := by
    ext x; exact mem_infTube_iff_of_norm_eq_one hv
  rw [heq]
  exact isClosed_Iic.preimage (by fun_prop)

/-- Every infinite cylinder `infTube a v r` around a unit direction `v` is measurable. -/
lemma measurableSet_infTube {n : ℕ} {a v : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hv : ‖v‖ = 1) :
    MeasurableSet (infTube a v r) :=
  (isClosed_infTube hv).measurableSet

/-- Monotonicity of `infTube a v r` in the cylinder radius `r`. -/
lemma infTube_mono {n : ℕ} {a v : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    infTube a v r₁ ⊆ infTube a v r₂ := fun _ ⟨t, ht⟩ ↦ ⟨t, ht.trans hr⟩

/-- Volume bound for a unit-length finite cylinder segment around a unit direction `v`:
`vol({x | ⟪x - a, v⟫ ∈ [0, 1] ∧ x ∈ infTube a v r}) ≤ ENNReal.ofReal ((2 * r) ^ (d + 1))`. -/
private lemma volume_unitCylinder_le {d : ℕ} (a v : EuclideanSpace ℝ (Fin (d + 2)))
    (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    volume {x : EuclideanSpace ℝ (Fin (d + 2)) |
      ⟪x - a, v⟫ ∈ Set.Icc (0 : ℝ) 1 ∧ x ∈ infTube a v r} ≤
      ENNReal.ofReal ((2 * r) ^ (d + 1)) := by
  -- Translate by `a`
  have htrans : volume {x : EuclideanSpace ℝ (Fin (d + 2)) |
        ⟪x - a, v⟫ ∈ Set.Icc (0 : ℝ) 1 ∧ x ∈ infTube a v r} =
      volume {y : EuclideanSpace ℝ (Fin (d + 2)) |
        ⟪y, v⟫ ∈ Set.Icc (0 : ℝ) 1 ∧ ‖y - ⟪y, v⟫ • v‖ ≤ r} := by
    have hpre : (fun y ↦ y + a) ⁻¹' {x | ⟪x - a, v⟫ ∈ Set.Icc (0 : ℝ) 1 ∧ x ∈ infTube a v r} =
        {y | ⟪y, v⟫ ∈ Set.Icc (0 : ℝ) 1 ∧ ‖y - ⟪y, v⟫ • v‖ ≤ r} := by
      ext y; simp [mem_infTube_iff_of_norm_eq_one hv]
    rw [← hpre, measure_preimage_add_right]
  rw [htrans]
  -- Pick an orthonormal basis whose last vector is `v`
  have hv_ne : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv; norm_num at hv
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 2))) := ℝ ∙ v
  have hfin_orth : Module.finrank ℝ Sᗮ = d + 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    have hS : Module.finrank ℝ S = 1 := finrank_span_singleton hv_ne
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 2 := by
      simp [finrank_euclideanSpace]
    omega
  let b_orth : OrthonormalBasis (Fin (d + 1)) ℝ Sᗮ := stdOrthonormalBasis ℝ Sᗮ |>.reindex
    (Fintype.equivOfCardEq (by simp [hfin_orth]))
  let b_fun : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 2)) :=
    Fin.snoc (fun i : Fin (d + 1) ↦ (b_orth i : EuclideanSpace ℝ (Fin (d + 2)))) v
  have hb_ortho : Orthonormal ℝ b_fun := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [b_fun, hv]
    · simp only [b_fun, Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last j').symm,
        ↓reduceIte]
      have hmem : (b_orth j' : EuclideanSpace ℝ (Fin (d + 2))) ∈ Sᗮ := (b_orth j').property
      exact (Submodule.mem_orthogonal _ _).mp hmem v (Submodule.mem_span_singleton_self v)
    · simp only [b_fun, Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_ne_last i', ↓reduceIte]
      have hmem : (b_orth i' : EuclideanSpace ℝ (Fin (d + 2))) ∈ Sᗮ := (b_orth i').property
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hmem v (Submodule.mem_span_singleton_self v)
    · simp only [b_fun, Fin.snoc_castSucc, Fin.castSucc_inj]
      simpa using (orthonormal_iff_ite.mp b_orth.orthonormal i' j')
  let b : OrthonormalBasis (Fin (d + 2)) ℝ (EuclideanSpace ℝ (Fin (d + 2))) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hb_ortho (by
      rw [Submodule.eq_bot_iff]; intro x hx
      have hx_eq := (Submodule.mem_orthogonal _ _).mp hx
      have hxv : ⟪x, v⟫ = 0 := by
        rw [real_inner_comm]
        exact hx_eq v (Submodule.subset_span ⟨Fin.last (d + 1), by simp [b_fun]⟩)
      have hxS : x ∈ Sᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
        rw [inner_smul_left, real_inner_comm, hxv]; simp
      have hrepr := b_orth.sum_repr ⟨x, hxS⟩
      have h0 : ∀ i : Fin (d + 1), b_orth.repr ⟨x, hxS⟩ i = 0 := fun i ↦ by
        rw [b_orth.repr_apply_apply]
        change ⟪(b_orth i : EuclideanSpace ℝ (Fin (d + 2))), x⟫ = 0
        exact hx_eq _ (Submodule.subset_span ⟨i.castSucc, by simp [b_fun]⟩)
      have : (⟨x, hxS⟩ : Sᗮ) = 0 := by rw [← hrepr]; simp [h0]
      exact congrArg Subtype.val this)
  have hmp_symm : MeasurePreserving b.repr.symm volume volume := b.repr.symm.measurePreserving
  have hmeas_set : MeasurableSet {y : EuclideanSpace ℝ (Fin (d + 2)) |
      ⟪y, v⟫ ∈ Set.Icc (0 : ℝ) 1 ∧ ‖y - ⟪y, v⟫ • v‖ ≤ r} :=
    (isClosed_Icc.preimage (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin (d + 2)) ↦
      ⟪y, v⟫)).measurableSet.inter
      (isClosed_Iic.preimage (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin (d + 2)) ↦
        ‖y - ⟪y, v⟫ • v‖)).measurableSet
  have hvol_eq : volume {y : EuclideanSpace ℝ (Fin (d + 2)) |
        ⟪y, v⟫ ∈ Set.Icc (0 : ℝ) 1 ∧ ‖y - ⟪y, v⟫ • v‖ ≤ r} =
      volume (b.repr.symm ⁻¹' {y | ⟪y, v⟫ ∈ Set.Icc (0 : ℝ) 1 ∧ ‖y - ⟪y, v⟫ • v‖ ≤ r}) :=
    (hmp_symm.measure_preimage hmeas_set.nullMeasurableSet).symm
  have hsub : b.repr.symm ⁻¹' {y | ⟪y, v⟫ ∈ Set.Icc (0 : ℝ) 1 ∧ ‖y - ⟪y, v⟫ • v‖ ≤ r} ⊆
      (@WithLp.toLp 2 (Fin (d + 2) → ℝ)) ''
        (Set.univ.pi fun k : Fin (d + 2) ↦
          if k = Fin.last (d + 1) then Set.Icc (0 : ℝ) 1 else Set.Icc (-r) r) := by
    intro z hz
    refine ⟨z.ofLp, ?_, rfl⟩
    intro k _
    have hinner : ⟪b.repr.symm z, v⟫ = z (Fin.last (d + 1)) := by
      have hv_eq : v = b (Fin.last (d + 1)) := by simp [b, b_fun]
      rw [hv_eq, real_inner_comm, ← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    by_cases hk : k = Fin.last (d + 1)
    · subst hk; simpa [hinner] using hz.1
    · simp only [hk, ↓reduceIte, Set.mem_Icc, ← abs_le]
      have hcoord : |z k| ≤ ‖b.repr.symm z - ⟪b.repr.symm z, v⟫ • v‖ := by
        have hrepr_sub : b.repr (b.repr.symm z - ⟪b.repr.symm z, v⟫ • v) k = z k := by
          rw [map_sub, map_smul, LinearIsometryEquiv.apply_symm_apply]
          have hv_eq : v = b (Fin.last (d + 1)) := by simp [b, b_fun]
          rw [hv_eq, b.repr_self, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
            PiLp.single_apply, ite_eq_right_iff.mpr (fun h ↦ (hk h).elim), smul_zero, sub_zero]
        calc |z k| = |b.repr (b.repr.symm z - ⟪b.repr.symm z, v⟫ • v) k| := by rw [hrepr_sub]
          _ ≤ ‖b.repr (b.repr.symm z - ⟪b.repr.symm z, v⟫ • v)‖ := by
              simpa [Real.norm_eq_abs] using
                PiLp.norm_apply_le (b.repr (b.repr.symm z - ⟪b.repr.symm z, v⟫ • v)) k
          _ = ‖b.repr.symm z - ⟪b.repr.symm z, v⟫ • v‖ := b.repr.norm_map _
      exact hcoord.trans hz.2
  have hbox : volume ((@WithLp.toLp 2 (Fin (d + 2) → ℝ)) ''
        (Set.univ.pi fun k : Fin (d + 2) ↦
          if k = Fin.last (d + 1) then Set.Icc (0 : ℝ) 1 else Set.Icc (-r) r)) =
      ENNReal.ofReal ((2 * r) ^ (d + 1)) := by
    let B_pi : Set (Fin (d + 2) → ℝ) := Set.univ.pi fun k : Fin (d + 2) ↦
      if k = Fin.last (d + 1) then Set.Icc (0 : ℝ) 1 else Set.Icc (-r) r
    have hmeas_Bpi : MeasurableSet B_pi :=
      MeasurableSet.univ_pi fun k ↦ by split_ifs <;> exact measurableSet_Icc
    have hmeas_img : MeasurableSet ((@WithLp.toLp 2 (Fin (d + 2) → ℝ)) '' B_pi) :=
      (MeasurableEquiv.toLp 2 (Fin (d + 2) → ℝ)).measurableSet_image.mpr hmeas_Bpi
    change volume ((@WithLp.toLp 2 (Fin (d + 2) → ℝ)) '' B_pi) = _
    rw [← (PiLp.volume_preserving_toLp (Fin (d + 2))).measure_preimage hmeas_img.nullMeasurableSet,
      Set.preimage_image_eq _ (WithLp.toLp_injective 2)]
    dsimp [B_pi]
    rw [volume_pi_pi, Fin.prod_univ_castSucc]
    simp only [↓reduceIte, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
    have hprod : ∏ i : Fin (d + 1),
        volume (if i.castSucc = Fin.last (d + 1) then Set.Icc (0 : ℝ) 1 else Set.Icc (-r) r) =
        ENNReal.ofReal ((2 * r) ^ (d + 1)) := by
      rw [ENNReal.ofReal_pow (by positivity)]
      calc ∏ i : Fin (d + 1),
            volume (if i.castSucc = Fin.last (d + 1) then Set.Icc (0 : ℝ) 1 else Set.Icc (-r) r)
          = ∏ _ : Fin (d + 1), ENNReal.ofReal (2 * r) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [ite_eq_right_iff.mpr (fun h ↦ (Fin.castSucc_ne_last i h).elim), Real.volume_Icc]
            congr 1; ring
        _ = ENNReal.ofReal (2 * r) ^ (d + 1) := by simp
    exact hprod
  rw [hvol_eq]
  exact (measure_mono hsub).trans_eq hbox

/-- Constant-direction affine Loomis–Whitney inequality for infinite cylinders parallel to
transverse unit vectors `e : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 2))`. -/
theorem affineLoomisWhitney_infTube {d : ℕ}
    (e : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 2))) (he : ∀ j, ‖e j‖ = 1)
    {ν r : ℝ} (hν : 0 < ν) (hr : 0 ≤ r)
    (hdet : ν ≤ |(Matrix.of fun i j ↦ e j i).det|)
    {ι : Fin (d + 2) → Type*} [∀ j, Fintype (ι j)]
    (a : ∀ j, ι j → EuclideanSpace ℝ (Fin (d + 2)))
    (w : ∀ j, ι j → ℝ≥0∞) :
    ∫⁻ x : EuclideanSpace ℝ (Fin (d + 2)),
      ∏ j : Fin (d + 2),
        (∑ k : ι j, w j k * (infTube (a j k) (e j) r).indicator 1 x) ^
          (1 / (d + 1 : ℝ)) ≤
      ENNReal.ofReal (ν ^ (-(1 / (d + 1 : ℝ))) *
          ((2 * r) ^ (d + 1)) ^ ((d + 2 : ℝ) / (d + 1 : ℝ))) *
        ∏ j : Fin (d + 2), (∑ k : ι j, w j k) ^ (1 / (d + 1 : ℝ)) := by
  -- Define linear map `A y = ∑ j, y j • e j`
  let M : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ := Matrix.of fun i j ↦ e j i
  let A : EuclideanSpace ℝ (Fin (d + 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
    { toFun := fun y ↦ ∑ j : Fin (d + 2), y j • e j,
      map_add' := fun y₁ y₂ ↦ by
        simp_rw [WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib],
      map_smul' := fun c y ↦ by
        simp_rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
          RingHom.id_apply] }
  have hAe : ∀ j, A (EuclideanSpace.single j 1) = e j := fun j ↦ by
    change ∑ l : Fin (d + 2), (EuclideanSpace.single j (1 : ℝ)) l • e l = e j
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hA_det : LinearMap.det A = M.det := by
    let b := EuclideanSpace.basisFun (Fin (d + 2)) ℝ
    rw [← LinearMap.det_toMatrix b.toBasis A]
    congr 1; ext i j
    rw [LinearMap.toMatrix_apply]
    simp [b, M, hAe j]
  have hdet_ne : LinearMap.det A ≠ 0 := by
    rw [hA_det]; intro h0; rw [h0, abs_zero] at hdet; linarith
  have hA_map : Measure.map A volume = ENNReal.ofReal |(LinearMap.det A)⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne
  -- Change variables `x = A y`
  have hmeas_integrand : Measurable fun x : EuclideanSpace ℝ (Fin (d + 2)) ↦
      ∏ j : Fin (d + 2),
        (∑ k : ι j, w j k * (infTube (a j k) (e j) r).indicator 1 x) ^ (1 / (d + 1 : ℝ)) := by
    refine Finset.measurable_prod _ fun j _ ↦ ?_
    refine (Finset.measurable_sum _ fun k _ ↦ ?_).pow_const _
    exact measurable_const.mul (measurable_const.indicator (measurableSet_infTube (he j)))
  have hcov : ∫⁻ x : EuclideanSpace ℝ (Fin (d + 2)),
        ∏ j : Fin (d + 2),
          (∑ k : ι j, w j k * (infTube (a j k) (e j) r).indicator 1 x) ^ (1 / (d + 1 : ℝ)) =
      ENNReal.ofReal |LinearMap.det A| *
        ∫⁻ y : EuclideanSpace ℝ (Fin (d + 2)),
          ∏ j : Fin (d + 2),
            (∑ k : ι j, w j k * (infTube (a j k) (e j) r).indicator 1 (A y)) ^
              (1 / (d + 1 : ℝ)) := by
    have hmap_int := lintegral_map (μ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 2)))))
      hmeas_integrand A.continuous_of_finiteDimensional.measurable
    rw [hA_map, lintegral_smul_measure, smul_eq_mul] at hmap_int
    have hdet_pos : 0 < |LinearMap.det A| := abs_pos.mpr hdet_ne
    calc ∫⁻ x, ∏ j, (∑ k, w j k * (infTube (a j k) (e j) r).indicator 1 x) ^ (1 / (d + 1 : ℝ))
        = ENNReal.ofReal |LinearMap.det A| *
            (ENNReal.ofReal |(LinearMap.det A)⁻¹| *
              ∫⁻ x, ∏ j, (∑ k, w j k * (infTube (a j k) (e j) r).indicator 1 x) ^
                (1 / (d + 1 : ℝ))) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv,
            mul_inv_cancel₀ hdet_pos.ne', ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal |LinearMap.det A| *
            ∫⁻ y, ∏ j, (∑ k, w j k * (infTube (a j k) (e j) r).indicator 1 (A y)) ^
              (1 / (d + 1 : ℝ)) := by
          rw [hmap_int]
  -- Each pulled-back cylinder indicator depends only on `loomisProj j y`
  let crossSec : ∀ (j : Fin (d + 2)) (k : ι j), Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    fun j k ↦ {u | A (loomisInsert j (u, 0)) ∈ infTube (a j k) (e j) r}
  have hcross_iff : ∀ (j : Fin (d + 2)) (k : ι j) (y : EuclideanSpace ℝ (Fin (d + 2))),
      A y ∈ infTube (a j k) (e j) r ↔ loomisProj j y ∈ crossSec j k := fun j k y ↦ by
    have hy_decomp :
        y = loomisInsert j (loomisProj j y, 0) + (y j) • EuclideanSpace.single j 1 := by
      ext l
      refine Fin.succAboveCases j ?_ ?_ l
      · simp [loomisInsert]
      · intro i; simp [loomisInsert, loomisProj]
    have hAy : A y = A (loomisInsert j (loomisProj j y, 0)) + (y j) • e j := by
      conv_lhs => rw [hy_decomp]
      rw [map_add, map_smul, hAe j]
    simp only [crossSec, Set.mem_ofPred_eq, mem_infTube_iff, hAy]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨t - y j, ?_⟩
      convert ht using 2; rw [sub_smul]; abel
    · rintro ⟨t, ht⟩
      refine ⟨t + y j, ?_⟩
      convert ht using 2; rw [add_smul]; abel
  have hcross_meas : ∀ (j : Fin (d + 2)) (k : ι j), MeasurableSet (crossSec j k) := fun j k ↦
    (measurableSet_infTube (he j)).preimage
      (A.continuous_of_finiteDimensional.measurable.comp
        ((measurePreserving_loomisInsert j).measurable.comp
          (measurable_id.prodMk measurable_const)))
  -- Exact cross-section volume bound `volume (crossSec j k) ≤ |det A|⁻¹ * (2r)^{d+1}`
  have hcross_vol : ∀ (j : Fin (d + 2)) (k : ι j),
      volume (crossSec j k) ≤
        ENNReal.ofReal |(LinearMap.det A)⁻¹| * ENNReal.ofReal ((2 * r) ^ (d + 1)) := fun j k ↦ by
    let S_unit : Set (EuclideanSpace ℝ (Fin (d + 2))) :=
      {x | ⟪x - a j k, e j⟫ ∈ Set.Icc (0 : ℝ) 1 ∧ x ∈ infTube (a j k) (e j) r}
    have hpre_vol : volume (A ⁻¹' S_unit) =
        ENNReal.ofReal |(LinearMap.det A)⁻¹| * volume S_unit :=
      Measure.addHaar_preimage_linearMap volume hdet_ne S_unit
    have hpre_eq_cross : volume (A ⁻¹' S_unit) = volume (crossSec j k) := by
      have hmp := measurePreserving_loomisInsert (d := d) j
      have hS_meas : MeasurableSet (A ⁻¹' S_unit) :=
        ((isClosed_Icc.preimage ((continuous_id.sub continuous_const).inner
          continuous_const)).measurableSet.inter (measurableSet_infTube (he j))).preimage
          A.continuous_of_finiteDimensional.measurable
      rw [← hmp.measure_preimage hS_meas.nullMeasurableSet,
        Measure.prod_apply (hS_meas.preimage hmp.measurable)]
      have hfiber : ∀ u : EuclideanSpace ℝ (Fin (d + 1)),
          volume (Prod.mk u ⁻¹' (loomisInsert j ⁻¹' (A ⁻¹' S_unit))) =
            (crossSec j k).indicator 1 u := fun u ↦ by
        have hAu : ∀ t : ℝ, A (loomisInsert j (u, t)) =
            A (loomisInsert j (u, 0)) + t • e j := fun t ↦ by
          have hdecomp : loomisInsert j (u, t) =
              loomisInsert j (u, 0) + t • EuclideanSpace.single j 1 := by
            ext l; refine Fin.succAboveCases j ?_ ?_ l
            · simp [loomisInsert]
            · intro i; simp [loomisInsert]
          rw [hdecomp, map_add, map_smul, hAe j]
        have hinner : ∀ t : ℝ, ⟪A (loomisInsert j (u, t)) - a j k, e j⟫ =
            ⟪A (loomisInsert j (u, 0)) - a j k, e j⟫ + t := fun t ↦ by
          rw [hAu t, add_sub_right_comm, inner_add_left, inner_smul_left,
            real_inner_self_eq_norm_sq, he j]; simp
        by_cases hu : u ∈ crossSec j k
        · rw [Set.indicator_of_mem hu, Pi.one_apply]
          let c₀ : ℝ := ⟪A (loomisInsert j (u, 0)) - a j k, e j⟫
          have hset : Prod.mk u ⁻¹' (loomisInsert j ⁻¹' (A ⁻¹' S_unit)) =
              Set.Icc (-c₀) (1 - c₀) := by
            ext t
            simp only [Set.mem_preimage, S_unit, Set.mem_ofPred_eq, hinner t, Set.mem_Icc]
            have hmem_t : A (loomisInsert j (u, t)) ∈ infTube (a j k) (e j) r := by
              rw [hcross_iff j k, loomisProj_loomisInsert]; exact hu
            rw [and_iff_left hmem_t]
            constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
          rw [hset, Real.volume_Icc]; simp
        · rw [Set.indicator_of_notMem hu]
          have hset : Prod.mk u ⁻¹' (loomisInsert j ⁻¹' (A ⁻¹' S_unit)) = ∅ := by
            ext t; simp only [Set.mem_preimage, S_unit, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false, not_and]
            intro _ ht
            exact hu (by simpa [hcross_iff j k] using ht)
          rw [hset, measure_empty]
      simp_rw [hfiber]
      rw [lintegral_indicator_one (hcross_meas j k)]
    rw [← hpre_eq_cross, hpre_vol]
    exact mul_le_mul_right (volume_unitCylinder_le (a j k) (e j) (he j) hr) _
  -- Apply Loomis–Whitney to the pulled-back functions
  let F : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ≥0∞ :=
    fun j u ↦ ∑ k : ι j, w j k * (crossSec j k).indicator 1 u
  have hF_meas : ∀ j, Measurable (F j) := fun j ↦
    Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul (measurable_const.indicator (hcross_meas j k))
  have hF_eq : ∀ (y : EuclideanSpace ℝ (Fin (d + 2))) (j : Fin (d + 2)),
      ∑ k : ι j, w j k * (infTube (a j k) (e j) r).indicator 1 (A y) =
        F j (loomisProj j y) := fun y j ↦ by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    by_cases hmem : A y ∈ infTube (a j k) (e j) r
    · simp [Set.indicator_of_mem hmem, Set.indicator_of_mem ((hcross_iff j k y).mp hmem)]
    · simp [Set.indicator_of_notMem hmem,
        Set.indicator_of_notMem (mt (hcross_iff j k y).mpr hmem)]
  have hF_int : ∀ j : Fin (d + 2),
      ∫⁻ u : EuclideanSpace ℝ (Fin (d + 1)), F j u ≤
        ENNReal.ofReal |(LinearMap.det A)⁻¹| * ENNReal.ofReal ((2 * r) ^ (d + 1)) *
          ∑ k : ι j, w j k := fun j ↦ by
    dsimp [F]
    have hmeas_term : ∀ k ∈ (Finset.univ : Finset (ι j)),
        Measurable fun u : EuclideanSpace ℝ (Fin (d + 1)) ↦
          w j k * (crossSec j k).indicator 1 u :=
      fun k _ ↦ measurable_const.mul (measurable_const.indicator (hcross_meas j k))
    rw [lintegral_finsetSum Finset.univ hmeas_term]
    calc ∑ k : ι j, ∫⁻ u, w j k * (crossSec j k).indicator 1 u
        = ∑ k : ι j, w j k * volume (crossSec j k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hmeas_ind :
              Measurable ((crossSec j k).indicator (1 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ≥0∞)) :=
            measurable_const.indicator (hcross_meas j k)
          rw [lintegral_const_mul _ hmeas_ind, lintegral_indicator_one (hcross_meas j k)]
      _ ≤ ∑ k : ι j, w j k *
            (ENNReal.ofReal |(LinearMap.det A)⁻¹| * ENNReal.ofReal ((2 * r) ^ (d + 1))) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_right (hcross_vol j k) _
      _ = ENNReal.ofReal |(LinearMap.det A)⁻¹| * ENNReal.ofReal ((2 * r) ^ (d + 1)) *
            ∑ k : ι j, w j k := by
          rw [← Finset.sum_mul, mul_comm]
  have hlw := loomisWhitney_lintegral d F hF_meas
  rw [hcov]
  simp_rw [hF_eq]
  have hdet_pos : 0 < |LinearMap.det A| := abs_pos.mpr hdet_ne
  have hdet_ge : ν ≤ |LinearMap.det A| := hA_det ▸ hdet
  have hconst_le :
      ENNReal.ofReal |LinearMap.det A| *
        (ENNReal.ofReal |(LinearMap.det A)⁻¹| * ENNReal.ofReal ((2 * r) ^ (d + 1))) ^
          ((d + 2 : ℝ) / (d + 1 : ℝ)) ≤
      ENNReal.ofReal (ν ^ (-(1 / (d + 1 : ℝ))) *
          ((2 * r) ^ (d + 1)) ^ ((d + 2 : ℝ) / (d + 1 : ℝ))) := by
    have hnn1 : 0 ≤ |(LinearMap.det A)⁻¹| := abs_nonneg _
    have hnn2 : 0 ≤ (2 * r) ^ (d + 1) := by positivity
    rw [← ENNReal.ofReal_mul hnn1, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hnn1 hnn2)
        (by positivity),
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow hnn1 hnn2, abs_inv, Real.inv_rpow hdet_pos.le, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hnn2 _)
    calc |LinearMap.det A| * (|LinearMap.det A| ^ ((d + 2 : ℝ) / (d + 1 : ℝ)))⁻¹
        = |LinearMap.det A| ^ (1 : ℝ) * |LinearMap.det A| ^ (-((d + 2 : ℝ) / (d + 1 : ℝ))) := by
          rw [Real.rpow_one, Real.rpow_neg hdet_pos.le]
      _ = |LinearMap.det A| ^ (1 + -((d + 2 : ℝ) / (d + 1 : ℝ))) :=
          (Real.rpow_add hdet_pos _ _).symm
      _ = |LinearMap.det A| ^ (-(1 / (d + 1 : ℝ))) := by
          congr 1; field_simp [(show (d + 1 : ℝ) ≠ 0 by positivity)]; ring
      _ ≤ ν ^ (-(1 / (d + 1 : ℝ))) :=
          Real.rpow_le_rpow_of_nonpos hν hdet_ge (by norm_num; positivity)
  let c_vol : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det A)⁻¹| * ENNReal.ofReal ((2 * r) ^ (d + 1))
  calc ENNReal.ofReal |LinearMap.det A| *
          ∫⁻ y, ∏ j : Fin (d + 2), F j (loomisProj j y) ^ (1 / (d + 1 : ℝ))
      ≤ ENNReal.ofReal |LinearMap.det A| *
          ∏ j : Fin (d + 2), (∫⁻ u, F j u) ^ (1 / (d + 1 : ℝ)) := by gcongr
    _ ≤ ENNReal.ofReal |LinearMap.det A| *
          ∏ j : Fin (d + 2), (c_vol * ∑ k : ι j, w j k) ^ (1 / (d + 1 : ℝ)) := by
        gcongr with j; exact hF_int j
    _ = ENNReal.ofReal |LinearMap.det A| *
          c_vol ^ ((d + 2 : ℝ) / (d + 1 : ℝ)) *
          ∏ j : Fin (d + 2), (∑ k : ι j, w j k) ^ (1 / (d + 1 : ℝ)) := by
        have hsplit : ∀ j : Fin (d + 2),
            (c_vol * ∑ k : ι j, w j k) ^ (1 / (d + 1 : ℝ)) =
              c_vol ^ (1 / (d + 1 : ℝ)) * (∑ k : ι j, w j k) ^ (1 / (d + 1 : ℝ)) :=
          fun j ↦ ENNReal.mul_rpow_of_nonneg c_vol _ (by positivity)
        simp_rw [hsplit]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_assoc]
        congr 3; push_cast; ring
    _ ≤ ENNReal.ofReal (ν ^ (-(1 / (d + 1 : ℝ))) *
            ((2 * r) ^ (d + 1)) ^ ((d + 2 : ℝ) / (d + 1 : ℝ))) *
          ∏ j : Fin (d + 2), (∑ k : ι j, w j k) ^ (1 / (d + 1 : ℝ)) := by
        gcongr

end AffineLoomisWhitney

end MeasureTheory
