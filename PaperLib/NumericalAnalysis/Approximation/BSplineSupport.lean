module

public import PaperLib.NumericalAnalysis.Approximation.BSplineCalculus
public import PaperLib.NumericalAnalysis.Approximation.KnotVector

/-!
# Open-Support Positivity, Finite Clamped Knot Vectors, and Occurrence Subsequences

Open-support positivity, pointwise continuity, finite clamped knot vectors, collocation matrices,
affine reparametrization equivariance, and clamped occurrence subsequences for Cox–de Boor
B-splines:

1. **Open-support positivity & continuity (`k : ℕ → ℝ`)**: `BSpline.basis_eval_knot_of_mult`,
   `BSpline.basis_pos_of_mem_Ioo`, `BSpline.basis_eval_left_eq_zero_of_lt`,
   `BSpline.basis_pos_iff_mem_Ioo`, and `BSpline.continuousAt_basis_of_knotCountIn_le`.
2. **Finite clamped knot vectors, spline space & collocation matrix**: `BSpline.extendFinSeq`,
   `BSpline.toZKnot`, `BSpline.IsClampedFinKnot`, `BSpline.finKnotMult`,
   `BSpline.HasInteriorMultLe`, `BSpline.finClampedBasis`, `BSpline.finClampedSplineSpace`,
   `BSpline.finCollocationMatrix`, endpoint interpolation, partition of unity, open-support
   positivity and continuity on `Set.Icc a b`, and affine reparametrization equivariance.
3. **Clamped occurrence subsequences (`BSpline.IsOccurrenceSubseq`, `BSpline.IsClampedSubseq`)**:
   multiplicity characterization (`BSpline.isOccurrenceSubseq_iff_forall_finKnotMult_le`),
   index pinning, clamped subsequence equivalence (`BSpline.isClampedSubseq_iff_exists_strictMono`),
   and non-vacuity and sharpness witnesses.

## Main declarations

* `BSpline.basis_eval_knot_of_mult`, `BSpline.basis_pos_of_mem_Ioo`,
  `BSpline.basis_eval_left_eq_zero_of_lt`, `BSpline.basis_pos_iff_mem_Ioo`,
  `BSpline.continuousAt_basis_of_knotCountIn_le`
* `BSpline.extendFinSeq`, `BSpline.toZKnot`, `BSpline.zBasis_toZKnot_eq_basis`,
  `BSpline.IsClampedFinKnot`, `BSpline.isClampedKnotVector_toZKnot_iff`, `BSpline.finKnotMult`,
  `BSpline.HasInteriorMultLe`, `BSpline.finClampedBasis`, `BSpline.finClampedSplineSpace`,
  `BSpline.finCollocationMatrix`, `BSpline.finClampedBasis_pos_iff_of_mem_Ioo`,
  `BSpline.continuousOn_finClampedBasis`, `BSpline.finClampedBasis_affine`
* `BSpline.IsOccurrenceSubseq`, `BSpline.IsClampedSubseq`,
  `BSpline.isOccurrenceSubseq_iff_forall_finKnotMult_le`,
  `BSpline.isClampedSubseq_iff_exists_strictMono`,
  `BSpline.exists_clamped_subseq_support_witness`,
  `BSpline.exists_not_continuousOn_finClampedBasis_of_mult_gt`

## References

* Shutao Tang, Zixuan Zhao, *A note on the rectangular Schoenberg-Whitney theorem for clamped
  B-splines*, arXiv:2610.24425 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BSpline

/-! ### 1. Cox–de Boor Open-Support Positivity and Pointwise Continuity -/

/-- Interpolatory evaluation at a knot of multiplicity `p + 1`: if `k` is monotone, `k j = τ` for
all `j ∈ Finset.Icc i (i + p)`, and `τ < k (i + p + 1)`, then `BSpline.basis k p i τ = 1`. -/
theorem basis_eval_knot_of_mult {k : ℕ → ℝ} (hk : Monotone k) {p i : ℕ} {τ : ℝ}
    (hmult : ∀ j ∈ Finset.Icc i (i + p), k j = τ) (hlt : τ < k (i + p + 1)) :
    basis k p i τ = 1 := by
  induction p generalizing i with
  | zero =>
    rw [basis_zero_apply, ite_eq_left ⟨(hmult i (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).le, hlt⟩]
  | succ p ih =>
    have hkip : k (i + p + 1) = τ := hmult (i + p + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hki1 : k (i + 1) = τ := hmult (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hb0 : basis k p i τ = 0 := basis_eq_zero_of_le hk hkip.le
    have hb1 : basis k p (i + 1) τ = 1 := ih (fun j hj ↦ hmult j
      (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
        by have := (Finset.mem_Icc.mp hj).2; omega⟩))
      (by simpa [Nat.add_assoc, Nat.add_left_comm] using hlt)
    have hlt2 : k (i + 1) < k (i + p + 2) := by rw [hki1]; simpa [Nat.add_assoc] using hlt
    rw [basis_succ_apply, hb0, mul_zero, ite_self, zero_add, ite_eq_right (ne_of_gt hlt2),
      hki1, div_self (sub_ne_zero.mpr (ne_of_gt (hki1 ▸ hlt2))), hb1, mul_one]

/-- **Open-support positivity of Cox–de Boor B-splines**: on any monotone knot sequence `k`,
`0 < BSpline.basis k p i x` for every `x ∈ Set.Ioo (k i) (k (i + p + 1))`. -/
theorem basis_pos_of_mem_Ioo {k : ℕ → ℝ} (hk : Monotone k) {p i : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo (k i) (k (i + p + 1))) : 0 < basis k p i x := by
  induction p generalizing i with
  | zero => rw [basis_zero_apply, ite_eq_left ⟨hx.1.le, hx.2⟩]; exact zero_lt_one
  | succ p ih =>
    have hx2 : x < k (i + p + 2) := by simpa [Nat.add_assoc] using hx.2
    rw [basis_succ_apply]
    have hL_nn : 0 ≤ (if k (i + p + 1) = k i then 0
        else (x - k i) / (k (i + p + 1) - k i) * basis k p i x) := by
      split_ifs with heq <;> [exact le_rfl; exact mul_nonneg (div_nonneg (sub_nonneg.mpr hx.1.le)
        (sub_pos.mpr (lt_of_le_of_ne (hk (by omega)) (Ne.symm heq))).le) (basis_nonneg hk p i x)]
    have hR_nn : 0 ≤ (if k (i + p + 2) = k (i + 1) then 0
        else (k (i + p + 2) - x) / (k (i + p + 2) - k (i + 1)) * basis k p (i + 1) x) := by
      split_ifs with heq <;> [exact le_rfl; exact mul_nonneg (div_nonneg (sub_nonneg.mpr hx2.le)
        (sub_pos.mpr (lt_of_le_of_ne (hk (by omega)) (Ne.symm heq))).le)
        (basis_nonneg hk p (i + 1) x)]
    rcases lt_or_ge x (k (i + p + 1)) with hlt | hge
    · rw [ite_eq_right (ne_of_gt (hx.1.trans hlt))]
      linarith [mul_pos (div_pos (sub_pos.mpr hx.1) (sub_pos.mpr (hx.1.trans hlt)))
        (ih ⟨hx.1, hlt⟩)]
    · rcases lt_or_ge (k (i + 1)) x with hlt1 | hge1
      · rw [ite_eq_right (ne_of_gt (hlt1.trans hx2))]
        linarith [mul_pos (div_pos (sub_pos.mpr hx2) (sub_pos.mpr (hlt1.trans hx2)))
          (ih (i := i + 1) ⟨hlt1, by simpa [Nat.add_assoc, Nat.add_left_comm] using hx2⟩)]
      · have hmult : ∀ j ∈ Finset.Icc (i + 1) (i + 1 + p), k j = x := fun j hj ↦ by
          rw [Finset.mem_Icc] at hj
          exact le_antisymm ((hk (by omega : j ≤ i + p + 1)).trans hge) (hge1.trans (hk hj.1))
        have hb1 : basis k p (i + 1) x = 1 := basis_eval_knot_of_mult hk hmult
          (by simpa [Nat.add_assoc, Nat.add_left_comm] using hx2)
        have hlt2 : k (i + 1) < k (i + p + 2) :=
          (hmult (i + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).symm ▸ hx2
        rw [ite_eq_right (ne_of_gt hlt2), hb1, mul_one]
        linarith [div_pos (sub_pos.mpr hx2) (sub_pos.mpr hlt2)]

/-- Left-endpoint vanishing for positive degree: if `k` is monotone, `1 ≤ p`, and
`k i < k (i + p)`, then `BSpline.basis k p i (k i) = 0`. -/
theorem basis_eval_left_eq_zero_of_lt {k : ℕ → ℝ} (hk : Monotone k) {p i : ℕ}
    (hp : 1 ≤ p) (hlt : k i < k (i + p)) : basis k p i (k i) = 0 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  induction q generalizing i with
  | zero =>
    rw [basis_succ_apply, sub_self, zero_div, zero_mul, ite_self, zero_add,
      basis_eq_zero_of_lt hk (by simpa using hlt), mul_zero, ite_self]
  | succ q ih =>
    rw [basis_succ_apply, sub_self, zero_div, zero_mul, ite_self, zero_add]
    rcases lt_or_eq_of_le (hk (Nat.le_succ i)) with hstep | heq
    · rw [basis_eq_zero_of_lt hk hstep, mul_zero, ite_self]
    · have hlt' : k (i + 1) < k (i + 1 + (q + 1)) := by
        rw [← heq]; simpa [Nat.add_assoc, Nat.add_left_comm] using hlt
      rw [heq, ih (Nat.succ_pos _) hlt', mul_zero, ite_self]

/-- **Open-support characterization of Cox–de Boor B-splines**: when `k` is monotone, `1 ≤ p`,
and `k i < k (i + p)`, `0 < BSpline.basis k p i x` iff `x ∈ Set.Ioo (k i) (k (i + p + 1))`. -/
theorem basis_pos_iff_mem_Ioo {k : ℕ → ℝ} (hk : Monotone k) {p i : ℕ} (hp : 1 ≤ p)
    (hlt : k i < k (i + p)) {x : ℝ} :
    0 < basis k p i x ↔ x ∈ Set.Ioo (k i) (k (i + p + 1)) := by
  refine ⟨fun hpos ↦ ?_, basis_pos_of_mem_Ioo hk⟩
  have hmem := mem_Ico_of_basis_ne_zero hk (ne_of_gt hpos)
  exact ⟨lt_of_le_of_ne hmem.1 fun h ↦ absurd (h ▸ basis_eval_left_eq_zero_of_lt hk hp hlt)
    (ne_of_gt hpos), hmem.2⟩

private lemma basis_eq_zBasis_toNat (k : ℕ → ℝ) (p i : ℕ) (x : ℝ) :
    basis k p i x = zBasis (fun r : ℤ ↦ k r.toNat) p (1 + (i : ℤ)) x := by
  rw [zBasis_eq_basis_shift]; congr 1; ext j; congr 1; omega

private lemma continuousWithinAt_Ici_basis (k : ℕ → ℝ) (p i : ℕ) (τ : ℝ) :
    ContinuousWithinAt (basis k p i) (Set.Ici τ) τ := by
  rw [show basis k p i = zBasis (fun r : ℤ ↦ k r.toNat) p (1 + (i : ℤ)) from
    funext (basis_eq_zBasis_toNat k p i)]
  exact continuousWithinAt_Ici_zBasis _ p _ τ

private lemma continuousAt_basis_zero_of_ne {k : ℕ → ℝ} {i : ℕ} {τ : ℝ}
    (hne0 : k i ≠ τ) (hne1 : k (i + 1) ≠ τ) : ContinuousAt (basis k 0 i) τ := by
  refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ basis k 0 i τ) τ).congr ?_
  rcases lt_or_gt_of_ne hne0.symm with hlt0 | hgt0
  · filter_upwards [Iio_mem_nhds hlt0] with x hx
    simp [basis_zero_apply, not_le_of_gt (Set.mem_Iio.mp hx), not_le_of_gt hlt0]
  · rcases lt_or_gt_of_ne hne1.symm with hlt1 | hgt1
    · filter_upwards [Ioo_mem_nhds hgt0 hlt1] with x hx
      simp [basis_zero_apply, hx.1.le, hx.2, hgt0.le, hlt1]
    · filter_upwards [Ioi_mem_nhds hgt1] with x hx
      simp [basis_zero_apply, not_lt_of_ge (Set.mem_Ioi.mp hx).le, not_lt_of_ge hgt1.le]

private lemma continuousAt_mul_of_eq_zero_of_bdd {f g : ℝ → ℝ} {τ : ℝ}
    (hf : ContinuousAt f τ) (hf0 : f τ = 0) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    ContinuousAt (fun x ↦ f x * g x) τ := by
  rw [ContinuousAt, hf0, zero_mul, tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [hf0] using hf.norm.tendsto) (fun _ ↦ norm_nonneg _) fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 x)]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg1 x)

private lemma knotCountIn_succ_right_eq (k : ℕ → ℝ) (i q : ℕ) (τ : ℝ) :
    knotCountIn k i (q + 1) τ = knotCountIn k i q τ + if k (i + q + 2) = τ then 1 else 0 := by
  have hIcc : Finset.Icc i (i + (q + 1) + 1) = insert (i + q + 2) (Finset.Icc i (i + q + 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [knotCountIn_def, knotCountIn_def, hIcc, Finset.filter_insert]
  split_ifs <;> [rw [Finset.card_insert_of_notMem (fun h ↦ by simp at h)]; simp]

private lemma knotCountIn_succ_left_eq (k : ℕ → ℝ) (i q : ℕ) (τ : ℝ) :
    knotCountIn k i (q + 1) τ = knotCountIn k (i + 1) q τ + if k i = τ then 1 else 0 := by
  have hIcc : Finset.Icc i (i + (q + 1) + 1) = insert i (Finset.Icc (i + 1) (i + 1 + q + 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [knotCountIn_def, knotCountIn_def, hIcc, Finset.filter_insert]
  split_ifs <;> [rw [Finset.card_insert_of_notMem (fun h ↦ by simp at h)]; simp]

private lemma eq_of_knotCountIn_eq_succ {k : ℕ → ℝ} {a q b j : ℕ} {τ : ℝ}
    (hcard : knotCountIn k a q τ = q + 1) (hb : b ∈ Finset.Icc a (a + q + 1)) (hkb : k b ≠ τ)
    (hj : j ∈ Finset.Icc a (a + q + 1)) (hjb : j ≠ b) : k j = τ := by
  by_contra hkj
  have hsub : (Finset.Icc a (a + q + 1)).filter (fun r ↦ k r = τ) ⊆
      ((Finset.Icc a (a + q + 1)).erase b).erase j := fun r hr ↦ by
    have hr' := Finset.mem_filter.mp hr
    exact Finset.mem_erase.mpr ⟨fun h ↦ hkj (h ▸ hr'.2),
      Finset.mem_erase.mpr ⟨fun h ↦ hkb (h ▸ hr'.2), hr'.1⟩⟩
  have hle := Finset.card_le_card hsub
  rw [← knotCountIn_def, hcard, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjb, hj⟩),
    Finset.card_erase_of_mem hb, Nat.card_Icc] at hle; omega

private lemma knotCountIn_eq_add_two_of_endpoints {k : ℕ → ℝ} (hk : Monotone k) {a q : ℕ} {τ : ℝ}
    (h1 : k a = τ) (h2 : k (a + q + 1) = τ) : knotCountIn k a q τ = q + 2 := by
  have hsub : Finset.Icc a (a + q + 1) ⊆ (Finset.Icc a (a + q + 1)).filter fun j ↦ k j = τ :=
    fun j hj ↦ Finset.mem_filter.mpr ⟨hj, le_antisymm
      ((hk (Finset.mem_Icc.mp hj).2).trans h2.le) (h1.symm.le.trans (hk (Finset.mem_Icc.mp hj).1))⟩
  exact le_antisymm ((Finset.card_filter_le _ _).trans_eq (by rw [Nat.card_Icc]; omega))
    ((by rw [Nat.card_Icc]; omega : q + 2 ≤ _).trans (Finset.card_le_card hsub))

private lemma continuousAt_basis_peak {k : ℕ → ℝ} (hk : Monotone k) {q i : ℕ} {τ : ℝ}
    (hlt0 : k i < τ) (hmult : ∀ j ∈ Finset.Icc (i + 1) (i + q + 1), k j = τ)
    (hlt2 : τ < k (i + q + 2)) : ContinuousAt (basis k (q + 1) i) τ := by
  let t : ℤ → ℝ := fun r ↦ k r.toNat
  have ht_mono : Monotone t := fun _ _ hab ↦ hk (by omega)
  have htend : Filter.Tendsto (basis k (q + 1) i) (nhdsWithin τ (Set.Iio τ)) (nhds 1) := by
    rw [show basis k (q + 1) i = zBasis t (q + 1) (1 + (i : ℤ)) from
      funext (basis_eq_zBasis_toNat k (q + 1) i)]
    refine tendsto_zBasis_nhdsWithin_Iio_of_mult_eq_one ht_mono q (1 + (i : ℤ)) τ
      (by simpa [t] using hlt0) fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr; exact hmult r.toNat (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hval : basis k (q + 1) i τ = 1 := by
    rw [basis_eq_zBasis_toNat]
    refine zBasis_eval_knot_of_mult_eq_one ht_mono (q + 1) (1 + (i : ℤ)) τ
      (by simpa [t] using hlt0.le) (fun r hr ↦ ?_)
      (by rw [show 1 + (i : ℤ) + ((q + 1 : ℕ) : ℤ) = ((i + q + 2 : ℕ) : ℤ) by omega]; exact hlt2)
    rw [Finset.mem_Icc] at hr; exact hmult r.toNat (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hcwa : ContinuousWithinAt (basis k (q + 1) i) (Set.Iio τ) τ := by
    rw [ContinuousWithinAt, hval]; exact htend
  exact continuousAt_iff_continuous_left_right.mpr
    ⟨continuousWithinAt_Iio_iff_Iic.mp hcwa, continuousWithinAt_Ici_basis k (q + 1) i τ⟩

private lemma continuousAt_basis_succ_step {k : ℕ → ℝ} (hk : Monotone k) {q : ℕ} {τ : ℝ}
    (ih : ∀ j, knotCountIn k j q τ ≤ q → ContinuousAt (basis k q j) τ) {i : ℕ}
    (hcount : knotCountIn k i (q + 1) τ ≤ q + 1) : ContinuousAt (basis k (q + 1) i) τ := by
  let fL : ℝ → ℝ := fun x ↦ if k (i + q + 1) = k i then 0 else (x - k i) / (k (i + q + 1) - k i)
  let fR : ℝ → ℝ := fun x ↦
    if k (i + q + 2) = k (i + 1) then 0 else (k (i + q + 2) - x) / (k (i + q + 2) - k (i + 1))
  have hfL : ContinuousAt fL τ := by
    dsimp [fL]; split_ifs <;> [exact continuousAt_const;
      exact ((continuous_id.sub continuous_const).div_const _).continuousAt]
  have hfR : ContinuousAt fR τ := by
    dsimp [fR]; split_ifs <;> [exact continuousAt_const;
      exact ((continuous_const.sub continuous_id).div_const _).continuousAt]
  have heq_fn : basis k (q + 1) i = fun x ↦ fL x * basis k q i x + fR x * basis k q (i + 1) x := by
    ext x; rw [basis_succ_apply]; dsimp [fL, fR]; split_ifs <;> ring
  have hR_step := knotCountIn_succ_right_eq k i q τ
  have hL_step := knotCountIn_succ_left_eq k i q τ
  by_cases hLq : knotCountIn k i q τ ≤ q
  · by_cases hRq : knotCountIn k (i + 1) q τ ≤ q
    · rw [heq_fn]; exact (hfL.mul (ih i hLq)).add (hfR.mul (ih (i + 1) hRq))
    · have hR_eq : knotCountIn k (i + 1) q τ = q + 1 := by omega
      have hk1_ne : k (i + 1) ≠ τ := fun hk1 ↦ by
        by_cases hk2 : k (i + q + 2) = τ
        · have := knotCountIn_eq_add_two_of_endpoints hk hk1
            (by rw [show i + 1 + q + 1 = i + q + 2 by omega]; exact hk2); omega
        · have hsub : Finset.Icc (i + 1) (i + q + 1) ⊆
              (Finset.Icc i (i + q + 1)).filter (fun j ↦ k j = τ) := fun j hj ↦ by
            have hj' := Finset.mem_Icc.mp hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hj'.2⟩,
              eq_of_knotCountIn_eq_succ hR_eq (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
                (by rw [show i + 1 + q + 1 = i + q + 2 by omega]; exact hk2)
                (Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩) (by omega)⟩
          have := Finset.card_le_card hsub; rw [← knotCountIn_def, Nat.card_Icc] at this; omega
      have hk2_eq : k (i + q + 2) = τ := eq_of_knotCountIn_eq_succ hR_eq
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hk1_ne (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (by omega)
      have hfR0 : fR τ = 0 := by dsimp [fR]; rw [hk2_eq, sub_self, zero_div, ite_self]
      rw [heq_fn]
      exact (hfL.mul (ih i hLq)).add (continuousAt_mul_of_eq_zero_of_bdd hfR hfR0
        (basis_nonneg hk q (i + 1)) (basis_le_one hk q (i + 1)))
  · have hL_eq : knotCountIn k i q τ = q + 1 := by omega
    have hk2_ne : k (i + q + 2) ≠ τ := fun h ↦ by simp [h] at hR_step; omega
    by_cases hkip_ne : k (i + q + 1) = τ
    · have hki_ne : k i ≠ τ := fun hki ↦ by
        have := knotCountIn_eq_add_two_of_endpoints hk hki hkip_ne; omega
      have hall : ∀ j ∈ Finset.Icc (i + 1) (i + q + 1), k j = τ := fun j hj ↦
        eq_of_knotCountIn_eq_succ hL_eq (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hki_ne
          (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
            (Finset.mem_Icc.mp hj).2⟩) (by have := (Finset.mem_Icc.mp hj).1; omega)
      exact continuousAt_basis_peak hk
        (lt_of_le_of_ne ((hk (by omega : i ≤ i + q + 1)).trans hkip_ne.le) hki_ne) hall
        (lt_of_le_of_ne (hkip_ne.symm.le.trans (hk (by omega))) hk2_ne.symm)
    · have hki_eq : k i = τ := eq_of_knotCountIn_eq_succ hL_eq
        (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hkip_ne (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        (by omega)
      have hfL0 : fL τ = 0 := by dsimp [fL]; rw [hki_eq, sub_self, zero_div, ite_self]
      have hRq : knotCountIn k (i + 1) q τ ≤ q := by simp [hki_eq] at hL_step; omega
      rw [heq_fn]
      exact (continuousAt_mul_of_eq_zero_of_bdd hfL hfL0 (basis_nonneg hk q i)
        (basis_le_one hk q i)).add (hfR.mul (ih (i + 1) hRq))

/-- **Pointwise continuity of Cox–de Boor B-splines**: if `k` is monotone, `1 ≤ p`, and
`BSpline.knotCountIn k i p τ ≤ p`, then `BSpline.basis k p i` is continuous at `τ`. -/
theorem continuousAt_basis_of_knotCountIn_le {k : ℕ → ℝ} (hk : Monotone k) {p i : ℕ}
    (hp : 1 ≤ p) {τ : ℝ} (hcount : knotCountIn k i p τ ≤ p) :
    ContinuousAt (basis k p i) τ := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  induction q generalizing i with
  | zero =>
    refine continuousAt_basis_succ_step hk (fun j hj ↦ ?_) hcount
    rw [Nat.le_zero, knotCountIn_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hj
    exact continuousAt_basis_zero_of_ne (hj (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
      (hj (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
  | succ q ih => exact continuousAt_basis_succ_step hk (fun _ hj ↦ ih (Nat.succ_pos q) hj) hcount

/-! ### 2. Finite Clamped Knot Vectors, Spline Space, and Collocation Matrix -/

/-- Right-clamped extension of a finite sequence `u : Fin (n + 1) → ℝ` to `ℕ → ℝ`, taking value
`u (Fin.last n)` for all indices `j ≥ n + 1`. -/
def extendFinSeq {n : ℕ} (u : Fin (n + 1) → ℝ) (j : ℕ) : ℝ :=
  if h : j < n + 1 then u ⟨j, h⟩ else u (Fin.last n)

theorem extendFinSeq_def {n : ℕ} (u : Fin (n + 1) → ℝ) (j : ℕ) :
    extendFinSeq u j = if h : j < n + 1 then u ⟨j, h⟩ else u (Fin.last n) := rfl

@[simp, grind =] theorem extendFinSeq_of_lt {n : ℕ} (u : Fin (n + 1) → ℝ) {j : ℕ}
    (hj : j < n + 1) : extendFinSeq u j = u ⟨j, hj⟩ := dite_eq_left hj

/-- Clamped tail evaluation of `BSpline.extendFinSeq` for `n + 1 ≤ j`. -/
theorem extendFinSeq_of_ge {n : ℕ} (u : Fin (n + 1) → ℝ) {j : ℕ} (hj : n + 1 ≤ j) :
    extendFinSeq u j = u (Fin.last n) := dite_eq_right (not_lt_of_ge hj)

@[simp high] theorem extendFinSeq_coe {n : ℕ} (u : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    extendFinSeq u k.val = u k := by simp [k.isLt]

@[simp] theorem monotone_extendFinSeq_iff {n : ℕ} {u : Fin (n + 1) → ℝ} :
    Monotone (extendFinSeq u) ↔ Monotone u := by
  refine ⟨fun h i j hij ↦ by simpa using h (Fin.le_def.mp hij), fun hu i j hij ↦ ?_⟩
  simp only [extendFinSeq_def]
  split_ifs with hi hj hj <;> [exact hu (Fin.le_def.mpr hij); exact hu (Fin.le_last _); omega; rfl]

/-- Bi-infinite `ℤ`-extension of a finite degree-`p` knot vector `u : Fin (m + p + 2) → ℝ`,
clamping indices `k ≤ -p` to `u 0` and indices `k ≥ m + 2` to `u (Fin.last (m + p + 1))`. -/
def toZKnot {p m : ℕ} (u : Fin (m + p + 2) → ℝ) (k : ℤ) : ℝ :=
  if k + (p : ℤ) ≤ 0 then u 0
  else if hk : (k + (p : ℤ)).toNat < m + p + 2 then u ⟨(k + (p : ℤ)).toNat, hk⟩
  else u (Fin.last (m + p + 1))

theorem toZKnot_def {p m : ℕ} (u : Fin (m + p + 2) → ℝ) (k : ℤ) :
    toZKnot u k =
      if k + (p : ℤ) ≤ 0 then u 0
      else if hk : (k + (p : ℤ)).toNat < m + p + 2 then u ⟨(k + (p : ℤ)).toNat, hk⟩
      else u (Fin.last (m + p + 1)) := rfl

/-- Identification of `BSpline.toZKnot` with `BSpline.extendFinSeq u (k + p).toNat`. -/
theorem toZKnot_eq_extendFinSeq {p m : ℕ} (u : Fin (m + p + 2) → ℝ) (k : ℤ) :
    toZKnot u k = extendFinSeq u (k + (p : ℤ)).toNat := by
  rw [toZKnot_def, extendFinSeq_def]; split_ifs with h0 hk hk <;>
    [(congr 1; ext; simp [Int.toNat_of_nonpos h0]); omega; rfl; rfl]

@[simp, grind =] theorem toZKnot_natCast_sub_p {p m : ℕ} (u : Fin (m + p + 2) → ℝ) (j : ℕ) :
    toZKnot u ((j : ℤ) - (p : ℤ)) = extendFinSeq u j := by
  rw [toZKnot_eq_extendFinSeq, sub_add_cancel, Int.toNat_natCast]

@[grind =] theorem toZKnot_sub_p {p m : ℕ} (u : Fin (m + p + 2) → ℝ) (j : Fin (m + p + 2)) :
    toZKnot u ((j.val : ℤ) - (p : ℤ)) = u j := by rw [toZKnot_natCast_sub_p, extendFinSeq_coe]

@[simp] theorem monotone_toZKnot_iff {p m : ℕ} {u : Fin (m + p + 2) → ℝ} :
    Monotone (toZKnot u) ↔ Monotone u := by
  refine ⟨fun h i j hij ↦ ?_, fun hu i j hij ↦ ?_⟩
  · have hle : (i.val : ℤ) - (p : ℤ) ≤ (j.val : ℤ) - (p : ℤ) := by have := Fin.le_def.mp hij; omega
    simpa using h hle
  · rw [toZKnot_eq_extendFinSeq, toZKnot_eq_extendFinSeq]
    exact (monotone_extendFinSeq_iff.mpr hu) (by omega)

/-- **Shift bridge between `BSpline.zBasis` and `BSpline.basis` on finite knot vectors**:
`zBasis (toZKnot u) p (1 - p + i.1) x = basis (extendFinSeq u) p i.1 x`. -/
theorem zBasis_toZKnot_eq_basis {p m : ℕ} (u : Fin (m + p + 2) → ℝ) (i : Fin (m + 1)) (x : ℝ) :
    zBasis (toZKnot u) p (1 - (p : ℤ) + (i.val : ℤ)) x = basis (extendFinSeq u) p i.val x := by
  rw [zBasis_eq_basis_shift]; congr 1; ext j
  rw [show 1 - (p : ℤ) + (j : ℤ) - 1 = (j : ℤ) - (p : ℤ) by omega, toZKnot_natCast_sub_p]

/-- A finite knot vector `u : Fin (m + p + 2) → ℝ` is `(p + 1)`-clamped on `[a, b]` if `u` is
monotone, equals `a` on `{0, ..., p}`, satisfies `a < u (p + 1)` and `u m < b`, and equals `b`
on `{m + 1, ..., m + p + 1}`. -/
def IsClampedFinKnot {p m : ℕ} (u : Fin (m + p + 2) → ℝ) (a b : ℝ) : Prop :=
  Monotone u ∧ (∀ k : Fin (m + p + 2), k.val ≤ p → u k = a) ∧
    a < u ⟨p + 1, by omega⟩ ∧ u ⟨m, by omega⟩ < b ∧
    (∀ k : Fin (m + p + 2), m + 1 ≤ k.val → u k = b)

theorem isClampedFinKnot_def {p m : ℕ} (u : Fin (m + p + 2) → ℝ) (a b : ℝ) :
    IsClampedFinKnot u a b =
      (Monotone u ∧ (∀ k : Fin (m + p + 2), k.val ≤ p → u k = a) ∧
        a < u ⟨p + 1, by omega⟩ ∧ u ⟨m, by omega⟩ < b ∧
        (∀ k : Fin (m + p + 2), m + 1 ≤ k.val → u k = b)) := rfl

@[simp, grind =] theorem isClampedFinKnot_iff {p m : ℕ} {u : Fin (m + p + 2) → ℝ} {a b : ℝ} :
    IsClampedFinKnot u a b ↔
      Monotone u ∧ (∀ k : Fin (m + p + 2), k.val ≤ p → u k = a) ∧
        a < u ⟨p + 1, by omega⟩ ∧ u ⟨m, by omega⟩ < b ∧
        (∀ k : Fin (m + p + 2), m + 1 ≤ k.val → u k = b) := Iff.rfl

/-- Multiplicity of a real value `τ` in a finite knot vector `u : Fin n → ℝ`. -/
noncomputable def finKnotMult {n : ℕ} (u : Fin n → ℝ) (τ : ℝ) : ℕ :=
  (Finset.univ.filter fun k : Fin n ↦ u k = τ).card

theorem finKnotMult_def {n : ℕ} (u : Fin n → ℝ) :
    finKnotMult u = fun τ ↦ (Finset.univ.filter fun k : Fin n ↦ u k = τ).card := rfl

@[simp, grind =] theorem finKnotMult_apply {n : ℕ} (u : Fin n → ℝ) (τ : ℝ) :
    finKnotMult u τ = (Finset.univ.filter fun k : Fin n ↦ u k = τ).card := rfl

/-- Interior knot multiplicity bound: every `τ ∈ Set.Ioo a b` occurs at most `p` times in `u`. -/
def HasInteriorMultLe {n : ℕ} (u : Fin n → ℝ) (a b : ℝ) (p : ℕ) : Prop :=
  ∀ τ ∈ Set.Ioo a b, finKnotMult u τ ≤ p

theorem hasInteriorMultLe_def {n : ℕ} (u : Fin n → ℝ) (a b : ℝ) (p : ℕ) :
    HasInteriorMultLe u a b p = (∀ τ ∈ Set.Ioo a b, finKnotMult u τ ≤ p) := rfl

@[simp, grind =] theorem hasInteriorMultLe_iff {n : ℕ} {u : Fin n → ℝ} {a b : ℝ} {p : ℕ} :
    HasInteriorMultLe u a b p ↔ ∀ τ ∈ Set.Ioo a b, finKnotMult u τ ≤ p := Iff.rfl

section ClampedFinKnotAPI
variable {p m : ℕ} {u : Fin (m + p + 2) → ℝ} {a b : ℝ}

/-- Monotonicity of a finite clamped knot vector. -/
theorem IsClampedFinKnot.monotone (hu : IsClampedFinKnot u a b) : Monotone u := hu.1

/-- Left clamping `u k = a` for `k.1 ≤ p`. -/
theorem IsClampedFinKnot.left_eq (hu : IsClampedFinKnot u a b) {k : Fin (m + p + 2)}
    (hk : k.val ≤ p) : u k = a := hu.2.1 k hk

/-- Strict step `a < u (p + 1)` after the left-clamped block. -/
theorem IsClampedFinKnot.lt_first_interior (hu : IsClampedFinKnot u a b) :
    a < u ⟨p + 1, by omega⟩ := hu.2.2.1

/-- Strict step `u m < b` before the right-clamped block. -/
theorem IsClampedFinKnot.last_interior_lt (hu : IsClampedFinKnot u a b) :
    u ⟨m, by omega⟩ < b := hu.2.2.2.1

/-- Right clamping `u k = b` for `m + 1 ≤ k.1`. -/
theorem IsClampedFinKnot.right_eq (hu : IsClampedFinKnot u a b) {k : Fin (m + p + 2)}
    (hk : m + 1 ≤ k.val) : u k = b := hu.2.2.2.2 k hk

/-- Degree bound `p ≤ m` forced by `IsClampedFinKnot u a b`. -/
theorem IsClampedFinKnot.le_degree (hu : IsClampedFinKnot u a b) : p ≤ m := by
  by_contra hnot
  have h1 : u ⟨m + 1, by omega⟩ = a := hu.left_eq (by dsimp; omega)
  have h2 : u ⟨m + 1, by omega⟩ = b := hu.right_eq le_rfl
  have h3 : u ⟨m, by omega⟩ = a := hu.left_eq (by dsimp; omega)
  linarith [hu.last_interior_lt]

/-- Strict endpoint ordering `a < b` forced by `IsClampedFinKnot u a b`. -/
theorem IsClampedFinKnot.lt_endpoints (hu : IsClampedFinKnot u a b) : a < b := by
  have hpm := hu.le_degree
  exact hu.lt_first_interior.trans_le ((hu.monotone
    (show (⟨p + 1, by omega⟩ : Fin (m + p + 2)) ≤ ⟨m + 1, by omega⟩ from
      Fin.le_def.mpr (by dsimp; omega))).trans_eq
    (hu.right_eq (k := ⟨m + 1, by omega⟩) le_rfl))

/-- Every knot value of `IsClampedFinKnot u a b` lies in `Set.Icc a b`. -/
theorem IsClampedFinKnot.mem_Icc (hu : IsClampedFinKnot u a b) (k : Fin (m + p + 2)) :
    u k ∈ Set.Icc a b :=
  ⟨hu.left_eq (k := 0) (by simp) ▸ hu.monotone (Fin.zero_le k),
    hu.right_eq (k := Fin.last (m + p + 1)) (by simp) ▸ hu.monotone (Fin.le_last k)⟩

/-- Every interior knot `u k` with `p + 1 ≤ k.1 ≤ m` lies strictly inside `Set.Ioo a b`. -/
theorem IsClampedFinKnot.mem_Ioo_of_interior (hu : IsClampedFinKnot u a b)
    {k : Fin (m + p + 2)} (hk1 : p + 1 ≤ k.val) (hk2 : k.val ≤ m) : u k ∈ Set.Ioo a b :=
  ⟨hu.lt_first_interior.trans_le (hu.monotone hk1), (hu.monotone hk2).trans_lt hu.last_interior_lt⟩

/-- **Equivalence between finite clamped knot vectors and `BSpline.IsClampedKnotVector`**. -/
theorem isClampedKnotVector_toZKnot_iff :
    IsClampedKnotVector (toZKnot u) p (m + 1) a b ↔ IsClampedFinKnot u a b := by
  have h1 : toZKnot u 1 = u ⟨p + 1, by omega⟩ := by simpa using toZKnot_sub_p u ⟨p + 1, by omega⟩
  have hm : toZKnot u (((m + 1 : ℕ) : ℤ) - (p : ℤ) - 1) = u ⟨m, by omega⟩ := by
    rw [show ((m + 1 : ℕ) : ℤ) - (p : ℤ) - 1 = (m : ℤ) - (p : ℤ) by omega]
    exact toZKnot_sub_p u ⟨m, by omega⟩
  refine ⟨fun ht ↦ ⟨monotone_toZKnot_iff.mp ht.monotone, fun k hk ↦ ?_, h1 ▸ ht.lt_one,
      hm ▸ ht.sub_one_lt, fun k hk ↦ ?_⟩, fun hu ↦ ?_⟩
  · rw [← toZKnot_sub_p u k]; exact ht.left_clamped (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · rw [← toZKnot_sub_p u k]
    exact ht.right_clamped (Finset.mem_Icc.mpr ⟨by omega, by have := k.isLt; omega⟩)
  · have hpm := hu.le_degree
    refine ⟨by omega, hu.lt_endpoints, monotone_toZKnot_iff.mpr hu.monotone, fun r hr ↦ ?_,
      h1.symm ▸ hu.lt_first_interior, hm.symm ▸ hu.last_interior_lt, fun r hr ↦ ?_⟩ <;>
      rw [Finset.mem_Icc] at hr
    · rw [show r = (((r + (p : ℤ)).toNat : ℤ) - (p : ℤ)) by omega,
        ← Fin.val_mk (n := m + p + 2) (by omega : (r + (p : ℤ)).toNat < m + p + 2), toZKnot_sub_p]
      exact hu.left_eq (by dsimp; omega)
    · rw [show r = (((r + (p : ℤ)).toNat : ℤ) - (p : ℤ)) by omega,
        ← Fin.val_mk (n := m + p + 2) (by omega : (r + (p : ℤ)).toNat < m + p + 2), toZKnot_sub_p]
      exact hu.right_eq (by dsimp; omega)

/-- Under `IsClampedFinKnot u a b` and `HasInteriorMultLe u a b p`, every basis index
`i : Fin (m + 1)` with `1 ≤ i.1` satisfies `u i < u (i + p)`. -/
theorem HasInteriorMultLe.lt_add_p (hmult : HasInteriorMultLe u a b p)
    (hu : IsClampedFinKnot u a b) {i : Fin (m + 1)} (hi : 1 ≤ i.val) :
    u ⟨i.val, by omega⟩ < u ⟨i.val + p, by omega⟩ := by
  by_cases hip : i.val ≤ p
  · exact (hu.left_eq hip).trans_lt
      (hu.lt_first_interior.trans_le (hu.monotone (Fin.le_def.mpr (by dsimp; omega))))
  · by_cases him : m + 1 ≤ i.val + p
    · exact ((hu.monotone (Fin.le_def.mpr (by dsimp; omega))).trans_lt
        hu.last_interior_lt).trans_eq (hu.right_eq him).symm
    · have hmem : u ⟨i.val, by omega⟩ ∈ Set.Ioo a b :=
        hu.mem_Ioo_of_interior (by dsimp; omega) (by dsimp; omega)
      refine lt_of_le_of_ne (hu.monotone (Fin.le_def.mpr (by dsimp; omega))) fun heq ↦ ?_
      let S : Finset (Fin (m + p + 2)) := (Finset.Icc i.val (i.val + p)).attach.map
        ⟨fun j ↦ ⟨j.val, by have := (Finset.mem_Icc.mp j.property).2; omega⟩,
          fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩
      have hS_card : S.card = p + 1 := by simp [S, Nat.card_Icc]; omega
      have hcard : p + 1 ≤ finKnotMult u (u ⟨i.val, by omega⟩) := by
        rw [← hS_card, finKnotMult_apply]; refine Finset.card_le_card fun k hk ↦ ?_
        simp only [S, Finset.mem_map, Finset.mem_attach, true_and] at hk
        obtain ⟨⟨j, hj⟩, rfl⟩ := hk; rw [Finset.mem_Icc] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          le_antisymm ((hu.monotone hj.2).trans heq.symm.le) (hu.monotone hj.1)⟩
      exact absurd (hcard.trans (hmult _ hmem)) (by omega)

/-- Local multiplicity `knotCountIn (extendFinSeq u) i.1 p τ` is bounded by `finKnotMult u τ`. -/
theorem knotCountIn_extendFinSeq_le_finKnotMult (u : Fin (m + p + 2) → ℝ)
    (i : Fin (m + 1)) (τ : ℝ) : knotCountIn (extendFinSeq u) i.val p τ ≤ finKnotMult u τ := by
  rw [knotCountIn_def, finKnotMult_apply]
  refine Finset.card_le_card_of_injOn
    (fun j ↦ if hj : j < m + p + 2 then ⟨j, hj⟩ else 0) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
  · have hj' := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
    have hj_lt : j < m + p + 2 := by have := (Finset.mem_Icc.mp hj'.1).2; omega
    rw [extendFinSeq_of_lt u hj_lt] at hj'
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [dite_eq_left hj_lt] using hj'.2⟩)
  · have h1 : j₁ < m + p + 2 := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)).1).2; omega
    have h2 : j₂ < m + p + 2 := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj₂)).1).2; omega
    dsimp at h; rw [dite_eq_left h1, dite_eq_left h2] at h; exact Fin.mk.inj h

/-- Under `HasInteriorMultLe u a b p`, `knotCountIn (extendFinSeq u) i.1 p τ ≤ p` on `Ioo a b`. -/
theorem HasInteriorMultLe.knotCountIn_le (hmult : HasInteriorMultLe u a b p) (i : Fin (m + 1))
    {τ : ℝ} (hτ : τ ∈ Set.Ioo a b) : knotCountIn (extendFinSeq u) i.val p τ ≤ p :=
  (knotCountIn_extendFinSeq_le_finKnotMult u i τ).trans (hmult τ hτ)

end ClampedFinKnotAPI

/-- Clamped degree-`p` B-spline basis function $N_{i,p}(x)$ for `u : Fin (m + p + 2) → ℝ`. -/
noncomputable def finClampedBasis {p m : ℕ} (u : Fin (m + p + 2) → ℝ) (i : Fin (m + 1)) (x : ℝ) :
    ℝ := clampedBasis (extendFinSeq u) p m i.val x

theorem finClampedBasis_def {p m : ℕ} (u : Fin (m + p + 2) → ℝ) (i : Fin (m + 1)) (x : ℝ) :
    finClampedBasis u i x = clampedBasis (extendFinSeq u) p m i.val x := rfl

/-- Finite-dimensional spline space spanned by `BSpline.finClampedBasis u` inside `ℝ → ℝ`. -/
noncomputable def finClampedSplineSpace {p m : ℕ} (u : Fin (m + p + 2) → ℝ) :
    Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (Set.range (finClampedBasis u))

theorem finClampedSplineSpace_def {p m : ℕ} (u : Fin (m + p + 2) → ℝ) :
    finClampedSplineSpace u = Submodule.span ℝ (Set.range (finClampedBasis u)) := rfl

/-- Every basis function `finClampedBasis u i` belongs to `finClampedSplineSpace u`. -/
theorem finClampedBasis_mem_finClampedSplineSpace {p m : ℕ} (u : Fin (m + p + 2) → ℝ)
    (i : Fin (m + 1)) : finClampedBasis u i ∈ finClampedSplineSpace u :=
  Submodule.subset_span ⟨i, rfl⟩

/-- Characterization of `finClampedSplineSpace u` as linear combinations of `finClampedBasis u`. -/
theorem mem_finClampedSplineSpace_iff {p m : ℕ} (u : Fin (m + p + 2) → ℝ) (f : ℝ → ℝ) :
    f ∈ finClampedSplineSpace u ↔
      ∃ c : Fin (m + 1) → ℝ, f = ∑ i : Fin (m + 1), c i • finClampedBasis u i := by
  rw [finClampedSplineSpace_def, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

/-- B-spline collocation matrix $(N_{i,p}(t_j))_{j,i}$ at sites `t : Fin (s + 1) → ℝ`. -/
noncomputable def finCollocationMatrix {p m s : ℕ} (u : Fin (m + p + 2) → ℝ)
    (t : Fin (s + 1) → ℝ) : Matrix (Fin (s + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun j i ↦ finClampedBasis u i (t j)

theorem finCollocationMatrix_def {p m s : ℕ} (u : Fin (m + p + 2) → ℝ) (t : Fin (s + 1) → ℝ) :
    finCollocationMatrix u t = Matrix.of fun j i ↦ finClampedBasis u i (t j) := rfl

@[simp, grind =] theorem finCollocationMatrix_apply {p m s : ℕ} (u : Fin (m + p + 2) → ℝ)
    (t : Fin (s + 1) → ℝ) (j : Fin (s + 1)) (i : Fin (m + 1)) :
    finCollocationMatrix u t j i = finClampedBasis u i (t j) := rfl

section FinClampedBasisProps
variable {p m : ℕ} {u : Fin (m + p + 2) → ℝ} {a b : ℝ}

private lemma extendFinSeq_p_eq (hu : IsClampedFinKnot u a b) : extendFinSeq u p = a := by
  rw [extendFinSeq_of_lt u (by omega)]; exact hu.left_eq le_rfl

private lemma extendFinSeq_m_succ_eq (hu : IsClampedFinKnot u a b) :
    extendFinSeq u (m + 1) = b := by
  rw [extendFinSeq_of_lt u (by omega)]; exact hu.right_eq le_rfl

/-- Away from `b`, `finClampedBasis u i` agrees with `basis (extendFinSeq u) p i.1`. -/
theorem finClampedBasis_eq_basis_of_ne (hu : IsClampedFinKnot u a b) (i : Fin (m + 1)) {x : ℝ}
    (hx : x ≠ b) : finClampedBasis u i x = basis (extendFinSeq u) p i.val x := by
  rw [finClampedBasis_def]
  exact clampedBasis_eq_basis_of_ne (extendFinSeq u) p m i.val (by rwa [extendFinSeq_m_succ_eq hu])

/-- On `x < b`, `finClampedBasis u i` agrees with `basis (extendFinSeq u) p i.1`. -/
theorem finClampedBasis_eq_basis_of_lt (hu : IsClampedFinKnot u a b) (i : Fin (m + 1)) {x : ℝ}
    (hx : x < b) : finClampedBasis u i x = basis (extendFinSeq u) p i.val x :=
  finClampedBasis_eq_basis_of_ne hu i (ne_of_lt hx)

/-- Left-endpoint Kronecker-delta interpolation for `finClampedBasis`. -/
theorem finClampedBasis_left (hu : IsClampedFinKnot u a b) (i : Fin (m + 1)) :
    finClampedBasis u i a = if i = 0 then 1 else 0 := by
  rw [finClampedBasis_eq_basis_of_lt hu i hu.lt_endpoints, ← zBasis_toZKnot_eq_basis]
  have ht := isClampedKnotVector_toZKnot_iff.mpr hu
  split_ifs with hi
  · subst hi; simpa using zBasis_clamped_left_endpoint ht
  · have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    exact zBasis_clamped_left_endpoint_eq_zero_of_ne ht (by omega)

/-- Right-endpoint Kronecker-delta interpolation for `finClampedBasis`. -/
theorem finClampedBasis_right (hu : IsClampedFinKnot u a b) (i : Fin (m + 1)) :
    finClampedBasis u i b = if i = Fin.last m then 1 else 0 := by
  have hlt : extendFinSeq u p < extendFinSeq u (m + 1) := by
    rw [extendFinSeq_p_eq hu, extendFinSeq_m_succ_eq hu]; exact hu.lt_endpoints
  rw [finClampedBasis_def, ← extendFinSeq_m_succ_eq hu, clampedBasis_right hlt]; simp [Fin.ext_iff]

/-- Left-limit continuity of `finClampedBasis u i` at the right endpoint `b`. -/
theorem tendsto_finClampedBasis_left_limit_right (hu : IsClampedFinKnot u a b) (i : Fin (m + 1)) :
    Filter.Tendsto (finClampedBasis u i) (nhdsWithin b (Set.Iio b))
      (nhds (finClampedBasis u i b)) := by
  have ht := isClampedKnotVector_toZKnot_iff.mpr hu
  have heq : finClampedBasis u i =ᶠ[nhdsWithin b (Set.Iio b)]
      zBasis (toZKnot u) p (1 - (p : ℤ) + (i.val : ℤ)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [finClampedBasis_eq_basis_of_lt hu i hx, zBasis_toZKnot_eq_basis]
  rw [finClampedBasis_right hu i]
  split_ifs with hi
  · subst hi
    refine (tendsto_zBasis_clamped_right_endpoint ht).congr' (heq.mono fun x hx ↦ ?_)
    rw [hx, Fin.val_last]; congr 2; omega
  · have him : i.val ≠ m := fun h ↦ hi (Fin.ext h)
    exact (tendsto_zBasis_clamped_right_endpoint_eq_zero_of_ne ht (by omega)).congr'
      (heq.mono fun _ hx ↦ hx.symm)

/-- Global nonnegativity of `finClampedBasis` on a finite clamped knot vector. -/
theorem finClampedBasis_nonneg (hu : IsClampedFinKnot u a b) (i : Fin (m + 1)) (x : ℝ) :
    0 ≤ finClampedBasis u i x :=
  clampedBasis_nonneg (monotone_extendFinSeq_iff.mpr hu.monotone) p m i.val x

/-- Global upper bound `finClampedBasis u i x ≤ 1` on a finite clamped knot vector. -/
theorem finClampedBasis_le_one (hu : IsClampedFinKnot u a b) (i : Fin (m + 1)) (x : ℝ) :
    finClampedBasis u i x ≤ 1 :=
  clampedBasis_le_one (monotone_extendFinSeq_iff.mpr hu.monotone) p m i.val x

/-- Closed-interval partition of unity for `finClampedBasis` on `Set.Icc a b`. -/
theorem sum_finClampedBasis_eq_one (hu : IsClampedFinKnot u a b) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∑ i : Fin (m + 1), finClampedBasis u i x = 1 :=
  sum_clampedBasis_fin_eq_one (monotone_extendFinSeq_iff.mpr hu.monotone) hu.le_degree
    (by rw [extendFinSeq_p_eq hu, extendFinSeq_m_succ_eq hu]; exact hu.lt_endpoints)
    (by rwa [extendFinSeq_p_eq hu, extendFinSeq_m_succ_eq hu])

/-- Vanishing of `finClampedBasis u i x` when `x < u i` and `x < b`. -/
theorem finClampedBasis_eq_zero_of_lt_left (hu : IsClampedFinKnot u a b) (i : Fin (m + 1))
    {x : ℝ} (hx : x < u ⟨i.val, by omega⟩) (hxb : x < b) : finClampedBasis u i x = 0 := by
  rw [finClampedBasis_eq_basis_of_lt hu i hxb]
  exact basis_eq_zero_of_lt (monotone_extendFinSeq_iff.mpr hu.monotone)
    (by rwa [extendFinSeq_of_lt u (by omega)])

/-- Vanishing of `finClampedBasis u i x` when `u (i + p + 1) ≤ x` and `x < b`. -/
theorem finClampedBasis_eq_zero_of_right_le (hu : IsClampedFinKnot u a b) (i : Fin (m + 1))
    {x : ℝ} (hx : u ⟨i.val + p + 1, by omega⟩ ≤ x) (hxb : x < b) : finClampedBasis u i x = 0 := by
  rw [finClampedBasis_eq_basis_of_lt hu i hxb]
  exact basis_eq_zero_of_le (monotone_extendFinSeq_iff.mpr hu.monotone)
    (by rwa [extendFinSeq_of_lt u (by omega)])

/-- Vanishing of `finClampedBasis u i x` outside `Set.Icc a b`. -/
theorem finClampedBasis_eq_zero_of_notMem_Icc (hu : IsClampedFinKnot u a b) (i : Fin (m + 1))
    {x : ℝ} (hx : x ∉ Set.Icc a b) : finClampedBasis u i x = 0 := by
  rcases lt_or_ge x a with hxa | hax
  · exact finClampedBasis_eq_zero_of_lt_left hu i (hxa.trans_le (hu.mem_Icc _).1)
      (hxa.trans hu.lt_endpoints)
  · have hbx : b < x := lt_of_not_ge fun hxb ↦ hx ⟨hax, hxb⟩
    rw [finClampedBasis_eq_basis_of_ne hu i (ne_of_gt hbx)]
    refine basis_eq_zero_of_le (monotone_extendFinSeq_iff.mpr hu.monotone) ?_
    rw [extendFinSeq_of_lt u (by omega)]; exact (hu.mem_Icc _).2.trans hbx.le

/-- **Open-support characterization of `finClampedBasis` on `Set.Ioo a b`**: under
`IsClampedFinKnot u a b`, `1 ≤ p`, and `HasInteriorMultLe u a b p`, for `x ∈ Set.Ioo a b` we have
`0 < finClampedBasis u i x ↔ u i < x ∧ x < u (i + p + 1)`. -/
theorem finClampedBasis_pos_iff_of_mem_Ioo (hu : IsClampedFinKnot u a b) (hp : 1 ≤ p)
    (hmult : HasInteriorMultLe u a b p) {x : ℝ} (hx : x ∈ Set.Ioo a b) (i : Fin (m + 1)) :
    0 < finClampedBasis u i x ↔
      u ⟨i.val, by omega⟩ < x ∧ x < u ⟨i.val + p + 1, by omega⟩ := by
  have hk := monotone_extendFinSeq_iff.mpr hu.monotone
  have h1 : extendFinSeq u i.val = u ⟨i.val, by omega⟩ := extendFinSeq_of_lt u (by omega)
  have h2 : extendFinSeq u (i.val + p + 1) = u ⟨i.val + p + 1, by omega⟩ :=
    extendFinSeq_of_lt u (by omega)
  rw [finClampedBasis_eq_basis_of_lt hu i hx.2]
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · have hu0 : u ⟨i.val, by omega⟩ = a := hu.left_eq (by dsimp; omega)
    refine ⟨fun hpos ↦ ⟨hu0 ▸ hx.1, h2 ▸ (mem_Ico_of_basis_ne_zero hk (ne_of_gt hpos)).2⟩,
      fun h ↦ basis_pos_of_mem_Ioo hk ⟨h1 ▸ h.1, h2 ▸ h.2⟩⟩
  · have hlt : extendFinSeq u i.val < extendFinSeq u (i.val + p) := by
      rw [h1, extendFinSeq_of_lt u (by omega)]; exact hmult.lt_add_p hu hipos
    rw [basis_pos_iff_mem_Ioo hk hp hlt, Set.mem_Ioo, h1, h2]

/-- **Closed-interval continuity of `finClampedBasis`**: under `IsClampedFinKnot u a b`, `1 ≤ p`,
and `HasInteriorMultLe u a b p`, each `finClampedBasis u i` is continuous on `Set.Icc a b`. -/
theorem continuousOn_finClampedBasis (hu : IsClampedFinKnot u a b) (hp : 1 ≤ p)
    (hmult : HasInteriorMultLe u a b p) (i : Fin (m + 1)) :
    ContinuousOn (finClampedBasis u i) (Set.Icc a b) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hax_eq | hax
  · subst hax_eq
    have hright : ContinuousWithinAt (basis (extendFinSeq u) p i.val) (Set.Icc a b) a :=
      (continuousWithinAt_Ici_basis (extendFinSeq u) p i.val a).mono Set.Icc_subset_Ici_self
    refine hright.congr_of_eventuallyEq ?_ (finClampedBasis_eq_basis_of_lt hu i hu.lt_endpoints)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hu.lt_endpoints)] with y hy
    exact finClampedBasis_eq_basis_of_lt hu i hy
  · rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
    · subst hxb_eq
      exact (continuousWithinAt_Iio_iff_Iic.mp (tendsto_finClampedBasis_left_limit_right hu i)).mono
        Set.Icc_subset_Iic_self
    · have hcont : ContinuousAt (basis (extendFinSeq u) p i.val) x :=
        continuousAt_basis_of_knotCountIn_le (monotone_extendFinSeq_iff.mpr hu.monotone) hp
          (hmult.knotCountIn_le i ⟨hax, hxb⟩)
      have heq : finClampedBasis u i =ᶠ[nhds x] basis (extendFinSeq u) p i.val := by
        filter_upwards [Iio_mem_nhds hxb] with y hy
        exact finClampedBasis_eq_basis_of_lt hu i hy
      exact (hcont.congr heq.symm).continuousWithinAt

end FinClampedBasisProps

/-! #### Affine Reparametrization Equivariance -/

/-- Positive affine reparametrization equivariance of `BSpline.basis`. -/
theorem basis_affine {k : ℕ → ℝ} {α : ℝ} (hα : 0 < α) (β : ℝ) (p i : ℕ) (x : ℝ) :
    basis (fun j ↦ α * k j + β) p i (α * x + β) = basis k p i x := by
  induction p generalizing i with
  | zero =>
    have h1 : α * k i + β ≤ α * x + β ↔ k i ≤ x :=
      ⟨fun h ↦ le_of_mul_le_mul_left (by linarith) hα, fun h ↦ by nlinarith⟩
    have h2 : α * x + β < α * k (i + 1) + β ↔ x < k (i + 1) :=
      ⟨fun h ↦ lt_of_mul_lt_mul_left (by linarith) hα.le, fun h ↦ by nlinarith⟩
    simp [basis_zero_apply, h1, h2]
  | succ p ih =>
    rw [basis_succ_apply, basis_succ_apply, ih i, ih (i + 1)]
    have heq1 : α * k (i + p + 1) + β = α * k i + β ↔ k (i + p + 1) = k i :=
      ⟨fun h ↦ mul_left_cancel₀ hα.ne' (by linarith), fun h ↦ by rw [h]⟩
    have heq2 : α * k (i + p + 2) + β = α * k (i + 1) + β ↔ k (i + p + 2) = k (i + 1) :=
      ⟨fun h ↦ mul_left_cancel₀ hα.ne' (by linarith), fun h ↦ by rw [h]⟩
    congr 1
    · simp only [heq1]; split_ifs <;> [rfl; (congr 1; rw [show α * x + β - (α * k i + β) =
        α * (x - k i) by ring, show α * k (i + p + 1) + β - (α * k i + β) =
        α * (k (i + p + 1) - k i) by ring, mul_div_mul_left _ _ hα.ne'])]
    · simp only [heq2]; split_ifs <;> [rfl; (congr 1; rw [show α * k (i + p + 2) + β - (α * x + β) =
        α * (k (i + p + 2) - x) by ring, show α * k (i + p + 2) + β - (α * k (i + 1) + β) =
        α * (k (i + p + 2) - k (i + 1)) by ring, mul_div_mul_left _ _ hα.ne'])]

/-- Positive affine reparametrization equivariance of `BSpline.clampedBasis`. -/
theorem clampedBasis_affine {k : ℕ → ℝ} {α : ℝ} (hα : 0 < α) (β : ℝ) (p n i : ℕ) (x : ℝ) :
    clampedBasis (fun j ↦ α * k j + β) p n i (α * x + β) = clampedBasis k p n i x := by
  rw [clampedBasis_def, clampedBasis_def, basis_affine hα β p i x]
  have h1 : α * x + β = α * k (n + 1) + β ↔ x = k (n + 1) :=
    ⟨fun h ↦ mul_left_cancel₀ hα.ne' (by linarith), fun h ↦ by rw [h]⟩
  have h2 : α * k p + β < α * k (n + 1) + β ↔ k p < k (n + 1) :=
    ⟨fun h ↦ lt_of_mul_lt_mul_left (by linarith) hα.le, fun h ↦ by nlinarith⟩
  simp [h1, h2]

/-- **Positive affine reparametrization equivariance of `BSpline.finClampedBasis`**. -/
theorem finClampedBasis_affine {p m : ℕ} (u : Fin (m + p + 2) → ℝ) {α : ℝ} (hα : 0 < α)
    (β : ℝ) (i : Fin (m + 1)) (x : ℝ) :
    finClampedBasis (fun k ↦ α * u k + β) i (α * x + β) = finClampedBasis u i x := by
  have hext : extendFinSeq (fun k ↦ α * u k + β) = fun j ↦ α * extendFinSeq u j + β := by
    ext j; simp only [extendFinSeq_def]; split_ifs <;> rfl
  rw [finClampedBasis_def, finClampedBasis_def, hext]; exact clampedBasis_affine hα β p m i.val x

/-- Preservation of `IsClampedFinKnot` under a positive affine map `t ↦ α * t + β` (`0 < α`). -/
theorem IsClampedFinKnot.affine {p m : ℕ} {u : Fin (m + p + 2) → ℝ} {a b α : ℝ}
    (hu : IsClampedFinKnot u a b) (hα : 0 < α) (β : ℝ) :
    IsClampedFinKnot (fun k ↦ α * u k + β) (α * a + β) (α * b + β) :=
  ⟨fun _ _ hij ↦ by have := hu.monotone hij; nlinarith,
    fun k hk ↦ by dsimp; rw [hu.left_eq hk], by have := hu.lt_first_interior; nlinarith,
    by have := hu.last_interior_lt; nlinarith, fun k hk ↦ by dsimp; rw [hu.right_eq hk]⟩

/-- Invariance of `finKnotMult` under any nondegenerate affine map (`α ≠ 0`). -/
theorem finKnotMult_affine {n : ℕ} (u : Fin n → ℝ) {α : ℝ} (hα : α ≠ 0) (β τ : ℝ) :
    finKnotMult (fun k ↦ α * u k + β) (α * τ + β) = finKnotMult u τ := by
  simp only [finKnotMult_apply]; congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ,
    true_and]; exact ⟨fun h ↦ mul_left_cancel₀ hα (by linarith), fun h ↦ by rw [h]⟩

/-- Preservation of `HasInteriorMultLe` under a positive affine map `t ↦ α * t + β` (`0 < α`). -/
theorem HasInteriorMultLe.affine {n : ℕ} {u : Fin n → ℝ} {a b α : ℝ} {p : ℕ}
    (hmult : HasInteriorMultLe u a b p) (hα : 0 < α) (β : ℝ) :
    HasInteriorMultLe (fun k ↦ α * u k + β) (α * a + β) (α * b + β) p := fun y hy ↦ by
  let τ : ℝ := (y - β) / α
  rw [show y = α * τ + β by dsimp [τ]; field_simp; ring, finKnotMult_affine u hα.ne' β τ]
  exact hmult τ ⟨by dsimp [τ]; rw [lt_div_iff₀ hα]; linarith [hy.1],
    by dsimp [τ]; rw [div_lt_iff₀ hα]; linarith [hy.2]⟩

/-- Positive affine reparametrization equivariance of `BSpline.finCollocationMatrix`. -/
theorem finCollocationMatrix_affine {p m s : ℕ} (u : Fin (m + p + 2) → ℝ)
    (t : Fin (s + 1) → ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    finCollocationMatrix (fun k ↦ α * u k + β) (fun j ↦ α * t j + β) =
      finCollocationMatrix u t := by ext j i; simp [finClampedBasis_affine u hα β i (t j)]

/-! ### 3. Clamped Occurrence Subsequences -/

/-- `v : Fin n₁ → ℝ` is an occurrence subsequence of `u : Fin n₂ → ℝ` if `v = u ∘ f` for some
strictly increasing index map `f : Fin n₁ → Fin n₂`. -/
def IsOccurrenceSubseq {n₁ n₂ : ℕ} (v : Fin n₁ → ℝ) (u : Fin n₂ → ℝ) : Prop :=
  ∃ f : Fin n₁ → Fin n₂, StrictMono f ∧ v = u ∘ f

theorem isOccurrenceSubseq_def {n₁ n₂ : ℕ} (v : Fin n₁ → ℝ) (u : Fin n₂ → ℝ) :
    IsOccurrenceSubseq v u = (∃ f : Fin n₁ → Fin n₂, StrictMono f ∧ v = u ∘ f) := rfl

@[simp, grind =] theorem isOccurrenceSubseq_iff {n₁ n₂ : ℕ} {v : Fin n₁ → ℝ} {u : Fin n₂ → ℝ} :
    IsOccurrenceSubseq v u ↔ ∃ f : Fin n₁ → Fin n₂, StrictMono f ∧ v = u ∘ f := Iff.rfl

/-- Clamped occurrence subsequence: `v` is `(p + 1)`-clamped on `[a, b]` and occurs in `u`. -/
def IsClampedSubseq {p s m : ℕ} (v : Fin (s + p + 2) → ℝ)
    (u : Fin (m + p + 2) → ℝ) (a b : ℝ) : Prop :=
  IsClampedFinKnot v a b ∧ IsOccurrenceSubseq v u

theorem isClampedSubseq_def {p s m : ℕ} (v : Fin (s + p + 2) → ℝ)
    (u : Fin (m + p + 2) → ℝ) (a b : ℝ) :
    IsClampedSubseq v u a b = (IsClampedFinKnot v a b ∧ IsOccurrenceSubseq v u) := rfl

@[simp, grind =] theorem isClampedSubseq_iff {p s m : ℕ} {v : Fin (s + p + 2) → ℝ}
    {u : Fin (m + p + 2) → ℝ} {a b : ℝ} :
    IsClampedSubseq v u a b ↔ IsClampedFinKnot v a b ∧ IsOccurrenceSubseq v u := Iff.rfl

/-- Extraction of `IsClampedFinKnot v a b` from `IsClampedSubseq v u a b`. -/
theorem IsClampedSubseq.isClampedFinKnot {p s m : ℕ} {v : Fin (s + p + 2) → ℝ}
    {u : Fin (m + p + 2) → ℝ} {a b : ℝ} (h : IsClampedSubseq v u a b) :
    IsClampedFinKnot v a b := h.1

/-- Extraction of `IsOccurrenceSubseq v u` from `IsClampedSubseq v u a b`. -/
theorem IsClampedSubseq.isOccurrenceSubseq {p s m : ℕ} {v : Fin (s + p + 2) → ℝ}
    {u : Fin (m + p + 2) → ℝ} {a b : ℝ} (h : IsClampedSubseq v u a b) :
    IsOccurrenceSubseq v u := h.2

/-- Occurrence subsequences dominate multiplicities: `finKnotMult v τ ≤ finKnotMult u τ`. -/
theorem IsOccurrenceSubseq.finKnotMult_le {n₁ n₂ : ℕ} {v : Fin n₁ → ℝ} {u : Fin n₂ → ℝ}
    (h : IsOccurrenceSubseq v u) (τ : ℝ) : finKnotMult v τ ≤ finKnotMult u τ := by
  obtain ⟨f, hf, rfl⟩ := h; rw [finKnotMult_apply, finKnotMult_apply]
  exact Finset.card_le_card_of_injOn f
    (fun k hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2⟩)
    (fun _ _ _ _ heq ↦ hf.injective heq)

/-- Inheritance of `HasInteriorMultLe` along `IsClampedSubseq`. -/
theorem IsClampedSubseq.hasInteriorMultLe {p s m : ℕ} {v : Fin (s + p + 2) → ℝ}
    {u : Fin (m + p + 2) → ℝ} {a b : ℝ} (hmult : HasInteriorMultLe u a b p)
    (hsub : IsClampedSubseq v u a b) : HasInteriorMultLe v a b p :=
  fun τ hτ ↦ (hsub.2.finKnotMult_le τ).trans (hmult τ hτ)

/-- **Multiplicity characterization of monotone occurrence subsequences**: if `v` and `u` are
monotone, `IsOccurrenceSubseq v u` holds iff `finKnotMult v τ ≤ finKnotMult u τ` for all `τ`. -/
theorem isOccurrenceSubseq_iff_forall_finKnotMult_le {n₁ n₂ : ℕ} {v : Fin n₁ → ℝ}
    {u : Fin n₂ → ℝ} (hv : Monotone v) (hu : Monotone u) :
    IsOccurrenceSubseq v u ↔ ∀ τ : ℝ, finKnotMult v τ ≤ finKnotMult u τ := by
  refine ⟨fun h ↦ h.finKnotMult_le, fun hmult ↦ ?_⟩
  let r : Fin n₁ → ℕ := fun i ↦ (Finset.univ.filter fun j : Fin n₁ ↦ j < i ∧ v j = v i).card
  let emb (τ : ℝ) := (Finset.univ.filter fun k : Fin n₂ ↦ u k = τ).orderEmbOfFin rfl
  have hr_lt : ∀ i : Fin n₁, r i < (Finset.univ.filter fun k : Fin n₂ ↦ u k = v i).card := by
    intro i
    have hssub : (Finset.univ.filter fun j : Fin n₁ ↦ j < i ∧ v j = v i) ⊂
        Finset.univ.filter fun j : Fin n₁ ↦ v j = v i :=
      Finset.ssubset_iff_of_subset (fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩) |>.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, by simp⟩
    exact (Finset.card_lt_card hssub).trans_le (hmult (v i))
  let f : Fin n₁ → Fin n₂ := fun i ↦ emb (v i) ⟨r i, hr_lt i⟩
  have huf : ∀ i : Fin n₁, u (f i) = v i := fun i ↦ (Finset.mem_filter.mp
    (Finset.orderEmbOfFin_mem (Finset.univ.filter fun k : Fin n₂ ↦ u k = v i) rfl
      ⟨r i, hr_lt i⟩)).2
  refine ⟨f, fun i₁ i₂ h12 ↦ ?_, funext fun i ↦ (huf i).symm⟩
  rcases lt_or_eq_of_le (hv h12.le) with hlt | heq
  · exact hu.reflect_lt (by rw [huf, huf]; exact hlt)
  · have hssub : (Finset.univ.filter fun j : Fin n₁ ↦ j < i₁ ∧ v j = v i₁) ⊂
        Finset.univ.filter fun j : Fin n₁ ↦ j < i₂ ∧ v j = v i₂ :=
      Finset.ssubset_iff_of_subset (fun j hj ↦ by
        have hj' := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'.1.trans h12, hj'.2.trans heq⟩) |>.mpr
        ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12, heq⟩, by simp⟩
    have hlt_emb : ∀ (τ₁ τ₂ : ℝ) (_ : τ₁ = τ₂) (a : Fin _) (b : Fin _),
        a.val < b.val → emb τ₁ a < emb τ₂ b := by
      rintro τ _ rfl a b hab; exact (emb τ).strictMono (Fin.lt_def.mpr hab)
    exact hlt_emb (v i₁) (v i₂) heq _ _ (Finset.card_lt_card hssub)

private lemma strictMono_fin_step {n₁ n₂ : ℕ} {f : Fin n₁ → Fin n₂} (hf : StrictMono f)
    {i j : Fin n₁} (hij : i ≤ j) : (f i).val + j.val ≤ (f j).val + i.val := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, j.val = i.val + d :=
    ⟨j.val - i.val, by have := Fin.le_def.mp hij; omega⟩
  induction d generalizing j with
  | zero => have hEq : i = j := Fin.ext (by omega); subst hEq; omega
  | succ d ih =>
    have hstep : (f ⟨i.val + d, by have := j.isLt; omega⟩).val < (f j).val :=
      hf (Fin.lt_def.mpr (by change i.val + d < j.val; omega))
    have hih := ih (j := ⟨i.val + d, by have := j.isLt; omega⟩)
      (Fin.le_def.mpr (by change i.val ≤ i.val + d; omega)) rfl
    dsimp at hih; omega

section ClampedSubseqPinning
variable {p s m : ℕ} {v : Fin (s + p + 2) → ℝ} {u : Fin (m + p + 2) → ℝ} {a b : ℝ}

/-- Left-boundary pinning `(f k).1 = k.1` (`k.1 ≤ p`) for `v = u ∘ f` with `StrictMono f`. -/
theorem strictMono_comp_eq_left_of_clamped (hu : IsClampedFinKnot u a b)
    (hv_left : ∀ k : Fin (s + p + 2), k.val ≤ p → v k = a)
    {f : Fin (s + p + 2) → Fin (m + p + 2)} (hf : StrictMono f) (hvu : v = u ∘ f)
    {k : Fin (s + p + 2)} (hk : k.val ≤ p) : (f k).val = k.val := by
  have hfp_le : (f ⟨p, by omega⟩).val ≤ p := by
    by_contra hgt
    have hge : u ⟨p + 1, by omega⟩ ≤ u (f ⟨p, by omega⟩) :=
      hu.monotone (Fin.le_def.mpr (by change p + 1 ≤ _; omega))
    have hval : u (f ⟨p, by omega⟩) = a := by
      have := congr_fun hvu ⟨p, by omega⟩
      simpa [Function.comp_apply, hv_left ⟨p, by omega⟩ le_rfl] using this.symm
    linarith [hu.lt_first_interior]
  have hlo := strictMono_fin_step hf (Fin.zero_le k)
  have hhi := strictMono_fin_step hf (show k ≤ ⟨p, by omega⟩ from Fin.le_def.mpr hk)
  rw [Fin.val_zero] at hlo; change (f k).val + p ≤ _ at hhi; omega

/-- Right-boundary pinning `(f ⟨s + 1 + r, _⟩).1 = m + 1 + r` (`r ≤ p`) for `v = u ∘ f`. -/
theorem strictMono_comp_eq_right_of_clamped (hu : IsClampedFinKnot u a b)
    (hv_right : ∀ k : Fin (s + p + 2), s + 1 ≤ k.val → v k = b)
    {f : Fin (s + p + 2) → Fin (m + p + 2)} (hf : StrictMono f) (hvu : v = u ∘ f)
    {r : ℕ} (hr : r ≤ p) : (f ⟨s + 1 + r, by omega⟩).val = m + 1 + r := by
  have hfs_ge : m + 1 ≤ (f ⟨s + 1, by omega⟩).val := by
    by_contra hlt
    have hle : u (f ⟨s + 1, by omega⟩) ≤ u ⟨m, by omega⟩ :=
      hu.monotone (Fin.le_def.mpr (by change _ ≤ m; omega))
    have hval : u (f ⟨s + 1, by omega⟩) = b := by
      have := congr_fun hvu ⟨s + 1, by omega⟩
      simpa [Function.comp_apply, hv_right ⟨s + 1, by omega⟩ le_rfl] using this.symm
    linarith [hu.last_interior_lt]
  have hlo := strictMono_fin_step hf
    (show (⟨s + 1, by omega⟩ : Fin (s + p + 2)) ≤ ⟨s + 1 + r, by omega⟩ from
      Fin.le_def.mpr (by dsimp; omega))
  have hhi := strictMono_fin_step hf (Fin.le_last (⟨s + 1 + r, by omega⟩ : Fin (s + p + 2)))
  have hfl_lt := (f (Fin.last (s + p + 1))).isLt
  dsimp at hlo hhi; omega

/-- Interior-index pinning `p + 1 ≤ (f k).1 ≤ m` (`p + 1 ≤ k.1 ≤ s`) for `v = u ∘ f`. -/
theorem strictMono_comp_interior_bounds_of_clamped (hu : IsClampedFinKnot u a b)
    (hv_left : ∀ k : Fin (s + p + 2), k.val ≤ p → v k = a)
    (hv_right : ∀ k : Fin (s + p + 2), s + 1 ≤ k.val → v k = b)
    {f : Fin (s + p + 2) → Fin (m + p + 2)} (hf : StrictMono f) (hvu : v = u ∘ f)
    {k : Fin (s + p + 2)} (hk1 : p + 1 ≤ k.val) (hk2 : k.val ≤ s) :
    p + 1 ≤ (f k).val ∧ (f k).val ≤ m := by
  have hfp : (f ⟨p, by omega⟩).val = p :=
    strictMono_comp_eq_left_of_clamped hu hv_left hf hvu (k := ⟨p, by omega⟩) (by simp)
  have hfs : (f ⟨s + 1 + 0, by omega⟩).val = m + 1 + 0 :=
    strictMono_comp_eq_right_of_clamped hu hv_right hf hvu (Nat.zero_le p)
  have hlt1 : (f ⟨p, by omega⟩).val < (f k).val := hf (Fin.lt_def.mpr (by dsimp; omega))
  have hlt2 : (f k).val < (f ⟨s + 1 + 0, by omega⟩).val := hf (Fin.lt_def.mpr (by dsimp; omega))
  omega

/-- **Characterization of clamped occurrence subsequences** when `IsClampedFinKnot u a b` and
`p ≤ s`. -/
theorem isClampedSubseq_iff_exists_strictMono (hu : IsClampedFinKnot u a b) (hps : p ≤ s) :
    IsClampedSubseq v u a b ↔
      Monotone v ∧ (∀ k : Fin (s + p + 2), k.val ≤ p → v k = a) ∧
        (∀ k : Fin (s + p + 2), s + 1 ≤ k.val → v k = b) ∧ IsOccurrenceSubseq v u := by
  refine ⟨fun ⟨hv, hocc⟩ ↦ ⟨hv.monotone, fun k hk ↦ hv.left_eq hk, fun k hk ↦ hv.right_eq hk,
      hocc⟩, fun ⟨hv_mono, hv_left, hv_right, hocc⟩ ↦ ⟨?_, hocc⟩⟩
  obtain ⟨f, hf, hvu⟩ := hocc
  refine ⟨hv_mono, hv_left, ?_, ?_, hv_right⟩ <;> rcases eq_or_lt_of_le hps with rfl | hlt
  · rw [hv_right ⟨p + 1, by omega⟩ le_rfl]; exact hu.lt_endpoints
  · have hfb := strictMono_comp_interior_bounds_of_clamped hu hv_left hv_right hf hvu
      (k := ⟨p + 1, by omega⟩) (by simp) (by dsimp; omega)
    exact (congr_fun hvu ⟨p + 1, by omega⟩).symm ▸ (hu.mem_Ioo_of_interior hfb.1 hfb.2).1
  · rw [hv_left ⟨p, by omega⟩ le_rfl]; exact hu.lt_endpoints
  · have hfb := strictMono_comp_interior_bounds_of_clamped hu hv_left hv_right hf hvu
      (k := ⟨s, by omega⟩) (by dsimp; omega) (by simp)
    exact (congr_fun hvu ⟨s, by omega⟩).symm ▸ (hu.mem_Ioo_of_interior hfb.1 hfb.2).2

end ClampedSubseqPinning

/-! ### 4. Intended-Domain and Sharpness Witnesses -/

/-- Non-degenerate clamped knot vector witness `u = ![0, 0, 1/2, 1, 1]` (`p = 1, m = 2`) and
Bézier clamped subsequence `v = ![0, 0, 1, 1]` (`s = 1`) on `[0, 1]`. -/
theorem exists_clamped_subseq_support_witness :
    ∃ (u : Fin (2 + 1 + 2) → ℝ) (v : Fin (1 + 1 + 2) → ℝ),
      IsClampedFinKnot (p := 1) (m := 2) u 0 1 ∧ HasInteriorMultLe u 0 1 1 ∧
      IsClampedSubseq (p := 1) (s := 1) (m := 2) v u 0 1 ∧
      (∀ i : Fin 3, ContinuousOn (finClampedBasis (p := 1) (m := 2) u i) (Set.Icc 0 1)) ∧
      0 < finClampedBasis (p := 1) (m := 2) u 1 (1 / 2) := by
  let u : Fin 5 → ℝ := ![0, 0, 1 / 2, 1, 1]
  let v : Fin 4 → ℝ := ![0, 0, 1, 1]
  have hu : IsClampedFinKnot (p := 1) (m := 2) u 0 1 :=
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [u] at hij ⊢ <;> norm_num,
      fun k hk ↦ by fin_cases k <;> simp [u] at hk ⊢, by norm_num [u], by norm_num [u],
      fun k hk ↦ by fin_cases k <;> simp [u] at hk ⊢⟩
  have hmult : HasInteriorMultLe u 0 1 1 := fun τ hτ ↦ by
    have hsub : (Finset.univ.filter fun k : Fin 5 ↦ u k = τ) ⊆ {2} := fun k hk ↦ by
      have hk' := (Finset.mem_filter.mp hk).2
      fin_cases k <;> simp [u] at hk' ⊢ <;> linarith [hτ.1, hτ.2]
    exact (Finset.card_le_card hsub).trans_eq rfl
  have hv_occ : IsOccurrenceSubseq v u :=
    ⟨![0, 1, 3, 4], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
      by ext k; fin_cases k <;> simp [v, u]⟩
  have hsub : IsClampedSubseq (p := 1) (s := 1) (m := 2) v u 0 1 :=
    (isClampedSubseq_iff_exists_strictMono hu le_rfl).mpr
      ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢,
        fun k hk ↦ by fin_cases k <;> simp [v] at hk ⊢,
        fun k hk ↦ by fin_cases k <;> simp [v] at hk ⊢, hv_occ⟩
  have hpos : 0 < finClampedBasis (p := 1) (m := 2) u 1 (1 / 2) :=
    (finClampedBasis_pos_iff_of_mem_Ioo hu le_rfl hmult ⟨by norm_num, by norm_num⟩ 1).mpr
      (by norm_num [u])
  exact ⟨u, v, hu, hmult, hsub, continuousOn_finClampedBasis hu le_rfl hmult, hpos⟩

/-- Sharpness witness for `continuousOn_finClampedBasis`: for `p = 1, m = 3` and
`u = ![0, 0, 1/2, 1/2, 1, 1]`, `finClampedBasis u 1` is discontinuous on `Set.Icc 0 1`. -/
theorem exists_not_continuousOn_finClampedBasis_of_mult_gt :
    ∃ u : Fin (3 + 1 + 2) → ℝ, IsClampedFinKnot (p := 1) (m := 3) u 0 1 ∧
      ¬ HasInteriorMultLe u 0 1 1 ∧
      ¬ ContinuousOn (finClampedBasis (p := 1) (m := 3) u 1) (Set.Icc 0 1) := by
  let u : Fin 6 → ℝ := ![0, 0, 1 / 2, 1 / 2, 1, 1]
  have hu : IsClampedFinKnot (p := 1) (m := 3) u 0 1 :=
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [u] at hij ⊢ <;> norm_num,
      fun k hk ↦ by fin_cases k <;> simp [u] at hk ⊢, by norm_num [u], by norm_num [u],
      fun k hk ↦ by fin_cases k <;> simp [u] at hk ⊢⟩
  have hnot_mult : ¬ HasInteriorMultLe u 0 1 1 := fun hmult ↦ by
    have hcard : (Finset.univ.filter fun k : Fin 6 ↦ u k = (1 / 2 : ℝ)) = {2, 3} := by
      ext k; fin_cases k <;> simp [u]
    have hle := hmult (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [finKnotMult_apply, hcard] at hle; exact absurd hle (by decide)
  refine ⟨u, hu, hnot_mult, fun hcont ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hcont (1 / 2) ⟨by norm_num, by norm_num⟩
    (1 / 2) (by norm_num)
  let y : ℝ := max (1 / 4) (1 / 2 - δ / 2)
  have hy_lo : (1 / 4 : ℝ) ≤ y := le_max_left _ _
  have hy_hi : y < 1 / 2 := max_lt (by norm_num) (by linarith)
  have hfy : finClampedBasis (p := 1) (m := 3) u 1 y = 2 * y := by
    rw [finClampedBasis_eq_basis_of_lt hu 1 (by linarith)]
    simp only [Fin.val_one, basis_succ_apply, basis_zero_apply]
    norm_num [u]; rw [ite_eq_left ⟨by linarith, hy_hi⟩]; linarith
  have hf0 : finClampedBasis (p := 1) (m := 3) u 1 (1 / 2) = 0 :=
    finClampedBasis_eq_zero_of_right_le hu 1 (by norm_num [u]) (by norm_num)
  have hlt_dist := hball y ⟨by linarith, by linarith⟩ (by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right (1 / 4 : ℝ) (1 / 2 - δ / 2)], by linarith⟩)
  rw [hfy, hf0, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)] at hlt_dist; linarith

end BSpline

end
