module

public import PaperLib.InformationTheory.VectorQuantization.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Pierce's Lemma and Uniform Box-Grid Quantization Bounds

Develops uniform midpoint box grids on closed hypercubes in $\mathbb{R}^d$ together with
Pierce's deterministic upper bound on optimal $L^r$-quantization distortion and error under an
$(r + \delta)$-moment assumption.

## Main declarations

- `InformationTheory.cubeMidpointGrid`, `InformationTheory.nonempty_cubeMidpointGrid`,
  `InformationTheory.card_cubeMidpointGrid_le`, `InformationTheory.card_cubeMidpointGrid_eq`,
  `InformationTheory.cubeMidpointGrid_subset_closedBox`,
  `InformationTheory.cubeMidpointGrid_subset_openBox`,
  `InformationTheory.cubeMidpointGrid_coord_dist_le`,
  `InformationTheory.cubeMidpointGrid_dist_le`,
  `InformationTheory.cubeMidpointGrid_seminorm_le`,
  `InformationTheory.cubeMidpointGrid_centered_coord_dist_le`,
  `InformationTheory.cubeMidpointGrid_centered_dist_le`.
- `InformationTheory.exists_pierce_bound_subprob`,
  `InformationTheory.exists_pierce_bound_error`,
  `InformationTheory.exists_pierce_bound_edist`,
  `InformationTheory.exists_pierce_bound_edist_centered`,
  `InformationTheory.exists_pierce_bound_real`.

## References

- S. Graf and H. Luschgy, *Foundations of Quantization for Probability Distributions*,
  Lecture Notes in Math. **1730**, Springer, 2000, Lemma 6.6.
* Guillaume Boutoille, Gilles Pagès, *Zador Theorem for optimal quantization with respect to
  Bregman divergences*, arXiv:2604.02354 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace InformationTheory

/-! ### 1. Uniform Hypercube Midpoint Grid -/

section BoxGrid

/-- Uniform `m^d`-point midpoint grid on the hypercube `∏ i, [x0 i, x0 i + L]` in `ℝ^d`. -/
def cubeMidpointGrid {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (m : ℕ) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  Finset.image
    (fun j : Fin d → Fin m ↦
      WithLp.toLp 2 fun i ↦ x0 i + ((2 * (j i : ℝ) + 1) / (2 * (m : ℝ))) * L)
    Finset.univ

/-- Definitional expansion of `InformationTheory.cubeMidpointGrid`. -/
theorem cubeMidpointGrid_def {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (m : ℕ) :
    cubeMidpointGrid x0 L m =
      Finset.image
        (fun j : Fin d → Fin m ↦
          WithLp.toLp 2 fun i ↦ x0 i + ((2 * (j i : ℝ) + 1) / (2 * (m : ℝ))) * L)
        Finset.univ := rfl

/-- `cubeMidpointGrid x0 L m` is nonempty whenever `1 ≤ m`. -/
theorem nonempty_cubeMidpointGrid {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) {m : ℕ}
    (hm : 1 ≤ m) : (cubeMidpointGrid x0 L m).Nonempty :=
  ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (fun _ : Fin d ↦ (⟨0, hm⟩ : Fin m)))⟩

/-- Cardinality upper bound `(cubeMidpointGrid x0 L m).card ≤ m ^ d`. -/
theorem card_cubeMidpointGrid_le {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (m : ℕ) :
    (cubeMidpointGrid x0 L m).card ≤ m ^ d :=
  Finset.card_image_le.trans_eq (by simp [Fintype.card_pi, Fintype.card_fin])

/-- Exact cardinality `(cubeMidpointGrid x0 L m).card = m ^ d` when `0 < L` and `1 ≤ m`. -/
theorem card_cubeMidpointGrid_eq {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    {m : ℕ} (hm : 1 ≤ m) : (cubeMidpointGrid x0 L m).card = m ^ d := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hinj : Function.Injective fun j : Fin d → Fin m ↦
      (WithLp.toLp 2 fun i ↦ x0 i + ((2 * (j i : ℝ) + 1) / (2 * (m : ℝ))) * L :
        EuclideanSpace ℝ (Fin d)) := by
    intro j₁ j₂ h; ext i
    have hi : x0 i + ((2 * (j₁ i : ℝ) + 1) / (2 * (m : ℝ))) * L =
        x0 i + ((2 * (j₂ i : ℝ) + 1) / (2 * (m : ℝ))) * L :=
      congrFun (congrArg WithLp.ofLp h) i
    have hmul := mul_right_cancel₀ hL.ne' (add_left_cancel hi)
    have hnum := (div_left_inj₀ (by positivity)).mp hmul
    exact Nat.cast_injective (by linarith : ((j₁ i : ℕ) : ℝ) = ((j₂ i : ℕ) : ℝ))
  rw [cubeMidpointGrid_def, Finset.card_image_of_injective Finset.univ hinj]
  simp [Fintype.card_pi, Fintype.card_fin]

/-- When `0 < L` and `1 ≤ m`, every point of `cubeMidpointGrid x0 L m` lies in the open box
`∏ i, (x0 i, x0 i + L)`. -/
theorem cubeMidpointGrid_subset_openBox {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m) :
    ∀ a ∈ cubeMidpointGrid x0 L m, ∀ i : Fin d, a i ∈ Set.Ioo (x0 i) (x0 i + L) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  intro a ha i
  rw [cubeMidpointGrid_def, Finset.mem_image] at ha
  rcases ha with ⟨j, _, rfl⟩
  have hj0 : (0 : ℝ) ≤ (j i : ℝ) := Nat.cast_nonneg _
  have hj_lt : (j i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (j i).isLt
  have hpos : 0 < (2 * (j i : ℝ) + 1) / (2 * (m : ℝ)) := by positivity
  have hlt : (2 * (j i : ℝ) + 1) / (2 * (m : ℝ)) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  exact ⟨by linarith [mul_pos hpos hL], by linarith [mul_lt_mul_of_pos_right hlt hL]⟩

/-- When `0 ≤ L` and `1 ≤ m`, every point of `cubeMidpointGrid x0 L m` lies in the closed box
`∏ i, [x0 i, x0 i + L]`. -/
theorem cubeMidpointGrid_subset_closedBox {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    (hL : 0 ≤ L) {m : ℕ} (hm : 1 ≤ m) :
    ∀ a ∈ cubeMidpointGrid x0 L m, ∀ i : Fin d, a i ∈ Set.Icc (x0 i) (x0 i + L) := by
  rcases hL.eq_or_lt with rfl | hL_pos
  · intro a ha i; rw [cubeMidpointGrid_def, Finset.mem_image] at ha
    rcases ha with ⟨j, _, rfl⟩; simp
  · exact fun a ha i ↦ Set.Ioo_subset_Icc_self (cubeMidpointGrid_subset_openBox x0 hL_pos hm a ha i)

/-- Coordinatewise (`ℓ^∞`) covering bound for `cubeMidpointGrid`: for `0 ≤ L`, `1 ≤ m`, and
any `ξ` in the closed box `∏ i, [x0 i, x0 i + L]`, there exists `a ∈ cubeMidpointGrid x0 L m`
with `|ξ i - a i| ≤ L / (2 * m)` for every coordinate `i`. -/
theorem cubeMidpointGrid_coord_dist_le {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    (hL : 0 ≤ L) {m : ℕ} (hm : 1 ≤ m) (ξ : EuclideanSpace ℝ (Fin d))
    (hξ : ∀ i : Fin d, ξ i ∈ Set.Icc (x0 i) (x0 i + L)) :
    ∃ a ∈ cubeMidpointGrid x0 L m, ∀ i : Fin d, |ξ i - a i| ≤ L / (2 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rcases hL.eq_or_lt with rfl | hL_pos
  · refine ⟨WithLp.toLp 2 fun i ↦ x0 i + ((2 * ((⟨0, hm⟩ : Fin m) : ℝ) + 1) /
        (2 * (m : ℝ))) * 0, ?_, fun i ↦ ?_⟩
    · rw [cubeMidpointGrid_def]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (fun _ : Fin d ↦ (⟨0, hm⟩ : Fin m)))
    · have hxi : ξ i = x0 i := by
        have := hξ i
        simp only [Set.mem_Icc, add_zero] at this
        linarith
      simp [hxi]
  · have hcoord : ∀ i : Fin d, ∃ j : Fin m,
        |ξ i - (x0 i + ((2 * (j : ℝ) + 1) / (2 * (m : ℝ))) * L)| ≤ L / (2 * (m : ℝ)) := by
      intro i
      have hξi := hξ i
      set t : ℝ := (m : ℝ) * ((ξ i - x0 i) / L)
      have ht_nn : 0 ≤ t := mul_nonneg hm_pos.le (div_nonneg (sub_nonneg.mpr hξi.1) hL_pos.le)
      have ht_le : t ≤ (m : ℝ) :=
        (mul_le_mul_of_nonneg_left ((div_le_one hL_pos).mpr (by linarith [hξi.2]))
          hm_pos.le).trans_eq (mul_one _)
      let k : ℕ := min (Nat.floor t) (m - 1)
      refine ⟨⟨k, lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm zero_lt_one)⟩, ?_⟩
      by_cases hfl : Nat.floor t ≤ m - 1
      · have hk_eq : k = Nat.floor t := min_eq_left hfl
        have htL : t * L = (m : ℝ) * (ξ i - x0 i) := by simp only [t]; field_simp [hL_pos.ne']
        have hlo : (k : ℝ) * L / (m : ℝ) ≤ ξ i - x0 i := by
          rw [div_le_iff₀ hm_pos]
          linarith [mul_le_mul_of_nonneg_right (hk_eq ▸ Nat.floor_le ht_nn) hL_pos.le]
        have hhi : ξ i - x0 i < ((k : ℝ) + 1) * L / (m : ℝ) := by
          rw [lt_div_iff₀ hm_pos]
          linarith [mul_lt_mul_of_pos_right (hk_eq ▸ Nat.lt_floor_add_one t) hL_pos]
        have hmid_lo : ((2 * (k : ℝ) + 1) / (2 * (m : ℝ))) * L - L / (2 * (m : ℝ)) =
            (k : ℝ) * L / (m : ℝ) := by field_simp [hm_pos.ne']; ring
        have hmid_hi : ((2 * (k : ℝ) + 1) / (2 * (m : ℝ))) * L + L / (2 * (m : ℝ)) =
            ((k : ℝ) + 1) * L / (m : ℝ) := by field_simp [hm_pos.ne']; ring
        rw [abs_le]; constructor <;> linarith
      · have hk_eq : k = m - 1 := min_eq_right (by omega)
        have ht_eq : t = (m : ℝ) := le_antisymm ht_le
          ((by exact_mod_cast (by omega : m ≤ Nat.floor t) : (m : ℝ) ≤ Nat.floor t).trans
            (Nat.floor_le ht_nn))
        have hξ_eq : ξ i - x0 i = L :=
          eq_of_div_eq_one (mul_left_cancel₀ hm_pos.ne' (by simpa [t] using ht_eq))
        have hk_real : (k : ℝ) = (m : ℝ) - 1 := by rw [hk_eq, Nat.cast_sub hm, Nat.cast_one]
        have hdiff : ξ i - (x0 i + ((2 * (k : ℝ) + 1) / (2 * (m : ℝ))) * L) =
            L / (2 * (m : ℝ)) := by
          rw [show ξ i - (x0 i + ((2 * (k : ℝ) + 1) / (2 * (m : ℝ))) * L) =
            (ξ i - x0 i) - ((2 * (k : ℝ) + 1) / (2 * (m : ℝ))) * L by ring, hξ_eq, hk_real]
          field_simp [hm_pos.ne']; ring
        dsimp only; rw [hdiff, abs_of_nonneg (by positivity)]
    choose j hj using hcoord
    refine ⟨WithLp.toLp 2 fun i ↦ x0 i + ((2 * (j i : ℝ) + 1) / (2 * (m : ℝ))) * L, ?_, hj⟩
    rw [cubeMidpointGrid_def]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)

/-- Euclidean norm (`ℓ^2`) covering bound for `cubeMidpointGrid`: for `0 ≤ L`, `1 ≤ m`, and
any `ξ` in `∏ i, [x0 i, x0 i + L]`, there exists `a ∈ cubeMidpointGrid x0 L m` with
`‖ξ - a‖ ≤ Real.sqrt d * L / (2 * m)`. -/
theorem cubeMidpointGrid_dist_le {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 ≤ L)
    {m : ℕ} (hm : 1 ≤ m) (ξ : EuclideanSpace ℝ (Fin d))
    (hξ : ∀ i : Fin d, ξ i ∈ Set.Icc (x0 i) (x0 i + L)) :
    ∃ a ∈ cubeMidpointGrid x0 L m, ‖ξ - a‖ ≤ Real.sqrt (d : ℝ) * L / (2 * (m : ℝ)) := by
  obtain ⟨a, ha, hcoord⟩ := cubeMidpointGrid_coord_dist_le x0 hL hm ξ hξ
  refine ⟨a, ha, ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hbound : 0 ≤ L / (2 * (m : ℝ)) := by positivity
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖(ξ - a) i‖ ^ 2 ≤ (d : ℝ) * (L / (2 * (m : ℝ))) ^ 2 := by
    calc ∑ i : Fin d, ‖(ξ - a) i‖ ^ 2
      _ ≤ ∑ _i : Fin d, (L / (2 * (m : ℝ))) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Real.norm_eq_abs, PiLp.sub_apply]
        exact sq_le_sq' (by linarith [abs_nonneg (ξ i - a i), hcoord i]) (hcoord i)
      _ = (d : ℝ) * (L / (2 * (m : ℝ))) ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin d, ‖(ξ - a) i‖ ^ 2)
    _ ≤ Real.sqrt ((d : ℝ) * (L / (2 * (m : ℝ))) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (d : ℝ) * Real.sqrt ((L / (2 * (m : ℝ))) ^ 2) :=
        Real.sqrt_mul (Nat.cast_nonneg d) _
    _ = Real.sqrt (d : ℝ) * L / (2 * (m : ℝ)) := by rw [Real.sqrt_sq hbound]; ring

/-- Seminorm covering bound for `cubeMidpointGrid`: for any seminorm `N` on `ℝ^d`, there exists
`C ≥ 0` (independent of `x0`, `L`, `m`) such that every point `ξ` in `∏ i, [x0 i, x0 i + L]`
is within `N`-distance `C * Real.sqrt d * L / (2 * m)` of `cubeMidpointGrid x0 L m`. -/
theorem cubeMidpointGrid_seminorm_le {d : ℕ} (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (_hL : 0 ≤ L) {m : ℕ}
      (_hm : 1 ≤ m) (ξ : EuclideanSpace ℝ (Fin d)),
      (∀ i : Fin d, ξ i ∈ Set.Icc (x0 i) (x0 i + L)) →
      ∃ a ∈ cubeMidpointGrid x0 L m, N (ξ - a) ≤ C * (Real.sqrt (d : ℝ) * L / (2 * (m : ℝ))) := by
  obtain ⟨C, hC, hN⟩ := Seminorm.exists_le_norm_of_finiteDimensional N
  refine ⟨C, hC, fun x0 L hL m hm ξ hξ ↦ ?_⟩
  obtain ⟨a, ha, hdist⟩ := cubeMidpointGrid_dist_le x0 hL hm ξ hξ
  exact ⟨a, ha, (hN (ξ - a)).trans (mul_le_mul_of_nonneg_left hdist hC)⟩

/-- Coordinatewise (`ℓ^∞`) covering bound on the centered cube `[-R, R]^d` giving `R / m`. -/
theorem cubeMidpointGrid_centered_coord_dist_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R) {m : ℕ} (hm : 1 ≤ m)
    (ξ : EuclideanSpace ℝ (Fin d)) (hξ : ∀ i : Fin d, ξ i ∈ Set.Icc (-R) R) :
    ∃ a ∈ cubeMidpointGrid (WithLp.toLp 2 fun _ ↦ -R) (2 * R) m,
      ∀ i : Fin d, |ξ i - a i| ≤ R / (m : ℝ) := by
  have hξ' : ∀ i : Fin d, ξ i ∈ Set.Icc ((WithLp.toLp 2 fun _ ↦ -R : EuclideanSpace ℝ (Fin d)) i)
      ((WithLp.toLp 2 fun _ ↦ -R : EuclideanSpace ℝ (Fin d)) i + 2 * R) := fun i ↦ by
    simpa [show -R + 2 * R = R by ring] using hξ i
  obtain ⟨a, ha, hdist⟩ :=
    cubeMidpointGrid_coord_dist_le (WithLp.toLp 2 fun _ ↦ -R) (by linarith) hm ξ hξ'
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  exact ⟨a, ha, fun i ↦ by
    simpa [show 2 * R / (2 * (m : ℝ)) = R / (m : ℝ) by field_simp [hm_pos.ne']] using hdist i⟩

/-- Euclidean norm (`ℓ^2`) covering bound on the centered cube `[-R, R]^d` giving
`Real.sqrt d * R / m`. -/
theorem cubeMidpointGrid_centered_dist_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R) {m : ℕ} (hm : 1 ≤ m)
    (ξ : EuclideanSpace ℝ (Fin d)) (hξ : ∀ i : Fin d, ξ i ∈ Set.Icc (-R) R) :
    ∃ a ∈ cubeMidpointGrid (WithLp.toLp 2 fun _ ↦ -R) (2 * R) m,
      ‖ξ - a‖ ≤ Real.sqrt (d : ℝ) * R / (m : ℝ) := by
  have hξ' : ∀ i : Fin d, ξ i ∈ Set.Icc ((WithLp.toLp 2 fun _ ↦ -R : EuclideanSpace ℝ (Fin d)) i)
      ((WithLp.toLp 2 fun _ ↦ -R : EuclideanSpace ℝ (Fin d)) i + 2 * R) := fun i ↦ by
    simpa [show -R + 2 * R = R by ring] using hξ i
  obtain ⟨a, ha, hdist⟩ :=
    cubeMidpointGrid_dist_le (WithLp.toLp 2 fun _ ↦ -R) (by linarith) hm ξ hξ'
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  refine ⟨a, ha, ?_⟩
  simpa [show Real.sqrt (d : ℝ) * (2 * R) / (2 * (m : ℝ)) =
    Real.sqrt (d : ℝ) * R / (m : ℝ) by field_simp [hm_pos.ne']] using hdist

end BoxGrid

/-! ### 2. Pierce's Lemma via Dyadic Shell Covering -/

section Pierce

private lemma geom_sum_le_inv {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, q ^ k ≤ (1 - q)⁻¹ := by
  have hid : (1 - q) * ∑ k ∈ Finset.range m, q ^ k = 1 - q ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; ring
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  calc ∑ k ∈ Finset.range m, q ^ k = (1 - q ^ m) / (1 - q) := eq_div_of_mul_eq h1q.ne' (by linarith)
    _ ≤ 1 / (1 - q) := div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq0 m)) h1q.le
    _ = (1 - q)⁻¹ := one_div _

private lemma lintegral_union_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s t : Set α) (f : α → ℝ≥0∞) :
    ∫⁻ x in s ∪ t, f x ∂μ ≤ (∫⁻ x in s, f x ∂μ) + ∫⁻ x in t, f x ∂μ := by
  have hle : μ.restrict (s ∪ t) ≤ μ.restrict s + μ.restrict t := by
    rw [Measure.le_iff]
    intro u hu
    simp only [FunLike.coe_add, Pi.add_apply, Measure.restrict_apply hu,
      Set.inter_union_distrib_left]
    exact measure_union_le _ _
  exact (lintegral_mono' hle le_rfl).trans_eq (lintegral_add_measure f _ _)

private lemma lintegral_biUnion_finset_le {α β : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset β) (E : β → Set α) (f : α → ℝ≥0∞) :
    ∫⁻ x in ⋃ k ∈ s, E k, f x ∂μ ≤ ∑ k ∈ s, ∫⁻ x in E k, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (lintegral_union_le μ (E a) (⋃ k ∈ t, E k) f).trans (add_le_add le_rfl ih)

/-- Unit-moment Euclidean Pierce bound on probability measures. -/
private lemma pierce_unit_moment {d : ℕ} (hd : 1 ≤ d) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (EuclideanSpace ℝ (Fin d))),
      P Set.univ = 1 → ∫⁻ ξ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂P = 1 →
      ∀ n : ℕ, 1 ≤ n →
        optQuantizationDistortion edist P Set.univ r n ≤
          ENNReal.ofReal (C ^ r) * ENNReal.ofReal ((n : ℝ) ^ (-r / (d : ℝ))) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let α : ℝ := δ / 2
  have hα : 0 < α := half_pos hδ
  let q : ℝ := (2 : ℝ) ^ (-(d : ℝ) * α)
  have hq0 : 0 < q := Real.rpow_pos_of_pos zero_lt_two _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by nlinarith [hd_pos, hα])
  let S : ℝ := (1 - q)⁻¹
  have hS_pos : 0 < S := inv_pos.mpr (sub_pos.mpr hq1)
  let c : ℝ := (2 * S) ^ (-(1 : ℝ) / (d : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hc_pow : c ^ d * S = 1 / 2 := by
    have hcd : c ^ d = (2 * S)⁻¹ := by
      rw [← Real.rpow_natCast]
      change ((2 * S) ^ (-(1 : ℝ) / (d : ℝ))) ^ (d : ℝ) = (2 * S)⁻¹
      rw [← Real.rpow_mul (by positivity), neg_div, neg_mul,
        one_div_mul_cancel hd_pos.ne', Real.rpow_neg_one]
    rw [hcd]; field_simp [hS_pos.ne']
  let n₀ : ℕ := max 2 (Nat.ceil ((2 / c) ^ d))
  have hn₀_ge2 : 2 ≤ n₀ := le_max_left _ _
  have hn₀_c : 2 ≤ c * (n₀ : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
    have hceil : (2 / c) ^ d ≤ (n₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 (Nat.ceil ((2 / c) ^ d)))
    have hpow : 2 / c ≤ (n₀ : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
      calc 2 / c = ((2 / c) ^ d) ^ ((1 : ℝ) / (d : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              mul_one_div_cancel hd_pos.ne', Real.rpow_one]
        _ ≤ (n₀ : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hceil (by positivity)
    calc 2 = c * (2 / c) := by field_simp [hc_pos.ne']
      _ ≤ c * (n₀ : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := mul_le_mul_of_nonneg_left hpow hc_pos.le
  let q₂ : ℝ := (2 : ℝ) ^ (-r * α)
  have hq₂0 : 0 < q₂ := Real.rpow_pos_of_pos zero_lt_two _
  have hq₂1 : q₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by nlinarith [hr, hα])
  let S₂ : ℝ := (1 - q₂)⁻¹
  have hS₂_pos : 0 < S₂ := inv_pos.mpr (sub_pos.mpr hq₂1)
  let A₀ : ℝ := (2 * Real.sqrt (d : ℝ) / c) ^ r
  let B₁ : ℝ := A₀ * (2 : ℝ) ^ (r * (1 + δ)) * S₂
  let B₂ : ℝ := (2 : ℝ) ^ (r * δ) * c ^ (-2 * r)
  let M_const : ℝ := 2 * (n₀ : ℝ) ^ (r / (d : ℝ)) + A₀ + B₁ + B₂
  have hA₀_pos : 0 < A₀ := Real.rpow_pos_of_pos (by positivity) _
  have hB₁_pos : 0 < B₁ := by positivity
  have hB₂_pos : 0 < B₂ := by positivity
  have hM_pos : 0 < M_const := by positivity
  let C : ℝ := M_const ^ (1 / r)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hM_pos _
  have hCr : C ^ r = M_const := by
    change (M_const ^ (1 / r)) ^ r = M_const
    rw [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hr.ne', Real.rpow_one]
  refine ⟨C, hC_pos, fun P hP_univ hP_mom n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  by_cases hn_lt : n < n₀
  · refine (optQuantizationDistortion_le_of_subset edist P Set.univ r (Set.subset_univ _)
      (Finset.singleton_nonempty 0) (by simpa using hn)).trans ?_
    rw [quantizationDistortion_singleton]
    have hpt : ∀ ξ : EuclideanSpace ℝ (Fin d), edist ξ 0 ^ r ≤ 1 + ‖ξ‖ₑ ^ (r * (1 + δ)) := by
      intro ξ
      rw [edist_dist, dist_zero_right, ofReal_norm]
      rcases le_or_gt ‖ξ‖ₑ 1 with h1 | h1
      · exact (ENNReal.rpow_le_rpow h1 hr.le).trans (by rw [ENNReal.one_rpow]; exact le_self_add)
      · exact (ENNReal.rpow_le_rpow_of_exponent_le h1.le
          (by nlinarith [hr, hδ])).trans le_add_self
    have hint : ∫⁻ ξ, edist ξ 0 ^ r ∂P ≤ 2 := calc ∫⁻ ξ, edist ξ 0 ^ r ∂P
      _ ≤ ∫⁻ ξ, (1 + ‖ξ‖ₑ ^ (r * (1 + δ))) ∂P := lintegral_mono hpt
      _ = P Set.univ + ∫⁻ ξ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_one]
      _ = 2 := by rw [hP_univ, hP_mom]; norm_num
    refine hint.trans ?_
    have hnum : (2 : ℝ) ≤ C ^ r * (n : ℝ) ^ (-r / (d : ℝ)) := by
      rw [hCr]
      have hn_le : (n : ℝ) ^ (r / (d : ℝ)) ≤ (n₀ : ℝ) ^ (r / (d : ℝ)) :=
        Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hn_lt.le) (div_pos hr hd_pos).le
      have hmul : (n : ℝ) ^ (r / (d : ℝ)) * (n : ℝ) ^ (-r / (d : ℝ)) = 1 := by
        rw [← Real.rpow_add hn_pos, show r / (d : ℝ) + -r / (d : ℝ) = 0 by ring, Real.rpow_zero]
      have h1 : 2 ≤ 2 * (n₀ : ℝ) ^ (r / (d : ℝ)) * (n : ℝ) ^ (-r / (d : ℝ)) := calc
        (2 : ℝ) = 2 * ((n : ℝ) ^ (r / (d : ℝ)) * (n : ℝ) ^ (-r / (d : ℝ))) := by rw [hmul, mul_one]
        _ ≤ 2 * ((n₀ : ℝ) ^ (r / (d : ℝ)) * (n : ℝ) ^ (-r / (d : ℝ))) := by gcongr
        _ = 2 * (n₀ : ℝ) ^ (r / (d : ℝ)) * (n : ℝ) ^ (-r / (d : ℝ)) := by ring
      have hnonneg : 0 ≤ (A₀ + B₁ + B₂) * (n : ℝ) ^ (-r / (d : ℝ)) := by positivity
      linarith [show M_const * (n : ℝ) ^ (-r / (d : ℝ)) =
        2 * (n₀ : ℝ) ^ (r / (d : ℝ)) * (n : ℝ) ^ (-r / (d : ℝ)) +
          (A₀ + B₁ + B₂) * (n : ℝ) ^ (-r / (d : ℝ)) by simp only [M_const]; ring]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hC_pos.le r)]
    simpa [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hnum
  · have hn_ge_n₀ : n₀ ≤ n := Nat.le_of_not_lt hn_lt
    have hn_ge2 : 2 ≤ n := hn₀_ge2.trans hn_ge_n₀
    have hn_c : 2 ≤ c * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := hn₀_c.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg n₀) (by exact_mod_cast hn_ge_n₀) (by positivity))
      hc_pos.le)
    let x : ℕ → ℝ := fun k ↦ c * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * (2 : ℝ) ^ (-α * (k : ℝ))
    let m : ℕ → ℕ := fun k ↦ Nat.floor (x k)
    have hx_nn : ∀ k, 0 ≤ x k := fun k ↦ by positivity
    have hm_anti : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → m k₂ ≤ m k₁ := fun {k₁ k₂} hk ↦ Nat.floor_mono
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two
        (by nlinarith [hα, (by exact_mod_cast hk : (k₁ : ℝ) ≤ k₂)])) (by positivity))
    have hm0 : 2 ≤ m 0 := Nat.le_floor (by simpa [x] using hn_c)
    have hex_zero : ∃ k₁ : ℕ, m k₁ = 0 := by
      have htend_pow : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ (-α)) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg zero_le_two _)
          (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
      have htend_x : Tendsto x atTop (𝓝 0) := by
        rw [show x = fun k : ℕ ↦ c * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * ((2 : ℝ) ^ (-α)) ^ k by
          ext k; simp only [x]; congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm (-α) (k : ℝ)]]
        simpa using htend_pow.const_mul (c * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
      obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp ((tendsto_order.1 htend_x).2 1 zero_lt_one)
      exact ⟨k₁, Nat.floor_eq_zero.mpr (hk₁ k₁ le_rfl)⟩
    obtain ⟨k₁, hk₁_zero⟩ := hex_zero
    let SK : Finset ℕ := (Finset.range (k₁ + 1)).filter (fun k ↦ 1 ≤ m k)
    have h0_SK : 0 ∈ SK := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.succ_pos k₁), by omega⟩
    let K : ℕ := SK.max' ⟨0, h0_SK⟩
    have hK_mem : K ∈ SK := Finset.max'_mem SK ⟨0, h0_SK⟩
    have hK_le : K ≤ k₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hK_mem).1)
    have hmK_ge1 : 1 ≤ m K := (Finset.mem_filter.mp hK_mem).2
    have hm_succ_zero : m (K + 1) = 0 := by
      by_contra hne
      have hK_ne : K ≠ k₁ := fun h ↦ by
        rw [h, hk₁_zero] at hmK_ge1; exact Nat.not_succ_le_zero 0 hmK_ge1
      have hle := Finset.le_max' SK (K + 1) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), Nat.pos_of_ne_zero hne⟩)
      omega
    have hx_succ_lt : x (K + 1) < 1 := Nat.floor_eq_zero.mp hm_succ_zero
    have hmk_ge1 : ∀ k ≤ K, 1 ≤ m k := fun k hk ↦ hmK_ge1.trans (hm_anti hk)
    have hmk_half : ∀ k ≤ K, (1 / 2 : ℝ) * x k ≤ (m k : ℝ) := fun k hk ↦ by
      linarith [(by exact_mod_cast hmk_ge1 k hk : (1 : ℝ) ≤ (m k : ℝ)), Nat.lt_floor_add_one (x k)]
    let origin : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ WithLp.toLp 2 fun _ ↦ -((2 : ℝ) ^ k)
    let grid : ℕ → Finset (EuclideanSpace ℝ (Fin d)) :=
      fun k ↦ cubeMidpointGrid (origin k) (2 * (2 : ℝ) ^ k) (m k)
    let Γ : Finset (EuclideanSpace ℝ (Fin d)) :=
      insert 0 ((Finset.range (K + 1)).biUnion grid)
    have hΓne : Γ.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
    have hΓcard : Γ.card ≤ n := by
      have h1 : Γ.card ≤ (∑ k ∈ Finset.range (K + 1), (grid k).card) + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_biUnion_le 1)
      have h1R : (Γ.card : ℝ) ≤ 1 + ∑ k ∈ Finset.range (K + 1), ((grid k).card : ℝ) := by
        have h' : (Γ.card : ℝ) ≤ (∑ k ∈ Finset.range (K + 1), ((grid k).card : ℝ)) + 1 := by
          exact_mod_cast h1
        linarith
      have h2 : ∑ k ∈ Finset.range (K + 1), ((grid k).card : ℝ) ≤
          ∑ k ∈ Finset.range (K + 1), (m k : ℝ) ^ d := Finset.sum_le_sum fun k _ ↦ by
        simpa only [Nat.cast_pow] using
          (Nat.cast_le (α := ℝ)).mpr (card_cubeMidpointGrid_le (origin k) (2 * (2 : ℝ) ^ k) (m k))
      have hsum_x : ∑ k ∈ Finset.range (K + 1), (x k) ^ d =
          c ^ d * (n : ℝ) * ∑ k ∈ Finset.range (K + 1), q ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hnd : ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ d = (n : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, one_div_mul_cancel hd_pos.ne',
            Real.rpow_one]
        have hqk : ((2 : ℝ) ^ (-α * (k : ℝ))) ^ d = q ^ k := by
          simp only [q, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; ring
        simp only [x, mul_pow, hnd, hqk]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
      have h7 : (Γ.card : ℝ) ≤ (n : ℝ) := calc
        (Γ.card : ℝ) ≤ 1 + ∑ k ∈ Finset.range (K + 1), (m k : ℝ) ^ d :=
            h1R.trans (add_le_add_right h2 1)
        _ ≤ 1 + ∑ k ∈ Finset.range (K + 1), (x k) ^ d := add_le_add_right
            (Finset.sum_le_sum fun k _ ↦
              pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (hx_nn k)) d) 1
        _ = 1 + c ^ d * (n : ℝ) * ∑ k ∈ Finset.range (K + 1), q ^ k := by rw [hsum_x]
        _ ≤ 1 + c ^ d * (n : ℝ) * S := by
            have := geom_sum_le_inv hq0.le hq1 (K + 1); gcongr
        _ = 1 + (1 / 2) * (n : ℝ) := by
            rw [show c ^ d * (n : ℝ) * S = (c ^ d * S) * n by ring, hc_pow]
        _ ≤ (n : ℝ) := by linarith
      exact_mod_cast h7
    refine (optQuantizationDistortion_le_of_subset edist P Set.univ r
      (Set.subset_univ _) hΓne hΓcard).trans ?_
    rw [quantizationDistortion_of_nonempty _ _ _ hΓne]
    let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
      fun k ↦ {ξ | ∀ i : Fin d, ξ i ∈ Set.Icc (-(2 : ℝ) ^ k) ((2 : ℝ) ^ k)}
    have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦ by
      rw [show B k = ⋂ i : Fin d, (EuclideanSpace.proj i) ⁻¹'
          Set.Icc (-(2 : ℝ) ^ k) ((2 : ℝ) ^ k) by ext ξ; simp [B]]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_Icc.preimage (EuclideanSpace.proj i).continuous.measurable
    have hB_compl_norm : ∀ k (ξ : EuclideanSpace ℝ (Fin d)), ξ ∈ (B k)ᶜ → (2 : ℝ) ^ k < ‖ξ‖ := by
      intro k ξ hξ
      simp only [Set.mem_compl_iff, B, Set.mem_ofPred_eq, not_forall, Set.mem_Icc,
        not_and_or, not_le] at hξ
      obtain ⟨i, hi⟩ := hξ
      exact (lt_abs.mpr (hi.symm.imp id lt_neg_of_lt_neg)).trans_le
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i)
    have hP_tail : ∀ k : ℕ, P (B k)ᶜ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * r * (1 + δ))) := by
      intro k
      let t : ℝ := (2 : ℝ) ^ ((k : ℝ) * r * (1 + δ))
      have ht_pos : 0 < t := Real.rpow_pos_of_pos zero_lt_two _
      have hmul_le : ENNReal.ofReal t * P (B k)ᶜ ≤ 1 := calc ENNReal.ofReal t * P (B k)ᶜ
        _ = ∫⁻ _ in (B k)ᶜ, ENNReal.ofReal t ∂P := by rw [setLIntegral_const]
        _ ≤ ∫⁻ ξ in (B k)ᶜ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂P := by
          refine setLIntegral_mono' (hB_meas k).compl fun ξ hξ ↦ ?_
          have ht_eq : t = ((2 : ℝ) ^ k) ^ (r * (1 + δ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; dsimp only [t]; congr 1; ring
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg ξ) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (ht_eq ▸ Real.rpow_le_rpow (by positivity)
            (hB_compl_norm k ξ hξ).le (by positivity))
        _ ≤ 1 := (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq hP_mom
      have htinv : ENNReal.ofReal t⁻¹ * ENNReal.ofReal t = 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ht_pos.le), inv_mul_cancel₀ ht_pos.ne',
          ENNReal.ofReal_one]
      have hres : P (B k)ᶜ ≤ ENNReal.ofReal t⁻¹ := calc P (B k)ᶜ
        _ = ENNReal.ofReal t⁻¹ * (ENNReal.ofReal t * P (B k)ᶜ) := by
          rw [← mul_assoc, htinv, one_mul]
        _ ≤ ENNReal.ofReal t⁻¹ * 1 := mul_le_mul_right hmul_le _
        _ = ENNReal.ofReal t⁻¹ := mul_one _
      rwa [show t⁻¹ = (2 : ℝ) ^ (-(k : ℝ) * r * (1 + δ)) by
        simp only [t, ← Real.rpow_neg zero_le_two]; congr 1; ring] at hres
    have hcover : Set.univ ⊆ B 0 ∪ (⋃ k ∈ Finset.Icc 1 K, B k \ B (k - 1)) ∪ (B K)ᶜ := by
      intro ξ _
      by_cases hK : ξ ∈ B K
      · let Sξ : Finset ℕ := (Finset.range (K + 1)).filter (fun k ↦ ξ ∈ B k)
        have hK_Sξ : K ∈ Sξ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self K), hK⟩
        let k := Sξ.min' ⟨K, hK_Sξ⟩
        have hk_mem : k ∈ Sξ := Finset.min'_mem Sξ ⟨K, hK_Sξ⟩
        have hk_le : k ≤ K :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1)
        rcases Nat.eq_zero_or_pos k with hk0 | hk1
        · left; left; exact hk0 ▸ (Finset.mem_filter.mp hk_mem).2
        · left; right
          refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk_le⟩,
            (Finset.mem_filter.mp hk_mem).2, fun hprev ↦ ?_⟩
          have hmin := Finset.min'_le Sξ (k - 1)
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprev⟩)
          omega
      · right; exact hK
    let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun ξ ↦ (Γ.inf' hΓne fun a ↦ edist ξ a) ^ r
    have hsplit : ∫⁻ ξ, f ξ ∂P ≤ (∫⁻ ξ in B 0, f ξ ∂P) +
        (∑ k ∈ Finset.Icc 1 K, ∫⁻ ξ in B k \ B (k - 1), f ξ ∂P) + (∫⁻ ξ in (B K)ᶜ, f ξ ∂P) := by
      have h1 : ∫⁻ ξ, f ξ ∂P ≤
          ∫⁻ ξ in B 0 ∪ (⋃ k ∈ Finset.Icc 1 K, B k \ B (k - 1)) ∪ (B K)ᶜ, f ξ ∂P := by
        conv_lhs => rw [← Measure.restrict_univ (μ := P)]
        exact lintegral_mono_set hcover
      exact h1.trans ((lintegral_union_le P _ _ f).trans
        (add_le_add ((lintegral_union_le P _ _ f).trans
          (add_le_add le_rfl (lintegral_biUnion_finset_le P _ _ f))) le_rfl))
    have hf_Bk : ∀ k ≤ K, ∀ ξ ∈ B k,
        f ξ ≤ ENNReal.ofReal (A₀ * (n : ℝ) ^ (-r / (d : ℝ)) *
          (2 : ℝ) ^ ((k : ℝ) * r * (1 + α))) := by
      intro k hk ξ hξ
      obtain ⟨a, ha_grid, ha_dist⟩ := cubeMidpointGrid_centered_dist_le (by positivity)
        (hmk_ge1 k hk) ξ hξ
      have ha_Γ : a ∈ Γ := Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), ha_grid⟩)
      have hdist_le : ‖ξ - a‖ ≤ (2 * Real.sqrt (d : ℝ) / c) * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) *
          (2 : ℝ) ^ ((k : ℝ) * (1 + α)) := by
        have hfrac : Real.sqrt (d : ℝ) * (2 : ℝ) ^ k / (m k : ℝ) ≤
            Real.sqrt (d : ℝ) * (2 : ℝ) ^ k / ((1 / 2 : ℝ) * x k) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (hmk_half k hk)
        refine ha_dist.trans (hfrac.trans_eq ?_)
        have hpow_n : ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ = (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
          rw [← Real.rpow_neg hn_pos.le, neg_div]
        have hpow_2 : (2 : ℝ) ^ k / (2 : ℝ) ^ (-α * (k : ℝ)) = (2 : ℝ) ^ ((k : ℝ) * (1 + α)) := by
          rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_sub zero_lt_two]; congr 1; ring
        dsimp only [x]; rw [← hpow_n, ← hpow_2]; ring
      have hrpow_le : f ξ ≤ ENNReal.ofReal (((2 * Real.sqrt (d : ℝ) / c) *
          (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) * (2 : ℝ) ^ ((k : ℝ) * (1 + α))) ^ r) := by
        refine (ENNReal.rpow_le_rpow (Finset.inf'_le _ ha_Γ) hr.le).trans ?_
        rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hdist_le hr.le)
      refine hrpow_le.trans_eq ?_; congr 1
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_mul zero_le_two, show (-(1 : ℝ) / (d : ℝ)) * r = -r / (d : ℝ) by ring,
        show (k : ℝ) * (1 + α) * r = (k : ℝ) * r * (1 + α) by ring]
    have hpiece0 : ∫⁻ ξ in B 0, f ξ ∂P ≤ ENNReal.ofReal (A₀ * (n : ℝ) ^ (-r / (d : ℝ))) := by
      calc ∫⁻ ξ in B 0, f ξ ∂P
        _ ≤ ∫⁻ _ in B 0, ENNReal.ofReal (A₀ * (n : ℝ) ^ (-r / (d : ℝ)) *
            (2 : ℝ) ^ (((0 : ℕ) : ℝ) * r * (1 + α))) ∂P :=
          setLIntegral_mono' (hB_meas 0) fun ξ hξ ↦ hf_Bk 0 (Nat.zero_le K) ξ hξ
        _ = ENNReal.ofReal (A₀ * (n : ℝ) ^ (-r / (d : ℝ))) * P (B 0) := by
          rw [setLIntegral_const]; simp
        _ ≤ ENNReal.ofReal (A₀ * (n : ℝ) ^ (-r / (d : ℝ))) * 1 :=
          mul_le_mul_right ((measure_mono (Set.subset_univ _)).trans_eq hP_univ) _
        _ = ENNReal.ofReal (A₀ * (n : ℝ) ^ (-r / (d : ℝ))) := mul_one _
    have hpiece_mid : ∑ k ∈ Finset.Icc 1 K, ∫⁻ ξ in B k \ B (k - 1), f ξ ∂P ≤
        ENNReal.ofReal (B₁ * (n : ℝ) ^ (-r / (d : ℝ))) := by
      have hterm : ∀ k ∈ Finset.Icc 1 K, ∫⁻ ξ in B k \ B (k - 1), f ξ ∂P ≤
          ENNReal.ofReal (A₀ * (2 : ℝ) ^ (r * (1 + δ)) * (n : ℝ) ^ (-r / (d : ℝ)) * q₂ ^ k) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hsubB : B k \ B (k - 1) ⊆ (B (k - 1))ᶜ := fun _ hx ↦ hx.2
        calc ∫⁻ ξ in B k \ B (k - 1), f ξ ∂P
          _ ≤ ∫⁻ _ in B k \ B (k - 1), ENNReal.ofReal (A₀ * (n : ℝ) ^ (-r / (d : ℝ)) *
              (2 : ℝ) ^ ((k : ℝ) * r * (1 + α))) ∂P :=
            setLIntegral_mono' ((hB_meas k).diff (hB_meas (k - 1))) fun ξ hξ ↦ hf_Bk k hk.2 ξ hξ.1
          _ = ENNReal.ofReal (A₀ * (n : ℝ) ^ (-r / (d : ℝ)) *
              (2 : ℝ) ^ ((k : ℝ) * r * (1 + α))) * P (B k \ B (k - 1)) := by rw [setLIntegral_const]
          _ ≤ ENNReal.ofReal (A₀ * (n : ℝ) ^ (-r / (d : ℝ)) *
              (2 : ℝ) ^ ((k : ℝ) * r * (1 + α))) *
              ENNReal.ofReal ((2 : ℝ) ^ (-((k - 1 : ℕ) : ℝ) * r * (1 + δ))) :=
            mul_le_mul_right ((measure_mono hsubB).trans (hP_tail (k - 1))) _
          _ = ENNReal.ofReal (A₀ * (2 : ℝ) ^ (r * (1 + δ)) * (n : ℝ) ^ (-r / (d : ℝ)) *
              q₂ ^ k) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
            have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk.1, Nat.cast_one]
            have hq₂k : q₂ ^ k = (2 : ℝ) ^ (-r * α * (k : ℝ)) := by
              simp only [q₂, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
            rw [hk1, hq₂k]
            calc A₀ * (n : ℝ) ^ (-r / (d : ℝ)) * (2 : ℝ) ^ ((k : ℝ) * r * (1 + α)) *
                  (2 : ℝ) ^ (-((k : ℝ) - 1) * r * (1 + δ))
              _ = A₀ * (n : ℝ) ^ (-r / (d : ℝ)) *
                  ((2 : ℝ) ^ (r * (1 + δ)) * (2 : ℝ) ^ (-r * α * (k : ℝ))) := by
                rw [mul_assoc _ ((2 : ℝ) ^ _), ← Real.rpow_add zero_lt_two,
                  ← Real.rpow_add zero_lt_two]; congr 2; dsimp [α]; ring
              _ = A₀ * (2 : ℝ) ^ (r * (1 + δ)) * (n : ℝ) ^ (-r / (d : ℝ)) *
                  (2 : ℝ) ^ (-r * α * (k : ℝ)) := by ring
      have hsum_le : ∑ k ∈ Finset.Icc 1 K, q₂ ^ k ≤ S₂ :=
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
          (fun _ _ _ ↦ by positivity)).trans (geom_sum_le_inv hq₂0.le hq₂1 (K + 1))
      calc ∑ k ∈ Finset.Icc 1 K, ∫⁻ ξ in B k \ B (k - 1), f ξ ∂P
        _ ≤ ∑ k ∈ Finset.Icc 1 K, ENNReal.ofReal
            (A₀ * (2 : ℝ) ^ (r * (1 + δ)) * (n : ℝ) ^ (-r / (d : ℝ)) * q₂ ^ k) :=
          Finset.sum_le_sum hterm
        _ = ENNReal.ofReal (A₀ * (2 : ℝ) ^ (r * (1 + δ)) * (n : ℝ) ^ (-r / (d : ℝ)) *
            ∑ k ∈ Finset.Icc 1 K, q₂ ^ k) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← Finset.mul_sum]
        _ ≤ ENNReal.ofReal (B₁ * (n : ℝ) ^ (-r / (d : ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc A₀ * (2 : ℝ) ^ (r * (1 + δ)) * (n : ℝ) ^ (-r / (d : ℝ)) *
                ∑ k ∈ Finset.Icc 1 K, q₂ ^ k
            _ ≤ A₀ * (2 : ℝ) ^ (r * (1 + δ)) * (n : ℝ) ^ (-r / (d : ℝ)) * S₂ := by gcongr
            _ = B₁ * (n : ℝ) ^ (-r / (d : ℝ)) := by simp only [B₁]; ring
    have hpiece_tail : ∫⁻ ξ in (B K)ᶜ, f ξ ∂P ≤ ENNReal.ofReal (B₂ * (n : ℝ) ^ (-r / (d : ℝ))) := by
      have hK_bound : ((2 : ℝ) ^ K) ^ (-r * δ) ≤ B₂ * (n : ℝ) ^ (-r / (d : ℝ)) := by
        have hcx : c * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * (2 : ℝ) ^ (-α) < ((2 : ℝ) ^ K) ^ α := by
          have heq : (2 : ℝ) ^ (-α) * (2 : ℝ) ^ (-α * (K : ℝ)) =
              (2 : ℝ) ^ (-α * ((K + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add zero_lt_two]; congr 1; push_cast; ring
          have h2 : c * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * (2 : ℝ) ^ (-α) *
              (2 : ℝ) ^ (-α * (K : ℝ)) < 1 := by
            rw [mul_assoc _ ((2 : ℝ) ^ (-α)) _, heq]; exact hx_succ_lt
          have h3 : (2 : ℝ) ^ (-α * (K : ℝ)) * ((2 : ℝ) ^ K) ^ α = 1 := by
            rw [← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_add zero_lt_two, show -α * (K : ℝ) + (K : ℝ) * α = 0 by ring,
              Real.rpow_zero]
          calc c * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * (2 : ℝ) ^ (-α)
            _ = (c * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * (2 : ℝ) ^ (-α) *
                (2 : ℝ) ^ (-α * (K : ℝ))) * ((2 : ℝ) ^ K) ^ α := by
              rw [mul_assoc _ ((2 : ℝ) ^ (-α * (K : ℝ))) (((2 : ℝ) ^ K) ^ α), h3, mul_one]
            _ < 1 * ((2 : ℝ) ^ K) ^ α := by gcongr
            _ = ((2 : ℝ) ^ K) ^ α := one_mul _
        have hpow2r : c ^ (2 * r) * (n : ℝ) ^ (2 * r / (d : ℝ)) * (2 : ℝ) ^ (-r * δ) ≤
            ((2 : ℝ) ^ K) ^ (r * δ) := by
          have h1 := Real.rpow_le_rpow (by positivity) hcx.le (by positivity : 0 ≤ 2 * r)
          have hlhs : (c * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * (2 : ℝ) ^ (-α)) ^ (2 * r) =
              c ^ (2 * r) * (n : ℝ) ^ (2 * r / (d : ℝ)) * (2 : ℝ) ^ (-r * δ) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le,
              ← Real.rpow_mul zero_le_two,
              show (1 : ℝ) / (d : ℝ) * (2 * r) = 2 * r / (d : ℝ) by ring,
              show -α * (2 * r) = -r * δ by dsimp [α]; ring]
          have hrhs : (((2 : ℝ) ^ K) ^ α) ^ (2 * r) = ((2 : ℝ) ^ K) ^ (r * δ) := by
            rw [← Real.rpow_mul (by positivity)]; congr 1; dsimp [α]; ring
          rwa [hlhs, hrhs] at h1
        have hn_le : (n : ℝ) ^ (r / (d : ℝ)) ≤ (n : ℝ) ^ (2 * r / (d : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
            (div_le_div_of_nonneg_right (by linarith) hd_pos.le)
        have hlower : c ^ (2 * r) * (2 : ℝ) ^ (-r * δ) * (n : ℝ) ^ (r / (d : ℝ)) ≤
            ((2 : ℝ) ^ K) ^ (r * δ) :=
          (by gcongr : c ^ (2 * r) * (2 : ℝ) ^ (-r * δ) * (n : ℝ) ^ (r / (d : ℝ)) ≤
            c ^ (2 * r) * (2 : ℝ) ^ (-r * δ) * (n : ℝ) ^ (2 * r / (d : ℝ))).trans (by linarith)
        calc ((2 : ℝ) ^ K) ^ (-r * δ)
          _ = (((2 : ℝ) ^ K) ^ (r * δ))⁻¹ := by rw [← Real.rpow_neg (by positivity), neg_mul]
          _ ≤ (c ^ (2 * r) * (2 : ℝ) ^ (-r * δ) * (n : ℝ) ^ (r / (d : ℝ)))⁻¹ :=
            inv_anti₀ (by positivity) hlower
          _ = B₂ * (n : ℝ) ^ (-r / (d : ℝ)) := by
            simp only [B₂, mul_inv, ← Real.rpow_neg hc_pos.le, ← Real.rpow_neg zero_le_two,
              ← Real.rpow_neg hn_pos.le]
            rw [show -(-r * δ) = r * δ by ring, show -(2 * r) = -2 * r by ring,
              show -(r / (d : ℝ)) = -r / (d : ℝ) by ring]; ring
      calc ∫⁻ ξ in (B K)ᶜ, f ξ ∂P
        _ ≤ ∫⁻ ξ in (B K)ᶜ, ENNReal.ofReal (B₂ * (n : ℝ) ^ (-r / (d : ℝ))) *
            ‖ξ‖ₑ ^ (r * (1 + δ)) ∂P := by
          refine setLIntegral_mono' (hB_meas K).compl fun ξ hξ ↦ ?_
          have hnorm_gt : (2 : ℝ) ^ K < ‖ξ‖ := hB_compl_norm K ξ hξ
          have hξ_pos : 0 < ‖ξ‖ := (by positivity : (0 : ℝ) < (2 : ℝ) ^ K).trans hnorm_gt
          have hinf_le : f ξ ≤ ‖ξ‖ₑ ^ r := (ENNReal.rpow_le_rpow
            (Finset.inf'_le _ (Finset.mem_insert_self 0 _)) hr.le).trans_eq (by
              rw [edist_dist, dist_zero_right, ofReal_norm])
          have hr_real : ‖ξ‖ ^ r ≤ ((2 : ℝ) ^ K) ^ (-r * δ) * ‖ξ‖ ^ (r * (1 + δ)) := by
            have h1 : ((2 : ℝ) ^ K) ^ (r * δ) ≤ ‖ξ‖ ^ (r * δ) :=
              Real.rpow_le_rpow (by positivity) hnorm_gt.le (by positivity)
            have h3 : ‖ξ‖ ^ (-(r * δ)) ≤ ((2 : ℝ) ^ K) ^ (-r * δ) := by
              rw [Real.rpow_neg hξ_pos.le]
              exact (inv_anti₀ (by positivity) h1).trans_eq
                (by rw [← Real.rpow_neg (by positivity), neg_mul])
            rw [show ‖ξ‖ ^ r = ‖ξ‖ ^ (-(r * δ)) * ‖ξ‖ ^ (r * (1 + δ)) by
              rw [← Real.rpow_add hξ_pos]; congr 1; ring]
            exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hξ_pos.le _)
          have hle_enn := ENNReal.ofReal_le_ofReal
            (hr_real.trans (mul_le_mul_of_nonneg_right hK_bound (Real.rpow_nonneg hξ_pos.le _)))
          rw [← ENNReal.ofReal_rpow_of_nonneg hξ_pos.le hr.le, ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_rpow_of_nonneg hξ_pos.le (by positivity), ofReal_norm] at hle_enn
          exact hinf_le.trans hle_enn
        _ = ENNReal.ofReal (B₂ * (n : ℝ) ^ (-r / (d : ℝ))) *
            ∫⁻ ξ in (B K)ᶜ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (B₂ * (n : ℝ) ^ (-r / (d : ℝ))) * 1 := mul_le_mul_right
          ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq hP_mom) _
        _ = ENNReal.ofReal (B₂ * (n : ℝ) ^ (-r / (d : ℝ))) := mul_one _
    calc ∫⁻ ξ, f ξ ∂P
      _ ≤ ENNReal.ofReal (A₀ * (n : ℝ) ^ (-r / (d : ℝ))) +
          ENNReal.ofReal (B₁ * (n : ℝ) ^ (-r / (d : ℝ))) +
          ENNReal.ofReal (B₂ * (n : ℝ) ^ (-r / (d : ℝ))) :=
        hsplit.trans (add_le_add (add_le_add hpiece0 hpiece_mid) hpiece_tail)
      _ = ENNReal.ofReal ((A₀ + B₁ + B₂) * (n : ℝ) ^ (-r / (d : ℝ))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (C ^ r) * ENNReal.ofReal ((n : ℝ) ^ (-r / (d : ℝ))) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hC_pos.le r), hCr]
        refine ENNReal.ofReal_le_ofReal ?_
        have hnn : 0 ≤ 2 * (n₀ : ℝ) ^ (r / (d : ℝ)) * (n : ℝ) ^ (-r / (d : ℝ)) := by positivity
        linarith [show M_const * (n : ℝ) ^ (-r / (d : ℝ)) =
          2 * (n₀ : ℝ) ^ (r / (d : ℝ)) * (n : ℝ) ^ (-r / (d : ℝ)) +
            (A₀ + B₁ + B₂) * (n : ℝ) ^ (-r / (d : ℝ)) by simp only [M_const]; ring]

/-- Euclidean Pierce bound on Borel probability measures. -/
private lemma pierce_prob_edist {d : ℕ} (hd : 1 ≤ d) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (EuclideanSpace ℝ (Fin d))), P Set.univ = 1 →
      ∀ n : ℕ, 1 ≤ n →
        optQuantizationDistortion edist P Set.univ r n ≤
          ENNReal.ofReal (C ^ r) * ENNReal.ofReal ((n : ℝ) ^ (-r / (d : ℝ))) *
            (∫⁻ ξ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂P) ^ (1 / (1 + δ)) := by
  obtain ⟨C, hC_pos, hunit⟩ := pierce_unit_moment hd hr hδ
  refine ⟨C, hC_pos, fun P hP_univ n hn ↦ ?_⟩
  set M : ℝ≥0∞ := ∫⁻ ξ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂P
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  by_cases hM_top : M = ⊤
  · have hA0 : ENNReal.ofReal (C ^ r) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hC_pos r)).ne'
    have hB0 : ENNReal.ofReal ((n : ℝ) ^ (-r / (d : ℝ))) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hn_pos _)).ne'
    rw [hM_top, ENNReal.top_rpow_of_pos (one_div_pos.mpr (by linarith)),
      ENNReal.mul_top (mul_ne_zero hA0 hB0)]
    exact le_top
  by_cases hM0 : M = 0
  · have hae : ∀ᵐ ξ ∂P, ‖ξ‖ₑ ^ (r * (1 + δ)) = 0 :=
      (lintegral_eq_zero_iff (continuous_eNorm.measurable.pow_const _)).mp hM0
    have hae0 : ∀ᵐ ξ ∂P, edist ξ 0 ^ r = 0 := by
      filter_upwards [hae] with ξ hξ
      rcases ENNReal.rpow_eq_zero_iff.mp hξ with ⟨h, _⟩ | ⟨_, hneg⟩
      · rw [edist_dist, dist_zero_right, ofReal_norm, h, ENNReal.zero_rpow_of_pos hr]
      · exact absurd hneg (not_lt.mpr (mul_pos hr (by linarith)).le)
    refine (optQuantizationDistortion_le_of_subset edist P Set.univ r
      (Set.subset_univ _) (Finset.singleton_nonempty 0) (by simpa using hn)).trans ?_
    rw [quantizationDistortion_singleton, lintegral_congr_ae hae0, lintegral_zero]
    exact bot_le
  set m₀ : ℝ := M.toReal
  have hm₀_pos : 0 < m₀ := ENNReal.toReal_pos hM0 hM_top
  have hm₀_eq : ENNReal.ofReal m₀ = M := ENNReal.ofReal_toReal hM_top
  set s : ℝ := m₀ ^ (1 / (r * (1 + δ)))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hm₀_pos _
  set f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun ξ ↦ s⁻¹ • ξ
  have hf_meas : Measurable f := (continuous_const_smul s⁻¹).measurable
  set Q : Measure (EuclideanSpace ℝ (Fin d)) := P.map f
  have hQ_univ : Q Set.univ = 1 := by
    rw [Measure.map_apply hf_meas MeasurableSet.univ, Set.preimage_univ, hP_univ]
  have hQ_mom : ∫⁻ y, ‖y‖ₑ ^ (r * (1 + δ)) ∂Q = 1 := by
    rw [lintegral_map (continuous_eNorm.measurable.pow_const _) hf_meas]
    have hpos_rδ : 0 < r * (1 + δ) := mul_pos hr (by linarith)
    have hpow_s : s⁻¹ ^ (r * (1 + δ)) = m₀⁻¹ := by
      rw [Real.inv_rpow hs_pos.le]; congr 1
      simp only [s, ← Real.rpow_mul hm₀_pos.le, one_div_mul_cancel hpos_rδ.ne', Real.rpow_one]
    have hpt : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖f ξ‖ₑ ^ (r * (1 + δ))) =
        fun ξ ↦ ENNReal.ofReal m₀⁻¹ * ‖ξ‖ₑ ^ (r * (1 + δ)) := by
      ext ξ; simp only [f]
      rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
        ENNReal.ofReal_mul (inv_nonneg.mpr hs_pos.le),
        ENNReal.mul_rpow_of_nonneg _ _ hpos_rδ.le,
        ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hs_pos.le) hpos_rδ.le, hpow_s, ofReal_norm]
    rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    change ENNReal.ofReal m₀⁻¹ * M = 1
    rw [← hm₀_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hm₀_pos.le), inv_mul_cancel₀ hm₀_pos.ne',
      ENNReal.ofReal_one]
  have hP_eq : P = Q.map (fun y ↦ s • y + 0) := by
    change P = (P.map f).map (fun y ↦ s • y + 0)
    rw [Measure.map_map (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ s • y + 0)
      hf_meas, show (fun y ↦ s • y + 0) ∘ f = id by ext ξ; simp [f, hs_pos.ne'], Measure.map_id]
  have hscale := optQuantizationDistortion_edist_map_smul_add Q hs_pos.ne' 0 hr.le n
  rw [← hP_eq, abs_of_pos hs_pos] at hscale
  have hsr : ENNReal.ofReal s ^ r = M ^ (1 / (1 + δ)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hs_pos.le hr.le, show s ^ r = m₀ ^ (1 / (1 + δ)) by
      simp only [s, ← Real.rpow_mul hm₀_pos.le]; congr 1
      field_simp [hr.ne', (by linarith : 1 + δ ≠ 0)],
      ← ENNReal.ofReal_rpow_of_nonneg hm₀_pos.le (by positivity), hm₀_eq]
  rw [hscale, hsr]
  exact (mul_le_mul_right (hunit Q hQ_univ hQ_mom n hn) _).trans_eq (by ring)

/-- **Pierce's Lemma** (sub-probability distortion bound for any positive-definite seminorm `N`
on `ℝ^d`, `d ≥ 1`, `r > 0`, `δ > 0`). -/
theorem exists_pierce_bound_subprob {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), μ Set.univ ≤ 1 →
      ∀ n : ℕ, 1 ≤ n →
        optQuantizationDistortion (seminormDist N) μ Set.univ r n ≤
          ENNReal.ofReal (C ^ r) * ENNReal.ofReal ((n : ℝ) ^ (-r / (d : ℝ))) *
            (∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r * (1 + δ)) ∂μ) ^ (1 / (1 + δ)) := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hbd⟩ := Seminorm.exists_pos_le_norm_le N hN
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  obtain ⟨C₀, hC₀, hprob⟩ := pierce_prob_edist hd hr hδ
  let C : ℝ := (c₂ / c₁) * C₀
  have hC : 0 < C := mul_pos (div_pos hc₂ hc₁) hC₀
  refine ⟨C, hC, fun μ hμ n hn ↦ ?_⟩
  by_cases hμ0 : μ Set.univ = 0
  · have hzero : μ = 0 := Measure.measure_univ_eq_zero.mp hμ0
    refine (optQuantizationDistortion_le_of_subset (seminormDist N) μ Set.univ r
      (Set.subset_univ _) (Finset.singleton_nonempty 0) (by simpa using hn)).trans ?_
    rw [quantizationDistortion_singleton, hzero, lintegral_zero_measure]
    exact bot_le
  set p : ℝ≥0∞ := μ Set.univ
  have hp0 : p ≠ 0 := hμ0
  have hptop : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hμ
  set P : Measure (EuclideanSpace ℝ (Fin d)) := p⁻¹ • μ
  have hP_univ : P Set.univ = 1 := by
    simp [P, p, ENNReal.inv_mul_cancel hp0 hptop]
  have hμ_eq : μ = p • P := by
    simp only [P, smul_smul, ENNReal.mul_inv_cancel hp0 hptop, one_smul]
  have hdist_smul : optQuantizationDistortion (seminormDist N) μ Set.univ r n =
      p * optQuantizationDistortion (seminormDist N) P Set.univ r n := by
    rw [hμ_eq]
    simp_rw [optQuantizationDistortion_def, ENNReal.mul_iInf_of_ne hp0 hptop]
    refine iInf_congr fun Γ ↦ iInf_congr fun _ ↦ iInf_congr fun hΓne ↦ iInf_congr fun _ ↦ ?_
    rw [quantizationDistortion_of_nonempty _ _ _ hΓne,
      quantizationDistortion_of_nonempty _ _ _ hΓne, lintegral_smul_measure, smul_eq_mul]
  have hdist_N : optQuantizationDistortion (seminormDist N) P Set.univ r n ≤
      ENNReal.ofReal c₂ ^ r * optQuantizationDistortion edist P Set.univ r n := by
    have hcost : ∀ ξ a : EuclideanSpace ℝ (Fin d),
        seminormDist N ξ a ≤ ENNReal.ofReal c₂ * edist ξ a := fun ξ a ↦ by
      rw [seminormDist_def, edist_dist, dist_eq_norm, ← ENNReal.ofReal_mul hc₂.le]
      exact ENNReal.ofReal_le_ofReal (hbd (ξ - a)).2
    exact (optQuantizationDistortion_mono_cost hcost P Set.univ hr.le n).trans_eq
      (optQuantizationDistortion_smul_cost edist P Set.univ
        (ENNReal.ofReal_pos.mpr hc₂).ne' ENNReal.ofReal_ne_top hr.le n)
  have hmom_P : (∫⁻ ξ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂P) ^ (1 / (1 + δ)) ≤
      ENNReal.ofReal (c₁⁻¹ ^ r) *
        (∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r * (1 + δ)) ∂P) ^ (1 / (1 + δ)) := by
    have hpt : ∀ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ₑ ^ (r * (1 + δ)) ≤
        ENNReal.ofReal (c₁⁻¹ ^ (r * (1 + δ))) * ENNReal.ofReal (N ξ) ^ (r * (1 + δ)) := fun ξ ↦ by
      have hle : ‖ξ‖ ≤ c₁⁻¹ * N ξ := calc ‖ξ‖
        _ = c₁⁻¹ * (c₁ * ‖ξ‖) := by field_simp [hc₁.ne']
        _ ≤ c₁⁻¹ * N ξ := mul_le_mul_of_nonneg_left (hbd ξ).1 (inv_nonneg.mpr hc₁.le)
      calc ‖ξ‖ₑ ^ (r * (1 + δ))
        _ ≤ (ENNReal.ofReal c₁⁻¹ * ENNReal.ofReal (N ξ)) ^ (r * (1 + δ)) := by
          refine ENNReal.rpow_le_rpow ?_ (by positivity)
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₁.le)]
          exact ENNReal.ofReal_le_ofReal hle
        _ = ENNReal.ofReal (c₁⁻¹ ^ (r * (1 + δ))) * ENNReal.ofReal (N ξ) ^ (r * (1 + δ)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hc₁.le) (by positivity)]
    have hint_le : ∫⁻ ξ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂P ≤
        ENNReal.ofReal (c₁⁻¹ ^ (r * (1 + δ))) * ∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r * (1 + δ)) ∂P :=
      (lintegral_mono hpt).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
    refine (ENNReal.rpow_le_rpow hint_le (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hc₁.le) _) (by positivity),
      ← Real.rpow_mul (inv_nonneg.mpr hc₁.le)]
    congr 3; field_simp [(by linarith : 1 + δ ≠ 0)]
  have hP_to_μ : p * (∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r * (1 + δ)) ∂P) ^ (1 / (1 + δ)) ≤
      (∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r * (1 + δ)) ∂μ) ^ (1 / (1 + δ)) := by
    rw [show ∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r * (1 + δ)) ∂P =
        p⁻¹ * ∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r * (1 + δ)) ∂μ by
      simp [P, lintegral_smul_measure, smul_eq_mul],
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← mul_assoc]
    have hp_split : p = p ^ (δ / (1 + δ)) * p ^ (1 / (1 + δ)) := by
      rw [← ENNReal.rpow_add _ _ hp0 hptop, show δ / (1 + δ) + 1 / (1 + δ) = 1 by
        field_simp [(by linarith : 1 + δ ≠ 0)]; ring, ENNReal.rpow_one]
    have hp_mul : p * p⁻¹ ^ (1 / (1 + δ)) ≤ 1 := calc p * p⁻¹ ^ (1 / (1 + δ))
      _ = (p ^ (δ / (1 + δ)) * p ^ (1 / (1 + δ))) * p⁻¹ ^ (1 / (1 + δ)) := by
        conv_lhs => arg 1; rw [hp_split]
      _ = p ^ (δ / (1 + δ)) * (p * p⁻¹) ^ (1 / (1 + δ)) := by
        rw [mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      _ ≤ 1 := by rw [ENNReal.mul_inv_cancel hp0 hptop, ENNReal.one_rpow, mul_one]
                  exact ENNReal.rpow_le_one hμ (by positivity)
    exact (mul_le_mul_left hp_mul _).trans_eq (one_mul _)
  have hC_eq : ENNReal.ofReal c₂ ^ r * ENNReal.ofReal (C₀ ^ r) * ENNReal.ofReal (c₁⁻¹ ^ r) =
      ENNReal.ofReal (C ^ r) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hc₂.le hr.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hc₂.le r), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; simp only [C, div_eq_mul_inv, Real.mul_rpow (mul_nonneg hc₂.le
      (inv_nonneg.mpr hc₁.le)) hC₀.le, Real.mul_rpow hc₂.le (inv_nonneg.mpr hc₁.le)]; ring
  calc optQuantizationDistortion (seminormDist N) μ Set.univ r n
    _ = p * optQuantizationDistortion (seminormDist N) P Set.univ r n := hdist_smul
    _ ≤ p * (ENNReal.ofReal c₂ ^ r * (ENNReal.ofReal (C₀ ^ r) *
        ENNReal.ofReal ((n : ℝ) ^ (-r / (d : ℝ))) *
          (ENNReal.ofReal (c₁⁻¹ ^ r) *
            (∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r * (1 + δ)) ∂P) ^ (1 / (1 + δ))))) :=
      mul_le_mul_right (hdist_N.trans (mul_le_mul_right ((hprob P hP_univ n hn).trans
        (mul_le_mul_right hmom_P _)) _)) _
    _ = ENNReal.ofReal (C ^ r) * ENNReal.ofReal ((n : ℝ) ^ (-r / (d : ℝ))) *
        (p * (∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r * (1 + δ)) ∂P) ^ (1 / (1 + δ))) := by
      rw [← hC_eq]; ring
    _ ≤ ENNReal.ofReal (C ^ r) * ENNReal.ofReal ((n : ℝ) ^ (-r / (d : ℝ))) *
        (∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r * (1 + δ)) ∂μ) ^ (1 / (1 + δ)) :=
      mul_le_mul_right hP_to_μ _

/-- **Pierce's Lemma** (`L^r`-error form for any positive-definite seminorm `N` on `ℝ^d`
and any sub-probability Borel measure `μ`). -/
theorem exists_pierce_bound_error {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), μ Set.univ ≤ 1 →
      ∀ n : ℕ, 1 ≤ n →
        optQuantizationError (seminormDist N) μ Set.univ r n ≤
          ENNReal.ofReal C * ENNReal.ofReal ((n : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) *
            (∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r * (1 + δ)) ∂μ) ^ (1 / (r * (1 + δ))) := by
  obtain ⟨C, hC, hbound⟩ := exists_pierce_bound_subprob hd N hN hr hδ
  refine ⟨C, hC, fun μ hμ n hn ↦ ?_⟩
  have hr_inv : 0 ≤ 1 / r := one_div_nonneg.mpr hr.le
  have h1 := ENNReal.rpow_le_rpow (hbound μ hμ n hn) hr_inv
  rw [← optQuantizationError_def, ENNReal.mul_rpow_of_nonneg _ _ hr_inv,
    ENNReal.mul_rpow_of_nonneg _ _ hr_inv,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC.le r) hr_inv,
    ← Real.rpow_mul hC.le, mul_one_div_cancel hr.ne', Real.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) hr_inv,
    ← Real.rpow_mul (Nat.cast_nonneg n),
    show (-r / (d : ℝ)) * (1 / r) = -(1 : ℝ) / (d : ℝ) by field_simp [hr.ne'],
    ← ENNReal.rpow_mul,
    show (1 / (1 + δ)) * (1 / r) = 1 / (r * (1 + δ)) by
      field_simp [(by linarith : (0 : ℝ) < 1 + δ), hr.ne']] at h1
  exact h1

/-- **Pierce's Lemma** specialized to the Euclidean extended distance `edist`. -/
theorem exists_pierce_bound_edist {d : ℕ} (hd : 1 ≤ d) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), μ Set.univ ≤ 1 →
      ∀ n : ℕ, 1 ≤ n →
        optQuantizationError edist μ Set.univ r n ≤
          ENNReal.ofReal C * ENNReal.ofReal ((n : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) *
            (∫⁻ ξ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂μ) ^ (1 / (r * (1 + δ))) := by
  obtain ⟨C, hC, hbound⟩ := exists_pierce_bound_error hd
    (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) (fun _ h ↦ norm_eq_zero.mp h) hr hδ
  refine ⟨C, hC, fun μ hμ n hn ↦ ?_⟩
  simpa [seminormDist_normSeminorm_eq_edist, ofReal_norm] using hbound μ hμ n hn

/-- **Centered Pierce's Lemma** for Euclidean `edist`: translates the moment center to any
`a ∈ ℝ^d`, bounding `optQuantizationError edist P Set.univ r n` by the infimum over `a`. -/
theorem exists_pierce_bound_edist_centered {d : ℕ} (hd : 1 ≤ d) {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (EuclideanSpace ℝ (Fin d))), P Set.univ ≤ 1 →
      ∀ n : ℕ, 1 ≤ n →
        optQuantizationError edist P Set.univ r n ≤
          ENNReal.ofReal C * ENNReal.ofReal ((n : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) *
            ⨅ a : EuclideanSpace ℝ (Fin d),
              (∫⁻ ξ, edist ξ a ^ (r * (1 + δ)) ∂P) ^ (1 / (r * (1 + δ))) := by
  obtain ⟨C, hC, hbound⟩ := exists_pierce_bound_edist hd hr hδ
  refine ⟨C, hC, fun P hP n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [ENNReal.mul_iInf_of_ne
    (mul_ne_zero (ENNReal.ofReal_pos.mpr hC).ne'
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hn_pos _)).ne')
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  refine le_iInf fun a ↦ ?_
  set f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun ξ ↦ (1 : ℝ) • ξ + (-a)
  have hf_meas : Measurable f := ((continuous_const_smul (1 : ℝ)).add continuous_const).measurable
  set Pa : Measure (EuclideanSpace ℝ (Fin d)) := P.map f
  have hPa_univ : Pa Set.univ ≤ 1 := by
    rwa [Measure.map_apply hf_meas MeasurableSet.univ, Set.preimage_univ]
  have hopt_eq : optQuantizationError edist Pa Set.univ r n =
      optQuantizationError edist P Set.univ r n := by
    simpa [Pa, f] using optQuantizationError_edist_map_smul_add P one_ne_zero (-a) hr n
  have hmom_eq : ∫⁻ y, ‖y‖ₑ ^ (r * (1 + δ)) ∂Pa = ∫⁻ ξ, edist ξ a ^ (r * (1 + δ)) ∂P := by
    rw [lintegral_map (continuous_eNorm.measurable.pow_const _) hf_meas]
    exact lintegral_congr fun ξ ↦ by
      simp only [f, one_smul, ← sub_eq_add_neg, edist_dist, dist_eq_norm, ofReal_norm]
  rw [← hopt_eq, ← hmom_eq]; exact hbound Pa hPa_univ n hn

/-- Real-valued **Pierce's Lemma** when the `(r * (1 + δ))`-th moment is finite. -/
theorem exists_pierce_bound_real {d : ℕ} (hd : 1 ≤ d) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (EuclideanSpace ℝ (Fin d))), P Set.univ ≤ 1 →
      ∫⁻ ξ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂P < ⊤ → ∀ n : ℕ, 1 ≤ n →
        realOptQuantizationError edist P Set.univ r n ≤
          C * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) *
            (∫⁻ ξ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂P).toReal ^ (1 / (r * (1 + δ))) := by
  obtain ⟨C, hC, hbound⟩ := exists_pierce_bound_edist hd hr hδ
  refine ⟨C, hC, fun P hP hmom n hn ↦ ?_⟩
  have hM_eq : (∫⁻ ξ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂P) ^ (1 / (r * (1 + δ))) =
      ENNReal.ofReal ((∫⁻ ξ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂P).toReal ^ (1 / (r * (1 + δ)))) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hmom.ne]
  have hle := hbound P hP n hn
  rw [hM_eq, ← ENNReal.ofReal_mul hC.le,
    ← ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg n) _))] at hle
  rw [realOptQuantizationError_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle

end Pierce

end InformationTheory

end
