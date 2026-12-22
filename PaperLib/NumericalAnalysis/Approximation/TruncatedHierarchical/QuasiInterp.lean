module

public import PaperLib.NumericalAnalysis.Approximation.TruncatedHierarchical.Basic

/-!
# Truncated Hierarchical B-Splines: Partition of Unity, Independence, and Quasi-Interpolation

Develops the global properties of multi-level Giannelli–Jüttler–Speleers (2012) THB-splines,
mass-preserving quasi-interpolation, and concrete non-vacuity and sharpness witnesses:

1. **Partition of unity**: `sum_truncCoeff_add_indicator_eq_one` and `sum_truncBasis_eq_one`.
2. **Global linear independence**: `linearIndependent_truncBasis` on `openBox a b` via open
   subbox extraction inside `(openSupport ℓ j \ Ω (ℓ + 1)) ∩ meshElement` and multivariable
   polynomial extension.
3. **Integral positivity and mass-preserving quasi-interpolation**: `integrableOn_truncBasis`,
   `integral_truncBasis_pos`, `thbQuasiInterpCoeff`, `thbQuasiInterp`, `thbQuasiInterpCoeff_const`,
   `thbQuasiInterp_const`, and `integral_thbQuasiInterp_eq`.
4. **Non-vacuity and sharpness witnesses**: `exists_thb_two_level_linear_witness`,
   `exists_thb_untruncated_not_partition_witness`, and
   `exists_thb_non_nested_not_partition_witness`.

## Main declarations

* `BSpline.sum_truncCoeff_add_indicator_eq_one`, `BSpline.sum_truncBasis_eq_one`
* `BSpline.linearIndependent_truncBasis`
* `BSpline.integrableOn_truncBasis`, `BSpline.integral_truncBasis_pos`
* `BSpline.thbQuasiInterpCoeff`, `BSpline.thbQuasiInterp`, `BSpline.thbQuasiInterpCoeff_const`,
  `BSpline.thbQuasiInterp_const`, `BSpline.integral_thbQuasiInterp_eq`
* `BSpline.exists_thb_two_level_linear_witness`,
  `BSpline.exists_thb_untruncated_not_partition_witness`,
  `BSpline.exists_thb_non_nested_not_partition_witness`

## References

* S. C. Divi, C. V. Verhoosel, F. Auricchio, A. Reali, E. H. van Brummelen, *Topology-preserving
  Scan-based Immersed Isogeometric Analysis*, arXiv:2106.12347 (2021) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Finset
open MeasureTheory hiding integral_add integral_sub integral_const_mul integral_zero
  integral_nonneg

namespace BSpline

section THBQuasiInterp

attribute [local instance 10] Classical.propDecidable

variable {n : ℕ}

private lemma sum_tensorRefineCoeff_eq_one
    {k : Fin n → ℕ → ℝ} {p m : Fin n → ℕ} {a b : Fin n → ℝ}
    (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i))
    (q : TensorIndex p (fun i ↦ m i + (m i - 2 * p i - 1))) :
    ∑ u : TensorIndex p m,
      tensorRefineCoeff k p m (fun i ↦ (u i).val) (fun i ↦ (q i).val) = 1 := by
  simp_rw [tensorRefineCoeff_def]
  rw [← Fintype.prod_sum (fun i (u : Fin (numBasis (p i) (m i))) ↦
    refineCoeff (k i) (p i) (m i) u.val (q i).val)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun u ↦ refineCoeff (k i) (p i) (m i) u (q i).val)
    (numBasis (p i) (m i)), numBasis_def]
  exact sum_refineCoeff_eq_one (hk i) (by simpa [numBasis_def] using (q i).isLt)

/-! ### 1. Partition of Unity -/

/-- Exact GJS partition-of-unity coefficient invariant at level `r ≤ L`: the sum of level-`r`
  truncated expansion coefficients from selected ancestors `ℓ < r` plus the active-interior
  indicator `1_{closedSupport ⊆ Ω r}` equals `1` for every level-`r` basis index `q`. -/
theorem sum_truncCoeff_add_indicator_eq_one
    {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))} {k₀ : Fin n → ℕ → ℝ} {p m₀ : Fin n → ℕ}
    {a b : Fin n → ℝ} (hk₀ : ∀ i, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i))
    (L : ℕ) (hΩ_nested : ∀ r < L, Ω (r + 1) ⊆ Ω r) (hΩ₀ : closedBox a b ⊆ Ω 0) :
    ∀ r ≤ L, ∀ q : TensorIndex p (dyadicLastIdx p m₀ r),
      (∑ ℓ ∈ Finset.range r, ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ),
        if IsTHBSelected Ω k₀ p m₀ L ℓ j then
          truncCoeff Ω k₀ p m₀ ℓ (fun i ↦ (j i).val) r (fun i ↦ (q i).val)
        else 0) +
        (if closedSupport (dyadicKnot k₀ p m₀ r) p (fun i ↦ (q i).val) ⊆ Ω r then 1 else 0) =
          1 := by
  intro r hrL
  induction r with
  | zero =>
    intro q
    have hsub : closedSupport (dyadicKnot k₀ p m₀ 0) p (fun i ↦ (q i).val) ⊆ Ω 0 :=
      (closedSupport_subset_closedBox (isSimpleOpenKnot_dyadicKnot hk₀ 0) _).trans hΩ₀
    rw [Finset.range_zero, Finset.sum_empty, zero_add, ite_eq_left hsub]
  | succ r ih =>
    intro q
    have hr_lt : r < L := hrL
    have hk_r := isSimpleOpenKnot_dyadicKnot hk₀ r
    by_cases hqin :
        closedSupport (dyadicKnot k₀ p m₀ (r + 1)) p (fun i ↦ (q i).val) ⊆ Ω (r + 1)
    · have hzero : ∀ ℓ ∈ Finset.range (r + 1), ∀ j : TensorIndex p (dyadicLastIdx p m₀ ℓ),
          (if IsTHBSelected Ω k₀ p m₀ L ℓ j then
            truncCoeff Ω k₀ p m₀ ℓ (fun i ↦ (j i).val) (r + 1) (fun i ↦ (q i).val)
          else 0) = 0 := by
        intro ℓ hℓ j
        have hℓr : ℓ ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
        rw [truncCoeff_succ_of_le Ω k₀ p m₀ hℓr, truncStep_eq_zero_of_subset _ _ _ _ _ _ hqin]
        simp
      rw [Finset.sum_eq_zero fun ℓ hℓ ↦ Finset.sum_eq_zero fun j _ ↦ hzero ℓ hℓ j,
        ite_eq_left hqin, zero_add]
    · have ih_r := ih (by omega)
      have hsplit_u (u : TensorIndex p (dyadicLastIdx p m₀ r)) :
          (if closedSupport (dyadicKnot k₀ p m₀ r) p (fun i ↦ (u i).val) ⊆ Ω r then
            (1 : ℝ) else 0) =
            (if IsTHBSelected Ω k₀ p m₀ L r u then 1 else 0) +
              (if closedSupport (dyadicKnot k₀ p m₀ r) p (fun i ↦ (u i).val) ⊆ Ω (r + 1) then
                1 else 0) := by
        rw [isTHBSelected_lt_iff Ω k₀ p m₀ hr_lt u]
        by_cases h1 : closedSupport (dyadicKnot k₀ p m₀ r) p (fun i ↦ (u i).val) ⊆ Ω r <;>
          by_cases h2 :
            closedSupport (dyadicKnot k₀ p m₀ r) p (fun i ↦ (u i).val) ⊆ Ω (r + 1)
        · simp [h1, h2]
        · simp [h1, h2]
        · exact absurd (h2.trans (hΩ_nested r hr_lt)) h1
        · simp [h1, h2]
      have hdrop_u (u : TensorIndex p (dyadicLastIdx p m₀ r)) :
          (if closedSupport (dyadicKnot k₀ p m₀ r) p (fun i ↦ (u i).val) ⊆ Ω (r + 1) then
              (1 : ℝ) else 0) *
            tensorRefineCoeff (dyadicKnot k₀ p m₀ r) p (dyadicLastIdx p m₀ r)
              (fun i ↦ (u i).val) (fun i ↦ (q i).val) = 0 := by
        split_ifs with hu_sub
        · have hR0 : tensorRefineCoeff (dyadicKnot k₀ p m₀ r) p (dyadicLastIdx p m₀ r)
              (fun i ↦ (u i).val) (fun i ↦ (q i).val) = 0 := by
            rcases (tensorRefineCoeff_nonneg hk_r u (fun i ↦ (q i).val)).eq_or_lt with
              heq | hpos
            · exact heq.symm
            · exact absurd
                ((closedSupport_subset_of_tensorRefineCoeff_pos hk_r (q := q) hpos).trans
                  hu_sub) hqin
          simp [hR0]
        · rw [zero_mul]
      have hterm_lt {ℓ : ℕ} (hℓ : ℓ < r) (j : TensorIndex p (dyadicLastIdx p m₀ ℓ)) :
          (if IsTHBSelected Ω k₀ p m₀ L ℓ j then
            truncCoeff Ω k₀ p m₀ ℓ (fun i ↦ (j i).val) (r + 1) (fun i ↦ (q i).val) else 0) =
          ∑ u : TensorIndex p (dyadicLastIdx p m₀ r),
            (if IsTHBSelected Ω k₀ p m₀ L ℓ j then
              truncCoeff Ω k₀ p m₀ ℓ (fun i ↦ (j i).val) r (fun i ↦ (u i).val) else 0) *
              tensorRefineCoeff (dyadicKnot k₀ p m₀ r) p (dyadicLastIdx p m₀ r)
                (fun i ↦ (u i).val) (fun i ↦ (q i).val) := by
        split_ifs with hsel
        · rw [truncCoeff_succ_of_le Ω k₀ p m₀ hℓ.le,
            truncStep_eq_sum_of_not_subset _ _ _ _ _ _ hqin]
        · simp
      have hterm_eq (u₀ : TensorIndex p (dyadicLastIdx p m₀ r)) :
          (if IsTHBSelected Ω k₀ p m₀ L r u₀ then
            truncCoeff Ω k₀ p m₀ r (fun i ↦ (u₀ i).val) (r + 1) (fun i ↦ (q i).val) else 0) =
          ∑ u : TensorIndex p (dyadicLastIdx p m₀ r),
            (if IsTHBSelected Ω k₀ p m₀ L r u₀ then
              (if u = u₀ then (1 : ℝ) else 0) else 0) *
              tensorRefineCoeff (dyadicKnot k₀ p m₀ r) p (dyadicLastIdx p m₀ r)
                (fun i ↦ (u i).val) (fun i ↦ (q i).val) := by
        split_ifs with hsel
        · rw [truncCoeff_succ_of_le Ω k₀ p m₀ le_rfl,
            truncStep_eq_sum_of_not_subset _ _ _ _ _ _ hqin]
          simp_rw [truncCoeff_self]
          rw [Finset.sum_eq_single u₀]
          · rw [ite_eq_left rfl, one_mul]
            symm
            rw [Finset.sum_eq_single u₀]
            · rw [ite_eq_left rfl, one_mul]
            · intro u _ hu; rw [ite_eq_right hu, zero_mul]
            · intro h; exact absurd (mem_univ u₀) h
          · intro u _ hu
            have hne : (fun i ↦ (u i).val) ≠ (fun i ↦ (u₀ i).val) := fun heq ↦
              hu (funext fun i ↦ Fin.ext (congr_fun heq i))
            rw [ite_eq_right hne, zero_mul]
          · intro h; exact absurd (mem_univ u₀) h
        · simp
      have hsum_R : ∑ u : TensorIndex p (dyadicLastIdx p m₀ r),
          tensorRefineCoeff (dyadicKnot k₀ p m₀ r) p (dyadicLastIdx p m₀ r)
            (fun i ↦ (u i).val) (fun i ↦ (q i).val) = 1 :=
        sum_tensorRefineCoeff_eq_one hk_r q
      have hweighted : ∑ u : TensorIndex p (dyadicLastIdx p m₀ r),
          ((∑ ℓ ∈ Finset.range r, ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ),
            if IsTHBSelected Ω k₀ p m₀ L ℓ j then
              truncCoeff Ω k₀ p m₀ ℓ (fun i ↦ (j i).val) r (fun i ↦ (u i).val)
            else 0) +
            (if closedSupport (dyadicKnot k₀ p m₀ r) p (fun i ↦ (u i).val) ⊆ Ω r then
              1 else 0)) *
          tensorRefineCoeff (dyadicKnot k₀ p m₀ r) p (dyadicLastIdx p m₀ r)
            (fun i ↦ (u i).val) (fun i ↦ (q i).val) = 1 := by
        rw [Finset.sum_congr rfl fun u _ ↦ by rw [ih_r u, one_mul], hsum_R]
      rw [ite_eq_right hqin, add_zero, Finset.sum_range_succ]
      have hpart1 : ∑ ℓ ∈ Finset.range r, ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ),
          (if IsTHBSelected Ω k₀ p m₀ L ℓ j then
            truncCoeff Ω k₀ p m₀ ℓ (fun i ↦ (j i).val) (r + 1) (fun i ↦ (q i).val) else 0) =
          ∑ u : TensorIndex p (dyadicLastIdx p m₀ r),
            (∑ ℓ ∈ Finset.range r, ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ),
              if IsTHBSelected Ω k₀ p m₀ L ℓ j then
                truncCoeff Ω k₀ p m₀ ℓ (fun i ↦ (j i).val) r (fun i ↦ (u i).val) else 0) *
              tensorRefineCoeff (dyadicKnot k₀ p m₀ r) p (dyadicLastIdx p m₀ r)
                (fun i ↦ (u i).val) (fun i ↦ (q i).val) := by
        calc
          ∑ ℓ ∈ Finset.range r, ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ),
              (if IsTHBSelected Ω k₀ p m₀ L ℓ j then
                truncCoeff Ω k₀ p m₀ ℓ (fun i ↦ (j i).val) (r + 1) (fun i ↦ (q i).val) else 0)
              = ∑ ℓ ∈ Finset.range r, ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ),
                  ∑ u : TensorIndex p (dyadicLastIdx p m₀ r),
                    (if IsTHBSelected Ω k₀ p m₀ L ℓ j then
                      truncCoeff Ω k₀ p m₀ ℓ (fun i ↦ (j i).val) r (fun i ↦ (u i).val) else 0) *
                      tensorRefineCoeff (dyadicKnot k₀ p m₀ r) p (dyadicLastIdx p m₀ r)
                        (fun i ↦ (u i).val) (fun i ↦ (q i).val) :=
                Finset.sum_congr rfl fun ℓ hℓ ↦ Finset.sum_congr rfl fun j _ ↦
                  hterm_lt (Finset.mem_range.mp hℓ) j
          _ = ∑ u : TensorIndex p (dyadicLastIdx p m₀ r),
                (∑ ℓ ∈ Finset.range r, ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ),
                  if IsTHBSelected Ω k₀ p m₀ L ℓ j then
                    truncCoeff Ω k₀ p m₀ ℓ (fun i ↦ (j i).val) r (fun i ↦ (u i).val) else 0) *
                  tensorRefineCoeff (dyadicKnot k₀ p m₀ r) p (dyadicLastIdx p m₀ r)
                    (fun i ↦ (u i).val) (fun i ↦ (q i).val) := by
                have hswap : ∀ ℓ ∈ Finset.range r,
                    (∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ),
                      ∑ u : TensorIndex p (dyadicLastIdx p m₀ r),
                        (if IsTHBSelected Ω k₀ p m₀ L ℓ j then
                          truncCoeff Ω k₀ p m₀ ℓ (fun i ↦ (j i).val) r (fun i ↦ (u i).val)
                        else 0) *
                          tensorRefineCoeff (dyadicKnot k₀ p m₀ r) p (dyadicLastIdx p m₀ r)
                            (fun i ↦ (u i).val) (fun i ↦ (q i).val)) =
                    ∑ u : TensorIndex p (dyadicLastIdx p m₀ r),
                      (∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ),
                        if IsTHBSelected Ω k₀ p m₀ L ℓ j then
                          truncCoeff Ω k₀ p m₀ ℓ (fun i ↦ (j i).val) r (fun i ↦ (u i).val)
                        else 0) *
                        tensorRefineCoeff (dyadicKnot k₀ p m₀ r) p (dyadicLastIdx p m₀ r)
                          (fun i ↦ (u i).val) (fun i ↦ (q i).val) := by
                  intro ℓ _
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul _ _ _).symm
                rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
                exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul _ _ _).symm
      have hpart2 : ∑ u₀ : TensorIndex p (dyadicLastIdx p m₀ r),
          (if IsTHBSelected Ω k₀ p m₀ L r u₀ then
            truncCoeff Ω k₀ p m₀ r (fun i ↦ (u₀ i).val) (r + 1) (fun i ↦ (q i).val) else 0) =
          ∑ u : TensorIndex p (dyadicLastIdx p m₀ r),
            (if IsTHBSelected Ω k₀ p m₀ L r u then (1 : ℝ) else 0) *
              tensorRefineCoeff (dyadicKnot k₀ p m₀ r) p (dyadicLastIdx p m₀ r)
                (fun i ↦ (u i).val) (fun i ↦ (q i).val) := by
        rw [Finset.sum_congr rfl fun u₀ _ ↦ hterm_eq u₀, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_mul]
        congr 1
        refine Finset.sum_eq_single u (fun u₀ _ hu₀ ↦ by simp [Ne.symm hu₀])
          (fun h ↦ absurd (mem_univ u) h) |>.trans ?_
        simp
      rw [hpart1, hpart2, ← Finset.sum_add_distrib]
      refine Eq.trans ?_ hweighted
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hsplit_u u, add_mul, add_mul, hdrop_u u, add_zero]

/-- **Exact THB-spline partition of unity** on `halfOpenBox a b` for any nested domain hierarchy
  `Ω` covering `closedBox a b` at level `0`. -/
theorem sum_truncBasis_eq_one
    {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))} {k₀ : Fin n → ℕ → ℝ} {p m₀ : Fin n → ℕ}
    {a b : Fin n → ℝ} (hk₀ : ∀ i, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i))
    (L : ℕ) (hΩ_nested : ∀ r < L, Ω (r + 1) ⊆ Ω r) (hΩ₀ : closedBox a b ⊆ Ω 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ halfOpenBox a b) :
    ∑ ℓ : Fin (L + 1), ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ.val),
      (if IsTHBSelected Ω k₀ p m₀ L ℓ.val j then
        truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) x
      else 0) = 1 := by
  have hinv := sum_truncCoeff_add_indicator_eq_one hk₀ L hΩ_nested hΩ₀ L le_rfl
  rw [Fin.sum_univ_eq_sum_range (fun ℓ ↦ ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ),
      if IsTHBSelected Ω k₀ p m₀ L ℓ j then
        truncBasis Ω k₀ p m₀ L ℓ (fun i ↦ (j i).val) x else 0) (L + 1),
    Finset.sum_range_succ]
  have hlower : ∑ ℓ ∈ Finset.range L, ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ),
      (if IsTHBSelected Ω k₀ p m₀ L ℓ j then
        truncBasis Ω k₀ p m₀ L ℓ (fun i ↦ (j i).val) x else 0) =
      ∑ q : TensorIndex p (dyadicLastIdx p m₀ L),
        (∑ ℓ ∈ Finset.range L, ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ),
          if IsTHBSelected Ω k₀ p m₀ L ℓ j then
            truncCoeff Ω k₀ p m₀ ℓ (fun i ↦ (j i).val) L (fun i ↦ (q i).val) else 0) *
          tensorBasisOn (dyadicKnot k₀ p m₀ L) p (fun i ↦ (q i).val) x := by
    have hterm : ∀ ℓ ∈ Finset.range L, ∀ j : TensorIndex p (dyadicLastIdx p m₀ ℓ),
        (if IsTHBSelected Ω k₀ p m₀ L ℓ j then
          truncBasis Ω k₀ p m₀ L ℓ (fun i ↦ (j i).val) x else 0) =
        ∑ q : TensorIndex p (dyadicLastIdx p m₀ L),
          (if IsTHBSelected Ω k₀ p m₀ L ℓ j then
            truncCoeff Ω k₀ p m₀ ℓ (fun i ↦ (j i).val) L (fun i ↦ (q i).val) else 0) *
            tensorBasisOn (dyadicKnot k₀ p m₀ L) p (fun i ↦ (q i).val) x := by
      intro ℓ _ j
      split_ifs with hsel
      · exact truncBasis_apply Ω k₀ p m₀ L ℓ (fun i ↦ (j i).val) x
      · simp
    rw [Finset.sum_congr rfl fun ℓ hℓ ↦ Finset.sum_congr rfl fun j _ ↦ hterm ℓ hℓ j]
    have hswap : ∀ ℓ ∈ Finset.range L,
        (∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ),
          ∑ q : TensorIndex p (dyadicLastIdx p m₀ L),
            (if IsTHBSelected Ω k₀ p m₀ L ℓ j then
              truncCoeff Ω k₀ p m₀ ℓ (fun i ↦ (j i).val) L (fun i ↦ (q i).val) else 0) *
              tensorBasisOn (dyadicKnot k₀ p m₀ L) p (fun i ↦ (q i).val) x) =
        ∑ q : TensorIndex p (dyadicLastIdx p m₀ L),
          (∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ),
            if IsTHBSelected Ω k₀ p m₀ L ℓ j then
              truncCoeff Ω k₀ p m₀ ℓ (fun i ↦ (j i).val) L (fun i ↦ (q i).val) else 0) *
            tensorBasisOn (dyadicKnot k₀ p m₀ L) p (fun i ↦ (q i).val) x := by
      intro ℓ _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ ↦ (Finset.sum_mul _ _ _).symm
    rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ ↦ (Finset.sum_mul _ _ _).symm
  have htop : ∑ q : TensorIndex p (dyadicLastIdx p m₀ L),
      (if IsTHBSelected Ω k₀ p m₀ L L q then
        truncBasis Ω k₀ p m₀ L L (fun i ↦ (q i).val) x else 0) =
      ∑ q : TensorIndex p (dyadicLastIdx p m₀ L),
        (if closedSupport (dyadicKnot k₀ p m₀ L) p (fun i ↦ (q i).val) ⊆ Ω L then
          (1 : ℝ) else 0) *
          tensorBasisOn (dyadicKnot k₀ p m₀ L) p (fun i ↦ (q i).val) x := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [isTHBSelected_top_iff, truncBasis_at_top]
    split_ifs <;> simp
  rw [hlower, htop, ← Finset.sum_add_distrib]
  calc
    ∑ q : TensorIndex p (dyadicLastIdx p m₀ L),
        ((∑ ℓ ∈ Finset.range L, ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ),
          if IsTHBSelected Ω k₀ p m₀ L ℓ j then
            truncCoeff Ω k₀ p m₀ ℓ (fun i ↦ (j i).val) L (fun i ↦ (q i).val) else 0) *
          tensorBasisOn (dyadicKnot k₀ p m₀ L) p (fun i ↦ (q i).val) x +
          (if closedSupport (dyadicKnot k₀ p m₀ L) p (fun i ↦ (q i).val) ⊆ Ω L then
            1 else 0) *
            tensorBasisOn (dyadicKnot k₀ p m₀ L) p (fun i ↦ (q i).val) x)
        = ∑ q : TensorIndex p (dyadicLastIdx p m₀ L),
            tensorBasisOn (dyadicKnot k₀ p m₀ L) p (fun i ↦ (q i).val) x := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [← add_mul, hinv q, one_mul]
    _ = 1 := sum_tensorBasisOn_eq_one (isSimpleOpenKnot_dyadicKnot hk₀ L) hx

/-! ### 2. Global Linear Independence -/

private lemma eq_zero_of_poly_prod_eq_zero_on_openBox :
    ∀ {d : ℕ} {I : Fin d → Type*} [∀ i, Fintype (I i)]
      {u v : Fin d → ℝ} (_huv : ∀ i, u i < v i)
      (P : ∀ i, I i → Polynomial ℝ) (c : (∀ i, I i) → ℝ)
      (_hzero : ∀ x ∈ openBox u v,
        (∑ r : (∀ i, I i), c r * ∏ i, (P i (r i)).eval (x i)) = 0)
      (x : EuclideanSpace ℝ (Fin d)),
      (∑ r : (∀ i, I i), c r * ∏ i, (P i (r i)).eval (x i)) = 0
  | 0, I, _, u, v, _, P, c, hzero, x => by
    have hx0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ openBox u v := fun i ↦ Fin.elim0 i
    simpa [Subsingleton.elim x 0] using hzero 0 hx0
  | d + 1, I, hft, u, v, huv, P, c, hzero, x => by
    let e0 : (∀ i : Fin (d + 1), I i) ≃ I 0 × (∀ i : Fin d, I i.succ) :=
      { toFun := fun s ↦ (s 0, fun i ↦ s i.succ),
        invFun := fun p ↦ Fin.cons p.1 p.2,
        left_inv := fun s ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i,
        right_inv := fun _ ↦ by ext <;> rfl }
    have hsplit (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
        (∑ r : (∀ i : Fin (d + 1), I i),
          c r * ∏ i, (P i (r i)).eval ((WithLp.toLp 2 (Fin.cons t y.ofLp)) i)) =
        ∑ r' : (∀ i : Fin d, I i.succ),
          (∑ r0 : I 0, c (Fin.cons r0 r') * (P 0 r0).eval t) *
            ∏ i : Fin d, (P i.succ (r' i)).eval (y i) := by
      rw [Fintype.sum_equiv e0 _ (fun p ↦ c (Fin.cons p.1 p.2) *
          ((P 0 p.1).eval t * ∏ i : Fin d, (P i.succ (p.2 i)).eval (y i))) fun s ↦ by
          have hcons : Fin.cons (s 0) (fun i : Fin d ↦ s i.succ) = s := e0.left_inv s
          rw [Fin.prod_univ_succ]; dsimp only [e0, Equiv.coe_fn_mk]
          rw [hcons]; simp only [Fin.cons_zero, Fin.cons_succ],
        Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun r' _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hfor_t (t : ℝ) (ht : t ∈ Set.Ioo (u 0) (v 0)) (y : EuclideanSpace ℝ (Fin d)) :
        ∑ r' : (∀ i : Fin d, I i.succ),
          (∑ r0 : I 0, c (Fin.cons r0 r') * (P 0 r0).eval t) *
            ∏ i : Fin d, (P i.succ (r' i)).eval (y i) = 0 := by
      refine eq_zero_of_poly_prod_eq_zero_on_openBox (fun i ↦ huv i.succ) (fun i ↦ P i.succ)
        (fun r' ↦ ∑ r0 : I 0, c (Fin.cons r0 r') * (P 0 r0).eval t) ?_ y
      intro z hz
      have hmem : WithLp.toLp 2 (Fin.cons t z.ofLp) ∈ openBox u v :=
        fun i ↦ Fin.cases (by simpa using ht) (by simpa using fun j ↦ hz j) i
      simpa [hsplit t z] using hzero _ hmem
    let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d ↦ x i.succ)
    let Q : Polynomial ℝ := ∑ r0 : I 0, Polynomial.C (∑ r' : (∀ i : Fin d, I i.succ),
      c (Fin.cons r0 r') * ∏ i : Fin d, (P i.succ (r' i)).eval (y i)) * P 0 r0
    have hQ_eval (t : ℝ) : Q.eval t =
        ∑ r' : (∀ i : Fin d, I i.succ),
          (∑ r0 : I 0, c (Fin.cons r0 r') * (P 0 r0).eval t) *
            ∏ i : Fin d, (P i.succ (r' i)).eval (y i) := by
      dsimp only [Q]
      rw [Polynomial.eval_finsetSum]
      simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hQ_zero : Q = 0 := Polynomial.eq_of_infinite_eval_eq Q 0
      ((Set.Ioo_infinite (huv 0)).mono fun t ht ↦ by simp [hQ_eval t, hfor_t t ht y])
    have hx_eq : WithLp.toLp 2 (Fin.cons (x 0) y.ofLp) = x := by
      ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    have hQx := congr_arg (Polynomial.eval (x 0)) hQ_zero
    rw [Polynomial.eval_zero, hQ_eval (x 0), ← hsplit (x 0) y, hx_eq] at hQx
    exact hQx

private lemma extract_open_subbox_meshElement
    {k : Fin n → ℕ → ℝ} {p m : Fin n → ℕ} {a b : Fin n → ℝ}
    (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_sub : U ⊆ openBox a b)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U) :
    ∃ (e : CellIndex p m) (u v : Fin n → ℝ),
      (∀ i, u i < v i) ∧ openBox u v ⊆ U ∧ openBox u v ⊆ meshElement k p m e := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀
  let δ : ℝ := ε / ((n : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hbox_ball : openBox (fun i ↦ x₀ i - δ) (fun i ↦ x₀ i + δ) ⊆ U := by
    intro y hy
    refine hball (Metric.mem_ball.mpr ?_)
    have hdist_sq : dist y x₀ ^ 2 < ε ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
      have hsum_le : ∑ i : Fin n, ‖(y - x₀) i‖ ^ 2 ≤ (n : ℝ) * δ ^ 2 := by
        calc
          ∑ i : Fin n, ‖(y - x₀) i‖ ^ 2 ≤ ∑ _i : Fin n, δ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
            have hlt : |y i - x₀ i| < δ :=
              abs_lt.mpr ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
            rw [← sq_abs]
            exact (sq_lt_sq' (by linarith [hlt, abs_nonneg (y i - x₀ i)]) hlt).le
          _ = (n : ℝ) * δ ^ 2 := by simp
      have hn_lt : (n : ℝ) < ((n : ℝ) + 1) ^ 2 := by nlinarith
      calc
        ∑ i : Fin n, ‖(y - x₀) i‖ ^ 2 ≤ (n : ℝ) * δ ^ 2 := hsum_le
        _ < ((n : ℝ) + 1) ^ 2 * δ ^ 2 := mul_lt_mul_of_pos_right hn_lt (sq_pos_of_pos hδ)
        _ = ε ^ 2 := by dsimp [δ]; field_simp
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hdist_sq
  have hcoord (i : Fin n) : ∃ (ei : Fin (numSpans (p i) (m i))) (ui vi : ℝ),
      ui < vi ∧ Set.Ioo ui vi ⊆ Set.Ioo (x₀ i - δ) (x₀ i + δ) ∧
      Set.Ioo ui vi ⊆ Set.Ioo (k i (p i + ei.val)) (k i (p i + ei.val + 1)) := by
    have hx₀_ab := hU_sub hx₀ i
    let l₀ : ℝ := max (a i) (x₀ i - δ)
    let r₀ : ℝ := min (b i) (x₀ i + δ)
    have hl₀r₀ : l₀ < r₀ :=
      (max_lt hx₀_ab.1 (by linarith)).trans (lt_min hx₀_ab.2 (by linarith))
    let F : Finset ℝ := Finset.univ.image fun c : Fin (numSpans (p i) (m i) + 1) ↦
      k i (p i + c.val)
    obtain ⟨t, ht_Ioo, ht_nF⟩ := ((Set.Ioo_infinite hl₀r₀).sdiff F.finite_toSet).nonempty
    have ht_ab : a i < t ∧ t < b i :=
      ⟨(le_max_left _ _).trans_lt ht_Ioo.1, ht_Ioo.2.trans_le (min_le_left _ _)⟩
    have hS_pos : 0 < numSpans (p i) (m i) := by
      have := (hk i).two_mul_le; rw [numSpans_def]; omega
    let C : Finset (Fin (numSpans (p i) (m i))) :=
      Finset.univ.filter fun c ↦ t < k i (p i + c.val + 1)
    have hC : C.Nonempty := by
      refine ⟨⟨numSpans (p i) (m i) - 1, Nat.sub_lt hS_pos zero_lt_one⟩, ?_⟩
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      have heq : p i + (numSpans (p i) (m i) - 1) + 1 = m i - p i - 1 := by
        rw [numSpans_def]; have := (hk i).two_mul_le; omega
      rw [heq, (hk i).right_clamped le_rfl]
      exact ht_ab.2
    let ei := C.min' hC
    have hei_lt : t < k i (p i + ei.val + 1) := (Finset.mem_filter.mp (C.min'_mem hC)).2
    have hei_le : k i (p i + ei.val) ≤ t := by
      by_cases h0 : ei.val = 0
      · rw [h0, Nat.add_zero, (hk i).left_clamped le_rfl]; exact ht_ab.1.le
      · let prev : Fin (numSpans (p i) (m i)) := ⟨ei.val - 1, by omega⟩
        have hprev : prev ∉ C := fun hp ↦
          Nat.not_lt_of_ge (Finset.min'_le C prev hp) (by simp [prev]; omega)
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, prev] at hprev
        rwa [show p i + (ei.val - 1) + 1 = p i + ei.val by omega] at hprev
    have hei_ne : k i (p i + ei.val) ≠ t := fun heq ↦ ht_nF (by
      rw [← heq]; exact Finset.mem_image.mpr ⟨⟨ei.val, Nat.lt_succ_of_lt ei.isLt⟩,
        mem_univ _, rfl⟩)
    have hei_gt : k i (p i + ei.val) < t := lt_of_le_of_ne hei_le hei_ne
    have ht1 : x₀ i - δ < t := (le_max_right (a i) (x₀ i - δ)).trans_lt ht_Ioo.1
    have ht2 : t < x₀ i + δ := ht_Ioo.2.trans_le (min_le_right (b i) (x₀ i + δ))
    refine ⟨ei, max (x₀ i - δ) (k i (p i + ei.val)), min (x₀ i + δ) (k i (p i + ei.val + 1)), ?_,
      fun s hs ↦ ⟨(le_max_left _ _).trans_lt hs.1, hs.2.trans_le (min_le_left _ _)⟩,
      fun s hs ↦ ⟨(le_max_right _ _).trans_lt hs.1, hs.2.trans_le (min_le_right _ _)⟩⟩
    exact (max_lt ht1 hei_gt).trans (lt_min ht2 hei_lt)
  choose e u v huv hsub_δ hsub_mesh using hcoord
  refine ⟨e, u, v, huv, fun y hy ↦ hbox_ball fun i ↦ hsub_δ i (hy i), fun y hy ↦ ?_⟩
  rw [meshElement_def]
  exact fun i ↦ hsub_mesh i (hy i)

/-- **Global linear independence** of the selected multi-level THB-spline basis on `openBox a b`
  when `Ω` is nested and each subdomain `Ω r` is closed (`r ≤ L`). -/
theorem linearIndependent_truncBasis
    {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))} {k₀ : Fin n → ℕ → ℝ} {p m₀ : Fin n → ℕ}
    {a b : Fin n → ℝ} (hk₀ : ∀ i, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i))
    (L : ℕ) (hΩ_nested : ∀ r < L, Ω (r + 1) ⊆ Ω r) (hΩ_closed : ∀ r ≤ L, IsClosed (Ω r)) :
    LinearIndependent ℝ (fun (s : THBIndex Ω k₀ p m₀ L) (x : openBox a b) ↦
      truncBasis Ω k₀ p m₀ L s.val.1.val (fun i ↦ (s.val.2 i).val) x.val) := by
  have : Fintype (THBIndex Ω k₀ p m₀ L) := Fintype.ofFinite _
  rw [Fintype.linearIndependent_iff]
  intro c hc s_target
  have hvanish_level : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ L) (j : TensorIndex p (dyadicLastIdx p m₀ ℓ))
      (hsel : IsTHBSelected Ω k₀ p m₀ L ℓ j),
      c ⟨⟨⟨ℓ, Nat.lt_succ_of_le hℓ⟩, j⟩, hsel⟩ = 0 := by
    intro ℓ
    induction ℓ using Nat.strong_induction_on with
    | ind ℓ ih =>
      intro hℓ j₀ hsel₀
      have hk_ℓ := isSimpleOpenKnot_dyadicKnot hk₀ ℓ
      have hc_ge : ∀ x ∈ openBox a b,
          ∑ r : Fin (L + 1), ∑ j : TensorIndex p (dyadicLastIdx p m₀ r.val),
            (if h : ℓ ≤ r.val ∧ IsTHBSelected Ω k₀ p m₀ L r.val j then
              c ⟨⟨r, j⟩, h.2⟩ * truncBasis Ω k₀ p m₀ L r.val (fun i ↦ (j i).val) x
            else 0) = 0 := by
        intro x hx
        have h0 := congr_fun hc ⟨x, hx⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
        refine Eq.trans ?_ h0
        have hsplit : (∑ s : THBIndex Ω k₀ p m₀ L,
            c s * truncBasis Ω k₀ p m₀ L s.val.1.val (fun i ↦ (s.val.2 i).val) x) =
            ∑ r : Fin (L + 1), ∑ j : TensorIndex p (dyadicLastIdx p m₀ r.val),
              (if h : IsTHBSelected Ω k₀ p m₀ L r.val j then
                c ⟨⟨r, j⟩, h⟩ * truncBasis Ω k₀ p m₀ L r.val (fun i ↦ (j i).val) x
              else 0) := by
          have h1 : (∑ s : THBIndex Ω k₀ p m₀ L,
              c s * truncBasis Ω k₀ p m₀ L s.val.1.val (fun i ↦ (s.val.2 i).val) x) =
              ∑ t ∈ (Finset.univ : Finset (Σ r : Fin (L + 1),
                  TensorIndex p (dyadicLastIdx p m₀ r.val))).filter
                  (fun t ↦ IsTHBSelected Ω k₀ p m₀ L t.1.val t.2),
                if h : IsTHBSelected Ω k₀ p m₀ L t.1.val t.2 then
                  c ⟨t, h⟩ * truncBasis Ω k₀ p m₀ L t.1.val (fun i ↦ (t.2 i).val) x else 0 := by
            refine Finset.sum_bij (fun s _ ↦ s.val)
              (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.property⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun t ht ↦ ⟨⟨t, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, rfl⟩)
              (fun s _ ↦ by rw [dite_eq_left s.property])
          rw [h1, Finset.sum_filter, Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> rfl
        rw [hsplit]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hsel : IsTHBSelected Ω k₀ p m₀ L r.val j <;> by_cases hrℓ : ℓ ≤ r.val
        · rw [dite_eq_left ⟨hrℓ, hsel⟩, dite_eq_left hsel]
        · have hr_lt : r.val < ℓ := Nat.lt_of_not_ge hrℓ
          rw [dite_eq_right (fun h ↦ hrℓ h.1), dite_eq_left hsel,
            ih r.val hr_lt (by omega) j hsel, zero_mul]
        · rw [dite_eq_right (fun h ↦ hsel h.2), dite_eq_right hsel]
        · rw [dite_eq_right (fun h ↦ hsel h.2), dite_eq_right hsel]
      by_cases hℓ_top : ℓ = L
      · subst hℓ_top
        have hsum_top : ∀ x ∈ openBox a b,
            ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ),
              (if h : IsTHBSelected Ω k₀ p m₀ ℓ ℓ j then
                c ⟨⟨⟨ℓ, Nat.lt_succ_self ℓ⟩, j⟩, h⟩ else 0) *
                tensorBasisOn (dyadicKnot k₀ p m₀ ℓ) p (fun i ↦ (j i).val) x = 0 := by
          intro x hx
          have h1 := hc_ge x hx
          rw [Finset.sum_eq_single ⟨ℓ, Nat.lt_succ_self ℓ⟩ (fun r _ hr ↦ ?_)
            (fun h ↦ absurd (mem_univ _) h)] at h1
          · refine Eq.trans ?_ h1
            dsimp only
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hsel : IsTHBSelected Ω k₀ p m₀ ℓ ℓ j
            · rw [dite_eq_left hsel, dite_eq_left ⟨le_rfl, hsel⟩, truncBasis_at_top]
            · rw [dite_eq_right hsel, dite_eq_right (fun h ↦ hsel h.2), zero_mul]
          · exact Finset.sum_eq_zero fun j _ ↦ by
              have hne : r.val ≠ ℓ := fun heq ↦ hr (Fin.ext heq)
              have hlt : r.val < ℓ := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp r.isLt) hne
              rw [dite_eq_right (fun h ↦ by omega)]
        obtain ⟨e, he_act⟩ : ∃ e : CellIndex p (dyadicLastIdx p m₀ ℓ),
            ∀ i, (e i).val ≤ (j₀ i).val ∧ (j₀ i).val ≤ (e i).val + p i := by
          have hchoose (i : Fin n) : ∃ ei : Fin (numSpans (p i) (dyadicLastIdx p m₀ ℓ i)),
              ei.val ≤ (j₀ i).val ∧ (j₀ i).val ≤ ei.val + p i := by
            have hj_lt : (j₀ i).val < dyadicLastIdx p m₀ ℓ i - p i - 1 := by
              simpa [numBasis_def] using (j₀ i).isLt
            have hS_pos : 0 < numSpans (p i) (dyadicLastIdx p m₀ ℓ i) := by
              have := (hk_ℓ i).two_mul_le; rw [numSpans_def]; omega
            have hm := (hk_ℓ i).two_mul_le
            rw [numSpans_def]
            refine ⟨⟨min (j₀ i).val (dyadicLastIdx p m₀ ℓ i - 2 * p i - 1 - 1), by omega⟩, ?_⟩
            dsimp only; omega
          choose e he using hchoose; exact ⟨e, he⟩
        let r₀ : LocalIndex p := fun i ↦ ⟨(j₀ i).val - (e i).val, by
          have := (he_act i).2; omega⟩
        have hr₀_eq : (fun i ↦ (e i).val + (r₀ i).val) = (fun i ↦ (j₀ i).val) :=
          funext fun i ↦ by dsimp [r₀]; have := (he_act i).1; omega
        have hli := Fintype.linearIndependent_iff.mp
          (linearIndependent_tensorBasisOn_meshElement hk_ℓ e)
          (fun r ↦ let j : TensorIndex p (dyadicLastIdx p m₀ ℓ) :=
              fun i ↦ ⟨(e i).val + (r i).val, local_add_lt_numBasis hk_ℓ e r i⟩
            if h : IsTHBSelected Ω k₀ p m₀ ℓ ℓ j then
              c ⟨⟨⟨ℓ, Nat.lt_succ_self ℓ⟩, j⟩, h⟩ else 0) ?_ r₀
        · have hj_eq : (fun i ↦ (⟨(e i).val + (r₀ i).val,
              local_add_lt_numBasis hk_ℓ e r₀ i⟩ :
              Fin (numBasis (p i) (dyadicLastIdx p m₀ ℓ i)))) = j₀ :=
            funext fun i ↦ Fin.ext (congr_fun hr₀_eq i)
          dsimp only at hli
          rw [hj_eq, dite_eq_left hsel₀] at hli
          exact hli
        · ext ⟨x, hx⟩
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          have hx_open : x ∈ openBox a b := by
            rw [meshElement_def, mem_openBox] at hx; rw [mem_openBox]
            intro i
            have hm := (hk_ℓ i).two_mul_le
            have he_lt : (e i).val < dyadicLastIdx p m₀ ℓ i - 2 * p i - 1 := (e i).isLt
            refine ⟨((hk_ℓ i).left_clamped le_rfl).symm.trans_lt
              (((hk_ℓ i).monotone (by omega : p i ≤ p i + (e i).val)).trans_lt (hx i).1),
              (hx i).2.trans_le (((hk_ℓ i).monotone
                (by omega : p i + (e i).val + 1 ≤ dyadicLastIdx p m₀ ℓ i - p i - 1)).trans
                ((hk_ℓ i).right_clamped le_rfl).le)⟩
          have hfull := hsum_top x hx_open
          have hloc := sum_tensor_eq_local_on_meshElement hk_ℓ e (fun j ↦
            if h : IsTHBSelected Ω k₀ p m₀ ℓ ℓ j then
              c ⟨⟨⟨ℓ, Nat.lt_succ_self ℓ⟩, j⟩, h⟩ else 0) hx
          rw [hfull] at hloc
          exact hloc.symm
      · have hℓ_lt : ℓ < L := lt_of_le_of_ne hℓ hℓ_top
        have hnot_sub : ¬ closedSupport (dyadicKnot k₀ p m₀ ℓ) p (fun i ↦ (j₀ i).val) ⊆
            Ω (ℓ + 1) :=
          (isTHBSelected_lt_iff Ω k₀ p m₀ hℓ_lt j₀).mp hsel₀ |>.2
        let U : Set (EuclideanSpace ℝ (Fin n)) :=
          openSupport (dyadicKnot k₀ p m₀ ℓ) p (fun i ↦ (j₀ i).val) \ Ω (ℓ + 1)
        have hU_ne : U.Nonempty := by
          by_contra h_empty
          rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h_empty
          have hcl := closure_mono h_empty
          rw [closure_openSupport_eq_closedSupport hk_ℓ j₀,
            (hΩ_closed (ℓ + 1) (by omega)).closure_eq] at hcl
          exact hnot_sub hcl
        obtain ⟨x₀, hx₀⟩ := hU_ne
        have hU_open : IsOpen U := (isOpen_openBox _ _).sdiff (hΩ_closed (ℓ + 1) (by omega))
        have hU_sub : U ⊆ openBox a b :=
          Set.sdiff_subset.trans (openSupport_subset_openBox hk_ℓ _)
        obtain ⟨e, u, v, huv, hbox_U, hbox_mesh⟩ :=
          extract_open_subbox_meshElement hk_ℓ hU_open hU_sub hx₀
        have hsum_box : ∀ x ∈ openBox u v,
            ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ),
              (if h : IsTHBSelected Ω k₀ p m₀ L ℓ j then
                c ⟨⟨⟨ℓ, Nat.lt_succ_of_le hℓ⟩, j⟩, h⟩ else 0) *
                tensorBasisOn (dyadicKnot k₀ p m₀ ℓ) p (fun i ↦ (j i).val) x = 0 := by
          intro x hx
          have hx_U : x ∈ U := hbox_U hx
          have hx_notΩ : x ∉ Ω (ℓ + 1) := hx_U.2
          have h1 := hc_ge x (hU_sub hx_U)
          have hkill_gt : ∀ r : Fin (L + 1), ℓ < r.val →
              ∀ j : TensorIndex p (dyadicLastIdx p m₀ r.val),
              (if h : ℓ ≤ r.val ∧ IsTHBSelected Ω k₀ p m₀ L r.val j then
                c ⟨⟨r, j⟩, h.2⟩ * truncBasis Ω k₀ p m₀ L r.val (fun i ↦ (j i).val) x
              else 0) = 0 := by
            intro r hr j
            split_ifs with h
            · have hsubΩ : closedSupport (dyadicKnot k₀ p m₀ r.val) p (fun i ↦ (j i).val) ⊆
                  Ω (ℓ + 1) :=
                ((isTHBSelected_iff Ω k₀ p m₀ L r.val j).mp h.2).2.1.trans
                  (nested_antitone hΩ_nested (by omega) (Nat.lt_succ_iff.mp r.isLt))
              have hx_notsup : x ∉ closedSupport (dyadicKnot k₀ p m₀ r.val) p
                  (fun i ↦ (j i).val) := fun hmem ↦ hx_notΩ (hsubΩ hmem)
              rw [truncBasis_eq_zero_of_notMem_closedSupport hk₀ Ω L r.val _ hx_notsup, mul_zero]
            · rfl
          rw [Finset.sum_eq_single ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ (fun r _ hr ↦ by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rcases lt_trichotomy r.val ℓ with hlt | heq | hgt
            · rw [dite_eq_right (fun h ↦ by omega)]
            · exact absurd (Fin.ext heq) hr
            · exact hkill_gt r hgt j) (fun h ↦ absurd (mem_univ _) h)] at h1
          refine Eq.trans ?_ h1
          dsimp only
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hsel : IsTHBSelected Ω k₀ p m₀ L ℓ j
          · rw [dite_eq_left hsel, dite_eq_left ⟨le_rfl, hsel⟩,
              truncBasis_eq_tensorBasisOn_of_notMem hk₀ hΩ_nested hℓ_lt j hx_notΩ]
          · rw [dite_eq_right hsel, dite_eq_right (fun h ↦ hsel h.2), zero_mul]
        let c_loc (r : LocalIndex p) : ℝ :=
          let j : TensorIndex p (dyadicLastIdx p m₀ ℓ) :=
            fun i ↦ ⟨(e i).val + (r i).val, local_add_lt_numBasis hk_ℓ e r i⟩
          if h : IsTHBSelected Ω k₀ p m₀ L ℓ j then
            c ⟨⟨⟨ℓ, Nat.lt_succ_of_le hℓ⟩, j⟩, h⟩ else 0
        have hloc_box : ∀ x ∈ openBox u v,
            ∑ r : LocalIndex p, c_loc r *
              tensorBasisOn (dyadicKnot k₀ p m₀ ℓ) p (fun i ↦ (e i).val + (r i).val) x = 0 := by
          intro x hx
          have hfull := hsum_box x hx
          have hloc := sum_tensor_eq_local_on_meshElement hk_ℓ e (fun j ↦
            if h : IsTHBSelected Ω k₀ p m₀ L ℓ j then
              c ⟨⟨⟨ℓ, Nat.lt_succ_of_le hℓ⟩, j⟩, h⟩ else 0) (hbox_mesh hx)
          rw [hfull] at hloc
          exact hloc.symm
        let P (i : Fin n) (r : Fin (p i + 1)) : Polynomial ℝ :=
          basisPoly (dyadicKnot k₀ p m₀ ℓ i) (dyadicKnot k₀ p m₀ ℓ i (p i + (e i).val))
            (dyadicKnot k₀ p m₀ ℓ i (p i + (e i).val + 1)) (p i) ((e i).val + r.val)
        have hpoly_box : ∀ x ∈ openBox u v,
            ∑ r : LocalIndex p, c_loc r * ∏ i, (P i (r i)).eval (x i) = 0 := by
          intro x hx
          rw [← hloc_box x hx]
          refine Finset.sum_congr rfl fun r _ ↦ congrArg (c_loc r * ·) ?_
          rw [tensorBasisOn_apply]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hx_mesh := hbox_mesh hx
          rw [meshElement_def] at hx_mesh
          exact (basis_eq_eval_basisPoly
            (fun u ↦ (le_or_gt u (p i + (e i).val)).imp ((hk_ℓ i).monotone ·)
              ((hk_ℓ i).monotone ·))
            (p i) ((e i).val + (r i).val) (hx_mesh i)).symm
        have hpoly_all := eq_zero_of_poly_prod_eq_zero_on_openBox huv P c_loc hpoly_box
        have hmesh_zero : ∀ x : meshElement (dyadicKnot k₀ p m₀ ℓ) p (dyadicLastIdx p m₀ ℓ) e,
            ∑ r : LocalIndex p, c_loc r *
              tensorBasisOn (dyadicKnot k₀ p m₀ ℓ) p
                (fun i ↦ (e i).val + (r i).val) x.val = 0 := by
          intro ⟨x, hx⟩
          rw [← hpoly_all x]
          refine Finset.sum_congr rfl fun r _ ↦ congrArg (c_loc r * ·) ?_
          rw [tensorBasisOn_apply]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [meshElement_def] at hx
          exact basis_eq_eval_basisPoly
            (fun u ↦ (le_or_gt u (p i + (e i).val)).imp ((hk_ℓ i).monotone ·)
              ((hk_ℓ i).monotone ·))
            (p i) ((e i).val + (r i).val) (hx i)
        have hact : ∀ i, (e i).val ≤ (j₀ i).val ∧ (j₀ i).val ≤ (e i).val + p i := by
          let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ (u i + v i) / 2)
          have hy_box : y ∈ openBox u v := fun i ↦ by
            dsimp [y]; exact ⟨by linarith [huv i], by linarith [huv i]⟩
          have hy := hbox_mesh hy_box
          have hy_U : y ∈ U := hbox_U hy_box
          have hy_sup := ((Set.mem_sdiff _).mp hy_U).1
          rw [meshElement_def] at hy
          intro i
          have hpos : basis (dyadicKnot k₀ p m₀ ℓ i) (p i) (j₀ i).val
              ((WithLp.toLp 2 (fun i ↦ (u i + v i) / 2)) i) ≠ 0 :=
            (basis_pos_on_Ioo_of_monotone (hk_ℓ i).monotone (hy_sup i)).ne'
          have hmem := mem_activeSpanIndices_of_basis_ne_zero (hk_ℓ i).monotone
            ⟨(hy i).1.le, (hy i).2⟩ hpos
          rw [mem_activeSpanIndices] at hmem
          omega
        let r₀ : LocalIndex p := fun i ↦ ⟨(j₀ i).val - (e i).val, by have := (hact i).2; omega⟩
        have hr₀_eq : (fun i ↦ (e i).val + (r₀ i).val) = (fun i ↦ (j₀ i).val) :=
          funext fun i ↦ by dsimp [r₀]; have := (hact i).1; omega
        have hli := Fintype.linearIndependent_iff.mp
          (linearIndependent_tensorBasisOn_meshElement hk_ℓ e) c_loc
          (by ext x; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hmesh_zero x) r₀
        have hj_eq : (fun i ↦ (⟨(e i).val + (r₀ i).val,
            local_add_lt_numBasis hk_ℓ e r₀ i⟩ :
            Fin (numBasis (p i) (dyadicLastIdx p m₀ ℓ i)))) = j₀ :=
          funext fun i ↦ Fin.ext (congr_fun hr₀_eq i)
        dsimp only [c_loc] at hli
        rw [hj_eq, dite_eq_left hsel₀] at hli
        exact hli
  exact hvanish_level s_target.val.1.val (Nat.lt_succ_iff.mp s_target.val.1.isLt)
    s_target.val.2 s_target.property

/-! ### 3. Integral Positivity and Mass-Preserving Quasi-Interpolation -/

/-- Integrability of every truncated hierarchical B-spline basis function on `openBox a b`. -/
theorem integrableOn_truncBasis {k₀ : Fin n → ℕ → ℝ} {p m₀ : Fin n → ℕ} {a b : Fin n → ℝ}
    (hk₀ : ∀ i, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i))
    (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))) (L ℓ : ℕ) (j : Fin n → ℕ) :
    IntegrableOn (truncBasis Ω k₀ p m₀ L ℓ j) (openBox a b) volume :=
  IntegrableOn.of_bound (volume_openBox_lt_top a b)
    (measurable_truncBasis Ω k₀ p m₀ L ℓ j).aestronglyMeasurable.restrict 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (truncBasis_nonneg hk₀ Ω L ℓ j x)]
      exact truncBasis_le_one hk₀ Ω L ℓ j x)

/-- Strict positivity of `∫ x in openBox a b, truncBasis ... x` for every selected THB-spline
  index when `Ω` is nested and closed. -/
theorem integral_truncBasis_pos
    {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))} {k₀ : Fin n → ℕ → ℝ} {p m₀ : Fin n → ℕ}
    {a b : Fin n → ℝ} (hk₀ : ∀ i, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i))
    {L ℓ : ℕ} (hΩ_nested : ∀ r < L, Ω (r + 1) ⊆ Ω r) (hΩ_closed : ∀ r ≤ L, IsClosed (Ω r))
    {j : TensorIndex p (dyadicLastIdx p m₀ ℓ)} (hsel : IsTHBSelected Ω k₀ p m₀ L ℓ j) :
    0 < ∫ x in openBox a b, truncBasis Ω k₀ p m₀ L ℓ (fun i ↦ (j i).val) x := by
  have hℓL : ℓ ≤ L := ((isTHBSelected_iff Ω k₀ p m₀ L ℓ j).mp hsel).1
  rcases eq_or_lt_of_le hℓL with rfl | hℓ_lt
  · simp_rw [truncBasis_at_top]
    exact integral_tensorBasisOn_pos (isSimpleOpenKnot_dyadicKnot hk₀ ℓ) j
  · have hk_ℓ := isSimpleOpenKnot_dyadicKnot hk₀ ℓ
    have hnot_sub : ¬ closedSupport (dyadicKnot k₀ p m₀ ℓ) p (fun i ↦ (j i).val) ⊆ Ω (ℓ + 1) :=
      (isTHBSelected_lt_iff Ω k₀ p m₀ hℓ_lt j).mp hsel |>.2
    let U : Set (EuclideanSpace ℝ (Fin n)) :=
      openSupport (dyadicKnot k₀ p m₀ ℓ) p (fun i ↦ (j i).val) \ Ω (ℓ + 1)
    have hU_ne : U.Nonempty := by
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h_empty
      have hcl := closure_mono h_empty
      rw [closure_openSupport_eq_closedSupport hk_ℓ j,
        (hΩ_closed (ℓ + 1) (by omega)).closure_eq] at hcl
      exact hnot_sub hcl
    have hU_open : IsOpen U := (isOpen_openBox _ _).sdiff (hΩ_closed (ℓ + 1) (by omega))
    have hU_sub : U ⊆ openBox a b :=
      Set.sdiff_subset.trans (openSupport_subset_openBox hk_ℓ _)
    have hU_sup : U ⊆ Function.support (truncBasis Ω k₀ p m₀ L ℓ (fun i ↦ (j i).val)) ∩
        openBox a b := by
      intro x hx
      refine ⟨?_, hU_sub hx⟩
      rw [Function.mem_support, truncBasis_eq_tensorBasisOn_of_notMem hk₀ hΩ_nested hℓ_lt j hx.2]
      exact (tensorBasisOn_pos_on_openSupport (fun i ↦ (hk_ℓ i).monotone) _ _ hx.1).ne'
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall (truncBasis_nonneg hk₀ Ω L ℓ _))
      (integrableOn_truncBasis hk₀ Ω L ℓ _)]
    exact (hU_open.measure_pos volume hU_ne).trans_le (measure_mono hU_sup)

/-- Mass-preserving local average coefficient `a_{ℓ,j}(g) = (∫ T_{L,(ℓ,j)} g) / (∫ T_{L,(ℓ,j)})`
  on `openBox a b`. -/
noncomputable def thbQuasiInterpCoeff (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) (L : ℕ) (a b : Fin n → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (ℓ : ℕ) (j : Fin n → ℕ) : ℝ :=
  (∫ x in openBox a b, truncBasis Ω k₀ p m₀ L ℓ j x * g x) /
    (∫ x in openBox a b, truncBasis Ω k₀ p m₀ L ℓ j x)

/-- Unfolding identity for `thbQuasiInterpCoeff`. -/
theorem thbQuasiInterpCoeff_def (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) (L : ℕ) (a b : Fin n → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (ℓ : ℕ) (j : Fin n → ℕ) :
    thbQuasiInterpCoeff Ω k₀ p m₀ L a b g ℓ j =
      (∫ x in openBox a b, truncBasis Ω k₀ p m₀ L ℓ j x * g x) /
        (∫ x in openBox a b, truncBasis Ω k₀ p m₀ L ℓ j x) := rfl

/-- Mass-preserving THB-spline quasi-interpolation operator
  `Q g(x) = ∑_{(ℓ,j) selected} a_{ℓ,j}(g) T_{L,(ℓ,j)}(x)` on `openBox a b`. -/
noncomputable def thbQuasiInterp (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) (L : ℕ) (a b : Fin n → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ ℓ : Fin (L + 1), ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ.val),
    if IsTHBSelected Ω k₀ p m₀ L ℓ.val j then
      thbQuasiInterpCoeff Ω k₀ p m₀ L a b g ℓ.val (fun i ↦ (j i).val) *
        truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) x
    else 0

/-- Unfolding identity for `thbQuasiInterp`. -/
theorem thbQuasiInterp_def (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) (L : ℕ) (a b : Fin n → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    thbQuasiInterp Ω k₀ p m₀ L a b g = fun x ↦
      ∑ ℓ : Fin (L + 1), ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ.val),
        if IsTHBSelected Ω k₀ p m₀ L ℓ.val j then
          thbQuasiInterpCoeff Ω k₀ p m₀ L a b g ℓ.val (fun i ↦ (j i).val) *
            truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) x
        else 0 := rfl

/-- Pointwise evaluation formula for `thbQuasiInterp`. -/
@[simp, grind =]
theorem thbQuasiInterp_apply (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) (L : ℕ) (a b : Fin n → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    thbQuasiInterp Ω k₀ p m₀ L a b g x =
      ∑ ℓ : Fin (L + 1), ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ.val),
        if IsTHBSelected Ω k₀ p m₀ L ℓ.val j then
          thbQuasiInterpCoeff Ω k₀ p m₀ L a b g ℓ.val (fun i ↦ (j i).val) *
            truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) x
        else 0 := rfl

/-- Constant-function evaluation of the quasi-interpolation coefficient
  `thbQuasiInterpCoeff`. -/
theorem thbQuasiInterpCoeff_const
    {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))} {k₀ : Fin n → ℕ → ℝ} {p m₀ : Fin n → ℕ}
    {a b : Fin n → ℝ} (hk₀ : ∀ i, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i))
    {L ℓ : ℕ} (hΩ_nested : ∀ r < L, Ω (r + 1) ⊆ Ω r) (hΩ_closed : ∀ r ≤ L, IsClosed (Ω r))
    {j : TensorIndex p (dyadicLastIdx p m₀ ℓ)} (hsel : IsTHBSelected Ω k₀ p m₀ L ℓ j)
    (c : ℝ) :
    thbQuasiInterpCoeff Ω k₀ p m₀ L a b (fun _ ↦ c) ℓ (fun i ↦ (j i).val) = c := by
  have hpos := integral_truncBasis_pos hk₀ hΩ_nested hΩ_closed hsel
  rw [thbQuasiInterpCoeff_def]
  simp_rw [mul_comm _ c]
  rw [MeasureTheory.integral_const_mul]
  field_simp [hpos.ne']

/-- Exact reproduction of constant functions by `thbQuasiInterp` on `halfOpenBox a b`. -/
theorem thbQuasiInterp_const
    {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))} {k₀ : Fin n → ℕ → ℝ} {p m₀ : Fin n → ℕ}
    {a b : Fin n → ℝ} (hk₀ : ∀ i, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i))
    (L : ℕ) (hΩ_nested : ∀ r < L, Ω (r + 1) ⊆ Ω r) (hΩ_closed : ∀ r ≤ L, IsClosed (Ω r))
    (hΩ₀ : closedBox a b ⊆ Ω 0) (c : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ halfOpenBox a b) :
    thbQuasiInterp Ω k₀ p m₀ L a b (fun _ ↦ c) x = c := by
  rw [thbQuasiInterp_apply]
  have hcongr : ∑ ℓ : Fin (L + 1), ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ.val),
      (if IsTHBSelected Ω k₀ p m₀ L ℓ.val j then
        thbQuasiInterpCoeff Ω k₀ p m₀ L a b (fun _ ↦ c) ℓ.val (fun i ↦ (j i).val) *
          truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) x else 0) =
      c * ∑ ℓ : Fin (L + 1), ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ.val),
        (if IsTHBSelected Ω k₀ p m₀ L ℓ.val j then
          truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) x else 0) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hsel
    · rw [thbQuasiInterpCoeff_const hk₀ hΩ_nested hΩ_closed hsel c]
    · rw [mul_zero]
  rw [hcongr, sum_truncBasis_eq_one hk₀ L hΩ_nested hΩ₀ hx, mul_one]

/-- Exact total-mass conservation
  `∫ x in openBox a b, thbQuasiInterp ... g x = ∫ x in openBox a b, g x`
  for any function `g` integrable on `openBox a b`. -/
theorem integral_thbQuasiInterp_eq
    {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))} {k₀ : Fin n → ℕ → ℝ} {p m₀ : Fin n → ℕ}
    {a b : Fin n → ℝ} (hk₀ : ∀ i, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i))
    (L : ℕ) (hΩ_nested : ∀ r < L, Ω (r + 1) ⊆ Ω r) (hΩ_closed : ∀ r ≤ L, IsClosed (Ω r))
    (hΩ₀ : closedBox a b ⊆ Ω 0) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IntegrableOn g (openBox a b) volume) :
    ∫ x in openBox a b, thbQuasiInterp Ω k₀ p m₀ L a b g x = ∫ x in openBox a b, g x := by
  have hint_mul (ℓ : ℕ) (j : Fin n → ℕ) :
      IntegrableOn (fun x ↦ truncBasis Ω k₀ p m₀ L ℓ j x * g x) (openBox a b) volume :=
    hg.bdd_mul (measurable_truncBasis Ω k₀ p m₀ L ℓ j).aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (truncBasis_nonneg hk₀ Ω L ℓ j x)]
        exact truncBasis_le_one hk₀ Ω L ℓ j x)
  have hint_term (ℓ : Fin (L + 1)) (j : TensorIndex p (dyadicLastIdx p m₀ ℓ.val)) :
      IntegrableOn (fun x ↦ if IsTHBSelected Ω k₀ p m₀ L ℓ.val j then
        thbQuasiInterpCoeff Ω k₀ p m₀ L a b g ℓ.val (fun i ↦ (j i).val) *
          truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) x else 0) (openBox a b) volume := by
    by_cases hsel : IsTHBSelected Ω k₀ p m₀ L ℓ.val j
    · simp only [ite_eq_left hsel]
      exact (integrableOn_truncBasis hk₀ Ω L ℓ.val _).const_mul _
    · simp only [ite_eq_right hsel]
      exact integrableOn_zero
  have hint_level (ℓ : Fin (L + 1)) :
      IntegrableOn (fun x ↦ ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ.val),
        if IsTHBSelected Ω k₀ p m₀ L ℓ.val j then
          thbQuasiInterpCoeff Ω k₀ p m₀ L a b g ℓ.val (fun i ↦ (j i).val) *
            truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) x else 0) (openBox a b) volume :=
    integrable_finsetSum univ fun j _ ↦ hint_term ℓ j
  have hsum_int :
      ∫ x in openBox a b, thbQuasiInterp Ω k₀ p m₀ L a b g x =
        ∑ ℓ : Fin (L + 1), ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ.val),
          if IsTHBSelected Ω k₀ p m₀ L ℓ.val j then
            ∫ x in openBox a b, truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) x * g x
          else 0 := by
    simp_rw [thbQuasiInterp_apply]
    rw [integral_finsetSum univ fun ℓ _ ↦ hint_level ℓ]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [integral_finsetSum univ fun j _ ↦ hint_term ℓ j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hsel
    · rw [MeasureTheory.integral_const_mul, thbQuasiInterpCoeff_def]
      have hpos := integral_truncBasis_pos hk₀ hΩ_nested hΩ_closed hsel
      field_simp [hpos.ne']
    · exact MeasureTheory.integral_zero _ _
  have hint_prod (ℓ : Fin (L + 1)) (j : TensorIndex p (dyadicLastIdx p m₀ ℓ.val)) :
      IntegrableOn (fun x ↦ if IsTHBSelected Ω k₀ p m₀ L ℓ.val j then
        truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) x * g x else 0) (openBox a b) volume := by
    by_cases hsel : IsTHBSelected Ω k₀ p m₀ L ℓ.val j
    · simp only [ite_eq_left hsel]; exact hint_mul ℓ.val (fun i ↦ (j i).val)
    · simp only [ite_eq_right hsel]; exact integrableOn_zero
  have hint_prod_level (ℓ : Fin (L + 1)) :
      IntegrableOn (fun x ↦ ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ.val),
        if IsTHBSelected Ω k₀ p m₀ L ℓ.val j then
          truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) x * g x else 0) (openBox a b) volume :=
    integrable_finsetSum univ fun j _ ↦ hint_prod ℓ j
  rw [hsum_int]
  have hswap : (∑ ℓ : Fin (L + 1), ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ.val),
      if IsTHBSelected Ω k₀ p m₀ L ℓ.val j then
        ∫ x in openBox a b, truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) x * g x else 0) =
      ∫ x in openBox a b, (∑ ℓ : Fin (L + 1), ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ.val),
        if IsTHBSelected Ω k₀ p m₀ L ℓ.val j then
          truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) x * g x else 0) := by
    rw [integral_finsetSum univ fun ℓ _ ↦ hint_prod_level ℓ]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [integral_finsetSum univ fun j _ ↦ hint_prod ℓ j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [hswap]
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_openBox' a b) fun x hx ↦ ?_
  have hfactor : (∑ ℓ : Fin (L + 1), ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ.val),
      if IsTHBSelected Ω k₀ p m₀ L ℓ.val j then
        truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) x * g x else 0) =
      (∑ ℓ : Fin (L + 1), ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ.val),
        if IsTHBSelected Ω k₀ p m₀ L ℓ.val j then
          truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) x else 0) * g x := by
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [hfactor, sum_truncBasis_eq_one hk₀ L hΩ_nested hΩ₀ (openBox_subset_halfOpenBox a b hx),
    one_mul]

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

private lemma isSimpleOpenKnot_witness0 :
    IsSimpleOpenKnot (clampedUniformKnot 2 1 0 1) 1 5 0 1 := by
  refine ⟨by decide, zero_lt_one, monotone_clampedUniformKnot 2 1 zero_le_one,
    fun j hj ↦ clampedUniformKnot_of_le 2 1 0 1 hj, ?_,
    fun j hj ↦ clampedUniformKnot_of_ge (by decide : 1 ≤ 2) 0 1 hj⟩
  intro i hi j hj hij
  rw [Set.mem_Icc] at hi hj
  have hcases (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ 3) : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hcases i hi.1 hi.2 with rfl | rfl | rfl <;>
    rcases hcases j hj.1 hj.2 with rfl | rfl | rfl <;>
    first | omega | (norm_num [clampedUniformKnot_def])

private lemma witnessKnot0_eval (k : ℕ → ℝ) (hk : k = clampedUniformKnot 2 1 0 1) :
    k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 1 / 2 ∧ k 3 = 1 ∧ k 4 = 1 := by
  subst hk; norm_num [clampedUniformKnot_def]

private lemma witnessKnot1_eval :
    let k₀ : Fin 1 → ℕ → ℝ := fun _ ↦ clampedUniformKnot 2 1 0 1
    let p : Fin 1 → ℕ := fun _ ↦ 1
    let m₀ : Fin 1 → ℕ := fun _ ↦ 5
    let k₁ := dyadicKnot k₀ p m₀ 1 0
    k₁ 0 = 0 ∧ k₁ 1 = 0 ∧ k₁ 2 = 1 / 4 ∧ k₁ 3 = 1 / 2 ∧
      k₁ 4 = 3 / 4 ∧ k₁ 5 = 1 ∧ k₁ 6 = 1 := by
  intro k₀ p m₀ k₁
  obtain ⟨h0, h1, h2, h3, h4⟩ := witnessKnot0_eval (k₀ 0) rfl
  have hk1_def : k₁ = bisectKnot (k₀ 0) 1 5 := dyadicKnot_succ_apply k₀ p m₀ 0 0
  have hk0_le : ∀ j ≤ 1, k₁ j = 0 := fun j hj ↦ by
    rw [hk1_def, bisectKnot_def]; dsimp only; rw [ite_eq_left hj]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl <;> [exact h0; exact h1]
  have hm5 : 2 * (1 + 1) ≤ 5 := by decide
  have hS : numSpans 1 5 = 2 := by rw [numSpans_def]
  have hk1_2 : k₁ 2 = 1 / 4 := by
    have := bisectKnot_odd (k := k₀ 0) (p := 1) (m := 5) (c := 0) (by omega)
    rw [hk1_def]; simpa [h1, h2] using this.trans (by norm_num [h1, h2])
  have hk1_3 : k₁ 3 = 1 / 2 := by
    have := bisectKnot_even (k := k₀ 0) (p := 1) (m := 5) (c := 1) hm5 (by omega)
    rw [hk1_def]; simpa [h2] using this
  have hk1_4 : k₁ 4 = 3 / 4 := by
    have := bisectKnot_odd (k := k₀ 0) (p := 1) (m := 5) (c := 1) (by omega)
    rw [hk1_def]; simpa [h2, h3] using this.trans (by norm_num [h2, h3])
  have hk1_5 : k₁ 5 = 1 := by
    have := bisectKnot_even_succ (k := k₀ 0) (p := 1) (m := 5) (c := 1) hm5 (by omega)
    rw [hk1_def]; simpa [h3] using this
  have hk1_6 : k₁ 6 = 1 := by
    rw [hk1_def, bisectKnot_def]; dsimp only
    rw [ite_eq_right (by decide : ¬ 6 ≤ 1), ite_eq_right (by rw [numSpans_def]; decide)]; exact h3
  exact ⟨hk0_le 0 (by decide), hk0_le 1 (by decide), hk1_2, hk1_3, hk1_4, hk1_5, hk1_6⟩

private lemma witness_closedSupport_1d {k : Fin 1 → ℕ → ℝ} {p j : Fin 1 → ℕ}
    {u v : ℝ} (hu : k 0 (j 0) = u) (hv : k 0 (j 0 + p 0 + 1) = v) :
    closedSupport k p j = closedBox (fun _ ↦ u) (fun _ ↦ v) := by
  ext x; simp only [mem_closedSupport, mem_closedBox]
  exact ⟨fun h i ↦ by fin_cases i; simpa [hu, hv] using h 0,
    fun h i ↦ by fin_cases i; simpa [hu, hv] using h 0⟩

/-- **Concrete two-level linear THB-spline witness**: on `[0, 1]` with `n = 1`, `p = 1`,
  `m₀ = 5` (two coarse spans `[0, 1/2]` and `[1/2, 1]`), and nested refined domain
  `Ω 1 = [0, 1/2]`, verifies active GJS selection, strict truncation
  `truncBasis < tensorBasisOn` at `x₀ = 1/4 ∈ Ω 1`, exact partition of unity, global linear
  independence, strict integral positivity, constant reproduction, and mass conservation. -/
theorem exists_thb_two_level_linear_witness :
    let k₀ : Fin 1 → ℕ → ℝ := fun _ ↦ clampedUniformKnot 2 1 0 1
    let p : Fin 1 → ℕ := fun _ ↦ 1
    let m₀ : Fin 1 → ℕ := fun _ ↦ 5
    let a : Fin 1 → ℝ := fun _ ↦ 0
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let Ω : ℕ → Set (EuclideanSpace ℝ (Fin 1)) :=
      fun r ↦ if r = 0 then closedBox a b else closedBox (fun _ ↦ 0) (fun _ ↦ 1 / 2)
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1 / 4)
    (∀ i, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i)) ∧
      (∀ r < 1, Ω (r + 1) ⊆ Ω r) ∧ (∀ r ≤ 1, IsClosed (Ω r)) ∧ (closedBox a b ⊆ Ω 0) ∧
      ¬ IsTHBSelected Ω k₀ p m₀ 1 0 (fun _ ↦ ⟨0, by simp [p, m₀, numBasis_def]⟩) ∧
      IsTHBSelected Ω k₀ p m₀ 1 0 (fun _ ↦ ⟨1, by simp [p, m₀, numBasis_def]⟩) ∧
      IsTHBSelected Ω k₀ p m₀ 1 0 (fun _ ↦ ⟨2, by simp [p, m₀, numBasis_def]⟩) ∧
      IsTHBSelected Ω k₀ p m₀ 1 1
        (fun _ ↦ ⟨0, by simp [p, m₀, numBasis_def, dyadicLastIdx_succ_apply]⟩) ∧
      IsTHBSelected Ω k₀ p m₀ 1 1
        (fun _ ↦ ⟨1, by simp [p, m₀, numBasis_def, dyadicLastIdx_succ_apply]⟩) ∧
      ¬ IsTHBSelected Ω k₀ p m₀ 1 1
        (fun _ ↦ ⟨2, by simp [p, m₀, numBasis_def, dyadicLastIdx_succ_apply]⟩) ∧
      x₀ ∈ Ω 1 ∧
      truncBasis Ω k₀ p m₀ 1 0 (fun _ ↦ 1) x₀ = 0 ∧
      tensorBasisOn k₀ p (fun _ ↦ 1) x₀ = 1 / 2 ∧
      truncBasis Ω k₀ p m₀ 1 0 (fun _ ↦ 1) x₀ < tensorBasisOn k₀ p (fun _ ↦ 1) x₀ ∧
      (∑ ℓ : Fin 2, ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ.val),
        if IsTHBSelected Ω k₀ p m₀ 1 ℓ.val j then
          truncBasis Ω k₀ p m₀ 1 ℓ.val (fun i ↦ (j i).val) x₀ else 0) = 1 ∧
      LinearIndependent ℝ (fun (s : THBIndex Ω k₀ p m₀ 1) (x : openBox a b) ↦
        truncBasis Ω k₀ p m₀ 1 s.val.1.val (fun i ↦ (s.val.2 i).val) x.val) ∧
      (∀ s : THBIndex Ω k₀ p m₀ 1,
        0 < ∫ x in openBox a b, truncBasis Ω k₀ p m₀ 1 s.val.1.val (fun i ↦ (s.val.2 i).val) x) ∧
      thbQuasiInterp Ω k₀ p m₀ 1 a b (fun _ ↦ (3 : ℝ)) x₀ = 3 ∧
      (∫ x in openBox a b, thbQuasiInterp Ω k₀ p m₀ 1 a b (fun x ↦ x 0) x) =
        ∫ x in openBox a b, (x 0) := by
  intro k₀ p m₀ a b Ω x₀
  have hk₀ : ∀ i, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i) := fun _ ↦
    isSimpleOpenKnot_witness0
  have hΩ_nested : ∀ r < 1, Ω (r + 1) ⊆ Ω r := fun r hr ↦ by
    obtain rfl : r = 0 := by omega
    intro x hx
    dsimp only [Ω] at hx ⊢
    rw [ite_eq_right (by decide : 1 ≠ 0), mem_closedBox] at hx
    rw [ite_eq_left rfl, mem_closedBox]
    intro i; exact ⟨(hx i).1, (hx i).2.trans (by norm_num [b])⟩
  have hΩ_closed : ∀ r ≤ 1, IsClosed (Ω r) := fun r _ ↦ by
    dsimp [Ω]; split_ifs <;> exact isClosed_closedBox _ _
  have hΩ₀ : closedBox a b ⊆ Ω 0 := fun x hx ↦ hx
  obtain ⟨h00, h01, h02, h03, h04⟩ := witnessKnot0_eval (k₀ 0) rfl
  obtain ⟨h10, h11, h12, h13, h14, h15, h16⟩ := witnessKnot1_eval
  have hsup00 : closedSupport (dyadicKnot k₀ p m₀ 0) p (fun _ ↦ 0) =
      closedBox (fun _ ↦ 0) (fun _ ↦ 1 / 2) := witness_closedSupport_1d h00 h02
  have hsup01 : closedSupport (dyadicKnot k₀ p m₀ 0) p (fun _ ↦ 1) =
      closedBox (fun _ ↦ 0) (fun _ ↦ 1) := witness_closedSupport_1d h01 h03
  have hsup02 : closedSupport (dyadicKnot k₀ p m₀ 0) p (fun _ ↦ 2) =
      closedBox (fun _ ↦ 1 / 2) (fun _ ↦ 1) := witness_closedSupport_1d h02 h04
  have hsup10 : closedSupport (dyadicKnot k₀ p m₀ 1) p (fun _ ↦ 0) =
      closedBox (fun _ ↦ 0) (fun _ ↦ 1 / 4) := witness_closedSupport_1d h10 h12
  have hsup11 : closedSupport (dyadicKnot k₀ p m₀ 1) p (fun _ ↦ 1) =
      closedBox (fun _ ↦ 0) (fun _ ↦ 1 / 2) := witness_closedSupport_1d h11 h13
  have hsup12 : closedSupport (dyadicKnot k₀ p m₀ 1) p (fun _ ↦ 2) =
      closedBox (fun _ ↦ 1 / 4) (fun _ ↦ 3 / 4) := witness_closedSupport_1d h12 h14
  have hsel00 : ¬ IsTHBSelected Ω k₀ p m₀ 1 0
      (fun _ ↦ ⟨0, by simp [p, m₀, numBasis_def]⟩) := by
    rw [isTHBSelected_lt_iff Ω k₀ p m₀ zero_lt_one]
    intro ⟨_, hnot⟩; apply hnot
    change closedSupport (dyadicKnot k₀ p m₀ 0) p (fun _ ↦ 0) ⊆ Ω 1
    rw [hsup00]; dsimp only [Ω]; rw [ite_eq_right (by decide : 1 ≠ 0)]
  have hsel01 : IsTHBSelected Ω k₀ p m₀ 1 0
      (fun _ ↦ ⟨1, by simp [p, m₀, numBasis_def]⟩) := by
    rw [isTHBSelected_lt_iff Ω k₀ p m₀ zero_lt_one]
    refine ⟨?_, ?_⟩
    · change closedSupport (dyadicKnot k₀ p m₀ 0) p (fun _ ↦ 1) ⊆ Ω 0
      rw [hsup01]; dsimp only [Ω]; rw [ite_eq_left rfl]
    · intro hsub
      have h1 : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) ∈ Ω 1 := by
        refine hsub ?_
        change (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) ∈
          closedSupport (dyadicKnot k₀ p m₀ 0) p (fun _ ↦ 1)
        rw [hsup01, mem_closedBox]; intro i; norm_num
      dsimp only [Ω] at h1; rw [ite_eq_right (by decide : 1 ≠ 0), mem_closedBox] at h1
      have hbad := (h1 0).2; norm_num at hbad
  have hsel02 : IsTHBSelected Ω k₀ p m₀ 1 0
      (fun _ ↦ ⟨2, by simp [p, m₀, numBasis_def]⟩) := by
    rw [isTHBSelected_lt_iff Ω k₀ p m₀ zero_lt_one]
    refine ⟨?_, ?_⟩
    · intro x hx
      change x ∈ closedSupport (dyadicKnot k₀ p m₀ 0) p (fun _ ↦ 2) at hx
      rw [hsup02, mem_closedBox] at hx
      dsimp only [Ω]; rw [ite_eq_left rfl, mem_closedBox]
      intro i; exact ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hx i).1, (hx i).2⟩
    · intro hsub
      have h1 : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) ∈ Ω 1 := by
        refine hsub ?_
        change (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) ∈
          closedSupport (dyadicKnot k₀ p m₀ 0) p (fun _ ↦ 2)
        rw [hsup02, mem_closedBox]; intro i; norm_num
      dsimp only [Ω] at h1; rw [ite_eq_right (by decide : 1 ≠ 0), mem_closedBox] at h1
      have hbad := (h1 0).2; norm_num at hbad
  have hsel10 : IsTHBSelected Ω k₀ p m₀ 1 1
      (fun _ ↦ ⟨0, by simp [p, m₀, numBasis_def, dyadicLastIdx_succ_apply]⟩) := by
    rw [isTHBSelected_top_iff]; intro x hx
    change x ∈ closedSupport (dyadicKnot k₀ p m₀ 1) p (fun _ ↦ 0) at hx
    rw [hsup10, mem_closedBox] at hx
    dsimp only [Ω]; rw [ite_eq_right (by decide : 1 ≠ 0), mem_closedBox]
    intro i; exact ⟨(hx i).1, (hx i).2.trans (by norm_num)⟩
  have hsel11 : IsTHBSelected Ω k₀ p m₀ 1 1
      (fun _ ↦ ⟨1, by simp [p, m₀, numBasis_def, dyadicLastIdx_succ_apply]⟩) := by
    rw [isTHBSelected_top_iff]
    change closedSupport (dyadicKnot k₀ p m₀ 1) p (fun _ ↦ 1) ⊆ Ω 1
    rw [hsup11]; dsimp only [Ω]; rw [ite_eq_right (by decide : 1 ≠ 0)]
  have hsel12 : ¬ IsTHBSelected Ω k₀ p m₀ 1 1
      (fun _ ↦ ⟨2, by simp [p, m₀, numBasis_def, dyadicLastIdx_succ_apply]⟩) := by
    rw [isTHBSelected_top_iff]; intro hsub
    have h1 : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (3 / 4 : ℝ))) ∈ Ω 1 := by
      refine hsub ?_
      change (WithLp.toLp 2 (fun _ : Fin 1 ↦ (3 / 4 : ℝ))) ∈
        closedSupport (dyadicKnot k₀ p m₀ 1) p (fun _ ↦ 2)
      rw [hsup12, mem_closedBox]; intro i; norm_num
    dsimp only [Ω] at h1; rw [ite_eq_right (by decide : 1 ≠ 0), mem_closedBox] at h1
    have hbad := (h1 0).2; norm_num at hbad
  have hx₀_Ω1 : x₀ ∈ Ω 1 := by
    dsimp only [Ω]; rw [ite_eq_right (by decide : 1 ≠ 0), mem_closedBox]
    intro i; dsimp [x₀]; norm_num
  have hx₀_half : x₀ ∈ halfOpenBox a b := by
    rw [mem_halfOpenBox]; intro i; dsimp [x₀, a, b]; norm_num
  have htrunc_zero : truncBasis Ω k₀ p m₀ 1 0 (fun _ ↦ 1) x₀ = 0 := by
    rw [truncBasis_apply]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hq_val : (q 0).val < 5 := by
      simpa [p, m₀, numBasis_def, dyadicLastIdx_succ_apply] using (q 0).isLt
    have hq_cases : (q 0).val = 0 ∨ (q 0).val = 1 ∨ (q 0).val = 2 ∨ (q 0).val = 3 ∨
        (q 0).val = 4 := by omega
    have hq_eq : (fun i ↦ (q i).val) = fun _ ↦ (q 0).val := funext fun i ↦ by fin_cases i; rfl
    rw [hq_eq]
    rcases hq_cases with hq | hq | hq | hq | hq
    · rw [hq, truncCoeff_succ_of_le Ω k₀ p m₀ le_rfl,
        truncStep_eq_zero_of_subset _ _ _ _ _ _ (by
          rw [hsup10]; intro x hx; rw [mem_closedBox] at hx
          dsimp only [Ω]; rw [ite_eq_right (by decide : 1 ≠ 0), mem_closedBox]
          intro i; exact ⟨(hx i).1, (hx i).2.trans (by norm_num)⟩), zero_mul]
    · rw [hq, truncCoeff_succ_of_le Ω k₀ p m₀ le_rfl,
        truncStep_eq_zero_of_subset _ _ _ _ _ _ (by
          rw [hsup11]; dsimp only [Ω]; rw [ite_eq_right (by decide : 1 ≠ 0)]), zero_mul]
    · have hb2 : basis (dyadicKnot k₀ p m₀ 1 0) 1 2 (1 / 4) = 0 := by
        have hb03 : basis (dyadicKnot k₀ p m₀ 1 0) 0 3 (1 / 4) = 0 :=
          basis_eq_zero_of_lt (isSimpleOpenKnot_dyadicKnot hk₀ 1 0).monotone (by rw [h13]; norm_num)
        rw [basis_succ_apply, hb03, h12, h13, h14]; norm_num
      rw [hq, tensorBasisOn_apply, Fin.prod_univ_one]; dsimp only [x₀]; rw [hb2, mul_zero]
    · have hb3 : basis (dyadicKnot k₀ p m₀ 1 0) 1 3 (1 / 4) = 0 :=
        basis_eq_zero_of_lt (isSimpleOpenKnot_dyadicKnot hk₀ 1 0).monotone (by rw [h13]; norm_num)
      rw [hq, tensorBasisOn_apply, Fin.prod_univ_one]; dsimp only [x₀]; rw [hb3, mul_zero]
    · have hb4 : basis (dyadicKnot k₀ p m₀ 1 0) 1 4 (1 / 4) = 0 :=
        basis_eq_zero_of_lt (isSimpleOpenKnot_dyadicKnot hk₀ 1 0).monotone (by rw [h14]; norm_num)
      rw [hq, tensorBasisOn_apply, Fin.prod_univ_one]; dsimp only [x₀]; rw [hb4, mul_zero]
  have hcoarse_val : tensorBasisOn k₀ p (fun _ ↦ 1) x₀ = 1 / 2 := by
    rw [tensorBasisOn_apply, Fin.prod_univ_one]
    have hb01 : basis (k₀ 0) 0 1 (1 / 4) = 1 := by
      rw [basis_zero_apply, h01, h02, ite_eq_left (by norm_num)]
    have hb02 : basis (k₀ 0) 0 2 (1 / 4) = 0 :=
      basis_eq_zero_of_lt (hk₀ 0).monotone (by rw [h02]; norm_num)
    dsimp [x₀]; rw [basis_succ_apply, hb01, hb02, h01, h02, h03]; norm_num
  have hg_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) (openBox a b) volume := by
    refine IntegrableOn.of_bound (volume_openBox_lt_top a b)
      ((EuclideanSpace.proj 0).continuous.measurable.aestronglyMeasurable.restrict) 1 ?_
    filter_upwards [ae_restrict_mem (measurableSet_openBox' a b)] with x hx
    rw [mem_openBox] at hx
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hx 0).1], by linarith [(hx 0).2]⟩
  refine ⟨hk₀, hΩ_nested, hΩ_closed, hΩ₀, hsel00, hsel01, hsel02, hsel10, hsel11, hsel12,
    hx₀_Ω1, htrunc_zero, hcoarse_val, by linarith,
    sum_truncBasis_eq_one hk₀ 1 hΩ_nested hΩ₀ hx₀_half,
    linearIndependent_truncBasis hk₀ 1 hΩ_nested hΩ_closed,
    fun s ↦ integral_truncBasis_pos hk₀ hΩ_nested hΩ_closed s.property,
    thbQuasiInterp_const hk₀ 1 hΩ_nested hΩ_closed hΩ₀ 3 hx₀_half,
    integral_thbQuasiInterp_eq hk₀ 1 hΩ_nested hΩ_closed hΩ₀ hg_int⟩

private lemma witness_untruncated_sum :
    let k₀ : Fin 1 → ℕ → ℝ := fun _ ↦ clampedUniformKnot 2 1 0 1
    let p : Fin 1 → ℕ := fun _ ↦ 1
    let m₀ : Fin 1 → ℕ := fun _ ↦ 5
    let Ω : ℕ → Set (EuclideanSpace ℝ (Fin 1)) :=
      fun r ↦ if r = 0 then closedBox (fun _ ↦ 0) (fun _ ↦ 1)
        else closedBox (fun _ ↦ 0) (fun _ ↦ 1 / 2)
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1 / 4)
    (∑ ℓ : Fin 2, ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ.val),
      if IsTHBSelected Ω k₀ p m₀ 1 ℓ.val j then
        tensorBasisOn (dyadicKnot k₀ p m₀ ℓ.val) p (fun i ↦ (j i).val) x₀ else 0) = 3 / 2 := by
  intro k₀ p m₀ Ω x₀
  have hk₀ : ∀ i : Fin 1, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (0 : ℝ) 1 :=
    fun _ ↦ isSimpleOpenKnot_witness0
  obtain ⟨h00, h01, h02, h03, h04⟩ := witnessKnot0_eval (k₀ 0) rfl
  obtain ⟨h10, h11, h12, h13, h14, h15, h16⟩ := witnessKnot1_eval
  have hsup01 := witness_closedSupport_1d (k := dyadicKnot k₀ p m₀ 0) (p := p) (j := fun _ ↦ 1)
    (by simpa [dyadicKnot_zero] using h01) (by simpa [dyadicKnot_zero, p] using h03)
  have hsup02 := witness_closedSupport_1d (k := dyadicKnot k₀ p m₀ 0) (p := p) (j := fun _ ↦ 2)
    (by simpa [dyadicKnot_zero] using h02) (by simpa [dyadicKnot_zero, p] using h04)
  have hsup11 := witness_closedSupport_1d (k := dyadicKnot k₀ p m₀ 1) (p := p) (j := fun _ ↦ 1)
    h11 h13
  have hsup12 := witness_closedSupport_1d (k := dyadicKnot k₀ p m₀ 1) (p := p) (j := fun _ ↦ 2)
    h12 h14
  have hsup13 := witness_closedSupport_1d (k := dyadicKnot k₀ p m₀ 1) (p := p) (j := fun _ ↦ 3)
    h13 h15
  have hsup14 := witness_closedSupport_1d (k := dyadicKnot k₀ p m₀ 1) (p := p) (j := fun _ ↦ 4)
    h14 h16
  have hsum0 : (∑ j : TensorIndex p (dyadicLastIdx p m₀ 0),
      if IsTHBSelected Ω k₀ p m₀ 1 0 j then
        tensorBasisOn (dyadicKnot k₀ p m₀ 0) p (fun i ↦ (j i).val) x₀ else 0) = 1 / 2 := by
    have hb01 : basis (k₀ 0) 1 1 (1 / 4) = 1 / 2 := by
      have h0_1 : basis (k₀ 0) 0 1 (1 / 4) = 1 := by
        rw [basis_zero_apply, h01, h02, ite_eq_left (by norm_num)]
      have h0_2 : basis (k₀ 0) 0 2 (1 / 4) = 0 :=
        basis_eq_zero_of_lt isSimpleOpenKnot_witness0.monotone
          (by rw [show clampedUniformKnot 2 1 0 1 2 = 1 / 2 from h02]; norm_num)
      rw [basis_succ_apply, h0_1, h0_2, h01, h02, h03]; norm_num
    have hb02 : basis (k₀ 0) 1 2 (1 / 4) = 0 :=
      basis_eq_zero_of_lt isSimpleOpenKnot_witness0.monotone
        (by rw [show clampedUniformKnot 2 1 0 1 2 = 1 / 2 from h02]; norm_num)
    let j1 : TensorIndex p (dyadicLastIdx p m₀ 0) := fun _ ↦ ⟨1, by simp [p, m₀, numBasis_def]⟩
    rw [Finset.sum_eq_single j1 (fun q _ hq ↦ ?_) (fun h ↦ absurd (mem_univ j1) h)]
    · have hsel1 : IsTHBSelected Ω k₀ p m₀ 1 0 j1 := by
        rw [isTHBSelected_lt_iff Ω k₀ p m₀ zero_lt_one]
        refine ⟨?_, fun hsub ↦ ?_⟩
        · change closedSupport (dyadicKnot k₀ p m₀ 0) p (fun _ ↦ 1) ⊆ Ω 0
          rw [hsup01]; dsimp only [Ω]; rw [ite_eq_left rfl]
        · have h1 : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) ∈ Ω 1 := by
            refine hsub ?_
            change (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) ∈
              closedSupport (dyadicKnot k₀ p m₀ 0) p (fun _ ↦ 1)
            rw [hsup01, mem_closedBox]; intro i; norm_num
          dsimp only [Ω] at h1; rw [ite_eq_right (by decide : 1 ≠ 0), mem_closedBox] at h1
          have hbad := (h1 0).2; norm_num at hbad
      rw [ite_eq_left hsel1, tensorBasisOn_apply, Fin.prod_univ_one]
      dsimp only [j1, x₀]; simpa [dyadicKnot_zero] using hb01
    · have hq_lt : (q 0).val < 3 := by simpa [p, m₀, numBasis_def] using (q 0).isLt
      have hq_ne1 : (q 0).val ≠ 1 := fun heq ↦ hq (funext fun i ↦ by fin_cases i; exact Fin.ext heq)
      have hq_cases : (q 0).val = 0 ∨ (q 0).val = 2 := by omega
      rcases hq_cases with hq0 | hq2
      · have hnot0 : ¬ IsTHBSelected Ω k₀ p m₀ 1 0 q := by
          rw [isTHBSelected_lt_iff Ω k₀ p m₀ zero_lt_one]
          intro ⟨_, hnot⟩; apply hnot
          have hq_fn : (fun i ↦ (q i).val) = fun _ ↦ 0 :=
            funext fun i ↦ by fin_cases i; exact hq0
          rw [hq_fn, witness_closedSupport_1d (k := dyadicKnot k₀ p m₀ 0) (p := p) (j := fun _ ↦ 0)
            (by simpa [dyadicKnot_zero] using h00) (by simpa [dyadicKnot_zero] using h02)]
          dsimp only [Ω]; rw [ite_eq_right (by decide : 1 ≠ 0)]
          intro x hx; rw [mem_closedBox] at hx ⊢
          intro i; exact ⟨(hx i).1, (hx i).2.trans (by norm_num)⟩
        rw [ite_eq_right hnot0]
      · have hq_fn : (fun i ↦ (q i).val) = fun _ ↦ 2 :=
          funext fun i ↦ by fin_cases i; exact hq2
        rw [hq_fn, dyadicKnot_zero, tensorBasisOn_apply, Fin.prod_univ_one]
        dsimp only [x₀, p]; rw [hb02, ite_self]
  have hsum1 : (∑ j : TensorIndex p (dyadicLastIdx p m₀ 1),
      if IsTHBSelected Ω k₀ p m₀ 1 1 j then
        tensorBasisOn (dyadicKnot k₀ p m₀ 1) p (fun i ↦ (j i).val) x₀ else 0) = 1 := by
    have hb11 : basis (dyadicKnot k₀ p m₀ 1 0) 1 1 (1 / 4) = 1 := by
      have h0_1 : basis (dyadicKnot k₀ p m₀ 1 0) 0 1 (1 / 4) = 0 :=
        basis_eq_zero_of_le (isSimpleOpenKnot_dyadicKnot hk₀ 1 0).monotone (by rw [h12])
      have h0_2 : basis (dyadicKnot k₀ p m₀ 1 0) 0 2 (1 / 4) = 1 := by
        rw [basis_zero_apply, h12, h13, ite_eq_left (by norm_num)]
      rw [basis_succ_apply, h0_1, h0_2, h11, h12, h13]; norm_num
    let j1 : TensorIndex p (dyadicLastIdx p m₀ 1) :=
      fun _ ↦ ⟨1, by simp [p, m₀, numBasis_def, dyadicLastIdx_succ_apply]⟩
    rw [Finset.sum_eq_single j1 (fun q _ hq ↦ ?_) (fun h ↦ absurd (mem_univ j1) h)]
    · have hsel1 : IsTHBSelected Ω k₀ p m₀ 1 1 j1 := by
        rw [isTHBSelected_top_iff]
        change closedSupport (dyadicKnot k₀ p m₀ 1) p (fun _ ↦ 1) ⊆ Ω 1
        rw [hsup11]; dsimp only [Ω]; rw [ite_eq_right (by decide : 1 ≠ 0)]
      rw [ite_eq_left hsel1, tensorBasisOn_apply, Fin.prod_univ_one]
      dsimp only [j1, x₀]; exact hb11
    · have hq_lt : (q 0).val < 5 := by
        simpa [p, m₀, numBasis_def, dyadicLastIdx_succ_apply] using (q 0).isLt
      have hq_ne1 : (q 0).val ≠ 1 := fun heq ↦ hq (funext fun i ↦ by fin_cases i; exact Fin.ext heq)
      have hq_cases : (q 0).val = 0 ∨ (q 0).val = 2 ∨ (q 0).val = 3 ∨ (q 0).val = 4 := by omega
      rcases hq_cases with hq0 | hq2 | hq3 | hq4
      · have hb10 : basis (dyadicKnot k₀ p m₀ 1 0) 1 0 (1 / 4) = 0 :=
          basis_eq_zero_of_le (isSimpleOpenKnot_dyadicKnot hk₀ 1 0).monotone (by rw [h12])
        have hq_fn : (fun i ↦ (q i).val) = fun _ ↦ 0 :=
          funext fun i ↦ by fin_cases i; exact hq0
        rw [hq_fn, tensorBasisOn_apply, Fin.prod_univ_one]
        dsimp only [x₀, p]; rw [hb10, ite_self]
      · have hnot2 : ¬ IsTHBSelected Ω k₀ p m₀ 1 1 q := by
          rw [isTHBSelected_top_iff]; intro hsub
          have hq_fn : (fun i ↦ (q i).val) = fun _ ↦ 2 :=
            funext fun i ↦ by fin_cases i; exact hq2
          rw [hq_fn, hsup12] at hsub
          have h1 : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (3 / 4 : ℝ))) ∈ Ω 1 :=
            hsub (by rw [mem_closedBox]; intro i; norm_num)
          dsimp only [Ω] at h1; rw [ite_eq_right (by decide : 1 ≠ 0), mem_closedBox] at h1
          have hbad := (h1 0).2; norm_num at hbad
        rw [ite_eq_right hnot2]
      · have hnot3 : ¬ IsTHBSelected Ω k₀ p m₀ 1 1 q := by
          rw [isTHBSelected_top_iff]; intro hsub
          have hq_fn : (fun i ↦ (q i).val) = fun _ ↦ 3 :=
            funext fun i ↦ by fin_cases i; exact hq3
          rw [hq_fn, hsup13] at hsub
          have h1 : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) ∈ Ω 1 :=
            hsub (by rw [mem_closedBox]; intro i; norm_num)
          dsimp only [Ω] at h1; rw [ite_eq_right (by decide : 1 ≠ 0), mem_closedBox] at h1
          have hbad := (h1 0).2; norm_num at hbad
        rw [ite_eq_right hnot3]
      · have hnot4 : ¬ IsTHBSelected Ω k₀ p m₀ 1 1 q := by
          rw [isTHBSelected_top_iff]; intro hsub
          have hq_fn : (fun i ↦ (q i).val) = fun _ ↦ 4 :=
            funext fun i ↦ by fin_cases i; exact hq4
          rw [hq_fn, hsup14] at hsub
          have h1 : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) ∈ Ω 1 :=
            hsub (by rw [mem_closedBox]; intro i; norm_num)
          dsimp only [Ω] at h1; rw [ite_eq_right (by decide : 1 ≠ 0), mem_closedBox] at h1
          have hbad := (h1 0).2; norm_num at hbad
        rw [ite_eq_right hnot4]
  rw [Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one]
  rw [hsum0, hsum1]; norm_num

/-- **Untruncated hierarchical B-spline counterexample**: omitting truncation on the active
  GJS selection of `exists_thb_two_level_linear_witness` breaks partition of unity at
  `x₀ = 1/4` (`sum = 3 / 2 ≠ 1`). -/
theorem exists_thb_untruncated_not_partition_witness :
    let k₀ : Fin 1 → ℕ → ℝ := fun _ ↦ clampedUniformKnot 2 1 0 1
    let Ω : ℕ → Set (EuclideanSpace ℝ (Fin 1)) :=
      fun r ↦ if r = 0 then closedBox (fun _ ↦ 0) (fun _ ↦ 1)
        else closedBox (fun _ ↦ 0) (fun _ ↦ 1 / 2)
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1 / 4)
    x₀ ∈ openBox (fun _ ↦ 0) (fun _ ↦ 1) ∧
      (∑ ℓ : Fin 2, ∑ j : TensorIndex (fun _ ↦ 1) (dyadicLastIdx (fun _ ↦ 1) (fun _ ↦ 5) ℓ.val),
        if IsTHBSelected Ω k₀ (fun _ ↦ 1) (fun _ ↦ 5) 1 ℓ.val j then
          tensorBasisOn (dyadicKnot k₀ (fun _ ↦ 1) (fun _ ↦ 5) ℓ.val) (fun _ ↦ 1)
            (fun i ↦ (j i).val) x₀ else 0) = 3 / 2 ∧
      (∑ ℓ : Fin 2, ∑ j : TensorIndex (fun _ ↦ 1) (dyadicLastIdx (fun _ ↦ 1) (fun _ ↦ 5) ℓ.val),
        if IsTHBSelected Ω k₀ (fun _ ↦ 1) (fun _ ↦ 5) 1 ℓ.val j then
          tensorBasisOn (dyadicKnot k₀ (fun _ ↦ 1) (fun _ ↦ 5) ℓ.val) (fun _ ↦ 1)
            (fun i ↦ (j i).val) x₀ else 0) ≠ 1 := by
  refine ⟨fun i ↦ ⟨by norm_num, by norm_num⟩, witness_untruncated_sum, ?_⟩
  rw [witness_untruncated_sum]; norm_num

/-- **Non-nested subdomain counterexample**: when `Ω 1 ⊈ Ω 0` (`Ω 0 = [0, 1/2]` and
  `Ω 1 = [1/2, 1]`), the THB-spline sum at `x₀ = 1/4` is at most `1 / 2` and fails
  partition of unity (`≠ 1`). -/
theorem exists_thb_non_nested_not_partition_witness :
    let k₀ : Fin 1 → ℕ → ℝ := fun _ ↦ clampedUniformKnot 2 1 0 1
    let Ω : ℕ → Set (EuclideanSpace ℝ (Fin 1)) :=
      fun r ↦ if r = 0 then closedBox (fun _ ↦ 0) (fun _ ↦ 1 / 2)
        else closedBox (fun _ ↦ 1 / 2) (fun _ ↦ 1)
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1 / 4)
    ¬ Ω 1 ⊆ Ω 0 ∧ x₀ ∈ openBox (fun _ ↦ 0) (fun _ ↦ 1) ∧
      (∑ ℓ : Fin 2, ∑ j : TensorIndex (fun _ ↦ 1) (dyadicLastIdx (fun _ ↦ 1) (fun _ ↦ 5) ℓ.val),
        if IsTHBSelected Ω k₀ (fun _ ↦ 1) (fun _ ↦ 5) 1 ℓ.val j then
          truncBasis Ω k₀ (fun _ ↦ 1) (fun _ ↦ 5) 1 ℓ.val (fun i ↦ (j i).val) x₀ else 0) ≤
        1 / 2 ∧
      (∑ ℓ : Fin 2, ∑ j : TensorIndex (fun _ ↦ 1) (dyadicLastIdx (fun _ ↦ 1) (fun _ ↦ 5) ℓ.val),
        if IsTHBSelected Ω k₀ (fun _ ↦ 1) (fun _ ↦ 5) 1 ℓ.val j then
          truncBasis Ω k₀ (fun _ ↦ 1) (fun _ ↦ 5) 1 ℓ.val (fun i ↦ (j i).val) x₀ else 0) ≠
        1 := by
  intro k₀ Ω x₀
  let p : Fin 1 → ℕ := fun _ ↦ 1
  let m₀ : Fin 1 → ℕ := fun _ ↦ 5
  have hk₀ : ∀ i : Fin 1, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (0 : ℝ) 1 :=
    fun _ ↦ isSimpleOpenKnot_witness0
  obtain ⟨h00, h01, h02, h03, h04⟩ := witnessKnot0_eval (k₀ 0) rfl
  have hnot_nest : ¬ Ω 1 ⊆ Ω 0 := fun hsub ↦ by
    have h1 : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) ∈ Ω 0 :=
      hsub (by dsimp only [Ω]; rw [ite_eq_right (by decide : 1 ≠ 0), mem_closedBox]
               intro i; norm_num)
    dsimp only [Ω] at h1; rw [ite_eq_left rfl, mem_closedBox] at h1
    have hbad := (h1 0).2; norm_num at hbad
  have hx₀_mem : x₀ ∈ openBox (fun _ ↦ 0) (fun _ ↦ 1) := fun i ↦ by
    dsimp [x₀]; norm_num
  have hsum0 : (∑ j : TensorIndex p (dyadicLastIdx p m₀ 0),
      if IsTHBSelected Ω k₀ p m₀ 1 0 j then
        truncBasis Ω k₀ p m₀ 1 0 (fun i ↦ (j i).val) x₀ else 0) ≤ 1 / 2 := by
    let j0 : TensorIndex p (dyadicLastIdx p m₀ 0) := fun _ ↦ ⟨0, by simp [p, m₀, numBasis_def]⟩
    have hrest : ∀ q ∈ (Finset.univ : Finset (TensorIndex p (dyadicLastIdx p m₀ 0))), q ≠ j0 →
        (if IsTHBSelected Ω k₀ p m₀ 1 0 q then
          truncBasis Ω k₀ p m₀ 1 0 (fun i ↦ (q i).val) x₀ else 0) = 0 := by
      intro q _ hq
      have hq_lt : (q 0).val < 3 := by simpa [p, m₀, numBasis_def] using (q 0).isLt
      have hq_ne0 : (q 0).val ≠ 0 := fun heq ↦ hq (funext fun i ↦ by fin_cases i; exact Fin.ext heq)
      have hq_cases : (q 0).val = 1 ∨ (q 0).val = 2 := by omega
      have hnot : ¬ IsTHBSelected Ω k₀ p m₀ 1 0 q := by
        rw [isTHBSelected_lt_iff Ω k₀ p m₀ zero_lt_one]
        intro ⟨hsub, _⟩
        rcases hq_cases with hq1 | hq2
        · have hq_fn : (fun i ↦ (q i).val) = fun _ ↦ 1 :=
            funext fun i ↦ by fin_cases i; exact hq1
          rw [hq_fn, witness_closedSupport_1d (k := dyadicKnot k₀ p m₀ 0) (p := p) (j := fun _ ↦ 1)
            (by simpa [dyadicKnot_zero] using h01) (by simpa [dyadicKnot_zero, p] using h03)]
            at hsub
          have h1 : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) ∈ Ω 0 :=
            hsub (by rw [mem_closedBox]; intro i; norm_num)
          dsimp only [Ω] at h1; rw [ite_eq_left rfl, mem_closedBox] at h1
          have hbad := (h1 0).2; norm_num at hbad
        · have hq_fn : (fun i ↦ (q i).val) = fun _ ↦ 2 :=
            funext fun i ↦ by fin_cases i; exact hq2
          rw [hq_fn, witness_closedSupport_1d (k := dyadicKnot k₀ p m₀ 0) (p := p) (j := fun _ ↦ 2)
            (by simpa [dyadicKnot_zero] using h02) (by simpa [dyadicKnot_zero, p] using h04)]
            at hsub
          have h1 : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) ∈ Ω 0 :=
            hsub (by rw [mem_closedBox]; intro i; norm_num)
          dsimp only [Ω] at h1; rw [ite_eq_left rfl, mem_closedBox] at h1
          have hbad := (h1 0).2; norm_num at hbad
      rw [ite_eq_right hnot]
    rw [Finset.sum_eq_single j0 hrest (fun h ↦ absurd (mem_univ j0) h)]
    split_ifs
    · have hle := truncBasis_le_basis hk₀ Ω 1 0 (fun i ↦ (j0 i).val) x₀
      have hb00 : tensorBasisOn (dyadicKnot k₀ p m₀ 0) p (fun i ↦ (j0 i).val) x₀ = 1 / 2 := by
        rw [dyadicKnot_zero, tensorBasisOn_apply, Fin.prod_univ_one]
        have hb0_0 : basis (k₀ 0) 0 0 (1 / 4) = 0 := by
          rw [basis_zero_apply, h00, h01, ite_eq_right (by norm_num)]
        have hb0_1 : basis (k₀ 0) 0 1 (1 / 4) = 1 := by
          rw [basis_zero_apply, h01, h02, ite_eq_left (by norm_num)]
        dsimp [j0, x₀]; rw [basis_succ_apply, hb0_0, hb0_1, h00, h01, h02]
        norm_num
      exact hle.trans hb00.le
    · norm_num
  have hsum1 : (∑ j : TensorIndex p (dyadicLastIdx p m₀ 1),
      if IsTHBSelected Ω k₀ p m₀ 1 1 j then
        truncBasis Ω k₀ p m₀ 1 1 (fun i ↦ (j i).val) x₀ else 0) = 0 := by
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    split_ifs with hsel
    · rw [isTHBSelected_top_iff] at hsel
      have hx_not : x₀ ∉ closedSupport (dyadicKnot k₀ p m₀ 1) p (fun i ↦ (q i).val) := by
        intro hmem
        have hx_Ω1 : x₀ ∈ Ω 1 := hsel hmem
        dsimp only [Ω] at hx_Ω1; rw [ite_eq_right (by decide : 1 ≠ 0), mem_closedBox] at hx_Ω1
        have hbad := (hx_Ω1 0).1; norm_num [x₀] at hbad
      exact truncBasis_eq_zero_of_notMem_closedSupport hk₀ Ω 1 1 _ hx_not
    · rfl
  have hle_tot : (∑ ℓ : Fin 2, ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ.val),
      if IsTHBSelected Ω k₀ p m₀ 1 ℓ.val j then
        truncBasis Ω k₀ p m₀ 1 ℓ.val (fun i ↦ (j i).val) x₀ else 0) ≤ 1 / 2 := by
    rw [Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one]
    rw [hsum1, add_zero]; exact hsum0
  exact ⟨hnot_nest, hx₀_mem, hle_tot, by linarith⟩

end THBQuasiInterp

end BSpline
