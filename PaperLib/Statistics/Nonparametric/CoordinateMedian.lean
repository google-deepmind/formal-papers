module

public import PaperLib.Statistics.Nonparametric.SampleMedian
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Finite-Subset and Coordinatewise Euclidean Sample Medians

This module extends `ProbabilityTheory.centralSampleMedian` from `Fin K → ℝ` to arbitrary finite
subsets `s : Finset ι` of a universe-polymorphic index type `ι`
(`ProbabilityTheory.finsetSampleMedian`) and coordinatewise to `EuclideanSpace ℝ (Fin d)`
(`ProbabilityTheory.coordinateSampleMedian`), paired with `ProbabilityTheory.finsetEuclideanMean`.
Because `ProbabilityTheory.centralSampleMedian` is permutation-invariant, transporting along any
bijection `Fin s.card ≃ s` produces a canonical estimator independent of any ordering on `ι`,
enjoying majority tail-counting bounds and a `1 / 2` finite-sample breakdown threshold in `ℝ^d`.

## Main declarations

- `ProbabilityTheory.finsetSampleMedian`, `ProbabilityTheory.finsetSampleMedian_def`,
  `ProbabilityTheory.finsetSampleMedian_eq_centralSampleMedian`: central sample median over a
  finite subset `s : Finset ι` (`0` on `∅`), independent of the bijection `Fin s.card ≃ s`.
- `ProbabilityTheory.finsetSampleMedian_mono`, `ProbabilityTheory.finsetSampleMedian_affine`,
  `ProbabilityTheory.finsetSampleMedian_add_const`, `ProbabilityTheory.finsetSampleMedian_smul`,
  `ProbabilityTheory.finsetSampleMedian_neg`, `ProbabilityTheory.measurable_finsetSampleMedian`:
  monotonicity, positive affine equivariance, sign antisymmetry, and Borel measurability.
- `ProbabilityTheory.card_lt_of_lt_finsetSampleMedian`,
  `ProbabilityTheory.card_lt_of_finsetSampleMedian_lt`,
  `ProbabilityTheory.card_le_of_le_finsetSampleMedian`,
  `ProbabilityTheory.card_le_of_finsetSampleMedian_le`,
  `ProbabilityTheory.abs_finsetSampleMedian_sub_le_of_majority`: majority tail counting and scalar
  `1 / 2`-breakdown stability.
- `ProbabilityTheory.coordinateSampleMedian`, `ProbabilityTheory.finsetEuclideanMean`:
  coordinatewise sample median and arithmetic sample mean in `EuclideanSpace ℝ (Fin d)`.
- `ProbabilityTheory.norm_coordinateSampleMedian_sub_le_sqrt_mul`,
  `ProbabilityTheory.norm_coordinateSampleMedian_sub_lt_sqrt_mul`,
  `ProbabilityTheory.norm_coordinateSampleMedian_sub_le_of_forall`,
  `ProbabilityTheory.norm_coordinateSampleMedian_sub_le_of_majority`: Euclidean box-to-ball bounds
  and strict-majority outlier stability in `ℝ^d`.
- `ProbabilityTheory.exists_coordinateSampleMedian_majority_invariance`,
  `ProbabilityTheory.exists_coordinateSampleMedian_half_breakdown`: single-outlier invariance on
  `Fin 3` versus breakdown at exact half-sample contamination on `Fin 2`.

## References

* Momin Abbas, Ali Falahati, Hossein Goli, Mohammad Mohammadi Amiri, *Medix: Out-of-Distribution
  Detection from Unlabeled Wild Data via Robust Gradient Statistics*, arXiv:2510.06505 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

section FinsetSampleMedian

variable {ι : Type*}

/-- The central order-statistic sample median of `x : ι → ℝ` over a finite subset `s : Finset ι`,
equal to `0` when `s` is empty and to `ProbabilityTheory.centralSampleMedian` along any enumeration
`Fin s.card ≃ s` when `s` is nonempty. -/
noncomputable def finsetSampleMedian (s : Finset ι) (x : ι → ℝ) : ℝ :=
  if h : s.Nonempty then
    let _ : NeZero s.card := ⟨Finset.card_ne_zero.mpr h⟩
    centralSampleMedian (fun k : Fin s.card ↦ x (s.equivFin.symm k))
  else 0

/-- Unfolding lemma for `ProbabilityTheory.finsetSampleMedian`. -/
lemma finsetSampleMedian_def (s : Finset ι) (x : ι → ℝ) :
    finsetSampleMedian s x =
      if h : s.Nonempty then
        let _ : NeZero s.card := ⟨Finset.card_ne_zero.mpr h⟩
        centralSampleMedian (fun k : Fin s.card ↦ x (s.equivFin.symm k))
      else 0 := by
  rfl

@[simp, grind =]
lemma finsetSampleMedian_empty (x : ι → ℝ) : finsetSampleMedian (∅ : Finset ι) x = 0 := by
  simp [finsetSampleMedian_def]

/-- Bijection independence: for any nonempty `s : Finset ι` and equivalence `e : Fin s.card ≃ s`,
`finsetSampleMedian s x` coincides with `centralSampleMedian (fun k ↦ x (e k))`. -/
theorem finsetSampleMedian_eq_centralSampleMedian {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ)
    (e : Fin s.card ≃ s) :
    finsetSampleMedian s x =
      @centralSampleMedian s.card ⟨Finset.card_ne_zero.mpr hs⟩ (fun k ↦ x (e k)) := by
  simp only [finsetSampleMedian_def, hs, ↓reduceDIte]
  let _ : NeZero s.card := ⟨Finset.card_ne_zero.mpr hs⟩
  let σ : Equiv.Perm (Fin s.card) := e.trans s.equivFin
  have hcomp : (fun k : Fin s.card ↦ x (s.equivFin.symm k)) ∘ σ = fun k ↦ x (e k) := by
    ext k
    simp [σ]
  rw [← hcomp, centralSampleMedian_comp_perm]

@[simp, grind =]
lemma finsetSampleMedian_singleton (i : ι) (x : ι → ℝ) :
    finsetSampleMedian {i} x = x i := by
  have hs : ({i} : Finset ι).Nonempty := Finset.singleton_nonempty i
  rw [finsetSampleMedian_eq_centralSampleMedian hs x ({i} : Finset ι).equivFin.symm]
  have hcard : ({i} : Finset ι).card = 1 := Finset.card_singleton i
  let _ : NeZero ({i} : Finset ι).card := ⟨by omega⟩
  have hconst : (fun k : Fin ({i} : Finset ι).card ↦
      x (({i} : Finset ι).equivFin.symm k)) = fun _ ↦ x i := by
    ext k
    have hmem := (({i} : Finset ι).equivFin.symm k).property
    rw [Finset.mem_singleton] at hmem
    exact congrArg x hmem
  rw [hconst, centralSampleMedian_const]

/-- On a nonempty finite subset, `finsetSampleMedian` preserves constants. -/
theorem finsetSampleMedian_const {s : Finset ι} (hs : s.Nonempty) (c : ℝ) :
    finsetSampleMedian s (fun _ ↦ c) = c := by
  rw [finsetSampleMedian_eq_centralSampleMedian hs _ s.equivFin.symm]
  let _ : NeZero s.card := ⟨Finset.card_ne_zero.mpr hs⟩
  exact centralSampleMedian_const c

/-- `finsetSampleMedian s x` depends only on the values of `x` on `s`. -/
theorem finsetSampleMedian_congr {s : Finset ι} {x y : ι → ℝ} (h : ∀ i ∈ s, x i = y i) :
    finsetSampleMedian s x = finsetSampleMedian s y := by
  by_cases hs : s.Nonempty
  · rw [finsetSampleMedian_eq_centralSampleMedian hs x s.equivFin.symm,
      finsetSampleMedian_eq_centralSampleMedian hs y s.equivFin.symm]
    congr 1
    ext k
    exact h _ (s.equivFin.symm k).property
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, finsetSampleMedian_empty, finsetSampleMedian_empty]

private lemma centralSampleMedian_congr_fin {m n : ℕ} [NeZero m] [NeZero n] (hmn : m = n)
    (y : Fin n → ℝ) :
    centralSampleMedian (fun k : Fin m ↦ y (finCongr hmn k)) = centralSampleMedian y := by
  subst hmn
  rfl

/-- Invariance of `finsetSampleMedian` under injective reindexing `Finset.map`. -/
theorem finsetSampleMedian_map {ι' : Type*} (f : ι ↪ ι') (s : Finset ι) (x : ι' → ℝ) :
    finsetSampleMedian (s.map f) x = finsetSampleMedian s (x ∘ f) := by
  by_cases hs : s.Nonempty
  · have hmap : (s.map f).Nonempty := hs.map
    have hcard : (s.map f).card = s.card := Finset.card_map f
    let eSub : s ≃ s.map f :=
      { toFun := fun i ↦ ⟨f i.val, Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩⟩
        invFun := fun j ↦
          ⟨Classical.choose (Finset.mem_map.mp j.property),
            (Classical.choose_spec (Finset.mem_map.mp j.property)).1⟩
        left_inv := fun i ↦ by
          ext
          have hmem : f i.val ∈ s.map f := Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩
          exact f.injective (Classical.choose_spec (Finset.mem_map.mp hmem)).2
        right_inv := fun j ↦ by
          ext
          exact (Classical.choose_spec (Finset.mem_map.mp j.property)).2 }
    let eFin : Fin (s.map f).card ≃ s.map f :=
      (finCongr hcard).trans (s.equivFin.symm.trans eSub)
    rw [finsetSampleMedian_eq_centralSampleMedian hmap x eFin,
      finsetSampleMedian_eq_centralSampleMedian hs (x ∘ f) s.equivFin.symm]
    let _ : NeZero s.card := ⟨Finset.card_ne_zero.mpr hs⟩
    let _ : NeZero (s.map f).card := ⟨Finset.card_ne_zero.mpr hmap⟩
    exact centralSampleMedian_congr_fin hcard (fun k ↦ x (f (s.equivFin.symm k)))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.map_empty,
      finsetSampleMedian_empty, finsetSampleMedian_empty]

/-- Coordinatewise monotonicity of `finsetSampleMedian` on `s`. -/
theorem finsetSampleMedian_mono {s : Finset ι} {x y : ι → ℝ} (h : ∀ i ∈ s, x i ≤ y i) :
    finsetSampleMedian s x ≤ finsetSampleMedian s y := by
  by_cases hs : s.Nonempty
  · rw [finsetSampleMedian_eq_centralSampleMedian hs x s.equivFin.symm,
      finsetSampleMedian_eq_centralSampleMedian hs y s.equivFin.symm]
    let _ : NeZero s.card := ⟨Finset.card_ne_zero.mpr hs⟩
    exact centralSampleMedian_mono fun k ↦ h _ (s.equivFin.symm k).property
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, finsetSampleMedian_empty, finsetSampleMedian_empty]

/-- Positive affine equivariance of `finsetSampleMedian` on nonempty finite subsets. -/
theorem finsetSampleMedian_affine {s : Finset ι} (hs : s.Nonempty) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (x : ι → ℝ) :
    finsetSampleMedian s (fun i ↦ a * x i + b) = a * finsetSampleMedian s x + b := by
  rw [finsetSampleMedian_eq_centralSampleMedian hs _ s.equivFin.symm,
    finsetSampleMedian_eq_centralSampleMedian hs x s.equivFin.symm]
  let _ : NeZero s.card := ⟨Finset.card_ne_zero.mpr hs⟩
  exact centralSampleMedian_affine ha b _

/-- Translation equivariance of `finsetSampleMedian` on nonempty finite subsets. -/
theorem finsetSampleMedian_add_const {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) (b : ℝ) :
    finsetSampleMedian s (fun i ↦ x i + b) = finsetSampleMedian s x + b := by
  simpa using finsetSampleMedian_affine hs (zero_le_one (α := ℝ)) b x

/-- Positive homogeneity of `finsetSampleMedian` under nonnegative scaling. -/
theorem finsetSampleMedian_smul (s : Finset ι) {a : ℝ} (ha : 0 ≤ a) (x : ι → ℝ) :
    finsetSampleMedian s (fun i ↦ a * x i) = a * finsetSampleMedian s x := by
  by_cases hs : s.Nonempty
  · simpa using finsetSampleMedian_affine hs ha 0 x
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

/-- Sign antisymmetry of `finsetSampleMedian`. -/
theorem finsetSampleMedian_neg (s : Finset ι) (x : ι → ℝ) :
    finsetSampleMedian s (-x) = -finsetSampleMedian s x := by
  by_cases hs : s.Nonempty
  · rw [finsetSampleMedian_eq_centralSampleMedian hs (-x) s.equivFin.symm,
      finsetSampleMedian_eq_centralSampleMedian hs x s.equivFin.symm]
    let _ : NeZero s.card := ⟨Finset.card_ne_zero.mpr hs⟩
    exact centralSampleMedian_neg (fun k ↦ x (s.equivFin.symm k))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

/-- Uniform lower bound for `finsetSampleMedian` on a nonempty finite subset. -/
theorem le_finsetSampleMedian_of_forall_le {s : Finset ι} (hs : s.Nonempty) {c : ℝ} {x : ι → ℝ}
    (h : ∀ i ∈ s, c ≤ x i) : c ≤ finsetSampleMedian s x := by
  rw [← finsetSampleMedian_const hs c]
  exact finsetSampleMedian_mono h

/-- Uniform upper bound for `finsetSampleMedian` on a nonempty finite subset. -/
theorem finsetSampleMedian_le_of_forall_le {s : Finset ι} (hs : s.Nonempty) {c : ℝ} {x : ι → ℝ}
    (h : ∀ i ∈ s, x i ≤ c) : finsetSampleMedian s x ≤ c := by
  rw [← finsetSampleMedian_const hs c]
  exact finsetSampleMedian_mono h

/-- Uniform `L∞` deviation bound for `finsetSampleMedian` on a nonempty finite subset. -/
theorem abs_finsetSampleMedian_sub_le_of_forall {s : Finset ι} (hs : s.Nonempty) {μ r : ℝ}
    {x : ι → ℝ} (h : ∀ i ∈ s, |x i - μ| ≤ r) :
    |finsetSampleMedian s x - μ| ≤ r := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have hup : finsetSampleMedian s x ≤ μ + r :=
      finsetSampleMedian_le_of_forall_le hs fun i hi ↦ by linarith [(abs_sub_le_iff.mp (h i hi)).1]
    linarith
  · have hlo : μ - r ≤ finsetSampleMedian s x :=
      le_finsetSampleMedian_of_forall_le hs fun i hi ↦ by linarith [(abs_sub_le_iff.mp (h i hi)).2]
    linarith

/-- Borel measurability of `finsetSampleMedian s` on the product space `ι → ℝ`. -/
@[fun_prop]
theorem measurable_finsetSampleMedian (s : Finset ι) :
    Measurable (fun x : ι → ℝ ↦ finsetSampleMedian s x) := by
  by_cases hs : s.Nonempty
  · have h_eq : (fun x : ι → ℝ ↦ finsetSampleMedian s x) =
        fun x : ι → ℝ ↦
          @centralSampleMedian s.card ⟨Finset.card_ne_zero.mpr hs⟩
            (fun k ↦ x (s.equivFin.symm k)) := by
      ext x
      exact finsetSampleMedian_eq_centralSampleMedian hs x s.equivFin.symm
    rw [h_eq]
    let _ : NeZero s.card := ⟨Finset.card_ne_zero.mpr hs⟩
    exact measurable_centralSampleMedian.comp
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply ((s.equivFin.symm k : s) : ι))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

private lemma card_filter_equiv_fin {s : Finset ι} (e : Fin s.card ≃ s) (p : ℝ → Prop)
    [DecidablePred p] (x : ι → ℝ) :
    (Finset.univ.filter fun k : Fin s.card ↦ p (x (e k))).card =
      (s.filter fun i ↦ p (x i)).card := by
  classical
  refine Finset.card_bij (fun k _ ↦ (e k).val) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_filter.mpr ⟨(e k).property, hk⟩
  · intro k₁ _ k₂ _ hval
    exact e.injective (Subtype.ext hval)
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨his, hpi⟩
    refine ⟨e.symm ⟨i, his⟩, ?_, by simp⟩
    simp [hpi]

/-- Strict upper-tail majority counting: if `s` is nonempty and `a < finsetSampleMedian s x`, then
at least `(s.card + 1) / 2` elements `i ∈ s` satisfy `a < x i`. -/
theorem card_lt_of_lt_finsetSampleMedian {s : Finset ι} (hs : s.Nonempty) {a : ℝ} {x : ι → ℝ}
    (h : a < finsetSampleMedian s x) :
    (s.card + 1) / 2 ≤ (s.filter fun i ↦ a < x i).card := by
  let e := s.equivFin.symm
  rw [finsetSampleMedian_eq_centralSampleMedian hs x e] at h
  let _ : NeZero s.card := ⟨Finset.card_ne_zero.mpr hs⟩
  rw [centralSampleMedian_def] at h
  let y : Fin s.card → ℝ := fun k ↦ x (e k)
  let k₁ : Fin s.card := ⟨(s.card - 1) / 2, by have := NeZero.pos s.card; omega⟩
  let k₂ : Fin s.card := ⟨s.card / 2, by have := NeZero.pos s.card; omega⟩
  have hk₁₂ : k₁ ≤ k₂ := by
    change (s.card - 1) / 2 ≤ s.card / 2
    omega
  have hord : TauCeti.orderStatistic k₁ y ≤ TauCeti.orderStatistic k₂ y := by
    rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
    exact Tuple.monotone_sort y hk₁₂
  have ha_lt : a < TauCeti.orderStatistic k₂ y := by linarith
  have hle_cnt : (Finset.univ.filter fun k : Fin s.card ↦ y k ≤ a).card ≤ s.card / 2 := by
    by_contra hgt
    push Not at hgt
    have hle := (TauCeti.orderStatistic_le_iff k₂ y a).mpr hgt
    linarith
  have hcompl :
      (Finset.univ.filter fun k : Fin s.card ↦ y k ≤ a).card +
        (Finset.univ.filter fun k : Fin s.card ↦ a < y k).card = s.card := by
    have hnot : (Finset.univ.filter fun k : Fin s.card ↦ a < y k) =
        Finset.univ.filter fun k : Fin s.card ↦ ¬ y k ≤ a := by
      ext k
      simp [not_le]
    rw [hnot]
    simpa [Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin s.card)))
        (p := fun k : Fin s.card ↦ y k ≤ a)
  rw [← card_filter_equiv_fin e (fun t ↦ a < t) x]
  change (s.card + 1) / 2 ≤ (Finset.univ.filter fun k : Fin s.card ↦ a < y k).card
  omega

/-- Strict lower-tail majority counting: if `s` is nonempty and `finsetSampleMedian s x < a`, then
at least `(s.card + 1) / 2` elements `i ∈ s` satisfy `x i < a`. -/
theorem card_lt_of_finsetSampleMedian_lt {s : Finset ι} (hs : s.Nonempty) {a : ℝ} {x : ι → ℝ}
    (h : finsetSampleMedian s x < a) :
    (s.card + 1) / 2 ≤ (s.filter fun i ↦ x i < a).card := by
  have hneg : -a < finsetSampleMedian s (-x) := by
    rw [finsetSampleMedian_neg]
    linarith
  have hcnt := card_lt_of_lt_finsetSampleMedian hs hneg
  have hfilter : (s.filter fun i ↦ -a < (-x) i) = s.filter fun i ↦ x i < a := by
    ext i
    simp [Pi.neg_apply]
  rwa [hfilter] at hcnt

/-- Non-strict upper-tail majority counting: if `s` is nonempty and `a ≤ finsetSampleMedian s x`,
then at least `(s.card + 1) / 2` elements `i ∈ s` satisfy `a ≤ x i`. -/
theorem card_le_of_le_finsetSampleMedian {s : Finset ι} (hs : s.Nonempty) {a : ℝ} {x : ι → ℝ}
    (h : a ≤ finsetSampleMedian s x) :
    (s.card + 1) / 2 ≤ (s.filter fun i ↦ a ≤ x i).card := by
  let e := s.equivFin.symm
  rw [finsetSampleMedian_eq_centralSampleMedian hs x e] at h
  let _ : NeZero s.card := ⟨Finset.card_ne_zero.mpr hs⟩
  rw [centralSampleMedian_def] at h
  let y : Fin s.card → ℝ := fun k ↦ x (e k)
  let k₁ : Fin s.card := ⟨(s.card - 1) / 2, by have := NeZero.pos s.card; omega⟩
  let k₂ : Fin s.card := ⟨s.card / 2, by have := NeZero.pos s.card; omega⟩
  have hk₁₂ : k₁ ≤ k₂ := by
    change (s.card - 1) / 2 ≤ s.card / 2
    omega
  have hord : TauCeti.orderStatistic k₁ y ≤ TauCeti.orderStatistic k₂ y := by
    rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
    exact Tuple.monotone_sort y hk₁₂
  have ha_le : a ≤ TauCeti.orderStatistic k₂ y := by linarith
  have hlt_cnt : (Finset.univ.filter fun k : Fin s.card ↦ y k < a).card ≤ s.card / 2 := by
    by_contra hgt
    push Not at hgt
    have hlt := (TauCeti.orderStatistic_lt_iff k₂ y a).mpr hgt
    linarith
  have hcompl :
      (Finset.univ.filter fun k : Fin s.card ↦ y k < a).card +
        (Finset.univ.filter fun k : Fin s.card ↦ a ≤ y k).card = s.card := by
    have hnot : (Finset.univ.filter fun k : Fin s.card ↦ a ≤ y k) =
        Finset.univ.filter fun k : Fin s.card ↦ ¬ y k < a := by
      ext k
      simp [not_lt]
    rw [hnot]
    simpa [Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin s.card)))
        (p := fun k : Fin s.card ↦ y k < a)
  rw [← card_filter_equiv_fin e (fun t ↦ a ≤ t) x]
  change (s.card + 1) / 2 ≤ (Finset.univ.filter fun k : Fin s.card ↦ a ≤ y k).card
  omega

/-- Non-strict lower-tail majority counting: if `s` is nonempty and `finsetSampleMedian s x ≤ a`,
then at least `(s.card + 1) / 2` elements `i ∈ s` satisfy `x i ≤ a`. -/
theorem card_le_of_finsetSampleMedian_le {s : Finset ι} (hs : s.Nonempty) {a : ℝ} {x : ι → ℝ}
    (h : finsetSampleMedian s x ≤ a) :
    (s.card + 1) / 2 ≤ (s.filter fun i ↦ x i ≤ a).card := by
  have hneg : -a ≤ finsetSampleMedian s (-x) := by
    rw [finsetSampleMedian_neg]
    linarith
  have hcnt := card_le_of_le_finsetSampleMedian hs hneg
  have hfilter : (s.filter fun i ↦ -a ≤ (-x) i) = s.filter fun i ↦ x i ≤ a := by
    ext i
    simp [Pi.neg_apply]
  rwa [hfilter] at hcnt

/-- Scalar `1 / 2`-breakdown stability: if strictly more than `s.card / 2` (in `ℝ`) elements of `s`
lie within `r` of `y₀`, then `|finsetSampleMedian s x - y₀| ≤ r`. -/
theorem abs_finsetSampleMedian_sub_le_of_majority {s : Finset ι} {y₀ r : ℝ} {x : ι → ℝ}
    (hmaj : (s.card : ℝ) / 2 < ((s.filter fun i ↦ |x i - y₀| ≤ r).card : ℝ)) :
    |finsetSampleMedian s x - y₀| ≤ r := by
  have hpos_card : 0 < (s.filter fun i ↦ |x i - y₀| ≤ r).card := by
    have hnn : (0 : ℝ) ≤ (s.card : ℝ) / 2 := by positivity
    exact_mod_cast lt_of_le_of_lt hnn hmaj
  have hs : s.Nonempty := (Finset.card_pos.mp hpos_card).mono (Finset.filter_subset _ s)
  by_contra hgt
  push Not at hgt
  have hbad : (s.card + 1) / 2 ≤ (s.filter fun i ↦ r < |x i - y₀|).card := by
    rcases lt_abs.mp hgt with hhi | hlo
    · refine (card_lt_of_lt_finsetSampleMedian hs (a := y₀ + r) (by linarith)).trans
        (Finset.card_le_card fun i hi ↦ ?_)
      simp only [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, lt_of_lt_of_le (by linarith) (le_abs_self (x i - y₀))⟩
    · refine (card_lt_of_finsetSampleMedian_lt hs (a := y₀ - r) (by linarith)).trans
        (Finset.card_le_card fun i hi ↦ ?_)
      simp only [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, lt_of_lt_of_le (by linarith) (neg_le_abs (x i - y₀))⟩
  have hpart :
      (s.filter fun i ↦ |x i - y₀| ≤ r).card +
        (s.filter fun i ↦ r < |x i - y₀|).card = s.card := by
    have hnot : (s.filter fun i ↦ r < |x i - y₀|) = s.filter fun i ↦ ¬ |x i - y₀| ≤ r := by
      ext i
      simp [not_le]
    rw [hnot]
    exact Finset.card_filter_add_card_filter_not (s := s) (p := fun i ↦ |x i - y₀| ≤ r)
  have hgood_le : (s.filter fun i ↦ |x i - y₀| ≤ r).card ≤ s.card / 2 := by omega
  have hgood_real : ((s.filter fun i ↦ |x i - y₀| ≤ r).card : ℝ) ≤ (s.card : ℝ) / 2 := by
    have hmul : 2 * (s.filter fun i ↦ |x i - y₀| ≤ r).card ≤ s.card := by omega
    have hmul_r : (2 : ℝ) * ((s.filter fun i ↦ |x i - y₀| ≤ r).card : ℝ) ≤ (s.card : ℝ) := by
      exact_mod_cast hmul
    linarith
  linarith

end FinsetSampleMedian

section CoordinateMedianAndMean

variable {ι : Type*} {d : ℕ}

/-- The coordinatewise Euclidean sample median (element-wise median) of `x : ι → EuclideanSpace ℝ
(Fin d)` over a finite subset `s : Finset ι`. -/
noncomputable def coordinateSampleMedian (s : Finset ι) (x : ι → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ finsetSampleMedian s (fun i ↦ (x i).ofLp j)

/-- Unfolding lemma for `ProbabilityTheory.coordinateSampleMedian`. -/
lemma coordinateSampleMedian_def (s : Finset ι) (x : ι → EuclideanSpace ℝ (Fin d)) :
    coordinateSampleMedian s x =
      WithLp.toLp 2 (fun j : Fin d ↦ finsetSampleMedian s (fun i ↦ (x i).ofLp j)) := by
  rfl

@[simp, grind =]
lemma coordinateSampleMedian_ofLp (s : Finset ι) (x : ι → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (coordinateSampleMedian s x).ofLp j = finsetSampleMedian s (fun i ↦ (x i).ofLp j) := by
  rfl

@[simp, grind =]
lemma coordinateSampleMedian_empty (x : ι → EuclideanSpace ℝ (Fin d)) :
    coordinateSampleMedian (∅ : Finset ι) x = 0 := by
  ext j
  simp [coordinateSampleMedian_ofLp]

@[simp, grind =]
lemma coordinateSampleMedian_singleton (i : ι) (x : ι → EuclideanSpace ℝ (Fin d)) :
    coordinateSampleMedian {i} x = x i := by
  ext j
  simp [coordinateSampleMedian_ofLp]

/-- On a nonempty finite subset, `coordinateSampleMedian` preserves constant vectors. -/
theorem coordinateSampleMedian_const {s : Finset ι} (hs : s.Nonempty)
    (c : EuclideanSpace ℝ (Fin d)) :
    coordinateSampleMedian s (fun _ ↦ c) = c := by
  ext j
  simp [coordinateSampleMedian_ofLp, finsetSampleMedian_const hs]

/-- `coordinateSampleMedian s x` depends only on the vectors `x i` for `i ∈ s`. -/
theorem coordinateSampleMedian_congr {s : Finset ι} {x y : ι → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i ∈ s, x i = y i) :
    coordinateSampleMedian s x = coordinateSampleMedian s y := by
  ext j
  simp only [coordinateSampleMedian_ofLp]
  exact finsetSampleMedian_congr fun i hi ↦ congrArg (fun v ↦ v.ofLp j) (h i hi)

/-- Translation equivariance of `coordinateSampleMedian` on nonempty finite subsets. -/
theorem coordinateSampleMedian_add_const {s : Finset ι} (hs : s.Nonempty)
    (x : ι → EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin d)) :
    coordinateSampleMedian s (fun i ↦ x i + b) = coordinateSampleMedian s x + b := by
  ext j
  simp [coordinateSampleMedian_ofLp, finsetSampleMedian_add_const hs]

/-- Positive homogeneity of `coordinateSampleMedian` under nonnegative scalar multiplication. -/
theorem coordinateSampleMedian_smul (s : Finset ι) {a : ℝ} (ha : 0 ≤ a)
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    coordinateSampleMedian s (fun i ↦ a • x i) = a • coordinateSampleMedian s x := by
  ext j
  simp [coordinateSampleMedian_ofLp, finsetSampleMedian_smul s ha]

/-- Sign antisymmetry of `coordinateSampleMedian`. -/
theorem coordinateSampleMedian_neg (s : Finset ι) (x : ι → EuclideanSpace ℝ (Fin d)) :
    coordinateSampleMedian s (-x) = -coordinateSampleMedian s x := by
  ext j
  change finsetSampleMedian s (-(fun i ↦ (x i).ofLp j)) =
    -finsetSampleMedian s (fun i ↦ (x i).ofLp j)
  exact finsetSampleMedian_neg s _

/-- Borel measurability of `coordinateSampleMedian s` on `ι → EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem measurable_coordinateSampleMedian (s : Finset ι) :
    Measurable (fun x : ι → EuclideanSpace ℝ (Fin d) ↦ coordinateSampleMedian s x) := by
  have hfun : (fun x : ι → EuclideanSpace ℝ (Fin d) ↦ coordinateSampleMedian s x) =
      fun x ↦ WithLp.toLp 2 (fun j : Fin d ↦ finsetSampleMedian s (fun i ↦ (x i).ofLp j)) := by
    ext x j
    rfl
  rw [hfun]
  refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun j ↦ ?_)
  have hproj : Measurable (fun (x : ι → EuclideanSpace ℝ (Fin d)) (i : ι) ↦ (x i).ofLp j) :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply j).comp
        ((WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp (measurable_pi_apply i))
  exact (measurable_finsetSampleMedian s).comp hproj

/-- Non-strict `L∞`-to-`L2` bound for `coordinateSampleMedian`: if every coordinate median lies
within `r ≥ 0` of `μ_j`, then `‖coordinateSampleMedian s x - μ‖ ≤ r * √d`. -/
theorem norm_coordinateSampleMedian_sub_le_sqrt_mul {s : Finset ι} {r : ℝ} (hr : 0 ≤ r)
    {x : ι → EuclideanSpace ℝ (Fin d)} {μ : EuclideanSpace ℝ (Fin d)}
    (hcoord : ∀ j : Fin d, |finsetSampleMedian s (fun i ↦ (x i).ofLp j) - μ.ofLp j| ≤ r) :
    ‖coordinateSampleMedian s x - μ‖ ≤ r * √(d : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin d, ‖(coordinateSampleMedian s x - μ).ofLp j‖ ^ 2 ≤ (d : ℝ) * r ^ 2 := by
    calc
      ∑ j : Fin d, ‖(coordinateSampleMedian s x - μ).ofLp j‖ ^ 2
          ≤ ∑ _j : Fin d, r ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [Real.norm_eq_abs]
            exact sq_le_sq.mpr (by simpa [abs_of_nonneg hr] using hcoord j)
      _ = (d : ℝ) * r ^ 2 := by simp
  calc
    √(∑ j : Fin d, ‖(coordinateSampleMedian s x - μ).ofLp j‖ ^ 2)
        ≤ √((d : ℝ) * r ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √(d : ℝ) * √(r ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) (r ^ 2)
    _ = r * √(d : ℝ) := by rw [Real.sqrt_sq hr, mul_comm]

/-- Strict `L∞`-to-`L2` bound for `coordinateSampleMedian`: for `0 < d` and `0 < r`, if every
coordinate median lies strictly within `r` of `μ_j`, then `‖coordinateSampleMedian s x - μ‖ <
r * √d`. -/
theorem norm_coordinateSampleMedian_sub_lt_sqrt_mul (hd : 0 < d) {s : Finset ι} {r : ℝ}
    (hr : 0 < r) {x : ι → EuclideanSpace ℝ (Fin d)} {μ : EuclideanSpace ℝ (Fin d)}
    (hcoord : ∀ j : Fin d, |finsetSampleMedian s (fun i ↦ (x i).ofLp j) - μ.ofLp j| < r) :
    ‖coordinateSampleMedian s x - μ‖ < r * √(d : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  have hsum : ∑ j : Fin d, ‖(coordinateSampleMedian s x - μ).ofLp j‖ ^ 2 < (d : ℝ) * r ^ 2 := by
    calc
      ∑ j : Fin d, ‖(coordinateSampleMedian s x - μ).ofLp j‖ ^ 2
          < ∑ _j : Fin d, r ^ 2 := by
            refine Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ ?_
            rw [Real.norm_eq_abs]
            exact sq_lt_sq.mpr (by simpa [abs_of_pos hr] using hcoord j)
      _ = (d : ℝ) * r ^ 2 := by simp
  have hnonneg : 0 ≤ ∑ j : Fin d, ‖(coordinateSampleMedian s x - μ).ofLp j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  calc
    √(∑ j : Fin d, ‖(coordinateSampleMedian s x - μ).ofLp j‖ ^ 2)
        < √((d : ℝ) * r ^ 2) := Real.sqrt_lt_sqrt hnonneg hsum
    _ = √(d : ℝ) * √(r ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) (r ^ 2)
    _ = r * √(d : ℝ) := by rw [Real.sqrt_sq hr.le, mul_comm]

/-- Uniform sample-box Euclidean bound: on a nonempty subset `s`, if every sample vector `x i`
(`i ∈ s`) has all coordinates within `r ≥ 0` of `μ`, then `‖coordinateSampleMedian s x - μ‖ ≤
r * √d`. -/
theorem norm_coordinateSampleMedian_sub_le_of_forall {s : Finset ι} (hs : s.Nonempty) {r : ℝ}
    (hr : 0 ≤ r) {x : ι → EuclideanSpace ℝ (Fin d)} {μ : EuclideanSpace ℝ (Fin d)}
    (h : ∀ i ∈ s, ∀ j : Fin d, |(x i).ofLp j - μ.ofLp j| ≤ r) :
    ‖coordinateSampleMedian s x - μ‖ ≤ r * √(d : ℝ) :=
  norm_coordinateSampleMedian_sub_le_sqrt_mul hr fun j ↦
    abs_finsetSampleMedian_sub_le_of_forall hs fun i hi ↦ h i hi j

/-- Majority `1 / 2`-breakdown Euclidean bound: if strictly more than `s.card / 2` vectors in `s`
lie in the `L∞`-ball of radius `r ≥ 0` around `μ`, then `‖coordinateSampleMedian s x - μ‖ ≤
r * √d`. -/
theorem norm_coordinateSampleMedian_sub_le_of_majority {s : Finset ι} {r : ℝ} (hr : 0 ≤ r)
    {x : ι → EuclideanSpace ℝ (Fin d)} {μ : EuclideanSpace ℝ (Fin d)}
    (hmaj : (s.card : ℝ) / 2 <
      ((s.filter fun i ↦ ∀ j : Fin d, |(x i).ofLp j - μ.ofLp j| ≤ r).card : ℝ)) :
    ‖coordinateSampleMedian s x - μ‖ ≤ r * √(d : ℝ) := by
  refine norm_coordinateSampleMedian_sub_le_sqrt_mul hr fun j ↦ ?_
  refine abs_finsetSampleMedian_sub_le_of_majority (lt_of_lt_of_le hmaj ?_)
  exact_mod_cast Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2 j⟩

/-- The arithmetic Euclidean sample mean of `x : ι → EuclideanSpace ℝ (Fin d)` over `s : Finset ι`
(`0` when `s = ∅`). -/
noncomputable def finsetEuclideanMean (s : Finset ι) (x : ι → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (s.card : ℝ)⁻¹ • ∑ i ∈ s, x i

/-- Unfolding lemma for `ProbabilityTheory.finsetEuclideanMean`. -/
lemma finsetEuclideanMean_def (s : Finset ι) (x : ι → EuclideanSpace ℝ (Fin d)) :
    finsetEuclideanMean s x = (s.card : ℝ)⁻¹ • ∑ i ∈ s, x i := by
  rfl

/-- Vector-sum form of `ProbabilityTheory.finsetEuclideanMean`. -/
theorem finsetEuclideanMean_eq_smul_sum (s : Finset ι) (x : ι → EuclideanSpace ℝ (Fin d)) :
    finsetEuclideanMean s x = (s.card : ℝ)⁻¹ • ∑ i ∈ s, x i := by
  rfl

@[simp, grind =]
lemma finsetEuclideanMean_ofLp (s : Finset ι) (x : ι → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (finsetEuclideanMean s x).ofLp j = finsetSampleMean s (fun i ↦ (x i).ofLp j) := by
  simp [finsetEuclideanMean_def, div_eq_inv_mul]

@[simp, grind =]
lemma finsetEuclideanMean_empty (x : ι → EuclideanSpace ℝ (Fin d)) :
    finsetEuclideanMean (∅ : Finset ι) x = 0 := by
  simp [finsetEuclideanMean_def]

@[simp, grind =]
lemma finsetEuclideanMean_singleton (i : ι) (x : ι → EuclideanSpace ℝ (Fin d)) :
    finsetEuclideanMean {i} x = x i := by
  simp [finsetEuclideanMean_def]

/-- On a nonempty finite subset, `finsetEuclideanMean` preserves constant vectors. -/
theorem finsetEuclideanMean_const {s : Finset ι} (hs : s.Nonempty)
    (c : EuclideanSpace ℝ (Fin d)) :
    finsetEuclideanMean s (fun _ ↦ c) = c := by
  ext j
  rw [finsetEuclideanMean_ofLp, finsetSampleMean_const hs]

end CoordinateMedianAndMean

section SharpnessAndWitnesses

/-- Single-outlier invariance versus unbounded mean sensitivity on `Fin 3` in `ℝ^2`: for every
`M > 0`, contaminating one of three vectors leaves `coordinateSampleMedian` equal to `0` while
pushing `finsetEuclideanMean` strictly beyond Euclidean norm `M`. -/
theorem exists_coordinateSampleMedian_majority_invariance {M : ℝ} (hM : 0 < M) :
    ∃ v : Fin 3 → EuclideanSpace ℝ (Fin 2),
      coordinateSampleMedian Finset.univ v = 0 ∧
        M < ‖finsetEuclideanMean Finset.univ v‖ := by
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if i = 2 then WithLp.toLp 2 ![3 * (M + 1), 0] else 0
  refine ⟨v, ?_, ?_⟩
  · have hmaj : ((Finset.univ : Finset (Fin 3)).card : ℝ) / 2 <
        (((Finset.univ : Finset (Fin 3)).filter fun i : Fin 3 ↦
          ∀ j : Fin 2, |(v i).ofLp j - (0 : EuclideanSpace ℝ (Fin 2)).ofLp j| ≤ 0).card : ℝ) := by
      have hsub : ({0, 1} : Finset (Fin 3)) ⊆
          (Finset.univ : Finset (Fin 3)).filter (fun i : Fin 3 ↦
            ∀ j : Fin 2, |(v i).ofLp j - (0 : EuclideanSpace ℝ (Fin 2)).ofLp j| ≤ 0) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j ↦ ?_⟩
        rcases hi with rfl | rfl <;> simp [v]
      have hcard2 : 2 ≤ ((Finset.univ : Finset (Fin 3)).filter (fun i : Fin 3 ↦
          ∀ j : Fin 2, |(v i).ofLp j - (0 : EuclideanSpace ℝ (Fin 2)).ofLp j| ≤ 0)).card :=
        le_trans (by decide) (Finset.card_le_card hsub)
      have hcard_r : (2 : ℝ) ≤ (((Finset.univ : Finset (Fin 3)).filter (fun i : Fin 3 ↦
          ∀ j : Fin 2, |(v i).ofLp j - (0 : EuclideanSpace ℝ (Fin 2)).ofLp j| ≤ 0)).card : ℝ) := by
        exact_mod_cast hcard2
      simp only [Finset.card_univ, Fintype.card_fin]
      linarith
    have hnorm := norm_coordinateSampleMedian_sub_le_of_majority (le_refl 0) hmaj
    rw [zero_mul, sub_zero, norm_le_zero_iff] at hnorm
    exact hnorm
  · have hv0 : (v 0).ofLp 0 = 0 := by simp [v]
    have hv1 : (v 1).ofLp 0 = 0 := by simp [v]
    have hv2 : (v 2).ofLp 0 = 3 * (M + 1) := by simp [v]
    have hmean0 : (finsetEuclideanMean Finset.univ v).ofLp 0 = M + 1 := by
      rw [finsetEuclideanMean_ofLp, finsetSampleMean_apply, Fin.sum_univ_three, hv0, hv1, hv2]
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
      ring
    have hle : ‖(finsetEuclideanMean Finset.univ v).ofLp 0‖ ≤
        ‖finsetEuclideanMean Finset.univ v‖ :=
      PiLp.norm_apply_le (finsetEuclideanMean Finset.univ v) (0 : Fin 2)
    rw [hmean0, Real.norm_eq_abs, abs_of_pos (by linarith)] at hle
    linarith

/-- Breakdown at exact `1 / 2` contamination on `Fin 2` in `ℝ^2`: when exactly `1 = 2 / 2` point
lies within `r = 1` of `0`, `‖coordinateSampleMedian Finset.univ v‖ = 2 * √2 > 1 * √2`, showing
that strict inequality in `norm_coordinateSampleMedian_sub_le_of_majority` is sharp. -/
theorem exists_coordinateSampleMedian_half_breakdown :
    ∃ v : Fin 2 → EuclideanSpace ℝ (Fin 2),
      (((Finset.univ : Finset (Fin 2)).filter fun i : Fin 2 ↦
        ∀ j : Fin 2, |(v i).ofLp j| ≤ 1).card : ℝ) =
        ((Finset.univ : Finset (Fin 2)).card : ℝ) / 2 ∧
      1 * √(2 : ℝ) < ‖coordinateSampleMedian Finset.univ v‖ := by
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![0, WithLp.toLp 2 ![4, 4]]
  refine ⟨v, ?_, ?_⟩
  · have hflt : ((Finset.univ : Finset (Fin 2)).filter fun i : Fin 2 ↦
        ∀ j : Fin 2, |(v i).ofLp j| ≤ 1) = {0} := by
      ext i
      fin_cases i
      · simp [v]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hall
          exfalso
          have h0 := hall 0
          norm_num [v] at h0
        · intro h10
          exact absurd (congrArg Fin.val h10) (by decide)
    rw [hflt]
    norm_num
  · have hcoord : ∀ j : Fin 2, (coordinateSampleMedian Finset.univ v).ofLp j = 2 := by
      intro j
      rw [coordinateSampleMedian_ofLp]
      have hs : (Finset.univ : Finset (Fin 2)).Nonempty := Finset.univ_nonempty
      have hcard : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
      let eUniv : Fin 2 ≃ (Finset.univ : Finset (Fin 2)) :=
        { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
          invFun := Subtype.val
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let e : Fin (Finset.univ : Finset (Fin 2)).card ≃ (Finset.univ : Finset (Fin 2)) :=
        (finCongr hcard).trans eUniv
      rw [finsetSampleMedian_eq_centralSampleMedian hs _ e]
      let _ : NeZero (Finset.univ : Finset (Fin 2)).card := ⟨by omega⟩
      have hcongr := centralSampleMedian_congr_fin hcard (![0, 4] : Fin 2 → ℝ)
      have heq : (fun k : Fin (Finset.univ : Finset (Fin 2)).card ↦ (v (e k)).ofLp j) =
          fun k ↦ (![0, 4] : Fin 2 → ℝ) (finCongr hcard k) := by
        ext k
        fin_cases k <;> fin_cases j <;> rfl
      rw [heq, hcongr, centralSampleMedian_fin_two]
      norm_num
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hcoord 0, hcoord 1]
    have hsum : ‖(2 : ℝ)‖ ^ 2 + ‖(2 : ℝ)‖ ^ 2 = (2 : ℝ) ^ 2 * 2 := by norm_num
    rw [hsum, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hsqrt2 : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    linarith

end SharpnessAndWitnesses

end ProbabilityTheory
