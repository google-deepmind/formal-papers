module

public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Right-Continuous Stable Subordinator Path Process

This module constructs the canonical right-continuous one-sided $(\alpha / 2)$-stable subordinator
process for $\alpha \in (0, 2)$ on the rational path space $\mathbb{Q} \to \mathbb{R}$ via
Kolmogorov's projective extension theorem and dyadic right-regularization.

## Main declarations

* `ProbabilityTheory.stableSubProjectiveFamily`: finite-dimensional marginals of the
  $(\alpha / 2)$-stable subordinator on finite subsets of $\mathbb{Q}$, proved projective via
  characteristic functions (`isProjectiveMeasureFamily_stableSub`).
* `ProbabilityTheory.stableSubPathLaw`: Kolmogorov projective limit probability measure on
  $\mathbb{Q} \to \mathbb{R}$.
* `ProbabilityTheory.goodSubPathSet`: measurable full-measure set of monotone rational paths
  vanishing at $0$.
* `ProbabilityTheory.dyadicAbove`: strictly upper dyadic rational approximation $t_n \downarrow t$.
* `ProbabilityTheory.subordinatorEval`: right-continuous, everywhere monotone
  $\mathbb{R}_{\ge 0}$-valued subordinator evaluation on $\mathbb{R}_{\ge 0}$, with exact
  independent stationary increment law (`map_subIncVec_stableSubPathLaw`).
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace ProbabilityTheory

section StableSubordinatorPath

/-- Unconditional probability-measure wrapper around `stableSubMeasure`, returning `Measure.dirac 0`
outside `0 < α < 2` so finite-product and characteristic-function instances synthesize directly. -/
noncomputable def stableSubLaw (α t : ℝ) : Measure ℝ :=
  if 0 < α ∧ α < 2 then stableSubMeasure α t else Measure.dirac 0

lemma stableSubLaw_def (α t : ℝ) :
    stableSubLaw α t = if 0 < α ∧ α < 2 then stableSubMeasure α t else Measure.dirac 0 := rfl

instance instIsProbabilityMeasureStableSubLaw (α t : ℝ) :
    IsProbabilityMeasure (stableSubLaw α t) := by
  unfold stableSubLaw
  split_ifs with h
  · exact isProbabilityMeasure_stableSubMeasure h.1 h.2 t
  · exact Measure.dirac.isProbabilityMeasure

lemma stableSubLaw_of_mem {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (t : ℝ) :
    stableSubLaw α t = stableSubMeasure α t := by
  simp [stableSubLaw, hα0, hα2]

/-- The `k`-th sorted rational time in a finite subset `I : Finset ℚ`. -/
noncomputable def subGridTime (I : Finset ℚ) (k : Fin I.card) : ℚ :=
  (I.orderIsoOfFin rfl k).val

/-- Nonnegative real time `max (subGridTime I k) 0` at index `k` of `I : Finset ℚ`. -/
noncomputable def subGridVal (I : Finset ℚ) (k : Fin I.card) : ℝ :=
  max (subGridTime I k : ℝ) 0

/-- Previous nonnegative real grid time before index `k` (or `0` when `k = 0`). -/
noncomputable def subGridPrev (I : Finset ℚ) (k : Fin I.card) : ℝ :=
  if hk : 0 < k.val then subGridVal I ⟨k.val - 1, by omega⟩ else 0

/-- Nonnegative increment length between consecutive grid times of `I : Finset ℚ`. -/
noncomputable def subGridStep (I : Finset ℚ) (k : Fin I.card) : ℝ :=
  subGridVal I k - subGridPrev I k

lemma subGridTime_def (I : Finset ℚ) (k : Fin I.card) :
    subGridTime I k = (I.orderIsoOfFin rfl k).val := rfl

lemma subGridVal_def (I : Finset ℚ) (k : Fin I.card) :
    subGridVal I k = max (subGridTime I k : ℝ) 0 := rfl

lemma subGridPrev_def (I : Finset ℚ) (k : Fin I.card) :
    subGridPrev I k = if hk : 0 < k.val then subGridVal I ⟨k.val - 1, by omega⟩ else 0 := rfl

lemma subGridStep_def (I : Finset ℚ) (k : Fin I.card) :
    subGridStep I k = subGridVal I k - subGridPrev I k := rfl

private lemma subGridTime_strictMono (I : Finset ℚ) : StrictMono (subGridTime I) :=
  fun _ _ h ↦ (I.orderIsoOfFin rfl).strictMono h

private lemma subGridVal_nonneg (I : Finset ℚ) (k : Fin I.card) : 0 ≤ subGridVal I k :=
  le_max_right _ _

private lemma subGridVal_mono (I : Finset ℚ) : Monotone (subGridVal I) :=
  fun _ _ h ↦ max_le_max_right 0 (Rat.cast_le.mpr ((subGridTime_strictMono I).monotone h))

private lemma subGridPrev_nonneg (I : Finset ℚ) (k : Fin I.card) : 0 ≤ subGridPrev I k := by
  unfold subGridPrev
  split_ifs
  · exact subGridVal_nonneg I _
  · exact le_rfl

private lemma subGridPrev_le_val (I : Finset ℚ) (k : Fin I.card) :
    subGridPrev I k ≤ subGridVal I k := by
  unfold subGridPrev
  split_ifs with hk
  · exact subGridVal_mono I (Fin.mk_le_mk.mpr (Nat.sub_le _ _))
  · exact subGridVal_nonneg I k

private lemma subGridStep_nonneg (I : Finset ℚ) (k : Fin I.card) : 0 ≤ subGridStep I k :=
  sub_nonneg.mpr (subGridPrev_le_val I k)

private lemma subGridVal_le_prev_of_lt (I : Finset ℚ) {k₁ k₂ : Fin I.card} (h : k₁ < k₂) :
    subGridVal I k₁ ≤ subGridPrev I k₂ := by
  have hk₂ : 0 < k₂.val := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  simp only [subGridPrev, hk₂, ↓reduceDIte]
  exact subGridVal_mono I (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt h))

private lemma pairwiseDisjoint_subGridIoc (I : Finset ℚ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin I.card))
      (fun k ↦ Ioc (subGridPrev I k) (subGridVal I k)) := by
  intro k₁ _ k₂ _ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt_of_ge (hx₁.2.trans (subGridVal_le_prev_of_lt I hlt)) hx₂.1
  · exact not_lt_of_ge (hx₂.2.trans (subGridVal_le_prev_of_lt I hgt)) hx₁.1

private lemma biUnion_subGridIoc {I : Finset ℚ} (hI : 0 < I.card) :
    (⋃ k : Fin I.card, Ioc (subGridPrev I k) (subGridVal I k)) =
      Ioc (0 : ℝ) (subGridVal I ⟨I.card - 1, by omega⟩) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ioc]
  constructor
  · rintro ⟨k, hlo, hhi⟩
    exact ⟨lt_of_le_of_lt (subGridPrev_nonneg I k) hlo,
      hhi.trans (subGridVal_mono I (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt k.isLt)))⟩
  · rintro ⟨hx0, hxhi⟩
    let S : Finset (Fin I.card) := Finset.univ.filter fun k ↦ x ≤ subGridVal I k
    have hSne : S.Nonempty := ⟨⟨I.card - 1, by omega⟩, by simp [S, hxhi]⟩
    let k₀ : Fin I.card := S.min' hSne
    have hk₀_le : x ≤ subGridVal I k₀ := (Finset.mem_filter.mp (S.min'_mem hSne)).2
    refine ⟨k₀, ?_, hk₀_le⟩
    unfold subGridPrev
    split_ifs with hk₀
    · by_contra hle
      have hmem : (⟨k₀.val - 1, by omega⟩ : Fin I.card) ∈ S := by
        simp [S, not_lt.mp hle]
      have hmin := Finset.min'_le S _ hmem
      have : k₀.val ≤ k₀.val - 1 := hmin
      omega
    · exact hx0

private lemma mem_subGridIoc_le_iff {I : Finset ℚ} {k : Fin I.card} {x : ℝ}
    (hx : x ∈ Ioc (subGridPrev I k) (subGridVal I k)) (i : I) :
    x ≤ (i.val : ℝ) ↔ subGridTime I k ≤ i.val := by
  have hxpos : 0 < x := lt_of_le_of_lt (subGridPrev_nonneg I k) hx.1
  have hval_pos : 0 < subGridVal I k := lt_of_lt_of_le hxpos hx.2
  have hval_eq : subGridVal I k = (subGridTime I k : ℝ) := by
    unfold subGridVal at hval_pos ⊢
    rcases max_choice (subGridTime I k : ℝ) 0 with h | h
    · exact h
    · linarith
  constructor
  · intro hxi
    by_contra hlt
    push Not at hlt
    let j : Fin I.card := (I.orderIsoOfFin rfl).symm i
    have hj_eq : subGridTime I j = i.val := by
      simp [subGridTime, j]
    have hjk : j < k := (subGridTime_strictMono I).lt_iff_lt.mp (by rw [hj_eq]; exact hlt)
    have hle : (i.val : ℝ) ≤ subGridPrev I k := by
      calc (i.val : ℝ) = (subGridTime I j : ℝ) := by rw [hj_eq]
        _ ≤ subGridVal I j := le_max_left _ _
        _ ≤ subGridPrev I k := subGridVal_le_prev_of_lt I hjk
    linarith [hx.1]
  · intro hki
    exact hx.2.trans (hval_eq.le.trans (Rat.cast_le.mpr hki))

/-- Continuous linear map taking consecutive increment samples on `Fin I.card` to cumulative
coordinate values on `I : Finset ℚ`. -/
noncomputable def subCumSum (I : Finset ℚ) : (Fin I.card → ℝ) →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi fun i : I ↦
    ∑ k ∈ Finset.univ.filter (fun k : Fin I.card ↦ subGridTime I k ≤ i.val),
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin I.card ↦ ℝ) k

@[simp]
lemma subCumSum_apply (I : Finset ℚ) (v : Fin I.card → ℝ) (i : I) :
    subCumSum I v i =
      ∑ k ∈ Finset.univ.filter (fun k : Fin I.card ↦ subGridTime I k ≤ i.val), v k := by
  simp [subCumSum]

/-- Finite-dimensional marginal measure of the $(\alpha / 2)$-stable subordinator on `I : Finset ℚ`
(defined as `Measure.dirac 0` outside `0 < α < 2` so every marginal is unconditionally a
probability measure). -/
noncomputable def stableSubProjectiveFamily (α : ℝ) (I : Finset ℚ) : Measure (I → ℝ) :=
  if 0 < α ∧ α < 2 then
    (Measure.pi fun k : Fin I.card ↦ stableSubLaw α (subGridStep I k)).map (subCumSum I)
  else Measure.dirac 0

lemma stableSubProjectiveFamily_def (α : ℝ) (I : Finset ℚ) :
    stableSubProjectiveFamily α I =
      if 0 < α ∧ α < 2 then
        (Measure.pi fun k : Fin I.card ↦ stableSubLaw α (subGridStep I k)).map (subCumSum I)
      else Measure.dirac 0 := rfl

lemma stableSubProjectiveFamily_of_mem {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (I : Finset ℚ) :
    stableSubProjectiveFamily α I =
      (Measure.pi fun k : Fin I.card ↦ stableSubMeasure α (subGridStep I k)).map (subCumSum I) := by
  simp [stableSubProjectiveFamily, stableSubLaw, hα0, hα2]

instance instIsProbabilityMeasureStableSubProjectiveFamily (α : ℝ) (I : Finset ℚ) :
    IsProbabilityMeasure (stableSubProjectiveFamily α I) := by
  unfold stableSubProjectiveFamily
  split_ifs with h
  · exact ⟨by
      rw [Measure.map_apply (subCumSum I).continuous.measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
  · exact Measure.dirac.isProbabilityMeasure

private lemma charFunDual_real_eq_charFun (μ : Measure ℝ) (M : StrongDual ℝ ℝ) :
    charFunDual μ M = charFun μ (M 1) := by
  rw [charFunDual_apply, charFun_apply_real]
  congr 1; ext x
  have hMx : M x = x * M 1 := by
    conv_lhs => rw [show x = x • (1 : ℝ) by simp]
    rw [map_smul, smul_eq_mul]
  congr 1
  rw [hMx]
  push_cast
  ring

/-- Step indicator vector `fun i : I ↦ if x ≤ (i.1 : ℝ) then 1 else 0` used to express the
characteristic exponent of finite-dimensional marginals as a single integral over `(0, ∞)`. -/
private noncomputable def stepIndicator (I : Finset ℚ) (x : ℝ) : I → ℝ :=
  fun i ↦ if x ≤ (i.val : ℝ) then 1 else 0

private lemma subCumSum_single_one (I : Finset ℚ) (k : Fin I.card) :
    subCumSum I (Pi.single k 1) = fun i : I ↦ if subGridTime I k ≤ i.val then 1 else 0 := by
  ext i
  rw [subCumSum_apply]
  by_cases hki : subGridTime I k ≤ i.val
  · simp only [hki, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro hk; exact (hk (by simp [hki])).elim
  · simp only [hki, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbk : b ≠ k := fun h ↦ hki (h ▸ (Finset.mem_filter.mp hb).2)
    simp [Pi.single_eq_of_ne hbk]

/-- Characteristic function of `stableSubProjectiveFamily α I` expressed as the exponential of an
integral over `(0, ∞)` of `stableSubCharExp α (L (stepIndicator I x))`. -/
private theorem charFunDual_stableSubProjectiveFamily {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (I : Finset ℚ) (L : StrongDual ℝ (I → ℝ)) :
    charFunDual (stableSubProjectiveFamily α I) L =
      Complex.exp (∫ x in Ioi (0 : ℝ), stableSubCharExp α (L (stepIndicator I x))) := by
  have hdef : stableSubProjectiveFamily α I =
      (Measure.pi fun k : Fin I.card ↦ stableSubLaw α (subGridStep I k)).map (subCumSum I) := by
    simp [stableSubProjectiveFamily, hα0, hα2]
  rw [hdef, charFunDual_map (subCumSum I) L, charFunDual_pi]
  have hprod :
      (∏ k : Fin I.card,
        charFunDual (stableSubLaw α (subGridStep I k))
          ((L.comp (subCumSum I)).comp (.single ℝ (fun _ : Fin I.card ↦ ℝ) k))) =
      Complex.exp (∑ k : Fin I.card,
        ((subGridStep I k : ℝ) : ℂ) *
          stableSubCharExp α (L (fun i : I ↦ if subGridTime I k ≤ i.val then 1 else 0))) := by
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [stableSubLaw_of_mem hα0 hα2, charFunDual_real_eq_charFun,
      charFun_stableSubMeasure_eq_exp hα0 hα2 (subGridStep_nonneg I k)]
    simp [subCumSum_single_one]
  rw [hprod]
  congr 1
  let f : ℝ → ℂ := fun x ↦ stableSubCharExp α (L (stepIndicator I x))
  change (∑ k : Fin I.card, ((subGridStep I k : ℝ) : ℂ) *
      stableSubCharExp α (L (fun i : I ↦ if subGridTime I k ≤ i.val then 1 else 0))) =
    ∫ x in Ioi (0 : ℝ), f x
  by_cases hI : I.card = 0
  · have hIempty : IsEmpty I := by
      rw [← Fintype.card_eq_zero_iff, Fintype.card_coe]; exact hI
    have hf0 : ∀ x, f x = 0 := fun x ↦ by
      have hu : stepIndicator I x = 0 := funext fun i ↦ isEmptyElim i
      simp [f, hu, stableSubCharExp_zero hα0]
    have hFinEmpty : IsEmpty (Fin I.card) := by rw [hI]; exact Fin.isEmpty
    simp [hf0]
  · have hIpos : 0 < I.card := Nat.pos_of_ne_zero hI
    let M : ℝ := subGridVal I ⟨I.card - 1, by omega⟩
    have hM0 : 0 ≤ M := subGridVal_nonneg I _
    have hsplit : Ioi (0 : ℝ) = Ioc 0 M ∪ Ioi M := by
      ext x
      simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hx
        exact (le_or_gt x M).elim (fun h ↦ Or.inl ⟨hx, h⟩) Or.inr
      · rintro (⟨hx, _⟩ | hx)
        · exact hx
        · exact lt_of_le_of_lt hM0 hx
    have hdisj : Disjoint (Ioc (0 : ℝ) M) (Ioi M) :=
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ not_lt_of_ge hx₁.2 hx₂
    have hf_tail : ∀ x ∈ Ioi M, f x = 0 := by
      intro x hx
      have hu : stepIndicator I x = 0 := by
        ext i
        have hi_le : (i.val : ℝ) ≤ M := by
          let j : Fin I.card := (I.orderIsoOfFin rfl).symm i
          have hj : subGridTime I j = i.val := by simp [subGridTime, j]
          calc (i.val : ℝ) = (subGridTime I j : ℝ) := by rw [hj]
            _ ≤ subGridVal I j := le_max_left _ _
            _ ≤ M := subGridVal_mono I (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.isLt))
        simp [stepIndicator, not_le.mpr (lt_of_le_of_lt hi_le hx)]
      simp [f, hu, stableSubCharExp_zero hα0]
    have hint_tail : IntegrableOn f (Ioi M) :=
      (integrableOn_zero (μ := volume) (s := Ioi M)).congr_fun
        (fun x hx ↦ (hf_tail x hx).symm) measurableSet_Ioi
    have hpiece : ∀ k : Fin I.card, ∀ x ∈ Ioc (subGridPrev I k) (subGridVal I k),
        f x = stableSubCharExp α (L (fun i : I ↦ if subGridTime I k ≤ i.val then 1 else 0)) := by
      intro k x hx
      have hu : stepIndicator I x = fun i : I ↦ if subGridTime I k ≤ i.val then 1 else 0 := by
        ext i; simp [stepIndicator, mem_subGridIoc_le_iff hx i]
      simp [f, hu]
    have hint_piece : ∀ k : Fin I.card,
        IntegrableOn f (Ioc (subGridPrev I k) (subGridVal I k)) := fun k ↦
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun x hx ↦ (hpiece k x hx).symm) measurableSet_Ioc
    have hIoc_eq : Ioc (0 : ℝ) M = ⋃ k ∈ (Finset.univ : Finset (Fin I.card)),
        Ioc (subGridPrev I k) (subGridVal I k) := by
      simpa using (biUnion_subGridIoc hIpos).symm
    have hint_Ioc : IntegrableOn f (Ioc (0 : ℝ) M) := by
      rw [hIoc_eq]
      exact integrableOn_finset_iUnion.mpr fun k _ ↦ hint_piece k
    have hpd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin I.card)))
        (fun k ↦ Ioc (subGridPrev I k) (subGridVal I k)) := by
      simpa using pairwiseDisjoint_subGridIoc I
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_tail,
      setIntegral_eq_zero_of_forall_eq_zero hf_tail, add_zero, hIoc_eq,
      integral_biUnion_finset (Finset.univ : Finset (Fin I.card))
        (fun _ _ ↦ measurableSet_Ioc) hpd (fun k _ ↦ hint_piece k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [setIntegral_congr_fun measurableSet_Ioc (hpiece k), setIntegral_const,
      Real.volume_real_Ioc_of_le (subGridPrev_le_val I k), Complex.real_smul, subGridStep]

/-- Continuous linear map realizing `Finset.restrict₂ hJI : (I → ℝ) → (J → ℝ)`. -/
private noncomputable def restrict₂CLM {I J : Finset ℚ} (hJI : J ⊆ I) :
    (I → ℝ) →L[ℝ] (J → ℝ) :=
  ContinuousLinearMap.pi fun j : J ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) (⟨j.val, hJI j.property⟩ : I)

/-- The finite-dimensional marginals `stableSubProjectiveFamily α` form a projective family. -/
theorem isProjectiveMeasureFamily_stableSub (α : ℝ) :
    IsProjectiveMeasureFamily (α := fun _ : ℚ ↦ ℝ) (stableSubProjectiveFamily α) := by
  intro I J hJI
  by_cases hα : 0 < α ∧ α < 2
  · have hfn : (@Finset.restrict₂ ℚ (fun _ : ℚ ↦ ℝ) J I hJI) = restrict₂CLM hJI := by
      ext v j; rfl
    change stableSubProjectiveFamily α J =
      (stableSubProjectiveFamily α I).map (@Finset.restrict₂ ℚ (fun _ : ℚ ↦ ℝ) J I hJI)
    rw [hfn]
    refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
    rw [charFunDual_map (restrict₂CLM hJI) L,
      charFunDual_stableSubProjectiveFamily hα.1 hα.2 I,
      charFunDual_stableSubProjectiveFamily hα.1 hα.2 J]
    congr 1
  · change stableSubProjectiveFamily α J =
      (stableSubProjectiveFamily α I).map (@Finset.restrict₂ ℚ (fun _ : ℚ ↦ ℝ) J I hJI)
    simp only [stableSubProjectiveFamily, hα, ↓reduceIte]
    have hm : Measurable (@Finset.restrict₂ ℚ (fun _ : ℚ ↦ ℝ) J I hJI) :=
      Finset.measurable_restrict₂ hJI
    rw [Measure.map_dirac' hm 0]
    rfl

/-- Canonical probability law of the $(\alpha / 2)$-stable subordinator on rational paths
`ℚ → ℝ`, obtained via Kolmogorov's projective extension theorem. -/
noncomputable def stableSubPathLaw (α : ℝ) : Measure (ℚ → ℝ) :=
  MeasureTheory.projectiveLimitExtension (α := fun _ : ℚ ↦ ℝ) (stableSubProjectiveFamily α)
    (isProjectiveMeasureFamily_stableSub α)

lemma stableSubPathLaw_def (α : ℝ) :
    stableSubPathLaw α =
      MeasureTheory.projectiveLimitExtension (α := fun _ : ℚ ↦ ℝ) (stableSubProjectiveFamily α)
        (isProjectiveMeasureFamily_stableSub α) := rfl

instance instIsProbabilityMeasureStableSubPathLaw (α : ℝ) :
    IsProbabilityMeasure (stableSubPathLaw α) :=
  MeasureTheory.instIsProbabilityMeasureProjectiveLimit (α := fun _ : ℚ ↦ ℝ)
    (stableSubProjectiveFamily α) (isProjectiveMeasureFamily_stableSub α)

@[simp]
lemma map_restrict_stableSubPathLaw (α : ℝ) (I : Finset ℚ) :
    (stableSubPathLaw α).map I.restrict = stableSubProjectiveFamily α I :=
  MeasureTheory.map_restrict_projectiveLimit (α := fun _ : ℚ ↦ ℝ)
    (stableSubProjectiveFamily α) (isProjectiveMeasureFamily_stableSub α) I

/-- Consecutive time step `t k - t (k - 1)` (with `t 0` at `k = 0`) for a finite tuple
`t : Fin m → ℝ≥0`. -/
def subTimeStep {m : ℕ} (t : Fin m → ℝ≥0) (k : Fin m) : ℝ :=
  if hk : 0 < k.val then (t k : ℝ) - (t ⟨k.val - 1, by omega⟩ : ℝ) else (t k : ℝ)

/-- Definitional unfolding of `subTimeStep`. -/
lemma subTimeStep_def {m : ℕ} (t : Fin m → ℝ≥0) (k : Fin m) :
    subTimeStep t k =
      if hk : 0 < k.val then (t k : ℝ) - (t ⟨k.val - 1, by omega⟩ : ℝ) else (t k : ℝ) := rfl

/-- Rational increment vector `(ω (q 0), ω (q 1) - ω (q 0), ..., ω (q (m-1)) - ω (q (m-2)))`. -/
def ratIncVec {m : ℕ} (q : Fin m → ℚ) (ω : ℚ → ℝ) : Fin m → ℝ :=
  fun k ↦ if hk : 0 < k.val then ω (q k) - ω (q ⟨k.val - 1, by omega⟩) else ω (q k)

private noncomputable def ratIncCLM {m : ℕ} (I : Finset ℚ) (q : Fin m → ℚ)
    (hq : ∀ k, q k ∈ I) : (I → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun k : Fin m ↦
    if hk : 0 < k.val then
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) (⟨q k, hq k⟩ : I) -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) (⟨q ⟨k.val - 1, by omega⟩, hq _⟩ : I)
    else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) (⟨q k, hq k⟩ : I)

private lemma ratIncVec_eq_comp {m : ℕ} (q : Fin m → ℚ) :
    ratIncVec q =
      (ratIncCLM (Finset.univ.image q) q (fun k ↦ Finset.mem_image_of_mem q (Finset.mem_univ k))) ∘
        (Finset.univ.image q).restrict := by
  ext ω k
  simp only [ratIncVec, Function.comp_apply, ratIncCLM, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

private lemma measurable_ratIncVec {m : ℕ} (q : Fin m → ℚ) : Measurable (ratIncVec q) :=
  Measurable.of_eval fun k ↦ by
    dsimp only [ratIncVec]
    split_ifs
    · exact (measurable_pi_apply _).sub (measurable_pi_apply _)
    · exact measurable_pi_apply _

private lemma map_ratIncVec_subLaw {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {m : ℕ} {q : Fin m → ℚ} (hq_nonneg : ∀ k, 0 ≤ q k) (hq_mono : Monotone q) :
    (stableSubPathLaw α).map (ratIncVec q) =
      Measure.pi fun k : Fin m ↦
        stableSubLaw α
          (if hk : 0 < k.val then (q k : ℝ) - (q ⟨k.val - 1, by omega⟩ : ℝ) else (q k : ℝ)) := by
  let I : Finset ℚ := Finset.univ.image q
  have hqI : ∀ k, q k ∈ I := fun k ↦ Finset.mem_image_of_mem q (Finset.mem_univ k)
  let T : (I → ℝ) →L[ℝ] (Fin m → ℝ) := ratIncCLM I q hqI
  have hmap : (stableSubPathLaw α).map (ratIncVec q) = (stableSubProjectiveFamily α I).map T := by
    rw [ratIncVec_eq_comp q,
      ← Measure.map_map T.continuous.measurable (Finset.measurable_restrict I),
      map_restrict_stableSubPathLaw]
  rw [hmap]
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [charFunDual_map T L, charFunDual_stableSubProjectiveFamily hα0 hα2 I, charFunDual_pi]
  let prevQ : Fin m → ℝ := fun k ↦
    if hk : 0 < k.val then (q ⟨k.val - 1, by omega⟩ : ℝ) else 0
  have hstep_nn : ∀ k : Fin m, 0 ≤ (q k : ℝ) - prevQ k := fun k ↦ by
    dsimp only [prevQ]
    split_ifs with hk
    · exact sub_nonneg.mpr (Rat.cast_le.mpr (hq_mono (Fin.mk_le_mk.mpr (Nat.sub_le _ _))))
    · rw [sub_zero]; exact Rat.cast_nonneg.mpr (hq_nonneg k)
  have hRHS :
      (∏ k : Fin m,
        charFunDual
          (stableSubLaw α
            (if hk : 0 < k.val then (q k : ℝ) - (q ⟨k.val - 1, by omega⟩ : ℝ)
              else (q k : ℝ)))
          (L.comp (.single ℝ (fun _ : Fin m ↦ ℝ) k))) =
      Complex.exp (∑ k : Fin m,
        (((q k : ℝ) - prevQ k : ℝ) : ℂ) * stableSubCharExp α (L (Pi.single k 1))) := by
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hstep_eq :
        (if hk : 0 < k.val then (q k : ℝ) - (q ⟨k.val - 1, by omega⟩ : ℝ) else (q k : ℝ)) =
          (q k : ℝ) - prevQ k := by
      dsimp only [prevQ]; split_ifs <;> ring
    rw [hstep_eq, stableSubLaw_of_mem hα0 hα2, charFunDual_real_eq_charFun,
      charFun_stableSubMeasure_eq_exp hα0 hα2 (hstep_nn k)]
    simp
  rw [hRHS]
  congr 1
  let f : ℝ → ℂ := fun x ↦ stableSubCharExp α ((L.comp T) (stepIndicator I x))
  change (∫ x in Ioi (0 : ℝ), f x) =
    ∑ k : Fin m, (((q k : ℝ) - prevQ k : ℝ) : ℂ) * stableSubCharExp α (L (Pi.single k 1))
  by_cases hm : m = 0
  · subst hm
    have hf0 : ∀ x, f x = 0 := fun x ↦ by
      have hT0 : T (stepIndicator I x) = 0 := funext fun k ↦ Fin.elim0 k
      change stableSubCharExp α (L (T (stepIndicator I x))) = 0
      rw [hT0, map_zero]
      exact stableSubCharExp_zero hα0
    simp [hf0]
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    let M : ℝ := (q ⟨m - 1, by omega⟩ : ℝ)
    have hM0 : 0 ≤ M := Rat.cast_nonneg.mpr (hq_nonneg _)
    have hsplit : Ioi (0 : ℝ) = Ioc 0 M ∪ Ioi M := by
      ext x
      simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hx
        exact (le_or_gt x M).elim (fun h ↦ Or.inl ⟨hx, h⟩) Or.inr
      · rintro (⟨hx, _⟩ | hx)
        · exact hx
        · exact lt_of_le_of_lt hM0 hx
    have hdisj : Disjoint (Ioc (0 : ℝ) M) (Ioi M) :=
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ not_lt_of_ge hx₁.2 hx₂
    have hT_eval : ∀ x > 0, ∀ k : Fin m,
        T (stepIndicator I x) k = if x ∈ Ioc (prevQ k) (q k : ℝ) then 1 else 0 := by
      intro x hx0 k
      by_cases hk : 0 < k.val
      · simp only [T, ratIncCLM, ContinuousLinearMap.pi_apply, hk, ↓reduceDIte, sub_apply,
          ContinuousLinearMap.proj_apply, stepIndicator, prevQ, Set.mem_Ioc]
        have hle : (q ⟨k.val - 1, by omega⟩ : ℝ) ≤ (q k : ℝ) :=
          Rat.cast_le.mpr (hq_mono (Fin.mk_le_mk.mpr (Nat.sub_le _ _)))
        by_cases h1 : x ≤ (q k : ℝ) <;> by_cases h2 : x ≤ (q ⟨k.val - 1, by omega⟩ : ℝ)
        · have hnot : ¬ (q ⟨k.val - 1, by omega⟩ : ℝ) < x := not_lt.mpr h2
          simp [h1, h2, hnot]
        · have hlt : (q ⟨k.val - 1, by omega⟩ : ℝ) < x := lt_of_not_ge h2
          simp [h1, h2, hlt]
        · exact (h1 (h2.trans hle)).elim
        · simp [h1, h2]
      · simp only [T, ratIncCLM, ContinuousLinearMap.pi_apply, hk, ↓reduceDIte,
          ContinuousLinearMap.proj_apply, stepIndicator, prevQ, Set.mem_Ioc, hx0, true_and]
    have hpwDisj : Set.PairwiseDisjoint (Set.univ : Set (Fin m))
        (fun k ↦ Ioc (prevQ k) (q k : ℝ)) := by
      intro k₁ _ k₂ _ hne
      refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hk₂ : 0 < k₂.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
        have hle : (q k₁ : ℝ) ≤ prevQ k₂ := by
          simp only [prevQ, hk₂, ↓reduceDIte]
          exact Rat.cast_le.mpr (hq_mono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hlt)))
        exact not_lt_of_ge (hx₁.2.trans hle) hx₂.1
      · have hk₁ : 0 < k₁.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
        have hle : (q k₂ : ℝ) ≤ prevQ k₁ := by
          simp only [prevQ, hk₁, ↓reduceDIte]
          exact Rat.cast_le.mpr (hq_mono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hgt)))
        exact not_lt_of_ge (hx₂.2.trans hle) hx₁.1
    have hprev_nn : ∀ k : Fin m, 0 ≤ prevQ k := fun k ↦ by
      dsimp only [prevQ]
      split_ifs
      · exact Rat.cast_nonneg.mpr (hq_nonneg _)
      · exact le_rfl
    have hIoc_eq : Ioc (0 : ℝ) M = ⋃ k ∈ (Finset.univ : Finset (Fin m)),
        Ioc (prevQ k) (q k : ℝ) := by
      ext x
      simp only [Set.mem_Ioc, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
      constructor
      · rintro ⟨hx0, hxM⟩
        let S : Finset (Fin m) := Finset.univ.filter fun k ↦ x ≤ (q k : ℝ)
        have hSne : S.Nonempty := ⟨⟨m - 1, by omega⟩, by simp [S, M, hxM]⟩
        let k₀ : Fin m := S.min' hSne
        have hk₀_le : x ≤ (q k₀ : ℝ) := (Finset.mem_filter.mp (S.min'_mem hSne)).2
        refine ⟨k₀, ?_, hk₀_le⟩
        dsimp only [prevQ]
        split_ifs with hk₀
        · by_contra hle
          have hmem : (⟨k₀.val - 1, by omega⟩ : Fin m) ∈ S := by simp [S, not_lt.mp hle]
          have hmin : k₀.val ≤ k₀.val - 1 := Finset.min'_le S _ hmem
          omega
        · exact hx0
      · rintro ⟨k, hlo, hhi⟩
        exact ⟨lt_of_le_of_lt (hprev_nn k) hlo,
          hhi.trans (Rat.cast_le.mpr (hq_mono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt k.isLt))))⟩
    have hf_tail : ∀ x ∈ Ioi M, f x = 0 := by
      intro x hx
      have hx0 : 0 < x := lt_of_le_of_lt hM0 hx
      have hT0 : T (stepIndicator I x) = 0 := by
        ext k
        rw [hT_eval x hx0 k, Pi.zero_apply]
        have hnot : x ∉ Ioc (prevQ k) (q k : ℝ) := fun hmem ↦
          not_lt_of_ge (hmem.2.trans
            (Rat.cast_le.mpr (hq_mono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt k.isLt))))) hx
        simp [hnot]
      simp [f, hT0, stableSubCharExp_zero hα0]
    have hpiece : ∀ k : Fin m, ∀ x ∈ Ioc (prevQ k) (q k : ℝ),
        f x = stableSubCharExp α (L (Pi.single k 1)) := by
      intro k x hx
      have hx0 : 0 < x := lt_of_le_of_lt (hprev_nn k) hx.1
      have hT1 : T (stepIndicator I x) = Pi.single k 1 := by
        ext j
        rw [hT_eval x hx0 j]
        by_cases hjk : j = k
        · subst hjk; simp [hx]
        · have hnot : x ∉ Ioc (prevQ j) (q j : ℝ) := fun hj ↦
            Set.disjoint_left.mp (hpwDisj (Set.mem_univ j) (Set.mem_univ k) hjk) hj hx
          simp [hnot, Pi.single_eq_of_ne hjk]
      simp [f, hT1]
    have hint_piece : ∀ k : Fin m, IntegrableOn f (Ioc (prevQ k) (q k : ℝ)) := fun k ↦
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun x hx ↦ (hpiece k x hx).symm) measurableSet_Ioc
    have hint_Ioc : IntegrableOn f (Ioc (0 : ℝ) M) := by
      rw [hIoc_eq]
      exact integrableOn_finset_iUnion.mpr fun k _ ↦ hint_piece k
    have hint_tail : IntegrableOn f (Ioi M) :=
      (integrableOn_zero (μ := volume) (s := Ioi M)).congr_fun
        (fun x hx ↦ (hf_tail x hx).symm) measurableSet_Ioi
    have hpd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)))
        (fun k ↦ Ioc (prevQ k) (q k : ℝ)) := by
      simpa using hpwDisj
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_tail,
      setIntegral_eq_zero_of_forall_eq_zero hf_tail, add_zero, hIoc_eq,
      integral_biUnion_finset (Finset.univ : Finset (Fin m)) (fun _ _ ↦ measurableSet_Ioc)
        hpd (fun k _ ↦ hint_piece k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [setIntegral_congr_fun measurableSet_Ioc (hpiece k), setIntegral_const,
      Real.volume_real_Ioc_of_le (sub_nonneg.mp (hstep_nn k)), Complex.real_smul]

/-- Exact independent increment law on any monotone tuple of nonnegative rationals
`q : Fin m → ℚ`. -/
theorem map_ratIncVec_stableSubPathLaw {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {m : ℕ} {q : Fin m → ℚ} (hq_nonneg : ∀ k, 0 ≤ q k) (hq_mono : Monotone q) :
    (stableSubPathLaw α).map (ratIncVec q) =
      Measure.pi fun k : Fin m ↦
        stableSubMeasure α
          (if hk : 0 < k.val then (q k : ℝ) - (q ⟨k.val - 1, by omega⟩ : ℝ) else (q k : ℝ)) := by
  simpa only [stableSubLaw_of_mem hα0 hα2] using map_ratIncVec_subLaw hα0 hα2 hq_nonneg hq_mono

/-- Measurable set of rational subordinator paths vanishing at `0` and monotone on `[0, ∞) ∩ ℚ`. -/
def goodSubPathSet : Set (ℚ → ℝ) :=
  {ω | ω 0 = 0 ∧ ∀ q₁ q₂ : ℚ, 0 ≤ q₁ → q₁ ≤ q₂ → ω q₁ ≤ ω q₂}

lemma goodSubPathSet_def :
    goodSubPathSet = {ω | ω 0 = 0 ∧ ∀ q₁ q₂ : ℚ, 0 ≤ q₁ → q₁ ≤ q₂ → ω q₁ ≤ ω q₂} := rfl

theorem measurableSet_goodSubPathSet : MeasurableSet goodSubPathSet := by
  have heq : goodSubPathSet =
      {ω : ℚ → ℝ | ω 0 = 0} ∩
        ⋂ p : ℚ × ℚ, if 0 ≤ p.1 ∧ p.1 ≤ p.2 then {ω : ℚ → ℝ | ω p.1 ≤ ω p.2} else Set.univ := by
    ext ω
    simp only [goodSubPathSet, Set.mem_inter_iff, Set.mem_iInter, Prod.forall]
    constructor
    · rintro ⟨h0, hmono⟩
      refine ⟨h0, fun q₁ q₂ ↦ ?_⟩
      split_ifs with h
      · exact hmono q₁ q₂ h.1 h.2
      · trivial
    · rintro ⟨h0, hall⟩
      refine ⟨h0, fun q₁ q₂ h1 h12 ↦ ?_⟩
      simpa [h1, h12] using hall q₁ q₂
  rw [heq]
  refine (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter ?_
  refine MeasurableSet.iInter fun p ↦ ?_
  split_ifs
  · exact measurableSet_le (measurable_pi_apply p.1) (measurable_pi_apply p.2)
  · exact MeasurableSet.univ

theorem stableSubPathLaw_goodSubPathSet_compl {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    stableSubPathLaw α goodSubPathSetᶜ = 0 := by
  have hzero : stableSubPathLaw α {ω : ℚ → ℝ | ω 0 ≠ 0} = 0 := by
    let q : Fin 1 → ℚ := fun _ ↦ 0
    have hlaw := map_ratIncVec_subLaw hα0 hα2 (q := q)
      (fun _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl)
    have hpre : {ω : ℚ → ℝ | ω 0 ≠ 0} = ratIncVec q ⁻¹' {v : Fin 1 → ℝ | v 0 ≠ 0} := by
      ext ω; simp [ratIncVec, q]
    have hset : MeasurableSet {v : Fin 1 → ℝ | v 0 ≠ 0} :=
      (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).compl
    rw [hpre, ← Measure.map_apply (measurable_ratIncVec q) hset, hlaw]
    have hsub : {v : Fin 1 → ℝ | v 0 ≠ 0} = Set.univ.pi (fun _ : Fin 1 ↦ ({0}ᶜ : Set ℝ)) := by
      ext v
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      exact ⟨fun h i ↦ Fin.eq_zero i ▸ h, fun h ↦ h 0⟩
    rw [hsub, Measure.pi_pi]
    simp [q, stableSubLaw_of_mem hα0 hα2, stableSubMeasure_zero hα0 hα2]
  have hinc : ∀ q₁ q₂ : ℚ, 0 ≤ q₁ → q₁ ≤ q₂ →
      stableSubPathLaw α {ω : ℚ → ℝ | ω q₂ < ω q₁} = 0 := by
    intro q₁ q₂ h1 h12
    let q : Fin 2 → ℚ := ![q₁, q₂]
    have hq0 : ∀ k, 0 ≤ q k := fun k ↦ by fin_cases k <;> [exact h1; exact h1.trans h12]
    have hqm : Monotone q := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [q]
    have hlaw := map_ratIncVec_subLaw hα0 hα2 hq0 hqm
    have hpre : {ω : ℚ → ℝ | ω q₂ < ω q₁} =
        ratIncVec q ⁻¹' (Set.univ.pi ![Set.univ, Iio (0 : ℝ)]) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
      constructor
      · intro h k
        fin_cases k
        · trivial
        · simp [ratIncVec, q, sub_lt_zero.mpr h]
      · intro h
        have h1' : ratIncVec q ω 1 ∈ Iio (0 : ℝ) := h 1
        have h1'' : ω q₂ - ω q₁ < 0 := by simpa [ratIncVec, q] using h1'
        exact sub_lt_zero.mp h1''
    have hset : MeasurableSet (Set.univ.pi ![Set.univ, Iio (0 : ℝ)]) :=
      MeasurableSet.univ_pi fun k ↦ by
        fin_cases k
        · exact MeasurableSet.univ
        · exact measurableSet_Iio
    rw [hpre, ← Measure.map_apply (measurable_ratIncVec q) hset, hlaw, Measure.pi_pi,
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_one, Nat.one_pos, ↓reduceDIte,
      stableSubLaw_of_mem hα0 hα2]
    rw [stableSubMeasure_Iio_zero hα0 hα2, mul_zero]
  have hcompl_sub : goodSubPathSetᶜ ⊆
      {ω : ℚ → ℝ | ω 0 ≠ 0} ∪
        ⋃ p : ℚ × ℚ, if 0 ≤ p.1 ∧ p.1 ≤ p.2 then {ω : ℚ → ℝ | ω p.2 < ω p.1} else ∅ := by
    intro ω hω
    by_cases h0 : ω 0 = 0
    · right
      have hnot : ¬ ∀ q₁ q₂ : ℚ, 0 ≤ q₁ → q₁ ≤ q₂ → ω q₁ ≤ ω q₂ := fun h ↦ hω ⟨h0, h⟩
      push Not at hnot
      obtain ⟨q₁, q₂, h1, h12, hlt⟩ := hnot
      exact Set.mem_iUnion.mpr ⟨(q₁, q₂), by simp [h1, h12, hlt]⟩
    · exact Or.inl h0
  refine measure_mono_null hcompl_sub (measure_union_null hzero ?_)
  refine measure_iUnion_null fun p ↦ ?_
  split_ifs with hp
  · exact hinc p.1 p.2 hp.1 hp.2
  · simp

theorem ae_mem_goodSubPathSet {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ∀ᵐ ω ∂(stableSubPathLaw α), ω ∈ goodSubPathSet :=
  mem_ae_iff.mpr (stableSubPathLaw_goodSubPathSet_compl hα0 hα2)

/-- Strictly upper dyadic rational approximation `dyadicAbove n t = (⌊2^n t⌋₊ + 1) / 2^n > t`. -/
noncomputable def dyadicAbove (n : ℕ) (t : ℝ≥0) : ℚ :=
  ((⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊ + 1 : ℕ) : ℚ) / (2 : ℚ) ^ n

lemma dyadicAbove_def (n : ℕ) (t : ℝ≥0) :
    dyadicAbove n t = ((⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊ + 1 : ℕ) : ℚ) / (2 : ℚ) ^ n := rfl

lemma dyadicAbove_nonneg (n : ℕ) (t : ℝ≥0) : 0 ≤ dyadicAbove n t := by
  unfold dyadicAbove; positivity

lemma lt_dyadicAbove (n : ℕ) (t : ℝ≥0) : (t : ℝ) < (dyadicAbove n t : ℝ) := by
  unfold dyadicAbove
  push_cast
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [lt_div_iff₀ h2, mul_comm]
  exact Nat.lt_floor_add_one ((2 : ℝ) ^ n * (t : ℝ))

lemma dyadicAbove_le (n : ℕ) (t : ℝ≥0) :
    (dyadicAbove n t : ℝ) ≤ (t : ℝ) + ((2 : ℝ) ^ n)⁻¹ := by
  unfold dyadicAbove
  push_cast
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_iff₀ h2, add_mul, inv_mul_cancel₀ h2.ne', mul_comm (t : ℝ)]
  linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n * (t : ℝ))]

lemma dyadicAbove_antitone (t : ℝ≥0) : Antitone (fun n ↦ dyadicAbove n t) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  unfold dyadicAbove
  have h2 : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  have h2s : (0 : ℚ) < (2 : ℚ) ^ (n + 1) := by positivity
  rw [div_le_div_iff₀ h2s h2]
  have hnat : ⌊(2 : ℝ) ^ (n + 1) * (t : ℝ)⌋₊ + 1 ≤ 2 * (⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊ + 1) := by
    have hlt : ((⌊(2 : ℝ) ^ (n + 1) * (t : ℝ)⌋₊ : ℕ) : ℝ) <
        ((2 * (⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊ + 1) : ℕ) : ℝ) := by
      have h1 : (⌊(2 : ℝ) ^ (n + 1) * (t : ℝ)⌋₊ : ℝ) ≤ 2 * ((2 : ℝ) ^ n * (t : ℝ)) := by
        calc (⌊(2 : ℝ) ^ (n + 1) * (t : ℝ)⌋₊ : ℝ)
              ≤ (2 : ℝ) ^ (n + 1) * (t : ℝ) := Nat.floor_le (by positivity)
          _ = 2 * ((2 : ℝ) ^ n * (t : ℝ)) := by rw [pow_succ', mul_assoc]
      have h2' : (2 : ℝ) ^ n * (t : ℝ) < (⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      push_cast
      linarith
    exact Nat.succ_le_of_lt (Nat.cast_lt.mp hlt)
  have hq : ((⌊(2 : ℝ) ^ (n + 1) * (t : ℝ)⌋₊ + 1 : ℕ) : ℚ) ≤
      2 * ((⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊ + 1 : ℕ) : ℚ) := by exact_mod_cast hnat
  have hpowq : (2 : ℚ) ^ (n + 1) = 2 * (2 : ℚ) ^ n := pow_succ' 2 n
  nlinarith

lemma dyadicAbove_monotone (n : ℕ) : Monotone (fun t : ℝ≥0 ↦ dyadicAbove n t) := by
  intro t₁ t₂ h
  unfold dyadicAbove
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hfl : ⌊(2 : ℝ) ^ n * (t₁ : ℝ)⌋₊ ≤ ⌊(2 : ℝ) ^ n * (t₂ : ℝ)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr h) (by positivity))
  exact_mod_cast Nat.add_le_add_right hfl 1

theorem tendsto_dyadicAbove (t : ℝ≥0) :
    Tendsto (fun n ↦ (dyadicAbove n t : ℝ)) atTop (𝓝 (t : ℝ)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n ↦ (lt_dyadicAbove n t).le) (fun n ↦ dyadicAbove_le n t)
  have hinv : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  simpa using tendsto_const_nhds.add hinv

/-- Right-continuous, everywhere monotone $\mathbb{R}_{\ge 0}$-valued $(\alpha / 2)$-stable
subordinator process evaluated at `t : ℝ≥0`. -/
noncomputable def subordinatorEval (t : ℝ≥0) (ω : ℚ → ℝ) : ℝ≥0 :=
  Set.indicator goodSubPathSet (fun ω ↦ Real.toNNReal (⨅ n : ℕ, ω (dyadicAbove n t))) ω

lemma subordinatorEval_def (t : ℝ≥0) (ω : ℚ → ℝ) :
    subordinatorEval t ω =
      Set.indicator goodSubPathSet (fun ω ↦ Real.toNNReal (⨅ n : ℕ, ω (dyadicAbove n t))) ω := rfl

private lemma goodSubPathSet_nonneg {ω : ℚ → ℝ} (hω : ω ∈ goodSubPathSet) {q : ℚ} (hq : 0 ≤ q) :
    0 ≤ ω q := by
  rw [← hω.1]
  exact hω.2 0 q le_rfl hq

private lemma goodSubPathSet_bddBelow_dyadic {ω : ℚ → ℝ} (hω : ω ∈ goodSubPathSet) (t : ℝ≥0) :
    BddBelow (Set.range fun n : ℕ ↦ ω (dyadicAbove n t)) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact goodSubPathSet_nonneg hω (dyadicAbove_nonneg n t)⟩

private lemma goodSubPathSet_ciInf_nonneg {ω : ℚ → ℝ} (hω : ω ∈ goodSubPathSet) (t : ℝ≥0) :
    0 ≤ ⨅ n : ℕ, ω (dyadicAbove n t) :=
  le_ciInf fun n ↦ goodSubPathSet_nonneg hω (dyadicAbove_nonneg n t)

private lemma coe_subordinatorEval_of_mem {ω : ℚ → ℝ} (hω : ω ∈ goodSubPathSet) (t : ℝ≥0) :
    (subordinatorEval t ω : ℝ) = ⨅ n : ℕ, ω (dyadicAbove n t) := by
  rw [subordinatorEval, Set.indicator_of_mem hω,
    Real.coe_toNNReal _ (goodSubPathSet_ciInf_nonneg hω t)]

theorem tendsto_eval_dyadicAbove_subordinatorEval {ω : ℚ → ℝ} (hω : ω ∈ goodSubPathSet)
    (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ω (dyadicAbove n t)) atTop (𝓝 (subordinatorEval t ω : ℝ)) := by
  have hanti : Antitone (fun n : ℕ ↦ ω (dyadicAbove n t)) := fun m n hmn ↦
    hω.2 _ _ (dyadicAbove_nonneg n t) (dyadicAbove_antitone t hmn)
  rw [coe_subordinatorEval_of_mem hω t]
  exact tendsto_atTop_ciInf hanti (goodSubPathSet_bddBelow_dyadic hω t)

theorem subordinatorEval_monotone (ω : ℚ → ℝ) : Monotone (fun t : ℝ≥0 ↦ subordinatorEval t ω) := by
  intro t₁ t₂ ht
  dsimp only
  by_cases hω : ω ∈ goodSubPathSet
  · rw [subordinatorEval_def, subordinatorEval_def, Set.indicator_of_mem hω,
      Set.indicator_of_mem hω]
    refine Real.toNNReal_mono (ciInf_mono (goodSubPathSet_bddBelow_dyadic hω t₁) fun n ↦ ?_)
    exact hω.2 _ _ (dyadicAbove_nonneg n t₁) (dyadicAbove_monotone n ht)
  · simp [subordinatorEval_def, Set.indicator_of_notMem hω]

theorem continuousWithinAt_subordinatorEval (ω : ℚ → ℝ) (t₀ : ℝ≥0) :
    ContinuousWithinAt (fun t : ℝ≥0 ↦ subordinatorEval t ω) (Ici t₀) t₀ := by
  by_cases hω : ω ∈ goodSubPathSet
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have htend := tendsto_eval_dyadicAbove_subordinatorEval hω t₀
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (by linarith :
      (subordinatorEval t₀ ω : ℝ) < (subordinatorEval t₀ ω : ℝ) + ε))).exists
    refine ⟨(dyadicAbove n t₀ : ℝ) - (t₀ : ℝ), sub_pos.mpr (lt_dyadicAbove n t₀),
      fun t ht hdist ↦ ?_⟩
    have ht_lt : (t : ℝ) < (dyadicAbove n t₀ : ℝ) := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))] at hdist
      linarith
    obtain ⟨m, hm⟩ := ((tendsto_dyadicAbove t).eventually (gt_mem_nhds ht_lt)).exists
    have hlo : (subordinatorEval t₀ ω : ℝ) ≤ (subordinatorEval t ω : ℝ) :=
      NNReal.coe_le_coe.mpr (subordinatorEval_monotone ω ht)
    have hhi : (subordinatorEval t ω : ℝ) ≤ ω (dyadicAbove n t₀) := by
      rw [coe_subordinatorEval_of_mem hω t]
      exact (ciInf_le (goodSubPathSet_bddBelow_dyadic hω t) m).trans
        (hω.2 _ _ (dyadicAbove_nonneg m t) (Rat.cast_le.mp hm.le))
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
    linarith
  · have hconst : (fun t : ℝ≥0 ↦ subordinatorEval t ω) = fun _ ↦ 0 := by
      ext t; simp [subordinatorEval_def, Set.indicator_of_notMem hω]
    rw [hconst]
    exact continuousWithinAt_const

theorem measurable_subordinatorEval (t : ℝ≥0) : Measurable (subordinatorEval t) := by
  let f : ℕ → (ℚ → ℝ) → ℝ≥0 := fun n ↦
    Set.indicator goodSubPathSet (fun ω ↦ Real.toNNReal (ω (dyadicAbove n t)))
  have hf_meas : ∀ n, Measurable (f n) := fun n ↦
    (continuous_real_toNNReal.measurable.comp (measurable_pi_apply (dyadicAbove n t))).indicator
      measurableSet_goodSubPathSet
  refine measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  by_cases hω : ω ∈ goodSubPathSet
  · simp only [f, Set.indicator_of_mem hω]
    have h := (continuous_real_toNNReal.tendsto (subordinatorEval t ω : ℝ)).comp
      (tendsto_eval_dyadicAbove_subordinatorEval hω t)
    simpa [Function.comp_def, Real.toNNReal_coe] using h
  · simp [f, subordinatorEval_def, Set.indicator_of_notMem hω]

/-- Real increment vector `(S(t 0), S(t 1) - S(t 0), ..., S(t (m-1)) - S(t (m-2)))` of the
right-continuous subordinator `subordinatorEval`. -/
noncomputable def subIncVec {m : ℕ} (t : Fin m → ℝ≥0) (ω : ℚ → ℝ) : Fin m → ℝ :=
  fun k ↦ if hk : 0 < k.val then
    (subordinatorEval (t k) ω : ℝ) - (subordinatorEval (t ⟨k.val - 1, by omega⟩) ω : ℝ)
  else (subordinatorEval (t k) ω : ℝ)

/-- Definitional unfolding of `subIncVec`. -/
lemma subIncVec_def {m : ℕ} (t : Fin m → ℝ≥0) (ω : ℚ → ℝ) (k : Fin m) :
    subIncVec t ω k = if hk : 0 < k.val then
      (subordinatorEval (t k) ω : ℝ) - (subordinatorEval (t ⟨k.val - 1, by omega⟩) ω : ℝ)
    else (subordinatorEval (t k) ω : ℝ) := rfl

lemma measurable_subIncVec {m : ℕ} (t : Fin m → ℝ≥0) : Measurable (subIncVec t) :=
  Measurable.of_eval fun k ↦ by
    dsimp only [subIncVec]
    split_ifs
    · exact (NNReal.continuous_coe.measurable.comp (measurable_subordinatorEval (t k))).sub
        (NNReal.continuous_coe.measurable.comp (measurable_subordinatorEval _))
    · exact NNReal.continuous_coe.measurable.comp (measurable_subordinatorEval (t k))

private lemma map_subIncVec_subLaw {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {m : ℕ} {t : Fin m → ℝ≥0} (ht : Monotone t) :
    (stableSubPathLaw α).map (subIncVec t) =
      Measure.pi fun k : Fin m ↦ stableSubLaw α (subTimeStep t k) := by
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  let q : ℕ → Fin m → ℚ := fun n k ↦ dyadicAbove n (t k)
  have hchar_n : ∀ n,
      charFunDual ((stableSubPathLaw α).map (ratIncVec (q n))) L =
        ∏ k : Fin m, charFun
          (stableSubMeasure α
            (if hk : 0 < k.val then (q n k : ℝ) - (q n ⟨k.val - 1, by omega⟩ : ℝ) else (q n k : ℝ)))
          (L (Pi.single k 1)) := by
    intro n
    rw [map_ratIncVec_subLaw hα0 hα2 (fun k ↦ dyadicAbove_nonneg n (t k))
        (fun i j hij ↦ dyadicAbove_monotone n (ht hij)), charFunDual_pi]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [stableSubLaw_of_mem hα0 hα2, charFunDual_real_eq_charFun]
    simp [q]
  have hRHS_lim :
      Tendsto (fun n ↦ ∏ k : Fin m, charFun
        (stableSubMeasure α
          (if hk : 0 < k.val then (q n k : ℝ) - (q n ⟨k.val - 1, by omega⟩ : ℝ) else (q n k : ℝ)))
        (L (Pi.single k 1)))
        atTop (𝓝 (charFunDual
          (Measure.pi fun k : Fin m ↦ stableSubLaw α (subTimeStep t k)) L)) := by
    rw [charFunDual_pi]
    refine tendsto_finsetProd Finset.univ fun k _ ↦ ?_
    rw [stableSubLaw_of_mem hα0 hα2, charFunDual_real_eq_charFun]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply]
    refine ((continuous_charFun_stableSubMeasure hα0 hα2 _).tendsto (subTimeStep t k)).comp ?_
    dsimp only [subTimeStep, q]
    split_ifs
    · exact (tendsto_dyadicAbove (t k)).sub (tendsto_dyadicAbove _)
    · exact tendsto_dyadicAbove (t k)
  have hLHS_lim :
      Tendsto (fun n ↦ charFunDual ((stableSubPathLaw α).map (ratIncVec (q n))) L)
        atTop (𝓝 (charFunDual ((stableSubPathLaw α).map (subIncVec t)) L)) := by
    have hcont : Continuous (fun v : Fin m → ℝ ↦
        Complex.exp (((L v : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)
    have hrew_n : ∀ n, charFunDual ((stableSubPathLaw α).map (ratIncVec (q n))) L =
        ∫ ω, Complex.exp (((L (ratIncVec (q n) ω) : ℝ) : ℂ) * Complex.I)
          ∂(stableSubPathLaw α) := fun n ↦ by
      rw [charFunDual_apply,
        integral_map (measurable_ratIncVec (q n)).aemeasurable hcont.aestronglyMeasurable]
    have hrew_lim : charFunDual ((stableSubPathLaw α).map (subIncVec t)) L =
        ∫ ω, Complex.exp (((L (subIncVec t ω) : ℝ) : ℂ) * Complex.I)
          ∂(stableSubPathLaw α) := by
      rw [charFunDual_apply,
        integral_map (measurable_subIncVec t).aemeasurable hcont.aestronglyMeasurable]
    simp_rw [hrew_n, hrew_lim]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hcont.measurable.comp (measurable_ratIncVec (q n))).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun n ↦ ae_of_all _ fun ω ↦ by rw [Complex.norm_exp_ofReal_mul_I]) ?_
    filter_upwards [ae_mem_goodSubPathSet hα0 hα2] with ω hω
    have hvec : Tendsto (fun n ↦ ratIncVec (q n) ω) atTop (𝓝 (subIncVec t ω)) := by
      refine tendsto_pi_nhds.mpr fun k ↦ ?_
      simp only [ratIncVec, subIncVec, q]
      split_ifs
      · exact (tendsto_eval_dyadicAbove_subordinatorEval hω (t k)).sub
          (tendsto_eval_dyadicAbove_subordinatorEval hω _)
      · exact tendsto_eval_dyadicAbove_subordinatorEval hω (t k)
    exact (hcont.tendsto (subIncVec t ω)).comp hvec
  exact tendsto_nhds_unique hLHS_lim (by simpa only [hchar_n] using hRHS_lim)

/-- Exact independent stationary increment law of `subordinatorEval` at any monotone tuple of
nonnegative real times `t : Fin m → ℝ≥0`. -/
theorem map_subIncVec_stableSubPathLaw {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {m : ℕ} {t : Fin m → ℝ≥0} (ht : Monotone t) :
    (stableSubPathLaw α).map (subIncVec t) =
      Measure.pi fun k : Fin m ↦ stableSubMeasure α (subTimeStep t k) := by
  simpa only [stableSubLaw_of_mem hα0 hα2] using map_subIncVec_subLaw hα0 hα2 ht

theorem map_subordinatorEval_stableSubPathLaw {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (t : ℝ≥0) :
    (stableSubPathLaw α).map (fun ω ↦ (subordinatorEval t ω : ℝ)) =
      stableSubMeasure α (t : ℝ) := by
  let tv : Fin 1 → ℝ≥0 := fun _ ↦ t
  have hlaw := map_subIncVec_subLaw hα0 hα2 (t := tv) (fun _ _ _ ↦ le_rfl)
  have hfn : (fun ω ↦ (subordinatorEval t ω : ℝ)) =
      (fun v : Fin 1 → ℝ ↦ v 0) ∘ subIncVec tv := by
    ext ω; simp [subIncVec, tv]
  rw [hfn, ← Measure.map_map (measurable_pi_apply 0) (measurable_subIncVec tv), hlaw]
  have hproj : (Measure.pi fun k : Fin 1 ↦ stableSubLaw α (subTimeStep tv k)).map
      (fun v : Fin 1 → ℝ ↦ v 0) = stableSubLaw α (subTimeStep tv 0) := by
    ext s hs
    rw [Measure.map_apply (measurable_pi_apply 0) hs]
    have hpre : (fun v : Fin 1 → ℝ ↦ v 0) ⁻¹' s = Set.univ.pi (fun _ : Fin 1 ↦ s) := by
      ext v
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact ⟨fun h i ↦ Fin.eq_zero i ▸ h, fun h ↦ h 0⟩
    rw [hpre, Measure.pi_pi, Fin.prod_univ_one]
  simpa [subTimeStep, tv, stableSubLaw_of_mem hα0 hα2] using hproj

theorem subordinatorEval_zero_ae {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ∀ᵐ ω ∂(stableSubPathLaw α), subordinatorEval 0 ω = 0 := by
  rw [ae_iff]
  have hmeas : Measurable (fun ω ↦ (subordinatorEval 0 ω : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (measurable_subordinatorEval 0)
  have hpre : {ω | ¬ subordinatorEval 0 ω = 0} =
      (fun ω ↦ (subordinatorEval 0 ω : ℝ)) ⁻¹' ({0}ᶜ : Set ℝ) := by
    ext ω; simp [NNReal.coe_eq_zero]
  rw [hpre, ← Measure.map_apply hmeas (measurableSet_singleton 0).compl,
    map_subordinatorEval_stableSubPathLaw hα0 hα2 0, NNReal.coe_zero,
    stableSubMeasure_zero hα0 hα2]
  simp

theorem subordinatorEval_pos_ae {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂(stableSubPathLaw α), 0 < subordinatorEval t ω := by
  rw [ae_iff]
  have hmeas : Measurable (fun ω ↦ (subordinatorEval t ω : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (measurable_subordinatorEval t)
  have hpre : {ω | ¬ 0 < subordinatorEval t ω} =
      (fun ω ↦ (subordinatorEval t ω : ℝ)) ⁻¹' {0} := by
    ext ω; simp [pos_iff_ne_zero, NNReal.coe_eq_zero]
  rw [hpre, ← Measure.map_apply hmeas (measurableSet_singleton 0),
    map_subordinatorEval_stableSubPathLaw hα0 hα2 t,
    stableSubMeasure_eq_withDensity hα0 hα2 (NNReal.coe_pos.mpr ht),
    withDensity_apply _ (measurableSet_singleton 0)]
  exact setLIntegral_measure_zero _ _ (by simp)

end StableSubordinatorPath

end ProbabilityTheory
